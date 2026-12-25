import SFT.Building.NoEscape

/-!
# The limits of isomorphisms of buildings: floors and maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.2 and Lecture 10.1; HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Appendix 5.2.

`f_n : B_n → B'_n` are isomorphisms between two sequences of buildings which converge to `B` and `B'` (`IsoSeq`). By `IsoSeq.exists_lim` the `f_n` converge on the components of `B`
which are not trivial cylinders. Every floor of `B` has such a component, so the `f_n` give a strictly increasing map from the floors of `B` to those of `B'`, and also in the other
direction. So the heights are equal, the floors correspond, and the levels of corresponding floors differ by bounded shifts. With these shifts all functions of `B_n` and `B'_n` correspond,
and the limit theorem for isomorphisms of noded surfaces applies to all components at once.

## Main results

* **`IsoSeq.levels`**, `IsoSeq.exists_shift`: `B` and `B'` have the same height, and the shifts of the floors converge.
* `IsoSeq.IsLimit d j φ₀`: `φ₀` is the limit of the isomorphisms on the piece `j`, also in the necks. **`IsoSeq.exists_isLimit`**: the limit exists.
* `IsLimit.punct_iff`, `IsLimit.floor`, `IsLimit.of_notMem`, `IsLimit.u`, `IsLimit.free`: the limit preserves the punctures, the floors, `a` up to the shifts, `u`, and the free special points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

/-- A strictly increasing map from `{0, …, T}` to `{0, …, T'}`: `e ≤ ν(e)` and `ν(e) + (T - e) ≤ T'`. -/
theorem strictMono_bounds {ν : ℕ → ℕ} {T T' : ℕ} (h : ∀ e ≤ T, ν e ≤ T') (hm : ∀ e f, e < f → f ≤ T → ν e < ν f) {e : ℕ} (he : e ≤ T) :
    e ≤ ν e ∧ ν e + (T - e) ≤ T' := by
  have key : ∀ k e, e + k ≤ T → ν e + k ≤ ν (e + k) := fun k => by
    induction k with
    | zero => intro e _; simp
    | succ k ih =>
      intro e hk
      have h1 := ih e (by omega)
      have h2 := hm (e + k) (e + (k + 1)) (by omega) hk
      omega
  constructor
  · have := key e 0 (by omega); rw [zero_add] at this; omega
  · have h1 := key (T - e) e (by omega)
    have h2 := h T le_rfl
    rw [show e + (T - e) = T by omega] at h1
    omega

/-- The level function has values in `(0, 1)` at the points of the floor which are not punctures, and only there. -/
theorem BuildingData.lev_mem_Ioo {X : NodedSurface} {B : BuildingData H X} (hB : B.IsShape) {i : ℕ} {l : ℝ} {x : X.S} :
    B.lev i l x ∈ Ioo (0 : ℝ) 1 ↔ B.floor x = i ∧ x ∉ B.punct := by
  rcases lt_trichotomy (B.floor x) i with h | h | h
  · rw [lev_of_lt h]; exact ⟨fun h1 => absurd h1.1 (lt_irrefl _), fun h1 => absurd h1.1 h.ne⟩
  · by_cases h1 : x ∈ B.posAll
    · rw [lev_of_pos h h1]; exact ⟨fun h2 => absurd h2.2 (lt_irrefl _), fun h2 => absurd (Or.inl h1) h2.2⟩
    by_cases h2 : x ∈ B.negAll
    · rw [lev_of_neg hB h h2]; exact ⟨fun h3 => absurd h3.1 (lt_irrefl _), fun h3 => absurd (Or.inr h2) h3.2⟩
    have h3 : x ∉ B.punct := fun h => h.elim h1 h2
    rw [lev_of_eq h h3]
    exact ⟨fun _ => ⟨h, h3⟩, fun _ => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩
  · rw [lev_of_gt h]; exact ⟨fun h1 => absurd h1.2 (lt_irrefl _), fun h1 => absurd h1.1 h.ne'⟩

open BuildingData BuildingLim

variable {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
  {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

namespace IsoSeq

variable (S : IsoSeq κ δ L L' J) {j : J}

/-! ## 1. The floors -/

section Floors

variable [T2Space Q] [CompactSpace Q]
include S

/-- Every floor contains a point which is not special, on a component which is not a trivial cylinder. -/
theorem exists_point {e : ℕ} (he : e ≤ B.top) : ∃ j, ∃ q : (X (S.p j)).S, q ∉ General.nodalPts (X (S.p j)) ∧ inc X (S.p j) q ∉ B.punct ∧
    ¬ B.IsTrivialCyl (inc X (S.p j) q) ∧ B.floor (inc X (S.p j) q) = e := by
  obtain ⟨⟨c, x⟩, hx, ht⟩ := S.isBuilding.nontrivial e he
  obtain ⟨j, rfl⟩ := S.p.surjective c
  have : LocallyConnectedSpace (NodedSurface.sigma X).S := ChartedSpace.locallyConnectedSpace E2 _
  have h1 := S.isBuilding.eventually_punct ⟨S.p j, x⟩
  have hop : IsOpen (connectedComponent (inc X (S.p j) x)) := isOpen_connectedComponent
  have h2 : ∀ᶠ y in 𝓝[≠] (inc X (S.p j) x), y ∈ connectedComponent (inc X (S.p j) x) := nhdsWithin_le_nhds (hop.mem_nhds mem_connectedComponent)
  have h3 : Tendsto (inc X (S.p j)) (𝓝[≠] x) (𝓝[≠] (inc X (S.p j) x)) :=
    ((continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).continuousAt (x := x)).continuousWithinAt.tendsto_nhdsWithin fun y hy h => hy (inc_injective X _ h)
  have := neBot_punctured x
  obtain ⟨y, ⟨a, b, c⟩, d⟩ := (h3.eventually (h1.and h2)).exists
  exact ⟨j, y, fun h => b (nodal_piece.2 h), a, fun h => ht (h.of_mem ((connectedComponent_eq d) ▸ mem_connectedComponent)), c.trans hx⟩

/-- **The floors of `B` and `B'` at a bounded distance.** -/
theorem exists_floor {e : ℕ} (he : e ≤ B.top) : ∃ e' ≤ B'.top, L'.g e' = L.g e ∧ ∃ d, Tendsto (fun n => L.s e n + S.shift n (L.g e) - L'.s e' n) 𝒰 (𝓝 d) := by
  obtain ⟨j, q, hq, hqp, ht, rfl⟩ := S.exists_point he
  obtain ⟨q', hq', h⟩ := S.exists_lim hq hqp ht
  have h1 := (Φ (S.p j)).lim_coord_self hq
  have h2 := h _ h1
  have h3 := L.floor_near _ _ q (Or.inl h1)
  have h4 := L'.floor_near _ _ q' (Or.inl h2)
  have h5 : L'.g (B'.floor (inc X' (S.p' j) q')) = L.g (B.floor (inc X (S.p j) q)) := by
    obtain ⟨n, k1, k2⟩ := (h3.and h4).exists
    rw [← k1, ← k2]; exact S.floor_φ n _
  refine ⟨_, S.isBuilding'.floor_le _, h5, _, ((L'.a_near _ _ q' hq' (Or.inl h2)).sub (L.a_near _ _ q hqp (Or.inl h1))).congr' ?_⟩
  filter_upwards [L.near_notMem_punct hqp (Or.inl h1), h3] with n k1 k2
  rw [S.a_φ n _ k1, k2]; ring

/-- **The levels of the floors correspond**, and the heights are equal. -/
theorem levels : B'.top = B.top ∧ ∀ e ≤ B.top, L'.g e = L.g e ∧ ∃ d, Tendsto (fun n => L.s e n + S.shift n (L.g e) - L'.s e n) 𝒰 (𝓝 d) := by
  have key : ∀ {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
      {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
      {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
      {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
      {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
      {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} (S : IsoSeq κ δ L L' J),
      ∃ ν : ℕ → ℕ, (∀ e ≤ B.top, ν e ≤ B'.top) ∧ (∀ e f, e < f → f ≤ B.top → ν e < ν f) ∧
        ∀ e ≤ B.top, L'.g (ν e) = L.g e ∧ ∃ d, Tendsto (fun n => L.s e n + S.shift n (L.g e) - L'.s (ν e) n) 𝒰 (𝓝 d) := by
    intro I I' _ _ X X' 𝒟 𝒟' Z Z' Φ Φ' B B' Bn Bn' L L' S
    choose! ν h1 h2 h3 using fun e (he : e ≤ B.top) => S.exists_floor he
    refine ⟨ν, h1, fun e f hef hf => ?_, fun e he => ⟨h2 e he, h3 e he⟩⟩
    have he : e ≤ B.top := hef.le.trans hf
    by_contra hcon
    push Not at hcon
    have h4 := L'.g_mono hcon (h1 e he)
    rw [h2 e he, h2 f hf] at h4
    have h5 : L.g e = L.g f := le_antisymm (L.g_mono hef.le hf) h4
    obtain ⟨d, hd⟩ := h3 e he
    obtain ⟨d', hd'⟩ := h3 f hf
    -- the levels `s'` move apart in the order of `s`
    have h6 : Tendsto (fun n => L'.s (ν f) n - L'.s (ν e) n) 𝒰 atTop := by
      refine ((L.s_tendsto hef hf h5).atTop_add (hd.sub hd')).congr fun n => ?_
      rw [h5]; ring
    rcases hcon.eq_or_lt with h7 | h7
    · rw [h7] at h6
      simp only [sub_self] at h6
      exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds h6
    · have h8 := L'.s_tendsto h7 (h1 e he) (by rw [h2 f hf, h2 e he, h5])
      have h9 := h6.atTop_add_atTop h8
      exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := (0 : ℝ))) (h9.congr fun n => by ring)
  obtain ⟨ν, h1, h2, h3⟩ := key S
  obtain ⟨ν', h1', h2', -⟩ := key S.symm
  have h4 := (strictMono_bounds h1 h2 (Nat.zero_le _)).2
  have h5 := (strictMono_bounds h1' h2' (Nat.zero_le _)).2
  have h6 : B'.top = B.top := by omega
  refine ⟨h6, fun e he => ?_⟩
  obtain ⟨a, b⟩ := strictMono_bounds h1 h2 he
  have h7 : ν e = e := by omega
  have := h3 e he
  rwa [h7] at this

/-- The shifts of the floors in the limit. -/
theorem exists_shift : ∃ d : ℕ → ℝ, ∀ e ≤ B.top, Tendsto (fun n => L.s e n + S.shift n (L.g e) - L'.s e n) 𝒰 (𝓝 (d e)) := by
  choose! d hd using fun e (he : e ≤ B.top) => (S.levels.2 e he).2
  exact ⟨d, hd⟩

end Floors

/-! ## 2. The limit of the isomorphisms -/

theorem posAll_φ (n : ι) (y : (Z n (S.p j)).S) : inc (Z' n) (S.p' j) ((S.φ n j).φ y) ∈ (Bn' n).posAll ↔ inc (Z n) (S.p j) y ∈ (Bn n).posAll := by
  rw [← S.f_inc, ← (S.rel n).posAll, posAll_pull]; rfl

theorem negAll_φ (n : ι) (y : (Z n (S.p j)).S) : inc (Z' n) (S.p' j) ((S.φ n j).φ y) ∈ (Bn' n).negAll ↔ inc (Z n) (S.p j) y ∈ (Bn n).negAll := by
  rw [← S.f_inc, ← (S.rel n).negAll, negAll_pull]; rfl

/-- The level functions along the isomorphisms. -/
theorem lev_φ (n : ι) (i : ℕ) (l : ℝ) (y : (Z n (S.p j)).S) :
    (Bn' n).lev i l (inc (Z' n) (S.p' j) ((S.φ n j).φ y)) = (Bn n).lev i (l - S.shift n i) (inc (Z n) (S.p j) y) := by
  have hf := S.floor_φ n y
  rcases lt_trichotomy ((Bn n).floor (inc (Z n) (S.p j) y)) i with h | h | h
  · rw [lev_of_lt h, lev_of_lt (hf ▸ h)]
  · by_cases h1 : inc (Z n) (S.p j) y ∈ (Bn n).posAll
    · rw [lev_of_pos h h1, lev_of_pos (hf.trans h) ((S.posAll_φ n y).2 h1)]
    by_cases h2 : inc (Z n) (S.p j) y ∈ (Bn n).negAll
    · rw [lev_of_neg (S.isShape n) h h2, lev_of_neg (S.isShape' n) (hf.trans h) ((S.negAll_φ n y).2 h2)]
    have h3 : inc (Z n) (S.p j) y ∉ (Bn n).punct := fun h => h.elim h1 h2
    rw [lev_of_eq h h3, lev_of_eq (hf.trans h) fun h' => h3 ((S.punct_φ n y).1 h'), S.a_φ n y h3, h]
    congr 1; ring
  · rw [lev_of_gt h, lev_of_gt (hf ▸ h)]

theorem sharp_φ (n : ι) (T : ℕ) (Γ : Set (EmbeddedLoop E Q)) (i : ℕ → ℕ) (l : ℕ → ℝ) (y : (Z n (S.p j)).S) :
    (Bn' n).sharp T Γ i l (inc (Z' n) (S.p' j) ((S.φ n j).φ y)) = (Bn n).sharp T Γ i (fun e => l e - S.shift n (i e)) (inc (Z n) (S.p j) y) :=
  Prod.ext (funext fun _ => S.lev_φ n _ _ y) (funext fun g => S.rd_φ n g.1 y)

/-- **The limit `φ₀` of the isomorphisms** on the piece `j`, with the shifts `d`. -/
structure IsLimit (d : ℕ → ℝ) (j : J) (φ₀ : (X (S.p j)).Iso (X' (S.p' j))) : Prop where
  marks : ∀ i, φ₀.φ (S.μ j i) = S.μ' j i
  near : ∀ t x, Near (Φ (S.p j)) t x → Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (t n)) (φ₀.φ x)
  necks : ∀ ε > 0, ε ≤ 1 → ∃ ρ > 0, ρ < 1 ∧ ∀ x : General.nodalPts (X (S.p j)), ∃ x' : General.nodalPts (X' (S.p' j)), φ₀.φ x.1 = x'.1 ∧
    ∀ᶠ n in 𝒰, MapsTo (S.φ n j).φ ((Φ (S.p j)).neckNbhd x ρ n) ((Φ' (S.p' j)).neckNbhd x' ε n)
  lev : ∀ e ≤ B.top, ∀ q, B'.lev e 0 (inc X' (S.p' j) (φ₀.φ q)) = B.lev e (-d e) (inc X (S.p j) q)

/-- **The isomorphisms converge**, on all pieces. -/
theorem exists_isLimit [T2Space Q] [CompactSpace Q] {d : ℕ → ℝ} (hd : ∀ e ≤ B.top, Tendsto (fun n => L.s e n + S.shift n (L.g e) - L'.s e n) 𝒰 (𝓝 (d e))) (j : J) :
    ∃ φ₀, S.IsLimit d j φ₀ := by
  obtain ⟨Γ, hf, hR, hΓ, hΓ'⟩ := S.exists_loops
  obtain ⟨htop, hg⟩ := S.levels
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  have hM := L.mapsTend (S.mem_μ j) (S.μ_notMem j) hB S.three_le S.pos S.isShape hΓ (l := fun e n => L'.s e n - S.shift n (L.g e)) (d := fun e => -d e)
    fun e he => ((hd e he).neg).congr fun n => by ring
  have hM' := L'.mapsTend (S.mem_μ' j) (S.symm.μ_notMem j) hB' S.three_le S.pos S.isShape' hΓ' (l := L'.s) (d := fun _ => 0) fun e _ => by
    simp only [sub_self]; exact tendsto_const_nhds
  have hst := hB.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ j) (h := S.μ_notMem j) fun e => -d e
  have hst' := hB'.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ' j) (h := S.symm.μ_notMem j) fun _ => 0
  rw [htop] at hM' hst'
  let D : IsoData (S.Ψ j) (S.Ψ' j) (fun n y => (Bn n).sharp B.top Γ L.g (fun e => L'.s e n - S.shift n (L.g e)) (inc (Z n) (S.p j) y))
      (fun y => B.sharp B.top Γ id (fun e => -d e) (inc X (S.p j) y)) (fun n y => (Bn' n).sharp B.top Γ L'.g (fun e => L'.s e n) (inc (Z' n) (S.p' j) y))
      fun y => B'.sharp B.top Γ id (fun _ => 0) (inc X' (S.p' j) y) :=
    { φ := fun n => S.ψ n j
      comm := Eventually.of_forall fun n y => by
        refine (S.sharp_φ n B.top Γ L'.g (fun e => L'.s e n) y).trans (Prod.ext (funext fun e => ?_) rfl)
        have h1 := (hg e (Nat.lt_succ_iff.1 e.2)).1
        simp only [sharp, h1]
      maps := hM
      maps' := hM'
      stable := hst
      stable' := hst' }
  obtain ⟨φ₀, h1, h2, h3⟩ := D.exists_limit_iso
  refine ⟨⟨φ₀.φ, φ₀.holo, fun i => i.elim0, φ₀.nodes⟩, fun i => φ₀.marked i, fun t x ht => ?_, h3, fun e he q => ?_⟩
  · rcases ht with ht | ⟨hx, ht⟩
    · exact Or.inl (h2 t x ht)
    · have hx' : φ₀.φ x ∈ General.nodalPts (X' (S.p' j)) := (mem_nodalPts_iso φ₀).2 hx
      have key : ∀ ε > 0, ε ≤ 1 → ∀ᶠ n in 𝒰, (S.φ n j).φ (t n) ∈ (S.Ψ' j).neckNbhd ⟨φ₀.φ x, hx'⟩ ε n := fun ε hε hε1 => by
        obtain ⟨ρ, hρ, -, h4⟩ := h3 ε hε hε1
        obtain ⟨x', h5, h6⟩ := h4 ⟨x, hx⟩
        obtain rfl : (⟨φ₀.φ x, hx'⟩ : General.nodalPts (X' (S.p' j))) = x' := Subtype.ext h5
        filter_upwards [h6, (S.Ψ j).mem_neckNbhd_of_esc (x := ⟨x, hx⟩) ht hρ] with n k1 k2 using k1 k2
      refine Or.inr ⟨hx', (key 1 one_pos le_rfl).mono fun n h => h.1, ?_, ?_⟩
      · refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)] with n h
        rw [dist_zero_right]; exact h.2.1.trans_le (min_le_left _ _)
      · refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)] with n h
        rw [dist_zero_right]; exact h.2.2.trans_le (min_le_left _ _)
  · exact congrFun (congrArg Prod.fst (h1 q)) ⟨e, Nat.lt_succ_iff.2 he⟩

namespace IsLimit

variable {S} {d : ℕ → ℝ} {φ₀ : (X (S.p j)).Iso (X' (S.p' j))} (h : S.IsLimit d j φ₀) [T2Space Q] [CompactSpace Q]
include h

theorem of_notMem {q : (X (S.p j)).S} (hq : inc X (S.p j) q ∉ B.punct) : inc X' (S.p' j) (φ₀.φ q) ∉ B'.punct ∧
    B'.floor (inc X' (S.p' j) (φ₀.φ q)) = B.floor (inc X (S.p j) q) ∧
    B'.a (inc X' (S.p' j) (φ₀.φ q)) = B.a (inc X (S.p j) q) + d (B.floor (inc X (S.p j) q)) := by
  have h1 := h.lev _ (S.isBuilding.floor_le (inc X (S.p j) q)) q
  have h2 := (lev_mem_Ioo S.isBuilding.isShape (l := -d (B.floor (inc X (S.p j) q)))).2 ⟨rfl, hq⟩
  rw [← h1] at h2
  obtain ⟨h3, h4⟩ := (lev_mem_Ioo S.isBuilding'.isShape).1 h2
  refine ⟨h4, h3, ?_⟩
  rw [lev_of_eq h3 h4, lev_of_eq rfl hq] at h1
  have := Real.sigmoid_injective h1
  linarith

theorem punct_iff {q : (X (S.p j)).S} : inc X' (S.p' j) (φ₀.φ q) ∈ B'.punct ↔ inc X (S.p j) q ∈ B.punct := by
  constructor
  · intro h1; by_contra h2; exact (h.of_notMem h2).1 h1
  · intro h1
    by_contra h2
    have h3 := (lev_mem_Ioo S.isBuilding'.isShape (l := 0)).2 ⟨rfl, h2⟩
    rw [h.lev _ ((S.isBuilding'.floor_le _).trans S.levels.1.le) q] at h3
    exact ((lev_mem_Ioo S.isBuilding.isShape).1 h3).2 h1

omit h [T2Space Q] [CompactSpace Q] in
/-- Near every point there are points which are not special. -/
theorem _root_.SFT.IsoSeq.eventually_notMem (S : IsoSeq κ δ L L' J) (q : (X (S.p j)).S) :
    ∀ᶠ y in 𝓝[≠] q, inc X (S.p j) y ∉ B.punct ∧ y ∉ General.nodalPts (X (S.p j)) ∧ B.floor (inc X (S.p j) y) = B.floor (inc X (S.p j) q) := by
  have h3 : Tendsto (inc X (S.p j)) (𝓝[≠] q) (𝓝[≠] (inc X (S.p j) q)) :=
    ((continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).continuousAt (x := q)).continuousWithinAt.tendsto_nhdsWithin fun y hy h => hy (inc_injective X _ h)
  exact (h3.eventually (S.isBuilding.eventually_punct _)).mono fun y h => ⟨h.1, fun h' => h.2.1 (nodal_piece.2 h'), h.2.2⟩

theorem tendsto_inc (q : (X (S.p j)).S) : Tendsto (fun y => inc X' (S.p' j) (φ₀.φ y)) (𝓝 q) (𝓝 (inc X' (S.p' j) (φ₀.φ q))) :=
  ((continuous_sigmaMk (σ := fun c => (X' c).S) (i := S.p' j)).comp φ₀.φ.continuous).tendsto q

theorem floor (q : (X (S.p j)).S) : B'.floor (inc X' (S.p' j) (φ₀.φ q)) = B.floor (inc X (S.p j) q) := by
  have : (𝓝[≠] q).NeBot := neBot_punctured q
  have h1 := (h.tendsto_inc q).eventually ((IsLocallyConstant.iff_eventually_eq _).1 S.isBuilding'.floor_const _)
  obtain ⟨y, ⟨a, -, b⟩, c⟩ := ((S.eventually_notMem q).and (mem_nhdsWithin_of_mem_nhds h1)).exists
  exact c.symm.trans ((h.of_notMem a).2.1.trans b)

theorem u {q : (X (S.p j)).S} (hq : inc X (S.p j) q ∉ B.punct) : B'.u (inc X' (S.p' j) (φ₀.φ q)) = B.u (inc X (S.p j) q) := by
  have key : ∀ {q : (X (S.p j)).S}, inc X (S.p j) q ∉ B.punct → q ∉ General.nodalPts (X (S.p j)) →
      B'.u (inc X' (S.p' j) (φ₀.φ q)) = B.u (inc X (S.p j) q) := fun {q} hq hn => by
    have h1 := (Φ (S.p j)).lim_coord_self hn
    have h2 := L'.u_near _ _ _ (h.of_notMem hq).1 (h.near _ q (Or.inl h1))
    refine tendsto_nhds_unique h2 ((L.u_near _ _ q hq (Or.inl h1)).congr' ?_)
    filter_upwards [L.near_notMem_punct hq (Or.inl h1)] with n k
    rw [← S.f_inc]; exact ((S.rel n).comm_u _ k).symm
  have : (𝓝[≠] q).NeBot := neBot_punctured q
  have h1 := (S.isBuilding'.continuousAt (h.of_notMem hq).1).2.tendsto.comp (h.tendsto_inc q)
  have h2 := (S.isBuilding.continuousAt hq).2.tendsto.comp ((continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).tendsto q)
  refine tendsto_nhds_unique (l := 𝓝[≠] q) (h1.mono_left nhdsWithin_le_nhds) ((h2.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [S.eventually_notMem q] with y hy using (key hy.1 hy.2.1).symm

/-- The free special points of each kind. -/
theorem free {A : ∀ {X : NodedSurface}, BuildingData H X → Set X.S} (hA : ∀ {X : NodedSurface} (B : BuildingData H X), A B ⊆ B.free)
    (h1 : ∀ n c y, inc (Z n) c y ∈ A (Bn n) ↔ ∃ z, inc X c z ∈ A B ∧ L.tr n c z = y) (h2 : ∀ n c y, inc (Z' n) c y ∈ A (Bn' n) ↔ ∃ z, inc X' c z ∈ A B' ∧ L'.tr n c z = y)
    (h3 : ∀ n y, inc (Z' n) (S.p' j) ((S.φ n j).φ y) ∈ A (Bn' n) ↔ inc (Z n) (S.p j) y ∈ A (Bn n)) (q : (X (S.p j)).S) :
    inc X' (S.p' j) (φ₀.φ q) ∈ A B' ↔ inc X (S.p j) q ∈ A B := by
  obtain ⟨n⟩ : Nonempty ι := 𝒰.neBot.nonempty
  have h4 : ∀ i, inc X (S.p j) (S.μ j i) ∈ B.free := fun i => (S.mem_μ j _).1 ⟨i, rfl⟩
  have h4' : ∀ i, inc X' (S.p' j) (S.μ' j i) ∈ B'.free := fun i => (S.mem_μ' j _).1 ⟨i, rfl⟩
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := (S.mem_μ' j _).2 (hA _ hq)
    obtain rfl : S.μ j i = q := φ₀.φ.injective ((h.marks i).trans hi)
    have h5 := (h2 n _ _).2 ⟨_, hi ▸ hq, rfl⟩
    rw [← S.tr_μ, h3, h1] at h5
    obtain ⟨z, hz, h6⟩ := h5
    exact L.tr_inj n _ (hA _ hz) (h4 i) h6 ▸ hz
  · intro hq
    obtain ⟨i, rfl⟩ := (S.mem_μ j _).2 (hA _ hq)
    have h5 := (h1 n _ _).2 ⟨_, hq, rfl⟩
    rw [← h3, S.tr_μ, h2] at h5
    obtain ⟨z, hz, h6⟩ := h5
    rw [h.marks]
    exact L'.tr_inj n _ (hA _ hz) (h4' i) h6 ▸ hz

end IsLimit

end IsoSeq

end SFT
