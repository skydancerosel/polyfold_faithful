import SFT.Building.NeckEmbedding

/-!
# Families of buildings which converge to a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10.1 and Theorem 3.2; the surfaces are treated as in HWZ,
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.2.

`X c`, `c ∈ I`, are noded surfaces, `Z_n c` families which degenerate to them (`GWMemoir.General.Degeneration`), `B` is a building on the disjoint union of
the `X c` and `B_n` on that of the `Z_n c`. The interface pairs of `B` are nodal pairs of the surfaces; in `B_n` some of them are glued, and then the floors on
both sides are parts of one floor of `B_n`.

## Main definitions

* `withMarks`, `degenWithMarks`: a surface, and a degenerating family, with marked points.
* **`BuildingLim`**: `B_n → B` along an ultrafilter. For every floor `j` of `B` there is a level `s_j(n)`, and `a_n - s_j(n) → a`, `u_n → u` on the floor `j`; the floor
  `j` is a part of the floor `g(j)` of `B_n`, and `s_{j+1}(n) - s_j(n) → ∞` if `g(j+1) = g(j)`. On the necks at interface pairs and at the punctures, with a coordinate `V_n`,
  `a_n + ε (T/2π) log |V_n| - s_j(n)` converges to a constant and `u_n` approaches the periodic orbit.
* `BuildingData.sharp`: the functions `lev B j (d j)` of the levels and the functions `f ∘ u`, as one map into a Hausdorff space.

## Main results

* **`BuildingLim.tendsto_lev`**, **`BuildingLim.tendsto_rd`**.
* **`BuildingLim.mapsTend`**: the maps `sharp` of `B_n` converge to that of `B` in the sense of `MapsTend`, thus also on the necks and at the punctures.
* **`IsBuilding.stableWith_sharp`**: with the map `sharp` all pieces are stable by components in the sense of the memoir.

With these the results of `GWMemoir/General/IsomorphismLimits.lean` and `LimitIsomorphism.lean` apply to buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Marked points -/

section Marks

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ}

/-- The surface `X` with the marked points `μ`. -/
abbrev withMarks (X : NodalSurface 0) (μ : Fin m ↪ X.S) (h : ∀ i, μ i ∉ General.nodalPts X) : NodalSurface m where
  S := X.S
  j := X.j
  marked := μ
  nodes := X.nodes
  finite_nodes := X.finite_nodes
  not_diag := X.not_diag
  disjoint := X.disjoint
  marked_not_nodal i p hp hi := h i ⟨p, hp, hi⟩
  connected := X.connected

variable {X : NodalSurface 0} {μ : Fin m ↪ X.S} {h : ∀ i, μ i ∉ General.nodalPts X}

theorem p1soHolChart_withMarks {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) : P1soHolChart (withMarks X μ h) φ :=
  ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩

theorem p1soHolChart_of_withMarks {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart (withMarks X μ h) φ) : P1soHolChart X φ :=
  ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩

/-- The discs, if the marked points are outside. -/
def disksWithMarks (𝒟 : SmallDiskStructure X) (h' : ∀ x i, μ i ∉ 𝒟.cdisk x 1) : SmallDiskStructure (withMarks X μ h) where
  chart := 𝒟.chart
  hol x := p1soHolChart_withMarks (𝒟.hol x)
  mem := 𝒟.mem
  zero := 𝒟.zero
  target := 𝒟.target
  disjoint := 𝒟.disjoint
  marked x i := by
    rintro ⟨z, hz, h1⟩
    exact h' x i (h1 ▸ SmallDiskStructure.pt_mem_cdisk (mem_closedBall_zero_iff.1 hz) (mem_closedBall_zero_iff.1 hz))

variable {𝒟 : SmallDiskStructure X} {h' : ∀ x i, μ i ∉ 𝒟.cdisk x 1} {Y : ι → NodalSurface 0}

/-- **A degenerating family with convergent marked points.** -/
def degenWithMarks (Φ : Degeneration 𝒰 𝒟 Y) (ν : ∀ n, Fin m ↪ (Y n).S) (hν : ∀ n i, ν n i ∉ General.nodalPts (Y n))
    (hl : ∀ i, Φ.Lim (fun n => ν n i) (μ i)) :
    Degeneration 𝒰 (disksWithMarks (h := h) 𝒟 h') (fun n => withMarks (Y n) (ν n) (hν n)) where
  Lim := Φ.Lim
  lim_congr := Φ.lim_congr
  lim_unique := Φ.lim_unique
  lim_notMem := Φ.lim_notMem
  coord := Φ.coord
  coords := Φ.coords
  coord_hol q hq := ⟨p1soHolChart_withMarks (Φ.coord_hol q hq).1, (Φ.coord_hol q hq).2⟩
  coords_hol q hq := (Φ.coords_hol q hq).mono fun _ h => ⟨p1soHolChart_withMarks h.1, h.2⟩
  lim_coords := Φ.lim_coords
  coords_lim := Φ.coords_lim
  c := Φ.c
  W := Φ.W
  c_partner := Φ.c_partner
  c_lim := Φ.c_lim
  W_hol x := (Φ.W_hol x).mono fun _ h => p1soHolChart_withMarks h
  W_target := Φ.W_target
  W_partner := Φ.W_partner
  W_disjoint := Φ.W_disjoint
  W_nodes := Φ.W_nodes
  lim_W := Φ.lim_W
  W_lim := Φ.W_lim
  lim_or_esc := Φ.lim_or_esc
  not_lim_esc := Φ.not_lim_esc
  lim_marked := hl

/-- Stability of a component of a piece with the free special points as marked points. -/
theorem isUnstable_withMarks {I : Type} [Finite I] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {X : I → NodalSurface 0}
    (B : BuildingData H (NodedSurface.sigma X)) {c : I} {m : ℕ} {μ : Fin m ↪ (X c).S} {h : ∀ i, μ i ∉ General.nodalPts (X c)}
    (hμ : ∀ z, z ∈ range μ ↔ inc X c z ∈ B.free) (p : (X c).S) :
    (withMarks (X c) μ h).IsUnstableComponent p ↔ B.IsUnstable (inc X c p) := by
  have h1 : (withMarks (X c) μ h).special = inc X c ⁻¹' B.free ∪ (X c).nodalPts :=
    congrArg (· ∪ (X c).nodalPts) (Set.ext hμ)
  have h2 := isUnstableOn_piece X B.free c p
  unfold NodalSurface.IsUnstableComponent
  rw [h1]
  exact h2

end Marks

/-! ## 2. Convergence of buildings -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

/-- `t_n → x`, or `x` is a nodal point and `t_n` escapes into the neck at `x`. -/
def Near {ι : Type} {𝒰 : Ultrafilter ι} {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface 0} (Φ : Degeneration 𝒰 𝒟 Y)
    (t : ∀ n, (Y n).S) (x : X.S) : Prop := Φ.Lim t x ∨ ∃ h : x ∈ General.nodalPts X, Φ.Esc ⟨x, h⟩ t

namespace BuildingData

variable {X : NodedSurface} (B : BuildingData H X)

/-- **The functions of the levels and of the orbits as one map**: for `j ≤ T` the level function of the floor `i j` with level `l j`, and the functions
`f ∘ u`, `f ∈ LoopFun Γ`. -/
def sharp (T : ℕ) (Γ : Set (EmbeddedLoop E Q)) (i : ℕ → ℕ) (l : ℕ → ℝ) (x : X.S) : (Fin (T + 1) → ℝ) × (LoopFun Γ → ℝ) :=
  (fun j => B.lev (i j) (l j) x, fun f => B.rd f.1 x)

variable {B} {κ : ℕ} {δ : OrbitsStar H → ℝ} [T2Space Q]

theorem IsBuilding.continuous_sharp (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {Γ : Set (EmbeddedLoop E Q)} (hΓ : B.HasLoops Γ) (T : ℕ)
    (i : ℕ → ℕ) (l : ℕ → ℝ) : Continuous (B.sharp T Γ i l) :=
  (continuous_pi fun _ => hB.continuous_lev hκ hδ _ _).prodMk (continuous_pi fun f => hB.continuous_rd hκ hδ hΓ f)

/-- **With the map `sharp` all pieces are stable by components.** -/
theorem IsBuilding.stableWith_sharp [CompactSpace Q] {I : Type} [Finite I] {X : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma X)}
    (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {Γ : Set (EmbeddedLoop E Q)} (hf : Γ.Finite) (hR : ∀ γ ∈ Γ, IsReebLoop H γ) {c : I} {m : ℕ}
    {μ : Fin m ↪ (X c).S} {h : ∀ i, μ i ∉ General.nodalPts (X c)} (hμ : ∀ z, z ∈ range μ ↔ inc X c z ∈ B.free) (l : ℕ → ℝ) :
    StableWith (withMarks (X c) μ h) fun z => B.sharp B.top Γ id l (inc X c z) := by
  intro p hp
  by_contra hcon
  push Not at hcon
  have hc : ∀ y ∈ connectedComponent (inc X c p), B.sharp B.top Γ id l y = B.sharp B.top Γ id l (inc X c p) := by
    rw [connectedComponent_inc]
    rintro _ ⟨y, hy, rfl⟩
    exact hcon y hy
  have h1 := hB.isTrivialCyl_of_rd hκ hδ hf hR ((isUnstable_withMarks B hμ p).1 hp) fun f y hy => congrFun (congrArg Prod.snd (hc y hy)) f
  have h2 := hB.floor_le (inc X c p)
  obtain ⟨y, hy, hne⟩ := h1.exists_lev_ne hB.isShape rfl (l (B.floor (inc X c p)))
  exact hne (congrFun (congrArg Prod.fst (hc y hy)) ⟨B.floor (inc X c p), by omega⟩)

end BuildingData

section Lim

open BuildingData

variable {ι : Type} {𝒰 : Ultrafilter ι} {I : Type} [Finite I] {X : I → NodalSurface 0} {𝒟 : ∀ c, SmallDiskStructure (X c)}
  {Z : ι → I → NodalSurface 0}

/-- **The buildings `B_n` converge to `B`.** -/
structure BuildingLim (Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c) (B : BuildingData H (NodedSurface.sigma X))
    (Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))) where
  /-- the free special points of `B_n` -/
  tr : ∀ n c, (X c).S → (Z n c).S
  free_disc : ∀ c x z, inc X c z ∈ B.free → z ∉ (𝒟 c).cdisk x 1
  tr_inj : ∀ n c, InjOn (tr n c) {z | inc X c z ∈ B.free}
  tr_nodal : ∀ n c z, inc X c z ∈ B.free → tr n c z ∉ General.nodalPts (Z n c)
  tr_lim : ∀ c z, inc X c z ∈ B.free → (Φ c).Lim (fun n => tr n c z) z
  neg_iff : ∀ n c y, inc (Z n) c y ∈ (Bn n).neg ↔ ∃ z, inc X c z ∈ B.neg ∧ tr n c z = y
  mark_iff : ∀ n c y, inc (Z n) c y ∈ (Bn n).mark ↔ ∃ z, inc X c z ∈ B.mark ∧ tr n c z = y
  pos_iff : ∀ n c y, inc (Z n) c y ∈ (Bn n).pos ↔ ∃ z, inc X c z ∈ B.pos ∧ tr n c z = y
  /-- the floor `j` of `B` is a part of the floor `g j` of `B_n` -/
  g : ℕ → ℕ
  g_zero : g 0 = 0
  g_succ : ∀ j < B.top, g (j + 1) = g j ∨ g (j + 1) = g j + 1
  g_top : ∀ᶠ n in 𝒰, (Bn n).top = g B.top
  /-- the level of the floor `j` -/
  s : ℕ → ι → ℝ
  s_succ : ∀ j < B.top, g (j + 1) = g j → Tendsto (fun n => s (j + 1) n - s j n) 𝒰 atTop
  floor_near : ∀ c t x, Near (Φ c) t x → ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) c (t n)) = g (B.floor (inc X c x))
  a_near : ∀ c t x, inc X c x ∉ B.punct → Near (Φ c) t x →
    Tendsto (fun n => (Bn n).a (inc (Z n) c (t n)) - s (B.floor (inc X c x)) n) 𝒰 (𝓝 (B.a (inc X c x)))
  u_near : ∀ c t x, inc X c x ∉ B.punct → Near (Φ c) t x →
    Tendsto (fun n => (Bn n).u (inc (Z n) c (t n))) 𝒰 (𝓝 (B.u (inc X c x)))
  punct_near : ∀ c t x, Near (Φ c) t x → (∀ᶠ n in 𝒰, inc (Z n) c (t n) ∈ (Bn n).punct) → inc X c x ∈ B.punct ∧
    (∀ ε, B.IsSign (inc X c x) ε → ∀ᶠ n in 𝒰, (Bn n).IsSign (inc (Z n) c (t n)) ε) ∧
    ∀ᶠ n in 𝒰, (Bn n).orbit (inc (Z n) c (t n)) = B.orbit (inc X c x)
  /-- an interface pair which is not glued separates floors of `B_n` -/
  glue : ∀ c (x : General.nodalPts (X c)), B.IsIface (inc X c x.1) (inc X c (partner x).1) →
    g (B.floor (inc X c x.1) + 1) = g (B.floor (inc X c x.1)) → ∀ᶠ n in 𝒰, (Φ c).c x n ≠ 0
  /-- the coordinates at the punctures -/
  V : ∀ c, (X c).S → ∀ n, OpenPartialHomeomorph (Z n c).S ℂ
  V_nodal : ∀ c (x : General.nodalPts (X c)), V c x.1 = (Φ c).W x
  V_hol : ∀ c x, inc X c x ∈ B.neg ∪ B.pos → ∀ᶠ n in 𝒰, P1soHolChart (Z n c) (V c x n) ∧ ball 0 1 ⊆ (V c x n).target ∧
    (V c x n).symm 0 = tr n c x
  V_lim : ∀ c x, inc X c x ∈ B.neg ∪ B.pos → ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 0) → (Φ c).Lim (fun n => (V c x n).symm (ζ n)) x
  lim_V : ∀ c x, inc X c x ∈ B.neg ∪ B.pos → ∀ t, (Φ c).Lim t x → (∀ᶠ n in 𝒰, t n ∈ (V c x n).source) ∧
    Tendsto (fun n => V c x n (t n)) 𝒰 (𝓝 0)
  a_punct : ∀ c x ε, B.IsSign (inc X c x) ε → ∀ P : orbits H, B.orbit (inc X c x) = some P → ∃ κ : ℝ, ∀ t, Near (Φ c) t x →
    (∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).punct) →
    Tendsto (fun n => (Bn n).a (inc (Z n) c (t n)) + ε * (P.1.T / (2 * Real.pi)) * Real.log ‖V c x n (t n)‖ - s (B.floor (inc X c x)) n) 𝒰 (𝓝 κ)
  u_punct : ∀ c x, inc X c x ∈ B.punct → ∀ P : orbits H, B.orbit (inc X c x) = some P → ∀ γ ∈ P.1.reps, ∀ U, IsOpen U → range γ.1 ⊆ U →
    ∀ t, Near (Φ c) t x → (∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).punct) → ∀ᶠ n in 𝒰, (Bn n).u (inc (Z n) c (t n)) ∈ U

namespace BuildingLim

variable {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {B : BuildingData H (NodedSurface.sigma X)}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} (L : BuildingLim Φ B Bn)
include L

/-! ### The floors and their levels -/

theorem g_mono {j e : ℕ} (h : j ≤ e) (he : e ≤ B.top) : L.g j ≤ L.g e := by
  induction e, h using Nat.le_induction with
  | base => rfl
  | succ e h ih =>
    have := ih (by omega)
    rcases L.g_succ e (by omega) with h1 | h1 <;> omega

/-- The levels of the parts of one floor of `B_n` move apart. -/
theorem s_tendsto {j e : ℕ} (h : j < e) (he : e ≤ B.top) (hg : L.g j = L.g e) : Tendsto (fun n => L.s e n - L.s j n) 𝒰 atTop := by
  induction e, h using Nat.le_induction with
  | base => exact L.s_succ j (by omega) hg.symm
  | succ e h ih =>
    have h1 := L.g_mono (show j ≤ e by omega) (by omega)
    have h2 := L.g_mono (show e ≤ e + 1 by omega) he
    have h3 : L.g (e + 1) = L.g e := by omega
    exact ((ih (by omega) (by omega)).atTop_add_atTop (L.s_succ e (by omega) h3)).congr fun n => by ring

variable {c : I} {t : ∀ n, (Z n c).S} {x : (X c).S} {j e : ℕ} {y l : ι → ℝ} {a d : ℝ}

theorem sigmoid_top (hje : j ≤ e) (he : e ≤ B.top) (hg : L.g j = L.g e) (hy : Tendsto (fun n => y n - L.s e n) 𝒰 atTop)
    (hl : Tendsto (fun n => l n - L.s j n) 𝒰 (𝓝 d)) : Tendsto (fun n => Real.sigmoid (y n - l n)) 𝒰 (𝓝 1) := by
  refine Real.tendsto_sigmoid_atTop.comp ?_
  rcases hje.eq_or_lt with rfl | h
  · exact (hy.atTop_add hl.neg).congr fun n => by ring
  · exact ((hy.atTop_add_atTop (L.s_tendsto h he hg)).atTop_add hl.neg).congr fun n => by ring

theorem sigmoid_bot (hje : e ≤ j) (hj : j ≤ B.top) (hg : L.g j = L.g e) (hy : Tendsto (fun n => y n - L.s e n) 𝒰 atBot)
    (hl : Tendsto (fun n => l n - L.s j n) 𝒰 (𝓝 d)) : Tendsto (fun n => Real.sigmoid (y n - l n)) 𝒰 (𝓝 0) := by
  refine Real.tendsto_sigmoid_atBot.comp ?_
  rcases hje.eq_or_lt with rfl | h
  · exact (hy.atBot_add hl.neg).congr fun n => by ring
  · refine ((hy.atBot_add_atBot (tendsto_neg_atTop_atBot.comp (L.s_tendsto h hj hg.symm))).atBot_add hl.neg).congr fun n => ?_
    simp only [comp_apply]; ring

/-- The function `σ(a - l)` for levels `l_n` at a bounded distance from the level of the floor `j`. -/
theorem sigmoid_lim (hj : j ≤ B.top) (he : e ≤ B.top) (hg : L.g j = L.g e) (hy : Tendsto (fun n => y n - L.s e n) 𝒰 (𝓝 a))
    (hl : Tendsto (fun n => l n - L.s j n) 𝒰 (𝓝 d)) :
    Tendsto (fun n => Real.sigmoid (y n - l n)) 𝒰 (𝓝 (if j < e then 1 else if e < j then 0 else Real.sigmoid (a - d))) := by
  rcases lt_trichotomy j e with h | rfl | h
  · rw [if_pos h]
    refine Real.tendsto_sigmoid_atTop.comp ?_
    exact (((L.s_tendsto h he hg).atTop_add hy).atTop_add hl.neg).congr fun n => by ring
  · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    exact (analyticAt_sigmoid.continuousAt.tendsto.comp (hy.sub hl)).congr fun n => by simp only [comp_apply]; congr 1; ring
  · rw [if_neg (by omega), if_pos h]
    refine Real.tendsto_sigmoid_atBot.comp ?_
    refine (((tendsto_neg_atTop_atBot.comp (L.s_tendsto h hj hg.symm)).atBot_add hy).atBot_add hl.neg).congr fun n => ?_
    simp only [comp_apply]; ring

/-! ### Punctures -/

/-- The coordinate at a puncture tends to `0`. -/
theorem tendsto_V (hx : inc X c x ∈ B.punct) (ht : Near (Φ c) t x) : Tendsto (fun n => L.V c x n (t n)) 𝒰 (𝓝 0) := by
  rcases ht with ht | ⟨h, ht⟩
  · refine (L.lim_V c x ?_ t ht).2
    have h1 := (Φ c).lim_notMem ht
    rcases hx with (hx | ⟨z', hx⟩) | (hx | ⟨z', hx⟩)
    · exact Or.inr hx
    · exact absurd (nodal_piece.1 hx.mem_nodalPts.1) h1
    · exact Or.inl hx
    · exact absurd (nodal_piece.1 hx.mem_nodalPts.2) h1
  · rw [L.V_nodal c ⟨x, h⟩]; exact ht.2.1

omit L in
/-- The nodal point with coordinate `0` of a neck which is not glued. -/
theorem _root_.SFT.esc_zero {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface 0} (Φ : Degeneration 𝒰 𝒟 Y) (x : General.nodalPts X)
    (h : ∀ᶠ n in 𝒰, Φ.c x n = 0) : Φ.Esc x (fun n => (Φ.W x n).symm 0) ∧ ∀ᶠ n in 𝒰, (0 : ℂ) ∈ (Φ.W x n).target := by
  have h1 : ∀ᶠ n in 𝒰, (0 : ℂ) ∈ (Φ.W x n).target := by
    filter_upwards [h, Φ.W_target x] with n h2 h3 using (h3 0).2 ⟨by simp, Or.inl h2⟩
  refine ⟨⟨h1.mono fun n h => (Φ.W x n).map_target h, tendsto_const_nhds.congr' (h1.mono fun n h => ((Φ.W x n).right_inv h).symm),
    tendsto_const_nhds.congr' (h.mono fun n h => ?_)⟩, h1⟩
  change _ = Φ.c x n / _
  rw [h, zero_div]

/-- **At an interface pair which is not glued there is an interface pair of `B_n`.** -/
theorem isIface_of_zero {x : General.nodalPts (X c)} (h : ∀ᶠ n in 𝒰, (Φ c).c x n = 0) (hx : B.IsIface (inc X c x.1) (inc X c (partner x).1))
    (hB : B.IsShape) :
    ∀ᶠ n in 𝒰, (Bn n).IsIface (inc (Z n) c (((Φ c).W x n).symm 0)) (inc (Z n) c (((Φ c).W (partner x) n).symm 0)) := by
  have h' : ∀ᶠ n in 𝒰, (Φ c).c (partner x) n = 0 := h.mono fun n h => ((Φ c).c_partner x n).trans h
  have h1 := L.floor_near c _ _ (Or.inr ⟨x.2, (esc_zero (Φ c) x h).1⟩)
  have h2 := L.floor_near c _ _ (Or.inr ⟨(partner x).2, (esc_zero (Φ c) (partner x) h').1⟩)
  have h3 : L.g (B.floor (inc X c x.1) + 1) = L.g (B.floor (inc X c x.1)) + 1 := by
    have h4 := hB.floor_le (inc X c (partner x).1)
    rw [hx.2] at h4
    refine (L.g_succ _ (by omega)).resolve_left fun h5 => ?_
    obtain ⟨n, h6, h7⟩ := (h.and (L.glue c x hx h5)).exists
    exact h7 h6
  filter_upwards [h, h1, h2, (Φ c).W_nodes] with n k0 k1 k2 k3
  refine ⟨⟨c, _, (k3 _).2 ⟨x, k0, rfl⟩, rfl⟩, ?_⟩
  rw [k1, k2, hx.2, h3]

omit L in
/-- An interface pair of `B` in terms of one of its points. -/
theorem _root_.SFT.BuildingData.IsIface.piece {z z' : (NodedSurface.sigma X).S} (h : B.IsIface z z') : ∃ c, ∃ x : General.nodalPts (X c),
    z = inc X c x.1 ∧ z' = inc X c (partner x).1 := mem_nodes_sigma.1 h.1

/-- **The coordinate at a puncture vanishes at punctures only.** -/
theorem V_ne_zero (hB : B.IsShape) (hx : inc X c x ∈ B.punct) (ht : Near (Φ c) t x) (hp : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).punct) :
    ∀ᶠ n in 𝒰, L.V c x n (t n) ≠ 0 := by
  by_contra hcon
  have h0 : ∀ᶠ n in 𝒰, L.V c x n (t n) = 0 := (Ultrafilter.eventually_not.2 hcon).mono fun n h => not_not.1 h
  by_cases hn : x ∈ General.nodalPts (X c)
  · have ht' : (Φ c).Esc ⟨x, hn⟩ t := by
      rcases ht with ht | ⟨h, ht⟩
      · exact absurd hn ((Φ c).lim_notMem ht)
      · exact ht
    have h1 : ∀ᶠ n in 𝒰, (Φ c).W ⟨x, hn⟩ n (t n) = 0 := by rwa [L.V_nodal c ⟨x, hn⟩] at h0
    have h2 : ∀ᶠ n in 𝒰, (Φ c).c ⟨x, hn⟩ n = 0 := by
      filter_upwards [h1, ht'.1, (Φ c).W_target ⟨x, hn⟩] with n k1 k2 k3
      have k4 := (k3 _).1 (((Φ c).W ⟨x, hn⟩ n).map_source k2)
      rw [k1, norm_zero] at k4
      exact k4.2.resolve_right (not_lt.2 (norm_nonneg _))
    have h3 : ∀ᶠ n in 𝒰, t n = ((Φ c).W ⟨x, hn⟩ n).symm 0 := by
      filter_upwards [h1, ht'.1] with n k1 k2
      rw [← k1, ((Φ c).W ⟨x, hn⟩ n).left_inv k2]
    have hfree : inc X c x ∉ B.neg ∪ B.pos := fun h => Set.disjoint_left.1 hB.free_nodal
      (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (nodal_piece.2 hn)
    have key : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∈ (Bn n).punct := by
      rcases hx with (hx | ⟨z', hx⟩) | (hx | ⟨z', hx⟩)
      · exact absurd (Or.inr hx) hfree
      · have h4 : z' = inc X c (partner ⟨x, hn⟩).1 := by
          obtain ⟨c', y, h5, h6⟩ := hx.piece
          obtain rfl : c = c' := congrArg Sigma.fst h5
          obtain rfl : y = ⟨x, hn⟩ := Subtype.ext (inc_injective X c h5).symm
          exact h6
        subst h4
        filter_upwards [L.isIface_of_zero h2 hx hB, h3] with n k1 k2
        rw [k2]; exact Or.inl (Or.inr ⟨_, k1⟩)
      · exact absurd (Or.inl hx) hfree
      · have h4 : z' = inc X c (partner ⟨x, hn⟩).1 := by
          obtain ⟨c', y, h5, h6⟩ := hx.piece
          obtain rfl : c = c' := congrArg Sigma.fst h6
          have h7 : (⟨x, hn⟩ : General.nodalPts (X c)) = partner y := Subtype.ext (inc_injective X c h6)
          rw [h7, partner_partner]; exact h5
        subst h4
        have h8 := L.isIface_of_zero (x := partner ⟨x, hn⟩) (h2.mono fun n h => ((Φ c).c_partner _ n).trans h) (by rwa [partner_partner]) hB
        rw [partner_partner] at h8
        filter_upwards [h8, h3] with n k1 k2
        rw [k2]; exact Or.inr (Or.inr ⟨_, k1⟩)
    obtain ⟨n, k1, k2⟩ := (key.and hp).exists
    exact k2 k1
  · have ht' : (Φ c).Lim t x := ht.resolve_right fun ⟨h, _⟩ => hn h
    have hfree : inc X c x ∈ B.neg ∪ B.pos := by
      rcases hx with (hx | ⟨z', hx⟩) | (hx | ⟨z', hx⟩)
      · exact Or.inr hx
      · exact absurd (nodal_piece.1 hx.mem_nodalPts.1) hn
      · exact Or.inl hx
      · exact absurd (nodal_piece.1 hx.mem_nodalPts.2) hn
    obtain ⟨n, k1, k2, ⟨-, -, k3⟩, k4⟩ := (h0.and ((L.lim_V c x hfree t ht').1.and ((L.V_hol c x hfree).and hp))).exists
    have k5 : t n = L.tr n c x := by rw [← k3, ← k1, (L.V c x n).left_inv k2]
    refine k4 ?_
    rw [k5]
    exact hfree.elim (fun h => Or.inr (Or.inl ((L.neg_iff n c _).2 ⟨x, h, rfl⟩))) fun h => Or.inl (Or.inl ((L.pos_iff n c _).2 ⟨x, h, rfl⟩))

/-- **At a puncture the level tends to `ε ∞`** relatively to that of its floor. -/
theorem tendsto_puncture {ε : ℝ} (hx : B.IsSign (inc X c x) ε) (hB : B.IsShape)
    (ht : Near (Φ c) t x) (hp : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).punct) :
    Tendsto (fun n => ε * ((Bn n).a (inc (Z n) c (t n)) - L.s (B.floor (inc X c x)) n)) 𝒰 atTop := by
  have hV := L.V_ne_zero hB hx.mem ht hp
  obtain ⟨P, hP⟩ := hB.exists_orbit hx.mem
  obtain ⟨κ, h1⟩ := L.a_punct c x ε hx P hP
  have h2 := h1 t ht hp
  have hT : 0 < P.1.T / (2 * Real.pi) := div_pos P.1.T_pos (by positivity)
  have h3 : Tendsto (fun n => Real.log ‖L.V c x n (t n)‖) 𝒰 atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hV.mono fun n h => norm_pos_iff.2 h⟩)
    have := (L.tendsto_V hx.mem ht).norm
    rwa [norm_zero] at this
  have h4 : ε * ε = 1 := by rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  refine (((tendsto_neg_atBot_atTop.comp h3).const_mul_atTop hT).atTop_add (h2.const_mul ε)).congr fun n => ?_
  simp only [comp_apply]
  linear_combination (P.1.T / (2 * Real.pi) * Real.log ‖L.V c x n (t n)‖) * h4

/-! ### The functions of the levels and of the orbits -/

/-- The value of a level function at points with a sign. -/
theorem tendsto_lev_sign (hBn : ∀ n, (Bn n).IsShape) (hfl : ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) c (t n)) = L.g j) {ε : ℝ}
    (h : ∀ᶠ n in 𝒰, (Bn n).IsSign (inc (Z n) c (t n)) ε) :
    Tendsto (fun n => (Bn n).lev (L.g j) (l n) (inc (Z n) c (t n))) 𝒰 (𝓝 (if ε = 1 then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h, hfl] with n k1 k2
  rcases k1 with ⟨k1, rfl⟩ | ⟨k1, rfl⟩
  · rw [if_pos rfl, lev_of_pos k2 k1]
  · rw [if_neg (by norm_num), lev_of_neg (hBn n) k2 k1]

theorem tendsto_lev_pos (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsShape) (hg : L.g j = L.g (B.floor (inc X c x))) (hx : inc X c x ∈ B.posAll)
    (hj : j ≤ B.floor (inc X c x)) (hl : Tendsto (fun n => l n - L.s j n) 𝒰 (𝓝 d)) (ht : Near (Φ c) t x) :
    Tendsto (fun n => (Bn n).lev (L.g j) (l n) (inc (Z n) c (t n))) 𝒰 (𝓝 1) := by
  have hfl : ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) c (t n)) = L.g j := (L.floor_near c t x ht).mono fun n h => h.trans hg.symm
  have hs : B.IsSign (inc X c x) 1 := Or.inl ⟨hx, rfl⟩
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (𝒰 : Filter ι)) fun n => em (inc (Z n) c (t n) ∈ (Bn n).punct)) with h | h
  · have := L.tendsto_lev_sign (l := l) hBn hfl ((L.punct_near c t x ht h).2.1 1 hs)
    rwa [if_pos rfl] at this
  · have h1 := L.tendsto_puncture hs hB ht h
    simp only [one_mul] at h1
    refine (L.sigmoid_top hj (hB.floor_le _) hg h1 hl).congr' ?_
    filter_upwards [hfl, h] with n k1 k2 using (lev_of_eq k1 k2).symm

theorem tendsto_lev_neg (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsShape) (hg : L.g j = L.g (B.floor (inc X c x))) (hx : inc X c x ∈ B.negAll)
    (hj : B.floor (inc X c x) ≤ j) (hj' : j ≤ B.top) (hl : Tendsto (fun n => l n - L.s j n) 𝒰 (𝓝 d)) (ht : Near (Φ c) t x) :
    Tendsto (fun n => (Bn n).lev (L.g j) (l n) (inc (Z n) c (t n))) 𝒰 (𝓝 0) := by
  have hfl : ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) c (t n)) = L.g j := (L.floor_near c t x ht).mono fun n h => h.trans hg.symm
  have hs : B.IsSign (inc X c x) (-1) := Or.inr ⟨hx, rfl⟩
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (𝒰 : Filter ι)) fun n => em (inc (Z n) c (t n) ∈ (Bn n).punct)) with h | h
  · have := L.tendsto_lev_sign (l := l) hBn hfl ((L.punct_near c t x ht h).2.1 (-1) hs)
    rwa [if_neg (by norm_num)] at this
  · have h1 := tendsto_neg_atTop_atBot.comp (L.tendsto_puncture hs hB ht h)
    refine (L.sigmoid_bot (y := fun n => (Bn n).a (inc (Z n) c (t n))) hj hj' hg (h1.congr fun n => ?_) hl).congr' ?_
    · simp only [comp_apply]; ring
    filter_upwards [hfl, h] with n k1 k2 using (lev_of_eq k1 k2).symm

/-- **The level functions converge**, on the core, on the necks and at the punctures. -/
theorem tendsto_lev (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsShape) (hj : j ≤ B.top) (hl : Tendsto (fun n => l n - L.s j n) 𝒰 (𝓝 d))
    (ht : Near (Φ c) t x) : Tendsto (fun n => (Bn n).lev (L.g j) (l n) (inc (Z n) c (t n))) 𝒰 (𝓝 (B.lev j d (inc X c x))) := by
  have hfl := L.floor_near c t x ht
  have he := hB.floor_le (inc X c x)
  rcases lt_trichotomy (L.g (B.floor (inc X c x))) (L.g j) with hg | hg | hg
  · have h1 : B.floor (inc X c x) < j := by
      by_contra h
      exact absurd (L.g_mono (not_lt.1 h) he) (by omega)
    rw [lev_of_lt h1]
    exact tendsto_const_nhds.congr' (hfl.mono fun n h => (lev_of_lt (h ▸ hg)).symm)
  swap
  · have h1 : j < B.floor (inc X c x) := by
      by_contra h
      exact absurd (L.g_mono (not_lt.1 h) hj) (by omega)
    rw [lev_of_gt h1]
    exact tendsto_const_nhds.congr' (hfl.mono fun n h => (lev_of_gt (h ▸ hg)).symm)
  have hflj : ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) c (t n)) = L.g j := hfl.mono fun n h => h.trans hg
  by_cases hx : inc X c x ∈ B.punct
  swap
  · have hp : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).punct := Ultrafilter.eventually_not.2 fun h => hx (L.punct_near c t x ht h).1
    have h1 := L.sigmoid_lim hj he hg.symm (L.a_near c t x hx ht) hl
    have h2 : B.lev j d (inc X c x) = if j < B.floor (inc X c x) then 1 else if B.floor (inc X c x) < j then 0 else Real.sigmoid (B.a (inc X c x) - d) := by
      rcases lt_trichotomy (B.floor (inc X c x)) j with h | h | h
      · rw [lev_of_lt h, if_neg (by omega), if_pos h]
      · rw [lev_of_eq h hx, if_neg (by omega), if_neg (by omega)]
      · rw [lev_of_gt h, if_pos h]
    rw [h2]
    refine h1.congr' ?_
    filter_upwards [hflj, hp] with n k1 k2 using (lev_of_eq k1 k2).symm
  rcases hx with hx | hx
  · rcases le_or_gt j (B.floor (inc X c x)) with h | h
    · have h1 : B.lev j d (inc X c x) = 1 := by
        rcases h.eq_or_lt with h | h
        · exact lev_of_pos h.symm hx
        · exact lev_of_gt h
      rw [h1]; exact L.tendsto_lev_pos hB hBn hg.symm hx h hl ht
    · -- the partner, on the next floor, lies in the same neck
      rw [lev_of_lt h]
      rcases hx with hx | ⟨z', hx⟩
      · exact absurd (hB.floor_pos _ hx) (by omega)
      obtain ⟨c', y, h5, h6⟩ := hx.piece
      obtain rfl : c = c' := congrArg Sigma.fst h5
      obtain rfl : x = y.1 := inc_injective X c h5
      subst h6
      have h7 : L.g (B.floor (inc X c y.1) + 1) = L.g (B.floor (inc X c y.1)) := by
        have h8 := L.g_mono (show B.floor (inc X c y.1) ≤ B.floor (inc X c y.1) + 1 by omega) (by omega)
        have h9 := L.g_mono (show B.floor (inc X c y.1) + 1 ≤ j by omega) hj
        omega
      have ht' : Near (Φ c) t (partner y).1 := by
        rcases ht with ht | ⟨h, ht⟩
        · exact absurd y.2 ((Φ c).lim_notMem ht)
        · exact Or.inr ⟨(partner y).2, (Φ c).esc_partner ht (L.glue c y hx h7)⟩
      exact L.tendsto_lev_neg hB hBn (by rw [hx.2, h7, hg]) (Or.inr ⟨_, hx⟩) (by rw [hx.2]; omega) hj hl ht'
  · rcases le_or_gt (B.floor (inc X c x)) j with h | h
    · have h1 : B.lev j d (inc X c x) = 0 := by
        rcases h.eq_or_lt with h | h
        · exact lev_of_neg hB h hx
        · exact lev_of_lt h
      rw [h1]; exact L.tendsto_lev_neg hB hBn hg.symm hx h hj hl ht
    · rw [lev_of_gt h]
      rcases hx with hx | ⟨z', hx⟩
      · exact absurd (hB.floor_neg _ hx) (by omega)
      obtain ⟨c', y, h5, h6⟩ := hx.piece
      obtain rfl : c = c' := congrArg Sigma.fst h6
      obtain rfl : x = (partner y).1 := inc_injective X c h6
      subst h5
      have h7 : L.g (B.floor (inc X c y.1) + 1) = L.g (B.floor (inc X c y.1)) := by
        have h8 := L.g_mono (show B.floor (inc X c y.1) ≤ B.floor (inc X c y.1) + 1 by omega) (hx.2 ▸ he)
        have h9 := L.g_mono (show j ≤ B.floor (inc X c y.1) by have := hx.2; omega) (by have := hx.2; omega)
        rw [hx.2] at hg
        omega
      have ht' : Near (Φ c) t y.1 := by
        rcases ht with ht | ⟨h, ht⟩
        · exact absurd (partner y).2 ((Φ c).lim_notMem ht)
        · have := (Φ c).esc_partner ht ((L.glue c y hx h7).mono fun n h => by rwa [(Φ c).c_partner])
          rw [partner_partner] at this
          exact Or.inr ⟨y.2, this⟩
      exact L.tendsto_lev_pos hB hBn (by rw [← h7, ← hx.2, hg]) (Or.inr ⟨_, hx⟩) (by have := hx.2; omega) hl ht'

/-- **The functions `f ∘ u` converge**, also at the punctures. -/
theorem tendsto_rd {Γ : Set (EmbeddedLoop E Q)} (f : LoopFun Γ) (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsShape) (hΓ : B.HasLoops Γ)
    (ht : Near (Φ c) t x) : Tendsto (fun n => (Bn n).rd f.1 (inc (Z n) c (t n))) 𝒰 (𝓝 (B.rd f.1 (inc X c x))) := by
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (𝒰 : Filter ι)) fun n => em (inc (Z n) c (t n) ∈ (Bn n).punct)) with h | h
  · obtain ⟨P, hP⟩ := hB.exists_orbit (L.punct_near c t x ht h).1
    refine tendsto_const_nhds.congr' ((L.punct_near c t x ht h).2.2.mono fun n h => ?_)
    rw [hP] at h
    simp only [rd, h, hP]
  · refine Tendsto.congr' (h.mono fun n h => (rd_of_notMem (hBn n) h).symm) ?_
    by_cases hx : inc X c x ∈ B.punct
    · obtain ⟨P, hP⟩ := hB.exists_orbit hx
      obtain ⟨γ, h1, h2⟩ := hΓ _ hx P hP
      rw [rd_of_orbit f hP h1 h2 h2 ⟨0, rfl⟩]
      refine tendsto_def.2 fun V hV => ?_
      obtain ⟨V', h3, h4, h5⟩ := _root_.mem_nhds_iff.1 hV
      refine (L.u_punct c x hx P hP γ h2 _ (h4.preimage f.2.1) ?_ t ht h).mono fun y hy => h3 hy
      rintro _ ⟨s, rfl⟩
      rw [mem_preimage, f.2.2 γ h1 s 0]; exact h5
    · rw [rd_of_notMem hB hx]
      exact (f.2.1.tendsto _).comp (L.u_near c t x hx ht)

/-! ### The interface to `IsoData` -/

/-- **The maps `sharp` converge** near the points of the piece `X c`, for levels `l_j(n)` with `l_j(n) - s_j(n) → d_j`. -/
theorem tendsto_sharp (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsShape) {Γ : Set (EmbeddedLoop E Q)} (hΓ : B.HasLoops Γ) {l : ℕ → ι → ℝ} {d : ℕ → ℝ}
    (hl : ∀ j ≤ B.top, Tendsto (fun n => l j n - L.s j n) 𝒰 (𝓝 (d j))) (ht : Near (Φ c) t x) :
    Tendsto (fun n => (Bn n).sharp B.top Γ L.g (fun j => l j n) (inc (Z n) c (t n))) 𝒰 (𝓝 (B.sharp B.top Γ id d (inc X c x))) := by
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun j => ?_) (tendsto_pi_nhds.2 fun f => L.tendsto_rd f hB hBn hΓ ht)
  exact L.tendsto_lev hB hBn (Nat.lt_succ_iff.1 j.2) (hl j (Nat.lt_succ_iff.1 j.2)) ht

section Marks

variable {m : ℕ} {μ : Fin m ↪ (X c).S} (hμ : ∀ z, z ∈ range μ ↔ inc X c z ∈ B.free)

/-- The free special points of `B_n` on a piece. -/
def marksOf (n : ι) : Fin m ↪ (Z n c).S :=
  ⟨fun i => L.tr n c (μ i), fun _ _ h => μ.injective (L.tr_inj n c ((hμ _).1 ⟨_, rfl⟩) ((hμ _).1 ⟨_, rfl⟩) h)⟩

theorem marksOf_notMem (n : ι) (i : Fin m) : L.marksOf hμ n i ∉ General.nodalPts (Z n c) := L.tr_nodal n c _ ((hμ _).1 ⟨_, rfl⟩)

theorem mem_range_marksOf (n : ι) (y : (Z n c).S) : y ∈ range (L.marksOf hμ n) ↔ inc (Z n) c y ∈ (Bn n).free := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases (hμ _).1 ⟨i, rfl⟩ with (h | h) | h
    · exact Or.inl (Or.inl ((L.neg_iff n c _).2 ⟨_, h, rfl⟩))
    · exact Or.inl (Or.inr ((L.mark_iff n c _).2 ⟨_, h, rfl⟩))
    · exact Or.inr ((L.pos_iff n c _).2 ⟨_, h, rfl⟩)
  · rintro ((h | h) | h)
    · obtain ⟨z, h1, rfl⟩ := (L.neg_iff n c y).1 h
      obtain ⟨i, rfl⟩ := (hμ z).2 (Or.inl (Or.inl h1)); exact ⟨i, rfl⟩
    · obtain ⟨z, h1, rfl⟩ := (L.mark_iff n c y).1 h
      obtain ⟨i, rfl⟩ := (hμ z).2 (Or.inl (Or.inr h1)); exact ⟨i, rfl⟩
    · obtain ⟨z, h1, rfl⟩ := (L.pos_iff n c y).1 h
      obtain ⟨i, rfl⟩ := (hμ z).2 (Or.inr h1); exact ⟨i, rfl⟩

include hμ in
theorem disc_marks (x : General.nodalPts (X c)) (i : Fin m) : μ i ∉ (𝒟 c).cdisk x 1 := L.free_disc c x _ ((hμ _).1 ⟨_, rfl⟩)

variable (h : ∀ i, μ i ∉ General.nodalPts (X c))

/-- **The piece `c` of the family with the free special points as marked points.** -/
def degen : Degeneration 𝒰 (disksWithMarks (h := h) (𝒟 c) (L.disc_marks hμ)) fun n => withMarks (Z n c) (L.marksOf hμ n) (L.marksOf_notMem hμ n) :=
  degenWithMarks (Φ c) (L.marksOf hμ) (L.marksOf_notMem hμ) fun _ => L.tr_lim c _ ((hμ _).1 ⟨_, rfl⟩)

/-- **`B_n → B` in `C⁰`** in the sense of `MapsTend`, on the core, on the necks and at the punctures. -/
theorem mapsTend [T2Space Q] {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) (hBn : ∀ n, (Bn n).IsShape)
    {Γ : Set (EmbeddedLoop E Q)} (hΓ : B.HasLoops Γ) {l : ℕ → ι → ℝ} {d : ℕ → ℝ} (hl : ∀ j ≤ B.top, Tendsto (fun n => l j n - L.s j n) 𝒰 (𝓝 (d j))) :
    MapsTend (L.degen hμ h) (fun n y => (Bn n).sharp B.top Γ L.g (fun j => l j n) (inc (Z n) c y)) fun y => B.sharp B.top Γ id d (inc X c y) where
  cont := (hB.continuous_sharp hκ hδ hΓ _ _ _).comp (continuous_sigmaMk (σ := fun c => (X c).S) (i := c))
  lim _ _ ht := L.tendsto_sharp hB.isShape hBn hΓ hl (Or.inl ht)
  esc _ x ht := L.tendsto_sharp hB.isShape hBn hΓ hl (Or.inr ⟨x.2, ht⟩)

end Marks

end BuildingLim

end Lim

end SFT
