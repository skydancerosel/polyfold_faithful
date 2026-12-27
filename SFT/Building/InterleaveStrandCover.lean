import SFT.Building.InterleaveStrandPart
import SFT.Building.InterleaveRead
import SFT.Perturbation.PiecesNearPart
import SFT.Perturbation.PiecesNearFamily

/-!
# Interleaving: the interface pairs and the free punctures of the parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

Let `C` arise from the part `W` of the building `B` by leaving out the floors which consist of trivial cylinders.  Every interface pair of `B` in `W` lies on the chain of an interface pair of `C` or on a chain which begins at a free puncture of `C`; every free
puncture of `B` in `W` is a free puncture of `C` or the end of such a chain.

* `StepsTo d z₀ z`: a chain of interface pairs and trivial cylinders on dropped floors leads in the direction `d` from `z₀` to `z`; `exists_stepsTo`, `StepsTo.mem_walk`.
* **`InterleaveData.hasIface_part`**, **`InterleaveData.hasFree_part`**: maps which are put together from the maps of the sequences and trivial cylinders have, at all interface pairs and free punctures over `W_c`, coordinates which converge to those of the limit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}

/-! ## 1. Chains of interface pairs -/

/-- **A chain** leads in the direction `d` from `z₀` through trivial cylinders on dropped floors to `z`. -/
inductive StepsTo (B : BuildingData H (NodedSurface.sigma Y)) (W : Set (NodedSurface.sigma Y).S) (d : Bool) (z₀ : IfacePair B) : IfacePair B → Prop
  | refl : StepsTo B W d z₀ z₀
  | step {z z₁ : IfacePair B} (h : StepsTo B W d z₀ z) (hk : ¬ B.Kept W (B.floor (dst d z))) (hc : CylDir B d (dst d z) (src d z₁)) : StepsTo B W d z₀ z₁

/-- The coordinate disc lies in the component of its centre. -/
lemma polar_mem_component (𝔅 : BuildingDisks B) {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : (NodedSurface.sigma Y).polar (𝔅.chart x) p ∈ connectedComponent x := by
  have hc := 𝔅.isHolChart ((mem_pts_iff hB).1 hx)
  refine (((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart x).continuousOn_symm.mono hc.2)).subset_connectedComponent ⟨0, mem_closedBall_self zero_le_one, ?_⟩) ⟨_, expPolar_mem_ball hp, rfl⟩
  rw [← hc.1.2.1]; exact (𝔅.chart x).left_inv hc.1.1

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} {W : Set (NodedSurface.sigma Y).S}

/-- The cylinder of a step is the trivial cylinder at its interface pair. -/
lemma IsCylStep.p_eq {σ : Step B} (h : IsCylStep 𝔅 L v₀ d P γ σ) {x : (NodedSurface.sigma Y).S} (hx : CylDir B d (dst d σ.z) x) : σ.p = x := by
  have hd : dst d σ.z ∈ (endSystem δ hB).pts := by cases d; exacts [(iface_mem_pts σ.z).1, (iface_mem_pts σ.z).2]
  have h1 := polar_mem_component 𝔅 h.mem le_rfl (p := 0)
  have h2 := polar_mem_component 𝔅 hd le_rfl (p := 0)
  rw [h.discs.up 0 le_rfl] at h1
  rw [h.discs.low 0 le_rfl] at h2
  have h3 : σ.K (0 + σ.e) ∈ connectedComponent (dst d σ.z) := by
    rw [connectedComponent_eq h2]
    exact (isPreconnected_range h.discs.smooth.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨_, rfl⟩
  have h4 : σ.p ∈ connectedComponent (dst d σ.z) := by rw [connectedComponent_eq h3, ← connectedComponent_eq h1]; exact mem_connectedComponent
  have h5 : σ.p = dst d σ.z ∨ σ.p = x := by
    cases d
    · have hx : B.IsCylPair x (dst false σ.z) := hx
      exact (pts_of_cylPair hB hx h.mem (by rw [connectedComponent_eq hx.2.2.1]; exact h4)).symm
    · exact pts_of_cylPair hB hx h.mem h4
  refine h5.resolve_left fun e => ?_
  obtain ⟨c, m, hm⟩ := h.map
  have h6 := h.discs.up (1, 0) zero_le_one
  rw [e, h.discs.low (1, 0) zero_le_one] at h6
  have h7 := (hm _).symm.trans ((congrArg _ h6).trans (hm _))
  have h8 : sgn d * P.1.T * (-1 : ℝ) + c = sgn d * P.1.T * (1 + σ.e.1) + c := congrArg Prod.fst h7
  have h9 := h.discs.nonneg
  have hT := P.1.T_pos
  cases d
  · rw [sgn_false] at h8; nlinarith
  · rw [sgn_true] at h8; nlinarith

/-- **A chain in the sense of `StepsTo` follows every chain of steps with the same beginning**, up to the end of the latter. -/
theorem StepsTo.mem_walk {z₀ z : IfacePair B} (h : StepsTo B W d z₀ z) {w : List (Step B)} {y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝔅 L v₀ d P γ (src d z₀) w y) (hy : ∀ z' : IfacePair B, y = src d z' → B.Kept W (B.floor (dst d z'))) :
    (∃ w₁ σ w₂, w = w₁ ++ σ :: w₂ ∧ σ.z = z) ∨ y = src d z := by
  induction h with
  | refl =>
    cases w with
    | nil => exact .inr (show src d z₀ = y from hw).symm
    | cons σ w => exact .inl ⟨[], σ, w, rfl, src_inj d hw.1.symm⟩
  | @step z z₁ h hk hc ih =>
    rcases ih with ⟨w₁, σ, w₂, rfl, rfl⟩ | ih
    · obtain ⟨m, -, -, hσ, hw₂⟩ := hw.split
      rw [hσ.p_eq hc] at hw₂
      cases w₂ with
      | nil => exact .inr (show src d z₁ = y from hw₂).symm
      | cons τ w₂ => exact .inl ⟨w₁ ++ [σ], τ, w₂, by simp, src_inj d hw₂.1.symm⟩
    · exact absurd (hy _ ih) hk

include hB in
/-- The floors behind the beginning of a chain are dropped. -/
theorem StepsTo.floors {z₀ z : IfacePair B} (h : StepsTo B W d z₀ z) : ∀ j, cond d (B.floor z₀.1.1 < j ∧ j ≤ B.floor z.1.1) (B.floor z.1.2 ≤ j ∧ j < B.floor z₀.1.2) → ¬ B.Kept W j := by
  induction h with
  | refl => intro j hj; cases d <;> simp only [cond_true, cond_false] at hj <;> omega
  | @step z z₁ h hk hc ih =>
    intro j hj
    have h1 := z.2.2
    cases d
    · have h2 : B.floor z₁.1.2 = B.floor z.1.1 := BuildingData.IsCylPair.floor_eq hB hc |>.symm
      by_cases hj' : j = B.floor z.1.1
      · rw [hj']; exact hk
      · refine ih j ?_
        simp only [cond_false] at hj ⊢; omega
    · have h2 : B.floor z₁.1.1 = B.floor z.1.2 := BuildingData.IsCylPair.floor_eq hB hc
      by_cases hj' : j = B.floor z.1.2
      · rw [hj']; exact hk
      · refine ih j ?_
        simp only [cond_true] at hj ⊢; omega

include hB in
/-- **Every interface pair is reached from a kept floor**, if there is one on the side from which the chain comes. -/
theorem exists_stepsTo (hW : B.IsRange W 0 B.top) (d : Bool) : ∀ (m : ℕ) (z : IfacePair B), z.1.1 ∈ W → z.1.2 ∈ W → (∃ j, B.Kept W j ∧ cond d (j ≤ B.floor z.1.1 ∧ B.floor z.1.1 ≤ j + m) (B.floor z.1.2 ≤ j ∧ j ≤ B.floor z.1.2 + m)) →
    ∃ z₀, StepsTo B W d z₀ z ∧ src d z₀ ∈ W ∧ dst d z₀ ∈ W ∧ B.Kept W (B.floor (src d z₀)) := by
  intro m
  induction m with
  | zero =>
    rintro z h1 h2 ⟨j, hj, hj'⟩
    refine ⟨z, .refl, by cases d; exacts [h2, h1], by cases d; exacts [h1, h2], ?_⟩
    cases d
    · simp only [cond_false] at hj'; rwa [show B.floor (src false z) = j from show B.floor z.1.2 = j by omega]
    · simp only [cond_true] at hj'; rwa [show B.floor (src true z) = j from show B.floor z.1.1 = j by omega]
  | succ m ih =>
    rintro z h1 h2 ⟨j, hj, hj'⟩
    by_cases hk : B.Kept W (B.floor (src d z))
    · exact ⟨z, .refl, by cases d; exacts [h2, h1], by cases d; exacts [h1, h2], hk⟩
    have hf := z.2.2
    cases d
    · simp only [cond_false] at hj'
      have hne : j ≠ B.floor z.1.2 := fun e => hk (e ▸ hj)
      have ht := hW.floor_le
      obtain ⟨x, hx, hxj, -⟩ := id hj
      have hjt := ht x hx
      obtain ⟨p, hp⟩ := BuildingData.exists_cylPair_right hB (.inr ⟨_, z.2⟩) (BuildingData.not_kept h2 hk)
      have hpW := hW.mem_component hB h2 hp.2.2.1
      have hpf := hp.floor_eq hB
      obtain ⟨q, hq, hpq⟩ : ∃ q ∈ W, B.IsIface p q := by
        by_contra hcon
        push Not at hcon
        have := hW.pos p hpW hp.2.1 fun w hw hwW => hcon w hwW hw
        omega
      have hf₁ := hpq.2
      obtain ⟨z₀, a1, a2⟩ := ih ⟨(p, q), hpq⟩ hpW hq ⟨j, hj, by simp only [cond_false]; omega⟩
      exact ⟨z₀, a1.step (z₁ := z) (by change ¬ B.Kept W (B.floor p); rw [hpf]; exact hk) hp, a2⟩
    · simp only [cond_true] at hj'
      have hne : j ≠ B.floor z.1.1 := fun e => hk (e ▸ hj)
      obtain ⟨q₀, hp⟩ := BuildingData.exists_cylPair_left hB (.inr ⟨_, z.2⟩) (BuildingData.not_kept h1 hk)
      have hqW : q₀ ∈ W := hW.mem_component hB h1 (by rw [← connectedComponent_eq hp.2.2.1]; exact mem_connectedComponent)
      have hpf := hp.floor_eq hB
      obtain ⟨p, hq, hpq⟩ : ∃ p ∈ W, B.IsIface p q₀ := by
        by_contra hcon
        push Not at hcon
        have := hW.neg q₀ hqW hp.1 fun w hw hwW => hcon w hwW hw
        omega
      have hf₁ := hpq.2
      obtain ⟨z₀, a1, a2⟩ := ih ⟨(p, q₀), hpq⟩ hq hqW ⟨j, hj, by simp only [cond_true]; omega⟩
      exact ⟨z₀, a1.step (z₁ := z) (by change ¬ B.Kept W (B.floor q₀); rw [← hpf]; exact hk) hp, a2⟩

/-! ## 2. The interface pairs over a part -/

namespace InterleaveData

variable [CompactSpace Q] {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {z : K → ℕ → Building H 3 (δ.δ 0).δ} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (D : InterleaveData 𝒰 z col hβ)

lemma holCyl : HolCyl D.B J := fun x hx h1 h2 v => Building.crSection_eq_zero_at.1 (D.cyl x hx) h1 h2 v

/-- The map of the limit on the part is the restriction of the map of the limit. -/
lemma mapOf_part (c : K) : ∀ y ∉ (D.C c).punct, mapOf δ (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀) y = mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ (D.ε c y) := fun y hy =>
  (D.hR c).mapOf_resZ (D.hC c) D.hB (D.disc c) (D.L.loopRestr D.hL (D.hR c) (D.hC c)) (D.κ c) D.v₀ hy

lemma discs : ∀ q p, D.B.IsCylPair q p → IsOrbitCylDiscs D.𝓕.𝔅 p q := fun q p hp => D.nat.isOrbitCylDiscs D.hB hp (D.cyl.isOrbitCyl q p hp)

variable {βs : ℕ → Building H 3 (δ.δ 0).δ} {C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs}
  {γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q} {τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ}
  {a₂ : ∀ i, (C₀.srf i).S → ℝ} {u₂ : ∀ i, (C₀.srf i).S → Q}

variable {D}

lemma IsRead.partOn (h : D.IsRead C₀ γ τ a₂ u₂) (c : K) : ∀ᶠ i in (𝒰 : Filter ℕ), C₀.PartOn (D.conv c) (D.ε c) i (a₂ i) (u₂ i) := (h.part c).mono fun _ ⟨Φ, h1, _, h2⟩ => ⟨Φ, h1, h2⟩

lemma IsRead.rr_pos (h : D.IsRead C₀ γ τ a₂ u₂) : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ z, 0 < C₀.rr z i := D.r_pos.mono fun i hi z => by
  change 0 < C₀.r i _
  rw [h.r i]; exact hi _

/-- Every interface pair of a part is a chain. -/
lemma IsRead.hasChain (h : D.IsRead C₀ γ τ a₂ u₂) (c : K) (z' : IfacePair (D.C c)) : FamConv.HasChain C₀ (D.conv c) (D.ε c) z' :=
  FamConv.hasChain C₀ (D.conv c) D.center (D.placed.drop c) (fun q p _ _ hp => D.discs q p hp) (f := D.f c) (D.placed.floor c) ((D.conv_r c).mono fun i hi m => by rw [hi, h.r i]) z'

/-- A chain begins at every free puncture of a part. -/
lemma hasEnd (c : K) (y' : FreePunct (D.C c)) : FamConv.HasEnd C₀ (D.ε c) y'.1 := by
  obtain ⟨f, F, hf⟩ := exists_keptFloors (D.placed.range c) (D.placed.drop c)
  refine FamConv.hasEnd C₀ (D.hC c) D.center (D.placed.range c) (D.placed.drop c) (fun q p _ _ hp => D.discs q p hp) (.of_forall fun i m hm => ?_) F hf y'
  have := m.2
  omega

lemma kept_part (c : K) (x' : (NodedSurface.sigma (D.Y' c)).S) : D.ε c x' ∈ D.W c ∧ D.B.Kept (D.W c) (D.B.floor (D.ε c x')) := by
  have h : D.ε c x' ∈ range (D.ε c) := ⟨x', rfl⟩
  rw [(D.placed.drop c).range] at h
  exact ⟨h.1, h.2.2⟩

lemma exists_part (c : K) {x : (NodedSurface.sigma D.Y).S} (hx : x ∈ D.W c) (hk : D.B.Kept (D.W c) (D.B.floor x)) : ∃ x', D.ε c x' = x := by
  have h : x ∈ range (D.ε c) := by rw [(D.placed.drop c).range]; exact ⟨hx, D.hB.floor_le x, hk⟩
  exact h

lemma exists_kept (c : K) : ∃ j, D.B.Kept (D.W c) j := by
  obtain ⟨x, -, -⟩ := (D.hC c).nontrivial 0 (Nat.zero_le _)
  exact ⟨_, (kept_part c x).2⟩

lemma free_ne_src {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.neg ∪ B.pos) (d : Bool) (z : IfacePair B) : y ≠ src d z := by
  rintro rfl
  have h1 : src d z ∈ (NodedSurface.sigma Y).nodalPts := by cases d; exacts [z.2.mem_nodalPts.2, z.2.mem_nodalPts.1]
  exact disjoint_left.1 hB.free_nodal (hy.elim (fun h => .inl (.inl h)) .inr) h1

/-- **The chain from a free puncture of a part to an interface pair of `B`** is contained in a chain of steps which ends at a free puncture. -/
lemma IsRead.exists_strand (h : D.IsRead C₀ γ τ a₂ u₂) (c : K) (y' : FreePunct (D.C c)) {d : Bool} {z₀ z : IfacePair D.B} (hx : D.ε c y'.1 = src d z₀) (hz : StepsTo D.B (D.W c) d z₀ z) :
    ∃ (P : orbits H) (g : EmbeddedLoop E Q) (w₁ : List (Step D.B)) (σ : Step D.B) (w₂ : List (Step D.B)) (y : FreePunct D.B), g ∈ P.1.reps ∧ D.L.γ z₀.1.1 = g.1 ∧ D.B.orbit z₀.1.1 = some P ∧ IsWalk D.𝓕.𝔅 D.L D.v₀ d P g (src d z₀) (w₁ ++ σ :: w₂) y.1 ∧
      (∀ σ' ∈ w₁ ++ σ :: w₂, D.B.IsTrivialCyl σ'.p) ∧ (y.1 ∈ D.B.pos ↔ d = true) ∧ (y'.1 ∈ (D.C c).pos ↔ d = true) ∧ σ.z = z := by
  have hd := mem_pos_restr D.hB (D.hC c) (D.hR c) y' hx
  rcases hasEnd (C₀ := C₀) c y' with h1 | ⟨P, g, d', z₁, w, y, hg, e, hP, hx', hw, ht, hs⟩
  · exact absurd hx (free_ne_src (hB := D.hB) h1 d z₀)
  have hd' := mem_pos_restr D.hB (D.hC c) (D.hR c) y' hx'
  obtain rfl : d' = d := by cases d <;> cases d' <;> simp_all
  obtain rfl := src_inj d' (hx.symm.trans hx')
  cases hs with
  | free hy hyd =>
    rcases hz.mem_walk hw fun z' e => absurd e (free_ne_src (hB := D.hB) hy _ z') with ⟨w₁, σ, w₂, rfl, h2⟩ | h2
    · exact ⟨P, g, w₁, σ, w₂, ⟨y, hy⟩, hg, e, hP, hw, ht, hyd, hd, h2⟩
    · exact absurd h2 (free_ne_src (hB := D.hB) hy _ z)
  | broken z' e' hz' =>
    obtain ⟨i, h1, h2⟩ := (hz'.and h.rr_pos).exists
    exact absurd (h1 fun σ _ => h2 σ.z) (h2 z').ne'

/-- **The interface pairs over the part `W_c`.** -/
theorem IsRead.hasIface_part (h : D.IsRead C₀ γ τ a₂ u₂) (c : K) (z : IfacePair D.B) (hz : z.1.1 ∈ D.W c) : C₀.HasIface a₂ u₂ z := by
  have hW := D.placed.range c
  have hD := D.placed.drop c
  have hf := z.2.2
  have hz' : z.1.2 ∈ D.W c := by
    by_contra hcon
    have h1 := hW.pos _ hz (.inr ⟨_, z.2⟩) fun w hw hwW => hcon (z.2.eq_right hw ▸ hwW)
    have h2 := D.hB.floor_le z.1.2
    omega
  have hloop : ∀ {P : orbits H} {g : EmbeddedLoop E Q} {x₀ : (NodedSurface.sigma D.Y).S}, D.L.γ x₀ = g.1 → D.B.orbit x₀ = some P → ∀ x, D.B.orbit x = some P → D.L.γ x = g.1 := fun e hP x hx => by
    rw [← e]; exact D.hL x _ (hx.trans hP.symm) (by rw [hx]; rfl)
  have hs := D.nat.strFix D.one C₀
  have hcyl : ∀ {d : Bool} {P : orbits H} {g : EmbeddedLoop E Q} {x y : (NodedSurface.sigma D.Y).S} {w : List (Step D.B)}, g ∈ P.1.reps → IsWalk D.𝓕.𝔅 D.L D.v₀ d P g x w y → (∀ σ ∈ w, D.B.IsTrivialCyl σ.p) → ∀ σ ∈ w, FamConv.CylOn D.B (cylSet D.B) σ := fun hg hw ht σ hσ =>
    (hw.isCylStep hσ).cylOn D.center D.holCyl hg (ht σ hσ)
  have hfree : ∀ (d : Bool) (z₀ : IfacePair D.B) (y' : FreePunct (D.C c)), D.ε c y'.1 = src d z₀ → StepsTo D.B (D.W c) d z₀ z → C₀.HasIface a₂ u₂ z := fun d z₀ y' hx hR => by
    obtain ⟨P, g, w₁, σ, w₂, y, hg, e, hP, hw, ht, hyd, hd, rfl⟩ := h.exists_strand c y' hx hR
    exact FamConv.hasIface_end hβ (D.disc c) (D.L.loopRestr D.hL (D.hR c) (D.hC c)) (D.mapOf_part c) (D.hR c).orbit (hloop e hP) h.rr_pos hs y' hd hP hx hw (hcyl hg hw ht) (.free y.2 hyd) (h.partOn c) σ (by simp)
  have ht := D.hB.floor_le
  by_cases hlow : ∃ j, D.B.Kept (D.W c) j ∧ j ≤ D.B.floor z.1.1
  · obtain ⟨j, hj, hj'⟩ := hlow
    obtain ⟨z₀, hR, h1, h2, h3⟩ := exists_stepsTo (hB := D.hB) hW true D.B.top z hz hz' ⟨j, hj, hj', (ht _).trans (Nat.le_add_left _ _)⟩
    obtain ⟨x', hx'⟩ := exists_part c h1 h3
    rcases (hD.posAll x').1 (by rw [hx']; exact .inr ⟨_, z₀.2⟩) with h4 | ⟨y', h4⟩
    · exact hfree true z₀ ⟨x', .inr h4⟩ hx' hR
    · obtain ⟨P, g, z₁, z₂, w, hg, e, hP, -, hx, hy, hw, hwt, hρ⟩ := h.hasChain c ⟨(x', y'), h4⟩
      obtain rfl : z₁ = z₀ := src_inj true (hx.symm.trans hx')
      obtain ⟨k1, k2⟩ := FamConv.hasIface_chain hβ (D.disc c) (D.L.loopRestr D.hL (D.hR c) (D.hC c)) (D.mapOf_part c) (D.hR c).orbit (hloop e hP) h.rr_pos hs hP hx hy hw (hcyl hg hw hwt) hρ (h.partOn c)
      rcases hR.mem_walk hw fun z' e' => by
        obtain rfl : z₂ = z' := src_inj true e'
        change D.B.Kept (D.W c) (D.B.floor z₂.1.2)
        rw [← hy]; exact (kept_part c y').2 with ⟨w₁, σ, w₂, rfl, rfl⟩ | h5
      · exact k1 σ (by simp)
      · obtain rfl : z₂ = z := src_inj true h5
        exact k2
  · push Not at hlow
    obtain ⟨j, hj⟩ := exists_kept (D := D) c
    have hjt : j ≤ D.B.top := by obtain ⟨x, -, rfl, -⟩ := hj; exact ht x
    obtain ⟨z₀, hR, h1, h2, h3⟩ := exists_stepsTo (hB := D.hB) hW false D.B.top z hz hz' ⟨j, hj, by have := hlow j hj; change D.B.floor z.1.2 ≤ j; omega, hjt.trans (Nat.le_add_left _ _)⟩
    obtain ⟨x', hx'⟩ := exists_part c h1 h3
    rcases (hD.negAll x').1 (by rw [hx']; exact .inr ⟨_, z₀.2⟩) with h4 | ⟨y', h4⟩
    · exact hfree false z₀ ⟨x', .inl h4⟩ hx' hR
    · exfalso
      obtain ⟨R, hc⟩ := (hD.iface _ _).1 h4
      have h5 := (hc.floors D.hB).1
      rw [hx'] at h5
      have h6 := hlow _ (kept_part c y').2
      exact hR.floors (hB := D.hB) _ ⟨by change D.B.floor z.1.2 ≤ _; omega, h5⟩ (kept_part c y').2

/-- **The free punctures over the part `W_c`.** -/
theorem IsRead.hasFree_part (h : D.IsRead C₀ γ τ a₂ u₂) (c : K) (y : FreePunct D.B) (hy : y.1 ∈ D.W c) : C₀.HasFree a₂ u₂ y := by
  have hW := D.placed.range c
  have hD := D.placed.drop c
  have hloop : ∀ {P : orbits H} {g : EmbeddedLoop E Q} {x₀ : (NodedSurface.sigma D.Y).S}, D.L.γ x₀ = g.1 → D.B.orbit x₀ = some P → ∀ x, D.B.orbit x = some P → D.L.γ x = g.1 := fun e hP x hx => by
    rw [← e]; exact D.hL x _ (hx.trans hP.symm) (by rw [hx]; rfl)
  have hs := D.nat.strFix D.one C₀
  have ht := D.hB.floor_le
  obtain ⟨d, hd⟩ : ∃ d : Bool, y.1 ∈ D.B.pos ↔ d = true := by
    by_cases h1 : y.1 ∈ D.B.pos
    · exact ⟨true, iff_of_true h1 rfl⟩
    · exact ⟨false, iff_of_false h1 (by simp)⟩
  have hfr : ∀ (d : Bool) (z : IfacePair D.B), y.1 ≠ src d z := fun d z => free_ne_src (hB := D.hB) y.2 d z
  by_cases hk : D.B.Kept (D.W c) (D.B.floor y.1)
  · -- the puncture is a puncture of the part
    obtain ⟨x', hx'⟩ := exists_part c hy hk
    obtain ⟨hf', hd'⟩ : x' ∈ (D.C c).neg ∪ (D.C c).pos ∧ (x' ∈ (D.C c).pos ↔ d = true) := by
      by_cases h1 : y.1 ∈ D.B.pos
      · rcases (hD.posAll x').1 (by rw [hx']; exact .inl h1) with h2 | ⟨x₁, h2⟩
        · exact ⟨.inr h2, iff_of_true h2 (hd.1 h1)⟩
        · obtain ⟨R, hR⟩ := (hD.iface _ _).1 h2
          obtain ⟨x₂, h3⟩ := hR.exists_first
          exact absurd hx'.symm (hfr true ⟨(_, x₂), h3⟩)
      · have h1' := y.2.resolve_right h1
        rcases (hD.negAll x').1 (by rw [hx']; exact .inl h1') with h2 | ⟨x₁, h2⟩
        · exact ⟨.inl h2, iff_of_false (fun h3 => disjoint_left.1 (D.hC c).neg_pos h2 h3) (fun h3 => h1 (hd.2 h3))⟩
        · obtain ⟨R, hR⟩ := (hD.iface _ _).1 h2
          obtain ⟨x₂, h3⟩ : ∃ x₂, D.B.IsIface x₂ (D.ε c x') := by
            cases hR with
            | base _ _ h3 _ => exact ⟨_, h3⟩
            | step _ _ _ h3 _ => exact ⟨_, h3⟩
          exact absurd hx'.symm (hfr false ⟨(x₂, _), h3⟩)
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (orbit_isSome D.hB (x := y.1) (y.2.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h)))
    obtain ⟨g, hg, e⟩ := D.L.mem _ _ hP
    exact FamConv.hasFree_direct (D.disc c) (D.L.loopRestr D.hL (D.hR c) (D.hC c)) (D.mapOf_part c) (D.hR c).orbit (hloop e hP) ⟨x', hf'⟩ y hx' hP hd' hd (h.partOn c)
  · -- the puncture lies on a trivial cylinder
    have htr := BuildingData.not_kept hy hk
    obtain ⟨j, hj⟩ := exists_kept (D := D) c
    have hjt : j ≤ D.B.top := by obtain ⟨x, -, rfl, -⟩ := hj; exact ht x
    have hjy : j ≠ D.B.floor y.1 := fun e => hk (e ▸ hj)
    obtain ⟨z, hc, z₀, y', hR, hx⟩ : ∃ z : IfacePair D.B, CylDir D.B d (dst d z) y.1 ∧ ∃ (z₀ : IfacePair D.B) (y' : FreePunct (D.C c)), StepsTo D.B (D.W c) d z₀ z ∧ D.ε c y'.1 = src d z₀ := by
      cases d
      · have h1 := y.2.resolve_right fun h1 => by simpa using hd.1 h1
        have h2 := D.hB.floor_neg _ h1
        obtain ⟨p, hp⟩ := BuildingData.exists_cylPair_right D.hB (.inl h1) htr
        have hpf := hp.floor_eq D.hB
        have hpW := hW.mem_component D.hB hy hp.2.2.1
        obtain ⟨q, hq, hpq⟩ : ∃ q ∈ D.W c, D.B.IsIface p q := by
          by_contra hcon
          push Not at hcon
          have := hW.pos p hpW hp.2.1 fun w hw hwW => hcon w hwW hw
          omega
        have hf := hpq.2
        obtain ⟨z₀, hR, k1, k2, k3⟩ := exists_stepsTo (hB := D.hB) hW false D.B.top ⟨(p, q), hpq⟩ hpW hq ⟨j, hj, by change D.B.floor q ≤ j; omega, hjt.trans (Nat.le_add_left _ _)⟩
        obtain ⟨x', hx'⟩ := exists_part c k1 k3
        refine ⟨⟨(p, q), hpq⟩, hp, z₀, ?_⟩
        rcases (hD.negAll x').1 (by rw [hx']; exact .inr ⟨_, z₀.2⟩) with h4 | ⟨y', h4⟩
        · exact ⟨⟨x', .inl h4⟩, hR, hx'⟩
        · exfalso
          obtain ⟨R, hc⟩ := (hD.iface _ _).1 h4
          have h5 := (hc.floors D.hB).1
          rw [hx'] at h5
          have h6 := (kept_part c y').2
          refine hR.floors (hB := D.hB) _ ⟨?_, h5⟩ h6
          have h7 : D.B.floor (D.ε c y') ≠ D.B.floor y.1 := fun e => hk (e ▸ h6)
          change D.B.floor q ≤ _
          omega
      · have h1 := hd.2 rfl
        have h2 := D.hB.floor_pos _ h1
        obtain ⟨q, hp⟩ := BuildingData.exists_cylPair_left D.hB (.inl h1) htr
        have hpf := hp.floor_eq D.hB
        have hqW : q ∈ D.W c := hW.mem_component D.hB hy (by rw [← connectedComponent_eq hp.2.2.1]; exact mem_connectedComponent)
        obtain ⟨p, hpW, hpq⟩ : ∃ p ∈ D.W c, D.B.IsIface p q := by
          by_contra hcon
          push Not at hcon
          have := hW.neg q hqW hp.1 fun w hw hwW => hcon w hwW hw
          omega
        have hf := hpq.2
        obtain ⟨z₀, hR, k1, k2, k3⟩ := exists_stepsTo (hB := D.hB) hW true D.B.top ⟨(p, q), hpq⟩ hpW hqW ⟨j, hj, by change j ≤ D.B.floor p; omega, (ht _).trans (Nat.le_add_left _ _)⟩
        obtain ⟨x', hx'⟩ := exists_part c k1 k3
        refine ⟨⟨(p, q), hpq⟩, hp, z₀, ?_⟩
        rcases (hD.posAll x').1 (by rw [hx']; exact .inr ⟨_, z₀.2⟩) with h4 | ⟨y', h4⟩
        · exact ⟨⟨x', .inr h4⟩, hR, hx'⟩
        · exfalso
          obtain ⟨R, hc⟩ := (hD.iface _ _).1 h4
          have h5 := (hc.floors D.hB).1
          rw [hx'] at h5
          have h6 := (kept_part c y').2
          refine hR.floors (hB := D.hB) _ ⟨h5, ?_⟩ h6
          have h7 : D.B.floor (D.ε c y') ≠ D.B.floor y.1 := fun e => hk (e ▸ h6)
          have h8 := ht (D.ε c y')
          change _ ≤ D.B.floor p
          omega
    obtain ⟨P, g, w₁, σ, w₂, y₁, hg, e, hP, hw, hwt, hyd, hd', rfl⟩ := h.exists_strand c y' hx hR
    obtain ⟨m, -, -, hσ, hw₂⟩ := hw.split
    rw [hσ.p_eq hc] at hw₂
    obtain rfl : y = y₁ := by
      cases w₂ with
      | nil => exact Subtype.ext hw₂
      | cons τ w₂ => exact absurd hw₂.1 (hfr _ _)
    exact FamConv.hasFree_end hβ (D.disc c) (D.L.loopRestr D.hL (D.hR c) (D.hC c)) (D.mapOf_part c) (D.hR c).orbit (hloop e hP) h.rr_pos hs y' hd' hP hx hw
      (fun σ' hσ' => (hw.isCylStep hσ').cylOn D.center D.holCyl hg (hwt σ' hσ')) hd (by simp) (h.partOn c)

end InterleaveData

end SFT
