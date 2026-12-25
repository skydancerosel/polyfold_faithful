import SFT.Building.ChartMovedPoints
import SFT.Building.GluedValues
import SFT.Building.InterfaceTransitionPair

/-!
# The change of the heights: the shifts and the new parameters `r'`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7, 8 and 10.

Let `φ_p` be the isomorphisms of `MovedPoints`, and let `w_p` be the glued maps. On the target the parameters are normalized by `ℓ'(ũ') = λ'`, where `ℓ'_j` is the average over the anchors on the
floor `j`. This determines the shift of each floor of the glued building and the parameters `r'`.

* `ifaceMatch r r' j`: the interface of the first building which corresponds to the interface `j` of the second one, if `r'_j = 0`: the increasing bijection of `{r = 0}` and `{r' = 0}`.
  **`floorIndex_eq_of_match`**: it is compatible with the floors, also after a change of the parameters.
* `StartIso.top_eq`: `Ψ(p₀)` and `Ψ'(p₀')` have the same number of floors.
* `MovedPoints.lev`: the level `ℓ'_j(w_p ∘ φ_p⁻¹)`; **`MoveData.eventually_contDiffAt_mean`**: `ℓ'_j(w_p ∘ φ_p⁻¹) - s_i(p)` is of class `C^{m+1}` on level `m`, if the floors `i` and `j` correspond, also
  where parameters `r_l` vanish.
* `MovedPoints.sh`: `σ_{ij}(p) = ℓ'_j(w_p ∘ φ_p⁻¹) - λ'_j - s_i(p)`; **`MovedPoints.newR`**: the new parameters `r'(p)`. For an interface `j` with `r'_j(p₀') = 0`, `r'_j = ρ(r_l, σ_{l+1,j+1} - σ_{l,j})`.
* **`MovedPoints.Heights`**, **`MovedPoints.exists_heights`**: near `p₀` the functions `σ_{ij}` and `r'` are sc-smooth, `r' ≥ 0`, `r'_j = 0` if and only if `r_l = 0` for the corresponding interface `l`,
  `r'(p₀) = r'₀`, and `r'(p)` belongs to the normalization `ℓ' = λ'`.
* `ChartData.exists_heights`, **`ChartData.exists_movedPoints_heights`**: existence for two charts.
* **`MovedPoints.Heights.gluedShift_newR`**: `ℓ'_j(w_p ∘ φ_p⁻¹) = d(p) + s'_j + λ'_j`, where `d(p)` is constant on each floor; **`Heights.newR_unique`**: `r'` and `d` are determined by this.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Corresponding interfaces -/

section Match

variable {m m' : ℕ} {r ρ : Fin m → ℝ} {r' ρ' : Fin m' → ℝ}

theorem floorIndex_lt_of_eq {l : Fin m} (h : r l = 0) {i : ℕ} (hi : (l : ℕ) < i) : floorIndex r l < floorIndex r i := by
  have h1 := floorIndex_succ_of_eq h
  have h2 := floorIndex_mono r (show (l : ℕ) + 1 ≤ i from hi)
  omega

theorem lt_of_floorIndex_lt {i j : ℕ} (h : floorIndex r i < floorIndex r j) : i < j := not_le.1 fun h1 => absurd (floorIndex_mono r h1) (not_le.2 h)

theorem iface_unique {l l' : Fin m} (h : r l = 0) (h' : r l' = 0) (he : floorIndex r l = floorIndex r l') : l = l' := by
  rcases lt_trichotomy (l : ℕ) l' with h1 | h1 | h1
  · exact absurd he (floorIndex_lt_of_eq h h1).ne
  · exact Fin.ext h1
  · exact absurd he (floorIndex_lt_of_eq h' h1).ne'

/-- Every number below the index of the floor `i` belongs to an interface below `i`. -/
theorem exists_iface {i k : ℕ} (hi : i ≤ m) (h : k < floorIndex r i) : ∃ l : Fin m, (l : ℕ) < i ∧ r l = 0 ∧ floorIndex r l = k := by
  classical
  obtain ⟨L₀, h1, h2⟩ := exists_floorIndex_eq (r := r) hi (show k + 1 ≤ floorIndex r i from h)
  have hex : ∃ L, floorIndex r L = k + 1 := ⟨L₀, h2⟩
  have h3 := Nat.find_spec hex
  have h4 : Nat.find hex ≤ L₀ := Nat.find_min' hex h2
  have h5 : Nat.find hex ≠ 0 := fun h0 => by rw [h0, floorIndex_zero] at h3; omega
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero h5
  rw [hl] at h3 h4
  have h6 : l < m := by omega
  have h7 : floorIndex r l ≠ k + 1 := Nat.find_min hex (by omega)
  have h8 : r ⟨l, h6⟩ = 0 := by
    by_contra h0
    exact h7 ((floorIndex_succ_of_ne h0).symm.trans h3)
  exact ⟨⟨l, h6⟩, by change l < i; omega, h8, by have := floorIndex_succ_of_eq h8; change floorIndex r l = k; change floorIndex r (l + 1) = floorIndex r l + 1 at this; change floorIndex r (l + 1) = k + 1 at h3; omega⟩

variable (r r') in
open Classical in
/-- **The interface which corresponds to `j`**: `r'_j = 0`, `r_l = 0`, and the numbers of the zeros below `j` and `l` are the same. -/
def ifaceMatch (j : Fin m') : Option (Fin m) := if h : r' j = 0 ∧ ∃ l, r l = 0 ∧ floorIndex r l = floorIndex r' j then some h.2.choose else none

theorem ifaceMatch_eq_some_iff {j : Fin m'} {l : Fin m} : ifaceMatch r r' j = some l ↔ r' j = 0 ∧ r l = 0 ∧ floorIndex r l = floorIndex r' j := by
  unfold ifaceMatch
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun h1 => h1 ▸ ⟨h.1, h.2.choose_spec⟩, fun h1 => iface_unique h.2.choose_spec.1 h1.2.1 (h.2.choose_spec.2.trans h1.2.2.symm)⟩
  · exact ⟨fun h1 => absurd h1 (by simp), fun h1 => absurd ⟨h1.1, l, h1.2⟩ h⟩

theorem ifaceMatch_of_ne {j : Fin m'} (h : r' j ≠ 0) : ifaceMatch r r' j = none := dif_neg fun h1 => h h1.1

theorem exists_ifaceMatch (ht : floorIndex r m = floorIndex r' m') {j : Fin m'} (h : r' j = 0) : ∃ l, ifaceMatch r r' j = some l := by
  obtain ⟨l, -, h1, h2⟩ := exists_iface (r := r) le_rfl (ht ▸ floorIndex_lt_of_eq h j.2)
  exact ⟨l, ifaceMatch_eq_some_iff.2 ⟨h, h1, h2⟩⟩

/-- The floors below and above corresponding interfaces correspond. -/
theorem ifaceMatch_floors {j : Fin m'} {l : Fin m} (h : ifaceMatch r r' j = some l) :
    floorIndex r (l.castSucc : Fin (m + 1)) = floorIndex r' (j.castSucc : Fin (m' + 1)) ∧ floorIndex r (l.succ : Fin (m + 1)) = floorIndex r' (j.succ : Fin (m' + 1)) := by
  obtain ⟨h1, h2, h3⟩ := ifaceMatch_eq_some_iff.1 h
  refine ⟨h3, ?_⟩
  rw [Fin.val_succ, Fin.val_succ, floorIndex_succ_of_eq h1, floorIndex_succ_of_eq h2, h3]

private theorem floorIndex_le_of_match (h1 : ∀ l, ρ l = 0 → r l = 0) (h : ∀ l j, r l = 0 → r' j = 0 → floorIndex r l = floorIndex r' j → ρ l = 0 → ρ' j = 0) {i j : ℕ} (hj : j ≤ m')
    (he : floorIndex r i = floorIndex r' j) : floorIndex ρ i ≤ floorIndex ρ' j := by
  classical
  refine Finset.card_le_card_of_forall_subsingleton (fun (l : Fin m) (l' : Fin m') => r' l' = 0 ∧ floorIndex r' l' = floorIndex r l) (fun l hl => ?_) fun l' _ l hl l₁ hl₁ => ?_
  · obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hl
    obtain ⟨l', f1, f2, f3⟩ := exists_iface (r := r') hj (he ▸ floorIndex_lt_of_eq (h1 l h3) h2)
    exact ⟨l', Finset.mem_filter.2 ⟨Finset.mem_univ _, f1, h l _ (h1 l h3) f2 f3.symm h3⟩, f2, f3⟩
  · obtain ⟨-, -, h3⟩ := Finset.mem_filter.1 hl.1
    obtain ⟨-, -, h3'⟩ := Finset.mem_filter.1 hl₁.1
    exact iface_unique (h1 l h3) (h1 l₁ h3') (hl.2.2.symm.trans hl₁.2.2)

/-- **Corresponding floors stay corresponding floors**, if `ρ`, `ρ'` vanish at most where `r`, `r'` do, and at the same corresponding interfaces. -/
theorem floorIndex_eq_of_match (h1 : ∀ l, ρ l = 0 → r l = 0) (h1' : ∀ j, ρ' j = 0 → r' j = 0) (h : ∀ j l, ifaceMatch r r' j = some l → (ρ' j = 0 ↔ ρ l = 0)) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m')
    (he : floorIndex r i = floorIndex r' j) : floorIndex ρ i = floorIndex ρ' j :=
  le_antisymm (floorIndex_le_of_match h1 (fun l j a b c d => (h j l (ifaceMatch_eq_some_iff.2 ⟨b, a, c⟩)).2 d) hj he)
    (floorIndex_le_of_match h1' (fun j l a b c d => (h j l (ifaceMatch_eq_some_iff.2 ⟨a, b, c.symm⟩)).1 d) hi he.symm)

theorem floorBottom_congr_zero (h : ∀ l, r l = 0 ↔ ρ l = 0) (i : Fin (m + 1)) : floorBottom r i = floorBottom ρ i :=
  le_antisymm (floorBottom_le_of_eq (by rw [floorIndex_congr h, floorIndex_congr h, floorIndex_bottom])) (floorBottom_le_of_eq (by rw [← floorIndex_congr h, ← floorIndex_congr h, floorIndex_bottom]))

/-- **The shifts for given levels**: if `ϕ(r_l) = f_{l+1} - f_l` for all `r_l ≠ 0`, then `f_i = s_i + f_b`, where `b` is the lowest floor glued to `i`. -/
theorem gluedShift_of_levels {f : Fin (m + 1) → ℝ} (h : ∀ l, r l ≠ 0 → expProfile (r l) = f l.succ - f l.castSucc) (i : Fin (m + 1)) : gluedShift r i = f i - f (floorBottom r i) := by
  induction i using Fin.induction with
  | zero => rw [gluedShift_zero, le_antisymm (floorBottom_le (r := r) 0) (Fin.zero_le _), sub_self]
  | succ l ih =>
    by_cases h0 : r l = 0
    · rw [(gluedShift_succ l).1 h0, floorBottom_succ_of_eq h0, sub_self]
    · have h1 : floorBottom r l.succ = floorBottom r l.castSucc := floorBottom_congr (by rw [Fin.val_succ, Fin.val_castSucc, floorIndex_succ_of_ne h0])
      rw [(gluedShift_succ l).2 h0, ih, h l h0, h1]; ring

/-- **The levels determine the parameters and the shifts of the floors.** -/
theorem eq_of_levels {f : Fin (m + 1) → ℝ} (hr : ∀ l, 0 ≤ r l) (h : ∀ l, r l ≠ 0 → expProfile (r l) = f l.succ - f l.castSucc) (hρ : ∀ l, 0 ≤ ρ l) (h0 : ∀ l, r l = 0 ↔ ρ l = 0) {d : ℕ → ℝ}
    (hd : ∀ i : Fin (m + 1), f i = d (floorIndex ρ i) + gluedShift ρ i) : ρ = r ∧ ∀ i : Fin (m + 1), d (floorIndex r i) = f (floorBottom r i) := by
  have h1 : ∀ i : Fin (m + 1), d (floorIndex ρ i) = f (floorBottom ρ i) := fun i => by
    rw [hd (floorBottom ρ i), floorIndex_bottom, gluedShift_bottom, add_zero]
  have h2 : ρ = r := (eq_of_gluedShift_eq hr hρ h0 (funext fun i => by
    rw [gluedShift_of_levels h i, floorBottom_congr_zero h0, ← h1 i, hd i]; ring)).symm
  exact ⟨h2, fun i => h2 ▸ h1 i⟩

end Match

/-! ## 2. The averages -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

private theorem mem_domOff {c : I} {y : (Y c).S} (hy : y ∉ (𝓕.S.G c).𝒟.union) (a : PlumbingPar (Y c)) : y ∈ (𝓕.S.G c).𝒟.dom a :=
  mem_dom_of_not_mem fun x hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)

/-- **The two buildings have the same number of floors.** -/
theorem StartIso.top_eq (S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀') {A : Anchors B} (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) {A' : Anchors B'}
    (hA' : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) : floorIndex p₀.1.1 B.top = floorIndex p₀'.1.1 B'.top := by
  refine le_antisymm ?_ ?_
  · obtain ⟨υ, hυ⟩ := A.nonempty (Fin.last _)
    obtain ⟨⟨c', ζ⟩, h1⟩ : ∃ ζ, ζ = S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) υ.1 υ.2) := ⟨_, rfl⟩
    obtain ⟨y', a1, a2⟩ := GluingRel.exists_rep (G := (𝓕'.S.G c').𝒟.plumb (𝓕'.T.plumb (𝓕'.parO p₀') c')) ζ
    have h2 := S.floor _ _ (mem_domOff (hA _ υ hυ) _) _ _ a1 (h1.symm.trans (congrArg (Sigma.mk c') a2.symm))
    rw [show B.floor ⟨υ.1, υ.2⟩ = B.top from A.floor _ υ hυ] at h2
    exact h2.symm.le.trans (floorIndex_mono _ (hB'.floor_le _))
  · obtain ⟨υ, hυ⟩ := A'.nonempty (Fin.last _)
    obtain ⟨⟨c, ζ⟩, h1⟩ := S.ψ.φ.surjective (𝓕'.T.pr (𝓕'.parO p₀') υ.1 υ.2)
    obtain ⟨y, a1, a2⟩ := GluingRel.exists_rep (G := (𝓕.S.G c).𝒟.plumb (𝓕.T.plumb (𝓕.parO p₀) c)) ζ
    have h2 := S.floor _ _ a1 _ _ (mem_domOff (hA' _ υ hυ) _) ((congrArg S.ψ.φ (congrArg (Sigma.mk c) a2)).trans h1)
    rw [show B'.floor ⟨υ.1, υ.2⟩ = B'.top from A'.floor _ υ hυ] at h2
    exact h2.le.trans (floorIndex_mono _ (hB.floor_le _))

namespace MoveData

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S) {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} (hP : ↑K'.pts ⊆ P')
  {g' : ∀ c, MovingGerm (𝓕'.T.F c)} [∀ c, Fintype (markedPieces B' P' c).marks] {Φ : ∀ υ : (NodedSurface.sigma Y').S, D.WSp (preC D.e υ) → (Y (preC D.e υ)).S}

theorem IsReg.mean_eq (hβ : IsCutoff β) {q : (𝓕.PSp N hB) 0 × (K'.pts → E2)} (hq : D.IsReg K' hP Φ q) (j : Fin (B'.top + 1)) :
    D.mean A' q j = ((A'.Υ j).card : ℝ)⁻¹ * ∑ υ ∈ A'.Υ j, (repVal 𝓕.𝔅 L β q.1.1 ⟨_, Φ υ (D.w K' q _)⟩).1 := by
  unfold mean
  refine congrArg _ (Finset.sum_congr rfl fun υ hυ => congrArg Prod.fst ?_)
  exact (congrArg (𝓕.gval L β q.1 _) (hq.lift_val _ υ hυ).symm).trans (gval_proj hβ hq.glue hq.param (hq.lift_dom _ υ hυ))

/-- **The averages up to the shift of a floor** are of class `C^{m+1}` on level `m`. -/
theorem IsReg.contDiffAt_mean (hβ : IsCutoff β) (m : ℕ) {q : (𝓕.PSp N hB) m × (K'.pts → E2)} {i : Fin (B.top + 1)} {j : Fin (B'.top + 1)}
    (h : ∀ᶠ q in 𝓝 ((𝓕.PSp N hB).toBase m q.1, q.2), D.IsReg K' hP Φ q)
    (hf : ∀ υ ∈ A'.Υ j, floorIndex ((𝓕.PSp N hB).toBase m q.1).1.1 i = floorIndex ((𝓕.PSp N hB).toBase m q.1).1.1 (B.floor ⟨_, Φ υ (D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) _)⟩)) :
    ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.mean A' ((𝓕.PSp N hB).toBase m q.1, q.2) j - gluedShift ((𝓕.PSp N hB).toBase m q.1).1.1 i) q := by
  have hq := h.self_of_nhds
  have hle : ((m : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨V, U, D₁, hU'⟩ := 𝓕.exists_psp_parts N hB m
  have hU : ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => U q.1) q := (U.contDiff.comp contDiff_fst).contDiffAt
  have hmk : ∀ (c : I) {f : (𝓕.PSp N hB) m × (K'.pts → E2) → (Y c).S}, ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) m × (K'.pts → E2)) 𝓘(ℝ, E2) ∞ f q →
      ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) m × (K'.pts → E2)) 𝓘(ℝ, E2) (m + 1) (fun q => (⟨c, f q⟩ : (NodedSurface.sigma Y).S)) q := fun c f hf =>
    (ContMDiffAt.comp (g := fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) q (contMDiff_sigmaMk' (k := ∞) c).contMDiffAt hf).of_le hle
  have key : ∀ υ ∈ A'.Υ j, ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) =>
      (tShift (-gluedShift ((𝓕.PSp N hB).toBase m q.1).1.1 i) (repVal 𝓕.𝔅 L β ((𝓕.PSp N hB).toBase m q.1).1 ⟨_, Φ υ (D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) _)⟩)).1) q := fun υ hυ => by
    have hf' := ContMDiffAt.comp q (f := fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) (preC D.e υ)) (hq.lift _ υ hυ)
      (D.contDiffAt_w K' m hq.glue.mem _).contMDiffAt
    have e1 : (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => tShift (-gluedShift ((𝓕.PSp N hB).toBase m q.1).1.1 i) (repVal 𝓕.𝔅 L β ((𝓕.PSp N hB).toBase m q.1).1 ⟨_, Φ υ (D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) _)⟩)) =
        fun q => tShift (-gluedShift ((GSp δ hB N).toBase m (U q.1)).1 i) (repVal 𝓕.𝔅 L β ((GSp δ hB N).toBase m (U q.1)) ⟨_, Φ υ (D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) _)⟩) := funext fun q => by rw [(hU' q.1).2.1]
    have h4 := (mem_dom_iff_member hq.glue hq.param).2 (hq.lift_dom _ υ hυ)
    have h3 := hf υ hυ
    rw [(hU' q.1).2.1] at h3
    have h5 := hq.glue
    change GlueReg ((𝓕.PSp N hB).toBase m q.1).1 at h5
    change Φ υ (D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) _) ∈ (𝓕.𝔅.𝒟 _).dom (gluePar ((𝓕.PSp N hB).toBase m q.1).1 _) at h4
    rw [(hU' q.1).2.1] at h4 h5
    have h6 := contDiffAt_repVal (𝔅 := 𝓕.𝔅) (L := L) hβ m hU (hmk _ hf') h5 h4 (hq.lift_off _ υ hυ) h3
    exact (h6.congr_of_eventuallyEq (Eventually.of_forall (congrFun e1))).fst
  have a3 := (contDiffAt_const (𝕜 := ℝ) (n := (m + 1 : WithTop ℕ∞)) (c := ((A'.Υ j).card : ℝ)⁻¹) (x := q)).mul (ContDiffAt.sum key)
  refine a3.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => ((𝓕.PSp N hB).toBase m q.1, q.2)) q :=
    ((((𝓕.PSp N hB).toBase m).continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hc : ((A'.Υ j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A'.nonempty _))
  filter_upwards [hcont.eventually h] with q hq
  rw [hq.mean_eq D hP hβ]
  simp only [tShift]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]
  ring

/-- **`ℓ'_j(w_p ∘ φ_{p,x}⁻¹) - s_i(p)` is of class `C^{m+1}` in `(p, x)` on level `m`**, for all `m`, near the points over one neighbourhood of `(p₀, x₀)`, if the floor `i` of `Ψ(p₀)` corresponds to
the floor `j` of `Ψ'(p₀')`; this holds also where parameters `r_l` vanish. -/
theorem eventually_contDiffAt_mean (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : GlueReg p₀'.1)
    (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) :
    ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), ∀ (i : Fin (B.top + 1)) (j : Fin (B'.top + 1)), floorIndex p₀.1.1 i = floorIndex p₀'.1.1 j → ∀ (m : ℕ) (p : (𝓕.PSp N hB) m), (𝓕.PSp N hB).toBase m p = q.1 →
      ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.mean A' ((𝓕.PSp N hB).toBase m q.1, q.2) j - gluedShift ((𝓕.PSp N hB).toBase m q.1).1.1 i) (p, q.2) := by
  obtain ⟨Φ, hΦ⟩ := D.exists_isLift hA
  have hreg := D.eventually_isReg hP hβ hΘ hp hO hΦ (D.src_yz hP hβ' hp' good)
  have hw := D.tendsto_w K' hP hp.mem hO
  have hr : Tendsto (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => q.1.1.1) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 p₀.1.1) := (continuous_fst.comp (continuous_fst.comp continuous_fst)).continuousAt
  have hfl : ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), ∀ (i : Fin (B.top + 1)) (j : Fin (B'.top + 1)), floorIndex p₀.1.1 i = floorIndex p₀'.1.1 j → ∀ υ ∈ A'.Υ j,
      floorIndex q.1.1.1 i = floorIndex q.1.1.1 (B.floor ⟨_, Φ υ (D.w K' q _)⟩) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : floorIndex p₀.1.1 i = floorIndex p₀'.1.1 j
    swap; · exact Eventually.of_forall fun _ h => absurd h hij
    refine Eventually.mono ((Finset.eventually_all (A'.Υ j)).2 fun υ hυ => ?_) fun _ h _ => h
    obtain ⟨a1, a2, a3⟩ := hΦ.base D hυ
    have h0 : (⟨_, Φ υ ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y _))⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun h => A'.off j υ hυ (pre_eq D.e υ ▸ (S.punct _ _ a1 _ _ a2 a3).2 h)
    have h1 := ((contMDiff_sigmaMk' (Y := Y) (k := ∞) (preC D.e υ)).continuous.tendsto _).comp ((hΦ.smooth j υ hυ).self_of_nhds.continuousAt.tendsto.comp (hw (preC D.e υ)))
    have h2 := S.floor _ _ a1 _ _ a2 a3
    rw [pre_eq D.e υ, A'.floor _ υ hυ, ← hij] at h2
    filter_upwards [h1.eventually (hB.eventually_nhds h0), hr.eventually (eventually_floorIndex_eq h2)] with q b1 b2
    exact b2.trans (congrArg (floorIndex q.1.1.1) b1.2.symm)
  filter_upwards [hreg.eventually_nhds, hfl] with q h1 h2 i j hij m p hpq
  obtain ⟨p₁, ξ⟩ := q
  subst hpq
  exact IsReg.contDiffAt_mean D hP hβ m (q := (p, ξ)) h1 (h2 i j hij)

/-- **The averages at `p₀`**: `ℓ'_j(w_{p₀} ∘ φ₀⁻¹) + k = s_j(p₀') + ℓ'_j(ũ₀')`, for any shifts `k` of the floors by which the values of the two glued maps differ. -/
theorem mean_start (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : GlueReg p₀'.1)
    (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) {s : ℕ → ℝ}
    (hs : ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c), ∀ c', ∀ y' ∈ (𝓕'.S.G c').𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') c'), S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') c' y' →
      (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
        repVal 𝓕'.𝔅 L' β' p₀'.1 ⟨c', y'⟩ = ((repVal 𝓕.𝔅 L β p₀.1 ⟨c, y⟩).1 + s (floorIndex p₀.1.1 (B.floor ⟨c, y⟩)), Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨c, y⟩).2)) (j : Fin (B'.top + 1)) :
    D.mean A' (p₀, D.xi0 K' hP) j + s (floorIndex p₀'.1.1 j) = gluedShift p₀'.1.1 j + anchorLevel 𝓕'.𝔅 L' hB' A' p₀'.1.2.2 j := by
  obtain ⟨Φ, hΦ⟩ := D.exists_isLift hA
  have hreg := (D.eventually_isReg hP hβ hΘ hp hO hΦ (D.src_yz hP hβ' hp' good)).self_of_nhds
  have hc : ((A'.Υ j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A'.nonempty _))
  have key : ∀ υ ∈ A'.Υ j, (repVal 𝓕.𝔅 L β p₀.1 ⟨_, Φ υ (D.w K' (p₀, D.xi0 K' hP) _)⟩).1 + s (floorIndex p₀'.1.1 j) = gluedShift p₀'.1.1 j + (mapOf δ 𝓕'.𝔅 L' hB' p₀'.1.2.2 υ).1 := fun υ hυ => by
    obtain ⟨a1, a2, a3⟩ := hΦ.base D hυ
    have h1 := hs _ _ a1 _ _ a2 a3 fun h => A'.off j υ hυ (pre_eq D.e υ ▸ (S.punct _ _ a1 _ _ a2 a3).2 h)
    have h2 := S.floor _ _ a1 _ _ a2 a3
    rw [pre_eq D.e υ] at h1 h2
    rw [← h2, A'.floor j υ hυ] at h1
    have h3 : repVal 𝓕'.𝔅 L' β' p₀'.1 υ = tShift (gluedShift p₀'.1.1 (flo hB' υ)) (mapOf δ 𝓕'.𝔅 L' hB' p₀'.1.2.2 υ) :=
      (gval_proj hβ' hp' good.param (mem_domOff (hA j υ hυ) _)).symm.trans (𝓕'.conVal_core K' hβ' (p₀', 𝓕'.xiZero K') (hA j υ hυ) (A'.off j υ hυ))
    rw [show flo hB' υ = j from Fin.ext (A'.floor j υ hυ)] at h3
    have h4 := (congrArg Prod.fst h3).symm.trans (congrArg Prod.fst h1)
    rw [D.w_base K' hP hO]
    exact h4.symm.trans (add_comm _ _)
  have h5 : D.mean A' (p₀, D.xi0 K' hP) j = _ := hreg.mean_eq D hP hβ j
  have h6 := congrArg (((A'.Υ j).card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl key)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc] at h6
  exact (congrArg (· + s (floorIndex p₀'.1.1 j)) h5).trans h6

/-- The averages at `p₀` with one choice of the shifts. -/
theorem exists_mean_start (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : GlueReg p₀'.1)
    (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) :
    ∃ s : ℕ → ℝ, ∀ j, D.mean A' (p₀, D.xi0 K' hP) j + s (floorIndex p₀'.1.1 j) = gluedShift p₀'.1.1 j + anchorLevel 𝓕'.𝔅 L' hB' A' p₀'.1.2.2 j := by
  obtain ⟨s, hs⟩ := S.val
  exact ⟨s, D.mean_start hP hβ hβ' hΘ hp hO hp' good hA hs⟩

end MoveData

/-! ## 3. The shifts and the new parameters -/

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP) (lam' : Fin (B'.top + 1) → ℝ)

/-- `ℓ'_j(w_p ∘ φ_p⁻¹) - λ'_j`. -/
def lev (p : (𝓕.PSp N hB) 0) (j : Fin (B'.top + 1)) : ℝ := D.mean A' (p, M.x p) j - lam' j

/-- **The shift `σ_{ij}(p) = ℓ'_j(w_p ∘ φ_p⁻¹) - λ'_j - s_i(p)`** of the map `ũ` on the floor `i`, seen on the corresponding floor `j` of the second building. -/
def sh (p : (𝓕.PSp N hB) 0) (i : Fin (B.top + 1)) (j : Fin (B'.top + 1)) : ℝ := M.lev lam' p j - gluedShift p.1.1 i

/-- **The new parameters `r'(p)`**: `r'_j = ρ(r_l, σ_{l+1,j+1} - σ_{l,j})` for corresponding interfaces `l`, `j` with `r_l(p₀) = 0`, `r'_j(p₀') = 0`, and `ϕ(r'_j) = lev_{j+1} - lev_j` for the
others. -/
def newR (p : (𝓕.PSp N hB) 0) (j : Fin B'.top) : ℝ :=
  match ifaceMatch p₀.1.1 p₀'.1.1 j with
  | some l => SFT.newR (p.1.1 l) (M.sh lam' p l.castSucc j.castSucc) (M.sh lam' p l.succ j.succ)
  | none => (Real.log (Real.exp 1 + (M.lev lam' p j.succ - M.lev lam' p j.castSucc)))⁻¹

theorem newR_of_match {j : Fin B'.top} {l : Fin B.top} (h : ifaceMatch p₀.1.1 p₀'.1.1 j = some l) (p : (𝓕.PSp N hB) 0) :
    M.newR lam' p j = SFT.newR (p.1.1 l) (M.sh lam' p l.castSucc j.castSucc) (M.sh lam' p l.succ j.succ) := by rw [newR, h]

theorem newR_of_none {j : Fin B'.top} (h : ifaceMatch p₀.1.1 p₀'.1.1 j = none) (p : (𝓕.PSp N hB) 0) :
    M.newR lam' p j = (Real.log (Real.exp 1 + (M.lev lam' p j.succ - M.lev lam' p j.castSucc)))⁻¹ := by rw [newR, h]

/-- **The change of the heights near `p₀`**: a neighbourhood `W` where the shifts and `r'` are sc-smooth and the formulas hold. -/
structure Heights where
  W : Set ((𝓕.PSp N hB) 0)
  isOpen_W : IsOpen W
  mem_W : p₀ ∈ W
  sub : W ⊆ M.U
  /-- the shifts for corresponding floors are of class `C^{m+1}` on level `m`, also where parameters `r_l` vanish -/
  contDiffOn_sh : ∀ (i : Fin (B.top + 1)) (j : Fin (B'.top + 1)), floorIndex p₀.1.1 i = floorIndex p₀'.1.1 j → ∀ m : ℕ,
    ContDiffOn ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => M.sh lam' ((𝓕.PSp N hB).toBase m p) i j) ((𝓕.PSp N hB).toBase m ⁻¹' W)
  /-- the interfaces with `r_l(p₀) ≠ 0` remain glued -/
  pos : ∀ p ∈ W, ∀ l, p₀.1.1 l ≠ 0 → p.1.1 l ≠ 0
  dom : ∀ p ∈ W, ∀ j l, ifaceMatch p₀.1.1 p₀'.1.1 j = some l → (p.1.1 l, M.sh lam' p l.succ j.succ - M.sh lam' p l.castSucc j.castSucc) ∈ rhoDomain 1
  /-- the other interfaces of the second building -/
  dom_none : ∀ p ∈ W, ∀ j, ifaceMatch p₀.1.1 p₀'.1.1 j = none → 1 < Real.exp 1 + (M.lev lam' p j.succ - M.lev lam' p j.castSucc)
  /-- the buildings have the same number of floors -/
  top : floorIndex p₀.1.1 B.top = floorIndex p₀'.1.1 B'.top
  start : M.newR lam' p₀ = p₀'.1.1

/-- **The change of the heights exists**, for `λ' = ℓ'(ũ₀')`, if `Ψ(p₀)` and `Ψ'(p₀')` have the same number of floors (`StartIso.top_eq`). -/
theorem exists_heights (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : GlueReg p₀'.1) (hr' : ∀ j, 0 ≤ p₀'.1.1 j)
    {g' : ∀ c, MovingGerm (𝓕'.T.F c)} (good : 𝓕'.GoodAt K' β' g' p₀') (htop : floorIndex p₀.1.1 B.top = floorIndex p₀'.1.1 B'.top)
    (hA' : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) (hlam : anchorLevel 𝓕'.𝔅 L' hB' A' p₀'.1.2.2 = lam') : Nonempty (M.Heights lam') := by
  have hmem := M.isOpen_U.mem_nhds M.mem_U
  have hx : ContinuousAt (fun p => (p, M.x p)) p₀ := continuousAt_id.prodMk (((M.contDiffOn 0).continuousOn p₀ M.mem_U).continuousAt hmem)
  have hx' : Tendsto (fun p => (p, M.x p)) (𝓝 p₀) (𝓝 (p₀, D.xi0 K' hP)) := by have h := hx.tendsto; rwa [M.start] at h
  have hev := hx'.eventually (D.eventually_contDiffAt_mean hP hβ hβ' hΘ hp hO hp' good hA')
  -- smoothness of the shifts on an open set
  obtain ⟨W₀, h1, hW₀, hpW₀⟩ := _root_.mem_nhds_iff.1 (inter_mem hev hmem)
  have hsh : ∀ (i : Fin (B.top + 1)) (j : Fin (B'.top + 1)), floorIndex p₀.1.1 i = floorIndex p₀'.1.1 j → ∀ m : ℕ,
      ContDiffOn ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => M.sh lam' ((𝓕.PSp N hB).toBase m p) i j) ((𝓕.PSp N hB).toBase m ⁻¹' W₀) := fun i j hij m p hpW => by
    have h2 := (h1 hpW).1 i j hij m p rfl
    have h3 : ContDiffAt ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => (p, M.x ((𝓕.PSp N hB).toBase m p))) p :=
      contDiffAt_id.prodMk ((M.contDiffOn m p (h1 hpW).2).contDiffAt ((M.isOpen_U.preimage ((𝓕.PSp N hB).toBase m).continuous).mem_nhds (h1 hpW).2))
    have h4 := (ContDiffAt.comp p (f := fun p : (𝓕.PSp N hB) m => (p, M.x ((𝓕.PSp N hB).toBase m p))) h2 h3).sub (contDiffAt_const (c := lam' j))
    refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).contDiffWithinAt
    simp only [Function.comp, sh, lev]; ring
  have hshc : ∀ (i : Fin (B.top + 1)) (j : Fin (B'.top + 1)), floorIndex p₀.1.1 i = floorIndex p₀'.1.1 j → ContinuousAt (fun p => M.sh lam' p i j) p₀ := fun i j hij =>
    ((hsh i j hij 0).continuousOn p₀ hpW₀).continuousAt (hW₀.mem_nhds hpW₀)
  have hr : ∀ l, ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.1.1 l) p₀ := fun l => ((continuous_apply l).comp (continuous_fst.comp continuous_fst)).continuousAt
  -- the levels at `p₀`
  obtain ⟨s, hs⟩ := D.exists_mean_start hP hβ hβ' hΘ hp hO hp' good hA'
  have hlev : ∀ j, M.lev lam' p₀ j = gluedShift p₀'.1.1 j - s (floorIndex p₀'.1.1 j) := fun j => by
    have h2 := hs j
    rw [hlam] at h2
    rw [lev, M.start]; linarith
  have hnone : ∀ j : Fin B'.top, ifaceMatch p₀.1.1 p₀'.1.1 j = none → p₀'.1.1 j ≠ 0 := fun j h h0 => by
    obtain ⟨l, hl⟩ := exists_ifaceMatch htop h0
    rw [h] at hl; exact absurd hl (by simp)
  have hdiff : ∀ j : Fin B'.top, ifaceMatch p₀.1.1 p₀'.1.1 j = none → M.lev lam' p₀ j.succ - M.lev lam' p₀ j.castSucc = expProfile (p₀'.1.1 j) := fun j h => by
    have h0 := hnone j h
    rw [hlev, hlev, (gluedShift_succ j).2 h0, Fin.val_succ, floorIndex_succ_of_ne h0, Fin.val_castSucc]; ring
  have hlevc : ∀ j : Fin B'.top, ifaceMatch p₀.1.1 p₀'.1.1 j = none → ContinuousAt (fun p => M.lev lam' p j.succ - M.lev lam' p j.castSucc) p₀ := fun j h => by
    obtain ⟨i, hi, hij⟩ := exists_floorIndex_eq (r := p₀.1.1) (i := floorIndex p₀'.1.1 j) le_rfl (htop ▸ floorIndex_mono _ j.2.le)
    have a1 := hshc ⟨i, Nat.lt_succ_of_le hi⟩ j.succ (by rw [Fin.val_succ, floorIndex_succ_of_ne (hnone j h)]; exact hij)
    have a2 := hshc ⟨i, Nat.lt_succ_of_le hi⟩ j.castSucc hij
    exact (a1.sub a2).congr (Eventually.of_forall fun p => by simp only [sh, Pi.sub_apply]; ring)
  have e1 : ∀ᶠ p in 𝓝 p₀, ∀ l, p₀.1.1 l ≠ 0 → p.1.1 l ≠ 0 := eventually_all.2 fun l => by
    by_cases h : p₀.1.1 l = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact ((hr l).eventually_ne h).mono fun _ h _ => h
  have e2 : ∀ᶠ p in 𝓝 p₀, ∀ j l, ifaceMatch p₀.1.1 p₀'.1.1 j = some l → (p.1.1 l, M.sh lam' p l.succ j.succ - M.sh lam' p l.castSucc j.castSucc) ∈ rhoDomain 1 :=
    eventually_all.2 fun j => eventually_all.2 fun l => by
      by_cases h : ifaceMatch p₀.1.1 p₀'.1.1 j = some l
      swap; · exact Eventually.of_forall fun _ h' => absurd h' h
      have h2 := ifaceMatch_floors h
      refine (((hr l).prodMk ((hshc _ _ h2.2).sub (hshc _ _ h2.1))).eventually ((isOpen_rhoDomain 1).mem_nhds ?_)).mono fun _ h _ => h
      beta_reduce
      rw [(ifaceMatch_eq_some_iff.1 h).2.1]; exact zero_mem_rhoDomain one_pos _
  have e3 : ∀ᶠ p in 𝓝 p₀, ∀ j, ifaceMatch p₀.1.1 p₀'.1.1 j = none → 1 < Real.exp 1 + (M.lev lam' p j.succ - M.lev lam' p j.castSucc) := eventually_all.2 fun j => by
    by_cases h : ifaceMatch p₀.1.1 p₀'.1.1 j = none
    swap; · exact Eventually.of_forall fun _ h' => absurd h' h
    have h2 : 1 < Real.exp 1 + (M.lev lam' p₀ j.succ - M.lev lam' p₀ j.castSucc) := by
      rw [hdiff j h]; have := one_sub_exp_lt_expProfile ((hr' j).lt_of_ne' (hnone j h)); linarith
    exact ((continuousAt_const.add (hlevc j h)).eventually (lt_mem_nhds h2)).mono fun _ h _ => h
  obtain ⟨W, hW, hWo, hpW⟩ := _root_.mem_nhds_iff.1 (e1.and (e2.and (e3.and (hW₀.mem_nhds hpW₀))))
  refine ⟨⟨W, hWo, hpW, fun p hp => (h1 (hW hp).2.2.2).2, fun i j hij m => (hsh i j hij m).mono fun p hp => (hW hp).2.2.2, fun p hp => (hW hp).1, fun p hp => (hW hp).2.1, fun p hp => (hW hp).2.2.1, htop, ?_⟩⟩
  funext j
  rcases h : ifaceMatch p₀.1.1 p₀'.1.1 j with _ | l
  · rw [M.newR_of_none lam' h, hdiff j h]
    rw [expProfile, add_sub_cancel, Real.log_exp, inv_inv]
  · obtain ⟨h2, h3, -⟩ := ifaceMatch_eq_some_iff.1 h
    rw [M.newR_of_match lam' h, h3, h2, SFT.newR, orbitRho_zero]

namespace Heights

variable {M lam'} (T : M.Heights lam')

/-- **The shifts are sc-smooth on `W`**, also where parameters `r_l` vanish. -/
theorem isScSmooth_sh {i : Fin (B.top + 1)} {j : Fin (B'.top + 1)} (h : floorIndex p₀.1.1 i = floorIndex p₀'.1.1 j) :
    IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const ℝ) T.W fun p => M.sh lam' p i j := isScSmooth_of_contDiffOn T.isOpen_W (T.contDiffOn_sh i j h)

include T in
theorem ne_zero_of_none {j : Fin B'.top} (h : ifaceMatch p₀.1.1 p₀'.1.1 j = none) : p₀'.1.1 j ≠ 0 := fun h0 => by
  obtain ⟨l, hl⟩ := exists_ifaceMatch (Heights.top T) h0
  rw [h] at hl; exact absurd hl (by simp)

theorem contDiffOn_newR (m : ℕ) : ContDiffOn ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => M.newR lam' ((𝓕.PSp N hB).toBase m p)) ((𝓕.PSp N hB).toBase m ⁻¹' T.W) := contDiffOn_pi.2 fun j => by
  have hle : ((m : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
  rcases h : ifaceMatch p₀.1.1 p₀'.1.1 j with _ | l
  · simp only [M.newR_of_none lam' h]
    obtain ⟨i, hi, hij⟩ := exists_floorIndex_eq (r := p₀.1.1) (i := floorIndex p₀'.1.1 j) le_rfl (T.top ▸ floorIndex_mono _ j.2.le)
    have a1 := T.contDiffOn_sh ⟨i, Nat.lt_succ_of_le hi⟩ j.succ (by rw [Fin.val_succ, floorIndex_succ_of_ne (T.ne_zero_of_none h)]; exact hij) m
    have a2 := T.contDiffOn_sh ⟨i, Nat.lt_succ_of_le hi⟩ j.castSucc hij m
    have a3 : ContDiffOn ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => Real.exp 1 + (M.lev lam' ((𝓕.PSp N hB).toBase m p) j.succ - M.lev lam' ((𝓕.PSp N hB).toBase m p) j.castSucc)) ((𝓕.PSp N hB).toBase m ⁻¹' T.W) :=
      (contDiffOn_const.add (a1.sub a2)).congr fun p _ => by simp only [sh]; ring
    exact (a3.log fun p hp => (one_pos.trans (T.dom_none _ hp j h)).ne').inv fun p hp => (Real.log_pos (T.dom_none _ hp j h)).ne'
  · simp only [M.newR_of_match lam' h]
    have h2 := ifaceMatch_floors h
    have a1 : ContDiffOn ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => ((𝓕.PSp N hB).toBase m p).1.1 l) ((𝓕.PSp N hB).toBase m ⁻¹' T.W) := by
      obtain ⟨V, U, D₁, hU⟩ := 𝓕.exists_psp_parts N hB m
      simp only [fun p => (hU p).2.1]
      obtain ⟨R, A₁, V₁, hR⟩ := exists_gsp_parts N hB m
      exact ((contDiff_pi.1 R.contDiff l).comp U.contDiff).contDiffOn.congr fun p _ => by rw [hR]; rfl
    exact ((contDiffOn_orbitRho 1).of_le hle).comp (a1.prodMk ((T.contDiffOn_sh _ _ h2.2 m).sub (T.contDiffOn_sh _ _ h2.1 m))) fun p hp => T.dom _ hp j l h

/-- **The new parameters `r'(p)` are sc-smooth on `W`**, also where parameters `r_l` vanish. -/
theorem isScSmooth_newR : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (Fin B'.top → ℝ)) T.W (M.newR lam') := isScSmooth_of_contDiffOn T.isOpen_W T.contDiffOn_newR

/-- **`r'_j = 0` if and only if `r_l = 0`** for the corresponding interface `l`. -/
theorem newR_eq_zero_iff {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) {j : Fin B'.top} {l : Fin B.top} (h : ifaceMatch p₀.1.1 p₀'.1.1 j = some l) : M.newR lam' p j = 0 ↔ p.1.1 l = 0 := by
  rw [M.newR_of_match lam' h]; exact orbitRho_eq_zero_iff (T.dom p hp j l h)

/-- For the interfaces `j` with `r'_j(p₀') ≠ 0` the parameter remains positive. -/
theorem newR_pos_of_none {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) {j : Fin B'.top} (h : ifaceMatch p₀.1.1 p₀'.1.1 j = none) : 0 < M.newR lam' p j := by
  rw [M.newR_of_none lam' h]; exact inv_pos.2 (Real.log_pos (T.dom_none p hp j h))

/-- **`r'(p) ≥ 0`** if `r(p) ≥ 0`. -/
theorem newR_nonneg {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) (hr : ∀ l, 0 ≤ p.1.1 l) (j : Fin B'.top) : 0 ≤ M.newR lam' p j := by
  rcases h : ifaceMatch p₀.1.1 p₀'.1.1 j with _ | l
  · exact (T.newR_pos_of_none hp h).le
  · rw [M.newR_of_match lam' h]; exact orbitRho_nonneg (hr l) (T.dom p hp j l h)

/-- **`ϕ(r'_j) = lev_{j+1} - lev_j`** if `r'_j ≠ 0`. -/
theorem expProfile_newR {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) (hr : ∀ l, 0 ≤ p.1.1 l) {j : Fin B'.top} (h0 : M.newR lam' p j ≠ 0) :
    expProfile (M.newR lam' p j) = M.lev lam' p j.succ - M.lev lam' p j.castSucc := by
  rcases h : ifaceMatch p₀.1.1 p₀'.1.1 j with _ | l
  · rw [M.newR_of_none lam' h, expProfile, inv_inv, Real.exp_log (one_pos.trans (T.dom_none p hp j h)), add_sub_cancel_left]
  · have h1 : p.1.1 l ≠ 0 := fun h1 => h0 ((T.newR_eq_zero_iff hp h).2 h1)
    have h2 := orbitRho_spec one_pos ((hr l).lt_of_ne' h1) (T.dom p hp j l h)
    rw [one_mul] at h2
    rw [M.newR_of_match lam' h]
    refine h2.trans ?_
    rw [sh, sh, (gluedShift_succ l).2 h1]; ring

/-- **The floors of `Ψ(p)` and of the new parameters correspond** as at `p₀`. -/
theorem floorIndex_eq {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) {i j : ℕ} (hi : i ≤ B.top) (hj : j ≤ B'.top) (h : floorIndex p₀.1.1 i = floorIndex p₀'.1.1 j) :
    floorIndex p.1.1 i = floorIndex (M.newR lam' p) j :=
  floorIndex_eq_of_match (fun l h0 => by by_contra h1; exact T.pos p hp l h1 h0) (fun j h0 => by
    rcases h1 : ifaceMatch p₀.1.1 p₀'.1.1 j with _ | l
    · exact absurd h0 (T.newR_pos_of_none hp h1).ne'
    · exact (ifaceMatch_eq_some_iff.1 h1).1) (fun j l h1 => T.newR_eq_zero_iff hp h1) hi hj h

/-- **The normalization determines the shifts of the floors**: `ℓ'_j(w_p ∘ φ_p⁻¹) = d + s'_j + λ'_j`, where `d` is the value of `lev` at the lowest floor glued to `j`. After the shift by `-d` the
map has the averages `s'_j + λ'_j` of a glued map with parameters `r'` and `ℓ'(ũ') = λ'`. -/
theorem gluedShift_newR {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) (hr : ∀ l, 0 ≤ p.1.1 l) (j : Fin (B'.top + 1)) :
    D.mean A' (p, M.x p) j = M.lev lam' p (floorBottom (M.newR lam' p) j) + gluedShift (M.newR lam' p) j + lam' j := by
  rw [gluedShift_of_levels (f := M.lev lam' p) (fun l h => T.expProfile_newR hp hr h) j]; simp only [lev]; ring

/-- The shift `σ_{ij}` is `d + s'_j - s_i`. -/
theorem sh_eq {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) (hr : ∀ l, 0 ≤ p.1.1 l) (i : Fin (B.top + 1)) (j : Fin (B'.top + 1)) :
    M.sh lam' p i j = M.lev lam' p (floorBottom (M.newR lam' p) j) + gluedShift (M.newR lam' p) j - gluedShift p.1.1 i := by
  rw [gluedShift_of_levels (f := M.lev lam' p) (fun l h => T.expProfile_newR hp hr h) j, sh]; ring

/-- **Uniqueness**: if `ℓ'_j(w_p ∘ φ_p⁻¹) = d(k_j) + s_j(ρ) + λ'_j` with parameters `ρ ≥ 0` which vanish where `r'` vanishes, then `ρ = r'` and `d` is the shift above. -/
theorem newR_unique {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) (hr : ∀ l, 0 ≤ p.1.1 l) {ρ : Fin B'.top → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (h0 : ∀ j, M.newR lam' p j = 0 ↔ ρ j = 0) {d : ℕ → ℝ}
    (h : ∀ j : Fin (B'.top + 1), D.mean A' (p, M.x p) j = d (floorIndex ρ j) + gluedShift ρ j + lam' j) :
    ρ = M.newR lam' p ∧ ∀ j : Fin (B'.top + 1), d (floorIndex (M.newR lam' p) j) = M.lev lam' p (floorBottom (M.newR lam' p) j) :=
  eq_of_levels (f := M.lev lam' p) (T.newR_nonneg hp hr) (fun l h => T.expProfile_newR hp hr h) hρ h0 fun j => by rw [lev, h j]; ring

end Heights

end MovedPoints

end BuildingFamily

/-! ## 4. The charts -/

namespace ChartData

variable [T2Space Q] {δ : WeightSequence J} {X X' : ChartData δ}

/-- **The change of the heights for two charts**, with the slices `ℓ = λ` and `ℓ' = λ'`. -/
theorem exists_heights [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) {Θ : RN X.N → RN X'.N} (hΘ : ContDiff ℝ ∞ Θ)
    {S : BuildingFamily.StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀'} {D : BuildingFamily.MoveData S} (M : BuildingFamily.MovedPoints D X'.K X'.pts_subset) : Nonempty (M.Heights X'.lam) :=
  M.exists_heights X'.lam X.hβ X'.hβ hΘ (.of_mem (mem_glueDom hp)) (goodAt hp).param (.of_mem (mem_glueDom hp')) (r_nonneg hp') (goodAt hp') (S.top_eq X.anchor_off X'.anchor_off) X'.anchor_off (level_eq hp')

/-- **Moved points and the change of the heights exist** for every isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')`, `p₀ ∈ O`, `p₀' ∈ O'`. -/
theorem exists_movedPoints_heights [CompactSpace Q] [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O)
    (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')) :
    ∃ (Θ : RN X.N → RN X'.N) (S : BuildingFamily.StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀') (D : BuildingFamily.MoveData S), ContDiff ℝ ∞ Θ ∧ (∀ q, Θ (X.L.emb q) = X'.L.emb q) ∧
      (∀ c y c' y', Φ₀.φ.φ (X.pr p₀ ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO p₀) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y') ∧
      ∃ M : BuildingFamily.MovedPoints D X'.K X'.pts_subset, Nonempty (M.Heights X'.lam) := by
  obtain ⟨Θ, S, D, h1, h2, h3, ⟨M⟩⟩ := exists_movedPoints hp hp' Φ₀
  exact ⟨Θ, S, D, h1, h2, h3, M, exists_heights hp hp' h1 M⟩

end ChartData

end SFT
