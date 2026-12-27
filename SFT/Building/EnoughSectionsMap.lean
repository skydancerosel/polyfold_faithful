import SFT.Building.EnoughSections
import SFT.Building.CylRegularRepBuilding
import SFT.Building.GluedCylinder
import SFT.Building.GluedStability

/-!
# Enough smooth forms off the ends: maps and buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `EndSystem.Partition.exists_glue`: elements of the domains of the operators on the parts of a surface come from one element of the domain of the operator on the surface.
* **`exists_enough_map`**: for a smooth map with ends over periodic orbits, finitely many smooth forms which vanish near the punctures and the nodal points complement, on every level, the image of the
  linearized operator with all asymptotic constants. **`exists_enough_parts`**: they can be taken zero on all parts of a partition on which the operator is onto.
* **`Building.exists_enough`**: for a building of all classes over a compact target which is `J̃`-holomorphic on its trivial cylinders, the forms can be taken zero on all trivial cylinders. The operator is
  the linearized operator at gluing parameters `0`, with independent asymptotic constants at both points of every interface pair, i.e. on the sum of the tangent spaces of the floors. The building may have
  height one, which is the case of one floor. **`Building.IsHolomorphic.exists_enough`** is the case of a point of the zero set.
* In all cases there is one `L`, for given coordinates at the punctures and the nodal points, such that the forms vanish for `s ≥ L - 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface EndSystem.EndBundle

/-! ## 1. From the parts to the surface -/

namespace EndSystem.Partition

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (𝒰 : W.Partition I) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ m : ℕ}
  {B : W.EndBundle F} {B' : ∀ i, (𝒰.sys i).EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : ∀ i, (𝒰.surf i).S → F →L[ℝ] E2 →L[ℝ] F}
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {C' : I → Type} [∀ i, NormedAddCommGroup (C' i)] [∀ i, NormedSpace ℝ (C' i)] [∀ i, FiniteDimensional ℝ (C' i)]

/-- **Elements `x' i` of the domains of the operators on the parts come from one element `x` of the domain of the operator on the surface**, and the values of the operators agree. -/
theorem exists_glue (hP : ∀ i y, (B' i).P y = B.P (𝒰.val i y)) (hK : ∀ i y, (B' i).K y = B.K (𝒰.val i y)) (hA : ∀ i, ∀ y ∉ (𝒰.sys i).pts, A' i y = A (𝒰.val i y))
    (hB : B.IsMatched) (hB' : ∀ i, (B' i).IsMatched) (hz : B.IsZeroOrder A) (hz' : ∀ i, (B' i).IsZeroOrder (A' i)) (Z : B.EndFields A C) (Z' : ∀ i, (B' i).EndFields (A' i) (C' i))
    (σ : C ≃ₗ[ℝ] ∀ i, C' i) (hℓ : 2 ≤ ℓ) (m : ℕ)
    (hr : ∀ z i, ∃ r ∈ (B' i).secs (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m, ∀ y ∉ (𝒰.sys i).pts, r y = Z.X z (𝒰.val i y) - (Z' i).X (σ z i) y)
    (x : ∀ i, ((ScBanach.const (C' i)).prod (sec (hB' i) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m) :
    ∃ x₀ : ((ScBanach.const C).prod (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m, ∀ i y, B.ev hℓ m (𝒰.val i y) (Z.crFull hB hz hℓ m x₀) = (B' i).ev hℓ m y ((Z' i).crFull (hB' i) (hz' i) hℓ m (x i)) := by
  classical
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  choose r hr1 hr2 using hr (σ.symm fun i => (x i).1)
  choose j hj using fun y : X.S => 𝒰.exists_val y
  choose y' hy' using hj
  obtain ⟨w, hw⟩ := exists_sec hB (m := m) (h := fun y => sev (hB' (j y)) hℓ' m (y' y) (x (j y)).2 - r (j y) (y' y)) ((𝒰.mem_secs_iff hP).2 fun i => by
    convert Submodule.sub_mem _ (sev_mem (hB' i) (x i).2) (hr1 i) using 1
    funext y
    exact 𝒰.val_congr (fun i y => sev (hB' i) hℓ' m y (x i).2 - r i y) (hy' (𝒰.val i y)))
  refine ⟨(σ.symm fun i => (x i).1, w), fun i y => ?_⟩
  have hS3 : ∀ y ∉ (𝒰.sys i).pts, sev (hB' i) hℓ' m y (x i).2 + (Z' i).X (x i).1 y = sev hB hℓ' m (𝒰.val i y) w + Z.X (σ.symm fun i => (x i).1) (𝒰.val i y) := fun y hy => by
    have h1 : sev hB hℓ' m (𝒰.val i y) w = sev (hB' i) hℓ' m y (x i).2 - r i y :=
      (hw _).trans (𝒰.val_congr (fun i y => sev (hB' i) hℓ' m y (x i).2 - r i y) (hy' (𝒰.val i y)))
    rw [h1, hr2 i y hy, σ.apply_symm_apply]; abel
  refine (Z.crFull_ev hB hz hℓ m (σ.symm fun i => (x i).1) w _).trans (Eq.trans ?_ ((Z' i).crFull_ev (hB' i) (hz' i) hℓ m (x i).1 (x i).2 y).symm)
  refine (𝒰.cr_restr hP hK hA i y fun hy => (mdiff_of_maps (by omega) (sev_mem hB w).1 hy).add ((Z.smooth (σ.symm fun i => (x i).1) _ hy).mdifferentiableAt (by simp))).symm.trans ?_
  by_cases hy : y ∈ (𝒰.sys i).pts
  · rw [cr_pt _ _ hy, cr_pt _ _ hy]
  · have h1 : (fun y => sev (hB' i) hℓ' m y (x i).2 + (Z' i).X (x i).1 y) =ᶠ[𝓝 y] fun y => sev hB hℓ' m (𝒰.val i y) w + Z.X (σ.symm fun i => (x i).1) (𝒰.val i y) :=
      (EndSystem.eventually_notMem hy).mono fun z hz => hS3 z hz
    have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, F))
    have h3 : (𝒰.surf i).d (fun y => sev (hB' i) hℓ' m y (x i).2 + (Z' i).X (x i).1 y) y = (𝒰.surf i).d (fun y => sev hB hℓ' m (𝒰.val i y) w + Z.X (σ.symm fun i => (x i).1) (𝒰.val i y)) y := h2
    rw [cr_off _ _ hy, cr_off _ _ hy, EndBundle.dbar, EndBundle.dbar, if_neg hy, if_neg hy]
    exact congrArg₂ (fun (D : E2 →L[ℝ] F) v => (1 / 2 : ℝ) • ((B' i).P y ∘L D + (B' i).K y ∘L D ∘L (𝒰.surf i).j.J y) + A' i y v) h3.symm (hS3 y hy).symm

end EndSystem.Partition

/-! ## 2. Maps -/

section Map

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ]

/-- The linearized operator with all asymptotic constants is sc-Fredholm. -/
theorem isScFredholm_crFull (ho : HasOrbitEnds W J a u) (D : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsScFredholm ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ) :=
  (EndSystem.EndBundle.EndFields.isScFredholm_of_ends _ _ _ hℓ (isAsymptotic_mapBundle 𝒜 h ho)).1

/-- **Finitely many smooth forms off the ends complement the image of the linearized operator** with all asymptotic constants, on every level. -/
theorem exists_enough_map (ho : HasOrbitEnds W J a u) (D : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (N : ℕ) (s : Fin N → X.S → E2 →L[ℝ] ℝ × (ι → ℝ)), (∀ i, (mapBundle 𝒜 h).IsOffForm (s i)) ∧ ∀ m, ∃ σ : Fin N → ((mapBundle 𝒜 h).sp ℓ hℓ) m, (∀ i y, (mapBundle 𝒜 h).ev hℓ m y (σ i) = s i y) ∧
      LinearIndependent ℝ σ ∧ IsCompl (LinearMap.range ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) (Submodule.span ℝ (range σ)) :=
  exists_enough (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (isAsymptotic_mapBundle 𝒜 h ho) hℓ (isScFredholm_crFull 𝒜 h ho D hℓ)

/-- **The forms can be taken zero on the parts of a partition on which the operator is onto.** -/
theorem exists_enough_parts {I : Type} [Fintype I] (𝒰 : W.Partition I) [∀ i, Fintype (𝒰.sys i).Γ] (ho : HasOrbitEnds W J a u) (D : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {T : Set I}
    (hT : ∀ i ∈ T, Surjective (((𝒰.choice D i).fields 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ 0)) :
    ∃ (N : ℕ) (s : Fin N → X.S → E2 →L[ℝ] ℝ × (ι → ℝ)), (∀ i, (mapBundle 𝒜 h).IsOffForm (s i)) ∧ (∀ k, ∀ i ∈ T, ∀ y ∈ 𝒰.U i, s k y = 0) ∧
      ∀ m, ∃ σ : Fin N → ((mapBundle 𝒜 h).sp ℓ hℓ) m, (∀ i y, (mapBundle 𝒜 h).ev hℓ m y (σ i) = s i y) ∧
        LinearIndependent ℝ σ ∧ IsCompl (LinearMap.range ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) (Submodule.span ℝ (range σ)) := by
  classical
  set B := mapBundle 𝒜 h with hB
  let B' : ∀ i, (𝒰.sys i).EndBundle (ℝ × (ι → ℝ)) := fun i => mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))
  have hK : ∀ i y, (B' i).K y = B.K (𝒰.val i y) := fun _ _ => rfl
  obtain ⟨N, s, h1, h2, h3⟩ := exists_enough_off (Y := {y | ∃ i ∈ T, y ∈ 𝒰.U i}) (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (isAsymptotic_mapBundle 𝒜 h ho) hℓ
    (isScFredholm_crFull 𝒜 h ho D hℓ) fun v hv => by
      -- the preimages on the parts in `T`
      choose w hw using fun i => (B' i).exists_form (hℓ := hℓ) ((𝒰.mem_forms_iff hK).1 (B.ev_mem_forms v) i)
      have hx : ∀ i, ∃ x, i ∈ T → ((𝒰.choice D i).fields 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ 0 x = w i := fun i => by
        by_cases hi : i ∈ T
        · obtain ⟨x, hx⟩ := hT i hi (w i)
          exact ⟨x, fun _ => hx⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose x hx using hx
      obtain ⟨x₀, hx₀⟩ := 𝒰.exists_glue (B' := B') (fun _ _ => rfl) hK (fun i _ hy => mapTerm_restr 𝒜 h fun h1 => hy ((EndSystem.pts_restr (𝒰.sat i)).2 h1)) (isMatched_mapBundle 𝒜 h)
        (fun i => isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 h) (fun i => isZeroOrder_mapTerm 𝒜 _) (D.fields 𝒜 h) (fun i => (𝒰.choice D i).fields 𝒜 _) 𝒰.constE hℓ 0
        (fun z i => 𝒰.exists_sub_choice 𝒜 h D z i _ 0) fun i => if i ∈ T then x i else 0
      have h4 : ∀ i, ∀ y ∈ 𝒰.U i, B.ev hℓ 0 y ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ 0 x₀) = if i ∈ T then B.ev hℓ 0 y v else 0 := fun i y hy => by
        obtain ⟨y, rfl⟩ := exists_pval (hU := 𝒰.closed i) hy
        refine (hx₀ i y).trans ?_
        by_cases hi : i ∈ T
        · rw [if_pos hi, if_pos hi, hx i hi]; exact hw i y
        · rw [if_neg hi, if_neg hi, map_zero, map_zero]
      refine ⟨v - (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ 0 x₀, ?_, ?_, x₀, by rw [sub_sub_cancel]⟩
      · have h5 : ∀ y, ∃ c : ℝ, ∀ᶠ z in 𝓝 y, B.ev hℓ 0 z (v - (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ 0 x₀) = c • B.ev hℓ 0 z v := fun y => by
          obtain ⟨i, hi, -⟩ := 𝒰.cover y
          by_cases hiT : i ∈ T
          · refine ⟨0, ?_⟩
            filter_upwards [(𝒰.U i).isOpen.mem_nhds hi] with z hz
            rw [map_sub, h4 i z hz, if_pos hiT, sub_self, zero_smul]
          · refine ⟨1, ?_⟩
            filter_upwards [(𝒰.U i).isOpen.mem_nhds hi] with z hz
            rw [map_sub, h4 i z hz, if_neg hiT, sub_zero, one_smul]
        refine ⟨(B.ev_mem_forms _).1, fun y hy => ?_, fun y hy => ?_⟩
        · obtain ⟨c, hc⟩ := h5 y
          refine SmNear.congr ((smNear_const c y).smul (hv.smooth y hy)) ?_
          filter_upwards [hc] with z hz
          rw [hz]; rfl
        · obtain ⟨c, hc⟩ := h5 y
          filter_upwards [hc, hv.zero y hy] with z h6 h7
          rw [h6, h7, smul_zero]
      · rintro y ⟨i, hi, hy⟩
        rw [map_sub, h4 i y hy, if_pos hi, sub_self]
  exact ⟨N, s, h1, fun k i hi y hy => h2 k y ⟨i, hi, hy⟩, h3⟩

end Map

/-! ## 3. Buildings -/

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {d : WeightSequence J} {α : Building H 3 (d.δ 0).δ}

open Classical in
variable (α) in
/-- The component of a point of a trivial cylinder; one value for all other points. -/
def cylIndex (x : α.dom.S) : Option (ConnectedComponents α.dom.S) := if α.data.IsTrivialCyl x then some (x : ConnectedComponents α.dom.S) else none

lemma cylIndex_pos {x : α.dom.S} (h : α.data.IsTrivialCyl x) : cylIndex α x = some (x : ConnectedComponents α.dom.S) := if_pos h

lemma cylIndex_neg {x : α.dom.S} (h : ¬ α.data.IsTrivialCyl x) : cylIndex α x = none := if_neg h

/-- **The partition of a building into its trivial cylinders and the union of the other components.** -/
def cylParts (α : Building H 3 (d.δ 0).δ) : (α.ends d).Partition (Option (ConnectedComponents α.dom.S)) :=
  EndSystem.Partition.ofMap (cylIndex α) ((IsLocallyConstant.iff_exists_open _).2 fun x => by
      have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
      refine ⟨connectedComponent x, isOpen_connectedComponent, mem_connectedComponent, fun y hy => ?_⟩
      by_cases hx : α.data.IsTrivialCyl x
      · rw [cylIndex_pos hx, cylIndex_pos (hx.of_mem hy), ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy).symm]
      · have hy' : ¬ α.data.IsTrivialCyl y := fun h => hx (h.of_mem (connectedComponent_eq hy ▸ mem_connectedComponent))
        rw [cylIndex_neg hx, cylIndex_neg hy']) fun x y hxy => by
    have h1 : ∀ z ∈ s(x, y), ¬ α.data.IsTrivialCyl z := fun z hz h => hxy.2 z hz (h.mem_punct ⟨_, hxy.1, hz⟩)
    rw [cylIndex_neg (h1 x (Sym2.mem_mk_left _ _)), cylIndex_neg (h1 y (Sym2.mem_mk_right _ _))]

/-- **Enough smooth forms off the ends and off the trivial cylinders**, for a building of all classes which is `J̃`-holomorphic on its trivial cylinders. The operator is the linearized operator at gluing
parameters `0` with all asymptotic constants, independent at both points of every interface pair. The forms do not depend on the level. -/
theorem exists_enough [CompactSpace Q] (hl : ∀ m, α.IsLevel d m) (hol : ∀ y, α.data.IsTrivialCyl y → y ∉ α.data.punct → y ∉ α.dom.nodalPts → ∀ v,
      α.dom.tmap α.data.a α.data.u y (α.dom.j.J y v) = J.Jtilde (α.data.u y) (α.dom.tmap α.data.a α.data.u y v))
    [Fintype (α.ends d).Γ] (D : PunctChoice (α.ends d) J α.data.a α.data.u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (N : ℕ) (s : Fin N → α.dom.S → E2 →L[ℝ] ℝ × (ι → ℝ)), (∀ i, (mapBundle 𝒜 (isSmoothCylMap hl)).IsOffForm (s i)) ∧ (∀ k y, α.data.IsTrivialCyl y → s k y = 0) ∧
      (∀ φ : α.dom.S → OpenPartialHomeomorph α.dom.S ℂ, (∀ x ∈ (α.ends d).pts, α.dom.IsHolChart (φ x) x) → ∃ L : ℝ, ∀ k, ∀ x ∈ (α.ends d).pts, ∀ p : ℝ × ℝ, L - 1 ≤ p.1 → s k (α.dom.polar (φ x) p) = 0) ∧
      ∀ m, ∃ σ : Fin N → ((mapBundle 𝒜 (isSmoothCylMap hl)).sp ℓ hℓ) m, (∀ i y, (mapBundle 𝒜 (isSmoothCylMap hl)).ev hℓ m y (σ i) = s i y) ∧ LinearIndependent ℝ σ ∧
        IsCompl (LinearMap.range ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m).toLinearMap) (Submodule.span ℝ (range σ)) := by
  classical
  have hf1 : Finite (ConnectedComponents α.dom.S) := finite_components
  let _ : Fintype (ConnectedComponents α.dom.S) := Fintype.ofFinite _
  let _ : ∀ i, Fintype ((cylParts α).sys i).Γ := fun i => ((cylParts α).sys i).finite.fintype
  have hC : ∀ x, α.data.IsTrivialCyl x → ((cylParts α).U (some (x : ConnectedComponents α.dom.S)) : Set α.dom.S) = connectedComponent x := fun x hx => by
    ext y
    change cylIndex α y = some (x : ConnectedComponents α.dom.S) ↔ _
    constructor
    · intro h1
      by_cases hy : α.data.IsTrivialCyl y
      · rw [cylIndex_pos hy, Option.some_inj, ConnectedComponents.coe_eq_coe] at h1
        exact h1 ▸ mem_connectedComponent
      · rw [cylIndex_neg hy] at h1; exact absurd h1 (by simp)
    · intro hy
      rw [cylIndex_pos (hx.of_mem hy), ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy).symm]
  obtain ⟨N, s, h1, h2, h3⟩ := exists_enough_parts 𝒜 (isSmoothCylMap hl) (cylParts α) (hasOrbitEnds hl) D hℓ (T := {i | ∃ x, α.data.IsTrivialCyl x ∧ i = some (x : ConnectedComponents α.dom.S)}) (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, h4⟩ := cyl_regular_component 𝒜 hl hx ((cylParts α).closed _) (hC x hx) (fun y hy => hol y (hx.of_mem (hC x hx ▸ hy))) ((cylParts α).choice D _)
    exact (h4 hℓ 0).1)
  refine ⟨N, s, h1, fun k y hy => h2 k _ ⟨y, hy, rfl⟩ y ?_, fun φ hφ => IsOffForm.exists_bound h1 φ hφ, h3⟩
  exact cylIndex_pos hy

/-- **Enough smooth forms at a point of the zero set**: `α` is a `J̃`-holomorphic building of all classes. -/
theorem IsHolomorphic.exists_enough [CompactSpace Q] (hh : α.IsHolomorphic) (hl : ∀ m, α.IsLevel d m) [Fintype (α.ends d).Γ] (D : PunctChoice (α.ends d) J α.data.a α.data.u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (N : ℕ) (s : Fin N → α.dom.S → E2 →L[ℝ] ℝ × (ι → ℝ)), (∀ i, (mapBundle 𝒜 (isSmoothCylMap hl)).IsOffForm (s i)) ∧ (∀ k y, α.data.IsTrivialCyl y → s k y = 0) ∧
      (∀ φ : α.dom.S → OpenPartialHomeomorph α.dom.S ℂ, (∀ x ∈ (α.ends d).pts, α.dom.IsHolChart (φ x) x) → ∃ L : ℝ, ∀ k, ∀ x ∈ (α.ends d).pts, ∀ p : ℝ × ℝ, L - 1 ≤ p.1 → s k (α.dom.polar (φ x) p) = 0) ∧
      ∀ m, ∃ σ : Fin N → ((mapBundle 𝒜 (isSmoothCylMap hl)).sp ℓ hℓ) m, (∀ i y, (mapBundle 𝒜 (isSmoothCylMap hl)).ev hℓ m y (σ i) = s i y) ∧ LinearIndependent ℝ σ ∧
        IsCompl (LinearMap.range ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m).toLinearMap) (Submodule.span ℝ (range σ)) :=
  Building.exists_enough 𝒜 hl (fun y _ h1 h2 v => hh y h1 h2 v) D hℓ

end Building

end SFT
