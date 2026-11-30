import GWMemoir.GwIsoUnif

/-!
# Local and tangent faithfulness of the uniformizer at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12 (pp. 67–69), with the faithfulness conditions of `GWMemoir.ReductionsRegularity`
(`IsLocallyFaithful`, `IsTangentFaithfulAt`, the hypotheses `hLF`, `hTF` of the regularity
statements there), for the uniformizer `gwIsoU_unif_partial` of `GWMemoir.GwIsoUnif` (the
sphere with one nodal pair, `u ≡ 0`, the slice `a = 0`, isotropy `ℤ/2 = {1, R}`).

The group is not trivial here, so the conditions are not read off a subsingleton group: the
proofs use a vector `w ∈ SE₀` with `R w = -w ≠ w` (`gwIsoKD_moved_of`, the section
`η(y) = y₁ e` of `GWMemoir.GwIsoKDenseWit`).

* `gwIsoU_exists_moved`: for `E ≠ 0` such a vector exists on every atlas of the uniformizer;
  `gwIsoU_eq_one_of_moved`: an element of `ℤ/2` leaving it unchanged is `1`.
* **`gwIsoU_isLocallyFaithful_partial`**: no `g ≠ 1` is the identity near a point of `SE₀`
  (a linear map which is the identity near a point is the identity).
* **`gwIsoU_isTangentFaithfulAt_partial`**: at every smooth point `y`, `Tg = id` on `T_y SE₀`
  forces `g = 1`; the tangent vector `[y, w]` is sent to `[y, R w] = [y, -w]`.
* **`gwIsoU_witness_partial`**: for every `E ≠ 0` and every symplectic form `ω` there are an
  atlas, an `R`-symmetry and weights with all hypotheses; the uniformizer is centred at the
  constant map, its group has an element `g ≠ 1` moving a point, and it is locally and
  tangent faithful.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace GWMemoir

section Faith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ΨU" => gwIsoU_unif_partial om S hD hS hF hδ0 hδ

include hS hF hδ in
/-- **A vector moved by `R`**: for `E ≠ 0`, on every atlas with stereographic neck charts and
`gwIsoKI_Far`, `SE₀` contains `w` with `R w = -w ≠ w`. -/
theorem gwIsoU_exists_moved [Nontrivial E] :
    ∃ w : SE 0, gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 w = -w ∧
      gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 w ≠ w := by
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨v, hv, -, hT, hTne, -⟩ :=
    gwIsoKD_moved_of A S j hS hF e he δ h0 hmono hδ Neck.isCutoff_stdCutoff
  let w : SE 0 := ⟨v, (ScBanach.mem_levelSub _).2 hv⟩
  have hw := gwIsoU_actG_val S hD (g := Multiplicative.ofAdd 1) rfl w
  refine ⟨w, Subtype.ext (hw.trans hT), fun h => hTne ?_⟩
  rw [← hw, h]

/-- An element of `ℤ/2` leaving unchanged a vector moved by `R` is `1`. -/
theorem gwIsoU_eq_one_of_moved {w : SE 0}
    (hw : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 w ≠ w)
    {g : Multiplicative (ZMod 2)} (hg : gwIso_actG A S δ h0 hmono g 0 w = w) : g = 1 := by
  rcases gwIsoU_toAdd g with h | h
  · exact Multiplicative.toAdd.injective h
  · obtain rfl : g = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h
    exact absurd hg hw

/-- **The uniformizer at the self-node is locally faithful** (`hLF`), for `E ≠ 0`: no element
`g ≠ 1` of `ℤ/2` is the identity near a point of `SE₀`. -/
theorem gwIsoU_isLocallyFaithful_partial [Nontrivial E] :
    IsLocallyFaithful (gwIsoU_unif_partial om S hD hS hF hδ0 hδ) := by
  intro g q hq
  obtain ⟨w, -, hw⟩ := gwIsoU_exists_moved S hD hS hF hδ
  let e : SE 0 → gwIsoU_O hD := fun v => ULift.up ⟨v, trivial⟩
  have he : Continuous e := continuous_uliftUp.comp (continuous_id.subtype_mk _)
  have hq' : ∀ᶠ v in 𝓝 q.down.1,
      (gwIsoU_unif_partial om S hD hS hF hδ0 hδ).act.smul g (e v) = e v :=
    (he.tendsto q.down.1).eventually hq
  have hinv : ∀ᶠ v in 𝓝 q.down.1, (gwIso_actG A S δ h0 hmono g.down 0).toLinearMap v = v :=
    hq'.mono fun v hv => congrArg (fun p : gwIsoU_O hD => p.down.1) hv
  have h1 := gwIso_linear_eq_of_eventually _ hinv w
  exact ULift.ext _ _ (gwIsoU_eq_one_of_moved S hD hw h1)

/-- **The uniformizer at the self-node is tangent-faithful at every smooth point** (`hTF`), for
`E ≠ 0`: if `Tg = id` on `T_y SE₀`, then `g = 1`.  In the single chart of `SE₀`, `Tg` is
`(g, g)` (`tangentChartMap_tangentMap_of_linear`), and the vector `(y, w)` with `R w ≠ w` is
moved by `R`. -/
theorem gwIsoU_isTangentFaithfulAt_partial [Nontrivial E]
    (y : (gwIsoU_unif_partial om S hD hS hF hδ0 hδ).P.SmoothLevel) :
    IsTangentFaithfulAt (gwIsoU_unif_partial om S hD hS hF hδ0 hδ) y := by
  intro g _ hT
  obtain ⟨w, -, hw⟩ := gwIsoU_exists_moved S hD hS hF hδ
  let χ := saURetractChart (isScRetract_univ SE) (⟨0, trivial⟩ : (univ : Set (SE 0)))
  have hχ : (ΨU).P.IsChart χ := (gwIsoU_poly hD).isChart_of_mem (mem_singleton _)
  let x₀ := (ΨU).P.levelVal 1 ((ΨU).P.smoothIncl y 1)
  have hx₀ : x₀ ∈ (ΨU).P.levelSet 1 := ((ΨU).P.smoothIncl y 1).2
  let a : χ.model.E.tangent 0 := (levelLift χ 1 x₀, w)
  have ha : a ∈ retractTangent χ.model.E χ.model.C χ.model.O := by
    change a ∈ retractTangent SE univ univ
    rw [retractTangent_univ]
    exact mem_univ _
  let α : (ΨU).P.TangentSpace := TangentSpace.mk (TangentPre.ofVec hχ ha)
  have hα : α ∈ (ΨU).P.tangentFiber ((ΨU).P.smoothIncl y 1) := by
    refine MPolyfold.level_ext ?_
    change χ.symm (χ.model.E.toBase 1 (levelLift χ 1 x₀)) = x₀
    exact (congrArg χ.symm ((ΨU).P.toBase_levelLift hχ (mem_univ _) hx₀)).trans
      (χ.symm_apply_apply (mem_univ _))
  have hαχ : α ∈ tangentChartSet χ := mem_univ _
  have hL := tangentChartMap_tangentMap_of_linear ((ΨU).smooth_smul g) hχ hχ
    (gwIsoU_op S hD g.down) (fun _ _ => mem_univ _) (fun _ _ => rfl) hαχ
  rw [show tangentMap ((ΨU).smooth_smul g) α = α from hT α hα] at hL
  have e1 : (tangentChartMap hχ α).2 = w := congrArg Prod.snd (tangentChartMap_mk_ofVec hχ ha)
  have e2 : (tangentChartMap hχ α).2 =
      gwIso_actG A S δ h0 hmono g.down 0 (tangentChartMap hχ α).2 := congrArg Prod.snd hL
  have h2 : gwIso_actG A S δ h0 hmono g.down 0 w = w :=
    (congrArg (gwIso_actG A S δ h0 hmono g.down 0) e1.symm).trans (e2.symm.trans e1)
  exact ULift.ext _ _ (gwIsoU_eq_one_of_moved S hD hw h2)

end Faith

/-! ## Witness -/

section Witness

/-- **Witness for the uniformizer at the self-node**: for every `E ≠ 0` and every symplectic
form `ω` on `E` there are an atlas with an `R`-symmetry, stereographic neck charts and
`gwIsoKI_Far`, and weights `δ_m = π - 1/(m+2)` with the density of the smooth sections, such
that the uniformizer `gwIsoU_unif_partial` (the slice `a = 0`) is centred at the constant map
`nodalStableMap`, its group `ℤ/2` has an element `g ≠ 1` moving a point of `SE₀`, and it is
locally faithful and tangent-faithful at every smooth point. -/
theorem gwIsoU_witness_partial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (om : SymplecticForm E E) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A),
      (gwIsoU_center om hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0)).1 =
          nodalStableMap om (0 : E) 3 (nodeWeights 0) ∧
        (gwIsoU_unif_partial om S hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0)).IsCentredAt
          (gwIsoU_center om hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0)) ∧
        (∃ (g : (gwIsoU_unif_partial om S hD hS hF nodeWeights_spec.1
            (nodeWeights_spec.2.2 0)).G) (q : (gwIsoU_unif_partial om S hD hS hF
            nodeWeights_spec.1 (nodeWeights_spec.2.2 0)).O), g ≠ 1 ∧ g • q ≠ q) ∧
        IsLocallyFaithful (gwIsoU_unif_partial om S hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0)) ∧
        ∀ y, IsTangentFaithfulAt (gwIsoU_unif_partial om S hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0)) y := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  refine ⟨A, S, hD, hS, hF, gwIsoU_center_val om hD hS hF _ _,
    gwIsoU_unif_partial_isCentredAt om S hD hS hF _ _, ?_,
    gwIsoU_isLocallyFaithful_partial om S hD hS hF _ _,
    gwIsoU_isTangentFaithfulAt_partial om S hD hS hF _ _⟩
  obtain ⟨w, -, hw⟩ := gwIsoU_exists_moved S hD hS hF (nodeWeights_spec.2.2 0)
  refine ⟨ULift.up (Multiplicative.ofAdd 1), ULift.up ⟨w, trivial⟩,
    fun h => gwIso_one_ne_zero (congrArg (fun g : GwIsoUG => Multiplicative.toAdd g.down) h),
    fun h => hw (congrArg (fun p : gwIsoU_O hD => p.down.1) h)⟩

end Witness

end GWMemoir
