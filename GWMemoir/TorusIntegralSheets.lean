import GWMemoir.TorusIntegralLocal
import GWMemoir.TorusEvalMap

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the local formula from the sheet integrals

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, Definition 9.3.5 (2021 p. 426), (9.20) (p. 437) and Theorem 15.4.1 (p. 702).

* `EpLocal.exists_restrict_mem_sheets_subset` (generic): an oriented tame structure restricts
  to one inside any given open neighbourhood of the point, with sheets in the integration class,
  describing the same orientation.
* `torusCls`, `exists_open_cst_subset_ball`: an open neighbourhood of `[ξ_e₀]` in the model
  whose constant maps are those of `B(e₀, 1/2)`.
* `torus_exists_tame_subset`: oriented tame structures at `[ξ_e₀]` describing the canonical
  orientation exist inside every open neighbourhood, with sheets in the integration class.
* `TorusSheetFormula`: the integral of `ω` over a sheet of such a structure, on the constant
  maps of a measurable `A' ⊆ E`, is `∫_{A'} ω(α e) dμ_b(e)`; and `e ↦ ω(α e)` is locally
  integrable.
* **`torus_integralFormula_of_sheet`**: for cocompact `Λ`, `TorusSheetFormula` gives
  `TorusIntegralFormula` (the isotropy groups are trivial, the sheets of `Θ = 1_{const}` are
  `{[ξ_e]} ∩ U` with weights summing to `1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

namespace EpLocal

open Polyfold.EpGroupoid

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}
  {T : Obj → X.PObj.OrTangent →₀ ℚ}

open scoped Classical in
/-- **An oriented tame structure inside a given open neighbourhood with sheets in the integration
class** (Definition 9.3.5, 2021 p. 426): it describes the same `T̂Θ`, and its open set lies in
`W'` and in the given one. -/
theorem exists_restrict_mem_sheets_subset (F : X.FormEval n Ω)
    (htame : ∀ N V : Set Obj, X.PObj.IsSmoothSubmanifold N → X.PObj.HasTameInducedStructure N →
      IsOpen V → X.PObj.HasTameInducedStructure (N ∩ V))
    {x : Obj} (C₀ : X.OrientedTameStructure n Θ x) (hC₀ : C₀.Represents T) {W' : Set Obj}
    (hW' : IsOpen W') (hxW' : x ∈ W') :
    ∃ C : X.OrientedTameStructure n Θ x, (∀ i, C.M i ∈ F.sheets) ∧ C.Represents T ∧
      C.U ⊆ W' ∧ C.U ⊆ C₀.U := by
  choose V hV hxV hVS using fun i =>
    F.exists_mem_sheets (C₀.isSubmanifoldOfDim i) (C₀.mem_M i)
  set W := (⋂ i, V i) ∩ W' with hW
  have hWo : IsOpen W := (isOpen_iInter_of_finite hV).inter hW'
  have hxW : x ∈ W := ⟨mem_iInter.2 hxV, hxW'⟩
  obtain ⟨R', hR'sub, hR'Φ, -⟩ := exists_naturalRep_shrink X C₀.rep hWo hxW
  have hsubU : R'.U ⊆ C₀.U := fun y hy => C₀.U_eq ▸ (hR'sub hy).2
  let C : X.OrientedTameStructure n Θ x :=
    { toLocalBranchingStructure :=
        C₀.toLocalBranchingStructure.restrict R'.isOpen_U R'.mem_U hsubU
      rep := R'
      U_eq := rfl
      hasPropernessProperty := C₀.hasPropernessProperty.mono R'.isOpen_U hsubU
      hasTameInducedStructure := fun i =>
        htame _ _ (C₀.isSmoothSubmanifold i) (C₀.hasTameInducedStructure i) R'.isOpen_U
      isSubmanifoldOfDim := fun i => (C₀.isSubmanifoldOfDim i).inter_isOpen R'.isOpen_U
      orient := fun i => (C₀.orient i).restrict R'.isOpen_U }
  refine ⟨C, fun i => ?_, fun y hy hys => ?_, fun y hy => (hR'sub hy).1.2, hsubU⟩
  · have e : C.M i = (C₀.M i ∩ V i) ∩ R'.U := by
      change C₀.M i ∩ R'.U = _
      rw [inter_assoc, inter_eq_right.2 fun y hy => mem_iInter.1 (hR'sub hy).1.1 i]
    rw [e]
    exact FormEval.inter_mem_sheets (hVS i) R'.isOpen_U
  · have hyU' : y ∈ R'.U := hy
    rw [hC₀ y (hsubU hy) hys, C₀.orientedSum_eq_sum_ite, C.orientedSum_eq_sum_ite]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : y ∈ C.M i ↔ y ∈ C₀.M i := ⟨fun h => h.1, fun h => ⟨h, hyU'⟩⟩
    have ht : (C.orient i).tangent y = (C₀.orient i).tangent y :=
      (C₀.orient i).restrict_tangent R'.isOpen_U hyU'
    by_cases h : y ∈ C₀.M i
    · rw [if_pos h, if_pos (hiff.2 h), ht]
      rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]

end EpLocal

/-! ### A neighbourhood of `[ξ_e₀]` with the constant maps of a ball -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)
local notation "cstT" => torusCstObj L hsq hskew A δ h0 hmono d
local notation "ψT" => torusψ L hsq hskew A δ h0 hmono d

/-- The value at the first marked point, modulo `Λ`, of a point `[ξ]` of the model. -/
def torusCls (y : (SEPT).Obj) : E ⧸ L.Λ :=
  Quotient.liftOn' y.2.down
    (fun x => (QuotientAddGroup.mk (torusEta x (sphere3.marked 0)) : E ⧸ L.Λ))
    (fun x x' h => by
      obtain ⟨l, hl, hx'⟩ := QuotientAddGroup.leftRel_apply.1 h
      have hx : x' = x + cstSc0 (A := A) δ h0 hmono l := by
        change cstSc0 (A := A) δ h0 hmono l = -x + x' at hx'
        rw [hx']; abel
      refine (QuotientAddGroup.eq.2 ?_).symm
      rw [hx, torusEta_add, torusEta_cst]
      change -(torusEta x (sphere3.marked 0) + l) + torusEta x (sphere3.marked 0) ∈ L.Λ
      rw [neg_add_rev, neg_add_cancel_right]
      exact L.Λ.neg_mem hl)

theorem torusCls_cst (e : E) :
    torusCls L hsq hskew A δ h0 hmono d (cstT e) = (QuotientAddGroup.mk e : E ⧸ L.Λ) := by
  change (QuotientAddGroup.mk (torusEta (cstSc0 (A := A) δ h0 hmono e) (sphere3.marked 0)) :
    E ⧸ L.Λ) = _
  rw [torusEta_cst]

theorem continuous_torusCls : Continuous (torusCls L hsq hskew A δ h0 hmono d) := by
  refine continuous_sigma fun i => ?_
  refine Continuous.comp (g := fun z : TorusX L A δ h0 hmono => Quotient.liftOn' z _ _)
    ?_ continuous_uliftDown
  exact (continuous_quot_mk.comp
    (etaEv A δ h0 hmono (sphere3.marked 0)).continuous).quotient_liftOn' _

/-- **An open neighbourhood of `[ξ_e₀]` whose constant maps are those of `B(e₀, 1/2)`.** -/
theorem exists_open_cst_subset_ball (e₀ : E) :
    ∃ W' : Set (SEPT).Obj, IsOpen W' ∧ cstT e₀ ∈ W' ∧
      ∀ e, cstT e ∈ W' → ∃ e' ∈ Metric.ball e₀ (1 / 2), cstT e' = cstT e := by
  refine ⟨torusCls L hsq hskew A δ h0 hmono d ⁻¹'
      ((QuotientAddGroup.mk : E → E ⧸ L.Λ) '' Metric.ball e₀ (1 / 2)),
    (QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball).preimage
      (continuous_torusCls L hsq hskew A δ h0 hmono d), ?_, fun e he => ?_⟩
  · rw [mem_preimage, torusCls_cst]
    exact mem_image_of_mem _ (Metric.mem_ball_self (by norm_num))
  · rw [mem_preimage, torusCls_cst] at he
    obtain ⟨e', he', hee'⟩ := he
    refine ⟨e', he', torusCstObj_eq L hsq hskew A δ h0 hmono d ?_⟩
    have := L.Λ.neg_mem (QuotientAddGroup.eq.1 hee')
    rwa [neg_add_eq_sub, neg_sub] at this

/-! ### Oriented tame structures along the constant maps -/

/-- **Oriented tame structures at `[ξ_e₀]` inside every open neighbourhood** (Definition 9.3.5,
2021 p. 426; Theorem 15.4.1, p. 702): they describe the canonical orientation of the trivial
perturbation and have sheets in the integration class. -/
theorem torus_exists_tame_subset
    {n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ}
    {U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace}
    (hcc : (sT).1.ControlsCompactness n U') {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) (e₀ : E)
    {W' : Set (SEPT).Obj} (hW' : IsOpen W') (he₀ : cstT e₀ ∈ W') :
    ∃ C : (SEPT).X.OrientedTameStructure (m' + 1)
        (fun z => ((torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).Λ
          ((FT) z) : ℚ)) (cstT e₀),
      C.U ⊆ W' ∧ (∀ i, C.M i ∈ ((SEPT).baseEP.epFormsInftyEval (m' + 1)).sheets) ∧
      C.Represents (torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).T := by
  have hsupp := (torus_trivialSolutionSet L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).2.2.2
  have hx : cstT e₀ ∈ EpGroupoid.supp (fun z =>
      ((torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).Λ ((FT) z) : ℚ)) := by
    change cstT e₀ ∈ EpGroupoid.supp (fun z => (zeroMultisection (SEPT) ((FT) z) : ℚ))
    rw [hsupp]; exact mem_range_self e₀
  obtain ⟨C₀, hC₀⟩ := (torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).loc _ hx
  obtain ⟨C, hS, hCT, hCW, -⟩ := EpLocal.exists_restrict_mem_sheets_subset
    ((SEPT).baseEP.epFormsInftyEval (m' + 1)) (EpGroupoid.FormEval.tameOpen _) C₀ hC₀ hW' he₀
  exact ⟨C, hCW, hS, hCT⟩

/-! ### The sheet formula -/

/-- **The sheet integrals along the constant maps** (Memoir Theorem 1.12, p. 9; Definition 9.3.5,
2021 p. 426, the integrals of §9.5, and Theorem 15.4.1, p. 702): for every `(n, U)` controlling
compactness, every form `ω`, and every coordinate frame `α` of `e ↦ [ξ_e]` for `b = torusBasis`,
`e ↦ ω(α e)` is locally integrable, and inside every open neighbourhood of every `[ξ_e₀]` there
is an oriented tame structure describing the canonical orientation, with sheets in the
integration class, such that on each sheet `Mᵢ` and for every measurable `A' ⊆ E` with
`[ξ_{A'}] ⊆ U`, `∫_{[ξ_{A'}] ∩ Mᵢ} ω|(Mᵢ, oᵢ) = ∫_{A'} ω(α e) dμ_b(e)`. -/
def TorusSheetFormula {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) : Prop :=
  ∀ {n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ}
    {U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace}
    (hcc : (sT).1.ControlsCompactness n U') (w : (SEPT).baseEP.epFormsInfty (m' + 1))
    (α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace),
    IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α →
    (∀ e₀ : E, ∃ r > 0, IntegrableOn
      (fun e => ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev w (α e)) (Metric.ball e₀ r)
      (torusBasis hm).addHaar) ∧
    ∀ (e₀ : E) (W' : Set (SEPT).Obj), IsOpen W' → cstT e₀ ∈ W' →
      ∃ C : (SEPT).X.OrientedTameStructure (m' + 1)
          (fun z => ((torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).Λ
            ((FT) z) : ℚ)) (cstT e₀),
        C.U ⊆ W' ∧ (∀ i, C.M i ∈ ((SEPT).baseEP.epFormsInftyEval (m' + 1)).sheets) ∧
        C.Represents (torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).T ∧
        ∀ i (A' : Set E), MeasurableSet A' → cstT '' A' ⊆ C.U →
          ((SEPT).baseEP.epFormsInftyEval (m' + 1)).integ w (C.M i) (C.orient i).tangent
              (cstT '' A' ∩ C.M i) =
            ∫ e in A', ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev w (α e)
              ∂(torusBasis hm).addHaar

set_option maxHeartbeats 1000000 in
-- matching the oriented tame structures of the two formulas unfolds the trivial perturbation
/-- **The local formula from the sheet formula** (Memoir Theorem 1.12, p. 9; (9.20), 2021
p. 437): the isotropy groups of the model are trivial, `π⁻¹(|[ξ_{A'}]|) = [ξ_{A'}]`, and the
sheets of `Θ = 1_{const}` carry weights summing to `1`. -/
theorem torusLocalFormula_of_sheet {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E)
    (h : TorusSheetFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm) :
    TorusLocalFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm := by
  intro n U' hcc w α hα e₀
  obtain ⟨hint, hsh⟩ := h hcc w α hα
  obtain ⟨W', hW', he₀, hWb⟩ := exists_open_cst_subset_ball L hsq hskew A δ h0 hmono d e₀
  obtain ⟨C, hCW, hS, hCT, hform⟩ := hsh e₀ W' hW' he₀
  refine ⟨1 / 2, by norm_num, le_rfl, C, hS, hCT, ?_, hint e₀, fun A' hA' hA'm => ?_⟩
  · rintro y hy ⟨e, rfl⟩
    exact hWb e (hCW hy)
  have hΘ := torus_theta_eq L hsq hskew A G δ h0 hmono d k' δ' hδ
  obtain ⟨-, hσ⟩ := EpLocal.M_eq_of_indicator hΘ C.toLocalBranchingStructure
    (mem_range_self e₀)
  have hσ' : ∑ i, (C.σ i : ℝ) = 1 := by exact_mod_cast hσ
  have hpre : (SEPT).X.π ⁻¹' (ψT '' A') = cstT '' A' := by
    rw [show ψT '' A' = (SEPT).X.π '' (cstT '' A') from
      (image_image (SEPT).X.π cstT A').symm]
    exact preimage_image_eq _ (torusSEP_π_injective L hsq hskew A δ h0 hmono d)
  have hAU : cstT '' A' ⊆ C.U := by
    rintro _ ⟨e, he, rfl⟩
    exact (hA' he).2
  unfold EpGroupoid.OrientedTameStructure.localMeasure EpGroupoid.OrientedTameStructure.sheetSum
  rw [card_isotropy_torusSEP, hpre, Nat.cast_one, inv_one, one_mul]
  change ∑ i, (C.σ i : ℝ) * ((SEPT).baseEP.epFormsInftyEval (m' + 1)).integ w (C.M i)
    (C.orient i).tangent (cstT '' A' ∩ C.M i) = _
  rw [Finset.sum_congr rfl fun i _ => by rw [hform i A' hA'm hAU], ← Finset.sum_mul, hσ',
    one_mul]

/-- **`TorusIntegralFormula` from the sheet formula** (Memoir Theorem 1.12, p. 9; Theorem 9.5.4,
2021 p. 438, and Definition 9.5.6, p. 439), for cocompact `Λ`. -/
theorem torus_integralFormula_of_sheet (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    (h : TorusSheetFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm) :
    TorusIntegralFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm :=
  torus_integralFormula_of_local L hsq hskew A G δ h0 hmono d k' δ' hδ hL hm
    (torusLocalFormula_of_sheet L hsq hskew A G δ h0 hmono d k' δ' hδ hm h)

end GWMemoir
