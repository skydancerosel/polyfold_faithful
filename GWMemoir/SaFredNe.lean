import GWMemoir.SaFredNeOnto

/-!
# The filling of the Cauchy–Riemann section at the points `(a₀, η₀)`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.4 (p. 91), and HWZ,
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104), on the
strong bundle `K → O` of `GWMemoir.SaFredBundle`, at a smooth point `x₀ = e = (a₀, η₀)` of `O`.

* The chart re-centred at `e` (`saCentred` of `GWMemoir.SaFredAll`): `U_e = U - e`
  (`mem_saUe_iff_add`), and on the line `0 ⊕ H^{3,δ₀}_c` the retraction is
  `r_e(0, w) = (0, π_{a₀}w)` (`saRe_r_comp_saLinV_eq`).  So **`ker Dr_e(0) = 0 ⊕ ker π_{a₀}`**
  (`saRe_scDeriv_r_eq_zero_iff`), and `ρ_e(0) = ρ_{a₀}`.
* On `ker Dr_e(0)` the linearization of `y ↦ [1 - ρ_e(r_e y)] fGlue(y + e)` is
  `(0, w) ↦ (1 - ρ_{a₀}) T_{a₀} w` (`saCentred_scDeriv_fill_saLinV`); by `saFredNe_inj` and
  `saFredNe_onto` it is a topological linear isomorphism onto `ker ρ_{a₀}` for `a₀ ≠ 0`
  (**`saCentred_kerEquiv`**, the open mapping theorem).
* **`saCentred_isFilledVersion_ne`**: `v ↦ fGlue(v + e)` is a filled version of the section in
  the re-centred chart.  The sc⁺-section, Proposition 4.8 at `e` and the germ are in
  `GWMemoir.SaFredNeGerm`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "GF" => glueFam J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RHO" => saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PI" => saProj J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => saBU J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RR" => saR J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "CC" => saChart J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SS" => saSec J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "LV" => saLinV J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "LA" => saLinA J hsm G δ h0 hmono hA hδ hδ0 hG

set_option hygiene false in
/-- `U_e`, in the binders `hT`, `he` of the lemmas below. -/
local notation "UE" => saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he
set_option hygiene false in
/-- `R_e`, in the binders `hT`, `he` of the lemmas below. -/
local notation "RE" => saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he

/-! ## 1. The re-centred chart at a general point -/

/-- A point of `O` lies in `U`. -/
lemma mem_saBU_of_mem_saO {e : (linFamDom SE) 0} (heO : e ∈ OO) : e ∈ UU :=
  ((mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG e).1 heO).1

/-- `U_e = U - e`. -/
lemma mem_saUe_iff_add {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (v : (linFamDom SE) 0) : v ∈ UE ↔ v + e ∈ UU := by
  have hGm : ∀ w, w ∈ recentreNbhd T e := fun w => by
    rw [recentreNbhd_eq_univ_of hT e]; exact mem_univ w
  exact ⟨fun hv => hv.1.1, fun hv => ⟨⟨hv, hGm _⟩, hGm _⟩⟩

lemma isOpen_saUe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) : IsOpen UE := by
  have : UE = (fun v => v + e) ⁻¹' UU :=
    Set.ext fun v => mem_saUe_iff_add J hsm G δ h0 hmono hA hδ hδ0 hG hT he v
  rw [this]
  exact isOpen_linFamU.preimage (continuous_id.add continuous_const)

lemma zero_mem_saUe_of {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) : (0 : (linFamDom SE) 0) ∈ UE :=
  (mem_saUe_iff_add J hsm G δ h0 hmono hA hδ hδ0 hG hT he 0).2
    (by rw [zero_add]; exact mem_saBU_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG heO)

lemma zero_mem_saUe_O_of {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) : (0 : (linFamDom SE) 0) ∈ r RE '' UE := by
  have hRR := saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
  refine ⟨0, zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO, ?_⟩
  have h2 := saRe_r_add J hsm G δ h0 hmono hA hδ hδ0 hG hT he 0
  rw [zero_add, r_eq_self hRR heO] at h2
  exact add_eq_right.1 h2

/-- `(b, w) ↦ (0, π_a w)` on `ℂ ⊕ H^{3,δ₀}_c`. -/
def saLinVP (a : ℂ) : (linFamDom SE) 0 →L[ℝ] (linFamDom SE) 0 :=
  (ContinuousLinearMap.inr ℝ ℂ (SE 0)).comp ((PI a).comp (ContinuousLinearMap.snd ℝ ℂ (SE 0)))

/-- **`r_e` on the line `0 ⊕ H^{3,δ₀}_c`**: `r_e(0, w) = (0, π_{a₀}w)`, since `π_{a₀}η₀ = η₀`. -/
lemma saRe_r_comp_saLinV_eq {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) :
    r RE ∘ LV 0 = saLinVP J hsm G δ h0 hmono hA hδ hδ0 hG e.1 := by
  have hP := ((mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG e).1 heO).2
  funext p
  refine Prod.ext ?_ ?_
  · change (0 : ℂ) + e.1 - e.1 = 0
    exact add_sub_cancel_right _ _
  · change PI ((0 : ℂ) + e.1) (p.2 + e.2) - e.2 = PI e.1 p.2
    rw [zero_add, map_add, hP, add_sub_cancel_right]

lemma saLinV_mapsTo_saUe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) : MapsTo (LV 0) UE UE := fun p _ =>
  (mem_saUe_iff_add J hsm G δ h0 hmono hA hδ hδ0 hG hT he _).2 (by
    have := mem_saBU_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG heO
    change ‖(0 : ℂ) + e.1‖ < saA2 hG
    rw [zero_add]; exact this)

lemma zero_mem_lvlSet_saUe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) :
    (0 : (linFamDom SE) 1) ∈ (linFamDom SE).lvlSet UE 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]
  exact zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO

/-- **`Dr_e(0)` on the line `0 ⊕ H^{3,δ₀}_c`**: `Dr_e(0)(0, w) = (0, π_{a₀}w)`. -/
theorem saRe_scDeriv_r_saLinV {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) (h : (linFamDom SE) 0) :
    scDeriv UE (r RE) 0 (LV 0 h) = saLinVP J hsm G δ h0 hmono hA hδ hδ0 hG e.1 h := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hR := saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hx := zero_mem_lvlSet_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hr1 : IsSc1 UE (r RE) := (r_isScSmooth hU hR).isSc1
  have hVmaps := saLinV_mapsTo_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hV1 := ((LV).isScSmooth hD).isSc1
  have key := scDeriv_comp_apply' hU hU hV1 hr1 hVmaps hx h
  rw [ScOperator.levelMap_eq, map_zero, (LV).scDeriv_eq hD hx,
    saRe_r_comp_saLinV_eq J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO] at key
  have hc1 : IsSc1 UE (saLinVP J hsm G δ h0 hmono hA hδ hδ0 hG e.1) := by
    have := (theorem_1_3_1' hD hD hV1 hr1 hVmaps).1
    rwa [saRe_r_comp_saLinV_eq J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO] at this
  rw [key, scDeriv_zero_eq_of_hasFDerivAt hU hc1
    (zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO)
    (saLinVP J hsm G δ h0 hmono hA hδ hδ0 hG e.1).hasFDerivAt]

/-- `Dr_e(0)` keeps the first coordinate. -/
lemma saRe_scDeriv_r_fst {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) (h : (linFamDom SE) 0) :
    (scDeriv UE (r RE) 0 h).1 = h.1 := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hR := saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hx := zero_mem_lvlSet_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hr1 : IsSc1 UE (r RE) := (r_isScSmooth hU hR).isSc1
  have key := scDeriv_comp_apply' hU (relOpen_of_isOpen (E := linFamDom SE) isOpen_univ) hr1
    ((LA).isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) hx h
  rw [(LA).scDeriv_eq (isScDomain_univ _) (mem_univ _),
    saLinA_comp_saRe_r J hsm G δ h0 hmono hA hδ hδ0 hG hT he, (LA).scDeriv_eq hD hx] at key
  have k1 := congrArg Prod.fst key
  exact k1

/-- **`ker Dr_e(0) = 0 ⊕ ker π_{a₀}`**. -/
theorem saRe_scDeriv_r_eq_zero_iff {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) (h : (linFamDom SE) 0) :
    scDeriv UE (r RE) 0 h = 0 ↔ h.1 = 0 ∧ PI e.1 h.2 = 0 := by
  constructor
  · intro hz
    have h1 := saRe_scDeriv_r_fst J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO h
    rw [hz] at h1
    have ev : h = LV 0 h := Prod.ext h1.symm rfl
    rw [ev, saRe_scDeriv_r_saLinV J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO] at hz
    exact ⟨h1.symm, congrArg Prod.snd hz⟩
  · rintro ⟨h1, h2⟩
    have ev : h = LV 0 h := Prod.ext h1 rfl
    rw [ev, saRe_scDeriv_r_saLinV J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO]
    exact Prod.ext rfl h2

/-- `ρ_e(0) = ρ_{a₀}`. -/
lemma saRe_ρCLM_apply {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) (k : SF 0) :
    ρCLM (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
        (zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO) k = RHO 0 e.1 k := by
  change RHO 0 ((0 : (linFamDom SE) 0) + e).1 k = _
  rw [zero_add]

/-! ## 2. Condition (3) of the filling at `a₀ ≠ 0` -/

/-- `y ↦ [1 - ρ_e(r_e y)] fGlue(y + e)` is sc¹ on `U_e`. -/
lemma saCentred_fill_isSc1 {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) :
    IsSc1 UE fun y => FG (y + e) - ρ RE (r RE y) (FG (y + e)) := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hmaps : MapsTo (fun v : (linFamDom SE) 0 => v + e) UE UU := fun v hv =>
    add_mem_of_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he hv
  refine (IsScSmooth.comp hD isScDomain_linFamU
    (isScSmooth_fGlue_sub_saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG)
    (isScSmooth_add_const he hD) hmaps).isSc1.congr fun y _ => ?_
  change FG (y + e) - RHO 0 (y + e).1 (FG (y + e)) = _
  rw [saRe_ρ_r]

/-- `(b, w) ↦ (1 - ρ_a) T_a w`. -/
def saFillLin (a : ℂ) : (linFamDom SE) 0 →L[ℝ] SF 0 :=
  ((ContinuousLinearMap.id ℝ (SF 0) - RHO 0 a).comp (GF a 0)).comp
    (ContinuousLinearMap.snd ℝ ℂ (SE 0))

lemma saFillLin_apply (a : ℂ) (h : (linFamDom SE) 0) :
    saFillLin J hsm G δ h0 hmono hA hδ hδ0 hG a h = GF a 0 h.2 - RHO 0 a (GF a 0 h.2) := rfl

/-- **The linearization of the filling on the line `0 ⊕ H^{3,δ₀}_c`**:
`D([1 - ρ_e(r_e)] g)(0)(0, w) = (1 - ρ_{a₀}) T_{a₀} w`, since `(1 - ρ_{a₀}) T_{a₀} η₀ = 0`
on `O`. -/
theorem saCentred_scDeriv_fill_saLinV {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) (h : (linFamDom SE) 0) :
    scDeriv UE (fun y => FG (y + e) - ρ RE (r RE y) (FG (y + e))) 0 (LV 0 h) =
      saFillLin J hsm G δ h0 hmono hA hδ hδ0 hG e.1 h := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hx := zero_mem_lvlSet_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hψ := saCentred_fill_isSc1 J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hVmaps := saLinV_mapsTo_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hV1 := ((LV).isScSmooth hD).isSc1
  have hstab : RHO 0 e.1 (GF e.1 0 e.2) = GF e.1 0 e.2 :=
    saFLvl_fGlue_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG e heO
  have hcomp : (fun y => FG (y + e) - ρ RE (r RE y) (FG (y + e))) ∘ LV 0 =
      saFillLin J hsm G δ h0 hmono hA hδ hδ0 hG e.1 := by
    funext p
    change FG (LV 0 p + e) - ρ RE (r RE (LV 0 p)) (FG (LV 0 p + e)) = _
    rw [saRe_ρ_r]
    change GF ((0 : ℂ) + e.1) 0 (p.2 + e.2) - RHO 0 ((0 : ℂ) + e.1)
      (GF ((0 : ℂ) + e.1) 0 (p.2 + e.2)) = _
    rw [zero_add, map_add, map_add, hstab, saFillLin_apply]
    abel
  have key := scDeriv_comp_apply' hU hU hV1 hψ hVmaps hx h
  rw [ScOperator.levelMap_eq, map_zero, (LV).scDeriv_eq hD hx, hcomp] at key
  have hc1 : IsSc1 UE (saFillLin J hsm G δ h0 hmono hA hδ hδ0 hG e.1) := by
    have := (theorem_1_3_1' hD hD hV1 hψ hVmaps).1
    rwa [hcomp] at this
  rw [key, scDeriv_zero_eq_of_hasFDerivAt hU hc1
    (zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO)
    (saFillLin J hsm G δ h0 hmono hA hδ hδ0 hG e.1).hasFDerivAt]

/-- **Condition (3) at `a₀ ≠ 0`**: the linearization of `[1 - ρ_e(r_e)] g` at `0` is a
topological linear isomorphism `ker Dr_e(0) = 0 ⊕ ker π_{a₀} → ker ρ_e(0) = ker ρ_{a₀}`
(`saFredNe_inj`, `saFredNe_onto`, and the open mapping theorem). -/
theorem saCentred_kerEquiv {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) (he1 : e.1 ≠ 0) :
    ∃ Φ : LinearMap.ker ((scDeriv UE (r RE) (0 : (linFamDom SE) 1) :
        (linFamDom SE) 0 →L[ℝ] (linFamDom SE) 0) : (linFamDom SE) 0 →ₗ[ℝ] (linFamDom SE) 0)
      ≃L[ℝ] LinearMap.ker ((ρCLM (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
        hT he) (zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO) : SF 0 →L[ℝ] SF 0) :
          SF 0 →ₗ[ℝ] SF 0),
      ∀ v, (Φ v : SF 0) =
        scDeriv UE (fun y => FG (y + e) - ρ RE (r RE y) (FG (y + e))) 0 (v : (linFamDom SE) 0) := by
  set Dr := (scDeriv UE (r RE) (0 : (linFamDom SE) 1) :
    (linFamDom SE) 0 →L[ℝ] (linFamDom SE) 0) with hDr
  set P := ρCLM (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
    (zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO) with hPdef
  set L := scDeriv UE (fun y => FG (y + e) - ρ RE (r RE y) (FG (y + e))) 0 with hL
  have h2 : ‖e.1‖ < saA2 hG := mem_saBU_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG heO
  -- on `ker Dr_e(0)`, `L = (1 - ρ_{a₀}) T_{a₀}` on the second coordinate
  have hLv : ∀ v : (linFamDom SE) 0, Dr v = 0 →
      L v = saFillLin J hsm G δ h0 hmono hA hδ hδ0 hG e.1 v := fun v hv => by
    have h1 := ((saRe_scDeriv_r_eq_zero_iff J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO v).1 hv).1
    have ev : v = LV 0 v := Prod.ext h1 rfl
    rw [ev, hL, saCentred_scDeriv_fill_saLinV J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO]
    rfl
  have hmem : ∀ v : LinearMap.ker (Dr : (linFamDom SE) 0 →ₗ[ℝ] (linFamDom SE) 0),
      L (v : (linFamDom SE) 0) ∈ LinearMap.ker (P : SF 0 →ₗ[ℝ] SF 0) := fun v => by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hLv v (LinearMap.mem_ker.1 v.2),
      hPdef, saRe_ρCLM_apply J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO, saFillLin_apply,
      map_sub, saFLvl_idem, sub_self]
  set f := (L.comp (LinearMap.ker (Dr : (linFamDom SE) 0 →ₗ[ℝ] (linFamDom SE) 0)).subtypeL
    ).codRestrict (LinearMap.ker (P : SF 0 →ₗ[ℝ] SF 0)) hmem with hf
  have : CompleteSpace (LinearMap.ker (Dr : (linFamDom SE) 0 →ₗ[ℝ] (linFamDom SE) 0)) :=
    (ContinuousLinearMap.isClosed_ker Dr).completeSpace_coe
  have : CompleteSpace (LinearMap.ker (P : SF 0 →ₗ[ℝ] SF 0)) :=
    (ContinuousLinearMap.isClosed_ker P).completeSpace_coe
  have hinj : LinearMap.ker f.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have hv' : L (v : (linFamDom SE) 0) = 0 := congrArg Subtype.val hv
    have hvk := (saRe_scDeriv_r_eq_zero_iff J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO v).1
      (LinearMap.mem_ker.1 v.2)
    rw [hLv v (LinearMap.mem_ker.1 v.2), saFillLin_apply] at hv'
    have hw := saFredNe_inj J hsm G δ h0 hmono hA hδ hδ0 hG h2 (v : (linFamDom SE) 0).2 hvk.2 hv'
    exact Subtype.ext (Prod.ext hvk.1 hw)
  have hsurj : LinearMap.range f.toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ζ => ?_
    have hζ : RHO 0 e.1 (ζ : SF 0) = 0 := by
      have h3 := LinearMap.mem_ker.1 ζ.2
      rw [ContinuousLinearMap.coe_coe] at h3
      rw [← saRe_ρCLM_apply J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO]
      exact h3
    obtain ⟨w, hπ, hw⟩ := saFredNe_onto J hsm G δ h0 hmono hA hδ hδ0 hG he1 h2 ζ hζ
    have hv : Dr ((0 : ℂ), w) = 0 :=
      (saRe_scDeriv_r_eq_zero_iff J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO _).2 ⟨rfl, hπ⟩
    refine ⟨⟨((0 : ℂ), w), LinearMap.mem_ker.2 hv⟩, Subtype.ext ?_⟩
    change L ((0 : ℂ), w) = ζ
    rw [hLv _ hv, saFillLin_apply]
    exact hw
  exact ⟨ContinuousLinearEquiv.ofBijective f hinj hsurj, fun v => rfl⟩

/-- **The filled version at `(a₀, η₀)`, `a₀ ≠ 0`**: `v ↦ fGlue(v + e)` is sc-smooth on `U_e` and
fills the principal part of the Cauchy–Riemann section in the chart re-centred at `e`
(Definition 3.1.4 of the book): (1) and (2) as at `a₀ = 0`, by translation; (3) by
`saCentred_kerEquiv`. -/
theorem saCentred_isFilledVersion_ne {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) (he1 : e.1 ≠ 0) :
    IsFilledVersion (saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO)
      (saPe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) (fun v => FG (v + e)) := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hRR := saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
  have hmaps : MapsTo (fun v : (linFamDom SE) 0 => v + e) UE UU := fun v hv =>
    add_mem_of_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he hv
  have hFG : IsScSmooth UU (FG) :=
    (memoir_proposition_4_8_saBU_std J hsm G δ h0 hmono hA hδ hδ0 hG).1
  refine ⟨IsScSmooth.comp hD isScDomain_linFamU hFG (isScSmooth_add_const he hD) hmaps,
    ⟨?_, ?_, saCentred_fill_isSc1 J hsm G δ h0 hmono hA hδ hδ0 hG hT he,
      saCentred_kerEquiv J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO he1⟩⟩
  · -- (1)
    refine Eventually.of_forall fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := hx
    have hO : r RE u + e ∈ OO := by
      rw [saRe_r_add]
      exact ⟨u + e, hmaps hu, rfl⟩
    exact saPe_apply J hsm G δ h0 hmono hA hδ hδ0 hG hT he hO
  · -- (2)
    refine Eventually.of_forall fun y hy hρ => ?_
    rw [saRe_ρ_r] at hρ
    have hO := mem_saO_of_rho J hsm G δ h0 hmono hA hδ hδ0 hG (y + e) (hmaps hy) hρ.symm
    refine ⟨y, hy, ?_⟩
    have h2 := saRe_r_add J hsm G δ h0 hmono hA hδ hδ0 hG hT he y
    rw [r_eq_self hRR hO] at h2
    exact add_right_cancel h2

end GWMemoir
