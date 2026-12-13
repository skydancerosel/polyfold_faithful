import GWMemoir.NTGlueFar
import GWMemoir.NTTreeCR

/-!
# The filled operator at a node of a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.3, (4.4)–(4.6)
(pp. 103–104) and (4.18) (p. 116), at the constant map.  The sc⁺-operator `K_a` and the
sc-isomorphism `1 + (1 - π̂_a)` of `GWMemoir.GlueFilled` at a node pair `jx ≠ jy` of any nodal
surface `X` with `ChartsOnto X` and an atlas with `NTGlueCharts`, on the sc-structures
`sectionSc`, `fibreSc` given by `SectionsDense`, `FormsDense`.

* `ntScPlusOfFar`, `ntScIsoOfIdem`: level maps compatible with the inclusions and carried by the
  far part of the necks give an sc⁺-operator, resp. (for an idempotent) the sc-isomorphism
  `1 + Θ` with inverse `1 - ½Θ` (twoSpheres: `scPlusOfFar`, `scIsoOfIdem`).
* `ntFarSigma`, `ntFarA0`, `ntFarA0_spec`: the far bound and the smallness `a₀` on `X`
  (twoSpheres: `glSigma`, `glA0`, `glA0_spec`).
* `ntFarK`, `ntFarS`, `ntFarFilled`: `K_a`, `1 + (1 - π̂_a)` and `S_a ∘ (D + K_a)` at the node pair,
  for `0 < |a| < a₀`; on level `0` it is `ntFilled` (`ntFarFilled_val_eq_ntFilled`);
  **`ntFarFilled_isScFredholm_of`**: sc-Fredholm of index `dim E` whenever `D` is.
* **`SphTree.ntFarFilled_isScFredholm`**: at the two necks `(ntNodeX A j, ntNodeY A j)` of any
  node `j` of a tree of spheres with the standard neck charts and `NTGlueCharts`, and weights
  `0 < δ₀ < δ₁ < ⋯ < 2π`, the filled operator is sc-Fredholm of index `dim E`;
  `ntFarFilled_chain3`: an instance on the chain of three spheres.
* On `twoSpheres` (by `rfl`): `ntScPlusOfFar_eq_scPlusOfFar`, `ntScIsoOfIdem_eq_scIsoOfIdem`,
  `ntFarK_eq_glueK`, `ntFarS_eq_hatScale`, `ntFarFilled_eq_filledOp`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist stdCutoff isCutoff_stdCutoff)

/-! ## 1. Sc⁺-operators and sc-isomorphisms carried by the far part of the necks -/

section Sc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (H : NTGlueCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hdS : SectionsDense A δ h0 hmono) (hdF : FormsDense J A δ h0 hmono)

/-- Level maps from the section blocks to the next fibre level, compatible with the inclusions
and carried by the far part of the necks, form an **sc⁺-operator** on the sections of `X`. -/
def ntScPlusOfFar (L : ∀ n, (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1))
    (hL : ∀ n v, (fibreBlocks A δ h0 hmono).toBase (n + 1) (L n v) =
      (fibreBlocks A δ h0 hmono).toBase 1 (L 0 ((blocks A δ h0 hmono).toBase n v)))
    {σ : ℝ} (hσ : ntFarBound A σ)
    (hfar : ∀ v, ntIsFar σ ((fibreBlocks A δ h0 hmono).toBase 1 (L 0 v))) :
    ScPlus (sectionSc A δ h0 hmono hdS) (fibreSc J A δ h0 hmono hdF) where
  lvl m := ((L m).comp
      ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) (m + 1)) fun w => by
      rw [ScBanach.mem_levelSub]
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (L m w.1) ∈ _
      rw [hL]
      exact ntMem_fibreSpace_of_isFar J hX H hσ (hfar _)
  incl_comm m x := by
    apply Subtype.ext
    apply (fibreBlocks A δ h0 hmono).toBase_injective (m + 1)
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1) (L (m + 1) x.1) =
      (fibreBlocks A δ h0 hmono).toBase (m + 1) (L m ((blocks A δ h0 hmono).incl m x.1))
    rw [hL (m + 1), hL m]
    rfl

lemma ntScPlusOfFar_val
    (L : ∀ n, (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1))
    (hL : ∀ n v, (fibreBlocks A δ h0 hmono).toBase (n + 1) (L n v) =
      (fibreBlocks A δ h0 hmono).toBase 1 (L 0 ((blocks A δ h0 hmono).toBase n v)))
    {σ : ℝ} (hσ : ntFarBound A σ)
    (hfar : ∀ v, ntIsFar σ ((fibreBlocks A δ h0 hmono).toBase 1 (L 0 v))) (m : ℕ)
    (x : (sectionSc A δ h0 hmono hdS) m) :
    (ntScPlusOfFar J hX H δ h0 hmono hdS hdF L hL hσ hfar m x).1 = L m x.1 := rfl

variable (Θ : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n)
  (hΘ : ∀ n y, (fibreBlocks A δ h0 hmono).toBase n (Θ n y) =
    Θ 0 ((fibreBlocks A δ h0 hmono).toBase n y))
  {σ : ℝ} (hσ : ntFarBound A σ) (hfar : ∀ y, ntIsFar σ (Θ 0 y))

/-- `1 + c Θ` on level `m` of the fibre of `X`. -/
def ntScLvlOfFar (c : ℝ) (m : ℕ) :
    (fibreSc J A δ h0 hmono hdF) m →L[ℝ] (fibreSc J A δ h0 hmono hdF) m :=
  ((ContinuousLinearMap.id ℝ _ + c • Θ m).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m) fun w => by
      rw [ScBanach.mem_levelSub]
      change (fibreBlocks A δ h0 hmono).toBase m (w.1 + c • Θ m w.1) ∈ _
      rw [map_add, map_smul, hΘ]
      exact add_mem w.2 (Submodule.smul_mem _ c (ntMem_fibreSpace_of_isFar J hX H hσ (hfar _)))

lemma ntScLvlOfFar_val (c : ℝ) (m : ℕ) (x : (fibreSc J A δ h0 hmono hdF) m) :
    (ntScLvlOfFar J hX H δ h0 hmono hdF Θ hΘ hσ hfar c m x).1 = x.1 + c • Θ m x.1 := rfl

include hΘ in
lemma ntIncl_of_far (m : ℕ) (y : (fibreBlocks A δ h0 hmono) (m + 1)) :
    (fibreBlocks A δ h0 hmono).incl m (Θ (m + 1) y) =
      Θ m ((fibreBlocks A δ h0 hmono).incl m y) := by
  apply (fibreBlocks A δ h0 hmono).toBase_injective m
  change (fibreBlocks A δ h0 hmono).toBase (m + 1) (Θ (m + 1) y) = _
  rw [hΘ, hΘ]
  rfl

/-- An idempotent `Θ` compatible with the inclusions and carried by the far part of the necks
gives the **sc-isomorphism** `1 + Θ` of the fibre of `X`, with inverse `1 - ½Θ`. -/
def ntScIsoOfIdem (hidem : ∀ n y, Θ n (Θ n y) = Θ n y) :
    ScIso (fibreSc J A δ h0 hmono hdF) (fibreSc J A δ h0 hmono hdF) where
  lvl m := ContinuousLinearEquiv.equivOfInverse
    (ntScLvlOfFar J hX H δ h0 hmono hdF Θ hΘ hσ hfar 1 m)
    (ntScLvlOfFar J hX H δ h0 hmono hdF Θ hΘ hσ hfar (-(1 / 2)) m)
    (fun x => Subtype.ext (by
      rw [ntScLvlOfFar_val, ntScLvlOfFar_val, map_add, map_smul, hidem]
      module))
    (fun x => Subtype.ext (by
      rw [ntScLvlOfFar_val, ntScLvlOfFar_val, map_add, map_smul, hidem]
      module))
  incl_comm m x := Subtype.ext (by
    change (fibreBlocks A δ h0 hmono).incl m (x.1 + (1 : ℝ) • Θ (m + 1) x.1) =
      (fibreBlocks A δ h0 hmono).incl m x.1 + (1 : ℝ) • Θ m ((fibreBlocks A δ h0 hmono).incl m x.1)
    rw [map_add, map_smul, ntIncl_of_far δ h0 hmono Θ hΘ])

lemma ntScIsoOfIdem_val (hidem : ∀ n y, Θ n (Θ n y) = Θ n y) (m : ℕ)
    (x : (fibreSc J A δ h0 hmono hdF) m) :
    (ntScIsoOfIdem J hX H δ h0 hmono hdF Θ hΘ hσ hfar hidem m x).1 =
      x.1 + (1 : ℝ) • Θ m x.1 := rfl

end Sc

/-! ## 2. The smallness `a₀` and the filled operator at a node pair -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (H : NTGlueCharts A)

/-- A far bound `σ` of the atlas. -/
def ntFarSigma : ℝ := (ntExists_farBound hX H).choose

lemma ntFarSigma_spec : ntFarBound A (ntFarSigma hX H) := (ntExists_farBound hX H).choose_spec

/-- **The smallness `a₀`** on `X`. -/
def ntFarA0 : ℝ := glSmall (2 * (ntFarSigma hX H + ∑ j, |A.s0 j| + 3))

theorem ntFarA0_pos : 0 < ntFarA0 hX H := glSmall_pos _

/-- **For `0 < |a| < a₀` the gluing happens where the blocks are free of the discs**:
`σ + 2 < R/2 + s₀` in every neck. -/
theorem ntFarA0_spec {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntFarA0 hX H) (j : Fin A.nn) :
    ntFarSigma hX H + 2 < glLength a / 2 + A.s0 j := by
  have h := lt_glLength ha ha0
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [neg_abs_le (A.s0 j)]

variable (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hdS : SectionsDense A δ h0 hmono) (hdF : FormsDense J A δ h0 hmono)
  {jx jy : Fin A.nn} (hxy : jx ≠ jy) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntFarA0 hX H)

/-- **`K_a` at the node pair `(jx, jy)`** as an sc⁺-operator on the sections of `X`,
`0 < |a| < a₀`. -/
def ntFarK : ScPlus (sectionSc A δ h0 hmono hdS) (fibreSc J A δ h0 hmono hdF) :=
  ntScPlusOfFar J hX H δ h0 hmono hdS hdF
    (fun n => ntKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) jx jy n)
    (fun _ v => ntToBase_ntKL hxy v) (ntFarSigma_spec hX H)
    (fun v => ntIsFar_ntKL hxy (ntFarA0_spec hX H ha ha0) v)

/-- **`1 + (1 - π̂_a)` at the node pair `(jx, jy)`**, an sc-isomorphism of the fibre of `X`. -/
def ntFarS : ScIso (fibreSc J A δ h0 hmono hdF) (fibreSc J A δ h0 hmono hdF) :=
  ntScIsoOfIdem J hX H δ h0 hmono hdF
    (fun n => ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) jx jy n)
    (fun _ y => ntToBase_ntThL hxy y) (ntFarSigma_spec hX H)
    (fun y => ntIsFar_ntThL hxy (ntFarA0_spec hX H ha ha0) y)
    (fun _ y => ntThL_idem hxy y)

/-- **The filled operator at the node pair `(jx, jy)`**: `S_a ∘ (D + K_a)` on the sections of
`X`, `D` on all blocks. -/
def ntFarFilled : ScOperator (sectionSc A δ h0 hmono hdS) (fibreSc J A δ h0 hmono hdF) :=
  (ntFarS J hX H δ h0 hmono hdF hxy ha ha0).toScOperator.comp
    (ntCrSc J hX hsm G δ h0 hmono hdS hdF +
      (ntFarK J hX H δ h0 hmono hdS hdF hxy ha ha0).toScOperator)

lemma ntFarFilled_val (h : (sectionSc A δ h0 hmono hdS) 0) :
    (ntFarFilled J hX H hsm G δ h0 hmono hdS hdF hxy ha ha0 0 h).1 =
      (linOpNL hX G δ h0 hmono 0 (J.J q) h.1 + (fibreBlocks A δ h0 hmono).incl 0
        (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) jx jy 0 h.1)) +
      (1 : ℝ) • ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) jx jy 0
        (linOpNL hX G δ h0 hmono 0 (J.J q) h.1 + (fibreBlocks A δ h0 hmono).incl 0
          (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) jx jy 0 h.1)) := rfl

/-- On level `0`, `ntFarFilled` is given by the formula `ntFilled`. -/
lemma ntFarFilled_val_eq_ntFilled (h : (sectionSc A δ h0 hmono hdS) 0) :
    (ntFarFilled J hX H hsm G δ h0 hmono hdS hdF hxy ha ha0 0 h).1 =
      ntFilled J hX G δ h0 hmono jx jy a h.1 := by
  rw [ntFarFilled_val, one_smul]
  rfl

/-- **The filled operator at a node pair is sc-Fredholm of index `dim E`** whenever `D` is:
an sc⁺-perturbation, then an sc-isomorphism. -/
theorem ntFarFilled_isScFredholm_of (hD : IsScFredholm (ntCrSc J hX hsm G δ h0 hmono hdS hdF))
    (hind : scIndex (ntCrSc J hX hsm G δ h0 hmono hdS hdF) = Module.finrank ℝ E) :
    IsScFredholm (ntFarFilled J hX H hsm G δ h0 hmono hdS hdF hxy ha ha0) ∧
      scIndex (ntFarFilled J hX H hsm G δ h0 hmono hdS hdF hxy ha ha0) = Module.finrank ℝ E := by
  have h1 := proposition_1_1_11_preprint hD (ntFarK J hX H δ h0 hmono hdS hdF hxy ha ha0)
  have h2 := proposition_1_1_11_index hD (ntFarK J hX H δ h0 hmono hdS hdF hxy ha ha0)
  obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 (ntFarS J hX H δ h0 hmono hdF hxy ha ha0)
  exact ⟨h3, by rw [ntFarFilled, h4, h2, hind]⟩

end Node

/-! ## 3. At a node of a tree of spheres -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)} (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The filled operator at a node of a tree of spheres**: for an atlas with the standard neck
charts and `NTGlueCharts`, and weights `0 < δ₀`, `δ_n < 2π`, the smooth points are dense in the
sections and in the fibre, and at the two necks `(ntNodeX A j, ntNodeY A j)` of every node `j`
and every `0 < |a| < a₀` the operator `S_a ∘ (D + K_a)` is sc-Fredholm of index `dim E`. -/
theorem SphTree.ntFarFilled_isScFredholm (hA : T.IsStdNeck A) (hGc : NTGlueCharts A)
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) :
    ∃ (hdS : SectionsDense A δ h0 hmono) (hdF : FormsDense J A δ h0 hmono),
      ∀ (j : Fin T.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntFarA0 T.chartsOnto hGc),
        IsScFredholm (ntFarFilled J T.chartsOnto hGc (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono
          hdS hdF (ntNodeX_ne_ntNodeY A j) ha ha0) ∧
        scIndex (ntFarFilled J T.chartsOnto hGc (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono
          hdS hdF (ntNodeX_ne_ntNodeY A j) ha ha0) = Module.finrank ℝ E := by
  obtain ⟨-, hdS, hdF, hF⟩ := T.ntLevelsStd J G δ h0 hmono hA hGc hδ0 hδ
  refine ⟨hdS, hdF, fun j a ha ha0 => ?_⟩
  obtain ⟨hD, hind⟩ := hF j.pos
  exact ntFarFilled_isScFredholm_of J T.chartsOnto hGc _ G δ h0 hmono hdS hdF _ ha ha0 hD hind

end Tree

section Chain3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Instance on the chain of three spheres** (where `GlueCharts` holds on no atlas with the
standard neck charts): there are an atlas with the standard neck charts and `NTGlueCharts` and
gluing data such that, for all weights `0 < δ₀ < δ₁ < ⋯ < 2π`, at both nodes and every
`0 < |a| < a₀` the filled operator is sc-Fredholm of index `dim E`. -/
theorem ntFarFilled_chain3 (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) chain3.X (fun _ => q)) (hA : chain3.IsStdNeck A)
      (hGc : NTGlueCharts A) (G : GlueDataN A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 →
        (∀ n, δ n < 2 * Real.pi) →
        ∃ (hdS : SectionsDense A δ h0 hmono) (hdF : FormsDense J A δ h0 hmono),
          ∀ (j : Fin chain3.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntFarA0 chain3.chartsOnto hGc),
            IsScFredholm (ntFarFilled J chain3.chartsOnto hGc (chain3.neckSmooth_of_isStdNeck hA)
              G δ h0 hmono hdS hdF (ntNodeX_ne_ntNodeY A j) ha ha0) ∧
            scIndex (ntFarFilled J chain3.chartsOnto hGc (chain3.neckSmooth_of_isStdNeck hA)
              G δ h0 hmono hdS hdF (ntNodeX_ne_ntNodeY A j) ha ha0) = Module.finrank ℝ E := by
  obtain ⟨A, hA, -, hGc, G, -⟩ := ntGlue_chain3 (E := E) q
  exact ⟨A, hA, hGc, G, fun δ h0 hmono hδ0 hδ =>
    chain3.ntFarFilled_isScFredholm J G δ h0 hmono hA hGc hδ0 hδ⟩

end Chain3

/-! ## 4. On `twoSpheres` -/

section Two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

theorem ntScPlusOfFar_eq_scPlusOfFar
    (L : ∀ n, (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1))
    (hL : ∀ n v, (fibreBlocks A δ h0 hmono).toBase (n + 1) (L n v) =
      (fibreBlocks A δ h0 hmono).toBase 1 (L 0 ((blocks A δ h0 hmono).toBase n v)))
    {σ : ℝ} (hσ : FarBound A σ)
    (hfar : ∀ v, IsFar σ ((fibreBlocks A δ h0 hmono).toBase 1 (L 0 v))) :
    ntScPlusOfFar J twoSpheres_chartsOnto hG.ntGlue δ h0 hmono
        (sectionsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG)
        (formsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG) L hL hσ hfar =
      scPlusOfFar J hsm G δ h0 hmono hA hδ hδ0 hG L hL hσ hfar := rfl

theorem ntScIsoOfIdem_eq_scIsoOfIdem
    (Θ : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n)
    (hΘ : ∀ n y, (fibreBlocks A δ h0 hmono).toBase n (Θ n y) =
      Θ 0 ((fibreBlocks A δ h0 hmono).toBase n y))
    {σ : ℝ} (hσ : FarBound A σ) (hfar : ∀ y, IsFar σ (Θ 0 y))
    (hidem : ∀ n y, Θ n (Θ n y) = Θ n y) :
    ntScIsoOfIdem J twoSpheres_chartsOnto hG.ntGlue δ h0 hmono
        (formsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG) Θ hΘ hσ hfar hidem =
      scIsoOfIdem J hsm G δ h0 hmono hA hδ hδ0 hG Θ hΘ hσ hfar hidem := rfl

variable {a : ℂ} (ha : a ≠ 0)

theorem ntFarK_eq_glueK (ha0 : ‖a‖ < ntFarA0 twoSpheres_chartsOnto hG.ntGlue)
    (ha0' : ‖a‖ < glA0 hG) :
    ntFarK J twoSpheres_chartsOnto hG.ntGlue δ h0 hmono
        (sectionsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG)
        (formsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG) (glNodeX_ne_glNodeY A) ha ha0 =
      glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0' := rfl

theorem ntFarS_eq_hatScale (ha0 : ‖a‖ < ntFarA0 twoSpheres_chartsOnto hG.ntGlue)
    (ha0' : ‖a‖ < glA0 hG) :
    ntFarS J twoSpheres_chartsOnto hG.ntGlue δ h0 hmono
        (formsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG) (glNodeX_ne_glNodeY A) ha ha0 =
      hatScale J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0' := rfl

theorem ntFarFilled_eq_filledOp (ha0 : ‖a‖ < ntFarA0 twoSpheres_chartsOnto hG.ntGlue)
    (ha0' : ‖a‖ < glA0 hG) :
    ntFarFilled J twoSpheres_chartsOnto hG.ntGlue hsm G δ h0 hmono
        (sectionsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG)
        (formsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG) (glNodeX_ne_glNodeY A) ha ha0 =
      filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0' := rfl

end Two

end GWMemoir
