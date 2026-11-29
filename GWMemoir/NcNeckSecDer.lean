import GWMemoir.NcNeckSecFilled
import GWMemoir.NcNodeDerMain

/-!
# Propositions 4.23 and 4.8 for the filled section nonconstant near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Proposition 4.8 (p. 104), for the filled section `f̃(a, η) = S_a η + Ñ_c(η) + G_n` of
`GWMemoir.NcNeckSecFilled`, with `A = ℂ × 0` and `H = 0 × H^{3,δ₀}_c`.

## The linearization over a smooth point

At a smooth `ζ`, `DÑ_c(ζ) = D(M_{c₁} ·) + K_{Z₁}` with coefficients `c₁`, `Z₁` carried by the
support of the cut-off `χ` of the core (`GWMemoir.NcNodeDerMain`), while `S_a` carries the neck
coefficients `c`, `Z` of `u_n`, which vanish where `χ ≠ 0`.  When `χ` also vanishes on the polar
regions `s ≥ s₀ − 1` (`NcSecPolarChi`), the coefficients `c + c₁` and `Z + Z₁` are again neck
coefficients, with inverse `1 + c' + c₁'`, and on every level

  `D₂f̃(a, ζ) = S_a + DÑ_c(ζ) = S_a[c + c₁, Z + Z₁]`   (`ncSecD_fam_eq`, `fS_fam_eq`):

the family of `GWMemoir.NcNeckSecFam` for the summed coefficients.  Its Fredholm and compactness
properties give bullets (1) and (3) of Proposition 4.23, and Proposition 4.8 follows through
memoir Proposition 4.26 as in `GWMemoir.NcNodeDerMain`.

## Main results

* **`memoir_proposition_4_23_ncNeckSec`**: Proposition 4.23 for `f̃` in memoir form;
* **`memoir_proposition_4_8_ncNeckSec`**: Proposition 4.8 for `f̃` in memoir form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Summed coefficients -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}

lemma ncSecD_choose_congr {α : Type*} {P P' : α → Prop} (h : P = P') (hp : ∃ x, P x)
    (hp' : ∃ x, P' x) : hp.choose = hp'.choose := by
  subst h; rfl

variable {c c1 : twoSpheres.S → E →L[ℝ] E}

/-- With `c` a neck coefficient and `c₁` a core coefficient, `c + c₁` is a neck coefficient. -/
lemma ncSecD_mat (hc : NcNeckMat c) (hc1 : NcFrCoreMat A c1) : NcNeckMat (c + c1) := by
  refine ⟨hc.1.add hc1.1, fun x hx => ?_⟩
  obtain ⟨e, he, hxe⟩ := hx
  induction e using Sym2.ind with
  | h a b =>
    have h1 : c1 x = 0 := by
      rcases Sym2.mem_iff.1 hxe with rfl | rfl
      · exact hc1.zero (pair_mem_ncFrPol A he).1
      · exact hc1.zero (pair_mem_ncFrPol A he).2
    rw [Pi.add_apply, hc.2 x ⟨_, he, hxe⟩, h1, add_zero]

variable {c' c1' : twoSpheres.S → E →L[ℝ] E}

/-- **`1 + c' + c₁'` inverts `1 + c + c₁`** when `c, c'` vanish where `c₁` or `c₁'` does not. -/
lemma ncSecD_inv
    (hcc : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E)
    (hcc1 : ∀ y, (ContinuousLinearMap.id ℝ E + c1' y).comp (ContinuousLinearMap.id ℝ E + c1 y) =
      ContinuousLinearMap.id ℝ E)
    (hdis : ∀ y, c1 y ≠ 0 ∨ c1' y ≠ 0 → c y = 0 ∧ c' y = 0) (y : twoSpheres.S) :
    (ContinuousLinearMap.id ℝ E + (c' + c1') y).comp (ContinuousLinearMap.id ℝ E + (c + c1) y) =
      ContinuousLinearMap.id ℝ E := by
  by_cases h : c y = 0 ∧ c' y = 0
  · simp only [Pi.add_apply, h.1, h.2, zero_add]
    exact hcc1 y
  · have h1 : c1 y = 0 ∧ c1' y = 0 := by
      by_contra h'
      exact h (hdis y (by tauto))
    simp only [Pi.add_apply, h1.1, h1.2, add_zero]
    exact hcc y

variable {Z Z1 : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E}

lemma ncSecD_ent_eq (hZ1 : NcFrCoreZ A Z1) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E))
    {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) : ncNeckZEnt A (Z + Z1) j k l p = ncNeckZEnt A Z j k l p := by
  have h0 := hZ1.2 _ (polar_mem_ncFrPol A j hp)
  simp only [ncNeckZEnt, ncFrZEval, Pi.add_apply, h0, add_zero]

lemma ncSecD_discSmooth (hZ : NcFrDiscSmooth Z) (hZ1 : NcFrDiscSmooth Z1) :
    NcFrDiscSmooth (Z + Z1) := fun x ε hε e w => by
  have := (hZ x ε hε e w).add (hZ1 x ε hε e w)
  simpa only [Pi.add_apply, _root_.add_apply] using this

/-- With `Z` a neck coefficient and `Z₁` a core coefficient, `Z + Z₁` is a neck coefficient,
with the same functions `G` on the necks. -/
lemma ncSecD_Z (hZ : NcNeckZ A Z) (hZ1 : NcFrCoreZ A Z1) : NcNeckZ A (Z + Z1) :=
  ⟨ncSecD_discSmooth hZ.1 hZ1.1, fun j k l => ⟨hZ.G j k l, hZ.smooth j k l, hZ.zero j k l,
    fun p hp => by rw [ncSecD_ent_eq hZ1 j k l hp]; exact hZ.eq j k l hp⟩⟩

lemma ncSecD_G (hZ : NcNeckZ A Z) (hZ1 : NcFrCoreZ A Z1) (j : Fin A.nn)
    (k l : Fin (Module.finrank ℝ E)) : (ncSecD_Z hZ hZ1).G j k l = hZ.G j k l := by
  unfold NcNeckZ.G
  refine ncSecD_choose_congr (funext fun G => propext ?_) _ _
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun p => ?_))
  exact ⟨fun h hp => (ncSecD_ent_eq hZ1 j k l hp).symm.trans (h hp),
    fun h hp => (ncSecD_ent_eq hZ1 j k l hp).trans (h hp)⟩

lemma ncSecD_Za {J₀ : E →L[ℝ] E} (hZa : NcFrAntiZ J₀ Z) (hZ1a : NcFrAntiZ J₀ Z1) :
    NcFrAntiZ J₀ (Z + Z1) := fun y e v => by
  simp only [Pi.add_apply, _root_.add_apply, map_add, hZa y e v, hZ1a y e v]
  abel

end Coef

/-! ## 2. The block operators of the summed coefficients -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)

lemma ncSecD_compMul_add {b b1 : ℝ × ℝ → ℝ} (hb : Continuous b) (hb1 : Continuous b1)
    (hs : tsupport b ⊆ idCC.K) (hs1 : tsupport b1 ⊆ idCC.K) (hs2 : tsupport (b + b1) ⊆ idCC.K)
    (f : Lp ℝ 2 cyl) :
    idCC.compMul (b + b1) f = idCC.compMul b f + idCC.compMul b1 f := by
  refine Lp.ext ?_
  filter_upwards [idCC.coeFn_compMul (hb.add hb1) hs2 f, idCC.coeFn_compMul hb hs f,
    idCC.coeFn_compMul hb1 hs1 f, Lp.coeFn_add (idCC.compMul b f) (idCC.compMul b1 f)]
    with x h1 h2 h3 h4
  rw [h1, h4]
  simp only [Pi.add_apply, h2, h3, add_mul]

variable {c c1 : twoSpheres.S → E →L[ℝ] E}

lemma ncSecD_mulCoef_add (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E)) :
    ncFrMulCoef A (c + c1) i k l = ncFrMulCoef A c i k l + ncFrMulCoef A c1 i k l := by
  funext p
  simp only [ncFrMulCoef, Pi.add_apply, Jc, _root_.add_apply, map_add, mul_add]

variable (hc : NcNeckMat c) (hc1 : NcFrCoreMat A c1)
  (hpol : ∀ j p, A.s0 j - 1 ≤ p.1 → c1 (twoSpheres.polar (A.hol j) p) = 0)

include hpol in
lemma ncSecD_jc_eq (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E))
    (p : ℝ × ℝ) (hp : -1 ≤ p.1) :
    Jc ((c + c1) (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) k l =
      Jc (c (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) k l := by
  rw [Pi.add_apply, hpol j _ (by simp only; linarith), add_zero]

include hpol in
lemma ncSecD_neckB (hA : IsStdNeck A) (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    ncNeckB δ h0 hmono hδ (ncSecD_mat hc hc1) n j k l = ncNeckB δ h0 hmono hδ hc n j k l := by
  apply valCLM_injective
  refine Lp.ext ?_
  filter_upwards [val_ncNeckB (h0 := h0) (hmono := hmono) (hc := ncSecD_mat hc hc1) (hδ := hδ)
    hA n j k l, val_ncNeckB (h0 := h0) (hmono := hmono) (hc := hc) (hδ := hδ) hA n j k l]
    with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  by_cases hp : -1 ≤ p.1
  · rw [ncSecD_jc_eq A hpol j k l p hp]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

include hpol in
lemma ncSecD_neckR (hA : IsStdNeck A) (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    ncNeckR δ h0 hmono hδ (ncSecD_mat hc hc1) n j k l = ncNeckR δ h0 hmono hδ hc n j k l := by
  apply valCLM_injective
  refine Lp.ext ?_
  filter_upwards [val_ncNeckR (h0 := h0) (hmono := hmono) (hc := ncSecD_mat hc hc1) (hδ := hδ)
    hA n j k l, val_ncNeckR (h0 := h0) (hmono := hmono) (hc := hc) (hδ := hδ) hA n j k l]
    with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  by_cases hp : -1 ≤ p.1
  · rw [ncSecD_jc_eq A hpol j k l p hp]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

include hpol in
/-- **`M_{c + c₁} = M_c + M_{c₁}`** on the blocks of every level. -/
lemma ncSecD_mulL (hA : IsStdNeck A) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    ncNeckMulL A δ h0 hmono hδ (ncSecD_mat hc hc1) n v =
      ncNeckMulL A δ h0 hmono hδ hc n v + ncFrMulL A δ h0 hmono hc1.1 n v := by
  refine Prod.ext (funext fun ik => valCLM_injective ?_) (funext fun jk => ?_)
  · change H.val ((ncNeckMulL A δ h0 hmono hδ (ncSecD_mat hc hc1) n v).1 ik) =
      H.val ((ncNeckMulL A δ h0 hmono hδ hc n v).1 ik) +
        H.val ((ncFrMulL A δ h0 hmono hc1.1 n v).1 ik)
    rw [ncNeckMulL_fst, ncNeckMulL_fst, val_ncFrMulL, val_ncFrMulL, val_ncFrMulL,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ncSecD_mulCoef_add]
    exact ncSecD_compMul_add (contDiff_ncFrMulCoef A hc.1 ik.1 ik.2 l).continuous
      (contDiff_ncFrMulCoef A hc1.1 ik.1 ik.2 l).continuous (tsupport_ncFrMulCoef A c ik.1 ik.2 l)
      (tsupport_ncFrMulCoef A c1 ik.1 ik.2 l)
      (ncSecD_mulCoef_add A ik.1 ik.2 l ▸ tsupport_ncFrMulCoef A (c + c1) ik.1 ik.2 l) _
  · change _ = (ncNeckMulL A δ h0 hmono hδ hc n v).2 jk + (ncFrMulL A δ h0 hmono hc1.1 n v).2 jk
    have e : ncNeckRem A δ h0 hmono hδ (ncSecD_mat hc hc1) n jk =
        ncNeckRem A δ h0 hmono hδ hc n jk := by
      simp only [ncNeckRem, ncSecD_neckB A δ h0 hmono hδ hc hc1 hpol hA,
        ncSecD_neckR A δ h0 hmono hδ hc hc1 hpol hA]
    rw [ncNeckMulL_snd, ncNeckMulL_snd, ncFrMulL_snd, e]
    exact (add_zero _).symm

variable {Z Z1 : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcNeckZ A Z) (hZ1 : NcFrCoreZ A Z1)

lemma ncSecD_zerCoef_add (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E)) :
    ncFrZerCoef A (Z + Z1) i d k l = ncFrZerCoef A Z i d k l + ncFrZerCoef A Z1 i d k l := by
  funext p
  simp only [ncFrZerCoef, ncFrZEval, Pi.add_apply, Jc, ContinuousLinearMap.comp_apply,
    _root_.add_apply, map_add, mul_add]

lemma ncSecD_ZB (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    ncNeckZB (ncSecD_Z hZ hZ1) δ h0 hmono hδ n j k l = ncNeckZB hZ δ h0 hmono hδ n j k l := by
  apply valCLM_injective
  refine Lp.ext ?_
  filter_upwards [val_ncNeckZB (h0 := h0) (hmono := hmono) (hZ := ncSecD_Z hZ hZ1) (hδ := hδ)
    n j k l, val_ncNeckZB (h0 := h0) (hmono := hmono) (hZ := hZ) (hδ := hδ) n j k l]
    with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [ncSecD_G hZ hZ1]

lemma ncSecD_ZR (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    ncNeckZR (ncSecD_Z hZ hZ1) δ h0 hmono hδ n j k l = ncNeckZR hZ δ h0 hmono hδ n j k l := by
  apply valCLM_injective
  refine Lp.ext ?_
  filter_upwards [val_ncNeckZR (h0 := h0) (hmono := hmono) (hZ := ncSecD_Z hZ hZ1) (hδ := hδ)
    n j k l, val_ncNeckZR (h0 := h0) (hmono := hmono) (hZ := hZ) (hδ := hδ) n j k l]
    with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [ncSecD_G hZ hZ1]

/-- **`K_{Z + Z₁} = K_Z + K_{Z₁}`** on the blocks of every level. -/
lemma ncSecD_zerL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    ncNeckZerL A δ h0 hmono hδ (ncSecD_Z hZ hZ1) n v =
      ncNeckZerL A δ h0 hmono hδ hZ n v + ncFrZerL A δ h0 hmono hZ1.1 n v := by
  refine Prod.ext (funext fun o => valCLM_injective ?_) (funext fun jk => ?_)
  · change H.val ((ncNeckZerL A δ h0 hmono hδ (ncSecD_Z hZ hZ1) n v).1 o) =
      H.val ((ncNeckZerL A δ h0 hmono hδ hZ n v).1 o) +
        H.val ((ncFrZerL A δ h0 hmono hZ1.1 n v).1 o)
    rw [val_ncNeckZerL_fst, val_ncNeckZerL_fst, val_ncFrZerL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ncSecD_zerCoef_add]
    exact ncSecD_compMul_add (contDiff_ncFrZerCoef A hZ.1 o.1 o.2.1 o.2.2 l).continuous
      (contDiff_ncFrZerCoef A hZ1.1 o.1 o.2.1 o.2.2 l).continuous
      (tsupport_ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (tsupport_ncFrZerCoef A Z1 o.1 o.2.1 o.2.2 l)
      (ncSecD_zerCoef_add A o.1 o.2.1 o.2.2 l ▸ tsupport_ncFrZerCoef A (Z + Z1) o.1 o.2.1 o.2.2 l)
      _
  · change ncNeckZerNeck A δ h0 hmono hδ (ncSecD_Z hZ hZ1) n jk v =
      ncNeckZerNeck A δ h0 hmono hδ hZ n jk v + 0
    rw [add_zero]
    simp only [ncNeckZerNeck, ncSecD_ZB A δ h0 hmono hδ hZ hZ1, ncSecD_ZR A δ h0 hmono hδ hZ hZ1]

end Blocks

/-! ## 3. The family of the summed coefficients -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `K_a` vanishes on the section tuples with neck blocks `0`. -/
lemma ncSecD_glKL {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (a : ℂ) {v : (blocks A δ h0 hmono) 0}
    (hv : v.2 = 0) :
    glKL δ h0 hmono Neck.isCutoff_stdCutoff (Neck.glLength a) (Neck.glTwist a) (glNodeX A)
      (glNodeY A) 0 v = 0 := by
  have hW : ∀ jk, neckWL δ h0 hmono 0 jk v = 0 := fun jk => by
    change (v.2 jk).2 = 0
    rw [hv]
    rfl
  refine Prod.ext rfl (funext fun jk => ?_)
  change glKBlk δ h0 hmono Neck.isCutoff_stdCutoff (Neck.glLength a) (Neck.glTwist a) (glNodeX A)
    (glNodeY A) 0 jk v = 0
  unfold glKBlk
  split_ifs <;> simp [glKP, glKN, glC, glWP, glWN, hW]

variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

variable {c c' : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c) (hc' : NcNeckMat c')
  (hcc : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
    ContinuousLinearMap.id ℝ E)
  (hcc' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
    ContinuousLinearMap.id ℝ E)
  {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcNeckZ A Z) (hZa : NcFrAntiZ (J.J q) Z)
  {c1 c1' : twoSpheres.S → E →L[ℝ] E} (hc1 : NcFrCoreMat A c1) (hc1' : NcFrCoreMat A c1')
  (hcc1 : ∀ y, (ContinuousLinearMap.id ℝ E + c1' y).comp (ContinuousLinearMap.id ℝ E + c1 y) =
    ContinuousLinearMap.id ℝ E)
  (hcc1' : ∀ y, (ContinuousLinearMap.id ℝ E + c1 y).comp (ContinuousLinearMap.id ℝ E + c1' y) =
    ContinuousLinearMap.id ℝ E)
  {Z1 : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ1 : NcFrCoreZ A Z1) (hZ1a : NcFrAntiZ (J.J q) Z1)
  (hdis : ∀ y, c1 y ≠ 0 ∨ c1' y ≠ 0 → c y = 0 ∧ c' y = 0)
  (hpol : ∀ j p, A.s0 j - 1 ≤ p.1 → c1 (twoSpheres.polar (A.hol j) p) = 0)

/-- **The family of the summed coefficients**, `S_a[c + c₁, Z + Z₁]`. -/
def ncSecDFam (a : ℂ) : ScOperator SE SF :=
  ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG (ncSecD_mat hc hc1) (ncSecD_mat hc' hc1')
    (ncSecD_inv hcc hcc1 hdis)
    (ncSecD_inv hcc' hcc1' fun y h => (hdis y h.symm).symm)
    (ncSecD_Z hZ hZ1) (ncSecD_Za hZa hZ1a) a

include hpol in
/-- On level `0`: `S_a[c + c₁, Z + Z₁] = S_a[c, Z] + (T_a + D(M_{c₁} ·) + K_{Z₁}) − T_a`. -/
lemma ncSecD_zero (a : ℂ) (x : SE 0) :
    ncSecDFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa hc1 hc1' hcc1 hcc1' hZ1
        hZ1a hdis a 0 x =
      ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x +
        ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc1 hc1' hcc1 hcc1' hZ1 hZ1a a 0 x -
        glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x := by
  set M1 := ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc1 hc1' hcc1 hcc1'
  set K1 := ncFrK J hsm G δ h0 hmono hA hδ hδ0 hG hZ1 hZ1a
  set W : SE 0 := M1 0 x - x with hWdef
  have hW1 : W.1 = ncFrMulL A δ h0 hmono hc1.1 0 x.1 := by
    change (x.1 + ncFrMulL A δ h0 hmono hc1.1 0 x.1) - x.1 = _
    abel
  have hMS : ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG (ncSecD_mat hc hc1) (ncSecD_mat hc' hc1')
      (ncSecD_inv hcc hcc1 hdis) (ncSecD_inv hcc' hcc1' fun y h => (hdis y h.symm).symm) 0 x =
      ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' 0 x + W := by
    apply Subtype.ext
    change x.1 + ncNeckMulL A δ h0 hmono hδ (ncSecD_mat hc hc1) 0 x.1 =
      (x.1 + ncNeckMulL A δ h0 hmono hδ hc 0 x.1) + W.1
    rw [hW1, ncSecD_mulL A δ h0 hmono hδ hc hc1 hpol hA]
    abel
  have hKS : (ncNeckK J hsm G δ h0 hmono hA hδ hδ0 hG (ncSecD_Z hZ hZ1)
      (ncSecD_Za hZa hZ1a)).toScOperator 0 x =
      (ncNeckK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa).toScOperator 0 x +
        K1.toScOperator 0 x := by
    apply Subtype.ext
    change ncNeckZerB A δ h0 hmono hδ (ncSecD_Z hZ hZ1) x.1 =
      ncNeckZerB A δ h0 hmono hδ hZ x.1 + ncFrZerB A δ h0 hmono hZ1.1 x.1
    rw [ncNeckZerB_eq, ncNeckZerB_eq, ncFrZerB_eq, ncSecD_zerL A δ h0 hmono hδ hZ hZ1, map_add]
  have hK1s : (K1.toScOperator 0 x).1.2 = 0 := ncFrZerB_snd A δ h0 hmono hZ1.1 x.1
  have hΘ : glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a (K1.toScOperator 0 x) = 0 := by
    unfold glueThetaLvl
    split_ifs with h
    · have e := ncFr_hatScale_of_snd J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0
        (K1.toScOperator 0 x) hK1s
      rw [zero_add, map_zero] at e
      apply Subtype.ext
      change (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0 (K1.toScOperator 0 x)).1 -
        (K1.toScOperator 0 x).1 = 0
      rw [e, add_sub_cancel_right]
      rfl
    · rfl
  have hDW : (DD 0 W).1 = linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q)
      (ncFrMulL A δ h0 hmono hc1.1 0 x.1) := by
    change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (J.J q) W.1 = _
    rw [linOpNL_zero, hW1]
  have hDWs : (DD 0 W).1.2 = 0 := by
    rw [hDW]
    exact ncFr_linOp_mul_snd δ h0 hmono hsm G hc1 (J.J q) x.2
  have hKW : ∀ h : GlueSmall hG a,
      (glueK J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2).toScOperator 0 W = 0 := fun h => by
    apply Subtype.ext
    change (fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono Neck.isCutoff_stdCutoff
      (Neck.glLength a) (Neck.glTwist a) (glNodeX A) (glNodeY A) 0 W.1) = 0
    rw [ncSecD_glKL δ h0 hmono a (by rw [hW1]; exact ncFrMulL_snd A δ h0 hmono hc1.1 0 x.1),
      map_zero]
  have hgW : glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 W = DD 0 W := by
    by_cases h : GlueSmall hG a
    · rw [glueFam_eq_hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h, gluePOp, ScOperator.add_apply,
        glueKPlus_of J hsm G δ h0 hmono hA hδ hδ0 hG h, hKW h, add_zero]
      have e := ncFr_hatScale_of_snd J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0 (DD 0 W) hDWs
      rw [zero_add, map_zero] at e
      exact Subtype.ext (e.trans (zero_add _))
    · rw [glueFam_eq_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h, gluePOp, ScOperator.add_apply,
        glueKPlus_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h, add_zero]
  have hF1 : ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc1 hc1' hcc1 hcc1' hZ1 hZ1a a 0 x =
      glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x + DD 0 W + K1.toScOperator 0 x := by
    apply Subtype.ext
    rw [ncFrFam_zero_val]
    change _ = (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x).1 + (DD 0 W).1 +
      (K1.toScOperator 0 x).1
    rw [hDW, add_assoc]
    rfl
  rw [ncSecDFam, ncSecFam_apply, ncSecFam_apply, hMS, map_add, hKS, map_add, hΘ, hgW, hF1]
  abel

include hpol in
/-- **On every level, `S_a[c + c₁, Z + Z₁] = S_a[c, Z] + (T_a + D(M_{c₁} ·) + K_{Z₁}) − T_a`.** -/
theorem ncSecD_fam_eq (a : ℂ) (m : ℕ) (x : SE m) :
    ncSecDFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa hc1 hc1' hcc1 hcc1' hZ1
        hZ1a hdis a m x =
      ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a m x +
        ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc1 hc1' hcc1 hcc1' hZ1 hZ1a a m x -
        glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a m x := by
  apply (SF).toBase_injective m
  rw [ScOperator.toBase_comm, ncSecD_zero J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa
    hc1 hc1' hcc1 hcc1' hZ1 hZ1a hdis hpol, map_sub, map_add, ScOperator.toBase_comm,
    ScOperator.toBase_comm, ScOperator.toBase_comm]

end Fam

/-! ## 4. The filled section -/

namespace NcNeckSecData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (S : NcNeckSecData E A)

/-- **The cut-off of the core vanishes on the polar regions `s ≥ s₀ − 1` of the necks.** -/
def PolarChi : Prop :=
  ∀ (j : Fin A.nn) (p : ℝ × ℝ), A.s0 j - 1 ≤ p.1 → S.N.chi (twoSpheres.polar (A.hol j) p) = 0

section Coef

variable (Zt : Section E twoSpheres)

lemma ncDerC_of_chi {y : twoSpheres.S} (hy : S.N.chi y = 0) : S.N.ncDerC Zt y = 0 := by
  have hu : S.N.u y = 0 := S.N.u_zero y (by rw [hy]; exact zero_ne_one)
  have he : S.N.chiEta Zt y = 0 := by simp [NcNodeData.chiEta, hy]
  rw [NcNodeData.ncDerC, hu, he]
  exact NcNodeData.M1_zero S.N.D

lemma ncDerC'_of_chi {y : twoSpheres.S} (hy : S.N.chi y = 0) : S.N.ncDerC' Zt y = 0 := by
  have hu : S.N.u y = 0 := S.N.u_zero y (by rw [hy]; exact zero_ne_one)
  have he : S.N.chiEta Zt y = 0 := by simp [NcNodeData.chiEta, hy]
  rw [NcNodeData.ncDerC', hu, he, NcNodeData.frmInv, add_zero, ncNeck_gammaFlat_zero,
    ContinuousLinearMap.id_comp, sub_self]

lemma c'_core {y : twoSpheres.S} (hy : S.N.chi y ≠ 0) : S.c' y = 0 := by
  simp [c', ncNeckFrameInv, S.un_core y hy, ncNeck_gammaFlat_zero]

/-- The coefficients of `u_n` vanish where those of the core do not. -/
lemma hdis (y : twoSpheres.S) :
    S.N.ncDerC Zt y ≠ 0 ∨ S.N.ncDerC' Zt y ≠ 0 → S.c y = 0 ∧ S.c' y = 0 := by
  intro h
  have hy : S.N.chi y ≠ 0 := fun h0 => by
    rcases h with h | h
    · exact h (S.ncDerC_of_chi Zt h0)
    · exact h (S.ncDerC'_of_chi Zt h0)
  exact ⟨S.c_core hy, S.c'_core hy⟩

variable {S} in
lemma hpol (hχ1 : S.PolarChi) (j : Fin A.nn) (p : ℝ × ℝ) (hp : A.s0 j - 1 ≤ p.1) :
    S.N.ncDerC Zt (twoSpheres.polar (A.hol j) p) = 0 :=
  S.ncDerC_of_chi Zt (hχ1 j p hp)

end Coef

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, S.N.chi y' = 0) (hχ1 : S.PolarChi)

local notation "SE" => secScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The linearization over a smooth point**: the family of `GWMemoir.NcNeckSecFam` with the
coefficients `c + c₁`, `Z + Z₁`, for `c₁`, `Z₁` the core coefficients of a smooth `ζ̃`. -/
abbrev famS {Zt : Section E twoSpheres} (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt) (a : ℂ) :
    ScOperator SE SF :=
  ncSecDFam S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat (ncNeckFrame_inv S.N.D)
    (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa (S.N.ncDerC_core hZt hχ)
    (S.N.ncDerC'_core hZt hχ) (S.N.ncDerC_inv Zt) (S.N.ncDerC_inv' Zt) (S.N.ncDerZ_core hZt hχ)
    (S.N.ncDerZ_anti hZt) (S.hdis Zt) a

lemma fderiv_nSn (m : ℕ) (k : SE m) :
    fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) k =
      fderiv ℝ (S.N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) k :=
  fderiv_add_const _

include hχ1 in
/-- **Over a smooth `ζ`, `S_a + DÑ_c(ζ) = S_a[c + c₁, Z + Z₁]`** on every level. -/
theorem fS_fam_eq {z : SE 0} (hz : z ∈ (SE).smooth) :
    ∃ (Zt : Section E twoSpheres) (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt),
      ∀ (a : ℂ) (m : ℕ) (k h : SE m), (SE).toBase m k = z →
        S.fam hsm G δ h0 hmono hA hδ hδ0 hG a m h +
            fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) k h =
          S.famS hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt a m h := by
  obtain ⟨Zt, hZt, hfam⟩ := S.N.ncDer_fam_eq hsm G δ h0 hmono hA hδ hδ0 hG hχ hz
  refine ⟨Zt, hZt, fun a m k h hk => ?_⟩
  rw [famS, ncSecD_fam_eq (hpol := S.hpol Zt hχ1), S.fderiv_nSn]
  have e := hfam a m k h hk
  simp only [NcNodeData.ncDerFam] at e
  rw [e]
  abel

/-! ## 5. Proposition 4.23 -/

include hχ hχ1 in
/-- **The linearization at a smooth point, on the section directions**: `Df̃(a, ζ)(0, h)` is
`S_a[c + c₁, Z + Z₁] h` for the core coefficients of `ζ`. -/
theorem derivOpAt_snd {x : (linFamDom SE) 1} (hx : x ∈ (linFamDom SE).lvlSet UU 1)
    (hs : x ∈ (linFamDom SE).smoothLvl 1) :
    ∃ (Zt : Section E twoSpheres) (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt), ∀ h : SE 0,
      derivOpAt (S.isScSmooth_fS hsm G δ h0 hmono hA hδ hδ0 hG) hx hs 0 ((0 : ℂ), h) =
        S.famS hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt x.1 0 h := by
  obtain ⟨Zt, hZt, hE⟩ := S.fS_fam_eq hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1
    (S.N.ncDer_smooth_snd hsm G δ h0 hmono hA hδ hδ0 hG hs)
  refine ⟨Zt, hZt, fun h => ?_⟩
  have hg : levelDeriv (scDeriv UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG))) 0 x
      ((0 : ℂ), h) = S.fam hsm G δ h0 hmono hA hδ hδ0 hG x.1 0 h :=
    levelDeriv_linFam_snd (S.isScSmooth_fam hsm G δ h0 hmono hA hδ hδ0 hG) hx h
  rw [derivOpAt_zero, ← levelDeriv_zero (scDeriv UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG)) x,
    S.levelDeriv_fS hsm G δ h0 hmono hA hδ hδ0 hG hx, hg]
  exact hE x.1 0 _ h rfl

include hχ hχ1 in
/-- **Bullet (1) of Proposition 4.23 for `f̃`**: at every smooth point of `U` the linearization
is sc-Fredholm, of index `dim E + 2`. -/
theorem memoir_proposition_4_23_1_ncNeckSec {x : (linFamDom SE) 1}
    (hx : x ∈ (linFamDom SE).lvlSet UU 1) (hs : x ∈ (linFamDom SE).smoothLvl 1) :
    IsScFredholm (derivOpAt (S.isScSmooth_fS hsm G δ h0 hmono hA hδ hδ0 hG) hx hs) ∧
      scIndex (derivOpAt (S.isScSmooth_fS hsm G δ h0 hmono hA hδ hδ0 hG) hx hs) =
        Module.finrank ℝ E + 2 := by
  obtain ⟨Zt, hZt, hD⟩ := S.derivOpAt_snd hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1 hx hs
  obtain ⟨hF, hI⟩ := ncSecFam_isScFredholm S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    (ncSecD_mat S.c_mat (S.N.ncDerC_core hZt hχ)) (ncSecD_mat S.c'_mat (S.N.ncDerC'_core hZt hχ))
    (ncSecD_inv (ncNeckFrame_inv S.N.D) (S.N.ncDerC_inv Zt) (S.hdis Zt))
    (ncSecD_inv (ncNeckFrame_inv' S.N.D) (S.N.ncDerC_inv' Zt) fun y h => (S.hdis Zt y h.symm).symm)
    (ncSecD_Z (S.hZ hsm hA) (S.N.ncDerZ_core hZt hχ)) (ncSecD_Za S.hZa (S.N.ncDerZ_anti hZt)) x.1
  obtain ⟨h1, h2⟩ := ncDer_isScFredholm_of_snd _ _ hF hD
  exact ⟨h1, by rw [h2, hI]⟩

include hχ hχ1 in
/-- **Bullet (3) of Proposition 4.23 for `f̃`**: the compactness property of `D₂f̃` along
`A ⊕ K`, for every finite-dimensional space `K ⊆ H` of smooth points. -/
theorem memoir_proposition_4_23_3_ncNeckSec :
    ∀ (K : Submodule ℝ ((linFamDom SE) 0)), FiniteDimensional ℝ K → K ≤ linFamH SE →
      K ≤ (linFamDom SE).smooth →
    ∀ (m : ℕ) (p : ℕ → (linFamDom SE) (m + 1)) (p₀ : (linFamDom SE) m) (h : ℕ → (linFamDom SE) m)
      (y : ℕ → (SF) m) (z : ℕ → (SF) (m + 1)),
      (∀ j, (linFamDom SE).toBase (m + 1) (p j) ∈ linFamA SE ⊔ K ∧
        p j ∈ (linFamDom SE).lvlSet UU (m + 1)) →
      (linFamDom SE).toBase m p₀ ∈ UU →
      Tendsto (fun j => (linFamDom SE).incl m (p j)) atTop (𝓝 p₀) →
      (∀ j, h j ∈ (linFamDom SE).levelSub (linFamH SE) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
      (∀ j, levelDeriv (scDeriv UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG)) m (p j) (h j) =
        y j + (SF).incl m (z j)) →
      Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ (h₀ : (linFamDom SE) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  intro K hKf _ hKs m p p₀ h y z hp hp₀ hpt hh hhb hD hy hz
  have hp₀' : ‖p₀.1‖ < glA0 hG := by
    have := hp₀; rw [linFamDom_toBase] at this; exact this
  have hat : Tendsto (fun j => (p j).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hpt
  set k : ℕ → (SE) m := fun j => ((linFamDom SE).incl m (p j)).2
  have hk : Tendsto k atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hpt
  have hS : IsClosed ((linFamA SE ⊔ K : Submodule ℝ ((linFamDom SE) 0)) :
      Set ((linFamDom SE) 0)) :=
    Submodule.closed_of_finiteDimensional (linFamA SE ⊔ K)
  have hpS : (linFamDom SE).toBase m p₀ ∈ linFamA SE ⊔ K :=
    hS.mem_of_tendsto ((((linFamDom SE).toBase m).continuous.tendsto p₀).comp hpt)
      (Eventually.of_forall fun j => (hp j).1)
  have hps : (linFamDom SE).toBase m p₀ ∈ (linFamDom SE).smooth :=
    sup_le (S.N.ncDer_linFamA_le_smooth hsm G δ h0 hmono hA hδ hδ0 hG) hKs hpS
  have hz₀ : (SE).toBase m p₀.2 ∈ (SE).smooth := by
    have := S.N.ncDer_smooth_snd_of hsm G δ h0 hmono hA hδ hδ0 hG hps
    rwa [linFamDom_toBase] at this
  obtain ⟨Zt, hZt, hE⟩ := S.fS_fam_eq hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1 hz₀
  set D := fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m)
  set y' : ℕ → (SF) m := fun j => y j - (D (k j) (h j).2 - D p₀.2 (h j).2)
  obtain ⟨M, hM⟩ := hhb
  have hy' : Tendsto y' atTop (𝓝 0) := by
    have hc : Continuous D :=
      (S.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).continuous_fderiv (by simp)
    have hDk : Tendsto (fun j => D (k j) - D p₀.2) atTop (𝓝 0) := by
      have := ((hc.tendsto p₀.2).comp hk).sub_const (D p₀.2)
      rwa [sub_self] at this
    have he : Tendsto (fun j => D (k j) (h j).2 - D p₀.2 (h j).2) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun j => ‖D (k j) - D p₀.2‖ * M) (fun j => ?_) ?_
      · rw [← _root_.sub_apply]
        exact ((D (k j) - D p₀.2).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_snd_le (h j)).trans (hM j)) (norm_nonneg _))
      · simpa using hDk.norm.mul_const M
    simpa using hy.sub he
  have hD' : ∀ j, S.famS hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt (p j).1 m (h j).2 =
      y' j + (SF).incl m (z j) := fun j => by
    have e1 : levelDeriv (scDeriv UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG))) m (p j)
        ((0 : ℂ), (h j).2) = S.fam hsm G δ h0 hmono hA hδ hδ0 hG (p j).1 m (h j).2 :=
      levelDeriv_linFam_snd (S.isScSmooth_fam hsm G δ h0 hmono hA hδ hδ0 hG) (hp j).2 (h j).2
    rw [← eq_of_mem_H (hh j)] at e1
    have e2 := hD j
    rw [S.levelDeriv_fS hsm G δ h0 hmono hA hδ hδ0 hG (hp j).2, e1] at e2
    rw [← hE (p j).1 m p₀.2 (h j).2 rfl]
    change _ + D p₀.2 (h j).2 = y j - (D (k j) (h j).2 - D p₀.2 (h j).2) + _
    change _ + D (k j) (h j).2 = _ at e2
    rw [sub_add_eq_add_sub, ← e2]
    abel
  obtain ⟨h₀, φ, hφ, hlim⟩ := ncSecFam_compact S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    (ncSecD_mat S.c_mat (S.N.ncDerC_core hZt hχ)) (ncSecD_mat S.c'_mat (S.N.ncDerC'_core hZt hχ))
    (ncSecD_inv (ncNeckFrame_inv S.N.D) (S.N.ncDerC_inv Zt) (S.hdis Zt))
    (ncSecD_inv (ncNeckFrame_inv' S.N.D) (S.N.ncDerC_inv' Zt) fun y h => (S.hdis Zt y h.symm).symm)
    (ncSecD_Z (S.hZ hsm hA) (S.N.ncDerZ_core hZt hχ)) (ncSecD_Za S.hZa (S.N.ncDerZ_anti hZt))
    p₀.1 hp₀' m (fun j => (p j).1) (fun j => (h j).2) y' z
    (fun j => mem_lvlSet_linFamU.1 (hp j).2) hat
    ⟨M, fun j => (norm_snd_le (h j)).trans (hM j)⟩ hD' hy' hz
  refine ⟨((0 : ℂ), h₀), φ, hφ, ?_⟩
  have e : h ∘ φ = fun j => (((0 : ℂ), (h (φ j)).2) : (linFamDom SE) m) :=
    funext fun j => eq_of_mem_H (hh (φ j))
  rw [e]
  exact (tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds hlim

include hχ hχ1 in
/-- **Memoir Proposition 4.23, p. 118, for the filled section nonconstant near the node**, with
`A = ℂ × 0` and `H = 0 × H^{3,δ₀}_c`: at smooth points the linearization is sc-Fredholm of index
`dim E + 2`; for `a` small, `η ↦ f̃(a + η)` is `C¹` on every level; and `D₂f̃` has the
compactness property along `A ⊕ K`. -/
theorem memoir_proposition_4_23_ncNeckSec :
    Prop_4_23 UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG) (linFamA SE) (linFamH SE)
      (S.isScSmooth_fS hsm G δ h0 hmono hA hδ hδ0 hG) := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩,
    S.memoir_proposition_4_23_2_ncNeckSec hsm G δ h0 hmono hA hδ hδ0 hG,
    S.memoir_proposition_4_23_3_ncNeckSec hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1⟩
  · exact (S.memoir_proposition_4_23_1_ncNeckSec hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1 hx hs).1
  · rw [(S.memoir_proposition_4_23_1_ncNeckSec hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1 hx hs).2,
      (S.memoir_proposition_4_23_1_ncNeckSec hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1 hx' hs').2]

/-! ## 6. Proposition 4.8 -/

include hχ hχ1 in
/-- **Memoir Proposition 4.8, p. 104, for the filled section nonconstant near the node**, in the
coordinates `(a, η)`: `f̃` is sc-smooth on `{|a| < a₀}` and `f̃ − f̃(0)` is conjugated near `0`
to a basic germ. -/
theorem memoir_proposition_4_8_ncNeckSec :
    Prop_4_8 UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hf := S.isScSmooth_fS hsm G δ h0 hmono hA hδ hδ0 hG
  have hr : 0 < glA0 hG := glA0_pos hG
  have h0U : (0 : (linFamDom SE) 0) ∈ UU := by simpa [glueU, linFamU] using hr
  have h01 : (0 : (linFamDom SE) 1) ∈ (linFamDom SE).lvlSet UU 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0U
  obtain ⟨Zt, hZt, hE⟩ := S.fS_fam_eq hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1
    (z := 0) (Submodule.zero_mem _)
  obtain ⟨hF, -⟩ := ncSecFam_isScFredholm S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    (ncSecD_mat S.c_mat (S.N.ncDerC_core hZt hχ)) (ncSecD_mat S.c'_mat (S.N.ncDerC'_core hZt hχ))
    (ncSecD_inv (ncNeckFrame_inv S.N.D) (S.N.ncDerC_inv Zt) (S.hdis Zt))
    (ncSecD_inv (ncNeckFrame_inv' S.N.D) (S.N.ncDerC_inv' Zt) fun y h => (S.hdis Zt y h.symm).symm)
    (ncSecD_Z (S.hZ hsm hA) (S.N.ncDerZ_core hZt hχ)) (ncSecD_Za S.hZa (S.N.ncDerZ_anti hZt)) 0
  obtain ⟨s⟩ := hF
  have := s.finite_K
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ ℂ).prod s.K) := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : s.K)), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ ℂ).prod s.K →ₗ[ℝ] ℂ × s.K)
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : (SE) 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have h423 := S.memoir_proposition_4_23_ncNeckSec hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1
  have hBX : (linFamDom SE).IsScSplitting ((⊤ : Submodule ℝ ℂ).prod s.K)
      ((⊥ : Submodule ℝ ℂ).prod s.X) :=
    IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm s.splitE
  have hker : LinearMap.ker (scDeriv UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG) 0 :
      (linFamDom SE) 0 →ₗ[ℝ] (SF) 0) ≤ (⊤ : Submodule ℝ ℂ).prod s.K := by
    intro p hp
    have hp' : scDeriv UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG) 0 p = 0 := hp
    rw [← levelDeriv_zero (scDeriv UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG)) 0,
      S.levelDeriv_fS hsm G δ h0 hmono hA hδ hδ0 hG h01, levelDeriv_zero] at hp'
    have g1 : scDeriv UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG)) 0 p =
        S.fam hsm G δ h0 hmono hA hδ hδ0 hG (0 : (linFamDom SE) 1).1 0 p.2 +
          scDeriv UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG)) 0 (p.1, 0) :=
      scDeriv_linFam_apply (S.isScSmooth_fam hsm G δ h0 hmono hA hδ hδ0 hG) h01 p
    have g2 : scDeriv UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG)) 0 (p.1, 0) = 0 :=
      scDeriv_linFam_fst_zero (S.isScSmooth_fam hsm G δ h0 hmono hA hδ hδ0 hG) h01 rfl p.1
    rw [g1, g2, add_zero] at hp'
    have e : ((linFamDom SE).incl 0 (0 : (linFamDom SE) 1)).2 = 0 := by rw [map_zero]; rfl
    rw [e] at hp'
    have hfam0 := hE 0 0 0 p.2 (map_zero _)
    refine ⟨Submodule.mem_top, ?_⟩
    rw [s.ker_eq]
    change S.famS hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt 0 0 p.2 = 0
    rw [← hfam0]
    exact hp'
  exact ⟨hf, memoir_proposition_4_26 isOpen_linFamU h0U hf h423.1.1 h423.1.2 hBX hker
    (compactnessCondition371_of_prop_4_23 hf isScSplitting_linFam hBX
      (Submodule.prod_mono le_rfl bot_le) (Submodule.prod_mono le_rfl le_top) h423)
    (derivCondition371_of_prop_4_25 isOpen_linFamU h0U isScSplitting_linFam hBX
      (Submodule.prod_mono le_rfl le_top)
      (S.memoir_proposition_4_25_ncNeckSec hsm G δ h0 hmono hA hδ hδ0 hG))⟩

end NcNeckSecData

end GWMemoir
