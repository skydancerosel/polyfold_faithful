import GWMemoir.SaNl
import GWMemoir.SaFredAllIndex

/-!
# Proposition 4.8 for the nonlinear filled section, re-centred at a smooth point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23 and 4.25 (pp. 102–121), for the filled section `f̃(a, η) = T_a η + Ñ(η)` of
`GWMemoir.NcNodeFilled`, translated to a smooth point `e = (a₀, η₀)` with `|a₀| < a₀'`:
`g(v) = f̃(v + e)` on `U_e = {|a| < a₀' − |a₀|}` (`a₀'` the radius of the filled section).

* **`levelDeriv_comp_add_const`**: the level derivatives of a translate by a smooth vector are
  those of the map at the translated point.
* **`levelDeriv_saNlT`**: along `H = 0 × H^{3,δ₀}_c`, `D_m g(x)(0, k) = T_{x₁ + a₀} k +
  DÑ_m(x₂ + η₀) k`; in particular it depends on `x₁` only through `T`, and on `x₂` only through
  `DÑ`.
* **`memoir_proposition_4_7_saNlT`**, **`memoir_proposition_4_23_saNlT`**,
  **`memoir_proposition_4_25_saNlT`**: Propositions 4.7, 4.23 and 4.25 for `g`, with
  `A = ℂ × 0` and `H = 0 × H^{3,δ₀}_c`.  For 4.23 (3) the finite-dimensional `K ⊆ H` is enlarged
  by the line through `(0, η₀)`; for 4.25 the estimate is the continuity of `DÑ_m` at `η₀`.
* **`memoir_proposition_4_8_saNlT`**: Proposition 4.8 for `g`, through
  `memoir_proposition_4_8_of_4_23` with `B = ℂ × V` and `X = 0 × X'`, where `V` is the image of
  `ker Dg(0)` in `H^{3,δ₀}_c` (finite-dimensional and smooth) and `X'` an sc-complement of `V`
  (Proposition 1.1.7 of the book).  At `η₀ ≠ 0` the derivative in `a` of `T_a η₀` need not vanish,
  so `ker Dg(0)` is not `ℂ × ker D₂g(0)` in general; the choice of `V` covers this.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The level derivatives of a translate -/

section Translate

variable {Z F : ScBanach} {U V : Set (Z 0)}

/-- `levelDeriv D m x` depends on `D` only through `D(x)`. -/
lemma levelDeriv_congr_pt {D D' : Z 1 → Z 0 →L[ℝ] F 0} {m : ℕ} {x x' : Z (m + 1)}
    (h : D (Z.shift.toBase m x) = D' (Z.shift.toBase m x')) :
    levelDeriv D m x = levelDeriv D' m x' := by
  classical
  have key : ∀ (D₁ : Z 1 → Z 0 →L[ℝ] F 0) (x₁ : Z (m + 1)), levelDeriv D₁ m x₁ =
      (fun T : Z 0 →L[ℝ] F 0 => if h : ∃ T' : Z m →L[ℝ] F m,
        ∀ v, F.toBase m (T' v) = T (Z.toBase m v) then h.choose else 0)
        (D₁ (Z.shift.toBase m x₁)) := fun _ _ => rfl
  rw [key D, key D', h]

/-- **The level derivatives of a translate**: for `g(v) = f(v + e)` with `e` smooth and `e'` a
lift of `e` to level `m + 1`, `D_m g(x) = D_m f(x + e')`. -/
theorem levelDeriv_comp_add_const (hU : IsOpen U) (hV : IsOpen V) {f : Z 0 → F 0}
    (hf : IsSc1 V f) {e : Z 0} (he : e ∈ Z.smooth) (hmaps : MapsTo (fun v => v + e) U V)
    {m : ℕ} {x : Z (m + 1)} (hx : x ∈ Z.lvlSet U (m + 1)) {e' : Z (m + 1)}
    (he' : Z.toBase (m + 1) e' = e) :
    levelDeriv (scDeriv U fun v => f (v + e)) m x = levelDeriv (scDeriv V f) m (x + e') := by
  have hUd : IsScDomain Z U := (relOpen_of_isOpen hU).isScDomain
  have hy : Z.shift.toBase m x ∈ Z.lvlSet U 1 := Z.mem_lvlSet_shift_toBase.2 hx
  have hlev : levelMap (fun v : Z 0 => v + e) 1 (Z.shift.toBase m x) =
      Z.shift.toBase m (x + e') := levelMap_eq_of_toBase_eq (by
    show _ = Z.toBase 1 (Z.shift.toBase m x) + e
    rw [← Z.shift_toBase, ← Z.shift_toBase, map_add, he'])
  refine levelDeriv_congr_pt (ContinuousLinearMap.ext fun h => ?_)
  have key := scDeriv_comp_apply' (relOpen_of_isOpen hU) (relOpen_of_isOpen hV)
    (isScSmooth_add_const he hUd).isSc1 hf hmaps hy h
  rw [hlev, scDeriv_add_const_eq hUd he hy, ContinuousLinearMap.id_apply] at key
  exact key.symm

/-- On level `0`: `Dg(x) = Df(x + e₁)`. -/
theorem scDeriv_comp_add_const (hU : IsOpen U) (hV : IsOpen V) {f : Z 0 → F 0}
    (hf : IsSc1 V f) {e : Z 0} (he : e ∈ Z.smooth) (hmaps : MapsTo (fun v => v + e) U V)
    {x : Z 1} (hx : x ∈ Z.lvlSet U 1) {e₁ : Z 1} (he₁ : Z.toBase 1 e₁ = e) :
    scDeriv U (fun v => f (v + e)) x = scDeriv V f (x + e₁) := by
  have h := levelDeriv_comp_add_const (m := 0) hU hV hf he hmaps hx he₁
  rwa [levelDeriv_zero, levelDeriv_zero] at h

end Translate

/-! ## 2. The translated filled section -/

open Neck (isCutoff_stdCutoff glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "JJ" => N.D.acs
local notation "SE" => secScN JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "EE" => linFamDom (secScN JJ hsm G δ h0 hmono hA hδ hδ0 hG)
local notation "FG" => fGlue JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "GF" => glueFam JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG
local notation "NSN" => N.nSn hsm G δ h0 hmono hA hδ hδ0 hG
local notation "GU" => glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "AA" => linFamA (secScN JJ hsm G δ h0 hmono hA hδ hδ0 hG)
local notation "HH" => linFamH (secScN JJ hsm G δ h0 hmono hA hδ hδ0 hG)

variable {e : (linFamDom (secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)) 0}
  (he : e ∈ (linFamDom (secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)).smooth)
  (ha : ‖e.1‖ < glA0 hG)

set_option hygiene false in
/-- `U_e = {|a| < a₀' − |a₀|}`, in the binder `e` of the lemmas below. -/
local notation "UT" => linFamU (secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) (glA0 hG - ‖e.1‖)

include ha in
lemma saNlT_mapsTo : MapsTo (fun v : EE 0 => v + e) UT GU := fun v hv =>
  (norm_add_le v.1 e.1).trans_lt (by
    have : ‖v.1‖ < glA0 hG - ‖e.1‖ := hv
    linarith)

include he ha in
/-- `g(v) = f̃(v + e)` is sc-smooth on `U_e`. -/
theorem isScSmooth_saNlT : IsScSmooth UT fun v => FN (v + e) :=
  IsScSmooth.comp isScDomain_linFamU isScDomain_linFamU
    (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG) (isScSmooth_add_const he isScDomain_linFamU)
    (saNlT_mapsTo N hsm G δ h0 hmono hA hδ hδ0 hG ha)

include he ha in
/-- **The level derivatives of `g` along `H`**: `D_m g(x)(0, k) = T_{x₁ + a₀} k + DÑ_m(x₂ + η₀) k`
(`e'` a lift of `e` to level `m + 1`). -/
theorem levelDeriv_saNlT {m : ℕ} {x : EE (m + 1)} (hx : x ∈ (EE).lvlSet UT (m + 1))
    {e' : EE (m + 1)} (he' : (EE).toBase (m + 1) e' = e) (k : SE m) :
    levelDeriv (scDeriv UT fun v => FN (v + e)) m x ((0 : ℂ), k) =
      GF (x.1 + e.1) m k + fderiv ℝ (NSN m) (((EE).incl m x).2 + ((EE).incl m e').2) k := by
  have hmaps := saNlT_mapsTo N hsm G δ h0 hmono hA hδ hδ0 hG ha
  rw [levelDeriv_comp_add_const isOpen_linFamU isOpen_linFamU
    (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG).isSc1 he hmaps hx he']
  have hx' : x + e' ∈ (EE).lvlSet GU (m + 1) := by
    rw [ScBanach.mem_lvlSet, map_add, he']
    exact hmaps ((EE).mem_lvlSet.1 hx)
  rw [N.levelDeriv_fN hsm G δ h0 hmono hA hδ hδ0 hG hx']
  have hL : levelDeriv (scDeriv GU (FG)) m (x + e') ((0 : ℂ), k) = GF (x + e').1 m k :=
    levelDeriv_linFam_snd (isScSmooth_fGlue_std JJ hsm G δ h0 hmono hA hδ hδ0 hG) hx' k
  have h1 : e'.1 = e.1 := by rw [← he', linFamDom_toBase]
  rw [hL, Prod.fst_add, h1, map_add, Prod.snd_add]

/-! ## 3. Proposition 4.25 -/

include he ha in
/-- **Memoir Proposition 4.25 for `g(v) = f̃(v + e)`**, `A = ℂ × 0`, `H = 0 × H^{3,δ₀}_c`: along
`H` the `T` part of `D_m g(a)` depends on `a₁` only, and the `DÑ` part is continuous at `η₀`. -/
theorem memoir_proposition_4_25_saNlT :
    Prop_4_25 UT (fun v => FN (v + e)) AA HH := by
  intro m lam hlam
  obtain ⟨e', he'⟩ := (EE).mem_smooth_iff.1 he (m + 1)
  have hc : Continuous (fderiv ℝ (NSN m)) :=
    (N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).continuous_fderiv (by simp)
  obtain ⟨r, hr, H⟩ := Metric.continuous_iff.1 hc (((EE).incl m e').2) lam hlam
  refine ⟨r, hr, fun a ha' _ haU η hη hηr haηU h hh => ?_⟩
  have ha2 : ((EE).incl m a).2 = 0 := by
    apply (SE).toBase_injective m
    have h1 : ((EE).toBase (m + 1) a).2 = 0 :=
      (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 ha').2
    have h2 : ((EE).toBase (m + 1) a).2 = (SE).toBase m ((EE).incl m a).2 := by
      rw [show (EE).toBase (m + 1) a = (EE).toBase m ((EE).incl m a) from rfl, linFamDom_toBase]
    rw [map_zero, ← h2, h1]
  have hη1 : η.1 = 0 := fst_eq_zero_of_mem_H hη
  have e1 := levelDeriv_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha haU he' h.2
  have e2 := levelDeriv_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha haηU he' h.2
  rw [← eq_of_mem_H hh] at e1 e2
  rw [e1, e2]
  have hfst : (a + η).1 = a.1 := by rw [Prod.fst_add, hη1, add_zero]
  have hsnd : ((EE).incl m (a + η)).2 = ((EE).incl m η).2 := by
    rw [map_add, Prod.snd_add, ha2, zero_add]
  rw [hfst, hsnd, ha2, zero_add, add_sub_add_left_eq_sub, ← _root_.sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hd := H (((EE).incl m η).2 + ((EE).incl m e').2) (by
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (norm_snd_le _).trans_lt hηr)
  rw [dist_comm, dist_eq_norm] at hd
  exact mul_le_mul hd.le (norm_snd_le h) (norm_nonneg _) hlam.le

/-! ## 4. Propositions 4.7 and 4.23 -/

variable (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include he ha hχc in
/-- **Memoir Proposition 4.7 for `g(v) = f̃(v + e)`**: `g` is sc-smooth and regularizing. -/
theorem memoir_proposition_4_7_saNlT : Prop_4_7 UT fun v => FN (v + e) := by
  refine ⟨isScSmooth_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha, fun m x hx hfx => ?_⟩
  have hmaps := saNlT_mapsTo N hsm G δ h0 hmono hA hδ hδ0 hG ha
  obtain ⟨em, hem⟩ := (EE).mem_smooth_iff.1 he m
  obtain ⟨em1, hem1⟩ := (EE).mem_smooth_iff.1 he (m + 1)
  have hxe : x + em ∈ (EE).lvlSet GU m := by
    rw [ScBanach.mem_lvlSet, map_add, hem]
    exact hmaps ((EE).mem_lvlSet.1 hx)
  have h1 := (N.memoir_proposition_4_7_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχc).2 m (x + em) hxe
    (by rw [map_add, hem]; exact hfx)
  obtain ⟨w, hw⟩ := h1
  refine ⟨w - em1, ?_⟩
  rw [map_sub, hw, hem1, map_add, hem, add_sub_cancel_right]

include he ha hχc in
/-- **Memoir Proposition 4.23 for `g(v) = f̃(v + e)`**, `A = ℂ × 0`, `H = 0 × H^{3,δ₀}_c`: (1) at
smooth points `Dg(x) = Df̃(x + e)` is sc-Fredholm of index `dim E + 2`; (2) `η ↦ g(a + η)` is
`C¹` on every level; (3) the compactness of `D₂f̃` along `A ⊕ (K + ℝ(0, η₀))`. -/
theorem memoir_proposition_4_23_saNlT :
    Prop_4_23 UT (fun v => FN (v + e)) AA HH
      (memoir_proposition_4_7_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha hχc).1 := by
  have hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := fun y hy => hχc y (subset_closure hy)
  have hmaps := saNlT_mapsTo N hsm G δ h0 hmono hA hδ hδ0 hG ha
  have hf := N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG
  obtain ⟨e₁, he₁⟩ := (EE).mem_smooth_iff.1 he 1
  -- (1)
  have hone : ∀ (x : EE 1) (hx : x ∈ (EE).lvlSet UT 1) (hs : x ∈ (EE).smoothLvl 1),
      IsScFredholm (derivOpAt (memoir_proposition_4_7_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he
        ha hχc).1 hx hs) ∧
      scIndex (derivOpAt (memoir_proposition_4_7_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he
        ha hχc).1 hx hs) = Module.finrank ℝ E + 2 := by
    intro x hx hs
    have hx' : x + e₁ ∈ (EE).lvlSet GU 1 := by
      rw [ScBanach.mem_lvlSet, map_add, he₁]
      exact hmaps ((EE).mem_lvlSet.1 hx)
    have hs' : x + e₁ ∈ (EE).smoothLvl 1 := by
      change (EE).toBase 1 (x + e₁) ∈ ((EE).smooth : Set _)
      rw [map_add, he₁]
      exact add_mem hs he
    have hD : derivOpAt (memoir_proposition_4_7_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha
        hχc).1 hx hs = derivOpAt hf hx' hs' :=
      isScOperator_toScOperator_congr _ _
        (scDeriv_comp_add_const isOpen_linFamU isOpen_linFamU hf.isSc1 he hmaps hx he₁)
    rw [hD]
    exact N.memoir_proposition_4_23_1_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ hx' hs'
  refine ⟨⟨fun x hx hs => (hone x hx hs).1, fun x hx hs x' hx' hs' => by
    rw [(hone x hx hs).2, (hone x' hx' hs').2]⟩, fun m => ?_, ?_⟩
  · -- (2)
    obtain ⟨em, hem⟩ := (EE).mem_smooth_iff.1 he m
    refine ⟨1, one_pos, fun a _ _ => ?_⟩
    have h2 : (SE).toBase m em.2 = e.2 := by rw [← hem, linFamDom_toBase]
    have hlev : ∀ p : EE m, levelMap (fun v => FN (v + e)) m p =
        GF (p.1 + e.1) m (p.2 + em.2) + NSN m (p.2 + em.2) := fun p => by
      apply levelMap_eq_of_toBase_eq
      have hq : (EE).toBase m p + e = (p.1 + e.1, (SE).toBase m (p.2 + em.2)) := by
        rw [linFamDom_toBase, map_add, h2]
        rfl
      have hsum : (SF).toBase m (GF (p.1 + e.1) m (p.2 + em.2) + NSN m (p.2 + em.2)) =
          GF (p.1 + e.1) 0 ((SE).toBase m (p.2 + em.2)) +
            N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m (p.2 + em.2)) := by
        rw [map_add, (GF (p.1 + e.1)).toBase_comm, N.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG]
      rw [hsum]
      change _ = FN ((EE).toBase m p + e)
      rw [hq]
      rfl
    have hη1 : ∀ η : (EE).levelSub HH m, (η : EE m).1 = 0 := fun η => fst_eq_zero_of_mem_H η.2
    have hfun : (fun η : (EE).levelSub HH m => levelMap (fun v => FN (v + e)) m
        (a + (η : EE m))) = fun η : (EE).levelSub HH m =>
          GF (a.1 + e.1) m (a.2 + (η : EE m).2 + em.2) +
          NSN m (a.2 + (η : EE m).2 + em.2) := funext fun η => by
      have h1 : (a + (η : EE m)).1 = a.1 := by rw [Prod.fst_add, hη1 η, add_zero]
      have h2' : (a + (η : EE m)).2 = a.2 + (η : EE m).2 := Prod.snd_add _ _
      rw [hlev, h1, h2']
    rw [hfun]
    refine ContDiff.contDiffOn ?_
    have hs : ContDiff ℝ ∞ fun η : (EE).levelSub HH m => a.2 + (η : EE m).2 + em.2 :=
      (contDiff_const.add (contDiff_snd.comp
        ((EE).levelSub HH m).subtypeL.contDiff)).add contDiff_const
    exact (((GF (a.1 + e.1) m).contDiff.comp hs).add
      ((N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).comp hs)).of_le (by simp)
  · -- (3)
    intro K hKfin hKH hKs m p p₀ h y z hp hp₀ hpt hh hhb hD hy hz
    obtain ⟨e', he'⟩ := (EE).mem_smooth_iff.1 he (m + 1)
    set w : EE 0 := ((0 : ℂ), e.2) with hwdef
    have hw : w ∈ HH := Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_top⟩
    have hws : w ∈ (EE).smooth := by
      have hwe : w = e - (e.1, 0) := by
        refine Prod.ext ?_ ?_ <;> simp [hwdef]
      rw [hwe]
      exact sub_mem he (mem_smooth_fst e.1)
    have hea : ((e.1, 0) : EE 0) ∈ AA :=
      Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have hK'H : K ⊔ Submodule.span ℝ {w} ≤ HH :=
      sup_le hKH (by rw [Submodule.span_le, singleton_subset_iff]; exact hw)
    have hK's : K ⊔ Submodule.span ℝ {w} ≤ (EE).smooth :=
      sup_le hKs (by rw [Submodule.span_le, singleton_subset_iff]; exact hws)
    have hK'f : FiniteDimensional ℝ (K ⊔ Submodule.span ℝ {w} : Submodule ℝ (EE 0)) := by
      have := hKfin
      infer_instance
    have heK : e ∈ AA ⊔ (K ⊔ Submodule.span ℝ {w}) := by
      have hsum : e = (e.1, 0) + w := by
        refine Prod.ext ?_ ?_ <;> simp [hwdef]
      rw [hsum]
      exact add_mem (Submodule.mem_sup_left hea)
        (Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span rfl)))
    refine N.memoir_proposition_4_23_3_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ
      (K ⊔ Submodule.span ℝ {w}) hK'f hK'H hK's m (fun j => p j + e') (p₀ + (EE).incl m e') h y z
      (fun j => ⟨?_, ?_⟩) ?_ ?_ hh hhb (fun j => ?_) hy hz
    · rw [map_add, he']
      have hle : AA ⊔ K ≤ AA ⊔ (K ⊔ Submodule.span ℝ {w}) := sup_le_sup_left le_sup_left _
      exact add_mem (hle (hp j).1) heK
    · rw [ScBanach.mem_lvlSet, map_add, he']
      exact hmaps ((EE).mem_lvlSet.1 (hp j).2)
    · rw [map_add, show (EE).toBase m ((EE).incl m e') = (EE).toBase (m + 1) e' from rfl, he']
      exact hmaps hp₀
    · simp only [map_add]
      exact hpt.add_const _
    · rw [← levelDeriv_comp_add_const isOpen_linFamU isOpen_linFamU hf.isSc1 he hmaps (hp j).2 he']
      exact hD j

/-! ## 5. Proposition 4.8 -/

include he ha hχc in
/-- **Memoir Proposition 4.8, p. 104, for the nonlinear filled section re-centred at a smooth
point `e = (a₀, η₀)`**, `|a₀| < a₀'`: `g(v) = f̃(v + e)` is sc-smooth on `U_e` and `g − g(0)` is
conjugated near `0` to a basic germ.  Through `memoir_proposition_4_8_of_4_23` with `B = ℂ × V`,
`V` the image of `ker Dg(0)` in `H^{3,δ₀}_c`, and `X = 0 × X'`, `X'` an sc-complement of `V`. -/
theorem memoir_proposition_4_8_saNlT : Prop_4_8 UT fun v => FN (v + e) := by
  have hr : 0 < glA0 hG - ‖e.1‖ := sub_pos.2 ha
  have h0U : (0 : EE 0) ∈ UT := by
    change ‖(0 : ℂ)‖ < glA0 hG - ‖e.1‖
    rw [norm_zero]; exact hr
  have h01 : (0 : EE 1) ∈ (EE).lvlSet UT 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0U
  have hs01 : (0 : EE 1) ∈ (EE).smoothLvl 1 := by
    change (EE).toBase 1 0 ∈ ((EE).smooth : Set _)
    rw [map_zero]; exact zero_mem _
  have h47 := memoir_proposition_4_7_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha hχc
  have h423 := memoir_proposition_4_23_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha hχc
  obtain ⟨s⟩ := h423.1.1 0 h01 hs01
  have := s.finite_K
  have hker0 : LinearMap.ker (scDeriv UT (fun v => FN (v + e)) 0 : EE 0 →ₗ[ℝ] SF 0) = s.K := by
    rw [s.ker_eq, derivOpAt_zero]
  set V : Submodule ℝ (SE 0) := s.K.map (LinearMap.snd ℝ ℂ (SE 0)) with hVdef
  have hVs : V ≤ (SE).smooth := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' := (EE).mem_smooth_iff.1 (s.K_le_smooth hq)
    refine (SE).mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := hq' m
    refine ⟨y.2, ?_⟩
    rw [← hy, linFamDom_toBase]
    rfl
  obtain ⟨X, hX⟩ := (SE).proposition_1_1_7 V hVs
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ ℂ).prod V) := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : V)), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ ℂ).prod V →ₗ[ℝ] ℂ × V)
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : SE 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have hBX : (EE).IsScSplitting ((⊤ : Submodule ℝ ℂ).prod V) ((⊥ : Submodule ℝ ℂ).prod X) :=
    IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm hX
  have hker : LinearMap.ker (scDeriv UT (fun v => FN (v + e)) 0 : EE 0 →ₗ[ℝ] SF 0) ≤
      (⊤ : Submodule ℝ ℂ).prod V := by
    intro q hq
    rw [hker0] at hq
    exact ⟨Submodule.mem_top, ⟨q, hq, rfl⟩⟩
  exact memoir_proposition_4_8_of_4_23 isOpen_linFamU h0U h47 h423
    (memoir_proposition_4_25_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha) isScSplitting_linFam hBX
    (Submodule.prod_mono le_rfl bot_le) (Submodule.prod_mono le_rfl le_top) hker

end GWMemoir
