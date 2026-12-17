import GWMemoir.AtlasSecTransfer
import GWMemoir.P1NCRProps
import GWMemoir.NTPatchAbs

/-!
# One gluing parameter: `ℂ^ι` with `ι` a point, and `ℂ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121).  A chart with one node has the parameter space `ℂ^ι` with `ι` a point
(for trees of spheres, `ι = Fin T.k` with `T.k = 1`), while the chart of step 7 has the
parameter `a ∈ ℂ`.  The sc-isomorphism `ℂ^ι ⊕ E ≅ ℂ ⊕ E`, `(p, x) ↦ (p ι₀, x)`, carries the
conclusions of the one to the other.

## Main definitions

* `ntInstFunEquiv ι : (ι → ℂ) ≃L[ℝ] ℂ`, `p ↦ p ι₀`, the inverse `a ↦ (fun _ => a)`;
* **`ntInstParIso ι E : ScIso (parDom (ι → ℂ) E) (parDom ℂ E)`**, levelwise
  `ntInstFunEquiv ι × id`;
* `ntInstPar ι f = f ∘ (ntInstParIso ι E)⁻¹` for `f` on `ℂ^ι ⊕ E`.

## Main results

For sc-isomorphisms `S : E ≅ E'`, `T : F ≅ F'`, an open `U ⊆ E₀`, `f : E₀ → F₀` and the
conjugate `g = T ∘ f ∘ S⁻¹` on `U' = (S⁻¹)⁻¹(U)`:

* `ntInst_props_conj`: `P1NCProps U f A H n` gives `P1NCProps U' g S(A) S(H) n`;
* `ntInst_derivOpAt_conj`: `Dg(x) v = T (Df(S⁻¹x) (S⁻¹v))`, with `S⁻¹x` given by an equation;
* `ntInst_surj_conj`, `ntInst_ker_conj`, `ntInst_finrank_ker_conj`: ontoness, the kernel
  `S(ker Df(S⁻¹x))` and its dimension; `ntInst_fredholm_conj`: sc-Fredholm of the same index;
* `ntInst_transversal_conj`: transversality of the zeros near `0` in the directions `H`.

For `S = ntInstParIso ι E`: `ntInst_preimage_ppDom` (`(S⁻¹)⁻¹({‖p‖ < r} × W) = {|a| < r} × W`),
`ntInst_cSub_parA`, `ntInst_cSub_parH` (`S(ℂ^ι ⊕ 0) = ℂ ⊕ 0`, `S(0 ⊕ E) = 0 ⊕ E`), and
**`ntInst_props_par`**: `P1NCProps` on `{‖p‖ < r} × W ⊆ ℂ^ι ⊕ E` with `ℂ^ι ⊕ 0`, `0 ⊕ E` gives
`P1NCProps` of `ntInstPar ι f` on `{|a| < r} × W ⊆ ℂ ⊕ E` with `linFamA E`, `linFamH E`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Conjugation by sc-isomorphisms -/

section Conj

variable {E F E' F' : ScBanach} (S : ScIso E E') (T : ScIso F F')
  {U : Set (E 0)} {f : E 0 → F 0}

/-- **`P1NCProps` for the conjugate** `T ∘ f ∘ S⁻¹` on `(S⁻¹)⁻¹(U)`, with the splitting
`S(A) ⊕ S(H)` and the same index. -/
theorem ntInst_props_conj (hU : IsOpen U) {A H : Submodule ℝ (E 0)} {n : ℤ}
    (h : P1NCProps U f A H n) :
    P1NCProps ((S 0).symm ⁻¹' U) (scIsoConjMap S T f) (cSub S A) (cSub S H) n := by
  obtain ⟨hf, h47, h423, h425, h48, hidx⟩ := h
  have hg : IsScSmooth ((S 0).symm ⁻¹' U) (scIsoConjMap S T f) :=
    isScSmooth_conjMap S T (atlasSec_isScDomain hU)
      (atlasSec_isScDomain (hU.preimage (S 0).symm.continuous)) hf
  refine ⟨hg, prop_4_7_conj S T hU h47, prop_4_23_conj S T hU hf hg h423,
    prop_4_25_conj S T hU hf h425, prop_4_8_conj S T hU h48, fun x hx hs => ?_⟩
  have h1 := hidx _ (mem_lvlSet_conj.1 hx) (symm_mem_smoothLvl hs)
  have h2 := (derivOpAt_conj_fredholm S T hU hf hg hx hs).1 h1.1
  exact ⟨h2.1, h2.2.trans h1.2⟩

variable {U' : Set (E' 0)} (hU : IsOpen U) (hUU' : (S 0).symm ⁻¹' U = U')
  (hf : IsScSmooth U f) (hg : IsScSmooth U' (scIsoConjMap S T f))
  {x : E' 1} (hx : x ∈ E'.lvlSet U' 1) (hs : x ∈ E'.smoothLvl 1)
  {y : E 1} (hy : y ∈ E.lvlSet U 1) (hys : y ∈ E.smoothLvl 1)

include hU hUU' in
/-- **The linearization of the conjugate**: `Dg(x) v = T (Df(y) (S⁻¹ v))` for `y = S⁻¹ x`, on
`U' = (S⁻¹)⁻¹(U)`. -/
theorem ntInst_derivOpAt_conj (hxy : (S 1).symm x = y) (v : E' 0) :
    derivOpAt hg hx hs 0 v = T 0 (derivOpAt hf hy hys 0 ((S 0).symm v)) := by
  subst hxy hUU'
  exact derivOpAt_conj_apply S T hU hf hg hx hs v

include hU hUU' in
/-- The linearization of the conjugate at `x` is sc-Fredholm of the index of `Df(S⁻¹ x)`. -/
theorem ntInst_fredholm_conj (hxy : (S 1).symm x = y) (hF : IsScFredholm (derivOpAt hf hy hys)) :
    IsScFredholm (derivOpAt hg hx hs) ∧
      scIndex (derivOpAt hg hx hs) = scIndex (derivOpAt hf hy hys) := by
  subst hxy hUU'
  exact (derivOpAt_conj_fredholm S T hU hf hg hx hs).1 hF

include hU hUU' in
/-- Ontoness of the linearization of the conjugate. -/
theorem ntInst_surj_conj (hxy : (S 1).symm x = y) :
    Surjective (derivOpAt hg hx hs 0) ↔ Surjective (derivOpAt hf hy hys 0) := by
  have e : ⇑(derivOpAt hg hx hs 0) = (T 0) ∘ (derivOpAt hf hy hys 0) ∘ (S 0).symm :=
    funext fun v => ntInst_derivOpAt_conj S T hU hUU' hf hg hx hs hy hys hxy v
  rw [e]
  constructor
  · intro h w
    obtain ⟨v, hv⟩ := h (T 0 w)
    exact ⟨(S 0).symm v, (T 0).injective hv⟩
  · exact fun h => (T 0).surjective.comp (h.comp (S 0).symm.surjective)

include hU hUU' in
/-- The kernel of the linearization of the conjugate is `S(ker Df(S⁻¹ x))`. -/
theorem ntInst_ker_conj (hxy : (S 1).symm x = y) :
    LinearMap.ker (derivOpAt hg hx hs 0 : E' 0 →ₗ[ℝ] F' 0) =
      (LinearMap.ker (derivOpAt hf hy hys 0 : E 0 →ₗ[ℝ] F 0)).comap
        ((S 0).symm.toLinearEquiv : E' 0 →ₗ[ℝ] E 0) := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
    ntInst_derivOpAt_conj S T hU hUU' hf hg hx hs hy hys hxy v]
  exact ⟨fun h => (T 0).injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

include hU hUU' in
/-- The kernel of the linearization of the conjugate has the dimension of `ker Df(S⁻¹ x)`. -/
theorem ntInst_finrank_ker_conj (hxy : (S 1).symm x = y) :
    finrank ℝ (LinearMap.ker (derivOpAt hg hx hs 0 : E' 0 →ₗ[ℝ] F' 0)) =
      finrank ℝ (LinearMap.ker (derivOpAt hf hy hys 0 : E 0 →ₗ[ℝ] F 0)) := by
  rw [ntInst_ker_conj S T hU hUU' hf hg hx hs hy hys hxy,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

omit hx hs hy hys in
include hU hUU' in
/-- **Transversality near `0` for the conjugate**: if every zero `z ∈ U ∩ H` of `f` with
`‖z‖ < ρ` is a smooth point where `Df` is onto with kernel of dimension `d`, the same holds for
`g` on `U' = (S⁻¹)⁻¹(U)` with the radius `ρ / (‖S⁻¹‖ + 1)` and the directions `H' = S(H)`. -/
theorem ntInst_transversal_conj {H : Submodule ℝ (E 0)} {H' : Submodule ℝ (E' 0)}
    (hHH' : cSub S H = H') {d : ℕ}
    (h : ∃ ρ > 0, ∀ z : E 0, z ∈ U → z ∈ H → ‖z‖ < ρ → f z = 0 →
      ∃ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
        E.toBase 1 x = z ∧ Surjective (derivOpAt hf hx hs 0) ∧
        finrank ℝ (LinearMap.ker (derivOpAt hf hx hs 0 : E 0 →ₗ[ℝ] F 0)) = d) :
    ∃ ρ > 0, ∀ z : E' 0, z ∈ U' → z ∈ H' → ‖z‖ < ρ → scIsoConjMap S T f z = 0 →
      ∃ (x : E' 1) (hx : x ∈ E'.lvlSet U' 1) (hs : x ∈ E'.smoothLvl 1),
        E'.toBase 1 x = z ∧ Surjective (derivOpAt hg hx hs 0) ∧
        finrank ℝ (LinearMap.ker (derivOpAt hg hx hs 0 : E' 0 →ₗ[ℝ] F' 0)) = d := by
  subst hHH'
  obtain ⟨ρ, hρ, H0⟩ := h
  set c := ‖((S 0).symm : E' 0 →L[ℝ] E 0)‖
  have hc : 0 ≤ c := norm_nonneg _
  refine ⟨ρ / (c + 1), div_pos hρ (by positivity), fun z hzU hzH hzρ hgz => ?_⟩
  have hnorm : ‖(S 0).symm z‖ < ρ := by
    refine lt_of_le_of_lt (((S 0).symm : E' 0 →L[ℝ] E 0).le_opNorm z) ?_
    have h1 : c * ‖z‖ ≤ c * (ρ / (c + 1)) := mul_le_mul_of_nonneg_left hzρ.le hc
    have h2 : c * (ρ / (c + 1)) < ρ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hfz : f ((S 0).symm z) = 0 := by
    have : T 0 (f ((S 0).symm z)) = T 0 0 := by rw [map_zero]; exact hgz
    exact (T 0).injective this
  have hzU' : (S 0).symm z ∈ U := by rw [← hUU'] at hzU; exact hzU
  obtain ⟨x₀, hx₀, hs₀, hxz, hsurj, hfr⟩ := H0 _ hzU' hzH hnorm hfz
  have hxy : (S 1).symm (S 1 x₀) = x₀ := (S 1).symm_apply_apply x₀
  have hx : S 1 x₀ ∈ E'.lvlSet U' 1 := by
    rw [← hUU']; exact mem_lvlSet_conj.2 (by rw [hxy]; exact hx₀)
  have hs : S 1 x₀ ∈ E'.smoothLvl 1 := by
    change E'.toBase 1 (S 1 x₀) ∈ E'.smooth
    rw [S.toBase_comm]
    exact ScOperator.map_smooth S.toScOperator hs₀
  refine ⟨S 1 x₀, hx, hs, ?_, (ntInst_surj_conj S T hU hUU' hf hg hx hs hx₀ hs₀ hxy).2 hsurj,
    ?_⟩
  · rw [S.toBase_comm, hxz, ContinuousLinearEquiv.apply_symm_apply]
  · rw [ntInst_finrank_ker_conj S T hU hUU' hf hg hx hs hx₀ hs₀ hxy, hfr]

end Conj

/-! ## 2. The parameter `ℂ^ι`, `ι` a point, and `ℂ` -/

section Par

variable (ι : Type) [Unique ι]

/-- `ℂ^ι ≅ ℂ` for a point `ι`: `p ↦ p ι₀`, with inverse `a ↦ (fun _ => a)`. -/
def ntInstFunEquiv : (ι → ℂ) ≃L[ℝ] ℂ where
  toFun p := p default
  invFun a _ := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := funext fun i => by rw [Unique.eq_default i]
  right_inv _ := rfl
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_id

@[simp] lemma ntInstFunEquiv_apply (p : ι → ℂ) : ntInstFunEquiv ι p = p default := rfl

@[simp] lemma ntInstFunEquiv_symm_apply (a : ℂ) : (ntInstFunEquiv ι).symm a = fun _ => a := rfl

variable [Fintype ι]

/-- **The sc-isomorphism `ℂ^ι ⊕ E ≅ ℂ ⊕ E`**, `(p, x) ↦ (p ι₀, x)`, for a point `ι`. -/
def ntInstParIso (E : ScBanach) : ScIso (parDom (ι → ℂ) E) (parDom ℂ E) where
  lvl m := (ntInstFunEquiv ι).prodCongr (ContinuousLinearEquiv.refl ℝ (E m))
  incl_comm _ _ := rfl

variable {ι} {E : ScBanach}

@[simp] lemma ntInstParIso_apply (m : ℕ) (p : (parDom (ι → ℂ) E) m) :
    ntInstParIso ι E m p = ((p.1 default, p.2) : (parDom ℂ E) m) := rfl

@[simp] lemma ntInstParIso_symm_apply (m : ℕ) (p : (parDom ℂ E) m) :
    (ntInstParIso ι E m).symm p = (((fun _ => p.1), p.2) : (parDom (ι → ℂ) E) m) := rfl

variable (ι) in
/-- A map on `ℂ^ι ⊕ E` read on `ℂ ⊕ E`: `(a, x) ↦ f((fun _ => a), x)`. -/
def ntInstPar {F : ScBanach} (f : (parDom (ι → ℂ) E) 0 → F 0) : (parDom ℂ E) 0 → F 0 :=
  scIsoConjMap (ntInstParIso ι E) (ScIso.refl F) f

lemma ntInstPar_apply {F : ScBanach} (f : (parDom (ι → ℂ) E) 0 → F 0) (p : (parDom ℂ E) 0) :
    ntInstPar ι f p = f ((fun _ => p.1), p.2) := rfl

lemma ntInst_norm_const (a : ℂ) : ‖(fun _ : ι => a)‖ = ‖a‖ := by
  refine le_antisymm (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun _ => le_rfl) ?_
  exact norm_le_pi_norm (fun _ : ι => a) default

/-- `(S⁻¹)⁻¹({‖p‖ < r} × W) = {|a| < r} × W`. -/
theorem ntInst_preimage_ppDom (r : ℝ) (W : Set (E 0)) :
    (ntInstParIso ι E 0).symm ⁻¹' ppDom (ι → ℂ) E r W = ppDom ℂ E r W := by
  ext p
  change ‖(fun _ : ι => p.1)‖ < r ∧ p.2 ∈ W ↔ ‖p.1‖ < r ∧ p.2 ∈ W
  rw [ntInst_norm_const]

/-- `S(ℂ^ι ⊕ 0) = ℂ ⊕ 0`. -/
theorem ntInst_cSub_parA :
    cSub (ntInstParIso ι E) (parA (ι → ℂ) E) = linFamA E := by
  ext p
  rw [mem_cSub]
  change (fun _ : ι => p.1) ∈ (⊤ : Submodule ℝ (ι → ℂ)) ∧ p.2 ∈ (⊥ : Submodule ℝ (E 0)) ↔
    p.1 ∈ (⊤ : Submodule ℝ ℂ) ∧ p.2 ∈ (⊥ : Submodule ℝ (E 0))
  simp

/-- `S(0 ⊕ E) = 0 ⊕ E`. -/
theorem ntInst_cSub_parH :
    cSub (ntInstParIso ι E) (parH (ι → ℂ) E) = linFamH E := by
  ext p
  rw [mem_cSub]
  change (fun _ : ι => p.1) ∈ (⊥ : Submodule ℝ (ι → ℂ)) ∧ p.2 ∈ (⊤ : Submodule ℝ (E 0)) ↔
    p.1 ∈ (⊥ : Submodule ℝ ℂ) ∧ p.2 ∈ (⊤ : Submodule ℝ (E 0))
  simp only [Submodule.mem_bot, Submodule.mem_top, and_true]
  constructor
  · intro h; exact congrFun h default
  · intro h; funext; exact h

/-- **`P1NCProps` on `ℂ ⊕ E`** from `P1NCProps` on `ℂ^ι ⊕ E`: the domain `{‖p‖ < r} × W` becomes
`{|a| < r} × W`, the parameter directions `linFamA E`, the section directions `linFamH E`. -/
theorem ntInst_props_par {F : ScBanach} {f : (parDom (ι → ℂ) E) 0 → F 0} {r : ℝ}
    {W : Set (E 0)} (hW : IsOpen W) {n : ℤ}
    (h : P1NCProps (ppDom (ι → ℂ) E r W) f (parA (ι → ℂ) E) (parH (ι → ℂ) E) n) :
    P1NCProps (ppDom ℂ E r W) (ntInstPar ι f) (linFamA E) (linFamH E) n := by
  have h' := ntInst_props_conj (ntInstParIso ι E) (ScIso.refl F) (isOpen_ppDom hW) h
  rw [ntInst_preimage_ppDom, ntInst_cSub_parA, ntInst_cSub_parH] at h'
  exact h'

end Par

end GWMemoir
