import GWMemoir.P1Ori26
import GWMemoir.P1Ori19
import GWMemoir.P1OrSign
import GWMemoir.NTFormDef

/-!
# The complex orientation at `(p, 0)` is `p1OrMz p`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` at the
unperturbed holomorphic maps `(p, 0)` of the smooth chart.

* **`p1ok_surjRay_det`**: for a complex linear operator `T` which is onto, the complex orientation
  of `det(T)` is, through `det(T) ≅ λ(ker T)`, the ray `[c₁ ∧ J c₁ ∧ … ∧ cₙ ∧ J cₙ]` of a complex
  basis of `ker T`.
* `p1okTe e = e J_T`, `p1okKe e = e J_K` for `e = ±1`, with `J_T = j ⊕ C_ξ⁻¹ j C_ξ` and
  `J_K ζ = j ∘ ζ = -ζ ∘ j` (`p1okTp`, `p1okKp`); **`p1okCx`**: the complex orientation of
  `DET(f, x)` for these structures at every smooth point `x` of `O_sm`.
* **`p1okCx_mz_iff`**: at `(p, 0)` it is `p1OrMz p` exactly for `e = 1`: **`p1okCx_mz`**.  For
  `J_K ζ = ζ ∘ j` (`e = -1`) the operator is complex linear for `J_T = -j`, and since
  `ker f'(p, 0)` has complex dimension `3` the complex orientation is the other one
  (**`p1okCx_mz_neg`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology TensorProduct
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

/-! ## 1. Operators which are onto -/

section Surj

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem p1ok_surjRay_mk {T : E →L[ℝ] F} [FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))]
    (hTs : Surjective T) (i : E →L[ℝ] V) (hi : Injective i)
    {N : Submodule ℝ V} [FiniteDimensional ℝ N]
    (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V) = N)
    (y : fredholmDet T) (hy : y ≠ 0) {z : maxPow N} (hz : z ≠ 0)
    (h : maxPowEquiv (kerEquivOfMap T i hi hN) (detEquivOfSurjective hTs y) = z) :
    surjRay hTs i hi hN (rayOfNeZero ℝ y hy) = rayOfNeZero ℝ z hz := by
  subst h
  rw [surjRay, Equiv.trans_apply, Module.Ray.map_apply, Module.Ray.map_apply]

/-- **The complex orientation of `det(T)` for `T` onto**, read in `λ(N)`, `N = i(ker T)`: the ray
of the wedge of the real family of a complex basis of the kernel. -/
theorem p1ok_surjRay_det {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} (hJE : ∀ v, JE (JE v) = -v)
    (hJF : ∀ v, JF (JF v) = -v) {T : E →L[ℝ] F} (h1 : T.IsFredholm)
    (hS : ∀ v, T (JE v) = JF (T v)) (hTs : Surjective T) (i : E →L[ℝ] V) (hi : Injective i)
    {N : Submodule ℝ V} [FiniteDimensional ℝ N]
    (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V) = N) {n : ℕ}
    {c : Fin n → LinearMap.ker (T : E →ₗ[ℝ] F)}
    (hc : P1orcBasis (p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
      (T : E →ₗ[ℝ] F) hS) c) {b : Fin (n * 2) → N} (hb : LinearIndependent ℝ b)
    (hbc : ∀ k, (b k : V) = i ((p1orcRe (p1orcKerJ (JE := (JE : E →ₗ[ℝ] E))
      (JF := (JF : F →ₗ[ℝ] F)) (T : E →ₗ[ℝ] F) hS) c k : LinearMap.ker (T : E →ₗ[ℝ] F)) : E))
    (hn : n * 2 = finrank ℝ N) :
    surjRay hTs i hi hN (p1ohDet hJE hJF h1 hS) =
      rayOfNeZero ℝ (wedge b hn) ((wedge_ne_zero_iff _).2 hb) := by
  have := h1.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := h1.finite_coker
  have h0 := finrank_coker_of_surjective hTs
  have hs0 : Subsingleton (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) :=
    subsingleton_coker_of_surjective hTs
  have hd : P1orcBasis (p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
      (T : E →ₗ[ℝ] F) hS) (Fin.elim0 : Fin 0 → F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) :=
    ⟨by
      have : IsEmpty (Fin (0 * 2)) := by rw [Nat.zero_mul]; exact Fin.isEmpty
      exact linearIndependent_empty_type, by rw [h0]⟩
  have e1 := p1orcDet_eq (JE := (JE : E →ₗ[ℝ] E))
    (JF := (JF : F →ₗ[ℝ] F)) (T : E →ₗ[ℝ] F) hS (p1ord_sq hJE) (p1ord_sq hJF) hc hd
  have e2 : wedge (p1orcRe (p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
      (T : E →ₗ[ℝ] F) hS) (Fin.elim0 : Fin 0 → F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))) hd.2 =
      emptyWedge _ h0 := by
    unfold emptyWedge
    exact wedge_congr_fun (funext fun k => (Fin.elim0 (k : Fin 0))) _ _
  refine (congrArg (surjRay hTs i hi hN) e1).trans
    (p1ok_surjRay_mk hTs i hi hN _ _ _ ?_)
  refine (congrArg (maxPowEquiv (kerEquivOfMap T i hi hN))
    ((detEquivOfSurjective_tmul hTs _ _).trans ?_)).trans ((maxPowEquiv_wedge _
      (p1orcRe (p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
        (T : E →ₗ[ℝ] F) hS) c) hc.2).trans ?_)
  · rw [e2, dualVec_self finrank_maxPow (emptyWedge_ne_zero _ h0), one_smul]
  · exact wedge_congr_fun (funext fun k => Subtype.ext (hbc k).symm) _ hn

end Surj

section TangentOr

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p : ChartPoint B x)

/-- The tangent orientation at a transversal zero, through any name `D` of the linearization. -/
theorem p1ok_tangentOr (hf : B.IsScFredholmSection f) (hx : IsZeroAt P f x)
    (hL : B.IsLinSurjAt f x) (o : p.Or f hf) {D : ↥p.T →L[ℝ] ↥p.K} (hD : D ∈ p.linSet f)
    (hDz : D = p.linZero hf hx) :
    ∃ (hTs : Surjective D) (hN : (LinearMap.ker (D : ↥p.T →ₗ[ℝ] ↥p.K)).map
        (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = p.c.linKer f p.z),
      p.tangentOr hf hx hL o =
        surjRay hTs p.T.subtypeL Subtype.val_injective hN (o ⟨D, hD⟩) := by
  subst hDz
  exact ⟨p.linZero_surjective hf hx hL, p.map_ker_linZero hf hx, rfl⟩

/-- The wedge of a family, along an equality of subspaces. -/
theorem p1ok_ray_ofEq {V : Type*} [AddCommGroup V] [Module ℝ V] {N N' : Submodule ℝ V}
    (h : N = N') {k : ℕ} {b : Fin k → N} {b' : Fin k → N'} (hb : ∀ i, (b i : V) = b' i)
    (hk : k = finrank ℝ N) (hk' : k = finrank ℝ N') (h1 : wedge b hk ≠ 0)
    (h2 : wedge b' hk' ≠ 0) :
    Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq N N' h)) (rayOfNeZero ℝ (wedge b hk) h1) =
      rayOfNeZero ℝ (wedge b' hk') h2 := by
  subst h
  obtain rfl : b = b' := funext fun i => Subtype.ext (hb i)
  rw [Module.Ray.map_apply, ray_eq_iff, maxPowEquiv_wedge]
  exact SameRay.refl _

end TangentOr

/-! ## 2. The complex orientation at the smooth points of `O_sm` -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d
set_option quotPrecheck false in
local notation "OT" => (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection

variable {x : p1SmO hA δ h0 hmono r} (q : p1Conf3)
  (hq : x ∈ (p1SmChart hA δ h0 hmono hr q).source)
  (hs : x ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet) (e : ℝ) (he : e * e = 1)

local notation "PT" => p1okPt hA δ h0 hmono hr hrR d q hq hs

/-- The complex structure `e J_T`, `e = ±1`. -/
def p1okTe : ↥(PT).T →L[ℝ] ↥(PT).T := e • p1okTp hA δ h0 hmono hr hrR d hrS q hq hs

/-- The complex structure `e J_K`, `e = ±1`. -/
def p1okKe : ↥(PT).K →L[ℝ] ↥(PT).K := e • p1okKp hA δ h0 hmono hr hrR d q hq hs

include he in
theorem p1okTe_sq (v) : p1okTe hA δ h0 hmono hr hrR d hrS q hq hs e
    (p1okTe hA δ h0 hmono hr hrR d hrS q hq hs e v) = -v := by
  simp only [p1okTe, smul_apply, map_smul, p1okTp_sq, smul_smul, he, one_smul]

include he in
theorem p1okKe_sq (k) : p1okKe hA δ h0 hmono hr hrR d q hq hs e
    (p1okKe hA δ h0 hmono hr hrR d q hq hs e k) = -k := by
  simp only [p1okKe, smul_apply, map_smul, p1okKp_sq, smul_smul, he, one_smul]

theorem p1okDp_Je (v) : p1okDp hA G δ h0 hmono hr hrR d hrS q hq hs
      (p1okTe hA δ h0 hmono hr hrR d hrS q hq hs e v) =
    p1okKe hA δ h0 hmono hr hrR d q hq hs e
      (p1okDp hA G δ h0 hmono hr hrR d hrS q hq hs v) := by
  simp only [p1okTe, p1okKe, smul_apply, map_smul, p1okDp_J]

/-- **The complex orientation of `DET(f, x)`** at a smooth point `x` of `O_sm`, for the complex
structures `e J_T`, `e J_K`, read in the chart `p1OrC q`. -/
def p1okCx : (PT).Or (p1OrSec hA G δ h0 hmono hr hrR d) OT :=
  p1ohOr (PT) OT (p1okTe_sq hA δ h0 hmono hr hrR d hrS q hq hs e he)
    (p1okKe_sq hA δ h0 hmono hr hrR d q hq hs e he)
    ⟨_, p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS q hq hs,
      p1okDp_Je hA G δ h0 hmono hr hrR d hrS q hq hs e⟩

/-! ## 3. The value at `(p, 0)` -/

/-- A nonzero vector of `ℝ²`. -/
def p1okW : E2 := EuclideanSpace.single 0 1

theorem p1okW_ne : p1okW ≠ 0 := by
  intro h
  have := congrArg (fun v : E2 => v 0) h
  simp [p1okW] at this

/-- The vectors `(w, e j w)` in the `i`-th factor of `(T S²)³`. -/
def p1okU (p : p1Conf3) (i : Fin 3) : Fin 2 → E2 := ![p1okW, e • p1ordM (p1Pt p i) p1okW]

/-- `u ↦ (u, 0)`. -/
def p1okV (u : Fin 3 → E2) : (p1SmX hA δ h0 hmono) 0 := (p1TriEquiv.symm u, 0)

/-- **The frame `(ι₁w, eι₁jw, ι₂w, eι₂jw, ι₃w, eι₃jw)` of `ker S = (T S²)³`.** -/
def p1okFr (p : p1Conf3) (k : Fin 6) : p1KerS hA G δ h0 hmono :=
  ⟨p1okV hA δ h0 hmono (Pi.single (p1Idx.symm k).1 (p1okU e p (p1Idx.symm k).1 (p1Idx.symm k).2)),
    (p1_mem_kerS_iff hA G δ h0 hmono _).2 rfl⟩

/-- **`Ω(p1okFr) = e³ ∏ ω(w, j w)`.** -/
theorem p1okFr_det (p : p1Conf3) :
    p1CxDet3 (p1Pt p) (fun k => p1EvKer hA G δ h0 hmono (p1okFr hA G δ h0 hmono e p k)) =
      e ^ 3 * ∏ i, omS2Map (p1Pt p i) p1okW (jStdMap (p1Pt p i) p1okW) := by
  have h : (fun k => p1EvKer hA G δ h0 hmono (p1okFr hA G δ h0 hmono e p k)) = fun k =>
      Pi.single (p1Idx.symm k).1 (p1okU e p (p1Idx.symm k).1 (p1Idx.symm k).2) :=
    funext fun k => p1TriEquiv.apply_symm_apply _
  rw [h, p1CxDet3_block, Fin.prod_univ_three, Fin.prod_univ_three]
  have hi : ∀ i, omS2Map (p1Pt p i) (p1okU e p i 0) (p1okU e p i 1) =
      e * omS2Map (p1Pt p i) p1okW (jStdMap (p1Pt p i) p1okW) := fun i => by
    change omS2Map (p1Pt p i) p1okW (e • p1ordM (p1Pt p i) p1okW) = _
    rw [map_smul, smul_eq_mul, p1ordM, nt_s2J_zero]
  rw [hi, hi, hi]
  ring

theorem p1okFr_pos (p : p1Conf3) :
    0 < ∏ i, omS2Map (p1Pt p i) p1okW (jStdMap (p1Pt p i) p1okW) :=
  Finset.prod_pos fun _ _ => p1os_omS2_pos _ p1okW_ne

include he in
theorem p1okFr_li (p : p1Conf3) : LinearIndependent ℝ (p1okFr hA G δ h0 hmono e p) := by
  have h : p1CxDet3 (p1Pt p)
      (fun k => p1EvKer hA G δ h0 hmono (p1okFr hA G δ h0 hmono e p k)) ≠ 0 := by
    rw [p1okFr_det]
    exact mul_ne_zero (pow_ne_zero _ fun h => by rw [h] at he; norm_num at he)
      (p1okFr_pos p).ne'
  exact LinearIndependent.of_comp (p1EvKer hA G δ h0 hmono).toLinearMap
    (p1os_linearIndependent _ h)

/-- `ray[p1okFr] = p1KerRay p` exactly for `e = 1`. -/
theorem p1okFr_ray (p : p1Conf3) :
    rayOfNeZero ℝ (wedge (p1okFr hA G δ h0 hmono e p) (p1_finrank_kerS hA G δ h0 hmono).symm)
        ((wedge_ne_zero_iff _).2 (p1okFr_li hA G δ h0 hmono e he p)) =
      p1KerRay hA G δ h0 hmono p ↔ 0 < e := by
  let b := basisOfLinearIndependentOfCardEqFinrank (p1okFr_li hA G δ h0 hmono e he p)
    ((Fintype.card_fin 6).trans (p1_finrank_kerS hA G δ h0 hmono).symm)
  have hb : ⇑b = p1okFr hA G δ h0 hmono e p := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have h := p1KerRay_eq_iff_cx hA G δ h0 hmono p b
  have h2 : 0 < p1CxDet3 (p1Pt p) (fun j => p1EvKer hA G δ h0 hmono (b j)) ↔ 0 < e := by
    rw [hb, p1okFr_det, mul_pos_iff_of_pos_right (p1okFr_pos p)]
    exact Odd.pow_pos_iff (by decide)
  rw [h2] at h
  rw [← h]
  have e1 : wedge b (p1_finrank_kerS hA G δ h0 hmono).symm =
      wedge (p1okFr hA G δ h0 hmono e p) (p1_finrank_kerS hA G δ h0 hmono).symm :=
    wedge_congr_fun hb _ _
  have e2 : rayOfNeZero ℝ (wedge b (p1_finrank_kerS hA G δ h0 hmono).symm)
      (wedge_basis_ne_zero' _ _) = rayOfNeZero ℝ (wedge (p1okFr hA G δ h0 hmono e p)
        (p1_finrank_kerS hA G δ h0 hmono).symm)
        ((wedge_ne_zero_iff _).2 (p1okFr_li hA G δ h0 hmono e he p)) := by
    rw [ray_eq_iff, e1]
  rw [e2]

end Sm

section Value

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)
  (e : ℝ) (he : e * e = 1) (p : p1Conf3)

set_option quotPrecheck false in
local notation "OT" => (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
local notation "HQ" => mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)
local notation "HS" => p1Mz_mem_smoothSet hA δ h0 hmono hr p
local notation "PZ" => p1okPt hA δ h0 hmono hr hrR d p (HQ) (HS)

/-- **At `(p, 0)` the operator `D_ξ` is the linearization of the section.** -/
theorem p1okDp_mz : p1okDp hA G δ h0 hmono hr hrR d hrS p (HQ) (HS) =
    (PZ).linZero OT (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p) := by
  obtain ⟨hzU, hzs, hP⟩ := p1Mz_lift hA δ h0 hmono hr p p (HQ) (PZ).toBase_z
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  refine Eq.trans ?_ (p1OrC_linAt hA G δ h0 hmono hr hrR d p hzU hzs hP v).symm
  exact DFunLike.congr_fun (p1okDD_zero hA G δ h0 hmono _ _ (p1okX0_mz hA δ h0 hmono hr p)) v.1

/-- The vectors `(ι_i w, 0)` of `ker D₀`. -/
def p1okKc (i : Fin 3) : LinearMap.ker (p1okDp hA G δ h0 hmono hr hrR d hrS p (HQ) (HS) :
    ↥(PZ).T →ₗ[ℝ] ↥(PZ).K) :=
  ⟨⟨p1okV hA δ h0 hmono (Pi.single i p1okW), p1okPt_T hA δ h0 hmono hr hrR d p (HQ) (HS) _⟩,
    Subtype.ext ((p1okDD_eq_zero_iff hA G δ h0 hmono _ _ _).2 rfl)⟩

/-- The complex structure of `ker D₀` for `e J_T`. -/
def p1okKJ : Module.End ℝ (LinearMap.ker (p1okDp hA G δ h0 hmono hr hrR d hrS p (HQ) (HS) :
    ↥(PZ).T →ₗ[ℝ] ↥(PZ).K)) := p1orcKerJ
  (JE := (p1okTe hA δ h0 hmono hr hrR d hrS p (HQ) (HS) e : ↥(PZ).T →ₗ[ℝ] ↥(PZ).T))
  (JF := (p1okKe hA δ h0 hmono hr hrR d p (HQ) (HS) e : ↥(PZ).K →ₗ[ℝ] ↥(PZ).K))
  (p1okDp hA G δ h0 hmono hr hrR d hrS p (HQ) (HS) : ↥(PZ).T →ₗ[ℝ] ↥(PZ).K)
  (p1okDp_Je hA G δ h0 hmono hr hrR d hrS p (HQ) (HS) e)

theorem p1okKJ_coe (v) : ((p1okKJ hA G δ h0 hmono hr hrR d hrS e p v).1.1 :
      (p1SmX hA δ h0 hmono) 0) =
    e • p1okJT hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d (HS))
      (p1okX0_eta hA δ h0 hmono hrS) p v.1.1 := rfl

theorem p1okKc_coe (i : Fin 3) : ((p1okKc hA G δ h0 hmono hr hrR d hrS p i).1.1 :
    (p1SmX hA δ h0 hmono) 0) = p1okV hA δ h0 hmono (Pi.single i p1okW) := rfl

theorem p1okMT_single (i : Fin 3) (w : E2) : p1okMT p (p1TriEquiv.symm (Pi.single i w)) =
    p1TriEquiv.symm (Pi.single i (p1ordM (p1Pt p i) w)) := by
  apply p1TriEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i'
  fin_cases i <;> fin_cases i' <;> simp [p1okMT, p1Tri_apply, p1TriEquiv]

theorem p1ok_idx (i : Fin 3) (a : Fin 2) : p1Idx.symm (finProdFinEquiv (i, a)) = ⟨i, a⟩ :=
  (Equiv.symm_apply_eq _).2 rfl

theorem p1okFr_coe (i : Fin 3) (a : Fin 2) :
    (p1okFr hA G δ h0 hmono e p (finProdFinEquiv (i, a))).1 =
      p1okV hA δ h0 hmono (Pi.single i (p1okU e p i a)) :=
  congrArg (fun z : (Σ _ : Fin 3, Fin 2) =>
    p1okV hA δ h0 hmono (Pi.single z.1 (p1okU e p z.1 z.2))) (p1ok_idx i a)

theorem p1okJT_V (i : Fin 3) (w : E2) :
    e • p1okJT hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d (HS))
      (p1okX0_eta hA δ h0 hmono hrS) p (p1okV hA δ h0 hmono (Pi.single i w)) =
    p1okV hA δ h0 hmono (Pi.single i (e • p1ordM (p1Pt p i) w)) := by
  refine Prod.ext ?_ ?_
  · refine (congrArg (e • ·) (p1okMT_single p i w)).trans ?_
    rw [← map_smul, ← Pi.single_smul]
    rfl
  · have h : p1okJH hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d (HS))
        (p1okX0_eta hA δ h0 hmono hrS (x := p1Mz hA δ h0 hmono hr p)) 0 = 0 := map_zero _
    change e • p1okJH hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d (HS))
        (p1okX0_eta hA δ h0 hmono hrS (x := p1Mz hA δ h0 hmono hr p)) 0 = 0
    rw [h, smul_zero]

theorem p1okKc_re (i : Fin 3) (a : Fin 2) :
    ((p1orcRe (p1okKJ hA G δ h0 hmono hr hrR d hrS e p) (p1okKc hA G δ h0 hmono hr hrR d hrS p)
        (finProdFinEquiv (i, a))).1.1 : (p1SmX hA δ h0 hmono) 0) =
      (p1okFr hA G δ h0 hmono e p (finProdFinEquiv (i, a))).1 := by
  refine Eq.trans ?_ (p1okFr_coe hA G δ h0 hmono e p i a).symm
  refine (congrArg (fun v => v.1.1) (p1orcRe_apply (p1okKJ hA G δ h0 hmono hr hrR d hrS e p)
    (p1okKc hA G δ h0 hmono hr hrR d hrS p) i a)).trans ?_
  revert a
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact p1okKc_coe hA G δ h0 hmono hr hrR d hrS p i
  · exact (p1okKJ_coe hA G δ h0 hmono hr hrR d hrS e p _).trans (p1okJT_V hA δ h0 hmono hr hrR d hrS e p i p1okW)

local notation "LK" => p1MzPt_linKer hA G δ h0 hmono hr hrR d p (HS)

/-- The frame `p1okFr` in `ker f'(p, 0)`. -/
def p1okFrL (k : Fin 6) : (p1OrC hA δ h0 hmono hr hrR d p).linKer
    (p1OrSec hA G δ h0 hmono hr hrR d) (PZ).z :=
  LinearEquiv.ofEq _ _ (LK).symm (p1okFr hA G δ h0 hmono e p k)

theorem p1okFrL_coe (k : Fin 6) : (p1okFrL hA G δ h0 hmono hr hrR d e p k).1 =
    (p1okFr hA G δ h0 hmono e p k).1 := rfl

include he in
theorem p1okFrL_li : LinearIndependent ℝ (p1okFrL hA G δ h0 hmono hr hrR d e p) :=
  LinearIndependent.of_comp (Submodule.subtype _)
    ((p1okFr_li hA G δ h0 hmono e he p).map' (p1KerS hA G δ h0 hmono).subtype
      (Submodule.ker_subtype _))

theorem p1okFrL_re (k : Fin (3 * 2)) : (p1okFrL hA G δ h0 hmono hr hrR d e p k).1 =
    ((PZ).T.subtypeL (p1orcRe (p1okKJ hA G δ h0 hmono hr hrR d hrS e p)
      (p1okKc hA G δ h0 hmono hr hrR d hrS p) k).1) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective k
  exact (p1okKc_re hA G δ h0 hmono hr hrR d hrS e p i a).symm

include he hδ in
theorem p1okKc_basis : P1orcBasis (p1okKJ hA G δ h0 hmono hr hrR d hrS e p)
    (p1okKc hA G δ h0 hmono hr hrR d hrS p) := by
  obtain ⟨-, hN, -⟩ := p1ok_tangentOr (PZ) OT (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
    (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p)
    (p1okCx hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS) e he)
    (p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS)) (p1okDp_mz hA G δ h0 hmono hr hrR d hδ hrS p)
  set E := kerEquivOfMap _ _ Subtype.val_injective hN with hE
  have h : (p1okFrL hA G δ h0 hmono hr hrR d e p : Fin (3 * 2) → _) =
      E ∘ p1orcRe (p1okKJ hA G δ h0 hmono hr hrR d hrS e p)
        (p1okKc hA G δ h0 hmono hr hrR d hrS p) :=
    funext fun k => Subtype.ext (p1okFrL_re hA G δ h0 hmono hr hrR d hrS e p k)
  have hli := p1okFrL_li hA G δ h0 hmono hr hrR d e he p
  refine ⟨LinearIndependent.of_comp E.toLinearMap (h ▸ hli), ?_⟩
  have h6 : finrank ℝ (p1KerS hA G δ h0 hmono) = 6 := p1_finrank_kerS hA G δ h0 hmono
  exact (h6.symm.trans (congrArg (fun N : Submodule ℝ ((p1SmX hA δ h0 hmono) 0) => finrank ℝ N)
    (LK).symm)).trans E.finrank_eq.symm

instance p1okLK_fd : FiniteDimensional ℝ ((p1OrC hA δ h0 hmono hr hrR d p).linKer
    (p1OrSec hA G δ h0 hmono hr hrR d) (PZ).z) :=
  (congrArg (fun N : Submodule ℝ ((p1SmX hA δ h0 hmono) 0) => FiniteDimensional ℝ N) (LK)).mpr
    (p1o2KerS_fd hA G δ h0 hmono)

theorem p1okFrL_card : 3 * 2 = finrank ℝ ((p1OrC hA δ h0 hmono hr hrR d p).linKer
    (p1OrSec hA G δ h0 hmono hr hrR d) (PZ).z) :=
  (p1_finrank_kerS hA G δ h0 hmono).symm.trans (congrArg
    (fun N : Submodule ℝ ((p1SmX hA δ h0 hmono) 0) => finrank ℝ N) (LK).symm)

set_option maxHeartbeats 2000000 in -- the chart point of the smooth chart is unfolded
/-- **The tangent orientation of the complex orientation at `(p, 0)`** is the ray of the frame
`p1okFr`. -/
theorem p1okCx_tangent :
    (PZ).tangentOr OT (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
        (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p)
        (p1okCx hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS) e he) =
      rayOfNeZero ℝ (wedge (p1okFrL hA G δ h0 hmono hr hrR d e p)
        (p1okFrL_card hA G δ h0 hmono hr hrR d p))
        ((wedge_ne_zero_iff _).2 (p1okFrL_li hA G δ h0 hmono hr hrR d e he p)) := by
  obtain ⟨hTs, hN, h1⟩ := p1ok_tangentOr (PZ) OT (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
    (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p)
    (p1okCx hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS) e he)
    (p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS))
    (p1okDp_mz hA G δ h0 hmono hr hrR d hδ hrS p)
  have h2 := p1ohOr_apply (PZ) OT (p1okTe_sq hA δ h0 hmono hr hrR d hrS p (HQ) (HS) e he)
    (p1okKe_sq hA δ h0 hmono hr hrR d p (HQ) (HS) e he)
    ⟨_, p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS),
      p1okDp_Je hA G δ h0 hmono hr hrR d hrS p (HQ) (HS) e⟩
    (p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS))
    (p1okDp_Je hA G δ h0 hmono hr hrR d hrS p (HQ) (HS) e)
  refine h1.trans ((congrArg _ h2).trans ?_)
  have : FiniteDimensional ℝ ((PZ).c.linKer (p1OrSec hA G δ h0 hmono hr hrR d) (PZ).z) :=
    p1okLK_fd hA G δ h0 hmono hr hrR d p
  exact p1ok_surjRay_det (p1okTe_sq hA δ h0 hmono hr hrR d hrS p (HQ) (HS) e he)
    (p1okKe_sq hA δ h0 hmono hr hrR d p (HQ) (HS) e he)
    ((PZ).isFredholm_of_mem_linSet OT _ (p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS)))
    (p1okDp_Je hA G δ h0 hmono hr hrR d hrS p (HQ) (HS) e) hTs (PZ).T.subtypeL
    Subtype.val_injective hN (p1okKc_basis hA G δ h0 hmono hr hrR d hδ hrS e he p)
    (p1okFrL_li hA G δ h0 hmono hr hrR d e he p)
    (p1okFrL_re hA G δ h0 hmono hr hrR d hrS e p) _

/-- **The complex orientation at `(p, 0)` is `p1OrMz p` exactly for `e = 1`**: an orientation `o`
at `(p, 0)` which reads in the chart `p1OrC p` as the complex orientation for `(e J_T, e J_K)` is
`p1OrMz p` iff `0 < e`. -/
theorem p1okCx_mz_iff
    (o : Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT (p1Mz hA δ h0 hmono hr p) (HS))
    (ho : toChartOr OT (HS) (p1OrC hA δ h0 hmono hr hrR d p)
      (p1OrC_isChart hA δ h0 hmono hr hrR d p) (HQ) o =
        p1okCx hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS) e he) :
    o = p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p ↔ 0 < e := by
  refine (p1OrMz_eq_iff hA G δ h0 hmono hr hrR d hδ hrS p o).trans ?_
  refine Iff.trans ?_ (p1okFr_ray hA G δ h0 hmono e he p)
  have h4 := (congrArg ((PZ).tangentOr OT (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
    (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p)) ho).trans
      (p1okCx_tangent hA G δ h0 hmono hr hrR d hδ hrS e he p)
  have h5 := h4.trans (p1ok_ray_ofEq (LK).symm
    (fun k => (p1okFrL_coe hA G δ h0 hmono hr hrR d e p k).symm)
    (p1_finrank_kerS hA G δ h0 hmono).symm (p1okFrL_card hA G δ h0 hmono hr hrR d p)
    ((wedge_ne_zero_iff _).2 (p1okFr_li hA G δ h0 hmono e he p)) _).symm
  exact ⟨fun h => (Module.Ray.map _).injective (h5.symm.trans h), fun h => h5.trans
    (congrArg _ h)⟩

/-- **The complex orientation at `(p, 0)` for `J_T = j ⊕ C_ξ⁻¹ j C_ξ`, `J_K ζ = j ∘ ζ`, is
`p1OrMz p`.** -/
theorem p1okCx_mz
    (o : Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT (p1Mz hA δ h0 hmono hr p) (HS))
    (ho : toChartOr OT (HS) (p1OrC hA δ h0 hmono hr hrR d p)
      (p1OrC_isChart hA δ h0 hmono hr hrR d p) (HQ) o =
        p1okCx hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS) 1 (one_mul 1)) :
    o = p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p :=
  (p1okCx_mz_iff hA G δ h0 hmono hr hrR d hδ hrS 1 (one_mul 1) p o ho).2 one_pos

/-- **For `J_K ζ = ζ ∘ j`** the operator `D_ξ` is complex linear for `J_T = -(j ⊕ C_ξ⁻¹ j C_ξ)`,
and the complex orientation at `(p, 0)` is not `p1OrMz p` (`dim_ℂ ker f'(p, 0) = 3`). -/
theorem p1okCx_mz_neg
    (o : Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT (p1Mz hA δ h0 hmono hr p) (HS))
    (ho : toChartOr OT (HS) (p1OrC hA δ h0 hmono hr hrR d p)
      (p1OrC_isChart hA δ h0 hmono hr hrR d p) (HQ) o =
        p1okCx hA G δ h0 hmono hr hrR d hδ hrS p (HQ) (HS) (-1) (by norm_num)) :
    o ≠ p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p := fun h => by
  have := (p1okCx_mz_iff hA G δ h0 hmono hr hrR d hδ hrS (-1) (by norm_num) p o ho).1 h
  norm_num at this

end Value

end GWMemoir
