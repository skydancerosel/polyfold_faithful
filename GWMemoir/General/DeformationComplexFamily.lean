import GWMemoir.General.DeformationFamily
import GWMemoir.General.DeformationReading

/-!
# The families `j(v) = (1 + a) j (1 + a)⁻¹`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.6 and Proposition 2.7, p. 16.

Let `t : E → Ω^{0,1}(S, j)` be complex linear, `E` finite-dimensional, `a = t(v)`.  Where `1 + a` is invertible,
`j(v) = (1 + a) j (1 + a)⁻¹` is a complex structure, and with `b = t(δ)`

  `Dj(v)δ = (b j - j(v) b)(1 + a)⁻¹`.

As `b` anticommutes with `j`, this gives `Dj(v)(iδ) = j(v) Dj(v)δ` for all `v`, the last assertion of
Proposition 2.7.

## Main results

* `cay J a = (1 + a) J (1 + a)⁻¹` in a ring; `cay_sq`, **`hasFDerivAt_cay`**, **`cay_complex`**,
  `cay_conj`.
* `famJ t v`: the complex structure `j(v)`; `readE_famJ`, **`smoothJ_famJ`**: the family is smooth;
  `KSfield_famJ`: its derivative; **`KSfield_famJ_I`**: `Dj(v)(iδ) = j(v) Dj(v)δ`; `isHolDiffeo_famJ`:
  symmetry.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir.General

/-! ## 1. The formula in a ring -/

section Ring

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {J a b : R}

/-- `(1 + a) J (1 + a)⁻¹`. -/
def cay (J a : R) : R := (1 + a) * J * Ring.inverse (1 + a)

lemma cay_zero (J : R) : cay J 0 = J := by
  rw [cay, add_zero, Ring.inverse_one, one_mul, mul_one]

lemma cay_sq (hJ : J * J = -1) (ha : IsUnit (1 + a)) : cay J a * cay J a = -1 := by
  have h1 := Ring.inverse_mul_cancel _ ha
  have h2 := Ring.mul_inverse_cancel _ ha
  calc cay J a * cay J a
      = (1 + a) * J * (Ring.inverse (1 + a) * (1 + a)) * J * Ring.inverse (1 + a) := by
        simp only [cay, mul_assoc]
    _ = (1 + a) * (J * J) * Ring.inverse (1 + a) := by rw [h1, mul_one]; simp only [mul_assoc]
    _ = -1 := by rw [hJ, mul_neg, mul_one, neg_mul, h2]

/-- The derivative of `v ↦ (1 + a(v)) J (1 + a(v))⁻¹` in the direction `b`. -/
def dcay (J a b : R) : R := (b * J - cay J a * b) * Ring.inverse (1 + a)

theorem hasFDerivAt_cay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] R)
    {v : E} (hv : IsUnit (1 + L v)) :
    ∃ D : E →L[ℝ] R, HasFDerivAt (fun v => cay J (L v)) D v ∧ ∀ δ, D δ = dcay J (L v) (L δ) := by
  obtain ⟨u, hu⟩ := hv
  have h1 : HasFDerivAt (fun v => 1 + L v) L v := L.hasFDerivAt.const_add 1
  have h2 : HasFDerivAt Ring.inverse _ (1 + L v) := hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have h3 := h2.comp v h1
  have h4 := (h1.mul_const' J).mul' h3
  refine ⟨_, h4, fun δ => ?_⟩
  have e : Ring.inverse (1 + L v) = (↑u⁻¹ : R) := by rw [← hu, Ring.inverse_unit]
  simp only [dcay, cay, e, comp_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    smul_eq_mul, op_smul_eq_mul]
  noncomm_ring

/-- **`Dj(v)(iδ) = j(v) Dj(v)δ`.** -/
theorem cay_complex (hJ : J * J = -1) (hb : b * J = -(J * b)) (ha : IsUnit (1 + a)) :
    dcay J a (J * b) = cay J a * dcay J a b := by
  have h1 := cay_sq hJ ha
  have h2 : J * b * J = b := by rw [mul_assoc, hb, mul_neg, ← mul_assoc, hJ]; simp
  have h3 : cay J a * (b * J - cay J a * b) = J * b * J - cay J a * (J * b) := by
    rw [mul_sub, ← mul_assoc (cay J a) (cay J a), h1, h2, hb]; noncomm_ring
  rw [dcay, dcay, ← mul_assoc (cay J a) (b * J - _), h3]

lemma dcay_zero (hb : b * J = -(J * b)) : dcay J 0 b = -(2 : ℝ) • (J * b) := by
  rw [dcay, cay_zero, add_zero, Ring.inverse_one, mul_one, hb, neg_smul, two_smul]
  abel

lemma contDiffAt_cay {n : WithTop ℕ∞} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : W → R} {p : W} (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p)
    (hp : IsUnit (1 + g p)) : ContDiffAt ℝ n (fun p => cay (f p) (g p)) p := by
  obtain ⟨u, hu⟩ := hp
  have h1 : ContDiffAt ℝ n (fun p => 1 + g p) p := contDiffAt_const.add hg
  have h2 : ContDiffAt ℝ n (fun p => Ring.inverse (1 + g p)) p :=
    ContDiffAt.fun_comp (g := Ring.inverse) p (hu ▸ contDiffAt_ringInverse ℝ u) h1
  exact (h1.mul hf).mul h2

end Ring

section Conj

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P : F →L[ℝ] F'} {Q : F' →L[ℝ] F}

/-- Units and conjugation. -/
lemma isUnit_conj (h1 : P.comp Q = ContinuousLinearMap.id ℝ F')
    (h2 : Q.comp P = ContinuousLinearMap.id ℝ F) {u : F →L[ℝ] F} (hu : IsUnit u) :
    IsUnit (P.comp (u.comp Q)) := by
  obtain ⟨u, rfl⟩ := hu
  have a1 : ∀ w, P (Q w) = w := fun w => congrArg (fun L : F' →L[ℝ] F' => L w) h1
  have a2 : ∀ w, Q (P w) = w := fun w => congrArg (fun L : F →L[ℝ] F => L w) h2
  have b1 : ∀ w, u.1 (u.inv w) = w := fun w => congrArg (fun L : F →L[ℝ] F => L w) u.val_inv
  have b2 : ∀ w, u.inv (u.1 w) = w := fun w => congrArg (fun L : F →L[ℝ] F => L w) u.inv_val
  exact ⟨⟨P.comp (u.1.comp Q), P.comp (u.inv.comp Q),
    ContinuousLinearMap.ext fun w => (by
      change P (u.1 (Q (P (u.inv (Q w))))) = w
      rw [a2, b1, a1]),
    ContinuousLinearMap.ext fun w => (by
      change P (u.inv (Q (P (u.1 (Q w))))) = w
      rw [a2, b2, a1])⟩, rfl⟩

lemma conj_add (a b : F →L[ℝ] F) :
    P.comp ((a + b).comp Q) = P.comp (a.comp Q) + P.comp (b.comp Q) := by
  ext1 w; exact map_add P _ _

lemma conj_mul (h2 : Q.comp P = ContinuousLinearMap.id ℝ F) (a b : F →L[ℝ] F) :
    P.comp ((a * b).comp Q) = P.comp (a.comp Q) * P.comp (b.comp Q) := by
  ext1 w
  change P (a (b (Q w))) = P (a (Q (P (b (Q w)))))
  rw [show Q (P (b (Q w))) = b (Q w) from congrArg (fun L : F →L[ℝ] F => L _) h2]

lemma conj_one_add (h1 : P.comp Q = ContinuousLinearMap.id ℝ F') (a : F →L[ℝ] F) :
    P.comp ((1 + a).comp Q) = 1 + P.comp (a.comp Q) := by
  rw [conj_add]; congr 1

/-- **Conjugation of the formula.** -/
theorem cay_conj (h1 : P.comp Q = ContinuousLinearMap.id ℝ F')
    (h2 : Q.comp P = ContinuousLinearMap.id ℝ F) (J a : F →L[ℝ] F) (ha : IsUnit (1 + a)) :
    P.comp ((cay J a).comp Q) = cay (P.comp (J.comp Q)) (P.comp (a.comp Q)) := by
  have hu := isUnit_conj h1 h2 ha
  rw [conj_one_add h1] at hu
  have h3 : P.comp ((Ring.inverse (1 + a)).comp Q) = Ring.inverse (1 + P.comp (a.comp Q)) := by
    have h4 : (1 + P.comp (a.comp Q)) * P.comp ((Ring.inverse (1 + a)).comp Q) = 1 := by
      rw [← conj_one_add h1, ← conj_mul h2, Ring.mul_inverse_cancel _ ha]
      exact h1
    calc _ = Ring.inverse (1 + P.comp (a.comp Q)) * ((1 + P.comp (a.comp Q)) *
          P.comp ((Ring.inverse (1 + a)).comp Q)) := by
            rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
      _ = _ := by rw [h4, mul_one]
  rw [cay, conj_mul h2, conj_mul h2, h3, conj_one_add h1, cay]

end Conj

attribute [irreducible] cay

/-! ## 2. The family -/

section Family

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  {j₀ : AlmostComplexStructure E2 M}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (t : E →ₗ[ℂ] Omega01 j₀)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma linear_real_smul (r : ℝ) (v : E) (x : M) : (t (r • v)).val x = r • (t v).val x := by
  have h : t (r • v) = (r : ℂ) • t v := by
    rw [← map_smul]; congr 1
  ext1 w
  rw [h, Omega01.smul_apply]; simp

/-- `v ↦ t(v)(x)`. -/
def evalL (x : M) : E →L[ℝ] (E2 →L[ℝ] E2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (t v).val x
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun r v => linear_real_smul t r v x }

lemma evalL_apply (x : M) (v : E) : evalL t x v = (t v).val x := rfl

/-- `v ↦ t(v)`, read at a point of a chart. -/
def readL (φ : OpenPartialHomeomorph M F) (z : F) : E →L[ℝ] (F →L[ℝ] F) :=
  ((ContinuousLinearMap.compL ℝ F E2 F (dc φ (φ.symm z))).comp
    ((ContinuousLinearMap.compL ℝ F E2 E2).flip (dci φ (φ.symm z)))).comp (evalL t (φ.symm z))

lemma readL_apply (φ : OpenPartialHomeomorph M F) (z : F) (v : E) :
    readL t φ z v = readE φ (t v).val z := rfl

/-- The readings of `t(v)` are smooth in `(v, z)`. -/
lemma contDiffAt_readL {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ) {z : F}
    (hz : z ∈ φ.target) (v : E) :
    ContDiffAt ℝ ∞ (fun p : E × F => readL t φ p.2 p.1) (v, z) := by
  let B := Module.finBasis ℝ E
  have h1 : (fun p : E × F => readL t φ p.2 p.1) = fun p : E × F =>
      ∑ i, (LinearMap.toContinuousLinearMap (B.coord i) p.1) • readE φ (t (B i)).val p.2 := by
    funext p
    conv_lhs => rw [← B.sum_repr p.1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (readL t φ p.2).map_smul _ _
  rw [h1]
  refine ContDiffAt.sum fun i _ => ?_
  refine ((LinearMap.toContinuousLinearMap (B.coord i)).contDiff.contDiffAt.comp (v, z)
    contDiffAt_fst).smul ?_
  exact ContDiffAt.comp (v, z) (g := readE φ (t (B i)).val) (f := Prod.snd)
    (((t (B i)).smooth.contDiffOn hφ).contDiffAt (φ.open_target.mem_nhds hz)) contDiffAt_snd

/-- `1 + t(v)` is invertible at all points. -/
def Good (v : E) : Prop := ∀ x, IsUnit (1 + (t v).val x)

lemma good_zero : Good t (0 : E) := fun x => by
  rw [map_zero]
  exact (add_zero (1 : E2 →L[ℝ] E2)).symm ▸ isUnit_one

lemma J_mul_J (x : M) : (j₀.J x * j₀.J x : E2 →L[ℝ] E2) = -1 := j₀.sq x

lemma smoothField_cay {v : E} (hv : Good t v) :
    SmoothField fun x => cay (j₀.J x) ((t v).val x) := by
  refine smoothField_of_read (F := E2) fun x => ⟨chartAt E2 x, smoothChart_chartAt x,
    mem_chart_source E2 x, ?_⟩
  set φ := chartAt E2 x
  have hφ : SmoothChart φ := smoothChart_chartAt x
  have hx : x ∈ φ.source := mem_chart_source E2 x
  have e : readE φ (fun x => cay (j₀.J x) ((t v).val x)) =ᶠ[𝓝 (φ x)]
      fun z => cay (readE φ j₀.J z) (readE φ (t v).val z) := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
    exact cay_conj (hφ.dc_comp_dci (φ.map_target hz)) (hφ.dci_comp_dc (φ.map_target hz)) _ _ (hv _)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  refine contDiffAt_cay ((smoothField_J j₀).read hφ hx) ((t v).smooth.read hφ hx) ?_
  have := isUnit_conj (hφ.dc_comp_dci hx) (hφ.dci_comp_dc hx) (hv x)
  rw [conj_one_add (hφ.dc_comp_dci hx)] at this
  rw [readE, φ.left_inv hx]
  exact this

open Classical in
/-- **`j(v) = (1 + t(v)) j (1 + t(v))⁻¹`** where this is defined, and `j` elsewhere. -/
def famJ (v : E) : AlmostComplexStructure E2 M :=
  if hv : Good t v then
    { J := fun x => cay (j₀.J x) ((t v).val x)
      sq := fun x => cay_sq (J_mul_J x) (hv x)
      smooth := smoothField_cay t hv }
  else j₀

variable {t} in
lemma famJ_J {v : E} (hv : Good t v) (x : M) :
    (famJ t v).J x = cay (j₀.J x) ((t v).val x) := by rw [famJ, dif_pos hv]

lemma acs_ext {j j' : AlmostComplexStructure E2 M} (h : ∀ x, j.J x = j'.J x) : j = j' := by
  obtain ⟨J, _, _⟩ := j
  obtain ⟨J', _, _⟩ := j'
  obtain rfl : J = J' := funext h
  rfl

lemma famJ_eq_of_zero {v : E} {x : M} (h : (t v).val x = 0) : (famJ t v).J x = j₀.J x := by
  by_cases hv : Good t v
  · rw [famJ_J hv, h, cay_zero]
  · rw [famJ, dif_neg hv]

lemma famJ_zero : famJ t (0 : E) = j₀ := acs_ext fun x =>
  famJ_eq_of_zero t (by rw [map_zero]; rfl)

/-- The family in a chart. -/
def famK (φ : OpenPartialHomeomorph M F) (p : E × F) : F →L[ℝ] F :=
  cay (readE φ j₀.J p.2) (readL t φ p.2 p.1)

variable {t} in
lemma readE_famJ {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ) {v : E} (hv : Good t v)
    {z : F} (hz : z ∈ φ.target) : readE φ (famJ t v).J z = famK t φ (v, z) := by
  rw [readE, famJ_J hv]
  exact cay_conj (hφ.dc_comp_dci (φ.map_target hz)) (hφ.dci_comp_dc (φ.map_target hz)) _ _ (hv _)

variable {t} in
lemma isUnit_readL {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ) {v : E} (hv : Good t v)
    {z : F} (hz : z ∈ φ.target) : IsUnit (1 + readL t φ z v) := by
  have := isUnit_conj (hφ.dc_comp_dci (φ.map_target hz)) (hφ.dci_comp_dc (φ.map_target hz))
    (hv (φ.symm z))
  rwa [conj_one_add (hφ.dc_comp_dci (φ.map_target hz))] at this

variable {t} in
/-- **The family is smooth in `(v, z)`**, in every chart. -/
lemma contDiffAt_famK [CompleteSpace F] {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ)
    {v : E} (hv : Good t v) {z : F} (hz : z ∈ φ.target) : ContDiffAt ℝ ∞ (famK t φ) (v, z) := by
  refine contDiffAt_cay ?_ (contDiffAt_readL t hφ hz v) (isUnit_readL hφ hv hz)
  exact ContDiffAt.comp (v, z) (g := readE φ j₀.J) (f := Prod.snd)
    (((smoothField_J j₀).contDiffOn hφ).contDiffAt (φ.open_target.mem_nhds hz)) contDiffAt_snd

variable {t} in
/-- **The family is smooth** near every `v` with a neighbourhood on which `1 + t` is invertible. -/
theorem smoothJ_famJ {v : E} (hv : ∀ᶠ v' in 𝓝 v, Good t v') : SmoothJ (famJ t) v := by
  intro x₀
  set φ := chartAt E2 x₀ with hφd
  have hφ : SmoothChart φ := smoothChart_chartAt x₀
  have hx : x₀ ∈ φ.source := mem_chart_source E2 x₀
  have h1 := contDiffAt_famK (t := t) hφ hv.self_of_nhds (φ.map_source hx)
  have h2 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E × E2) ∞
      (fun p : E × M => (p.1, φ p.2)) (v, x₀) :=
    contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (v, x₀) (hφ.smooth x₀ hx) contMDiffAt_snd)
  refine (ContMDiffAt.comp (v, x₀) (g := famK t φ) h1.contMDiffAt h2).congr_of_eventuallyEq ?_
  rw [nhds_prod_eq]
  filter_upwards [hv.prod_mk (φ.open_source.mem_nhds hx)] with p hp
  rw [inTC_eq_readE _ hp.2]
  exact readE_famJ hφ hp.1 (φ.map_source hp.2)

variable {t} in
/-- **The derivative of the family.** -/
theorem KSfield_famJ {v : E} (hv : ∀ᶠ v' in 𝓝 v, Good t v') (δ : E) (x : M) :
    (KSfield (famJ t) (smoothJ_famJ hv) δ).val x =
      dcay (j₀.J x) ((t v).val x) ((t δ).val x) := by
  rw [KSfield_apply]
  obtain ⟨D, hD, hDδ⟩ := hasFDerivAt_cay (J := j₀.J x) (evalL t x) (v := v) (hv.self_of_nhds x)
  have e : (fun v => (famJ t v).J x) =ᶠ[𝓝 v] fun v => cay (j₀.J x) (evalL t x v) := by
    filter_upwards [hv] with v' hv' using famJ_J hv' x
  rw [(hD.congr_of_eventuallyEq e).fderiv, hDδ]; rfl

variable {t} in
/-- The derivative of the family in a chart. -/
theorem readE_KSfield_famJ [CompleteSpace F] {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ)
    {v : E} (hv : ∀ᶠ v' in 𝓝 v, Good t v') (δ : E) {z : F} (hz : z ∈ φ.target) :
    readE φ (KSfield (famJ t) (smoothJ_famJ hv) δ).val z = fderiv ℝ (famK t φ) (v, z) (δ, 0) := by
  have hx := φ.map_target hz
  let R : (E2 →L[ℝ] E2) →L[ℝ] (F →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ F E2 F (dc φ (φ.symm z))).comp
      ((ContinuousLinearMap.compL ℝ F E2 E2).flip (dci φ (φ.symm z)))
  have h1 : HasFDerivAt (fun v => (famJ t v).J (φ.symm z))
      (fderiv ℝ (fun v => (famJ t v).J (φ.symm z)) v) v :=
    ((SmoothFamilyAt.contDiffAt (smoothJ_famJ hv) _).differentiableAt (by simp)).hasFDerivAt
  have h2 := R.hasFDerivAt.comp v h1
  have h3 := ((contDiffAt_famK (t := t) hφ hv.self_of_nhds hz).differentiableAt
    (by simp)).hasFDerivAt.comp v (f := fun v : E => (v, z))
      ((hasFDerivAt_id v).prodMk (hasFDerivAt_const z v))
  have e : (R ∘ fun v => (famJ t v).J (φ.symm z)) =ᶠ[𝓝 v] (famK t φ ∘ fun v => (v, z)) := by
    filter_upwards [hv] with v' hv' using readE_famJ hφ hv' hz
  have h4 := (h2.congr_of_eventuallyEq e.symm).unique h3
  have h5 := congrArg (fun L : E →L[ℝ] (F →L[ℝ] F) => L δ) h4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, _root_.zero_apply] at h5
  exact h5

variable {t} in
/-- **`Dj(v)(iδ) = j(v) Dj(v)δ`** (Proposition 2.7). -/
theorem KSfield_famJ_I {v : E} (hv : ∀ᶠ v' in 𝓝 v, Good t v') (δ : E) :
    KSfield (famJ t) (smoothJ_famJ hv) (I • δ) = I • KSfield (famJ t) (smoothJ_famJ hv) δ := by
  refine Omega01.ext fun x w => ?_
  rw [Omega01.I_smul_apply, KSfield_famJ hv, KSfield_famJ hv, famJ_J hv.self_of_nhds]
  have h1 : (t (I • δ)).val x = j₀.J x * (t δ).val x := by
    ext1 w; rw [map_smul, Omega01.I_smul_apply]; rfl
  have h2 : (t δ).val x * j₀.J x = -(j₀.J x * (t δ).val x) :=
    ContinuousLinearMap.ext fun w => (t δ).anti x w
  rw [h1, cay_complex (J_mul_J x) h2 (hv.self_of_nhds x)]
  rfl

/-- The derivative at `v = 0`. -/
lemma KSfield_famJ_zero (h0 : ∀ᶠ v' in 𝓝 (0 : E), Good t v') (δ : E) (x : M) :
    (KSfield (famJ t) (smoothJ_famJ h0) δ).val x = ((-(2 * I) : ℂ) • t δ).val x := by
  have h2 : (t δ).val x * j₀.J x = -(j₀.J x * (t δ).val x) :=
    ContinuousLinearMap.ext fun w => (t δ).anti x w
  rw [KSfield_famJ h0]
  have : (t 0).val x = 0 := by rw [map_zero]; rfl
  rw [this, dcay_zero h2]
  ext1 w
  rw [Omega01.smul_apply]
  simp

/-- **Symmetry**: if `t(τ v) = Tg t(v) Tg⁻¹`, then `g : (S, j(v)) → (S, j(τ v))` is holomorphic. -/
theorem isHolDiffeo_famJ {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞} (hg : IsHolDiffeo g j₀ j₀)
    {v v' : E} (ht : t v' = Omega01.push hg (t v)) (hv : Good t v) (hv' : Good t v') :
    IsHolDiffeo g (famJ t v) (famJ t v') := by
  intro p
  change (dg g p).comp ((famJ t v).J p) = ((famJ t v').J (g p)).comp (dg g p)
  have h1 : (dg g p).comp (dg g.symm (g p)) = ContinuousLinearMap.id ℝ E2 :=
    ContinuousLinearMap.ext fun w => by
      have := dg_dg_symm g (g p) w
      rwa [g.symm_apply_apply] at this
  have h2 : (dg g.symm (g p)).comp (dg g p) = ContinuousLinearMap.id ℝ E2 :=
    ContinuousLinearMap.ext fun w => dg_symm_dg g p w
  have h3 := cay_conj h1 h2 (j₀.J p) ((t v).val p) (hv p)
  have h4 : (dg g p).comp ((j₀.J p).comp (dg g.symm (g p))) = j₀.J (g p) :=
    ContinuousLinearMap.ext fun w => by
      change dg g p (j₀.J p (dg g.symm (g p) w)) = _
      rw [hg.apply]
      exact congrArg _ (congrArg (fun L : E2 →L[ℝ] E2 => L w) h1)
  have h5 : (dg g p).comp (((t v).val p).comp (dg g.symm (g p))) = (t v').val (g p) :=
    ContinuousLinearMap.ext fun w => by
      rw [ht, Omega01.push_apply, g.symm_apply_apply]; rfl
  rw [h4, h5, ← famJ_J hv, ← famJ_J hv'] at h3
  rw [← h3]
  ext1 w
  change dg g p ((famJ t v).J p w) = dg g p ((famJ t v).J p (dg g.symm (g p) (dg g p w)))
  rw [dg_symm_dg]

end Family

end GWMemoir.General
