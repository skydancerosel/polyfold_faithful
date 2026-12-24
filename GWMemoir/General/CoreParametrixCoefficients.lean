import GWMemoir.General.CoreParametrixDerivative
import GWMemoir.General.PatchForms

/-!
# The coefficients of the derivative of the Cauchy–Riemann section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.4: the derivative of
the Cauchy–Riemann section at a section `k` in the direction `v`, in the polar coordinates `(s, t)` of
a patch and a chart of `Q`, is
`A₀(q) v + A₁(q) (∂_s v, ∂_t v) + ∑_l (∂_s k, ∂_t k)_l A₂(q)_l v`,
where the coefficients are smooth functions of `q`: the parameter of the structure of the surface, the
coordinate and the value of `k`.

* `crReadD_eq`: the derivative of the reading, by the derivatives of the coefficients.
* `jetOf`: the derivative of a function from its derivatives in the polar coordinates.
* `crCoef`: the coefficients; `crCoefDom`: their domain; **`contDiffOn_crCoef`**.
* `mem_crCoefDom`: the points of the domain; **`formFun_crDer`**: the formula.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas _root_.GWMemoir.P1soHolChart LocalAddition

/-- The derivative of `ε ↦ R(g + εf)(α + εβ)` at `0`. -/
private lemma hasDerivAt_clm_family {E' G F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {R : E' → G →L[ℝ] F'} {R' : E' →L[ℝ] G →L[ℝ] F'} {g : E'} (hR : HasFDerivAt R R' g) (f : E')
    (α β : G) : HasDerivAt (fun ε : ℝ => R (g + ε • f) (α + ε • β)) (R' f α + R g β) 0 := by
  have e1 : g + (0 : ℝ) • f = g := by rw [zero_smul, add_zero]
  have e2 : α + (0 : ℝ) • β = α := by rw [zero_smul, add_zero]
  have h3 : HasDerivAt (fun ε : ℝ => g + ε • f) f 0 := by
    simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const f).const_add g
  have h4 : HasDerivAt (fun ε : ℝ => α + ε • β) β 0 := by
    simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const β).const_add α
  have h6 : HasDerivAt (fun ε : ℝ => R (g + ε • f)) (R' f) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [e1]; exact hR) h3
  have h5 := h6.clm_apply h4
  rwa [e1, e2] at h5

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. The derivative of the reading -/

section Formula

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {φ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph Q E}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {j : W → AlmostComplexStructure E2 X.S}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hφ : P1soHolChart X φ)
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

/-- The domain does not depend on the vector and on the derivative. -/
lemma crReadDom_congr {t : W × ℂ} {c c' : ℂ} {g : E} {T T' : ℂ →L[ℝ] E}
    (h : (t, c, g, T) ∈ crReadDom u J L φ ψ j) : (t, c', g, T') ∈ crReadDom u J L φ ψ j := h

include hu hφ hψ

/-- **The derivative of the reading**: its dependence on the derivative of `k` is affine. -/
theorem crReadD_eq {t : W × ℂ} {c : ℂ} {g : E} {T : ℂ →L[ℝ] E}
    (hs : (t, c, g, T) ∈ crReadDom u J L φ ψ j) (f : E) (S : ℂ →L[ℝ] E) :
    crReadD u J L φ ψ j (t, c, g, T) (f, S) =
      (fderiv ℝ (fun g => crFst J L ψ (mapAt u φ ψ t.2, g)) g f
          (fderiv ℝ (mapAt u φ ψ) t.2 (strRead φ (j t.1) (φ.symm t.2) c),
            T (strRead φ (j t.1) (φ.symm t.2) c)) +
        crFst J L ψ (mapAt u φ ψ t.2, g) (0, S (strRead φ (j t.1) (φ.symm t.2) c))) +
      (fderiv ℝ (fun g => crSnd J L ψ (mapAt u φ ψ t.2, g)) g f
          (fderiv ℝ (mapAt u φ ψ) t.2 (strRead φ (j t.1) (φ.symm t.2) (Complex.I * c)),
            T (strRead φ (j t.1) (φ.symm t.2) (Complex.I * c))) +
        crSnd J L ψ (mapAt u φ ψ t.2, g)
          (0, S (strRead φ (j t.1) (φ.symm t.2) (Complex.I * c)))) := by
  have hp := hs.2.2.2.2
  have h1 : DifferentiableAt ℝ (fun g => crFst J L ψ (mapAt u φ ψ t.2, g)) g :=
    (ContDiffAt.comp (g := crFst J L ψ) g (contDiffAt_crFst hψ hp)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun g => crSnd J L ψ (mapAt u φ ψ t.2, g)) g :=
    (ContDiffAt.comp (g := crSnd J L ψ) g (contDiffAt_crSnd hψ hp)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  set b₁ := strRead φ (j t.1) (φ.symm t.2) c with hb₁
  set b₂ := strRead φ (j t.1) (φ.symm t.2) (Complex.I * c) with hb₂
  set D := fderiv ℝ (mapAt u φ ψ) t.2 with hD
  have h3 := (hasDerivAt_clm_family h1.hasFDerivAt f (D b₁, T b₁) (0, S b₁)).add
    (hasDerivAt_clm_family h2.hasFDerivAt f (D b₂, T b₂) (0, S b₂))
  refine (hasDerivAt_crRead hu hφ hψ hs (f, S)).unique (h3.congr_of_eventuallyEq
    (Eventually.of_forall fun ε => ?_))
  have h4 : ∀ b : ℂ, ((D b, T b) : E × E) + ε • ((0 : E), S b) = (D b, (T + ε • S) b) := fun b => by
    ext <;> simp
  simp only [Pi.add_apply, h4]
  rfl

end Formula

/-! ## 2. The derivatives in the polar coordinates -/

section Jet

/-- **The linear map with the values `s`, `t` on `c`, `ic`**, for `c ≠ 0`. -/
def jetOf (c : ℂ) : E × E →L[ℝ] (ℂ →L[ℝ] E) :=
  (ContinuousLinearMap.smulRightL ℝ ℂ E
      (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c⁻¹))).comp (ContinuousLinearMap.fst ℝ E E) +
    (ContinuousLinearMap.smulRightL ℝ ℂ E
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ c⁻¹))).comp (ContinuousLinearMap.snd ℝ E E)

lemma jetOf_apply (c : ℂ) (p : E × E) (b : ℂ) :
    jetOf c p b = (c⁻¹ * b).re • p.1 + (c⁻¹ * b).im • p.2 := rfl

lemma jetOf_eq {c : ℂ} (hc : c ≠ 0) (T : ℂ →L[ℝ] E) : jetOf c (T c, T (Complex.I * c)) = T := by
  ext1 b
  rw [jetOf_apply, ← map_smul, ← map_smul, ← map_add]
  congr 1
  have h1 : c⁻¹ * b * c = b := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  conv_rhs => rw [← h1, ← Complex.re_add_im (c⁻¹ * b)]
  rw [Complex.real_smul, Complex.real_smul]
  ring

lemma contDiffAt_jetOf {c : ℂ} (hc : c ≠ 0) :
    ContDiffAt ℝ ∞ (jetOf : ℂ → E × E →L[ℝ] (ℂ →L[ℝ] E)) c := by
  have h1 : ContDiffAt ℝ ∞ (fun c : ℂ => ContinuousLinearMap.mul ℝ ℂ c⁻¹) c :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp c (contDiffAt_inv ℝ hc)
  have h2 : ∀ R : ℂ →L[ℝ] ℝ, ContDiffAt ℝ ∞ (fun c : ℂ => ContinuousLinearMap.smulRightL ℝ ℂ E
      (R.comp (ContinuousLinearMap.mul ℝ ℂ c⁻¹))) c := fun R =>
    (ContinuousLinearMap.smulRightL ℝ ℂ E).contDiff.contDiffAt.comp c
      (contDiffAt_const.clm_comp h1)
  exact ((h2 _).clm_comp contDiffAt_const).add ((h2 _).clm_comp contDiffAt_const)

/-- Pairs of smooth families of linear maps. -/
private lemma contDiffAt_clm_prod {Z A B C : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {f : Z → A →L[ℝ] B} {g : Z → A →L[ℝ] C} {z : Z}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun z => (f z).prod (g z)) z :=
  (ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := A) (F := B)
    (G := C)).toContinuousLinearEquiv.contDiff.contDiffAt.comp z (hf.prodMk hg)

end Jet

/-! ## 3. The coefficients -/

section Coefficients

variable (u) (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
  (φ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (j : W → AlmostComplexStructure E2 X.S)

/-- The factor `-2πz` of the polar coordinates. -/
def polFactor (z : ℂ) : ℂ := -2 * Real.pi * z

/-- The derivative of the reading at `q = (v, z, w)`, with the derivatives `T` of `k` in the polar
coordinates. -/
def crCoefAt (T : E × E) (q : W × ℂ × E) : E × (ℂ →L[ℝ] E) →L[ℝ] E :=
  crReadD u J L φ ψ j ((q.1, q.2.1), polFactor q.2.1, q.2.2, jetOf (polFactor q.2.1) T)

variable (E) in
/-- The space of the triples `(v, (∂_s v, ∂_t v), ((∂_s k, ∂_t k)_l v)_l)`. -/
abbrev CrJet : Type := E × (E × E) × (Fin (finrank ℝ (E × E)) → E)

/-- **The coefficients.** -/
def crCoef (q : W × ℂ × E) : CrJet E →L[ℝ] E :=
  (crCoefAt u J L φ ψ j 0 q).comp ((ContinuousLinearMap.fst ℝ E _).prod
      ((jetOf (polFactor q.2.1)).comp
        ((ContinuousLinearMap.fst ℝ (E × E) _).comp (ContinuousLinearMap.snd ℝ E _)))) +
    ∑ l, ((crCoefAt u J L φ ψ j (finBasis ℝ (E × E) l) q - crCoefAt u J L φ ψ j 0 q).comp
      (ContinuousLinearMap.inl ℝ E (ℂ →L[ℝ] E))).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ (E × E)) => E) l).comp
          ((ContinuousLinearMap.snd ℝ (E × E) _).comp (ContinuousLinearMap.snd ℝ E _)))

/-- The domain of the coefficients. -/
def crCoefDom : Set (W × ℂ × E) := interior {q | q.2.1 ≠ 0 ∧
  ((q.1, q.2.1), (0 : ℂ), q.2.2, (0 : ℂ →L[ℝ] E)) ∈ crReadDom u J L φ ψ j}

variable {u J L φ ψ j}

lemma polFactor_ne {z : ℂ} (hz : z ≠ 0) : polFactor z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hz

lemma isOpen_crCoefDom : IsOpen (crCoefDom u J L φ ψ j) := isOpen_interior

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hφ : P1soHolChart X φ)
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

include hu hφ hψ

lemma contDiffAt_crCoefAt (T : E × E) {q : W × ℂ × E} (hq : q ∈ crCoefDom u J L φ ψ j) :
    ContDiffAt ℝ ∞ (crCoefAt u J L φ ψ j T) q := by
  obtain ⟨h0, h1⟩ := interior_subset hq
  have h2 : ContDiffAt ℝ ∞ (fun q : W × ℂ × E => polFactor q.2.1) q := by
    unfold polFactor; fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun q : W × ℂ × E => jetOf (E := E) (polFactor q.2.1) T) q :=
    (ContDiffAt.comp (g := jetOf (E := E)) q (contDiffAt_jetOf (polFactor_ne h0)) h2).clm_apply
      contDiffAt_const
  have h4 : ContDiffAt ℝ ∞ (fun q : W × ℂ × E => (((q.1, q.2.1), polFactor q.2.1, q.2.2,
      jetOf (E := E) (polFactor q.2.1) T) : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E))) q :=
    (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd)).prodMk
      (h2.prodMk ((contDiffAt_snd.comp q contDiffAt_snd).prodMk h3))
  exact ContDiffAt.comp (g := crReadD u J L φ ψ j) q
    (contDiffAt_crReadD hu hφ hψ (crReadDom_congr h1)) h4

/-- **The coefficients are smooth.** -/
theorem contDiffOn_crCoef : ContDiffOn ℝ ∞ (crCoef u J L φ ψ j) (crCoefDom u J L φ ψ j) :=
  fun q hq => by
    refine ContDiffAt.contDiffWithinAt ?_
    have h0 : q.2.1 ≠ 0 := (interior_subset hq).1
    have h2 : ContDiffAt ℝ ∞ (fun q : W × ℂ × E => polFactor q.2.1) q := by
      unfold polFactor; fun_prop
    have h3 : ContDiffAt ℝ ∞ (fun q : W × ℂ × E => jetOf (E := E) (polFactor q.2.1)) q :=
      ContDiffAt.comp (g := jetOf (E := E)) q (contDiffAt_jetOf (polFactor_ne h0)) h2
    have h4 := fun T => contDiffAt_crCoefAt (J := J) (L := L) hu hφ hψ T hq
    refine ((h4 0).clm_comp (contDiffAt_clm_prod contDiffAt_const (h3.clm_comp contDiffAt_const))).add
      (ContDiffAt.sum fun l _ => ((((h4 _).sub (h4 0)).clm_comp contDiffAt_const).clm_comp
        contDiffAt_const))

/-- **The coefficients on the triples of the products.** -/
theorem crCoef_apply {q : W × ℂ × E}
    (hq : ((q.1, q.2.1), (0 : ℂ), q.2.2, (0 : ℂ →L[ℝ] E)) ∈ crReadDom u J L φ ψ j)
    (T : E × E) (f : E) (S : E × E) :
    crCoef u J L φ ψ j q (f, S, fun l => p1wiCo (E × E) l T • f) =
      crCoefAt u J L φ ψ j T q (f, jetOf (polFactor q.2.1) S) := by
  set c := polFactor q.2.1 with hc
  have hf := fun (T : E × E) (f : E) (S : ℂ →L[ℝ] E) => crReadD_eq hu hφ hψ
    (crReadDom_congr (c' := c) (T' := jetOf c T) hq) f S
  have hl : ∀ (D : E × E →L[ℝ] E) (α β : E), D (α, β) = D (α, 0) + D (0, β) := fun D α β => by
    rw [← map_add]; simp
  -- the derivative of `k` enters through a linear map
  obtain ⟨B, hB⟩ : ∃ B : E × E →L[ℝ] E, ∀ T (S : ℂ →L[ℝ] E),
      crCoefAt u J L φ ψ j T q (f, S) = crCoefAt u J L φ ψ j 0 q (f, S) + B T := by
    let ev : ℂ → E × E →L[ℝ] E := fun b =>
      (ContinuousLinearMap.apply ℝ E b).comp (jetOf (E := E) c)
    refine ⟨((fderiv ℝ (fun g => crFst J L ψ (mapAt u φ ψ q.2.1, g)) q.2.2 f).comp
        ((ContinuousLinearMap.inr ℝ E E).comp (ev (strRead φ (j q.1) (φ.symm q.2.1) c)))) +
      ((fderiv ℝ (fun g => crSnd J L ψ (mapAt u φ ψ q.2.1, g)) q.2.2 f).comp
        ((ContinuousLinearMap.inr ℝ E E).comp
          (ev (strRead φ (j q.1) (φ.symm q.2.1) (Complex.I * c))))), fun T S => ?_⟩
    have h1 := hf T f S
    have h0 := hf 0 f S
    rw [map_zero] at h0
    rw [hl (fderiv ℝ (fun g => crFst J L ψ (mapAt u φ ψ q.2.1, g)) q.2.2 f),
      hl (fderiv ℝ (fun g => crSnd J L ψ (mapAt u φ ψ q.2.1, g)) q.2.2 f)] at h1
    simp only [zero_apply] at h0
    unfold crCoefAt
    rw [map_zero]
    refine h1.trans (Eq.trans ?_ (congrArg (· + _) h0.symm))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ev,
      ContinuousLinearMap.apply_apply]
    abel
  have h1 : ∀ (l : Fin (finrank ℝ (E × E))) (r : ℝ),
      (crCoefAt u J L φ ψ j (finBasis ℝ (E × E) l) q - crCoefAt u J L φ ψ j 0 q) (r • f, 0) =
        r • B (finBasis ℝ (E × E) l) := fun l r => by
    have h2 : ((r • f, 0) : E × (ℂ →L[ℝ] E)) = r • (f, 0) := by ext <;> simp
    rw [h2, map_smul, sub_apply, hB, add_sub_cancel_left]
  have h3 : crCoef u J L φ ψ j q (f, S, fun l => p1wiCo (E × E) l T • f) =
      crCoefAt u J L φ ψ j 0 q (f, jetOf c S) + ∑ l,
        (crCoefAt u J L φ ψ j (finBasis ℝ (E × E) l) q - crCoefAt u J L φ ψ j 0 q)
          (p1wiCo (E × E) l T • f, 0) := by
    simp only [crCoef, add_apply, sum_apply]
    rfl
  rw [h3, hB T, Finset.sum_congr rfl fun l _ => h1 l _]
  congr 1
  conv_rhs => rw [← p1wiCo_sum T]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).symm

omit hu hφ in
/-- **The points of the domain of the coefficients.** -/
theorem mem_crCoefDom (hu : Continuous u) {q : W × ℂ × E} {y : X.S} (hy : y ∈ φ.source)
    (hz : q.2.1 = φ y) (h0 : φ y ≠ 0) (huy : u y ∈ ψ.source)
    (hj : ∀ᶠ v in 𝓝 q.1, SmoothJ j v ∧ ∀ y, IsUnit (deltaMap X (j v) y))
    (hk : (ψ (u y), q.2.2) ∈ crDom J L ψ) : q ∈ crCoefDom u J L φ ψ j := by
  refine mem_interior_iff_mem_nhds.2 ?_
  have hc2 : Tendsto (fun q : W × ℂ × E => q.2.1) (𝓝 q) (𝓝 (φ y)) := by
    rw [← hz]; exact (continuous_fst.comp continuous_snd).tendsto q
  have hs : Tendsto (fun q : W × ℂ × E => φ.symm q.2.1) (𝓝 q) (𝓝 y) := by
    have := φ.continuousAt_symm (φ.map_source hy)
    rw [ContinuousAt, φ.left_inv hy] at this
    exact this.comp hc2
  have hus : Tendsto (fun q : W × ℂ × E => u (φ.symm q.2.1)) (𝓝 q) (𝓝 (u y)) :=
    (hu.tendsto y).comp hs
  have h1 : Tendsto (fun q : W × ℂ × E => ((ψ (u (φ.symm q.2.1)), q.2.2) : E × E)) (𝓝 q)
      (𝓝 (ψ (u y), q.2.2)) :=
    ((ψ.continuousAt huy).tendsto.comp hus).prodMk_nhds
      ((continuous_snd.comp continuous_snd).tendsto q)
  filter_upwards [(continuous_fst.tendsto q).eventually hj, hc2.eventually_ne h0,
    hc2.eventually (φ.open_target.mem_nhds (φ.map_source hy)),
    hus.eventually (ψ.open_source.mem_nhds huy),
    h1.eventually ((isOpen_crDom hψ).mem_nhds hk)] with p a1 a2 a3 a4 a5
  exact ⟨a2, a1.1, a3, a4, a1.2 _, a5⟩

end Coefficients

/-! ## 4. The formula in the polar coordinates of a patch -/

section Patches

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {a : Patch E u}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {j : W → AlmostComplexStructure E2 X.S}

/-- **The derivative of the section, in the polar coordinates of a patch.** -/
theorem formFun_crDer (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {w : W} {y : X.S}
    (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) (hj : SmoothJ j w)
    (hunit : IsUnit (deltaMap X (j w) y)) {k v : Section E X}
    (hO : vecAt u k y ∈ transportUnits L J) (hk : a.DiffAt (secRead u a.ψ k) y)
    (hv : a.DiffAt (secRead u a.ψ v) y) :
    a.formFun (crDer u J L (j w) k v) y =
      crCoef u J L a.κ a.ψ j (w, a.κ y, secRead u a.ψ k y)
        (secRead u a.ψ v y, (a.dS (secRead u a.ψ v) y, a.dT (secRead u a.ψ v) y),
          fun l => p1wiCo (E × E) l (a.dS (secRead u a.ψ k) y, a.dT (secRead u a.ψ k) y) •
            secRead u a.ψ v y) := by
  have hc := polFactor_ne (Patch.ne_zero hy hyn)
  rw [crCoef_apply hu a.hol a.mem (q := (w, a.κ y, secRead u a.ψ k y))
    (mem_crReadDom hu a.mem hy (a.image y hy) hj hunit hO 0 0)]
  refine ((hasDerivAt_crDer_and_read hu a.hol a.mem hy hyn (a.image y hy) hj hunit hO hk hv).2
    (polFactor (a.κ y))).trans ?_
  have e : ∀ η : Section E X, jetRead u a.κ a.ψ η y = (secRead u a.ψ η y,
      jetOf (polFactor (a.κ y)) (a.dS (secRead u a.ψ η) y, a.dT (secRead u a.ψ η) y)) := fun η =>
    Prod.ext rfl (jetOf_eq hc (fderiv ℝ (fun z => secRead u a.ψ η (a.κ.symm z)) (a.κ y))).symm
  rw [e k, e v]
  rfl

end Patches

end GWMemoir.General
