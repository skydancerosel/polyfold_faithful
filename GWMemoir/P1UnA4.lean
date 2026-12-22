import GWMemoir.P1UnA1
import GWMemoir.P1UnA2
import GWMemoir.P1UnA3
import Mathlib.RingTheory.Complex

/-!
# The Dirichlet integral on a surface with holomorphic charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.2 (p. 3): the
surface `S` with its almost complex structure `j`.

The integral `∫ (f_x g_x + f_y g_y) dx dy` does not change under a holomorphic change of
coordinates.  So the holomorphic charts and a partition of unity give the Dirichlet form
`D(f, g) = ∫_S df ∧ *dg` of smooth functions on `S`, without a choice of a metric.

* `p1uaG`: `f_x g_x + f_y g_y`; `p1ua_cov`: the change of variables under a holomorphic map.
* `p1uaI X φ w f g`: the Dirichlet integral with a weight `w` in the chart `φ`;
  **`p1ua_I_eq`**: it is the same in two holomorphic charts, if the weight vanishes off an open set
  in both domains.
* `P1uaAt X`: a finite atlas of holomorphic charts with a partition of unity; `p1ua_exists_at`.
* `P1uaV X`: the smooth functions; `P1uaAt.D`: the Dirichlet form;
  **`P1uaAt.D_local`**: `D(f, g)` in one chart, if `g` has its support there;
  **`P1uaAt.D_ge`**: `∫_Q |∇f|² ≤ D(f, f)` for a compact set `Q` in a chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Complex (I)

noncomputable section

namespace GWMemoir

/-! ## 1. The change of variables -/

/-- The determinant of the multiplication by `a`. -/
lemma p1ua_det (a : ℂ) : (a • (1 : ℂ →L[ℝ] ℂ)).det = Complex.normSq a := by
  rw [← Algebra.norm_complex_apply]
  exact (Algebra.norm_apply ℝ a).symm

/-- **The change of variables under an injective holomorphic map.** -/
theorem p1ua_cov {τ : ℂ → ℂ} {A : Set ℂ} (hA : MeasurableSet A)
    (hτ : ∀ z ∈ A, DifferentiableAt ℂ τ z) (hi : InjOn τ A) (F : ℂ → ℝ) :
    ∫ w in τ '' A, F w = ∫ z in A, Complex.normSq (deriv τ z) * F (τ z) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hA
    (fun z hz => (hτ z hz).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun hA fun z _ => ?_
  rw [p1ua_det, abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul]

/-- `f_x g_x + f_y g_y` at `z`. -/
def p1uaG (f g : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z I * fderiv ℝ g z I

lemma p1ua_G_self (f : ℂ → ℝ) (z : ℂ) : p1uaG f f z = p1uaE f z := by
  rw [p1uaG, p1uaE]; ring

lemma p1ua_G_comm (f g : ℂ → ℝ) (z : ℂ) : p1uaG f g z = p1uaG g f z := by
  rw [p1uaG, p1uaG]; ring

lemma p1ua_G_self_nonneg (f : ℂ → ℝ) (z : ℂ) : 0 ≤ p1uaG f f z := by
  rw [p1ua_G_self, p1uaE]; positivity

/-- The behaviour under a holomorphic map. -/
lemma p1ua_G_comp {τ : ℂ → ℂ} {f g : ℂ → ℝ} {z : ℂ} (hτ : DifferentiableAt ℂ τ z)
    (hf : DifferentiableAt ℝ f (τ z)) (hg : DifferentiableAt ℝ g (τ z)) :
    p1uaG (fun w => f (τ w)) (fun w => g (τ w)) z =
      Complex.normSq (deriv τ z) * p1uaG f g (τ z) := by
  have h1 := hτ.hasDerivAt.complexToReal_fderiv
  set a := deriv τ z with ha
  have key : ∀ h : ℂ → ℝ, DifferentiableAt ℝ h (τ z) →
      fderiv ℝ (fun w => h (τ w)) z 1 = a.re * fderiv ℝ h (τ z) 1 + a.im * fderiv ℝ h (τ z) I ∧
      fderiv ℝ (fun w => h (τ w)) z I = -a.im * fderiv ℝ h (τ z) 1 + a.re * fderiv ℝ h (τ z) I := by
    intro h hh
    have h2 := (hh.hasFDerivAt.comp z h1).fderiv
    rw [show (fun w => h (τ w)) = h ∘ τ from rfl, h2]
    have e1 : a * 1 = a.re • (1 : ℂ) + a.im • I := by
      apply Complex.ext <;> simp
    have e2 : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
      apply Complex.ext <;> simp
    constructor
    · change fderiv ℝ h (τ z) (a * 1) = _
      rw [e1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    · change fderiv ℝ h (τ z) (a * I) = _
      rw [e2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨f1, f2⟩ := key f hf
  obtain ⟨g1, g2⟩ := key g hg
  rw [p1uaG, f1, f2, g1, g2, p1uaG, Complex.normSq_apply]
  ring

/-! ## 2. The Dirichlet integral in a chart -/

variable {m : ℕ} {X : NodalSurface m}

/-- The function `f` read in the chart `φ`. -/
def p1uaRd (φ : OpenPartialHomeomorph X.S ℂ) (f : X.S → ℝ) (z : ℂ) : ℝ := f (φ.symm z)

/-- `f` is smooth near `x`. -/
abbrev P1uaSm (X : NodalSurface m) (f : X.S → ℝ) (x : X.S) : Prop :=
  ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f x

lemma p1ua_rd_smooth {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {f : X.S → ℝ}
    {z : ℂ} (hz : z ∈ φ.target) (hf : P1uaSm X f (φ.symm z)) :
    ContDiffAt ℝ ∞ (p1uaRd φ f) z :=
  (ContMDiffAt.comp z hf (hφ.smooth_symm z hz)).contDiffAt

lemma p1ua_rd_diff {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {f : X.S → ℝ}
    {z : ℂ} (hz : z ∈ φ.target) (hf : P1uaSm X f (φ.symm z)) :
    DifferentiableAt ℝ (p1uaRd φ f) z :=
  (p1ua_rd_smooth hφ hz hf).differentiableAt (by simp)

/-- The points of the chart over a set. -/
def p1uaOv (φ : OpenPartialHomeomorph X.S ℂ) (O : Set X.S) : Set ℂ := φ.target ∩ φ.symm ⁻¹' O

lemma p1ua_ov_open (φ : OpenPartialHomeomorph X.S ℂ) {O : Set X.S} (hO : IsOpen O) :
    IsOpen (p1uaOv φ O) := φ.symm.isOpen_inter_preimage hO

section Trans

variable {φ ψ : OpenPartialHomeomorph X.S ℂ} {O : Set X.S}

/-- The transition maps the points over `O` in one chart onto those in the other one. -/
lemma p1ua_trans_image (hφO : O ⊆ φ.source) (hψO : O ⊆ ψ.source) :
    (fun w => ψ (φ.symm w)) '' p1uaOv φ O = p1uaOv ψ O := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hzO⟩, rfl⟩
    exact ⟨ψ.map_source (hψO hzO), by rw [mem_preimage, ψ.left_inv (hψO hzO)]; exact hzO⟩
  · rintro ⟨hw, hwO⟩
    refine ⟨φ (ψ.symm w), ⟨φ.map_source (hφO hwO), ?_⟩, ?_⟩
    · rw [mem_preimage, φ.left_inv (hφO hwO)]; exact hwO
    · simp only [φ.left_inv (hφO hwO), ψ.right_inv hw]

lemma p1ua_trans_inj (hψO : O ⊆ ψ.source) :
    InjOn (fun w => ψ (φ.symm w)) (p1uaOv φ O) := by
  rintro z ⟨hz, hzO⟩ w ⟨hw, hwO⟩ h
  exact φ.symm.injOn hz hw (ψ.injOn (hψO hzO) (hψO hwO) h)

/-- The integral over the points of an open set in two charts. -/
lemma p1ua_trans_integral (hφ : P1soHolChart X φ) (hψ : P1soHolChart X ψ) (hO : MeasurableSet
      (p1uaOv φ O)) (hφO : O ⊆ φ.source) (hψO : O ⊆ ψ.source) (F : ℂ → ℝ) :
    ∫ w in p1uaOv ψ O, F w = ∫ z in p1uaOv φ O,
      Complex.normSq (deriv (fun w => ψ (φ.symm w)) z) * F (ψ (φ.symm z)) := by
  rw [← p1ua_trans_image hφO hψO]
  exact p1ua_cov hO (fun z hz => p1ua_trans_differentiableAt hφ hψ hz.1 (hψO hz.2))
    (p1ua_trans_inj hψO) F

end Trans

/-- The Dirichlet integral of `f` and `g` with the weight `w` in the chart `φ`. -/
def p1uaI (φ : OpenPartialHomeomorph X.S ℂ) (w : X.S → ℝ) (f g : X.S → ℝ) : ℝ :=
  ∫ z in φ.target, w (φ.symm z) * p1uaG (p1uaRd φ f) (p1uaRd φ g) z

lemma p1ua_I_restrict (φ : OpenPartialHomeomorph X.S ℂ) {w f g : X.S → ℝ} {O : Set X.S}
    (hw : ∀ x ∉ O, w x = 0) :
    p1uaI φ w f g = ∫ z in p1uaOv φ O, w (φ.symm z) * p1uaG (p1uaRd φ f) (p1uaRd φ g) z := by
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero φ.open_target.measurableSet
    inter_subset_left fun z hz => ?_)
  rw [hw _ fun h => hz.2 ⟨hz.1, h⟩, zero_mul]

/-- **The Dirichlet integral does not depend on the holomorphic chart.** -/
theorem p1ua_I_eq {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    (hψ : P1soHolChart X ψ) {w f g : X.S → ℝ} {O : Set X.S} (hO : IsOpen O) (hφO : O ⊆ φ.source)
    (hψO : O ⊆ ψ.source) (hw : ∀ x ∉ O, w x = 0) (hf : ∀ x ∈ O, P1uaSm X f x)
    (hg : ∀ x ∈ O, P1uaSm X g x) : p1uaI φ w f g = p1uaI ψ w f g := by
  have hOφ := (p1ua_ov_open φ hO).measurableSet
  rw [p1ua_I_restrict φ hw, p1ua_I_restrict ψ hw,
    p1ua_trans_integral hφ hψ hOφ hφO hψO]
  refine setIntegral_congr_fun hOφ fun z hz => ?_
  have hzψ : φ.symm z ∈ ψ.source := hψO hz.2
  have e : ∀ h : X.S → ℝ,
      p1uaRd φ h =ᶠ[𝓝 z] fun w => p1uaRd ψ h (ψ (φ.symm w)) := fun h => by
    filter_upwards [(p1ua_ov_open φ hO).mem_nhds hz] with u hu
    simp only [p1uaRd]
    rw [ψ.left_inv (hψO hu.2)]
  have hd : ∀ h, (∀ x ∈ O, P1uaSm X h x) →
      DifferentiableAt ℝ (p1uaRd ψ h) (ψ (φ.symm z)) := fun h hh =>
    p1ua_rd_diff hψ (ψ.map_source hzψ) (by rw [ψ.left_inv hzψ]; exact hh _ hz.2)
  have key := p1ua_G_comp (p1ua_trans_differentiableAt hφ hψ hz.1 hzψ) (hd f hf) (hd g hg)
  have e2 : p1uaG (p1uaRd φ f) (p1uaRd φ g) z = p1uaG (fun w => p1uaRd ψ f (ψ (φ.symm w)))
      (fun w => p1uaRd ψ g (ψ (φ.symm w))) z := by
    rw [p1uaG, p1uaG, (e f).fderiv_eq, (e g).fderiv_eq]
  rw [e2, key, ψ.left_inv hzψ]
  ring

/-! ## 3. A finite holomorphic atlas and the Dirichlet form -/

/-- **A finite atlas of holomorphic charts with a partition of unity.** -/
structure P1uaAt (X : NodalSurface m) where
  ι : Type
  [fin : Fintype ι]
  φ : ι → OpenPartialHomeomorph X.S ℂ
  hol : ∀ i, P1soHolChart X (φ i)
  ρ : ι → X.S → ℝ
  cont : ∀ i, Continuous (ρ i)
  nonneg : ∀ i x, 0 ≤ ρ i x
  sub : ∀ i, tsupport (ρ i) ⊆ (φ i).source
  sum : ∀ x, ∑ i, ρ i x = 1

attribute [instance] P1uaAt.fin

variable (X) in
theorem p1ua_exists_at : Nonempty (P1uaAt X) := by
  choose φ hφ hx _ using fun x => p1so_exists_holChart X x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (φ x).source)
    (fun x => (φ x).open_source) fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set X.S)) isClosed_univ
    (fun i : t => (φ i).source) (fun i => (φ i).open_source) fun x _ => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  refine ⟨⟨t, fun i => φ i, fun i => hφ i, fun i => f i, fun i => (f i).continuous,
    fun i x => f.nonneg i x, hf, fun x => ?_⟩⟩
  rw [← f.sum_eq_one (mem_univ x), finsum_eq_sum_of_fintype]

variable (X) in
/-- The smooth functions on `S`. -/
abbrev P1uaV : Type := C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ, ℝ), ℝ⟯

lemma P1uaV.sm (f : P1uaV X) (x : X.S) : P1uaSm X f x := f.contMDiff x

/-- Integrability of `w (f_x g_x + f_y g_y)` in a chart. -/
lemma p1ua_integrableOn {φ : OpenPartialHomeomorph X.S ℂ} {w : X.S → ℝ} (hw : Continuous w)
    (hs : tsupport w ⊆ φ.source) {F : ℂ → ℝ} (hF : ContinuousOn F φ.target) :
    IntegrableOn (fun z => w (φ.symm z) * F z) φ.target := by
  have hK : IsCompact (φ '' tsupport w) :=
    ((isClosed_tsupport w).isCompact).image_of_continuousOn (φ.continuousOn.mono hs)
  have hKt : φ '' tsupport w ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩; exact φ.map_source (hs hx)
  have h1 : ContinuousOn (fun z => w (φ.symm z) * F z) φ.target :=
    (hw.comp_continuousOn φ.continuousOn_symm).mul hF
  refine ((h1.mono hKt).integrableOn_compact hK).of_forall_sdiff_eq_zero
    φ.open_target.measurableSet fun z hz => ?_
  have : φ.symm z ∉ tsupport w := fun h => hz.2 ⟨_, h, φ.right_inv hz.1⟩
  rw [image_eq_zero_of_notMem_tsupport this, zero_mul]

lemma p1ua_rd_contDiffOn {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {f : X.S → ℝ}
    (hf : ∀ x ∈ φ.source, P1uaSm X f x) : ContDiffOn ℝ ∞ (p1uaRd φ f) φ.target := fun _ hz =>
  (p1ua_rd_smooth hφ hz (hf _ (φ.map_target hz))).contDiffWithinAt

lemma p1ua_G_cont {V : Set ℂ} (hV : IsOpen V) {f g : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (hg : ContDiffOn ℝ ∞ g V) : ContinuousOn (p1uaG f g) V := by
  have h1 := hf.continuousOn_fderiv_of_isOpen hV (by simp)
  have h2 := hg.continuousOn_fderiv_of_isOpen hV (by simp)
  exact ((h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const)).add
    ((h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const))

namespace P1uaAt

variable (A : P1uaAt X)

lemma integrable (i : A.ι) (f g : P1uaV X) : IntegrableOn
    (fun z => A.ρ i ((A.φ i).symm z) * p1uaG (p1uaRd (A.φ i) f) (p1uaRd (A.φ i) g) z)
      (A.φ i).target :=
  p1ua_integrableOn (A.cont i) (A.sub i) (p1ua_G_cont (A.φ i).open_target
    (p1ua_rd_contDiffOn (A.hol i) fun x _ => f.sm x)
    (p1ua_rd_contDiffOn (A.hol i) fun x _ => g.sm x))

/-- `D(f, g)`. -/
def Dfun (f g : P1uaV X) : ℝ := ∑ i, p1uaI (A.φ i) (A.ρ i) f g

lemma rd_add (φ : OpenPartialHomeomorph X.S ℂ) (hφ : P1soHolChart X φ) (f g : P1uaV X) {z : ℂ}
    (hz : z ∈ φ.target) (v : ℂ) : fderiv ℝ (p1uaRd φ (f + g : P1uaV X)) z v =
      fderiv ℝ (p1uaRd φ f) z v + fderiv ℝ (p1uaRd φ g) z v := by
  have e : p1uaRd φ (f + g : P1uaV X) = p1uaRd φ f + p1uaRd φ g := rfl
  rw [e, fderiv_add (p1ua_rd_diff hφ hz (f.sm _)) (p1ua_rd_diff hφ hz (g.sm _))]
  rfl

lemma rd_smul (φ : OpenPartialHomeomorph X.S ℂ) (hφ : P1soHolChart X φ) (c : ℝ) (f : P1uaV X)
    {z : ℂ} (hz : z ∈ φ.target) (v : ℂ) :
    fderiv ℝ (p1uaRd φ (c • f : P1uaV X)) z v = c * fderiv ℝ (p1uaRd φ f) z v := by
  have e : p1uaRd φ (c • f : P1uaV X) = c • p1uaRd φ f := rfl
  rw [e, fderiv_const_smul (p1ua_rd_diff hφ hz (f.sm _))]
  rfl

lemma Dfun_comm (f g : P1uaV X) : A.Dfun f g = A.Dfun g f := by
  simp only [Dfun, p1uaI]
  exact Finset.sum_congr rfl fun i _ => by simp only [p1ua_G_comm]

lemma Dfun_add (f f' g : P1uaV X) : A.Dfun (f + f') g = A.Dfun f g + A.Dfun f' g := by
  simp only [Dfun, p1uaI]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (A.integrable i f g) (A.integrable i f' g)]
  refine setIntegral_congr_fun (A.φ i).open_target.measurableSet fun z hz => ?_
  simp only [p1uaG, rd_add _ (A.hol i) f f' hz]
  ring

lemma Dfun_smul (c : ℝ) (f g : P1uaV X) : A.Dfun (c • f) g = c * A.Dfun f g := by
  simp only [Dfun, p1uaI]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (A.φ i).open_target.measurableSet fun z hz => ?_
  simp only [p1uaG, rd_smul _ (A.hol i) c f hz]
  ring

/-- **The Dirichlet form** `D(f, g) = ∫ df ∧ *dg` of smooth functions on `S`. -/
def D : P1uaV X →ₗ[ℝ] P1uaV X →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ A.Dfun A.Dfun_add A.Dfun_smul
    (fun f g g' => by rw [A.Dfun_comm, A.Dfun_add, A.Dfun_comm g, A.Dfun_comm g'])
    (fun c f g => by rw [A.Dfun_comm, A.Dfun_smul, A.Dfun_comm g, smul_eq_mul])

lemma D_apply (f g : P1uaV X) : A.D f g = ∑ i, p1uaI (A.φ i) (A.ρ i) f g := rfl

lemma D_comm (f g : P1uaV X) : A.D f g = A.D g f := A.Dfun_comm f g

/-- **The Dirichlet form in one chart**, if the second function has its support there. -/
theorem D_local {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) (f g : P1uaV X)
    (hg : tsupport g ⊆ φ.source) :
    A.D f g = ∫ z in φ.target, p1uaG (p1uaRd φ f) (p1uaRd φ g) z := by
  classical
  have h0 : ∀ (ψ : OpenPartialHomeomorph X.S ℂ), ∀ z ∈ ψ.target, ψ.symm z ∉ tsupport g →
      p1uaG (p1uaRd ψ f) (p1uaRd ψ g) z = 0 := fun ψ z hz h => by
    have h1 : p1uaRd ψ g =ᶠ[𝓝 z] fun _ => 0 :=
      (ψ.continuousAt_symm hz).eventually (notMem_tsupport_iff_eventuallyEq.1 h)
    rw [p1uaG, h1.fderiv_eq]; simp
  have hgi : ∀ i, IntegrableOn (fun z => A.ρ i (φ.symm z) * p1uaG (p1uaRd φ f) (p1uaRd φ g) z)
      φ.target := fun i => by
    have hK : IsCompact (φ '' tsupport g) :=
      ((isClosed_tsupport g).isCompact).image_of_continuousOn (φ.continuousOn.mono hg)
    have hKt : φ '' tsupport g ⊆ φ.target := by
      rintro _ ⟨x, hx, rfl⟩; exact φ.map_source (hg hx)
    have h1 := ((A.cont i).comp_continuousOn φ.continuousOn_symm).mul (p1ua_G_cont φ.open_target
      (p1ua_rd_contDiffOn hφ fun x _ => f.sm x) (p1ua_rd_contDiffOn hφ fun x _ => g.sm x))
    refine ((h1.mono hKt).integrableOn_compact hK).of_forall_sdiff_eq_zero
      φ.open_target.measurableSet fun z hz => ?_
    rw [Pi.mul_apply, h0 φ z hz.1 fun h => hz.2 ⟨_, h, φ.right_inv hz.1⟩, mul_zero]
  have key : ∀ i, p1uaI (A.φ i) (A.ρ i) f g = p1uaI φ (A.ρ i) f g := fun i => by
    set O := (A.φ i).source ∩ φ.source with hO
    set w := O.indicator (A.ρ i) with hw
    have e1 : p1uaI (A.φ i) (A.ρ i) f g = p1uaI (A.φ i) w f g := by
      refine setIntegral_congr_fun (A.φ i).open_target.measurableSet fun z hz => ?_
      by_cases h : (A.φ i).symm z ∈ O
      · rw [hw, indicator_of_mem h]
      · rw [h0 _ z hz fun h' => h ⟨(A.φ i).map_target hz, hg h'⟩, mul_zero, mul_zero]
    have e2 : p1uaI φ (A.ρ i) f g = p1uaI φ w f g := by
      refine setIntegral_congr_fun φ.open_target.measurableSet fun z hz => ?_
      by_cases h : φ.symm z ∈ O
      · rw [hw, indicator_of_mem h]
      · rw [hw, indicator_of_notMem h, image_eq_zero_of_notMem_tsupport fun h' =>
          h ⟨A.sub i h', φ.map_target hz⟩]
    rw [e1, e2]
    exact p1ua_I_eq (A.hol i) hφ ((A.φ i).open_source.inter φ.open_source) inter_subset_left
      inter_subset_right (fun x hx => indicator_of_notMem hx _) (fun x _ => f.sm x)
      fun x _ => g.sm x
  rw [A.D_apply, Finset.sum_congr rfl fun i _ => key i]
  simp only [p1uaI]
  rw [← integral_finsetSum _ fun i _ => hgi i]
  refine setIntegral_congr_fun φ.open_target.measurableSet fun z _ => ?_
  rw [← Finset.sum_mul, A.sum, one_mul]

/-- **The energy on a compact set in a chart is at most the Dirichlet integral.** -/
theorem D_ge {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) (f : P1uaV X) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQt : Q ⊆ φ.target) : ∫ z in Q, p1uaE (p1uaRd φ f) z ≤ A.D f f := by
  classical
  have hc := p1ua_G_cont φ.open_target (p1ua_rd_contDiffOn hφ fun x _ => f.sm x)
    (p1ua_rd_contDiffOn hφ fun x _ => f.sm x)
  have hgi : ∀ i, IntegrableOn (fun z => A.ρ i (φ.symm z) * p1uaG (p1uaRd φ f) (p1uaRd φ f) z)
      Q := fun i => ((((A.cont i).comp_continuousOn φ.continuousOn_symm).mul hc).mono
        hQt).integrableOn_compact hQ
  have e0 : ∫ z in Q, p1uaE (p1uaRd φ f) z =
      ∑ i, ∫ z in Q, A.ρ i (φ.symm z) * p1uaG (p1uaRd φ f) (p1uaRd φ f) z := by
    rw [← integral_finsetSum _ fun i _ => hgi i]
    refine setIntegral_congr_fun hQ.isClosed.measurableSet fun z _ => ?_
    rw [← Finset.sum_mul, A.sum, one_mul, p1ua_G_self]
  rw [e0, A.D_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  set O := (A.φ i).source ∩ φ.source with hO
  set w := (φ.symm '' Q ∩ O).indicator (A.ρ i) with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => indicator_nonneg (fun x _ => A.nonneg i x) x
  have hw1 : ∀ x, w x ≤ A.ρ i x := fun x => indicator_le_self' (fun x _ => A.nonneg i x) x
  have e1 : ∫ z in Q, A.ρ i (φ.symm z) * p1uaG (p1uaRd φ f) (p1uaRd φ f) z =
      p1uaI φ w f f := by
    symm
    rw [p1uaI]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero φ.open_target.measurableSet hQt
      fun z hz => ?_]
    · refine setIntegral_congr_fun hQ.isClosed.measurableSet fun z hz => ?_
      by_cases h : φ.symm z ∈ O
      · have hm : φ.symm z ∈ φ.symm '' Q ∩ O := ⟨mem_image_of_mem _ hz, h⟩
        rw [hw, indicator_of_mem hm]
      · rw [hw, indicator_of_notMem fun h' => h h'.2, image_eq_zero_of_notMem_tsupport fun h' =>
          h ⟨A.sub i h', φ.map_target (hQt hz)⟩]
    · rw [hw, indicator_of_notMem, zero_mul]
      rintro ⟨⟨z', hz', h'⟩, -⟩
      exact hz.2 (φ.symm.injOn (hQt hz') hz.1 h' ▸ hz')
  rw [e1, p1ua_I_eq hφ (A.hol i) (O := O) ((A.φ i).open_source.inter φ.open_source)
    inter_subset_right inter_subset_left (fun x hx => indicator_of_notMem (fun h => hx h.2) _)
    (fun x _ => f.sm x) fun x _ => f.sm x]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (A.integrable i f f)
    (Eventually.of_forall fun z => ?_)
  · exact mul_nonneg (hw0 _) (p1ua_G_self_nonneg _ _)
  · exact mul_le_mul_of_nonneg_right (hw1 _) (p1ua_G_self_nonneg _ _)

lemma D_nonneg (f : P1uaV X) : 0 ≤ A.D f f := by
  rw [A.D_apply]
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun z =>
    mul_nonneg (A.nonneg i _) (p1ua_G_self_nonneg _ _)

end P1uaAt

end GWMemoir
