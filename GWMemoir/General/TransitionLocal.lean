import GWMemoir.General.TransitionCalculus
import GWMemoir.General.SobolevEvaluation
import GWMemoir.General.TransversalConstraint

/-!
# Families of maps which are sc-smooth near a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13.
A family `F(x) : ℂ → V` of maps, `x` in a sc-Banach space, is *sc-smooth near `(x₀, z₀)`*, `ScAt F x₀ z₀`,
if the functions `χ F(x)` with a cut-off `χ` near `z₀`, read on the strip, are a sc-smooth family of
class `3`: `x ↦ χ F(x)` is sc-smooth into `m ↦ H^{3+m}`.

* **`IsScCyl.scAt`**: a sc-smooth family on the cylinder composed with a smooth family of local
  diffeomorphisms;
* **`ScAt.comp`**: the composition `F(x)(G(θ(x), z))` (Theorem 2.55);
* **`ScAt.smooth`**: `Φ(θ(x), z, F(x)(z))` for `Φ` smooth;
* `ScAt.level`: `(x, z) ↦ F(x)(z)` is of class `C^{m+1}` on level `m`;
* **`isScCyl_of_scAt`**: the functions `b F(x) ∘ Ψ` with `b` carried by a compact set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Reparam255

noncomputable section

namespace GWMemoir.General

/-! ## 1. Extension of germs of smooth maps -/

/-- A map which is smooth near a point agrees near this point with a smooth map. -/
theorem exists_contDiff_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {c : E}
    (hf : ∀ᶠ x in 𝓝 c, ContDiffAt ℝ ∞ f x) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 c] f := by
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.1 hf
  let φ : ContDiffBump c := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨fun x => φ x • f x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball c R
    · exact φ.contDiffAt.smul (h x hx)
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      have hx' : x ∉ closedBall c (R / 2) := fun h' =>
        hx (closedBall_subset_ball (by linarith) h')
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      have : φ y = 0 := φ.zero_of_le_dist (not_le.1 fun h' => hy h').le
      simp only [this, zero_smul]
  · filter_upwards [φ.eventuallyEq_one] with x hx
    rw [show φ x = 1 from hx, one_smul]

/-- An open subset of a sc-Banach space is a sc-domain. -/
theorem isScDomain_open {X : ScBanach} {O : Set (X 0)} (hO : IsOpen O) : IsScDomain X O :=
  (show IsRelOpenInQuadrant X univ O from
    ⟨isPartialQuadrant_univ X, O, hO, (inter_univ _).symm⟩).isScDomain

/-- A smooth family of maps with injective derivative at a point is, near the point, a family of
embeddings. -/
theorem exists_embedding_nhds {P A B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {G : P × A → B}
    (hG : ContDiff ℝ ∞ G) (hdim : Module.finrank ℝ A = Module.finrank ℝ B) {p₀ : P} {a₀ : A}
    (hinj : Function.Injective (fderiv ℝ (fun a => G (p₀, a)) a₀)) :
    ∃ N ∈ 𝓝 p₀, ∃ M ∈ 𝓝 a₀, ∀ p ∈ N, InjOn (fun a => G (p, a)) M ∧
      ∀ a ∈ M, Function.Injective (fderiv ℝ (fun a => G (p, a)) a) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : CompleteSpace B := FiniteDimensional.complete ℝ B
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  let D : P × A → A →L[ℝ] B := fun x => (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P A)
  have hD : ∀ x : P × A, fderiv ℝ (fun a => G (x.1, a)) x.2 = D x := fun x => by
    have h1 : HasFDerivAt G (fderiv ℝ G (x.1, x.2)) (x.1, x.2) :=
      ((hG.differentiable (by simp)) _).hasFDerivAt
    exact (h1.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
  have hDc : Continuous D := (hG.continuous_fderiv (by simp)).clm_comp continuous_const
  have h0 : Function.Injective (D (p₀, a₀)) := by rw [← hD (p₀, a₀)]; exact hinj
  have hopen : ∀ᶠ x in 𝓝 (p₀, a₀), Function.Injective (D x) :=
    hDc.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds h0)
  let e : A ≃L[ℝ] B := (LinearEquiv.ofInjectiveOfFinrankEq (D (p₀, a₀) : A →ₗ[ℝ] B) h0
    hdim).toContinuousLinearEquiv
  let T : (P × A) ≃L[ℝ] P × B := (ContinuousLinearEquiv.refl ℝ P).skewProd e
    ((fderiv ℝ G (p₀, a₀)).comp (ContinuousLinearMap.inl ℝ P A))
  have hT : HasStrictFDerivAt (fun x : P × A => (x.1, G x)) (T : P × A →L[ℝ] P × B) (p₀, a₀) := by
    have h1 : HasStrictFDerivAt G (fderiv ℝ G (p₀, a₀)) (p₀, a₀) :=
      hG.contDiffAt.hasStrictFDerivAt (by simp)
    refine (hasStrictFDerivAt_fst.prodMk h1).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x => Prod.ext rfl ?_
    change fderiv ℝ G (p₀, a₀) x = e x.2 + fderiv ℝ G (p₀, a₀) (x.1, 0)
    have : e x.2 = fderiv ℝ G (p₀, a₀) (0, x.2) := rfl
    rw [this, ← map_add]
    simp
  have hs := (hT.toOpenPartialHomeomorph _).open_source.mem_nhds hT.mem_toOpenPartialHomeomorph_source
  obtain ⟨N, hN, M, hM, hNM⟩ := mem_nhds_prod_iff.1 (inter_mem hs hopen)
  refine ⟨N, hN, M, hM, fun p hp => ⟨fun a ha b hb hab => ?_, fun a ha => ?_⟩⟩
  · have := (hT.toOpenPartialHomeomorph _).injOn (x₁ := (p, a)) (x₂ := (p, b)) (hNM ⟨hp, ha⟩).1
      (hNM ⟨hp, hb⟩).1 (show ((p, G (p, a)) : P × B) = (p, G (p, b)) from Prod.ext rfl hab)
    exact congrArg Prod.snd this
  · rw [hD (p, a)]; exact (hNM ⟨hp, ha⟩).2

/-! ## 2. The strip coordinates of a disc -/

/-- The strip coordinate of the disc of radius `ρ` about `z₀`. -/
def stripAt (z₀ : ℂ) (ρ : ℝ) (p : ℝ × ℝ) : ℂ := z₀ + (ρ : ℂ) * stripDisc p

/-- The inverse of `stripAt z₀ ρ`. -/
def stripInv (z₀ : ℂ) (ρ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (((z - z₀) / (4 * ρ)).re, ((z - z₀) / (4 * ρ)).im + 1 / 2)

lemma contDiff_stripAt (z₀ : ℂ) (ρ : ℝ) : ContDiff ℝ ∞ (stripAt z₀ ρ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.2 - 1 / 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)
  exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul (h1.add (h2.mul contDiff_const))))

lemma contDiff_stripInv (z₀ : ℂ) (ρ : ℝ) : ContDiff ℝ ∞ (stripInv z₀ ρ) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => (z - z₀) / (4 * (ρ : ℂ)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact (Complex.reCLM.contDiff.comp h).prodMk ((Complex.imCLM.contDiff.comp h).add contDiff_const)

lemma stripAt_stripInv (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : stripAt z₀ ρ (stripInv z₀ ρ z) = z := by
  have h : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  simp only [stripAt, stripInv, stripDisc, add_sub_cancel_right]
  rw [Complex.re_add_im]
  field_simp
  ring

lemma stripInv_stripAt (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : stripInv z₀ ρ (stripAt z₀ ρ p) = p := by
  have h : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have e : (stripAt z₀ ρ p - z₀) / (4 * ρ) = (p.1 : ℂ) + ((p.2 - 1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [stripAt, stripDisc]; field_simp; ring
  simp only [stripInv, e]
  ext <;> simp

lemma norm_stripAt_sub_sq (z₀ : ℂ) (ρ : ℝ) (p : ℝ × ℝ) :
    ‖stripAt z₀ ρ p - z₀‖ ^ 2 = 16 * ρ ^ 2 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) := by
  rw [stripAt, add_sub_cancel_left, norm_mul, mul_pow, norm_stripDisc_sq, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  ring

lemma chiP_eq_one_of_le {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8) : chiP p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma stripAt_sq_le {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : stripAt z₀ ρ p ∈ ball z₀ ρ) :
    p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 16 := by
  rw [mem_ball, dist_eq_norm] at hp
  have h1 := norm_stripAt_sub_sq z₀ ρ p
  have h2 : ‖stripAt z₀ ρ p - z₀‖ ^ 2 < ρ ^ 2 := by gcongr
  have h3 : 0 < ρ ^ 2 := by positivity
  nlinarith

lemma chiP_eq_one_of_stripAt {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ}
    (hp : stripAt z₀ ρ p ∈ ball z₀ ρ) : chiP p = 1 :=
  chiP_eq_one_of_le (by linarith [stripAt_sq_le hρ hp])

lemma mem_openStrip_of_sq {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16) : p ∈ openStrip := by
  refine ⟨mem_univ _, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1]

lemma stripAt_mem_ball {z₀ : ℂ} {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 2 * ρ < ε) {p : ℝ × ℝ} (hp : p ∈ KP) :
    stripAt z₀ ρ p ∈ ball z₀ ε := by
  have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := hp
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (abs_le_of_sq_le_sq' ?_ (by positivity) |>.2) hε
  rw [norm_stripAt_sub_sq]; nlinarith [sq_nonneg ρ]

lemma KP_subset_openStrip : KP ⊆ openStrip := fun _ hp => mem_openStrip_of_sq hp

lemma chiP_eq_zero_of {p : ℝ × ℝ} (hp : p ∉ KP) : chiP p = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_chiP h)

/-! ## 3. Families which are sc-smooth near a point -/

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

section Defs

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {X : ScBanach}

/-- The family `F` is sc-smooth on `N` and the disc of radius `ρ` about `z₀`, and continuous on the
concentric disc of radius `2 ρ`. -/
structure ScAtWith (N : Set (X 0)) (ρ : ℝ) (F : X 0 → ℂ → V) (z₀ : ℂ) : Prop where
  isOpen : IsOpen N
  pos : 0 < ρ
  cont : ∀ x ∈ N, ContinuousOn (F x) (ball z₀ (2 * ρ))
  cyl : IsScCyl δ h0 hmono 3 N fun x p => chiP p • F x (stripAt z₀ ρ p)

/-- **The family `F` is sc-smooth near `(x₀, z₀)`.** -/
def ScAt (F : X 0 → ℂ → V) (x₀ : X 0) (z₀ : ℂ) : Prop :=
  ∃ N ρ, x₀ ∈ N ∧ ScAtWith δ h0 hmono N ρ F z₀

end Defs

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma det_ne_zero_of_injective {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (h : Function.Injective L) : L.det ≠ 0 := by
  intro h0
  have h1 := (LinearMap.bot_lt_ker_of_det_eq_zero (f := (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) h0)
  rw [LinearMap.ker_eq_bot.2 h] at h1
  exact lt_irrefl _ h1

/-- `θ` is continuous. -/
lemma continuousOn_of_isScSmooth {U : Set (X 0)} {Y : ScBanach} {θ : X 0 → Y 0} (hθ : IsScSmooth U θ) :
    ContinuousOn θ U := 
  IsSc0.continuousOn_base (hθ 0)

/-- **A sc-smooth family on the cylinder composed with a smooth family of local diffeomorphisms.** -/
theorem IsScCyl.scAt {N : Set (X 0)} (hN : IsOpen N) {R : X 0 → ℝ × ℝ → V}
    (hR : IsScCyl δ h0 hmono 3 N R) (hRc : ∀ x ∈ N, ContinuousOn (R x) openStrip) {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N θ) {x₀ : X 0} (hx₀ : x₀ ∈ N) {g : P × ℂ → ℝ × ℝ} {z₀ : ℂ}
    (hg : ∀ᶠ y in 𝓝 (θ x₀, z₀), ContDiffAt ℝ ∞ g y) (hg0 : g (θ x₀, z₀) ∈ openStrip)
    (hinj : Function.Injective (fderiv ℝ (fun z => g (θ x₀, z)) z₀)) :
    ScAt δ h0 hmono (fun x z => R x (g (θ x, z))) x₀ z₀ := by
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_eventuallyEq hg
  have hGc := hG.continuous
  have hinj' : Function.Injective (fderiv ℝ (fun z => G (θ x₀, z)) z₀) := by
    have : (fun z => G (θ x₀, z)) =ᶠ[𝓝 z₀] fun z => g (θ x₀, z) :=
      (Continuous.prodMk_right (θ x₀)).continuousAt.eventually hGg
    rw [this.fderiv_eq]; exact hinj
  obtain ⟨N₁, hN₁, M₁, hM₁, hNM⟩ := exists_embedding_nhds hG
    (by simp [Complex.finrank_real_complex]) hinj'
  have hst : IsOpen openStrip := isOpen_univ.prod isOpen_Ioo
  have hG0 : G (θ x₀, z₀) ∈ openStrip := by rw [hGg.self_of_nhds]; exact hg0
  obtain ⟨N₂, hN₂, M₂, hM₂, hNM₂⟩ := mem_nhds_prod_iff.1
    (inter_mem hGg (hGc.continuousAt.preimage_mem_nhds (hst.mem_nhds hG0)))
  obtain ⟨B, hBs, hBo, hB0⟩ := _root_.mem_nhds_iff.1 (inter_mem hN₁ hN₂)
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.1 (inter_mem hM₁ hM₂)
  set ρ := ε / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hsub : ∀ p ∈ KP, stripAt z₀ ρ p ∈ ball z₀ ε := fun p hp =>
    stripAt_mem_ball hρ (by rw [hρdef]; linarith) hp
  have hc := continuousOn_of_isScSmooth hθ
  refine ⟨N ∩ θ ⁻¹' B, ρ, ⟨hx₀, hB0⟩, hc.isOpen_inter_preimage hN hBo, hρ, fun x hx => ?_, ?_⟩
  · refine (hRc x hx.1).comp (f := fun z => g (θ x, z)) ?_ fun z hz => ?_
    · refine ((hGc.comp (Continuous.prodMk_right (θ x))).continuousOn).congr fun z hz => ?_
      exact ((hNM₂ (Set.mk_mem_prod (hBs hx.2).2
        (hεM (ball_subset_ball (by rw [hρdef]; linarith) hz)).2)).1).symm
    · have := hNM₂ (Set.mk_mem_prod (hBs hx.2).2
        (hεM (ball_subset_ball (by rw [hρdef]; linarith) hz)).2)
      change g (θ x, z) ∈ openStrip
      rw [← this.1]; exact this.2
  · have hdom := isScDomain_open (hc.isOpen_inter_preimage hN hBo)
    have hyp : rp255_Hyp KP B (fun y : P × (ℝ × ℝ) => chiP y.2) fun y => G (y.1, stripAt z₀ ρ y.2) := by
      refine ⟨hBo, contDiff_chiP.comp contDiff_snd, fun y hy => chiP_eq_zero_of hy,
        hG.comp (contDiff_fst.prodMk ((contDiff_stripAt z₀ ρ).comp contDiff_snd)), fun p hp => ?_⟩
      have h1 := hNM p (hBs hp).1
      refine ⟨hG.comp (contDiff_const.prodMk (contDiff_stripAt z₀ ρ)), fun a ha b hb hab => ?_,
        fun a ha => det_ne_zero_of_injective ?_, fun a ha => ?_⟩
      · have := h1.1 (hεM (hsub a ha)).1 (hεM (hsub b hb)).1 hab
        have h2 := congrArg (stripInv z₀ ρ) this
        rwa [stripInv_stripAt _ hρ, stripInv_stripAt _ hρ] at h2
      · have h2 : DifferentiableAt ℝ (fun z => G (p, z)) (stripAt z₀ ρ a) :=
          ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
        have h3 : DifferentiableAt ℝ (stripAt z₀ ρ) a :=
          ((contDiff_stripAt z₀ ρ).differentiable (by simp)) _
        have h4 : fderiv ℝ (fun x => G (p, stripAt z₀ ρ x)) a =
            (fderiv ℝ (fun z => G (p, z)) (stripAt z₀ ρ a)).comp (fderiv ℝ (stripAt z₀ ρ) a) :=
          fderiv_comp a h2 h3
        rw [h4]
        refine (h1.2 _ (hεM (hsub a ha)).1).comp (Function.LeftInverse.injective
          (g := fderiv ℝ (stripInv z₀ ρ) (stripAt z₀ ρ a)) fun v => ?_)
        have h5 : DifferentiableAt ℝ (stripInv z₀ ρ) (stripAt z₀ ρ a) :=
          ((contDiff_stripInv z₀ ρ).differentiable (by simp)) _
        have h6 := fderiv_comp a h5 h3
        have h7 : stripInv z₀ ρ ∘ stripAt z₀ ρ = id := funext (stripInv_stripAt z₀ hρ)
        rw [h7, fderiv_id] at h6
        exact (congrArg (fun L => L v) h6).symm
      · exact (hNM₂ ⟨(hBs hp).2, (hεM (hsub a ha)).2⟩).2
    refine ((hR.restrict hdom inter_subset_left).reparam hdom
      (IsScSmooth.of_subset hdom inter_subset_left hθ) (fun x hx => hx.2) isCompact_KP
      KP_subset_openStrip hyp).congr fun x hx => funext fun p => ?_
    by_cases hp : p ∈ KP
    · have := (hNM₂ (Set.mk_mem_prod (hBs hx.2).2 (hεM (hsub p hp)).2)).1
      change chiP p • R x (G (θ x, _)) = chiP p • R x (g (θ x, _))
      rw [show G (θ x, stripAt z₀ ρ p) = g (θ x, stripAt z₀ ρ p) from this]
    · change chiP p • _ = chiP p • _
      rw [chiP_eq_zero_of hp, zero_smul, zero_smul]

/-! ## 4. The functions of a family which is sc-smooth near a point -/

section Uses

variable {F : X 0 → ℂ → V} {N : Set (X 0)} {ρ : ℝ} {x₀ : X 0} {z₀ : ℂ}

/-- **The functions `b(θ(x), p) F(x)(Ψ(θ(x), p))`** for a family of embeddings `Ψ` of a compact set. -/
theorem ScAtWith.reparam (hF : ScAtWith δ h0 hmono N ρ F z₀) {N' : Set (X 0)} (hN' : IsOpen N')
    (hsub : N' ⊆ N) {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {B : Set P}
    (hB : IsOpen B) (hθB : ∀ x ∈ N', θ x ∈ B) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ openStrip) {b : P × (ℝ × ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbK : ∀ y : P × (ℝ × ℝ), y.2 ∉ K → b y = 0) {Ψ : P × (ℝ × ℝ) → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨK : ∀ p ∈ B, ∀ a ∈ K, Ψ (p, a) ∈ ball z₀ ρ) (hΨi : ∀ p ∈ B, InjOn (fun a => Ψ (p, a)) K)
    (hΨd : ∀ p ∈ B, ∀ a ∈ K, Function.Injective (fderiv ℝ (fun a => Ψ (p, a)) a)) :
    IsScCyl δ h0 hmono 3 N' fun x p => b (θ x, p) • F x (Ψ (θ x, p)) := by
  have hdom := isScDomain_open hN'
  have hsq : ∀ p ∈ B, ∀ a ∈ K, stripInv z₀ ρ (Ψ (p, a)) ∈ openStrip ∧
      chiP (stripInv z₀ ρ (Ψ (p, a))) = 1 := fun p hp a ha => by
    have h1 : stripAt z₀ ρ (stripInv z₀ ρ (Ψ (p, a))) ∈ ball z₀ ρ := by
      rw [stripAt_stripInv _ hF.pos]; exact hΨK p hp a ha
    exact ⟨mem_openStrip_of_sq (by linarith [stripAt_sq_le hF.pos h1]),
      chiP_eq_one_of_stripAt hF.pos h1⟩
  have hyp : rp255_Hyp K B b fun y => stripInv z₀ ρ (Ψ y) := by
    refine ⟨hB, hb, hbK, (contDiff_stripInv z₀ ρ).comp hΨ, fun p hp => ?_⟩
    have hs : ContDiff ℝ ∞ fun a => Ψ (p, a) := hΨ.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨(contDiff_stripInv z₀ ρ).comp hs, fun a ha b hb hab => hΨi p hp ha hb ?_,
      fun a ha => det_ne_zero_of_injective ?_, fun a ha => (hsq p hp a ha).1⟩
    · have := congrArg (stripAt z₀ ρ) hab
      simpa only [stripAt_stripInv _ hF.pos] using this
    · have h2 : DifferentiableAt ℝ (fun a => Ψ (p, a)) a := (hs.differentiable (by simp)) _
      have h3 : DifferentiableAt ℝ (stripInv z₀ ρ) (Ψ (p, a)) :=
        ((contDiff_stripInv z₀ ρ).differentiable (by simp)) _
      have h4 : fderiv ℝ (fun x => stripInv z₀ ρ (Ψ (p, x))) a =
          (fderiv ℝ (stripInv z₀ ρ) (Ψ (p, a))).comp (fderiv ℝ (fun a => Ψ (p, a)) a) :=
        fderiv_comp (g := stripInv z₀ ρ) (f := fun a => Ψ (p, a)) a h3 h2
      rw [h4]
      refine (Function.LeftInverse.injective
        (g := fderiv ℝ (stripAt z₀ ρ) (stripInv z₀ ρ (Ψ (p, a)))) fun v => ?_).comp (hΨd p hp a ha)
      have h5 : DifferentiableAt ℝ (stripAt z₀ ρ) (stripInv z₀ ρ (Ψ (p, a))) :=
        ((contDiff_stripAt z₀ ρ).differentiable (by simp)) _
      have h6 := fderiv_comp (Ψ (p, a)) h5 h3
      have h7 : stripAt z₀ ρ ∘ stripInv z₀ ρ = id := funext (stripAt_stripInv z₀ hF.pos)
      rw [h7, fderiv_id] at h6
      exact (congrArg (fun L => L v) h6).symm
  refine ((hF.cyl.restrict hdom hsub).reparam hdom hθ hθB hK hKs hyp).congr fun x hx =>
    funext fun p => ?_
  by_cases hp : p ∈ K
  · rw [(hsq _ (hθB x hx) p hp).2, one_smul, stripAt_stripInv _ hF.pos]
  · rw [hbK (θ x, p) hp, zero_smul, zero_smul]

/-- Restriction to a smaller open set of parameters. -/
lemma ScAtWith.restrict (hF : ScAtWith δ h0 hmono N ρ F z₀) {N' : Set (X 0)} (hN' : IsOpen N')
    (h : N' ⊆ N) : ScAtWith δ h0 hmono N' ρ F z₀ :=
  ⟨hN', hF.pos, fun x hx => hF.cont x (h hx), hF.cyl.restrict (isScDomain_open hN') h⟩

end Uses

/-! ## 5. Evaluation -/

/-- The value at `p` of the continuous representative. -/
def evZ (v : (Zs δ h0 hmono 3) 0) (p : ℝ × ℝ) : ℝ :=
  evS (hd := δ_nonneg δ h0 hmono 0) 1 p v

/-- The values of the representative on level `m`. -/
lemma evZ_toBase (m : ℕ) (a : (Zs δ h0 hmono 3) m) (p : ℝ × ℝ) :
    evZ ((Zs δ h0 hmono 3).toBase m a) p = evS (hd := δ_nonneg δ h0 hmono m) (m + 1) p
      (inclL (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) (by omega : m + 1 + 2 ≤ 3 + m) le_rfl a) := by
  have h1 := evS_eq_evH (k := 1) (hd := δ_nonneg δ h0 hmono 0) p ((Zs δ h0 hmono 3).toBase m a)
    (inclL (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) (by omega : 3 ≤ 3 + m) le_rfl a)
    (val_toBaseOff 3 δ h0 hmono m a)
  have h2 := evS_eq_evH (k := m + 1) (hd := δ_nonneg δ h0 hmono m) p
    (inclL (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) (by omega : m + 1 + 2 ≤ 3 + m) le_rfl a)
    (inclL (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) (by omega : 3 ≤ 3 + m) le_rfl a) rfl
  exact h1.trans h2.symm

/-- **The evaluation is of class `C^{m+1}` on level `m`.** -/
theorem contDiff_evZ (m : ℕ) : ContDiff ℝ (m + 1) fun y : (Zs δ h0 hmono 3) m × (ℝ × ℝ) =>
    evZ ((Zs δ h0 hmono 3).toBase m y.1) y.2 := by
  have h1 := contDiff_evS (hd := δ_nonneg δ h0 hmono m) (m + 1)
  let I : (Zs δ h0 hmono 3) m →L[ℝ] H (m + 1 + 2) (δ_nonneg δ h0 hmono m) :=
    LinearMap.mkContinuous (inclL (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m)
      (by omega : m + 1 + 2 ≤ 3 + m) le_rfl) 1 fun a => by
        rw [one_mul]; exact norm_inclL_le _ _ _ le_rfl a
  have h2 : ContDiff ℝ (m + 1) fun y : (Zs δ h0 hmono 3) m × (ℝ × ℝ) => (I y.1, y.2) :=
    (I.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have h3 := (h1.of_le (by push_cast; exact le_rfl)).comp h2
  have e : (fun y : (Zs δ h0 hmono 3) m × (ℝ × ℝ) => evZ ((Zs δ h0 hmono 3).toBase m y.1) y.2) =
      (fun x : H (m + 1 + 2) (δ_nonneg δ h0 hmono m) × (ℝ × ℝ) => evS (m + 1) x.2 x.1) ∘
        fun y => (I y.1, y.2) := funext fun y => evZ_toBase m y.1 y.2
  rw [e]; exact h3

lemma continuous_evZ (v : (Zs δ h0 hmono 3) 0) : Continuous (evZ v) := continuous_evS _

lemma evZ_add (v w : (Zs δ h0 hmono 3) 0) (p : ℝ × ℝ) : evZ (v + w) p = evZ v p + evZ w p :=
  map_add (evS (hd := δ_nonneg δ h0 hmono 0) 1 p) v w

/-- The representative of a function continuous on an open part of the strip. -/
lemma evZ_of_hasVal {v : (Zs δ h0 hmono 3) 0} {f : ℝ × ℝ → ℝ} (hv : HasVal δ h0 hmono v f)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOs : O ⊆ openStrip) (hf : ContinuousOn f O) :
    EqOn (evZ v) f O := by
  have h1 : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) v : ℝ × ℝ → ℝ) =ᵐ[cyl] evZ v := by
    have h2 := evH_ae (hd := δ_nonneg δ h0 hmono 0) (show H 3 (δ_nonneg δ h0 hmono 0) from v)
    refine h2.trans (Eventually.of_forall fun p => ?_)
    exact (evS_eq_evH (k := 1) (hd := δ_nonneg δ h0 hmono 0) p v
      (show H 3 (δ_nonneg δ h0 hmono 0) from v) rfl).symm
  have h3 : evZ v =ᵐ[cyl] f := h1.symm.trans hv
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hO (continuous_evZ v).continuousOn hf
  refine h3.filter_mono (ae_mono ?_)
  rw [cyl_eq_vol_restrict]
  exact Measure.restrict_mono (hOs.trans (prod_mono_right Ioo_subset_Ioc_self)) le_rfl

section Eval

variable [FiniteDimensional ℝ V] {F : X 0 → ℂ → V} {N : Set (X 0)} {ρ : ℝ} {x₀ : X 0} {z₀ : ℂ}

/-- The part of the strip which corresponds to the disc of radius `ρ`. -/
def stripBall (z₀ : ℂ) (ρ : ℝ) : Set (ℝ × ℝ) := stripAt z₀ ρ ⁻¹' ball z₀ ρ

lemma isOpen_stripBall (z₀ : ℂ) (ρ : ℝ) : IsOpen (stripBall z₀ ρ) :=
  isOpen_ball.preimage (contDiff_stripAt z₀ ρ).continuous

lemma stripBall_subset (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : stripBall z₀ ρ ⊆ openStrip := fun _ hp =>
  mem_openStrip_of_sq (by linarith [stripAt_sq_le hρ hp])

/-- **The components of the family** as sc-smooth maps into `m ↦ H^{3+m}`, and the values as
evaluations. -/
theorem ScAtWith.exists_rep (hF : ScAtWith δ h0 hmono N ρ F z₀) :
    ∃ r : Fin (Module.finrank ℝ V) → X 0 → (Zs δ h0 hmono 3) 0, (∀ l, IsScSmooth N (r l)) ∧
      ∀ x ∈ N, ∀ z ∈ ball z₀ ρ, F x z =
        ∑ l, evZ (r l x) (stripInv z₀ ρ z) • Module.finBasis ℝ V l := by
  let b := Module.finBasis ℝ V
  choose r hr hv using fun l => hF.cyl (LinearMap.toContinuousLinearMap (b.coord l))
  refine ⟨r, hr, fun x hx z hz => ?_⟩
  refine (b.sum_repr (F x z)).symm.trans (Finset.sum_congr rfl fun l _ => congrArg (· • b l) ?_)
  have hz' : stripInv z₀ ρ z ∈ stripBall z₀ ρ := by
    change stripAt z₀ ρ (stripInv z₀ ρ z) ∈ ball z₀ ρ
    rw [stripAt_stripInv _ hF.pos]; exact hz
  have hc : ContinuousOn (fun p => b.coord l (chiP p • F x (stripAt z₀ ρ p))) (stripBall z₀ ρ) := by
    have h1 : ContinuousOn (fun p => F x (stripAt z₀ ρ p)) (stripBall z₀ ρ) :=
      ContinuousOn.comp (g := F x) (f := stripAt z₀ ρ) (t := ball z₀ (2 * ρ)) (hF.cont x hx)
        (contDiff_stripAt z₀ ρ).continuous.continuousOn fun p hp =>
          ball_subset_ball (by linarith [hF.pos]) hp
    exact (LinearMap.toContinuousLinearMap (b.coord l)).continuous.comp_continuousOn
      (contDiff_chiP.continuous.continuousOn.smul h1)
  have := evZ_of_hasVal (hv l x hx) (isOpen_stripBall z₀ ρ) (stripBall_subset z₀ hF.pos) hc hz'
  rw [this]
  change _ = b.coord l (chiP _ • F x (stripAt z₀ ρ (stripInv z₀ ρ z)))
  rw [stripAt_stripInv _ hF.pos, chiP_eq_one_of_stripAt hF.pos hz', one_smul]
  rfl

/-- **Joint continuity, with the first derivative.** -/
theorem ScAtWith.continuousOn_joint (hF : ScAtWith δ h0 hmono N ρ F z₀) :
    ContinuousOn (fun y : X 0 × ℂ => F y.1 y.2) (N ×ˢ ball z₀ ρ) ∧
      (∀ x ∈ N, ContDiffOn ℝ 1 (F x) (ball z₀ ρ)) ∧
      ContinuousOn (fun y : X 0 × ℂ => fderiv ℝ (F y.1) y.2) (N ×ˢ ball z₀ ρ) := by
  obtain ⟨r, hr, hv⟩ := hF.exists_rep
  let R : X 0 × ℂ → V := fun y => ∑ l, evZ (r l y.1) (stripInv z₀ ρ y.2) • Module.finBasis ℝ V l
  let Θ : ((Fin (Module.finrank ℝ V) → (Zs δ h0 hmono 3) 0) × ℂ) → V := fun y =>
    ∑ l, evZ (y.1 l) (stripInv z₀ ρ y.2) • Module.finBasis ℝ V l
  have hΘ : ContDiff ℝ 1 Θ := by
    refine ContDiff.sum fun l _ => ContDiff.smul ?_ contDiff_const
    have h1 : ContDiff ℝ 1 fun y : (Zs δ h0 hmono 3) 0 × (ℝ × ℝ) => evZ y.1 y.2 := by
      have := contDiff_evZ (δ := δ) (h0 := h0) (hmono := hmono) 0
      simpa using this
    have h2 : ContDiff ℝ 1 fun y : (Fin (Module.finrank ℝ V) → (Zs δ h0 hmono 3) 0) × ℂ =>
        ((y.1 l, stripInv z₀ ρ y.2) : (Zs δ h0 hmono 3) 0 × (ℝ × ℝ)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ V) =>
        (Zs δ h0 hmono 3) 0) l).contDiff.comp contDiff_fst).prodMk
        (((contDiff_stripInv z₀ ρ).of_le (by exact_mod_cast le_top)).comp contDiff_snd)
    exact h1.comp h2
  have hrc : ContinuousOn (fun y : X 0 × ℂ => ((fun l => r l y.1, y.2) :
      (Fin (Module.finrank ℝ V) → (Zs δ h0 hmono 3) 0) × ℂ)) (N ×ˢ ball z₀ ρ) :=
    (continuousOn_pi.2 fun l => (continuousOn_of_isScSmooth (hr l)).comp continuousOn_fst
      fun y hy => hy.1).prodMk continuousOn_snd
  have hs : ∀ x, ContDiff ℝ 1 fun z => Θ (fun l => r l x, z) := fun x =>
    hΘ.comp (contDiff_const.prodMk contDiff_id)
  have he : ∀ x ∈ N, ∀ z ∈ ball z₀ ρ, F x =ᶠ[𝓝 z] fun z => Θ (fun l => r l x, z) :=
    fun x hx z hz => by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hv x hx w hw
  refine ⟨(hΘ.continuous.comp_continuousOn hrc).congr fun y hy => hv y.1 hy.1 y.2 hy.2,
    fun x hx => (hs x).contDiffOn.congr fun z hz => hv x hx z hz, ?_⟩
  have h1 : Continuous fun y => (fderiv ℝ Θ y).comp (ContinuousLinearMap.inr ℝ
      (Fin (Module.finrank ℝ V) → (Zs δ h0 hmono 3) 0) ℂ) :=
    (hΘ.continuous_fderiv one_ne_zero).clm_comp continuous_const
  refine (h1.comp_continuousOn hrc).congr fun y hy => ?_
  change fderiv ℝ (F y.1) y.2 = _
  rw [(he y.1 hy.1 y.2 hy.2).fderiv_eq]
  have h2 : HasFDerivAt Θ (fderiv ℝ Θ (fun l => r l y.1, y.2)) (fun l => r l y.1, y.2) :=
    ((hΘ.differentiable one_ne_zero) _).hasFDerivAt
  exact (h2.comp y.2 (hasFDerivAt_prodMk_right (fun l => r l y.1) y.2)).fderiv

end Eval

/-! ## 6. Operations -/

section Operations

variable {F F' : X 0 → ℂ → V} {N : Set (X 0)} {ρ : ℝ} {x₀ : X 0} {z₀ : ℂ}

lemma injective_fderiv_stripAt (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (stripAt z₀ ρ) a) := by
  refine Function.LeftInverse.injective (g := fderiv ℝ (stripInv z₀ ρ) (stripAt z₀ ρ a)) fun v => ?_
  have h3 : DifferentiableAt ℝ (stripAt z₀ ρ) a := ((contDiff_stripAt z₀ ρ).differentiable (by simp)) _
  have h5 : DifferentiableAt ℝ (stripInv z₀ ρ) (stripAt z₀ ρ a) :=
    ((contDiff_stripInv z₀ ρ).differentiable (by simp)) _
  have h6 := fderiv_comp a h5 h3
  have h7 : stripInv z₀ ρ ∘ stripAt z₀ ρ = id := funext (stripInv_stripAt z₀ hρ)
  rw [h7, fderiv_id] at h6
  exact (congrArg (fun L => L v) h6).symm

lemma injective_fderiv_stripInv (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    Function.Injective (fderiv ℝ (stripInv z₀ ρ) z) := by
  refine Function.LeftInverse.injective (g := fderiv ℝ (stripAt z₀ ρ) (stripInv z₀ ρ z)) fun v => ?_
  have h3 : DifferentiableAt ℝ (stripInv z₀ ρ) z := ((contDiff_stripInv z₀ ρ).differentiable (by simp)) _
  have h5 : DifferentiableAt ℝ (stripAt z₀ ρ) (stripInv z₀ ρ z) :=
    ((contDiff_stripAt z₀ ρ).differentiable (by simp)) _
  have h6 := fderiv_comp z h5 h3
  have h7 : stripAt z₀ ρ ∘ stripInv z₀ ρ = id := funext (stripAt_stripInv z₀ hρ)
  rw [h7, fderiv_id] at h6
  exact (congrArg (fun L => L v) h6).symm

lemma ScAtWith.continuous_cyl (hF : ScAtWith δ h0 hmono N ρ F z₀) {x : X 0} (hx : x ∈ N) :
    Continuous fun p => chiP p • F x (stripAt z₀ ρ p) := by
  have h1 : ContinuousOn (fun p => F x (stripAt z₀ ρ p)) (stripAt z₀ ρ ⁻¹' ball z₀ (2 * ρ)) :=
    ContinuousOn.comp (g := F x) (f := stripAt z₀ ρ) (t := ball z₀ (2 * ρ)) (hF.cont x hx)
      (contDiff_stripAt z₀ ρ).continuous.continuousOn fun p hp => hp
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : stripAt z₀ ρ p ∈ ball z₀ (2 * ρ)
  · exact contDiff_chiP.continuous.continuousAt.smul
      (h1.continuousAt ((isOpen_ball.preimage (contDiff_stripAt z₀ ρ).continuous).mem_nhds hp))
  · have hK : p ∉ KP := fun hK => hp (by
      have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := hK
      rw [mem_ball, dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 (by linarith [hF.pos]) ?_
      rw [norm_stripAt_sub_sq]
      nlinarith [pow_pos hF.pos 2])
    refine (continuousAt_const (y := (0 : V))).congr ?_
    filter_upwards [isClosed_KP.isOpen_compl.mem_nhds hK] with q hq
    rw [chiP_eq_zero_of hq, zero_smul]

/-- Restriction to a smaller disc. -/
theorem ScAtWith.shrink (hF : ScAtWith δ h0 hmono N ρ F z₀) {ρ' : ℝ} (hρ' : 0 < ρ')
    (h : 2 * ρ' < ρ) : ScAtWith δ h0 hmono N ρ' F z₀ := by
  refine ⟨hF.isOpen, hρ', fun x hx => (hF.cont x hx).mono (ball_subset_ball (by linarith [hF.pos])), ?_⟩
  exact hF.reparam (P := ℝ) hF.isOpen subset_rfl (θ := fun _ => 0)
    (isScSmooth_const_val (isScDomain_open hF.isOpen) (0 : ℝ)) isOpen_univ (fun _ _ => mem_univ _)
    isCompact_KP KP_subset_openStrip (b := fun y => chiP y.2) (contDiff_chiP.comp contDiff_snd)
    (fun y hy => chiP_eq_zero_of hy) (Ψ := fun y => stripAt z₀ ρ' y.2)
    ((contDiff_stripAt z₀ ρ').comp contDiff_snd) (fun _ _ a ha => stripAt_mem_ball hρ' h ha)
    (fun _ _ => (Function.LeftInverse.injective (stripInv_stripAt z₀ hρ')).injOn)
    (fun _ _ a _ => injective_fderiv_stripAt z₀ hρ' a)

/-- `F` can be read on arbitrarily small neighbourhoods. -/
theorem ScAt.exists_small (hF : ScAt δ h0 hmono F x₀ z₀) {O : Set (X 0 × ℂ)} (hO : O ∈ 𝓝 (x₀, z₀)) :
    ∃ N ρ, x₀ ∈ N ∧ ScAtWith δ h0 hmono N ρ F z₀ ∧ N ×ˢ ball z₀ (2 * ρ) ⊆ O := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  obtain ⟨N₁, hN₁, M, hM, hNM⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨N₂, h2, h3, h4⟩ := _root_.mem_nhds_iff.1 hN₁
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.1 hM
  have hρ := h.pos
  have hm : 0 < min (ρ / 4) (ε / 4) := by positivity
  have hm1 : min (ρ / 4) (ε / 4) ≤ ρ / 4 := min_le_left _ _
  have hm2 : min (ρ / 4) (ε / 4) ≤ ε / 4 := min_le_right _ _
  refine ⟨N ∩ N₂, min (ρ / 4) (ε / 4), ⟨hx, h4⟩,
    (h.shrink hm (by linarith)).restrict (h.isOpen.inter h3) inter_subset_left, fun y hy => ?_⟩
  exact hNM ⟨h2 hy.1.2, hεM (ball_subset_ball (by linarith) hy.2)⟩

theorem ScAt.congr (hF : ScAt δ h0 hmono F x₀ z₀)
    (h : ∀ᶠ y : X 0 × ℂ in 𝓝 (x₀, z₀), F y.1 y.2 = F' y.1 y.2) : ScAt δ h0 hmono F' x₀ z₀ := by
  obtain ⟨N, ρ, hx, h1, h2⟩ := hF.exists_small h
  refine ⟨N, ρ, hx, h1.isOpen, h1.pos, fun x hx => (h1.cont x hx).congr fun z hz =>
    (h2 (Set.mk_mem_prod hx hz)).symm, h1.cyl.congr fun x hx => funext fun p => ?_⟩
  by_cases hp : p ∈ KP
  · have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := hp
    have : stripAt z₀ ρ p ∈ ball z₀ (2 * ρ) := by
      rw [mem_ball, dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 (by linarith [h1.pos]) ?_
      rw [norm_stripAt_sub_sq]
      nlinarith [pow_pos h1.pos 2]
    exact congrArg _ (h2 (Set.mk_mem_prod hx this))
  · rw [chiP_eq_zero_of hp, zero_smul, zero_smul]

/-- **Composition with a smooth family of local diffeomorphisms** (Theorem 2.55). -/
theorem ScAt.comp {z₁ : ℂ} (hF : ScAt δ h0 hmono F x₀ z₁) {N' : Set (X 0)} (hN' : IsOpen N')
    (hx₀ : x₀ ∈ N') {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {G : P × ℂ → ℂ}
    (hG : ∀ᶠ y in 𝓝 (θ x₀, z₀), ContDiffAt ℝ ∞ G y) (hG0 : G (θ x₀, z₀) = z₁)
    (hinj : Function.Injective (fderiv ℝ (fun z => G (θ x₀, z)) z₀)) :
    ScAt δ h0 hmono (fun x z => F x (G (θ x, z))) x₀ z₀ := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  have hN := h.isOpen.inter hN'
  have hdom := isScDomain_open hN
  have hsm := contDiff_stripInv z₁ ρ
  have h0' : G (θ x₀, z₀) ∈ ball z₁ ρ := by rw [hG0]; exact mem_ball_self h.pos
  have hms : ∀ {z}, z ∈ ball z₁ ρ → stripInv z₁ ρ z ∈ openStrip ∧ chiP (stripInv z₁ ρ z) = 1 :=
    fun {z} hz => by
      have h1 : stripAt z₁ ρ (stripInv z₁ ρ z) ∈ ball z₁ ρ := by
        rw [stripAt_stripInv _ h.pos]; exact hz
      exact ⟨mem_openStrip_of_sq (by linarith [stripAt_sq_le h.pos h1]), chiP_eq_one_of_stripAt h.pos h1⟩
  have key := (h.cyl.restrict hdom inter_subset_left).scAt hN
    (fun x hx => (h.continuous_cyl hx.1).continuousOn) (IsScSmooth.of_subset hdom inter_subset_right hθ)
    ⟨hx, hx₀⟩ (g := fun y => stripInv z₁ ρ (G y)) (z₀ := z₀)
    (hG.mono fun y hy => hsm.contDiffAt.comp y hy) (hms h0').1 (by
      have h2 : DifferentiableAt ℝ (fun z => G (θ x₀, z)) z₀ :=
        ((hG.self_of_nhds.differentiableAt (by simp)).comp z₀
          (hasFDerivAt_prodMk_right (θ x₀) z₀).differentiableAt)
      have h3 : DifferentiableAt ℝ (stripInv z₁ ρ) (G (θ x₀, z₀)) := (hsm.differentiable (by simp)) _
      have h4 : fderiv ℝ (fun z => stripInv z₁ ρ (G (θ x₀, z))) z₀ =
          (fderiv ℝ (stripInv z₁ ρ) (G (θ x₀, z₀))).comp (fderiv ℝ (fun z => G (θ x₀, z)) z₀) :=
        fderiv_comp (g := stripInv z₁ ρ) (f := fun z => G (θ x₀, z)) z₀ h3 h2
      rw [h4]
      exact (injective_fderiv_stripInv z₁ h.pos _).comp hinj)
  refine key.congr ?_
  have hc : ContinuousAt (fun y : X 0 × ℂ => G (θ y.1, y.2)) (x₀, z₀) := by
    have h5 : ContinuousAt (fun y : X 0 × ℂ => ((θ y.1, y.2) : P × ℂ)) (x₀, z₀) :=
      (((continuousOn_of_isScSmooth hθ).continuousAt (hN'.mem_nhds hx₀)).comp
        (x := (x₀, z₀)) continuousAt_fst).prodMk continuousAt_snd
    exact ContinuousAt.comp (g := G) (f := fun y : X 0 × ℂ => ((θ y.1, y.2) : P × ℂ))
      hG.self_of_nhds.continuousAt h5
  filter_upwards [hc.preimage_mem_nhds (isOpen_ball.mem_nhds h0')] with y hy
  rw [(hms hy).2, one_smul, stripAt_stripInv _ h.pos]

/-- `x ↦ F(x)` is sc-smooth near all points near `(x₀, z₀)`. -/
theorem ScAt.eventually (hF : ScAt δ h0 hmono F x₀ z₀) :
    ∀ᶠ y : X 0 × ℂ in 𝓝 (x₀, z₀), ScAt δ h0 hmono F y.1 y.2 := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  filter_upwards [prod_mem_nhds (h.isOpen.mem_nhds hx) (ball_mem_nhds z₀ h.pos)] with y hy
  have hms : stripAt z₀ ρ (stripInv z₀ ρ y.2) ∈ ball z₀ ρ := by
    rw [stripAt_stripInv _ h.pos]; exact hy.2
  have hs := mem_openStrip_of_sq (p := stripInv z₀ ρ y.2) (by linarith [stripAt_sq_le h.pos hms])
  have key := h.cyl.scAt h.isOpen (fun x hx => (h.continuous_cyl hx).continuousOn) (P := ℝ)
    (θ := fun _ => 0) (isScSmooth_const_val (isScDomain_open h.isOpen) (0 : ℝ)) hy.1
    (g := fun w => stripInv z₀ ρ w.2) (z₀ := y.2)
    (Eventually.of_forall fun w => ((contDiff_stripInv z₀ ρ).comp contDiff_snd).contDiffAt) hs
    (injective_fderiv_stripInv z₀ h.pos _)
  refine key.congr ?_
  filter_upwards [prod_mem_nhds univ_mem (isOpen_ball.mem_nhds hy.2)] with w hw
  have h1 : stripAt z₀ ρ (stripInv z₀ ρ w.2) ∈ ball z₀ ρ := by
    rw [stripAt_stripInv _ h.pos]; exact hw.2
  change chiP _ • F w.1 (stripAt z₀ ρ _) = _
  rw [chiP_eq_one_of_stripAt h.pos h1, one_smul, stripAt_stripInv _ h.pos]

lemma ScAt.continuousAt [FiniteDimensional ℝ V] (hF : ScAt δ h0 hmono F x₀ z₀) :
    ContinuousAt (fun y : X 0 × ℂ => F y.1 y.2) (x₀, z₀) := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  exact h.continuousOn_joint.1.continuousAt
    (prod_mem_nhds (h.isOpen.mem_nhds hx) (ball_mem_nhds z₀ h.pos))

lemma ScAt.clm (hF : ScAt δ h0 hmono F x₀ z₀) (L : V →L[ℝ] V') :
    ScAt δ h0 hmono (fun x z => L (F x z)) x₀ z₀ := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  exact ⟨N, ρ, hx, h.isOpen, h.pos, fun x hx => L.continuous.comp_continuousOn (h.cont x hx),
    (h.cyl.clm L).congr fun x _ => funext fun p => map_smul L _ _⟩

lemma ScAt.prodMk (hF : ScAt δ h0 hmono F x₀ z₀) {H : X 0 → ℂ → W} (hH : ScAt δ h0 hmono H x₀ z₀) :
    ScAt δ h0 hmono (fun x z => (F x z, H x z)) x₀ z₀ := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  obtain ⟨N', ρ', hx', h'⟩ := hH
  have hm : 0 < min (ρ / 4) (ρ' / 4) := by have := h.pos; have := h'.pos; positivity
  have hm1 : min (ρ / 4) (ρ' / 4) ≤ ρ / 4 := min_le_left _ _
  have hm2 : min (ρ / 4) (ρ' / 4) ≤ ρ' / 4 := min_le_right _ _
  have hN := h.isOpen.inter h'.isOpen
  have g := (h.shrink hm (by linarith [h.pos])).restrict hN inter_subset_left
  have g' := (h'.shrink hm (by linarith [h'.pos])).restrict hN inter_subset_right
  exact ⟨N ∩ N', _, ⟨hx, hx'⟩, hN, hm, fun x hx => (g.cont x hx).prodMk (g'.cont x hx),
    (g.cyl.prodMk (isScDomain_open hN) g'.cyl).congr fun x _ => funext fun p => rfl⟩

/-- **Substitution in a smooth function**: `Φ(θ(x), z, F(x)(z))`. -/
theorem ScAt.smooth [FiniteDimensional ℝ V] (hF : ScAt δ h0 hmono F x₀ z₀) {N' : Set (X 0)}
    (hN' : IsOpen N') (hx₀ : x₀ ∈ N') {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ)
    {Φ : (P × ℂ) × V → V'} (hΦ : ∀ᶠ y in 𝓝 ((θ x₀, z₀), F x₀ z₀), ContDiffAt ℝ ∞ Φ y) :
    ScAt δ h0 hmono (fun x z => Φ ((θ x, z), F x z)) x₀ z₀ := by
  obtain ⟨Φ', hΦ', he⟩ := exists_contDiff_eventuallyEq hΦ
  have hc : ContinuousAt (fun y : X 0 × ℂ => (((θ y.1, y.2), F y.1 y.2) : (P × ℂ) × V)) (x₀, z₀) :=
    ((((continuousOn_of_isScSmooth hθ).continuousAt (hN'.mem_nhds hx₀)).comp
        (x := (x₀, z₀)) continuousAt_fst).prodMk continuousAt_snd).prodMk hF.continuousAt
  refine ScAt.congr (F := fun x z => Φ' ((θ x, z), F x z)) ?_ (hc.eventually he)
  obtain ⟨N, ρ, hx, h⟩ := hF
  have hρ4 : 0 < ρ / 4 := by linarith [h.pos]
  have hN := h.isOpen.inter hN'
  have hdom := isScDomain_open hN
  have g := (h.shrink hρ4 (by linarith)).restrict hN inter_subset_left
  have hθ' := IsScSmooth.of_subset hdom inter_subset_right hθ
  refine ⟨N ∩ N', ρ / 4, ⟨hx, hx₀⟩, hN, hρ4, fun x hx => ?_, ?_⟩
  · exact hΦ'.continuous.comp_continuousOn
      ((continuousOn_const.prodMk continuousOn_id).prodMk (g.cont x hx))
  · -- the reading with a cut-off equal to one on `KP`
    let e : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (7 - 32 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2))
    let K : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 7 / 32}
    have he : ContDiff ℝ ∞ e := Real.smoothTransition.contDiff.comp (by fun_prop)
    have he0 : ∀ p, p ∉ K → e p = 0 := fun p hp => Real.smoothTransition.zero_of_nonpos (by
      have : 7 / 32 < p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 := not_le.1 hp
      linarith)
    have he1 : ∀ p ∈ KP, e p = 1 := fun p hp => Real.smoothTransition.one_of_one_le (by
      have : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := hp
      linarith)
    have hK : IsCompact K := by
      refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2))
        |>.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun p hp => ?_
      have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 7 / 32 := hp
      constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]
    have hKs : K ⊆ openStrip := fun p hp => by
      have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 7 / 32 := hp
      refine ⟨mem_univ _, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1]
    have h1 : IsScCyl δ h0 hmono 3 (N ∩ N') fun x p => e p • F x (stripAt z₀ (ρ / 4) p) :=
      h.reparam (P := ℝ) hN inter_subset_left (θ := fun _ => 0) (isScSmooth_const_val hdom (0 : ℝ))
        isOpen_univ (fun _ _ => mem_univ _) hK hKs (b := fun y => e y.2) (he.comp contDiff_snd)
        (fun y hy => he0 _ hy) (Ψ := fun y => stripAt z₀ (ρ / 4) y.2)
        ((contDiff_stripAt z₀ (ρ / 4)).comp contDiff_snd) (fun _ _ a ha => by
          have ha' : a.1 ^ 2 + (a.2 - 1 / 2) ^ 2 ≤ 7 / 32 := ha
          rw [mem_ball, dist_eq_norm]
          refine lt_of_pow_lt_pow_left₀ 2 h.pos.le ?_
          rw [norm_stripAt_sub_sq]
          nlinarith [pow_pos h.pos 2])
        (fun _ _ => (Function.LeftInverse.injective (stripInv_stripAt z₀ hρ4)).injOn)
        (fun _ _ a _ => injective_fderiv_stripAt z₀ hρ4 a)
    have h2 := IsScCyl.smoothSubst (P := P) hdom hθ' (c := fun _ => (0 : V))
      (fun ℓ => by simpa using isScSmooth_const_val hdom (0 : ℝ)) h1 isCompact_KP KP_subset_openStrip
      contDiff_chiP (fun p hp => chiP_eq_zero_of hp)
      (Φ := fun y => Φ' ((y.1.1, stripAt z₀ (ρ / 4) y.1.2), y.2))
      (hΦ'.comp (((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_stripAt z₀ (ρ / 4)).comp
        (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd))
    refine h2.congr fun x _ => funext fun p => ?_
    by_cases hp : p ∈ KP
    · rw [he1 p hp, one_smul, zero_add]
    · rw [chiP_eq_zero_of hp, zero_smul, zero_smul]

/-- A smooth function of the parameter and the point. -/
theorem scAt_const {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N') {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {Φ : P × ℂ → V}
    (hΦ : ∀ᶠ y in 𝓝 (θ x₀, z₀), ContDiffAt ℝ ∞ Φ y) :
    ScAt δ h0 hmono (fun x z => Φ (θ x, z)) x₀ z₀ := by
  obtain ⟨Φ', hΦ', he⟩ := exists_contDiff_eventuallyEq hΦ
  have hc : ContinuousAt (fun y : X 0 × ℂ => ((θ y.1, y.2) : P × ℂ)) (x₀, z₀) :=
    (((continuousOn_of_isScSmooth hθ).continuousAt (hN'.mem_nhds hx₀)).comp
        (x := (x₀, z₀)) continuousAt_fst).prodMk continuousAt_snd
  refine ScAt.congr (F := fun x z => Φ' (θ x, z)) ?_ (hc.eventually he)
  refine ⟨N', 1, hx₀, hN', one_pos, fun x _ => (hΦ'.continuous.comp
    (Continuous.prodMk_right (θ x))).continuousOn, ?_⟩
  exact isScCyl_smoothFamily (b := fun y : P × (ℝ × ℝ) => chiP y.2 • Φ' (y.1, stripAt z₀ 1 y.2))
    (isScDomain_open hN') hθ isCompact_KP KP_subset_openStrip
    ((contDiff_chiP.comp contDiff_snd).smul (hΦ'.comp (contDiff_fst.prodMk
      ((contDiff_stripAt z₀ 1).comp contDiff_snd))))
    (fun y hy => by rw [chiP_eq_zero_of hy, zero_smul])

end Operations

end GWMemoir.General
