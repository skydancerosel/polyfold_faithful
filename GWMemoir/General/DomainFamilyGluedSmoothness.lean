import GWMemoir.General.DomainFamilyGluedSolution

/-!
# Continuity and smoothness of the glued isomorphisms

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

## Main results

* **`contDiffAt_of_circle`**: a family of holomorphic functions, whose values on a circle are smooth in the
  parameter, is smooth in the parameter and the point.
* `DiscAtlas.continuousAt_psi`: `(u, x) ↦ ψ_u(x)` is continuous.
* `Neck.mult`: the factor `1 + β(w) μ(c / w)`; its smoothness.
* `NeckFrame.glued`: the glued map of a solution.
* **`NeckFrame.contMDiffAt_glued`**, **`NeckFrame.continuousAt_glued`**: it depends smoothly, and continuously,
  on the parameters and the point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

/-! ## 1. Families of holomorphic functions -/

section Circle

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The points of a circle, with a parameter. -/
def circPar (w₁ : ℂ) (ρ : ℝ) (t : W) : C(Ang, W × ℂ) := ⟨fun θ => (t, w₁ + circleMap 0 ρ θ),
  continuous_const.prodMk (continuous_const.add ((continuous_circleMap 0 ρ).comp continuous_subtype_val))⟩

lemma contDiff_circPar (w₁ : ℂ) (ρ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (circPar (W := W) w₁ ρ) := by
  let T : W →L[ℝ] C(Ang, W × ℂ) := LinearMap.mkContinuous
    { toFun := fun t => ContinuousMap.const Ang (t, (0 : ℂ))
      map_add' := fun a b => by ext θ <;> simp
      map_smul' := fun r a => by ext θ <;> simp } 1 fun t => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun θ => ?_
    change ‖(t, (0 : ℂ))‖ ≤ _
    exact max_le le_rfl (by rw [norm_zero]; exact norm_nonneg _)
  have e : circPar (W := W) w₁ ρ = fun t => T t + circPar w₁ ρ 0 := by
    funext t
    refine ContinuousMap.ext fun θ => ?_
    change (t, w₁ + circleMap 0 ρ θ) = (t, (0 : ℂ)) + ((0 : W), w₁ + circleMap 0 ρ θ)
    simp
  rw [e]
  exact T.contDiff.add contDiff_const

/-- **Smoothness from the values on a circle.** -/
theorem contDiffAt_of_circle (n : ℕ) {G f m : W → ℂ → ℂ} {t₀ : W} {w₁ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ᶠ t in 𝓝 t₀, DifferentiableOn ℂ (G t) (ball w₁ (2 * ρ))) {Γ : W → C(Ang, ℂ)}
    (hΓ : ContDiffAt ℝ n Γ t₀) (hΓf : ∀ᶠ t in 𝓝 t₀, ∀ θ : Ang, Γ t θ = f t (w₁ + circleMap 0 ρ θ))
    (hm : ∀ w, ‖w - w₁‖ = ρ → ContDiffAt ℝ n (fun p : W × ℂ => m p.1 p.2) (t₀, w))
    (hG : ∀ᶠ t in 𝓝 t₀, ∀ w, ‖w - w₁‖ = ρ → G t w = f t w * m t w) :
    ContDiffAt ℝ n (fun p : W × ℂ => G p.1 p.2) (t₀, w₁) := by
  have hon : ∀ θ : ℝ, ‖w₁ + circleMap 0 ρ θ - w₁‖ = ρ := fun θ => by
    rw [add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hρ]
  obtain ⟨M, hM, hMe⟩ := exists_superposeC (g := circPar (W := W) w₁ ρ) (a₀ := t₀)
    (contDiff_circPar w₁ ρ).contDiffAt (Φ := fun p : W × ℂ => m p.1 p.2) fun θ => hm _ (hon θ)
  have h1 : ContDiffAt ℝ n (fun p : W × ℂ => circQ ρ (p.2 - w₁) (circ ρ * (Γ p.1 * M p.1))) (t₀, w₁) := by
    have a1 : ContDiffAt ℝ n (fun p : W × ℂ => circK ρ (p.2 - w₁)) (t₀, w₁) := by
      refine ContDiffAt.comp (t₀, w₁) (g := circK ρ) (f := fun p : W × ℂ => p.2 - w₁) ?_
        (contDiffAt_snd.sub contDiffAt_const)
      have h2 : ‖w₁ - w₁‖ < ρ := by rw [sub_self, norm_zero]; exact hρ
      exact (contDiffAt_circK h2).of_le (by exact_mod_cast le_top)
    have a2 : ContDiffAt ℝ n (fun p : W × ℂ => Γ p.1 * M p.1) (t₀, w₁) :=
      ContDiffAt.comp (t₀, w₁) (g := fun t => Γ t * M t) (hΓ.mul hM) contDiffAt_fst
    exact (circInt.contDiff.contDiffAt.comp _ a1).clm_apply (contDiffAt_const.mul a2)
  refine h1.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ p : W × ℂ in 𝓝 (t₀, w₁), ‖p.2 - w₁‖ < ρ := by
    have : ContinuousAt (fun p : W × ℂ => ‖p.2 - w₁‖) (t₀, w₁) := by fun_prop
    exact this.eventually (gt_mem_nhds (by simpa using hρ))
  filter_upwards [(continuousAt_fst (p := (t₀, w₁))).eventually (hol.and (hΓf.and (hMe.and hG))), h3]
    with p ⟨b1, b2, b3, b4⟩ b5
  have b6 : DifferentiableOn ℂ (fun ξ => G p.1 (w₁ + ξ)) (ball 0 (2 * ρ)) := fun ξ hξ => by
    have c1 : w₁ + ξ ∈ ball w₁ (2 * ρ) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hξ
    have c2 : DifferentiableAt ℂ (fun ξ => G p.1 (w₁ + ξ)) ξ :=
      DifferentiableAt.comp ξ (g := G p.1) ((b1 _ c1).differentiableAt (isOpen_ball.mem_nhds c1))
        ((differentiableAt_const _).add differentiableAt_id)
    exact c2.differentiableWithinAt
  have b7 : DiffContOnCl ℂ (fun ξ => G p.1 (w₁ + ξ)) (ball 0 ρ) := by
    refine DifferentiableOn.diffContOnCl (b6.mono ?_)
    rw [closure_ball _ hρ.ne']
    exact closedBall_subset_ball (by linarith)
  symm
  refine (circQ_eq hρ b5 (h := fun w => w * G p.1 (w₁ + w)) b7 (fun _ _ => rfl) fun θ => ?_).trans ?_
  · change circleMap 0 ρ θ * (Γ p.1 θ * M p.1 θ) = _
    rw [b2, b3, b4 _ (hon θ)]; rfl
  · rw [add_sub_cancel]

end Circle

/-! ## 2. Continuity -/

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S}

section Psi

variable {k₀ : AlmostComplexStructure E2 X.S} {𝒜 : DiscAtlas k₀ Z} {L : LocalAddition E2 X.S}

/-- **The map `(u, x) ↦ ψ_u(x)` is continuous.** -/
theorem DiscAtlas.continuousAt_psi {u : 𝒜.FieldSpace} (hu : ∀ᶠ v in 𝓝 u, 𝒜.GoodData L v) (x : X.S) :
    ContinuousAt (fun q : 𝒜.FieldSpace × X.S => 𝒜.psi L q.1 q.2) (u, x) := by
  obtain ⟨i, hx, hd⟩ := 𝒜.cover x
  have hz : 𝒜.ψ i x ∈ Disc := mem_closedBall_zero_iff.2 hd.le
  have hch : ContinuousAt (fun q : 𝒜.FieldSpace × X.S => 𝒜.ψ i q.2) (u, x) :=
    ContinuousAt.comp (g := 𝒜.ψ i) (f := fun q : 𝒜.FieldSpace × X.S => q.2) (x := (u, x))
      ((𝒜.ψ i).continuousAt hx) continuousAt_snd
  have h1 : ContinuousAt (fun q : 𝒜.FieldSpace × X.S => (q.1.1 i).1.fn (𝒜.ψ i q.2)) (u, x) := by
    have a1 : ContinuousAt (fun q : 𝒜.FieldSpace × X.S => (u.1 i).1.fn (𝒜.ψ i q.2)) (u, x) := by
      have b0 : ContinuousOn ((u.1 i).1.fn) Disc := (u.1 i).1.continuousOn_fn
      have b1 : ContinuousAt ((u.1 i).1.fn) (𝒜.ψ i x) := b0.continuousAt
          (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hd)) ball_subset_closedBall)
      exact ContinuousAt.comp (f := fun q : 𝒜.FieldSpace × X.S => 𝒜.ψ i q.2) (x := (u, x)) b1 hch
    have a2 : Tendsto (fun q : 𝒜.FieldSpace × X.S => ((q.1 - u).1 i).1.fn (𝒜.ψ i q.2)) (𝓝 (u, x)) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun q : 𝒜.FieldSpace × X.S => ‖q.1 - u‖) (fun q => 𝒜.norm_value_le i _ _) ?_
      have : ContinuousAt (fun q : 𝒜.FieldSpace × X.S => ‖q.1 - u‖) (u, x) :=
        (continuousAt_fst.sub continuousAt_const).norm
      simpa [ContinuousAt] using this
    have a3 := a1.tendsto.add a2
    rw [add_zero] at a3
    refine a3.congr fun q => ?_
    rw [← HolderSpace.fn_add]
    congr 1
    change (u.1 i).1 + ((q.1.1 i).1 - (u.1 i).1) = _
    rw [add_sub_cancel]
  have hdom := (hu.self_of_nhds i _ hz).1
  have h2 : ContinuousAt (fun q : 𝒜.FieldSpace × X.S =>
      exR L (𝒜.ψ i) (𝒜.ψ i q.2, (q.1.1 i).1.fn (𝒜.ψ i q.2))) (u, x) :=
    ContinuousAt.comp (g := exR L (𝒜.ψ i)) (x := (u, x))
      (f := fun q : 𝒜.FieldSpace × X.S => (𝒜.ψ i q.2, (q.1.1 i).1.fn (𝒜.ψ i q.2)))
      (contDiffAt_exR (𝒜.smooth i) hdom).continuousAt (hch.prodMk h1)
  have h3 := ContinuousAt.comp (g := (𝒜.ψ i).symm) (x := (u, x))
    (f := fun q : 𝒜.FieldSpace × X.S => exR L (𝒜.ψ i) (𝒜.ψ i q.2, (q.1.1 i).1.fn (𝒜.ψ i q.2)))
    ((𝒜.ψ i).symm.continuousAt (exR_mem_target hdom)) h2
  refine h3.congr ?_
  have hn : ∀ᶠ y in 𝓝 x, y ∈ (𝒜.ψ i).source ∧ 𝒜.ψ i y ∈ Disc :=
    Filter.Eventually.and ((𝒜.ψ i).open_source.mem_nhds hx) (((𝒜.ψ i).continuousAt hx).preimage_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hd)) ball_subset_closedBall))
  filter_upwards [(continuousAt_fst (p := (u, x))).eventually hu, (continuousAt_snd (p := (u, x))).eventually hn]
    with q hq hqx
  obtain ⟨h5, h6⟩ := hq.read hqx.1 hqx.2
  change (𝒜.ψ i).symm (exR L (𝒜.ψ i) (𝒜.ψ i q.2, (q.1.1 i).1.fn (𝒜.ψ i q.2))) = _
  rw [← h6, (𝒜.ψ i).left_inv h5]

end Psi

/-! ## 3. The factor in the necks -/

/-- Quotients of complex functions which are smooth over `ℝ`. -/
lemma contDiffAt_div_real {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : WithTop ℕ∞} {f g : A → ℂ}
    {a : A} (hf : ContDiffAt ℝ n f a) (hg : ContDiffAt ℝ n g a) (h : g a ≠ 0) :
    ContDiffAt ℝ n (fun a => f a / g a) a := by
  simp only [div_eq_mul_inv]; exact hf.mul (hg.inv h)

namespace Neck

variable {k : AlmostComplexStructure E2 X.S} (n : Neck k) (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S)

/-- **The factor** `1 + β(w) μ(c / w)`. -/
def mult (c : ℂ) (u : 𝒜.FieldSpace) (w : ℂ) : ℂ := 1 + n.β w * n.muX 𝒜 L u (c / w)

lemma gx_eq_mult (c : ℂ) (u : 𝒜.FieldSpace) (w : ℂ) : n.gx 𝒜 L c u w = n.fx 𝒜 L u w * n.mult 𝒜 L c u w := rfl

variable {𝒜 L}

/-- The factor is a smooth function of `(c, u, w)`. -/
lemma contDiffAt_mult {c : ℂ} {u : 𝒜.FieldSpace} {w : ℂ} (hw : w ≠ 0) (hc : ‖c / w‖ < n.R)
    (hu : ∀ᶠ v in 𝓝 u, 𝒜.ReadOK L n.φ₁' n.circγ v) (hQ : circQ n.R (c / w) (n.outer 𝒜 L u) ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : (ℂ × 𝒜.FieldSpace) × ℂ => n.mult 𝒜 L a.1.1 a.1.2 a.2) ((c, u), w) := by
  have e1 : ContDiffAt ℝ ∞ (fun a : (ℂ × 𝒜.FieldSpace) × ℂ => a.1.1 / a.2) ((c, u), w) :=
    contDiffAt_div_real (f := fun a : (ℂ × 𝒜.FieldSpace) × ℂ => a.1.1) (g := fun a => a.2)
      contDiffAt_fst.fst contDiffAt_snd hw
  have e2 : ContDiffAt ℝ ∞ (fun a : (ℂ × 𝒜.FieldSpace) × ℂ => n.outer 𝒜 L a.1.2) ((c, u), w) :=
    ContDiffAt.comp ((c, u), w) (g := n.outer 𝒜 L) (n.contDiffAt_outer 𝒜 L hu) contDiffAt_fst.snd
  have e3 : ContDiffAt ℝ ∞ (fun a : (ℂ × 𝒜.FieldSpace) × ℂ => circQ n.R (a.1.1 / a.2) (n.outer 𝒜 L a.1.2))
      ((c, u), w) :=
    (circInt.contDiff.contDiffAt.comp _ (ContDiffAt.comp ((c, u), w) (g := circK n.R)
      (f := fun a : (ℂ × 𝒜.FieldSpace) × ℂ => a.1.1 / a.2) (contDiffAt_circK hc) e1)).clm_apply e2
  have e4 : ContDiffAt ℝ ∞ (fun a : (ℂ × 𝒜.FieldSpace) × ℂ => circQ n.R 0 (n.outer 𝒜 L a.1.2)) ((c, u), w) :=
    contDiffAt_const.clm_apply e2
  have e5 : ContDiffAt ℝ ∞ (fun a : (ℂ × 𝒜.FieldSpace) × ℂ => (n.β a.2 : ℂ)) ((c, u), w) :=
    ContDiffAt.comp ((c, u), w) (g := fun w => (n.β w : ℂ))
      (Complex.ofRealCLM.contDiff.comp n.smooth_β).contDiffAt contDiffAt_snd
  exact contDiffAt_const.add (e5.mul ((contDiffAt_div_real e4 e3 hQ).sub contDiffAt_const))

end Neck

/-! ## 4. The glued maps -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → AlmostComplexStructure E2 X.S}
variable {𝒟 𝒟₁ : SmallDiskStructure X} (Q : NeckFrame 𝒟 𝒟₁) (hJ0 : J 0 = X.j) {𝒜 : DiscAtlas (J 0) Z}
  {L : LocalAddition E2 X.S}

/-- The conditions on the field `u` which hold for all small fields. -/
def NeckFrame.FieldOK (L : LocalAddition E2 X.S) (u : 𝒜.FieldSpace) : Prop :=
  𝒜.GoodData L u ∧ ∀ (x : nodalPts X) (w : ℂ), ‖w‖ ≤ 4 * Q.R → 𝒜.psi L u (𝒟.pt x w) ∈ 𝒟₁.disk x 1

variable (L) in
/-- **The glued map** of a solution. -/
def NeckFrame.glued (c : PlumbingPar X) (u : 𝒜.FieldSpace) : X.S → X.S :=
  NeckGluing.glueMap 𝒟 𝒟₁ (𝒜.psi L u) (fun x => (Q.neck hJ0 x).gx 𝒜 L (c.at' x) u) Q.R

variable {Q hJ0}

lemma NeckFrame.FieldOK.readOK {u : 𝒜.FieldSpace} (h : Q.FieldOK L u) (x : nodalPts X) :
    𝒜.ReadOK L (Q.neck hJ0 x).φ₁' (Q.neck hJ0 x).circγ u :=
  ⟨h.1, fun θ => (h.2 (partner x) _ (mem_closedBall_zero_iff.1 ((Q.neck hJ0 x).circle_mem θ))).1⟩

/-- Admissible coordinates are admissible for all parameters nearby, in a disc of a fixed radius. -/
lemma exists_adm_ball {T : Type*} [TopologicalSpace T] {c : T → PlumbingPar X} {t₀ : T}
    (hc : ContinuousAt c t₀) {R r : ℝ} (hr : 0 < r) {x : nodalPts X} {w₁ : ℂ} (hw : ‖w₁‖ < 4 * R)
    (h0 : w₁ ≠ 0) (ha : NeckAdm (c t₀) R r x w₁) : ∃ ρ > 0, ∀ᶠ t in 𝓝 t₀, ∀ w ∈ ball w₁ (2 * ρ),
      ‖w‖ < 4 * R ∧ w ≠ 0 ∧ NeckAdm (c t) R r x w := by
  have h1 : ‖(c t₀).at' x‖ / r < ‖w₁‖ := by
    by_cases h : (c t₀).at' x = 0
    · rw [h, norm_zero, zero_div]; exact norm_pos_iff.2 h0
    · exact ha.2 h
  have h2 : ContinuousAt (fun q : T × ℂ => ‖(c q.1).at' x‖ / r) (t₀, w₁) :=
    (ContinuousAt.comp (g := fun t => (c t).at' x) (f := fun q : T × ℂ => q.1) (x := (t₀, w₁))
      (continuousAt_at' hc x) continuousAt_fst).norm.div_const r
  have h3 : ContinuousAt (fun q : T × ℂ => ‖q.2‖) (t₀, w₁) := continuousAt_snd.norm
  have h4 := (h2.eventually_lt h3 h1).and (h3.eventually (gt_mem_nhds hw))
  obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 h4
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO₂
  refine ⟨ε / 2, by positivity, ?_⟩
  filter_upwards [hO₁] with t ht w hw'
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hw'
  obtain ⟨b1, b2⟩ : ‖(c t).at' x‖ / r < ‖w‖ ∧ ‖w‖ < 4 * R := hO (mk_mem_prod ht (hεO hw'))
  exact ⟨b2, norm_pos_iff.1 (lt_of_le_of_lt (by positivity) b1), b2.le, fun _ => b1⟩

/-- The circle `w₁ + ρ e^{iθ}` in the disc at `x`. -/
lemma exists_circle_disk (x : nodalPts X) {w₁ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ w ∈ ball w₁ (2 * ρ), ‖w‖ < 4 * Q.R) :
    ∃ γ : C(Ang, X.S), (∀ θ : Ang, γ θ = 𝒟.pt x (w₁ + circleMap 0 ρ θ)) ∧
      ∀ θ : Ang, ‖w₁ + circleMap 0 ρ θ‖ ≤ 4 * Q.R := by
  have h1 : ∀ θ : ℝ, ‖w₁ + circleMap 0 ρ θ‖ ≤ 4 * Q.R := fun θ => (h _ (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hρ]; linarith)).le
  refine ⟨⟨fun θ => 𝒟.pt x (w₁ + circleMap 0 ρ θ), ?_⟩, fun _ => rfl, fun θ => h1 θ⟩
  refine continuous_iff_continuousAt.2 fun θ => ?_
  exact ContinuousAt.comp (g := 𝒟.pt x) (f := fun θ : Ang => w₁ + circleMap 0 ρ θ)
    (contMDiffAt_pt ((h1 θ).trans Q.lt.le)).continuousAt
    (continuous_const.add ((continuous_circleMap 0 ρ).comp continuous_subtype_val)).continuousAt

section Smooth

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {τ τ' : W → AlmostComplexStructure E2 X.S} {c c' : W → PlumbingPar X} {u : W → 𝒜.FieldSpace} {t₀ : W}
  {r κ ρ : ℝ}

/-- **The function in a neck is smooth in the parameters and the point.** -/
theorem contDiffAt_gx_family (hc : ContDiffAt ℝ ∞ (fun t => (c t).1) t₀) (hu : ContDiffAt ℝ ∞ u t₀)
    (hOK : ∀ᶠ w in 𝓝 (u t₀), Q.FieldOK L w)
    (hN : ∀ᶠ t in 𝓝 t₀, NeckGluing 𝒟 𝒟₁ (τ t) (τ' t) (c t) (c' t) (𝒜.psi L (u t))
      (fun x => (Q.neck hJ0 x).gx 𝒜 L ((c t).at' x) (u t)) Q.R r κ ρ)
    (hQ : ∀ᶠ t in 𝓝 t₀, ∀ x w, NeckAdm (c t) Q.R r x w → ‖(c t).at' x / w‖ < Q.R ∧
      circQ Q.R ((c t).at' x / w) ((Q.neck hJ0 x).outer 𝒜 L (u t)) ≠ 0)
    {x : nodalPts X} {w₁ : ℂ} (hw : ‖w₁‖ < 4 * Q.R) (h0 : w₁ ≠ 0) (ha : NeckAdm (c t₀) Q.R r x w₁) :
    ContDiffAt ℝ ∞ (fun q : W × ℂ => (Q.neck hJ0 x).gx 𝒜 L ((c q.1).at' x) (u q.1) q.2) (t₀, w₁) := by
  have hcc : ContinuousAt c t₀ := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc.continuousAt
  obtain ⟨ρ₁, hρ₁, h1⟩ := exists_adm_ball hcc hN.self_of_nhds.r_pos hw h0 ha
  obtain ⟨γ, hγ, hγ4⟩ := exists_circle_disk (𝒟 := 𝒟) (Q := Q) x hρ₁ fun w hw => (h1.self_of_nhds w hw).1
  have hread : ∀ᶠ w in 𝓝 (u t₀), 𝒜.ReadOK L (𝒟₁.chart x) γ w := hOK.mono fun w hw =>
    ⟨hw.1, fun θ => by rw [hγ]; exact (hw.2 x _ (hγ4 θ)).1⟩
  have hut : Tendsto u (𝓝 t₀) (𝓝 (u t₀)) := hu.continuousAt
  refine contDiffAt_infty.2 fun n => ?_
  refine contDiffAt_of_circle n (G := fun t w => (Q.neck hJ0 x).gx 𝒜 L ((c t).at' x) (u t) w)
    (f := fun t w => (Q.neck hJ0 x).fx 𝒜 L (u t) w)
    (m := fun t w => (Q.neck hJ0 x).mult 𝒜 L ((c t).at' x) (u t) w) hρ₁ ?_
    (Γ := fun t => 𝒜.readC L (𝒟₁.chart x) γ (u t)) ?_ ?_ ?_ (Eventually.of_forall fun t w _ => rfl)
  · filter_upwards [h1, hN] with t b1 b2 w hw
    exact (b2.g_hol x w (b1 w hw).1 (b1 w hw).2.2).differentiableWithinAt
  · exact ((𝒜.contDiffAt_readC (HolChart.smoothChart (holChart_of_eq hJ0 (𝒟₁.hol x))) hread).comp t₀ hu).of_le
      (by exact_mod_cast le_top)
  · filter_upwards [hut.eventually hread] with t ht θ
    rw [ht.apply, hγ]; rfl
  · intro w hw'
    have hwb : w ∈ ball w₁ (2 * ρ₁) := by rw [mem_ball, dist_eq_norm, hw']; linarith
    obtain ⟨b1, b2, b3⟩ := h1.self_of_nhds w hwb
    obtain ⟨b4, b5⟩ := hQ.self_of_nhds x w b3
    have b6 := (Q.neck hJ0 x).contDiffAt_mult (𝒜 := 𝒜) (L := L) b2 b4 (hOK.mono fun w hw => hw.readOK x) b5
    have b7 : ContDiffAt ℝ ∞ (fun q : W × ℂ => (((c q.1).at' x, u q.1), q.2)) (t₀, w) := by
      have d1 : ContDiffAt ℝ ∞ (fun t => (c t).at' x) t₀ := contDiffAt_pi.1 hc (nodeOf x)
      exact ((ContDiffAt.comp (t₀, w) (g := fun t => (c t).at' x) d1 contDiffAt_fst).prodMk
        (ContDiffAt.comp (t₀, w) (g := u) hu contDiffAt_fst)).prodMk contDiffAt_snd
    exact (ContDiffAt.comp (t₀, w) (g := fun a : (ℂ × 𝒜.FieldSpace) × ℂ =>
      (Q.neck hJ0 x).mult 𝒜 L a.1.1 a.1.2 a.2) b6 b7).of_le (by exact_mod_cast le_top)

lemma contMDiffAt_pt_comp_chart {G : W × ℂ → ℂ} {x y : nodalPts X} {p : X.S}
    (hG : ContDiffAt ℝ ∞ G (t₀, 𝒟.chart x p)) (hp : p ∈ (𝒟.chart x).source)
    (h : ‖G (t₀, 𝒟.chart x p)‖ ≤ 1) : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : W × X.S => 𝒟₁.pt y (G (q.1, 𝒟.chart x q.2))) (t₀, p) := by
  have h2 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, W × ℂ) ∞
      (fun q : W × X.S => (q.1, 𝒟.chart x q.2)) (t₀, p) :=
    contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (t₀, p) ((𝒟.hol x).smooth _ hp) contMDiffAt_snd)
  have h3 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : W × X.S => G (q.1, 𝒟.chart x q.2)) (t₀, p) :=
    ContMDiffAt.comp (t₀, p) (g := G) hG.contMDiffAt h2
  exact ContMDiffAt.comp (t₀, p) (g := 𝒟₁.pt y) (contMDiffAt_pt h) h3

/-- **The glued maps are smooth in the parameters and the point.** -/
theorem NeckFrame.contMDiffAt_glued {N : (X.nodes → ℂ) × 𝒜.FieldSpace → 𝒜.EndSpace} {v : W → E}
    (hτ : SmoothJ τ t₀) (hv : ContDiffAt ℝ ∞ v t₀) (hJ : ∀ᶠ y in 𝓝 (v t₀), SmoothJ J y)
    (hc : ContDiffAt ℝ ∞ (fun t => (c t).1) t₀) (hu : ContDiffAt ℝ ∞ u t₀)
    (hOK : ∀ᶠ w in 𝓝 (u t₀), Q.FieldOK L w)
    (hsol : ∀ᶠ t in 𝓝 t₀, Q.IsSolution hJ0 N L (τ t) (c t).1 (u t) (v t))
    (hN : ∀ᶠ t in 𝓝 t₀, NeckGluing 𝒟 𝒟₁ (τ t) (τ' t) (c t) (c' t) (𝒜.psi L (u t))
      (fun x => (Q.neck hJ0 x).gx 𝒜 L ((c t).at' x) (u t)) Q.R r κ ρ)
    (hQ : ∀ᶠ t in 𝓝 t₀, ∀ x w, NeckAdm (c t) Q.R r x w → ‖(c t).at' x / w‖ < Q.R ∧
      circQ Q.R ((c t).at' x / w) ((Q.neck hJ0 x).outer 𝒜 L (u t)) ≠ 0)
    {p : X.S} (hp : p ∈ NeckGluing.lifts 𝒟 (c t₀) r) (hn : p ∉ nodalPts X) :
    ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : W × X.S => Q.glued hJ0 L (c q.1) (u q.1) q.2) (t₀, p) := by
  have h0 := hN.self_of_nhds
  rcases h0.cases p with ⟨x, hx⟩ | hoff
  · have hx' := disk_subset_cdisk _ _ hx
    have ha := h0.adm hx' hp
    have hw0 : 𝒟.chart x p ≠ 0 := fun h => hn (by
      have h1 := pt_chart hx.1
      rw [h, pt_zero] at h1
      exact h1 ▸ x.2)
    have h1 := contDiffAt_gx_family hc hu hOK hN hQ hx.2 hw0 ha
    have h4 := contMDiffAt_pt_comp_chart (𝒟 := 𝒟) (𝒟₁ := 𝒟₁) (x := x) (y := x) (p := p) h1 hx.1 (h0.g_lt x _ ha).le
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_fst (p := (t₀, p))).eventually hN,
      (continuousAt_snd (p := (t₀, p))).preimage_mem_nhds ((isOpen_disk x (4 * Q.R)).mem_nhds hx)] with q b1 b2
    exact b1.glueMap_disk (disk_subset_cdisk _ _ b2)
  · obtain ⟨i, hi, hd⟩ := 𝒜.cover p
    have hut : Tendsto u (𝓝 t₀) (𝓝 (u t₀)) := hu.continuousAt
    have hoff' := h0.eventually_off hoff
    have h1 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : W × X.S => 𝒜.psi L (u q.1) q.2) (t₀, p) := by
      refine contMDiffAt_psi_family (i := i) hτ hv hu hJ ((hut.eventually hOK).mono fun t ht => ht.1) hi hd ?_
      have ht := (𝒜.ψ i).map_source hi
      have hs : ContinuousAt (𝒜.ψ i).symm (𝒜.ψ i p) := (𝒜.ψ i).symm.continuousAt ht
      have hl := (𝒜.ψ i).left_inv hi
      have b1 : ∀ᶠ z in 𝓝 (𝒜.ψ i p), (∀ x, (𝒜.ψ i).symm z ∉ 𝒟.cdisk x (3 * Q.R)) ∧
          z ∈ (𝒜.ψ i).target ∧ ‖z‖ < 1 := by
        have b2 : Tendsto (𝒜.ψ i).symm (𝓝 (𝒜.ψ i p)) (𝓝 p) := by
          have b3 : Tendsto (𝒜.ψ i).symm (𝓝 (𝒜.ψ i p)) (𝓝 ((𝒜.ψ i).symm (𝒜.ψ i p))) := hs
          rwa [hl] at b3
        exact (b2.eventually hoff').and (((𝒜.ψ i).open_target.eventually_mem ht).and
          (continuous_norm.continuousAt.eventually (gt_mem_nhds hd)))
      filter_upwards [(continuousAt_fst (p := (t₀, 𝒜.ψ i p))).eventually hsol,
        (continuousAt_snd (p := (t₀, 𝒜.ψ i p))).eventually b1] with q c1 ⟨c2, c3, c4⟩
      have c5 := c1.holoAt_off (i := i) c2 ((𝒜.ψ i).map_target c3) (by rwa [(𝒜.ψ i).right_inv c3])
      rwa [(𝒜.ψ i).right_inv c3] at c5
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_fst (p := (t₀, p))).eventually hN,
      (continuousAt_snd (p := (t₀, p))).eventually hoff'] with q b1 b2
    exact b1.glueMap_off b2

end Smooth

/-- **The glued maps are continuous in the parameters and the point.** -/
theorem NeckFrame.continuousAt_glued {T : Type*} [TopologicalSpace T]
    {τ τ' : T → AlmostComplexStructure E2 X.S} {c c' : T → PlumbingPar X} {u : T → 𝒜.FieldSpace} {t₀ : T}
    {r κ ρ : ℝ} (hc : ContinuousAt c t₀) (hu : ContinuousAt u t₀)
    (hOK : ∀ᶠ w in 𝓝 (u t₀), Q.FieldOK L w)
    (hN : ∀ᶠ t in 𝓝 t₀, NeckGluing 𝒟 𝒟₁ (τ t) (τ' t) (c t) (c' t) (𝒜.psi L (u t))
      (fun x => (Q.neck hJ0 x).gx 𝒜 L ((c t).at' x) (u t)) Q.R r κ ρ)
    (hQ : ∀ᶠ t in 𝓝 t₀, ∀ x w, NeckAdm (c t) Q.R r x w → ‖(c t).at' x / w‖ < Q.R ∧
      circQ Q.R ((c t).at' x / w) ((Q.neck hJ0 x).outer 𝒜 L (u t)) ≠ 0)
    {p : X.S} (hp : p ∈ NeckGluing.lifts 𝒟 (c t₀) r) (hn : p ∉ nodalPts X) :
    ContinuousAt (fun q : T × X.S => Q.glued hJ0 L (c q.1) (u q.1) q.2) (t₀, p) := by
  have h0 := hN.self_of_nhds
  have hψ : ContinuousAt (fun q : T × X.S => 𝒜.psi L (u q.1) q.2) (t₀, p) :=
    ContinuousAt.comp (g := fun q : 𝒜.FieldSpace × X.S => 𝒜.psi L q.1 q.2) (x := (t₀, p))
      (f := fun q : T × X.S => (u q.1, q.2)) (𝒜.continuousAt_psi (hOK.mono fun w hw => hw.1) p)
      ((ContinuousAt.comp (g := u) (f := fun q : T × X.S => q.1) (x := (t₀, p)) hu continuousAt_fst).prodMk
        continuousAt_snd)
  rcases h0.cases p with ⟨x, hx⟩ | hoff
  · have hx' := disk_subset_cdisk _ _ hx
    have ha := h0.adm hx' hp
    have hw0 : 𝒟.chart x p ≠ 0 := fun h => hn (by
      have h1 := pt_chart hx.1
      rw [h, pt_zero] at h1
      exact h1 ▸ x.2)
    have hch : ContinuousAt (fun q : T × X.S => 𝒟.chart x q.2) (t₀, p) :=
      ContinuousAt.comp (g := 𝒟.chart x) (f := fun q : T × X.S => q.2) (x := (t₀, p))
        ((𝒟.chart x).continuousAt hx.1) continuousAt_snd
    obtain ⟨b4, b5⟩ := hQ.self_of_nhds x _ ha
    have h1 : ContinuousAt (fun q : T × X.S => (Q.neck hJ0 x).mult 𝒜 L ((c q.1).at' x) (u q.1) (𝒟.chart x q.2))
        (t₀, p) :=
      ContinuousAt.comp (g := fun a : (ℂ × 𝒜.FieldSpace) × ℂ => (Q.neck hJ0 x).mult 𝒜 L a.1.1 a.1.2 a.2)
        (f := fun q : T × X.S => (((c q.1).at' x, u q.1), 𝒟.chart x q.2)) (x := (t₀, p))
        ((Q.neck hJ0 x).contDiffAt_mult hw0 b4 (hOK.mono fun w hw => hw.readOK x) b5).continuousAt
        (((ContinuousAt.comp (g := fun t => (c t).at' x) (f := fun q : T × X.S => q.1) (x := (t₀, p))
          (continuousAt_at' hc x) continuousAt_fst).prodMk (ContinuousAt.comp (g := u)
            (f := fun q : T × X.S => q.1) (x := (t₀, p)) hu continuousAt_fst)).prodMk hch)
    have hmp := h0.maps x _ hx.2.le
    rw [pt_chart hx.1] at hmp
    have h2 : ContinuousAt (fun q : T × X.S => 𝒟₁.chart x (𝒜.psi L (u q.1) q.2)) (t₀, p) :=
      ContinuousAt.comp (g := 𝒟₁.chart x) (f := fun q : T × X.S => 𝒜.psi L (u q.1) q.2) (x := (t₀, p))
        ((𝒟₁.chart x).continuousAt hmp.1) hψ
    have h3 : ContinuousAt (fun q : T × X.S =>
        (Q.neck hJ0 x).gx 𝒜 L ((c q.1).at' x) (u q.1) (𝒟.chart x q.2)) (t₀, p) := by
      refine (h2.mul h1).congr ?_
      filter_upwards [(continuousAt_snd (p := (t₀, p))).preimage_mem_nhds
        ((isOpen_disk x (4 * Q.R)).mem_nhds hx)] with q b2
      rw [Neck.gx_eq_mult]
      change _ = 𝒟₁.chart x (𝒜.psi L (u q.1) (𝒟.pt x (𝒟.chart x q.2))) * _
      rw [pt_chart b2.1]; rfl
    have h4 := ContinuousAt.comp (g := 𝒟₁.pt x) (x := (t₀, p)) (f := fun q : T × X.S =>
        (Q.neck hJ0 x).gx 𝒜 L ((c q.1).at' x) (u q.1) (𝒟.chart x q.2))
      (contMDiffAt_pt (h0.g_lt x _ ha).le).continuousAt h3
    refine h4.congr ?_
    filter_upwards [(continuousAt_fst (p := (t₀, p))).eventually hN,
      (continuousAt_snd (p := (t₀, p))).preimage_mem_nhds ((isOpen_disk x (4 * Q.R)).mem_nhds hx)] with q b1 b2
    exact (b1.glueMap_disk (disk_subset_cdisk _ _ b2)).symm
  · refine hψ.congr ?_
    filter_upwards [(continuousAt_fst (p := (t₀, p))).eventually hN,
      (continuousAt_snd (p := (t₀, p))).eventually (h0.eventually_off hoff)] with q b1 b2
    exact (b1.glueMap_off b2).symm

end Glued

end GWMemoir.General
