import SFT.Building.StraightenDomainDiscs
import SFT.Perturbation.DiscCombination

/-!
# Families of germs of holomorphic coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

A family of germs `g_w(z)` at `z = 0`, `w` in a finite-dimensional space near `w₀`, which is smooth in `(w, z)` and holomorphic in `z`.  The families of coordinates at the free punctures which are used
for the discs have the form `h e^{G(w, h)}`, `h` a fixed coordinate.  This is the form of the coordinates at the nodal points in `NodalDiscs` and in `VaryGluing`.

* `IsHolFam`: the condition; `IsHolFam.comp`, `IsHolFam.comp_par`, sums, products.
* **`IsHolFam.exists_log`**: `g_w(z) = z exp V(w, z)` if `g_w(0) = 0`, `g_{w₀}'(0) ≠ 0`.
* **`IsHolFam.exists_discFamily`**: `z exp G(w, z)` is, up to the factor `exp G(w, 0)`, the germ at `0` of a `DiscFamily` with an inverse family.
* `IsHolFam.exists_inverse`: the family of the inverse germs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT.Perturbation

open SFT

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A family of holomorphic germs at `0`**, smooth in the parameter and the variable, near `(w₀, 0)`. -/
structure IsHolFam (g : W × ℂ → ℂ) (w₀ : W) : Prop where
  smooth : ∀ᶠ q in 𝓝 (w₀, (0 : ℂ)), ContDiffAt ℝ ∞ g q
  holo : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), DifferentiableAt ℂ (fun z => g (q.1, z)) q.2

/-- A property which holds near `(w₀, 0)` holds for all `w` near `w₀` near `0`. -/
lemma eventually_slices {w₀ : W} {p : W × ℂ → Prop} (h : ∀ᶠ q in 𝓝 (w₀, (0 : ℂ)), p q) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ z in 𝓝 (0 : ℂ), p (w, z) := by
  rw [nhds_prod_eq] at h; exact h.curry

lemma eventually_fst {w₀ : W} {p : W → Prop} (h : ∀ᶠ w in 𝓝 w₀, p w) : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), p q.1 := (continuous_fst.tendsto (w₀, (0 : ℂ))).eventually h

namespace IsHolFam

variable {g g' : W × ℂ → ℂ} {w₀ : W}

theorem congr (h : IsHolFam g w₀) (he : g' =ᶠ[𝓝 (w₀, (0 : ℂ))] g) : IsHolFam g' w₀ := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.smooth, he.eventually_nhds] with q a b using a.congr_of_eventuallyEq b
  · filter_upwards [h.holo, he.eventually_nhds] with q a b
    have h1 : Tendsto (fun z : ℂ => (q.1, z)) (𝓝 q.2) (𝓝 q) := (Continuous.prodMk_right q.1).tendsto q.2
    exact a.congr_of_eventuallyEq (h1.eventually b)

/-- The germs are analytic. -/
theorem analyticAt (h : IsHolFam g w₀) : ∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ (fun z => g (w, z)) 0 :=
  (eventually_slices h.holo).mono fun _ hw => Complex.analyticAt_iff_eventually_differentiableAt.2 hw

theorem analyticAt_self (h : IsHolFam g w₀) : AnalyticAt ℂ (fun z => g (w₀, z)) 0 := h.analyticAt.self_of_nhds

theorem continuousAt (h : IsHolFam g w₀) : ContinuousAt g (w₀, 0) := h.smooth.self_of_nhds.continuousAt

theorem add (h : IsHolFam g w₀) (h' : IsHolFam g' w₀) : IsHolFam (fun q => g q + g' q) w₀ :=
  ⟨(h.smooth.and h'.smooth).mono fun _ a => a.1.add a.2, (h.holo.and h'.holo).mono fun _ a => a.1.add a.2⟩

theorem sub (h : IsHolFam g w₀) (h' : IsHolFam g' w₀) : IsHolFam (fun q => g q - g' q) w₀ :=
  ⟨(h.smooth.and h'.smooth).mono fun _ a => a.1.sub a.2, (h.holo.and h'.holo).mono fun _ a => a.1.sub a.2⟩

theorem mul (h : IsHolFam g w₀) (h' : IsHolFam g' w₀) : IsHolFam (fun q => g q * g' q) w₀ :=
  ⟨(h.smooth.and h'.smooth).mono fun _ a => a.1.mul a.2, (h.holo.and h'.holo).mono fun _ a => a.1.mul a.2⟩

theorem cexp (h : IsHolFam g w₀) : IsHolFam (fun q => Complex.exp (g q)) w₀ := ⟨h.smooth.mono fun _ a => a.cexp, h.holo.mono fun _ a => a.cexp⟩

theorem sum {ι : Type*} (s : Finset ι) {g : ι → W × ℂ → ℂ} (h : ∀ i ∈ s, IsHolFam (g i) w₀) : IsHolFam (fun q => ∑ i ∈ s, g i q) w₀ :=
  ⟨((Finset.eventually_all s).2 fun i hi => (h i hi).smooth).mono fun _ a => ContDiffAt.sum a,
    ((Finset.eventually_all s).2 fun i hi => (h i hi).holo).mono fun _ a => DifferentiableAt.fun_sum a⟩

/-- A function of the parameter. -/
theorem of_par {f : W → ℂ} (hf : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ f w) : IsHolFam (fun q => f q.1) w₀ :=
  ⟨(eventually_fst hf).mono fun q a => a.comp q contDiffAt_fst, Eventually.of_forall fun q => differentiableAt_const (f q.1)⟩

theorem const (c : ℂ) : IsHolFam (fun _ : W × ℂ => c) w₀ := of_par (Eventually.of_forall fun _ => contDiffAt_const)

/-- The variable. -/
theorem var : IsHolFam (fun q : W × ℂ => q.2) w₀ := ⟨Eventually.of_forall fun _ => contDiffAt_snd, Eventually.of_forall fun _ => differentiableAt_id⟩

/-- A single holomorphic germ. -/
theorem of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : IsHolFam (fun q : W × ℂ => f q.2) w₀ := by
  have h := (continuous_snd.tendsto (w₀, (0 : ℂ))).eventually hf.eventually_analyticAt
  exact ⟨h.mono fun q a => (a.contDiffAt.restrict_scalars ℝ : ContDiffAt ℝ ∞ f q.2).comp q contDiffAt_snd, h.mono fun q a => a.differentiableAt⟩

/-- **Compositions** `g_{π(w)}(k_w(z))` with `k_{w₁}(0) = 0`. -/
theorem comp {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] {π : W' → W} {w₁ : W'} (hw : π w₁ = w₀) (h : IsHolFam g w₀) (hπ : ∀ᶠ w in 𝓝 w₁, ContDiffAt ℝ ∞ π w) {k : W' × ℂ → ℂ}
    (hk : IsHolFam k w₁) (h0 : k (w₁, 0) = 0) : IsHolFam (fun q => g (π q.1, k q)) w₁ := by
  have t : Tendsto (fun q : W' × ℂ => (π q.1, k q)) (𝓝 (w₁, 0)) (𝓝 (w₀, 0)) := by
    have a1 : Tendsto (fun q : W' × ℂ => π q.1) (𝓝 (w₁, 0)) (𝓝 w₀) := by
      have := hπ.self_of_nhds.continuousAt.tendsto; rw [hw] at this; exact this.comp (continuous_fst.tendsto _)
    have a2 := hk.continuousAt.tendsto
    rw [h0] at a2
    exact a1.prodMk_nhds a2
  refine ⟨?_, ?_⟩
  · filter_upwards [t.eventually h.smooth, eventually_fst hπ, hk.smooth] with q a b c
    exact a.comp q (f := fun q : W' × ℂ => (π q.1, k q)) ((b.comp q contDiffAt_fst).prodMk c)
  · filter_upwards [t.eventually h.holo, hk.holo] with q a b
    exact DifferentiableAt.comp (g := fun z => g (π q.1, z)) (f := fun z => k (q.1, z)) q.2 a b

/-- A change of the parameter. -/
theorem comp_par {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] {π : W' → W} {w₁ : W'} (hw : π w₁ = w₀) (h : IsHolFam g w₀) (hπ : ∀ᶠ w in 𝓝 w₁, ContDiffAt ℝ ∞ π w) :
    IsHolFam (fun q : W' × ℂ => g (π q.1, q.2)) w₁ := h.comp hw hπ var rfl

theorem comp_clm {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] (π : W' →L[ℝ] W) {w₁ : W'} (hw : π w₁ = w₀) (h : IsHolFam g w₀) : IsHolFam (fun q : W' × ℂ => g (π q.1, q.2)) w₁ :=
  h.comp_par hw (Eventually.of_forall fun _ => π.contDiff.contDiffAt)

/-- The value at `0`. -/
theorem at_zero (h : IsHolFam g w₀) : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ (fun w => g (w, 0)) w := by
  have t : Tendsto (fun w : W => (w, (0 : ℂ))) (𝓝 w₀) (𝓝 (w₀, 0)) := (Continuous.prodMk_left 0).tendsto w₀
  filter_upwards [t.eventually h.smooth] with w a using a.comp w (contDiffAt_id.prodMk contDiffAt_const)

variable [FiniteDimensional ℝ W]

/-- **The form `z exp V(w, z)`** of a family of germs of coordinates at `0`. -/
theorem exists_log (h : IsHolFam g w₀) (h0 : ∀ᶠ w in 𝓝 w₀, g (w, 0) = 0) (h1 : deriv (fun z => g (w₀, z)) 0 ≠ 0) :
    ∃ V : W × ℂ → ℂ, IsHolFam V w₀ ∧ ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), g q = q.2 * Complex.exp (V q) := by
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 (h.smooth.and (h.holo.and (eventually_fst h0)))
  have hB' : ∀ w z, dist w w₀ < ε → ‖z‖ < ε → ContDiffAt ℝ ∞ g (w, z) ∧ DifferentiableAt ℂ (fun z => g (w, z)) z ∧ g (w, 0) = 0 := fun w z a b =>
    hB (w, z) (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]; exact max_lt a b)
  set ρ : ℝ := ε / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ < ε := by rw [hρ]; linarith
  let O' : Set W := ball w₀ ε
  have hO' : IsOpen O' := isOpen_ball
  have hw' : w₀ ∈ O' := mem_ball_self hε
  let L : W × ℂ → ℂ := fun y => g y * y.2⁻¹
  let Ω : Set (W × ℂ) := {y | (y.1 ∈ O' ∧ ‖y.2‖ < ε) ∧ y.2 ≠ 0}
  have hΩ : IsOpen Ω := ((hO'.preimage continuous_fst).inter (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).inter (isOpen_ne.preimage continuous_snd)
  have hL : ContDiffOn ℝ ∞ L Ω := fun y hy => ((hB' y.1 y.2 hy.1.1 hy.1.2).1.mul (contDiffAt_snd.inv hy.2)).contDiffWithinAt
  have hsp : ∀ w ∈ O', ∀ ξ ∈ sphere (0 : ℂ) ρ, (w, ξ) ∈ Ω := fun w hw ξ hξ => by
    rw [mem_sphere_zero_iff_norm] at hξ
    refine ⟨⟨hw, by change ‖ξ‖ < ε; rw [hξ]; exact hρε⟩, fun h => ?_⟩
    have h' : ξ = 0 := h
    rw [h', norm_zero] at hξ; exact hρ0.ne hξ
  let H : W × ℂ → ℂ := fun y => cauchyC ρ (fun ξ => L (y.1, ξ)) y.2
  have hH : ∀ w ∈ O', ∀ z, ‖z‖ < ρ → ContDiffAt ℝ ∞ H (w, z) := fun w hw z hz => contDiffAt_cauchyC hΩ hL (hsp w hw) hz
  have hHd : ∀ w ∈ O', ∀ z, ‖z‖ < ρ → DifferentiableAt ℂ (fun z => H (w, z)) z := fun w hw z hz => by
    refine differentiableAt_cauchyC (L := fun ξ => L (w, ξ)) hρ0 (fun ξ hξ => ?_) hz
    exact (ContinuousAt.comp (f := fun ξ : ℂ => (w, ξ)) (hL.contDiffAt (hΩ.mem_nhds (hsp w hw ξ hξ))).continuousAt (by fun_prop)).continuousWithinAt
  have hf : ∀ w ∈ O', ∀ z, ‖z‖ < ρ → H (w, z) = dslope (fun z => g (w, z)) 0 z := fun w hw z hz => by
    have a1 : DifferentiableOn ℂ (dslope (fun z => g (w, z)) 0) (ball 0 ε) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hε))).2 fun z hz => (hB' w z hw (mem_ball_zero_iff.1 hz)).2.1.differentiableWithinAt
    have a2 : DiffContOnCl ℂ (dslope (fun z => g (w, z)) 0) (ball 0 ρ) := a1.diffContOnCl_ball (closedBall_subset_ball hρε)
    have a3 := a2.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hz)
    rw [← a3]
    change (2 * Real.pi * Complex.I)⁻¹ * _ = _
    rw [smul_eq_mul]
    congr 1
    refine circleIntegral.integral_congr hρ0.le fun ξ hξ => ?_
    have a4 : ξ ≠ 0 := (hsp w hw ξ hξ).2
    simp only [smul_eq_mul]
    rw [dslope_of_ne _ a4, slope_def_field, (hB' w 0 hw (by simpa using hε)).2.2, sub_zero, sub_zero]
    simp only [L, div_eq_mul_inv]
  have hG : ∀ w ∈ O', ∀ z, ‖z‖ < ρ → g (w, z) = z * H (w, z) := fun w hw z hz => by
    rw [hf w hw z hz]
    have := sub_smul_dslope (fun z => g (w, z)) 0 z
    rw [(hB' w 0 hw (by simpa using hε)).2.2, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have h2 : H (w₀, 0) ≠ 0 := by
    rw [hf w₀ hw' 0 (by simpa using hρ0), dslope_same]; exact h1
  have hc : ContinuousAt H (w₀, 0) := (hH w₀ hw' 0 (by simpa using hρ0)).continuousAt
  have hs : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), H y / H (w₀, 0) ∈ Complex.slitPlane := by
    have : ContinuousAt (fun y => H y / H (w₀, 0)) (w₀, 0) := hc.div_const _
    exact this.eventually (Complex.isOpen_slitPlane.mem_nhds (by
      change H (w₀, 0) / H (w₀, 0) ∈ _
      rw [div_self h2]; exact Complex.one_mem_slitPlane))
  have hn : ∀ᶠ y : W × ℂ in 𝓝 (w₀, (0 : ℂ)), y.1 ∈ O' ∧ ‖y.2‖ < ρ :=
    (continuousAt_fst.eventually (hO'.mem_nhds hw')).and ((continuous_snd.norm.continuousAt (x := (w₀, (0 : ℂ)))).eventually (gt_mem_nhds (by simpa using hρ0)))
  refine ⟨fun y => Complex.log (H y / H (w₀, 0)) + Complex.log (H (w₀, 0)), ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hs, hn] with y a1 a2
    exact (((Complex.contDiffAt_log a1).restrict_scalars ℝ).comp y ((hH y.1 a2.1 y.2 a2.2).div_const _)).add contDiffAt_const
  · filter_upwards [hs, hn] with y a1 a2
    exact (((hHd y.1 a2.1 y.2 a2.2).div_const _).clog a1).add_const _
  · filter_upwards [hs, hn] with y a1 a2
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero a1), Complex.exp_log h2, div_mul_cancel₀ _ h2]
    exact hG y.1 a2.1 y.2 a2.2

end IsHolFam

/-- A family with the parameters `π(w)`. -/
def _root_.SFT.DiscFamily.compPar {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] {O : Set W} (Γ : DiscFamily W O) (π : W' → W) {O' : Set W'} (hO' : IsOpen O') (hπ : ContDiffOn ℝ ∞ π O')
    (hm : MapsTo π O' O) : DiscFamily W' O' where
  G q := Γ.G (π q.1, q.2)
  smooth w hw z := (Γ.smooth _ (hm hw) z).comp (w, z) (f := fun q : W' × ℂ => (π q.1, q.2)) (((hπ.contDiffAt (hO'.mem_nhds hw)).comp (w, z) contDiffAt_fst).prodMk contDiffAt_snd)
  holo w hw := by
    have t : Tendsto (fun q : W' × ℂ => (π q.1, q.2)) (𝓝 (w, 0)) (𝓝 (π w, 0)) :=
      ((hπ.contDiffAt (hO'.mem_nhds hw)).continuousAt.tendsto.comp (continuous_fst.tendsto (w, (0 : ℂ)))).prodMk_nhds (continuous_snd.tendsto (w, (0 : ℂ)))
    exact t.eventually (Γ.holo _ (hm hw))
  zero w hw := Γ.zero _ (hm hw)
  ne_zero w hw := Γ.ne_zero _ (hm hw)
  imm w hw := Γ.imm _ (hm hw)
  eq_self w hw := Γ.eq_self _ (hm hw)
  maps w hw := Γ.maps _ (hm hw)

/-- **The germs `z exp G(w, z)` as a `DiscFamily`**: near `w₀` there is a family of maps of the disc with an inverse family, equal to `z exp (G(w, z) - G(w, 0))` near `z = 0`.  So up to a constant factor
these are the coordinates `z exp G(w, z)`, in the form which is used in `NodalDiscs`. -/
theorem IsHolFam.exists_discFamily [FiniteDimensional ℝ W] {G : W × ℂ → ℂ} {w₀ : W} (h : IsHolFam G w₀) : ∃ (O : Set W) (Γ Γ' : DiscFamily W O) (r : ℝ), IsOpen O ∧ w₀ ∈ O ∧ 0 < r ∧
    (∀ w ∈ O, ∀ z, Γ.G (w, Γ'.G (w, z)) = z) ∧ (∀ w ∈ O, ∀ z, Γ'.G (w, Γ.G (w, z)) = z) ∧ ∀ w ∈ O, ∀ z, ‖z‖ ≤ r → Γ.G (w, z) = z * Complex.exp (G (w, z) - G (w, 0)) := by
  have h1 : IsHolFam (fun q => G q - G (q.1, 0)) w₀ := h.sub (.of_par h.at_zero)
  have t : Tendsto (fun y : W × (ℂ × ℂ) => (y.1, y.2.1)) (𝓝 (w₀, (0, 0))) (𝓝 (w₀, 0)) := by
    have : Continuous fun y : W × (ℂ × ℂ) => (y.1, y.2.1) := by fun_prop
    exact this.tendsto _
  obtain ⟨ε, g₀, hε, H⟩ := SFT.exists_discFamily (U := fun y : W × (ℂ × ℂ) => G (y.1, y.2.1) - G (y.1, 0)) (w₀ := w₀)
    ((t.eventually h1.smooth).mono fun y a => ContDiffAt.comp y (g := fun q : W × ℂ => G q - G (q.1, 0)) (f := fun y : W × (ℂ × ℂ) => (y.1, y.2.1)) a (contDiffAt_fst.prodMk (contDiffAt_fst.comp y contDiffAt_snd)))
    h1.holo (sub_self _)
  obtain ⟨O, Γ, Γ', hO, h0, -, h2, -, h3⟩ := H (ε / 2) (half_pos hε) (half_lt_self hε)
  have hc : Continuous fun w : W => (w, (0 : ℂ)) := by fun_prop
  have hO' := hO.preimage hc
  have hπ : ContDiffOn ℝ ∞ (fun w : W => (w, (0 : ℂ))) ((fun w : W => (w, (0 : ℂ))) ⁻¹' O) := (contDiff_id.prodMk contDiff_const).contDiffOn
  exact ⟨_, Γ.compPar _ hO' hπ fun _ hw => hw, Γ'.compPar _ hO' hπ fun _ hw => hw, ε / 2 / 2, hO', h0, by positivity, fun w hw z => (h2 _ hw z).1, fun w hw z => (h2 _ hw z).2, fun w hw z hz => h3 _ hw z hz⟩

/-- **The inverse germs** form a family of the same kind. -/
theorem IsHolFam.exists_inverse [FiniteDimensional ℝ W] {g : W × ℂ → ℂ} {w₀ : W} (h : IsHolFam g w₀) (h0 : ∀ᶠ w in 𝓝 w₀, g (w, 0) = 0) (h1 : deriv (fun z => g (w₀, z)) 0 ≠ 0) :
    ∃ k : W × ℂ → ℂ, IsHolFam k w₀ ∧ (∀ᶠ w in 𝓝 w₀, k (w, 0) = 0) ∧ deriv (fun z => k (w₀, z)) 0 ≠ 0 ∧ (∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), k (q.1, g q) = q.2) ∧
      ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), g (q.1, k q) = q.2 := by
  obtain ⟨V, hV, hgV⟩ := h.exists_log h0 h1
  obtain ⟨O, Γ, Γ', r, hO, hw₀, hr, l1, l2, l3⟩ := hV.exists_discFamily
  set c : W → ℂ := fun w => Complex.exp (V (w, 0))
  have hc : ∀ w, c w ≠ 0 := fun w => Complex.exp_ne_zero _
  have hΓ' : IsHolFam Γ'.G w₀ := ⟨by
    filter_upwards [eventually_fst (p := (· ∈ O)) (hO.mem_nhds hw₀)] with q hq using Γ'.smooth _ hq _, Γ'.holo _ hw₀⟩
  have hm : IsHolFam (fun q : W × ℂ => (c q.1)⁻¹ * q.2) w₀ := IsHolFam.mul (.of_par (f := fun w => (c w)⁻¹) (hV.at_zero.mono fun w a => a.cexp.inv (hc w))) .var
  have hk : IsHolFam (fun q : W × ℂ => Γ'.G (q.1, (c q.1)⁻¹ * q.2)) w₀ := hΓ'.comp (π := id) rfl (Eventually.of_forall fun _ => contDiffAt_id) hm (mul_zero _)
  have k0 : ∀ᶠ w in 𝓝 w₀, Γ'.G (w, (c w)⁻¹ * 0) = 0 := by
    filter_upwards [hO.mem_nhds hw₀] with w hw
    rw [mul_zero]; exact Γ'.zero w hw
  -- `g = c Γ` near `(w₀, 0)`
  have hrn : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), ‖q.2‖ ≤ r := ((continuous_snd.norm.tendsto (w₀, (0 : ℂ))).eventually (gt_mem_nhds (by rw [norm_zero]; exact hr))).mono fun _ a => a.le
  have e1 : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), g q = c q.1 * Γ.G q := by
    filter_upwards [hgV, eventually_fst (p := (· ∈ O)) (hO.mem_nhds hw₀), hrn] with q a b d
    rw [a, show Γ.G q = _ from l3 q.1 b q.2 d, Complex.exp_sub]
    change _ = Complex.exp (V (q.1, 0)) * _
    field_simp [Complex.exp_ne_zero]
  have e2 : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), Γ'.G (q.1, (c q.1)⁻¹ * g q) = q.2 := by
    filter_upwards [e1, eventually_fst (p := (· ∈ O)) (hO.mem_nhds hw₀)] with q a b
    rw [a, inv_mul_cancel_left₀ (hc _)]; exact l2 q.1 b q.2
  have t : Tendsto (fun q : W × ℂ => (q.1, Γ'.G (q.1, (c q.1)⁻¹ * q.2))) (𝓝 (w₀, 0)) (𝓝 (w₀, 0)) := by
    have a := hk.continuousAt.tendsto
    rw [show Γ'.G (w₀, (c w₀)⁻¹ * 0) = 0 from k0.self_of_nhds] at a
    exact (continuous_fst.tendsto (w₀, (0 : ℂ))).prodMk_nhds a
  have e3 : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), g (q.1, Γ'.G (q.1, (c q.1)⁻¹ * q.2)) = q.2 := by
    filter_upwards [t.eventually e1, eventually_fst (p := (· ∈ O)) (hO.mem_nhds hw₀)] with q a b
    rw [a]
    rw [l1 _ b, mul_inv_cancel_left₀ (hc _)]
  refine ⟨_, hk, k0, fun hd => ?_, e2, e3⟩
  -- the derivative
  have a1 : (fun z => Γ'.G (w₀, (c w₀)⁻¹ * g (w₀, z))) =ᶠ[𝓝 0] fun z => z := (eventually_slices e2).self_of_nhds
  have a2 : HasDerivAt (fun z => g (w₀, z)) (deriv (fun z => g (w₀, z)) 0) 0 := h.analyticAt_self.differentiableAt.hasDerivAt
  have a3 : HasDerivAt (fun z => Γ'.G (w₀, (c w₀)⁻¹ * z)) 0 (g (w₀, 0)) := by
    rw [h0.self_of_nhds]
    have a4 := hk.analyticAt_self.differentiableAt.hasDerivAt
    rw [show deriv (fun z => Γ'.G ((w₀, z).1, (c (w₀, z).1)⁻¹ * (w₀, z).2)) 0 = 0 from hd] at a4
    exact a4
  have a5 := (a3.comp 0 a2).congr_of_eventuallyEq a1.symm
  rw [zero_mul] at a5
  exact zero_ne_one (a5.unique (hasDerivAt_id 0))

end SFT.Perturbation
