import SFT.Building.StraightenDomainPre

/-!
# The normal form in the necks for varying coordinates at the nodal points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 and Appendix 5.1.

Notation as in `StraightenDomainPre.lean`.  In the coordinate `z = z_x` of the disk at the nodal point `x` the map `ϑ_y : (S, j(v')) → α_{(a, v)}` is `z ↦ z exp U_x(y, z, c(a_x)/z)`, for `|z| < ρ`,
`|c(a_x)/z| < ρ`.  The function `U_x(y, z, ζ)` is smooth near `((τ₀, 0), 0, 0)`, in particular up to `a_x = 0`; it is `0` at this point, and `U_x(y, z, 0)` is holomorphic in `z`.

* `eq_zero_of_exp`: `exp u = 1`, `|u| < 1` imply `u = 0`.
* **`PreGluing.exists_neck`**: the normal form.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

theorem eq_zero_of_exp {u : ℂ} (h : Complex.exp u = 1) (hu : ‖u‖ < 1) : u = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h1 : ‖u‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [hn, norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
  have h2 : n = 0 := by
    by_contra h0
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.pi_gt_three]
  rw [hn, h2]; simp

theorem inner_pt {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {l : SphereScale} {x : nodalPts X} (z : ℂ) : (inner 𝒟 l).pt x (l.1 * z) = 𝒟.pt x z := by
  change (scl l (𝒟.chart x)).symm (l.1 * z) = _
  rw [scl_symm, mul_div_cancel_left₀ _ l.ne_zero]; rfl

namespace PreGluing

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {hO : IsOpen O} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} (S : PreGluing F hO B τ₀)

lemma w_zero : S.w (τ₀, 0) = (τ₀, 0) := Prod.ext rfl (show (S.N (τ₀, 0)).2 = 0 by rw [S.N_zero]; rfl)

lemma contDiffAt_w : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ S.w y := S.smooth.mono fun y h => contDiffAt_fst.prodMk (contDiffAt_snd.comp y h)

lemma map_node_zero (x : nodalPts α.X) : S.f (S.t (τ₀, 0)) ((inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t (τ₀, 0)).1) x.1) = F.𝒟.proj (F.c .exponential (S.o (τ₀, 0))) x.1 := by
  have h := S.eventually_good.self_of_nhds
  have h1 := (h.low (congrArg Prod.fst S.N_zero)).2 x.1
  refine h1.trans (congrArg _ ?_)
  exact (B.diffeo_symm_apply h.good.memW _).trans (B.symm.move_node h.good.memW x)

/-- **The normal form in the necks.**  Near `(τ₀, 0)` the map `ϑ_y` is `z ↦ z exp U(y, z, c(a_x)/z)` in the disk at `x`, with a function `U(y, z, ζ)` which is smooth near `((τ₀, 0), 0, 0)`,
vanishes there, and is holomorphic in `z` for `ζ = 0`. For `a = 0` one has `U(y, z, 0) = 0`. -/
theorem exists_neck (x : nodalPts α.X) : ∃ (U : (P × F.Param) × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
    (∀ᶠ q in 𝓝 ((τ₀, (0 : F.Param)), ((0 : ℂ), (0 : ℂ))), ContDiffAt ℝ ∞ U q) ∧
    (∀ᶠ q : (P × F.Param) × ℂ in 𝓝 ((τ₀, (0 : F.Param)), (0 : ℂ)), DifferentiableAt ℂ (fun z => U (q.1, (z, 0))) q.2) ∧
    U ((τ₀, 0), (0, 0)) = 0 ∧ (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → ∀ z : ℂ, ‖z‖ < ρ → U (y, (z, 0)) = 0) ∧
    ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ z : ℂ, ‖z‖ < ρ → (y.2.1 (nodeOf x) ≠ 0 → ‖gluingConst (y.2.1 (nodeOf x))‖ / ρ < ‖z‖) →
      F.𝒟.pt x z ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) ∧ ‖z * Complex.exp (U (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))‖ < 1 ∧
      F.𝒟.pt x (z * Complex.exp (U (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))) ∈ F.𝒟.dom (F.c .exponential (S.o y)) ∧
      S.map y (F.𝒟.pt x z) = F.𝒟.proj (F.c .exponential (S.o y)) (F.𝒟.pt x (z * Complex.exp (U (y, (z, gluingConst (y.2.1 (nodeOf x)) / z))))) := by
  have hg := S.eventually_good
  have hg0 := hg.self_of_nhds
  have hw0 : (τ₀, (0 : F.𝔡.E)) ∈ O := by have := hg0.good.memW; rwa [show discW F (S.n (τ₀, 0)) = S.w (τ₀, 0) from rfl, S.w_zero] at this
  have hN0 : (S.N (τ₀, 0)).1 = 0 := congrArg Prod.fst S.N_zero
  obtain ⟨A, Bf, U₀, ρ₀, hρ₀, hρ₀1, hA, hB, hU₀, hU₀0, hh, hform⟩ := exists_neck_holo (x := x) (y := x) (τ := S.t) (w₀ := (τ₀, 0)) (by rw [S.t_zero]; exact S.germ) S.eventually_smoothInto
    ((hg0.par_at x).trans (by rw [hN0]; exact gluingConst_zero)) ((hg0.o_at x).trans gluingConst_zero) (S.map_node_zero x) (S.map_node_zero (partner x))
  obtain ⟨V, hV, hVd, hVG⟩ := (B.Γ x).exists_log hO hw0
  have hl := S.l.pos
  have hl0 := S.l.ne_zero
  set q₀ : (P × F.Param) × (ℂ × ℂ) := ((τ₀, 0), (0, 0)) with hq₀
  let ζf : (P × F.Param) × (ℂ × ℂ) → ℂ := fun q => S.l.1 * (q.2.1 * Complex.exp (V (S.w q.1, q.2.1)))
  let σf : (P × F.Param) × (ℂ × ℂ) → ℂ := fun q => q.2.2 * Complex.exp (-Bf q.1 - V (S.w q.1, q.2.1)) * (S.l.1 : ℂ)⁻¹
  let U₁ : (P × F.Param) × (ℂ × ℂ) → ℂ := fun q => V (S.w q.1, q.2.1) + Complex.log S.l.1 + A q.1 + U₀ (q.1, (ζf q, σf q))
  -- smoothness
  have c1 : ContinuousAt (fun q : (P × F.Param) × (ℂ × ℂ) => (S.w q.1, q.2.1)) q₀ :=
    ContinuousAt.prodMk (ContinuousAt.comp (g := S.w) (f := fun q : (P × F.Param) × (ℂ × ℂ) => q.1) (x := q₀) S.contDiffAt_w.self_of_nhds.continuousAt continuous_fst.continuousAt)
      (continuous_fst.comp continuous_snd).continuousAt
  have c1' : Tendsto (fun q : (P × F.Param) × (ℂ × ℂ) => (S.w q.1, q.2.1)) (𝓝 q₀) (𝓝 ((τ₀, (0 : F.𝔡.E)), (0 : ℂ))) := by
    have := c1.tendsto; rwa [show ((S.w q₀.1, q₀.2.1) : (P × F.𝔡.E) × ℂ) = ((τ₀, 0), 0) from Prod.ext S.w_zero rfl] at this
  have c2 : Tendsto (fun q : (P × F.Param) × (ℂ × ℂ) => q.1) (𝓝 q₀) (𝓝 (τ₀, 0)) := continuous_fst.continuousAt
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  have sV : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ (fun q : (P × F.Param) × (ℂ × ℂ) => V (S.w q.1, q.2.1)) q := by
    filter_upwards [c1'.eventually hV, c2.eventually S.contDiffAt_w] with q a1 a2
    exact ContDiffAt.comp q (g := V) a1 ((ContDiffAt.comp q (g := S.w) a2 contDiffAt_fst).prodMk (contDiff_fst.comp contDiff_snd).contDiffAt)
  have sκ : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ (fun q : (P × F.Param) × (ℂ × ℂ) => (q.1, (ζf q, σf q))) q := by
    filter_upwards [sV, c2.eventually hB] with q a1 a2
    have a3 : ContDiffAt ℝ ∞ (fun q : (P × F.Param) × (ℂ × ℂ) => Bf q.1) q := ContDiffAt.comp q (g := Bf) a2 contDiffAt_fst
    exact contDiffAt_fst.prodMk ((contDiffAt_const.mul ((contDiff_fst.comp contDiff_snd).contDiffAt.mul (hexp.contDiffAt.comp q a1))).prodMk
      (((contDiff_snd.comp contDiff_snd).contDiffAt.mul (hexp.contDiffAt.comp q (a3.neg.sub a1))).mul contDiffAt_const))
  have κ0 : ((q₀.1, (ζf q₀, σf q₀)) : (P × F.Param) × (ℂ × ℂ)) = ((τ₀, 0), 0) := by
    simp only [ζf, σf, hq₀, zero_mul, mul_zero]; rfl
  have cκ : Tendsto (fun q : (P × F.Param) × (ℂ × ℂ) => (q.1, (ζf q, σf q))) (𝓝 q₀) (𝓝 ((τ₀, 0), 0)) := by
    have := sκ.self_of_nhds.continuousAt.tendsto; rwa [κ0] at this
  have sU : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ U₁ q := by
    filter_upwards [sV, sκ, c2.eventually hA, cκ.eventually hU₀] with q a1 a2 a3 a4
    exact ((a1.add contDiffAt_const).add (ContDiffAt.comp q (g := A) a3 contDiffAt_fst)).add (ContDiffAt.comp q (g := U₀) a4 a2)
  set k : ℂ := U₁ q₀ with hk
  -- the radius
  have hbox : ∀ᶠ q in 𝓝 q₀, ‖ζf q‖ < ρ₀ ∧ ‖σf q‖ < ρ₀ ∧ (B.Γ x).G (S.w q.1, q.2.1) = q.2.1 * Complex.exp (V (S.w q.1, q.2.1)) ∧ ‖U₁ q - k‖ < 1 ∧ ContinuousAt U₁ q := by
    have a1 : Tendsto ζf (𝓝 q₀) (𝓝 0) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp cκ
    have a2 : Tendsto σf (𝓝 q₀) (𝓝 0) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp cκ
    have a3 : Tendsto (fun q => ‖U₁ q - k‖) (𝓝 q₀) (𝓝 0) := by
      have := (sU.self_of_nhds.continuousAt.tendsto.sub_const k).norm; rwa [← hk, sub_self, norm_zero] at this
    have a1' := a1.norm; rw [norm_zero] at a1'
    have a2' := a2.norm; rw [norm_zero] at a2'
    filter_upwards [a1'.eventually (gt_mem_nhds hρ₀), a2'.eventually (gt_mem_nhds hρ₀), c1'.eventually hVG, a3.eventually (gt_mem_nhds one_pos), sU] with q b1 b2 b3 b4 b5
    exact ⟨b1, b2, b3, b4, b5.continuousAt⟩
  rw [hq₀, nhds_prod_eq, eventually_prod_iff] at hbox
  obtain ⟨pa, hpa, pb, hpb, hbox⟩ := hbox
  obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.eventually_nhds_iff.1 hpb
  set ρ : ℝ := min ρ₁ (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ (by norm_num)
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hbox' : ∀ y, pa y → ∀ z s : ℂ, ‖z‖ < ρ → ‖s‖ < ρ → pb (z, s) := fun y _ z s hz hs =>
    hb (by rw [show (((0 : ℂ), (0 : ℂ)) : ℂ × ℂ) = 0 from rfl, dist_zero_right, Prod.norm_def]; exact max_lt (hz.trans_le (min_le_left _ _)) (hs.trans_le (min_le_left _ _)))
  -- the formula with `U₁`
  have key : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ z : ℂ, ‖z‖ < ρ → (y.2.1 (nodeOf x) ≠ 0 → ‖gluingConst (y.2.1 (nodeOf x))‖ / ρ < ‖z‖) →
      F.𝒟.pt x z ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) ∧ ‖z * Complex.exp (U₁ (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))‖ < 1 ∧
      F.𝒟.pt x (z * Complex.exp (U₁ (y, (z, gluingConst (y.2.1 (nodeOf x)) / z)))) ∈ F.𝒟.dom (F.c .exponential (S.o y)) ∧
      S.map y (F.𝒟.pt x z) = F.𝒟.proj (F.c .exponential (S.o y)) (F.𝒟.pt x (z * Complex.exp (U₁ (y, (z, gluingConst (y.2.1 (nodeOf x)) / z))))) := by
    filter_upwards [hform, hpa, hg] with y a1 a2 a3 z hz hz'
    set ca : ℂ := gluingConst (y.2.1 (nodeOf x)) with hca
    have hca0 : ca ≠ 0 ↔ y.2.1 (nodeOf x) ≠ 0 := not_congr gluingConst_eq_zero_iff
    have hz0 : ca ≠ 0 → z ≠ 0 := fun h => norm_pos_iff.1 ((by positivity : (0 : ℝ) ≤ _).trans_lt (hz' (hca0.1 h)))
    have hs : ‖ca / z‖ < ρ := by
      by_cases h : ca = 0
      · rw [h, zero_div, norm_zero]; exact hρ0
      · rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 (hz0 h)), mul_comm]
        exact (div_lt_iff₀ hρ0).1 (hz' (hca0.1 h))
    obtain ⟨d1, d2, d3, -, -⟩ := hbox a2 (hbox' y a2 z (ca / z) hz hs)
    obtain ⟨a4, a5⟩ := a1
    rw [show (F.c .exponential (S.μ (S.t y))).at' x = ca from a3.o_at x] at a4
    set c : ℂ := (GluingProfile.exponential.par (S.t y).1).at' x with hc
    have hcs : c / ζf (y, (z, ca / z)) = σf (y, (z, ca / z)) := by
      change c / (S.l.1 * (z * Complex.exp (V (S.w y, z)))) = ca / z * Complex.exp (-Bf y - V (S.w y, z)) * (S.l.1 : ℂ)⁻¹
      by_cases h : ca = 0
      · have : c = 0 := by rw [h] at a4; exact (mul_eq_zero.1 a4.symm).resolve_right (Complex.exp_ne_zero _)
        rw [h, this]; simp
      · have h1 := hz0 h
        have h2 := Complex.exp_ne_zero (V (S.w y, z))
        have h3 := Complex.exp_ne_zero (Bf y)
        rw [a4, Complex.exp_sub, Complex.exp_neg]
        field_simp
    have hζ : ζf (y, (z, ca / z)) = S.l.1 * (B.Γ x).G (S.w y, z) := congrArg (fun t => (S.l.1 : ℂ) * t) d3.symm
    have hψ : B.diffeo F.𝒟 hO (S.w y) (F.𝒟.pt x z) = (inner F.𝒟 S.l).pt x (ζf (y, (z, ca / z))) := by
      rw [hζ, inner_pt]
      exact (B.diffeo_apply (𝒟 := F.𝒟) (hO := hO) a3.good.memW _).trans (B.move_pt (𝒟 := F.𝒟) (w := S.w y) (x := x) (hz.trans hρ1).le)
    have hc0 : c ≠ 0 → ca ≠ 0 := fun h => by rw [a4]; exact mul_ne_zero h (Complex.exp_ne_zero _)
    obtain ⟨e1, e2, e3, e4⟩ := a5 (ζf (y, (z, ca / z))) d1 fun h => by
      have h1 := hz0 (hc0 h)
      have h2 : ζf (y, (z, ca / z)) ≠ 0 := mul_ne_zero hl0 (mul_ne_zero h1 (Complex.exp_ne_zero _))
      rw [div_lt_iff₀ hρ₀, mul_comm, ← div_lt_iff₀ (norm_pos_iff.2 h2), ← norm_div, hcs]
      exact d2
    have hnf : neckFactor A U₀ y c (ζf (y, (z, ca / z))) = z * Complex.exp (U₁ (y, (z, ca / z))) := by
      rw [neckFactor, hcs]
      change S.l.1 * (z * Complex.exp (V (S.w y, z))) * Complex.exp (A y + U₀ (y, (ζf (y, (z, ca / z)), σf (y, (z, ca / z))))) =
        z * Complex.exp (V (S.w y, z) + Complex.log S.l.1 + A y + U₀ (y, (ζf (y, (z, ca / z)), σf (y, (z, ca / z)))))
      rw [add_assoc _ (A y), Complex.exp_add (V (S.w y, z) + _), Complex.exp_add (V (S.w y, z)), Complex.exp_log hl0]
      ring
    rw [hnf] at e2 e3 e4
    refine ⟨a3.mem_dom.1 (by rw [hψ]; exact e1), e2, e3, ?_⟩
    exact (congrArg (fun q => S.f (S.t y) ((inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) q)) hψ).trans e4
  -- for `a = 0`
  have hone : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → ∀ z : ℂ, ‖z‖ < ρ → Complex.exp (U₁ (y, (z, 0))) = 1 := by
    filter_upwards [key, hpa, hg] with y a1 a2 a3 hy
    have h1 : ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → Complex.exp (U₁ (y, (z, 0))) = 1 := fun z hz0 hz => by
      have hca : gluingConst (y.2.1 (nodeOf x)) = 0 := by rw [hy]; exact gluingConst_zero
      obtain ⟨-, b2, -, b4⟩ := a1 z hz fun h => absurd (congrFun hy _) h
      rw [hca, zero_div] at b2 b4
      have b5 := (proj_inj_zero fun x => (a3.o_at x).trans (by rw [hy]; exact gluingConst_zero)).1 (((a3.map_ident hy).2 _).symm.trans b4)
      have b6 := congrArg (F.𝒟.chart x) b5
      rw [chart_pt (hz.trans hρ1).le, chart_pt b2.le] at b6
      exact mul_left_cancel₀ hz0 (b6.symm.trans (mul_one z).symm)
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have b1 := (hbox a2 (hbox' y a2 0 0 hz hz)).2.2.2.2
      have b2 : ContinuousAt (fun z : ℂ => Complex.exp (U₁ (y, (z, 0)))) 0 :=
        Complex.continuous_exp.continuousAt.comp (ContinuousAt.comp (g := U₁) (f := fun z : ℂ => (y, (z, (0 : ℂ)))) b1 (by fun_prop))
      have b3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Complex.exp (U₁ (y, (z, 0))) = 1 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ0)] with z c1 c2
        exact h1 z c1 (mem_ball_zero_iff.1 c2)
      exact tendsto_nhds_unique (b2.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (b3.mono fun z h => h.symm))
    · exact h1 z hz0 hz
  have hk1 : Complex.exp k = 1 := hone.self_of_nhds rfl 0 (by rw [norm_zero]; exact hρ0)
  have hUk : ∀ q, Complex.exp (U₁ q - k) = Complex.exp (U₁ q) := fun q => by rw [Complex.exp_sub, hk1, div_one]
  refine ⟨fun q => U₁ q - k, ρ, hρ0, hρ1, sU.mono fun q h => h.sub contDiffAt_const, ?_, sub_self _, ?_, ?_⟩
  · have t1 : Tendsto (fun q : (P × F.Param) × ℂ => ((q.1, (q.2, (0 : ℂ))) : (P × F.Param) × (ℂ × ℂ))) (𝓝 ((τ₀, 0), 0)) (𝓝 q₀) :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto _
    have t2 : Tendsto (fun q : (P × F.Param) × ℂ => q.1) (𝓝 ((τ₀, 0), 0)) (𝓝 (τ₀, 0)) := continuous_fst.continuousAt
    have a1' : ∀ᶠ q in 𝓝 q₀, ‖ζf q‖ < ρ₀ := by
      have a1 : Tendsto ζf (𝓝 q₀) (𝓝 0) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp cκ
      have a2 := a1.norm; rw [norm_zero] at a2
      exact a2.eventually (gt_mem_nhds hρ₀)
    filter_upwards [(c1'.comp t1).eventually hVd, t1.eventually a1', t2.eventually hh] with q b1 b2 b3
    have b1' : DifferentiableAt ℂ (fun z => V (S.w q.1, z)) q.2 := b1
    have b4 : DifferentiableAt ℂ (fun z => ζf (q.1, (z, 0))) q.2 := (differentiableAt_id.mul b1'.cexp).const_mul _
    have b5 : ∀ z, σf (q.1, (z, 0)) = 0 := fun z => by simp [σf]
    have b6 : DifferentiableAt ℂ (fun z => U₀ (q.1, (ζf (q.1, (z, 0)), 0))) q.2 := DifferentiableAt.comp (g := fun ζ => U₀ (q.1, (ζ, 0))) q.2 (b3 _ b2) b4
    have b7 : (fun z => U₁ (q.1, (z, 0)) - k) = fun z => V (S.w q.1, z) + Complex.log S.l.1 + A q.1 + U₀ (q.1, (ζf (q.1, (z, 0)), 0)) - k := funext fun z => by
      simp only [U₁, b5]
    rw [b7]
    exact (((b1'.add_const _).add_const _).add b6).sub_const _
  · filter_upwards [hone, hpa] with y a1 a2 hy z hz
    refine eq_zero_of_exp ((hUk _).trans (a1 hy z hz)) ?_
    exact (hbox a2 (hbox' y a2 z 0 hz (by rw [norm_zero]; exact hρ0))).2.2.2.1
  · filter_upwards [key] with y a1 z hz hz'
    simp only [hUk]
    exact a1 z hz hz'

end PreGluing

end SFT
