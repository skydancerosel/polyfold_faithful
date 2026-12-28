import SFT.Compactness.PlaneCurve
import SFT.Compactness.OpenCurveLimit

/-!
# Limits of `J̃`-holomorphic maps modulo shifts of `ℝ`

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.1 and 10.2.2. The argument is ours.

* **`exists_planeCurve_limit`**: maps `(a_n, u_n)` which are holomorphic near the points of a connected open set `O` with locally bounded gradient have a subsequence which converges on compact parts of `O` with all derivatives, after `a_n` is replaced by `a_n - a_n(z₀)`.
* `tendsto_omDens`: the density of `u^*ω` converges when `u` and its first derivative converge.

The target `ℝ × Q` is embedded into a vector space `T`. The extension of `J̃` to `T` squares to `-1` only on the tangent spaces of `Q`, and we therefore use `T × T`: with the projection `P` onto the tangent space at the nearest point of `Q` and `N = 1 - P`, the field
`(z, z') ↦ (J̃ P z - N z', J̃ P z' + N z)` squares to `-1` near `ℝ × Q × T`, and `(F, 0)` is a solution for it exactly when `F` is a holomorphic map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
  [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## A complex structure on the doubled space -/

section Double

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- `(z, z') ↦ (M z - N z', M z' + N z)`. -/
def dbl (M N : T →L[ℝ] T) : T × T →L[ℝ] T × T :=
  (ContinuousLinearMap.inl ℝ T T) ∘L (M ∘L ContinuousLinearMap.fst ℝ T T - N ∘L ContinuousLinearMap.snd ℝ T T) + (ContinuousLinearMap.inr ℝ T T) ∘L (M ∘L ContinuousLinearMap.snd ℝ T T + N ∘L ContinuousLinearMap.fst ℝ T T)

theorem dbl_apply (M N : T →L[ℝ] T) (z : T × T) : dbl M N z = (M z.1 - N z.2, M z.2 + N z.1) := by
  refine Prod.ext ?_ ?_ <;> simp [dbl]

theorem dbl_sq {A P : T →L[ℝ] T} (h1 : ∀ x, P (P x) = P x) (h2 : ∀ x, P (A (P x)) = A (P x)) (h3 : ∀ x, A (A (P x)) = -P x) (z : T × T) :
    dbl (A ∘L P) (ContinuousLinearMap.id ℝ T - P) (dbl (A ∘L P) (ContinuousLinearMap.id ℝ T - P) z) = -z := by
  rw [dbl_apply, dbl_apply]
  refine Prod.ext ?_ ?_ <;>
  · simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.id_apply, map_sub, map_add, h1, h2, h3, Prod.fst_neg, Prod.snd_neg]
    abel

theorem contDiff_dbl {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {M N : X → T →L[ℝ] T} (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N) : ContDiff ℝ ∞ fun x => dbl (M x) (N x) :=
  (contDiff_const.clm_comp ((hM.clm_comp contDiff_const).sub (hN.clm_comp contDiff_const))).add (contDiff_const.clm_comp ((hM.clm_comp contDiff_const).add (hN.clm_comp contDiff_const)))

end Double

section Ambient

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- The projection of `ℝ × ℝ^ι` which is the identity on `ℝ`. -/
def prT (p : (ι → ℝ) →L[ℝ] (ι → ℝ)) : SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι :=
  (ContinuousLinearMap.inl ℝ ℝ (ι → ℝ)) ∘L (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)) + (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) ∘L (p ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

theorem prT_apply (p : (ι → ℝ) →L[ℝ] (ι → ℝ)) (z : SFT.Orbit.Tgt ι) : prT p z = (z.1, p z.2) := by
  refine Prod.ext ?_ ?_ <;> simp [prT]

theorem prT_eq (q : Q) (z : SFT.Orbit.Tgt ι) : ∃ v : E, prT (𝒜.pr (Φ q)) z = (z.1, tanMap E Φ q v) := by
  obtain ⟨v, hv⟩ := 𝒜.pr_mem q z.2
  exact ⟨v, by rw [prT_apply, hv]⟩

theorem prT_tan (q : Q) (a : ℝ) (v : E) : prT (𝒜.pr (Φ q)) (a, tanMap E Φ q v) = (a, tanMap E Φ q v) := by rw [prT_apply, 𝒜.pr_tan]

/-- **The complex structure on the doubled space.** -/
theorem exists_double [CompactSpace Q] : ∃ (Jc : SFT.Orbit.Tgt ι × SFT.Orbit.Tgt ι → SFT.Orbit.Tgt ι × SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι × SFT.Orbit.Tgt ι) (W : Set (SFT.Orbit.Tgt ι × SFT.Orbit.Tgt ι)),
    ContDiff ℝ ∞ Jc ∧ IsOpen W ∧ (∀ y ∈ W, ∀ v, Jc y (Jc y v) = -v) ∧ (∀ (a : ℝ) (q : Q) (y : SFT.Orbit.Tgt ι), ((a, Φ q), y) ∈ W) ∧
    (∀ (a : ℝ) (q : Q) (b : ℝ) (v : E), Jc ((a, Φ q), 0) ((b, tanMap E Φ q v), 0) = (𝒜.A (Φ q) (b, tanMap E Φ q v), 0)) ∧
    ∀ (a : ℝ) (q : Q) (x y : SFT.Orbit.Tgt ι), Jc ((a, Φ q), 0) (x, 0) = (y, 0) → 𝒜.A (Φ q) x = y := by
  obtain ⟨ℛ, O₁, h1, h2, h3, h4, h5⟩ := exists_contDiff_retraction 𝒜.emb
  have hR : ContDiff ℝ ∞ fun y : SFT.Orbit.Tgt ι × SFT.Orbit.Tgt ι => ℛ y.1.2 := h1.comp (contDiff_snd.comp contDiff_fst)
  have hP : ContDiff ℝ ∞ fun y : SFT.Orbit.Tgt ι × SFT.Orbit.Tgt ι => prT (𝒜.pr (ℛ y.1.2)) :=
    contDiff_const.add (contDiff_const.clm_comp ((𝒜.smooth_pr.comp hR).clm_comp contDiff_const))
  refine ⟨fun y => dbl (𝒜.A (ℛ y.1.2) ∘L prT (𝒜.pr (ℛ y.1.2))) (ContinuousLinearMap.id ℝ _ - prT (𝒜.pr (ℛ y.1.2))), {y | y.1.2 ∈ O₁},
    contDiff_dbl ((𝒜.smooth_A.comp hR).clm_comp hP) (contDiff_const.sub hP), h2.preimage (continuous_snd.comp continuous_fst), fun y hy => ?_, fun a q y => h3 (mem_range_self q), fun a q b v => ?_, fun a q x y h => ?_⟩
  · obtain ⟨q, hq⟩ := h5 _ hy
    simp only [← hq]
    refine dbl_sq (fun x => ?_) (fun x => ?_) fun x => ?_
    · obtain ⟨v, hv⟩ := prT_eq 𝒜 q x
      rw [hv, prT_tan]
    · obtain ⟨v, hv⟩ := prT_eq 𝒜 q x
      rw [hv, 𝒜.ext_A, prT_tan]
    · obtain ⟨v, hv⟩ := prT_eq 𝒜 q x
      rw [hv, 𝒜.ext_A, 𝒜.ext_A, Prod.mk.eta, J.Jtilde_Jtilde]
      exact Prod.ext rfl (map_neg _ _)
  · simp only [h4]
    rw [dbl_apply]
    simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.id_apply, prT_tan, map_zero, sub_self, sub_zero, add_zero]
  · simp only [h4] at h
    rw [dbl_apply] at h
    simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.id_apply, map_zero, sub_zero, zero_add] at h
    have h6 : 𝒜.A (Φ q) (prT (𝒜.pr (Φ q)) x) = y := congrArg Prod.fst h
    have h7 : x - prT (𝒜.pr (Φ q)) x = 0 := congrArg Prod.snd h
    rw [← sub_eq_zero.1 h7] at h6
    exact h6

end Ambient

/-! ## Bounded shifts -/

/-- **On a connected set the differences `a_n(z) - a_n(z₀)` are bounded.** -/
theorem exists_bound_sub {O : Set ℂ} (hc : IsPreconnected O) {a : ℕ → ℂ → ℝ}
    (h : ∀ z ∈ O, ∃ r B : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ w ∈ ball z r, DifferentiableAt ℝ (a n) w ∧ ‖fderiv ℝ (a n) w‖ ≤ B) {z₀ z : ℂ} (hz₀ : z₀ ∈ O) (hz : z ∈ O) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |a n z - a n z₀| ≤ M := by
  refine hc.induction₂ (fun z₀ z => ∃ M : ℝ, ∀ᶠ n in atTop, |a n z - a n z₀| ≤ M) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => ?_) (fun x y _ _ h1 => ?_) hz₀ hz
  · obtain ⟨r, B, hr, hev⟩ := h x hx
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [ball_mem_nhds x hr] with y hy
    refine ⟨B * ‖y - x‖, ?_⟩
    filter_upwards [hev] with n hn
    exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun w hw => (hn w hw).1.hasFDerivAt.hasFDerivWithinAt) (fun w hw => (hn w hw).2) (mem_ball_self hr) hy
  · obtain ⟨M, hM⟩ := h1
    obtain ⟨M', hM'⟩ := h2
    refine ⟨M' + M, ?_⟩
    filter_upwards [hM, hM'] with n h3 h4
    exact (abs_sub_le _ (a n y) _).trans (add_le_add h4 h3)
  · obtain ⟨M, hM⟩ := h1
    exact ⟨M, hM.mono fun n h3 => by rwa [abs_sub_comm]⟩

/-! ## The limit -/

section Limit

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform convergence of the derivatives after a linear map. -/
theorem tendstoUniformlyOn_iteratedFDeriv_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : ℕ → ℂ → X} {g : ℂ → X} {S : Set ℂ} (i : ℕ)
    (hf : ∀ᶠ n in atTop, ∀ z ∈ S, ContDiffAt ℝ ∞ (f n) z) (hg : ∀ z ∈ S, ContDiffAt ℝ ∞ g z)
    (h : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (f n)) (iteratedFDeriv ℝ i g) atTop S) :
    TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (L ∘ f n)) (iteratedFDeriv ℝ i (L ∘ g)) atTop S := by
  have h1 := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i => ℂ) X Y L).uniformContinuous.comp_tendstoUniformlyOn h
  refine (h1.congr ?_).congr_right fun z hz => ?_
  · filter_upwards [hf] with n hn z hz
    exact (L.iteratedFDeriv_comp_left (hn z hz) (by exact_mod_cast le_top)).symm
  · exact (L.iteratedFDeriv_comp_left (hg z hz) (by exact_mod_cast le_top)).symm

variable [CompactSpace Q]

/-- **`C^∞_loc` limits modulo shifts.** Maps `(a_n, u_n)` which are `J̃`-holomorphic near every point of the connected open set `O` for large `n`, with bounded gradient near every point, have a subsequence such that `(a_n - a_n(z₀), u_n)` converges with all derivatives, uniformly on compact parts of `O`, and the limit is holomorphic on `O`. -/
theorem exists_planeCurve_limit (J : H.CompatibleJ) {Φ : Q → V} (hΦ : IsProperEmbedding E Φ)
    {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {z₀ : ℂ} (hz₀ : z₀ ∈ O) {a : ℕ → ℂ → ℝ} {u : ℕ → ℂ → Q}
    (h : ∀ z ∈ O, ∃ r B : ℝ, 0 < r ∧ ball z r ⊆ O ∧ ∀ᶠ n in atTop, IsPlaneCurve J (ball z r) (a n) (u n) ∧ ∀ w ∈ ball z r, ‖fderiv ℝ (ambC Φ (a n) (u n)) w‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (a' : ℂ → ℝ) (u' : ℂ → Q), IsPlaneCurve J O a' u' ∧ a' z₀ = 0 ∧
      ∀ K ⊆ O, IsCompact K → ∀ i : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (ambC Φ (fun z => a (φ n) z - a (φ n) z₀) (u (φ n)))) (iteratedFDeriv ℝ i (ambC Φ a' u')) atTop K := by
  -- the ambient space `ℝ^d`
  let T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨Φ', hT⟩ : ∃ Φ' : Q → Fin (Module.finrank ℝ V) → ℝ, ∀ q, Φ' q = T (Φ q) := ⟨_, fun q => rfl⟩
  have hΦ' : IsProperEmbedding E Φ' := by rw [show Φ' = fun q => T (Φ q) from funext hT]; exact hΦ.linearEquiv_comp T
  have hT' : ∀ q, T.symm (Φ' q) = Φ q := fun q => by rw [hT, T.symm_apply_apply]
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J hΦ'
  obtain ⟨Jc, W, j1, j2, j3, j4, j5, j6⟩ := exists_double 𝒜
  let Tg := SFT.Orbit.Tgt (Fin (Module.finrank ℝ V))
  let L : ℝ × V →L[ℝ] Tg × Tg := (ContinuousLinearMap.inl ℝ Tg Tg) ∘L ((ContinuousLinearMap.id ℝ ℝ).prodMap (T : V →L[ℝ] _))
  let R : Tg × Tg →L[ℝ] ℝ × V := ((ContinuousLinearMap.id ℝ ℝ).prodMap (T.symm : _ →L[ℝ] V)) ∘L (ContinuousLinearMap.fst ℝ Tg Tg)
  let f : ℕ → ℂ → Tg × Tg := fun n z => ((a n z - a n z₀, Φ' (u n z)), 0)
  have hfL : ∀ n, f n = fun z => L (ambC Φ (a n) (u n) z) - ((a n z₀, 0), 0) := fun n => funext fun z => by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rfl
    · exact (hT _).trans (sub_zero _).symm
    · exact (sub_zero _).symm
  have hRf : ∀ n, ambC Φ (fun z => a n z - a n z₀) (u n) = R ∘ f n := fun n => funext fun z => Prod.ext rfl (hT' _).symm
  -- the maps near a point
  have h1 : ∀ z ∈ O, ∃ r B : ℝ, 0 < r ∧ ball z r ⊆ O ∧ ∀ᶠ n in atTop, IsLocalCurve Jc (ball z r) (f n) ∧ ∀ w ∈ ball z r, ‖fderiv ℝ (f n) w‖ ≤ B := fun z hz => by
    obtain ⟨r, B, hr, hrO, hev⟩ := h z hz
    refine ⟨r, ‖L‖ * B, hr, hrO, hev.mono fun n hn => ?_⟩
    have h2 : ∀ w ∈ ball z r, HasFDerivAt (f n) (((ContinuousLinearMap.inl ℝ Tg Tg)) ∘L ((fderiv ℝ (a n) w).prod ((tanMap E Φ' (u n w)).comp (dQ E (u n) w)))) w := fun w hw => by
      have h3 := hn.1.hasFDerivAt 𝒜 isOpen_ball hw
      have h4 := ((ContinuousLinearMap.inl ℝ Tg Tg).hasFDerivAt.comp w h3).sub_const ((a n z₀, 0), 0)
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      exact Prod.ext (Prod.ext rfl (sub_zero _).symm) (sub_zero _).symm
    refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_⟩
    · exact ((hn.1.smooth_a.sub contDiffOn_const).prodMk (hΦ'.contMDiff.comp_contMDiffOn hn.1.smooth_u).contDiffOn).prodMk contDiffOn_const
    · rw [(h2 w hw).fderiv]
      change ((fderiv ℝ (a n) w Complex.I, tanMap E Φ' (u n w) (dQ E (u n) w Complex.I)), (0 : Tg)) = Jc ((a n w - a n z₀, Φ' (u n w)), 0) ((fderiv ℝ (a n) w 1, tanMap E Φ' (u n w) (dQ E (u n) w 1)), 0)
      rw [j5, 𝒜.ext_A, ← hn.1.holo w hw]
    · have h3 : DifferentiableAt ℝ (ambC Φ (a n) (u n)) w :=
        (((hn.1.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn hn.1.smooth_u).contDiffOn).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
      have h4 : fderiv ℝ (f n) w = L ∘L fderiv ℝ (ambC Φ (a n) (u n)) w := by
        rw [hfL]; exact ((L.hasFDerivAt.comp w h3.hasFDerivAt).sub_const _).fderiv
      rw [h4]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hn.2 w hw) (norm_nonneg _))
  -- the values
  have h2 : ∀ z ∈ O, ∃ r B : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ w ∈ ball z r, DifferentiableAt ℝ (a n) w ∧ ‖fderiv ℝ (a n) w‖ ≤ B := fun z hz => by
    obtain ⟨r, B, hr, hrO, hev⟩ := h z hz
    refine ⟨r, B, hr, hev.mono fun n hn w hw => ?_⟩
    have h3 : DifferentiableAt ℝ (ambC Φ (a n) (u n)) w :=
      (((hn.1.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn hn.1.smooth_u).contDiffOn).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
    have h4 : HasFDerivAt (a n) ((ContinuousLinearMap.fst ℝ ℝ V) ∘L fderiv ℝ (ambC Φ (a n) (u n)) w) w := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp w h3.hasFDerivAt
    refine ⟨h4.differentiableAt, ?_⟩
    rw [h4.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ ℝ V) (norm_nonneg _)).trans (one_mul _).le).trans (hn.2 w hw))
  have h3 : ∀ z ∈ O, ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ᶠ n in atTop, f n z ∈ K := fun z hz => by
    obtain ⟨M, hM⟩ := exists_bound_sub hc h2 hz₀ hz
    refine ⟨(Icc (-M) M ×ˢ range Φ') ×ˢ {0}, (isCompact_Icc.prod (isCompact_range hΦ'.contMDiff.continuous)).prod isCompact_singleton, ?_, hM.mono fun n hn => ⟨⟨abs_le.1 hn, mem_range_self _⟩, rfl⟩⟩
    rintro ⟨⟨b, _⟩, y⟩ ⟨⟨-, q, rfl⟩, -⟩
    exact j4 b q y
  obtain ⟨φ, hφ, g, hg, -, hlim⟩ := exists_curve_limit_open j1 j2 j3 hO h1 h3
  have hpt : ∀ z ∈ O, Tendsto (fun n => f (φ n) z) atTop (𝓝 (g z)) := fun z hz => by
    obtain ⟨r, hr, -, hu⟩ := hlim z hz
    have h4 := (hu 0).tendsto_at (mem_ball_self hr)
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (Tg × Tg) (fun _ => 0)).continuous.tendsto _).comp h4
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  have hgv : ∀ z, ∃ q : Q, z ∈ O → g z = (((g z).1.1, Φ' q), 0) := fun z => by
    by_cases hz : z ∈ O
    · have h4 : IsClosed ((univ ×ˢ range Φ') ×ˢ {0} : Set (Tg × Tg)) := (isClosed_univ.prod hΦ'.isClosedEmbedding.isClosed_range).prod isClosed_singleton
      obtain ⟨⟨-, q, hq⟩, h5⟩ := h4.mem_of_tendsto (hpt z hz) (Eventually.of_forall fun n => ⟨⟨mem_univ _, mem_range_self _⟩, rfl⟩)
      exact ⟨q, fun _ => Prod.ext (Prod.ext rfl hq.symm) h5⟩
    · exact ⟨u 0 z, fun h => absurd h hz⟩
  choose u' hu' using hgv
  set a' : ℂ → ℝ := fun z => (g z).1.1 with ha'
  have ha's : ContDiffOn ℝ ∞ a' O := contDiff_fst.comp_contDiffOn (contDiff_fst.comp_contDiffOn hg.smooth)
  have hu's : ContDiffOn ℝ ∞ (fun z => Φ' (u' z)) O := (contDiff_snd.comp_contDiffOn (contDiff_fst.comp_contDiffOn hg.smooth)).congr fun z hz => (congrArg (fun x : Tg × Tg => x.1.2) (hu' z hz)).symm
  have hgO : ∀ z ∈ O, g =ᶠ[𝓝 z] fun z => (ambC Φ' a' u' z, 0) := fun z hz => by
    filter_upwards [hO.mem_nhds hz] with w hw using hu' w hw
  refine ⟨φ, hφ, a', u', isPlaneCurve_of_ambient 𝒜 hO ha's hu's fun z hz => ?_, ?_, fun K hK hKc i => ?_⟩
  · have h4 : HasFDerivAt g ((ContinuousLinearMap.inl ℝ Tg Tg) ∘L fderiv ℝ (ambC Φ' a' u') z) z := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ (hgO z hz)
      exact (ContinuousLinearMap.inl ℝ Tg Tg).hasFDerivAt.comp z (((ha's.prodMk hu's).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h5 := hg.holo z hz
    rw [h4.fderiv, hu' z hz] at h5
    exact (j6 (g z).1.1 (u' z) (fderiv ℝ (ambC Φ' a' u') z 1) (fderiv ℝ (ambC Φ' a' u') z Complex.I) h5.symm).symm
  · refine tendsto_nhds_unique ((continuous_fst.comp continuous_fst).tendsto _ |>.comp (hpt z₀ hz₀)) (tendsto_const_nhds.congr fun n => ?_)
    exact (sub_self (a (φ n) z₀)).symm
  · refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1 fun s hs z hz => ?_
    obtain ⟨r, hr, hrO, hu⟩ := hlim z (hK hz)
    obtain ⟨r', B, hr', hrO', hev⟩ := h1 z (hK hz)
    have h4 : ball z (min r r') ⊆ ball z r := ball_subset_ball (min_le_left _ _)
    have h5 := tendstoUniformlyOn_iteratedFDeriv_comp R (f := fun n => f (φ n)) (g := g) (S := ball z (min r r')) i
      ((hφ.tendsto_atTop.eventually hev).mono fun n hn w hw => hn.1.smooth.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (min_le_right _ _) hw)))
      (fun w hw => hg.smooth.contDiffAt (hO.mem_nhds (hrO (h4 hw)))) ((hu i).mono h4)
    have h6 : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (ambC Φ (fun z => a (φ n) z - a (φ n) z₀) (u (φ n)))) (iteratedFDeriv ℝ i (ambC Φ a' u')) atTop (ball z (min r r')) := by
      simp only [hRf]
      refine h5.congr_right fun w hw => ?_
      refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ i)
      filter_upwards [hgO w (hrO (h4 hw))] with x hx
      rw [comp_apply, hx]
      exact Prod.ext rfl (hT' _)
    exact ⟨ball z (min r r'), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (lt_min hr hr')), h6 s hs⟩

/-! ## The density of `u^*ω` in the limit -/

omit [CompactSpace Q] in
/-- **The density of `u^*ω` converges** when `u` and its first derivative converge. -/
theorem tendsto_omDens {Φ : Q → V} (hΦ : IsProperEmbedding E Φ) {u : ℕ → ℂ → Q} {u' : ℂ → Q} {z : ℂ} (hu : ∀ᶠ n in atTop, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u n) z) (hu' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z)
    (h0 : Tendsto (fun n => Φ (u n z)) atTop (𝓝 (Φ (u' z)))) (h1 : Tendsto (fun n => fderiv ℝ (fun w => Φ (u n w)) z) atTop (𝓝 (fderiv ℝ (fun w => Φ (u' w)) z))) :
    Tendsto (fun n => omDens H (u n) z) atTop (𝓝 (omDens H u' z)) := by
  have : Nonempty Q := ⟨u' z⟩
  obtain ⟨B, hB, hB'⟩ := exists_om_ext (H := H) hΦ
  have h2 : ∀ v : ℂ, Tendsto (fun n => fderiv ℝ (fun w => Φ (u n w)) z v) atTop (𝓝 (fderiv ℝ (fun w => Φ (u' w)) z v)) := fun v => ((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp h1
  have h4 : Tendsto (fun n => B (Φ (u n z))) atTop (𝓝 (B (Φ (u' z)))) := (hB (u' z)).tendsto.comp h0
  have h5 : Tendsto (fun n => B (Φ (u n z)) (fderiv ℝ (fun w => Φ (u n w)) z 1)) atTop (𝓝 (B (Φ (u' z)) (fderiv ℝ (fun w => Φ (u' w)) z 1))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (B (Φ (u' z)), fderiv ℝ (fun w => Φ (u' w)) z 1)).comp (h4.prodMk_nhds (h2 1))
  have h3 : Tendsto (fun n => B (Φ (u n z)) (fderiv ℝ (fun w => Φ (u n w)) z 1) (fderiv ℝ (fun w => Φ (u n w)) z Complex.I)) atTop (𝓝 (B (Φ (u' z)) (fderiv ℝ (fun w => Φ (u' w)) z 1) (fderiv ℝ (fun w => Φ (u' w)) z Complex.I))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (B (Φ (u' z)) (fderiv ℝ (fun w => Φ (u' w)) z 1), fderiv ℝ (fun w => Φ (u' w)) z Complex.I)).comp (h5.prodMk_nhds (h2 Complex.I))
  rw [fderiv_emb hΦ hu', fderiv_emb hΦ hu', hB'] at h3
  refine h3.congr' ?_
  filter_upwards [hu] with n hn
  rw [fderiv_emb hΦ hn, fderiv_emb hΦ hn, hB']
  rfl

/-- The same for limits as in `exists_planeCurve_limit`. -/
theorem tendsto_omDens_of_limit {Φ : Q → V} (hΦ : IsProperEmbedding E Φ) {O : Set ℂ} (hO : IsOpen O) {a : ℕ → ℂ → ℝ} {u : ℕ → ℂ → Q} {a' : ℂ → ℝ} {u' : ℂ → Q} (h' : IsPlaneCurve J O a' u')
    (h : ∀ z ∈ O, ∀ᶠ n in atTop, ∃ r > 0, IsPlaneCurve J (ball z r) (a n) (u n))
    (hl : ∀ K ⊆ O, IsCompact K → ∀ i : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (ambC Φ (a n) (u n))) (iteratedFDeriv ℝ i (ambC Φ a' u')) atTop K) {z : ℂ} (hz : z ∈ O) :
    Tendsto (fun n => fderiv ℝ (ambC Φ (a n) (u n)) z) atTop (𝓝 (fderiv ℝ (ambC Φ a' u') z)) ∧ Tendsto (fun n => a n z) atTop (𝓝 (a' z)) ∧ Tendsto (fun n => omDens H (u n) z) atTop (𝓝 (omDens H u' z)) := by
  have h0 : Tendsto (fun n => ambC Φ (a n) (u n) z) atTop (𝓝 (ambC Φ a' u' z)) := by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (ℝ × V) (fun _ => 0)).continuous.tendsto _).comp ((hl {z} (singleton_subset_iff.2 hz) isCompact_singleton 0).tendsto_at (mem_singleton z))
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  have h1 : Tendsto (fun n => fderiv ℝ (ambC Φ (a n) (u n)) z) atTop (𝓝 (fderiv ℝ (ambC Φ a' u') z)) := by
    have h2 := ((continuousMultilinearCurryFin1 ℝ ℂ (ℝ × V)).continuous.tendsto _).comp ((hl {z} (singleton_subset_iff.2 hz) isCompact_singleton 1).tendsto_at (mem_singleton z))
    refine (h2.congr fun n => ?_).trans_eq ?_
    · ext v <;> simp [iteratedFDeriv_one_apply]
    · congr 1; ext v <;> simp [iteratedFDeriv_one_apply]
  have hd : ∀ {O : Set ℂ} {a : ℂ → ℝ} {u : ℂ → Q}, IsOpen O → z ∈ O → IsPlaneCurve J O a u → DifferentiableAt ℝ (ambC Φ a u) z ∧ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z := fun hO hz h =>
    ⟨((h.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn h.smooth_u).contDiffOn).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp), (h.smooth_u.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)⟩
  have hs : ∀ {a : ℂ → ℝ} {u : ℂ → Q}, DifferentiableAt ℝ (ambC Φ a u) z → fderiv ℝ (fun w => Φ (u w)) z = (ContinuousLinearMap.snd ℝ ℝ V) ∘L fderiv ℝ (ambC Φ a u) z := fun h =>
    ((ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  have hn : ∀ᶠ n in atTop, DifferentiableAt ℝ (ambC Φ (a n) (u n)) z ∧ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u n) z := (h z hz).mono fun n ⟨r, hr, h3⟩ => hd isOpen_ball (mem_ball_self hr) h3
  refine ⟨h1, (continuous_fst.tendsto _).comp h0, tendsto_omDens hΦ (hn.mono fun n h => h.2) (hd hO hz h').2 ((continuous_snd.tendsto _).comp h0) ?_⟩
  rw [hs (hd hO hz h').1]
  refine (((ContinuousLinearMap.compL ℝ ℂ (ℝ × V) V (ContinuousLinearMap.snd ℝ ℝ V)).continuous.tendsto _).comp h1).congr' ?_
  filter_upwards [hn] with n h
  exact (hs h.1).symm

end Limit

end SFT
