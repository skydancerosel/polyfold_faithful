import GWMemoir.GwIsoIsoLoc
import GWMemoir.Completeness

/-!
# Periodic continuous representatives on the cylinder, and their local class

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and the semi-norms of `H^{3,δ₀}_c(S, u*TQ)` (p. 66), used for the splicing at a given
parameter in the proof of the locally uniform bound behind Theorem 3.13 (pp. 69–70).

The Sobolev embedding `exists_continuous_rep` (`GWMemoir.Completeness`) gives a continuous
representative of an element of `H^{2,δ}(ℝ × S¹)` on the strip coordinates `ℝ × ℝ`.  Here the
representative is chosen `1`-periodic in `t`, so that it is a function on the cylinder:

* **`gwIsoQ_exists_rep_per`**: every `u ∈ H^{2,δ}` has a continuous representative which is
  `1`-periodic in `t` and bounded by `3 ‖u‖`.  The proof is that of `exists_continuous_rep`:
  the approximating test functions are periodic, and so is their uniform limit.
* `gwIsoQ_rep_unique`: two continuous, `1`-periodic functions which agree almost everywhere on
  the cylinder agree everywhere.
* `gwIsoQ_repH_eqOn`: on an open band `U × ℝ` the representative agrees with every
  representative which is continuous and periodic there.
* `gwIsoQ_repH`, `gwIsoQ_repCLM`: the representative, as a function of `u`; for every point
  `x` the value `u ↦ g_u(x)` is a bounded linear form of norm at most `3`.
* **`gwIsoQ_rep_sobInvAt`**: for `u ∈ H^{3,δ}`, the continuous periodic representative is of
  class `SobInvAt 3` at every point of `ℝ × ℝ` (read in the strip coordinates).  At a point
  `z`, the rotation `Neck.shH 0 (1/2 - t_z)` moves the circle `t = t_z` to the middle of the
  strip, and the cut-off at `z` is a re-cut of that element (`saG_good_recut`).
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The periodic continuous representative -/

section Rep

variable {δ : ℝ} {hδ : 0 ≤ δ}

/-- **The Sobolev embedding with periodicity**: every `u ∈ H^{2,δ}(ℝ × S¹)` has a continuous
representative which is `1`-periodic in `t` and bounded by `3 ‖u‖`. -/
theorem gwIsoQ_exists_rep_per (u : H 2 hδ) : ∃ g : ℝ × ℝ → ℝ, Continuous g ∧
    (∀ s t, g (s, t + 1) = g (s, t)) ∧ (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g ∧
    ∀ x, |g x| ≤ 3 * ‖u‖ := by
  have hdense := dense_test 2 hδ
  have hex : ∀ n : ℕ, ∃ φ, ∃ hφ : IsTest φ, dist (toH 2 hδ hφ) u < 1 / ((n : ℝ) + 1) :=
    fun n => by
      obtain ⟨w, hw, φ, hφ, rfl⟩ := Metric.dense_iff.1 hdense u (1 / ((n : ℝ) + 1))
        (by positivity)
      exact ⟨φ, hφ, by rw [Metric.mem_ball] at hw; exact hw⟩
  choose φ hφ hdist using hex
  have hdiff : ∀ n k x, |φ n x - φ k x| ≤ 3 * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
    intro n k x
    have h1 := test_abs_le_norm (hδ := hδ) ((hφ n).add ((hφ k).const_mul (-1))) x
    rw [toH_sub (hφ n) (hφ k)] at h1
    have h3 : ‖toH 2 hδ (hφ n) - toH 2 hδ (hφ k)‖ ≤ 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
      have := dist_triangle_right (toH 2 hδ (hφ n)) (toH 2 hδ (hφ k)) u
      rw [dist_eq_norm] at this; linarith [hdist n, hdist k]
    have e : (φ n + fun y => -1 * φ k y) x = φ n x - φ k x := by
      simp only [Pi.add_apply]; ring
    rw [e] at h1
    linarith
  have hcauchy : ∀ x, CauchySeq (fun n => φ n x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : 6 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN; nlinarith
    calc |φ n x - φ N x| ≤ 3 * (1 / ((n : ℝ) + 1) + 1 / ((N : ℝ) + 1)) := hdiff n N x
      _ ≤ 6 / ((N : ℝ) + 1) := by rw [div_eq_mul_one_div 6]; nlinarith
      _ < ε := h2
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  have hunif : ∀ n x, |φ n x - g x| ≤ 3 * (1 / ((n : ℝ) + 1)) := by
    intro n x
    have h1 : Tendsto (fun k => |φ n x - φ k x|) atTop (𝓝 |φ n x - g x|) :=
      (tendsto_const_nhds.sub (hg x)).abs
    have h2 : Tendsto (fun k : ℕ => 3 * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (3 * (1 / ((n : ℝ) + 1) + 0))) :=
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 3
    have := le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => hdiff n k x)
    simpa using this
  have hcont : Continuous g := by
    refine TendstoUniformly.continuous (p := atTop) (F := fun n x => φ n x) ?_
      (Frequently.of_forall fun n => (hφ n).smooth.continuous)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn x
    rw [dist_comm, Real.dist_eq]
    have h1 : (3 : ℝ) / ε < n + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : 3 * (1 / ((n : ℝ) + 1)) < ε := by
      rw [div_lt_iff₀ hε] at h1
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    exact (hunif n x).trans_lt h2
  have hconv : Tendsto (fun n => toH 2 hδ (hφ n)) atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨g, hcont, fun s t => ?_, ?_, fun x => ?_⟩
  · have h1 := hg (s, t + 1)
    have e : (fun n => φ n (s, t + 1)) = fun n => φ n (s, t) :=
      funext fun n => (hφ n).periodic s t
    rw [e] at h1
    exact tendsto_nhds_unique h1 (hg (s, t))
  · refine ae_eq_of_tendsto_Lp (f := fun n => valCLM 2 hδ (toH 2 hδ (hφ n)))
      (((valCLM 2 hδ).continuous.tendsto u).comp hconv) (F := φ)
      (fun n => ((hφ n).memLp 2).coeFn_toLp) (ae_of_all _ hg)
  · have h1 : Tendsto (fun n => |φ n x|) atTop (𝓝 |g x|) := (hg x).abs
    have h2 : Tendsto (fun n => 3 * ‖toH 2 hδ (hφ n)‖) atTop (𝓝 (3 * ‖u‖)) :=
      (hconv.norm).const_mul 3
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun n => test_abs_le_norm (hφ n) x)

/-- Integer periods from the period `1`. -/
lemma gwIsoQ_rep_perInt {g : ℝ × ℝ → ℝ} (hper : ∀ s t, g (s, t + 1) = g (s, t)) (s t : ℝ)
    (n : ℤ) : g (s, t + n) = g (s, t) := by
  have hP : Function.Periodic (fun t => g (s, t)) 1 := fun t => hper s t
  have := (hP.int_mul n) t
  simpa using this

/-- **Uniqueness**: two continuous functions, `1`-periodic in `t`, which agree almost
everywhere on the cylinder agree everywhere. -/
theorem gwIsoQ_rep_unique {g₁ g₂ : ℝ × ℝ → ℝ} (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hp₁ : ∀ s t, g₁ (s, t + 1) = g₁ (s, t)) (hp₂ : ∀ s t, g₂ (s, t + 1) = g₂ (s, t))
    (h : g₁ =ᵐ[cyl] g₂) : g₁ = g₂ := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
  have hOs : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 ⊆ univ ×ˢ Ioc 0 1 :=
    prod_mono subset_rfl Ioo_subset_Ioc_self
  have h1 : EqOn g₁ g₂ ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    gwIsoIL_eqOn_of_ae hO hOs hc₁.continuousOn hc₂.continuousOn h
  have h2 : EqOn g₁ g₂ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    have hcl : closure ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) =
        (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one,
        (closure_univ : closure (univ : Set ℝ) = univ)]
    rw [← hcl]
    exact h1.closure hc₁ hc₂
  funext x
  obtain ⟨s, t⟩ := x
  set n : ℤ := ⌊t⌋
  have hm : (s, t - n) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨mem_univ _, by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  have e1 := gwIsoQ_rep_perInt hp₁ s (t - n) n
  have e2 := gwIsoQ_rep_perInt hp₂ s (t - n) n
  rw [sub_add_cancel] at e1 e2
  rw [e1, e2]
  exact h2 hm

/-- **The periodic continuous representative** of `u ∈ H^{2,δ}`. -/
def gwIsoQ_repH (u : H 2 hδ) : ℝ × ℝ → ℝ := (gwIsoQ_exists_rep_per u).choose

lemma gwIsoQ_repH_continuous (u : H 2 hδ) : Continuous (gwIsoQ_repH u) :=
  (gwIsoQ_exists_rep_per u).choose_spec.1

lemma gwIsoQ_repH_per (u : H 2 hδ) (s t : ℝ) :
    gwIsoQ_repH u (s, t + 1) = gwIsoQ_repH u (s, t) :=
  (gwIsoQ_exists_rep_per u).choose_spec.2.1 s t

lemma gwIsoQ_repH_ae (u : H 2 hδ) : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] gwIsoQ_repH u :=
  (gwIsoQ_exists_rep_per u).choose_spec.2.2.1

lemma gwIsoQ_repH_bound (u : H 2 hδ) (x : ℝ × ℝ) : |gwIsoQ_repH u x| ≤ 3 * ‖u‖ :=
  (gwIsoQ_exists_rep_per u).choose_spec.2.2.2 x

/-- Any continuous periodic representative is the chosen one. -/
lemma gwIsoQ_repH_eq {u : H 2 hδ} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (hug : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g) :
    gwIsoQ_repH u = g :=
  gwIsoQ_rep_unique (gwIsoQ_repH_continuous u) hg (gwIsoQ_repH_per u) hper
    ((gwIsoQ_repH_ae u).symm.trans hug)

lemma gwIsoQ_repH_add (u v : H 2 hδ) :
    gwIsoQ_repH (u + v) = gwIsoQ_repH u + gwIsoQ_repH v := by
  refine gwIsoQ_repH_eq ((gwIsoQ_repH_continuous u).add (gwIsoQ_repH_continuous v))
    (fun s t => by simp only [Pi.add_apply, gwIsoQ_repH_per]) ?_
  filter_upwards [val_add_ae u v, gwIsoQ_repH_ae u, gwIsoQ_repH_ae v] with x h1 h2 h3
  rw [h1, h2, h3, Pi.add_apply]

lemma gwIsoQ_repH_smul (c : ℝ) (u : H 2 hδ) : gwIsoQ_repH (c • u) = c • gwIsoQ_repH u := by
  refine gwIsoQ_repH_eq ((gwIsoQ_repH_continuous u).const_smul c)
    (fun s t => by simp only [Pi.smul_apply, gwIsoQ_repH_per]) ?_
  filter_upwards [val_smul_ae c u, gwIsoQ_repH_ae u] with x h1 h2
  rw [h1, h2, Pi.smul_apply]

/-- **Agreement on an open band**: if `u = F` almost everywhere, with `F` continuous on
`U × ℝ` (`U` open) and `1`-periodic in `t` there, the representative agrees with `F` on
`U × ℝ`. -/
theorem gwIsoQ_repH_eqOn (u : H 2 hδ) {F : ℝ × ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContinuousOn F (U ×ˢ univ)) (hper : ∀ s ∈ U, ∀ t, F (s, t + 1) = F (s, t))
    (huF : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F) : EqOn (gwIsoQ_repH u) F (U ×ˢ univ) := by
  have hO : IsOpen (U ×ˢ Ioo (0 : ℝ) 1) := hU.prod isOpen_Ioo
  have hOs : U ×ˢ Ioo (0 : ℝ) 1 ⊆ univ ×ˢ Ioc 0 1 :=
    prod_mono (subset_univ _) Ioo_subset_Ioc_self
  have hsub : U ×ˢ Ioo (0 : ℝ) 1 ⊆ U ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  have h1 : EqOn (gwIsoQ_repH u) F (U ×ˢ Ioo (0 : ℝ) 1) :=
    gwIsoIL_eqOn_of_ae hO hOs (gwIsoQ_repH_continuous u).continuousOn (hF.mono hsub)
      ((gwIsoQ_repH_ae u).symm.trans huF)
  have hsub' : U ×ˢ Icc (0 : ℝ) 1 ⊆ U ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  have h2 : EqOn (gwIsoQ_repH u) F (U ×ˢ Icc (0 : ℝ) 1) := by
    refine h1.of_subset_closure (gwIsoQ_repH_continuous u).continuousOn (hF.mono hsub')
      (prod_mono subset_rfl Ioo_subset_Icc_self) ?_
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
    exact prod_mono subset_closure subset_rfl
  rintro ⟨s, t⟩ ⟨hs, -⟩
  set n : ℤ := ⌊t⌋
  have hm : (s, t - n) ∈ U ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hs, by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  have hPF : Function.Periodic (fun t => F (s, t)) 1 := fun t => hper s hs t
  have e1 := gwIsoQ_rep_perInt (gwIsoQ_repH_per u) s (t - n) n
  have e2 := (hPF.int_mul n) (t - n)
  simp only [mul_one, sub_add_cancel] at e1 e2
  rw [e1, e2]
  exact h2 hm

variable (hδ) in
/-- **The value of the representative at a point**, `u ↦ g_u(x)`, a bounded linear form of norm
at most `3`. -/
def gwIsoQ_repCLM (x : ℝ × ℝ) : H 2 hδ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => gwIsoQ_repH u x
      map_add' := fun u v => by simp only [gwIsoQ_repH_add, Pi.add_apply]
      map_smul' := fun c u => by
        simp only [gwIsoQ_repH_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
    3 fun u => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact gwIsoQ_repH_bound u x

lemma gwIsoQ_repCLM_apply (x : ℝ × ℝ) (u : H 2 hδ) :
    gwIsoQ_repCLM hδ x u = gwIsoQ_repH u x := rfl

end Rep

/-! ## 2. The local class of the representative -/

section Class

variable {δ : ℝ} {hδ : 0 ≤ δ}

/-- **The continuous periodic representative of an element of `H^{3,δ}` is of class
`SobInvAt 3` at every point**, read in the strip coordinates. -/
theorem gwIsoQ_rep_sobInvAt (u : H 3 hδ) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (hug : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g)
    (z : ℝ × ℝ) : SobInvAt saGL 3 g z := by
  set ϑ := 1 / 2 - z.2
  -- the rotated element represents `g(s, t - ϑ)`
  have hrot : (H.val (Neck.shH 0 ϑ u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => g (x.1, x.2 - ϑ) := by
    have h1 := Neck.val_shH 0 ϑ u
    have h2 := (Neck.measurePreserving_shT 0 ϑ).quasiMeasurePreserving.ae_eq_comp hug
    refine h1.trans (h2.trans (Eventually.of_forall fun x => ?_))
    obtain ⟨n, hn⟩ := Neck.rot_int ϑ x.2
    simp only [Function.comp, Neck.shT, sub_zero]
    rw [hn, gwIsoQ_rep_perInt hper]
  have hG : SobInvGood 3 fun x => g (x.1, x.2 - ϑ) := saG_good_of_ae hδ _ hrot
  have hgood : ∀ ℓ : ℝ →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut saGL g ℓ z (1 / 4)) := by
    intro ℓ
    have hℓ : ∀ r : ℝ, ℓ r = ℓ 1 * r := fun r => by
      rw [mul_comm, ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
    have h := saG_good_recut (k := 3) (hG.const_mul (ℓ 1)) (p₁ := (z.1, 1 / 2)) (ρ := 1 / 4)
      (by norm_num) (b := fun _ => 1)
      (G := fun p => ℓ (g (sobInv_pl saGL z (1 / 4) p))) contDiff_const
      (fun p _ => by
        simp only [saGTheta, sobInv_pl, ContinuousLinearEquiv.refl_apply, one_mul]
        conv_rhs => rw [hℓ]
        congr 2
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ϑ]; ring)
      (fun _ _ => one_ne_zero)
      (fun p hp => by
        have hb := abs_le.1 (sobInv_K_bdd hp).2
        refine ⟨mem_univ _, ?_, ?_⟩ <;> simp only [saGTheta] <;> linarith)
    exact h
  exact saG_sobInvAt_of_cut hg.continuousAt (by norm_num) hgood

/-- The same for the chosen representative of `u ∈ H^{3,δ}`. -/
theorem gwIsoQ_repH_sobInvAt (u : H 3 hδ) (z : ℝ × ℝ) :
    SobInvAt saGL 3 (gwIsoQ_repH (inclH hδ hδ (by norm_num : 2 ≤ 3) le_rfl u)) z :=
  gwIsoQ_rep_sobInvAt u (gwIsoQ_repH_continuous _) (gwIsoQ_repH_per _)
    (gwIsoQ_repH_ae (inclH hδ hδ (by norm_num : 2 ≤ 3) le_rfl u)) z

end Class

end GWMemoir
