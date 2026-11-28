import GWMemoir.ScSmoothHatShift
import GWMemoir.GluingUniformEst

/-!
# Theorem 2.50(2): the map `(a, ξ) ↦ π̂_a ξ` is sc⁰

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 51–52.  The memoir
states Theorem 2.50 and refers to its reference [28] for the proof (p. 52); the sc-smoothness of
`π` (Theorem 2.49(2)) is referred to Section 2.4 of [28] (p. 50).

For the projection `π̂_a` of (2.12) on `F_m = H^{ℓ+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`
(`piHatLvl`, `π̂₀ = id`), this file proves the level-`0` part of `MemoirTheorem250Two`: the map
`π̂ : B_{1/2} ⊕ F → F`, `(a, ξ) ↦ π̂_a ξ`, is **sc⁰** (Definition 1.1.13 of the book, 2021 p. 10):
it maps every level `F_m` into itself and is continuous on `B_{1/2} × F_m` for every `m`
(`memoir_theorem_2_50_two_isSc0`, for every offset `ℓ`; `ℓ = 2` is the memoir's).

The proof.
* `piHatLvl_rep`: on representatives `ξ = ([u]_{ℝ⁺}, [v]_{ℝ⁻})`,
  `π̂_a ξ = ([(β_a/γ_a) w]_{ℝ⁺}, [τ⁻¹((1 - β_a)/γ_a) w]_{ℝ⁻})`, `w = β_a u + (1 - β_a) τ v`
  (`repHat`).  This depends on `(R, ϑ)` continuously (`continuous_repHat`, from the joint
  continuity of shifts and multipliers in `GWMemoir.ScSmoothHatShift`), and only on `ϑ mod 1`
  (`repHat_int`), so it is continuous in `a ≠ 0` although `ϑ = -arg(a)/2π` is not
  (`exists_twist_lift`).
* `piHatLvl_test`: for test functions supported in `|s| ≤ S` and `R ≥ 2S + 2`, `π̂_a ξ = ξ`;
  since `R = φ(|a|) → ∞` as `a → 0` (`eventually_le_glLength`), `π̂_a ξ → ξ = π̂₀ ξ` on a dense set.
* The bound `‖π̂_a‖ ≤ C` uniform in `a` (`piHat_uniform`) and the density argument
  `continuousAt_apply_of_dense` give the joint continuity at `a = 0` and at `a ≠ 0`.
* `toBase_piHatLvl`: `π̂_a` commutes with the inclusions of the levels.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The gluing parameters near `0` and near `a₀ ≠ 0` -/

/-- `R = φ(|a|) → ∞` as `a → 0`. -/
lemma eventually_le_glLength (M : ℝ) : ∀ᶠ a in 𝓝 (0 : ℂ), a ≠ 0 → M ≤ glLength a := by
  have hε : (0 : ℝ) < 1 / (|M| + 3) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with a ha ha0
  rw [Metric.mem_ball, dist_zero_right] at ha
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have h1 : |M| + 3 < ‖a‖⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hpos]; simpa using ha
  have h2 := Real.add_one_le_exp ‖a‖⁻¹
  have h3 := Real.exp_one_lt_d9
  have h4 := le_abs_self M
  unfold glLength expProfile
  linarith

lemma continuousAt_glLength {a₀ : ℂ} (h : a₀ ≠ 0) : ContinuousAt glLength a₀ := by
  unfold glLength expProfile
  exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h)).rexp).sub continuousAt_const

/-- Near `a₀ ≠ 0` the twist `ϑ = -arg(a)/2π` agrees, up to integers, with a function continuous
at `a₀`. -/
lemma exists_twist_lift {a₀ : ℂ} (h : a₀ ≠ 0) :
    ∃ θ : ℂ → ℝ, ContinuousAt θ a₀ ∧ ∀ a : ℂ, a ≠ 0 → ∃ k : ℤ, glTwist a = θ a + k := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane h with hs | hs
  · exact ⟨glTwist, ((Complex.continuousAt_arg hs).neg).div_const _, fun a _ => ⟨0, by simp⟩⟩
  · refine ⟨fun a => -Complex.arg (-a) / (2 * Real.pi) + 1 / 2,
      ((((Complex.continuousAt_arg hs).comp continuous_neg.continuousAt).neg).div_const _).add
        continuousAt_const, fun a ha => ?_⟩
    have e := Complex.arg_neg_coe_angle ha
    rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
    obtain ⟨k, hk⟩ := e
    refine ⟨k, ?_⟩
    have hpi := Real.pi_pos
    simp only [glTwist]
    field_simp
    linarith

/-! ## 2. The representative formula for `π̂_a` -/

section Rep

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (m : ℕ)

local notation "Hk" => H (ℓ + m) (δ_nonneg δ h0 hmono m)

/-- `w = β_a u + (1 - β_a) τ v` on `ℝ × S¹`, for `c = (R, ϑ)`. -/
def wHat (c : ℝ × ℝ) (u v : Hk) : Hk :=
  mulHL _ (m1 hβ c.1 (ℓ + m)) u + mulHL _ (m2 hβ c.1 (ℓ + m)) (shH c.1 c.2 v)

/-- `([(β_a/γ_a) w]_{ℝ⁺}, [τ⁻¹((1 - β_a)/γ_a) w]_{ℝ⁻})`, for `c = (R, ϑ)`. -/
def repHat (c : ℝ × ℝ) (u v : Hk) : (scFHat ℓ δ h0 hmono) m :=
  (qPo ℓ δ h0 hmono m (mulHL _ (m3 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c u v)),
    qNo ℓ δ h0 hmono m (shH (-c.1) (-c.2) (mulHL _ (m4 hβ c.1 (ℓ + m))
      (wHat ℓ δ h0 hmono hβ m c u v))))

/-- **The representative formula** for `π̂_a`, formula (2.12) on the Sobolev levels. -/
theorem piHatLvl_rep {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (u v : Hk) :
    piHatLvl ℓ δ h0 hmono hβ hR2 ϑ m (qPo ℓ δ h0 hmono m u, qNo ℓ δ h0 hmono m v) =
      repHat ℓ δ h0 hmono hβ m (R, ϑ) u v := by
  have hA : APh ℓ δ h0 hmono hβ m (qPo ℓ δ h0 hmono m u) +
      ANh ℓ δ h0 hmono hβ ϑ m (qNo ℓ δ h0 hmono m v) =
      qZo ℓ δ h0 hmono (R := R) m (wHat ℓ δ h0 hmono hβ m (R, ϑ) u v) := by
    rw [wHat, map_add]; rfl
  change (PPh ℓ δ h0 hmono hβ hR2 m (APh ℓ δ h0 hmono hβ m (qPo ℓ δ h0 hmono m u) +
        ANh ℓ δ h0 hmono hβ ϑ m (qNo ℓ δ h0 hmono m v)) - WPh ℓ δ h0 hmono hβ (R := R) m 0,
      PNh ℓ δ h0 hmono hβ hR2 ϑ m (APh ℓ δ h0 hmono hβ m (qPo ℓ δ h0 hmono m u) +
        ANh ℓ δ h0 hmono hβ ϑ m (qNo ℓ δ h0 hmono m v)) +
        WNh ℓ δ h0 hmono hβ (R := R) ϑ m 0) = _
  rw [hA, map_zero, map_zero, sub_zero, add_zero]
  rfl

/-- `ϑ` enters only through `ϑ mod 1`. -/
lemma shH_int {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (R ϑ : ℝ) (k : ℤ) (u : H n hd) :
    shH R (ϑ + k) u = shH R ϑ u := by
  have hk : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  have e : shT R (ϑ + k) = shT R ϑ := by
    funext x
    simp only [shT, rot, AddCircle.coe_add, hk, add_zero]
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [val_shH R (ϑ + k) u, val_shH R ϑ u] with x h1 h2
  rw [h1, h2, e]

lemma repHat_int (R ϑ : ℝ) (k : ℤ) (u v : Hk) :
    repHat ℓ δ h0 hmono hβ m (R, ϑ + k) u v = repHat ℓ δ h0 hmono hβ m (R, ϑ) u v := by
  have e : -(ϑ + k) = -ϑ + ((-k : ℤ) : ℝ) := by push_cast; ring
  simp only [repHat, wHat, shH_int, e]
  rfl

/-- `(R, ϑ) ↦ repHat (R, ϑ) u v` is continuous. -/
theorem continuous_repHat (u v : Hk) :
    Continuous fun c : ℝ × ℝ => repHat ℓ δ h0 hmono hβ m c u v := by
  have hM := fun {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) =>
    continuous_mulβ_joint (k := ℓ + m) (hd := δ_nonneg δ h0 hmono m) hβ hF
  have hS := continuous_shH_joint (k := ℓ + m) (hd := δ_nonneg δ h0 hmono m)
  have c1 : Continuous fun c : ℝ × ℝ => mulHL _ (m1 hβ c.1 (ℓ + m)) u := by
    have := (hM (F := id) contDiff_id).comp (continuous_fst.prodMk continuous_const :
      Continuous fun c : ℝ × ℝ => (c.1, u))
    exact this
  have c2 : Continuous fun c : ℝ × ℝ => mulHL _ (m2 hβ c.1 (ℓ + m)) (shH c.1 c.2 v) := by
    have h1 : Continuous fun c : ℝ × ℝ => shH c.1 c.2 v := by
      have := hS.comp (continuous_id.prodMk continuous_const : Continuous fun c : ℝ × ℝ => (c, v))
      exact this
    have := (hM (F := fun b => 1 - b) (contDiff_const.sub contDiff_id)).comp
      (continuous_fst.prodMk h1 : Continuous fun c : ℝ × ℝ => (c.1, shH c.1 c.2 v))
    exact this
  have cw : Continuous fun c : ℝ × ℝ => wHat ℓ δ h0 hmono hβ m c u v := c1.add c2
  have c3 : Continuous fun c : ℝ × ℝ =>
      mulHL _ (m3 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c u v) := by
    have := (hM contDiff_F3).comp (continuous_fst.prodMk cw :
      Continuous fun c : ℝ × ℝ => (c.1, wHat ℓ δ h0 hmono hβ m c u v))
    exact this
  have c4 : Continuous fun c : ℝ × ℝ =>
      mulHL _ (m4 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c u v) := by
    have := (hM contDiff_F4).comp (continuous_fst.prodMk cw :
      Continuous fun c : ℝ × ℝ => (c.1, wHat ℓ δ h0 hmono hβ m c u v))
    exact this
  have c5 : Continuous fun c : ℝ × ℝ => shH (-c.1) (-c.2)
      (mulHL _ (m4 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c u v)) := by
    have := hS.comp ((continuous_fst.neg.prodMk continuous_snd.neg).prodMk c4 :
      Continuous fun c : ℝ × ℝ => ((-c.1, -c.2),
        mulHL _ (m4 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c u v)))
    exact this
  exact ((qPo ℓ δ h0 hmono m).continuous.comp c3).prodMk ((qNo ℓ δ h0 hmono m).continuous.comp c5)

/-! ## 3. `π̂_a ξ = ξ` for compactly supported `ξ` and large `R` -/

lemma mulHL_mulHL_of_supp {n : ℕ} {d : ℝ} {hd : 0 ≤ d} {χ₁ χ₂ : ℝ → ℝ} (h₁ : Mult n χ₁)
    (h₂ : Mult n χ₂) {u : H n hd} {f : ℝ × ℝ → ℝ} (hf : valCLM n hd u =ᵐ[cyl] f) {c : ℝ}
    (hc : ∀ x, f x ≠ 0 → χ₁ x.1 * χ₂ x.1 = c) : mulHL χ₁ h₁ (mulHL χ₂ h₂ u) = c • u := by
  apply valCLM_injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [val_mulHL χ₁ h₁ (mulHL χ₂ h₂ u), val_mulHL χ₂ h₂ u, hf,
    Lp.coeFn_smul c (valCLM n hd u)] with x e1 e2 e3 e4
  rw [e1, e2, e4, Pi.smul_apply, e3, smul_eq_mul]
  by_cases h : f x = 0
  · rw [h]; ring
  · rw [← hc x h]; ring

lemma F3_one : F3 1 = 1 := by norm_num [F3]
lemma F4_zero : F4 0 = 1 := by norm_num [F4]

/-- For test functions `φ, ψ` vanishing for `|s| > S` and `R ≥ 2S + 2`, `π̂_a (φ, ψ) = (φ, ψ)`:
`β_a = 1` on the support of `φ` and `β_a = 0` on the support of `τ ψ`. -/
theorem repHat_test {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) {S : ℝ}
    (hφS : ∀ s t, S < |s| → φ (s, t) = 0) (hψS : ∀ s t, S < |s| → ψ (s, t) = 0) {R : ℝ}
    (hR : 2 * S + 2 ≤ R) (ϑ : ℝ) :
    repHat ℓ δ h0 hmono hβ m (R, ϑ) (toH (ℓ + m) (δ_nonneg δ h0 hmono m) hφ)
        (toH (ℓ + m) (δ_nonneg δ h0 hmono m) hψ) =
      (qPo ℓ δ h0 hmono m (toH (ℓ + m) (δ_nonneg δ h0 hmono m) hφ),
        qNo ℓ δ h0 hmono m (toH (ℓ + m) (δ_nonneg δ h0 hmono m) hψ)) := by
  set hd := δ_nonneg δ h0 hmono m
  set Φ := toH (ℓ + m) hd hφ
  set Ψ := toH (ℓ + m) hd hψ
  have hτ : shH R ϑ Ψ = toH (ℓ + m) hd (hψ.add_const (-R, -ϑ)) := shH_toH R ϑ hψ
  have hlo : ∀ x : ℝ × ℝ, φ x ≠ 0 → βa β R x.1 = 1 := fun x hx => by
    have : |x.1| ≤ S := not_lt.1 fun h => hx (hφS x.1 x.2 h)
    exact βa_one hβ (by linarith [le_abs_self x.1])
  have hhi : ∀ x : ℝ × ℝ, ψ (x + (-R, -ϑ)) ≠ 0 → βa β R x.1 = 0 := fun x hx => by
    have : |x.1 - R| ≤ S := not_lt.1 fun h => hx (hψS _ _ (by simpa [sub_eq_add_neg] using h))
    exact βa_zero hβ (by linarith [neg_abs_le (x.1 - R)])
  have e1 : mulHL _ (m3 hβ R (ℓ + m)) (mulHL _ (m1 hβ R (ℓ + m)) Φ) = Φ := by
    rw [mulHL_mulHL_of_supp _ _ (val_toH hφ) (c := 1) fun x hx => by
      simp only [hlo x hx, F3_one, mul_one], one_smul]
  have e2 : mulHL _ (m3 hβ R (ℓ + m)) (mulHL _ (m2 hβ R (ℓ + m)) (shH R ϑ Ψ)) = 0 := by
    rw [hτ, mulHL_mulHL_of_supp _ _ (val_toH (hψ.add_const (-R, -ϑ))) (c := 0) fun x hx => by
      simp only [hhi x hx, F3_zero, zero_mul], zero_smul]
  have e3 : mulHL _ (m4 hβ R (ℓ + m)) (mulHL _ (m1 hβ R (ℓ + m)) Φ) = 0 := by
    rw [mulHL_mulHL_of_supp _ _ (val_toH hφ) (c := 0) fun x hx => by
      simp only [hlo x hx, F4_one, zero_mul], zero_smul]
  have e4 : mulHL _ (m4 hβ R (ℓ + m)) (mulHL _ (m2 hβ R (ℓ + m)) (shH R ϑ Ψ)) = shH R ϑ Ψ := by
    rw [hτ, mulHL_mulHL_of_supp _ _ (val_toH (hψ.add_const (-R, -ϑ))) (c := 1) fun x hx => by
      simp only [hhi x hx, F4_zero, sub_zero, mul_one], one_smul]
  simp only [repHat, wHat, map_add, e1, e2, e3, e4, add_zero, zero_add, shH_shH]
  rfl

/-! ## 4. The family `a ↦ π̂_a` on level `m` -/

/-- `π̂_a` on level `m`, with `π̂_a = id` for `a = 0` (and for `|a| ≥ 1/2`). -/
def piHatT (a : ℂ) : (scFHat ℓ δ h0 hmono) m →L[ℝ] (scFHat ℓ δ h0 hmono) m :=
  if h : a ≠ 0 ∧ ‖a‖ < 1 / 2 then
    piHatLvl ℓ δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m
  else ContinuousLinearMap.id ℝ _

lemma piHatT_bound : ∃ C, 0 < C ∧ ∀ a, ‖piHatT ℓ δ h0 hmono hβ m a‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := piHat_uniform ℓ δ h0 hmono hβ m
  refine ⟨max C 1, by positivity, fun a => ?_⟩
  unfold piHatT
  split_ifs with h
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ =>
      (hb _ _ _ ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)

/-- The pairs of test functions, dense in `F_m`. -/
def testPairs : Set ((scFHat ℓ δ h0 hmono) m) :=
  (qPo ℓ δ h0 hmono m '' {u | ∃ φ, ∃ hφ : IsTest φ, u = toH (ℓ + m) (δ_nonneg δ h0 hmono m) hφ}) ×ˢ
    (qNo ℓ δ h0 hmono m '' {u | ∃ φ, ∃ hφ : IsTest φ, u = toH (ℓ + m) (δ_nonneg δ h0 hmono m) hφ})

lemma dense_testPairs : Dense (testPairs ℓ δ h0 hmono m) := by
  have hP : Function.Surjective (qPo ℓ δ h0 hmono m) := Submodule.mkQ_surjective _
  have hN : Function.Surjective (qNo ℓ δ h0 hmono m) := Submodule.mkQ_surjective _
  exact (hP.denseRange.dense_image (qPo ℓ δ h0 hmono m).continuous (dense_test _ _)).prod
    (hN.denseRange.dense_image (qNo ℓ δ h0 hmono m).continuous (dense_test _ _))

/-- At `a = 0`: on test pairs, `π̂_a ξ = ξ` for `a` near `0`. -/
lemma continuousAt_piHatT_zero {ξ : (scFHat ℓ δ h0 hmono) m} (hξ : ξ ∈ testPairs ℓ δ h0 hmono m) :
    ContinuousAt (fun a => piHatT ℓ δ h0 hmono hβ m a ξ) 0 := by
  obtain ⟨p, q⟩ := ξ
  obtain ⟨⟨_, ⟨φ, hφ, rfl⟩, rfl⟩, ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩⟩ := hξ
  obtain ⟨S1, hS1⟩ := hφ.bddSupp
  obtain ⟨S2, hS2⟩ := hψ.bddSupp
  set S := max S1 S2
  have hξ0 : piHatT ℓ δ h0 hmono hβ m 0 (qPo ℓ δ h0 hmono m (toH _ _ hφ),
      qNo ℓ δ h0 hmono m (toH _ _ hψ)) =
      (qPo ℓ δ h0 hmono m (toH _ _ hφ), qNo ℓ δ h0 hmono m (toH _ _ hψ)) := by
    unfold piHatT; rw [dif_neg (by simp)]; rfl
  rw [ContinuousAt, hξ0]
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_le_glLength (2 * S + 2)] with a ha
  unfold piHatT
  split_ifs with h
  · rw [piHatLvl_rep]
    exact repHat_test ℓ δ h0 hmono hβ m hφ hψ
      (fun s t hs => hS1 s t (lt_of_le_of_lt (le_max_left _ _) hs))
      (fun s t hs => hS2 s t (lt_of_le_of_lt (le_max_right _ _) hs)) (ha h.1) _
  · rfl

/-- At `a₀ ≠ 0`, `|a₀| < 1/2`: `a ↦ π̂_a ξ` is continuous at `a₀` for every `ξ`. -/
lemma continuousAt_piHatT_ne {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)
    (ξ : (scFHat ℓ δ h0 hmono) m) :
    ContinuousAt (fun a => piHatT ℓ δ h0 hmono hβ m a ξ) a₀ := by
  obtain ⟨p, q⟩ := ξ
  obtain ⟨u, rfl⟩ : ∃ u, qPo ℓ δ h0 hmono m u = p := Submodule.mkQ_surjective _ p
  obtain ⟨v, rfl⟩ : ∃ v, qNo ℓ δ h0 hmono m v = q := Submodule.mkQ_surjective _ q
  obtain ⟨θ, hθ, hθk⟩ := exists_twist_lift ha₀
  have hev : ∀ᶠ a in 𝓝 a₀, a ≠ 0 ∧ ‖a‖ < 1 / 2 :=
    (isOpen_ne.and (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨ha₀, ha⟩
  have e : (fun a => piHatT ℓ δ h0 hmono hβ m a (qPo ℓ δ h0 hmono m u, qNo ℓ δ h0 hmono m v))
      =ᶠ[𝓝 a₀] fun a => repHat ℓ δ h0 hmono hβ m (glLength a, θ a) u v := by
    filter_upwards [hev] with a h
    obtain ⟨k, hk⟩ := hθk a h.1
    simp only [piHatT, dif_pos h]
    rw [← repHat_int ℓ δ h0 hmono hβ m _ _ k, ← hk]
    exact piHatLvl_rep ℓ δ h0 hmono hβ m _ _ u v
  refine ContinuousAt.congr ?_ e.symm
  exact (continuous_repHat ℓ δ h0 hmono hβ m u v).continuousAt.comp
    ((continuousAt_glLength ha₀).prodMk hθ)

/-- **Joint continuity** of `(a, ξ) ↦ π̂_a ξ` on `B_{1/2} × F_m`. -/
theorem continuousAt_piHatT {a₀ : ℂ} (ha : ‖a₀‖ < 1 / 2) (ξ₀ : (scFHat ℓ δ h0 hmono) m) :
    ContinuousAt (fun q : ℂ × (scFHat ℓ δ h0 hmono) m => piHatT ℓ δ h0 hmono hβ m q.1 q.2)
      (a₀, ξ₀) := by
  obtain ⟨C, -, hC⟩ := piHatT_bound ℓ δ h0 hmono hβ m
  by_cases h : a₀ = 0
  · subst h
    exact continuousAt_apply_of_dense (piHatT ℓ δ h0 hmono hβ m) (Eventually.of_forall hC)
      (dense_testPairs ℓ δ h0 hmono m)
      (fun ξ hξ => continuousAt_piHatT_zero ℓ δ h0 hmono hβ m hξ) ξ₀
  · exact continuousAt_apply_of_dense (piHatT ℓ δ h0 hmono hβ m) (Eventually.of_forall hC)
      dense_univ (fun ξ _ => continuousAt_piHatT_ne ℓ δ h0 hmono hβ m h ha ξ) ξ₀

end Rep

/-! ## 5. Compatibility with the levels -/

section Incl

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} {R : ℝ} (hβ : IsCutoff β) (hR2 : 2 ≤ R) (ϑ : ℝ)

theorem psiHat_incl (m : ℕ) (y : (scGHat ℓ δ h0 hmono R) (m + 1)) :
    (scFHat ℓ δ h0 hmono).incl m (PsiHat ℓ δ h0 hmono hβ hR2 ϑ (m + 1) y) =
      PsiHat ℓ δ h0 hmono hβ hR2 ϑ m ((scGHat ℓ δ h0 hmono R).incl m y) := by
  rw [← psiHat_phiHat ℓ δ h0 hmono hβ hR2 ϑ m ((scFHat ℓ δ h0 hmono).incl m _), ← phiHat_incl,
    phiHat_psiHat]

theorem piHatLvl_incl (m : ℕ) (x : (scFHat ℓ δ h0 hmono) (m + 1)) :
    (scFHat ℓ δ h0 hmono).incl m (piHatLvl ℓ δ h0 hmono hβ hR2 ϑ (m + 1) x) =
      piHatLvl ℓ δ h0 hmono hβ hR2 ϑ m ((scFHat ℓ δ h0 hmono).incl m x) := by
  change (scFHat ℓ δ h0 hmono).incl m (PsiHat ℓ δ h0 hmono hβ hR2 ϑ (m + 1)
      (gInHat ℓ δ h0 hmono (m + 1) (PhiHat ℓ δ h0 hmono hβ hR2 ϑ (m + 1) x).1)) =
    PsiHat ℓ δ h0 hmono hβ hR2 ϑ m
      (gInHat ℓ δ h0 hmono m (PhiHat ℓ δ h0 hmono hβ hR2 ϑ m ((scFHat ℓ δ h0 hmono).incl m x)).1)
  rw [psiHat_incl, ← phiHat_incl]
  congr 1

theorem toBase_piHatLvl : ∀ (m : ℕ) (x : (scFHat ℓ δ h0 hmono) m),
    (scFHat ℓ δ h0 hmono).toBase m (piHatLvl ℓ δ h0 hmono hβ hR2 ϑ m x) =
      piHatLvl ℓ δ h0 hmono hβ hR2 ϑ 0 ((scFHat ℓ δ h0 hmono).toBase m x)
  | 0, _ => rfl
  | m + 1, x => by
    rw [ScScale.toBase_succ, piHatLvl_incl, toBase_piHatLvl m]
    rfl

end Incl

/-! ## 6. Theorem 2.50(2): the sc⁰ part -/

section Sc0

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma piHatSc_toBase (m : ℕ) (x : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) m) :
    piHatSc ℓ δ h0 hmono hβ (((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase m x) =
      (scFHat ℓ δ h0 hmono).toBase m (piHatT ℓ δ h0 hmono hβ m x.1 x.2) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  unfold piHatSc piHatT
  split_ifs with h
  · exact (toBase_piHatLvl ℓ δ h0 hmono hβ _ _ m x.2).symm
  · rfl

/-- **Theorem 2.50(2), the sc⁰ part** (Memoir p. 52): the map
`π̂ : B_{1/2} ⊕ F → F`, `(a, (ξ⁺, ξ⁻)) ↦ π̂_a(ξ⁺, ξ⁻)` (`π̂₀ = id`), is sc⁰ (Definition 1.1.13,
2021 p. 10): `π̂` maps `B_{1/2} × F_m` into `F_m`, continuously, for every `m`.  Here
`F_m = H^{ℓ+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`; the memoir's case is `ℓ = 2`
(`memoir_theorem_2_50_two_isSc0`). -/
theorem isSc0_piHatSc :
    IsSc0 ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) (scFHat ℓ δ h0 hmono)
      {p | ‖p.1‖ < 1 / 2} (piHatSc ℓ δ h0 hmono hβ) where
  mem_range m x _ := ⟨piHatT ℓ δ h0 hmono hβ m x.1 x.2, (piHatSc_toBase ℓ δ h0 hmono hβ m x).symm⟩
  continuousOn m := by
    refine ContinuousOn.congr (f := fun x : ℂ × (scFHat ℓ δ h0 hmono) m =>
      piHatT ℓ δ h0 hmono hβ m x.1 x.2) (fun x hx => ?_) (fun x _ =>
        levelMap_eq_of_toBase_eq (piHatSc_toBase ℓ δ h0 hmono hβ m x).symm)
    have hx' : ‖x.1‖ < 1 / 2 := by
      have := hx
      rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase, ScBanach.const_toBase] at this
      exact this
    exact (continuousAt_piHatT ℓ δ h0 hmono hβ m hx' x.2).continuousWithinAt

/-- **Theorem 2.50(2), the sc⁰ part, in the memoir's form** (`ℓ = 2`): the level-`0` condition
`IsSck 0` of `MemoirTheorem250Two`. -/
theorem memoir_theorem_2_50_two_isSc0 :
    IsSck 0 ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) (scFHat 2 δ h0 hmono)
      {p | ‖p.1‖ < 1 / 2} (piHatSc 2 δ h0 hmono hβ) :=
  isSc0_piHatSc 2 δ h0 hmono hβ

end Sc0

end GWMemoir.Neck
