import GWMemoir.P1Hk2
import GWMemoir.P1Hg5
import GWMemoir.P1TTa6

/-!
# The charts at a twisted triple point: the derivative at the slice points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12, for a main sphere of degree one which carries only the node.  The slice points of
the main sphere are `e₀` and `e₁`: the sections vanish there.

Let `U_x(y) = M_{C(y)}(exp_y(η_x(y)))` (`p1hk1U`) and let `Q ≠ e₁` be a point.

* **`p1hu1_nondeg`**: if for all `‖x‖ < r` with `η_x(Q) = 0` the map `U_x` takes the value
  `M_{C(Q)}(Q)` on a fixed disc around `Q` only at `Q`, then `dU_x(Q)` is injective for all these
  `x`: a section is changed by a field `λ c` with `λ(Q) = λ(e₁) = 0`;
* **`P1hgOK.nondeg`**: in the chart at a twisted centre `dU_x` is injective at `e₀` and `e₁`, for
  all points of the chart;
* **`p1hu1_moved`**: if `U_{x₀} ∘ M_e` has the values `t₀, t₁` at `e₀, e₁`, `M_e(e₂) = e₂`, and
  `dU_{x₀}` is injective at the points `M_e(e_i)`, there are sc-smooth parameters
  `v(x) = (σ, τ)` near `x₀` of maps `D` with `D(e₂) = e₂` and `U_x(D(e_i)) = t_i`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The change of the section -/

section Solve

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono) (Q : S2)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "φ₁" => extChartAt 𝓘(ℝ, E2) Q

/-- `c(X, p) = dσ⁻¹(M_{C(q)}⁻¹(p))` at `q = φ⁻¹(X)`: the vector which gives the value `p` at `q`. -/
def p1hu1Ph (C : S2 → p1Conf3) (p : E2 × E3) : E3 :=
  p1hk1V ((((φ₁).symm p.1 : S2) : E3), ((p1MobInv (C ((φ₁).symm p.1)) (retr p.2) : S2) : E3))

lemma p1hu1_symm_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φ₁).symm := fun X =>
  (contMDiffOn_extChartAt_symm (n := ∞) Q).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (s2_mem_target _ X))

lemma p1hu1_symm_self : (φ₁).symm (φ₁ Q) = Q := extChartAt_to_inv _

/-- The base point `(φ(Q), M_{C(Q)}(Q))`. -/
def p1hu1P0 (C : S2 → p1Conf3) : E2 × E3 :=
  (φ₁ Q, ((p1Mob (C Q) Q : S2) : E3))

lemma p1hu1_base (C : S2 → p1Conf3) :
    p1MobInv (C ((φ₁).symm (p1hu1P0 Q C).1)) (p1Mob (C Q) Q) = Q := by
  have e1 : (φ₁).symm (p1hu1P0 Q C).1 = Q := p1hu1_symm_self Q
  rw [e1, p1MobInv_p1Mob]

lemma p1hu1Ph_smooth {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) :
    ContDiffAt ℝ ∞ (p1hu1Ph Q C) (p1hu1P0 Q C) := by
  have e0 : retr (p1hu1P0 Q C).2 = p1Mob (C Q) Q := retr_coe _
  have h1 : ContMDiffAt 𝓘(ℝ, E2 × E3) 𝓘(ℝ, E2) ∞ (fun p : E2 × E3 => (φ₁).symm p.1)
      (p1hu1P0 Q C) := (p1hu1_symm_smooth Q _).comp _ contDiff_fst.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E2 × E3) 𝓘(ℝ, E2) ∞ (fun p : E2 × E3 => retr p.2) (p1hu1P0 Q C) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := retr) (f := fun p : E2 × E3 => p.2) (p1hu1P0 Q C)
      (contMDiffAt_retr (p1Mob (C Q) Q)) contDiff_snd.contMDiff.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, E2 × E3) p1I3 ∞ (fun p : E2 × E3 => C ((φ₁).symm p.1))
      (p1hu1P0 Q C) := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := C) _ (hC _) h1
  have h4 : ContMDiffAt 𝓘(ℝ, E2 × E3) 𝓘(ℝ, E2) ∞
      (fun p : E2 × E3 => p1MobInv (C ((φ₁).symm p.1)) (retr p.2)) (p1hu1P0 Q C) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (g := fun q : p1Conf3 × S2 => p1MobInv q.1 q.2)
      (f := fun p : E2 × E3 => (C ((φ₁).symm p.1), retr p.2)) _ (contMDiff_p1MobInv _)
      (h3.prodMk h2)
  have hc : ∀ q : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) q :=
    fun q => contMDiff_coe_sphere (n := 2) (m := ∞) q
  have h5 := (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) _ (hc _) h1).prodMk_space
    (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) _ (hc _) h4)
  have hw : p1MobInv (C ((φ₁).symm (p1hu1P0 Q C).1)) (retr (p1hu1P0 Q C).2) ∈
      p1NLocImg ((φ₁).symm (p1hu1P0 Q C).1) := by
    rw [e0, p1hu1_base]
    have e1 : (φ₁).symm (p1hu1P0 Q C).1 = Q := p1hu1_symm_self Q
    rw [e1]; exact p1lCen_ne Q
  exact ContDiffAt.comp (g := p1hk1V) _ (p1hk1V_smooth hw) (contMDiffAt_iff_contDiffAt.1 h5)

/-- The value `M_{C(Q)}(Q)` is reached from every point near `Q`. -/
lemma p1hu1_reach {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) :
    ∀ᶠ p : E2 × E3 in 𝓝 (p1hu1P0 Q C),
      p1MobInv (C ((φ₁).symm p.1)) (p1Mob (C Q) Q) ∈ p1NLocImg ((φ₁).symm p.1) := by
  have hc : Continuous fun q : S2 => p1lCen (q : E3) := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := p1lCen) (contDiffAt_p1lCen q).continuousAt
      continuous_subtype_val.continuousAt
  have h2 : Continuous fun q : S2 => ((p1MobInv (C q) (p1Mob (C Q) Q) : S2) : E3) := by
    have h3 : Continuous fun q : S2 => ((C q, p1Mob (C Q) Q) : p1Conf3 × S2) :=
      hC.continuous.prodMk continuous_const
    have h4 : Continuous ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        fun q : S2 => ((C q, p1Mob (C Q) Q) : p1Conf3 × S2)) :=
      contMDiff_p1MobInv.continuous.comp h3
    exact continuous_subtype_val.comp h4
  have h4 : Continuous fun q : S2 => 1 + inner ℝ (p1lCen (q : E3))
      ((p1MobInv (C q) (p1Mob (C Q) Q) : S2) : E3) :=
    continuous_const.add (hc.inner h2)
  have hs : Continuous fun p : E2 × E3 => (φ₁).symm p.1 :=
    (p1hu1_symm_smooth Q).continuous.comp continuous_fst
  have h5 := (h4.comp hs).continuousAt.eventually_ne (x := p1hu1P0 Q C) (y := 0) (by
    change 1 + inner ℝ (p1lCen (((φ₁).symm (p1hu1P0 Q C).1 : S2) : E3))
      ((p1MobInv (C ((φ₁).symm (p1hu1P0 Q C).1)) (p1Mob (C Q) Q) : S2) : E3) ≠ 0
    rw [p1hu1_base]
    have e1 : (φ₁).symm (p1hu1P0 Q C).1 = Q := p1hu1_symm_self Q
    rw [e1]; exact p1lCen_ne Q)
  exact h5

/-- **The change of the section.**  Near `Q`: for every `x` with `U_x(q) = M_{C(q)}(exp_q η_x(q))`
near `t = M_{C(Q)}(Q)` and `λ(q) ≠ 0` there is `c ∈ ℝ³`, `|c| ≤ K |t - U_x(q)| / |λ(q)|`, such
that the section `η_x + λ c` gives the value `t` at `q`. -/
theorem p1hu1_solve {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) {l : S2 → ℝ}
    {b : E3 → EU 0} (hb : ∀ c, ∀ y : S2, ηe (b c) (Sum.inl y) = retrD y (l y • c)) :
    ∃ (K : ℝ) (N : Set (E2 × E3)), 0 ≤ K ∧ IsOpen N ∧ p1hu1P0 Q C ∈ N ∧
      ∀ (x : EU 0) (X : E2) (q t u : S2), (φ₁).symm X = q → t = p1Mob (C Q) Q →
        u = p1Mob (C q) (p1NPre p1NLoc (ηe x) (Sum.inl q)) → l q ≠ 0 →
        (X, (t : E3)) ∈ N → (X, (u : E3)) ∈ N →
        ∃ c : E3, ‖c‖ ≤ K * ‖(t : E3) - (u : E3)‖ / |l q| ∧
          p1Mob (C q) (p1NPre p1NLoc (ηe (x + b c)) (Sum.inl q)) = t := by
  obtain ⟨K, U, hU, hLip⟩ := ((p1hu1Ph_smooth Q hC).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨N, hNs, hNo, hN⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (p1hu1_reach Q hC))
  refine ⟨K, N, K.2, hNo, hN, fun x X q t u hq ht hu hl h1 h2 => ?_⟩
  have hlip := hLip.dist_le_mul _ (hNs h1).1 _ (hNs h2).1
  have himg : p1MobInv (C q) t ∈ p1NLocImg q := by
    have h := (hNs h1).2
    rw [← hq, ht]; exact h
  have e1 : p1hu1Ph Q C (X, (t : E3)) = p1hk1V ((q : E3), ((p1MobInv (C q) t : S2) : E3)) := by
    simp only [p1hu1Ph, retr_coe, hq]
  have e2 : p1hu1Ph Q C (X, (u : E3)) =
      p1hk1V ((q : E3), ((p1NPre p1NLoc (ηe x) (Sum.inl q) : S2) : E3)) := by
    have h3 : p1MobInv (C q) u = p1NPre p1NLoc (ηe x) (Sum.inl q) := by
      rw [hu, p1MobInv_p1Mob]
    simp only [p1hu1Ph, retr_coe, hq, h3]
  generalize p1hu1Ph Q C (X, (t : E3)) = a₁ at hlip e1
  generalize p1hu1Ph Q C (X, (u : E3)) = a₂ at hlip e2
  refine ⟨(l q)⁻¹ • (a₁ - a₂), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [dist_eq_norm, dist_eq_norm] at hlip
    refine hlip.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) K.2)
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  · have h4 : p1NLocInv q (p1NPre p1NLoc (ηe x) (Sum.inl q)) = ηe x (Sum.inl q) :=
      p1NLocInv_ex q _
    have e3 : ηe (x + b ((l q)⁻¹ • (a₁ - a₂))) (Sum.inl q) = p1NLocInv q (p1MobInv (C q) t) := by
      rw [p1NEta_add]
      change ηe x (Sum.inl q) + ηe (b _) (Sum.inl q) = _
      rw [hb, smul_smul, mul_inv_cancel₀ hl, one_smul, map_sub, e1, e2, ← p1hk1_inv_eq,
        ← p1hk1_inv_eq, h4]
      abel
    change p1Mob (C q) (p1NLoc.ex ⟨q, ηe (x + b _) (Sum.inl q)⟩) = t
    rw [e3, p1NLoc_ex_inv himg, p1Mob_p1MobInv]

end Solve

/-! ## 2. The derivative at `Q` -/

section Nondeg

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono) (Q : S2)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "φ₁" => extChartAt 𝓘(ℝ, E2) Q

lemma p1hu1U_sigma (C : S2 → p1Conf3) {x : EU 0} (h1 : ηe x (Sum.inl Q) = 0) :
    p1hk1U hA δ h0 hmono hD C x Q = p1Mob (C Q) Q := by
  have h2 : p1NPre p1NLoc (ηe x) (Sum.inl Q) = Q := by
    change p1NLoc.ex ⟨Q, ηe x (Sum.inl Q)⟩ = Q
    rw [h1]; exact p1NLoc.ex_zero _
  rw [p1hk1U, h2]

/-- **The derivative at `Q ≠ e₁` is injective**, if for all points `x` of the ball with `η_x(Q) = 0`
the value at `Q` is taken on a fixed disc only at `Q`. -/
theorem p1hu1_nondeg (hδ0 : δ 0 < 2 * Real.pi) {C : S2 → p1Conf3}
    (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) {r ε : ℝ} (hε : 0 < ε)
    (hQ1 : Q ≠ pt 1) (hsig : ∀ x : EU 0, ‖x‖ < r → ηe x (Sum.inl Q) = 0 → ∀ z : S2, dist z Q ≤ ε →
      p1hk1U hA δ h0 hmono hD C x z = p1Mob (C Q) Q → z = Q)
    {x : EU 0} (hx : ‖x‖ < r) (hxQ : ηe x (Sum.inl Q) = 0)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk1U hA δ h0 hmono hD C x) Q) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk1U hA δ h0 hmono hD C x) Q) := by
  set U := p1hk1U hA δ h0 hmono hD C x with hU
  set X₀ : E2 := φ₁ Q with hX₀
  have hX1 : (φ₁).symm X₀ = Q := p1hu1_symm_self Q
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  -- the readings in `ℝ³`
  have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ :=
    (p1hu1_symm_smooth Q X₀).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁) Q :=
    (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
  have hι : ∀ q : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q :=
    fun q => (contMDiff_coe_sphere (n := 2) (m := ∞) q).mdifferentiableAt (by simp)
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁) Q v with hv'
  have hback : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v' = v := by
    have hs' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm (φ₁ Q) := hs
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) Q hs' hf
    have h2 : (φ₁).symm ∘ (φ₁) =ᶠ[𝓝 Q] id := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) Q] with y hy
      exact (φ₁).left_inv hy
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h1).symm
  -- the curve
  have hγ : HasFDerivAt (fun X : E2 => (((φ₁).symm X : S2) : E3))
      ((incD ((φ₁).symm X₀)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀)) X₀ := by
    have h := ((hι _).comp X₀ hs).hasMFDerivAt
    rw [mfderiv_comp X₀ (hι _) hs] at h
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  have hdU : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀) := by rw [hX1]; exact hd
  have hg : HasFDerivAt (fun X : E2 => ((U ((φ₁).symm X) : S2) : E3))
      ((incD (U ((φ₁).symm X₀))).comp ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀))) X₀ := by
    have h1 := hdU.comp X₀ hs
    have h := ((hι _).comp X₀ h1).hasMFDerivAt
    rw [mfderiv_comp X₀ (hι _) h1, mfderiv_comp X₀ hdU hs] at h
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  set w₀ : E3 := incD Q v with hw₀
  have hw0 : w₀ ≠ 0 := fun h => hv0
    ((retrD_incD Q v).symm.trans ((congrArg (retrD Q) h).trans (map_zero _)))
  -- the two derivatives along `v'`
  have hline : HasDerivAt (fun τ : ℝ => X₀ + τ • v') v' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add X₀
  have hl0 : X₀ + (0 : ℝ) • v' = X₀ := by rw [zero_smul, add_zero]
  have hγ1 : HasDerivAt (fun τ : ℝ => (((φ₁).symm (X₀ + τ • v') : S2) : E3)) w₀ 0 := by
    have hγ' := hγ
    rw [← hl0] at hγ'
    have h := hγ'.comp_hasDerivAt (0 : ℝ) hline
    refine h.congr_deriv ?_
    rw [hl0]
    change incD ((φ₁).symm X₀) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v') = _
    rw [hback, hX1]
  have hg1 : HasDerivAt (fun τ : ℝ => ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3)) 0 0 := by
    have hg' := hg
    rw [← hl0] at hg'
    have h := hg'.comp_hasDerivAt (0 : ℝ) hline
    refine h.congr_deriv ?_
    rw [hl0]
    change incD (U ((φ₁).symm X₀)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v')) = 0
    have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀) v = 0 := by rw [hX1]; exact hv
    rw [hback]
    exact (congrArg (incD (U ((φ₁).symm X₀))) e).trans (map_zero _)
  -- the function `λ`
  set g : E3 → ℝ := fun p => inner ℝ w₀ p * ‖p - ((pt 1 : S2) : E3)‖ ^ 2 with hg0
  have hgd : ContDiff ℝ ∞ g := (contDiff_const.inner ℝ contDiff_id).mul
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  set l : S2 → ℝ := fun y => g (y : E3) with hl
  have hlsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ l := fun y =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := g) y hgd.contMDiff.contMDiffAt
      (contMDiff_coe_sphere (n := 2) (m := ∞) y)
  have hwQ : inner ℝ w₀ (Q : E3) = 0 := by
    rw [real_inner_comm]; exact inner_incD Q v
  have hlQ : l Q = 0 := by
    change inner ℝ w₀ (Q : E3) * _ = 0
    rw [hwQ, zero_mul]
  have hl1 : l (pt 1) = 0 := by
    change _ * ‖((pt 1 : S2) : E3) - ((pt 1 : S2) : E3)‖ ^ 2 = 0
    rw [sub_self, norm_zero]; ring
  set N₀ : ℝ := ‖(Q : E3) - ((pt 1 : S2) : E3)‖ ^ 2 with hN₀
  have hN₀p : 0 < N₀ := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hQ1 (Subtype.ext h))) 2
  obtain ⟨b, B, hB, hbn, hb⟩ := p1hk1_exists_field hA δ h0 hmono hD hδ0 hlsm hl1
  obtain ⟨K, N, hK, hNo, hN, hsol⟩ := p1hu1_solve hA δ h0 hmono hD Q hC hb
  set t : S2 := p1Mob (C Q) Q with ht
  have hU1 : U Q = t := p1hu1U_sigma hA δ h0 hmono hD Q C hxQ
  -- the slopes
  have hsl : Tendsto (fun τ : ℝ => τ⁻¹ * l ((φ₁).symm (X₀ + τ • v'))) (𝓝[≠] 0)
      (𝓝 (inner ℝ w₀ w₀ * N₀)) := by
    have h1 : HasDerivAt (fun τ : ℝ => l ((φ₁).symm (X₀ + τ • v'))) (inner ℝ w₀ w₀ * N₀) 0 := by
      have e0 : (((φ₁).symm (X₀ + (0 : ℝ) • v') : S2) : E3) = Q := by rw [hl0, hX1]
      have h := (innerSL ℝ w₀).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ1
      have h' := h.mul (hγ1.sub_const ((pt 1 : S2) : E3)).norm_sq
      refine h'.congr_deriv ?_
      simp only [Function.comp, e0, innerSL_apply_apply, hwQ, zero_mul, add_zero]
      rfl
    have h2 := h1.tendsto_slope_zero
    refine h2.congr fun τ => ?_
    rw [zero_add, zero_smul, add_zero, hX1, hlQ, sub_zero, smul_eq_mul]
  have hsg : Tendsto (fun τ : ℝ => ‖τ⁻¹ • ((t : E3) - ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3))‖)
      (𝓝[≠] 0) (𝓝 0) := by
    have h2 := hg1.tendsto_slope_zero.norm
    rw [norm_zero] at h2
    refine h2.congr fun τ => ?_
    rw [zero_add, zero_smul, add_zero, hX1, hU1, ← norm_neg, ← smul_neg, neg_sub]
  have hww : (0 : ℝ) < inner ℝ w₀ w₀ * N₀ := mul_pos (real_inner_self_pos.2 hw0) hN₀p
  have hquot : Tendsto (fun τ : ℝ => B * (K * ‖τ⁻¹ • ((t : E3) -
      ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3))‖ / |τ⁻¹ * l ((φ₁).symm (X₀ + τ • v'))|))
      (𝓝[≠] 0) (𝓝 0) := by
    have h := ((hsg.const_mul K).div hsl.abs (abs_pos.2 hww.ne').ne').const_mul B
    simpa using h
  -- a small `τ`
  have hlc : Continuous fun τ : ℝ => X₀ + τ • v' := by fun_prop
  have hqc : Continuous fun τ : ℝ => (φ₁).symm (X₀ + τ • v') :=
    (p1hu1_symm_smooth Q).continuous.comp hlc
  have h1 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, (X₀ + τ • v', (t : E3)) ∈ N := by
    refine nhdsWithin_le_nhds ?_
    refine (hlc.prodMk continuous_const).continuousAt.preimage_mem_nhds (hNo.mem_nhds ?_)
    change (X₀ + (0 : ℝ) • v', (t : E3)) ∈ N
    rw [hl0]; exact hN
  have h2 : ∀ᶠ τ : ℝ in 𝓝[≠] 0,
      (X₀ + τ • v', ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3)) ∈ N := by
    refine nhdsWithin_le_nhds ?_
    refine (hlc.continuousAt.prodMk hg1.continuousAt).preimage_mem_nhds (hNo.mem_nhds ?_)
    change (X₀ + (0 : ℝ) • v', ((U ((φ₁).symm (X₀ + (0 : ℝ) • v')) : S2) : E3)) ∈ N
    rw [hl0, hX1, hU1]; exact hN
  have h3 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, dist ((φ₁).symm (X₀ + τ • v')) Q ≤ ε := by
    refine nhdsWithin_le_nhds ?_
    refine hqc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds_of_mem ?_)
    rw [hl0, hX1]; exact mem_ball_self hε
  have h4 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, 0 < τ⁻¹ * l ((φ₁).symm (X₀ + τ • v')) :=
    hsl.eventually (lt_mem_nhds hww)
  have h5 := hquot.eventually (gt_mem_nhds (sub_pos.2 hx))
  obtain ⟨τ, k1, k2, k3, k4, k5, k6⟩ := (h1.and (h2.and (h3.and (h4.and
    (h5.and self_mem_nhdsWithin))))).exists
  have hτ : τ ≠ 0 := k6
  set q := (φ₁).symm (X₀ + τ • v') with hq
  have hlq : l q ≠ 0 := fun h => by rw [h, mul_zero] at k4; exact lt_irrefl _ k4
  obtain ⟨c, hc, hval⟩ := hsol x (X₀ + τ • v') q t (U q) rfl rfl rfl hlq k1 k2
  have hcn : ‖b c‖ < r - ‖x‖ := by
    refine (hbn c).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hc.trans (le_of_eq ?_)) hB)
      k5)
    rw [norm_smul, abs_mul τ⁻¹ (l q), norm_inv, Real.norm_eq_abs, abs_inv]
    have hτ' : |τ| ≠ 0 := abs_ne_zero.2 hτ
    have hl' : |l q| ≠ 0 := abs_ne_zero.2 hlq
    generalize |l q| = L at hl' ⊢
    field_simp
  have hxc : ηe (x + b c) (Sum.inl Q) = 0 := by
    rw [p1NEta_add]
    change ηe x (Sum.inl Q) + ηe (b c) (Sum.inl Q) = 0
    rw [hxQ, hb, hlQ, zero_smul, map_zero, add_zero]
  have hq1 := hsig (x + b c) ((norm_add_le _ _).trans_lt (by linarith)) hxc q k3 hval
  exact hlq (by rw [hq1]; exact hlQ)

end Nondeg

/-! ## 3. The charts -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {D : P1hgDat}

/-- **The radius `ε` of the slice is positive.** -/
theorem P1hgRad.ε_pos {κ e ε : ℝ} (h : P1hgRad hA δ h0 hmono hD D κ e ε) : 0 < ε := by
  refine lt_of_le_of_ne h.εpos fun hε => ?_
  -- near the identity the centre changes by less than `2κ`
  have hVc : Continuous fun y : S2 => p1hfV D.A (Sum.inl y) :=
    (p1hfV_smooth D.A).continuous.comp continuous_inl
  have hG : Continuous fun p : p1Conf3 × S2 =>
      dist (p1hfV D.A (Sum.inl (p1Mob p.1 p.2))) (p1hfV D.A (Sum.inl p.2)) :=
    (hVc.comp contMDiff_p1Mob.continuous).dist (hVc.comp continuous_snd)
  have h1 : ∀ᶠ c in 𝓝 p1Std, ∀ z ∈ (univ : Set S2),
      dist (p1hfV D.A (Sum.inl (p1Mob c z))) (p1hfV D.A (Sum.inl z)) < 2 * κ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    refine hG.continuousAt.eventually (gt_mem_nhds ?_)
    change dist (p1hfV D.A (Sum.inl (p1Mob p1Std z))) (p1hfV D.A (Sum.inl z)) < 2 * κ
    rw [p1Mob_std, dist_self]; linarith [h.κpos]
  obtain ⟨N, hN, hNo, hN1⟩ := _root_.mem_nhds_iff.1 h1
  -- the maps which move `e₁` a little
  have hin : Topology.IsInducing (Subtype.val : p1Conf3 → S2 × S2 × S2) :=
    Topology.IsInducing.subtypeVal
  obtain ⟨N', hN'o, rfl⟩ := hin.isOpen_iff.1 hNo
  have h2 : ∀ᶠ q in 𝓝 (pt 1 : S2), (pt 0, q, pt 2) ∈ N' := by
    have hc : Continuous fun q : S2 => ((pt 0, q, pt 2) : S2 × S2 × S2) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (hN'o.mem_nhds hN1)
  have h30 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 0 :=
    isOpen_ne.mem_nhds fun h => absurd (pt_injective h) (by decide)
  have h32 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 2 :=
    isOpen_ne.mem_nhds fun h => absurd (pt_injective h) (by decide)
  have h3 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 0 ∧ q ≠ pt 2 := h30.and h32
  -- a point near `e₁`
  have h4 : ∃ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 1 := by
    have hX : Tendsto (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).symm
        (𝓝[≠] (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1))) (𝓝 (pt 1 : S2)) := by
      have h5 := (p1hk2_symm_smooth (pt 1)).continuous.tendsto
        (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1))
      rw [extChartAt_to_inv] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine hX.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with X hX' h5
    refine hX' ?_
    have h6 := congrArg (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)) h5
    rwa [(extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).right_inv (s2_mem_target _ X)] at h6
  obtain ⟨q, hq1, hqN, hq0, hq2⟩ := (h4.and_eventually (h2.and h3)).exists
  set c := p1hk2Ro q hq0 hq2 with hc
  have e0 : p1Mob c (pt 0) = pt 0 := p1Mob_eval c 0
  have e1 : p1Mob c (pt 1) = q := p1Mob_eval c 1
  have e2 : p1Mob c (pt 2) = pt 2 := p1Mob_eval c 2
  obtain ⟨z, hz⟩ := h.sep0 (p1MobAut c) e2 (Or.inr (by
    change ε < dist (p1Mob c (pt 1)) (pt 1); rw [e1, ← hε]; exact dist_pos.2 hq1))
  exact absurd (hN (show c ∈ _ from hqN) z (mem_univ _)) (not_lt.2 hz)

/-- **In the chart at a twisted centre the derivative of every map at `e₀` and at `e₁` is
injective.** -/
theorem P1hgOK.nondeg (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) (hO : P1hgOK hA δ h0 hmono hD D)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r)
    (hx0 : p1NEta hA δ h0 hmono hD x (Sum.inl (pt 0)) = 0) {q : S2} (hq : P1hgSl q) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hA δ h0 hmono hD (fun y => D.A.c (Sum.inl y)) x) q) := by
  obtain ⟨κ, e, ε, h⟩ := hO
  have hC := p1hf_smooth_inl D.A
  rcases hq with rfl | rfl
  · exact p1hu1_nondeg hA δ h0 hmono hD (pt 0) h.wt hC h.ε_pos
      (fun h => absurd (pt_injective h) (by decide))
      (fun x hx hx0 z hz hv => h.sig (pt 0) (Or.inl rfl) x hx hx0 z hz hv) hx hx0
      (p1hk2_mdiff hA δ h0 hmono hD hG h1 hC x fun h => absurd (pt_injective h) (by decide))
  · exact p1hk1_nondeg hA δ h0 hmono hD h.wt hC h.ε_pos
      (fun x hx z hz hv => h.sig (pt 1) (Or.inr rfl) x hx (p1NEta_spec hA δ h0 hmono hD x).2.2.2
        z hz hv) hx
      (p1hk2_mdiff hA δ h0 hmono hD hG h1 hC x fun h => absurd (pt_injective h) (by decide))

end Chart

/-! ## 4. The two moved points -/

section Moved

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "UU" => p1hk1U hA δ h0 hmono hD

/-- The derivative of `U` at `m(P)` is injective where that of `U ∘ m` at `P` is. -/
lemma p1hu1_inj_comp {U m : S2 → S2} {P : S2} (hU : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (m P))
    (hm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) m P)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (U ∘ m) P)) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (m P)) := by
  rw [mfderiv_comp (I' := 𝓘(ℝ, E2)) P hU hm] at hinj
  set L₁ : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (m P) with hL₁
  set L₂ : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) m P with hL₂
  have hinj' : Injective (L₁.comp L₂) := hinj
  have hs : Surjective (L₁.comp L₂) :=
    LinearMap.surjective_of_injective (f := (L₁.comp L₂).toLinearMap) hinj'
  have h2 : Surjective L₁ := fun w => by
    obtain ⟨u, hu⟩ := hs w
    exact ⟨_, hu⟩
  exact (LinearMap.injective_iff_surjective (f := L₁.toLinearMap)).2 h2

include hG h1 in
/-- **The parameters `v(x) = (σ, τ)` of the domain map on the main sphere are sc-smooth.** -/
theorem p1hu1_moved {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) {x₀ : EU 0}
    {e : p1Conf3} (he2 : p1Mob e (pt 2) = pt 2) {t₀ t₁ : S2}
    (ht0 : UU C x₀ (p1Mob e (pt 0)) = t₀) (ht1 : UU C x₀ (p1Mob e (pt 1)) = t₁)
    (hi0 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UU C x₀) (p1Mob e (pt 0))))
    (hi1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UU C x₀) (p1Mob e (pt 1)))) :
    ∃ (U : Set (EU 0)) (v : EU 0 → ℂ × ℂ), IsOpen U ∧ x₀ ∈ U ∧
      IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U v ∧
      (∀ a y, p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, v x₀)) y = p1Mob e y) ∧
      ∀ x ∈ U, ∀ a,
        UU C x (p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, v x)) (pt 0)) = t₀ ∧
        UU C x (p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, v x)) (pt 1)) = t₁ := by
  have hne : ∀ i : Fin 3, i ≠ 2 → p1Mob e (pt i) ≠ pt 2 := fun i hi h =>
    hi (pt_injective (p1Mob_injective e (h.trans he2.symm)))
  obtain ⟨U₀, w₀, hU₀, hx₀, hs₀, hb₀, hv₀⟩ := p1hk2_moved hA δ h0 hmono hD hG h1 hC
    (hne 0 (by decide)) ht0 hi0
  obtain ⟨U₁, w₁, hU₁, hx₁, hs₁, hb₁, hv₁⟩ := p1hk2_moved hA δ h0 hmono hD hG h1 hC
    (hne 1 (by decide)) ht1 hi1
  have hc₀ : ContinuousOn w₀ U₀ := (hs₀ 0).continuousOn_base
  have hc₁ : ContinuousOn w₁ U₁ := (hs₁ 0).continuousOn_base
  set p₀ : ℂ × ℂ := (w₀ x₀, w₁ x₀) with hp₀
  have hne01 : p₀.1 ≠ p₀.2 := fun h => by
    have h' : w₀ x₀ = w₁ x₀ := h
    have h2 : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [← hb₀, ← hb₁, h']
    exact absurd (pt_injective (p1Mob_injective e h2)) (by decide)
  set s₀ : ℂ := (p₀.1 - p₀.2) / (1 + Complex.I) with hs₀'
  have hs₀0 : s₀ ≠ 0 := div_ne_zero (sub_ne_zero.2 hne01) p1tt_one_add_I
  set O : Set (ℂ × ℂ) := {p | p.1 ≠ p.2} ∩
    (fun p => (p.1 - p.2) / (1 + Complex.I) / s₀) ⁻¹' Complex.slitPlane with hO
  have hOo : IsOpen O := (isOpen_ne_fun continuous_fst continuous_snd).inter
    (Complex.isOpen_slitPlane.preimage
      (((continuous_fst.sub continuous_snd).div_const _).div_const _))
  have hp₀O : p₀ ∈ O := ⟨hne01, by
    change s₀ / s₀ ∈ Complex.slitPlane
    rw [div_self hs₀0]; exact Complex.one_mem_slitPlane⟩
  have hgs : ContDiffOn ℝ ∞ (p1ttSg s₀) O := fun p hp =>
    (p1tt_sg_contDiffAt hp.1 hp.2).contDiffWithinAt
  have hUo : IsOpen (U₀ ∩ U₁) := hU₀.inter hU₁
  have hpc : ContinuousOn (fun x => (w₀ x, w₁ x)) (U₀ ∩ U₁) :=
    (hc₀.mono inter_subset_left).prodMk (hc₁.mono inter_subset_right)
  set U : Set (EU 0) := (U₀ ∩ U₁) ∩ (fun x => (w₀ x, w₁ x)) ⁻¹' O with hU
  have hUo' : IsOpen U := hpc.isOpen_inter_preimage hUo hOo
  have hxU : x₀ ∈ U := ⟨⟨hx₀, hx₁⟩, hp₀O⟩
  have hUd : IsScDomain (E := EU) U := p1nsi_isScDomain hUo'
  have hps : IsScSmooth (F := (ScBanach.const ℂ).prod (ScBanach.const ℂ)) U
      (fun x => (w₀ x, w₁ x)) :=
    (hs₀.of_subset hUd fun x hx => hx.1.1).scPair hUd (hs₁.of_subset hUd fun x hx => hx.1.2)
  have hsm : IsScSmooth (E := (ScBanach.const ℂ).prod (ScBanach.const ℂ))
      (F := ScBanach.const (ℂ × ℂ)) O (p1ttSg s₀) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (p1nsi_isScDomain hOo) hgs
  have hvs := IsScSmooth.comp hUd (p1nsi_isScDomain hOo) hsm hps fun x hx => hx.2
  have hval : ∀ x ∈ U, ∀ a,
      p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, p1ttSg s₀ (w₀ x, w₁ x))) (pt 0) =
        p1ttU (w₀ x) ∧
      p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, p1ttSg s₀ (w₀ x, w₁ x))) (pt 1) =
        p1ttU (w₁ x) := fun x hx a => by
    obtain ⟨k1, k2⟩ := p1tt_sg hs₀0 hx.2.1
    constructor
    · rw [← p1ttU_one, p1tt_cf_U]; exact congrArg p1ttU k1
    · rw [← p1ttU_negI, p1tt_cf_U]; exact congrArg p1ttU k2
  refine ⟨U, fun x => p1ttSg s₀ (w₀ x, w₁ x), hUo', hxU, hvs, fun a y => ?_, fun x hx a => ?_⟩
  · obtain ⟨k1, k2⟩ := hval x₀ hxU a
    refine congrFun (p1tt_mob_ext (fun i => ?_)) y
    fin_cases i
    · exact k1.trans hb₀
    · exact k2.trans hb₁
    · exact (p1tt_cf_pt2 _).trans he2.symm
  · obtain ⟨k1, k2⟩ := hval x hx a
    rw [k1, k2]
    exact ⟨hv₀ x hx.1.1, hv₁ x hx.1.2⟩

end Moved

end GWMemoir
