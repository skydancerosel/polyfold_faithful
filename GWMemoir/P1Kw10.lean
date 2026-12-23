import GWMemoir.P1Kw9
import GWMemoir.P1Hn8
import GWMemoir.P1BunX19

/-!
# The memoir's hat glueing and the glueing of the bundle family of `W`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Definition 3.9 and §4.4.

* `P1kwHat ψ a u ξ Ξ`: `Ξ = ⊕̂_a ξ` is the memoir's glued form along `⊕_a u`: on the vector `∂_s` of
  the neck, in the chart `ψ`, it is `b_a ξ⁺ ∂_s + (1 - b_a) ξ⁻ ∂_s`; `P1kwHat.exists_hat`,
  `P1kwHat.uniq`: it exists and is unique;
* `P1kwTwG`: the relation `GWMemoir.P1kwTwAt` between the glued pair `⊕_a (W, Φ)` in the chart at `e₂`
  and a form on the glued sphere, on both sides of the neck;
* **`p1kw_glue`**: the relation for `a = 0` between `Φ` and `ξ` gives the relation between the two
  glued forms for `a ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open GWMemoir.Neck (glLength glTwist stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The glued map in the chart `ψ` -/

section Gl

variable {ψ : OpenPartialHomeomorph S2 E2} {a : ℂ} {u : twoSpheres.S → S2} {y : S2}

lemma p1kwGl_one (h : zyB a y = 1) : p1kjGl ψ stdCutoff a u y = u (Sum.inl y) :=
  if_pos (p1hn8_side.2 h)

lemma p1kw_B_eq (h : zyB a y ≠ 1) : p1kjB stdCutoff a y = zyB a y := by
  have hn : y ≠ -pt 2 := fun hn => h (by rw [hn]; exact t4kG_neg _)
  exact (t4kG_of hn).symm

lemma p1kw_I_eq (ha : a ∈ t4kΛ) (y : S2) : p1ng1Inv (nodeSa_c a) y = t4kI a y := by
  rw [p1bx19_I ha y, sdnl_cZ_eq ha.1]

lemma p1kwGl_zero (ha : a ∈ t4kΛ) (h : zyB a y = 0) :
    p1kjGl ψ stdCutoff a u y = u (Sum.inr (t4kI a y)) := by
  have h1 : zyB a y ≠ 1 := by rw [h]; exact zero_ne_one
  rw [p1kjGl, if_neg (fun k => h1 (p1hn8_side.1 k)), if_pos ((p1kw_B_eq h1).trans h), p1kw_I_eq ha]

lemma p1kwGl_mid (ha : a ∈ t4kΛ) (h0 : zyB a y ≠ 0) (h1 : zyB a y ≠ 1) :
    p1kjGl ψ stdCutoff a u y = ψ.symm (zyB a y • ψ (u (Sum.inl y)) +
      (1 - zyB a y) • ψ (u (Sum.inr (t4kI a y)))) := by
  have e := p1kw_B_eq h1
  rw [p1kjGl, if_neg (fun k => h1 (p1hn8_side.1 k)), if_neg (by rw [e]; exact h0), p1kw_I_eq ha, e]

lemma p1kw_B_mem (a : ℂ) (y : S2) : zyB a y ∈ Icc (0 : ℝ) 1 := by
  by_cases hn : y = -pt 2
  · rw [hn, show zyB a (-pt 2) = 1 from t4kG_neg _]; exact ⟨zero_le_one, le_rfl⟩
  · by_cases h : nodeU_chart y = 0
    · have h2 : y = pt 2 := (nodeSa_chi_eq_zero_iff hn).1 h
      rw [h2, show zyB a (pt 2) = 0 from t4kG_pt2 _]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨p, rfl, -⟩ := p1bz11_exists_PS hn h
      have e := zyB_PS a (p.1 - 1) p.2
      rw [show ((p.1 - 1 + 1, p.2) : ℝ × ℝ) = p from Prod.ext (by ring) rfl] at e
      rw [e]; exact isCutoff_stdCutoff.mem _

/-- **The middle of a long neck** lies far from both ends. -/
lemma p1kw_mid {S : ℝ} (hR : 2 * S + 8 ≤ glLength a) (h0 : zyB a y ≠ 0) (h1 : zyB a y ≠ 1) :
    ∃ p : ℝ × ℝ, zyPS p = y ∧ S + 2 ≤ p.1 ∧ p.1 ≤ glLength a - S := by
  have hn : y ≠ -pt 2 := fun hn => h1 (by rw [hn]; exact t4kG_neg _)
  have hc : nodeU_chart y ≠ 0 := fun h => h0 (by
    rw [(nodeSa_chi_eq_zero_iff hn).1 h]; exact t4kG_pt2 _)
  obtain ⟨p, rfl, -⟩ := p1bz11_exists_PS hn hc
  have e := zyB_PS a (p.1 - 1) p.2
  rw [show ((p.1 - 1 + 1, p.2) : ℝ × ℝ) = p from Prod.ext (by ring) rfl] at e
  refine ⟨p, rfl, ?_, ?_⟩
  · by_contra h
    refine h1 (e.trans (isCutoff_stdCutoff.one_of_le _ ?_))
    linarith
  · by_contra h
    refine h0 (e.trans ?_)
    have k := isCutoff_stdCutoff.symm (p.1 - 1 - glLength a / 2)
    rw [isCutoff_stdCutoff.one_of_le _ (by linarith)] at k
    change stdCutoff (p.1 - 1 - glLength a / 2) = 0
    linarith

end Gl

/-! ## 2. The hat glueing -/

/-- The derivative of the chart `ψ` at `q`. -/
def p1kwDp (ψ : OpenPartialHomeomorph S2 E2) (q : S2) : E2 →L[ℝ] E2 := mfderiv 𝐈 𝐈 ψ q

/-- **The memoir's hat glueing** `Ξ = ⊕̂_a ξ` of a form `ξ` along `u`, in the chart `ψ` at the nodal
value: `Ξ` is anti-linear along `⊕_a u`; it is `ξ⁺` where `b_a = 1`, `ξ⁻` where `b_a = 0`, and on the
vector `∂_s` of the neck its reading in `ψ` is `b_a ξ⁺ ∂_s + (1 - b_a) ξ⁻ ∂_s`. -/
structure P1kwHat (ψ : OpenPartialHomeomorph S2 E2) (a : ℂ) (u : twoSpheres.S → S2)
    (ξ : Form E2 twoSpheres) (Ξ : Form E2 sphere3) : Prop where
  anti : ∀ y : S2, Ξ y ∈ sphere3.antiLinearForms jStd (p1kjGl ψ stdCutoff a u y) y
  one : ∀ y : S2, zyB a y = 1 → Ξ y = ξ (Sum.inl y)
  zero : ∀ y : S2, zyB a y = 0 → Ξ y = zwPull (t4kI a) (zwSide Sum.inr ξ) y
  mid : ∀ p : ℝ × ℝ, zyB a (zyPS p) ≠ 0 → zyB a (zyPS p) ≠ 1 →
    p1kwDp ψ (p1kjGl ψ stdCutoff a u (zyPS p)) (Ξ (zyPS p) (zyDS p)) =
      zyB a (zyPS p) • p1kwDp ψ (u (Sum.inl (zyPS p))) (ξ (Sum.inl (zyPS p)) (zyDS p)) +
      (1 - zyB a (zyPS p)) • p1kwDp ψ (u (Sum.inr (t4kI a (zyPS p))))
        (zwPull (t4kI a) (zwSide Sum.inr ξ) (zyPS p) (zyDS p))

/-- **The data near the node**: the twist `T` is the constant `c₀` and `u` lies in a convex part of
the chart `ψ` at height above `S`. -/
structure P1kwNb (T : P1hdTw twoSpheres) (ψ : OpenPartialHomeomorph S2 E2) (S : ℝ) (c₀ : p1Conf3)
    (r : ℝ) (u : twoSpheres.S → S2) : Prop where
  hS : 1 ≤ S
  atlas : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2
  tw : ∀ z : S2, p1nnHs S < p1nsHt z → T.c (Sum.inl z) = c₀ ∧ T.c (Sum.inr z) = c₀
  ball : Metric.ball (0 : E2) r ⊆ ψ.target
  src : ∀ z : S2, p1nnHs S < p1nsHt z → (u (Sum.inl z) ∈ ψ.source ∧ ψ (u (Sum.inl z)) ∈ Metric.ball (0 : E2) r) ∧
    u (Sum.inr z) ∈ ψ.source ∧ ψ (u (Sum.inr z)) ∈ Metric.ball (0 : E2) r

section Hat

variable {T : P1hdTw twoSpheres} {ψ : OpenPartialHomeomorph S2 E2} {S : ℝ} {c₀ : p1Conf3} {r : ℝ}
  {u : twoSpheres.S → S2} (H : P1kwNb T ψ S c₀ r u) {a : ℂ} (ha : a ∈ t4kΛ)
  (hR : 2 * S + 8 ≤ glLength a)

include H ha hR in
/-- The points of the middle of the neck. -/
lemma P1kwNb.mid {y : S2} (h0 : zyB a y ≠ 0) (h1 : zyB a y ≠ 1) :
    ∃ p : ℝ × ℝ, zyPS p = y ∧ S + 2 ≤ p.1 ∧ p.1 ≤ glLength a - S ∧ p1nnHs S < p1nsHt y ∧
      p1nnHs S < p1nsHt (t4kI a y) ∧ p1kjGl ψ stdCutoff a u y ∈ ψ.source := by
  obtain ⟨p, rfl, h2, h3⟩ := p1kw_mid hR h0 h1
  have h4 : p1nnHs S < p1nsHt (zyPS p) := by
    rw [p1bx17_ht_PS]; exact p1nnHs_strictMono (by linarith)
  have h5 : p1nnHs S < p1nsHt (t4kI a (zyPS p)) := by
    rw [zyI_PS ha, p1bx17_ht_PS]; exact p1nnHs_strictMono (by simp only; linarith)
  refine ⟨p, rfl, h2, h3, h4, h5, ?_⟩
  rw [p1kwGl_mid ha h0 h1]
  refine ψ.map_target (H.ball ((convex_ball (0 : E2) r) (H.src _ h4).1.2 (H.src _ h5).2.2
    (p1kw_B_mem a _).1 (by linarith [(p1kw_B_mem a (zyPS p)).2]) (by ring)))

lemma p1kw_pull_anti {q : S2} {ζ : Form E2 sphere3} {y : S2}
    (h : ζ (t4kI a y) ∈ sphere3.antiLinearForms jStd q (t4kI a y)) :
    zwPull (t4kI a) ζ y ∈ sphere3.antiLinearForms jStd q y := by
  refine p1kw_anti_iff.2 fun v => (p1kw_anti_iff.1 h _).trans ?_
  exact congrArg (fun x : E2 => -(ζ (t4kI a y) x))
    (congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bx17_I_holo a y)).symm

include H ha hR in
/-- **Existence of the hat glueing.** -/
theorem P1kwNb.exists_hat {ξ : Form E2 twoSpheres}
    (h₁ : ∀ y : S2, ξ (Sum.inl y) ∈ sphere3.antiLinearForms jStd (u (Sum.inl y)) y)
    (h₂ : ∀ y : S2, ξ (Sum.inr y) ∈ sphere3.antiLinearForms jStd (u (Sum.inr y)) y) :
    ∃ Ξ, P1kwHat ψ a u ξ Ξ := by
  have key : ∀ y : S2, ∃ L : E2 →L[ℝ] E2,
      L ∈ sphere3.antiLinearForms jStd (p1kjGl ψ stdCutoff a u y) y ∧
      (zyB a y = 1 → L = ξ (Sum.inl y)) ∧
      (zyB a y = 0 → L = zwPull (t4kI a) (zwSide Sum.inr ξ) y) ∧
      ∀ p, zyPS p = y → zyB a y ≠ 0 → zyB a y ≠ 1 →
        p1kwDp ψ (p1kjGl ψ stdCutoff a u y) (L (zyDS p)) =
        zyB a y • p1kwDp ψ (u (Sum.inl y)) (ξ (Sum.inl y) (zyDS p)) +
        (1 - zyB a y) • p1kwDp ψ (u (Sum.inr (t4kI a y)))
          (zwPull (t4kI a) (zwSide Sum.inr ξ) y (zyDS p)) := fun y => by
    by_cases h1 : zyB a y = 1
    · exact ⟨ξ (Sum.inl y), by rw [p1kwGl_one h1]; exact h₁ y, fun _ => rfl,
        fun h => absurd (h1.symm.trans h) one_ne_zero, fun _ _ _ h => absurd h1 h⟩
    by_cases h0 : zyB a y = 0
    · refine ⟨zwPull (t4kI a) (zwSide Sum.inr ξ) y, ?_, fun h => absurd h h1, fun _ => rfl,
        fun _ _ h => absurd h0 h⟩
      rw [p1kwGl_zero ha h0]
      exact p1kw_pull_anti (h₂ _)
    obtain ⟨p, rfl, -, -, -, -, hs⟩ := H.mid ha hR h0 h1
    have hu : IsUnit (p1kwDp ψ (p1kjGl ψ stdCutoff a u (zyPS p))) :=
      p1nsi_isUnit (p1kj_atlas_inj H.atlas hs)
    obtain ⟨L, l1, l2⟩ := p1kw_exists_anti (p1kjGl ψ stdCutoff a u (zyPS p)) (zyPS p)
      (p1kw_DS_ne p) ((Ring.inverse (p1kwDp ψ (p1kjGl ψ stdCutoff a u (zyPS p))) : E2 →L[ℝ] E2) (zyB a (zyPS p) • p1kwDp ψ (u (Sum.inl (zyPS p)))
          (ξ (Sum.inl (zyPS p)) (zyDS p)) +
        (1 - zyB a (zyPS p)) • p1kwDp ψ (u (Sum.inr (t4kI a (zyPS p))))
          (zwPull (t4kI a) (zwSide Sum.inr ξ) (zyPS p) (zyDS p))))
    refine ⟨L, l1, fun h => absurd h h1, fun h => absurd h h0, fun p' hp' _ _ => ?_⟩
    rw [(p1kw_PS_inj hp').2, l2]
    exact congrArg (fun T : E2 →L[ℝ] E2 => T _) (Ring.mul_inverse_cancel _ hu)
  choose Ξ k1 k2 k3 k4 using key
  exact ⟨Ξ, ⟨k1, k2, k3, fun p => k4 _ p rfl⟩⟩

end Hat

/-! ## 3. The glued relation -/

/-- **The relation between the pair `(W, Φ)` glued with `a` and a form on the glued sphere**, on the
first and on the second sphere; for `a = 0` these are two forms. -/
structure P1kwTwG (S : ℝ) (N : E2 → E2 →L[ℝ] E2) (T : P1hdTw twoSpheres) (a : ℂ)
    (W : twoSpheres.S → S2) (Φ : Form E2 twoSpheres) (ΞP ΞM : Form E2 sphere3) : Prop where
  P : ∀ z ∈ p1bxWp a, P1kwTwAt S N (T.c (Sum.inl z)) z (p1bucPm a W z) (p1bucPf a W Φ z) (ΞP z)
  M : ∀ w ∈ p1bxWm a, P1kwTwAt S N (T.c (Sum.inr w)) w (p1bucMm a W w) (p1bucMf a W Φ w) (ΞM w)
  conj : a ≠ 0 → ΞM = zwPull (t4kI a) ΞP

/-- The reading in `ψ` where `ρ = 1`. -/
lemma P1kwTwAt.psi {S : ℝ} {c : p1Conf3} {q : S2} {Q Ξ : E2 →L[ℝ] E2}
    {ψ : OpenPartialHomeomorph S2 E2} (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) {x₀ : E2}
    {p : ℝ × ℝ} (h : P1kwTwAt S (p1kwNn ψ c x₀) c (zyPS p) q Q Ξ) (hp : S + 2 ≤ p.1)
    (hq : q ∈ (φp).source) (hs : p1Mob c q ∈ ψ.source) :
    p1kwDp ψ (p1Mob c q) (Ξ (zyDS p)) =
      fderiv ℝ (p1kwg ψ c) x₀ (p1bxTo q (Q (zyDS p))) := by
  have e1 : p1bxTh (S + 1) (zyPS p) = 1 :=
    p1bxTh_one (by rw [p1bx17_ht_PS]; exact p1nnHs_mono (by linarith))
  rw [h.rd p rfl (by linarith), e1, p1kwAr_one]
  exact p1kwNn_core hψ hq hs _

section Glue

variable {T : P1hdTw twoSpheres} {ψ : OpenPartialHomeomorph S2 E2} {S : ℝ} {c₀ : p1Conf3} {r : ℝ}
  {u : twoSpheres.S → S2} (H : P1kwNb T ψ S c₀ r u) {a : ℂ} (ha : a ∈ t4kΛ)
  (hR : 2 * S + 8 ≤ glLength a) {x₀ : E2} {W₀ W₁ : twoSpheres.S → S2} {Φ₀ Φ₁ ξ : Form E2 twoSpheres}
  {Ξ : Form E2 sphere3}

include ha in
/-- The reading of `⊕_a (W₁, Φ₁)` in the chart at `e₂`. -/
lemma p1kw_To_Pf {y : S2} (h1 : zyB a y ≠ 1) (v : E2) :
    p1bxTo (p1bucPm a W₁ y) (p1bucPf a W₁ Φ₁ y v) =
      zyB a y • p1bxTo (W₁ (Sum.inl y)) (Φ₁ (Sum.inl y) v) +
      (1 - zyB a y) • p1bxTo (W₁ (Sum.inr (t4kI a y))) (Φ₁ (Sum.inr (t4kI a y))
        ((mfderiv 𝐈 𝐈 (t4kI a) y : E2 →L[ℝ] E2) v)) := by
  rw [p1buc6_ne ha.1 h1, p1buc6_Pm1 ha.1]
  exact congrArg (fun T : E2 →L[ℝ] E2 => T _) (p1bxTo_Fr (p1buc6_gl_src ha h1))

/-- An anti-linear map in the chart at `e₂`. -/
lemma p1kw_at_of_To {q z : S2} (hq : q ∈ (φp).source) {L : E2 →L[ℝ] E2}
    (h : ∀ v : E2, p1ncJ0 (p1bxTo q (L v)) = -(p1bxTo q (L (jStdMap z v)))) :
    L ∈ sphere3.antiLinearForms jStd q z := p1kw_anti_iff.2 fun v => by
  have hF := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bxFr_To hq)
  have e := p1bx13_tcc_J hq (p1bxTo q (L v))
  rw [h v] at e
  have e1 : p1bxFr q (p1bxTo q (L v)) = L v := hF _
  have e2 : p1bxFr q (p1bxTo q (L (jStdMap z v))) = L (jStdMap z v) := hF _
  change jStdMap q (p1bxFr q (p1bxTo q (L v))) = p1bxFr q (-(p1bxTo q (L (jStdMap z v)))) at e
  rwa [map_neg, e1, e2] at e

lemma p1kw_mob_inj (c : p1Conf3) {q q' : S2} (h : p1Mob c q = p1Mob c q') : q = q' := by
  rw [← p1MobInv_p1Mob c q, h, p1MobInv_p1Mob]

include H ha hR in
/-- **The glueing of the relation**: if `ξ` and `Φ₀` are related along `u = M_T W₀`, and `(W₁, Φ₁)` is
a pair with `⊕_a u = M_T (⊕_a W₁)` and the forms of `Φ₀`, then the hat glueing of `ξ` in the chart `ψ`
is related to the glueing of `(W₁, Φ₁)` in the chart at `e₂`. -/
theorem p1kw_glue (hu₁ : ∀ z : S2, u (Sum.inl z) = p1Mob (T.c (Sum.inl z)) (W₀ (Sum.inl z)))
    (hu₂ : ∀ z : S2, u (Sum.inr z) = p1Mob (T.c (Sum.inr z)) (W₀ (Sum.inr z)))
    (t₁ : ∀ z : S2, P1kwTwAt S (p1kwNn ψ c₀ x₀) (T.c (Sum.inl z)) z (W₀ (Sum.inl z))
      (Φ₀ (Sum.inl z)) (ξ (Sum.inl z)))
    (t₂ : ∀ z : S2, P1kwTwAt S (p1kwNn ψ c₀ x₀) (T.c (Sum.inr z)) z (W₀ (Sum.inr z))
      (Φ₀ (Sum.inr z)) (ξ (Sum.inr z)))
    (hs₁ : ∀ z : S2, p1nnHs S < p1nsHt z → W₀ (Sum.inl z) ∈ (φp).source)
    (hs₂ : ∀ z : S2, p1nnHs S < p1nsHt z → W₀ (Sum.inr z) ∈ (φp).source)
    (hs₃ : ∀ z : S2, W₁ (Sum.inr z) ∈ (φp).source)
    (hg₁ : ∀ y ∈ p1bxWp a, p1kjGl ψ stdCutoff a u y = p1Mob (T.c (Sum.inl y)) (p1bucPm a W₁ y))
    (hg₂ : ∀ w ∈ p1bxWm a,
      p1kjGl ψ stdCutoff a u (t4kI a w) = p1Mob (T.c (Sum.inr w)) (p1bucMm a W₁ w))
    (hΦ₁ : ∀ y : S2, W₁ (Sum.inl y) = W₀ (Sum.inl y) → Φ₁ (Sum.inl y) = Φ₀ (Sum.inl y))
    (hΦ₂ : ∀ y : S2, W₁ (Sum.inr y) = W₀ (Sum.inr y) → Φ₁ (Sum.inr y) = Φ₀ (Sum.inr y))
    (hT₁ : ∀ y : S2, p1nnHs S < p1nsHt y → ∀ v, p1bxTo (W₁ (Sum.inl y)) (Φ₁ (Sum.inl y) v) =
      p1bxTo (W₀ (Sum.inl y)) (Φ₀ (Sum.inl y) v))
    (hT₂ : ∀ y : S2, p1nnHs S < p1nsHt y → ∀ v, p1bxTo (W₁ (Sum.inr y)) (Φ₁ (Sum.inr y) v) =
      p1bxTo (W₀ (Sum.inr y)) (Φ₀ (Sum.inr y) v))
    (hΞ : P1kwHat ψ a u ξ Ξ) :
    P1kwTwG S (p1kwNn ψ c₀ x₀) T a W₁ Φ₁ Ξ (zwPull (t4kI a) Ξ) := by
  set N := p1kwNn ψ c₀ x₀ with hN
  -- the middle of the neck
  have mid : ∀ p : ℝ × ℝ, S + 2 ≤ p.1 → p.1 ≤ glLength a - S → p1nnHs S < p1nsHt (zyPS p) →
      p1nnHs S < p1nsHt (t4kI a (zyPS p)) → p1kjGl ψ stdCutoff a u (zyPS p) ∈ ψ.source →
      zyB a (zyPS p) ≠ 0 → zyB a (zyPS p) ≠ 1 →
      P1kwTwAt S N c₀ (zyPS p) (p1bucPm a W₁ (zyPS p)) (p1bucPf a W₁ Φ₁ (zyPS p)) (Ξ (zyPS p)) := by
    intro p l1 l2 l3 l4 hs h0 h1
    have ec := (H.tw _ l3).1
    have ec' := (H.tw _ l4).2
    have eg := hg₁ (zyPS p) (Or.inr h0)
    rw [ec] at eg
    have hq : p1bucPm a W₁ (zyPS p) ∈ (φp).source := by
      rw [p1buc6_Pm1 ha.1]; exact p1buc6_gl_src ha h1
    have ti₁ := t₁ (zyPS p)
    have ti₂ := t₂ (t4kI a (zyPS p))
    rw [ec] at ti₁
    rw [ec'] at ti₂
    have hTo : ∀ v, p1bxTo (p1bucPm a W₁ (zyPS p)) (p1bucPf a W₁ Φ₁ (zyPS p) v) =
      zyB a (zyPS p) • p1bxTo (W₀ (Sum.inl (zyPS p))) (Φ₀ (Sum.inl (zyPS p)) v) +
      (1 - zyB a (zyPS p)) • p1bxTo (W₀ (Sum.inr (t4kI a (zyPS p))))
        (Φ₀ (Sum.inr (t4kI a (zyPS p))) ((mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) v)) :=
      fun v => (p1kw_To_Pf ha h1 v).trans (congrArg₂ (· + ·)
        (congrArg (zyB a (zyPS p) • ·) (hT₁ _ l3 v))
        (congrArg ((1 - zyB a (zyPS p)) • ·) (hT₂ _ l4 _)))
    have r1 : p1bxTh S (zyPS p) = 1 :=
      p1bxTh_one (by rw [p1bx17_ht_PS]; exact p1nnHs_mono (by linarith))
    have r2 : p1bxTh (S + 1) (zyPS p) = 1 :=
      p1bxTh_one (by rw [p1bx17_ht_PS]; exact p1nnHs_mono (by linarith))
    refine ⟨p1kw_at_of_To hq fun v => ?_, ?_, fun k => absurd k (not_or.2 ⟨not_not.2 r1,
      zyPS_ne_pt2 p⟩), fun p' hp' _ => ?_⟩
    · have k1 := p1kw_To_at (ζ := zwSide Sum.inl Φ₀) (hs₁ _ l3) ti₁.antiQ v
      have k2 := p1kw_To_at (ζ := zwSide Sum.inr Φ₀) (hs₂ _ l4) ti₂.antiQ
        ((mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) v)
      have k3 : (mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) (jStdMap (zyPS p) v) =
        jStdMap (t4kI a (zyPS p)) ((mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) v) :=
        congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bx17_I_holo a (zyPS p))
      rw [hTo, hTo, map_add, map_smul, map_smul, k3]
      rw [show p1ncJ0 (p1bxTo (W₀ (Sum.inl (zyPS p))) (Φ₀ (Sum.inl (zyPS p)) v)) = _ from k1,
        show p1ncJ0 (p1bxTo (W₀ (Sum.inr (t4kI a (zyPS p)))) (Φ₀ (Sum.inr (t4kI a (zyPS p)))
          ((mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) v))) = _ from k2, smul_neg, smul_neg,
        neg_add]
      rfl
    · rw [← eg]; exact hΞ.anti _
    · have hs' : p1Mob c₀ (p1bucPm a W₁ (zyPS p)) ∈ ψ.source := by rw [← eg]; exact hs
      have e0 : zyDS p' = zyDS p := (p1kw_PS_inj hp').2
      refine p1kj_atlas_inj H.atlas hs' ?_
      rw [r2, p1kwAr_one, e0]
      refine Eq.trans ?_ (p1kwNn_core H.atlas hq hs' _).symm
      rw [hTo, map_add, map_smul, map_smul]
      have k := hΞ.mid p h0 h1
      rw [eg] at k
      refine k.trans ?_
      have g1 : p1kwDp ψ (u (Sum.inl (zyPS p))) (ξ (Sum.inl (zyPS p)) (zyDS p)) =
          fderiv ℝ (p1kwg ψ c₀) x₀ (p1bxTo (W₀ (Sum.inl (zyPS p)))
            (Φ₀ (Sum.inl (zyPS p)) (zyDS p))) := by
        have := (H.src _ l3).1.1
        rw [hu₁, ec] at this ⊢
        exact ti₁.psi H.atlas l1 (hs₁ _ l3) this
      have g2 : p1kwDp ψ (u (Sum.inr (t4kI a (zyPS p))))
          (zwPull (t4kI a) (zwSide Sum.inr ξ) (zyPS p) (zyDS p)) =
          fderiv ℝ (p1kwg ψ c₀) x₀ (p1bxTo (W₀ (Sum.inr (t4kI a (zyPS p))))
            (Φ₀ (Sum.inr (t4kI a (zyPS p)))
              ((mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) (zyDS p)))) := by
        have h3 := (H.src _ l4).2.1
        rw [hu₂, ec'] at h3 ⊢
        change p1kwDp ψ _ (ξ (Sum.inr (t4kI a (zyPS p)))
          ((mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) (zyDS p))) = _
        have e1 : (mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) (zyDS p) =
          -zyDS (glLength a + 2 - p.1, glTwist a - p.2) := zyDI_PS ha p
        rw [e1]
        simp only [map_neg]
        refine congrArg Neg.neg ?_
        have hsr := hs₂ _ l4
        rw [zyI_PS ha p] at ti₂ h3 hsr ⊢
        exact ti₂.psi H.atlas (by simp only; linarith) hsr h3
      rw [g1, g2]
  refine ⟨fun y hy => ?_, fun w hw => ?_, fun _ => rfl⟩
  · have h0 : zyB a y ≠ 0 := hy.resolve_left ha.1
    by_cases h1 : zyB a y = 1
    · have e1 := hg₁ y hy
      have e2 := p1buc6_mfar (W := W₁) (Or.inr h1 : a = 0 ∨ zyB a y = 1)
      rw [p1kwGl_one h1, hu₁, e2] at e1
      have e3 := p1kw_mob_inj _ e1
      rw [e2, p1buc6_far (Or.inr h1), hΦ₁ y e3.symm, hΞ.one y h1, ← e3]
      exact t₁ y
    · obtain ⟨p, rfl, l1, l2, l3, l4, hs⟩ := H.mid ha hR h0 h1
      rw [(H.tw _ l3).1]
      exact mid p l1 l2 l3 l4 hs h0 h1
  · have h1 : zyB a (t4kI a w) ≠ 1 := hw.resolve_left ha.1
    by_cases h0 : zyB a (t4kI a w) = 0
    · have e1 := hg₂ w hw
      have e2 := p1buc6_mfar' (W := W₁) ha.2 (hs₃ w) (Or.inr h0)
      rw [p1kwGl_zero ha h0, t4kI_invol ha, hu₂, e2] at e1
      have e3 := p1kw_mob_inj _ e1
      have e4 : zwPull (t4kI a) Ξ w = ξ (Sum.inr w) := by
        have k := hΞ.zero _ h0
        refine Eq.trans ?_ (congrFun (zwPull_I_I ha (zwSide Sum.inr ξ)) w)
        exact congrArg (fun T : E2 →L[ℝ] E2 =>
          T.comp (mfderiv 𝐈 𝐈 (t4kI a) w : E2 →L[ℝ] E2)) k
      rw [e2, p1buc6_far' ha.2 (hs₃ w) (Or.inr h0), hΦ₂ w e3.symm, e4, ← e3]
      exact t₂ w
    · obtain ⟨p, hp, l1, l2, l3, l4, hs⟩ := H.mid ha hR h0 h1
      have hw' : w = zyPS (glLength a + 2 - p.1, glTwist a - p.2) := by
        rw [← zyI_PS ha p, hp, t4kI_invol ha]
      have l5 : p1nnHs S < p1nsHt w := by rwa [t4kI_invol ha] at l4
      rw [(H.tw _ l5).2, p1buc6_Mm1 ha.1, p1buc6_Mf1 ha.1]
      have k := mid p l1 l2 (by rw [hp]; exact l3) (by rw [hp]; exact l4) (by rw [hp]; exact hs)
        (by rw [hp]; exact h0) (by rw [hp]; exact h1)
      rw [hp, p1buc6_Pm1 ha.1] at k
      have key : ∀ w' : S2, w = w' → P1kwTwAt S N c₀ w' (p1NGl stdCutoff a W₁ (t4kI a w))
          (zwPull (t4kI a) (p1bucPf a W₁ Φ₁) w') (zwPull (t4kI a) Ξ w') := by
        rintro w' rfl
        rw [hw'] at k ⊢
        exact k.flip ha (by simp only; linarith) (by simp only; linarith)
      exact key w rfl

end Glue

end GWMemoir
