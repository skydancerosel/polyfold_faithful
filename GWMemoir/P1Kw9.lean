import GWMemoir.P1Kw8
import GWMemoir.P1Kj9

/-!
# The memoir's forms near the node, at one point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (the hat glueing) and
Definition 3.9.

The memoir's forms are glued in a chart `ψ` at the nodal value, on the vector `∂_s`.  The forms of the
bundle family of `W` are glued in the chart at `e₂`, after a Möbius transformation `M_c` of the
target.  Here the two are compared at one point `z` of a neck.

* `p1kw_exists_anti`, `p1kw_anti_eq`: an anti-linear map is determined by its value at one vector,
  which can be prescribed;
* `p1kwNn ψ c x₀ x = Dg(x)⁻¹ Dg(x₀)` for `g = ψ M_c φ⁻¹`; `p1kwAr N ρ x = 1 + ρ (N(x) - 1)`;
  `p1kwNn_core`: `Dψ dM_c φ⁻¹_* N(x) = Dg(x₀)`;
* `P1kwTwAt`: the relation between a form `Q` along `q` and a form `Ξ` along `M_c q`: `Ξ = dM_c Q` away
  from the node, and with the factor `N` near the node; existence and uniqueness in both directions,
  the two sides of a neck;
* **`P1kwTwAt.direct`**, **`P1kwTwAt.reverse`**: the composition with a trivialisation `Γ`;
* `p1kw_exists_f`, `p1kw_exists_f'`: the coefficients near the node are smooth functions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open GWMemoir.Neck (glLength glTwist)

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Anti-linear maps -/

section Anti

lemma p1kw_anti_iff {q z : S2} {L : E2 →L[ℝ] E2} : L ∈ sphere3.antiLinearForms jStd q z ↔
    ∀ v : E2, jStdMap q (L v) = -(L (jStdMap z v)) := NodalSurface.mem_antiLinearForms _ _

/-- **An anti-linear map with a given value at `d ≠ 0`.** -/
lemma p1kw_exists_anti (q z : S2) {d : E2} (hd : d ≠ 0) (v : E2) :
    ∃ ϖ ∈ sphere3.antiLinearForms jStd q z, ϖ d = v := by
  have hz : ∀ w : E2, jStdMap z (jStdMap z w) = -w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (jStdMap_sq z)
  have hq : ∀ w : E2, jStdMap q (jStdMap q w) = -w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (jStdMap_sq q)
  let B : (ℝ × ℝ) →ₗ[ℝ] E2 :=
    { toFun := fun r => r.1 • d + r.2 • jStdMap z d
      map_add' := fun r r' => by simp only [Prod.fst_add, Prod.snd_add]; module
      map_smul' := fun c r => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module }
  have hB : ∀ r, B r = r.1 • d + r.2 • jStdMap z d := fun _ => rfl
  have hi : Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    rw [hB] at hr
    have h2 := congrArg (jStdMap z) hr
    rw [map_add, map_smul, map_smul, hz, map_zero] at h2
    have h3 : (r.1 ^ 2 + r.2 ^ 2) • d = 0 := by
      have e : (r.1 ^ 2 + r.2 ^ 2) • d = r.1 • (r.1 • d + r.2 • jStdMap z d) -
          r.2 • (r.1 • jStdMap z d + r.2 • -d) := by module
      rw [e, hr, h2, smul_zero, smul_zero, sub_zero]
    have h4 := (smul_eq_zero.1 h3).resolve_right hd
    exact Prod.ext (by nlinarith [sq_nonneg r.1, sq_nonneg r.2] : r.1 = 0)
      (by nlinarith [sq_nonneg r.1, sq_nonneg r.2] : r.2 = 0)
  let e := LinearEquiv.ofInjectiveOfFinrankEq B hi (by simp)
  let ϖ : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
    (((LinearMap.fst ℝ ℝ ℝ).smulRight v - (LinearMap.snd ℝ ℝ ℝ).smulRight (jStdMap q v)).comp
      (e.symm : E2 →ₗ[ℝ] ℝ × ℝ))
  have hϖ : ∀ r : ℝ × ℝ, ϖ (r.1 • d + r.2 • jStdMap z d) = r.1 • v - r.2 • jStdMap q v :=
    fun r => by
      have h : e.symm (B r) = r := e.symm_apply_apply r
      change (e.symm (B r)).1 • v - (e.symm (B r)).2 • jStdMap q v = _
      rw [h]
  refine ⟨ϖ, p1kw_anti_iff.2 fun x => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r, B r = x := ⟨e.symm x, e.apply_symm_apply x⟩
    rw [hB]
    have e1 : jStdMap z (r.1 • d + r.2 • jStdMap z d) = (-r.2) • d + r.1 • jStdMap z d := by
      rw [map_add, map_smul, map_smul, hz]; module
    rw [e1, hϖ r, hϖ (-r.2, r.1), map_sub, map_smul, map_smul, hq]
    simp only
    module
  · have h := hϖ (1, 0)
    simpa using h

/-- **An anti-linear map is determined by its value at `d ≠ 0`.** -/
lemma p1kw_anti_eq {q z : S2} {ϖ ϖ' : E2 →L[ℝ] E2} (h : ϖ ∈ sphere3.antiLinearForms jStd q z)
    (h' : ϖ' ∈ sphere3.antiLinearForms jStd q z) {d : E2} (hd : d ≠ 0) (e : ϖ d = ϖ' d) :
    ϖ = ϖ' :=
  sub_eq_zero.1 (nodeFib_form_eq_zero jStd (Submodule.sub_mem _ h h') hd
    (by rw [sub_apply, e, sub_self]))

lemma p1kw_DS_ne (p : ℝ × ℝ) : zyDS p ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : E2)
  obtain ⟨ν, -, -, h3, -⟩ := p1bx9_exists_form (fun _ => v) ∅ 0 (fun z hz => hz.elim)
  have h4 := h3 p (notMem_empty _)
  rw [h, map_zero] at h4
  exact hv h4.symm

/-- The points of the neck and `∂_s` determine each other. -/
lemma p1kw_PS_inj {p p' : ℝ × ℝ} (h : zyPS p = zyPS p') : p.1 = p'.1 ∧ zyDS p = zyDS p' := by
  obtain ⟨h1, n, h2⟩ := expPolar_injOn (nodeU_chart_symm_injective h)
  refine ⟨h1, ?_⟩
  have e : p = (p'.1, p'.2 + n) := Prod.ext h1 h2
  rw [e, zyDS_add_int]

/-- `dM_c` carries anti-linear maps along `q` to anti-linear maps along `M_c q`. -/
lemma p1kw_d_anti (c : p1Conf3) {q z : S2} {Q : E2 →L[ℝ] E2}
    (h : Q ∈ sphere3.antiLinearForms jStd q z) :
    ((p1MobAut c).d q).comp Q ∈ sphere3.antiLinearForms jStd (p1Mob c q) z := by
  rw [p1kw_anti_iff] at h ⊢
  intro v
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T (Q v)) (p1bz10_d_J (p1MobAut c) q)
  have h2 : (p1MobAut c).d q (jStdMap q (Q v)) = jStdMap (p1Mob c q) ((p1MobAut c).d q (Q v)) := h1
  change jStdMap (p1Mob c q) ((p1MobAut c).d q (Q v)) = -((p1MobAut c).d q (Q _))
  rw [← h2, h v, map_neg]

lemma p1kw_d_anti' (c : p1Conf3) {q z : S2} {Q : E2 →L[ℝ] E2}
    (h : ((p1MobAut c).d q).comp Q ∈ sphere3.antiLinearForms jStd (p1Mob c q) z) :
    Q ∈ sphere3.antiLinearForms jStd q z := by
  rw [p1kw_anti_iff] at h ⊢
  intro v
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T (Q v)) (p1bz10_d_J (p1MobAut c) q)
  have h2 : (p1MobAut c).d q (jStdMap q (Q v)) = jStdMap (p1Mob c q) ((p1MobAut c).d q (Q v)) := h1
  have h3 : jStdMap (p1Mob c q) ((p1MobAut c).d q (Q v)) =
    -((p1MobAut c).d q (Q (jStdMap z v))) := h v
  have hi : ∀ x y : E2, (p1MobAut c).d q x = (p1MobAut c).d q y → x = y := fun x y hxy => by
    have k := fun v : E2 => (p1MobAut c).dψ_d q v
    rw [← k x, hxy, k y]
  refine hi _ _ ?_
  rw [h2, h3, map_neg]

lemma p1kw_d_inj (c : p1Conf3) (q : S2) : Injective ((p1MobAut c).d q) := fun x y hxy => by
  have k := fun v : E2 => (p1MobAut c).dψ_d q v
  rw [← k x, hxy, k y]

/-- A complex linear map carries anti-linear maps to anti-linear maps. -/
lemma p1kw_G_anti {p q z : S2} {G Q : E2 →L[ℝ] E2}
    (hG : G.comp (jStdMap p) = (jStdMap q).comp G) (h : Q ∈ sphere3.antiLinearForms jStd p z) :
    G.comp Q ∈ sphere3.antiLinearForms jStd q z := by
  rw [p1kw_anti_iff] at h ⊢
  intro v
  have h1 : G (jStdMap p (Q v)) = jStdMap q (G (Q v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (Q v)) hG
  have h2 : jStdMap p (Q v) = -(Q (jStdMap z v)) := h v
  change jStdMap q (G (Q v)) = -(G (Q _))
  rw [← h1, h2, map_neg]

end Anti

/-! ## 2. The factor of the change of the chart -/

section Nn

variable (ψ : OpenPartialHomeomorph S2 E2) (c : p1Conf3) (x₀ : E2)

/-- The chart `ψ` after `M_c`, in the coordinates at `e₂`: `g = ψ M_c φ⁻¹`. -/
def p1kwg (x : E2) : E2 := ψ (p1Mob c ((φp).symm x))

/-- Its domain. -/
def p1kwNO : Set E2 := {x | p1Mob c ((φp).symm x) ∈ ψ.source}

/-- **The factor `N(x) = Dg(x)⁻¹ Dg(x₀)`.** -/
def p1kwNn (x : E2) : E2 →L[ℝ] E2 := Ring.inverse (fderiv ℝ (p1kwg ψ c) x) * fderiv ℝ (p1kwg ψ c) x₀

/-- `1 + ρ (N(x) - 1)`. -/
def p1kwAr (N : E2 → E2 →L[ℝ] E2) (ρ : ℝ) (x : E2) : E2 →L[ℝ] E2 := 1 + ρ • (N x - 1)

lemma p1kwAr_zero (N : E2 → E2 →L[ℝ] E2) (x : E2) : p1kwAr N 0 x = 1 := by
  rw [p1kwAr, zero_smul, add_zero]

lemma p1kwAr_one (N : E2 → E2 →L[ℝ] E2) (x : E2) : p1kwAr N 1 x = N x := by
  rw [p1kwAr, one_smul, add_sub_cancel]

lemma p1kwNO_open : IsOpen (p1kwNO ψ c) :=
  ψ.open_source.preimage ((contMDiff_p1Mob_left c).continuous.comp p1kw_symm_smooth.continuous)

variable {ψ c x₀}

lemma p1kwg_smooth (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) {x : E2} (hx : x ∈ p1kwNO ψ c) :
    ContDiffAt ℝ ∞ (p1kwg ψ c) x := by
  have h1 : ContMDiffAt 𝐈 𝐈 ∞ (fun z => p1Mob c z) ((φp).symm x) := p1kj_mob_sm _ _
  have h2 : ContMDiffAt 𝐈 𝐈 ∞ ψ (p1Mob c ((φp).symm x)) :=
    (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hx)
  exact (ContMDiffAt.comp (g := ψ) x h2
    (ContMDiffAt.comp (g := fun z => p1Mob c z) x h1 (p1kj_e2_sm _))).contDiffAt

/-- **The chain rule**: `Dg = Dψ dM_c φ⁻¹_*`. -/
lemma p1kwg_chain (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) {q : S2} (hq : q ∈ (φp).source)
    (hs : p1Mob c q ∈ ψ.source) (v : E2) :
    (mfderiv 𝐈 𝐈 ψ (p1Mob c q) ((p1MobAut c).d q (p1bxFr q v)) : E2) =
      fderiv ℝ (p1kwg ψ c) (φp q) v := by
  have e : (φp).symm (φp q) = q := (φp).left_inv hq
  have h1 : MDifferentiableAt 𝐈 𝐈 (fun z => p1Mob c z) q := (p1kj_mob_sm c q).mdifferentiableAt
    (by simp)
  have h2 : MDifferentiableAt 𝐈 𝐈 ψ (p1Mob c q) :=
    ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hs)).mdifferentiableAt
      (by simp)
  have h3 : MDifferentiableAt 𝐈 𝐈 (φp).symm (φp q) := (p1kj_e2_sm _).mdifferentiableAt (by simp)
  have k1 := mfderiv_comp (I' := 𝐈) q h2 h1
  have h4 : MDifferentiableAt 𝐈 𝐈 (ψ ∘ fun z => p1Mob c z) ((φp).symm (φp q)) := by
    rw [e]; exact h2.comp q h1
  have k2 := mfderiv_comp (I' := 𝐈) (φp q) h4 h3
  have k3 := mfderiv_extChartAt_symm_eq (X := sphere3) sphere3_chartsOnto (pt 2) (φp q)
  have k4 : fderiv ℝ (p1kwg ψ c) (φp q) = mfderiv 𝐈 𝐈 (p1kwg ψ c) (φp q) := mfderiv_eq_fderiv.symm
  have key : ∀ q' : S2, q' = q →
      (mfderiv 𝐈 𝐈 (ψ ∘ fun z => p1Mob c z) q' : E2 →L[ℝ] E2).comp
        (tangentCoordChange 𝐈 (pt 2 : S2) q' q') =
      (mfderiv 𝐈 𝐈 ψ (p1Mob c q) : E2 →L[ℝ] E2).comp (((p1MobAut c).d q).comp (p1bxFr q)) := by
    rintro _ rfl
    rw [k1]; rfl
  have k5 : fderiv ℝ (p1kwg ψ c) (φp q) =
      (mfderiv 𝐈 𝐈 ψ (p1Mob c q) : E2 →L[ℝ] E2).comp (((p1MobAut c).d q).comp (p1bxFr q)) := by
    rw [k4]
    refine Eq.trans k2 (Eq.trans ?_ (key _ e))
    exact congrArg (fun T : E2 →L[ℝ] E2 =>
      (mfderiv 𝐈 𝐈 (ψ ∘ fun z => p1Mob c z) ((φp).symm (φp q)) : E2 →L[ℝ] E2).comp T) k3
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) k5).symm

lemma p1kwg_unit (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) {q : S2} (hq : q ∈ (φp).source)
    (hs : p1Mob c q ∈ ψ.source) : IsUnit (fderiv ℝ (p1kwg ψ c) (φp q)) := by
  refine p1nsi_isUnit fun v w hvw => ?_
  rw [← p1kwg_chain hψ hq hs, ← p1kwg_chain hψ hq hs] at hvw
  have h1 := p1kw_d_inj c q (p1kj_atlas_inj hψ hs hvw)
  have h2 := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bxTo_Fr hq)
  exact (h2 v).symm.trans ((congrArg (p1bxTo q) h1).trans (h2 w))

/-- **`Dψ dM_c φ⁻¹_* N(x) = Dg(x₀)`.** -/
lemma p1kwNn_core (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) {q : S2} (hq : q ∈ (φp).source)
    (hs : p1Mob c q ∈ ψ.source) (v : E2) :
    (mfderiv 𝐈 𝐈 ψ (p1Mob c q) ((p1MobAut c).d q (p1bxFr q (p1kwNn ψ c x₀ (φp q) v))) : E2) =
      fderiv ℝ (p1kwg ψ c) x₀ v := by
  rw [p1kwg_chain hψ hq hs]
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (fderiv ℝ (p1kwg ψ c) x₀ v))
    (Ring.mul_inverse_cancel _ (p1kwg_unit hψ hq hs))

end Nn

/-! ## 3. The relation at one point -/

/-- **The relation between a form `Q` along `q` and a form `Ξ` along `M_c q`** at the point `z`:
`Ξ = dM_c Q` away from the node, and `Ξ ∂_s = dM_c φ⁻¹_* (1 + ρ(N - 1)) φ_* Q ∂_s` on the neck, with
`ρ = 1` near the node. -/
structure P1kwTwAt (S : ℝ) (N : E2 → E2 →L[ℝ] E2) (c : p1Conf3) (z q : S2) (Q Ξ : E2 →L[ℝ] E2) :
    Prop where
  antiQ : Q ∈ sphere3.antiLinearForms jStd q z
  anti : Ξ ∈ sphere3.antiLinearForms jStd (p1Mob c q) z
  far : p1bxTh S z ≠ 1 ∨ z = pt 2 → Ξ = ((p1MobAut c).d q).comp Q
  rd : ∀ p : ℝ × ℝ, zyPS p = z → S < p.1 → Ξ (zyDS p) =
    (p1MobAut c).d q (p1bxFr q (p1kwAr N (p1bxTh (S + 1) z) (φp q) (p1bxTo q (Q (zyDS p)))))

namespace P1kwTwAt

variable {S : ℝ} {N : E2 → E2 →L[ℝ] E2} {c : p1Conf3} {z q : S2} {Q Ξ : E2 →L[ℝ] E2}

lemma low (h : p1bxTh S z ≠ 1) : p1bxTh (S + 1) z = 0 := by
  refine p1bxTh_zero ?_
  by_contra hh
  exact h (p1bxTh_one (not_le.1 hh).le)

/-- A point is far from the node or on the neck. -/
lemma cases (hS : 1 ≤ S) (z : S2) : (p1bxTh S z ≠ 1 ∨ z = pt 2) ∨
    p1bxTh S z = 1 ∧ ∃ p : ℝ × ℝ, zyPS p = z ∧ S < p.1 := by
  by_cases h : p1bxTh S z ≠ 1 ∨ z = pt 2
  · exact Or.inl h
  · obtain ⟨h1, h2⟩ := not_or.1 h
    refine Or.inr ⟨not_not.1 h1, p1bx15_point hS h2 ?_⟩
    by_contra hh
    rw [p1bxTh_zero (not_lt.1 hh)] at h1
    exact h1 zero_ne_one

/-- **Existence of `Ξ`.** -/
lemma exists_xi (hS : 1 ≤ S) (hQ : Q ∈ sphere3.antiLinearForms jStd q z)
    (hq : p1nnHs S < p1nsHt z → q ∈ (φp).source) : ∃ Ξ, P1kwTwAt S N c z q Q Ξ := by
  rcases cases hS z with h | ⟨h1, p, rfl, hp⟩
  · refine ⟨_, hQ, p1kw_d_anti c hQ, fun _ => rfl, fun p hp hSp => ?_⟩
    have h1 : p1bxTh S z ≠ 1 := h.resolve_right fun e => zyPS_ne_pt2 p (hp.trans e)
    have h2 := hq (by rw [← hp, p1bx17_ht_PS]; exact p1nnHs_strictMono hSp)
    rw [low h1, p1kwAr_zero]
    exact congrArg ((p1MobAut c).d q)
      (congrArg (fun T : E2 →L[ℝ] E2 => T (Q (zyDS p))) (p1bxFr_To h2)).symm
  · obtain ⟨Ξ, h3, h4⟩ := p1kw_exists_anti (p1Mob c q) (zyPS p) (p1kw_DS_ne p)
      ((p1MobAut c).d q (p1bxFr q (p1kwAr N (p1bxTh (S + 1) (zyPS p)) (φp q)
        (p1bxTo q (Q (zyDS p))))))
    refine ⟨Ξ, hQ, h3, fun h => absurd h (not_or.2 ⟨not_not.2 h1, zyPS_ne_pt2 p⟩), fun p' hp' _ => ?_⟩
    rw [(p1kw_PS_inj hp').2]
    exact h4

/-- **Existence of `Q`.** -/
lemma exists_Q (hS : 1 ≤ S) (hΞ : Ξ ∈ sphere3.antiLinearForms jStd (p1Mob c q) z)
    (hq : p1nnHs S < p1nsHt z → q ∈ (φp).source ∧
      IsUnit (p1kwAr N (p1bxTh (S + 1) z) (φp q))) : ∃ Q, P1kwTwAt S N c z q Q Ξ := by
  have hdd : ∀ v : E2, (p1MobAut c).d q ((mfderiv 𝐈 𝐈 (p1MobAut c).ψ (p1Mob c q) : E2 →L[ℝ] E2) v) =
      v := fun v => by
    have h := (p1MobAut c).d_dψ (p1Mob c q) v
    rw [show (p1MobAut c).ψ (p1Mob c q) = q from (p1MobAut c).left _] at h
    exact h
  set D : E2 →L[ℝ] E2 := mfderiv 𝐈 𝐈 (p1MobAut c).ψ (p1Mob c q) with hD
  have hF : ∀ _ : p1nnHs S < p1nsHt z, ∀ v, p1bxFr q (p1bxTo q v) = v := fun h v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bxFr_To (hq h).1)
  have hT : ∀ _ : p1nnHs S < p1nsHt z, ∀ v, p1bxTo q (p1bxFr q v) = v := fun h v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bxTo_Fr (hq h).1)
  rcases cases hS z with h | ⟨h1, p, rfl, hp⟩
  · have e : ((p1MobAut c).d q).comp (D.comp Ξ) = Ξ := ContinuousLinearMap.ext fun v => hdd _
    refine ⟨D.comp Ξ, p1kw_d_anti' c (by rw [e]; exact hΞ), hΞ, fun _ => e.symm, fun p hp hSp => ?_⟩
    have h1 : p1bxTh S z ≠ 1 := h.resolve_right fun e => zyPS_ne_pt2 p (hp.trans e)
    have h2 : p1nnHs S < p1nsHt z := by rw [← hp, p1bx17_ht_PS]; exact p1nnHs_strictMono hSp
    rw [low h1, p1kwAr_zero]
    refine Eq.trans (hdd _).symm (congrArg ((p1MobAut c).d q) ?_)
    exact (hF h2 _).symm
  · have h2 : p1nnHs S < p1nsHt (zyPS p) := by rw [p1bx17_ht_PS]; exact p1nnHs_strictMono hp
    set Ai : E2 →L[ℝ] E2 := Ring.inverse (p1kwAr N (p1bxTh (S + 1) (zyPS p)) (φp q)) with hAi
    have hA : ∀ v, p1kwAr N (p1bxTh (S + 1) (zyPS p)) (φp q) (Ai v) = v := fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.mul_inverse_cancel _ (hq h2).2)
    obtain ⟨Q, h3, h4⟩ := p1kw_exists_anti q (zyPS p) (p1kw_DS_ne p)
      (p1bxFr q (Ai (p1bxTo q (D (Ξ (zyDS p))))))
    refine ⟨Q, h3, hΞ, fun h => absurd h (not_or.2 ⟨not_not.2 h1, zyPS_ne_pt2 p⟩), fun p' hp' _ => ?_⟩
    rw [(p1kw_PS_inj hp').2, h4, hT h2, hA, hF h2]
    exact (hdd _).symm

/-- **`Q` determines `Ξ`.** -/
lemma xi_uniq (hS : 1 ≤ S) {Ξ' : E2 →L[ℝ] E2} (h : P1kwTwAt S N c z q Q Ξ)
    (h' : P1kwTwAt S N c z q Q Ξ') : Ξ = Ξ' := by
  rcases cases hS z with k | ⟨-, p, rfl, hp⟩
  · rw [h.far k, h'.far k]
  · exact p1kw_anti_eq h.anti h'.anti (p1kw_DS_ne p) (by rw [h.rd p rfl hp, h'.rd p rfl hp])

/-- **`Ξ` determines `Q`.** -/
lemma Q_uniq (hS : 1 ≤ S) {Q' : E2 →L[ℝ] E2} (h : P1kwTwAt S N c z q Q Ξ)
    (h' : P1kwTwAt S N c z q Q' Ξ) (hq : p1nnHs S < p1nsHt z → q ∈ (φp).source ∧
      IsUnit (p1kwAr N (p1bxTh (S + 1) z) (φp q))) : Q = Q' := by
  rcases cases hS z with k | ⟨-, p, rfl, hp⟩
  · have e := (h.far k).symm.trans (h'.far k)
    exact ContinuousLinearMap.ext fun v => p1kw_d_inj c q
      (congrArg (fun T : E2 →L[ℝ] E2 => T v) e)
  · have h2 : p1nnHs S < p1nsHt (zyPS p) := by rw [p1bx17_ht_PS]; exact p1nnHs_strictMono hp
    refine p1kw_anti_eq h.antiQ h'.antiQ (p1kw_DS_ne p) ?_
    have e := p1kw_d_inj c q ((h.rd p rfl hp).symm.trans (h'.rd p rfl hp))
    have hF := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bxFr_To (hq h2).1)
    have hT := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bxTo_Fr (hq h2).1)
    have hA := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.inverse_mul_cancel _ (hq h2).2)
    have e1 := (hT _).symm.trans ((congrArg (p1bxTo q) e).trans (hT _))
    have e2 := (hA _).symm.trans ((congrArg (fun v => (Ring.inverse
      (p1kwAr N (p1bxTh (S + 1) (zyPS p)) (φp q)) : E2 →L[ℝ] E2) v) e1).trans (hA _))
    exact (hF _).symm.trans ((congrArg (p1bxFr q) e2).trans (hF _))

/-- **The other side of the neck.** -/
lemma flip {a : ℂ} (ha : a ∈ t4kΛ) {Qf Ξf : Form E2 sphere3} {p : ℝ × ℝ} (h1 : S + 2 ≤ p.1)
    (h2 : p.1 ≤ glLength a - S) (h : P1kwTwAt S N c (t4kI a (zyPS p)) q (Qf (t4kI a (zyPS p)))
      (Ξf (t4kI a (zyPS p)))) :
    P1kwTwAt S N c (zyPS p) q (zwPull (t4kI a) Qf (zyPS p)) (zwPull (t4kI a) Ξf (zyPS p)) := by
  have hho : ∀ w : S2, ∀ v : E2, (mfderiv 𝐈 𝐈 (t4kI a) w : E2 →L[ℝ] E2) (jStdMap w v) =
      jStdMap (t4kI a w) ((mfderiv 𝐈 𝐈 (t4kI a) w : E2 →L[ℝ] E2) v) := fun w v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bx17_I_holo a w)
  have hanti : ∀ {r w : S2} {L : E2 →L[ℝ] E2}, L ∈ sphere3.antiLinearForms jStd r (t4kI a w) →
      L.comp (mfderiv 𝐈 𝐈 (t4kI a) w : E2 →L[ℝ] E2) ∈ sphere3.antiLinearForms jStd r w :=
      fun {r w L} hL => by
    refine p1kw_anti_iff.2 fun v => ?_
    refine (p1kw_anti_iff.1 hL _).trans ?_
    exact congrArg (fun x : E2 => -(L x)) (hho w v).symm
  have o1 : ∀ s t : ℝ, S + 2 ≤ s → p1bxTh S (zyPS (s, t)) = 1 ∧ p1bxTh (S + 1) (zyPS (s, t)) = 1 :=
    fun s t hs => ⟨p1bxTh_one (by rw [p1bx17_ht_PS]; exact p1nnHs_mono (by linarith)),
      p1bxTh_one (by rw [p1bx17_ht_PS]; exact p1nnHs_mono (by linarith))⟩
  have r1 := o1 p.1 p.2 h1
  refine ⟨hanti h.antiQ, hanti h.anti, fun k => absurd k (not_or.2 ⟨not_not.2 r1.1, zyPS_ne_pt2 p⟩),
    fun p' hp' _ => ?_⟩
  have e0 := (p1kw_PS_inj hp').2
  have r2 := o1 (glLength a + 2 - p.1) (glTwist a - p.2) (by linarith)
  have e1 : (mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) (zyDS p) =
      -zyDS (glLength a + 2 - p.1, glTwist a - p.2) := zyDI_PS ha p
  have e2 := h.rd (glLength a + 2 - p.1, glTwist a - p.2) (zyI_PS ha p).symm (by
    change S < glLength a + 2 - p.1; linarith)
  have e3 : p1bxTh (S + 1) (t4kI a (zyPS p)) = 1 := by rw [zyI_PS ha p]; exact r2.2
  rw [e0]
  change Ξf (t4kI a (zyPS p)) ((mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) (zyDS p)) =
    (p1MobAut c).d q (p1bxFr q (p1kwAr N (p1bxTh (S + 1) (zyPS p)) (φp q) (p1bxTo q
      (Qf (t4kI a (zyPS p)) ((mfderiv 𝐈 𝐈 (t4kI a) (zyPS p) : E2 →L[ℝ] E2) (zyDS p))))))
  rw [e1, map_neg, map_neg, map_neg, map_neg, map_neg, map_neg]
  refine congrArg Neg.neg ?_
  refine e2.trans ?_
  rw [e3, show p1bxTh (S + 1) (zyPS p) = 1 from r1.2]

/-! ### The composition with a trivialisation -/

variable {q' : S2} (E : P1kwEn)

/-- **`Q ↦ Ω`, with `dM_c Ω = Γ Ξ`.** -/
theorem direct (h : P1kwTwAt S N c z q Q Ξ) (hV : (p1Mob c q, p1Mob c q') ∈ E.V)
    {Ω : E2 →L[ℝ] E2} (hΩ : ((p1MobAut c).d q').comp Ω = (E.G (p1Mob c q) (p1Mob c q')).comp Ξ) :
    Ω ∈ sphere3.antiLinearForms jStd q' z ∧
      (p1bxTh S z ≠ 1 ∨ z = pt 2 → Ω = (p1kwK E c q q').comp Q) ∧
      ∀ p : ℝ × ℝ, zyPS p = z → S < p.1 → q ∈ (φp).source → q' ∈ (φp).source →
        p1bxTo q' (Ω (zyDS p)) = (p1kwA E c (φp q, φp q') * p1kwAr N (p1bxTh (S + 1) z) (φp q))
          (p1bxTo q (Q (zyDS p))) := by
  have hK := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1kwK_d E c q q')
  have hΩ' := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) hΩ
  refine ⟨p1kw_d_anti' c (by rw [hΩ]; exact p1kw_G_anti (E.comp_J _ _ hV) h.anti), fun k => ?_,
    fun p hp hSp hq hq' => ?_⟩
  · refine ContinuousLinearMap.ext fun v => p1kw_d_inj c q' ((hΩ' v).trans ?_)
    rw [h.far k]
    exact (hK _).symm
  · have e1 : Ω (zyDS p) = p1kwK E c q q' (p1bxFr q (p1kwAr N (p1bxTh (S + 1) z) (φp q)
        (p1bxTo q (Q (zyDS p))))) := p1kw_d_inj c q' ((hΩ' _).trans (by
      change E.G _ _ (Ξ (zyDS p)) = _
      rw [h.rd p hp hSp]
      exact (hK _).symm))
    have e2 := p1kwA_apply E c (φp q, φp q') (p1kwAr N (p1bxTh (S + 1) z) (φp q)
      (p1bxTo q (Q (zyDS p))))
    change _ = p1bxTo ((φp).symm (φp q')) (p1kwK E c ((φp).symm (φp q)) ((φp).symm (φp q'))
      (p1bxFr ((φp).symm (φp q)) _)) at e2
    rw [(φp).left_inv hq, (φp).left_inv hq'] at e2
    rw [e1]
    exact e2.symm

/-- **`W ↦ Q`, with `Ξ = Γ dM_c W`.** -/
theorem reverse {W : E2 →L[ℝ] E2} (h : P1kwTwAt S N c z q Q Ξ)
    (hΞ : Ξ = (E.G (p1Mob c q') (p1Mob c q)).comp (((p1MobAut c).d q').comp W)) :
    (p1bxTh S z ≠ 1 ∨ z = pt 2 → Q = (p1kwK E c q' q).comp W) ∧
      ∀ p : ℝ × ℝ, zyPS p = z → S < p.1 → q ∈ (φp).source → q' ∈ (φp).source →
        IsUnit (p1kwAr N (p1bxTh (S + 1) z) (φp q)) →
        p1bxTo q (Q (zyDS p)) = (Ring.inverse (p1kwAr N (p1bxTh (S + 1) z) (φp q)) *
          p1kwA E c (φp q', φp q)) (p1bxTo q' (W (zyDS p))) := by
  have hK := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1kwK_d E c q' q)
  have hΞ' := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) hΞ
  refine ⟨fun k => ?_, fun p hp hSp hq hq' hu => ?_⟩
  · refine ContinuousLinearMap.ext fun v => p1kw_d_inj c q (Eq.trans ?_ (hK _).symm)
    have := congrArg (fun T : E2 →L[ℝ] E2 => T v) (h.far k)
    exact this.symm.trans (hΞ' v)
  · have e1 : p1kwK E c q' q (W (zyDS p)) = p1bxFr q (p1kwAr N (p1bxTh (S + 1) z) (φp q)
        (p1bxTo q (Q (zyDS p)))) := p1kw_d_inj c q
      ((hK _).trans ((hΞ' _).symm.trans (h.rd p hp hSp)))
    have hT := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bxTo_Fr hq)
    have hF' := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bxFr_To hq')
    have hA := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.inverse_mul_cancel _ hu)
    have e2 : p1kwA E c (φp q', φp q) (p1bxTo q' (W (zyDS p))) =
        p1kwAr N (p1bxTh (S + 1) z) (φp q) (p1bxTo q (Q (zyDS p))) := by
      refine (p1kwA_apply E c (φp q', φp q) _).trans ?_
      change p1bxTo ((φp).symm (φp q)) (p1kwK E c ((φp).symm (φp q')) ((φp).symm (φp q))
        (p1bxFr ((φp).symm (φp q')) _)) = _
      rw [(φp).left_inv hq, (φp).left_inv hq']
      exact (congrArg (fun v => p1bxTo q (p1kwK E c q' q v)) (hF' _)).trans
        ((congrArg (p1bxTo q) e1).trans (hT _))
    refine Eq.trans (hA _).symm ?_
    exact congrArg (Ring.inverse (p1kwAr N (p1bxTh (S + 1) z) (φp q)) : E2 →L[ℝ] E2) e2.symm

end P1kwTwAt

/-! ## 4. The coefficients near the node -/

section Coef

variable (E : P1kwEn) {ψ : OpenPartialHomeomorph S2 E2} (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
  {c : p1Conf3} {q₀ : S2} (hq₀ : q₀ ∈ (φp).source) (hs : p1Mob c q₀ ∈ ψ.source)
  (hV : (p1Mob c q₀, p1Mob c q₀) ∈ E.V)

local notation "𝐍" => p1kwNn ψ c (φp q₀)

include hψ hq₀ hs in
lemma p1kwNn_self : 𝐍 (φp q₀) = 1 := Ring.inverse_mul_cancel _ (p1kwg_unit hψ hq₀ hs)

/-- The points where `Dg` is invertible. -/
def p1kwNU (ψ : OpenPartialHomeomorph S2 E2) (c : p1Conf3) : Set E2 :=
  p1kwNO ψ c ∩ (fun x => fderiv ℝ (p1kwg ψ c) x) ⁻¹' {T | IsUnit T}

include hψ in
lemma p1kw_Dg_smooth : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (p1kwg ψ c) x) (p1kwNO ψ c) := fun _ hx =>
  ((p1kwg_smooth hψ hx).fderiv_right (m := ∞) (by simp)).contDiffWithinAt

include hψ in
lemma p1kwNU_open : IsOpen (p1kwNU ψ c) :=
  (p1kw_Dg_smooth hψ).continuousOn.isOpen_inter_preimage (p1kwNO_open ψ c) Units.isOpen

include hψ hq₀ hs in
lemma p1kwNU_mem : φp q₀ ∈ p1kwNU ψ c := by
  refine ⟨?_, p1kwg_unit hψ hq₀ hs⟩
  change p1Mob c ((φp).symm (φp q₀)) ∈ ψ.source
  rw [(φp).left_inv hq₀]; exact hs

include hψ in
lemma p1kwAr_smooth (x₀ : E2) : ContDiffOn ℝ ∞ (fun r : ℝ × E2 => p1kwAr (p1kwNn ψ c x₀) r.1 r.2)
    {r | r.2 ∈ p1kwNU ψ c} := by
  intro r hr
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨U, hU⟩ : IsUnit (fderiv ℝ (p1kwg ψ c) r.2) := hr.2
  have h1 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (p1kwg ψ c) x) r.2 :=
    (p1kw_Dg_smooth hψ).contDiffAt ((p1kwNO_open ψ c).mem_nhds hr.1)
  have h2 : ContDiffAt ℝ ∞ (Ring.inverse : (E2 →L[ℝ] E2) → _) (fderiv ℝ (p1kwg ψ c) r.2) := by
    rw [← hU]; exact contDiffAt_ringInverse ℝ U
  have h3 : ContDiffAt ℝ ∞ (fun x => p1kwNn ψ c x₀ x) r.2 :=
    (h2.comp r.2 h1).clm_comp contDiffAt_const
  exact contDiffAt_const.add (contDiffAt_fst.smul
    ((h3.comp r contDiffAt_snd).sub contDiffAt_const))

include hψ hq₀ hs hV in
/-- **The coefficient `A(x₁, x₂)(1 + ρ(N(x₁) - 1))` near the node.** -/
theorem p1kw_exists_f : ∃ f : E2 × E2 × ℝ → E2 →L[ℝ] E2, ContDiff ℝ ∞ f ∧ ∃ ε > 0, ∀ x₁ x₂ : E2,
    ‖x₁ - φp q₀‖ < ε → ‖x₂ - φp q₀‖ < ε → ∀ ρ ∈ Icc (0 : ℝ) 1, x₁ ∈ p1kwNO ψ c ∧
      f (x₁, x₂, ρ) = p1kwA E c (x₁, x₂) * p1kwAr 𝐍 ρ x₁ := by
  set O : Set (E2 × E2 × ℝ) := {r | (r.1, r.2.1) ∈ p1kwVo E c ∧ r.1 ∈ p1kwNU ψ c} with hOd
  have hc : Continuous fun r : E2 × E2 × ℝ => (r.1, r.2.1) := by fun_prop
  have hO : IsOpen O := ((p1kwVo_open E c).preimage hc).inter
    ((p1kwNU_open hψ).preimage continuous_fst)
  have hg : ContDiffOn ℝ ∞ (fun r : E2 × E2 × ℝ => p1kwA E c (r.1, r.2.1) * p1kwAr 𝐍 r.2.2 r.1) O := by
    have h1 : ContDiffOn ℝ ∞ (fun r : E2 × E2 × ℝ => p1kwA E c (r.1, r.2.1)) O :=
      (p1kwA_smooth E c).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun r hr => hr.1
    have h2 : ContDiffOn ℝ ∞ (fun r : E2 × E2 × ℝ => p1kwAr 𝐍 r.2.2 r.1) O :=
      (p1kwAr_smooth hψ (φp q₀)).comp
        ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst).contDiffOn fun r hr => hr.2
    exact h1.clm_comp h2
  obtain ⟨f, hf, ε, hε, H⟩ := p1kw_exists_ext hO hg (x₀ := φp q₀) fun t _ => by
    refine ⟨?_, p1kwNU_mem hψ hq₀ hs⟩
    change (p1Mob c ((φp).symm (φp q₀)), p1Mob c ((φp).symm (φp q₀))) ∈ E.V
    rw [(φp).left_inv hq₀]; exact hV
  exact ⟨f, hf, ε, hε, fun x₁ x₂ h1 h2 ρ hρ => ⟨(H x₁ x₂ h1 h2 ρ hρ).1.2.1, (H x₁ x₂ h1 h2 ρ hρ).2⟩⟩

include hψ hq₀ hs hV in
/-- **The coefficient `(1 + ρ(N(x₂) - 1))⁻¹ A(x₁, x₂)` near the node.** -/
theorem p1kw_exists_f' : ∃ f : E2 × E2 × ℝ → E2 →L[ℝ] E2, ContDiff ℝ ∞ f ∧ ∃ ε > 0,
    ∀ x₁ x₂ : E2, ‖x₁ - φp q₀‖ < ε → ‖x₂ - φp q₀‖ < ε → ∀ ρ ∈ Icc (0 : ℝ) 1,
      IsUnit (p1kwAr 𝐍 ρ x₂) ∧
      f (x₁, x₂, ρ) = Ring.inverse (p1kwAr 𝐍 ρ x₂) * p1kwA E c (x₁, x₂) := by
  have hAs := p1kwAr_smooth (c := c) hψ (φp q₀)
  have hUo : IsOpen {r : ℝ × E2 | r.2 ∈ p1kwNU ψ c} := (p1kwNU_open hψ).preimage continuous_snd
  set U : Set (ℝ × E2) := {r | r.2 ∈ p1kwNU ψ c} ∩
    (fun r : ℝ × E2 => p1kwAr 𝐍 r.1 r.2) ⁻¹' {T | IsUnit T} with hU
  have hUo' : IsOpen U := hAs.continuousOn.isOpen_inter_preimage hUo Units.isOpen
  set O : Set (E2 × E2 × ℝ) := {r | (r.1, r.2.1) ∈ p1kwVo E c ∧ (r.2.2, r.2.1) ∈ U} with hOd
  have hc : Continuous fun r : E2 × E2 × ℝ => (r.1, r.2.1) := by fun_prop
  have hc' : Continuous fun r : E2 × E2 × ℝ => (r.2.2, r.2.1) := by fun_prop
  have hO : IsOpen O := ((p1kwVo_open E c).preimage hc).inter (hUo'.preimage hc')
  have hg : ContDiffOn ℝ ∞ (fun r : E2 × E2 × ℝ => Ring.inverse (p1kwAr 𝐍 r.2.2 r.2.1) *
      p1kwA E c (r.1, r.2.1)) O := by
    have h1 : ContDiffOn ℝ ∞ (fun r : E2 × E2 × ℝ => p1kwA E c (r.1, r.2.1)) O :=
      (p1kwA_smooth E c).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun r hr => hr.1
    have h2 : ContDiffOn ℝ ∞ (fun r : E2 × E2 × ℝ => Ring.inverse (p1kwAr 𝐍 r.2.2 r.2.1)) O := by
      intro r hr
      refine ContDiffAt.contDiffWithinAt ?_
      obtain ⟨V, hV⟩ : IsUnit (p1kwAr 𝐍 r.2.2 r.2.1) := hr.2.2
      have k1 : ContDiffAt ℝ ∞ (Ring.inverse : (E2 →L[ℝ] E2) → _) (p1kwAr 𝐍 r.2.2 r.2.1) := by
        rw [← hV]; exact contDiffAt_ringInverse ℝ V
      have k2 : ContDiffAt ℝ ∞ (fun r : ℝ × E2 => p1kwAr 𝐍 r.1 r.2) (r.2.2, r.2.1) :=
        hAs.contDiffAt (hUo.mem_nhds hr.2.1)
      have k3 : ContDiffAt ℝ ∞ (fun r : E2 × E2 × ℝ => (r.2.2, r.2.1)) r :=
        ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
      exact ContDiffAt.comp r k1 (ContDiffAt.comp r k2 k3)
    exact h2.clm_comp h1
  obtain ⟨f, hf, ε, hε, H⟩ := p1kw_exists_ext hO hg (x₀ := φp q₀) fun t _ => by
    refine ⟨?_, p1kwNU_mem hψ hq₀ hs, ?_⟩
    · change (p1Mob c ((φp).symm (φp q₀)), p1Mob c ((φp).symm (φp q₀))) ∈ E.V
      rw [(φp).left_inv hq₀]; exact hV
    · change IsUnit (1 + t • (𝐍 (φp q₀) - 1))
      rw [p1kwNn_self hψ hq₀ hs, sub_self, smul_zero, add_zero]; exact isUnit_one
  exact ⟨f, hf, ε, hε, fun x₁ x₂ h1 h2 ρ hρ => ⟨(H x₁ x₂ h1 h2 ρ hρ).1.2.2, (H x₁ x₂ h1 h2 ρ hρ).2⟩⟩

end Coef

end GWMemoir
