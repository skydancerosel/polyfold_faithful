import GWMemoir.P1Ht11
import GWMemoir.P1WId26

/-!
# Forms of class `(2, δ)` along twisted maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8).

For a smooth family `κ : X → Conf₃` of Möbius maps which is constant near the nodal points:

* `p1ht_base_act`, `p1ht_base_inv`: `y ↦ M_{κ(y)}^{±1}(u(y))` is of the class of `u`;
* **`p1ht_trs_act`**: `y ↦ d(M_{κ(y)})_{u(y)}` is a family of class `3` with limits at the nodal
  points;
* **`p1ht_at_act`**: if a fibre is, by `Rep`, the space of the forms of class `(2, δ)` along `u`,
  then it is, by `ζ ↦ dM_{κ}⁻¹ ζ`, the space of the forms of class `(2, δ)` along `M_κ(u)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. On `S²` -/

lemma p1ht_mob_cont : Continuous fun q : p1Conf3 × S2 => p1Mob q.1 q.2 :=
  contMDiff_p1Mob.continuous

lemma p1ht_inv_cont : Continuous fun q : p1Conf3 × S2 => p1MobInv q.1 q.2 :=
  contMDiff_p1MobInv.continuous

section Sphere

variable {κ : S2 → p1Conf3} {u : S2 → S2} {z : S2}

/-- The coordinates of `(κ, u)` are of class `3`. -/
lemma p1ht_hloc_coord (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1WiU u z) :
    SobInvHloc 3 (fun y => p1MCoord (κ y, u y)) z := by
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3 × E3 × E3 × E3) ∞ fun y => p1MCoord (κ y, y) :=
    contMDiff_p1MCoord.comp (hκ.prodMk contMDiff_id)
  have h2 := p1wi_comp (p1wi_pair (p1wi_hloc_contMDiff (k := 3) (y := z) h1) hu)
    (T := fun q : (E3 × E3 × E3 × E3) × E3 => (q.1.1, q.1.2.1, q.1.2.2.1, q.2))
    (Eventually.of_forall fun q => ContDiff.contDiffAt (by fun_prop))
  exact h2.congr (Eventually.of_forall fun _ => rfl)

/-- A smooth function of the coordinates is of class `3`. -/
lemma p1ht_hloc_fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1WiU u z) {T : E3 × E3 × E3 × E3 → E}
    (hT : ∀ᶠ q in 𝓝 (p1MCoord (κ z, u z)), ContDiffAt ℝ ∞ T q) :
    SobInvHloc 3 (fun y => T (p1MCoord (κ y, u y))) z := by
  refine p1wi_comp (p1ht_hloc_coord hκ hu) (T := T) ?_
  simp only [Function.comp_apply, extChartAt_to_inv]
  exact hT

lemma p1ht_den_near (p : p1Conf3) (y : S2) : ∀ᶠ q in 𝓝 (p1MCoord (p, y)),
    p1MDen q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0 :=
  (p1m_contDiff_den.continuous.continuousAt).eventually_ne (p1m_den_pos p y).ne'

lemma p1ht_iden_near (p : p1Conf3) (y : S2) : ∀ᶠ q in 𝓝 (p1MCoord (p, y)),
    p1MIDen q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0 :=
  (p1m_contDiff_iden.continuous.continuousAt).eventually_ne (p1m_iden_pos p y).ne'

theorem p1ht_U_mob (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1WiU u z) :
    P1WiU (fun y => p1Mob (κ y) (u y)) z :=
  p1ht_hloc_fun (T := p1MFq) hκ hu ((p1ht_den_near _ _).mono fun _ h => contDiffAt_p1MFq h)

theorem p1ht_U_inv (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1WiU u z) :
    P1WiU (fun y => p1MobInv (κ y) (u y)) z :=
  p1ht_hloc_fun (T := p1MGq) hκ hu ((p1ht_iden_near _ _).mono fun _ h => contDiffAt_p1MGq h)

/-- `(a, b, c, e) ↦ M_{(a,b,c)}(e/|e|)`. -/
def p1htPhi4 (q : E3 × E3 × E3 × E3) : E3 := p1MFq (q.1, q.2.1, q.2.2.1, (retr q.2.2.2 : E3))

lemma p1ht_retr_smooth {e : E3} (he : e ≠ 0) : ContDiffAt ℝ ∞ (fun e : E3 => (retr e : E3)) e :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (m := ∞) (n := 2)).contMDiffAt.comp e
    (ncM_contMDiffAt_retr he))

/-- `(a, b, c, e) ↦ (a, b, c, e/|e|)`. -/
def p1htNor (q : E3 × E3 × E3 × E3) : E3 × E3 × E3 × E3 :=
  (q.1, q.2.1, q.2.2.1, (retr q.2.2.2 : E3))

lemma p1ht_Nor_smooth {q : E3 × E3 × E3 × E3} (hq : q.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ p1htNor q := by
  have h0 : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 × E3 => q.2.2.2) q :=
    ContDiff.contDiffAt (by fun_prop)
  have h1 : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 × E3 => (retr q.2.2.2 : E3)) q :=
    ContDiffAt.comp q (g := fun e : E3 => (retr e : E3)) (p1ht_retr_smooth hq) h0
  have h2 : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 × E3 => q.2.1) q :=
    ContDiff.contDiffAt (by fun_prop)
  have h3 : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 × E3 => q.2.2.1) q :=
    ContDiff.contDiffAt (by fun_prop)
  exact contDiffAt_fst.prodMk (h2.prodMk (h3.prodMk h1))

lemma p1ht_Nor_coord (p : p1Conf3) (y : S2) : p1htNor (p1MCoord (p, y)) = p1MCoord (p, y) := by
  change (_, _, _, (retr (y : E3) : E3)) = _
  rw [retr_coe]; rfl

lemma p1ht_Phi_near (p : p1Conf3) (y : S2) :
    ∀ᶠ q in 𝓝 (p1MCoord (p, y)), ContDiffAt ℝ ∞ p1htPhi4 q := by
  have hy : (p1MCoord (p, y)).2.2.2 ≠ 0 := ne_zero_of_mem_unit_sphere y
  have h0 : ∀ᶠ q in 𝓝 (p1MCoord (p, y)), q.2.2.2 ≠ 0 :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually_ne hy
  have hc : Tendsto p1htNor (𝓝 (p1MCoord (p, y))) (𝓝 (p1MCoord (p, y))) := by
    have h := (p1ht_Nor_smooth hy).continuousAt.tendsto
    rwa [p1ht_Nor_coord] at h
  filter_upwards [h0, hc.eventually (p1ht_den_near p y)] with q h3 h4
  exact ContDiffAt.comp q (g := p1MFq) (f := p1htNor) (contDiffAt_p1MFq h4) (p1ht_Nor_smooth h3)

/-- The inclusion of the last factor. -/
def p1htIn4 : E3 →L[ℝ] E3 × E3 × E3 × E3 :=
  (ContinuousLinearMap.inr ℝ E3 (E3 × E3 × E3)).comp
    ((ContinuousLinearMap.inr ℝ E3 (E3 × E3)).comp (ContinuousLinearMap.inr ℝ E3 E3))

/-- `dM_p` at `y` read in `ℝ³`. -/
lemma p1ht_hat_mob (p : p1Conf3) (y : S2) : p1wiHat y (p1Mob p y) ((p1MobAut p).d y) =
    (fderiv ℝ p1htPhi4 (p1MCoord (p, y))).comp p1htIn4 := by
  refine (p1wi_hat_d (contMDiff_p1Mob_left p) y).trans ?_
  have h1 := (p1ht_Phi_near p y).self_of_nhds.differentiableAt (by simp)
  have h2 : HasFDerivAt (fun e : E3 => p1MCoord (p, y) + p1htIn4 (e - (y : E3))) p1htIn4 (y : E3) := by
    have h := HasFDerivAt.comp (g := p1htIn4) (f := fun e : E3 => e - (y : E3)) (y : E3)
      p1htIn4.hasFDerivAt ((hasFDerivAt_id (y : E3)).sub_const (y : E3))
    exact (h.const_add (p1MCoord (p, y))).congr_fderiv (ContinuousLinearMap.comp_id _)
  have e : p1MCoord (p, y) + p1htIn4 ((y : E3) - (y : E3)) = p1MCoord (p, y) := by simp
  have h3 := HasFDerivAt.comp (g := p1htPhi4) (y : E3) (by rw [e]; exact h1.hasFDerivAt) h2
  refine Eq.trans ?_ h3.fderiv
  congr 1
  funext v
  change p1MFq (_, _, _, (retr v : E3)) = p1MFq (_, _, _, (retr _ : E3))
  simp [p1MCoord, p1htIn4]

/-- **The derivatives of a smooth family of Möbius maps are of class `3`.** -/
theorem p1ht_L_mob (hκ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ κ) (hu : P1WiU u z) :
    P1WiL u (fun y => p1Mob (κ y) (u y)) (fun y => (p1MobAut (κ y)).d (u y)) z := by
  have h := p1ht_hloc_fun (T := fun q => (fderiv ℝ p1htPhi4 q).comp p1htIn4) hκ hu
    ((p1ht_Phi_near _ _).mono fun q h =>
      (h.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_comp contDiffAt_const)
  exact p1wi_hloc_congr h (Eventually.of_forall fun y => (p1ht_hat_mob (κ y) (u y)).symm)

end Sphere

/-! ## 2. On a surface with components -/

section Comp

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  {κ : X.S → p1Conf3} {u : X.S → S2}

/-- **An admissible twist**: smooth on the components, constant near the nodal points. -/
structure P1htAdm (c : ι → S2 → X.S) (κ : X.S → p1Conf3) : Prop where
  smooth : ∀ w, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (κ ∘ c w)
  const : ∀ x ∈ X.nodalPts, ∃ c₀, ∀ᶠ y in 𝓝 x, κ y = c₀

variable (hκ : P1htAdm c κ)
include hC hκ

lemma p1ht_adm_node {w : ι} {z : S2} (hz : c w z ∈ X.nodalPts) :
    ∃ c₀, ∀ᶠ y in 𝓝 z, κ (c w y) = c₀ := by
  obtain ⟨c₀, h⟩ := hκ.const _ hz
  exact ⟨c₀, (hC.cmp w).oe.continuous.continuousAt.eventually h⟩

lemma p1ht_adm_cont : Continuous κ := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨w, z, rfl⟩ := hC.surj x
  exact (hC.cmp w).oe.continuousAt_iff.1 (hκ.smooth w).continuous.continuousAt

/-- The twisted map is of the class of the map. -/
theorem p1ht_base_act (hu : P1WiBase c u) : P1WiBase c fun y => p1Mob (κ y) (u y) := by
  have hk : Continuous κ := p1ht_adm_cont hC hκ
  have hu' : Continuous u := hu.cont
  have hp : Continuous fun y => ((κ y, u y) : p1Conf3 × S2) := hk.prodMk hu'
  have hc : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      fun y => ((κ y, u y) : p1Conf3 × S2)) := p1ht_mob_cont.comp hp
  refine ⟨hc,
    fun w z hz => p1ht_U_mob (hκ.smooth w) (hu.reg w z hz), fun w z hz ψ hψ hs h0 => ?_⟩
  obtain ⟨c₀, h⟩ := p1ht_adm_node hC hκ hz
  have h1 : P1WiV (fun y => (p1Mob c₀ (u (c w y)) : E3)) z :=
    fun ψ hψ hs h0 => (hu.map (contMDiff_p1Mob_left c₀)).node w z hz ψ hψ hs h0
  exact h1.congr (g := fun y => (p1Mob (κ (c w y)) (u (c w y)) : E3))
    (h.mono fun y hy => by simp only [hy]) ψ hψ hs h0

theorem p1ht_base_inv (hu : P1WiBase c u) : P1WiBase c fun y => p1MobInv (κ y) (u y) := by
  have hk : Continuous κ := p1ht_adm_cont hC hκ
  have hu' : Continuous u := hu.cont
  have hp : Continuous fun y => ((κ y, u y) : p1Conf3 × S2) := hk.prodMk hu'
  have hc : Continuous ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
      fun y => ((κ y, u y) : p1Conf3 × S2)) := p1ht_inv_cont.comp hp
  refine ⟨hc,
    fun w z hz => p1ht_U_inv (hκ.smooth w) (hu.reg w z hz), fun w z hz ψ hψ hs h0 => ?_⟩
  obtain ⟨c₀, h⟩ := p1ht_adm_node hC hκ hz
  have h1 : P1WiV (fun y => (p1MobInv c₀ (u (c w y)) : E3)) z :=
    fun ψ hψ hs h0 => (hu.map (contMDiff_p1MobInv_left c₀)).node w z hz ψ hψ hs h0
  exact h1.congr (g := fun y => (p1MobInv (κ (c w y)) (u (c w y)) : E3))
    (h.mono fun y hy => by simp only [hy]) ψ hψ hs h0

/-- **`y ↦ d(M_{κ(y)})_{u(y)}` is of class `3`.** -/
theorem p1ht_trs_act (hu : P1WiBase c u) :
    P1WiTrs c u (fun y => p1Mob (κ y) (u y)) fun y => (p1MobAut (κ y)).d (u y) := by
  refine ⟨fun w z hz => p1ht_L_mob (hκ.smooth w) (hu.reg w z hz), fun w z hz => ?_⟩
  obtain ⟨c₀, h⟩ := p1ht_adm_node hC hκ hz
  refine P1WiV.congr ((p1wi_trs_d (p1MobAut c₀) hu).node w z hz) (h.mono fun y hy => ?_)
  change p1wiHat (u (c w y)) (p1Mob c₀ (u (c w y))) ((p1MobAut c₀).d (u (c w y))) =
    p1wiHat (u (c w y)) (p1Mob (κ (c w y)) (u (c w y))) ((p1MobAut (κ (c w y))).d (u (c w y)))
  rw [hy]

/-- **The change of a realisation by a twist keeps the space of the forms of class `(2, δ)`.** -/
theorem p1ht_at_act (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) (hu : P1WiBase c u) {d : ℝ}
    (hd : 0 ≤ d) {L : Type 1} [AddCommGroup L] [Module ℝ L] {Rep : L → Form E2 X → Prop}
    (H : P1WiAt X u d Rep) :
    P1WiAt X (fun y => p1Mob (κ y) (u y)) d fun v ζ =>
      Rep v fun y => (p1htDi κ u y).comp (ζ y) := by
  have hv := p1ht_base_act hC hκ hu
  have hT := p1ht_trs_act hC hκ hu
  have h1 : ∀ y, ((p1MobAut (κ y)).d (u y)).comp (p1htDi κ u y) = ContinuousLinearMap.id ℝ E2 :=
    fun y => ContinuousLinearMap.ext fun v => p1ht_d_Di κ u y v
  have h2 : ∀ y, (p1htDi κ u y).comp ((p1MobAut (κ y)).d (u y)) = ContinuousLinearMap.id ℝ E2 :=
    fun y => ContinuousLinearMap.ext fun v => p1htDi_d κ u y v
  have h3 : ∀ y, ((p1MobAut (κ y)).d (u y)).comp (jStd.J (u y)) =
      (jStd.J (p1Mob (κ y) (u y))).comp ((p1MobAut (κ y)).d (u y)) := fun y =>
    p1bz10_d_J (p1MobAut (κ y)) (u y)
  exact P1WiBij.map (V := Form E2 X) (V' := Form E2 X) H
    (fun ζ y => (p1htDi κ u y).comp (ζ y)) (fun ζ y => ((p1MobAut (κ y)).d (u y)).comp (ζ y))
    (fun ζ => funext fun y => ContinuousLinearMap.ext fun v => p1ht_d_Di κ u y (ζ y v))
    (fun ζ => funext fun y => ContinuousLinearMap.ext fun v => p1htDi_d κ u y (ζ y v))
    (fun ζ ζ' => funext fun y => ContinuousLinearMap.comp_add _ _ _)
    (fun r ζ => funext fun y => ContinuousLinearMap.comp_smul _ _ _)
    (fun ζ h => p1wi_val_back (u₀ := u) (𝓛 := fun y => (p1MobAut (κ y)).d (u y))
      (𝓛i := p1htDi κ u) hC hJ hu hv h1 h2 h3 hT hd h)
    (fun ζ h => p1wi_val_forth (𝓛 := fun y => (p1MobAut (κ y)).d (u y)) hC hJ hu hv h3 hT hd h)
    fun _ _ => Iff.rfl

end Comp

end GWMemoir
