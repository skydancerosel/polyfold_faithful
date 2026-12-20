import GWMemoir.P1GlGl43

/-!
# The chart of `D₁₂₃` into the model at a smooth centre: auxiliary facts for the inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl43`.

* `p1g44_disc`: for an atlas as in `p1g26_exists_atlas`, every point `y` lies in the open core of
  a disc `i`, the open core lies in the domain of `U` at `zᵢ`, and `⟪u(y), u(zᵢ)⟫ > 0`;
* `p1g44_ex_of_W`: in the open core, `W_v(ψ(y)) = ψ_{u zᵢ}(t)` gives `ex(u(y), ξ_v(y)) = t` when
  both lie in the chart at `u(zᵢ)`;
* `p1g44_ev`: for `g` continuous at `v₀` with `ψ(g v₀)` in the open core and
  `ex(u(g v₀), ξ_{v₀}(g v₀))` in the chart at `u(zᵢ)`, both hold near `v₀`;
* `p1g44_continuousAt_thi`: `v ↦ Θ_T(α v)⁻¹(y)` is continuous where `α` is, with values in
  `p1tvΛ λ`;
* **`p1g44_Tx_gl`**: at a point `q` of `T_j` with `a ≠ 0`, `T_q(y) = M_c(G(Θ_T y))` for the glued
  map `G = ⊕_a exp(η_x)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Core

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (hDu : DiscsInChartsAt uC As)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos

/-- **The disc of a point**: the open core of the disc `i` contains `ψᵢ(y)`, lies in the domain
of `U` at `zᵢ`, and `⟪u(y), u(zᵢ)⟫ ≥ 0`. -/
theorem p1g44_disc (hat : P1g26Atlas uC As) (y : S2) :
    ∃ i : Fin (CC).A.nd, y ∈ (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).source ∧
      extChartAt 𝓘(ℝ, E2) ((CC).A.center i) y ∈ p1g23O CC i ∧
      (∀ w ∈ p1g23O CC i, w ∈ S2DegLin.s2UDom (CC).u ((CC).A.center i)) ∧
      0 ≤ inner ℝ (((CC).u y : S2) : E3) (((CC).u ((CC).A.center i) : S2) : E3) := by
  obtain ⟨i, hys', hball'⟩ := hat.1 y
  have hys : y ∈ (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).source := hys'
  have hball : extChartAt 𝓘(ℝ, E2) ((CC).A.center i) y ∈
      ball (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) ((CC).A.center i)) ((CC).A.ε i / 4) := hball'
  have hpos' : ∀ w ∈ ball (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) ((CC).A.center i))
      ((CC).A.ε i / 4),
      0 < inner ℝ (((CC).u ((extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).symm w) : S2) : E3)
        (((CC).u ((CC).A.center i) : S2) : E3) := fun w hw =>
    hat.2 i w (ball_subset_ball (by change As.ε i / 4 ≤ As.ε i; linarith [As.ε_pos i]) hw)
  have hsrcU : ∀ w ∈ p1g23O CC i, w ∈ S2DegLin.s2UDom (CC).u ((CC).A.center i) := fun w hw' => by
    have hw := (p1g30_mem_core_iff (C := CC) i _).1 hw'
    change (CC).u ((extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).symm w) ∈
      (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source
    rw [p1g26_mem_source_iff]
    intro he
    have h2 := hpos' w hw
    rw [he, show ((-(CC).u ((CC).A.center i) : S2) : E3) =
      -(((CC).u ((CC).A.center i) : S2) : E3) from rfl, inner_neg_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ((CC).u ((CC).A.center i))] at h2
    norm_num at h2
  have hq : (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).symm
      (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) y) = y :=
    (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).left_inv hys
  refine ⟨i, hys, (p1g30_mem_core_iff (C := CC) i _).2 hball, hsrcU, ?_⟩
  have h2 := hpos' _ hball
  rw [hq] at h2
  exact h2.le

/-- **The value of `ex` from the value of `W_v`** in the open core. -/
theorem p1g44_ex_of_W {i : Fin (CC).A.nd}
    (hsrcU : ∀ w ∈ p1g23O CC i, w ∈ S2DegLin.s2UDom (CC).u ((CC).A.center i))
    {v : (CC).W 0} {y t : S2} (hys : y ∈ (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).source)
    (hcore : extChartAt 𝓘(ℝ, E2) ((CC).A.center i) y ∈ p1g23O CC i)
    (hsrc : ncM_localAddition.ex ⟨uC y, p1g20Sec CC v y⟩ ∈
      (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source)
    (ht : t ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source)
    (hW : p1g24W i v (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) y) =
      extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i)) t) :
    ncM_localAddition.ex ⟨uC y, p1g20Sec CC v y⟩ = t := by
  have hU := hsrcU _ hcore
  have hq : (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).symm
      (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) y) = y :=
    (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).left_inv hys
  have e1 : p1g24W i v (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) y) =
      extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))
        (ncM_localAddition.ex ⟨(CC).u y, p1g20Sec CC v y⟩) := by
    change extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i)) (s2Ex ((CC).u ((CC).A.center i))
      (S2DegLin.s2U (CC).u ((CC).A.center i) _,
        S2DegLin.s2C (CC).u ((CC).A.center i) (p1g20Sec CC v) _)) = _
    rw [S2DegLin.s2Ex_s2C _ hU]
    exact congrArg (fun y => extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))
      (ncM_localAddition.ex ⟨(CC).u y, p1g20Sec CC v y⟩)) hq
  rw [hW] at e1
  exact (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).injOn hsrc ht e1.symm

/-- **The core and chart conditions hold near `v₀`.** -/
theorem p1g44_ev {i : Fin (CC).A.nd} {g : (CC).W 0 → S2} {v₀ : (CC).W 0}
    (hg : ContinuousAt g v₀) (hys : g v₀ ∈ (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).source)
    (hcore : extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (g v₀) ∈ p1g23O CC i)
    (hsrc : ncM_localAddition.ex ⟨uC (g v₀), p1g20Sec CC v₀ (g v₀)⟩ ∈
      (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source) :
    ∀ᶠ v in 𝓝 v₀, extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (g v) ∈ p1g23O CC i ∧
      ncM_localAddition.ex ⟨uC (g v), p1g20Sec CC v (g v)⟩ ∈
        (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source := by
  have hchc : ContinuousAt (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)) (g v₀) :=
    continuousAt_extChartAt' hys
  have h1 : ∀ᶠ v in 𝓝 v₀, extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (g v) ∈ p1g23O CC i :=
    (ContinuousAt.comp (f := g) hchc hg).preimage_mem_nhds
      ((isOpen_p1g23O CC i).mem_nhds hcore)
  have hc2 : ContinuousAt (fun v => (ncM_localAddition.ex ⟨uC (g v),
      p1g20Sec CC v (g v)⟩ : S2)) v₀ :=
    ContinuousAt.comp (x := v₀)
      (g := fun q : (CC).W 0 × S2 => (ncM_localAddition.ex ⟨uC q.2, p1g20Sec CC q.1 q.2⟩ : S2))
      (f := fun v => (v, g v)) (p1g30_continuous_ex₂ (C := CC)).continuousAt
      (continuousAt_id.prodMk hg)
  have h2 := hc2.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hsrc)
  exact h1.and h2

end Core

/-- **`v ↦ Θ_T(α v)⁻¹(y)` is continuous at `v₀`** for `α` continuous at `v₀` with
`α v₀ ∈ p1tvΛ λ`. -/
theorem p1g44_continuousAt_thi {X : Type*} [TopologicalSpace X] (l : ℂ) {α : X → ℂ × ℂ}
    {v₀ : X} (hα : ContinuousAt α v₀) (hΛ : α v₀ ∈ p1tvΛ l) (y : S2) :
    ContinuousAt (fun v => p1tsThi l (α v).1 (α v).2 y) v₀ := by
  have hpr : ContinuousAt (fun v => (((α v).1, (α v).2, y) : ℂ × ℂ × S2)) v₀ :=
    (continuous_fst.continuousAt.comp hα).prodMk
      ((continuous_snd.continuousAt.comp hα).prodMk continuousAt_const)
  have hth : ContinuousAt (fun v => p1tsThif l ((α v).1, (α v).2, y)) v₀ :=
    ContinuousAt.comp (g := p1tsThif l) (x := v₀)
      (contMDiffAt_p1tsThif l hΛ.1 hΛ.2 y).continuousAt hpr
  have hev : ∀ᶠ v in 𝓝 v₀, α v ∈ p1tvΛ l := hα.preimage_mem_nhds ((isOpen_p1tvΛ l).mem_nhds hΛ)
  refine hth.congr ?_
  filter_upwards [hev] with v hv
  exact (p1tsThi_eq_f l hv.1 _ y).symm

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The glued point as the glued map**: at a point `q` of `T_j` with `a ≠ 0`,
`T_q(y) = M_c(G(Θ_T y))`, `G = ⊕_a exp(η_x)`. -/
theorem p1g44_Tx_gl (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0) (y : S2) :
    p1g38Tx D j q y = p1Mob (D.cT j) (p1NGl stdCutoff (p1g2A D j q) (p1NPre p1NLoc
      (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (p1g38X D j q).1.2)) (p1g40Th D j q y)) := by
  rw [p1g38_Tx_eq D j q ha0 y]
  change p1Mob (D.cT j) (p1NGl stdCutoff (p1g38X D j q).1.1 (p1NPre p1NLoc
    (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (p1g38X D j q).1.2))
    (nodeSa_mobInv (nodeSa_c (p1g38X D j q).1.1)
      (p1Mob (p1tstWx (p1g38_lam D j q) (p1g38X D j q) ha0) y))) = _
  rw [p1tst_theta_th ha0 (p1to_half (p1g38X D j q)) (p1g38_lam D j q) y]

end Glob

end GWMemoir
