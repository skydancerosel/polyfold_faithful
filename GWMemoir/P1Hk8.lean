import GWMemoir.P1Hk7

/-!
# The gluing parameter as a function on the smooth charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1Hk7`.

Let `C` be a smooth centre with the space `W` of sections, `w_v = ex(u, ξ_v)` the map of `v ∈ W`,
and let `y*(a)` be the point of the sphere which corresponds to the stabilization point of the
glued sphere with the parameter `a ≠ 0` (`p1nsiYs`).  The parameter of a stable map in a one-node
chart is recovered from its map by the equation `w_v(y*(a)) = t`.

* `P1hkAt C`: the condition on the atlas of the centre;
* `p1hk8E C v y`: the map `w_v(y)`;
* **`p1hk8_param`**: if `w_{v₀}(y*(a₀)) = t` and `dw_{v₀}` is injective at `y*(a₀)`, there is an
  sc-smooth `α` near `v₀` with `α(v₀) = a₀`, `w_v(y*(α v)) = t`, and `α(v)` is the only solution
  near `a₀`.

The statement does not mention a chart; it applies to the main node of every kind of chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The atlas condition and the map of a point of the model -/

/-- The open cores of the discs of the atlas of `C` cover `S²`, and the map of the centre maps
each disc into the open hemisphere of the image of its centre. -/
def P1hkAt (C : P1ggCentre) : Prop :=
  (∀ y : S2, ∃ i, y ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source ∧
    extChartAt 𝓘(ℝ, E2) (C.A.center i) y ∈
      ball (extChartAt 𝓘(ℝ, E2) (C.A.center i) (C.A.center i)) (C.A.ε i / 4)) ∧
  ∀ i, ∀ w ∈ ball (extChartAt 𝓘(ℝ, E2) (C.A.center i) (C.A.center i)) (C.A.ε i),
    0 < inner ℝ ((C.u ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm w) : S2) : E3)
      ((C.u (C.A.center i) : S2) : E3)

lemma p1hk8_at {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As) (δs : ℕ → ℝ)
    (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (h : P1g26Atlas u As) :
    P1hkAt (p1g14C hu As hDu δs h0s hmonos) := h

/-- **The map of a point of the model.** -/
def p1hk8E (C : P1ggCentre) (v : C.W 0) (y : S2) : S2 :=
  ncM_localAddition.ex ⟨C.u y, p1g20Sec C v y⟩

section E

variable {C : P1ggCentre} (v : C.W 0)

lemma p1hk8E_hemi (y : S2) : p1hk8E C v y ∈ ncM_hemi (C.u y) := ncM_ex_mem_hemi _ _

lemma p1hk8E_eta : p1g6Eta C.u (p1hk8E C v) = p1g20Sec C v :=
  funext fun _ => ncM_exInv_ex _ _

lemma p1hk8E_cont : IsContSection (X := sphere3) C.u (p1g6Eta C.u (p1hk8E C v)) := by
  rw [p1hk8E_eta]; exact (p1g20Sec_spec C v).1

lemma p1hk8E_rep : IsRep (p1g6Eta C.u (p1hk8E C v)) v.1 := by
  rw [p1hk8E_eta]; exact (p1g20Sec_spec C v).2

/-- A map represented at `v` is the map of `v`. -/
lemma p1hk8E_eq {w : S2 → S2} (hh : ∀ y, w y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u w)) (hr : IsRep (p1g6Eta C.u w) v.1) :
    p1hk8E C v = w := funext fun y => p1g26_ex_eq hh hc hr y

end E

/-! ## 2. The parameter -/

section Param

variable {C : P1ggCentre}

/-- **The gluing parameter near a point of the model.** -/
theorem p1hk8_param (hat : P1hkAt C) (s : Fin 3) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) {v₀ : C.W 0} {t : S2}
    (ht : p1hk8E C v₀ (p1nsiYs s a₀) = t)
    (hd : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀) (p1nsiYs s a₀))) :
    ∃ (O : Set (C.W 0)) (α : C.W 0 → (ScBanach.const ℂ) 0), IsOpen O ∧ v₀ ∈ O ∧ α v₀ = a₀ ∧
      IsScSmooth (F := ScBanach.const ℂ) O α ∧
      (∀ v ∈ O, α v ∈ t4kΛ ∧ p1hk8E C v (p1nsiYs s (α v)) = t) ∧
      ∀ᶠ p : C.W 0 × ℂ in 𝓝 (v₀, a₀), p1hk8E C p.1 (p1nsiYs s p.2) = t → α p.1 = p.2 := by
  set y₀ : S2 := p1nsiYs s a₀ with hy₀
  obtain ⟨i, hys, hball⟩ := hat.1 y₀
  set ψ := extChartAt 𝓘(ℝ, E2) (C.A.center i) with hψ
  have hq₀ : ψ.symm (ψ y₀) = y₀ := ψ.left_inv hys
  have hpos₀ : 0 < inner ℝ ((C.u y₀ : S2) : E3) ((C.u (C.A.center i) : S2) : E3) := by
    have h2 := hat.2 i (ψ y₀) (ball_subset_ball (by linarith [C.A.ε_pos i]) hball)
    rwa [← hψ, hq₀] at h2
  have hUd₀ : ψ y₀ ∈ S2DegLin.s2UDom C.u (C.A.center i) := by
    change C.u (ψ.symm (ψ y₀)) ∈ (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i))).source
    rw [hq₀, p1g26_mem_source_iff]
    intro he
    rw [he, show ((-C.u (C.A.center i) : S2) : E3) = -((C.u (C.A.center i) : S2) : E3) from rfl,
      inner_neg_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (C.u (C.A.center i))] at hpos₀
    norm_num at hpos₀
  have hcore₀ : ψ y₀ ∈ p1g23O C i := (p1g30_mem_core_iff i _).2 hball
  have hWeq : ∀ (v : C.W 0) {x : E2}, x ∈ S2DegLin.s2UDom C.u (C.A.center i) →
      p1g24W i v x = extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i)) (p1hk8E C v (ψ.symm x)) :=
    fun v x hx => p1g26_W_eq i (p1hk8E_hemi v) (p1hk8E_cont v) (p1hk8E_rep v) hx
  have hPiff : ∀ (v : C.W 0) {x : E2}, x ∈ S2DegLin.s2UDom C.u (C.A.center i) →
      (p1g24P i v x ∈ s2Dom (C.u (C.A.center i)) ↔ p1hk8E C v (ψ.symm x) ∈
        (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i) : S2)).source) :=
    fun v x hx => p1g26_P_mem_iff i (p1hk8E_hemi v) (p1hk8E_cont v) (p1hk8E_rep v) hx
  have hok : p1g24Ok i v₀ (ψ y₀) := by
    refine ⟨hcore₀, hUd₀, (hPiff v₀ hUd₀).2 ?_⟩
    rw [hq₀, p1g26_mem_source_iff]
    exact p1g26_ne_neg_of_hemi (p1hk8E_hemi v₀ y₀) hpos₀.le
  have hinj : Injective (p1g24D i v₀ (ψ y₀)) := by
    refine p1g26_D_inj i (p1hk8E_hemi v₀) (p1hk8E_cont v₀) (p1hk8E_rep v₀) hok ?_
    rw [← hψ, hq₀]; exact hd
  have htS : t ∈ (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i) : S2)).source := by
    have h2 := (hPiff v₀ hUd₀).1 hok.2.2
    rwa [hq₀, ht] at h2
  have hτ : p1g24W i v₀ (ψ y₀) = extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i)) t := by
    rw [hWeq v₀ hUd₀, hq₀, ht]
  obtain ⟨O, S, e, α, hO, hv₀O, hSo, ha₀S, hSΛ, he, hαv₀, hsol, huniq, hsm⟩ :=
    p1g27_exists_aOf i s ha₀ hys hok hinj hτ
  have hαc : ContinuousAt α v₀ := ((hsm 0).continuousOn_base).continuousAt (hO.mem_nhds hv₀O)
  have hYc : ContinuousAt (p1nsiYs s) a₀ := p1g33_continuousAt_Ys s continuousAt_id ha₀
  have hψc : ContinuousAt ψ y₀ := continuousAt_extChartAt' hys
  have hψY : ContinuousAt (fun a => ψ (p1nsiYs s a)) a₀ := ContinuousAt.comp (g := ψ) hψc hYc
  -- the base point conditions along `α`
  have hokα : ∀ᶠ v in 𝓝 v₀, p1g24Ok i v (ψ (p1nsiYs s (α v))) := by
    have h1 : ContinuousAt (fun v => (v, ψ (p1nsiYs s (α v)))) v₀ := by
      refine continuousAt_id.prodMk ?_
      have h2 : ContinuousAt (fun a => ψ (p1nsiYs s a)) (α v₀) := by rw [hαv₀]; exact hψY
      exact ContinuousAt.comp (g := fun a => ψ (p1nsiYs s a)) h2 hαc
    have h3 : ∀ᶠ p : C.W 0 × E2 in 𝓝 (v₀, ψ (p1nsiYs s (α v₀))), p1g24Ok i p.1 p.2 := by
      rw [hαv₀]; exact p1g24_eventually_ok i hok
    exact h1.eventually h3
  obtain ⟨N, hN, hNo, hvN⟩ := _root_.mem_nhds_iff.1 hokα
  refine ⟨O ∩ N, α, hO.inter hNo, ⟨hv₀O, hvN⟩, hαv₀,
    IsScSmooth.of_subset (p1nsi_isScDomain (hO.inter hNo)) inter_subset_left hsm,
    fun v hv => ?_, ?_⟩
  · obtain ⟨hαS, hYs, -, hW⟩ := hsol v hv.1
    have hk : p1g24Ok i v (ψ (p1nsiYs s (α v))) := hN hv.2
    have hq : ψ.symm (ψ (p1nsiYs s (α v))) = p1nsiYs s (α v) := ψ.left_inv hYs
    have hs := (hPiff v hk.2.1).1 hk.2.2
    rw [hWeq v hk.2.1, hq] at hW
    rw [hq] at hs
    exact ⟨hSΛ hαS, (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i))).injOn hs htS hW⟩
  · have h2 : ContinuousAt (fun p : C.W 0 × ℂ => p.2) (v₀, a₀) := continuousAt_snd
    have h1 : ContinuousAt (fun p : C.W 0 × ℂ => p.1) (v₀, a₀) := continuousAt_fst
    have hY2 : ContinuousAt (fun p : C.W 0 × ℂ => p1nsiYs s p.2) (v₀, a₀) :=
      ContinuousAt.comp (g := p1nsiYs s) (f := fun p : C.W 0 × ℂ => p.2) hYc h2
    have hψ2 : ContinuousAt (fun p : C.W 0 × ℂ => ψ (p1nsiYs s p.2)) (v₀, a₀) :=
      ContinuousAt.comp (g := fun a => ψ (p1nsiYs s a)) (f := fun p : C.W 0 × ℂ => p.2) hψY h2
    have hk : ∀ᶠ p : C.W 0 × ℂ in 𝓝 (v₀, a₀), p1g24Ok i p.1 (ψ (p1nsiYs s p.2)) :=
      (h1.prodMk hψ2).eventually (p1g24_eventually_ok i hok)
    filter_upwards [h1.eventually (hO.mem_nhds hv₀O), h2.eventually (hSo.mem_nhds ha₀S),
      hY2.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (C.A.center i)).mem_nhds hys),
      hψ2.eventually (closedBall_mem_nhds (ψ y₀) he), hk] with p p1 p2 p3 p4 p5 hE
    refine huniq p.1 p1 p.2 p2 p3 p4 ?_
    have hq : ψ.symm (ψ (p1nsiYs s p.2)) = p1nsiYs s p.2 := ψ.left_inv p3
    rw [← hψ, hWeq p.1 p5.2.1, hq, hE]

end Param

end GWMemoir
