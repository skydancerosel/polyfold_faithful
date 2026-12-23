import GWMemoir.P1Hu5
import GWMemoir.P1Hk8

/-!
# The parameters of a chart at a triple point as functions on the smooth charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–75), for genus `0`, three marked points and `Q = S²`.

Let `C` be a smooth centre with the space `W` of sections and `w_v = ex(u, ξ_v)` the map of
`v ∈ W` (`p1hk8E`).

* `p1hu6_ok`: the disc of the atlas at a point `y₀` where `dw_{v₀}` is injective, with the base
  point conditions of `GWMemoir.P1GlGl24`;
* **`p1hu6_inj`**: near `(v₀, y₀)` the value `w_v(y)` determines `y`;
* **`p1hu6_param`**: the parameters `(a, κ)` with `w_v(Θ_T(a, κ)⁻¹ e_k) = t_k`, `k = 0, 1`, are an
  sc-smooth function of `v` near `v₀`, and they are the only solution near `(a₀, κ₀)`.

The statements do not mention a chart; they apply to every kind of node which carries two slice
points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {C : P1ggCentre}

/-- The reading of the map of `v` in a disc. -/
lemma p1hu6_W (i : Fin C.A.nd) (v : C.W 0) {x : E2}
    (hx : x ∈ S2DegLin.s2UDom C.u (C.A.center i)) :
    p1g24W i v x = extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i))
      (p1hk8E C v ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm x)) :=
  p1g26_W_eq i (p1hk8E_hemi v) (p1hk8E_cont v) (p1hk8E_rep v) hx

lemma p1hu6_P (i : Fin C.A.nd) (v : C.W 0) {x : E2}
    (hx : x ∈ S2DegLin.s2UDom C.u (C.A.center i)) :
    p1g24P i v x ∈ s2Dom (C.u (C.A.center i)) ↔
      p1hk8E C v ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm x) ∈
        (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i) : S2)).source :=
  p1g26_P_mem_iff i (p1hk8E_hemi v) (p1hk8E_cont v) (p1hk8E_rep v) hx

/-- **The disc at a point with an injective derivative.** -/
theorem p1hu6_ok (hat : P1hkAt C) (v₀ : C.W 0) (y₀ : S2)
    (hd : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀) y₀)) :
    ∃ i : Fin C.A.nd, y₀ ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source ∧
      p1g24Ok i v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i) y₀) ∧
      Injective (p1g24D i v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i) y₀)) ∧
      p1hk8E C v₀ y₀ ∈ (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i) : S2)).source ∧
      p1g24W i v₀ (extChartAt 𝓘(ℝ, E2) (C.A.center i) y₀) =
        extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i)) (p1hk8E C v₀ y₀) := by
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
  have hsrc : p1hk8E C v₀ y₀ ∈ (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i) : S2)).source := by
    rw [p1g26_mem_source_iff]
    exact p1g26_ne_neg_of_hemi (p1hk8E_hemi v₀ y₀) hpos₀.le
  have hok : p1g24Ok i v₀ (ψ y₀) :=
    ⟨(p1g30_mem_core_iff i _).2 hball, hUd₀, (p1hu6_P i v₀ hUd₀).2 (by rw [← hψ, hq₀]; exact hsrc)⟩
  refine ⟨i, hys, hok, ?_, hsrc, ?_⟩
  · refine p1g26_D_inj i (p1hk8E_hemi v₀) (p1hk8E_cont v₀) (p1hk8E_rep v₀) hok ?_
    rw [← hψ, hq₀]; exact hd
  · rw [p1hu6_W i v₀ hUd₀, ← hψ, hq₀]

/-- The base point conditions hold along a function which is continuous at `v₀`. -/
lemma p1hu6_ok_near {X : Type*} [TopologicalSpace X] {x₀ : X} {i : Fin C.A.nd} {v : X → C.W 0}
    {g : X → S2} (hv : ContinuousAt v x₀) (hg : ContinuousAt g x₀)
    (hys : g x₀ ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source)
    (hok : p1g24Ok i (v x₀) (extChartAt 𝓘(ℝ, E2) (C.A.center i) (g x₀))) :
    ∀ᶠ x in 𝓝 x₀, g x ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source ∧
      p1g24Ok i (v x) (extChartAt 𝓘(ℝ, E2) (C.A.center i) (g x)) := by
  have h1 : ContinuousAt (fun x => extChartAt 𝓘(ℝ, E2) (C.A.center i) (g x)) x₀ :=
    ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) (C.A.center i)) (continuousAt_extChartAt' hys) hg
  exact (hg.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (C.A.center i)).mem_nhds
    hys)).and ((hv.prodMk h1).eventually (p1g24_eventually_ok i hok))

/-- The value of the map from its reading. -/
lemma p1hu6_val {i : Fin C.A.nd} {v : C.W 0} {y t : S2}
    (hys : y ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source)
    (hok : p1g24Ok i v (extChartAt 𝓘(ℝ, E2) (C.A.center i) y))
    (ht : t ∈ (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i) : S2)).source)
    (hW : p1g24W i v (extChartAt 𝓘(ℝ, E2) (C.A.center i) y) =
      extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i)) t) : p1hk8E C v y = t := by
  have hq := (extChartAt 𝓘(ℝ, E2) (C.A.center i)).left_inv hys
  have hs := (p1hu6_P i v hok.2.1).1 hok.2.2
  rw [p1hu6_W i v hok.2.1, hq] at hW
  rw [hq] at hs
  exact (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i))).injOn hs ht hW

/-- **Near `(v₀, y₀)` the value `w_v(y)` determines `y`.** -/
theorem p1hu6_inj (hat : P1hkAt C) (v₀ : C.W 0) (y₀ : S2)
    (hd : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀) y₀)) :
    ∀ᶠ p : C.W 0 × (S2 × S2) in 𝓝 (v₀, (y₀, y₀)),
      p1hk8E C p.1 p.2.1 = p1hk8E C p.1 p.2.2 → p.2.1 = p.2.2 := by
  obtain ⟨i, hys, hok, hinj, -, -⟩ := p1hu6_ok hat v₀ y₀ hd
  obtain ⟨e, he, -, κ, -, hev⟩ := p1g24_local_inv i hok hinj one_pos
  set ψ := extChartAt 𝓘(ℝ, E2) (C.A.center i) with hψ
  have c0 : ContinuousAt (fun p : C.W 0 × (S2 × S2) => p.1) (v₀, (y₀, y₀)) := continuousAt_fst
  have c1 : ContinuousAt (fun p : C.W 0 × (S2 × S2) => p.2.1) (v₀, (y₀, y₀)) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have c2 : ContinuousAt (fun p : C.W 0 × (S2 × S2) => p.2.2) (v₀, (y₀, y₀)) :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hψc : ContinuousAt ψ y₀ := continuousAt_extChartAt' hys
  have d1 : ContinuousAt (fun p : C.W 0 × (S2 × S2) => ψ p.2.1) (v₀, (y₀, y₀)) :=
    ContinuousAt.comp (g := ψ) (f := fun p : C.W 0 × (S2 × S2) => p.2.1) hψc c1
  have d2 : ContinuousAt (fun p : C.W 0 × (S2 × S2) => ψ p.2.2) (v₀, (y₀, y₀)) :=
    ContinuousAt.comp (g := ψ) (f := fun p : C.W 0 × (S2 × S2) => p.2.2) hψc c2
  filter_upwards [c0.eventually hev, p1hu6_ok_near c0 c1 hys hok, p1hu6_ok_near c0 c2 hys hok,
    d1.eventually (closedBall_mem_nhds _ he), d2.eventually (closedBall_mem_nhds _ he)]
    with p p0 p1 p2 p3 p4 hE
  have q1 := ψ.left_inv p1.1
  have q2 := ψ.left_inv p2.1
  have h := p0.1 p3 p4 (by rw [p1hu6_W i _ p1.2.2.1, p1hu6_W i _ p2.2.2.1, ← hψ, q1, q2, hE])
  exact ψ.injOn p1.1 p2.1 h

/-- **The parameters `(a, κ)` near a point of the model.** -/
theorem p1hu6_param (hat : P1hkAt C) {l : ℂ} {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ p1tvΛ l) {v₀ : C.W 0}
    {t₀ t₁ : S2} (ht0 : p1hk8E C v₀ (p1tsThi l p₀.1 p₀.2 (pt 0)) = t₀)
    (ht1 : p1hk8E C v₀ (p1tsThi l p₀.1 p₀.2 (pt 1)) = t₁)
    (hd0 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀) (p1tsThi l p₀.1 p₀.2 (pt 0))))
    (hd1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀) (p1tsThi l p₀.1 p₀.2 (pt 1)))) :
    ∃ (O : Set (C.W 0)) (α : C.W 0 → (ScBanach.const (ℂ × ℂ)) 0), IsOpen O ∧ v₀ ∈ O ∧
      α v₀ = p₀ ∧ IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α ∧
      (∀ v ∈ O, α v ∈ p1tvΛ l ∧ p1hk8E C v (p1tsThi l (α v).1 (α v).2 (pt 0)) = t₀ ∧
        p1hk8E C v (p1tsThi l (α v).1 (α v).2 (pt 1)) = t₁) ∧
      ∀ᶠ p : C.W 0 × (ℂ × ℂ) in 𝓝 (v₀, p₀), p1hk8E C p.1 (p1tsThi l p.2.1 p.2.2 (pt 0)) = t₀ →
        p1hk8E C p.1 (p1tsThi l p.2.1 p.2.2 (pt 1)) = t₁ → α p.1 = p.2 := by
  obtain ⟨i₀, hys0, hok0, hinj0, hsrc0, hτ0⟩ := p1hu6_ok hat v₀ _ hd0
  obtain ⟨i₁, hys1, hok1, hinj1, hsrc1, hτ1⟩ := p1hu6_ok hat v₀ _ hd1
  rw [ht0] at hτ0 hsrc0
  rw [ht1] at hτ1 hsrc1
  obtain ⟨O, α, hO, hv₀O, hαv₀, hsol, hsm⟩ :=
    p1g41_exists_aOf i₀ i₁ hp₀.1 hp₀.2 hys0 hys1 hok0 hinj0 hτ0 hok1 hinj1 hτ1
  have hαv₀' : α v₀ = p₀ := hαv₀
  have hαc : ContinuousAt α v₀ := (hsm 0).continuousOn_base.continuousAt (hO.mem_nhds hv₀O)
  have hΛ₀ : α v₀ ∈ p1tvΛ l := by rw [hαv₀']; exact hp₀
  have hg := fun k => p1g44_continuousAt_thi l hαc hΛ₀ (pt k)
  have e0 := p1hu6_ok_near (v := fun v : C.W 0 => v) (x₀ := v₀) continuousAt_id (hg 0)
    (by rw [hαv₀']; exact hys0) (by rw [hαv₀']; exact hok0)
  have e1 := p1hu6_ok_near (v := fun v : C.W 0 => v) (x₀ := v₀) continuousAt_id (hg 1)
    (by rw [hαv₀']; exact hys1) (by rw [hαv₀']; exact hok1)
  obtain ⟨N, hN, hNo, hvN⟩ := _root_.mem_nhds_iff.1 (e0.and e1)
  have hsol' : ∀ v ∈ O ∩ N, α v ∈ p1tvΛ l ∧ p1hk8E C v (p1tsThi l (α v).1 (α v).2 (pt 0)) = t₀ ∧
      p1hk8E C v (p1tsThi l (α v).1 (α v).2 (pt 1)) = t₁ := fun v hv => by
    obtain ⟨s1, s2, -, s4, -, s6⟩ := hsol v hv.1
    obtain ⟨n0, n1⟩ := hN hv.2
    exact ⟨⟨s1, s2⟩, p1hu6_val n0.1 n0.2 hsrc0 s4, p1hu6_val n1.1 n1.2 hsrc1 s6⟩
  refine ⟨O ∩ N, α, hO.inter hNo, ⟨hv₀O, hvN⟩, hαv₀',
    IsScSmooth.of_subset (p1nsi_isScDomain (hO.inter hNo)) inter_subset_left hsm, hsol', ?_⟩
  -- the uniqueness
  obtain ⟨Sa, Tset, μ, hSo, -, ha₀S, hSΛ, -, -, hμl, -, -⟩ := t4n_lam_localInv hp₀.1.1 hp₀.1.2
  have c1 : ContinuousAt (fun p : C.W 0 × (ℂ × ℂ) => p.1) (v₀, p₀) := continuousAt_fst
  have c2 : ContinuousAt (fun p : C.W 0 × (ℂ × ℂ) => p.2) (v₀, p₀) := continuousAt_snd
  have cα : ContinuousAt (fun p : C.W 0 × (ℂ × ℂ) => α p.1) (v₀, p₀) :=
    ContinuousAt.comp (g := α) (f := fun p : C.W 0 × (ℂ × ℂ) => p.1) hαc c1
  have hI : ∀ k : Fin 3, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀)
        (p1tsThi l p₀.1 p₀.2 (pt k))) → ∀ᶠ p : C.W 0 × (ℂ × ℂ) in 𝓝 (v₀, p₀),
      p1hk8E C p.1 (p1tsThi l (α p.1).1 (α p.1).2 (pt k)) =
        p1hk8E C p.1 (p1tsThi l p.2.1 p.2.2 (pt k)) →
      p1tsThi l (α p.1).1 (α p.1).2 (pt k) = p1tsThi l p.2.1 p.2.2 (pt k) := fun k hk => by
    have g1 := p1g44_continuousAt_thi l (α := fun p : C.W 0 × (ℂ × ℂ) => α p.1) cα hΛ₀ (pt k)
    have g2 := p1g44_continuousAt_thi l (α := fun p : C.W 0 × (ℂ × ℂ) => p.2) c2 hp₀ (pt k)
    have hc := c1.prodMk (g1.prodMk g2)
    have h : ∀ᶠ z : C.W 0 × (S2 × S2) in 𝓝 (v₀, (p1tsThi l (α v₀).1 (α v₀).2 (pt k),
        p1tsThi l p₀.1 p₀.2 (pt k))),
        p1hk8E C z.1 z.2.1 = p1hk8E C z.1 z.2.2 → z.2.1 = z.2.2 := by
      rw [hαv₀']; exact p1hu6_inj hat v₀ _ hk
    exact Filter.Tendsto.eventually hc h
  have hA : ∀ᶠ p : C.W 0 × (ℂ × ℂ) in 𝓝 (v₀, p₀), (α p.1).1 ∈ Sa := by
    refine (continuous_fst.continuousAt.comp cα).eventually (hSo.mem_nhds ?_)
    change (α v₀).1 ∈ Sa
    rw [hαv₀']; exact ha₀S
  filter_upwards [c1.eventually ((hO.inter hNo).mem_nhds ⟨hv₀O, hvN⟩), hI 0 hd0, hI 1 hd1, hA,
    c2.eventually ((isOpen_p1tvΛ l).mem_nhds hp₀),
    (continuous_fst.continuousAt.comp c2).eventually (hSo.mem_nhds ha₀S)] with p p1 p2 p3 p4 p5 p6 h0 h1
  obtain ⟨s1, s2, s3⟩ := hsol' p.1 p1
  have hY : p1tvYs l (α p.1).1 (α p.1).2 = p1tvYs l p.2.1 p.2.2 :=
    Prod.ext (p2 (s2.trans h0.symm)) (p3 (s3.trans h1.symm))
  have k1 := p1tvAK_Ys s1.1 s1.2 (hμl _ p4)
  have k2 := p1tvAK_Ys p5.1 p5.2 (hμl _ p6)
  rw [hY] at k1
  exact k1.symm.trans k2

end GWMemoir
