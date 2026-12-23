import GWMemoir.P1Hf6
import GWMemoir.P1NN1

/-!
# The charts at a twisted nodal centre: the slice point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  The slice
condition of the charts is at the point `e₁` of the main sphere, which carries the marked point `e₀`
and the node `e₂`.  A slice point `q` elsewhere is a Möbius reparametrisation `μ_q` of the main
sphere, `μ_q(e₀, e₁, e₂) = (e₀, q, e₂)`; it is an automorphism of the nodal domain, and twists are
carried to twists.

* `p1hfSl T q`: the twist with `V' = V ∘ (μ_q ⊔ id)` (`p1hfV_sl`).
* **`p1hf_exists_slice`**: every twisted centre of area `∫ ω` on the main sphere has an admissible
  slice point `q ≠ e₀, e₂`: `dV` is injective at `q` and `V(q) ≠ V(e₀), V(e₂)`.
* **`p1hf_ok_of_slice`**: for every such `q` the conditions `P1hfOK` hold for `p1hfSl T q` for
small radii.
* **`p1hf_exists_chart_at`**: every twisted centre of areas `∫ ω` and `0` is, up to an automorphism
  of the nodal domain, the centre of a chart, with all three positions of the marked points, and
  with arbitrarily small radii.
* **`p1hf_exists_ok`**: a witness for all hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝕊" => p1jcSph jStd

/-! ## 1. The reparametrised twist -/

lemma p1hf_ev_inl {P : S22 → Prop} {z : S2} (h : ∀ᶠ y in 𝓝 z, P (Sum.inl y)) :
    ∀ᶠ y in 𝓝 (Sum.inl z : S22), P y := by
  rw [nhds_inl, eventually_map]; exact h

lemma p1hf_ev_inr {P : S22 → Prop} {z : S2} (h : ∀ᶠ y in 𝓝 z, P (Sum.inr y)) :
    ∀ᶠ y in 𝓝 (Sum.inr z : S22), P y := by
  rw [nhds_inr, eventually_map]; exact h

/-- **The twist reparametrised by `μ_q` on the main sphere.** -/
def p1hfSl (T : P1hdTw twoSpheres) (q : S2) (h0 : q ≠ pt 0) (h2 : q ≠ pt 2) :
    P1hdTw twoSpheres where
  c := Sum.elim (p1hdRep (fun y => T.c (Sum.inl y)) (p1nnConf q h0 h2))
    fun y => p1hdMul (T.c (Sum.inr y)) (p1nnConf q h0 h2)
  smooth := by
    rintro (y | y)
    · exact contMDiffAt_inl_iff.2 (contMDiff_p1hdRep (p1hf_smooth_inl T) _ y)
    · exact contMDiffAt_inr_iff.2 (p1hdMul_smoothAt (p1hf_smooth_inr T y) contMDiffAt_const)
  const p hp := by
    obtain ⟨c₀, hc⟩ := T.const p hp
    have hp' : p = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hp
    subst hp'
    have h1 := hc (Sum.inl (pt 2) : S22) (Sym2.mem_mk_left _ _)
    have h2' := hc (Sum.inr (pt 2) : S22) (Sym2.mem_mk_right _ _)
    refine ⟨p1hdMul c₀ (p1nnConf q h0 h2), fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · have e : p1Mob (p1nnConf q h0 h2) (pt 2) = pt 2 := p1nnMu_e2
      have h3 : ∀ᶠ y in 𝓝 (p1Mob (p1nnConf q h0 h2) (pt 2)), T.c (Sum.inl y) = c₀ := by
        rw [e]
        exact (continuous_inl.tendsto (pt 2)).eventually h1
      have h4 := p1hdRep_near (c := fun y => T.c (Sum.inl y)) h3
      exact p1hf_ev_inl h4
    · have h3 := (continuous_inr.tendsto (pt 2)).eventually h2'
      refine p1hf_ev_inr ?_
      filter_upwards [h3] with y hy
      exact congrArg (fun c => p1hdMul c (p1nnConf q h0 h2)) hy

variable {T : P1hdTw twoSpheres} {q : S2} {h0 : q ≠ pt 0} {h2 : q ≠ pt 2}

/-- **The reparametrised centre** is `V ∘ (μ_q ⊔ id)`. -/
theorem p1hfV_sl (s : Fin 3) (y : S22) :
    p1hfV (p1hfSl T q h0 h2) y = p1hfV T ((p1nnDom s q h0 h2).φ y) := by
  rcases y with y | y
  · exact p1hdRep_apply (fun y => T.c (Sum.inl y)) (p1nnConf q h0 h2) y y
  · refine (p1Mob_p1hdMul (T.c (Sum.inr y)) (p1nnConf q h0 h2) (pt 2)).trans ?_
    exact congrArg (p1Mob (T.c (Sum.inr y))) p1nnMu_e2

lemma p1hfV_sl_inl (y : S2) :
    p1hfV (p1hfSl T q h0 h2) (Sum.inl y) = p1hfV T (Sum.inl (p1nnMu q h0 h2 y)) :=
  p1hfV_sl 0 (Sum.inl y)

lemma p1hfV_sl_inr (y : S2) : p1hfV (p1hfSl T q h0 h2) (Sum.inr y) = p1hfV T (Sum.inr y) :=
  p1hfV_sl 0 (Sum.inr y)

/-! ## 2. The admissible slice points -/

lemma p1hfV_inl_smooth (T : P1hdTw twoSpheres) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z : S2 => p1hfV T (Sum.inl z) := fun z =>
  contMDiffAt_inl_iff.1 (p1hfV_smooth T (Sum.inl z))

lemma p1hf_area_main (T : P1hdTw twoSpheres) (y : S2) :
    twoSpheres.area omS2 (p1hfV T) (Sum.inl y) = (𝕊).area omS2 (fun z => p1hfV T (Sum.inl z)) y :=
  p1hf_area_inl (fun y => (p1hfV_smooth T y).of_le (by simp)) y

/-- **Every twisted centre of area `∫ ω` on the main sphere has an admissible slice point.** -/
theorem p1hf_exists_slice (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA) :
    ∃ q : S2, q ≠ pt 0 ∧ q ≠ pt 2 ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q) ∧
      p1hfV T (Sum.inl q) ≠ p1hfV T (Sum.inl (pt 0)) ∧
      p1hfV T (Sum.inl q) ≠ p1hfV T (Sum.inl (pt 2)) := by
  classical
  set v : S2 → S2 := fun z => p1hfV T (Sum.inl z) with hv
  have hvs := p1hfV_inl_smooth T
  have hv1 : ∀ y : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y := fun y => (hvs y).of_le (by simp)
  obtain ⟨N, hN, hreg⟩ := p1hf_regular_null (X := 𝕊) hv1
  have hO : IsOpen (({v (pt 0), v (pt 2)} : Finset S2) : Set S2)ᶜ :=
    (Finset.finite_toSet _).isClosed.isOpen_compl
  obtain ⟨w, hw, hwO⟩ := p1hf_exists_value hO (p1pq_exists_notMem _) hN
  have hr := hreg w hw univ
  have hq := p1so_tau_mem w
  have hf := p1hc_fib_finite (X := 𝕊) hvs.continuous isClosed_univ hq hr
  have hd := p1hf_area_deg (p1hf_adm (X := 𝕊) hv1) hvs.continuous hq hr (F := hf.toFinset)
    (fun z => hf.mem_toFinset.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩) (pt 0)
  rw [← p1hf_area_main T, hm] at hd
  have hne : hf.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty, Int.cast_zero, zero_mul] at hd
    exact p1soA_pos.ne' hd
  obtain ⟨q, hq'⟩ := hne
  have hvq : v q = p1soTau w := (hf.mem_toFinset.1 hq').2
  have h1 : v q ≠ v (pt 0) := fun e => hwO (by rw [← hvq, e]; simp)
  have h2 : v q ≠ v (pt 2) := fun e => hwO (by rw [← hvq, e]; simp)
  exact ⟨q, fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), (hr q (mem_univ _) hvq).2, h1, h2⟩

/-- The differential of a Möbius map is injective. -/
lemma p1hf_mob_dinj (Φ : HolAutS2) (y : S2) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y := (Φ.smooth_φ y).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.ψ (Φ.φ y) :=
    (Φ.smooth_ψ _).mdifferentiableAt (by simp)
  have e := mfderiv_comp y h2 h1
  have e' : Φ.ψ ∘ Φ.φ = (id : S2 → S2) := funext Φ.left
  rw [e', mfderiv_id] at e
  intro a b hab
  have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
  have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
  exact k1.trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.ψ (Φ.φ y)) hab).trans k2.symm)

/-- **The conditions of `p1hf_ok_small` for the reparametrised twist.** -/
theorem p1hf_slice_data (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q)) :
    twoSpheres.area omS2 (p1hfV (p1hfSl T q h0 h2)) (Sum.inl (pt 0)) = p1soA ∧
      twoSpheres.area omS2 (p1hfV (p1hfSl T q h0 h2)) (Sum.inr (pt 0)) = 0 ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (fun z : S2 => p1hfV (p1hfSl T q h0 h2) (Sum.inl z)) (pt 1)) := by
  have hvs := p1hfV_inl_smooth T
  have e1 : (fun z : S2 => p1hfV (p1hfSl T q h0 h2) (Sum.inl z)) =
      fun z => p1hfV T (Sum.inl ((p1MobAut (p1nnConf q h0 h2)).φ z)) := funext p1hfV_sl_inl
  have hm' := (p1hf_area_main T (pt 0)).symm.trans hm
  refine ⟨?_, ?_, ?_⟩
  · rw [p1hf_area_main, e1]
    refine (p1hc_area_comp (p1hfIso (p1MobAut (p1nnConf q h0 h2))) le_rfl one_pos
      (by nlinarith [Real.pi_gt_three]) (p1hf_sm_reg hvs hm') (pt 0)).trans ?_
    refine Eq.trans ?_ hm'
    exact p1so_area_congr_comp ((p1hf_conn _).trans (p1hf_conn _).symm)
  · rw [p1hf_area_inr fun y => (p1hfV_smooth _ y).of_le (by simp)]
    rw [p1hf_area_inr fun y => (p1hfV_smooth _ y).of_le (by simp)] at hg
    have e2 : (fun z : S2 => p1hfV (p1hfSl T q h0 h2) (Sum.inr z)) =
        fun z => p1hfV T (Sum.inr z) := funext p1hfV_sl_inr
    rw [e2]; exact hg
  · rw [e1]
    have h1 : (p1MobAut (p1nnConf q h0 h2)).φ (pt 1) = q := p1nnMu_e1
    have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z))
        ((p1MobAut (p1nnConf q h0 h2)).φ (pt 1)) := (hvs _).mdifferentiableAt (by simp)
    have e := mfderiv_comp (pt 1) h3
      (((p1MobAut (p1nnConf q h0 h2)).smooth_φ _).mdifferentiableAt (by simp))
    have hinj' : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z))
        ((p1MobAut (p1nnConf q h0 h2)).φ (pt 1))) := by rw [h1]; exact hinj
    intro a b hab
    have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
    have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
    exact p1hf_mob_dinj _ _ (hinj' ((k1.symm.trans hab).trans k2))

/-! ## 3. Charts at every twisted centre -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0' : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0' hmono)

/-- **The radius conditions hold for small radii at every admissible slice point.** -/
theorem p1hf_ok_of_slice (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (lab : Fin 3) (h0 : q ≠ pt 0) (h2 : q ≠ pt 2)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q))
    (hv0 : p1hfV T (Sum.inl q) ≠ p1hfV T (Sum.inl (pt 0)))
    (hv2 : p1hfV T (Sum.inl q) ≠ p1hfV T (Sum.inl (pt 2))) :
    ∃ (s₁ : ℝ) (r₀ : ℝ) (_ : 0 < r₀), ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ r₀ → s ≤ r₀ →
      P1hfOK hA δ h0' hmono hD
        { A := p1hfSl T q h0 h2, lab := lab, r := r, pos := hr, s := s, spos := hs, s₁ := s₁ } := by
  obtain ⟨a1, a2, a3⟩ := p1hf_slice_data (h0 := h0) (h2 := h2) hm hg hinj
  refine p1hf_ok_small hA δ h0' hmono hD hs0 hδ0 hδ _ lab a1 a2 a3 ?_ ?_
  · rw [p1hfV_sl_inl, p1hfV_sl_inl, p1nnMu_e1, p1nnMu_e0]; exact hv0
  · rw [p1hfV_sl_inl, p1hfV_sl_inl, p1nnMu_e1, p1nnMu_e2]; exact hv2

/-- **Every twisted centre of areas `∫ ω` and `0` is the centre of a chart**, up to an automorphism
of the nodal domain, for each of the three positions of the marked points, with arbitrarily small
radii. -/
theorem p1hf_exists_chart_at (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (T : P1hdTw twoSpheres) (lab : Fin 3)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) {t : ℝ} (ht : 0 < t) :
    ∃ (D : P1hfDat) (f : (p1NDom0 lab).Iso (p1NDom0 lab)), P1hfOK hA δ h0' hmono hD D ∧
      D.lab = lab ∧ D.r ≤ t ∧ D.s ≤ t ∧ ∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y) := by
  obtain ⟨q, h0, h2, hinj, hv0, hv2⟩ := p1hf_exists_slice hm
  obtain ⟨s₁, r₀, hr₀, h⟩ :=
    p1hf_ok_of_slice hA δ h0' hmono hD hs0 hδ0 hδ lab h0 h2 hm hg hinj hv0 hv2
  exact ⟨_, p1nnDom lab q h0 h2, h (min r₀ t) (min r₀ t) (lt_min hr₀ ht) (lt_min hr₀ ht)
    (min_le_left _ _) (min_le_left _ _), rfl, min_le_right _ _, min_le_right _ _, p1hfV_sl lab⟩

variable {hA δ h0' hmono hD} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ}
  {hβ : IsCutoff β}

/-- **The map over the centre `(0, 0)` of the chart is the twisted centre.** -/
theorem p1hf_centre (T : P1hdTw twoSpheres) :
    p1hfMap0 T (p1NEta hA δ h0' hmono hD 0) = p1hfV T := by
  change T.act (p1NPre p1NLoc (p1NEta hA δ h0' hmono hD 0)) = T.act p1NFold
  rw [p1hf_pre_zero]

/-- **The object over the centre** is the nodal domain with the twisted centre. -/
theorem p1hfObj_centre {D : P1hfDat} (h : P1hfOK hA δ h0' hmono hD D) :
    (p1hfObj h (p1hfO0 hA δ h0' hmono hD hG hσ hδ0 hβ D)).dom = p1NDom0 D.lab ∧
      HEq (p1hfObj h (p1hfO0 hA δ h0' hmono hD hG hσ hδ0 hβ D)).u (p1hfV D.A) := by
  obtain ⟨h1, h2⟩ := p1hfObj_zero_dom_u h (p1hfO0 hA δ h0' hmono hD hG hσ hδ0 hβ D) rfl
  exact ⟨h1, h2.trans (heq_of_eq (p1hf_centre D.A))⟩

end Chart

/-! ## 4. Witness -/

/-- The untwisted centre has the areas `∫ ω` and `0`. -/
lemma p1hf_std_area : twoSpheres.area omS2 (p1hfV (P1hdTw.of twoSpheres p1Std)) (Sum.inl (pt 0)) =
      p1soA ∧ twoSpheres.area omS2 (p1hfV (P1hdTw.of twoSpheres p1Std)) (Sum.inr (pt 0)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [p1hf_area_main]
    have e : (fun z : S2 => p1hfV (P1hdTw.of twoSpheres p1Std) (Sum.inl z)) = ncMU :=
      funext fun z => p1Mob_std z
    rw [e]
    exact (p1hs_class_iff (pt 0)).1 p1hs_class_id
  · refine p1so_area_const (X := twoSpheres) _ fun y hy => ?_
    have h1 : y ∈ connectedComponent (Sum.inr (pt 0) : S22) := hy
    rw [connectedComponent_inr] at h1
    obtain ⟨z, rfl⟩ := h1
    rfl

/-- **Witness**: an atlas with the standard neck charts, gluing charts and the slice point in a
disc, and a chart with the radius conditions for the weights `nodeWeights`, for every position of
the marked points. -/
theorem p1hf_exists_ok (lab : Fin 3) :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧ ∃ D : P1hfDat, D.lab = lab ∧
        P1hfOK hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D := by
  obtain ⟨A, hA, hG, hσ, h1, -⟩ := p1nf_exists_chart
  obtain ⟨D, -, hD, hl, -⟩ := p1hf_exists_chart_at hA nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)
    (fun j => (h1 j).ge) nodeWeights_spec.1 (nodeWeights_spec.2.2 0)
    (P1hdTw.of twoSpheres p1Std) lab p1hf_std_area.1 p1hf_std_area.2 one_pos
  exact ⟨A, hA, hG, hσ, h1, D, hl, hD⟩

end GWMemoir
