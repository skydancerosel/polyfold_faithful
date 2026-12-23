import GWMemoir.P1Hi11
import Polyfold.Chapter5.SeparablePartitionsOfUnity

/-!
# Countably many twisted charts: the covering argument

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 and the
second countability of the space of stable maps, for the charts at twisted centres.

* **`p1hi_slice_dense`**: near a point where the derivative is injective there is such a point whose
  value lies in a given dense set;
* `p1hi_isOpen_near`: the maps `u` with `B⁻¹ · u` in the image of the local addition at `u₀` form an
  open set in the `C⁰`-topology;
* `P1hiMove Φ`: the change of the centre by a flat section as a translation of the parameters;
  `p1hi_move_two`, `p1hi_move_tree`: it holds for the maps `B · ex(η_x)`;
* **`p1hi_lindelof`**: countably many charts suffice for a set of maps, if each of them is
  `B · ex(η_x)` for a twist `B` near it, and if the radius of the charts is bounded below along the
  centres of each map: the theorem of Lindelöf is used for the twists `B` in the `C⁰`-topology, and
  for each of countably many `B` for the parameters `x` in the separable space `E`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Slice points with values in a dense set -/

/-- **Slice points with values in a dense set.** -/
theorem p1hi_slice_dense {f : S2 → S2} {q₀ : S2} (hC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f q₀)
    (hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q₀)) {W : Set S2} (hW : Dense W) {P : S2 → Prop}
    (hP : ∀ᶠ q in 𝓝 q₀, P q) : ∃ q, P q ∧ f q ∈ W ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q) := by
  set φ := extChartAt 𝓘(ℝ, E2) q₀ with hφ
  set ψ := extChartAt 𝓘(ℝ, E2) (f q₀) with hψ
  let g : E2 → E2 := fun p => ψ (f (φ.symm p))
  have hs : q₀ ∈ φ.source := mem_extChartAt_source q₀
  have hinv : ∀ {q}, q ∈ φ.source → φ.symm (φ q) = q := fun hq => φ.left_inv hq
  have hφc : ContinuousAt φ q₀ := continuousAt_extChartAt q₀
  have hψs : ∀ᶠ q in 𝓝 q₀, f q ∈ ψ.source :=
    hC.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (f q₀))
  have hCn : ∀ᶠ q in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f q := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hC
  have hsn : ∀ᶠ q in 𝓝 q₀, q ∈ φ.source := extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) q₀
  have hφsy : ∀ {q}, q ∈ φ.source → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 φ.symm (φ q) := fun {q} hq =>
    (contMDiffOn_extChartAt_symm q₀).contMDiffAt
      ((isOpen_extChartAt_target q₀).mem_nhds (φ.map_source hq))
  have hgC : ∀ {q}, q ∈ φ.source → f q ∈ ψ.source → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f q →
      ContDiffAt ℝ 1 g (φ q) := fun {q} h1 h2 h3 => by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 ψ (f (φ.symm (φ q))) := by
      rw [hinv h1]; exact contMDiffAt_extChartAt' (by rwa [hψ, extChartAt_source] at h2)
    have h5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f (φ.symm (φ q)) := by rw [hinv h1]; exact h3
    exact h4.comp (φ q) (h5.comp (φ q) (hφsy h1))
  have hg0 := hgC hs hψs.self_of_nhds hC
  -- the derivative at the centre
  have hD : ∀ {q}, q ∈ φ.source → f q ∈ ψ.source → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f q →
      ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ (f q) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q v) =
        fderiv ℝ g (φ q) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ q v) := fun {q} h1 h2 h3 v => by
    have hψd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ (f q) :=
      mdifferentiableAt_extChartAt (by rwa [hψ, extChartAt_source] at h2)
    have hfd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q := h3.mdifferentiableAt one_ne_zero
    have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ q :=
      mdifferentiableAt_extChartAt (by rwa [hφ, extChartAt_source] at h1)
    have hgd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (φ q) :=
      ((hgC h1 h2 h3).differentiableAt one_ne_zero).mdifferentiableAt
    have e : (ψ ∘ f) =ᶠ[𝓝 q] (g ∘ φ) := by
      filter_upwards [(isOpen_extChartAt_source q₀).mem_nhds h1] with p hp
      exact congrArg (fun z => ψ (f z)) (hinv hp).symm
    have k1 := mfderiv_comp q hψd hfd
    have k2 := mfderiv_comp q hgd hφd
    have k3 := e.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
    have k4 := congrArg (fun L : E2 →L[ℝ] E2 => L v) k1
    have k5 := congrArg (fun L : E2 →L[ℝ] E2 => L v) k2
    have k6 := congrArg (fun L : E2 →L[ℝ] E2 => L v) k3
    refine k4.symm.trans (k6.trans (k5.trans ?_))
    rw [← mfderiv_eq_fderiv]; rfl
  have hφi : ∀ {q}, q ∈ φ.source → Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ q) := fun {q} h1 =>
    (isInvertible_mfderiv_extChartAt h1).bijective
  have hψi : ∀ {q}, q ∈ ψ.source → Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ q) := fun {q} h1 =>
    (isInvertible_mfderiv_extChartAt h1).bijective
  have hgi : Injective (fderiv ℝ g (φ q₀)) := fun a b hab => by
    obtain ⟨a', rfl⟩ := (hφi hs).2 a
    obtain ⟨b', rfl⟩ := (hφi hs).2 b
    have h1 := (hD hs hψs.self_of_nhds hC a').trans (hab.trans (hD hs hψs.self_of_nhds hC b').symm)
    exact congrArg _ (hi ((hψi hψs.self_of_nhds).1 h1))
  -- the derivative is injective near the centre
  have hgn : ∀ᶠ q in 𝓝 q₀, Injective (fderiv ℝ g (φ q)) := by
    have h1 : ContinuousAt (fderiv ℝ g) (φ q₀) :=
      (hg0.fderiv_right (m := 0) (by simp)).continuousAt
    exact (h1.comp hφc).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hgi)
  have hall : ∀ᶠ q in 𝓝 q₀, P q ∧ q ∈ φ.source ∧ f q ∈ ψ.source ∧
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f q ∧ Injective (fderiv ℝ g (φ q)) := by
    filter_upwards [hP, hsn, hψs, hCn, hgn] with q a b c d e using ⟨a, b, c, d, e⟩
  -- the map is open at the centre
  have hopen : map g (𝓝 (φ q₀)) = 𝓝 (g (φ q₀)) := by
    have h1 : HasStrictFDerivAt g (fderiv ℝ g (φ q₀)) (φ q₀) := hg0.hasStrictFDerivAt one_ne_zero
    refine h1.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 ?_)
    exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ g (φ q₀)).toLinearMap)).1 hgi
  have hmap : map f (𝓝 q₀) = 𝓝 (f q₀) := by
    refine le_antisymm hC.continuousAt ?_
    intro s hs'
    have h1 : ∀ᶠ p in 𝓝 (φ q₀), φ.symm p ∈ φ.source ∧ f (φ.symm p) ∈ s ∧
        f (φ.symm p) ∈ ψ.source := by
      have h2 : Tendsto φ.symm (𝓝 (φ q₀)) (𝓝 q₀) := by
        have := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) q₀
        rwa [ContinuousAt, extChartAt_to_inv] at this
      exact h2.eventually (hsn.and ((show ∀ᶠ q in 𝓝 q₀, f q ∈ s from mem_map.1 hs').and hψs))
    have h3 : g '' {p | φ.symm p ∈ φ.source ∧ f (φ.symm p) ∈ s ∧ f (φ.symm p) ∈ ψ.source} ∈
        𝓝 (ψ (f q₀)) := by
      have e : g (φ q₀) = ψ (f q₀) := congrArg (fun z => ψ (f z)) (hinv hs)
      rw [← e, ← hopen]; exact image_mem_map h1
    have h4 : ∀ᶠ y in 𝓝 (f q₀), y ∈ ψ.source := extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (f q₀)
    filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℝ, E2)) (f q₀)).eventually h3, h4] with y hy hy'
    obtain ⟨p, ⟨-, hp2, hp3⟩, hp4⟩ := hy
    rwa [← ψ.injOn hp3 hy' hp4]
  obtain ⟨w, hwW, hw⟩ := hW.inter_nhds_nonempty (hmap ▸ image_mem_map hall)
  obtain ⟨q, ⟨a, b, c, d, e⟩, rfl⟩ := hw
  refine ⟨q, a, hwW, d, fun v v' h => (hφi b).1 (e ?_)⟩
  exact (hD b c d v).symm.trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ (f q)) h).trans
    (hD b c d v'))

/-! ## 2. Open sets of maps -/

section Open

variable {m : ℕ} {X : NodalSurface m}

/-- The continuous maps `u` for which `B⁻¹ · u` lies in the image of the local addition at `u₀`. -/
def p1hiNear (B : P1hdTw X) (u₀ : X.S → S2) : Set C(X.S, S2) :=
  {f | ∀ y, B.inv.act f y ∈ p1NLocImg (u₀ y)}

lemma p1hi_cen_cont : Continuous fun q : S2 => p1lCen q := continuous_iff_continuousAt.2 fun q =>
  (contDiffAt_p1lCen q).continuousAt.comp continuous_subtype_val.continuousAt

/-- An inequality with a continuous function on a compact space is an open condition on maps. -/
lemma p1hi_isOpen_ne {K : Type*} [TopologicalSpace K] [CompactSpace K] {F : K × S2 → ℝ}
    (hF : Continuous F) : IsOpen {f : C(K, S2) | ∀ y, F (y, f y) ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun f hf => ?_
  have hc : Continuous fun q : C(K, S2) × K => F (q.2, q.1 q.2) :=
    hF.comp (continuous_snd.prodMk continuous_eval)
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := f) (K := (univ : Set K))
    (P := fun f' y => F (y, f' y) ≠ 0) fun y _ => hc.continuousAt.eventually_ne (hf y)
  exact h.mono fun f' h' y => h' y (mem_univ y)

lemma p1hi_img_cont {K : Type*} [TopologicalSpace K] {g h : K → S2} (hg : Continuous g)
    (hh : Continuous h) : Continuous fun y => 1 + inner ℝ (p1lCen (g y)) ((h y : S2) : E3) :=
  continuous_const.add ((p1hi_cen_cont.comp hg).inner (continuous_subtype_val.comp hh))

lemma p1hi_comp_cont {K C : Type*} [TopologicalSpace K] [TopologicalSpace C] {M : C → S2 → S2}
    (hM : Continuous fun q : C × S2 => M q.1 q.2) {c : K → C} (hc : Continuous c) :
    Continuous fun q : K × S2 => M (c q.1) q.2 :=
  hM.comp ((hc.comp continuous_fst).prodMk continuous_snd)

lemma p1hi_mob_cont : Continuous fun q : p1Conf3 × S2 => p1Mob q.1 q.2 := contMDiff_p1Mob.continuous

/-- **They form an open set.** -/
lemma p1hi_isOpen_near (B : P1hdTw X) {u₀ : X.S → S2} (hu : Continuous u₀) :
    IsOpen (p1hiNear B u₀) :=
  p1hi_isOpen_ne (p1hi_img_cont (hu.comp continuous_fst)
    (p1hi_comp_cont p1hi_mob_cont B.inv.smooth.continuous))

/-! ## 3. The covering argument -/

/-- **The change of the centre is a translation of the parameters**, with twists in one compact set:
for each `B` and `x` there are `S`, `ξ`, with `ξ` as near to `x` as one likes, such that
`Φ_S(x' - ξ) = Φ_B(x')` for all `x'`. -/
def P1hiMove {E : Type*} [NormedAddCommGroup E] (Φ : P1hdTw X → E → X.S → S2) : Prop :=
  ∀ B x, ∃ K : Set p1Conf3, IsCompact K ∧ ∀ ε > 0, ∃ (S : P1hdTw X) (ξ : E), ‖x - ξ‖ < ε ∧
    (∀ z, S.c z ∈ K) ∧ ∀ x', Φ S (x' - ξ) = Φ B x'

/-- **Countably many charts suffice.**  Let `Good` be a set of continuous maps, `Adm` a set of
twists, `cov D` the set of the maps in a chart `D`.  Suppose that every good map `u` lies in an open set
`V_B` for some `B ∈ Adm`, that a good map in `V_B` is `Φ_B(x)` for some `x`, and that for each good `u`
and each compact set `K` there is a radius `r₀` such that for every twist `S` with values in `K`
with `u = Φ_S(y)`, `‖y‖ < r₀`, the maps `Φ_S(y')`, `‖y'‖ < r₀`, lie in one chart.  Then countably many
charts contain all good maps. -/
theorem p1hi_lindelof {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [SecondCountableTopology C(X.S, S2)] {Φ : P1hdTw X → E → X.S → S2} (hΦ : P1hiMove Φ)
    {𝓓 : Type*} (cov : 𝓓 → Set (X.S → S2)) (Good : Set C(X.S, S2)) (Adm : Set (P1hdTw X))
    (V : P1hdTw X → Set C(X.S, S2)) (hV : ∀ B, IsOpen (V B)) (h1 : ∀ u ∈ Good, ∃ B ∈ Adm, u ∈ V B)
    (h2 : ∀ B ∈ Adm, ∀ u ∈ Good, u ∈ V B → ∃ x, Φ B x = u)
    (h3 : ∀ u ∈ Good, ∀ K : Set p1Conf3, IsCompact K → ∃ r₀ > 0, ∀ S : P1hdTw X, (∀ z, S.c z ∈ K) →
      ∀ y, ‖y‖ < r₀ → Φ S y = u → ∃ D, ∀ y', ‖y'‖ < r₀ → Φ S y' ∈ cov D) :
    ∃ T : Set 𝓓, T.Countable ∧ ∀ u ∈ Good, ∃ D ∈ T, ⇑u ∈ cov D := by
  classical
  -- countably many twists
  obtain ⟨S₀, hS₀, hS₀u⟩ := isOpen_iUnion_countable (fun B : Adm => V B.1) fun B => hV B.1
  -- countably many charts for each of them
  have key : ∀ B : P1hdTw X, ∃ T : Set 𝓓, T.Countable ∧ ∀ x, (∃ u ∈ Good, Φ B x = u) →
      ∃ D ∈ T, Φ B x ∈ cov D := fun B => by
    let J := {p : 𝓓 × E × ℝ // ∀ x' ∈ ball p.2.1 p.2.2, Φ B x' ∈ cov p.1}
    obtain ⟨T, hT, hTu⟩ := isOpen_iUnion_countable (fun p : J => ball p.1.2.1 p.1.2.2)
      fun p => isOpen_ball
    refine ⟨(fun p : J => p.1.1) '' T, hT.image _, ?_⟩
    rintro x ⟨u, hu, hx⟩
    obtain ⟨K, hK, hm⟩ := hΦ B x
    obtain ⟨r₀, hr₀, hD⟩ := h3 u hu K hK
    obtain ⟨S, ξ, hξ, hS, hs⟩ := hm r₀ hr₀
    obtain ⟨D, hD⟩ := hD S hS (x - ξ) hξ ((hs x).trans hx)
    have hp : ∀ x' ∈ ball ξ r₀, Φ B x' ∈ cov D := fun x' hx' => by
      rw [← hs x']; exact hD _ (by rwa [← dist_eq_norm])
    have hxm : x ∈ ⋃ p : J, ball p.1.2.1 p.1.2.2 :=
      mem_iUnion.2 ⟨⟨(D, ξ, r₀), hp⟩, by rw [mem_ball, dist_eq_norm]; exact hξ⟩
    rw [← hTu] at hxm
    obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.1 hxm
    exact ⟨p.1.1, ⟨p, hpT, rfl⟩, p.2 x hxp⟩
  choose T hT hTc using key
  refine ⟨⋃ B ∈ S₀, T B.1, hS₀.biUnion fun B _ => hT _, fun u hu => ?_⟩
  obtain ⟨B, hB, huB⟩ := h1 u hu
  have hum : u ∈ ⋃ B : Adm, V B.1 := mem_iUnion.2 ⟨⟨B, hB⟩, huB⟩
  rw [← hS₀u] at hum
  obtain ⟨B', hB', huB'⟩ := mem_iUnion₂.1 hum
  obtain ⟨x, hx⟩ := h2 B'.1 B'.2 u hu huB'
  obtain ⟨D, hD, h⟩ := hTc B'.1 x ⟨u, hu, hx⟩
  exact ⟨D, mem_biUnion hB' hD, hx ▸ h⟩

end Open

/-! ## 4. The change of the centre -/

section Move

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

include hG in
/-- **The change of the centre on two spheres** is a translation in `E_{u₀}`. -/
theorem p1hi_move_two (hS : P1NSigDisc A) : P1hiMove fun (B : P1hdTw twoSpheres)
    (x : (p1NEuSc hA δ h0 hmono hD) 0) => p1hfMap0 B (p1NEta hA δ h0 hmono hD x) := fun B x => by
  obtain ⟨K, hK, h⟩ := p1hi_twist_cpt (δ := δ) (h0 := h0) (hmono := hmono) contMDiff_p1NFold
    twoSpheres_chartsOnto (p1NAtlas_discsInCharts hA) B (‖x‖ + 1)
  refine ⟨K, hK, fun ε hε => ?_⟩
  obtain ⟨ξ, hξ, hf⟩ := p1hi_dense_two hA hG δ h0 hmono hD hS x (lt_min hε one_pos)
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD ξ
  refine ⟨B.mul hf.tw, ξ, hξ.trans_le (min_le_left _ _), h _ ξ.1 hf hc hr ?_, fun x' => ?_⟩
  · have h1 := norm_sub_norm_le ξ x
    rw [norm_sub_rev] at h1
    have h2 := hξ.trans_le (min_le_right _ _)
    change ‖ξ‖ ≤ _
    linarith
  · have e : p1NEta hA δ h0 hmono hD (x' - ξ) = fun y => p1NEta hA δ h0 hmono hD x' y -
        p1NEta hA δ h0 hmono hD ξ y := by
      have h1 : x' - ξ = x' + (-1 : ℝ) • ξ := by rw [neg_one_smul, sub_eq_add_neg]
      rw [h1, p1NEta_add, p1NEta_smul]
      funext y
      rw [neg_one_smul, sub_eq_add_neg]
      rfl
    have h2 := p1hi_shift B hf (p1NEta hA δ h0 hmono hD x')
    funext y
    have h3 := congrFun h2 y
    change (B.mul hf.tw).act (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (x' - ξ))) y = _
    rw [e]
    exact h3

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The change of the centre on trees of spheres** is a translation in `E_c`. -/
theorem p1hi_move_tree : P1hiMove fun (B : P1hdTw T.X) (x : (ntEuSc C) 0) =>
    B.act fun z => p1NLoc.ex ⟨c.fold z, ntocEta C x z⟩ := fun B x => by
  obtain ⟨K, hK, h⟩ := p1hi_twist_cpt (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) c.contMDiff_fold
    T.chartsOnto (nt_discsInCharts C) B (‖x‖ + 1)
  refine ⟨K, hK, fun ε hε => ?_⟩
  obtain ⟨ξ, hξ, hf⟩ := p1hi_dense_tree C x (lt_min hε one_pos)
  obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C ξ
  refine ⟨B.mul hf.tw, ξ, hξ.trans_le (min_le_left _ _), h _ ξ.1 hf hc hr ?_, fun x' => ?_⟩
  · have h1 := norm_sub_norm_le ξ x
    rw [norm_sub_rev] at h1
    have h2 := hξ.trans_le (min_le_right _ _)
    change ‖ξ‖ ≤ _
    linarith
  · have e : ntocEta C (x' - ξ) = fun y => ntocEta C x' y - ntocEta C ξ y := by
      have h1 : ntKEta C (x' - ξ) + ntKEta C ξ = ntKEta C x' := by
        rw [← ntKEta_add, sub_add_cancel]
      rw [p1hi_eta_eq, p1hi_eta_eq, p1hi_eta_eq, ← h1]
      funext y
      exact (add_sub_cancel_right _ _).symm
    have h2 := p1hi_shift B hf (ntocEta C x')
    refine Eq.trans ?_ h2
    exact congrArg (fun η : Section E2 T.X => (B.mul hf.tw).act fun z => p1NLoc.ex ⟨c.fold z, η z⟩) e

end Move

/-- The `0`-level of an sc-Banach space is second countable. -/
lemma p1hi_secondCountable (E : ScBanach) : SecondCountableTopology (E 0) :=
  have := ScBanach.separableSpace_zero E
  UniformSpace.secondCountable_of_separable (E 0)

end GWMemoir
