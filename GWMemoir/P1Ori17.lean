import GWMemoir.P1Ori16
import GWMemoir.P1OrNChart

/-!
# The glued points of the nodal charts have thin complement

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (the splicing
cores `{(a, η) | π_a η = η}`), for the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` at the nodal stable maps:
the chart `N_s` at a ghost bubble, the cut chart `T` at `D₁₂₃` and the corner chart `C`.

A nodal chart is a set `O = {(a, η) | a ∈ A, π_a η = η, ‖η‖ < r}` with complex gluing parameters
`a`; the stable maps on smooth spheres are the points with every gluing parameter `≠ 0`, the
**glued points**.  Their complement is thin in the sense of `P1ohThin` (`GWMemoir.P1Ori16`):
near `(a₀, η₀)` the point `(a, η)` is joined to `(a, π_a η₀)` with `a` fixed, and the parameters
near `a₀` with no vanishing gluing parameter form a connected set, `ℂ ∖ {0}` being connected near
`0`.

* `p1ohThin_ne_zero` (`ℂ ∖ {0}` in `ℂ`), `P1ohThin.prod`, `P1ohThin.pi`, `P1ohThin.sigma`,
  `P1ohThin.homeo`: thin complements in `ℂ`, products and sums;
* **`p1ohThin_core`**: the points over `R` of a set `{(a, η) | a ∈ A, π_a η = η, ‖η‖ < r}` for a
  continuous family of linear projections;
* **`p1ohThin_N`**, **`p1ohThin_T`** (every parameter region `Λ₀`, no star shape is asked),
  **`p1ohThin_C`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Polyfold
open Neck (IsCutoff)

universe u v

/-! ## 1. Thin complements in parameter spaces -/

section Par

/-- **`ℂ ∖ {0}` has thin complement in `ℂ`.** -/
theorem p1ohThin_ne_zero : P1ohThin {a : ℂ | a ≠ 0} where
  isOpen := isOpen_ne
  conn x W hW hxW := by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW x hxW
    by_cases hx : x = 0
    · subst hx
      refine ⟨ball 0 ε, isOpen_ball, mem_ball_self hε, hεW, ?_⟩
      have e : ball (0 : ℂ) ε ∩ {a : ℂ | a ≠ 0} =
          (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Ioo 0 ε ×ˢ sphere (0 : ℂ) 1) := by
        ext z
        constructor
        · rintro ⟨hz, hz0⟩
          have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz0
          refine ⟨(‖z‖, (‖z‖ : ℂ)⁻¹ * z), ⟨⟨hn, by simpa using hz⟩, ?_⟩, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, norm_norm]
            exact inv_mul_cancel₀ hn.ne'
          · change (‖z‖ : ℂ) * ((‖z‖ : ℂ)⁻¹ * z) = z
            rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
        · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
          have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
          have hn : ‖(t : ℂ) * w‖ = t := by
            rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          refine ⟨?_, ?_⟩
          · rw [mem_ball_zero_iff]
            exact hn.trans_lt ht.2
          · intro h0
            have h0' : (t : ℂ) * w = 0 := h0
            rw [h0', norm_zero] at hn
            exact ht.1.ne hn
      rw [e]
      exact ((isConnected_Ioo hε).prod (isConnected_sphere
        (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)).image _
          (by fun_prop)
    · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      refine ⟨ball x (min ε ‖x‖), isOpen_ball, mem_ball_self (lt_min hε hx'),
        (ball_subset_ball (min_le_left _ _)).trans hεW, ?_⟩
      rw [inter_eq_left.2]
      · exact (convex_ball x _).isConnected ⟨x, mem_ball_self (lt_min hε hx')⟩
      · rintro z hz rfl
        have := (mem_ball.1 hz).trans_le (min_le_right _ _)
        rw [dist_zero_left] at this
        exact lt_irrefl _ this

/-- Thin (empty) complement of a normed space. -/
theorem p1ohThin_univ_normed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    P1ohThin (univ : Set V) where
  isOpen := isOpen_univ
  conn x W hW hxW := by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW x hxW
    refine ⟨ball x ε, isOpen_ball, mem_ball_self hε, hεW, ?_⟩
    rw [inter_univ]
    exact (convex_ball x ε).isConnected ⟨x, mem_ball_self hε⟩

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Products of open sets with thin complement. -/
theorem P1ohThin.prod {R : Set X} {S : Set Y} (hR : P1ohThin R) (hS : P1ohThin S) :
    P1ohThin (R ×ˢ S) where
  isOpen := hR.isOpen.prod hS.isOpen
  conn x W hW hxW := by
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := isOpen_prod_iff.1 hW x.1 x.2 hxW
    obtain ⟨U', hU'o, hxU', hU'U, hU'c⟩ := hR.conn x.1 U hU hxU
    obtain ⟨V', hV'o, hxV', hV'V, hV'c⟩ := hS.conn x.2 V hV hxV
    refine ⟨U' ×ˢ V', hU'o.prod hV'o, ⟨hxU', hxV'⟩, (prod_mono hU'U hV'V).trans hUV, ?_⟩
    rw [prod_inter_prod]
    exact hU'c.prod hV'c

/-- Finite products of open sets with thin complement. -/
theorem P1ohThin.pi {ι : Type} [Finite ι] {Z : ι → Type} [∀ i, TopologicalSpace (Z i)]
    {R : ∀ i, Set (Z i)} (hR : ∀ i, P1ohThin (R i)) : P1ohThin (univ.pi R) where
  isOpen := isOpen_set_pi finite_univ fun i _ => (hR i).isOpen
  conn x W hW hxW := by
    classical
    obtain ⟨I, U, hU, hUW⟩ := isOpen_pi_iff.1 hW x hxW
    choose V hVo hxV hVU hVc using fun i => (hR i).conn (x i)
      (if i ∈ I then U i else univ) (by
        split_ifs with h
        · exact (hU i h).1
        · exact isOpen_univ) (by
        split_ifs with h
        · exact (hU i h).2
        · exact mem_univ _)
    refine ⟨univ.pi V, isOpen_set_pi finite_univ fun i _ => hVo i, fun i _ => hxV i,
      fun y hy => hUW fun i hi => ?_, ?_⟩
    · have h := hVU i (hy i (mem_univ i))
      rwa [if_pos (Finset.mem_coe.1 hi)] at h
    · rw [← pi_inter_distrib]
      exact isConnected_univ_pi.2 hVc

/-- Sums of open sets with thin complement. -/
theorem P1ohThin.sigma {ι : Type u} {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)]
    {R : Set (Σ i, Z i)} (hR : ∀ i, P1ohThin (Sigma.mk i ⁻¹' R)) : P1ohThin R where
  isOpen := isOpen_sigma_iff.2 fun i => (hR i).isOpen
  conn := by
    rintro ⟨i, x⟩ W hW hxW
    obtain ⟨V, hVo, hxV, hVW, hVc⟩ := (hR i).conn x _ (hW.preimage continuous_sigmaMk) hxW
    refine ⟨Sigma.mk i '' V, isOpenMap_sigmaMk _ hVo, ⟨x, hxV, rfl⟩, image_subset_iff.2 hVW, ?_⟩
    have e : Sigma.mk i '' V ∩ R = Sigma.mk i '' (V ∩ Sigma.mk i ⁻¹' R) :=
      (image_inter_preimage _ _ _).symm
    rw [e]
    exact hVc.image _ continuous_sigmaMk.continuousOn

/-- Thin complements along a homeomorphism. -/
theorem P1ohThin.homeo {R : Set Y} (hR : P1ohThin R) (e : X ≃ₜ Y) : P1ohThin (e ⁻¹' R) where
  isOpen := hR.isOpen.preimage e.continuous
  conn x W hW hxW := by
    obtain ⟨V, hVo, hxV, hVW, hVc⟩ := hR.conn (e x) (e.symm ⁻¹' W)
      (hW.preimage e.symm.continuous) (by rw [mem_preimage, e.symm_apply_apply]; exact hxW)
    refine ⟨e ⁻¹' V, hVo.preimage e.continuous, hxV, fun y hy => ?_, ?_⟩
    · have := hVW hy
      rwa [mem_preimage, e.symm_apply_apply] at this
    · rw [← preimage_inter, ← e.image_symm]
      exact hVc.image _ e.symm.continuous.continuousOn

end Par

/-! ## 2. The points of a splicing core over a parameter set with thin complement -/

section Core

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The points over `R` of `O = {(a, η) | a ∈ A, π_a η = η, ‖η‖ < r}` have thin complement in
`O`**, for `A` open, linear maps `π_a` with `π_a π_a = π_a` such that `a ↦ π_a η` is continuous on
`A` for every `η`, and `R` with thin complement in the parameter space. -/
theorem p1ohThin_core {O : Set (V × F)} {A : Set V} (hA : IsOpen A) (π : V → F →L[ℝ] F) {r : ℝ}
    (hO : ∀ q : V × F, q ∈ O ↔ q.1 ∈ A ∧ π q.1 q.2 = q.2 ∧ ‖q.2‖ < r)
    (hid : ∀ a ∈ A, ∀ x, π a (π a x) = π a x) (hc : ∀ x, ContinuousOn (fun a => π a x) A)
    {R : Set V} (hR : P1ohThin R) : P1ohThin {q : O | q.1.1 ∈ R} where
  isOpen := hR.isOpen.preimage (continuous_fst.comp continuous_subtype_val)
  conn := by
    rintro ⟨⟨a₀, x₀⟩, hq⟩ W hW hqW
    obtain ⟨ha₀, hx₀, hr₀⟩ := (hO _).1 hq
    change a₀ ∈ A at ha₀
    change π a₀ x₀ = x₀ at hx₀
    change ‖x₀‖ < r at hr₀
    obtain ⟨W', hW'o, hW'⟩ := isOpen_induced_iff.1 hW
    have hqW' : (a₀, x₀) ∈ W' := by rw [← hW'] at hqW; exact hqW
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW'o _ hqW'
    -- the section `a ↦ (a, π_a x₀)` near `a₀`
    have hc₀ : ContinuousAt (fun a => π a x₀) a₀ := (hc x₀).continuousAt (hA.mem_nhds ha₀)
    have hev : ∀ᶠ a in 𝓝 a₀, a ∈ A ∧ ‖π a x₀‖ < r ∧ dist (π a x₀) x₀ < ε / 2 ∧
        dist a a₀ < ε := by
      have h1 : ∀ᶠ a in 𝓝 a₀, ‖π a x₀‖ < r :=
        hc₀.norm.eventually (Iio_mem_nhds (by change ‖π a₀ x₀‖ < r; rw [hx₀]; exact hr₀))
      have h2 : ∀ᶠ a in 𝓝 a₀, dist (π a x₀) x₀ < ε / 2 := by
        have := hc₀.eventually (ball_mem_nhds (π a₀ x₀) (half_pos hε))
        rwa [hx₀] at this
      filter_upwards [hA.mem_nhds ha₀, h1, h2, ball_mem_nhds a₀ hε] with a e1 e2 e3 e4
      exact ⟨e1, e2, e3, e4⟩
    obtain ⟨N, hN, hNo, ha₀N⟩ := _root_.eventually_nhds_iff.1 hev
    obtain ⟨V', hV'o, ha₀V', hV'N, hV'c⟩ := hR.conn a₀ N hNo ha₀N
    have hsO : ∀ a ∈ V', (a, π a x₀) ∈ O := fun a ha =>
      (hO _).2 ⟨(hN a (hV'N ha)).1, hid a (hN a (hV'N ha)).1 x₀, (hN a (hV'N ha)).2.1⟩
    -- the neighbourhood: `a ∈ V'`, `‖η - π_a x₀‖ < ε/2`
    set G : Set O := {q | q.1.1 ∈ V' ∧ dist q.1.2 (π q.1.1 x₀) < ε / 2} with hG
    have hGo : IsOpen G := by
      have hf : ContinuousOn (fun q : O => dist q.1.2 (π q.1.1 x₀)) {q : O | q.1.1 ∈ V'} := by
        have h1 : ContinuousOn (fun q : O => q.1.2) {q : O | q.1.1 ∈ V'} := by fun_prop
        exact continuous_dist.comp_continuousOn (h1.prodMk
          ((hc x₀).comp (continuous_fst.comp continuous_subtype_val).continuousOn
            fun q hq => (hN _ (hV'N hq)).1))
      exact hf.isOpen_inter_preimage
        (hV'o.preimage (continuous_fst.comp continuous_subtype_val)) (isOpen_Iio (a := ε / 2))
    refine ⟨G, hGo, ⟨ha₀V', ?_⟩, ?_, ?_⟩
    · change dist x₀ (π a₀ x₀) < ε / 2
      rw [hx₀, dist_self]
      exact half_pos hε
    · rintro ⟨⟨a, x⟩, hax⟩ ⟨haV', hx⟩
      rw [← hW']
      refine hεW ?_
      change (a, x) ∈ ball (a₀, x₀) ε
      rw [mem_ball, Prod.dist_eq]
      refine max_lt (hN a (hV'N haV')).2.2.2 ?_
      have h1 := dist_triangle x (π a x₀) x₀
      have h2 := (hN a (hV'N haV')).2.2.1
      change dist x (π a x₀) < ε / 2 at hx
      linarith
    · -- the section over `V' ∩ R`
      set s : V → V × F := fun a => (a, π a x₀) with hs
      set S : Set O := {q | q.1 ∈ s '' (V' ∩ R)} with hSdef
      have hsc : ContinuousOn s (V' ∩ R) := continuousOn_id.prodMk
        ((hc x₀).mono fun a ha => (hN a (hV'N ha.1)).1)
      have hSc : IsConnected S := by
        have hS1 : IsConnected (s '' (V' ∩ R)) := hV'c.image s hsc
        have hsub : s '' (V' ∩ R) ⊆ O := by
          rintro _ ⟨a, ha, rfl⟩
          exact hsO a ha.1
        have e : (Subtype.val : O → V × F) '' S = s '' (V' ∩ R) := by
          ext q
          exact ⟨fun ⟨q', hq', h⟩ => h ▸ hq', fun h => ⟨⟨q, hsub h⟩, h, rfl⟩⟩
        refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.1
          (e ▸ hS1.isPreconnected)⟩
        obtain ⟨q, hq⟩ := hS1.nonempty
        exact ⟨⟨q, hsub hq⟩, hq⟩
      obtain ⟨p₀, hp₀⟩ := hSc.nonempty
      have hSG : S ⊆ G ∩ {q : O | q.1.1 ∈ R} := by
        rintro ⟨q, hqO⟩ ⟨a, ha, rfl⟩
        exact ⟨⟨ha.1, by change dist (π a x₀) (π a x₀) < _; rw [dist_self]; exact half_pos hε⟩,
          ha.2⟩
      refine ⟨⟨p₀, hSG hp₀⟩, isPreconnected_of_forall p₀ ?_⟩
      rintro ⟨⟨a, x⟩, hax⟩ ⟨⟨haV', hx⟩, haR⟩
      change a ∈ V' at haV'
      change dist x (π a x₀) < ε / 2 at hx
      change a ∈ R at haR
      obtain ⟨haA, hpx, hrx⟩ := (hO _).1 hax
      change a ∈ A at haA
      change π a x = x at hpx
      change ‖x‖ < r at hrx
      -- the segment from `(a, π_a x₀)` to `(a, x)`
      have hsegO : ∀ t : unitInterval,
          (a, π a x₀ + (t : ℝ) • (x - π a x₀)) ∈ O := fun t => by
        refine (hO _).2 ⟨haA, ?_, ?_⟩
        · change π a (π a x₀ + (t : ℝ) • (x - π a x₀)) = _
          rw [map_add, map_smul, map_sub, hid a haA, hpx]
        · have := (convex_ball (0 : F) r).add_smul_sub_mem
            (mem_ball_zero_iff.2 (hN a (hV'N haV')).2.1) (mem_ball_zero_iff.2 hrx) t.2
          exact mem_ball_zero_iff.1 this
      let c : unitInterval → O := fun t => ⟨_, hsegO t⟩
      have hcc : Continuous c := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      have hc0 : c 0 = ⟨s a, hsO a haV'⟩ := Subtype.ext (by simp [c, hs])
      have hc1 : c 1 = ⟨(a, x), hax⟩ := Subtype.ext (by simp [c])
      have hcG : range c ⊆ G ∩ {q : O | q.1.1 ∈ R} := by
        rintro _ ⟨t, rfl⟩
        refine ⟨⟨haV', ?_⟩, haR⟩
        change dist (π a x₀ + (t : ℝ) • (x - π a x₀)) (π a x₀) < ε / 2
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg t.2.1]
        rw [dist_eq_norm] at hx
        exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hx
      refine ⟨S ∪ range c, union_subset hSG hcG, Or.inl hp₀, Or.inr ⟨1, hc1⟩, ?_⟩
      exact hSc.isPreconnected.union _ (⟨a, ⟨haV', haR⟩, rfl⟩ : (⟨s a, hsO a haV'⟩ : O) ∈ S)
        ⟨0, hc0⟩ (isPreconnected_range hcc)

/-- `p1ohThin_core` on `ULift O`. -/
theorem p1ohThin_core_up {O : Set (V × F)} {A : Set V} (hA : IsOpen A) (π : V → F →L[ℝ] F)
    {r : ℝ} (hO : ∀ q : V × F, q ∈ O ↔ q.1 ∈ A ∧ π q.1 q.2 = q.2 ∧ ‖q.2‖ < r)
    (hid : ∀ a ∈ A, ∀ x, π a (π a x) = π a x) (hc : ∀ x, ContinuousOn (fun a => π a x) A)
    {R : Set V} (hR : P1ohThin R) : P1ohThin {q : ULift.{1} O | q.down.1.1 ∈ R} :=
  (p1ohThin_core hA π hO hid hc hR).homeo Homeomorph.ulift

end Core

/-! ## 3. The nodal charts -/

section Charts

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The glued points `a ≠ 0` of the chart `N_s`** have thin complement. -/
theorem p1ohThin_N {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0)
    (r : ℝ) :
    P1ohThin {q : ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) | q.down.1.1 ≠ 0} := by
  refine p1ohThin_core_up (A := {a : ℂ | ‖a‖ < saA1 hG})
    (isOpen_lt continuous_norm continuous_const)
    (fun a => p1NProj hA δ h0 hmono hD hG hσ hβ a) (r := r)
    (fun q => mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ)
    (fun a ha x => ?_) (fun x => ?_) p1ohThin_ne_zero
  · exact DFunLike.congr_fun (p1NProj_idem hA δ h0 hmono hD hG hσ hβ ha) x
  · have h := (p1NProj_isScSmooth hA δ h0 hmono hD hG hσ hδ0 hβ 0).isSc0.continuousOn_base
    exact h.comp (f := fun a : ℂ => (a, x)) (by fun_prop) fun a ha => ha

/-- The parameters of a tree chart with every gluing parameter `≠ 0`. -/
theorem p1ohThin_pi (k : ℕ) : P1ohThin {a : Fin k → ℂ | ∀ i, a i ≠ 0} := by
  have h := P1ohThin.pi (ι := Fin k) (fun _ => p1ohThin_ne_zero)
  convert h using 1
  ext a
  simp

/-- **The glued points of the cut chart at `D₁₂₃`** have thin complement, for every open
parameter region `Λ₀` of the marked point. -/
theorem p1ohThin_T (C : NTChart sphTree2 ntCentre2) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (κ₀ : ℂ)
    (r ρ : ℝ) :
    P1ohThin {q : ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ) | ∀ i, q.down.1.1.2 i ≠ 0} := by
  have hR : P1ohThin ((univ : Set ℂ) ×ˢ {a : Fin sphTree2.k → ℂ | ∀ i, a i ≠ 0}) :=
    p1ohThin_univ_normed.prod (p1ohThin_pi _)
  have h := p1ohThin_core_up
    (A := {p : ℂ × (Fin sphTree2.k → ℂ) | κ₀ + p.1 ∈ Λ₀ ∧ ‖p.2‖ < ntSpA1 C ∧
      ‖p.2‖ < saA1 (p1nb_glueCharts C) ∧ ‖p.2‖ < ρ})
    ((hΛ.preimage (continuous_const.add continuous_fst)).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        ((isOpen_lt continuous_snd.norm continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const))))
    (fun p => ntProj C hβ p.2) (r := r) (O := p1t1O C hβ Λ₀ κ₀ r ρ)
    (fun q => ?_) (fun p hp x => ?_) (fun x => ?_) hR
  · convert h using 1
    ext q
    simp
  · change (q ∈ p1tuO C hβ Λ₀ κ₀ r ∧ ‖q.1.2‖ < ρ) ↔ _
    have h1 : q ∈ p1tuO C hβ Λ₀ κ₀ r ↔ κ₀ + q.1.1 ∈ Λ₀ ∧ (‖q.1.2‖ < ntSpA1 C ∧
        ntProj C hβ q.1.2 q.2 = q.2 ∧ ‖q.2‖ < r) ∧ ‖q.1.2‖ < saA1 (p1nb_glueCharts C) := by
      rw [p1tuO_mem_iff C hβ, ntO_mem_iff C hβ]
    rw [h1]
    simp only [mem_ofPred_eq]
    tauto
  · exact DFunLike.congr_fun (ntProj_idem C hβ hp.2.1) x
  · have h := (ntProj_isScSmooth C hβ 0).isSc0.continuousOn_base
    exact h.comp (f := fun p : ℂ × (Fin sphTree2.k → ℂ) => (p.2, x)) (by fun_prop)
      fun p hp => hp.2.1

/-- **The points of the corner chart with both gluing parameters `≠ 0`** have thin
complement. -/
theorem p1ohThin_C (C : NTChart chain3 ntCentre3) (r : ℝ) :
    P1ohThin {q : ULift.{1} (p1cuO C hβ r) | q.down.1.1.1 ≠ 0 ∧ q.down.1.1.2 ≠ 0} := by
  refine p1ohThin_core_up (R := {a : ℂ | a ≠ 0} ×ˢ {a : ℂ | a ≠ 0})
    (A := {p : ℂ × ℂ | ‖p‖ < ntSpA1 C ∧ ‖p‖ < p1cuRho C})
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_norm continuous_const))
    (fun p => ntProj C hβ (p1ccrPar p)) (r := r) (O := p1cuO C hβ r)
    (fun q => ?_) (fun p hp x => ?_) (fun x => ?_) (p1ohThin_ne_zero.prod p1ohThin_ne_zero)
  · rw [p1cuO_mem_iff C hβ]
    simp only [mem_ofPred_eq]
    tauto
  · exact DFunLike.congr_fun (ntProj_idem C hβ (a := p1ccrPar p)
      (by rw [LinearIsometryEquiv.norm_map]; exact hp.1)) x
  · have h := (ntProj_isScSmooth C hβ 0).isSc0.continuousOn_base
    exact h.comp (f := fun p : ℂ × ℂ => (p1ccrPar p, x)) (by fun_prop) fun p hp => by
      change ‖p1ccrPar p‖ < _
      rw [LinearIsometryEquiv.norm_map]
      exact hp.1

end Charts

end GWMemoir
