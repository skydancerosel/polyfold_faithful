import GWMemoir.G3E1
import GWMemoir.G1YD2
import GWMemoir.G2E5

/-!
# Flat maps of a torus into an M-polyfold

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.3.2 and 2.3.8 and
Definition 9.1.2, for maps of a torus `Q = E/Λ` which are affine in charts.

* `g3eOp`: a linear map `A : E → W₀` on a finite-dimensional `E` with smooth values is an
  sc-operator from the constant sc-structure.
* **`G3eFlat P s`**: near every point `π e₀` the map `s : Q → X` is `π e ↦ c₀ + A e` in a chart of
  the M-polyfold, with `c₀` and all `A e` smooth and `A` with a continuous linear left inverse.
* `G3eFlat.smooth`: such a continuous map is sc-smooth; `G3eFlat.comp`, `G3eFlat.of_comp`: the
  property along local sc-diffeomorphisms.
* **`g3e_quot_flat`**: for the quotient `O/Λ` of a set of pairs `(p, v)` by the constant sections
  with values in `Λ`, the map `π e ↦ [(p, e)]` is flat.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.MPolyfold

universe u v

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Linear maps with smooth values -/

section Op

variable {W : ScBanach} (A : E →L[ℝ] W 0) (hA : ∀ e, A e ∈ W.smooth)

include hA in
theorem g3e_exists_lvl (m : ℕ) : ∃ B : E →L[ℝ] W m, ∀ e, W.toBase m (B e) = A e := by
  have hr : ∀ e, A e ∈ LinearMap.range (W.toBase m : W m →ₗ[ℝ] W 0) := fun e =>
    (W.mem_smooth_iff).1 (hA e) m
  let j := LinearEquiv.ofInjective (W.toBase m : W m →ₗ[ℝ] W 0) (W.toBase_injective m)
  let B : E →ₗ[ℝ] W m := j.symm.toLinearMap.comp ((A : E →ₗ[ℝ] W 0).codRestrict _ hr)
  refine ⟨LinearMap.toContinuousLinearMap B, fun e => ?_⟩
  have h := j.apply_symm_apply ⟨A e, hr e⟩
  exact congrArg Subtype.val h

/-- **A linear map on `E` with smooth values as an sc-operator** from the constant sc-structure. -/
def g3eOp : ScOperator (ScBanach.const E) W where
  lvl m := (g3e_exists_lvl A hA m).choose
  incl_comm m x := by
    refine W.toBase_injective m ?_
    rw [← ScScale.toBase_succ]
    exact ((g3e_exists_lvl A hA (m + 1)).choose_spec x).trans
      ((g3e_exists_lvl A hA m).choose_spec x).symm

theorem g3eOp_zero (e : E) : g3eOp A hA 0 e = A e := (g3e_exists_lvl A hA 0).choose_spec e

include hA in
/-- **An affine map with smooth values is sc-smooth.** -/
theorem g3e_affine_smooth {c₀ : W 0} (hc : c₀ ∈ W.smooth) :
    IsScSmoothRetractMap (ScBanach.const E) univ univ W univ univ (fun e : E => A e + c₀) := by
  have h1 : IsScSmooth (E := ScBanach.const E) (F := W) univ (fun e : E => A e + c₀) := by
    have h2 : IsScSmooth (E := ScBanach.const E) (F := W) univ (g3eOp A hA 0) :=
      (g3eOp A hA).isScSmooth (isScDomain_univ _)
    have h3 := IsScSmooth.comp (isScDomain_univ (ScBanach.const E)) (isScDomain_univ W)
      (isScSmooth_add_const hc (isScDomain_univ W)) h2 (mapsTo_univ _ _)
    exact IsScSmooth.congr (isScDomain_univ _)
      (fun e _ => congrArg (· + c₀) (g3eOp_zero A hA e)) h3
  refine (isScSmoothRetractMap_iff_exists (isScRetract_univ _)).2
    ⟨mapsTo_univ _ _, ScRetraction.id
      ⟨isPartialQuadrant_univ _, univ, isOpen_univ, (inter_univ _).symm⟩, ?_, h1⟩
  exact image_id _

end Op

/-! ## 2. Flat maps -/

section Flat

variable {L : TorusLattice E} [Fact L.Cocompact]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}

variable (P) in
/-- **A flat map of the torus `E/Λ` into an M-polyfold**: continuous, and near every point `π e₀`
the affine map `e ↦ c₀ + A e` in a chart. -/
def G3eFlat (s : TorusQ L → X) : Prop :=
  Continuous s ∧ ∀ e₀ : E, ∃ (φ : MChart X) (_ : P.IsChart φ) (A : E →L[ℝ] φ.model.E 0)
    (c₀ : φ.model.E 0) (l : φ.model.E 0 →L[ℝ] E) (ρ : ℝ), 0 < ρ ∧ (∀ e, l (A e) = e) ∧
      c₀ ∈ φ.model.E.smooth ∧ (∀ e, A e ∈ φ.model.E.smooth) ∧
      ∀ e ∈ Metric.ball e₀ ρ, s (torusPi L e) ∈ φ.source ∧ φ (s (torusPi L e)) = c₀ + A e

/-- **Flat maps are sc-smooth.** -/
theorem G3eFlat.smooth {s : TorusQ L → X} (h : G3eFlat P s) : (g1wTP L).IsScSmoothMap P s := by
  refine IsScSmoothOn.of_exists_charts isOpen_univ h.1.continuousOn fun m _ => ?_
  obtain ⟨e₀, rfl⟩ := torus_pi_surjective L m
  obtain ⟨φ, hφ, A, c₀, l, ρ₀, hρ₀, -, hc, hAs, hA⟩ := h.2 e₀
  set ρ := min ρ₀ (1 / 4) with hρdef
  have hρ : ρ ≤ 1 / 4 := min_le_right _ _
  have hρ0 : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hq : ∀ e ∈ Metric.ball e₀ ρ, ‖e - e₀‖ < 1 / 4 := fun e he => by
    rw [Metric.mem_ball, dist_eq_norm] at he
    exact he.trans_le hρ
  set κ := torusLift L (torusPi L e₀) - e₀ with hκ
  have hVo : IsOpen (torusPi L '' Metric.ball e₀ ρ) := torus_isOpenMap_pi L _ Metric.isOpen_ball
  have hs : ∀ e ∈ Metric.ball e₀ ρ, s (torusPi L e) ∈ φ.source ∧
      φ (s (torusPi L e)) = c₀ + A e := fun e he =>
    hA e (Metric.ball_subset_ball (min_le_left _ _) he)
  refine ⟨g1wTCh L (torusPi L e₀), φ, torusPi L '' Metric.ball e₀ ρ, isChart_g1wTCh L _, hφ, hVo,
    mem_image_of_mem _ (Metric.mem_ball_self hρ0), ?_, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨mem_univ _, (g1wTCh_pi_near L (hq e he)).1⟩
  · rintro _ ⟨e, he, rfl⟩
    exact (hs e he).1
  have hc' : c₀ - A κ ∈ φ.model.E.smooth := Submodule.sub_mem _ hc (hAs κ)
  have h1 := (g3e_affine_smooth A hAs hc').restrict (isScRetract_univ _)
    (W := g1wTCh L (torusPi L e₀) '' (torusPi L '' Metric.ball e₀ ρ))
  rw [univ_inter] at h1
  have key : ∀ z ∈ g1wTCh L (torusPi L e₀) '' (torusPi L '' Metric.ball e₀ ρ),
      A z + (c₀ - A κ) = φ (s ((g1wTCh L (torusPi L e₀)).symm z)) ∧
        φ (s ((g1wTCh L (torusPi L e₀)).symm z)) ∈ φ.model.O := by
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    have h2 := g1wTCh_pi_near L (hq e he)
    have h3 : (g1wTCh L (torusPi L e₀)).symm (g1wTCh L (torusPi L e₀) (torusPi L e)) =
        torusPi L e := (g1wTCh L (torusPi L e₀)).symm_apply_apply h2.1
    refine ⟨?_, ?_⟩
    · rw [h3, (hs e he).2]
      have h4 : (g1wTCh L (torusPi L e₀) (torusPi L e) : E) = e + κ := h2.2
      have h5 : A (g1wTCh L (torusPi L e₀) (torusPi L e)) = A e + A κ :=
        (congrArg A h4).trans (map_add A e κ)
      rw [h5]; abel
    · rw [h3]; exact φ.mapsTo_model _ (hs e he).1
  refine IsScSmoothRetractMap.mono_target (O' := univ)
    ⟨mapsTo_univ _ _, (h1.congr fun z hz => (key z hz).1).comp_isScSmooth⟩ fun z hz => (key z hz).2

/-- **Flatness goes forward along a local sc-diffeomorphism.** -/
theorem G3eFlat.comp {s : TorusQ L → X} (h : G3eFlat P s) {f : X → Y}
    (hf : P.IsLocalScDiffeo Q f) : G3eFlat Q (f ∘ s) := by
  refine ⟨hf.continuous.comp h.1, fun e₀ => ?_⟩
  obtain ⟨φ, hφ, A, c₀, l, ρ, hρ, hl, hc, hAs, hA⟩ := h.2 e₀
  obtain ⟨U, V, g, hxU, hd⟩ := hf (s (torusPi L e₀))
  obtain ⟨ρ', hρ', hb⟩ := Metric.isOpen_iff.1
    (hd.isOpen_source.preimage (h.1.comp (torus_continuous_pi L))) e₀ hxU
  refine ⟨transportChart hd.symm φ, transportChart_isChart hd.symm hφ, A, c₀, l, min ρ ρ',
    lt_min hρ hρ', hl, hc, hAs, fun e he => ?_⟩
  have h1 := hA e (Metric.ball_subset_ball (min_le_left _ _) he)
  have h2 : s (torusPi L e) ∈ U := hb (Metric.ball_subset_ball (min_le_right _ _) he)
  refine ⟨⟨hd.mapsTo h2, ?_⟩, ?_⟩
  · change g (f (s (torusPi L e))) ∈ φ.source
    rw [hd.left_inv _ h2]; exact h1.1
  · change φ (g (f (s (torusPi L e)))) = _
    rw [hd.left_inv _ h2]; exact h1.2

/-- **Flatness goes back along a local sc-diffeomorphism.** -/
theorem G3eFlat.of_comp {s : TorusQ L → X} (hs : Continuous s) {f : X → Y}
    (hf : P.IsLocalScDiffeo Q f) (h : G3eFlat Q (f ∘ s)) : G3eFlat P s := by
  refine ⟨hs, fun e₀ => ?_⟩
  obtain ⟨φ, hφ, A, c₀, l, ρ, hρ, hl, hc, hAs, hA⟩ := h.2 e₀
  obtain ⟨U, V, g, hxU, hd⟩ := hf (s (torusPi L e₀))
  obtain ⟨ρ', hρ', hb⟩ := Metric.isOpen_iff.1
    (hd.isOpen_source.preimage (hs.comp (torus_continuous_pi L))) e₀ hxU
  refine ⟨transportChart hd φ, transportChart_isChart hd hφ, A, c₀, l, min ρ ρ',
    lt_min hρ hρ', hl, hc, hAs, fun e he => ?_⟩
  have h1 := hA e (Metric.ball_subset_ball (min_le_left _ _) he)
  have h2 : s (torusPi L e) ∈ U := hb (Metric.ball_subset_ball (min_le_right _ _) he)
  exact ⟨⟨h2, h1.1⟩, h1.2⟩

end Flat

/-! ## 3. The constants in a quotient by the constants with values in `Λ` -/

section Quot

theorem g3e_pair_smooth {W : ScBanach} (p : ℂ) {w : W 0} (hw : w ∈ W.smooth) :
    ((p, w) : ((ScBanach.const ℂ).prod W) 0) ∈ ((ScBanach.const ℂ).prod W).smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun m => ?_
  obtain ⟨v, hv⟩ := (ScScale.mem_smooth_iff _).1 hw m
  refine ⟨((p : ℂ), v), ?_⟩
  rw [ScBanach.prod_toBase]
  exact Prod.ext (ScBanach.constScale_toBase ℂ m p) hv

variable {L : TorusLattice E} [Fact L.Cocompact]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : SectionsDense A δ h0 hmono}

local notation "SE" => sectionSc A δ h0 hmono hD

/-- The point `(p, e)`, `e ∈ E` a constant section. -/
def g3eCst {O : Set (((ScBanach.const ℂ).prod SE) 0)} {p : ℂ}
    (hp : ∀ e : E, (p, g1yd_cst hD e) ∈ O) (e : E) : ULift.{1} O :=
  ULift.up ⟨(p, g1yd_cst hD e), hp e⟩

/-- **A map `s : E/Λ → O/Λ` with `s(π e) = [(p, e)]` is flat.** -/
theorem g3e_quot_flat {C O : Set (((ScBanach.const ℂ).prod SE) 0)}
    (hO : ∀ (p : ℂ) (v : SE 0) (c : E), (p, v) ∈ O → (p, v + g1yd_cst hD c) ∈ O)
    (hOr : IsScRetract ((ScBanach.const ℂ).prod SE) C O) (o₀ : O) {p : ℂ}
    (hp : ∀ e : E, (p, g1yd_cst hD e) ∈ O) {s : TorusQ L → G1ydQ (g1ydCst L hO)}
    (hs : ∀ e, s (torusPi L e) = g1ydP (g1ydCst L hO) (g3eCst hp e)) :
    G3eFlat (g1ydPoly (g1ydCst L hO) hOr o₀) s := by
  have hcst : Continuous (g3eCst hp) :=
    continuous_uliftUp.comp (Continuous.subtype_mk (continuous_const.prodMk
      (LinearMap.continuous_of_finiteDimensional (g1yd_cst hD))) _)
  have hcont : Continuous s := by
    refine (((torus_isOpenMap_pi L).isQuotientMap (torus_continuous_pi L)
      (torus_pi_surjective L)).continuous_iff).2 ?_
    have : s ∘ torusPi L = g1ydP (g1ydCst L hO) ∘ g3eCst hp := funext hs
    rw [this]
    exact (g1ydP_continuous _).comp hcst
  refine ⟨hcont, fun e₀ => ?_⟩
  obtain ⟨U, V, g, hxU, hd⟩ := g1ydP_isLocalScDiffeo (g1ydCst L hO) hOr o₀ (g3eCst hp e₀)
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (hd.isOpen_source.preimage hcst) e₀ hxU
  let B : E →L[ℝ] ((ScBanach.const ℂ).prod SE) 0 :=
    (ContinuousLinearMap.inr ℝ ℂ (SE 0)).comp (LinearMap.toContinuousLinearMap (g1yd_cst hD))
  have hφ : (saUPolyR hOr o₀).IsChart (saURetractChart hOr o₀) :=
    (saUPolyR hOr o₀).isChart_of_mem (mem_singleton _)
  refine ⟨transportChart hd.symm (saURetractChart hOr o₀), transportChart_isChart hd.symm hφ, B,
    ((p, 0) : ((ScBanach.const ℂ).prod SE) 0), (gwIsoMix_evalCLM hD (pt 0)).comp
      (ContinuousLinearMap.snd ℝ ℂ (SE 0)), ρ, hρ, fun e => ?_, ?_, fun e => ?_, fun e he => ?_⟩
  · exact congrFun (g1yd_eta_cst hD e) (pt 0)
  · exact g3e_pair_smooth p (Submodule.zero_mem _)
  · exact g3e_pair_smooth 0 (g1yd_cst_mem_smooth hD e)
  · have h2 : g3eCst hp e ∈ U := hb he
    rw [hs]
    refine ⟨⟨hd.mapsTo h2, mem_univ _⟩, ?_⟩
    change saURetractChart hOr o₀ (g (g1ydP (g1ydCst L hO) (g3eCst hp e))) = _
    rw [hd.left_inv _ h2]
    exact Prod.ext (add_zero p).symm (zero_add _).symm

end Quot

end GWMemoir
