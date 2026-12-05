import GWMemoir.TorusTarget
import GWMemoir.IndexOkProj
import GWMemoir.SaGoodLoc
import GWMemoir.AreaHReg
import GWMemoir.AreaPoinc
import GWMemoir.GwIsoUnifReg

/-!
# The maps `π ∘ ξ` from the three-pointed sphere into the flat torus as stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4
(pp. 3–4) and the space `H^{3,δ₀}_c(S, u*TQ)` of §3.1 (p. 66), for the target `Q = E / Λ` of
`GWMemoir.TorusTarget` (flat `ω₀`, constant `J₀`) and the domain `sphere3` (three marked points,
no nodes).

A point `x` of level `0` of `H^{3,δ₀}_c(S², u*TQ)` along a constant map (`secSc`) is read through
its continuous section `ξ_x : S² → E` (`torusEta`, from `iok_exists_rep`).  The map
`π ∘ ξ_x : S² → T^{2n}` is the map `exp_u(ξ)` of the memoir for the local addition of the flat
torus (translation), with the base point absorbed in `ξ` (the constant sections lie in `secSc`).

## What is formalized

* `torus_chart_pi_near`: the chart of `Q` at `π z₀` is the translation `v ↦ v + (ẑ₀ − z₀)` near
  `z₀`; `torus_hasMFDerivAt_pi`: `π : E → Q` has derivative the identity at every point.
* **`torus_isHlocNear`**: a map `f : S → E` of local class `H^k` at `y` (`SobInvHloc`) gives
  `π ∘ f` of class `H^k_loc` at `y` (`IsHlocNear`, read in the chart of `Q`).
* `flatOmega`: the constant form `ω₀` on the model space `E`; **`torus_area_comp`**:
  `area_{ω₀}(π ∘ f) = area_{ω₀}(f)`; **`torus_area_eq_zero`**: it vanishes for `C¹` maps `f`
  (`NodalSurface.area_eq_zero_of_C1`).
* `torus_sobInvHloc_disc`, **`torus_sobInvHloc`**: a continuous section represented in the block
  space of `sphere3` is of local class `H³` at every point.
* **`torusStableMap`**: `π ∘ ξ_x` as a stable map of class `(3, d)` into `(T^{2n}, ω₀)`, for every
  `x`; `torusEta_cst`: `ξ` of the constant section `c` is the constant `c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### 1. The projection `π : E → Q` near a point -/

section Proj

variable (L : TorusLattice E)

lemma torus_lift_sub_mem (z₀ : E) : torusLift L (torusPi L z₀) - z₀ ∈ L.Λ := by
  rw [← torus_pi_eq_zero_iff, map_sub, torus_pi_lift, sub_self]

/-- **The chart of `Q` at `π z₀` is a translation near `z₀`.** -/
lemma torus_chart_pi_near {z₀ v : E} (hv : ‖v - z₀‖ < 1 / 4) :
    torusPi L v ∈ (torusChart L (torusPi L z₀)).source ∧
      torusChart L (torusPi L z₀) (torusPi L v) = v + (torusLift L (torusPi L z₀) - z₀) := by
  set k := torusLift L (torusPi L z₀) - z₀ with hkdef
  have hk : torusPi L k = 0 := (torus_pi_eq_zero_iff L k).2 (torus_lift_sub_mem L z₀)
  have hB : v + k ∈ torusB L (torusPi L z₀) := by
    rw [torusB, Metric.mem_ball, dist_eq_norm]
    have e : v + k - torusLift L (torusPi L z₀) = v - z₀ := by rw [hkdef]; abel
    rw [e]; exact hv
  have hπ : (torusSec L (torusPi L z₀)) (v + k) = torusPi L v := by
    change torusPi L (v + k) = torusPi L v
    rw [map_add, hk, add_zero]
  refine ⟨?_, ?_⟩
  · rw [← hπ]; exact (torusSec L _).map_source hB
  · rw [← hπ]; exact (torusSec L _).left_inv hB

/-- **`π : E → Q` has derivative the identity at every point** (its charts are translations). -/
lemma torus_hasMFDerivAt_pi (w : E) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (torusPi L) w (ContinuousLinearMap.id ℝ E) := by
  refine ⟨(torus_continuous_pi L).continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) w (torusPi L) =ᶠ[𝓝 w]
      fun v => v + (torusLift L (torusPi L w) - w) := by
    filter_upwards [Metric.ball_mem_nhds w (show (0 : ℝ) < 1 / 4 by norm_num)] with v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, Function.comp_apply]
    rw [torus_extChart]
    exact (torus_chart_pi_near L hv).2
  simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]
  exact (((hasFDerivAt_id w).add_const _).congr_of_eventuallyEq hev).hasFDerivWithinAt

/-- `T(π ∘ f) = T f` for `f` differentiable at `y`. -/
lemma torus_mfderiv_comp {m : ℕ} {X : NodalSurface m} {f : X.S → E} {y : X.S}
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f y) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (torusPi L ∘ f) y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y := by
  rw [((torus_hasMFDerivAt_pi L (f y)).comp y hf.hasMFDerivAt).mfderiv]
  rfl

end Proj

/-! ### 2. Local `H^k` through the chart of `Q` -/

section Hloc

variable (L : TorusLattice E)

lemma sobInvGood_add' {k : ℕ} {F G : ℝ × ℝ → ℝ} (hF : SobInvGood k F) (hG : SobInvGood k G) :
    SobInvGood k fun p => F p + G p := by
  obtain ⟨u, hu⟩ := hF
  obtain ⟨u', hu'⟩ := hG
  refine ⟨u + u', ?_⟩
  filter_upwards [val_add_ae u u', hu, hu'] with p h1 h2 h3
  rw [h1, h2, h3]

lemma sobInvGood_cut_const (k : ℕ) (c : ℝ) : SobInvGood k fun p => sobInv_χ p * c := by
  have hχc : HasCompactSupport sobInv_χ :=
    sobInv_isCompact_K.of_isClosed_subset (isClosed_tsupport _) sobInv_tsupport_χ
  exact sobInvGood_of
    ((sobInv_contDiff_χ.continuous.mul continuous_const).memLp_of_hasCompactSupport
    hχc.mul_right) (memH_cutoff_mul_const k 0 c)

/-- **`π ∘ f` is of class `H^k_loc` at `y`** (Definition 1.4, read in the chart of `Q` at
`π(f(y))`), for `f : S → E` of local class `H^k` at `y`, on a surface whose charts are onto `ℝ²`.
The chart of `Q` is a translation near `f(y)` (`torus_chart_pi_near`), and the cut-off of a
constant is of class `H^k`. -/
theorem torus_isHlocNear {m k : ℕ} (X : NodalSurface m)
    (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ) {f : X.S → E} {y : X.S}
    (h : SobInvHloc k f y) : X.IsHlocNear (E := E) k (torusPi L ∘ f) y := by
  set e := extChartAt 𝓘(ℝ, E2) y with hedef
  set g : E2 → E := f ∘ e.symm with hgdef
  set w := e y with hwdef
  have hgw : g w = f y := by
    simp only [hgdef, hwdef, hedef, Function.comp_apply, extChartAt_to_inv]
  obtain ⟨ρ, hρ, hρg⟩ := Metric.continuousAt_iff.1 h.1 (1 / 4) (by norm_num)
  set C := ‖(sobInv_LE2 : (ℝ × ℝ) →L[ℝ] E2)‖
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * C < ρ := by
    have ht : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_mul_const C).tendsto (0 : ℝ)
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ht (Iio_mem_nhds hρ)
  obtain ⟨ε, ⟨hgood, hs⟩, hε⟩ := ((h.2.and hsmall).and self_mem_nhdsWithin).exists
  have hε0 : (0 : ℝ) < ε := hε
  have hpt : ∀ p ∈ sobInv_K, ‖g (sobInv_pl sobInv_LE2 w ε p) - f y‖ < 1 / 4 := by
    intro p hp
    have h1 := sobInv_norm_pl_sub sobInv_LE2 w hp hε0.le
    have h2 := hρg (show dist (sobInv_pl sobInv_LE2 w ε p) w < ρ by
      rw [dist_eq_norm]; exact lt_of_le_of_lt h1 hs)
    rw [dist_eq_norm] at h2
    rw [← hgw]
    exact h2
  have hpl : ∀ p, X.place y ε p = sobInv_pl sobInv_LE2 w ε p := fun p => sobInv_place_eq X y ε p
  refine ⟨ε, hε0, fun p hp => ⟨by rw [hX]; trivial, ?_⟩, fun ℓ => ?_⟩
  · have hK : p ∈ sobInv_K := le_of_lt hp
    rw [extChartAt_source]
    change torusPi L (f (e.symm (X.place y ε p))) ∈ (torusChart L (torusPi L (f y))).source
    rw [hpl]
    exact (torus_chart_pi_near L (hpt p hK)).1
  · set k₀ := torusLift L (torusPi L (f y)) - f y
    have hF : (fun p : ℝ × ℝ => Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) *
        ℓ (extChartAt 𝓘(ℝ, E) ((torusPi L ∘ f) y)
          ((torusPi L ∘ f) ((extChartAt 𝓘(ℝ, E2) y).symm (X.place y ε p))))) =
        fun p => sobInv_cut sobInv_LE2 g ℓ w ε p + sobInv_χ p * ℓ k₀ := by
      funext p
      by_cases hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8
      · rw [torus_extChart]
        simp only [Function.comp_apply]
        rw [hpl]
        change _ * ℓ (torusChart L (torusPi L (f y)) (torusPi L (g (sobInv_pl sobInv_LE2 w ε p)))) =
          _
        rw [(torus_chart_pi_near L (hpt p hp.le)).2, map_add, mul_add]
        rfl
      · have h0 : Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by push Not at hp; linarith)
        simp only [sobInv_cut, sobInv_χ, h0, zero_mul, add_zero]
    rw [hF]
    exact (sobInvGood_add' (hgood ℓ) (sobInvGood_cut_const k (ℓ k₀))).memH

end Hloc

/-! ### 3. The area -/

section Area

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

/-- **The constant form `ω₀(v, w) = ⟪J₀ v, w⟫` on the model space `E`.** -/
def flatOmega : SymplecticForm E E where
  form _ := omega0 J₀
  antisymm _ := (torusOmega L J₀ hsq hskew).antisymm 0
  nondeg _ := (torusOmega L J₀ hsq hskew).nondeg 0
  smooth x₀ := by rw [inChart_model_space]; exact contDiffOn_const
  closed x₀ y _ a b c := by rw [inChart_model_space]; simp

/-- **The area of `π ∘ f` is that of `f`** (memoir Definition 1.4, `∫_C u*ω`): `ω₀` is the same
form in every chart and `T(π ∘ f) = T f`. -/
theorem torus_area_comp {m : ℕ} (X : NodalSurface m) {f : X.S → E}
    (hf : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E) f) (x : X.S) :
    X.area (torusOmega L J₀ hsq hskew) (torusPi L ∘ f) x = X.area (flatOmega L hsq hskew) f x := by
  unfold NodalSurface.area
  congr 1
  funext y
  congr 1
  funext z
  rw [torus_mfderiv_comp L (hf z)]
  rfl

/-- **The area of `π ∘ f` vanishes on every component** for `C¹` maps `f : S → E`. -/
theorem torus_area_eq_zero {m : ℕ} (X : NodalSurface m) {f : X.S → E}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 f) (x : X.S) :
    X.area (torusOmega L J₀ hsq hskew) (torusPi L ∘ f) x = 0 := by
  rw [torus_area_comp L hsq hskew X (hf.mdifferentiable one_ne_zero)]
  exact X.area_eq_zero_of_C1 _ hf x

end Area

/-! ### 4. Local `H³` of the sections of `H^{3,δ₀}_c` on `sphere3` -/

section Sec

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} {v : (blocks A δ h0 hmono) 0} {η : Section E sphere3}

/-- The class `SobInvAt` read in the chart at `c` gives `SobInvHloc` at the points of its
source. -/
lemma torus_sobInvHloc_of_chart {k : ℕ} {c y : S2} (hy : y ∈ (chartAt E2 c).source) {f : S2 → E}
    (h : SobInvAt sobInv_LE2 k (f ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c y)) :
    SobInvHloc k f y := by
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  exact (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).2 (by
    rw [gwIsoU_chart_coe, gwIsoU_chart_symm_coe]; exact h)

variable (A) in
/-- **Local `H³` from a disc block** of `sphere3`, at every point of the region where the
cut-off is `1`. -/
theorem torus_sobInvHloc_disc (hc : Continuous η) (hr : IsRep η v) (i : Fin A.nd)
    {p₁ : ℝ × ℝ} (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    SobInvHloc 3 η (sphere3.discPt (A.center i) (A.ε i) p₁) := by
  set c := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set g : E2 → E := η ∘ e.symm
  set z := e c
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  have hk : ∀ k, (H.val (discBlock v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      sobInv_cut sobInv_LE2 g (crdL k) z ε := fun k =>
    (hr.1 i k).trans (Eventually.of_forall fun p => by
      simp only [discRep, sobInv_cut, tcc_const, crdL_apply, NodalSurface.discPt,
        sobInv_place_eq]
      rfl)
  have hℓ : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut sobInv_LE2 g ℓ z ε) := fun ℓ =>
    saG_good_of_ae hd _ ((saG_val_sum hd Finset.univ (fun k => ℓ (Module.finBasis ℝ E k))
      (fun k => discBlock v i k) hk).trans (Eventually.of_forall fun p => by
        simp only [sobInv_cut, crdL_apply]
        rw [saG_clm_expand ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring))
  set w₁ := sobInv_pl sobInv_LE2 z ε p₁
  have hre : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut sobInv_LE2 g ℓ w₁ (ε * (1 / 16))) :=
    fun ℓ => saG_recentre (hℓ ℓ) hp₁
  have ht : e.target = univ := S2_target c
  have hcs : Continuous e.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) c
    rw [ht] at this
    exact continuousOn_univ.1 this
  have hAt : SobInvAt sobInv_LE2 3 g w₁ :=
    saG_sobInvAt_of_cut (hc.comp hcs).continuousAt (mul_pos (A.ε_pos i) (by norm_num)) hre
  have hy : sphere3.discPt c ε p₁ = e.symm w₁ := by
    simp only [NodalSurface.discPt, sobInv_place_eq]; rfl
  have hw₁ : w₁ ∈ e.target := by rw [ht]; trivial
  have hys : sphere3.discPt c ε p₁ ∈ (chartAt E2 c).source := by
    rw [hy, ← extChartAt_source (I := 𝓘(ℝ, E2))]
    exact e.map_target hw₁
  refine torus_sobInvHloc_of_chart hys ?_
  rw [hy]
  exact (congrArg (SobInvAt sobInv_LE2 3 g) (e.right_inv hw₁)).mpr hAt

variable (A) in
/-- **A continuous section represented in the block space of `sphere3` is of local class `H³` at
every point** (no nodes: the disc charts cover `S²`). -/
theorem torus_sobInvHloc (hc : Continuous η) (hr : IsRep η v) (y : sphere3.S) :
    SobInvHloc 3 η y := by
  have hnn := isEmpty_neck_of_nodes_empty (rfl : sphere3.nodes = ∅) A
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · exact torus_sobInvHloc_disc A hc hr i hp
  · exact (hnn.false j).elim

end Sec

/-! ### 5. The section `ξ_x` of a point of `H^{3,δ₀}_c(S², u*TQ)` -/

section Eta

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

lemma secSc_mem_sectionSpace (x : (secSc A δ h0 hmono) 0) :
    x.1 ∈ sectionSpace A δ h0 hmono :=
  (ScBanach.mem_levelSub _).1 x.2

/-- **The section `ξ_x : S² → E` represented by `x`** (continuous; `iok_exists_rep`). -/
def torusEta (x : (secSc A δ h0 hmono) 0) : Section E sphere3 :=
  (iok_exists_rep (secSc_mem_sectionSpace x)).choose

lemma torusEta_spec (x : (secSc A δ h0 hmono) 0) :
    IsContSection (fun _ => q) (torusEta x) ∧ IsRep (torusEta x) x.1 ∧
      MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E) (torusEta x) :=
  (iok_exists_rep (secSc_mem_sectionSpace x)).choose_spec

lemma torusEta_continuous (x : (secSc A δ h0 hmono) 0) : Continuous (torusEta x) :=
  continuous_of_isContSection (fun _ => rfl) (torusEta_spec x).1

/-- `ξ_x` is of local class `H³` at every point. -/
lemma torusEta_sobInvHloc (x : (secSc A δ h0 hmono) 0) (y : sphere3.S) :
    SobInvHloc 3 (torusEta x) y :=
  torus_sobInvHloc A (torusEta_continuous x) (torusEta_spec x).2.1 y

/-- `ξ_x` is `C¹` (`H³_loc ⊂ C¹`). -/
lemma torusEta_contMDiff (x : (secSc A δ h0 hmono) 0) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (torusEta x) := fun y =>
  sphere3.contMDiffAt_of_isHlocNear S2_target le_rfl (torusEta_continuous x)
    (isHlocNear_of_sobInvHloc sphere3 S2_target (torusEta_sobInvHloc x y))

/-- **Two points with the same section are equal.** -/
lemma torusEta_injective : Injective (torusEta (A := A) (δ := δ) (h0 := h0) (hmono := hmono)) :=
  fun x x' h => Subtype.ext (by
    have h1 := (torusEta_spec x).2.1
    have h2 := (torusEta_spec x').2.1
    rw [h] at h1
    exact isRep_unique rfl h1 h2)

/-- **The section of a constant section `c` is the constant `c`.** -/
lemma torusEta_cst (c : E) : torusEta (cstSc0 (A := A) δ h0 hmono c) = fun _ => c :=
  eq_of_isRep rfl (fun _ => rfl) (torusEta_spec _).1
    (fun _ => by simp only [tcc_const]; exact continuousAt_const)
    (torusEta_spec _).2.1 (isRep_constBlocks A c)

end Eta

/-! ### 6. The stable maps `π ∘ ξ_x` -/

section Stable

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

/-- **The map `π ∘ ξ_x : S² → T^{2n}` as a stable map of class `(3, d)`** (memoir Definition 1.4):
the domain is `sphere3` (no nodes, so the conditions at the nodal points are empty), the map is
continuous and of class `H³_loc` (`torus_isHlocNear`), its area vanishes (`torus_area_eq_zero`),
and `sphere3` has no unstable component. -/
def torusStableMap (x : (secSc A δ h0 hmono) 0) (d : ℝ) :
    StableMap (torusOmega L J₀ hsq hskew) 3 3 d where
  dom := sphere3
  u := torusPi L ∘ torusEta x
  continuous := (torus_continuous_pi L).comp (torusEta_continuous x)
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular y _ := torus_isHlocNear L sphere3 S2_target (torusEta_sobInvHloc x y)
  matching _ _ h := absurd h (Set.notMem_empty _)
  area_nonneg y := (torus_area_eq_zero L hsq hskew sphere3 (torusEta_contMDiff x) y).symm.le
  stable y h := absurd h (sphere3_not_unstable y)

lemma torusStableMap_dom (x : (secSc A δ h0 hmono) 0) (d : ℝ) :
    (torusStableMap L hsq hskew x d).dom = sphere3 := rfl

lemma torusStableMap_u (x : (secSc A δ h0 hmono) 0) (d : ℝ) :
    (torusStableMap L hsq hskew x d).u = torusPi L ∘ torusEta x := rfl

/-- **The area of `π ∘ ξ_x` vanishes on every component.** -/
theorem torusStableMap_area (x : (secSc A δ h0 hmono) 0) (y : sphere3.S) :
    sphere3.area (torusOmega L J₀ hsq hskew) (torusPi L ∘ torusEta x) y = 0 :=
  torus_area_eq_zero L hsq hskew sphere3 (torusEta_contMDiff x) y

/-- A continuous map of a connected space with values differing by lattice vectors is constant. -/
lemma torus_const_of_lattice {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → E}
    (hf : Continuous f) (hΛ : ∀ x y, f x - f y ∈ L.Λ) (x y : X) : f x = f y := by
  have hS : IsClopen {z | f z = f x} := by
    refine ⟨isClosed_eq hf continuous_const, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    filter_upwards [hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f z) one_pos)]
      with z' hz'
    have hz'' : f z' = f z := by
      by_contra hne
      have := L.sep _ (hΛ z' z) (sub_ne_zero.2 hne)
      rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hz'
      linarith
    exact hz''.trans hz
  have := hS.eq_univ ⟨x, rfl⟩
  have hy : y ∈ {z | f z = f x} := this ▸ mem_univ y
  exact hy.symm

/-- **Two points give the same map iff they differ by a constant lattice section**:
`π ∘ ξ_x = π ∘ ξ_{x'}` iff `x' = x + λ` for a `λ ∈ Λ`. -/
theorem torusU_eq_iff (x x' : (secSc A δ h0 hmono) 0) :
    torusPi L ∘ torusEta x = torusPi L ∘ torusEta x' ↔
      ∃ l ∈ L.Λ, x' = x + cstSc0 (A := A) δ h0 hmono l := by
  constructor
  · intro h
    have hΛ : ∀ y, torusEta x' y - torusEta x y ∈ L.Λ := fun y => by
      rw [← torus_pi_eq_zero_iff, map_sub]
      exact sub_eq_zero.2 (congrFun h y).symm
    set f : sphere3.S → E := fun y => torusEta x' y - torusEta x y
    have hf : Continuous f := (torusEta_continuous x').sub (torusEta_continuous x)
    have hc := torus_const_of_lattice L (X := S2) hf (fun a b => by
      have := sub_mem (hΛ a) (hΛ b); exact this)
    set l := f (pt 0)
    refine ⟨l, hΛ (pt 0), Subtype.ext ?_⟩
    have he : torusEta x' = torusEta x + fun _ => l := funext fun y => by
      have := hc y (pt 0)
      simp only [Pi.add_apply]
      change torusEta x' y = torusEta x y + f (pt 0)
      rw [← this]; simp [f]
    have hr := (torusEta_spec x).2.1.add (isRep_constBlocks A (δ := δ) (h0 := h0)
      (hmono := hmono) l)
    rw [← he] at hr
    exact isRep_unique rfl (torusEta_spec x').2.1 hr
  · rintro ⟨l, hl, rfl⟩
    funext y
    have hr := (torusEta_spec x).2.1.add (isRep_constBlocks A (δ := δ) (h0 := h0)
      (hmono := hmono) l)
    have he : torusEta (x + cstSc0 (A := A) δ h0 hmono l) = torusEta x + fun _ => l :=
      eq_of_isRep rfl (fun _ => rfl) (torusEta_spec _).1
        (fun z => by
          have h1 := ((torusEta_spec x).1 z).add (continuousAt_const (y := l))
          refine h1.congr (Eventually.of_forall fun z' => ?_)
          simp only [Pi.add_apply, map_add, tcc_const])
        (torusEta_spec _).2.1 hr
    simp only [Function.comp_apply, he, Pi.add_apply, map_add]
    rw [(torus_pi_eq_zero_iff L l).2 hl, add_zero]

end Stable

end GWMemoir
