import SFT.Orbit.StraightenSwap
import SFT.Orbit.StraightenLimit

/-!
# Straightening at the upper end of an interface

The setting is that of Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.3–3.20.  An element `(ũ^x, [x̂, ŷ], ũ^y)` of `Z_D`
has the component `ũ^y : D_y ∖ {y} → ℝ × ℝᴺ`, which has a **negative** puncture.  `StraightenMap.lean` has the straightening of `ũ^x`; here is the one
of `ũ^y`, obtained by the exchange of the two ends (`StraightenSwap.lean`).

* **`EndY D o`**: the maps on `D_y ∖ {y}` with `v ∘ σ⁻` of class `H^{3,δ₀}_γ`; `endYEquiv : EndY D o ≃ EndX D.swap o.rev`, `v ↦ R ∘ v`, defines the
  topology and the M-polyfold structure `endYPolyfold`; `resY : Z_D → EndY`, `(ũ^x, [x̂, ŷ], ũ^y) ↦ ũ^y`, is sc-smooth.
* `rhoY … L`: **the straightening**: `v` for `s' ≥ -(L + 1)` (`rhoY_of_ge`), an orbit cylinder for `s' ≤ -(L + 3)` (`rhoY_of_le`).
* **`kapY … L : Y → EndY`** on the open set `kapDomY`: `κ_L(⊕̄(r, u)) = ρ_L(ũ^y)` for `r ≥ 0` (`kapY_glueBar`); for `r > 0` it is `ρ_L` of the map
  `(-φ(r)) ∗ w` near the upper end (`kapY_glued_eq`).  **`isScSmoothOn_kapY`**: `κ_L` is sc-smooth for `L ≥ 26`, the nodal elements included.
* `exists_rhoY_mapsTo`: `ρ_L → id`, uniformly near a point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N}

/-! ## 1. The space of the maps with one negative puncture -/

section Space

variable (D o) in
/-- **The maps on the punctured disk `D_y ∖ {y}` with an asymptotic orbit cylinder at `-∞`**, of class `H^{3,δ₀}_γ`. -/
def EndY : Type := {v : D.Y.Punct → Tgt N // ∃ y : D.Y.Dec, ∃ γ ∈ o.cls, ∃ c,
  IsOrbitClass o.toEmbeddedOrbit o.δ_pos.le (by norm_num : 2 ≤ 3) (fun p : HalfN => v (sigmaN y p)) γ c}

lemma reflT_sub (v w : Tgt N) : reflT (v - w) = reflT v - reflT w := Prod.ext (by change -(v.1 - w.1) = -v.1 - -w.1; ring) rfl

/-- **`v ↦ R ∘ v`** identifies the maps with a negative puncture and the orbit `γ` with the maps with a positive puncture and the reversed orbit. -/
def endYEquiv : EndY D o ≃ EndX D.swap o.rev where
  toFun v := ⟨fun z => reflT (v.1 z), by
    obtain ⟨v, y, γ, hγ, c, h⟩ := v
    refine ⟨y, revLoop γ, WeightedOrbit.rev_mem hγ, -c, ?_⟩
    have h1 := flipP_mem h
    refine (congrArg (· ∈ halfMapsV N (Ici 0) o.δ_pos.le (by norm_num : 2 ≤ 3)) (funext fun p => ?_)).mp h1
    have e : sigmaN y (flipNP.symm p) = sigmaP y p := by rw [sigmaN_apply, Homeomorph.apply_symm_apply]
    simp only [e, reflT_sub]
    refine congrArg (reflT (v (sigmaP y p)) - ·) (Prod.ext ?_ ?_)
    · change -(o.T * -p.1.1 + c) = o.T * p.1.1 + -c; ring
    · change γ (o.k • -p.2) = γ (-(o.k • p.2)); rw [smul_neg]⟩
  invFun v := ⟨fun z => reflT (v.1 z), by
    obtain ⟨v, y, _, ⟨γ, hγ, rfl⟩, c, h⟩ := v
    refine ⟨y, γ, hγ, -c, ?_⟩
    have h1 := flipN_mem h
    refine (congrArg (· ∈ halfMapsV N (Iic 0) o.δ_pos.le (by norm_num : 2 ≤ 3)) (funext fun p => ?_)).mp h1
    simp only [reflT_sub]
    refine congrArg (reflT (v (sigmaN y p)) - ·) (Prod.ext ?_ ?_)
    · change -(o.T * -p.1.1 + c) = o.T * p.1.1 + -c; ring
    · change γ (-(o.k • -p.2)) = γ (o.k • p.2); rw [smul_neg, neg_neg]⟩
  left_inv v := Subtype.ext (funext fun _ => reflT_reflT _)
  right_inv v := Subtype.ext (funext fun _ => reflT_reflT _)

lemma endYEquiv_val (v : EndY D o) (z : D.Y.Punct) : (endYEquiv v).1 z = reflT (v.1 z) := rfl

lemma endYEquiv_symm_val (v : EndX D.swap o.rev) (z : D.Y.Punct) : (endYEquiv.symm v).1 z = reflT (v.1 z) := rfl

instance : TopologicalSpace (EndY D o) := TopologicalSpace.induced endYEquiv inferInstance

/-- `v ↦ R ∘ v` as a homeomorphism. -/
def endYHomeo : EndY D o ≃ₜ EndX D.swap o.rev := endYEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

instance : TopologicalSpace.MetrizableSpace (EndY D o) := endYHomeo.isEmbedding.metrizableSpace

instance : ParacompactSpace (EndY D o) := paracompactSpace_of_metrizableSpace _

variable (D o) in
/-- **The M-polyfold of the maps with one negative puncture.** -/
def endYPolyfold : MPolyfold (EndY D o) := (endXPolyfold D.swap o.rev).transport endYHomeo.symm

lemma isScSmoothMap_endYEquiv : (endYPolyfold D o).IsScSmoothMap (endXPolyfold D.swap o.rev) endYEquiv :=
  ((endXPolyfold D.swap o.rev).isScDiffeoOn_transport endYHomeo.symm).isScSmoothOn_inv

lemma isScSmoothMap_endYEquiv_symm : (endXPolyfold D.swap o.rev).IsScSmoothMap (endYPolyfold D o) endYEquiv.symm :=
  ((endXPolyfold D.swap o.rev).isScDiffeoOn_transport endYHomeo.symm).isScSmoothOn

lemma endY_ext (y₀ : D.Y.Dec) {v v' : EndY D o} (h : ∀ p : HalfN, v.1 (sigmaN y₀ p) = v'.1 (sigmaN y₀ p)) : v = v' :=
  Subtype.ext (funext fun z => by obtain ⟨p, rfl⟩ := (sigmaN y₀).surjective z; exact h p)

/-- `(ũ^x, [x̂, ŷ], ũ^y) ↦ ũ^y`. -/
def resY (u : ZD D o) : EndY D o := endYEquiv.symm (resX (swapZD u))

@[simp] lemma resY_val (u : ZD D o) : (resY u).1 = u.1.2.2 := funext fun _ => reflT_reflT _

theorem isScSmoothMap_resY : (zdPolyfold D o).IsScSmoothMap (endYPolyfold D o) resY :=
  IsScSmoothOn.comp isScSmoothMap_endYEquiv_symm (IsScSmoothOn.comp isScSmoothMap_resX isScSmoothMap_swapZD (mapsTo_univ _ _)) (mapsTo_univ _ _)

end Space

/-! ## 2. The straightening -/

section Rho

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop (WeightedOrbit.rev_mem hγ₀))) (y₀ : D.Y.Dec) (L : ℝ)

/-- **The straightening at a negative puncture.** -/
def rhoY (v : EndY D o) : EndY D o := endYEquiv.symm (rhoX (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ L (endYEquiv v))

/-- The domain of `ρ_L`. -/
def domY : Set (EndY D o) := endYEquiv ⁻¹' domX (D := D.swap) (WeightedOrbit.rev_mem hγ₀) A y₀ L

variable {L}

lemma rhoY_val (v : EndY D o) (z : D.Y.Punct) : (rhoY hβ hγ₀ A y₀ L v).1 z =
    reflT ((rhoX (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ L (endYEquiv v)).1 z) := rfl

/-- `ρ_L(v) = v` for `s' ≥ -(L + 1)`. -/
theorem rhoY_of_ge (hL : 0 < L) (v : EndY D o) {p : HalfN} (hp : -(L + 1) ≤ p.1.1) :
    (rhoY hβ hγ₀ A y₀ L v).1 (sigmaN y₀ p) = v.1 (sigmaN y₀ p) := by
  have h := rhoX_of_le (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ hL (endYEquiv v) (q := flipNP p) (by change -p.1.1 ≤ _; linarith)
  exact (congrArg reflT h).trans (reflT_reflT _)

/-- **`ρ_L(v)` is an orbit cylinder** for `s' ≤ -(L + 3)`. -/
theorem rhoY_of_le (hL : 0 < L) (v : EndY D o) : ∃ (c : ℝ) (m : S1), ∀ p : HalfN, p.1.1 ≤ -(L + 3) →
    (rhoY hβ hγ₀ A y₀ L v).1 (sigmaN y₀ p) = orbQ o γ₀ c m p.1.1 p.2 := by
  refine ⟨-(meanAt (D := D.swap) y₀ L (endYEquiv v) - o.rev.T * L), -loopAverage A.toFun o.k (loopAt (D := D.swap) y₀ L (endYEquiv v)), fun p hp => ?_⟩
  have h := rhoX_of_ge (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ hL (endYEquiv v) (q := flipNP p) (by change _ ≤ -p.1.1; linarith)
  refine (congrArg reflT h).trans (Prod.ext ?_ ?_)
  · change -(o.T * -p.1.1 + _) = o.T * p.1.1 + -_; ring
  · change γ₀ (-(o.k • -p.2 + _)) = γ₀ (o.k • p.2 + -_)
    rw [neg_add, smul_neg, neg_neg]; rfl

/-- `ρ_L(v)` depends on `v` for `s' ≥ -(L + 3)` only. -/
theorem rhoY_congr (hL : 0 < L) {v v' : EndY D o} (h : ∀ p : HalfN, -(L + 3) ≤ p.1.1 → v.1 (sigmaN y₀ p) = v'.1 (sigmaN y₀ p)) :
    rhoY hβ hγ₀ A y₀ L v = rhoY hβ hγ₀ A y₀ L v' := by
  refine congrArg endYEquiv.symm (rhoX_congr (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ hL fun q hq => ?_)
  have e : sigmaN y₀ (flipNP.symm q) = sigmaP y₀ q := by rw [sigmaN_apply, Homeomorph.apply_symm_apply]
  have h1 := h (flipNP.symm q) (by change _ ≤ -q.1.1; linarith)
  rw [e] at h1
  exact congrArg reflT h1

/-- **`ρ_L → id`, uniformly near a point.** -/
theorem exists_rhoY_mapsTo (v₀ : EndY D o) {O : Set (EndY D o)} (hO : O ∈ 𝓝 v₀) : ∃ L₀ : ℝ, ∃ M ∈ 𝓝 v₀, ∀ L ≥ L₀,
    M ⊆ domY hγ₀ A y₀ L ∧ MapsTo (rhoY hβ hγ₀ A y₀ L) M O := by
  have h1 : endYEquiv.symm ⁻¹' O ∈ 𝓝 (endYEquiv v₀) := by
    refine (endYHomeo (D := D) (o := o)).symm.continuous.continuousAt.preimage_mem_nhds ?_
    change O ∈ 𝓝 (endYEquiv.symm (endYEquiv v₀))
    rwa [Equiv.symm_apply_apply]
  obtain ⟨L₀, M, hM, h⟩ := exists_rhoX_mapsTo (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ (endYEquiv v₀) h1
  exact ⟨L₀, endYEquiv ⁻¹' M, (endYHomeo (D := D) (o := o)).continuous.continuousAt.preimage_mem_nhds hM,
    fun L hL => ⟨fun v hv => (h L hL).1 hv, fun v hv => (h L hL).2 hv⟩⟩

end Rho

/-! ## 3. The map on `Y` -/

section Kap

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop (WeightedOrbit.rev_mem hγ₀))) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (L : ℝ)

/-- **The straightening `κ_L : Y → EndY`** at the upper end. -/
def kapY (y : YD D o hβ) : EndY D o :=
  endYEquiv.symm (kapX (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ x₀ L (swapYD hβ y))

/-- The domain of `κ_L`. -/
def kapDomY : Set (YD D o hβ) := swapYD hβ ⁻¹' kapDom (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ x₀ L

lemma kapY_node (u : ZD D o) : kapY hβ hγ₀ A x₀ y₀ L (YD.node hβ u) = rhoY hβ hγ₀ A y₀ L (resY u) := by
  rw [kapY, swapYD_node, rhoY, resY, Equiv.apply_symm_apply]; rfl

variable {L}

/-- **`κ_L(⊕̄(r, u)) = ρ_L(ũ^y)`**, for `r = 0` and for `r > 0`. -/
theorem kapY_glueBar (hL : 0 < L) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o)
    (h : glueBar hβ q ∈ kapDomY hβ hγ₀ A x₀ y₀ L) : kapY hβ hγ₀ A x₀ y₀ L (glueBar hβ q) = rhoY hβ hγ₀ A y₀ L (resY q.2) := by
  change swapYD hβ (glueBar hβ q) ∈ kapDom (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ x₀ L at h
  rw [swapYD_glueBar hβ hq] at h
  rw [kapY, swapYD_glueBar hβ hq, kapX_glueBar (D := D.swap) hβ _ A y₀ x₀ hL (swapI_mem_vSet.2 hq) h]
  rw [rhoY, resY, Equiv.apply_symm_apply]; rfl

/-- **For `r > 0`** `κ_L(r, (a, w)) = ρ_L(v)` for every `v` which agrees with `(-φ(r)) ∗ w` for `s' ≥ -(L + 3)`. -/
theorem kapY_glued_eq (hL : 0 < L) {z : XD D o hβ} (hz : 2 * L + 8 < expProfile (XDot.par hβ z.2).abs) (v : EndY D o)
    (hv : ∀ p (hp : p ∈ Z (XDot.par hβ z.2)), -(L + 3) ≤ heightY ⟨p.2, (ne_pt_of_mem_Z hp).2⟩ →
      v.1 ⟨p.2, (ne_pt_of_mem_Z hp).2⟩ = tShift (-expProfile z.1) (XDot.map hβ z.2 p)) :
    kapY hβ hγ₀ A x₀ y₀ L (YD.glued hβ z) = rhoY hβ hγ₀ A y₀ L v := by
  obtain ⟨z', h1, h2, h3, h4⟩ := swapYD_glued hβ z
  rw [kapY, h1]
  refine congrArg endYEquiv.symm (kapX_glued_eq (D := D.swap) hβ _ A y₀ x₀ hL (by rw [h3, abs_swapGl]; exact hz) (endYEquiv v) fun p hp hp' => ?_)
  have h5 : zPt (D := D.swap) y₀ x₀ (XDot.par hβ z'.2) p hp ∈ Z (swapGl (XDot.par hβ z.2)) := by
    rw [← h3]; exact (mem_Z_iff_coord (D := D.swap) y₀ x₀ (XDot.abs_ne hβ z'.2)).2 ⟨p, hp, rfl⟩
  have h6 := mem_Z_swapGl.1 h5
  have h7 := hv _ h6 (by
    have e := heightX_swap (D := D) ⟨(zPt (D := D.swap) y₀ x₀ (XDot.par hβ z'.2) p hp).1, (ne_pt_of_mem_Z h6).2⟩
    have e' : heightX (D := D.swap) ⟨(zPt (D := D.swap) y₀ x₀ (XDot.par hβ z'.2) p hp).1, (ne_pt_of_mem_Z h6).2⟩ = p.1.1 :=
      heightX_sigmaP (D := D.swap) y₀ p
    rw [e] at e'
    linarith)
  rw [h4 _ h5]
  refine (congrArg reflT h7).trans (Prod.ext ?_ rfl)
  change -(_ + -expProfile z.1) = -_ + expProfile z.1
  ring

/-- **The domain is open.** -/
theorem isOpen_kapDomY (hL : 26 ≤ L) : IsOpen (kapDomY hβ hγ₀ A x₀ y₀ L) :=
  (isOpen_kapDom (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ x₀ hL).preimage (continuousOn_univ.1 (isScSmoothMap_swapYD hβ).continuousOn)

/-- Every nodal element is in the domain for all large `L`. -/
theorem eventually_node_mem_kapDomY (u : ZD D o) : ∀ᶠ L in atTop, YD.node hβ u ∈ kapDomY hβ hγ₀ A x₀ y₀ L :=
  (eventually_node_mem_kapDom (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ x₀ (swapZD u)).mono fun L h => by
    change swapYD hβ (YD.node hβ u) ∈ kapDom (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ x₀ L
    rwa [swapYD_node]

/-- **The straightening at the upper end is sc-smooth**, the nodal elements included. -/
theorem isScSmoothOn_kapY (hL : 26 ≤ L) :
    (yPolyfold D o hβ).IsScSmoothOn (endYPolyfold D o) (kapY hβ hγ₀ A x₀ y₀ L) (kapDomY hβ hγ₀ A x₀ y₀ L) :=
  IsScSmoothOn.comp isScSmoothMap_endYEquiv_symm (IsScSmoothOn.comp (isScSmoothOn_kapX (D := D.swap) hβ (WeightedOrbit.rev_mem hγ₀) A y₀ x₀ hL)
    ((isScSmoothMap_swapYD hβ).mono (isOpen_kapDomY hβ hγ₀ A x₀ y₀ hL) (subset_univ _)) fun _ h => h) (mapsTo_univ _ _)

include hβ in
/-- **Existence**: for every orbit there are the data of the straightening, and near every nodal element it is defined and sc-smooth for all large `L`. -/
theorem exists_kapY (u : ZD D o) : ∃ (γ₀ : S1 → RN N) (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop (WeightedOrbit.rev_mem hγ₀))),
    ∀ (x₀ : D.X.Dec) (y₀ : D.Y.Dec), ∀ᶠ L in atTop, YD.node hβ u ∈ kapDomY hβ hγ₀ A x₀ y₀ L ∧ IsOpen (kapDomY hβ hγ₀ A x₀ y₀ L) ∧
      (yPolyfold D o hβ).IsScSmoothOn (endYPolyfold D o) (kapY hβ hγ₀ A x₀ y₀ L) (kapDomY hβ hγ₀ A x₀ y₀ L) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ := o.rev.toEmbeddedOrbit.nonempty_averagingCoordinate (WeightedOrbit.rev_mem hγ₀)
  refine ⟨γ₀, hγ₀, A, fun x₀ y₀ => ?_⟩
  filter_upwards [eventually_node_mem_kapDomY hβ hγ₀ A x₀ y₀ u, eventually_ge_atTop 26] with L h1 h2
  exact ⟨h1, isOpen_kapDomY hβ hγ₀ A x₀ y₀ h2, isScSmoothOn_kapY hβ hγ₀ A x₀ y₀ h2⟩

end Kap

end SFT
