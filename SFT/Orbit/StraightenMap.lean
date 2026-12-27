import SFT.Orbit.StraightenLimit

/-!
# The straightening at a glued orbit cylinder

`Y` is the space of the glued cylinders near an orbit (Fish–Hofer, *Polyfold and SFT Notes II*, arXiv 1808.04939, Definitions 3.15, 3.19,
Theorem 3.22): the nodal elements `(0, u)`, `u = (ũ^x, [x̂, ŷ], ũ^y) ∈ Z_D`, and the maps `(r, (a, w))` on the glued cylinders `Z_a`; its
M-polyfold structure `yPolyfold D o hβ` is given by the quotient map `⊕̄ : V → Y`.  This file defines, for a depth `L`,

  `κ_L : Y → EndX`,  `κ_L(0, u) = ρ_L(ũ^x)`,  `κ_L(r, (a, w)) = ρ_L(w)`,

where `ρ_L` is the straightening of `StraightenDepth.lean`; the right side depends on `w` for `s ≤ L + 3` only.

* `kapX`: the map `κ_L`; **`kapX_glued_eq`**: `κ_L(r, (a, w)) = ρ_L(v)` for every `v ∈ EndX` which agrees with `w` for `s ≤ L + 3`.
* `kapDom`: the domain `𝒲_L`: all `(0, u)` with `ũ^x` in the domain of `ρ_L`, and all `(r, (a, w))` with `φ(|a|) > 2L + 8` and the same
  condition for the loop of `w` at the depth `L`; **`isOpen_kapDom`**; `node_mem_kapDom`, **`eventually_node_mem_kapDom`**: `(0, u) ∈ 𝒲_L` for
  all large `L`, for **every** `u ∈ Z_D`; there is no condition on `ũ^y`.
* **`kapX_glueBar`**: `κ_L(⊕̄(r, u)) = ρ_L(ũ^x)`, for `r = 0` and for `r > 0`.
* **`isScSmoothOn_kapX`**: `κ_L : Y → EndX` is sc-smooth on `𝒲_L`, for the structures of `Y` and of `EndX`.
* **`eq_comp_kapX`**: a map `f` on `EndX` which depends on `v` for `s ≤ L + 1` only satisfies `f(κ_L(⊕̄(r, u))) = f(ũ^x)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (L : ℝ)

/-! ## 1. The glued map near the lower end -/

section Lower

include hβ in
/-- `⊕̄(r, u) = ũ^x` for `s ≤ R/2 - 1`. -/
lemma gluedFun_zPt {q : Ico (0 : ℝ) 1 × ZD D o} (ha0 : (aBar q).abs ≠ 0) (p : HalfP) {a : D.GluePar} (ha : a = aBar q)
    (h : p.1.1 ≤ expProfile a.abs) (h' : p.1.1 ≤ expProfile a.abs / 2 - 1) :
    gluedFun β q (zPt x₀ y₀ a p h) = q.2.1.1 (sigmaP x₀ p) := by
  subst ha
  rw [gluedFun, zPt, glueFun_twoPt β ha0, hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]

/-- The lower component of the coretraction `H` at a glued element: `ũ^x` for `s ≤ R/2 - 1`. -/
lemma corH_gluePos_fst {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vPos D o) (p : HalfP) (h0 : 0 ≤ expProfile (aBar q).abs)
    (h' : p.1.1 ≤ expProfile (aBar q).abs / 2 - 1) :
    (corH hβ hγ₀ x₀ y₀ (gluePos hβ q)).2.1.1 (sigmaP x₀ p) = q.2.1.1 (sigmaP x₀ p) := by
  have e : XDot.par hβ (gluePos hβ q).2 = aBar q := par_gluedPt hβ hq
  have h1 : p.1.1 ≤ expProfile (XDot.par hβ (gluePos hβ q).2).abs := by rw [e]; linarith
  rw [corH_agree_fst hβ hγ₀ x₀ y₀ _ p h1 (by rw [e]; linarith)]
  change XDot.map hβ (gluedPt hβ q) _ = _
  rw [map_gluedPt hβ hq]
  exact gluedFun_zPt hβ x₀ y₀ (abs_aBar_ne hq) p e h1 (by rw [e]; exact h')

end Lower

/-! ## 2. The map -/

section Map

/-- **The straightening `κ_L : Y → EndX`.** -/
def kapX (y : YD D o hβ) : EndX D o :=
  Sum.elim (fun u => rhoX hβ hγ₀ A x₀ L (resX u)) (fun z => rhoX hβ hγ₀ A x₀ L (resX (corH hβ hγ₀ x₀ y₀ z).2)) y

@[simp] lemma kapX_node (u : ZD D o) : kapX hβ hγ₀ A x₀ y₀ L (YD.node hβ u) = rhoX hβ hγ₀ A x₀ L (resX u) := rfl

lemma kapX_glued (z : XD D o hβ) : kapX hβ hγ₀ A x₀ y₀ L (YD.glued hβ z) = rhoX hβ hγ₀ A x₀ L (resX (corH hβ hγ₀ x₀ y₀ z).2) := rfl

/-- **The domain `𝒲_L`.** -/
def kapDom : Set (YD D o hβ) := {y | Sum.elim (fun u => resX u ∈ domX hγ₀ A x₀ L) (fun z : XD D o hβ =>
  2 * L + 8 < expProfile (XDot.par hβ z.2).abs ∧ resX (corH hβ hγ₀ x₀ y₀ z).2 ∈ domX hγ₀ A x₀ L) y}

lemma node_mem_kapDom {u : ZD D o} : YD.node hβ u ∈ kapDom hβ hγ₀ A x₀ y₀ L ↔ resX u ∈ domX hγ₀ A x₀ L := Iff.rfl

lemma glued_mem_kapDom {z : XD D o hβ} : YD.glued hβ z ∈ kapDom hβ hγ₀ A x₀ y₀ L ↔
    2 * L + 8 < expProfile (XDot.par hβ z.2).abs ∧ resX (corH hβ hγ₀ x₀ y₀ z).2 ∈ domX hγ₀ A x₀ L := Iff.rfl

variable {L}

/-- **`κ_L(r, (a, w))` depends on `w` for `s ≤ L + 3` only**: it is `ρ_L(v)` for every `v ∈ EndX` which agrees with `w` there. -/
theorem kapX_glued_eq (hL : 0 < L) {z : XD D o hβ} (hz : 2 * L + 8 < expProfile (XDot.par hβ z.2).abs) (v : EndX D o)
    (hv : ∀ (p : HalfP) (h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs), p.1.1 ≤ L + 3 →
      v.1 (sigmaP x₀ p) = XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) p h)) :
    kapX hβ hγ₀ A x₀ y₀ L (YD.glued hβ z) = rhoX hβ hγ₀ A x₀ L v := by
  rw [kapX_glued]
  refine rhoX_congr hβ hγ₀ A x₀ hL fun p hp => ?_
  rw [hv p (by linarith) hp]
  exact corH_agree_fst hβ hγ₀ x₀ y₀ z p (by linarith) (by linarith)

/-- The two descriptions of the length condition. -/
lemma lt_expProfile_iff {M t : ℝ} (hM : 0 < M) (ht : 0 < t) : 2 * M < expProfile t ↔ t < ‖depthPar M‖ := by
  have h1 := one_lt_log_depth hM
  have h2 : 0 < 2 * M + Real.exp 1 := by have := Real.exp_pos 1; linarith
  rw [norm_depthPar hM, lt_inv_comm₀ ht (by linarith), Real.log_lt_iff_lt_exp h2, expProfile, lt_sub_iff_add_lt]

/-- The domain in the parameters `(r, u)`. -/
lemma glueBar_mem_kapDom_iff (hL : 0 < L) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) :
    glueBar hβ q ∈ kapDom hβ hγ₀ A x₀ y₀ L ↔ ‖GluePar.coord x₀ y₀ (aBar q)‖ < ‖depthPar (L + 4)‖ ∧ resX q.2 ∈ domX hγ₀ A x₀ L := by
  rw [GluePar.norm_coord]
  rcases q.1.2.1.eq_or_lt with h | h
  · rw [glueBar_node hβ h.symm, node_mem_kapDom, (abs_aBar_eq_zero_iff hq).2 h.symm]
    exact ⟨fun h1 => ⟨norm_pos_iff.2 (depthPar_ne (by linarith)), h1⟩, fun h1 => h1.2⟩
  · have hq' : q ∈ vPos D o := ⟨hq, h⟩
    have e : XDot.par hβ (gluePos hβ q).2 = aBar q := par_gluedPt hβ hq'
    have h0 : 0 < (aBar q).abs := lt_of_le_of_ne (gluePar_abs_nonneg _) (abs_aBar_ne hq').symm
    rw [glueBar_glued hβ h, glued_mem_kapDom, e, show 2 * L + 8 = 2 * (L + 4) by ring, lt_expProfile_iff (by linarith) h0]
    refine and_congr_right fun h1 => ?_
    have h2 := (lt_expProfile_iff (by linarith) h0).2 h1
    have h3 := (loopAt_congr x₀ hL.le (v := resX (corH hβ hγ₀ x₀ y₀ (gluePos hβ q)).2) (v' := resX q.2) fun p hp =>
      corH_gluePos_fst hβ hγ₀ x₀ y₀ hq' p (by linarith) (by linarith)).1
    change loopAt x₀ L _ ∈ degreeLoops A.toFun A.domain o.k ↔ loopAt x₀ L _ ∈ degreeLoops A.toFun A.domain o.k
    rw [h3]

/-- **`κ_L(⊕̄(r, u)) = ρ_L(ũ^x)`**, for `r = 0` and for `r > 0`. -/
theorem kapX_glueBar (hL : 0 < L) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o)
    (h : glueBar hβ q ∈ kapDom hβ hγ₀ A x₀ y₀ L) : kapX hβ hγ₀ A x₀ y₀ L (glueBar hβ q) = rhoX hβ hγ₀ A x₀ L (resX q.2) := by
  rcases q.1.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm, kapX_node]
  · have hq' : q ∈ vPos D o := ⟨hq, h0⟩
    have e : XDot.par hβ (gluePos hβ q).2 = aBar q := par_gluedPt hβ hq'
    rw [glueBar_glued hβ h0] at h ⊢
    have h1 := h.1
    rw [e] at h1
    rw [kapX_glued]
    exact rhoX_congr hβ hγ₀ A x₀ hL fun p hp => corH_gluePos_fst hβ hγ₀ x₀ y₀ hq' p (by linarith) (by linarith)

/-- **Maps which depend on `v` for `s ≤ L + 1` only** do not see the straightening: `f(κ_L(⊕̄(r, u))) = f(ũ^x)` for `r ≥ 0`. -/
theorem eq_comp_kapX {W : Type*} {f : EndX D o → W} (hL : 0 < L)
    (hf : ∀ v v' : EndX D o, (∀ p : HalfP, p.1.1 ≤ L + 1 → v.1 (sigmaP x₀ p) = v'.1 (sigmaP x₀ p)) → f v = f v')
    {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) (h : glueBar hβ q ∈ kapDom hβ hγ₀ A x₀ y₀ L) :
    f (kapX hβ hγ₀ A x₀ y₀ L (glueBar hβ q)) = f (resX q.2) := by
  rw [kapX_glueBar hβ hγ₀ A x₀ y₀ hL hq h]
  exact hf _ _ fun p hp => rhoX_of_le hβ hγ₀ A x₀ hL _ hp

/-- **The domain `𝒲_L` is open** in `Y`. -/
theorem isOpen_kapDom (hL : 26 ≤ L) : IsOpen (kapDom hβ hγ₀ A x₀ y₀ L) := by
  have h1 : ContinuousOn (fun q : Ico (0 : ℝ) 1 × ZD D o => ‖GluePar.coord x₀ y₀ (aBar q)‖) (vSet D o) :=
    (isScSmoothOn_coord_aBar x₀ y₀).continuousOn.norm
  have h2 : IsOpen (vSet D o ∩ (fun q : Ico (0 : ℝ) 1 × ZD D o => ‖GluePar.coord x₀ y₀ (aBar q)‖) ⁻¹' Iio ‖depthPar (L + 4)‖) :=
    h1.isOpen_inter_preimage isOpen_vSet isOpen_Iio
  have h3 : IsOpen {q : Ico (0 : ℝ) 1 × ZD D o | resX q.2 ∈ domX hγ₀ A x₀ L} :=
    (isOpen_domX hγ₀ A x₀ hL).preimage (continuous_resX.comp continuous_snd)
  refine (isOpen_yd_iff hβ).2 ?_
  have e : (fun p : vSet D o => glueBar hβ p.1) ⁻¹' kapDom hβ hγ₀ A x₀ y₀ L = Subtype.val ⁻¹'
      ((vSet D o ∩ (fun q : Ico (0 : ℝ) 1 × ZD D o => ‖GluePar.coord x₀ y₀ (aBar q)‖) ⁻¹' Iio ‖depthPar (L + 4)‖) ∩
        {q : Ico (0 : ℝ) 1 × ZD D o | resX q.2 ∈ domX hγ₀ A x₀ L}) := by
    ext p
    refine (glueBar_mem_kapDom_iff hβ hγ₀ A x₀ y₀ (by linarith) p.2).trans ⟨fun h => ⟨⟨p.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [e]
  exact (h2.inter h3).preimage continuous_subtype_val

/-- **Every nodal element `(0, u)` is in `𝒲_L` for all large `L`.**  The map `ũ^y` is arbitrary. -/
theorem eventually_node_mem_kapDom (u : ZD D o) : ∀ᶠ L in atTop, YD.node hβ u ∈ kapDom hβ hγ₀ A x₀ y₀ L :=
  ((eventually_mem_domX hγ₀ A x₀ (resX u)).curry).mono fun _ h => h.self_of_nhds

/-- **The straightening `κ_L : Y → EndX` is sc-smooth** on the open set `𝒲_L`, the nodal elements included. -/
theorem isScSmoothOn_kapX (hL : 26 ≤ L) :
    (yPolyfold D o hβ).IsScSmoothOn (endXPolyfold D o) (kapX hβ hγ₀ A x₀ y₀ L) (kapDom hβ hγ₀ A x₀ y₀ L) := by
  have hL0 : 0 < L := by linarith
  have hO := isOpen_kapDom hβ hγ₀ A x₀ y₀ hL
  refine (isScSmoothOn_yd_iff hβ hO).2 ?_
  have h1 : (izPolyfold D o).IsScSmoothMap (endXPolyfold D o) (fun q => resX q.2) :=
    IsScSmoothOn.comp isScSmoothMap_resX (isScSmoothMap_snd _ _) (mapsTo_univ _ _)
  have hU : IsOpen (vSet D o ∩ glueBar hβ ⁻¹' kapDom hβ hγ₀ A x₀ y₀ L) :=
    (continuousOn_iff_continuous_domRestrict.2 (continuous_glueBar hβ)).isOpen_inter_preimage isOpen_vSet hO
  refine (IsScSmoothOn.comp (isScSmoothOn_rhoX hβ hγ₀ A x₀ hL) (h1.mono hU (subset_univ _)) fun q hq =>
    ((glueBar_mem_kapDom_iff hβ hγ₀ A x₀ y₀ hL0 hq.1).1 hq.2).2).congr fun q hq => ?_
  exact (kapX_glueBar hβ hγ₀ A x₀ y₀ hL0 hq.1 hq.2).symm

end Map

end SFT
