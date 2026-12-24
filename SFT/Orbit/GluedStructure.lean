import SFT.Orbit.GluedMaps
import SFT.Orbit.Imprinting

/-!
# The nodal gluing `⊕` and the M-polyfold `Ẋ_D³(ℝ × ℝᴺ)`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Fact 3.29 and Section 2; blueprint 7.1.

* `XDot D o hβ`: the set of the pairs `(a, w)`, `a ∈ 𝔹_D ∖ {0}`, `w ∈ H³(Z_a, ℝ × ℝᴺ)`, with its topology.
* `oplus hβ x̂ ŷ (α, h) = (a, ⊕_a(h))`, for `α` in `xDom o = {0 < |α| < 1/4} × H^{3,δ}(D, ℝ × ℝᴺ)`, the coordinate of `a`.
* `xCut hβ x̂ ŷ (a, w) = (α, β(s - R/2 - 2) w, β(-s' - R/2 - 2) w)`: the global coretraction `𝑓`.
* `oplus_xCut`: `⊕ ∘ 𝑓 = id`; `xCut_oplus`: `𝑓 ∘ ⊕ = β_{-2} · ⊕_a`.
* **`xdotPolyfold D o hβ`**: the M-polyfold `Ẋ`; **`isImprintedStructure_oplus`**: for all decorations `x̂`, `ŷ` it is the
  structure given by the imprinting `⊕`; `isScSmoothMap_xCut`; `isScSmoothOn_xdot_iff`: a map into `Ẋ` is sc-smooth
  if and only if its composition with `𝑓` is.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-! ## 1. The gluing parameter with a given coordinate -/

section Param

variable (x : D.X.Dec) (y : D.Y.Dec)

open Classical in
/-- The gluing parameter with the coordinate `α`, for `0 < |α| < 1/4` (and some `a ≠ 0` for the other `α`). -/
def param (α : ℂ) : D.GluePar :=
  if h : α ≠ 0 ∧ ‖α‖ < 1 / 4 then (GluePar.chart x y).symm ⟨α, mem_ball_zero_iff.2 h.2⟩
  else (GluePar.chart x y).symm ⟨1 / 8, mem_ball_zero_iff.2 (by norm_num)⟩

lemma coord_chart_symm (w : Metric.ball (0 : ℂ) (1 / 4)) :
    GluePar.coord x y ((GluePar.chart x y).symm w) = w := by
  rw [← GluePar.coe_chart, Equiv.apply_symm_apply]

lemma coord_param {α : ℂ} (h : α ≠ 0 ∧ ‖α‖ < 1 / 4) : GluePar.coord x y (param x y α) = α := by
  rw [param, dif_pos h, coord_chart_symm]

lemma param_abs_ne (α : ℂ) : (param x y α).abs ≠ 0 := by
  rw [← GluePar.norm_coord x y, norm_ne_zero_iff, param]
  split_ifs with h
  · rw [coord_chart_symm]; exact h.1
  · rw [coord_chart_symm]; norm_num

lemma coord_mem {a : D.GluePar} (ha : a.abs ≠ 0) :
    GluePar.coord x y a ≠ 0 ∧ ‖GluePar.coord x y a‖ < 1 / 4 :=
  ⟨coord_ne_zero x y ha, by rw [GluePar.norm_coord]; exact gluePar_abs_lt a⟩

lemma coord_injective : Injective (GluePar.coord x y) := fun _ _ h =>
  (GluePar.chart x y).injective (Subtype.ext h)

lemma param_coord {a : D.GluePar} (ha : a.abs ≠ 0) : param x y (GluePar.coord x y a) = a :=
  coord_injective x y (coord_param x y (coord_mem x y ha))

end Param

/-! ## 2. The maps `⊕` and `𝑓` -/

section Maps

variable (D o) in
/-- **The set `Ẋ_D³(ℝ × ℝᴺ)`** of the pairs `(a, w)`, `a ≠ 0`, `w ∈ H³(Z_a, ℝ × ℝᴺ)`.  Its topology is defined with the
cut-off function `β`. -/
def XDot {β : ℝ → ℝ} (_ : IsCutoff β) : Type := GlSet N D o.δ_pos.le

/-- The gluing parameter. -/
def XDot.par (z : XDot D o hβ) : D.GluePar := z.1.1

/-- The map on `Z_a`, extended by zero. -/
def XDot.map (z : XDot D o hβ) : D.X.Pt × D.Y.Pt → Tgt N := z.1.2

/-- The point `(a, w)` of `Ẋ`. -/
def XDot.mk' (a : D.GluePar) (w : D.X.Pt × D.Y.Pt → Tgt N) (ha : a.abs ≠ 0) (hw : ∀ z ∉ Z a, w z = 0)
    (h : MemH3 o.δ_pos.le a w) : XDot D o hβ := ⟨(a, w), ha, hw, h⟩

lemma XDot.abs_ne (z : XDot D o hβ) : (XDot.par hβ z).abs ≠ 0 := z.2.1

lemma XDot.map_zero (z : XDot D o hβ) : ∀ p ∉ Z (XDot.par hβ z), XDot.map hβ z p = 0 := z.2.2.1

lemma XDot.memH3 (z : XDot D o hβ) : MemH3 o.δ_pos.le (XDot.par hβ z) (XDot.map hβ z) := z.2.2.2

lemma XDot.ext' {z z' : XDot D o hβ} (h : XDot.par hβ z = XDot.par hβ z')
    (h' : XDot.map hβ z = XDot.map hβ z') : z = z' := Subtype.ext (Prod.ext h h')

variable (o) in
/-- The sc-Banach space `ℂ ⊕ H^{3,δ}(D, ℝ × ℝᴺ)`. -/
abbrev xSc : ScBanach := (ScBanach.const ℂ).prod (WeightedOrbit.sc o)

variable (o) in
/-- The open set `{0 < |α| < 1/4} × H^{3,δ}(D, ℝ × ℝᴺ)`. -/
def xDom : Set ((xSc o) 0) := {p | p.1 ≠ 0 ∧ ‖p.1‖ < 1 / 4}

variable (x : D.X.Dec) (y : D.Y.Dec)

/-- The coordinates of a glued map: `⊕_a(u, v)`. -/
lemma crd_glueFun {a : D.GluePar} (ha : a.abs ≠ 0)
    (u v : Option (Fin N) → H (3 + 0) (δ_nonneg o.δ o.δ_pos.le o.δ_mono 0)) (p : HalfP)
    (h : p.1.1 ≤ expProfile a.abs) (i : Option (Fin N)) :
    crd i (glueFun β a (diskFun x y (swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u v))).1
      (diskFun x y (swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u v))).2
      (twoPt x y p (lowPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p h))) =
      repC (two_le_three_add 0) (plusRep hβ (glLength (GluePar.coord x y a))
        (glTwist (GluePar.coord x y a)) (u i) (v i)) (p.1.1, p.2) := by
  rw [glueFun_twoPt β ha, crd_add, crd_smul, crd_smul, diskFun_fst, diskFun_snd, valP_mk, valN_mk,
    repC_plusRep, one_sub_β hβ, glLength_coord]
  rfl

include hβ in
theorem memH3_glueFun {a : D.GluePar} (ha : a.abs ≠ 0) (h : (WeightedOrbit.sc o) 0) :
    MemH3 o.δ_pos.le a (glueFun β a (diskFun x y h).1 (diskFun x y h).2) := by
  obtain ⟨u, v, rfl⟩ := exists_reps h
  exact (memH3_iff o.δ_pos.le x y ha).2 ⟨_, fun p hp i => crd_glueFun hβ x y ha u v p hp i⟩

/-- **The nodal gluing** `(α, h) ↦ (a, ⊕_a(h))`. -/
def oplus (p : (xSc o) 0) : XDot D o hβ :=
  ⟨(param x y p.1, glueFun β (param x y p.1) (diskFun x y p.2).1 (diskFun x y p.2).2),
    param_abs_ne x y p.1, fun _ hz => glueFun_of_notMem hz, memH3_glueFun hβ x y (param_abs_ne x y p.1) p.2⟩

/-- **The global coretraction** `𝑓(a, w) = (α, β(s - R/2 - 2) w, β(-s' - R/2 - 2) w)`. -/
def xCut (z : XDot D o hβ) : (xSc o) 0 :=
  (GluePar.coord x y (XDot.par hβ z), cutPair (h0 := o.δ_pos.le) (hmono := o.δ_mono) hβ
    (GluePar.coord x y (XDot.par hβ z))
    ((memH3_iff o.δ_pos.le x y (XDot.abs_ne hβ z)).1 (XDot.memH3 hβ z)).choose)

/-- The values of `𝑓` for any choice of the extension of `w`. -/
lemma cutPair_val (z : XDot D o hβ) {W : Option (Fin N) → H 3 o.δ_pos.le}
    (hW : ∀ (p : HalfP) (h : p.1.1 ≤ expProfile (XDot.par hβ z).abs) (i : Option (Fin N)),
      crd i (XDot.map hβ z (twoPt x y p (lowPt (expProfile (XDot.par hβ z).abs)
        (glTwist (GluePar.coord x y (XDot.par hβ z)) : S1) p h))) =
          repC (by norm_num) (W i) (p.1.1, p.2)) :
    (∀ p : HalfP, valP (cutPair (h0 := o.δ_pos.le) (hmono := o.δ_mono) hβ
        (GluePar.coord x y (XDot.par hβ z)) W) p =
      if h : p.1.1 ≤ expProfile (XDot.par hβ z).abs then
        β (p.1.1 - expProfile (XDot.par hβ z).abs / 2 - 2) •
          XDot.map hβ z (twoPt x y p (lowPt (expProfile (XDot.par hβ z).abs)
            (glTwist (GluePar.coord x y (XDot.par hβ z)) : S1) p h)) else 0) ∧
    ∀ p : HalfN, valN (cutPair (h0 := o.δ_pos.le) (hmono := o.δ_mono) hβ
        (GluePar.coord x y (XDot.par hβ z)) W) p =
      if h : -expProfile (XDot.par hβ z).abs ≤ p.1.1 then
        β (-p.1.1 - expProfile (XDot.par hβ z).abs / 2 - 2) •
          XDot.map hβ z (twoPt x y (upPt (expProfile (XDot.par hβ z).abs)
            (glTwist (GluePar.coord x y (XDot.par hβ z)) : S1) p h) p) else 0 := by
  have hR := glLength_coord x y (XDot.par hβ z)
  obtain ⟨h1, h2⟩ := coord_mem x y (XDot.abs_ne hβ z)
  revert hR h1 h2 hW
  generalize GluePar.coord x y (XDot.par hβ z) = α
  generalize expProfile (XDot.par hβ z).abs = R
  intro hW hR h1 h2
  subst hR
  refine ⟨fun p => valP_cutPair hβ h1 h2 (h0 := o.δ_pos.le) (hmono := o.δ_mono)
    (g := fun p h => XDot.map hβ z (twoPt x y p (lowPt (glLength α) (glTwist α : S1) p h))) hW p,
    fun p => ?_⟩
  refine (valN_cutPair hβ h1 h2 (h0 := o.δ_pos.le) (hmono := o.δ_mono)
    (g := fun p h => XDot.map hβ z (twoPt x y p (lowPt (glLength α) (glTwist α : S1) p h))) hW p).trans ?_
  simp only [lowPt_upPt]

lemma xCut_val (z : XDot D o hβ) :
    (∀ p : HalfP, valP (xCut hβ x y z).2 p =
      if h : p.1.1 ≤ expProfile (XDot.par hβ z).abs then
        β (p.1.1 - expProfile (XDot.par hβ z).abs / 2 - 2) •
          XDot.map hβ z (twoPt x y p (lowPt (expProfile (XDot.par hβ z).abs)
            (glTwist (GluePar.coord x y (XDot.par hβ z)) : S1) p h)) else 0) ∧
    ∀ p : HalfN, valN (xCut hβ x y z).2 p =
      if h : -expProfile (XDot.par hβ z).abs ≤ p.1.1 then
        β (-p.1.1 - expProfile (XDot.par hβ z).abs / 2 - 2) •
          XDot.map hβ z (twoPt x y (upPt (expProfile (XDot.par hβ z).abs)
            (glTwist (GluePar.coord x y (XDot.par hβ z)) : S1) p h) p) else 0 :=
  cutPair_val hβ x y z
    ((memH3_iff o.δ_pos.le x y (XDot.abs_ne hβ z)).1 (XDot.memH3 hβ z)).choose_spec

lemma xCut_mem (z : XDot D o hβ) : xCut hβ x y z ∈ xDom o := coord_mem x y (XDot.abs_ne hβ z)

/-- **`⊕ ∘ 𝑓 = id`.** -/
theorem oplus_xCut (z : XDot D o hβ) : oplus hβ x y (xCut hβ x y z) = z := by
  have e : param x y (xCut hβ x y z).1 = XDot.par hβ z := param_coord x y (XDot.abs_ne hβ z)
  refine XDot.ext' hβ e ?_
  change glueFun β (param x y (xCut hβ x y z).1) _ _ = _
  rw [e]
  refine ext_twoPt (XDot.abs_ne hβ z) (fun _ h => glueFun_of_notMem h) (XDot.map_zero hβ z) x y
    fun p hp => ?_
  rw [glueFun_twoPt β (XDot.abs_ne hβ z), diskFun_fst, diskFun_snd, (xCut_val hβ x y z).1,
    (xCut_val hβ x y z).2, dif_pos hp, dif_pos (by
      change -_ ≤ p.1.1 - _
      have : 0 ≤ p.1.1 := p.1.2
      linarith)]
  set R := expProfile (XDot.par hβ z).abs
  set ϑ : S1 := (glTwist (GluePar.coord x y (XDot.par hβ z)) : S1)
  have h1 : upPt R ϑ (lowPt R ϑ p hp) (by
      change -_ ≤ p.1.1 - _
      have : 0 ≤ p.1.1 := p.1.2
      linarith) = p :=
    Prod.ext (Subtype.ext (sub_add_cancel _ _)) (sub_add_cancel _ _)
  rw [h1, smul_smul, smul_smul, ← add_smul]
  have h2 : -(lowPt R ϑ p hp).1.1 - R / 2 - 2 = -(p.1.1 - R / 2) - 2 := by
    change -(p.1.1 - R) - R / 2 - 2 = _
    ring
  rw [h2, mul_comm, β2_mul hβ, mul_comm, β2_mul hβ, add_comm, hβ.symm, one_smul]

/-- **`𝑓 ∘ ⊕ = (α, h) ↦ (α, β_{-2} · ⊕_a(h))`.** -/
theorem xCut_oplus {p : (xSc o) 0} (hp : p ∈ xDom o) : xCut hβ x y (oplus hβ x y p) =
    (p.1, gluSc N o.δ o.δ_pos.le o.δ_mono hβ p.1 0 p.2) := by
  obtain ⟨α, h⟩ := p
  obtain ⟨u, v, rfl⟩ := exists_reps h
  have e : GluePar.coord x y (XDot.par hβ (oplus hβ x y
      (α, swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u v)))) = α := coord_param x y hp
  have h1 := cutPair_val hβ x y (oplus hβ x y (α, swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u v)))
    (fun p hp i => crd_glueFun hβ x y (param_abs_ne x y α) u v p hp i)
  have h2 := xCut_val hβ x y (oplus hβ x y (α, swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u v)))
  refine Prod.ext e ((val_ext (funext fun p => (h2.1 p).trans (h1.1 p).symm)
    (funext fun p => (h2.2 p).trans (h1.2 p).symm)).trans ?_)
  have e' : GluePar.coord x y (param x y α) = α := coord_param x y hp
  change cutPair hβ (GluePar.coord x y (param x y α)) (fun i => plusRep hβ
    (glLength (GluePar.coord x y (param x y α))) (glTwist (GluePar.coord x y (param x y α))) (u i) (v i)) = _
  rw [e']
  exact (gluSc_eq_cutPair hβ hp.1 hp.2 u v).symm

/-- **Change of the decorations.** -/
theorem oplus_change (x' : D.X.Dec) (y' : D.Y.Dec) {p : (xSc o) 0} (hp : p ∈ xDom o) :
    oplus hβ x y p = oplus hβ x' y' (cis ((x -ᵥ x') + (y -ᵥ y')) * p.1,
      rotSc N o.δ o.δ_pos.le o.δ_mono (-(x' -ᵥ x)) (y' -ᵥ y) 0 p.2) := by
  have e : param x y p.1 = param x' y' (cis ((x -ᵥ x') + (y -ᵥ y')) * p.1) := by
    have h1 := GluePar.chart_change x x' y y' (param x y p.1)
    rw [GluePar.coe_chart, GluePar.coe_chart, coord_param x y hp] at h1
    rw [← h1, param_coord x' y' (param_abs_ne x y p.1)]
  have h2 := diskFun_vadd (N := N) (h0 := o.δ_pos.le) (hmono := o.δ_mono) x y (x' -ᵥ x) (y' -ᵥ y) p.2
  rw [vsub_vadd, vsub_vadd] at h2
  refine XDot.ext' hβ e ?_
  change glueFun β (param x y p.1) _ _ = glueFun β (param x' y' (cis ((x -ᵥ x') + (y -ᵥ y')) * p.1)) _ _
  rw [e, h2]

end Maps

/-! ## 3. The topology and the M-polyfold structure -/

section Structure

lemma isOpen_xDom : IsOpen (xDom o) :=
  (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- `β_{-2} · ⊕_a(h)` depends sc-smoothly on `(a, h)`, for maps from an M-polyfold. -/
theorem isScSmoothOn_gluSc {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {P : MPolyfold X} {U : Set X} {α : X → ℂ} {h : X → (WeightedOrbit.sc o) 0}
    (hα : P.IsScSmoothOn (scPolyfold (ScBanach.const ℂ)) α U)
    (hh : P.IsScSmoothOn (scPolyfold (WeightedOrbit.sc o)) h U) (hB : ∀ x ∈ U, ‖α x‖ < 1 / 4) :
    P.IsScSmoothOn (scPolyfold (WeightedOrbit.sc o))
      (fun x => gluSc N o.δ o.δ_pos.le o.δ_mono hβ (α x) 0 (h x)) U := by
  have hd := isScDomain_famDom (X := WeightedOrbit.sc o)
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 / 4))
  have h0 : IsScSmooth (E := xSc o) (F := WeightedOrbit.sc o)
      (famDom (WeightedOrbit.sc o) (Metric.ball (0 : ℂ) (1 / 4)))
      (fun p => gluSc N o.δ o.δ_pos.le o.δ_mono hβ p.1 0 p.2) :=
    isScSmooth_gluSc_comp hβ hd ((fstSc (ScBanach.const ℂ) (WeightedOrbit.sc o)).isScSmooth hd)
      ((sndSc (ScBanach.const ℂ) (WeightedOrbit.sc o)).isScSmooth hd)
      fun p hp => mem_ball_zero_iff.1 hp
  have h1 := isScSmoothOn_sc (Metric.isOpen_ball.preimage continuous_fst) h0
  exact IsScSmoothOn.comp (f := fun x => ((α x, h x) : (xSc o) 0))
    (g := fun p : (xSc o) 0 => gluSc N o.δ o.δ_pos.le o.δ_mono hβ p.1 0 p.2) h1
    (isScSmoothOn_sc_pair hα hh) fun x hx => mem_ball_zero_iff.2 (hB x hx)

instance : TopologicalSpace (XDot D o hβ) := TopologicalSpace.induced
  (xCut hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)) inferInstance

lemma xCut_injective (x : D.X.Dec) (y : D.Y.Dec) : Injective (xCut (o := o) hβ x y) :=
  LeftInverse.injective (oplus_xCut hβ x y)

lemma isEmbedding_xCut₀ : IsEmbedding (xCut (D := D) (o := o) hβ (Classical.arbitrary D.X.Dec)
    (Classical.arbitrary D.Y.Dec)) := ⟨⟨rfl⟩, xCut_injective hβ _ _⟩

instance : TopologicalSpace.MetrizableSpace (XDot D o hβ) := (isEmbedding_xCut₀ hβ).metrizableSpace

instance : ParacompactSpace (XDot D o hβ) := paracompactSpace_of_metrizableSpace _

variable (o) in
/-- The M-polyfold `{0 < |α| < 1/4} × H^{3,δ}(D, ℝ × ℝᴺ)`. -/
def xDomPolyfold : MPolyfold (xDom o) :=
  subPolyfold (isSubMPolyfold_of_isOpen (scPolyfold (xSc o)) (isOpen_xDom (o := o)))

lemma isScSmoothMap_xDom_val : (xDomPolyfold o).IsScSmoothMap (scPolyfold (xSc o)) Subtype.val :=
  subPolyfold_inclusion_isScSmooth _

/-- `𝑓 ∘ ⊕` is sc-smooth. -/
theorem isScSmoothOn_xCut_oplus (x : D.X.Dec) (y : D.Y.Dec) :
    (scPolyfold (xSc o)).IsScSmoothOn (scPolyfold (xSc o))
      (xCut hβ x y ∘ oplus hβ x y) (xDom o) := by
  have h1 := (isScSmoothMap_sc_fst (E := ScBanach.const ℂ) (F := WeightedOrbit.sc o)).mono
    (isOpen_xDom (o := o)) (subset_univ _)
  have h2 := (isScSmoothMap_sc_snd (E := ScBanach.const ℂ) (F := WeightedOrbit.sc o)).mono
    (isOpen_xDom (o := o)) (subset_univ _)
  exact (isScSmoothOn_sc_pair h1 (isScSmoothOn_gluSc hβ h1 h2 fun p hp => hp.2)).congr
    fun p hp => (xCut_oplus hβ x y hp).symm

theorem isImprinting_oplus₀ : IsImprinting (xDomPolyfold o) fun p : xDom o =>
    oplus (D := D) hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p : (xSc o) 0) := by
  have hc : Continuous fun p : xDom o =>
      oplus (D := D) hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p : (xSc o) 0) :=
    (isEmbedding_xCut₀ hβ).continuous_iff.2
      (continuousOn_iff_continuous_domRestrict.1
        (isScSmoothOn_xCut_oplus (D := D) (o := o) hβ _ _).continuousOn)
  have hP : ParacompactSpace (xDom o) := inferInstance
  refine isImprinting_of_isOpen (isOpen_xDom (o := o)) ?_ inferInstance fun z =>
    ⟨univ, xCut hβ _ _, mem_univ z, isOpen_univ, fun z _ => ⟨xCut_mem hβ _ _ z, oplus_xCut hβ _ _ z⟩, ?_⟩
  · exact isQuotientMap_of_local_sections hc fun z =>
      ⟨univ, fun z => ⟨xCut hβ _ _ z, xCut_mem hβ _ _ z⟩, isOpen_univ, mem_univ z,
        ((isEmbedding_xCut₀ hβ).continuous.subtype_mk _).continuousOn, fun z _ => oplus_xCut hβ _ _ z⟩
  · rw [preimage_univ, inter_univ]
    exact isScSmoothOn_xCut_oplus hβ _ _

variable (D o) in
/-- **The M-polyfold `Ẋ_D³(ℝ × ℝᴺ)`** (Fact 3.29). -/
def xdotPolyfold : MPolyfold (XDot D o hβ) := (isImprinting_oplus₀ hβ).toMPolyfold

lemma isImprintedStructure_oplus₀ : IsImprintedStructure (xDomPolyfold o)
    (fun p : xDom o => oplus (D := D) hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p : (xSc o) 0))
    (xdotPolyfold D o hβ) := (isImprinting_oplus₀ hβ).isImprintedStructure

lemma isScSmoothMap_xCut₀ : (xdotPolyfold D o hβ).IsScSmoothMap (scPolyfold (xSc o))
    (xCut hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)) := by
  have h := IsScSmoothOn.comp (isScSmoothOn_xCut_oplus (o := o) hβ (Classical.arbitrary D.X.Dec)
    (Classical.arbitrary D.Y.Dec)) (isScSmoothMap_xDom_val (o := o)) (fun p _ => p.2)
  exact (isImprintedStructure_oplus₀ (D := D) (o := o) hβ).isScSmoothMap_iff.2 h

/-- The change of decorations `(α, h) ↦ (cis(..) α, h rotated)` is sc-smooth. -/
lemma isScSmoothMap_rho (c : ℂ) (θ θ' : S1) : (scPolyfold (xSc o)).IsScSmoothMap (scPolyfold (xSc o))
    (fun p => ((c * p.1, rotSc N o.δ o.δ_pos.le o.δ_mono θ θ' 0 p.2) : (xSc o) 0)) := by
  have h1 : (scPolyfold (ScBanach.const ℂ)).IsScSmoothMap (scPolyfold (ScBanach.const ℂ))
      (fun w : ℂ => c * w) := isScSmoothOn_sc isOpen_univ
    (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      (contDiff_const.mul contDiff_id).contDiffOn)
  exact isScSmoothOn_sc_pair
    (IsScSmoothOn.comp (f := fun p : (xSc o) 0 => p.1) (g := fun w : ℂ => c * w) h1
      isScSmoothMap_sc_fst (mapsTo_univ _ _))
    (IsScSmoothOn.comp (isScSmoothMap_op (rotSc N o.δ o.δ_pos.le o.δ_mono θ θ')) isScSmoothMap_sc_snd (mapsTo_univ _ _))

lemma rho_mem (θ : S1) {p : (xSc o) 0} (hp : p ∈ xDom o) (h : (WeightedOrbit.sc o) 0) :
    ((cis θ * p.1, h) : (xSc o) 0) ∈ xDom o := by
  have h1 : ‖cis θ‖ = 1 := norm_cis θ
  refine ⟨mul_ne_zero (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)) hp.1, ?_⟩
  change ‖cis θ * p.1‖ < _
  rw [norm_mul, h1, one_mul]; exact hp.2

/-- **`𝑓` is sc-smooth**, for all decorations. -/
theorem isScSmoothMap_xCut (x : D.X.Dec) (y : D.Y.Dec) :
    (xdotPolyfold D o hβ).IsScSmoothMap (scPolyfold (xSc o)) (xCut hβ x y) := by
  set x₀ := Classical.arbitrary D.X.Dec
  set y₀ := Classical.arbitrary D.Y.Dec
  have h1 := isScSmoothMap_rho (o := o) (cis ((x₀ -ᵥ x) + (y₀ -ᵥ y))) (-(x -ᵥ x₀)) (y -ᵥ y₀)
  have h2 := IsScSmoothOn.comp h1 (isScSmoothMap_xCut₀ (D := D) (o := o) hβ) (mapsTo_univ _ _)
  have h3 := IsScSmoothOn.comp (isScSmoothOn_xCut_oplus (o := o) hβ x y) h2
    fun z _ => rho_mem _ (xCut_mem hβ x₀ y₀ z) _
  refine h3.congr fun z _ => ?_
  have h4 := oplus_change hβ x₀ y₀ x y (xCut_mem hβ x₀ y₀ z)
  rw [oplus_xCut] at h4
  exact congrArg (xCut hβ x y) h4.symm

/-- **`⊕` is sc-smooth** on the open set `xDom o`, for all decorations. -/
theorem isScSmoothOn_oplus (x : D.X.Dec) (y : D.Y.Dec) :
    (scPolyfold (xSc o)).IsScSmoothOn (xdotPolyfold D o hβ) (oplus hβ x y) (xDom o) := by
  classical
  set x₀ := Classical.arbitrary D.X.Dec
  set y₀ := Classical.arbitrary D.Y.Dec
  refine (isImprintedStructure_oplus₀ hβ).isScSmoothOn_of_lift (isOpen_xDom (o := o)) fun p hp =>
    ⟨xDom o, fun q => if h : q ∈ xDom o then ⟨_, rho_mem ((x -ᵥ x₀) + (y -ᵥ y₀)) h
      (rotSc N o.δ o.δ_pos.le o.δ_mono (-(x₀ -ᵥ x)) (y₀ -ᵥ y) 0 q.2)⟩ else ⟨p, hp⟩, hp, ?_, fun q hq => ?_⟩
  · refine isScSmoothOn_subPolyfold_of_val _ (((isScSmoothMap_rho (o := o) (cis ((x -ᵥ x₀) + (y -ᵥ y₀)))
      (-(x₀ -ᵥ x)) (y₀ -ᵥ y)).mono (isOpen_xDom (o := o)) (subset_univ _)).congr fun q hq => ?_)
    simp only [dif_pos hq]
  · simp only [dif_pos hq]
    exact (oplus_change hβ x y x₀ y₀ hq).symm

/-- **The structure of `Ẋ` is the one given by `⊕`**, for all decorations `x̂`, `ŷ`. -/
theorem isImprintedStructure_oplus (x : D.X.Dec) (y : D.Y.Dec) :
    IsImprintedStructure (xDomPolyfold o) (fun p : xDom o => oplus hβ x y p) (xdotPolyfold D o hβ) where
  isScSmoothMap := IsScSmoothOn.comp (isScSmoothOn_oplus hβ x y) isScSmoothMap_xDom_val fun p _ => p.2
  exists_section z := ⟨univ, fun z => ⟨xCut hβ x y z, xCut_mem hβ x y z⟩, mem_univ z,
    isScSmoothOn_subPolyfold_of_val _ (isScSmoothMap_xCut hβ x y), fun z _ => oplus_xCut hβ x y z⟩

/-- **Maps into `Ẋ`**: `f` is sc-smooth if and only if `𝑓 ∘ f` is. -/
theorem isScSmoothOn_xdot_iff {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {P : MPolyfold X} {U : Set X} {f : X → XDot D o hβ} (x : D.X.Dec) (y : D.Y.Dec) :
    P.IsScSmoothOn (xdotPolyfold D o hβ) f U ↔
      P.IsScSmoothOn (scPolyfold (xSc o)) (fun p => xCut hβ x y (f p)) U := by
  refine ⟨fun h => IsScSmoothOn.comp (isScSmoothMap_xCut hβ x y) h (mapsTo_univ _ _), fun h =>
    (IsScSmoothOn.comp (isScSmoothOn_oplus hβ x y) h fun p _ => xCut_mem hβ x y _).congr
      fun p _ => oplus_xCut hβ x y (f p)⟩

instance : Nonempty (XDot D o hβ) :=
  ⟨oplus hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) 0⟩

end Structure

end SFT
