import SFT.Orbit.OrbitPiece

/-!
# The set `Y` and the gluing `⊕̄ : V → Y` at a periodic orbit

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.14, 3.15, 3.19; blueprint 7.2–7.5.

## The representation of the elements of `Y`

`Y = ({0} × Z_D) ⊔ X`, `X = (0,1) × Ẋ_D³(ℝ × ℝᴺ)`.

* **`YD D o hβ := Z_D ⊕ ((0,1) × Ẋ)`**, a disjoint union of two types.  `YD.node u` is the point `(0, u)`, and `YD.glued r z`
  is the point `(r, (a, w))`, `z = (a, w)`.  `YD.rec` distinguishes the two cases; no cast between types depending
  on `a` occurs.
* At `r = 0` the angle `[x̂, ŷ]` is a component of the triple `u = (ũ^x, [x̂, ŷ], ũ^y)`: the two maps determine it only up to
  `1/k`, and `a = 0` has no angle.  At `r > 0` the angle is part of `a ≠ 0`.
* A map `w` on `Z_a ⊆ D_x × D_y` is a function on `D_x × D_y`, zero outside `Z_a` (`SFT.Orbit.GluedMaps`).  So `(a, w) = (a', w')`
  if and only if `a = a'` and the values agree.  The class `H³` is a condition (`MemH3`), which
  does not depend on the representative of the angle (`memH3_iff`).
* In the coordinates `σ⁺_x̂₀`, `σ⁻_ŷ₀` of two fixed decorations, `α ∈ ℂ` the coordinate of `a`, `R = φ(|α|)`, `α = |α|e^{-2πiϑ}`, the
  map `w` is `(s,t) ↦ w(twoPt x̂₀ ŷ₀ (s,t) (s - R, t - ϑ))`, `0 ≤ s ≤ R`.
* All computations with `(a, w)` go through the two maps `xCut` (`𝑓`, sc-smooth and injective, with values in
  `ℂ ⊕ H^{3,δ}`) and `oplus` (`⊕`, sc-smooth), `⊕ ∘ 𝑓 = id`.
* **All maps with domain `V` are defined on `[0,1) × Z_D`**, with an arbitrary value outside of `V`: `aBar`, `gluedPt`, `glueBar`.
  Smoothness is stated as `IsScSmoothOn` on open subsets of `[0,1) × Z_D`; `isScSmoothOn_of_lift` reduces it to the parameters
  `(r, (c^x, c^y, m, ϑ), h) ∈ (ℝ × ℝ⁴) ⊕ H^{3,δ}`.
* The key formula is **`gluedPt_zdLift`**: for `r > 0` and `u = Ξ(c^x, c^y, m, ϑ) + h`,
  `⊕̄(r, u) = (r, ⊕(α, cutQ(R, c^x, m, ϑ) + h))`.

## Contents

* `tShift c`: `c ∗ (b, v) = (b + c, v)`; `gluedFun β (r, u)`: the map `β(s - R/2) ũ^x + β(-s' - R/2) (φ(r) ∗ ũ^y)` of (3.8).
* `gluedFun_eq`, **`gluedFun_twoPt`** (blueprint 7.4): on `Z_a` it is `q^x + ⊕_a(h)`; `memH3_gluedFun`: it is of class `H³`.
* **`gluedPt`**, **`glueBar hβ : [0,1) × Z_D → Y`**; `glueBar_node`, `glueBar_glued`; `rBarY`, `aBarY`, `rBarY_glueBar`, `aBarY_glueBar`.
* `vPos D o = {(r, u) ∈ V : r > 0}`, **`isScSmoothOn_gluedPt`**, **`isScSmoothOn_gluePos`**: `⊕̄ : V ∩ {r > 0} → X` is sc-smooth.
* The topology of `Y`: the quotient topology of `⊕̄ : V → Y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-! ## 1. The set `Y` -/

section Y

variable (D o) in
/-- **The set `X = (0,1) × Ẋ_D³(ℝ × ℝᴺ)`** (Definition 3.14). -/
abbrev XD {β : ℝ → ℝ} (hβ : IsCutoff β) : Type := Ioo (0 : ℝ) 1 × XDot D o hβ

variable (D o) in
/-- **The set `Y = ({0} × Z_D) ⊔ X`** (Definition 3.15). -/
def YD {β : ℝ → ℝ} (hβ : IsCutoff β) : Type := ZD D o ⊕ XD D o hβ

/-- The point `(0, u)`. -/
def YD.node (u : ZD D o) : YD D o hβ := Sum.inl u

/-- The point `(r, (a, w))`, `r > 0`. -/
def YD.glued (z : XD D o hβ) : YD D o hβ := Sum.inr z

@[elab_as_elim]
lemma YD.ind {p : YD D o hβ → Prop} (h0 : ∀ u, p (YD.node hβ u)) (h1 : ∀ z, p (YD.glued hβ z))
    (y : YD D o hβ) : p y := by
  cases y with
  | inl u => exact h0 u
  | inr z => exact h1 z

lemma YD.node_injective : Injective (YD.node (D := D) (o := o) hβ) := Sum.inl_injective

lemma YD.glued_injective : Injective (YD.glued (D := D) (o := o) hβ) := Sum.inr_injective

lemma YD.node_ne_glued (u : ZD D o) (z : XD D o hβ) : YD.node hβ u ≠ YD.glued hβ z := Sum.inl_ne_inr

/-- `r̄ : Y → [0,1)`. -/
def rBarY (y : YD D o hβ) : Ico (0 : ℝ) 1 :=
  Sum.elim (fun _ => ⟨0, le_rfl, one_pos⟩) (fun z => ⟨z.1, z.1.2.1.le, z.1.2.2⟩) y

/-- `ā : Y → 𝔹_D`. -/
def aBarY (y : YD D o hβ) : D.GluePar :=
  Sum.elim (fun u => GluePar.mk ⟨0, by norm_num⟩ u.1.2.1) (fun z => XDot.par hβ z.2) y

@[simp] lemma rBarY_node (u : ZD D o) : (rBarY hβ (YD.node hβ u) : ℝ) = 0 := rfl

@[simp] lemma rBarY_glued (z : XD D o hβ) : (rBarY hβ (YD.glued hβ z) : ℝ) = z.1 := rfl

@[simp] lemma aBarY_glued (z : XD D o hβ) : aBarY hβ (YD.glued hβ z) = XDot.par hβ z.2 := rfl

instance ioo_paracompact : ParacompactSpace (XD D o hβ) := paracompactSpace_of_metrizableSpace _

variable (D o) in
/-- **`X` as an M-polyfold**, the product of `(0,1)` and `Ẋ`. -/
def xPolyfold : MPolyfold (XD D o hβ) := iooPolyfold.prod (xdotPolyfold D o hβ)

end Y

/-! ## 2. The glued map of Definition 3.19 -/

section Glued

/-- The action of `ℝ` on `ℝ × ℝᴺ`: `c ∗ (b, v) = (b + c, v)`. -/
def tShift (c : ℝ) (w : Tgt N) : Tgt N := (w.1 + c, w.2)

variable (β) in
/-- **The glued map** `β(s - R/2) ũ^x + β(-s' - R/2) (φ(r) ∗ ũ^y)` on `Z_a`, `a = a(r, u)`, `R = φ(|a|)`
(Definition 3.19, (3.8)). -/
def gluedFun (p : Ico (0 : ℝ) 1 × ZD D o) : D.X.Pt × D.Y.Pt → Tgt N :=
  glueFun β (aBar p) p.2.1.1 fun z => tShift (expProfile p.1) (p.2.1.2.2 z)

lemma gluedFun_of_notMem (p : Ico (0 : ℝ) 1 × ZD D o) {z : D.X.Pt × D.Y.Pt} (hz : z ∉ Z (aBar p)) :
    gluedFun β p z = 0 := glueFun_of_notMem hz

variable (D o) in
/-- The open subset `V ∩ {r > 0}` of `[0,1) × Z_D`. -/
def vPos : Set (Ico (0 : ℝ) 1 × ZD D o) := {p | p ∈ vSet D o ∧ 0 < (p.1 : ℝ)}

lemma isOpen_vPos : IsOpen (vPos D o) :=
  isOpen_vSet.inter (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))

/-- For every `r ∈ (0,1)` there is a point `(r, u)` in `V`. -/
lemma vPos_nonempty (r : Ioo (0 : ℝ) 1) : ∃ u : ZD D o, ((⟨r, r.2.1.le, r.2.2⟩ : Ico (0 : ℝ) 1), u) ∈ vPos D o := by
  obtain ⟨u, hu⟩ := exists_mem_vSet (D := D) (o := o) ⟨r, r.2.1.le, r.2.2⟩
  exact ⟨u, hu, r.2.1⟩

lemma abs_aBar_ne {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) : (aBar p).abs ≠ 0 :=
  fun h' => h.2.ne' ((abs_aBar_eq_zero_iff h.1).1 h')

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- The parameters `(R, c^x, m, ϑ)` of the orbit cylinder, `T R = φ(r) + c^y - c^x`. -/
def parQ (T : ℝ) (q : ℝ × W4) : W4 :=
  ((expProfile q.1 + (q.2.2.1 - q.2.1)) / T, q.2.1, q.2.2.2.1, q.2.2.2.2)

variable {r : Ico (0 : ℝ) 1} {p : (zdSc o) 0} (h : (r, zdLift hγ₀ x₀ y₀ p) ∈ vPos D o)

include h in
lemma expProfile_aBar_zdLift :
    expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs = (parQ o.T ((r : ℝ), p.1)).1 := by
  have h1 := mul_expProfile_aBar h.1 h.2
  change _ = expProfile r + zdC (zdLift hγ₀ x₀ y₀ p) at h1
  rw [zdC_zdLift] at h1
  exact (eq_div_iff o.T_pos.ne').2 ((mul_comm _ _).trans h1)

include h in
/-- The twist of `a` is `ϑ`, modulo `ℤ`. -/
lemma coe_glTwist_aBar :
    (glTwist (GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p))) : S1) = (p.1.2.2.2 : S1) := by
  have h1 : ((r : ℝ), p.1.2.1 - p.1.1) ∈ lengthDomain o.T := by
    have : ((r : ℝ), zdC (zdLift hγ₀ x₀ y₀ p)) ∈ lengthDomain o.T := h.1
    rwa [zdC_zdLift] at this
  obtain ⟨n, hn⟩ := glTwist_orbitGluing h.2 (lengthDomain_subset_rhoDomain o.T_pos h1) p.1.2.2.2
  rw [coord_aBar_zdLift hγ₀ x₀ y₀ h.1, hn, coeCircle_add_intCast]

include h in
/-- **The key identity** (blueprint 7.4): on `Z_a` one has `φ(r) ∗ q^y = q^x`, so that the glued map is `q^x + ⊕_a(h)`. -/
theorem gluedFun_twoPt (z : HalfP) (hz : z.1.1 ≤ expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs) :
    gluedFun β (r, zdLift hγ₀ x₀ y₀ p) (twoPt x₀ y₀ z
      (lowPt (expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs)
        (glTwist (GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p))) : S1) z hz)) =
      β (z.1.1 - expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs / 2) •
          (orbQ o γ₀ p.1.1 (p.1.2.2.1 : S1) z.1.1 z.2 + valP p.2 z) +
        β (-(z.1.1 - expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs / 2)) •
          (orbQ o γ₀ p.1.1 (p.1.2.2.1 : S1) z.1.1 z.2 +
            valN p.2 (lowPt (expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs)
              (glTwist (GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p))) : S1) z hz)) := by
  have hR := mul_expProfile_aBar h.1 h.2
  change o.T * _ = expProfile r + zdC (zdLift hγ₀ x₀ y₀ p) at hR
  rw [zdC_zdLift] at hR
  have hϑ := coe_glTwist_aBar hγ₀ x₀ y₀ h
  rw [gluedFun, glueFun_twoPt β (abs_aBar_ne h), zdLift_fst, zdLift_snd]
  congr 2
  generalize valN p.2 _ = v
  refine Prod.ext ?_ ?_
  · change o.T * (z.1.1 - expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs) + p.1.2.1 + v.1 + expProfile r =
      o.T * z.1.1 + p.1.1 + v.1
    linear_combination -hR
  · change γ₀ (o.k • (z.2 - _) + _ + _) + v.2 = γ₀ (o.k • z.2 + _) + v.2
    rw [hϑ]
    congr 2
    rw [smul_sub]; abel

include h in
/-- The glued map is `⊕_a(cutQ + h)`. -/
theorem gluedFun_eq : gluedFun β (r, zdLift hγ₀ x₀ y₀ p) =
    glueFun β (aBar (r, zdLift hγ₀ x₀ y₀ p))
      (diskFun x₀ y₀ (cutQ hβ hγ₀ (parQ o.T ((r : ℝ), p.1)) + p.2)).1
      (diskFun x₀ y₀ (cutQ hβ hγ₀ (parQ o.T ((r : ℝ), p.1)) + p.2)).2 := by
  refine ext_twoPt (abs_aBar_ne h) (fun _ hz => glueFun_of_notMem hz)
    (fun _ hz => glueFun_of_notMem hz) x₀ y₀ fun z hz => ?_
  rw [gluedFun_twoPt hγ₀ x₀ y₀ h, glueFun_twoPt β (abs_aBar_ne h), diskFun_fst, diskFun_snd, valP_add,
    valN_add, valP_cutQ, valN_cutQ, ← expProfile_aBar_zdLift hγ₀ x₀ y₀ h]
  have hϑ := coe_glTwist_aBar hγ₀ x₀ y₀ h
  generalize valN p.2 _ = v
  generalize expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs = R at *
  have e1 : (lowPt R (glTwist (GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p))) : S1) z hz).1.1 =
      z.1.1 - R := rfl
  have e2 : (lowPt R (glTwist (GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p))) : S1) z hz).2 +
      (p.1.2.2.2 : S1) = z.2 := by
    rw [← hϑ]; exact sub_add_cancel _ _
  change _ = _ • (β (z.1.1 - R / 2 - 2) • orbQ o γ₀ p.1.1 (p.1.2.2.1 : S1) z.1.1 z.2 + _) +
    _ • (β (-_ - R / 2 - 2) • orbQ o γ₀ p.1.1 (p.1.2.2.1 : S1) (_ + R) (_ + (p.1.2.2.2 : S1)) + _)
  rw [e1, e2, sub_add_cancel, show -(z.1.1 - R) - R / 2 - 2 = -(z.1.1 - R / 2) - 2 by ring]
  simp only [smul_add, smul_smul]
  rw [mul_comm (β (z.1.1 - R / 2)), β2_mul hβ, mul_comm (β (-(z.1.1 - R / 2))), β2_mul hβ]

include hβ in
/-- **The glued map is of class `H³` on `Z_a`.** -/
theorem memH3_gluedFun {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) :
    MemH3 o.δ_pos.le (aBar p) (gluedFun β p) := by
  obtain ⟨r, u⟩ := p
  obtain ⟨p, rfl⟩ := zdLift_surjective o.nonempty_cls.some_mem (Classical.arbitrary D.X.Dec)
    (Classical.arbitrary D.Y.Dec) u
  rw [gluedFun_eq hβ _ _ _ h]
  exact memH3_glueFun hβ _ _ (abs_aBar_ne h) _

open Classical in
/-- **The point `(a, w) ∈ Ẋ` of Definition 3.19**, for `(r, u) ∈ V` with `r > 0`. -/
def gluedPt (p : Ico (0 : ℝ) 1 × ZD D o) : XDot D o hβ :=
  if h : p ∈ vPos D o then XDot.mk' hβ (aBar p) (gluedFun β p) (abs_aBar_ne h)
    (fun _ hz => gluedFun_of_notMem p hz) (memH3_gluedFun hβ h) else Classical.arbitrary _

lemma par_gluedPt {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) :
    XDot.par hβ (gluedPt hβ p) = aBar p := by rw [gluedPt, dif_pos h]; rfl

lemma map_gluedPt {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) :
    XDot.map hβ (gluedPt hβ p) = gluedFun β p := by rw [gluedPt, dif_pos h]; rfl

include h in
/-- **The gluing in the parameters**: `⊕̄(r, Ξ(c^x, c^y, m, ϑ) + h) = ⊕(α, cutQ(R, c^x, m, ϑ) + h)`. -/
theorem gluedPt_zdLift : gluedPt hβ (r, zdLift hγ₀ x₀ y₀ p) =
    oplus hβ x₀ y₀ (parGl o.T ((r : ℝ), p.1), cutQ hβ hγ₀ (parQ o.T ((r : ℝ), p.1)) + p.2) := by
  have e : param x₀ y₀ (parGl o.T ((r : ℝ), p.1)) = aBar (r, zdLift hγ₀ x₀ y₀ p) := by
    have h1 : parGl o.T ((r : ℝ), p.1) = GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p)) :=
      (coord_aBar_zdLift hγ₀ x₀ y₀ h.1).symm
    rw [h1, param_coord x₀ y₀ (abs_aBar_ne h)]
  refine XDot.ext' hβ ((par_gluedPt hβ h).trans e.symm) ((map_gluedPt hβ h).trans ?_)
  change _ = glueFun β (param x₀ y₀ (parGl o.T ((r : ℝ), p.1))) _ _
  rw [e]; exact gluedFun_eq hβ hγ₀ x₀ y₀ h

end Glued

/-! ## 3. The map `⊕̄` -/

section Bar

/-- `[0,1) → (0,1)`, the identity for `r > 0`. -/
def posPart (r : Ico (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  if h : 0 < (r : ℝ) then ⟨r, h, r.2.2⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

lemma coe_posPart {r : Ico (0 : ℝ) 1} (h : 0 < (r : ℝ)) : (posPart r : ℝ) = r := by
  rw [posPart, dif_pos h]

/-- `⊕̄` on `V ∩ {r > 0}`, with values in `X`. -/
def gluePos (p : Ico (0 : ℝ) 1 × ZD D o) : XD D o hβ := (posPart p.1, gluedPt hβ p)

/-- **The map `⊕̄ : V → Y`** (Definition 3.19): `⊕̄(0, u) = (0, u)`, `⊕̄(r, u) = (r, (a, w))` for `r > 0`. -/
def glueBar (p : Ico (0 : ℝ) 1 × ZD D o) : YD D o hβ :=
  if 0 < (p.1 : ℝ) then YD.glued hβ (gluePos hβ p) else YD.node hβ p.2

lemma glueBar_node {p : Ico (0 : ℝ) 1 × ZD D o} (h : (p.1 : ℝ) = 0) :
    glueBar hβ p = YD.node hβ p.2 := if_neg (by rw [h]; exact lt_irrefl _)

lemma glueBar_glued {p : Ico (0 : ℝ) 1 × ZD D o} (h : 0 < (p.1 : ℝ)) :
    glueBar hβ p = YD.glued hβ (gluePos hβ p) := if_pos h

/-- **`r̄ ∘ ⊕̄ = r̄`.** -/
theorem rBarY_glueBar (p : Ico (0 : ℝ) 1 × ZD D o) : rBarY hβ (glueBar hβ p) = p.1 := by
  rcases p.1.2.1.eq_or_lt with h | h
  · rw [glueBar_node hβ h.symm]; exact Subtype.ext h
  · rw [glueBar_glued hβ h]; exact Subtype.ext (coe_posPart h)

/-- **`ā ∘ ⊕̄ = a`** on `V`. -/
theorem aBarY_glueBar {p : Ico (0 : ℝ) 1 × ZD D o} (hp : p ∈ vSet D o) :
    aBarY hβ (glueBar hβ p) = aBar p := by
  rcases p.1.2.1.eq_or_lt with h | h
  · rw [glueBar_node hβ h.symm, aBar_of_mem hp]
    refine GluePar.mk_eq_mk.2 ⟨Subtype.ext ?_, Or.inr rfl⟩
    exact ((orbitRho_eq_zero_iff (lengthDomain_subset_rhoDomain o.T_pos hp)).2 h.symm).symm
  · rw [glueBar_glued hβ h, aBarY_glued]; exact par_gluedPt hβ ⟨hp, h⟩

/-- `⊕̄⁻¹(X) ∩ V = V ∩ {r > 0}`. -/
lemma glueBar_mem_range_glued_iff (p : Ico (0 : ℝ) 1 × ZD D o) :
    glueBar hβ p ∈ range (YD.glued (D := D) (o := o) hβ) ↔ 0 < (p.1 : ℝ) := by
  refine ⟨fun ⟨z, hz⟩ => ?_, fun h => ⟨_, (glueBar_glued hβ h).symm⟩⟩
  by_contra h
  rw [glueBar, if_neg h] at hz
  exact YD.node_ne_glued hβ _ _ hz.symm

/-- **The quotient topology of `⊕̄ : V → Y`** on `Y`. -/
instance : TopologicalSpace (YD D o hβ) :=
  TopologicalSpace.coinduced (fun p : vSet D o => glueBar hβ p.1) inferInstance

lemma continuous_glueBar : Continuous fun p : vSet D o => glueBar hβ p.1 := continuous_coinduced_rng

lemma isOpen_yd_iff {W : Set (YD D o hβ)} :
    IsOpen W ↔ IsOpen ((fun p : vSet D o => glueBar hβ p.1) ⁻¹' W) := isOpen_coinduced

end Bar

/-! ## 4. Smoothness for `r > 0` -/

section Smooth

/-- The open set of the parameters with `r > 0`. -/
def parPos (T : ℝ) : Set (ℝ × W4) := parOpen T ∩ {q | 0 < q.1}

lemma isOpen_parPos (T : ℝ) : IsOpen (parPos T) :=
  (isOpen_parOpen T).inter (isOpen_lt continuous_const continuous_fst)

lemma contDiffOn_expProfile : ContDiffOn ℝ ∞ expProfile (Ioi 0) :=
  ((contDiffOn_id.inv fun _ hx => (ne_of_gt hx)).exp).sub contDiffOn_const

lemma contDiffOn_parQ (T : ℝ) : ContDiffOn ℝ ∞ (parQ T) (parPos T) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × W4 => expProfile q.1) (parPos T) :=
    contDiffOn_expProfile.comp contDiff_fst.contDiffOn fun q hq => hq.2
  have h2 : ContDiff ℝ ∞ fun q : ℝ × W4 => q.2.2.1 - q.2.1 := by fun_prop
  have h3 : ContDiff ℝ ∞ fun q : ℝ × W4 => (q.2.1, q.2.2.2.1, q.2.2.2.2) := by fun_prop
  exact ((h1.add h2.contDiffOn).div_const T).prodMk h3.contDiffOn

lemma parGl_mem {T : ℝ} {q : ℝ × W4} (hq : q ∈ parPos T) : parGl T q ≠ 0 ∧ ‖parGl T q‖ < 1 / 4 := by
  refine ⟨fun h => hq.2.ne' ((orbitGluing_eq_zero_iff hq.1.1 _).1 h), ?_⟩
  rw [parGl, norm_orbitGluing (le_of_lt hq.2) hq.1.1]
  exact hq.1.2

/-- **`(r, u) ↦ (a, w)` is sc-smooth** on `V ∩ {r > 0}`. -/
theorem isScSmoothOn_gluedPt : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (xdotPolyfold D o hβ)
    (gluedPt hβ) (vPos D o) := by
  set hγ := o.nonempty_cls.some_mem
  set x₀ := Classical.arbitrary D.X.Dec
  set y₀ := Classical.arbitrary D.Y.Dec
  have hO : IsOpen {q : (rParSc o) 0 | q.1 ∈ parPos o.T} := (isOpen_parPos o.T).preimage continuous_fst
  have h0 := (isScSmoothMap_sc_fst (E := ScBanach.const (ℝ × W4)) (F := WeightedOrbit.sc o)).mono hO
    (subset_univ _)
  have h1 : (scPolyfold (rParSc o)).IsScSmoothOn (scPolyfold (ScBanach.const ℂ))
      (fun q => parGl o.T q.1) {q | q.1 ∈ parPos o.T} :=
    IsScSmoothOn.comp (isScSmoothOn_const_const (isOpen_parPos o.T)
      ((contDiffOn_parGl o.T).mono inter_subset_left)) h0 fun q hq => hq
  have h2 : (scPolyfold (rParSc o)).IsScSmoothOn (scPolyfold (WeightedOrbit.sc o))
      (fun q => cutQ hβ hγ (parQ o.T q.1)) {q | q.1 ∈ parPos o.T} :=
    IsScSmoothOn.comp (isScSmoothMap_cutQ hβ hγ) (IsScSmoothOn.comp
      (isScSmoothOn_const_const (isOpen_parPos o.T) (contDiffOn_parQ o.T)) h0 fun q hq => hq)
        (mapsTo_univ _ _)
  have h3 := isScSmoothOn_sc_add h2 ((isScSmoothMap_sc_snd (E := ScBanach.const (ℝ × W4))
    (F := WeightedOrbit.sc o)).mono hO (subset_univ _))
  have h4 := IsScSmoothOn.comp (isScSmoothOn_oplus (o := o) hβ x₀ y₀) (isScSmoothOn_sc_pair h1 h3)
    fun q hq => parGl_mem hq
  exact isScSmoothOn_of_lift hγ x₀ y₀ isOpen_vPos fun r p hp =>
    ⟨{q | q.1 ∈ parPos o.T}, _, ⟨mem_parOpen hγ x₀ y₀ hp.1, hp.2⟩, h4, fun r' p' h' _ =>
      (gluedPt_zdLift hβ hγ x₀ y₀ h').symm⟩

/-- **`⊕̄ : V ∩ {r > 0} → X` is sc-smooth** (Lemma 3.31 (4)). -/
theorem isScSmoothOn_gluePos : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (xPolyfold D o hβ)
    (gluePos hβ) (vPos D o) := by
  refine IsScSmoothOn.prodMk (isScSmoothOn_ioo_iff.2 ?_) (isScSmoothOn_gluedPt hβ)
  have h : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothMap (scPolyfold (ScBanach.const ℝ))
      (fun q => (q.1 : ℝ)) := IsScSmoothOn.comp isScSmoothMap_ico_val (isScSmoothMap_fst _ _) (mapsTo_univ _ _)
  exact (h.mono isOpen_vPos (subset_univ _)).congr fun p hp => (coe_posPart hp.2).symm

end Smooth

end SFT
