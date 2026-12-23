import GWMemoir.P1Ht9

/-!
# The realisation at every point of a chart at a twisted nodal centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), (4.18)
(p. 116) and Theorem 1.12 (p. 9), for the charts of `GWMemoir.P1Hf3`.

* `P1htReal`: a realisation (`P1Bz10At`) in which `0` represents the form `0`, and in which `∂̄`
  vanishes when it is represented by `0` and has a closed zero set;
* `p1htReal0`, `p1htRealSa`: over `a = 0` and over `a ≠ 0`;
* **`p1htAt`**: the realisation at every point `(a, η)` of the chart, with the section `g + s_A`;
* **`p1ht_hz0`**, **`p1ht_hz1`**: `∂̄` of the object vanishes iff `g + s_A` does.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A realisation with zeros**: `0` represents `0`, and `∂̄ u = 0` when `∂̄ u` is represented by
`0` and its zero set is closed. -/
structure P1htReal (L : Type 1) [Zero L] (g₀ : L) (J : L → L) {m : ℕ} (X : NodalSurface m)
    (u : X.S → S2) extends P1Bz10At L g₀ J X u where
  zero : Rep 0 0
  van : Rep 0 (X.dbar jStd u) → IsClosed {y | X.dbar jStd u y = 0} → X.dbar jStd u = 0

namespace P1htReal

variable {L : Type 1} [Zero L] {g₀ : L} {J : L → L} {m : ℕ} {X : NodalSurface m} {u : X.S → S2}
  (P : P1htReal L g₀ J X u)
include P

/-- **`∂̄ u = 0` implies `g₀ = 0`.** -/
theorem hz0 (h : X.dbar jStd u = 0) : g₀ = 0 := by
  have h1 := P.sec
  rw [h] at h1
  exact P.uniq _ _ _ h1 P.zero

/-- **`g₀ = 0` implies `∂̄ u = 0`**, for `u` continuous with continuous `∂̄ u`. -/
theorem hz1 (h : g₀ = 0) (hu : Continuous u) (hc : IsContForm u (X.dbar jStd u)) :
    X.dbar jStd u = 0 :=
  P.van (h ▸ P.sec) (nodeFib_isClosed_zero hu hc)

end P1htReal

section Eq

variable {L : Type 1} [Zero L] {g₀ : L} {J : L → L}

/-- A realisation along equal maps. -/
def P1htReal.mapEq {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (P : P1htReal L g₀ J X u)
    {u' : X.S → S2} (h : u = u') : P1htReal L g₀ J X u' := h ▸ P

/-- A realisation along equal stable maps. -/
def P1htReal.objEq {m n : ℕ} {d : ℝ} {α α' : StableMap omS2 m n d}
    (P : P1htReal L g₀ J α.dom α.u) (h : α = α') : P1htReal L g₀ J α'.dom α'.u := h ▸ P

end Eq

/-! ## 1. Over `a = 0` -/

lemma p1ht_rep_zero {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (0 : Form E2 T.X) 0 := by
  have h := p1bz9_ex_form (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    ((0 : (ntFib C) 0)).2
  obtain ⟨ξ, -, hr⟩ := h
  have h1 := hr.sub hr
  rwa [sub_self, sub_self] at h1

lemma p1ht_comp_zero (K : E2 →L[ℝ] E2) : K.comp (0 : E2 →L[ℝ] E2) = 0 :=
  ContinuousLinearMap.comp_zero K

lemma p1ht_zero_anti {m : ℕ} (X : NodalSurface m) (q : S2) (y : X.S) :
    (0 : E2 →L[ℝ] E2) ∈ X.antiLinearForms jStd q y := Submodule.zero_mem _

section Zero

variable (C : NTChart sphTree2 ntCentre2) {x : (ntEuSc C) 0}
  (H : NTZeroHypO C ntNodeDiscs_centre2 x) (hL : C.L = p1NLoc) (A : P1hdTw twoSpheres)

/-- **The realisation with zeros over `a = 0`.** -/
def p1htReal0 {L : Type 1} [Zero L] {g₀ g : L} {J : L → L} (rd : L → (ntFib C) 0)
    (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hsec : rd g₀ = ntN C ntNodeDiscs_centre2 x)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    P1htReal L g J sphTree2.X fun y => p1Mob (A.c y) (ntExp ntCentre2 C.L (ntKEta C x) y) where
  toP1Bz10At := p1htAt0 C H hL A rd hinj hrJ hsec hg
  zero := by
    refine ⟨fun y => ?_, ?_⟩
    · change (p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y).comp
        (0 : E2 →L[ℝ] E2) ∈ _
      rw [p1ht_comp_zero]; exact p1ht_zero_anti _ _ _
    · have e : (fun y => (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (ntKEta C x y))).comp
          ((p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y).comp
            ((0 : Form E2 sphTree2.X) y))) = (0 : Form E2 sphTree2.X) := funext fun y =>
        (congrArg _ (p1ht_comp_zero _)).trans (p1ht_comp_zero _)
      change IsFormRep (fun y => (Ring.inverse (C.L.transport jStd (ntCentre2.fold y)
        (ntKEta C x y))).comp ((p1htDi (X := sphTree2.X) A.c
          (ntExp ntCentre2 C.L (ntKEta C x)) y).comp ((0 : Form E2 sphTree2.X) y))) (rd 0).1
      rw [e, hr0]
      exact p1ht_rep_zero C
  van h hc := by
    have h2 := h.2
    have e0 : (rd 0).1 = 0 := by rw [hr0]; rfl
    change IsFormRep _ (rd 0).1 at h2
    rw [e0] at h2
    refine p1ht_zero_of_rep (T := sphTree2) (C := C) h2
      (u := fun y => p1Mob (A.c y) (ntExp ntCentre2 C.L (ntKEta C x) y))
      (sphTree2.X.dbar_mem_antiLinearForms jStd _) hc
      (R := fun y => (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (ntKEta C x y))).comp
        (p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y)) (fun y v hv => ?_)
      fun y => rfl
    have h3 := congrArg (fun K : E2 →L[ℝ] E2 =>
      K (p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y v))
      (Ring.mul_inverse_cancel _ (H.unit y))
    have h4 : p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y v = 0 :=
      h3.symm.trans ((congrArg (C.L.transport jStd (ntCentre2.fold y) (ntKEta C x y)) hv).trans
        (map_zero _))
    exact (p1ht_d_Di (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y v).symm.trans
      ((congrArg _ h4).trans (map_zero _))

end Zero

/-! ## 2. Over `a ≠ 0` -/

section Glu

variable (C : NTChart sphTree2 ntCentre2) {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)

/-- `M_a^*` of an anti-linear form is anti-linear. -/
lemma p1ht_Pl_anti {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η p1bxId y) y) (z : S2) :
    p1bz12Pl η p1bxId a ζ z ∈ sphere3.antiLinearForms jStd (p1bu1G a η z) z := by
  have h : (jStd.J (p1bz12U a η p1bxId (t4kM a z))).comp (ζ (t4kM a z)) =
      -((ζ (t4kM a z)).comp (jStd.J (t4kM a z))) := hz (t4kM a z)
  have hD := p1bz12_Di_J (a := a) η p1bxId (t4kM a z)
  have e : (t4kM a).symm (t4kM a z) = z := (t4kM a).left_inv z
  rw [e] at hD
  exact p1bz12_alg hD h (p1bu1_holo_M a z)

/-- The zeros of `M_a^* ζ`. -/
lemma p1ht_Pl_zero_iff (ζ : Form E2 sphere3) (z : S2) :
    p1bz12Pl η p1bxId a ζ z = 0 ↔ ζ (t4kM a z) = 0 := by
  have hv : ∀ v : E2, p1bz12Pl η p1bxId a ζ z v =
      ζ (t4kM a z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) z v) := fun v =>
    p1ht_Di_id η (a := a) (t4kM a z) _
  constructor
  · intro h
    have hc := mfderiv_comp (t4kM a z) ((t4kM a).mdifferentiable (by simp) ((t4kM a).symm (t4kM a z)))
      ((t4kM a).symm.mdifferentiable (by simp) (t4kM a z))
    have e : (t4kM a ∘ (t4kM a).symm : S2 → S2) = id := funext (t4kM a).right_inv
    have e1 : (t4kM a).symm (t4kM a z) = z := (t4kM a).left_inv z
    rw [e, mfderiv_id, e1] at hc
    refine ContinuousLinearMap.ext fun w => ?_
    have h1 := congrArg (fun K : E2 →L[ℝ] E2 => K w) hc
    have h2 := hv (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a).symm (t4kM a z) w)
    rw [h] at h2
    exact (congrArg (ζ (t4kM a z)) h1).trans h2.symm
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hv, h]
    rfl

variable (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) {L : Type 1} [Zero L] {g₀ g : L}
    {J : L → L}
    (rd : L → (ntFib C) 0) (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hfix : ∀ v, p1b3Rho C (fun _ => a) 0 (rd v) = rd v)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (hmd : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    (hsec : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1bvF ha η (p1bu1_hU η) : Form E2 sphTree2.X) (rd g₀).1)
    (A : P1hdTw twoSpheres) {s₁ : ℝ}

local notation "TR" => p1bu1TrN ha η (p1bu1_hU η)

/-- `D⁻¹ ∘ 0` and its splitting. -/
lemma p1ht_B_zero_form : ((TR).B (p1bz12Pl η p1bxId a (fun y : S2 =>
    (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
      ((0 : Form E2 sphere3) y))) : Form E2 twoSpheres) = 0 := by
  have e : p1bz12Pl η p1bxId a (fun y : S2 =>
    (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
      ((0 : Form E2 sphere3) y)) = (0 : Form E2 sphere3) := funext fun z : S2 =>
    (p1ht_Pl_zero_iff η _ z).2 (p1ht_comp_zero _)
  rw [e]
  have h := fun x => p1ht_B_add (TR) (0 : Form E2 sphere3) 0 x
  refine funext fun x => ?_
  have e0 : (fun z : S2 => (0 : Form E2 sphere3) z + (0 : Form E2 sphere3) z) =
      (0 : Form E2 sphere3) := funext fun z => add_zero _
  exact left_eq_add.1 ((congrArg (fun g : Form E2 sphere3 => (TR).B g x) e0).symm.trans (h x))

/-- **The realisation with zeros over `a ≠ 0`.** -/
def p1htRealSa {x : (ntEuSc C) 0} (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (η : Section E2 sphTree2.X) x.1)
    (hA : P1hfFlat A (p1hfRho s₁)) (hR : s₁ + 1 ≤ glLength a / 2)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    P1htReal L g J sphere3 fun y : S2 => p1Mob (p1htCc A a y) (p1bz12U a η p1bxId y) where
  toP1Bz10At := p1htAtSa C ha η h1 hs rd hinj hfix hrJ hmd hsec hx hA hR hg
  zero := by
    refine ⟨fun y : S2 => ?_, ?_⟩
    · change (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
        (0 : E2 →L[ℝ] E2) ∈ _
      rw [p1ht_comp_zero]; exact p1ht_zero_anti _ _ _
    · have h := p1ht_rep_zero C
      have e := p1ht_B_zero_form ha η A
      change IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        ((TR).B (p1bz12Pl η p1bxId a (fun y : S2 =>
        (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
          ((0 : Form E2 sphere3) y))) : Form E2 sphTree2.X) (rd 0).1
      rw [e, hr0]
      exact h
  van h hc := by
    have h2 := h.2
    have e0 : (rd 0).1 = 0 := by rw [hr0]; rfl
    change IsFormRep _ (rd 0).1 at h2
    rw [e0] at h2
    set ζ : Form E2 sphere3 := fun y : S2 =>
      (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
        (sphere3.dbar jStd (fun b : S2 => p1Mob (p1htCc A a b) (p1bz12U a η p1bxId b)) y) with hζ
    have hz : ∀ y : S2, ζ y = 0 ↔
        sphere3.dbar jStd (fun b : S2 => p1Mob (p1htCc A a b) (p1bz12U a η p1bxId b)) y = 0 := by
      intro y
      constructor
      · intro h0
        refine ContinuousLinearMap.ext fun v => ?_
        have h3 := congrArg (fun K : E2 →L[ℝ] E2 => K v) h0
        exact (p1ht_d_Di (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y _).symm.trans
          ((congrArg _ h3).trans (map_zero _))
      · intro h0
        change (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp _ = 0
        rw [h0]; exact p1ht_comp_zero _
    have hG := p1ht_B_zero C ha (TR) (G := p1bz12Pl η p1bxId a ζ) (u := p1bu1G a η)
      (fun z => p1ht_Pl_anti η (fun y : S2 =>
        p1htDi_dbar_anti (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y) z) (by
        have e : {z : S2 | p1bz12Pl η p1bxId a ζ z = 0} = (t4kM a) ⁻¹' {y : S2 |
            sphere3.dbar jStd (fun b : S2 => p1Mob (p1htCc A a b) (p1bz12U a η p1bxId b)) y = 0} :=
          Set.ext fun z => (p1ht_Pl_zero_iff η ζ z).trans (hz _)
        rw [e]
        exact hc.preimage (t4kM a).continuous) h2
    refine funext fun y : S2 => (hz y).1 ?_
    have h3 := (p1ht_Pl_zero_iff η ζ ((t4kM a).symm y)).1 (congrFun hG _)
    have e : t4kM a ((t4kM a).symm y) = y := (t4kM a).right_inv y
    rwa [e] at h3

end Glu

/-! ## 3. At the points of the chart -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)
local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "ηη" => p1NEta hA δ h0 hmono hD

/-- `ι` is norm preserving. -/
lemma p1ht_ι_norm (y : (EU) 0) : ‖p1htι hA h0 hmono hD F 0 y‖ = ‖y‖ :=
  p1gb13_ι_norm F.C F.hE hA h0 hmono hD F.hAe F.hδe y

/-- The section `η_y` is the section of the tree chart at `ι y`. -/
lemma p1ht_kEta (y : (EU) 0) : ntKEta F.C (p1htι hA h0 hmono hD F 0 y) = ηη y :=
  p1gb13_kEta F.C F.hE hA h0 hmono hD F.hAe F.hδe y

/-- The hypotheses of the zeros at the points of the chart. -/
lemma p1ht_hyp (x : OO) :
    NTZeroHypO F.C ntNodeDiscs_centre2 (p1htι hA h0 hmono hD F 0 x.1.2) :=
  (p1bzRad_spec F.C F.hL F.hs0 (by
    rw [p1ht_ι_norm]; exact (p1hf_norm_lt x).trans_le F.hrz)).1

/-- The point of the tree chart at a point of the chart. -/
lemma p1ht_data (x : OO) :
    p1htL hA h0 hmono hD F x.1 ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc F.C) (ntA0 F.C)
        {x | ‖x‖ < ntPtdRad F.C ntNodeDiscs_centre2} ∧
      ‖(p1htL hA h0 hmono hD F x.1).1‖ < ntSpA1 F.C ∧
      ntProj F.C isCutoff_stdCutoff (p1htL hA h0 hmono hD F x.1).1
        (p1htL hA h0 hmono hD F x.1).2 = (p1htL hA h0 hmono hD F x.1).2 := by
  obtain ⟨⟨hpa, hproj⟩, hpr⟩ := (p1ht_mem_iff hG hσ hδ0 F x.1).1 x.2.1
  have hpa' : ‖(p1htL hA h0 hmono hD F x.1).1‖ < ntSpA1 F.C := by
    have : ‖(p1htL hA h0 hmono hD F x.1).1‖ < p1b3A F.C := hpa
    rwa [p1gb9_p1b3A_eq] at this
  have hpr' : ‖(p1htL hA h0 hmono hD F x.1).2‖ < D.r := hpr
  exact ⟨⟨hpa'.trans_le (p1gb9_ntSpA1_le_ntA0 F.C),
      hpr'.trans_le (F.hrR.trans (ntIdxRad_le F.C ntNodeDiscs_centre2))⟩, hpa', hproj⟩

lemma p1ht_a_lt (x : OO) : ‖x.1.1‖ < ntSpA1 F.C :=
  (norm_le_pi_norm (p1htL hA h0 hmono hD F x.1).1 p1nbJ).trans_lt (p1ht_data F x).2.1

lemma p1ht_a_mem (x : OO) (ha0 : x.1.1 ≠ 0) : x.1.1 ∈ t4kΛ := ⟨ha0, p1hf_a_half x⟩

include F in
/-- The glued map is differentiable. -/
lemma p1ht_mdiff (x : OO) (ha0 : x.1.1 ≠ 0) (z : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G x.1.1 (ηη x.1.2)) z := by
  have hη := p1bv_reg F.C ntNodeDiscs_centre2 F.hL (p1ht_hyp F x)
  have hR : 8 < glLength x.1.1 := p1bv_len (p1ht_data F x).2.1
    (show (p1htL hA h0 hmono hD F x.1).1 p1nbJ ≠ 0 from ha0)
  rw [← p1ht_kEta F]
  exact p1bz5_gl_mdifferentiableAt isCutoff_stdCutoff hη.regD (by linarith) z

/-- `B (∂̄ G)` represents the section `g` over `a ≠ 0`. -/
lemma p1ht_isFormRep (x : OO) (ha0 : x.1.1 ≠ 0) :
    IsFormRep (A := F.C.ntAtlas) (δ := F.C.δ) (h0 := F.C.h0) (hmono := F.C.hmono)
      (p1bvF (p1ht_a_mem x ha0) (ηη x.1.2) (p1bu1_hU _) : Form E2 twoSpheres)
      (p1htG₀ hA h0 hmono hD F x.1).1 := by
  obtain ⟨hpp, hpa', hproj⟩ := p1ht_data F x
  have h := p1bvF_isFormRep F.hL F.hs0 (p1ht_capBall F) hpp hpa' hproj (p1ht_hyp F x)
    (show (p1htL hA h0 hmono hD F x.1).1 p1nbJ ∈ t4kΛ from p1ht_a_mem x ha0)
  have e : ηη x.1.2 = ntKEta F.C (p1htL hA h0 hmono hD F x.1).2 := (p1ht_kEta F x.1.2).symm
  rw [e]
  exact h

/-- The section `g` over `a = 0`. -/
lemma p1htG₀_zero (x : OO) (ha0 : x.1.1 = 0) : p1htG₀ hA h0 hmono hD F x.1 =
    ntN F.C ntNodeDiscs_centre2 (p1htι hA h0 hmono hD F 0 x.1.2) := by
  have e : p1htL hA h0 hmono hD F x.1 =
      ((0 : Fin sphTree2.k → ℂ), p1htι hA h0 hmono hD F 0 x.1.2) := by
    rw [p1htL, p1gtPar_apply]
    exact Prod.ext (funext fun _ => ha0) rfl
  change ntFillG F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) (p1htL hA h0 hmono hD F x.1) = _
  rw [e, ntFillG_zero]

/-- The fibre over `(a, η)`. -/
abbrev P1htL (x : OO) : Type 1 := p1fLU (ΦN) x.1.1

/-- The section `g + s_A` at a point of the chart. -/
def p1htg (x : OO) : P1htL F x :=
  ⟨ULift.up (p1htSec hA h0 hmono hD F x.1), (p1f_mem_LU (ΦN)).2 (p1htSec_fix F hO x.1 x.2)⟩

/-- The untwisted section at a point of the chart. -/
def p1htg₀ (x : OO) : P1htL F x :=
  ⟨ULift.up (p1htG₀ hA h0 hmono hD F x.1), (p1f_mem_LU (ΦN)).2 (p1htG₀_fix F x.1 x.2)⟩

/-- **The complex structure of the fibre.** -/
abbrev p1htJ (x : OO) : P1htL F x →L[ℝ] P1htL F x :=
  p1bz9JL (ΦN) (p1bz9JC F.C 0) (fun _ w => p1bz9_rho F.C _ w) x.1.1

/-- The realisation over `a = 0` before the change of the domain. -/
def p1htAtTree (x : OO) (ha0 : x.1.1 = 0) :
    P1htReal (P1htL F x) (p1htg F hO x) (p1htJ F x) sphTree2.X fun y => p1Mob (D.A.c y)
      (ntExp ntCentre2 F.C.L (ntKEta F.C (p1htι hA h0 hmono hD F 0 x.1.2)) y) :=
  p1htReal0 F.C (p1ht_hyp F x) F.hL D.A (L := P1htL F x) (g₀ := p1htg₀ F x)
    (g := p1htg F hO x) (J := p1htJ F x) (fun v => v.1.down)
    (fun _ _ h => Subtype.ext (ULift.ext _ _ h)) rfl (fun _ => rfl) (p1htG₀_zero F x ha0) rfl

lemma p1ht_map0 (x : OO) : (fun y : sphTree2.X.S => p1Mob (D.A.c y)
      (ntExp ntCentre2 F.C.L (ntKEta F.C (p1htι hA h0 hmono hD F 0 x.1.2)) y)) =
      p1hfMap0 D.A (ηη x.1.2) := by
  have h1 : ntExp ntCentre2 F.C.L (ntKEta F.C (p1htι hA h0 hmono hD F 0 x.1.2)) =
      p1NPre p1NLoc (ηη x.1.2) :=
    (ntbg_exp_two F.C _).trans (by rw [p1ht_kEta F, F.hL])
  exact funext fun y => congrArg (p1Mob (D.A.c y)) (congrFun h1 y)

/-- The realisation on the domain of the object over `a = 0`. -/
def p1htAtObj0 (x : OO) (ha0 : x.1.1 = 0) : P1htReal (P1htL F x) (p1htg F hO x) (p1htJ F x)
    (p1hfObj0 hO x).dom (p1hfObj0 hO x).u :=
  let P := (p1htAtTree F hO x ha0).mapEq (p1ht_map0 F x)
  ⟨⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩, P.zero, P.van⟩

/-- **The realisation at the points `(0, η)`.** -/
def p1htAtZero (x : OO) (ha0 : x.1.1 = 0) :
    P1htReal (P1htL F x) (p1htg F hO x) (p1htJ F x) (p1hfObj hO x).dom (p1hfObj hO x).u :=
  (p1htAtObj0 F hO x ha0).objEq (p1hfObj_of_zero hO x ha0).symm

lemma p1ht_isRep (x : OO) : IsRep (A := F.C.ntAtlas) (δ := F.C.δ) (h0 := F.C.h0)
    (hmono := F.C.hmono) (ηη x.1.2 : Section E2 sphTree2.X)
      (p1htι hA h0 hmono hD F 0 x.1.2).1 := by
  rw [← p1ht_kEta F]
  exact (ntKEta_spec F.C _).2.2.1

/-- The reading of the fibre. -/
def p1htRd (x : OO) (v : P1htL F x) : (ntFib F.C) 0 := v.1.down

lemma p1htRd_inj (x : OO) : Injective (p1htRd F x) :=
  fun _ _ h => Subtype.ext (ULift.ext _ _ h)

lemma p1htRd_fix (x : OO) (v : P1htL F x) :
    p1b3Rho F.C (fun _ => x.1.1) 0 (p1htRd F x v) = p1htRd F x v := (p1f_mem_LU (ΦN)).1 v.2

lemma p1htRd_g (x : OO) : p1htRd F x (p1htg F hO x) = p1htRd F x (p1htg₀ F x) +
    p1htOp F.C D.A (p1htι hA h0 hmono hD F 0 x.1.2) := rfl

/-- The realisation over `a ≠ 0` before the change of the domain. -/
def p1htAtSph (x : OO) (ha0 : x.1.1 ≠ 0) (hfl : P1hfFlat D.A (p1hfRho D.s₁))
    (hR : D.s₁ + 1 ≤ glLength x.1.1 / 2) :
    P1htReal (P1htL F x) (p1htg F hO x) (p1htJ F x) sphere3
      fun y : S2 => p1Mob (p1htCc D.A x.1.1 y) (p1bz12U x.1.1 (ηη x.1.2) p1bxId y) :=
  p1htRealSa F.C (p1ht_a_mem x ha0) (ηη x.1.2) F.hs0 (p1ht_a_lt F x) (g₀ := p1htg₀ F x)
    (p1htRd F x) (p1htRd_inj F x) rfl (p1htRd_fix F x) (fun _ => rfl)
    (p1ht_mdiff F x ha0) (p1ht_isFormRep F x ha0) D.A (p1ht_isRep F x) hfl hR (p1htRd_g F hO x)

omit F in
lemma p1ht_mapSa (x : OO) (ha0 : x.1.1 ≠ 0) :
    (fun y : S2 => p1Mob (p1htCc D.A x.1.1 y) (p1bz12U x.1.1 (ηη x.1.2) p1bxId y)) =
      p1hfMapSa D.A stdCutoff x.1.1 (ηη x.1.2) := funext fun y => by
  change p1Mob (p1hfC D.A x.1.1 ((t4kM x.1.1).symm y)) (p1NGl stdCutoff x.1.1
    (p1NPre p1NLoc (ηη x.1.2)) ((t4kM x.1.1).symm y)) = _
  rw [t4kM_symm_eq (p1ht_a_mem x ha0)]
  rfl

include hO in
omit F in
/-- The twist is constant on the middle of the neck. -/
lemma p1ht_thin (x : OO) (ha0 : x.1.1 ≠ 0) :
    P1hfFlat D.A (p1hfRho D.s₁) ∧ D.s₁ + 1 ≤ glLength x.1.1 / 2 := by
  obtain ⟨_, _, _, hR⟩ := hO
  exact ⟨hR.flat, hR.thin _ ha0 (p1hf_a_lt x)⟩

/-- The realisation over `a ≠ 0` along the map of the object. -/
def p1htAtMap (x : OO) (ha0 : x.1.1 ≠ 0) : P1htReal (P1htL F x) (p1htg F hO x) (p1htJ F x)
    sphere3 (p1hfMapSa D.A stdCutoff x.1.1 (ηη x.1.2)) :=
  P1htReal.mapEq (X := sphere3)
    (u := fun y : S2 => p1Mob (p1htCc D.A x.1.1 y) (p1bz12U x.1.1 (ηη x.1.2) p1bxId y))
    (p1htAtSph F hO x ha0 (p1ht_thin hO x ha0).1 (p1ht_thin hO x ha0).2) (p1ht_mapSa x ha0)

omit F in
/-- A realisation on `S²` as one on the domain of the object over `a ≠ 0`. -/
def p1htToSa {L : Type 1} [Zero L] {g₀ : L} {J : L → L} (x : OO) (ha0 : x.1.1 ≠ 0)
    (P : P1htReal L g₀ J sphere3 (p1hfMapSa D.A stdCutoff x.1.1 (ηη x.1.2))) :
    P1htReal L g₀ J (p1hfObjSa hO x ha0).dom (p1hfObjSa hO x ha0).u :=
  ⟨⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩, P.zero, P.van⟩

/-- The realisation on the domain of the object over `a ≠ 0`. -/
def p1htAtObjSa (x : OO) (ha0 : x.1.1 ≠ 0) : P1htReal (P1htL F x) (p1htg F hO x) (p1htJ F x)
    (p1hfObjSa hO x ha0).dom (p1hfObjSa hO x ha0).u :=
  p1htToSa hO x ha0 (p1htAtMap F hO x ha0)

/-- **The realisation at the points `(a, η)` with `a ≠ 0`.** -/
def p1htAtNe (x : OO) (ha0 : x.1.1 ≠ 0) :
    P1htReal (P1htL F x) (p1htg F hO x) (p1htJ F x) (p1hfObj hO x).dom (p1hfObj hO x).u :=
  (p1htAtObjSa F hO x ha0).objEq (p1hfObj_of_ne hO x ha0).symm

open scoped Classical in
/-- **The realisation of the fibres by `(0,1)`-forms along the maps of the chart**, at every
point: every vector represents a form of the class, the represented form determines the vector,
and `g + s_A` represents `∂̄_J` of the object. -/
def p1htAt (x : OO) :
    P1htReal (P1htL F x) (p1htg F hO x) (p1htJ F x) (p1hfObj hO x).dom (p1hfObj hO x).u :=
  if ha0 : x.1.1 = 0 then p1htAtZero F hO x ha0 else p1htAtNe F hO x ha0

/-- **A holomorphic object is a zero of the section.** -/
theorem p1ht_hz0 (x : OO) (h : (p1hfObj hO x).dbar jStd = 0) : p1htg F hO x = 0 :=
  (p1htAt F hO x).hz0 h

/-- **A zero of the section with continuous `∂̄` is a holomorphic object.** -/
theorem p1ht_hz1 (x : OO) (h : p1htg F hO x = 0)
    (hc : IsContForm (p1hfObj hO x).u ((p1hfObj hO x).dbar jStd)) :
    (p1hfObj hO x).dbar jStd = 0 :=
  (p1htAt F hO x).hz1 h (p1hfObj hO x).continuous hc

end Chart

end GWMemoir
