import GWMemoir.P1Ht7

/-!
# The realisation of the fibres of a chart at a twisted nodal centre by `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre of
`W` over a stable map and `∂̄_J`), (4.2) (p. 102) and (4.18) (p. 116), for the charts of
`GWMemoir.P1Hf3`.

A vector of the fibre over `(a, η)` represents a form `ζ` along the twisted map
`y ↦ M_{A(y)}(u(y))` when it represents `dM_{A(y)}⁻¹ ζ` along the untwisted map `u`.

* **`p1htActAt`**: the change of a realisation (`P1Bz10At`) by a twist;
* **`p1htAt0`**: the realisation over `a = 0`; **`p1htAtSa`**: over `a ≠ 0`; the section
  `g + s_A` represents `∂̄` of the twisted map;
* **`p1htAt`**: the realisation at every point of the chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (stdCutoff isCutoff_stdCutoff)

/-! ## 1. The change of a realisation by a twist -/

section Act

variable {m : ℕ} {X : NodalSurface m}

/-- `dM_{A(y)}⁻¹` at `M_{A(y)}(u(y))`. -/
def p1htDi (c : X.S → p1Conf3) (u : X.S → S2) (y : X.S) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut (c y)).ψ (p1Mob (c y) (u y))

variable (c : X.S → p1Conf3) (u : X.S → S2) (y : X.S)

lemma p1htDi_d (v : E2) : p1htDi c u y ((p1MobAut (c y)).d (u y) v) = v :=
  (p1MobAut (c y)).dψ_d (u y) v

lemma p1ht_d_Di (v : E2) : (p1MobAut (c y)).d (u y) (p1htDi c u y v) = v := by
  have h := (p1MobAut (c y)).d_dψ (p1Mob (c y) (u y)) v
  rw [show (p1MobAut (c y)).ψ (p1Mob (c y) (u y)) = u y from (p1MobAut (c y)).left _] at h
  exact h

variable {c u y}

/-- **`dM_{A(y)}⁻¹ ∂̄(A·u) = ∂̄u + z_A(y, u(y))`.** -/
lemma p1ht_Di_dbar (hc : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ c y)
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y) :
    (p1htDi c u y).comp (X.dbar jStd (fun b => p1Mob (c b) (u b)) y) =
      X.dbar jStd u y + p1htZ X c y (u y) := by
  rw [p1ht_dbar_act hc hu]
  exact ContinuousLinearMap.ext fun v => p1htDi_d c u y _

variable (c)

/-- **The change of a realisation by a twist**: `v` represents `ζ` along `y ↦ M_{A(y)}(u(y))` when
it represents `dM_{A(y)}⁻¹ ζ` along `u`. -/
def p1htActAt {L : Type 1} {g₀ g : L} {J : L → L} {u : X.S → S2} (P : P1Bz10At L g₀ J X u)
    (hg : P.Rep g fun y => (p1htDi c u y).comp (X.dbar jStd (fun b => p1Mob (c b) (u b)) y)) :
    P1Bz10At L g J X fun y => p1Mob (c y) (u y) where
  Rep v ζ := P.Rep v fun y => (p1htDi c u y).comp (ζ y)
  ex v := by
    obtain ⟨ζ, h⟩ := P.ex v
    refine ⟨fun y => ((p1MobAut (c y)).d (u y)).comp (ζ y), ?_⟩
    have e : (fun y => (p1htDi c u y).comp (((p1MobAut (c y)).d (u y)).comp (ζ y))) = ζ :=
      funext fun y => ContinuousLinearMap.ext fun v => p1htDi_d c u y _
    rw [e]; exact h
  uniq v w ζ hv hw := P.uniq v w _ hv hw
  sec := hg
  cx v ζ hv := P.cx v _ hv

variable {c}

/-- `dM_{A(y)}⁻¹` carries anti-linear forms along `A·u` to anti-linear forms along `u`. -/
lemma p1htDi_anti {u : X.S → S2} {y : X.S} {ζ : E2 →L[ℝ] E2}
    (h : ζ ∈ X.antiLinearForms jStd (p1Mob (c y) (u y)) y) :
    (p1htDi c u y).comp ζ ∈ X.antiLinearForms jStd (u y) y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have h1 := h v
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T (p1htDi c u y (ζ v)))
    (p1bz10_d_J (p1MobAut (c y)) (u y))
  have h3 : (p1MobAut (c y)).d (u y) (jStd.J (u y) (p1htDi c u y (ζ v))) =
      jStd.J (p1Mob (c y) (u y)) ((p1MobAut (c y)).d (u y) (p1htDi c u y (ζ v))) := h2
  rw [p1ht_d_Di, h1] at h3
  change jStd.J (u y) (p1htDi c u y (ζ v)) = -(p1htDi c u y (ζ (X.j.J y v)))
  rw [← p1htDi_d c u y (jStd.J (u y) (p1htDi c u y (ζ v))), h3, map_neg]

lemma p1htDi_dbar_anti (c : X.S → p1Conf3) (u : X.S → S2) (y : X.S) :
    (p1htDi c u y).comp (X.dbar jStd (fun b => p1Mob (c b) (u b)) y) ∈
      X.antiLinearForms jStd (u y) y :=
  p1htDi_anti (X.dbar_mem_antiLinearForms jStd (fun b => p1Mob (c b) (u b)) y)

/-- `Γ⁻¹ ∂̄ ex(u₀, η) + s_A = Γ⁻¹ dM⁻¹ ∂̄(A·ex(u₀, η))`. -/
lemma p1ht_sec_pt (Lo : LocalAddition E2 S2) {u₀ : X.S → S2} {η : Section E2 X} {y : X.S}
    (hc : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ c y)
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun b => Lo.ex ⟨u₀ b, η b⟩) y) :
    (Ring.inverse (Lo.transport jStd (u₀ y) (η y))).comp
        (X.dbar jStd (fun b => Lo.ex ⟨u₀ b, η b⟩) y) + p1htS Lo c u₀ η y =
      (Ring.inverse (Lo.transport jStd (u₀ y) (η y))).comp
        ((p1htDi c (fun b => Lo.ex ⟨u₀ b, η b⟩) y).comp
          (X.dbar jStd (fun b => p1Mob (c b) (Lo.ex ⟨u₀ b, η b⟩)) y)) := by
  rw [p1ht_Di_dbar hc hu, ContinuousLinearMap.comp_add]
  rfl

end Act

/-! ## 2. Over `a = 0` -/

section Zero

variable (C : NTChart sphTree2 ntCentre2) {x : (ntEuSc C) 0}
  (H : NTZeroHypO C ntNodeDiscs_centre2 x) (hL : C.L = p1NLoc) (A : P1hdTw twoSpheres)

/-- The realisation along the untwisted map `ex(u₀, η_x)` over `a = 0`, on a fibre read by `rd`. -/
def p1htVal0 {L : Type 1} {g₀ : L} {J : L → L} (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (hsec : rd g₀ = ntN C ntNodeDiscs_centre2 x) :
    P1Bz10At L g₀ J sphTree2.X (ntExp ntCentre2 C.L (ntKEta C x)) :=
  p1bz10Val (X := sphTree2.X) C.ntAtlas C.δ C.h0 C.hmono (fun v => (rd v).1)
    (fun v w h => hinj (Subtype.ext h)) (fun v => (rd v).2)
    (fun v => congrArg Subtype.val (hrJ v))
    (fun z => C.L.transport jStd (ntCentre2.fold z) (ntKEta C x z))
    (fun z => Ring.inverse (C.L.transport jStd (ntCentre2.fold z) (ntKEta C x z)))
    (fun z => Ring.mul_inverse_cancel _ (H.unit z)) (fun z => Ring.inverse_mul_cancel _ (H.unit z))
    (fun z => C.L.transport_comp_J jStd (ntCentre2.fold z) (ntKEta C x z))
    (F₀ := ntSecF ntCentre2 C.L (ntKEta C x)) (by rw [hsec]; exact H.rep)
    (fun z => by
      change _ = C.L.transport jStd (ntCentre2.fold z) (ntKEta C x z) *
        (Ring.inverse (C.L.transport jStd (ntCentre2.fold z) (ntKEta C x z)) *
          sphTree2.X.dbar jStd (ntExp ntCentre2 C.L (ntKEta C x)) z)
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (H.unit z), one_mul])

/-- The form of the section over `a = 0` in the coordinates of the untwisted map. -/
def p1htF0 : Form E2 sphTree2.X := fun y =>
  (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (ntKEta C x y))).comp
    ((p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y).comp
      (sphTree2.X.dbar jStd (fun b => p1Mob (A.c b) (ntExp ntCentre2 C.L (ntKEta C x) b)) y))

/-- The term of order zero on the nodal domain of the tree. -/
def p1htS0 : Form E2 sphTree2.X :=
  p1htS (X := twoSpheres) p1NLoc A.c p1NFold (ntKEta C x)

include hL in
lemma p1htS0_eq : p1htS0 C (x := x) A =
    p1htS (X := sphTree2.X) C.L A.c ntCentre2.fold (ntKEta C x) := by
  rw [hL, ntCentre2_fold]
  rfl

include H hL in
/-- `Γ⁻¹ dM⁻¹ ∂̄(A·ex(u₀, η)) = Γ⁻¹ ∂̄ ex(u₀, η) + s_A` off the nodal points. -/
lemma p1ht_sec0_pt {y : sphTree2.X.S} (hy : y ∉ sphTree2.X.nodalPts) :
    (ntSecF ntCentre2 C.L (ntKEta C x) + p1htS0 C (x := x) A) y = p1htF0 C (x := x) A y := by
  rw [p1htS0_eq C hL A]
  exact p1ht_sec_pt (X := sphTree2.X) C.L (u₀ := ntCentre2.fold) (η := ntKEta C x)
    (A.smooth y) ((H.c1 y hy).mdifferentiableAt one_ne_zero)

lemma p1htS0_rep : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    (p1htS0 C (x := x) A) (p1htOp C A x).1 :=
  p1htOp_rep C A (ntKEta_spec C x).2.2.1

include H hL in
lemma p1ht_sec0_rep : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    (p1htF0 C (x := x) A) ((ntN C ntNodeDiscs_centre2 x).1 + (p1htOp C A x).1) :=
  p1bz10_congr (fun _ hy => p1ht_sec0_pt C H hL A fun ⟨q, hq, hyq⟩ => hy q hq hyq)
    (H.rep.add (p1htS0_rep C A))

include hL in
/-- **The section over `a = 0`**: `f + s_A` represents `∂̄` of the twisted map. -/
theorem p1ht_sec0 {L : Type 1} {g₀ g : L} {J : L → L} (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hsec : rd g₀ = ntN C ntNodeDiscs_centre2 x)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    (p1htVal0 (J := J) C H rd hinj hrJ hsec).Rep g fun y =>
      (p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y).comp
        (sphTree2.X.dbar jStd
          (fun b => p1Mob (A.c b) (ntExp ntCentre2 C.L (ntKEta C x) b)) y) := by
  refine ⟨fun y => p1htDi_dbar_anti (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y, ?_⟩
  have e : (rd g).1 = (ntN C ntNodeDiscs_centre2 x).1 + (p1htOp C A x).1 := by
    rw [hg, hsec]; rfl
  have h := p1ht_sec0_rep C H hL A
  rw [← e] at h
  exact h

/-- **The realisation over `a = 0` along the twisted map.** -/
def p1htAt0 {L : Type 1} {g₀ g : L} {J : L → L} (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hsec : rd g₀ = ntN C ntNodeDiscs_centre2 x)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    P1Bz10At L g J sphTree2.X fun y => p1Mob (A.c y) (ntExp ntCentre2 C.L (ntKEta C x) y) :=
  p1htActAt (X := sphTree2.X) A.c (p1htVal0 C H rd hinj hrJ hsec)
    (p1ht_sec0 C H hL A rd hinj hrJ hsec hg)

end Zero

/-! ## 3. Over `a ≠ 0` -/

section Glu

variable (C : NTChart sphTree2 ntCentre2) {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)
  (A : P1hdTw twoSpheres) {s₁ : ℝ}

/-- The glued twist on the sphere model of `S_a`. -/
def p1htCc (a : ℂ) (y : S2) : p1Conf3 := p1hfC A a ((t4kM a).symm y)

/-- The derivative of the identity in the form used by `p1bz12Pl`. -/
lemma p1ht_Di_id (y : S2) (v : E2) : p1bz12Di η p1bxId a y v = v := by
  change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) _ : E2 →L[ℝ] E2) v = v
  rw [mfderiv_id]; rfl

/-- **`M_a^*` of the term along the map of the object is the term along the glued map.** -/
lemma p1ht_Pl_Z (hA : P1hfFlat A (p1hfRho s₁)) (hR : s₁ + 1 ≤ glLength a / 2) (z : S2) :
    p1bz12Pl η p1bxId a
      (fun y : S2 => p1htZ sphere3 (p1htCc A a) y (p1bz12U a η p1bxId y)) z =
        p1htZ sphere3 (p1hfC A a) z (p1bu1G a η z) := by
  have e1 : (t4kM a).symm (t4kM a z) = z := (t4kM a).left_inv z
  have e2 : p1htCc A a ∘ (t4kM a : S2 → S2) = p1hfC A a :=
    funext fun w => congrArg (p1hfC A a) ((t4kM a).left_inv w)
  have hs : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ (p1htCc A a) (t4kM a z) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := p1hfC A a) (f := ((t4kM a).symm : S2 → S2))
      (t4kM a z) (p1hfC_smooth hA (p1hf_thin hR) _) ((t4kM a).symm.contMDiff _)
  have h := p1htZ_comp (X := sphere3) (Y := sphere3) (Θ := (t4kM a : S2 → S2)) (y := z) hs
    ((t4kM a).mdifferentiable (by simp) z) (p1bu1_holo_M a z) (p1bu1G a η z)
  refine Eq.trans ?_ (h.symm.trans (congrArg (fun c : S2 → p1Conf3 =>
    p1htZ sphere3 c z (p1bu1G a η z)) e2))
  refine ContinuousLinearMap.ext fun v => ?_
  change p1bz12Di η p1bxId a (t4kM a z) (p1htZ sphere3 (p1htCc A a) (t4kM a z)
    (p1bu1G a η ((t4kM a).symm (t4kM a z))) _) = _
  rw [p1ht_Di_id, e1]
  rfl

variable (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) {L : Type 1} {g₀ g : L} {J : L → L}
    (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hfix : ∀ v, p1b3Rho C (fun _ => a) 0 (rd v) = rd v)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (hmd : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    (hsec : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1bvF ha η (p1bu1_hU η) : Form E2 sphTree2.X) (rd g₀).1)

variable {A}

lemma p1htCc_smooth (hA : P1hfFlat A (p1hfRho s₁)) (hR : s₁ + 1 ≤ glLength a / 2) (y : S2) :
    ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ (p1htCc A a) y :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := p1hfC A a) (f := ((t4kM a).symm : S2 → S2))
    y (p1hfC_smooth hA (p1hf_thin hR) _) ((t4kM a).symm.contMDiff _)

include hmd in
/-- `M_a^* dM⁻¹ ∂̄(C_a·u)` is `M_a^* ∂̄u + z_{C_a}(·, G(·))`. -/
lemma p1ht_Pl_dbar (hA : P1hfFlat A (p1hfRho s₁)) (hR : s₁ + 1 ≤ glLength a / 2) :
    p1bz12Pl η p1bxId a (fun y : S2 =>
      (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
        (sphere3.dbar jStd (fun b : S2 => p1Mob (p1htCc A a b) (p1bz12U a η p1bxId b)) y)) =
      fun z : S2 => p1bz12Pl η p1bxId a (sphere3.dbar jStd (p1bz12U a η p1bxId)) z +
        p1htZ sphere3 (p1hfC A a) z (p1bu1G a η z) := by
  have hu : ∀ y : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bz12U a η p1bxId) y := fun y =>
    MDifferentiableAt.comp (I' := 𝓘(ℝ, E2)) (g := p1bu1G a η) (f := ((t4kM a).symm : S2 → S2))
      y (hmd _) ((t4kM a).symm.mdifferentiable (by simp) y)
  have e : (fun y : S2 => (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
      (sphere3.dbar jStd (fun b : S2 => p1Mob (p1htCc A a b) (p1bz12U a η p1bxId b)) y)) =
      fun y : S2 => sphere3.dbar jStd (p1bz12U a η p1bxId) y +
        p1htZ sphere3 (p1htCc A a) y (p1bz12U a η p1bxId y) :=
    funext fun y : S2 => p1ht_Di_dbar (X := sphere3) (p1htCc_smooth hA hR y) (hu y)
  rw [e]
  refine funext fun z : S2 => ?_
  rw [← p1ht_Pl_Z η A hA hR z]
  exact ContinuousLinearMap.ext fun v => map_add (p1bz12Di η p1bxId a (t4kM a z)) _ _

include hmd h1 hs hsec in
/-- The blocks of the section over `a ≠ 0`. -/
lemma p1ht_secSa_rep {x : (ntEuSc C) 0} (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (η : Section E2 sphTree2.X) x.1)
    (hA : P1hfFlat A (p1hfRho s₁)) (hR : s₁ + 1 ≤ glLength a / 2)
    (hP : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η p1bxId a
        (sphere3.dbar jStd (p1bz12U a η p1bxId))) : Form E2 sphTree2.X) (rd g₀).1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η p1bxId a (fun y : S2 =>
        (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
          (sphere3.dbar jStd (fun b : S2 => p1Mob (p1htCc A a b)
            (p1bz12U a η p1bxId b)) y))) : Form E2 sphTree2.X)
      ((rd g₀).1 + (p1htOp C A x).1) := by
  have h2 := hP.add (p1ht_BZ_rep ha η C h1 hs hA hR hx)
  have e3 : ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η p1bxId a (fun y : S2 =>
        (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
          (sphere3.dbar jStd (fun b : S2 => p1Mob (p1htCc A a b)
            (p1bz12U a η p1bxId b)) y))) : Form E2 sphTree2.X) =
      ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η p1bxId a
        (sphere3.dbar jStd (p1bz12U a η p1bxId))) : Form E2 sphTree2.X) +
      ((p1bu1TrN ha η (p1bu1_hU η)).B (fun z : S2 => p1htZ sphere3 (p1hfC A a) z
        (p1bu1G a η z)) : Form E2 sphTree2.X) := by
    rw [p1ht_Pl_dbar η hmd hA hR]
    exact funext fun z => p1ht_B_add _ _ _ z
  rw [e3]
  exact h2

/-- **The section over `a ≠ 0`**: `f + s_A` represents `∂̄` of the twisted map. -/
theorem p1ht_secSa {x : (ntEuSc C) 0} (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (η : Section E2 sphTree2.X) x.1)
    (hA : P1hfFlat A (p1hfRho s₁)) (hR : s₁ + 1 ≤ glLength a / 2)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    (p1bz12Glu (J := J) C ha η p1bxId h1 hs rd hinj hfix hrJ hmd hsec).Rep g fun y : S2 =>
      (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp
        (sphere3.dbar jStd (fun b : S2 => p1Mob (p1htCc A a b) (p1bz12U a η p1bxId b)) y) := by
  have hP := (p1bz12Glu (J := J) C ha η p1bxId h1 hs rd hinj hfix hrJ hmd hsec).sec.2
  refine ⟨fun y : S2 => p1htDi_dbar_anti (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y, ?_⟩
  have e4 : (rd g).1 = (rd g₀).1 + (p1htOp C A x).1 := by rw [hg]; rfl
  have h := p1ht_secSa_rep C ha η h1 hs rd hmd hsec hx hA hR hP
  rw [← e4] at h
  exact h

/-- **The realisation over `a ≠ 0` along the twisted map** on the sphere model of `S_a`. -/
def p1htAtSa {x : (ntEuSc C) 0} (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (η : Section E2 sphTree2.X) x.1)
    (hA : P1hfFlat A (p1hfRho s₁)) (hR : s₁ + 1 ≤ glLength a / 2)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    P1Bz10At L g J sphere3 fun y : S2 => p1Mob (p1htCc A a y) (p1bz12U a η p1bxId y) :=
  p1htActAt (X := sphere3) (p1htCc A a)
    (p1bz12Glu C ha η p1bxId h1 hs rd hinj hfix hrJ hmd hsec)
    (p1ht_secSa C ha η h1 hs rd hinj hfix hrJ hmd hsec hx hA hR hg)

end Glu

end GWMemoir
