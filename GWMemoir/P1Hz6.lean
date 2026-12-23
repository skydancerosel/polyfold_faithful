import GWMemoir.P1Hz5

/-!
# The realisation at every point of a chart at a twisted centre on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), (4.18)
(p. 116) and Theorem 1.12 (p. 9), for the charts of `GWMemoir.P1Hh4`, over all four types of the
gluing parameters `(a₁, a₂)`.

* `p1hzReal0`: the realisation with zeros over `a = 0`;
* `p1hzL`, `p1hzJ`, `p1hzg`: the fibre `P_a(F₀)`, its complex structure and the section `g + s_A`
  at a point of the chart;
* `p1hzR00`, `p1hzR10`, `p1hzR01`, `p1hzR11`: the realisations of the four types;
* `p1hzAt00`, `p1hzAt10`, `p1hzAt01`, `p1hzAt11`, **`p1hzAt`**: the realisation at every point;
* **`p1hz_hz0`**, **`p1hz_hz1`**: `∂̄` of the object vanishes iff `g + s_A` does.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Over `a = 0` -/

section Zero

variable (C : NTChart chain3 ntCentre3) {x : (ntEuSc C) 0}
  (H : NTZeroHypO C ntNodeDiscs_centre3 x) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  (A : P1hdTw chain3.X)

/-- The realisation along the untwisted map `ex(u₀, η_x)` over `a = 0`, on a fibre read by `rd`. -/
def p1hzVal0 {L : Type 1} {g₀ : L} {J : L → L} (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (hsec : rd g₀ = ntN C ntNodeDiscs_centre3 x) :
    P1Bz10At L g₀ J chain3.X (ntExp ntCentre3 C.L (ntKEta C x)) :=
  p1bz10Val (X := chain3.X) C.ntAtlas C.δ C.h0 C.hmono (fun v => (rd v).1)
    (fun v w h => hinj (Subtype.ext h)) (fun v => (rd v).2)
    (fun v => congrArg Subtype.val (hrJ v))
    (fun z => C.L.transport jStd (ntCentre3.fold z) (ntKEta C x z))
    (fun z => Ring.inverse (C.L.transport jStd (ntCentre3.fold z) (ntKEta C x z)))
    (fun z => Ring.mul_inverse_cancel _ (H.unit z)) (fun z => Ring.inverse_mul_cancel _ (H.unit z))
    (fun z => C.L.transport_comp_J jStd (ntCentre3.fold z) (ntKEta C x z))
    (F₀ := ntSecF ntCentre3 C.L (ntKEta C x)) (by rw [hsec]; exact H.rep)
    (fun z => by
      change _ = C.L.transport jStd (ntCentre3.fold z) (ntKEta C x z) *
        (Ring.inverse (C.L.transport jStd (ntCentre3.fold z) (ntKEta C x z)) *
          chain3.X.dbar jStd (ntExp ntCentre3 C.L (ntKEta C x)) z)
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (H.unit z), one_mul])

include H hL in
/-- `Γ⁻¹ dM⁻¹ ∂̄(A·ex(u₀, η)) = Γ⁻¹ ∂̄ ex(u₀, η) + s_A`. -/
lemma p1hz_sec0_eq : (fun y => (Ring.inverse (C.L.transport jStd (ntCentre3.fold y)
      (ntKEta C x y))).comp ((p1htDi A.c (ntExp ntCentre3 C.L (ntKEta C x)) y).comp
        (chain3.X.dbar jStd (fun b => p1Mob (A.c b) (ntExp ntCentre3 C.L (ntKEta C x) b)) y))) =
    ntSecF ntCentre3 C.L (ntKEta C x) + p1hzS A (ntKEta C x) := by
  have h := p1hz_Di_dbar A (u := ntExp ntCentre3 C.L (ntKEta C x))
    fun y hy => (H.c1 y hy).mdifferentiableAt one_ne_zero
  funext y
  refine (congrArg (fun T : E2 →L[ℝ] E2 => (Ring.inverse (C.L.transport jStd (ntCentre3.fold y)
    (ntKEta C x y))).comp T) (congrFun h y)).trans ?_
  refine (ContinuousLinearMap.comp_add _ _ _).trans ?_
  change _ = ntSecF ntCentre3 C.L (ntKEta C x) y +
    p1htS (X := chain3.X) p1NLoc A.c ntCentre3.fold (ntKEta C x) y
  rw [← hL]
  rfl

include H hL in
/-- The blocks of `∂̄` of the twisted map over `a = 0`. -/
lemma p1hz_sec0_rep : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    (fun y => (Ring.inverse (C.L.transport jStd (ntCentre3.fold y)
      (ntKEta C x y))).comp ((p1htDi A.c (ntExp ntCentre3 C.L (ntKEta C x)) y).comp
        (chain3.X.dbar jStd (fun b => p1Mob (A.c b) (ntExp ntCentre3 C.L (ntKEta C x) b)) y)))
    ((ntN C ntNodeDiscs_centre3 x).1 + (p1hzOp A C h1 x).1) := by
  rw [p1hz_sec0_eq C H hL A]
  exact H.rep.add (p1hzOp_rep A C h1 (ntKEta_spec C x).2.2.1)

/-- **The realisation with zeros over `a = 0`** along the twisted map. -/
def p1hzReal0 {L : Type 1} [Zero L] {g₀ g : L} {J : L → L} (rd : L → (ntFib C) 0)
    (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hsec : rd g₀ = ntN C ntNodeDiscs_centre3 x)
    (hg : rd g = rd g₀ + p1hzOp A C h1 x) :
    P1htReal L g J chain3.X fun y => p1Mob (A.c y) (ntExp ntCentre3 C.L (ntKEta C x) y) where
  toP1Bz10At := p1htActAt A.c (p1hzVal0 (J := J) C H rd hinj hrJ hsec) (by
    refine ⟨fun y => p1htDi_dbar_anti A.c (ntExp ntCentre3 C.L (ntKEta C x)) y, ?_⟩
    have e : (rd g).1 = (ntN C ntNodeDiscs_centre3 x).1 + (p1hzOp A C h1 x).1 := by
      rw [hg, hsec]; rfl
    have h := p1hz_sec0_rep C H h1 hL A
    rw [← e] at h
    exact h)
  zero := by
    refine ⟨fun y => ?_, ?_⟩
    · change (p1htDi A.c (ntExp ntCentre3 C.L (ntKEta C x)) y).comp (0 : E2 →L[ℝ] E2) ∈ _
      rw [p1ht_comp_zero]; exact p1ht_zero_anti _ _ _
    · have e : (fun y => (Ring.inverse (C.L.transport jStd (ntCentre3.fold y) (ntKEta C x y))).comp
          ((p1htDi A.c (ntExp ntCentre3 C.L (ntKEta C x)) y).comp
            ((0 : Form E2 chain3.X) y))) = (0 : Form E2 chain3.X) := funext fun y =>
        (congrArg _ (p1ht_comp_zero _)).trans (p1ht_comp_zero _)
      change IsFormRep (fun y => (Ring.inverse (C.L.transport jStd (ntCentre3.fold y)
        (ntKEta C x y))).comp ((p1htDi A.c
          (ntExp ntCentre3 C.L (ntKEta C x)) y).comp ((0 : Form E2 chain3.X) y))) (rd 0).1
      rw [e, hr0]
      exact p1ht_rep_zero C
  van h hc := by
    have h2 := h.2
    have e0 : (rd 0).1 = 0 := by rw [hr0]; rfl
    change IsFormRep _ (rd 0).1 at h2
    rw [e0] at h2
    refine p1ht_zero_of_rep (T := chain3) (C := C) h2
      (u := fun y => p1Mob (A.c y) (ntExp ntCentre3 C.L (ntKEta C x) y))
      (chain3.X.dbar_mem_antiLinearForms jStd _) hc
      (R := fun y => (Ring.inverse (C.L.transport jStd (ntCentre3.fold y) (ntKEta C x y))).comp
        (p1htDi A.c (ntExp ntCentre3 C.L (ntKEta C x)) y)) (fun y v hv => ?_)
      fun y => rfl
    have h3 := congrArg (fun K : E2 →L[ℝ] E2 =>
      K (p1htDi A.c (ntExp ntCentre3 C.L (ntKEta C x)) y v))
      (Ring.mul_inverse_cancel _ (H.unit y))
    have h4 : p1htDi A.c (ntExp ntCentre3 C.L (ntKEta C x)) y v = 0 :=
      h3.symm.trans ((congrArg (C.L.transport jStd (ntCentre3.fold y) (ntKEta C x y)) hv).trans
        (map_zero _))
    exact (p1ht_d_Di A.c (ntExp ntCentre3 C.L (ntKEta C x)) y v).symm.trans
      ((congrArg _ h4).trans (map_zero _))

end Zero

/-! ## 2. The data at a point of the chart -/

section Chart

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)
local notation "OC" => p1hhO C isCutoff_stdCutoff D

include F in
/-- The regularity of the untwisted map at the points of the chart. -/
lemma p1hz_reg (x : OC) : NTZeroHypO C ntNodeDiscs_centre3 x.1.2 ∧
    P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C x.1.2)) :=
  ⟨(p1bwRad_spec C ntNodeDiscs_centre3 _ ((p1hh_norm_lt x).trans_le F.hrz)).1,
    (p1bw12R7_spec C).1 _ ((p1hh_norm_lt x).trans_le F.hr7)⟩

include F in
/-- The point of the tree chart. -/
lemma p1hz_data (x : OC) : p1bcCL C 0 x.1 ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C)
      {x | ‖x‖ < ntPtdRad C ntNodeDiscs_centre3} ∧ ‖(p1bcCL C 0 x.1).1‖ < ntSpA1 C ∧
    ntProj C isCutoff_stdCutoff (p1bcCL C 0 x.1).1 (p1bcCL C 0 x.1).2 = (p1bcCL C 0 x.1).2 := by
  obtain ⟨h1, hP, hr, -⟩ := (p1cuO_mem_iff C isCutoff_stdCutoff).1 x.2.1
  have hn : ‖(p1bcCL C 0 x.1).1‖ = ‖x.1.1‖ := p1bcℓ_norm x.1.1
  refine ⟨⟨?_, ?_⟩, by rw [hn]; exact h1, hP⟩
  · change ‖(p1bcCL C 0 x.1).1‖ < ntA0 C
    rw [hn]; exact h1.trans_le (p1gb9_ntSpA1_le_ntA0 C)
  · change ‖x.1.2‖ < ntPtdRad C ntNodeDiscs_centre3
    exact hr.trans_le (F.hrR.trans (ntIdxRad_le C ntNodeDiscs_centre3))

/-- The gluing parameters are `< 1/2`. -/
lemma p1hz_half (x : OC) (i : Fin chain3.k) : ‖(p1bcCL C 0 x.1).1 i‖ < 1 / 2 := by
  rcases p1bw9_fin2 i with rfl | rfl
  · exact p1hh_half₁ x
  · exact p1hh_half₂ x

/-- The fibre over a point of the chart. -/
abbrev p1hzL (x : OC) : Type 1 := p1fLU (ΦC) x.1.1

/-- The section `g + s_A` at a point of the chart. -/
def p1hzg (x : OC) : p1hzL x :=
  ⟨ULift.up (p1hzSec F x.1), (p1f_mem_LU (ΦC)).2 (p1hzSec_fix F h x.1 x.2)⟩

/-- The untwisted section at a point of the chart. -/
def p1hzg₀ (x : OC) : p1hzL x :=
  ⟨ULift.up (p1hzG₀ C x.1), (p1f_mem_LU (ΦC)).2 (p1hzG₀_fix F x.1 x.2)⟩

/-- **The complex structure of the fibre.** -/
abbrev p1hzJ (x : OC) : p1hzL x →L[ℝ] p1hzL x :=
  p1bz9JL (ΦC) (p1bz9JC C 0) (fun _ w => p1bz9_rho C _ w) x.1.1

/-- The reading of the fibre in the forms of the tree chart. -/
def p1hzRd (x : OC) (v : p1hzL x) : (ntFib C) 0 := v.1.down

lemma p1hzRd_inj (x : OC) : Injective (p1hzRd x) := fun _ _ h => Subtype.ext (ULift.ext _ _ h)

lemma p1hzRd_fix (x : OC) (v : p1hzL x) :
    p1b3Rho C (p1bcCL C 0 x.1).1 0 (p1hzRd x v) = p1hzRd x v := (p1f_mem_LU (ΦC)).1 v.2

lemma p1hzRd_g (x : OC) :
    p1hzRd x (p1hzg F h x) = p1hzRd x (p1hzg₀ F x) + p1hzOp D.A C F.h1 x.1.2 := rfl

/-- The section `g` over `(a₁, a₂) = 0`. -/
lemma p1hzRd_zero (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) :
    p1hzRd x (p1hzg₀ F x) = ntN C ntNodeDiscs_centre3 x.1.2 := by
  have e : p1bcCL C 0 x.1 = ((0 : Fin chain3.k → ℂ), x.1.2) := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases p1bw9_fin2 i with rfl | rfl
    · exact h₁
    · exact h₂
  change ntFillG C ntNodeDiscs_centre3 (fun _ => ntcE C) (p1bcCL C 0 x.1) = _
  rw [e, ntFillG_zero]

lemma p1hz_isRep (x : OC) : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    (ntKEta C x.1.2) x.1.2.1 := (ntKEta_spec C _).2.2.1

include F in
/-- The untwisted map in the two notations. -/
lemma p1hz_U (x : OC) : p1byU (ntKEta C x.1.2) = p1hhU C x.1.2 := by
  rw [p1hhU, F.hL, ← p1buc9_eta]

/-! ## 3. The realisation at the points of the four types -/

include h in
/-- The family is constant on the discs at the nodes. -/
lemma p1hz_flat : P1hhFlat D.A (p1hfRho D.s₁) := by
  obtain ⟨_, _, _, hR⟩ := h
  exact hR.flat

include h in
lemma p1hz_exp {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < D.s) :
    Real.exp (-Real.pi * glLength a) ≤ p1hfRho D.s₁ := by
  obtain ⟨_, _, _, hR⟩ := h
  exact hR.exp_le ha0 ha

include h in
lemma p1hz_c_le {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < D.s) : ‖nodeSa_c a‖ ≤ 1 := by
  obtain ⟨_, _, _, hR⟩ := h
  exact hR.norm_c_le ha0 ha

include h in
lemma p1hz_thin' (x : OC) (j : Fin chain3.k) (hj : (p1bcCL C 0 x.1).1 j ≠ 0) :
    D.s₁ + 1 ≤ glLength ((p1bcCL C 0 x.1).1 j) / 2 := by
  obtain ⟨_, _, _, hR⟩ := h
  exact p1hz_thin x.2.2 hR.thin j hj

include F h in
/-- The glued map of type `10` is differentiable off the nodal points. -/
lemma p1hz_mdiff10 (x : OC) (h₁ : x.1.1.1 ≠ 0) : ∀ y ∉ twoSpheres.nodalPts,
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1) y := by
  obtain ⟨_, _, _, hR⟩ := h
  have hr := (hR.rad.adm x.1.2 (p1hh_norm_lt x)).reg10 isCutoff_stdCutoff p1Std h₁ (p1hh_half₁ x)
  rw [p1hh_map10_std] at hr
  rw [p1hz_U F x]
  exact fun y hy => (p1so_contMDiffAt_of_isHlocNear twoSpheres le_rfl hr.continuous
    (hr.regular y hy)).mdifferentiableAt one_ne_zero

include F h in
/-- The glued map of type `01` is differentiable off the nodal points. -/
lemma p1hz_mdiff01 (x : OC) (h₂ : x.1.1.2 ≠ 0) : ∀ y ∉ twoSpheres.nodalPts,
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2) y := by
  obtain ⟨_, _, _, hR⟩ := h
  have hr := (hR.rad.adm x.1.2 (p1hh_norm_lt x)).reg01 isCutoff_stdCutoff p1Std h₂ (p1hh_half₂ x)
  rw [p1hh_map01_std] at hr
  rw [p1hz_U F x]
  exact fun y hy => (p1so_contMDiffAt_of_isHlocNear twoSpheres le_rfl hr.continuous
    (hr.regular y hy)).mdifferentiableAt one_ne_zero

include F h in
/-- The glued map of type `11` is differentiable. -/
lemma p1hz_mdiff11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) : ∀ y ∉ sphere3.nodalPts,
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1cgGl11 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 x.1.1.2) y := by
  obtain ⟨_, _, _, hR⟩ := h
  have hr := (hR.rad.adm x.1.2 (p1hh_norm_lt x)).reg11 isCutoff_stdCutoff p1Std h₁ (p1hh_half₁ x)
    h₂ (p1hh_half₂ x) h₁ (p1hh_half₁ x)
  rw [p1hh_map11_std] at hr
  rw [p1hz_U F x]
  exact fun y _ => (p1so_contMDiffAt_of_isHlocNear (nodeSa_surf x.1.1.1 h₁ (p1hh_half₁ x)) le_rfl
    hr.continuous (hr.regular y)).mdifferentiableAt one_ne_zero

/-- The family over `a₁, a₂ ≠ 0` as a twist of the sphere. -/
def p1hzT11 {A : P1hdTw chain3.X} {a₁ a₂ : ℂ} {ρ : ℝ} (hA : P1hhFlat A ρ)
    (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (hc : ‖nodeSa_c a₁‖ ≤ 1)
    (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) : P1hdTw sphere3 where
  c := p1hhC11 A a₁ a₂
  smooth := p1hhC11_smooth hA hρ₁ hc hρ₂
  const p hp := absurd hp (Set.notMem_empty p)

/-- **`H s_A = z_{A_a}(·, G)` over `(a₁, a₂)`**, for a twist of the sphere given by the family. -/
lemma p1hz_H11' {A : P1hdTw chain3.X} {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))
    {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) {ρ : ℝ} (hA : P1hhFlat A ρ)
    (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ)
    (hc : ‖nodeSa_c a₁‖ ≤ 1) (B : P1hdTw sphere3) (hB : B.c = p1hhC11 A a₁ a₂) :
    p1byH11 hη ha₁ ha₂ (p1hzS A η) = fun y : sphere3.S =>
      p1htZ sphere3 B.c y (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ y) := by
  rw [hB]
  exact p1hz_H11 hη ha₁ ha₂ hA hρ₁ hρ₂ hc

/-- A realisation read along an equal map. -/
def p1hzMap {L : Type 1} [Zero L] {g : L} {J : L → L} {m : ℕ} {X : NodalSurface m}
    {u u' : X.S → S2} (e : u = u') (P : P1htReal L g J X u) : P1htReal L g J X u' := e ▸ P

/-- A realisation read along an equal object. -/
def p1hzObj {L : Type 1} [Zero L] {g : L} {J : L → L} {n k : ℕ} {d : ℝ}
    {α β : StableMap omS2 n k d} (e : α = β) (P : P1htReal L g J β.dom β.u) :
    P1htReal L g J α.dom α.u := e ▸ P

/-- The realisation on a sphere does not depend on the marked points. -/
def p1hzSph {L : Type 1} [Zero L] {g : L} {J : L → L} {n : ℕ} (w : Fin n → S2) (hw : Injective w)
    {u : S2 → S2} (P : P1htReal L g J sphere3 u) : P1htReal L g J (p1nmSph w hw) u :=
  ⟨⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩, P.zero, P.van⟩

/-- The realisations on the domains of the objects of the four types. -/
def p1hzOn00 {L : Type 1} [Zero L] {g : L} {J : L → L} (x : OC)
    (P : P1htReal L g J chain3.X (D.A.act (p1hhU C x.1.2))) :
    P1htReal L g J (p1hhObj00 h x).dom (p1hhObj00 h x).u :=
  ⟨⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩, P.zero, P.van⟩

def p1hzOn10 {L : Type 1} [Zero L] {g : L} {J : L → L} (x : OC) (h₁ : x.1.1.1 ≠ 0)
    (P : P1htReal L g J twoSpheres (p1hhMap10 D.A stdCutoff x.1.1.1 (p1hhU C x.1.2))) :
    P1htReal L g J (p1hhObj10 h x h₁).dom (p1hhObj10 h x h₁).u :=
  ⟨⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩, P.zero, P.van⟩

def p1hzOn01 {L : Type 1} [Zero L] {g : L} {J : L → L} (x : OC) (h₂ : x.1.1.2 ≠ 0)
    (P : P1htReal L g J twoSpheres (p1hhMap01 D.A stdCutoff x.1.1.2 (p1hhU C x.1.2))) :
    P1htReal L g J (p1hhObj01 h x h₂).dom (p1hhObj01 h x h₂).u :=
  ⟨⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩, P.zero, P.van⟩

def p1hzOn11 {L : Type 1} [Zero L] {g : L} {J : L → L} (x : OC) (h₁ : x.1.1.1 ≠ 0)
    (h₂ : x.1.1.2 ≠ 0)
    (P : P1htReal L g J sphere3 (p1hhMap11 D.A stdCutoff x.1.1.1 x.1.1.2 (p1hhU C x.1.2))) :
    P1htReal L g J (p1hhObj11 h x h₁ h₂).dom (p1hhObj11 h x h₁ h₂).u :=
  p1hzSph _ _ P

include F in
lemma p1hz_map00 (x : OC) : (fun y : chain3.X.S => p1Mob (D.A.c y) (ntExp ntCentre3 C.L (ntKEta C
    x.1.2) y)) =
    D.A.act (p1hhU C x.1.2) :=
  funext fun y => congrArg (p1Mob (D.A.c y))
      (congrFun (by rw [F.hL]; exact p1hz_U F x) y)

/-- The realisation of type `00` along the twisted map. -/
def p1hzR00 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) chain3.X fun y => p1Mob (D.A.c y) (ntExp ntCentre3
      C.L (ntKEta C x.1.2) y) :=
  p1hzReal0 C (p1hz_reg F x).1 F.h1 F.hL D.A (g₀ := p1hzg₀ F x) (g := p1hzg F h x)
      (J := p1hzJ x) (p1hzRd x) (p1hzRd_inj x) rfl (fun _ => rfl) (p1hzRd_zero F x h₁ h₂)
      (p1hzRd_g F h x)

/-- **The realisation at the points `(0, 0, η)`.** -/
def p1hzAt00 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) (p1hhObj5 h x).dom (p1hhObj5 h x).u :=
  p1hzObj (p1hhObj5_of_00 h x h₁ h₂)
    (p1hzOn00 h x (p1hzMap (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂)))

include F in
lemma p1hz_map10 (x : OC) : (fun y : twoSpheres.S => p1Mob (p1hhC10 D.A x.1.1.1 y)
      (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 y)) =
    p1hhMap10 D.A stdCutoff x.1.1.1 (p1hhU C x.1.2) :=
  funext fun y => congrArg (fun u => p1Mob (p1hhC10 D.A x.1.1.1 y)
      (p1cgGl10 u stdCutoff x.1.1.1 y)) (p1hz_U F x)

/-- The realisation of type `10` along the twisted map. -/
def p1hzR10 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) twoSpheres fun y => p1Mob (p1hhC10 D.A x.1.1.1 y)
      (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 y) :=
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  p1hzReal (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) F.h1 hd.2.1 (p1hz_half x)
      (p1hzRd x) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl)
      (p1byA10 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hzA10 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x)
      (p1hhT10 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))) (p1hz_mdiff10 F h x h₁)
      (p1hz_H10 _ _ (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))) (p1hzRd_g F h x)

/-- **The realisation at the points `(a₁, 0, η)`**, `a₁ ≠ 0`. -/
def p1hzAt10 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) (p1hhObj5 h x).dom (p1hhObj5 h x).u :=
  p1hzObj (p1hhObj5_of_10 h x h₁ h₂)
    (p1hzOn10 h x h₁ (p1hzMap (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂)))

include F in
lemma p1hz_map01 (x : OC) : (fun y : twoSpheres.S => p1Mob (p1hhC01 D.A x.1.1.2 y)
      (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2 y)) =
    p1hhMap01 D.A stdCutoff x.1.1.2 (p1hhU C x.1.2) :=
  funext fun y => congrArg (fun u => p1Mob (p1hhC01 D.A x.1.1.2 y)
      (p1cgGl01 u stdCutoff x.1.1.2 y)) (p1hz_U F x)

/-- The realisation of type `01` along the twisted map. -/
def p1hzR01 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) twoSpheres fun y => p1Mob (p1hhC01 D.A x.1.1.2 y)
      (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2 y) :=
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  p1hzReal (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) F.h1 hd.2.1 (p1hz_half x)
      (p1hzRd x) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl)
      (p1byA01 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hzA01 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x)
      (p1hhT01 (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hz_mdiff01 F h x h₂)
      (p1hz_H01 _ _ (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hzRd_g F h x)

/-- **The realisation at the points `(0, a₂, η)`**, `a₂ ≠ 0`. -/
def p1hzAt01 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) (p1hhObj5 h x).dom (p1hhObj5 h x).u :=
  p1hzObj (p1hhObj5_of_01 h x h₁ h₂)
    (p1hzOn01 h x h₂ (p1hzMap (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂)))

include F in
lemma p1hz_map11 (x : OC) : (fun y : S2 => p1Mob (p1hhC11 D.A x.1.1.1 x.1.1.2 y)
      (p1cgGl11 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 x.1.1.2 y)) =
    p1hhMap11 D.A stdCutoff x.1.1.1 x.1.1.2 (p1hhU C x.1.2) :=
  funext fun y => congrArg (fun u => p1Mob (p1hhC11 D.A x.1.1.1 x.1.1.2 y)
      (p1cgGl11 u stdCutoff x.1.1.1 x.1.1.2 y)) (p1hz_U F x)

/-- The realisation of type `11` along the twisted map. -/
def p1hzR11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) sphere3 fun y => p1Mob (p1hhC11 D.A x.1.1.1 x.1.1.2
      y)
      (p1cgGl11 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 x.1.1.2 y) :=
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  p1hzReal (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) F.h1 hd.2.1 (p1hz_half x)
      (p1hzRd x) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl)
      (p1byA11 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hzA11 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x)
      (p1hzT11 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x)) (p1hz_c_le h h₁ (p1hh_lt₁ x))
        (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hz_mdiff11 F h x h₁ h₂)
      (p1hz_H11' (p1by_unit F.hL hr.1) (a₁ := x.1.1.1) (a₂ := x.1.1.2) ⟨h₁, p1hh_half₁ x⟩
        ⟨h₂, p1hh_half₂ x⟩ (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x)) (p1hz_exp h h₂ (p1hh_lt₂ x))
        (p1hz_c_le h h₁ (p1hh_lt₁ x)) _ rfl) (p1hzRd_g F h x)

/-- **The realisation at the points `(a₁, a₂, η)`**, `a₁, a₂ ≠ 0`. -/
def p1hzAt11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) (p1hhObj5 h x).dom (p1hhObj5 h x).u :=
  p1hzObj (p1hhObj5_of_11 h x h₁ h₂)
    (p1hzOn11 h x h₁ h₂ (p1hzMap (p1hz_map11 F x) (p1hzR11 F h x h₁ h₂)))

open scoped Classical in
/-- The realisation at every point, for the object with the slice points. -/
def p1hzAt5 (x : OC) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) (p1hhObj5 h x).dom (p1hhObj5 h x).u :=
  if h₁ : x.1.1.1 = 0 then
    if h₂ : x.1.1.2 = 0 then p1hzAt00 F h x h₁ h₂ else p1hzAt01 F h x h₁ h₂
  else if h₂ : x.1.1.2 = 0 then p1hzAt10 F h x h₁ h₂ else p1hzAt11 F h x h₁ h₂

/-- **The realisation of the fibres by `(0,1)`-forms along the maps of the chart**, at every point:
every vector represents a form of the class, the represented form determines the vector, and
`g + s_A` represents `∂̄_J` of the object. -/
def p1hzAt (x : OC) :
    P1htReal (p1hzL x) (p1hzg F h x) (p1hzJ x) (p1hhObj h x).dom (p1hhObj h x).u :=
  let P := p1hzAt5 F h x
  ⟨⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩, P.zero, P.van⟩

/-- **A holomorphic object is a zero of the section.** -/
theorem p1hz_hz0 (x : OC) (hx : (p1hhObj h x).dbar jStd = 0) : p1hzg F h x = 0 :=
  (p1hzAt F h x).hz0 hx

/-- **A zero of the section with continuous `∂̄` is a holomorphic object.** -/
theorem p1hz_hz1 (x : OC) (hx : p1hzg F h x = 0)
    (hc : IsContForm (p1hhObj h x).u ((p1hhObj h x).dbar jStd)) :
    (p1hhObj h x).dbar jStd = 0 :=
  (p1hzAt F h x).hz1 hx (p1hhObj h x).continuous hc

end Chart

end GWMemoir
