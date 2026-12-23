import GWMemoir.P1Hz7
import GWMemoir.P1Hy5
import GWMemoir.P1Hq13

/-!
# The zeros of the section at the twisted centres, without continuity of `∂̄_J u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: `∂̄_J`
vanishes exactly at the holomorphic objects), for the charts of the types `N`, `T` and `C`.

A form represented by the zero vector is not injective on any nonempty open set (`P1hzInj`).  For
`∂̄_J u`, which is anti-linear, this gives a dense set of zeros, and `p1hq_dbar_zero_of_dense` gives
`∂̄_J u = 0`.  No continuity of `∂̄_J u` at the nodal points enters.

* `p1kf_dbar_zero`: `∂̄_J u = 0` for a stable map if `∂̄_J u` is not injective on any nonempty
  open set;
* `P1kfVan`: a realisation in which `∂̄_J u` is not injective on any nonempty open set if it is
  represented by `0`; `p1kf_van_real0`, `p1kf_van_realSa`, `p1kf_van_C0`, `p1kf_van_C`: the
  realisations over `a = 0` and over `a ≠ 0`;
* **`p1kf_N_zero`**, **`p1kf_T_zero`**, **`p1kf_C_zero`**: at every point of a chart of type `N`,
  `T`, `C` the section vanishes only if `∂̄_J u = 0` for the object `u` of the point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Forms which are not injective on open sets -/

/-- **`∂̄_J u = 0` for a stable map `u`** if `∂̄_J u` is not injective on any nonempty open set. -/
theorem p1kf_dbar_zero {m k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (α : StableMap omS2 m k δ)
    (h : ¬ P1hzInj α.dom (α.dom.dbar jStd α.u)) : α.dbar jStd = 0 := by
  refine p1hq_dbar_zero_of_dense hk α (p1hq_dense_of_vec α fun U hU hne => ?_)
  by_contra hn
  push Not at hn
  exact h ⟨U, hU, hne, fun z hz v hv => by_contra fun hv0 => hn z hz v hv0 hv⟩

lemma p1kf_inj_comp {m : ℕ} {X : NodalSurface m} {ζ : Form E2 X} {R : X.S → E2 →L[ℝ] E2}
    (hR : ∀ y v, R y v = 0 → v = 0) (h : P1hzInj X ζ) :
    P1hzInj X fun y => (R y).comp (ζ y) := by
  obtain ⟨U, hU, hne, hg⟩ := h
  exact ⟨U, hU, hne, fun z hz v hv => hg z hz v (hR z _ hv)⟩

lemma p1kf_Di_inj {m : ℕ} {X : NodalSurface m} (c : X.S → p1Conf3) (u : X.S → S2) (y : X.S)
    (v : E2) (h : p1htDi c u y v = 0) : v = 0 :=
  (p1ht_d_Di c u y v).symm.trans ((congrArg _ h).trans (map_zero _))

/-- A form represented by `0` on a tree chart is not injective on any nonempty open set. -/
lemma p1kf_not_inj {m : ℕ} {T : SphTree m} {c : NTCentre T} {C : NTChart T c} {F : Form E2 T.X}
    (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F 0) :
    ¬ P1hzInj T.X F := by
  rintro ⟨U, hU, hUn, hV⟩
  obtain ⟨y, hy, v, hv, h0⟩ := p1ht_dense_zero h hU hUn
  exact hv (hV y hy v h0)

/-- `M_a^*` preserves injectivity on open sets. -/
lemma p1kf_inj_Pl {a : ℂ} (η : Section E2 twoSpheres) {ζ : Form E2 sphere3}
    (h : P1hzInj sphere3 ζ) : P1hzInj sphere3 (p1bz12Pl η p1bxId a ζ) := by
  obtain ⟨U, hU, ⟨z₀, hz₀⟩, hg⟩ := h
  change Set S2 at U
  change S2 at z₀
  refine ⟨(t4kM a ⁻¹' U : Set S2), IsOpen.preimage (t4kM a).continuous hU,
    ⟨(t4kM a).symm z₀, ?_⟩, fun (z : S2) hz v hv => ?_⟩
  · change t4kM a ((t4kM a).symm z₀) ∈ U
    rw [(t4kM a).apply_symm_apply]; exact hz₀
  · have e : p1bz12Pl η p1bxId a ζ z v =
        ζ (t4kM a z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) z v) := p1ht_Di_id η (a := a) (t4kM a z) _
    by_contra hne
    exact p1ht_diffeo_inj (t4kM a) z hne (hg _ hz _ (e.symm.trans hv))

/-! ## 2. The realisations -/

section Van

variable {L : Type 1} [Zero L] {g₀ : L} {J : L → L}

/-- **If `∂̄_J u` is represented by `0`, it is not injective on any nonempty open set.** -/
def P1kfVan {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (P : P1Bz10At L g₀ J X u) : Prop :=
  P.Rep 0 (X.dbar jStd u) → ¬ P1hzInj X (X.dbar jStd u)

lemma P1kfVan.mapEq {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} {P : P1htReal L g₀ J X u}
    (h : P1kfVan P.toP1Bz10At) (e : u = u') : P1kfVan (P.mapEq e).toP1Bz10At := by
  subst e; exact h

lemma P1kfVan.objEq {m n : ℕ} {d : ℝ} {α α' : StableMap omS2 m n d}
    {P : P1htReal L g₀ J α.dom α.u} (h : P1kfVan P.toP1Bz10At) (e : α = α') :
    P1kfVan (P.objEq e).toP1Bz10At := by
  subst e; exact h

lemma P1kfVan.hzMap {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} {P : P1htReal L g₀ J X u}
    (h : P1kfVan P.toP1Bz10At) (e : u = u') : P1kfVan (p1hzMap e P).toP1Bz10At := by
  subst e; exact h

lemma P1kfVan.hzObj {m n : ℕ} {d : ℝ} {α β : StableMap omS2 m n d}
    {P : P1htReal L g₀ J β.dom β.u} (h : P1kfVan P.toP1Bz10At) (e : α = β) :
    P1kfVan (p1hzObj e P).toP1Bz10At := by
  subst e; exact h

lemma P1kfVan.map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u' = u)
    {P : P1Bz10At L g₀ J X u} (h : P1kfVan P) : P1kfVan (p1bz13Map e P) := by
  subst e; exact h

lemma P1kfVan.eq {m : ℕ} {d : ℝ} {α β : StableMap omS2 m 3 d} (e : α = β)
    {P : P1Bz10At L g₀ J β.dom β.u} (h : P1kfVan P) : P1kfVan (p1bz13Eq e P) := by
  subst e; exact h

lemma P1kfVan.forget {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1kfVan P) (ι : Fin n ↪ Fin m) : P1kfVan (p1bz13Forget P ι) := h

lemma P1kfVan.set {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1kfVan P) (z : Fin n → X.S) (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) :
    P1kfVan (p1bz13Set P z hz hzn) := h

lemma P1kfVan.two {u : S2 ⊕ S2 → S2} {P : P1Bz10At L g₀ J sphTree2.X u} (h : P1kfVan P) :
    P1kfVan (p1bz13Two P) := h

/-- **A zero of the section is a solution**, for a realisation along a stable map. -/
theorem P1kfVan.dbar {m : ℕ} {d : ℝ} {α : StableMap omS2 m 3 d} {P : P1Bz10At L g₀ J α.dom α.u}
    (h : P1kfVan P) (h0 : g₀ = 0) : α.dbar jStd = 0 := by
  subst h0
  exact p1kf_dbar_zero le_rfl α (h P.sec)

end Van

section Tree

variable {L : Type 1} [Zero L] {g₀ g : L} {J : L → L}

/-- Two spheres, over `a = 0`. -/
theorem p1kf_van_real0 (C : NTChart sphTree2 ntCentre2) {x : (ntEuSc C) 0}
    (H : NTZeroHypO C ntNodeDiscs_centre2 x) (hL : C.L = p1NLoc) (A : P1hdTw twoSpheres)
    (rd : L → (ntFib C) 0) (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hsec : rd g₀ = ntN C ntNodeDiscs_centre2 x)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    P1kfVan (p1htReal0 C H hL A (J := J) rd hinj hr0 hrJ hsec hg).toP1Bz10At := fun h hi => by
  have h2 := h.2
  have e0 : (rd 0).1 = 0 := by rw [hr0]; rfl
  change IsFormRep _ (rd 0).1 at h2
  rw [e0] at h2
  refine p1kf_not_inj (T := sphTree2) (C := C) h2 ?_
  have h3 := p1kf_inj_comp (R := fun y => p1htDi (X := sphTree2.X) A.c
    (ntExp ntCentre2 C.L (ntKEta C x)) y) (fun y v hv => p1kf_Di_inj _ _ y v hv) hi
  exact p1kf_inj_comp (R := fun y => Ring.inverse (C.L.transport jStd (ntCentre2.fold y)
    (ntKEta C x y))) (fun y v hv => (congrArg (fun K : E2 →L[ℝ] E2 => K v)
      (Ring.mul_inverse_cancel _ (H.unit y))).symm.trans ((congrArg (C.L.transport jStd
        (ntCentre2.fold y) (ntKEta C x y)) hv).trans (map_zero _))) h3

/-- The chain, over `a = 0`. -/
theorem p1kf_van_C0 (C : NTChart chain3 ntCentre3) {x : (ntEuSc C) 0}
    (H : NTZeroHypO C ntNodeDiscs_centre3 x) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
    (A : P1hdTw chain3.X) (rd : L → (ntFib C) 0) (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hsec : rd g₀ = ntN C ntNodeDiscs_centre3 x)
    (hg : rd g = rd g₀ + p1hzOp A C h1 x) :
    P1kfVan (p1hzReal0 C H h1 hL A (J := J) rd hinj hr0 hrJ hsec hg).toP1Bz10At := fun h hi => by
  have h2 := h.2
  have e0 : (rd 0).1 = 0 := by rw [hr0]; rfl
  change IsFormRep _ (rd 0).1 at h2
  rw [e0] at h2
  refine p1kf_not_inj (T := chain3) (C := C) h2 ?_
  have h3 := p1kf_inj_comp (R := fun y => p1htDi A.c (ntExp ntCentre3 C.L (ntKEta C x)) y)
    (fun y v hv => p1kf_Di_inj _ _ y v hv) hi
  exact p1kf_inj_comp (R := fun y => Ring.inverse (C.L.transport jStd (ntCentre3.fold y)
    (ntKEta C x y))) (fun y v hv => (congrArg (fun K : E2 →L[ℝ] E2 => K v)
      (Ring.mul_inverse_cancel _ (H.unit y))).symm.trans ((congrArg (C.L.transport jStd
        (ntCentre3.fold y) (ntKEta C x y)) hv).trans (map_zero _))) h3

/-- Two spheres, over `a ≠ 0`. -/
theorem p1kf_van_realSa (C : NTChart sphTree2 ntCentre2) {a : ℂ} (ha : a ∈ t4kΛ)
    (η : Section E2 twoSpheres) (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    (rd : L → (ntFib C) 0) (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hfix : ∀ v, p1b3Rho C (fun _ => a) 0 (rd v) = rd v)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (hmd : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    (hsec : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1bvF ha η (p1bu1_hU η) : Form E2 sphTree2.X) (rd g₀).1)
    (A : P1hdTw twoSpheres) {s₁ : ℝ} {x : (ntEuSc C) 0}
    (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (η : Section E2 sphTree2.X) x.1)
    (hA : P1hfFlat A (p1hfRho s₁)) (hR : s₁ + 1 ≤ glLength a / 2)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    P1kfVan (p1htRealSa C ha η h1 hs (J := J) rd hinj hr0 hfix hrJ hmd hsec A hx hA hR
      hg).toP1Bz10At := fun h hi => by
  have h2 := h.2
  have e0 : (rd 0).1 = 0 := by rw [hr0]; rfl
  change IsFormRep _ (rd 0).1 at h2
  rw [e0] at h2
  refine p1kf_not_inj (T := sphTree2) (C := C) h2 ?_
  have h3 := p1kf_inj_comp (R := fun y : S2 => p1htDi (X := sphere3) (p1htCc A a)
    (p1bz12U a η p1bxId) y) (fun y v hv => p1kf_Di_inj (X := sphere3) _ _ y v hv) hi
  exact p1hz_inj_B ha (p1bu1TrN ha η (p1bu1_hU η)) (p1kf_inj_Pl (a := a) η h3)

/-- The chain, over `a ≠ 0`, for the three types of gluings. -/
theorem p1kf_van_C {C : NTChart chain3 ntCentre3} {a : Fin chain3.k → ℂ} {m : ℕ}
    {X : NodalSurface m} {G : X.S → S2} (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    (hh : ∀ j, ‖a j‖ < 1 / 2) (rd : L → (ntFib C) 0) (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hfix : ∀ v, p1b3Rho C a 0 (rd v) = rd v) (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (Q : P1byGl C a X G (rd g₀)) (E : P1hzGl Q) {A : P1hdTw chain3.X} {s₁ : ℝ}
    (hA : P1hhFlat A (p1hfRho s₁)) (hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2)
    {η : Section E2 chain3.X} {x : (ntEuSc C) 0}
    (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (B : P1hdTw X) (hu : ∀ y ∉ X.nodalPts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y)
    (hZ : Q.H (p1hzS A η) = fun y => p1htZ X B.c y (G y))
    (hg : rd g = rd g₀ + p1hzOp A C h1 x) :
    P1kfVan (p1hzReal h1 hs hh (J := J) rd hinj hr0 hfix hrJ Q E hA hR hx B hu hZ
      hg).toP1Bz10At := fun h hi => by
  have h2 := h.2
  rw [p1hz_Di_id, hr0] at h2
  exact p1kf_not_inj (T := chain3) (C := C) h2 (E.inj _ (p1kf_inj_comp
    (R := fun y => p1htDi B.c G y) (fun y v hv => p1kf_Di_inj _ _ y v hv) hi))

end Tree

/-! ## 3. The charts of type `N` -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D)

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D

lemma p1kf_N_van0 (x : OO) (ha0 : x.1.1 = 0) : P1kfVan (p1htAtZero F hO x ha0).toP1Bz10At :=
  P1kfVan.objEq (P := p1htAtObj0 F hO x ha0) (P1kfVan.mapEq (P := p1htAtTree F hO x ha0)
    (p1kf_van_real0 F.C (p1ht_hyp F x) F.hL D.A (L := P1htL F x) (g₀ := p1htg₀ F x)
      (g := p1htg F hO x) (J := p1htJ F x) (fun v => v.1.down)
      (fun _ _ h => Subtype.ext (ULift.ext _ _ h)) rfl (fun _ => rfl) (p1htG₀_zero F x ha0) rfl) (p1ht_map0 F x))
      (p1hfObj_of_zero hO x ha0).symm

lemma p1kf_N_vanSph (x : OO) (ha0 : x.1.1 ≠ 0) (hfl : P1hfFlat D.A (p1hfRho D.s₁))
    (hR : D.s₁ + 1 ≤ glLength x.1.1 / 2) :
    P1kfVan (p1htAtSph F hO x ha0 hfl hR).toP1Bz10At := by
  unfold p1htAtSph
  exact p1kf_van_realSa F.C (p1ht_a_mem x ha0) (p1NEta hA δ h0 hmono hD x.1.2) F.hs0
    (p1ht_a_lt F x) (g₀ := p1htg₀ F x) (p1htRd F x) (p1htRd_inj F x) rfl (p1htRd_fix F x)
    (fun _ => rfl) (p1ht_mdiff F x ha0) (p1ht_isFormRep F x ha0) D.A (p1ht_isRep F x) hfl hR
    (p1htRd_g F hO x)

omit F in
lemma P1kfVan.toSa {L : Type 1} [Zero L] {g₀ : L} {J : L → L} (x : OO) (ha0 : x.1.1 ≠ 0)
    {P : P1htReal L g₀ J sphere3 (p1hfMapSa D.A stdCutoff x.1.1
      (p1NEta hA δ h0 hmono hD x.1.2))}
    (h : P1kfVan P.toP1Bz10At) : P1kfVan (p1htToSa hO x ha0 P).toP1Bz10At := h

lemma p1kf_N_vanSa (x : OO) (ha0 : x.1.1 ≠ 0) : P1kfVan (p1htAtNe F hO x ha0).toP1Bz10At :=
  P1kfVan.objEq (P := p1htAtObjSa F hO x ha0) (P1kfVan.toSa hO x ha0
    (P := p1htAtMap F hO x ha0) (P1kfVan.mapEq (X := sphere3)
      (P := p1htAtSph F hO x ha0 (p1ht_thin hO x ha0).1 (p1ht_thin hO x ha0).2)
      (p1kf_N_vanSph F hO x ha0 _ _) (p1ht_mapSa x ha0))) (p1hfObj_of_ne hO x ha0).symm

theorem p1kf_N_van (x : OO) : P1kfVan (p1htAt F hO x).toP1Bz10At := by
  unfold p1htAt
  split_ifs with ha0
  · exact p1kf_N_van0 F hO x ha0
  · exact p1kf_N_vanSa F hO x ha0

/-- **On the charts of type `N` the section vanishes only at solutions.** -/
theorem p1kf_N_zero (x : OO) (h : p1htg F hO x = 0) : (p1hfObj hO x).dbar jStd = 0 :=
  (p1kf_N_van F hO x).dbar h

end N

/-! ## 4. The charts of type `T` -/

section T

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "OT" => p1hgO C isCutoff_stdCutoff D

lemma p1kf_T_van0 (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) : P1kfVan (p1hyAt0 F h x ha0) :=
  p1kf_van_real0 C (p1hy_hyp F x).1 F.hL D.A (g₀ := p1hyg₀ F x) (g := p1hyg F h x)
    (J := p1hyJ C x.1.1) (fun v => v.1.down) (p1hy_rd_inj _) rfl (fun _ => rfl)
    (p1hyg₀_zero F x ha0) rfl

lemma p1kf_T_vanSa (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) : P1kfVan (p1hyAtSa F h x ha0) :=
  have hm := p1hy_mem_O x.2
  have ha : x.1.1.2 p1nbJ ∈ t4kΛ := ⟨ha0, p1hy_half x⟩
  p1kf_van_realSa C ha (ntKEta C x.1.2) F.hs0 ((norm_le_pi_norm _ p1nbJ).trans_lt hm.1)
    (g₀ := p1hyg₀ F x) (g := p1hyg F h x) (J := p1hyJ C x.1.1)
    (fun v => v.1.down) (p1hy_rd_inj _) rfl (p1hy_fix x) (fun _ => rfl) (p1hy_mdiff F x ha0)
    (p1bvF_isFormRep F.hL F.hs0 (p1hy_capBall F) (p1hy_pp F x) hm.1 hm.2.1 (p1hy_hyp F x).1 ha)
    D.A (s₁ := D.s₁) (ntKEta_spec C x.1.2).2.2.1 (p1hy_flat h) (p1hy_thin h x ha0) rfl

theorem p1kf_T_van (x : OT) : P1kfVan (p1hyAt F hle hE h x) := by
  unfold p1hyAt
  split_ifs with ha0
  · exact ((((p1kf_T_van0 F h x ha0).two.map (p1hy_map0 F hle x.1.2)).set
      (X := twoSpheres) (p1TripMarked D.l (p1hgParC hle hE x).κ)
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal).forget p1TripLab).eq
        (p1hgObj_of_zero h (p1hgParC hle hE x) ha0)
  · exact ((((p1kf_T_vanSa F h x ha0).map (p1hy_mapSa hle x.1.2 ⟨ha0, p1hy_half x⟩)).set
      (X := sphere3) _ (nodeSaMarkM_injective ha0 (p1hy_half x)
        (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj)
      (fun _ _ hp => absurd hp (notMem_empty _))).forget p1TripLab).eq
        (p1hgObj_of_ne h (p1hgParC hle hE x) ha0)

/-- **On the charts of type `T` the section vanishes only at solutions.** -/
theorem p1kf_T_zero (x : OT) (hx : p1hyg F h x = 0) : (p1hyOb hle hE h x).dbar jStd = 0 :=
  (p1kf_T_van F hle hE h x).dbar hx

end T

/-! ## 5. The charts of type `C` -/

section C

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)

local notation "OC" => p1hhO C isCutoff_stdCutoff D

lemma P1kfVan.on00 {L : Type 1} [Zero L] {g : L} {J : L → L}
    (x : p1hhO C isCutoff_stdCutoff D)
    {P : P1htReal L g J chain3.X (D.A.act (p1hhU C x.1.2))}
    (h' : P1kfVan P.toP1Bz10At) : P1kfVan (p1hzOn00 h x P).toP1Bz10At := h'

lemma P1kfVan.on10 {L : Type 1} [Zero L] {g : L} {J : L → L}
    (x : p1hhO C isCutoff_stdCutoff D)
    (h₁ : x.1.1.1 ≠ 0)
    {P : P1htReal L g J twoSpheres (p1hhMap10 D.A stdCutoff x.1.1.1 (p1hhU C x.1.2))}
    (h' : P1kfVan P.toP1Bz10At) : P1kfVan (p1hzOn10 h x h₁ P).toP1Bz10At := h'

lemma P1kfVan.on01 {L : Type 1} [Zero L] {g : L} {J : L → L}
    (x : p1hhO C isCutoff_stdCutoff D)
    (h₂ : x.1.1.2 ≠ 0)
    {P : P1htReal L g J twoSpheres (p1hhMap01 D.A stdCutoff x.1.1.2 (p1hhU C x.1.2))}
    (h' : P1kfVan P.toP1Bz10At) : P1kfVan (p1hzOn01 h x h₂ P).toP1Bz10At := h'

lemma P1kfVan.on11 {L : Type 1} [Zero L] {g : L} {J : L → L}
    (x : p1hhO C isCutoff_stdCutoff D)
    (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0)
    {P : P1htReal L g J sphere3 (p1hhMap11 D.A stdCutoff x.1.1.1 x.1.1.2 (p1hhU C x.1.2))}
    (h' : P1kfVan P.toP1Bz10At) : P1kfVan (p1hzOn11 h x h₁ h₂ P).toP1Bz10At := h'

lemma p1kf_C_vanR00 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) :
    P1kfVan (p1hzR00 F h x h₁ h₂).toP1Bz10At := by
  unfold p1hzR00
  exact p1kf_van_C0 C (p1hz_reg F x).1 F.h1 F.hL D.A
      (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) (p1hzRd x) (p1hzRd_inj x) rfl
      (fun _ => rfl) (p1hzRd_zero F x h₁ h₂) (p1hzRd_g F h x)

lemma p1kf_C_van00 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) :
    P1kfVan (p1hzAt00 F h x h₁ h₂).toP1Bz10At :=
  P1kfVan.hzObj (P := p1hzOn00 h x (p1hzMap (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂)))
    (P1kfVan.on00 h x (P := p1hzMap (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂))
      (P1kfVan.hzMap (P := p1hzR00 F h x h₁ h₂) (p1kf_C_vanR00 F h x h₁ h₂)
        (p1hz_map00 F x))) (p1hhObj5_of_00 h x h₁ h₂)

lemma p1kf_C_vanR10 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) :
    P1kfVan (p1hzR10 F h x h₁ h₂).toP1Bz10At := by
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  unfold p1hzR10
  exact p1kf_van_C (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) F.h1
      hd.2.1 (p1hz_half x) (p1hzRd x) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl)
      (p1byA10 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hzA10 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x)
      (p1hhT10 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))) (p1hz_mdiff10 F h x h₁)
      (p1hz_H10 _ _ (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))) (p1hzRd_g F h x)

lemma p1kf_C_van10 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) :
    P1kfVan (p1hzAt10 F h x h₁ h₂).toP1Bz10At :=
  P1kfVan.hzObj (P := p1hzOn10 h x h₁ (p1hzMap (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂)))
    (P1kfVan.on10 h x h₁ (P := p1hzMap (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂))
      (P1kfVan.hzMap (P := p1hzR10 F h x h₁ h₂) (p1kf_C_vanR10 F h x h₁ h₂)
        (p1hz_map10 F x))) (p1hhObj5_of_10 h x h₁ h₂)

lemma p1kf_C_vanR01 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) :
    P1kfVan (p1hzR01 F h x h₁ h₂).toP1Bz10At := by
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  unfold p1hzR01
  exact p1kf_van_C (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) F.h1
      hd.2.1 (p1hz_half x) (p1hzRd x) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl)
      (p1byA01 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hzA01 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x)
      (p1hhT01 (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hz_mdiff01 F h x h₂)
      (p1hz_H01 _ _ (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hzRd_g F h x)

lemma p1kf_C_van01 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) :
    P1kfVan (p1hzAt01 F h x h₁ h₂).toP1Bz10At :=
  P1kfVan.hzObj (P := p1hzOn01 h x h₂ (p1hzMap (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂)))
    (P1kfVan.on01 h x h₂ (P := p1hzMap (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂))
      (P1kfVan.hzMap (P := p1hzR01 F h x h₁ h₂) (p1kf_C_vanR01 F h x h₁ h₂)
        (p1hz_map01 F x))) (p1hhObj5_of_01 h x h₁ h₂)

lemma p1kf_C_vanR11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    P1kfVan (p1hzR11 F h x h₁ h₂).toP1Bz10At := by
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  unfold p1hzR11
  exact p1kf_van_C (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) F.h1
      hd.2.1 (p1hz_half x) (p1hzRd x) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl)
      (p1byA11 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hzA11 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x)
      (p1hzT11 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x)) (p1hz_c_le h h₁ (p1hh_lt₁ x))
        (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hz_mdiff11 F h x h₁ h₂)
      (p1hz_H11' (p1by_unit F.hL hr.1) (a₁ := x.1.1.1) (a₂ := x.1.1.2) ⟨h₁, p1hh_half₁ x⟩
        ⟨h₂, p1hh_half₂ x⟩ (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x)) (p1hz_exp h h₂ (p1hh_lt₂ x))
        (p1hz_c_le h h₁ (p1hh_lt₁ x)) _ rfl) (p1hzRd_g F h x)

lemma p1kf_C_van11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    P1kfVan (p1hzAt11 F h x h₁ h₂).toP1Bz10At :=
  P1kfVan.hzObj (P := p1hzOn11 h x h₁ h₂ (p1hzMap (p1hz_map11 F x) (p1hzR11 F h x h₁ h₂)))
    (P1kfVan.on11 h x h₁ h₂ (P := p1hzMap (p1hz_map11 F x) (p1hzR11 F h x h₁ h₂))
      (P1kfVan.hzMap (X := sphere3) (P := p1hzR11 F h x h₁ h₂) (p1kf_C_vanR11 F h x h₁ h₂)
        (p1hz_map11 F x))) (p1hhObj5_of_11 h x h₁ h₂)

theorem p1kf_C_van (x : OC) : P1kfVan (p1hzAt F h x).toP1Bz10At := by
  have h5 : P1kfVan (p1hzAt5 F h x).toP1Bz10At := by
    unfold p1hzAt5
    split_ifs with h₁ h₂ h₂
    · exact p1kf_C_van00 F h x h₁ h₂
    · exact p1kf_C_van01 F h x h₁ h₂
    · exact p1kf_C_van10 F h x h₁ h₂
    · exact p1kf_C_van11 F h x h₁ h₂
  exact h5

/-- **On the charts of type `C` the section vanishes only at solutions.** -/
theorem p1kf_C_zero (x : OC) (hx : p1hzg F h x = 0) : (p1hhObj h x).dbar jStd = 0 :=
  (p1kf_C_van F h x).dbar hx

end C

end GWMemoir
