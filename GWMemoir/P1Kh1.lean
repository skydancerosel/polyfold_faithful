import GWMemoir.P1Hz9
import GWMemoir.P1Ht14
import GWMemoir.P1Ke3

/-!
# The fibres of the bundle over the charts of the types `T` and at smooth centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8) and
Theorem 1.10 (p. 8): the elements of the fibre `W_α` are the `(0,1)`-forms along the map of `α`.

For the types `N` and `C` see `GWMemoir.p1htBd_class` and `GWMemoir.p1hzBd_class`.

* `p1kh_T_zero`, `p1kh_T_ne`, **`p1kh_T_at_class`**: at every point of a chart at a twisted centre
  of the type `T` the relation of `GWMemoir.p1hyAt` is a linear bijection of the fibre onto the
  space of the `(0,1)`-forms of class `(2, δ₀)` along the map of the object;
* **`p1hyBd_class`**: the same for the fibre `K_x` of the bundle `GWMemoir.p1hyBd`;
* **`p1kh_sm_at_class`**, **`p1keSmBd_class`**: the same over a chart at a smooth centre `u`, for
  every radius.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Realisations of the class -/

section Real

variable {L : Type 1} [AddCommGroup L] [Module ℝ L] {g₀ : L} {J : L → L} {δ : ℝ}

/-- **The relation of a realisation is a linear bijection** onto the forms of class `(2, δ)`. -/
def P1khAt (δ : ℝ) {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (P : P1Bz10At L g₀ J X u) : Prop :=
  P1WiAt X u δ P.Rep

lemma P1khAt.map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u' = u)
    {P : P1Bz10At L g₀ J X u} (h : P1khAt δ P) : P1khAt δ (p1bz13Map e P) := p1wi_at_map e P h

lemma P1khAt.eq {m : ℕ} {d : ℝ} {α β : StableMap omS2 m 3 d} (e : α = β)
    {P : P1Bz10At L g₀ J β.dom β.u} (h : P1khAt δ P) : P1khAt δ (p1bz13Eq e P) := p1wi_at_eq e P h

lemma P1khAt.forget {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1khAt δ P) (ι : Fin n ↪ Fin m) : P1khAt δ (p1bz13Forget P ι) :=
  p1wi_at_forget (X := X) ι h

lemma P1khAt.set {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1khAt δ P) (z : Fin n → X.S) (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) :
    P1khAt δ (p1bz13Set P z hz hzn) := p1wi_at_set (X := X) z hz hzn h

lemma P1khAt.two {u : S2 ⊕ S2 → S2} {P : P1Bz10At L g₀ J sphTree2.X u} (h : P1khAt δ P) :
    P1khAt δ (p1bz13Two P) := p1wi_at_two h

end Real

/-! ## 2. The charts of type `T` -/

section T

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "OT" => p1hgO C isCutoff_stdCutoff D
local notation "ΦT" => p1bcTFam C

/-- The reading of the fibre as a linear map. -/
def p1khRdT (q : ℂ × (Fin sphTree2.k → ℂ)) : p1fLU (ΦT) q →ₗ[ℝ] (ntFib C) 0 where
  toFun v := v.1.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma p1khRdT_surj (x : OT) (w : (ntFib C) 0)
    (hw : p1b3Rho C (fun _ => x.1.1.2 p1nbJ) 0 w = w) : ∃ v, p1khRdT (C := C) x.1.1 v = w := by
  refine ⟨⟨ULift.up w, (p1f_mem_LU (ΦT)).2 ?_⟩, rfl⟩
  have hP : (ΦT).P x.1.1 = p1b3Rho C x.1.1.2 :=
    p1bcFam_P ℂ (p1b3Fam C) (ntSpA1_pos C) (p1bc_ntSpA1_lt_ntA0 C) one_pos (p1hy_mem_O x.2).1.le
  have ha : x.1.1.2 = fun _ => x.1.1.2 p1nbJ := funext fun k => by rw [p1nb_fin_eq k]
  rw [hP, ha]; exact hw

include hle hE h in
/-- The untwisted map is regular. -/
lemma p1kh_T_reg0 (x : OT) : P1NReg0 (C.δ 0) (p1NPre p1NLoc (ntKEta C x.1.2)) := by
  have hR := h
  obtain ⟨_, _, _, hR⟩ := hR
  have h1 := (hR.rad.zero (p1hgParC hle hE x).x.1.2 (p1hg_norm_lt (p1hgParC hle hE x))).1
  rw [p1hf_map0_std] at h1
  have e : p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1hgParC hle hE x).x.1.2 =
      ntKEta C x.1.2 := p1bw_kEta C hle x.1.2
  rwa [e] at h1

include hle hE in
/-- The relation over `a = 0`, on the nodal sphere. -/
theorem p1kh_T_R0 (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) :
    P1WiAt sphTree2.X (fun y => p1Mob (D.A.c y) (ntExp ntCentre2 C.L (ntKEta C x.1.2) y)) (C.δ 0)
      (p1hyAt0 F h x ha0).Rep := by
  set η : Section E2 sphTree2.X := ntKEta C x.1.2 with hη
  have H := (p1hy_hyp F x).1
  have hu : p1NPre p1NLoc η = ntExp ntCentre2 C.L η :=
    ((ntbg_exp_two C η).trans (by rw [F.hL])).symm
  have hB : P1WiBase (X := sphTree2.X) (NTSph.comp sphTree2.k) (ntExp ntCentre2 C.L η) :=
    hu ▸ p1wi_base_two C.h0 (p1kh_T_reg0 hle hE h x)
  have hs : Surjective (p1khRdT (C := C) x.1.1) := fun w => p1khRdT_surj x w (by
    rw [ha0]; exact p1b3Rho_zero C w)
  have hJ := NTSph.ntJ_comp sphTree2.k
  have hT : P1WiTrs (X := sphTree2.X) (NTSph.comp sphTree2.k) ntCentre2.fold
      (ntExp ntCentre2 C.L η) fun y => C.L.transport jStd (ntCentre2.fold y) (η y) := by
    have h2 := p1wi_trs_N (p1wi_base_fold (c := ntCentre2)) hB η fun y => by
      change C.L.ex ⟨ntCentre2.fold y, η y⟩ = _; rw [F.hL]
    rw [F.hL] at h2 ⊢; exact h2
  have h2 := p1wi_at_val (h0 := C.h0) (hmono := C.hmono) (p1wiComps_comp sphTree2.k) hJ
    p1wi_base_fold hB (p1wi_atl_tree C) (fun z => Ring.mul_inverse_cancel _ (H.unit z))
    (fun z => Ring.inverse_mul_cancel _ (H.unit z))
    (fun z => C.L.transport_comp_J jStd (ntCentre2.fold z) (η z)) hT
    ((fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono).subtype.comp (p1khRdT (C := C) x.1.1)) fun v =>
      ⟨fun hv => (hs ⟨v, hv⟩).imp fun l hl => congrArg Subtype.val hl,
        fun ⟨l, hl⟩ => hl ▸ (p1khRdT (C := C) x.1.1 l).2⟩
  exact p1ht_at_act (X := sphTree2.X) (p1wiComps_comp sphTree2.k)
    (p1ht_adm0 D.A fun w => NTSph.contMDiff_comp sphTree2.k w) hJ hB C.h0 h2

/-- **The fibre over `(κ, 0, η)`.** -/
theorem p1kh_T_zero (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) :
    P1WiAt (p1hyOb hle hE h x).dom (p1hyOb hle hE h x).u (C.δ 0) (p1hyAt F hle hE h x).Rep := by
  have e : p1hyAt F hle hE h x = p1hyAt0' F hle hE h x ha0 := dif_pos ha0
  rw [e]
  exact P1khAt.eq _ ((((P1khAt.two (P := p1hyAt0 F h x ha0) (p1kh_T_R0 F hle hE h x ha0)).map
    (X := twoSpheres) (p1hy_map0 F hle x.1.2)).set (X := twoSpheres)
      (p1TripMarked D.l (p1hgParC hle hE x).κ)
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal).forget p1TripLab)

include hle hE in
/-- The relation over `a ≠ 0`, on `S²`. -/
theorem p1kh_T_RSa (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) :
    P1WiAt sphere3 (fun y : S2 => p1Mob (p1htCc D.A (x.1.1.2 p1nbJ) y)
      (p1bz12U (x.1.1.2 p1nbJ) (ntKEta C x.1.2) p1bxId y)) (C.δ 0) (p1hyAtSa F h x ha0).Rep := by
  have ha : x.1.1.2 p1nbJ ∈ t4kΛ := ⟨ha0, p1hy_half x⟩
  have hfl := p1hy_flat h
  have hR := p1hy_thin h x ha0
  have hV : P1WiBase (X := sphere3) p1htSc fun y => p1Mob (p1htCc D.A (x.1.1.2 p1nbJ) y)
      (p1bz12U (x.1.1.2 p1nbJ) (ntKEta C x.1.2) p1bxId y) := by
    have h1 := p1wi_base_of_stable C.h0 (α := p1hgObj5Sa h (p1hgParC hle hE x) ha0)
      (c := fun _ : Unit => (id : S2 → S2)) p1wiComps_id fun _ _ => rfl
    have h2 : P1WiBase (X := sphere3) p1htSc (p1hfMapSa D.A stdCutoff (x.1.1.2 p1nbJ)
        (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle x.1.2))) :=
      ⟨h1.cont, h1.reg, h1.node⟩
    rwa [p1hy_mapSa hle x.1.2 ha] at h2
  have hκ : P1htAdm (X := sphere3) p1htSc (p1htCc D.A (x.1.1.2 p1nbJ)) :=
    ⟨fun _ y => p1htCc_smooth hfl hR y, fun y hy => absurd hy (p1ht_sph_nodal y)⟩
  have hU := p1hz_untw (X := sphere3) p1wiComps_id hκ hV
  have h2 := p1ht_at_ne C ha (ntKEta C x.1.2) (p1ht_base_two C.h0 (p1kh_T_reg0 hle hE h x)) hU F.hs0
    ((norm_le_pi_norm _ p1nbJ).trans_lt (p1hy_mem_O x.2).1) (p1khRdT (C := C) x.1.1)
    (p1hy_fix x) (p1khRdT_surj x)
  exact p1ht_at_act p1wiComps_id hκ p1htSc_J hU C.h0 h2

/-- **The fibre over `(κ, a, η)`, `a ≠ 0`.** -/
theorem p1kh_T_ne (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) :
    P1WiAt (p1hyOb hle hE h x).dom (p1hyOb hle hE h x).u (C.δ 0) (p1hyAt F hle hE h x).Rep := by
  have e : p1hyAt F hle hE h x = p1hyAtSa' F hle hE h x ha0 := dif_neg ha0
  rw [e]
  exact P1khAt.eq _ (((P1khAt.map (X := sphere3) (P := p1hyAtSa F h x ha0)
    (p1hy_mapSa hle x.1.2 ⟨ha0, p1hy_half x⟩) (p1kh_T_RSa F hle hE h x ha0)).set _ _ _).forget
      p1TripLab)

/-- **At every point of the chart the fibre is, by `p1hyAt`, the space of the `(0,1)`-forms of
class `(2, δ₀)`** along the map of the object. -/
theorem p1kh_T_at_class (x : OT) :
    P1WiAt (p1hyOb hle hE h x).dom (p1hyOb hle hE h x).u (C.δ 0) (p1hyAt F hle hE h x).Rep := by
  by_cases ha0 : x.1.1.2 p1nbJ = 0
  · exact p1kh_T_zero F hle hE h x ha0
  · exact p1kh_T_ne F hle hE h x ha0

variable (h1 : ∀ j, (ntA2 C).s0 j = 1) {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

local notation "𝒜" => p1hyBd F hle hE h1 h haut hs

/-- **The fibre of the bundle over `x` is the space of the `(0,1)`-forms of class `(2, δ₀)`** along
the map of the object over `x`, for the charts of type `T`. -/
theorem p1hyBd_class (x : (𝒜).toB.O) :
    letI := (𝒜).D.addK x
    letI := (𝒜).D.modK x
    P1WiAt ((𝒜).toB.ob x).dom ((𝒜).toB.ob x).u (C.δ 0) (P1hpRep (𝒜).toB x) := by
  let := (𝒜).D.addK x
  let := (𝒜).D.modK x
  exact P1WiAt.congr (p1ht_bij_equiv (p1kh_T_at_class F hle hE h (ULift.down x))
    ((𝒜).D.fiber x).toLinearEquiv) fun v ζ => (p1keT_rep_iff F hle hE h1 h haut hs x v ζ).symm

end T

/-! ## 3. The charts at smooth centres -/

section Sm

variable (K : P1hsCen) {R : ℝ} {d : ℝ}

/-- **The fibre over `η` in a chart at a smooth centre** is the space of the forms of class `2`
along `ex(u, η)`. -/
theorem p1kh_sm_at_class (hd : 0 ≤ d) (z : K.C.W 0) :
    P1WiAt (p1hsStable K d z).dom (p1hsStable K d z).u d
      fun (w : (p1olbFb K.C) 0) ζ => P1ollMod K.C z w (p1hsStable K d z) ζ := by
  set α := p1hsStable K d z
  set η := p1g20Sec K.C z
  have hC : P1WiComps (fun _ : Unit => (id : S2 → S2)) := p1wiComps_id
  have hJ : ∀ (w : Unit) (y : S2), sphere3.j.J y = jStdMap y := fun _ _ => rfl
  have hB : P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) α.u :=
    p1wi_base_of_stable hd (α := α) hC hJ
  have hB₀ : P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) K.C.u :=
    p1wi_base_smooth K.C.hu.continuous fun _ => K.C.hu
  have hex : ∀ y : S2, α.u y = ncM_localAddition.ex ⟨K.C.u y, η y⟩ := fun y => rfl
  let rd : (p1olbFb K.C) 0 →ₗ[ℝ] (fibreBlocks K.C.A K.C.δ K.C.h0 K.C.hmono) 0 :=
    (fibreSpace jStd K.C.A K.C.δ K.C.h0 K.C.hmono).subtype
  have hrd : ∀ v, v ∈ fibreSpace jStd K.C.A K.C.δ K.C.h0 K.C.hmono ↔ ∃ l, rd l = v := fun v =>
    ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, fun ⟨l, hl⟩ => hl ▸ l.2⟩
  have h1 := p1wi_at_val (X := sphere3) (h0 := K.C.h0) (hmono := K.C.hmono) hC hJ hB₀ hB
    (p1wi_atl_sm K.C.hA)
    (fun y => Ring.mul_inverse_cancel _ (p1bvg_isUnit_transport (K.C.u y) (η y)))
    (fun y => Ring.inverse_mul_cancel _ (p1bvg_isUnit_transport (K.C.u y) (η y)))
    (fun y => ncM_localAddition.transport_comp_J jStd (K.C.u y) (η y))
    (p1wi_trs_M hB₀ hB η hex) rd hrd
  have hid : ∀ ζ : Form E2 α.dom, (NodalSurface.Iso.refl α.dom).symm.pullbackForm ζ = ζ :=
    fun ζ => NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  refine (p1wi_at_smooth (X := sphere3) rfl d h1).congr fun w ζ => ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨NodalSurface.Iso.refl α.dom, η, (p1g20Sec_spec K.C z).1, (p1g20Sec_spec K.C z).2,
      fun y => rfl, fun y => ?_, ?_⟩
    · exact (congrFun (hid ζ) y).symm ▸ h.1 y
    · exact (hid ζ).symm ▸ h.2
  · obtain ⟨φ, η', hc, hr, he, ha, hw⟩ := h
    obtain rfl : φ = NodalSurface.Iso.refl α.dom := p1wi_iso_sphere (X := α.dom) _ _
    obtain rfl : η' = η := p1olb_rep_eq K.C hc hr (p1g20Sec_spec K.C z).1 (p1g20Sec_spec K.C z).2
    exact ⟨fun y => congrFun (hid ζ) y ▸ ha y, hid ζ ▸ hw⟩

/-- The fibre of the trivial bundle. -/
def p1khTop (F : ScBanach) : (⊤ : Submodule ℝ (cpFF F)) ≃ₗ[ℝ] F 0 where
  toFun v := v.1.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨ULift.up w, Submodule.mem_top⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (hR : 0 < R) {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hsOb K R d ⊆ ⋃ i, Ob i)

local notation "SS" => p1keSmBd (haut := haut) K hR hs

/-- The representation of forms by the vectors of the fibre `K_x`. -/
theorem p1kh_sm_hpRep_iff (x : (SS).toB.O) (v : (SS).toB.p ⁻¹' {x})
    (ξ : Form E2 ((SS).toB.ob x).dom) :
    P1hpRep (SS).toB x v ξ ↔
      P1ollMod K.C (ULift.down x).1 ((SS).D.fiber x v).1.down
        (p1hsStable K d (ULift.down x).1) ξ := by
  obtain ⟨k, rfl⟩ := v
  exact p1hpRep_iff (A := (SS).toB) (p1hsB_good (K := K) (hR := hR) (d := d)) k ξ

/-- **The fibre of the bundle over `x` is the space of the `(0,1)`-forms of class `2`** along the
map of the object over `x`, for the charts at smooth centres. -/
theorem p1keSmBd_class (hd : 0 ≤ d) (x : (SS).toB.O) :
    letI := (SS).D.addK x
    letI := (SS).D.modK x
    P1WiAt ((SS).toB.ob x).dom ((SS).toB.ob x).u d (P1hpRep (SS).toB x) := by
  let := (SS).D.addK x
  let := (SS).D.modK x
  exact P1WiAt.congr (p1ht_bij_equiv (p1kh_sm_at_class K hd (ULift.down x).1)
    (((SS).D.fiber x).toLinearEquiv.trans (p1khTop (p1olbFb K.C)))) fun v ζ =>
      (p1kh_sm_hpRep_iff K hR hs x v ζ).symm

end Sm

end GWMemoir
