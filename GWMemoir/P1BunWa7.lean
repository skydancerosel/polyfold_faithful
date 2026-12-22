import GWMemoir.P1BunWa6
import GWMemoir.P1BunX24

/-!
# The forms of a corner chart over `a₂ ≠ 0` in the one-node normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Lemma 3.17 (pp. 72–74). At `((a₁, a₂), ξ)` with `a₂ ≠ 0` the
object of the corner chart is the one-node object of the section `p1bvcEta a₂ η` with the parameter
`a₁`, and the forms on the chain are the splittings at `B ∼ C` of the forms along this section.

* **`p1bwt_B01`**: `B₀₁ h = Up_{a₂}(ν)` with `ν` the form `h` in the frames of `p1bvcEta a₂ η`;
* **`p1bwt_C_out`**, **`p1bwt_C_int`**: a form is represented by the vector `v` of the fibre of
  `C_{s,j}` when it is represented in the one-node normal form by the gluing of `v` at `B ∼ C`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Objects on two spheres -/

section Two

variable {C : NTChart sphTree2 ntCentre2} {n : ℕ} {d : ℝ} {u : twoSpheres.S → S2}
  {z : Fin n → S2 ⊕ S2} {hz : P1NMarkAdm z} {hr : P1NReg0 d u} {har : P1NArea0 u}
  (lab : Fin 3 ↪ Fin n) {hs : ∀ x, ((p1NObjM d u z hz hr har).dom.forgetMarked
    lab).IsUnstableComponent x → 0 < (p1NObjM d u z hz hr har).dom.area omS2
      (p1NObjM d u z hz hr har).u x}
  {w : Fin 3 → ℂ} (h : ∀ i, z (lab i) = Sum.inr (p1ttU (w i)))

include h in
/-- The normal form of the domain. -/
lemma p1bwt_two_iso : ∃ (hz₀ : P1NMarkAdm fun i => (Sum.inr (p1ttU (w i)) : S2 ⊕ S2))
    (N : (p1NDomM _ hz₀).Iso ((p1NObjM d u z hz hr har).forgetMarked lab hs).dom),
      (∀ y : S2 ⊕ S2, N.φ y = y) ∧ ∀ ζ₀ : Form E2 sphTree2.X, N.pullbackForm ζ₀ = ζ₀ := by
  refine ⟨p1tc1_adm (p1tc1_inj_of hz.inj lab h), ⟨Diffeomorph.refl _ _ _, ?_, ?_, ?_⟩,
    fun y => rfl, fun ζ₀ => ?_⟩
  · exact (NodalSurface.Iso.refl (p1NDomM z hz)).holo
  · exact fun i => (h i).symm
  · exact (NodalSurface.Iso.refl (p1NDomM z hz)).nodes
  · exact NodalSurface.Iso.pullbackForm_of_eq_id (NodalSurface.Iso.refl (p1NDomM z hz))
      (fun _ => rfl) ζ₀

variable {c : p1Conf3} {a : ℂ} {η : Section E2 twoSpheres} {α : StableMap omS2 3 3 d}
  {U : (ntFib C) 0} (hu : ∀ y : S2 ⊕ S2, u y = p1Mob c (p1bxPre η y)) (ha : a = 0)

include h hu ha in
theorem p1bwt_out_two (f₀ : ((p1NObjM d u z hz hr har).forgetMarked lab hs).Iso α)
    {ζ : Form E2 α.dom} {ζ₀ : Form E2 sphTree2.X} (e : ζ = f₀.symm.φ.pullbackForm ζ₀)
    (hAt : P1bwtAtZ C c η U ζ₀) : P1bwtOut C c a η w α U ζ := by
  obtain ⟨hz₀, N, hN, hNp⟩ := p1bwt_two_iso (hs := hs) lab h
  refine ⟨fun _ => ⟨hz₀, N.trans f₀.φ, fun y => ?_, ?_⟩, fun h' => absurd ha h'⟩
  · refine (f₀.comm (N.φ y)).trans ?_
    exact (congrArg (fun q => (p1NObjM d u z hz hr har).u q) (hN y)).trans (hu y)
  · have e1 : (N.trans f₀.φ).pullbackForm ζ = ζ₀ := by
      rw [NodalSurface.Iso.pullbackForm_trans, e]
      exact (congrArg N.pullbackForm (pullbackForm_trans_symm f₀ ζ₀)).trans (hNp ζ₀)
    exact (congrArg (P1bwtAtZ C c η U) e1).mpr hAt

include h hu ha in
theorem p1bwt_int_two (f₀ : α.Iso ((p1NObjM d u z hz hr har).forgetMarked lab hs))
    {ζ : Form E2 α.dom} (hI : P1bwtInt C c a η w α U ζ) :
    P1bwtAtZ C c η U (f₀.symm.φ.pullbackForm ζ) := by
  obtain ⟨hz₀, N, hN, hNp⟩ := p1bwt_two_iso (hs := hs) lab h
  have h1 := hI.zero ha hz₀ (N.trans f₀.symm.φ) fun y => by
    refine (f₀.symm.comm (N.φ y)).trans ?_
    exact (congrArg (fun q => (p1NObjM d u z hz hr har).u q) (hN y)).trans (hu y)
  have e1 : (N.trans f₀.symm.φ).pullbackForm ζ = f₀.symm.φ.pullbackForm ζ := by
    rw [NodalSurface.Iso.pullbackForm_trans]; exact hNp _
  exact (congrArg (P1bwtAtZ C c η U) e1).mp h1

end Two

/-! ## 2. The transports along `(id, e₂)` are invertible -/

section Unit

variable {C : NTChart sphTree2 ntCentre2} (hL : C.L = p1NLoc)

include hL in
lemma p1bwt_unit (η : Section E2 twoSpheres) (z : sphTree2.X.S) :
    IsUnit (C.L.transport jStd (ntCentre2.fold z) (η z)) := by
  rw [hL]; exact p1bu1_isUnit_NLoc _ _

include hL in
/-- `ζ = 𝓛 ν` with `ν` represented by `U` gives a represented `ζ`. -/
lemma p1bwt_repZ_of {c : p1Conf3} {η : Section E2 twoSpheres} {U : (ntFib C) 0}
    {ζ ν : Form E2 sphTree2.X} (e : ∀ z, ζ z = (p1bx23LZ C c η z).comp (ν z))
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ν U.1) :
    P1bx23RepZ C c η U ζ := by
  intro Ki _ h2
  have e1 : (fun z => (Ki z).comp (ζ z)) = ν := funext fun z => by
    rw [e z, ← ContinuousLinearMap.comp_assoc, h2 z, ContinuousLinearMap.id_comp]
  exact (congrArg (fun r : Form E2 sphTree2.X => IsFormRep (A := C.ntAtlas) (δ := C.δ)
    (h0 := C.h0) (hmono := C.hmono) r U.1) e1).mpr hr

include hL in
/-- The converse, with anti-linearity. -/
lemma p1bwt_atZ_nu {c : p1Conf3} {η : Section E2 twoSpheres} {U : (ntFib C) 0}
    {ζ : Form E2 sphTree2.X} (h : ∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd
      ((p1MobAut c).φ (C.L.ex ⟨ntCentre2.fold z, η z⟩)) z) :
    ∃ ν : Form E2 sphTree2.X, (∀ z, ζ z = (p1bx23LZ C c η z).comp (ν z)) ∧
      IsAntiOff jStd sphTree2.X ntCentre2.fold ν ∧ (P1bx23RepZ C c η U ζ →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ν U.1) := by
  choose Ki h1 h2 using fun z : sphTree2.X.S =>
    p1bz10_tr (p1MobAut c) C.L (ntCentre2.fold z) (η z) (p1bwt_unit hL η z)
  refine ⟨fun z => (Ki z).comp (ζ z), fun z => ?_, p1bx23_Ki_anti c h h1 h2,
    fun H => H Ki h1 h2⟩
  have := h1 z
  rw [← ContinuousLinearMap.comp_assoc]
  exact ((congrArg (fun L : E2 →L[ℝ] E2 => L.comp (ζ z)) this).trans
    (ContinuousLinearMap.id_comp _)).symm

end Unit

/-! ## 3. The splitting of type `01` -/

section B01

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y)) {a₂ : ℂ} (ha₂ : a₂ ∈ t4kΛ)

/-- `B` of the one-node gluing at `B ∼ C` is the splitting of `K⁻¹ g`. -/
lemma p1bwt_T1_B (g : Form E2 sphere3) :
    (p1byT1 hη ha₂).B g = p1bu1Cut a₂ (p1bu1Mz (p1byT1 hη ha₂).Ki g) := by
  funext x
  rcases x with z | w
  · rw [p1bu1Cut_inl]
    by_cases hc : p1bu1Chi z = 1
    · rw [(p1byT1 hη ha₂).B_inl_of_eq hc]
      have hΓ : (p1byT1 hη ha₂).Γi z = ContinuousLinearMap.id ℝ E2 := by
        change (p1byLi η (NTSph.comp chain3.k 1 (rotS ntFlip z))).comp _ = _
        rw [p1by_Li_ghost (η := η) (v := 1) (by decide)]
        exact ContinuousLinearMap.ext fun w =>
          s2_tcc_inv' _ _ (p1by_src_ghost η (v := 1) (by decide) _) w
      rw [hΓ, ContinuousLinearMap.id_comp]; rfl
    · rw [(p1byT1 hη ha₂).B_inl_of_ne hc]
      have hb : zyB a₂ z = 1 := p1bu1_b_far ha₂ (p1bu1Chi_ht' hc).le
      have hG : p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) z = p1cgW2 (p1byU η) (Sum.inl z) :=
        p1bu1_gl_far isCutoff_stdCutoff ha₂ _ (p1bu1Chi_ht' hc).le
      have hK : (p1byT1 hη ha₂).Ki z = (p1byT1 hη ha₂).Mi z := by
        change tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) z) (pt 2 : S2)
          (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) z) =
            p1byLi η (NTSph.comp chain3.k 1 (rotS ntFlip z))
        rw [hG, p1by_Li_ghost (η := η) (v := 1) (by decide)]; rfl
      rw [hb, P1Bu1Tr.F3_one, one_smul]
      change _ = ((p1byT1 hη ha₂).Ki z).comp (g z)
      rw [hK]
  · exact (p1byT1 hη ha₂).B_inr g w

/-- **The splitting of type `01`** is the splitting at `B ∼ C` of the form in the frames of
`p1bvcEta a₂ η`. -/
theorem p1bwt_B01 {h ν : Form E2 twoSpheres}
    (hl : ∀ z : S2, h (Sum.inl z) = (p1bu1M (p1bvcEta a₂ η) z).comp (ν (Sum.inl z)))
    (hr : ∀ w : S2, h (Sum.inr w) = (p1bxKM (p1bvcEta a₂ η) w).comp (ν (Sum.inr w))) :
    p1byB01 hη ha₂ h = p1bvcUp a₂ ν := by
  have e0 : p1byLic η 0 (p1byL h) = p1byL ν := by
    refine funext fun z : S2 => ?_
    change (p1byLi η (NTSph.comp chain3.k 0 z)).comp (h (Sum.inl z)) = ν (Sum.inl z)
    rw [hl, p1bvc_M, ← ContinuousLinearMap.comp_assoc, p1byLi_Lg hη, ContinuousLinearMap.id_comp]
  have e1 : p1bu1Mz (p1byT1 hη ha₂).Ki (p1byRot (p1byR h)) = p1byRot (p1byR ν) := by
    refine funext fun z : S2 => ContinuousLinearMap.ext fun v => ?_
    set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z v
    change tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) z) (pt 2 : S2)
      (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) z) (h (Sum.inr (gwIso_R z)) v') =
        ν (Sum.inr (gwIso_R z)) v'
    have hp : p1bxPre (p1bvcEta a₂ η) (Sum.inr (gwIso_R z)) =
        p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) z := by
      refine (p1bvc_pre_inr η a₂ (gwIso_R z)).trans ?_
      rw [p1cgGl01_inr, gwIso_R_R]
    have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L (ν (Sum.inr (gwIso_R z)) v'))
      (p1bxKMi_KM (p1bvcEta a₂ η) (gwIso_R z))
    rw [hr, ← hp]
    exact h2
  rw [p1byB01, e0, p1bwt_T1_B, e1]
  rfl

/-- The splitting of type `11` in the one-node normal form. -/
lemma p1bwt_B11_Pl {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (κ : p1Conf3) (ζ : Form E2 sphere3) :
    p1byB11 hη ha₁ ha₂ (p1byDi (X := sphere3) (p1MobAut κ)
      (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ) =
    p1bvcUp a₂ ((p1bu1TrN ha₁ (p1bvcEta a₂ η) (p1bu1_hU _)).B
      (p1bz12Pl (p1bvcEta a₂ η) (p1MobAut κ) a₁ (zwPull (p1bvcR a₁) ζ))) :=
  (p1bvc_B11 hη ha₁ ha₂ (p1bu1_hU _) _).trans
    (congrArg (fun g => p1bvcUp a₂ ((p1bu1TrN ha₁ (p1bvcEta a₂ η) (p1bu1_hU _)).B g))
      (p1bvc_geo_Pl ha₁ ha₂ ζ).symm)

end B01

/-! ## 4. The corner charts -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "repC" => IsFormRep (A := D.CC.ntAtlas) (δ := D.CC.δ) (h0 := D.CC.h0)
  (hmono := D.CC.hmono)
local notation "repT" => IsFormRep (A := D.CT.ntAtlas) (δ := D.CT.δ) (h0 := D.CT.h0)
  (hmono := D.CT.hmono)

variable {s : Fin 3} {j : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}

/-- The object of `C_{s,j}` at `((0, a₂), y)`, `a₂ ≠ 0`, with the stabilization points. -/
abbrev p1bwtOb01 (h2 : x.down.1.1.2 ≠ 0) : StableMap omS2 5 3 (D.CC.δ 0) :=
  p1CObj01 ((D.hRC s j).adm _ (p1co_lt (p1cuPt x.down))) isCutoff_stdCutoff (D.κC s j) h2
    (p1co_half₂ (p1cuPt x.down))

lemma p1bwtOb01_eq (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    p1bz13ObC In h322 s j x = p1bwtOb01 In h322 h2 := p1CObj_of_01 _ _ _ h1 h2

lemma p1bwtOb01_stable (h2 : x.down.1.1.2 ≠ 0) :
    ∀ y, ((p1bwtOb01 In h322 h2).dom.forgetMarked (p1cdLab (p1cdTau s))).IsUnstableComponent y →
      0 < (p1bwtOb01 In h322 h2).dom.area omS2 (p1bwtOb01 In h322 h2).u y :=
  p1CObj01_forget _ _ _ _ _ _

/-- The realisation over `(0, a₂)` on the object `p1bwtOb01`. -/
def p1bwtCP01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1bwtOb01 In h322 h2).dom ((p1MobAut (D.κC s j)).φ ∘
        p1cgGl01 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.2) :=
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  let P := p1byAt CF In h322 s j x (p1byA01 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2)
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

lemma p1bwtCP01_u (h2 : x.down.1.1.2 ≠ 0) :
    (p1bwtOb01 In h322 h2).u = (p1MobAut (D.κC s j)).φ ∘
      p1cgGl01 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.2 :=
  congrArg (fun L => p1CMap01 L (D.κC s j) stdCutoff x.down.1.1.2 (ntKEta D.CC x.down.1.2)) D.hL

lemma p1bwtCP01_eq (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    p1byAt01 CF In h322 hrC s j x h1 h2 = p1bz13Eq (p1bwtOb01_eq In h322 h1 h2)
      (p1bz13Map (p1bwtCP01_u In h322 h2) (p1bwtCP01 CF In h322 hrC h1 h2)) := rfl

/-- The forms of the realisation over `(0, a₂)`. -/
lemma p1bwtCP01_rep (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ∈ t4kΛ)
    (v : (p1bcCB CF In h322 s j).rep.L x) (ζ : Form E2 twoSpheres) :
    (p1bwtCP01 CF In h322 hrC h1 h2.1).Rep v ζ ↔
      (∀ y : twoSpheres.S, ζ y ∈ twoSpheres.antiLinearForms jStd (p1Mob (D.κC s j)
        (p1cgGl01 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.2 y)) y) ∧
      repC (p1byB01 (η := ntKEta D.CC x.down.1.2) (p1bvC_isUnit _) h2
        (p1byDi (X := twoSpheres) (p1MobAut (D.κC s j)) (p1cgGl01 (p1byU (ntKEta D.CC x.down.1.2))
          stdCutoff x.down.1.1.2) ζ)) (v.1.down : (ntFib D.CC) 0).1 := by
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨fun y => (NodalSurface.mem_antiLinearForms _ _).2 fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (h y), hr⟩
  · rintro ⟨h, hr⟩
    exact ⟨fun y => ContinuousLinearMap.ext ((NodalSurface.mem_antiLinearForms _ _).1 (h y)), hr⟩

lemma p1bwtC_rep_01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0)
    {v : (p1bcCB CF In h322 s j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
    (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1byAt01 CF In h322 hrC s j x h1 h2).Rep v ζ := by
  have h0 : ¬ x.down.1.1 = 0 := fun h => h2 (congrArg Prod.snd h)
  have e1 : p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x = p1byCor CF In h322 hrC s j x h0 := dif_neg h0
  rw [e1]
  have e2 : (p1byCor CF In h322 hrC s j x h0).Rep v ζ =
      (if h1 : x.down.1.1.1 = 0 then
        if h2 : x.down.1.1.2 = 0 then absurd (Prod.ext h1 h2) h0
        else p1byAt01 CF In h322 hrC s j x h1 h2
      else if h2 : x.down.1.1.2 = 0 then p1byAt10 CF In h322 hrC s j x h1 h2
        else p1byAt11 CF In h322 hrC s j x h1 h2 :
        P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
          (p1bz13JC CF In h322 s j x) (p1bz13ObC In h322 s j x).dom
            (p1bz13ObC In h322 s j x).u).Rep v ζ := rfl
  rw [e2, dif_pos h1, dif_neg h2]

/-- The marks of the object over `(0, a₂)`. -/
lemma p1bwt_marks01 (τ : Equiv.Perm (Fin 3)) (a₂ : ℂ) (i : Fin 3) :
    (p1cdZ01 (nodeSa_c a₂) (p1cdLab τ i) : S2 ⊕ S2) =
      Sum.inr (p1ttU (p1tcMC τ (nodeSa_c a₂) i)) := by
  have hc := nodeSa_c_ne_zero a₂
  have hI := Complex.I_ne_zero
  rw [p1cdLab_apply, p1tcMC]
  generalize τ i = j
  fin_cases j
  · change Sum.inr (p1cdP _) = (Sum.inr (p1ttU (nodeSa_c a₂)) : S2 ⊕ S2)
    rw [p1ttU_of hc]; rfl
  · change Sum.inr (p1cdQ _) = (Sum.inr (p1ttU (-Complex.I * nodeSa_c a₂)) : S2 ⊕ S2)
    rw [p1ttU_of (mul_ne_zero (neg_ne_zero.2 hI) hc), p1cdQ]
    congr 2
    rw [div_eq_div_iff hc (mul_ne_zero (neg_ne_zero.2 hI) hc)]
    linear_combination -(nodeSa_c a₂) * Complex.I_sq
  · change Sum.inr (pt 0) = (Sum.inr (p1ttU 1) : S2 ⊕ S2)
    rw [p1ttU_one]

/-- The map over `(0, a₂)` is `M_κ ∘ exp(p1bvcEta a₂ η)`. -/
lemma p1bwt_u01 (η : Section E2 chain3.X) (a₂ : ℂ) (y : S2 ⊕ S2) :
    p1cgGl01 (p1byU η) stdCutoff a₂ y = p1bxPre (p1bvcEta a₂ η) y := by
  rcases y with y | y
  · exact (p1bvc_pre_inl η a₂ y).symm
  · exact (p1bvc_pre_inr η a₂ y).symm

/-- `B₀₁ ((dM_κ)⁻¹ ζ) = Up_{a₂}(ν)` for `ζ = 𝓛 ν`. -/
lemma p1bwt_B01_LZ {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y)) {a₂ : ℂ}
    (ha₂ : a₂ ∈ t4kΛ) (hLT : D.CT.L = p1NLoc) {c : p1Conf3} {ζ ν : Form E2 twoSpheres}
    (e : ∀ z : sphTree2.X.S, ζ z = (p1bx23LZ D.CT c (p1bvcEta a₂ η) z).comp (ν z)) :
    p1byB01 hη ha₂ (p1byDi (X := twoSpheres) (p1MobAut c)
      (p1cgGl01 (p1byU η) stdCutoff a₂) ζ) = p1bvcUp a₂ ν := by
  refine p1bwt_B01 hη ha₂ (fun z => ?_) (fun w => ?_)
  · refine ContinuousLinearMap.ext fun v => ?_
    have h1 : ζ (Sum.inl z) v = (p1MobAut c).d (p1bxPre (p1bvcEta a₂ η) (Sum.inl z))
        (p1bu1M (p1bvcEta a₂ η) z (ν (Sum.inl z) v)) :=
      (congrArg (fun L : E2 →L[ℝ] E2 => L v) (e (Sum.inl z))).trans
        (p1bx23_LZ_inl hLT c _ z _)
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ ((p1MobAut c).φ
      (p1cgGl01 (p1byU η) stdCutoff a₂ (Sum.inl z))) (ζ (Sum.inl z) v) = _
    rw [p1bwt_u01, h1]
    exact (p1MobAut c).dψ_d _ _
  · refine ContinuousLinearMap.ext fun v => ?_
    have h1 : ζ (Sum.inr w) v = (p1MobAut c).d (p1bxPre (p1bvcEta a₂ η) (Sum.inr w))
        (p1bxKM (p1bvcEta a₂ η) w (ν (Sum.inr w) v)) :=
      (congrArg (fun L : E2 →L[ℝ] E2 => L v) (e (Sum.inr w))).trans
        (p1bx23_LZ_inr hLT c _ w _)
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ ((p1MobAut c).φ
      (p1cgGl01 (p1byU η) stdCutoff a₂ (Sum.inr w))) (ζ (Sum.inr w) v) = _
    rw [p1bwt_u01, h1]
    exact (p1MobAut c).dψ_d _ _

include CF in
/-- `B h` represents `ρ_a w` when it represents `w`. -/
lemma p1bwt_fix {m : ℕ} {X : NodalSurface m} {G : X.S → S2} {g : (ntFib D.CC) 0}
    (Q : P1byGl D.CC (p1bcCL D.CC 0 x.down.1).1 X G g) {h : Form E2 X} {w : (ntFib D.CC) 0}
    (hw : repC (Q.B h) w.1) :
    repC (Q.B h) (p1b3Rho D.CC (p1bcCL D.CC 0 x.down.1).1 0 w).1 := by
  have h1 := p1by_rho_rep D.CC D.hC1 (p1bw11_data CF In h322 s j x).2.1 (p1by_half In h322 s j x) hw
  have e : Q.B h - p1byTau (p1bcCL D.CC 0 x.down.1).1 (Q.B h) = Q.B h := by
    rw [← Q.BH, Q.HB]
  rwa [e] at h1

/-- The normal form of the domain over `(a₁, a₂)`. -/
lemma p1bwt_iso11 (h1 : x.down.1.1.1 ∈ t4kΛ) (h2 : x.down.1.1.2 ∈ t4kΛ) :
    ∃ (hQ : Injective fun i => p1ng1Inv (nodeSa_c x.down.1.1.1)
        (p1ttU (p1tcMC (p1cdTau s) (nodeSa_c x.down.1.1.2) i)))
      (N : (p1nmSph _ hQ).Iso ((p1bvObC In h322 h1.1 h2.1).forgetMarked (p1cdLab (p1cdTau s))
        (p1bvObC_stable In h322 h1.1 h2.1)).dom),
      (∀ y : S2, N.φ y = (p1byS2 x.down.1.1.1).symm y) ∧
      ∀ ζ₀ : Form E2 sphere3, (N.pullbackForm ζ₀ : Form E2 sphere3) =
        zwPull (p1byS2 x.down.1.1.1).symm ζ₀ := by
  set a₁ := x.down.1.1.1
  set a₂ := x.down.1.1.2
  have hc₁ := nodeSa_c_ne_zero a₁
  have hS : ∀ z : ℂ, (p1byS2 a₁).symm (nodeU_chart.symm z) =
      nodeU_chart.symm ((nodeSa_c a₁)⁻¹ * z) := fun z => by
    have h : p1byS2 a₁ (nodeU_chart.symm ((nodeSa_c a₁)⁻¹ * z)) = nodeU_chart.symm z := by
      rw [sdlJ_scale_chi, mul_inv_cancel_left₀ hc₁]
    rw [← h, (p1byS2 a₁).symm_apply_apply]
  have hm : ∀ i, (p1byS2 a₁).symm (p1ng1Inv (nodeSa_c a₁)
      (p1ttU (p1tcMC (p1cdTau s) (nodeSa_c a₂) i))) =
        p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (p1cdLab (p1cdTau s) i) := fun i => by
    rw [p1tc1_inv_U, hS, inv_mul_cancel_left₀ hc₁, p1cdW, p1cdLab_apply, p1cdV_lab]
    rfl
  have hinj := (p1cdW_injective (p1cdPar_c h1.1 h1.2) (p1cdPar_c h2.1 h2.2)).comp
    (p1cdLab (p1cdTau s)).injective
  have hQ : Injective fun i => p1ng1Inv (nodeSa_c a₁)
      (p1ttU (p1tcMC (p1cdTau s) (nodeSa_c a₂) i)) := fun i j e => hinj (by
    have e' := congrArg (p1byS2 a₁).symm e
    exact (hm i).symm.trans (e'.trans (hm j)))
  let f := p1tdSphIso (hu := hQ) (hv := hinj) (p1byS2 a₁).symm
    (zr_holo_symm (X := sphere3) (N := p1byS2 a₁) (sdlJ_scale_holo _)) hm
  exact ⟨hQ, ⟨f.φ, f.holo, f.marked, f.nodes⟩, fun y => rfl, fun ζ₀ => rfl⟩

variable {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
  (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)

/-- **The forms of `C_{s,j}` over `a₂ ≠ 0`** in the one-node normal form: a form represented by `v`
is represented by the gluing of `v` at `B ∼ C`. -/
theorem p1bwt_C_out (h2 : x.down.1.1.2 ∈ t4kΛ) {v : (p1bcCB CF In h322 s j).rep.L x}
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    (hv : (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ) {U : (ntFib D.CT) 0}
    (hU : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 →
        repT (p1bvcDn x.down.1.1.2 F : Form E2 sphTree2.X) U.1) :
    P1bwtOut D.CT (D.κC s j) x.down.1.1.1 (p1bvcEta x.down.1.1.2 (ntKEta D.CC x.down.1.2))
      (p1tcMC (p1cdTau s) (nodeSa_c x.down.1.1.2)) (p1bz7Ob D (.C s j) x) U ζ := by
  have hrefl : (StableMap.Iso.refl (p1bz7Ob D (.C s j) x)).symm.φ.pullbackForm ζ = ζ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  by_cases h1 : x.down.1.1.1 = 0
  · have hv1 := (p1bwtC_rep_01 CF In h322 hrC h1 h2.1 hrN hrT).1 hv
    rw [p1bwtCP01_eq] at hv1
    obtain ⟨f₀, ζ₀, h, e⟩ := p1bvEq_out (p1bwtOb01_eq In h322 h1 h2.1) (p1bwtCP01_u In h322 h2.1) _
      (p1CObj_forget _ _ _ _) (p1bwtOb01_stable In h322 h2.1) hv1
      (StableMap.Iso.refl (p1bz7Ob D (.C s j) x))
    obtain ⟨hz, hr⟩ := (p1bwtCP01_rep CF In h322 hrC h1 h2 v ζ₀).1 h
    have hz' : ∀ z : sphTree2.X.S, ζ₀ z ∈ sphTree2.X.antiLinearForms jStd
        ((p1MobAut (D.κC s j)).φ (D.CT.L.ex ⟨ntCentre2.fold z,
          p1bvcEta x.down.1.1.2 (ntKEta D.CC x.down.1.2) z⟩)) z := fun z => by
      have hpt := (p1bwt_ex TF.hL (D.κC s j) (p1bvcEta x.down.1.1.2 (ntKEta D.CC x.down.1.2))
        z).trans (congrArg (p1Mob (D.κC s j)) (p1bwt_u01 (ntKEta D.CC x.down.1.2) x.down.1.1.2 z).symm)
      exact (congrArg (fun q : S2 => ζ₀ z ∈ sphTree2.X.antiLinearForms jStd q z) hpt).mpr (hz z)
    obtain ⟨ν, hν, hνa, -⟩ := p1bwt_atZ_nu (U := U) TF.hL hz'
    rw [p1bwt_B01_LZ _ h2 TF.hL hν] at hr
    have h3 := (congrArg (fun F : Form E2 sphTree2.X => repT F U.1) (p1bvc_Dn_Up h2 ν)).mp
      (hU _ (p1bvcUp_anti h2 hνa) hr)
    exact p1bwt_out_two (p1cdLab (p1cdTau s)) (p1bwt_marks01 (p1cdTau s) x.down.1.1.2)
      (fun y => (congrFun (p1bwtCP01_u In h322 h2.1) y).trans
        (congrArg (p1Mob (D.κC s j)) (p1bwt_u01 (ntKEta D.CC x.down.1.2) x.down.1.1.2 y))) h1 f₀
      (hrefl.symm.trans e) ⟨hz', p1bwt_repZ_of TF.hL hν h3⟩
  · have hΛ : x.down.1.1.1 ∈ t4kΛ := ⟨h1, p1co_half₁ (p1cuPt x.down)⟩
    have hv1 := (p1bvC_rep_ne CF In h322 hrC h1 h2.1 hrN hrT).1 hv
    rw [p1bvCP_eq] at hv1
    obtain ⟨f₀, ζ₀, h, e⟩ := p1bvEq_out (p1bvObC_eq In h322 h1 h2.1) (p1bvCP_u In h322 h1 h2.1) _
      (p1CObj_forget _ _ _ _) (p1bvObC_stable In h322 h1 h2.1) hv1
      (StableMap.Iso.refl (p1bz7Ob D (.C s j) x))
    obtain ⟨hz, hr⟩ := (p1bvCP_rep CF In h322 hrC hΛ h2 v ζ₀).1 h
    obtain ⟨hQ, N, hN, hNp⟩ := p1bwt_iso11 In h322 hΛ h2
    have hz' := p1bvc_geo_hz (κ := D.κC s j) hΛ h2 hz
    have hr' := (congrArg (fun F : Form E2 chain3.X => repC F (v.1.down : (ntFib D.CC) 0).1)
      (p1bwt_B11_Pl (p1bvC_isUnit (ntKEta D.CC x.down.1.2)) h2 hΛ (D.κC s j) ζ₀)).mp hr
    have h3 := (congrArg (fun F : Form E2 sphTree2.X => repT F U.1) (p1bvc_Dn_Up h2 _)).mp
      (hU _ (p1bvcUp_anti h2 (p1bx_B_anti hΛ _ _ (p1bx_Pl_anti _ _ hz'))) hr')
    refine ⟨fun h0 => absurd h0 h1, fun _ => ⟨hQ, N.trans f₀.φ, fun y => ?_, ?_⟩⟩
    · refine (f₀.comm (N.φ y)).trans ?_
      refine (congrArg (fun q => (p1bvObC In h322 h1 h2.1).u q) (hN y)).trans ?_
      refine (congrFun (p1bvCP_u In h322 h1 h2.1) _).trans ?_
      refine congrArg (p1Mob (D.κC s j)) ((p1bvc_gl _ hΛ h2 _).symm.trans ?_)
      rw [(p1byS2 x.down.1.1.1).apply_symm_apply]
    · have e1 : ((N.trans f₀.φ).pullbackForm ζ : Form E2 sphere3) =
          zwPull (p1byS2 x.down.1.1.1).symm ζ₀ := by
        refine (NodalSurface.Iso.pullbackForm_trans _ _ _).trans (Eq.trans ?_ (hNp ζ₀))
        refine congrArg N.pullbackForm ?_
        rw [hrefl.symm.trans e]
        exact pullbackForm_trans_symm f₀ ζ₀
      have e2 : zwPull (t4kM x.down.1.1.1).symm (zwPull (p1byS2 x.down.1.1.1).symm ζ₀) =
          zwPull (p1bvcR x.down.1.1.1) ζ₀ := (zwPull_trans _ _ _).symm
      refine (congrArg (P1bwtAtN D.CT (D.κC s j) x.down.1.1.1 _ U)
        ((congrArg (zwPull (t4kM x.down.1.1.1).symm) e1).trans e2)).mpr ⟨hz', fun _ => h3⟩

/-- **The converse**: a form represented in the one-node normal form by `U` is represented by the
vector `ρ_a V'`, `V'` the splitting of `U` at `B ∼ C`. -/
theorem p1bwt_C_int (h2 : x.down.1.1.2 ∈ t4kΛ) {v : (p1bcCB CF In h322 s j).rep.L x}
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom} {U : (ntFib D.CT) 0} {V' : (ntFib D.CC) 0}
    (hU : ∀ ν : Form E2 twoSpheres, IsAntiOff jStd sphTree2.X ntCentre2.fold
      (ν : Form E2 sphTree2.X) → repT (ν : Form E2 sphTree2.X) U.1 →
        repC (p1bvcUp x.down.1.1.2 ν) V'.1)
    (hv : (v.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x.down.1).1 0 V')
    (hI : P1bwtInt D.CT (D.κC s j) x.down.1.1.1 (p1bvcEta x.down.1.1.2 (ntKEta D.CC x.down.1.2))
      (p1tcMC (p1cdTau s) (nodeSa_c x.down.1.1.2)) (p1bz7Ob D (.C s j) x) U ζ) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ := by
  have hd := p1bw11_data CF In h322 s j x
  have hreg := p1by_regC In h322 hrC s j x
  have hrefl : (StableMap.Iso.refl (p1bz7Ob D (.C s j) x)).symm.φ.pullbackForm ζ = ζ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  by_cases h1 : x.down.1.1.1 = 0
  · refine (p1bwtC_rep_01 CF In h322 hrC h1 h2.1 hrN hrT).2 ?_
    rw [p1bwtCP01_eq]
    refine (congrArg _ hrefl).mp (p1bvEq_into (p1bwtOb01_eq In h322 h1 h2.1)
      (p1bwtCP01_u In h322 h2.1) (p1bwtCP01 CF In h322 hrC h1 h2.1) (p1CObj_forget _ _ _ _)
      (p1bwtOb01_stable In h322 h2.1) (fun f₀ => ?_) (StableMap.Iso.refl (p1bz7Ob D (.C s j) x)))
    have hA := p1bwt_int_two (p1cdLab (p1cdTau s)) (p1bwt_marks01 (p1cdTau s) x.down.1.1.2)
      (fun y => (congrFun (p1bwtCP01_u In h322 h2.1) y).trans
        (congrArg (p1Mob (D.κC s j)) (p1bwt_u01 (ntKEta D.CC x.down.1.2) x.down.1.1.2 y))) h1 f₀ hI
    set ζ₀ : Form E2 sphTree2.X := f₀.symm.φ.pullbackForm ζ
    obtain ⟨ν, hν, hνa, hνr⟩ := p1bwt_atZ_nu TF.hL hA.1
    refine (p1bwtCP01_rep CF In h322 hrC h1 h2 v ζ₀).2 ⟨fun z => ?_, ?_⟩
    · have hpt := (p1bwt_ex TF.hL (D.κC s j) (p1bvcEta x.down.1.1.2 (ntKEta D.CC x.down.1.2))
        z).trans (congrArg (p1Mob (D.κC s j)) (p1bwt_u01 (ntKEta D.CC x.down.1.2) x.down.1.1.2 z).symm)
      exact (congrArg (fun q : S2 => ζ₀ z ∈ sphTree2.X.antiLinearForms jStd q z) hpt).mp (hA.1 z)
    · have h3 := hU ν hνa (hνr hA.2)
      rw [← p1bwt_B01_LZ (p1bvC_isUnit _) h2 TF.hL hν] at h3
      rw [hv]
      exact p1bwt_fix CF In h322 (p1byA01 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hreg.1
        (p1by_half In h322 s j x) hreg.2 h1 h2.1) h3
  · have hΛ : x.down.1.1.1 ∈ t4kΛ := ⟨h1, p1co_half₁ (p1cuPt x.down)⟩
    refine (p1bvC_rep_ne CF In h322 hrC h1 h2.1 hrN hrT).2 ?_
    rw [p1bvCP_eq]
    refine (congrArg _ hrefl).mp (p1bvEq_into (p1bvObC_eq In h322 h1 h2.1)
      (p1bvCP_u In h322 h1 h2.1) (p1bvCP CF In h322 hrC h1 h2.1) (p1CObj_forget _ _ _ _)
      (p1bvObC_stable In h322 h1 h2.1) (fun f₀ => ?_) (StableMap.Iso.refl (p1bz7Ob D (.C s j) x)))
    set ζ₀ : Form E2 sphere3 := f₀.symm.φ.pullbackForm ζ with hζ₀
    obtain ⟨hQ, N, hN, hNp⟩ := p1bwt_iso11 In h322 hΛ h2
    have hA := hI.ne h1 hQ (N.trans f₀.symm.φ) fun y => by
      refine (f₀.symm.comm (N.φ y)).trans ?_
      refine (congrArg (fun q => (p1bvObC In h322 h1 h2.1).u q) (hN y)).trans ?_
      refine (congrFun (p1bvCP_u In h322 h1 h2.1) _).trans ?_
      refine congrArg (p1Mob (D.κC s j)) ((p1bvc_gl _ hΛ h2 _).symm.trans ?_)
      rw [(p1byS2 x.down.1.1.1).apply_symm_apply]
    have e1 : ((N.trans f₀.symm.φ).pullbackForm ζ : Form E2 sphere3) =
        zwPull (p1byS2 x.down.1.1.1).symm ζ₀ :=
      (NodalSurface.Iso.pullbackForm_trans _ _ _).trans (hNp ζ₀)
    have e2 : zwPull (t4kM x.down.1.1.1).symm (zwPull (p1byS2 x.down.1.1.1).symm ζ₀) =
        zwPull (p1bvcR x.down.1.1.1) ζ₀ := (zwPull_trans _ _ _).symm
    have hA' := (congrArg (P1bwtAtN D.CT (D.κC s j) x.down.1.1.1 _ U)
      ((congrArg (zwPull (t4kM x.down.1.1.1).symm) e1).trans e2)).mp hA
    refine (p1bvCP_rep CF In h322 hrC hΛ h2 v ζ₀).2 ⟨fun y => ?_, ?_⟩
    · have hol : P1BvgHol (p1bvcR x.down.1.1.1) := p1bvcR_holo _
      have h4 := zy_anti_pull jStd _ (p1bvcR x.down.1.1.1).symm hol.symm
        (hA'.1 ((p1bvcR x.down.1.1.1).symm y))
      rw [p1bu1_pull_symm_pull, p1bvc_geo_u hΛ h2,
        (p1bvcR x.down.1.1.1).apply_symm_apply] at h4
      exact h4
    · have h3 := hU _ (p1bx_B_anti hΛ _ _ (p1bx_Pl_anti _ _ hA'.1)) (hA'.2 hΛ)
      have h3' := (congrArg (fun F : Form E2 chain3.X => repC F V'.1)
        (p1bwt_B11_Pl (p1bvC_isUnit (ntKEta D.CC x.down.1.2)) h2 hΛ (D.κC s j) ζ₀)).mpr h3
      rw [hv]
      exact p1bwt_fix CF In h322 (p1byA11 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hreg.1
        (p1by_half In h322 s j x) hreg.2 h1 h2.1) h3'

end C

end GWMemoir
