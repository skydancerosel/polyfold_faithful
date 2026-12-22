import GWMemoir.P1BunX23
import GWMemoir.P1BunV7
import GWMemoir.P1TTa11

/-!
# The forms of the charts at `D₁₂₃` along isomorphisms of the stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Theorem 1.10
(pp. 14–16) and Lemma 3.17 (pp. 72–74), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1bx24_out0`, `p1bx24_into0`: the forms of the realisation of `T_j` at the points over `a = 0`;
* `p1bx24_out`, `p1bx24_into`: the same over `a ≠ 0`, read on `S²`;
* `p1bx24_Th`: the domain map `D` carries the normalization of the second chart to the one of the
  first, `D ∘ Θ′ = Θ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The normalizations -/

/-- **`D ∘ Θ′ = Θ`** for a domain map with the marked points of the two charts. -/
theorem p1bx24_Th {l l' κ κ' a a' : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l' κ') (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0) (ha' : ‖a'‖ < 1 / 2) {dd : p1Conf3} {C : S2 → S2}
    (hconj : ∀ y, p1Mob dd (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (C y))
    (hC0 : C (nodeU_chart.symm l') = nodeU_chart.symm l) (hC1 : C (-pt 2) = -pt 2)
    (hC2 : C (nodeU_chart.symm (l' * κ')) = nodeU_chart.symm (l * κ)) (y : S2) :
    p1Mob dd (p1tsTh l' a' κ' y) = p1tsTh l a κ y := by
  have hdd : ∀ i, p1Mob dd (p1ttQ a' h' i) = p1ttQ a h i := by
    obtain ⟨a0, a1, a2⟩ := p1ttQ_eq a h
    obtain ⟨b0, b1, b2⟩ := p1ttQ_eq a' h'
    intro i
    fin_cases i
    · change p1Mob dd (p1ttQ a' h' 0) = p1ttQ a h 0
      rw [a0, b0, hconj, hC0]
    · change p1Mob dd (p1ttQ a' h' 1) = p1ttQ a h 1
      rw [a1, b1, hconj, hC1]
    · change p1Mob dd (p1ttQ a' h' 2) = p1ttQ a h 2
      rw [a2, b2, hconj, hC2]
  have hQ : ∀ {l κ a : ℂ} (h : P1TripLam l κ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (i : Fin 3),
      p1Pt (p1tstV a l κ ha0 ha h) i = p1ttQ a h i := fun {l κ a} h ha0 ha i => by
    have hm : nodeSa_mob (nodeSa_c a) (p1ttQ a h i) = (p1TripDomSaF a l κ ha0 ha h).marked i :=
      (nodeSaMfd_mobC_apply (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) _).symm.trans
        ((p1ttNm ha0 ha h).marked i)
    rw [p1Pt_p1tstV, ← hm]
    exact nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) _
  rw [← p1tst_theta_eq ha0 ha h, ← p1tst_theta_eq ha0' ha' h']
  have hu := p1Mob_unique (p1tstV a l κ ha0 ha h)
    (p1MAutComp (p1MobAut (p1tstV a' l' κ' ha0' ha' h')) (p1MobAut dd)) fun i => by
      change p1Mob dd (p1Mob (p1tstV a' l' κ' ha0' ha' h') (pt i)) = _
      rw [p1Mob_eval, hQ, hdd, hQ]
  exact congrFun hu y

/-! ## 2. Realisations on the objects with five marked points over `a = 0` -/

section Cast

variable {L : Type 1} {g₀ : L} {J : L → L} {l κ d : ℝ}

section Obj0

variable {l κ : ℂ} (h : P1TripLam l κ) (d : ℝ) {U : twoSpheres.S → S2} (hr : P1NReg0 d U)
  (har : P1NArea0 U)

/-- A realisation on the nodal sphere as one on the object `p1toObj0`. -/
def p1bx24ObjP (P : P1Bz10At L g₀ J twoSpheres U) :
    P1Bz10At L g₀ J (p1toObj0 h d U hr har).dom (p1toObj0 h d U hr har).u :=
  p1bz13Set (X := twoSpheres) P _ (p1TripMarked_adm_lam h).inj (p1TripMarked_adm_lam h).not_nodal

/-- **Forms on an object equal to `p1toObj0`**, read on the nodal sphere. -/
lemma p1bx24_obj_out {α : StableMap omS2 5 3 d} (hα : α = p1toObj0 h d U hr har)
    {U' : sphTree2.X.S → S2} (hU : U = U') (P : P1Bz10At L g₀ J sphTree2.X U')
    (hs : ∀ x, (α.dom.forgetMarked p1TripLab).IsUnstableComponent x →
      0 < α.dom.area omS2 α.u x)
    (hs₀ : ∀ x, ((p1toObj0 h d U hr har).dom.forgetMarked p1TripLab).IsUnstableComponent x →
      0 < (p1toObj0 h d U hr har).dom.area omS2 (p1toObj0 h d U hr har).u x)
    {β : StableMap omS2 3 3 d} {v : L} {ζ : Form E2 α.dom}
    (hv : (p1bz13Eq hα (p1bx24ObjP h d hr har
      (p1bz13Map (X := twoSpheres) hU (p1bz13Two P)))).Rep v ζ)
    (f : (α.forgetMarked p1TripLab hs).Iso β) :
    ∃ (f₀ : ((p1toObj0 h d U hr har).forgetMarked p1TripLab hs₀).Iso β)
      (ζ₀ : Form E2 sphTree2.X), P.Rep v ζ₀ ∧
      f.symm.φ.pullbackForm (show Form E2 (α.forgetMarked p1TripLab hs).dom from ζ) =
        f₀.symm.φ.pullbackForm (show Form E2
          ((p1toObj0 h d U hr har).forgetMarked p1TripLab hs₀).dom from ζ₀) := by
  subst hα; subst hU; exact ⟨f, ζ, hv, rfl⟩

/-- The same for the isomorphisms with this object as target. -/
lemma p1bx24_obj_into {α : StableMap omS2 5 3 d} (hα : α = p1toObj0 h d U hr har)
    {U' : sphTree2.X.S → S2} (hU : U = U') (P : P1Bz10At L g₀ J sphTree2.X U')
    (hs : ∀ x, (α.dom.forgetMarked p1TripLab).IsUnstableComponent x →
      0 < α.dom.area omS2 α.u x)
    (hs₀ : ∀ x, ((p1toObj0 h d U hr har).dom.forgetMarked p1TripLab).IsUnstableComponent x →
      0 < (p1toObj0 h d U hr har).dom.area omS2 (p1toObj0 h d U hr har).u x)
    {β : StableMap omS2 3 3 d} {v : L} {ζ : Form E2 β.dom}
    (hv : ∀ f₀ : β.Iso ((p1toObj0 h d U hr har).forgetMarked p1TripLab hs₀),
      P.Rep v (f₀.symm.φ.pullbackForm ζ))
    (f : β.Iso (α.forgetMarked p1TripLab hs)) :
    (p1bz13Eq hα (p1bx24ObjP h d hr har
      (p1bz13Map (X := twoSpheres) hU (p1bz13Two P)))).Rep v (f.symm.φ.pullbackForm ζ) := by
  subst hα; subst hU; exact hv f

end Obj0

end Cast

/-! ## 3. The realisation of `T_j` over `a = 0` -/

section T0

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) {j : Fin nT}
  (hrT : D.rT j ≤ p1bwTRad TF) (x : (p1gbΨ D In h322 (.T j)).O)

/-- **The forms over `a = 0`.** -/
lemma p1bx24_rep0 (ha0 : x.down.1.1.2 p1nbJ = 0) (v : (p1bcTB TF In h322 j).rep.L x)
    (ζ : Form E2 sphTree2.X) :
    (p1bz13T0 TF In h322 j hrT x ha0).Rep v ζ ↔
      (∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd ((p1MobAut (D.cT j)).φ
        (D.CT.L.ex ⟨ntCentre2.fold z, ntKEta D.CT x.down.1.2 z⟩)) z) ∧
      P1bx23RepZ D.CT (D.cT j) (ntKEta D.CT x.down.1.2) v.1.down ζ := by
  have Hu := (p1bzRad_spec D.CT TF.hL p1bwT_hs0
    ((p1bwT_mem In h322 j x).2.2.trans_le hrT)).1.unit
  have hK := fun z : sphTree2.X.S => Classical.choose_spec
    (p1bz10_tr (p1MobAut (D.cT j)) D.CT.L (ntCentre2.fold z) (ntKEta D.CT x.down.1.2 z) (Hu z))
  refine and_congr Iff.rfl ⟨fun h Ki h1 h2 => ?_, fun h => ?_⟩
  · convert h using 3 with z
    exact p1by_inv_unique (h2 z) (hK z).1
  · exact h _ (fun z => (hK z).1) fun z => (hK z).2

/-- The object of `T_j` at `(λ, 0, η)`. -/
abbrev p1bx24Ob0 : StableMap omS2 5 3 (D.CT.δ 0) :=
  p1toObj0 (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.CT.δ 0)
    (p1NMap0 p1NLoc (D.cT j) (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT) (p1bvTX In h322 j x).1.2))
    ((D.hRT j).zero _ (p1to_lt (p1bvTX In h322 j x))).1
    ((D.hRT j).zero _ (p1to_lt (p1bvTX In h322 j x))).2

variable {x}

lemma p1bx24_ob0 (ha0 : x.down.1.1.2 p1nbJ = 0) : p1bz13ObT In h322 j x = p1bx24Ob0 In h322 x :=
  p1TripObj_of_zero _ _ _ ha0

lemma p1bx24_stable (ha0 : x.down.1.1.2 p1nbJ = 0) :
    ∀ y, ((p1bx24Ob0 In h322 x).dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < (p1bx24Ob0 In h322 x).dom.area omS2 (p1bx24Ob0 In h322 x).u y := by
  rw [← p1bx24_ob0 In h322 ha0]
  exact p1TripObj_forget_stable _ _ _

lemma p1bx24_T_eq (ha0 : x.down.1.1.2 p1nbJ = 0) (v : (p1bcTB TF In h322 j).rep.L x)
    (ζ : Form E2 (p1bz7Ob D (.T j) x).dom) :
    (p1bz13T TF In h322 j hrT x).Rep v ζ ↔ (p1bz13T0' TF In h322 j hrT x ha0).Rep v ζ := by
  rw [p1bz13T, dif_pos ha0]; rfl

/-- The realisation over `a = 0` on the object `p1bx24Ob0`. -/
def p1bx24TP (ha0 : x.down.1.1.2 p1nbJ = 0) :
    P1Bz10At ((p1bcTB TF In h322 j).rep.L x) (p1bcTg TF In h322 j x) (p1bz13JT TF In h322 j x)
      (p1bx24Ob0 In h322 x).dom (p1bx24Ob0 In h322 x).u :=
  p1bx24ObjP _ _ _ _ (p1bz13Map (X := twoSpheres)
    (p1bw_map0 D.CT D.hle TF.hL (D.cT j) x.down.1.2) (p1bz13Two (p1bz13T0 TF In h322 j hrT x ha0)))

lemma p1bx24TP_eq (ha0 : x.down.1.1.2 p1nbJ = 0) : p1bz13T0' TF In h322 j hrT x ha0 =
    p1bz13Eq (p1bx24_ob0 In h322 ha0) (p1bx24TP TF In h322 hrT ha0) := rfl

/-- **The forms of `T_j` over `a = 0`** along an isomorphism of the stable maps. -/
theorem p1bx24_out0 (ha0 : x.down.1.1.2 p1nbJ = 0) {β : StableMap omS2 3 3 D.d}
    {v : (p1bcTB TF In h322 j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.T j) x).dom}
    (hv : (p1bz13T TF In h322 j hrT x).Rep v ζ) (f : (p1bz7Ob D (.T j) x).Iso β) :
    ∃ (f₀ : ((p1bx24Ob0 In h322 x).forgetMarked p1TripLab (p1bx24_stable In h322 ha0)).Iso β)
      (ζ₀ : Form E2 sphTree2.X),
      (∀ z, ζ₀ z ∈ sphTree2.X.antiLinearForms jStd ((p1MobAut (D.cT j)).φ
        (D.CT.L.ex ⟨ntCentre2.fold z, ntKEta D.CT x.down.1.2 z⟩)) z) ∧
      P1bx23RepZ D.CT (D.cT j) (ntKEta D.CT x.down.1.2) v.1.down ζ₀ ∧
      f.symm.φ.pullbackForm ζ = f₀.symm.φ.pullbackForm (show Form E2
        ((p1bx24Ob0 In h322 x).forgetMarked p1TripLab (p1bx24_stable In h322 ha0)).dom
          from ζ₀) := by
  have h1 := (p1bx24_T_eq TF In h322 hrT ha0 v ζ).1 hv
  rw [p1bx24TP_eq] at h1
  obtain ⟨f₀, ζ₀, h, e⟩ := p1bx24_obj_out _ _ _ _ (p1bx24_ob0 In h322 ha0)
    (p1bw_map0 D.CT D.hle TF.hL (D.cT j) x.down.1.2) (p1bz13T0 TF In h322 j hrT x ha0)
    (p1TripObj_forget_stable _ _ _) (p1bx24_stable In h322 ha0) h1 f
  have h' := (p1bx24_rep0 TF In h322 hrT x ha0 v ζ₀).1 h
  exact ⟨f₀, ζ₀, h'.1, h'.2, e⟩

/-- **The converse.** -/
theorem p1bx24_into0 (ha0 : x.down.1.1.2 p1nbJ = 0) {β : StableMap omS2 3 3 D.d}
    {v : (p1bcTB TF In h322 j).rep.L x} {ζ : Form E2 β.dom}
    (hv : ∀ (f₀ : β.Iso ((p1bx24Ob0 In h322 x).forgetMarked p1TripLab (p1bx24_stable In h322 ha0)))
      (ζ₀ : Form E2 sphTree2.X), ζ₀ = f₀.symm.φ.pullbackForm ζ →
      (∀ z, ζ₀ z ∈ sphTree2.X.antiLinearForms jStd ((p1MobAut (D.cT j)).φ
        (D.CT.L.ex ⟨ntCentre2.fold z, ntKEta D.CT x.down.1.2 z⟩)) z) ∧
      P1bx23RepZ D.CT (D.cT j) (ntKEta D.CT x.down.1.2) v.1.down ζ₀)
    (f : β.Iso (p1bz7Ob D (.T j) x)) :
    (p1bz13T TF In h322 j hrT x).Rep v (f.symm.φ.pullbackForm ζ) := by
  refine (p1bx24_T_eq TF In h322 hrT ha0 v _).2 ?_
  rw [p1bx24TP_eq]
  exact p1bx24_obj_into _ _ _ _ (p1bx24_ob0 In h322 ha0)
    (p1bw_map0 D.CT D.hle TF.hL (D.cT j) x.down.1.2) (p1bz13T0 TF In h322 j hrT x ha0)
    (p1TripObj_forget_stable _ _ _) (p1bx24_stable In h322 ha0)
    (fun f₀ => (p1bx24_rep0 TF In h322 hrT x ha0 v _).2 (hv f₀ _ rfl)) f

end T0

/-! ## 4. The realisation of `T_j` over `a ≠ 0` -/

section Tne

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) {j : Fin nT}
  (hrT : D.rT j ≤ p1bwTRad TF) {x : (p1gbΨ D In h322 (.T j)).O}

/-- The map `M_a ∘ Θ` of the point `x`. -/
abbrev p1bx24Mh (x : (p1gbΨ D In h322 (.T j)).O) : S2D :=
  p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x)

/-- `ζ` on `S²` is represented by the fibre vector `v` over `a ≠ 0`. -/
def P1bx24Rn (ha : p1bvTa In h322 j x ∈ t4kΛ) (w : (ntFib D.CT) 0) (ζ : Form E2 sphere3) : Prop :=
  (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bvTU In h322 j x y) y) ∧
    IsFormRep (A := D.CT.ntAtlas) (δ := D.CT.δ) (h0 := D.CT.h0) (hmono := D.CT.hmono)
      ((p1bu1TrN ha (ntKEta D.CT x.down.1.2) (p1bu1_hU _)).B
        (p1bz12Pl (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j)) (p1bvTa In h322 j x) ζ) :
          Form E2 sphTree2.X) w.1

/-- The stable map read on `S²`. -/
lemma p1bx24_u (ha0 : p1bvTa In h322 j x ≠ 0) (φ : (p1bz7Ob D (.T j) x).dom.Iso sphere3) (y : S2) :
    (p1bz7Ob D (.T j) x).u (φ.symm.φ y) = p1bvTU In h322 j x (p1bx24Mh In h322 x y) := by
  obtain ⟨φ₀, h⟩ := p1bvg_forget_u (p1bvObT_eq In h322 ha0) φ
  exact (h y).trans ((congrArg _ (p1bvg_iso_T In h322 ha0 φ₀ y)).trans
    (congrFun (p1bz13T_u In h322 j x (p1bvg_mem_T In h322 ha0)) _))

/-- **The forms of `T_j` over `a ≠ 0`** read on `S²`. -/
theorem p1bx24_out (ha0 : p1bvTa In h322 j x ≠ 0) (φ : (p1bz7Ob D (.T j) x).dom.Iso sphere3)
    {v : (p1bcTB TF In h322 j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.T j) x).dom}
    (hv : (p1bz13T TF In h322 j hrT x).Rep v ζ) :
    ∃ ζ₀ : Form E2 sphere3, P1bx24Rn In h322 (p1bvg_mem_T In h322 ha0) v.1.down ζ₀ ∧
      (φ.symm.pullbackForm ζ : Form E2 sphere3) = zwPull (p1bx24Mh In h322 x) ζ₀ := by
  have ha := p1bvg_mem_T In h322 ha0
  have h1 := (p1bvT_rep_ne TF In h322 hrT ha0 v ζ).1 hv
  rw [p1bvTP_eq] at h1
  obtain ⟨φ₀, ζ₀, h, e⟩ := p1bvg_obj_out _ ha0 _ _ _ (p1bvObT_eq In h322 ha0)
    (p1bz13T_u In h322 j x ha) _ h1 φ
  have h' := (p1bvTe_rep TF In h322 hrT ha v ζ₀).1 h
  exact ⟨ζ₀, ⟨h'.1, h'.2⟩, e.trans (p1bvg_pull_eq (p1bvg_iso_T In h322 ha0 φ₀) ζ₀)⟩

/-- **The converse.** -/
theorem p1bx24_into (ha0 : p1bvTa In h322 j x ≠ 0) (φ : (p1bz7Ob D (.T j) x).dom.Iso sphere3)
    {v : (p1bcTB TF In h322 j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.T j) x).dom}
    {ζ₀ : Form E2 sphere3} (e₀ : (φ.symm.pullbackForm ζ : Form E2 sphere3) =
      zwPull (p1bx24Mh In h322 x) ζ₀)
    (hv : P1bx24Rn In h322 (p1bvg_mem_T In h322 ha0) v.1.down ζ₀) :
    (p1bz13T TF In h322 j hrT x).Rep v ζ := by
  have ha := p1bvg_mem_T In h322 ha0
  refine (p1bvT_rep_ne TF In h322 hrT ha0 v _).2 ?_
  rw [p1bvTP_eq]
  refine p1bvg_obj_into _ ha0 _ _ _ (p1bvObT_eq In h322 ha0) (p1bz13T_u In h322 j x ha) _ φ
    fun φ₀ ζ₁ e hφ => ?_
  have e' : (φ.symm.pullbackForm ζ : Form E2 sphere3) = zwPull (p1bx24Mh In h322 x) ζ₁ :=
    e.trans (p1bvg_pull_eq (p1bvg_iso_T In h322 ha0 φ₀) ζ₁)
  have h : ζ₁ = ζ₀ := by
    rw [← p1bu1_pull_symm_pull (p1bx24Mh In h322 x) ζ₁, ← e', e₀, p1bu1_pull_symm_pull]
  rw [h]
  exact (p1bvTe_rep TF In h322 hrT ha v _).2 ⟨hv.1, hv.2⟩

end Tne

end GWMemoir
