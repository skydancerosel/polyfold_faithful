import GWMemoir.P1Ka5

/-!
# The bundle of a twisted chart with one node, near the objects without nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.39 (p. 98).

* `p1ka6_repU`, `p1ka6_repT`: the forms represented by a vector of the fibre over `a ≠ 0`, on the
  sphere, for the chart without twist and for the twisted chart;
* `p1ka6_twN`: the object of the twisted chart and the one of the chart without twist are related
  by `P1kbTw`, with the glued twist;
* `p1ka6_hvU`: the two fibre maps of the chart without twist at one smooth centre;
* **`p1ka6_hvN`**: at every point with `a ≠ 0` the fibres of the twisted chart are, by two
  sc-smooth families of operators, the forms along the map of every smooth centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The forms on the sphere -/

section Rep

variable {L : Type 1} {g₀ : L} {J : L → L}

/-- The forms along a stable map equal to `α₀`. -/
lemma p1ka6_cast {m : ℕ} {d : ℝ} {α α₀ : StableMap omS2 m 3 d} (h : α = α₀)
    (e : P1Bz10At L g₀ J α.dom α.u = P1Bz10At L g₀ J α₀.dom α₀.u)
    (P : P1Bz10At L g₀ J α₀.dom α₀.u) (v : L) {ζ : Form E2 α.dom} {ζ₀ : Form E2 α₀.dom}
    (hz : HEq ζ ζ₀) : (e.mpr P).Rep v ζ ↔ P.Rep v ζ₀ := by
  subst h; cases eq_of_heq hz; rfl

/-- The relation "a vector represents a form" along equal stable maps. -/
lemma p1ka6_objEq [Zero L] {m : ℕ} {d : ℝ} {α α₀ : StableMap omS2 m 3 d}
    (P : P1htReal L g₀ J α₀.dom α₀.u) (h : α₀ = α) (v : L) {ζ : Form E2 α.dom}
    {ζ₀ : Form E2 α₀.dom} (hz : HEq ζ ζ₀) : (P.objEq h).Rep v ζ ↔ P.Rep v ζ₀ := by
  subst h; cases eq_of_heq hz; rfl

end Rep

section RepU

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (s : Fin 3) (j : Fin nN)
  (hrN : D.rN s j ≤ p1bzRadF NF)

/-- **The forms of a chart without twist over `a ≠ 0`**, on the sphere. -/
lemma p1ka6_repU (x : (p1gbΨ D In h322 (.N s j)).O) (ha0 : x.down.1.1 ≠ 0)
    (ha : x.down.1.1 ∈ t4kΛ) (v : (p1gb10B NF In h322 s j).rep.L x)
    {ζ : Form E2 (p1bz7Ob D (.N s j) x).dom} {ζ₀ : Form E2 sphere3} (hz : HEq ζ ζ₀) :
    (p1bz12N NF In h322 s j hrN x).Rep v ζ ↔
      p1kbGl NF.C ha (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) ζ₀ v.1.down := by
  have hob := p1bv_ob_N In h322 s j x ha0
  rw [p1bz12N, dif_neg ha0]
  refine (p1ka6_cast (α₀ := p1bvObN In h322 s j x ha0) hob
    (by rw [p1bv_ob_N In h322 s j x ha0]) _ v (ζ₀ := ζ₀) hz).trans ?_
  exact p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j x ha)
    (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j x ha)) _ v ζ₀

omit NF hrN in
/-- The object of a chart without twist over `a ≠ 0`. -/
lemma p1ka6_obN (x : (p1gbΨ D In h322 (.N s j)).O) (ha0 : x.down.1.1 ≠ 0)
    (ha : ‖x.down.1.1‖ < 1 / 2) :
    ∃ (hr : P1NRegSa x.down.1.1 ha0 ha (p1NMapSa p1NLoc (D.cN s j) stdCutoff x.down.1.1
        (p1bvEtaN In h322 s j x)))
      (har : P1NAreaSa x.down.1.1 ha0 ha (p1NMapSa p1NLoc (D.cN s j) stdCutoff x.down.1.1
        (p1bvEtaN In h322 s j x))),
      p1bz7Ob D (.N s j) x = p1NObjSa s x.down.1.1 ha0 ha D.d (p1NMapSa p1NLoc (D.cN s j) stdCutoff
        x.down.1.1 (p1bvEtaN In h322 s j x)) hr har := by
  rw [p1bv_ob_N In h322 s j x ha0]
  unfold p1bvObN p1NGluObjEta p1NGluObj
  exact ⟨_, _, rfl⟩

end RepU

section RepT

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D)

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "ηη" => p1NEta hA δ h0 hmono hD

/-- **The forms of a twisted chart over `a ≠ 0`**, on the sphere. -/
lemma p1ka6_repT (x : OO) (ha0 : x.1.1 ≠ 0) (ha : x.1.1 ∈ t4kΛ) (v : P1htL F x)
    {ζ : Form E2 (p1hfObj hO x).dom} {ζ₀ : Form E2 sphere3} (hz : HEq ζ ζ₀) :
    (p1htAt F hO x).Rep v ζ ↔ p1kbGl F.C ha (ηη x.1.2) p1bxId
      (fun y => (p1htDi (X := sphere3) (p1htCc D.A x.1.1)
        (p1bz12U x.1.1 (ηη x.1.2) p1bxId) y).comp (ζ₀ y)) v.1.down := by
  have hob := (p1hfObj_of_ne hO x ha0).symm
  rw [p1htAt, dif_neg ha0]
  refine (p1ka6_objEq (α₀ := p1hfObjSa hO x ha0) (p1htAtObjSa F hO x ha0) hob v
    (ζ₀ := ζ₀) hz).trans ((p1ka3_sa_iff F hO x ha0 v ζ₀).trans Iff.rfl)

end RepT

/-! ## 2. Two objects on the glued domain -/

section Core

/-- **Two objects on the glued domain with one node**, with maps `U` and `V = M_c(U)` and forms
related by the derivatives of the Möbius maps. -/
theorem p1ka6_tw_core {L : Type 1} {s : Fin 3} {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {d : ℝ}
    {U V : S2 → S2} {hr : P1NRegSa a ha0 ha U} {har : P1NAreaSa a ha0 ha U}
    {hr' : P1NRegSa a ha0 ha V} {har' : P1NAreaSa a ha0 ha V} {α α' : StableMap omS2 3 3 d}
    (hα : α = p1NObjSa s a ha0 ha d U hr har) (hα' : α' = p1NObjSa s a ha0 ha d V hr' har')
    {Rp : L → Form E2 α.dom → Prop} {Rp' : L → Form E2 α'.dom → Prop}
    {P P' : L → Form E2 sphere3 → Prop}
    (hP : ∀ v ζ (ζ₀ : Form E2 sphere3), HEq ζ ζ₀ → (Rp v ζ ↔ P v ζ₀))
    (hP' : ∀ v ζ (ζ₀ : Form E2 sphere3), HEq ζ ζ₀ → (Rp' v ζ ↔ P' v ζ₀)) {c : S2 → p1Conf3}
    (hVU : ∀ y, V y = p1Mob (c y) (U y))
    (hPQ : ∀ v (ζ ζ' : Form E2 sphere3),
      (∀ y : S2, ζ' y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (U y)).comp (ζ y)) →
        (P' v ζ' ↔ P v ζ))
    (M : S2D) (hM : ∀ y, M y = p1Mob (p1nstW s a ha0 ha) y) {C C' : P1ggCentre}
    {z : C.W 0} {z' : C'.W 0} (hz : ∀ y, p1hsU C z y = U (M y))
    (hz' : ∀ y, p1hsU C' z' y = V (M y)) :
    P1kbTw (L := L) α α' Rp Rp' (fun y => c (M y)) z z' := by
  subst hα hα'
  let φ : (p1NObjSa s a ha0 ha d U hr har).dom.Iso sphere3 :=
    p1nstDomIso (w := nodeSa_marked a ∘ p1NLab s) _ (p1Pt_p1nstW s ha0 ha)
  have hφ : ∀ y : S2, φ.symm.φ y = M y := fun y => (hM y).symm
  refine ⟨φ, φ, fun y => ?_, fun y => ?_, fun y => ?_, fun v ζ ζ' e => ?_⟩
  · exact (hz y).trans (congrArg U (hφ y).symm)
  · exact (hz' y).trans (congrArg V (hφ y).symm)
  · rw [hz, hz', hVU]
  · refine (hP' v ζ' ζ' HEq.rfl).trans (Iff.trans ?_ (hP v ζ ζ HEq.rfl).symm)
    refine hPQ v ζ ζ' fun y => ?_
    have e1 : ∀ ξ : Form E2 sphere3, (φ.symm.pullbackForm ξ : Form E2 sphere3) = zwPull M ξ :=
      fun ξ => p1bvg_pull_eq hφ ξ
    have e2 : zwPull M ζ' = p1kbPush (fun y => c (M y)) (p1hsU C z) (zwPull M ζ) :=
      (e1 ζ').symm.trans (e.trans (congrArg _ (e1 ζ)))
    have e3 := congrFun e2 (M.symm y)
    have hy : M (M.symm y) = y := M.apply_symm_apply y
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨w', hw'⟩ : ∃ w', mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (M.symm y) w' = w :=
      (M.mfderivToContinuousLinearEquiv (by simp) (M.symm y)).surjective w
    have e4 := congrArg (fun T : E2 →L[ℝ] E2 => T w') e3
    change ζ' (M (M.symm y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (M.symm y) w') =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c (M (M.symm y)))) (p1hsU C z (M.symm y))
        (ζ (M (M.symm y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (M.symm y) w')) at e4
    have e5 : p1hsU C z (M.symm y) = U y := (hz _).trans (congrArg U hy)
    have key : ∀ (q r u₀ : S2) (x : E2), q = y → r = y → u₀ = U y →
        ζ' r x = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c q)) u₀ (ζ r x) →
        ζ' y x = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (U y) (ζ y x) := by
      rintro q r u₀ x rfl rfl rfl h; exact h
    rw [hw'] at e4
    exact key _ _ _ w hy hy e5 e4

end Core

/-! ## 3. The twisted chart and the chart without twist -/

section Tw

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (h1 : ∀ j, A.s0 j = 1) {D : P1hfDat} (F : P1htFit (A := A) δ D.r)
  (hO : P1hfOK hA δ h0 hmono hD D) (hR : P1kaRd hA δ h0 hmono hD D.r)

local notation "D₁" => p1ka5D hG hσ hδ0 hδ h1 hO hR
local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "ηη" => p1NEta hA δ h0 hmono hD
local notation "In₁" => p1ka5_In hG hσ hδ0 hδ h1 hO hR
local notation "h₁" => p1ka5_h322 hG hσ hδ0 hδ h1 hO hR
local notation "NF₁" => p1ka5_NF hG hσ hδ0 hδ h1 hO hR F

/-- A point of the twisted chart as a point of the chart without twist. -/
def p1ka6X (q : OO) : (p1gbΨ (D₁) (In₁) (h₁) (.N D.lab 0)).O := ULift.up (p1hfOld q)

/-- The object of the chart without twist. -/
abbrev p1ka6Ob (q : OO) : StableMap omS2 3 3 (δ 0) :=
  p1bz7Ob (D₁) (.N D.lab 0) (p1ka6X hG hσ hδ0 hδ h1 hO hR q)

/-- **The forms of the chart without twist.** -/
def p1ka6Rp (q : OO) (v : p1fLU (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)) q.1.1)
    (ζ : Form E2 (p1ka6Ob hG hσ hδ0 hδ h1 hO hR q).dom) : Prop :=
  (p1bz12N (NF₁) (In₁) (h₁) D.lab 0 F.hrz (p1ka6X hG hσ hδ0 hδ h1 hO hR q)).Rep v ζ

/-- **The object of the twisted chart is the change of the one without twist** by the twist. -/
theorem p1ka6_twN (q : OO) (ha0 : q.1.1 ≠ 0) {C₁ C' : P1ggCentre} {z : C₁.W 0} {z' : C'.W 0}
    (hz : ∀ y, p1hsU C₁ z y = p1g14Tx p1Std hA δ h0 hmono hD D.lab q.1 y)
    (hz' : ∀ y, p1hsU C' z' y = p1hk9V hA δ h0 hmono hD D.A D.lab q.1 y) :
    P1kbTw (L := p1fLU (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)) q.1.1)
      (p1ka6Ob hG hσ hδ0 hδ h1 hO hR q) (p1hfObj hO q) (p1ka6Rp hG hσ hδ0 hδ h1 F hO hR q)
      (p1htAt F hO q).Rep (p1hk7B D.A D.lab q.1.1) z z' := by
  have hΛ : q.1.1 ∈ t4kΛ := p1ht_a_mem q ha0
  set x := p1ka6X hG hσ hδ0 hδ h1 hO hR q with hx
  have hW : p1nsW D.lab q.1.1 = p1nstW D.lab q.1.1 ha0 hΛ.2 := p1nsW_eq D.lab hΛ
  set M : S2D := p1nsMW D.lab q.1.1 with hM
  have hMW : ∀ y, M y = p1Mob (p1nstW D.lab q.1.1 ha0 hΛ.2) y := fun y => by
    rw [hM, p1nsMW_apply, hW]
  have hU : ∀ y, p1NMapSa p1NLoc p1Std stdCutoff q.1.1 (ηη q.1.2) y =
      p1bz12U q.1.1 (ηη q.1.2) p1bxId y := fun y =>
    (congrFun (p1bv_hu_N (In₁) (h₁) D.lab 0 x hΛ) y).symm.trans
      (p1kb_U_id q.1.1 (ηη q.1.2) y)
  have hV : ∀ y, p1hfMapSa D.A stdCutoff q.1.1 (ηη q.1.2) y =
      p1Mob (p1htCc D.A q.1.1 y) (p1bz12U q.1.1 (ηη q.1.2) p1bxId y) := fun y =>
    (congrFun (p1ht_mapSa q ha0) y).symm
  obtain ⟨_, _, hob⟩ := p1ka6_obN (In₁) (h₁) D.lab 0 x ha0 hΛ.2
  refine p1ka6_tw_core (s := D.lab) ha0 hΛ.2 hob
    (p1hfObj_of_ne hO q ha0)
    (fun v ζ ζ₀ h => p1ka6_repU (NF₁) (In₁) (h₁) D.lab 0 F.hrz x ha0 hΛ v h)
    (fun v ζ ζ₀ h => p1ka6_repT F hO q ha0 hΛ v h) (c := p1htCc D.A q.1.1)
    (fun y => (hV y).trans (congrArg _ (hU y).symm)) (fun v ζ ζ' e => ?_) M hMW
    (fun y => (hz y).trans ?_) fun y => (hz' y).trans ?_
  · have e5 : (fun y : S2 => (p1htDi (X := sphere3) (p1htCc D.A q.1.1)
        (p1bz12U q.1.1 (ηη q.1.2) p1bxId) y).comp (ζ' y)) = ζ := by
      funext y
      let B : S2 → (E2 →L[ℝ] E2) := fun u =>
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (p1htCc D.A q.1.1 y)) u : E2 →L[ℝ] E2).comp (ζ y)
      have e7 : ζ' y = B (p1NMapSa p1NLoc p1Std stdCutoff q.1.1 (ηη q.1.2) y) := e y
      have e6 : ζ' y = B (p1bz12U q.1.1 (ηη q.1.2) p1bxId y) := e7.trans (congrArg B (hU y))
      exact (congrArg _ e6).trans (p1kb_Di_comp _ _ y (ζ y))
    refine (iff_of_eq (congrArg (fun ξ => p1kbGl F.C hΛ (ηη q.1.2) p1bxId ξ v.1.down) e5)).trans ?_
    exact iff_of_eq (congrArg (fun N => p1kbGl F.C hΛ (ηη q.1.2) N ζ v.1.down) p1kb_id.symm)
  · refine (p1g14_Tx_eq (c := p1Std) D.lab (p1hfOld q) ha0 y).trans ?_
    exact congrArg (p1NMapSa p1NLoc p1Std stdCutoff q.1.1 (ηη q.1.2)) (hMW y).symm
  · refine Eq.trans (congrArg _ ?_) (p1hk9_V_inv q ha0 (M y))
    exact ((congrArg (p1MobInv _) (hMW y)).trans (p1MobInv_p1Mob _ _)).symm

omit hG hσ hδ0 in
/-- An object on the glued domain is represented at a smooth centre by its map. -/
lemma p1ka6_repN {s : Fin 3} {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {d : ℝ} {U : S2 → S2}
    {hr : P1NRegSa a ha0 ha U} {har : P1NAreaSa a ha0 ha U} {α : StableMap omS2 3 3 d}
    (hα : α = p1NObjSa s a ha0 ha d U hr har) {T : S2 → S2} {C : P1ggCentre} {R : ℝ}
    {z : p1ggcO C.W R} (hT : ∀ y, T y = U (p1Mob (p1nstW s a ha0 ha) y))
    (hh : ∀ y, T y ∈ ncM_hemi (C.u y)) (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u T))
    (hrr : IsRep (p1g6Eta C.u T) (C.blk z)) : p1ggcRep C R α z := by
  subst hα
  exact p1g38_rep_sph (w := nodeSa_marked a ∘ p1NLab s) rfl HEq.rfl _ (p1Pt_p1nstW s ha0 ha) hT hh
    hc hrr

include h1 in
/-- **At every centre the map of a glued point of the twisted chart** is its glued map. -/
theorem p1ka6_rep_V (hR₀ : P1hkRad hA δ h0 hmono hD D.r)
    (q : p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D) (ha0 : q.1.1 ≠ 0)
    {C' : P1ggCentre} {R : ℝ} {z : p1ggcO C'.W R} (k : p1ggcRep C' R (p1hfObj hO q) z) (y : S2) :
    p1hsU C' z.down.1 y = p1hk9V hA δ h0 hmono hD D.A D.lab q.1 y := by
  obtain ⟨C₂, U, F, -, -, -, hU, -, hF, -, -⟩ := p1hk10_maps hO h1 hR₀.der hR₀.sig q ha0
  have e := (hF _ hU).2
  let z₂ : p1ggcO C₂.W (‖F q.1‖ + 1) := ULift.up ⟨F q.1, mem_ball_zero_iff.2 (by linarith)⟩
  have k₂ : p1ggcRep C₂ (‖F q.1‖ + 1) (p1hfObj hO q) z₂ :=
    p1hk9_rep hO q ha0 (fun y => by rw [← e]; exact p1hk8E_hemi _ y)
      (by rw [← e]; exact p1hk8E_cont (F q.1)) (by rw [← e]; exact p1hk8E_rep (F q.1))
  exact (p1kb_rep_U k k₂ y).trans (congrFun e y)

end Tw

/-! ## 4. The two fibre maps -/

section Hv

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (h1 : ∀ j, A.s0 j = 1) {D : P1hfDat} (F : P1htFit (A := A) δ D.r)
  (hO : P1hfOK hA δ h0 hmono hD D) (hR : P1kaRd hA δ h0 hmono hD D.r)

local notation "D₁" => p1ka5D hG hσ hδ0 hδ h1 hO hR
local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "EE" => parDom ℂ (p1NEuSc hA δ h0 hmono hD)
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)
local notation "In₁" => p1ka5_In hG hσ hδ0 hδ h1 hO hR
local notation "h₁" => p1ka5_h322 hG hσ hδ0 hδ h1 hO hR
local notation "NF₁" => p1ka5_NF hG hσ hδ0 hδ h1 hO hR F

omit hσ hδ0 hδ in
include hG h1 in
/-- **The chart map without twist into the model at a smooth centre** near a glued point. -/
theorem p1ka6_fwd (s : Fin 3) {x₀ : (EE) 0} (ha : x₀.1 ∈ t4kΛ) :
    ∃ (C₁ : P1ggCentre) (S : (EE) 0 → C₁.W 0) (U : Set ((EE) 0)), IsOpen U ∧ x₀ ∈ U ∧
      IsScSmooth U S ∧ (∀ z ∈ U, z.1 ∈ t4kΛ) ∧
      ∀ z ∈ U, p1hk8E C₁ (S z) = p1g14Tx p1Std hA δ h0 hmono hD s z := by
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi (p1g14_continuous_Tx (c := p1Std) (hA := hA)
    (h0 := h0) (hmono := hmono) (hD := hD) s ha)
  obtain ⟨As, hAs, hDu, -, hat, -⟩ := p1hk7_exists_atlas hu.continuous hu.continuous
  obtain ⟨B, S, U, hBo, hBΛ, hSB, hU, hqU, hUB, hUp⟩ :=
    p1g14_fwd_raw (c := p1Std) hA δ h0 hmono hD hG s h1 hu hDu δ h0 hmono ha hh
  exact ⟨p1g14C hu As hDu δ h0 hmono, S, U, hU, hqU,
    hSB.of_subset (p1nsi_isScDomain (Y := EE) hU) hUB, fun z hz => hBΛ (hUB hz),
    fun x hx => p1hk8E_eq (C := p1g14C hu As hDu δ h0 hmono) (S x) (hUp x hx).1 (hUp x hx).2.1
      (hUp x hx).2.2⟩

/-- **The two fibre maps of the chart without twist** at a glued point, at one smooth centre. -/
theorem p1ka6_hvU (q : ULift.{1} OO) (ha0 : q.down.1.1 ≠ 0) :
    ∃ (C₁ : P1ggCentre) (G : Set ((EE) 0)) (S : (EE) 0 → C₁.W 0),
      IsOpen G ∧ q.down.1 ∈ G ∧ IsScSmooth G S ∧
      (∀ z ∈ G, ∀ y, p1hsU C₁ (S z) y = p1g14Tx p1Std hA δ h0 hmono hD D.lab z y) ∧
      P1kbHv (V := ℂ) (W := p1NEuSc hA δ h0 hmono hD) (ΦN)
        (fun y : ULift.{1} OO => p1ka6Ob hG hσ hδ0 hδ h1 hO hR y.down)
        (fun y => p1ka6Rp hG hσ hδ0 hδ h1 F hO hR y.down) C₁ (fun y => S y.down.1) q := by
  have hΛ : q.down.1.1 ∈ t4kΛ := p1ht_a_mem q.down ha0
  obtain ⟨C₁, S, U, hU, hqU, hSs, hUΛ, hS⟩ := p1ka6_fwd hG h1 D.lab hΛ
  set v₀ := S q.down.1 with hv₀
  have hRp : 0 < ‖v₀‖ + 1 := by positivity
  classical
  let BO := (p1gbΨ (D₁) (In₁) (h₁) (.N D.lab 0)).O
  let τ : BO → p1ggcO C₁.W (‖v₀‖ + 1) := fun y =>
    if hy : ‖S y.down.1‖ < ‖v₀‖ + 1 then ULift.up ⟨S y.down.1, mem_ball_zero_iff.2 hy⟩
    else ULift.up ⟨0, mem_ball_self hRp⟩
  have hinc : Continuous fun y : BO => (y.down.1 : (EE) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hA0 : IsOpen {z : (EE) 0 | z.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  set G : Set ((EE) 0) := (U ∩ S ⁻¹' {v | ‖v‖ < ‖v₀‖ + 1}) ∩ {z | z.1 ≠ 0} with hG'
  have hSc : ContinuousOn S U := (hSs 0).continuousOn_base
  have hGo : IsOpen G := (hSc.isOpen_inter_preimage hU
    (isOpen_lt continuous_norm continuous_const)).inter hA0
  have hqG : q.down.1 ∈ G := ⟨⟨hqU, lt_add_one ‖v₀‖⟩, ha0⟩
  have hτ : ∀ y : BO, y.down.1 ∈ G → (τ y).down.1 = S y.down.1 := fun y hy => by
    change ((if hy : ‖S y.down.1‖ < ‖v₀‖ + 1 then ULift.up ⟨S y.down.1, mem_ball_zero_iff.2 hy⟩
      else ULift.up ⟨0, mem_ball_self hRp⟩ : p1ggcO C₁.W (‖v₀‖ + 1))).down.1 = _
    rw [dif_pos (show ‖S y.down.1‖ < ‖v₀‖ + 1 from hy.1.2)]
  have hrep : ∀ y ∈ {y : BO | y.down.1 ∈ G},
      p1ggcRep C₁ (‖v₀‖ + 1) (p1bz7Ob (D₁) (.N D.lab 0) y) (τ y) := fun y hy => by
    have e : p1hk8E C₁ (τ y).down.1 = p1g14Tx p1Std hA δ h0 hmono hD D.lab y.down.1 := by
      rw [hτ y hy]; exact hS _ hy.1.1
    have ha : y.down.1.1 ∈ t4kΛ := hUΛ _ hy.1.1
    obtain ⟨_, _, hob⟩ := p1ka6_obN (In₁) (h₁) D.lab 0 y hy.2 ha.2
    exact p1ka6_repN hy.2 ha.2 hob
      (T := p1g14Tx p1Std hA δ h0 hmono hD D.lab y.down.1)
      (p1g14_Tx_eq (c := p1Std) D.lab y.down hy.2)
      (fun w => by rw [← e]; exact p1hk8E_hemi _ w)
      (by rw [← e]; exact p1hk8E_cont (τ y).down.1) (by rw [← e]; exact p1hk8E_rep (τ y).down.1)
  let x₀ : BO := p1ka6X hG hσ hδ0 hδ h1 hO hR q.down
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_N (NF := NF₁) (In₁) (h₁) (fun _ _ => F.hrz)
    (p1ka5_hemi hG hσ hδ0 hδ h1 hO hR) (s := D.lab) (j := 0) x₀ ha0
  have hl := p1bvg_loc_N (NF₁) (In₁) (h₁) D.lab 0 F.hrz hχ p hA' (x := x₀) ha0 hn
  obtain ⟨G₁, Ao, Bo, hG₁, hqG₁, hGU, hAo, hBo, H⟩ := p1oll_half hχ (hA' := hA')
    (hGo.preimage hinc) hqG hrep (p1oll_sec_N (NF₁) (In₁) (h₁) D.lab 0 F.hrz p A' (x := x₀) ha0 hn)
    hl.1 hl.2
  refine ⟨C₁, G, S, hGo, hqG, hSs.of_subset (p1nsi_isScDomain (Y := EE) hGo) fun z hz => hz.1.1,
    fun z hz y => congrFun (hS z hz.1.1) y, G₁, Ao, Bo, hG₁, hqG₁, hAo, hBo, fun y hy => ?_⟩
  let y' : BO := p1ka6X hG hσ hδ0 hδ h1 hO hR y.down
  have hy' := H y' hy
  rw [hτ y' (hGU y' hy)] at hy'
  exact hy'

include hδ h1 hR in
/-- **The two fibre maps of the twisted chart** at a glued point, at every smooth centre at which
the objects near this point are represented. -/
theorem p1ka6_hvN (q : ULift.{1} OO) (ha0 : q.down.1.1 ≠ 0) {C' : P1ggCentre} {R : ℝ}
    (hR' : 0 < R) {τ : ULift.{1} OO → p1ggcO C'.W R} {W : Set (ULift.{1} OO)} (hqW : q ∈ W)
    (hτ : (saUPolyR (p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D)
      (p1hfO0 hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D)).IsScSmoothOn
        (p1ggcPoly C'.W hR') τ W)
    (hrep : ∀ y ∈ W, p1ggcRep C' R (p1hfObj hO y.down) (τ y)) :
    P1kbHv (V := ℂ) (W := p1NEuSc hA δ h0 hmono hD) (ΦN)
      (fun y : ULift.{1} OO => p1hfObj hO y.down)
      (fun y => (p1htAt F hO y.down).Rep) C' (fun y => (τ y).down.1) q := by
  obtain ⟨C₁, G, S, hGo, hqG, hSs, hS, hv⟩ := p1ka6_hvU hG hσ hδ0 hδ h1 F hO hR q ha0
  obtain ⟨G', S', hG', hqG', hSs', hS'⟩ := p1kb_amb _ _ hR' hτ hqW
  have hA0 : IsOpen {z : (EE) 0 | z.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hG₂ := (hGo.inter hG').inter hA0
  have hd := p1nsi_isScDomain (Y := EE) hG₂
  exact p1kb_hv_twist (Pa := ℂ) hv (p1hk9_tw hO) (p1hk9_twInv hO) (p1hk7_B_Bi D.A D.lab)
    (p1hk7_Bi_B D.A D.lab) hG₂ ⟨⟨hqG, hqG'⟩, ha0⟩
    (hSs.of_subset hd fun _ hz => hz.1.1) (hSs'.of_subset hd fun _ hz => hz.1.2)
    ((ScBanach.prodFstOp (ScBanach.const ℂ) (p1NEuSc hA δ h0 hmono hD)).isScSmooth hd)
    (p1hk9_mem q.down ha0)
    (fun y hy => ⟨rfl, (hS' y hy.1.2).2⟩) fun y hy =>
      p1ka6_twN hG hσ hδ0 hδ h1 F hO hR y.down hy.2 (hS _ hy.1.1)
        (p1ka6_rep_V hG hσ hδ0 h1 hO hR.tr y.down hy.2 (hrep y (hS' y hy.1.2).1))

end Hv

end GWMemoir
