import GWMemoir.P1Kb2
import GWMemoir.P1Hy5
import GWMemoir.P1Hu9
import GWMemoir.P1OrjL8
import GWMemoir.P1Zb8
import GWMemoir.P1Glob2Final
import GWMemoir.P1Prop10

/-!
# The bundle of a twisted chart at a triple point, near the objects without nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.39 (p. 98).

* `P1kbRad`: the bound of the radius, `P1huRad` and the bound under which the sections of the chart
  stay in the hemispheres; `p1kb_exists_rad`: it holds for all small radii;
* `p1kb_In`, `p1kb_h322`, `p1kb_TF`, `p1kb_hemi`: the chart without twist with the same parameters
  satisfies the conditions of the comparison of the bundles;
* `p1kb_tw_core`: two objects on the glued domain whose maps differ by a family of Möbius maps, and
  whose forms correspond by the derivatives, are related by `P1kbTw`;
* `p1kb_twT`: the object of the twisted chart and the one of the chart without twist;
* **`p1kb_hvT`**: at every point with `a ≠ 0` the fibres of the twisted chart are, by two
  sc-smooth families of operators, the forms along the map of every smooth centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The bound of the radius -/

section Rad

variable (C : NTChart sphTree2 ntCentre2)

/-- **The bound of the radius** for the comparison of the bundles. -/
structure P1kbRad (r : ℝ) : Prop where
  rad : P1huRad C r
  hemi : ∀ u : (ntEuSc C) 0, ‖u‖ < r → P1bvgClose (p1NPre p1NLoc (ntKEta C u))

variable {C}

lemma P1kbRad.mono {r r' : ℝ} (h : P1kbRad C r) (hr : r' ≤ r) : P1kbRad C r' :=
  ⟨h.rad.mono hr, fun u hu => h.hemi u (hu.trans_le hr)⟩

variable (C)

/-- **The bound holds for all small radii.** -/
theorem p1kb_exists_rad (hle : P1NBLe C) (h1 : ∀ j, (ntA2 C).s0 j = 1) :
    ∃ r > 0, P1kbRad C r := by
  obtain ⟨r₁, hr₁, H₁⟩ := p1hu5_exists_rad C h1
  obtain ⟨r₂, hr₂, H₂⟩ := p1bvg_exists_rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    fun j => (h1 j).ge
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, H₁.mono (min_le_left _ _), fun u hu => ?_⟩
  rw [← p1bw_kEta C hle u]
  exact H₂ _ (by rw [p1nb_norm_incl]; exact hu.trans_le (min_le_right _ _))

end Rad

/-! ## 2. The chart without twist -/

section Untw

variable {C : NTChart sphTree2 ntCentre2} (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) (hr : P1huRad C D.r)

local notation "D₁" => p1hu5D C hle hE hEc h1 h hr

/-- The transition data of the family with one chart. -/
theorem p1kb_In : P1G2TransIn (D₁) := p1g2_transIn_of_le _ (Nat.zero_le _) le_rfl

/-- Theorem 3.22 for the family with one chart. -/
theorem p1kb_h322 : Theorem_3_22 (p1g2UC (D₁)) (p1g2TD (D₁) (p1kb_In hle hE hEc h1 h hr)) := by
  refine p1g2_theorem_3_22 _ _ (p1g2fin_proper _ (fun _ j => j.elim0) (fun i hi o _ => ?_)
    fun i i' hii _ _ => ?_)
  · cases i with
    | sm => exact absurd rfl hi
    | N s j => exact j.elim0
    | T j => exact p1prop10_smAt_T _ j o
    | C s j => exact j.elim0
  · cases i with
    | sm => cases i' <;> exact absurd hii (by simp [P1gMeet2])
    | N s j => exact j.elim0
    | C s j => exact j.elim0
    | T j =>
      cases i' with
      | sm => exact absurd hii (by simp [P1gMeet2])
      | N s j => exact j.elim0
      | C s j => exact j.elim0
      | T j' => exact absurd hii (by simp [P1gMeet2, Subsingleton.elim j j'])

/-- The fit of the tree chart. -/
theorem p1kb_TF (F : P1hyFit C D) : P1GBTFit (D₁) where
  hL := F.hL
  hs := F.hs
  hrT _ := F.hrR
  hΛ _ κ hκ := p1hy_ball F κ hκ

/-- The sections of the chart stay in the hemispheres. -/
theorem p1kb_hemi (hrr : P1kbRad C D.r) : P1bvgHemi (p1hu5D C hle hE hEc h1 h hrr.rad) where
  N _ j := j.elim0
  T _ u hu := hrr.hemi u hu
  C _ j := j.elim0

end Untw

/-! ## 3. Two objects on the glued domain -/

section Core

variable {L : Type 1} {g₀ g₁ : L} {J J' : L → L} {d d' : ℝ} {a l κ : ℂ}

lemma p1kb_id : p1MobAut p1Std = p1bxId := by
  have e1 : p1Mob p1Std = id := funext p1Mob_std
  have e2 : p1MobInv p1Std = id := funext fun y => by
    have h := p1MobInv_p1Mob p1Std y
    rwa [p1Mob_std] at h
  unfold p1MobAut p1bxId
  congr 1

/-- **Two objects on the glued domain**, with maps `U'` and `V' = M_c(U')` and forms related by the
derivatives of the Möbius maps. -/
theorem p1kb_tw_core (hl : P1TripLam l κ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {U V U' V' : S2 → S2}
    {hr : P1NRegSa a ha0 ha U} {har : P1NAreaSa a ha0 ha U}
    {hr' : P1NRegSa a ha0 ha V} {har' : P1NAreaSa a ha0 ha V}
    {α : StableMap omS2 5 3 d} (hα : α = p1toObjSa hl ha0 ha d U hr har) (hU : U = U')
    (P : P1Bz10At L g₀ J sphere3 U')
    (hs : ∀ y, (α.dom.forgetMarked p1TripLab).IsUnstableComponent y → 0 < α.dom.area omS2 α.u y)
    (hs' : ∀ y, ((p1toObjSa hl ha0 ha d' V hr' har').dom.forgetMarked
      p1TripLab).IsUnstableComponent y → 0 < (p1toObjSa hl ha0 ha d' V hr' har').dom.area omS2
        (p1toObjSa hl ha0 ha d' V hr' har').u y)
    {β : StableMap omS2 3 3 d'}
    (hβ : β = (p1toObjSa hl ha0 ha d' V hr' har').forgetMarked p1TripLab hs') (hV : V = V')
    (Q : P1Bz10At L g₁ J' sphere3 V') {c : S2 → p1Conf3}
    (hVU : ∀ y, V' y = p1Mob (c y) (U' y))
    (hPQ : ∀ v (ζ ζ' : Form E2 sphere3),
      (∀ y : S2, ζ' y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (U' y)).comp (ζ y)) →
        (Q.Rep v ζ' ↔ P.Rep v ζ))
    (M : S2D) (hM : ∀ y, M y = p1Mob (p1tstW a l κ ha0 ha hl) y) {C C' : P1ggCentre}
    {z : C.W 0} {z' : C'.W 0} (hz : ∀ y, p1hsU C z y = U' (M y))
    (hz' : ∀ y, p1hsU C' z' y = V' (M y)) :
    P1kbTw (L := L) (α.forgetMarked p1TripLab hs) β
      (p1bz13Eq hα (p1bvObjP hl ha0 ha d hr har (p1bz13Map (X := sphere3) hU P))).Rep
      (p1bz13Eq hβ (p1bz13Forget (p1bvObjP hl ha0 ha d' hr' har'
        (p1bz13Map (X := sphere3) hV Q)) p1TripLab)).Rep (fun y => c (M y)) z z' := by
  subst hα hβ hU hV
  have hdom := p1TripDomSaF_eq_sph ha0 ha hl
  let φ : (p1TripDomSaF a l κ ha0 ha hl).Iso sphere3 :=
    p1nstDomIso (w := fun i => (p1TripDomSaF a l κ ha0 ha hl).marked i)
      (hw := (p1TripDomSaF a l κ ha0 ha hl).marked.injective) (p1tstW a l κ ha0 ha hl)
      (p1Pt_p1tstW ha0 ha hl)
  have hφ : ∀ y : S2, φ.symm.φ y = M y := fun y => (hM y).symm
  refine ⟨φ, φ, fun y => ?_, fun y => ?_, fun y => ?_, fun v ζ ζ' e => ?_⟩
  · exact (hz y).trans (congrArg U (hφ y).symm)
  · exact (hz' y).trans (congrArg V (hφ y).symm)
  · rw [hz, hz', hVU]
  · refine hPQ v ζ ζ' fun y => ?_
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

/-- `dM_c⁻¹ dM_c = id` on forms. -/
lemma p1kb_Di_comp (c : S2 → p1Conf3) (u : S2 → S2) (y : S2) (ζ : E2 →L[ℝ] E2) :
    (p1htDi (X := sphere3) c u y).comp
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (u y)).comp ζ) = ζ :=
  ContinuousLinearMap.ext fun v => p1htDi_d (X := sphere3) c u y (ζ v)

/-- The relation of the fibre coordinate `w` with a form on `S²` along the glued map. -/
def p1kbGl (C : NTChart sphTree2 ntCentre2) {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)
    (N : HolAutS2) (ζ : Form E2 sphere3) (w : (ntFib C) 0) : Prop :=
  (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η N y) y) ∧
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η N a ζ) : Form E2 sphTree2.X) w.1

end Core

/-! ## 4. The twisted chart -/

section Tw

variable {C : NTChart sphTree2 ntCentre2} (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D : P1hgDat} (F : P1hyFit C D)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) (hr : P1huRad C D.r)

local notation "D₁" => p1hu5D C hle hE hEc h1 h hr
local notation "OT" => p1hgO C isCutoff_stdCutoff D

/-- A point of the twisted chart as a point of the chart without twist. -/
abbrev p1kbX (q : ULift.{1} (OT)) :
    (p1gbΨ (D₁) (p1kb_In hle hE hEc h1 h hr) (p1kb_h322 hle hE hEc h1 h hr) (.T 0)).O := q

/-- **The realisation of the chart without twist.** -/
abbrev p1kbP₁ (q : ULift.{1} (OT)) :=
  p1bz13T (p1kb_TF hle hE hEc h1 h hr F) (p1kb_In hle hE hEc h1 h hr)
    (p1kb_h322 hle hE hEc h1 h hr) 0 F.hrz (p1kbX hle hE hEc h1 h hr q)

/-- The maps with `M_{(e₀,e₁,e₂)} = id`. -/
lemma p1kb_U_id (a : ℂ) (η : Section E2 twoSpheres) (y : S2) :
    p1bz12U a η (p1MobAut p1Std) y = p1bz12U a η p1bxId y := by rw [p1kb_id]

/-- The forms of the twisted chart over `a ≠ 0`, on the sphere. -/
lemma p1kb_repSa (q : OT) (ha0 : q.1.1.2 p1nbJ ≠ 0) (hΛ : q.1.1.2 p1nbJ ∈ t4kΛ)
    (v : p1fLU (p1bcTFam C) q.1.1) (ζ' : Form E2 sphere3) :
    (p1hyAtSa F h q ha0).Rep v ζ' ↔ p1kbGl C hΛ (ntKEta C q.1.2) p1bxId
      (fun y => (p1htDi (X := sphere3) (p1htCc D.A (q.1.1.2 p1nbJ))
        (p1bz12U (q.1.1.2 p1nbJ) (ntKEta C q.1.2) p1bxId) y).comp (ζ' y)) v.1.down := Iff.rfl

/-- The forms of the chart without twist over `a ≠ 0`, on the sphere. -/
lemma p1kb_repTe (q : ULift.{1} (OT)) (ha0 : q.down.1.1.2 p1nbJ ≠ 0)
    (hΛ : q.down.1.1.2 p1nbJ ∈ t4kΛ) (v : p1fLU (p1bcTFam C) q.down.1.1) (ζ : Form E2 sphere3) :
    (p1bz13Te (p1kb_TF hle hE hEc h1 h hr F) (p1kb_In hle hE hEc h1 h hr)
      (p1kb_h322 hle hE hEc h1 h hr) 0 F.hrz (p1kbX hle hE hEc h1 h hr q) ha0).Rep v ζ ↔
      p1kbGl C hΛ (ntKEta C q.down.1.2) (p1MobAut p1Std) ζ v.1.down :=
  p1bvTe_rep _ _ _ (x := p1kbX hle hE hEc h1 h hr q) _ hΛ v ζ

/-- **The two realisations on the sphere** differ by the derivatives of the twist. -/
lemma p1kb_PQ (q : ULift.{1} (OT)) (ha0 : q.down.1.1.2 p1nbJ ≠ 0)
    (v : p1fLU (p1bcTFam C) q.down.1.1) (ζ ζ' : Form E2 sphere3)
    (e : ∀ y : S2, ζ' y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (p1htCc D.A (q.down.1.1.2 p1nbJ) y))
        (p1bz12U (q.down.1.1.2 p1nbJ) (ntKEta C q.down.1.2) (p1MobAut p1Std) y)).comp (ζ y)) :
    (p1hyAtSa F h q.down ha0).Rep v ζ' ↔
      (p1bz13Te (p1kb_TF hle hE hEc h1 h hr F) (p1kb_In hle hE hEc h1 h hr)
        (p1kb_h322 hle hE hEc h1 h hr) 0 F.hrz (p1kbX hle hE hEc h1 h hr q) ha0).Rep v ζ := by
  have hΛ : q.down.1.1.2 p1nbJ ∈ t4kΛ := ⟨ha0, p1hy_half q.down⟩
  refine (p1kb_repSa F h q.down ha0 hΛ v ζ').trans
    (Iff.trans ?_ (p1kb_repTe hle hE hEc h1 F h hr q ha0 hΛ v ζ).symm)
  rw [p1kb_id] at e ⊢
  have e5 : (fun y : S2 => (p1htDi (X := sphere3) (p1htCc D.A (q.down.1.1.2 p1nbJ))
      (p1bz12U (q.down.1.1.2 p1nbJ) (ntKEta C q.down.1.2) p1bxId) y).comp (ζ' y)) = ζ := by
    funext y
    exact (congrArg _ (e y)).trans (p1kb_Di_comp _ _ y (ζ y))
  exact iff_of_eq (congrArg
    (fun ξ => p1kbGl C hΛ (ntKEta C q.down.1.2) p1bxId ξ v.1.down) e5)

/-- **The object of the twisted chart is the change of the one without twist** by the twist. -/
theorem p1kb_twT (q : ULift.{1} (OT)) (ha0 : q.down.1.1.2 p1nbJ ≠ 0) {C₁ C' : P1ggCentre}
    {z : C₁.W 0} {z' : C'.W 0}
    (hz : ∀ y, p1hsU C₁ z y = p1g36Tx C hle D.l D.κ₀ p1Std q.down.1 y)
    (hz' : ∀ y, p1hsU C' z' y = p1hu5Tx hle D q.down.1 y) :
    P1kbTw (L := p1fLU (p1bcTFam C) q.down.1.1) (p1bz7Ob (D₁) (.T 0) q) (p1hyOb hle hE h q.down)
      (p1kbP₁ hle hE hEc h1 F h hr q).Rep (p1hyAt F hle hE h q.down).Rep
      (p1hu5B D.A D.l (p1hu5P D q.down.1)) z z' := by
  set In := p1kb_In hle hE hEc h1 h hr with hIn
  set h322 := p1kb_h322 hle hE hEc h1 h hr with hh322
  set TF := p1kb_TF hle hE hEc h1 h hr F with hTF
  set x : (p1gbΨ (D₁) In h322 (.T 0)).O := q with hx
  have ha : ‖q.down.1.1.2 p1nbJ‖ < 1 / 2 := p1hy_half q.down
  have hΛ : q.down.1.1.2 p1nbJ ∈ t4kΛ := ⟨ha0, ha⟩
  have hl := p1hgOK_lam h (p1hgParC hle hE q.down)
  set M := p1bvtMh (p1bvTa In h322 0 x) (p1bvTΘ In h322 0 x) with hM
  have hMW : ∀ y, M y = p1Mob (p1tstW _ D.l (p1hgParC hle hE q.down).κ ha0 ha hl) y := fun y =>
    (p1tst_W_eq ha0 ha hl y).symm
  have hU₀ : ∀ y, p1g36Tx C hle D.l D.κ₀ p1Std q.down.1 y =
      p1bz12U (q.down.1.1.2 p1nbJ) (ntKEta C q.down.1.2) (p1MobAut p1Std) (M y) := fun y => by
    refine (p1bvg_T_T In h322 0 p1Std x ha0 y).trans ?_
    change p1Mob p1Std (p1bu1G _ _ _) = p1Mob p1Std (p1bu1G _ _ ((t4kM _).symm (t4kM _ _)))
    rw [(t4kM _).symm_apply_apply]
    rfl
  have hcM : ∀ y, p1htCc D.A (q.down.1.1.2 p1nbJ) (M y) =
      p1hu5B D.A D.l (p1hu5P D q.down.1) y := fun y => by
    change p1hfC D.A _ ((t4kM _).symm (t4kM _ _)) = p1hfC D.A _ _
    rw [(t4kM _).symm_apply_apply]
    rfl
  have hid := p1kb_U_id (q.down.1.1.2 p1nbJ) (ntKEta C q.down.1.2)
  have hV : ∀ y, p1hsU C' z' y = p1Mob (p1htCc D.A (q.down.1.1.2 p1nbJ) (M y))
      (p1bz12U (q.down.1.1.2 p1nbJ) (ntKEta C q.down.1.2) p1bxId (M y)) := fun y => by
    refine (hz' y).trans ?_
    exact congrArg₂ (fun c w => p1Mob c w) (hcM y).symm ((hU₀ y).trans (hid _))
  obtain ⟨φ, φ', e1, e2, e3, e4⟩ := p1kb_tw_core (L := p1fLU (p1bcTFam C) q.down.1.1) hl ha0 ha
    (p1bvObT_eq In h322 (x := x) ha0) (p1bz13T_u In h322 0 x hΛ)
    (p1bz13Te TF In h322 0 F.hrz x ha0)
    (p1TripObj_forget_stable _ _ _) (p1hgObj5Sa_stable h (p1hgParC hle hE q.down) ha0)
    (p1hgObj_of_ne h (p1hgParC hle hE q.down) ha0)
    (p1hy_mapSa hle q.down.1.2 hΛ) (p1hyAtSa F h q.down ha0)
    (c := p1htCc D.A (q.down.1.1.2 p1nbJ)) (fun y => (congrArg _ (hid y)).symm)
    (p1kb_PQ hle hE hEc h1 F h hr q ha0) M hMW
    (z := z) (z' := z') (fun y => (hz y).trans (hU₀ y)) hV
  refine ⟨φ, φ', e1, e2,
    fun y => (e3 y).trans (congrArg (fun c => p1Mob c _) (hcM y)), fun v ζ ζ' e => ?_⟩
  have k1 : (p1hyAt F hle hE h q.down).Rep v ζ' ↔ (p1hyAtSa' F hle hE h q.down ha0).Rep v ζ' := by
    rw [p1hyAt, dif_neg ha0]
  have k2 := p1bvT_rep_ne TF In h322 (x := x) F.hrz ha0 v ζ
  refine k1.trans ((e4 v ζ ζ' ?_).trans k2.symm)
  rw [e]
  exact congrArg (fun c => p1kbPush c _ _) (funext fun y => (hcM y).symm)

/-- Two representations of a stable map have the same map. -/
lemma p1kb_rep_U {d : ℝ} {α : StableMap omS2 3 3 d} {C₁ C₂ : P1ggCentre} {R₁ R₂ : ℝ}
    {z₁ : p1ggcO C₁.W R₁} {z₂ : p1ggcO C₂.W R₂} (k₁ : p1ggcRep C₁ R₁ α z₁)
    (k₂ : p1ggcRep C₂ R₂ α z₂) (y : S2) : p1hsU C₁ z₁.down.1 y = p1hsU C₂ z₂.down.1 y := by
  obtain ⟨φ⟩ : Nonempty (α.dom.Iso sphere3) := ⟨k₁.2.choose⟩
  obtain ⟨η₁, hc₁, hr₁, e₁⟩ := p1oll_rep_any k₁ φ
  obtain ⟨η₂, hc₂, hr₂, e₂⟩ := p1oll_rep_any k₂ φ
  exact (p1hsU_eq C₁ hc₁ hr₁ y).trans
    ((e₁ y).trans ((e₂ y).symm.trans (p1hsU_eq C₂ hc₂ hr₂ y).symm))

include hEc h1 hr in
/-- **At every centre the map of a glued point of the twisted chart** is its glued map. -/
theorem p1kb_rep_Tx (q : OT) (ha0 : q.1.1.2 p1nbJ ≠ 0) {C' : P1ggCentre} {R : ℝ}
    {z : p1ggcO C'.W R} (k : p1ggcRep C' R (p1hyOb hle hE h q) z) (y : S2) :
    p1hsU C' z.down.1 y = p1hu5Tx hle D q.1 y := by
  obtain ⟨C₂, v₂, M₂⟩ := p1hu8_mc (hE := hE) (hEc := hEc) (h1 := h1) h hr q ha0 C.δ C.h0 C.hmono
  obtain ⟨U, F, -, hz, -, hF, hU⟩ := M₂.fwd
  have e : p1hk8E C₂ v₂ = p1hu5Tx hle D q.1 := by rw [← hF]; exact hU _ hz
  let z₂ : p1ggcO C₂.W (‖v₂‖ + 1) := ULift.up ⟨v₂, mem_ball_zero_iff.2 (by linarith)⟩
  have k₂ : p1ggcRep C₂ (‖v₂‖ + 1) (p1hyOb hle hE h q) z₂ :=
    p1hu5_rep (hEc := hEc) (h1 := h1) h hr q ha0
      (fun y => by rw [← e]; exact p1hk8E_hemi _ y)
      (by rw [← e]; exact p1hk8E_cont v₂) (by rw [← e]; exact p1hk8E_rep v₂)
  exact (p1kb_rep_U k k₂ y).trans (congrFun e y)

end Tw

/-! ## 5. The two fibre maps -/

section Hv

variable {C : NTChart sphTree2 ntCentre2} (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D : P1hgDat} (F : P1hyFit C D)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) (hrr : P1kbRad C D.r)

local notation "D₁" => p1hu5D C hle hE hEc h1 h (P1kbRad.rad hrr)
local notation "OT" => p1hgO C isCutoff_stdCutoff D

/-- **The two fibre maps of the chart without twist** at a glued point, at one smooth centre. -/
theorem p1kb_hvU (q : ULift.{1} (OT)) (ha0 : q.down.1.1.2 p1nbJ ≠ 0) :
    ∃ (C₁ : P1ggCentre) (G : Set ((parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0))
      (S : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 → C₁.W 0),
      IsOpen G ∧ q.down.1 ∈ G ∧ IsScSmooth G S ∧
      (∀ z ∈ G, ∀ y, p1hsU C₁ (S z) y = p1g36Tx C hle D.l D.κ₀ p1Std z y) ∧
      P1kbHv (p1bcTFam C) (fun y : ULift.{1} (OT) => p1bz7Ob (D₁) (.T 0) y)
        (fun y => (p1kbP₁ hle hE hEc h1 F h hrr.rad y).Rep) C₁ (fun y => S y.down.1) q := by
  have hr := hrr.rad
  set In := p1kb_In hle hE hEc h1 h hr with hIn
  set h322 := p1kb_h322 hle hE hEc h1 h hr with hh322
  set TF := p1kb_TF hle hE hEc h1 h hr F with hTF
  have hpL := p1hu8_mem (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr q.down ha0
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi
    (p1g36_continuous_Tx C hle D.l D.κ₀ p1Std hpL.1.1 hpL.1.2)
  obtain ⟨As, hAs, hDu, -, hat, -⟩ := p1hk7_exists_atlas hu.continuous hu.continuous
  obtain ⟨v₀, M⟩ := p1hu8_mc0 (hE := hE) (hEc := hEc) (h1 := h1) h hr q.down ha0 hu hAs hDu hat
    C.δ C.h0 C.hmono hh
  generalize hC₁ : p1g14C hu As hDu C.δ C.h0 C.hmono = C₁ at v₀ M
  obtain ⟨U, S, hU, hqU, hSs, hS₀, hS⟩ := M.fwd
  have hR : 0 < ‖v₀‖ + 1 := by positivity
  classical
  let τ : ULift.{1} (OT) → p1ggcO C₁.W (‖v₀‖ + 1) := fun y =>
    if hy : ‖S y.down.1‖ < ‖v₀‖ + 1 then ULift.up ⟨S y.down.1, mem_ball_zero_iff.2 hy⟩
    else ULift.up ⟨0, mem_ball_self hR⟩
  have hinc : Continuous fun y : ULift.{1} (OT) =>
      (y.down.1 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hA : IsOpen {z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 | z.1.2 p1nbJ ≠ 0} :=
    isOpen_ne_fun ((continuous_apply p1nbJ).comp (continuous_snd.comp continuous_fst))
      continuous_const
  set G : Set ((parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
    (U ∩ S ⁻¹' {v | ‖v‖ < ‖v₀‖ + 1}) ∩ {z | z.1.2 p1nbJ ≠ 0} with hG
  have hSc : ContinuousOn S U := (hSs 0).continuousOn_base
  have hGo : IsOpen G := (hSc.isOpen_inter_preimage hU
    (isOpen_lt continuous_norm continuous_const)).inter hA
  have hqG : q.down.1 ∈ G :=
    ⟨⟨hqU, by change ‖S q.down.1‖ < _; rw [hS₀]; exact lt_add_one _⟩, ha0⟩
  have hτ : ∀ y : ULift.{1} (OT), y.down.1 ∈ G → (τ y).down.1 = S y.down.1 := fun y hy => by
    change ((if hy : ‖S y.down.1‖ < ‖v₀‖ + 1 then ULift.up ⟨S y.down.1, mem_ball_zero_iff.2 hy⟩
      else ULift.up ⟨0, mem_ball_self hR⟩ : p1ggcO C₁.W (‖v₀‖ + 1))).down.1 = _
    rw [dif_pos (show ‖S y.down.1‖ < ‖v₀‖ + 1 from hy.1.2)]
  have hrep : ∀ y ∈ {y : ULift.{1} (OT) | y.down.1 ∈ G},
      p1ggcRep C₁ (‖v₀‖ + 1) (p1bz7Ob (D₁) (.T 0) y) (τ y) := fun y hy => by
    have e : p1hk8E C₁ (τ y).down.1 = p1g38Tx (D₁) 0 y := by
      rw [hτ y hy]; exact hS _ hy.1.1
    exact p1g38_rep_T (D₁) 0 y hy.2 (fun w => by rw [← e]; exact p1hk8E_hemi _ w)
      (by rw [← e]; exact p1hk8E_cont (τ y).down.1) (by rw [← e]; exact p1hk8E_rep (τ y).down.1)
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_T (TF := TF) In h322 (fun _ => F.hrz)
    (p1kb_hemi hle hE hEc h1 h hrr) (j := 0) q ha0
  have hl := p1bvg_loc_T TF In h322 0 F.hrz hχ p hA' (x := q) ha0 hn
  obtain ⟨G₁, Ao, Bo, hG₁, hqG₁, hGU, hAo, hBo, H⟩ := p1oll_half hχ (hA' := hA')
    (hGo.preimage hinc) hqG hrep (p1oll_sec_T TF In h322 0 F.hrz p A' (x := q) ha0 hn) hl.1 hl.2
  refine ⟨C₁, G, S, hGo, hqG, hSs.of_subset (p1nsi_isScDomain hGo) fun z hz => hz.1.1,
    fun z hz y => congrFun (hS z hz.1.1) y, G₁, Ao, Bo, hG₁, hqG₁, hAo, hBo, fun y hy => ?_⟩
  have hy' := H y hy
  rw [hτ y (hGU y hy)] at hy'
  exact hy'

include hEc h1 hrr in
/-- **The two fibre maps of the twisted chart** at a glued point, at every smooth centre at which
the objects near this point are represented. -/
theorem p1kb_hvT (q : ULift.{1} (OT)) (ha0 : q.down.1.1.2 p1nbJ ≠ 0) {C' : P1ggCentre} {R : ℝ}
    (hR : 0 < R) {τ : ULift.{1} (OT) → p1ggcO C'.W R} {W : Set (ULift.{1} (OT))} (hqW : q ∈ W)
    (hτ : (saUPolyR (p1hg_isScRetract C isCutoff_stdCutoff D)
      (p1hgO0 C isCutoff_stdCutoff D)).IsScSmoothOn (p1ggcPoly C'.W hR) τ W)
    (hrep : ∀ y ∈ W, p1ggcRep C' R (p1hyOb hle hE h y.down) (τ y)) :
    P1kbHv (p1bcTFam C) (fun y : ULift.{1} (OT) => p1hyOb hle hE h y.down)
      (fun y => (p1hyAt F hle hE h y.down).Rep) C' (fun y => (τ y).down.1) q := by
  have hr := hrr.rad
  obtain ⟨κ, e, ε, H⟩ := id h
  have hpL := p1hu8_mem (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr q.down ha0
  have hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ p1hfRho D.s₁ :=
    fun a h0 hs => H.exp_le h0 hs
  obtain ⟨C₁, G, S, hG, hqG, hSs, hS, hv⟩ := p1kb_hvU hle hE hEc h1 F h hrr q ha0
  obtain ⟨G', S', hG', hqG', hSs', hS'⟩ := p1kb_amb _ _ hR hτ hqW
  have hA : IsOpen {z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 | z.1.2 p1nbJ ≠ 0} :=
    isOpen_ne_fun ((continuous_apply p1nbJ).comp (continuous_snd.comp continuous_fst))
      continuous_const
  have hGo := (hG.inter hG').inter hA
  exact p1kb_hv_twist hv (p1hu5_tw H.flat hσ D.l) (p1hu5_twInv H.flat hσ D.l)
    (p1hu5_B_Bi D.A D.l) (p1hu5_Bi_B D.A D.l) hGo ⟨⟨hqG, hqG'⟩, ha0⟩
    (hSs.of_subset (p1nsi_isScDomain hGo) fun _ hz => hz.1.1)
    (hSs'.of_subset (p1nsi_isScDomain hGo) fun _ hz => hz.1.2)
    ((p1hu8_P_smooth D).of_subset (p1nsi_isScDomain hGo) (subset_univ _)) hpL
    (fun y hy => ⟨rfl, (hS' y hy.1.2).2⟩) fun y hy =>
      p1kb_twT hle hE hEc h1 F h hr y hy.2 (hS _ hy.1.1)
        (p1kb_rep_Tx hle hE hEc h1 h hr y.down hy.2 (hrep y (hS' y hy.1.2).1))

end Hv

end GWMemoir
