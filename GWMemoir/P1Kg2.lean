import GWMemoir.P1Kg1
import GWMemoir.P1Kb5
import GWMemoir.P1BunWa8
import GWMemoir.P1BunY14

/-!
# The charts at triple points of the small families and the charts with a constant twist

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.12.

* `p1kg_atZ_out`, `p1kg_atZ_in`, `p1kg_atN_out`, `p1kg_atN_in`: the relation "the vector represents
  the form" in one normal form, read as `ζ = dM_c ∘ (Γ_η F)`;
* `p1kg_T_int`, `p1kg_T_of`: the forms of a chart at a triple point of a small family and those of a
  chart with a constant twist, along an isomorphism of the objects;
* `p1kg_T_obj`: for a constant twist the object is the one of the untwisted chart;
* **`p1kg_T`**: the two charts at the same centre are comparable, with forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The relations in one normal form -/

section Rel

variable {C : NTChart sphTree2 ntCentre2} {c : p1Conf3} {a : ℂ} {η : Section E2 twoSpheres}
  {w : (ntFib C) 0}

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- Over `a = 0`: the form is `dM_c ∘ (Γ_η F)` with `F` represented by the vector. -/
lemma p1kg_atZ_out (hL : C.L = p1NLoc) {ζ : Form E2 sphTree2.X} (h : P1bwtAtZ C c η w ζ) :
    ∃ F : Form E2 twoSpheres, IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
      repC (F : Form E2 sphTree2.X) w.1 ∧
      ∀ y : S2 ⊕ S2, ζ y = ((p1MobAut c).d (p1bxPre η y)).comp (p1bucOm η F y) := by
  obtain ⟨F, hF, hFa, hFr⟩ := p1bwt_atZ_nu (U := w) hL (c := c) (η := η) h.1
  exact ⟨F, hFa, hFr h.2, fun y => (hF y).trans (p1brc12_LZ hL c η F y)⟩

/-- The converse. -/
lemma p1kg_atZ_in (hL : C.L = p1NLoc) {ζ : Form E2 sphTree2.X} {F : Form E2 twoSpheres}
    (hz : ∀ y : S2 ⊕ S2, ζ y ∈ sphTree2.X.antiLinearForms jStd (p1Mob c (p1bxPre η y)) y)
    (hr : repC (F : Form E2 sphTree2.X) w.1)
    (h : ∀ y : S2 ⊕ S2, ζ y = ((p1MobAut c).d (p1bxPre η y)).comp (p1bucOm η F y)) :
    P1bwtAtZ C c η w ζ :=
  ⟨fun z => (congrArg (fun q : S2 => ζ z ∈ sphTree2.X.antiLinearForms jStd q z)
      (p1bwt_ex hL c η z)).mpr (hz z),
    p1bwt_repZ_of hL (fun z => (h z).trans (p1brc12_LZ hL c η F z).symm) hr⟩

/-- Over `a ≠ 0`: the form is `dM_c ∘ (Γ^a_η F)` with `F` represented by the vector. -/
lemma p1kg_atN_out (ha : a ∈ t4kΛ) {ξ : Form E2 sphere3}
    (h : P1bwtAtN C c a η w (zwPull (t4kM a).symm ξ)) :
    ∃ F : Form E2 twoSpheres, IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
      repC (F : Form E2 sphTree2.X) w.1 ∧
      ∀ z : S2, ξ z = ((p1MobAut c).d (p1NGl stdCutoff a (p1bxPre η) z)).comp
        (p1bucPf a (p1bxPre η) (p1bucOm η F) z) := by
  refine ⟨_, p1bx_B_anti ha _ _ (p1bx_Pl_anti _ _ h.1), h.2 ha, fun y => ?_⟩
  have e : zwPull (t4kM a) (zwPull (t4kM a).symm ξ) = ξ := p1bu1_pull_symm_pull (t4kM a).symm ξ
  refine (congrFun e y).symm.trans ((p1brc12_Pl η (p1MobAut c) _ y).trans ?_)
  refine congrArg (fun T : E2 →L[ℝ] E2 => ((p1MobAut c).d (p1bu1G a η y)).comp T) ?_
  rw [← p1buc6_WP ha.2, p1bxWP, dif_pos ha, P1Bu1Tr.HB _ ha]

/-- The converse, for the vector `ρ_a w`. -/
lemma p1kg_atN_in (ha : a ∈ t4kΛ) (hs0 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    {v : (ntFib C) 0} (hv : v = p1b3Rho C (fun _ => a) 0 w)
    {ξ : Form E2 sphere3} {F : Form E2 twoSpheres}
    (hz : ∀ y : S2, zwPull (t4kM a).symm ξ y ∈ sphere3.antiLinearForms jStd
      (p1bz12U a η (p1MobAut c) y) y)
    (hr : repC (F : Form E2 sphTree2.X) w.1)
    (h : ∀ z : S2, ξ z = ((p1MobAut c).d (p1NGl stdCutoff a (p1bxPre η) z)).comp
        (p1bucPf a (p1bxPre η) (p1bucOm η F) z)) :
    P1bwtAtN C c a η v (zwPull (t4kM a).symm ξ) := by
  refine ⟨hz, fun _ => ?_⟩
  have e0 : zwPull (t4kM a) (zwPull (t4kM a).symm ξ) = ξ := p1bu1_pull_symm_pull (t4kM a).symm ξ
  have e : p1bz12Pl η (p1MobAut c) a (zwPull (t4kM a).symm ξ) =
      (p1bu1TrN ha η (p1bu1_hU _)).H F := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun w => ?_
    have h1 := (p1brc12_Pl η (p1MobAut c) (zwPull (t4kM a).symm ξ) y).symm.trans
      ((congrFun e0 y).trans (h y))
    have h0 : (p1bu1TrN ha η (p1bu1_hU _)).H F = p1bucPf a (p1bxPre η) (p1bucOm η F) :=
      (dif_pos ha : p1bxWP a η F = _).symm.trans (p1buc6_WP ha.2 _ _)
    have h2 := congrArg (fun T : E2 →L[ℝ] E2 => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1MobAut c).ψ ((p1MobAut c).φ (p1bu1G a η y)) : E2 →L[ℝ] E2) (T w)) h1
    exact ((p1MobAut c).dψ_d _ _).symm.trans (h2.trans (((p1MobAut c).dψ_d _ _).trans
      (congrArg (fun T : Form E2 sphere3 => T y w) h0.symm)))
  have h3 := p1bz11_BH_rep ha η (p1bu1_hU _) C hs0 hs (F := F) hr
  rw [← e, ← hv] at h3
  exact h3

end Rel

/-! ## 2. The forms of the charts at a triple point -/

section TRel

variable {C : NTChart sphTree2 ntCentre2} {c : p1Conf3} {T : P1hdTw twoSpheres}
  {a l κ : ℂ} {η : Section E2 twoSpheres} {w v : (ntFib C) 0} {d : ℝ}
  {α α' : StableMap omS2 3 3 d} {ζ : Form E2 α.dom}

/-- The marked points on the ghost sphere, in the two forms. -/
lemma p1kg_tcMT (hl : l ≠ 0) (hκ : κ ≠ 0) : (fun i => p1ttU (p1tcMT l κ i)) = p1kbG l κ := by
  obtain ⟨m0, m1, m2⟩ := p1tcMT_U hl hκ
  funext i
  fin_cases i
  · exact m0
  · exact m1
  · exact m2

/-- From the untwisted chart to the chart with a constant twist. -/
lemma p1kg_T_int (hL : C.L = p1NLoc) (hl : l ≠ 0) (hκ : κ ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hT : ∀ y, T.c y = c) (hu : ∀ g g' : α.Iso α', g = g')
    (h : P1bwtOut C c a η (p1tcMT l κ) α w ζ) (g : α.Iso α') :
    P1kbInt C T (p1kbZ l κ) (p1kbQ a l κ) a η w α' (g.symm.φ.pullbackForm ζ) := by
  have hm := p1kg_tcMT hl hκ
  have hTc : T.c = fun _ => c := funext hT
  have hTa : p1hfC T a = fun _ => c := funext (p1kg_hfC hT a)
  have hZ : (fun i => (Sum.inr (p1ttU (p1tcMT l κ i)) : S2 ⊕ S2)) = p1kbZ l κ :=
    funext fun i => congrArg Sum.inr (congrFun hm i)
  have hQ : (fun i => p1ng1Inv (nodeSa_c a) (p1ttU (p1tcMT l κ i))) = p1kbQ a l κ :=
    funext fun i => congrArg (p1ng1Inv (nodeSa_c a)) (congrFun hm i)
  refine ⟨fun ha0 => ?_, fun ha0 => ?_⟩
  · obtain ⟨hz, f, h1, h2⟩ := h.zero ha0
    obtain ⟨F, -, h3, h4⟩ := p1kg_atZ_out hL h2
    have k : P1hnOut (p1NDomM _ hz) (fun _ => c) (p1bxPre η) α (p1bucOm η F) ζ := ⟨f, h1, h4⟩
    have k' := p1kg_geo hu k g
    rw [hTc]
    clear k h4 h1 h2 f
    revert hz
    rw [hZ]
    exact fun hz k' => ⟨hz, F, h3, k'⟩
  · obtain ⟨hz, f, h1, h2⟩ := h.ne ha0
    obtain ⟨F, -, h3, h4⟩ := p1kg_atN_out ⟨ha0, ha⟩ h2
    have k : P1hnOut (p1nmSph _ hz) (fun _ => c) (p1NGl stdCutoff a (p1bxPre η)) α
      (p1bucPf a (p1bxPre η) (p1bucOm η F)) ζ := ⟨f, h1, h4⟩
    have k' := p1kg_geo hu k g
    rw [hTa]
    clear k h4 h1 h2 f
    revert hz
    rw [hQ]
    exact fun hz k' => ⟨hz, F, h3, k'⟩

/-- The anti-linearity on the sphere model of `S_a`. -/
lemma p1kg_antiN {Q : Fin 3 → S2} {hQ : Injective Q} (f : (p1nmSph _ hQ).Iso α.dom)
    (hf : ∀ y : S2, α.u (f.φ y) = p1Mob c (p1NGl stdCutoff a (p1bxPre η) y))
    (hz : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y) (y : S2) :
    zwPull (t4kM a).symm (f.pullbackForm ζ) y ∈ sphere3.antiLinearForms jStd
      (p1bz12U a η (p1MobAut c) y) y := by
  refine p1by_push_anti (t4kM a) (p1bu1_holo_M a)
    (u := fun y => p1Mob c (p1NGl stdCutoff a (p1bxPre η) y)) (fun y => ?_) (fun y => ?_) y
  · rw [p1bz12U, (t4kM a).symm_apply_apply]; rfl
  · have := f.pullbackForm_mem jStd (hz (f.φ y))
    rwa [hf] at this

/-- A form which is anti-linear after an isomorphism is anti-linear. -/
lemma p1kg_anti_nf {Y : NodalSurface 3} (f : Y.Iso α.dom) {U : Y.S → S2}
    (hf : ∀ y, α.u (f.φ y) = U y)
    (h : ∀ y, f.pullbackForm ζ y ∈ Y.antiLinearForms jStd (U y) y) (y : α.dom.S) :
    ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y := by
  have e0 : f.φ (f.symm.φ y) = y := f.φ.apply_symm_apply y
  have e : f.symm.pullbackForm (f.pullbackForm ζ) = ζ :=
    (NodalSurface.Iso.pullbackForm_trans _ _ ζ).symm.trans
      (NodalSurface.Iso.pullbackForm_of_eq_id (f.symm.trans f)
        (fun x => f.φ.apply_symm_apply x) ζ)
  have k := f.symm.pullbackForm_mem jStd (h (f.symm.φ y))
  rw [e, ← hf, e0] at k
  exact k

/-- The forms of the untwisted chart are anti-linear. -/
lemma p1kg_out_anti (hL : C.L = p1NLoc) {m : Fin 3 → ℂ} (h : P1bwtOut C c a η m α w ζ)
    (y : α.dom.S) : ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y := by
  by_cases ha0 : a = 0
  · obtain ⟨hz, f, h1, h2⟩ := h.zero ha0
    exact p1kg_anti_nf f h1 (fun y => (congrArg (fun q : S2 =>
      f.pullbackForm ζ y ∈ sphTree2.X.antiLinearForms jStd q y)
        (p1bwt_ex hL c η y)).mp (h2.1 y)) y
  · obtain ⟨hz, f, h1, h2⟩ := h.ne ha0
    refine p1kg_anti_nf f h1 (fun y => ?_) y
    have k := p1by_push_anti (t4kM a).symm
      (zr_holo_symm (X := sphere3) (N := t4kM a) (p1bu1_holo_M a))
      (u' := fun y => p1Mob c (p1NGl stdCutoff a (p1bxPre η) y)) (fun y => rfl) h2.1 y
    have e : zwPull (t4kM a).symm.symm (zwPull (t4kM a).symm (f.pullbackForm ζ)) =
      f.pullbackForm ζ := p1bu1_pull_symm_pull (t4kM a).symm _
    rw [e] at k
    exact k

/-- From the chart with a constant twist to the untwisted chart. -/
lemma p1kg_T_of (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1) (hs : a ≠ 0 → ‖a‖ < ntSpA1 C)
    (hl : l ≠ 0) (hκ : κ ≠ 0)
    (ha : ‖a‖ < 1 / 2) (hT : ∀ y, T.c y = c) (hu : ∀ g g' : α.Iso α', g = g')
    (hfix : p1b3Rho C (fun _ => a) 0 w = w)
    (hz : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y)
    (h : P1kbOut C T (p1kbZ l κ) (p1kbQ a l κ) a η w α ζ) (g : α.Iso α') :
    P1bwtInt C c a η (p1tcMT l κ) α' w (g.symm.φ.pullbackForm ζ) := by
  have hm := p1kg_tcMT hl hκ
  have hTc : T.c = fun _ => c := funext hT
  have hTa : p1hfC T a = fun _ => c := funext (p1kg_hfC hT a)
  have hZ : (fun i => (Sum.inr (p1ttU (p1tcMT l κ i)) : S2 ⊕ S2)) = p1kbZ l κ :=
    funext fun i => congrArg Sum.inr (congrFun hm i)
  have hQ : (fun i => p1ng1Inv (nodeSa_c a) (p1ttU (p1tcMT l κ i))) = p1kbQ a l κ :=
    funext fun i => congrArg (p1ng1Inv (nodeSa_c a)) (congrFun hm i)
  have hz' := p1kg_anti g hz
  refine ⟨fun ha0 => ?_, fun ha0 => ?_⟩
  · obtain ⟨hz0, F, -, h3, h4⟩ := h.zero ha0
    rw [hTc] at h4
    have k := p1kg_geo hu h4 g
    rw [hZ]
    intro hz1 f hf
    refine p1kg_atZ_in hL (fun y => ?_) h3 (k f hf)
    have := f.pullbackForm_mem jStd (hz' (f.φ y))
    rwa [hf y] at this
  · obtain ⟨hz0, F, -, h3, h4⟩ := h.ne ha0
    rw [hTa] at h4
    have k := p1kg_geo hu h4 g
    rw [hQ]
    intro hz1 f hf
    exact p1kg_atN_in ⟨ha0, ha⟩ hs0 (hs ha0) hfix.symm (p1kg_antiN f hf hz') h3 (k f hf)

end TRel

/-! ## 3. Charts at a triple point -/

section TW

variable {X : P1zbFam} (HX : P1zbIn X) (j : Fin X.nT) {D : P1hgDat}

/-- **For a constant twist the object is the one of the untwisted chart.** -/
theorem p1kg_T_obj (hle : P1NBLe p1mob8CT) (hE : P1TripObjE0 p1mob8CT)
    (h : P1hgOK (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
      (p1nb_dense p1mob8CT) D) (hT : ∀ y, D.A.c y = X.F.cT j) (hl : D.l = X.F.lT j)
    (hκ : D.κ₀ = X.F.κT j) (x : p1hgO p1mob8CT isCutoff_stdCutoff D)
    (x' : (p1gbΨ X.F HX.choose HX.choose_spec (.T j)).O) (hx : x.1 = x'.down.1) :
    p1hyOb hle hE h x = p1bz7Ob X.F (.T j) x' := by
  obtain ⟨x, hx1⟩ := x
  obtain ⟨⟨x', hx2⟩⟩ := x'
  obtain rfl : x = x' := hx
  have hk : D.κ₀ + x.1.1 = X.F.κT j + x.1.1 := by rw [hκ]
  have h2 := p1tuLam (X.F.hΛT j) (p1t1In ⟨x, hx2⟩)
  change p1hgObj h (p1hgParC hle hE ⟨x, hx1⟩) = p1TripObjF h2 (X.F.hRT j)
    (p1toPt p1mob8CT hle isCutoff_stdCutoff (p1tuPt (p1t1In ⟨x, hx2⟩)) (p1tuPt_lt (p1t1In ⟨x, hx2⟩)))
  have hfg : ∀ (α α' : StableMap omS2 5 3 (p1mob8CT.δ 0)) (_ : α = α') (s s'),
      α.forgetMarked p1TripLab s = α'.forgetMarked p1TripLab s' := by
    rintro α _ rfl _ _; rfl
  by_cases ha0 : x.1.2 p1nbJ = 0
  · rw [p1hgObj_of_zero h _ ha0]
    refine hfg _ _ (Eq.trans ?_ (p1TripObj_of_zero h2 (X.F.hRT j) _ ha0).symm) _ _
    have e : p1hfMap0 D.A (p1NEta (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
          (p1nb_dense p1mob8CT) (p1nbIncl p1mob8CT hle x.2)) =
        p1NMap0 p1NLoc (X.F.cT j) (p1NEta (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
          p1mob8CT.hmono (p1nb_dense p1mob8CT) (p1nbIncl p1mob8CT hle x.2)) := funext fun y =>
      congrArg (fun k => p1Mob k (p1NPre p1NLoc _ y)) (hT y)
    have key : ∀ (l l' κ κ' : ℂ) (h : P1TripLam l κ) (h' : P1TripLam l' κ') (_ : l = l')
        (_ : κ = κ') (u u' : twoSpheres.S → S2) (_ : u = u') (h1 h2 h3 h4),
        p1toObj0 h (p1mob8CT.δ 0) u h1 h2 = p1toObj0 h' (p1mob8CT.δ 0) u' h3 h4 := by
      rintro l _ κ _ _ _ rfl rfl u _ rfl _ _ _ _; rfl
    exact key _ _ _ _ _ _ hl hk _ _ e _ _ _ _
  · rw [p1hgObj_of_ne h _ ha0]
    refine hfg _ _ (Eq.trans ?_ (p1TripObj_of_ne h2 (X.F.hRT j) _ ha0).symm) _ _
    have e : p1hfMapSa D.A stdCutoff (x.1.2 p1nbJ) (p1NEta (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ
          p1mob8CT.h0 p1mob8CT.hmono (p1nb_dense p1mob8CT) (p1nbIncl p1mob8CT hle x.2)) =
        p1NMapSa p1NLoc (X.F.cT j) stdCutoff (x.1.2 p1nbJ) (p1NEta (p1nb_isStdNeck p1mob8CT)
          p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono (p1nb_dense p1mob8CT)
            (p1nbIncl p1mob8CT hle x.2)) := funext fun y =>
      congrArg (fun k => p1Mob k (p1NGl stdCutoff _ (p1NPre p1NLoc _)
        (nodeSa_mobInv (nodeSa_c (x.1.2 p1nbJ)) y))) (p1kg_hfC hT _ _)
    have key : ∀ (l l' κ κ' : ℂ) (h : P1TripLam l κ) (h' : P1TripLam l' κ') (_ : l = l')
        (_ : κ = κ') (g1 g2 : _) (u u' : S2 → S2) (_ : u = u') (h1 h2 h3 h4),
        p1toObjSa h ha0 g1 (p1mob8CT.δ 0) u h1 h2 = p1toObjSa h' ha0 g2 (p1mob8CT.δ 0) u' h3 h4 := by
      rintro l _ κ _ _ _ rfl rfl _ _ u _ rfl _ _ _ _; rfl
    exact key _ _ _ _ _ _ hl hk _ _ _ _ e _ _ _ _

set_option maxHeartbeats 1000000 in
/-- **A chart at a triple point of a family and the chart with the constant twist** at the same
centre are comparable, with forms. -/
theorem p1kg_T (F : P1hyFit p1mob8CT D) (hle : P1NBLe p1mob8CT) (hE : P1TripObjE0 p1mob8CT)
    (h1 : ∀ j, (ntA2 p1mob8CT).s0 j = 1)
    (h : P1hgOK (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
      (p1nb_dense p1mob8CT) D) {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (p1mob8CT.δ 0))}
    (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
    (hs : p1hgOb p1mob8CT hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)
    (hT : ∀ y, D.A.c y = X.F.cT j) (hl : D.l = X.F.lT j)
    (hκ : D.κ₀ = X.F.κT j) (hr : D.r ≤ X.F.rT j) (hb : ball D.κ₀ D.t ⊆ X.F.ΛT j)
    (hsρ : D.s ≤ X.F.ρT j) :
    P1kgIncl (p1zbW X HX (.T j)) (p1hyBd F hle hE h1 h haut hs).toB := by
  have gA := p1zbW_good HX (.T j)
  have gB := p1hyBd_good F hle hE h1 h haut hs
  have hc1 : Continuous fun x : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc p1mob8CT)) 0 =>
    x.1.1 := continuous_fst.fst
  have hc2 : Continuous fun x : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc p1mob8CT)) 0 =>
    ‖x.1.2‖ := continuous_fst.snd.norm
  have hc3 : Continuous fun x : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc p1mob8CT)) 0 =>
    ‖x.2‖ := continuous_snd.norm
  refine p1kg_loc_incl
    (Rp := fun y v ζ => (p1bz13T X.TF HX.choose HX.choose_spec j (X.hrT j) y).Rep v ζ)
    (Rp' := fun y v ζ => (p1hyAt F hle hE h y.down).Rep v ζ) gA gB
    (G := {x | D.κ₀ + x.1.1 ∈ ball D.κ₀ D.t} ∩ ({x | ‖x.1.2‖ < D.s} ∩ {x | ‖x.2‖ < D.r}))
    ((isOpen_ball.preimage (continuous_const.add hc1)).inter
      ((isOpen_lt hc2 continuous_const).inter (isOpen_lt hc3 continuous_const)))
    (fun x => ?_) (fun y y' hy => ?_) fun y y' hy v w hvw => ?_
  · constructor
    · rintro ⟨⟨m1, ⟨m2, m3⟩, m4⟩, m5⟩
      have m1' : X.F.κT j + x.1.1 ∈ X.F.ΛT j := by rw [← hκ]; exact hb m1
      exact ⟨⟨⟨m1', ⟨m2, lt_of_lt_of_le m3 hr⟩, m4⟩, lt_of_lt_of_le m5 hsρ⟩, m1, m5, m3⟩
    · rintro ⟨⟨⟨-, ⟨m2, -⟩, m4⟩, -⟩, m1, m5, m3⟩
      exact ⟨⟨m1, ⟨m2, m3⟩, m4⟩, m5⟩
  · exact p1kg_iso_of_eq (p1kg_T_obj HX j hle hE h hT hl hκ y'.down y hy.symm).symm
  · obtain ⟨⟨y, hy1⟩⟩ := y
    obtain ⟨⟨y', hy2⟩⟩ := y'
    obtain rfl : y = y' := hy
    obtain rfl : v = w := Subtype.ext (ULift.ext _ _ hvw)
    have hlam := p1tuLam (X.F.hΛT j) (p1t1In ⟨y, hy1⟩)
    have hl0 : X.F.lT j ≠ 0 := p1tco_lam_ne_zero hlam
    have hκ0 : X.F.κT j + y.1.1 ≠ 0 := hlam.1
    have hk : p1kbK D y = X.F.κT j + y.1.1 := by rw [p1kbK, hκ]
    have ha := p1bwT_half HX.choose HX.choose_spec j (ULift.up ⟨y, hy1⟩)
    have hsp : ‖y.1.2 p1nbJ‖ < ntSpA1 p1mob8CT :=
      (norm_le_pi_norm _ p1nbJ).trans_lt (p1hy_mem_O hy2).1
    have hfix : p1b3Rho p1mob8CT (fun _ => y.1.2 p1nbJ) 0 v.1.down = v.1.down :=
      p1bz13T_fix X.TF HX.choose HX.choose_spec j (ULift.up ⟨y, hy1⟩) v
    constructor
    · intro f ζ hv
      have hu := p1kg_uniq (α' := p1hyOb hle hE h ⟨y, hy2⟩) (gA.rigid (ULift.up ⟨y, hy1⟩))
      have k := p1bwt_T_out X.TF HX.choose HX.choose_spec (X.hrT j) hv
      refine p1kb5_in F hle hE h ⟨y, hy2⟩ v.1.down v _ hfix.symm
        ⟨p1kg_anti f (p1kg_out_anti F.hL k), ?_⟩
      have k' := p1kg_T_int F.hL hl0 hκ0 ha hT hu k f
      rw [← hk, ← hl] at k'
      exact k'
    · intro f ζ hv
      have hu := p1kg_uniq (α' := (p1zbW X HX (.T j)).ob (ULift.up ⟨y, hy1⟩))
        (gB.rigid (ULift.up ⟨y, hy2⟩))
      obtain ⟨m1, m2⟩ := p1kb5_out F hle hE h ⟨y, hy2⟩ v ζ hv
      rw [hk, hl] at m2
      exact p1bwt_T_int X.TF HX.choose HX.choose_spec (X.hrT j)
        (p1kg_T_of F.hL F.hs0 (fun _ => hsp) hl0 hκ0 ha hT hu hfix m1 m2 f)

end TW

end GWMemoir
