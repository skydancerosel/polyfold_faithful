import GWMemoir.P1Ka3
import GWMemoir.P1BunR12
import GWMemoir.P1Zb9
import GWMemoir.P1Ht11

/-!
# Constant twists: the inclusion of charts, one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72) and
Proposition 3.39 (p. 98), for charts at a twisted centre whose twist is constant.

* `P1kgIncl A B`: the chart `B` is a part of the chart `A`;
* **`p1kg_loc_incl`**: two bundle charts over retracts in the same space, with the same family of
  fibres, where the second retract is the part of the first one in an open set, the objects are
  isomorphic and equal vectors represent the same forms, are comparable;
* `p1kg_geo`: a form in the normal form read along another isomorphism;
* `p1kg_N_obj`: for a constant twist the object of a chart with one node is the untwisted one;
* **`p1kg_N`**: the chart `N_{s,j}` of a family and the chart at the twisted centre with the constant
  twist `c_{s,j}` and the same radius are comparable, with forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The inclusion of a part of a retract -/

section Incl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {X Y : ScBanach}

/-- The constant family of the identity. -/
lemma p1kg_fib_id {G : Set ((parDom V W) 0)} (hG : IsOpen G) :
    P1BvFib (V := V) (W := W) (X := X) (Y := X) G fun _ => ContinuousLinearMap.id ℝ (X 0) where
  sm := ((parDom V W).prodSndOp X).isScSmooth (P1BvFib.dom hG)
  ex := ⟨fun p => p.2, ((parDom V W).prodSndOp X.shift).isScSmooth (P1BvFib.dom hG),
    fun _ _ _ => rfl⟩

variable {O O' : Set ((parDom V W) 0)} {hO : IsScRetract (parDom V W) (univ ×ˢ univ) O} {o₀ : O}
  {hO' : IsScRetract (parDom V W) (univ ×ˢ univ) O'} {o₀' : O'}

/-- **The inclusion of the part of a retract in an open set** is an sc-diffeomorphism between open
sets. -/
theorem p1kg_base_incl {d : ℝ} {ob : ULift.{1} O → StableMap omS2 3 3 d}
    {ob' : ULift.{1} O' → StableMap omS2 3 3 d} {G : Set ((parDom V W) 0)} (hG : IsOpen G)
    (hOG : ∀ x, x ∈ O' ↔ x ∈ O ∧ x ∈ G)
    (hi : ∀ (y : ULift.{1} O) (y' : ULift.{1} O'), y.down.1 = y'.down.1 →
      Nonempty ((ob y).Iso (ob' y')))
    (q : ULift.{1} O) (q' : ULift.{1} O') (hq : q.down.1 = q'.down.1) :
    P1zfLocAt (saUPolyR hO o₀) ob (saUPolyR hO' o₀') ob' q q' := by
  have hid : ∀ {U : Set ((parDom V W) 0)}, IsOpen U → IsScSmooth U fun x : (parDom V W) 0 => x :=
    fun hU => (ScOperator.id (parDom V W)).isScSmooth (p1nsi_isScDomain hU)
  have h1 := p1hk4_smoothOn hO o₀ hO' o₀' (univ_prod_univ) q' hG (hid hG)
    fun x hx hxO => (hOG x).2 ⟨hxO, hx⟩
  have h2 := p1hk4_smoothOn hO' o₀' hO o₀ (univ_prod_univ) q isOpen_univ (hid isOpen_univ)
    fun x _ hxO => ((hOG x).1 hxO).1
  have hqG : q.down.1 ∈ G := hq ▸ ((hOG _).1 q'.down.2).2
  have v1 : ∀ x : ULift.{1} O, x.down.1 ∈ G →
      (p1hk4G q' (fun x : (parDom V W) 0 => x) x).down.1 = x.down.1 := fun x hx =>
    p1hk4G_val (F := fun x : (parDom V W) 0 => x) ((hOG _).2 ⟨x.down.2, hx⟩)
  have v2 : ∀ x : ULift.{1} O',
      (p1hk4G q (fun x : (parDom V W) 0 => x) x).down.1 = x.down.1 := fun x =>
    p1hk4G_val (F := fun x : (parDom V W) 0 => x) ((hOG _).1 x.down.2).1
  have hc : Continuous fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have himg : p1hk4G q' (fun x : (parDom V W) 0 => x) '' {x : ULift.{1} O | x.down.1 ∈ G} =
      (univ : Set (ULift.{1} O')) := by
    refine eq_univ_of_forall fun y => ⟨ULift.up ⟨y.down.1, ((hOG _).1 y.down.2).1⟩,
      ((hOG _).1 y.down.2).2, ?_⟩
    exact ULift.ext _ _ (Subtype.ext (v1 _ ((hOG _).1 y.down.2).2))
  refine ⟨{x | x.down.1 ∈ G}, p1hk4G q' fun x => x, p1hk4G q fun x => x, hG.preimage hc, hqG,
    ULift.ext _ _ (Subtype.ext ((v1 _ hqG).trans hq)), fun x hx => hi _ _ (v1 x hx).symm, ?_⟩
  rw [himg]
  exact ⟨h1, h2, fun _ _ => mem_univ _, fun y _ => by
      change (p1hk4G q (fun x : (parDom V W) 0 => x) y).down.1 ∈ G
      rw [v2]; exact ((hOG _).1 y.down.2).2,
    fun x hx => ULift.ext _ _ (Subtype.ext ((v2 _).trans (v1 x hx))),
    fun y _ => ULift.ext _ _ (Subtype.ext ((v1 _ (by
      rw [v2]; exact ((hOG _).1 y.down.2).2)).trans (v2 y)))⟩

variable {Φ : P1FibFam V} {DB : P1BgBase O Φ} {DB' : P1BgBase O' Φ} {d : ℝ}
  {ob : ULift.{1} O → StableMap omS2 3 3 d}
  {Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop}
  {ob' : ULift.{1} O' → StableMap omS2 3 3 d}
  {Rp' : ∀ y : ULift.{1} O', p1fLU Φ y.down.1.1 → Form E2 (ob' y).dom → Prop}

/-- **The chart `B` is a part of the chart `A`**: the two are comparable at every pair of isomorphic
objects, and every object of `B` is isomorphic to one of `A`. -/
def P1kgIncl {d : ℝ} (A B : P1zbB d) : Prop :=
  P1zbLoc A B ∧ ∀ y : B.O, ∃ x : A.O, Nonempty ((A.ob x).Iso (B.ob y))

/-- **The inclusion of a part of a chart**: the objects are isomorphic, equal vectors represent the
same forms, and the second retract is the part of the first one in an open set.  Then the two bundle
charts are comparable at every pair of isomorphic objects. -/
theorem p1kg_loc_incl (hA : (p1kaB hO o₀ DB ob Rp).Good) (hB : (p1kaB hO' o₀' DB' ob' Rp').Good)
    {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hOG : ∀ x, x ∈ O' ↔ x ∈ O ∧ x ∈ G)
    (hi : ∀ (y : ULift.{1} O) (y' : ULift.{1} O'), y.down.1 = y'.down.1 →
      Nonempty ((ob y).Iso (ob' y')))
    (H : ∀ (y : ULift.{1} O) (y' : ULift.{1} O'), y.down.1 = y'.down.1 →
      ∀ (v : p1fLU Φ y.down.1.1) (w : p1fLU Φ y'.down.1.1), v.1.down = w.1.down →
        (∀ (f : (ob y).Iso (ob' y')) ζ, Rp y v ζ → Rp' y' w (f.symm.φ.pullbackForm ζ)) ∧
          ∀ (f : (ob' y').Iso (ob y)) ζ, Rp' y' w ζ → Rp y v (f.symm.φ.pullbackForm ζ)) :
    P1kgIncl (p1kaB hO o₀ DB ob Rp) (p1kaB hO' o₀' DB' ob' Rp') := by
  -- isomorphic objects lie over the same point
  have hpt : ∀ (y : ULift.{1} O) (y' : ULift.{1} O'), Nonempty ((ob y).Iso (ob' y')) →
      y.down.1 = y'.down.1 := by
    rintro y y' ⟨f⟩
    obtain ⟨g⟩ := hi (ULift.up ⟨y'.down.1, ((hOG _).1 y'.down.2).1⟩) y' rfl
    have h : y = ULift.up ⟨y'.down.1, ((hOG _).1 y'.down.2).1⟩ := hA.inj _ _ ⟨f.trans g.symm⟩
    rw [h]
  refine ⟨?_, fun y' => ⟨ULift.up ⟨y'.down.1, ((hOG _).1 y'.down.2).1⟩, hi _ _ rfl⟩⟩
  rintro (q : ULift.{1} O) (q' : ULift.{1} O') hq
  have hqq := hpt q q' hq
  refine p1ka_locAt_of_halves hA hB (p1kg_base_incl hG hOG hi q q' hqq)
    ⟨G, fun _ => ContinuousLinearMap.id ℝ _, hG, ?_, p1kg_fib_id hG, fun y y' _ hyy => ?_⟩
    ⟨G, fun _ => ContinuousLinearMap.id ℝ _, hG, ((hOG _).1 q'.down.2).2, p1kg_fib_id hG,
      fun y' y _ hyy => ?_⟩
  · rw [hqq]; exact ((hOG _).1 q'.down.2).2
  · have e := hpt y y' hyy
    refine ⟨fun ζ hζ => ?_, fun t ht f v ζ hv => ?_⟩
    · change Φ.P y'.down.1.1 0 ζ = ζ
      rw [← e]; exact hζ
    · exact (H y y' e v (t v) (ht v).symm).1 f ζ hv
  · have e := hpt y y' (hyy.map fun f => f.symm)
    refine ⟨fun ζ hζ => ?_, fun t ht f v ζ hv => ?_⟩
    · change Φ.P y.down.1.1 0 ζ = ζ
      rw [e]; exact hζ
    · exact (H y y' e (t v) v (ht v)).2 f ζ hv

end Incl

/-! ## 2. Forms in the normal form -/

section Geo

/-- **A form in the normal form read along an isomorphism of the objects.** -/
theorem p1kg_geo {X : NodalSurface 3} {c : X.S → p1Conf3} {V : X.S → S2} {d : ℝ}
    {α α' : StableMap omS2 3 3 d} (huniq : ∀ g g' : α.Iso α', g = g') {Ψ : Form E2 X}
    {ζ : Form E2 α.dom} (h : P1hnOut X c V α Ψ ζ) (g : α.Iso α') :
    P1hnInt X c V α' Ψ (g.symm.φ.pullbackForm ζ) :=
  p1hn10_geo huniq (NodalSurface.Iso.refl X) (fun _ => rfl) (fun y =>
    (congrFun (NodalSurface.Iso.pullbackForm_of_eq_id (E := E2) (NodalSurface.Iso.refl X)
      (fun _ => rfl) (fun x => ((p1MobAut (c x)).d (V x)).comp (Ψ x))) y).symm) h g

/-- Isomorphisms between isomorphic objects without automorphisms are unique. -/
lemma p1kg_uniq {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (h : ∀ g : α.Iso α, g = StableMap.Iso.refl _) (g g' : α.Iso α') : g = g' := by
  have h := h (g.trans g'.symm)
  refine StableMap.Iso.ext fun x => ?_
  have h1 : g'.φ.φ.symm (g.φ.φ x) = x := congrArg (fun k => (StableMap.Iso.φ k).φ x) h
  exact (g'.φ.φ.apply_symm_apply (g.φ.φ x)).symm.trans (congrArg g'.φ.φ h1)

lemma p1kg_iso_of_eq {d : ℝ} {α α' : StableMap omS2 3 3 d} (h : α = α') : Nonempty (α.Iso α') := by
  subst h; exact ⟨StableMap.Iso.refl _⟩

/-- The anti-linearity is transported by isomorphisms. -/
lemma p1kg_anti {d : ℝ} {α α' : StableMap omS2 3 3 d} (f : α.Iso α') {ζ : Form E2 α.dom}
    (h : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y) :
    ∀ y, f.symm.φ.pullbackForm ζ y ∈ α'.dom.antiLinearForms jStd (α'.u y) y :=
  p1brc11_anti f.symm h

end Geo

/-! ## 3. Charts with one node -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}

/-- A constant twist read on the glued sphere. -/
lemma p1kg_hfC {T : P1hdTw twoSpheres} {c : p1Conf3} (hT : ∀ y, T.c y = c) (a : ℂ) (y : S2) :
    p1hfC T a y = c := by
  unfold p1hfC
  split_ifs <;> exact hT _

/-- **For a constant twist the object is the one of the untwisted chart.** -/
theorem p1kg_N_obj (hO : P1hfOK hA δ h0 hmono hD D) {c : p1Conf3} (hT : ∀ y, D.A.c y = c) {r : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c r)
    (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff r) (hx : x.1 = x'.1) :
    p1hfObj hO x = p1nfObj D.lab hR x' := by
  obtain ⟨x, hx1⟩ := x
  obtain ⟨x', hx2⟩ := x'
  obtain rfl : x = x' := hx
  by_cases ha0 : x.1 = 0
  · rw [p1hfObj_of_zero hO _ ha0, p1nfObj_of_zero D.lab hR _ ha0]
    have e : p1hfMap0 D.A (p1NEta hA δ h0 hmono hD x.2) =
        p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.2) := funext fun y =>
      congrArg (fun k => p1Mob k (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.2) y)) (hT y)
    have key : ∀ (u u' : twoSpheres.S → S2) (_ : u = u') (h1 h2 h3 h4),
        p1NObj0 D.lab (δ 0) u h1 h2 = p1NObj0 D.lab (δ 0) u' h3 h4 := by
      rintro u _ rfl _ _ _ _; rfl
    exact key _ _ e _ _ _ _
  · rw [p1hfObj_of_ne hO _ ha0, p1nfObj_of_ne D.lab hR _ ha0]
    have e : p1hfMapSa D.A stdCutoff x.1 (p1NEta hA δ h0 hmono hD x.2) =
        p1NMapSa p1NLoc c stdCutoff x.1 (p1NEta hA δ h0 hmono hD x.2) := funext fun y =>
      congrArg (fun k => p1Mob k (p1NGl stdCutoff x.1 (p1NPre p1NLoc
        (p1NEta hA δ h0 hmono hD x.2)) (nodeSa_mobInv (nodeSa_c x.1) y))) (p1kg_hfC hT _ _)
    have key : ∀ (u u' : S2 → S2) (_ : u = u') (g1 g2 : _) (h1 h2 h3 h4),
        p1NObjSa D.lab x.1 ha0 g1 (δ 0) u h1 h2 = p1NObjSa D.lab x.1 ha0 g2 (δ 0) u' h3 h4 := by
      rintro u _ rfl _ _ _ _ _ _; rfl
    exact key _ _ e _ _ _ _ (e ▸ p1hfOK_regSa hO ⟨x, hx1⟩ ha0) (e ▸ p1hfOK_areaSa hO ⟨x, hx1⟩ ha0)

end N

section NW

variable {X : P1zbFam} (HX : P1zbIn X) (s : Fin 3) (j : Fin X.nN) {D : P1hfDat}

set_option maxHeartbeats 1000000 in
/-- **A chart with one node of a family and the chart with the constant twist** at the same centre
are comparable, with forms. -/
theorem p1kg_N (F : P1htFit (A := ntA2 p1mob8CN) p1mob8CT.δ D.r) (hC : F.C = p1mob8CN)
    (hO : P1hfOK p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN D)
    (h1 : ∀ j, (ntA2 p1mob8CN).s0 j = 1) {hG : GlueCharts (ntA2 p1mob8CN)}
    {hσ : P1NSigDisc (ntA2 p1mob8CN)} {hδ0 : 0 < p1mob8CT.δ 0} {ι : Type}
    {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hsub : p1hfOb p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN hG hσ hδ0
      isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)
    (hT : ∀ y, D.A.c y = X.F.cN s j) (hl : D.lab = s) (hr : D.r ≤ X.F.rN s j) :
    P1kgIncl (p1zbW X HX (.N s j)) (p1htBd (haut := haut) F hO h1 hsub).toB := by
  have gA := p1zbW_good HX (.N s j)
  have gB := p1ht_good (haut := haut) F hO h1 hsub
  obtain ⟨C, hAe, hδe, hs0, hL, hE, hrR, hrz, hmain⟩ := F
  dsimp only at hC
  subst hC
  subst hl
  set F : P1htFit (A := ntA2 p1mob8CN) p1mob8CT.δ D.r :=
    ⟨p1mob8CN, hAe, hδe, hs0, hL, hE, hrR, hrz, @hmain⟩
  have hc1 : Continuous fun x : (parDom ℂ (p1NEuSc p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    p1mob9_hDN)) 0 => ‖x.1‖ := continuous_fst.norm
  have hc2 : Continuous fun x : (parDom ℂ (p1NEuSc p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    p1mob9_hDN)) 0 => ‖x.2‖ := continuous_snd.norm
  refine p1kg_loc_incl
    (Rp := fun y v ζ => (p1bz12N X.NF HX.choose HX.choose_spec D.lab j (X.hrN D.lab j) y).Rep v ζ)
    (Rp' := fun y v ζ => (p1htAt F hO y.down).Rep v ζ) gA gB
    (G := {x | ‖x.1‖ < D.s} ∩ {x | ‖x.2‖ < D.r})
    ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const))
    (fun x => ?_) (fun y y' hy => ?_) fun y y' hy v w hvw => ?_
  · constructor
    · rintro ⟨h2, h3⟩
      obtain ⟨m1, m2, m3⟩ := (mem_p1NO _ _ _ _ _ _ _ _ _).1 h2
      exact ⟨(mem_p1NO _ _ _ _ _ _ _ _ _).2 ⟨m1, m2, m3.trans_le hr⟩, h3, m3⟩
    · rintro ⟨h2, h3, m3⟩
      obtain ⟨m1, m2, -⟩ := (mem_p1NO _ _ _ _ _ _ _ _ _).1 h2
      exact ⟨(mem_p1NO _ _ _ _ _ _ _ _ _).2 ⟨m1, m2, m3⟩, h3⟩
  · exact p1kg_iso_of_eq (p1kg_N_obj hO hT (X.F.hRN D.lab j) y'.down y.down hy.symm).symm
  · obtain ⟨⟨y, hy1⟩⟩ := y
    obtain ⟨⟨y', hy2⟩⟩ := y'
    obtain rfl : y = y' := hy
    obtain rfl : v = w := Subtype.ext (ULift.ext _ _ hvw)
    have hTc : D.A.c = fun _ => X.F.cN D.lab j := funext hT
    have hTa : p1hfC D.A y.1 = fun _ => X.F.cN D.lab j := funext (p1kg_hfC hT y.1)
    have hfix : (v.1.down : (ntFib p1mob8CN) 0) =
        p1b3Rho p1mob8CN (fun _ => y.1) 0 v.1.down := (p1htRd_fix F ⟨y, hy2⟩ v).symm
    constructor
    · intro f ζ hv
      have hu := p1kg_uniq (α' := p1hfObj hO ⟨y, hy2⟩) (gA.rigid (ULift.up ⟨y, hy1⟩))
      obtain ⟨m1, G, -, m3, m4⟩ := p1brc12_N_out X.NF HX.choose HX.choose_spec
        (x := ULift.up ⟨y, hy1⟩) (X.hrN D.lab j) hv
      refine p1ka3_in F hO ⟨y, hy2⟩ v.1.down v _ hfix ⟨p1kg_anti f m1, fun ha => ?_, fun ha => ?_⟩
      · obtain ⟨hz, k⟩ := m4.zero ha
        exact ⟨hz, G, m3, by rw [hTc]; exact p1kg_geo hu k f⟩
      · obtain ⟨hz, k⟩ := m4.ne ha
        exact ⟨hz, G, m3, by rw [hTa]; exact p1kg_geo hu k f⟩
    · intro f ζ hv
      have hu := p1kg_uniq (α' := (p1zbW X HX (.N D.lab j)).ob (ULift.up ⟨y, hy1⟩))
        (gB.rigid (ULift.up ⟨y, hy2⟩))
      obtain ⟨m1, m2⟩ := p1ka3_out F hO ⟨y, hy2⟩ v ζ hv
      by_cases ha : y.1 = 0
      · obtain ⟨hz, G, -, m3, m4⟩ := m2.zero ha
        rw [hTc] at m4
        have k := p1kg_geo hu m4 f
        exact p1brc12_N_int X.NF HX.choose HX.choose_spec (x := ULift.up ⟨y, hy1⟩)
          (X.hrN D.lab j) (V := v.1.down) hfix m3 (p1kg_anti f m1)
          ⟨fun _ _ => k, fun h => absurd ha h⟩
      · obtain ⟨hz, G, -, m3, m4⟩ := m2.ne ha
        rw [hTa] at m4
        have k := p1kg_geo hu m4 f
        exact p1brc12_N_int X.NF HX.choose HX.choose_spec (x := ULift.up ⟨y, hy1⟩)
          (X.hrN D.lab j) (V := v.1.down) hfix m3 (p1kg_anti f m1)
          ⟨fun h => absurd h ha, fun _ _ => k⟩

end NW

end GWMemoir
