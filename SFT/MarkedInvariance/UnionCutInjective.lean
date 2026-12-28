import SFT.MarkedInvariance.UnionCutMaps
import SFT.Invariance.UnionNodeInjective
import SFT.Marked.FloorInjective

/-!
# A building near a union is determined by its two parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 18.3.

Let `F` be a system of compatible charts at a building with one floor and at parts of it.

* `PreChart.Part.exists_glueAt_varb`: the glued map of the part is the restriction of the glued map of the building, with one shift.
* `UnionSetup.var_eq_of_gb`: if two parts cover the building and have a common point, then two variations with the same restrictions to both parts are equal. The gluing parameters and the deformation parameters are those of the parts; the shifts of the two parts agree at a common point, and the level of the floor is fixed.
* **`UnionCuts.eventually_eq_of_cuts`**: near `x` an object `y` is determined by `cutAt 0 y` and `cutAt 1 y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace PreChart.Part

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

/-- **The glued map of the part** is the restriction of the glued map of the building, with one shift. -/
theorem exists_glueAt_varb {u : (D.chart S).Var 0} (hu : u ∈ 𝔮.varbDom S S') (hr : ∀ m, ((D.chart S).var u).1.1 m = 0) :
    ∃ c : ℝ, ∀ y, e y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar ((D.chart S).var u).1) → y ∉ C.punct →
      glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero (𝔮.varb S S' u).1 y = tShift c (glueAt β D.𝓕.𝔅 L D.agrees_zero ((D.chart S).var u).1 (e y)) := by
  have hp := (D.chart S).var_mem hu.1
  have hd := ChartData.mem_glueDom hp
  have hU : 𝔮.res ((D.chart S).var u) ∈ (𝔮.D'.chart S').retr.U := hu.2
  have hdom : ∀ y, e y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar ((D.chart S).var u).1) → y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res ((D.chart S).var u)).1) := fun y hy => ((𝔮.glueEmb hd hr).mem_dom_iff y).1 hy
  have hg : gluePar ((𝔮.D'.chart S').toLevel (𝔮.res ((D.chart S).var u))).1 = gluePar (𝔮.res ((D.chart S).var u)).1 := gluePar_floor 𝔮.top rfl
  refine ⟨(𝔮.D'.chart S').lam 0 - (𝔮.D'.chart S').level (𝔮.res ((D.chart S).var u)) 0, fun y hy hy' => ?_⟩
  have e1 := (ChartData.glueAt_retr (X := 𝔮.D'.chart S') hU (𝔮.sat_toLevel_res hp) 𝔮.D'.agrees_zero (fun w hw hw' => by
    have hw2 : w ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res ((D.chart S).var u)).1) := hg ▸ hw
    have h1 := 𝔮.glueAt_toLevel_res (S' := S') ((D.chart S).var u) hw2 hw'
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) h1).mpr (𝔮.glueAt_res_mem hp hr hw2 hw')) (hg.symm ▸ hdom y hy) hy').trans (𝔮.glueAt_toLevel_res ((D.chart S).var u) (hdom y hy) hy')
  exact e1.trans (congrArg (tShift _) (𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hd hr (hdom y hy) hy'))

end PreChart.Part

/-- The gluing parameters depend only on those at the nodes, if there are no interfaces. -/
theorem glPar_congr_of_top {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} (ht : B.top = 0) {x x' : (GSp δ hB N) 0} (h : x.2.1 = x'.2.1) : glPar x = glPar x' := by
  have i1 : IsEmpty (IfacePair B) := isEmpty_ifacePair hB ht
  funext p
  have h1 : ¬ ∃ z : IfacePair B, s(z.1.1, z.1.2) = p := fun ⟨z, _⟩ => i1.false z
  simp only [glPar, dif_neg h1, h]

namespace UnionSetup

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒦 : Type} {F : UnionSetup a x 𝒦} {U : Set (F.X.Var 0)}

variable (F) in
/-- Two parts with a common point have a common point off the discs, which is no puncture. -/
theorem exists_common_offDiscs (k k' : 𝒦) (hc : (range (F.e k) ∩ range (F.e k')).Nonempty) : ∃ z ∈ F.X.offDiscs, z ∉ F.B.punct ∧ z ∈ range (F.e k) ∧ z ∈ range (F.e k') := by
  suffices h : (F.X.offDiscs ∩ (range (F.e k) ∩ range (F.e k'))).Nonempty by
    obtain ⟨z, hz⟩ := h
    have h1 : F.X.offDiscs ∩ (range (F.e k) ∩ range (F.e k')) ∈ 𝓝 z := (F.X.isOpen_offDiscs.inter ((F.𝔮 k).agree.emb.emb.isOpen_range.inter (F.𝔮 k').agree.emb.emb.isOpen_range)).mem_nhds hz
    have i1 : (𝓝[≠] z).NeBot := NodedSurface.neBot_ne (NodedSurface.sigma F.Y) z
    have h2 : ∀ᶠ y in 𝓝[≠] z, y ∉ (endSystem δ F.X.hB).pts := by
      have h3 : IsClosed ((endSystem δ F.X.hB).pts \ {z}) := ((endSystem δ F.X.hB).finite_pts.subset sdiff_subset).isClosed
      filter_upwards [nhdsWithin_le_nhds (h3.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with y h4 h5 h6
      exact h4 ⟨h6, h5⟩
    obtain ⟨y, h3, h4⟩ := (@Filter.Eventually.exists _ _ _ i1 (h2.and (nhdsWithin_le_nhds h1)))
    exact ⟨y, h4.1, fun h5 => h3 ((mem_pts_iff F.X.hB).2 (Or.inl h5)), h4.2⟩
  have hcl : ∀ k, IsClopen (range (F.e k)) := fun k => ⟨(isCompact_range (F.𝔮 k).agree.emb.emb.continuous).isClosed, (F.𝔮 k).agree.emb.emb.isOpen_range⟩
  obtain ⟨⟨c, y⟩, hz⟩ := hc
  let 𝒟 := (F.X.𝓕.S.G c).𝒟
  have h0 : Continuous fun y : (F.X.Y c).S => (⟨c, y⟩ : (NodedSurface.sigma F.Y).S) := continuous_sigmaMk (σ := fun c => (F.Y c).S) (i := c)
  have hI : IsClopen ((fun y : (F.X.Y c).S => (⟨c, y⟩ : (NodedSurface.sigma F.Y).S)) ⁻¹' (range (F.e k) ∩ range (F.e k'))) := IsClopen.preimage ((hcl k).inter (hcl k')) h0
  by_cases hu : y ∈ 𝒟.union
  · obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 hu
    have h1 : 𝒟.pt x 1 ∈ ((fun y : (F.X.Y c).S => (⟨c, y⟩ : (NodedSurface.sigma F.Y).S)) ⁻¹' (range (F.e k) ∩ range (F.e k'))) :=
      (isPreconnected_cdisk (𝒟 := 𝒟) x).subset_isClopen hI ⟨y, hx, hz⟩ (pt_mem_cdisk norm_one.le norm_one.le)
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 (pt_one_mem_closure 𝒟 x) _ hI.isOpen h1
    exact ⟨⟨c, p⟩, hp', hp⟩
  · exact ⟨⟨c, y⟩, hu, hz⟩

/-- The parameters at the nodes and of the domain are determined by two parts of a cover. -/
theorem params_eq_of_gb {k k' : 𝒦} (hcov : range (F.e k) ∪ range (F.e k') = univ) {u u' : F.X.Var 0} (h : F.gb k u = F.gb k u') (h' : F.gb k' u = F.gb k' u') : u.1.1 = u'.1.1 ∧ u.2 = u'.2 := by
  have a1 : ∀ k, F.gb k u = F.gb k u' → ∀ z' : FloorNode (F.C k), u.1.1 ((F.𝔮 k).agree.resNode z') = u'.1.1 ((F.𝔮 k).agree.resNode z') := fun k h z' => by
    have h1 : ∀ u : F.X.Var 0, (F.gb k u).1.2.1 z' = u.1.1 ((F.𝔮 k).agree.resNode z') := fun u => zero_add (u.1.1 ((F.𝔮 k).agree.resNode z'))
    exact (h1 u).symm.trans ((congrArg (fun q : (F.Xb k).Sp 0 => q.1.2.1 z') h).trans (h1 u'))
  have b1 : ∀ k, F.gb k u = F.gb k u' → (F.𝔮 k).lam (u.2 - u'.2) = 0 := fun k h => by
    have h1 : ∀ u : F.X.Var 0, (F.gb k u).2 = (F.𝔮 k).lam u.2 := fun u => congrArg (F.𝔮 k).lam (zero_add u.2)
    exact ((F.𝔮 k).lam.map_sub u.2 u'.2).trans (sub_eq_zero.2 ((h1 u).symm.trans ((congrArg Prod.snd h).trans (h1 u'))))
  constructor
  · refine funext fun z => ?_
    obtain ⟨z, h1, h2⟩ := z
    induction z using Sym2.ind with
    | _ y y' =>
      rcases hcov.superset (mem_univ y) with hy | hy
      · obtain ⟨z', hz⟩ := F.exists_resNode_eq k ⟨s(y, y'), h1, h2⟩ (Sym2.mem_mk_left _ _) hy
        exact hz ▸ a1 k h z'
      · obtain ⟨z', hz⟩ := F.exists_resNode_eq k' ⟨s(y, y'), h1, h2⟩ (Sym2.mem_mk_left _ _) hy
        exact hz ▸ a1 k' h' z'
  · refine sub_eq_zero.1 (F.X.𝓕.domainVar.eq_zero_of_val fun z => ?_)
    have key : ∀ k, (F.𝔮 k).lam (u.2 - u'.2) = 0 → ∀ y, (F.X.𝓕.domainVar.A (u.2 - u'.2)).val (F.e k y) = 0 := fun k h y => by
      have he : NodedSurface.IsEmb (X := F.X.Srf) (Y := (F.Xb k).Srf) (F.e k) := (F.𝔮 k).agree.emb
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := (F.𝔮 k).domainVar_lam (u.2 - u'.2) y (he.tinv y v)
      refine ((congrArg ((F.X.𝓕.domainVar.A (u.2 - u'.2)).val (F.e k y)) (he.tm_tinv y v)).symm.trans h1.symm).trans ?_
      have h2 : (F.Xb k).𝓕.domainVar.A ((F.𝔮 k).lam (u.2 - u'.2)) = 0 := by rw [h]; exact map_zero _
      refine (congrArg (fun A => tm (F.Xb k).Srf F.X.Srf (F.e k) y (A.val y (he.tinv y v))) h2).trans ?_
      exact map_zero (tm (F.Xb k).Srf F.X.Srf (F.e k) y)
    rcases hcov.superset (mem_univ z) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact key k (b1 k h) y
    · exact key k' (b1 k' h') y

set_option maxHeartbeats 1600000 in
-- the glued maps are read in the charts of the system
/-- **Two variations with the same restrictions to two parts are equal**, if the two parts cover the building and have a common point. -/
theorem var_eq_of_gb (G : F.GermDom U) {k k' : 𝒦} (hcov : range (F.e k) ∪ range (F.e k') = univ) (hne : (range (F.e k) ∩ range (F.e k')).Nonempty) {u u' : F.X.Var 0} (hu : u ∈ U) (hu' : u' ∈ U)
    (h : F.gb k u = F.gb k u') (h' : F.gb k' u = F.gb k' u') : F.X.var u = F.X.var u' := by
  obtain ⟨a2, b2⟩ := params_eq_of_gb hcov h h'
  have i1 : IsEmpty (IfacePair F.B) := isEmpty_ifacePair F.hB F.top
  have i2 : IsEmpty (Fin F.B.top) := by rw [F.top]; infer_instance
  have ha : (F.X.var u).1.2.1 = (F.X.var u').1.2.1 := (zero_add u.1.1).trans (a2.trans (zero_add u'.1.1).symm)
  have hv : (F.X.var u).2 = (F.X.var u').2 := (zero_add u.2).trans (b2.trans (zero_add u'.2).symm)
  have hgl : glPar (F.X.var u).1 = glPar (F.X.var u').1 := glPar_congr_of_top F.top ha
  have hg : gluePar (F.X.var u).1 = gluePar (F.X.var u').1 := by funext c; simp only [gluePar, hgl]; rfl
  -- the values of the two glued maps on one part differ by a shift
  have key : ∀ k, F.gb k u = F.gb k u' → ∃ c : ℝ, ∀ y, F.e k y ∈ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar (F.X.var u').1) → F.e k y ∉ F.B.punct →
      glueAt F.β F.D.𝓕.𝔅 F.L F.D.agrees_zero (F.X.var u).1 (F.e k y) = tShift c (glueAt F.β F.D.𝓕.𝔅 F.L F.D.agrees_zero (F.X.var u').1 (F.e k y)) := fun k h => by
    obtain ⟨c, hc⟩ := (F.𝔮 k).exists_glueAt_varb F.S (F.S' k) (G.varb k hu) (F.r_zero _)
    obtain ⟨c', hc'⟩ := (F.𝔮 k).exists_glueAt_varb F.S (F.S' k) (G.varb k hu') (F.r_zero _)
    refine ⟨c' - c, fun y hy hy' => ?_⟩
    have hy2 : y ∉ (F.C k).punct := fun h3 => hy' (((F.𝔮 k).hR.punct y).2 h3)
    have e1 := hc y (hg.symm ▸ hy) hy2
    have e2 := hc' y hy hy2
    have e3 : (F.𝔮 k).varb F.S (F.S' k) u = (F.𝔮 k).varb F.S (F.S' k) u' := h
    rw [e3] at e1
    have e4 := e1.symm.trans e2
    refine Prod.ext ?_ (congrArg Prod.snd e4 :)
    have e5 := congrArg Prod.fst e4
    simp only [tShift] at e5 ⊢
    linarith
  obtain ⟨c, hc⟩ := key k h
  obtain ⟨c', hc'⟩ := key k' h'
  obtain ⟨p, hp, hpp, ⟨y₁, h1⟩, y₂, h2⟩ := F.exists_common_offDiscs k k' hne
  have hpd : p ∈ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar (F.X.var u').1) := ChartData.mem_dom_of_offDiscs (X := F.X) (G.var_mem hu') hp
  have hcc : c = c' := by
    have e1 := hc y₁ (h1 ▸ hpd) (h1 ▸ hpp)
    have e2 := hc' y₂ (h2 ▸ hpd) (h2 ▸ hpp)
    rw [h1] at e1
    rw [h2] at e2
    have e3 := congrArg Prod.fst (e1.symm.trans e2)
    simp only [tShift] at e3
    linarith
  subst hcc
  refine (F.X.eq_of_glued (G.var_mem hu') (G.var_mem hu) F.D.agrees_zero hv (fun e => congrFun hgl e) (fun z => (i1.false z).elim) (c := fun _ => c) (fun i _ => by rw [show (F.X.var u).1.1 = (F.X.var u').1.1 from funext fun m => i2.elim m]) fun q hq hq' => ?_).1
  rcases hcov.superset (mem_univ q) with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact hc y hq hq'
  · exact hc' y hq hq'

end UnionSetup

variable [HasProperEmbedding E Q] [CompactSpace Q] {R : CRRep δ}

/-- **Near `x` an object is determined by its two parts.** -/
theorem UnionCuts.eventually_eq_of_cuts {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit h W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) :
    ∃ V : Set R.S.A.Obj, IsOpen V ∧ R.S.A.X.PObj.levelVal 1 x ∈ V ∧ ∀ y ∈ V, ∀ y' ∈ V, C.cutAt 0 y = C.cutAt 0 y' → C.cutAt 1 y = C.cutAt 1 y' → y = y' := by
  obtain ⟨V, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (C.F.isCut C.G).2
  refine ⟨V, h2, h3, fun y hy y' hy' h4 h5 => ?_⟩
  obtain ⟨-, a1, a2⟩ := h1 y hy
  obtain ⟨-, b1, b2⟩ := h1 y' hy'
  have hne : (range (C.F.e 0) ∩ range (C.F.e 1)).Nonempty := by
    rw [C.range_inter, ← image_nonempty (f := C.g.φ.φ), C.range_e 2]
    change (W₁ ∩ W₂).Nonempty
    rw [hW.inter]
    exact α.exists_pieceOf (sphereIdx h)
  have key : ∀ k : Fin 3, (C.F.germ C.G).cut (C.F.cutOp C.G) k y = (C.F.germ C.G).cut (C.F.cutOp C.G) k y' → C.F.gb k ((C.F.germ C.G).coord (C.F.cutOp C.G) y) = C.F.gb k ((C.F.germ C.G).coord (C.F.cutOp C.G) y') := fun k hk =>
    (((C.F.germ C.G).cb k).φ.apply_symm_apply ((C.F.germ C.G).maps_gb k a1.2)).symm.trans ((congrArg ((C.F.germ C.G).cb k).φ hk).trans (((C.F.germ C.G).cb k).φ.apply_symm_apply ((C.F.germ C.G).maps_gb k b1.2)))
  have h6 := C.F.var_eq_of_gb C.G C.range_union hne a1.2 b1.2 (key 0 h4) (key 1 h5)
  exact a2.symm.trans ((congrArg (C.F.germ C.G).c.φ.symm h6).trans b2)

end SFT
