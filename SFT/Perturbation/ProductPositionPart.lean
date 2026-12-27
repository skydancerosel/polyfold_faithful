import SFT.Perturbation.ProductPositionRetr
import SFT.Perturbation.ProductPositionExt
import SFT.Building.TransitionMember
import SFT.Building.PartTransitionNat

/-!
# The restriction of the parameters of a chart to a part with one floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 9.3, §18.3.

* `PreChart.Part`: a part `C` of `B` with one floor and without trivial cylinders, with data for a chart which are the restriction of those of `B`.
* `PreChart.Part.res`: the restriction `(r, a, ũ, v) ↦ (a ∘ e, ũ ∘ e, λ v)`; **`PreChart.Part.glueAt_res`**: for `r = 0` the glued map of the restricted parameters is the glued map at the points of the part.
* `glueAt_zShift`: for a building with one floor the glued map of a shifted parameter is the shifted glued map.
* **`PreChart.Part.retr_res`**: if `X.retr p` has the same glued map as `p` and the restriction of `p` is a point `q` of the chart of the part, then the restriction of `X.retr p` is mapped to `q` by the retraction of this chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. One floor -/

/-- Without glued interfaces there are no shifts. -/
theorem gluedShift_of_zero {m : ℕ} {r : Fin m → ℝ} (h : ∀ j, r j = 0) (i : Fin (m + 1)) : gluedShift r i = 0 := by
  induction i using Fin.cases with
  | zero => exact gluedShift_zero
  | succ i => exact (gluedShift_succ (r := r) i).1 (h i)

theorem preVec_shift {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {N : ℕ} {β : ℝ → ℝ} {U U' : X.S → Tgt N} {p : X.S} (s : ℝ) (h1 : U' p = tShift s (U p))
    (h2 : ∀ x, c.at' x ≠ 0 → p ∈ 𝒟.disk x 1 → U' (𝒟.trans c x p) = tShift s (U (𝒟.trans c x p))) : preVec 𝒟 c β U' p = tShift s (preVec 𝒟 c β U p) := by
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hp⟩ := h
    rw [preVec_of_mem h0 hp, preVec_of_mem h0 hp, h1, h2 x h0 hp, tShift_comb (add_sub_cancel _ _)]
  · have h' : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1 := fun x h0 hp => h ⟨x, h0, hp⟩
    rw [preVec_of_notMem h', preVec_of_notMem h', h1]

section Floor

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y)} {hC : C.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {𝔅 : BuildingDisks C} {L : BaseLoops C N}

include hC in
theorem glPar_floor (hT : C.top = 0) {x x' : (GSp δ hC N) 0} (h : x'.2.1 = x.2.1) (e : Sym2 (NodedSurface.sigma Y).S) : glPar x' e = glPar x e := by
  have := isEmpty_ifacePair hC hT
  by_cases h1 : e ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ e, y ∉ C.punct
  · exact (glPar_node x' ⟨e, h1⟩).trans ((congrFun h _).trans (glPar_node x ⟨e, h1⟩).symm)
  · have h0 : ¬ ∃ z : IfacePair C, s(z.1.1, z.1.2) = e := fun ⟨z, _⟩ => isEmptyElim z
    rw [glPar, dif_neg h0, dif_neg h1, glPar, dif_neg h0, dif_neg h1]

include hC in
/-- For a building with one floor the gluing parameters are those at the nodal pairs. -/
theorem gluePar_floor (hT : C.top = 0) {x x' : (GSp δ hC N) 0} (h : x'.2.1 = x.2.1) : gluePar x' = gluePar x := by
  funext c
  exact Subtype.ext (funext fun p => by simp only [gluePar, glPar_floor hT h])

/-- **The glued map of a shifted parameter**, for a building with one floor. -/
theorem glueAt_zShift {β : ℝ → ℝ} (hβ : IsCutoff β) (hT : C.top = 0) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hC N) 0) (c : Fin (C.top + 1) → ℝ)
    {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hy' : y ∉ C.punct) :
    glueAt β 𝔅 L hk ((x.1, x.2.1, zShift 𝔅 L hC c x.2.2) : (GSp δ hC N) 0) y = tShift (c 0) (glueAt β 𝔅 L hk x y) := by
  have := isEmpty_ifacePair hC hT
  have hf : ∀ i : Fin (C.top + 1), i = 0 := fun i => Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
  set x' : (GSp δ hC N) 0 := (x.1, x.2.1, zShift 𝔅 L hC c x.2.2) with hx'
  have hg : gluePar x' = gluePar x := gluePar_floor hT rfl
  have hU : ∀ q ∉ C.punct, shiftedMap 𝔅 L x' q = tShift (c 0) (shiftedMap 𝔅 L x q) := fun q hq => by
    rw [shiftedMap_apply 𝔅 L x' hq, shiftedMap_apply 𝔅 L x hq, mapOf_zShift 𝔅 L hC c x.2.2 hq, hf (flo hC q)]
    exact Prod.ext (by simp only [tShift, Prod.fst_add]; ring) (add_zero _)
  obtain ⟨c', p⟩ := y
  have hy₁ : (⟨c', p⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x') := hg.symm ▸ hy
  refine (glueMap_proj 𝔅 L hk hβ x' hy₁).trans (Eq.trans ?_ (congrArg (tShift (c 0)) (glueMap_proj 𝔅 L hk hβ x hy)).symm)
  have hg' : gluePar x' c' = gluePar x c' := congrFun hg c'
  clear_value x'
  refine (congrArg (fun a => preVec (𝔅.𝒟 c') a β (fun p => shiftedMap 𝔅 L x' ⟨c', p⟩) p) hg').trans ?_
  refine preVec_shift (c 0) (hU _ hy') fun z h0 hp => hU _ ?_
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℂ, ‖w‖ < 1 ∧ (𝔅.𝒟 c').pt z w = p := ⟨_, hp.2, pt_chart hp.1⟩
  have h10 : ‖(gluePar x c').at' z‖ < ‖w‖ := by
    have := (mem_dom_iff (pt_mem_cdisk hw.le hw.le)).1 hy h0
    rwa [chart_pt hw.le] at this
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h10)
  rw [SmallDiskStructure.trans, chart_pt hw.le]
  exact BuildingData.Agree.pt_notMem 𝔅 hC _ (by rw [norm_div]; exact div_le_one_of_le₀ h10.le (norm_nonneg _)) (div_ne_zero h0 hw0)

end Floor

/-! ## 2. Points of a chart with `r = 0` -/

namespace ChartData

variable [T2Space Q] {X : ChartData δ}

/-- The points of `O` satisfy the constraints. -/
theorem sat_of_mem {p : X.Sp 0} (hp : p ∈ X.O) : X.K.Sat X.L X.hB p.1.2.2 := by
  obtain ⟨⟨-, -, h1, -, h2⟩, -⟩ := mem_O_iff.1 hp
  have h3 := Constraints.sat_kap h1
  rwa [h2] at h3

/-- The glued maps of the points of `O` have values in `ℝ × Q`. -/
theorem glueAt_mem_range {p : X.Sp 0} (hp : p ∈ X.O) {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (hy' : y ∉ X.B.punct) :
    (glueAt X.β X.𝓕.𝔅 X.L hk p.1 y).2 ∈ range X.L.emb := by
  have h1 := glueAt_tgt_mem hk (tgtDom_of_mem hp).1 hy hy'
  rwa [(mem_O_iff.1 hp).1.2.2.2.1] at h1

/-- Off the discs of the glued pairs the glued map is the map, if `r = 0`. -/
theorem glueAt_eq_mapOf {x : (GSp δ X.hB X.N) 0} (hx : x ∈ glueDom X.hB) (hr : ∀ m, x.1 m = 0) {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) {y : (NodedSurface.sigma X.Y).S} (h : OffGlued X.𝓕.𝔅 x y) (hy : y ∉ X.B.punct) :
    glueAt X.β X.𝓕.𝔅 X.L hk x y = mapOf δ X.𝓕.𝔅 X.L X.hB x.2.2 y := by
  rw [glueAt_off X.hβ hk hx h hy, gluedShift_of_zero hr, tShift_zero]

theorem mem_dom_of_offGlued {x : (GSp δ X.hB X.N) 0} (hx : x ∈ glueDom X.hB) {y : (NodedSurface.sigma X.Y).S} (h : OffGlued X.𝓕.𝔅 x y) : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x) :=
  fun z h0 hz => (offGlued_iff hx).1 h z h0 (disk_subset_cdisk _ _ (cdisk_subset_disk ((gluePar x y.1).norm_lt z) hz))

end ChartData

/-! ## 3. The restriction to a part -/

variable [T2Space Q] {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}

/-- **A part `C` of `B` with one floor `i` and without trivial cylinders**, with data `D'` for a chart which are the restriction of the data `D` of `B`, and with the restriction `λ` of the deformation parameters. -/
structure PreChart.Part (D : PreChart δ B hB L R) (hC : C.IsBuilding 3 (δ.δ 0).δ) (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) where
  hR : C.IsRestr B e
  i : Fin (B.top + 1)
  agree : BuildingData.Agree e C B i
  part : B.IsPart (range e) i i
  top : C.top = 0
  not_cyl : ∀ y, ¬ B.IsTrivialCyl (e y)
  D' : PreChart δ C hC (L.restr D.hL hR hC) (R.restr D.hL hR hC)
  restr : D.IsRestr hR D.hL D' i
  nat : ∀ c, IsNatural (D.𝓕.S.G c).𝔡
  emb : PieceEmbs e
  lam : D.𝓕.DefPar →L[ℂ] D'.𝓕.DefPar
  defr : DefRestr (fun c => (nat c).choose) emb lam

theorem PreChart.agrees_zero (D : PreChart δ B hB L R) (c : I) : (D.𝓕.𝔅.𝒟 c).AgreesOn ((D.𝓕.S.G c).𝔡.j 0) := by
  have h := D.𝓕.agrees_parO (D.𝓕.pZero N hB D.v₀) c
  rw [D.𝓕.parO_snd (by rw [D.𝓕.famPar_zero]; exact (D.𝓕.T.F c).zero_mem)] at h
  exact h

namespace PreChart.Part

variable {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

theorem htop : C.top + (𝔮.i : ℕ) ≤ B.top := by have := 𝔮.i.2; have := 𝔮.top; omega

theorem part' : B.IsPart (range e) 𝔮.i (𝔮.i + C.top) := by rw [𝔮.top]; exact 𝔮.part

/-- **The restriction of the parameters.** -/
def res (p : (D.𝓕.PSp N hB) 0) : (𝔮.D'.𝓕.PSp N hC) 0 := (𝔮.agree.resG hC hB 𝔮.htop 𝔮.hR p.1, 𝔮.lam p.2)

theorem res_center : 𝔮.res (D.chart S).center = (𝔮.D'.chart S').center :=
  Prod.ext (Prod.ext rfl (Prod.ext rfl 𝔮.restr.center.symm)) (map_zero 𝔮.lam)

/-- The parameters `r` of the part are trivial. -/
theorem uncut {r : Fin B.top → ℝ} (h : ∀ m, r m = 0) : BuildingData.Agree.Uncut C 𝔮.i r := fun m _ => h m

/-- The data of the gluing correspond, with the structures of the centres on the surfaces. -/
theorem glueEmb {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hr : ∀ m, x.1 m = 0) :
    GlueEmb e 𝔮.D'.𝓕.𝔅.𝒟 D.𝓕.𝔅.𝒟 (gluePar (𝔮.agree.resG hC hB 𝔮.htop 𝔮.hR x)) (gluePar x) (fun c => (𝔮.D'.𝓕.S.G c).𝔡.j 0) (fun c => (D.𝓕.S.G c).𝔡.j 0) := by
  refine 𝔮.agree.glueEmb (hC := hC) 𝔮.htop 𝔮.hR 𝔮.part' 𝔮.restr.disc ?_ hx (𝔮.uncut hr)
  rintro ⟨c', y⟩ v
  have h0 := 𝔮.defr.dom.self_of_nhds
  have h1 := 𝔮.defr.hol 0 h0.1 h0.2 c' y v
  rw [𝔮.emb.tm_eq, 𝔮.emb.tm_eq]
  have h2 := congrArg (fun s : (NodedSurface.sigma Y).S => ((D.𝓕.S.G s.1).𝔡.j 0).J s.2 (tf (𝔮.emb.f c').f y v)) (𝔮.emb.spec c' y)
  refine Eq.trans ?_ h2.symm
  have h3 : 𝔮.lam 0 c' = 0 := congrFun (map_zero 𝔮.lam) c'
  rw [h3] at h1
  exact h1

/-- **The glued map of the restriction** is the glued map at the points of the part. -/
theorem glueAt_res (hk : ∀ c, (D.𝓕.𝔅.𝒟 c).AgreesOn ((D.𝓕.S.G c).𝔡.j 0)) (hk' : ∀ c, (𝔮.D'.𝓕.𝔅.𝒟 c).AgreesOn ((𝔮.D'.𝓕.S.G c).𝔡.j 0)) (hβ : IsCutoff β) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hr : ∀ m, x.1 m = 0) {y : (NodedSurface.sigma Y').S}
    (hy : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.agree.resG hC hB 𝔮.htop 𝔮.hR x))) (hy' : y ∉ C.punct) :
    glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hk' (𝔮.agree.resG hC hB 𝔮.htop 𝔮.hR x) y = glueAt β D.𝓕.𝔅 L hk x (e y) :=
  𝔮.agree.glueMap_resG 𝔮.htop 𝔮.hR hβ 𝔮.restr.disc (L.loopRestr D.hL 𝔮.hR hC) hk' hk (𝔮.glueEmb hx hr) (𝔮.uncut hr) hy hy'

/-- **The retraction of the chart of the part.** Let the restriction of `p` lie in the chart of the part, and let `p₁` have the same gluing parameters and deformation parameters and the same glued map as `p`. Then the retraction of this chart maps the restriction of `p₁` to the
one of `p`. -/
theorem retr_res {p p₁ : (D.chart S).Sp 0} (hp : p.1 ∈ glueDom hB) (hp₁ : p₁.1 ∈ glueDom hB) (hr : ∀ m, p.1.1 m = 0) (h1 : p₁.1.1 = p.1.1) (h2 : p₁.1.2.1 = p.1.2.1) (h3 : p₁.2 = p.2)
    (hg : ∀ y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1), y ∉ B.punct → glueAt β D.𝓕.𝔅 L D.agrees_zero p₁.1 y = glueAt β D.𝓕.𝔅 L D.agrees_zero p.1 y)
    (hU : 𝔮.res p₁ ∈ (𝔮.D'.chart S').retr.U) (hq : 𝔮.res p ∈ (𝔮.D'.chart S').O) : (𝔮.D'.chart S').retr (𝔮.res p₁) = 𝔮.res p := by
  let X := D.chart S
  let X' := 𝔮.D'.chart S'
  have hT := 𝔮.top
  have hE : IsEmpty (Fin C.top) := by rw [hT]; infer_instance
  have hi := isEmpty_ifacePair hC hT
  have hr₁ : ∀ m, p₁.1.1 m = 0 := fun m => (congrFun h1 m).trans (hr m)
  have hqd : (𝔮.res p).1 ∈ glueDom hC := 𝔮.agree.resG_mem_glueDom 𝔮.htop 𝔮.hR hp
  have hqd₁ : (𝔮.res p₁).1 ∈ glueDom hC := 𝔮.agree.resG_mem_glueDom 𝔮.htop 𝔮.hR hp₁
  have ha : (𝔮.res p₁).1.2.1 = (𝔮.res p).1.2.1 := funext fun z => congrFun h2 _
  have hgp : gluePar (𝔮.res p₁).1 = gluePar (𝔮.res p).1 := gluePar_floor hT ha
  have hr' : ∀ x : X'.Sp 0, ∀ m, x.1.1 m = 0 := fun x m => hE.elim m
  have key : ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), y ∉ C.punct →
      glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero (𝔮.res p₁).1 y = glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero (𝔮.res p).1 y := fun y hy hy' => by
    have e1 := 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hp₁ hr₁ (hgp ▸ hy) hy'
    have e2 := 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hp hr hy hy'
    exact e1.trans ((hg (e y) (((𝔮.glueEmb hp hr).mem_dom_iff y).2 hy) fun h => hy' ((𝔮.hR.punct y).1 h)).trans e2.symm)
  -- the maps at the anchors and at the additional points
  have hm : ∀ y ∈ (⋃ i, (X'.A.Υ i : Set _)) ∪ X'.P, y ∉ C.special → mapOf δ X'.𝓕.𝔅 X'.L X'.hB (𝔮.res p₁).1.2.2 y = mapOf δ X'.𝓕.𝔅 X'.L X'.hB (𝔮.res p).1.2.2 y := fun y hy hs => by
    have b0 := ChartData.notMem_punct X' hy hs
    have b1 : OffGlued X'.𝓕.𝔅 (𝔮.res p).1 y := ChartData.offGlued X' hy hs
    have b2 : OffGlued X'.𝓕.𝔅 (𝔮.res p₁).1 y := ChartData.offGlued X' hy hs
    exact (ChartData.glueAt_eq_mapOf (X := X') hqd₁ (hr' _) 𝔮.D'.agrees_zero b2 b0).symm.trans ((key y (ChartData.mem_dom_of_offGlued (X := X') hqd b1) b0).trans (ChartData.glueAt_eq_mapOf (X := X') hqd (hr' _) 𝔮.D'.agrees_zero b1 b0))
  have hl : X'.level (𝔮.res p₁) = X'.lam := by
    rw [← ChartData.level_eq hq]
    funext j
    refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
    rw [hm y (Or.inl (mem_iUnion.2 ⟨j, hy⟩)) (X'.anchor_spec j y hy).2]
  have hx := ChartData.toLevel_eq hl
  have hs : X'.K.Sat X'.L X'.hB (X'.toLevel (𝔮.res p₁)).1.2.2 := by
    rw [hx]
    intro z hz
    have h5 := ChartData.sat_of_mem hq z hz
    rw [← hm z (Or.inr (X'.pts_eq.subset hz)) (X'.con z hz).1] at h5
    have h6 : anchorLevel X'.𝓕.𝔅 X'.L X'.hB X'.A (𝔮.res p₁).1.2.2 = anchorLevel X'.𝓕.𝔅 X'.L X'.hB X'.A (𝔮.res p).1.2.2 := hl.trans (ChartData.level_eq hq).symm
    rw [h6]; exact h5
  have hv : ∀ y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (X'.toLevel (𝔮.res p₁)).1), y ∉ X'.B.punct → (glueAt X'.β X'.𝓕.𝔅 X'.L 𝔮.D'.agrees_zero (X'.toLevel (𝔮.res p₁)).1 y).2 ∈ range X'.L.emb := by
    rw [hx]
    intro y hy hy'
    have hy : y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := hgp ▸ hy
    have h5 := ChartData.glueAt_mem_range hq 𝔮.D'.agrees_zero hy hy'
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) (key y hy hy')).mpr h5
  have hF : ∀ x x' : X'.Sp 0, x.1.1 = x'.1.1 := fun x x' => funext fun m => hE.elim m
  refine (ChartData.eq_of_glued hq (X'.retr.apply_mem_retract hU) 𝔮.D'.agrees_zero ?_ ?_ (fun z => hi.elim z) (c := 0) (fun i _ => by rw [hF (X'.retr (𝔮.res p₁)) (𝔮.res p)]) ?_).1
  · exact congrArg 𝔮.lam h3
  · exact fun e => glPar_floor (hC := hC) hT (x' := (X'.retr (𝔮.res p₁)).1) (x := (𝔮.res p).1) ha e
  · intro y hy hy'
    have h5 := ChartData.glueAt_retr hU hs 𝔮.D'.agrees_zero hv (y := y) (by rw [hx]; exact hgp.symm ▸ hy) hy'
    rw [hx] at h5
    exact h5.trans ((key y hy hy').trans (tShift_zero _).symm)

end PreChart.Part

end SFT
