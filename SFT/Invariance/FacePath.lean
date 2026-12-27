import SFT.Invariance.FacePathValues
import SFT.Invariance.FacePathTangent
import SFT.Orientation.SmoothFloorSet
import SFT.Orientation.NeckBuildingFamily
import SFT.Hamiltonian.ConstVarValue

/-!
# A path in a face which opens the nodes of the floors

Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147), Lectures 8.1 and 14: the gluing parameters `a_e` at the nodes inside the floors of a building, and `r` at the interfaces. In a system of compatible charts at an object `x` over a building with interfaces this file gives a path of variations with `r = 0` which starts at `x` and at which, for `t > 0`, all nodes inside the floors are glued with the parameter `χ(t) > 0`.

* `ChartData.openVar`, `ChartData.OpenPath`, **`ChartData.nonempty_openPath`**: the path of variations `u(t)`, in every open `U ∋ 0`; it is sc-smooth, `u(t) = 0` for `t ≤ 0`, and `p₀ + (0, u(t))` lies in the retract.
* **`ChartData.OpenPath.cylHolomorphic`**: the buildings are the given one on the trivial cylinders, and holomorphic there if the given one is.
* **`FaceSetup.isScSmoothMap_pathPt`**, `FaceSetup.isScSmoothMap_pathPtb`: the paths of objects over the variations and over their parts are sc-smooth.
* **`FaceSetup.isSmoothFloor_pathPtb`**: for `t > 0` the building over each part has one floor and no nodes.
* `FaceSetup.cylHolomorphic_pathPt`.
* **`FaceSetup.exists_pieceVariations_inj`**: the maps `Λ` of the germ can be chosen such that they determine the forms on the trivial cylinders, also over the points of the path.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold Linearization15
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndSystem.EndBundle Building SFT.Orientation SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable (X : ChartData δ)

/-! ## 1. The variation which opens the nodes -/

/-- The coordinates `(a, ũ - ũ₀, v)` of a parameter. -/
def coordOf (p : X.Sp 0) : X.Var 0 := ((p.1.2.1, p.1.2.2 - X.v₀), p.2)

theorem ins_coordOf {p : X.Sp 0} (hr : ∀ m, p.1.1 m = 0) : X.center + X.ins 0 (X.coordOf p) = p := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · exact funext fun m => (add_zero (0 : ℝ)).trans (hr m).symm
  · exact zero_add p.1.2.1
  · exact add_sub_cancel X.v₀ p.1.2.2
  · exact zero_add p.2

theorem coordOf_ins (u : X.Var 0) : X.coordOf (X.center + X.ins 0 u) = u := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact zero_add u.1.1
  · exact add_sub_cancel_left X.v₀ u.1.2
  · exact zero_add u.2

/-- The parameters `a_e = s` at all nodes without interface, and nothing else. -/
def nodeDir (s : ℝ) : X.Var 0 := ((fun _ => (s : ℂ), 0), 0)

/-- **The variation which opens all nodes without interface with the parameter `s`**: the coordinates of the point `r(p₀ + (0, s, 0, 0))` of the chart. -/
def openVar (s : ℝ) : X.Var 0 := X.coordOf (X.var (X.nodeDir s))

theorem openVar_a (s : ℝ) (e : FloorNode X.B) : (X.openVar s).1.1 e = s := zero_add (s : ℂ)

theorem openVar_snd (s : ℝ) : (X.openVar s).2 = 0 := zero_add (0 : X.𝓕.DefPar)

theorem center_add_openVar (s : ℝ) : X.center + X.ins 0 (X.openVar s) = X.var (X.nodeDir s) := X.ins_coordOf (X.var_r _)

theorem nodeDir_zero : X.nodeDir 0 = 0 := Prod.ext (Prod.ext (funext fun _ => Complex.ofReal_zero) rfl) rfl

theorem openVar_zero : X.openVar 0 = 0 := by
  rw [openVar, nodeDir_zero, X.var_zero]
  exact Prod.ext (Prod.ext rfl (sub_self X.v₀)) rfl

variable {X}

theorem openVar_mem_O {s : ℝ} (h : X.nodeDir s ∈ X.varDom) : X.center + X.ins 0 (X.openVar s) ∈ X.O := (X.center_add_openVar s).symm ▸ X.var_mem h

/-- A vector `u` with `p₀ + (0, u)` in the chart is the coordinate vector of `X.var u`. -/
theorem var_eq_of_mem_O {u : X.Var 0} (h : X.center + X.ins 0 u ∈ X.O) : X.var u = X.center + X.ins 0 u := X.retr.apply_eq_self_of_mem_retract h

theorem var_openVar {s : ℝ} (h : X.nodeDir s ∈ X.varDom) : X.var (X.openVar s) = X.var (X.nodeDir s) := (var_eq_of_mem_O (openVar_mem_O h)).trans (X.center_add_openVar s)

/-- The operator `(r, a, ũ, v) ↦ (a, ũ, v)`. -/
def forgetR (X : ChartData δ) : ScOperator X.Sp X.Var := ScOperator.prodMap (ScBanach.prodSndOp _ _) (ScOperator.id _)

theorem coordOf_eq (p : X.Sp 0) : X.coordOf p = X.forgetR 0 p + -(X.forgetR 0 X.center) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact ((congrArg (p.1.2.1 + ·) neg_zero).trans (add_zero p.1.2.1)).symm
  · exact sub_eq_add_neg p.1.2.2 X.v₀
  · exact ((congrArg (p.2 + ·) neg_zero).trans (add_zero p.2)).symm

/-- **The path which opens the nodes is sc-smooth.** -/
theorem isScSmooth_openVar (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hd : ∀ t, X.nodeDir (χ t) ∈ X.varDom) :
    IsScSmooth (E := rnSc 1) (F := X.Var) univ fun q : Fin 1 → ℝ => X.openVar (χ (q 0)) := by
  have hU := isScDomain_univ (rnSc 1)
  let L : ℝ →L[ℝ] (FloorNode X.B → ℂ) := ContinuousLinearMap.pi fun _ => Complex.ofRealCLM
  have h1 : IsScSmooth (E := rnSc 1) (F := ScBanach.const (FloorNode X.B → ℂ)) univ fun q : Fin 1 → ℝ => L (χ (q 0)) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (V := FloorNode X.B → ℂ) hU (L.contDiff.comp (hχ.comp (contDiff_apply ℝ ℝ (0 : Fin 1)))).contDiffOn
  have h2 : IsScSmooth (E := rnSc 1) (F := X.Var) univ fun q : Fin 1 → ℝ => X.nodeDir (χ (q 0)) :=
    IsScSmooth.scPair hU (IsScSmooth.scPair hU h1 (isScSmooth_const_of_mem_smooth hU (Submodule.zero_mem _))) (isScSmooth_const_of_mem_smooth hU (Submodule.zero_mem _))
  have h3 : IsScSmooth (E := rnSc 1) (F := X.Sp) univ fun q : Fin 1 → ℝ => X.var (X.nodeDir (χ (q 0))) :=
    IsScSmooth.comp (E := rnSc 1) (F := X.Var) (G := X.Sp) hU (relOpen_univ' X.isOpen_varDom).isScDomain (X.isScSmooth_var hs) h2 fun q _ => hd (q 0)
  have h4 : -(X.forgetR 0 X.center) ∈ X.Var.smooth := neg_mem ((X.forgetR).map_smooth (X.center_smooth hs))
  have h5 : IsScSmooth (E := X.Sp) (F := X.Var) univ X.coordOf := by
    refine (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_add_const h4 (isScDomain_univ _)) ((X.forgetR).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)).congr (isScDomain_univ _) fun p _ => ?_
    exact (coordOf_eq p).symm
  exact IsScSmooth.comp hU (isScDomain_univ _) h5 h3 (mapsTo_univ _ _)

theorem openVar_smooth (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {s : ℝ} (h : X.nodeDir s ∈ X.varDom) : X.openVar s ∈ X.Var.smooth := by
  have h1 := isScSmooth_openVar hs (contDiff_const (c := s)) fun _ => h
  exact h1.mem_smooth (mem_univ (0 : Fin 1 → ℝ)) (by
    refine (rnSc 1).mem_smooth_iff.2 fun m => ⟨0, map_zero _⟩)

theorem continuous_nodeDir : Continuous X.nodeDir := ((continuous_pi fun _ => Complex.continuous_ofReal).prodMk continuous_const).prodMk continuous_const

theorem eventually_nodeDir : ∀ᶠ s in 𝓝 (0 : ℝ), X.nodeDir s ∈ X.varDom :=
  continuous_nodeDir.continuousAt.eventually_mem (X.isOpen_varDom.mem_nhds (X.nodeDir_zero.symm ▸ X.zero_mem_varDom))

theorem continuousAt_openVar (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : ContinuousAt X.openVar 0 := by
  have h1 : ContinuousAt X.var (X.nodeDir 0) := by
    rw [X.nodeDir_zero]
    exact (X.isScSmooth_var hs).isSc1.isSc0.continuousOn_base.continuousAt (X.isOpen_varDom.mem_nhds X.zero_mem_varDom)
  have h2 : ContinuousAt (fun s => X.var (X.nodeDir s)) 0 := ContinuousAt.comp (g := X.var) (f := X.nodeDir) h1 continuous_nodeDir.continuousAt
  have h3 : Continuous X.coordOf := by
    have : X.coordOf = fun p => X.forgetR 0 p + -(X.forgetR 0 X.center) := funext coordOf_eq
    rw [this]
    exact (X.forgetR 0).continuous.add continuous_const
  exact ContinuousAt.comp (g := X.coordOf) (f := fun s => X.var (X.nodeDir s)) h3.continuousAt h2

/-! ## 2. Nothing changes on the trivial cylinders -/

/-- **The map of `X.var (X.nodeDir s)` on the trivial cylinders is the one at the centre.** -/
theorem mapOf_openVar {s : ℝ} (h : X.nodeDir s ∈ X.varDom) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) (hy : y ∉ X.B.punct) :
    mapOf δ X.𝓕.𝔅 X.L X.hB (X.var (X.nodeDir s)).1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y := by
  have e0 : X.center + X.ins 0 (X.nodeDir s) = cenP X (0, fun _ => (s : ℂ)) := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · exact funext fun m => add_zero (0 : ℝ)
    · exact funext fun e => zero_add (s : ℂ)
    · exact add_zero X.v₀
    · exact zero_add (0 : X.𝓕.DefPar)
  have h1 : cenP X (0, fun _ => (s : ℂ)) ∈ X.retr.U := e0 ▸ h
  obtain ⟨hO, hV⟩ := cen_mem X h1
  have e1 : X.var (X.nodeDir s) = (tgt X.hβ X.𝓕.𝔅 X.R X.hB (cenX X (0, fun _ => (s : ℂ))), 0) := (congrArg X.retr e0).trans (retr_cen X _)
  have hx : cenX X (0, fun _ => (s : ℂ)) ∈ glueDom X.hB := mem_glueDom_of_tauDom hV.1
  have hp := X.var_mem h
  have k := X.𝓕.agrees_parO X.center
  have a1 := ChartData.glueAt_eq_mapOf (mem_glueDom hp) (X.var_r _) k (offGlued_of_trivialCyl (mem_glueDom hp) (X.var_r _) ht) hy
  have a2 := ChartData.glueAt_eq_mapOf hx (fun _ => rfl) k (offGlued_of_trivialCyl hx (fun _ => rfl) ht) hy
  have a3 := ChartData.glueAt_eq_mapOf (mem_glueDom X.center_mem) (X.center_r) k (offGlued_of_trivialCyl (mem_glueDom X.center_mem) X.center_r ht) hy
  have hd := mem_dom_of_offGlued hx (offGlued_of_trivialCyl hx (fun _ => rfl) ht)
  have a4 := glueAt_tgt (R := X.R) (hβ := X.hβ) k hV hd hy
  have hd' := mem_dom_of_offGlued (mem_glueDom X.center_mem) (offGlued_of_trivialCyl (mem_glueDom X.center_mem) X.center_r ht)
  have a5 := ChartData.glueAt_mem_range X.center_mem k hd' hy
  have a6 : mapOf δ X.𝓕.𝔅 X.L X.hB (cenX X (0, fun _ => (s : ℂ))).2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y := rfl
  rw [a3] at a5
  rw [a2, a6, show X.R.toFun (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 = (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 from X.R.apply_of_mem a5] at a4
  rw [← a1, e1]
  exact a4

/-- **The maps agree on the trivial cylinders**, off the punctures and nodes, if the maps before gluing do. -/
theorem u_cyl (K : X.FormData) {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (hr : ∀ m, p.1.1 m = 0) (hr' : ∀ m, p'.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) (hy : y ∉ (endSystem δ X.hB).pts)
    (h : mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB p'.1.2.2 y) : (X.glued p hp).data.u (X.pr p y) = (X.glued p' hp').data.u (X.pr p' y) := by
  have hpu : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have key : ∀ {q : X.Sp 0} (hq : q ∈ X.O), (∀ m, q.1.1 m = 0) → emC X.L ((X.glued q hq).data.u (X.pr q y)) = (glW X q y).2 := fun {q} hq hrq =>
    congrArg (crdN X.N) (emb_glueQ (X.𝓕.agrees_parO q) (wAt_mem hq y hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom hq) (cyl_mem_mid hq hrq ht))))
  have h1 : glW X p y = glW X p' y := by rw [glW_cyl hp hr ht hpu, glW_cyl hp' hr' ht hpu, h]
  exact K.proper.injective ((crdN X.N).injective ((key hp hr).trans ((congrArg Prod.snd h1).trans (key hp' hr').symm)))

/-- **The trivial cylinders remain holomorphic, also if nodes are opened**: at a point of a trivial cylinder `Ψ(p)` is holomorphic if `Ψ(p')` is, for `r = 0`, the same structure of the domain, and the same map on the trivial cylinders. -/
theorem holAt_cyl (K : X.CRData) {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (hr : ∀ m, p.1.1 m = 0) (hr' : ∀ m, p'.1.1 m = 0) (hv : p.2 = 0) (hv' : p'.2 = 0)
    (h : ∀ y, X.B.IsTrivialCyl y → y ∉ X.B.punct → mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB p'.1.2.2 y) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y)
    (hol : (X.glued p' hp').crSection δ (X.pr p' y) = 0) : (X.glued p hp).crSection δ (X.pr p y) = 0 := by
  by_cases hy : y ∈ (endSystem δ X.hB).pts
  · exact crForm_of_mem ((pr_mem_pts_cyl K.toFormData hp hr ht).2 hy)
  have hs : X.str p = X.str p' := (str_cen hp hv).trans (str_cen hp' hv').symm
  have hpu : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hm := cyl_mem_mid hp hr ht
  have hm' := cyl_mem_mid hp' hr' ht
  have hg : ∀ {z}, X.B.IsTrivialCyl z → z ∉ X.B.punct → glW X p z = glW X p' z := fun {z} h1 h2 => by rw [glW_cyl hp hr h1 h2, glW_cyl hp' hr' h1 h2, h z h1 h2]
  have hg' : glW X p =ᶠ[𝓝 y] glW X p' := by
    filter_upwards [(BuildingData.isClopen_trivialCyl (B := X.B)).isOpen.mem_nhds ht, X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hpu] with z h1 h2 using hg h1 h2
  have hd : (NodedSurface.sigma X.Y).d (glW X p) y = (NodedSurface.sigma X.Y).d (glW X p') y := hg'.mfderiv_eq
  have key : ∀ {q : X.Sp 0} (hq : q ∈ X.O), (∀ m, q.1.1 m = 0) → emC X.L ((X.glued q hq).data.u (X.pr q y)) = (glW X q y).2 ∧ ∀ v, (X.glued q hq).crSection δ (X.pr q y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1) (X.𝓕.agrees_parO q) y v) =
      (1 / 2 : ℝ) • ((X.glued q hq).dom.tmap (X.glued q hq).data.a (X.glued q hq).data.u (X.pr q y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1) (X.𝓕.agrees_parO q) y v) +
        J.Jtilde ((X.glued q hq).data.u (X.pr q y)) ((X.glued q hq).dom.tmap (X.glued q hq).data.a (X.glued q hq).data.u (X.pr q y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1) (X.𝓕.agrees_parO q) y (jP X q y v)))) := by
    intro q hq hrq
    have hmq := cyl_mem_mid hq hrq ht
    obtain ⟨n1, n2⟩ := proj_notMem (β := X.β) X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO q) (mem_hatDom hq) (K.good q hq) (isBuilding hq) hy hmq
    refine ⟨congrArg (crdN X.N) (emb_glueQ (X.𝓕.agrees_parO q) (wAt_mem hq y hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom hq) hmq))), fun v => ?_⟩
    have h9 := Building.crSection_apply (α := X.glued q hq) (d := δ) (x := X.pr q y) n1 n2 (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1) (X.𝓕.agrees_parO q) y v)
    have h10 : MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1) (X.𝓕.agrees_parO q) y (jP X q y v) = _ := MultiDisks.D_J (X.𝓕.agrees_parO q) (cyl_mem_dom hq hrq ht) v
    rw [h9, h10]
    rfl
  obtain ⟨u1, c1⟩ := key hp hr
  obtain ⟨u2, c2⟩ := key hp' hr'
  have hu : (X.glued p hp).data.u (X.pr p y) = (X.glued p' hp').data.u (X.pr p' y) := K.proper.injective ((crdN X.N).injective (u1.trans ((congrArg Prod.snd (hg ht hpu)).trans u2.symm)))
  have hT : ∀ e, (X.glued p hp).dom.tmap (X.glued p hp).data.a (X.glued p hp).data.u (X.pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y e) =
      (X.glued p' hp').dom.tmap (X.glued p' hp').data.a (X.glued p' hp').data.u (X.pr p' y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p'.1) (X.𝓕.agrees_parO p') y e) := fun e => by
    have e1 := (d_glW K hp hy hm e).symm.trans ((DFunLike.congr_fun hd e).trans (d_glW K hp' hy hm' e))
    rw [hu] at e1
    exact K.proper.hatV_injective _ ((cvT X.N).symm.injective e1)
  have hj : ∀ v, jP X p y v = jP X p' y v := fun v => by
    change (MultiDisks.withK (X.str p)).j.J y v = (MultiDisks.withK (X.str p')).j.J y v
    rw [hs]
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p) (cyl_mem_dom hp hr ht)).2 w
  have e2 := c2 v
  rw [hol] at e2
  rw [c1 v, hT, hT, hu, hj]
  exact e2.symm

/-- **`Ψ(p)` is holomorphic on its trivial cylinders** if the building at the centre is, for `r = 0`, `v = 0`, the same map on the trivial cylinders, and constant areas. The nodes may be opened. -/
theorem cylHolomorphic_glued [CompactSpace Q] (K : X.CRData) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) (hv : p.2 = 0)
    (h : ∀ y, X.B.IsTrivialCyl y → y ∉ X.B.punct → mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (X.glued p hp).data.u)
    (h0 : ∀ y, X.B.IsTrivialCyl y → (X.glued X.center X.center_mem).crSection δ (X.pr X.center y) = 0) : (X.glued p hp).CylHolomorphic := fun ζ hζ => by
  obtain ⟨y, hy, rfl⟩ := X.exists_pr p ζ
  have ht := trivial_of_pr hp ha hy hζ
  exact holAt_cyl K hp X.center_mem hr X.center_r hv rfl h ht (h0 y ht)

/-! ## 3. The path in the face -/

variable (X) in
/-- **A path of variations which opens the nodes**: `u(t) = openVar (χ(t))`, with `χ` smooth, `χ = 0` for `t ≤ 0` and `χ > 0` for `t > 0`, and values in a given set `U`. -/
structure OpenPath (U : Set (X.Var 0)) where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  zero : ∀ t ≤ 0, χ t = 0
  pos : ∀ t, 0 < t → 0 < χ t
  dom : ∀ t, X.nodeDir (χ t) ∈ X.varDom
  mem : ∀ t, X.openVar (χ t) ∈ U

/-- **There is such a path** in every open `U ∋ 0`. -/
theorem nonempty_openPath (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {U : Set (X.Var 0)} (hU : IsOpen U) (h0 : (0 : X.Var 0) ∈ U) : Nonempty (X.OpenPath U) := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), X.nodeDir s ∈ X.varDom ∧ X.openVar s ∈ U :=
    eventually_nodeDir.and ((continuousAt_openVar hs).eventually_mem (hU.mem_nhds (by rw [X.openVar_zero]; exact h0)))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ t, X.nodeDir (ε / 2 * Real.smoothTransition t) ∈ X.varDom ∧ X.openVar (ε / 2 * Real.smoothTransition t) ∈ U := fun t => h2 (by
    have h4 := Real.smoothTransition.nonneg t
    have h5 := Real.smoothTransition.le_one t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    nlinarith)
  exact ⟨⟨fun t => ε / 2 * Real.smoothTransition t, contDiff_const.mul Real.smoothTransition.contDiff, fun t ht => by rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero], fun t ht => mul_pos (half_pos hε) (Real.smoothTransition.pos_of_pos ht), fun t => (h3 t).1, fun t => (h3 t).2⟩⟩

namespace OpenPath

variable {U : Set (X.Var 0)} (γ : X.OpenPath U)

/-- The variation at the time `t`. -/
def u (t : ℝ) : X.Var 0 := X.openVar (γ.χ t)

/-- A path with values in a smaller set. -/
def mono {U' : Set (X.Var 0)} (h : U ⊆ U') : X.OpenPath U' := ⟨γ.χ, γ.smooth, γ.zero, γ.pos, γ.dom, fun t => h (γ.mem t)⟩

theorem u_mem (t : ℝ) : γ.u t ∈ U := γ.mem t

theorem u_zero {t : ℝ} (h : t ≤ 0) : γ.u t = 0 := by rw [u, γ.zero t h, X.openVar_zero]

theorem u_smooth (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (t : ℝ) : γ.u t ∈ X.Var.smooth := openVar_smooth hs (γ.dom t)

theorem isScSmooth_u (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : IsScSmooth (E := rnSc 1) (F := X.Var) univ fun q : Fin 1 → ℝ => γ.u (q 0) := isScSmooth_openVar hs γ.smooth γ.dom

/-- The point `p₀ + (0, u(t))` lies in the chart, and it is the point `r(p₀ + (0, u(t)))`. -/
theorem center_add_mem (t : ℝ) : X.center + X.ins 0 (γ.u t) ∈ X.O := openVar_mem_O (γ.dom t)

theorem var_u (t : ℝ) : X.var (γ.u t) = X.center + X.ins 0 (γ.u t) := var_eq_of_mem_O (γ.center_add_mem t)

theorem var_u_a (t : ℝ) (e : FloorNode X.B) : (X.var (γ.u t)).1.2.1 e = γ.χ t := by
  rw [γ.var_u]
  exact (zero_add ((γ.u t).1.1 e)).trans (X.openVar_a _ e)

theorem var_u_snd (t : ℝ) : (X.var (γ.u t)).2 = 0 := by
  rw [γ.var_u]
  exact (zero_add (γ.u t).2).trans (X.openVar_snd _)

theorem mapOf_var_u (t : ℝ) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) (hy : y ∉ X.B.punct) : mapOf δ X.𝓕.𝔅 X.L X.hB (X.var (γ.u t)).1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y := by
  rw [u, var_openVar (γ.dom t)]
  exact mapOf_openVar (γ.dom t) ht hy

/-- **The buildings of the path are holomorphic on their trivial cylinders**, if the building at the centre is. -/
theorem cylHolomorphic [CompactSpace Q] (K : X.CRData) (t : ℝ) (hp : X.var (γ.u t) ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO (X.var (γ.u t))) H X.B.u (X.glued (X.var (γ.u t)) hp).data.u)
    (h0 : ∀ y, X.B.IsTrivialCyl y → (X.glued X.center X.center_mem).crSection δ (X.pr X.center y) = 0) : (X.glued (X.var (γ.u t)) hp).CylHolomorphic :=
  cylHolomorphic_glued K hp (X.var_r _) (γ.var_u_snd t) (fun _ h1 h2 => γ.mapOf_var_u t h1 h2) ha h0

end OpenPath

end ChartData

/-! ## 4. The path of objects -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U)

theorem smooth_v₀ (F : FaceSetup a x 𝒥) : F.X.v₀ ∈ (ZSp δ F.X.hB F.X.N).smooth := F.smooth_center

variable (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

/-- **The path of objects** `g(u(q))`. -/
def pathPt (q : Fin 1 → ℝ) : a.S.A.Obj := (F.germ G Λ).pt (γ.u (q 0))

/-- The path of the parts `g_b(u(q))`. -/
def pathPtb (b : 𝒥) (q : Fin 1 → ℝ) : a.S.A.Obj := (F.germ G Λ).ptb b (γ.u (q 0))

theorem pathPt_zero {q : Fin 1 → ℝ} (h : q 0 ≤ 0) : pathPt G γ Λ q = a.S.A.X.PObj.levelVal 1 x := by rw [pathPt, γ.u_zero h]; exact (F.germ G Λ).pt_zero

theorem pathPtb_zero (b : 𝒥) {q : Fin 1 → ℝ} (h : q 0 ≤ 0) : pathPtb G γ Λ b q = a.S.A.X.PObj.levelVal 1 (F.xb b) := by rw [pathPtb, γ.u_zero h]; exact (F.germ G Λ).ptb_zero b

theorem isScSmoothMap_pathPt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj (pathPt G γ Λ) :=
  isScSmoothMap_rn_chart_symm F.T.chart.isChart (IsScSmooth.comp (isScDomain_univ _) (relOpen_univ' G.isOpen).isScDomain G.smooth_g (γ.isScSmooth_u F.smooth_v₀) fun q _ => γ.u_mem (q 0)) fun q => (F.germ G Λ).maps_g (γ.u_mem (q 0))

theorem isScSmoothMap_pathPtb (b : 𝒥) : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj (pathPtb G γ Λ b) :=
  isScSmoothMap_rn_chart_symm (F.Tb b).chart.isChart (IsScSmooth.comp (isScDomain_univ _) (relOpen_univ' G.isOpen).isScDomain (G.smooth_gb b) (γ.isScSmooth_u F.smooth_v₀) fun q _ => γ.u_mem (q 0)) fun q => (F.germ G Λ).maps_gb b (γ.u_mem (q 0))

variable [Finite 𝒥]

/-- **For `t > 0` the building over the part `b` has one floor and no nodes.** -/
theorem isSmoothFloor_pathPtb (b : 𝒥) {q : Fin 1 → ℝ} (h : 0 < q 0) : ((F.Tb b).bld (pathPtb G γ Λ b q)).IsSmoothFloor := by
  have hE : IsEmpty (Fin (F.𝔓.C b).top) := by rw [(F.𝔮 b).top]; infer_instance
  have h1 : ((F.Tb b).pt (pathPtb G γ Λ b q)).1 = F.gb b (γ.u (q 0)) := ptb_ptb G Λ b (γ.u_mem (q 0))
  refine (isSmoothFloor_glued_iff (X := F.Xb b) ((F.Tb b).pt (pathPtb G γ Λ b q)).2).2 ⟨fun m => hE.elim m, fun e => ?_⟩
  have h2 : (F.gb b (γ.u (q 0))).1.2.1 e = γ.χ (q 0) := γ.var_u_a (q 0) ((F.𝔮 b).agree.resNode e)
  have h3 : ((F.Tb b).pt (pathPtb G γ Λ b q)).1.1.2.1 e = γ.χ (q 0) := (congrArg (fun p : (F.Xb b).Sp 0 => p.1.2.1 e) h1).trans h2
  exact fun h4 => (γ.pos _ h).ne' (Complex.ofReal_eq_zero.1 (h3.symm.trans h4))

theorem pathPt_mem (q : Fin 1 → ℝ) : pathPt G γ Λ q ∈ F.T.V := pt_mem G Λ (γ.u_mem (q 0))

theorem pathPtb_mem (b : 𝒥) (q : Fin 1 → ℝ) : pathPtb G γ Λ b q ∈ (F.Tb b).V := ptb_mem G Λ b (γ.u_mem (q 0))

/-- **The buildings over the path are holomorphic on their trivial cylinders.** -/
theorem cylHolomorphic_pathPt (h : F.CylHol) (q : Fin 1 → ℝ) : (F.T.bld (pathPt G γ Λ q)).CylHolomorphic := by
  have := Fintype.ofFinite 𝒥
  have h0 : ∀ y, F.X.B.IsTrivialCyl y → (F.X.glued F.X.center F.X.center_mem).crSection δ (F.X.pr F.X.center y) = 0 := fun y hy => crSection_eq_zero_at.2 (holAt_center G h y hy)
  have h1 := γ.cylHolomorphic F.K (q 0) (G.var_mem (γ.u_mem (q 0))) (G.area _ (γ.u_mem (q 0)) _) h0
  have key : ∀ p : F.X.O, p.1 = F.X.var (γ.u (q 0)) → (F.X.glued p.1 p.2).CylHolomorphic := by
    rintro ⟨p, hp⟩ (rfl : p = _)
    exact h1
  exact key _ (pt_pt G Λ (γ.u_mem (q 0)))

end FaceSetup

/-! ## 5. The maps `Λ` which determine the forms on the trivial cylinders -/

namespace FaceSetup

variable [DecidableEq ι] {Φ : Q → ι → ℝ} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥]

/-- **The maps `Λ_z` determine the forms on the trivial cylinders**, over all points of the chart with `r = 0` at which the map on the trivial cylinders is the one at the centre. -/
def CylInj (F : FaceSetup a x 𝒥) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) : Prop :=
  ∀ q : F.X.O, (∀ m, q.1.1.1 m = 0) → (∀ y, F.B.IsTrivialCyl y → y ∉ (endSystem δ F.X.hB).pts → (F.X.glued q.1 q.2).data.u (ChartData.pr (X := F.X) q.1 y) = (F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center y)) →
    ∀ ξ : F.X.Fm.levelSub (F.K.model.fib q) 0, (∀ z, Λ z ξ.1 = 0) → ∀ y, F.B.IsTrivialCyl y → (F.K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 (ChartData.pr (X := F.X) q.1 y) = 0

/-- **The germ of the variations of a building together with its pieces**, as in `FaceSetup.exists_pieceVariations`, for every domain `U`, with maps `Λ` which determine the forms on the trivial cylinders. -/
theorem exists_pieceVariations_inj (𝒜 : Ambient J Φ) (hO : OntoCylStatement (δ := δ) 𝒜) [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (F : FaceSetup a x 𝒥) (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) :
    ∃ Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ), F.VanishCond Λ ∧ F.CylInj Λ ∧
      ∀ (U : Set (F.X.Var 0)) (G : F.GermDom U), IsFaceGerm F.T F.xb F.Tb (F.germ G Λ) ∧ (F.CylHol → PieceVariations F.T F.xb F.Tb 𝒜 (F.germ G Λ)) := by
  obtain ⟨Λ, h1, h2, h3, h4, h5⟩ := ChartData.exists_cylMaps_inj 𝒜 F.S F.K F.smooth_center (F.T.pt (a.S.A.X.PObj.levelVal 1 x)) F.pt_center
  exact ⟨Λ, h1, h5, fun U G => ⟨isFaceGerm G Λ hP, fun h0 => pieceVariations_germ G hP ha hF h1 h2 (h3 h0) (h4 (F.ontoCyl hO h0))⟩⟩

end FaceSetup

end SFT
