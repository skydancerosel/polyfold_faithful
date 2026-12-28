import SFT.Invariance.SphereFormCut
import SFT.Invariance.SphereGermOperators
import SFT.Invariance.SphereKernel
import SFT.Invariance.SphereOnto
import SFT.Invariance.ConstSphereGeneral

/-!
# Two charts with a map between them, and the germ which it gives

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 15 and 18; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), 15.3.

Let `X`, `X'` be charts of the space of buildings with one floor at the centre. A `ChartPair` is an sc-smooth map `m` from the parameters of `X` to the parameters of `X'`, which preserves the centres, together with a linear map `T` of the forms over it, such that `∂̄_J̃` over `p` goes to `∂̄_J̃` over `m(p)`, and such that a form `ξ` is determined by `T ξ` and its values on a set `C`.

* **`ChartPair.germ`**: the germ of the variations of an object `x` over the centre of `X`, with one part: the object `x'` over the centre of `X'`.
* `ChartPair.dY_germ`, `ChartPair.scDeriv_g`: its derivatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **A map between two charts.** -/
structure ChartPair (i i' : CRChart δ fun _ => True) (C : Set i.X.Srf.S) where
  /-- a neighbourhood of the centre -/
  dom : Set (i.X.Sp 0)
  isOpen_dom : IsOpen dom
  center_dom : i.X.center ∈ dom
  /-- the map of the parameters -/
  m : i.X.Sp 0 → i'.X.Sp 0
  smooth : IsScSmooth (E := i.X.Sp) (F := i'.X.Sp) univ m
  center : m i.X.center = i'.X.center
  maps : ∀ p ∈ i.X.O, p ∈ dom → m p ∈ i'.X.O
  /-- the map of the forms -/
  T : ScOperator i.X.Fm i'.X.Fm
  fib : ∀ p (hp : p ∈ i.X.O) (hd : p ∈ dom), ∀ ξ ∈ i.D.model.fib ⟨p, hp⟩, T 0 ξ ∈ i'.D.model.fib ⟨m p, maps p hp hd⟩
  sec : ∀ p ∈ i.X.O, p ∈ dom → T 0 (i.D.s p) = i'.D.s (m p)
  inj : ∀ ξ : i.X.Fm 0, T 0 ξ = 0 → (∀ y ∈ C, evF 0 y ξ = 0) → ξ = 0

/-- Every element of the fibre is the vector of an object. -/
theorem _root_.SFT.ChartTriv.exists_vec_eq {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) {y : R.S.A.Obj} (hy : y ∈ T.V) {ξ : T.i.X.Fm 0} (h : ξ ∈ T.i.D.model.fib (T.pt y)) : ∃ w : R.S.A.P ⁻¹' {y}, T.vec w.1 = ξ :=
  ⟨⟨T.ofVec (fun _ => ξ) y, T.isSection_ofVec _ y⟩, T.i.D.formOf_inj ((T.up_form hy _).symm.trans (T.up_form_ofVec (fun _ => ξ) hy h _ rfl))⟩

namespace ChartPair

variable {i i' : CRChart δ fun _ => True} {C : Set i.X.Srf.S} (P : ChartPair i i' C) {R : CRRep δ}

/-- The identity of a chart. -/
def refl (i : CRChart δ fun _ => True) (C : Set i.X.Srf.S) : ChartPair i i C where
  dom := univ
  isOpen_dom := isOpen_univ
  center_dom := mem_univ _
  m := id
  smooth := isScSmooth_id (isScDomain_univ _)
  center := rfl
  maps _ hp _ := hp
  T := ScOperator.id _
  fib _ _ _ _ hξ := hξ
  sec _ _ _ := rfl
  inj _ h _ := h

section Germ

variable {x x' : R.S.A.X.PObj.Level 1} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (t' : TrivAt R i' (R.S.A.X.PObj.levelVal 1 x'))

/-- The variations for which all points lie in the charts. -/
def varSet₀ : Set (i.X.Var 0) := {u | u ∈ i.X.varDom ∧ i.X.var u ∈ P.dom ∧ (∃ hp : i.X.var u ∈ i.X.O, (ULift.up ⟨i.X.var u, hp⟩ : i.X.Space) ∈ t.V') ∧ ∃ hp : P.m (i.X.var u) ∈ i'.X.O, (ULift.up ⟨P.m (i.X.var u), hp⟩ : i'.X.Space) ∈ t'.V'}

/-- The interior of this set. -/
def varSet : Set (i.X.Var 0) := interior (P.varSet₀ t t')

theorem zero_mem_varSet (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) : (0 : i.X.Var 0) ∈ P.varSet t t' := by
  rw [varSet, mem_interior_iff_mem_nhds]
  have h2 : ContinuousAt i.X.var 0 := (i.X.isScSmooth_var h).isSc1.isSc0.continuousOn_base.continuousAt (i.X.isOpen_varDom.mem_nhds i.X.zero_mem_varDom)
  have h3 : ContinuousAt (fun u => P.m (i.X.var u)) 0 := ContinuousAt.comp (g := P.m) (P.smooth.isSc1.isSc0.continuousOn_base.continuousAt univ_mem) h2
  have h1 : ∀ᶠ p in 𝓝 i'.X.center, ∀ hp : p ∈ i'.X.O, (ULift.up ⟨p, hp⟩ : i'.X.Space) ∈ t'.V' := (eventually_space (x := i'.X.centerPt)).1 (t'.iso.base.isOpen_target.mem_nhds (t'.center ▸ t'.iso.base.mapsTo t'.mem))
  unfold ContinuousAt at h2 h3
  rw [i.X.var_zero] at h2
  have h30 : P.m (i.X.var 0) = i'.X.center := (congrArg P.m i.X.var_zero).trans P.center
  replace h3 : Tendsto (fun u => P.m (i.X.var u)) (𝓝 0) (𝓝 i'.X.center) := h30 ▸ h3
  filter_upwards [i.X.isOpen_varDom.mem_nhds i.X.zero_mem_varDom, h2 (P.isOpen_dom.mem_nhds P.center_dom), i.X.eventually_var_mem_space h t.iso.base.isOpen_target (t.center ▸ t.iso.base.mapsTo t.mem), h3.eventually h1] with u h4 h5 h6 h7
  exact ⟨h4, h5, h6, P.maps _ h6.choose h5, h7 _⟩

theorem isOpen_varSet : IsOpen (P.varSet t t') := isOpen_interior

theorem varSet_subset {u : i.X.Var 0} (hu : u ∈ P.varSet t t') : u ∈ i.X.varDom ∧ i.X.var u ∈ P.dom ∧ (∃ hp : i.X.var u ∈ i.X.O, (ULift.up ⟨i.X.var u, hp⟩ : i.X.Space) ∈ t.V') ∧ ∃ hp : P.m (i.X.var u) ∈ i'.X.O, (ULift.up ⟨P.m (i.X.var u), hp⟩ : i'.X.Space) ∈ t'.V' :=
  (interior_subset : P.varSet t t' ⊆ P.varSet₀ t t') hu

theorem isScSmooth_g (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) : IsScSmooth (E := i.X.Var) (F := i.X.Sp) (P.varSet t t') i.X.var :=
  (i.X.isScSmooth_var h).of_subset (relOpen_univ' (P.isOpen_varSet t t')).isScDomain fun _ hu => (P.varSet_subset t t' hu).1

theorem isScSmooth_gb (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) : IsScSmooth (E := i.X.Var) (F := i'.X.Sp) (P.varSet t t') (fun u => P.m (i.X.var u)) :=
  IsScSmooth.comp (relOpen_univ' (P.isOpen_varSet t t')).isScDomain (isScDomain_univ _) P.smooth (P.isScSmooth_g t t' h) (mapsTo_univ _ _)

theorem isScSmooth_op {G : ScBanach} (S : ScOperator i.X.Fm G) : IsScSmooth (E := i.X.Var.prod i.X.Fm) (F := G) (P.varSet t t' ×ˢ (univ : Set (i.X.Fm 0))) (fun p => S 0 p.2) := by
  have h0 := ((relOpen_univ' (P.isOpen_varSet t t')).prod_univ i.X.Fm).isScDomain
  exact IsScSmooth.comp h0 (isScDomain_univ _) (S.isScSmooth (isScDomain_univ _)) (((i.X.Var.prodSndOp i.X.Fm).isScSmooth (isScDomain_univ _)).of_subset h0 (subset_univ _)) (mapsTo_univ _ _)

theorem exists_fib (w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) : ∃ w' : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x'}, t'.toTriv.vec w'.1 = P.T 0 (t.toTriv.vec w.1) := by
  have h1 : t.toTriv.vec w.1 ∈ i.D.model.fib (t.toTriv.pt (R.S.A.X.PObj.levelVal 1 x)) := t.toTriv.vec_mem t.mem w.2
  rw [show t.toTriv.pt (R.S.A.X.PObj.levelVal 1 x) = ⟨i.X.center, i.X.center_mem⟩ from congrArg ULift.down t.center] at h1
  have h2 := P.fib _ i.X.center_mem P.center_dom _ h1
  have h3 : P.T 0 (t.toTriv.vec w.1) ∈ i'.D.model.fib (t'.toTriv.pt (R.S.A.X.PObj.levelVal 1 x')) := by
    rw [show t'.toTriv.pt (R.S.A.X.PObj.levelVal 1 x') = ⟨P.m i.X.center, P.maps _ i.X.center_mem P.center_dom⟩ from (congrArg ULift.down t'.center).trans (Subtype.ext P.center.symm)]; exact h2
  exact t'.toTriv.exists_vec_eq t'.mem h3

theorem reduced_g (ht : i.X.B.top = 0) (k : ℕ) (W : ScBanach) (T : ScIso t.toTriv.chart.φ.model.E ((ScBanach.const (Fin k → ℝ)).prod W)) (hT : t.toTriv.chart.φ.model.C = T 0 ⁻¹' quadrant k W 0) (z z' : t.toTriv.chart.φ.model.E 0) :
    z ∈ minimalSubspaceWith T z' := by
  have h1 : t.toTriv.chart.φ.model.C = univ := eq_univ_of_forall fun p m => (Fin.cast ht m).elim0
  obtain rfl := eq_zero_of_quadrant_univ T (h1.symm.trans hT)
  exact (mem_minimalSubspaceWith T).2 fun i => i.elim0

theorem sec_principal (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hsec : IsSection R.S.A.P R.F) {u : i.X.Var 0} (hu : u ∈ P.varSet t t') :
    P.T 0 (show i.X.Fm 0 from t.toTriv.chart.principal R.F (i.X.var u)) = t'.toTriv.chart.principal R.F (P.m (i.X.var u)) := by
  obtain ⟨-, h2, ⟨h3, h4⟩, h5, h6⟩ := P.varSet_subset t t' hu
  refine (congrArg (P.T 0) (t.toTriv.principal_chart hR hsec h3 h4)).trans ((P.sec _ h3 h2).trans ?_)
  exact (t'.toTriv.principal_chart hR hsec h5 h6).symm

/-- **The germ of the variations of `x` with the part `x'`.** -/
def germ (ht : i.X.B.top = 0) (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hsec : IsSection R.S.A.P R.F) :
    PartGerm R.S.A R.F x (fun _ : Unit => x') (Y := C) (fun _ => ScBanach.const (E2 →L[ℝ] Cx (RN i.X.N))) where
  V := i.X.Var
  U := P.varSet t t'
  isOpen := P.isOpen_varSet t t'
  zero_mem := P.zero_mem_varSet t t' h
  c := t.toTriv.chart
  isChart := t.toTriv.isChart_chart
  mem := t.mem_source
  cb _ := t'.toTriv.chart
  isChartb _ := t'.toTriv.isChart_chart
  memb _ := t'.mem_source
  g := i.X.var
  smooth_g := P.isScSmooth_g t t' h
  maps_g _ hu := t.toTriv.mem_chart_O.2 (P.varSet_subset t t' hu).2.2.1
  g_zero := i.X.var_zero.trans t.chart_center.symm
  reduced v k W T hT := reduced_g t ht k W T hT _ _
  gb _ u := P.m (i.X.var u)
  smooth_gb _ := P.isScSmooth_gb t t' h
  maps_gb _ _ hu := t'.toTriv.mem_chart_O.2 (P.varSet_subset t t' hu).2.2.2
  gb_zero _ := (congrArg P.m i.X.var_zero).trans (P.center.trans t'.chart_center.symm)
  n _ _ := (P.T 0).toLinearMap
  smooth_n _ := P.isScSmooth_op t t' P.T
  nY y _ := (evF 0 y.1).toLinearMap
  smooth_nY y := P.isScSmooth_op t t' (evOp i.X y.1)
  n_fib _ w := P.exists_fib t t' w
  n_f _ _ hu := P.sec_principal t t' hR hsec hu
  inj _ h1 h2 := t.toTriv.chart.fiberLin_injective t.mem_source ((P.inj _ (h1 ()) fun y hy => h2 ⟨y, hy⟩).trans (map_zero _).symm)

set_option maxHeartbeats 1000000 in
/-- **The derivative of the values of the section along the germ.** -/
theorem dY_germ (ht : i.X.B.top = 0) (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hsec : IsSection R.S.A.P R.F) (y : C) (v : i.X.Var 0) :
    (P.germ t t' ht h hR hsec).dY R.F y v = evF 0 y.1 (scDeriv (E := i.X.Var) (F := i.X.Fm) i.X.varDom (fun u => i.D.s (i.X.var u)) 0 v) := by
  have hU := P.isOpen_varSet t t'
  have hUd := (relOpen_univ' hU).isScDomain
  have h01 : (0 : i.X.Var 1) ∈ i.X.Var.lvlSet (P.varSet t t') 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact P.zero_mem_varSet t t' h
  have hsub : P.varSet t t' ⊆ i.X.varDom := fun _ hu => (P.varSet_subset t t' hu).1
  have hs := (i.D.isScSmooth_var h).of_subset hUd hsub
  have h1 := scDeriv_comp_apply' (relOpen_univ' hU) (relOpen_univ' isOpen_univ) hs.isSc1 ((evOp i.X y.1).isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) h01 v
  rw [(evOp i.X y.1).scDeriv_eq (isScDomain_univ _) (by rw [ScBanach.mem_lvlSet]; exact mem_univ _), scDeriv_shrink hU hsub (P.zero_mem_varSet t t' h) (i.D.isScSmooth_var h).isSc1] at h1
  refine Eq.trans ?_ h1.symm
  refine (scDeriv_congr (E' := ScBanach.const (E2 →L[ℝ] Cx (RN i.X.N))) (f' := fun u => (P.germ t t' ht h hR hsec).nY y u ((P.germ t t' ht h hR hsec).c.principal R.F ((P.germ t t' ht h hR hsec).g u))) hUd (IsScSmooth.comp hUd (isScDomain_univ _) ((evOp i.X y.1).isScSmooth (isScDomain_univ _)) hs (mapsTo_univ _ _)).isSc1 (fun u hu => ?_) h01 v).symm
  obtain ⟨-, -, ⟨h3, h4⟩, -⟩ := P.varSet_subset t t' hu
  exact congrArg (evF 0 y.1) (t.toTriv.principal_chart hR hsec h3 h4).symm

/-- The derivative of the variations of `x`. -/
theorem scDeriv_g (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) (v : i.X.Var 0) : scDeriv (E := i.X.Var) (F := i.X.Sp) (P.varSet t t') i.X.var 0 v = i.X.dVar v :=
  congrArg (fun L : i.X.Var 0 →L[ℝ] i.X.Sp 0 => L v) (scDeriv_shrink (P.isOpen_varSet t t') (fun _ hu => (P.varSet_subset t t' hu).1) (P.zero_mem_varSet t t' h) (i.X.isScSmooth_var h).isSc1)

end Germ
end ChartPair
end SFT
