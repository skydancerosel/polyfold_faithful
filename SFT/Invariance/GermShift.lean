import SFT.Perturbation.ProductPositionVariations

/-!
# Germs of variations from compatible charts, at every point

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §13.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14.

A system of compatible charts (`FaceSetup`) at `x` gives a germ of variations at `x`. The same variations, seen from a point `g(u₀)` with `u₀` smooth, are a germ at this point.

* `ChartTriv.move`: the same trivialization at another object of its domain;
* `VarGerm.shift`: the germ `u ↦ g(u₀ + u)`; `VarGerm.shift_zero`: for `u₀ = 0` it is the given germ;
* **`FaceSetup.germShift`**: the germ of a system of compatible charts, seen from the point `g(u₀)`; its tangent vectors are reduced.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

universe u

namespace SFT

/-! ## 1. The shift of a germ -/

/-- The translation by a smooth vector is sc-smooth. -/
theorem isScSmooth_const_add {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) {u₀ : V 0} (h₀ : u₀ ∈ V.smooth) : IsScSmooth (E := V) (F := V) U fun u => u₀ + u :=
  (isScSmooth_const_of_mem_smooth (relOpen_univ' hU).isScDomain h₀).add (relOpen_univ' hU).isScDomain (isScSmooth_id (relOpen_univ' hU).isScDomain)

/-- `(u, w) ↦ (u₀ + u, w)` is sc-smooth. -/
theorem isScSmooth_const_add_prod {V F : ScBanach} {U : Set (V 0)} (hU : IsOpen U) {u₀ : V 0} (h₀ : u₀ ∈ V.smooth) : IsScSmooth (E := V.prod F) (F := V.prod F) (U ×ˢ (univ : Set (F 0))) fun p => (u₀ + p.1, p.2) := by
  have hd := ((relOpen_univ' hU).prod_univ F).isScDomain
  exact IsScSmooth.scPair hd (IsScSmooth.comp hd (relOpen_univ' hU).isScDomain (isScSmooth_const_add hU h₀) ((ScBanach.prodFstOp V F).isScSmooth hd) fun _ hp => hp.1) ((ScBanach.prodSndOp V F).isScSmooth hd)

end SFT

namespace Polyfold.SBLocalization.VarGerm

open StrongBundle StrongRetr MPolyfold Linearization15 SFT

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

theorem isOpen_shift (𝔤 : VarGerm A x xb G) (u₀ : 𝔤.V 0) : IsOpen {u | u₀ + u ∈ 𝔤.U} := 𝔤.isOpen.preimage (continuous_const.add continuous_id)

/-- **The variations seen from the point `g(u₀)`**: `u ↦ g(u₀ + u)`, with the parts `g_b(u₀ + u)` and the maps `n_b(u₀ + u)`, `n_y(u₀ + u)`. The vector `u₀` is smooth, and the tangent vectors at `u₀` are reduced. -/
def shift (𝔤 : VarGerm A x xb G) {u₀ : 𝔤.V 0} (hu : u₀ ∈ 𝔤.U) (h₀ : u₀ ∈ 𝔤.V.smooth) {x' : A.X.PObj.Level 1} {xb' : B → A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x' = 𝔤.pt u₀) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb' b) = 𝔤.ptb b u₀)
    (hr : ∀ (v : 𝔤.V 0) (k : ℕ) (W : ScBanach) (T : ScIso 𝔤.c.φ.model.E ((ScBanach.const (Fin k → ℝ)).prod W)), 𝔤.c.φ.model.C = T 0 ⁻¹' quadrant k W 0 → scDeriv {u | u₀ + u ∈ 𝔤.U} (fun u => 𝔤.g (u₀ + u)) 0 v ∈ minimalSubspaceWith T (𝔤.c.φ (A.X.PObj.levelVal 1 x'))) :
    VarGerm A x' xb' G where
  V := 𝔤.V
  U := {u | u₀ + u ∈ 𝔤.U}
  isOpen := 𝔤.isOpen_shift u₀
  zero_mem := (congrArg (· ∈ 𝔤.U) (add_zero u₀)).mpr hu
  c := 𝔤.c
  isChart := 𝔤.isChart
  mem := hx ▸ 𝔤.c.φ.symm_mapsTo (𝔤.maps_g hu)
  cb := 𝔤.cb
  isChartb := 𝔤.isChartb
  memb b := hxb b ▸ (𝔤.cb b).φ.symm_mapsTo (𝔤.maps_gb b hu)
  g u := 𝔤.g (u₀ + u)
  smooth_g := IsScSmooth.comp (relOpen_univ' (𝔤.isOpen_shift u₀)).isScDomain (relOpen_univ' 𝔤.isOpen).isScDomain 𝔤.smooth_g (isScSmooth_const_add (𝔤.isOpen_shift u₀) h₀) fun _ h => h
  maps_g _ h := 𝔤.maps_g h
  g_zero := (congrArg 𝔤.g (add_zero u₀)).trans ((𝔤.c.φ.apply_symm_apply (𝔤.maps_g hu)).symm.trans (congrArg 𝔤.c.φ hx.symm))
  reduced := hr
  gb b u := 𝔤.gb b (u₀ + u)
  smooth_gb b := IsScSmooth.comp (relOpen_univ' (𝔤.isOpen_shift u₀)).isScDomain (relOpen_univ' 𝔤.isOpen).isScDomain (𝔤.smooth_gb b) (isScSmooth_const_add (𝔤.isOpen_shift u₀) h₀) fun _ h => h
  maps_gb b _ h := 𝔤.maps_gb b h
  gb_zero b := (congrArg (𝔤.gb b) (add_zero u₀)).trans (((𝔤.cb b).φ.apply_symm_apply (𝔤.maps_gb b hu)).symm.trans (congrArg (𝔤.cb b).φ (hxb b).symm))
  n b u := 𝔤.n b (u₀ + u)
  smooth_n b := IsScSmooth.comp ((relOpen_univ' (𝔤.isOpen_shift u₀)).prod_univ 𝔤.c.F).isScDomain ((relOpen_univ' 𝔤.isOpen).prod_univ 𝔤.c.F).isScDomain (𝔤.smooth_n b) (isScSmooth_const_add_prod (𝔤.isOpen_shift u₀) h₀) fun _ h => ⟨h.1, mem_univ _⟩
  nY y u := 𝔤.nY y (u₀ + u)
  smooth_nY y := IsScSmooth.comp ((relOpen_univ' (𝔤.isOpen_shift u₀)).prod_univ 𝔤.c.F).isScDomain ((relOpen_univ' 𝔤.isOpen).prod_univ 𝔤.c.F).isScDomain (𝔤.smooth_nY y) (isScSmooth_const_add_prod (𝔤.isOpen_shift u₀) h₀) fun _ h => ⟨h.1, mem_univ _⟩

section

variable (𝔤 : VarGerm A x xb G) {u₀ : 𝔤.V 0} (hu : u₀ ∈ 𝔤.U) (h₀ : u₀ ∈ 𝔤.V.smooth) {x' : A.X.PObj.Level 1} {xb' : B → A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x' = 𝔤.pt u₀) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb' b) = 𝔤.ptb b u₀) (hr)

theorem pt_shift (u : 𝔤.V 0) : (𝔤.shift hu h₀ hx hxb hr).pt u = 𝔤.pt (u₀ + u) := rfl

theorem ptb_shift (b : B) (u : 𝔤.V 0) : (𝔤.shift hu h₀ hx hxb hr).ptb b u = 𝔤.ptb b (u₀ + u) := rfl

include hu in
/-- A property which holds on the domain of the germ holds near `0` for the shift. -/
theorem eventually_shift {p : 𝔤.V 0 → Prop} (h : ∀ u ∈ 𝔤.U, p u) : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), p (u₀ + u) :=
  Filter.eventually_of_mem ((𝔤.isOpen_shift u₀).mem_nhds ((congrArg (· ∈ 𝔤.U) (add_zero u₀)).mpr hu)) fun _ h' => h _ h'

end

/-- **For `u₀ = 0` the shift is the given germ.** -/
theorem shift_zero (𝔤 : VarGerm A x xb G) (hr) : 𝔤.shift 𝔤.zero_mem (Submodule.zero_mem _) 𝔤.pt_zero.symm (fun b => (𝔤.ptb_zero b).symm) hr = 𝔤 := by
  obtain ⟨V, U, _, _, c, _, _, cb, _, _, g, _, _, _, _, gb, _, _, _, n, _, nY, _⟩ := 𝔤
  simp only [shift, zero_add, ofPred_mem_eq]

end Polyfold.SBLocalization.VarGerm

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

/-! ## 2. The shifted germs of a system of compatible charts -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- **The same trivialization at another object of its domain.** -/
def ChartTriv.move {x : a.S.A.Obj} (T : ChartTriv a x) {y : a.S.A.Obj} (hy : y ∈ T.V) : ChartTriv a y := ⟨T.i, T.ψ, T.ψinv, T.Φ, T.Φinv, T.V, T.V', T.iso, hy, T.orbit⟩

theorem ChartTriv.move_self {x : a.S.A.Obj} (T : ChartTriv a x) : T.move T.mem = T := rfl

theorem ChartTriv.bld_move {x : a.S.A.Obj} (T : ChartTriv a x) {y : a.S.A.Obj} (hy : y ∈ T.V) (z : a.S.A.Obj) : (T.move hy).bld z = T.bld z := rfl

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type}

/-- The tangent vectors along `u ↦ g(u₀ + u)` are reduced. -/
theorem FaceSetup.GermDom.reduced_shift {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (v : F.X.Var 0) (k : ℕ) (W : ScBanach) (T' : ScIso F.X.Sp ((ScBanach.const (Fin k → ℝ)).prod W))
    (hT' : {p : F.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} = T' 0 ⁻¹' quadrant k W 0) (z : F.X.Sp 0) : scDeriv (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) 0 v ∈ minimalSubspaceWith T' z := by
  have hO : IsOpen {u | u₀ + u ∈ U} := G.isOpen.preimage (continuous_const.add continuous_id)
  have hz : (0 : F.X.Var 0) ∈ {u | u₀ + u ∈ U} := (congrArg (· ∈ U) (add_zero u₀)).mpr hu
  have hs : IsScSmooth (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} fun u => F.X.var (u₀ + u) := IsScSmooth.comp (F := F.X.Var) (g := F.X.var) (relOpen_univ' hO).isScDomain (relOpen_univ' G.isOpen).isScDomain G.smooth_g (isScSmooth_const_add hO h₀) fun _ h => h
  have hd : ∀ m, (show F.X.Sp 0 from scDeriv (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) 0 v).1.1 m = 0 := fun m => by
    let T : ScOperator F.X.Sp (ScBanach.const (Fin F.B.top → ℝ)) := (ScBanach.prodFstOp (ScBanach.const (Fin F.B.top → ℝ)) ((ScBanach.const (FloorNode F.B → ℂ)).prod (ZSp δ F.hB F.N))).comp (ScBanach.prodFstOp (GSp δ F.hB F.N) (ScBanach.const F.D.𝓕.DefPar))
    have h1 := scDeriv_op_comp hO hz T hs v
    have h2 : (fun u => T 0 (F.X.var (u₀ + u))) = fun _ => (0 : (ScBanach.const (Fin F.B.top → ℝ)) 0) := funext fun u => funext fun m => F.X.var_r _ m
    rw [h2] at h1
    have h3 : scDeriv (E := F.X.Var) (F := ScBanach.const (Fin F.B.top → ℝ)) {u | u₀ + u ∈ U} (fun _ => (0 : (ScBanach.const (Fin F.B.top → ℝ)) 0)) 0 v = 0 := by
      have h4 : IsScSmooth (E := F.X.Var) (F := ScBanach.const (Fin F.B.top → ℝ)) univ (fun _ => (0 : (ScBanach.const (Fin F.B.top → ℝ)) 0)) := isScSmooth_const_of_mem_smooth (isScDomain_univ _) (Submodule.zero_mem _)
      rw [scDeriv_shrink (U := univ) hO (subset_univ _) hz h4.isSc1]
      exact scDeriv_const_apply (Submodule.zero_mem _) _ _
    exact congrFun (h1.symm.trans h3) m
  exact mem_minimalSubspaceWith_of_neg_mem T' hT' (fun m => (hd m).ge) (fun m => ((congrArg Neg.neg (hd m)).trans neg_zero).ge) z

/-- **The germ of a system of compatible charts, seen from the point `g(u₀)`.** -/
def FaceSetup.germShift (F : FaceSetup a x 𝒥) {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth)
    {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀) (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀) : VarGerm a.S.A x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι :=
  (F.germ G Λ).shift hu h₀ hx hxb fun v k W T' hT' => G.reduced_shift hu h₀ v k W T' hT' _

end SFT
