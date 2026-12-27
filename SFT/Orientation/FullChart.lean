import SFT.Orientation.CentreOr
import SFT.Filler.SectionFredholmCR
import SFT.Building.FilledClassical
import GWMemoir.General.OrientationField

/-!
# A chart of the bundle over the space of buildings without a retraction, at a building with one floor and no nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.1–2.6.5 and 8.10.

At a building with one floor and no nodes nothing is glued. The coordinates by sections along the map of the centre and the change of the fibres `Fc` give a strong bundle chart of the bundle over the space of buildings whose model is an open part of a partial quadrant and whose fibres are the
whole space of the forms along the map of the centre.

* `RetractBundle.triv`: the trivial bundle over a relatively open subset of a partial quadrant.
* **`RetractBundle.exists_localIso_triv`**: a parametrization of a part of the base by such a set and a family of isomorphisms of the fibres give a local isomorphism with the trivial bundle.
* `TrivIso`, `TrivIso.chart`: a trivialization and its strong bundle chart, which has no retraction; `ChartTriv.exists_localIso_full`: the trivialization at a building with one floor and no nodes.
* **`ChartTriv.exists_fullChart`**: in this chart the principal part of `∂̄_J̃` near the centre is the filled section `p ↦ A(F(p)) s(F(p))`; its linearizations are the classical derivatives, continuous in the operator norm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. The trivial bundle -/

namespace RetractBundle

variable {E E' F F' : ScBanach} {C O : Set (E 0)} {C' W : Set (E' 0)}

/-- **The trivial bundle `W ◁ F`** over a relatively open subset `W` of a partial quadrant. -/
def triv (F : ScBanach) (hW : IsRelOpenInQuadrant E' C' W) : RetractBundle E' F C' W where
  U := W
  R := id
  relOpen := hW
  isRetraction := isStrongBundleRetraction_id_of_relOpen hW
  retract_eq := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hu; exact ⟨u, hu, rfl⟩

theorem mem_fib_triv (hW : IsRelOpenInQuadrant E' C' W) (u : W) (ξ : F 0) : ξ ∈ (triv F hW).fib u := (triv F hW).mem_fib.2 rfl

theorem full_triv (hW : IsRelOpenInQuadrant E' C' W) (o : W) : P1olFull ((triv F hW).chart o) := fun _ _ _ => rfl

/-- **A parametrization of the base and of the fibres gives an isomorphism with the trivial bundle.** The map `g` of a relatively open set `W` of a partial quadrant onto the part of the base in the open set `V` has the inverse `g'`; over the points of this part `A` and `B` are inverse to each
other, between the fibres and `F'`. -/
theorem exists_localIso_triv (D : RetractBundle E F C O) (hW : IsRelOpenInQuadrant E' C' W) {g : E' 0 → E 0} (hg : IsScSmooth W g) {V : Set (E 0)} (hV : IsOpen V) {g' : E 0 → E' 0} (hg' : IsScSmooth (V ∩ D.U) g')
    (h1 : ∀ p ∈ W, g p ∈ V ∩ O ∧ g' (g p) = p) (h2 : ∀ w ∈ V ∩ O, g' w ∈ W ∧ g (g' w) = w) {G : Set (E 0)} (hG : IsRelOpenInQuadrant E C G) (hOG : V ∩ O ⊆ G) {A : E 0 → F 0 →L[ℝ] F' 0} {B : E 0 → F' 0 →L[ℝ] F 0}
    (hA : ScFibMap G A) (hB : ScFibMap G B) (hBA : ∀ w : O, w.1 ∈ V → ∀ ξ ∈ D.fib w, B w.1 (A w.1 ξ) = ξ) (hAB : ∀ w : O, w.1 ∈ V → ∀ η, B w.1 η ∈ D.fib w ∧ A w.1 (B w.1 η) = η) (o₀ : O) (o : W) :
    ∃ L : LocalIso (D.bundle o₀) ((triv F' hW).bundle o) {x | x.down.1 ∈ V} univ, (∀ x : ULift.{1} O, x.down.1 ∈ V → (L.ϕ x).down.1 = g' x.down.1) ∧ (∀ x, (L.g x).down.1 = g x.down.1) ∧
      ∀ k : D.Total, k.down.1.1 ∈ V → (L.Φ k).down.1 = (g' k.down.1.1, A k.down.1.1 k.down.1.2) := by
  classical
  have hm : MapsTo g W O := fun p hp => (h1 p hp).1.2
  let τ : ULift.{1} W → ULift.{1} O := fun x => ULift.up ⟨g x.down.1, hm x.down.2⟩
  let σ : ULift.{1} O → ULift.{1} W := fun x => if hx : x.down.1 ∈ V then ULift.up ⟨g' x.down.1, (h2 _ ⟨hx, x.down.2⟩).1⟩ else ULift.up o
  have hσ : ∀ x : ULift.{1} O, x.down.1 ∈ V → (σ x).down.1 = g' x.down.1 := fun x hx => by simp only [σ, dif_pos hx]
  have hU' : IsOpen {x : ULift.{1} O | x.down.1 ∈ V} := hV.preimage (continuous_subtype_val.comp continuous_uliftDown)
  have hG' := relOpen_inter D hV
  have hd : (saUPolyR D.isScRetract o₀).IsScDiffeoOn (saUPolyR (triv F' hW).isScRetract o) σ τ {x | x.down.1 ∈ V} univ :=
    { isScSmoothOn := isScSmoothOn_of_ambient _ _ o₀ o hG' hg' hU' (fun x hx => ⟨hx, D.mem_U x.down.2⟩) hσ
      isScSmoothOn_inv := isScSmoothOn_of_ambient _ _ o o₀ hW hg isOpen_univ (fun x _ => x.down.2) fun _ _ => rfl
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun x _ => (h1 _ x.down.2).1.1
      left_inv := fun x hx => ULift.ext _ _ (Subtype.ext ((congrArg g (hσ x hx)).trans (h2 _ ⟨hx, x.down.2⟩).2))
      right_inv := fun x _ => ULift.ext _ _ (Subtype.ext ((hσ (τ x) (h1 _ x.down.2).1.1).trans (h1 _ x.down.2).2)) }
  let Θ : D.Total → (triv F' hW).Total := fun k => ULift.up ⟨((σ (D.proj k)).down.1, A k.down.1.1 k.down.1.2), (σ (D.proj k)).down.2, rfl⟩
  let Θ' : (triv F' hW).Total → D.Total := fun k => ULift.up ⟨(g k.down.1.1, B (g k.down.1.1) k.down.1.2),
    (D.mem_K_iff_fib (hm k.down.2.1)).2 (hAB ⟨_, hm k.down.2.1⟩ (h1 _ k.down.2.1).1.1 _).1⟩
  have hBg : ScFibMap W fun p => B (g p) := (ScFibMap.comp hW hG hg (fun p hp => hOG (h1 p hp).1) hB (ScFibMap.const hW (ScOperator.id F'))).congr hW fun _ _ => ContinuousLinearMap.ext fun _ => rfl
  have hread : IsFibRead D (triv F' hW) σ A Θ {x | x.down.1 ∈ V} := fun k _ => rfl
  have hM : MBLocIso (D.bundle o₀) ((triv F' hW).bundle o) σ Θ {x | x.down.1 ∈ V} univ :=
    mbLocIso (D := D) (D' := triv F' hW) (A := A) (B := fun p => B (g p)) o₀ o hd hG (fun x hx => hOG ⟨hx, x.down.2⟩) hA hread hW (fun x _ => x.down.2) hBg (M' := Θ') (fun _ _ => rfl)
      (fun x hx ξ hξ => by
        rw [hσ x hx, (h2 _ ⟨hx, x.down.2⟩).2]
        exact hBA x.down hx ξ hξ)
      (fun x _ η _ => (hAB ⟨_, hm x.down.2⟩ (h1 _ x.down.2).1.1 η).2)
  let L := hM.toLocalIso (fibLin_of_isFibRead hread)
  refine ⟨L, hσ, fun x => ?_, fun k hk => Prod.ext (hσ (D.proj k) hk) rfl⟩
  have h3 : L.ϕ (L.g x) = x := L.base.right_inv x (mem_univ _)
  have h4 : (L.g x).down.1 ∈ V := L.base.mapsTo_inv (mem_univ x)
  have h5 := (hσ (L.g x) h4).symm.trans (congrArg (fun y : ULift.{1} W => y.down.1) h3)
  rw [← h5, (h2 _ ⟨h4, (L.g x).down.2⟩).2]

end RetractBundle

/-- A local isomorphism of strong bundles in the form with the inverse maps. -/
theorem _root_.Polyfold.StrongBundle.LocalIso.isLocalIso₂ {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
    [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'} {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
    [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {U : Set X} {U' : Set X'} (L : LocalIso B B' U U') : B.IsLocalIso₂ B' L.ϕ L.g L.Φ L.Ψ U U' where
  base := L.base
  fiber_linear x hx := ⟨(L.fiber_linear x _ hx rfl).mk' _, fun _ => rfl⟩
  fiber_linear_inv x hx := ⟨(L.fiber_linear_inv x _ hx rfl).mk' _, fun _ => rfl⟩
  zero := L.zero
  one := ⟨L.Φ₁, L.Ψ₁, L.oneVal_Φ₁, L.oneVal_Ψ₁, L.one⟩

/-- **A trivialization of a strong bundle over the open set `V`**: an isomorphism with the trivial bundle `W ◁ F` over a relatively open subset `W` of the partial quadrant `C` in `G`. -/
structure TrivIso {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
    [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] (B : StrongBundle PX P) (G F : ScBanach) (C : Set (G 0)) where
  W : Set (G 0)
  relOpen : IsRelOpenInQuadrant G C W
  o : W
  V : Set X
  L : LocalIso B ((RetractBundle.triv F relOpen).bundle o) V univ

namespace TrivIso

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {G F : ScBanach}
  {C : Set (G 0)} (S : TrivIso B G F C)

/-- The parameter of a point. -/
def par (x : X) : G 0 := (S.L.ϕ x).down.1

/-- The point with the parameter `u`. -/
def pt (u : S.W) : X := S.L.g (ULift.up u)

/-- The second component of a vector. -/
def vec (w : Y) : F 0 := (S.L.Φ w).down.1.2

theorem pt_mem (u : S.W) : S.pt u ∈ S.V := S.L.base.mapsTo_inv (mem_univ _)

theorem par_mem (x : X) : S.par x ∈ S.W := (S.L.ϕ x).down.2

theorem par_pt (u : S.W) : S.par (S.pt u) = u := congrArg (fun q : ULift.{1} S.W => (q.down.1 : G 0)) (S.L.base.right_inv (ULift.up u) (mem_univ _))

theorem pt_par {x : X} (hx : x ∈ S.V) : S.pt ⟨S.par x, S.par_mem x⟩ = x := S.L.base.left_inv x hx

/-- **The strong bundle chart of a trivialization.** Its model is `W ◁ F`, without a retraction. -/
def chart : StrongBundleChart PX P := S.L.transportChart ((RetractBundle.triv F S.relOpen).chart S.o) (subset_univ _)

theorem isChart_chart : B.IsChart S.chart := S.L.isChart_transportChart _ _ (RetractBundle.isChart_chart _ _)

theorem full_chart : P1olFull S.chart := fun _ _ _ => rfl

theorem chart_source : S.chart.φ.source = S.V := inter_eq_left.2 fun _ _ => mem_univ _

theorem chart_φ (x : X) : (show G 0 from S.chart.φ x) = S.par x := rfl

theorem chart_snd (y : Y) : (show F 0 from (S.chart y).2) = S.vec y := rfl

theorem chart_symm {u : G 0} (hu : u ∈ S.W) : S.chart.φ.symm u = S.pt ⟨u, hu⟩ := by
  change S.L.g ((saURetractChart (RetractBundle.triv F S.relOpen).isScRetract _).symm u) = _
  exact congrArg S.L.g (dif_pos hu)

theorem principal_chart (f : X → Y) {u : G 0} (hu : u ∈ S.W) : (show F 0 from S.chart.principal f u) = S.vec (f (S.pt ⟨u, hu⟩)) := by
  change S.vec (f (S.chart.φ.symm u)) = _
  rw [S.chart_symm hu]

/-- **The principal part of a section** in this chart, as a map `G → F`. -/
def sect (f : X → Y) : G 0 → F 0 := S.chart.principal f ∘ r S.chart.R

theorem sect_apply (f : X → Y) {u : G 0} (hu : u ∈ S.W) : S.sect f u = S.vec (f (S.pt ⟨u, hu⟩)) := S.principal_chart f hu

theorem isSc1_sect {f : X → Y} (hf : B.IsScSmoothSection f) : IsSc1 (E := G) (F := F) S.W (S.sect f) := hf.isSc1_principal_comp_r S.isChart_chart

/-- **The trivialization of a bundle which is isomorphic to the bundle of a retraction**, in the situation of `RetractBundle.exists_localIso_triv`; the open set `V` of the base lies in the image of the isomorphism. -/
theorem exists_of_iso {E F' : ScBanach} {C₀ O : Set (E 0)} (D : RetractBundle E F' C₀ O) (o₀ : O) {f : X → ULift.{1} O} {f' : ULift.{1} O → X} {Φ : Y → D.Total} {Ψ : D.Total → Y} {U : Set X} {U' : Set (ULift.{1} O)}
    (i : B.IsLocalIso₂ (D.bundle o₀) f f' Φ Ψ U U') {W : Set (G 0)} (hW : IsRelOpenInQuadrant G C W) {g : G 0 → E 0} (hg : IsScSmooth W g) {V : Set (E 0)} (hV : IsOpen V) (hVU : ∀ z : ULift.{1} O, z.down.1 ∈ V → z ∈ U') {g' : E 0 → G 0} (hg' : IsScSmooth V g')
    (h1 : ∀ p ∈ W, g p ∈ V ∩ O ∧ g' (g p) = p) (h2 : ∀ w ∈ V ∩ O, g' w ∈ W ∧ g (g' w) = w) {G₀ : Set (E 0)} (hG : IsRelOpenInQuadrant E C₀ G₀) (hOG : V ∩ O ⊆ G₀) {A : E 0 → F' 0 →L[ℝ] F 0} {A' : E 0 → F 0 →L[ℝ] F' 0}
    (hA : ScFibMap G₀ A) (hB : ScFibMap G₀ A') (hBA : ∀ w : O, w.1 ∈ V → ∀ ξ ∈ D.fib w, A' w.1 (A w.1 ξ) = ξ) (hAB : ∀ w : O, w.1 ∈ V → ∀ η, A' w.1 η ∈ D.fib w ∧ A w.1 (A' w.1 η) = η) (o : W) :
    ∃ S : TrivIso B G F C, S.W = W ∧ S.V = U ∩ {x | (f x).down.1 ∈ V} ∧ (∀ x ∈ S.V, S.par x = g' (f x).down.1) ∧ (∀ u, (f (S.pt u)).down.1 = g u.1) ∧ ∀ y, P y ∈ S.V → S.vec y = A (f (P y)).down.1 (Φ y).down.1.2 := by
  have hG' := D.relOpen_inter hV
  obtain ⟨L, l1, l2, l3⟩ := D.exists_localIso_triv hW hg hV (hg'.of_subset hG'.isScDomain inter_subset_left) h1 h2 hG hOG hA hB hBA hAB o₀ o
  have i1 := i.restrict_target L.base.isScSmoothOn.isOpen (fun z hz => hVU z hz)
  have i2 := L.isLocalIso₂.comp i1
  refine ⟨⟨W, hW, o, _, i2.toLocalIso⟩, rfl, rfl, fun x hx => l1 _ hx.2, fun u => ?_, fun y hy => ?_⟩
  · refine (congrArg (fun q : ULift.{1} O => q.down.1) (i.base.right_inv _ (hVU _ (L.base.mapsTo_inv (mem_univ (ULift.up u)))))).trans (l2 _)
  · have h2 : (Φ y).down.1.1 = (f (P y)).down.1 := congrArg (fun q : ULift.{1} O => q.down.1) (i.covers hy.1)
    refine (congrArg Prod.snd (l3 (Φ y) ?_)).trans ?_
    · rw [h2]; exact hy.2
    · change A (Φ y).down.1.1 _ = _
      rw [h2]

end TrivIso

/-! ## 2. The chart -/

namespace ChartTriv

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x y : a.S.A.Obj} {T : ChartTriv a x} [IsEmpty (FloorNode T.i.X.B)] [IsEmpty (IfacePair T.i.X.B)] {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}

/-- **The bundle over the space of buildings is trivial near a building with one floor and no nodes**: the coordinates by sections and the change of the fibres `Fc` give an isomorphism with the trivial bundle over a relatively open neighbourhood `W` of the centre in the parameters. -/
theorem exists_localIso_full (hy : y ∈ T.V) (hc : (T.pt y).1 = T.i.X.center) (C : SecCoord T.i.X 𝒜 h) (Fc : FibreChange C) :
    ∃ S : TrivIso a.S.A.B (KSrc T.i.X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad T.i.X 𝒜 h),
      kcen T.i.X 𝒜 h ∈ S.W ∧ y ∈ S.V ∧ S.V ⊆ T.V ∧ (∀ z ∈ S.V, S.par z = projK (C.inv (T.pt z).1)) ∧ (∀ u, (T.pt (S.pt u)).1 = C.fwd (inclK u.1)) ∧
      ∀ w, a.S.A.P w ∈ S.V → S.vec w = Fc.A (T.pt (a.S.A.P w)).1 (T.Φ w).down.1.2 := by
  obtain ⟨O', hO', eV⟩ : ∃ O' : Set (T.i.X.Sp 0), IsOpen O' ∧ ∀ p : T.i.X.Space, p ∈ T.V' ↔ p.down.1 ∈ O' := by
    have h1 : IsOpen (ULift.up ⁻¹' T.V' : Set T.i.X.O) := T.iso.base.isOpen_target.preimage continuous_uliftUp
    obtain ⟨O', h2, h3⟩ := isOpen_induced_iff.1 h1
    exact ⟨O', h2, fun p => (Set.ext_iff.1 h3 p.down).symm⟩
  have hcO : T.i.X.center ∈ O' := by rw [← hc]; exact (eV _).1 (T.iso.base.mapsTo hy)
  obtain ⟨R, 𝒱, -, -, r3, r4, v1, v2, v3, f1, f2, v4, f4, f5⟩ := C.exists_chart (inter_mem (hO'.mem_nhds hcO) (inter_mem Fc.nhds Fc.eventually_hat_iff))
  rw [kcore_eq] at r3
  have hR : R.retract = R.U := by
    rw [r3]; refine inter_eq_left.2 fun p hp => ?_
    obtain ⟨-, O, -, e⟩ := R.relOpen
    rw [e] at hp; exact hp.2
  rw [hR] at r4 f4 f5
  have hAB : ∀ w : T.i.X.O, w.1 ∈ 𝒱 → ∀ η, Fc.B w.1 η ∈ T.i.D.model.fib w ∧ Fc.A w.1 (Fc.B w.1 η) = η := fun w hw η =>
    (Fc.mem_glued_iff T.i.D ⟨w.2, (v3 hw).2.1⟩ η).2 (((v3 hw).2.2 w.2 η).2 fun i => isEmptyElim (pairOf T.i.X i))
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := TrivIso.exists_of_iso (C := kquad T.i.X 𝒜 h) T.i.D.model ⟨_, T.i.X.center_mem⟩ T.iso R.relOpen f1 v1 (fun z hz => (eV z).2 (v3 hz).1) f2 f4 f5 relOpen_tgtSet (fun w hw => mem_tgtSet hw.2)
    Fc.smooth_A Fc.smooth_B (fun w hw ξ hξ => Fc.B_A_fib T.i.D ⟨w.2, (v3 hw).2.1⟩ hξ) hAB ⟨kcen T.i.X 𝒜 h, r4⟩
  refine ⟨S, s1 ▸ r4, ?_, fun z hz => (Set.ext_iff.1 s2 z).1 hz |>.1, s3, s4, s5⟩
  rw [s2]
  refine ⟨hy, ?_⟩
  change (T.pt y).1 ∈ 𝒱
  rw [hc]; exact v2

/-- **The chart without a retraction and the linearizations in it.** Let `f` be the filled section of the chart centred at a building of all classes with one floor and no nodes. On a neighbourhood `S₀` of the centre the principal part of `∂̄_J̃` is `f`, it is `C^∞` in the classical sense, and its
sc-derivatives are the classical ones; they are continuous for the norm of the bounded operators. -/
theorem exists_fullChart (hy : y ∈ T.V) (hc : (T.pt y).1 = T.i.X.center) (C : SecCoord T.i.X 𝒜 h) (Fc : FibreChange C) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂)
    (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hT : T.i.X.B.top = 0) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.B.IsScSmoothSection a.F) :
    ∃ S : TrivIso a.S.A.B (KSrc T.i.X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad T.i.X 𝒜 h),
      (kcen T.i.X 𝒜 h ∈ S.W ∧ y ∈ S.V ∧ S.V ⊆ T.V ∧ (∀ z ∈ S.V, S.par z = projK (C.inv (T.pt z).1)) ∧ (∀ u, (T.pt (S.pt u)).1 = C.fwd (inclK u.1)) ∧
        ∀ w, a.S.A.P w ∈ S.V → S.vec w = Fc.A (T.pt (a.S.A.P w)).1 (T.Φ w).down.1.2) ∧
      ∃ S₀ : Set ((KSrc T.i.X 𝒜 h) 0), IsOpen S₀ ∧ kcen T.i.X 𝒜 h ∈ S₀ ∧ S₀ ⊆ S.W ∧ ContDiffOn ℝ ∞ f S₀ ∧ ContinuousOn (fderiv ℝ f) S₀ ∧ (∀ u ∈ S₀, S.sect a.F u = f u) ∧
        ∀ z, (KSrc T.i.X 𝒜 h).toBase 1 z ∈ S₀ → scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) S.W (S.sect a.F) z = fderiv ℝ f ((KSrc T.i.X 𝒜 h).toBase 1 z) := by
  obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ := exists_localIso_full hy hc C Fc
  obtain ⟨W', w1, w2, w3, w4, w5, w6, w7, -⟩ := hf.exists_contDiffOn hB hT
  refine ⟨S, ⟨s1, s2, s3, s4, s5, s6⟩, ?_⟩
  obtain ⟨-, O, hO, eO⟩ := S.relOpen
  have hsub : W' ∩ O ⊆ S.W := fun u hu => by rw [eO]; exact ⟨hu.2, (w3 hu.1).2⟩
  have hcO : kcen T.i.X 𝒜 h ∈ O := by have h1 := s1; rw [eO] at h1; exact h1.1
  have hsec : ∀ u ∈ W' ∩ O, S.sect a.F u = f u := fun u hu => by
    have h1 : a.S.A.P (a.F (S.pt ⟨u, hsub hu⟩)) = S.pt ⟨u, hsub hu⟩ := hF.1 _
    have hV : S.pt ⟨u, hsub hu⟩ ∈ S.V := S.pt_mem _
    have h2 : (T.Φ (a.F (S.pt ⟨u, hsub hu⟩))).down.1.2 = T.i.D.s (T.pt (S.pt ⟨u, hsub hu⟩)).1 := by
      have h3 := T.principal_chart ha hF.1 (T.pt (S.pt ⟨u, hsub hu⟩)).2 (T.iso.base.mapsTo (s3 hV))
      rw [← h3]
      change _ = (T.Φ (a.F (T.chart.φ.symm (T.pt (S.pt ⟨u, hsub hu⟩)).1))).down.1.2
      rw [T.chart_symm (T.pt (S.pt ⟨u, hsub hu⟩)).2]
      congr 5
      exact (T.iso.base.left_inv _ (s3 hV)).symm
    rw [S.sect_apply a.F (hsub hu), s6 _ (by rw [h1]; exact hV), h1, h2, s5, w5 u hu.1]
  refine ⟨W' ∩ O, w1.inter hO, ⟨w2, hcO⟩, hsub, w4.mono inter_subset_left, w7.mono inter_subset_left, hsec, fun z hz => ?_⟩
  rw [← w6 z hz.1]
  have ho : IsRelOpenInQuadrant (KSrc T.i.X 𝒜 h) (kquad T.i.X 𝒜 h) (W' ∩ O ∩ kquad T.i.X 𝒜 h) := isRelOpen_kquad (w1.inter hO)
  exact scDeriv_eq_of_eqOn_relOpen ho (S.isSc1_sect hF) hf.smooth.isSc1 (fun u hu => hsub hu.1) (fun u hu => w3 hu.1.1) (fun u hu => hsec u hu.1) ⟨hz, (w3 hz.1).2⟩

end ChartTriv

end SFT
