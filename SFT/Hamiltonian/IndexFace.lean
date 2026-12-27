import SFT.Hamiltonian.IndexParts
import SFT.Hamiltonian.PieceShift
import SFT.Perturbation.ProductPositionVariations

/-!
# The index of a building and the indices of its pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7 and §1.8.

`F : FaceSetup a x 𝒥` is a system of compatible charts at an object `x` and at the pieces `x_b`, `b ∈ 𝒥`, of the building over `x`.

* `holAt_glue`, `ChartData.holAt_of_eq_on_cyl`: a shift of the pieces does not change the building near the trivial cylinders;
* `FaceSetup.exists_tangent_r`, `FaceSetup.tangent_r_eq_zero_iff`: the tangent space of the stratum of `x` is the space of the derivatives of the variations; it has the codimension `d`, the number of the interfaces;
* `FaceSetup.sh_mem`, **`FaceSetup.card_le_finrank_constVec`**: the shifts of the pieces with fixed levels of the floors are variations along which all pieces and all trivial cylinders are constant to first order;
* **`FaceSetup.index_eq_add`**: at a point in general position over the pieces, `ind(x) = d + Σ_b ind(x_b) + m` with `m ≥ #pieces - (d + 1)`. That `m` is equal to `#pieces - (d + 1)` is not proved here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Tangent vectors in a chart and retractions -/

section Retraction

variable {F G : ScBanach} {C : Set (F 0)} (R : ScRetraction F C) {z : F 1}

/-- The derivative of a retraction at a point of its image is a projection. -/
theorem scDeriv_retr_idem (hz : F.toBase 1 z ∈ R.retract) (ζ : F 0) : scDeriv R.U R z (scDeriv R.U R z ζ) = scDeriv R.U R z ζ := by
  have hzU : z ∈ F.lvlSet R.U 1 := R.retract_subset hz
  have h1 := scDeriv_comp_apply' R.relOpen R.relOpen R.isScSmooth.isSc1 R.isScSmooth.isSc1 R.mapsTo hzU ζ
  have h2 : levelMap R 1 z = z := by
    apply F.toBase_injective 1
    rw [R.isScSmooth.isSc1.isSc0.toBase_levelMap hzU]
    exact R.apply_eq_self_of_mem_retract hz
  have h3 := Polyfold.scDeriv_congr R.relOpen.isScDomain R.isScSmooth.isSc1 (f' := R ∘ R) (fun u hu => (R.idem u hu).symm) hzU
  rw [h3, h2] at h1
  exact h1

/-- A component which the retraction does not change. -/
theorem op_scDeriv_retr (T : ScOperator F G) (hT : ∀ p ∈ R.U, T 0 (R p) = T 0 p) (hz : F.toBase 1 z ∈ R.retract) (ζ : F 0) : T 0 (scDeriv R.U R z ζ) = T 0 ζ := by
  have hzU : z ∈ F.lvlSet R.U 1 := R.retract_subset hz
  have h1 := scDeriv_comp_apply' R.relOpen (relOpen_univ' isOpen_univ) R.isScSmooth.isSc1 (T.isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) hzU ζ
  have h3 := Polyfold.scDeriv_congr R.relOpen.isScDomain (T.isScSmooth R.relOpen.isScDomain).isSc1 (f' := T 0 ∘ R) (fun u hu => (hT u hu).symm) hzU
  rw [T.scDeriv_eq (isScDomain_univ _) (mem_univ _), h3, T.scDeriv_eq R.relOpen.isScDomain hzU] at h1
  exact h1

end Retraction

/-- The derivative of `l ∘ g` along `s`, if `l(g(s(c))) = 0` for small `c`. -/
theorem scDeriv_clm_eq_zero {V F : ScBanach} {G C : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) (l : F 0 →L[ℝ] G) {g : V 0 → F 0}
    (hg : IsScSmooth U g) {f : V 0 → G} (hf : ∀ u ∈ U, f u = l (g u)) (s : ScOperator (ScBanach.const C) V) (h : ∀ᶠ c : C in 𝓝 0, l (g (s 0 c)) = 0) (c : C) : scDeriv (E := V) (F := ScBanach.const G) U f 0 (s 0 c) = 0 := by
  let T : ScOperator F (ScBanach.const G) := ⟨fun m => l.comp (F.toBase m), fun _ _ => rfl⟩
  have h2 : IsScSmooth (E := V) (F := ScBanach.const G) U (fun u => T 0 (g u)) := IsScSmooth.comp (relOpen_univ' hU).isScDomain (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hg (mapsTo_univ _ _)
  have h3 := scDeriv_of_affine hU h0 h2 s ⟨fun _ => 0, fun _ _ => map_zero _⟩ (a := 0) (Submodule.zero_mem _) (h.mono fun c hc => hc.trans (add_zero _).symm) c
  have h0U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have h4 : EqOn (fun u => T 0 (g u)) f U := fun u hu => (hf u hu).symm
  exact (DFunLike.congr_fun (Polyfold.scDeriv_congr (relOpen_univ' hU).isScDomain h2.isSc1 h4 h0U) _).trans h3

section Model

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {W : Type*} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → X} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

/-- **The image of `Dr` consists of tangent vectors**, for a retraction `r` which has near `x` values in the model of the chart. -/
theorem exists_fiberCoord_eq (c : StrongBundleChart PX P) {C : Set (c.φ.model.E 0)} (R : ScRetraction c.φ.model.E C) {x : PX.Level 1} (hx : PX.levelVal 1 x ∈ c.φ.source) (hxR : c.φ (PX.levelVal 1 x) ∈ R.U)
    (hO : ∀ᶠ p in 𝓝 (c.φ (PX.levelVal 1 x)), p ∈ R.U → R p ∈ c.φ.model.O) (hR : R (c.φ (PX.levelVal 1 x)) = c.φ (PX.levelVal 1 x)) (ζ : c.φ.model.E 0) :
    ∃ α : PX.tangentFiber x, fiberCoord c.isChart hx α = scDeriv R.U R (levelLift c.φ 1 (PX.levelVal 1 x)) ζ := by
  obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1 hO
  have hz : c.φ.model.E.toBase 1 (levelLift c.φ 1 (PX.levelVal 1 x)) = c.φ (PX.levelVal 1 x) := PX.toBase_levelLift c.isChart hx (levelVal_mem x)
  have hW : IsRelOpenInQuadrant c.φ.model.E C (R.U ∩ N) := R.relOpen.inter_isOpen hNo
  have hzW : levelLift c.φ 1 (PX.levelVal 1 x) ∈ c.φ.model.E.lvlSet (R.U ∩ N) 1 := by rw [ScBanach.mem_lvlSet, hz]; exact ⟨hxR, hxN⟩
  have hm : MapsTo R (R.U ∩ N) c.U := fun p hp => StrongRetr.mem_U_of_mem_O c.isRetraction (c.r_image.symm.subset (hN p hp.2 hp.1))
  have hRs : IsSc1 (R.U ∩ N) R := (R.isScSmooth.of_subset hW.isScDomain inter_subset_left).isSc1
  have hr : IsSc1 c.U (r c.R) := (r_isScSmooth c.relOpen c.isRetraction).isSc1
  have h1 := scDeriv_comp_apply' hW c.relOpen hRs hr hm hzW ζ
  have h2 : levelMap R 1 (levelLift c.φ 1 (PX.levelVal 1 x)) = levelLift c.φ 1 (PX.levelVal 1 x) := by
    apply c.φ.model.E.toBase_injective 1
    rw [hRs.isSc0.toBase_levelMap hzW, hz, hR]
  have h3 := Polyfold.scDeriv_congr hW.isScDomain hRs (f' := r c.R ∘ R) (fun p hp => (StrongRetr.r_eq_self c.isRetraction (c.r_image.symm.subset (hN p hp.2 hp.1))).symm) hzW
  have h4 : ∀ w, scDeriv (R.U ∩ N) R (levelLift c.φ 1 (PX.levelVal 1 x)) w = scDeriv R.U R (levelLift c.φ 1 (PX.levelVal 1 x)) w := fun w =>
    congrArg Prod.snd (R.isScSmooth.isSc1.tangentMap_eqOn_of_subset hW.isScDomain inter_subset_left (show ((levelLift c.φ 1 (PX.levelVal 1 x), w) : c.φ.model.E.tangent 0) ∈ c.φ.model.E.tangentSet (R.U ∩ N) from hzW))
  rw [h2, h3, h4] at h1
  have h5 : scDeriv R.U R (levelLift c.φ 1 (PX.levelVal 1 x)) ζ ∈ tangentFiberModel c.isChart hx := by
    rw [c.tangentFiberModel_eq_rangeS hx]
    exact ⟨_, h1⟩
  exact ⟨(tangentFiberEquiv c.isChart hx).symm ⟨_, h5⟩, congrArg Subtype.val ((tangentFiberEquiv c.isChart hx).apply_symm_apply ⟨_, h5⟩)⟩

end Model

/-! ## 2. The trivial cylinders remain holomorphic -/

/-- **Being holomorphic at a point depends only on the map near the point**, for two data on the same glued surface. -/
theorem holAt_glue {I : Type} [Finite I] {Y : I → NodalSurface 0} (𝒟 : MultiDisks Y) {m m' : MultiPar Y} (em : m = m') {k k' : ∀ c, AlmostComplexStructure E2 (Y c).S} (ek : k = k') {hk : ∀ c, (𝒟 c).AgreesOn (k c)} {hk' : ∀ c, (𝒟 c).AgreesOn (k' c)}
    {D₁ : BuildingData H (𝒟.glued m hk)} {D₂ : BuildingData H (𝒟.glued m' hk')} (h₁ : D₁.IsBuilding 3 (δ.δ 0).δ) (h₂ : D₂.IsBuilding 3 (δ.δ 0).δ) {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝒟.dom m)
    (h : ∀ᶠ q in 𝓝 y, D₁.a (𝒟.proj m hk q) = D₂.a (𝒟.proj m' hk' q) ∧ D₁.u (𝒟.proj m hk q) = D₂.u (𝒟.proj m' hk' q)) (hp : 𝒟.proj m' hk' y ∉ D₂.punct)
    (hol : Building.HolAt (⟨_, D₂, h₂⟩ : Building H 3 (δ.δ 0).δ) (𝒟.proj m' hk' y)) : Building.HolAt (⟨_, D₁, h₁⟩ : Building H 3 (δ.δ 0).δ) (𝒟.proj m hk y) := by
  subst em ek
  have h3 : ∀ᶠ ζ in 𝓝 (𝒟.proj m hk y), D₁.a ζ = D₂.a ζ ∧ D₁.u ζ = D₂.u ζ := by
    rw [← MultiDisks.map_nhds_proj hk hy]; exact h
  have hma : D₁.a =ᶠ[𝓝 (𝒟.proj m hk y)] D₂.a := h3.mono fun _ h => h.1
  have hu : D₁.u =ᶠ[𝓝 (𝒟.proj m hk y)] D₂.u := h3.mono fun _ h => h.2
  intro _ hn v
  have h4 := hol hp hn v
  have h5 : NodedSurface.tmap (E := E) (𝒟.glued m hk) D₁.a D₁.u (𝒟.proj m hk y) = NodedSurface.tmap (E := E) (𝒟.glued m hk) D₂.a D₂.u (𝒟.proj m hk y) := by
    have h6 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) D₁.u (𝒟.proj m hk y) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) D₂.u (𝒟.proj m hk y) := hu.mfderiv_eq
    have h7 : (𝒟.glued m hk).d D₁.a (𝒟.proj m hk y) = (𝒟.glued m hk).d D₂.a (𝒟.proj m hk y) := hma.mfderiv_eq
    exact congrArg₂ ContinuousLinearMap.prod h7 h6
  change NodedSurface.tmap (E := E) (𝒟.glued m hk) D₁.a D₁.u (𝒟.proj m hk y) _ = J.Jtilde (D₁.u (𝒟.proj m hk y)) (NodedSurface.tmap (E := E) (𝒟.glued m hk) D₁.a D₁.u (𝒟.proj m hk y) v)
  rw [h5, hu.self_of_nhds]
  exact h4

section Chart

variable [T2Space Q]

/-- The gluing parameters are `0` for `r = 0`, `a = 0`. -/
theorem glPar_eq_zero {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {x : (GSp δ hB N) 0} (hr : ∀ m, x.1 m = 0) (ha : x.2.1 = 0) (e : Sym2 (NodedSurface.sigma Y).S) : glPar x e = 0 := by
  by_cases h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = e
  · obtain ⟨z, rfl⟩ := h
    exact (glPar_iface x z).trans (pairGl_eq_zero hr ha (.inl z))
  · by_cases h' : e ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ e, y ∉ B.punct
    · exact (glPar_node x (⟨e, h'⟩ : FloorNode B)).trans (congrFun ha _)
    · rw [glPar, dif_neg h, dif_neg h']

/-- **The trivial cylinders remain holomorphic** if the point of the chart changes only by a map which is `0` on them. -/
theorem ChartData.holAt_of_eq_on_cyl {X : ChartData δ} {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (hr : ∀ m, p.1.1 m = 0) (hr' : ∀ m, p'.1.1 m = 0) (ha : p.1.2.1 = 0) (ha' : p'.1.2.1 = 0) (hv : p.2 = 0) (hv' : p'.2 = 0)
    (h : ∀ y, X.B.IsTrivialCyl y → mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB p'.1.2.2 y) {y : (NodedSurface.sigma X.Y).S} (hy : X.B.IsTrivialCyl y) (hol : (X.glued p' hp').HolAt (X.pr p' y)) :
    (X.glued p hp).HolAt (X.pr p y) := by
  have key : ∀ {q : X.Sp 0}, (∀ m, q.1.1 m = 0) → q.1.2.1 = 0 → ∀ c (e : (X.Y c).nodes), glPar q.1 (Sym2.map (Sigma.mk c) e.1) = 0 := fun h1 h2 c e =>
    glPar_eq_zero h1 h2 _
  have e1 : gluePar p.1 = gluePar p'.1 := by
    funext c
    refine Subtype.ext (funext fun e => ?_)
    simp only [gluePar]
    rw [key hr ha c e, key hr' ha' c e]
  have e3 : ∀ c, X.𝓕.famPar p c = X.𝓕.famPar p' c := fun c => Prod.ext (funext fun e => (key hr ha c e).trans (key hr' ha' c e).symm) (congrFun (hv.trans hv'.symm) c)
  have e2 : X.str p = X.str p' := by
    funext c
    change (X.𝓕.S.G c).𝔡.j (optO (X.𝓕.T.F c) (X.𝓕.famPar p c)).1.2 = (X.𝓕.S.G c).𝔡.j (optO (X.𝓕.T.F c) (X.𝓕.famPar p' c)).1.2
    rw [e3 c]
  have hd := cyl_mem_dom hp hr hy
  have hgl : ∀ {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) {q : (NodedSurface.sigma X.Y).S}, p.1.2.1 = 0 → q ∉ X.B.punct →
      glueAt X.β X.𝓕.𝔅 X.L hk p.1 q = mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 q := fun hp hr k hk q ha hq => ChartData.glueAt_eq_mapOf (mem_glueDom hp) hr hk (fun j hj => (hj (pairGl_eq_zero hr ha j)).elim) hq
  by_cases hyp : y ∈ X.B.punct
  · intro h1
    exact absurd ((punct_glued hp).superset ⟨y, ⟨hyp, hd⟩, rfl⟩) h1
  · refine holAt_glue X.𝓕.𝔅.𝒟 e1 e2 (isBuilding hp) (isBuilding hp') hd ?_ ?_ hol
    · have h1 : ∀ᶠ q in 𝓝 y, X.B.IsTrivialCyl q := (BuildingData.isClopen_trivialCyl (B := X.B)).isOpen.mem_nhds hy
      have h2 : ∀ᶠ q in 𝓝 y, q ∉ X.B.punct := X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hyp
      filter_upwards [h1, h2, MultiDisks.isOpen_dom.mem_nhds hd] with q a1 a2 a3
      have b1 := hgl hp hr (X.𝓕.agrees_parO p) ha a2
      have b2 := hgl hp' hr' (X.𝓕.agrees_parO p') ha' a2
      have b3 := b1.trans ((h q a1).trans b2.symm)
      obtain ⟨s, hs⟩ := ChartData.glueAt_mem_range hp (X.𝓕.agrees_parO p) a3 a2
      exact ⟨congrArg Prod.fst b3, (glueQ_eq _ hs.symm).trans (glueQ_eq _ ((congrArg Prod.snd b3).symm.trans hs.symm)).symm⟩
    · exact fun h1 => hyp ((glueBuilding_mem_punct (mem_glueDom hp') (cyl_mem_dom hp' hr' hy)).1 h1)

end Chart

/-! ## 3. The shifts of the pieces along the germ of compatible charts -/

variable [T2Space Q] {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] (F : FaceSetup a x 𝒥)

/-- The variations which shift the pieces and do not change the levels of the floors. -/
abbrev sh : ScOperator (ScBanach.const (F.𝔓.LevelKer (D := F.D))) F.X.Var := F.𝔓.kerSh F.𝔮 F.S

/-- **The condition on the maps `Λ_z`**: forms which vanish on the trivial cylinders have the values `0`. -/
def VanishCond (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) : Prop :=
  ∀ q : F.X.O, (∀ m, q.1.1.1 m = 0) → (∀ y, F.B.IsTrivialCyl y → (F.X.glued q.1 q.2).data.IsTrivialCyl (ChartData.pr (X := F.X) q.1 y)) → ∀ ξ : F.X.Fm.levelSub (F.K.model.fib q) 0,
    (∀ z, (F.X.glued q.1 q.2).data.IsTrivialCyl z → (F.K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 z = 0) → ∀ z, Λ z ξ.1 = 0

variable {F} {U : Set (F.X.Var 0)} (G : F.GermDom U)

include G in
theorem eventually_sh_mem : ∀ᶠ c : F.𝔓.LevelKer (D := F.D) in 𝓝 0, F.sh 0 c ∈ U :=
  (F.sh 0).continuous.continuousAt.eventually (G.isOpen.mem_nhds (by
    rw [show F.sh 0 (0 : F.𝔓.LevelKer (D := F.D)) = 0 from map_zero (F.sh 0)]; exact G.zero_mem))

include G in
/-- A point which comes from a piece of the building does not lie on a trivial cylinder. -/
theorem not_trivial_pr {u : F.X.Var 0} (hu : u ∈ U) (hp : F.X.var u ∈ F.X.O) {y : (NodedSurface.sigma F.Y).S} (hy : y ∈ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar (F.X.var u).1)) (hz : (F.X.glued (F.X.var u) hp).data.IsTrivialCyl (ChartData.pr (X := F.X) (F.X.var u) y)) : F.B.IsTrivialCyl y := by
  by_contra h
  obtain ⟨b, z, rfl⟩ := F.𝔓.cover y h
  obtain ⟨c, hc, -⟩ := restrictsTo_germ G (ι := Fin 0) (fun _ => 0) b hu
  have key : ∀ (q : F.X.O) (_ : q.1 = F.X.var u) (c : (F.X.glued q.1 q.2).floorPieces), pieceSet c = ChartData.pr (X := F.X) q.1 '' (range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar q.1.1)) → False := by
    rintro ⟨q, hq⟩ rfl c hc
    exact not_isTrivialCyl_of_mem_pieceSet (hc.superset ⟨_, ⟨⟨z, rfl⟩, hy⟩, rfl⟩) hz
  exact key (F.T.pt ((F.germ G (ι := Fin 0) fun _ => 0).pt u)) (pt_pt G _ hu) c hc

include G in
/-- **The values of `∂̄_J̃` on the trivial cylinders are `0` along the shifts.** -/
theorem value_sh {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (hΛ : F.VanishCond Λ) (h0 : ∀ y, F.B.IsTrivialCyl y → (F.X.glued F.X.center F.X.center_mem).HolAt (F.X.pr F.X.center y)) (z : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) :
    ∀ᶠ c : F.𝔓.LevelKer (D := F.D) in 𝓝 0, Λ z (F.K.s (F.X.var (F.sh 0 c))) = 0 := by
  filter_upwards [eventually_sh_mem G, F.𝔓.eventually_var_kerSh F.𝔮 F.S] with c hu hc
  have hp := G.var_mem hu
  have h1 : F.X.var (F.sh 0 c) = ((0, 0, F.D.v₀ + F.𝔓.shOp F.𝔮 0 (c : 𝒥 → ℝ)), 0) := hc.trans (F.𝔓.center_add_varSh F.𝔮 F.S c)
  have hr := F.X.var_r (F.sh 0 c)
  have ha := G.area _ hu hp
  refine hΛ ⟨_, hp⟩ hr (fun y hy => ChartData.trivial_pr (X := F.X) hp ha hr hy) ⟨_, F.K.mem_fib ⟨_, hp⟩⟩ (fun ζ hζ => ?_) z
  rw [F.K.cr ⟨_, hp⟩]
  obtain ⟨y, hy, rfl⟩ := F.X.exists_pr _ ζ
  have hy' := not_trivial_pr G hu hp hy hζ
  refine crSection_eq_zero_at.2 (ChartData.holAt_of_eq_on_cyl hp F.X.center_mem hr (fun _ => rfl) (by rw [h1]) rfl (by rw [h1]) rfl (fun y hy => ?_) hy' (h0 y hy'))
  rw [h1]
  refine F.𝔓.mapOf_add_shOp_off F.𝔮 F.D.v₀ c ?_
  rintro b ⟨w, rfl⟩
  exact (F.𝔓.not_cyl b w).2 hy

/-! ## 4. The tangent vectors of the stratum -/

variable (F) in
/-- The coordinate `r` of the points of the chart. -/
def rOp (F : FaceSetup a x 𝒥) : ScOperator F.X.Sp (ScBanach.const (Fin F.B.top → ℝ)) :=
  (ScBanach.prodFstOp (ScBanach.const (Fin F.B.top → ℝ)) ((ScBanach.const (FloorNode F.B → ℂ)).prod (ZSp δ F.hB F.N))).comp (ScBanach.prodFstOp (GSp δ F.hB F.N) (ScBanach.const F.D.𝓕.DefPar))

theorem rOp_apply (p : F.X.Sp 0) : F.rOp 0 p = p.1.1 := rfl

/-- The point of the chart over `x`, on the level 1. -/
abbrev z₁ (F : FaceSetup a x 𝒥) : F.X.Sp 1 := levelLift F.T.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x)

theorem toBase_z₁ : F.X.Sp.toBase 1 F.z₁ = F.X.center := (a.S.A.X.PObj.toBase_levelLift F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) (levelVal_mem x)).trans (congrArg Subtype.val F.pt_center)

include G in
/-- **The derivative of the variation** is the derivative of the retraction in the directions with `r = 0`. -/
theorem scDeriv_var_eq (u : F.X.Var 0) : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 u = scDeriv F.X.retr.U F.X.retr F.z₁ (F.X.ins 0 u) := by
  have hU := relOpen_univ' G.isOpen
  have h0 : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact G.zero_mem
  have h1 := scDeriv_add_const (V := F.X.Var) (F := F.X.Sp) G.isOpen G.zero_mem (F.X.center_smooth F.smooth_center) (F.X.ins.isScSmooth hU.isScDomain) u
  have hm : MapsTo (fun u => F.X.ins 0 u + F.X.center) U F.X.retr.U := fun u hu => (congrArg (· ∈ F.X.retr.U) (add_comm F.X.center (F.X.ins 0 u))).mp (G.var hu)
  have h2 := scDeriv_comp_apply' hU F.X.retr.relOpen h1.1.isSc1 F.X.retr.isScSmooth.isSc1 hm h0 u
  have h3 : levelMap (fun u : F.X.Var 0 => F.X.ins 0 u + F.X.center) 1 (0 : F.X.Var 1) = F.z₁ := levelMap_eq_of_toBase_eq (by rw [toBase_z₁, map_zero, map_zero, zero_add])
  have h4 : (F.X.retr ∘ fun u : F.X.Var 0 => F.X.ins 0 u + F.X.center) = F.X.var := funext fun u => congrArg F.X.retr (add_comm _ _)
  rw [h3, h4, h1.2, F.X.ins.scDeriv_eq hU.isScDomain h0] at h2
  exact h2.symm

variable (F)

theorem chart_center : F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x) = F.X.center := congrArg Subtype.val F.pt_center

theorem eventually_retr_mem : ∀ᶠ p in 𝓝 F.X.center, p ∈ F.X.retr.U → F.X.retr p ∈ F.T.chart.φ.model.O := by
  have h1 : ∀ᶠ p in 𝓝 F.X.center, ∀ hp : p ∈ F.X.O, (ULift.up ⟨p, hp⟩ : F.X.Space) ∈ F.t.V' :=
    (eventually_space (x := F.X.centerPt)).1 (F.t.iso.base.isOpen_target.mem_nhds ((congrArg (· ∈ F.t.V') F.t.center).mp (F.t.iso.base.mapsTo F.t.mem)))
  have h2 : Tendsto F.X.retr (𝓝[F.X.retr.U] F.X.center) (𝓝 F.X.center) := by
    have h3 := F.X.retr.isScSmooth.isSc1.isSc0.continuousOn_base F.X.center (F.X.retr.retract_subset F.X.center_mem)
    have h4 : F.X.retr F.X.center = F.X.center := F.X.retr.apply_eq_self_of_mem_retract F.X.center_mem
    unfold ContinuousWithinAt at h3
    rwa [h4] at h3
  filter_upwards [eventually_nhdsWithin_iff.1 (h2.eventually h1)] with p hp hpU
  exact F.T.mem_chart_O.2 ⟨F.X.retr.apply_mem_retract hpU, hp hpU _⟩

theorem exists_tangent_retr (ζ : F.X.Sp 0) : ∃ α : a.S.A.X.PObj.tangentFiber x, fiberCoord F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) α = scDeriv F.X.retr.U F.X.retr F.z₁ ζ := by
  have hc := F.chart_center
  exact exists_fiberCoord_eq F.T.chart F.X.retr (F.T.chart_source.symm.subset F.t.mem) (hc ▸ F.X.retr.retract_subset F.X.center_mem) (hc ▸ F.eventually_retr_mem) (hc ▸ F.X.retr.apply_eq_self_of_mem_retract F.X.center_mem) ζ

/-- **The coordinates `r` of the tangent vectors at `x` are arbitrary.** -/
theorem exists_tangent_r (ρ : Fin F.B.top → ℝ) : ∃ α : a.S.A.X.PObj.tangentFiber x, F.rOp 0 (fiberCoord F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) α) = ρ := by
  obtain ⟨α, hα⟩ := F.exists_tangent_retr (((ρ, 0, 0), 0) : F.X.Sp 0)
  refine ⟨α, (congrArg (F.rOp 0) hα).trans ?_⟩
  exact op_scDeriv_retr F.X.retr F.rOp (fun p _ => F.X.retr_r p) (by rw [toBase_z₁]; exact F.X.center_mem) _

variable {F}

include G in
/-- **The tangent vectors with `r = 0` are the ones along the variations.** -/
theorem tangent_r_eq_zero_iff (α : a.S.A.X.PObj.tangentFiber x) : F.rOp 0 (fiberCoord F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) α) = 0 ↔
    ∃ v : F.X.Var 0, scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 v = fiberCoord F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) α := by
  constructor
  · intro h
    set w : F.X.Sp 0 := fiberCoord F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) α with hw
    obtain ⟨ζ, hζ⟩ := mem_range_scDeriv_of_model F.T.chart F.X.retr (fun p hp => (F.T.mem_chart_O.1 hp).choose) (F.T.chart_source.symm.subset F.t.mem) α
    have h1 : scDeriv F.X.retr.U F.X.retr F.z₁ w = w := by
      rw [hw, ← hζ]
      exact scDeriv_retr_idem F.X.retr (by rw [toBase_z₁]; exact F.X.center_mem) ζ
    refine ⟨(w.1.2, w.2), ?_⟩
    rw [scDeriv_var_eq G]
    have h2 : F.X.ins 0 (w.1.2, w.2) = w := Prod.ext (Prod.ext h.symm rfl) rfl
    rw [h2, h1]
  · rintro ⟨v, hv⟩
    rw [← hv]
    exact funext fun m => G.deriv_r v m

/-! ## 5. The index -/

variable {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)}

/-- **The derivative of the values of `∂̄_J̃` on the trivial cylinders along a shift is `0`.** -/
theorem dY_sh (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hΛ : F.VanishCond Λ) (h0 : ∀ y, F.B.IsTrivialCyl y → (F.X.glued F.X.center F.X.center_mem).HolAt (F.X.pr F.X.center y)) (z : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) (c : F.𝔓.LevelKer (D := F.D)) :
    (F.germ G Λ).dY a.F z (F.sh 0 c) = 0 := by
  have hs := (F.K.isScSmooth_var F.smooth_center).of_subset (relOpen_univ' G.isOpen).isScDomain G.var
  exact scDeriv_clm_eq_zero (V := F.X.Var) (F := F.X.Fm) G.isOpen G.zero_mem (Λ z) hs (fun u hu => congrArg (Λ z) (F.T.principal_chart ha hF (G.var_mem hu) (G.mem u hu _))) F.sh (value_sh G hΛ h0 z) c

include G in
/-- The building at the centre is holomorphic on its trivial cylinders. -/
theorem holAt_center (h : ∀ z, (F.T.bld (a.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (F.T.bld (a.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0) (y : (NodedSurface.sigma F.Y).S) (hy : F.B.IsTrivialCyl y) : (F.X.glued F.X.center F.X.center_mem).HolAt (F.X.pr F.X.center y) := by
  have h1 : F.X.var 0 = F.X.center := F.X.var_zero
  have ha := G.area 0 G.zero_mem
  rw [h1] at ha
  have key : ∀ p : F.X.O, p = ⟨F.X.center, F.X.center_mem⟩ → (∀ z, (F.X.glued p.1 p.2).data.IsTrivialCyl z → (F.X.glued p.1 p.2).crSection δ z = 0) → (F.X.glued F.X.center F.X.center_mem).HolAt (F.X.pr F.X.center y) := by
    rintro _ rfl h
    exact crSection_eq_zero_at.1 (h _ (ChartData.trivial_pr (X := F.X) F.X.center_mem (ha _) (fun _ => rfl) hy))
  exact key _ F.pt_center h

variable [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ}

/-- **The shifts are constant variations of the pieces.** -/
theorem sh_mem (𝔓 : PieceVariations F.T F.xb F.Tb 𝒜 (F.germ G Λ)) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hΛ : F.VanishCond Λ)
    (h0 : ∀ y, F.B.IsTrivialCyl y → (F.X.glued F.X.center F.X.center_mem).HolAt (F.X.pr F.X.center y)) (c : F.𝔓.LevelKer (D := F.D)) : F.sh 0 c ∈ (𝔓.toPartGerm ha hF).constVar :=
  (𝔓.toPartGerm ha hF).mem_constVar.2 ⟨fun b => F.𝔓.scDeriv_varb_kerSh F.𝔮 F.S F.S' F.smooth_center b G.isOpen G.zero_mem (G.varb b) c, fun z => dY_sh G ha hF hΛ h0 z c⟩

/-- **The dimension of the space of the constant variations** is at least the number of the pieces minus the number of the floors. -/
theorem card_le_finrank_constVec (𝔓 : PieceVariations F.T F.xb F.Tb 𝒜 (F.germ G Λ)) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hΛ : F.VanishCond Λ)
    (h0 : ∀ y, F.B.IsTrivialCyl y → (F.X.glued F.X.center F.X.center_mem).HolAt (F.X.pr F.X.center y)) (hfin : FiniteDimensional ℝ (𝔓.toPartGerm ha hF).constVec) :
    Fintype.card 𝒥 ≤ Module.finrank ℝ (𝔓.toPartGerm ha hF).constVec + (F.B.top + 1) := by
  rw [← F.𝔓.finrank_levelKer (D := F.D)]
  refine Nat.add_le_add_right ((𝔓.toPartGerm ha hF).finrank_le_constVec hfin (F.sh 0).toLinearMap (sh_mem G 𝔓 ha hF hΛ h0) fun c hc => ?_) _
  have h1 : F.X.ins 0 (F.sh 0 c) = 0 := (F.𝔓.scDeriv_var_kerSh F.𝔮 F.S F.smooth_center G.isOpen G.zero_mem G.var c).symm.trans hc
  refine F.𝔓.ins_kerSh_injective F.𝔮 F.S (fun b => ?_) (h1.trans ?_)
  · obtain ⟨y, hy⟩ := (F.𝔮 b).D'.A.nonempty 0
    exact ⟨y, (F.𝔮 b).D'.A.off 0 y hy⟩
  · change 0 = F.X.ins 0 (F.sh 0 (0 : F.𝔓.LevelKer (D := F.D)))
    rw [show F.sh 0 (0 : F.𝔓.LevelKer (D := F.D)) = 0 from map_zero (F.sh 0), map_zero]

include G in
/-- If the variation is constant to first order, so are its restrictions to the pieces. -/
theorem scDeriv_gb_eq_zero (v : F.X.Var 0) (h : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 v = 0) (b : 𝒥) : scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 v = 0 := by
  have h0U : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact G.zero_mem
  have hres := (F.𝔮 b).isScSmooth_res
  have hW : IsOpen ((F.𝔮 b).res ⁻¹' (F.Xb b).retr.U) := ((F.𝔮 b).isOpen_retr_U (F.S' b)).preimage (continuousOn_univ.1 hres.isSc1.isSc0.continuousOn_base)
  have h1 : IsScSmooth (E := F.X.Sp) (F := (F.Xb b).Sp) ((F.𝔮 b).res ⁻¹' (F.Xb b).retr.U) fun p => (F.Xb b).retr ((F.𝔮 b).res p) :=
    IsScSmooth.comp (relOpen_univ' hW).isScDomain (F.Xb b).retr.isScDomain (F.Xb b).retr.isScSmooth (hres.of_subset (relOpen_univ' hW).isScDomain (subset_univ _)) fun p hp => hp
  have h2 := scDeriv_comp_apply' (relOpen_univ' G.isOpen) (relOpen_univ' hW) G.smooth_g.isSc1 h1.isSc1 (fun u hu => (G.varb b hu).2) h0U v
  exact h2.symm.trans ((congrArg _ h).trans (map_zero _))

/-- **The index of a building and the indices of its pieces.** Let `F` be a system of compatible charts at `x` whose germ satisfies the conditions of `PieceVariations`, `Λ₀` near `x` a product over the pieces with the factor `Θ`, `Λ₀(∂̄_J̃(x)) > 0`, and `(∂̄_J̃, Θ)` in general position at the pieces.
Then the index at `x` is the sum of the number `d` of the interfaces, of the indices at the pieces, and of the dimension `m` of the space of the variations which are constant on the pieces and on the trivial cylinders, to first order; and `m ≥ #pieces - (d + 1)`. -/
theorem index_eq_add (𝔓 : PieceVariations F.T F.xb F.Tb 𝒜 (F.germ G Λ)) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hΛ : F.VanishCond Λ) {Λ₀ Θ : a.S.A.W → ℚ≥0} (hprod : IsProductNear F.T Λ₀ Θ)
    (d : LocalLinData a.S.A Λ₀ x) (hpos : 0 < Λ₀ (a.F (a.S.A.X.PObj.levelVal 1 x))) (hΘ : ∀ b, Nonempty (LocalLinData a.S.A Θ (F.xb b))) (hgp : ∀ b, IsReducedOntoAtPt a.F Θ (F.xb b)) (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (F.xb b) ∈ a.S.A.X.PObj.smoothSet)
    {i : ℤ} (hi : a.S.A.B.IsIndexAt a.F (a.S.A.X.PObj.levelVal 1 x) i) {ib : 𝒥 → ℤ} (hib : ∀ b, a.S.A.B.IsIndexAt a.F (a.S.A.X.PObj.levelVal 1 (F.xb b)) (ib b)) :
    ∃ m : ℕ, i = F.B.top + ∑ b, ib b + m ∧ Fintype.card 𝒥 ≤ m + (F.B.top + 1) := by
  have hs : IsSection a.S.A.P a.F := PieceVariations.hf_section hF
  have hx := mem_smoothSet_of_pos hF d hpos
  have h0 := PieceVariations.vanishes_of_pos ha hs hprod hpos
  obtain ⟨hfin, h2⟩ := (𝔓.toPartGerm ha hs).index_eq hF hsec (𝔓.supports ha hs hprod) (𝔓.onto ha hs (F.T.isLevel_of_smooth F.t.mem hx) h0) d (support_nonempty hF d hpos) hΘ hgp hx hxb (scDeriv_gb_eq_zero G) (F.rOp 0).toLinearMap F.exists_tangent_r (tangent_r_eq_zero_iff G) hi hib
  exact ⟨_, h2, card_le_finrank_constVec G 𝔓 ha hs hΛ (holAt_center G h0) hfin⟩

end FaceSetup

end SFT
