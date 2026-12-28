import SFT.Invariance.UnionCharts
import SFT.Perturbation.ProductPositionFaceExists
import SFT.Invariance.FacePathGerm
import SFT.Invariance.PartsNear

/-!
# The germ of the variations of a building together with parts which may overlap

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9.2 and 14, §18.3.

A building with one floor and without trivial cylinders is covered by finitely many parts. Two parts can have components in common.

* `RestrictsToPart`: a relation between vectors of the bundle over two objects is the restriction of the forms to a part `W`.
* `UnionSetup a x 𝒦`: compatible charts at the building and at its parts `k ∈ 𝒦`, and trivializations of the bundle by these charts, centred at the object `x` over the building and at objects `x_k` over the parts. **`exists_unionSetup`**: they exist at every smooth object, for every finite cover by parts.
* `UnionSetup.germ`: the germ of the variations of the building with its parts. **`UnionSetup.restrictsToPart_germ`**: along the germ the maps `n_k` are the restrictions to the parts `UnionSetup.partSet`; these cover the building, and their intersections are as at the centre.
* **`UnionSetup.partGerm`**: the germ is compatible with the section `∂̄_J̃`, and the restrictions to the parts are together injective.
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

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}

/-! ## 1. The restriction to a part -/

section Restr

variable {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- **The relation `Rel` is the restriction to the part `W`** of a building with one floor. -/
def RestrictsToPart {x x' : a.S.A.Obj} (T : ChartTriv a x) (T' : ChartTriv a x') (y y' : a.S.A.Obj) (W : Set (T.bld y).dom.S) (Rel : a.S.A.W → a.S.A.W → Prop) : Prop :=
  ∃ (hp : (T.bld y).data.IsPart W 0 0) (f : (Building.part hp).Iso (T'.bld y')), ∀ w : a.S.A.P ⁻¹' {y}, ∃ w' : a.S.A.P ⁻¹' {y'}, Rel w w' ∧ T'.form y' w' = f.act 0 (partForm hp (T.form y w))

namespace RestrictsToPart

variable {x x' : a.S.A.Obj} {T : ChartTriv a x} {T' : ChartTriv a x'} {y y' : a.S.A.Obj} {W : Set (T.bld y).dom.S} {Rel : a.S.A.W → a.S.A.W → Prop}

theorem of_part {l : ℕ} (hl : (T.bld y).data.top = 0) (hW : (T.bld y).data.IsPart W l l) (f : ((T.bld y).restrict le_rfl (δ.δ 0).pos hW).Iso (T'.bld y')) (hf : ∀ w : a.S.A.P ⁻¹' {y}, ∃ w' : a.S.A.P ⁻¹' {y'}, Rel w w' ∧ T'.form y' w' = f.act 0 (partForm hW (T.form y w))) :
    RestrictsToPart T T' y y' W Rel := by
  obtain rfl : l = 0 := by
    obtain ⟨z, hz, hzl, -⟩ := hW.nontrivial l le_rfl le_rfl
    have := (T.bld y).isBuilding.floor_le z
    omega
  exact ⟨hW, f, hf⟩

/-- The restriction to a part carries `∂̄_J̃` to `∂̄_J̃`. -/
theorem section_rel (h : RestrictsToPart T T' y y' W Rel) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hy : y ∈ T.V) (hy' : y' ∈ T'.V) : Rel (a.F y) (a.F y') := by
  obtain ⟨hp, f, hf⟩ := h
  obtain ⟨w', h1, h2⟩ := hf ⟨a.F y, hF y⟩
  have h3 : T'.form y' w' = T'.form y' ⟨a.F y', hF y'⟩ := by
    rw [h2, ChartTriv.form_section ha hy (hF y), partForm_crSection, act_crSection, ChartTriv.form_section ha hy' (hF y')]
  have h4 := T'.form_injective hy' h3
  rw [h4] at h1
  exact h1

/-- If the restriction of a vector is `0` in charts of the bundle, its form vanishes on the part. -/
theorem form_eq_zero {c₁ c₂ : StrongBundleChart a.S.A.X.PObj a.S.A.P} {ν : c₁.F 0 →ₗ[ℝ] c₂.F 0} (h : RestrictsToPart T T' y y' W fun w w' => (c₂ w').2 = ν (c₁ w).2) (hy' : y' ∈ c₂.φ.source)
    {w : a.S.A.P ⁻¹' {y}} (hw : ν (c₁ w.1).2 = 0) {z : (T.bld y).dom.S} (hz : z ∈ W) : (T.form y w).1 z = 0 := by
  obtain ⟨hp, f, hf⟩ := h
  obtain ⟨w', h1, h2⟩ := hf w
  have h0 : w' = 0 := c₂.fiberLin_injective hy' (((show c₂.fiberLin hy' w' = 0 from h1.trans hw)).trans (map_zero _).symm)
  rw [h0, map_zero] at h2
  have h3 : partForm hp (T.form y w) = 0 := (f.act 0).injective (h2.symm.trans (map_zero _).symm)
  obtain ⟨ζ, rfl⟩ := ((T.bld y).dom.range_incl hp.clopen).superset hz
  exact congrArg (fun η : (Building.part hp).mu δ 0 => η.1 ζ) h3

end RestrictsToPart

/-- **A vector is `0` if its restrictions to parts which cover the building are `0`.** -/
theorem eq_zero_of_coveringParts {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {𝒦 : Type} {xb : 𝒦 → a.S.A.X.PObj.Level 1} {Tb : ∀ k, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb k))} {Z : Type} {G : Z → ScBanach} {𝔤 : VarGerm a.S.A x xb G} {u : 𝔤.V 0}
    {y : a.S.A.Obj} {y' : 𝒦 → a.S.A.Obj} (hV : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) (hs : ∀ z, ∃ k W, z ∈ W ∧ RestrictsToPart T (Tb k) y (y' k) W fun w w' => ((𝔤.cb k) w').2 = 𝔤.n k u (𝔤.c w).2) (hmb : ∀ k, y' k ∈ (𝔤.cb k).φ.source)
    (hb : ∀ k, 𝔤.n k u (𝔤.c w.1).2 = 0) : w = 0 := by
  have h1 : ∀ z, (T.form y w).1 z = 0 := fun z => Exists.elim (hs z) fun k h => Exists.elim h fun W h => h.2.form_eq_zero (hmb k) (hb k) h.1
  have h2 : T.form y w = 0 := Subtype.ext (funext h1)
  exact T.form_injective hV (h2.trans (map_zero _).symm)

end Restr

section Piece

variable {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC : C.IsBuilding 3 (δ.δ 0).δ}
  {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {S : D.Dom hβ} {S' : 𝔮.D'.Dom hβ}
  {h1 : (D.chart S).IsFull} {h2 : 𝒞 (D.chart S)} {K : (D.chart S).CRData} {h1' : (𝔮.D'.chart S').IsFull} {h2' : 𝒞 (𝔮.D'.chart S')} {K' : (𝔮.D'.chart S').CRData} {x x' : a.S.A.Obj}
  (t : TrivAt a (⟨D.chart S, h1, h2, K⟩ : CRChart δ 𝒞) x) (t' : TrivAt a (⟨𝔮.D'.chart S', h1', h2', K'⟩ : CRChart δ 𝒞) x')

set_option maxHeartbeats 1000000 in
/-- **The restriction to a part, for objects over `p` and its restriction.** The part need not be connected. -/
theorem restrictsToPart_of_piece {y y' : a.S.A.Obj} (hy : y ∈ t.V) (hy' : y' ∈ t'.V) (h0 : (t.toTriv.bld y).data.top = 0) (hr : ∀ m, (t.toTriv.pt y).1.1.1 m = 0) (hg : 𝔮.Good S (t.toTriv.pt y).1) (hqe : (t'.toTriv.pt y').1 = (𝔮.D'.chart S').retr (𝔮.res (t.toTriv.pt y).1))
    (h : 𝔮.IsPieceAt S S' (t.toTriv.pt y).1 (t'.toTriv.pt y').1) :
      RestrictsToPart t.toTriv t'.toTriv y y' (ChartData.pr (X := D.chart S) (t.toTriv.pt y).1 '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (t.toTriv.pt y).1.1))) fun w w' => (show (𝔮.D'.chart S').Fm 0 from (t'.toTriv.chart w').2) = 𝔮.hR.resF hC hB N 0 (t.toTriv.chart w).2 := by
  obtain ⟨hp, hq, l, hW, f, hf⟩ := 𝔮.exists_restr_fibre K.toFormData K'.toFormData hr hg hqe h
  refine RestrictsToPart.of_part h0 hW f fun w => ?_
  have h1 : (show (D.chart S).Fm 0 from (t.toTriv.chart w.1).2) ∈ (D.chart S).Fm.levelSub (K.model.fib (t.toTriv.pt y)) 0 := by rw [ScBanach.levelSub_zero]; exact t.toTriv.chart_snd_mem hy w
  obtain ⟨h2, h3⟩ := hf _ h1
  obtain ⟨w', hw'⟩ := ChartTriv.exists_form_eq (T := t'.toTriv) hy' (f.act 0 (partForm hW (t.toTriv.form y w)))
  exact ⟨w', ChartTriv.chart_snd_eq (T := t'.toTriv) hy' w' h2 (hw'.trans ((congrArg (fun η => f.act 0 (partForm hW η)) (t.toTriv.form_eq hy w h1)).trans h3.symm)), hw'⟩

end Piece

/-! ## 2. Compatible charts -/

/-- **Compatible charts and trivializations** at an object `x` over a building `B` with one floor and at objects `x_k` over parts of `B` which cover `B`. Two parts can have components in common. -/
structure UnionSetup (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)) (x : a.S.A.X.PObj.Level 1) (𝒦 : Type) where
  I : Type
  finI : Fintype I
  Y : I → NodalSurface 0
  B : BuildingData H (NodedSurface.sigma Y)
  hB : B.IsBuilding 3 (δ.δ 0).δ
  top : B.top = 0
  level : ∀ m, (bld hB).IsLevel δ m
  I₁ : 𝒦 → Type
  fin₁ : ∀ k, Fintype (I₁ k)
  Y₁ : ∀ k, I₁ k → NodalSurface 0
  C : ∀ k, BuildingData H (NodedSurface.sigma (Y₁ k))
  hC : ∀ k, (C k).IsBuilding 3 (δ.δ 0).δ
  e : ∀ k, (NodedSurface.sigma (Y₁ k)).S → (NodedSurface.sigma Y).S
  cover : ∀ z, ∃ k y, e k y = z
  N : ℕ
  L : BaseLoops B N
  R : TargetProj L
  D : PreChart δ B hB L R
  ρ : ℝ
  nat : D.𝓕.IsNat ρ
  𝔮 : ∀ k, D.Part (hC k) (e k)
  β : ℝ → ℝ
  hβ : IsCutoff β
  S : D.Dom hβ
  full : (D.chart S).IsFull
  cond : 𝒞 (D.chart S)
  K : (D.chart S).CRData
  S' : ∀ k, (𝔮 k).D'.Dom hβ
  full' : ∀ k, ((𝔮 k).D'.chart (S' k)).IsFull
  cond' : ∀ k, 𝒞 ((𝔮 k).D'.chart (S' k))
  K' : ∀ k, ((𝔮 k).D'.chart (S' k)).CRData
  t : TrivAt a (⟨D.chart S, full, cond, K⟩ : CRChart δ 𝒞) (a.S.A.X.PObj.levelVal 1 x)
  xb : 𝒦 → a.S.A.X.PObj.Level 1
  tb : ∀ k, TrivAt a (⟨(𝔮 k).D'.chart (S' k), full' k, cond' k, K' k⟩ : CRChart δ 𝒞) (a.S.A.X.PObj.levelVal 1 (xb k))

attribute [instance] UnionSetup.finI UnionSetup.fin₁

namespace UnionSetup

variable {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒦 : Type} (F : UnionSetup a x 𝒦)

/-- The chart at the building. -/
abbrev X : ChartData δ := F.D.chart F.S

/-- The charts at the parts. -/
abbrev Xb (k : 𝒦) : ChartData δ := (F.𝔮 k).D'.chart (F.S' k)

/-- The trivialization at `x`. -/
abbrev T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x) := F.t.toTriv

/-- The trivializations at the `x_k`. -/
abbrev Tb (k : 𝒦) : ChartTriv a (a.S.A.X.PObj.levelVal 1 (F.xb k)) := (F.tb k).toTriv

theorem pt_center : F.T.pt (a.S.A.X.PObj.levelVal 1 x) = (⟨F.X.center, F.X.center_mem⟩ : F.X.O) := congrArg ULift.down F.t.center

theorem ptb_center (k : 𝒦) : (F.Tb k).pt (a.S.A.X.PObj.levelVal 1 (F.xb k)) = (⟨(F.Xb k).center, (F.Xb k).center_mem⟩ : (F.Xb k).O) := congrArg ULift.down (F.tb k).center

/-- The chart at the building is centred at `x`. -/
theorem centred : (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 = F.T.i.X.center := congrArg Subtype.val F.pt_center

/-- The charts at the parts are centred at the `x_k`. -/
theorem centredb (k : 𝒦) : ((F.Tb k).pt (a.S.A.X.PObj.levelVal 1 (F.xb k))).1 = (F.Tb k).i.X.center := congrArg Subtype.val (F.ptb_center k)

theorem smooth_center : F.D.v₀ ∈ (ZSp δ F.hB F.N).smooth := ChartData.center_smooth_of_isLevel (X := F.X) F.level

/-- The restriction of the variations to the part `k`. -/
abbrev gb (k : 𝒦) (u : F.X.Var 0) : (F.Xb k).Sp 0 := (F.𝔮 k).varb F.S (F.S' k) u

/-- The restriction of the forms to the part `k`. -/
abbrev resb (k : 𝒦) : ScOperator F.X.Fm (F.Xb k).Fm := (F.𝔮 k).hR.resF (F.hC k) F.hB F.N

/-- **The domains of the germ.** -/
structure GermDom (U : Set (F.X.Var 0)) : Prop where
  isOpen : IsOpen U
  zero_mem : (0 : F.X.Var 0) ∈ U
  var : U ⊆ F.X.varDom
  varb : ∀ k, U ⊆ (F.𝔮 k).varbDom F.S (F.S' k)
  mem : ∀ u ∈ U, ∀ hp : F.X.var u ∈ F.X.O, (ULift.up ⟨F.X.var u, hp⟩ : F.X.Space) ∈ F.t.V'
  memb : ∀ u ∈ U, ∀ k, ∀ hp : F.gb k u ∈ (F.Xb k).O, (ULift.up ⟨F.gb k u, hp⟩ : (F.Xb k).Space) ∈ (F.tb k).V'
  good : ∀ u ∈ U, ∀ k, (F.𝔮 k).Good F.S (F.X.var u)

theorem tendsto_var : Tendsto F.X.var (𝓝 0) (𝓝 F.X.center) := by
  have h1 : ContinuousAt F.X.var 0 := (F.X.isScSmooth_var F.smooth_center).isSc1.isSc0.continuousOn_base.continuousAt (F.X.isOpen_varDom.mem_nhds F.X.zero_mem_varDom)
  have h2 := h1.tendsto
  rwa [F.X.var_zero] at h2

theorem tendsto_gb (k : 𝒦) : Tendsto (F.gb k) (𝓝 0) (𝓝 (F.Xb k).center) := by
  have h1 : ContinuousAt (F.gb k) 0 := ((F.𝔮 k).isScSmooth_varb F.S (F.S' k) F.smooth_center).isSc1.isSc0.continuousOn_base.continuousAt (((F.𝔮 k).isOpen_varbDom F.S (F.S' k) F.smooth_center).mem_nhds ((F.𝔮 k).zero_mem_varbDom F.S (F.S' k)))
  have h2 := h1.tendsto
  rwa [show F.gb k 0 = (F.Xb k).center from (F.𝔮 k).varb_zero F.S (F.S' k)] at h2

/-- **There are arbitrarily small domains.** -/
theorem exists_germDom [Finite 𝒦] {W : Set (F.X.Var 0)} (hW : W ∈ 𝓝 0) : ∃ U, F.GermDom U ∧ U ⊆ W := by
  have h1 : ∀ᶠ p in 𝓝 F.X.center, ∀ hp : p ∈ F.X.O, (ULift.up ⟨p, hp⟩ : F.X.Space) ∈ F.t.V' :=
    (eventually_space (x := F.X.centerPt)).1 (F.t.iso.base.isOpen_target.mem_nhds ((congrArg (· ∈ F.t.V') F.t.center).mp (F.t.iso.base.mapsTo F.t.mem)))
  have h2 : ∀ k, ∀ᶠ p in 𝓝 (F.Xb k).center, ∀ hp : p ∈ (F.Xb k).O, (ULift.up ⟨p, hp⟩ : (F.Xb k).Space) ∈ (F.tb k).V' := fun k =>
    (eventually_space (x := (F.Xb k).centerPt)).1 ((F.tb k).iso.base.isOpen_target.mem_nhds ((congrArg (· ∈ (F.tb k).V') (F.tb k).center).mp ((F.tb k).iso.base.mapsTo (F.tb k).mem)))
  have h3 : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), (u ∈ W ∧ u ∈ F.X.varDom) ∧ (∀ k, u ∈ (F.𝔮 k).varbDom F.S (F.S' k)) ∧ (∀ hp : F.X.var u ∈ F.X.O, (ULift.up ⟨F.X.var u, hp⟩ : F.X.Space) ∈ F.t.V') ∧
      (∀ k, ∀ hp : F.gb k u ∈ (F.Xb k).O, (ULift.up ⟨F.gb k u, hp⟩ : (F.Xb k).Space) ∈ (F.tb k).V') ∧ ∀ k, (F.𝔮 k).Good F.S (F.X.var u) :=
    (Filter.Eventually.and hW (F.X.isOpen_varDom.mem_nhds F.X.zero_mem_varDom)).and ((eventually_all.2 fun k => ((F.𝔮 k).isOpen_varbDom F.S (F.S' k) F.smooth_center).mem_nhds ((F.𝔮 k).zero_mem_varbDom F.S (F.S' k))).and
      ((F.tendsto_var.eventually h1).and ((eventually_all.2 fun k => (F.tendsto_gb k).eventually (h2 k)).and (eventually_all.2 fun k => F.tendsto_var.eventually ((F.𝔮 k).eventually_good F.S)))))
  obtain ⟨U, a1, a2, a3⟩ := _root_.eventually_nhds_iff.1 h3
  exact ⟨U, ⟨a2, a3, fun u hu => (a1 u hu).1.2, fun k u hu => (a1 u hu).2.1 k, fun u hu => (a1 u hu).2.2.1, fun u hu => (a1 u hu).2.2.2.1, fun u hu => (a1 u hu).2.2.2.2⟩, fun u hu => (a1 u hu).1.1⟩

variable {F}

namespace GermDom

variable {U : Set (F.X.Var 0)} (G : F.GermDom U)
include G

theorem var_mem {u : F.X.Var 0} (hu : u ∈ U) : F.X.var u ∈ F.X.O := F.X.var_mem (G.var hu)

theorem gb_mem {u : F.X.Var 0} (hu : u ∈ U) (k : 𝒦) : F.gb k u ∈ (F.Xb k).O := (F.Xb k).retr.apply_mem_retract (G.varb k hu).2

theorem smooth_g : IsScSmooth (E := F.X.Var) (F := F.X.Sp) U F.X.var := (F.X.isScSmooth_var F.smooth_center).of_subset (relOpen_univ' G.isOpen).isScDomain G.var

theorem smooth_gb (k : 𝒦) : IsScSmooth (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) := ((F.𝔮 k).isScSmooth_varb F.S (F.S' k) F.smooth_center).of_subset (relOpen_univ' G.isOpen).isScDomain (G.varb k)

/-- The tangent vectors along the variations are reduced: there are no interfaces. -/
theorem reduced (v : F.X.Var 0) (k : ℕ) (W : ScBanach) (T' : ScIso F.X.Sp ((ScBanach.const (Fin k → ℝ)).prod W)) (hT' : {p : F.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} = T' 0 ⁻¹' quadrant k W 0) (z : F.X.Sp 0) :
    scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 v ∈ minimalSubspaceWith T' z := by
  have h0 : IsEmpty (Fin F.B.top) := by rw [F.top]; infer_instance
  exact mem_minimalSubspaceWith_of_neg_mem T' hT' (fun m => h0.elim m) (fun m => h0.elim m) z

end GermDom

theorem smooth_resb (F : UnionSetup a x 𝒦) {U : Set (F.X.Var 0)} (hU : IsOpen U) (k : 𝒦) : IsScSmooth (E := F.X.Var.prod F.X.Fm) (F := (F.Xb k).Fm) (U ×ˢ (univ : Set (F.X.Fm 0))) fun p => F.resb k 0 p.2 :=
  IsScSmooth.comp ((relOpen_univ' hU).prod_univ F.X.Fm).isScDomain (isScDomain_univ _) ((F.resb k).isScSmooth (isScDomain_univ _)) ((ScBanach.prodSndOp F.X.Var F.X.Fm).isScSmooth ((relOpen_univ' hU).prod_univ F.X.Fm).isScDomain) (mapsTo_univ _ _)

/-- **The germ of the variations of the building together with its parts.** There are no trivial cylinders. -/
def germ {U : Set (F.X.Var 0)} (G : F.GermDom U) : VarGerm a.S.A x F.xb fun _ : Empty => ScBanach.const ℝ where
  V := F.X.Var
  U := U
  isOpen := G.isOpen
  zero_mem := G.zero_mem
  c := F.T.chart
  isChart := F.T.isChart_chart
  mem := F.T.chart_source.symm.subset F.t.mem
  cb k := (F.Tb k).chart
  isChartb k := (F.Tb k).isChart_chart
  memb k := (F.Tb k).chart_source.symm.subset (F.tb k).mem
  g := F.X.var
  smooth_g := G.smooth_g
  maps_g u hu := F.T.mem_chart_O.2 ⟨G.var_mem hu, G.mem u hu _⟩
  g_zero := F.X.var_zero.trans (congrArg Subtype.val F.pt_center).symm
  reduced v k W T' hT' := G.reduced v k W T' hT' _
  gb := F.gb
  smooth_gb := G.smooth_gb
  maps_gb k u hu := (F.Tb k).mem_chart_O.2 ⟨G.gb_mem hu k, G.memb u hu k _⟩
  gb_zero k := ((F.𝔮 k).varb_zero F.S (F.S' k)).trans (congrArg Subtype.val (F.ptb_center k)).symm
  n k _ := (F.resb k 0).toLinearMap
  smooth_n k := F.smooth_resb G.isOpen k
  nY z _ := z.elim
  smooth_nY z := z.elim

/-! ## 3. The parts along the germ -/

variable {U : Set (F.X.Var 0)} (G : F.GermDom U)

theorem pt_mem {u : F.X.Var 0} (hu : u ∈ U) : (F.germ G).pt u ∈ F.t.V := F.T.chart_symm_mem (G.var_mem hu) (G.mem u hu _)

theorem ptb_mem (k : 𝒦) {u : F.X.Var 0} (hu : u ∈ U) : (F.germ G).ptb k u ∈ (F.tb k).V := (F.Tb k).chart_symm_mem (G.gb_mem hu k) (G.memb u hu k _)

theorem pt_pt {u : F.X.Var 0} (hu : u ∈ U) : (F.T.pt ((F.germ G).pt u)).1 = F.X.var u := congrArg (fun z : F.X.Space => z.down.1) (F.T.pt_chart_symm (G.var_mem hu) (G.mem u hu _))

theorem ptb_ptb (k : 𝒦) {u : F.X.Var 0} (hu : u ∈ U) : ((F.Tb k).pt ((F.germ G).ptb k u)).1 = F.gb k u := congrArg (fun z : (F.Xb k).Space => z.down.1) ((F.Tb k).pt_chart_symm (G.gb_mem hu k) (G.memb u hu k _))

variable (F) in
theorem r_zero (p : F.X.Sp 0) (m : Fin F.B.top) : p.1.1 m = 0 := by
  have := m.2
  have h := F.top
  omega

variable (F) in
/-- **The part `k` of the building over the object `y`**, for `y` near `x`. -/
def partSet (k : 𝒦) (y : a.S.A.Obj) : Set (F.T.bld y).dom.S := ChartData.pr (X := F.X) (F.T.pt y).1 '' (range (F.e k) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar (F.T.pt y).1.1))

variable (F) in
theorem bld_top (y : a.S.A.Obj) : (F.T.bld y).data.top = 0 := by
  have : IsEmpty (Fin (F.D.chart F.S).B.top) := ⟨fun m => absurd m.2 (by have := F.top; change ¬ m.1 < F.B.top; omega)⟩
  refine (ChartData.glued_top (X := F.X) (F.T.pt y).2).trans ?_
  rw [Finset.univ_eq_empty]; rfl

variable (F) in
/-- **The parts cover the building.** -/
theorem exists_mem_partSet {y : a.S.A.Obj} (z : (F.T.bld y).dom.S) : ∃ k, z ∈ F.partSet k y := by
  obtain ⟨ζ, hζ, rfl⟩ := F.X.exists_pr (F.T.pt y).1 z
  obtain ⟨k, w, rfl⟩ := F.cover ζ
  exact ⟨k, _, ⟨⟨w, rfl⟩, hζ⟩, rfl⟩

variable (F) in
/-- **The intersection of two parts** is a part, if this holds at the centre. -/
theorem partSet_inter {k k' l : 𝒦} (h : range (F.e k) ∩ range (F.e k') = range (F.e l)) (y : a.S.A.Obj) : F.partSet k y ∩ F.partSet k' y = F.partSet l y := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨⟨z, ⟨h1, h2⟩, rfl⟩, ⟨z', ⟨h3, h4⟩, h5⟩⟩
    refine ⟨z, ⟨h.subset ⟨h1, ?_⟩, h2⟩, rfl⟩
    exact mem_of_proj_eq F.hB (F.D.𝓕.agrees_parO _) ((F.𝔮 k').gluePart (ChartData.mem_glueDom (X := F.X) (F.T.pt y).2) (F.r_zero _)) h4 h2 h5 h3
  · obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := hz
    have h3 := h.superset h1
    exact ⟨⟨z, ⟨h3.1, h2⟩, rfl⟩, ⟨z, ⟨h3.2, h2⟩, rfl⟩⟩

variable (F) in
/-- **The union of two parts** is the building, if this holds at the centre. -/
theorem partSet_union {k k' : 𝒦} (h : range (F.e k) ∪ range (F.e k') = univ) (y : a.S.A.Obj) : F.partSet k y ∪ F.partSet k' y = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨ζ, hζ, rfl⟩ := F.X.exists_pr (F.T.pt y).1 z
  exact (h.superset (mem_univ ζ)).imp (fun h1 => ⟨ζ, ⟨h1, hζ⟩, rfl⟩) fun h1 => ⟨ζ, ⟨h1, hζ⟩, rfl⟩

/-- The point of the chart at the part `k` belongs to the part `k` of the building, along the germ. -/
theorem isPieceAt_germ (k : 𝒦) {u : F.X.Var 0} (hu : u ∈ U) : (F.𝔮 k).IsPieceAt F.S (F.S' k) (F.T.pt ((F.germ G).pt u)).1 ((F.Tb k).pt ((F.germ G).ptb k u)).1 := by
  rw [pt_pt G hu, ptb_ptb G k hu]
  exact (F.𝔮 k).isPieceAt_retr F.S (F.S' k) (G.var_mem hu) (F.X.var_r u) (G.good u hu k) (G.varb k hu).2

set_option maxHeartbeats 1000000 in
/-- **The restriction to the parts along the germ.** -/
theorem restrictsToPart_germ (k : 𝒦) {u : F.X.Var 0} (hu : u ∈ U) :
    RestrictsToPart F.T (F.Tb k) ((F.germ G).pt u) ((F.germ G).ptb k u) (F.partSet k ((F.germ G).pt u)) fun w w' => (((F.germ G).cb k) w').2 = (F.germ G).n k u ((F.germ G).c w).2 := by
  have h1 := pt_pt G hu
  have h2 := ptb_ptb G k hu
  exact restrictsToPart_of_piece (F.𝔮 k) F.t (F.tb k) (pt_mem G hu) (ptb_mem G k hu) (F.bld_top _) (F.r_zero _) (by rw [h1]; exact G.good u hu k) (by rw [h1, h2]; rfl) (isPieceAt_germ G k hu)

/-- For `u = 0` the restrictions are vectors over the parts. -/
theorem germ_n_fib (k : 𝒦) (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) : ∃ w' : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (F.xb k)}, (((F.germ G).cb k) w'.1).2 = (F.germ G).n k 0 ((F.germ G).c w.1).2 := by
  obtain ⟨hp, f, hf⟩ := restrictsToPart_germ G k G.zero_mem
  obtain ⟨w', h1, -⟩ := hf ⟨w.1, (show a.S.A.P w.1 = _ from w.2).trans (F.germ G).pt_zero.symm⟩
  exact ⟨⟨w'.1, (show a.S.A.P w'.1 = _ from w'.2).trans ((F.germ G).ptb_zero k)⟩, h1⟩

/-- **The restrictions to the parts carry `∂̄_J̃` to `∂̄_J̃`** along the germ. -/
theorem germ_n_f (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (k : 𝒦) {u : F.X.Var 0} (hu : u ∈ U) : (F.germ G).n k u ((F.germ G).c.principal a.F ((F.germ G).g u)) = ((F.germ G).cb k).principal a.F ((F.germ G).gb k u) :=
  ((restrictsToPart_germ G k hu).section_rel ha hF (pt_mem G hu) (ptb_mem G k hu)).symm

/-- **The restrictions to the parts are together injective.** -/
theorem germ_inj (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) (hb : ∀ k, (F.germ G).n k 0 ((F.germ G).c w.1).2 = 0) : w = 0 := by
  have key : ∀ y, y = (F.germ G).pt 0 → ∀ w : a.S.A.P ⁻¹' {y}, (∀ k, (F.germ G).n k 0 ((F.germ G).c w.1).2 = 0) → w = 0 := by
    rintro _ rfl w hb
    exact eq_zero_of_coveringParts (𝔤 := F.germ G) (Tb := F.Tb) (y' := fun k => (F.germ G).ptb k 0) (pt_mem G G.zero_mem) w (fun z => Exists.elim (F.exists_mem_partSet z) fun k h => ⟨k, _, h, restrictsToPart_germ G k G.zero_mem⟩) (fun k => ((F.germ G).cb k).φ.symm_mapsTo ((F.germ G).maps_gb k G.zero_mem)) hb
  exact key _ (F.germ G).pt_zero.symm w hb

/-- **The germ of the variations, compatible with the section.** -/
def partGerm (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) : PartGerm a.S.A a.F x F.xb fun _ : Empty => ScBanach.const ℝ :=
  { F.germ G with
    n_fib := germ_n_fib G
    n_f := fun k _ hu => germ_n_f G ha hF k hu
    inj := fun w hb _ => germ_inj G w hb }

@[simp] theorem toVarGerm_partGerm (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) : (partGerm G ha hF).toVarGerm = F.germ G := rfl

variable (F) in
/-- The building at the centre of the system is the building over `x`. -/
theorem nonempty_isoCenter : Nonempty (Building.Iso (bld F.hB) (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) := by
  have key : ∀ p : F.X.O, p = ⟨F.X.center, F.X.center_mem⟩ → Nonempty (Building.Iso (bld F.hB) (F.X.glued p.1 p.2)) := by
    rintro _ rfl
    let ⟨Φ, _⟩ := F.X.exists_isoCenter
    exact ⟨Φ⟩
  exact key _ F.pt_center

variable (F) in
/-- The building of the part `k` is the building over `x_k`. -/
theorem nonempty_isoCenterb (k : 𝒦) : Nonempty (Building.Iso (bld (F.hC k)) ((F.Tb k).bld (a.S.A.X.PObj.levelVal 1 (F.xb k)))) := by
  have key : ∀ p : (F.Xb k).O, p = ⟨(F.Xb k).center, (F.Xb k).center_mem⟩ → Nonempty (Building.Iso (bld (F.hC k)) ((F.Xb k).glued p.1 p.2)) := by
    rintro _ rfl
    let ⟨Φ, _⟩ := (F.Xb k).exists_isoCenter
    exact ⟨Φ⟩
  exact key _ (F.ptb_center k)

end UnionSetup

/-! ## 4. Existence -/

/-- **A part of a building with one floor and without trivial cylinders is a union of pieces**, with an isomorphism from the building of the union to the part over the inclusions. -/
theorem PieceSystem.exists_union_of_isPart {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type} (𝔓 : PieceSystem hB 𝒥)
    (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') (hcyl : ∀ z, ¬ B.IsTrivialCyl z) {W : Set (NodedSurface.sigma Y).S} (hW : B.IsPart W 0 0) :
    ∃ (𝒲 : 𝔓.Union) (g : Building.Iso (bld 𝒲.hC) (Building.part (α := bld hB) hW)), ∀ y, Building.partIncl (α := bld hB) hW (g.φ.φ y) = 𝒲.e y := by
  obtain ⟨I₁, hI₁, Y₁, φ, hC, hR, hq⟩ := exists_sigma_part hB hW
  let e : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S := fun z => (NodedSurface.sigma Y).incl hW.clopen (φ.φ z)
  have hr : range ((NodedSurface.sigma Y).incl hW.clopen) = W := (NodedSurface.sigma Y).range_incl _
  have he : range e = W := (φ.φ.surjective.range_comp _).trans hr
  have hA : BuildingData.Agree e ((B.restrict hW.clopen 0 0).pull φ) B 0 := hW.agree.pullIso φ
  refine ⟨{
    I₁ := I₁
    fin := hI₁
    Y₁ := Y₁
    C := _
    hC := hC
    e := e
    hR := hR
    i := 0
    agree := hA
    part := by rw [he]; exact hW
    top := Nat.sub_self 0
    not_cyl := fun y => ⟨fun h => hcyl _ ((hA.isTrivialCyl_iff hB.floor_node y).1 h), hcyl _⟩
    pair := hq
    sat := fun b y z h => ?_ }, (Building.part (α := bld hB) hW).transportIso le_rfl (δ.δ 0).pos _ φ, fun y => rfl⟩
  rintro _ ⟨y', rfl⟩
  have h1 : 𝔓.e b y ∈ W := he.subset ⟨z, h.symm⟩
  have hf : ∀ b y y', B.floor (𝔓.e b y) = B.floor (𝔓.e b y') := fun b y y' => (𝔓.floor b y).trans (𝔓.floor b y').symm
  exact he.superset (NodedSurface.mem_of_pieceOf_eq (X := NodedSurface.sigma (𝔓.Y' b)) (U := 𝔓.e b ⁻¹' W) (hW.clopen.preimage (𝔓.agree b).emb.emb.continuous) (fun x x' hx h2 => hW.node _ _ ⟨((𝔓.agree b).nodes x x').2 hx, hf b x x'⟩ h2) (hconn b y y') h1)

/-- **There are compatible charts and trivializations at every smooth object** over a building with one floor and without trivial cylinders, and at objects over the parts of a finite cover. The isomorphism `g` of the building at the centre with `α` takes the inclusions of the parts to those of the given parts `W_k`. -/
theorem exists_unionSetup {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) (hT : a.S.A.X.PObj.levelVal 1 x ∈ T.V) (f₀ : Building.Iso α (T.bld (a.S.A.X.PObj.levelVal 1 x)))
    (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) {𝒦 : Type} [Finite 𝒦] {W : 𝒦 → Set α.dom.S} (hW : ∀ k, α.data.IsPart (W k) 0 0) (hcov : ∀ z, ∃ k, z ∈ W k) :
    ∃ (F : UnionSetup a x 𝒦) (g : Building.Iso (bld F.hB) α), ∀ k, ∃ gk : Building.Iso (bld (F.hC k)) (Building.part (hW k)), ∀ y, Building.partIncl (hW k) (gk.φ.φ y) = g.φ.φ (F.e k y) := by
  have hα := T.rep hT
  have hl := T.isLevel_of_smooth hT hx
  obtain ⟨I, hI, Y, e, hB, -⟩ := Building.exists_goodData δ α
  let f : Building.Iso (bld hB) α := α.transportIso le_rfl (δ.δ 0).pos _ e
  have hlB : ∀ m, (bld hB).IsLevel δ m := fun m => (f.trans f₀).isLevel (hl m)
  have hcB : ∀ z, ¬ (bld hB).data.IsTrivialCyl z := fun z h => hcyl _ ((isTrivialCyl_iso f z).2 h)
  have hWB : ∀ k, (bld hB).data.IsPart (f.symm.φ.φ '' W k) 0 0 := fun k => Building.isPart_image f.symm (hW k)
  obtain ⟨𝔓, h𝔓⟩ := Building.exists_pieceSystem hB fun f c => by
    obtain ⟨κ, -, hκ⟩ := Building.exists_partsEquiv f (Building.InvariantParts.carries f)
    exact ⟨κ c, hκ c⟩
  have hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y' := fun b => Building.isConn_iff.1 (Building.isConn_of_iso_piece (h𝔓 b).choose)
  choose 𝒲 g hg using fun k => 𝔓.exists_union_of_isPart hconn hcB (hWB k)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, IsCutoff β := ⟨_, isCutoff_stdCutoff⟩
  obtain ⟨N, L, R, D, ρ, 𝔮, hnat, ⟨S₀⟩, -, hS'⟩ := 𝔓.exists_unionParts hconn 𝒲 hβ
  obtain ⟨S, h1, h2, ⟨K⟩⟩ := S₀.exists_good h𝒞
  choose S' h1' h2' h3' using fun k => (hS' k).some.exists_good h𝒞
  obtain ⟨t⟩ := exists_trivAt (i := (⟨D.chart S, h1, h2, K⟩ : CRChart δ 𝒞)) hα (f.trans f₀).symm
  choose y hy using fun k => exists_obj a (bld (𝒲 k).hC)
  have h4 : ∀ k, Nonempty (TrivAt a (⟨(𝔮 k).D'.chart (S' k), h1' k, h2' k, (h3' k).some⟩ : CRChart δ 𝒞) (y k)) := fun k => exists_trivAt (i := (⟨(𝔮 k).D'.chart (S' k), h1' k, h2' k, (h3' k).some⟩ : CRChart δ 𝒞)) (hy k) (Building.Iso.refl _)
  have h5 : ∀ k, y k ∈ a.S.A.X.PObj.levelSet 1 := fun k => mem_iInter.1 ((h4 k).some.mem_smoothSet fun m => (g k).isLevel ((hWB k).isBuilding (hlB m) (by omega) (δ.δ m).pos)) 1
  have hcov' : ∀ z, ∃ k y, (𝒲 k).e y = z := fun z => by
    obtain ⟨k, hk⟩ := hcov (f.φ.φ z)
    obtain ⟨w, hw⟩ := ((bld hB).dom.range_incl (hWB k).clopen).superset ⟨_, hk, f.φ.symm_φ_apply z⟩
    obtain ⟨y, rfl⟩ := (g k).φ.surjective w
    exact ⟨k, y, (hg k y).symm.trans hw⟩
  let F : UnionSetup a x 𝒦 := {
    I := I, finI := hI, Y := Y, B := _, hB := hB, top := h0, level := hlB, I₁ := fun k => (𝒲 k).I₁, fin₁ := fun k => (𝒲 k).fin, Y₁ := fun k => (𝒲 k).Y₁, C := fun k => (𝒲 k).C, hC := fun k => (𝒲 k).hC, e := fun k => (𝒲 k).e, cover := hcov'
    N := N, L := L, R := R, D := D, ρ := ρ, nat := hnat, 𝔮 := 𝔮, β := β, hβ := hβ, S := S, full := h1, cond := h2, K := K
    S' := S', full' := h1', cond' := h2', K' := fun k => (h3' k).some, t := t, xb := fun k => a.S.A.X.PObj.levelMk 1 (y k) (h5 k), tb := fun k => (h4 k).some }
  refine ⟨F, f, fun k => ?_⟩
  have h6 : (fun y => f.φ.φ (Building.partIncl (hWB k) y)) '' univ = range (Building.partIncl (hW k)) := by
    rw [image_univ, range_comp' f.φ.φ]
    exact (congrArg (f.φ.φ '' ·) ((bld hB).dom.range_incl (hWB k).clopen)).trans ((Building.image_image_symm f (W k)).trans (α.dom.range_incl (hW k).clopen).symm)
  exact ⟨(g k).trans (Building.isoOfAgree (Building.agree_part (hWB k)) (Building.agree_part (hW k)) f h6), fun y => (Building.isoOfAgree_apply (Building.agree_part (hWB k)) (Building.agree_part (hW k)) f h6 _).trans (congrArg f.φ.φ (hg k y))⟩

/-! ## 5. Two parts and their intersection -/

section Common

variable {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- **A germ of variations of `α = b₁ ⊔ b₂ ⊔ c`** (one floor) with the three parts `α₁ = b₁ ⊔ c`, `α₂ = b₂ ⊔ c`, `c`: `W₁ ∪ W₂` is everything and `c = W₁ ∩ W₂`. -/
structure IsCommonGerm {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) {x : a.S.A.X.PObj.Level 1} (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) {xb : Fin 3 → a.S.A.X.PObj.Level 1}
    (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))) {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm a.S.A x xb G) : Prop where
  noY : IsEmpty Y
  iso : Nonempty (Building.Iso α (T.bld (a.S.A.X.PObj.levelVal 1 x)))
  iso₁ : Nonempty (Building.Iso (Building.part h₁) ((Tb 0).bld (a.S.A.X.PObj.levelVal 1 (xb 0))))
  iso₂ : Nonempty (Building.Iso (Building.part h₂) ((Tb 1).bld (a.S.A.X.PObj.levelVal 1 (xb 1))))
  isoc : Nonempty (Building.Iso (Building.part hc) ((Tb 2).bld (a.S.A.X.PObj.levelVal 1 (xb 2))))
  near : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), ∃ V₁ V₂, V₁ ∪ V₂ = univ ∧ RestrictsToPart T (Tb 0) (𝔤.pt w) (𝔤.ptb 0 w) V₁ (fun v v' => ((𝔤.cb 0) v').2 = 𝔤.n 0 w (𝔤.c v).2) ∧ RestrictsToPart T (Tb 1) (𝔤.pt w) (𝔤.ptb 1 w) V₂ (fun v v' => ((𝔤.cb 1) v').2 = 𝔤.n 1 w (𝔤.c v).2) ∧
    RestrictsToPart T (Tb 2) (𝔤.pt w) (𝔤.ptb 2 w) (V₁ ∩ V₂) fun v v' => ((𝔤.cb 2) v').2 = 𝔤.n 2 w (𝔤.c v).2

/-- The parts of `b₁ ⊔ b₂ ⊔ c`. -/
def commonParts {X : Type*} (W₁ W₂ : Set X) : Fin 3 → Set X := ![W₁, W₂, W₁ ∩ W₂]

/-- **There are compatible charts at `α = b₁ ⊔ b₂ ⊔ c` and at `b₁ ⊔ c`, `b₂ ⊔ c`, `c`**; for all domains `U` the germ of the variations is a germ with these three parts. Nodes are allowed. -/
theorem exists_commonSetup {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) (hT : a.S.A.X.PObj.levelVal 1 x ∈ T.V) (f₀ : Building.Iso α (T.bld (a.S.A.X.PObj.levelVal 1 x)))
    (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hcov : W₁ ∪ W₂ = univ) :
    ∃ (F : UnionSetup a x (Fin 3)) (g : Building.Iso (bld F.hB) α), (∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k) ∧ ∀ (U : Set (F.X.Var 0)) (G : F.GermDom U), IsCommonGerm h₁ h₂ hc F.T F.Tb (F.germ G) := by
  have hW : ∀ k, α.data.IsPart (commonParts W₁ W₂ k) 0 0 := fun k => by
    fin_cases k
    exacts [h₁, h₂, hc]
  obtain ⟨F, g, h⟩ := exists_unionSetup hx T hT f₀ h0 hcyl hW fun z => (hcov.superset (mem_univ z)).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have hr : ∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k := fun k => by
    obtain ⟨gk, hk⟩ := h k
    rw [← range_comp' g.φ.φ, ← funext hk]
    exact (gk.φ.surjective.range_comp _).trans (α.dom.range_incl (hW k).clopen)
  have hi : Injective (g.φ.φ '' ·) := g.φ.φ.injective.image_injective
  refine ⟨F, g, hr, fun U G => ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact F.nonempty_isoCenter.map fun Φ => g.symm.trans Φ
  · exact (F.nonempty_isoCenterb 0).map fun Φ => (h 0).choose.symm.trans Φ
  · exact (F.nonempty_isoCenterb 1).map fun Φ => (h 1).choose.symm.trans Φ
  · exact (F.nonempty_isoCenterb 2).map fun Φ => (h 2).choose.symm.trans Φ
  · have e1 : range (F.e 0) ∪ range (F.e 1) = univ := hi ((image_union _ _ _).trans ((congrArg₂ (· ∪ ·) (hr 0) (hr 1)).trans (hcov.trans (image_univ_of_surjective g.φ.surjective).symm)))
    have e2 : range (F.e 0) ∩ range (F.e 1) = range (F.e 2) := hi ((image_inter g.φ.φ.injective).trans ((congrArg₂ (· ∩ ·) (hr 0) (hr 1)).trans (hr 2).symm))
    filter_upwards [G.isOpen.mem_nhds G.zero_mem] with w hw
    refine ⟨_, _, F.partSet_union e1 _, UnionSetup.restrictsToPart_germ G 0 hw, UnionSetup.restrictsToPart_germ G 1 hw, ?_⟩
    rw [F.partSet_inter e2]
    exact UnionSetup.restrictsToPart_germ G 2 hw

end Common

end SFT
