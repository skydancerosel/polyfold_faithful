import SFT.Orientation.CrossChange
import SFT.Orientation.CentreGlue

/-!
# Morphisms carry the orientation of a chart to the orientation of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1.

Let `φ : x → x'` be a morphism between smooth objects, `S` and `S'` two choices of charts centred at `x` and `x'`, embeddings, sections, points, cut-off functions, coordinates at the punctures and decorations. If `φ_*` carries the decoration of `S` to that of `S'`,
then `φ_*` carries the orientation of `DET (f, x)` given by `S` to the orientation of `DET (f, x')` given by `S'`: **`CentreSetup.orMor_or`**.

* `ChartData.act_centre`, `ChartData.rel_centre`: the isomorphism of `φ` between the buildings over `x` and `x'` is an isomorphism `Φ₀` of the buildings at the centres; the fibres and the decorations correspond to each other under `Φ₀`.
* `CentreSetup.fibre_cross`: the map of the fibres of `φ` is the isomorphism `T` of `CentreSetup.exists_glue_opOr`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 1. Two parametrizations -/

section Abstract

universe v

variable {Obj Mor : Type v} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type v} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W} (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet) (p : ChartPoint B x) (p' : ChartPoint B x')
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
  {G F' G₁ F₁ : ScBanach} {C : Set (G 0)} {C₁ : Set (G₁ 0)} [CompleteSpace (G 0)] [CompleteSpace (G₁ 0)] (M : ChartParam p G F' C) (M' : ChartParam p' G₁ F₁ C₁) {S : FredholmOp (G 0) (F' 0)} {S' : FredholmOp (G₁ 0) (F₁ 0)}

variable {p p'} in
/-- A map `t` of the tangent spaces, read in two parametrizations. -/
def ChartParam.readTan (M : ChartParam p G F' C) (M' : ChartParam p' G₁ F₁ C₁) (t : ↥p.T ≃L[ℝ] ↥p'.T) : G 0 ≃L[ℝ] G₁ 0 := M.tan.symm.trans (t.trans M'.tan)

variable {p p'} in
theorem ChartParam.readTan_apply (M : ChartParam p G F' C) (M' : ChartParam p' G₁ F₁ C₁) (t : ↥p.T ≃L[ℝ] ↥p'.T) (q : G 0) : M.readTan M' t q = M'.tan (t (M.tan.symm q)) := rfl

/-- **The action of a morphism on the orientations**, if `σ` read in the parametrizations takes `o` to `o'`. The maps `Kx`, `Ax`, `φ`, `φ'` are names for the maps of the fibres and of the tangent spaces. -/
theorem ChartParam.orMor_moves (h : IsCompactOperator (S.1 - M.lin f)) (h' : IsCompactOperator (S'.1 - M'.lin f)) {Kx : ↥p.K ≃L[ℝ] ↥p'.K} (eK : Kx = crossK E σ hx hx' hs hs' p p')
    {Ax : G 0 ≃L[ℝ] G₁ 0} {t : ↥p.T ≃L[ℝ] ↥p'.T} (et : t = crossT E σ hx hx' hs hs' p p') (eA : Ax = M.readTan M' t) {φ : ↥p.K ≃L[ℝ] F' 0} (eφ : φ = M.fibre) {φ' : ↥p'.K ≃L[ℝ] F₁ 0} (eφ' : φ' = M'.fibre)
    {o : Orientation.Or S} {o' : Orientation.Or S'} {R : F' 0 → F₁ 0 → Prop} (hm : Moves Ax o o' R) (hR : ∀ Γ : F' 0 ≃L[ℝ] F₁ 0, (∀ ζ, R ζ (Γ ζ)) → ∀ k, φ' (Kx k) = Γ (φ k)) :
    E.orMor hF hsec σ hx hx' hs hs' (M.toOrx hF.2 hs hsec h o) = M'.toOrx hF.2 hs' hsec h' o' := by
  subst eK et eA eφ eφ'
  obtain ⟨Γ, hN, hv, hG⟩ := hm
  rw [ChartParam.toOrx_orMor E σ hx hx' hs hs' p p' hF hsec M M' h h' (fun v => by rw [ChartParam.readTan_apply, M.tan.symm_apply_apply]) (hR Γ hv) hN o, hG]

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The building at the centre -/

namespace ChartData

variable {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull}

/-- Two transitions between the same points agree if and only if the isomorphisms agree. -/
theorem transOf_inj {p : X.Space} {p' : X'.Space} {f g : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)} (h : transOf hX hX' p p' f = transOf hX hX' p p' g) : f = g := eq_of_heq (congr_arg_heq trIso h)

/-- **The action on the fibres**, transferred to the centres. -/
theorem act_centre (D : X.CRData) (D' : X'.CRData) {p : X.Space} {p' : X'.Space} {f : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)}
    (h : transOf hX hX' p p' f = transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨X'.center, X'.center_mem⟩⟩ Φ₀) {ξ : X.Fm 0} (hξ : ξ ∈ X.Fm.levelSub (D.model.fib p.down) 0) {ξ' : X'.Fm 0} (hξ' : ξ' ∈ X'.Fm.levelSub (D'.model.fib p'.down) 0)
    (e : D'.fibreEquiv₀ p'.down (m := 0) (Nat.zero_le 1) ⟨ξ', hξ'⟩ = f.act 0 (D.fibreEquiv₀ p.down (m := 0) (Nat.zero_le 1) ⟨ξ, hξ⟩)) :
    ∃ (h1 : ξ ∈ X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) (h2 : ξ' ∈ X'.Fm.levelSub (D'.model.fib ⟨X'.center, X'.center_mem⟩) 0),
      D'.fibreEquiv₀ ⟨X'.center, X'.center_mem⟩ (m := 0) (Nat.zero_le 1) ⟨ξ', h2⟩ = Φ₀.act 0 (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ⟨ξ, h1⟩) := by
  obtain rfl : p = ⟨⟨X.center, X.center_mem⟩⟩ := congrArg trSrc h
  obtain rfl : p' = ⟨⟨X'.center, X'.center_mem⟩⟩ := congrArg trTgt h
  obtain rfl := transOf_inj h
  exact ⟨hξ, hξ', e⟩

theorem turn_center (x : X.Srf.S) : X.turn X.center x = 0 := by
  by_cases h : x ∈ X.B.neg ∪ X.B.pos
  · rw [show X.turn X.center x = X.turn X.center (⟨x, h⟩ : FreePunct X.B).1 from rfl, turn_eq, sub_self, mul_zero, zero_div]
  · exact dif_neg h

variable [CompactSpace Q] {bp : orbits H → Q}

theorem decoMap_L_center (x : X.Srf.S) (v : E2) : (decoMap bp X.center_mem).L x v = MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) x v := by
  change prD X.center x (X.Srf.rot x (X.turn X.center x) v) = _
  rw [turn_center, show X.Srf.rot x 0 v = v by simp [NodedSurface.rot]]
  rfl

/-- **The decorations**, transferred to the centres: they correspond to each other under the isomorphism `e` of the two buildings. -/
theorem rel_centre {p : X.Space} {p' : X'.Space} {f : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)}
    (h : transOf hX hX' p p' f = transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨X'.center, X'.center_mem⟩⟩ Φ₀) {d : NumDeco bp (bld X.hB)} {d' : NumDeco bp (bld X'.hB)}
    (e : transport bp p'.down.2 d'.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f (transport bp p.down.2 d.cls)) : (DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (isoAt Φ₀)).Rel d d' := by
  obtain rfl : p = ⟨⟨X.center, X.center_mem⟩⟩ := congrArg trSrc h
  obtain rfl : p' = ⟨⟨X'.center, X'.center_mem⟩⟩ := congrArg trTgt h
  obtain rfl := transOf_inj h
  refine (DecoMap.map_mk_iff _).1 ((decoMap bp X'.center_mem).map.injective (Eq.trans ?_ e.symm))
  refine DecoMap.map_square _ _ _ _ (fun x _ => pr_isoAt f x) (fun x _ v => ⟨1, one_pos, ?_⟩) d.cls
  rw [one_smul, decoMap_L_center]
  exact (D_isoAt f x v).trans (congrArg (f.φ.D (ChartData.pr X.center x)) (decoMap_L_center (bp := bp) x v).symm)

/-- Corresponding decorations: the orders and the rays. -/
theorem ends_of_rel (hT : X.B.top = 0) {f : Building.Iso (bld X.hB) (bld X'.hB)} {d : NumDeco bp (bld X.hB)} {d' : NumDeco bp (bld X'.hB)} (h : (DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt f).Rel d d') :
    d'.toDeco.ends = d.toDeco.ends.map f.φ.φ ∧ ∀ y ∈ X.B.punct, ∃ r : ℝ, 0 < r ∧ d'.ray (f.φ.φ y) = r • f.φ.D y (d.ray y) :=
  ⟨(congrArg₂ (· ++ ·) h.2.1 h.1).trans List.map_append.symm, fun y hy => h.2.2.2 y ((mem_punct_iff_of_top hT).1 hy)⟩

/-- Two forms with the same values off the punctures and the nodes are equal. -/
theorem form_ext [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {ζ ζ' : ((mapBundle 𝒜 h).sp 2 le_rfl) 0}
    (e : ∀ y ∉ (endSystem δ X.hB).pts, ∀ v, evM 𝒜 h y ζ v = evM 𝒜 h y ζ' v) : ζ = ζ' := (mapBundle 𝒜 h).ev_inj fun y => by
  by_cases hy : y ∈ (endSystem δ X.hB).pts
  · exact (((mapBundle 𝒜 h).ev_mem_forms ζ).1.zero y hy).trans (((mapBundle 𝒜 h).ev_mem_forms ζ').1.zero y hy).symm
  · exact ContinuousLinearMap.ext (e y hy)

/-- **The values of the forms** in the coordinates of the embeddings, if the forms correspond to each other under `f`. -/
theorem formRel_centre [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
    {𝒜' : Ambient J (emC X'.L)} {h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u} {C : SecCoord X 𝒜 h} {C' : SecCoord X' 𝒜' h'} (Fc : FibreChange C) (Fc' : FibreChange C') (D : X.CRData) (D' : X'.CRData) {p : X.Space} {p' : X'.Space}
    {f : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)}
    (hf : transOf hX hX' p p' f = transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨X'.center, X'.center_mem⟩⟩ Φ₀) {ξ : X.Fm 0} (hξ : ξ ∈ X.Fm.levelSub (D.model.fib p.down) 0) {ξ' : X'.Fm 0} (hξ' : ξ' ∈ X'.Fm.levelSub (D'.model.fib p'.down) 0)
    (e : D'.fibreEquiv₀ p'.down (m := 0) (Nat.zero_le 1) ⟨ξ', hξ'⟩ = f.act 0 (D.fibreEquiv₀ p.down (m := 0) (Nat.zero_le 1) ⟨ξ, hξ⟩)) : FormRel 𝒜 𝒜' (isoAt Φ₀).φ h h' (le_refl 2) 0 (Fc.A X.center ξ) (Fc'.A X'.center ξ') := by
  obtain ⟨n1, n2, h2⟩ := act_centre D D' hf hξ hξ' e
  exact fun y hy v => value_act Fc Fc' D D' Φ₀ ⟨ξ, n1⟩ ⟨ξ', n2⟩ h2 hy v

/-- The form which corresponds to `ζ` is unique. -/
theorem formRel_unique [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
    {𝒜' : Ambient J (emC X'.L)} {h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u} (e : Building.Iso (bld X.hB) (bld X'.hB)) {ζ : (mapBundle 𝒜 h).sp 2 (le_refl 2) 0} {ζ₁ ζ₂ : (mapBundle 𝒜' h').sp 2 (le_refl 2) 0}
    (h1 : FormRel 𝒜 𝒜' e.φ h h' (le_refl 2) 0 ζ ζ₁) (h2 : FormRel 𝒜 𝒜' e.φ h h' (le_refl 2) 0 ζ ζ₂) : ζ₁ = ζ₂ := by
  refine form_ext fun y' hy' v' => ?_
  obtain ⟨y, rfl⟩ := e.φ.φ.surjective y'
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective (f := (e.φ.D y : E2 →ₗ[ℝ] E2))).1 (e.φ.D_injective y) v'
  have hy : y ∉ (endSystem δ X.hB).pts := fun h3 => hy' (((compatOn_iso e).pts y).1 h3)
  exact (h1 y hy v).trans (h2 y hy v).symm

end ChartData

/-! ## 3. The two charts -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- The elements of the fibre `K` of a chart point are in the fibre of the model. -/
theorem ChartTriv.mem_fib {y₀ y : a.S.A.Obj} (U : ChartTriv a y₀) (hy : y ∈ U.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (k : ↥(U.centrePt hy hys).K) : (show U.i.X.Fm 0 from (k.1 : (U.centrePt hy hys).c.F 0)) ∈ U.i.X.Fm.levelSub (U.i.D.model.fib (U.ψ y).down) 0 := by
  have h1 : (show U.i.X.Fm 0 from (k.1 : (U.centrePt hy hys).c.F 0)) ∈ U.i.D.model.fib (U.ψ y).down := by
    rw [RetractBundle.mem_fib]
    obtain ⟨η, hη⟩ := k.2
    have h2 := StrongRetr.ρ_ρ (U.centrePt hy hys).c.isRetraction (U.centrePt hy hys).mem_O η
    have hz : (U.centrePt hy hys).c.φ.model.E.toBase 1 (U.centrePt hy hys).z = (U.pt y).1 := (U.centrePt hy hys).toBase_z
    have h3 : ∀ {z z' : U.i.X.Sp 0} {ξ ξ' : U.i.X.Fm 0}, z = z' → ξ = ξ' → (U.i.D.model.R (z, ξ)).2 = ξ → (U.i.D.model.R (z', ξ')).2 = ξ' := by rintro _ _ _ _ rfl rfl h; exact h
    exact h3 hz hη h2
  exact (SetLike.ext_iff.1 (ScBanach.levelSub_zero (E := U.i.X.Fm) _) _).2 h1

variable {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

namespace CentreSetup

section Fibre

variable {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- The map `A(p₀)` of the chart. -/
theorem A_cen : S.M.A ((KSrc S.T.i.X S.𝒜 S.h).toBase 1 S.M.cen) = S.Fc.A S.T.i.X.center :=
  (congrFun S.M_A _).trans (congrArg S.Fc.A ((congrArg (fun p => S.C.fwd (inclK p)) S.M_cen).trans ((congrArg S.C.fwd (inclK_kcen S.C)).trans S.C.fwd_cen)))

/-- The map from the fibre to the forms on the fixed surface. -/
def fm : ↥(S.T.centrePt S.T.mem hx).K ≃L[ℝ] (mapBundle S.𝒜 S.h).sp 2 (le_refl 2) 0 := S.M.fibre

theorem fm_eq : S.fm = S.M.fibre := by unfold fm; rfl

/-- An element of the fibre of the chart point, as an element of the model of the fibres. -/
def val (k : ↥(S.T.centrePt S.T.mem hx).K) : S.T.i.X.Fm 0 := (k.1 : (S.T.centrePt S.T.mem hx).c.F 0)

theorem val_mem (k : ↥(S.T.centrePt S.T.mem hx).K) : S.val k ∈ S.T.i.X.Fm.levelSub (S.T.i.D.model.fib (S.T.ψ x).down) 0 := S.T.mem_fib S.T.mem hx k

/-- The map of the fibres at the centre. -/
theorem fibre_eq (k : ↥(S.T.centrePt S.T.mem hx).K) : S.fm k = S.Fc.A S.T.i.X.center (S.val k) :=
  (S.M.fibre_apply k).trans (DFunLike.congr_fun S.A_cen (S.val k))

variable {x' : a.S.A.Obj} {hx' : x' ∈ a.S.A.X.PObj.smoothSet} (S' : CentreSetup a 𝔉 bp hx')

/-- The forms `ζ`, `ζ'` correspond to each other under the isomorphism `e` of the two buildings. -/
def FRel (Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S'.T.i.X.glued S'.T.i.X.center S'.T.i.X.center_mem)) (ζ : (mapBundle S.𝒜 S.h).sp 2 (le_refl 2) 0) (ζ' : (mapBundle S'.𝒜 S'.h).sp 2 (le_refl 2) 0) : Prop :=
  FormRel S.𝒜 S'.𝒜 (ChartData.isoAt Φ₀).φ S.h S'.h (le_refl 2) 0 ζ ζ'

variable {S S'} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S'.T.i.X.glued S'.T.i.X.center S'.T.i.X.center_mem)}

theorem FRel.congr {ζ ζ₁ : (mapBundle S.𝒜 S.h).sp 2 (le_refl 2) 0} {ζ' ζ₁' : (mapBundle S'.𝒜 S'.h).sp 2 (le_refl 2) 0} (h : FRel S S' Φ₀ ζ ζ') (e : ζ₁ = ζ) (e' : ζ₁' = ζ') : FRel S S' Φ₀ ζ₁ ζ₁' := by
  subst e e'; exact h

theorem FRel.unique {ζ : (mapBundle S.𝒜 S.h).sp 2 (le_refl 2) 0} {ζ₁ ζ₂ : (mapBundle S'.𝒜 S'.h).sp 2 (le_refl 2) 0} (h1 : FRel S S' Φ₀ ζ ζ₁) (h2 : FRel S S' Φ₀ ζ ζ₂) : ζ₁ = ζ₂ :=
  ChartData.formRel_unique (ChartData.isoAt Φ₀) h1 h2

/-- **The forms of two elements of the fibres** which correspond to each other under an isomorphism `f` of the buildings over `x` and `x'`. -/
theorem fRel_of_act {f : Building.Iso (glued (S.T.ψ x).down.1 (S.T.ψ x).down.2) (glued (S'.T.ψ x').down.1 (S'.T.ψ x').down.2)}
    (h : transOf S.T.i.full S'.T.i.full (S.T.ψ x) (S'.T.ψ x') f = transOf S.T.i.full S'.T.i.full ⟨⟨S.T.i.X.center, S.T.i.X.center_mem⟩⟩ ⟨⟨S'.T.i.X.center, S'.T.i.X.center_mem⟩⟩ Φ₀)
    (k : ↥(S.T.centrePt S.T.mem hx).K) (k' : ↥(S'.T.centrePt S'.T.mem hx').K)
    (e : S'.T.i.D.fibreEquiv₀ (S'.T.ψ x').down (m := 0) (Nat.zero_le 1) ⟨S'.val k', S'.val_mem k'⟩ = f.act 0 (S.T.i.D.fibreEquiv₀ (S.T.ψ x).down (m := 0) (Nat.zero_le 1) ⟨S.val k, S.val_mem k⟩)) : FRel S S' Φ₀ (S.fm k) (S'.fm k') :=
  FRel.congr (ζ := S.Fc.A S.T.i.X.center (S.val k)) (ζ' := S'.Fc.A S'.T.i.X.center (S'.val k')) (ChartData.formRel_centre S.Fc S'.Fc S.T.i.D S'.T.i.D h (S.val_mem k) (S'.val_mem k') e) (S.fibre_eq k) (S'.fibre_eq k')

end Fibre

section Cross

variable {σ : a.S.A.Mor} {hs : a.S.A.X.src σ ∈ a.S.A.X.PObj.smoothSet} {hs' : a.S.A.X.tgt σ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hs) (S' : CentreSetup a 𝔉 bp hs')
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S'.T.i.X.glued S'.T.i.X.center S'.T.i.X.center_mem)}

/-- `μ(σ, ·)` on the fibres of the two charts. -/
def kx : ↥(S.T.centrePt S.T.mem hs).K ≃L[ℝ] ↥(S'.T.centrePt S'.T.mem hs').K := crossK a.S.A.E σ rfl rfl hs hs' (S.T.centrePt S.T.mem hs) (S'.T.centrePt S'.T.mem hs')

/-- `Tσ` on the tangent spaces of the two charts. -/
def tx : ↥(S.T.centrePt S.T.mem hs).T ≃L[ℝ] ↥(S'.T.centrePt S'.T.mem hs').T := crossT a.S.A.E σ rfl rfl hs hs' (S.T.centrePt S.T.mem hs) (S'.T.centrePt S'.T.mem hs')

/-- **`Φ₀` is the isomorphism of the morphism `σ`**, for charts centred at the source and the target. -/
def IsIsoOf (Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S'.T.i.X.glued S'.T.i.X.center S'.T.i.X.center_mem)) : Prop :=
  transOf S.T.i.full S'.T.i.full (S.T.ψ (a.S.A.X.src σ)) (S'.T.ψ (a.S.A.X.tgt σ)) (ChartTriv.morIso σ rfl rfl S.T.mem S'.T.mem) = transOf S.T.i.full S'.T.i.full ⟨⟨S.T.i.X.center, S.T.i.X.center_mem⟩⟩ ⟨⟨S'.T.i.X.center, S'.T.i.X.center_mem⟩⟩ Φ₀

theorem exists_isIsoOf : ∃ Φ₀, IsIsoOf S S' Φ₀ :=
  exists_eq_transOf (b := transOf S.T.i.full S'.T.i.full (S.T.ψ (a.S.A.X.src σ)) (S'.T.ψ (a.S.A.X.tgt σ)) (ChartTriv.morIso σ rfl rfl S.T.mem S'.T.mem)) (p := ⟨⟨S.T.i.X.center, S.T.i.X.center_mem⟩⟩) (p' := ⟨⟨S'.T.i.X.center, S'.T.i.X.center_mem⟩⟩)
    (ULift.down_injective (Subtype.ext S.centred)) (ULift.down_injective (Subtype.ext S'.centred))

variable {S S'}

/-- `μ(σ, ·)` is the action of the isomorphism of `σ`. -/
theorem act_cross (k : ↥(S.T.centrePt S.T.mem hs).K) (k' : ↥(S'.T.centrePt S'.T.mem hs').K) (hk : k' = crossK a.S.A.E σ rfl rfl hs hs' (S.T.centrePt S.T.mem hs) (S'.T.centrePt S'.T.mem hs') k) :
    S'.T.i.D.fibreEquiv₀ (S'.T.ψ (a.S.A.X.tgt σ)).down (m := 0) (Nat.zero_le 1) ⟨S'.val k', S'.val_mem k'⟩ =
      (ChartTriv.morIso σ rfl rfl S.T.mem S'.T.mem).act 0 (S.T.i.D.fibreEquiv₀ (S.T.ψ (a.S.A.X.src σ)).down (m := 0) (Nat.zero_le 1) ⟨S.val k, S.val_mem k⟩) :=
  ChartTriv.crossK_eq_morIso (T := S.T) (T' := S'.T) hs hs' k (S.val k) (S.val_mem k) rfl (S'.val k') (S'.val_mem k') (hk ▸ rfl)

theorem kx_eq : kx S S' = crossK a.S.A.E σ rfl rfl hs hs' (S.T.centrePt S.T.mem hs) (S'.T.centrePt S'.T.mem hs') := by unfold kx; rfl

/-- **The values of the forms** of `k` and `μ(σ, k)` in the coordinates of the two charts. -/
theorem formRel_cross (h : IsIsoOf S S' Φ₀) (k : ↥(S.T.centrePt S.T.mem hs).K) : FRel S S' Φ₀ (S.fm k) (S'.fm (kx S S' k)) :=
  fRel_of_act (S := S) (S' := S') (Φ₀ := Φ₀) (f := ChartTriv.morIso σ rfl rfl S.T.mem S'.T.mem) h k (kx S S' k) (act_cross k (kx S S' k) (DFunLike.congr_fun kx_eq k))

/-- **The map of the fibres of `σ`** is each isomorphism `T` of the targets with `(T ζ)(e(y)) (Te v) = g_y (ζ(y) v)`. -/
theorem fibre_cross (h : IsIsoOf S S' Φ₀) {T : (mapBundle S.𝒜 S.h).sp 2 (le_refl 2) 0 ≃L[ℝ] (mapBundle S'.𝒜 S'.h).sp 2 (le_refl 2) 0} (hT : ∀ ζ, FRel S S' Φ₀ ζ (T ζ)) (k : ↥(S.T.centrePt S.T.mem hs).K) :
    S'.fm (kx S S' k) = T (S.fm k) := (formRel_cross h k).unique (hT (S.fm k))

/-- The decorations over the source and the target of `σ`, in the two trivializations. -/
theorem transport_of_deco (e : S'.deco = ModelDeco.act bp σ rfl rfl S.deco) :
    transport bp (S'.T.pt (a.S.A.X.tgt σ)).2 S'.d.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (ChartTriv.morIso σ rfl rfl S.T.mem S'.T.mem) (transport bp (S.T.pt (a.S.A.X.src σ)).2 S.d.cls) := by
  have h1 := congrArg (ModelDeco.inTriv S'.T S'.T.mem) e
  have h2 : ModelDeco.inTriv S.T S.T.mem S.deco = transport bp (S.T.pt (a.S.A.X.src σ)).2 S.d.cls := Equiv.apply_symm_apply _ _
  have h3 : ModelDeco.inTriv S'.T S'.T.mem S'.deco = transport bp (S'.T.pt (a.S.A.X.tgt σ)).2 S'.d.cls := Equiv.apply_symm_apply _ _
  exact h3.symm.trans (h1.trans ((ModelDeco.inTriv_act (bp := bp) rfl rfl S.T S'.T S.T.mem S'.T.mem S.deco).trans (congrArg _ h2)))

/-- **The decorations of the charts** correspond to each other, if `σ_*` carries the first decoration to the second. -/
theorem sameEnds_of_deco (h : IsIsoOf S S' Φ₀) (e : S'.deco = ModelDeco.act bp σ rfl rfl S.deco) : S.SameEnds S' (ChartData.isoAt Φ₀) :=
  ChartData.ends_of_rel S.top_eq (ChartData.rel_centre h (transport_of_deco e))

theorem tx_eq : tx S S' = crossT a.S.A.E σ rfl rfl hs hs' (S.T.centrePt S.T.mem hs) (S'.T.centrePt S'.T.mem hs') := by unfold tx; rfl

/-- The derivative of `σ` in the parametrizations, applied to `q`. -/
theorem ax_apply {Ax : S.Src 0 ≃L[ℝ] S'.Src 0} (eA : Ax = S.M.readTan S'.M (tx S S')) (q : S.Src 0) : Ax q = S'.M.tan (tx S S' (S.M.tan.symm q)) :=
  (congrArg (fun A : S.Src 0 ≃L[ℝ] S'.Src 0 => A q) eA).trans (S.M.readTan_apply S'.M (tx S S') q)

/-- **The derivative of `σ`** in the parametrizations of the two charts is the derivative of the map of the transition. -/
theorem tan_cross {Ax : S.Src 0 ≃L[ℝ] S'.Src 0} (eA : Ax = S.M.readTan S'.M (tx S S')) (h : IsIsoOf S S' Φ₀) (C : Perturbation.Change S.T.i.X S'.T.i.X S'.T.i.X.center_mem Φ₀) (q : S.Src 0) : S'.Dgc (Ax q) = S.dtr S' C (S.Dgc q) := by
  have h1 := ChartTriv.crossT_eq_change (T := S.T) (T' := S'.T) hs hs' C h (S.M.tan.symm q)
  have h2 := S'.M.Dg_Di (tx S S' (S.M.tan.symm q)).2
  exact (congrArg S'.Dgc (ax_apply eA q)).trans (h2.trans h1)

/-- The derivative of `σ` takes the orientation of the first chart to that of the second chart. -/
theorem moves_cross {Ax : S.Src 0 ≃L[ℝ] S'.Src 0} (eA : Ax = S.M.readTan S'.M (tx S S')) (h : IsIsoOf S S' Φ₀) (e : S'.deco = ModelDeco.act bp σ rfl rfl S.deco) : Moves Ax S.opOr S'.opOr (FRel S S' Φ₀) :=
  (Perturbation.Change.nonempty (X := S.T.i.X) (X' := S'.T.i.X) S'.T.i.X.center_mem Φ₀).elim fun C => S.exists_glue_opOr S' C Ax (tan_cross eA h C) (sameEnds_of_deco h e)

end Cross

/-- **A morphism `φ : x → x'` carries the orientation given by `S` to the orientation given by `S'`**, if `φ_*` carries the decoration of `S` to the decoration of `S'`. In particular the orientation does not depend on the chart, the embedding, the sections, the points,
the cut-off functions and the coordinates at the punctures. -/
theorem orMor_or {x x' : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hx' : x' ∈ a.S.A.X.PObj.smoothSet} (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
    (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = x') (S : CentreSetup a 𝔉 bp hx) (S' : CentreSetup a 𝔉 bp hx') (e : S'.deco = ModelDeco.act bp φ h1 h2 S.deco) : a.S.A.E.orMor hF hsec φ h1 h2 hx hx' (S.or hd hF hsec) = S'.or hd hF hsec := by
  subst h1 h2
  refine (exists_isIsoOf S S').elim fun Φ₀ h => ?_
  exact ChartParam.orMor_moves a.S.A.E φ rfl rfl hx hx' (S.T.centrePt S.T.mem hx) (S'.T.centrePt S'.T.mem hx') hF hsec S.M S'.M (S.isCompactOperator_op hd hF) (S'.isCompactOperator_op hd hF) (Kx := kx S S') kx_eq (Ax := S.M.readTan S'.M (tx S S')) (t := tx S S') tx_eq rfl
    (φ := S.fm) S.fm_eq (φ' := S'.fm) S'.fm_eq (o := S.opOr) (o' := S'.opOr) (R := FRel S S' Φ₀) (moves_cross rfl h e) fun Γ hΓ k => fibre_cross h hΓ k

end CentreSetup

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["readTan_apply", "orMor_moves", "transOf_inj", "act_centre", "turn_center", "decoMap_L_center", "rel_centre", "ends_of_rel", "form_ext", "formRel_centre", "formRel_unique", "mem_fib", "A_cen", "fm_eq", "val_mem", "fibre_eq", "fRel_of_act", "exists_isIsoOf", "act_cross", "kx_eq", "formRel_cross", "fibre_cross", "transport_of_deco", "sameEnds_of_deco", "tx_eq", "ax_apply", "tan_cross", "moves_cross", "orMor_or", "FRel"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
