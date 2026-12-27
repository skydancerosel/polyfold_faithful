import SFT.Perturbation.EndBlindIndependent
import Polyfold.Chapter15.ParamOntoTransport

/-!
# End-blind multisections along morphisms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1; HWZ, *Polyfold and Fredholm Theory*, Definitions 10.1.1, 13.2.1 and 13.2.10.

* `BlindSet`, `ChartTriv.isBlind_iff`: the condition of an end-blind section as a condition on its image in the chart.
* `ChartTriv.recentre`: a trivialization near `x` as a trivialization near another point of its domain.
* **`ChartTriv.along`**: for a morphism `φ : x → y` a trivialization near `x` gives one near `y`, with the same chart; the image of `w` in the chart is that of `φ⁻¹ w`.
* `ChartTriv.IsBlind.along`, `BlindNear.transSec`: the section carried along `φ` is end-blind if the section is.
* **`ebClass_mem_of_mor`**: for a functor `Λ`, if `Λ` is in the class `ebClass a` at `s(φ)`, then also at `t(φ)`.
* `natTerm_eqOn_transSec`: the translates of a section by the isotropy group are, locally, sections carried along morphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor

/-! ## 1. Translates -/

namespace Polyfold.SBLocalization

universe u

variable {A : SEP.{u}}

/-- **The translate `y ↦ μ(Γ(k, k⁻¹ ∗ y), s(k⁻¹ ∗ y))` is near `z` the section carried along the morphism `Γ(k, k⁻¹ ∗ z) : k⁻¹ ∗ z → z`.** -/
theorem natTerm_eqOn_transSec {x : A.Obj} (R : A.X.NaturalRep x) {s : A.Obj → A.W} (hs : IsSection A.P s) (k : A.X.Isotropy x) {z : A.Obj} (hz : z ∈ R.U) :
    ∃ N : Set A.Obj, IsOpen N ∧ z ∈ N ∧ EqOn (EpStrongBundle.natTerm A.E R hs k) (transSec (R.Γ k (R.Φ k⁻¹ z)) s) N := by
  set φ := R.Γ k (R.Φ k⁻¹ z) with hφ
  have hc : ContinuousOn (fun y => R.Γ k (R.Φ k⁻¹ y)) R.U := (R.isScSmoothOn_Γ k).continuousOn.comp (R.isScDiffeoOn_Φ k⁻¹).isScSmoothOn.continuousOn (R.mapsTo_Φ k⁻¹)
  have hO := hc.isOpen_inter_preimage R.isOpen_U (A.X.sheetAt φ).isScDiffeoOn_tgt.isOpen_source
  refine ⟨_, hO, ⟨hz, A.X.mem_sheetAt φ⟩, fun y hy => ?_⟩
  have h1 : A.X.tgt (R.Γ k (R.Φ k⁻¹ y)) = y := by rw [R.tgt_Γ _ _ (R.mapsTo_Φ k⁻¹ hy.1), R.Φ_Φ_inv k hy.1]
  have h2 : (A.X.sheetAt φ).tgtInv y = R.Γ k (R.Φ k⁻¹ y) := by
    conv_lhs => rw [← h1]
    exact (A.X.sheetAt φ).isScDiffeoOn_tgt.left_inv _ hy.2
  have h3 : (A.X.sheetAt φ).srcInv (A.X.src (R.Γ k (R.Φ k⁻¹ y))) = R.Γ k (R.Φ k⁻¹ y) := (A.X.sheetAt φ).isScDiffeoOn_src.left_inv _ hy.2
  rw [EpStrongBundle.natTerm_of_mem R hs k hy.1]
  have h4 : transSec φ s y = A.E.sectionAct (A.X.sheetAt φ).srcInv (s (A.X.src (R.Γ k (R.Φ k⁻¹ y)))) := by
    change A.E.sectionAct (A.X.sheetAt φ).srcInv (s (A.X.src ((A.X.sheetAt φ).tgtInv y))) = _
    rw [h2]
  have h5 : (A.X.sheetAt φ).srcInv (A.P (s (A.X.src (R.Γ k (R.Φ k⁻¹ y))))) = R.Γ k (R.Φ k⁻¹ y) := (congrArg _ (hs _)).trans h3
  have h6 : A.P (s (A.X.src (R.Γ k (R.Φ k⁻¹ y)))) = A.X.src ((A.X.sheetAt φ).srcInv (A.P (s (A.X.src (R.Γ k (R.Φ k⁻¹ y)))))) := by rw [h5]; exact hs _
  rw [h4, A.E.sectionAct_of_eq _ h6]
  exact A.E.μ_congr (Prod.ext h5.symm rfl)

/-- `φ⁻¹` maps the carried section back: `Φ̂(transSec φ s y) = s(ϕ y)`. -/
theorem morIso_Φ_transSec {φ : A.Mor} {s : A.Obj → A.W} (hs : IsSection A.P s) {y : A.Obj} (hy : y ∈ (A.X.sheetAt φ).tgtSet) :
    (A.E.morIso φ).Φ (transSec φ s y) = s ((A.E.morIso φ).ϕ y) := by
  refine (A.E.morIso φ).zero.right_inv _ ?_
  change A.P (s ((A.E.morIso φ).ϕ y)) ∈ (A.X.sheetAt φ).srcSet
  rw [hs]
  exact (A.E.morIso φ).base.mapsTo hy

/-- **The isomorphism of a morphism as a local isomorphism of strong bundles.** -/
theorem isLocalIso₂_morIso (φ : A.Mor) : A.B.IsLocalIso₂ A.B (A.E.morIso φ).ϕ (A.E.morIso φ).g (A.E.morIso φ).Φ (A.E.morIso φ).Ψ (A.X.sheetAt φ).tgtSet (A.X.sheetAt φ).srcSet := by
  have h := A.E.isLocalIso₂_lrAct (EpStrongBundle.isScSmoothOn_morInvSec φ) (fun y hy => EpStrongBundle.src_morInvSec φ hy) (fun y _ => A.X.tgt_inv _) (EpStrongBundle.isScDiffeoOn_morBase (X := A.X) φ)
  refine h.congr (fun w hw => ?_) fun w hw => ?_
  · have h1 : A.P w = A.X.src (EpStrongBundle.morInvSec A.X φ (A.P w)) := (EpStrongBundle.src_morInvSec φ hw).symm
    exact (A.E.sectionAct_of_eq _ h1).trans (EpStrongBundle.lrAct_eq h1).symm
  · have h1 : A.P w = A.X.src ((A.X.sheetAt φ).srcInv (A.P w)) := ((A.X.sheetAt φ).isScDiffeoOn_src.right_inv _ hw).symm
    have h2 : A.X.inv (EpStrongBundle.morInvSec A.X φ (A.X.tgt ((A.X.sheetAt φ).srcInv (A.P w)))) = (A.X.sheetAt φ).srcInv (A.P w) := by
      rw [EpStrongBundle.morInvSec, A.X.inv_inv, (A.X.sheetAt φ).isScDiffeoOn_tgt.left_inv _ ((A.X.sheetAt φ).isScDiffeoOn_src.mapsTo_inv hw)]
    refine (A.E.sectionAct_of_eq _ h1).trans ?_
    change _ = A.E.lrAct (A.X.inv (EpStrongBundle.morInvSec A.X φ (A.X.tgt ((A.X.sheetAt φ).srcInv (A.P w))))) w
    rw [h2, EpStrongBundle.lrAct_eq h1]

end Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-! ## 2. The condition as a condition on a set of vectors in the chart -/

/-- **The condition of an end-blind section for a set `P` of vectors of the bundle over a chart.** -/
def BlindSet {X : ChartData δ} (D : X.FormData) (d : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ) (L : ℝ) (p₀ : X.Sp 0) (P : Set D.Total) : Prop :=
  (∀ k ∈ P, VanishesOn (discPart d X.freePts (L - 1)) (D.toForms (D.proj k) ⟨k, rfl⟩)) ∧
  (∀ k ∈ P, ∀ k' ∈ P, AgreesToDepth d L (D.proj k).down (D.proj k').down → SameForm (D.toForms (D.proj k) ⟨k, rfl⟩) (D.toForms (D.proj k') ⟨k', rfl⟩)) ∧
  ∃ W : Set X.Srf.S, IsOpen W ∧ openNodes p₀ ⊆ W ∧ ∀ k ∈ P, VanishesOn W (D.toForms (D.proj k) ⟨k, rfl⟩)

theorem BlindSet.mono {X : ChartData δ} {D : X.FormData} {d : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ} {L : ℝ} {p₀ : X.Sp 0} {P P' : Set D.Total} (h : BlindSet D d L p₀ P) (hP : P' ⊆ P) :
    BlindSet D d L p₀ P' :=
  ⟨fun k hk => h.1 k (hP hk), fun k hk k' hk' => h.2.1 k (hP hk) k' (hP hk'), let ⟨W, h1, h2, h3⟩ := h.2.2; ⟨W, h1, h2, fun k hk => h3 k (hP hk)⟩⟩

namespace ChartTriv

theorem isBlind_iff {x : a.S.A.Obj} (T : ChartTriv a x) {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L : ℝ} {V : Set a.S.A.Obj} (hV : V ⊆ T.V) {s : a.S.A.Obj → a.S.A.W} (hs : ∀ y ∈ V, a.S.A.P (s y) = y) :
    T.IsBlind d L V s ↔ BlindSet T.i.D.toFormData d L (T.pt x).1 ((fun y => T.Φ (s y)) '' V) := by
  have key : ∀ y ∈ V, ∀ w : a.S.A.P ⁻¹' {y}, w.1 = s y → ∃ h : T.i.D.proj (T.Φ (s y)) = T.ψ y, T.form y w = T.i.D.toForms (T.ψ y) ⟨T.Φ (s y), h⟩ := fun y hy w hw => by
    have h1 : T.i.D.proj (T.Φ (s y)) = T.ψ y := (T.iso.covers (by rw [hs y hy]; exact hV hy)).trans (congrArg T.ψ (hs y hy))
    have h2 : T.i.D.proj (T.Φ w.1) = T.ψ y := by rw [hw]; exact h1
    exact ⟨h1, (T.form_apply (hV hy) w h2).trans (congrArg _ (Subtype.ext (congrArg T.Φ hw)))⟩
  have t1 : ∀ (q : T.i.X.Space) (k : T.i.D.Total) (h : T.i.D.proj k = q) (S : Set T.i.X.Srf.S), VanishesOn S (T.i.D.toForms (T.i.D.proj k) ⟨k, rfl⟩) ↔ VanishesOn S (T.i.D.toForms q ⟨k, h⟩) := by
    rintro _ k rfl S; exact Iff.rfl
  have t2 : ∀ (q q' : T.i.X.Space) (k k' : T.i.D.Total) (h : T.i.D.proj k = q) (h' : T.i.D.proj k' = q'),
      ((AgreesToDepth d L (T.i.D.proj k).down (T.i.D.proj k').down → SameForm (T.i.D.toForms (T.i.D.proj k) ⟨k, rfl⟩) (T.i.D.toForms (T.i.D.proj k') ⟨k', rfl⟩)) ↔
        (AgreesToDepth d L q.down q'.down → SameForm (T.i.D.toForms q ⟨k, h⟩) (T.i.D.toForms q' ⟨k', h'⟩))) := by
    rintro _ _ k k' rfl rfl; exact Iff.rfl
  constructor
  · rintro ⟨h1, h2, W, h3, h4, h5⟩
    refine ⟨?_, ?_, W, h3, h4, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, he⟩ := key y hy ⟨s y, hs y hy⟩ rfl
      exact (t1 _ _ e _).2 (he ▸ h1 y hy _ rfl)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      obtain ⟨e, he⟩ := key y hy ⟨s y, hs y hy⟩ rfl
      obtain ⟨e', he'⟩ := key y' hy' ⟨s y', hs y' hy'⟩ rfl
      exact (t2 _ _ _ _ e e').2 fun ha => he ▸ he' ▸ h2 y hy y' hy' ha _ _ rfl rfl
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, he⟩ := key y hy ⟨s y, hs y hy⟩ rfl
      exact (t1 _ _ e _).2 (he ▸ h5 y hy _ rfl)
  · rintro ⟨h1, h2, W, h3, h4, h5⟩
    refine ⟨fun y hy w hw => ?_, fun y hy y' hy' ha w w' hw hw' => ?_, W, h3, h4, fun y hy w hw => ?_⟩
    · obtain ⟨e, he⟩ := key y hy w hw
      rw [he]; exact (t1 _ _ e _).1 (h1 _ ⟨y, hy, rfl⟩)
    · obtain ⟨e, he⟩ := key y hy w hw
      obtain ⟨e', he'⟩ := key y' hy' w' hw'
      rw [he, he']; exact (t2 _ _ _ _ e e').1 (h2 _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩) ha
    · obtain ⟨e, he⟩ := key y hy w hw
      rw [he]; exact (t1 _ _ e _).1 (h5 _ ⟨y, hy, rfl⟩)

/-! ## 3. Trivializations at other points -/

/-- **The trivialization near another point of its domain.** -/
def recentre {x z : a.S.A.Obj} (T : ChartTriv a x) (hz : z ∈ T.V) : ChartTriv a z := { T with mem := hz }

/-- **The trivialization near `t(φ)`** given by a trivialization near `s(φ)`. -/
def along (φ : a.S.A.Mor) (T : ChartTriv a (a.S.A.X.src φ)) : ChartTriv a (a.S.A.X.tgt φ) where
  i := T.i
  ψ := T.ψ ∘ (a.S.A.E.morIso φ).ϕ
  ψinv := (a.S.A.E.morIso φ).g ∘ T.ψinv
  Φ := T.Φ ∘ (a.S.A.E.morIso φ).Φ
  Φinv := (a.S.A.E.morIso φ).Ψ ∘ T.Φinv
  V := (a.S.A.X.sheetAt φ).tgtSet ∩ (a.S.A.E.morIso φ).ϕ ⁻¹' (T.V ∩ (a.S.A.X.sheetAt φ).srcSet)
  V' := T.V' ∩ T.ψinv ⁻¹' (T.V ∩ (a.S.A.X.sheetAt φ).srcSet)
  iso := by
    have hO : IsOpen (T.V ∩ (a.S.A.X.sheetAt φ).srcSet) := T.iso.base.isOpen_source.inter (a.S.A.E.morIso φ).isOpen_U'
    exact (T.iso.restrict hO inter_subset_left).comp ((isLocalIso₂_morIso φ).restrict_target hO inter_subset_right)
  mem := ⟨a.S.A.X.tgt_mem_sheetAt φ, by
    rw [mem_preimage, EpStrongBundle.morIso_ϕ_tgt]
    exact ⟨T.mem, a.S.A.X.src_mem_sheetAt φ⟩⟩
  orbit w hw := by
    have h1 : a.S.A.P ((a.S.A.E.morIso φ).Φ w) = (a.S.A.E.morIso φ).ϕ (a.S.A.P w) := (a.S.A.E.morIso φ).covers w hw.1
    have h2 := T.orbit ((a.S.A.E.morIso φ).Φ w) (by rw [h1]; exact hw.2.1)
    refine Eq.trans (congrArg a.S.Γ ?_) h2
    have h3 : a.S.A.P w = a.S.A.X.src (EpStrongBundle.morInvSec a.S.A.X φ (a.S.A.P w)) := (EpStrongBundle.src_morInvSec φ hw.1).symm
    rw [EpStrongBundle.morIso_Φ, a.S.A.E.sectionAct_of_eq _ h3, ← EpStrongBundle.lrAct_eq h3]
    exact (EpStrongBundle.π_lrAct h3).symm

theorem along_ψ_tgt (φ : a.S.A.Mor) (T : ChartTriv a (a.S.A.X.src φ)) : (T.along φ).ψ (a.S.A.X.tgt φ) = T.ψ (a.S.A.X.src φ) := congrArg T.ψ (a.S.A.E.morIso_ϕ_tgt φ)

/-- The image of the carried section in the chart is the image of the section. -/
theorem along_Φ_transSec (φ : a.S.A.Mor) (T : ChartTriv a (a.S.A.X.src φ)) {s : a.S.A.Obj → a.S.A.W} (hs : IsSection a.S.A.P s) {y : a.S.A.Obj} (hy : y ∈ (T.along φ).V) :
    (T.along φ).Φ (transSec φ s y) = T.Φ (s ((a.S.A.E.morIso φ).ϕ y)) := congrArg T.Φ (morIso_Φ_transSec hs hy.1)

/-- **The carried section is end-blind.** -/
theorem IsBlind.along {φ : a.S.A.Mor} {T : ChartTriv a (a.S.A.X.src φ)} {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L : ℝ} {V : Set a.S.A.Obj} {s : a.S.A.Obj → a.S.A.W}
    (h : T.IsBlind d L V s) (hs : IsSection a.S.A.P s) (hV : V ⊆ T.V) :
    (T.along φ).IsBlind d L ((T.along φ).V ∩ (a.S.A.E.morIso φ).ϕ ⁻¹' V) (transSec φ s) := by
  have h1 := (T.isBlind_iff hV fun y _ => hs y).1 h
  refine ((T.along φ).isBlind_iff inter_subset_left fun y hy => P_transSec (O := (a.S.A.X.sheetAt φ).srcSet) (fun y _ => hs y) subset_rfl ⟨hy.1.1, hy.1.2.2⟩).2 ?_
  have h2 : (T.along φ).pt (a.S.A.X.tgt φ) = T.pt (a.S.A.X.src φ) := congrArg ULift.down (T.along_ψ_tgt φ)
  rw [h2]
  refine h1.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, hy.2, (T.along_Φ_transSec φ hs hy.1).symm⟩

/-- **The carried section in any trivialization near `t(φ)`.** -/
theorem exists_isBlind_transSec {φ : a.S.A.Mor} {T : ChartTriv a (a.S.A.X.src φ)} {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd : T.i.X.IsDiscs d) {L : ℝ} {V : Set a.S.A.Obj}
    (hV : IsOpen V) (hx : a.S.A.X.src φ ∈ V) (hVT : V ⊆ T.V) {s : a.S.A.Obj → a.S.A.W} (h : T.IsBlind d L V s) (hs : IsSection a.S.A.P s) (T' : ChartTriv a (a.S.A.X.tgt φ))
    {d' : T'.i.X.Srf.S → OpenPartialHomeomorph T'.i.X.Srf.S ℂ} (hd' : T'.i.X.IsDiscs d') : ∃ (L' : ℝ) (N : Set a.S.A.Obj), IsOpen N ∧ a.S.A.X.tgt φ ∈ N ∧ N ⊆ T'.V ∧ T'.IsBlind d' L' N (transSec φ s) := by
  have hm : a.S.A.X.tgt φ ∈ (T.along φ).V ∩ (a.S.A.E.morIso φ).ϕ ⁻¹' V := ⟨(T.along φ).mem, by rw [mem_preimage, EpStrongBundle.morIso_ϕ_tgt]; exact hx⟩
  have hO : IsOpen ((T.along φ).V ∩ (a.S.A.E.morIso φ).ϕ ⁻¹' V) :=
    ((a.S.A.E.morIso φ).base.isScSmoothOn.continuousOn.mono inter_subset_left).isOpen_inter_preimage (T.along φ).iso.base.isOpen_source hV
  obtain ⟨L', N, h1, h2, h3, h4⟩ := (exists_isBlind T' (T.along φ) hd' hd L).1 _ _ hm (h.along hs hVT)
  exact ⟨L', _, hO.inter h1, ⟨hm, h2⟩, inter_subset_right.trans h3, h4⟩

end ChartTriv

/-! ## 4. The class along morphisms -/

variable (a) in
/-- **The condition of the class for one section**: in all trivializations the section is end-blind near `x`. -/
def BlindNear (x : a.S.A.Obj) (s : a.S.A.Obj → a.S.A.W) : Prop :=
  ∀ (T : ChartTriv a x) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ), T.i.X.IsDiscs d → ∃ (L : ℝ) (N : Set a.S.A.Obj), IsOpen N ∧ x ∈ N ∧ N ⊆ T.V ∧ T.IsBlind d L N s

theorem BlindNear.of_isBlind {x : a.S.A.Obj} (T : ChartTriv a x) {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd : T.i.X.IsDiscs d) {L : ℝ} {V : Set a.S.A.Obj} (hV : IsOpen V) (hx : x ∈ V)
    {s : a.S.A.Obj → a.S.A.W} (h : T.IsBlind d L V s) : BlindNear a x s := fun T' _ hd' =>
  let ⟨L', N, h1, h2, h3, h4⟩ := (ChartTriv.exists_isBlind T' T hd' hd L).1 _ _ hx h
  ⟨L', _, hV.inter h1, ⟨hx, h2⟩, inter_subset_right.trans h3, h4⟩

theorem BlindNear.congr {x : a.S.A.Obj} {s s' : a.S.A.Obj → a.S.A.W} (h : BlindNear a x s) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N) (he : EqOn s' s N) : BlindNear a x s' := fun T d hd =>
  let ⟨L, N', h1, h2, h3, h4⟩ := h T d hd
  ⟨L, _, hN.inter h1, ⟨hx, h2⟩, inter_subset_right.trans h3, (h4.mono le_rfl inter_subset_right).congr (he.mono inter_subset_left)⟩

theorem BlindNear.transSec {φ : a.S.A.Mor} {s : a.S.A.Obj → a.S.A.W} (h : BlindNear a (a.S.A.X.src φ) s) (hs : IsSection a.S.A.P s) : BlindNear a (a.S.A.X.tgt φ) (transSec φ s) := fun T' _ hd' => by
  obtain ⟨T⟩ := ChartTriv.nonempty a (a.S.A.X.src φ)
  obtain ⟨L, N, h1, h2, h3, h4⟩ := h T _ T.i.X.isDiscs_chart
  exact ChartTriv.exists_isBlind_transSec T.i.X.isDiscs_chart h1 h2 h3 h4 hs T' hd'

/-- **A multisection with a local section structure of end-blind sections is in the class.** -/
theorem ebClass_mem_of_rep {x : a.S.A.Obj} {Λ : a.S.A.W → ℚ≥0} {O : Set a.S.A.Obj} (hO : IsOpen O) (hx : x ∈ O) {k : ℕ} {s : Fin k → a.S.A.Obj → a.S.A.W} {σ : Fin k → ℚ≥0}
    (hr : IsLocalRepOn a.S.A Λ O s σ) (hs : ∀ j, BlindNear a x (s j)) : (ebClass a).mem Λ x := by
  obtain ⟨T⟩ := ChartTriv.nonempty a x
  have hd := T.i.X.isDiscs_chart
  choose L N h1 h2 h3 h4 using fun j => hs j T _ hd
  have hN : IsOpen (O ∩ T.V ∩ ⋂ j, N j) := (hO.inter T.iso.base.isOpen_source).inter (isOpen_iInter_of_finite h1)
  refine (ebClass_mem_iff T hd).2 ⟨∑ j, |L j|, _, k, s, σ, hN, ⟨⟨hx, T.mem⟩, mem_iInter.2 h2⟩, inter_subset_left.trans inter_subset_right, hr.mono hN (inter_subset_left.trans inter_subset_left), fun j => ?_⟩
  exact (h4 j).mono ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |L j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))) (inter_subset_right.trans (iInter_subset _ j))

/-- **The class is invariant**: for a functor `Λ` and a morphism `φ`, if `Λ` is in the class at `s(φ)`, then also at `t(φ)`. -/
theorem ebClass_mem_of_mor {Λ : a.S.A.W → ℚ≥0} (hΛ : IsWFunctor a.S.A Λ) (φ : a.S.A.Mor) (h : (ebClass a).mem Λ (a.S.A.X.src φ)) : (ebClass a).mem Λ (a.S.A.X.tgt φ) := by
  obtain ⟨T⟩ := ChartTriv.nonempty a (a.S.A.X.src φ)
  obtain ⟨L, V, k, s, σ, h1, h2, h3, h4, h5⟩ := (ebClass_mem_iff T T.i.X.isDiscs_chart).1 h
  have h4' := h4.extendZero
  have hs : ∀ i, IsSection a.S.A.P (extendZero V (s i)) := fun i => isSection_extendZero _ _
  have hO : IsOpen (V ∩ (a.S.A.X.sheetAt φ).srcSet) := h1.inter (a.S.A.E.morIso φ).isOpen_U'
  have h6 := isLocalRepOn_transSec hΛ (φ := φ) hO inter_subset_right (h4'.mono hO inter_subset_left)
  refine ebClass_mem_of_rep (isOpen_transSet φ hO) ⟨a.S.A.X.tgt_mem_sheetAt φ, ?_⟩ h6 fun j => ?_
  · rw [mem_preimage, EpStrongBundle.morIso_ϕ_tgt]
    exact ⟨h2, a.S.A.X.src_mem_sheetAt φ⟩
  · exact (BlindNear.of_isBlind T T.i.X.isDiscs_chart h1 h2 ((h5 j).congr fun y hy => (extendZero_eqOn (h4.2.1 j).1 hy).symm)).transSec (hs j)

end SFT
