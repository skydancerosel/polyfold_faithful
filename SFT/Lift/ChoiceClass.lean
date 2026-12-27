import SFT.Lift.TotalProperties
import Polyfold.Chapter10.EquivalenceLREffective
import Polyfold.Chapter17.ModelProperties

/-!
# The polyfold class does not depend on the topologies of the transition sets

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 7.2.1, 7.4.19, 17.1.8, Theorem 17.1.26, Proposition 10.1.10. A polyfold structure on a category `C` consists of the uniformizers and of M-polyfold structures
on the transition sets. For an effective structure with the Zhou condition the polyfold class on `|C|` is given by the uniformizers alone.

* `SameGerm X Y φ ψ`: two morphisms of ep-groupoids `X`, `Y` with the same objects define the same germ of a diffeomorphism `t ∘ s⁻¹`.
* **`EpGroupoid.exists_lift`**: if `Y` has the local regularity property, every local sc-diffeomorphism `θ` with `|θ(z)| = |z|` is of the form `t ∘ α` for an sc-smooth family of morphisms `α_z : z → θ(z)`.
* **`germFunctor`**, `isEquivalence_germFunctor`: let `X` and `Y` be effective with the local regularity property, on the same M-polyfold of objects, with the same orbits. Then `φ ↦ ψ` for morphisms with the same germ is an
  equivalence of ep-groupoids, the identity on the objects.
* **`polyfoldClass_eq_of_F_eq`**: two effective polyfold structures on `C` with the Zhou condition and with the same uniformizers define the same polyfold class.
* **`LocalSystem.Choice.polyfoldClass_eq`**: the polyfold class of `∫D` does not depend on the choice of the pairs `(Ψ, d)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace Filter
open Polyfold Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc

noncomputable section

universe u

namespace SFT

section Germ

variable {Obj Mor Mor' : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor]
  [TopologicalSpace Mor'] [T2Space Mor'] [ParacompactSpace Mor']

/-! ## 1. Morphisms with a given germ -/

/-- **Local sc-diffeomorphisms which preserve the orbits come from morphisms**, if the local regularity property (Definition 7.4.19) holds: near `x` there is an sc-smooth family of morphisms `α_z : z → θ(z)`. -/
theorem _root_.Polyfold.EpGroupoid.exists_lift (Y : EpGroupoid Obj Mor') (hY : Y.IsLR) {θ θ' : Obj → Obj} {V V' : Set Obj} (hθ : Y.PObj.IsScDiffeoOn Y.PObj θ θ' V V') {x : Obj} (hx : x ∈ V)
    (hπ : ∀ z ∈ V, Y.π (θ z) = Y.π z) :
    ∃ U : Set Obj, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ∃ α : Obj → Mor', Y.PObj.IsScSmoothOn Y.PMor α U ∧ ∀ z ∈ U, Y.src (α z) = z ∧ Y.tgt (α z) = θ z := by
  obtain ⟨ψ₀, hs, ht⟩ := Y.π_eq_π_iff.1 (hπ x hx).symm
  obtain ⟨T, -⟩ := EpFunctor.exists_transportChart (F := EpFunctor.id Y) MPolyfold.isLocalScDiffeo_id hs ht
  have hWo : IsOpen (V ∩ θ ⁻¹' T.W') := hθ.isScSmoothOn.continuousOn.isOpen_inter_preimage hθ.isOpen_source T.isOpen_W'
  have hd1 : Y.PObj.IsScDiffeoOn Y.PObj θ θ' (V ∩ θ ⁻¹' T.W') (θ '' (V ∩ θ ⁻¹' T.W')) := by
    have h := hθ.restrict hWo inter_subset_left
    have e := h.image_eq
    rw [← e] at h
    exact h
  have hβ := (T.isScDiffeoOn_Q.symm.restrict hd1.isOpen_target (image_subset_iff.2 fun u hu => hu.2)).comp hd1
  obtain ⟨R, hRO, hRLR⟩ := hY x _ hWo ⟨hx, T.mem_W'⟩
  have hβR := hβ.restrict R.isOpen_U hRO
  have e := hβR.image_eq
  rw [← e] at hβR
  have hβx : (T.Qinv ∘ θ) x = x := by
    have h := T.isScDiffeoOn_Q.left_inv x T.mem_W
    rwa [T.Q_self] at h
  have hQ : ∀ z ∈ R.U, T.Q (T.Qinv (θ z)) = θ z := fun z hz => T.isScDiffeoOn_Q.right_inv _ (hRO hz).2
  have hW : ∀ z ∈ R.U, T.Qinv (θ z) ∈ T.W := fun z hz => T.isScDiffeoOn_Q.mapsTo_inv (hRO hz).2
  have hβπ : ∀ z ∈ R.U, Y.π ((T.Qinv ∘ θ) z) = Y.π z := fun z hz => by
    refine (T.π_Q (hW z hz)).symm.trans ?_
    rw [hQ z hz]
    exact hπ z (hRO hz).1
  obtain ⟨-, hβRR⟩ := Y.lemma_7_4_20 R hβR hβx hβπ
  obtain ⟨g, hg⟩ := hRLR _ _ hβRR hβπ
  have hc : ∀ z ∈ R.U, Y.src (T.ψ (R.Φ g z)) = Y.tgt (R.Γ g z) := fun z hz => by
    rw [R.tgt_Γ g z hz]
    exact T.src_ψ _ (hg z hz ▸ hW z hz)
  refine ⟨R.U, R.isOpen_U, R.mem_U, fun u hu => (hRO hu).1, fun z => Y.comp (T.ψ (R.Φ g z)) (R.Γ g z), ?_, fun z hz => ⟨?_, ?_⟩⟩
  · refine Y.isScSmoothOn_comp_of (MPolyfold.IsScSmoothOn.comp T.isScSmoothOn_ψ (R.isScDiffeoOn_Φ g).isScSmoothOn fun z hz => ?_) (R.isScSmoothOn_Γ g) hc
    exact hg z hz ▸ hW z hz
  · rw [Y.src_comp _ _ (hc z hz), R.src_Γ g z hz]
  · rw [Y.tgt_comp _ _ (hc z hz), T.tgt_ψ _ (hg z hz ▸ hW z hz), ← hg z hz]
    exact hQ z hz

variable (X : EpGroupoid Obj Mor) (Y : EpGroupoid Obj Mor')

/-- **Two morphisms with the same germ**: there are continuous families of morphisms `σ_z`, `α_z` near `x = s(φ)` with source `z` and the same targets, through `φ` and `ψ`. -/
def SameGerm (φ : Mor) (ψ : Mor') : Prop :=
  ∃ (U : Set Obj) (σ : Obj → Mor) (α : Obj → Mor'), IsOpen U ∧ X.src φ ∈ U ∧ ContinuousOn σ U ∧ ContinuousOn α U ∧ (∀ z ∈ U, X.src (σ z) = z ∧ Y.src (α z) = z ∧ X.tgt (σ z) = Y.tgt (α z)) ∧
    σ (X.src φ) = φ ∧ α (X.src φ) = ψ

variable {X Y}

theorem SameGerm.src {φ : Mor} {ψ : Mor'} (h : SameGerm X Y φ ψ) : Y.src ψ = X.src φ := by
  obtain ⟨U, σ, α, -, hx, -, -, h1, -, h3⟩ := h
  have h4 := (h1 _ hx).2.1
  rwa [h3] at h4

theorem SameGerm.tgt {φ : Mor} {ψ : Mor'} (h : SameGerm X Y φ ψ) : Y.tgt ψ = X.tgt φ := by
  obtain ⟨U, σ, α, -, hx, -, -, h1, h2, h3⟩ := h
  have h4 := (h1 _ hx).2.2
  rw [h2, h3] at h4; exact h4.symm

theorem SameGerm.symm {φ : Mor} {ψ : Mor'} (h : SameGerm X Y φ ψ) : SameGerm Y X ψ φ := by
  have hs := h.src
  obtain ⟨U, σ, α, hU, hx, h1, h2, h3, h4, h5⟩ := h
  exact ⟨U, α, σ, hU, hs ▸ hx, h2, h1, fun z hz => ⟨(h3 z hz).2.1, (h3 z hz).1, (h3 z hz).2.2.symm⟩, hs ▸ h5, hs ▸ h4⟩

/-- **The morphism `ψ` is determined by the germ** if `Y` is effective. -/
theorem SameGerm.unique (hY : Y.IsEffective) {φ : Mor} {ψ ψ' : Mor'} (h : SameGerm X Y φ ψ) (h' : SameGerm X Y φ ψ') : ψ = ψ' := by
  have hs := h.src
  obtain ⟨U, σ, α, hU, hx, hσ, hα, h1, h2, h3⟩ := h
  obtain ⟨U', σ', α', hU', hx', hσ', hα', h1', h2', h3'⟩ := h'
  obtain ⟨N, S, τ, hN, hd⟩ := X.isLocalScDiffeo_src φ
  have hV : IsOpen ((U ∩ σ ⁻¹' N) ∩ (U' ∩ σ' ⁻¹' N)) := (hσ.isOpen_inter_preimage hU hd.isOpen_source).inter (hσ'.isOpen_inter_preimage hU' hd.isOpen_source)
  set V := (U ∩ σ ⁻¹' N) ∩ (U' ∩ σ' ⁻¹' N)
  have hxV : X.src φ ∈ V := ⟨⟨hx, by rw [mem_preimage, h2]; exact hN⟩, hx', by rw [mem_preimage, h2']; exact hN⟩
  have hσσ : ∀ z ∈ V, σ z = σ' z := fun z hz => by
    rw [← hd.left_inv _ hz.1.2, ← hd.left_inv _ hz.2.2, (h1 z hz.1.1).1, (h1' z hz.2.1).1]
  have hc : ∀ z ∈ V, Y.src (Y.inv (α' z)) = Y.tgt (α z) := fun z hz => by
    rw [Y.src_inv, ← (h1 z hz.1.1).2.2, ← (h1' z hz.2.1).2.2, hσσ z hz]
  have h4 := Y.eqOn_unit_of_isEffective hY hV (k := fun z => Y.comp (Y.inv (α' z)) (α z))
    (Y.continuousOn_comp_of (Y.continuous_inv.comp_continuousOn (hα'.mono fun z hz => hz.2.1)) (hα.mono fun z hz => hz.1.1) hc)
    (fun z hz => by rw [Y.src_comp _ _ (hc z hz), (h1 z hz.1.1).2.1]) (fun z hz => by rw [Y.tgt_comp _ _ (hc z hz), Y.tgt_inv, (h1' z hz.2.1).2.1]) hxV
  have h5 := hc _ hxV
  simp only [h3, h3'] at h4 h5
  have h6 := GroupoidStr.eq_inv_of_comp_eq_unit (G := Y.toGroupoidStr) h5 (h4.trans (by rw [hs]))
  rw [← GroupoidStr.inv_inv (G := Y.toGroupoidStr) ψ, ← h6, GroupoidStr.inv_inv]

/-- **Every morphism of `X` has a morphism of `Y` with the same germ**, near which the correspondence is `α ∘ s` for an sc-smooth `α`. -/
theorem exists_sameGerm (hP : X.PObj = Y.PObj) (hY : Y.IsLR) (hπ : ∀ x y, X.π x = X.π y → Y.π x = Y.π y) (φ : Mor) :
    ∃ (N : Set Mor) (U : Set Obj) (α : Obj → Mor'), IsOpen N ∧ φ ∈ N ∧ IsOpen U ∧ MapsTo X.src N U ∧ X.PObj.IsScSmoothOn Y.PMor α U ∧ ∀ φ' ∈ N, SameGerm X Y φ' (α (X.src φ')) := by
  obtain ⟨N, S, σ, hN, hd⟩ := X.isLocalScDiffeo_src φ
  have hxS : X.src φ ∈ S := hd.mapsTo hN
  have hσx : σ (X.src φ) = φ := hd.left_inv φ hN
  have h1 : X.PObj.IsLocalScDiffeoAt X.PObj (X.tgt ∘ σ) (X.src φ) := by
    refine MPolyfold.IsLocalScDiffeoAt.comp ?_ (hd.symm.isLocalScDiffeoAt hxS)
    exact X.isLocalScDiffeo_tgt.at _
  obtain ⟨V, V', θ', hxV, hθ⟩ := h1
  have hVo : IsOpen (V ∩ S) := hθ.isOpen_source.inter hd.isOpen_target
  have hθ' := hθ.restrict hVo inter_subset_left
  have hπθ : ∀ z ∈ V ∩ S, Y.π ((X.tgt ∘ σ) z) = Y.π z := fun z hz => hπ _ _ (X.π_eq_π_iff.2 ⟨σ z, hd.right_inv z hz.2, rfl⟩).symm
  have hex : ∃ U : Set Obj, IsOpen U ∧ X.src φ ∈ U ∧ U ⊆ V ∩ S ∧ ∃ α : Obj → Mor', X.PObj.IsScSmoothOn Y.PMor α U ∧ ∀ z ∈ U, Y.src (α z) = z ∧ Y.tgt (α z) = (X.tgt ∘ σ) z := by
    rw [hP] at hθ' ⊢
    exact Y.exists_lift hY hθ' ⟨hxV, hxS⟩ hπθ
  obtain ⟨U, hUo, hxU, hUV, α, hα, h2⟩ := hex
  have hsc : Continuous X.src := X.isLocalScDiffeo_src.continuous
  refine ⟨N ∩ X.src ⁻¹' U, U, α, hd.isOpen_source.inter (hUo.preimage hsc), ⟨hN, hxU⟩, hUo, fun _ h => h.2, hα, fun φ' hφ' => ⟨U, σ, α, hUo, hφ'.2, ?_, hα.continuousOn, fun z hz => ?_, hd.left_inv φ' hφ'.1, rfl⟩⟩
  · exact hd.isScSmoothOn_inv.continuousOn.mono fun z hz => (hUV hz).2
  · exact ⟨hd.right_inv z (hUV hz).2, (h2 z hz).1, (h2 z hz).2.symm⟩

theorem SameGerm.comp {φ φ' : Mor} {ψ ψ' : Mor'} (h : SameGerm X Y φ ψ) (h' : SameGerm X Y φ' ψ') (hc : X.src φ = X.tgt φ') : SameGerm X Y (X.comp φ φ') (Y.comp ψ ψ') := by
  obtain ⟨U, σ, α, hU, hx, hσ, hα, h1, h2, h3⟩ := h
  obtain ⟨U', σ', α', hU', hx', hσ', hα', h1', h2', h3'⟩ := h'
  have hct : ContinuousOn (fun z => X.tgt (σ' z)) U' := X.isLocalScDiffeo_tgt.continuous.comp_continuousOn hσ'
  have hV := hct.isOpen_inter_preimage hU' hU
  set V := U' ∩ (fun z => X.tgt (σ' z)) ⁻¹' U
  have hs : X.src (X.comp φ φ') = X.src φ' := X.src_comp _ _ hc
  have hm : MapsTo (fun z => X.tgt (σ' z)) V U := fun z hz => hz.2
  have hc1 : ∀ z ∈ V, X.src (σ (X.tgt (σ' z))) = X.tgt (σ' z) := fun z hz => (h1 _ hz.2).1
  have hc2 : ∀ z ∈ V, Y.src (α (X.tgt (σ' z))) = Y.tgt (α' z) := fun z hz => (h1 _ hz.2).2.1.trans (h1' z hz.1).2.2
  refine ⟨V, fun z => X.comp (σ (X.tgt (σ' z))) (σ' z), fun z => Y.comp (α (X.tgt (σ' z))) (α' z), hV, ?_, ?_, ?_, fun z hz => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hs]; exact ⟨hx', by rw [mem_preimage, h2', ← hc]; exact hx⟩
  · exact X.continuousOn_comp_of (hσ.comp (hct.mono inter_subset_left) hm) (hσ'.mono inter_subset_left) hc1
  · exact Y.continuousOn_comp_of (hα.comp (hct.mono inter_subset_left) hm) (hα'.mono inter_subset_left) hc2
  · rw [X.src_comp _ _ (hc1 z hz)]; exact (h1' z hz.1).1
  · rw [Y.src_comp _ _ (hc2 z hz)]; exact (h1' z hz.1).2.1
  · rw [X.tgt_comp _ _ (hc1 z hz), Y.tgt_comp _ _ (hc2 z hz)]; exact (h1 _ hz.2).2.2
  · simp only [hs, h2', ← hc, h2]
  · simp only [hs, h2', h3', ← hc, h3]

theorem sameGerm_unit (x : Obj) : SameGerm X Y (X.unit x) (Y.unit x) :=
  ⟨univ, X.unit, Y.unit, isOpen_univ, mem_univ _, X.isScSmoothMap_unit.continuousOn, Y.isScSmoothMap_unit.continuousOn, fun z _ => ⟨X.src_unit z, Y.src_unit z, by rw [X.tgt_unit, Y.tgt_unit]⟩, by rw [X.src_unit], by rw [X.src_unit]⟩

/-! ## 2. The functor -/

section Functor

variable (hP : X.PObj = Y.PObj) (hX : X.IsLR) (hY : Y.IsLR) (hXe : X.IsEffective) (hYe : Y.IsEffective) (hπ : ∀ x y, X.π x = X.π y ↔ Y.π x = Y.π y)

include hP hY hπ in
theorem exists_germMor (φ : Mor) : ∃ ψ, SameGerm X Y φ ψ := by
  obtain ⟨N, U, α, -, hφ, -, -, -, h⟩ := exists_sameGerm hP hY (fun x y => (hπ x y).1) φ
  exact ⟨_, h φ hφ⟩

/-- The morphism of `Y` with the germ of `φ`. -/
def germMor (φ : Mor) : Mor' := (exists_germMor hP hY hπ φ).choose

theorem sameGerm_germMor (φ : Mor) : SameGerm X Y φ (germMor hP hY hπ φ) := (exists_germMor hP hY hπ φ).choose_spec

/-- **The functor from `X` to `Y` which is the identity on the objects and preserves the germs of the morphisms.** -/
def germFunctor : EpFunctor X Y where
  obj := id
  mor := germMor hP hY hπ
  src_mor φ := (sameGerm_germMor hP hY hπ φ).src
  tgt_mor φ := (sameGerm_germMor hP hY hπ φ).tgt
  mor_comp φ φ' h := (sameGerm_germMor hP hY hπ _).unique hYe ((sameGerm_germMor hP hY hπ φ).comp (sameGerm_germMor hP hY hπ φ') h)
  mor_unit x := (sameGerm_germMor hP hY hπ _).unique hYe (sameGerm_unit x)
  isScSmoothMap_obj := by rw [hP]; exact MPolyfold.isLocalScDiffeo_id.isScSmoothMap
  isScSmoothMap_mor := by
    refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun φ _ => ?_
    obtain ⟨N, U, α, hN, hφ, hU, hm, hα, h⟩ := exists_sameGerm hP hY (fun x y => (hπ x y).1) φ
    refine ⟨N, hN, hφ, subset_univ _, ?_⟩
    refine (MPolyfold.IsScSmoothOn.comp hα (X.isLocalScDiffeo_src.isScSmoothMap.mono hN (subset_univ _)) hm).congr fun φ' hφ' => ?_
    exact ((sameGerm_germMor hP hY hπ φ').unique hYe (h φ' hφ')).symm

include hX hXe in
/-- **It is an equivalence of ep-groupoids** (Definition 10.1.1). -/
theorem isEquivalence_germFunctor : (germFunctor hP hY hYe hπ).IsEquivalence where
  full := (GroupoidFunctor.full_iff _).2 fun x x' ψ hs ht => by
    obtain ⟨φ, hφ⟩ := exists_germMor (X := Y) (Y := X) hP.symm hX (fun x y => (hπ x y).symm) ψ
    refine ⟨φ, hφ.src.trans hs, hφ.tgt.trans ht, ?_⟩
    exact (sameGerm_germMor hP hY hπ φ).unique hYe hφ.symm
  faithful := (GroupoidFunctor.faithful_iff _).2 fun φ φ' _ _ h => by
    have h1 := (sameGerm_germMor hP hY hπ φ).symm
    have h2 := (sameGerm_germMor hP hY hπ φ').symm
    exact h1.unique hXe ((show germMor hP hY hπ φ = germMor hP hY hπ φ' from h) ▸ h2)
  isHomeomorph_orbitMap := by
    refine ⟨EpFunctor.continuous_orbitMap _, fun W hW => ?_, ⟨fun z z' h => ?_, fun z => ?_⟩⟩
    · refine Y.proposition_7_1_8_isOpenQuotientMap.isQuotientMap.isOpen_preimage.1 ?_
      have e : Y.π ⁻¹' ((germFunctor hP hY hYe hπ).orbitMap '' W) = X.π ⁻¹' W := by
        ext x
        constructor
        · rintro ⟨z, hz, h⟩
          obtain ⟨y, rfl⟩ := X.surjective_π z
          have h1 : X.π y = X.π x := (hπ y x).2 h
          rw [mem_preimage, ← h1]; exact hz
        · intro hx; exact ⟨X.π x, hx, rfl⟩
      rw [e]
      exact hW.preimage X.proposition_7_1_8_isOpenQuotientMap.continuous
    · obtain ⟨x, rfl⟩ := X.surjective_π z
      obtain ⟨y, rfl⟩ := X.surjective_π z'
      exact (hπ x y).2 h
    · obtain ⟨x, rfl⟩ := Y.surjective_π z
      exact ⟨X.π x, rfl⟩
  isLocalScDiffeo_obj := by rw [hP]; exact MPolyfold.isLocalScDiffeo_id

end Functor

end Germ

/-! ## 3. The polyfold class -/

section Class

variable {C : GCT.{u}}

/-- **The polyfold class is given by the uniformizers**: two effective polyfold structures with the Zhou condition and with the same uniformizers define the same polyfold class on `|C|`. -/
theorem polyfoldClass_eq_of_F_eq (S S' : C.PolyfoldConstruction) (hF : S.F = S'.F) (hZ : S.IsZhou) (hZ' : S'.IsZhou) (hE : S.IsEffective) (hE' : S'.IsEffective) : S.polyfoldClass hZ = S'.polyfoldClass hZ' := by
  obtain ⟨c, -⟩ := id hZ
  let c' : S'.CoveringFamily := ⟨c.ι, fun i => ⟨(c.Ψ i).1, hF ▸ (c.Ψ i).2⟩, c.cover⟩
  refine (S.polyfoldClass_eq hZ c).symm.trans (Eq.trans ?_ (S'.polyfoldClass_eq hZ' c'))
  have hπ : ∀ x y : S.ModelObj c.Ψ, (S.modelEP c.Ψ).X.π x = (S.modelEP c.Ψ).X.π y ↔ (S'.modelEP c'.Ψ).X.π x = (S'.modelEP c'.Ψ).X.π y := fun x y =>
    (S.modelOrbitHomeomorph c).injective.eq_iff.symm.trans (S'.modelOrbitHomeomorph c').injective.eq_iff
  have hX := (S.modelEP c.Ψ).X.proposition_7_4_22_of_isZhou (hZ.model c)
  have hY := (S'.modelEP c'.Ψ).X.proposition_7_4_22_of_isZhou (hZ'.model c')
  let G : EpFunctor (S.modelEP c.Ψ).X (S'.modelEP c'.Ψ).X := germFunctor (X := (S.modelEP c.Ψ).X) (Y := (S'.modelEP c'.Ψ).X) rfl hY (hE'.model c') hπ
  have hG : G.IsEquivalence := isEquivalence_germFunctor (X := (S.modelEP c.Ψ).X) (Y := (S'.modelEP c'.Ψ).X) rfl hX hY (hE.model c) (hE'.model c') hπ
  refine Quotient.sound ⟨localizationFunctor.map (X := S.modelEP c.Ψ) (Y := S'.modelEP c'.Ψ) G, ((theorem_10_3_10 (Diagram.ofFunctor G)).1).2 hG, funext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := (S.modelEP c.Ψ).X.surjective_π z
  have h := (Diagram.ofFunctor (X := S.modelEP c.Ψ) (Y := S'.modelEP c'.Ψ) G).orbitMap_orbitMap_F ((S.modelEP c.Ψ).X.π x)
  change (Diagram.ofFunctor (X := S.modelEP c.Ψ) (Y := S'.modelEP c'.Ψ) G).orbitMap ((EpFunctor.id (S.modelEP c.Ψ).X).orbitMap ((S.modelEP c.Ψ).X.π x)) = G.orbitMap ((S.modelEP c.Ψ).X.π x) at h
  rw [EpFunctor.orbitMap_id] at h
  exact (congrArg (S'.modelOrbitHomeomorph c') h).symm

end Class

namespace LocalSystem

variable {C : GCT.{u}} {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} {L : LocalSystem S D} {hcov : S.HasCoveringUniformizers}

/-- **The polyfold class of `∫D` does not depend on the choice of the pairs `(Ψ, d)`**, if the polyfold structure of `C` is effective and satisfies the Zhou condition. -/
theorem Choice.polyfoldClass_eq (c c' : L.Choice hcov) (hZ : S.IsZhou) (hE : S.IsEffective) : c.polyfold.polyfoldClass (c.isZhou hZ) = c'.polyfold.polyfoldClass (c'.isZhou hZ) :=
  polyfoldClass_eq_of_F_eq c.polyfold c'.polyfold rfl (c.isZhou hZ) (c'.isZhou hZ) (c.isEffective hE) (c'.isEffective hE)

/-- The case of `totalPolyfold`. -/
theorem Choice.polyfoldClass_eq_total (c : L.Choice hcov) (hZ : S.IsZhou) (hE : S.IsEffective) : c.polyfold.polyfoldClass (c.isZhou hZ) = (L.totalPolyfold hcov).polyfoldClass (L.totalPolyfold_isZhou hcov hZ) :=
  c.polyfoldClass_eq (L.defaultChoice hcov) hZ hE

end LocalSystem

end SFT
