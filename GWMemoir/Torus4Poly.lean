import GWMemoir.Torus4Base

/-!
# The polyfold structure on the smooth part of `Z_{0,4}(T^{2n})` in class `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, core-smoothness (pp. 27–28),
Theorem 3.13 (p. 70), Theorem 3.22 and Theorem 1.6, for the four-point family of
`GWMemoir.Torus4Base` (`O = Λ₀ × E₀ / Λ'`, `Ψ(κ, [ξ]) = (S(κ), π ∘ ξ)`).  Read against the 2021
book, Theorem 19.2.2 and Propositions 19.4.2 and 19.4.7.

An isomorphism of two maps `π ∘ ξ` is the identity of `S²` between equal domains `S(κ)`
(`torus4StableMap_iso_apply`), so the core maps are the identity, core-smoothness is the openness
of the domain of a germ, and every transition is determined by its source.

## What is formalized

* `torus4CS` (core-smoothness on `V × S²`), `torus4CS_iff`, **`torus4U_csClosed`**,
  **`torus4U_theorem_3_13`**, **`torus4U_pointFinite`**.
* **`torus4U_theorem_3_22`**, **`torus4U_theorem_1_6_sc`** (`Λ₀ × E₀ / Λ'` is separable), the
  faithfulness of the actions, and **`memoir_polyfold_structure_torus4_smooth`**, with no named
  proposition.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### 1. Core-smoothness, Theorem 3.13 and point-finiteness -/

section Core

variable {Λ₀ : TopologicalSpace.Opens ℂ} {hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1}
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} {d : ℝ}

local notation "𝒞" => torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d
local notation "𝒰" => torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d

theorem torus4_domEq {α : StableMap (torusOmega L J₀ hsq hskew) 4 3 d}
    (h : α ∈ torus4Ob Λ₀ hΛ L hsq hskew A δ h0 hmono d) : α.dom.S = S2 := by
  obtain ⟨p, rfl⟩ := h
  rfl

/-- The domain isomorphism of a morphism, read on the core `S²` (memoir pp. 27–28). -/
def torus4CoreMap (φ : (𝒞).Mor) (z : S2) : S2 :=
  cast (torus4_domEq φ.2.2) (φ.1.2.2.φ.φ (cast (torus4_domEq (α := φ.1.1) φ.2.1).symm z))

theorem torus4CoreMap_eq (φ : (𝒞).Mor) (z : S2) : torus4CoreMap φ z = z := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨⟨κ, x⟩, hx⟩ := hα
  obtain ⟨⟨κ', x'⟩, hx'⟩ := hβ
  change torus4StableMap Λ₀ hΛ L hsq hskew κ x d = α at hx
  change torus4StableMap Λ₀ hΛ L hsq hskew κ' x' d = β at hx'
  subst hx hx'
  exact torus4StableMap_iso_apply f z

variable (Λ₀ hΛ L hsq hskew A δ h0 hmono d) in
/-- **Core-smoothness** (memoir pp. 27–28; no nodes, the core is all of `S²`): the family
`(z, w) ↦ φ_z(w)` of domain isomorphisms is sc-smooth on `V × S²`. -/
def torus4CS : CSPred 𝒰 := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P s2Poly
  (Ψ.1.P.prod s2Poly).IsScSmoothOn s2Poly (fun x => torus4CoreMap (Φ x.1).mor x.2) (V ×ˢ univ)

theorem torus4CS_iff {Ψ Ψ' : (𝒰).Unif} {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1} {V : Set Ψ.1.O} :
    torus4CS Λ₀ hΛ L hsq hskew A δ h0 hmono d Ψ Ψ' Φ V ↔ IsOpen V := by
  let _ := MPolyfold.paracompactSpace_prod Ψ.1.P s2Poly
  constructor
  · intro h
    have ho : IsOpen (V ×ˢ (univ : Set S2)) := h.isOpen
    have hc : Continuous fun z : Ψ.1.O => (z, (pt 0 : S2)) :=
      continuous_id.prodMk continuous_const
    have := ho.preimage hc
    rwa [show (fun z : Ψ.1.O => (z, (pt 0 : S2))) ⁻¹' (V ×ˢ univ) = V by ext z; simp] at this
  · intro hV
    have he : (fun x : Ψ.1.O × S2 => torus4CoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => torus4CoreMap_eq _ _
    change (Ψ.1.P.prod s2Poly).IsScSmoothOn s2Poly (fun x => torus4CoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P s2Poly).mono (hV.prod isOpen_univ) (subset_univ _)

/-- **`CSClosed`**: core-smoothness is closed under the operations on germs. -/
theorem torus4U_csClosed : CSClosed 𝒰 (torus4CS Λ₀ hΛ L hsq hskew A δ h0 hmono d) where
  hat _ _ := torus4CS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := torus4CS_iff.2 (torus4CS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := torus4CS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := torus4CS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-- **Memoir Theorem 3.13 on the four-point family** (p. 70): every `h ∈ M(Ψ, Ψ')` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem torus4U_theorem_3_13 : Theorem_3_13 𝒰 (torus4CS Λ₀ hΛ L hsq hskew A δ h0 hmono d) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((torus4U_unif_eq Ψ').trans (torus4U_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun z => Ψ'.1.hat (1, z), ?_⟩, fun V₁ Φ₁ V₂ Φ₂ g₁ g₂ => ?_⟩
  · have hh : Ψ'.1.hat (1, h.src) = h := torus4_trans_eq_of_src rfl
    have := hatGerm torus4U_csClosed Ψ' 1 h.src
    rw [hh] at this
    exact this
  · exact ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun z hz =>
      torus4_trans_eq_of_src ((g₁.2.2.2.1 z hz.1).trans (g₂.2.2.2.1 z hz.2).symm)⟩

/-- **The family `F(α) = {Ψ}` is point-finite.** -/
theorem torus4U_pointFinite : PointFinite 𝒰 := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((torus4U_unif_eq Ψ').trans (torus4U_unif_eq Ψ).symm))

end Core

/-! ### 2. Theorems 3.22 and 1.6, and the polyfold structure -/

section Structure

variable {Λ₀ : TopologicalSpace.Opens ℂ} {hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1}
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} {d : ℝ}

local notation "𝒞" => torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d
local notation "𝒰" => torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d

variable (T : (torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d).TransitionData)

/-- The natural topology of `Z` (2021 Definition 19.2.1) for the transition data `T`. -/
abbrev torus4Top : TopologicalSpace (𝒞).OrbitSpace :=
  (basicOf 𝒰 T).natTop (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d)

/-- A base point of `O`. -/
def torus4O₀ (κ : Λ₀) : (torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).O :=
  (κ, ULift.up (0 : TorusX L A δ h0 hmono))

theorem continuous_torus4π (κ : Λ₀) :
    Continuous[_, torus4Top T] fun z : (torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).O =>
      (𝒞).π ((torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj z) :=
  (basicOf 𝒰 T).continuous_π_obj (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    (α := (torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj (torus4O₀ κ)) (mem_singleton _)

theorem surjective_torus4π :
    Surjective fun z : (torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).O =>
      (𝒞).π ((torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj z) := by
  intro w
  obtain ⟨a, rfl⟩ := (𝒞).toGroupoidStr.surjective_π w
  obtain ⟨z, hz⟩ := torus4Unif_surjective a
  exact ⟨z, congrArg (𝒞).π hz⟩

/-- `Z` is metrizable: `|Ψ|` is onto (2021 Theorem 19.2.2 (3)). -/
theorem torus4U_metrizable (κ : Λ₀) : @TopologicalSpace.MetrizableSpace _ (torus4Top T) :=
  (basicOf 𝒰 T).metrizableSpace_natTop_of_surjective
    (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    (α := (torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj (torus4O₀ κ))
    (Ψ := torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    (mem_singleton _) surjective_torus4π

/-- An empty `Λ₀` gives an empty category. -/
theorem torus4_nonempty_of_obj (a : (𝒞).Obj) : Nonempty Λ₀ := by
  obtain ⟨_, ⟨κ, _⟩, _⟩ := a
  exact ⟨κ⟩

/-- `Z` is metrizable, for every `Λ₀` (empty `Z` when `Λ₀` is empty). -/
theorem torus4U_metrizable' : @TopologicalSpace.MetrizableSpace _ (torus4Top T) := by
  by_cases h : Nonempty Λ₀
  · obtain ⟨κ⟩ := h
    exact torus4U_metrizable T κ
  · have : IsEmpty (𝒞).OrbitSpace := ⟨fun w => by
      obtain ⟨a, -⟩ := (𝒞).toGroupoidStr.surjective_π w
      exact h (torus4_nonempty_of_obj a)⟩
    let _ := torus4Top T
    have : DiscreteTopology (𝒞).OrbitSpace := ⟨Subsingleton.elim _ _⟩
    exact inferInstance

/-- **Memoir Theorem 3.22 on the four-point family** (properness (v1) of Definition 19.4.1), from
the metrizability of `Z` (2021 Propositions 19.4.7 and 19.4.2). -/
theorem torus4U_theorem_3_22 : Theorem_3_22 𝒰 T :=
  ((basicOf 𝒰 T).proposition_19_4_2_one_iff_two
      (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d)).2
    (((basicOf 𝒰 T).proposition_19_4_7
      (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d)).1
      (torus4U_metrizable' T)).1

/-- `Λ₀ × E₀ / Λ'` is separable: the image of the second countable `Λ₀ × E₀`. -/
theorem torus4O_separable :
    TopologicalSpace.SeparableSpace (torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).O := by
  have : SecondCountableTopology ((secSc A δ h0 hmono) 0) :=
    scSC_sectionSc (sphere3_sectionsDense q A δ h0 hmono) 0
  have h1 : Surjective fun p : Λ₀ × (secSc A δ h0 hmono) 0 =>
      ((p.1, ULift.up (QuotientAddGroup.mk p.2 : TorusX L A δ h0 hmono)) :
        Torus4O Λ₀ L A δ h0 hmono) := by
    rintro ⟨κ, ⟨z⟩⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨(κ, x), rfl⟩
  exact h1.denseRange.separableSpace (continuous_fst.prodMk
    (continuous_uliftUp.comp (continuous_quot_mk.comp continuous_snd)))

/-- **Memoir Theorem 1.6, second countability, on the four-point family**: `Z` is the continuous
image of the separable `Λ₀ × E₀/Λ'`, and metrizable. -/
theorem torus4U_theorem_1_6_sc :
    Theorem_1_6_sc 𝒰 T (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d) := by
  let _ := torus4Top T
  have := torus4U_metrizable' T
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (𝒞).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (𝒞).OrbitSpace
  by_cases hn : Nonempty Λ₀
  · obtain ⟨κ⟩ := hn
    have := torus4O_separable (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq) (hskew := hskew)
      (A := A) (h0 := h0) (hmono := hmono) (d := d)
    have : TopologicalSpace.SeparableSpace (𝒞).OrbitSpace :=
      surjective_torus4π.denseRange.separableSpace (continuous_torus4π T κ)
    exact UniformSpace.secondCountable_of_separable _
  · have : IsEmpty (𝒞).OrbitSpace := ⟨fun w => by
      obtain ⟨a, -⟩ := (𝒞).toGroupoidStr.surjective_π w
      exact hn (torus4_nonempty_of_obj a)⟩
    have : TopologicalSpace.SeparableSpace (𝒞).OrbitSpace :=
      ⟨⟨∅, countable_empty, fun x => isEmptyElim x⟩⟩
    exact UniformSpace.secondCountable_of_separable _

/-- The actions are tangent-faithful at every smooth point (`G = {1}`). -/
theorem torus4U_tangentFaithful :
    ∀ (α : (𝒞).Obj), ∀ Ψ ∈ (𝒰).F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

/-- The actions are locally faithful (`G = {1}`). -/
theorem torus4U_locallyFaithful : ∀ (α : (𝒞).Obj), ∀ Ψ ∈ (𝒰).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (Λ₀ hΛ L hsq hskew A δ h0 hmono d) in
/-- The transition data of Theorem 3.13 on the four-point family (`reduction_3_13`). -/
abbrev torus4T : (torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d).TransitionData :=
  gwTransitionData torus4U_theorem_3_13 torus4U_csClosed torus4U_pointFinite

variable (Λ₀ hΛ L hsq hskew A δ h0 hmono d) in
/-- **The polyfold structure on the smooth part of `Z_{0,4}(T^{2n})` in class `0`** over an open
`Λ₀ ⊆ ℂ \ {0, 1}` (memoir Theorem 1.6 through `memoir_polyfold_structure`), with no named
proposition: Proposition 3.10, Theorem 3.13 for `torus4CS`, `CSClosed`, `PointFinite`, Theorems
3.22 and 1.6 (second countability) and the faithfulness of the actions all hold.  The uniformizer
is the family `(κ, [ξ]) ↦ (S(κ), π ∘ ξ)` over `Λ₀ × E₀/Λ'`, in which the fourth marked point
moves with `κ`. -/
theorem memoir_polyfold_structure_torus4_smooth :
    ∃ (hm : @TopologicalSpace.MetrizableSpace
        (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).OrbitSpace
        ((basicOf (torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d)
          (torus4T Λ₀ hΛ L hsq hskew A δ h0 hmono d)).natTop
          (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d))),
      (basicOf (torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d)
        (torus4T Λ₀ hΛ L hsq hskew A δ h0 hmono d)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass
          ((basicOf (torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d)
            (torus4T Λ₀ hΛ L hsq hskew A δ h0 hmono d)).toGCTOfMetrizable
          (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    torus4U_theorem_3_13 torus4U_csClosed torus4U_pointFinite (torus4U_theorem_3_22 _)
    (torus4U_theorem_1_6_sc _) torus4U_tangentFaithful torus4U_locallyFaithful

end Structure

/-! ### 3. The whole smooth stratum `Λ₀ = ℂ \ {0, 1}` -/

section Std

/-- **The smooth stratum `ℂ \ {0, 1}`** of the coordinate `κ`. -/
def torus4ΛStd : TopologicalSpace.Opens ℂ :=
  ⟨{κ | κ ≠ 0 ∧ κ ≠ 1}, (isOpen_ne (x := (0 : ℂ))).inter (isOpen_ne (x := (1 : ℂ)))⟩

lemma torus4ΛStd_spec : ∀ κ ∈ torus4ΛStd, κ ≠ 0 ∧ κ ≠ 1 := fun _ h => h

lemma torus4ΛStd_nonempty : Nonempty torus4ΛStd :=
  ⟨⟨2, show (2 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 1 by norm_num⟩⟩

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} {d : ℝ}

/-- The category over the whole smooth stratum is not empty: it contains `π ∘ 0` on `S(2)`. -/
lemma torus4Std_obj_nonempty :
    Nonempty (torus4Cat torus4ΛStd torus4ΛStd_spec L hsq hskew A δ h0 hmono d).Obj :=
  ⟨torus4Obj torus4ΛStd_nonempty.some 0⟩

end Std

end GWMemoir
