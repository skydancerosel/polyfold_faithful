import GWMemoir.SaQRot
import GWMemoir.SaQTwo

/-!
# Theorem 3.13 for scaled and rotated disk structures on `O_q`, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 70–74), Theorems 3.22, 1.6 and 1.10, read against the 2021
book, Properties (19.3), Definition 19.4.1 and Theorems 19.2.2, 19.5.3; at the constant map
`u ≡ q` from two spheres joined at a node into a finite-dimensional manifold `Q` with a
symplectic form `ω`, read in the chart at `q`.

The uniformizer construction `saQCUR h θ_x θ_y` on `saQCat` has two good uniformizing families:
`saQUnif` on `O_q` (small disk structure `D`) and `saQSRUnif` on `O''_q` (the disk structure
`D.shrinkRot h θ_x θ_y`, `GWMemoir.SaQRot`).  It is the construction `saCUR` of
`GWMemoir.SaCoreRotTwo` for `Q = E`, on the points whose sections stay in the chart at `q`.

* **`saQCUR_theorem_3_13_shrinkRot`**: Theorem 3.13 for `saQCUR` and core-smoothness `saQCS`;
  the germ from `saQUnif` to `saQSRUnif` is `(a, v) ↦ (κ(a), v)` on `{|a| < saCε h}`,
  `κ(a) = e^{-2πi(θ_y - θ_x)} α_h(a)`, the one back is `(a'', v) ↦ (κ⁻¹(a''), v)` on `O''_q`.
* **`saQCUR_germ_eq`**: every transition germ from `saQUnif` to `saQSRUnif` is the change of
  parameters on its domain.
* `saQCUR_theorem_3_22`, `saQCUR_theorem_1_6_sc_shrinkRot` (every transition data),
  **`memoir_polyfold_structure_saQCUR_shrinkRot`**, **`memoir_theorem_1_10_saQCUR_shrinkRot`**.
* **`memoir_polyfold_structure_saQCUR_shrinkRot_uncond`**: the witness, for every `ω` on `Q`,
  `J`, `q`, `h ≥ 0` and angles with `θ_y - θ_x ∉ ℤ`, with a point of `O_q` where the transition
  moves the parameter and differs from the change of parameters of every shrinking;
  `memoir_polyfold_structure_saQCUR_shrinkRot_uncond_half` at `h = 0`, `θ_x = 0`, `θ_y = 1/2`.

## Readings

* The suffix `_shrinkRot` follows `saCUR_theorem_3_13_shrinkRot`.
* The change of parameters keeps the section `v`, so `O_q` and `O''_q` are cut out of `O` and
  `O''` by the same condition `‖v‖ < r_q / (K + 1)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck Trans257

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The uniformizer construction with the two families -/

section Two

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)

local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => saQSRUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy
local notation "FD" => saQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ (h := h)

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** on `O_q` and `O''_q` (2021
Definition 19.1.3): `F(α) = {saQUnif} ∪ {saQSRUnif | α in its image}`. -/
def saQCUR : (CQ).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saQObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => saQCUR om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy

theorem saQCUR_cases {Ψ : (CQ).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saQUnif` of the construction. -/
def saQCUR0 : (UU).Unif :=
  ⟨Ψ₀, saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saQSRUnif` of the scaled and rotated disks in the construction. -/
def saQCUR1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (saQSRCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saQUnif`. -/
theorem saQCUR_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

local notation "hBQ" =>
  saQCUR_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy

/-- The germ from `saQUnif` to `saQSRUnif`. -/
theorem saQCUR_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁)
    (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saQC_obj_tgt e
  have hsrc : e.src = saQSRBwd hh θx θy e.tgt :=
    ULift.ext _ _ (saQObjC_injective h1 ht).symm
  refine saQC_germ_of_diffeo (UU) e isOpen_saQFwdDom (hsrc ▸ saQSRBwd_mem e.tgt)
    (f := saQSRFwd hh θx θy) (g := saQSRBwd hh θx θy) (fun x hx => ?_) ?_
  · change saQObjC h1 (saQSRBwd hh θx θy (saQSRFwd hh θx θy x)).down = saQObjC h1 x.down
    rw [saQSRBwd_saQSRFwd hx]
  · change (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (saQSRPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy) (saQSRFwd hh θx θy)
        (saQSRBwd hh θx θy) FD
      (saQSRFwd hh θx θy '' FD)
    rw [saQSRFwd_image]
    exact saQSRFwd_isScDiffeoOn

/-- The germ from `saQSRUnif` to `saQUnif`. -/
theorem saQCUR_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀)
    (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saQC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := saQSRBwd hh θx θy)
    (g := saQSRFwd hh θx θy) (fun x _ => rfl) ?_
  change (saQSRPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).IsScDiffeoOn
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (saQSRBwd hh θx θy) (saQSRFwd hh θx θy) univ
    (saQSRBwd hh θx θy '' univ)
  rw [saQSRBwd_image]
  exact saQSRFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem saQCUR_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saQ_trans_eq_of_src rfl
  have := hatGerm (saQ_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and
`D.shrinkRot h θ_x θ_y`,
target `Q`** (p. 70): every morphism `h ∈ M(Ψ, Ψ')` between `saQUnif` (on `O_q`) and
`saQSRUnif` (on `O''_q`) extends to a core-smooth transition germ, unique near `s(h)`; from
`O_q` to `O''_q` it is `(a, v) ↦ (κ(a), v)`. -/
theorem saQCUR_theorem_3_13_shrinkRot : Theorem_3_13 (UU) (saQCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saQ_germ_unique _ Ψ Ψ' e⟩
  rcases saQCUR_cases hh θx θy Ψ.2 with e0 | e0 <;> rcases saQCUR_cases hh θx θy Ψ'.2 with e1 | e1
  · exact saQCUR_germ_self hh θx θy Ψ Ψ' (e0.trans e1.symm) e
  · exact saQCUR_germ01 hh θx θy Ψ Ψ' e0 e1 e
  · exact saQCUR_germ10 hh θx θy Ψ Ψ' e0 e1 e
  · exact saQCUR_germ_self hh θx θy Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saQUnif` to `saQSRUnif` is the change of parameters**
`(a, v) ↦ (κ(a), v)` on its domain, and its domain lies in `{|a| < saCε h}`. -/
theorem saQCUR_germ_eq {e : (saQCUR0 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).1.Trans
      (saQCUR1 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).1} {V : Set (ULift.{1} _)} {Φ}
    (hΦ : TransGerm (UU) (saQCS (UU)) (saQCUR0 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)
      (saQCUR1 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = saQSRFwd hh θx θy x := by
  have key : ∀ x ∈ V, x = saQSRBwd hh θx θy (Φ x).tgt := fun x hx => by
    have ht := saQC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saQObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ saQSRBwd_mem _, fun x hx => ?_⟩
  exact (saQSRFwd_saQSRBwd _).symm.trans (congrArg (saQSRFwd hh θx θy) (key x hx).symm)

theorem saQCUR_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases saQCUR_cases hh θx θy Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev saQCURT : (UU).TransitionData :=
  gwTransitionData (saQCUR_theorem_3_13_shrinkRot hh θx θy) (saQ_csClosed _)
    (saQCUR_pointFinite hh θx θy)

theorem saQCUR_metrizable (T : (UU).TransitionData) :
    @MetrizableSpace _ ((basicOf (UU) T).natTop (hBQ)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective (hBQ)
    (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saQ_surjective_π

/-- **Memoir Theorem 3.22 for the two families on `O_q`** (properness (v1) of Definition
19.4.1), for every transition data. -/
theorem saQCUR_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two (hBQ)).2
    (((basicOf (UU) T).proposition_19_4_7 (hBQ)).1 (saQCUR_metrizable hh θx θy T)).1

/-- **Memoir Theorem 1.6, second countability, for the two families on `O_q`**, for every
transition data: `Z` is the continuous image of the second countable `O_q` and metrizable. -/
theorem saQCUR_theorem_1_6_sc_shrinkRot (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T (hBQ) := by
  let _ := (basicOf (UU) T).natTop (hBQ)
  have := saQCUR_metrizable hh θx θy T
  have := saQ_core q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  have : SecondCountableTopology (Ψ₀).O :=
    (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  have hc : Continuous fun x : (Ψ₀).O => (CQ).π ((Ψ₀).obj x) :=
    (basicOf (UU) T).continuous_π_obj (hBQ)
      (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Or.inl rfl)
  have hs : Surjective fun x : (Ψ₀).O => (CQ).π ((Ψ₀).obj x) := fun z => saQ_surjective_π z
  have : SeparableSpace (CQ).OrbitSpace := hs.denseRange.separableSpace hc
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (CQ).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (CQ).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

theorem saQCUR_tangentFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases saQCUR_cases hh θx θy ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem saQCUR_locallyFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases saQCUR_cases hh θx θy ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the two families on `O_q`, target `Q`**, with no named
proposition (memoir Theorem 1.6 through `memoir_polyfold_structure`): Proposition 3.10,
Theorem 3.13 for `saQCS` (with the transition of the scaled and rotated disks), `CSClosed`,
`PointFinite`, Theorems 3.22 and 1.6 (second countability), and the faithfulness of the
actions hold; `Z` is metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_saQCUR_shrinkRot :
    SaSepPolyfold (UU) (saQCURT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy) (hBQ) :=
  memoir_polyfold_structure (hBQ) (saQCUR_theorem_3_13_shrinkRot hh θx θy) (saQ_csClosed _)
    (saQCUR_pointFinite hh θx θy) (saQCUR_theorem_3_22 hh θx θy _)
    (saQCUR_theorem_1_6_sc_shrinkRot hh θx θy _)
    (saQCUR_tangentFaithful hh θx θy) (saQCUR_locallyFaithful hh θx θy)

end Two

/-! ## 2. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1) {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)

/-- The GCT `Z` for the two families on `O_q` (Theorem 19.5.3 (1)). -/
abbrev saQCURGCT : GCT.{1} :=
  gwGCT (saQCUR_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)
    (saQCUR_theorem_3_13_shrinkRot hh θx θy) (saQ_csClosed _) (saQCUR_pointFinite hh θx θy)
    (saQCUR_theorem_3_22 hh θx θy _) (saQCUR_theorem_1_6_sc_shrinkRot hh θx θy _)

/-- The polyfold construction of `Z` for the two families on `O_q` (Theorem 19.5.3 (2)). -/
abbrev saQCURPC :
    (saQCURGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).PolyfoldConstruction :=
  gwPolyfoldConstruction
    (saQCUR_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)
    (saQCUR_theorem_3_13_shrinkRot hh θx θy) (saQ_csClosed _) (saQCUR_pointFinite hh θx θy)
    (saQCUR_theorem_3_22 hh θx θy _) (saQCUR_theorem_1_6_sc_shrinkRot hh θx θy _)

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1}

/-- **Memoir Theorem 1.10 for the two families on `O_q`, target `Q`** (p. 7): for every vector
bundle GCT `V` over `Z` with strong bundle uniformizers satisfying Proposition 3.39 and
`HasBundleUniformizers`, there is the strong polyfold bundle `W → Z` of the book, the same for
every covering family. -/
theorem memoir_theorem_1_10_saQCUR_shrinkRot
    {V : (saQCURGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction
      (saQCURPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy))
    (h339 : Proposition_3_39 Fb) (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (saQCURPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).IsZhou)
      (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (saQCURPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ
          (isEffective_toPolyfoldConstruction _ (saQCUR_locallyFaithful hh θx θy)) _ c :=
  memoir_theorem_1_10 (saQCUR_tangentFaithful hh θx θy) (saQCUR_locallyFaithful hh θx θy)
    Fb h339 hF.onClasses

end Bundle

/-! ## 3. Witnesses -/

section Witness

/-- **Witness for the two families on `O_q`, target `Q`**: for every symplectic form `ω` on
`Q`, every almost complex structure `J` on `E`, every `q ∈ Q`, every `h ≥ 0` and angles
`θ_x, θ_y` with `θ_y - θ_x ∉ ℤ`, with the weights `δ_m = π - 1/(m+2)` and the standard cut-off,
there are an atlas at `φ_q(q)` with the standard neck charts and all shifts `s₀ⱼ = 1` and gluing
data such that, for the two families of the disk structures `D` and `D.shrinkRot h θ_x θ_y`,
Theorem 3.13 holds for `saQCS` with `CSClosed` and `PointFinite`, Theorems 3.22 and 1.6 hold for
every transition data, `Z` has the polyfold structure, and there is a point of `O_q` with
`a ≠ 0` in the domain of the change of parameters whose parameter it moves, to a value which is
not `α_{h'}(a)` for any shrinking `h' ≥ 0`. -/
theorem memoir_polyfold_structure_saQCUR_shrinkRot_uncond (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E E) (q : Q) {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)
    (hΔ : ∀ k : ℤ, θy - θx ≠ k) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (saQCUR om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy) (saQCS _) ∧
      CSClosed (saQCUR om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy)
        (saQCS _) ∧
      PointFinite (saQCUR om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy) ∧
      (∀ T, Theorem_3_22 (saQCUR om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy) T) ∧
      (∀ T, Theorem_1_6_sc (saQCUR om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy) T
        (saQCUR_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy)) ∧
      SaSepPolyfold
        (saQCUR om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy)
        (saQCURT om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy)
        (saQCUR_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy) ∧
      ∃ x ∈ saQFwdDom q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff (h := h),
        x.down.1.1 ≠ 0 ∧ (saQSRFwd hh θx θy x).down.1.1 ≠ x.down.1.1 ∧
        ∀ h' : ℝ, 0 ≤ h' → ‖x.down.1.1‖ < h257_ρ h' →
          (saQSRFwd hh θx θy x).down.1.1 ≠ h257_α h' x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ :=
    saU_exists_glueAtlas_one (E := E) (nodeQ_c (E := E) q)
  refine ⟨A, hsm, G, hA, hG, hs, saQCUR_theorem_3_13_shrinkRot hh θx θy, saQ_csClosed _,
    saQCUR_pointFinite hh θx θy, fun T => saQCUR_theorem_3_22 hh θx θy T,
    fun T => saQCUR_theorem_1_6_sc_shrinkRot hh θx θy T,
    memoir_polyfold_structure_saQCUR_shrinkRot om q J hsm G _ _ _ hA _ _ hG _ hs hh θx θy, ?_⟩
  set ε := saCε hG h with hε
  have hε0 : 0 < ε := saCε_pos hG hh
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  have hb : ‖(0 : (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0)‖ < saQRad (E := E) q := by
    rw [norm_zero]
    exact saQRad_pos (E := E) q
  let x : ULift.{1} (saQCore q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), ⟨hn.trans_le (saCε_le_a1 hG), map_zero _⟩, hb⟩
  exact ⟨x, hn, hne, saQSRFwd_ne (Or.inr hΔ) hn hne,
    fun h' hh' hρ' => saQSRFwd_ne_shrink hΔ hn hne hh' hρ'⟩

/-- **Witness on `O_q` at a pure rotation**: at `h = 0`, `θ_x = 0`, `θ_y = 1/2`, all of
`memoir_polyfold_structure_saQCUR_shrinkRot_uncond` holds with no condition left. -/
theorem memoir_polyfold_structure_saQCUR_shrinkRot_uncond_half (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E E) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (saQCUR om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 le_rfl 0 (1 / 2)) (saQCS _) ∧
      SaSepPolyfold
        (saQCUR om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 le_rfl 0 (1 / 2))
        (saQCURT om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 le_rfl 0 (1 / 2))
        (saQCUR_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 le_rfl 0 (1 / 2)) ∧
      ∃ x ∈ saQFwdDom q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff (h := 0),
        x.down.1.1 ≠ 0 ∧ (saQSRFwd le_rfl 0 (1 / 2) x).down.1.1 ≠ x.down.1.1 ∧
        ∀ h' : ℝ, 0 ≤ h' → ‖x.down.1.1‖ < h257_ρ h' →
          (saQSRFwd le_rfl 0 (1 / 2) x).down.1.1 ≠ h257_α h' x.down.1.1 := by
  have hΔ : ∀ k : ℤ, (1 / 2 : ℝ) - 0 ≠ k := by
    rw [sub_zero]; exact lemRot_half_not_int
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, hP, hx⟩ :=
    memoir_polyfold_structure_saQCUR_shrinkRot_uncond om J q le_rfl 0 (1 / 2) hΔ
  exact ⟨A, hsm, G, hA, hG, h1, h313, hP, hx⟩

end Witness

end GWMemoir
