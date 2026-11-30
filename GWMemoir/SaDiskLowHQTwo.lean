import GWMemoir.SaDiskLowHQ
import GWMemoir.SaDiskLowHTwo
import GWMemoir.SaQTwo

/-!
# Theorem 3.13 on `O_q` for disks shrunk by less than 1, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 69–74), Theorem 2.57 (p. 58), Theorems 3.22, 1.6 and 1.10,
read against the 2021 book, Properties (19.3), Definition 19.4.1 and Theorems 19.2.2, 19.5.3;
at the constant map `u ≡ q` from two spheres joined at a node into a finite-dimensional
manifold `Q` with a symplectic form `ω`, read in the chart at `q`.

The uniformizer construction `sdlwQCU h_x h_y` on `saQCat` has two good uniformizing families:
`saQUnif` on `O_q` (small disk structure `D`) and `sdlwQUnif` on `O''_q` (the disk structure
`D''` which shrinks the disks of `D` by `h_x > 0` at `x` and by `h_y > 0` at `y`,
`GWMemoir.SaDiskLowHQ`).  Both shifts may be below 1, and there is no condition on
`h_x + h_y`.  It is the construction `sdlwCU` of `GWMemoir.SaDiskLowHTwo` on the points whose
sections stay in the chart at `q`.

* **`sdlwQCU_theorem_3_13_low`**: Theorem 3.13 for `sdlwQCU` and core-smoothness `saQCS`; the
  germ from `saQUnif` to `sdlwQUnif` is the change of parameters
  `(a, v) ↦ (α_h(a), η'(a, v))`, `h = (h_x + h_y)/2`, on `sdlwQFwdDom`, the one back is
  `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` on `O''_q`.
* **`sdlwQCU_germ_eq`**: every transition germ from `saQUnif` to `sdlwQUnif` is the change of
  parameters on its domain.
* `sdlwQCU_theorem_3_22`, `sdlwQCU_theorem_1_6_sc_low` (every transition data),
  **`memoir_polyfold_structure_sdlwQCU_low`**, **`memoir_theorem_1_10_sdlwQCU_low`**.
* **`memoir_polyfold_structure_sdlwQCU_low_uncond`**: the witness, for every `ω` on `Q`, `J`,
  `q` and `h_x, h_y > 0`, with a point of `O_q` where the transition moves the parameter;
  **`memoir_polyfold_structure_sdlwQCU_low_uncond_quarter`**: at `h_x = h_y = 1/4`.

## Readings

* The node pairs of `D''` are read through the weights of `GWMemoir.SaDiskLowPair`, and those of
  the disks shrunk by `h_x + h_y` at both nodal points through `GWMemoir.SaDiskLowHPair`.
* The change of parameters changes the section, so `O''_q` is cut out of `O''` by the smaller
  ball `|a''| < ρ_B`, `‖v'‖ < r_q / ((K + 1)(C_B + 1))`, and the domain of the change of
  parameters in `O_q` by `‖η'(a, v)‖ < r_q / ((K + 1)(C_B + 1))`; the constants are those of the
  linear bounds of `GWMemoir.SaDiskLowHQBound`.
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
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {hx hy : ℝ} (hx0 : 0 < hx)
  (hy0 : 0 < hy)

local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => sdlwQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0
local notation "FD" => sdlwQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** on `O_q` and `O''_q` (2021
Definition 19.1.3): `F(α) = {saQUnif} ∪ {sdlwQUnif | α in its image}`. -/
def sdlwQCU : (CQ).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saQObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => sdlwQCU om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0

theorem sdlwQCU_cases {Ψ : (CQ).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saQUnif` of the construction. -/
def sdlwQCU0 : (UU).Unif :=
  ⟨Ψ₀, saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `sdlwQUnif` of the disks with unequal scalings in the construction. -/
def sdlwQCU1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (sdlwQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saQUnif`. -/
theorem sdlwQCU_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

local notation "hBQ" =>
  sdlwQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0

/-- The germ from `saQUnif` to `sdlwQUnif`. -/
theorem sdlwQCU_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁)
    (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saQC_obj_tgt e
  have hsrc : e.src = sdlwQBwd hx0 hy0 e.tgt :=
    ULift.ext _ _ (saQObjC_injective h1 ht).symm
  refine saQC_germ_of_diffeo (UU) e
    (isOpen_sdlwQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0) (hsrc ▸ sdlwQBwd_mem e.tgt)
    (f := sdlwQFwd hx0 hy0) (g := sdlwQBwd hx0 hy0) (fun x hx => ?_) ?_
  · change saQObjC h1 (sdlwQBwd hx0 hy0 (sdlwQFwd hx0 hy0 x)).down = saQObjC h1 x.down
    rw [sdlwQBwd_sdlwQFwd hx]
  · change (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdlwQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0) (sdlwQFwd hx0 hy0)
        (sdlwQBwd hx0 hy0) FD
      (sdlwQFwd hx0 hy0 '' FD)
    rw [sdlwQFwd_image]
    exact sdlwQFwd_isScDiffeoOn

/-- The germ from `sdlwQUnif` to `saQUnif`. -/
theorem sdlwQCU_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀)
    (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saQC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := sdlwQBwd hx0 hy0)
    (g := sdlwQFwd hx0 hy0) (fun x _ => rfl) ?_
  change (sdlwQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0).IsScDiffeoOn
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (sdlwQBwd hx0 hy0) (sdlwQFwd hx0 hy0) univ
    (sdlwQBwd hx0 hy0 '' univ)
  rw [sdlwQBwd_image]
  exact sdlwQFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem sdlwQCU_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saQ_trans_eq_of_src rfl
  have := hatGerm (saQ_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and `D''`, target
`Q`** (p. 70): every morphism `h ∈ M(Ψ, Ψ')` between `saQUnif` (on `O_q`) and `sdlwQUnif` (on
`O''_q`) extends to a core-smooth transition germ, unique near `s(h)`; from `O_q` to `O''_q`
it is `(a, v) ↦ (α_h(a), η'(a, v))`. -/
theorem sdlwQCU_theorem_3_13_low : Theorem_3_13 (UU) (saQCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saQ_germ_unique _ Ψ Ψ' e⟩
  rcases sdlwQCU_cases hx0 hy0 Ψ.2 with e0 | e0 <;> rcases sdlwQCU_cases hx0 hy0 Ψ'.2 with e1 | e1
  · exact sdlwQCU_germ_self hx0 hy0 Ψ Ψ' (e0.trans e1.symm) e
  · exact sdlwQCU_germ01 hx0 hy0 Ψ Ψ' e0 e1 e
  · exact sdlwQCU_germ10 hx0 hy0 Ψ Ψ' e0 e1 e
  · exact sdlwQCU_germ_self hx0 hy0 Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saQUnif` to `sdlwQUnif` is the change of parameters**
`(a, v) ↦ (α_h(a), η'(a, v))` on its domain, and its domain lies in `sdlwQFwdDom`. -/
theorem sdlwQCU_germ_eq {e : (sdlwQCU0 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).1.Trans
      (sdlwQCU1 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).1} {V : Set (ULift.{1} _)} {Φ}
    (hΦ : TransGerm (UU) (saQCS (UU)) (sdlwQCU0 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)
      (sdlwQCU1 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = sdlwQFwd hx0 hy0 x := by
  have key : ∀ x ∈ V, x = sdlwQBwd hx0 hy0 (Φ x).tgt := fun x hx => by
    have ht := saQC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saQObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ sdlwQBwd_mem _, fun x hx => ?_⟩
  exact (sdlwQFwd_sdlwQBwd _).symm.trans (congrArg (sdlwQFwd hx0 hy0) (key x hx).symm)

theorem sdlwQCU_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases sdlwQCU_cases hx0 hy0 Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev sdlwQCUT : (UU).TransitionData :=
  gwTransitionData (sdlwQCU_theorem_3_13_low hx0 hy0) (saQ_csClosed _)
    (sdlwQCU_pointFinite hx0 hy0)

theorem sdlwQCU_metrizable (T : (UU).TransitionData) :
    @MetrizableSpace _ ((basicOf (UU) T).natTop (hBQ)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective (hBQ)
    (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saQ_surjective_π

/-- **Memoir Theorem 3.22 for the two families on `O_q`** (properness (v1) of Definition
19.4.1), for every transition data. -/
theorem sdlwQCU_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two (hBQ)).2
    (((basicOf (UU) T).proposition_19_4_7 (hBQ)).1 (sdlwQCU_metrizable hx0 hy0 T)).1

/-- **Memoir Theorem 1.6, second countability, for the two families on `O_q`**, for every
transition data: `Z` is the continuous image of the second countable `O_q` and metrizable. -/
theorem sdlwQCU_theorem_1_6_sc_low (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T (hBQ) := by
  let _ := (basicOf (UU) T).natTop (hBQ)
  have := sdlwQCU_metrizable hx0 hy0 T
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

theorem sdlwQCU_tangentFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases sdlwQCU_cases hx0 hy0 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem sdlwQCU_locallyFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases sdlwQCU_cases hx0 hy0 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the two families on `O_q`, target `Q`**, with no named
proposition (memoir Theorem 1.6 through `memoir_polyfold_structure`): Proposition 3.10,
Theorem 3.13 for `saQCS` (with the transition of the disks with unequal scalings), `CSClosed`,
`PointFinite`, Theorems 3.22 and 1.6 (second countability), and the faithfulness of the
actions hold; `Z` is metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_sdlwQCU_low :
    SaSepPolyfold (UU) (sdlwQCUT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0) (hBQ) :=
  memoir_polyfold_structure (hBQ) (sdlwQCU_theorem_3_13_low hx0 hy0) (saQ_csClosed _)
    (sdlwQCU_pointFinite hx0 hy0) (sdlwQCU_theorem_3_22 hx0 hy0 _)
    (sdlwQCU_theorem_1_6_sc_low hx0 hy0 _)
    (sdlwQCU_tangentFaithful hx0 hy0) (sdlwQCU_locallyFaithful hx0 hy0)

end Two

/-! ## 2. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1) {hx hy : ℝ} (hx0 : 0 < hx)
  (hy0 : 0 < hy)

/-- The GCT `Z` for the two families on `O_q` (Theorem 19.5.3 (1)). -/
abbrev sdlwQCUGCT : GCT.{1} :=
  gwGCT (sdlwQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)
    (sdlwQCU_theorem_3_13_low hx0 hy0) (saQ_csClosed _) (sdlwQCU_pointFinite hx0 hy0)
    (sdlwQCU_theorem_3_22 hx0 hy0 _) (sdlwQCU_theorem_1_6_sc_low hx0 hy0 _)

/-- The polyfold construction of `Z` for the two families on `O_q` (Theorem 19.5.3 (2)). -/
abbrev sdlwQCUPC :
    (sdlwQCUGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).PolyfoldConstruction :=
  gwPolyfoldConstruction
    (sdlwQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)
    (sdlwQCU_theorem_3_13_low hx0 hy0) (saQ_csClosed _) (sdlwQCU_pointFinite hx0 hy0)
    (sdlwQCU_theorem_3_22 hx0 hy0 _) (sdlwQCU_theorem_1_6_sc_low hx0 hy0 _)

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1}

/-- **Memoir Theorem 1.10 for the two families on `O_q`, target `Q`** (p. 7): for every vector
bundle GCT `V` over `Z` with strong bundle uniformizers satisfying Proposition 3.39 and
`HasBundleUniformizers`, there is the strong polyfold bundle `W → Z` of the book, the same for
every covering family. -/
theorem memoir_theorem_1_10_sdlwQCU_low
    {V : (sdlwQCUGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction
      (sdlwQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0))
    (h339 : Proposition_3_39 Fb) (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (sdlwQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).IsZhou)
      (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (sdlwQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ
          (isEffective_toPolyfoldConstruction _ (sdlwQCU_locallyFaithful hx0 hy0)) _ c :=
  memoir_theorem_1_10 (sdlwQCU_tangentFaithful hx0 hy0) (sdlwQCU_locallyFaithful hx0 hy0)
    Fb h339 hF.onClasses

end Bundle

/-! ## 3. Witnesses -/

section Witness

/-- **Witness for the two families on `O_q`, target `Q`**: for every symplectic form `ω` on
`Q`, every almost complex structure `J` on `E`, every `q ∈ Q` and all `h_x, h_y > 0`, with the
weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas at `φ_q(q)` with the
standard neck charts and all shifts `s₀ⱼ = 1` and gluing data such that, for the two families of
the disk structures `D` and `D''`, Theorem 3.13 holds for `saQCS` with `CSClosed` and
`PointFinite`, Theorems 3.22 and 1.6 hold for every transition data, `Z` has the polyfold
structure, and there is a point of `O_q` with `a ≠ 0` in the domain of the change of parameters
whose parameter it moves. -/
theorem memoir_polyfold_structure_sdlwQCU_low_uncond (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E E) (q : Q) {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdlwQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0) (saQCS _) ∧
      CSClosed (sdlwQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0)
        (saQCS _) ∧
      PointFinite (sdlwQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0) ∧
      (∀ T, Theorem_3_22 (sdlwQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0) T) ∧
      (∀ T, Theorem_1_6_sc (sdlwQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0) T
        (sdlwQCU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0)) ∧
      SaSepPolyfold
        (sdlwQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0)
        (sdlwQCUT om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0)
        (sdlwQCU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0) ∧
      ∃ x ∈ sdlwQFwdDom q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff hx0 hy0,
        x.down.1.1 ≠ 0 ∧ (sdlwQFwd hx0 hy0 x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ :=
    saU_exists_glueAtlas_one (E := E) (nodeQ_c (E := E) q)
  refine ⟨A, hsm, G, hA, hG, hs, sdlwQCU_theorem_3_13_low hx0 hy0, saQ_csClosed _,
    sdlwQCU_pointFinite hx0 hy0, fun T => sdlwQCU_theorem_3_22 hx0 hy0 T,
    fun T => sdlwQCU_theorem_1_6_sc_low hx0 hy0 T,
    memoir_polyfold_structure_sdlwQCU_low om q J hsm G _ _ _ hA _ _ hG _ hs hx0 hy0, ?_⟩
  set ε := min (sdgε2 hG hx hy) (sdlwρB J hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0
      Neck.isCutoff_stdCutoff) with hε
  have hε0 : 0 < ε := lt_min (sdlε2_pos hG hx0 hy0) (sdlwρB_pos J hsm G _ _ _ hA _ _ hG hx0 hy0 _)
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  have hr : ‖(0 : (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0)‖ <
      sdlwQRad q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff hx0 hy0 := by
    rw [norm_zero]
    exact sdlwQRad_pos q J hsm G _ _ _ hA _ _ hG _ hx0 hy0
  let y : ULift.{1} (sdlwQCoreSet q J hsm G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
        Neck.isCutoff_stdCutoff hx0 hy0) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), ⟨hn.trans_le (min_le_left _ _), map_zero _⟩,
      hn.trans_le (min_le_right _ _), hr⟩
  have hxD := sdlwQBwd_mem y
  have ha : (sdlwQBwd hx0 hy0 y).down.1.1 ≠ 0 := h257_A_ne (sdl_h hx0 hy0) hne
  exact ⟨_, hxD, ha, sdlwQFwd_ne hxD ha⟩

/-- **Witness on `O_q` with `h_x + h_y < 1`**: at `h_x = h_y = 1/4`, all of
`memoir_polyfold_structure_sdlwQCU_low_uncond` holds with no condition left. -/
theorem memoir_polyfold_structure_sdlwQCU_low_uncond_quarter (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E E) (q : Q) :
    (1 / 4 : ℝ) + 1 / 4 < 1 ∧
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdlwQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 sdlw_quarter_pos sdlw_quarter_pos) (saQCS _) ∧
      SaSepPolyfold
        (sdlwQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            sdlw_quarter_pos sdlw_quarter_pos)
        (sdlwQCUT om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            sdlw_quarter_pos sdlw_quarter_pos)
        (sdlwQCU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 sdlw_quarter_pos sdlw_quarter_pos) ∧
      ∃ x ∈ sdlwQFwdDom q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
            sdlw_quarter_pos sdlw_quarter_pos,
        x.down.1.1 ≠ 0 ∧
          (sdlwQFwd sdlw_quarter_pos sdlw_quarter_pos x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, hP, hx⟩ :=
    memoir_polyfold_structure_sdlwQCU_low_uncond om J q sdlw_quarter_pos sdlw_quarter_pos
  exact ⟨by norm_num, A, hsm, G, hA, hG, h1, h313, hP, hx⟩

end Witness

end GWMemoir
