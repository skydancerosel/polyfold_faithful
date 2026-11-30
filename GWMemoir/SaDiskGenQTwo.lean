import GWMemoir.SaDiskGenQ
import GWMemoir.SaQTwo

/-!
# Theorem 3.13 for disks with unequal scalings at the two nodal points on `O_q`, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 69–74), Theorem 2.57 (p. 58), Theorems 3.22, 1.6 and 1.10,
read against the 2021 book, Properties (19.3), Definition 19.4.1 and Theorems 19.2.2, 19.5.3;
at the constant map `u ≡ q` from two spheres joined at a node into a finite-dimensional
manifold `Q` with a symplectic form `ω`, read in the chart at `q`.

The uniformizer construction `sdgQCU h_x h_y` on `saQCat` has two good uniformizing families:
`saQUnif` on `O_q` (small disk structure `D`) and `sdgQUnif` on `O''_q` (the disk structure
`D''` which shrinks the disks of `D` by `h_x ≥ 1` at `x` and by `h_y ≥ 1` at `y`,
`GWMemoir.SaDiskGenQ`).  It is the construction `sdgCU` of `GWMemoir.SaCoreGenTwo` for
`Q = E`, on the points whose sections stay in the chart at `q`.

* **`sdgQCU_theorem_3_13_gen`**: Theorem 3.13 for `sdgQCU` and core-smoothness `saQCS`; the
  germ from `saQUnif` to `sdgQUnif` is the change of parameters
  `(a, v) ↦ (α_h(a), η'(a, v))`, `h = (h_x + h_y)/2`, on `sdgQFwdDom`, the one back is
  `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` on `O''_q`.
* **`sdgQCU_germ_eq`**: every transition germ from `saQUnif` to `sdgQUnif` is the change of
  parameters on its domain.
* `sdgQCU_theorem_3_22`, `sdgQCU_theorem_1_6_sc_gen` (every transition data),
  **`memoir_polyfold_structure_sdgQCU_gen`**, **`memoir_theorem_1_10_sdgQCU_gen`**.
* **`memoir_polyfold_structure_sdgQCU_gen_uncond`**: the witness, for every `ω` on `Q`, `J`,
  `q` and `h_x, h_y ≥ 1`, with a point of `O_q` where the transition moves the parameter;
  **`memoir_polyfold_structure_sdgQCU_gen_uncond_one_two`**: at `h_x = 1`, `h_y = 2`.

## Readings

* The suffix `_gen` follows `sdgCU_theorem_3_13_gen`.
* The change of parameters changes the section, so `O''_q` is cut out of `O''` by the smaller
  ball `|a''| < ρ_B`, `‖v'‖ < r_q / ((K + 1)(C_B + 1))`, and the domain of the change of
  parameters in `O_q` by `‖η'(a, v)‖ < r_q / ((K + 1)(C_B + 1))`; the constants are those of the
  linear bounds of `GWMemoir.SaDiskGenQBound`.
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
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {hx hy : ℝ} (hx1 : 1 ≤ hx)
  (hy1 : 1 ≤ hy)

local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => sdgQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1
local notation "FD" => sdgQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** on `O_q` and `O''_q` (2021
Definition 19.1.3): `F(α) = {saQUnif} ∪ {sdgQUnif | α in its image}`. -/
def sdgQCU : (CQ).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saQObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => sdgQCU om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1

theorem sdgQCU_cases {Ψ : (CQ).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saQUnif` of the construction. -/
def sdgQCU0 : (UU).Unif :=
  ⟨Ψ₀, saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `sdgQUnif` of the disks with unequal scalings in the construction. -/
def sdgQCU1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (sdgQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saQUnif`. -/
theorem sdgQCU_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

local notation "hBQ" =>
  sdgQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1

/-- The germ from `saQUnif` to `sdgQUnif`. -/
theorem sdgQCU_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁)
    (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saQC_obj_tgt e
  have hsrc : e.src = sdgQBwd hx1 hy1 e.tgt :=
    ULift.ext _ _ (saQObjC_injective h1 ht).symm
  refine saQC_germ_of_diffeo (UU) e
    (isOpen_sdgQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1) (hsrc ▸ sdgQBwd_mem e.tgt)
    (f := sdgQFwd hx1 hy1) (g := sdgQBwd hx1 hy1) (fun x hx => ?_) ?_
  · change saQObjC h1 (sdgQBwd hx1 hy1 (sdgQFwd hx1 hy1 x)).down = saQObjC h1 x.down
    rw [sdgQBwd_sdgQFwd hx]
  · change (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdgQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1) (sdgQFwd hx1 hy1)
        (sdgQBwd hx1 hy1) FD
      (sdgQFwd hx1 hy1 '' FD)
    rw [sdgQFwd_image]
    exact sdgQFwd_isScDiffeoOn

/-- The germ from `sdgQUnif` to `saQUnif`. -/
theorem sdgQCU_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀)
    (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saQC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := sdgQBwd hx1 hy1)
    (g := sdgQFwd hx1 hy1) (fun x _ => rfl) ?_
  change (sdgQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1).IsScDiffeoOn
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (sdgQBwd hx1 hy1) (sdgQFwd hx1 hy1) univ
    (sdgQBwd hx1 hy1 '' univ)
  rw [sdgQBwd_image]
  exact sdgQFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem sdgQCU_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saQ_trans_eq_of_src rfl
  have := hatGerm (saQ_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and `D''`, target
`Q`** (p. 70): every morphism `h ∈ M(Ψ, Ψ')` between `saQUnif` (on `O_q`) and `sdgQUnif` (on
`O''_q`) extends to a core-smooth transition germ, unique near `s(h)`; from `O_q` to `O''_q`
it is `(a, v) ↦ (α_h(a), η'(a, v))`. -/
theorem sdgQCU_theorem_3_13_gen : Theorem_3_13 (UU) (saQCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saQ_germ_unique _ Ψ Ψ' e⟩
  rcases sdgQCU_cases hx1 hy1 Ψ.2 with e0 | e0 <;> rcases sdgQCU_cases hx1 hy1 Ψ'.2 with e1 | e1
  · exact sdgQCU_germ_self hx1 hy1 Ψ Ψ' (e0.trans e1.symm) e
  · exact sdgQCU_germ01 hx1 hy1 Ψ Ψ' e0 e1 e
  · exact sdgQCU_germ10 hx1 hy1 Ψ Ψ' e0 e1 e
  · exact sdgQCU_germ_self hx1 hy1 Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saQUnif` to `sdgQUnif` is the change of parameters**
`(a, v) ↦ (α_h(a), η'(a, v))` on its domain, and its domain lies in `sdgQFwdDom`. -/
theorem sdgQCU_germ_eq {e : (sdgQCU0 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).1.Trans
      (sdgQCU1 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).1} {V : Set (ULift.{1} _)} {Φ}
    (hΦ : TransGerm (UU) (saQCS (UU)) (sdgQCU0 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)
      (sdgQCU1 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = sdgQFwd hx1 hy1 x := by
  have key : ∀ x ∈ V, x = sdgQBwd hx1 hy1 (Φ x).tgt := fun x hx => by
    have ht := saQC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saQObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ sdgQBwd_mem _, fun x hx => ?_⟩
  exact (sdgQFwd_sdgQBwd _).symm.trans (congrArg (sdgQFwd hx1 hy1) (key x hx).symm)

theorem sdgQCU_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases sdgQCU_cases hx1 hy1 Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev sdgQCUT : (UU).TransitionData :=
  gwTransitionData (sdgQCU_theorem_3_13_gen hx1 hy1) (saQ_csClosed _)
    (sdgQCU_pointFinite hx1 hy1)

theorem sdgQCU_metrizable (T : (UU).TransitionData) :
    @MetrizableSpace _ ((basicOf (UU) T).natTop (hBQ)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective (hBQ)
    (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saQ_surjective_π

/-- **Memoir Theorem 3.22 for the two families on `O_q`** (properness (v1) of Definition
19.4.1), for every transition data. -/
theorem sdgQCU_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two (hBQ)).2
    (((basicOf (UU) T).proposition_19_4_7 (hBQ)).1 (sdgQCU_metrizable hx1 hy1 T)).1

/-- **Memoir Theorem 1.6, second countability, for the two families on `O_q`**, for every
transition data: `Z` is the continuous image of the second countable `O_q` and metrizable. -/
theorem sdgQCU_theorem_1_6_sc_gen (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T (hBQ) := by
  let _ := (basicOf (UU) T).natTop (hBQ)
  have := sdgQCU_metrizable hx1 hy1 T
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

theorem sdgQCU_tangentFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases sdgQCU_cases hx1 hy1 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem sdgQCU_locallyFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases sdgQCU_cases hx1 hy1 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the two families on `O_q`, target `Q`**, with no named
proposition (memoir Theorem 1.6 through `memoir_polyfold_structure`): Proposition 3.10,
Theorem 3.13 for `saQCS` (with the transition of the disks with unequal scalings), `CSClosed`,
`PointFinite`, Theorems 3.22 and 1.6 (second countability), and the faithfulness of the
actions hold; `Z` is metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_sdgQCU_gen :
    SaSepPolyfold (UU) (sdgQCUT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1) (hBQ) :=
  memoir_polyfold_structure (hBQ) (sdgQCU_theorem_3_13_gen hx1 hy1) (saQ_csClosed _)
    (sdgQCU_pointFinite hx1 hy1) (sdgQCU_theorem_3_22 hx1 hy1 _)
    (sdgQCU_theorem_1_6_sc_gen hx1 hy1 _)
    (sdgQCU_tangentFaithful hx1 hy1) (sdgQCU_locallyFaithful hx1 hy1)

end Two

/-! ## 2. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1) {hx hy : ℝ} (hx1 : 1 ≤ hx)
  (hy1 : 1 ≤ hy)

/-- The GCT `Z` for the two families on `O_q` (Theorem 19.5.3 (1)). -/
abbrev sdgQCUGCT : GCT.{1} :=
  gwGCT (sdgQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)
    (sdgQCU_theorem_3_13_gen hx1 hy1) (saQ_csClosed _) (sdgQCU_pointFinite hx1 hy1)
    (sdgQCU_theorem_3_22 hx1 hy1 _) (sdgQCU_theorem_1_6_sc_gen hx1 hy1 _)

/-- The polyfold construction of `Z` for the two families on `O_q` (Theorem 19.5.3 (2)). -/
abbrev sdgQCUPC :
    (sdgQCUGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).PolyfoldConstruction :=
  gwPolyfoldConstruction
    (sdgQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)
    (sdgQCU_theorem_3_13_gen hx1 hy1) (saQ_csClosed _) (sdgQCU_pointFinite hx1 hy1)
    (sdgQCU_theorem_3_22 hx1 hy1 _) (sdgQCU_theorem_1_6_sc_gen hx1 hy1 _)

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1}

/-- **Memoir Theorem 1.10 for the two families on `O_q`, target `Q`** (p. 7): for every vector
bundle GCT `V` over `Z` with strong bundle uniformizers satisfying Proposition 3.39 and
`HasBundleUniformizers`, there is the strong polyfold bundle `W → Z` of the book, the same for
every covering family. -/
theorem memoir_theorem_1_10_sdgQCU_gen
    {V : (sdgQCUGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction
      (sdgQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1))
    (h339 : Proposition_3_39 Fb) (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (sdgQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).IsZhou)
      (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (sdgQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ
          (isEffective_toPolyfoldConstruction _ (sdgQCU_locallyFaithful hx1 hy1)) _ c :=
  memoir_theorem_1_10 (sdgQCU_tangentFaithful hx1 hy1) (sdgQCU_locallyFaithful hx1 hy1)
    Fb h339 hF.onClasses

end Bundle

/-! ## 3. Witnesses -/

section Witness

/-- **Witness for the two families on `O_q`, target `Q`**: for every symplectic form `ω` on
`Q`, every almost complex structure `J` on `E`, every `q ∈ Q` and all `h_x, h_y ≥ 1`, with the
weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas at `φ_q(q)` with the
standard neck charts and all shifts `s₀ⱼ = 1` and gluing data such that, for the two families of
the disk structures `D` and `D''`, Theorem 3.13 holds for `saQCS` with `CSClosed` and
`PointFinite`, Theorems 3.22 and 1.6 hold for every transition data, `Z` has the polyfold
structure, and there is a point of `O_q` with `a ≠ 0` in the domain of the change of parameters
whose parameter it moves. -/
theorem memoir_polyfold_structure_sdgQCU_gen_uncond (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E E) (q : Q) {hx hy : ℝ} (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdgQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1) (saQCS _) ∧
      CSClosed (sdgQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1)
        (saQCS _) ∧
      PointFinite (sdgQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1) ∧
      (∀ T, Theorem_3_22 (sdgQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1) T) ∧
      (∀ T, Theorem_1_6_sc (sdgQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1) T
        (sdgQCU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1)) ∧
      SaSepPolyfold
        (sdgQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1)
        (sdgQCUT om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1)
        (sdgQCU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1) ∧
      ∃ x ∈ sdgQFwdDom q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff hx1 hy1,
        x.down.1.1 ≠ 0 ∧ (sdgQFwd hx1 hy1 x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ :=
    saU_exists_glueAtlas_one (E := E) (nodeQ_c (E := E) q)
  refine ⟨A, hsm, G, hA, hG, hs, sdgQCU_theorem_3_13_gen hx1 hy1, saQ_csClosed _,
    sdgQCU_pointFinite hx1 hy1, fun T => sdgQCU_theorem_3_22 hx1 hy1 T,
    fun T => sdgQCU_theorem_1_6_sc_gen hx1 hy1 T,
    memoir_polyfold_structure_sdgQCU_gen om q J hsm G _ _ _ hA _ _ hG _ hs hx1 hy1, ?_⟩
  set ε := min (sdgε2 hG hx hy) (sdgρB J hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx1 hy1
      Neck.isCutoff_stdCutoff) with hε
  have hε0 : 0 < ε := lt_min (sdgε2_pos hG hx1 hy1) (sdgρB_pos J hsm G _ _ _ hA _ _ hG hx1 hy1 _)
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  have hr : ‖(0 : (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0)‖ <
      sdgQRad q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff hx1 hy1 := by
    rw [norm_zero]
    exact sdgQRad_pos q J hsm G _ _ _ hA _ _ hG _ hx1 hy1
  let y : ULift.{1} (sdgQCoreSet q J hsm G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
        Neck.isCutoff_stdCutoff hx1 hy1) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), ⟨hn.trans_le (min_le_left _ _), map_zero _⟩,
      hn.trans_le (min_le_right _ _), hr⟩
  have hxD := sdgQBwd_mem y
  have ha : (sdgQBwd hx1 hy1 y).down.1.1 ≠ 0 := h257_A_ne (sdg_h hx1 hy1) hne
  exact ⟨_, hxD, ha, sdgQFwd_ne hxD ha⟩

/-- **Witness on `O_q` with unequal scalings**: at `h_x = 1`, `h_y = 2`, all of
`memoir_polyfold_structure_sdgQCU_gen_uncond` holds with no condition left. -/
theorem memoir_polyfold_structure_sdgQCU_gen_uncond_one_two (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E E) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdgQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 (le_refl (1 : ℝ)) one_le_two) (saQCS _) ∧
      SaSepPolyfold
        (sdgQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            (le_refl (1 : ℝ)) one_le_two)
        (sdgQCUT om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            (le_refl (1 : ℝ)) one_le_two)
        (sdgQCU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 (le_refl (1 : ℝ)) one_le_two) ∧
      ∃ x ∈ sdgQFwdDom q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
            (le_refl (1 : ℝ)) one_le_two,
        x.down.1.1 ≠ 0 ∧
          (sdgQFwd (le_refl (1 : ℝ)) one_le_two x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, hP, hx⟩ :=
    memoir_polyfold_structure_sdgQCU_gen_uncond om J q (le_refl (1 : ℝ)) one_le_two
  exact ⟨A, hsm, G, hA, hG, h1, h313, hP, hx⟩

end Witness

end GWMemoir
