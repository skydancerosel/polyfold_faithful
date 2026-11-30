import GWMemoir.SaDiskLowCore
import GWMemoir.SaSepThm16

/-!
# Theorem 3.13 for two good families with shifts below 1 at a nodal point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 69–74), Theorem 2.57 (p. 58), Theorems 3.22 and 1.6, read
against the 2021 book, Properties (19.3); at the constant map `u ≡ q` from two spheres joined
at a node, `Q = E`.

The uniformizer construction `sdlCU h_x h_y` on `saUCat` has two good uniformizing families:
`saUUnif` on the full set `O` (small disk structure `D`) and `sdlUnif` on the full set `O''` of
the disk structure `D''` which shrinks the disks of `D` by `h_x > 0` at `x` and by `h_y > 0` at
`y`, with `h_x + h_y ≥ 1` (`GWMemoir.SaDiskLowCore`).  Either shift may be below 1.

* **`sdlCU_theorem_3_13_low`**: Theorem 3.13 for `sdlCU` and core-smoothness `saCCS`; the germ
  from `saUUnif` to `sdlUnif` is the change of parameters `(a, v) ↦ (α_h(a), η'(a, v))`,
  `h = (h_x + h_y)/2`, with `η'` given by Theorem 2.57 for the node pairs read through the
  weight `μ` (`GWMemoir.sdlSH`); the one back is `(a'', v') ↦ (A_h(a''), ζ(a'', v'))`.
* **`sdlCU_germ_eq`**: every transition germ from `saUUnif` to `sdlUnif` is the change of
  parameters on its domain.
* `sdlCU_theorem_3_22`, `sdlCU_theorem_1_6_sc_low`, **`memoir_polyfold_structure_sdlCU_low`**.
* **`sdlCU_theorem_3_13_low_uncond`**: the witness, for every `ω`, `J`, `q` and `h_x, h_y > 0`
  with `h_x + h_y ≥ 1`, with a point of `O` where the transition moves the parameter;
  **`sdlCU_theorem_3_13_low_uncond_half_one`** at `h_x = 1/2`, `h_y = 1`, and
  **`sdlCU_theorem_3_13_low_uncond_half_threeQuarters`** at `h_x = 1/2`, `h_y = 3/4`.

## Readings

* The name carries the suffix `_low`: the second family is the one of the disks shrunk by
  `h_x` and `h_y`, either below 1, with its node pairs read from the section through the weight
  `μ_h = 1/(β(s) + β(h - s))` (see `GWMemoir.SaDiskLowPair`).
* The condition `h_x + h_y ≥ 1` is the one under which the inverse change of parameters is
  built (`GWMemoir.SaDiskLowInv`): the two shifts compose to the shift by `H = h_x + h_y` on
  both ends, and the stored node pairs of `D` are recovered for `H ≥ 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck Trans257

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Two

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {hx hy : ℝ} (hx0 : 0 < hx)
  (hy0 : 0 < hy) (hH1 : 1 ≤ hx + hy)

local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => sdlUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1
local notation "FD" => sdlFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0
local notation "FW" => sdlFwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ
local notation "BW" => sdlBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** (2021 Definition 19.1.3):
`F(α) = {saUUnif} ∪ {sdlUnif | α in its image}`. -/
def sdlCU : (CC).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saUObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => sdlCU om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1

theorem sdlCU_cases {Ψ : (CC).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saUUnif` of the construction. -/
def sdlCU0 : (UU).Unif :=
  ⟨Ψ₀, saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `sdlUnif` of the disks with unequal scalings in the construction. -/
def sdlCU1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (sdlCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saUUnif`. -/
theorem sdlCU_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

/-- The germ from `saUUnif` to `sdlUnif`. -/
theorem sdlCU_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saC_obj_tgt e
  have hsrc : e.src = BW e.tgt :=
    ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine saC_germ_of_diffeo (UU) e isOpen_sdlFwdDom (hsrc ▸ sdlBwd_mem e.tgt)
    (f := FW) (g := BW) (fun x hx => ?_) ?_
  · change saUObjC h1 (BW (FW x)).down = saUObjC h1 x.down
    rw [sdlBwd_sdlFwd hx]
  · change (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdlPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ) (FW)
        (BW) FD (FW '' FD)
    rw [sdlFwd_image]
    exact sdlFwd_isScDiffeoOn

/-- The germ from `sdlUnif` to `saUUnif`. -/
theorem sdlCU_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := BW)
    (g := FW) (fun x _ => rfl) ?_
  change (sdlPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ).IsScDiffeoOn
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (BW) (FW) univ
      (BW '' univ)
  rw [sdlBwd_image]
  exact sdlFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem sdlCU_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saC_trans_eq_of_src rfl
  have := hatGerm (saC_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and
`D''` shrunk by `h_x` at `x` and by `h_y` at `y`** (p. 70): every morphism `h ∈ M(Ψ, Ψ')`
between the families `saUUnif` (on the full set `O`) and `sdlUnif` (on the full set `O''`)
extends to a core-smooth transition germ, unique near `s(h)`; from `O` to `O''` it is
`(a, v) ↦ (α_h(a), η'(a, v))`, `h = (h_x + h_y)/2`. -/
theorem sdlCU_theorem_3_13_low : Theorem_3_13 (UU) (saCCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saC_germ_unique _ Ψ Ψ' e⟩
  rcases sdlCU_cases hx0 hy0 hH1 Ψ.2 with e0 | e0 <;>
    rcases sdlCU_cases hx0 hy0 hH1 Ψ'.2 with e1 | e1
  · exact sdlCU_germ_self hx0 hy0 hH1 Ψ Ψ' (e0.trans e1.symm) e
  · exact sdlCU_germ01 hx0 hy0 hH1 Ψ Ψ' e0 e1 e
  · exact sdlCU_germ10 hx0 hy0 hH1 Ψ Ψ' e0 e1 e
  · exact sdlCU_germ_self hx0 hy0 hH1 Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saUUnif` to `sdlUnif` is the change of parameters**
`(a, v) ↦ (α_h(a), η'(a, v))` on its domain, and its domain lies in `sdlFwdDom`. -/
theorem sdlCU_germ_eq {e : (sdlCU0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1).1.Trans
      (sdlCU1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1).1} {V : Set (ULift.{1} _)}
    {Φ} (hΦ : TransGerm (UU) (saCCS (UU))
      (sdlCU0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1)
      (sdlCU1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = FW x := by
  have key : ∀ x ∈ V, x = BW (Φ x).tgt := fun x hx => by
    have ht := saC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ sdlBwd_mem _, fun x hx => ?_⟩
  exact (sdlFwd_sdlBwd _).symm.trans (congrArg (FW) (key x hx).symm)

theorem sdlCU_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases sdlCU_cases hx0 hy0 hH1 Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev sdlCUT : (UU).TransitionData :=
  gwTransitionData (sdlCU_theorem_3_13_low hx0 hy0 hH1) (saC_csClosed _)
    (sdlCU_pointFinite hx0 hy0 hH1)

theorem sdlCU_metrizable (T : (UU).TransitionData) :
    @TopologicalSpace.MetrizableSpace _
      ((basicOf (UU) T).natTop (sdlCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG
        hβ h1 hx0 hy0 hH1)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective
    (sdlCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1)
    (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saU_surjective_π

/-- **Memoir Theorem 3.22 for the two families** (properness (v1) of Definition 19.4.1), for
every transition data. -/
theorem sdlCU_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two
      (sdlCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1)).2
    (((basicOf (UU) T).proposition_19_4_7
      (sdlCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1)).1
        (sdlCU_metrizable hx0 hy0 hH1 T)).1

/-- **Memoir Theorem 1.6, second countability, for the construction with the two families**,
for every transition data. -/
theorem sdlCU_theorem_1_6_sc_low (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T
      (sdlCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1) :=
  saSep_secondCountable (UU) T _ (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (Or.inl rfl) (sdlCU_metrizable hx0 hy0 hH1 T)

theorem sdlCU_tangentFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases sdlCU_cases hx0 hy0 hH1 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem sdlCU_locallyFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases sdlCU_cases hx0 hy0 hH1 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the construction with the two families** (`O` and the
full set `O''` of the disks with unequal scalings), with no named proposition: all the hypotheses
of `memoir_polyfold_structure` hold; `Z` is metrizable, with (ZHOU), effective, with its
polyfold class. -/
theorem memoir_polyfold_structure_sdlCU_low :
    SaSepPolyfold (UU) (sdlCUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1)
      (sdlCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1) :=
  memoir_polyfold_structure
    (sdlCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0 hH1)
    (sdlCU_theorem_3_13_low hx0 hy0 hH1) (saC_csClosed _) (sdlCU_pointFinite hx0 hy0 hH1)
    (sdlCU_theorem_3_22 hx0 hy0 hH1 _) (sdlCU_theorem_1_6_sc_low hx0 hy0 hH1 _)
    (sdlCU_tangentFaithful hx0 hy0 hH1) (sdlCU_locallyFaithful hx0 hy0 hH1)

end Two

/-! ## Witnesses -/

section Witness

/-- **Witness**: for every `ω`, `J`, `q` and `h_x, h_y > 0` with `h_x + h_y ≥ 1`, with the
weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas with the standard
neck charts and all shifts `s₀ⱼ = 1` and gluing data such that, for the two families of the
disk structures `D` and `D''` (shrunk by `h_x` at `x` and by `h_y` at `y`), Theorem 3.13 holds
for `saCCS` with the closure properties and point-finiteness, Theorems 3.22 and 1.6 hold for
every transition data, `Z` has the polyfold structure, and there is a point of `O` with `a ≠ 0`
whose parameter the transition moves. -/
theorem sdlCU_theorem_3_13_low_uncond (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy)
    (hH1 : 1 ≤ hx + hy) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1)
        (saCCS _) ∧
      CSClosed (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1)
        (saCCS _) ∧
      PointFinite (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1) ∧
      (∀ T, Theorem_3_22 (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1) T) ∧
      (∀ T, Theorem_1_6_sc (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1) T
        (sdlCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1)) ∧
      SaSepPolyfold (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1)
        (sdlCUT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1)
        (sdlCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0 hH1) ∧
      ∃ x ∈ sdlFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff hx0 hy0,
        x.down.1.1 ≠ 0 ∧
        (sdlFwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0 hH1 Neck.isCutoff_stdCutoff
            x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  refine ⟨A, hsm, G, hA, hG, hs, sdlCU_theorem_3_13_low hx0 hy0 hH1, saC_csClosed _,
    sdlCU_pointFinite hx0 hy0 hH1, fun T => sdlCU_theorem_3_22 hx0 hy0 hH1 T,
    fun T => sdlCU_theorem_1_6_sc_low hx0 hy0 hH1 T,
    memoir_polyfold_structure_sdlCU_low om J hsm G _ _ _ hA _ _ hG _ hs hx0 hy0 hH1, ?_⟩
  set ε := sdgε2 hG hx hy with hε
  have hε0 : 0 < ε := sdlε2_pos hG hx0 hy0
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  let y : ULift.{1} (ScSplicing.core (sdlSplicing J hsm G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0 hH1
        Neck.isCutoff_stdCutoff)) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), hn, map_zero _⟩
  have hxD := sdlBwd_mem y
  have ha : (sdlBwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0 hH1 Neck.isCutoff_stdCutoff y).down.1.1 ≠
      0 :=
    h257_A_ne (sdl_h hx0 hy0) hne
  exact ⟨_, hxD, ha, sdlFwd_ne hxD ha⟩

/-- `h_x = 1/2`, `h_y = 1` satisfy `h_x + h_y ≥ 1`. -/
lemma sdl_hH_half_one : (1 : ℝ) ≤ 1 / 2 + 1 := by norm_num

/-- `h_x = 1/2`, `h_y = 3/4` satisfy `h_x + h_y ≥ 1`. -/
lemma sdl_hH_half_threeQuarters : (1 : ℝ) ≤ 1 / 2 + 3 / 4 := by norm_num

/-- **Witness with a shift below 1 and unequal scalings**: at `h_x = 1/2`, `h_y = 1`; all of
`sdlCU_theorem_3_13_low_uncond` holds with no condition left. -/
theorem sdlCU_theorem_3_13_low_uncond_half_one (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) :
    (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 1 ∧
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            one_half_pos zero_lt_one sdl_hH_half_one) (saCCS _) ∧
      SaSepPolyfold (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            one_half_pos zero_lt_one sdl_hH_half_one)
        (sdlCUT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            one_half_pos zero_lt_one sdl_hH_half_one)
        (sdlCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 one_half_pos zero_lt_one sdl_hH_half_one) ∧
      ∃ x ∈ sdlFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
            (one_half_pos : (0 : ℝ) < 1 / 2) zero_lt_one,
        x.down.1.1 ≠ 0 ∧
        (sdlFwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG one_half_pos zero_lt_one
            sdl_hH_half_one Neck.isCutoff_stdCutoff x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, hP, hx⟩ :=
    sdlCU_theorem_3_13_low_uncond om J q (one_half_pos : (0 : ℝ) < 1 / 2) zero_lt_one
      sdl_hH_half_one
  exact ⟨by norm_num, by norm_num, A, hsm, G, hA, hG, h1, h313, hP, hx⟩

/-- **Witness with both shifts below 1 and unequal scalings**: at `h_x = 1/2`, `h_y = 3/4`;
all of `sdlCU_theorem_3_13_low_uncond` holds with no condition left. -/
theorem sdlCU_theorem_3_13_low_uncond_half_threeQuarters (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) :
    (1 / 2 : ℝ) < 1 ∧ (3 / 4 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 3 / 4 ∧
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdlCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            one_half_pos (by norm_num : (0 : ℝ) < 3 / 4) sdl_hH_half_threeQuarters)
        (saCCS _) ∧
      ∃ x ∈ sdlFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
            (one_half_pos : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3 / 4),
        x.down.1.1 ≠ 0 ∧
        (sdlFwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG one_half_pos
            (by norm_num : (0 : ℝ) < 3 / 4) sdl_hH_half_threeQuarters
            Neck.isCutoff_stdCutoff x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, -, hx⟩ :=
    sdlCU_theorem_3_13_low_uncond om J q (one_half_pos : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 3 / 4) sdl_hH_half_threeQuarters
  exact ⟨by norm_num, by norm_num, by norm_num, A, hsm, G, hA, hG, h1, h313, hx⟩

end Witness

end GWMemoir
