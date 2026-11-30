import GWMemoir.SaDiskLowHCore
import GWMemoir.SaSepThm16

/-!
# Theorem 3.13 for two good families with shifts below 1, for every `h_x + h_y > 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 69–74), Theorem 2.57 (p. 58), Theorems 3.22 and 1.6, read
against the 2021 book, Properties (19.3); at the constant map `u ≡ q` from two spheres joined
at a node, `Q = E`.

The uniformizer construction `sdlwCU h_x h_y` on `saUCat` has two good uniformizing families:
`saUUnif` on the full set `O` (small disk structure `D`) and `sdlwUnif` on the full set `O''` of
the disk structure `D''` which shrinks the disks of `D` by `h_x > 0` at `x` and by `h_y > 0` at
`y` (`GWMemoir.SaDiskLowHCore`).  Both shifts may be below 1, and there is no condition on
`h_x + h_y`.

* **`sdlwCU_theorem_3_13_low`**: Theorem 3.13 for `sdlwCU` and core-smoothness `saCCS`; the germ
  from `saUUnif` to `sdlwUnif` is the change of parameters `(a, v) ↦ (α_h(a), η'(a, v))`,
  `h = (h_x + h_y)/2`, with `η'` given by Theorem 2.57 for the node pairs read through the
  weight `μ`; the one back is `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` (`GWMemoir.sdlwTr2`).
* **`sdlwCU_germ_eq`**: every transition germ from `saUUnif` to `sdlwUnif` is the change of
  parameters on its domain.
* `sdlwCU_theorem_3_22`, `sdlwCU_theorem_1_6_sc_low`, **`memoir_polyfold_structure_sdlwCU_low`**.
* **`sdlwCU_theorem_3_13_low_uncond`**: the witness, for every `ω`, `J`, `q` and `h_x, h_y > 0`,
  with a point of `O` where the transition moves the parameter;
  **`sdlwCU_theorem_3_13_low_uncond_quarter`** at `h_x = h_y = 1/4` (`h_x + h_y = 1/2`), and
  **`sdlwCU_theorem_3_13_low_uncond_quarter_half`** at `h_x = 1/4`, `h_y = 1/2`.

## Readings

* The node pairs of `D''` are read from the section through the weight `μ_h`
  (`GWMemoir.SaDiskLowPair`), and those of the disks shrunk by `h_x + h_y` at both nodal points
  through `μ_{h_x + h_y}` (`GWMemoir.SaDiskLowHPair`).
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
  (hy0 : 0 < hy)

local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => sdlwUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0
local notation "FD" => sdlFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx0 hy0
local notation "FW" => sdlwFwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
local notation "BW" => sdlwBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** (2021 Definition 19.1.3):
`F(α) = {saUUnif} ∪ {sdlwUnif | α in its image}`. -/
def sdlwCU : (CC).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saUObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => sdlwCU om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0

theorem sdlwCU_cases {Ψ : (CC).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saUUnif` of the construction. -/
def sdlwCU0 : (UU).Unif :=
  ⟨Ψ₀, saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `sdlwUnif` of the disks with unequal scalings in the construction. -/
def sdlwCU1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (sdlwCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saUUnif`. -/
theorem sdlwCU_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

/-- The germ from `saUUnif` to `sdlwUnif`. -/
theorem sdlwCU_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saC_obj_tgt e
  have hsrc : e.src = BW e.tgt :=
    ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine saC_germ_of_diffeo (UU) e isOpen_sdlFwdDom (hsrc ▸ sdlwBwd_mem e.tgt)
    (f := FW) (g := BW) (fun x hx => ?_) ?_
  · change saUObjC h1 (BW (FW x)).down = saUObjC h1 x.down
    rw [sdlwBwd_sdlwFwd hx]
  · change (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdlwPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) (FW)
        (BW) FD (FW '' FD)
    rw [sdlwFwd_image]
    exact sdlwFwd_isScDiffeoOn

/-- The germ from `sdlwUnif` to `saUUnif`. -/
theorem sdlwCU_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := BW)
    (g := FW) (fun x _ => rfl) ?_
  change (sdlwPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ).IsScDiffeoOn
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (BW) (FW) univ
      (BW '' univ)
  rw [sdlwBwd_image]
  exact sdlwFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem sdlwCU_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saC_trans_eq_of_src rfl
  have := hatGerm (saC_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and
`D''` shrunk by `h_x` at `x` and by `h_y` at `y`** (p. 70): every morphism `h ∈ M(Ψ, Ψ')`
between the families `saUUnif` (on the full set `O`) and `sdlwUnif` (on the full set `O''`)
extends to a core-smooth transition germ, unique near `s(h)`; from `O` to `O''` it is
`(a, v) ↦ (α_h(a), η'(a, v))`, `h = (h_x + h_y)/2`. -/
theorem sdlwCU_theorem_3_13_low : Theorem_3_13 (UU) (saCCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saC_germ_unique _ Ψ Ψ' e⟩
  rcases sdlwCU_cases hx0 hy0 Ψ.2 with e0 | e0 <;>
    rcases sdlwCU_cases hx0 hy0 Ψ'.2 with e1 | e1
  · exact sdlwCU_germ_self hx0 hy0 Ψ Ψ' (e0.trans e1.symm) e
  · exact sdlwCU_germ01 hx0 hy0 Ψ Ψ' e0 e1 e
  · exact sdlwCU_germ10 hx0 hy0 Ψ Ψ' e0 e1 e
  · exact sdlwCU_germ_self hx0 hy0 Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saUUnif` to `sdlwUnif` is the change of parameters**
`(a, v) ↦ (α_h(a), η'(a, v))` on its domain, and its domain lies in `sdlFwdDom`. -/
theorem sdlwCU_germ_eq {e : (sdlwCU0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).1.Trans
      (sdlwCU1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0).1} {V : Set (ULift.{1} _)}
    {Φ} (hΦ : TransGerm (UU) (saCCS (UU))
      (sdlwCU0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)
      (sdlwCU1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = FW x := by
  have key : ∀ x ∈ V, x = BW (Φ x).tgt := fun x hx => by
    have ht := saC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ sdlwBwd_mem _, fun x hx => ?_⟩
  exact (sdlwFwd_sdlwBwd _).symm.trans (congrArg (FW) (key x hx).symm)

theorem sdlwCU_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases sdlwCU_cases hx0 hy0 Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev sdlwCUT : (UU).TransitionData :=
  gwTransitionData (sdlwCU_theorem_3_13_low hx0 hy0) (saC_csClosed _)
    (sdlwCU_pointFinite hx0 hy0)

theorem sdlwCU_metrizable (T : (UU).TransitionData) :
    @TopologicalSpace.MetrizableSpace _
      ((basicOf (UU) T).natTop (sdlwCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG
        hβ h1 hx0 hy0)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective
    (sdlwCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)
    (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saU_surjective_π

/-- **Memoir Theorem 3.22 for the two families** (properness (v1) of Definition 19.4.1), for
every transition data. -/
theorem sdlwCU_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two
      (sdlwCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)).2
    (((basicOf (UU) T).proposition_19_4_7
      (sdlwCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)).1
        (sdlwCU_metrizable hx0 hy0 T)).1

/-- **Memoir Theorem 1.6, second countability, for the construction with the two families**,
for every transition data. -/
theorem sdlwCU_theorem_1_6_sc_low (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T
      (sdlwCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0) :=
  saSep_secondCountable (UU) T _ (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (Or.inl rfl) (sdlwCU_metrizable hx0 hy0 T)

theorem sdlwCU_tangentFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases sdlwCU_cases hx0 hy0 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem sdlwCU_locallyFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases sdlwCU_cases hx0 hy0 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the construction with the two families** (`O` and the
full set `O''` of the disks with unequal scalings), with no named proposition: all the hypotheses
of `memoir_polyfold_structure` hold; `Z` is metrizable, with (ZHOU), effective, with its
polyfold class. -/
theorem memoir_polyfold_structure_sdlwCU_low :
    SaSepPolyfold (UU) (sdlwCUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)
      (sdlwCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0) :=
  memoir_polyfold_structure
    (sdlwCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx0 hy0)
    (sdlwCU_theorem_3_13_low hx0 hy0) (saC_csClosed _) (sdlwCU_pointFinite hx0 hy0)
    (sdlwCU_theorem_3_22 hx0 hy0 _) (sdlwCU_theorem_1_6_sc_low hx0 hy0 _)
    (sdlwCU_tangentFaithful hx0 hy0) (sdlwCU_locallyFaithful hx0 hy0)

end Two

/-! ## Witnesses -/

section Witness

/-- **Witness**: for every `ω`, `J`, `q` and `h_x, h_y > 0`, with the weights
 `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas with the standard
neck charts and all shifts `s₀ⱼ = 1` and gluing data such that, for the two families of the
disk structures `D` and `D''` (shrunk by `h_x` at `x` and by `h_y` at `y`), Theorem 3.13 holds
for `saCCS` with the closure properties and point-finiteness, Theorems 3.22 and 1.6 hold for
every transition data, `Z` has the polyfold structure, and there is a point of `O` with `a ≠ 0`
whose parameter the transition moves. -/
theorem sdlwCU_theorem_3_13_low_uncond (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0)
        (saCCS _) ∧
      CSClosed (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0)
        (saCCS _) ∧
      PointFinite (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0) ∧
      (∀ T, Theorem_3_22 (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0) T) ∧
      (∀ T, Theorem_1_6_sc (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0) T
        (sdlwCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0)) ∧
      SaSepPolyfold (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0)
        (sdlwCUT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx0 hy0)
        (sdlwCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx0 hy0) ∧
      ∃ x ∈ sdlFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff hx0 hy0,
        x.down.1.1 ≠ 0 ∧
        (sdlwFwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0 Neck.isCutoff_stdCutoff
            x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  refine ⟨A, hsm, G, hA, hG, hs, sdlwCU_theorem_3_13_low hx0 hy0, saC_csClosed _,
    sdlwCU_pointFinite hx0 hy0, fun T => sdlwCU_theorem_3_22 hx0 hy0 T,
    fun T => sdlwCU_theorem_1_6_sc_low hx0 hy0 T,
    memoir_polyfold_structure_sdlwCU_low om J hsm G _ _ _ hA _ _ hG _ hs hx0 hy0, ?_⟩
  set ε := sdgε2 hG hx hy with hε
  have hε0 : 0 < ε := sdlε2_pos hG hx0 hy0
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  let y : ULift.{1} (ScSplicing.core (sdlwSplicing J hsm G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0
        Neck.isCutoff_stdCutoff)) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), hn, map_zero _⟩
  have hxD := sdlwBwd_mem y
  have ha : (sdlwBwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0 Neck.isCutoff_stdCutoff y).down.1.1 ≠
      0 :=
    h257_A_ne (sdl_h hx0 hy0) hne
  exact ⟨_, hxD, ha, sdlwFwd_ne hxD ha⟩

/-- `0 < 1/4`. -/
lemma sdlw_quarter_pos : (0 : ℝ) < 1 / 4 := by norm_num

/-- **Witness with both shifts below 1 and `h_x + h_y < 1`**: at `h_x = h_y = 1/4`; all of
`sdlwCU_theorem_3_13_low_uncond` holds with no condition left. -/
theorem sdlwCU_theorem_3_13_low_uncond_quarter (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) :
    (1 / 4 : ℝ) + 1 / 4 < 1 ∧
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            sdlw_quarter_pos sdlw_quarter_pos) (saCCS _) ∧
      SaSepPolyfold (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            sdlw_quarter_pos sdlw_quarter_pos)
        (sdlwCUT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            sdlw_quarter_pos sdlw_quarter_pos)
        (sdlwCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 sdlw_quarter_pos sdlw_quarter_pos) ∧
      ∃ x ∈ sdlFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
            sdlw_quarter_pos sdlw_quarter_pos,
        x.down.1.1 ≠ 0 ∧
        (sdlwFwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG sdlw_quarter_pos sdlw_quarter_pos
            Neck.isCutoff_stdCutoff x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, hP, hx⟩ :=
    sdlwCU_theorem_3_13_low_uncond om J q sdlw_quarter_pos sdlw_quarter_pos
  exact ⟨by norm_num, A, hsm, G, hA, hG, h1, h313, hP, hx⟩

/-- **Witness with unequal shifts below 1 and `h_x + h_y < 1`**: at `h_x = 1/4`, `h_y = 1/2`;
Theorem 3.13 holds and the transition moves the parameter of a point of `O`. -/
theorem sdlwCU_theorem_3_13_low_uncond_quarter_half (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) :
    (1 / 4 : ℝ) + 1 / 2 < 1 ∧ (1 / 4 : ℝ) ≠ 1 / 2 ∧
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdlwCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            sdlw_quarter_pos one_half_pos) (saCCS _) ∧
      ∃ x ∈ sdlFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
            sdlw_quarter_pos (one_half_pos : (0 : ℝ) < 1 / 2),
        x.down.1.1 ≠ 0 ∧
        (sdlwFwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG sdlw_quarter_pos one_half_pos
            Neck.isCutoff_stdCutoff x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, -, hx⟩ :=
    sdlwCU_theorem_3_13_low_uncond om J q sdlw_quarter_pos (one_half_pos : (0 : ℝ) < 1 / 2)
  exact ⟨by norm_num, by norm_num, A, hsm, G, hA, hG, h1, h313, hx⟩

end Witness

end GWMemoir
