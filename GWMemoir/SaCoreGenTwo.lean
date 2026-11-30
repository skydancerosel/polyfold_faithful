import GWMemoir.SaCoreGen
import GWMemoir.SaSepThm16

/-!
# Theorem 3.13 for two good families with unequal scalings at the two nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 69–74), Theorem 2.57 (p. 58), Theorems 3.22 and 1.6, read
against the 2021 book, Properties (19.3); at the constant map `u ≡ q` from two spheres joined
at a node, `Q = E`.

The uniformizer construction `sdgCU h_x h_y` on `saUCat` has two good uniformizing families:
`saUUnif` on the full set `O` (small disk structure `D`) and `sdgUnif` on the full set `O''` of
the disk structure `D''` which shrinks the disks of `D` by `h_x ≥ 1` at `x` and by `h_y ≥ 1`
at `y` (`GWMemoir.SaCoreGen`).

* **`sdgCU_theorem_3_13_gen`**: Theorem 3.13 for `sdgCU` and core-smoothness `saCCS`; the germ
  from `saUUnif` to `sdgUnif` is the change of parameters `(a, v) ↦ (α_h(a), η'(a, v))`,
  `h = (h_x + h_y)/2`, with `η'` given by Theorem 2.57; the one back is
  `(a'', v') ↦ (A_h(a''), ζ(a'', v'))`.
* **`sdgCU_germ_eq`**: every transition germ from `saUUnif` to `sdgUnif` is the change of
  parameters on its domain.
* `sdgCU_theorem_3_22`, `sdgCU_theorem_1_6_sc_gen`, **`memoir_polyfold_structure_sdgCU_gen`**.
* **`sdgCU_theorem_3_13_gen_uncond`**: the witness, for every `ω`, `J`, `q` and `h_x, h_y ≥ 1`,
  with a point of `O` where the transition moves the parameter;
  **`sdgCU_theorem_3_13_gen_uncond_one_two`**: at `h_x = 1`, `h_y = 2`.

## Readings

* The name carries the suffix `_gen`: the second family is the one of the disks shrunk by
  `h_x` and `h_y`, with its objects represented on `S_{A_h(a'')}` through the inverse
  transition (see `GWMemoir.SaCoreGen`).
* The class of disk structures is the one of the real scalings `z ↦ e^{-2πh_x} z`,
  `w ↦ e^{-2πh_y} w` of the holomorphic coordinates at the two nodal points with
  `h_x, h_y ≥ 1`.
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
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {hx hy : ℝ} (hx1 : 1 ≤ hx)
  (hy1 : 1 ≤ hy)

local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => sdgUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1
local notation "FD" => sdgFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1
local notation "FW" => sdgFwd J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "BW" => sdgBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** (2021 Definition 19.1.3):
`F(α) = {saUUnif} ∪ {sdgUnif | α in its image}`. -/
def sdgCU : (CC).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saUObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => sdgCU om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1

theorem sdgCU_cases {Ψ : (CC).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saUUnif` of the construction. -/
def sdgCU0 : (UU).Unif :=
  ⟨Ψ₀, saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `sdgUnif` of the disks with unequal scalings in the construction. -/
def sdgCU1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (sdgCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saUUnif`. -/
theorem sdgCU_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

/-- The germ from `saUUnif` to `sdgUnif`. -/
theorem sdgCU_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saC_obj_tgt e
  have hsrc : e.src = BW e.tgt :=
    ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine saC_germ_of_diffeo (UU) e isOpen_sdgFwdDom (hsrc ▸ sdgBwd_mem e.tgt)
    (f := FW) (g := BW) (fun x hx => ?_) ?_
  · change saUObjC h1 (BW (FW x)).down = saUObjC h1 x.down
    rw [sdgBwd_sdgFwd hx]
  · change (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdgPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (FW)
        (BW) FD (FW '' FD)
    rw [sdgFwd_image]
    exact sdgFwd_isScDiffeoOn

/-- The germ from `sdgUnif` to `saUUnif`. -/
theorem sdgCU_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := BW)
    (g := FW) (fun x _ => rfl) ?_
  change (sdgPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).IsScDiffeoOn
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (BW) (FW) univ
      (BW '' univ)
  rw [sdgBwd_image]
  exact sdgFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem sdgCU_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saC_trans_eq_of_src rfl
  have := hatGerm (saC_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and
`D''` shrunk by `h_x` at `x` and by `h_y` at `y`** (p. 70): every morphism `h ∈ M(Ψ, Ψ')`
between the families `saUUnif` (on the full set `O`) and `sdgUnif` (on the full set `O''`)
extends to a core-smooth transition germ, unique near `s(h)`; from `O` to `O''` it is
`(a, v) ↦ (α_h(a), η'(a, v))`, `h = (h_x + h_y)/2`. -/
theorem sdgCU_theorem_3_13_gen : Theorem_3_13 (UU) (saCCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saC_germ_unique _ Ψ Ψ' e⟩
  rcases sdgCU_cases hx1 hy1 Ψ.2 with e0 | e0 <;>
    rcases sdgCU_cases hx1 hy1 Ψ'.2 with e1 | e1
  · exact sdgCU_germ_self hx1 hy1 Ψ Ψ' (e0.trans e1.symm) e
  · exact sdgCU_germ01 hx1 hy1 Ψ Ψ' e0 e1 e
  · exact sdgCU_germ10 hx1 hy1 Ψ Ψ' e0 e1 e
  · exact sdgCU_germ_self hx1 hy1 Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saUUnif` to `sdgUnif` is the change of parameters**
`(a, v) ↦ (α_h(a), η'(a, v))` on its domain, and its domain lies in `sdgFwdDom`. -/
theorem sdgCU_germ_eq {e : (sdgCU0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).1.Trans
      (sdgCU1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).1} {V : Set (ULift.{1} _)}
    {Φ} (hΦ : TransGerm (UU) (saCCS (UU))
      (sdgCU0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)
      (sdgCU1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = FW x := by
  have key : ∀ x ∈ V, x = BW (Φ x).tgt := fun x hx => by
    have ht := saC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ sdgBwd_mem _, fun x hx => ?_⟩
  exact (sdgFwd_sdgBwd _).symm.trans (congrArg (FW) (key x hx).symm)

theorem sdgCU_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases sdgCU_cases hx1 hy1 Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev sdgCUT : (UU).TransitionData :=
  gwTransitionData (sdgCU_theorem_3_13_gen hx1 hy1) (saC_csClosed _)
    (sdgCU_pointFinite hx1 hy1)

theorem sdgCU_metrizable (T : (UU).TransitionData) :
    @TopologicalSpace.MetrizableSpace _
      ((basicOf (UU) T).natTop (sdgCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG
        hβ h1 hx1 hy1)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective
    (sdgCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)
    (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saU_surjective_π

/-- **Memoir Theorem 3.22 for the two families** (properness (v1) of Definition 19.4.1), for
every transition data. -/
theorem sdgCU_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two
      (sdgCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)).2
    (((basicOf (UU) T).proposition_19_4_7
      (sdgCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)).1
        (sdgCU_metrizable hx1 hy1 T)).1

/-- **Memoir Theorem 1.6, second countability, for the construction with the two families**,
for every transition data. -/
theorem sdgCU_theorem_1_6_sc_gen (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T
      (sdgCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1) :=
  saSep_secondCountable (UU) T _ (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (Or.inl rfl) (sdgCU_metrizable hx1 hy1 T)

theorem sdgCU_tangentFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases sdgCU_cases hx1 hy1 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem sdgCU_locallyFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases sdgCU_cases hx1 hy1 ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the construction with the two families** (`O` and the
full set `O''` of the disks with unequal scalings), with no named proposition: all the hypotheses
of `memoir_polyfold_structure` hold; `Z` is metrizable, with (ZHOU), effective, with its
polyfold class. -/
theorem memoir_polyfold_structure_sdgCU_gen :
    SaSepPolyfold (UU) (sdgCUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)
      (sdgCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1) :=
  memoir_polyfold_structure
    (sdgCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1)
    (sdgCU_theorem_3_13_gen hx1 hy1) (saC_csClosed _) (sdgCU_pointFinite hx1 hy1)
    (sdgCU_theorem_3_22 hx1 hy1 _) (sdgCU_theorem_1_6_sc_gen hx1 hy1 _)
    (sdgCU_tangentFaithful hx1 hy1) (sdgCU_locallyFaithful hx1 hy1)

end Two

/-! ## Witnesses -/

section Witness

/-- **Witness**: for every `ω`, `J`, `q` and `h_x, h_y ≥ 1`, with the weights
`δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas with the standard neck charts
and all shifts `s₀ⱼ = 1` and gluing data such that, for the two families of the disk structures
`D` and `D''` (shrunk by `h_x` at `x` and by `h_y` at `y`), Theorem 3.13 holds for `saCCS` with
the closure properties and point-finiteness, Theorems 3.22 and 1.6 hold for every transition
data, `Z` has the polyfold structure, and there is a point of `O` with `a ≠ 0` whose parameter
the transition moves. -/
theorem sdgCU_theorem_3_13_gen_uncond (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) {hx hy : ℝ} (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdgCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1)
        (saCCS _) ∧
      CSClosed (sdgCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1)
        (saCCS _) ∧
      PointFinite (sdgCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1) ∧
      (∀ T, Theorem_3_22 (sdgCU om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1) T) ∧
      (∀ T, Theorem_1_6_sc (sdgCU om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1) T
        (sdgCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1)) ∧
      SaSepPolyfold (sdgCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1)
        (sdgCUT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hx1 hy1)
        (sdgCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hx1 hy1) ∧
      ∃ x ∈ sdgFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff hx1 hy1,
        x.down.1.1 ≠ 0 ∧
        (sdgFwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx1 hy1 Neck.isCutoff_stdCutoff
            x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  refine ⟨A, hsm, G, hA, hG, hs, sdgCU_theorem_3_13_gen hx1 hy1, saC_csClosed _,
    sdgCU_pointFinite hx1 hy1, fun T => sdgCU_theorem_3_22 hx1 hy1 T,
    fun T => sdgCU_theorem_1_6_sc_gen hx1 hy1 T,
    memoir_polyfold_structure_sdgCU_gen om J hsm G _ _ _ hA _ _ hG _ hs hx1 hy1, ?_⟩
  set ε := sdgε2 hG hx hy with hε
  have hε0 : 0 < ε := sdgε2_pos hG hx1 hy1
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  let y : ULift.{1} (ScSplicing.core (sdgSplicing J hsm G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx1 hy1
        Neck.isCutoff_stdCutoff)) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), hn, map_zero _⟩
  have hxD := sdgBwd_mem y
  have ha : (sdgBwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx1 hy1 Neck.isCutoff_stdCutoff y).down.1.1 ≠
      0 :=
    h257_A_ne (sdg_h hx1 hy1) hne
  exact ⟨_, hxD, ha, sdgFwd_ne hxD ha⟩

/-- **Witness with unequal scalings**: at `h_x = 1`, `h_y = 2`; all of
`sdgCU_theorem_3_13_gen_uncond` holds with no condition left. -/
theorem sdgCU_theorem_3_13_gen_uncond_one_two (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (sdgCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            (le_refl (1 : ℝ)) one_le_two) (saCCS _) ∧
      SaSepPolyfold (sdgCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            (le_refl (1 : ℝ)) one_le_two)
        (sdgCUT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1
            (le_refl (1 : ℝ)) one_le_two)
        (sdgCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 (le_refl (1 : ℝ)) one_le_two) ∧
      ∃ x ∈ sdgFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
            (le_refl (1 : ℝ)) one_le_two,
        x.down.1.1 ≠ 0 ∧
        (sdgFwd J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG (le_refl (1 : ℝ)) one_le_two
            Neck.isCutoff_stdCutoff x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, hP, hx⟩ :=
    sdgCU_theorem_3_13_gen_uncond om J q (le_refl (1 : ℝ)) one_le_two
  exact ⟨A, hsm, G, hA, hG, h1, h313, hP, hx⟩

end Witness

end GWMemoir
