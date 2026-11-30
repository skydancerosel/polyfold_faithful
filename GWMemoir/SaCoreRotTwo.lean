import GWMemoir.SaCoreRot
import GWMemoir.SaSepThm16

/-!
# Theorem 3.13 for two good families with scaled and rotated disk structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 70–74), Theorems 3.22 and 1.6, read against the 2021 book,
Properties (19.3); at the constant map `u ≡ q` from two spheres joined at a node, `Q = E`.

The uniformizer construction `saCUR h θ_x θ_y` on `saUCat` has two good uniformizing families:
`saUUnif` on the full set `O` (small disk structure `D`) and `saSRUnif` on the full set `O''` of
`D'' = D.shrinkRot h θ_x θ_y` (`GWMemoir.SaCoreRot`): the polar coordinates at `x` and `y` are
scaled by the common factor `e^{-2πh}` and rotated by `θ_x` and `θ_y`.

* **`saCUR_theorem_3_13_shrinkRot`**: Theorem 3.13 for `saCUR` and core-smoothness `saCCS`; the
  germ from `saUUnif` to `saSRUnif` is the change of parameters `(a, v) ↦ (κ(a), v)`,
  `κ(a) = e^{-2πi(θ_y - θ_x)} α_h(a)`, on `{|a| < saCε h}`, the one back is
  `(a'', v) ↦ (κ⁻¹(a''), v)` on `O''`.
* **`saCUR_germ_eq`**: every transition germ from `saUUnif` to `saSRUnif` is the change of
  parameters on its domain.
* `saCUR_theorem_3_22`, `saCUR_theorem_1_6_sc_shrinkRot`,
  **`memoir_polyfold_structure_saCUR_shrinkRot`**.
* **`saCUR_theorem_3_13_shrinkRot_uncond`**: the witness, for every `ω`, `J`, `q`, `h ≥ 0` and
  angles with `θ_y - θ_x ∉ ℤ`, with a point of `O` where the transition moves the parameter and
  differs from the change of parameters of every shrinking;
  `saCUR_theorem_3_13_shrinkRot_uncond_half`: at `h = 0`, `θ_x = 0`, `θ_y = 1/2`, where the
  transition is `(a, v) ↦ (-α_0(a), v)`.

## Readings

* The name carries the suffix `_shrinkRot`: the second family is the one of the scaled and
  rotated disks, with its objects represented on `S_{κ⁻¹(a'')}` (see `GWMemoir.SaCoreRot`).
* The class of disk structures is the one of the complex-linear changes `z ↦ λ_x z`,
  `w ↦ λ_y w` of the holomorphic coordinates at the two nodal points with
  `|λ_x| = |λ_y| = e^{-2πh} ≤ 1`.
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
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)

local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => saSRUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy
local notation "FD" => saFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ h

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** (2021 Definition 19.1.3):
`F(α) = {saUUnif} ∪ {saSRUnif | α in its image}`. -/
def saCUR : (CC).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saUObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => saCUR om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy

theorem saCUR_cases {Ψ : (CC).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saUUnif` of the construction. -/
def saCUR0 : (UU).Unif :=
  ⟨Ψ₀, saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saSRUnif` of the scaled and rotated disks in the construction. -/
def saCUR1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (saSRCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saUUnif`. -/
theorem saCUR_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

/-- The germ from `saUUnif` to `saSRUnif`. -/
theorem saCUR_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saC_obj_tgt e
  have hsrc : e.src = saSRBwd hh θx θy e.tgt :=
    ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine saC_germ_of_diffeo (UU) e isOpen_saFwdDom (hsrc ▸ saSRBwd_mem e.tgt)
    (f := saSRFwd hh θx θy) (g := saSRBwd hh θx θy) (fun x hx => ?_) ?_
  · change saUObjC h1 (saSRBwd hh θx θy (saSRFwd hh θx θy x)).down = saUObjC h1 x.down
    rw [saSRBwd_saSRFwd hx]
  · change (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (saSRPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy) (saSRFwd hh θx θy)
        (saSRBwd hh θx θy) FD (saSRFwd hh θx θy '' FD)
    rw [saSRFwd_image]
    exact saSRFwd_isScDiffeoOn

/-- The germ from `saSRUnif` to `saUUnif`. -/
theorem saCUR_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := saSRBwd hh θx θy)
    (g := saSRFwd hh θx θy) (fun x _ => rfl) ?_
  change (saSRPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh θx θy).IsScDiffeoOn
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (saSRBwd hh θx θy) (saSRFwd hh θx θy) univ
      (saSRBwd hh θx θy '' univ)
  rw [saSRBwd_image]
  exact saSRFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem saCUR_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saC_trans_eq_of_src rfl
  have := hatGerm (saC_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and
`D.shrinkRot h θ_x θ_y`** (p. 70): every morphism `h ∈ M(Ψ, Ψ')` between the families
`saUUnif` (on the full set `O`) and `saSRUnif` (on the full set `O''`) extends to a core-smooth
transition germ, unique near `s(h)`; from `O` to `O''` it is `(a, v) ↦ (κ(a), v)`. -/
theorem saCUR_theorem_3_13_shrinkRot : Theorem_3_13 (UU) (saCCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saC_germ_unique _ Ψ Ψ' e⟩
  rcases saCUR_cases hh θx θy Ψ.2 with e0 | e0 <;>
    rcases saCUR_cases hh θx θy Ψ'.2 with e1 | e1
  · exact saCUR_germ_self hh θx θy Ψ Ψ' (e0.trans e1.symm) e
  · exact saCUR_germ01 hh θx θy Ψ Ψ' e0 e1 e
  · exact saCUR_germ10 hh θx θy Ψ Ψ' e0 e1 e
  · exact saCUR_germ_self hh θx θy Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saUUnif` to `saSRUnif` is the change of parameters**
`(a, v) ↦ (κ(a), v)` on its domain, and its domain lies in `{|a| < saCε h}`. -/
theorem saCUR_germ_eq {e : (saCUR0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).1.Trans
      (saCUR1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy).1} {V : Set (ULift.{1} _)}
    {Φ} (hΦ : TransGerm (UU) (saCCS (UU))
      (saCUR0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)
      (saCUR1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = saSRFwd hh θx θy x := by
  have key : ∀ x ∈ V, x = saSRBwd hh θx θy (Φ x).tgt := fun x hx => by
    have ht := saC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ saSRBwd_mem _, fun x hx => ?_⟩
  exact (saSRFwd_saSRBwd _).symm.trans (congrArg (saSRFwd hh θx θy) (key x hx).symm)

theorem saCUR_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases saCUR_cases hh θx θy Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev saCURT : (UU).TransitionData :=
  gwTransitionData (saCUR_theorem_3_13_shrinkRot hh θx θy) (saC_csClosed _)
    (saCUR_pointFinite hh θx θy)

theorem saCUR_metrizable (T : (UU).TransitionData) :
    @TopologicalSpace.MetrizableSpace _
      ((basicOf (UU) T).natTop (saCUR_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG
        hβ h1 hh θx θy)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective
    (saCUR_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)
    (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saU_surjective_π

/-- **Memoir Theorem 3.22 for the two families** (properness (v1) of Definition 19.4.1), for
every transition data. -/
theorem saCUR_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two
      (saCUR_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)).2
    (((basicOf (UU) T).proposition_19_4_7
      (saCUR_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)).1
        (saCUR_metrizable hh θx θy T)).1

/-- **Memoir Theorem 1.6, second countability, for the construction with the two families**,
for every transition data. -/
theorem saCUR_theorem_1_6_sc_shrinkRot (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T
      (saCUR_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy) :=
  saSep_secondCountable (UU) T _ (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (Or.inl rfl) (saCUR_metrizable hh θx θy T)

theorem saCUR_tangentFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases saCUR_cases hh θx θy ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem saCUR_locallyFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases saCUR_cases hh θx θy ⟨α, hΨ⟩ with rfl | rfl <;>
    exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the construction with the two families** (`O` and the
full set `O''` of the scaled and rotated disks), with no named proposition: all the hypotheses
of `memoir_polyfold_structure` hold; `Z` is metrizable, with (ZHOU), effective, with its
polyfold class. -/
theorem memoir_polyfold_structure_saCUR_shrinkRot :
    SaSepPolyfold (UU) (saCURT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)
      (saCUR_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy) :=
  memoir_polyfold_structure
    (saCUR_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh θx θy)
    (saCUR_theorem_3_13_shrinkRot hh θx θy) (saC_csClosed _) (saCUR_pointFinite hh θx θy)
    (saCUR_theorem_3_22 hh θx θy _) (saCUR_theorem_1_6_sc_shrinkRot hh θx θy _)
    (saCUR_tangentFaithful hh θx θy) (saCUR_locallyFaithful hh θx θy)

end Two

/-! ## Witnesses -/

section Witness

/-- **Witness**: for every `ω`, `J`, `q`, `h ≥ 0` and angles `θ_x, θ_y` with
`θ_y - θ_x ∉ ℤ`, with the weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an
atlas with the standard neck charts and all shifts `s₀ⱼ = 1` and gluing data such that, for the
two families of the disk structures `D` and `D.shrinkRot h θ_x θ_y`, Theorem 3.13 holds for
`saCCS` with the closure properties and point-finiteness, Theorems 3.22 and 1.6 hold for every
transition data, `Z` has the polyfold structure, every germ from `saUUnif` to `saSRUnif` is the
change of parameters, and there is a point of `O` with `a ≠ 0` whose parameter it moves, to a
value which is not `α_{h'}(a)` for any shrinking `h' ≥ 0`. -/
theorem saCUR_theorem_3_13_shrinkRot_uncond (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)
    (hΔ : ∀ k : ℤ, θy - θx ≠ k) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (saCUR om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy)
        (saCCS _) ∧
      CSClosed (saCUR om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy)
        (saCCS _) ∧
      PointFinite (saCUR om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy) ∧
      (∀ T, Theorem_3_22 (saCUR om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy) T) ∧
      (∀ T, Theorem_1_6_sc (saCUR om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy) T
        (saCUR_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy)) ∧
      SaSepPolyfold (saCUR om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy)
        (saCURT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh θx θy)
        (saCUR_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh θx θy) ∧
      ∃ x ∈ saFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h,
        x.down.1.1 ≠ 0 ∧ (saSRFwd hh θx θy x).down.1.1 ≠ x.down.1.1 ∧
        ∀ h' : ℝ, 0 ≤ h' → ‖x.down.1.1‖ < h257_ρ h' →
          (saSRFwd hh θx θy x).down.1.1 ≠ h257_α h' x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  refine ⟨A, hsm, G, hA, hG, hs, saCUR_theorem_3_13_shrinkRot hh θx θy, saC_csClosed _,
    saCUR_pointFinite hh θx θy, fun T => saCUR_theorem_3_22 hh θx θy T,
    fun T => saCUR_theorem_1_6_sc_shrinkRot hh θx θy T,
    memoir_polyfold_structure_saCUR_shrinkRot om J hsm G _ _ _ hA _ _ hG _ hs hh θx θy, ?_⟩
  set ε := saCε hG h with hε
  have hε0 : 0 < ε := saCε_pos hG hh
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  let x : ULift.{1} (saUCore J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), hn.trans_le (saCε_le_a1 hG), map_zero _⟩
  exact ⟨x, hn, hne, saSRFwd_ne (Or.inr hΔ) hn hne,
    fun h' hh' hρ' => saSRFwd_ne_shrink hΔ hn hne hh' hρ'⟩

/-- **Witness at a pure rotation**: at `h = 0`, `θ_x = 0`, `θ_y = 1/2` the transition is
`(a, v) ↦ (-α_0(a), v)`; all of `saCUR_theorem_3_13_shrinkRot_uncond` holds with no
condition left. -/
theorem saCUR_theorem_3_13_shrinkRot_uncond_half (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (saCUR om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 le_rfl 0
            (1 / 2)) (saCCS _) ∧
      SaSepPolyfold (saCUR om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 le_rfl 0
            (1 / 2))
        (saCURT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 le_rfl 0
            (1 / 2))
        (saCUR_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 le_rfl 0 (1 / 2)) ∧
      ∃ x ∈ saFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff 0,
        x.down.1.1 ≠ 0 ∧ (saSRFwd le_rfl 0 (1 / 2) x).down.1.1 ≠ x.down.1.1 ∧
        ∀ h' : ℝ, 0 ≤ h' → ‖x.down.1.1‖ < h257_ρ h' →
          (saSRFwd le_rfl 0 (1 / 2) x).down.1.1 ≠ h257_α h' x.down.1.1 := by
  have hΔ : ∀ k : ℤ, (1 / 2 : ℝ) - 0 ≠ k := by
    rw [sub_zero]; exact lemRot_half_not_int
  obtain ⟨A, hsm, G, hA, hG, h1, h313, -, -, -, -, hP, hx⟩ :=
    saCUR_theorem_3_13_shrinkRot_uncond om J q le_rfl 0 (1 / 2) hΔ
  exact ⟨A, hsm, G, hA, hG, h1, h313, hP, hx⟩

end Witness

end GWMemoir
