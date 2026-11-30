import GWMemoir.LevelsNodesFredholm
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The levels of `H^{3,δ₀}_c` and of the fibre are separable

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the space
`H^{3,δ₀}_c(S, u*TQ)` (p. 66) and the fibre of `(0,1)`-forms (p. 102), at the constant map
`u ≡ q` from two spheres joined at a node; the separability is used for the second
countability in Theorem 1.6.

Every level of the section space `secScN` (levels `H^{3+m,δ_m}_c`) and of the fibre `fibScN`
(levels of class `(2+m, δ_m)`) is a closed subspace of a finite product of the cylinder spaces
`H^{k,δ}(ℝ × S¹)` and of `ℝ`.  The norm of `H^{k,δ}` is that of the isometric embedding
`u ↦ (e^{δ|s|} ∂^p u)_{|p| ≤ k}` into a finite product of copies of `L²(ℝ × S¹)`
(`Polyfold.CylinderSobolev.isometry_ΦH`), and `L²` of the `s`-finite measure `cyl` on the
countably generated `ℝ × ℝ` is second countable (Mathlib's `Lp.SecondCountableTopology`).

* `saSep_L2`, **`saSep_H`**: `L²(ℝ × S¹)` and `H^{k,δ}` are second countable.
* `ScSecondCountable W`: every level of the sc-Banach space `W` is second countable; it holds
  for `ScBanach.const V` (`V` finite-dimensional), products, finite products `finPiSc`, closed
  sc-subspaces `ofSubspace`, and the cylinder scales `Neck.scCyl`, `Neck.scCylC`,
  `Neck.scCylOff`.
* **`saSep_secScN`**, **`saSep_fibScN`**: every level of `H^{3,δ₀}_c` and of the fibre is second
  countable, hence separable (`saSep_secScN_separable`, `saSep_fibScN_separable`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cylinder spaces -/

/-- **`L²(ℝ × S¹)` is second countable.** -/
theorem saSep_L2 : SecondCountableTopology (Lp ℝ 2 cyl) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- **`H^{k,δ}(ℝ × S¹)` is second countable**: it embeds isometrically into a finite product of
copies of `L²(ℝ × S¹)`. -/
theorem saSep_H (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : SecondCountableTopology (H k hδ) := by
  have := saSep_L2
  have : SecondCountableTopology (PiLp 2 fun _ : CylinderSobolev.idx k => Lp ℝ 2 cyl) :=
    inferInstance
  exact (isometry_ΦH (m := k) (hδ := hδ)).isEmbedding.secondCountableTopology

/-! ## 2. Second countable sc-Banach spaces -/

/-- Every level of the sc-Banach space `W` is second countable. -/
def ScSecondCountable (W : ScBanach) : Prop := ∀ m, SecondCountableTopology (W m)

theorem scSC_const (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ScSecondCountable (ScBanach.const V) := fun _ =>
  inferInstanceAs (SecondCountableTopology V)

theorem scSC_prod {W F : ScBanach} (hW : ScSecondCountable W) (hF : ScSecondCountable F) :
    ScSecondCountable (W.prod F) := fun m => by
  have := hW m
  have := hF m
  exact inferInstanceAs (SecondCountableTopology (W m × F m))

theorem scSC_finPi {ι : Type} [Fintype ι] {F : ι → ScBanach} (h : ∀ i, ScSecondCountable (F i)) :
    ScSecondCountable (finPiSc F) := fun m => by
  have := fun i => h i m
  exact inferInstanceAs (SecondCountableTopology (∀ i, F i m))

theorem scSC_ofSubspace {W : ScBanach} (hW : ScSecondCountable W) {A : Submodule ℝ (W 0)}
    (h : W.IsScSubspace A) : ScSecondCountable (W.ofSubspace h) := fun m => by
  have := hW m
  exact inferInstanceAs (SecondCountableTopology (W.levelSub A m))

section Cyl

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

theorem scSC_scCyl : ScSecondCountable (Neck.scCyl δ h0 hmono) := fun m =>
  saSep_H (3 + m) (Neck.δ_nonneg δ h0 hmono m)

theorem scSC_scCylC : ScSecondCountable (Neck.scCylC δ h0 hmono) :=
  scSC_prod (scSC_const ℝ) (scSC_scCyl δ h0 hmono)

theorem scSC_scCylOff (ℓ : ℕ) : ScSecondCountable (Neck.scCylOff ℓ δ h0 hmono) := fun m =>
  saSep_H (ℓ + m) (Neck.δ_nonneg δ h0 hmono m)

end Cyl

/-! ## 3. The section space and the fibre -/

section Sections

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : SectionAtlas (E := E) X u)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The blocks of the section space are second countable. -/
theorem scSC_blocks : ScSecondCountable (blocks A δ h0 hmono) :=
  scSC_prod (scSC_finPi fun _ => scSC_scCyl δ h0 hmono)
    (scSC_finPi fun _ => scSC_scCylC δ h0 hmono)

/-- The blocks of the fibre are second countable. -/
theorem scSC_fibreBlocks : ScSecondCountable (fibreBlocks A δ h0 hmono) :=
  scSC_prod (scSC_finPi fun _ => scSC_scCylOff δ h0 hmono 2)
    (scSC_finPi fun _ => scSC_scCylOff δ h0 hmono 2)

/-- **Every level of the section space `sectionSc` is second countable.** -/
theorem scSC_sectionSc {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} (h : SectionsDense A δ h0 hmono) :
    ScSecondCountable (sectionSc A δ h0 hmono h) :=
  scSC_ofSubspace (scSC_blocks A δ h0 hmono) h

/-- **Every level of the fibre `fibreSc` is second countable.** -/
theorem scSC_fibreSc (J : AlmostComplexStructure E Q) {A : SectionAtlas (E := E) X u}
    {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (h : FormsDense J A δ h0 hmono) :
    ScSecondCountable (fibreSc J A δ h0 hmono h) :=
  scSC_ofSubspace (scSC_fibreBlocks A δ h0 hmono) h

end Sections

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- **Every level `H^{3+m,δ_m}_c` of the section space at the nodal constant map is second
countable.** -/
theorem saSep_secScN : ScSecondCountable (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  scSC_sectionSc _

/-- **Every level of the fibre at the nodal constant map is second countable.** -/
theorem saSep_fibScN : ScSecondCountable (fibScN J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  scSC_fibreSc J _

/-- **Every level of `H^{3,δ₀}_c` is separable.** -/
theorem saSep_secScN_separable (k : ℕ) :
    SeparableSpace ((secScN J hsm G δ h0 hmono hA hδ hδ0 hG) k) := by
  have := saSep_secScN J hsm G δ h0 hmono hA hδ hδ0 hG k
  infer_instance

/-- **Every level of the fibre is separable.** -/
theorem saSep_fibScN_separable (k : ℕ) :
    SeparableSpace ((fibScN J hsm G δ h0 hmono hA hδ hδ0 hG) k) := by
  have := saSep_fibScN J hsm G δ h0 hmono hA hδ hδ0 hG k
  infer_instance

end Node

end GWMemoir
