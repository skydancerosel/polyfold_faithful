import GWMemoir.TorusOrientBase
import GWMemoir.TorusTarget

/-!
# The orientation of the lifted `∂̄_{J₀}` on the three-pointed sphere

Memoir Theorem 1.12, p. 13, takes an orientation of the Cauchy–Riemann section.  For a target
`Q = E/Λ` with constant `J₀`, the lifted section near the constant maps is `ξ ↦ (ξ, Dξ)` on
`E₀ ◁ F`, `D = ∂̄_{J₀}` from `H^{3+m,δ_m}` to `H^{2+m,δ_m}` on `sphere3` (`crSc`).  `D` is
sc-Fredholm, onto at level `0`, with kernel the constants `E` (`kerCrScEquiv`).

* `torus_isSectionOrientation`: for every basis `b` of `E`, the orientation `o_b` which at each
  smooth point induces on `ker D ≅ E` the orientation of `b` is an orientation of the section
  (Definition 6.6.16, 2021 p. 225).
* `torus_orientation_at_solutions`: every zero is a smooth point, so `o_b` is defined on the whole
  solution set; in the one chart `o_b` induces `[b]` on `ker D ≅ E` at every smooth point.
* `stdCBasis`, `stdCBasis_isComplex`: on `ℝ^{2n}` with `J₀(x, y) = (−y, x)` the basis
  `(e₁, J₀e₁, …, eₙ, J₀eₙ)`; with it `o_b` is the complex orientation.
* `torus_orientation_witness`: on the standard torus `T^{2n}` all data exist together.
-/

set_option maxSynthPendingDepth 3

open Set Function Polyfold StrongBundle
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open TorusOrient

section Torus

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The constants `E ≅ ker ∂̄_{J₀}`. -/
abbrev torusKerEquiv : E ≃ₗ[ℝ] kerT (crSc J G δ h0 hmono) := kerCrScEquiv J G δ h0 hmono

/-- **The ray of `Λ^max ker ∂̄_{J₀}` of a basis `b` of `E`**: `b₁ ∧ … ∧ bₖ` carried by the
constants `E ≅ ker ∂̄_{J₀}`. -/
def torusRay {k : ℕ} (hk : Module.finrank ℝ E = k) (b : Module.Basis (Fin k) ℝ E) :
    Module.Ray ℝ (maxPow (kerT (crSc J G δ h0 hmono))) :=
  rayOfNeZero ℝ _ (wedge_equiv_ne_zero hk (torusKerEquiv J G δ h0 hmono) b)

/-- **The ray induces on `E` the orientation of `b`** (`orientation_eq_pullOr_iff`). -/
theorem pullOr_torusRay {k : ℕ} (hk : Module.finrank ℝ E = k) (b : Module.Basis (Fin k) ℝ E) :
    b.orientation = pullOr hk (torusKerEquiv J G δ h0 hmono) (torusRay J G δ h0 hmono hk b) :=
  (orientation_eq_pullOr_iff hk _ _ b).2 rfl

/-- **The orientation `o_b` of the lifted Cauchy–Riemann section**: at each smooth point `ξ`,
the orientation of `DET(f, ξ)` which induces on `ker D ≅ E` the orientation of `b`
(2021 pp. 701–702, `Λ^max ker L ≅ det L` for `L` onto), with `0 < δ₀`. -/
def torusOrientation (hδ : 0 < δ 0) {k : ℕ} (hk : Module.finrank ℝ E = k)
    (b : Module.Basis (Fin k) ℝ E) :=
  orientθ (crSc J G δ h0 hmono) (torusLift_isScFredholmSectionTame J G δ h0 hmono hδ).1
    (crSc_surjective J G δ h0 hmono hδ 0) (torusRay J G δ h0 hmono hk b)

/-- **`o_b` is an orientation of the lifted Cauchy–Riemann section** (Definition 6.6.16,
2021 p. 225; the orientation input of Memoir Theorem 1.12, p. 13, in the local model at the
constant maps), for every basis `b` of `E` and `0 < δ₀`. -/
theorem torus_isSectionOrientation (hδ : 0 < δ 0) {k : ℕ} (hk : Module.finrank ℝ E = k)
    (b : Module.Basis (Fin k) ℝ E) :
    IsSectionOrientation (B := iaBundle (secSc A δ h0 hmono) (fibSc J A δ h0 hmono))
      (LocalBundle.sec (crSc J G δ h0 hmono 0))
      (torusLift_isScFredholmSectionTame J G δ h0 hmono hδ).1
      (torusOrientation J G δ h0 hmono hδ hk b) :=
  isSectionOrientation_orientθ (crSc J G δ h0 hmono) (crSc_surjective J G δ h0 hmono hδ 0)
    (torusLift_isScFredholmSectionTame J G δ h0 hmono hδ).2 (torusRay J G δ h0 hmono hk b)

/-- **`o_b` is defined on the whole solution set, and induces `[b]` on `ker D ≅ E`**: every zero
of `D` (a constant section, `torusLift_solution_iff`) is a smooth point; at every smooth point,
read in the one chart of `E₀ ◁ F`, `o_b` induces through every onto linearization with the values
of `D` the ray `torusRay b`, which induces on `E` the orientation of `b`. -/
theorem torus_orientation_at_solutions (hδ : 0 < δ 0) {k : ℕ} (hk : Module.finrank ℝ E = k)
    (b : Module.Basis (Fin k) ℝ E) :
    (∀ ξ : (secSc A δ h0 hmono) 0, crSc J G δ h0 hmono 0 ξ = 0 →
      (⟨ξ, mem_univ _⟩ : Xb (secSc A δ h0 hmono)) ∈
        (LocalBundle.basePolyfold (hU (E := secSc A δ h0 hmono)) lmPt).smoothSet) ∧
    (∀ (y : Xb (secSc A δ h0 hmono))
      (hs : y ∈ (LocalBundle.basePolyfold (hU (E := secSc A δ h0 hmono)) lmPt).smoothSet),
      toChartOr (torusLift_isScFredholmSectionTame J G δ h0 hmono hδ).1 hs
          (ch (E := secSc A δ h0 hmono) (F := fibSc J A δ h0 hmono)) isChart_ch (memCh y)
          (torusOrientation J G δ h0 hmono hδ hk b y hs) =
        orθ (crSc J G δ h0 hmono) (torusLift_isScFredholmSectionTame J G δ h0 hmono hδ).1
          (crSc_surjective J G δ h0 hmono hδ 0) (torusRay J G δ h0 hmono hk b) (memCh y)
          (exists_lift_of_smooth (ch (E := secSc A δ h0 hmono) (F := fibSc J A δ h0 hmono))
            (memCh y) hs).choose
          (exists_lift_of_smooth (ch (E := secSc A δ h0 hmono) (F := fibSc J A δ h0 hmono))
            (memCh y) hs).choose_spec hs) ∧
    b.orientation = pullOr hk (torusKerEquiv J G δ h0 hmono) (torusRay J G δ h0 hmono hk b) := by
  refine ⟨fun ξ hξ => ?_, fun y hs => ?_, pullOr_torusRay J G δ h0 hmono hk b⟩
  · exact (LocalBundle.mem_smoothSet_iff hU lmPt).2
      ((crSc_isScFredholm_uncond J G δ h0 hmono hδ).isRegularizing.ker_le_smooth hξ)
  · rw [torusOrientation, toChartOr_orientθ, ChartPoint.orTransfer_self]
    rfl

end Torus

/-! ### The complex orientation on the standard torus -/

section Std

variable (n : ℕ)

/-- The order `(1, x), (1, y), …, (n, x), (n, y)` of the coordinates of `ℝ^{2n}`. -/
def stdIdx : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (mul_comm n 2))

/-- **The complex basis `(e₁, J₀e₁, …, eₙ, J₀eₙ)` of `ℝ^{2n}`.** -/
def stdCBasis : Module.Basis (Fin (2 * n)) ℝ (StdE n) :=
  (EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).toBasis.reindex (stdIdx n)

/-- `stdCBasis` is a complex basis for `J₀(x, y) = (−y, x)`: its `(2i + 1)`-st vector is `J₀` of
its `2i`-th. -/
theorem stdCBasis_isComplex (i : Fin n) :
    stdCBasis n (stdIdx n (i, 1)) = stdJ n (stdCBasis n (stdIdx n (i, 0))) := by
  simp only [stdCBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  ext ⟨k, j⟩
  fin_cases j <;> simp [stdJ_apply]

/-- **All data of `torus_isSectionOrientation` exist together on the standard torus `T^{2n}`**:
an atlas of the constant map at any point, glue data, the weights `δ_m = m + 1`, and the complex
basis; the section is then oriented by the complex orientation. -/
theorem torus_orientation_witness (q : StdTorus n) :
    ∃ (A : SectionAtlas (E := StdE n) sphere3 (fun _ => q)) (G : GlueData A) (δ : ℕ → ℝ)
      (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0),
      IsSectionOrientation (B := iaBundle (secSc A δ h0 hmono) (fibSc (stdTorusJ n) A δ h0 hmono))
        (LocalBundle.sec (crSc (stdTorusJ n) G δ h0 hmono 0))
        (torusLift_isScFredholmSectionTame (stdTorusJ n) G δ h0 hmono hδ).1
        (torusOrientation (stdTorusJ n) G δ h0 hmono hδ (finrank_stdE n) (stdCBasis n)) := by
  obtain ⟨A⟩ := exists_sectionAtlas (E := StdE n) sphere3 (fun _ => q) continuous_const rfl
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hmono : StrictMono fun m : ℕ => (m : ℝ) + 1 := fun a b h => by
    simp only [add_lt_add_iff_right, Nat.cast_lt]; exact h
  exact ⟨A, G, fun m => (m : ℝ) + 1, by norm_num, hmono, by norm_num,
    torus_isSectionOrientation (stdTorusJ n) G _ _ hmono _ (finrank_stdE n) (stdCBasis n)⟩

end Std

end GWMemoir
