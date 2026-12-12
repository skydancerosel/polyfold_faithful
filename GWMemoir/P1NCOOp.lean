import GWMemoir.P1NCOForm
import GWMemoir.P1NCFExc

/-!
# The Cauchy–Riemann operator along the centre of a ghost-bubble chart, with values in the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Theorem 1.12 (p. 9), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at the
centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`.

The operator `p1nclD` of `GWMemoir.P1NCLRep` has values in the fibre blocks at `u₀`.  By
`GWMemoir.p1nclOp_mem_fibre` its values represent anti-linear forms along `u₀`, so it restricts
to an sc-operator

  `D' = p1ncoD : E_{u₀} → F_{u₀}`,   `F_{u₀} = p1ncgFib` (the forms of class `(2 + m, δ_m)`),

with `p1nclD = ι ∘ D'` on every level, `ι` the inclusion of the fibre in the fibre blocks.

## Main results

* `p1ncoB`: `p1nclOp` as an sc-operator between the blocks; **`p1ncoD`**; `p1ncoIota`,
  `p1ncoIota_injective`; **`p1ncoD_factor`**: `p1nclD m v = ι_m (D' m v)` for every `m`;
* **`p1nco_ker`**: the kernel of `D'` is the space `p1ncK` of the holomorphic fields along `u₀`
  vanishing at the stabilization point; `p1nco_finrank_ker`: it has dimension `4`;
* `p1nco_onto_of_index`: an sc-Fredholm operator whose index is the dimension of its kernel is
  onto on every level; `p1nco_onto_iff_index`: for an sc-operator with a finite-dimensional
  kernel of smooth points, to be onto on every level is to be sc-Fredholm of index `dim ker`;
* **`p1nco_onto_iff`**: `D'` is onto on every level if and only if it is sc-Fredholm of index
  `4` (`δ_m < 2π`);
* `p1nco_onto_iff_lvl0`: equivalently, `D'` is regularizing and onto on level `0`;
* **`p1nco_index`**, **`p1nco_transversal`**: the statements of `p1nck_index` and
  `p1nck_transversal` for `D'`, from the Fredholm property with index `4`: `T(a, v) = D' v` is
  sc-Fredholm of index `6`, onto, with kernel of dimension `6`;
* **`p1nco_transversal_of_excision`**: the same from the regularizing property of `D'` and an
  excision identity on level `0` (`GWMemoir.p1ncf_excision`) with
  `ind B + ind C − ind D = 4`;
* `p1nco_exists_chart`: the statements for the atlas of `GWMemoir.p1ncb_exists_chart`, with the
  weights `δ_m = π − 1/(m+2)`; `p1nco_index_witness`: an sc-operator on `E_{u₀}` with kernel
  `p1ncK` which is sc-Fredholm of index `4`.

## The remaining hypothesis

Proposition 4.23 (1) for the operator along `u₀`:

  `IsScFredholm D' ∧ scIndex D' = 4`,

equivalently (`p1nco_onto_iff`) `∀ m, Surjective (D' m)`.  With the kernel of dimension `4`
this is the vanishing of the cokernel of the Cauchy–Riemann operator of `u₀*TS²(−σ)` on the
nodal domain, on every level.  The kernel, the factorization through the fibre and the
equivalence are proved here without hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Sc-Fredholm operators whose index is the dimension of the kernel -/

section General

variable {E F : ScBanach}

/-- **An sc-Fredholm operator whose index is the dimension of its kernel is onto on every
level.** -/
theorem p1nco_onto_of_index (T : ScOperator E F) (hT : IsScFredholm T)
    (hi : scIndex T = finrank ℝ (LinearMap.ker (T 0 : E 0 →ₗ[ℝ] F 0))) (m : ℕ) :
    Surjective (T m) := by
  obtain ⟨s⟩ := hT
  have hreg : T.IsRegularizing := IsScFredholm.isRegularizing ⟨s⟩
  refine hreg.surjective ?_ m
  have h1 := s.index_eq
  unfold ScFredholmSplitting.index at h1
  rw [hi, s.ker_eq] at h1
  have hC0 : finrank ℝ s.C = 0 := by
    have : (finrank ℝ s.C : ℤ) = 0 := by linarith
    exact_mod_cast this
  have := s.finite_C
  have hC : s.C = ⊥ := Submodule.finrank_eq_zero.1 hC0
  have hcompl := s.splitF.2.2 0
  rw [ScBanach.levelSub_zero, ScBanach.levelSub_zero, hC] at hcompl
  have hY : s.Y = ⊤ := by
    have h2 := hcompl.sup_eq_top
    rwa [bot_sup_eq] at h2
  have hr : LinearMap.range (T 0 : E 0 →ₗ[ℝ] F 0) = ⊤ := by rw [← s.range_eq, hY]
  exact LinearMap.range_eq_top.1 hr

/-- **For an sc-operator with a finite-dimensional kernel of smooth points, to be onto on every
level is to be sc-Fredholm of index `dim ker`.** -/
theorem p1nco_onto_iff_index (T : ScOperator E F)
    [FiniteDimensional ℝ (LinearMap.ker (T 0 : E 0 →ₗ[ℝ] F 0))]
    (hk : LinearMap.ker (T 0 : E 0 →ₗ[ℝ] F 0) ≤ E.smooth) :
    (∀ m, Surjective (T m)) ↔
      (IsScFredholm T ∧ scIndex T = finrank ℝ (LinearMap.ker (T 0 : E 0 →ₗ[ℝ] F 0))) :=
  ⟨fun hs => p1ncl_isScFredholm_of_onto T hs hk, fun h => p1nco_onto_of_index T h.1 h.2⟩

end General

/-! ## 2. The operator with values in the fibre -/

section Op

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi)
  (hδ0 : 0 < δ 0)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono

/-- `p1nclOp` as an sc-operator from the blocks of the sections to the fibre blocks at `u₀`. -/
def p1ncoB : ScOperator (blocks A δ h0 hmono) FB where
  lvl m := p1nclOp N hA δ h0 hmono m
  incl_comm m x := by
    apply (fibreBlocks A δ h0 hmono).toBase_injective m
    have h1 := toBase_p1nclOp N hA δ h0 hmono (m + 1) x
    have h2 := toBase_p1nclOp N hA δ h0 hmono m ((blocks A δ h0 hmono).incl m x)
    exact h1.trans h2.symm

/-- **The Cauchy–Riemann operator along `u₀` with values in the fibre**: the sc-operator
`D' : E_{u₀} → F_{u₀}`, on level `m` from the sections of class `(3 + m, δ_m)` vanishing at the
stabilization point to the anti-linear forms of class `(2 + m, δ_m)`. -/
def p1ncoD : ScOperator EU FU :=
  (p1ncoB N hA δ h0 hmono).restrict (p1n_isScSubspace_Eu hA δ h0 hmono hD)
    (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)
    fun _ hx => p1nclOp_mem_fibre N hA δ h0 hmono (p1NEu_le hA δ h0 hmono hx)

/-- The inclusion of level `m` of the fibre at `u₀` in the fibre blocks. -/
def p1ncoIota (m : ℕ) : FU m →ₗ[ℝ] FB m :=
  ((fibreBlocks (p1NAtlas A hA) δ h0 hmono).levelSub
    (fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) m).subtype

lemma p1ncoIota_injective (m : ℕ) : Injective (p1ncoIota hA δ h0 hmono hG hδ hδ0 m) :=
  Subtype.val_injective

/-- **`p1nclD = ι ∘ D'` on every level.** -/
theorem p1ncoD_factor (m : ℕ) (v : EU m) :
    p1nclD N hA δ h0 hmono hD m v =
      p1ncoIota hA δ h0 hmono hG hδ hδ0 m (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 m v) := rfl

/-- The values of `D'` are the values of `p1nclOp`. -/
lemma p1ncoD_coe (m : ℕ) (v : EU m) :
    ((p1ncoD N hA δ h0 hmono hD hG hδ hδ0 m v).1 : FB m) = p1nclOp N hA δ h0 hmono m v.1 := rfl

include hD hG hδ hδ0 in
/-- The values of `D'` on level `m` are the tuples of representatives of anti-linear forms
along `u₀`, in the blocks of level `m`. -/
theorem p1ncoD_rep (m : ℕ) (v : EU m) :
    ∃ ξ : Form E2 twoSpheres, IsAntiOff jStd twoSpheres p1NFold ξ ∧
      IsFormRep ξ ((fibreBlocks (p1NAtlas A hA) δ h0 hmono).toBase m
        (p1nclOp N hA δ h0 hmono m v.1)) :=
  (p1ncgFib_mem_iff hA δ h0 hmono m _).1 (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 m v).2

/-! ## 3. The kernel -/

/-- **The kernel of `D'` is the space of the holomorphic fields along `u₀`** (vanishing at the
stabilization point). -/
theorem p1nco_ker : P1NCLKer hA δ h0 hmono hD (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) :=
  p1nck_ker_factor N hA δ h0 hmono hD (p1ncoIota hA δ h0 hmono hG hδ hδ0 0)
    (p1ncoIota_injective hA δ h0 hmono hG hδ hδ0 0)
    (p1ncoD_factor N hA δ h0 hmono hD hG hδ hδ0 0)

theorem p1nco_ker_eq :
    LinearMap.ker (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 0 : EU 0 →ₗ[ℝ] FU 0) =
      p1ncK hA δ h0 hmono hD :=
  (p1nco_ker N hA δ h0 hmono hD hG hδ hδ0).ker_eq

/-- The kernel of `D'` has dimension `4`. -/
theorem p1nco_finrank_ker :
    finrank ℝ (LinearMap.ker (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 0 : EU 0 →ₗ[ℝ] FU 0)) = 4 := by
  rw [p1nco_ker_eq]
  exact p1ncK_finrank hA δ h0 hmono hD (hδ 0)

/-- The kernel of `D'` consists of smooth points. -/
theorem p1nco_ker_le_smooth :
    LinearMap.ker (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 0 : EU 0 →ₗ[ℝ] FU 0) ≤ (EU).smooth := by
  rw [p1nco_ker_eq]
  exact p1ncK_le_smooth hA δ h0 hmono hD hδ

/-! ## 4. Surjectivity and the index -/

/-- **`D'` is onto on every level if and only if it is sc-Fredholm of index `4`.** -/
theorem p1nco_onto_iff :
    (∀ m, Surjective (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 m)) ↔
      (IsScFredholm (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) ∧
        scIndex (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) = 4) := by
  have hfin : FiniteDimensional ℝ (LinearMap.ker
      (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 0 : EU 0 →ₗ[ℝ] FU 0)) :=
    Module.finite_of_finrank_pos (by rw [p1nco_finrank_ker]; norm_num)
  have h := p1nco_onto_iff_index (p1ncoD N hA δ h0 hmono hD hG hδ hδ0)
    (p1nco_ker_le_smooth N hA δ h0 hmono hD hG hδ hδ0)
  rw [p1nco_finrank_ker] at h
  exact h

/-- **On level `0`**: `D'` is onto on every level if and only if it is regularizing and onto on
level `0`: for every anti-linear form `y` of class `(2, δ₀)` along `u₀` there is a section `v`
of class `(3, δ₀)` with `v(σ) = 0` and `D' v = y`, and `v` is of class `(3 + m, δ_m)` when
`D' v` is of class `(2 + m, δ_m)`. -/
theorem p1nco_onto_iff_lvl0 :
    (∀ m, Surjective (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 m)) ↔
      ((p1ncoD N hA δ h0 hmono hD hG hδ hδ0).IsRegularizing ∧
        Surjective (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 0)) :=
  ⟨fun hs => ⟨p1ncl_isRegularizing_of_onto _ hs
      (p1nco_ker_le_smooth N hA δ h0 hmono hD hG hδ hδ0), hs 0⟩,
    fun h => h.1.surjective h.2⟩

/-- **Index `4` for `D'`**, from surjectivity on every level. -/
theorem p1nco_index (hs : ∀ m, Surjective (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 m)) :
    IsScFredholm (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) ∧
      scIndex (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) = 4 :=
  (p1nco_onto_iff N hA δ h0 hmono hD hG hδ hδ0).1 hs

/-- **The linearization `T(a, v) = D' v` at the centre of the chart**, from the Fredholm
property of `D'` with index `4`: `D'` is onto on every level, `T` is sc-Fredholm of index `6` on
`ℂ ⊕ E_{u₀}`, the elements `(0, v)` of its kernel are holomorphic fields, `T` is onto, its
kernel has dimension `6`, the holomorphic fields form a space of dimension `4` in the kernel,
and every `a ∈ ℂ` is the first component of an element of the kernel. -/
theorem p1nco_transversal (hF : IsScFredholm (p1ncoD N hA δ h0 hmono hD hG hδ hδ0))
    (hi : scIndex (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) = 4) :
    (∀ m, Surjective (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 m)) ∧
      IsScFredholm (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0)) ∧
      scIndex (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0)) = 6 ∧
      P1NCKerHol hA δ h0 hmono hD (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0)) ∧
      Surjective (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) 0) ∧
      finrank ℝ (LinearMap.ker (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) 0 :
        ((ScBanach.const ℂ).prod EU) 0 →ₗ[ℝ] FU 0)) = 6 ∧
      finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
      (∀ v ∈ p1ncK hA δ h0 hmono hD,
        p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) 0 ((0 : ℂ), v) = 0) ∧
      ∀ a : ℂ, ∃ v : EU 0, p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) 0 (a, v) = 0 := by
  have hs := (p1nco_onto_iff N hA δ h0 hmono hD hG hδ hδ0).2 ⟨hF, hi⟩
  exact ⟨hs, p1ncl_transversal hA δ h0 hmono hD hδ _
    (p1nco_ker N hA δ h0 hmono hD hG hδ hδ0) hs⟩

/-- **The same from an excision identity**: if `D'` is regularizing and, on level `0`,
`(B × C) ∘ Φ − Ψ ∘ (D'₀ × D)` is compact for Fredholm operators `B`, `C`, `D` with
`ind B + ind C − ind D = 4` and isomorphisms `Φ`, `Ψ`, then `D'` is sc-Fredholm of index `4`
and the conclusions of `p1nco_transversal` hold. -/
theorem p1nco_transversal_of_excision {ED FD EB FB' EC FC : Type*}
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [CompleteSpace ED]
    [NormedAddCommGroup FD] [NormedSpace ℝ FD] [CompleteSpace FD]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup FB'] [NormedSpace ℝ FB'] [CompleteSpace FB']
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
    [NormedAddCommGroup FC] [NormedSpace ℝ FC] [CompleteSpace FC]
    (hreg : (p1ncoD N hA δ h0 hmono hD hG hδ hδ0).IsRegularizing)
    {B : EB →L[ℝ] FB'} {C : EC →L[ℝ] FC} {D : ED →L[ℝ] FD}
    (hB : B.IsFredholm) (hC : C.IsFredholm) (hDF : D.IsFredholm)
    (Φ : (EU 0 × ED) ≃L[ℝ] EB × EC) (Ψ : (FU 0 × FD) ≃L[ℝ] FB' × FC)
    (hK : IsCompactOperator ((B.prodMap C) ∘L (Φ : (EU 0 × ED) →L[ℝ] EB × EC) -
      (Ψ : (FU 0 × FD) →L[ℝ] FB' × FC) ∘L
        ((p1ncoD N hA δ h0 hmono hD hG hδ hδ0 0).prodMap D)))
    (hind : fredholmIndex B + fredholmIndex C - fredholmIndex D = 4) :
    (IsScFredholm (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) ∧
        scIndex (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) = 4) ∧
      (∀ m, Surjective (p1ncoD N hA δ h0 hmono hD hG hδ hδ0 m)) ∧
      IsScFredholm (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0)) ∧
      scIndex (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0)) = 6 ∧
      Surjective (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) 0) ∧
      finrank ℝ (LinearMap.ker (p1nclT ℂ (p1ncoD N hA δ h0 hmono hD hG hδ hδ0) 0 :
        ((ScBanach.const ℂ).prod EU) 0 →ₗ[ℝ] FU 0)) = 6 := by
  obtain ⟨hF, hi⟩ := p1ncf_isScFredholm_excision hreg hB hC hDF Φ Ψ hK
  rw [hind] at hi
  obtain ⟨hs, h1, h2, -, h4, h5, -⟩ := p1nco_transversal N hA δ h0 hmono hD hG hδ hδ0 hF hi
  exact ⟨⟨hF, hi⟩, hs, h1, h2, h4, h5⟩

end Op

/-! ## 5. One atlas, and the hypothesis in a model -/

/-- **The statements for one atlas**: for the atlas of `GWMemoir.p1ncb_exists_chart` (standard
neck charts starting at `s₀ = 1`, gluing charts, the stabilization point in a disc) with the
weights `δ_m = π − 1/(m+2)`, and data `N` of the operator: `p1nclD = ι ∘ D'` on every level
with `ι` injective, the kernel of `D'` is `p1ncK` of dimension `4`, and `D'` is onto on every
level if and only if it is sc-Fredholm of index `4`; in that case `T(a, v) = D' v` is
sc-Fredholm of index `6`, onto, with kernel of dimension `6`. -/
theorem p1nco_exists_chart :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A)
      (hD : P1NDense hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (N : P1NCLData A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧
      (∀ m v, p1nclD N hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD m v =
        p1ncoIota hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hG
          nodeWeights_spec.2.2 nodeWeights_spec.1 m
          (p1ncoD N hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD hG
            nodeWeights_spec.2.2 nodeWeights_spec.1 m v)) ∧
      (∀ m, Injective (p1ncoIota hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hG
        nodeWeights_spec.2.2 nodeWeights_spec.1 m)) ∧
      P1NCLKer hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD
        (p1ncoD N hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD hG
          nodeWeights_spec.2.2 nodeWeights_spec.1) ∧
      finrank ℝ (LinearMap.ker (p1ncoD N hA nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 hD hG nodeWeights_spec.2.2 nodeWeights_spec.1 0 :
          (p1NEuSc hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD) 0 →ₗ[ℝ]
            (p1ncgFib hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hG
              nodeWeights_spec.2.2 nodeWeights_spec.1) 0)) = 4 ∧
      ((∀ m, Surjective (p1ncoD N hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD
          hG nodeWeights_spec.2.2 nodeWeights_spec.1 m)) ↔
        (IsScFredholm (p1ncoD N hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD hG
            nodeWeights_spec.2.2 nodeWeights_spec.1) ∧
          scIndex (p1ncoD N hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD hG
            nodeWeights_spec.2.2 nodeWeights_spec.1) = 4)) ∧
      ((IsScFredholm (p1ncoD N hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD hG
            nodeWeights_spec.2.2 nodeWeights_spec.1) ∧
          scIndex (p1ncoD N hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD hG
            nodeWeights_spec.2.2 nodeWeights_spec.1) = 4) →
        IsScFredholm (p1nclT ℂ (p1ncoD N hA nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hD hG nodeWeights_spec.2.2 nodeWeights_spec.1)) ∧
        scIndex (p1nclT ℂ (p1ncoD N hA nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hD hG nodeWeights_spec.2.2 nodeWeights_spec.1)) = 6 ∧
        Surjective (p1nclT ℂ (p1ncoD N hA nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hD hG nodeWeights_spec.2.2 nodeWeights_spec.1) 0) ∧
        finrank ℝ (LinearMap.ker (p1nclT ℂ (p1ncoD N hA nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hD hG nodeWeights_spec.2.2 nodeWeights_spec.1) 0 :
            ((ScBanach.const ℂ).prod
              (p1NEuSc hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)) 0 →ₗ[ℝ]
              (p1ncgFib hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hG
                nodeWeights_spec.2.2 nodeWeights_spec.1) 0)) = 6) := by
  obtain ⟨A, hA, hG, hσ, hs0, -⟩ := p1ncb_exists_chart
  have hD : P1NDense hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 :=
    p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1
  obtain ⟨N⟩ := p1ncl_nonempty_data hA (nonempty_glueDataN hG twoSpheres_target)
  refine ⟨A, hA, hG, hD, N, hσ, hs0, p1ncoD_factor N hA _ _ _ hD hG _ _,
    p1ncoIota_injective hA _ _ _ hG _ _, p1nco_ker N hA _ _ _ hD hG _ _,
    p1nco_finrank_ker N hA _ _ _ hD hG _ _, p1nco_onto_iff N hA _ _ _ hD hG _ _, fun h => ?_⟩
  obtain ⟨-, h1, h2, -, h4, h5, -⟩ := p1nco_transversal N hA _ _ _ hD hG _ _ h.1 h.2
  exact ⟨h1, h2, h4, h5⟩

/-- **The hypothesis in a model**: on `E_{u₀}` (an atlas with the standard neck charts, the
weights `δ_m = π − 1/(m+2)`) there is an sc-operator with kernel `p1ncK` which is sc-Fredholm of
index `4`, the projection along `p1ncK` onto an sc-complement
(`GWMemoir.p1ncl_transversal_witness`); for it the hypotheses of `p1nco_onto_of_index` hold. -/
theorem p1nco_index_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
      (F : ScBanach) (D : ScOperator (p1NEuSc hA δ h0 hmono hD) F),
      (∀ m, δ m < 2 * Real.pi) ∧ P1NCLKer hA δ h0 hmono hD D ∧ IsScFredholm D ∧
        scIndex D = 4 ∧
        scIndex D = finrank ℝ (LinearMap.ker
          (D 0 : (p1NEuSc hA δ h0 hmono hD) 0 →ₗ[ℝ] F 0)) := by
  obtain ⟨A, hA, δ, h0, hmono, hD, F, D, hδ, hker, hs⟩ := p1ncl_transversal_witness
  obtain ⟨hF, hi⟩ := p1ncl_index hA δ h0 hmono hD hδ D hker hs
  refine ⟨A, hA, δ, h0, hmono, hD, F, D, hδ, hker, hF, hi, ?_⟩
  rw [hi, hker.ker_eq, p1ncK_finrank hA δ h0 hmono hD (hδ 0)]
  rfl

end GWMemoir
