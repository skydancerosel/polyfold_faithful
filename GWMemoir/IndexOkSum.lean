import GWMemoir.IndexOkSphere

/-!
# Direct sums `O(k₁) ⊕ O(k₂)` over the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101), for
the bundle `O(k₁) ⊕ O(k₂)` over `S²` (`n = 2`, `g = 0`, `c₁ = k₁ + k₂`): the index of the direct
sum `D_{k₁} ⊕ D_{k₂}` of the Cauchy–Riemann operators of `GWMemoir.IndexOkSphere` is
`4 + 2(k₁ + k₂)`.

* `iok_prodMap_isScFredholm`: the direct sum (`ScOperator.prodMap`) of two regularizing
  sc-operators which are onto on level `0` with finite-dimensional kernels is sc-Fredholm, of
  index `dim ker S + dim ker T`.
* **`okOp_sum_index`**: `D_{k₁} ⊕ D_{k₂}` is sc-Fredholm of index `4 + 2(k₁ + k₂)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

section ProdMap

variable {E F E' F' : ScBanach}

/-- The kernel of a direct sum is the product of the kernels. -/
def iokKerProdEquiv (S : ScOperator E E') (T : ScOperator F F') :
    LinearMap.ker ((S.prodMap T) 0 : (E.prod F) 0 →ₗ[ℝ] (E'.prod F') 0) ≃ₗ[ℝ]
      LinearMap.ker (S 0 : E 0 →ₗ[ℝ] E' 0) × LinearMap.ker (T 0 : F 0 →ₗ[ℝ] F' 0) where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The direct sum of two regularizing sc-operators, onto on level `0`, with
finite-dimensional kernels, is sc-Fredholm of index `dim ker S + dim ker T`.** -/
theorem iok_prodMap_isScFredholm {S : ScOperator E E'} {T : ScOperator F F'}
    (hS : S.IsRegularizing) (hT : T.IsRegularizing) (hSs : Surjective (S 0))
    (hTs : Surjective (T 0)) [FiniteDimensional ℝ (LinearMap.ker (S 0 : E 0 →ₗ[ℝ] E' 0))]
    [FiniteDimensional ℝ (LinearMap.ker (T 0 : F 0 →ₗ[ℝ] F' 0))] :
    IsScFredholm (S.prodMap T) ∧
      scIndex (S.prodMap T) = (Module.finrank ℝ (LinearMap.ker (S 0 : E 0 →ₗ[ℝ] E' 0)) : ℤ) +
        Module.finrank ℝ (LinearMap.ker (T 0 : F 0 →ₗ[ℝ] F' 0)) := by
  have hs : Surjective ((S.prodMap T) 0) := fun y => by
    obtain ⟨a, ha⟩ := hSs y.1
    obtain ⟨b, hb⟩ := hTs y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have htop : ((S.prodMap T) 0).range = ⊤ := LinearMap.range_eq_top.2 hs
  have : FiniteDimensional ℝ
      (LinearMap.ker ((S.prodMap T) 0 : (E.prod F) 0 →ₗ[ℝ] (E'.prod F') 0)) :=
    (iokKerProdEquiv S T).symm.finiteDimensional
  have hF : ((S.prodMap T) 0).IsFredholm :=
    isFredholm_of_banach _ (by assumption) (by rw [htop]; exact isClosed_univ)
      (by rw [htop]; exact Submodule.CoFG.top)
  have hreg : (S.prodMap T).IsRegularizing := by
    intro m e he
    obtain ⟨y, hy⟩ := he
    rw [ScBanach.prod_toBase] at hy
    obtain ⟨a, ha⟩ := hS m e.1 ⟨y.1, congrArg Prod.fst hy⟩
    obtain ⟨b, hb⟩ := hT m e.2 ⟨y.2, congrArg Prod.snd hy⟩
    exact ⟨(a, b), by rw [ScBanach.prod_toBase, ha, hb]⟩
  refine ⟨(isScFredholm_of_isRegularizing_index hF hreg).1, ?_⟩
  have hs' : LinearMap.range ((S.prodMap T) 0 : (E.prod F) 0 →ₗ[ℝ] (E'.prod F') 0) = ⊤ :=
    LinearMap.range_eq_top.2 hs
  unfold scIndex
  rw [hs', (iokKerProdEquiv S T).finrank_eq, Module.finrank_prod]
  have : Subsingleton ((E'.prod F') 0 ⧸ (⊤ : Submodule ℝ ((E'.prod F') 0))) :=
    Submodule.Quotient.subsingleton_iff.2 rfl
  rw [Module.finrank_zero_of_subsingleton (R := ℝ)
    (M := (E'.prod F') 0 ⧸ (⊤ : Submodule ℝ ((E'.prod F') 0)))]
  push_cast
  ring

end ProdMap

section Sum

variable (k₁ k₂ : ℕ) (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The index on `O(k₁) ⊕ O(k₂)` is `4 + 2(k₁ + k₂)`** (Memoir Theorem 4.6, p. 101, for
`n = 2`, `g = 0`, `c₁ = k₁ + k₂`), `0 < δ₀`: the direct sum `D_{k₁} ⊕ D_{k₂}` is sc-Fredholm of
this index. -/
theorem okOp_sum_index (hδ : 0 < δ 0) :
    IsScFredholm ((okOp k₁ A G δ h0 hmono).prodMap (okOp k₂ A G δ h0 hmono)) ∧
      scIndex ((okOp k₁ A G δ h0 hmono).prodMap (okOp k₂ A G δ h0 hmono)) =
        4 + 2 * (k₁ + k₂ : ℕ) := by
  have : FiniteDimensional ℝ (LinearMap.ker (okOp k₁ A G δ h0 hmono 0).toLinearMap) :=
    (kerOkEquiv k₁ A G δ h0 hmono).finiteDimensional
  have : FiniteDimensional ℝ (LinearMap.ker (okOp k₂ A G δ h0 hmono 0).toLinearMap) :=
    (kerOkEquiv k₂ A G δ h0 hmono).finiteDimensional
  obtain ⟨-, -, -, -, h₁⟩ := okOp_index k₁ A G δ h0 hmono hδ
  obtain ⟨-, -, -, -, h₂⟩ := okOp_index k₂ A G δ h0 hmono hδ
  obtain ⟨hF, hI⟩ := iok_prodMap_isScFredholm
    (iokOp_isRegularizing jC2 A G δ h0 hmono (isHoloProj_projK k₁) hδ)
    (iokOp_isRegularizing jC2 A G δ h0 hmono (isHoloProj_projK k₂) hδ)
    (iokOp_surjective jC2 A G δ h0 hmono (isHoloProj_projK k₁) hδ 0)
    (iokOp_surjective jC2 A G δ h0 hmono (isHoloProj_projK k₂) hδ 0)
  refine ⟨hF, ?_⟩
  rw [hI]
  change ((Module.finrank ℝ (LinearMap.ker (okOp k₁ A G δ h0 hmono 0).toLinearMap) : ℕ) : ℤ) +
    ((Module.finrank ℝ (LinearMap.ker (okOp k₂ A G δ h0 hmono 0).toLinearMap) : ℕ) : ℤ) = _
  rw [h₁, h₂]
  push_cast
  ring

/-- **Two bundles of rank `2` and degree `2`**: `O(1) ⊕ O(1)` and `O(2) ⊕ O(0) ≅ TS² ⊕ ℂ`, both
of index `8 = 2 · 2 + 2 · 2`. -/
theorem okOp_sum_index_examples (hδ : 0 < δ 0) :
    scIndex ((okOp 1 A G δ h0 hmono).prodMap (okOp 1 A G δ h0 hmono)) = 8 ∧
      scIndex ((okOp 2 A G δ h0 hmono).prodMap (okOp 0 A G δ h0 hmono)) = 8 := by
  refine ⟨?_, ?_⟩
  · rw [(okOp_sum_index 1 1 A G δ h0 hmono hδ).2]; norm_num
  · rw [(okOp_sum_index 2 0 A G δ h0 hmono hδ).2]; norm_num

end Sum

end GWMemoir
