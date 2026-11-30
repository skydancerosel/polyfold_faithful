import GWMemoir.GwIsoAut
import GWMemoir.SectionSpaces
import GWMemoir.SobInvManifold

/-!
# The involution of `sphereNode` in the disc charts of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.1 (the stable map
with an involution of `GWMemoir.GwIsoAut`) and p. 66 (the disc semi-norms of `H^{3,δ₀}_c`).

The involution `R : z ↦ 1/z` of `sphereNode` (`gwIso_R`) is the rotation by `π` about the axis
through `±e₀`: `R y = (y₀, -y₁, -y₂)` (`gwIso_R_coe`).  Since `R` is a linear isometry of `ℝ³`,
it carries the stereographic chart of `S²` at `c` to the one at `R c` up to a linear isometry
`O_c` of `ℝ²` (`gwIso_O`).  In the strip coordinates of the disc charts (Memoir p. 66), this is
the rotation `ψ_c` of the strip about `(0, 1/2)` (`gwIso_ψ`):

* `gwIso_R_discPt`: `R (discPt c ε p) = discPt (R c) ε (ψ_c p)`;
* `gwIso_ψ_rad`: `ψ_c` preserves `s² + (t - 1/2)²`, so it preserves the disc cut-off;
* `gwIso_ψ_contDiff`, `gwIso_ψ_injective`, `gwIso_ψ_det`: `ψ_c` is a change of disc charts.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. `R` is linear -/

/-- The rotation by `π` about the axis through `±e₀`: `(y₀, y₁, y₂) ↦ (y₀, -y₁, -y₂)`. -/
def gwIso_Lfun (x : E3) : E3 := WithLp.toLp 2 ![x 0, -x 1, -x 2]

lemma gwIso_Lfun_apply (x : E3) :
    gwIso_Lfun x 0 = x 0 ∧ gwIso_Lfun x 1 = -x 1 ∧ gwIso_Lfun x 2 = -x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

lemma gwIso_Lfun_Lfun (x : E3) : gwIso_Lfun (gwIso_Lfun x) = x := by
  ext i; fin_cases i <;> simp [gwIso_Lfun]

/-- `L` as a linear isometry equivalence of `ℝ³`. -/
def gwIso_L : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := gwIso_Lfun
  invFun := gwIso_Lfun
  map_add' x y := by ext i; fin_cases i <;> simp [gwIso_Lfun] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [gwIso_Lfun]
  left_inv := gwIso_Lfun_Lfun
  right_inv := gwIso_Lfun_Lfun
  norm_map' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [gwIso_Lfun]

lemma gwIso_L_apply (x : E3) : gwIso_L x = gwIso_Lfun x := rfl

/-- **`R` is the rotation by `π` about the axis through `±e₀`**: `R y = (y₀, -y₁, -y₂)`. -/
theorem gwIso_R_coe (y : S2) : ((gwIso_R y : S2) : E3) = gwIso_L y := by
  by_cases h2 : y = pt 2
  · subst h2
    rw [gwIso_R_pt2]
    ext i; fin_cases i <;> simp [gwIso_L_apply, gwIso_Lfun, pt]
  · have hR : gwIso_R y ≠ -pt 2 := fun h => h2 (by
      rw [← gwIso_R_R y, h, gwIso_R_neg_pt2])
    have hs : gwIso_R y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff _).2 hR
    have e1 : gwIso_R y = nodeU_chart.symm (sig y) := by
      rw [← gwIso_chi_R h2, nodeU_chart.left_inv hs]
    rw [e1]
    change stereoCInv (-1) (stereoC 1 y) = gwIso_Lfun y
    have hy2 : (y : E3) 2 ≠ 1 := fun h => h2 (by
      have hsq := S2_sq y
      have h0 : (y : E3) 0 = 0 := by nlinarith
      have h1 : (y : E3) 1 = 0 := by nlinarith
      ext i; fin_cases i <;> simp [pt, h0, h1, h])
    have hd : 1 - 1 * (y : E3) 2 ≠ 0 := by rw [one_mul]; exact sub_ne_zero.2 (Ne.symm hy2)
    have hsq := S2_sq y
    obtain ⟨c0, c1, c2⟩ := stereoCInv_apply (-1) (stereoC 1 y)
    have hre := stereoC_re 1 y
    have him := stereoC_im 1 y
    have hn : Complex.normSq (stereoC 1 y) + 1 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos).ne'
    rw [Complex.normSq_apply] at c0 c1 c2 hn
    rw [hre, him] at c0 c1 c2 hn
    set a := (y : E3) 0
    set b := (y : E3) 1
    set c := (y : E3) 2
    have hd' : 1 - c ≠ 0 := by rwa [one_mul] at hd
    have hden : a / (1 - 1 * c) * (a / (1 - 1 * c)) +
        -1 * b / (1 - 1 * c) * (-1 * b / (1 - 1 * c)) + 1 = 2 / (1 - c) := by
      rw [one_mul]; field_simp; linear_combination hsq
    have hnum : a / (1 - 1 * c) * (a / (1 - 1 * c)) +
        -1 * b / (1 - 1 * c) * (-1 * b / (1 - 1 * c)) - 1 = 2 * c / (1 - c) := by
      rw [one_mul]; field_simp; linear_combination hsq
    rw [hden] at c0 c1
    rw [hden, hnum] at c2
    rw [one_mul] at c0 c1
    ext i; fin_cases i
    · change stereoCInv (-1) (stereoC 1 y) 0 = a
      rw [c0]; field_simp
    · change stereoCInv (-1) (stereoC 1 y) 1 = -b
      rw [c1]; field_simp
    · change stereoCInv (-1) (stereoC 1 y) 2 = -c
      rw [c2]; field_simp

/-! ## 2. `R` in the stereographic charts -/

/-- The identification of `(ℝ v)^⊥` with `ℝ²` used by Mathlib's chart of `S²` at `-v`. -/
def gwIso_U (v : S2) : (ℝ ∙ (v : E3))ᗮ ≃ₗᵢ[ℝ] E2 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere v)).repr

lemma gwIso_L_mem {v : S2} {y : E3} (hy : y ∈ (ℝ ∙ (v : E3))ᗮ) :
    gwIso_L y ∈ (ℝ ∙ ((gwIso_R v : S2) : E3))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
  rw [gwIso_R_coe, LinearIsometryEquiv.inner_map_map]; exact hy

lemma gwIso_L_mem' {v : S2} {y : E3} (hy : y ∈ (ℝ ∙ ((gwIso_R v : S2) : E3))ᗮ) :
    gwIso_L y ∈ (ℝ ∙ (v : E3))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
  have h := gwIso_Lfun_Lfun (v : E3)
  rw [gwIso_R_coe] at hy
  rw [← h, ← gwIso_L_apply, ← gwIso_L_apply, LinearIsometryEquiv.inner_map_map]; exact hy

/-- `L` restricted to `(ℝ v)^⊥ → (ℝ R v)^⊥`. -/
def gwIso_Lsub (v : S2) : (ℝ ∙ (v : E3))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ ((gwIso_R v : S2) : E3))ᗮ where
  toFun y := ⟨gwIso_L y, gwIso_L_mem y.2⟩
  invFun y := ⟨gwIso_L y, gwIso_L_mem' y.2⟩
  map_add' y z := Subtype.ext (map_add gwIso_L (y : E3) z)
  map_smul' c y := Subtype.ext (map_smul gwIso_L c (y : E3))
  left_inv y := Subtype.ext (gwIso_Lfun_Lfun (y : E3))
  right_inv y := Subtype.ext (gwIso_Lfun_Lfun (y : E3))
  norm_map' y := gwIso_L.norm_map (y : E3)

/-- **The linear isometry `O_v` of `ℝ²`**: `R` read between the charts at `-v` and `-R v`. -/
def gwIso_O (v : S2) : E2 ≃ₗᵢ[ℝ] E2 :=
  ((gwIso_U v).symm.trans (gwIso_Lsub v)).trans (gwIso_U (gwIso_R v))

lemma gwIso_U_symm_O (v : S2) (w : E2) :
    (((gwIso_U (gwIso_R v)).symm (gwIso_O v w) : _) : E3) = gwIso_L ((gwIso_U v).symm w) := by
  simp only [gwIso_O, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- **`R` in the stereographic charts**: `R ∘ σ_v⁻¹ = σ_{R v}⁻¹ ∘ O_v`. -/
theorem gwIso_R_stereo_symm (v : S2) (w : E2) :
    gwIso_R ((stereographic' 2 v).symm w) = (stereographic' 2 (gwIso_R v)).symm (gwIso_O v w) := by
  apply Subtype.ext
  rw [gwIso_R_coe, stereographic'_symm_apply, stereographic'_symm_apply]
  simp only
  change gwIso_L (_ + _) = _
  have h1 : (((OrthonormalBasis.fromOrthogonalSpanSingleton 2
      (ne_zero_of_mem_unit_sphere (gwIso_R v))).repr.symm (gwIso_O v w) : _) : E3) =
      gwIso_L ((gwIso_U v).symm w) := gwIso_U_symm_O v w
  rw [h1, LinearIsometryEquiv.norm_map, map_add, map_smul, map_smul, map_smul, map_smul,
    ← gwIso_R_coe]
  rfl

lemma gwIso_extChartAt_symm (c : S2) (w : E2) :
    (extChartAt 𝓘(ℝ, E2) c).symm w = (stereographic' 2 (-c)).symm w := rfl

lemma gwIso_extChartAt_self (c : S2) : extChartAt 𝓘(ℝ, E2) c c = 0 := by
  change gwIso_U (-c) (stereographic (norm_eq_of_mem_sphere (-c)) c) = 0
  rw [stereographic_neg_apply, map_zero]

lemma gwIso_R_neg (c : S2) : gwIso_R (-c) = -gwIso_R c := by
  apply Subtype.ext
  rw [gwIso_R_coe]
  change gwIso_L (-(c : E3)) = -((gwIso_R c : S2) : E3)
  rw [map_neg, gwIso_R_coe]

/-! ## 3. `R` in the strip coordinates of the disc charts -/

/-- The linear part of `ψ_c`: `O_{-c}` read in `ℝ × ℝ`. -/
def gwIso_M (c : S2) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (sobInv_LE2.trans (gwIso_O (-c)).toContinuousLinearEquiv).trans sobInv_LE2.symm

/-- **The rotation `ψ_c` of the strip about `(0, 1/2)`** relating the disc charts at `c` and
`R c`. -/
def gwIso_ψ (c : S2) (p : ℝ × ℝ) : ℝ × ℝ := gwIso_M c (p - (0, 1 / 2)) + (0, 1 / 2)

lemma gwIso_strip_eq (p : ℝ × ℝ) :
    EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2) =
      sobInv_LE2 (p - (0, 1 / 2)) := by
  rw [sobInv_LE2_apply]; simp

lemma gwIso_LE2_ψ (c : S2) (p : ℝ × ℝ) :
    sobInv_LE2 (gwIso_ψ c p - (0, 1 / 2)) = gwIso_O (-c) (sobInv_LE2 (p - (0, 1 / 2))) := by
  rw [gwIso_ψ, add_sub_cancel_right, gwIso_M]
  simp

lemma gwIso_place (c : S2) (ε : ℝ) (p : ℝ × ℝ) :
    sphereNode.place c ε p = ε • sobInv_LE2 (p - (0, 1 / 2)) := by
  change extChartAt 𝓘(ℝ, E2) c c + ε • (EuclideanSpace.single (0 : Fin 2) p.1 +
    EuclideanSpace.single 1 (p.2 - 1 / 2)) = _
  rw [gwIso_strip_eq, gwIso_extChartAt_self, zero_add]

/-- **`R` carries the disc chart at `c` to the disc chart at `R c`**:
`R (discPt c ε p) = discPt (R c) ε (ψ_c p)`. -/
theorem gwIso_R_discPt (c : S2) (ε : ℝ) (p : ℝ × ℝ) :
    gwIso_R (sphereNode.discPt c ε p) = sphereNode.discPt (gwIso_R c) ε (gwIso_ψ c p) := by
  change gwIso_R ((extChartAt 𝓘(ℝ, E2) c).symm (sphereNode.place c ε p)) =
    (extChartAt 𝓘(ℝ, E2) (gwIso_R c)).symm (sphereNode.place (gwIso_R c) ε (gwIso_ψ c p))
  rw [gwIso_place, gwIso_place, gwIso_extChartAt_symm, gwIso_extChartAt_symm,
    gwIso_R_stereo_symm, gwIso_R_neg, gwIso_LE2_ψ, LinearIsometryEquiv.map_smul]

lemma gwIso_rad_eq (p : ℝ × ℝ) :
    p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 = ‖sobInv_LE2 (p - (0, 1 / 2))‖ ^ 2 := by
  rw [← gwIso_strip_eq, norm_sq_single_add_single]

/-- `ψ_c` preserves the distance to `(0, 1/2)`. -/
theorem gwIso_ψ_rad (c : S2) (p : ℝ × ℝ) :
    (gwIso_ψ c p).1 ^ 2 + ((gwIso_ψ c p).2 - 1 / 2) ^ 2 = p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 := by
  rw [gwIso_rad_eq, gwIso_rad_eq, gwIso_LE2_ψ, LinearIsometryEquiv.norm_map]

lemma gwIso_discCut_ψ (c : S2) (p : ℝ × ℝ) : discCut (gwIso_ψ c p) = discCut p := by
  rw [discCut, discCut, gwIso_ψ_rad]

theorem gwIso_ψ_contDiff (c : S2) : ContDiff ℝ ∞ (gwIso_ψ c) :=
  ((gwIso_M c).contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const

theorem gwIso_ψ_injective (c : S2) : Injective (gwIso_ψ c) := fun p q h => by
  have h' := add_right_cancel h
  exact sub_left_injective ((gwIso_M c).injective h')

theorem gwIso_fderiv_ψ (c : S2) (x : ℝ × ℝ) :
    fderiv ℝ (gwIso_ψ c) x = (gwIso_M c : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
  have h : HasFDerivAt (gwIso_ψ c) (gwIso_M c : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x := by
    have h1 := ((gwIso_M c : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt (x := x - (0, 1 / 2))).comp x
      ((hasFDerivAt_id x).sub_const ((0 : ℝ), (1 / 2 : ℝ)))
    exact (h1.add_const ((0 : ℝ), (1 / 2 : ℝ))).congr_fderiv (by ext <;> simp)
  exact h.fderiv

theorem gwIso_ψ_det (c : S2) (x : ℝ × ℝ) : (fderiv ℝ (gwIso_ψ c) x).det ≠ 0 := by
  rw [gwIso_fderiv_ψ]
  exact (gwIso_M c).toLinearEquiv.isUnit_det'.ne_zero

end GWMemoir
