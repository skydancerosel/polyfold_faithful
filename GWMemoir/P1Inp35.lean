import GWMemoir.P1CptEtaCObj
import GWMemoir.NTTreeSB

/-!
# The two-neck section `V₀(a₁, a₂)` of the linear reading

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Lemmas 3.14–3.17, for
Theorem 1.12 (three marked points, degree 1: compactness near the small diagonal).

On the chain `A ∪ B ∪ C` with the constant ghosts `B`, `C` at `e₂`, the glued identity of the main
sphere over the gluing parameters `(a₁, a₂)` is the glued map of the section which is `0` on `A`,
`F(c₁ σ)` on `B` and `F(c₁ c₂ σ)` on `C`, cut off towards the nodes, with `c_i = c(a_i)` and
`F(w) = φ(χ⁻¹ w)` the reading of `χ⁻¹` in the chart of `S²` at `e₂`.  Here `φ` and `χ` are both
stereographic from `-e₂`, so `F` is `ℝ`-linear (**`p1ij_F_eq`**); the part of the reading on `B`
towards the second node is therefore `Re c₁ · η₁ + Im c₁ · η_i` with two fixed smooth sections
`η_v` (`p1ijSec`), and the section depends continuously on `(a₁, a₂)`, both parameters `0`
included.

## Main results

* **`p1ij_F_eq`**: `F` is the linear map `p1ijLin0`;
* `p1ij_isRep_ghost`: a smooth section vanishing on `A` is represented by its smooth blocks;
* `p1ijV C hβ hR a ∈ E_c`, **`p1ijV_sec`**: its section is `p1ijW` at `(c(a₁), c(a₂))`;
* **`continuousAt_p1ijV`**: continuity on `|a₁|, |a₂| < 1/2`; **`p1ijV_zero`**: `V₀(0, a₂) = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open SobAlg Neck

/-! ## 1. The reading `F` is linear -/

/-- The plane of `w ∈ ℂ` in `ℝ³`: `w ↦ (Re w, Im w, 0)`. -/
def p1ijE : ℂ →ₗ[ℝ] E3 where
  toFun w := w.re • (EuclideanSpace.single 0 1 : E3) + w.im • (EuclideanSpace.single 1 1 : E3)
  map_add' a b := by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  map_smul' c a := by simp [mul_smul]

/-- **The linear map** `w ↦ 2 · P(Re w, Im w, 0)`, `P` the orthogonal projection onto the tangent
plane at `e₂`, in the coordinates of the chart at `e₂`. -/
def p1ijLin0 : ℂ →ₗ[ℝ] E2 :=
  (2 : ℝ) • ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-(pt 2 : S2)))).repr.toLinearEquiv.toLinearMap ∘ₗ
    ((Submodule.span ℝ {((-(pt 2 : S2) : S2) : E3)})ᗮ.orthogonalProjectionOnto).toLinearMap ∘ₗ
      p1ijE)

/-- **`F(w) = φ(χ⁻¹ w)` is the linear map `p1ijLin0`**: `φ` and `χ` are both stereographic
projections from `-e₂`. -/
theorem p1ij_F_eq (w : ℂ) : p1cecF w = p1ijLin0 w := by
  set y := nodeU_chart.symm w with hyd
  have hy : y ≠ -pt 2 := nodeSa_chi_symm_ne w
  have hw : nodeU_chart y = w := nodeSa_chi_chi_symm w
  have hsq := S2_sq y
  have hy2 : 0 < 1 + (y : E3) 2 := by
    have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have h1 : (-1 : ℝ) * (y : E3) 2 ≠ 1 := hs
    have h2 : (y : E3) 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
    have h3 : -1 ≤ (y : E3) 2 := by nlinarith
    rcases h3.lt_or_eq with h | h
    · linarith
    · exact absurd (by rw [← h]; norm_num) h1
  have hin : inner ℝ ((-(pt 2 : S2) : S2) : E3) (y : E3) = -(y : E3) 2 := by
    simp [pt, inner_E3]
  have hv : ‖((-(pt 2 : S2) : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  have hc : w = ⟨(y : E3) 0 * (1 + (y : E3) 2)⁻¹, (y : E3) 1 * (1 + (y : E3) 2)⁻¹⟩ := by
    rw [← hw]
    change stereoC (-1) (y : E3) = _
    unfold stereoC
    rw [show 1 - (-1 : ℝ) * (y : E3) 2 = 1 + (y : E3) 2 by ring,
      show ((y : E3) 0 : ℂ) - ((-1 : ℝ) : ℂ) * Complex.I * ((y : E3) 1 : ℂ) =
        ⟨(y : E3) 0, (y : E3) 1⟩ by apply Complex.ext <;> simp]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  change extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y = _
  rw [extChartAt_coe]
  change (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-(pt 2 : S2)))).repr (stereographic hv y) = _
  rw [stereographic_apply, hin]
  set P := (Submodule.span ℝ {((-(pt 2 : S2) : S2) : E3)})ᗮ.orthogonalProjectionOnto with hP
  have h2 : P (EuclideanSpace.single 2 1 : E3) = 0 := by
    rw [hP, Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal,
      Submodule.mem_span_singleton]
    exact ⟨-1, by simp [pt]⟩
  have hdec : (y : E3) = (1 + (y : E3) 2) • p1ijE w +
      (y : E3) 2 • (EuclideanSpace.single 2 1 : E3) := by
    rw [hc]
    ext i
    fin_cases i <;> simp [p1ijE] <;> field_simp
  have hPy : P (y : E3) = (1 + (y : E3) 2) • P (p1ijE w) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, h2, smul_zero, add_zero]
  change _ = (2 : ℝ) • (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-(pt 2 : S2)))).repr (P (p1ijE w))
  rw [map_smul, hPy, LinearIsometryEquiv.map_smul, smul_smul]
  congr 1
  rw [sub_neg_eq_add]; field_simp

lemma p1ij_F_add (v w : ℂ) : p1cecF (v + w) = p1cecF v + p1cecF w := by
  simp only [p1ij_F_eq, map_add]

lemma p1ij_F_smul (c : ℝ) (w : ℂ) : p1cecF (c • w) = c • p1cecF w := by
  simp only [p1ij_F_eq, map_smul]

/-! ## 2. The reading on the `B`-side of the second neck -/

section Tail

variable {β : ℝ → ℝ}

/-- **The tail reading** on `B`: `(1 - κ(σ(z))) F(v σ(z))`. -/
def p1ijB (β : ℝ → ℝ) (v : ℂ) (z : S2) : E2 := (1 - p1cecIn β (sig z)) • p1cecF (v * sig z)

/-- **The tail section** on `chain3`: `p1ijB` on `B`, `0` on `A` and `C`. -/
def p1ijSec (β : ℝ → ℝ) (v : ℂ) : Section E2 chain3.X := fun y => p1ijB β v (p1cecG 1 y)

lemma p1ij_sig_pt2 : sig (pt 2) = 0 := by
  change stereoC 1 ((pt 2 : S2) : E3) = 0
  simp [stereoC, pt]

lemma p1ijB_pt2 (v : ℂ) : p1ijB β v (pt 2) = 0 := by
  rw [p1ijB, p1ij_sig_pt2, mul_zero, p1cecF_zero, smul_zero]

lemma p1ijB_neg_pt2 (v : ℂ) : p1ijB β v (-pt 2) = 0 := by
  rw [p1ijB, nodeSa_sig_neg_pt2, mul_zero, p1cecF_zero, smul_zero]

lemma p1ijB_of_one_le (hβ : IsCutoff β) (v : ℂ) {z : S2} (hz : 1 ≤ ‖sig z‖) :
    p1ijB β v z = 0 := by
  rw [p1ijB, p1cecIn_eq_one hβ hz, sub_self, zero_smul]

lemma p1ijB_add (v v' : ℂ) (z : S2) : p1ijB β (v + v') z = p1ijB β v z + p1ijB β v' z := by
  rw [p1ijB, add_mul, p1ij_F_add, smul_add]; rfl

lemma p1ijB_smul (c : ℝ) (v : ℂ) (z : S2) : p1ijB β (c • v) z = c • p1ijB β v z := by
  rw [p1ijB, smul_mul_assoc, p1ij_F_smul, smul_comm]; rfl

/-- **The tail reading is smooth.** -/
theorem contMDiff_p1ijB (hβ : IsCutoff β) (v : ℂ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1ijB β v) := by
  intro z
  by_cases hz : z = pt 2
  · subst hz
    have hev : (fun _ => (0 : E2)) =ᶠ[𝓝 (pt 2 : S2)] p1ijB β v := by
      have hc : ContinuousAt nodeU_chart (pt 2 : S2) :=
        nodeU_chart.continuousAt ((nodeSa_mem_chi_source_iff _).2 p1ce_pt2_ne)
      have h1 : ∀ᶠ y in 𝓝 (pt 2 : S2), ‖nodeU_chart y‖ < 1 :=
        hc.norm.eventually (gt_mem_nhds (by
          change ‖nodeU_chart (pt 2)‖ < 1
          rw [p1ce_chi_pt2, norm_zero]; exact one_pos))
      have h2 : ∀ᶠ y in 𝓝 (pt 2 : S2), y ≠ -pt 2 :=
        isOpen_compl_singleton.mem_nhds p1ce_pt2_ne
      filter_upwards [h1, h2] with y hy hy2
      by_cases h0 : y = pt 2
      · rw [h0, p1ijB_pt2]
      · refine (p1ijB_of_one_le hβ v ?_).symm
        rw [nodeSa_sig_eq_inv hy2 h0, norm_inv]
        refine one_le_inv₀ (norm_pos_iff.2 fun h => h0 ?_) |>.2 hy.le
        exact (nodeSa_chi_eq_zero_iff hy2).1 h
    exact contMDiffAt_const.congr_of_eventuallyEq hev.symm
  · have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ sig z :=
      contMDiffAt_holChart 1 (by norm_num) ((mem_sig_source_iff _).2 hz)
    have hf : ContDiff ℝ ∞ fun w : ℂ => (1 - p1cecIn β w) • p1cecF (v * w) :=
      (contDiff_const.sub (contDiff_p1cecIn hβ)).smul
        (contDiff_p1cecF.comp (contDiff_const.mul contDiff_id))
    exact hf.contDiffAt.contMDiffAt.comp z hs

lemma contMDiff_p1ijSec (hβ : IsCutoff β) (v : ℂ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1ijSec β v) :=
  (contMDiff_p1ijB hβ v).comp (contMDiff_p1cecG 1)

lemma p1ijSec_comp1 (v : ℂ) (z : S2) : p1ijSec β v (NTSph.comp chain3.k 1 z) = p1ijB β v z := by
  rw [p1ijSec, p1cecG_self]

lemma p1ijSec_comp_ne (v : ℂ) {w : Fin (chain3.k + 1)} (hw : w ≠ 1) (z : S2) :
    p1ijSec β v (NTSph.comp chain3.k w z) = 0 := by
  rw [p1ijSec, p1cecG_ne hw, p1ijB_neg_pt2]

lemma p1ijSec_nodal (v : ℂ) {x : chain3.X.S} (hx : x ∈ chain3.X.nodalPts) :
    p1ijSec β v x = 0 := by
  obtain ⟨⟨w, b⟩, rfl⟩ := chain3.exists_endPt_of_nodal hx
  change p1ijSec β v (NTSph.comp chain3.k w (ntSignPt b)) = 0
  by_cases h : w = 1
  · subst h
    rw [p1ijSec_comp1]
    cases b
    · exact p1ijB_neg_pt2 v
    · exact p1ijB_pt2 v
  · exact p1ijSec_comp_ne v h _

lemma p1ijSec_matching (v : ℂ) : IsMatchingSection chain3.X (p1ijSec β v) := by
  intro x y hxy
  rw [p1ijSec_nodal v ⟨_, hxy, Sym2.mem_mk_left x y⟩,
    p1ijSec_nodal v ⟨_, hxy, Sym2.mem_mk_right x y⟩]

lemma p1ijSec_sigma (C : NTChart chain3 ntCentre3) (v : ℂ) (l : Fin C.s) :
    p1ijSec β v (C.σ l) = 0 := by
  have h := C.hσmain l
  rw [ntCentre3_main, Finset.mem_singleton] at h
  rw [← NTSph.comp_proj chain3.k (C.σ l), h]
  exact p1ijSec_comp_ne v (by decide) _

lemma p1ijSec_add (v v' : ℂ) : p1ijSec β (v + v') = p1ijSec β v + p1ijSec β v' :=
  funext fun _ => p1ijB_add v v' _

lemma p1ijSec_smul (c : ℝ) (v : ℂ) : p1ijSec β (c • v) = c • p1ijSec β v :=
  funext fun _ => p1ijB_smul c v _

end Tail

/-! ## 3. Sections vanishing on the main sphere -/

section Ghost

variable (C : NTChart chain3 ntCentre3)

lemma p1ij_tcc_ghost {ξ : Section E2 chain3.X} (h0 : ∀ z, ξ (NTSph.comp chain3.k 0 z) = 0)
    {y x₀ : chain3.X.S} (hv : (NTSph.proj chain3.k y).1 = (NTSph.proj chain3.k x₀).1) :
    tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold y) (ntCentre3.fold x₀) (ntCentre3.fold y) (ξ y) =
      ξ y := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
  obtain ⟨v', z', rfl⟩ := NTSph.exists_comp (k := chain3.k) x₀
  simp only [NTSph.proj_comp] at hv
  subst hv
  by_cases hv0 : v = 0
  · subst hv0; rw [h0, map_zero]
  · rw [p1cec_fold_ghost hv0, p1cec_fold_ghost hv0,
      tangentCoordChange_self (mem_extChartAt_source _)]

/-- **A smooth section vanishing on the main sphere is represented in the atlas along
`ntCentre3` by its smooth blocks.** -/
theorem p1ij_isRep_ghost {ξ : Section E2 chain3.X} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ξ)
    (h0 : ∀ z, ξ (NTSph.comp chain3.k 0 z) = 0) :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ
      (ntSmoothBlocksL chain3.chartsOnto hξ (chain3.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono 0
        (C.hδ 0)) := by
  obtain ⟨hd, hn⟩ := ntIsRep_smoothBlocksL chain3.chartsOnto hξ (chain3.ntNeckSymmSmooth C.hA)
    C.δ C.h0 C.hmono (C.hδ 0)
  refine ⟨fun i k => ?_, fun j k => ⟨(hn j k).1, ?_⟩⟩
  · have e : discRep C.ntAtlas i k ξ = discRep C.A i k ξ := by
      funext p
      rw [discRep_const (X := chain3.X) (fun _ => rfl) C.A i k ξ p]
      change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (ntCentre3.fold (chain3.X.discPt (C.A.center i) (C.A.ε i) p))
        (ntCentre3.fold (C.A.center i))
        (ntCentre3.fold (chain3.X.discPt (C.A.center i) (C.A.ε i) p))
        (ξ (chain3.X.discPt (C.A.center i) (C.A.ε i) p))) = _
      rw [p1ij_tcc_ghost h0]
      obtain ⟨v₀, z₀, hc⟩ := NTSph.exists_comp (k := chain3.k) (C.A.center i)
      rw [← hc, p1cec_discPt_comp, NTSph.proj_comp, NTSph.proj_comp]
    rw [e]; exact hd i k
  · have e : ∀ j : Fin C.A.nn, neckRep C.ntAtlas j k ξ = neckRep C.A j k ξ := fun j => by
      funext x
      rw [p1cec_neckRep_eq C, p1ij_tcc_ghost h0]
      · simp only [neckRep, neckConst, tcc_const_q]
      · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
        rw [ntoc_polar_eq C.hA j hvb, hvb]
        change (NTSph.proj chain3.k (NTSph.comp chain3.k _ _)).1 =
          (NTSph.proj chain3.k (NTSph.comp chain3.k _ _)).1
        rw [NTSph.proj_comp, NTSph.proj_comp]
    rw [e j]; exact (hn j k).2

lemma p1ij_isContSection_ghost {ξ : Section E2 chain3.X} (hc : Continuous ξ)
    (h0 : ∀ z, ξ (NTSph.comp chain3.k 0 z) = 0) : IsContSection ntCentre3.fold ξ := by
  intro x
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
  have hemb := NTSph.isOpenEmbedding_comp chain3.k v
  rw [← hemb.isInducing.continuousAt_iff' (hemb.isOpen_range.mem_nhds (mem_range_self z))]
  refine (hc.comp hemb.continuous).continuousAt.congr (Eventually.of_forall fun z' => ?_)
  change ξ (NTSph.comp chain3.k v z') = tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre3.fold (NTSph.comp chain3.k v z')) (ntCentre3.fold (NTSph.comp chain3.k v z))
    (ntCentre3.fold (NTSph.comp chain3.k v z')) (ξ (NTSph.comp chain3.k v z'))
  rw [p1ij_tcc_ghost h0]
  rw [NTSph.proj_comp, NTSph.proj_comp]

/-- **The tail section as an element of `E_c`.** -/
def p1ijTail {β : ℝ → ℝ} (hβ : IsCutoff β) (v : ℂ) : (ntEuSc C) 0 :=
  ⟨ntSmoothBlocksL chain3.chartsOnto (contMDiff_p1ijSec hβ v) (chain3.ntNeckSymmSmooth C.hA)
    C.δ C.h0 C.hmono 0 (C.hδ 0), by
      rw [ScBanach.mem_levelSub]
      exact (mem_ntEu_iff C).2 ⟨p1ijSec β v,
        p1ij_isContSection_ghost (contMDiff_p1ijSec hβ v).continuous
          (p1ijSec_comp_ne v (by decide)), p1ijSec_matching v,
        p1ij_isRep_ghost C (contMDiff_p1ijSec hβ v) (p1ijSec_comp_ne v (by decide)),
        p1ijSec_sigma C v⟩⟩

lemma p1ijTail_sec {β : ℝ → ℝ} (hβ : IsCutoff β) (v : ℂ) :
    p1teSec C (p1ijTail C hβ v) = p1ijSec β v :=
  p1teSec_eq C (p1ij_isContSection_ghost (contMDiff_p1ijSec hβ v).continuous
      (p1ijSec_comp_ne v (by decide)))
    (p1ij_isRep_ghost C (contMDiff_p1ijSec hβ v) (p1ijSec_comp_ne v (by decide)))

end Ghost

/-! ## 4. The two-neck section -/

section Two

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ}
  (hR : P1cecRad C.A m₁)

/-- **The two-neck section `V₀(a) ∈ E_c`**: `τ(a)` plus the tail reading of `c₁ = c(a₁)`. -/
def p1ijV (a : ℂ × ℂ) : (ntEuSc C) 0 :=
  p1cecTau C hβ hR a + ((nodeDef212_cc a.1).re • p1ijTail C hβ 1 +
    (nodeDef212_cc a.1).im • p1ijTail C hβ Complex.I)

/-- The section `0` on `A`, `β(log|σ|/2π - m(c₁)) F(c₁ σ)` on `B`,
`β(log|σ|/2π - m(c₂)) F(c₁ c₂ σ)` on `C`. -/
def p1ijW (β : ℝ → ℝ) (m₁ : ℝ) (c₁ c₂ : ℂ) : Section E2 chain3.X :=
  fun y => etaGv β (p1cecPB p1cecF) m₁ c₁ c₂ (p1cecG 1 y) + p1cecC β p1cecF m₁ c₁ c₂ (p1cecG 2 y)

lemma p1ijW_comp0 (c₁ c₂ : ℂ) (z : S2) : p1ijW β m₁ c₁ c₂ (NTSph.comp chain3.k 0 z) = 0 := by
  rw [p1ijW, p1cecG_ne (by decide), p1cecG_ne (by decide), etaGv_neg_pt2', p1cecC_neg_pt2,
    add_zero]

lemma p1ijW_comp1 (c₁ c₂ : ℂ) (z : S2) : p1ijW β m₁ c₁ c₂ (NTSph.comp chain3.k 1 z) =
    etaGv β (p1cecPB p1cecF) m₁ c₁ c₂ z := by
  rw [p1ijW, p1cecG_self, p1cecG_ne (by decide), p1cecC_neg_pt2, add_zero]

lemma p1ijW_comp2 (c₁ c₂ : ℂ) (z : S2) : p1ijW β m₁ c₁ c₂ (NTSph.comp chain3.k 2 z) =
    etaGv β (p1cecPC p1cecF) m₁ c₂ c₁ z := by
  rw [p1ijW, p1cecG_self, p1cecG_ne (by decide), etaGv_neg_pt2', zero_add]; rfl

include hβ in
/-- **The tail reading removes the inner cut-off.** -/
lemma p1ij_sum_eq (hm : 2 ≤ m₁) {c₁ : ℂ} (c₂ : ℂ) (hc₁ : ‖c₁‖ ≤ 1) :
    p1cecSec β p1cecF m₁ c₁ c₂ + p1ijSec β c₁ = p1ijW β m₁ c₁ c₂ := by
  funext y
  change p1cecB β p1cecF m₁ c₁ c₂ (p1cecG 1 y) + p1cecC β p1cecF m₁ c₁ c₂ (p1cecG 2 y) +
    p1ijB β c₁ (p1cecG 1 y) = _
  rw [p1ijW, add_right_comm]
  congr 1
  generalize p1cecG 1 y = z
  rw [p1cecB]
  by_cases hz : z = pt 2
  · rw [hz, etaGv_pt2, smul_zero, p1ijB_pt2, add_zero]
  by_cases h1 : 1 ≤ ‖sig z‖
  · rw [p1ijB_of_one_le hβ _ h1, p1cecIn_eq_one hβ h1, one_smul, add_zero]
  · have hcw : etaCw β (ntM m₁ c₁) (sig z) = 1 := by
      by_cases h0 : sig z = 0
      · rw [etaCw, if_pos h0]
      · refine etaCw_eq_one hβ ?_
        have hl : Real.log ‖sig z‖ ≤ 0 :=
          Real.log_nonpos (norm_nonneg _) (not_le.1 h1).le
        have hl' : Real.log ‖sig z‖ / (2 * Real.pi) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hl (by positivity)
        linarith [ntM_ge (m₁ := m₁) hc₁]
    have e : etaGv β (p1cecPB p1cecF) m₁ c₁ c₂ z = p1cecF (c₁ * sig z) := by
      rw [etaGv_of_ne hz, hcw, one_smul]
      change p1cecF (c₁ * sig z) - p1cecF 0 = _
      rw [p1cecF_zero, sub_zero]
    rw [e, p1ijB, sub_smul, one_smul, add_sub_cancel]

/-- **The section of `V₀(a)`** is `p1ijW` at `(c(a₁), c(a₂))`. -/
theorem p1ijV_sec {a : ℂ × ℂ} (h : ‖nodeDef212_cc a.1‖ ≤ 1 ∧ ‖nodeDef212_cc a.2‖ ≤ 1) :
    p1teSec C (p1ijV C hβ hR a) = p1ijW β m₁ (nodeDef212_cc a.1) (nodeDef212_cc a.2) := by
  rw [← p1ij_sum_eq hβ hR.two_le _ h.1, ← p1cecTau_sec C hβ hR h]
  funext y
  set c := nodeDef212_cc a.1 with hc
  rw [← p1teEv_apply, p1ijV, map_add, map_add, map_smul, map_smul, p1teEv_apply, p1teEv_apply,
    p1teEv_apply, p1ijTail_sec, p1ijTail_sec, ← hc]
  change _ = p1teSec C (p1cecTau C hβ hR a) y + p1ijSec β c y
  congr 1
  have e : c = c.re • (1 : ℂ) + c.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [e, p1ijSec_add, p1ijSec_smul, p1ijSec_smul]
  rfl

/-- **`a ↦ V₀(a)` is continuous** on `|a₁|, |a₂| < 1/2`, `a₁ = 0` and `a₂ = 0` included. -/
theorem continuousAt_p1ijV {a₀ : ℂ × ℂ} (h₁ : ‖a₀.1‖ < 1 / 2) (h₂ : ‖a₀.2‖ < 1 / 2) :
    ContinuousAt (p1ijV C hβ hR) a₀ := by
  have hcc : Continuous fun a : ℂ × ℂ => nodeDef212_cc a.1 :=
    nodeDef212_continuous_cc.comp continuous_fst
  exact (continuousAt_p1cecTau C hβ hR h₁ h₂).add
    (((Complex.continuous_re.comp hcc).smul continuous_const).add
      ((Complex.continuous_im.comp hcc).smul continuous_const)).continuousAt

lemma p1ijW_zero (c₂ : ℂ) : p1ijW β m₁ 0 c₂ = 0 := by
  funext y
  have h : ∀ (Φ : ℂ × ℂ → E2) (c q : ℂ), (∀ w, Φ (q, c * w) = Φ (q, 0)) → ∀ z,
      etaGv β Φ m₁ c q z = 0 := fun Φ c q hΦ z => by
    by_cases hz : z = pt 2
    · rw [hz, etaGv_pt2]
    · rw [etaGv_of_ne hz, hΦ, sub_self, smul_zero]
  rw [p1ijW, p1cecC, h _ _ _ fun w => by simp [p1cecPB], h _ _ _ fun w => by simp [p1cecPC],
    add_zero]
  rfl

/-- **`V₀(0, a₂) = 0`.** -/
theorem p1ijV_zero {a₂ : ℂ} (h₂ : ‖a₂‖ < 1 / 2) : p1ijV C hβ hR (0, a₂) = 0 := by
  have h := p1ijV_sec C hβ hR (a := (0, a₂)) ⟨p1cec_cc_zero_le, p1cec_cc_le h₂⟩
  rw [show ((0 : ℂ), a₂).1 = 0 from rfl, nodeDef212_cc_zero, p1ijW_zero] at h
  have hr := (p1teSec_spec C (p1ijV C hβ hR (0, a₂))).2.2
  rw [h] at hr
  exact Subtype.ext (secRep_unique (A := C.ntAtlas) hr isRep_zero)

end Two

end GWMemoir
