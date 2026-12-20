import GWMemoir.P1GlGl28

/-!
# The one-node chart into the model at a smooth centre: the input of the inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the norms of
`H^{3,δ₀}_c(S, u*TQ)` as finite sums of semi-norms), Lemmas 3.14–3.17 and Theorem 3.13
(pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1GlGl28`.

The input of the composition operator of the inverse at a smooth centre `u` is the section
`y' ↦ ι_{u(Θ_a⁻¹ y')} ξ(Θ_a⁻¹ y')` of `S² × ℝ³` (`p1g28V`).  As in `GWMemoir.P1NSmInv11` and
`GWMemoir.P1NSmInv13` (the case `u = id`):

* `p1g29Mi`: the block multiplier from the blocks of the atlas `As` read at `u`
  (`reAtlasD u As`) to those of the constant atlas of `As` with values in `ℝ³`, with
  coefficients `χ'(p) e_k*(Dφ_{u z}⁻¹(φ_{u z}(u(y_p))) e_l)` on the disc of centre `z`;
  **`p1g29Mi_isRep`**: it maps the representatives of `ξ` to those of `y ↦ ι_{u y} ξ(y)`;
* **`p1g29_exists_xiFam`**: composed with the family `η ↦ η ∘ Θ_a⁻¹` (`p1nse_exists_thiFam`), a
  family in the class `IsScFam n` for every `n` mapping the representatives of `ξ` to those of
  `p1g28V s u a ξ`.

The cut-off `χ'` (`p1g29Chi`) equals `1` where `discCut ≠ 0` and has support in `r² ≤ 5/32`,
inside the interior of `KP`, where `u(y_p)` lies in the chart at `u(z)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. A cut-off -/

/-- The cut-off `χ'(p) = smoothTransition(10 - 64 r²)`. -/
def p1g29Chi (p : ℝ × ℝ) : ℝ := Real.smoothTransition (10 - 64 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2))

lemma contDiff_p1g29Chi : ContDiff ℝ ∞ p1g29Chi := by
  unfold p1g29Chi; exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma tsupport_p1g29Chi :
    tsupport p1g29Chi ⊆ {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 5 / 32} := by
  refine closure_minimal (fun p hp => ?_) (isClosed_le (by fun_prop) continuous_const)
  simp only [mem_setOf_eq]
  by_contra h
  exact hp (Real.smoothTransition.zero_of_nonpos (by push Not at h; linarith))

lemma tsupport_p1g29Chi_KP : tsupport p1g29Chi ⊆ KP := fun p hp => by
  have := tsupport_p1g29Chi hp
  simp only [mem_setOf_eq] at this
  simp only [KP, mem_ofPred_eq]
  linarith

lemma p1g29_r_of_discCut {p : ℝ × ℝ} (h : discCut p ≠ 0) :
    p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := by
  by_contra h'
  exact h (Real.smoothTransition.zero_of_nonpos (by push Not at h'; linarith))

lemma discCut_mul_p1g29Chi (p : ℝ × ℝ) : discCut p * p1g29Chi p = discCut p := by
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul]
  · have hr := p1g29_r_of_discCut hdc
    have : p1g29Chi p = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [this, mul_one]

/-- A product with a cut-off whose support lies in an open set where the other factor is smooth
is smooth. -/
lemma p1g29_contDiff_mul {f g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ U) (hf : ∀ p ∈ U, ContDiffAt ℝ ∞ f p) :
    ContDiff ℝ ∞ (fun p => g p * f p) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p ∈ tsupport g
  · exact hg.contDiffAt.mul (hf p (hgs hp))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with p' hp'
    change g p' * f p' = 0
    rw [show g p' = 0 from hp', zero_mul]

/-! ## 2. The reading in `ℝ³` at the centre -/

section Mi

variable {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (hDu : DiscsInChartsAt uC As)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The chart point `φ_{u z}(u(y_p))` of the image of the disc point. -/
def p1g29W (z : S2) (ε : ℝ) (p : ℝ × ℝ) : E2 :=
  extChartAt 𝓘(ℝ, E2) (uC z) (uC (p1nsDp z ε p))

include hu in
lemma contDiffAt_p1g29W {z : S2} {ε : ℝ} {p : ℝ × ℝ}
    (hp : uC (p1nsDp z ε p) ∈ (extChartAt 𝓘(ℝ, E2) (uC z)).source) :
    ContDiffAt ℝ ∞ (p1g29W (uC := uC) z ε) p := by
  have hDp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (p1nsDp z ε) :=
    (contMDiff_s2_symm z).comp (contDiff_p1nsPl z ε).contMDiff
  have hs : uC (p1nsDp z ε p) ∈ (chartAt E2 (uC z)).source := by
    rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have h := (contMDiffAt_extChartAt' hs).comp p (hu.contMDiffAt.comp p hDp.contMDiffAt)
  exact contMDiffAt_iff_contDiffAt.1 h

/-- The coefficient of the reading in `ℝ³` at the centre `u` on the disc `i`. -/
def p1g29Mic (o : SIx (p1nsCst E3 As)) (t : SIx (reAtlasD uC As hDu)) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then p1g29Chi p *
    crd o.2 (fderiv ℝ (chartInv (uC (As.center o.1)))
      (p1g29W (uC := uC) (As.center o.1) (As.ε o.1) p) (Module.finBasis ℝ E2 t.2))
  else 0

include hu in
lemma contDiff_p1g29Mic (o : SIx (p1nsCst E3 As)) (t : SIx (reAtlasD uC As hDu)) :
    ContDiff ℝ ∞ (p1g29Mic As hDu o t) := by
  unfold p1g29Mic
  split_ifs
  · refine p1g29_contDiff_mul contDiff_p1g29Chi
      (U := {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 3 / 16})
      (tsupport_p1g29Chi.trans fun p hp => by simp only [mem_setOf_eq] at hp ⊢; linarith)
      fun p hp => ?_
    have hKP : p ∈ KP := by
      simp only [mem_setOf_eq] at hp; simp only [KP, mem_ofPred_eq]; linarith
    have hsrc := hDu o.1 p hKP
    have hW := contDiffAt_p1g29W hu hsrc
    have h1 : ContDiff ℝ ∞ (fderiv ℝ (chartInv (uC (As.center o.1)))) :=
      (contDiff_chartInv _).fderiv_right (m := ∞) (by simp)
    exact ((LinearMap.toContinuousLinearMap (crd o.2)).contDiff.contDiffAt).comp p
      ((h1.contDiffAt.comp p hW).clm_apply contDiffAt_const)
  · exact contDiff_const

lemma tsupport_p1g29Mic (o : SIx (p1nsCst E3 As)) (t : SIx (reAtlasD uC As hDu)) :
    tsupport (p1g29Mic As hDu o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport p1g29Chi).trans tsupport_p1g29Chi_KP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1g29Mic
  split_ifs <;> simp [h0]

/-- **The reading in `ℝ³` at the centre `u`** on the blocks of `As` read at `u`. -/
def p1g29Mi :
    ScOperator (blocks (reAtlasD uC As hDu) δ h0 hmono) (blocks (p1nsCst E3 As) δ h0 hmono) :=
  p1nsMul δ h0 hmono (p1g29Mic As hDu) (contDiff_p1g29Mic hu As hDu) (tsupport_p1g29Mic As hDu)

/-- **The reading in `ℝ³` at the centre `u` maps the representatives of `ξ` to those of
`y ↦ ι_{u y} ξ(y)`.** -/
theorem p1g29Mi_isRep {ξ : Section E2 sphere3} {v : (blocks (reAtlasD uC As hDu) δ h0 hmono) 0}
    (hv : IsRep (A := reAtlasD uC As hDu) ξ v) :
    IsRep (A := p1nsCst E3 As) (fun y => incD (uC y) (ξ y)) (p1g29Mi hu As hDu δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E3 As)).elim j⟩
  filter_upwards [coeFn_p1nsMul (A := reAtlasD uC As hDu) (A' := p1nsCst E3 As) (p1g29Mic As hDu)
    (contDiff_p1g29Mic hu As hDu) (tsupport_p1g29Mic As hDu) v (i, k),
    ae_all_iff.2 fun t : SIx (reAtlasD uC As hDu) => hv.1 t.1 t.2] with p h1 h2
  change (H.val ((p1nsMul δ h0 hmono (p1g29Mic As hDu) (contDiff_p1g29Mic hu As hDu)
    (tsupport_p1g29Mic As hDu) 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [h1]
  simp only [discBlock] at h2
  simp only [h2]
  have e : ∀ t : SIx (reAtlasD uC As hDu), p1g29Mic As hDu (i, k) t p *
      discRep (reAtlasD uC As hDu) t.1 t.2 ξ p =
      if i.val = t.1.val then p1g29Chi p * crd k (fderiv ℝ (chartInv (uC (As.center i)))
        (p1g29W (uC := uC) (As.center i) (As.ε i) p)
        (Module.finBasis ℝ E2 t.2)) * discRep (reAtlasD uC As hDu) t.1 t.2 ξ p else 0 :=
    fun t => by unfold p1g29Mic; split_ifs <;> simp
  set z : S2 := As.center i
  set x : S2 := p1nsDp z (As.ε i) p with hx
  set W := p1g29W (uC := uC) z (As.ε i) p
  rw [Finset.sum_congr rfl fun t _ => e t]
  refine (p1ns_sum_diag (n := As.nd) (m := Module.finrank ℝ E2) i
    (fun t : Fin As.nd × Fin (Module.finrank ℝ E2) => p1g29Chi p * crd k (fderiv ℝ
      (chartInv (uC z)) W (Module.finBasis ℝ E2 t.2)) *
        discRep (reAtlasD uC As hDu) t.1 t.2 ξ p)).trans ?_
  rw [p1nse_discRep_cst]
  have hdr : ∀ l, discRep (reAtlasD uC As hDu) i l ξ p = discCut p *
      crd l (tangentCoordChange 𝓘(ℝ, E2) (uC x) (uC z) (uC x) (ξ x)) := fun l => rfl
  simp only [hdr]
  have e1 : ∀ l, p1g29Chi p * crd k (fderiv ℝ (chartInv (uC z)) W (Module.finBasis ℝ E2 l)) *
      (discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) (uC x) (uC z) (uC x) (ξ x))) =
      discCut p * (crd k (fderiv ℝ (chartInv (uC z)) W (Module.finBasis ℝ E2 l)) *
        crd l (tangentCoordChange 𝓘(ℝ, E2) (uC x) (uC z) (uC x) (ξ x))) := fun l => by
    have := discCut_mul_p1g29Chi p
    calc _ = (discCut p * p1g29Chi p) * (crd k (fderiv ℝ (chartInv (uC z)) W
          (Module.finBasis ℝ E2 l)) *
            crd l (tangentCoordChange 𝓘(ℝ, E2) (uC x) (uC z) (uC x) (ξ x))) := by ring
      _ = _ := by rw [this]
  simp only [e1, ← Finset.mul_sum]
  erw [p1ns_sum_crd]
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hKP : p ∈ KP := by
    have := p1g29_r_of_discCut hdc
    simp only [KP, mem_ofPred_eq]; linarith
  have hxs : uC x ∈ (extChartAt 𝓘(ℝ, E2) (uC z)).source := hDu i p hKP
  have hWx : (extChartAt 𝓘(ℝ, E2) (uC z)).symm W = uC x :=
    (extChartAt 𝓘(ℝ, E2) (uC z)).left_inv hxs
  have e2 := incD_tcc (uC z) W (tangentCoordChange 𝓘(ℝ, E2) (uC x) (uC z) (uC x) (ξ x))
  have e3 : ∀ q : S2, q = uC x →
      incD q (tangentCoordChange 𝓘(ℝ, E2) (uC z) q q
        (tangentCoordChange 𝓘(ℝ, E2) (uC x) (uC z) (uC x) (ξ x))) =
        fderiv ℝ (chartInv (uC z)) W (tangentCoordChange 𝓘(ℝ, E2) (uC x) (uC z) (uC x) (ξ x)) →
      incD (uC x) (ξ x) =
        fderiv ℝ (chartInv (uC z)) W (tangentCoordChange 𝓘(ℝ, E2) (uC x) (uC z) (uC x) (ξ x)) := by
    rintro q rfl h
    rwa [s2_tcc_inv (uC z) (uC x) hxs] at h
  rw [← e3 _ hWx e2]

end Mi

/-! ## 3. The family of the input -/

section Xi

variable {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (hDu : DiscsInChartsAt uC As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

include hu in
/-- **The section of the model moved by `Θ_a⁻¹`, read in `ℝ³`**: near every `a₀` with
`0 < |a₀| < 1/2`, a family from the blocks of `As` read at `u` to the blocks of the constant atlas
with values in `ℝ³`, in the class `IsScFam n` for every `n`, mapping the representatives of `ξ`
to those of `p1g28V s u a ξ`. -/
theorem p1g29_exists_xiFam (s : Fin 3) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
          (blocks (p1nsCst E3 As) δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks (reAtlasD uC As hDu) δs h0s hmonos)
          (blocks (p1nsCst E3 As) δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (ξ : Section E2 sphere3) (v : (blocks (reAtlasD uC As hDu) δs h0s hmonos) 0),
          IsRep (A := reAtlasD uC As hDu) ξ v →
          IsRep (A := p1nsCst E3 As) (p1g28V s uC a ξ) (U a 0 v) := by
  obtain ⟨B, hBo, ha₀B, hBΛ, U, hU, hUr⟩ :=
    p1nse_exists_thiFam s (p1nsCst E3 As) δs h0s hmonos ha₀
  refine ⟨B, hBo, ha₀B, hBΛ, fun a => (U a).comp (p1g29Mi hu As hDu δs h0s hmonos),
    fun n => ?_, fun a ha ξ v hv => ?_⟩
  · exact IsScFam.comp (X := blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (Y := blocks (p1nsCst E3 As) δs h0s hmonos)
      (Z := blocks (p1nsCst E3 As) δs h0s hmonos) (S := U)
      (T := fun _ => p1g29Mi hu As hDu δs h0s hmonos) hBo (hU n)
      (isScFam_const n B (p1g29Mi hu As hDu δs h0s hmonos))
  · exact hUr a ha (fun y => incD (uC y) (ξ y)) (p1g29Mi hu As hDu δs h0s hmonos 0 v)
      (p1g29Mi_isRep hu As hDu δs h0s hmonos hv)

end Xi

end GWMemoir
