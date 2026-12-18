import GWMemoir.P1NN22
import GWMemoir.P1NSmInv19

/-!
# Two ghost-bubble charts of one stratum: the main-sphere part in the blocks of the nodal atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the norms of
`H^{3,δ₀}_c(S, u*TQ)` as finite sums of semi-norms) and Lemmas 3.14–3.17 (the transitions
between charts of the same type), for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The composition operator of `GWMemoir.p1nn_out_moved` gives the new section of the transition on
the main sphere as blocks of an atlas of `sphere3` (readings in the charts at the centres of the
discs).  This file carries a tangent field `F` of `S²`, given by such blocks, into the blocks of
the nodal atlas `p1NAtlas`, cut off near the node by a smooth `χ` (`1` at height `< 19/20`, `0`
near `e₂`):

  `F ↦ χ F ⊔ 0  =  φ F ⊔ 0  +  p1nseZinv θ (χ (1 − φ) Γ_{· → e₂} F ⊔ 0)`,

`φ = 1 − cut(9/10, 19/20)`, `θ = cut(3/5, 4/5)`.  The first part is the far part `p1nseFar` of
`GWMemoir.P1NSmInv14` (`GWMemoir.p1nfi_far_isRep`); the second reads `(1 − φ) F` in the chart of
`S²` at `e₂` (the block multiplier `p1nnMe`), transfers it with the cut-off `χ` to the constant
atlas of `twoSpheres` (`t4kk_transIn_side`, neck blocks included) and then to `p1NAtlas`
(`p1nseMt`).

* `p1nnCe`, `p1nnMec`, **`p1nnMe`**, **`p1nnMe_isRep`**: the reading in the chart at `e₂`,
  `v ~ F ↦ (1 − φ) Γ_{· → e₂} F`;
* `p1nnTr`, `p1nnTr_spec`: the transfer with the cut-off `χ`;
* **`p1nnMain`**, **`p1nnMain_isRep`**: the sc-operator `blocks(sphere3) → blocks(p1NAtlas)`
  mapping the representatives of `F` to those of `χ F ⊔ 0`;
* **`p1nn_main_moved`**: composed with the output of `GWMemoir.p1nn_out_moved`, an sc-smooth map
  `x ↦ W(x)` into the blocks of `p1NAtlas` representing `χ ex⁻¹(g(N K)) ⊔ 0`;
* **`p1nn_main_eq_new`**, **`p1nn_main_rep_new`**: where `χ ≠ 0` only at points `y` with the
  height of `μ y` at most `h₁`, this is `χ η'(inl ·) ⊔ 0` for the new section `η'` of the
  transition;
* `p1nnChiW`, `p1nn_chiW_witness`: a cut-off with the hypotheses on `χ`, satisfying the height
  hypothesis for `μ = id`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. The reading in the chart at `e₂` on the blocks of `sphere3` -/

section Me

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The cut-off `1 − φ = cut(9/10, 19/20)`. -/
abbrev p1nnCe : S2 → ℝ := p1nsCut (9 / 10) (19 / 20)

lemma p1nnCe_zero {y : S2} (hy : p1nsHt y ≤ 9 / 10) : p1nnCe y = 0 :=
  p1nsCut_eq_zero (by norm_num) hy

/-- The coefficient of the reading in the chart at `e₂` on the disc `i`:
`χ(p) (1 − φ)(y_p) e_k*(Γ_{z → e₂}(y_p) e_l)`. -/
def p1nnMec (o : SIx (p1nsCst E2 As)) (t : SIx As) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then chiP p * p1nnCe (p1nsDp (As.center o.1) (As.ε o.1) p) *
    crd o.2 (tangentCoordChange 𝓘(ℝ, E2) (As.center o.1) (pt 2 : S2)
      (p1nsDp (As.center o.1) (As.ε o.1) p) (Module.finBasis ℝ E2 t.2))
  else 0

lemma contDiff_p1nnMec (o : SIx (p1nsCst E2 As)) (t : SIx As) :
    ContDiff ℝ ∞ (p1nnMec As o t) := by
  unfold p1nnMec
  split_ifs
  · set z := As.center o.1
    have hθd : ContDiff ℝ ∞ fun p => p1nnCe (p1nsDp z (As.ε o.1) p) :=
      contMDiff_iff_contDiff.1 ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp z (As.ε o.1)))
    have hht : Continuous fun p => p1nsHt (p1nsDp z (As.ε o.1) p) :=
      contMDiff_p1nsHt.continuous.comp (contMDiff_p1nsDp z (As.ε o.1)).continuous
    refine contDiff_mul_of_compact (contDiff_chiP.mul hθd)
      (K := {p | 9 / 10 ≤ p1nsHt (p1nsDp z (As.ε o.1) p)})
      (U := {p | p1nsDp z (As.ε o.1) p ∈ (extChartAt 𝓘(ℝ, E2) z).source ∩
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source})
      (fun p hp => by
        simp only [Set.mem_ofPred_eq, not_le] at hp
        rw [p1nnCe_zero hp.le, mul_zero])
      (isClosed_le continuous_const hht)
      (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).preimage
        (contMDiff_p1nsDp z (As.ε o.1)).continuous)
      (fun p hp => ⟨p1nsDp_mem_source z _ p, p1ns_mem_source_pt2 (by
        simp only [Set.mem_ofPred_eq] at hp; linarith)⟩)
      (p1ns_contDiffOn_tcc z (pt 2) (contMDiff_p1nsDp z (As.ε o.1)) o.2 t.2)
  · exact contDiff_const

lemma tsupport_p1nnMec (o : SIx (p1nsCst E2 As)) (t : SIx As) :
    tsupport (p1nnMec As o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1nnMec
  split_ifs <;> simp [h0]

/-- **The reading in the chart at `e₂`**: from the blocks of `sphere3` (readings at the centres)
to the blocks of its constant atlas with values in `ℝ²`. -/
def p1nnMe : ScOperator (blocks As δ h0 hmono) (blocks (p1nsCst E2 As) δ h0 hmono) :=
  p1nsMul δ h0 hmono (p1nnMec As) (contDiff_p1nnMec As) (tsupport_p1nnMec As)

/-- **The reading in the chart at `e₂` maps the representatives of `F` to those of
`(1 − φ) Γ_{· → e₂} F`.** -/
theorem p1nnMe_isRep {F : Section E2 sphere3} {v : (blocks As δ h0 hmono) 0}
    (hv : IsRep (A := As) F v) :
    IsRep (A := p1nsCst E2 As)
      (fun y => p1nnCe y • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (F y))
      (p1nnMe As δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  filter_upwards [coeFn_p1nsMul (A := As) (A' := p1nsCst E2 As) (p1nnMec As)
    (contDiff_p1nnMec As) (tsupport_p1nnMec As) v (i, k),
    ae_all_iff.2 fun t : SIx As => hv.1 t.1 t.2] with p h1 h2
  change (H.val ((p1nsMul δ h0 hmono (p1nnMec As) (contDiff_p1nnMec As)
    (tsupport_p1nnMec As) 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [h1]
  simp only [discBlock] at h2
  simp only [h2]
  have e : ∀ t : SIx As, p1nnMec As (i, k) t p * discRep As t.1 t.2 F p =
      if i.val = t.1.val then chiP p * p1nnCe (p1nsDp (As.center i) (As.ε i) p) *
        crd k (tangentCoordChange 𝓘(ℝ, E2) (As.center i) (pt 2 : S2)
          (p1nsDp (As.center i) (As.ε i) p) (Module.finBasis ℝ E2 t.2)) *
            discRep As t.1 t.2 F p else 0 := fun t => by
    unfold p1nnMec
    split_ifs
    · rfl
    · exact zero_mul _
  rw [Finset.sum_congr rfl fun t _ => e t]
  refine (p1ns_sum_diag (n := As.nd) (m := Module.finrank ℝ E2) i
    (fun t : Fin As.nd × Fin (Module.finrank ℝ E2) => chiP p *
      p1nnCe (p1nsDp (As.center i) (As.ε i) p) *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (As.center i) (pt 2 : S2)
        (p1nsDp (As.center i) (As.ε i) p) (Module.finBasis ℝ E2 t.2)) *
        discRep As t.1 t.2 F p)).trans ?_
  rw [p1nse_discRep_cst]
  have hL : ∀ l, chiP p * p1nnCe (p1nsDp (As.center i) (As.ε i) p) *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (As.center i) (pt 2 : S2)
        (p1nsDp (As.center i) (As.ε i) p) (Module.finBasis ℝ E2 l)) * discRep As i l F p =
      discCut p * p1nnCe (p1nsDp (As.center i) (As.ε i) p) *
        (crd k (tangentCoordChange 𝓘(ℝ, E2) (As.center i) (pt 2 : S2)
          (p1nsDp (As.center i) (As.ε i) p) (Module.finBasis ℝ E2 l)) *
          crd l (tangentCoordChange 𝓘(ℝ, E2) (p1nsDp (As.center i) (As.ε i) p) (As.center i)
            (p1nsDp (As.center i) (As.ε i) p) (F (p1nsDp (As.center i) (As.ε i) p)))) :=
    fun l => by
      rw [p1nse_discRep_id]
      have := discCut_mul_chiP p
      calc _ = (discCut p * chiP p) * p1nnCe (p1nsDp (As.center i) (As.ε i) p) *
            (crd k (tangentCoordChange 𝓘(ℝ, E2) (As.center i) (pt 2 : S2)
              (p1nsDp (As.center i) (As.ε i) p) (Module.finBasis ℝ E2 l)) *
            crd l (tangentCoordChange 𝓘(ℝ, E2) (p1nsDp (As.center i) (As.ε i) p) (As.center i)
              (p1nsDp (As.center i) (As.ε i) p) (F (p1nsDp (As.center i) (As.ε i) p)))) := by
            ring
        _ = _ := by rw [this]
  rw [Finset.sum_congr rfl fun l _ => hL l, ← Finset.mul_sum, p1ns_sum_crd]
  have hxs := p1nsDp_mem_source (As.center i) (As.ε i) p
  rw [map_smul, smul_eq_mul]
  by_cases hx2 : p1nsDp (As.center i) (As.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
  · erw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hxs⟩, hx2⟩]
    rw [mul_assoc]
    rfl
  · have h0 : p1nnCe (p1nsDp (As.center i) (As.ε i) p) = 0 := p1nnCe_zero (by
      by_contra h
      exact hx2 (p1ns_mem_source_pt2 (by linarith [not_le.1 h])))
    rw [h0]; ring

end Me

/-! ## 2. The transfer with a cut-off near the node and the operator into `p1NAtlas` -/

section Main

/-- The cut-off `θ = cut(3/5, 4/5)` of the transfer from the chart at `e₂`. -/
abbrev p1nnTh : S2 → ℝ := p1nsCut (3 / 5) (4 / 5)

lemma contMDiff_p1nnTh : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nnTh := contMDiff_p1nsCut _ _

lemma p1nnTh_zero : ∀ y, p1nsHt y ≤ -1 / 2 → p1nnTh y = 0 :=
  fun _ hy => p1nsCut_eq_zero (by norm_num) (by linarith)

lemma p1nnTh_one : ∀ y, 9 / 10 ≤ p1nsHt y → p1nnTh y = 1 :=
  fun _ hy => p1nsCut_eq_one (by norm_num) (by linarith)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)

/-- **The transfer with the cut-off `χ`** from the constant atlas of `sphere3` with values in
`ℝ²` to the constant atlas of `twoSpheres` (`t4kk_transIn_side`). -/
def p1nnTr : ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (blocks (p1nsCst E2 A) δ h0 hmono) :=
  (t4kk_transIn_side (p1nsCst E2 As) δs h0s hmonos (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) true χ hχ).choose

lemma p1nnTr_spec (ξ : S2 → E2) (x : (blocks (p1nsCst E2 As) δs h0s hmonos) 0)
    (hx : IsRep (A := p1nsCst E2 As) ξ x) :
    IsRep (A := p1nsCst E2 A) (t4kkExt true (fun y => χ y • ξ y))
      (p1nnTr hA δ h0 hmono As δs h0s hmonos χ hχ 0 x) :=
  (t4kk_transIn_side (p1nsCst E2 As) δs h0s hmonos (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) true χ hχ).choose_spec ξ x hx

/-- **The main-sphere operator into `p1NAtlas`**: the far part plus the reading in the chart at
`e₂`, transferred with the cut-off `χ` and carried into `p1NAtlas` by `p1nseMt`. -/
def p1nnMain : ScOperator (blocks As δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono) :=
  p1nseFar hA δ h0 hmono As δs h0s hmonos +
    (p1nseMt hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero).comp
      ((p1nnTr hA δ h0 hmono As δs h0s hmonos χ hχ).comp (p1nnMe As δs h0s hmonos))

lemma p1nnMain_apply (v : (blocks As δs h0s hmonos) 0) :
    p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ 0 v =
      p1nseFar hA δ h0 hmono As δs h0s hmonos 0 v +
        p1nseMt hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero 0
          (p1nnTr hA δ h0 hmono As δs h0s hmonos χ hχ 0 (p1nnMe As δs h0s hmonos 0 v)) := rfl

/-- The two parts add up to `χ F ⊔ 0` when `χ = 1` at height `< 19/20`. -/
lemma p1nn_main_sec_eq (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) (F : S2 → E2) :
    p1nseF0 (fun y => p1nsPhi y • F y) + p1nseZinv p1nnTh (t4kkExt true (fun y => χ y •
      (p1nnCe y • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (F y)))) =
      p1nseF0 (fun y => χ y • F y) := by
  funext w
  rcases w with y | y
  · change p1nsPhi y • F y + p1nnTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      (χ y • (p1nnCe y • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (F y))) = χ y • F y
    have hφ : p1nsPhi y = 1 - p1nnCe y := rfl
    by_cases hy : p1nsHt y ≤ 9 / 10
    · rw [p1nnCe_zero hy, zero_smul, smul_zero, map_zero, smul_zero, add_zero, hφ,
        p1nnCe_zero hy, sub_zero, hχ1 y (by linarith)]
    · have hy' : 9 / 10 < p1nsHt y := not_le.1 hy
      have hs : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
        p1ns_mem_source_pt2 (by linarith)
      rw [p1nnTh_one y hy'.le, one_smul, map_smul, map_smul,
        tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hs⟩, mem_extChartAt_source y⟩,
        tangentCoordChange_self (mem_extChartAt_source y), hφ]
      by_cases h2 : p1nsHt y < 19 / 20
      · rw [hχ1 y h2, one_smul, ← add_smul, sub_add_cancel]
      · rw [show p1nnCe y = 1 from p1nsCut_eq_one (by norm_num) (not_lt.1 h2), sub_self,
          zero_smul, zero_add, one_smul]
  · change (0 : E2) + (0 : E2) = 0
    rw [add_zero]

/-- **The main-sphere operator maps the representatives of `F` to those of `χ F ⊔ 0`**, for `χ`
equal to `1` at height `< 19/20` and vanishing near `e₂` (with `s₀ = 1`). -/
theorem p1nnMain_isRep (hs : ∀ j, A.s0 j = 1) (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1)
    {F : S2 → E2} {v : (blocks As δs h0s hmonos) 0} (hv : IsRep (A := As) F v) :
    IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • F y))
      (p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ 0 v) := by
  have h1 := p1nfi_far_isRep hA δ h0 hmono As δs h0s hmonos hs hv
  have h2 := p1nnMe_isRep As δs h0s hmonos hv
  have h3 := p1nnTr_spec hA δ h0 hmono As δs h0s hmonos χ hχ _ _ h2
  have h4 := p1nseMt_isRep hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero hs p1nnTh_one h3
  have h5 := h1.add h4
  rw [p1nnMain_apply]
  convert h5 using 1
  exact (p1nn_main_sec_eq χ hχ1 F).symm

/-- **The main-sphere operator is sc-smooth.** -/
theorem isScSmooth_p1nnMain {X : ScBanach} {V : Set (X 0)} (hV : IsOpen V)
    {Y : X 0 → (blocks As δs h0s hmonos) 0} (hY : IsScSmooth V Y) :
    IsScSmooth V (fun x => p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ 0 (Y x)) :=
  IsScSmooth.comp (p1nsi_isScDomain hV) (isScDomain_univ _)
    ((p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ).isScSmooth (isScDomain_univ _)) hY
    (mapsTo_univ _ _)

end Main

/-! ## 3. The new section on the main sphere in the blocks of `p1NAtlas` -/

section Moved

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

include hG h1 δs h0s hmonos in
/-- **The new section on the main sphere as an sc-smooth map into the blocks of `p1NAtlas`**:
under the hypotheses of `GWMemoir.p1nn_out_moved` and for a cut-off `χ` equal to `1` at height
`< 19/20` and vanishing near `e₂`, an sc-smooth `W` on the open set
`V = {‖x‖ < r, ι⁻¹(κ₀ + G x) ∈ B}` such that, where `ρ = 1` at the parameter and the margin
holds, `W(x)` represents `χ ex⁻¹(g(N K)) ⊔ 0`. -/
theorem p1nn_main_moved (GB : GlueData (p1nsCst E3 As)) (z : S2) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin 2 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nnLamU (p1nnQc z)) {m : ℝ} (hm : 0 < m) (κ₀ : E2) {r : ℝ}
    {G : EU 0 → E2} (hGc : ContinuousOn G {x | ‖x‖ < r})
    (hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r} G) {x₀ : EU 0}
    (hx₀ : t4zlR.symm (κ₀ + G x₀) ∈ p1nnLamQ (p1nnQc z))
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ B : Set ℂ, IsOpen B ∧ t4zlR.symm (κ₀ + G x₀) ∈ B ∧
      ∃ W : EU 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0,
        IsOpen {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} ∧
        IsScSmooth {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} W ∧
        ∀ x : EU 0, ‖x‖ < r → t4zlR.symm (κ₀ + G x) ∈ B →
          ρ (p1nnEnc (t4zlR.symm (κ₀ + G x))) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nnKq hA δ h0 hmono hD (p1nnQc z)
              ((t4zlR.symm (κ₀ + G x) : ℂ), x) y)) : S2) : E3)) →
          IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • p1NLocInv y
            (gf (retr (p1nnKq hA δ h0 hmono hD (p1nnQc z)
              ((t4zlR.symm (κ₀ + G x) : ℂ), x) y))))) (W x) := by
  obtain ⟨B, hBo, hB₀, Y, hVo, hVs, hY⟩ := p1nn_out_moved hA δ h0 hmono hD hG h1
    (δs := δs) (h0s := h0s) (hmonos := hmonos) GB z hg hρ hρs hm κ₀ hGc hGs hx₀
  exact ⟨B, hBo, hB₀, fun x => p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ 0 (Y x), hVo,
    isScSmooth_p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ hVo hVs,
    fun x hx hxB hρ1 hmar => p1nnMain_isRep hA δ h0 hmono As δs h0s hmonos χ hχ h1 hχ1
      (hY x hx hxB hρ1 hmar)⟩

/-- **The cut-off section is the cut-off new section of the transition**: for `η'` given by the
formula of the transition with a domain map `D` equal to `μ` at `inl y` and the height of `μ y`
at most `h₁` wherever `χ(y) ≠ 0`, `χ ex⁻¹(g(N K)) ⊔ 0 = χ η'(inl ·) ⊔ 0`. -/
theorem p1nn_main_eq_new {Qf : ℂ → S2} {gf : S2 → S2} (q : ((ScBanach.const ℂ).prod EU) 0)
    {η' : Section E2 twoSpheres} {Dm : S22 → S22}
    (hT : ∀ y, η' y = p1NLocInv (p1NFold y)
      (gf (p1NLoc.ex ⟨p1NFold (Dm y), p1NEta hA δ h0 hmono hD q.2 (Dm y)⟩)))
    (χ : S2 → ℝ) (hχμ : ∀ y, χ y ≠ 0 → Dm (Sum.inl y) = Sum.inl (p1nnMuQ Qf q.1 y) ∧
      p1nsHt (p1nnMuQ Qf q.1 y) ≤ p1nnH1) :
    p1nseF0 (fun y => χ y • p1NLocInv y (gf (retr (p1nnKq hA δ h0 hmono hD Qf q y)))) =
      p1nseF0 (fun y => χ y • η' (Sum.inl y)) := by
  refine congrArg p1nseF0 (funext fun y => ?_)
  by_cases h : χ y = 0
  · rw [h, zero_smul, zero_smul]
  · rw [p1nn_out_eq_new hA δ h0 hmono hD q hT (hχμ y h).1 (hχμ y h).2]

include hG h1 δs h0s hmonos in
/-- **The new section of the transition on the main sphere, cut off near the node, as an
sc-smooth map into the blocks of `p1NAtlas`**: `p1nn_main_moved` with `p1nn_main_eq_new`; at
every `x ∈ V` with `ρ = 1` at the parameter and the margin, `W(x)` represents `χ η'_x(inl ·) ⊔ 0`
for every `η'_x` given by the formula of the transition with a domain map equal to `μ` on the
support of `χ`, where the height of `μ y` is at most `h₁`. -/
theorem p1nn_main_rep_new (GB : GlueData (p1nsCst E3 As)) (z : S2) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {ρ : (Fin 2 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1nnLamU (p1nnQc z)) {m : ℝ} (hm : 0 < m) (κ₀ : E2) {r : ℝ}
    {G : EU 0 → E2} (hGc : ContinuousOn G {x | ‖x‖ < r})
    (hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r} G) {x₀ : EU 0}
    (hx₀ : t4zlR.symm (κ₀ + G x₀) ∈ p1nnLamQ (p1nnQc z))
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ B : Set ℂ, IsOpen B ∧ t4zlR.symm (κ₀ + G x₀) ∈ B ∧
      ∃ W : EU 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0,
        IsOpen {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} ∧
        IsScSmooth {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} W ∧
        ∀ x : EU 0, ‖x‖ < r → t4zlR.symm (κ₀ + G x) ∈ B →
          ρ (p1nnEnc (t4zlR.symm (κ₀ + G x))) = 1 →
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1nnKq hA δ h0 hmono hD (p1nnQc z)
              ((t4zlR.symm (κ₀ + G x) : ℂ), x) y)) : S2) : E3)) →
          ∀ (η' : Section E2 twoSpheres) (Dm : S22 → S22),
            (∀ y, η' y = p1NLocInv (p1NFold y) (gf (p1NLoc.ex ⟨p1NFold (Dm y),
              p1NEta hA δ h0 hmono hD x (Dm y)⟩))) →
            (∀ y, χ y ≠ 0 → Dm (Sum.inl y) =
              Sum.inl (p1nnMuQ (p1nnQc z) (t4zlR.symm (κ₀ + G x)) y) ∧
              p1nsHt (p1nnMuQ (p1nnQc z) (t4zlR.symm (κ₀ + G x)) y) ≤ p1nnH1) →
            IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • η' (Sum.inl y))) (W x) := by
  obtain ⟨B, hBo, hB₀, W, hVo, hVs, hW⟩ := p1nn_main_moved hA δ h0 hmono hD hG h1 δs h0s hmonos
    GB z hg hρ hρs hm κ₀ hGc hGs hx₀ χ hχ hχ1
  refine ⟨B, hBo, hB₀, W, hVo, hVs, fun x hx hxB hρ1 hmar η' Dm hT hχμ => ?_⟩
  have e := p1nn_main_eq_new hA δ h0 hmono hD (Qf := p1nnQc z) (gf := gf)
    (((t4zlR.symm (κ₀ + G x) : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) hT χ hχμ
  rw [← e]
  exact hW x hx hxB hρ1 hmar

end Moved

/-! ## 4. Witness -/

lemma p1nn_nineteen_twentieths_lt_h1 : (19 / 20 : ℝ) < p1nnH1 := by
  have he : Real.exp (-12 * Real.pi) < 1 / 49 := by
    have h1 : Real.exp (-12 * Real.pi) < Real.exp (-2 * Real.pi + -2 * Real.pi) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    rw [Real.exp_add] at h1
    have h2 := p1ns_exp_lt
    have h3 := Real.exp_pos (-2 * Real.pi)
    nlinarith
  have hp := Real.exp_pos (-12 * Real.pi)
  rw [p1nnH1, lt_div_iff₀ (by linarith)]
  linarith

/-- **A cut-off for the main-sphere operator**: `1` at height `≤ 19/20`, `0` at height `≥ h₁`. -/
def p1nnChiW : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := p1nsCutS' (19 / 20) p1nnH1

lemma p1nnChiW_near : ∀ᶠ y in 𝓝 (pt 2), p1nnChiW y = 0 := by
  have hc : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hm : ∀ᶠ y in 𝓝 (pt 2), p1nnH1 < p1nsHt y :=
    hc.continuousAt.eventually (lt_mem_nhds (by rw [p1nsHt_pt2]; exact p1nnH1_lt_one))
  filter_upwards [hm] with y hy
  change 1 - p1nsCut (19 / 20) p1nnH1 y = 0
  rw [p1nsCut_eq_one p1nn_nineteen_twentieths_lt_h1 hy.le, sub_self]

lemma p1nnChiW_one (y : S2) (hy : p1nsHt y < 19 / 20) : p1nnChiW y = 1 := by
  change 1 - p1nsCut (19 / 20) p1nnH1 y = 1
  rw [p1nsCut_eq_zero p1nn_nineteen_twentieths_lt_h1 hy.le, sub_zero]

lemma p1nnChiW_ht {y : S2} (hy : p1nnChiW y ≠ 0) : p1nsHt y ≤ p1nnH1 := by
  by_contra h
  apply hy
  change 1 - p1nsCut (19 / 20) p1nnH1 y = 0
  rw [p1nsCut_eq_one p1nn_nineteen_twentieths_lt_h1 (not_le.1 h).le, sub_self]

/-- **Witness**: `p1nnChiW` satisfies the hypotheses on `χ` of `p1nn_main_moved`, and for `κ` with
`Q_f(κ) = e₁` (`μ = id`) and `D = id` the height hypothesis of `p1nn_main_eq_new`. -/
theorem p1nn_chiW_witness {Qf : ℂ → S2} {κ : ℂ} (hQ : Qf κ = pt 1) :
    (∀ᶠ y in 𝓝 (pt 2), p1nnChiW y = 0) ∧ (∀ y, p1nsHt y < 19 / 20 → p1nnChiW y = 1) ∧
      ∀ y, p1nnChiW y ≠ 0 → (id : S22 → S22) (Sum.inl y) = Sum.inl (p1nnMuQ Qf κ y) ∧
        p1nsHt (p1nnMuQ Qf κ y) ≤ p1nnH1 := by
  have hμ : ∀ y, p1nnMuQ Qf κ y = y := fun y => by
    rw [p1nnMuQ_eq (by rw [hQ]; exact p1nn_pt01.symm) (by rw [hQ]; exact p1nn_pt12)]
    have e := p1nnMu_one y
    convert e using 2
  refine ⟨p1nnChiW_near, p1nnChiW_one, fun y hy => ?_⟩
  rw [hμ]
  exact ⟨rfl, p1nnChiW_ht hy⟩

end GWMemoir
