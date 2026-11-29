import GWMemoir.SobInvManifold
import GWMemoir.NodeSecReg

/-!
# The glued map `⊕_a exp_u(η)` for sections of class `(k, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued maps,
pp. 43–53), Definitions 1.1, 1.4 (pp. 3–4), the space `H^{3,δ₀}_c(S, u*TQ)` (p. 66) and
Definition 3.9 (p. 68), at the constant map `u ≡ q` from two spheres joined at a node, with
`Q = E` and the chart `ψ` the identity (as in `GWMemoir.NodeSecReg`).

`GWMemoir.NodeSecReg` proves the regularity of the glued maps for smooth sections.  Here the
sections are of class `(k, δ₀)` only (`SobInvSec`), and the invariance of local `H^k` under smooth
changes of coordinates (`GWMemoir.SobInvChart`, `GWMemoir.SobInvManifold`) carries the class
through the gluing.

* `SobInvSec k δ η`: **the sections of class `(k, δ)`** along the nodal constant map, in the
  trivialization of `Q = E`: `η : S → E` continuous, of class `(k, δ)` (Definition 1.1, the
  library's `IsClassNear`) at both nodal points, and of class `H^k_loc` (`IsHlocNear`) at every
  other point.  For `k = 3`, `δ = δ₀` these are the sections of `H^{3,δ₀}_c(S, u*TQ)` of p. 66
  (the matching of the asymptotic constants `η(x) = η(y)` belongs to the core `K` and is not used
  for the regularity).  Smooth sections are of this class (`sobInvSec_of_smooth`).
* `sobInv_G_chi`, `sobInv_G_sig`: the glued section `nodeSec_G` is of local class `H^k`
  everywhere on `S²`, in both holomorphic charts `χ`, `σ`.  Away from `z = 0, ∞` it is
  `b(z) η(z) + (1 - b(z)) η(c(a)/z)`, a sum of products of smooth functions with `η` composed with
  the holomorphic maps `z`, `c(a)/z`; near `z = 0` it is `η ∘ σ⁻¹(z/c(a))` on the second sphere,
  near `z = ∞` it is `η` on the first.
* `sobInv_u_hloc`: the map `u_a = q + nodeSec_G ∘ M_{c(a)}⁻¹ : S² → E` is of local class `H^k` at
  every point (the Möbius map read in the charts `χ`, `σ` near its three special points, each with
  an explicit holomorphic inverse).
* **`memoir_glued_regular_node_sob`**: **for a section of class `(k, δ₀)` the glued maps have the
  regularity of the library's `StableMap`**: over `a = 0`, `exp_u(η)` on `twoSpheres` is
  continuous, of class `(k, δ₀)` at the nodal points and `H^k_loc` at the other points; for
  `0 < |a| < 1/2`, the map `u_a` with `u_a ∘ Ψ_a = ⊕_a exp_u(η)` is continuous and `H^k_loc` at
  every point of `S_a = nodeSa_surf a`.  For `a ≠ 0` only continuity and `H^k_loc` away from the
  nodes are used.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} {δ : ℝ}

/-! ## 1. Sections of class `(k, δ)` -/

/-- **The sections of class `(k, δ)` along the nodal constant map**, in the trivialization of
`Q = E`: continuous, of class `(k, δ)` at the nodal points and `H^k_loc` at the other points. -/
def SobInvSec (k : ℕ) (δ : ℝ) (η : twoSpheres.S → E) : Prop :=
  Continuous η ∧ (∀ p ∈ twoSpheres.nodes, ∀ x ∈ p, twoSpheres.IsClassNear (E := E) k δ η x) ∧
    ∀ x, (∀ p ∈ twoSpheres.nodes, x ∉ p) → twoSpheres.IsHlocNear (E := E) k η x

/-- Smooth sections are of class `(k, δ)` for `δ < 2π`. -/
theorem sobInvSec_of_smooth {η : twoSpheres.S → E} (hη : NodeSecSmooth η) (hδ : δ < 2 * Real.pi) :
    SobInvSec k δ η := by
  have h := nodeSec_regular_zero hη 0 k hδ
  have e : nodeU_glued0 (Equiv.refl E) 0 η = η := by funext z; simp [nodeU_glued0, nodeSec_exp]
  rw [e] at h
  exact ⟨h.1, h.2.1, fun x _ => h.2.2 x⟩

lemma sobInv_inl_not_nodal {y : S2} (hy : y ≠ pt 2) :
    ∀ p ∈ twoSpheres.nodes, (Sum.inl y : S22) ∉ p := by
  intro p hp hm
  obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  rcases Sym2.mem_iff.1 hm with h | h
  · exact hy (Sum.inl_injective h)
  · exact Sum.inl_ne_inr h

lemma sobInv_inr_not_nodal {y : S2} (hy : y ≠ pt 2) :
    ∀ p ∈ twoSpheres.nodes, (Sum.inr y : S22) ∉ p := by
  intro p hp hm
  obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  rcases Sym2.mem_iff.1 hm with h | h
  · exact Sum.inr_ne_inl h
  · exact hy (Sum.inr_injective h)

variable {η : twoSpheres.S → E}

lemma SobInvSec.hloc_inl (hη : SobInvSec k δ η) {y : S2} (hy : y ≠ pt 2) :
    SobInvHloc k (fun y => η (Sum.inl y)) y :=
  (sobInvHloc_inl_iff η y).1 (sobInvHloc_of_isHlocNear twoSpheres twoSpheres_target hη.1
    (hη.2.2 _ (sobInv_inl_not_nodal hy)))

lemma SobInvSec.hloc_inr (hη : SobInvSec k δ η) {y : S2} (hy : y ≠ pt 2) :
    SobInvHloc k (fun y => η (Sum.inr y)) y :=
  (sobInvHloc_inr_iff η y).1 (sobInvHloc_of_isHlocNear twoSpheres twoSpheres_target hη.1
    (hη.2.2 _ (sobInv_inr_not_nodal hy)))

lemma sobInv_chi_symm_ne_pt2 {w : ℂ} (hw : w ≠ 0) : nodeU_chart.symm w ≠ pt 2 := fun h => hw (by
  rw [← nodeSa_chi_chi_symm w, h, ← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm])

lemma sobInv_sig_symm_mem (ζ : ℂ) : sig.symm ζ ∈ sig.source := sig.map_target (mem_univ ζ)

lemma sobInv_sig_sig_symm (ζ : ℂ) : sig (sig.symm ζ) = ζ := sig.right_inv (mem_univ ζ)

/-- `η` on the first sphere, in the chart `χ`, away from the nodal point `z = 0`. -/
lemma SobInvSec.chi_inl (hη : SobInvSec k δ η) {w : ℂ} (hw : w ≠ 0) :
    SobInvAt sobInv_Lℂ k (fun w => η (Sum.inl (nodeU_chart.symm w))) w := by
  have := (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem w) _).1
    (hη.hloc_inl (sobInv_chi_symm_ne_pt2 hw))
  rwa [nodeSa_chi_chi_symm] at this

lemma SobInvSec.chi_inr (hη : SobInvSec k δ η) {w : ℂ} (hw : w ≠ 0) :
    SobInvAt sobInv_Lℂ k (fun w => η (Sum.inr (nodeU_chart.symm w))) w := by
  have := (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem w) _).1
    (hη.hloc_inr (sobInv_chi_symm_ne_pt2 hw))
  rwa [nodeSa_chi_chi_symm] at this

/-- `η` on the first sphere, in the chart `σ` (which misses the nodal point). -/
lemma SobInvSec.sig_inl (hη : SobInvSec k δ η) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ k (fun ζ => η (Sum.inl (sig.symm ζ))) ζ := by
  have := (sobInvHloc_iff_hol 1 (by norm_num) (sobInv_sig_symm_mem ζ) _).1
    (hη.hloc_inl ((mem_sig_source_iff _).1 (sobInv_sig_symm_mem ζ)))
  rwa [sobInv_sig_sig_symm] at this

lemma SobInvSec.sig_inr (hη : SobInvSec k δ η) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ k (fun ζ => η (Sum.inr (sig.symm ζ))) ζ := by
  have := (sobInvHloc_iff_hol 1 (by norm_num) (sobInv_sig_symm_mem ζ) _).1
    (hη.hloc_inr ((mem_sig_source_iff _).1 (sobInv_sig_symm_mem ζ)))
  rwa [sobInv_sig_sig_symm] at this

/-! ## 2. The case `a = 0` -/

/-- **The regularity over `a = 0`** for a section of class `(k, δ)`: `exp_u(η) = q + η` is
continuous, of class `(k, δ)` at the nodal points and `H^k_loc` at the other points. -/
theorem sobInv_regular_zero (hη : SobInvSec k δ η) (q : E) :
    Continuous (nodeU_glued0 (Equiv.refl E) q η) ∧
      (∀ p ∈ twoSpheres.nodes, ∀ x ∈ p,
        twoSpheres.IsClassNear (E := E) k δ (nodeU_glued0 (Equiv.refl E) q η) x) ∧
      ∀ x, (∀ p ∈ twoSpheres.nodes, x ∉ p) →
        twoSpheres.IsHlocNear (E := E) k (nodeU_glued0 (Equiv.refl E) q η) x := by
  have e : nodeU_glued0 (Equiv.refl E) q η = fun z => q + η z := rfl
  rw [e]
  refine ⟨continuous_const.add hη.1, fun p hp x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨φ, hφ, s₀, hc, hH⟩ := hη.2.1 p hp x hx
    refine ⟨φ, hφ, s₀, fun p' hp' => ⟨(hc p' hp').1, by
      rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
    convert hH ℓ using 1
    funext p'
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, add_sub_add_left_eq_sub]
  · have h1 := sobInvHloc_of_isHlocNear twoSpheres twoSpheres_target hη.1 (hη.2.2 x hx)
    have h2 : SobInvHloc k (fun z => q + η z) x :=
      (sobInvAt_const sobInv_LE2 q _).add h1
    exact isHlocNear_of_sobInvHloc twoSpheres twoSpheres_target h2

/-! ## 3. The glued section in the charts of `S²` -/

section Glued

variable {β : ℝ → ℝ} {a : ℂ}

lemma sobInv_cdiv_const (c : ℂ) {y : ℂ} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => c / w) y :=
  nodeSec_cdiv (f := fun _ => c) (g := fun w => w) contDiffAt_const contDiffAt_id hy

lemma sobInv_contDiffAt_mul_const (c : ℂ) (y : ℂ) : ContDiffAt ℝ ∞ (fun w : ℂ => w * c) y :=
  contDiffAt_id.mul contDiffAt_const

lemma sobInv_contDiffAt_const_mul (c : ℂ) (y : ℂ) : ContDiffAt ℝ ∞ (fun w : ℂ => c * w) y :=
  contDiffAt_const.mul contDiffAt_id

/-- **The glued section is of local class `H^k` in the chart `χ`**, at every point. -/
theorem sobInv_G_chi (hβ : IsCutoff β) (_ha0 : a ≠ 0) (_ha : ‖a‖ < 1 / 2)
    (hη : SobInvSec k δ η) (w : ℂ) :
    SobInvAt sobInv_Lℂ k (nodeSec_G β a η ∘ nodeU_chart.symm) w := by
  have hc0 := nodeSa_c_ne_zero a
  by_cases hw : w = 0
  · subst hw
    have hr : 0 < Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := Real.exp_pos _
    have h3 : SobInvAt sobInv_Lℂ k ((fun ζ => η (Sum.inr (sig.symm ζ))) ∘
        fun w => w * (nodeSa_c a)⁻¹) 0 :=
      SobInvAt.comp (hη.sig_inr (0 * (nodeSa_c a)⁻¹)) (ψ := fun w => w * (nodeSa_c a)⁻¹)
        (φ := fun ζ => nodeSa_c a * ζ) rfl
        (Eventually.of_forall fun y => ⟨sobInv_contDiffAt_mul_const _ y, by field_simp,
          (sobInv_contDiffAt_const_mul (nodeSa_c a) _).differentiableAt (by simp)⟩)
    refine h3.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw'
    rw [mem_ball_zero_iff] at hw'
    simp only [Function.comp_apply, nodeSec_G_chi]
    split_ifs with h0
    · subst h0; simp [nodeSa_sig_symm_zero]
    · rw [nodeSec_b_eq_zero hβ hw'.le, zero_smul, zero_add, sub_zero, one_smul,
        ← nodeSa_chi_symm_inv (mul_ne_zero h0 (inv_ne_zero hc0))]
      have e : (w * (nodeSa_c a)⁻¹)⁻¹ = nodeSa_c a / w := by
        rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
      rw [e]
  · have hb : ∀ᶠ y in 𝓝 w, ContDiffAt ℝ ∞ (nodeSec_b β (glLength a)) y := by
      filter_upwards [isOpen_ne.mem_nhds hw] with y hy using nodeSec_contDiffAt_b hβ hy
    have h1 : SobInvAt sobInv_Lℂ k (fun w => nodeSec_b β (glLength a) w •
        η (Sum.inl (nodeU_chart.symm w))) w := (hη.chi_inl hw).smul hb
    have h2 : SobInvAt sobInv_Lℂ k (fun w => (1 - nodeSec_b β (glLength a) w) •
        η (Sum.inr (nodeU_chart.symm (nodeSa_c a / w)))) w :=
      sobInv_comp (f := fun w => η (Sum.inr (nodeU_chart.symm w)))
        (hη.chi_inr (div_ne_zero hc0 hw)) (ψ := fun w => nodeSa_c a / w)
        (φ := fun w => nodeSa_c a / w)
        (h := fun w => 1 - nodeSec_b β (glLength a) w) rfl (by
          filter_upwards [isOpen_ne.mem_nhds hw] with y hy
          exact ⟨sobInv_cdiv_const _ hy, contDiffAt_const.sub (nodeSec_contDiffAt_b hβ hy),
            by field_simp, (sobInv_cdiv_const _ (div_ne_zero hc0 hy)).differentiableAt
              (by simp)⟩)
    refine (h1.add h2).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with y hy
    simp only [Pi.add_apply, Function.comp_apply, nodeSec_G_chi, if_neg hy]

/-- **The glued section is of local class `H^k` in the chart `σ`**, at every point. -/
theorem sobInv_G_sig (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hη : SobInvSec k δ η) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ k (nodeSec_G β a η ∘ sig.symm) ζ := by
  have hR := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  by_cases hζ : ζ = 0
  · subst hζ
    refine (hη.sig_inl 0).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ'
    rw [mem_ball_zero_iff] at hζ'
    simp only [Function.comp_apply]
    by_cases h0 : ζ = 0
    · subst h0; simp [nodeSec_G, nodeSa_sig_symm_zero]
    · rw [← nodeSa_chi_symm_inv h0, nodeSec_G_chi, if_neg (inv_ne_zero h0)]
      have hb : nodeSec_b β (glLength a) ζ⁻¹ = 1 := by
        refine nodeSec_b_eq_one hβ (inv_ne_zero h0) ?_
        rw [norm_inv]
        have h1 : 1 < ‖ζ‖⁻¹ := one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h0, hζ'⟩
        refine le_trans ?_ h1.le
        rw [Real.exp_le_one_iff]
        nlinarith
      rw [hb, sub_self, zero_smul, add_zero, one_smul]
  · have h := (sobInv_G_chi hβ ha0 ha hη ζ⁻¹).comp (L₁ := sobInv_Lℂ) (ψ := fun ζ => ζ⁻¹)
      (φ := fun w => w⁻¹) rfl (by
        filter_upwards [isOpen_ne.mem_nhds hζ] with y hy
        exact ⟨contDiffAt_inv ℝ hy, inv_inv y,
          (contDiffAt_inv ℝ (n := ∞) (inv_ne_zero hy)).differentiableAt (by simp)⟩)
    refine h.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hζ] with y hy
    simp only [Function.comp_apply, nodeSa_chi_symm_inv hy]

end Glued

/-! ## 4. The Möbius map in the charts -/

section Mob

open Complex

variable {c : ℂ}

/-- `M_c⁻¹ ∘ σ⁻¹` near `σ = 0`, read in `χ`. -/
def sobInv_Mt (c ζ : ℂ) : ℂ := (I * (1 - c) - c * (1 - I) * ζ) / ((1 - c) - (1 - I) * ζ)

/-- Its inverse. -/
def sobInv_MtInv (c w : ℂ) : ℂ := (1 - c) * (w - I) / ((1 - I) * (w - c))

/-- `M_c⁻¹ ∘ χ⁻¹` near `χ = M_c(∞)`, read in `σ`. -/
def sobInv_Mr (c w : ℂ) : ℂ := (w * (1 - c) - (1 - I)) / (I * w * (1 - c) - c * (1 - I))

/-- Its inverse. -/
def sobInv_MrInv (c ζ : ℂ) : ℂ := (1 - I) * (1 - c * ζ) / ((1 - c) * (1 - I * ζ))

lemma sobInv_one_sub_I : (1 : ℂ) - I ≠ 0 := nodeSa_one_sub_I_ne

variable (hc1 : c ≠ 1) (hcI : c ≠ I)
include hc1 hcI

lemma sobInv_Mt_ne_c {ζ : ℂ} (hD : (1 - c) - (1 - I) * ζ ≠ 0) : sobInv_Mt c ζ - c ≠ 0 := by
  have h1c : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have hIc : I - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcI)
  have hx : sobInv_Mt c ζ * ((1 - c) - (1 - I) * ζ) = I * (1 - c) - c * (1 - I) * ζ :=
    div_mul_cancel₀ _ hD
  intro h; apply mul_ne_zero h1c hIc
  linear_combination (-1 : ℂ) * hx + ((1 - c) - (1 - I) * ζ) * h

lemma sobInv_MtInv_Mt {ζ : ℂ} (hD : (1 - c) - (1 - I) * ζ ≠ 0) :
    sobInv_MtInv c (sobInv_Mt c ζ) = ζ := by
  have hx : sobInv_Mt c ζ * ((1 - c) - (1 - I) * ζ) = I * (1 - c) - c * (1 - I) * ζ :=
    div_mul_cancel₀ _ hD
  rw [sobInv_MtInv, div_eq_iff (mul_ne_zero sobInv_one_sub_I (sobInv_Mt_ne_c hc1 hcI hD))]
  linear_combination hx

lemma sobInv_one_sub_I_Mr_ne {w : ℂ} (hD : I * w * (1 - c) - c * (1 - I) ≠ 0) :
    1 - I * sobInv_Mr c w ≠ 0 := by
  have hIc : I - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcI)
  have hx : sobInv_Mr c w * (I * w * (1 - c) - c * (1 - I)) = w * (1 - c) - (1 - I) :=
    div_mul_cancel₀ _ hD
  intro h; apply mul_ne_zero sobInv_one_sub_I hIc
  linear_combination (I * w * (1 - c) - c * (1 - I)) * h + I * hx

lemma sobInv_MrInv_Mr {w : ℂ} (hD : I * w * (1 - c) - c * (1 - I) ≠ 0) :
    sobInv_MrInv c (sobInv_Mr c w) = w := by
  have h1c : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have hx : sobInv_Mr c w * (I * w * (1 - c) - c * (1 - I)) = w * (1 - c) - (1 - I) :=
    div_mul_cancel₀ _ hD
  rw [sobInv_MrInv, div_eq_iff (mul_ne_zero h1c (sobInv_one_sub_I_Mr_ne hc1 hcI hD))]
  linear_combination hx

omit hc1 hcI in
lemma sobInv_Minv_inv {ζ : ℂ} (hζ : ζ ≠ 0) (_hD : (1 - c) - (1 - I) * ζ ≠ 0) :
    nodeSa_Minv c ζ⁻¹ = sobInv_Mt c ζ := by
  unfold nodeSa_Minv sobInv_Mt
  rw [← mul_div_mul_right _ _ hζ]
  congr 1
  · field_simp
  · field_simp

end Mob

/-! ## 5. The glued map on the sphere -/

section U

open Complex

variable {β : ℝ → ℝ} {a : ℂ}

/-- **The glued map `u_a : S² → E` is of local class `H^k` at every point.** -/
theorem sobInv_u_hloc (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (q : E)
    (hη : SobInvSec k δ η) (y : S2) : SobInvHloc k (nodeSec_u β a q η) y := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  set c := nodeSa_c a with hcdef
  have h1c : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have hIc : I - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcI)
  have hχ := sobInv_G_chi hβ ha0 ha hη
  have hσ := sobInv_G_sig hβ ha0 ha hη
  by_cases hy : y = -pt 2
  · -- near `-e₂`, in the chart `σ`: `M⁻¹ ∘ σ⁻¹ = χ⁻¹ ∘ Mt`
    subst hy
    have hsrc : -pt 2 ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
    refine (sobInvHloc_iff_hol 1 (by norm_num) hsrc _).2 ?_
    change SobInvAt sobInv_Lℂ k (nodeSec_u β a q η ∘ sig.symm) (sig (-pt 2))
    rw [nodeSa_sig_neg_pt2]
    have hD0 : (1 - c) - (1 - I) * (0 : ℂ) ≠ 0 := by rw [mul_zero, sub_zero]; exact h1c
    have hDo : ∀ᶠ ζ in 𝓝 (0 : ℂ), (1 - c) - (1 - I) * ζ ≠ 0 :=
      (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hD0
    have hMt0 : sobInv_Mt c 0 = I := by
      simp only [sobInv_Mt, mul_zero, sub_zero]; field_simp
    have h := (sobInvAt_const sobInv_Lℂ q (0 : ℂ)).add
      ((hχ (sobInv_Mt c 0)).comp (L₁ := sobInv_Lℂ) (ψ := sobInv_Mt c) (φ := sobInv_MtInv c) rfl
        (by
          filter_upwards [hDo] with ζ hD
          refine ⟨nodeSec_cdiv (f := fun ζ => I * (1 - c) - c * (1 - I) * ζ)
            (g := fun ζ => (1 - c) - (1 - I) * ζ) (by fun_prop) (by fun_prop) hD,
            sobInv_MtInv_Mt hc1 hcI hD, ?_⟩
          exact (nodeSec_cdiv (f := fun w => (1 - c) * (w - I)) (g := fun w => (1 - I) * (w - c))
            (by fun_prop) (by fun_prop)
            (mul_ne_zero sobInv_one_sub_I (sobInv_Mt_ne_c hc1 hcI hD))).differentiableAt
            (by simp)))
    refine h.congr ?_
    filter_upwards [hDo] with ζ hD
    simp only [Pi.add_apply, Function.comp_apply, nodeSec_u]
    congr 2
    by_cases hζ : ζ = 0
    · subst hζ
      rw [hMt0, nodeSa_sig_symm_zero, nodeSa_chi_symm_I]
      simp [nodeSa_mobInv]
    · have hs : sig.symm ζ = nodeU_chart.symm ζ⁻¹ := (nodeSa_chi_symm_inv hζ).symm
      have hy2 : sig.symm ζ ≠ -pt 2 := by
        intro h; apply hζ; rw [← sobInv_sig_sig_symm ζ, h, nodeSa_sig_neg_pt2]
      have hχy : nodeU_chart (sig.symm ζ) = ζ⁻¹ := by rw [hs, nodeSa_chi_chi_symm]
      have hinf : nodeU_chart (sig.symm ζ) ≠ nodeSa_Minf c := by
        rw [hχy, nodeSa_Minf]
        intro h; apply hD
        have h' : ζ = (1 - c) / (1 - I) := by
          rw [← inv_inv ζ, h, inv_div]
        have h1I := sobInv_one_sub_I
        rw [h']; field_simp; ring
      have hinf' : ζ⁻¹ ≠ nodeSa_Minf c := by rwa [hχy] at hinf
      simp only [nodeSa_mobInv, ← hcdef, hy2, if_false, hχy, hinf']
      rw [sobInv_Minv_inv hζ hD]
  by_cases hinf : nodeU_chart y = nodeSa_Minf c
  · -- near `χ⁻¹(M_c(∞))`, from `χ` to `σ`: `M⁻¹ ∘ χ⁻¹ = σ⁻¹ ∘ Mr`
    have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    refine (sobInvHloc_iff_hol (-1) (by norm_num) hsrc _).2 ?_
    change SobInvAt sobInv_Lℂ k (nodeSec_u β a q η ∘ nodeU_chart.symm) (nodeU_chart y)
    rw [hinf]
    have hD0 : I * nodeSa_Minf c * (1 - c) - c * (1 - I) ≠ 0 := by
      rw [nodeSa_Minf]
      field_simp
      intro h
      apply mul_ne_zero sobInv_one_sub_I hIc
      linear_combination h
    have hDo : ∀ᶠ w in 𝓝 (nodeSa_Minf c), I * w * (1 - c) - c * (1 - I) ≠ 0 :=
      (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hD0
    have hMr0 : sobInv_Mr c (nodeSa_Minf c) = 0 := by
      simp only [sobInv_Mr, nodeSa_Minf]
      rw [div_mul_cancel₀ _ h1c, sub_self, zero_div]
    have h := (sobInvAt_const sobInv_Lℂ q (nodeSa_Minf c)).add
      ((hσ (sobInv_Mr c (nodeSa_Minf c))).comp (L₁ := sobInv_Lℂ) (ψ := sobInv_Mr c)
        (φ := sobInv_MrInv c) rfl (by
          filter_upwards [hDo] with w hD
          refine ⟨nodeSec_cdiv (f := fun w => w * (1 - c) - (1 - I))
            (g := fun w => I * w * (1 - c) - c * (1 - I)) (by fun_prop) (by fun_prop) hD,
            sobInv_MrInv_Mr hc1 hcI hD, ?_⟩
          exact (nodeSec_cdiv (f := fun ζ => (1 - I) * (1 - c * ζ))
            (g := fun ζ => (1 - c) * (1 - I * ζ)) (by fun_prop) (by fun_prop)
            (mul_ne_zero h1c (sobInv_one_sub_I_Mr_ne hc1 hcI hD))).differentiableAt (by simp)))
    refine h.congr ?_
    filter_upwards [hDo] with w hD
    simp only [Pi.add_apply, Function.comp_apply, nodeSec_u]
    congr 2
    have hw2 := nodeSa_chi_symm_ne w
    by_cases h' : w = nodeSa_Minf c
    · rw [h', hMr0, nodeSa_sig_symm_zero]
      simp [nodeSa_mobInv, nodeSa_chi_symm_ne, nodeSa_chi_chi_symm, ← hcdef]
    · have hnum : w * (1 - c) - (1 - I) ≠ 0 := by
        intro h; apply h'; rw [nodeSa_Minf, eq_div_iff h1c]; linear_combination h
      have hMr : sobInv_Mr c w ≠ 0 := div_ne_zero hnum hD
      have hinv : nodeSa_Minv c w = (sobInv_Mr c w)⁻¹ := by
        simp only [sobInv_Mr, nodeSa_Minv, inv_div]
      simp only [nodeSa_mobInv, ← hcdef, hw2, nodeSa_chi_chi_symm, h', if_false]
      rw [hinv, nodeSa_chi_symm_inv hMr]
  · -- generic points, in the chart `χ`: `M⁻¹ ∘ χ⁻¹ = χ⁻¹ ∘ M_c⁻¹`
    have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    refine (sobInvHloc_iff_hol (-1) (by norm_num) hsrc _).2 ?_
    change SobInvAt sobInv_Lℂ k (nodeSec_u β a q η ∘ nodeU_chart.symm) (nodeU_chart y)
    have hDo : ∀ᶠ w in 𝓝 (nodeU_chart y), w ≠ nodeSa_Minf c := isOpen_ne.mem_nhds hinf
    have h := (sobInvAt_const sobInv_Lℂ q (nodeU_chart y)).add
      ((hχ (nodeSa_Minv c (nodeU_chart y))).comp (L₁ := sobInv_Lℂ) (ψ := nodeSa_Minv c)
        (φ := nodeSa_M c) rfl (by
          filter_upwards [hDo] with w hw
          have hden : w * (1 - c) - (1 - I) ≠ 0 := by
            intro h; apply hw; rw [nodeSa_Minf, eq_div_iff h1c]; linear_combination h
          refine ⟨nodeSec_cdiv (f := fun w => I * w * (1 - c) - c * (1 - I))
            (g := fun w => w * (1 - c) - (1 - I)) (by fun_prop) (by fun_prop) hden,
            nodeSa_M_Minv hc1 hcI hw, ?_⟩
          have hI : nodeSa_Minv c w - I ≠ 0 := sub_ne_zero.2 (nodeSa_Minv_ne_I hc1 hcI w)
          exact (nodeSec_cdiv (f := fun z => (1 - I) * (z - c)) (g := fun z => (1 - c) * (z - I))
            (by fun_prop) (by fun_prop) (mul_ne_zero h1c hI)).differentiableAt (by simp)))
    refine h.congr ?_
    filter_upwards [hDo] with w hw
    simp only [Pi.add_apply, Function.comp_apply, nodeSec_u]
    congr 2
    simp [nodeSa_mobInv, nodeSa_chi_symm_ne, nodeSa_chi_chi_symm, hw, ← hcdef]

end U

/-! ## 6. The regularity of the glued maps -/

/-- **The glued maps of a section of class `(k, δ₀)` have the regularity of the library's
`StableMap`** (Memoir Definitions 1.1, 1.4, 3.9, p. 66; `k = 3` is the memoir's class
`(3, δ₀)`): for a cut-off `β`, `q ∈ E` and a section `η` of class `(k, δ₀)`,
1. over `a = 0`, `exp_u(η)` on `twoSpheres` is continuous, of class `(k, δ₀)` at the nodal points
   and `H^k_loc` at every other point (the fields `continuous`, `nodal`, `regular`);
2. for `0 < |a| < 1/2`, the map `u : S² → E` with `u ∘ Ψ_a = ⊕_a exp_u(η)` (unique, `Ψ_a` is a
   bijection) is continuous and `H^k_loc` at every point of `S_a = nodeSa_surf a`, which has no
   nodal pairs. -/
theorem memoir_glued_regular_node_sob {β : ℝ → ℝ} (hβ : IsCutoff β) (q : E)
    {η : twoSpheres.S → E} (hη : SobInvSec k δ η) :
    (Continuous (nodeU_glued0 (Equiv.refl E) q η) ∧
      (∀ p ∈ twoSpheres.nodes, ∀ x ∈ p,
        twoSpheres.IsClassNear (E := E) k δ (nodeU_glued0 (Equiv.refl E) q η) x) ∧
      ∀ x, (∀ p ∈ twoSpheres.nodes, x ∉ p) →
        twoSpheres.IsHlocNear (E := E) k (nodeU_glued0 (Equiv.refl E) q η) x) ∧
    ∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2),
      (∀ z, nodeSec_u β a q η (nodeSa_Psi a z) =
        nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η z) ∧
      (∀ u : S2 → E, (∀ z, u (nodeSa_Psi a z) =
        nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η z) → u = nodeSec_u β a q η) ∧
      Continuous (nodeSec_u β a q η) ∧
      ∀ x, (nodeSa_surf a ha0 ha).IsHlocNear (E := E) k (nodeSec_u β a q η) x := by
  refine ⟨sobInv_regular_zero hη q, fun a ha0 ha => ⟨nodeSec_u_Psi hβ ha0 ha q η,
    fun u hu => funext fun y => ?_,
    continuous_iff_continuousAt.2 fun y => (sobInv_u_hloc hβ ha0 ha q hη y).continuousAt,
    fun x => isHlocNear_of_sobInvHloc (nodeSa_surf a ha0 ha) S2_target
      (sobInv_u_hloc hβ ha0 ha q hη x)⟩⟩
  obtain ⟨z, rfl⟩ := (nodeSa_Psi_bijective ha0 ha).2 y
  rw [hu, nodeSec_u_Psi hβ ha0 ha]

end GWMemoir
