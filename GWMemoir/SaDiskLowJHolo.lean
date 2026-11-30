import GWMemoir.SaDiskLowJMfd
import GWMemoir.SaDiskLowDIso
import GWMemoir.Lem314Sec

/-!
# The complex structure `j''(a'')` of the glued surface of `D''`, and `φ_a` holomorphic

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces,
p. 13) and §3.2, Lemma 3.14 (pp. 70–71), for the standard small disk structure `D`
(`nodeU_stdDisks`) and `D'' = D.shrinkXY h_x h_y` (`GWMemoir.SaDiskLowDDisks`), with
`h_x, h_y ≥ 0` possibly different.

`GWMemoir.NodeSaMfd` gives `S_a` its complex structure `j(a)` through `Φ_a : S_a → S²`, which
reads every piece of `S_a` in the glued coordinate `z` of `D` (`z = χ` on the first core,
`z = e^{-2π(s + 1 + it)}` on `Z_a`, `z = c(a)/w` on the second core).  The same is done here for
the glued surface `S''_{a''} = (S \ (D''_x ∪ D''_y)) ∪ Z_{a''}` of `D''`, in the glued
coordinate `z''` of `D''` (`sdlJ_Phi`):

* on the core of `D''` in the first sphere, `z'' = λ χ`, `λ = e^{2π h_x}`: the disc `D''_x` is
  `|χ| ≤ e^{-2π(1 + h_x)}`, and `λ χ` is its coordinate normalized as for `D`;
* on `Z_{a''}`, `z'' = e^{-2π(s'' + 1 + it)}`;
* on the core of `D''` in the second sphere, `z'' = c''/w''`, with `w'' = e^{2π h_y} χ` the
  normalized coordinate of `D''_y` and `c'' = c(a'')` (`sdlJ_cy = c(a'') e^{-2π h_y}`).

For `a'' = α_h(a)`, `h = (h_x + h_y)/2`:

* **`sdlJ_Phi_φ`**: `Φ''_{a''} ∘ φ_a = M_λ ∘ Φ_a`, with `M_λ : z ↦ λ z` (`sdlJ_scale`), a
  holomorphic diffeomorphism of `S²` (`sdlJ_scale_holo`);
* `sdlJ_Phi_bijective`: `Φ''_{a''}` is a bijection, so `S''_{a''}` carries the smooth structure
  and the complex structure `j''(a'')` of `GWMemoir.SaDiskLowJMfd` (`sdlJ_S`, `sdlJ_jj`);
* **`sdlJ_φ_holo`**: `φ_a : (S_a, j(a)) → (S''_{a''}, j''(a''))` is smooth and holomorphic,
  `Tφ_a ∘ j(a) = j''(a'') ∘ Tφ_a`, at every point;
* **`memoir_lemma_3_14_node_shrinkXY_holo_quarter_half`**: the witness at `h_x = 1/4`,
  `h_y = 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. The scaling `z ↦ λ z` of `S²` -/

lemma sdlJ_chi_symm_ne_pt2 {w : ℂ} (hw : w ≠ 0) : nodeU_chart.symm w ≠ pt 2 := fun h => hw (by
  rw [← nodeSa_chi_chi_symm w, h, ← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm])

lemma sdlJ_sig_chi_symm {w : ℂ} (hw : w ≠ 0) : sig (nodeU_chart.symm w) = w⁻¹ := by
  rw [nodeSa_sig_eq_inv (nodeSa_chi_symm_ne w) (sdlJ_chi_symm_ne_pt2 hw), nodeSa_chi_chi_symm]

/-- **`M_λ : z ↦ λ z`** on `S²`, as `κ_λ ∘ κ_1`. -/
def sdlJ_scale (l : ℂ) (hl : l ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  (nodeSaMfd_kap 1 one_ne_zero).trans (nodeSaMfd_kap l hl)

lemma sdlJ_scale_chi {l : ℂ} (hl : l ≠ 0) (z : ℂ) :
    sdlJ_scale l hl (nodeU_chart.symm z) = nodeU_chart.symm (l * z) := by
  change nodeSaMfd_mob 0 l 1 0 (nodeSaMfd_mob 0 1 1 0 (nodeU_chart.symm z)) = _
  rcases eq_or_ne z 0 with rfl | hz
  · rw [nodeSa_chi_symm_zero, nodeSaMfd_mob_pole nodeSa_pt2_ne_neg (by
      rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm]; simp), nodeSaMfd_mob_neg]
    simp [nodeSa_chi_symm_zero]
  · rw [nodeSaMfd_inv_eq (sdlJ_chi_symm_ne_pt2 hz), sdlJ_sig_chi_symm hz, one_mul,
      nodeSaMfd_inv_eq (sdlJ_chi_symm_ne_pt2 (inv_ne_zero hz)),
      sdlJ_sig_chi_symm (inv_ne_zero hz), inv_inv]

/-- **`M_λ` is holomorphic**: `TM_λ ∘ j = j ∘ TM_λ`. -/
theorem sdlJ_scale_holo {l : ℂ} (hl : l ≠ 0) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_scale l hl) y).comp (jStdMap y) =
      (jStdMap (sdlJ_scale l hl y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_scale l hl) y) := by
  have h1 := nodeSaMfd_mob_smooth one_ne_zero (nodeSaMfd_det_inv (one_ne_zero (α := ℂ))) y
  have h2 := nodeSaMfd_mob_smooth one_ne_zero (nodeSaMfd_det_inv hl) (nodeSaMfd_mob 0 1 1 0 y)
  have e : (sdlJ_scale l hl : S2 → S2) = nodeSaMfd_mob 0 l 1 0 ∘ nodeSaMfd_mob 0 1 1 0 := rfl
  rw [e, mfderiv_comp y (h2.1.mdifferentiableAt (by simp)) (h1.1.mdifferentiableAt (by simp))]
  ext v
  have k1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob 0 1 1 0) y (jStdMap y v) =
      jStdMap (nodeSaMfd_mob 0 1 1 0 y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob 0 1 1 0) y v) :=
    congrArg (fun f => f v) h1.2
  have k2 := congrArg (fun f => f (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob 0 1 1 0) y v)) h2.2
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob 0 l 1 0) (nodeSaMfd_mob 0 1 1 0 y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob 0 1 1 0) y (jStdMap y v)) = _
  rw [k1]
  exact k2

/-! ## 2. The identification of `S''_{a''}` with `S²` in the glued coordinate of `D''` -/

section Phi

variable (a a'' : ℂ) {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)

/-- `λ = e^{2π h_x}`. -/
def sdlJ_l (hx : ℝ) : ℂ := (Real.exp (2 * Real.pi * hx) : ℂ)

lemma sdlJ_l_ne (hx : ℝ) : sdlJ_l hx ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'

/-- The constant of the second core, `c(a'') e^{-2π h_y}`. -/
def sdlJ_cy (hy : ℝ) : ℂ := nodeSa_c a'' * (Real.exp (-2 * Real.pi * hy) : ℂ)

local notation "D''" => nodeU_stdDisks.shrinkXY hx0 hy0
local notation "Mλ" => sdlJ_scale (sdlJ_l hx) (sdlJ_l_ne hx)

/-- **`Φ''_{a''} : S''_{a''} → S²`**, the pieces of the glued surface of `D''` read in its glued
coordinate `z''`: `λ χ` on the first core, `e^{-2π(s'' + 1 + it)}` on `Z_{a''}`,
`c(a'') e^{-2π h_y} σ₁` on the second core. -/
def sdlJ_Phi : nodeU_Sa (D'') (glLength a'') → S2 :=
  Sum.elim
    (fun z => Sum.elim (fun p => Mλ p)
      (fun p => nodeU_chart.symm (sdlJ_cy a'' hy * sig p)) (z.1 : S22))
    (fun z => nodeU_chart.symm (nodeU_ep (z.1.1, z.2)))

lemma sdlJ_Phi_cyl (z : Zcyl (glLength a'')) :
    sdlJ_Phi a'' hx0 hy0 (Sum.inr z) = nodeU_chart.symm (nodeU_ep (z.1.1, z.2)) := rfl

variable {a a''} (hlen : glLength a = glLength a'' + hx + hy) (htw : glTwist a'' = glTwist a)

include hlen htw in
/-- The constants: `c(a'') e^{-2π h_y} = λ c(a)`. -/
lemma sdlJ_cy_eq : sdlJ_cy a'' hy = sdlJ_l hx * nodeSa_c a := by
  rw [sdlJ_cy, sdlJ_l, nodeSa_c_def, nodeSa_c_def, htw, mul_right_comm, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add, hlen]
  congr 3
  ring

include hlen htw in
/-- **`Φ''_{a''} ∘ φ_a = M_λ ∘ Φ_a`.** -/
theorem sdlJ_Phi_φ (x : nodeU_Sa nodeU_stdDisks (glLength a)) :
    sdlJ_Phi a'' hx0 hy0 (sdlD_φ hx0 hy0 nodeU_stdDisks hlen (glTwist a) x) =
      Mλ (nodeSa_Phi a x) := by
  have hcy := sdlJ_cy_eq hlen htw
  rcases x with ⟨p | p, hc⟩ | y
  · rfl
  · change nodeU_chart.symm (sdlJ_cy a'' hy * sig p) =
      Mλ (nodeU_chart.symm (nodeSa_c a * sig p))
    rw [sdlJ_scale_chi, hcy, mul_assoc]
  · simp only [sdlD_φ]
    split_ifs with h1 h2
    · rfl
    · have hg := nodeSa_gluing_relation a y
      simp only [sh] at hg
      change nodeU_chart.symm (sdlJ_cy a'' hy * sig (nodeU_chart.symm
        (nodeU_ep (-(y.1.1 - glLength a), -(y.2 - (glTwist a : S1)))))) =
          Mλ (nodeU_chart.symm (nodeU_ep (y.1.1, y.2)))
      rw [sdlJ_sig_chi_symm (nodeU_ep_ne_zero _), sdlJ_scale_chi, hcy, ← hg, mul_assoc,
        mul_inv_cancel_right₀ (nodeU_ep_ne_zero _)]
    · change nodeU_chart.symm (nodeU_ep (y.1.1 - hx, y.2)) =
        Mλ (nodeU_chart.symm (nodeU_ep (y.1.1, y.2)))
      rw [sdlJ_scale_chi, nodeU_ep, nodeU_ep, sdlJ_l, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add]
      congr 3
      ring_nf

include hlen htw in
/-- **`Φ''_{a''}` is a bijection.** -/
theorem sdlJ_Phi_bijective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hR' : 0 ≤ glLength a'') :
    Bijective (sdlJ_Phi a'' hx0 hy0) := by
  have e : sdlJ_Phi a'' hx0 hy0 =
      Mλ ∘ nodeSa_Phi a ∘ (sdlD_equiv hx0 hy0 nodeU_stdDisks hlen hR' (glTwist a)).symm := by
    funext z
    have h := sdlJ_Phi_φ hx0 hy0 hlen htw (sdlD_θ hx0 hy0 nodeU_stdDisks hlen hR' (glTwist a) z)
    rw [sdlD_φ_θ] at h
    exact h
  rw [e]
  exact (Mλ).toEquiv.bijective.comp ((nodeSa_Phi_bijective ha0 ha).comp
    (sdlD_equiv hx0 hy0 nodeU_stdDisks hlen hR' (glTwist a)).symm.bijective)

end Phi

/-! ## 3. `φ_a` is holomorphic -/

section Holo

variable {a a'' : ℂ} {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)
  (hlen : glLength a = glLength a'' + hx + hy) (htw : glTwist a'' = glTwist a) (ha0 : a ≠ 0)
  (ha : ‖a‖ < 1 / 2) (hR' : 0 ≤ glLength a'')

/-- **`S''_{a''}` as a Riemann surface**: the glued surface of `D''` with the structure for
which `Φ''_{a''}` is a holomorphic diffeomorphism onto `S²`. -/
abbrev sdlJ_S : Type :=
  SdlJT (Equiv.ofBijective _ (sdlJ_Phi_bijective hx0 hy0 hlen htw ha0 ha hR'))

/-- **The complex structure `j''(a'')` of `S''_{a''}`.** -/
abbrev sdlJ_jj : AlmostComplexStructure E2 (sdlJ_S hx0 hy0 hlen htw ha0 ha hR') :=
  sdlJ_j _

/-- `φ_a` as a map `S_a → S''_{a''}`. -/
def sdlJ_φM (x : NodeSaM a ha0 ha) : sdlJ_S hx0 hy0 hlen htw ha0 ha hR' :=
  sdlD_φ hx0 hy0 nodeU_stdDisks hlen (glTwist a) x

local notation "ΦS" => (nodeSaMfd_Phi (ha0 := ha0) (ha := ha))
local notation "Φ''" => sdlJ_diffeo (Equiv.ofBijective _
  (sdlJ_Phi_bijective hx0 hy0 hlen htw ha0 ha hR'))
local notation "Mλ" => sdlJ_scale (sdlJ_l hx) (sdlJ_l_ne hx)

lemma sdlJ_φM_eq' (x : NodeSaM a ha0 ha) :
    sdlJ_φM hx0 hy0 hlen htw ha0 ha hR' x = (Φ'').symm (Mλ (ΦS x)) := by
  exact ((Φ'').toEquiv.symm_apply_eq.2 (sdlJ_Phi_φ hx0 hy0 hlen htw x).symm).symm

lemma sdlJ_φM_eq : (Φ'' : sdlJ_S hx0 hy0 hlen htw ha0 ha hR' → S2) ∘
    sdlJ_φM hx0 hy0 hlen htw ha0 ha hR' = Mλ ∘ ΦS :=
  funext fun x => sdlJ_Phi_φ hx0 hy0 hlen htw x

/-- **`φ_a` is smooth.** -/
theorem sdlJ_φM_smooth :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') := fun x =>
  ((Φ'').symm.contMDiff.comp ((Mλ).contMDiff.comp (ΦS).contMDiff) x).congr_of_eventuallyEq
    (Eventually.of_forall fun y => sdlJ_φM_eq' hx0 hy0 hlen htw ha0 ha hR' y)

/-- **`φ_a : (S_a, j(a)) → (S''_{a''}, j''(a''))` is holomorphic**: `Tφ_a ∘ j(a) =
j''(a'') ∘ Tφ_a` at every point. -/
theorem sdlJ_φ_holo (x : NodeSaM a ha0 ha) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') x).comp
        ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x) =
      ((sdlJ_jj hx0 hy0 hlen htw ha0 ha hR').J (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR' x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') x :=
    (sdlJ_φM_smooth hx0 hy0 hlen htw ha0 ha hR' x).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ'' : sdlJ_S hx0 hy0 hlen htw ha0 ha hR' → S2)
      (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR' x) := (Φ'').contMDiff.mdifferentiableAt (by simp)
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Mλ : S2 → S2) (ΦS x) :=
    (Mλ).contMDiff.mdifferentiableAt (by simp)
  have hd4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΦS : NodeSaM a ha0 ha → S2) x :=
    (ΦS).contMDiff.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp x hd2 hd1
  rw [sdlJ_φM_eq, mfderiv_comp x hd3 hd4, sdlJ_mfderiv, nodeSaMfd_mfderiv_Phi] at e1
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') x =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Mλ : S2 → S2) (ΦS x) :=
    ContinuousLinearMap.ext fun v => (congrArg (fun f => f v) e1).symm
  have h' : (Equiv.ofBijective _ (sdlJ_Phi_bijective hx0 hy0 hlen htw ha0 ha hR'))
      (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR' x) = Mλ (ΦS x) :=
    sdlJ_Phi_φ hx0 hy0 hlen htw x
  rw [e2, nodeSaMfd_j_apply, sdlJ_j_apply, h']
  exact sdlJ_scale_holo (sdlJ_l_ne hx) (ΦS x)

end Holo

/-! ## 4. Lemma 3.14 with `j''(a'')`, and the witness -/

/-- **Lemma 3.14 for `D` and `D''` with the complex structures**: for `0 < |a| < ρ_h`,
`h = (h_x + h_y)/2`, and `a'' = α_h(a)`, the glued surface of `D''` over `a''` is a Riemann
surface `(S''_{a''}, j''(a''))`, and `φ_a : (S_a, j(a)) → (S''_{a''}, j''(a''))` is smooth and
holomorphic at every point. -/
theorem memoir_lemma_3_14_node_shrinkXY_holo {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)
    {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ ((hx + hy) / 2)) :
    ∃ (hlen : glLength a = glLength (h257_α ((hx + hy) / 2) a) + hx + hy)
      (htw : glTwist (h257_α ((hx + hy) / 2) a) = glTwist a) (ha : ‖a‖ < 1 / 2)
      (hR' : 0 ≤ glLength (h257_α ((hx + hy) / 2) a)),
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') ∧
      ∀ x : NodeSaM a ha0 ha,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') x).comp
            ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x) =
          ((sdlJ_jj hx0 hy0 hlen htw ha0 ha hR').J (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR' x)).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') x) := by
  have hh : 0 ≤ (hx + hy) / 2 := by linarith
  obtain ⟨-, -, h3, -, -⟩ := memoir_lemma_3_14_node_shrinkXY hx0 hy0 nodeU_stdDisks
  obtain ⟨-, hlen, htw⟩ := h3 a ha0 hρ
  have ha : ‖a‖ < 1 / 2 := hρ.trans_le ((h257_ρ_le hh).trans (by norm_num))
  have hR' := lem314_len_nonneg hh ha0 hρ
  exact ⟨hlen, htw, ha, hR', sdlJ_φM_smooth hx0 hy0 hlen htw ha0 ha hR',
    sdlJ_φ_holo hx0 hy0 hlen htw ha0 ha hR'⟩

/-- **Witness at `h_x = 1/4`, `h_y = 1/2`**: there are gluing parameters `0 < |a| < ρ_{3/8}`,
and for each of them `φ_a : (S_a, j(a)) → (S''_{a''}, j''(a''))` is smooth and holomorphic. -/
theorem memoir_lemma_3_14_node_shrinkXY_holo_quarter_half :
    (1 / 4 : ℝ) ≠ 1 / 2 ∧
    (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < h257_ρ ((1 / 4 + 1 / 2) / 2)) ∧
    ∀ (a : ℂ) (ha0 : a ≠ 0), ‖a‖ < h257_ρ ((1 / 4 + 1 / 2) / 2) →
      ∃ (hlen : glLength a = glLength (h257_α ((1 / 4 + 1 / 2) / 2) a) + 1 / 4 + 1 / 2)
        (htw : glTwist (h257_α ((1 / 4 + 1 / 2) / 2) a) = glTwist a) (ha : ‖a‖ < 1 / 2)
        (hR' : 0 ≤ glLength (h257_α ((1 / 4 + 1 / 2) / 2) a)),
        ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
          (sdlJ_φM (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2) hlen htw ha0
            ha hR') ∧
        ∀ x : NodeSaM a ha0 ha,
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM (by norm_num : (0 : ℝ) ≤ 1 / 4)
              (by norm_num : (0 : ℝ) ≤ 1 / 2) hlen htw ha0 ha hR') x).comp
              ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x) =
            ((sdlJ_jj (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2) hlen htw
                ha0 ha hR').J (sdlJ_φM (by norm_num : (0 : ℝ) ≤ 1 / 4)
                  (by norm_num : (0 : ℝ) ≤ 1 / 2) hlen htw ha0 ha hR' x)).comp
              (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM (by norm_num : (0 : ℝ) ≤ 1 / 4)
                (by norm_num : (0 : ℝ) ≤ 1 / 2) hlen htw ha0 ha hR') x) := by
  have hh : (0 : ℝ) ≤ (1 / 4 + 1 / 2) / 2 := by norm_num
  have hρ0 := h257_ρ_pos hh
  refine ⟨by norm_num, ⟨((h257_ρ ((1 / 4 + 1 / 2) / 2) / 2 : ℝ) : ℂ), ?_, ?_⟩,
    fun a ha0 hρ => memoir_lemma_3_14_node_shrinkXY_holo _ _ ha0 hρ⟩
  · exact Complex.ofReal_ne_zero.2 (half_pos hρ0).ne'
  · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hρ0).le]
    exact half_lt_self hρ0

end GWMemoir
