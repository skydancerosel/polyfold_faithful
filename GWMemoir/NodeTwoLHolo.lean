import GWMemoir.NodeTwoLShrink

/-!
# Lemma 3.14 for the chain of three spheres with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, proof of
Theorem 3.13, Lemma 3.14 (pp. 70–71), for the chain of three spheres of
`GWMemoir.NodeTwoSurf`.  The two good families differ in the small disk structure at both nodal
pairs, shrunk by `h_{x,i}, h_{y,i} ≥ 0` at the node `i` (`GWMemoir.NodeTwoLShrink`), and
`h_i = (h_{x,i} + h_{y,i})/2`.

* **`NodeTwoSM''`**: the glued surface `S''_{(b₁, b₂)}` of the shrunken disks as a Riemann
  surface, with the complex structure `j''(b₁, b₂)` for which `Φ''_{(b₁, b₂)}` is a holomorphic
  diffeomorphism onto `S²` (`nodeTwo_jj`).
* **`nodeTwo_φM_smooth`**, **`nodeTwo_φ_holo`**: `φ_{(a₁, a₂)} : (S_{(a₁, a₂)}, j(a₁, a₂)) →
  (S''_{(b₁, b₂)}, j''(b₁, b₂))` is smooth and holomorphic, from
  `Φ''_{(b₁, b₂)} ∘ φ = M_λ ∘ Φ_{(a₁, a₂)}` (`nodeTwo_e''_φ`) with `M_λ : z ↦ λ z`
  holomorphic.
* **`memoir_lemma_3_14_nodeTwo`**: Lemma 3.14 for the two families.  The gluing parameters
  transform node by node, `(b₁, b₂) = (α_{h₁}(a₁), α_{h₂}(a₂))`, smoothly on the bidisc, with
  `R(a_i) = R(b_i) + h_{x,i} + h_{y,i}` and the same twists; for `0 < |a_i| < ρ_{h_i}` the map
  `φ_{(a₁, a₂)}` is a bijection, the identity on the cores and the shift on each neck
  (`nodeTwo_φ_pieces`), smooth and holomorphic.
* **`memoir_lemma_3_14_nodeTwo_witness`**: at `h₁ = 1/4`, `h₂ = 1/2` (equal shifts at each
  node), with `a₁ = r/2 ≠ a₂ = r/4`, `r = min(ρ_{1/4}, ρ_{1/2})`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck Trans257

section Holo

variable {hx₁ hy₁ hx₂ hy₂ : ℝ} (hx₁0 : 0 ≤ hx₁) (hy₁0 : 0 ≤ hy₁) (hx₂0 : 0 ≤ hx₂)
  (hy₂0 : 0 ≤ hy₂) {a₁ a₂ b₁ b₂ : ℂ} (hlen₁ : glLength a₁ = glLength b₁ + hx₁ + hy₁)
  (htw₁ : glTwist b₁ = glTwist a₁) (hlen₂ : glLength a₂ = glLength b₂ + hx₂ + hy₂)
  (htw₂ : glTwist b₂ = glTwist a₂) (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
  (ha₂ : ‖a₂‖ < 1 / 2) (hR₁ : 0 ≤ glLength b₁) (hR₂ : 0 ≤ glLength b₂)

/-- **`S''_{(b₁, b₂)}` as a Riemann surface**, through `Φ''_{(b₁, b₂)}`. -/
abbrev NodeTwoSM'' : Type :=
  SdlJT (nodeTwo_e'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂)

/-- **The complex structure `j''(b₁, b₂)` of `S''_{(b₁, b₂)}`.** -/
abbrev nodeTwo_jj : AlmostComplexStructure E2
    (NodeTwoSM'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂) :=
  sdlJ_j _

/-- `φ_{(a₁, a₂)}` as a map of the Riemann surfaces. -/
def nodeTwo_φM (x : NodeTwoM ha0₁ ha₁ ha0₂ ha₂) :
    NodeTwoSM'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂ :=
  nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁ x

local notation "ΦS" => sdlJ_diffeo (nodeTwo_e ha0₁ ha₁ ha0₂ ha₂)
local notation "Φ''" => sdlJ_diffeo
  (nodeTwo_e'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂)
local notation "Mλ" => sdlJ_scale (sdlJ_l hx₂) (sdlJ_l_ne hx₂)
local notation "φM" => nodeTwo_φM hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂
  hR₁ hR₂

lemma nodeTwo_φM_eq' (x : NodeTwoM ha0₁ ha₁ ha0₂ ha₂) : φM x = (Φ'').symm (Mλ (ΦS x)) :=
  ((Φ'').toEquiv.symm_apply_eq.2 (nodeTwo_e''_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂
    ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂ x).symm).symm

lemma nodeTwo_φM_eq : (Φ'' : NodeTwoSM'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁
    ha0₂ ha₂ hR₁ hR₂ → S2) ∘ φM = Mλ ∘ ΦS :=
  funext fun x => nodeTwo_e''_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂
    hR₁ hR₂ x

/-- **`φ_{(a₁, a₂)}` is smooth.** -/
theorem nodeTwo_φM_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φM := fun x =>
  ((Φ'').symm.contMDiff.comp ((Mλ).contMDiff.comp (ΦS).contMDiff) x).congr_of_eventuallyEq
    (Eventually.of_forall fun y => nodeTwo_φM_eq' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂
      ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂ y)

/-- **`φ_{(a₁, a₂)} : (S_{(a₁, a₂)}, j(a₁, a₂)) → (S''_{(b₁, b₂)}, j''(b₁, b₂))` is
holomorphic**: `Tφ ∘ j(a₁, a₂) = j''(b₁, b₂) ∘ Tφ` at every point. -/
theorem nodeTwo_φ_holo (x : NodeTwoM ha0₁ ha₁ ha0₂ ha₂) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φM x).comp ((nodeTwo_j ha0₁ ha₁ ha0₂ ha₂).J x) =
      ((nodeTwo_jj hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂).J
        (φM x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φM x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) φM x :=
    (nodeTwo_φM_smooth hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂
      x).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ'' : NodeTwoSM'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁
      htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂ → S2) (φM x) :=
    (Φ'').contMDiff.mdifferentiableAt (by simp)
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Mλ : S2 → S2) (ΦS x) :=
    (Mλ).contMDiff.mdifferentiableAt (by simp)
  have hd4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΦS : NodeTwoM ha0₁ ha₁ ha0₂ ha₂ → S2) x :=
    (ΦS).contMDiff.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp x hd2 hd1
  rw [nodeTwo_φM_eq, mfderiv_comp x hd3 hd4, sdlJ_mfderiv, sdlJ_mfderiv] at e1
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φM x = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Mλ : S2 → S2) (ΦS x) :=
    ContinuousLinearMap.ext fun v => (congrArg (fun f => f v) e1).symm
  have h' : (nodeTwo_e'' hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂)
      (φM x) = Mλ (ΦS x) :=
    nodeTwo_e''_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂ x
  rw [e2, nodeTwo_j, sdlJ_j_apply, sdlJ_j_apply, h']
  exact sdlJ_scale_holo (sdlJ_l_ne hx₂) (ΦS x)

end Holo

/-! ## Lemma 3.14 for two nodes -/

section Lemma

variable {hx₁ hy₁ hx₂ hy₂ : ℝ} (hx₁0 : 0 ≤ hx₁) (hy₁0 : 0 ≤ hy₁) (hx₂0 : 0 ≤ hx₂)
  (hy₂0 : 0 ≤ hy₂)

local notation "h₁" => (hx₁ + hy₁) / 2
local notation "h₂" => (hx₂ + hy₂) / 2

/-- **Lemma 3.14 for the chain of three spheres with two nodes**, for the standard small disks
and the disks shrunk by `h_{x,i}, h_{y,i} ≥ 0` at the node `i`, `h_i = (h_{x,i} + h_{y,i})/2`:
(1) the gluing parameters transform node by node, `(a₁, a₂) ↦ (α_{h₁}(a₁), α_{h₂}(a₂))`,
smoothly on `{|a₁| < ρ_{h₁}, |a₂| < ρ_{h₂}}`, fixing `(0, 0)`;
(2) for `0 < |a_i| < ρ_{h_i}`, with `b_i = α_{h_i}(a_i)`: `R(a_i) = R(b_i) + h_{x,i} + h_{y,i}`,
the same twists, and `φ_{(a₁, a₂)} : S_{(a₁, a₂)} → S''_{(b₁, b₂)}` is a bijection which is
smooth and holomorphic for `j(a₁, a₂)` and `j''(b₁, b₂)`. -/
theorem memoir_lemma_3_14_nodeTwo :
    (ContDiffOn ℝ ∞ (fun a : ℂ × ℂ => (h257_α h₁ a.1, h257_α h₂ a.2))
        {a : ℂ × ℂ | ‖a.1‖ < h257_ρ h₁ ∧ ‖a.2‖ < h257_ρ h₂} ∧
      (h257_α h₁ 0, h257_α h₂ 0) = ((0 : ℂ), (0 : ℂ))) ∧
    ∀ (a₁ a₂ : ℂ) (ha0₁ : a₁ ≠ 0) (ha0₂ : a₂ ≠ 0), ‖a₁‖ < h257_ρ h₁ → ‖a₂‖ < h257_ρ h₂ →
      ∃ (hlen₁ : glLength a₁ = glLength (h257_α h₁ a₁) + hx₁ + hy₁)
        (htw₁ : glTwist (h257_α h₁ a₁) = glTwist a₁)
        (hlen₂ : glLength a₂ = glLength (h257_α h₂ a₂) + hx₂ + hy₂)
        (htw₂ : glTwist (h257_α h₂ a₂) = glTwist a₂) (ha₁ : ‖a₁‖ < 1 / 2) (ha₂ : ‖a₂‖ < 1 / 2)
        (hR₁ : 0 ≤ glLength (h257_α h₁ a₁)) (hR₂ : 0 ≤ glLength (h257_α h₂ a₂)),
        Bijective (nodeTwo_φ hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁) ∧
        ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
          (nodeTwo_φM hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂) ∧
        ∀ x : NodeTwoM ha0₁ ha₁ ha0₂ ha₂,
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeTwo_φM hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂
              ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂) x).comp ((nodeTwo_j ha0₁ ha₁ ha0₂ ha₂).J x) =
            ((nodeTwo_jj hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁
                hR₂).J (nodeTwo_φM hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂
                  ha₂ hR₁ hR₂ x)).comp
              (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeTwo_φM hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂
                htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂) x) := by
  have hh₁ : 0 ≤ h₁ := by linarith
  have hh₂ : 0 ≤ h₂ := by linarith
  obtain ⟨c1, z1, l1, -, -⟩ := memoir_lemma_3_14_node_shrinkXY hx₁0 hy₁0 nodeU_stdDisks
  obtain ⟨c2, z2, l2, -, -⟩ := memoir_lemma_3_14_node_shrinkXY hx₂0 hy₂0 nodeU_stdDisks
  refine ⟨⟨(c1.comp contDiff_fst.contDiffOn fun a ha => ha.1).prodMk
    (c2.comp contDiff_snd.contDiffOn fun a ha => ha.2), by rw [z1, z2]⟩,
    fun a₁ a₂ ha0₁ ha0₂ hρ₁ hρ₂ => ?_⟩
  obtain ⟨-, hlen₁, htw₁⟩ := l1 a₁ ha0₁ hρ₁
  obtain ⟨-, hlen₂, htw₂⟩ := l2 a₂ ha0₂ hρ₂
  have ha₁ : ‖a₁‖ < 1 / 2 := hρ₁.trans_le ((h257_ρ_le hh₁).trans (by norm_num))
  have ha₂ : ‖a₂‖ < 1 / 2 := hρ₂.trans_le ((h257_ρ_le hh₂).trans (by norm_num))
  have hR₁ := lem314_len_nonneg hh₁ ha0₁ hρ₁
  have hR₂ := lem314_len_nonneg hh₂ ha0₂ hρ₂
  exact ⟨hlen₁, htw₁, hlen₂, htw₂, ha₁, ha₂, hR₁, hR₂,
    nodeTwo_φ_bijective hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂,
    nodeTwo_φM_smooth hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂,
    nodeTwo_φ_holo hx₁0 hy₁0 hx₂0 hy₂0 hlen₁ htw₁ hlen₂ htw₂ ha0₁ ha₁ ha0₂ ha₂ hR₁ hR₂⟩

end Lemma

/-! ## The witness -/

/-- **Witness with `h₁ ≠ h₂` and `a₁ ≠ a₂`**: the disks shrunk by `h₁ = 1/4` at both sides of
the first node and by `h₂ = 1/2` at the second; `a₁ = r/2`, `a₂ = r/4` with
`r = min(ρ_{1/4}, ρ_{1/2})`.  Both parameters are nonzero, distinct and in the domain of
`memoir_lemma_3_14_nodeTwo`, the shrunken disks differ from the standard ones at both nodes,
the gluing parameters move, and `φ_{(a₁, a₂)}` is a bijection. -/
theorem memoir_lemma_3_14_nodeTwo_witness :
    let hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    (1 / 4 : ℝ) ≠ 1 / 2 ∧
    (nodeU_stdDisks.shrinkXY hq hq).Dx ≠ nodeU_stdDisks.Dx ∧
    (nodeU_stdDisks.shrinkXY hh hh).Dx ≠ nodeU_stdDisks.Dx ∧
    ∃ (a₁ a₂ : ℂ) (ha0₁ : a₁ ≠ 0) (_ : a₂ ≠ 0), a₁ ≠ a₂ ∧
      ‖a₁‖ < h257_ρ ((1 / 4 + 1 / 4) / 2) ∧ ‖a₂‖ < h257_ρ ((1 / 2 + 1 / 2) / 2) ∧
      h257_α ((1 / 4 + 1 / 4) / 2) a₁ ≠ a₁ ∧ h257_α ((1 / 2 + 1 / 2) / 2) a₂ ≠ a₂ ∧
      ∃ (hlen₁ : glLength a₁ = glLength (h257_α ((1 / 4 + 1 / 4) / 2) a₁) + 1 / 4 + 1 / 4)
        (htw₁ : glTwist (h257_α ((1 / 4 + 1 / 4) / 2) a₁) = glTwist a₁)
        (hlen₂ : glLength a₂ = glLength (h257_α ((1 / 2 + 1 / 2) / 2) a₂) + 1 / 2 + 1 / 2)
        (ha₁ : ‖a₁‖ < 1 / 2) (hR₁ : 0 ≤ glLength (h257_α ((1 / 4 + 1 / 4) / 2) a₁)),
        Bijective (nodeTwo_φ hq hq hh hh hlen₁ htw₁ hlen₂ ha0₁ ha₁ hR₁) := by
  intro hq hh
  have hq' : (0 : ℝ) ≤ (1 / 4 + 1 / 4) / 2 := by norm_num
  have hh' : (0 : ℝ) ≤ (1 / 2 + 1 / 2) / 2 := by norm_num
  set r := min (h257_ρ ((1 / 4 + 1 / 4) / 2)) (h257_ρ ((1 / 2 + 1 / 2) / 2)) with hr
  have hr0 : 0 < r := lt_min (h257_ρ_pos hq') (h257_ρ_pos hh')
  obtain ⟨-, -, -, -, m1⟩ := memoir_lemma_3_14_node_shrinkXY hq hq nodeU_stdDisks
  obtain ⟨-, -, -, -, m2⟩ := memoir_lemma_3_14_node_shrinkXY hh hh nodeU_stdDisks
  have n1 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n2 : ‖((r / 4 : ℝ) : ℂ)‖ = r / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have b1 : ‖((r / 2 : ℝ) : ℂ)‖ < h257_ρ ((1 / 4 + 1 / 4) / 2) := by
    rw [n1]; linarith [min_le_left (h257_ρ ((1 / 4 + 1 / 4) / 2)) (h257_ρ ((1 / 2 + 1 / 2) / 2))]
  have b2 : ‖((r / 4 : ℝ) : ℂ)‖ < h257_ρ ((1 / 2 + 1 / 2) / 2) := by
    rw [n2]; linarith [min_le_right (h257_ρ ((1 / 4 + 1 / 4) / 2)) (h257_ρ ((1 / 2 + 1 / 2) / 2))]
  have z1 : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have z2 : ((r / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  obtain ⟨hlen₁, htw₁, hlen₂, -, ha₁, -, hR₁, -, hbij, -, -⟩ :=
    (memoir_lemma_3_14_nodeTwo hq hq hh hh).2 _ _ z1 z2 b1 b2
  refine ⟨by norm_num, sdlD_ne _ hq hq (by norm_num), sdlD_ne _ hh hh (by norm_num),
    ((r / 2 : ℝ) : ℂ), ((r / 4 : ℝ) : ℂ), z1, z2, ?_, b1, b2,
    m1 (by norm_num) _ z1 b1, m2 (by norm_num) _ z2 b2, hlen₁, htw₁, hlen₂, ha₁, hR₁, hbij⟩
  intro h
  have := congrArg Complex.re h
  simp only [Complex.ofReal_re] at this
  linarith

end GWMemoir
