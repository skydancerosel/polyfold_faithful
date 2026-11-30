import GWMemoir.NodeTwoSurf

/-!
# The glued surface of the chain of three spheres as a Riemann sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14) and §3.2, Lemma 3.14 (pp. 70–71), for the chain of three spheres with two
nodal pairs of `GWMemoir.NodeTwoSurf` and gluing parameters `0 < |a₁|, |a₂| < 1/2`.

* **`NodeTwoM`**: `S_{(a₁, a₂)}` with the topology, the smooth structure and the complex
  structure `j(a₁, a₂)` for which `Φ_{(a₁, a₂)} : S_{(a₁, a₂)} → S²` is a diffeomorphism
  (`nodeTwo_Phi_diffeo`), through the transport `SdlJT` of `GWMemoir.SaDiskLowJMfd`.  It is a
  compact connected Hausdorff smooth surface.
* **`nodeTwo_Phi_holo`**: `Φ_{(a₁, a₂)} : (S_{(a₁, a₂)}, j(a₁, a₂)) → (S², j)` is
  biholomorphic, `TΦ ∘ j(a₁, a₂) = j ∘ TΦ`.  On each of the five pieces `Φ_{(a₁, a₂)}` is
  holomorphic in the holomorphic coordinates of the piece (`nodeTwo_Phi_pieces`), so
  `j(a₁, a₂)` is the complex structure of the pieces, as for one node (`GWMemoir.NodeSaMfd`).
* **`memoir_lemma_3_14_nodeTwo_param_partial`**: the gluing parameter part of Lemma 3.14 for a
  shrinking of the disks by `h₁` at the first node and by `h₂` at the second, one node at a
  time: `(a₁, a₂) ↦ (α_{h₁}(a₁), α_{h₂}(a₂))` is smooth on the bidisc, fixes `0`, shortens each
  neck by `2h_i` with the same twist, and moves every nonzero parameter when `h_i > 0`.  The
  bijections `φ_a` for two nodes are not constructed here.
* **`nodeTwo_witness`**: at `a₁ = 1/4`, `a₂ = 1/8`: the parameters differ and their gluing
  constants differ, and `S_{(1/4, 1/8)}` is a Riemann surface biholomorphic to `(S², j)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck Trans257

variable {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)

/-! ## 1. The Riemann surface `S_{(a₁, a₂)}` -/

/-- **`S_{(a₁, a₂)}` as a smooth surface**, with charts those of `S²` read through
`Φ_{(a₁, a₂)}`. -/
abbrev NodeTwoM : Type := SdlJT (nodeTwo_e ha0₁ ha₁ ha0₂ ha₂)

/-- `Φ_{(a₁, a₂)}` as a diffeomorphism `S_{(a₁, a₂)} → S²`. -/
def nodeTwo_Phi_diffeo :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NodeTwoM ha0₁ ha₁ ha0₂ ha₂) S2 ∞ :=
  sdlJ_diffeo (nodeTwo_e ha0₁ ha₁ ha0₂ ha₂)

lemma nodeTwo_Phi_diffeo_apply (x : NodeTwoM ha0₁ ha₁ ha0₂ ha₂) :
    nodeTwo_Phi_diffeo ha0₁ ha₁ ha0₂ ha₂ x = nodeTwo_Phi a₁ a₂ x :=
  nodeTwo_e_apply ha0₁ ha₁ ha0₂ ha₂ x

/-- **The complex structure `j(a₁, a₂)` of `S_{(a₁, a₂)}`.** -/
def nodeTwo_j : AlmostComplexStructure E2 (NodeTwoM ha0₁ ha₁ ha0₂ ha₂) :=
  sdlJ_j (nodeTwo_e ha0₁ ha₁ ha0₂ ha₂)

/-- **`Φ_{(a₁, a₂)}` is biholomorphic**: `TΦ ∘ j(a₁, a₂) = j ∘ TΦ`. -/
theorem nodeTwo_Phi_holo (x : NodeTwoM ha0₁ ha₁ ha0₂ ha₂) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeTwo_Phi_diffeo ha0₁ ha₁ ha0₂ ha₂ :
        NodeTwoM ha0₁ ha₁ ha0₂ ha₂ → S2) x).comp ((nodeTwo_j ha0₁ ha₁ ha0₂ ha₂).J x) =
      (jStdMap (nodeTwo_Phi_diffeo ha0₁ ha₁ ha0₂ ha₂ x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeTwo_Phi_diffeo ha0₁ ha₁ ha0₂ ha₂ :
          NodeTwoM ha0₁ ha₁ ha0₂ ha₂ → S2) x) := by
  have h := sdlJ_mfderiv (nodeTwo_e ha0₁ ha₁ ha0₂ ha₂) x
  unfold nodeTwo_Phi_diffeo nodeTwo_j
  rw [h, sdlJ_j_apply]
  ext v
  rfl

/-- `S_{(a₁, a₂)}` with `j(a₁, a₂)`: a compact connected Riemann surface, biholomorphic to
`(S², j)` by `Φ_{(a₁, a₂)}`, which is given on the five pieces by `nodeTwo_Phi_pieces`. -/
theorem nodeTwo_riemannSphere :
    CompactSpace (NodeTwoM ha0₁ ha₁ ha0₂ ha₂) ∧ ConnectedSpace (NodeTwoM ha0₁ ha₁ ha0₂ ha₂) ∧
    T2Space (NodeTwoM ha0₁ ha₁ ha0₂ ha₂) ∧
    (∀ x, nodeTwo_Phi_diffeo ha0₁ ha₁ ha0₂ ha₂ x = nodeTwo_Phi a₁ a₂ x) ∧
    ∀ x : NodeTwoM ha0₁ ha₁ ha0₂ ha₂,
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeTwo_Phi_diffeo ha0₁ ha₁ ha0₂ ha₂ :
          NodeTwoM ha0₁ ha₁ ha0₂ ha₂ → S2) x).comp ((nodeTwo_j ha0₁ ha₁ ha0₂ ha₂).J x) =
        (jStdMap (nodeTwo_Phi_diffeo ha0₁ ha₁ ha0₂ ha₂ x)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeTwo_Phi_diffeo ha0₁ ha₁ ha0₂ ha₂ :
            NodeTwoM ha0₁ ha₁ ha0₂ ha₂ → S2) x) :=
  ⟨inferInstance, inferInstance, inferInstance, nodeTwo_Phi_diffeo_apply ha0₁ ha₁ ha0₂ ha₂,
    nodeTwo_Phi_holo ha0₁ ha₁ ha0₂ ha₂⟩

/-! ## 2. The gluing parameters of Lemma 3.14 for two nodes -/

/-- **Lemma 3.14 for two nodes, gluing parameter part**: for disks shrunk by `h₁ ≥ 0` at the
first node and by `h₂ ≥ 0` at the second, the gluing parameters transform one node at a time,
`(a₁, a₂) ↦ (α_{h₁}(a₁), α_{h₂}(a₂))`; this map is smooth on `{|a₁| < ρ_{h₁}, |a₂| < ρ_{h₂}}`,
fixes `0`, and for nonzero parameters gives `R(a_i) = R(α_{h_i}(a_i)) + 2h_i` with the same
twist, and `α_{h_i}(a_i) ≠ a_i` when `h_i > 0`.  The isomorphisms `φ_a` are not part of this
statement. -/
theorem memoir_lemma_3_14_nodeTwo_param_partial {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    ContDiffOn ℝ ∞ (fun a : ℂ × ℂ => (h257_α h₁ a.1, h257_α h₂ a.2))
      {a : ℂ × ℂ | ‖a.1‖ < h257_ρ h₁ ∧ ‖a.2‖ < h257_ρ h₂} ∧
    (h257_α h₁ 0, h257_α h₂ 0) = ((0 : ℂ), (0 : ℂ)) ∧
    ∀ b₁ b₂ : ℂ, b₁ ≠ 0 → b₂ ≠ 0 → ‖b₁‖ < h257_ρ h₁ → ‖b₂‖ < h257_ρ h₂ →
      (glLength b₁ = glLength (h257_α h₁ b₁) + 2 * h₁ ∧
        glTwist (h257_α h₁ b₁) = glTwist b₁) ∧
      (glLength b₂ = glLength (h257_α h₂ b₂) + 2 * h₂ ∧
        glTwist (h257_α h₂ b₂) = glTwist b₂) ∧
      (0 < h₁ → h257_α h₁ b₁ ≠ b₁) ∧ (0 < h₂ → h257_α h₂ b₂ ≠ b₂) := by
  obtain ⟨c1, z1, l1, -, m1⟩ := memoir_lemma_3_14_node_shrink hh₁ nodeU_stdDisks
  obtain ⟨c2, z2, l2, -, m2⟩ := memoir_lemma_3_14_node_shrink hh₂ nodeU_stdDisks
  refine ⟨(c1.comp contDiff_fst.contDiffOn fun a ha => ha.1).prodMk
    (c2.comp contDiff_snd.contDiffOn fun a ha => ha.2), by rw [z1, z2],
    fun b₁ b₂ hb₁ hb₂ hρ₁ hρ₂ => ?_⟩
  obtain ⟨-, e1, t1⟩ := l1 b₁ hb₁ hρ₁
  obtain ⟨-, e2, t2⟩ := l2 b₂ hb₂ hρ₂
  exact ⟨⟨e1, t1⟩, ⟨e2, t2⟩, fun h => m1 h b₁ hb₁ hρ₁, fun h => m2 h b₂ hb₂ hρ₂⟩

/-! ## 3. The witness at `a₁ = 1/4`, `a₂ = 1/8` -/

lemma nodeTwo_norm_quarter : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

lemma nodeTwo_norm_eighth : ‖(1 / 8 : ℂ)‖ < 1 / 2 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

/-- **Witness with `a₁ ≠ a₂`, both nonzero**: at `a₁ = 1/4`, `a₂ = 1/8` the hypotheses hold, the
two gluing constants differ (`c(1/4) ≠ c(1/8)`), and `S_{(1/4, 1/8)}` is a compact connected
Riemann surface, biholomorphic to `(S², j)` by `Φ_{(1/4, 1/8)}`. -/
theorem nodeTwo_witness :
    ∃ (h01 : (1 / 4 : ℂ) ≠ 0) (h1 : ‖(1 / 4 : ℂ)‖ < 1 / 2) (h02 : (1 / 8 : ℂ) ≠ 0)
      (h2 : ‖(1 / 8 : ℂ)‖ < 1 / 2),
      (1 / 4 : ℂ) ≠ 1 / 8 ∧ nodeSa_c (1 / 4) ≠ nodeSa_c (1 / 8) ∧
      Bijective (nodeTwo_Phi (1 / 4) (1 / 8)) ∧
      CompactSpace (NodeTwoM h01 h1 h02 h2) ∧ ConnectedSpace (NodeTwoM h01 h1 h02 h2) ∧
      ∀ x : NodeTwoM h01 h1 h02 h2,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeTwo_Phi_diffeo h01 h1 h02 h2 :
            NodeTwoM h01 h1 h02 h2 → S2) x).comp ((nodeTwo_j h01 h1 h02 h2).J x) =
          (jStdMap (nodeTwo_Phi_diffeo h01 h1 h02 h2 x)).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeTwo_Phi_diffeo h01 h1 h02 h2 :
              NodeTwoM h01 h1 h02 h2 → S2) x) := by
  have h01 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have h02 : (1 / 8 : ℂ) ≠ 0 := by norm_num
  have hne : (1 / 4 : ℂ) ≠ 1 / 8 := by norm_num
  obtain ⟨hc, hco, -, -, hh⟩ :=
    nodeTwo_riemannSphere h01 nodeTwo_norm_quarter h02 nodeTwo_norm_eighth
  exact ⟨h01, nodeTwo_norm_quarter, h02, nodeTwo_norm_eighth, hne,
    fun h => hne (nodeSa_c_injective h01 h02 h),
    nodeTwo_Phi_bijective h01 nodeTwo_norm_quarter h02 nodeTwo_norm_eighth, hc, hco, hh⟩

end GWMemoir
