import GWMemoir.GwIsoQShear

/-!
# The shear family at the self-node as an sc-smooth family along the gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1
(p. 137) and Lemmas 5.2, 5.3, §2.4 (pp. 43–47) and Theorem 3.13 (pp. 69–70), for the
factorization `w(b, ·) = Out ∘ Sh_{p(b)} ∘ In` of the transition at the self-node
(`GWMemoir.GwIsoQPreBound`).

The `b`-dependence of the transition sits in the shear family `Sh_p` (`GWMemoir.GwIsoQShear`), a
sum of three operators `u ↦ b_{n,p} · (u ∘ ψ̄_{n,p})` of Theorem 5.1, read along the parameter
map `p(b) = (R(b) + 2, θ(b))`.  Here the family is placed on the whole scale
`E_m = H^{3+m,δ_m}(ℝ × S¹)` (`Zs δs h0 hmono 3`), for any strictly increasing weights
`δ_m ≥ 0`:

* `IsScFam.comp_contDiffOn`: the class `IsScFam n` of families of sc-operators is stable under
  reparametrization by a `C^∞` map of the parameters on an open set.  The derivative family of
  `T ∘ φ` is `(a, b) ↦ T'(φ a, Dφ(a) b)`.
* `gwIsoQ_ShSc`: the shear family as sc-operators of `E`, with `gwIsoQ_ShSc_apply`: on level
  `m` it is the operator `gwIsoQ_Sh1` on `H^{3+m,δ_m}`.
* **`gwIsoQ_ShSc_isScFam`**: `p ↦ Sh_p` is in `IsScFam n` on `{L > 0}` for every `n`.
* **`gwIsoQ_ShScB_isScFam`**, **`gwIsoQ_ShScB_scSmooth`**: `b ↦ Sh_{p(b)}` is in `IsScFam n` on
  `W` for every `n`, and `(b, u) ↦ Sh_{p(b)} u` is sc-smooth on `W ⊕ E`.
* `gwIsoQ_ShSc_witness`: the hypotheses are satisfiable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam FamC FamD)

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Reparametrization of families by smooth maps -/

section Reparam

/-- **Reparametrization by a `C^∞` map**: if `IsScFam n W X Y B T` and `φ : W₂ → W` is `C^∞` on
the open set `B₂` with `φ(B₂) ⊆ B`, then `a ↦ T(φ a)` is in `IsScFam n` on `B₂`; its
derivative family is `(a, b) ↦ T'(φ a, Dφ(a) b)`. -/
theorem gwIsoQ_isScFam_comp_contDiffOn : ∀ {n : ℕ} {W W₂ : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {X Y : ScBanach}
    {B : Set W} {T : W → ScOperator X Y}, IsScFam n W X Y B T →
    ∀ {φ : W₂ → W} {B₂ : Set W₂}, IsOpen B₂ → ContDiffOn ℝ ∞ φ B₂ → MapsTo φ B₂ B →
      IsScFam n W₂ X Y B₂ (fun a => T (φ a))
  | 0, _, _, _, _, _, _, _, _, _, _, h, φ, B₂, _, hφ, hmap => by
    intro m
    exact (h m).comp ((hφ.continuousOn.comp continuousOn_fst fun _ hp => hp.1).prodMk
      continuousOn_snd) fun p hp => ⟨hmap hp.1, mem_univ _⟩
  | n + 1, W, W₂, _, _, _, _, X, Y, B, T, h, φ, B₂, hB₂, hφ, hmap => by
    obtain ⟨hC, T', hD, h'⟩ := h
    have hC₂ : FamC B₂ (fun a => T (φ a)) := fun m =>
      (hC m).comp ((hφ.continuousOn.comp continuousOn_fst fun _ hp => hp.1).prodMk
        continuousOn_snd) fun p hp => ⟨hmap hp.1, mem_univ _⟩
    have hdiff : ∀ a ∈ B₂, HasFDerivAt φ (fderiv ℝ φ a) a := fun a ha =>
      ((hφ.contDiffAt (hB₂.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨hC₂, fun q => T' (φ q.1, fderiv ℝ φ q.1 q.2), fun m ξ a ha => ?_, ?_⟩
    · obtain ⟨L, hL, hLv⟩ := hD m ξ (φ a) (hmap ha)
      exact ⟨L.comp (fderiv ℝ φ a), hL.comp a (hdiff a ha), fun b => hLv _⟩
    · have hψ : ContDiffOn ℝ ∞ (fun q : W₂ × W₂ => (φ q.1, fderiv ℝ φ q.1 q.2))
          (B₂ ×ˢ univ) := by
        have h1 : ContDiffOn ℝ ∞ (fun q : W₂ × W₂ => φ q.1) (B₂ ×ˢ univ) :=
          hφ.comp contDiffOn_fst fun _ hq => hq.1
        have h2 : ContDiffOn ℝ ∞ (fun q : W₂ × W₂ => fderiv ℝ φ q.1) (B₂ ×ˢ univ) :=
          (hφ.fderiv_of_isOpen hB₂ (by simp)).comp contDiffOn_fst fun _ hq => hq.1
        exact h1.prodMk (h2.clm_apply contDiffOn_snd)
      exact gwIsoQ_isScFam_comp_contDiffOn h' (hB₂.prod isOpen_univ) hψ
        fun q hq => ⟨hmap hq.1, mem_univ _⟩

end Reparam

/-! ## 2. The shear family on the scale `H^{3+m,δ_m}` -/

section Shear

variable (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

/-- **The shear family as sc-operators** of `E_m = H^{3+m,δ_m}(ℝ × S¹)`: the sum over
`n ∈ {-1, 0, 1}` of the families `u ↦ b_{n,p} · (u ∘ ψ̄_{n,p})` of Theorem 5.1. -/
def gwIsoQ_ShSc (L₀ ϑ₀ S : ℝ) (β ρ : ℝ → ℝ) (p : ℝ × ℝ) :
    ScOperator (Zs δs h0 hmono 3) (Zs δs h0 hmono 3) :=
  c51_core 3 δs h0 hmono (fun q => gwIsoQ_coefN L₀ β ρ (-1) q.1 q.2)
      (fun q => gwIsoQ_Psi L₀ ϑ₀ S (-1) q.1 q.2) p +
    c51_core 3 δs h0 hmono (fun q => gwIsoQ_coefN L₀ β ρ 0 q.1 q.2)
      (fun q => gwIsoQ_Psi L₀ ϑ₀ S 0 q.1 q.2) p +
    c51_core 3 δs h0 hmono (fun q => gwIsoQ_coefN L₀ β ρ 1 q.1 q.2)
      (fun q => gwIsoQ_Psi L₀ ϑ₀ S 1 q.1 q.2) p

/-- **On level `m` the family is the shear operator of Stage 4** on `H^{3+m,δ_m}`. -/
lemma gwIsoQ_ShSc_apply (L₀ ϑ₀ S : ℝ) (β ρ : ℝ → ℝ) (p : ℝ × ℝ) (m : ℕ)
    (u : (Zs δs h0 hmono 3) m) :
    gwIsoQ_ShSc δs h0 hmono L₀ ϑ₀ S β ρ p m u =
      gwIsoQ_Sh1 L₀ ϑ₀ S β ρ (3 + m) (δ_nonneg δs h0 hmono m) p u := rfl

/-- **`p ↦ Sh_p` is in the class `IsScFam n` on `{L > 0}`**, for every `n`. -/
theorem gwIsoQ_ShSc_isScFam {L₀ : ℝ} (ϑ₀ S : ℝ) {β ρ : ℝ → ℝ} (hL₀ : 0 < L₀)
    (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (n : ℕ) :
    IsScFam n (ℝ × ℝ) (Zs δs h0 hmono 3) (Zs δs h0 hmono 3) gwIsoQ_B
      (gwIsoQ_ShSc δs h0 hmono L₀ ϑ₀ S β ρ) :=
  ((c51_isScFam 3 δs h0 hmono n (gwIsoQ_c51Hyp ϑ₀ S hL₀ hβ hρ hρc (-1))).add
    (c51_isScFam 3 δs h0 hmono n (gwIsoQ_c51Hyp ϑ₀ S hL₀ hβ hρ hρc 0))).add
    (c51_isScFam 3 δs h0 hmono n (gwIsoQ_c51Hyp ϑ₀ S hL₀ hβ hρ hρc 1))

/-- `p(b) = (R(b) + 2, θ(b))` is `C^∞` on `W`. -/
lemma gwIsoQ_pb_contDiffOn (a₀ : ℂ) : ContDiffOn ℝ ∞ (gwIsoQ_pb a₀) (gwIsoPa_W a₀) := by
  intro b hb
  have h1 : ContDiffWithinAt ℝ ∞ (fun b : ℂ => glLength b + 2) (gwIsoPa_W a₀) b :=
    ((gwIsoPa_contDiffAt_len (gwIsoPa_W_ne hb)).add contDiffAt_const).contDiffWithinAt
  have h2 : ContDiffWithinAt ℝ ∞ (gwIsoPa_theta a₀) (gwIsoPa_W a₀) b :=
    ((gwIsoPa_theta_contDiffOn a₀).contDiffAt
      ((gwIsoPa_isOpen_V a₀).mem_nhds hb.1)).contDiffWithinAt
  exact h1.prodMk h2

/-- **`b ↦ Sh_{p(b)}` is in the class `IsScFam n` on `W`**, for every `n`. -/
theorem gwIsoQ_ShScB_isScFam {L₀ : ℝ} (ϑ₀ S : ℝ) {β ρ : ℝ → ℝ} (hL₀ : 0 < L₀)
    (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (a₀ : ℂ) (n : ℕ) :
    IsScFam n ℂ (Zs δs h0 hmono 3) (Zs δs h0 hmono 3) (gwIsoPa_W a₀)
      (fun b => gwIsoQ_ShSc δs h0 hmono L₀ ϑ₀ S β ρ (gwIsoQ_pb a₀ b)) :=
  gwIsoQ_isScFam_comp_contDiffOn (gwIsoQ_ShSc_isScFam δs h0 hmono ϑ₀ S hL₀ hβ hρ hρc n)
    (gwIsoPa_isOpen_W a₀) (gwIsoQ_pb_contDiffOn a₀) fun _ hb => gwIsoQ_pb_mem_B hb

/-- **`(b, u) ↦ Sh_{p(b)} u` is sc-smooth on `W ⊕ H^{3+m,δ_m}(ℝ × S¹)`.** -/
theorem gwIsoQ_ShScB_scSmooth {L₀ : ℝ} (ϑ₀ S : ℝ) {β ρ : ℝ → ℝ} (hL₀ : 0 < L₀)
    (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (a₀ : ℂ) :
    IsScSmooth (famDom (Zs δs h0 hmono 3) (gwIsoPa_W a₀))
      (famMap fun b => gwIsoQ_ShSc δs h0 hmono L₀ ϑ₀ S β ρ (gwIsoQ_pb a₀ b)) := fun n =>
  (gwIsoQ_ShScB_isScFam δs h0 hmono ϑ₀ S hL₀ hβ hρ hρc a₀ n).isSck (gwIsoPa_isOpen_W a₀)

end Shear

/-! ## 3. Witness -/

/-- **All hypotheses are satisfiable**: for `a₀ ≠ 0`, `|a₀| < 1/2`, the reference values
`L₀ = R(a₀) + 2`, `ϑ₀ = θ(a₀)`, an `IsCutoff` profile `β` and the cut-off `ρ = gwIsoQ_satD 0`,
`a₀ ∈ W` and `(b, u) ↦ Sh_{p(b)} u` is sc-smooth on `W ⊕ H^{3+m,δ_m}` for the weights
`nodeWeights`. -/
theorem gwIsoQ_ShSc_witness {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) :
    a₀ ∈ gwIsoPa_W a₀ ∧
    IsScSmooth (famDom (Zs nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 3)
        (gwIsoPa_W a₀))
      (famMap fun b => gwIsoQ_ShSc nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) stdCutoff
        (gwIsoQ_satD 0) (gwIsoQ_pb a₀ b)) :=
  ⟨gwIsoPa_mem_W ha0 ha, gwIsoQ_ShScB_scSmooth _ _ _ _ _ (gwIsoQ_pb_self_pos ha0 ha)
    isCutoff_stdCutoff.smooth (gwIsoQ_contDiff_satD 0) (gwIsoQ_hasCompactSupport_satD 0) a₀⟩

end GWMemoir
