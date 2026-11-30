import GWMemoir.SaQFredS
import GWMemoir.NodeSaMfdMob

/-!
# `∂̄_J` along `Ψ_a` on the whole core of the first sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13, 20) and §1.3 (the Cauchy–Riemann operator, p. 8), at the nodal pair of
`twoSpheres`, for `0 < |a| < 1/2`.

## Reading

`GWMemoir.SaQFredS` reads `Ψ_a = M_{c(a)}` on the core of the first sphere in the chart `χ → χ`,
which covers every core point except `-e₂` (`z = ∞`) and `e₁` (`M_c(e₁) = ∞`).  For `c ≠ 1, i`,
`M_c` is the Möbius diffeomorphism `nodeSaMfd_mobC` of `S²`, `j`-holomorphic at every point
(`nodeSaMfd_mobC_holo`, `GWMemoir.NodeSaMfdMob`); its differential is a linear equivalence
(`Diffeomorph.mfderivToContinuousLinearEquiv`).  So `M_c` is `j`-holomorphic with an invertible
derivative on all of `S²`, and the two points are covered.

## Main results

* **`saQS_mob_holInv_all`**: for `c ≠ 1, i`, `M_c` is `j`-holomorphic with an invertible
  derivative at every point of `S²`.
* **`saQS_Psi_holInv_full`**: on the whole core of both spheres, `Ψ_a` is `j`-holomorphic with an
  invertible derivative.
* **`saQS_dbar_core1_full`**: on the whole core of the first sphere,
  `∂̄_J(w)(y) = ∂̄_J(w_a ∘ Ψ_a⁻¹)(Ψ_a(y)) ∘ TΨ_a(y)`, and the two vanish together.
* **`saQS_witness_pts`**: `a = 1/4`, the core point `-e₂`, `Q = S²`, `J = j`, `v = id`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-- **`M_c` is `j`-holomorphic with an invertible derivative on all of `S²`**, for `c ≠ 1, i`. -/
theorem saQS_mob_holInv_all {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (p : S2) :
    saQS_HolInv (nodeSa_mob c) p := by
  have e : nodeSa_mob c = ⇑(nodeSaMfd_mobC hc1 hcI) :=
    funext fun y => (nodeSaMfd_mobC_apply hc1 hcI y).symm
  rw [e]
  exact ⟨(nodeSaMfd_mobC hc1 hcI).mdifferentiable (by simp) p, nodeSaMfd_mobC_holo hc1 hcI p,
    ((nodeSaMfd_mobC hc1 hcI).mfderivToContinuousLinearEquiv (by simp) p).bijective⟩

/-- **`Ψ_a` on the whole core**: on the core of each sphere, `Ψ_a` is `j`-holomorphic with an
invertible derivative, `-e₂` and `e₁` of the first core included. -/
theorem saQS_Psi_holInv_full {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (∀ p (hp : ¬ nodeSa_disc p),
      nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)) = nodeSa_mob (nodeSa_c a) p ∧
        saQS_HolInv (nodeSa_mob (nodeSa_c a)) p) ∧
    ∀ p (hp : ¬ nodeSa_disc p),
      nodeSa_Psi a (Sum.inl (nodeSa_core2 p hp)) = saQS_g (nodeSa_c a) p ∧
        saQS_HolInv (saQS_g (nodeSa_c a)) p :=
  ⟨fun p _ => ⟨rfl, saQS_mob_holInv_all (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) p⟩,
    (saQS_Psi_holInv ha0 ha).2⟩

section Dbar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (J : AlmostComplexStructure E Q)
  {w : twoSpheres.S → Q} {v : S2 → Q}

/-- **`∂̄_J` along `Ψ_a` on the whole core of the first sphere**: if `v ∘ Ψ_a = w` on the core,
then at every core point `y` of the first sphere with `v` differentiable at `Ψ_a(y)`,
`∂̄_J(w)(y) = ∂̄_J(v)(Ψ_a(y)) ∘ TΨ_a(y)`, and the two vanish together. -/
theorem saQS_dbar_core1_full
    (hvw : ∀ p hp, v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp))) = w (Sum.inl p)) {p : S2}
    (hp : ¬ nodeSa_disc p)
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)))) :
    twoSpheres.dbar J w (Sum.inl p) =
        ((nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) p) ∧
      (twoSpheres.dbar J w (Sum.inl p) = 0 ↔
        (nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp))) = 0) := by
  obtain ⟨hf, hj, hb⟩ := ((saQS_Psi_holInv_full ha0 ha).1 p hp).2
  have hw : (w ∘ Sum.inl) =ᶠ[𝓝 p] v ∘ nodeSa_mob (nodeSa_c a) := by
    filter_upwards [saQS_isOpen_core.mem_nhds hp] with y hy using (hvw y hy).symm
  have hT : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w (Sum.inl p) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) v (nodeSa_mob (nodeSa_c a) p)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) p) := by
    have e := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) (M' := S2) w p
    erw [e]
    erw [hw.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E))]
    exact mfderiv_comp p hv hf
  have hD : twoSpheres.dbar J w (Sum.inl p) =
      ((nodeSa_surf a ha0 ha).dbar J v (nodeSa_Psi a (Sum.inl (nodeSa_core1 p hp)))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) p) := by
    unfold NodalSurface.dbar NodalSurface.Tu
    rw [hT, show w (Sum.inl p) = v (nodeSa_mob (nodeSa_c a) p) from hw.eq_of_nhds]
    exact saQS_dbar_alg (E := E) _ _ _ _ _ hj
  exact ⟨hD, by rw [hD]; exact saQS_comp_eq_zero_iff hb.2⟩

end Dbar

/-- **Witness at `-e₂`**: `a = 1/4`, the core point `-e₂` of the first sphere (`z = ∞`), `Q = S²`
with `J = j`, `v = id` and `w = v ∘ Ψ_a` on the core satisfy the hypotheses of
`saQS_dbar_core1_full`. -/
theorem saQS_witness_pts :
    ∃ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hp : ¬ nodeSa_disc (-pt 2)),
      twoSpheres.dbar jStd (Sum.elim (nodeSa_mob (nodeSa_c a)) (saQS_g (nodeSa_c a)) :
          twoSpheres.S → S2) (Sum.inl (-pt 2)) =
        ((nodeSa_surf a ha0 ha).dbar jStd id
          (nodeSa_Psi a (Sum.inl (nodeSa_core1 (-pt 2) hp)))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) (-pt 2)) := by
  have ha0 : ((1 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
  have ha : ‖((1 / 4 : ℝ) : ℂ)‖ < 1 / 2 := by rw [Complex.norm_real]; norm_num
  exact ⟨_, ha0, ha, nodeSa_not_disc_neg,
    (saQS_dbar_core1_full ha0 ha jStd (w := Sum.elim (nodeSa_mob _) (saQS_g _)) (v := id)
      (fun _ _ => rfl) nodeSa_not_disc_neg mdifferentiableAt_id).1⟩

end GWMemoir
