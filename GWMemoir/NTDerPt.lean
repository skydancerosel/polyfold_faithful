import GWMemoir.NTFillDisc
import GWMemoir.NTDerQ

/-!
# The pointwise linearization of the section of a tree chart on the components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at a normalized centre
`c : NTCentre T` on a tree of round spheres, for a local addition `L` of `S²`; the analogue of
`GWMemoir.P1NCF2` §3 (`p1ncf2_hasDerivAt_disc`) for the components of a tree.

On the component `v`, where `1 − Σ χ₄² ≠ 0`, the section `f_c(t η)` is the section of one sphere
`qFu (c.u v)` of `t μ η` (`GWMemoir.ntFi_secF_comp`), and the derivative at `t = 0` of the
latter is computed in `GWMemoir.NTDerQ`.

## Main results

* **`ntd_hasDerivAt_secF_comp`**: at a point `y` of the component `v` with
  `(1 − Σ χ₄²)(y) ≠ 0` at which the reading of `η` in the charts at `y` and `c(y)` is
  differentiable, `t ↦ f_c(t η)(y)` has the derivative `ntForm c η (y)` at `t = 0`;
* `ntDerCmp ξ = Σ_v (1 − Σ χ₄²) ξ|_v`, extended by `0` (the component part of the partition of
  the forms); `ntDerCmp_apply`: at a point of `v` it is `(1 − Σ χ₄²) ξ`;
* **`ntd_hasDerivAt_cmp`**: `t ↦ ntDerCmp (f_c(t η)) (y)` has the derivative
  `ntDerCmp (ntForm c η) (y)` at `t = 0`, at every point `y` where `1 − Σ χ₄² ≠ 0` implies the
  differentiability of the reading of `η`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open S2Q

variable {m : ℕ} {T : SphTree m} (c : NTCentre T) (L : LocalAddition E2 S2)

/-! ## 1. On a component -/

/-- `μ (t η) = t (μ η)` on a component. -/
lemma ntd_fiSec_smul (v : Fin (T.k + 1)) (μ : T.X.S → ℝ) (η : Section E2 T.X) (t : ℝ) :
    ntFiSec T v μ (t • η) = t • ntFiSec T v μ η := by
  funext z
  change μ (NTSph.comp T.k v z) • (t • η (NTSph.comp T.k v z)) =
    t • (μ (NTSph.comp T.k v z) • η (NTSph.comp T.k v z))
  exact smul_comm _ _ _

/-- **The reading of `η` in the charts of the tree at `y = v(z)` and at `c(y)` is the reading of
`μ η` on the component**, near `ψ_z z`, where `μ = 1` near `z`. -/
lemma ntd_rd_eventually (v : Fin (T.k + 1)) {μ : T.X.S → ℝ} (η : Section E2 T.X) {z : S2}
    (h : ∀ᶠ z' in 𝓝 z, μ (NTSph.comp T.k v z') = 1) :
    ntRd c.fold (c.fold (NTSph.comp T.k v z)) (NTSph.comp T.k v z) η
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) z z)] qC (c.u v) z (ntFiSec T v μ η) := by
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z) :=
    (contMDiff_s2_symm z).continuous.continuousAt
  have hz : (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z) = z :=
    (extChartAt 𝓘(ℝ, E2) z).left_inv (mem_extChartAt_source z)
  have hev : ∀ᶠ x in 𝓝 (extChartAt 𝓘(ℝ, E2) z z),
      μ (NTSph.comp T.k v ((extChartAt 𝓘(ℝ, E2) z).symm x)) = 1 :=
    hc.tendsto.eventually (by rw [hz]; exact h)
  filter_upwards [hev] with x hx
  have hs : (extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z)).symm x =
      NTSph.comp T.k v ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
    congrFun (ntExtChart_symm T.k v z) x
  change tangentCoordChange 𝓘(ℝ, E2) (c.fold ((extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z)).symm x))
      (c.fold (NTSph.comp T.k v z))
      (c.fold ((extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z)).symm x))
      (η ((extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z)).symm x)) =
    tangentCoordChange 𝓘(ℝ, E2) (c.u v ((extChartAt 𝓘(ℝ, E2) z).symm x)) (c.u v z)
      (c.u v ((extChartAt 𝓘(ℝ, E2) z).symm x))
      (μ (NTSph.comp T.k v ((extChartAt 𝓘(ℝ, E2) z).symm x)) •
        η (NTSph.comp T.k v ((extChartAt 𝓘(ℝ, E2) z).symm x)))
  rw [hs, hx, one_smul, c.fold_comp_apply, c.fold_comp_apply]

/-- **`ntForm` at a point of a component**, in terms of the reading on the component. -/
lemma ntd_form_comp (v : Fin (T.k + 1)) (η : Section E2 T.X) {z : S2} {ξ : Section E2 sphere3}
    (hrd : ntRd c.fold (c.fold (NTSph.comp T.k v z)) (NTSph.comp T.k v z) η
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) z z)] qC (c.u v) z ξ) :
    ntForm c η (NTSph.comp T.k v z) =
      (1 / 2 : ℝ) • (fderiv ℝ (qC (c.u v) z ξ) (extChartAt 𝓘(ℝ, E2) z z) +
        s2J jStd (c.u v z) 0 ∘L fderiv ℝ (qC (c.u v) z ξ) (extChartAt 𝓘(ℝ, E2) z z) ∘L
          jStdMap z) := by
  have hj : T.X.j.J (NTSph.comp T.k v z) = jStdMap z := NTSph.ntJ_comp T.k v z
  have hxy : extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z) (NTSph.comp T.k v z) =
      extChartAt 𝓘(ℝ, E2) z z := ntExtChart_apply T.k v z z
  unfold ntForm ntTwAt
  rw [nt_jMat_self, hj, hxy, hrd.fderiv_eq, c.fold_comp_apply]

/-- **The linearization of the section on a component is `ntForm`**: at a point `y = v(z)` with
`(1 − Σ χ₄²)(y) ≠ 0` at which the reading of `η` in the charts at `y` and `c(y)` is
differentiable, `d/dt|_{t=0} f_c(t η)(y) = ntForm c η (y)`. -/
theorem ntd_hasDerivAt_secF_comp (v : Fin (T.k + 1)) (η : Section E2 T.X) {z : S2}
    (hρ : ntCompMulSq T v (NTSph.comp T.k v z) ≠ 0)
    (hd : DifferentiableAt ℝ (ntRd c.fold (c.fold (NTSph.comp T.k v z)) (NTSph.comp T.k v z) η)
      (extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z) (NTSph.comp T.k v z))) :
    HasDerivAt (fun t : ℝ => ntSecF c L (t • η) (NTSph.comp T.k v z))
      (ntForm c η (NTSph.comp T.k v z)) 0 := by
  have hμ : ∀ᶠ z' in 𝓝 z, ntFiMul T v (NTSph.comp T.k v z') = 1 := by
    filter_upwards [ntFiMul_eventually_one hρ] with z' hz'
    rw [ntFiMul_comp, hz']
  have hxy : extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z) (NTSph.comp T.k v z) =
      extChartAt 𝓘(ℝ, E2) z z := ntExtChart_apply T.k v z z
  have hrd := ntd_rd_eventually c v η hμ
  rw [hxy] at hd
  have hd' : DifferentiableAt ℝ (qC (c.u v) z (ntFiSec T v (ntFiMul T v) η))
      (extChartAt 𝓘(ℝ, E2) z z) :=
    hd.congr_of_eventuallyEq hrd.symm
  have key := ntdq_hasDerivAt_qFu_pt L (c.contMDiff_u v) (c.u_holo v) z _ hd'
  rw [ntd_form_comp c v η hrd]
  have e : ∀ t : ℝ, ntSecF c L (t • η) (NTSph.comp T.k v z) =
      qFu jStd L (c.u v) (t • ntFiSec T v (ntFiMul T v) η) z := fun t => by
    rw [ntFi_secF_comp c L v (t • η) hμ, ntd_fiSec_smul]
  simp only [e]
  exact key

/-! ## 2. The component part of the partition of the forms -/

/-- **The component part of a form**, `Σ_v (1 − Σ χ₄²) ξ|_v`, extended by `0`. -/
def ntDerCmp (T : SphTree m) (ξ : Form E2 T.X) : Form E2 T.X :=
  ∑ v, ntExtForm T v (ntCompMulSq T v) (fun z => ξ (NTSph.comp T.k v z))

/-- At a point of the component `v`, the component part is `(1 − Σ χ₄²) ξ`. -/
lemma ntDerCmp_apply (ξ : Form E2 T.X) (v : Fin (T.k + 1)) (z : S2) :
    ntDerCmp T ξ (NTSph.comp T.k v z) =
      ntCompMulSq T v (NTSph.comp T.k v z) • ξ (NTSph.comp T.k v z) := by
  unfold ntDerCmp
  rw [Finset.sum_apply,
    Fintype.sum_eq_single v (fun v' hv' => ntExtForm_comp_ne (Ne.symm hv') _ _ z), ntExtForm_comp]

/-- **The derivative of the component part of the section**: at `y = v(z)`, if
`(1 − Σ χ₄²)(y) ≠ 0` implies that the reading of `η` in the charts at `y` and `c(y)` is
differentiable, then `t ↦ ntDerCmp (f_c(t η)) (y)` has the derivative `ntDerCmp (ntForm c η) (y)`
at `t = 0`. -/
theorem ntd_hasDerivAt_cmp (v : Fin (T.k + 1)) (η : Section E2 T.X) (z : S2)
    (hd : ntCompMulSq T v (NTSph.comp T.k v z) ≠ 0 →
      DifferentiableAt ℝ (ntRd c.fold (c.fold (NTSph.comp T.k v z)) (NTSph.comp T.k v z) η)
        (extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z) (NTSph.comp T.k v z))) :
    HasDerivAt (fun t : ℝ => ntDerCmp T (ntSecF c L (t • η)) (NTSph.comp T.k v z))
      (ntDerCmp T (ntForm c η) (NTSph.comp T.k v z)) 0 := by
  simp only [ntDerCmp_apply]
  by_cases hρ : ntCompMulSq T v (NTSph.comp T.k v z) = 0
  · simp only [hρ, zero_smul]
    exact hasDerivAt_const _ _
  · exact (ntd_hasDerivAt_secF_comp c L v η hρ (hd hρ)).const_smul
      (ntCompMulSq T v (NTSph.comp T.k v z))

end GWMemoir
