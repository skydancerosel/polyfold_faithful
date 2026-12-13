import GWMemoir.P1NCOChart
import GWMemoir.P1NCRNeck

/-!
# The anti-linear part of the derivative of a section along a holomorphic map, in two charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and §1.2
(p. 7: the fibre of `W` over `u`), for `Q = ℙ¹ = S²`, `J = jStd`, along a smooth map
`u : X.S → S²` of a nodal surface which is holomorphic (`du ∘ j = J ∘ du`).

A section `η` along `u` is read in the chart `ψ_z` of `X.S` and the chart `ψ_q` of `S²` as

  `c̃(x) = Γ_{u(y) → q} η(y)`,   `y = ψ_z⁻¹(x)`   (`ntRd u q z η`),

and `ntTwAt u q z η y = L + J_q L j̃`, `L = D c̃(ψ_z y)`, `J_q` the (constant) reading of `jStd`
in the chart at `q` and `j̃ = jMat z y` the reading of `j`, is twice the anti-linear part of
`L`.  For two pairs of charts the readings are related by
`c̃'(x) = Dτ(g x) c̃(φ x)`, with `τ = ψ_{q'} ∘ ψ_q⁻¹`, `g = ψ_q ∘ u ∘ ψ_z⁻¹` and
`φ = ψ_{z'} ∘ ψ_z⁻¹`; the second-order term `D²τ(Dg ·, c̃)` is complex-linear because `u` is
holomorphic, and drops out of the anti-linear part.  This generalizes `p1nco_twist_change` (the
case `g = id`, `φ = id`) of `GWMemoir.P1NCOChart`.

## Main results

* `nt_rel_hasFDerivAt`, **`nt_twist_hol`**: the statements for maps of `ℝ²`;
* `nt_fderiv_dom`, `nt_differentiableAt_dom`: the derivative of a change of charts of `X.S`
  is `Γ_{z → z'}`;
* `nt_hol_chart`: a holomorphic map `u` read in the charts `ψ_z`, `ψ_q` is differentiable and
  `Dg ∘ j̃ = J_q ∘ Dg`;
* `ntRd`, `ntTwAt`; `nt_rd_rel`, `nt_rd_diff`;
* **`ntTwAt_change`**: `ntTwAt u q' z η y = Γ_{q → q'} ∘ ntTwAt u q y η y ∘ Γ_{z → y}` at every
  point `y` of the chart at `z` with `u(y)` in the charts at `q` and `q'`;
* `nt_mfderiv_chart`: the derivative of a function `f = g ∘ ψ_z` near `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Maps of `ℝ²` -/

/-- The derivative of `x ↦ Dτ(g x) (b (φ x))`. -/
theorem nt_rel_hasFDerivAt {τ g φ a b : E2 → E2} {x : E2} {N : Set E2} (hN : IsOpen N)
    (hgx : g x ∈ N) (hτ : ContDiffOn ℝ 2 τ N) (hg : DifferentiableAt ℝ g x)
    (hφ : DifferentiableAt ℝ φ x) (hb : DifferentiableAt ℝ b (φ x))
    (hrel : a =ᶠ[𝓝 x] fun x₁ => fderiv ℝ τ (g x₁) (b (φ x₁))) :
    HasFDerivAt a (fderiv ℝ τ (g x) ∘L (fderiv ℝ b (φ x) ∘L fderiv ℝ φ x) +
      ((fderiv ℝ (fderiv ℝ τ) (g x)).comp (fderiv ℝ g x)).flip (b (φ x))) x := by
  have hτx : ContDiffAt ℝ 2 τ (g x) := hτ.contDiffAt (hN.mem_nhds hgx)
  have hG : DifferentiableAt ℝ (fderiv ℝ τ) (g x) :=
    (hτx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hbφ : HasFDerivAt (fun x₁ => b (φ x₁)) (fderiv ℝ b (φ x) ∘L fderiv ℝ φ x) x :=
    hb.hasFDerivAt.comp x hφ.hasFDerivAt
  have hGg : HasFDerivAt (fun x₁ => fderiv ℝ τ (g x₁))
      ((fderiv ℝ (fderiv ℝ τ) (g x)).comp (fderiv ℝ g x)) x :=
    hG.hasFDerivAt.comp x hg.hasFDerivAt
  exact (hGg.clm_apply hbφ).congr_of_eventuallyEq hrel

/-- **The anti-linear part of the derivative under a holomorphic change of coordinates, along a
holomorphic map**: if `a = Dτ(g ·) b(φ ·)` near `x`, `τ` is of class `C²` near `g x` with
`Dτ J = J' Dτ`, and `Dg(x) j = J Dg(x)`, then
`Da + J' Da j = Dτ(g x) ∘ (M + J M j)` at `x`, `M = Db(φ x) Dφ(x)`. -/
theorem nt_twist_hol {τ g φ a b : E2 → E2} {x : E2} {N : Set E2} {J J' j : E2 →L[ℝ] E2}
    (hN : IsOpen N) (hgx : g x ∈ N) (hτ : ContDiffOn ℝ 2 τ N)
    (hJ : ∀ x₁ ∈ N, ∀ v, fderiv ℝ τ x₁ (J v) = J' (fderiv ℝ τ x₁ v))
    (hJ' : ∀ w, J' (J' w) = -w)
    (hg : DifferentiableAt ℝ g x) (hgJ : ∀ v, fderiv ℝ g x (j v) = J (fderiv ℝ g x v))
    (hφ : DifferentiableAt ℝ φ x) (hb : DifferentiableAt ℝ b (φ x))
    (hrel : a =ᶠ[𝓝 x] fun x₁ => fderiv ℝ τ (g x₁) (b (φ x₁))) :
    fderiv ℝ a x + J' ∘L fderiv ℝ a x ∘L j =
      fderiv ℝ τ (g x) ∘L (fderiv ℝ b (φ x) ∘L fderiv ℝ φ x +
        J ∘L (fderiv ℝ b (φ x) ∘L fderiv ℝ φ x) ∘L j) := by
  have ha := nt_rel_hasFDerivAt hN hgx hτ hg hφ hb hrel
  have hτx : ContDiffAt ℝ 2 τ (g x) := hτ.contDiffAt (hN.mem_nhds hgx)
  have hG : DifferentiableAt ℝ (fderiv ℝ τ) (g x) :=
    (hτx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set G' : E2 →L[ℝ] E2 →L[ℝ] E2 := fderiv ℝ (fderiv ℝ τ) (g x) with hG'
  have hsym : ∀ v w, G' v w = G' w v := fun v w =>
    (hτx.isSymmSndFDerivAt (by simp)) v w
  have hGJ : ∀ h v, G' h (J v) = J' (G' h v) := by
    intro h v
    have ha' : HasFDerivAt (fun x₁ => fderiv ℝ τ x₁ (J v)) (G'.flip (J v)) (g x) := by
      have := hG.hasFDerivAt.clm_apply (hasFDerivAt_const (J v) (g x))
      simpa using this
    have hb' : HasFDerivAt (fun x₁ => J' (fderiv ℝ τ x₁ v)) (J'.comp (G'.flip v)) (g x) := by
      have h3 : HasFDerivAt (fun x₁ => fderiv ℝ τ x₁ v) (G'.flip v) (g x) := by
        have := hG.hasFDerivAt.clm_apply (hasFDerivAt_const v (g x))
        simpa using this
      exact J'.hasFDerivAt.comp (g x) h3
    have hev2 : (fun x₁ => fderiv ℝ τ x₁ (J v)) =ᶠ[𝓝 (g x)] fun x₁ => J' (fderiv ℝ τ x₁ v) := by
      filter_upwards [hN.mem_nhds hgx] with x₁ hx₁ using hJ x₁ hx₁ v
    have := (ha'.congr_of_eventuallyEq hev2.symm).unique hb'
    exact congrArg (fun S : E2 →L[ℝ] E2 => S h) this
  have hTJ : ∀ v, fderiv ℝ τ (g x) (J v) = J' (fderiv ℝ τ (g x) v) := hJ _ hgx
  rw [ha.fderiv]
  ext1 h
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
    ContinuousLinearMap.flip_apply, map_add]
  rw [hgJ, hsym (J _), hGJ, hsym _ (fderiv ℝ g x h), hJ', hTJ]
  abel

/-! ## 2. The charts of `X.S` -/

section Charts

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)

include hT in
lemma nt_symm_mem_source (z : X.S) (x : E2) :
    (extChartAt 𝓘(ℝ, E2) z).symm x ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
  (extChartAt 𝓘(ℝ, E2) z).map_target (mem_target hT z x)

include hT in
/-- **The derivative of a change of charts of `X.S` is `Γ_{z → z'}`.** -/
lemma nt_fderiv_dom (z z' : X.S) (x : E2) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E2) z' ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x =
      tangentCoordChange 𝓘(ℝ, E2) z z' ((extChartAt 𝓘(ℝ, E2) z).symm x) := by
  rw [tangentCoordChange_def, (extChartAt 𝓘(ℝ, E2) z).right_inv (mem_target hT z x)]
  simp

include hT in
/-- A change of charts of `X.S` is differentiable where it is defined. -/
lemma nt_differentiableAt_dom {z z' : X.S} {x : E2}
    (hx : (extChartAt 𝓘(ℝ, E2) z).symm x ∈ (extChartAt 𝓘(ℝ, E2) z').source) :
    DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E2) z' ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x := by
  have h := contDiffOn_ext_coord_change (I := 𝓘(ℝ, E2)) (n := 2) z' z
  have hc : Continuous (extChartAt 𝓘(ℝ, E2) z).symm :=
    (contMDiff_extChartAt_symm hT z).continuous
  have hO : IsOpen ((extChartAt 𝓘(ℝ, E2) z).symm ⁻¹' (extChartAt 𝓘(ℝ, E2) z').source) :=
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z').preimage hc
  have hsub : (extChartAt 𝓘(ℝ, E2) z).symm ⁻¹' (extChartAt 𝓘(ℝ, E2) z').source ⊆
      ((extChartAt 𝓘(ℝ, E2) z).symm.trans (extChartAt 𝓘(ℝ, E2) z')).source := by
    intro x' hx'
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨mem_target hT z x', hx'⟩
  exact ((h.mono hsub).contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)

include hT in
lemma nt_tcc_inv {z y : X.S} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) z y y (tangentCoordChange 𝓘(ℝ, E2) y z y w) = w := by
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
    tangentCoordChange_self (mem_extChartAt_source y)]

/-- `Γ_{z → y}` intertwines the reading of `j` in the chart at `z` with `j(y)`. -/
lemma nt_tcc_jMat {z y : X.S} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) z y y (jMat z y v) =
      X.j.J y (tangentCoordChange 𝓘(ℝ, E2) z y y v) := by
  change tangentCoordChange 𝓘(ℝ, E2) z y y (tangentCoordChange 𝓘(ℝ, E2) y z y
    (X.j.J y (tangentCoordChange 𝓘(ℝ, E2) z y y v))) = _
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
    tangentCoordChange_self (mem_extChartAt_source y)]

/-- `j(y)` read in the chart at `y` is `j(y)`. -/
lemma nt_jMat_self (y : X.S) : jMat y y = X.j.J y := by
  ext1 v
  change tangentCoordChange 𝓘(ℝ, E2) y y y (X.j.J y (tangentCoordChange 𝓘(ℝ, E2) y y y v)) = _
  rw [tangentCoordChange_self (mem_extChartAt_source y),
    tangentCoordChange_self (mem_extChartAt_source y)]

include hT in
/-- **The derivative of a function which reads `g` in the chart `ψ_z` near `y`**:
`df(y) = Dg(ψ_z(y)) ∘ Γ_{y → z}`. -/
theorem nt_mfderiv_chart {f : X.S → E2} {g : E2 → E2} {z y : X.S}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hev : f =ᶠ[𝓝 y] g ∘ extChartAt 𝓘(ℝ, E2) z) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y =
      (fderiv ℝ g (extChartAt 𝓘(ℝ, E2) z y)).comp (tangentCoordChange 𝓘(ℝ, E2) y z y) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  have hψ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hy)
  have hsx : ψ.symm (ψ y) = y := ψ.left_inv hy
  have hsymm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.symm (ψ y) :=
    ((contMDiff_extChartAt_symm hT z) (ψ y)).mdifferentiableAt (by simp)
  by_cases hg : DifferentiableAt ℝ g (ψ y)
  · have hg' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (ψ y) := hg.mdifferentiableAt
    have hmc : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y = tangentCoordChange 𝓘(ℝ, E2) y z y := by
      have hy' := hy
      rw [extChartAt_source] at hy'
      exact (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E2)) hy').symm ▸ rfl
    rw [hev.mfderiv_eq, mfderiv_comp y hg' hψ, mfderiv_eq_fderiv, hmc]
    rfl
  · have hf : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y := by
      intro hf
      have hev' : g =ᶠ[𝓝 (ψ y)] f ∘ ψ.symm := by
        have h1 : ∀ᶠ x' in 𝓝 (ψ y), f (ψ.symm x') = (g ∘ ψ) (ψ.symm x') :=
          hsymm.continuousAt.tendsto.eventually (by rw [hsx]; exact hev)
        filter_upwards [h1] with x' hx'
        rw [Function.comp_apply, hx', Function.comp_apply, ψ.right_inv (mem_target hT z x')]
      have hf' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (ψ.symm (ψ y)) := by rw [hsx]; exact hf
      have hgm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (ψ y) :=
        (hf'.comp (ψ y) hsymm).congr_of_eventuallyEq hev'
      exact hg (mdifferentiableAt_iff_differentiableAt.1 hgm)
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, fderiv_zero_of_not_differentiableAt hg]
    exact (ContinuousLinearMap.zero_comp _).symm

end Charts

/-! ## 3. A holomorphic map read in charts -/

section Hol

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)

include hT hu in
/-- **A smooth map read in charts**: `g = ψ_q ∘ u ∘ ψ_z⁻¹` is differentiable at `ψ_z(y)`, with
derivative `Γ_{u(y) → q} ∘ du(y) ∘ Γ_{z → y}`. -/
theorem nt_map_chart {q : S2} {z y : X.S} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hq : u y ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
        (extChartAt 𝓘(ℝ, E2) z y) ∧
      fderiv ℝ (extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
          (extChartAt 𝓘(ℝ, E2) z y) =
        tangentCoordChange 𝓘(ℝ, E2) (u y) q (u y) ∘L mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y ∘L
          tangentCoordChange 𝓘(ℝ, E2) z y y := by
  set x := extChartAt 𝓘(ℝ, E2) z y with hx
  have hsx : (extChartAt 𝓘(ℝ, E2) z).symm x = y := (extChartAt 𝓘(ℝ, E2) z).left_inv hy
  have hsymm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm x :=
    ((contMDiff_extChartAt_symm hT z) x).mdifferentiableAt (by simp)
  have hu' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u ((extChartAt 𝓘(ℝ, E2) z).symm x) := by
    rw [hsx]; exact (hu y).mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) q)
      (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
    rw [hsx]; exact s2_mdifferentiableAt_chart q (u y) hq
  have hm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x :=
    hqd.comp x (hu'.comp x hsymm)
  refine ⟨mdifferentiableAt_iff_differentiableAt.1 hm, ?_⟩
  have e : (u ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x = u y := by
    rw [Function.comp_apply, hsx]
  rw [← mfderiv_eq_fderiv, mfderiv_comp x hqd (hu'.comp x hsymm), mfderiv_comp x hu' hsymm,
    mfderiv_extChartAt_symm_eq hT z x, hsx]
  erw [e, s2_mfderiv_chart q (u y) hq]
  rfl

include hT hu in
/-- **A holomorphic map read in charts is holomorphic**: `Dg ∘ j̃ = J_q ∘ Dg` at `ψ_z(y)`, with
`j̃ = jMat z y` and `J_q` the constant reading of `jStd` in the chart at `q`. -/
theorem nt_hol_chart
    (hhol : ∀ y w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (X.j.J y w) =
      jStdMap (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y w))
    {q : S2} {z y : X.S} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hq : u y ∈ (extChartAt 𝓘(ℝ, E2) q).source) (v : E2) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
        (extChartAt 𝓘(ℝ, E2) z y) (jMat z y v) =
      s2J jStd q 0 (fderiv ℝ (extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
        (extChartAt 𝓘(ℝ, E2) z y) v) := by
  obtain ⟨b, -, hb⟩ := S2DegLin.s2J_rot_const q
  rw [(nt_map_chart hT hu hy hq).2]
  change tangentCoordChange 𝓘(ℝ, E2) (u y) q (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y
      (tangentCoordChange 𝓘(ℝ, E2) z y y (jMat z y v))) =
    s2J jStd q 0 (tangentCoordChange 𝓘(ℝ, E2) (u y) q (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y
      (tangentCoordChange 𝓘(ℝ, E2) z y y v)))
  rw [nt_tcc_jMat hy, hhol]
  have h := p1k_tcc_j hq (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (tangentCoordChange 𝓘(ℝ, E2) z y y v))
  rw [hb] at h
  rw [hb]
  exact h

end Hol

/-! ## 4. The reading of a section and its twisted derivative -/

section Reading

variable {m : ℕ} {X : NodalSurface m}

/-- **The section `η` along `u` read in the chart of `X.S` at `z` and the chart of `S²` at
`q`**: `c̃(x) = Γ_{u(y) → q} η(y)`, `y = ψ_z⁻¹(x)`. -/
def ntRd (u : X.S → S2) (q : S2) (z : X.S) (η : Section E2 X) (x : E2) : E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) q
    (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (η ((extChartAt 𝓘(ℝ, E2) z).symm x))

/-- **`L + J_q L j̃`**, with `L` the derivative at `ψ_z(y)` of the reading of `η` in the charts
at `z` and `q`, `J_q` the reading of `jStd` and `j̃ = jMat z y`: twice the anti-linear part of
`L`. -/
def ntTwAt (u : X.S → S2) (q : S2) (z : X.S) (η : Section E2 X) (y : X.S) : E2 →L[ℝ] E2 :=
  fderiv ℝ (ntRd u q z η) (extChartAt 𝓘(ℝ, E2) z y) +
    s2J jStd q 0 ∘L fderiv ℝ (ntRd u q z η) (extChartAt 𝓘(ℝ, E2) z y) ∘L jMat z y

variable (hT : ChartsOnto X) {u : X.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (η : Section E2 X)

include hT hu in
/-- **The readings in two pairs of charts**:
`c̃_{q',z}(x) = Dτ(g x) c̃_{q,z'}(φ x)` near `ψ_z(y)`. -/
theorem nt_rd_rel {q q' : S2} {z z' y : X.S} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hy' : y ∈ (extChartAt 𝓘(ℝ, E2) z').source) (hq : u y ∈ (extChartAt 𝓘(ℝ, E2) q).source)
    (hq' : u y ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    ntRd u q' z η =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) z y)] fun x =>
      fderiv ℝ (extChartAt 𝓘(ℝ, E2) q' ∘ (extChartAt 𝓘(ℝ, E2) q).symm)
        ((extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x)
        (ntRd u q z' η ((extChartAt 𝓘(ℝ, E2) z' ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z with hψ
  have hsx : ψ.symm (ψ y) = y := ψ.left_inv hy
  have hc : ContinuousAt ψ.symm (ψ y) :=
    ((contMDiff_extChartAt_symm hT z).continuous).continuousAt
  have hO : IsOpen ((extChartAt 𝓘(ℝ, E2) z').source ∩
      u ⁻¹' ((extChartAt 𝓘(ℝ, E2) q).source ∩ (extChartAt 𝓘(ℝ, E2) q').source)) :=
    (isOpen_extChartAt_source _).inter (((isOpen_extChartAt_source _).inter
      (isOpen_extChartAt_source _)).preimage hu.continuous)
  have hev : ∀ᶠ x in 𝓝 (ψ y), ψ.symm x ∈ (extChartAt 𝓘(ℝ, E2) z').source ∩
      u ⁻¹' ((extChartAt 𝓘(ℝ, E2) q).source ∩ (extChartAt 𝓘(ℝ, E2) q').source) :=
    hc.preimage_mem_nhds (by rw [hsx]; exact hO.mem_nhds ⟨hy', hq, hq'⟩)
  filter_upwards [hev] with x hx
  obtain ⟨h1, h2, h3⟩ := hx
  have e1 : (extChartAt 𝓘(ℝ, E2) z').symm ((extChartAt 𝓘(ℝ, E2) z') (ψ.symm x)) = ψ.symm x :=
    (extChartAt 𝓘(ℝ, E2) z').left_inv h1
  have e2 := p1nco_tcc_fderiv q q' ((extChartAt 𝓘(ℝ, E2) q) (u (ψ.symm x)))
  rw [(extChartAt 𝓘(ℝ, E2) q).left_inv h2] at e2
  simp only [Function.comp_apply, ntRd]
  rw [e1, e2, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h2⟩, h3⟩]

include hT hu in
/-- **The reading in the charts at `z`, `q'` is differentiable where the reading in the charts at
`z'`, `q` is.** -/
theorem nt_rd_diff {q q' : S2} {z z' y : X.S} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hy' : y ∈ (extChartAt 𝓘(ℝ, E2) z').source) (hq : u y ∈ (extChartAt 𝓘(ℝ, E2) q).source)
    (hq' : u y ∈ (extChartAt 𝓘(ℝ, E2) q').source)
    (hb : DifferentiableAt ℝ (ntRd u q z' η) (extChartAt 𝓘(ℝ, E2) z' y)) :
    DifferentiableAt ℝ (ntRd u q' z η) (extChartAt 𝓘(ℝ, E2) z y) := by
  have hsx : (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z y) = y :=
    (extChartAt 𝓘(ℝ, E2) z).left_inv hy
  have hφx : (extChartAt 𝓘(ℝ, E2) z' ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
      (extChartAt 𝓘(ℝ, E2) z y) = extChartAt 𝓘(ℝ, E2) z' y := by
    rw [Function.comp_apply, hsx]
  have hgx : (extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
      (extChartAt 𝓘(ℝ, E2) z y) ∈ p1ncoDom q q' := by
    simp only [Function.comp_apply, hsx]
    exact mem_p1ncoDom q q' hq hq'
  exact (nt_rel_hasFDerivAt (isOpen_p1ncoDom q q') hgx (contDiffOn_p1nco_change q q')
    (nt_map_chart hT hu hy hq).1 (nt_differentiableAt_dom hT (by rw [hsx]; exact hy'))
    (by rw [hφx]; exact hb) (nt_rd_rel hT hu η hy hy' hq hq')).differentiableAt

include hT hu in
/-- **The twisted derivative in two pairs of charts**: at a point `y` of the chart at `z` with
`u(y)` in the charts at `q` and `q'`,
`ntTwAt u q' z η y = Γ_{q → q'} ∘ ntTwAt u q y η y ∘ Γ_{z → y}`. -/
theorem ntTwAt_change
    (hhol : ∀ y w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (X.j.J y w) =
      jStdMap (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y w))
    {q q' : S2} {z y : X.S} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hq : u y ∈ (extChartAt 𝓘(ℝ, E2) q).source)
    (hq' : u y ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    ntTwAt u q' z η y =
      tangentCoordChange 𝓘(ℝ, E2) q q' (u y) ∘L ntTwAt u q y η y ∘L
        tangentCoordChange 𝓘(ℝ, E2) z y y := by
  have hyy : y ∈ (extChartAt 𝓘(ℝ, E2) y).source := mem_extChartAt_source y
  by_cases hb : DifferentiableAt ℝ (ntRd u q y η) (extChartAt 𝓘(ℝ, E2) y y)
  · have hsx : (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z y) = y :=
      (extChartAt 𝓘(ℝ, E2) z).left_inv hy
    have hφx : (extChartAt 𝓘(ℝ, E2) y ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
        (extChartAt 𝓘(ℝ, E2) z y) = extChartAt 𝓘(ℝ, E2) y y := by
      rw [Function.comp_apply, hsx]
    have hgx : (extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
        (extChartAt 𝓘(ℝ, E2) z y) ∈ p1ncoDom q q' := by
      simp only [Function.comp_apply, hsx]
      exact mem_p1ncoDom q q' hq hq'
    obtain ⟨b, -, hbJ⟩ := S2DegLin.s2J_rot_const q
    obtain ⟨b', -, hbJ'⟩ := S2DegLin.s2J_rot_const q'
    have key := nt_twist_hol (J := s2J jStd q 0) (J' := s2J jStd q' 0) (j := jMat z y)
      (isOpen_p1ncoDom q q') hgx (contDiffOn_p1nco_change q q')
      (fun x₁ hx₁ v => by
        have h := p1nco_tcc_J q q' (s2_symm_mem_source q x₁) hx₁ v
        rw [p1nco_tcc_fderiv]
        rw [hbJ, hbJ'] at h ⊢
        exact h)
      (fun w => p1nck_s2J_sq q' 0 w) (nt_map_chart hT hu hy hq).1
      (nt_hol_chart hT hu hhol hy hq) (nt_differentiableAt_dom hT (by rw [hsx]; exact hyy))
      (by rw [hφx]; exact hb) (nt_rd_rel hT hu η hy hyy hq hq')
    have hτ : fderiv ℝ (extChartAt 𝓘(ℝ, E2) q' ∘ (extChartAt 𝓘(ℝ, E2) q).symm)
        ((extChartAt 𝓘(ℝ, E2) q ∘ u ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
          (extChartAt 𝓘(ℝ, E2) z y)) = tangentCoordChange 𝓘(ℝ, E2) q q' (u y) := by
      rw [p1nco_tcc_fderiv]
      simp only [Function.comp_apply, hsx]
      rw [(extChartAt 𝓘(ℝ, E2) q).left_inv hq]
    have hD : fderiv ℝ (extChartAt 𝓘(ℝ, E2) y ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
        (extChartAt 𝓘(ℝ, E2) z y) = tangentCoordChange 𝓘(ℝ, E2) z y y := by
      rw [nt_fderiv_dom hT, hsx]
    rw [hτ, hD, hφx] at key
    unfold ntTwAt
    rw [key]
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply]
    rw [nt_tcc_jMat hy, nt_jMat_self]
  · have hb' : ¬ DifferentiableAt ℝ (ntRd u q' z η) (extChartAt 𝓘(ℝ, E2) z y) := fun h =>
      hb (nt_rd_diff hT hu η hyy hy hq' hq h)
    simp only [ntTwAt, fderiv_zero_of_not_differentiableAt hb,
      fderiv_zero_of_not_differentiableAt hb']
    simp

end Reading

end GWMemoir
