import GWMemoir.P1NCKKer

/-!
# The Cauchy–Riemann operator of `TS²` in two charts of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and §1.2
(p. 7: the fibre of `W` over `u`), for `Q = ℙ¹ = S²`, `J = jStd`.

A vector field `ξ` of `S²` is read in the chart `ψ_z` as `c̃_z = s2C z ξ`.  The structure `jStd`
is a constant `J̃_z` in the chart `ψ_z` (`S2DegLin.s2J_rot_const`), and the Cauchy–Riemann
operator of `TS²` reads there

  `L + J̃_z L J̃_z`,   `L = D c̃_z(ψ_z(y))`   (`p1ncoTwS ξ z y`, twice the anti-linear part).

For two charts, with `τ = ψ_{z'} ∘ ψ_z⁻¹`, the readings are related by
`c̃_{z'}(τ x) = Dτ(x) c̃_z(x)`, so

  `D c̃_{z'}(τ x) Dτ(x) = D²τ(x)(·, c̃_z(x)) + Dτ(x) D c̃_z(x)`.

The map `τ` is holomorphic: `Dτ J̃_z = J̃_{z'} Dτ`.  Hence `h ↦ D²τ(x)(h, c)` commutes with the
structures and drops out of the anti-linear part: the expressions in the two charts are the
readings of one form along the identity of `S²`.

## Main results

* `p1nco_twist_change`: the statement for maps of `ℝ²`;
* `p1nco_tcc_fderiv`, `p1nco_tcc_J`, `p1nco_s2C_change`: the derivative of the change of charts
  is `Γ_{z → z'}`, it intertwines the readings of `jStd`, and it relates the readings of a
  vector field;
* `p1nco_differentiableAt_change`: the reading in `ψ_{z'}` is differentiable where the reading
  in `ψ_z` is;
* **`p1ncoTwS_change`**: `p1ncoTwS ξ z' y ∘ Γ_{z → z'} = Γ_{z → z'} ∘ p1ncoTwS ξ z y` at every
  point `y` of the two chart domains;
* `p1nco_mfderiv_chart`: the derivative of a function `f = g ∘ ψ_z` near `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Maps of `ℝ²` -/

/-- **The anti-linear part of the derivative under a holomorphic change of coordinates**: if
`c' ∘ τ = Dτ(·) c(·)` near `x`, `τ` is of class `C²` near `x` and `Dτ J = J' Dτ` there, then
`(L' + J' L' J') Dτ(x) = Dτ(x) (L + J L J)` for `L = Dc(x)`, `L' = Dc'(τ x)`. -/
theorem p1nco_twist_change {τ c c' : E2 → E2} {x x' : E2} {J J' T : E2 →L[ℝ] E2} {N : Set E2}
    (hN : IsOpen N) (hx : x ∈ N) (hτ : ContDiffOn ℝ 2 τ N)
    (hJ : ∀ x₁ ∈ N, ∀ v, fderiv ℝ τ x₁ (J v) = J' (fderiv ℝ τ x₁ v))
    (hJ' : ∀ w, J' (J' w) = -w) (hc : DifferentiableAt ℝ c x)
    (hc' : DifferentiableAt ℝ c' x')
    (hrel : ∀ x₁ ∈ N, c' (τ x₁) = fderiv ℝ τ x₁ (c x₁)) (hx' : τ x = x')
    (hT' : fderiv ℝ τ x = T) :
    (fderiv ℝ c' x' + J' ∘L fderiv ℝ c' x' ∘L J') ∘L T =
      T ∘L (fderiv ℝ c x + J ∘L fderiv ℝ c x ∘L J) := by
  subst hx' hT'
  have hτx : ContDiffAt ℝ 2 τ x := hτ.contDiffAt (hN.mem_nhds hx)
  have hτd : DifferentiableAt ℝ τ x := hτx.differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (fderiv ℝ τ) x :=
    (hτx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set G' : E2 →L[ℝ] E2 →L[ℝ] E2 := fderiv ℝ (fderiv ℝ τ) x with hG'
  set L := fderiv ℝ c x with hL
  set L' := fderiv ℝ c' (τ x) with hL'
  set T := fderiv ℝ τ x with hT
  -- the derivative of `x₁ ↦ Dτ(x₁) (c x₁)`
  have h1 : HasFDerivAt (fun x₁ => fderiv ℝ τ x₁ (c x₁)) (T.comp L + G'.flip (c x)) x :=
    hG.hasFDerivAt.clm_apply hc.hasFDerivAt
  have h2 : HasFDerivAt (c' ∘ τ) (L'.comp T) x := hc'.hasFDerivAt.comp x hτd.hasFDerivAt
  have hev : (c' ∘ τ) =ᶠ[𝓝 x] fun x₁ => fderiv ℝ τ x₁ (c x₁) := by
    filter_upwards [hN.mem_nhds hx] with x₁ hx₁ using hrel x₁ hx₁
  have hLT : L'.comp T = T.comp L + G'.flip (c x) :=
    (h2.congr_of_eventuallyEq hev.symm).unique h1
  have hLT' : ∀ h, L' (T h) = T (L h) + G' h (c x) := fun h =>
    congrArg (fun S : E2 →L[ℝ] E2 => S h) hLT
  -- the second derivative is symmetric and commutes with the structures
  have hsym : ∀ v w, G' v w = G' w v := fun v w =>
    (hτx.isSymmSndFDerivAt (by simp)) v w
  have hGJ : ∀ h v, G' h (J v) = J' (G' h v) := by
    intro h v
    have ha : HasFDerivAt (fun x₁ => fderiv ℝ τ x₁ (J v)) (G'.flip (J v)) x := by
      have := hG.hasFDerivAt.clm_apply (hasFDerivAt_const (J v) x)
      simpa using this
    have hb : HasFDerivAt (fun x₁ => J' (fderiv ℝ τ x₁ v)) (J'.comp (G'.flip v)) x := by
      have h3 : HasFDerivAt (fun x₁ => fderiv ℝ τ x₁ v) (G'.flip v) x := by
        have := hG.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
        simpa using this
      exact J'.hasFDerivAt.comp x h3
    have hev2 : (fun x₁ => fderiv ℝ τ x₁ (J v)) =ᶠ[𝓝 x] fun x₁ => J' (fderiv ℝ τ x₁ v) := by
      filter_upwards [hN.mem_nhds hx] with x₁ hx₁ using hJ x₁ hx₁ v
    have := (ha.congr_of_eventuallyEq hev2.symm).unique hb
    exact congrArg (fun S : E2 →L[ℝ] E2 => S h) this
  have hB : ∀ h, G' (J h) (c x) = J' (G' h (c x)) := fun h => by
    rw [hsym, hGJ, hsym]
  have hTJ : ∀ v, T (J v) = J' (T v) := hJ x hx
  ext1 h
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply]
  rw [← hTJ h, hLT', hLT', hB, map_add, map_add, hJ', ← hTJ]
  abel

/-! ## 2. The change of charts of `S²` -/

section Charts

variable (z z' : S2)

/-- The domain of the change of charts `ψ_{z'} ∘ ψ_z⁻¹`. -/
def p1ncoDom : Set E2 := (extChartAt 𝓘(ℝ, E2) z).symm ⁻¹' (extChartAt 𝓘(ℝ, E2) z').source

lemma isOpen_p1ncoDom : IsOpen (p1ncoDom z z') := by
  have hc : Continuous (extChartAt 𝓘(ℝ, E2) z).symm := by
    have h := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) z
    rw [S2_target] at h
    exact continuousOn_univ.1 h
  exact (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z').preimage hc

lemma mem_p1ncoDom {y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hy' : y ∈ (extChartAt 𝓘(ℝ, E2) z').source) :
    extChartAt 𝓘(ℝ, E2) z y ∈ p1ncoDom z z' := by
  change (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z y) ∈
    (extChartAt 𝓘(ℝ, E2) z').source
  rwa [(extChartAt 𝓘(ℝ, E2) z).left_inv hy]

lemma contDiffOn_p1nco_change :
    ContDiffOn ℝ 2 (extChartAt 𝓘(ℝ, E2) z' ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (p1ncoDom z z') := by
  have h := contDiffOn_ext_coord_change (I := 𝓘(ℝ, E2)) (n := 2) z' z
  refine h.mono ?_
  intro x hx
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact ⟨s2_mem_target z x, hx⟩

/-- **The derivative of the change of charts is `Γ_{z → z'}`.** -/
lemma p1nco_tcc_fderiv (x : E2) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E2) z' ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x =
      tangentCoordChange 𝓘(ℝ, E2) z z' ((extChartAt 𝓘(ℝ, E2) z).symm x) := by
  rw [tangentCoordChange_def, (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z x)]
  simp

/-- **`Γ_{z → z'}` intertwines the readings of `jStd` in the two charts.** -/
lemma p1nco_tcc_J {q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hq' : q ∈ (extChartAt 𝓘(ℝ, E2) z').source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) z z' q (s2J jStd z (extChartAt 𝓘(ℝ, E2) z q) w) =
      s2J jStd z' (extChartAt 𝓘(ℝ, E2) z' q) (tangentCoordChange 𝓘(ℝ, E2) z z' q w) := by
  set u := tangentCoordChange 𝓘(ℝ, E2) z q q w with hu
  have hw : tangentCoordChange 𝓘(ℝ, E2) q z q u = w := s2_tcc_inv' z q hq w
  have h1 := p1k_tcc_j hq u
  rw [hw] at h1
  rw [← h1, tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hq⟩, hq'⟩, p1k_tcc_j hq']
  congr 1
  rw [← hw, tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hq⟩, hq'⟩]

/-- **The readings of a vector field in two charts.** -/
lemma p1nco_s2C_change (ξ : Section E2 sphere3) {x : E2} (hx : x ∈ p1ncoDom z z') :
    s2C z' ξ (extChartAt 𝓘(ℝ, E2) z' ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      tangentCoordChange 𝓘(ℝ, E2) z z' ((extChartAt 𝓘(ℝ, E2) z).symm x) (s2C z ξ x) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x with hq
  have hqz : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  have hqz' : q ∈ (extChartAt 𝓘(ℝ, E2) z').source := hx
  simp only [s2C]
  rw [(extChartAt 𝓘(ℝ, E2) z').left_inv hqz', ← hq,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hqz⟩, hqz'⟩]

end Charts

/-! ## 3. The twisted derivative of a vector field -/

/-- `L + J̃ L J̃`, with `L` the derivative at `ψ_z(y)` of the reading of `ξ` in the chart `ψ_z`
and `J̃` the reading of `jStd`: twice the anti-linear part of `L`. -/
def p1ncoTwS (ξ : Section E2 sphere3) (z y : S2) : E2 →L[ℝ] E2 :=
  fderiv ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) +
    s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) ∘L fderiv ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) ∘L
      s2J jStd z (extChartAt 𝓘(ℝ, E2) z y)

section Change

variable (ξ : Section E2 sphere3) {z z' y : S2}

/-- **The reading in `ψ_{z'}` is differentiable where the reading in `ψ_z` is.** -/
theorem p1nco_differentiableAt_change (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hy' : y ∈ (extChartAt 𝓘(ℝ, E2) z').source)
    (hc : DifferentiableAt ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y)) :
    DifferentiableAt ℝ (s2C z' ξ) (extChartAt 𝓘(ℝ, E2) z' y) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z with hψ
  set ψ' := extChartAt 𝓘(ℝ, E2) z' with hψ'
  set τ : E2 → E2 := ψ' ∘ ψ.symm with hτ
  set κ : E2 → E2 := ψ ∘ ψ'.symm with hκ
  have hxN : ψ y ∈ p1ncoDom z z' := mem_p1ncoDom z z' hy hy'
  have hx'N : ψ' y ∈ p1ncoDom z' z := mem_p1ncoDom z' z hy' hy
  have hκx : κ (ψ' y) = ψ y := by
    change ψ (ψ'.symm (ψ' y)) = ψ y
    rw [ψ'.left_inv hy']
  have hτd : ContDiffAt ℝ 2 τ (ψ y) :=
    (contDiffOn_p1nco_change z z').contDiffAt ((isOpen_p1ncoDom z z').mem_nhds hxN)
  have hκd : DifferentiableAt ℝ κ (ψ' y) :=
    ((contDiffOn_p1nco_change z' z).contDiffAt
      ((isOpen_p1ncoDom z' z).mem_nhds hx'N)).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (fderiv ℝ τ) (ψ y) :=
    (hτd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (fun x₁ => fderiv ℝ τ x₁ (s2C z ξ x₁)) (ψ y) :=
    (hG.hasFDerivAt.clm_apply hc.hasFDerivAt).differentiableAt
  have hev : s2C z' ξ =ᶠ[𝓝 (ψ' y)] (fun x₁ => fderiv ℝ τ x₁ (s2C z ξ x₁)) ∘ κ := by
    filter_upwards [(isOpen_p1ncoDom z' z).mem_nhds hx'N] with x' hx'
    have hq : ψ'.symm x' ∈ ψ.source := hx'
    have hκN : κ x' ∈ p1ncoDom z z' := by
      change ψ.symm (ψ (ψ'.symm x')) ∈ ψ'.source
      rw [ψ.left_inv hq]
      exact s2_symm_mem_source z' x'
    have h := p1nco_s2C_change z z' ξ hκN
    have e : ψ.symm (κ x') = ψ'.symm x' := ψ.left_inv hq
    rw [e, ψ'.right_inv (s2_mem_target z' x')] at h
    rw [Function.comp_apply, p1nco_tcc_fderiv, e]
    exact h
  exact ((hκx ▸ hg : DifferentiableAt ℝ (fun x₁ => fderiv ℝ τ x₁ (s2C z ξ x₁))
    (κ (ψ' y))).comp (ψ' y) hκd).congr_of_eventuallyEq hev

/-- **The Cauchy–Riemann operator of `TS²` in two charts**: at a point `y` of the domains of
`ψ_z` and `ψ_{z'}`, `p1ncoTwS ξ z' y ∘ Γ_{z → z'} = Γ_{z → z'} ∘ p1ncoTwS ξ z y`. -/
theorem p1ncoTwS_change (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hy' : y ∈ (extChartAt 𝓘(ℝ, E2) z').source) :
    p1ncoTwS ξ z' y ∘L tangentCoordChange 𝓘(ℝ, E2) z z' y =
      tangentCoordChange 𝓘(ℝ, E2) z z' y ∘L p1ncoTwS ξ z y := by
  by_cases hc : DifferentiableAt ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y)
  · have hc' := p1nco_differentiableAt_change ξ hy hy' hc
    unfold p1ncoTwS
    set ψ := extChartAt 𝓘(ℝ, E2) z with hψ
    set ψ' := extChartAt 𝓘(ℝ, E2) z' with hψ'
    set τ : E2 → E2 := ψ' ∘ ψ.symm with hτ
    have hxN : ψ y ∈ p1ncoDom z z' := mem_p1ncoDom z z' hy hy'
    have hτx : τ (ψ y) = ψ' y := by
      change ψ' (ψ.symm (ψ y)) = ψ' y
      rw [ψ.left_inv hy]
    obtain ⟨b, -, hb⟩ := S2DegLin.s2J_rot_const z
    obtain ⟨b', -, hb'⟩ := S2DegLin.s2J_rot_const z'
    have hT : fderiv ℝ τ (ψ y) = tangentCoordChange 𝓘(ℝ, E2) z z' y := by
      rw [p1nco_tcc_fderiv, ψ.left_inv hy]
    have key := p1nco_twist_change (τ := τ) (c := s2C z ξ) (c' := s2C z' ξ) (x := ψ y)
      (J := s2J jStd z (ψ y)) (J' := s2J jStd z' (ψ' y)) (isOpen_p1ncoDom z z') hxN
      (contDiffOn_p1nco_change z z') ?_ ?_ hc hc' ?_ hτx hT
    · exact key
    · intro x₁ hx₁ v
      have hq : ψ.symm x₁ ∈ ψ.source := s2_symm_mem_source z x₁
      have h := p1nco_tcc_J z z' hq hx₁ v
      rw [p1nco_tcc_fderiv]
      rw [hb, hb'] at h ⊢
      exact h
    · intro w
      exact p1nck_s2J_sq z' _ w
    · intro x₁ hx₁
      rw [p1nco_tcc_fderiv]
      exact p1nco_s2C_change z z' ξ hx₁
  · have hc' : ¬ DifferentiableAt ℝ (s2C z' ξ) (extChartAt 𝓘(ℝ, E2) z' y) := fun h =>
      hc (p1nco_differentiableAt_change ξ hy' hy h)
    simp only [p1ncoTwS, fderiv_zero_of_not_differentiableAt hc,
      fderiv_zero_of_not_differentiableAt hc']
    simp

end Change

/-! ## 4. The derivative of a function read in a chart -/

/-- **The derivative of a function which reads `g` in the chart `ψ_z` near `y`**:
`df(y) = Dg(ψ_z(y)) ∘ Γ_{y → z}`. -/
theorem p1nco_mfderiv_chart {f : S2 → E2} {g : E2 → E2} {z y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hev : f =ᶠ[𝓝 y] g ∘ extChartAt 𝓘(ℝ, E2) z) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y =
      (fderiv ℝ g (extChartAt 𝓘(ℝ, E2) z y)).comp (tangentCoordChange 𝓘(ℝ, E2) y z y) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  have hψ := s2_mdifferentiableAt_chart z y hy
  have hsx : ψ.symm (ψ y) = y := ψ.left_inv hy
  have hsymm := s2_mdifferentiableAt_symm z (ψ y)
  by_cases hg : DifferentiableAt ℝ g (ψ y)
  · have hg' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (ψ y) := hg.mdifferentiableAt
    rw [hev.mfderiv_eq, mfderiv_comp y hg' hψ, mfderiv_eq_fderiv, s2_mfderiv_chart z y hy]
    rfl
  · have hf : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y := by
      intro hf
      have hev' : g =ᶠ[𝓝 (ψ y)] f ∘ ψ.symm := by
        have h1 : ∀ᶠ x' in 𝓝 (ψ y), f (ψ.symm x') = (g ∘ ψ) (ψ.symm x') :=
          hsymm.continuousAt.tendsto.eventually (by rw [hsx]; exact hev)
        filter_upwards [h1] with x' hx'
        rw [Function.comp_apply, hx', Function.comp_apply, ψ.right_inv (s2_mem_target z x')]
      have hf' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (ψ.symm (ψ y)) := by rw [hsx]; exact hf
      have hgm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (ψ y) :=
        (hf'.comp (ψ y) hsymm).congr_of_eventuallyEq hev'
      exact hg (mdifferentiableAt_iff_differentiableAt.1 hgm)
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, fderiv_zero_of_not_differentiableAt hg]
    exact (ContinuousLinearMap.zero_comp _).symm

end GWMemoir
