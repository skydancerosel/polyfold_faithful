import SFT.Building.LimitIso
import SFT.Building.BuildingLimitsGlue

/-!
# The angles of glued buildings converge

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.2 and Lecture 10.1; HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Appendix 5.2.

The angle at an interface pair of a building `S` is given by a number `ϑ`: it is the class of the `(v, w)` with `dz(v) dz'(w) ∈ ℝ_{>0} e^{-2πiϑ}`. If the pair is glued, then the parameter of
the neck is a positive multiple of `e^{-2πiϑ}`. So for data `x_n → x₀` the angles of the glued buildings converge, also if an interface of the limit is glued for all `n`.

* `gluePar_dir`: the direction of the parameter of a glued pair. `glueBuilding_angle`: the angle at a pair which is not glued.
* **`GlueSeq.angleLim`**: the angles of the glued buildings of `x_n` converge to the ones of `x₀`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist IsCutoff expProfile)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Coordinates of the glued surface at an unglued nodal point -/

section Unglued

open GWMemoir.General.SmallDiskStructure

variable {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {a : PlumbingPar X} {k : AlmostComplexStructure E2 X.S} {hk : 𝒟.AgreesOn k}

/-- A coordinate of the glued surface which is `2 z_y` near `y`, in first order. -/
theorem areaMD_dproj {ψ : OpenPartialHomeomorph (𝒟.Glued a) ℂ} (hψ : P1soHolChart (𝒟.glueC a k hk) ψ) {y : General.nodalPts X} (h0 : a.at' y = 0)
    (hm : 𝒟.proj a y.1 ∈ ψ.source) (he : ∀ᶠ p in 𝓝 y.1, ψ (𝒟.proj a p) = 2 * 𝒟.chart y p) (v : E2) :
    (𝒟.glueC a k hk).areaMD ψ (𝒟.proj a y.1) ((𝒟.plumb a).dproj y.1 v) = 2 * X.areaMD (𝒟.chart y) y.1 v := by
  have hy : y.1 ∈ 𝒟.dom a := (nodal_mem_dom_iff y).2 h0
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.proj a) y.1 := GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb a) hy
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (𝒟.proj a y.1) := (hψ.smooth _ hm).mdifferentiableAt (by simp)
  have h3 := h2.hasMFDerivAt.comp y.1 h1.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟.chart y) y.1 (X.areaMD (𝒟.chart y) y.1) := (((𝒟.hol y).smooth _ (𝒟.mem y)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.mul ℝ ℂ (2 : ℂ))).hasMFDerivAt.comp y.1 h4
  have h6 := hasMFDerivAt_unique h3 (h5.congr_of_eventuallyEq he)
  exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) h6

theorem halfChart_near {y : General.nodalPts X} (h0 : a.at' y = 0) : ∀ᶠ p in 𝓝 y.1, 𝒟.halfChart a y (𝒟.proj a p) = 2 * 𝒟.chart y p := by
  filter_upwards [(𝒟.isOpen_disk y 1).mem_nhds (𝒟.self_mem_disk y one_pos)] with p hp
  rw [halfChart_apply, annulusChart_proj (disk_subset_dom h0 hp) hp]

theorem halfChart_mem {y : General.nodalPts X} (h0 : a.at' y = 0) : 𝒟.proj a y.1 ∈ (𝒟.halfChart a y).source := by
  have h1 : (0 : ℂ) ∈ (𝒟.halfChart a y).target := (mem_halfChart_target y 0).2 ⟨by simp, Or.inl (by rw [h0, mul_zero])⟩
  have h2 := (𝒟.halfChart a y).map_target h1
  rwa [halfChart_symm, zero_div, pt_zero] at h2

theorem halfDiscs_near (ξ : General.nodalPts (𝒟.glueC a k hk)) : ∀ᶠ p in 𝓝 (unglued hk ξ).1, (halfDiscs hk).chart ξ (𝒟.proj a p) = 2 * 𝒟.chart (unglued hk ξ) p := by
  filter_upwards [(𝒟.isOpen_disk (unglued hk ξ) (1 / 2)).mem_nhds (𝒟.self_mem_disk _ (by norm_num))] with p hp
  have h1 := halfDiscs_pt hk ξ (2 * 𝒟.chart (unglued hk ξ) p)
  rw [mul_div_cancel_left₀ _ two_ne_zero, pt_chart hp.1] at h1
  rw [← h1]
  refine chart_pt (𝒟 := halfDiscs hk) (x := ξ) ?_
  rw [norm_mul]; have := hp.2; norm_num at this ⊢; linarith

end Unglued

/-- Positive multiples of `e`, up to the factor `4`. -/
theorem dir_iff {q p : ℂ} (hq : q = 4 * p) (e : ℂ) : (∃ r : ℝ, 0 < r ∧ q = r * e) ↔ ∃ r : ℝ, 0 < r ∧ p = r * e := by
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r / 4, by linarith, ?_⟩
    rw [hq] at h
    push_cast
    linear_combination h / 4
  · rintro ⟨r, hr, h⟩
    refine ⟨4 * r, by linarith, ?_⟩
    rw [hq, h]; push_cast; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}

/-! ## 2. The angles of a glued building -/

open GWMemoir.General.SmallDiskStructure (unglued unglued_at proj_unglued)

/-- The direction `e^{-2πiϑ}` of the angle at the pair of `y`. -/
def ifaceDir (x : (GSp δ hB N) 0) (c : I) (y : General.nodalPts (Y c)) : ℂ :=
  open Classical in if h : B.IsIface (inc Y c y.1) (inc Y c (partner y).1) then Complex.exp (-2 * Real.pi * ((ZSp.par x.2.2).1 ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩).2.2.2 * Complex.I) else 1

theorem norm_ifaceDir (x : (GSp δ hB N) 0) (c : I) (y : General.nodalPts (Y c)) : ‖ifaceDir x c y‖ = 1 := by
  rw [ifaceDir]
  split_ifs with h
  · rw [Complex.norm_exp]; simp
  · exact norm_one

/-- **The direction of the parameter of a neck** at an interface is the angle. -/
theorem gluePar_dir {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {c : I} {y : General.nodalPts (Y c)} (h : B.IsIface (inc Y c y.1) (inc Y c (partner y).1)) :
    (gluePar x c).at' y = ‖(gluePar x c).at' y‖ * ifaceDir x c y := by
  have h1 : (gluePar x c).at' y = gluingConst (parGl (perOf B (inc Y c y.1)) (x.1 (ifaceIdx hB ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩), ifPar hB ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩ x.2.2)) :=
    (gluePar_at hx c y).trans (congrArg gluingConst (glPar_iface x ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩))
  set q := parGl (perOf B (inc Y c y.1)) (x.1 (ifaceIdx hB ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩), ifPar hB ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩ x.2.2) with hq
  by_cases h0 : q = 0
  · rw [h1, h0, gluingConst_zero, norm_zero, Complex.ofReal_zero, zero_mul]
  set r := x.1 (ifaceIdx hB ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩) with hr
  have hd := lengthDomain_of_mem hx (⟨(inc Y c y.1, inc Y c (partner y).1), h⟩ : IfacePair B)
  have hr0 : r ≠ 0 := fun h' => h0 (by rw [hq, h']; exact orbitGluing_zero _ _ _)
  obtain ⟨m, hm⟩ := glTwist_orbitGluing ((hx.2 _).lt_of_ne' hr0) (lengthDomain_subset_rhoDomain (perOf_pos _) hd) (ifPar hB ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩ x.2.2).2.2.2
  have hm' : glTwist q = ((ZSp.par x.2.2).1 ⟨(inc Y c y.1, inc Y c (partner y).1), h⟩).2.2.2 + m := hm
  rw [h1, gluingConst_eq h0, norm_expPolar', ifaceDir, dif_pos h, hm', expPolar, Complex.ofReal_exp, ← Complex.exp_add]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
  push_cast
  ring

theorem areaMD_piece {c : I} (φ : OpenPartialHomeomorph (Y c).S ℂ) (p : (Y c).S) (v : E2) : (NodedSurface.sigma Y).dφ (sigmaChart c φ) (inc Y c p) v = (Y c).areaMD φ p v :=
  congrArg (fun T : E2 →L[ℝ] ℂ => T v) (mfderiv_piece c (fun p => sigmaChart_apply c φ p) p)

/-- **The angle of a glued building** at a pair which is not glued, in coordinates which are twice the ones of `S`. -/
theorem glueBuilding_angle {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {x : (GSp δ hB N) 0} {c : I}
    {y : General.nodalPts (Y c)} (h : B.IsIface (inc Y c y.1) (inc Y c (partner y).1)) (h0 : (gluePar x c).at' y = 0) {ψ ψ' : OpenPartialHomeomorph ((𝔅.𝒟 c).Glued (gluePar x c)) ℂ}
    (hψ : P1soHolChart ((𝔅.𝒟 c).glueC (gluePar x c) (k c) (hk c)) ψ) (hψ' : P1soHolChart ((𝔅.𝒟 c).glueC (gluePar x c) (k c) (hk c)) ψ')
    (hm : (𝔅.𝒟 c).proj (gluePar x c) y.1 ∈ ψ.source) (hm' : (𝔅.𝒟 c).proj (gluePar x c) (partner y).1 ∈ ψ'.source)
    (he : ∀ᶠ p in 𝓝 y.1, ψ ((𝔅.𝒟 c).proj (gluePar x c) p) = 2 * (𝔅.𝒟 c).chart y p)
    (he' : ∀ᶠ p in 𝓝 (partner y).1, ψ' ((𝔅.𝒟 c).proj (gluePar x c) p) = 2 * (𝔅.𝒟 c).chart (partner y) p) (w : E2 × E2) :
    w ∈ (glueBuilding β 𝔅 L hk x).angle (inc (fun c => (𝔅.𝒟 c).glueC (gluePar x c) (k c) (hk c)) c ((𝔅.𝒟 c).proj (gluePar x c) y.1))
        (inc (fun c => (𝔅.𝒟 c).glueC (gluePar x c) (k c) (hk c)) c ((𝔅.𝒟 c).proj (gluePar x c) (partner y).1)) ↔
      ∃ r : ℝ, 0 < r ∧ dProd (X := (𝔅.𝒟 c).glueC (gluePar x c) (k c) (hk c)) ψ ψ' ((𝔅.𝒟 c).proj (gluePar x c) y.1) ((𝔅.𝒟 c).proj (gluePar x c) (partner y).1) w = r * ifaceDir x c y := by
  have h0' : (gluePar x c).at' (partner y) = 0 := by rw [(gluePar x c).at_partner, h0]
  have hd : inc Y c y.1 ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := (SmallDiskStructure.nodal_mem_dom_iff y).2 h0
  have hd' : inc Y c (partner y).1 ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := (SmallDiskStructure.nodal_mem_dom_iff (partner y)).2 h0'
  have h0m : (gluePar x).at' (inc Y c y.1) = 0 := (MultiPar.at_mk (gluePar x) y).trans h0
  have hc : inc Y c y.1 ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) ∧ inc Y c (partner y).1 ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) := BuildingData.mem_core_of_nodes h.1 h0m
  have hf : ∀ z : General.nodalPts (Y c), inc Y c z.1 ∉ B.neg ∪ B.pos := fun z hz =>
    Set.disjoint_left.1 hB.free_nodal (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 z.2)
  -- the pairs `w = (D v, D v')`
  have key : ∀ w₀ : E2 × E2, dProd (X := (𝔅.𝒟 c).glueC (gluePar x c) (k c) (hk c)) ψ ψ' ((𝔅.𝒟 c).proj (gluePar x c) y.1) ((𝔅.𝒟 c).proj (gluePar x c) (partner y).1)
      (Prod.map (MultiDisks.D 𝔅.𝒟 (gluePar x) hk (inc Y c y.1)) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk (inc Y c (partner y).1)) w₀) =
      4 * ((NodedSurface.sigma Y).dφ (𝔅.chart (inc Y c y.1)) (inc Y c y.1) w₀.1 * (NodedSurface.sigma Y).dφ (𝔅.chart (inc Y c (partner y).1)) (inc Y c (partner y).1) w₀.2) := fun w₀ => by
    have e1 := areaMD_dproj hψ h0 hm he w₀.1
    have e2 := areaMD_dproj hψ' h0' hm' he' w₀.2
    rw [← MultiDisks.D_mk (c := c) (p := y.1) hk hd] at e1
    rw [← MultiDisks.D_mk (c := c) (p := (partner y).1) hk hd'] at e2
    refine (congrArg₂ (· * ·) e1 e2).trans ?_
    rw [show 𝔅.chart (inc Y c y.1) = _ from chart_nodal' y (hf y), show 𝔅.chart (inc Y c (partner y).1) = _ from chart_nodal' (partner y) (hf _), areaMD_piece, areaMD_piece]
    ring
  have hang : ∀ w₀ : E2 × E2, w₀ ∈ (withAngles δ B 𝔅 hB x.2.2).angle (inc Y c y.1) (inc Y c (partner y).1) ↔ ∃ r : ℝ, 0 < r ∧
      (NodedSurface.sigma Y).dφ (𝔅.chart (inc Y c y.1)) (inc Y c y.1) w₀.1 * (NodedSurface.sigma Y).dφ (𝔅.chart (inc Y c (partner y).1)) (inc Y c (partner y).1) w₀.2 =
        r * ifaceDir x c y := fun w₀ => by
    refine (mem_angleOf δ).trans ⟨fun ⟨_, h1⟩ => ?_, fun h1 => ⟨h, ?_⟩⟩
    · rw [ifaceDir, dif_pos h]; exact h1
    · rw [ifaceDir, dif_pos h] at h1; exact h1
  constructor
  · rintro ⟨z, z', hz, hz0, e1, e2, w₀, hw₀, rfl⟩
    obtain ⟨c1, c2⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) (a := gluePar x) hz.1 hz0
    obtain rfl : z = inc Y c y.1 := MultiDisks.injOn_core hk c1 hc.1 e1
    obtain rfl : z' = inc Y c (partner y).1 := MultiDisks.injOn_core hk c2 hc.2 e2
    exact (dir_iff (key w₀) _).2 ((hang w₀).1 hw₀)
  · intro hw
    obtain ⟨v, hv⟩ := (MultiDisks.D_bijective hk hd).2 w.1
    obtain ⟨v', hv'⟩ := (MultiDisks.D_bijective hk hd').2 w.2
    obtain rfl : Prod.map (MultiDisks.D 𝔅.𝒟 (gluePar x) hk (inc Y c y.1)) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk (inc Y c (partner y).1)) (v, v') = w := Prod.ext hv hv'
    exact ⟨_, _, h, h0m, rfl, rfl, _, (hang _).2 ((dir_iff (key _) _).1 hw), rfl⟩

/-- An interface of the glued building comes from an interface of `S`. -/
theorem ifaceAt_unglued {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {c : I}
    {ξ : General.nodalPts ((𝔅.𝒟 c).glueC (gluePar x c) (k c) (hk c))}
    (h : IfaceAt (X := fun c => (𝔅.𝒟 c).glueC (gluePar x c) (k c) (hk c)) (glueBuilding β 𝔅 L hk x) c ξ) :
    B.IsIface (inc Y c (unglued (hk c) ξ).1) (inc Y c (partner (unglued (hk c) ξ)).1) := by
  obtain ⟨z, z', hz, hz0, e1, e2⟩ := ((isShape_withAngles 𝔅 x.2.2).glue_isIface hk (admissible_withAngles hx)).1 h
  obtain ⟨c1, c2⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) (a := gluePar x) hz.1 hz0
  have h0 := unglued_at (hk c) ξ
  have hc : inc Y c (unglued (hk c) ξ).1 ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) :=
    MultiDisks.disc_subset_core (𝒟 := 𝔅.𝒟) h0 ⟨_, SmallDiskStructure.self_mem_cdisk _ zero_le_one, rfl⟩
  have hc' : inc Y c (partner (unglued (hk c) ξ)).1 ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) :=
    MultiDisks.disc_subset_core (𝒟 := 𝔅.𝒟) (by rw [(gluePar x c).at_partner]; exact h0) ⟨_, SmallDiskStructure.self_mem_cdisk _ zero_le_one, rfl⟩
  obtain rfl : z = _ := MultiDisks.injOn_core hk c1 hc (e1.trans (congrArg (Sigma.mk c) (proj_unglued (hk c) ξ).symm))
  obtain rfl : z' = _ := MultiDisks.injOn_core hk c2 hc' (e2.trans (congrArg (Sigma.mk c) (by rw [← unglued_partner]; exact (proj_unglued (hk c) (partner ξ)).symm)))
  exact hz

/-! ## 3. The convergence of the angles -/

variable {ι : Type} {𝒰 : Ultrafilter ι} {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)}
  {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)} {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0}

/-- **The angles of glued buildings converge.** -/
def GlueSeq.angleLim (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (Φ : ∀ c, Degeneration 𝒰 (halfDiscs (c := gluePar x₀ c) (hk₀ c)) fun n => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c))
    (h1 : ∀ c ξ n, (Φ c).c ξ n = 4 * (gluePar (x n) c).at' (unglued (hk₀ c) ξ)) (h2 : ∀ c ξ n, (Φ c).W ξ n = (𝔅.𝒟 c).halfChart (gluePar (x n) c) (unglued (hk₀ c) ξ)) :
    AngleLim Φ (glueBuilding β 𝔅 L hk₀ x₀) fun n => glueBuilding β 𝔅 L (hkk n) (x n) where
  dir c ξ n := ifaceDir (x n) c (unglued (hk₀ c) ξ)
  dir₀ c ξ := ifaceDir x₀ c (unglued (hk₀ c) ξ)
  norm _ _ _ := norm_ifaceDir _ _ _
  tendsto c ξ hξ := by
    have h := ifaceAt_unglued S.mem₀ hξ
    simp only [ifaceDir, dif_pos h]
    have h3 : Continuous fun m : NPar B => Complex.exp (-2 * Real.pi * (m.1 ⟨(_, _), h⟩).2.2.2 * Complex.I) := by fun_prop
    exact (h3.tendsto _).comp S.tendsto.par
  c_eq c ξ hξ := Eventually.of_forall fun n => by
    have h := gluePar_dir (S.mem n) (ifaceAt_unglued S.mem₀ hξ)
    rw [h1, norm_mul]
    conv_lhs => rw [h]
    push_cast
    norm_num
    ring
  angle c ξ hξ w := by
    have h := ifaceAt_unglued S.mem₀ hξ
    have h0 := unglued_at (hk₀ c) ξ
    have hp : unglued (hk₀ c) (partner ξ) = partner (unglued (hk₀ c) ξ) := unglued_partner (hk₀ c) ξ
    have e1 := proj_unglued (hk₀ c) ξ
    have e2 := proj_unglued (hk₀ c) (partner ξ)
    have h3 := halfDiscs_near (partner ξ)
    rw [hp] at e2 h3
    have h4 := glueBuilding_angle (β := β) (L := L) (hk := hk₀) h h0 ((halfDiscs (hk₀ c)).hol ξ) ((halfDiscs (hk₀ c)).hol (partner ξ)) (e1 ▸ (halfDiscs (hk₀ c)).mem ξ)
      (e2 ▸ (halfDiscs (hk₀ c)).mem (partner ξ)) (halfDiscs_near ξ) h3 w
    rw [e1, e2] at h4
    exact h4
  angle_n c ξ hξ := by
    have h := ifaceAt_unglued S.mem₀ hξ
    have hp : unglued (hk₀ c) (partner ξ) = partner (unglued (hk₀ c) ξ) := unglued_partner (hk₀ c) ξ
    filter_upwards [(Φ c).W_hol ξ, (Φ c).W_hol (partner ξ)] with n a b hc w
    rw [h1] at hc
    have h0 : (gluePar (x n) c).at' (unglued (hk₀ c) ξ) = 0 := (mul_eq_zero.1 hc).resolve_left (by norm_num)
    have h0' : (gluePar (x n) c).at' (partner (unglued (hk₀ c) ξ)) = 0 := by rw [(gluePar (x n) c).at_partner]; exact h0
    rw [h2] at a b ⊢
    rw [h2, hp] at *
    rw [General.halfChart_symm, General.halfChart_symm, zero_div, pt_zero, pt_zero]
    exact glueBuilding_angle (β := β) (L := L) (hk := hkk n) h h0 a b (halfChart_mem h0) (halfChart_mem h0') (halfChart_near h0) (halfChart_near h0') w

end SFT
