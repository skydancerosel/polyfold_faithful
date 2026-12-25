import SFT.Building.TransitionIso
import SFT.Building.HeightNecks
import SFT.Building.LimitAnglesGlue

/-!
# The transition between two charts: the angles at the interfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 4 and 8; blueprint for the stable buildings, 4.2, 4.4 and 12.2.

* `areaMD_eq_mul`: the differential of a map of glued surfaces at an unglued node, in the coordinates of the discs, from the derivative of its inverse.
* **`IsNeckAngle`**: the angles which correspond under a map with a normal form at a node.
* `mul_angle_iff`: `ab ∈ ℝ_{>0} e^{-2πiϑ}` if and only if `a'b' ∈ ℝ_{>0} e^{-2πiϑ̃}`, for `a = e^α a'`, `b = e^β b'` and `ϑ̃ = ϑ + Im(α + β)/2π` modulo `ℤ`.
* **`angleOf_iff`**: the angles with the parameters `ϑ` and `ϑ̃` correspond at an unglued interface with the normal form `(A^x, A^y, U)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

section Node

variable {m n : ℕ} {X : NodalSurface m} {X' : NodalSurface n} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'} {c' : PlumbingPar X'} {c : PlumbingPar X}

/-- The derivative of `pt x` at `0`, applied to the derivative of the coordinate. -/
theorem hasMFDerivAt_pt_zero (𝒟 : SmallDiskStructure X) (x : nodalPts X) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.pt x) 0 ∧
    (∀ v : E2, (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.pt x) 0 (X.areaMD (𝒟.chart x) x.1 v)) = v) ∧
    ∀ t : ℂ, X.areaMD (𝒟.chart x) x.1 (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.pt x) 0 t) = t := by
  have h0 : (0 : ℂ) ∈ (𝒟.chart x).target := mem_target (by simp)
  have e : (𝒟.chart x).symm 0 = x.1 := General.SmallDiskStructure.pt_zero x
  refine ⟨(𝒟.hol x).mdiff_symm h0, fun v => ?_, fun t => ?_⟩
  · have h := (𝒟.hol x).Dsymm_D h0
    rw [e] at h; exact h v
  · have h := (𝒟.hol x).D_Dsymm h0
    rw [e] at h; exact h t

/-- **The differential at an unglued node.** Let `F`, `F'` be maps of the surfaces, `G` a map with `G(F(pt_x(κ z))) = F'(pt_{x'}(z))` near `0`, where `κ(0) = 0` and `κ` has the derivative `l`. If
`dG(dF(v)) = dF'(v')`, then `dz_x(v) = l dz_{x'}(v')`. -/
theorem areaMD_eq_mul {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [TopologicalSpace M'] [ChartedSpace E2 M'] {F : X.S → M} {F' : X'.S → M'} {G : M → M'} {x : nodalPts X} {x' : nodalPts X'}
    (hF : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x.1) (hF' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F' x'.1) (hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G (F x.1))
    {T T' R : E2 →L[ℝ] E2} (hT : T = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x.1) (hT' : T' = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F' x'.1) (hR : R = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G (F x.1))
    (hTi : Injective T) (hRi : Injective R) {κ : ℂ → ℂ} {l : ℂ} (h1 : HasDerivAt κ l 0) (hκ : κ 0 = 0) (h2 : ∀ᶠ z in 𝓝 0, G (F (𝒟.pt x (κ z))) = F' (𝒟'.pt x' z))
    {v v' : E2} (hv : R (T v) = T' v') : X.areaMD (𝒟.chart x) x.1 v = l * X'.areaMD (𝒟'.chart x') x'.1 v' := by
  have z1 : 𝒟.pt x 0 = x.1 := General.SmallDiskStructure.pt_zero x
  have z1' : 𝒟'.pt x' 0 = x'.1 := General.SmallDiskStructure.pt_zero x'
  obtain ⟨d1, d2, d3⟩ := hasMFDerivAt_pt_zero 𝒟 x
  obtain ⟨d1', d2', d3'⟩ := hasMFDerivAt_pt_zero 𝒟' x'
  have H0 := d1.hasMFDerivAt
  have H0' := d1'.hasMFDerivAt
  have HF : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (𝒟.pt x 0) T := by rw [z1, hT]; exact hF.hasMFDerivAt
  have HF' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F' (𝒟'.pt x' 0) T' := by rw [z1', hT']; exact hF'.hasMFDerivAt
  have HG : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G (F (𝒟.pt x 0)) R := by rw [z1, hR]; exact hG.hasMFDerivAt
  have Hκ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 ((ContinuousLinearMap.toSpanSingleton ℂ l).restrictScalars ℝ) := (h1.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have K1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => G (F (𝒟.pt x z))) (κ 0) (R.comp (T.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.pt x) 0))) := by
    rw [hκ]; exact HasMFDerivAt.comp (0 : ℂ) HG (HasMFDerivAt.comp (0 : ℂ) HF H0)
  have K2 := HasMFDerivAt.comp (0 : ℂ) K1 Hκ
  have K3 := HasMFDerivAt.comp (0 : ℂ) HF' H0'
  have K4 := hasMFDerivAt_unique (K2.congr_of_eventuallyEq (f₁ := F' ∘ 𝒟'.pt x') (h2.mono fun z hz => hz.symm)) K3
  set t := X'.areaMD (𝒟'.chart x') x'.1 v' with ht
  have K5 : R (T (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.pt x) 0 (t * l))) = T' (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟'.pt x') 0 t) := congrArg (fun A : ℂ →L[ℝ] E2 => A t) K4
  rw [d2' v'] at K5
  rw [hTi (hRi (hv.trans K5.symm)), d3, mul_comm]

/-- The normal form at an unglued node as functions `κ` of the coordinates of the discs, at the two points. -/
theorem IsNeckForm.exists_coord {ψ : 𝒟'.Glued c' → 𝒟.Glued c} {x' : nodalPts X'} {x : nodalPts X} {α β : ℂ} {V : ℂ × ℂ → ℂ} {ρ : ℝ} (h : IsNeckForm 𝒟' 𝒟 ψ x' x α β V ρ) (hρ : 0 < ρ)
    (h0 : c'.at' x' = 0) (hV : ContDiffAt ℝ ∞ V 0) (hV0 : V 0 = 0) :
    (∃ κ : ℂ → ℂ, HasDerivAt κ (Complex.exp α) 0 ∧ κ 0 = 0 ∧ ∀ᶠ z in 𝓝 0, ψ (𝒟'.proj c' (𝒟'.pt x' z)) = 𝒟.proj c (𝒟.pt x (κ z))) ∧
    ∃ κ : ℂ → ℂ, HasDerivAt κ (Complex.exp β) 0 ∧ κ 0 = 0 ∧ ∀ᶠ z in 𝓝 0, ψ (𝒟'.proj c' (𝒟'.pt (partner x') z)) = 𝒟.proj c (𝒟.pt (partner x) (κ z)) := by
  have dV : DifferentiableAt ℝ V ((0 : ℂ), (0 : ℂ)) := hV.differentiableAt (by simp)
  have b : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ρ := Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hρ) fun _ hz => mem_ball_zero_iff.1 hz
  constructor
  · refine ⟨fun z => z * Complex.exp (α + V (z, 0)), hasDerivAt_mul_exp (V := fun z => V (z, 0))
      (DifferentiableAt.comp (0 : ℂ) (g := V) (f := fun z : ℂ => (z, (0 : ℂ))) dV (by fun_prop)) hV0, zero_mul _, b.mono fun z hz => ?_⟩
    have := (h.left z hz fun h' => absurd h0 h').2.2.2
    rwa [h0, zero_div] at this
  · refine ⟨fun z => z * Complex.exp (β + -V (0, z)), hasDerivAt_mul_exp (V := fun z => -V (0, z))
      (DifferentiableAt.comp (0 : ℂ) (g := V) (f := fun z : ℂ => ((0 : ℂ), z)) dV (by fun_prop)).neg (neg_eq_zero.2 hV0), zero_mul _, b.mono fun z hz => ?_⟩
    have := (h.right z hz fun h' => absurd h0 h').2.2.2
    rwa [h0, zero_div, sub_eq_add_neg] at this

/-- **The angle `ϑ'` at `x'` corresponds to `ϑ` at `x`** under `ψ`: the map has a normal form `(α, β, V)` at the node and `ϑ' = ϑ + Im(α + β)/2π` modulo `ℤ`. -/
def IsNeckAngle (𝒟' : SmallDiskStructure X') (𝒟 : SmallDiskStructure X) {c' : PlumbingPar X'} {c : PlumbingPar X} (ψ : 𝒟'.Glued c' → 𝒟.Glued c) (x' : nodalPts X') (x : nodalPts X) (ϑ' ϑ : ℝ) : Prop :=
  ∃ (α β : ℂ) (V : ℂ × ℂ → ℂ) (ρ : ℝ) (j : ℤ), 0 < ρ ∧ ContDiffAt ℝ ∞ V 0 ∧ V 0 = 0 ∧ IsNeckForm 𝒟' 𝒟 ψ x' x α β V ρ ∧ ϑ' = ϑ - (polL α).2 - (polL β).2 + j

/-- The identity: the angles are equal. -/
theorem isNeckAngle_id (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) (x : nodalPts X) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : ∀ y : nodalPts X, (∀ z : ℂ, ‖z‖ < ρ → (c.at' y ≠ 0 → ‖c.at' y‖ / ρ < ‖z‖) → 𝒟.pt y z ∈ 𝒟.dom c))
    (ϑ : ℝ) : IsNeckAngle 𝒟 𝒟 (id : 𝒟.Glued c → 𝒟.Glued c) x x ϑ ϑ := by
  have hp : c.at' (partner x) = c.at' x := c.at_partner x
  refine ⟨0, 0, fun _ => 0, ρ, 0, hρ, contDiffAt_const, rfl, ⟨by simp, fun z hz hz' => ?_, fun z hz hz' => ?_⟩, by simp⟩
  · simp only [add_zero, Complex.exp_zero, mul_one]
    exact ⟨hd x z hz hz', hz.trans_le hρ1, hd x z hz hz', rfl⟩
  · simp only [sub_zero, Complex.exp_zero, mul_one]
    exact ⟨hd _ z hz (by rwa [hp]), hz.trans_le hρ1, hd _ z hz (by rwa [hp]), rfl⟩

/-- The change of the direction `e^{-2πiϑ}` under the multiplication by `e^{α + β}`. -/
theorem mul_angle_iff {α β a b a' b' : ℂ} (ha : a = Complex.exp α * a') (hb : b = Complex.exp β * b') {ϑ ϑ' : ℝ} {j : ℤ} (hϑ : ϑ' = ϑ - (polL α).2 - (polL β).2 + j) :
    (∃ r : ℝ, 0 < r ∧ a * b = r * Complex.exp (-2 * Real.pi * ϑ * Complex.I)) ↔ ∃ r : ℝ, 0 < r ∧ a' * b' = r * Complex.exp (-2 * Real.pi * ϑ' * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : Complex.exp (-2 * Real.pi * ϑ' * Complex.I) = Complex.exp (-2 * Real.pi * ϑ * Complex.I) * Complex.exp (-(((α + β).im : ℂ) * Complex.I)) := by
    have h2 : (-2 * Real.pi * ϑ' * Complex.I : ℂ) = (-2 * Real.pi * ϑ * Complex.I + -(((α + β).im : ℂ) * Complex.I)) + ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hϑ, polL_snd, polL_snd]
      push_cast [Complex.add_im]
      field_simp
      ring
    rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  have h3 : Complex.exp (α + β) = (Real.exp (α + β).re : ℂ) * Complex.exp (((α + β).im : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have h4 : Complex.exp (((α + β).im : ℂ) * Complex.I) * Complex.exp (-(((α + β).im : ℂ) * Complex.I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h5 : a * b = Complex.exp (α + β) * (a' * b') := by rw [ha, hb, Complex.exp_add]; ring
  have h6 : (Real.exp (α + β).re : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r / Real.exp (α + β).re, div_pos hr (Real.exp_pos _), ?_⟩
    refine mul_left_cancel₀ (Complex.exp_ne_zero (α + β)) (h5.symm.trans (h.trans ?_))
    rw [h1, h3, Complex.ofReal_div, div_eq_mul_inv]
    linear_combination (-((r : ℂ) * Complex.exp (-2 * Real.pi * ϑ * Complex.I)) * ((Real.exp (α + β).re : ℂ) * (Real.exp (α + β).re : ℂ)⁻¹)) * h4 -
      ((r : ℂ) * Complex.exp (-2 * Real.pi * ϑ * Complex.I)) * mul_inv_cancel₀ h6
  · rintro ⟨r, hr, h⟩
    refine ⟨r * Real.exp (α + β).re, mul_pos hr (Real.exp_pos _), ?_⟩
    rw [h5, h, h1, h3, Complex.ofReal_mul]
    linear_combination ((r : ℂ) * (Real.exp (α + β).re : ℂ) * Complex.exp (-2 * Real.pi * ϑ * Complex.I)) * h4

/-- The direction determines `ϑ` modulo `ℤ`. -/
theorem exists_int_of_dir {ϑ ϑ' r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : (r : ℂ) * Complex.exp (-2 * Real.pi * ϑ * Complex.I) = r' * Complex.exp (-2 * Real.pi * ϑ' * Complex.I)) : ∃ j : ℤ, ϑ = ϑ' + j := by
  have hn : ∀ t : ℝ, ‖Complex.exp (-2 * Real.pi * t * Complex.I)‖ = 1 := fun t => by
    rw [show (-2 * Real.pi * t * Complex.I : ℂ) = ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, hn, hn, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at h1
  subst h1
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (by exact_mod_cast hr.ne') h)
  refine ⟨-j, ?_⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h2 : ((ϑ : ℂ)) = ϑ' + ((-j : ℤ) : ℂ) := by
    refine mul_left_cancel₀ hpi ?_
    push_cast
    linear_combination -hj
  exact_mod_cast h2

end Node

section Glued

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ}
  {𝔅 : BuildingDisks B} {𝔅' : BuildingDisks B'} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}

/-- **The angles at an unglued interface correspond** if the parameter is `ϑ̃ = ϑ + Im(A^x + A^y)/2π` modulo `ℤ` and the differentials in the coordinates of the discs are `e^{A^x}`, `e^{A^y}`. -/
theorem angleOf_iff {v : (ZSp δ hB N) 0} {v' : (ZSp δ hB' N') 0} {c : I} {c' : I'} {x : nodalPts (Y c)} {y : nodalPts (Y' c')} (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩)
    (hI : B'.IsIface ⟨c', y.1⟩ ⟨c', (partner y).1⟩) {α β : ℂ} {j : ℤ}
    (hϑ : ((ZSp.par v').1 ⟨(_, _), hI⟩).2.2.2 = ((ZSp.par v).1 ⟨(_, _), hJ⟩).2.2.2 - (polL α).2 - (polL β).2 + j) {u u' w w' : E2}
    (h1 : (Y c).areaMD ((𝔅.𝒟 c).chart x) x.1 u = Complex.exp α * (Y' c').areaMD ((𝔅'.𝒟 c').chart y) y.1 w)
    (h2 : (Y c).areaMD ((𝔅.𝒟 c).chart (partner x)) (partner x).1 u' = Complex.exp β * (Y' c').areaMD ((𝔅'.𝒟 c').chart (partner y)) (partner y).1 w') :
    (u, u') ∈ angleOf δ 𝔅 hB v ⟨c, x.1⟩ ⟨c, (partner x).1⟩ ↔ (w, w') ∈ angleOf δ 𝔅' hB' v' ⟨c', y.1⟩ ⟨c', (partner y).1⟩ := by
  have hf : ∀ z : nodalPts (Y c), (⟨c, z.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun z hz =>
    Set.disjoint_left.1 hB.free_nodal (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 z.2)
  have hf' : ∀ z : nodalPts (Y' c'), (⟨c', z.1⟩ : (NodedSurface.sigma Y').S) ∉ B'.neg ∪ B'.pos := fun z hz =>
    Set.disjoint_left.1 hB'.free_nodal (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 z.2)
  have e : ∀ (z : nodalPts (Y c)) (u : E2), (NodedSurface.sigma Y).dφ (𝔅.chart ⟨c, z.1⟩) ⟨c, z.1⟩ u = (Y c).areaMD ((𝔅.𝒟 c).chart z) z.1 u := fun z u => by
    rw [chart_nodal' z (hf z)]; exact areaMD_piece _ _ _
  have e' : ∀ (z : nodalPts (Y' c')) (u : E2), (NodedSurface.sigma Y').dφ (𝔅'.chart ⟨c', z.1⟩) ⟨c', z.1⟩ u = (Y' c').areaMD ((𝔅'.𝒟 c').chart z) z.1 u := fun z u => by
    rw [chart_nodal' z (hf' z)]; exact areaMD_piece _ _ _
  have key := mul_angle_iff h1 h2 hϑ
  refine (mem_angleOf δ).trans (Iff.trans ?_ (mem_angleOf δ).symm)
  simp only [e, e']
  exact ⟨fun ⟨_, h⟩ => ⟨hI, key.1 h⟩, fun ⟨_, h⟩ => ⟨hJ, key.2 h⟩⟩

/-- Conversely, if corresponding vectors lie in the two angles, then `ϑ'` is `ϑ + Im(A^x + A^y)/2π` modulo `ℤ`. -/
theorem exists_int_of_angleOf {v : (ZSp δ hB N) 0} {v' : (ZSp δ hB' N') 0} {c : I} {c' : I'} {x : nodalPts (Y c)} {y : nodalPts (Y' c')} (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩)
    (hI : B'.IsIface ⟨c', y.1⟩ ⟨c', (partner y).1⟩) {a b : ℂ} {ϑ : ℝ} {j : ℤ} (hϑ : ϑ = ((ZSp.par v).1 ⟨(_, _), hJ⟩).2.2.2 - (polL a).2 - (polL b).2 + j) {u u' w w' : E2}
    (h1 : (Y c).areaMD ((𝔅.𝒟 c).chart x) x.1 u = Complex.exp a * (Y' c').areaMD ((𝔅'.𝒟 c').chart y) y.1 w)
    (h2 : (Y c).areaMD ((𝔅.𝒟 c).chart (partner x)) (partner x).1 u' = Complex.exp b * (Y' c').areaMD ((𝔅'.𝒟 c').chart (partner y)) (partner y).1 w')
    (hu : (u, u') ∈ angleOf δ 𝔅 hB v ⟨c, x.1⟩ ⟨c, (partner x).1⟩) (hw : (w, w') ∈ angleOf δ 𝔅' hB' v' ⟨c', y.1⟩ ⟨c', (partner y).1⟩) :
    ∃ i : ℤ, ((ZSp.par v').1 ⟨(_, _), hI⟩).2.2.2 = ϑ + i := by
  have hf : ∀ z : nodalPts (Y c), (⟨c, z.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun z hz =>
    Set.disjoint_left.1 hB.free_nodal (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 z.2)
  have hf' : ∀ z : nodalPts (Y' c'), (⟨c', z.1⟩ : (NodedSurface.sigma Y').S) ∉ B'.neg ∪ B'.pos := fun z hz =>
    Set.disjoint_left.1 hB'.free_nodal (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 z.2)
  have e : ∀ (z : nodalPts (Y c)) (u : E2), (NodedSurface.sigma Y).dφ (𝔅.chart ⟨c, z.1⟩) ⟨c, z.1⟩ u = (Y c).areaMD ((𝔅.𝒟 c).chart z) z.1 u := fun z u => by
    rw [chart_nodal' z (hf z)]; exact areaMD_piece _ _ _
  have e' : ∀ (z : nodalPts (Y' c')) (u : E2), (NodedSurface.sigma Y').dφ (𝔅'.chart ⟨c', z.1⟩) ⟨c', z.1⟩ u = (Y' c').areaMD ((𝔅'.𝒟 c').chart z) z.1 u := fun z u => by
    rw [chart_nodal' z (hf' z)]; exact areaMD_piece _ _ _
  obtain ⟨_, k1⟩ := (mem_angleOf δ).1 hu
  obtain ⟨_, r, hr, k2⟩ := (mem_angleOf δ).1 hw
  simp only [e, e'] at k1 k2
  obtain ⟨r', hr', k3⟩ := (mul_angle_iff h1 h2 hϑ).1 k1
  exact exists_int_of_dir hr hr' (k2.symm.trans k3)

end Glued

/-! ## The angles for the parameters near `p₀` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] {M : MovedPoints D K' hP} {lam' : Fin (B'.top + 1) → ℝ}

/-- **The new parameters `ϑ̃` at an interface pair are the angles which correspond to `ϑ`**, for the data of `Heights.exists_neckPar` and all `p` near `p₀`. -/
theorem eventually_isNeckAngle {c : I} {y : nodalPts (Y' (D.e c))} {x : nodalPts (Y c)} {z : IfacePair B} {j : Fin B'.top} {W₀ : Set ((𝓕.PSp N hB) 0)}
    {d : TransData (ifaceOrb δ L hB z) (𝓕.PSp N hB) (D.WSp c)} (hd : d.toInterfaceData = M.ifaceData lam' c z j) (hs : d.SmoothAt W₀ p₀) {O : Set ((𝓕.PSp N hB) 0)} (hO : IsOpen O) (hp₀ : p₀ ∈ O) {ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ p ∈ O, IsNeckForm (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (d.Ax (d.θ p)) (d.Ay (d.θ p)) (fun q => d.U (d.θ p, q)) ρ) :
    ∀ᶠ p in 𝓝 p₀, IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (d.P' p).2.2.2 (ifPar hB z p.1.2.2).2.2.2 := by
  have hθ : ∀ p, d.θ p = M.theta p c := fun p => congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB z) (𝓕.PSp N hB) (D.WSp c) => d₀.θ p) hd
  have hP : ∀ p, d.P p = ifPar hB z p.1.2.2 := fun p => congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB z) (𝓕.PSp N hB) (D.WSp c) => d₀.P p) hd
  have c1 : Tendsto d.θ (𝓝 p₀) (𝓝 (d.θ p₀)) := by
    have : d.θ = fun p => M.theta p c := funext hθ
    rw [this]; exact M.continuousAt_theta M.mem_U c
  have c2 : Tendsto (fun p => (d.θ p, (0 : ℂ × ℂ))) (𝓝 p₀) (𝓝 (d.θ p₀, 0)) := c1.prodMk_nhds tendsto_const_nhds
  filter_upwards [hO.mem_nhds hp₀, c2.eventually hs.U, c1.eventually hs.U_zero] with p h1 h2 h3
  refine ⟨_, _, _, ρ, 0, hρ, ?_, h3, h p h1, ?_⟩
  · exact ContDiffAt.comp (0 : ℂ × ℂ) (g := d.U) (f := fun q => (d.θ p, q)) h2 (contDiffAt_const.prodMk contDiffAt_id)
  · rw [Int.cast_zero, add_zero, ← hP]; rfl

end MovedPoints

end BuildingFamily

end SFT
