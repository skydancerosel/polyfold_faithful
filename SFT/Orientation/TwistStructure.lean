import SFT.Orientation.PunctureTwist
import SFT.Building.FormTransport
import SFT.Building.CylRegularRepIso
import SFT.Building.MapAsymptotic

/-!
# The complex structures carried back by the rotations at the punctures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.2 and §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13 and §18.3.

`ρ_ϑ` are the rotations of the surface near the punctures, `κ` complex structures which are equal to `j` near the punctures and nodal points.

* `TwistDisks.rotJ κ ϑ = ρ_ϑ^* κ`; `TwistDisks.smoothJ_rotJ`: it is smooth in the parameters of `κ` and in `ϑ`; **`TwistDisks.exists_rotJ_eq`**: it is `j` on one neighbourhood of the points with weights, for all `ϑ` and all `κ` which are `j` on a fixed neighbourhood.
* `TwistDisks.rotIso`: `ρ_ϑ : (S, ρ_ϑ^* κ) → (S, κ)` is an isomorphism, which respects the punctures and the weights (`compatOn_rotIso`).
* **`eventually_injective_shiftJ`**: for a smooth family `κ_p` with `κ_{p₀} = j` the maps `½ (1 - j κ_p)` are injective at all points of the surface, for `p` near `p₀`.
* `EndSystem.IsSmoothCylMap.withJ`: the maps asymptotic to cylinders are the same for `j` and `κ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Orientation

open NodedSurface

variable {X : NodedSurface} {W : EndSystem X}

namespace TwistDisks

variable (T : TwistDisks W) [Fintype W.Γ]

/-- **`ρ_ϑ^* κ`.** -/
def rotJ (κ : AlmostComplexStructure E2 X.S) (ϑ : W.Γ → ℝ) : AlmostComplexStructure E2 X.S := pushJ (T.ρD ϑ).symm κ

theorem intertwines_rotJ (κ : AlmostComplexStructure E2 X.S) (ϑ : W.Γ → ℝ) (y : X.S) : Intertwines (T.rotJ κ ϑ) κ (T.ρ ϑ) y := intertwines_pull (T.ρD ϑ) κ y

/-- **The structures `ρ_ϑ^* κ_p` are smooth in `(p, ϑ)`.** -/
theorem smoothJ_rotJ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {κ : P → AlmostComplexStructure E2 X.S} {p₀ : P} (h : SmoothJ κ p₀) (ϑ₀ : W.Γ → ℝ) : SmoothJ (fun w : P × (W.Γ → ℝ) => T.rotJ (κ w.1) w.2) (p₀, ϑ₀) := by
  have h1 : SmoothJ (fun w : P × (W.Γ → ℝ) => κ w.1) (p₀, ϑ₀) := smoothJ_of_intertwines (κ := fun w : P × (W.Γ → ℝ) => κ w.1) (K := fun w : P × (W.Γ → ℝ) => κ w.1) (fun x₀ =>
      ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun z : P × X.S => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id ((κ z.1).J) x₀ z.2) (f := fun z : (P × (W.Γ → ℝ)) × X.S => (z.1.1, z.2)) ((p₀, ϑ₀), x₀) (h x₀)
        ((ContMDiffAt.comp (I' := 𝓘(ℝ, P × (W.Γ → ℝ))) (g := Prod.fst) ((p₀, ϑ₀), x₀) contDiff_fst.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd))
    fun y₀ => ⟨fun z => z.2, contMDiffAt_snd, ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id y₀, injective_id⟩, Eventually.of_forall fun z => ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id z.2, fun _ => rfl⟩⟩
  refine smoothJ_of_intertwines h1 fun y₀ => ⟨fun z => T.ρ z.1.2 z.2, ?_, immersive_diffeo (T.ρD ϑ₀), Eventually.of_forall fun z => T.intertwines_rotJ _ _ _⟩
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, W.Γ → ℝ).prod 𝓘(ℝ, E2)) (g := fun q : (W.Γ → ℝ) × X.S => T.ρ q.1 q.2) (f := fun z : (P × (W.Γ → ℝ)) × X.S => (z.1.2, z.2)) ((p₀, ϑ₀), y₀) (contMDiff_ρ _)
    ((ContMDiffAt.comp (I' := 𝓘(ℝ, P × (W.Γ → ℝ))) (g := Prod.snd) ((p₀, ϑ₀), y₀) contDiff_snd.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd)

theorem rotJ_zero (κ : AlmostComplexStructure E2 X.S) (y : X.S) : (T.rotJ κ 0).J y = κ.J y := by
  have h : Intertwines κ κ (T.ρ 0) y := by
    have e : T.ρ 0 = id := funext ρ_zero
    rw [e]; exact ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id y, fun _ => rfl⟩
  exact (T.intertwines_rotJ κ 0 y).unique h (immersive_diffeo (T.ρD 0))

/-- On the disc of radius `1/2` the map is a rotation, so it is holomorphic for `j`. -/
theorem intertwines_disc (ϑ : W.Γ → ℝ) {x : W.Γ} {y : X.S} (hy : y ∈ T.D x) (hr : ‖T.φ x y‖ < 1 / 2) : Intertwines X.j X.j (T.ρ ϑ) y := by
  let c : ℂ := Complex.exp ((-2 * Real.pi * ϑ x : ℝ) * Complex.I)
  have hol := (T.disk x).hol
  have hs := (T.mem_D.1 hy).1
  have hn : T.ρ ϑ =ᶠ[𝓝 y] fun z => (T.φ x).symm (c * T.φ x z) := by
    filter_upwards [(T.isOpen_D x).mem_nhds hy, ((T.φ x).continuousAt hs).eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hr)] with z hz hz'
    rw [ρ_disc ϑ hz, discTwist, twistCutoff_one (le_of_lt hz'), mul_one]
  have hy' : T.ρ ϑ y ∈ (T.φ x).source := (T.mem_D.1 (ρ_mem_D ϑ hy)).1
  have e0 : T.φ x (T.ρ ϑ y) = c * T.φ x y := by rw [φ_ρ ϑ hy, discTwist, twistCutoff_one hr.le, mul_one]
  have d1 := hol.hasMFDerivAt hs
  have d2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => c * z) (T.φ x y) (ContinuousLinearMap.mul ℝ ℂ c) := (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.hasMFDerivAt
  have d3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (T.φ x).symm (c * T.φ x y) (X.vec (T.φ x) (T.ρ ϑ y)) := by rw [← e0]; exact hol.hasMFDerivAt_symm hy'
  refine Intertwines.congr ⟨(X.vec (T.φ x) (T.ρ ϑ y)).comp ((ContinuousLinearMap.mul ℝ ℂ c).comp (X.dφ (T.φ x) y)), d3.comp y (d2.comp y d1), fun v => ?_⟩ hn
  have e1 : X.dφ (T.φ x) y (X.j.J y v) = Complex.I * X.dφ (T.φ x) y v := (hol.2.2 y hs).2 v
  have e2 : (T.φ x).symm (c * T.φ x y) = T.ρ ϑ y := by rw [← e0, (T.φ x).left_inv hy']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rw [e1]
  refine Eq.trans ?_ (congrArg (fun z => X.j.J z (X.vec (T.φ x) (T.ρ ϑ y) (c * X.dφ (T.φ x) y v))) e2.symm)
  rw [hol.J_vec hy']
  congr 1; ring

/-- **`ρ_ϑ^* κ = j` on one neighbourhood of the points with weights**, for all `ϑ` and all `κ` which are equal to `j` on `N`. -/
theorem exists_rotJ_eq {N : Set X.S} (hN : IsOpen N) (hW : W.pts ⊆ N) : ∃ N' : Set X.S, IsOpen N' ∧ W.pts ⊆ N' ∧ N' ⊆ N ∧ ∀ κ : AlmostComplexStructure E2 X.S, (∀ y ∈ N, κ.J y = X.j.J y) → ∀ ϑ, ∀ y ∈ N', (T.rotJ κ ϑ).J y = X.j.J y := by
  have h1 : ∀ x : X.S, x ∈ W.pts → ∃ U : Set X.S, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ ∀ ϑ, ∀ y ∈ U, T.ρ ϑ y ∈ N ∧ Intertwines X.j X.j (T.ρ ϑ) y := fun x hx => by
    by_cases h : ∃ x', x ∈ T.D x'
    · obtain ⟨x', hx'⟩ := h
      have e : x = x' := (T.disk x').sep x hx (T.mem_D.1 hx').1 (T.mem_D.1 hx').2.le
      have h0 : T.φ x' x = 0 := by rw [e]; exact (T.disk x').hol.2.1
      have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), (T.φ x').symm z ∈ N := by
        have hc := (T.φ x').continuousAt_symm (mem_target (T := T) (x := x') (z := 0) (by simp))
        refine hc.eventually (hN.mem_nhds ?_)
        rw [← h0, (T.φ x').left_inv (T.mem_D.1 hx').1]; exact hW hx
      obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
      refine ⟨T.D x' ∩ ((T.φ x').source ∩ T.φ x' ⁻¹' ball 0 (min r (1 / 2))), (T.isOpen_D x').inter ((T.φ x').isOpen_inter_preimage isOpen_ball), ⟨hx', (T.mem_D.1 hx').1, ?_⟩, fun y hy => ?_, fun ϑ y hy => ⟨?_, ?_⟩⟩
      · rw [mem_preimage, h0]; exact mem_ball_self (lt_min hr (by norm_num))
      · have h4 := h3 _ (ball_subset_ball (min_le_left _ _) hy.2.2)
        rwa [(T.φ x').left_inv hy.2.1] at h4
      · rw [ρ_disc ϑ hy.1]
        exact h3 _ (mem_ball_zero_iff.2 (by rw [norm_discTwist]; exact (mem_ball_zero_iff.1 hy.2.2).trans_le (min_le_left _ _)))
      · exact T.intertwines_disc ϑ hy.1 ((mem_ball_zero_iff.1 hy.2.2).trans_le (min_le_right _ _))
    · obtain ⟨U, hU, hxU, h2⟩ := exists_off (T := T) (not_exists.1 h)
      refine ⟨U ∩ N, hU.inter hN, ⟨hxU, hW hx⟩, inter_subset_right, fun ϑ y hy => ⟨by rw [h2 y hy.1]; exact hy.2, ?_⟩⟩
      exact Intertwines.congr (θ := id) ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id y, fun _ => rfl⟩ (by filter_upwards [hU.mem_nhds hy.1] with z hz using h2 z hz ϑ)
  choose! U hU hxU hUN h2 using h1
  refine ⟨⋃ x ∈ W.pts, U x, isOpen_biUnion hU, fun x hx => mem_biUnion hx (hxU x hx), iUnion₂_subset hUN, fun κ hκ ϑ y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  obtain ⟨h3, S, h4, h5⟩ := h2 x hx ϑ y hyx
  exact (T.intertwines_rotJ κ ϑ y).unique ⟨S, h4, fun v => by rw [h5, hκ _ h3]⟩ (immersive_diffeo (T.ρD ϑ))

/-- **`ρ_ϑ : (S, ρ_ϑ^* κ) → (S, κ)` is an isomorphism**, if all nodal points have weights. -/
def rotIso (hN : X.nodalPts ⊆ W.pts) (κ : AlmostComplexStructure E2 X.S) (ϑ : W.Γ → ℝ) : (X.withJ (T.rotJ κ ϑ)).Iso (X.withJ κ) where
  φ := T.ρD ϑ
  holo := isHolDiffeo_pushJ_symm (T.ρD ϑ) κ
  nodes := by
    have h : ∀ p ∈ X.nodes, Sym2.map (T.ρD ϑ) p = p := fun p hp => by
      induction p with
      | h x y =>
        rw [Sym2.map_mk]
        exact congrArg₂ (fun a b => s(a, b)) (ρ_pts ϑ (hN ⟨_, hp, Sym2.mem_mk_left _ _⟩)) (ρ_pts ϑ (hN ⟨_, hp, Sym2.mem_mk_right _ _⟩))
    exact (image_congr h).trans (image_id _)

theorem rotIso_apply (hN : X.nodalPts ⊆ W.pts) (κ : AlmostComplexStructure E2 X.S) (ϑ : W.Γ → ℝ) (y : X.S) : (T.rotIso hN κ ϑ).φ y = T.ρ ϑ y := rfl

theorem ρ_mem_pts (ϑ : W.Γ → ℝ) (y : X.S) : T.ρ ϑ y ∈ W.pts ↔ y ∈ W.pts := by
  refine ⟨fun h => ?_, fun h => by rwa [ρ_pts ϑ h]⟩
  have e := ρ_neg (T := T) ϑ y
  rw [ρ_pts _ h] at e
  rwa [e] at h

/-- The isomorphism respects the punctures and the weights. -/
theorem compatOn_rotIso (hN : X.nodalPts ⊆ W.pts) (κ : AlmostComplexStructure E2 X.S) (ϑ : W.Γ → ℝ) : EndSystem.CompatOn (T.rotIso hN κ ϑ) (W.withJ (T.rotJ κ ϑ)) (W.withJ κ) where
  Γ y := by
    change y ∈ W.Γ ↔ T.ρ ϑ y ∈ W.Γ
    refine ⟨fun h => by rwa [ρ_pts ϑ (Or.inl h)], fun h => ?_⟩
    have h1 := (T.ρ_mem_pts ϑ y).1 (Or.inl h)
    rwa [ρ_pts ϑ h1] at h
  D x y := by
    change s(x, y) ∈ W.D ↔ s(T.ρ ϑ x, T.ρ ϑ y) ∈ W.D
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rwa [ρ_pts ϑ (Or.inr ⟨_, h, Sym2.mem_mk_left _ _⟩), ρ_pts ϑ (Or.inr ⟨_, h, Sym2.mem_mk_right _ _⟩)]
    · have h1 := (T.ρ_mem_pts ϑ x).1 (Or.inr ⟨_, h, Sym2.mem_mk_left _ _⟩)
      have h2 := (T.ρ_mem_pts ϑ y).1 (Or.inr ⟨_, h, Sym2.mem_mk_right _ _⟩)
      rwa [ρ_pts ϑ h1, ρ_pts ϑ h2] at h
  w m x hx := by
    change W.w m x = W.w m (T.ρ ϑ x)
    rw [ρ_pts ϑ (show x ∈ W.pts from hx)]

end TwistDisks

/-! ## 2. Structures near `j` -/

/-- **For a smooth family with `κ_{p₀} = j` the maps `½ (1 - j κ_p)` are injective at all points**, `p` near `p₀`. -/
theorem eventually_injective_shiftJ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : P → AlmostComplexStructure E2 X.S} {p₀ : P} (h : ∀ᶠ p in 𝓝 p₀, SmoothJ κ p) (h0 : ∀ y, (κ p₀).J y = X.j.J y) :
    ∀ᶠ p in 𝓝 p₀, ∀ y, Injective (shiftJ X.j (κ p) y) := by
  have key : ∀ y₀ : X.S, ∀ᶠ z : P × X.S in 𝓝 (p₀, y₀), Injective (shiftJ X.j (κ z.1) z.2) := fun y₀ => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart y₀
    let R : P × ℂ → ℂ →L[ℝ] ℂ := holRead X X φ φ (fun x : P × X.S => x.2) (fun x => shiftJ X.j (κ x.1) x.2)
    have hR : ContinuousAt R (p₀, φ y₀) := (contDiffAt_holRead (smoothTangent_shiftJ (τ := fun v : P => v) contDiff_id h) (Eventually.of_forall fun _ => contMDiffAt_snd) hφ hφ hφ.1 hφ.1).self_of_nhds.continuousAt
    have hR0 : R (p₀, φ y₀) = 1 := ContinuousLinearMap.ext fun e => by
      change X.dφ φ (φ.symm (φ y₀)) (shiftJ X.j (κ p₀) (φ.symm (φ y₀)) (X.vec φ (φ.symm (φ y₀)) e)) = e
      rw [φ.left_inv hφ.1, shiftJ_eq_id (h0 y₀)]
      exact hφ.dφ_vec hφ.1 e
    have h1 : ∀ᶠ w in 𝓝 (p₀, φ y₀), IsUnit (R w) := hR.eventually (Units.isOpen.mem_nhds (by rw [hR0]; exact isUnit_one))
    have t : Tendsto (fun z : P × X.S => (z.1, φ z.2)) (𝓝 (p₀, y₀)) (𝓝 (p₀, φ y₀)) := (continuousAt_fst.prodMk ((φ.continuousAt hφ.1).comp (f := Prod.snd) (x := (p₀, y₀)) continuousAt_snd)).tendsto
    filter_upwards [t.eventually h1, continuousAt_snd.eventually (φ.open_source.mem_nhds hφ.1)] with z hz hs
    intro v v' e
    have h2 : ∀ v, R (z.1, φ z.2) (X.dφ φ z.2 v) = X.dφ φ z.2 (shiftJ X.j (κ z.1) z.2 v) := fun v => by
      change X.dφ φ (φ.symm (φ z.2)) (shiftJ X.j (κ z.1) (φ.symm (φ z.2)) (X.vec φ (φ.symm (φ z.2)) (X.dφ φ z.2 v))) = _
      rw [φ.left_inv hs, hφ.vec_dφ hs]
    obtain ⟨g, hg⟩ := hz
    have h3 : X.dφ φ z.2 v = X.dφ φ z.2 v' := by
      have h4 : R (z.1, φ z.2) (X.dφ φ z.2 v) = R (z.1, φ z.2) (X.dφ φ z.2 v') := by rw [h2, h2, e]
      rw [← hg] at h4
      have k : ∀ e, (↑g⁻¹ : ℂ →L[ℝ] ℂ) ((↑g : ℂ →L[ℝ] ℂ) e) = e := fun e => congrArg (fun L : ℂ →L[ℝ] ℂ => L e) g.inv_mul
      have h5 := congrArg (fun e => (↑g⁻¹ : ℂ →L[ℝ] ℂ) e) h4
      exact (k _).symm.trans (h5.trans (k _))
    rw [← hφ.vec_dφ hs v, h3, hφ.vec_dφ hs]
  have h2 := (isCompact_univ (X := X.S)).eventually_forall_of_forall_eventually (x₀ := p₀) (P := fun p y => Injective (shiftJ X.j (κ p) y)) fun y _ => key y
  exact h2.mono fun p hp y => hp y (mem_univ y)

/-! ## 3. Maps asymptotic to cylinders -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {J : Q → ℝ × E →L[ℝ] ℝ × E} {a : X.S → ℝ} {u : X.S → Q} {κ : AlmostComplexStructure E2 X.S}

/-- An end for `j` is an end for `κ`, in a restriction of the coordinate. -/
theorem _root_.SFT.CylEndAt.withJ {x : X.S} (hκ : ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q} (h : CylEndAt W J a u x φ A c q) :
    ∃ φ' : OpenPartialHomeomorph X.S ℂ, (φ'.symm : ℂ → X.S) = φ.symm ∧ (φ' : X.S → ℂ) = φ ∧ CylEndAt (W.withJ κ) J a u x φ' A c q := by
  obtain ⟨φ', h1, h2, h3⟩ := exists_restr_holChart (X := X) (κ₁ := X.j) (κ₂ := κ) (φ' := φ) (x := x) h.hol (hκ.mono fun z hz => hz.symm)
  have e : ∀ p, (X.withJ κ).polar φ' p = X.polar φ p := fun p => congrFun h2 _
  exact ⟨φ', h2, h3, ⟨h1, h.smooth, h.per, h.eq, fun k m => (h.a_cls k m).congr (s₁ := 0) fun p _ => by rw [e], fun f hf k m => (h.u_cls f hf k m).congr (s₁ := 0) fun p _ => by rw [e]⟩⟩

/-- **The maps asymptotic to cylinders are the same for `j` and `κ`.** -/
theorem _root_.SFT.EndSystem.IsSmoothCylMap.withJ (hκ : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) (h : W.IsSmoothCylMap J a u) : (W.withJ κ).IsSmoothCylMap J a u where
  smooth := h.smooth
  punct x hx := by
    obtain ⟨φ, A, c, q, h1⟩ := h.punct x hx
    obtain ⟨φ', -, -, h2⟩ := h1.withJ (hκ x (Or.inl hx))
    exact ⟨φ', A, c, q, h2⟩
  node x hx hΓ := by
    obtain ⟨φ, c, h1⟩ := h.node x hx hΓ
    obtain ⟨φ', -, -, h2⟩ := h1.withJ (hκ x hx)
    exact ⟨φ', c, h2⟩
  pair := h.pair

end SFT.Orientation
