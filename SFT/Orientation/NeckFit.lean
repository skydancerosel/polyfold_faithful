import SFT.Orientation.BuildingFrames
import SFT.Building.FilledNecksCentre
import SFT.Orientation.FrameAsy

/-!
# Frames at the necks which are fitted to the decoration

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §8.2, §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

At an interface over an orbit with the covering number `k` the loop `γ(kt)` determines the coordinates only up to rotations by `j/k`. The decoration of the interface determines the difference of the two coordinates. For the comparison of the glued surface with the model of a neck the rotations of the two frames have to add up to the decoration `ϑ`, modulo `1`.

* `OrbitEndAt.rot`: an end in rotated coordinates, for every angle.
* `exists_orbitData_fit`: orbit data with the rotations `-m/k`, `m/k + ϑ` at the two points of an interface pair, `m` the phase and `ϑ` the decoration of the building.
* **`exists_pairFrame_fit`**: frames at the pairs of the interfaces with these rotations, along the loop `G(t)` of a given trivialization of the orbit.
* `exists_pairFrame_fit_node`: frames at the nodal pairs inside the floors, with rotations `0` and a constant limit.
* `PairFrame.IsAsy`: the frames tend to their limits with all derivatives and all weights. The theorems `…_asy` give frames with this property.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient IsSymm IsLoopSmooth kerLoops SumV sumCS SmLoop sumSmLoop)
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle SFT.Glue

/-! ## 1. Rotations of an end -/

section Rot

variable {X : NodedSurface} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-- **An end in the coordinate `e^{2πiτ} φ`**; the loop is translated by `ε k τ`. -/
theorem _root_.SFT.OrbitEndAt.rot {φ : OpenPartialHomeomorph X.S ℂ} {ε c : ℝ} {P : PeriodicOrbit E Q} {γ γ₁ : EmbeddedLoop E Q} (h : OrbitEndAt W J a u x φ ε c P γ) (τ : ℝ)
    (h₁ : ∀ t : ℝ, γ₁.1 (t : S¹) = γ.1 ((t + ε * P.k * τ : ℝ) : S¹)) : OrbitEndAt W J a u x (rotChart τ φ) ε c P γ₁ := by
  set r := ε * P.k * τ with hτ
  have hθ : ∀ t : S¹, γ₁.1 t = γ.1 (t + (r : S¹)) := fun t => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact h₁ t
  have h1' : γ₁ ∈ P.reps := (P.mem_reps_iff h.mem).2 ⟨_, hθ⟩
  let μ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * (τ * Complex.I))) (Complex.exp_ne_zero _)
  have hφ := h.end_.hol
  have hφ' : X.IsHolChart (NodedSurface.mulChart μ φ) x := (hφ.mulChart μ).1
  have hd : deriv (fun w => φ ((NodedSurface.mulChart μ φ).symm w)) 0 = (μ : ℂ)⁻¹ := by
    have h0 : (μ : ℂ)⁻¹ * 0 ∈ φ.target := by rw [mul_zero, ← hφ.2.1]; exact φ.map_source hφ.1
    have h1 : (fun w => φ ((NodedSurface.mulChart μ φ).symm w)) =ᶠ[𝓝 0] fun w => (μ : ℂ)⁻¹ * w := by
      have h2 : ContinuousAt (fun w : ℂ => (μ : ℂ)⁻¹ * w) 0 := by fun_prop
      filter_upwards [h2.eventually (φ.open_target.mem_nhds h0)] with w hw
      exact φ.right_inv hw
    rw [h1.deriv_eq, deriv_const_mul_id']
  have key : ∀ k m, 2 ≤ k → X.EndRep k (W.w m x) ε P a u (NodedSurface.mulChart μ φ) c γ₁ := fun k m hk2 => by
    have h1 : X.EndRep k (W.w m x) ε P a u φ c γ := ⟨h.end_.a_cls k m, fun f hf => h.end_.u_cls f hf k m⟩
    obtain ⟨z, h2, h3⟩ := h1.change h.sign hk2 (W.w_pos m x).le (W.lt m x) hφ hφ'
    have h4 : Complex.exp (-2 * Real.pi * z) = Complex.exp (-2 * Real.pi * (τ * Complex.I)) := by
      rw [← h2, hd, ← Units.val_inv_eq_inv_val]
      change (Complex.exp (2 * Real.pi * (τ * Complex.I)))⁻¹ = _
      rw [← Complex.exp_neg]; congr 1; ring
    obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : z = τ * Complex.I - N * Complex.I := by
      have hp : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      refine mul_left_cancel₀ (neg_ne_zero.2 hp) ?_
      linear_combination hN
    have h6 : z.re = 0 := by rw [h5]; simp
    have h7 : z.im = τ - N := by rw [h5]; simp
    have h8 : loopRot γ ((ε * P.k * z.im : ℝ) : S¹) = γ₁ := by
      refine Subtype.ext (funext fun t => ?_)
      rw [hθ]
      change γ.1 (t + ((ε * P.k * z.im : ℝ) : S¹)) = γ.1 (t + (r : S¹))
      have h9 : ((ε * P.k * z.im : ℝ) : S¹) = (r : S¹) := by
        have h10 : ε * P.k * z.im - r = -(ε * P.k * N) := by rw [h7, hτ]; ring
        refine sub_eq_zero.1 ((AddCircle.coe_sub _ _ _).symm.trans ?_)
        rw [h10, AddCircle.coe_eq_zero_iff]
        rcases h.sign with he | he
        · exact ⟨-(P.k * N), by rw [he, zsmul_one]; push_cast; ring⟩
        · exact ⟨P.k * N, by rw [he, zsmul_one]; push_cast; ring⟩
      rw [h9]
    rw [h6, mul_zero, add_zero, h8] at h3
    exact h3
  have e : ∀ t : ℝ, γ₁.1 ((ε * P.k * t : ℝ) : S¹) = γ.1 ((ε * P.k * (t + τ) : ℝ) : S¹) := fun t => by
    rw [hθ, mul_add, ← hτ, AddCircle.coe_add]
  have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + τ := contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  have e' : (fun t : ℝ => γ₁.1 ((ε * P.k * t : ℝ) : S¹)) = (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) ∘ fun t => t + τ := funext e
  refine ⟨h.sign, h.reeb, h1', h.adm, hφ', ?_, fun t => ?_, fun t => ?_, fun k m => ?_, fun f hf k m => ?_⟩
  · rw [e']; exact h.end_.smooth.comp ht
  · have h1 := h.end_.per (t + τ)
    rw [e, e]
    exact (congrArg (fun r : ℝ => γ.1 (r : S¹)) (by ring)).trans h1
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + τ) t (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id (𝕜 := ℝ) t).add_const τ).hasMFDerivAt
    have h2 := ((h.end_.smooth.mdifferentiableAt (x := t + τ) (by simp)).hasMFDerivAt.comp t h1).mfderiv
    have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ₁.1 ((ε * P.k * t : ℝ) : S¹)) t : ℝ →L[ℝ] E) 1 =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) (t + τ) : ℝ →L[ℝ] E) 1 := by
      rw [e']; exact congrArg (fun T : ℝ →L[ℝ] E => T 1) h2
    have h4 := h.end_.eq (t + τ)
    rw [h3, e]; exact h4
  · exact ((key (max k 2) m (le_max_right _ _)).a_cls).mono (le_max_left _ _)
  · exact ((key (max k 2) m (le_max_right _ _)).u_cls f hf).mono (le_max_left _ _)

end Rot

/-! ## 2. Frames with given limits -/

section General

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {x y : X.S} {φx φy : OpenPartialHomeomorph X.S ℂ}

/-- The frame at `x` tends to `G`, `L`, with all derivatives and all weights. -/
def IsAsyAt (Φ : B.Frame V A) (x : X.S) (G : ℝ → V →L[ℝ] F) (L : ℝ → F →L[ℝ] V) : Prop :=
  (∀ k m, P1WiEnd k (W.w m x) fun p => Φ.Λ (X.polar Φ.φ p) - G p.2) ∧ ∀ k m, P1WiEnd k (W.w m x) fun p => Φ.Λ' (X.polar Φ.φ p) - L p.2

/-- **The frames at the two points tend to their limits** with all derivatives and all weights. -/
def PairFrame.IsAsy (T : PairFrame B A J₀ x y φx φy) : Prop := IsAsyAt T.Φ₁ x T.G T.L ∧ IsAsyAt T.Φ₂ y (fun t => T.G (-t)) fun t => T.L (-t)

/-- The frame of `exists_limAt`, with the decay to its limits. -/
theorem exists_limAt_asy (Ψ : B.AsymForm V A x) (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) :
    ∃ Θ : B.Frame V A, Θ.x = x ∧ Θ.x ∈ Θ.U ∧ Θ.J₀ = Ψ.J₀ ∧ Θ.S = Ψ.S ∧ Θ.φ = Ψ.φ ∧ LimAt Θ (fun t => Ψ.G t ∘L (Ψ.J₀.J ∘L Ψ.L t)) Ψ.G Ψ.L ∧ IsAsyAt Θ x Ψ.G Ψ.L := by
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, h7⟩ := Ψ.exists_frame_asy hA hx
  have key : ∀ {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {f : ℝ × ℝ → V'} {g : ℝ → V'}, P1WiEnd 2 (W.w 0 x) (fun p => f p - g p.2) → UL f g := fun hf ε hε => by
    obtain ⟨T, hT, h8⟩ := (tendsto_of_end le_rfl (W.w_pos 0 x) hf).eventually (Metric.ball_mem_nhds 0 hε) |> Filter.mem_comap.1
    obtain ⟨s, hs⟩ := mem_atTop_sets.1 hT
    exact ⟨s, fun p hp => by simpa using h8 (hs p.1 hp)⟩
  exact ⟨Θ, h1, h2, h3, h4, h5, ⟨Ψ.smooth_G.continuous, Ψ.smooth_L.continuous, Ψ.per_G, Ψ.per_L, Ψ.inv, fun t => by rw [h3], by rw [h5]; exact key (h6 2 0), by rw [h5]; exact key (h7 2 0)⟩,
    by rw [IsAsyAt, h5]; exact ⟨h6, h7⟩⟩

/-- **Frames at a neck from two asymptotic forms**, with their limits, the decay and the rotations. -/
theorem exists_pairFrame_forms_asy (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) (hy : y ∈ W.pts) (S : SmLoop V) (Ψ₁ : B.AsymForm V A x) (Ψ₂ : B.AsymForm V A y) (j₁ : Ψ₁.J₀ = J₀) (j₂ : Ψ₂.J₀ = J₀) (s₁ : Ψ₁.S = S.1) (s₂ : Ψ₂.S = negLoop S.1)
    {ϑ₁ ϑ₂ : ℝ} (c₁ : Ψ₁.φ = rotChart ϑ₁ φx) (c₂ : Ψ₂.φ = rotChart ϑ₂ φy) (hG : ∀ t, Ψ₂.G t = Ψ₁.G (-t)) (hL : ∀ t, Ψ₂.L t = Ψ₁.L (-t)) (hw : ∀ m, W.w m y = W.w m x)
    (gap : ∀ m, ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), |ν| ≤ W.w m x → ν = 0) : ∃ T : PairFrame B A J₀ x y φx φy, T.ϑ₁ = ϑ₁ ∧ T.ϑ₂ = ϑ₂ ∧ T.S = S ∧ T.G = Ψ₁.G ∧ T.L = Ψ₁.L ∧ T.IsAsy := by
  obtain ⟨Θ₁, a1, a2, a3, a4, a5, a6, r1⟩ := exists_limAt_asy Ψ₁ hA hx
  obtain ⟨Θ₂, b1, b2, b3, b4, b5, b6, r2⟩ := exists_limAt_asy Ψ₂ hA hy
  have eG : Ψ₂.G = fun t => Ψ₁.G (-t) := funext hG
  have eL : Ψ₂.L = fun t => Ψ₁.L (-t) := funext hL
  rw [j₁] at a6
  rw [j₂, eG, eL] at b6
  rw [eG, eL] at r2
  exact ⟨⟨S, Ψ₁.G, Ψ₁.L, Θ₁, Θ₂, a1, b1, a2, b2, a3.trans j₁, b3.trans j₂, a4.trans s₁, b4.trans s₂, ϑ₁, ϑ₂, a5.trans c₁, b5.trans c₂, a6, b6, hw, gap⟩, rfl, rfl, rfl, rfl, rfl, r1, r2⟩

/-- **Frames at a neck from two asymptotic forms**, with their limits and rotations. -/
theorem exists_pairFrame_forms (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) (hy : y ∈ W.pts) (S : SmLoop V) (Ψ₁ : B.AsymForm V A x) (Ψ₂ : B.AsymForm V A y) (j₁ : Ψ₁.J₀ = J₀) (j₂ : Ψ₂.J₀ = J₀) (s₁ : Ψ₁.S = S.1) (s₂ : Ψ₂.S = negLoop S.1)
    {ϑ₁ ϑ₂ : ℝ} (c₁ : Ψ₁.φ = rotChart ϑ₁ φx) (c₂ : Ψ₂.φ = rotChart ϑ₂ φy) (hG : ∀ t, Ψ₂.G t = Ψ₁.G (-t)) (hL : ∀ t, Ψ₂.L t = Ψ₁.L (-t)) (hw : ∀ m, W.w m y = W.w m x)
    (gap : ∀ m, ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), |ν| ≤ W.w m x → ν = 0) : ∃ T : PairFrame B A J₀ x y φx φy, T.ϑ₁ = ϑ₁ ∧ T.ϑ₂ = ϑ₂ ∧ T.S = S ∧ T.G = Ψ₁.G ∧ T.L = Ψ₁.L :=
  let ⟨T, h1, h2, h3, h4, h5, _⟩ := exists_pairFrame_forms_asy hA hx hy S Ψ₁ Ψ₂ j₁ j₂ s₁ s₂ c₁ c₂ hG hL hw gap
  ⟨T, h1, h2, h3, h4, h5⟩

end General

end SFT.Orientation

/-! ## 3. The necks of a building -/

namespace SFT.Filler

open SFT SFT.Orientation BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Glue SFT.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ}

/-- The loop of the orbit depends only on the orbit and the trivialization. -/
theorem orbS_congr {P P' : PeriodicOrbit E Q} {ψ ψ' : SpecialCoord J (stdCS (n - 1))} (r : IsReebOrbit H P) (f : ψ.IsFor P) (r' : IsReebOrbit H P') (f' : ψ'.IsFor P') (e : P' = P) (e' : ψ' = ψ) : orbS r' f' = orbS r f := by
  subst e e'; rfl

/-- **Orbit data fitted to the decoration** at the interface pair `z`: with `n₀(z) = (c^x, c^y, m, ϑ)` the rotations are `-m/k` and `m/k + ϑ`. -/
theorem exists_orbitData_fit (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} (hP : X.B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : X.L.γ z.1.1 = γ.1)
    {ψ : SpecialCoord J (stdCS (n - 1))} (hψ : ψ.loop = γ.1) :
    ∃ 𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u,
      (𝒪.φ ⟨z.1.1, (iface_punct z).1⟩ = rotChart (-(((ZSp.par X.v₀).1 z).2.2.1 / P.1.k)) (X.𝓕.𝔅.chart z.1.1) ∧ 𝒪.ε ⟨z.1.1, (iface_punct z).1⟩ = 1 ∧ 𝒪.P ⟨z.1.1, (iface_punct z).1⟩ = P.1 ∧ 𝒪.ψ ⟨z.1.1, (iface_punct z).1⟩ = ψ) ∧
      (𝒪.φ ⟨z.1.2, (iface_punct z).2⟩ = rotChart (((ZSp.par X.v₀).1 z).2.2.1 / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2) ∧ 𝒪.ε ⟨z.1.2, (iface_punct z).2⟩ = -1 ∧ 𝒪.P ⟨z.1.2, (iface_punct z).2⟩ = P.1 ∧ 𝒪.ψ ⟨z.1.2, (iface_punct z).2⟩ = ψ) := by
  classical
  obtain ⟨γ₁, γ₂, h1, h2, l1, l2⟩ := centre_orbit hB z hP hγ
  set p := (ZSp.par X.v₀).1 z
  have hk : (P.1.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.1.one_le; omega)
  have e1 : ∀ t : ℝ, γ₁.1 (t : S¹) = γ.1 ((t + p.2.2.1 : ℝ) : S¹) := fun t => by
    have := l1 (t / P.1.k)
    rw [phX, Prod.snd_zero, add_zero] at this
    rwa [one_mul, mul_div_cancel₀ _ hk] at this
  have e2 : ∀ t : ℝ, γ₂.1 (t : S¹) = γ.1 ((t + (p.2.2.1 + P.1.k * p.2.2.2) : ℝ) : S¹) := fun t => by
    have := l2 (-(t / P.1.k))
    rw [phY, Prod.snd_zero, add_zero, neg_neg, mul_div_cancel₀ _ hk, show -1 * (P.1.k : ℝ) * -(t / P.1.k) = t by field_simp, Int.cast_natCast] at this
    exact this
  have r1 := h1.rot (γ₁ := γ) (-(p.2.2.1 / P.1.k)) fun t => by
    rw [e1]; congr 2; field_simp; ring
  have r2 := h2.rot (γ₁ := γ) (p.2.2.1 / P.1.k + p.2.2.2) fun t => by
    rw [e2]; congr 2; field_simp; ring
  let x : (endSystem δ X.hB).Γ := ⟨z.1.1, (iface_punct z).1⟩
  let y : (endSystem δ X.hB).Γ := ⟨z.1.2, (iface_punct z).2⟩
  have hxy : x ≠ y := fun e => by
    have : pairPt (B := X.B) (.inl z, false) = pairPt (.inl z, true) := congrArg Subtype.val e
    exact Bool.false_ne_true (congrArg Prod.snd (pairPt_injective X.hB this))
  have key : ∀ w : (endSystem δ X.hB).Γ, ∃ (φ : OpenPartialHomeomorph (NodedSurface.sigma X.Y).S ℂ) (ε c : ℝ) (P' : PeriodicOrbit E Q) (γ' : EmbeddedLoop E Q) (ψ' : SpecialCoord J (stdCS (n - 1))),
      OrbitEndAt (endSystem δ X.hB) J X.B.a X.B.u w.1 φ ε c P' γ' ∧ ψ'.loop = γ'.1 ∧
        (w = x → φ = rotChart (-(p.2.2.1 / P.1.k)) (X.𝓕.𝔅.chart z.1.1) ∧ ε = 1 ∧ P' = P.1 ∧ ψ' = ψ) ∧ (w = y → φ = rotChart (p.2.2.1 / P.1.k + p.2.2.2) (X.𝓕.𝔅.chart z.1.2) ∧ ε = -1 ∧ P' = P.1 ∧ ψ' = ψ) := fun w => by
    by_cases hx : w = x
    · subst hx
      exact ⟨_, _, _, _, _, ψ, r1, hψ, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e => absurd e hxy⟩
    by_cases hy : w = y
    · subst hy
      exact ⟨_, _, _, _, _, ψ, r2, hψ, fun e => absurd e.symm hxy, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨γ₀, ψ₀, hψ₀⟩ := exists_trivs J
    obtain ⟨𝒪', -, -, -⟩ := exists_orbitData_chart (α := bld X.hB) hB hψ₀ (fun x => X.𝓕.𝔅.chart x.1) (fun x => chart_hol _)
    exact ⟨_, _, _, _, _, _, 𝒪'.end_ w, 𝒪'.hψ w, fun e => absurd e hx, fun e => absurd e hy⟩
  choose φ ε c P' γ' ψ' h3 h4 h5 h6 using key
  exact ⟨⟨φ, ε, c, P', γ', h3, ψ', h4⟩, h5 x rfl, h6 y rfl⟩

variable (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

/-- **Frames at a pair of an interface, fitted to the decoration**: `ϑ₁ + ϑ₂ = ϑ`; the limit is the frame of the trivialization `ψ` along `t ↦ γ(kt)`. The frames tend to their limits with all weights. -/
theorem exists_pairFrame_fit_asy (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} (hP : X.B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : X.L.γ z.1.1 = γ.1)
    {ψ : SpecialCoord J (stdCS (n - 1))} (hψ : ψ.loop = γ.1) (hF : ψ.IsFor P.1) :
    ∃ T : PairFrameAt 𝒜 h (.inl z), T.ϑ₁ = -(((ZSp.par X.v₀).1 z).2.2.1 / P.1.k) ∧ T.ϑ₂ = ((ZSp.par X.v₀).1 z).2.2.1 / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2 ∧
      T.S = sumSmLoop (orbS P.2 hF) ∧ T.G = (fun t => oG 𝒜 P.1 ψ (P.1.k * t)) ∧ T.L = (fun t => oL 𝒜 P.1 ψ (P.1.k * t)) ∧ T.IsAsy := by
  obtain ⟨𝒪, ⟨h1, ex, eP, eψ⟩, ⟨h2, ey, eP', eψ'⟩⟩ := exists_orbitData_fit hB z hP hγ hψ
  set x : (endSystem δ X.hB).Γ := ⟨z.1.1, (iface_punct z).1⟩
  set y : (endSystem δ X.hB).Γ := ⟨z.1.2, (iface_punct z).2⟩
  obtain ⟨Ψ₁, a1, a2, a3, a4, a5⟩ := 𝒪.exists_asymForm_eq 𝒜 h x
  obtain ⟨Ψ₂, b1, b2, b3, b4, b5⟩ := 𝒪.exists_asymForm_eq 𝒜 h y
  have ho : X.B.orbit z.1.1 = X.B.orbit z.1.2 := X.hB.orbit_iface _ _ z.2
  have o1 : 𝒪.orb x = orbS P.2 hF := orbS_congr _ _ _ _ eP eψ
  have o2 : 𝒪.orb y = orbS P.2 hF := orbS_congr _ _ _ _ eP' eψ'
  have l1 : 𝒪.loop x = sumSmLoop (orbS P.2 hF) := (if_pos ex).trans (by rw [o1])
  have l2 : 𝒪.loop y = (sumSmLoop (orbS P.2 hF)).neg := (if_neg (by rw [ey]; norm_num)).trans (by rw [o2])
  have s1 : 𝒪.sk x = P.1.k := by rw [OrbitData.sk, ex, eP, one_mul]
  have s2 : 𝒪.sk y = -P.1.k := by rw [OrbitData.sk, ey, eP', neg_one_mul]
  have g1 : Ψ₁.G = fun t => oG 𝒜 P.1 ψ (P.1.k * t) := by rw [a4, s1, eP, eψ]
  have g2 : Ψ₁.L = fun t => oL 𝒜 P.1 ψ (P.1.k * t) := by rw [a5, s1, eP, eψ]
  obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := exists_pairFrame_forms_asy (isZeroOrder_mapTerm 𝒜 h).free (Or.inl (pairPt_mem_pts X (.inl z, false))) (Or.inl (pairPt_mem_pts X (.inl z, true))) (sumSmLoop (orbS P.2 hF)) (asymFree Ψ₁) (asymFree Ψ₂) a1 b1
    (a2.trans (congrArg Subtype.val l1)) (b2.trans (congrArg Subtype.val l2)) (a3.trans h1) (b3.trans h2) (fun t => by
      change Ψ₂.G t = Ψ₁.G (-t)
      rw [g1, b4, s2, eP', eψ']
      change oG 𝒜 _ _ _ = oG 𝒜 _ _ _
      rw [neg_mul, mul_neg]) (fun t => by
      change Ψ₂.L t = Ψ₁.L (-t)
      rw [g2, b5, s2, eP', eψ']
      change oL 𝒜 _ _ _ = oL 𝒜 _ _ _
      rw [neg_mul, mul_neg]) (fun m => congrArg (δ.δ m).δ ho.symm) (fun m => SFT.Fredholm.spec_sum ((endSystem δ X.hB).lt m _) (spec_orbS P.2 hF (by have := (𝒪.end_ x).adm m; rwa [eP] at this)))
  exact ⟨T, t1, t2, t3, t4.trans g1, t5.trans g2, t6⟩

/-- **Frames at a pair of an interface, fitted to the decoration**: `ϑ₁ + ϑ₂ = ϑ`; the limit is the frame of the trivialization `ψ` along `t ↦ γ(kt)`. -/
theorem exists_pairFrame_fit (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} (hP : X.B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : X.L.γ z.1.1 = γ.1)
    {ψ : SpecialCoord J (stdCS (n - 1))} (hψ : ψ.loop = γ.1) (hF : ψ.IsFor P.1) :
    ∃ T : PairFrameAt 𝒜 h (.inl z), T.ϑ₁ = -(((ZSp.par X.v₀).1 z).2.2.1 / P.1.k) ∧ T.ϑ₂ = ((ZSp.par X.v₀).1 z).2.2.1 / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2 ∧
      T.S = sumSmLoop (orbS P.2 hF) ∧ T.G = (fun t => oG 𝒜 P.1 ψ (P.1.k * t)) ∧ T.L = fun t => oL 𝒜 P.1 ψ (P.1.k * t) :=
  let ⟨T, h1, h2, h3, h4, h5, _⟩ := exists_pairFrame_fit_asy 𝒜 h hB z hP hγ hψ hF
  ⟨T, h1, h2, h3, h4, h5⟩

/-- **Frames at a nodal pair inside a floor**, with rotations `0` and a constant limit `g`, `l`, a complex linear frame of `T(ℝ × Q)` at the point of the node. The frames tend to their limits with all weights. -/
theorem exists_pairFrame_fit_node_asy (hl : ∀ m, (bld X.hB).IsLevel δ m) (e : FloorNode X.B) {g : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (Fin X.N → ℝ)} {l : ℝ × (Fin X.N → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))}
    (Fr : LoopFrame 𝒜 (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 (fun _ => emC X.L (X.B.u (nodeL e))) (fun _ => g) fun _ => l) :
    ∃ T : PairFrameAt 𝒜 h (.inr e), T.ϑ₁ = 0 ∧ T.ϑ₂ = 0 ∧ T.S = Mdl.zeroLoop _ ∧ T.G = (fun _ => g) ∧ T.L = (fun _ => l) ∧ T.IsAsy := by
  have hD : s(nodeL e, nodeR e) ∈ (endSystem δ X.hB).D := by rw [node_mk]; exact e.2
  have hu : X.B.u (nodeL e) = X.B.u (nodeR e) := h.pair _ _ hD
  have hn := isNode_nodeL e
  have Fr' : LoopFrame 𝒜 (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 (fun _ => emC X.L (X.B.u (nodeR e))) (fun _ => g) fun _ => l := by rw [← hu]; exact Fr
  have c1 : CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (nodeL e) (rotChart 0 (X.𝓕.𝔅.chart (nodeL e))) 0 (X.B.a (nodeL e)) fun _ => X.B.u (nodeL e) :=
    BuildingData.IsBuilding.nodeEndAt_chart hl X.hB.finite_punct hn (nodeL_notMem e) (isHolChart_rotChart (chart_hol _) 0)
  have c2 : CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (nodeR e) (rotChart 0 (X.𝓕.𝔅.chart (nodeR e))) 0 (X.B.a (nodeR e)) fun _ => X.B.u (nodeR e) :=
    BuildingData.IsBuilding.nodeEndAt_chart hl X.hB.finite_punct ⟨Sym2.eq_swap ▸ hn.1, hn.2.symm⟩ (nodeR_notMem e) (isHolChart_rotChart (chart_hol _) 0)
  have g0 : ∀ (x : (NodedSurface.sigma X.Y).S) (m : ℕ), ∀ ν ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1), |ν| ≤ (endSystem δ X.hB).w m x → ν = 0 := fun x m ν hν hm =>
    eq_zero_of_mem_specSet hν (hm.trans_lt ((endSystem δ X.hB).lt m x))
  have g1 : ∀ (x : (NodedSurface.sigma X.Y).S) (m : ℕ), ∀ ν ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1), ν ∉ Ioo (-(endSystem δ X.hB).w m x) 0 := fun x m ν hν hm =>
    hm.2.ne (g0 x m ν hν (by rw [abs_of_neg hm.2]; linarith [hm.1]))
  obtain ⟨Ψ₁, a1, a2, a3, a4, a5⟩ := c1.exists_asymForm_eq 𝒜 h (Mdl.zeroLoop _) (g1 _) Fr
  obtain ⟨Ψ₂, b1, b2, b3, b4, b5⟩ := c2.exists_asymForm_eq 𝒜 h (Mdl.zeroLoop _) (g1 _) Fr'
  have n0 : negLoop (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 = (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 := ContinuousMap.ext fun x => neg_zero
  obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := exists_pairFrame_forms_asy (isZeroOrder_mapTerm 𝒜 h).free (Or.inl (pairPt_mem_pts X (.inr e, false))) (Or.inl (pairPt_mem_pts X (.inr e, true))) (Mdl.zeroLoop _) (asymFree Ψ₁) (asymFree Ψ₂) a1 b1 a2 (b2.trans n0.symm)
    (ϑ₁ := 0) (ϑ₂ := 0) a3 b3 (fun t => by change Ψ₂.G t = Ψ₁.G (-t); rw [a4, b4]) (fun t => by change Ψ₂.L t = Ψ₁.L (-t); rw [a5, b5])
    (fun m => congrArg (δ.δ m).δ (((X.hB.orbit_none _).2 (nodeR_notMem e)).trans ((X.hB.orbit_none _).2 (nodeL_notMem e)).symm)) (g0 _)
  exact ⟨T, t1, t2, t3, t4.trans a4, t5.trans a5, t6⟩

/-- **Frames at a nodal pair inside a floor**, with rotations `0` and a constant limit `g`, `l`, a complex linear frame of `T(ℝ × Q)` at the point of the node. -/
theorem exists_pairFrame_fit_node (hl : ∀ m, (bld X.hB).IsLevel δ m) (e : FloorNode X.B) {g : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (Fin X.N → ℝ)} {l : ℝ × (Fin X.N → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))}
    (Fr : LoopFrame 𝒜 (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 (fun _ => emC X.L (X.B.u (nodeL e))) (fun _ => g) fun _ => l) :
    ∃ T : PairFrameAt 𝒜 h (.inr e), T.ϑ₁ = 0 ∧ T.ϑ₂ = 0 ∧ T.S = Mdl.zeroLoop _ ∧ T.G = (fun _ => g) ∧ T.L = fun _ => l :=
  let ⟨T, h1, h2, h3, h4, h5, _⟩ := exists_pairFrame_fit_node_asy 𝒜 h hl e Fr
  ⟨T, h1, h2, h3, h4, h5⟩

end SFT.Filler
