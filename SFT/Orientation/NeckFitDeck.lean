import SFT.Orientation.NeckFit

/-!
# Fitted frames with other markers

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §8.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

Over an orbit with the covering number `k` the loop `t ↦ γ(kt)` does not change under `t ↦ t + j/k`. So the coordinates at the two points of an interface pair may be rotated by `-(m + j)/k` and `(m + j)/k + ϑ` for every integer `j`: these are the `k` choices of a marker on the orbit, the same at both points. The loop, the operator and the limits of the frames are the same for all `j`, and the sum of the two rotations is `ϑ`.

* `exists_orbitData_fit_deck`: orbit data with these rotations.
* **`exists_pairFrame_fit_deck_asy`**: frames at the pair with these rotations, which tend to their limits with all weights.

For `j = 0` these are `exists_orbitData_fit` and `exists_pairFrame_fit_asy`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient IsSymm IsLoopSmooth kerLoops SumV sumCS SmLoop sumSmLoop)
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT SFT.Orientation BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Glue SFT.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ}

theorem coe_add_int (t : ℝ) (j : ℤ) : ((t + (j : ℝ) : ℝ) : S¹) = (t : S¹) := by
  have h : ((j : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨j, by simp⟩
  rw [AddCircle.coe_add, h, add_zero]

/-- **Orbit data fitted to an interface pair**, with the marker number `m + j` in place of the phase `m`. -/
theorem exists_orbitData_fit_deck (j : ℤ) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} (hP : X.B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : X.L.γ z.1.1 = γ.1)
    {ψ : SpecialCoord J (stdCS (n - 1))} (hψ : ψ.loop = γ.1) :
    ∃ 𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u,
      (𝒪.φ ⟨z.1.1, (iface_punct z).1⟩ = rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + j) / P.1.k)) (X.𝓕.𝔅.chart z.1.1) ∧ 𝒪.ε ⟨z.1.1, (iface_punct z).1⟩ = 1 ∧ 𝒪.P ⟨z.1.1, (iface_punct z).1⟩ = P.1 ∧ 𝒪.ψ ⟨z.1.1, (iface_punct z).1⟩ = ψ) ∧
      (𝒪.φ ⟨z.1.2, (iface_punct z).2⟩ = rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + j) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2) ∧ 𝒪.ε ⟨z.1.2, (iface_punct z).2⟩ = -1 ∧ 𝒪.P ⟨z.1.2, (iface_punct z).2⟩ = P.1 ∧ 𝒪.ψ ⟨z.1.2, (iface_punct z).2⟩ = ψ) := by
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
  have r1 := h1.rot (γ₁ := γ) (-((p.2.2.1 + j) / P.1.k)) fun t => by
    rw [e1, show t + 1 * (P.1.k : ℝ) * -((p.2.2.1 + j) / P.1.k) + p.2.2.1 = t + ((-j : ℤ) : ℝ) by push_cast; field_simp; ring, coe_add_int]
  have r2 := h2.rot (γ₁ := γ) ((p.2.2.1 + j) / P.1.k + p.2.2.2) fun t => by
    rw [e2, show t + -1 * (P.1.k : ℝ) * ((p.2.2.1 + j) / P.1.k + p.2.2.2) + (p.2.2.1 + P.1.k * p.2.2.2) = t + ((-j : ℤ) : ℝ) by push_cast; field_simp; ring, coe_add_int]
  let x : (endSystem δ X.hB).Γ := ⟨z.1.1, (iface_punct z).1⟩
  let y : (endSystem δ X.hB).Γ := ⟨z.1.2, (iface_punct z).2⟩
  have hxy : x ≠ y := fun e => by
    have : pairPt (B := X.B) (.inl z, false) = pairPt (.inl z, true) := congrArg Subtype.val e
    exact Bool.false_ne_true (congrArg Prod.snd (pairPt_injective X.hB this))
  have key : ∀ w : (endSystem δ X.hB).Γ, ∃ (φ : OpenPartialHomeomorph (NodedSurface.sigma X.Y).S ℂ) (ε c : ℝ) (P' : PeriodicOrbit E Q) (γ' : EmbeddedLoop E Q) (ψ' : SpecialCoord J (stdCS (n - 1))),
      OrbitEndAt (endSystem δ X.hB) J X.B.a X.B.u w.1 φ ε c P' γ' ∧ ψ'.loop = γ'.1 ∧
        (w = x → φ = rotChart (-((p.2.2.1 + j) / P.1.k)) (X.𝓕.𝔅.chart z.1.1) ∧ ε = 1 ∧ P' = P.1 ∧ ψ' = ψ) ∧ (w = y → φ = rotChart ((p.2.2.1 + j) / P.1.k + p.2.2.2) (X.𝓕.𝔅.chart z.1.2) ∧ ε = -1 ∧ P' = P.1 ∧ ψ' = ψ) := fun w => by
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

/-- **Frames at a pair of an interface with the marker number `m + j`**: `ϑ₁ + ϑ₂ = ϑ`, and the loop and the limits do not depend on `j`. The frames tend to their limits with all weights. -/
theorem exists_pairFrame_fit_deck_asy (j : ℤ) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} (hP : X.B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : X.L.γ z.1.1 = γ.1)
    {ψ : SpecialCoord J (stdCS (n - 1))} (hψ : ψ.loop = γ.1) (hF : ψ.IsFor P.1) :
    ∃ T : PairFrameAt 𝒜 h (.inl z), T.ϑ₁ = -((((ZSp.par X.v₀).1 z).2.2.1 + j) / P.1.k) ∧ T.ϑ₂ = (((ZSp.par X.v₀).1 z).2.2.1 + j) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2 ∧
      T.S = sumSmLoop (orbS P.2 hF) ∧ T.G = (fun t => oG 𝒜 P.1 ψ (P.1.k * t)) ∧ T.L = (fun t => oL 𝒜 P.1 ψ (P.1.k * t)) ∧ T.IsAsy := by
  obtain ⟨𝒪, ⟨h1, ex, eP, eψ⟩, ⟨h2, ey, eP', eψ'⟩⟩ := exists_orbitData_fit_deck j hB z hP hγ hψ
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

end SFT.Filler
