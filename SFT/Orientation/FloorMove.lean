import SFT.Orientation.FloorConst

/-!
# Two sets of points with constraints

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

`(a, u)` is a holomorphic map of a floor and `Z₀` a finite set which contains the points with weights. There are two sets `P₁`, `P₂` of points outside `Z₀` with constraints, for which `Z_i = Z₀ ∪ P_i` admits no holomorphic vector fields. Each of them
defines an operator on `{e_i = 0}` and an orientation `floorOr`.

* `IsMoved.sub`, `IsMoved.symm`, `IsMoved.trans`: the relation "`w₂` is obtained from `w₁` by moving points" is an equivalence relation.
* `fullEv_injective`: a pair (constants, section) is determined by its values.
* **`IsMoved.eq`**: two elements of `{e = 0}` in this relation are equal.
* `conOr_swap`: the order of the two sets of constraints does not matter.
* **`floorOr_compare_disjoint`**: if `P₁` and `P₂` are disjoint, there is an isomorphism of the two spaces which takes one orientation to the other for every orientation of `D`, and `Θ x` is obtained from `x` by moving points. The proof compares both with
  `P₁ ∪ P₂`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem.EndBundle Orientation

/-! ## 1. Orientations of products -/

section Prod

variable {K V K' V' : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [CompleteSpace K'] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']

/-- `sumK` is natural. -/
theorem conjOr_sumK (a : K ≃L[ℝ] K') (b : V ≃L[ℝ] V') (κ : Or (Orientation.zK K)) (κ' : Or (Orientation.zK V)) :
    conjOr (a.prodCongr b) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK κ κ') = sumK (conjOr a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv a) κ) (conjOr b (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv b) κ') := by
  have h1 : ∀ v, (Orientation.prodOp (Orientation.zK K') (Orientation.zK V')).1 (a.prodCongr b v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1}) ((Orientation.prodOp (Orientation.zK K) (Orientation.zK V)).1 v) := fun _ => rfl
  have h2 : ∀ v, (Orientation.zK (K' × V')).1 (a.prodCongr b v) = zeroE ((Orientation.prodOp (Orientation.zK K) (Orientation.zK V)).1 v) := fun _ => rfl
  rw [sumK, sumK, ← conj_sumRay a _ (zK_equiv a) b _ (zK_equiv b) h1, conjOr_conjOr_congr _ _ h2 (fun _ => rfl) (fun _ => rfl), conjOr_conjOr_congr _ _ h2 (fun _ => rfl) (fun _ => rfl)]

end Prod

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-! ## 2. The relation -/

section Moved

variable {Z₀ Z₁ Z₂ Z₃ : Set X.S} {V₁ V₂ V₃ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  [FiniteDimensional ℝ V₃] {𝒱₁ : DomainVar X.j Z₁ V₁} {𝒱₂ : DomainVar X.j Z₂ V₂} {𝒱₃ : DomainVar X.j Z₃ V₃} {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I}
  {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₃ : V₃ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}

theorem isDbar_sub {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {ξ η : M → E2} {A B : M → E2 →L[ℝ] E2} (hξ : SmoothVectorField ξ) (hη : SmoothVectorField η)
    (h : IsDbar k ξ A) (h' : IsDbar k η B) : IsDbar k (fun x => ξ x - η x) fun x => A x - B x := by
  have h1 := h'.smul hη ((-1 : ℝ) : ℂ)
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, neg_one_smul] at h1
  have h2 : SmoothVectorField fun x => -η x := by
    have := hη.smul (-1); simpa only [neg_one_smul] using this
  have h3 := h.add hξ h2 h1
  simpa only [← sub_eq_add_neg] using h3

/-- `T(a,u) Y` with the shifts of the trivial cylinders is linear in `Y`. -/
theorem moved_sub (Y Y' : X.S → E2) (y : X.S) :
    (tanField Φ a u (fun x => Y x - Y' x) + 𝓁.cylF ι (𝓁.lvl (tanField Φ a u fun x => Y x - Y' x))) y =
      (tanField Φ a u Y + 𝓁.cylF ι (𝓁.lvl (tanField Φ a u Y))) y - (tanField Φ a u Y' + 𝓁.cylF ι (𝓁.lvl (tanField Φ a u Y'))) y := by
  have e1 : tanField Φ a u (fun x => Y x - Y' x) = tanField Φ a u Y + (-1 : ℝ) • tanField Φ a u Y' := funext fun x => by
    change X.d (ambMap Φ a u) x (Y x - Y' x) = X.d (ambMap Φ a u) x (Y x) + (-1 : ℝ) • X.d (ambMap Φ a u) x (Y' x)
    rw [map_sub, neg_one_smul, sub_eq_add_neg]
  have e2 : 𝓁.lvl (tanField Φ a u fun x => Y x - Y' x) = 𝓁.lvl (tanField Φ a u Y) + (-1 : ℝ) • 𝓁.lvl (tanField Φ a u Y') := funext fun i => by
    rw [e1, 𝓁.lvl_add, 𝓁.lvl_smul]; rfl
  rw [e2, map_add, map_smul, e1]
  change tanField Φ a u Y y + (-1 : ℝ) • tanField Φ a u Y' y + (𝓁.cylF ι (𝓁.lvl (tanField Φ a u Y)) y + (-1 : ℝ) • 𝓁.cylF ι (𝓁.lvl (tanField Φ a u Y')) y) =
    tanField Φ a u Y y + 𝓁.cylF ι (𝓁.lvl (tanField Φ a u Y)) y - (tanField Φ a u Y' y + 𝓁.cylF ι (𝓁.lvl (tanField Φ a u Y')) y)
  rw [neg_one_smul, neg_one_smul]; abel

variable {𝒜 h D₀ hℓ m}

/-- A smaller set `Z₀`. -/
theorem IsMoved.mono {Z₀' : Set X.S} (h1 : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ w₁ w₂) (hZ : Z₀' ⊆ Z₀) : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀' w₁ w₂ := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1
  exact ⟨Y, a1, fun x hx => a2 x (hZ hx), a3, a4⟩

/-- The zero field: elements with the same field `A_v` and the same section. -/
theorem isMoved_of_eq (hA : (𝒱₁.A w₁.1 : Omega01 X.j) = 𝒱₂.A w₂.1) (hq : w₁.2 = w₂.2) : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ w₁ w₂ := by
  refine ⟨fun _ => 0, smoothVectorField_zero, fun _ _ => rfl, ?_, ?_⟩
  · rw [hA, sub_self, smul_zero]; exact isDbar_zero
  · rw [hq, sub_self]
    intro y _
    have h1 := moved_sub (𝓁 := 𝓁) (Φ := Φ) (a := a) (u := u) (fun _ => 0) (fun _ => 0) y
    simp only [sub_self] at h1
    rw [map_zero]; exact h1.symm

/-- **Two elements which are obtained from the same one.** -/
theorem IsMoved.sub (h1 : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₁ 𝒱₃ Z₀ w₃ w₁) (h2 : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₃ Z₀ w₃ w₂) : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ w₁ w₂ := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1
  obtain ⟨Y', b1, b2, b3, b4⟩ := h2
  refine ⟨fun x => Y' x - Y x, ?_, fun x hx => by change Y' x - Y x = 0; rw [a2 x hx, b2 x hx, sub_zero], ?_, fun y hy => ?_⟩
  · have := b1.add (a1.smul (-1)); simpa only [neg_one_smul, ← sub_eq_add_neg] using this
  · have e := isDbar_sub b1 a1 b3 a3
    refine (congrArg (fun B => IsDbar X.j (fun x => Y' x - Y x) B) (funext fun x => ContinuousLinearMap.ext fun v => ?_)).mp e
    have e1 : (Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1) = (Complex.I / 2) • (𝒱₃.A w₃.1 - 𝒱₂.A w₂.1) - (Complex.I / 2) • (𝒱₃.A w₃.1 - 𝒱₁.A w₁.1) := by
      rw [← smul_sub]; congr 1; abel
    rw [e1]; rfl
  · have e : w₂.2 - w₁.2 = (w₂.2 - w₃.2) - (w₁.2 - w₃.2) := by abel
    rw [e, map_sub, b4 y hy, a4 y hy, moved_sub]

theorem IsMoved.symm (h1 : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ w₁ w₂) : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₁ 𝒱₂ Z₀ w₂ w₁ := h1.sub (isMoved_of_eq rfl rfl)

theorem IsMoved.trans (h1 : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ w₁ w₂) (h2 : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₃ 𝒱₂ Z₀ w₂ w₃) : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₃ 𝒱₁ Z₀ w₁ w₃ := h1.symm.sub h2

/-! ## 3. Uniqueness -/

include 𝒜 ho in
/-- The loop at a puncture is not constant. -/
theorem deriv_loop_ne (x : W.Γ) (t : ℝ) : deriv (fun t => Φ ((D₀ x).q t)) t ≠ 0 := fun h0 => by
  have h1 := (D₀ x).end_.eq_amb 𝒜 t
  rw [h0] at h1
  have h2 : ((D₀ x).A, (0 : ι → ℝ)) + 𝒜.A (Φ ((D₀ x).q t)) 0 = 0 := h1
  rw [map_zero, add_zero] at h2
  exact slope_ne_zero_of_orbit ho D₀ x (congrArg Prod.fst h2)

include ho in
/-- **A pair (constants, section) is determined by its values** off the points with weights. -/
theorem fullEv_injective {q : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hq : Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q fun _ => 0) : q = 0 := by
  have hs : ∀ y ∉ W.pts, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y q.2 = -(D₀.fields 𝒜 h).X q.1 y := fun y hy => eq_neg_of_add_eq_zero_left (hq y hy)
  have hc : q.1 = 0 := funext fun x => by
    let D := D₀ x
    let F : ℝ × ℝ → ℝ × (ι → ℝ) := fun p => D.field 𝒜 (q.1 x) (X.polar D.φ p)
    let lim : ℝ → ℝ × (ι → ℝ) := fun t => ((q.1 x).1, (q.1 x).2 • deriv (fun t => Φ (D.q t)) t)
    have h1 : Tendsto (fun p => F p - lim p.2) (comap Prod.fst atTop) (𝓝 0) := tendsto_of_end le_rfl (W.w_pos m x) ((D.asy_field 𝒜 h (q.1 x)).cls 2 m)
    have hm := EndSystem.mem_maps.1 ((mem_secs _).1 (sev_mem (isMatched_mapBundle 𝒜 h) q.2)).1
    have h2 : Tendsto F (comap Prod.fst atTop) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have e1 : ∀ᶠ y in 𝓝 x.1, ‖sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y q.2‖ < ε := by
        have e2 := (hm.1.norm.tendsto x.1)
        rw [show ‖sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m x.1 q.2‖ = 0 by rw [hm.2.1 x.1 x.2, norm_zero]] at e2
        exact e2.eventually (gt_mem_nhds hε)
      obtain ⟨s, hs'⟩ := D.end_.hol.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x.1).and (nhdsWithin_le_nhds (e1.and (D₀.fields_near 𝒜 h q.1 x))))
      refine mem_comap.2 ⟨Ici s, Ici_mem_atTop s, fun p hp => ?_⟩
      obtain ⟨-, b1, b2, b3⟩ := hs' p hp
      change dist (F p) 0 < ε
      rw [dist_zero_right, show F p = (D₀.fields 𝒜 h).X q.1 (X.polar D.φ p) from b3.symm, ← norm_neg, ← hs _ b1]; exact b2
    have h3 : ∀ t, lim t = 0 := fun t => by
      have e1 : Tendsto (fun p : ℝ × ℝ => lim p.2) (comap Prod.fst atTop) (𝓝 0) := by
        have := h2.sub h1
        rw [sub_zero] at this
        exact this.congr fun p => sub_sub_cancel _ _
      have e2 : Tendsto (fun s : ℝ => (s, t)) atTop (comap Prod.fst atTop) := tendsto_comap_iff.2 tendsto_id
      exact tendsto_nhds_unique tendsto_const_nhds (e1.comp e2)
    have h4 : ((q.1 x).1, (q.1 x).2 • deriv (fun t => Φ (D.q t)) 0) = ((0 : ℝ), (0 : ι → ℝ)) := h3 0
    obtain ⟨b1, b2⟩ := Prod.mk.inj h4
    exact Prod.ext b1 ((smul_eq_zero.1 b2).resolve_right (deriv_loop_ne (𝒜 := 𝒜) ho x 0))
  refine Prod.ext hc (BunMap.sev_ext fun y hy => ?_)
  rw [hs y hy, hc, map_zero]
  exact neg_zero.trans (map_zero (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y)).symm

variable {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N)

include ho in
/-- **Uniqueness.** Two elements of `{e = 0}`, of which one is obtained from the other by moving points, are equal, if there are no holomorphic vector fields which vanish on `Z₀` and at the points with constraints. -/
theorem IsMoved.eq (hZ : Z₂ = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z₂ = ⊥) (ht : 𝒦.IsTransversal Φ a u) {w w' : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (h1 : 𝒦.conV 𝒜 h D₀ hℓ m V₂ w = 0) (h2 : 𝒦.conV 𝒜 h D₀ hℓ m V₂ w' = 0)
    (hw : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₂ Z₀ w w') : w = w' := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := hw
  have h3 : ∀ p, Y (𝒦.pt p) = 0 := fun p => by
    have e1 : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (w'.2 - w.2) = 0 := by
      rw [map_sub, show 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w'.2 = 0 from h2, show 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2 = 0 from h1, sub_zero]
    have e2 := congrFun ((a4.con 𝒦).symm.trans e1) p
    rw [𝒦.conF_correct] at e2
    exact (ht p).1 (e2.trans (map_zero (𝒦.tan Φ a u p)).symm)
  have h4 : ∀ x ∈ Z₂, Y x = 0 := fun x hx => by
    rw [hZ] at hx
    rcases hx with hx | ⟨p, rfl⟩
    · exact a2 x hx
    · exact h3 p
  have h5 : General.H1.mk X.j Z₂ ((Complex.I / 2) • (𝒱₂.A w.1 - 𝒱₂.A w'.1)) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨Y, ⟨a1, h4⟩, a3⟩
  have h6 : w.1 = w'.1 := 𝒱₂.cls.injective (by
    rw [DomainVar.mk_smul, DomainVar.mk_sub] at h5
    have := (smul_eq_zero.1 h5).resolve_left (div_ne_zero Complex.I_ne_zero two_ne_zero)
    exact sub_eq_zero.1 this)
  have h7 : Y = 0 := by
    rw [h6, sub_self, smul_zero] at a3
    have e1 : Y ∈ holFields X.j Z₂ := ⟨⟨a1, h4⟩, a3⟩
    rw [hol] at e1; exact (Submodule.mem_bot ℝ).1 e1
  refine Prod.ext h6 (sub_eq_zero.1 (fullEv_injective (D₀ := D₀) ho fun y hy => ?_)).symm
  rw [a4 y hy, h7]
  have e1 := moved_sub (𝓁 := 𝓁) (Φ := Φ) (a := a) (u := u) (fun _ => 0) (fun _ => 0) y
  simp only [sub_self] at e1; exact e1

end Moved

/-! ## 4. The comparison -/

section Compare

variable {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P₁ P₂ : Type} [Fintype P₁] [Fintype P₂] {N₁ : P₁ → Type} [∀ p, NormedAddCommGroup (N₁ p)] [∀ p, NormedSpace ℝ (N₁ p)] [∀ p, FiniteDimensional ℝ (N₁ p)] [∀ p, CompleteSpace (N₁ p)]
  {N₂ : P₂ → Type} [∀ p, NormedAddCommGroup (N₂ p)] [∀ p, NormedSpace ℝ (N₂ p)] [∀ p, FiniteDimensional ℝ (N₂ p)] [∀ p, CompleteSpace (N₂ p)] (𝒦₁ : PointCon 𝓁 ι P₁ N₁) (𝒦₂ : PointCon 𝓁 ι P₂ N₂)

/-- The order of the two sets of constraints does not matter: all spaces are complex. -/
theorem conOr_swap (ht₁ : 𝒦₁.IsTransversal Φ a u) (ht₂ : 𝒦₂.IsTransversal Φ a u) :
    conjOr (ContinuousLinearEquiv.prodComm ℝ (∀ p, N₂ p) (∀ p, N₁ p)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (𝒦₂.conOr ht₂) (𝒦₁.conOr ht₁)) = sumK (𝒦₁.conOr ht₁) (𝒦₂.conOr ht₂) := by
  rw [PointCon.conOr, PointCon.conOr, ← conjOr_sumK, ← conjOr_sumK, sumK_vcx, sumK_vcx]
  rw [← conjOr_vcx (prodJ_sq' (tanRot_sq 𝒦₂.pt) (tanRot_sq 𝒦₁.pt)) (prodJ_sq' (tanRot_sq 𝒦₁.pt) (tanRot_sq 𝒦₂.pt)) (ContinuousLinearEquiv.prodComm ℝ (P₂ → E2) (P₁ → E2)) (fun _ => rfl) (zK_equiv _)]
  have h1 : ∀ v, (zK ((∀ p, N₁ p) × (∀ p, N₂ p))).1 (((𝒦₂.tanE ht₂).prodCongr (𝒦₁.tanE ht₁)).trans (ContinuousLinearEquiv.prodComm ℝ (∀ p, N₂ p) (∀ p, N₁ p)) v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK ((P₂ → E2) × (P₁ → E2))).1 v) := fun _ => rfl
  rw [conjOr_conjOr_congr _ _ h1 (fun _ => rfl) (fun _ => rfl), conjOr_conjOr_congr _ _ h1 (fun _ => rfl) (fun _ => rfl)]

variable {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  (𝒱₁ : DomainVar X.j Z₁ V₁) (𝒱₂ : DomainVar X.j Z₂ V₂)

include 𝒱₁ 𝒱₂ ho in
/-- **The constraints at the additional points and at the old points together are onto.** -/
theorem conV₂_surjective [Nonempty X.S] (hJ : IsHolAmb W 𝒜 a u) (hW : W.pts ⊆ Z₁) (hW' : W.pts ⊆ Z₂) (hZ : Z₁.Finite) (hZ' : Z₂ = Z₁ ∪ range 𝒦₂.pt) (hP : ∀ p, 𝒦₁.pt p ∈ Z₁) (hP' : ∀ p, 𝒦₂.pt p ∉ Z₁) (hol : holFields X.j Z₁ = ⊥)
    (ht : 𝒦₁.IsTransversal Φ a u) (ht' : 𝒦₂.IsTransversal Φ a u) : Surjective (conV₂ (V' := V₂) 𝒜 h D₀ hℓ m 𝒦₁ 𝒦₂) := fun n => by
  obtain ⟨Y, hY, hY'⟩ := DomainVar.exists_fields (X := X.conn) (k := X.j) 𝒱₁ 𝒱₂ (pt := 𝒦₂.pt) hZ hZ' 𝒦₂.inj hP'
  obtain ⟨hbij, -⟩ := hY' hol
  obtain ⟨C, -, hC2, hC3, -⟩ := exists_moveCol 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒱₂ 𝒦₁ 𝒦₂ hJ hW hW' (hZ' ▸ subset_union_left) Y hY hP
  obtain ⟨⟨v₀, q⟩, hq⟩ := 𝒦₁.conV_surjective (V := V₂) 𝒜 h D₀ hℓ m ht n.2
  have hq' : 𝒦₁.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q = n.2 := hq
  choose t ht₂ using fun p => (ht' p).2 (n.1 p - 𝒦₂.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q p)
  obtain ⟨v, hv⟩ := hbij.2 fun p => -((2 : ℝ) • X.j.J (𝒦₂.pt p) (t p))
  refine ⟨(0, q + C v), Prod.ext (funext fun p => ?_) ?_⟩
  · change 𝒦₂.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (q + C v) p = n.1 p
    have e1 : Y v (𝒦₂.pt p) = -((2 : ℝ) • X.j.J (𝒦₂.pt p) (t p)) := congrFun hv p
    have e2 : (1 / 2 : ℝ) • X.j.J (𝒦₂.pt p) (Y v (𝒦₂.pt p)) = t p := by
      have e3 : X.j.J (𝒦₂.pt p) (X.j.J (𝒦₂.pt p) (t p)) = -t p := GWMemoir.General.J_J X.j (𝒦₂.pt p) (t p)
      rw [e1, map_neg, map_smul, e3, smul_neg, smul_neg, smul_neg, neg_neg, smul_smul]; norm_num
    have e4 : 𝒦₂.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (C v) p = n.1 p - 𝒦₂.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q p :=
      (hC3 v p).trans ((congrArg (fun w => 𝒦₂.L p (X.d (ambMap Φ a u) (𝒦₂.pt p) w)) e2).trans (ht₂ p))
    rw [map_add, Pi.add_apply, e4, add_sub_cancel]
  · change 𝒦₁.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (q + C v) = n.2
    rw [map_add, hC2, add_zero, hq']

variable {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- **Two disjoint sets of points.** The isomorphism `Θ : {e₁ = 0} ≃ {e₂ = 0}` takes one orientation to the other, for every orientation `o` of `D`; `Θ x` is obtained from `x` by moving points. -/
theorem floorOr_compare_disjoint [Nonempty X.S] (hJ : IsHolAmb W 𝒜 a u) (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) (hZ₁ : Z₁ = Z₀ ∪ range 𝒦₁.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP₁ : ∀ p, 𝒦₁.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀)
    (hd : ∀ p p', 𝒦₁.pt p ≠ 𝒦₂.pt p') (hol₁ : holFields X.j Z₁ = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) (ht₁ : 𝒦₁.IsTransversal Φ a u) (ht₂ : 𝒦₂.IsTransversal Φ a u) (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂)
    (c₁ : ConstraintCut (𝒦₁.conV 𝒜 h D₀ hℓ m V₁) X₁) (c₂ : ConstraintCut (𝒦₂.conV 𝒜 h D₀ hℓ m V₂) X₂) :
    ∃ (Θ : X₁ ≃L[ℝ] X₂) (hΘ : ∀ x, (c₂.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₂ hW₂) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((c₁.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₁ hW₁) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x)),
      (∀ x, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ (c₁.incl x) (c₂.incl (Θ x))) ∧
      ∀ o : Or (floorMapOp 𝒜 h ho D₀ hℓ m), conjOr Θ (ContinuousLinearEquiv.refl ℝ _) hΘ (floorOr 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ ht₁ c₁ o) = floorOr 𝒜 h ho D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₂ o := by
  have f₁ : Z₁.Finite := hZ₁ ▸ hZ₀.union (finite_range _)
  have f₂ : Z₂.Finite := hZ₂ ▸ hZ₀.union (finite_range _)
  have g₁ : ∀ p, 𝒦₁.pt p ∈ Z₁ := fun p => hZ₁ ▸ Or.inr ⟨p, rfl⟩
  have g₂ : ∀ p, 𝒦₂.pt p ∈ Z₂ := fun p => hZ₂ ▸ Or.inr ⟨p, rfl⟩
  have k₁ : ∀ p, 𝒦₁.pt p ∉ Z₂ := fun p hp => by
    rw [hZ₂] at hp
    rcases hp with hp | ⟨p', hp⟩
    · exact hP₁ p hp
    · exact hd p p' hp.symm
  have k₂ : ∀ p, 𝒦₂.pt p ∉ Z₁ := fun p hp => by
    rw [hZ₁] at hp
    rcases hp with hp | ⟨p', hp⟩
    · exact hP₂ p hp
    · exact hd p' p hp
  -- the union
  let Z := Z₁ ∪ range 𝒦₂.pt
  have hZ' : Z = Z₂ ∪ range 𝒦₁.pt := by
    change Z₁ ∪ range 𝒦₂.pt = _
    rw [hZ₁, hZ₂, union_assoc, union_assoc, union_comm (range 𝒦₁.pt)]
  have hWZ : W.pts ⊆ Z := hW₁.trans subset_union_left
  obtain ⟨d, ⟨𝒱⟩⟩ := exists_domainVar (X := X) (Z := Z) (f₁.union (finite_range _))
  obtain ⟨c, -⟩ := ConstraintCut.exists_ofKer (conV₂_surjective 𝒜 h ho D₀ hℓ m 𝒦₁ 𝒦₂ 𝒱₁ 𝒱 hJ hW₁ hWZ f₁ rfl g₁ k₂ hol₁ ht₁ ht₂)
  have he : ∀ w : EuclideanSpace ℝ (Fin d) × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ,
      conV₂ (V' := EuclideanSpace ℝ (Fin d)) 𝒜 h D₀ hℓ m 𝒦₂ 𝒦₁ (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) w.1, w.2) = ContinuousLinearEquiv.prodComm ℝ (∀ p, N₂ p) (∀ p, N₁ p) (conV₂ (V' := EuclideanSpace ℝ (Fin d)) 𝒜 h D₀ hℓ m 𝒦₁ 𝒦₂ w) := fun _ => rfl
  let c' := conjCut c (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) (ContinuousLinearEquiv.prodComm ℝ (∀ p, N₂ p) (∀ p, N₁ p)) he
  obtain ⟨-, Θ₁, hΘ₁, -, m₁, r₁⟩ := floorOr_points 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒱 𝒦₁ 𝒦₂ hJ hW₁ hWZ f₁ rfl g₁ k₂ hol₁ ht₁ ht₂ c₁ c
  obtain ⟨-, Θ₂, hΘ₂, -, m₂, r₂⟩ := floorOr_points 𝒜 h ho D₀ hℓ m 𝒱₂ 𝒱 𝒦₂ 𝒦₁ hJ hW₂ hWZ f₂ hZ' g₂ k₁ hol₂ ht₂ ht₁ c₂ c'
  have hB : ∀ v, varCol 𝒜 h ho D₀ hℓ m 𝒱 hWZ (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) v) = varCol 𝒜 h ho D₀ hℓ m 𝒱 hWZ v := fun _ => rfl
  let S := conjE c c' he
  have hS := conjE_op (D := floorMapOp 𝒜 h ho D₀ hℓ m) c c' he hB
  have hS' : ∀ x, c'.incl (S x) = c.incl x := fun x => incl_conjE c c' he x
  have r₃ : ∀ o, conjOr S (ContinuousLinearEquiv.refl ℝ _) hS (floorOr₂ 𝒜 h ho D₀ hℓ m 𝒱 𝒦₁ 𝒦₂ hWZ ht₁ ht₂ c o) = floorOr₂ 𝒜 h ho D₀ hℓ m 𝒱 𝒦₂ 𝒦₁ hWZ ht₂ ht₁ c' o := fun o => by
    have e := constrOr_conj (D := floorMapOp 𝒜 h ho D₀ hℓ m) c c' he hB (zK_equiv _) (zK_equiv _) (vcx 𝒱.rot_rot) (sumK (𝒦₂.conOr ht₂) (𝒦₁.conOr ht₁)) o
    rw [conjOr_refl, conOr_swap] at e
    exact e
  let Θ := Θ₁.symm.trans (S.trans Θ₂)
  have hΘ' : ∀ z, Θ (Θ₁ z) = Θ₂ (S z) := fun z => congrArg (fun x => Θ₂ (S x)) (Θ₁.symm_apply_apply z)
  have h12 : ∀ z, (c₂.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₂ hW₂) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 ((S.trans Θ₂) z) = ContinuousLinearEquiv.refl ℝ _ ((c.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hWZ) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 z) := fun z => (hΘ₂ (S z)).trans (hS z)
  have hΘ : ∀ x, (c₂.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₂ hW₂) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((c₁.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₁ hW₁) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x) := fun x => by
    obtain ⟨z, rfl⟩ := Θ₁.surjective x
    rw [hΘ₁ z]
    exact (congrArg (c₂.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₂ hW₂) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 (hΘ' z)).trans (h12 z)
  refine ⟨Θ, hΘ, fun x => ?_, fun o => ?_⟩
  · obtain ⟨z, rfl⟩ := Θ₁.surjective x
    have e1 := m₂ (S z)
    rw [hS'] at e1
    exact (congrArg (fun y => IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ (c₁.incl (Θ₁ z)) (c₂.incl y)) (hΘ' z)).mpr (((m₁ z).mono (hZ₁ ▸ subset_union_left)).sub (e1.mono (hZ₂ ▸ subset_union_left)))
  · rw [← r₁ o, ← r₂ o, ← r₃ o, conjOr_conjOr_congr hΘ₁ hΘ h12 hΘ' (fun _ => rfl), conjOr_conjOr_congr hS hΘ₂ h12 (fun _ => rfl) (fun _ => rfl)]

end Compare

end SFT
