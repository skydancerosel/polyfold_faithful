import SFT.Building.BuildingLinearized

/-!
# Sections with asymptotic constants, given by their values

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 11.1.

The domain of the linearized operator of a floor is `C × sec`, `C` the asymptotic constants at the punctures. The pair `(c, x)` stands for the section `x + X_c`. In this file a smooth section
`ξ` is recognized as an element of `C × sec` by its limits at the punctures and at the nodal points.

* `fullEv y`: the value of `(c, x)` at `y`, a continuous linear map.
* `Reps q ξ`: the pair `q` stands for `ξ`: the values are equal off the points with weights. `Reps.crFull`: the operator applied to `q` is `cr ξ`.
* `exists_sec_of_smooth`: a smooth section which decays at the punctures and has limits at the nodal points, the same at the two points of a pair, is an element of `sec`, on every level.
* **`exists_reps_map`**: for the bundle of a map, a smooth section with the limit `(b_x, λ_x (Φ ∘ q_x)')` at every puncture `x` has a representative with the constants `(b_x, λ_x)`.
* `exists_bump`: sections with a prescribed value at one point and support in a given neighbourhood.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {ℓ m : ℕ}

/-! ## 1. The values of a section with constants -/

section Values

variable (hB : B.IsMatched) (Z : B.EndFields A C) (hℓ : 2 ≤ ℓ) (m)

/-- **The value of `(c, x)` at `y`** is `x (y) + X_c (y)`. -/
def fullEv (y : X.S) : (C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] F :=
  sev hB (hℓ.trans (Nat.le_succ ℓ)) m y ∘L .snd ℝ C _ + LinearMap.toContinuousLinearMap ((LinearMap.proj y : (X.S → F) →ₗ[ℝ] F) ∘ₗ Z.X) ∘L .fst ℝ C _

theorem fullEv_apply (y : X.S) (q : C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) : fullEv m hB Z hℓ y q = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y q.2 + Z.X q.1 y := rfl

/-- **`(c, x)` stands for the section `ξ`**, off the points with weights. -/
def Reps (q : C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (ξ : X.S → F) : Prop := ∀ y ∉ W.pts, fullEv m hB Z hℓ y q = ξ y

variable {m hB Z hℓ}

theorem Reps.add {q q' : C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {ξ ξ' : X.S → F} (h : Reps m hB Z hℓ q ξ) (h' : Reps m hB Z hℓ q' ξ') : Reps m hB Z hℓ (q + q') fun y => ξ y + ξ' y :=
  fun y hy => by rw [map_add, h y hy, h' y hy]

theorem Reps.smul {q : C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {ξ : X.S → F} (h : Reps m hB Z hℓ q ξ) (r : ℝ) : Reps m hB Z hℓ (r • q) fun y => r • ξ y :=
  fun y hy => by rw [map_smul, h y hy]

theorem Reps.zero : Reps m hB Z hℓ 0 fun _ => 0 := fun y _ => map_zero _

/-- The expression `cr` depends only on the values off the points with weights. -/
theorem cr_congr_off {ξ ξ' : X.S → F} (h : ∀ y ∉ W.pts, ξ y = ξ' y) : B.cr A ξ = B.cr A ξ' := funext fun y => by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt _ _ hy, cr_pt _ _ hy]
  · have h1 : ξ =ᶠ[𝓝 y] ξ' := (EndSystem.eventually_notMem hy).mono h
    ext1 v
    rw [cr_off _ _ hy, cr_off _ _ hy, _root_.add_apply, _root_.add_apply, dbar_apply _ _ hy, dbar_apply _ _ hy, NodedSurface.d, NodedSurface.d, h1.mfderiv_eq, h y hy]

/-- **The operator applied to a representative of `ξ`** is `½ (P ∇ξ + K ∇ξ j) + A ξ`. -/
theorem Reps.crFull {q : C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {ξ : X.S → F} (h : Reps m hB Z hℓ q ξ) (hA : B.IsZeroOrder A) (y : X.S) :
    B.ev hℓ m y (Z.crFull hB hA hℓ m q) = B.cr A ξ y :=
  (Z.crFull_ev hB hA hℓ m q.1 q.2 y).trans (congrFun (cr_congr_off h) y)

end Values

/-! ## 2. Smooth sections as elements of the space -/

/-- **Smooth sections which decay at the punctures**, and have limits at the nodal points which agree in pairs, are elements of `sec`. -/
theorem exists_sec_of_smooth (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) {h : X.S → F} (h1 : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ h y) (h2 : ∀ y ∉ W.pts, B.P y (h y) = h y) (h3 : ∀ x ∈ W.Γ, h x = 0)
    (h4 : ∀ x y, s(x, y) ∈ W.D → h x = h y) (h5 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ ∀ k m, P1WiEnd k (W.w m x) fun p => h (X.polar φ p) - h x) (m : ℕ) :
    ∃ v : (sec hB ℓ hℓ) m, ∀ y, sev hB hℓ m y v = h y := by
  have c1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => h (X.polar φ p)) (h x) := fun x hx => by
    obtain ⟨φ, a1, a2⟩ := h5 x hx
    exact ⟨φ, a1, a2 _ m⟩
  have c2 : ∀ x ∉ W.pts, SobInvHloc (ℓ + m) h x := fun x hx => hloc_of_contMDiff _ ((EndSystem.eventually_notMem hx).mono h1)
  exact exists_sec hB ⟨EndSystem.mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ c1 c2, h3, h4, c1, c2⟩, h2⟩

/-- **A section with a prescribed value at the point `z`**, and support in a given neighbourhood of `z`. -/
theorem exists_bump (hB : B.IsMatched) (Z : B.EndFields A C) (hℓ : 2 ≤ ℓ) (m : ℕ) {z : X.S} (hz : z ∉ W.pts) {U : Set X.S} (hU : U ∈ 𝓝 z) {w : F} (hw : B.P z w = w) :
    ∃ q : C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, fullEv m hB Z hℓ z q = w ∧ ∀ y ∉ U, fullEv m hB Z hℓ y q = 0 := by
  have h0 : U ∩ W.ptsᶜ ∈ 𝓝 z := inter_mem hU (W.finite_pts.isClosed.isOpen_compl.mem_nhds hz)
  obtain ⟨V, h1, h2, h3⟩ := exists_mem_nhds_isClosed_subset h0
  obtain ⟨χ, a1, a2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E2) (n := ⊤) (isOpen_interior (s := V)).isClosed_compl
    (isClosed_singleton (x := z)) (disjoint_left.2 fun x hx hx' => hx (by rw [hx']; exact mem_interior_iff_mem_nhds.2 h1))
  have hs : tsupport χ ⊆ U ∩ W.ptsᶜ := (closure_minimal (fun y hy => by
    by_contra h4
    exact hy (a1 fun h5 => h4 (interior_subset h5))) h2).trans h3
  have h0' : ∀ y, y ∉ U ∩ W.ptsᶜ → χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h' => hy (hs h')
  let g : X.S → F := fun y => χ y • B.P y w
  have g0 : ∀ y ∈ W.pts, g y = 0 := fun y hy => by simp only [g]; rw [h0' y fun h' => h'.2 hy, zero_smul]
  obtain ⟨v, hv⟩ := exists_sec_of_smooth (h := g) hB (hℓ.trans (Nat.le_succ ℓ)) (fun y hy => (χ.contMDiff y).smul ((B.P_coeff.smooth y hy).clm_apply contMDiffAt_const))
    (fun y hy => by simp only [g, map_smul, B.P_P y hy]) (fun x hx => g0 x (Or.inl hx)) (fun x y hxy => by rw [g0 x (EndSystem.mem_pts_left W hxy), g0 y (EndSystem.mem_pts_right W hxy)])
    (fun x hx => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      have h5 : (tsupport χ)ᶜ ∈ 𝓝 x := (isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => (hs h').2 hx
      obtain ⟨s, h6⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds h5)
      refine ⟨φ, hφ, fun k m => (end_zero (W.w_nonneg m x)).congr (s₁ := s) fun p hp => ?_⟩
      have h7 : χ (X.polar φ p) = 0 := image_eq_zero_of_notMem_tsupport (h6 p hp).2
      simp only [g, h7, zero_smul, h0' x fun h' => h'.2 hx, sub_zero]) m
  refine ⟨(0, v), ?_, fun y hy => ?_⟩
  · rw [fullEv_apply, hv, map_zero, Pi.zero_apply, add_zero]
    simp only [g]
    rw [show χ z = 1 from a2 rfl, one_smul, hw]
  · rw [fullEv_apply, hv, map_zero, Pi.zero_apply, add_zero]
    simp only [g]
    rw [h0' y fun h' => hy h'.1, zero_smul]

end SFT.EndSystem.EndBundle

namespace SFT

open EndSystem.EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} {ℓ : ℕ}

/-! ## 3. Sections of the bundle of a map with limits at the punctures -/

/-- **A smooth section with limits**: at the puncture `x` it tends to `(b, λ (Φ ∘ q_x)')`, `c x = (b, λ)`; at the nodal points it has limits which agree in pairs. -/
structure HasLimits (D : PunctChoice W J a u) (c : W.Γ → ℝ × ℝ) (ξ : X.S → ℝ × (ι → ℝ)) : Prop where
  smooth : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ ξ y
  proj : ∀ y ∉ W.pts, 𝒜.aP (Φ (u y)) (ξ y) = ξ y
  punct : ∀ x : W.Γ, ∀ k m, P1WiEnd k (W.w m x) fun p => ξ (X.polar (D x).φ p) - ((c x).1, (c x).2 • deriv (fun t => Φ ((D x).q t)) p.2)
  node : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, P1WiEnd k (W.w m x) fun p => ξ (X.polar φ p) - ξ x
  pair : ∀ x y, s(x, y) ∈ W.D → ξ x = ξ y

/-- Near the points with weights which are not punctures the fields of the constants are zero. -/
theorem PunctChoice.fields_off (D : PunctChoice W J a u) [Fintype W.Γ] (h : W.IsSmoothCylMap J.Jtilde a u) (z : W.Γ → ℝ × ℝ) {x : X.S} (hx : x ∈ W.pts) (hΓ : x ∉ W.Γ) :
    ∀ᶠ y in 𝓝 x, (D.fields 𝒜 h).X z y = 0 := by
  have h2 : ∀ᶠ y in 𝓝 x, ∀ x' : W.Γ, (D x').χ y = 0 := eventually_all.2 fun x' => (D x').off x hx fun h' => hΓ (h' ▸ x'.2)
  filter_upwards [h2] with y hy
  change ((∑ i, ((D i).fields 𝒜 h (Or.inl i.2)).X ∘ₗ LinearMap.proj i : (W.Γ → ℝ × ℝ) →ₗ[ℝ] X.S → ℝ × (ι → ℝ)) z) y = 0
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_eq_zero fun x' _ => ?_
  change (D x').field 𝒜 (z x') y = 0
  rw [PunctData.field, hy, zero_smul]

/-- **A smooth section with limits is an element of the domain of the operator**, on every level, with its limits as constants. -/
theorem exists_reps_map [Fintype W.Γ] (h : W.IsSmoothCylMap J.Jtilde a u) (D : PunctChoice W J a u) {c : W.Γ → ℝ × ℝ} {ξ : X.S → ℝ × (ι → ℝ)} (hξ : HasLimits 𝒜 D c ξ) (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ q : (W.Γ → ℝ × ℝ) × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, q.1 = c ∧ Reps m (isMatched_mapBundle 𝒜 h) (D.fields 𝒜 h) hℓ q ξ := by
  classical
  let Z := D.fields 𝒜 h
  let g : X.S → ℝ × (ι → ℝ) := fun y => if y ∈ W.Γ then 0 else ξ y - Z.X c y
  have g1 : ∀ y ∉ W.pts, g y = ξ y - Z.X c y := fun y hy => if_neg fun h' => hy (Or.inl h')
  have g2 : ∀ x ∈ W.pts, x ∉ W.Γ → g x = ξ x := fun x hx hΓ => by
    simp only [g]; rw [if_neg hΓ, (D.fields_off 𝒜 h c hx hΓ).self_of_nhds, sub_zero]
  have hD : ∀ x y, s(x, y) ∈ W.D → x ∉ W.Γ ∧ y ∉ W.Γ := fun x y hxy => ⟨W.disj _ hxy x (Sym2.mem_mk_left _ _), W.disj _ hxy y (Sym2.mem_mk_right _ _)⟩
  obtain ⟨v, hv⟩ := exists_sec_of_smooth (B := mapBundle 𝒜 h) (h := g) (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ))
    (fun y hy => by
      refine ((hξ.smooth y hy).sub (Z.smooth c y hy)).congr_of_eventuallyEq ?_
      filter_upwards [EndSystem.eventually_notMem hy] with y' hy' using g1 y' hy')
    (fun y hy => by rw [g1 y hy, map_sub, Z.proj c y hy, mapBundle_P, hξ.proj y hy])
    (fun x hx => if_pos hx)
    (fun x y hxy => by rw [g2 x (EndSystem.mem_pts_left W hxy) (hD x y hxy).1, g2 y (EndSystem.mem_pts_right W hxy) (hD x y hxy).2, hξ.pair x y hxy])
    (fun x hx => by
      by_cases hΓ : x ∈ W.Γ
      · refine ⟨(D ⟨x, hΓ⟩).φ, (D ⟨x, hΓ⟩).end_.hol, fun k m => ?_⟩
        have e1 := hξ.punct ⟨x, hΓ⟩ k m
        have e2 := ((D ⟨x, hΓ⟩).asy_field 𝒜 h (c ⟨x, hΓ⟩)).cls k m
        obtain ⟨s, hs⟩ := (D ⟨x, hΓ⟩).end_.hol.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and (nhdsWithin_le_nhds (D.fields_near 𝒜 h c ⟨x, hΓ⟩)))
        refine (e1.add (e2.clm (-ContinuousLinearMap.id ℝ (ℝ × (ι → ℝ))))).congr (s₁ := s) fun p hp => ?_
        obtain ⟨-, b1, b2⟩ := hs p hp
        rw [g1 _ b1, show g x = 0 from if_pos hΓ, b2]
        rw [_root_.neg_apply, ContinuousLinearMap.id_apply]
        abel
      · obtain ⟨φ, hφ, e1⟩ := hξ.node x hx hΓ
        refine ⟨φ, hφ, fun k m => ?_⟩
        obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and (nhdsWithin_le_nhds (D.fields_off 𝒜 h c hx hΓ)))
        refine (e1 k m).congr (s₁ := s) fun p hp => ?_
        obtain ⟨-, b1, b2⟩ := hs p hp
        rw [g1 _ b1, g2 x hx hΓ, b2, sub_zero]) m
  refine ⟨(c, v), rfl, fun y hy => ?_⟩
  rw [fullEv_apply, hv, g1 y hy, sub_add_cancel]

/-! ## 4. The shift of a set of components -/

/-- **`∂_a` on a set of components.** `S` is open and closed, and contains with one point of a pair of nodal points also the other; the section is `(1, 0)` on `S` and `0` on the complement. -/
def shiftOn (ι : Type) (S : Set X.S) (y : X.S) : ℝ × (ι → ℝ) := open Classical in if y ∈ S then (1, 0) else 0

lemma shiftOn_mem {S : Set X.S} {y : X.S} (hy : y ∈ S) : shiftOn ι S y = (1, 0) := if_pos hy
lemma shiftOn_notMem {S : Set X.S} {y : X.S} (hy : y ∉ S) : shiftOn ι S y = 0 := if_neg hy

/-- It is locally constant. -/
theorem shiftOn_eventually {S : Set X.S} (hS : IsClopen S) (x : X.S) : ∀ᶠ y in 𝓝 x, shiftOn ι S y = shiftOn ι S x := by
  by_cases hx : x ∈ S
  · filter_upwards [hS.isOpen.mem_nhds hx] with y hy; rw [shiftOn_mem hy, shiftOn_mem hx]
  · filter_upwards [hS.compl.isOpen.mem_nhds hx] with y hy; rw [shiftOn_notMem hy, shiftOn_notMem hx]

open Classical in
/-- The constants of `shiftOn`: `(1, 0)` at the punctures in `S`. -/
def shiftConst (W : EndSystem X) (S : Set X.S) (x : W.Γ) : ℝ × ℝ := if x.1 ∈ S then (1, 0) else 0

theorem aP_one (v : ι → ℝ) (r : ℝ) : 𝒜.aP v (r, 0) = (r, 0) := by rw [Ambient.aP, idProd_apply, map_zero]

theorem hasLimits_shiftOn (h : W.IsSmoothCylMap J.Jtilde a u) (D : PunctChoice W J a u) {S : Set X.S} (hS : IsClopen S) (hp : ∀ x y, s(x, y) ∈ W.D → (x ∈ S ↔ y ∈ S)) :
    HasLimits 𝒜 D (shiftConst W S) (shiftOn ι S) where
  smooth y _ := contMDiffAt_const.congr_of_eventuallyEq (shiftOn_eventually hS y)
  proj y _ := by
    by_cases hy : y ∈ S
    · rw [shiftOn_mem hy]; exact aP_one 𝒜 _ _
    · rw [shiftOn_notMem hy, map_zero]
  punct x k m := by
    obtain ⟨s, hs⟩ := (D x).end_.hol.exists_polar_mem (nhdsWithin_le_nhds (shiftOn_eventually (ι := ι) hS x.1))
    refine (end_zero (W.w_nonneg m x)).congr (s₁ := s) fun p hp => ?_
    rw [show shiftOn ι S (X.polar (D x).φ p) = shiftOn ι S x.1 from (hs p hp).2]
    by_cases hx : x.1 ∈ S
    · rw [shiftOn_mem hx, shiftConst, if_pos hx, zero_smul]; exact (sub_self _).symm
    · rw [shiftOn_notMem hx, shiftConst, if_neg hx]
      simp only [Prod.fst_zero, Prod.snd_zero, zero_smul]; exact (sub_self _).symm
  node x _ _ := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds (shiftOn_eventually (ι := ι) hS x))
    refine ⟨φ, hφ, fun k m => (end_zero (W.w_nonneg m x)).congr (s₁ := s) fun p hp => ?_⟩
    rw [show shiftOn ι S (X.polar φ p) = shiftOn ι S x from (hs p hp).2, sub_self]
  pair x y hxy := by
    by_cases hx : x ∈ S
    · rw [shiftOn_mem hx, shiftOn_mem ((hp x y hxy).1 hx)]
    · rw [shiftOn_notMem hx, shiftOn_notMem fun h' => hx ((hp x y hxy).2 h')]

/-- The term of order zero is zero on `∂_a`: `P` and `J̃` do not depend on the `ℝ`-coordinate. -/
theorem zA_one (v : ι → ℝ) (w : ℝ × (ι → ℝ)) (r : ℝ) : 𝒜.zA v w (r, 0) = 0 := by
  have h1 : 𝒜.dP v w (r, 0) = 0 := by
    have h2 := (𝒜.hasFDerivAt_aP v).clm_apply (hasFDerivAt_const ((r, 0) : ℝ × (ι → ℝ)) v)
    have h3 : (fun v' => 𝒜.aP v' ((r, 0) : ℝ × (ι → ℝ))) = fun _ => (r, 0) := funext fun v' => aP_one 𝒜 v' r
    rw [h3] at h2
    have h4 := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) => T w.2) (h2.unique (hasFDerivAt_const _ v))
    rw [𝒜.dP_apply]; simpa using h4
  rw [𝒜.zA_apply, h1, 𝒜.dA_apply]
  simp

/-- **The operator is zero on `∂_a`.** The map need not be holomorphic. -/
theorem cr_shiftOn (h : W.IsSmoothCylMap J.Jtilde a u) {S : Set X.S} (hS : IsClopen S) : (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (shiftOn ι S) = 0 := funext fun y => by
  by_cases hy : y ∈ W.pts
  · exact cr_pt _ _ hy
  have e := shiftOn_eventually (ι := ι) hS y
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (shiftOn ι S) y := contMDiffAt_const.congr_of_eventuallyEq e
  have hd : X.d (shiftOn ι S) y = 0 := by rw [NodedSurface.d, Filter.EventuallyEq.mfderiv_eq e]; exact mfderiv_const
  have hP : ∀ z, 𝒜.aP (Φ (u z)) (shiftOn ι S z) = shiftOn ι S z := fun z => by
    by_cases hz : z ∈ S
    · rw [shiftOn_mem hz]; exact aP_one 𝒜 _ _
    · rw [shiftOn_notMem hz, map_zero]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, shiftOn ι S y = (r, 0) := by
    by_cases hz : y ∈ S
    · exact ⟨1, shiftOn_mem hz⟩
    · exact ⟨0, shiftOn_notMem hz⟩
  ext1 v
  have h1 := linExpr_eq 𝒜 h hy (hs.mdifferentiableAt (by simp)) (Eventually.of_forall hP) v
  rw [hr, zA_one, smul_zero, add_zero, linExpr, hd, hr, 𝒜.dA_apply] at h1
  rw [cr_off _ _ hy, _root_.add_apply, ← h1, mapTerm_apply, hr, Ambient.zB, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, zA_one, zA_one]
  simp

end SFT
