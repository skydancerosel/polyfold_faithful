import SFT.Building.IndexAdd

/-!
# The index of a building is the sum over the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, Definitions 3.1, 3.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*,
Proposition 1.7.1. At a building the punctures are the free punctures and both points of the interface pairs.

* `OrbitEndAt.exists_rotate`: an end can be read with any parametrization of its orbit.
* `OrbitData.exists_matched`: trivializations at the punctures which depend only on the orbit.
* `EndSystem.Partition.ofMap`: the partition by the values of a locally constant map; `EndSystem.Partition.components`, `Building.floors`: the partitions into components and into floors.
* **`Building.index_floors`**: the index of the linearized operator is the sum over the floors; **`Building.c1_floors`**: so is `c₁`.
* `Building.sgn_pos`, `Building.sgn_neg`, `Building.orbit_eq`: the signs and the orbits at the punctures; **`Building.sum_mu`**: the indices of the orbits at the interfaces cancel.
* **`Building.sum_index_floors`**: the sum over the floors, minus `2` for every interface pair, is `n χ - (n - 1) (#Γ₊ + #Γ₋) + Σ_{Γ₊} μ(P_x) - Σ_{Γ₋} μ(P_x) + 2 c₁`, where `χ` is the
  Euler characteristic of the surface without the nodal points, which does not change under gluing, and `Γ±` are the free punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. Matched trivializations -/

section Matched

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-- **An end over `P` can be read with any parametrization of `P`**, after a rotation of the coordinate. -/
theorem OrbitEndAt.exists_rotate {φ : OpenPartialHomeomorph X.S ℂ} {ε c : ℝ} {P : PeriodicOrbit E Q} {γ γ₁ : EmbeddedLoop E Q} (h : OrbitEndAt W J a u x φ ε c P γ) (h₁ : γ₁ ∈ P.reps) :
    ∃ φ', OrbitEndAt W J a u x φ' ε c P γ₁ := by
  obtain ⟨θ, hθ⟩ := (P.mem_reps_iff h.mem).1 h₁
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hk : (P.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.one_le; omega)
  have hε := h.sign.mul_self
  let τ : ℝ := ε * r / P.k
  have hτ : ε * P.k * τ = r := by
    simp only [τ]; field_simp; linear_combination r * hε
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
        have h10 : ε * P.k * z.im - r = -(ε * P.k * N) := by rw [h7]; linear_combination hτ
        refine sub_eq_zero.1 ((AddCircle.coe_sub _ _ _).symm.trans ?_)
        rw [h10, AddCircle.coe_eq_zero_iff]
        rcases h.sign with he | he
        · exact ⟨-(P.k * N), by rw [he, zsmul_one]; push_cast; ring⟩
        · exact ⟨P.k * N, by rw [he, zsmul_one]; push_cast; ring⟩
      rw [h9]
    rw [h6, mul_zero, add_zero, h8] at h3
    exact h3
  have e : ∀ t : ℝ, γ₁.1 ((ε * P.k * t : ℝ) : S¹) = γ.1 ((ε * P.k * (t + τ) : ℝ) : S¹) := fun t => by
    rw [hθ, mul_add, hτ, AddCircle.coe_add]
  have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + τ := contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  have e' : (fun t : ℝ => γ₁.1 ((ε * P.k * t : ℝ) : S¹)) = (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) ∘ fun t => t + τ := funext e
  refine ⟨NodedSurface.mulChart μ φ, h.sign, h.reeb, h₁, h.adm, hφ', ?_, fun t => ?_, fun t => ?_, fun k m => ?_, fun f hf k m => ?_⟩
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

/-- **Trivializations which depend only on the orbit**: they exist for every map with ends over periodic orbits. -/
theorem OrbitData.exists_matched (ho : HasOrbitEnds W J a u) : ∃ 𝒪 : OrbitData W J a u, ∀ x y, 𝒪.P x = 𝒪.P y → 𝒪.ψ x = 𝒪.ψ y := by
  classical
  choose φ ε c P γ h using fun x : W.Γ => ho x.1 x.2
  choose γ₀ hγ₀ using fun P : PeriodicOrbit E Q => P.reps_nonempty
  have hψ : ∀ P : PeriodicOrbit E Q, IsReebOrbit H P → ∃ ψ : SpecialCoord J (stdCS (n - 1)), ψ.loop = (γ₀ P).1 := fun P hP => lemma_18_13_std (J := J) hP (γ₀ P) (hγ₀ P)
  choose φ' h' using fun x => (h x).exists_rotate (hγ₀ (P x))
  refine ⟨⟨φ', ε, c, P, fun x => γ₀ (P x), h', fun x => (hψ (P x) (h x).reeb).choose, fun x => (hψ (P x) (h x).reeb).choose_spec⟩, fun x y e => ?_⟩
  have key : ∀ (P₁ P₂ : PeriodicOrbit E Q) (_ : P₁ = P₂) (h₁ : IsReebOrbit H P₁) (h₂ : IsReebOrbit H P₂), (hψ P₁ h₁).choose = (hψ P₂ h₂).choose := by
    rintro P₁ _ rfl _ _; rfl
  exact key _ _ e (h x).reeb (h y).reeb

/-- The index depends only on the orbit and the trivialization. -/
lemma OrbitData.mu_congr (𝒪 : OrbitData W J a u) {x y : W.Γ} (h1 : 𝒪.P x = 𝒪.P y) (h2 : 𝒪.ψ x = 𝒪.ψ y) : 𝒪.mu x = 𝒪.mu y := by
  have key : ∀ (P₁ P₂ : PeriodicOrbit E Q) (ψ₁ ψ₂ : SpecialCoord J (stdCS (n - 1))) (_ : P₁ = P₂) (_ : ψ₁ = ψ₂) (a1 : IsReebOrbit H P₁) (a2 : IsReebOrbit H P₂) (b1 : ψ₁.IsFor P₁) (b2 : ψ₂.IsFor P₂)
      (c1 : P₁.IsNondegenerate H) (c2 : P₂.IsNondegenerate H), orbitIndex a1 b1 c1 = orbitIndex a2 b2 c2 := by
    rintro P₁ _ ψ₁ _ rfl rfl _ _ _ _ _ _; rfl
  exact key _ _ _ _ h1 h2 _ _ _ _ _ _

end Matched

/-! ## 2. The floors -/

/-- Every nodal pair has two points. -/
theorem ncard_nodalPts_eq (X : NodedSurface) : X.nodalPts.ncard = 2 * X.nodes.ncard := by
  classical
  have h1 : X.nodalPts = ((X.finite_nodes.toFinset.biUnion fun p => p.toFinset : Finset X.S) : Set X.S) := by
    ext x
    simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, Sym2.mem_toFinset, Finite.mem_toFinset, exists_prop]
    rfl
  rw [h1, ncard_coe_finset, Finset.card_biUnion, Finset.sum_congr rfl fun p hp => Sym2.card_toFinset_of_not_isDiag p (X.not_diag p (X.finite_nodes.mem_toFinset.1 hp)), Finset.sum_const,
    ncard_eq_toFinset_card _ X.finite_nodes, smul_eq_mul, mul_comm]
  intro p hp q hq hne
  refine Finset.disjoint_left.2 fun x h1 h2 => hne ?_
  exact X.disjoint p (X.finite_nodes.mem_toFinset.1 hp) q (X.finite_nodes.mem_toFinset.1 hq) x (Sym2.mem_toFinset.1 h1) (Sym2.mem_toFinset.1 h2)

/-- **The partition by the values of a locally constant map** which is equal at both points of the pairs. -/
def EndSystem.Partition.ofMap {X : NodedSurface} {W : EndSystem X} {I : Type} (f : X.S → I) (hf : IsLocallyConstant f) (hD : ∀ x y, s(x, y) ∈ W.D → f x = f y) : W.Partition I where
  U i := ⟨f ⁻¹' {i}, hf.isOpen_fiber i⟩
  closed i := hf.isClosed_fiber i
  sat _ x y hxy hx := (hD x y hxy).symm.trans hx
  cover x := ⟨f x, rfl, fun _ h => h.symm⟩

/-- **The partition of a disjoint union into its components**, if there are no pairs. -/
def EndSystem.Partition.components {X : NodedSurface} (W : EndSystem X) (hD : W.D = ∅) : W.Partition (ConnectedComponents X.S) :=
  EndSystem.Partition.ofMap (fun x => (x : ConnectedComponents X.S)) ((IsLocallyConstant.iff_continuous _).2 ConnectedComponents.continuous_coe) fun x y h => by rw [hD] at h; exact h.elim

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {d : WeightSequence J} {α : Building H 3 (d.δ 0).δ}

/-- **The partition of a building into its floors.** -/
def floors (α : Building H 3 (d.δ 0).δ) : (α.ends d).Partition (Fin (α.data.top + 1)) :=
  EndSystem.Partition.ofMap (fun x => ⟨α.data.floor x, Nat.lt_succ_of_le (α.isBuilding.floor_le x)⟩)
    (IsLocallyConstant.desc _ Fin.val α.isBuilding.floor_const Fin.val_injective) fun x y h => Fin.ext (by
      have hx : x ∉ α.data.punct := h.2 x (Sym2.mem_mk_left _ _)
      rcases α.isBuilding.floor_node x y h.1 with h1 | h1 | h1
      · exact h1
      · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
      · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx)

lemma mem_floors {i : Fin (α.data.top + 1)} {x : α.dom.S} : x ∈ (floors α).U i ↔ α.data.floor x = i := Fin.ext_iff

instance (i : Fin (α.data.top + 1)) : Nonempty ((floors α).surf i).S := by
  obtain ⟨x, hx, -⟩ := α.isBuilding.nontrivial i (Nat.lt_succ_iff.1 i.2)
  exact ⟨(NodedSurface.exists_pval (hU := (floors α).closed i) (mem_floors.2 hx)).choose⟩

variable (hl : ∀ m, α.IsLevel d m)

include hl in
/-- The restriction of the building to the floor `i`. -/
theorem isSmoothCylMap_floor (i : Fin (α.data.top + 1)) :
    ((floors α).sys i).IsSmoothCylMap J.Jtilde (fun y => α.data.a ((floors α).val i y)) (fun y => α.data.u ((floors α).val i y)) := (isSmoothCylMap hl).restr ((floors α).sat i)

/-- **The index of the linearized operator of a building is the sum of the indices of its floors.** At every puncture of a floor, also at the interfaces, all asymptotic constants are allowed; the choices of the
coordinates are arbitrary. -/
theorem index_floors [Fintype (α.ends d).Γ] [∀ i, Fintype ((floors α).sys i).Γ] [Nonempty α.dom.S] (D : PunctChoice (α.ends d) J α.data.a α.data.u)
    (D' : ∀ i, PunctChoice ((floors α).sys i) J (fun y => α.data.a ((floors α).val i y)) (fun y => α.data.u ((floors α).val i y))) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) =
      ∑ i, fredholmIndex (((D' i).fields 𝒜 (isSmoothCylMap_floor hl i)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) :=
  (floors α).index_map 𝒜 _ (hasOrbitEnds hl) D D' hℓ m

/-- **`c₁` of a building is the sum of the numbers of its floors.** -/
theorem c1_floors [Fintype (α.ends d).Γ] [∀ i, Fintype ((floors α).sys i).Γ] [Nonempty α.dom.S] (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) :
    𝒪.c1 𝒜 (isSmoothCylMap hl) = ∑ i, ((floors α).orbits 𝒪 i).c1 𝒜 (isSmoothCylMap_floor hl i) := (floors α).c1_add 𝒜 _ 𝒪

/-! ## 3. The orbits at the interfaces -/

/-- The sign and the orbit at a puncture. -/
theorem end_unique (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (x : (α.ends d).Γ) {P : orbits H} {ε : ℝ} (hε : IsEndSign ε)
    (h : α.dom.HasEnd 3 ((d.δ 0).δ (some P)) ε P.1 α.data.a α.data.u x.1) : 𝒪.ε x = ε ∧ 𝒪.P x = P.1 := by
  have hB := α.isBuilding
  have ha : ∀ᶠ y in 𝓝[≠] x.1, ContinuousAt α.data.a y ∧ ContinuousAt α.data.u y := (hB.eventually_punct x.1).mono fun y hy => hB.continuousAt hy.1
  have h1 := 𝒪.end_ x
  obtain ⟨c, γ, hγ, h2⟩ := h.read hε (by omega) ((d.δ 0).pos _).le ((d.δ 0).lt _) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) h1.end_.hol
  have h3 : α.dom.EndRep 3 ((α.ends d).w 0 x.1) (𝒪.ε x) (𝒪.P x) α.data.a α.data.u (𝒪.φ x) (𝒪.c x) (𝒪.γ x) := ⟨h1.end_.a_cls 3 0, fun f hf => h1.end_.u_cls f hf 3 0⟩
  obtain ⟨e1, e2, -, -⟩ := h3.unique le_rfl le_rfl h1.sign hε h1.mem hγ h2
  exact ⟨e1, e2⟩

theorem eps_pos (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (x : (α.ends d).Γ) (hx : x.1 ∈ α.data.posAll) : 𝒪.ε x = 1 := by
  obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit x.2
  exact (end_unique 𝒪 x (Or.inl rfl) (α.isBuilding.end_pos _ hx P hP)).1

theorem eps_neg (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (x : (α.ends d).Γ) (hx : x.1 ∈ α.data.negAll) : 𝒪.ε x = -1 := by
  obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit x.2
  exact (end_unique 𝒪 x (Or.inr rfl) (α.isBuilding.end_neg _ hx P hP)).1

/-- **The sign at a positive puncture**, free or at an interface. -/
theorem sgn_pos (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (x : (α.ends d).Γ) (hx : x.1 ∈ α.data.posAll) : 𝒪.sgn x = 1 := by
  rw [OrbitData.sgn, eps_pos 𝒪 x hx, sign_one]; rfl

/-- **The sign at a negative puncture**, free or at an interface. -/
theorem sgn_neg (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (x : (α.ends d).Γ) (hx : x.1 ∈ α.data.negAll) : 𝒪.sgn x = -1 := by
  rw [OrbitData.sgn, eps_neg 𝒪 x hx, sign_neg (by norm_num : (-1 : ℝ) < 0)]; rfl

/-- **The orbit at a puncture** is the orbit of the building. -/
theorem orbit_eq (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (x : (α.ends d).Γ) {P : orbits H} (hP : α.data.orbit x.1 = some P) : 𝒪.P x = P.1 := by
  rcases x.2 with hx | hx
  · exact (end_unique 𝒪 x (Or.inl rfl) (α.isBuilding.end_pos _ hx P hP)).2
  · exact (end_unique 𝒪 x (Or.inr rfl) (α.isBuilding.end_neg _ hx P hP)).2

include hl in
theorem disjoint_punct : Disjoint α.data.posAll α.data.negAll := disjoint_left.2 fun x h1 h2 => by
  obtain ⟨𝒪⟩ := nonempty_orbitData hl
  have h3 := eps_pos 𝒪 ⟨x, Or.inl h1⟩ h1
  rw [eps_neg 𝒪 ⟨x, Or.inl h1⟩ h2] at h3
  norm_num at h3

include hl in
/-- **There are trivializations at the punctures which agree at the interfaces.** -/
theorem exists_orbitData_iface : ∃ 𝒪 : OrbitData (α.ends d) J α.data.a α.data.u, ∀ x y : (α.ends d).Γ, α.data.IsIface x y → 𝒪.mu x = 𝒪.mu y := by
  obtain ⟨𝒪, h⟩ := OrbitData.exists_matched (hasOrbitEnds hl)
  refine ⟨𝒪, fun x y hxy => ?_⟩
  obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit x.2
  have h1 : 𝒪.P x = 𝒪.P y := (orbit_eq 𝒪 x hP).trans (orbit_eq 𝒪 y ((α.isBuilding.orbit_iface _ _ hxy).symm.trans hP)).symm
  exact 𝒪.mu_congr h1 (h x y h1)

/-- The positive punctures at the interfaces, one for every interface pair. -/
def low (α : Building H 3 (d.δ 0).δ) : Set α.dom.S := {z | ∃ z', α.data.IsIface z z'}

/-- The negative punctures at the interfaces. -/
def high (α : Building H 3 (d.δ 0).δ) : Set α.dom.S := {z' | ∃ z, α.data.IsIface z z'}

lemma iface_unique {z z' z'' : α.dom.S} (h : α.data.IsIface z z') (h' : α.data.IsIface z z'') : z' = z'' := by
  have h1 := α.dom.disjoint _ h.1 _ h'.1 z (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  exact Sym2.congr_right.1 h1

lemma iface_unique' {z z' z'' : α.dom.S} (h : α.data.IsIface z z'') (h' : α.data.IsIface z' z'') : z = z' := by
  have h1 := α.dom.disjoint _ h.1 _ h'.1 z'' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
  exact Sym2.congr_left.1 h1

lemma exists_bijOn : ∃ e : α.dom.S → α.dom.S, BijOn e (low α) (high α) ∧ ∀ z ∈ low α, α.data.IsIface z (e z) := by
  classical
  let e : α.dom.S → α.dom.S := fun z => if h : ∃ z', α.data.IsIface z z' then h.choose else z
  have he : ∀ z ∈ low α, α.data.IsIface z (e z) := fun z hz => by
    simp only [e]; rw [dif_pos (show ∃ z', α.data.IsIface z z' from hz)]; exact Exists.choose_spec (p := fun z' => α.data.IsIface z z') hz
  exact ⟨e, ⟨fun z hz => ⟨z, he z hz⟩, fun z hz z' hz' h => iface_unique' (he z hz) (h ▸ he z' hz'), fun z' ⟨z, hz⟩ => ⟨z, ⟨z', hz⟩, iface_unique (he z ⟨z', hz⟩) hz⟩⟩, he⟩

lemma free_low : Disjoint α.data.pos (low α) := disjoint_left.2 fun _ h ⟨_, h'⟩ => disjoint_left.1 α.isBuilding.free_nodal (Or.inr h) h'.mem_nodalPts.1

lemma free_high : Disjoint α.data.neg (high α) := disjoint_left.2 fun _ h ⟨_, h'⟩ => disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inl h)) h'.mem_nodalPts.2

lemma finite_low : (low α).Finite := α.dom.finite_nodalPts.subset fun _ ⟨_, h⟩ => h.mem_nodalPts.1

lemma finite_high : (high α).Finite := α.dom.finite_nodalPts.subset fun _ ⟨_, h⟩ => h.mem_nodalPts.2

/-- The index of the orbit, as a function on the surface. -/
def muF (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (x : α.dom.S) : ℤ := open Classical in if h : x ∈ (α.ends d).Γ then 𝒪.mu ⟨x, h⟩ else 0

include hl in
/-- **The indices of the orbits at the interfaces cancel**, if the trivializations agree there: only the free punctures contribute. -/
theorem sum_mu [Fintype (α.ends d).Γ] (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (hi : ∀ x y : (α.ends d).Γ, α.data.IsIface x y → 𝒪.mu x = 𝒪.mu y) :
    ∑ x, 𝒪.sgn x * 𝒪.mu x = ∑ᶠ x ∈ α.data.pos, muF 𝒪 x - ∑ᶠ x ∈ α.data.neg, muF 𝒪 x := by
  classical
  have hp := α.isBuilding.finite_pos
  have hn := α.isBuilding.finite_neg
  have hΓ : α.data.posAll ∪ α.data.negAll = (α.ends d).Γ := rfl
  let s : α.dom.S → ℤ := fun x => if x ∈ α.data.posAll then 1 else -1
  have h1 : ∑ x, 𝒪.sgn x * 𝒪.mu x = ∑ᶠ x ∈ (α.ends d).Γ, s x * muF 𝒪 x := by
    rw [← finsum_set_coe_eq_finsum_mem (f := fun x => s x * muF 𝒪 x) (α.ends d).Γ, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [muF, dif_pos x.2]
    by_cases hx : x.1 ∈ α.data.posAll
    · simp only [s]; rw [sgn_pos 𝒪 x hx, if_pos hx]
    · simp only [s]; rw [sgn_neg 𝒪 x (x.2.resolve_left hx), if_neg hx]
  have h2 : ∑ᶠ x ∈ (α.ends d).Γ, s x * muF 𝒪 x = ∑ᶠ x ∈ α.data.posAll, muF 𝒪 x - ∑ᶠ x ∈ α.data.negAll, muF 𝒪 x := by
    rw [← hΓ, finsum_mem_union (disjoint_punct hl) (hp.union finite_low) (hn.union finite_high), sub_eq_add_neg, ← finsum_mem_neg_distrib _ (show α.data.negAll.Finite from hn.union finite_high)]
    refine congrArg₂ (· + ·) (finsum_mem_congr rfl fun x hx => ?_) (finsum_mem_congr rfl fun x hx => ?_)
    · simp only [s]; rw [if_pos hx, one_mul]
    · simp only [s]; rw [if_neg fun h => disjoint_left.1 (disjoint_punct hl) h hx, neg_one_mul]
  have h3 : ∑ᶠ x ∈ low α, muF 𝒪 x = ∑ᶠ x ∈ high α, muF 𝒪 x := by
    obtain ⟨e, he, h4⟩ := exists_bijOn (α := α)
    refine finsum_mem_eq_of_bijOn e he fun x hx => ?_
    have h5 : x ∈ (α.ends d).Γ := Or.inl (Or.inr hx)
    have h6 : e x ∈ (α.ends d).Γ := Or.inr (Or.inr (he.mapsTo hx))
    rw [muF, muF, dif_pos h5, dif_pos h6]
    exact hi ⟨x, h5⟩ ⟨e x, h6⟩ (h4 x hx)
  rw [h1, h2, show α.data.posAll = α.data.pos ∪ low α from rfl, show α.data.negAll = α.data.neg ∪ high α from rfl, finsum_mem_union free_low hp finite_low, finsum_mem_union free_high hn finite_high, h3]
  ring

include hl in
/-- The number of punctures. -/
lemma ncard_ends : (α.ends d).Γ.ncard = α.data.pos.ncard + α.data.neg.ncard + 2 * (low α).ncard := by
  have hp := α.isBuilding.finite_pos
  have hn := α.isBuilding.finite_neg
  obtain ⟨e, he, -⟩ := exists_bijOn (α := α)
  have h1 : (high α).ncard = (low α).ncard := by rw [← he.image_eq, he.injOn.ncard_image]
  change (α.data.posAll ∪ α.data.negAll).ncard = _
  rw [ncard_union_eq (disjoint_punct hl) (hp.union finite_low) (hn.union finite_high), show α.data.posAll = α.data.pos ∪ low α from rfl, show α.data.negAll = α.data.neg ∪ high α from rfl,
    ncard_union_eq free_low hp finite_low, ncard_union_eq free_high hn finite_high, h1]
  ring

/-- The nodal pairs are the nodes inside the floors and the interface pairs. -/
lemma ncard_nodes : α.dom.nodes.ncard = (α.ends d).D.ncard + (low α).ncard := by
  classical
  obtain ⟨e, he, h4⟩ := exists_bijOn (α := α)
  have hf := α.dom.finite_nodes
  have h1 : α.dom.nodes = (α.ends d).D ∪ (fun z => s(z, e z)) '' low α := by
    ext p
    constructor
    · intro hp
      by_cases h2 : ∀ x ∈ p, x ∉ α.data.punct
      · exact Or.inl ⟨hp, h2⟩
      · push Not at h2
        obtain ⟨x, hx, hx'⟩ := h2
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
        have hfr : ∀ z ∈ α.data.pos ∪ α.data.neg, z ≠ x := by
          rintro z hz rfl
          refine disjoint_left.1 α.isBuilding.free_nodal ?_ ⟨_, hp, hx⟩
          rcases hz with hz | hz
          · exact Or.inr hz
          · exact Or.inl (Or.inl hz)
        have h3 : ∃ z z', α.data.IsIface z z' ∧ (z = x ∨ z' = x) := by
          rcases hx' with (h | ⟨z', h⟩) | (h | ⟨z, h⟩)
          · exact absurd rfl (hfr x (Or.inl h))
          · exact ⟨x, z', h, Or.inl rfl⟩
          · exact absurd rfl (hfr x (Or.inr h))
          · exact ⟨z, x, h, Or.inr rfl⟩
        obtain ⟨z, z', h, h5⟩ := h3
        have h6 : s(z, z') = s(x, y) := α.dom.disjoint _ h.1 _ hp x (by rcases h5 with rfl | rfl <;> simp) hx
        refine Or.inr ⟨z, ⟨z', h⟩, ?_⟩
        rw [← h6]; exact congrArg _ (iface_unique (h4 z ⟨z', h⟩) h)
    · rintro (h | ⟨z, hz, rfl⟩)
      · exact h.1
      · exact (h4 z hz).1
  have h2 : Disjoint (α.ends d).D ((fun z => s(z, e z)) '' low α) := by
    refine disjoint_left.2 ?_
    rintro _ h ⟨z, hz, rfl⟩
    exact h.2 z (Sym2.mem_mk_left _ _) (Or.inl (Or.inr hz))
  have h3 : InjOn (fun z => s(z, e z)) (low α) := fun z hz z' hz' h => by
    rcases Sym2.eq_iff.1 h with h5 | h5
    · exact h5.1
    · have h6 := (h4 z hz).2
      have h7 := (h4 z' hz').2
      rw [h5.2] at h6
      rw [← h5.1] at h7
      omega
  conv_lhs => rw [h1]
  rw [ncard_union_eq h2 (hf.subset fun _ h => h.1) (finite_low.image _), h3.ncard_image]

/-- **The sum of the indices of the floors.** One subtracts `2` for every interface pair. The number `nodalEuler univ` is the Euler characteristic of the surface without the nodal points; it does not change under
gluing (`nodalEuler_glued_univ`). So the right-hand side is the number of the index formula for a curve of height one with the free punctures, the glued surface and the same `c₁`. That `c₁` does not change under gluing is not
shown here. -/
theorem sum_index_floors [Fintype (α.ends d).Γ] [∀ i, Fintype ((floors α).sys i).Γ] [Nonempty α.dom.S] (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (hi : ∀ x y : (α.ends d).Γ, α.data.IsIface x y → 𝒪.mu x = 𝒪.mu y)
    (D' : ∀ i, PunctChoice ((floors α).sys i) J (fun y => α.data.a ((floors α).val i y)) (fun y => α.data.u ((floors α).val i y))) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∑ i, fredholmIndex (((D' i).fields 𝒜 (isSmoothCylMap_floor hl i)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low α).ncard =
      n * α.dom.nodalEuler univ - (n - 1) * (α.data.pos.ncard + α.data.neg.ncard) + (∑ᶠ x ∈ α.data.pos, muF 𝒪 x - ∑ᶠ x ∈ α.data.neg, muF 𝒪 x) +
        2 * ∑ i, ((floors α).orbits 𝒪 i).c1 𝒜 (isSmoothCylMap_floor hl i) := by
  obtain ⟨D⟩ := nonempty_punctChoice (isSmoothCylMap hl)
  rw [← index_floors 𝒜 hl D D' hℓ m, index_linearized_all 𝒜 hl 𝒪 D hℓ m, sum_mu hl 𝒪 hi, ← c1_floors 𝒜 hl 𝒪, ncard_ends hl]
  have h1 : (1 + α.dom.conn.nodes.ncard - α.dom.conn.arithGenus : ℤ) = halfEuler (univ : Set α.dom.S) := (NodedSurface.halfEuler_nodal α.dom.conn).symm
  have h2 : α.dom.nodalPts.ncard = 2 * α.dom.nodes.ncard := ncard_nodalPts_eq α.dom
  rw [h1, NodedSurface.nodalEuler, inter_univ, h2, ncard_nodes (α := α)]
  push_cast; ring

end Building

end SFT
