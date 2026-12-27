import SFT.Perturbation.PieceLimitsDropIso
import SFT.Building.RestrictTransition
import SFT.Building.PiecesNearWalkFix

/-!
# The parameters of a building without its trivial floors

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3 and Section 17.

`B` is a building, `W` a range of its floors, `C` the building which arises from `W` if the floors which consist of trivial cylinders are removed, `ε` the inclusion of the domains. `PieceLimitsDropIso.lean` compares the surface glued from the domain of `B` with the one glued from the domain of `C`; here the
hypotheses `DropGluing` of the comparison are proved.

* `ChainConst.unique`, `ChainConst.norm_le`: the constant of a chain is determined by the chain, and it is at most the first constant if the other constants are at most the factors `Λ`.
* **`exists_dropGluing`**: for constants `a` of `B` which are `0` at the pairs cut by `W`, not `0` at the pairs next to the removed floors, and small there, there are constants `a'` of `C` with `DropGluing`. They tend to `0` with `a`.
* **`BuildingFamily.IsNat.exists_dropGluing`**: this holds in every natural family with exactly one additional point on every trivial cylinder, for all structures `j(v)`.
* **`exists_dropGluing_example`**: over every periodic orbit there is a building with a range of floors for which one interface is glued and one trivial cylinder is removed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}
  {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')}
  {W : Set (NodedSurface.sigma Y).S} {κ : ℕ} {δ : OrbitsStar H → ℝ}

/-! ## 1. The constants of the chains -/

section Const

variable {a : MultiPar Y} {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ} {z q : (NodedSurface.sigma Y).S} {c c' : ℂ}

/-- The constant is determined by the two ends of the chain. -/
theorem ChainConst.unique (hB : B.IsBuilding κ δ) (h : ChainConst B W a Λ z q c) (h' : ChainConst B W a Λ z q c') : c = c' := by
  induction h generalizing c' with
  | @base q hz hk h hq =>
    cases h' with
    | base => rfl
    | step _ hk' hp' h2 _ => obtain rfl := h.eq_left h2; exact absurd (hp'.floor_eq hB ▸ hk) hk'
  | @step q p q' c hc hk hp h hq ih =>
    cases h' with
    | base _ hk' h2 _ => obtain rfl := h.eq_left h2; exact absurd (hp.floor_eq hB ▸ hk') hk
    | step hc' _ hp' h2 _ =>
      obtain rfl := h.eq_left h2
      obtain rfl := hp.unique_left hB hp'
      rw [ih hc']

/-- **The constant of a chain is at most its first constant**, if the constants at the cylinders are at most the factors of the discs. -/
theorem ChainConst.norm_le (hs : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → ‖a.at' p‖ ≤ ‖Λ q p‖) (h : ChainConst B W a Λ z q c) : ‖c‖ ≤ ‖a.at' z‖ := by
  induction h with
  | base => exact le_rfl
  | @step q p q' c hc hk hp h hq ih =>
    rw [mul_div_assoc, norm_mul, norm_div]
    exact (mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (hs q p hc.mem.2 hk hp) (norm_nonneg _))).trans ih

end Const

/-! ## 2. The constants of the building without the trivial floors -/

section Par

variable {l h : ℕ} {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {𝔅' : BuildingDisks C} {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S}
  {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}

theorem norm_at_lt (a : MultiPar Y) (z : (NodedSurface.sigma Y).S) : ‖a.at' z‖ < 1 := by
  unfold MultiPar.at'
  split_ifs with h
  · exact (a z.1).2 _
  · rw [norm_zero]; exact one_pos

/-- **The constants of `C`.** Let the constants `a` be `0` at the pairs with only one point in `W`, not `0` at the pairs inside `W` next to the removed floors, and at most `|Λ|` there. If the discs of `C` are those of `B` and the discs at the ends of the removed cylinders are linear, with the
product `Λ` of the factors, then there are constants `a'` of `C` for which the surfaces can be compared. They are at most as large as the constants `a`. -/
theorem exists_dropGluing (hB : B.IsBuilding κ δ) {κ' : ℕ} {δ' : OrbitsStar H → ℝ} (hC : C.IsBuilding κ' δ') (hW : B.IsRange W l h) (D : IsDrop B W h C ε)
    (emb : NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := MultiDisks.withK k') ε)
    (disc : ∀ z ∈ (NodedSurface.sigma Y').nodalPts, ∀ w : ℂ, ‖w‖ < 1 → ε ((𝔅'.chart z).symm w) = (𝔅.chart (ε z)).symm w)
    (cyl : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK k).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂))
    (cut : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∉ W → a.at' z = 0)
    (glued : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∈ W → B.IsDropped W (B.floor z) → a.at' z ≠ 0)
    (small : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → ‖a.at' p‖ ≤ ‖Λ q p‖) :
    ∃ a' : MultiPar Y', DropGluing B W l h 𝔅 a k C 𝔅' a' k' ε Λ ∧ ∀ x y, C.IsIface x y → ‖a'.at' x‖ ≤ ‖a.at' (ε x)‖ := by
  classical
  -- the constant at a point of `C`
  let P : (NodedSurface.sigma Y').S → ℂ → Prop := fun x c => (∃ y, C.IsIface x y ∧ ChainConst B W a Λ (ε x) (ε y) c) ∨ (∃ y, C.IsIface y x ∧ ChainConst B W a Λ (ε y) (ε x) c) ∨ ((∀ y, ¬ C.IsIface x y ∧ ¬ C.IsIface y x) ∧ c = a.at' (ε x))
  have hboth : ∀ {x y y'}, C.IsIface x y → C.IsIface y' x → False := fun {x y y'} h1 h2 => by
    obtain rfl := eq_of_nodes h1.1 (by rw [Sym2.eq_swap]; exact h2.1)
    have h3 := h1.2
    have h4 := h2.2
    omega
  have hex : ∀ x, ∃ c, P x c := fun x => by
    by_cases h1 : ∃ y, C.IsIface x y
    · obtain ⟨y, hy⟩ := h1
      obtain ⟨R, hR⟩ := (D.iface _ _).1 hy
      obtain ⟨c, hc⟩ := exists_chainConst hR a Λ
      exact ⟨c, .inl ⟨y, hy, hc⟩⟩
    by_cases h2 : ∃ y, C.IsIface y x
    · obtain ⟨y, hy⟩ := h2
      obtain ⟨R, hR⟩ := (D.iface _ _).1 hy
      obtain ⟨c, hc⟩ := exists_chainConst hR a Λ
      exact ⟨c, .inr (.inl ⟨y, hy, hc⟩)⟩
    · exact ⟨_, .inr (.inr ⟨fun y => ⟨fun h => h1 ⟨y, h⟩, fun h => h2 ⟨y, h⟩⟩, rfl⟩)⟩
  have huniq : ∀ x c c', P x c → P x c' → c = c' := by
    rintro x c c' (⟨y, h1, h2⟩ | ⟨y, h1, h2⟩ | ⟨h1, h2⟩) (⟨y', h3, h4⟩ | ⟨y', h3, h4⟩ | ⟨h3, h4⟩)
    · obtain rfl := h1.eq_right h3; exact h2.unique hB h4
    · exact (hboth h1 h3).elim
    · exact absurd h1 (h3 y).1
    · exact (hboth h3 h1).elim
    · obtain rfl := h1.eq_left h3; exact h2.unique hB h4
    · exact absurd h1 (h3 y).2
    · exact absurd h3 (h1 y').1
    · exact absurd h3 (h1 y').2
    · rw [h2, h4]
  have hlt : ∀ x c, P x c → ‖c‖ < 1 := by
    rintro x c (⟨y, -, h2⟩ | ⟨y, -, h2⟩ | ⟨-, rfl⟩)
    exacts [(h2.norm_le small).trans_lt (norm_at_lt a _), (h2.norm_le small).trans_lt (norm_at_lt a _), norm_at_lt a _]
  choose f hf using hex
  obtain ⟨a', ha'⟩ := MultiPar.exists_of_fun (Y := Y') f (fun z => hlt z _ (hf z)) fun z z' hz => by
    rcases hC.floor_node z z' hz with h1 | h1 | h1
    · have hn : ∀ {x x'}, C.IsNode x x' → f x = a.at' (ε x) := fun {x x'} hx => huniq x _ _ (hf x) (.inr (.inr ⟨fun y => ⟨fun h => ?_, fun h => ?_⟩, rfl⟩))
      · have h2 : C.IsNode z z' := ⟨hz, h1⟩
        have h3 := (D.node _ _).1 h2
        rw [hn h2, hn (show C.IsNode z' z from ⟨by rw [Sym2.eq_swap]; exact hz, h1.symm⟩), a.at_eq_of_mem_nodes h3.1]
      · obtain rfl := eq_of_nodes hx.1 h.1
        have := hx.2; have := h.2; omega
      · obtain rfl := eq_of_nodes hx.1 (by rw [Sym2.eq_swap]; exact h.1)
        have := hx.2; have := h.2; omega
    · rcases hf z with ⟨y, h2, h3⟩ | ⟨y, h2, -⟩ | ⟨h2, -⟩
      · obtain rfl := h1.eq_right h2
        exact huniq z' _ _ (.inr (.inl ⟨z, h1, h3⟩)) (hf z')
      · exact (hboth h1 h2).elim
      · exact absurd h1 (h2 _).1
    · rcases hf z' with ⟨y, h2, h3⟩ | ⟨y, h2, -⟩ | ⟨h2, -⟩
      · obtain rfl := h1.eq_right h2
        exact huniq z _ _ (hf z) (.inr (.inl ⟨z', h1, h3⟩))
      · exact (hboth h1 h2).elim
      · exact absurd h1 (h2 _).1
  refine ⟨a', ⟨hW, D, emb, disc, cyl, cut, glued, fun x y hx => ?_, fun x y hx c hc => ?_⟩, fun x y hx => ?_⟩
  · rw [ha' x ⟨_, hx.1, Sym2.mem_mk_left _ _⟩]
    refine huniq x _ _ (hf x) (.inr (.inr ⟨fun y' => ⟨fun h => ?_, fun h => ?_⟩, rfl⟩))
    · obtain rfl := eq_of_nodes hx.1 h.1
      have := hx.2; have := h.2; omega
    · obtain rfl := eq_of_nodes hx.1 (by rw [Sym2.eq_swap]; exact h.1)
      have := hx.2; have := h.2; omega
  · rw [ha' x hx.mem_nodalPts.1]
    exact huniq x _ _ (hf x) (.inl ⟨y, hx, hc⟩)
  · rw [ha' x hx.mem_nodalPts.1]
    rcases hf x with ⟨y', h2, h3⟩ | ⟨y', h2, -⟩ | ⟨h2, -⟩
    · exact h3.norm_le small
    · exact (hboth hx h2).elim
    · exact absurd hx (h2 _).1

end Par

/-! ## 3. Natural families -/

section Nat

variable [T2Space Q] [Fintype I] {P F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F} {ρ : ℝ}

/-- A linear disc: from polar coordinates to the disc. -/
theorem symm_of_polar {X : NodedSurface} {ψ φ : OpenPartialHomeomorph X.S ℂ} {d : ℝ × ℝ} (h0 : ψ.symm 0 = φ.symm 0) (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → X.polar ψ p = X.polar φ (p + d)) (w : ℂ) (hw : ‖w‖ < 1) :
    ψ.symm w = φ.symm (w / (expPolar d)⁻¹) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [zero_div, h0]
  obtain ⟨p, rfl⟩ := exists_expPolar hw0
  have h1 : 0 ≤ p.1 := by
    by_contra h2
    rw [norm_expPolar', Real.exp_lt_one_iff] at hw
    push Not at h2
    nlinarith [Real.pi_pos]
  rw [div_inv_eq_mul, ← GWMemoir.General.expPolar_add]
  exact h p h1

/-- The two ends of a trivial cylinder are its special points. -/
theorem special_of_cylPair (hB : B.IsBuilding κ δ) {q p : (NodedSurface.sigma Y).S} (h : B.IsCylPair q p) : B.special ∩ connectedComponent q = {q, p} := by
  obtain ⟨-, z, -, z', -, -, hS, -⟩ := h.2.2.2
  have h1 : q ∈ ({z, z'} : Set _) := hS ▸ ⟨punct_subset_special (Or.inr h.1), mem_connectedComponent⟩
  have h2 : p ∈ ({z, z'} : Set _) := hS ▸ ⟨punct_subset_special (Or.inl h.2.1), h.2.2.1⟩
  have h3 := (h.ne hB).symm
  rw [hS]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  exacts [(h3 rfl).elim, rfl, pair_comm _ _, (h3 rfl).elim]

/-- **The discs on the trivial cylinders are linear** for all structures `j(v)` of a natural family with exactly one additional point on every trivial cylinder. The factors do not depend on `v`. -/
theorem BuildingFamily.IsNat.exists_factor (h𝓕 : 𝓕.IsNat ρ) (h1 : OneOnCyl B P) (hB : B.IsBuilding κ δ) : ∃ Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ, (∀ q p, Λ q p ≠ 0) ∧
    ∀ v : ∀ c, (𝓕.S.G c).𝔡.E, (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) → ∀ q p, B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ),
      (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (v c)).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧ (∀ w : ℂ, ‖w‖ < 1 → (𝓕.𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝓕.𝔅.chart p).symm w = φ'.symm (w / d₂) := by
  classical
  have key : ∀ q p, ∃ m : ℂ, m ≠ 0 ∧ (B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (NodedSurface.sigma Y).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = m ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝓕.𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝓕.𝔅.chart p).symm w = φ'.symm (w / d₂)) := fun q p => by
    by_cases h : B.IsCylPair q p
    swap
    · exact ⟨1, one_ne_zero, fun h' => absurd h' h⟩
    have hq : q ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := Or.inl (Or.inr h.1)
    have hp : p ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := Or.inl (Or.inl h.2.1)
    obtain ⟨φ, φ', d₁, d₂, h2, h3⟩ := h𝓕.exists_isCoordDiscs hq hp (h.ne hB).symm h.2.2.2.1 (special_of_cylPair hB h)
    have h0 : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm 0 = z := fun z hz => by
      have h4 := (𝓕.𝔅.isHolChart hz).1
      rw [← h4.2.1, (𝓕.𝔅.chart z).left_inv h4.1]
    have e1 := expPolar_ne_zero' d₁
    have e2 := expPolar_ne_zero' d₂
    exact ⟨_, mul_ne_zero (inv_ne_zero e1) (inv_ne_zero e2), fun _ => ⟨φ, φ', _, _, h2, inv_ne_zero e1, inv_ne_zero e2, rfl, symm_of_polar ((h0 q hq).trans h2.symm_zero.symm) h3.low, symm_of_polar ((h0 p hp).trans h2.symm_zero'.symm) h3.up⟩⟩
  choose Λ h2 h3 using key
  refine ⟨Λ, h2, fun v hv q p h => ?_⟩
  obtain ⟨φ, φ', d₁, d₂, h4, h5⟩ := h3 q p h
  -- the structures agree on the cylinder
  have h6 : ∀ y ∈ connectedComponent q, ((𝓕.S.G y.1).𝔡.j (v y.1)).J y.2 = (Y y.1).j.J y.2 := fun y hy =>
    (h𝓕.natural y.1).j_eq (hv y.1) y.2 (h1.subsingleton ((isTrivialCyl_congr (connectedComponent_eq hy)).1 h.2.2.2))
  have : Nonempty (NodedSurface.sigma Y).S := ⟨q⟩
  have h7 : φ'.source ⊆ connectedComponent q := by
    have h8 : IsPreconnected φ'.source := by
      rw [← φ'.symm_image_target_eq_source, h4.target']
      exact isPreconnected_univ.image _ (h4.target' ▸ φ'.continuousOn_symm)
    rw [connectedComponent_eq h.2.2.1]
    exact h8.subset_connectedComponent h4.neg.1
  exact ⟨φ, φ', d₁, d₂, ⟨MultiDisks.isHolChart_withK (Y := Y) h4.pos fun y hy => h6 y (h4.source.subset hy).1, MultiDisks.isHolChart_withK (Y := Y) h4.neg fun y hy => h6 y (h7 hy), h4.target, h4.target', h4.source, h4.inv⟩, h5⟩

/-- **The inclusion is holomorphic for the structures `j'(λv)`, `j(v)`.** -/
theorem PieceEmbs.isEmb_withK {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔭 : PieceEmbs ε) (hε : NodedSurface.IsEmb (X := NodedSurface.sigma Y) (Y := NodedSurface.sigma Y') ε) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S}
    (h : ∀ c' y w, tf (𝔭.f c').f y ((k' c').J y w) = (k (𝔭.κ c')).J ((𝔭.f c').f y) (tf (𝔭.f c').f y w)) : NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := MultiDisks.withK k') ε where
  emb := hε.emb
  smooth := hε.smooth
  inv := hε.inv
  holo := by
    rintro ⟨c', y⟩ w
    have h1 : tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) ε ⟨c', y⟩ = tf (𝔭.f c').f y := by
      refine (mfderiv_sigma (M := fun c => (Y' c).S) ε c' y).trans ?_
      have h2 : ε ∘ Sigma.mk c' = Sigma.mk (β := fun c => (Y c).S) (𝔭.κ c') ∘ (𝔭.f c').f := funext fun x => 𝔭.spec c' x
      refine (mfderiv_congr (x := y) h2).trans ?_
      have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Sigma.mk (β := fun c => (Y c).S) (𝔭.κ c')) ((𝔭.f c').f y) := (contMDiff_sigmaMk (M := fun c => (Y c).S) (𝔭.κ c')).mdifferentiableAt (n := ∞) (by simp)
      refine (mfderiv_comp y h3 ((𝔭.f c').smooth.mdifferentiableAt (by simp))).trans ?_
      have h4 := mfderiv_sigmaMk (J₀ := 𝓘(ℝ, E2)) (M := fun c => (Y c).S) (𝔭.κ c') ((𝔭.f c').f y)
      ext1 u
      exact congrArg (fun T : E2 →L[ℝ] E2 => T (tf (𝔭.f c').f y u)) h4
    have h5 := h c' y w
    have h6 : (MultiDisks.withK k).j.J (ε ⟨c', y⟩) = (k (𝔭.κ c')).J ((𝔭.f c').f y) := by rw [𝔭.spec]; rfl
    change tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) ε ⟨c', y⟩ ((k' c').J y w) = (MultiDisks.withK k).j.J (ε ⟨c', y⟩) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) ε ⟨c', y⟩ w)
    rw [h1, h6]; exact h5

/-- **Constants for the comparison in a natural family.** In a natural family of `B` with exactly one additional point on every trivial cylinder there are factors `Λ` with the following property. Let `C` arise from the range `W` by removing its trivial floors, with the discs of `B`. For all `v`, all structures
`k'` of `C` for which the inclusion is holomorphic to `j(v)`, and all constants `a` which are `0` at the pairs cut by `W`, not `0` at the pairs next to the removed floors and small there, the hypotheses `DropGluing` hold with constants `a'` which are at most as large as `a`. -/
theorem BuildingFamily.IsNat.exists_dropGluing (h𝓕 : 𝓕.IsNat ρ) (h1 : OneOnCyl B P) (hB : B.IsBuilding κ δ) : ∃ Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ, (∀ q p, Λ q p ≠ 0) ∧
    ∀ {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {W : Set (NodedSurface.sigma Y).S} {l h κ' : ℕ} {δ' : OrbitsStar H → ℝ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (_ : C.IsBuilding κ' δ') (_ : B.IsRange W l h)
      (_ : IsDrop B W h C ε) (𝔭 : PieceEmbs ε) {𝔅' : BuildingDisks C} (_ : DiscRestr 𝔅' 𝓕.𝔅 ε) {v : ∀ c, (𝓕.S.G c).𝔡.E} (_ : ∀ c, v c ∈ (𝓕.S.G c).𝔡.V) {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S}
      (_ : ∀ c' y w, tf (𝔭.f c').f y ((k' c').J y w) = ((𝓕.S.G (𝔭.κ c')).𝔡.j (v (𝔭.κ c'))).J ((𝔭.f c').f y) (tf (𝔭.f c').f y w)) {a : MultiPar Y}
      (_ : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∉ W → a.at' z = 0) (_ : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∈ W → B.IsDropped W (B.floor z) → a.at' z ≠ 0)
      (_ : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → ‖a.at' p‖ ≤ ‖Λ q p‖),
      ∃ a' : MultiPar Y', DropGluing B W l h 𝓕.𝔅 a (fun c => (𝓕.S.G c).𝔡.j (v c)) C 𝔅' a' k' ε Λ ∧ ∀ x y, C.IsIface x y → ‖a'.at' x‖ ≤ ‖a.at' (ε x)‖ := by
  obtain ⟨Λ, h2, h3⟩ := h𝓕.exists_factor h1 hB
  exact ⟨Λ, h2, fun hC hW D 𝔭 _ hD v hv _ hk _ cut glued small => SFT.exists_dropGluing hB hC hW D (𝔭.isEmb_withK D.emb hk) (fun z hz w hw => hD z (Or.inr hz) w (mem_closedBall_zero_iff.2 hw.le)) (fun q p _ _ hp => h3 v hv q p hp) cut glued small⟩

end Nat

/-! ## 4. An example -/

/-- The building without the trivial floors, on an isomorphic surface. -/
theorem _root_.SFT.BuildingData.IsDrop.pull {X Y Z : NodedSurface} {B : BuildingData H X} {W : Set X.S} {m : ℕ} {C : BuildingData H Y} {ε : Y.S → X.S} (D : IsDrop B W m C ε) (φ : Z.Iso Y) : IsDrop B W m (C.pull φ) fun z => ε (φ.φ z) where
  emb := D.emb.comp (NodedSurface.isEmb_iso φ)
  range := by rw [← D.range]; exact φ.surjective.range_comp ε
  top := D.top
  floor z := D.floor _
  a z := D.a _
  u z := D.u _
  orbit z := D.orbit _
  mark z := D.mark _
  posAll z := (D.posAll _).trans (by rw [posAll_pull]; rfl)
  negAll z := (D.negAll _).trans (by rw [negAll_pull]; rfl)
  trivial z := (isTrivialCyl_pull C φ z).trans (D.trivial _)
  node z z' := (isNode_pull C φ z z').trans (D.node _ _)
  iface z z' := (isIface_pull C φ z z').trans (D.iface _ _)
  angle z z' R hR := by
    change Prod.map (φ.D z) (φ.D z') ⁻¹' C.angle (φ.φ z) (φ.φ z') = _
    rw [D.angle _ _ R hR]
    ext v
    have a1 := D.emb.tm_comp (NodedSurface.isEmb_iso φ) z v.1
    have a2 := D.emb.tm_comp (NodedSurface.isEmb_iso φ) z' v.2
    exact (congrArg (· ∈ R) (Prod.ext a1 a2)).symm.to_iff

/-- Constants which are `0` at the pairs cut by `W` and a small `t > 0` at the pairs inside `W`. -/
theorem exists_smallPar (hB : B.IsBuilding κ δ) (W : Set (NodedSurface.sigma Y).S) {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ} (hΛ : ∀ q p, Λ q p ≠ 0) :
    ∃ a : MultiPar Y, (∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∉ W → a.at' z = 0) ∧ (∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∈ W → a.at' z ≠ 0) ∧ ∀ q p, B.IsCylPair q p → ‖a.at' p‖ ≤ ‖Λ q p‖ := by
  classical
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ B.punct ×ˢ B.punct, t ≤ ‖Λ x.1 x.2‖ := (hB.finite_punct.prod hB.finite_punct).eventually_all.2 fun x _ =>
    ((eventually_lt_nhds (norm_pos_iff.2 (hΛ x.1 x.2))).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, h2, h3, h4⟩ := (h1.and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  let f : (NodedSurface.sigma Y).S → ℂ := fun z => if ∃ z', s(z, z') ∈ (NodedSurface.sigma Y).nodes ∧ z ∈ W ∧ z' ∈ W then (t : ℂ) else 0
  have hf : ∀ z, ‖f z‖ ≤ t := fun z => by
    simp only [f]; split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg h3.le]
    · rw [norm_zero]; exact h3.le
  have hu : ∀ {z z' w}, s(z, z') ∈ (NodedSurface.sigma Y).nodes → s(z, w) ∈ (NodedSurface.sigma Y).nodes → z' = w := fun h h' => eq_of_nodes h h'
  obtain ⟨a, ha⟩ := MultiPar.exists_of_fun (Y := Y) f (fun z => (hf z).trans_lt h4) fun z z' hz => by
    have hz' : s(z', z) ∈ (NodedSurface.sigma Y).nodes := by rw [Sym2.eq_swap]; exact hz
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨w, h5, h6, h7⟩; obtain rfl := hu hz h5; exact ⟨z, hz', h7, h6⟩
    · rintro ⟨w, h5, h6, h7⟩; obtain rfl := hu hz' h5; exact ⟨z', hz, h7, h6⟩
  refine ⟨a, fun z z' hz h5 h6 => ?_, fun z z' hz h5 h6 => ?_, fun q p hp => ?_⟩
  · rw [ha z ⟨_, hz, Sym2.mem_mk_left _ _⟩]
    exact if_neg fun ⟨w, h7, _, h8⟩ => h6 (hu hz h7 ▸ h8)
  · rw [ha z ⟨_, hz, Sym2.mem_mk_left _ _⟩]
    refine (if_pos ⟨z', hz, h5, h6⟩).trans_ne ?_
    exact_mod_cast h3.ne'
  · refine le_trans ?_ (h2 (q, p) ⟨Or.inr hp.1, Or.inl hp.2.1⟩)
    by_cases h5 : p ∈ (NodedSurface.sigma Y).nodalPts
    · rw [ha p h5]; exact hf p
    · rw [show a.at' p = 0 from dif_neg fun h6 => h5 (nodal_piece.2 h6), norm_zero]; exact h3.le

/-- **The hypotheses can be satisfied**, with interfaces which are glued and trivial cylinders which are removed: over every periodic orbit there are a building `B`, a range `W` of its floors with a floor of trivial cylinders in it, the building `C` without this floor, and discs and constants with
`DropGluing`, such that a pair next to a removed cylinder is glued. Then `DropGluing.exists_emb` applies. -/
theorem exists_dropGluing_example [T2Space Q] {J : H.CompatibleJ} (δ : WeightSequence J) {P : orbits H} {γ : EmbeddedLoop E Q} (q₀ : Q) (hγ : γ ∈ P.1.reps) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData H (NodedSurface.sigma Y)) (W : Set (NodedSurface.sigma Y).S) (𝔅 : BuildingDisks B) (a : MultiPar Y) (I' : Type) (_ : Finite I') (Y' : I' → NodalSurface 0) (C : BuildingData H (NodedSurface.sigma Y')) (𝔅' : BuildingDisks C)
      (a' : MultiPar Y') (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ), B.IsBuilding 3 (δ.δ 0).δ ∧ C.IsBuilding 3 (δ.δ 0).δ ∧
      DropGluing B W 0 2 𝔅 a (fun c => (Y c).j) C 𝔅' a' (fun c => (Y' c).j) ε Λ ∧
      (∃ q p, q ∈ W ∧ B.IsDropped W (B.floor q) ∧ B.IsCylPair q p ∧ ∃ x y, B.IsIface x y ∧ x ∈ W ∧ y ∈ W ∧ (y = q ∨ x = p) ∧ a.at' x ≠ 0) ∧
      ∃ Φ : (MultiDisks.glued 𝔅'.𝒟 a' fun _ => SmallDiskStructure.agreesOn_j).S → (MultiDisks.glued 𝔅.𝒟 a fun _ => SmallDiskStructure.agreesOn_j).S,
        NodedSurface.IsEmb (X := MultiDisks.glued 𝔅.𝒟 a fun _ => SmallDiskStructure.agreesOn_j) (Y := MultiDisks.glued 𝔅'.𝒟 a' fun _ => SmallDiskStructure.agreesOn_j) Φ := by
  classical
  have hδ : ∀ o, 0 < (δ.δ 0).δ o := (δ.δ 0).pos
  obtain ⟨I, hI, Y, B, -, W, Z, Dp, hB, hW, hp, -, -, -, hO, ⟨x₀, hx₀⟩, x₁, hx₁⟩ := exists_dropped_floor q₀ hγ le_rfl hδ
  have := Fintype.ofFinite I
  obtain ⟨y, E₀, D₀⟩ := Building.exists_drop le_rfl hδ (⟨_, B, hB⟩ : Building H 3 (δ.δ 0).δ) hW hO ⟨Dp.ι x₀, hp.mem x₀, hx₀⟩
  obtain ⟨I', hI', Y', ⟨φ⟩⟩ := y.dom.exists_iso_sigma
  have := Fintype.ofFinite I'
  have hC : (y.data.pull φ).IsBuilding 3 (δ.δ 0).δ := y.isBuilding.pull φ le_rfl hδ
  have D : IsDrop B W 2 (y.data.pull φ) fun z => E₀ (φ.φ z) := D₀.pull φ
  obtain ⟨P', h1, -, h3, h4, -⟩ := exists_oneOnCyl hB (F := ∅) finite_empty
  have hPs : Disjoint (P' : Set (NodedSurface.sigma Y).S) B.special := h1.mono_right subset_union_left
  obtain ⟨𝓕, ρ, h5, -⟩ := exists_nat_buildingFamily hB (P := P') (F := ∅) P'.finite_toSet hPs h3 finite_empty (V := fun _ => univ) fun _ => univ_mem
  have hR := D.isRestr hW hB hC
  obtain ⟨𝔭⟩ := exists_pieceEmbs hR hC (D.fst_eq)
  obtain ⟨𝓕', h6, h7⟩ := h5.exists_restrict hC P'.finite_toSet hPs h3 hR 𝔭
  obtain ⟨lam, -, h8, h9⟩ := 𝔭.exists_defPar (𝓕 := 𝓕) (𝓕' := 𝓕') (fun c => h5.natural c) (fun c' => (h6 c').1) hR
  obtain ⟨h10, h11⟩ := h8.self_of_nhds
  obtain ⟨Λ, h12, h13⟩ := h5.exists_dropGluing h4 hB
  obtain ⟨a, a1, a2, a3⟩ := exists_smallPar hB W h12
  obtain ⟨a', D', -⟩ := h13 hC hW D 𝔭 h7 h10 (h9 0 h10 h11) a1 (fun z z' hz hz1 hz2 _ => a2 z z' hz hz1 hz2) fun q p _ _ hp => a3 q p hp
  have e1 : (fun c => (𝓕.S.G c).𝔡.j ((0 : 𝓕.DefPar) c)) = fun c => (Y c).j := funext fun c => (𝓕.S.G c).𝔡.j_zero
  have e2 : (fun c => (𝓕'.S.G c).𝔡.j (lam (0 : 𝓕.DefPar) c)) = fun c => (Y' c).j := by rw [map_zero]; exact funext fun c => (𝓕'.S.G c).𝔡.j_zero
  rw [e1, e2] at D'
  refine ⟨I, hI, Y, B, W, 𝓕.𝔅, a, I', hI', Y', _, 𝓕'.𝔅, a', _, Λ, hB, hC, D', ?_, ?_⟩
  · obtain ⟨i, -⟩ := DropGluing.exists_rcyl hB hW.clopen (hp.mem x₁) hx₁
    have hpW : i.1.2 ∈ W := hW.clopen.connectedComponent_subset i.2.2.1 i.2.1.2.2.1
    have hfl : B.floor i.1.2 = B.floor i.1.1 := i.2.1.floor_eq hB
    refine ⟨i.1.1, i.1.2, i.2.2.1, i.2.2.2, i.2.1, ?_⟩
    by_cases hi : ∃ x ∈ W, B.IsIface x i.1.1
    · obtain ⟨x, hx, hxi⟩ := hi
      exact ⟨x, i.1.1, hxi, hx, i.2.2.1, Or.inl rfl, a2 _ _ hxi.1 hx i.2.2.1⟩
    by_cases hi' : ∃ x ∈ W, B.IsIface i.1.2 x
    · obtain ⟨x, hx, hxi⟩ := hi'
      exact ⟨i.1.2, x, hxi, hpW, hx, Or.inr rfl, a2 _ _ hxi.1 hpW hx⟩
    push Not at hi hi'
    have e3 := hW.neg _ i.2.2.1 i.2.1.1 fun w hw hwW => hi w hwW hw
    have e4 := hW.pos _ hpW i.2.1.2.1 fun w hw hwW => hi' w hwW hw
    omega
  · obtain ⟨Φ, hΦ, -⟩ := D'.exists_emb hB hC (fun _ => SmallDiskStructure.agreesOn_j) fun _ => SmallDiskStructure.agreesOn_j
    exact ⟨Φ, hΦ⟩

end SFT
