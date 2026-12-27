import SFT.Perturbation.PieceLimitsDomain

/-!
# Trivial cylinders are removed from the glued surface of a building

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17.

Some components of the domain `S` of a building are spheres with two punctures, with a global coordinate `φ` at one puncture and `φ' = 1/φ` at the other, such that the discs are `d₁ φ` and `d₂ φ'`. The surface which is glued from `S` is glued from the other components alone.
The cylinders may have both ends at glued pairs, or one end at a free puncture.

* `CylCoords`, `CylCoords.IsCyl`: the cylinders with their coordinates.
* **`CylCoords.exists_removed`**: the gluing map of the other components; it is holomorphic, and equal to the projection at the points of its domain which do not lie on the cylinders; the constants are the products along the chains.
* **`CylCoords.exists_emb`**: if another surface `S'` is mapped onto the other components of an open and closed part `W`, with the same discs and with these constants, then the surface glued from `S'` is the part `[W]` of the surface glued from `S`.
  The centre of a disc of `S'` at which nothing is glued goes to the other end of the row of removed cylinders which is glued there in `S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface BuildingDisks

/-! ## 1. The coordinates of a cylinder -/

section Coord

variable {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ}

theorem NodedSurface.IsCylCoord.symm_eq_iff (h : X.IsCylCoord z z' φ φ') (a c : ℂ) : φ.symm a = φ'.symm c ↔ a * c = 1 := by
  have h1 : ∀ t, t ∈ φ.target := fun t => h.target ▸ mem_univ t
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨fun e => ?_, fun e => by simp at e⟩
    have h2 : φ.symm a ∈ φ.source := φ.map_target (h1 a)
    rw [h.source, e, h.symm_zero'] at h2
    exact absurd rfl h2.2
  · rw [h.inv c hc]
    exact ⟨fun e => by rw [φ.symm.injOn (h1 a) (h1 _) e, inv_mul_cancel₀ hc], fun e => by rw [eq_inv_of_mul_eq_one_left e]⟩

theorem NodedSurface.IsCylCoord.mem (h : X.IsCylCoord z z' φ φ') : z' ∈ connectedComponent z := by
  have h1 : ContinuousAt φ'.symm 0 := φ'.symm.continuousAt (h.target' ▸ mem_univ (0 : ℂ) : (0 : ℂ) ∈ φ'.target)
  have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), φ'.symm w ∈ connectedComponent z := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h3 : φ.symm w⁻¹ ∈ φ.source := φ.map_target (h.target ▸ mem_univ _)
    rw [h.source] at h3
    rw [h.inv w hw]; exact h3.1
  rw [← h.symm_zero']
  exact isClosed_connectedComponent.mem_of_tendsto (h1.tendsto.mono_left nhdsWithin_le_nhds) h2

/-- The two punctures play the same role. -/
theorem NodedSurface.IsCylCoord.symm (h : X.IsCylCoord z z' φ φ') : X.IsCylCoord z' z φ' φ where
  pos := h.neg
  neg := h.pos
  target := h.target'
  target' := h.target
  inv w hw := by rw [h.inv _ (inv_ne_zero hw), inv_inv]
  source := by
    have t' : ∀ t, t ∈ φ'.target := fun t => h.target' ▸ mem_univ t
    have hz : z ∈ connectedComponent z \ {z'} := h.source ▸ h.pos.1
    rw [← connectedComponent_eq h.mem]
    ext p
    constructor
    · intro hp
      rw [← φ'.left_inv hp]
      refine ⟨?_, fun h1 => ?_⟩
      · rcases eq_or_ne (φ' p) 0 with h0 | h0
        · rw [h0, h.symm_zero']; exact h.mem
        · have h3 : φ.symm (φ' p)⁻¹ ∈ φ.source := φ.map_target (h.target ▸ mem_univ _)
          rw [h.source] at h3
          rw [h.inv _ h0]; exact h3.1
      · rw [mem_singleton_iff, ← h.symm_zero, eq_comm, h.symm_eq_iff, zero_mul] at h1
        exact zero_ne_one h1
    · rintro ⟨h1, h2⟩
      by_cases h3 : p = z'
      · rw [h3]; exact h.neg.1
      · have h4 : p ∈ φ.source := by rw [h.source]; exact ⟨h1, h3⟩
        have h5 : φ p ≠ 0 := fun h5 => h2 (by rw [mem_singleton_iff, ← φ.left_inv h4, h5, h.symm_zero])
        have h6 : φ'.symm (φ p)⁻¹ = p := by rw [h.inv _ (inv_ne_zero h5), inv_inv, φ.left_inv h4]
        rw [← h6]; exact φ'.map_target (t' _)

theorem NodedSurface.IsCylCoord.cover (h : X.IsCylCoord z z' φ φ') {p : X.S} (hp : p ∈ connectedComponent z) : p = z' ∨ ∃ t, p = φ.symm t := by
  by_cases h3 : p = z'
  · exact Or.inl h3
  · exact Or.inr ⟨φ p, (φ.left_inv (by rw [h.source]; exact ⟨hp, h3⟩)).symm⟩

end Coord

/-! ## 2. The cylinders -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {ι : Type}

/-- The centre of a disc. -/
theorem chart_symm_zero_of {𝔅 : BuildingDisks B} {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) : (𝔅.chart z).symm 0 = z := by
  have h := (𝔅.isHolChart hz).1
  rw [← h.2.1, (𝔅.chart z).left_inv h.1]

/-- **Data for cylinders in the domain of a building**: the two ends, the coordinates `φ`, `φ'`, the factors `d₁`, `d₂` of the discs, and `s` with `s² = d₁ d₂`. -/
structure CylCoords (B : BuildingData H (NodedSurface.sigma Y)) (ι : Type) where
  z₁ : ι → Ends B
  z₂ : ι → Ends B
  φ : ι → OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ
  φ' : ι → OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ
  d₁ : ι → ℂ
  d₂ : ι → ℂ
  s : ι → ℂ

namespace CylCoords

variable (𝒞 : CylCoords B ι) (𝔅 : BuildingDisks B) (k : ∀ c, AlmostComplexStructure E2 (Y c).S)

/-- **The component of `z₁` is a cylinder with these coordinates**, holomorphic for the structure `k`, and the discs at the two ends are `d₁ φ` and `d₂ φ'`. -/
structure IsCyl (i : ι) : Prop where
  coord : (MultiDisks.withK k).IsCylCoord (𝒞.z₁ i).1 (𝒞.z₂ i).1 (𝒞.φ i) (𝒞.φ' i)
  d₁_ne : 𝒞.d₁ i ≠ 0
  d₂_ne : 𝒞.d₂ i ≠ 0
  s_sq : 𝒞.s i ^ 2 = 𝒞.d₁ i * 𝒞.d₂ i
  disc₁ : ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart (𝒞.z₁ i).1).symm w = (𝒞.φ i).symm (w / 𝒞.d₁ i)
  disc₂ : ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart (𝒞.z₂ i).1).symm w = (𝒞.φ' i).symm (w / 𝒞.d₂ i)

/-- The cylinders as components with parametrizations. -/
def fam : CylFamily (NodedSurface.sigma Y).S (Ends B) ι where
  C i := connectedComponent (𝒞.z₁ i).1
  e₁ := 𝒞.z₁
  e₂ := 𝒞.z₂
  g₁ i t := (𝒞.φ i).symm (𝒞.s i / 𝒞.d₁ i * t)
  g₂ i t := (𝒞.φ' i).symm (𝒞.s i / 𝒞.d₂ i * t)
  s := 𝒞.s

variable {𝒞 𝔅 k} {i : ι}

theorem IsCyl.isCyl (h : 𝒞.IsCyl 𝔅 k i) : 𝔅.ends.IsCyl (𝒞.fam.C i) (𝒞.fam.e₁ i) (𝒞.fam.e₂ i) (𝒞.fam.g₁ i) (𝒞.fam.g₂ i) (𝒞.fam.s i) := by
  have h1 := h.d₁_ne
  have h2 := h.d₂_ne
  have hs : 𝒞.s i ≠ 0 := fun e => mul_ne_zero h1 h2 (by rw [← h.s_sq, e]; ring)
  have C := h.coord
  have C' := C.symm
  have t1 : ∀ t, t ∈ (𝒞.φ i).target := fun t => C.target ▸ mem_univ t
  have t2 : ∀ t, t ∈ (𝒞.φ' i).target := fun t => C.target' ▸ mem_univ t
  have m1 : 𝒞.s i / 𝒞.d₁ i ≠ 0 := div_ne_zero hs h1
  have m2 : 𝒞.s i / 𝒞.d₂ i ≠ 0 := div_ne_zero hs h2
  have e1 : ∀ t, 𝒞.s i / 𝒞.d₁ i * t = 𝒞.s i * t / 𝒞.d₁ i := fun t => by ring
  have e2 : ∀ t, 𝒞.s i / 𝒞.d₂ i * t = 𝒞.s i * t / 𝒞.d₂ i := fun t => by ring
  have hcc : connectedComponent (𝒞.z₂ i).1 = connectedComponent (𝒞.z₁ i).1 := (connectedComponent_eq C.mem).symm
  have key : ∀ t u, 𝒞.fam.g₁ i t = 𝒞.fam.g₂ i u ↔ t * u = 1 := fun t u => by
    refine (C.symm_eq_iff _ _).trans ?_
    have h4 : 𝒞.s i / 𝒞.d₁ i * t * (𝒞.s i / 𝒞.d₂ i * u) = t * u := by
      have := h.s_sq
      field_simp
      rw [this]; ring
    rw [h4]
  have d1 : ∀ t, 𝒞.fam.g₁ i t ∈ 𝔅.ends.D (𝒞.z₁ i) ↔ ‖𝒞.s i * t‖ < 1 := fun t => by
    rw [mem_ends_symm]
    constructor
    · rintro ⟨w, hw, h3⟩
      rw [h.disc₁ w hw] at h3
      have h4 : w / 𝒞.d₁ i = 𝒞.s i / 𝒞.d₁ i * t := (𝒞.φ i).symm.injOn (t1 _) (t1 _) h3
      rw [e1, div_left_inj' h1] at h4
      rwa [← h4]
    · exact fun ht => ⟨_, ht, by rw [h.disc₁ _ ht, ← e1]; rfl⟩
  have d2 : ∀ t, 𝒞.fam.g₂ i t ∈ 𝔅.ends.D (𝒞.z₂ i) ↔ ‖𝒞.s i * t‖ < 1 := fun t => by
    rw [mem_ends_symm]
    constructor
    · rintro ⟨w, hw, h3⟩
      rw [h.disc₂ w hw] at h3
      have h4 : w / 𝒞.d₂ i = 𝒞.s i / 𝒞.d₂ i * t := (𝒞.φ' i).symm.injOn (t2 _) (t2 _) h3
      rw [e2, div_left_inj' h2] at h4
      rwa [← h4]
    · exact fun ht => ⟨_, ht, by rw [h.disc₂ _ ht, ← e2]; rfl⟩
  have s1 : ∀ t, (𝒞.φ i).symm t ∈ connectedComponent (𝒞.z₁ i).1 := fun t => by
    have h3 : (𝒞.φ i).symm t ∈ (𝒞.φ i).source := (𝒞.φ i).map_target (t1 t)
    have h4 : (𝒞.φ i).source = connectedComponent (𝒞.z₁ i).1 \ {(𝒞.z₂ i).1} := C.source
    rw [h4] at h3; exact h3.1
  have s2 : ∀ t, (𝒞.φ' i).symm t ∈ connectedComponent (𝒞.z₁ i).1 := fun t => by
    have h3 : (𝒞.φ' i).symm t ∈ (𝒞.φ' i).source := (𝒞.φ' i).map_target (t2 t)
    have h4 : (𝒞.φ' i).source = connectedComponent (𝒞.z₂ i).1 \ {(𝒞.z₁ i).1} := C'.source
    rw [h4, hcc] at h3; exact h3.1
  have z0 : (𝒞.z₁ i).1 = 𝒞.fam.g₁ i 0 := by change _ = (𝒞.φ i).symm (𝒞.s i / 𝒞.d₁ i * 0); rw [mul_zero]; exact C.symm_zero.symm
  have z0' : (𝒞.z₂ i).1 = 𝒞.fam.g₂ i 0 := by change _ = (𝒞.φ' i).symm (𝒞.s i / 𝒞.d₂ i * 0); rw [mul_zero]; exact C.symm_zero'.symm
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_, fun t => s1 _, fun t => s2 _, fun t u e => ?_, fun t u e => ?_, key, fun p hp => ?_, fun p hp => ?_, d1, d2, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra hlt
    have h3 : ‖𝒞.s i * 1‖ < 1 := by rw [mul_one]; exact not_le.1 hlt
    have h4 := (d1 1).2 h3
    have h5 := (d2 1).2 h3
    rw [← (key 1 1).2 (mul_one 1)] at h5
    have h6 := (isDiscs_ends (𝔅 := 𝔅) isClopen_univ univ fun _ _ => mem_univ _).disj _ trivial _ trivial _ h4 h5
    exact (C.source ▸ C.pos.1 : (𝒞.z₁ i).1 ∈ connectedComponent (𝒞.z₁ i).1 \ {(𝒞.z₂ i).1}).2 (congrArg Subtype.val h6)
  · obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hp
    rw [show (𝔅.chart (𝒞.fam.e₁ i).1).symm w = _ from h.disc₁ w hw]; exact s1 _
  · obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hp
    rw [show (𝔅.chart (𝒞.fam.e₂ i).1).symm w = _ from h.disc₂ w hw]; exact s2 _
  · exact mul_left_cancel₀ m1 ((𝒞.φ i).symm.injOn (t1 _) (t1 _) e)
  · exact mul_left_cancel₀ m2 ((𝒞.φ' i).symm.injOn (t2 _) (t2 _) e)
  · rcases C.cover hp with rfl | ⟨t, rfl⟩
    · exact Or.inl z0'
    · refine Or.inr ⟨(𝒞.s i / 𝒞.d₁ i)⁻¹ * t, ?_⟩
      change _ = (𝒞.φ i).symm _
      rw [mul_inv_cancel_left₀ m1]; rfl
  · rcases C'.cover (hcc.symm ▸ hp : p ∈ connectedComponent (𝒞.z₂ i).1) with rfl | ⟨t, rfl⟩
    · exact Or.inl z0
    · refine Or.inr ⟨(𝒞.s i / 𝒞.d₂ i)⁻¹ * t, ?_⟩
      change _ = (𝒞.φ' i).symm _
      rw [mul_inv_cancel_left₀ m2]; rfl
  · refine (congrArg (𝔅.ends.h (𝒞.z₁ i)) ?_).trans (ends_h_symm (𝔅 := 𝔅) (𝒞.z₁ i) ht.le)
    exact (congrArg (𝒞.φ i).symm (e1 t)).trans (h.disc₁ _ ht).symm
  · refine (congrArg (𝔅.ends.h (𝒞.z₂ i)) ?_).trans (ends_h_symm (𝔅 := 𝔅) (𝒞.z₂ i) ht.le)
    exact (congrArg (𝒞.φ' i).symm (e2 t)).trans (h.disc₂ _ ht).symm

end CylCoords

/-! ## 3. The removal -/

/-- Chains for fewer pairs. -/
theorem EndChain.of_dropFreeAll {S E ι : Type} {𝔓 : EndPairs E} {𝒵 : CylFamily S E ι} {K : List ι} {e e' : E} {c : ℂ} {l : List ι} (h : EndChain (𝔓.dropFreeAll 𝒵 K) 𝒵 e e' c l) : EndChain 𝔓 𝒵 e e' c l := by
  obtain ⟨h1, h2⟩ := EndPairs.dropFreeAll_eq 𝒵 K 𝔓
  induction h with
  | base he => rw [h1, h2]; exact .base _ ((EndPairs.mem_dropFreeAll 𝒵 K).1 he).1
  | up i _ ih => rw [h1, h2]; exact .up i ih
  | down i _ ih => rw [h1, h2]; exact .down i ih

namespace CylCoords

variable {𝒞 : CylCoords B ι} {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  {K₁ K₂ : List ι} {up : Ends B → Prop} {ℓ : Ends B → ℤ} {W : Set (NodedSurface.sigma Y).S}

variable (𝒞 a W) in
/-- The pairs in `W` which remain after the removal of the cylinders in `K₁` (with a free end) and `K₂`. -/
def rest (K₁ K₂ : List ι) : EndPairs (Ends B) := ((endPairs B a W).dropFreeAll 𝒞.fam K₁).dropAll 𝒞.fam K₂

variable (𝒞 W) in
/-- The other components of `W`. -/
def part (K₁ K₂ : List ι) : Set (NodedSurface.sigma Y).S := (W \ ⋃ i ∈ K₁, 𝒞.fam.C i) \ ⋃ i ∈ K₂, 𝒞.fam.C i

include hB

/-- **The glued surface without the cylinders.** -/
theorem exists_removed (hW : GluePart a W) (hc₁ : ∀ i ∈ K₁, 𝒞.IsCyl 𝔅 k i) (hc₂ : ∀ i ∈ K₂, 𝒞.IsCyl 𝔅 k i) (h₁ : FreeCylHyp W 𝔅.ends (endPairs B a W) 𝒞.fam K₁)
    (h₂ : CylHyp (W \ ⋃ i ∈ K₁, 𝒞.fam.C i) 𝔅.ends ((endPairs B a W).dropFreeAll 𝒞.fam K₁) 𝒞.fam up ℓ K₂)
    {F : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Prop} (hF0 : ∀ z, F z z) (hF : ∀ i ∈ K₁, ∀ p, F (𝒞.z₂ i).1 p → F ((endPairs B a W).σ (𝒞.z₁ i)).1 p) :
    ∃ Θ : (NodedSurface.sigma Y).S → (MultiDisks.glued 𝔅.𝒟 a hk).S, IsEndGluing 1 (𝒞.part W K₁ K₂) 𝔅.ends (𝒞.rest a W K₁ K₂) Θ (MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a)) ∧
      (∀ e ∈ (𝒞.rest a W K₁ K₂).A, (𝒞.rest a W K₁ K₂).c e ≠ 0 ∧ ∃ l, EndChain (endPairs B a W) 𝒞.fam e ((𝒞.rest a W K₁ K₂).σ e) ((𝒞.rest a W K₁ K₂).c e) l) ∧
      (∀ p ∈ MultiDisks.dom 𝔅.𝒟 a, p ∈ 𝒞.part W K₁ K₂ → p ∈ (𝒞.rest a W K₁ K₂).dom 𝔅.ends 1 (𝒞.part W K₁ K₂) ∧ Θ p = MultiDisks.proj 𝔅.𝒟 a hk p) ∧
      (∀ p ∈ (𝒞.rest a W K₁ K₂).dom 𝔅.ends 1 (𝒞.part W K₁ K₂), IsGoodMap (MultiDisks.withK k).j (MultiDisks.glued 𝔅.𝒟 a hk).j Θ p) ∧
      ∀ e : Ends B, e.1 ∈ (𝒞.rest a W K₁ K₂).dom 𝔅.ends 1 (𝒞.part W K₁ K₂) → ∃ p ∈ MultiDisks.dom 𝔅.𝒟 a, F e.1 p ∧ Θ e.1 = MultiDisks.proj 𝔅.𝒟 a hk p := by
  have hfin : Finite (Ends B) := (hB.finite_punct.union (NodedSurface.sigma Y).finite_nodalPts).to_subtype
  let P : ((NodedSurface.sigma Y).S → (MultiDisks.glued 𝔅.𝒟 a hk).S) → (NodedSurface.sigma Y).S → Prop := fun Θ p => IsGoodMap (MultiDisks.withK k).j (MultiDisks.glued 𝔅.𝒟 a hk).j Θ p
  have hcongr : ∀ Θ Θ', ∀ p, Θ' =ᶠ[𝓝 p] Θ → P Θ p → P Θ' p := fun Θ Θ' p e h => h.congr e
  have hcl : ∀ i, IsClosed (𝒞.fam.C i) := fun i => isClosed_connectedComponent
  have hchart : ∀ (ψ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (z : (NodedSurface.sigma Y).S), (MultiDisks.withK k).IsHolChart ψ z → ψ.target = univ → ∀ m : ℂ, ∀ Θ, ∀ e ∈ (endPairs B a W).A, ∀ b : ℂ, ∀ p ∈ 𝔅.ends.D e, ‖𝔅.ends.h e p‖ < 1 →
      P Θ (ψ.symm (m * (b * 𝔅.ends.h e p))) → P (fun q => Θ (ψ.symm (m * (b * 𝔅.ends.h e q)))) p := fun ψ z hψ ht m Θ e he b p hp _ h => by
    obtain ⟨φ, f1, f2, f3⟩ := exists_chart_withK hB he hk
    simp only [← mul_assoc, ← f2] at h ⊢
    exact IsGoodMap.comp_chart (X := MultiDisks.withK k) f3 hψ (by rw [f1]; exact hp) ht (m * b) h
  have hA : ∀ e ∈ ((endPairs B a W).dropFreeAll 𝒞.fam K₁).A, e ∈ (endPairs B a W).A := fun e he => ((EndPairs.mem_dropFreeAll _ _).1 he).1
  -- the centres of the discs
  have hcen : ∀ (e e' : Ends B), e.1 ∈ 𝔅.ends.D e' → e = e' := fun e e' h => by
    refine (isDiscs_ends (𝔅 := 𝔅) isClopen_univ univ fun _ _ => mem_univ _).disj e trivial e' trivial e.1 ?_ h
    exact mem_ends_symm.2 ⟨0, by rw [norm_zero]; exact one_pos, chart_symm_zero_of (𝔅 := 𝔅) e.2⟩
  let P₂ : ((NodedSurface.sigma Y).S → (MultiDisks.glued 𝔅.𝒟 a hk).S) → (NodedSurface.sigma Y).S → Prop := fun Θ p => p ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts → ∃ p₁ ∈ MultiDisks.dom 𝔅.𝒟 a, F p p₁ ∧ Θ p = MultiDisks.proj 𝔅.𝒟 a hk p₁
  have hP₂ : ∀ i ∈ K₁, ∀ Θ, ∀ e ∈ (endPairs B a W).A, e = (endPairs B a W).σ (𝒞.z₁ i) → ∀ b : ℂ, ∀ p ∈ 𝔅.ends.D e, P₂ Θ (𝒞.fam.g₂ i (b * 𝔅.ends.h e p)) → P₂ (fun q => Θ (𝒞.fam.g₂ i (b * 𝔅.ends.h e q))) p := fun i hi Θ e _ h1 b p hp h hp' => by
    obtain rfl : (⟨p, hp'⟩ : Ends B) = e := hcen ⟨p, hp'⟩ e hp
    have h0 : 𝔅.ends.h ⟨p, hp'⟩ p = 0 := by
      have h3 := ends_h_symm (𝔅 := 𝔅) ⟨p, hp'⟩ (w := 0) (by rw [norm_zero]; exact zero_le_one)
      rwa [chart_symm_zero_of (𝔅 := 𝔅) hp'] at h3
    have h2 : 𝒞.fam.g₂ i (b * 𝔅.ends.h ⟨p, hp'⟩ p) = (𝒞.z₂ i).1 := by
      change (𝒞.φ' i).symm (𝒞.s i / 𝒞.d₂ i * _) = _
      rw [h0, mul_zero, mul_zero]; exact (hc₁ i hi).coord.symm_zero'
    rw [h2] at h
    obtain ⟨p₁, h3, h4, h5⟩ := h (𝒞.z₂ i).2
    refine ⟨p₁, h3, ?_, (congrArg Θ h2).trans h5⟩
    have h6 := hF i hi p₁ h4
    rwa [← h1] at h6
  obtain ⟨Θ₁, a1, a2, a3'⟩ := FreeCylHyp.exists_dropFreeAll one_pos le_rfl (fun Θ p => P Θ p ∧ P₂ Θ p) (fun Θ Θ' p e h => ⟨hcongr Θ Θ' p e h.1, fun hp => by rw [e.eq_of_nhds]; exact h.2 hp⟩) K₁ (isEndGluing_proj hB hk hW) h₁ hW.clopen.isOpen (fun i _ => hcl i) (isTop_ends _)
    (fun i hi Θ e he h1 b p hp hn h => ⟨hchart _ _ (hc₁ i hi).coord.neg (hc₁ i hi).coord.target' _ Θ e he b p hp hn h.1, hP₂ i hi Θ e he h1 b p hp h.2⟩)
    fun p hp => ⟨isGoodMap_proj hk (dom_ends hB hW ▸ hp).2, fun _ => ⟨p, (dom_ends hB hW ▸ hp).2, hF0 p, rfl⟩⟩
  have a3 := fun p hp => (a3' p hp).1
  have ho : IsOpen (W \ ⋃ i ∈ K₁, 𝒞.fam.C i) := hW.clopen.isOpen.sdiff ((K₁.finite_toSet).isClosed_biUnion fun i _ => hcl i)
  obtain ⟨Θ, R, b1, b2, b3, b4, b5, b6⟩ := CylHyp.exists_dropAll one_pos le_rfl P hcongr K₂ a1 h₂ ho (fun i _ => hcl i) (isTop_ends _)
    (fun i hi Θ e he => hchart _ _ (hc₂ i hi).coord.pos (hc₂ i hi).coord.target _ Θ e (hA e he)) (fun i hi Θ e he => hchart _ _ (hc₂ i hi).coord.neg (hc₂ i hi).coord.target' _ Θ e (hA e he)) a3
  have hne : ∀ e ∈ ((endPairs B a W).dropFreeAll 𝒞.fam K₁).A, ((endPairs B a W).dropFreeAll 𝒞.fam K₁).c e ≠ 0 := fun e he => by
    rw [(EndPairs.dropFreeAll_eq _ _ _).2]; exact (hA e he).2.1
  have hR : R = _ := b4 hne
  rw [hR] at b1
  refine ⟨Θ, b1, fun e he => ?_, fun p hp hp' => ?_, b6, fun e he => ?_⟩
  · obtain ⟨l, h⟩ := b2 e he
    exact ⟨h₂.dropAll_c_ne one_pos le_rfl K₂ a1 hne e he, l, h.of_dropFreeAll⟩
  · obtain ⟨c1, c2⟩ := a2 p (by rw [dom_ends hB hW]; exact ⟨hp'.1.1, hp⟩) hp'.1.2
    obtain ⟨c3, c4⟩ := b5 p c1 hp'.2
    exact ⟨c3, c4.trans c2⟩
  · have h3 : e.1 ∈ ((endPairs B a W).dropFreeAll 𝒞.fam K₁).dom 𝔅.ends 1 (W \ ⋃ i ∈ K₁, 𝒞.fam.C i) := by
      refine ⟨he.1.1, fun e' he' hc hpe => ?_⟩
      obtain rfl := hcen e e' hpe
      have h4 : e ∈ (𝒞.rest a W K₁ K₂).A := (EndPairs.mem_dropAll K₂).2 ⟨he', fun i hi => ⟨fun h => he.1.2 (mem_biUnion (s := {i | i ∈ K₂}) hi (h ▸ (hc₂ i hi).isCyl.sub₁ (h ▸ hpe))), fun h => he.1.2 (mem_biUnion (s := {i | i ∈ K₂}) hi (h ▸ (hc₂ i hi).isCyl.sub₂ (h ▸ hpe)))⟩⟩
      have h5 := he.2 e h4 (h₂.dropAll_c_ne one_pos le_rfl K₂ a1 hne e h4) hpe
      have h0 : 𝔅.ends.h e e.1 = 0 := by
        have h3 := ends_h_symm (𝔅 := 𝔅) e (w := 0) (by rw [norm_zero]; exact zero_le_one)
        rwa [chart_symm_zero_of (𝔅 := 𝔅) e.2] at h3
      rw [h0, norm_zero, mul_zero] at h5
      exact absurd h5 (not_lt.2 (norm_nonneg _))
    obtain ⟨p₁, h6, h7, h8⟩ := (a3' _ h3).2 e.2
    exact ⟨p₁, h6, h7, (b5 _ h3 he.1.2).2.trans h8⟩

omit hB

/-! ## 4. The surface glued from the other components -/

variable {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {𝔅' : BuildingDisks C} {a' : MultiPar Y'} {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S}

variable (𝒞 𝔅 𝔅' a a' k k' W) in
/-- **`S'` is the part `W` of the domain without the cylinders**: `ε : S' → S` is a holomorphic open embedding onto the other components of `W`, which preserves the discs, the nodal pairs with the constant `0`, and the other nodal pairs in the following sense: they are joined by chains of cylinders in `S`,
and their constants are the products along the chains. -/
structure IsRemoval (K₁ K₂ : List ι) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) : Prop where
  emb : NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := MultiDisks.withK k') ε
  range : range ε = 𝒞.part W K₁ K₂
  mem : ∀ z ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts, ε z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts
  disc : ∀ z ∈ (NodedSurface.sigma Y').nodalPts, ∀ w : ℂ, ‖w‖ < 1 → ε ((𝔅'.chart z).symm w) = (𝔅.chart (ε z)).symm w
  zero_mem : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → a.at' z = 0 → z ∈ W → z' ∈ W → z ∈ 𝒞.part W K₁ K₂
  zero : ∀ x y, s(x, y) ∈ (NodedSurface.sigma Y').nodes ∧ a'.at' x = 0 ↔ s(ε x, ε y) ∈ (NodedSurface.sigma Y).nodes ∧ a.at' (ε x) = 0
  ends : ∀ e : Ends B, e ∈ (𝒞.rest a W K₁ K₂).A ↔ ∃ z ∈ (NodedSurface.sigma Y').nodalPts, a'.at' z ≠ 0 ∧ ε z = e.1
  chain : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y').nodes → a'.at' z ≠ 0 → ∃ x x', s(x, x') = s(z, z') ∧ ∀ (e e' : Ends B) (c : ℂ) (l : List ι), e.1 = ε x → e' ∈ (𝒞.rest a W K₁ K₂).A → c ≠ 0 →
    EndChain (endPairs B a W) 𝒞.fam e e' c l → e'.1 = ε x' ∧ c = a'.at' x

include hB in
/-- **The surface glued from `S'` is the part `[W]` of the surface glued from `S`.** -/
theorem exists_emb (hW : GluePart a W) {κ' : ℕ} {δ' : OrbitsStar H → ℝ} (hC : C.IsBuilding κ' δ') (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)) {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (hε : IsRemoval 𝒞 𝔅 a k W 𝔅' a' k' K₁ K₂ ε)
    (hc₁ : ∀ i ∈ K₁, 𝒞.IsCyl 𝔅 k i) (hc₂ : ∀ i ∈ K₂, 𝒞.IsCyl 𝔅 k i) (h₁ : FreeCylHyp W 𝔅.ends (endPairs B a W) 𝒞.fam K₁)
    (h₂ : CylHyp (W \ ⋃ i ∈ K₁, 𝒞.fam.C i) 𝔅.ends ((endPairs B a W).dropFreeAll 𝒞.fam K₁) 𝒞.fam up ℓ K₂)
    {F : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Prop} (hF0 : ∀ z, F z z) (hF : ∀ i ∈ K₁, ∀ p, F (𝒞.z₂ i).1 p → F ((endPairs B a W).σ (𝒞.z₁ i)).1 p) :
    ∃ Φ : (MultiDisks.glued 𝔅'.𝒟 a' hk').S → (MultiDisks.glued 𝔅.𝒟 a hk).S, NodedSurface.IsEmb (X := MultiDisks.glued 𝔅.𝒟 a hk) (Y := MultiDisks.glued 𝔅'.𝒟 a' hk') Φ ∧
      range Φ = MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a) ∧ (∀ ζ ζ', s(Φ ζ, Φ ζ') ∈ (MultiDisks.glued 𝔅.𝒟 a hk).nodes ↔ s(ζ, ζ') ∈ (MultiDisks.glued 𝔅'.𝒟 a' hk').nodes) ∧
      (∀ p ∈ MultiDisks.dom 𝔅'.𝒟 a', ε p ∈ MultiDisks.dom 𝔅.𝒟 a → Φ (MultiDisks.proj 𝔅'.𝒟 a' hk' p) = MultiDisks.proj 𝔅.𝒟 a hk (ε p)) ∧
      ∀ x ∈ MultiDisks.dom 𝔅'.𝒟 a', x ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts → ∃ p ∈ MultiDisks.dom 𝔅.𝒟 a, F (ε x) p ∧ Φ (MultiDisks.proj 𝔅'.𝒟 a' hk' x) = MultiDisks.proj 𝔅.𝒟 a hk p := by
  obtain ⟨Θ, b1, b2, b3, b4, b5⟩ := exists_removed (a := a) hB hk hW hc₁ hc₂ h₁ h₂ hF0 hF
  let ε' : Ends C → Ends B := fun z => ⟨ε z.1, hε.mem z.1 z.2⟩
  have hU := gluePart_univ a'
  have hdU : (endPairs C a' univ).dom 𝔅'.ends 1 univ = MultiDisks.dom 𝔅'.𝒟 a' := by rw [dom_ends hC hU, univ_inter]
  have hi : Injective ε := hε.emb.injective
  have hm : ∀ z ∈ (endPairs C a' univ).A, ε' z ∈ (𝒞.rest a W K₁ K₂).A := fun z hz => (hε.ends _).2 ⟨z.1, hz.1, hz.2.1, rfl⟩
  have hσ : ∀ z ∈ (endPairs C a' univ).A, (𝒞.rest a W K₁ K₂).σ (ε' z) = ε' ((endPairs C a' univ).σ z) ∧ (𝒞.rest a W K₁ K₂).c (ε' z) = (endPairs C a' univ).c z := fun z hz => by
    have hz1 := endPairs_mem_nodes hz
    have hz' := (isPairing_endPairs hC hU).mem z hz
    have key : ∀ y ∈ (endPairs C a' univ).A, ∀ x', (∀ (e e' : Ends B) (c : ℂ) (l : List ι), e.1 = ε y.1 → e' ∈ (𝒞.rest a W K₁ K₂).A → c ≠ 0 → EndChain (endPairs B a W) 𝒞.fam e e' c l → e'.1 = ε x' ∧ c = a'.at' y.1) →
        ((𝒞.rest a W K₁ K₂).σ (ε' y)).1 = ε x' ∧ (𝒞.rest a W K₁ K₂).c (ε' y) = a'.at' y.1 := fun y hy x' h => by
      obtain ⟨hc, l, hl⟩ := b2 _ (hm y hy)
      exact h (ε' y) _ _ l rfl (b1.pairs.mem _ (hm y hy)) hc hl
    obtain ⟨x, x', h0, h1⟩ := hε.chain z.1 _ hz1 hz.2.1
    rcases Sym2.eq_iff.1 h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h2, h3⟩ := key z hz _ h1
      exact ⟨Subtype.ext h2, h3⟩
    · obtain ⟨h2, h3⟩ := key _ hz' _ h1
      have h4 : (𝒞.rest a W K₁ K₂).σ (ε' ((endPairs C a' univ).σ z)) = ε' z := Subtype.ext h2
      have h5 := b1.pairs.invol _ (hm _ hz')
      have h6 := b1.pairs.c_σ _ (hm _ hz')
      rw [h4] at h5 h6
      exact ⟨h5, h6.trans (h3.trans (a'.at_eq_of_mem_nodes hz1).symm)⟩
  have hdisc : ∀ z ∈ (endPairs C a' univ).A, ∀ p, p ∈ 𝔅'.ends.D z ↔ ε p ∈ 𝔅.ends.D (ε' z) := fun z hz p => by
    rw [mem_ends_symm, mem_ends_symm]
    exact exists_congr fun w => and_congr_right fun hw => by
      change _ ↔ (𝔅.chart (ε z.1)).symm w = ε p
      rw [← hε.disc z.1 hz.1 w hw, hi.eq_iff]
  have G := b1.pullback hi hε.range (𝔇' := 𝔅'.ends) (𝔓' := endPairs C a' univ) ε' (fun z _ z' _ h => Subtype.ext (hi (congrArg Subtype.val h))) (fun e => by
      rw [hε.ends]
      constructor
      · rintro ⟨z, h1, h2, h3⟩; exact ⟨⟨z, Or.inr h1⟩, ⟨h1, h2, mem_univ _⟩, Subtype.ext h3⟩
      · rintro ⟨z, h1, rfl⟩; exact ⟨z.1, h1.1, h1.2.1, rfl⟩)
    (isPairing_endPairs hC hU).mem (fun z hz => (hσ z hz).1) (fun z hz => (hσ z hz).2) hdisc fun z hz p hp => by
      obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hp
      rw [ends_h_symm z hw.le, hε.disc z.1 hz.1 w hw]
      exact (ends_h_symm (ε' z) hw.le).symm
  have G' := isEndGluing_proj hC hk' hU
  rw [image_proj_univ hk'] at G'
  obtain ⟨e, hei, her, he⟩ := G'.exists_injective G
  rw [hdU] at he
  -- the points off the necks
  have hval : ∀ p ∈ MultiDisks.dom 𝔅'.𝒟 a', ε p ∈ MultiDisks.dom 𝔅.𝒟 a → e (MultiDisks.proj 𝔅'.𝒟 a' hk' p) = MultiDisks.proj 𝔅.𝒟 a hk (ε p) := fun p hp hp' =>
    (he p hp).trans (b3 _ hp' (hε.range ▸ mem_range_self p)).2
  have hdom : ∀ p ∈ MultiDisks.dom 𝔅'.𝒟 a', ε p ∈ (𝒞.rest a W K₁ K₂).dom 𝔅.ends 1 (𝒞.part W K₁ K₂) := fun p hp => by
    rw [← hdU] at hp
    refine ⟨hε.range ▸ mem_range_self p, fun e' he' hc hpe => ?_⟩
    obtain ⟨z, h1, h2, h3⟩ := (hε.ends e').1 he'
    have hz : (⟨z, Or.inr h1⟩ : Ends C) ∈ (endPairs C a' univ).A := ⟨h1, h2, mem_univ _⟩
    obtain rfl : ε' ⟨z, Or.inr h1⟩ = e' := Subtype.ext h3
    have h4 := (hdisc _ hz p).2 hpe
    have h5 := hp.2 _ hz h2 h4
    obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 h4
    rw [ends_h_symm _ hw.le] at h5
    rw [(hσ _ hz).2, hε.disc z h1 w hw]
    exact h5.trans_eq (congrArg (fun x => 1 * ‖x‖) (ends_h_symm (ε' ⟨z, Or.inr h1⟩) hw.le).symm)
  have good : ∀ ζ, IsGoodMap (MultiDisks.glued 𝔅'.𝒟 a' hk').j (MultiDisks.glued 𝔅.𝒟 a hk).j e ζ := fun ζ => by
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk' ζ
    have e1 : (fun q => e (MultiDisks.proj 𝔅'.𝒟 a' hk' q)) =ᶠ[𝓝 p] fun q => Θ (ε q) := by
      filter_upwards [MultiDisks.isOpen_dom.mem_nhds hp] with q hq using he q hq
    have g1 : IsGoodMap (MultiDisks.withK k').j (MultiDisks.glued 𝔅.𝒟 a hk).j (fun q => Θ (ε q)) p := by
      refine (b4 _ (hdom p hp)).comp (hε.emb.smooth p) ⟨_, (hε.emb.mdiff p).hasMFDerivAt, hε.emb.holo p⟩ ?_
      obtain ⟨g, g1, g2⟩ := hε.emb.inv p
      refine ⟨g, g1 p, g2, Eventually.of_forall g1, ?_⟩
      filter_upwards [hε.emb.emb.isOpen_range.mem_nhds ⟨p, rfl⟩] with x hx
      obtain ⟨q, rfl⟩ := hx
      exact congrArg ε (g1 q)
    have g2 := g1.congr e1
    obtain ⟨γ, c1, c2, c3, c4⟩ := MultiDisks.exists_local_inverse hk' hp
    refine ⟨(MultiDisks.contMDiffAt_iff_comp_proj hk' (n := ⊤) hp).2 g2.smooth, intertwines_of_proj hk' hp g2.holo, fun _ => ?_⟩
    have g3 : HasLocInv E2 E2 (fun q => e (MultiDisks.proj 𝔅'.𝒟 a' hk' q)) (γ (MultiDisks.proj 𝔅'.𝒟 a' hk' p)) := by
      rw [c1]
      exact g2.inv ⟨_, c3, fun q hq q' hq' h => (show γ _ = q from hq).symm.trans ((congrArg γ (hei h)).trans hq')⟩
    have g4 : HasLocInv E2 E2 γ (MultiDisks.proj 𝔅'.𝒟 a' hk' p) :=
      ⟨MultiDisks.proj 𝔅'.𝒟 a' hk', by rw [c1], by rw [c1]; exact MultiDisks.contMDiffAt_proj hk' hp, c4.mono fun _ h => h.2, by rw [c1]; exact c3⟩
    refine (HasLocInv.comp (Θ := fun q => e (MultiDisks.proj 𝔅'.𝒟 a' hk' q)) g3 g4 c2.continuousAt).congr ?_
    filter_upwards [c4] with x hx using by rw [hx.2]
  have hz' : ∀ z ∈ (NodedSurface.sigma Y').nodalPts, a'.at' z = 0 → a.at' (ε z) = 0 → e (MultiDisks.proj 𝔅'.𝒟 a' hk' z) = MultiDisks.proj 𝔅.𝒟 a hk (ε z) := fun z hz h1 h2 =>
    hval z ((MultiDisks.nodal_mem_dom_iff hz).2 h1) (MultiDisks.core_subset_dom (MultiDisks.mem_core_of_at ((hε.mem z (Or.inr hz)).elim (fun h => by
      obtain ⟨e0, h3, h4⟩ := hz
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 h4
      exact ⟨_, ((hε.zero z y).1 ⟨h3, h1⟩).1, Sym2.mem_mk_left _ _⟩) id) h2))
  refine ⟨e, NodedSurface.isEmb_of_good hei good, her, fun ζ ζ' => ⟨fun ht => ?_, fun ht => ?_⟩, hval, fun x hx hx' => ?_⟩
  · obtain ⟨z, z', h1, h2, h5, h6⟩ := (MultiDisks.mem_nodes_glued hk).1 ht
    have hn : ∀ x, x ∈ (NodedSurface.sigma Y).nodalPts → a.at' x = 0 → x ∈ MultiDisks.dom 𝔅.𝒟 a := fun x hx h => (MultiDisks.nodal_mem_dom_iff hx).2 h
    have hin : ∀ ζ z, z ∈ (NodedSurface.sigma Y).nodalPts → a.at' z = 0 → MultiDisks.proj 𝔅.𝒟 a hk z = e ζ → z ∈ W := fun ζ z h3 h4 h5 => by
      obtain ⟨w, ⟨hw, hw'⟩, h6⟩ : e ζ ∈ MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a) := her ▸ mem_range_self ζ
      exact mem_of_proj_eq hB hk hW hw' (hn z h3 h4) (h6.trans h5.symm) hw
    have h2' : a.at' z' = 0 := by rw [← a.at_eq_of_mem_nodes h1]; exact h2
    have w1 := hin ζ z ⟨_, h1, Sym2.mem_mk_left _ _⟩ h2 h5
    have w2 := hin ζ' z' ⟨_, h1, Sym2.mem_mk_right _ _⟩ h2' h6
    obtain ⟨x, rfl⟩ : z ∈ range ε := hε.range ▸ hε.zero_mem z z' h1 h2 w1 w2
    obtain ⟨x', rfl⟩ : z' ∈ range ε := hε.range ▸ hε.zero_mem z' _ (by rw [Sym2.eq_swap]; exact h1) h2' w2 w1
    obtain ⟨h3, h4⟩ := (hε.zero x x').2 ⟨h1, h2⟩
    refine (MultiDisks.mem_nodes_glued hk').2 ⟨_, _, h3, h4, hei ?_, hei ?_⟩
    · rw [hz' x ⟨_, h3, Sym2.mem_mk_left _ _⟩ h4 h2, h5]
    · rw [hz' x' ⟨_, h3, Sym2.mem_mk_right _ _⟩ (by rw [← a'.at_eq_of_mem_nodes h3]; exact h4) h2', h6]
  · obtain ⟨z, z', h1, h2, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk').1 ht
    obtain ⟨h3, h4⟩ := (hε.zero z z').1 ⟨h1, h2⟩
    rw [hz' z ⟨_, h1, Sym2.mem_mk_left _ _⟩ h2 h4, hz' z' ⟨_, h1, Sym2.mem_mk_right _ _⟩ (by rw [← a'.at_eq_of_mem_nodes h1]; exact h2) (by rw [← a.at_eq_of_mem_nodes h3]; exact h4)]
    exact (MultiDisks.mem_nodes_glued hk).2 ⟨_, _, h3, h4, rfl, rfl⟩
  · obtain ⟨p, h1, h2, h3⟩ := b5 ⟨ε x, hε.mem x hx'⟩ (hdom x hx)
    exact ⟨p, h1, h2, (he x hx).trans h3⟩

end CylCoords

end SFT
