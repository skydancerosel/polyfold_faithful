import SFT.Building.IndexGlueC1

/-!
# The index near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, Lectures 8 and 10; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.7.

* `Building.HasTriv.mu_eq`, `HasTriv.c1_eq`: `μ` and `c₁` depend only on the trivializations of the periodic orbits.
* **`Building.index_sub_low`**: the index of the linearized operator with all asymptotic constants, minus `2` for every interface pair, is the number of the index formula with the free punctures.
* **`ChartData.eventually_index`**: for `p` near the centre of a chart at `α` the numbers `ind - 2 #interfaces` of `Ψ(p)` and `α` agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)
open SFT.EndSystem.EndBundle SFT.Global

noncomputable section

namespace SFT

open BuildingDisks SmallDiskStructure Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ} {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} {𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u} {𝒪' : OrbitData (β.ends δ) J β.data.a β.data.u}

/-- **`μ` depends only on the orbit and its trivialization.** -/
theorem HasTriv.mu_eq (h : HasTriv ψ 𝒪) (h' : HasTriv ψ 𝒪') {x : (α.ends δ).Γ} {y : (β.ends δ).Γ} (hxy : α.data.orbit x.1 = β.data.orbit y.1) : 𝒪.mu x = 𝒪'.mu y := by
  obtain ⟨R, hR⟩ := α.isBuilding.exists_orbit x.2
  obtain ⟨a1, a2⟩ := h x R hR
  obtain ⟨b1, b2⟩ := h' y R (hxy ▸ hR)
  have key : ∀ (P₁ P₂ : PeriodicOrbit E Q) (ψ₁ ψ₂ : SpecialCoord J (stdCS (n - 1))) (_ : P₁ = P₂) (_ : ψ₁ = ψ₂) (a1 : IsReebOrbit H P₁) (a2 : IsReebOrbit H P₂) (b1 : ψ₁.IsFor P₁) (b2 : ψ₂.IsFor P₂)
      (c1 : P₁.IsNondegenerate H) (c2 : P₂.IsNondegenerate H), orbitIndex a1 b1 c1 = orbitIndex a2 b2 c2 := by
    rintro P₁ _ ψ₁ _ rfl rfl _ _ _ _ _ _; rfl
  exact key _ _ _ _ (a1.trans b1.symm) (a2.trans b2.symm) _ _ _ _ _ _

theorem HasTriv.muF_eq (h : HasTriv ψ 𝒪) (h' : HasTriv ψ 𝒪') {x : α.dom.S} {y : β.dom.S} (hx : x ∈ (α.ends δ).Γ) (hy : y ∈ (β.ends δ).Γ) (hxy : α.data.orbit x = β.data.orbit y) : muF 𝒪 x = muF 𝒪' y := by
  rw [muF, muF, dif_pos hx, dif_pos hy]
  exact h.mu_eq h' hxy

/-- At the interfaces the trivializations agree. -/
theorem HasTriv.iface (h : HasTriv ψ 𝒪) (x y : (α.ends δ).Γ) (hxy : α.data.IsIface x y) : 𝒪.mu x = 𝒪.mu y := h.mu_eq h (α.isBuilding.orbit_iface _ _ hxy)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- **`c₁` depends only on the trivializations of the orbits.** -/
theorem HasTriv.c1_eq [Nonempty α.dom.S] {𝒪₁ : OrbitData (α.ends δ) J α.data.a α.data.u} (h : HasTriv ψ 𝒪) (h₁ : HasTriv ψ 𝒪₁) (hl : ∀ m, α.IsLevel δ m) : 𝒪.c1 𝒜 (isSmoothCylMap hl) = 𝒪₁.c1 𝒜 (isSmoothCylMap hl) := by
  let _ : Fintype (α.ends δ).Γ := (α.ends δ).finite.fintype
  obtain ⟨D⟩ := nonempty_punctChoice (isSmoothCylMap hl)
  have e1 := index_linearized_all 𝒜 hl 𝒪 D le_rfl 0
  have e2 := index_linearized_all 𝒜 hl 𝒪₁ D le_rfl 0
  have e3 : ∑ x, 𝒪.sgn x * 𝒪.mu x = ∑ x, 𝒪₁.sgn x * 𝒪₁.mu x := Finset.sum_congr rfl fun x _ => by
    have e4 : 𝒪.sgn x = 𝒪₁.sgn x := by
      rcases x.2 with hx | hx
      · rw [sgn_pos 𝒪 x hx, sgn_pos 𝒪₁ x hx]
      · rw [sgn_neg 𝒪 x hx, sgn_neg 𝒪₁ x hx]
    rw [e4, h.mu_eq h₁ rfl]
  rw [e1, e3] at e2
  linarith

/-- **The index minus the number of the conditions at the interfaces**: the number of the index formula with the free punctures. -/
theorem index_sub_low [Nonempty α.dom.S] [Fintype (α.ends δ).Γ] (hl : ∀ m, α.IsLevel δ m) (h : HasTriv ψ 𝒪) (D : PunctChoice (α.ends δ) J α.data.a α.data.u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low α).ncard =
      n * α.dom.nodalEuler univ - (n - 1) * (α.data.pos.ncard + α.data.neg.ncard) + (∑ᶠ x ∈ α.data.pos, muF 𝒪 x - ∑ᶠ x ∈ α.data.neg, muF 𝒪 x) + 2 * 𝒪.c1 𝒜 (isSmoothCylMap hl) := by
  rw [index_linearized_all 𝒜 hl 𝒪 D hℓ m, sum_mu hl 𝒪 h.iface, ncard_ends hl]
  have h1 : (1 + α.dom.conn.nodes.ncard - α.dom.conn.arithGenus : ℤ) = halfEuler (univ : Set α.dom.S) := (NodedSurface.halfEuler_nodal α.dom.conn).symm
  have h2 : α.dom.nodalPts.ncard = 2 * α.dom.nodes.ncard := ncard_nodalPts_eq α.dom
  rw [h1, NodedSurface.nodalEuler, inter_univ, h2, ncard_nodes (α := α)]
  push_cast; ring

/-- **Two buildings with the same free data and the same `c₁`** have the same number `ind - 2 #interfaces`. -/
theorem index_sub_low_eq [Nonempty α.dom.S] [Nonempty β.dom.S] [Fintype (α.ends δ).Γ] [Fintype (β.ends δ).Γ] (hl : ∀ m, α.IsLevel δ m) (hl' : ∀ m, β.IsLevel δ m) (h : HasTriv ψ 𝒪) (h' : HasTriv ψ 𝒪')
    (f : α.dom.S → β.dom.S) (hf : BijOn f α.data.pos β.data.pos) (hf' : BijOn f α.data.neg β.data.neg) (ho : ∀ x ∈ α.data.pos ∪ α.data.neg, β.data.orbit (f x) = α.data.orbit x)
    (hE : α.dom.nodalEuler univ = β.dom.nodalEuler univ) (hc : 𝒪.c1 𝒜 (isSmoothCylMap hl) = 𝒪'.c1 𝒜 (isSmoothCylMap hl'))
    (D : PunctChoice (α.ends δ) J α.data.a α.data.u) (D' : PunctChoice (β.ends δ) J β.data.a β.data.u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low α).ncard =
      fredholmIndex ((D'.fields 𝒜 (isSmoothCylMap hl')).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low β).ncard := by
  rw [index_sub_low 𝒜 hl h D hℓ m, index_sub_low 𝒜 hl' h' D' hℓ m, hE, hc, ← hf.image_eq, ← hf'.image_eq, hf.injOn.ncard_image, hf'.injOn.ncard_image, finsum_mem_image hf.injOn, finsum_mem_image hf'.injOn]
  have e1 : ∑ᶠ x ∈ α.data.pos, muF 𝒪 x = ∑ᶠ x ∈ α.data.pos, muF 𝒪' (f x) := finsum_mem_congr rfl fun x hx =>
    h.muF_eq h' (Or.inl (Or.inl hx)) (Or.inl (Or.inl (hf.mapsTo hx))) (ho x (Or.inl hx)).symm
  have e2 : ∑ᶠ x ∈ α.data.neg, muF 𝒪 x = ∑ᶠ x ∈ α.data.neg, muF 𝒪' (f x) := finsum_mem_congr rfl fun x hx =>
    h.muF_eq h' (Or.inr (Or.inl hx)) (Or.inr (Or.inl (hf'.mapsTo hx))) (ho x (Or.inr hx)).symm
  rw [e1, e2]

end Building

/-- **The index near the centre of a chart.** Let `α` be the building at the centre, of all classes. For `p` near the centre, if `Ψ(p)` is of all classes, `ind Ψ(p) - 2 #interfaces(Ψ(p)) = ind α - 2 #interfaces(α)`. -/
theorem ChartData.eventually_index [CompactSpace Q] (X : ChartData δ) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (hl : ∀ m, (bld X.hB).IsLevel δ m) [Nonempty (NodedSurface.sigma X.Y).S]
    [Fintype ((bld X.hB).ends δ).Γ] (D : PunctChoice ((bld X.hB).ends δ) J X.B.a X.B.u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∀ᶠ p in 𝓝 X.center, ∀ (hp : p ∈ X.O) (hl' : ∀ m, (glued p hp).IsLevel δ m) (_ : Nonempty (glued p hp).dom.S) (_ : Fintype ((glued p hp).ends δ).Γ)
      (D' : PunctChoice ((glued p hp).ends δ) J (glued p hp).data.a (glued p hp).data.u),
      fredholmIndex ((D.fields 𝒜 (Building.isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (Building.low (bld X.hB)).ncard =
        fredholmIndex ((D'.fields 𝒜 (Building.isSmoothCylMap hl')).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (Building.low (glued p hp)).ncard := by
  obtain ⟨γ, ψ, hψ⟩ := exists_trivs J
  obtain ⟨𝒪, h1, h2⟩ := X.exists_c1_eq 𝒜 hl hψ
  filter_upwards [h2] with p h2 hp hl' hne hfi D'
  obtain ⟨𝒪', h3, h4⟩ := h2 hp hl' hne
  have hcore : ∀ x ∈ X.B.pos ∪ X.B.neg, x ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := fun x hx => X.𝓕.𝔅.free_subset_core _ (hx.elim Or.inr fun h => Or.inl (Or.inl h))
  exact Building.index_sub_low_eq (α := bld X.hB) (β := glued p hp) 𝒜 hl hl' h1 h3 (pr p)
    ⟨mapsTo_image _ _, fun x hx y hy h => MultiDisks.injOn_core _ (hcore x (Or.inl hx)) (hcore y (Or.inl hy)) h, surjOn_image _ _⟩
    ⟨mapsTo_image _ _, fun x hx y hy h => MultiDisks.injOn_core _ (hcore x (Or.inr hx)) (hcore y (Or.inr hy)) h, surjOn_image _ _⟩
    (fun x hx => orbit_glued hp (MultiDisks.core_subset_dom (hcore x hx))) (NodedSurface.nodalEuler_glued_univ _ _).symm h4 D D' hℓ m

end SFT
