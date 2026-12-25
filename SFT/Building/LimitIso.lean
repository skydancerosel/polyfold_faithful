import SFT.Building.LimitAngles

/-!
# The limits of isomorphisms of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.2 and Lecture 10.1; HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Appendix 5.2.

* `exists_sigmaIso`: isomorphisms of disjoint unions from isomorphisms of the pieces.
* **`IsoSeq.exists_iso`**: let `B_n → B` and `B'_n → B'`, and let `f_n : B_n → B'_n` be isomorphisms of buildings. Then the `f_n` converge to an isomorphism of buildings `F : B → B'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- Isomorphisms of the pieces, labelled by a third set. -/
theorem exists_sigmaIso {I I' J : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0} (p : J ≃ I) (p' : J ≃ I')
    (g : ∀ j, (X (p j)).Iso (X' (p' j))) : ∃ F : (NodedSurface.sigma X).Iso (NodedSurface.sigma X'), ∀ j q, F.φ (inc X (p j) q) = inc X' (p' j) ((g j).φ q) := by
  have h1 : ∀ c, ∃ e : (X c).Iso (X' ((p.symm.trans p') c)), ∀ j q q', inc X (p j) q = inc X c q' → inc X' _ (e.φ q') = inc X' (p' j) ((g j).φ q) := fun c => by
    obtain ⟨j, rfl⟩ := p.surjective c
    suffices h : ∀ k, k = j → ∃ e : (X (p j)).Iso (X' (p' k)), ∀ j' q q', inc X (p j') q = inc X (p j) q' → inc X' _ (e.φ q') = inc X' (p' j') ((g j').φ q) from
      h _ (p.symm_apply_apply j)
    rintro k rfl
    refine ⟨g k, fun j' q q' h => ?_⟩
    obtain rfl : j' = k := p.injective (congrArg Sigma.fst h)
    rw [inc_injective X _ h]
  choose e he using h1
  exact ⟨NodedSurface.sigmaIso (p.symm.trans p') e, fun j q => he _ _ _ _ rfl⟩

section Limits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}
  {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
  {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

/-- **The limit of a sequence of isomorphisms of buildings is an isomorphism of buildings**, and the isomorphisms converge to it, also in the necks. -/
theorem IsoSeq.exists_iso [T2Space Q] [CompactSpace Q] (S : IsoSeq κ δ L L' J) (A : AngleLim Φ B Bn) (A' : AngleLim Φ' B' Bn') (hδ : ∀ o, δ o < 2 * Real.pi) :
    ∃ F : (NodedSurface.sigma X).Iso (NodedSurface.sigma X'), B.Rel (B'.pull F) ∧ B'.top = B.top ∧ (∀ x, B'.orbit (F.φ x) = B.orbit x) ∧
      ∀ c t x, Near (Φ c) t x → ∃ c' t' x', (∀ n, (S.f n).φ (inc (Z n) c (t n)) = inc (Z' n) c' (t' n)) ∧ F.φ (inc X c x) = inc X' c' x' ∧ Near (Φ' c') t' x' := by
  obtain ⟨d, hd⟩ := S.exists_shift
  choose φ₀ hφ using S.exists_isLimit hd
  obtain ⟨F, hF⟩ := exists_sigmaIso S.p S.p' φ₀
  have hsurj : ∀ x : (NodedSurface.sigma X).S, ∃ j, ∃ q : (X (S.p j)).S, x = inc X (S.p j) q := fun x => by
    obtain ⟨c, q⟩ := x
    obtain ⟨j, rfl⟩ := S.p.surjective c
    exact ⟨j, q, rfl⟩
  have hfl : (B'.pull F).floor = B.floor := funext fun x => by
    obtain ⟨j, q, rfl⟩ := hsurj x
    exact (congrArg B'.floor (hF j q)).trans ((hφ j).floor q)
  have hif : (B'.pull F).IsIface = B.IsIface := by funext z z'; simp only [BuildingData.IsIface, hfl]
  have hB' := S.isBuilding'.pull F S.three_le S.pos
  have hr : B.Rel (B'.pull F) := by
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_, hfl, ?_, fun x hx => ?_, d, fun x hx => ?_⟩
    · obtain ⟨j, q, rfl⟩ := hsurj x
      change F.φ _ ∈ B'.neg ↔ _
      rw [hF]
      refine (hφ j).free (A := fun B => B.neg) (fun B => fun x hx => Or.inl (Or.inl hx)) L.neg_iff L'.neg_iff (fun n y => ?_) q
      rw [← S.f_inc, ← (S.rel n).neg]; rfl
    · obtain ⟨j, q, rfl⟩ := hsurj x
      change F.φ _ ∈ B'.mark ↔ _
      rw [hF]
      refine (hφ j).free (A := fun B => B.mark) (fun B => fun x hx => Or.inl (Or.inr hx)) L.mark_iff L'.mark_iff (fun n y => ?_) q
      rw [← S.f_inc, ← (S.rel n).mark]; rfl
    · obtain ⟨j, q, rfl⟩ := hsurj x
      change F.φ _ ∈ B'.pos ↔ _
      rw [hF]
      refine (hφ j).free (A := fun B => B.pos) (fun B => fun x hx => Or.inr hx) L.pos_iff L'.pos_iff (fun n y => ?_) q
      rw [← S.f_inc, ← (S.rel n).pos]; rfl
    · funext z z'
      by_cases h : B.IsIface z z'
      · obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
        obtain ⟨j, rfl⟩ := S.p.surjective c
        ext w
        have h1 := (hφ j).angle A A' h w
        rw [← hF, ← hF, ← D_piece F (φ₀ j) (hF j), ← D_piece F (φ₀ j) (hF j)] at h1
        exact h1
      · rw [S.isBuilding.angle_empty z z' h, hB'.angle_empty z z' (by rwa [hif])]
    · obtain ⟨j, q, rfl⟩ := hsurj x
      exact (congrArg B'.u (hF j q)).trans ((hφ j).u hx)
    · obtain ⟨j, q, rfl⟩ := hsurj x
      exact (congrArg B'.a (hF j q)).trans ((hφ j).of_notMem hx).2.2
  refine ⟨F, hr, S.levels.1, fun x => congrFun (S.isBuilding.orbit_eq hB' S.three_le (fun o => (S.pos o).le) hδ hr) x, fun c t x ht => ?_⟩
  obtain ⟨j, rfl⟩ := S.p.surjective c
  exact ⟨_, _, _, fun n => S.f_inc n j (t n), hF j x, (hφ j).near t x ht⟩

end Limits

end SFT
