import SFT.Filler.SectionKernel
import SFT.Building.FilledCollarCore
import SFT.Orientation.FloorSections
import GWMemoir.General.FilledIndexCentre

/-!
# The rank of the linear conditions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7.

The local model at a building is cut out by the slice, one real condition for every floor, and by the constraints at the additional points, two real conditions for every point: a constraint of the first kind is `u(z) ∈ H_z` with
`codim H_z = 2`, one of the second kind `u(z) ∈ H_z` with `codim H_z = 1` and `a(z) - ℓ = ā_z`. The conditions are independent, already on the sections without a change of the parameters at the punctures.

* **`linIndex_constrained`**: if `T ∘ i = D` on the kernel of a surjective map `c : S → V`, and the injective map `i : ker c → X` has the image `ker q` for a surjective `q : X → G`, then `ind T = ind D + dim G - dim V`.
* **`exists_sec_values`**: sections of the bundle with prescribed values at finitely many points.
* `conV`: the linear conditions on the sections, `conV_eq_zero_iff`: they are those of `conMap`; **`surjective_conV`**, **`finrank_conV`**: they are independent, and their number is `(top + 1) + 2 #P`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. Linear algebra -/

section Algebra

variable {X S F V G : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup S] [Module ℝ S] [AddCommGroup F] [Module ℝ F] [AddCommGroup V] [Module ℝ V] [AddCommGroup G] [Module ℝ G]

/-- **The index of an operator with parameters and conditions.** -/
theorem linIndex_constrained [FiniteDimensional ℝ V] [FiniteDimensional ℝ G] {T : X →ₗ[ℝ] F} {D : S →ₗ[ℝ] F} (hT : HasFiniteIndex T) (hD : HasFiniteIndex D) {c : S →ₗ[ℝ] V} (hc : Surjective c)
    {q : X →ₗ[ℝ] G} (hq : Surjective q) {i : LinearMap.ker c →ₗ[ℝ] X} (hi : Injective i) (hr : LinearMap.range i = LinearMap.ker q) (h : ∀ w, T (i w) = D w) :
    linIndex T = linIndex D + finrank ℝ G - finrank ℝ V := by
  have f1 : FiniteDimensional ℝ (X ⧸ LinearMap.range i) := by rw [hr]; exact (q.quotKerEquivOfSurjective hq).symm.finiteDimensional
  have f2 : FiniteDimensional ℝ (S ⧸ LinearMap.range (LinearMap.ker c).subtype) := by rw [Submodule.range_subtype]; exact (c.quotKerEquivOfSurjective hc).symm.finiteDimensional
  obtain ⟨a1, a2⟩ := linIndex_of_injective hi
  obtain ⟨b1, b2⟩ := linIndex_of_injective (i := (LinearMap.ker c).subtype) (Submodule.subtype_injective _)
  have e1 : finrank ℝ (X ⧸ LinearMap.range i) = finrank ℝ G := by rw [hr]; exact (q.quotKerEquivOfSurjective hq).finrank_eq
  have e2 : finrank ℝ (S ⧸ LinearMap.range (LinearMap.ker c).subtype) = finrank ℝ V := by rw [Submodule.range_subtype]; exact (c.quotKerEquivOfSurjective hc).finrank_eq
  have h3 := linIndex_comp a1 hT
  have h4 := linIndex_comp b1 hD
  have h5 : T ∘ₗ i = D ∘ₗ (LinearMap.ker c).subtype := LinearMap.ext h
  rw [h5, h4, a2, b2, e1, e2] at h3
  linarith

end Algebra

/-! ## 2. Sections with prescribed values -/

namespace EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ}

/-- **A section with a prescribed value at the point `z`**, and support in a given neighbourhood of `z`. -/
theorem exists_sec_value (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) {z : X.S} (hz : z ∉ W.pts) {U : Set X.S} (hU : U ∈ 𝓝 z) {w : F} (hw : B.P z w = w) :
    ∃ v : (sec hB ℓ hℓ) m, sev hB hℓ m z v = w ∧ ∀ y ∉ U, sev hB hℓ m y v = 0 := by
  have h0 : U ∩ W.ptsᶜ ∈ 𝓝 z := inter_mem hU (W.finite_pts.isClosed.isOpen_compl.mem_nhds hz)
  obtain ⟨χ, a1, a2, hs⟩ := exists_cutoff_near z h0
  have h0' : ∀ y, y ∉ U ∩ W.ptsᶜ → χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h' => hy (hs h')
  let g : X.S → F := fun y => χ y • B.P y w
  have g0 : ∀ y ∈ W.pts, g y = 0 := fun y hy => by simp only [g]; rw [h0' y fun h' => h'.2 hy, zero_smul]
  obtain ⟨v, hv⟩ := exists_sec_of_smooth (h := g) hB hℓ (fun y hy => (a1 y).smul ((B.P_coeff.smooth y hy).clm_apply contMDiffAt_const))
    (fun y hy => by simp only [g, map_smul, B.P_P y hy]) (fun x hx => g0 x (Or.inl hx)) (fun x y hxy => by rw [g0 x (EndSystem.mem_pts_left W hxy), g0 y (EndSystem.mem_pts_right W hxy)])
    (fun x hx => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      have h5 : (tsupport χ)ᶜ ∈ 𝓝 x := (isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => (hs h').2 hx
      obtain ⟨s, h6⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds h5)
      refine ⟨φ, hφ, fun k m => (end_zero (W.w_nonneg m x)).congr (s₁ := s) fun p hp => ?_⟩
      have h7 : χ (X.polar φ p) = 0 := image_eq_zero_of_notMem_tsupport (h6 p hp).2
      simp only [g, h7, zero_smul, h0' x fun h' => h'.2 hx, sub_zero]) m
  refine ⟨v, ?_, fun y hy => ?_⟩
  · rw [hv]; simp only [g]; rw [a2, one_smul, hw]
  · rw [hv]; simp only [g]; rw [h0' y fun h' => hy h'.1, zero_smul]

/-- **Sections with prescribed values at finitely many points.** -/
theorem exists_sec_values (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) (P : Finset X.S) (hP : ∀ z ∈ P, z ∉ W.pts) (w : X.S → F) (hw : ∀ z ∈ P, B.P z (w z) = w z) :
    ∃ v : (sec hB ℓ hℓ) m, ∀ z ∈ P, sev hB hℓ m z v = w z := by
  classical
  have h1 : ∀ z, ∃ v : (sec hB ℓ hℓ) m, z ∈ P → sev hB hℓ m z v = w z ∧ ∀ y ∈ P, y ≠ z → sev hB hℓ m y v = 0 := fun z => by
    by_cases hz : z ∈ P
    · have hU : ((P.erase z : Finset X.S) : Set X.S)ᶜ ∈ 𝓝 z := (P.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => Finset.notMem_erase z P (Finset.mem_coe.1 h)
      obtain ⟨v, h2, h3⟩ := exists_sec_value hB hℓ m (hP z hz) hU (hw z hz)
      exact ⟨v, fun _ => ⟨h2, fun y hy hyz => h3 y fun h => h (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyz, hy⟩))⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose v hv using h1
  refine ⟨∑ z ∈ P, v z, fun z hz => ?_⟩
  rw [map_sum, Finset.sum_eq_single z (fun y hy hyz => (hv y hy).2 z hz hyz.symm) fun h => absurd hz h]
  exact (hv z hz).1

end EndSystem.EndBundle

namespace Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 3. The conditions on the sections -/

variable (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

/-- The number of the conditions on the `ℝ`-component at `z`: one for a constraint of the second kind. -/
def levN (z : X.Srf.S) : ℕ := if (X.K.type z).lev.isSome then 1 else 0

/-- **The conditions on the sections** `h`: the averages of `h_ℝ` over the anchors, `Dh_z(u(z)) h_Q(z)`, and `h_ℝ(z)` for a constraint of the second kind. -/
def conV : (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0 →L[ℝ] (Fin (X.B.top + 1) → ℝ) × ((z : X.K.pts) → RN (X.K.type z).d × (Fin (levN X z) → ℝ)) :=
  ((ContinuousLinearMap.pi fun i => meanL 𝒜 h X.A i).comp (ContinuousLinearMap.inr ℝ (NPar X.B) ((EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0))).prod
    (ContinuousLinearMap.pi fun z => ((trL 𝒜.emb (X.K.type z).H (X.B.u z)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ))).prod
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ (Fin X.N → ℝ)) ∘L sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (z : X.Srf.S))

variable {X 𝒜 h}

theorem conV_fst (v : (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0) (i : Fin (X.B.top + 1)) :
    (conV X 𝒜 h v).1 i = ((X.A.Υ i).card : ℝ)⁻¹ * ∑ x ∈ X.A.Υ i, (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 x v).1 := meanL_apply (𝒜 := 𝒜) (h := h) X.A i (SecSp.mk 0 v)

theorem conV_snd (v : (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0) (z : X.K.pts) :
    (conV X 𝒜 h v).2 z = (trL 𝒜.emb (X.K.type z).H (X.B.u z) (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (z : X.Srf.S) v).2, fun _ => (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (z : X.Srf.S) v).1) := rfl

/-- **They are the conditions `conMap`**, for the sections without a change of the parameters. -/
theorem conV_eq_zero_iff (v : (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0) : conV X 𝒜 h v = 0 ↔ conMap 𝒜 h X.K (SecSp.mk 0 v) = 0 := by
  rw [conMap_eq_zero_iff, Prod.ext_iff, funext_iff, funext_iff, Subtype.forall]
  refine and_congr Iff.rfl (forall₂_congr fun z hz => ?_)
  rw [conV_snd, Prod.ext_iff]
  refine and_congr Iff.rfl ?_
  rw [funext_iff]
  change (∀ _ : Fin (levN X z), (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 z v).1 = 0) ↔ ∀ r, (X.K.type z).lev = some r → (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 z v).1 = 0
  rcases hl : (X.K.type z).lev with _ | r
  · have e : levN X z = 0 := by rw [levN, hl]; rfl
    exact ⟨fun _ r hr => absurd hr (by simp), fun _ j => (Fin.elim0 (e ▸ j))⟩
  · have e : levN X z = 1 := by rw [levN, hl]; rfl
    exact ⟨fun h1 _ _ => h1 ⟨0, by omega⟩, fun h1 _ => h1 r rfl⟩

/-- The anchors are neither punctures nor nodal points. -/
theorem anchor_notMem_pts {i : Fin (X.B.top + 1)} {x : X.Srf.S} (hx : x ∈ X.A.Υ i) : x ∉ (endSystem δ X.hB).pts := fun hc =>
  X.anchorsOff i x hx x ((mem_pts_iff X.hB).1 hc) (X.𝓕.𝔅.mem_disc ((mem_pts_iff X.hB).1 hc))

/-- The additional points are neither punctures nor nodal points. -/
theorem con_notMem_pts {z : X.Srf.S} (hz : z ∈ X.K.pts) : z ∉ (endSystem δ X.hB).pts := fun hc =>
  X.K.off_disc hz ((mem_pts_iff X.hB).1 hc) (X.𝓕.𝔅.mem_disc ((mem_pts_iff X.hB).1 hc))

/-- **The conditions are independent.** -/
theorem surjective_conV : Surjective (conV X 𝒜 h) := by
  classical
  rintro ⟨m, w⟩
  choose x hx using X.A.nonempty
  have hdis : ∀ {i j}, ∀ y ∈ X.A.Υ i, y = x j → j = i := fun {i j} y hy e => by
    have h1 := X.A.floor i y hy
    have h2 := X.A.floor j (x j) (hx j)
    rw [e, h2] at h1
    exact Fin.ext h1
  have hder : ∀ z : X.K.pts, ∃ v : E, (X.K.type z).H.der (X.B.u z) v = (w z).1 := fun z => by
    rw [← (X.con z z.2).2.2.1.center]
    exact (X.K.type z).H.surj_der _
  choose v hv using hder
  let r : X.K.pts → ℝ := fun z => if h : 0 < levN X z then (w z).2 ⟨0, h⟩ else 0
  let g : X.Srf.S → ℝ × (Fin X.N → ℝ) := fun y => if hy : y ∈ X.K.pts then (r ⟨y, hy⟩, tanMap E (emC X.L) (X.B.u y) (v ⟨y, hy⟩)) else (∑ j, if y = x j then ((X.A.Υ j).card : ℝ) * m j else 0, 0)
  obtain ⟨s, hs⟩ := exists_sec_values (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (X.K.pts ∪ Finset.univ.biUnion X.A.Υ) (fun y hy => by
      rcases Finset.mem_union.1 hy with hy | hy
      · exact con_notMem_pts hy
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hy
        exact anchor_notMem_pts hi) g fun y _ => by
    by_cases hy : y ∈ X.K.pts
    · simp only [g, dif_pos hy]
      exact 𝒜.aP_tv _ _
    · simp only [g, dif_neg hy]
      have h1 := 𝒜.aP_tv (q := X.B.u y) (∑ j, if y = x j then ((X.A.Υ j).card : ℝ) * m j else 0) 0
      have h2 : Ambient.tv (emC X.L) (X.B.u y) (∑ j, if y = x j then ((X.A.Υ j).card : ℝ) * m j else 0) (0 : E) = (∑ j, if y = x j then ((X.A.Υ j).card : ℝ) * m j else 0, 0) := Prod.ext rfl (map_zero _)
      rw [h2] at h1; exact h1
  refine ⟨s, Prod.ext (funext fun i => ?_) (funext fun z => ?_)⟩
  · have hc : ((X.A.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hx i))
    rw [conV_fst]
    have h1 : ∑ y ∈ X.A.Υ i, (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y s).1 = ((X.A.Υ i).card : ℝ) * m i := by
      have h2 : ∀ y ∈ X.A.Υ i, (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y s).1 = if y = x i then ((X.A.Υ i).card : ℝ) * m i else 0 := fun y hy => by
        have hK : y ∉ X.K.pts := fun hK => (X.con y hK).2.1 i hy
        rw [hs y (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩))]
        simp only [g, dif_neg hK]
        exact Finset.sum_eq_single i (fun j _ hj => if_neg fun e => hj (hdis y hy e)) fun h' => absurd (Finset.mem_univ _) h'
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' (X.A.Υ i) (x i), if_pos (hx i)]
    rw [h1, inv_mul_cancel_left₀ hc]
  · rw [conV_snd, hs z (Finset.mem_union_left _ z.2)]
    simp only [g, dif_pos z.2]
    refine Prod.ext ((trL_tan 𝒜.emb _ _ _).trans (hv z)) (funext fun j => ?_)
    have hj : 0 < levN X z := j.pos
    have h1 : levN X z ≤ 1 := by rw [levN]; split_ifs <;> omega
    have h2 : j = ⟨0, hj⟩ := Fin.ext (by have := j.2; change j.1 = 0; omega)
    change r z = _
    simp only [r, dif_pos hj, h2]

/-- **The number of the conditions**: one for every floor and two for every additional point. -/
theorem finrank_conV : finrank ℝ ((Fin (X.B.top + 1) → ℝ) × ((z : X.K.pts) → RN (X.K.type z).d × (Fin (levN X z) → ℝ))) = X.B.top + 1 + 2 * X.K.pts.card := by
  have h1 : ∀ z : X.K.pts, finrank ℝ (RN (X.K.type z).d × (Fin (levN X z) → ℝ)) = 2 := fun z => by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun, (X.K.type z).codim, levN]
    split_ifs <;> rfl
  rw [finrank_prod, finrank_fin_fun, finrank_pi_fintype, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm X.K.pts.card]

end Filler

end SFT
