import SFT.MarkedInvariance.FormBlocks

/-!
# The form `τ ∧ Ω_w(b)` with heights on the faces with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the comparison of the forms `Θ` and `Θ + dβ`; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 2.3.8 and Theorem 2.3.16.

A building with two floors is `join v u`, with `v` below and `u` above. One of the two floors contains the constant sphere `c`.

* `Building.sphereMark_of_agree`: the points of the sphere of a floor are those of the joined building.
* **`Building.blockMultiset_join_upper`**: if `c` lies on `u`, then the values `(s(z), u(z))` are those of `u` and the values `(0, u(z))` at the marked points of `v`. **`Building.blockMultiset_join_lower`**: if `c` lies on `v`, then they are those of `v` and the values `(1, u(z))` at the marked points of `u`.
* `wordForm_slice`: for the values `(t, u(z))` the form of the letters `Θ_i + d(s β_i)` is the form `Ω_w` of `Θ_i + t dβ_i`.
* **`sphereBlockForm_upper`**: on the tangent spaces of a submanifold of a face, with `c` on the upper floor, `τ ∧ Ω_w(b)` is `∑ ± (τ ∧ Ω_{w''}(b)) ∧ Ω_{w'}(Θ)`: on the floor of `c` a form of the same kind, and below `c` the form of the `Θ_i`.
* **`sphereBlockForm_lower`**: with `c` on the lower floor it is `∑ ± Ω_{w''}(Θ + dβ) ∧ (τ ∧ Ω_{w'}(b))`: above `c` the form of the `Θ_i + dβ_i`. The sign contains the exchange of `τ` with the form of the upper floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q]

/-! ## 1. The values for a joined building -/

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {ρ : ℝ → ℝ} {α β γ : Building H k δ}

/-- **The points of the sphere of a part which consists of whole components** are those of the building. -/
theorem sphereMark_of_agree (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {i : α.dom.S → γ.dom.S} {s : ℕ} (h : BuildingData.Agree i α.data γ.data s) (x : α.dom.S) : i x ∈ γ.sphereMark ↔ x ∈ α.sphereMark := by
  have hl : LocallyConnectedSpace γ.dom.S := ChartedSpace.locallyConnectedSpace E2 γ.dom.S
  have hC : IsClopen (connectedComponent (i x)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hr : connectedComponent (i x) ⊆ range i := h.emb.isClopen_range.connectedComponent_subset (mem_range_self x)
  refine and_congr (h.mark x) ?_
  rw [connInv_eq_sphereInv_iff_comp hk hδ, connInv_eq_sphereInv_iff_comp hk hδ, ← h.partInv_eq γ.isBuilding α.isBuilding hk hδ hC hr, h.emb.preimage_component]

/-- If a floor contains the sphere, then no other floor does. -/
theorem HasSphere.notMem_sphereMark (hγ : γ.HasSphere) (hα : α.HasSphere) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {i : α.dom.S → γ.dom.S} {j : β.dom.S → γ.dom.S} {s t : ℕ} (hi : BuildingData.Agree i α.data γ.data s)
    (hj : BuildingData.Agree j β.data γ.data t) (hij : ∀ x y, i x ≠ j y) (y : β.dom.S) : j y ∉ γ.sphereMark := fun h => by
  obtain ⟨z, -, -, hsp, -⟩ := hγ.exists_sphere hk hδ
  obtain ⟨x, hx, -⟩ := hα.exists_sphere hk hδ
  have h1 : i x ∈ connectedComponent z := (hsp.symm.subset ((sphereMark_of_agree hk hδ hi x).2 hx)).2
  have h2 : j y ∈ connectedComponent z := (hsp.symm.subset h).2
  have h3 : j y ∈ connectedComponent (i x) := by rw [← connectedComponent_eq h1]; exact h2
  obtain ⟨x', hx'⟩ := hi.emb.isClopen_range.connectedComponent_subset (mem_range_self x) h3
  exact hij x' y hx'

section Parts

variable (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hγ : γ.HasSphere) (hα : α.HasSphere) {i : α.dom.S → γ.dom.S} {j : β.dom.S → γ.dom.S} {s t : ℕ} (hi : BuildingData.Agree i α.data γ.data s) (hj : BuildingData.Agree j β.data γ.data t)
  (hij : ∀ x y, i x ≠ j y) (hc : ∀ z ∈ γ.data.mark, z ∈ range i ∨ z ∈ range j)
include hk hδ hγ hα hi hj hij hc

theorem image_sphereMark_of_parts : i '' α.sphereMark = γ.sphereMark := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => (sphereMark_of_agree hk hδ hi x).2 hx) fun z hz => ?_
  rcases hc z hz.1 with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨x, (sphereMark_of_agree hk hδ hi x).1 hz, rfl⟩
  · exact (hγ.notMem_sphereMark hα hk hδ hi hj hij y hz).elim

theorem sphereMultiset_of_parts : γ.sphereMultiset = α.sphereMultiset := by
  refine (γ.finite_sphereMark.map_val_eq _ α.finite_sphereMark.toFinset i hi.emb.injective.injOn (by rw [Finite.coe_toFinset, image_sphereMark_of_parts hk hδ hγ hα hi hj hij hc])).trans (Multiset.map_congr rfl fun x _ => (hi.u x).symm)

theorem sphereMarkFloor_of_parts : γ.sphereMarkFloor = α.sphereMarkFloor + s := by
  obtain ⟨x, hx, -⟩ := hα.exists_sphere hk hδ
  rw [← hγ.floor_sphereMark hk hδ ((sphereMark_of_agree hk hδ hi x).2 hx), hi.floor, hα.floor_sphereMark hk hδ hx]

theorem markHeight_of_parts (x : α.dom.S) : γ.markHeight ρ (i x) = α.markHeight ρ x := by
  have h1 : γ.sphereMarkMean = α.sphereMarkMean + 0 := hγ.sphereMarkMean_eq hk hδ i hi.emb.injective.injOn (image_sphereMark_of_parts hk hδ hγ hα hi hj hij hc) α.data.a 0 fun x _ => by rw [add_zero, ← hi.a]
  unfold markHeight
  rw [sphereMarkFloor_of_parts hk hδ hγ hα hi hj hij hc, hi.floor, h1, add_zero, ← hi.a]
  simp only [Nat.add_lt_add_iff_right]

/-- **The values at the marked points of two parts**, where the sphere lies on the first part and `s(z)` is constant on the second part. -/
theorem blockMultiset_of_parts {c : ℝ} (hs : ∀ y ∈ β.data.mark, γ.markHeight ρ (j y) = c) : γ.blockMultiset ρ = α.blockMultiset ρ + β.markMultiset.map fun q => (c, q) := by
  refine (γ.finite_restMark.map_val_eq _ (α.finite_restMark.toFinset.disjSum β.isBuilding.finite_mark.toFinset) (Sum.elim i j) ((hi.emb.injective.sumElim hj.emb.injective hij).injOn) ?_).trans ?_
  · ext z
    constructor
    · rintro ⟨x | y, hx, rfl⟩
      · have h1 := α.finite_restMark.mem_toFinset.1 (Finset.inl_mem_disjSum.1 hx)
        exact ⟨(hi.mark x).2 h1.1, fun h => h1.2 ((sphereMark_of_agree hk hδ hi x).1 h)⟩
      · exact ⟨(hj.mark y).2 (β.isBuilding.finite_mark.mem_toFinset.1 (Finset.inr_mem_disjSum.1 hx)), hγ.notMem_sphereMark hα hk hδ hi hj hij y⟩
    · intro hz
      rcases hc z hz.1 with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl x, Finset.inl_mem_disjSum.2 (α.finite_restMark.mem_toFinset.2 ⟨(hi.mark x).1 hz.1, fun h => hz.2 ((sphereMark_of_agree hk hδ hi x).2 h)⟩), rfl⟩
      · exact ⟨Sum.inr y, Finset.inr_mem_disjSum.2 (β.isBuilding.finite_mark.mem_toFinset.2 ((hj.mark y).1 hz.1)), rfl⟩
  · rw [Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map, markMultiset, Multiset.map_map]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun x _ => ?_) (Multiset.map_congr rfl fun y hy => ?_)
    · exact Prod.ext (markHeight_of_parts hk hδ hγ hα hi hj hij hc x) (hi.u x).symm
    · exact Prod.ext (hs y (β.isBuilding.finite_mark.mem_toFinset.1 hy)) (hj.u y).symm

end Parts

section Join

variable (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {v u : Building H k δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u)

/-- The embeddings of the two floors into the joined building. -/
theorem exists_agree_join : ∃ (i : v.dom.S → (join hk hδ hδ' hv hu M).dom.S) (j : u.dom.S → (join hk hδ hδ' hv hu M).dom.S), BuildingData.Agree i v.data (join hk hδ hδ' hv hu M).data 0 ∧
    BuildingData.Agree j u.data (join hk hδ hδ' hv hu M).data 1 ∧ (∀ x y, i x ≠ j y) ∧ ∀ z ∈ (join hk hδ hδ' hv hu M).data.mark, z ∈ range i ∨ z ∈ range j := by
  let N := coreOf hk hδ hδ' hv hu M
  have hl : BuildingData.Agree N.low (plus M.lowP hk hδ hv).data (join hk hδ hδ' hv hu M).data 0 := N.agree_low
  have hr : BuildingData.Agree N.upp (plus M.uppP hk hδ hu).data (join hk hδ hδ' hv hu M).data 1 := N.agree_upp
  refine ⟨_, _, hl.comp (agree_old M.lowP hk hδ hv), hr.comp (agree_old M.uppP hk hδ hu), fun x y h => Bool.false_ne_true (congrArg Sigma.fst h), fun z hz => ?_⟩
  obtain ⟨b, y⟩ := z
  cases b
  · have h1 : y ∈ (plus M.lowP hk hδ hv).data.mark := (hl.mark y).1 hz
    rcases plus_cases y with ⟨x, rfl⟩ | ⟨s, x, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact (((agree_cyl M.lowP hk hδ hv s).mark x).1 h1).elim
  · have h1 : y ∈ (plus M.uppP hk hδ hu).data.mark := (hr.mark y).1 hz
    rcases plus_cases y with ⟨x, rfl⟩ | ⟨s, x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
    · exact (((agree_cyl M.uppP hk hδ hu s).mark x).1 h1).elim

variable {hk hδ hδ' hv hu M}

/-- **The values for a sphere on the upper floor**: those of `u`, and `(0, u(z))` at the marked points of `v`. -/
theorem blockMultiset_join_upper (hj : (join hk hδ hδ' hv hu M).HasSphere) (h : u.HasSphere) :
    (join hk hδ hδ' hv hu M).blockMultiset ρ = u.blockMultiset ρ + v.markMultiset.map (fun q => ((0 : ℝ), q)) ∧ (join hk hδ hδ' hv hu M).sphereMultiset = u.sphereMultiset := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := exists_agree_join hk hδ hδ' hv hu M
  have h5 : ∀ x y, j x ≠ i y := fun x y => (h3 y x).symm
  have h6 := fun z hz => (h4 z hz).symm
  refine ⟨blockMultiset_of_parts hk hδ hj h h2 h1 h5 h6 fun y _ => if_pos ?_, sphereMultiset_of_parts hk hδ hj h h2 h1 h5 h6⟩
  rw [h1.floor, sphereMarkFloor_of_parts hk hδ hj h h2 h1 h5 h6]
  have := v.isBuilding.floor_le y
  omega

/-- **The values for a sphere on the lower floor**: those of `v`, and `(1, u(z))` at the marked points of `u`. -/
theorem blockMultiset_join_lower (hj : (join hk hδ hδ' hv hu M).HasSphere) (h : v.HasSphere) :
    (join hk hδ hδ' hv hu M).blockMultiset ρ = u.markMultiset.map (fun q => ((1 : ℝ), q)) + v.blockMultiset ρ ∧ (join hk hδ hδ' hv hu M).sphereMultiset = v.sphereMultiset := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := exists_agree_join hk hδ hδ' hv hu M
  refine ⟨(blockMultiset_of_parts hk hδ hj h h1 h2 h3 h4 fun y _ => ?_).trans (add_comm _ _), sphereMultiset_of_parts hk hδ hj h h1 h2 h3 h4⟩
  obtain ⟨x, hx, -⟩ := h.exists_sphere hk hδ
  have h5 := h.floor_sphereMark hk hδ hx
  have h6 := v.isBuilding.floor_le x
  have h7 : (join hk hδ hδ' hv hu M).sphereMarkFloor < (join hk hδ hδ' hv hu M).data.floor (j y) := by
    rw [h2.floor, sphereMarkFloor_of_parts hk hδ hj h h1 h2 h3 h4]; omega
  exact (if_neg h7.not_gt).trans (if_pos h7)

end Join

end Building

/-! ## 2. Products on a subspace -/

section Algebra

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {V : Submodule ℝ M} {k D : ℕ} {τ τ' : M [⋀^Fin k]→ₗ[ℝ] ℝ} {Ω : M [⋀^Fin D]→ₗ[ℝ] ℝ} {S : Type*} [Fintype S] {a b : S → ℕ}
  {A : ∀ s, M [⋀^Fin (a s)]→ₗ[ℝ] ℝ} {B : ∀ s, M [⋀^Fin (b s)]→ₗ[ℝ] ℝ} {c : S → ℝ} {h : ∀ s, a s + b s = D}

/-- The restriction to a subspace. -/
abbrev resAlt (V : Submodule ℝ M) {k : ℕ} (τ : M [⋀^Fin k]→ₗ[ℝ] ℝ) : V [⋀^Fin k]→ₗ[ℝ] ℝ := τ.compLinearMap V.subtype

theorem ofAlt_resAlt_wedge {l m : ℕ} (e : k + l = m) (x : M [⋀^Fin k]→ₗ[ℝ] ℝ) (y : M [⋀^Fin l]→ₗ[ℝ] ℝ) : ofAlt m (resAlt V ((altWedge x y).domDomCongr (finCongr e))) = ofAlt k (resAlt V x) * ofAlt l (resAlt V y) := by
  subst e
  rw [ofAlt_mul_ofAlt]
  exact congrArg (ofAlt (k + l)) (altWedge_compLinearMap x y V.subtype)

variable (hΩ : ∀ α : Fin D → M, (∀ i, α i ∈ V) → Ω α = ∑ s, c s * ((altWedge (A s) (B s)).domDomCongr (finCongr (h s))) α)
include hΩ

theorem ofAlt_resAlt_sum : ofAlt D (resAlt V Ω) = ∑ s, c s • (ofAlt (a s) (resAlt V (A s)) * ofAlt (b s) (resAlt V (B s))) := by
  have h1 : resAlt V Ω = ∑ s, c s • resAlt V ((altWedge (A s) (B s)).domDomCongr (finCongr (h s))) := by
    ext α
    refine (hΩ (fun i => (α i : M)) fun i => (α i).2).trans ?_
    symm
    exact map_sum (evalAt α) _ _
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul, ofAlt_resAlt_wedge]

variable (hτ : resAlt V τ = resAlt V τ')
include hτ

/-- `τ ∧ ∑ A_s ∧ B_s = ∑ (τ ∧ A_s) ∧ B_s`. -/
theorem altWedge_sum_left (e : ∀ s, k + a s + b s = k + D) (α : Fin (k + D) → M) (hα : ∀ i, α i ∈ V) :
    altWedge τ Ω α = ∑ s, c s * ((altWedge (altWedge τ' (A s)) (B s)).domDomCongr (finCongr (e s))) α := by
  have h1 : resAlt V (altWedge τ Ω) = ∑ s, c s • resAlt V ((altWedge (altWedge τ' (A s)) (B s)).domDomCongr (finCongr (e s))) := by
    refine ofAlt_injective _ ?_
    refine (ofAlt_resAlt_wedge (V := V) rfl τ Ω).trans ?_
    rw [ofAlt_resAlt_sum hΩ, hτ, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, ofAlt_resAlt_wedge, mul_smul_comm, ← mul_assoc]
    exact congrArg (fun t => c s • (t * _)) (ofAlt_resAlt_wedge (V := V) rfl τ' (A s)).symm
  have h2 := congrArg (fun f : V [⋀^Fin (k + D)]→ₗ[ℝ] ℝ => f fun i => ⟨α i, hα i⟩) h1
  refine h2.trans ?_
  exact map_sum (evalAt _) _ _

/-- `τ ∧ ∑ A_s ∧ B_s = ∑ (-1)^{|τ||A_s|} A_s ∧ (τ ∧ B_s)`. -/
theorem altWedge_sum_right (e : ∀ s, a s + (k + b s) = k + D) (α : Fin (k + D) → M) (hα : ∀ i, α i ∈ V) :
    altWedge τ Ω α = ∑ s, (-1 : ℝ) ^ (k * a s) * c s * ((altWedge (A s) (altWedge τ' (B s))).domDomCongr (finCongr (e s))) α := by
  have h1 : resAlt V (altWedge τ Ω) = ∑ s, ((-1 : ℝ) ^ (k * a s) * c s) • resAlt V ((altWedge (A s) (altWedge τ' (B s))).domDomCongr (finCongr (e s))) := by
    refine ofAlt_injective _ ?_
    refine (ofAlt_resAlt_wedge (V := V) rfl τ Ω).trans ?_
    rw [ofAlt_resAlt_sum hΩ, hτ, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, ofAlt_resAlt_wedge, mul_smul_comm, ← mul_assoc, ofAlt_comm, smul_mul_assoc, smul_smul, mul_comm (c s), mul_assoc (ofAlt (a s) _)]
    exact congrArg (fun t => ((-1 : ℝ) ^ (k * a s) * c s) • (_ * t)) (ofAlt_resAlt_wedge (V := V) rfl τ' (B s)).symm
  have h2 := congrArg (fun f : V [⋀^Fin (k + D)]→ₗ[ℝ] ℝ => f fun i => ⟨α i, hα i⟩) h1
  refine h2.trans ?_
  exact map_sum (evalAt _) _ _

end Algebra

section Along

universe u

variable {X Y Z : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {R : MPolyfold Z} {ι : Type*} {d : ι → ℕ} {N O : Set X} {k : ℕ} {f : X → Z}

/-- **If the values on a submanifold `N` are those of `m₁ ∘ f`, then on `T_yN` the form `Ω_w` is `f^*Ω_w(m₁)`.** -/
theorem wordForm_eq_along {m : X → Multiset Y} {m₁ : Z → Multiset Y} (hm : IsFiniteValued P Q m) (hm₁ : IsFiniteValued R Q m₁) (hf : P.IsScSmoothOn R f O) (h : ∀ z ∈ N ∩ O, m z = m₁ (f z)) (Θ : ∀ i, FormFam Q (d i)) (w : List ι)
    (x : P.Level 1) (hx : P.levelVal 1 x ∈ O) (hN : P.IsSubmanifoldOfDim N k) (hy : P.levelVal 1 x ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N (P.levelVal 1 x), P.IsReducedVec (P.levelVal 1 x) α)
    (V : Submodule ℝ (P.tangentFiber x)) (hV : ∀ v ∈ V, v.1 ∈ P.submanifoldTangent N (P.levelVal 1 x)) : resAlt V (wordForm hm Θ w x) = resAlt V (pullOn hf (wordForm hm₁ Θ w) x hx) := by
  obtain ⟨T⟩ := hm (P.levelVal 1 x)
  obtain ⟨T₁⟩ := hm₁ (f (P.levelVal 1 x))
  rw [wordForm_eq hm Θ w T x T.mem, pullOn_wordForm hm₁ hf Θ w x hx T₁]
  exact Numbering.form_eq_along T (T₁.compOn hf hx) Θ w x T.mem (T₁.compOn hf hx).mem hN hy hred (fun z hz _ hz' => h z ⟨hz, hz'.1⟩) V hV

end Along

/-! ## 3. The forms on the floors -/

variable {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q] (R : CRRep δ) {ρ : ℝ → ℝ} (hρ : IsRise ρ)
  {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))

/-- The values `(t, u(z))` at all marked points, for a constant `t`. -/
def sliceValues (t : ℝ) (x : R.S.A.Obj) : Multiset (ULift.{1} (ℝ × Q)) := (markValues R x).map (sliceMap t)

theorem isFiniteValued_sliceValues (t : ℝ) : IsFiniteValued R.S.A.X.PObj (RQPoly E Q) (sliceValues R t) := (isFiniteValued_markValues R).map (isScSmoothMap_sliceMap t) fun _ => rfl

theorem sliceValues_eq {t : ℝ} {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) : sliceValues R t x = (α.markMultiset.map fun q => (t, q)).map ULift.up := by
  rw [sliceValues, markValues_eq R hx, Multiset.map_map, Multiset.map_map]; rfl

include hβ in
/-- **For the values `(t, u(z))` the form of the letters `Θ_i + d(s β_i)` is the form `Ω_w` of `Θ_i + t dβ_i`.** -/
theorem wordForm_slice (t : ℝ) (w : List ι) : wordForm (isFiniteValued_sliceValues R t) (fun i => formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i))) w = evalForm R (fun i => Θ i + t • primD (β i)) w := by
  refine (wordForm_map (isFiniteValued_markValues R) _ (isScSmoothMap_sliceMap t) (fun _ => rfl) _ w).trans ?_
  exact congrArg (fun F => wordForm (isFiniteValued_markValues R) F w) (funext fun i => formPullback_sliceMap t (Θ i) (hβ i))

section Face

variable {k l : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) {N O : Set R.S.A.Obj} {fu fv : R.S.A.Obj → R.S.A.Obj} (hfu : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj fu O) (hfv : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj fv O)

/-- **The points of `N ∩ O` are buildings with two floors**: `f_u` and `f_v` map `z` to the upper and to the lower floor. The predicate `P` tells where the sphere lies. -/
def IsTwoFloor (R : CRRep δ) (N O : Set R.S.A.Obj) (fu fv : R.S.A.Obj → R.S.A.Obj) (P : Building H 3 (δ.δ 0).δ → Building H 3 (δ.δ 0).δ → Prop) : Prop :=
  ∀ z ∈ N ∩ O, ∃ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : Building.PMatching v u), R.g z = buildingClass δ (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧
    (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).HasSphere ∧ R.g (fu z) = buildingClass δ u ∧ R.g (fv z) = buildingClass δ v ∧ P v u

/-- For each joined building with the sphere there is such a point, with constant maps `f_u`, `f_v`. -/
theorem exists_isTwoFloor {P : Building H 3 (δ.δ 0).δ → Building H 3 (δ.δ 0).δ → Prop} {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : Building.PMatching v u)
    (hj : (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).HasSphere) (hP : P v u) : ∃ z yu yv : R.S.A.Obj, R.g z = buildingClass δ (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ IsTwoFloor R {z} univ (fun _ => yu) (fun _ => yv) P := by
  obtain ⟨z, hz⟩ := surjective_g R (buildingClass δ (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
  obtain ⟨yu, hyu⟩ := surjective_g R (buildingClass δ u)
  obtain ⟨yv, hyv⟩ := surjective_g R (buildingClass δ v)
  refine ⟨z, yu, yv, hz, fun z' hz' => ?_⟩
  obtain rfl : z' = z := hz'.1
  exact ⟨v, u, hv, hu, M, hz, hj, hyu, hyv, hP⟩

variable {R}

theorem IsTwoFloor.values_upper (h : IsTwoFloor R N O fu fv fun _ u => u.HasSphere) (z) (hz : z ∈ N ∩ O) : blockValues ρ R z = blockValues ρ R (fu z) + sliceValues R 0 (fv z) ∧ sphereValues R z = sphereValues R (fu z) := by
  obtain ⟨v, u, hv, hu, M, h1, h2, h3, h4, h5⟩ := h z hz
  have h6 := Building.blockMultiset_join_upper (ρ := ρ) h2 h5
  rw [blockValues_eq ρ h1 h2, blockValues_eq ρ h3 h5, sliceValues_eq R h4, sphereValues_eq h1 h2, sphereValues_eq h3 h5, h6.1, h6.2, Multiset.map_add]
  exact ⟨rfl, rfl⟩

theorem IsTwoFloor.values_lower (h : IsTwoFloor R N O fu fv fun v _ => v.HasSphere) (z) (hz : z ∈ N ∩ O) : blockValues ρ R z = sliceValues R 1 (fu z) + blockValues ρ R (fv z) ∧ sphereValues R z = sphereValues R (fv z) := by
  obtain ⟨v, u, hv, hu, M, h1, h2, h3, h4, h5⟩ := h z hz
  have h6 := Building.blockMultiset_join_lower (ρ := ρ) h2 h5
  rw [blockValues_eq ρ h1 h2, blockValues_eq ρ h4 h5, sliceValues_eq R h3, sphereValues_eq h1 h2, sphereValues_eq h4 h5, h6.1, h6.2, Multiset.map_add]
  exact ⟨rfl, rfl⟩

variable {w : List ι}

theorem pullOn_sphereBlockForm {f : R.S.A.Obj → R.S.A.Obj} (hf : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj f O) (x : R.S.A.X.PObj.Level 1) (hx : R.S.A.X.PObj.levelVal 1 x ∈ O) :
    pullOn hf (sphereBlockForm R hρ Θ β η w) x hx = altWedge (pullOn hf (sphereForm R η) x hx) (pullOn hf (heightWordForm R hρ Θ β w) x hx) := altWedge_compLinearMap _ _ _

variable (hN : R.S.A.X.PObj.IsSubmanifoldOfDim N l) (x : R.S.A.X.PObj.Level 1) (hx : R.S.A.X.PObj.levelVal 1 x ∈ O) (hy : R.S.A.X.PObj.levelVal 1 x ∈ N)
  (hred : ∀ α ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 x) α)
include hN hy hred

/-- On a face `τ` is the form `τ` of the floor with the sphere. -/
theorem sphereForm_eq_along {f : R.S.A.Obj → R.S.A.Obj} (hf : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj f O) (h : ∀ z ∈ N ∩ O, sphereValues R z = sphereValues R (f z)) (V : Submodule ℝ (R.S.A.X.PObj.tangentFiber x))
    (hV : ∀ v ∈ V, v.1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x)) : resAlt V (sphereForm R η x) = resAlt V (pullOn hf (sphereForm R η) x hx) :=
  congrArg ((2 : ℝ)⁻¹ • ·) (wordForm_eq_along (isFiniteValued_sphereValues R) (isFiniteValued_sphereValues R) hf h (oneLetters (formFamily Homeomorph.ulift.{1} η)) [true, false, false] x hx hN hy hred V hV)

include hβ in
/-- **The form `τ ∧ Ω_w(b)` on a face with the sphere on the upper floor**: on the upper floor it is a form of the same kind, on the lower floor the form `Ω` of the `Θ_i`. The sum is over the sets `S` of the letters on the lower floor. -/
theorem sphereBlockForm_upper (h : IsTwoFloor R N O fu fv fun _ u => u.HasSphere) (α : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, (α i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x)) :
    sphereBlockForm R hρ Θ β η w x α = ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
      ((altWedge (pullOn hfu (sphereBlockForm R hρ Θ β η (Weyl.restrictWord w Sᶜ)) x hx) (pullOn hfv (evalForm R Θ (Weyl.restrictWord w S)) x hx)).domDomCongr
        (finCongr ((Nat.add_assoc _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))))) α := by
  obtain ⟨V, hV⟩ := exists_submodule_tangentFiber hN x hy
  have h1 := sphereForm_eq_along η hN x hx hy hred hfu (fun z hz => (h.values_upper (ρ := ρ) z hz).2) V fun v hv => (hV v).1 hv
  have h2 : (fun i => Θ i + (0 : ℝ) • primD (β i)) = Θ := funext fun i => by rw [zero_smul, add_zero]
  have h3 := fun (α : Fin (wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, α i ∈ V) => wordForm_split_finset (isFiniteValued_blockValues R hρ) (isFiniteValued_blockValues R hρ) (isFiniteValued_sliceValues R 0) hfu hfv
    (fun z hz => (h.values_upper (ρ := ρ) z hz).1) (fun i => formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i))) w x hx hN hy hred α fun i => (hV _).1 (hα i)
  simp only [wordForm_slice R Θ β hβ 0, h2] at h3
  refine (altWedge_sum_left h3 h1 (fun S => (Nat.add_assoc _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))) α fun i => (hV _).2 (hα i)).trans ?_
  exact Finset.sum_congr rfl fun S _ => by rw [pullOn_sphereBlockForm]; rfl

include hβ in
/-- **The form `τ ∧ Ω_w(b)` on a face with the sphere on the lower floor**: on the lower floor it is a form of the same kind, on the upper floor the form `Ω` of the `Θ_i + dβ_i`. The sum is over the sets `S` of the letters on the lower floor. -/
theorem sphereBlockForm_lower (h : IsTwoFloor R N O fu fv fun v _ => v.HasSphere) (α : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, (α i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x)) :
    sphereBlockForm R hρ Θ β η w x α = ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ (k * wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
      ((altWedge (pullOn hfu (evalForm R (fun i => Θ i + primD (β i)) (Weyl.restrictWord w Sᶜ)) x hx) (pullOn hfv (sphereBlockForm R hρ Θ β η (Weyl.restrictWord w S)) x hx)).domDomCongr
        (finCongr ((Nat.add_left_comm _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))))) α := by
  obtain ⟨V, hV⟩ := exists_submodule_tangentFiber hN x hy
  have h1 := sphereForm_eq_along η hN x hx hy hred hfv (fun z hz => (h.values_lower (ρ := ρ) z hz).2) V fun v hv => (hV v).1 hv
  have h2 : (fun i => Θ i + (1 : ℝ) • primD (β i)) = fun i => Θ i + primD (β i) := funext fun i => by rw [one_smul]
  have h3 := fun (α : Fin (wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, α i ∈ V) => wordForm_split_finset (isFiniteValued_blockValues R hρ) (isFiniteValued_sliceValues R 1) (isFiniteValued_blockValues R hρ) hfu hfv
    (fun z hz => (h.values_lower (ρ := ρ) z hz).1) (fun i => formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i))) w x hx hN hy hred α fun i => (hV _).1 (hα i)
  simp only [wordForm_slice R Θ β hβ 1, h2] at h3
  refine (altWedge_sum_right h3 h1 (fun S => (Nat.add_left_comm _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))) α fun i => (hV _).2 (hα i)).trans ?_
  exact Finset.sum_congr rfl fun S _ => by rw [pullOn_sphereBlockForm]; rfl

end Face

end SFT
