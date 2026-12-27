import SFT.Building.StackIso

/-!
# Sums over the buildings with given lower and upper part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15, and Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, 1.7 and 2.2: the boundary points of the
one-dimensional solution spaces are counted with the order of their automorphism groups; the automorphisms of the two floors act on the matchings.

* `Building.Cl H k δ`: the isomorphism classes; `wt α = 1 / #Aut α`.
* `Building.stackClasses α β`: the classes of the buildings with an interface whose lower part is isomorphic to `α` and whose upper part is isomorphic to `β`; `mem_stackClasses`.
* **`Building.card_orbit_stack`**: orbit and stabilizer.
* **`Building.sum_stack`**: for each function `F` of the isomorphism classes
  `∑_{[γ] : γ_low ≅ α, γ_up ≅ β} F(γ) / #Aut γ = 1 / (#Aut α #Aut β) ∑_M F(stack M)`, the sum on the right over all matchings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Building

variable (H k δ) in
/-- **The isomorphism classes** of buildings. -/
abbrev Cl : Type 1 := Quotient (CategoryTheory.isIsomorphicSetoid (Building H k δ))

/-- The class of a building. -/
def toCl (α : Building H k δ) : Cl H k δ := Quotient.mk _ α

theorem toCl_eq_iff {α β : Building H k δ} : α.toCl = β.toCl ↔ Nonempty (Iso α β) :=
  Quotient.eq.trans ⟨fun ⟨e⟩ => ⟨e.hom⟩, fun ⟨f⟩ => ⟨(CategoryTheory.Groupoid.isoEquivHom α β).symm f⟩⟩

theorem toCl_out (z : Cl H k δ) : z.out.toCl = z := Quotient.out_eq z

/-- The weight `1 / #Aut α`. -/
def wt (α : Building H k δ) : ℚ := (Nat.card (Iso α α) : ℚ)⁻¹

/-- If `α ≅ β`, there are as many isomorphisms from `α` to `β` as automorphisms of `α`. -/
theorem card_iso_eq {α β : Building H k δ} (f : Iso α β) : Nat.card (Iso α β) = Nat.card (Iso α α) :=
  Nat.card_congr
    { toFun := fun g => g.trans f.symm
      invFun := fun g => g.trans f
      left_inv := fun g => Iso.ext (NodedSurface.Iso.ext fun x => NodedSurface.Iso.φ_symm_apply f.φ (g.φ.φ x))
      right_inv := fun g => Iso.ext (NodedSurface.Iso.ext fun x => NodedSurface.Iso.symm_φ_apply f.φ (g.φ.φ x)) }

theorem card_iso_symm (α β : Building H k δ) : Nat.card (Iso α β) = Nat.card (Iso β α) :=
  Nat.card_congr
    { toFun := Iso.symm
      invFun := Iso.symm
      left_inv := fun _ => Iso.ext (NodedSurface.Iso.ext fun _ => rfl)
      right_inv := fun _ => Iso.ext (NodedSurface.Iso.ext fun _ => rfl) }

/-- The weight depends only on the class. -/
theorem wt_congr {α β : Building H k δ} (f : Iso α β) : wt α = wt β := by
  rw [wt, wt, ← card_iso_eq f, card_iso_symm, card_iso_eq f.symm]

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

include hk hδ hδ' in
theorem card_aut_pos (α : Building H k δ) : 0 < Nat.card (Iso α α) := by
  have := finite_aut hk (fun o => (hδ o).le) hδ' α
  have : Nonempty (Iso α α) := ⟨Iso.refl α⟩
  exact Nat.card_pos

include hk hδ hδ' in
theorem wt_pos (α : Building H k δ) : 0 < wt α := inv_pos.2 (Nat.cast_pos.2 (card_aut_pos hk hδ hδ' α))

/-- **The classes of the buildings with an interface `m`, `m` the height of `α`, whose lower part is isomorphic to `α` and whose upper part is isomorphic to `β`.** -/
def stackClasses (α β : Building H k δ) : Set (Cl H k δ) :=
  {z | ∃ γ : WithIface H k δ α.data.top, γ.1.toCl = z ∧ Nonempty (Iso ((lowerFunctor hk hδ α.data.top).obj γ) α) ∧ Nonempty (Iso ((upperFunctor hk hδ α.data.top).obj γ) β)}

include hδ' in
/-- They are the classes of the stacked buildings. -/
theorem mem_stackClasses {α β : Building H k δ} {z : Cl H k δ} : z ∈ stackClasses hk hδ α β ↔ ∃ M : Matching α β, (stack hk hδ M).toCl = z := by
  constructor
  · rintro ⟨γ, rfl, ⟨f⟩, ⟨g⟩⟩
    refine ⟨(cutMatching hk hδ γ).map hk hδ hδ' f g, toCl_eq_iff.2 ⟨?_⟩⟩
    exact (stackMap (Matching.isMap_map hk hδ hδ' f g (cutMatching hk hδ γ)) hk hδ).symm.trans (stackCutIso hk hδ γ)
  · rintro ⟨M, rfl⟩
    exact ⟨stackObj hk hδ M, rfl, ⟨lowerStackIso hk hδ M⟩, ⟨upperStackIso hk hδ M⟩⟩

include hδ' in
open Classical in
/-- **Orbit and stabilizer**: the number of the matchings `M'` with `stack M' ≅ stack M`, multiplied by the number of the automorphisms of `stack M`, is `#Aut α #Aut β`. -/
theorem card_orbit_stack {α β : Building H k δ} (M : Matching α β) :
    Nat.card {M' : Matching α β // (stack hk hδ M').toCl = (stack hk hδ M).toCl} * Nat.card (Iso (stack hk hδ M) (stack hk hδ M)) = Nat.card (Iso α α) * Nat.card (Iso β β) := by
  have := finite_matching hk hδ hδ' α β
  have i1 := finite_aut hk (fun o => (hδ o).le) hδ' α
  have i2 := finite_aut hk (fun o => (hδ o).le) hδ' β
  let _ := Fintype.ofFinite (Matching α β)
  -- the pairs of automorphisms, sorted by the image of `M`
  have h1 : Nat.card (Iso α α × Iso β β) = ∑ M' : Matching α β, Nat.card (Iso (stack hk hδ M) (stack hk hδ M')) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun p : Iso α α × Iso β β => M.map hk hδ hδ' p.1 p.2), Nat.card_sigma]
    exact Finset.sum_congr rfl fun M' _ => (Nat.card_congr (stackIsoEquiv hk hδ rfl hδ' M M')).symm
  have h2 : ∀ M' : Matching α β, Nat.card (Iso (stack hk hδ M) (stack hk hδ M')) = if (stack hk hδ M').toCl = (stack hk hδ M).toCl then Nat.card (Iso (stack hk hδ M) (stack hk hδ M)) else 0 := fun M' => by
    split_ifs with h
    · obtain ⟨f⟩ := toCl_eq_iff.1 h
      exact card_iso_eq f.symm
    · have : IsEmpty (Iso (stack hk hδ M) (stack hk hδ M')) := ⟨fun f => h (toCl_eq_iff.2 ⟨f.symm⟩)⟩
      exact Nat.card_of_isEmpty
  rw [← Nat.card_prod (Iso α α), h1, Finset.sum_congr rfl fun M' _ => h2 M', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

include hδ' in
theorem finite_stackClasses (α β : Building H k δ) : (stackClasses hk hδ α β).Finite := by
  have := finite_matching hk hδ hδ' α β
  refine (finite_range fun M : Matching α β => (stack hk hδ M).toCl).subset fun z hz => ?_
  exact (mem_stackClasses hk hδ hδ').1 hz

include hδ' in
/-- **The sum over the buildings with given lower and upper part**: for each function `F` which is constant on the isomorphism classes,
`∑_{[γ]} F(γ) / #Aut γ = 1 / (#Aut α #Aut β) ∑_M F(stack M)`. -/
theorem sum_stack {V : Type*} [AddCommGroup V] [Module ℚ V] (F : Building H k δ → V) (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') (α β : Building H k δ) :
    ∑ᶠ z ∈ stackClasses hk hδ α β, wt z.out • F z.out = (wt α * wt β) • ∑ᶠ M : Matching α β, F (stack hk hδ M) := by
  classical
  have := finite_matching hk hδ hδ' α β
  let _ := Fintype.ofFinite (Matching α β)
  have hS : stackClasses hk hδ α β = ((Finset.univ.image fun M : Matching α β => (stack hk hδ M).toCl : Finset (Cl H k δ)) : Set (Cl H k δ)) := by
    ext z
    rw [mem_stackClasses hk hδ hδ', Finset.coe_image, Finset.coe_univ, image_univ]; rfl
  have h1 : ∀ M : Matching α β, F (stack hk hδ M) = F ((stack hk hδ M).toCl).out := fun M => hF _ _ (toCl_eq_iff.1 (toCl_out _).symm)
  rw [hS, finsum_mem_coe_finset, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun M _ => h1 M,
    Finset.sum_comp (fun z : Cl H k δ => F z.out) fun M : Matching α β => (stack hk hδ M).toCl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨M, -, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨f⟩ := toCl_eq_iff.1 (toCl_out (stack hk hδ M).toCl)
  have h2 := card_orbit_stack hk hδ hδ' M
  rw [Nat.card_eq_fintype_card (α := {M' : Matching α β // _}), Fintype.card_subtype] at h2
  rw [wt_congr f, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have p1 : (Nat.card (Iso α α) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_aut_pos hk hδ hδ' α).ne'
  have p2 : (Nat.card (Iso β β) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_aut_pos hk hδ hδ' β).ne'
  have p3 : (Nat.card (Iso (stack hk hδ M) (stack hk hδ M)) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_aut_pos hk hδ hδ' _).ne'
  have h3 : ((Finset.univ.filter fun M' : Matching α β => (stack hk hδ M').toCl = (stack hk hδ M).toCl).card : ℚ) * Nat.card (Iso (stack hk hδ M) (stack hk hδ M)) = Nat.card (Iso α α) * Nat.card (Iso β β) := by exact_mod_cast h2
  rw [wt, wt, wt]
  field_simp
  linarith

end Building

end SFT
