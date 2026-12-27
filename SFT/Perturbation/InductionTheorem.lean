import SFT.Perturbation.InductionData
import SFT.Perturbation.StdStraightening

/-!
# Consistent perturbations from the induction step

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, 1.7; blueprint for the consistent perturbations, 1.2 and 5.6.

* **`ConsistentPerturbation R 𝒰 Λ`**: `𝒰` is an open neighbourhood of the classes of holomorphic buildings and `Λ` a functor over `𝒰` with (P1) an sc⁺-multisection, (P2) the product formula for the pieces of a building, (P3) the solutions are exactly the products of solutions, (P4) in every class the set of solutions is compact, (P5) general position at the solutions.
* `ConsistentPerturbation.theta_eq_prod`: `Θ(α) = ∏_p Θ(α_p)` for `Θ = Λ ∘ ∂̄_J̃`, if the trivial cylinders of `α` are holomorphic.
* **`InductionStep R ρ a`**: if the data of the classes before `a` satisfy the conditions `IsGood`, then there are data for `a` which satisfy them.
* **`exists_isGood`**: from the step for all classes with holomorphic buildings before or in them, there are data for all classes at once. The data are constructed by well-founded recursion with choices; the data of a class are not changed at the later steps.
* **`exists_consistentPerturbation`**: the step for these classes gives a consistent perturbation.

The step itself is not proved here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The base point of a form -/

/-- The projection `|ℰ_J| → |𝒮|`, `[α, e] ↦ [α]`. -/
def formBase : FormSpace δ → BldSpace δ := (crBundleGCT (buildingsData δ) holdsForSmall_true fibreTransitions).proj.orbitMap

theorem formBase_formClass (α : Building H 3 (δ.δ 0).δ) (e : α.Forms) : formBase (formClass α e) = buildingClass δ α := rfl

theorem buildingClass_eq_of_formClass {α β : Building H 3 (δ.δ 0).δ} {e : α.Forms} {e' : β.Forms} (h : formClass α e = formClass β e') : buildingClass δ α = buildingClass δ β := congrArg formBase h

theorem formBase_Γ (R : CRRep δ) (w : R.S.A.W) : formBase (R.S.Γ (R.S.A.E.toEpGroupoid.π w)) = R.g (R.S.A.P w) := R.S.p_Γ_π w

/-! ## 2. Consistent perturbations -/

/-- **A consistent perturbation of `∂̄_J̃`** over the open set `𝒰` of stable buildings: a functor `Λ` on the pairs `(α, e)`, `[α] ∈ 𝒰`, `e ∈ μ(α)`, with the properties (P1)–(P6). `R` is a representative of the section; it is used in (P1) and (P5). -/
structure ConsistentPerturbation (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) : Prop where
  isOpen : IsOpen 𝒰
  /-- `𝒰` contains the holomorphic buildings. -/
  hol : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → buildingClass δ α ∈ 𝒰
  /-- (P1): `Λ` is an sc⁺-multisection over `𝒰`. -/
  multi : (scPlusGermClass R.S.A).IsOver (R.over 𝒰) (pullΛ R Λ)
  /-- (P2): `Λ(α, e) = ∏_p Λ(α_p, e|_p)` if `e = 0` on the trivial cylinders, and `Λ(α, e) = 0` otherwise; `p` runs over the pieces of `α` which are not trivial cylinders. This is asserted for all buildings `α` of the open set `𝒰` and all forms `e`, not only for solutions, under the condition that the pieces of `α` lie in `𝒰`. At a solution the condition holds by (P3). For `α` near a solution it is a real condition: if a trivial cylinder is glued to a free end of a piece, the new piece agrees with the old one to large depths only, and need not lie in `𝒰`. -/
  product : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → (∀ p, buildingClass δ (α.piece p) ∈ 𝒰) → ∀ e : α.Forms, IsProductAt (Λ (formClass α e)) (fun _ => Λ) e
  /-- (P3): `α` is a solution if and only if its trivial cylinders are holomorphic and its pieces are solutions. -/
  solution_iff : ∀ α : Building H 3 (δ.δ 0).δ, (buildingClass δ α ∈ 𝒰 ∧ 0 < Λ (formClass α α.cr)) ↔
    α.CylHolomorphic ∧ ∀ p, buildingClass δ (α.piece p) ∈ 𝒰 ∧ 0 < Λ (formClass (α.piece p) (α.piece p).cr)
  /-- (P4): in every class, given by the type and the area, the set of solutions is compact. -/
  compact : ∀ a : BClass H, IsCompact {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = a ∧ z ∈ 𝒰 ∧ 0 < Λ (formClass α α.cr)}
  /-- (P5): general position at the solutions. -/
  generalPos : ∀ x, R.g x ∈ 𝒰 → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x
  /-- (P6): if there is a solution with the invariants `ι`, then there is a holomorphic building with the invariants `ι`. Here `ι = α.inv` consists of the area, the Euler characteristic, the number of marked points and the periodic orbits at the free ends; for connected buildings this is the type and the area. -/
  maxHeight_ne_zero : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → 0 < Λ (formClass α α.cr) → maxHeight δ α.inv ≠ 0

/-- (P6) in the form of a holomorphic building. -/
theorem ConsistentPerturbation.exists_isHolomorphic {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) {α : Building H 3 (δ.δ 0).δ}
    (h1 : buildingClass δ α ∈ 𝒰) (h2 : 0 < Λ (formClass α α.cr)) : ∃ β : Building H 3 (δ.δ 0).δ, β.IsHolomorphic ∧ β.inv = α.inv :=
  maxHeight_ne_zero_iff.1 (h.maxHeight_ne_zero α h1 h2)

/-- `Θ(α) = ∏_p Θ(α_p)`, `Θ = Λ ∘ ∂̄_J̃`, if the trivial cylinders of `α` are holomorphic. -/
theorem ConsistentPerturbation.theta_eq_prod {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (α : Building H 3 (δ.δ 0).δ)
    (h1 : buildingClass δ α ∈ 𝒰) (h2 : ∀ p, buildingClass δ (α.piece p) ∈ 𝒰) (hc : α.CylHolomorphic) :
    Λ (formClass α α.cr) = ∏ p : α.floorPieces, Λ (formClass (α.piece p) (α.piece p).cr) := by
  have h3 := h.product α h1 h2 α.cr
  have h0 : Building.VanishesOnCyl α.cr := hc
  rw [IsProductAt, if_pos h0] at h3
  simpa only [Building.resForm_cr] using h3

/-! ## 3. The recursion -/

/-- **The induction step for the class `a`**: if the classes without holomorphic buildings have the empty data, and the data of the other classes before `a` satisfy the conditions, then there are data `D` for `a` with which the conditions hold for `a`. The data of the other classes are not changed. -/
def InductionStep (R : CRRep δ) (ρ : EndStraightening H) (a : BClass H) : Prop :=
  ∀ 𝒟 : BClass H → ClassData δ, (∀ b ∈ emptyClasses δ, 𝒟 b = ClassData.empty) → (∀ b ∉ emptyClasses δ, BClass.Lt δ b a → IsGood R ρ 𝒟 b) →
    ∃ D : ClassData δ, IsGood R ρ (open Classical in Function.update 𝒟 a D) a

/-- **Data for all classes at once**, from the induction step. -/
theorem exists_isGood (hc : ModuliCompact δ) {R : CRRep δ} {ρ : EndStraightening H} (hstep : ∀ a ∉ emptyClasses δ, InductionStep R ρ a) :
    ∃ 𝒟 : BClass H → ClassData δ, (∀ b ∈ emptyClasses δ, 𝒟 b = ClassData.empty) ∧ ∀ a ∉ emptyClasses δ, IsGood R ρ 𝒟 a := by
  classical
  refine exists_recursion (BClass.lt_wf δ) (emptyClasses δ) (fun _ => ClassData.empty) (IsGood R ρ) ?_ ?_ fun _ _ _ => BClass.Lt.trans
  · exact fun 𝒟 𝒟' a _ h0 h0' he hlt h => h.congr hc h0 h0' he hlt
  · intro 𝒟 a ha h0 h
    obtain ⟨D, hD⟩ := hstep a ha 𝒟 h0 h
    refine ⟨Function.update 𝒟 a D, fun b hb => Function.update_of_ne hb _ _, ?_⟩
    convert hD

/-! ## 4. The perturbation -/

/-- The union of the sets `U_a`. -/
def unionU (𝒟 : BClass H → ClassData δ) : Set (BldSpace δ) := ⋃ a, (𝒟 a).U

/-- The functor with the values of `Λ_a` on the class `a`. -/
def unionΛ (𝒟 : BClass H → ClassData δ) (w : FormSpace δ) : ℚ≥0 := (𝒟 (exists_formClass w).choose.cls).Λ w

theorem unionΛ_formClass (𝒟 : BClass H → ClassData δ) (α : Building H 3 (δ.δ 0).δ) (e : α.Forms) : unionΛ 𝒟 (formClass α e) = (𝒟 α.cls).Λ (formClass α e) := by
  obtain ⟨e', h⟩ := (exists_formClass (formClass α e)).choose_spec
  obtain ⟨f⟩ := buildingClass_eq.1 (buildingClass_eq_of_formClass h)
  rw [unionΛ, ← cls_eq_of_iso f]

section Union

variable {𝒟 : BClass H → ClassData δ} (h0 : ∀ b ∈ emptyClasses δ, 𝒟 b = ClassData.empty) {R : CRRep δ} {ρ : EndStraightening H} (hg : ∀ a ∉ emptyClasses δ, IsGood R ρ 𝒟 a)

include h0 in
theorem notMem_emptyClasses {a : BClass H} {z : BldSpace δ} (h : z ∈ (𝒟 a).U) : a ∉ emptyClasses δ := fun ha => by
  rw [h0 a ha] at h
  exact h

include h0 hg in
theorem mem_unionU {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ unionU 𝒟 ↔ buildingClass δ α ∈ (𝒟 α.cls).U := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨_, h⟩⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 h
  have h1 := hg a (notMem_emptyClasses h0 ha)
  have h2 : α.cls = a := (π_mem_classSet (α, none)).1 (h1.sub_class (h1.sub ha))
  rwa [h2]

include h0 hg in
/-- The solutions of `Λ` are the solutions of the `Λ_a`, with `t = 1`. -/
theorem solution_iff_mem_sols {α : Building H 3 (δ.δ 0).δ} : (buildingClass δ α ∈ unionU 𝒟 ∧ 0 < unionΛ 𝒟 (formClass α α.cr)) ↔ (buildingClass δ α, (1 : ℝ)) ∈ (𝒟 α.cls).sols := by
  rw [mem_unionU h0 hg, unionΛ_formClass, ClassData.mem_sols_one]

/-- If all pieces of `α` have classes with holomorphic buildings, then so has `α`. -/
theorem cls_notMem_of_pieces {α : Building H 3 (δ.δ 0).δ} (h : ∀ p : α.floorPieces, (α.piece p).cls ∉ emptyClasses δ) : α.cls ∉ emptyClasses δ := fun ha => by
  have h1 : ∀ p : α.floorPieces, maxHeight δ (α.piece p).inv ≠ 0 := fun p => by rw [← Building.height_cls]; exact h p
  have h2 := Building.sum_maxHeight_le h1
  have h3 : maxHeight δ α.inv = 0 := by rw [← Building.height_cls]; exact ha
  let p₀ : α.floorPieces := Classical.arbitrary _
  exact h1 p₀ (le_antisymm (((Finset.single_le_sum (f := fun p : α.floorPieces => maxHeight δ (α.piece p).inv) (fun _ _ => zero_le) (Finset.mem_univ p₀)).trans h2).trans h3.le) zero_le)

include h0 hg in
/-- **(P3)** for all `t`: the solutions are the products of solutions. -/
theorem mem_sols_iff_pieces {α : Building H 3 (δ.δ 0).δ} {t : ℝ} :
    (buildingClass δ α, t) ∈ (𝒟 α.cls).sols ↔ α.CylHolomorphic ∧ ∀ p, (buildingClass δ (α.piece p), t) ∈ (𝒟 (α.piece p).cls).sols := by
  by_cases hct : α.cls.IsConn ∧ α.data.top = 0
  · obtain ⟨hc, ht⟩ := hct
    have h1 : ∀ p : α.floorPieces, (buildingClass δ (α.piece p), t) ∈ (𝒟 (α.piece p).cls).sols ↔ (buildingClass δ α, t) ∈ (𝒟 α.cls).sols := fun p => by
      obtain ⟨f, -⟩ := Building.exists_pieceIso hc ht p
      rw [buildingClass_eq.2 ⟨f⟩, Building.cls_piece_eq _ hc ht p]
    exact ⟨fun h => ⟨fun x hx => absurd hx (Building.not_isTrivialCyl_of_isConn hc ht x), fun p => (h1 p).2 h⟩, fun h => (h1 (Classical.arbitrary _)).1 (h.2 _)⟩
  · have ht : α.cls.IsConn → 1 ≤ α.data.top := fun hc => Nat.one_le_iff_ne_zero.2 fun ht => hct ⟨hc, ht⟩
    have key : α.cls ∉ emptyClasses δ → ((buildingClass δ α, t) ∈ (𝒟 α.cls).sols ↔ (buildingClass δ α, t) ∈ prodSols 𝒟 α.cls) := fun ha => by
      by_cases hc : α.cls.IsConn
      · rw [← (hg _ ha).sols_conn hc]
        exact ⟨fun h => ⟨h, ht hc⟩, fun h => h.1⟩
      · rw [(hg _ ha).sols_not hc]
    constructor
    · intro h
      exact (mem_prodSols.1 ((key (notMem_emptyClasses h0 h.1)).1 h)).2.2
    · intro h
      exact (key (cls_notMem_of_pieces fun p => notMem_emptyClasses h0 (h.2 p).1)).2 (mem_prodSols.2 ⟨rfl, ht, h⟩)

include h0 hg in
/-- Over `U_a` the functor `Λ` is `Λ_a`. -/
theorem pullΛ_union {a : BClass H} {w : R.S.A.W} (hw : R.g (R.S.A.P w) ∈ (𝒟 a).U) : pullΛ R (unionΛ 𝒟) w = pullΛ R (𝒟 a).Λ w := by
  obtain ⟨α, e, h⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π w))
  have h1 : buildingClass δ α = R.g (R.S.A.P w) := by rw [← formBase_Γ, ← h, formBase_formClass]
  have h2 := hg a (notMem_emptyClasses h0 hw)
  rw [← h1] at hw
  have h3 : α.cls = a := (π_mem_classSet (α, none)).1 (h2.sub_class (h2.sub hw))
  rw [pullΛ, pullΛ, ← h, unionΛ_formClass, h3]

include h0 hg in
theorem isOpen_unionU : IsOpen (unionU 𝒟) := isOpen_iUnion fun a => by
  by_cases ha : a ∈ emptyClasses δ
  · rw [h0 a ha]; exact isOpen_empty
  · exact (hg a ha).isOpen_U

include h0 hg in
theorem eqNear_union {a : BClass H} {x : R.S.A.Obj} (hx : R.g x ∈ (𝒟 a).U) : EqNear (pullΛ R (unionΛ 𝒟)) (pullΛ R (𝒟 a).Λ) x :=
  ⟨R.over (𝒟 a).U, R.isOpen_over (hg a (notMem_emptyClasses h0 hx)).isOpen_U, hx, fun _ hw => pullΛ_union h0 hg hw⟩

include h0 hg in
/-- **The data of all classes together are a consistent perturbation.** -/
theorem consistentPerturbation_union (hR : R.S.A.E.IsScFredholmSectionFunctor R.F) : ConsistentPerturbation R (unionU 𝒟) (unionΛ 𝒟) := by
  have hrep : ∀ {a : BClass H} {x : R.S.A.Obj}, R.g x ∈ (𝒟 a).U → HasRepNear (pullΛ R (𝒟 a).Λ) x := fun {a x} hx => by
    have h1 := hg a (notMem_emptyClasses h0 hx)
    exact (ebClass R).hasRepNear (h1.multi.2 x (h1.sub hx))
  constructor
  case isOpen => exact isOpen_unionU h0 hg
  case hol => exact fun α hα => mem_iUnion.2 ⟨α.cls, (hg _ hα.cls_notMem).hol α hα rfl⟩
  case multi =>
    refine ⟨isWFunctorOn_pullΛ R _ _, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    exact (hrep ha).congr (eqNear_union h0 hg ha)
  case product =>
    intro α h1 h2 e
    rw [mem_unionU h0 hg] at h1
    rw [unionΛ_formClass]
    by_cases hct : α.cls.IsConn ∧ α.data.top = 0
    · exact isProductAt_of_isConn hct.1 hct.2 fun p => unionΛ_formClass 𝒟 α e
    · have h3 := (hg _ (notMem_emptyClasses h0 h1)).product α h1 (fun hc => Nat.one_le_iff_ne_zero.2 fun ht => hct ⟨hc, ht⟩) (fun p => (mem_unionU h0 hg).1 (h2 p)) e
      unfold IsProductAt at h3 ⊢
      simpa only [unionΛ_formClass] using h3
  case solution_iff =>
    intro α
    simp only [solution_iff_mem_sols h0 hg]
    exact mem_sols_iff_pieces h0 hg
  case compact =>
    intro a
    have h1 : {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = a ∧ z ∈ unionU 𝒟 ∧ 0 < unionΛ 𝒟 (formClass α α.cr)} = Prod.fst '' ((𝒟 a).sols ∩ {q | q.2 = 1}) := by
      ext z
      constructor
      · rintro ⟨α, rfl, rfl, h⟩
        exact ⟨(_, 1), ⟨(solution_iff_mem_sols h0 hg).1 h, rfl⟩, rfl⟩
      · rintro ⟨⟨z, t⟩, ⟨h, rfl : t = 1⟩, rfl⟩
        obtain ⟨α, -, h2, -⟩ := h.2.2
        obtain rfl : buildingClass δ α = z := h2
        have h3 := hg a (notMem_emptyClasses h0 h.1)
        have h4 : α.cls = a := (π_mem_classSet (α, none)).1 (h3.sub_class (h3.sub h.1))
        exact ⟨α, rfl, h4, (solution_iff_mem_sols h0 hg).2 (h4 ▸ h)⟩
    rw [h1]
    have h2 : IsCompact (𝒟 a).sols := by
      by_cases ha : a ∈ emptyClasses δ
      · rw [h0 a ha, ClassData.sols_empty]; exact isCompact_empty
      · exact (hg a ha).compact
    exact (h2.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst
  case generalPos =>
    intro x hx hpos
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    have hF : R.S.A.P (R.F x) = x := hR.1.1.1 x
    rw [pullΛ_union h0 hg (a := a) (by rw [hF]; exact ha)] at hpos
    obtain ⟨hx1, h2⟩ := (hg a (notMem_emptyClasses h0 ha)).generalPos x ha hpos
    exact ⟨hx1, IsReducedOntoAtPt.congr hR (hrep ha) (eqNear_union h0 hg ha) h2⟩
  case maxHeight_ne_zero =>
    intro α h1 _
    rw [← Building.height_cls]
    exact notMem_emptyClasses h0 ((mem_unionU h0 hg).1 h1)

end Union

/-- **Consistent perturbations from the induction step.** Let `Q` be a closed manifold of dimension `2 n - 1`, `n ≥ 2`, with a stable Hamiltonian structure, and assume the compactness of the spaces of holomorphic buildings of bounded type and area. If the induction step, with the straightening `stdRho`, holds for every class `a` for which there is a holomorphic building with the invariants of `a`, then every representative of `∂̄_J̃` has a consistent perturbation over an open neighbourhood of the holomorphic buildings. -/
theorem exists_consistentPerturbation (hn : 2 ≤ n) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (hstep : ∀ a ∉ emptyClasses δ, InductionStep R stdRho a) : ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), ConsistentPerturbation R 𝒰 Λ := by
  obtain ⟨𝒟, h0, hg⟩ := exists_isGood hc hstep
  exact ⟨_, _, consistentPerturbation_union h0 hg (isTameFredholm_dbarJ hn δ R hR).1⟩

end SFT
