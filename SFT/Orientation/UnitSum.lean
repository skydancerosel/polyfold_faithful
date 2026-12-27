import SFT.Orientation.UnionConst
import SFT.Orientation.FloorCarry
import SFT.Orientation.ComplexGluing

/-!
# The orientation `1 ⊗ 1*` on a disjoint union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

If the operators of two parts of a surface, restricted to the kernels of the constraints, are isomorphisms with the orientation `1 ⊗ 1*`, then so is the operator of the surface.

* **`Orientation.constrOr_unit_sum`**: the statement for the operators.
* `Orientation.constrOr_unit_of_subsingleton`, **`mapOr_of_isEmpty`**, `constrOr_floorConstOr_of_isEmpty`: the empty surface. All spaces are `0`, and the orientation of the linearized operator is `1 ⊗ 1*`.
* **`constrOr_floorConstOr_union`**: the statement for a map on the union of two parts.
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

namespace Orientation

/-! ## 1. The space `0` -/

section Zero

variable {E E' F F' V N X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem isIso_of_subsingleton [Subsingleton E] [Subsingleton F] (T : FredholmOp E F) : IsIso T := ⟨injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

theorem glue_unitOr_of_subsingleton [Subsingleton E] [Subsingleton F] [Subsingleton E'] [Subsingleton F'] {T : FredholmOp E F} {S : FredholmOp E' F'} {A : E ≃L[ℝ] E'} {Γ : F ≃L[ℝ] F'} (h : Near A Γ T S) (hT : IsIso T) (hS : IsIso S) :
    glue h (unitOr hT) = unitOr hS := by rw [glue_eq_conjOr h fun _ => Subsingleton.elim _ _, conjOr_unitOr hT hS]

theorem vcx_of_subsingleton [Subsingleton V] {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v) : vcx hJ = unitOr (isIso_of_subsingleton (zK V)) := (unitOr_eq_cxOr _ hJ (fun _ => rfl) fun _ => rfl).symm

theorem tr_unitOr_of_subsingleton [Subsingleton E] [Subsingleton F] {T S : FredholmOp E F} (h : Cpt T S) (hT : IsIso T) (hS : IsIso S) : tr h (unitOr hT) = unitOr hS := by
  obtain rfl : T = S := Subtype.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)
  exact tr_self _ _

theorem cplxOr_of_subsingleton [Subsingleton E] [Subsingleton F] {T : FredholmOp E F} {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hc : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) :
    cplxOr hJE hJF hc = unitOr (isIso_of_subsingleton T) := by
  rw [cplxOr_of_complex hJE hJF hc fun _ => Subsingleton.elim _ _, unitOr_eq_cxOr]

/-- **On the space `0`** the orientation with constraints is `1 ⊗ 1*`. -/
theorem constrOr_unit_of_subsingleton [Subsingleton V] [Subsingleton E] [Subsingleton F] [Subsingleton N] {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (B : V →L[ℝ] F) {D : FredholmOp E F} (hD : IsIso D) {ν : Or (zK N)} (hν : ν = unitOr (isIso_of_subsingleton (zK N))) {κ : Or (zK V)}
    (hκ : κ = unitOr (isIso_of_subsingleton (zK V))) : ∃ hI : IsIso (c.op B D), constrOr c B κ ν (unitOr hD) = unitOr hI := by
  have : Subsingleton X := (c.incl_injective).subsingleton
  refine ⟨isIso_of_subsingleton _, constrOr_eq_of ?_⟩
  rw [hν, hκ, sumRay_unitOr, sumRay_unitOr]
  exact (glue_unitOr_of_subsingleton _ _ _).symm

end Zero

/-! ## 2. The sum of two operators -/

section Sum

variable {E E₁ E₂ F F₁ F₂ V V₁ V₂ N N₁ N₂ X X₁ X₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [CompleteSpace N₁] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [CompleteSpace N₂]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- **If the operators of two parts are isomorphisms with the orientation `1 ⊗ 1*` on the kernels of the constraints, so is the operator of the whole.** The variations `V₂` and the values `N₂` of the constraints of the second part have even dimension. -/
theorem constrOr_unit_sum (hV : Even (finrank ℝ V₂)) (hN : Even (finrank ℝ N₂)) {e₁ : (V₁ × E₁) →L[ℝ] N₁} {e₂ : (V₂ × E₂) →L[ℝ] N₂} {e : (V × E) →L[ℝ] N} (c₁ : ConstraintCut e₁ X₁) (c₂ : ConstraintCut e₂ X₂) (c : ConstraintCut e X)
    {B₁ : V₁ →L[ℝ] F₁} {B₂ : V₂ →L[ℝ] F₂} {B : V →L[ℝ] F} {D₁ : FredholmOp E₁ F₁} {D₂ : FredholmOp E₂ F₂} {D : FredholmOp E F} {S : (E₁ × E₂) ≃L[ℝ] E} {Γ : (F₁ × F₂) ≃L[ℝ] F} (eS : ∀ w, D.1 (S w) = Γ ((prodOp D₁ D₂).1 w))
    (δ : (V₁ × V₂) ≃L[ℝ] V) (hB : ∀ v, B (δ v) = Γ (B₁ v.1, B₂ v.2)) (η : (N₁ × N₂) ≃L[ℝ] N) (he : ∀ w : (V₁ × V₂) × (E₁ × E₂), e (δ w.1, S w.2) = η (e₁ (w.1.1, w.2.1), e₂ (w.1.2, w.2.2)))
    {κ₁ : Or (zK V₁)} {κ₂ : Or (zK V₂)} {ν₁ : Or (zK N₁)} {ν₂ : Or (zK N₂)} {o₁ : Or D₁} {o₂ : Or D₂} (h₁ : ∃ hI : IsIso (c₁.op B₁ D₁), constrOr c₁ B₁ κ₁ ν₁ o₁ = unitOr hI) (h₂ : ∃ hI : IsIso (c₂.op B₂ D₂), constrOr c₂ B₂ κ₂ ν₂ o₂ = unitOr hI) :
    ∃ hI : IsIso (c.op B D), constrOr c B (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK κ₁ κ₂)) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) (sumK ν₁ ν₂)) (conjOr S Γ eS (sumRay o₁ o₂)) = unitOr hI := by
  obtain ⟨i₁, h₁⟩ := h₁
  obtain ⟨i₂, h₂⟩ := h₂
  let c₀ := c₁.sum c₂
  have he' : ∀ w : (V₁ × V₂) × (E₁ × E₂), e (δ w.1, S w.2) = η (sumConstraint e₁ e₂ w) := he
  have s0 := constrOr_sum_of_even c₁ c₂ B₁ B₂ hV hN κ₁ κ₂ ν₁ ν₂ o₁ o₂
  have i₀ : IsIso (c₀.op (B₁.prodMap B₂) (prodOp D₁ D₂)) := i₁.sum i₂
  rw [h₁, h₂, sumRay_unitOr, conjOr_unitOr _ i₀] at s0
  have q : ∀ x, (c.op B D).1 (carryE c₀ c S δ η he' x) = Γ ((c₀.op (B₁.prodMap B₂) (prodOp D₁ D₂)).1 x) := fun x => by
    change plusOp B D (c.incl (carryE c₀ c S δ η he' x)) = Γ (plusOp (B₁.prodMap B₂) (prodOp D₁ D₂) (c₀.incl x))
    rw [incl_carryE, plusOp_apply, plusOp_apply, map_add, hB, eS]; rfl
  have hI : IsIso (c.op B D) := by
    have h1 : ((c.op B D).1 : X → F) ∘ carryE c₀ c S δ η he' = Γ ∘ (c₀.op (B₁.prodMap B₂) (prodOp D₁ D₂)).1 := funext q
    exact (Function.Bijective.of_comp_iff _ (carryE c₀ c S δ η he').bijective).1 (h1 ▸ Γ.bijective.comp i₀)
  refine ⟨hI, ?_⟩
  have s1 := constrOr_carry c₀ c (near_of_eq eS) (B₁.prodMap B₂) B he' (sumK κ₁ κ₂) (sumK ν₁ ν₂) (sumRay o₁ o₂)
  rw [s0, glue_eq_conjOr _ q, conjOr_unitOr _ hI, glue_eq_conjOr _ eS] at s1
  exact s1.symm

end Sum

end Orientation

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m)

/-! ## 3. The empty surface -/

section Empty

variable [IsEmpty X.S]

theorem subsingleton_sec_of_isEmpty {k : ℕ} (hk : 2 ≤ k) : Subsingleton ((sec (isMatched_mapBundle 𝒜 h) k hk) m) := ⟨fun _ _ => BunMap.sev_ext fun y => isEmptyElim y⟩

theorem subsingleton_forms_of_isEmpty : Subsingleton ((mapBundle 𝒜 h).sp ℓ hℓ m) := ⟨fun _ _ => (mapBundle 𝒜 h).ev_inj fun y => isEmptyElim y⟩

theorem isEmpty_punct_of_isEmpty : IsEmpty W.Γ := ⟨fun x => isEmptyElim x.1⟩

theorem floorSec_isIso_of_isEmpty (ho : HasOrbitEnds W J a u) : IsIso (floorSec 𝒜 h ho hℓ m) := by
  have h1 := subsingleton_sec_of_isEmpty 𝒜 h m (hℓ.trans (Nat.le_succ ℓ))
  have h2 := subsingleton_forms_of_isEmpty 𝒜 h hℓ m
  exact isIso_of_subsingleton _

variable [DecidableEq W.Γ] {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **The linearized operator on the empty surface** has the orientation `1 ⊗ 1*`. -/
theorem mapOr_of_isEmpty : mapOr 𝒜 h hℓ hU hl hl' = unitOr (floorSec_isIso_of_isEmpty 𝒜 h hℓ m 𝒪.hasOrbitEnds) := by
  have h1 := subsingleton_sec_of_isEmpty 𝒜 h m (hℓ.trans (Nat.le_succ ℓ))
  have h2 := subsingleton_forms_of_isEmpty 𝒜 h hℓ m
  have h3 := isEmpty_punct_of_isEmpty (W := W)
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x => isEmptyElim x
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h 𝒪
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  obtain ⟨e, h4⟩ := mapOr_spec 𝒜 h hℓ hU hl hl' L 𝒞
  have key : ∀ (s : Finset W.Γ) (e : ∅ = s), (e ▸ (surfStart 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m)))).c : Or ((surfEx 𝒞 (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds)).T s)) = unitOr (isIso_of_subsingleton _) := by
    rintro s rfl
    exact cplxOr_of_subsingleton _ _ (isCompactOperator_crF_J _ _ _ 𝒞.zeroEnds)
  rw [key] at h4
  exact tr_injective _ (h4.symm.trans (tr_unitOr_of_subsingleton _ _ _).symm)

/-- **On the empty surface** the operator with constants and constraints has the orientation `1 ⊗ 1*`. -/
theorem constrOr_floorConstOr_of_isEmpty {V N X₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [Subsingleton V] [Subsingleton N] {e : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] N} (c : ConstraintCut e X₁) (B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m) {κ : Or (zK V)} (hκ : κ = unitOr (isIso_of_subsingleton (zK V))) {ν : Or (zK N)} (hν : ν = unitOr (isIso_of_subsingleton (zK N))) :
    ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)), constrOr c B κ ν (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')) = unitOr hI := by
  have h1 := subsingleton_sec_of_isEmpty 𝒜 h m (hℓ.trans (Nat.le_succ ℓ))
  have h2 := subsingleton_forms_of_isEmpty 𝒜 h hℓ m
  have h3 := isEmpty_punct_of_isEmpty (W := W)
  have e1 : floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl') = unitOr (isIso_of_subsingleton _) := by
    rw [mapOr_of_isEmpty, floorConstOr, colsOr, vcx_of_subsingleton, sumRay_unitOr, glue_unitOr_of_subsingleton _ _ (isIso_of_subsingleton _), conjOr_unitOr _ (isIso_of_subsingleton _)]
  rw [e1]
  exact constrOr_unit_of_subsingleton c B _ hν hκ

end Empty

/-! ## 4. The union of two parts -/

section Pair

variable [DecidableEq W.Γ] (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] {l : ∀ i, List (𝒰.sys i).Γ} (hn : ∀ i, (l i).Nodup) (hn' : ∀ i x, x ∈ l i)
  {V V₁ V₂ N N₁ N₂ X₀ X₁ X₂ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [CompleteSpace N₁] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [CompleteSpace N₂]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- **If the operators of the two parts, with constants and constraints, are isomorphisms with the orientation `1 ⊗ 1*`, so is the operator of the surface.** The punctures of the part `true` come first. -/
theorem constrOr_floorConstOr_union (hV : Even (finrank ℝ V₂)) (hN : Even (finrank ℝ N₂)) {l₀ : List W.Γ} (el : l₀ = (l true).map (Partition.IsSplit.pt 𝒰 true) ++ (l false).map (Partition.IsSplit.pt 𝒰 false)) (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀)
    {e₁ : (V₁ × Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ) →L[ℝ] N₁} {e₂ : (V₂ × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ) →L[ℝ] N₂} {e : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] N}
    (c₁ : ConstraintCut e₁ X₁) (c₂ : ConstraintCut e₂ X₂) (c : ConstraintCut e X₀) {B₁ : V₁ →L[ℝ] (mapBundle 𝒜 (𝒰.restr_map h true)).sp ℓ hℓ m} {B₂ : V₂ →L[ℝ] (mapBundle 𝒜 (𝒰.restr_map h false)).sp ℓ hℓ m} {B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m}
    (δ : (V₁ × V₂) ≃L[ℝ] V) (hB : ∀ v, B (δ v) = (isSplit_map 𝒜 h 𝒰).formU hℓ m (B₁ v.1, B₂ v.2)) (η : (N₁ × N₂) ≃L[ℝ] N) (he : ∀ v w, e (δ v, pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 w) = η (e₁ (v.1, w.1), e₂ (v.2, w.2)))
    {κ₁ : Or (zK V₁)} {κ₂ : Or (zK V₂)} {ν₁ : Or (zK N₁)} {ν₂ : Or (zK N₂)}
    (h₁ : ∃ hI : IsIso (c₁.op B₁ (floorMapOp 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m)), constrOr c₁ B₁ κ₁ ν₁ (floorConstOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true))) = unitOr hI)
    (h₂ : ∃ hI : IsIso (c₂.op B₂ (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m)), constrOr c₂ B₂ κ₂ ν₂ (floorConstOr 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false))) = unitOr hI) :
    ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)), constrOr c B (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK κ₁ κ₂)) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) (sumK ν₁ ν₂)) (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')) = unitOr hI := by
  rw [← mapOr_union 𝒰 hℓ hU hn hn' el hl hl', ← floorConstOr_union (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒰]
  exact constrOr_unit_sum hV hN c₁ c₂ c (floorMapOp_pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰) δ hB η (fun w => he w.1 w.2) h₁ h₂

end Pair

end SFT
