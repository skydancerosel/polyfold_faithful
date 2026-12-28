import SFT.OverField.BlockUnions
import SFT.OverField.ExpInvariance

/-!
# The invariance of the homology with closed forms, from the identities for the integrals

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.5. Let `H₀(t)` and `H₁(t)` be the Hamiltonians with closed forms of the two ends of a cobordism, `F` the family of the connected blocks and `G` the family of all blocks. This file collects what the integrals must satisfy and draws the conclusion.

* `MarkedFam.IsElementary`: the areas are not negative, the periods at the negative ends are bounded by those at the positive ends and the area, and a member of area `0` has `2h + |N| + |P| + |w| ≥ 1`. `MarkedFam.types`: the monomials of a family; `MarkedFam.IsElementary.elementary`: they satisfy the conditions `Elementary`.
* `MarkedPieces.hbarHam`: `H(t)` as a Hamiltonian over `ħ`, with the homology of `[H(t), ·]` on the series with the powers `ħ^g`, `g ≥ 0`, without partners of the variables `t_i`.
* `IsBlockData`: `F` is elementary with `F ∈ ħ⁻¹ W₊`, the identity `BlockBoundaryT` with one block, and the product formula `UnionIdentity` for unions.
* **`IsBlockData.isoOverCoeff`**: the homologies of `H₀(t)` and `H₁(t)` are isomorphic as algebras over the series in `t_i`, `ħ` and `T`. **`IsBlockData.isoOverCoeff_WP`**: the same on the algebra of the source.
* **`MarkedPieces.isoOverCoeff_restrict`**: classes without ends can be left out of `H(t)`; the homology does not change. The constant curves are of this kind.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces
open scoped NNReal

variable {O τ : Type*} {V : Vars O} {K : ℝ≥0} [Finite τ] {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## 1. The monomials of a family -/

theorem Elementary.union {O : Type*} {V : Vars O} {K : ℝ≥0} {M M' : Set (Mon O)} (h : Elementary V K M) (h' : Elementary V K M') : Elementary V K (M ∪ M') where
  area_nonneg b hb := hb.elim (h.area_nonneg b) (h'.area_nonneg b)
  period b hb := hb.elim (h.period b) (h'.period b)
  nu_pos b hb := hb.elim (h.nu_pos b) (h'.nu_pos b)
  finite C := ((h.finite C).union (h'.finite C)).subset fun _ ⟨h1, h2⟩ => h1.elim (fun h1 => Or.inl ⟨h1, h2⟩) fun h1 => Or.inr ⟨h1, h2⟩

namespace MarkedFam

variable {a : ZMod 2} {X : Type*} (F : MarkedFam V K odd 𝕜 a X)

/-- The monomials of a family. -/
def types : Set (Mon (O ⊕ τ)) := {m | ∃ x w, F.c x w ≠ 0 ∧ m = F.typ x w}

theorem mem_types_of_sum_ne {m : Mon (O ⊕ τ)} (h : F.sum.1 m ≠ 0) : m ∈ F.types :=
  let ⟨x, w, h1, h2, _⟩ := F.exists_of_sum_ne h
  ⟨x, w, h1, h2⟩

/-- **The conditions on the invariants of the members**: the areas are not negative, the periods at the negative ends are bounded by those at the positive ends and the area, and a member of area `0` is stable. -/
structure IsElementary : Prop where
  area : ∀ x w, F.c x w ≠ 0 → 0 ≤ F.A x
  period : ∀ x w, F.c x w ≠ 0 → ((F.N x).map V.T).sum ≤ ((F.P x).map V.T).sum + K * F.A x
  stable : ∀ x w, F.c x w ≠ 0 → F.A x = 0 → 1 ≤ 2 * F.h x + (F.N x).length + (F.P x).length + w.length

theorem IsElementary.elementary {F : MarkedFam V K odd 𝕜 a X} (h : F.IsElementary) : Elementary (V.withForms τ odd) K F.types where
  area_nonneg := by rintro _ ⟨x, w, h1, rfl⟩; exact h.area x w h1
  period := by
    rintro _ ⟨x, w, h1, rfl⟩
    rw [act_q_typ, act_p_typ]
    change _ ≤ _ + K * F.A x
    have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    linarith [h.period x w h1]
  nu_pos := by rintro _ ⟨x, w, h1, rfl⟩ hA; rw [nu_typ]; exact h.stable x w h1 hA
  finite C := by
    refine ((F.finite_typ C).image fun i => F.typ i.1 (wd i.2)).subset ?_
    rintro _ ⟨⟨x, w, h1, rfl⟩, h2⟩
    have e : F.typ x (wd (cnt w)) = F.typ x w := by rw [typ, typ, cnt_wd]
    refine ⟨(x, cnt w), ⟨?_, ?_⟩, e⟩
    · obtain ⟨s, h3, -⟩ := perm_sign_of_swap (V := V) (F.swap x) (perm_of_cnt (cnt_wd (cnt w)) : (wd (cnt w)).Perm w) []
      simp only [List.nil_append] at h3
      change F.c x (wd (cnt w)) ≠ 0
      rw [h3]
      exact mul_ne_zero (Rat.cast_ne_zero.2 (χ_ne_zero s)) h1
    · change (V.withForms τ odd).act (F.typ x (wd (cnt w))).p ≤ C ∧ (F.typ x (wd (cnt w))).A ≤ C ∧ ((F.typ x (wd (cnt w))).nu : ℝ) ≤ C
      rw [e]; exact h2

/-- A series lies in `ħ⁻¹ W₊` if the exponents of `ħ` are at least `-1`. -/
theorem sum_mem_oGe (h : ∀ x w, F.c x w ≠ 0 → -1 ≤ F.h x) : F.sum ∈ oGe 𝕜 ((V.withForms τ odd).dataHat K) (-1) := fun m hm => by
  obtain ⟨x, w, h1, rfl, -⟩ := F.exists_of_sum_ne hm
  exact h x w h1

theorem sum_hasNoQ : HasNoQ (Set.range Sum.inr) F.sum := F.sum_mem_noPartner

/-- **The conditions `ExpData` for a family of connected blocks.** -/
theorem expData {F : MarkedFam V K odd 𝕜 0 X} (hh : ∀ x w, F.c x w ≠ 0 → -1 ≤ F.h x) {M₀ : Set (Mon (O ⊕ τ))} (hM : Elementary (V.withForms τ odd) K M₀) (hF : F.types ⊆ M₀) : HatOver.ExpData M₀ F.sum where
  elem := hM
  supp m hm := hF (F.mem_types_of_sum_ne hm)
  even := by rw [F.grade_sum, χ_zero, Rat.cast_one, one_smul]
  low := F.sum_mem_oGe hh

end MarkedFam

/-! ## 2. The Hamiltonian with closed forms -/

/-- The completion of the Weyl algebra with the variables `t_i`. -/
abbrev isWeylT (V : Vars O) (K : ℝ≥0) (odd : τ → Prop) : IsWeyl (V.withForms τ odd) ((V.withForms τ odd).dataHat K) := isWeyl_dataHat _ K

/-- The Weyl algebra of the source with the variables `t_i`. -/
abbrev isWeylP (V : Vars O) (pol : Prop) (odd : τ → Prop) : IsWeyl (V.withForms τ odd) ((V.withForms τ odd).dataP pol) := isWeyl_dataP _ pol

namespace MarkedPieces

variable {X : Type*} (S : MarkedPieces V odd 𝕜 X)

/-- **`H(t)` as a Hamiltonian over `ħ`**, for classes of genus `g ≥ 0` with the boundary identity. Its homology is that of `[H(t), ·]` on the series with the powers `ħ^g`, `g ≥ 0`, only and without partners of the variables `t_i`. -/
def hbarHam (hS : S.PeriodBound K) (hg : ∀ x w, S.c x w ≠ 0 → 0 ≤ S.g x) (hb : S.Boundary) : HbarHam (hbarPartOver 𝕜 (Set.range Sum.inr) (isWeylT V K odd)) where
  H := (S.toFam hS).sum
  odd := ((S.toFam hS).grade_sum).trans (by rw [χ_one, Rat.cast_neg, Rat.cast_one, neg_one_smul])
  sq := S.toFam_sq hS hb
  mem := (oħ_mul_mem_iff (isWeylT V K odd)).2 ⟨(S.toFam hS).sum_mem_oGe fun x w h => by have := hg x w h; change -1 ≤ S.g x - 1; omega, (S.toFam hS).sum_hasNoQ⟩

theorem hbarHam_H (hS : S.PeriodBound K) (hg : ∀ x w, S.c x w ≠ 0 → 0 ≤ S.g x) (hb : S.Boundary) : (S.hbarHam hS hg hb).H = (S.toFam hS).sum := rfl

/-! ## 3. Classes without ends -/

open Classical in
/-- The classes in a set. -/
def restrict (E : Set X) : MarkedPieces V odd 𝕜 X where
  N := S.N
  P := S.P
  g := S.g
  A := S.A
  c x w := if x ∈ E then S.c x w else 0
  swap x l i j l' := by
    split_ifs
    · exact S.swap x l i j l'
    · rw [mul_zero]
  par x w h := S.par x w (ite_ne_right_iff.1 h).2
  bdd := S.bdd.imp fun _ hb x w h => hb x w (ite_ne_right_iff.1 h).2
  finite C := (S.finite C).subset fun _ ⟨w, h, h'⟩ => ⟨w, (ite_ne_right_iff.1 h).2, h'⟩

omit [Finite τ] in
theorem restrict_ne {E : Set X} {x : X} {w : List τ} (h : (S.restrict E).c x w ≠ 0) : x ∈ E ∧ S.c x w ≠ 0 := by
  classical exact ite_ne_right_iff.1 h

omit [Finite τ] in
theorem PeriodBound.restrict {S : MarkedPieces V odd 𝕜 X} (hS : S.PeriodBound K) (E : Set X) : (S.restrict E).PeriodBound K := hS.imp fun _ hb x w h => hb x w (S.restrict_ne h).2

/-- The series of the classes in `E` and of the others. -/
theorem restrict_add (hS : S.PeriodBound K) (E : Set X) : (S.toFam hS).sum = ((S.restrict E).toFam (hS.restrict E)).sum + ((S.restrict Eᶜ).toFam (hS.restrict Eᶜ)).sum := HatOver.ext fun m => by
  classical
  change (S.toFam hS).sum.1 m = ((S.restrict E).toFam (hS.restrict E)).sum.1 m + ((S.restrict Eᶜ).toFam (hS.restrict Eᶜ)).sum.1 m
  have key : ∀ (E : Set X) (i : X × (τ →₀ ℕ)), ((S.restrict E).toFam (hS.restrict E)).coef i * ((((S.restrict E).toFam (hS.restrict E)).term i).1.1 m : 𝕜) =
      if i.1 ∈ E then (S.toFam hS).coef i * (((S.toFam hS).term i).1.1 m : 𝕜) else 0 := fun E i => by
    split_ifs with h
    · have hc : ((S.restrict E).toFam (hS.restrict E)).c i.1 (wd i.2) = (S.toFam hS).c i.1 (wd i.2) := if_pos h
      have e1 : ((S.restrict E).toFam (hS.restrict E)).coef i = (S.toFam hS).coef i := by unfold MarkedFam.coef; rw [hc]; rfl
      have e2 : ((S.restrict E).toFam (hS.restrict E)).term i = (S.toFam hS).term i := by unfold MarkedFam.term; rw [hc]; rfl
      rw [e1, e2]
    · have hc : ((S.restrict E).toFam (hS.restrict E)).c i.1 (wd i.2) = 0 := if_neg h
      simp [MarkedFam.coef, hc]
  have hfin := ((S.toFam hS).locFin.fin m)
  have hf : ∀ E : Set X, (support fun i : X × (τ →₀ ℕ) => if i.1 ∈ E then (S.toFam hS).coef i * (((S.toFam hS).term i).1.1 m : 𝕜) else 0).Finite := fun E =>
    hfin.subset fun i hi => Rat.cast_ne_zero.1 (right_ne_zero_of_mul (ite_ne_right_iff.1 hi).2)
  rw [MarkedFam.sum_apply, MarkedFam.sum_apply, MarkedFam.sum_apply, finsum_congr (key E), finsum_congr (key Eᶜ), ← finsum_add_distrib (hf E) (hf Eᶜ)]
  refine finsum_congr fun i => ?_
  by_cases h : i.1 ∈ E
  · rw [if_pos h, if_neg (fun h' => h' h), add_zero]
  · rw [if_neg h, if_pos (show i.1 ∈ Eᶜ from h), zero_add]

variable {S} {E : Set X}

/-- The series of classes without ends contains the variables `t_i`, `ħ` and `T` only. -/
theorem isCoeff_restrict (hS : S.PeriodBound K) (hE : ∀ x ∈ E, S.N x = [] ∧ S.P x = []) : IsCoeff (Set.range Sum.inr) ((S.restrict E).toFam (hS.restrict E)).sum := fun m hm => by
  obtain ⟨x, w, h1, rfl, -⟩ := MarkedFam.exists_of_sum_ne _ hm
  obtain ⟨h2, h3⟩ := hE x ((S.restrict_ne h1).1)
  have e : ((S.restrict E).toFam (hS.restrict E)).typ x w = withT ⟨0, 0, S.g x - 1, S.A x⟩ (cnt w) := by
    change withT ⟨cnt (S.N x), cnt (S.P x), _, _⟩ _ = _
    rw [h2, h3]; rfl
  rw [e]
  refine ⟨(Finsupp.mapDomain_zero : Finsupp.mapDomain Sum.inl (0 : O →₀ ℕ) = 0), ?_⟩
  rintro (o | i) ho
  · refine absurd ?_ ho
    change (Finsupp.mapDomain Sum.inl (0 : O →₀ ℕ) + (cnt w).mapDomain Sum.inr : O ⊕ τ →₀ ℕ) (Sum.inl o) = 0
    rw [Finsupp.mapDomain_zero, zero_add]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  · exact ⟨i, rfl⟩

/-- The square of `H(t)` is `0` in the second completion if and only if the boundary identity holds. -/
theorem boundary_of_toFam_sq (hS : S.PeriodBound K) (h : (S.toFam hS).sum * (S.toFam hS).sum = 0) : S.Boundary := by
  refine S.H_mul_H_iff.1 (Subtype.ext ?_)
  rw [← over_mul_val_congr (D := (V.withForms τ odd).dataHat K) (D' := (V.withForms τ odd).data) rfl (S.toFam_sum hS) (S.toFam_sum hS), h]; rfl

variable (hS : S.PeriodBound K) (hg : ∀ x w, S.c x w ≠ 0 → 0 ≤ S.g x) (hb : S.Boundary) (hE : ∀ x ∈ E, S.N x = [] ∧ S.P x = [])

include hg in
theorem restrict_oGe (E : Set X) : ((S.restrict E).toFam (hS.restrict E)).sum ∈ oGe 𝕜 ((V.withForms τ odd).dataHat K) (-1) :=
  MarkedFam.sum_mem_oGe _ fun x w h => by have := hg x w (S.restrict_ne h).2; change -1 ≤ S.g x - 1; omega

/-- The Hamiltonian without the classes in `E`, as a difference. -/
def subEnds : HbarHam (hbarPartOver 𝕜 (Set.range Sum.inr) (isWeylT V K odd)) :=
  (S.hbarHam hS hg hb).subCoeff _ (isCoeff_restrict hS hE) (((S.restrict E).toFam (hS.restrict E)).grade_sum.trans (by rw [χ_one, Rat.cast_neg, Rat.cast_one, neg_one_smul])) (restrict_oGe hS hg E)

theorem subEnds_H : (subEnds hS hg hb hE).H = ((S.restrict Eᶜ).toFam (hS.restrict Eᶜ)).sum := by
  change (S.toFam hS).sum - ((S.restrict E).toFam (hS.restrict E)).sum = _
  rw [S.restrict_add hS E, add_sub_cancel_left]

include hS hg hb hE in
/-- **The boundary identity holds without the classes which have no ends.** -/
theorem boundary_restrict : (S.restrict Eᶜ).Boundary := by
  refine boundary_of_toFam_sq (hS.restrict Eᶜ) ?_
  rw [← subEnds_H hS hg hb hE]
  exact (subEnds hS hg hb hE).sq

/-- **Classes without ends, for example the constant curves, can be left out of `H(t)`**: the homology does not change. -/
theorem isoOverCoeff_restrict : (S.hbarHam hS hg hb).IsoOverCoeff ((S.restrict Eᶜ).hbarHam (hS.restrict Eᶜ) (fun x w h => hg x w (S.restrict_ne h).2) (boundary_restrict hS hg hb hE)) := by
  have e : (S.restrict Eᶜ).hbarHam (hS.restrict Eᶜ) (fun x w h => hg x w (S.restrict_ne h).2) (boundary_restrict hS hg hb hE) = subEnds hS hg hb hE := by
    have h1 : ∀ h h' : HbarHam (hbarPartOver 𝕜 (Set.range Sum.inr) (isWeylT V K odd)), h.H = h'.H → h = h' := by
      rintro ⟨⟨H, _, _⟩, _⟩ ⟨⟨H', _, _⟩, _⟩ h
      change H = H' at h
      subst h; rfl
    exact h1 _ _ (subEnds_H hS hg hb hE).symm
  rw [e]
  exact HbarHam.subCoeff_iso _ _ _ _

end MarkedPieces

/-! ## 4. The invariance -/

section Invariance

variable {X₀ X₁ X Y : Type*} {S₀ : MarkedPieces V odd 𝕜 X₀} {S₁ : MarkedPieces V odd 𝕜 X₁} (hS₀ : S₀.PeriodBound K) (hS₁ : S₁.PeriodBound K)

/-- **What the integrals over the blocks must satisfy**, for the Hamiltonians `S₀`, `S₁` of the two ends, the family `F` of the connected blocks and the family `G` of all blocks, where `k` is the number of the components:
the connected blocks have invariants as in `MarkedFam.IsElementary` and exponents `≥ -1` of `ħ`; there is one empty block, with the integral `1`; the product formula for unions holds; and the identity with one block holds. -/
structure IsBlockData (F : MarkedFam V K odd 𝕜 0 X) (G : MarkedFam V K odd 𝕜 0 Y) (k : Y → ℕ) : Prop where
  elem : F.IsElementary
  low : ∀ x w, F.c x w ≠ 0 → -1 ≤ F.h x
  empty : HasEmptyBlock G k
  union : UnionIdentity F G k
  boundary : BlockBoundaryT (S₀.toFam hS₀) G (S₁.toFam hS₁)

variable {hS₀ hS₁} {F : MarkedFam V K odd 𝕜 0 X} {G : MarkedFam V K odd 𝕜 0 Y} {k : Y → ℕ} (D : IsBlockData hS₀ hS₁ F G k)
  (hg₀ : ∀ x w, S₀.c x w ≠ 0 → 0 ≤ S₀.g x) (hb₀ : S₀.Boundary) (hg₁ : ∀ x w, S₁.c x w ≠ 0 → 0 ≤ S₁.g x) (hb₁ : S₁.Boundary)

include D in
/-- `H₀(t) U = U H₁(t)` with `U = :e^F:`. -/
theorem IsBlockData.intertwines {M₀ : Set (Mon (O ⊕ τ))} (hM : Elementary (V.withForms τ odd) K M₀) (hF : F.types ⊆ M₀) :
    (S₀.toFam hS₀).sum * HatOver.nexp (MarkedFam.expData D.low hM hF) = HatOver.nexp (MarkedFam.expData D.low hM hF) * (S₁.toFam hS₁).sum := by
  rw [← MarkedFam.sum_eq_nexp (MarkedFam.expData D.low hM hF) D.empty D.union]
  exact (blockBoundaryT_iff _ _ _).2 D.boundary

include D in
/-- **The Hamiltonians are related by one exponential**, if their classes have invariants as in `MarkedFam.IsElementary`. -/
theorem IsBlockData.expRel (e₀ : (S₀.toFam hS₀).IsElementary) (e₁ : (S₁.toFam hS₁).IsElementary) :
    HatOver.ExpRel (F.types ∪ ((S₀.toFam hS₀).types ∪ (S₁.toFam hS₁).types)) (S₀.hbarHam hS₀ hg₀ hb₀) (S₁.hbarHam hS₁ hg₁ hb₁) where
  supp₀ _ hm := Or.inr (Or.inl (MarkedFam.mem_types_of_sum_ne _ hm))
  supp₁ _ hm := Or.inr (Or.inr (MarkedFam.mem_types_of_sum_ne _ hm))
  exists_exp := ⟨F.sum, MarkedFam.expData D.low (D.elem.elementary.union (e₀.elementary.union e₁.elementary)) Set.subset_union_left, F.sum_hasNoQ,
    D.intertwines (D.elem.elementary.union (e₀.elementary.union e₁.elementary)) Set.subset_union_left⟩

include D in
/-- **The invariance of the homology with closed forms.** If the integrals over the blocks satisfy `IsBlockData`, then the homologies of `[H₀(t), ·]` and `[H₁(t), ·]` on the series with the powers `ħ^g`, `g ≥ 0`, are isomorphic as algebras over the series in `t_i`, `ħ` and `T`, by an isomorphism which preserves the parity. -/
theorem IsBlockData.isoOverCoeff : (S₀.hbarHam hS₀ hg₀ hb₀).IsoOverCoeff (S₁.hbarHam hS₁ hg₁ hb₁) := by
  have h := MarkedFam.expData D.low D.elem.elementary subset_rfl
  have hs := F.sum_hasNoQ
  exact HbarHam.isoOverCoeff_of_conj (fun f => HatOver.conj_nexpUnit_mem_posOver_iff h hs) (by rw [HatOver.nexpUnit_val]; exact HatOver.hasNoQ_nexp h hs)
    (HatOver.intertwines_nexp h (D.intertwines D.elem.elementary subset_rfl))

/-- **The conditions on the periods of a family**: `T(N) ≤ T(P)`, and `A + T(N) ≤ T(P)` if the coefficients have to be Laurent polynomials in `T`. For contact forms `A = T(P) - T(N)`. -/
def MarkedFam.HasPeriods (pol : Prop) {a : ZMod 2} {X : Type*} (F : MarkedFam V K odd 𝕜 a X) : Prop := ∀ x w, F.c x w ≠ 0 →
  ((F.N x).map V.T).sum ≤ ((F.P x).map V.T).sum ∧ (pol → F.A x + ((F.N x).map V.T).sum ≤ ((F.P x).map V.T).sum)

theorem MarkedFam.HasPeriods.types {pol : Prop} {a : ZMod 2} {X : Type*} {F : MarkedFam V K odd 𝕜 a X} (h : F.HasPeriods pol) : Weyl.HasPeriods (V.withForms τ odd) pol F.types where
  period := by
    rintro _ ⟨x, w, h1, rfl⟩
    rw [MarkedFam.act_q_typ, MarkedFam.act_p_typ]
    have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    linarith [(h x w h1).1]
  area hp := by
    rintro _ ⟨x, w, h1, rfl⟩
    rw [MarkedFam.act_q_typ, MarkedFam.act_p_typ]
    change F.A x + _ ≤ _
    have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    linarith [(h x w h1).2 hp]

theorem HasPeriods.union {O : Type*} {V : Vars O} {pol : Prop} {M M' : Set (Mon O)} (h : Weyl.HasPeriods V pol M) (h' : Weyl.HasPeriods V pol M') : Weyl.HasPeriods V pol (M ∪ M') where
  period b hb := hb.elim (h.period b) (h'.period b)
  area hp b hb := hb.elim (h.area hp b) (h'.area hp b)

include D in
/-- **The invariance on the algebra of the source**: the series in `ħ`, the letters `p` and the variables `t_i` whose coefficients are polynomials in the letters `q`, and, for `pol = True`, Laurent polynomials in `T`. -/
theorem IsBlockData.isoOverCoeff_WP {pol : Prop} (e₀ : (S₀.toFam hS₀).IsElementary) (e₁ : (S₁.toFam hS₁).IsElementary)
    (p₀ : (S₀.toFam hS₀).HasPeriods pol) (p₁ : (S₁.toFam hS₁).HasPeriods pol) (p : F.HasPeriods pol) :
    ∃ (k₀ : (V.withForms τ odd).AdmP pol (support (S₀.hbarHam hS₀ hg₀ hb₀).H.1)) (k₁ : (V.withForms τ odd).AdmP pol (support (S₁.hbarHam hS₁ hg₁ hb₁).H.1)),
      ((S₀.hbarHam hS₀ hg₀ hb₀).toPOver k₀).IsoOverCoeff ((S₁.hbarHam hS₁ hg₁ hb₁).toPOver k₁) :=
  ⟨_, _, WPOver.isoOverCoeff (p.types.union (p₀.types.union p₁.types)) (D.expRel hg₀ hb₀ hg₁ hb₁ e₀ e₁)⟩

end Invariance

end SFT.Weyl
