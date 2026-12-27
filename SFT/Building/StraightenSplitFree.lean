import SFT.Building.StraightenSplitJoin

/-!
# Decomposition of glued surfaces, 7: chains of cylinders which end at a free puncture

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7
(trivial cylinders, floors).

A surface with discs at finitely many ends: some of the ends are paired and glued with constants, the others, `e ∈ F`, are free. Some components are cylinders, with two ends each, paired or free. The cylinders are removed. If an end `e` of
another component is joined through cylinders to a free end `f`, then `e` is an end without a partner afterwards.

The proof adds for each free end `f` a disc with the pair `(f, f')` and the constant `0`; then every end has a partner, and `CylHyp.exists_dropAll_join` applies.

* `EndPairs.norm_dropAll_le`, `EndPairs.dropAll_zero`: bounds for the new constants.
* `CylHypFree`: the hypotheses on the cylinders.
* **`exists_dropAll_free`**: the gluing from the components which are not cylinders, with the ends which are paired, those which are joined to a free end, and the local properties of the map.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SFT

variable {S T E ι : Type}

/-! ## 1. The constants -/

section Constants

variable {𝒵 : CylFamily S E ι}

/-- **The new constants are not larger than the old ones.** -/
theorem EndPairs.norm_dropAll_le {m : ℝ} (hm : m ≤ 1) (K : List ι) (hs : ∀ i ∈ K, 1 ≤ ‖𝒵.s i‖) : ∀ {𝔓 : EndPairs E}, (∀ e, ‖𝔓.c e‖ ≤ m) → ∀ e, ‖(𝔓.dropAll 𝒵 K).c e‖ ≤ m := by
  induction K with
  | nil => exact fun h => h
  | cons i K ih =>
    intro 𝔓 h
    refine ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)) fun e => ?_
    unfold EndPairs.drop
    simp only
    split_ifs
    · have h1 := h (𝒵.e₁ i)
      have h2 := h (𝒵.e₂ i)
      have h3 := one_le_pow₀ (n := 2) (hs i List.mem_cons_self)
      rw [norm_div, norm_mul, norm_pow]
      refine (div_le_self (by positivity) h3).trans ?_
      nlinarith [norm_nonneg (𝔓.c (𝒵.e₁ i)), norm_nonneg (𝔓.c (𝒵.e₂ i))]
    · exact h e

/-- An end which is not glued remains an end which is not glued. -/
theorem EndPairs.dropAll_zero {r : ℝ} (K : List ι) : ∀ {𝔓 : EndPairs E} {U : Set S} {𝔇 : EndDiscs S E} {up : E → Prop} {ℓ : E → ℤ} {Θ : S → T} {R : Set T}, 0 < r → r ≤ 1 → IsEndGluing r U 𝔇 𝔓 Θ R →
    CylHyp U 𝔇 𝔓 𝒵 up ℓ K → ∀ e, 𝔓.c e = 0 → (𝔓.dropAll 𝒵 K).c e = 0 := by
  induction K with
  | nil => exact fun _ _ _ _ _ h => h
  | cons i K ih =>
    intro 𝔓 U 𝔇 up ℓ Θ R hr hr1 H hK e he
    have D := hK.dropHyp H hr hr1
    refine ih hr hr1 D.isEndGluing (hK.tail H hr hr1) e ?_
    by_cases h1 : e = 𝔓.σ (𝒵.e₁ i)
    · subst h1; rw [H.pairs.c_σ _ D.mem₁] at he; rw [D.c_a, he, zero_mul, zero_div]
    by_cases h2 : e = 𝔓.σ (𝒵.e₂ i)
    · subst h2; rw [H.pairs.c_σ _ D.mem₂] at he; rw [D.c_b, he, mul_zero, zero_div]
    rw [DropHyp.c_of_ne h1 h2, he]

end Constants

/-! ## 2. The discs which are added -/

/-- **The cylinders of the list `K`**, with ends in `A ∪ F`. -/
structure CylHypFree (U : Set S) (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (F : Set E) (𝒵 : CylFamily S E ι) (up : E → Prop) (ℓ : E → ℤ) (K : List ι) : Prop where
  level : IsLevel 𝔓 up ℓ
  nodup : K.Nodup
  cyl : ∀ i ∈ K, 𝔇.IsCyl (𝒵.C i) (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i)
  mem₁ : ∀ i ∈ K, 𝒵.e₁ i ∈ 𝔓.A ∪ F
  mem₂ : ∀ i ∈ K, 𝒵.e₂ i ∈ 𝔓.A ∪ F
  not_up₁ : ∀ i ∈ K, ¬ up (𝒵.e₁ i)
  up₂ : ∀ i ∈ K, up (𝒵.e₂ i)
  le : ∀ i ∈ K, ℓ (𝒵.e₁ i) ≤ ℓ (𝒵.e₂ i)
  sub : ∀ i ∈ K, 𝒵.C i ⊆ U
  disj : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (𝒵.C i) (𝒵.C j)
  off : ∀ i ∈ K, ∀ e ∈ 𝔓.A ∪ F, e ≠ 𝒵.e₁ i → e ≠ 𝒵.e₂ i → Disjoint (𝔇.D e) (𝒵.C i)

/-- The set `S` with closed discs, one for each end. -/
abbrev PlusDisc (S E : Type) : Type := S ⊕ (E × closedBall (0 : ℂ) 1)

/-- The discs at the ends `e` and at the added points `e'`. -/
def EndDiscs.plus (𝔇 : EndDiscs S E) : EndDiscs (PlusDisc S E) (E ⊕ E) where
  D := Sum.elim (fun e => Sum.inl '' 𝔇.D e) fun f => Sum.inr '' {x | x.1 = f ∧ ‖(x.2 : ℂ)‖ < 1}
  h := Sum.elim (fun e => Sum.elim (𝔇.h e) fun _ => 0) fun _ => Sum.elim (fun _ => 0) fun x => (x.2 : ℂ)

open Classical in
/-- The free ends `f` are paired with the added points `f'`, with the constant `0`. -/
def EndPairs.plus (𝔓 : EndPairs E) (F : Set E) : EndPairs (E ⊕ E) where
  A := Sum.inl '' (𝔓.A ∪ F) ∪ Sum.inr '' F
  σ := Sum.elim (fun e => if e ∈ F then Sum.inr e else Sum.inl (𝔓.σ e)) Sum.inl
  c := Sum.elim (fun e => if e ∈ F then 0 else 𝔓.c e) fun _ => 0

/-- The cylinders in the larger set. -/
def CylFamily.plus (𝒵 : CylFamily S E ι) : CylFamily (PlusDisc S E) (E ⊕ E) ι where
  C i := Sum.inl '' 𝒵.C i
  e₁ i := Sum.inl (𝒵.e₁ i)
  e₂ i := Sum.inl (𝒵.e₂ i)
  g₁ i t := Sum.inl (𝒵.g₁ i t)
  g₂ i t := Sum.inl (𝒵.g₂ i t)
  s := 𝒵.s

section Plus

variable {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {F : Set E} {Θ : S → T} {R : Set T} {𝒵 : CylFamily S E ι} {up : E → Prop} {ℓ : E → ℤ} {K : List ι} {pt : E → S}

theorem EndPairs.plus_σ_free {f : E} (h : f ∈ F) : (𝔓.plus F).σ (Sum.inl f) = Sum.inr f := if_pos h

theorem EndPairs.plus_σ {e : E} (h : e ∉ F) : (𝔓.plus F).σ (Sum.inl e) = Sum.inl (𝔓.σ e) := if_neg h

theorem EndPairs.plus_c_free {f : E} (h : f ∈ F) : (𝔓.plus F).c (Sum.inl f) = 0 := if_pos h

theorem EndPairs.plus_c {e : E} (h : e ∉ F) : (𝔓.plus F).c (Sum.inl e) = 𝔓.c e := if_neg h

theorem EndPairs.mem_plus_inl {e : E} : Sum.inl e ∈ (𝔓.plus F).A ↔ e ∈ 𝔓.A ∪ F := by simp [EndPairs.plus]

theorem EndPairs.mem_plus_inr {f : E} : Sum.inr f ∈ (𝔓.plus F).A ↔ f ∈ F := by simp [EndPairs.plus]

/-- The part of the larger set which is used. -/
def plusSet (U : Set S) (F : Set E) : Set (PlusDisc S E) := Sum.inl '' U ∪ Sum.inr '' {x | x.1 ∈ F}

theorem inl_mem_plusSet {p : S} : (Sum.inl p : PlusDisc S E) ∈ plusSet U F ↔ p ∈ U := by simp [plusSet]

theorem inr_mem_plusSet {x : E × closedBall (0 : ℂ) 1} : (Sum.inr x : PlusDisc S E) ∈ plusSet U F ↔ x.1 ∈ F := by simp [plusSet]

theorem inl_mem_plusD {e : E} {p : S} : (Sum.inl p : PlusDisc S E) ∈ 𝔇.plus.D (Sum.inl e) ↔ p ∈ 𝔇.D e := by simp [EndDiscs.plus]

theorem inr_mem_plusD {f : E} {x : E × closedBall (0 : ℂ) 1} : (Sum.inr x : PlusDisc S E) ∈ 𝔇.plus.D (Sum.inr f) ↔ x.1 = f ∧ ‖(x.2 : ℂ)‖ < 1 := by simp [EndDiscs.plus]

theorem inl_notMem_plusD {f : E} {p : S} : (Sum.inl p : PlusDisc S E) ∉ 𝔇.plus.D (Sum.inr f) := by simp [EndDiscs.plus]

theorem inr_notMem_plusD {e : E} {x : E × closedBall (0 : ℂ) 1} : (Sum.inr x : PlusDisc S E) ∉ 𝔇.plus.D (Sum.inl e) := by simp [EndDiscs.plus]

theorem isDiscs_plus (h : 𝔇.IsDiscs U (𝔓.A ∪ F)) : 𝔇.plus.IsDiscs (plusSet U F) (𝔓.plus F).A where
  sub := by
    rintro (e | f) he (p | x) hp
    · exact inl_mem_plusSet.2 (h.sub e (EndPairs.mem_plus_inl.1 he) (inl_mem_plusD.1 hp))
    · exact absurd hp inr_notMem_plusD
    · exact absurd hp inl_notMem_plusD
    · obtain ⟨h1, h2⟩ := inr_mem_plusD.1 hp
      exact inr_mem_plusSet.2 (h1 ▸ EndPairs.mem_plus_inr.1 he)
  lt := by
    rintro (e | f) he (p | x) hp
    · exact h.lt e (EndPairs.mem_plus_inl.1 he) p (inl_mem_plusD.1 hp)
    · exact absurd hp inr_notMem_plusD
    · exact absurd hp inl_notMem_plusD
    · exact (inr_mem_plusD.1 hp).2
  onto := by
    rintro (e | f) he z hz
    · obtain ⟨p, hp, h1⟩ := h.onto e (EndPairs.mem_plus_inl.1 he) z hz
      exact ⟨Sum.inl p, inl_mem_plusD.2 hp, h1⟩
    · exact ⟨Sum.inr (f, ⟨z, mem_closedBall_zero_iff.2 hz.le⟩), inr_mem_plusD.2 ⟨rfl, hz⟩, rfl⟩
  inj := by
    rintro (e | f) he (p | x) hp (q | y) hq hpq
    · exact congrArg _ (h.inj e (EndPairs.mem_plus_inl.1 he) (inl_mem_plusD.1 hp) (inl_mem_plusD.1 hq) hpq)
    · exact absurd hq inr_notMem_plusD
    · exact absurd hp inr_notMem_plusD
    · exact absurd hp inr_notMem_plusD
    · exact absurd hp inl_notMem_plusD
    · exact absurd hp inl_notMem_plusD
    · exact absurd hq inl_notMem_plusD
    · exact congrArg _ (Prod.ext ((inr_mem_plusD.1 hp).1.trans (inr_mem_plusD.1 hq).1.symm) (Subtype.ext hpq))
  disj := by
    rintro (e | f) he (e' | f') he' (p | x) hp hp'
    · exact congrArg _ (h.disj e (EndPairs.mem_plus_inl.1 he) e' (EndPairs.mem_plus_inl.1 he') p (inl_mem_plusD.1 hp) (inl_mem_plusD.1 hp'))
    · exact absurd hp inr_notMem_plusD
    · exact absurd hp' inl_notMem_plusD
    · exact absurd hp inr_notMem_plusD
    · exact absurd hp inl_notMem_plusD
    · exact absurd hp' inr_notMem_plusD
    · exact absurd hp inl_notMem_plusD
    · exact congrArg _ ((inr_mem_plusD.1 hp).1.symm.trans (inr_mem_plusD.1 hp').1)

theorem isPairing_plus (h : 𝔓.IsPairing r) (hr : 0 < r) (hF : Disjoint 𝔓.A F) : (𝔓.plus F).IsPairing r := by
  have hn : ∀ e ∈ 𝔓.A, e ∉ F := fun e he => disjoint_left.1 hF he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro (e | f) he
  · by_cases h1 : e ∈ F
    · rw [EndPairs.plus_σ_free h1]; exact EndPairs.mem_plus_inr.2 h1
    · rw [EndPairs.plus_σ h1]; exact EndPairs.mem_plus_inl.2 (Or.inl (h.mem e ((EndPairs.mem_plus_inl.1 he).resolve_right h1)))
  · exact EndPairs.mem_plus_inl.2 (Or.inr (EndPairs.mem_plus_inr.1 he))
  · by_cases h1 : e ∈ F
    · rw [EndPairs.plus_σ_free h1]; rfl
    · have h2 := (EndPairs.mem_plus_inl.1 he).resolve_right h1
      rw [EndPairs.plus_σ h1, EndPairs.plus_σ (hn _ (h.mem e h2)), h.invol e h2]
  · exact EndPairs.plus_σ_free (EndPairs.mem_plus_inr.1 he)
  · by_cases h1 : e ∈ F
    · rw [EndPairs.plus_σ_free h1]; exact Sum.inr_ne_inl
    · rw [EndPairs.plus_σ h1]; exact fun h2 => h.ne e ((EndPairs.mem_plus_inl.1 he).resolve_right h1) (Sum.inl_injective h2)
  · exact Sum.inl_ne_inr
  · by_cases h1 : e ∈ F
    · rw [EndPairs.plus_σ_free h1, EndPairs.plus_c_free h1]; rfl
    · have h2 := (EndPairs.mem_plus_inl.1 he).resolve_right h1
      rw [EndPairs.plus_σ h1, EndPairs.plus_c (hn _ (h.mem e h2)), EndPairs.plus_c h1, h.c_σ e h2]
  · exact EndPairs.plus_c_free (EndPairs.mem_plus_inr.1 he)
  · by_cases h1 : e ∈ F
    · rw [EndPairs.plus_c_free h1, norm_zero]; positivity
    · rw [EndPairs.plus_c h1]; exact h.c_lt e ((EndPairs.mem_plus_inl.1 he).resolve_right h1)
  · change ‖(0 : ℂ)‖ < _
    rw [norm_zero]; positivity

theorem inl_mem_dom_plus (hF : Disjoint 𝔓.A F) {p : S} : (Sum.inl p : PlusDisc S E) ∈ (𝔓.plus F).dom 𝔇.plus r (plusSet U F) ↔ p ∈ 𝔓.dom 𝔇 r U := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨inl_mem_plusSet.1 h1, fun e he hc hp => ?_⟩
    have h3 := disjoint_left.1 hF he
    have := h2 (Sum.inl e) (EndPairs.mem_plus_inl.2 (Or.inl he)) (by rwa [EndPairs.plus_c h3]) (inl_mem_plusD.2 hp)
    rwa [EndPairs.plus_c h3] at this
  · rintro ⟨h1, h2⟩
    refine ⟨inl_mem_plusSet.2 h1, ?_⟩
    rintro (e | f) he hc hp
    · have h3 : e ∉ F := fun h => hc (EndPairs.plus_c_free h)
      rw [EndPairs.plus_c h3] at hc ⊢
      exact h2 e ((EndPairs.mem_plus_inl.1 he).resolve_right h3) hc (inl_mem_plusD.1 hp)
    · exact absurd hp inl_notMem_plusD

theorem inr_mem_dom_plus {x : E × closedBall (0 : ℂ) 1} : (Sum.inr x : PlusDisc S E) ∈ (𝔓.plus F).dom 𝔇.plus r (plusSet U F) ↔ x.1 ∈ F := by
  refine ⟨fun h => inr_mem_plusSet.1 h.1, fun h => ⟨inr_mem_plusSet.2 h, ?_⟩⟩
  rintro (e | f) he hc hp
  · exact absurd hp inr_notMem_plusD
  · exact absurd rfl hc

/-- The map with the identity on the added discs is a gluing. -/
theorem isEndGluing_plus (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hr : 0 < r) (hF : Disjoint 𝔓.A F) (hD : 𝔇.IsDiscs U (𝔓.A ∪ F)) :
    IsEndGluing r (plusSet U F) 𝔇.plus (𝔓.plus F) (Sum.map Θ id : PlusDisc S E → PlusDisc T E) (plusSet R F) := by
  refine ⟨isDiscs_plus hD, isPairing_plus H.pairs hr hF, ?_, ?_⟩
  · rintro (t | x)
    · rw [inl_mem_plusSet, H.onto]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨Sum.inl p, (inl_mem_dom_plus hF).2 hp, rfl⟩
      · rintro ⟨p | y, hp, h⟩
        · exact ⟨p, (inl_mem_dom_plus hF).1 hp, Sum.inl_injective h⟩
        · exact absurd h Sum.inr_ne_inl
    · rw [inr_mem_plusSet]
      constructor
      · exact fun h => ⟨Sum.inr x, inr_mem_dom_plus.2 h, rfl⟩
      · rintro ⟨p | y, hp, h⟩
        · exact absurd h Sum.inl_ne_inr
        · obtain rfl : y = x := Sum.inr_injective h
          exact inr_mem_dom_plus.1 hp
  · rintro (p | x) hp (q | y) hq
    · have h1 : (Sum.map Θ id (Sum.inl p : PlusDisc S E) : PlusDisc T E) = Sum.map Θ id (Sum.inl q : PlusDisc S E) ↔ Θ p = Θ q := Sum.inl_injective.eq_iff
      rw [h1, H.eq_iff p ((inl_mem_dom_plus hF).1 hp) q ((inl_mem_dom_plus hF).1 hq), Sum.inl_injective.eq_iff]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
        have h3 := disjoint_left.1 hF he
        refine ⟨Sum.inl e, EndPairs.mem_plus_inl.2 (Or.inl he), ?_⟩
        unfold EndPairs.Rel
        rw [EndPairs.plus_c h3, EndPairs.plus_σ h3]
        exact ⟨a1, ⟨inl_mem_plusD.2 a2, a3⟩, ⟨inl_mem_plusD.2 a4, a5⟩, a6⟩
      · rintro ⟨e | f, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
        · have h3 : e ∉ F := fun h => a1 (EndPairs.plus_c_free h)
          rw [EndPairs.plus_c h3] at a1 a6
          rw [EndPairs.plus_σ h3] at a4 a5 a6
          exact ⟨e, (EndPairs.mem_plus_inl.1 he).resolve_right h3, a1, ⟨inl_mem_plusD.1 a2, a3⟩, ⟨inl_mem_plusD.1 a4, a5⟩, a6⟩
        · exact absurd rfl a1
    · refine iff_of_false Sum.inl_ne_inr ?_
      rintro (h | ⟨e | f, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩)
      · exact Sum.inl_ne_inr h
      · have h3 : e ∉ F := fun h => a1 (EndPairs.plus_c_free h)
        rw [EndPairs.plus_σ h3] at a4
        exact inr_notMem_plusD a4
      · exact a1 rfl
    · refine iff_of_false Sum.inr_ne_inl ?_
      rintro (h | ⟨e | f, he, a1, ⟨a2, a3⟩, -⟩)
      · exact Sum.inr_ne_inl h
      · exact inr_notMem_plusD a2
      · exact a1 rfl
    · have h1 : (Sum.map Θ id (Sum.inr x : PlusDisc S E) : PlusDisc T E) = Sum.map Θ id (Sum.inr y : PlusDisc S E) ↔ x = y := Sum.inr_injective.eq_iff
      rw [h1, Sum.inr_injective.eq_iff]
      refine ⟨Or.inl, ?_⟩
      rintro (h | ⟨e | f, he, a1, ⟨a2, a3⟩, -⟩)
      · exact h
      · exact absurd a2 inr_notMem_plusD
      · exact absurd rfl a1

open Classical in
theorem cylHyp_plus (H : CylHypFree U 𝔇 𝔓 F 𝒵 up ℓ K) :
    CylHyp (plusSet U F) 𝔇.plus (𝔓.plus F) 𝒵.plus (Sum.elim up fun f => ¬ up f) (Sum.elim ℓ fun f => if up f then ℓ f + 1 else ℓ f - 1) K where
  level := by
    refine ⟨?_, ?_⟩ <;> rintro (e | f) he
    · by_cases h1 : e ∈ F
      · rw [EndPairs.plus_σ_free h1]; exact Iff.rfl
      · rw [EndPairs.plus_σ h1]; exact H.level.up_σ e ((EndPairs.mem_plus_inl.1 he).resolve_right h1)
    · exact not_not.symm
    · intro hu
      by_cases h1 : e ∈ F
      · rw [EndPairs.plus_σ_free h1]
        change ℓ e < if up e then ℓ e + 1 else ℓ e - 1
        rw [if_pos (show up e from hu)]; omega
      · rw [EndPairs.plus_σ h1]; exact H.level.lt e ((EndPairs.mem_plus_inl.1 he).resolve_right h1) hu
    · intro hu
      change (if up f then ℓ f + 1 else ℓ f - 1) < ℓ f
      rw [if_neg (show ¬ up f from hu)]; omega
  nodup := H.nodup
  cyl i hi := by
    have h := H.cyl i hi
    have im : ∀ {p : S} {C : Set S}, (Sum.inl p : PlusDisc S E) ∈ Sum.inl '' C ↔ p ∈ C := fun {p C} => Sum.inl_injective.mem_set_image
    exact ⟨h.one_le, image_mono h.sub₁, image_mono h.sub₂, fun t => im.2 (h.mem₁ t), fun t => im.2 (h.mem₂ t), Sum.inl_injective.comp h.inj₁, Sum.inl_injective.comp h.inj₂,
      fun t u => Sum.inl_injective.eq_iff.trans (h.eq_iff t u), by
        rintro _ ⟨p, hp, rfl⟩; exact (h.cover₁ p hp).imp (congrArg _) fun ⟨t, ht⟩ => ⟨t, congrArg _ ht⟩, by
        rintro _ ⟨p, hp, rfl⟩; exact (h.cover₂ p hp).imp (congrArg _) fun ⟨t, ht⟩ => ⟨t, congrArg _ ht⟩,
      fun t => im.trans (h.disc₁ t), fun t => im.trans (h.disc₂ t), h.val₁, h.val₂⟩
  mem₁ i hi := EndPairs.mem_plus_inl.2 (H.mem₁ i hi)
  mem₂ i hi := EndPairs.mem_plus_inl.2 (H.mem₂ i hi)
  not_up₁ := H.not_up₁
  up₂ := H.up₂
  le := H.le
  sub i hi := by rintro _ ⟨p, hp, rfl⟩; exact inl_mem_plusSet.2 (H.sub i hi hp)
  disj i hi j hj hij := (disjoint_image_iff Sum.inl_injective).2 (H.disj i hi j hj hij)
  off i hi := by
    rintro (e | f) he h1 h2
    · exact (disjoint_image_iff Sum.inl_injective).2 (H.off i hi e (EndPairs.mem_plus_inl.1 he) (fun h => h1 (congrArg _ h)) fun h => h2 (congrArg _ h))
    · rw [disjoint_left]; rintro _ h3 ⟨p, -, rfl⟩; exact inl_notMem_plusD h3

/-! ## 3. The gluing without the cylinders -/

/-- **The ends which are paired** after the removal of the cylinders of the list: chains of cylinders which begin at `e` do not end at a free end. Only `A`, `σ` and the ends of the cylinders enter, not the constants. -/
def EndPairs.paired (𝔓 : EndPairs E) (𝒵 : CylFamily S E ι) (F : Set E) (K : List ι) : Set E :=
  {e | Sum.inl e ∈ ((𝔓.plus F).dropAll 𝒵.plus K).A ∧ ∃ e', ((𝔓.plus F).dropAll 𝒵.plus K).σ (Sum.inl e) = Sum.inl e'}

/-- `A` and `σ` after the removal depend only on `A`, `σ` and the ends of the cylinders. -/
theorem EndPairs.dropAll_congr {S' E : Type} {𝒵 : CylFamily S E ι} {𝒵' : CylFamily S' E ι} (h₁ : 𝒵.e₁ = 𝒵'.e₁) (h₂ : 𝒵.e₂ = 𝒵'.e₂) (K : List ι) : ∀ {𝔓 𝔓' : EndPairs E}, 𝔓.A = 𝔓'.A → 𝔓.σ = 𝔓'.σ →
    (𝔓.dropAll 𝒵 K).A = (𝔓'.dropAll 𝒵' K).A ∧ (𝔓.dropAll 𝒵 K).σ = (𝔓'.dropAll 𝒵' K).σ := by
  induction K with
  | nil => exact fun h h' => ⟨h, h'⟩
  | cons i K ih =>
    intro 𝔓 𝔓' h h'
    refine ih ?_ ?_
    · change 𝔓.A \ {𝒵.e₁ i, 𝒵.e₂ i} = 𝔓'.A \ {𝒵'.e₁ i, 𝒵'.e₂ i}; rw [h, h₁, h₂]
    · unfold EndPairs.drop; dsimp only; rw [h', h₁, h₂]

theorem EndPairs.paired_congr {S' : Type} {𝒵 : CylFamily S E ι} {𝒵' : CylFamily S' E ι} (h₁ : 𝒵.e₁ = 𝒵'.e₁) (h₂ : 𝒵.e₂ = 𝒵'.e₂) {𝔓 𝔓' : EndPairs E} (h : 𝔓.A = 𝔓'.A) (h' : 𝔓.σ = 𝔓'.σ) (F : Set E) (K : List ι) :
    𝔓.paired 𝒵 F K = 𝔓'.paired 𝒵' F K := by
  obtain ⟨a, b⟩ := EndPairs.dropAll_congr (𝒵 := 𝒵.plus) (𝒵' := 𝒵'.plus) (𝔓 := 𝔓.plus F) (𝔓' := 𝔓'.plus F) (funext fun i => congrArg Sum.inl (congrFun h₁ i)) (funext fun i => congrArg Sum.inl (congrFun h₂ i)) K
    (by unfold EndPairs.plus; dsimp only; rw [h]) (by unfold EndPairs.plus; dsimp only; rw [h'])
  unfold EndPairs.paired; rw [a, b]

section Final

variable [TopologicalSpace S]

theorem isTop_plus [TopologicalSpace E] [DiscreteTopology E] (h : 𝔇.IsTop (𝔓.A ∪ F)) : 𝔇.plus.IsTop (𝔓.plus F).A where
  isOpen := by
    rintro (e | f) he
    · exact isOpenMap_inl _ (h.isOpen e (EndPairs.mem_plus_inl.1 he))
    · refine isOpenMap_inr _ (((isOpen_discrete {f}).preimage continuous_fst).inter (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const))
  isClosed := by
    rintro (e | f) he ρ hρ
    · have e1 : {p | p ∈ (𝔇.plus : EndDiscs (PlusDisc S E) (E ⊕ E)).D (Sum.inl e) ∧ ‖𝔇.plus.h (Sum.inl e) p‖ ≤ ρ} = Sum.inl '' {p | p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ ≤ ρ} := by
        ext (p | x)
        · rw [Sum.inl_injective.mem_set_image]; exact and_congr_left fun _ => inl_mem_plusD
        · exact iff_of_false (fun h => inr_notMem_plusD h.1) (by rintro ⟨_, -, h⟩; exact Sum.inl_ne_inr h)
      rw [e1]; exact isClosedMap_inl _ (h.isClosed e (EndPairs.mem_plus_inl.1 he) ρ hρ)
    · have e1 : {p | p ∈ (𝔇.plus : EndDiscs (PlusDisc S E) (E ⊕ E)).D (Sum.inr f) ∧ ‖𝔇.plus.h (Sum.inr f) p‖ ≤ ρ} = Sum.inr '' {x : E × closedBall (0 : ℂ) 1 | x.1 = f ∧ ‖(x.2 : ℂ)‖ ≤ ρ} := by
        ext (p | x)
        · exact iff_of_false (fun h => inl_notMem_plusD h.1) (by rintro ⟨_, -, h⟩; exact Sum.inr_ne_inl h)
        · rw [Sum.inr_injective.mem_set_image]
          exact ⟨fun h => ⟨(inr_mem_plusD.1 h.1).1, h.2⟩, fun h => ⟨inr_mem_plusD.2 ⟨h.1, h.2.trans_lt hρ⟩, h.2⟩⟩
      rw [e1]
      exact isClosedMap_inr _ (((isClosed_discrete {f}).preimage continuous_fst).inter (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const))
  cont := by
    rintro (e | f) he
    · rintro (p | x) hp
      · have h1 := (h.cont e (EndPairs.mem_plus_inl.1 he)).continuousAt ((h.isOpen e (EndPairs.mem_plus_inl.1 he)).mem_nhds (inl_mem_plusD.1 hp))
        refine ContinuousAt.continuousWithinAt ?_
        exact (IsOpenEmbedding.inl.continuousAt_iff (g := 𝔇.plus.h (Sum.inl e))).1 h1
      · exact absurd hp inr_notMem_plusD
    · rintro (p | x) hp
      · exact absurd hp inl_notMem_plusD
      · refine ContinuousAt.continuousWithinAt ?_
        exact (IsOpenEmbedding.inr.continuousAt_iff (g := 𝔇.plus.h (Sum.inr f))).1 ((continuous_subtype_val.comp continuous_snd).continuousAt (x := x))

/-- **All cylinders are removed, also those with free ends.** `𝔓'` are the pairs of ends which are joined by chains of cylinders. An end `e` on another component which is not in `𝔓'` is joined to a free end. Every free end is joined to such an end, or
to another free end. -/
theorem exists_dropAll_free [TopologicalSpace T] [CompactSpace S] [T2Space T] [Finite E] (hr : 0 < r) (hr1 : r ≤ 1) (P : (S → T) → S → Prop) (hcongr : ∀ Θ Θ' : S → T, ∀ p, Θ' =ᶠ[𝓝 p] Θ → P Θ p → P Θ' p) (hPc : ∀ Θ p, P Θ p → ContinuousAt Θ p)
    {J : T → T → Prop} (hJ : Equivalence J) {Pu Tr Nt : Set T} (hTr : ∀ t t', t ∈ Pu → t' ∈ Pu → t ≠ t' → t' ∈ connectedComponent t → t ∈ Tr → J t t')
    (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hF : Disjoint 𝔓.A F) (hD : 𝔇.IsDiscs U (𝔓.A ∪ F)) (hK : CylHypFree U 𝔇 𝔓 F 𝒵 up ℓ K) (hU : IsClopen U) (hR : IsOpen R) (hC : ∀ i ∈ K, IsClopen (𝒵.C i)) (hCc : ∀ i ∈ K, IsPreconnected (𝒵.C i))
    (ht : 𝔇.IsTop (𝔓.A ∪ F)) (hc : 𝔇.IsCentre (𝔓.A ∪ F) pt) (hj : JoinHyp 𝔇 𝔓 r U Θ R 𝒵 K pt J Pu Tr Nt) (hjF : ∀ f ∈ F, Θ (pt f) ∈ Pu) (hg₁ : ∀ i ∈ K, Continuous (𝒵.g₁ i)) (hg₂ : ∀ i ∈ K, Continuous (𝒵.g₂ i))
    (h₁ : ∀ i ∈ K, ∀ Θ : S → T, ∀ e ∈ 𝔓.A ∪ F, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (𝒵.g₁ i (a * 𝔇.h e p)) → P (fun q => Θ (𝒵.g₁ i (a * 𝔇.h e q))) p)
    (h₂ : ∀ i ∈ K, ∀ Θ : S → T, ∀ e ∈ 𝔓.A ∪ F, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (𝒵.g₂ i (a * 𝔇.h e p)) → P (fun q => Θ (𝒵.g₂ i (a * 𝔇.h e q))) p)
    (hP : ∀ p ∈ 𝔓.dom 𝔇 r U, P Θ p) :
    ∃ (𝔓' : EndPairs E) (Θ' : S → T) (R' : Set T), IsEndGluing r (U \ ⋃ i ∈ K, 𝒵.C i) 𝔇 𝔓' Θ' R' ∧ (∀ e ∈ 𝔓'.A, e ∈ 𝔓.A ∪ F ∧ ∀ i ∈ K, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i) ∧
      (∀ m : ℝ, 0 ≤ m → m ≤ 1 → (∀ e, ‖𝔓.c e‖ ≤ m) → ∀ e, ‖𝔓'.c e‖ ≤ m) ∧ R' ⊆ R ∧ (∀ t ∈ R, t ∉ R' → t ∈ Tr) ∧
      (∀ p ∈ 𝔓.dom 𝔇 r U, p ∉ ⋃ i ∈ K, 𝒵.C i → p ∈ 𝔓'.dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i) ∧ Θ' p = Θ p) ∧ (∀ p ∈ 𝔓'.dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i), P Θ' p) ∧
      (∀ e ∈ 𝔓'.A, 𝔓'.c e = 0 → Θ' (pt e) ∈ Pu ∧ J (Θ' (pt e)) (Θ' (pt (𝔓'.σ e)))) ∧
      (∀ e ∈ 𝔓.A ∪ F, (∀ i ∈ K, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i) → e ∉ 𝔓'.A → Θ' (pt e) ∈ Pu ∧ ∃ f ∈ F, J (Θ' (pt e)) (Θ (pt f))) ∧
      (∀ f ∈ F, (∃ e ∈ 𝔓.A ∪ F, (∀ i ∈ K, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i) ∧ e ∉ 𝔓'.A ∧ J (Θ' (pt e)) (Θ (pt f))) ∨ ∃ f' ∈ F, f' ≠ f ∧ J (Θ (pt f)) (Θ (pt f'))) ∧
      𝔓'.A = 𝔓.paired 𝒵 F K ∧ ∀ p ∈ 𝔓'.dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i), ∃ p' ∈ 𝔓.dom 𝔇 r U, repAll (𝔓.plus F) 𝔇.plus r 𝒵.plus K (Sum.inl p) = Sum.inl p' ∧ Θ' p = Θ p' := by
  classical
  let _ : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  let O₁ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let col : PlusDisc T E → T := Sum.elim id fun x => Θ (pt x.1)
  let P' : (PlusDisc S E → PlusDisc T E) → PlusDisc S E → Prop := fun Ψ p => ContinuousAt Ψ p ∧ ∀ s, p = Sum.inl s → (∃ t, Ψ (Sum.inl s) = Sum.inl t) ∧ P (fun q => col (Ψ (Sum.inl q))) s
  let pt' : E ⊕ E → PlusDisc S E := Sum.elim (fun e => Sum.inl (pt e)) fun f => Sum.inr (f, O₁)
  let J' : PlusDisc T E → PlusDisc T E → Prop := fun t t' => J (col t) (col t')
  let Pu' : Set (PlusDisc T E) := Sum.inl '' Pu ∪ range fun f : E => Sum.inr (f, O₁)
  let Tr' : Set (PlusDisc T E) := Sum.inl '' Tr
  let Nt' : Set (PlusDisc T E) := Sum.inl '' Nt ∪ Sum.inr '' {x | x.1 ∈ F}
  have H' := isEndGluing_plus H hr hF hD
  have hK' := cylHyp_plus hK
  have hT' := isTop_plus (𝔓 := 𝔓) ht
  -- compositions with continuous maps
  have comp : ∀ (g : ℂ → S), Continuous g → (∀ Θ : S → T, ∀ e ∈ 𝔓.A ∪ F, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (g (a * 𝔇.h e p)) → P (fun q => Θ (g (a * 𝔇.h e q))) p) →
      ∀ Ψ : PlusDisc S E → PlusDisc T E, ∀ e ∈ (𝔓.plus F).A, ∀ a : ℂ, ∀ p ∈ 𝔇.plus.D e, ‖𝔇.plus.h e p‖ < r → P' Ψ (Sum.inl (g (a * 𝔇.plus.h e p))) → P' (fun q => Ψ (Sum.inl (g (a * 𝔇.plus.h e q)))) p := by
    intro g hg hh Ψ e he a p hp hpr hΨ
    have hcp : ContinuousAt (𝔇.plus.h e) p := (hT'.cont e he).continuousAt ((hT'.isOpen e he).mem_nhds hp)
    refine ⟨ContinuousAt.comp (g := Ψ) hΨ.1 (continuous_inl.continuousAt.comp (hg.continuousAt.comp (continuousAt_const.mul hcp))), ?_⟩
    rintro s rfl
    rcases e with e | f
    · obtain ⟨a1, a2⟩ := hΨ.2 _ rfl
      exact ⟨a1, hh _ e (EndPairs.mem_plus_inl.1 he) a s (inl_mem_plusD.1 hp) hpr a2⟩
    · exact absurd hp inl_notMem_plusD
  obtain ⟨Θ₁, R₁, b1, b3, b4, b5, b6, b7, b8, b9⟩ := CylHyp.exists_dropAll_join (𝔇 := 𝔇.plus) (𝒵 := 𝒵.plus) (pt := pt') hr hr1 P' (fun Ψ Ψ' p h hp => ⟨hp.1.congr h.symm, fun s hs => by
        subst hs
        obtain ⟨⟨t, a1⟩, a2⟩ := hp.2 s rfl
        have e1 : Ψ' (Sum.inl s) = Ψ (Sum.inl s) := h.self_of_nhds
        exact ⟨⟨t, e1.trans a1⟩, hcongr _ _ s ((continuous_inl.tendsto s).eventually (h.mono fun q hq => congrArg col hq)) a2⟩⟩) (fun _ _ h => h.1)
    (J := J') ⟨fun _ => hJ.refl _, fun h => hJ.symm h, fun h h' => hJ.trans h h'⟩ (Pu := Pu') (Tr := Tr') (Nt := Nt') (by
      rintro _ t' h1 h2 hne hcc ⟨t, ht1, rfl⟩
      have h3 : t' ∈ (Sum.inl '' (univ : Set T) : Set (PlusDisc T E)) :=
        (show IsClopen (Sum.inl '' (univ : Set T) : Set (PlusDisc T E)) from ⟨isClosedMap_inl _ isClosed_univ, isOpenMap_inl _ isOpen_univ⟩).connectedComponent_subset ⟨t, mem_univ _, rfl⟩ hcc
      obtain ⟨t', -, rfl⟩ := h3
      have p1 : ∀ t : T, (Sum.inl t : PlusDisc T E) ∈ Pu' → t ∈ Pu := by
        rintro t (⟨_, h, h'⟩ | ⟨f, h⟩)
        · exact Sum.inl_injective h' ▸ h
        · exact absurd h Sum.inr_ne_inl
      refine hTr t t' (p1 _ h1) (p1 _ h2) (fun h => hne (congrArg _ h)) ?_ ht1
      have hcont : Continuous (Sum.elim id (fun _ => t) : PlusDisc T E → T) := continuous_id.sumElim continuous_const
      exact hcont.image_connectedComponent_subset (Sum.inl t) (mem_image_of_mem _ hcc)) K
    H' hK' ⟨(isClosedMap_inl _ hU.1).union (isClosedMap_inr _ ((isClosed_discrete F).preimage continuous_fst)), (isOpenMap_inl _ hU.2).union (isOpenMap_inr _ ((isOpen_discrete F).preimage continuous_fst))⟩
    ((isOpenMap_inl _ hR).union (isOpenMap_inr _ ((isOpen_discrete F).preimage continuous_fst))) (fun i hi => ⟨isClosedMap_inl _ (hC i hi).1, isOpenMap_inl _ (hC i hi).2⟩) (fun i hi => (hCc i hi).image _ continuous_inl.continuousOn) hT'
    ⟨by
      rintro (e | f) he
      · exact inl_mem_plusD.2 (hc.mem e (EndPairs.mem_plus_inl.1 he))
      · exact inr_mem_plusD.2 ⟨rfl, by rw [norm_zero]; exact one_pos⟩, by
      rintro (e | f) he
      · exact hc.zero e (EndPairs.mem_plus_inl.1 he)
      · rfl⟩
    ⟨by
      rintro (e | f) he h0
      · by_cases h1 : e ∈ F
        · exact Or.inl ⟨_, hjF e h1, rfl⟩
        · rw [EndPairs.plus_c h1] at h0; exact Or.inl ⟨_, hj.punct e ((EndPairs.mem_plus_inl.1 he).resolve_right h1) h0, rfl⟩
      · exact Or.inr ⟨f, rfl⟩, by
      rintro (e | f) he h0
      · by_cases h1 : e ∈ F
        · rw [EndPairs.plus_σ_free h1]; exact hJ.refl _
        · rw [EndPairs.plus_c h1] at h0; rw [EndPairs.plus_σ h1]; exact hj.joined e ((EndPairs.mem_plus_inl.1 he).resolve_right h1) h0
      · exact hJ.refl _, by
      rintro _ (⟨t, ht1, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨q, hq, hqC, rfl⟩ := hj.rep t ht1
        refine ⟨Sum.inl q, (inl_mem_dom_plus hF).2 hq, ?_, rfl⟩
        simp only [mem_iUnion, not_exists] at hqC ⊢
        rintro i hi ⟨q', hq', h⟩; exact hqC i hi (Sum.inl_injective h ▸ hq')
      · refine ⟨Sum.inr x, inr_mem_dom_plus.2 hx, ?_, rfl⟩
        simp only [mem_iUnion, not_exists]
        rintro i hi ⟨q', hq', h⟩; exact Sum.inl_ne_inr h, by
      rintro (t | x) ht1 hd
      · refine ⟨t, hj.triv t (inl_mem_plusSet.1 ht1) (disjoint_left.2 fun t' h1 h2 => ?_), rfl⟩
        exact disjoint_left.1 hd (continuous_inl.image_connectedComponent_subset t (mem_image_of_mem _ h1)) (Or.inl ⟨t', h2, rfl⟩)
      · exact absurd (Or.inr ⟨x, inr_mem_plusSet.1 ht1, rfl⟩) (disjoint_left.1 hd mem_connectedComponent)⟩
    (fun i hi => comp _ (hg₁ i hi) (h₁ i hi)) (fun i hi => comp _ (hg₂ i hi) (h₂ i hi)) (by
      rintro (p | x) hp
      · have h3 := hP p ((inl_mem_dom_plus hF).1 hp)
        refine ⟨(IsOpenEmbedding.inl.continuousAt_iff (g := Sum.map Θ id)).1 (continuous_inl.continuousAt.comp (hPc _ _ h3)), ?_⟩
        rintro s hs
        obtain rfl := Sum.inl_injective hs
        exact ⟨⟨_, rfl⟩, h3⟩
      · exact ⟨(IsOpenEmbedding.inr.continuousAt_iff (g := Sum.map Θ id)).1 continuous_inr.continuousAt, fun s hs => absurd hs Sum.inr_ne_inl⟩)
  set 𝔔 := (𝔓.plus F).dropAll 𝒵.plus K with h𝔔
  have hzero : ∀ f, 𝔔.c (Sum.inr f) = 0 := fun f => EndPairs.dropAll_zero K hr hr1 H' hK' _ rfl
  have hmem : ∀ e, Sum.inl e ∈ 𝔔.A ↔ e ∈ 𝔓.A ∪ F ∧ ∀ i ∈ K, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i := fun e => (EndPairs.mem_dropAll K).trans (and_congr EndPairs.mem_plus_inl
    (forall₂_congr fun i _ => and_congr (Sum.inl_injective.ne_iff) (Sum.inl_injective.ne_iff)))
  have hmem' : ∀ f, Sum.inr f ∈ 𝔔.A ↔ f ∈ F := fun f => (EndPairs.mem_dropAll K).trans ((and_iff_left fun i _ => ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩).trans EndPairs.mem_plus_inr)
  -- the added points are not moved
  have hUC : (plusSet U F \ ⋃ i ∈ K, 𝒵.plus.C i : Set (PlusDisc S E)) = plusSet (U \ ⋃ i ∈ K, 𝒵.C i) F := by
    ext (p | x)
    · have h5 : (Sum.inl p : PlusDisc S E) ∈ ⋃ i ∈ K, 𝒵.plus.C i ↔ p ∈ ⋃ i ∈ K, 𝒵.C i := by
        simp only [mem_iUnion]; exact exists₂_congr fun i _ => Sum.inl_injective.mem_set_image
      rw [Set.mem_sdiff, inl_mem_plusSet, inl_mem_plusSet, h5]; rfl
    · rw [Set.mem_sdiff, inr_mem_plusSet, inr_mem_plusSet]
      refine and_iff_left ?_
      simp only [mem_iUnion, not_exists]; rintro i hi ⟨p, -, h⟩; exact Sum.inl_ne_inr h
  have hinr : ∀ x : E × closedBall (0 : ℂ) 1, x.1 ∈ F → Sum.inr x ∈ 𝔔.dom 𝔇.plus r (plusSet U F \ ⋃ i ∈ K, 𝒵.plus.C i) ∧ Θ₁ (Sum.inr x) = Sum.inr x := fun x h1 => by
    refine b5 _ (inr_mem_dom_plus.2 h1) ?_
    simp only [mem_iUnion, not_exists]; rintro i hi ⟨p, -, h⟩; exact Sum.inl_ne_inr h
  -- the pairs without added points
  let 𝔓' : EndPairs E := ⟨{e | Sum.inl e ∈ 𝔔.A ∧ ∃ e', 𝔔.σ (Sum.inl e) = Sum.inl e'}, fun e => Sum.elim id id (𝔔.σ (Sum.inl e)), fun e => 𝔔.c (Sum.inl e)⟩
  have hσ : ∀ e ∈ 𝔓'.A, 𝔔.σ (Sum.inl e) = Sum.inl (𝔓'.σ e) := by
    rintro e ⟨-, e', h⟩; change _ = Sum.inl (Sum.elim id id (𝔔.σ (Sum.inl e))); rw [h]; rfl
  have hc' : ∀ e, 𝔔.c (Sum.inl e) = 𝔓'.c e := fun _ => rfl
  let Θ' : S → T := fun p => col (Θ₁ (Sum.inl p))
  -- pairs with a constant which is not zero
  have hin : ∀ e, Sum.inl e ∈ 𝔔.A → 𝔔.c (Sum.inl e) ≠ 0 → e ∈ 𝔓'.A := fun e he h0 => ⟨he, by
    rcases h : 𝔔.σ (Sum.inl e) with e' | f
    · exact ⟨e', rfl⟩
    · exact absurd ((b1.pairs.c_σ _ he).symm.trans (h ▸ hzero f)) h0⟩
  have hdom : ∀ p, Sum.inl p ∈ 𝔔.dom 𝔇.plus r (plusSet U F \ ⋃ i ∈ K, 𝒵.plus.C i) ↔ p ∈ 𝔓'.dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i) := fun p => by
    rw [hUC]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨inl_mem_plusSet.1 h1, fun e he h0 hp => h2 (Sum.inl e) he.1 h0 (inl_mem_plusD.2 hp)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨inl_mem_plusSet.2 h1, ?_⟩
      rintro (e | f) he h0 hp
      · exact h2 e (hin e he h0) h0 (inl_mem_plusD.1 hp)
      · exact absurd (hzero f) h0
  have hval : ∀ p ∈ 𝔓'.dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i), Θ₁ (Sum.inl p) = Sum.inl (Θ' p) := fun p hp => by
    obtain ⟨t, h⟩ := ((b6 _ ((hdom p).2 hp)).2 p rfl).1
    change _ = Sum.inl (col _); rw [h]; rfl
  have hR : ∀ t, (Sum.inl t : PlusDisc T E) ∈ plusSet R F ↔ t ∈ R := fun t => inl_mem_plusSet
  have hdisc : 𝔇.IsDiscs (U \ ⋃ i ∈ K, 𝒵.C i) 𝔓'.A := by
    have h1 := hD.mono (B := 𝔓'.A) fun e he => ((hmem e).1 he.1).1
    refine ⟨fun e he p hp => ?_, h1.lt, h1.onto, h1.inj, h1.disj⟩
    have := b1.discs.sub _ he.1 (inl_mem_plusD.2 hp)
    rw [hUC] at this; exact inl_mem_plusSet.1 this
  have hσm : ∀ e ∈ 𝔓'.A, 𝔓'.σ e ∈ 𝔓'.A ∧ 𝔓'.σ (𝔓'.σ e) = e := fun e he => by
    have h1 := b1.pairs.mem _ he.1
    have h2 := b1.pairs.invol _ he.1
    rw [hσ e he] at h1 h2
    have h3 : 𝔓'.σ e ∈ 𝔓'.A := ⟨h1, e, h2⟩
    exact ⟨h3, Sum.inl_injective ((hσ _ h3).symm.trans h2)⟩
  refine ⟨𝔓', Θ', {t | Sum.inl t ∈ R₁}, ⟨hdisc, ⟨fun e he => (hσm e he).1, fun e he => (hσm e he).2, fun e he h => b1.pairs.ne _ he.1 ((hσ e he).trans (congrArg _ h)), fun e he => ?_, fun e he => b1.pairs.c_lt _ he.1⟩, fun t => ⟨fun h => ?_, ?_⟩, fun p hp q hq => ?_⟩,
    fun e he => (hmem e).1 he.1, fun m hm0 hm1 hm e => ?_, fun t h => (hR t).1 (b3 h), fun t h h' => ?_, fun p hp hpC => ?_, fun p hp => ?_, fun e he h0 => ?_, fun e he hn hne => ?_, fun f hf => ?_, rfl, fun p hp => ?_⟩
  · have := b1.pairs.c_σ _ he.1
    rwa [hσ e he] at this
  · obtain ⟨p | x, hp, h1⟩ := (b1.onto _).1 h
    · have h2 := (hdom p).1 hp
      exact ⟨p, h2, Sum.inl_injective ((hval p h2).symm.trans h1)⟩
    · have h2 := hp.1
      rw [hUC] at h2
      have h3 := inr_mem_plusSet.1 h2
      exact absurd ((hinr x h3).2.symm.trans h1) Sum.inr_ne_inl
  · rintro ⟨p, hp, rfl⟩
    exact (b1.onto _).2 ⟨_, (hdom p).2 hp, hval p hp⟩
  · have h1 := b1.eq_iff _ ((hdom p).2 hp) _ ((hdom q).2 hq)
    rw [hval p hp, hval q hq, Sum.inl_injective.eq_iff, Sum.inl_injective.eq_iff] at h1
    rw [h1]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨e | f, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      · have he' := hin e he a1
        rw [hσ e he'] at a4 a5 a6
        exact ⟨e, he', a1, ⟨inl_mem_plusD.1 a2, a3⟩, ⟨inl_mem_plusD.1 a4, a5⟩, a6⟩
      · exact absurd (hzero f) a1
    · rintro ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      refine ⟨Sum.inl e, he.1, a1, ⟨inl_mem_plusD.2 a2, a3⟩, ?_, ?_⟩
      · rw [hσ e he]; exact ⟨inl_mem_plusD.2 a4, a5⟩
      · rw [hσ e he]; exact a6
  · refine EndPairs.norm_dropAll_le (𝒵 := 𝒵.plus) hm1 K (fun i hi => (hK.cyl i hi).one_le) ?_ _
    rintro (e | f)
    · by_cases h1 : e ∈ F
      · rw [EndPairs.plus_c_free h1, norm_zero]; exact hm0
      · rw [EndPairs.plus_c h1]; exact hm e
    · change ‖(0 : ℂ)‖ ≤ m; rw [norm_zero]; exact hm0
  · obtain ⟨_, h1, h2⟩ := b4 (Sum.inl t) ((hR t).2 h) h'
    exact Sum.inl_injective h2 ▸ h1
  · obtain ⟨h1, h2⟩ := b5 _ ((inl_mem_dom_plus hF).2 hp) (by
      simp only [mem_iUnion, not_exists] at hpC ⊢
      rintro i hi ⟨q, hq, h⟩; exact hpC i hi (Sum.inl_injective h ▸ hq))
    exact ⟨(hdom p).1 h1, congrArg col h2⟩
  · exact ((b6 _ ((hdom p).2 hp)).2 p rfl).2
  · obtain ⟨h1, h2⟩ := b7 _ he.1 h0
    rw [hσ e he] at h2
    have h3 : pt e ∈ 𝔓'.dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i) := by
      have hpe := hc.mem e ((hmem e).1 he.1).1
      refine ⟨hdisc.sub e he hpe, fun e' he' h0' hp => ?_⟩
      obtain rfl := hdisc.disj e he e' he' _ hpe hp
      exact absurd h0 h0'
    refine ⟨?_, h2⟩
    rw [show pt' (Sum.inl e) = Sum.inl (pt e) from rfl, hval _ h3] at h1
    rcases h1 with ⟨_, h, h'⟩ | ⟨f, h⟩
    · exact Sum.inl_injective h' ▸ h
    · exact absurd h Sum.inr_ne_inl
  · have he' := (hmem e).2 ⟨he, hn⟩
    rcases h : 𝔔.σ (Sum.inl e) with e' | f
    · exact absurd ⟨he', e', h⟩ hne
    have h0 : 𝔔.c (Sum.inl e) = 0 := (b1.pairs.c_σ _ he').symm.trans (h ▸ hzero f)
    have hf : f ∈ F := (hmem' f).1 (h ▸ b1.pairs.mem _ he')
    obtain ⟨h1, h2⟩ := b7 _ he' h0
    rw [h] at h2
    have h3 : pt e ∈ 𝔓'.dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i) := by
      have hpe := hc.mem e he
      refine ⟨?_, fun e' he'' h0' hp => ?_⟩
      · have := b1.discs.sub _ he' (inl_mem_plusD.2 hpe)
        rw [hUC] at this; exact inl_mem_plusSet.1 this
      · obtain rfl := hD.disj e he e' ((hmem e').1 he''.1).1 _ hpe hp
        exact absurd he'' hne
    refine ⟨?_, f, hf, ?_⟩
    · rw [show pt' (Sum.inl e) = Sum.inl (pt e) from rfl, hval _ h3] at h1
      rcases h1 with ⟨_, h, h'⟩ | ⟨f, h⟩
      · exact Sum.inl_injective h' ▸ h
      · exact absurd h Sum.inr_ne_inl
    · have h4 : J (col (Θ₁ (Sum.inl (pt e)))) (col (Θ₁ (Sum.inr (f, O₁)))) := h2
      rw [(hinr (f, O₁) hf).2] at h4
      exact h4
  · obtain ⟨-, h2⟩ := b7 _ ((hmem' f).2 hf) (hzero f)
    have h4 : J (col (Θ₁ (Sum.inr (f, O₁)))) (col (Θ₁ (pt' (𝔔.σ (Sum.inr f))))) := h2
    rw [(hinr (f, O₁) hf).2] at h4
    have hm := b1.pairs.mem _ ((hmem' f).2 hf)
    have hi := b1.pairs.invol _ ((hmem' f).2 hf)
    have hne := b1.pairs.ne _ ((hmem' f).2 hf)
    rcases h : 𝔔.σ (Sum.inr f) with e | f'
    · rw [h] at hm hi h4
      obtain ⟨h5, h6⟩ := (hmem e).1 hm
      refine Or.inl ⟨e, h5, h6, ?_, hJ.symm h4⟩
      rintro ⟨-, e', h7⟩
      exact Sum.inr_ne_inl (hi.symm.trans h7)
    · rw [h] at hm h4 hne
      have hf' := (hmem' f').1 hm
      refine Or.inr ⟨f', hf', fun h7 => hne (congrArg _ h7), ?_⟩
      have h8 : J (col (Sum.inr (f, O₁))) (col (Θ₁ (Sum.inr (f', O₁)))) := h4
      rw [(hinr (f', O₁) hf').2] at h8
      exact h8
  · have h1 := b9 _ ((hdom p).2 hp)
    have h2 := (hval p hp).symm.trans (b8 (Sum.inl p))
    rcases h3 : repAll (𝔓.plus F) 𝔇.plus r 𝒵.plus K (Sum.inl p) with p' | x
    · rw [h3] at h1 h2
      exact ⟨p', (inl_mem_dom_plus hF).1 h1, rfl, Sum.inl_injective h2⟩
    · rw [h3] at h2
      exact absurd h2 Sum.inl_ne_inr

end Final

end Plus

end SFT
