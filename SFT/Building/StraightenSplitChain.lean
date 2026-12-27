import SFT.Building.StraightenSplitDrop

/-!
# Decomposition of glued surfaces, 3: all trivial cylinders are removed

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7
(trivial cylinders, floors).

* `CylFamily`: finitely many spheres with two ends in `S`. `EndPairs.dropAll`: the pairs after the removal of the spheres in a list.
* `EndChain`: `e` is joined with `e'` by a chain of cylinders, and `c` is the product of the constants of the chain, divided by the squares of the factors `s`.
* `IsLevel`: the ends have levels, and `σ` joins an upper end with a lower end of a higher level; so no chain of cylinders is closed.
* **`CylHyp.exists_dropAll`**: the surface is glued from `S` without the cylinders, at the ends joined by chains, with the products of the constants; the new map is the old one at the points of the
  first domain, and it has every local property of the old one (holomorphic, smooth) which is preserved by the coordinates of the cylinders.
* `EndPairs.contDiffAt_dropAll`: the new constants are smooth functions of the parameters, also where constants are `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace SFT

variable {S T E ι : Type}

/-- **A family of spheres with two ends** and their parametrizations. -/
structure CylFamily (S E ι : Type) where
  C : ι → Set S
  e₁ : ι → E
  e₂ : ι → E
  g₁ : ι → ℂ → S
  g₂ : ι → ℂ → S
  s : ι → ℂ

/-- The pairs after the removal of the cylinders in the list. -/
def EndPairs.dropAll (𝔓 : EndPairs E) (𝒵 : CylFamily S E ι) : List ι → EndPairs E
  | [] => 𝔓
  | i :: l => (𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)).dropAll 𝒵 l

/-- **Chains of cylinders**: `e` is joined with `e'` through the cylinders of the list, `c` is the product of the constants, divided by the squares of the factors `s`. -/
inductive EndChain (𝔓 : EndPairs E) (𝒵 : CylFamily S E ι) : E → E → ℂ → List ι → Prop
  | base (e : E) (he : e ∈ 𝔓.A) : EndChain 𝔓 𝒵 e (𝔓.σ e) (𝔓.c e) []
  | up {e : E} {c : ℂ} {l : List ι} (i : ι) (h : EndChain 𝔓 𝒵 e (𝒵.e₁ i) c l) : EndChain 𝔓 𝒵 e (𝔓.σ (𝒵.e₂ i)) (c * 𝔓.c (𝒵.e₂ i) / 𝒵.s i ^ 2) (i :: l)
  | down {e : E} {c : ℂ} {l : List ι} (i : ι) (h : EndChain 𝔓 𝒵 e (𝒵.e₂ i) c l) : EndChain 𝔓 𝒵 e (𝔓.σ (𝒵.e₁ i)) (c * 𝔓.c (𝒵.e₁ i) / 𝒵.s i ^ 2) (i :: l)

/-- **Levels**: every pair consists of an upper end and a lower end, and the level of the upper end is the smaller one. -/
structure IsLevel (𝔓 : EndPairs E) (up : E → Prop) (ℓ : E → ℤ) : Prop where
  up_σ : ∀ e ∈ 𝔓.A, (up (𝔓.σ e) ↔ ¬ up e)
  lt : ∀ e ∈ 𝔓.A, up e → ℓ e < ℓ (𝔓.σ e)

/-- The discs are open, the smaller closed discs are closed, the coordinates are continuous. -/
structure EndDiscs.IsTop [TopologicalSpace S] (𝔇 : EndDiscs S E) (A : Set E) : Prop where
  isOpen : ∀ e ∈ A, IsOpen (𝔇.D e)
  isClosed : ∀ e ∈ A, ∀ ρ < 1, IsClosed {p | p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ ≤ ρ}
  cont : ∀ e ∈ A, ContinuousOn (𝔇.h e) (𝔇.D e)

/-- **The cylinders of the list `K` are components of `U`** with disjoint discs and different ends. -/
structure CylHyp (U : Set S) (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (𝒵 : CylFamily S E ι) (up : E → Prop) (ℓ : E → ℤ) (K : List ι) : Prop where
  level : IsLevel 𝔓 up ℓ
  nodup : K.Nodup
  cyl : ∀ i ∈ K, 𝔇.IsCyl (𝒵.C i) (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i)
  mem₁ : ∀ i ∈ K, 𝒵.e₁ i ∈ 𝔓.A
  mem₂ : ∀ i ∈ K, 𝒵.e₂ i ∈ 𝔓.A
  not_up₁ : ∀ i ∈ K, ¬ up (𝒵.e₁ i)
  up₂ : ∀ i ∈ K, up (𝒵.e₂ i)
  le : ∀ i ∈ K, ℓ (𝒵.e₁ i) ≤ ℓ (𝒵.e₂ i)
  sub : ∀ i ∈ K, 𝒵.C i ⊆ U
  disj : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (𝒵.C i) (𝒵.C j)
  off : ∀ i ∈ K, ∀ e ∈ 𝔓.A, e ≠ 𝒵.e₁ i → e ≠ 𝒵.e₂ i → Disjoint (𝔇.D e) (𝒵.C i)

section Pairs

variable {𝔓 : EndPairs E} {𝒵 : CylFamily S E ι}

/-- **The new constants are smooth functions of the parameters.** -/
theorem EndPairs.contDiffAt_dropAll {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {w₀ : W} (K : List ι) : ∀ {A : Set E} {σ : E → E} {c : W → E → ℂ}, (∀ e, ContDiffAt ℝ ∞ (fun w => c w e) w₀) →
    ∀ e, ContDiffAt ℝ ∞ (fun w => ((⟨A, σ, c w⟩ : EndPairs E).dropAll 𝒵 K).c e) w₀ := by
  classical
  induction K with
  | nil => exact fun h e => h e
  | cons i K ih =>
    intro A σ c h e
    refine ih (A := A \ {𝒵.e₁ i, 𝒵.e₂ i}) (σ := ((⟨A, σ, fun _ => 0⟩ : EndPairs E).drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)).σ) (c := fun w => ((⟨A, σ, c w⟩ : EndPairs E).drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)).c) (fun e => ?_) e
    by_cases h1 : e = σ (𝒵.e₁ i) ∨ e = σ (𝒵.e₂ i)
    · have : (fun w => ((⟨A, σ, c w⟩ : EndPairs E).drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)).c e) = fun w => c w (𝒵.e₁ i) * c w (𝒵.e₂ i) * (𝒵.s i ^ 2)⁻¹ := funext fun w => (if_pos h1).trans (div_eq_mul_inv _ _)
      rw [this]
      exact ((h _).mul (h _)).mul contDiffAt_const
    · have : (fun w => ((⟨A, σ, c w⟩ : EndPairs E).drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)).c e) = fun w => c w e := funext fun w => if_neg h1
      rw [this]
      exact h e

/-- The ends which remain. -/
theorem EndPairs.mem_dropAll (K : List ι) : ∀ {𝔓 : EndPairs E} {e : E}, e ∈ (𝔓.dropAll 𝒵 K).A ↔ e ∈ 𝔓.A ∧ ∀ i ∈ K, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i := by
  induction K with
  | nil => exact fun {𝔓 e} => ⟨fun h => ⟨h, fun i hi => absurd hi List.not_mem_nil⟩, fun h => h.1⟩
  | cons i K ih =>
    intro 𝔓 e
    refine (ih (𝔓 := 𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i))).trans ?_
    rw [List.forall_mem_cons, ← and_assoc]
    refine and_congr_left fun _ => ?_
    change e ∈ 𝔓.A \ {𝒵.e₁ i, 𝒵.e₂ i} ↔ _
    rw [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]

/-- A chain after the removal of one cylinder is a chain before it. -/
theorem EndChain.of_drop {r : ℝ} (hP : 𝔓.IsPairing r) {j : ι} (hj₁ : 𝒵.e₁ j ∈ 𝔓.A) (hj₂ : 𝒵.e₂ j ∈ 𝔓.A) {e e' : E} {c : ℂ} {l : List ι}
    (h : EndChain (𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)) 𝒵 e e' c l) : ∃ l', EndChain 𝔓 𝒵 e e' c l' := by
  classical
  -- one step
  have key : ∀ {e : E} {x : E} {k : ℂ}, (∃ l, EndChain 𝔓 𝒵 e (𝔓.σ x) (k * 𝔓.c x) l) →
      ∃ l, EndChain 𝔓 𝒵 e ((𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)).σ x) (k * (𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)).c x) l := by
    rintro e x k ⟨l, h⟩
    by_cases h1 : x = 𝔓.σ (𝒵.e₁ j)
    · subst h1
      rw [hP.invol _ hj₁, hP.c_σ _ hj₁] at h
      have e1 : (𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)).σ (𝔓.σ (𝒵.e₁ j)) = 𝔓.σ (𝒵.e₂ j) := if_pos rfl
      have e2 : (𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)).c (𝔓.σ (𝒵.e₁ j)) = 𝔓.c (𝒵.e₁ j) * 𝔓.c (𝒵.e₂ j) / 𝒵.s j ^ 2 := if_pos (Or.inl rfl)
      rw [e1, e2, ← mul_div_assoc, ← mul_assoc]
      exact ⟨_, h.up j⟩
    by_cases h2 : x = 𝔓.σ (𝒵.e₂ j)
    · have e1 : (𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)).σ x = 𝔓.σ (𝒵.e₁ j) := (if_neg h1).trans (if_pos h2)
      have e2 : (𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)).c x = 𝔓.c (𝒵.e₁ j) * 𝔓.c (𝒵.e₂ j) / 𝒵.s j ^ 2 := if_pos (Or.inr h2)
      rw [e1, e2, mul_comm (𝔓.c (𝒵.e₁ j)), ← mul_div_assoc, ← mul_assoc]
      rw [h2, hP.invol _ hj₂, hP.c_σ _ hj₂] at h
      exact ⟨_, h.down j⟩
    · have e1 : (𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)).σ x = 𝔓.σ x := (if_neg h1).trans (if_neg h2)
      have e2 : (𝔓.drop (𝒵.e₁ j) (𝒵.e₂ j) (𝒵.s j)).c x = 𝔓.c x := if_neg fun h => h.elim h1 h2
      rw [e1, e2]
      exact ⟨l, h⟩
  induction h with
  | base he =>
    have := key (e := e) (x := e) (k := 1) ⟨[], by rw [one_mul]; exact .base e he.1⟩
    rwa [one_mul] at this
  | @up c l i _ ih =>
    obtain ⟨l', h'⟩ := ih
    have := key (x := 𝒵.e₂ i) (k := c / 𝒵.s i ^ 2) ⟨_, by have := h'.up i; rwa [mul_div_right_comm] at this⟩
    rwa [← mul_div_right_comm] at this
  | @down c l i _ ih =>
    obtain ⟨l', h'⟩ := ih
    have := key (x := 𝒵.e₁ i) (k := c / 𝒵.s i ^ 2) ⟨_, by have := h'.down i; rwa [mul_div_right_comm] at this⟩
    rwa [← mul_div_right_comm] at this

end Pairs

namespace CylHyp

variable {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {𝒵 : CylFamily S E ι} {up : E → Prop} {ℓ : E → ℤ} {K : List ι} {r : ℝ} {Θ : S → T} {R : Set T} {i : ι}

theorem dropHyp (H : CylHyp U 𝔇 𝔓 𝒵 up ℓ (i :: K)) (h : IsEndGluing r U 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) :
    DropHyp r U 𝔇 𝔓 Θ R (𝒵.C i) (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) := by
  have hi : i ∈ i :: K := List.mem_cons_self
  refine ⟨h, hr, hr1, H.cyl i hi, H.mem₁ i hi, H.mem₂ i hi, fun h => H.not_up₁ i hi (h ▸ H.up₂ i hi), fun h' => ?_, H.sub i hi, H.off i hi⟩
  have h1 := H.level.lt _ (H.mem₂ i hi) (H.up₂ i hi)
  rw [← h', h.pairs.invol _ (H.mem₁ i hi), h'] at h1
  exact absurd (H.le i hi) (not_le.2 h1)

/-- One cylinder is removed; the hypotheses hold for the others. -/
theorem tail (H : CylHyp U 𝔇 𝔓 𝒵 up ℓ (i :: K)) (h : IsEndGluing r U 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) : CylHyp (U \ 𝒵.C i) 𝔇 (𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)) 𝒵 up ℓ K := by
  have D := H.dropHyp h hr hr1
  have hi : i ∈ i :: K := List.mem_cons_self
  have hK : ∀ j ∈ K, j ∈ i :: K := fun j hj => List.mem_cons_of_mem _ hj
  have hij : ∀ j ∈ K, i ≠ j := fun j hj h => (List.nodup_cons.1 H.nodup).1 (h ▸ hj)
  have hne : ∀ j ∈ K, ∀ p, p ∈ 𝒵.C j → p ∉ 𝒵.C i := fun j hj p hp hp' => disjoint_left.1 (H.disj i hi j (hK j hj) (hij j hj)) hp' hp
  have hz : ∀ j ∈ K, ∀ e, (∃ p, p ∈ 𝔇.D e) → 𝔇.D e ⊆ 𝒵.C j → e ∉ ({𝒵.e₁ i, 𝒵.e₂ i} : Set E) := by
    rintro j hj e ⟨p, hp⟩ hs (h | h)
    · exact hne j hj p (hs hp) ((H.cyl i hi).sub₁ (h ▸ hp))
    · exact hne j hj p (hs hp) ((H.cyl i hi).sub₂ ((show e = 𝒵.e₂ i from h) ▸ hp))
  have hex : ∀ e ∈ 𝔓.A, ∃ p, p ∈ 𝔇.D e := fun e he => by
    obtain ⟨p, hp, -⟩ := h.discs.onto e he 0 (by rw [norm_zero]; exact one_pos)
    exact ⟨p, hp⟩
  have u1 : up (𝔓.σ (𝒵.e₁ i)) := (H.level.up_σ _ (H.mem₁ i hi)).2 (H.not_up₁ i hi)
  have u2 : ¬ up (𝔓.σ (𝒵.e₂ i)) := fun h => (H.level.up_σ _ (H.mem₂ i hi)).1 h (H.up₂ i hi)
  refine ⟨⟨fun e he => ?_, fun e he hu => ?_⟩, (List.nodup_cons.1 H.nodup).2, fun j hj => H.cyl j (hK j hj), fun j hj => ⟨H.mem₁ j (hK j hj), hz j hj _ (hex _ (H.mem₁ j (hK j hj))) (H.cyl j (hK j hj)).sub₁⟩,
    fun j hj => ⟨H.mem₂ j (hK j hj), hz j hj _ (hex _ (H.mem₂ j (hK j hj))) (H.cyl j (hK j hj)).sub₂⟩, fun j hj => H.not_up₁ j (hK j hj), fun j hj => H.up₂ j (hK j hj), fun j hj => H.le j (hK j hj),
    fun j hj p hp => ⟨H.sub j (hK j hj) hp, hne j hj p hp⟩, fun j hj j' hj' => H.disj j (hK j hj) j' (hK j' hj'), fun j hj e he => H.off j (hK j hj) e he.1⟩
  · by_cases h1 : e = 𝔓.σ (𝒵.e₁ i)
    · subst h1; rw [D.σ_a]; exact ⟨fun h => absurd h u2, fun h => absurd u1 h⟩
    by_cases h2 : e = 𝔓.σ (𝒵.e₂ i)
    · subst h2; rw [D.σ_b]; exact ⟨fun _ => u2, fun _ => u1⟩
    rw [DropHyp.σ_of_ne h1 h2]; exact H.level.up_σ e he.1
  · by_cases h1 : e = 𝔓.σ (𝒵.e₁ i)
    · subst h1
      rw [D.σ_a]
      have h3 := H.level.lt _ (h.pairs.mem _ (H.mem₁ i hi)) u1
      rw [h.pairs.invol _ (H.mem₁ i hi)] at h3
      exact h3.trans_le (H.le i hi) |>.trans (H.level.lt _ (H.mem₂ i hi) (H.up₂ i hi))
    by_cases h2 : e = 𝔓.σ (𝒵.e₂ i)
    · subst h2; exact absurd hu u2
    rw [DropHyp.σ_of_ne h1 h2]; exact H.level.lt e he.1 hu

end CylHyp

/-! ## The local properties -/

section Local

variable [TopologicalSpace S] [Finite E] {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T}

/-- The domain of a gluing is open. -/
theorem IsEndGluing.isOpen_dom (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) (hU : IsOpen U) (ht : 𝔇.IsTop 𝔓.A) : IsOpen (𝔓.dom 𝔇 r U) := by
  have e : 𝔓.dom 𝔇 r U = U ∩ ⋂ e : 𝔓.A, {p | 𝔓.c e ≠ 0 → ¬ (p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ ≤ ‖𝔓.c e‖ / r)} := by
    ext p
    simp only [EndPairs.dom, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall, not_and, not_le, div_lt_iff₀' hr]
  rw [e]
  refine hU.inter (isOpen_iInter_of_finite fun e => ?_)
  by_cases hc : 𝔓.c e = 0
  · simp [hc]
  · have h1 : ‖𝔓.c e‖ / r < 1 := by
      rw [div_lt_one hr]
      have := H.pairs.c_lt e e.2
      nlinarith
    have h2 := (ht.isClosed e e.2 _ h1).isOpen_compl
    rw [show {p | 𝔓.c e ≠ 0 → ¬ (p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ ≤ ‖𝔓.c e‖ / r)} = {p | p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ ≤ ‖𝔓.c e‖ / r}ᶜ from ext fun p => ⟨fun h => h hc, fun h _ => h⟩]
    exact h2

variable {C : Set S} {e₁ e₂ : E} {g₁ g₂ : ℂ → S} {s : ℂ}

/-- **A local property of `Θ` holds for the new map**, if it is preserved by the coordinate changes `p ↦ g(λ h_e(p))`. -/
theorem DropHyp.local (H : DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s) (hU : IsOpen U) (hC : IsClosed C) (ht : 𝔇.IsTop 𝔓.A) (P : (S → T) → S → Prop)
    (hcongr : ∀ Θ Θ' : S → T, ∀ p, Θ' =ᶠ[𝓝 p] Θ → P Θ p → P Θ' p)
    (h₁ : ∀ Θ : S → T, ∀ e ∈ 𝔓.A, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (g₁ (a * 𝔇.h e p)) → P (fun q => Θ (g₁ (a * 𝔇.h e q))) p)
    (h₂ : ∀ Θ : S → T, ∀ e ∈ 𝔓.A, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (g₂ (a * 𝔇.h e p)) → P (fun q => Θ (g₂ (a * 𝔇.h e q))) p)
    (hP : ∀ p ∈ 𝔓.dom 𝔇 r U, P Θ p) : ∀ p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C), P (fun p => Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p)) p := by
  -- the points near `σ e₁`
  have key : ∀ {e₁ e₂ : E} {g₁ g₂ : ℂ → S}, DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s →
      (∀ Θ : S → T, ∀ e ∈ 𝔓.A, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (g₂ (a * 𝔇.h e p)) → P (fun q => Θ (g₂ (a * 𝔇.h e q))) p) →
      ∀ p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C), 𝔓.IsDeep 𝔇 r e₁ p → P (fun p => Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p)) p := by
    intro e₁ e₂ g₁ g₂ H h₂ p hp h
    have ha := H.glue.pairs.mem _ H.mem₁
    have hlt := H.deep_lt h
    have ho := H.isEndGluing.isOpen_dom H.r_pos H.r_le (hU.sdiff hC) ⟨fun e he => ht.isOpen e he.1, fun e he => ht.isClosed e he.1, fun e he => ht.cont e he.1⟩
    have hD := (ht.isOpen _ ha).mem_nhds h.1
    have hc := (ht.cont _ ha).continuousAt hD
    have e1 : ∀ q, s / 𝔓.c e₁ * 𝔇.h (𝔓.σ e₁) q = s * 𝔇.h (𝔓.σ e₁) q / 𝔓.c e₁ := fun q => by ring
    refine hcongr (fun q => Θ (g₂ (s / 𝔓.c e₁ * 𝔇.h (𝔓.σ e₁) q))) _ p ?_ (h₂ Θ _ ha _ p h.1 hlt ?_)
    · filter_upwards [ho.mem_nhds hp, hD, hc.norm.eventually (gt_mem_nhds hlt)] with q h1 h2 h3
      rw [e1]
      exact H.drop_through h1 h2 h.2.1 h3
    · rw [e1]
      exact hP _ (H.through_mem hp h.1 h.2.1 hlt)
  intro p hp
  by_cases h1 : 𝔓.IsDeep 𝔇 r e₁ p
  · exact key H h₂ p hp h1
  by_cases h2 : 𝔓.IsDeep 𝔇 r e₂ p
  · have := key H.symm h₁ p (by rwa [H.drop_symm]) h2
    simpa only [H.rep_symm] using this
  -- the other points
  have hop : ∀ e ∈ 𝔓.A, ¬ 𝔓.IsDeep 𝔇 r e p → ∀ᶠ q in 𝓝 p, ¬ 𝔓.IsDeep 𝔇 r e q := fun e he h => by
    by_cases hc : 𝔓.c e = 0
    · exact Eventually.of_forall fun q hq => hq.2.1 hc
    have hr := H.r_pos
    have h3 : ‖𝔓.c e‖ / r < 1 := by
      rw [div_lt_one hr]
      have := H.glue.pairs.c_lt e he
      have := H.r_le
      nlinarith
    have h4 := (ht.isClosed _ (H.glue.pairs.mem e he) _ h3).isOpen_compl
    have h5 : ∀ q, q ∈ {p | p ∈ 𝔇.D (𝔓.σ e) ∧ ‖𝔇.h (𝔓.σ e) p‖ ≤ ‖𝔓.c e‖ / r}ᶜ ↔ ¬ 𝔓.IsDeep 𝔇 r e q := fun q => by
      simp only [EndPairs.IsDeep, mem_compl_iff, mem_ofPred_eq, le_div_iff₀' hr, ne_eq, hc, not_false_eq_true, true_and]
    filter_upwards [h4.mem_nhds ((h5 p).2 h)] with q hq using (h5 q).1 hq
  refine hcongr Θ _ p ?_ (hP p (H.mem_of_not hp h1 h2))
  filter_upwards [hop _ H.mem₁ h1, hop _ H.mem₂ h2] with q h3 h4
  rw [DropHyp.rep_not h3 h4]

end Local

/-- **All cylinders of the list are removed.** -/
theorem CylHyp.exists_dropAll [TopologicalSpace S] [Finite E] {𝔇 : EndDiscs S E} {𝒵 : CylFamily S E ι} {up : E → Prop} {ℓ : E → ℤ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (P : (S → T) → S → Prop) (hcongr : ∀ Θ Θ' : S → T, ∀ p, Θ' =ᶠ[𝓝 p] Θ → P Θ p → P Θ' p) (K : List ι) : ∀ {U : Set S} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T},
    IsEndGluing r U 𝔇 𝔓 Θ R → CylHyp U 𝔇 𝔓 𝒵 up ℓ K → IsOpen U → (∀ i ∈ K, IsClosed (𝒵.C i)) → 𝔇.IsTop 𝔓.A →
    (∀ i ∈ K, ∀ Θ : S → T, ∀ e ∈ 𝔓.A, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (𝒵.g₁ i (a * 𝔇.h e p)) → P (fun q => Θ (𝒵.g₁ i (a * 𝔇.h e q))) p) →
    (∀ i ∈ K, ∀ Θ : S → T, ∀ e ∈ 𝔓.A, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (𝒵.g₂ i (a * 𝔇.h e p)) → P (fun q => Θ (𝒵.g₂ i (a * 𝔇.h e q))) p) →
    (∀ p ∈ 𝔓.dom 𝔇 r U, P Θ p) →
    ∃ (Θ' : S → T) (R' : Set T), IsEndGluing r (U \ ⋃ i ∈ K, 𝒵.C i) 𝔇 (𝔓.dropAll 𝒵 K) Θ' R' ∧
      (∀ e ∈ (𝔓.dropAll 𝒵 K).A, ∃ l, EndChain 𝔓 𝒵 e ((𝔓.dropAll 𝒵 K).σ e) ((𝔓.dropAll 𝒵 K).c e) l) ∧
      R' ⊆ R ∧ ((∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0) → R' = R) ∧
      (∀ p ∈ 𝔓.dom 𝔇 r U, p ∉ ⋃ i ∈ K, 𝒵.C i → p ∈ (𝔓.dropAll 𝒵 K).dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i) ∧ Θ' p = Θ p) ∧
      ∀ p ∈ (𝔓.dropAll 𝒵 K).dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i), P Θ' p := by
  induction K with
  | nil =>
    intro U 𝔓 Θ R H _ _ _ _ _ _ hP
    have e : U \ ⋃ i ∈ ([] : List ι), 𝒵.C i = U := by simp
    rw [e]
    exact ⟨Θ, R, H, fun e he => ⟨[], .base e he⟩, subset_rfl, fun _ => rfl, fun p hp _ => ⟨hp, rfl⟩, hP⟩
  | cons i K ih =>
    intro U 𝔓 Θ R H hK hU hC ht h₁ h₂ hP
    have D := hK.dropHyp H hr hr1
    have hi : i ∈ i :: K := List.mem_cons_self
    have hKi : ∀ j ∈ K, j ∈ i :: K := fun j hj => List.mem_cons_of_mem _ hj
    have hsub : (𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)).A ⊆ 𝔓.A := fun e he => he.1
    obtain ⟨Θ', R', a1, a2, a3, a4, a5, a6⟩ := ih D.isEndGluing (hK.tail H hr hr1) (hU.sdiff (hC i hi)) (fun j hj => hC j (hKi j hj))
      ⟨fun e he => ht.isOpen e he.1, fun e he => ht.isClosed e he.1, fun e he => ht.cont e he.1⟩ (fun j hj Θ e he => h₁ j (hKi j hj) Θ e he.1) (fun j hj Θ e he => h₂ j (hKi j hj) Θ e he.1)
      (D.local hU (hC i hi) ht P hcongr (h₁ i hi) (h₂ i hi) hP)
    have eU : U \ ⋃ j ∈ i :: K, 𝒵.C j = (U \ 𝒵.C i) \ ⋃ j ∈ K, 𝒵.C j := by
      ext p; simp only [List.mem_cons, iUnion_iUnion_eq_or_left, Set.mem_sdiff, mem_union, not_or, and_assoc]
    have hun : ∀ p, p ∉ ⋃ j ∈ i :: K, 𝒵.C j → p ∉ 𝒵.C i ∧ p ∉ ⋃ j ∈ K, 𝒵.C j := fun p hp => by
      simpa only [List.mem_cons, iUnion_iUnion_eq_or_left, mem_union, not_or] using hp
    rw [eU]
    refine ⟨Θ', R', a1, fun e he => ?_, fun t h => (a3 h).1, fun h => ?_, fun p hp hpC => ?_, a6⟩
    · obtain ⟨l, h⟩ := a2 e he
      exact h.of_drop H.pairs (hK.mem₁ i hi) (hK.mem₂ i hi)
    · have hs := D.s_ne
      rw [a4 fun e he => ?_]
      · ext t
        exact ⟨fun h => h.1, fun ht => ⟨ht, fun h0 => absurd h0 (h _ (hK.mem₁ i hi))⟩⟩
      · by_cases h1 : e = 𝔓.σ (𝒵.e₁ i)
        · subst h1; rw [D.c_a]; exact div_ne_zero (mul_ne_zero (h _ (hK.mem₁ i hi)) (h _ (hK.mem₂ i hi))) (pow_ne_zero 2 hs)
        by_cases h2 : e = 𝔓.σ (𝒵.e₂ i)
        · subst h2; rw [D.c_b]; exact div_ne_zero (mul_ne_zero (h _ (hK.mem₁ i hi)) (h _ (hK.mem₂ i hi))) (pow_ne_zero 2 hs)
        rw [DropHyp.c_of_ne h1 h2]; exact h e he.1
    · obtain ⟨b1, b2⟩ := hun p hpC
      obtain ⟨b3, b4⟩ := a5 p (D.mem_drop hp b1).1 b2
      exact ⟨b3, b4.trans (D.drop_eq hp b1)⟩

end SFT
