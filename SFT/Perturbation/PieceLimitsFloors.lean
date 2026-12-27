import SFT.Perturbation.PieceLimitsChain

/-!
# The floors of a building without its trivial floors, after gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.4 and 8.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7.

`B` has the interfaces `0, …, n - 1` with the gluing parameters `r`, and `f 0 < f 1 < … < f t` are the floors of a range `l, …, h` which are kept. The interfaces between two of these floors which follow each other are glued, if a floor between them, or one of the two floors below and above an interface, is not kept.
The parameters `r'` of the building of the kept floors are given by `φ(r'_m) = ∑ φ(r_j)`, the sum over the interfaces between `f m` and `f (m + 1)`.

* `KeptFloors`, `exists_keptFloors`: the kept floors in order.
* `chainPar`: the parameters `r'`; they tend to `0` with `r`.
* **`KeptFloors.floorIndex_eq`**: the floor of the glued building which contains `f m` is the floor of the other glued building which contains `m`.
* **`KeptFloors.gluedShift_eq`**: the heights of the floors in the glued buildings differ by numbers which depend on the glued floor only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Orbit
open GWMemoir.Neck

noncomputable section

namespace SFT

open NodedSurface BuildingData

/-- **The kept floors** `f 0 < … < f t` between `l` and `h`. -/
structure KeptFloors (K : ℕ → Prop) (l h t : ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ m < t, f m < f (m + 1)
  mem : ∀ m ≤ t, K (f m)
  ge : l ≤ f 0
  le : f t ≤ h
  low : ∀ i, l ≤ i → i < f 0 → ¬ K i
  between : ∀ m < t, ∀ i, f m < i → i < f (m + 1) → ¬ K i
  high : ∀ i, f t < i → i ≤ h → ¬ K i

/-- **The interfaces** which separate `l, …, h` from the other floors are not glued; those next to a floor between `l` and `h` which is not kept are glued. -/
structure GluedNextTo {n : ℕ} (K : ℕ → Prop) (l h : ℕ) (r : Fin n → ℝ) : Prop where
  cut : ∀ m : Fin n, (m : ℕ) + 1 = l ∨ (m : ℕ) = h → r m = 0
  glued : ∀ m : Fin n, l ≤ m → (m : ℕ) < h → (¬ K m ∨ ¬ K (m + 1)) → r m ≠ 0

section Par

variable {n : ℕ}

/-- **The parameter of the interfaces between the floors `i` and `j`.** -/
def chainPar (r : Fin n → ℝ) (i j : ℕ) : ℝ :=
  open Classical in if h : ∃ ρ, IsChainPar (fun m : {m : Fin n // i ≤ m ∧ (m : ℕ) < j} => r m) ρ then h.choose else 0

theorem isChainPar_chainPar {r : Fin n → ℝ} (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1) (i j : ℕ) : IsChainPar (fun m : {m : Fin n // i ≤ m ∧ (m : ℕ) < j} => r m) (chainPar r i j) := by
  have h : ∃ ρ, IsChainPar (fun m : {m : Fin n // i ≤ m ∧ (m : ℕ) < j} => r m) ρ := exists_isChainPar (fun _ => h0 _) fun _ => h1 _
  rw [chainPar, dif_pos h]; exact h.choose_spec

theorem chainPar_nonneg {r : Fin n → ℝ} (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1) (i j : ℕ) : 0 ≤ chainPar r i j := (isChainPar_chainPar h0 h1 i j).nonneg

theorem chainPar_eq_zero_iff {r : Fin n → ℝ} (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1) (i j : ℕ) : chainPar r i j = 0 ↔ ∃ m : Fin n, i ≤ m ∧ (m : ℕ) < j ∧ r m = 0 :=
  (isChainPar_chainPar h0 h1 i j).eq_zero_iff.trans ⟨fun ⟨m, hm⟩ => ⟨m.1, m.2.1, m.2.2, hm⟩, fun ⟨m, h2, h3, h4⟩ => ⟨⟨m, h2, h3⟩, h4⟩⟩

theorem expProfile_chainPar {r : Fin n → ℝ} (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1) {i j : ℕ} (h : chainPar r i j ≠ 0) : expProfile (chainPar r i j) = profSum r i j := by
  have H := isChainPar_chainPar h0 h1 i j
  rw [H.profile (H.nonneg.lt_of_ne h.symm), profSum]
  exact (Finset.sum_subtype _ (fun m => by simp) fun m => expProfile (r m)).symm

/-- The parameter tends to `0` with `r`, if there is an interface between the two floors. -/
theorem tendsto_chainPar {ι : Type*} {𝒰 : Filter ι} {r : ι → Fin n → ℝ} (h0 : ∀ᶠ x in 𝒰, ∀ m, 0 ≤ r x m) (hr : Tendsto r 𝒰 (𝓝 0)) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : Tendsto (fun x => chainPar (r x) i j) 𝒰 (𝓝 0) := by
  have h2 : ∀ m, Tendsto (fun x => r x m) 𝒰 (𝓝 0) := fun m => ((continuous_apply m).tendsto _).comp hr
  have h1 : ∀ᶠ x in 𝒰, ∀ m, r x m < 1 := eventually_all.2 fun m => (h2 m).eventually (gt_mem_nhds one_pos)
  refine squeeze_zero' ?_ ?_ (h2 ⟨i, by omega⟩)
  · filter_upwards [h0, h1] with x a b using chainPar_nonneg a b i j
  · filter_upwards [h0, h1] with x a b
    exact (isChainPar_chainPar a b i j).le (fun _ => a _) (fun _ => b _) ⟨⟨i, by omega⟩, le_rfl, hij⟩

end Par

/-- The floors `i ≤ j` belong to one glued floor, if all interfaces between them are glued. -/
theorem floorIndex_eq_of_ne {n : ℕ} {r : Fin n → ℝ} {i j : ℕ} (hij : i ≤ j) (h : ∀ m : Fin n, i ≤ m → (m : ℕ) < j → r m ≠ 0) : floorIndex r j = floorIndex r i := by
  classical
  unfold floorIndex
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_left fun h0 => ⟨fun h1 => ?_, fun h1 => by omega⟩
  by_contra h2
  exact h m (by omega) h1 h0

namespace KeptFloors

variable {K : ℕ → Prop} {l h t : ℕ} {f : ℕ → ℕ} (F : KeptFloors K l h t f)
include F

theorem mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (F.lt j (by omega)).le

theorem le_of (m : ℕ) (hm : m ≤ t) : l ≤ f m ∧ f m ≤ h := ⟨F.ge.trans (F.mono (Nat.zero_le _) hm), (F.mono hm le_rfl).trans F.le⟩

variable {n : ℕ} {r : Fin n → ℝ} (G : GluedNextTo K l h r) (hn : h ≤ n) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1)
include G hn

/-- Between two kept floors either all interfaces are glued, or there is only one interface. -/
theorem step {m : ℕ} (hm : m < t) : (∀ i : Fin n, f m ≤ i → (i : ℕ) < f (m + 1) → r i ≠ 0) ∨ (f (m + 1) = f m + 1 ∧ ∃ hi : f m < n, r ⟨f m, hi⟩ = 0) := by
  have a1 := F.lt m hm
  have a2 := (F.le_of (m + 1) hm).2
  have a3 := (F.le_of m hm.le).1
  by_cases h2 : f (m + 1) = f m + 1
  · by_cases h3 : r ⟨f m, by omega⟩ = 0
    · exact Or.inr ⟨h2, by omega, h3⟩
    · refine Or.inl fun i h4 h5 => ?_
      rwa [show i = ⟨f m, by omega⟩ from Fin.ext (by simp only; omega)]
  · refine Or.inl fun i h4 h5 => G.glued i (by omega) (by omega) ?_
    rcases h4.eq_or_lt with h6 | h6
    · exact Or.inr (F.between m hm _ (by omega) (by omega))
    · exact Or.inl (F.between m hm _ h6 h5)

omit F G hn in
theorem chainPar_ne_iff (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1) {m : ℕ} : chainPar r (f m) (f (m + 1)) ≠ 0 ↔ ∀ i : Fin n, f m ≤ i → (i : ℕ) < f (m + 1) → r i ≠ 0 := by
  rw [Ne, chainPar_eq_zero_iff h0 h1]; push Not; exact Iff.rfl

include h0 h1

/-- **The glued floors correspond.** -/
theorem floorIndex_eq {m : ℕ} (hm : m ≤ t) : floorIndex r (f m) = floorIndex (fun i : Fin t => chainPar r (f i) (f (i + 1))) m + floorIndex r l := by
  induction m with
  | zero =>
    rw [floorIndex_zero, zero_add]
    refine floorIndex_eq_of_ne F.ge fun i h2 h3 => G.glued i h2 (h3.trans_le (F.le_of 0 (Nat.zero_le _)).2) (Or.inl (F.low i h2 h3))
  | succ m ih =>
    have ih := ih (by omega)
    have e1 : m + 1 = ((⟨m, hm⟩ : Fin t) : ℕ) + 1 := rfl
    rcases F.step G hn hm with h2 | ⟨h2, h3, h4⟩
    · rw [e1, floorIndex_succ_of_ne ((chainPar_ne_iff h0 h1).2 h2), floorIndex_eq_of_ne (F.lt m hm).le h2]; exact ih
    · have h5 : chainPar r (f m) (f (m + 1)) = 0 := (chainPar_eq_zero_iff h0 h1 _ _).2 ⟨⟨f m, h3⟩, le_rfl, F.lt m hm, h4⟩
      have h6 := floorIndex_succ_of_eq h4
      simp only at h6
      rw [h2, h6, ih, e1, floorIndex_succ_of_eq (m := (⟨m, hm⟩ : Fin t)) h5]
      simp only; omega

/-- **The heights differ by numbers which depend on the glued floor only.** -/
theorem gluedShift_eq {m m' : ℕ} (hm : m ≤ m') (hm' : m' ≤ t) (he : floorIndex (fun i : Fin t => chainPar r (f i) (f (i + 1))) m = floorIndex (fun i : Fin t => chainPar r (f i) (f (i + 1))) m') :
    gluedShift r ⟨f m', by have := (F.le_of m' hm').2; omega⟩ - gluedShift (fun i : Fin t => chainPar r (f i) (f (i + 1))) ⟨m', by omega⟩ =
      gluedShift r ⟨f m, by have := (F.le_of m (hm.trans hm')).2; omega⟩ - gluedShift (fun i : Fin t => chainPar r (f i) (f (i + 1))) ⟨m, by omega⟩ := by
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    set r' : Fin t → ℝ := fun i => chainPar r (f i) (f (i + 1)) with hr'
    have e1 : j + 1 = ((⟨j, hm'⟩ : Fin t) : ℕ) + 1 := rfl
    have h2 : floorIndex r' m ≤ floorIndex r' j := floorIndex_mono (r := r') hj
    have h3 : r' ⟨j, hm'⟩ ≠ 0 := fun h => by
      rw [e1, floorIndex_succ_of_eq h] at he
      simp only at he; omega
    have h4 : floorIndex r' m = floorIndex r' j := by rw [e1, floorIndex_succ_of_ne h3] at he; exact he
    have h5 := ih (by omega) h4
    have h6 := (chainPar_ne_iff h0 h1).1 h3
    have h7 := gluedShift_sub r ⟨f j, by have := (F.le_of j (by omega)).2; omega⟩ ⟨f (j + 1), by have := (F.le_of (j + 1) hm').2; omega⟩ (F.lt j hm').le h6
    have h8 := (gluedShift_succ (r := r') ⟨j, hm'⟩).2 h3
    have h9 : expProfile (r' ⟨j, hm'⟩) = profSum r (f j) (f (j + 1)) := expProfile_chainPar h0 h1 h3
    have e2 : (⟨j + 1, by omega⟩ : Fin (t + 1)) = (⟨j, hm'⟩ : Fin t).succ := rfl
    have e3 : (⟨j, by omega⟩ : Fin (t + 1)) = (⟨j, hm'⟩ : Fin t).castSucc := rfl
    rw [e3] at h5
    rw [e2, h8, h9, ← h5]
    simp only at h7
    linarith

end KeptFloors

/-! ## The kept floors of a range -/

section Exists

open GWMemoir GWMemoir.General
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {X Z : NodedSurface}
  {B : BuildingData H X} {W : Set X.S} {l h : ℕ} {C : BuildingData H Z} {ε : Z.S → X.S}

/-- **The kept floors in order**; the floor `m` of `C` lies on the floor `f m` of `B`. -/
theorem exists_keptFloors (hW : B.IsRange W l h) (D : IsDrop B W h C ε) : ∃ f : ℕ → ℕ, KeptFloors (B.Kept W) l h C.top f ∧ ∀ y, B.floor (ε y) = f (C.floor y) := by
  classical
  have hr : ∀ i, B.rank W i = Nat.count (B.Kept W) i := fun i => by rw [Nat.count_eq_card_filter_range, rank]
  have htop : C.top + 1 = Nat.count (B.Kept W) (h + 1) := D.top.trans (hr _)
  have hle : ∀ i, B.Kept W i → l ≤ i ∧ i ≤ h := fun i ⟨x, hxW, hx, _⟩ => ⟨hx ▸ hW.floor_ge x hxW, hx ▸ hW.floor_le x hxW⟩
  let f := Nat.nth (B.Kept W)
  have hlt : ∀ m ≤ C.top, m < Nat.count (B.Kept W) (h + 1) := fun m hm => by omega
  have hmem : ∀ m ≤ C.top, B.Kept W (f m) := fun m hm => Nat.nth_mem m fun hf => (hlt m hm).trans_le (Nat.count_le_card hf _)
  have hcount : ∀ m ≤ C.top, Nat.count (B.Kept W) (f m) = m := fun m hm => Nat.count_nth fun hf => (hlt m hm).trans_le (Nat.count_le_card hf _)
  have hsucc : ∀ i, B.Kept W i → Nat.count (B.Kept W) (i + 1) = Nat.count (B.Kept W) i + 1 := fun i hi => by rw [Nat.count_succ, if_pos hi]
  have key : ∀ i, B.Kept W i → f (Nat.count (B.Kept W) i) = i := fun i hi => Nat.nth_count hi
  have mono := Nat.count_monotone (B.Kept W)
  refine ⟨f, ⟨fun m hm => ?_, hmem, (hle _ (hmem 0 (Nat.zero_le _))).1, (hle _ (hmem _ le_rfl)).2, fun i h1 h2 hk => ?_, fun m hm i h1 h2 hk => ?_, fun i h1 h2 hk => ?_⟩, fun y => ?_⟩
  · by_contra h2
    have := mono (not_lt.1 h2)
    rw [hcount _ hm.le, hcount _ hm] at this; omega
  · have h3 := mono (Nat.succ_le_of_lt h2)
    rw [Nat.succ_eq_add_one, hsucc i hk, hcount 0 (Nat.zero_le _)] at h3; omega
  · have h3 := mono (Nat.succ_le_of_lt h2)
    have h4 := mono (Nat.succ_le_of_lt h1)
    rw [Nat.succ_eq_add_one, hsucc _ hk, hcount _ hm] at h3
    rw [Nat.succ_eq_add_one, hsucc _ (hmem _ hm.le), hcount _ hm.le] at h4; omega
  · have h3 := mono (Nat.succ_le_succ h2)
    have h4 := mono (Nat.succ_le_of_lt h1)
    rw [Nat.succ_eq_add_one, hsucc _ hk, Nat.succ_eq_add_one, ← htop] at h3
    rw [Nat.succ_eq_add_one, hsucc _ (hmem _ le_rfl), hcount _ le_rfl] at h4; omega
  · have h3 : B.Kept W (B.floor (ε y)) := (D.range.subset ⟨y, rfl⟩).2.2
    rw [D.floor, hr]; exact (key _ h3).symm

end Exists

end SFT
