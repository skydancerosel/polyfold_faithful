import SFT.Building.InterleaveScales

/-!
# The levels of the components of a limit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  Each of finitely many components `t` of the limit of a sequence of curves `F_n` lies on a floor `e t` of `F_n`, which does not depend on `n`, and has a sequence of shifts `σ_t(n)`.
The components are ordered first by the floor of `F_n` and then by the growth of the shifts.  The proofs are ours.

* `exists_strictMono_tendsto`: finitely many limits along an ultrafilter are limits along a common subsequence.
* **`IsLevelOrder e σ lev`**: components on one level lie on one floor of `F_n` and the differences of their shifts converge; a component on a higher level lies on a higher floor of `F_n`, or on the same floor and its shift tends to `∞` against the other one.
* **`exists_levelOrder`**: there are such levels `0, …, M`, all of them used, after passing to a subsequence.
* `IsLevelOrder.comp`, `IsLevelOrder.lev_lt_iff`, `IsLevelOrder.lev_eq_iff`: subsequences, and the levels are determined by the floors and the shifts.
* `isLevelOrder_example`: the shifts `0, 1, n` on one floor and `0` on the next floor have three levels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function

noncomputable section

namespace SFT.Compactness

/-! ## 1. A subsequence for finitely many limits -/

/-- A limit along an ultrafilter on `ℕ` which contains no finite set is a limit along a subsequence. -/
theorem exists_strictMono_tendsto_one {X : Type*} {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {l : Filter X} [l.IsCountablyGenerated] {g : ℕ → X} (h : Tendsto g 𝒰 l) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop l := by
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  have h1 : ∀ k, ∃ᶠ n in atTop, g n ∈ U k := fun k => ((h.eventually (hU.1.mem_of_mem trivial)).frequently).filter_mono h𝒰
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  exact ⟨φ, hφ, hU.tendsto h2⟩

/-- **Finitely many limits along an ultrafilter are limits along a common subsequence.** -/
theorem exists_strictMono_tendsto {K : Type*} [Finite K] {X : K → Type*} {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {l : ∀ k, Filter (X k)} [∀ k, (l k).IsCountablyGenerated] {g : ∀ k, ℕ → X k} (h : ∀ k, Tendsto (g k) 𝒰 (l k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, Tendsto (g k ∘ φ) atTop (l k) := by
  have : (Filter.pi l).IsCountablyGenerated := by
    have : Countable K := Finite.to_countable
    unfold Filter.pi
    infer_instance
  obtain ⟨φ, hφ, h1⟩ := exists_strictMono_tendsto_one (g := fun n k => g k n) h𝒰 (tendsto_pi.2 h)
  exact ⟨φ, hφ, tendsto_pi.1 h1⟩

/-! ## 2. The levels -/

variable {T : Type*} {e : T → ℕ} {σ : T → ℕ → ℝ} {M : ℕ} {lev : T → Fin (M + 1)}

/-- **The levels of the components**, for the floors `e` of the curves of the sequence and the shifts `σ`. -/
structure IsLevelOrder (e : T → ℕ) (σ : T → ℕ → ℝ) (lev : T → Fin (M + 1)) : Prop where
  /-- every level is used -/
  surj : Surjective lev
  /-- one level, one floor -/
  floor : ∀ s t, lev s = lev t → e s = e t
  /-- on one level the differences of the shifts converge -/
  conv : ∀ s t, lev s = lev t → ∃ c, Tendsto (fun n => σ t n - σ s n) atTop (𝓝 c)
  /-- a higher level lies on a higher floor, or its shift tends to `∞` -/
  lt : ∀ s t, lev s < lev t → e s < e t ∨ e s = e t ∧ Tendsto (fun n => σ t n - σ s n) atTop atTop

/-- **The levels exist after passing to a subsequence.** -/
theorem exists_levelOrder [Finite T] [Nonempty T] (e : T → ℕ) (σ : T → ℕ → ℝ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (M : ℕ) (lev : T → Fin (M + 1)), IsLevelOrder e (fun t n => σ t (φ n)) lev := by
  classical
  have := Fintype.ofFinite T
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- the shifts are moved so that the floors are far from each other
  let K : ℕ → ℝ := fun n => n + 2 * ∑ t, |σ t n|
  let σ' : T → ℕ → ℝ := fun t n => σ t n + e t * K n
  have hσ : ∀ t n, |σ t n| ≤ ∑ t, |σ t n| := fun t n => Finset.single_le_sum (f := fun t => |σ t n|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
  have hK : ∀ n, 0 ≤ K n := fun n => add_nonneg (Nat.cast_nonneg n) (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hfl : ∀ s t, e s < e t → Tendsto (fun n => σ' t n - σ' s n) atTop atTop := fun s t h => by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h1 : (1 : ℝ) ≤ (e t : ℝ) - e s := by
      have : (e s : ℝ) + 1 ≤ e t := by exact_mod_cast h
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (hK n)
    have h3 := neg_abs_le (σ t n)
    have h4 := le_abs_self (σ s n)
    have h5 := hσ t n
    have h6 := hσ s n
    change (n : ℝ) ≤ σ t n + e t * K n - (σ s n + e s * K n)
    change 1 * ((n : ℝ) + 2 * ∑ t, |σ t n|) ≤ (e t - e s) * K n at h2
    linarith
  have heq : ∀ s t, e s = e t → (fun n => σ' t n - σ' s n) = fun n => σ t n - σ s n := fun s t h => funext fun n => by
    change σ t n + e t * K n - (σ s n + e s * K n) = _
    rw [h]; ring
  obtain ⟨M, ⟨S⟩⟩ := exists_scales 𝒰 σ'
  have hs : ∀ s t, S.f s = S.f t → e s = e t := fun s t h => by
    have key : ∀ s t, S.f s = S.f t → ¬ e s < e t := fun s t h h1 => (S.lt_iff.2 ((hfl s t h1).mono_left h𝒰)).ne h
    exact le_antisymm (not_lt.1 (key t s h.symm)) (not_lt.1 (key s t h))
  have hl : ∀ s t, S.f s < S.f t → e s ≤ e t := fun s t h => not_lt.1 fun h1 => (S.lt_iff.2 ((hfl t s h1).mono_left h𝒰)).not_gt h
  -- one subsequence for all pairs
  let l : T × T → Filter ℝ := fun k => if S.f k.1 = S.f k.2 then 𝓝 (S.d k.2 - S.d k.1) else if S.f k.1 < S.f k.2 then atTop else ⊤
  have hl' : ∀ k, (l k).IsCountablyGenerated := fun k => by
    dsimp only [l]
    split_ifs <;> infer_instance
  obtain ⟨φ, hφ, h1⟩ := exists_strictMono_tendsto (K := T × T) h𝒰 (X := fun _ => ℝ) (l := l) (g := fun k n => σ' k.2 n - σ' k.1 n) (by
    rintro ⟨s, t⟩
    dsimp only [l]
    split_ifs with h2 h3
    · exact S.tendsto_sub h2
    · exact S.atTop s t h3
    · exact tendsto_top)
  refine ⟨φ, hφ, M, S.f, fun m => ⟨S.rep m, S.f_rep m⟩, hs, fun s t h => ?_, fun s t h => ?_⟩
  · have h2 := h1 (s, t)
    dsimp only [l] at h2
    rw [if_pos h, heq s t (hs s t h)] at h2
    exact ⟨_, h2⟩
  · refine (hl s t h).lt_or_eq.imp_right fun h3 => ⟨h3, ?_⟩
    have h2 := h1 (s, t)
    dsimp only [l] at h2
    rw [if_neg h.ne, if_pos h, heq s t h3] at h2
    exact h2

namespace IsLevelOrder

variable (h : IsLevelOrder e σ lev)
include h

/-- Subsequences. -/
theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : IsLevelOrder e (fun t n => σ t (φ n)) lev where
  surj := h.surj
  floor := h.floor
  conv s t hst := (h.conv s t hst).imp fun _ h1 => h1.comp hφ
  lt s t hst := (h.lt s t hst).imp_right fun h1 => ⟨h1.1, h1.2.comp hφ⟩

/-- **The order of the levels is determined by the floors and the shifts.** -/
theorem lev_lt_iff {s t : T} : lev s < lev t ↔ e s < e t ∨ e s = e t ∧ Tendsto (fun n => σ t n - σ s n) atTop atTop := by
  refine ⟨h.lt s t, fun h1 => ?_⟩
  by_contra h2
  rcases (not_lt.1 h2).lt_or_eq with h3 | h3
  · rcases h1 with h1 | ⟨h1, h4⟩
    · exact (h.lt t s h3).elim (fun h5 => h1.not_gt h5) fun h5 => h1.ne' h5.1
    · rcases h.lt t s h3 with h5 | h5
      · exact h5.ne' h1
      · obtain ⟨n, hn, hn'⟩ := ((h4.eventually_gt_atTop 0).and (h5.2.eventually_gt_atTop 0)).exists
        linarith
  · rcases h1 with h1 | ⟨-, h4⟩
    · exact h1.ne' (h.floor t s h3)
    · obtain ⟨c, hc⟩ := h.conv s t h3.symm
      exact not_tendsto_nhds_of_tendsto_atTop h4 c hc

/-- Two components have one level if and only if they lie on one floor and the difference of the shifts converges. -/
theorem lev_eq_iff {s t : T} : lev s = lev t ↔ e s = e t ∧ ∃ c, Tendsto (fun n => σ t n - σ s n) atTop (𝓝 c) := by
  refine ⟨fun h1 => ⟨h.floor s t h1, h.conv s t h1⟩, fun ⟨h1, c, hc⟩ => ?_⟩
  refine le_antisymm (not_lt.1 fun h2 => ?_) (not_lt.1 fun h2 => ?_)
  · rcases h.lt t s h2 with h3 | h3
    · exact h3.ne' h1
    · have h4 : Tendsto (fun n => σ s n - σ t n) atTop (𝓝 (-c)) := hc.neg.congr fun n => neg_sub _ _
      exact not_tendsto_nhds_of_tendsto_atTop h3.2 _ h4
  · rcases h.lt s t h2 with h3 | h3
    · exact h3.ne h1
    · exact not_tendsto_nhds_of_tendsto_atTop h3.2 c hc

/-- The floors are monotone in the levels. -/
theorem floor_mono {s t : T} (h1 : lev s ≤ lev t) : e s ≤ e t := by
  rcases h1.lt_or_eq with h1 | h1
  · exact (h.lt s t h1).elim le_of_lt fun h2 => h2.1.le
  · exact (h.floor s t h1).le

end IsLevelOrder

/-- **Example**: the shifts `0, 1, n` on the floor `0` and the shift `0` on the floor `1` have three levels. -/
theorem isLevelOrder_example : IsLevelOrder (T := Fin 4) (M := 2) ![0, 0, 0, 1] ![fun _ => 0, fun _ => 1, fun n => n, fun _ => 0] ![0, 0, 1, 2] := by
  refine ⟨fun m => ?_, fun s t => ?_, fun s t => ?_, fun s t => ?_⟩
  · fin_cases m
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · fin_cases s <;> fin_cases t <;> simp
  · fin_cases s <;> fin_cases t <;> simp
  · fin_cases s <;> fin_cases t <;> simp
    · exact tendsto_natCast_atTop_atTop
    · exact tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop

end SFT.Compactness
