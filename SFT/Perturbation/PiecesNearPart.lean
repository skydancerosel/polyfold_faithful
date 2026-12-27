/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.PiecesConverge
import SFT.Perturbation.PieceLimitsFamily

/-!
# The pieces of converging buildings: the chains behind the interface pairs

Source: Y. Eliashberg, A. Givental, H. Hofer, *Introduction to symplectic field theory* (2000), 1.6; F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in symplectic field theory* (2003), 7.2, 9.1.

`W` is a range of floors of `B`, and `B'` is obtained from `W` by removing the floors which consist of trivial cylinders.

* `FamConv.walk_sum`, `FamConv.walk_zero`: the parameters along a chain which goes up are those of the interfaces between its ends;
* **`FamConv.hasChain`**: an interface pair of `B'` is a chain of `B`, and its parameter is that of the chain;
* **`FamConv.hasEnd`**: from a free puncture of `B'` a chain of trivial cylinders leads to a free puncture of `B` or to an interface which is not glued.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

/-- The first summand of `profSum`. -/
theorem profSum_first {n : ℕ} (r : Fin n → ℝ) (m : Fin n) {j : ℕ} (hj : (m : ℕ) < j) : profSum r m j = expProfile (r m) + profSum r (m + 1) j := by
  classical
  unfold profSum
  have h : Finset.univ.filter (fun i : Fin n => (m : ℕ) ≤ i ∧ (i : ℕ) < j) = insert m (Finset.univ.filter fun i : Fin n => (m : ℕ) + 1 ≤ i ∧ (i : ℕ) < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert (by simp)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {P₀ F₀ : Set (NodedSurface.sigma Y).S} {P₀' F₀' : Set (NodedSurface.sigma Y').S} {𝓕 : BuildingFamily B P₀ F₀} {𝓕' : BuildingFamily B' P₀' F₀'}
  {L : BaseLoops B N} {L' : BaseLoops B' N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {v₀' : (ZSp δ hB' N) 0} {ι : Type*} {l : Filter ι} {αs ys : ι → Building H 3 (δ.δ 0).δ}
  {P : orbits H} {γ : EmbeddedLoop E Q} {W : Set (NodedSurface.sigma Y).S} {lo hi : ℕ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

lemma orbit_isSome (hB : B.IsBuilding 3 (δ.δ 0).δ) {x : (NodedSurface.sigma Y).S} (h : x ∈ B.punct) : (B.orbit x).isSome :=
  Option.ne_none_iff_isSome.1 fun h' => (hB.orbit_none x).1 h' h

lemma IsCylStep.floor_p {𝔅 : BuildingDisks B} {σ : Step B} (h : IsCylStep 𝔅 L v₀ true P γ σ) : B.floor σ.p = B.floor σ.z.1.1 + 1 :=
  (congrArg Fin.val (flo_end h.mem h.discs)).trans σ.z.2.2

namespace FamConv

/-- **The heights along a chain which goes up.** -/
theorem walk_sum (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 →
    C.shiftSum i z w = profSum (C.r i) (B.floor x) (B.floor z.1.1 + 1)
  | [], x, hw => by
    obtain rfl : x = z.1.1 := hw
    have h1 := profSum_first (C.r i) (ifaceIdx hB z) (j := B.floor z.1.1 + 1) (Nat.lt_succ_self _)
    change profSum (C.r i) (B.floor z.1.1) (B.floor z.1.1 + 1) = _ + profSum (C.r i) (B.floor z.1.1 + 1) (B.floor z.1.1 + 1) at h1
    rw [h1, profSum_self, add_zero]
    simp [shiftSum, rr]
  | σ :: w, x, hw => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    have h2 := C.walk_sum i z w hw
    have h3 := hw.floor_le
    rw [hσ.floor_p] at h2 h3
    have h1 := profSum_first (C.r i) (ifaceIdx hB σ.z) (j := B.floor z.1.1 + 1) (by change B.floor σ.z.1.1 < _; omega)
    refine Eq.trans ?_ h1.symm
    refine Eq.trans ?_ (congrArg (expProfile (C.rr σ.z i) + ·) h2)
    simp only [shiftSum, List.map_cons, List.sum_cons]; ring

/-- One of the interfaces of a chain is not glued if and only if one of the interfaces between its ends is not glued. -/
theorem walk_zero (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 →
    (((∃ σ ∈ w, C.rr σ.z i = 0) ∨ C.rr z i = 0) ↔ ∃ m : Fin B.top, B.floor x ≤ m ∧ (m : ℕ) < B.floor z.1.1 + 1 ∧ C.r i m = 0)
  | [], x, hw => by
    obtain rfl : x = z.1.1 := hw
    constructor
    · rintro (⟨σ, h, -⟩ | h)
      · exact absurd h List.not_mem_nil
      · exact ⟨ifaceIdx hB z, le_rfl, Nat.lt_succ_self _, h⟩
    · rintro ⟨m, h1, h2, h3⟩
      right
      rwa [show m = ifaceIdx hB z from Fin.ext (by change (m : ℕ) = B.floor z.1.1; omega)] at h3
  | σ :: w, x, hw => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    have h2 := C.walk_zero i z w hw
    have h3 := hw.floor_le
    rw [hσ.floor_p] at h2 h3
    simp only [List.exists_mem_cons_iff, or_assoc]
    rw [h2]
    constructor
    · rintro (h | ⟨m, h4, h5, h6⟩)
      · exact ⟨ifaceIdx hB σ.z, le_rfl, by change B.floor σ.z.1.1 < _; omega, h⟩
      · exact ⟨m, by change B.floor σ.z.1.1 ≤ _; omega, h5, h6⟩
    · rintro ⟨m, h4, h5, h6⟩
      change B.floor σ.z.1.1 ≤ m at h4
      rcases h4.eq_or_lt with h7 | h7
      · left; rwa [show m = ifaceIdx hB σ.z from Fin.ext h7.symm] at h6
      · exact .inr ⟨m, h7, h5, h6⟩

/-- **An interface pair of `B'`** is a chain of `B`, and its parameter is that of the chain. -/
theorem hasChain (C : FamConv 𝓕 L β v₀ l αs) (C' : FamConv 𝓕' L' β v₀' l ys) (hv : IsCenter 𝓕.𝔅 L v₀) (D : IsDrop B W hi B' ε)
    (hO : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → IsOrbitCylDiscs 𝓕.𝔅 p q) {f : ℕ → ℕ} (hf : ∀ y, B.floor (ε y) = f (B'.floor y))
    (hr : ∀ᶠ i in l, ∀ m : Fin B'.top, C'.r i m = _root_.SFT.chainPar (C.r i) (f m) (f (m + 1))) (z' : IfacePair B') : HasChain C C' ε z' := by
  obtain ⟨R, hR⟩ := (D.iface _ _).1 z'.2
  obtain ⟨x₁, hx₁⟩ := hR.exists_first
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (orbit_isSome hB (.inl (.inr ⟨_, hx₁⟩)))
  obtain ⟨γ', hγ', e⟩ := L.mem _ _ hP
  obtain ⟨z, w, hz, hw, hwt⟩ := exists_walk_of_chain_cyl hv hO hγ' hP hR
  have hPz : B.orbit z.1.1 = some P := by
    rw [hB.orbit_iface _ _ z.2, hz, ← hR.orbit hB]; exact hP
  refine ⟨P, γ', ⟨(_, _), hx₁⟩, z, w, hγ', e, hP, hPz, rfl, hz.symm, hw, hwt, ?_⟩
  have h1 : ∀ᶠ i in l, ∀ m, C.r i m < 1 := by
    have := C.r_lim
    exact eventually_all.2 fun m => (((continuous_apply m).tendsto _).comp this).eventually (gt_mem_nhds (by simp))
  filter_upwards [C.r_nonneg, h1, hr] with i h0 h1 h2
  have e1 : C'.rr z' i = _root_.SFT.chainPar (C.r i) (B.floor (ε z'.1.1)) (B.floor z.1.1 + 1) := by
    refine (h2 _).trans ?_
    change _root_.SFT.chainPar (C.r i) (f (B'.floor z'.1.1)) (f (B'.floor z'.1.1 + 1)) = _
    rw [← z'.2.2, ← hf, ← hf, ← hz, z.2.2]
  rw [e1]
  refine ⟨_root_.SFT.chainPar_nonneg h0 h1 _ _, ?_, fun h => ?_⟩
  · rw [chainPar_eq_zero_iff h0 h1, C.exists_chainPar_iff i z w (p := (· = 0))]
    exact (C.walk_zero i z w hw).symm
  · rw [expProfile_chainPar h0 h1 h.ne', C.sum_chainPar, C.walk_sum i z w hw]

/-- **A chain in the range `W`** through floors which are not kept leads to a free puncture of `B` or to an interface at the end of the range. -/
theorem exists_walk_end (C : FamConv 𝓕 L β v₀ l αs) (hv : IsCenter 𝓕.𝔅 L v₀) (hW : B.IsRange W lo hi) (hO : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → IsOrbitCylDiscs 𝓕.𝔅 p q)
    (hcut : ∀ᶠ i in l, ∀ m : Fin B.top, (m : ℕ) + 1 = lo ∨ (m : ℕ) = hi → C.r i m = 0) (d : Bool) {k : ℕ} (hk : ∀ j, lo ≤ j → j ≤ hi → cond d (k < j) (j < k) → ¬ B.Kept W j) (hγ : γ ∈ P.1.reps) :
    ∀ (m : ℕ) (z : IfacePair B), cond d (B.top - B.floor z.1.1) (B.floor z.1.2) ≤ m → src d z ∈ W → cond d (k ≤ B.floor (src d z)) (B.floor (src d z) ≤ k) → B.orbit z.1.1 = some P →
      ∃ (w : List (Step B)) (y : (NodedSurface.sigma Y).S), IsWalk 𝓕.𝔅 L v₀ d P γ (src d z) w y ∧ (∀ σ ∈ w, B.IsTrivialCyl σ.p) ∧ C.IsStop d w y := by
  intro m
  induction m with
  | zero =>
    intro z hm _ _ _
    have h1 := z.2.2
    have h2 := hB.floor_le z.1.2
    cases d
    · change B.floor z.1.2 ≤ 0 at hm; omega
    · change B.top - B.floor z.1.1 ≤ 0 at hm; omega
  | succ m ih =>
    intro z hm hzW hkz hP
    have hf := z.2.2
    by_cases hd : dst d z ∈ W
    swap
    · refine ⟨[], src d z, rfl, fun _ h => absurd h List.not_mem_nil, .broken z rfl ?_⟩
      filter_upwards [hcut] with i h _
      refine h _ ?_
      cases d
      · have h1 := hW.neg z.1.2 hzW (.inr ⟨_, z.2⟩) fun w hw hwW => hd (by rwa [show dst false z = w from z.2.eq_left hw])
        left; change B.floor z.1.1 + 1 = lo; omega
      · have h1 := hW.pos z.1.1 hzW (.inr ⟨_, z.2⟩) fun w hw hwW => hd (by rwa [show dst true z = w from z.2.eq_right hw])
        right; exact h1
    have hkd : ¬ B.Kept W (B.floor (dst d z)) := hk _ (hW.floor_ge _ hd) (hW.floor_le _ hd) (by
      cases d
      · change B.floor z.1.2 ≤ k at hkz; change B.floor z.1.1 < k; omega
      · change k ≤ B.floor z.1.1 at hkz; change k < B.floor z.1.2; omega)
    have ht : B.IsTrivialCyl (dst d z) := not_not.1 fun h => hkd ⟨_, hd, rfl, h⟩
    obtain ⟨p, hp⟩ : ∃ p, CylDir B d (dst d z) p := by
      cases d
      · exact BuildingData.exists_cylPair_left hB (.inr ⟨_, z.2⟩) ht
      · exact BuildingData.exists_cylPair_right hB (.inr ⟨_, z.2⟩) ht
    have hpf : B.floor p = B.floor (dst d z) := by
      cases d
      · exact (BuildingData.IsCylPair.floor_eq hB hp).symm
      · exact BuildingData.IsCylPair.floor_eq hB hp
    have hpW : p ∈ W := hW.mem_component hB hd (by
      cases d
      · have h : B.IsCylPair p (dst false z) := hp
        rw [← connectedComponent_eq h.2.2.1]; exact mem_connectedComponent
      · have h : B.IsCylPair (dst true z) p := hp
        exact h.2.2.1)
    have hdd : DiscsDir 𝓕.𝔅 d (dst d z) p := by
      cases d
      · exact hO _ _ hpW (by rw [hpf]; exact hkd) hp
      · exact hO _ _ hd hkd hp
    obtain ⟨σ, rfl, rfl, hσ⟩ := exists_cylStep hv hγ hP hp hdd
    have hσt : B.IsTrivialCyl σ.p := (BuildingData.isTrivialCyl_congr (by
      cases d
      · exact (connectedComponent_eq hp.2.2.1).symm
      · exact connectedComponent_eq hp.2.2.1)).1 ht
    have hend : (σ.p ∈ B.neg ∪ B.pos ∧ (σ.p ∈ B.pos ↔ d = true)) ∨ ∃ z' : IfacePair B, σ.p = src d z' := by
      cases d
      · have hp : B.IsCylPair σ.p σ.z.1.1 := hp
        rcases hp.1 with h | ⟨y, h⟩
        · exact .inl ⟨.inl h, iff_of_false (fun h' => disjoint_left.1 hB.neg_pos h h') (by simp)⟩
        · exact .inr ⟨⟨(y, σ.p), h⟩, rfl⟩
      · have hp : B.IsCylPair σ.z.1.2 σ.p := hp
        rcases hp.2.1 with h | ⟨y, h⟩
        · exact .inl ⟨.inr h, iff_of_true h rfl⟩
        · exact .inr ⟨⟨(σ.p, y), h⟩, rfl⟩
    rcases hend with h | ⟨z', hz'⟩
    · exact ⟨[σ], σ.p, ⟨rfl, hσ, rfl⟩, List.forall_mem_singleton.2 hσt, .free h.1 h.2⟩
    · have ho : B.orbit z'.1.1 = some P := by rw [← orbit_src hB d z', ← hz']; exact hσ.orbit_p
      have h1 := z'.2.2
      have h2 := hB.floor_le z'.1.2
      have hz2 : B.floor (src d z') = B.floor (dst d σ.z) := by rw [← hz', hpf]
      obtain ⟨w, y, a1, a2, a3⟩ := ih z' (by
        cases d
        · change B.floor z'.1.2 = B.floor σ.z.1.1 at hz2
          change B.floor σ.z.1.2 ≤ m + 1 at hm
          change B.floor z'.1.2 ≤ m; omega
        · change B.floor z'.1.1 = B.floor σ.z.1.2 at hz2
          change B.top - B.floor σ.z.1.1 ≤ m + 1 at hm
          change B.top - B.floor z'.1.1 ≤ m; omega) (hz' ▸ hpW) (by
        cases d
        · change B.floor z'.1.2 = B.floor σ.z.1.1 at hz2
          change B.floor σ.z.1.2 ≤ k at hkz
          change B.floor z'.1.2 ≤ k; omega
        · change B.floor z'.1.1 = B.floor σ.z.1.2 at hz2
          change k ≤ B.floor σ.z.1.1 at hkz
          change k ≤ B.floor z'.1.1; omega) ho
      refine ⟨σ :: w, y, ⟨rfl, hσ, by rw [hz']; exact a1⟩, List.forall_mem_cons.2 ⟨hσt, a2⟩, ?_⟩
      cases a3 with
      | free h hd => exact .free h hd
      | broken z h hz => exact .broken z h (hz.mono fun i h hu => h fun τ hτ => hu τ (List.mem_cons_of_mem _ hτ))

/-- **A free puncture of `B'`** is a free puncture of `B`, or a chain leads from it to a free puncture of `B` or to an interface which is not glued. -/
theorem hasEnd (C : FamConv 𝓕 L β v₀ l αs) (hB' : B'.IsBuilding 3 (δ.δ 0).δ) (hv : IsCenter 𝓕.𝔅 L v₀) (hW : B.IsRange W lo hi) (D : IsDrop B W hi B' ε)
    (hO : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → IsOrbitCylDiscs 𝓕.𝔅 p q)
    (hcut : ∀ᶠ i in l, ∀ m : Fin B.top, (m : ℕ) + 1 = lo ∨ (m : ℕ) = hi → C.r i m = 0) {f : ℕ → ℕ} (F : KeptFloors (B.Kept W) lo hi B'.top f) (hf : ∀ y, B.floor (ε y) = f (B'.floor y)) (y' : FreePunct B') : HasEnd C ε y'.1 := by
  have hyW : ε y'.1 ∈ W := (D.range.le ⟨_, rfl⟩).1
  rcases y'.2 with h | h
  · rcases (D.negAll _).2 (.inl h) with h1 | ⟨x, h1⟩
    · exact .inl (.inl h1)
    right
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (orbit_isSome hB (x := x) (.inl (.inr ⟨_, h1⟩)))
    obtain ⟨γ', hγ', e⟩ := L.mem _ _ hP
    have h2 : B.floor (ε y'.1) = f 0 := by rw [hf, hB'.floor_neg _ h]
    obtain ⟨w, y, a1, a2, a3⟩ := C.exists_walk_end hv hW hO hcut false (k := f 0) (fun j h3 _ h4 => F.low j h3 h4) hγ' _ ⟨(x, ε y'.1), h1⟩ le_rfl hyW h2.le hP
    exact ⟨P, γ', false, ⟨(x, ε y'.1), h1⟩, w, y, hγ', e, hP, rfl, a1, a2, a3⟩
  · rcases (D.posAll _).2 (.inl h) with h1 | ⟨x, h1⟩
    · exact .inl (.inr h1)
    right
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (orbit_isSome hB (x := ε y'.1) (.inl (.inr ⟨_, h1⟩)))
    obtain ⟨γ', hγ', e⟩ := L.mem _ _ hP
    have h2 : B.floor (ε y'.1) = f B'.top := by rw [hf, hB'.floor_pos _ h]
    obtain ⟨w, y, a1, a2, a3⟩ := C.exists_walk_end hv hW hO hcut true (k := f B'.top) (fun j _ h3 h4 => F.high j h4 h3) hγ' _ ⟨(ε y'.1, x), h1⟩ le_rfl hyW h2.ge hP
    exact ⟨P, γ', true, ⟨(ε y'.1, x), h1⟩, w, y, hγ', e, hP, rfl, a1, a2, a3⟩

end FamConv

end SFT
