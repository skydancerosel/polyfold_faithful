import SFT.Building.NeckPatch
import SFT.Building.EndAsymptotics
import SFT.Building.EndRegularityLoop
import SFT.Building.FormsAlong

/-!
# Decaying terms of order zero on a surface with ends are compact

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

`B` is a bundle over a surface with cylindrical ends; `A`, `A'` are terms of order zero, `u ↦ A u`, on the sections of `B` with values in the forms.

* `EndBundle.DecaysAt`, `Decays`: at the point `x`, or at every point with a weight, `a(∂_s)` decays in cylindrical coordinates, with all derivatives, faster than all weights of the system.
  `decays_comm`: the commutator of `∂̄` with a function which is constant near the ends. `AsymForm.decays_sub`: the difference of two terms with the same limits.
* **`exists_form_of_decays`**: if `A - A'` decays, `(A - A') h` lies in the forms of the next level: one derivative more, and the next weight.
* **`raises_of_decays`**, **`isCompactOperator_of_decays`**: `u ↦ (A - A') u` is a compact operator from the sections of regularity `ℓ + 1` to the forms of regularity `ℓ`, on every
  level; for `ℓ = 2` and level `0` this is `H^{3,δ₀} → H^{2,δ₀}`.
* **`index_eq_of_decays`**: Cauchy–Riemann operators whose terms of order zero have the same limits at the ends have the same index.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Raises raises_of_forall)

noncomputable section

namespace SFT

namespace EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F}
  {A A' a : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-- **The term `a` decays at `x`** faster than all weights of the system, with all derivatives. -/
def DecaysAt (W : EndSystem X) (a : X.S → F →L[ℝ] E2 →L[ℝ] F) (x : X.S) : Prop := ∃ φ, X.IsHolChart φ x ∧
    ∀ k m, P1WiEnd k (W.w m x) fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L a (X.polar φ p)

/-- The term `a` decays at all ends. -/
def Decays (W : EndSystem X) (a : X.S → F →L[ℝ] E2 →L[ℝ] F) : Prop := ∀ x ∈ W.pts, DecaysAt W a x

/-- A term which vanishes near `x`. -/
theorem decaysAt_of_zero {x : X.S} (h : ∀ᶠ y in 𝓝 x, a y = 0) : DecaysAt W a x := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds h
  refine ⟨φ, hφ, fun k m => ?_⟩
  have h1 := EndClass.const (F := F →L[ℝ] F) (k := k) (W.w_pos m x).le 0
  rw [EndClass] at h1
  refine h1.congr (s₁ := s) fun p hp => ?_
  have h2 : a (X.polar φ p) = 0 := (hs p hp).2
  rw [h2, sub_zero]; rfl

/-- The product with a function which is constant near `x`. -/
theorem DecaysAt.smul {x : X.S} (h : DecaysAt W a x) {f : X.S → ℝ} (hf : ∀ᶠ y in 𝓝 x, f y = f x) : DecaysAt W (fun y => f y • a y) x := by
  obtain ⟨φ, hφ, h1⟩ := h
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds hf
  refine ⟨φ, hφ, fun k m => ((h1 k m).clm (f x • ContinuousLinearMap.id ℝ (F →L[ℝ] F))).congr (s₁ := s) fun p hp => ?_⟩
  have h2 : f (X.polar φ p) = f x := (hs p hp).2
  beta_reduce
  rw [h2]; rfl

/-- **The product of a term of order zero with a smooth function** which is constant near the ends. -/
theorem IsZeroOrder.smul (hA : B.IsZeroOrder A) {f : X.S → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x) :
    B.IsZeroOrder fun y => f y • A y where
  anti y hy u v := by
    change f y • A y u (X.j.J y v) = -B.K y (f y • A y u v)
    rw [hA.anti y hy, map_smul, smul_neg]
  smooth y hy := by
    obtain ⟨φ, hφ, h1⟩ := hA.smooth y hy
    exact ⟨φ, hφ, h1.mono fun z hz => (hf z).smul hz⟩
  bdd x hx := by
    obtain ⟨φ, hφ, h1, h2⟩ := hA.bdd x hx
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hn x hx)
    have e : ∀ p : ℝ × ℝ, s ≤ p.1 → (f x • ContinuousLinearMap.id ℝ (F →L[ℝ] F)) (ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p)) =
        ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L (f (X.polar φ p) • A (X.polar φ p)) := fun p hp => by
      have h3 : f (X.polar φ p) = f x := (hs p hp).2
      rw [h3]; rfl
    exact ⟨φ, hφ, (h1.clm _).congr e, fun hΓ k m => ((h2 hΓ k m).clm _).congr e⟩

/-- The commutator with a function which is constant near the ends. -/
theorem decays_comm {f : X.S → ℝ} (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x) : Decays W (B.comm f) := fun x hx => by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (eventually_eventually_nhds.2 (hn x hx))
  refine ⟨φ, hφ, fun k m => ?_⟩
  have h1 := EndClass.const (F := F →L[ℝ] F) (k := k) (W.w_pos m x).le 0
  rw [EndClass] at h1
  refine h1.congr (s₁ := s) fun p hp => ?_
  have h1 : f =ᶠ[𝓝 (X.polar φ p)] fun _ => f x := (hs p hp).2
  have h2 : X.d f (X.polar φ p) = 0 := by rw [NodedSurface.d, h1.mfderiv_eq]; exact mfderiv_const
  rw [sub_zero]
  ext v
  simp [B.comm_apply, h2]

/-- **Terms with the same limits.** -/
theorem decays_sub_of_forms (h : ∀ x ∈ W.pts, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (Ψ : B.AsymForm V A x) (Ψ' : B.AsymForm V A' x), Ψ.φ = Ψ'.φ ∧ Ψ.a = Ψ'.a) : Decays W (A - A') := fun x hx => by
  obtain ⟨V, _, _, _, Ψ, Ψ', e1, e2⟩ := h x hx
  refine ⟨Ψ.φ, Ψ.hφ, fun k m => ?_⟩
  have h2 := Ψ'.lim_A k m
  rw [← e1, ← e2] at h2
  refine (end_sub (Ψ.lim_A k m) h2).congr (s₁ := 0) fun p _ => ?_
  ext v; simp

/-- **`(A - A') h` is a form of the next level.** -/
theorem exists_form_of_decays (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') (hd : Decays W (A - A')) {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {h : X.S → F}
    (hh : h ∈ W.maps F (ℓ + 1) (by omega) m) : ∃ w : (B.sp ℓ hℓ) (m + 1), ∀ y ∉ W.pts, B.ev hℓ (m + 1) y w = A y (h y) - A' y (h y) := by
  classical
  have e : ℓ + 1 + m = ℓ + (m + 1) := by omega
  have key : ∀ {C : X.S → F →L[ℝ] E2 →L[ℝ] F}, B.IsZeroOrder C → ∀ y ∉ W.pts, ∀ φ, X.IsHolChart φ y → SobInvHloc (ℓ + (m + 1)) (fun z => C z (h z) (X.vec φ z 1)) y := fun {C} hC y hy φ hφ => by
    obtain ⟨T, hT⟩ := hC.exists_op (ℓ := ℓ + 1) (by omega)
    obtain ⟨v, hv⟩ := EndSystem.exists_ev hh
    have h1 := forms_hloc (B.ev_mem_forms (T m v)) hy hφ hφ.1 (c := fun _ => 1) (Eventually.of_forall fun _ => contMDiffAt_const)
    rw [← e]
    refine NodedSurface.hloc_congr h1 ?_
    filter_upwards [EndSystem.eventually_notMem hy] with z hz
    rw [hT m v z hz, hv]
  obtain ⟨w, hw⟩ := EndSystem.EndBundle.exists_form (hℓ := hℓ) (B := B) (m := m + 1) (ξ := fun y => if y ∈ W.pts then 0 else A y (h y) - A' y (h y)) (by
    refine EndSystem.EndBundle.mem_forms.2 ⟨⟨fun y hy w => ?_, fun y hy => if_pos hy⟩, fun x hx => ?_, fun y hy => ?_⟩
    · simp only [if_neg hy, _root_.sub_apply, hA.anti y hy, hA'.anti y hy, map_sub]; abel
    · obtain ⟨φ, hφ, h1⟩ := hd x hx
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
      refine ⟨φ, hφ, ?_⟩
      have h2 : P1WiEnd (ℓ + (m + 1)) (W.w m x) fun p => h (X.polar φ p) - h x := e ▸ EndSystem.end_of_mem hh hx hφ
      have h3 := EndClass.bilin_zero (by omega) (by omega) le_rfl (h1 (ℓ + (m + 1)) (m + 1)) h2 (ContinuousLinearMap.id ℝ (F →L[ℝ] F))
      have h4 := end_mono h3 le_rfl (W.w_pos (m + 1) x).le (le_add_of_nonneg_right (W.w_pos m x).le)
      refine (h4.add ((h1 (ℓ + (m + 1)) (m + 1)).clm (ContinuousLinearMap.apply ℝ F (h x)))).congr (s₁ := s) fun p hp => ?_
      simp only [if_neg (hs p hp).2, ContinuousLinearMap.id_apply, map_sub, ContinuousLinearMap.apply_apply, sub_add_cancel]
      simp
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
      refine ⟨φ, hφ, NodedSurface.hloc_congr (hloc_add (key hA y hy φ hφ) (NodedSurface.hloc_clm (key hA' y hy φ hφ) (-ContinuousLinearMap.id ℝ F))) ?_⟩
      filter_upwards [EndSystem.eventually_notMem hy] with z hz
      rw [if_neg hz]; simp [sub_eq_add_neg])
  exact ⟨w, fun y hy => by rw [hw, if_neg hy]⟩

section Operator

variable (hB : B.IsMatched) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') (hd : Decays W (A - A'))

include hA hA' hd in
/-- **A map `T` with values in the forms of level `m` gains one level if `T v = (A - A') v`.** -/
theorem raises_of_decays {m : ℕ} {T : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m}
    (hT : ∀ v, ∀ y ∉ W.pts, B.ev hℓ m y (T v) = A y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v) - A' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v)) : Raises (B.sp ℓ hℓ) m T := by
  refine raises_of_forall fun v => ?_
  obtain ⟨w, hw⟩ := exists_form_of_decays hA hA' hd (hℓ := hℓ) (sev_mem hB v).1
  refine ⟨w, EndSystem.EndBundle.ev_inj (B := B) fun y => ?_⟩
  by_cases hy : y ∈ W.pts
  · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
  · rw [ev_incl_form, hw y hy, hT v y hy]

include hA hA' hd in
/-- **A decaying term of order zero is a compact operator** from the sections of regularity `ℓ + 1` to the forms of regularity `ℓ`, on every level;
for `ℓ = 2`, `m = 0` from `H^{3,δ₀}` to `H^{2,δ₀}`. -/
theorem isCompactOperator_of_decays {m : ℕ} {T : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m}
    (hT : ∀ v, ∀ y ∉ W.pts, B.ev hℓ m y (T v) = A y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v) - A' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v)) : IsCompactOperator T := by
  obtain ⟨K, hK⟩ := raises_of_decays hB hA hA' hd hT
  have e : T = ((B.sp ℓ hℓ).incl m).comp K := ContinuousLinearMap.ext hK
  rw [e]; exact ((B.sp ℓ hℓ).incl_isCompactOperator m).comp_clm K

include hA hA' hd in
/-- **The operators with the terms `A` and `A'`** have a compact difference on every level. -/
theorem isCompactOperator_cr_sub {D D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD' : ∀ m v y, B.ev hℓ m y (D' m v) = B.cr A' (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m : ℕ) : IsCompactOperator (D m - D' m) :=
  isCompactOperator_of_decays hB hA hA' hd fun v y hy => by
    rw [_root_.sub_apply, map_sub, hD, hD', cr_off _ _ hy, cr_off _ _ hy]; abel

include hA hA' hd in
/-- **The index depends only on the limits at the ends.** -/
theorem index_eq_of_decays (hE : B.IsAsymptotic A) {D D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD' : ∀ m v y, B.ev hℓ m y (D' m v) = B.cr A' (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m : ℕ) :
    (D' m).IsFredholm ∧ fredholmIndex (D' m) = fredholmIndex (D m) := by
  have h1 := ((isScFredholm_of_ends hB hA hℓ hE hD).2 m).1
  have h2 := isCompactOperator_cr_sub hB hA hA' hd hD hD' m
  have h3 : IsCompactOperator (-(D m - D' m)) := h2.neg
  have e : D m + -(D m - D' m) = D' m := by abel
  exact ⟨e ▸ isFredholm_add_isCompactOperator h1 h3, e ▸ fredholmIndex_add_isCompactOperator h1 h3⟩

end Operator

end EndSystem.EndBundle

end SFT
