import SFT.Orientation.EndExchangeMap
import SFT.Orientation.NeckGlueCplx
import SFT.Orientation.NeckCaps

/-!
# The exchanges at the ends of the necks and the gluing map of the sections

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4.

`X'` is a surface with necks (`NeckSurf`), obtained from `X`. At the two punctures of every pair a cylinder with a pair `p_i = (p⁻_i, p⁺_i)` of functions is exchanged for the end of `X`. If the cut-off functions change before the neck begins, the sections in the necks are those of the cylinders.

* `NeckCuts`: the cut-off functions; `NeckExs`: the exchanges at the ends of all pairs. `allS`, `allF`: the exchange at all pairs, for the sections and for the forms.
* `NeckExs.sev_allS`, `NeckExs.sev_allS_off`: its values; `exists_cstL`: the correction for the constants.
* **`NeckExs.anti_S`**: the anti-glued part of the gluing map after the exchanges is the one of the cylinders.
* **`NeckExs.glueS_cases`**: the values of the glued section; `NeckExs.glued_S`, `NeckExs.complex_S`: what one gets from this.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-- The values of the glued part of the cylinders. -/
theorem val_capTot_fst {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {J : ComplexStr W} {S' : SmLoop W} [FiniteDimensional ℝ (kerLoops J S'.1)] {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {d : ℝ} {hd : 0 ≤ d} {k : ℕ} (hk : 2 ≤ k + 1)
    {lam : Mdl.Sp W (k + 1) hd →L[ℝ] kerLoops J S'.1} {μ : (ℝ → ℝ) → ℝ} (hl : IsAverage (b := Mdl.bas W) S'.2.2 lam μ) {R : ℝ} (hR : 4 ≤ R) (κ : kerLoops J S'.1) (w : Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd) (q : ℝ × ℝ) :
    Mdl.val hk (capTot hM hl hR (κ, w)).1 q = Mdl.val hk (mulM _ (k + 1) hd hM (B _ (k + 1) hd R (w.2, reflE _ (k + 1) hd w.1))).1 q + (w₀ ρ θ q.1 • (avP lam (B _ (k + 1) hd R (w.2, reflE _ (k + 1) hd w.1))).1 (q.2 : S¹) + kR ρ θ R q.1 • κ.1 (q.2 : S¹)) := by
  rw [capTot_apply]
  exact (map_add (Mdl.valL hk q) _ _).trans (congrArg₂ (· + ·) rfl ((map_add (Mdl.valL hk q) _ _).trans (congrArg₂ (· + ·) (Filler.val_cutL' hk _ _ q) (Filler.val_cutL' hk _ _ q))))

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {n : ℕ} {V : Fin n → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : Fin n → ℝ} (N : NeckSurf a Φ J R) {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {δ : Fin n → ℝ} {hδ : ∀ i, 0 ≤ δ i}

/-! ## 1. The exchanges -/

/-- The component of a pair (negative end, positive end) at the puncture `b`; the first puncture (`true`) is the positive end. -/
def oth {T : Type*} (b : Bool) (w : T × T) : T := bif b then w.2 else w.1

/-- **Cut-off functions which change before the necks begin.** -/
structure NeckCuts (Φ : Bool → ∀ i, B.Frame (V i) A) (R : Fin n → ℝ) where
  C : ∀ b i, (Φ b i).EndCut
  angle : ∀ b i, AnglePos (C b i)
  supp : ∀ b i, tsupport (C b i).χ.χ ⊆ cap (Φ b i) (R i - 5)
  one : ∀ b i, ∀ y ∈ ccap (Φ b i) (R i - 4), (C b i).χ.χ y = 1 ∧ (C b i).c y = 0

include N in
theorem nonempty_neckCuts (hR : ∀ i, 7 ≤ R i) : Nonempty (NeckCuts Φ R) := by
  have key : ∀ b i, ∃ C : (Φ b i).EndCut, AnglePos C ∧ tsupport C.χ.χ ⊆ cap (Φ b i) (R i - 5) ∧ ∀ y ∈ ccap (Φ b i) (R i - 4), C.χ.χ y = 1 ∧ C.c y = 0 := fun b i =>
    exists_endCut_cap (Or.inl (N.x_mem b i)) (by linarith [hR i]) (by linarith) (fun p hp => N.mem b i p (by linarith)) ((cap_anti (by linarith)).trans (N.sub b i))
  choose C h1 h2 h3 using key
  exact ⟨⟨C, h1, h2, h3⟩⟩

variable (B hB ℓ hℓ m V) in
/-- **The exchanges at the ends of all pairs.** -/
structure NeckExs (Q : NeckCuts Φ R) (hδ : ∀ i, 0 ≤ δ i) where
  e : ∀ (_ : Bool) i, ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) ≃L[ℝ] ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp (V i) (ℓ + m + 1) (hδ i))
  e' : ∀ (_ : Bool) i, ((B.sp ℓ hℓ) m × Mdl.Sp (V i) (ℓ + m) (hδ i)) ≃L[ℝ] ((B.sp ℓ hℓ) m × Mdl.Sp (V i) (ℓ + m) (hδ i))
  cc : ∀ (_ : Bool) i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] Mdl.Sp (V i) (ℓ + m + 1) (hδ i)
  is : ∀ b i, IsEndEx m hB hℓ (Φ b i) (Q.C b i) (e b i) (e' b i) (cc b i)

variable {Q : NeckCuts Φ R} (𝓔 : NeckExs B V ℓ m hB hℓ Q hδ)

/-- The exchange at all pairs, for the sections. -/
def NeckExs.allS : ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) ≃L[ℝ] ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) :=
  simE (P := fun i => Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) fun i => pairX (𝓔.e false i) (𝓔.e true i)

/-- The exchange at all pairs, for the forms. -/
def NeckExs.allF : ((B.sp ℓ hℓ) m × ∀ i, Mdl.Sp (V i) (ℓ + m) (hδ i) × Mdl.Sp (V i) (ℓ + m) (hδ i)) ≃L[ℝ] ((B.sp ℓ hℓ) m × ∀ i, Mdl.Sp (V i) (ℓ + m) (hδ i) × Mdl.Sp (V i) (ℓ + m) (hδ i)) :=
  simE (P := fun i => Mdl.Sp (V i) (ℓ + m) (hδ i) × Mdl.Sp (V i) (ℓ + m) (hδ i)) fun i => pairX (𝓔.e' false i) (𝓔.e' true i)

include N in
lemma disj_supp (Q : NeckCuts Φ R) {b b' : Bool} {i i' : Fin n} (h : (b, i) ≠ (b', i')) : Disjoint (tsupport (Q.C b i).χ.χ) (tsupport (Q.C b' i').χ.χ) :=
  (N.sep b i b' i' h).mono ((Q.supp b i).trans (cap_anti (by linarith))) ((Q.supp b' i').trans (cap_anti (by linarith)))

include N in
/-- The values of exchanges at disjoint sets. -/
theorem all_local {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Fin n → Type} [∀ i, NormedAddCommGroup (S i)] [∀ i, NormedSpace ℝ (S i)] (Q : NeckCuts Φ R) {v : X.S → E → G} {e : Bool → ∀ i, (E × S i) ≃L[ℝ] (E × S i)} (he : ∀ b i, IsAt v (tsupport (Q.C b i).χ.χ) (e b i)) (x : E) (p : ∀ i, S i × S i) :
    (∀ i, (simE (P := fun i => S i × S i) (fun i => pairX (e false i) (e true i)) (x, p)).2 i = ((e false i (x, (p i).1)).2, (e true i (x, (p i).2)).2)) ∧
    (∀ b i, ∀ y ∈ tsupport (Q.C b i).χ.χ, v y (simE (P := fun i => S i × S i) (fun i => pairX (e false i) (e true i)) (x, p)).1 = v y (e b i (x, oth b (p i))).1) ∧
    ∀ y, (∀ b i, y ∉ tsupport (Q.C b i).χ.χ) → v y (simE (P := fun i => S i × S i) (fun i => pairX (e false i) (e true i)) (x, p)).1 = v y x := by
  have hd : ∀ i, Disjoint (tsupport (Q.C false i).χ.χ) (tsupport (Q.C true i).χ.χ) := fun i => N.disj_supp Q fun h => Bool.noConfusion (congrArg Prod.fst h)
  obtain ⟨h1, h2, h3⟩ := simE_local (P := fun i => S i × S i) (fun i => (he false i).pair (he true i) (hd i)) (fun i j hij => by
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, disjoint_union_right.2 ⟨?_, ?_⟩⟩ <;> exact N.disj_supp Q fun h => hij (congrArg Prod.snd h)) x p
  have k := fun i => pairX_local (he false i) (he true i) (hd i) x (p i).1 (p i).2
  refine ⟨fun i => (h1 i).trans (k i).1, fun b i y hy => ?_, fun y hy => h3 y fun i h => h.elim (hy _ _) (hy _ _)⟩
  cases b
  · exact (h2 i y (Or.inl hy)).trans ((k i).2.1 y hy)
  · exact (h2 i y (Or.inr hy)).trans ((k i).2.2 y hy)

theorem NeckExs.isAt_S (b : Bool) (i : Fin n) : IsAt (fun y (h : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) => sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h) (tsupport (Q.C b i).χ.χ) (𝓔.e b i) where
  off x p y hy := by
    beta_reduce
    rw [(𝓔.is b i).sec₁, (Q.C b i).off y hy, one_smul, (Φ b i).push_off (Q.C b i).χ _ _ hy, add_zero]
  dep x x' p hx := by
    refine ⟨Mdl.val_injective (show 2 ≤ ℓ + m + 1 by omega) fun q => ?_, fun y hy => ?_⟩
    · rw [(𝓔.is b i).sec₂, (𝓔.is b i).sec₂]
      refine congrArg (fun f => _ - rd (Φ b i).φ f q) (funext fun y => ?_)
      by_cases hy : y ∈ tsupport (Q.C b i).χ.χ
      · exact congrArg (fun w => (Q.C b i).χ.χ y • (Φ b i).Λ' y w) (hx y hy)
      · rw [(Q.C b i).chi_zero hy, zero_smul, zero_smul]
    · beta_reduce
      rw [(𝓔.is b i).sec₁, (𝓔.is b i).sec₁]
      exact congrArg (fun w => (Q.C b i).c y • w + _) (hx y hy)

theorem NeckExs.isAt_F (b : Bool) (i : Fin n) : IsAt (fun y (h : (B.sp ℓ hℓ) m) => B.ev hℓ m y h) (tsupport (Q.C b i).χ.χ) (𝓔.e' b i) where
  off x p y hy := by
    beta_reduce
    rw [(𝓔.is b i).form₁, (Q.C b i).off y hy, one_smul, (Φ b i).pushF_off (Q.C b i).χ _ _ hy, smul_zero, add_zero]
  dep x x' p hx := by
    refine ⟨Mdl.val_injective (show 2 ≤ ℓ + m by omega) fun q => ?_, fun y hy => ?_⟩
    · rw [(𝓔.is b i).form₂, (𝓔.is b i).form₂]
      refine congrArg (fun f => _ - rd (Φ b i).φ f q) (funext fun y => ?_)
      by_cases hy : y ∈ tsupport (Q.C b i).χ.χ
      · exact congrArg (fun w : E2 →L[ℝ] F => (2 * (Q.C b i).χ.χ y) • (Φ b i).Λ' y (w (X.ds (Φ b i).φ y))) (hx y hy)
      · rw [(Q.C b i).chi_zero hy, mul_zero, zero_smul, zero_smul]
    · beta_reduce
      rw [(𝓔.is b i).form₁, (𝓔.is b i).form₁]
      exact congrArg (fun w => (Q.C b i).c y • w + _) (hx y hy)

variable {N} in
/-- A point near a puncture of a pair is not near another one. -/
lemma ed_notMem_supp (Q : NeckCuts Φ R) {b b' : Bool} {i i' : Fin n} {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) (h : N.ed b i q ∉ tsupport (Q.C b i).χ.χ) : N.ed b i q ∉ tsupport (Q.C b' i').χ.χ := fun h' => by
  by_cases hb : (b, i) = (b', i')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb; exact h h'
  · exact (N.sep b i b' i' hb).notMem_of_mem_left ((ed_mem_cap hq).2 hq) (cap_anti (by linarith) (Q.supp b' i' h'))

/-- The value of the function which has been put on, near a puncture. -/
lemma push_ed {b : Bool} {i : Fin n} {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (χ : X.S → ℝ) (u : Mdl.Sp (V i) k hd) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : (Φ b i).push χ hk u (N.ed b i q) = χ (N.ed b i q) • (Φ b i).Λ (N.ed b i q) (Mdl.val hk u (pos b (R i) q)) := by
  rw [push, φ_ed hq, Mdl.pval_expPolar]

/-- **The values of the exchange near the punctures of the pairs.** -/
theorem NeckExs.sev_allS (x p) (b : Bool) (i : Fin n) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) (𝓔.allS (x, p)).1 =
    (Q.C b i).c (N.ed b i q) • sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) x + (Q.C b i).χ.χ (N.ed b i q) • (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b (p i)) (pos b (R i) q)) := by
  obtain ⟨-, h2, h3⟩ := N.all_local Q 𝓔.isAt_S x p
  by_cases h : N.ed b i q ∈ tsupport (Q.C b i).χ.χ
  · refine (h2 b i _ h).trans ?_
    rw [(𝓔.is b i).sec₁, N.push_ed _ _ _ hq]
  · refine (h3 _ fun b' i' => ed_notMem_supp Q hq h).trans ?_
    rw [(Q.C b i).off _ h, (Q.C b i).chi_zero h, one_smul, zero_smul, add_zero]

include N in
/-- Away from the punctures of the pairs the section does not change. -/
theorem NeckExs.sev_allS_off (x p) {y : X.S} (hy : ∀ b i, y ∉ cap (Φ b i) (R i - 6)) : sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (𝓔.allS (x, p)).1 = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x :=
  (N.all_local Q 𝓔.isAt_S x p).2.2 y fun b i h => hy b i (cap_anti (by linarith) (Q.supp b i h))

include N in
/-- The values of the exchange on the cylinders. -/
theorem NeckExs.val_allS (x p) (b : Bool) (i : Fin n) (q : ℝ × ℝ) : Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b ((𝓔.allS (x, p)).2 i)) q = (Q.C b i).cc q • Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b (p i)) q
    - rd (Φ b i).φ (fun y => (Q.C b i).χ.χ y • (Φ b i).Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x)) q := by
  have h := (N.all_local Q 𝓔.isAt_S x p).1 i
  rw [show (𝓔.allS (x, p)).2 i = _ from h]
  cases b
  · exact (𝓔.is false i).sec₂ _ q
  · exact (𝓔.is true i).sec₂ _ q

/-! ## 2. The constants -/

variable {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m}

variable (Q hB hℓ ρ θ β) in
/-- **The correction for the constants**, by its values: the section is `-(1 - ∑ χ) β k`, and on the cylinders one has the constant, cut off at the other end and multiplied by `c`. -/
structure NeckCuts.IsCstL (L : Csts J S →L[ℝ] ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i))) : Prop where
  on_sec : ∀ k y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (L k).1 = -((1 - ∑ z : Bool × Fin n, (Q.C z.1 z.2).χ.χ y) • sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k))
  on_cyl : ∀ k b i q, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b ((L k).2 i)) (pos b (R i) q) = (Q.C b i).cc (pos b (R i) q) • kR ρ θ (R i) q.1 • (k i).1 (q.2 : S¹)

include N hM 𝓔 in
/-- The correction exists. -/
theorem NeckExs.exists_cstL : ∃ L : Csts J S →L[ℝ] ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i)), Q.IsCstL hB hℓ ρ θ β L := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  obtain ⟨M, hMs⟩ := exists_smulSec hB (f := fun y => 1 - ∑ z : Bool × Fin n, (Q.C z.1 z.2).χ.χ y) (contMDiff_const.sub (contMDiff_finsetSum fun z _ => (Q.C z.1 z.2).χ.smooth))
    (fun x hx => by
      filter_upwards [eventually_all.2 fun z : Bool × Fin n => (Q.C z.1 z.2).χ.near x hx] with y hy
      exact congrArg _ (Finset.sum_congr rfl fun z _ => hy z))
    (fun x hx hΓ => by
      refine (congrArg (fun r => 1 - r) (Finset.sum_eq_zero fun z _ => (Q.C z.1 z.2).chi_zero fun h => hΓ ?_)).trans (sub_zero 1)
      rw [(Φ z.1 z.2).pt x ((Q.C z.1 z.2).χ.supp h) hx]; exact N.x_mem z.1 z.2) (hℓ.trans (Nat.le_succ ℓ)) m
  let u : ∀ (_ : Bool) i, Csts J S →L[ℝ] Mdl.Sp (V i) (ℓ + m + 1) (hδ i) := fun b i => 𝓔.cc b i ∘L toEnd (V i) (ℓ + m + 1) (hδ i) b (R i) ∘L LinearMap.toContinuousLinearMap (cutL (Mdl.bas (V i)) (J i) (ℓ + m + 1) (hδ i) (S i).2.2 (test_kR hM (R i))) ∘L ContinuousLinearMap.proj i
  refine ⟨(-(M ∘L β)).prod (ContinuousLinearMap.pi fun i => (u false i).prod (u true i)), fun k y => ?_, fun k b i q => ?_⟩
  · change sev hB _ m y (-(M (β k))) = _
    rw [map_neg, hMs]
  · have h : Mdl.val hk (u b i k) (pos b (R i) q) = (Q.C b i).cc (pos b (R i) q) • kR ρ θ (R i) q.1 • (k i).1 (q.2 : S¹) := by
      refine ((𝓔.is b i).cc _ _).trans (congrArg _ ((val_toEnd hk b (R i) _ q).trans ?_))
      exact SFT.Filler.val_cutL' hk (test_kR hM (R i)) (k i) q
    cases b
    · exact h
    · exact h

variable {L : Csts J S →L[ℝ] ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i))} (hL : Q.IsCstL hB hℓ ρ θ β L)

variable {N} in
lemma sum_ed (Q : NeckCuts Φ R) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : ∑ z : Bool × Fin n, (Q.C z.1 z.2).χ.χ (N.ed b i q) = (Q.C b i).χ.χ (N.ed b i q) := by
  refine Finset.sum_eq_single (b, i) (fun z _ hz => (Q.C z.1 z.2).chi_zero fun h => ?_) fun h => absurd (Finset.mem_univ _) h
  exact (N.sep b i z.1 z.2 (Ne.symm hz)).notMem_of_mem_left ((ed_mem_cap hq).2 hq) (cap_anti (by linarith) (Q.supp z.1 z.2 h))

variable {N} in
/-- The cut-off functions in the neck. -/
lemma cut_ed (Q : NeckCuts Φ R) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (hq : R i - 4 < (pos b (R i) q).1) : (Q.C b i).χ.χ (N.ed b i q) = 1 ∧ (Q.C b i).c (N.ed b i q) = 0 :=
  Q.one b i _ ((polar_mem_ccap (N.mem b i _ (by linarith))).2 hq.le)

include hL in
/-- **The section in the neck** is the function on the cylinder. -/
theorem NeckCuts.IsCstL.sev_neck (k x p) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (hq : R i - 4 < (pos b (R i) q).1) :
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) (𝓔.allS (x, p) + L k).1 = (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b (p i)) (pos b (R i) q)) := by
  have h6 : R i - 6 < (pos b (R i) q).1 := by linarith
  obtain ⟨c1, c2⟩ := cut_ed (N := N) Q hq
  rw [Prod.fst_add, map_add, NeckExs.sev_allS N 𝓔 x p b i h6, hL.on_sec, sum_ed Q h6, c1, c2, zero_smul, one_smul, zero_add, sub_self, zero_smul, neg_zero, add_zero]

include hL in
/-- **The section with the constants before the neck.** -/
theorem NeckCuts.IsCstL.sev_side (hβ : N.IsCst hB hℓ β) (k x p) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (h1 : R i - 6 < (pos b (R i) q).1) (h2 : (pos b (R i) q).1 < R i - 1) :
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) ((𝓔.allS (x, p) + L k).1 + β k) = (Q.C b i).c (N.ed b i q) • sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) x +
      (Q.C b i).χ.χ (N.ed b i q) • (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b (p i)) (pos b (R i) q) + (k i).1 (q.2 : S¹)) := by
  rw [map_add, Prod.fst_add, map_add, NeckExs.sev_allS N 𝓔 x p b i h1, hL.on_sec, sum_ed Q h1, hβ k b i q h1 h2, map_add]
  module

include N hL in
/-- The section with the constants away from the necks. -/
theorem NeckCuts.IsCstL.sev_off (k x p) {y : X.S} (hy : ∀ b i, y ∉ cap (Φ b i) (R i - 6)) : sev hB (hℓ.trans (Nat.le_succ ℓ)) m y ((𝓔.allS (x, p) + L k).1 + β k) = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x := by
  have h0 : ∑ z : Bool × Fin n, (Q.C z.1 z.2).χ.χ y = 0 := Finset.sum_eq_zero fun z _ => (Q.C z.1 z.2).chi_zero fun h => hy z.1 z.2 (cap_anti (by linarith) (Q.supp z.1 z.2 h))
  rw [map_add, Prod.fst_add, map_add, NeckExs.sev_allS_off N 𝓔 x p hy, hL.on_sec, h0, sub_zero, one_smul, neg_add_cancel_right]

/-! ## 3. The gluing map after the exchanges -/

variable (hB' hδ) in
/-- The two functions on the cylinders, in the coordinate of the neck. -/
lemma val_cyl {i : Fin n} (w : Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) (b : Bool) (q : ℝ × ℝ) : Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (w.2, reflE _ (ℓ + m + 1) (hδ i) w.1))) q = Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b w) (pos b (R i) q) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  cases b
  · refine (val_B hk (R i) (w.2, reflE _ (ℓ + m + 1) (hδ i) w.1) q).2.trans ((val_reflE hk w.1 _).trans (congrArg _ (Prod.ext ?_ rfl)))
    change -(q.1 - R i) = R i - q.1; ring
  · exact (val_B hk (R i) (w.2, reflE _ (ℓ + m + 1) (hδ i) w.1) q).1

variable {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1} {μ : Fin n → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i)) (hR : ∀ i, 7 ≤ R i) (hR4 : ∀ i, 4 ≤ R i) (eδ : ∀ b i, W.w m (Φ b i).x = δ i)

include hL in
/-- The section, read in the neck. -/
theorem NeckCuts.IsCstL.val_neck (k x p) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (hq : R i - 4 < (pos b (R i) q).1) :
    Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.ny hδ hB hℓ eδ i (𝓔.allS (x, p) + L k).1))) q = Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) ((p i).2, reflE _ (ℓ + m + 1) (hδ i) (p i).1))) q := by
  have h6 : R i - 6 < (pos b (R i) q).1 := by linarith
  rw [val_cyl (hℓ := hℓ) hδ, N.val_ny hδ hB hℓ eδ b i _ h6, hL.sev_neck N 𝓔 k x p hq, N.frame_inv h6]

include hL in
/-- **The anti-glued part of the gluing map after the exchanges** is the one of the cylinders. -/
theorem NeckCuts.IsCstL.anti_S (k x p) (i : Fin n) : (N.nt hδ hB hℓ eδ hM lam i (k, (𝓔.allS (x, p) + L k).1)).2 = (capTot hM (hl i) (hR4 i) (k i, p i)).2 := by
  rw [capTot_eq]
  exact totL_snd_congr (show 2 ≤ ℓ + m + 1 by omega) hM (hl i) (R := R i) (x := N.nx hδ hB hℓ eδ i (k, (𝓔.allS (x, p) + L k).1)) (x' := (((p i).2, reflE _ (ℓ + m + 1) (hδ i) (p i).1), (k i, 0)))
    (fun q hq => hL.val_neck N 𝓔 eδ k x p (b := true) (by have h3 : R i - 3 < (pos true (R i) q).1 := (pos_bd'.1 rfl).2 hq; linarith)) fun q hq => hL.val_neck N 𝓔 eδ k x p (b := false) (by have h3 : R i - 3 < (pos false (R i) q).1 := (pos_bd'.2 rfl).2 hq; linarith)

include hL in
/-- The glued part in the middle of the neck is the one of the cylinders. -/
theorem NeckCuts.IsCstL.mid_S (k x p) (i : Fin n) {q : ℝ × ℝ} (hq : |q.1| < 3) : Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (N.nt hδ hB hℓ eδ hM lam i (k, (𝓔.allS (x, p) + L k).1)).1.1 q = Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (capTot hM (hl i) (hR4 i) (k i, p i)).1 q := by
  rw [capTot_eq]
  exact totL_fst_congr (show 2 ≤ ℓ + m + 1 by omega) hM (hl i) (R := R i) (x := N.nx hδ hB hℓ eδ i (k, (𝓔.allS (x, p) + L k).1)) (x' := (((p i).2, reflE _ (ℓ + m + 1) (hδ i) (p i).1), (k i, 0))) rfl
    (fun q hq => hL.val_neck N 𝓔 eδ k x p (b := true) (by have h3 : R i - 3 < (pos true (R i) q).1 := (pos_bd'.1 rfl).2 hq; linarith)) (fun q hq => hL.val_neck N 𝓔 eδ k x p (b := false) (by have h3 : R i - 3 < (pos false (R i) q).1 := (pos_bd'.2 rfl).2 hq; linarith)) hq

/-- **The points of the glued surface**: away from the necks, on the sides of a neck, or in its middle. -/
theorem cases_glued (y : X'.S) : (y ∈ a.τ.source ∧ ∀ b i, a.τ y ∉ cap (Φ b i) (R i - 6)) ∨ (y ∈ a.τ.source ∧ ∃ b i q, a.τ y = N.ed b i q ∧ R i - 6 < (pos b (R i) q).1 ∧ (pos b (R i) q).1 < R i - 1) ∨ ∃ i q, |q.1| < 3 ∧ N.pt i q = y := by
  by_cases h1 : y ∈ a.τ.source
  · by_cases h2 : ∀ b i, a.τ y ∉ cap (Φ b i) (R i - 6)
    · exact Or.inl ⟨h1, h2⟩
    · push Not at h2
      obtain ⟨b, i, hi⟩ := h2
      have h3 : a.τ y ∉ ccap (Φ b i) (R i - 1) := fun h => (N.target _).2 ⟨b, i, h⟩ (a.τ.map_source h1)
      refine Or.inr (Or.inl ⟨h1, b, i, ?_⟩)
      rcases cases_polar hi.1 with h | ⟨p, hp, h⟩
      · exact absurd (h ▸ center_mem_ccap (R i - 1)) h3
      · obtain ⟨q, rfl⟩ := pos_surj b (R i) p
        rw [← h] at hi h3
        exact ⟨q, h.symm, (polar_mem_cap hp).1 hi, not_le.1 fun h' => h3 ((polar_mem_ccap hp).2 h')⟩
  · obtain ⟨i, hi⟩ := N.cover y h1
    obtain ⟨q, hq, rfl⟩ := exists_pt hi
    refine Or.inr (Or.inr ⟨i, q, ?_, rfl⟩)
    by_contra hc
    rcases le_abs.1 (not_lt.1 hc) with h | h
    · exact h1 (N.core false i q (lt_pos hq false) ((pos_bd.2 rfl).2 (by linarith))).1
    · exact h1 (N.core true i q (lt_pos hq true) ((pos_bd.1 rfl).2 (by linarith))).1

include hR hL in
/-- The glued section on the sides of the necks: it is given by `h` and by the glued part of the cylinders. -/
theorem NeckCuts.IsCstL.glue_side (hβ : N.IsCst hB hℓ β) (k x p) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (h1 : R i - 6 < (pos b (R i) q).1) (h2 : (pos b (R i) q).1 < R i - 1) :
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) ((𝓔.allS (x, p) + L k).1 + β k) = (Q.C b i).c (N.ed b i q) • sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) x +
      (Q.C b i).χ.χ (N.ed b i q) • (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (capTot hM (hl i) (hR4 i) (k i, p i)).1 q) := by
  rw [hL.sev_side N 𝓔 hβ k x p h1 h2, capTot_eq, val_side (i := i) (R := R) (q := q) hM hR (show 2 ≤ ℓ + m + 1 by omega) (lam i) _ h1 h2, val_cyl (hℓ := hℓ) hδ]

variable {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ} (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T) (hβ : N.IsCst hB hℓ β)

include hR hL hT hβ in
/-- **The values of the glued section** after the exchanges depend only on `h` and on the glued parts of the cylinders: if these are related by `r_y` for two triples, the glued sections are. -/
theorem NeckCuts.IsCstL.glueS_rel (r : X'.S → F →L[ℝ] F) {k x p k' x' p'} (h1 : ∀ y ∈ a.τ.source, y ∉ W'.pts → sev hB (hℓ.trans (Nat.le_succ ℓ)) m (a.τ y) x' = r y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (a.τ y) x))
    (h2 : ∀ i q, |q.1| < 6 → N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (capTot hM (hl i) (hR4 i) (k' i, p' i)).1 q) = r (N.pt i q) (N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (capTot hM (hl i) (hR4 i) (k i, p i)).1 q)))
    {y : X'.S} (hy : y ∉ W'.pts) : sev hB' (hℓ.trans (Nat.le_succ ℓ)) m y (T (k', (𝓔.allS (x', p') + L k').1)).1 = r y (sev hB' (hℓ.trans (Nat.le_succ ℓ)) m y (T (k, (𝓔.allS (x, p) + L k).1)).1) := by
  rcases N.cases_glued y with ⟨a1, a2⟩ | ⟨a1, b, i, q, a2, a3, a4⟩ | ⟨i, q, a1, rfl⟩
  · rw [hT.core _ _ a1, hT.core _ _ a1, hL.sev_off N 𝓔 _ _ _ a2, hL.sev_off N 𝓔 _ _ _ a2]
    exact h1 y a1 hy
  · obtain ⟨c0, c1, c2⟩ := N.core b i q a3 a4
    have hq : |q.1| < 6 := by
      cases b
      · exact abs_lt.2 ⟨by linarith [(pos_bd.2 rfl).1 a4], (pos_bd'.2 rfl).1 a3⟩
      · exact abs_lt.2 ⟨(pos_bd'.1 rfl).1 a3, by linarith [(pos_bd.1 rfl).1 a4]⟩
    obtain rfl : y = N.pt i q := a.τ.injOn a1 c0 (a2.trans c1.symm)
    have g1 := h1 _ a1 hy
    have g2 := h2 i q hq
    rw [show N.Λ i (N.pt i q) = _ from c2] at g2
    rw [hT.core _ _ a1, hT.core _ _ a1]
    change sev hB _ m (a.τ (N.pt i q)) ((𝓔.allS (x', p') + L k').1 + β k') = r _ (sev hB _ m (a.τ (N.pt i q)) ((𝓔.allS (x, p) + L k).1 + β k))
    rw [a2] at g1 ⊢
    rw [hL.glue_side N 𝓔 hM hl hR hR4 hβ k' x' p' a3 a4, hL.glue_side N 𝓔 hM hl hR hR4 hβ k x p a3 a4, map_add, map_smul, map_smul, g1]
    exact congrArg (fun w => _ + (Q.C b i).χ.χ (N.ed b i q) • w) g2
  · have hq : |q.1| < 6 := by linarith
    rw [hT.neck _ i q hq, hT.neck _ i q hq, hL.mid_S N 𝓔 hM hl hR4 eδ k' x' p' i a1, hL.mid_S N 𝓔 hM hl hR4 eδ k x p i a1]
    exact h2 i q hq

include hℓ in
/-- The glued part of the cylinders away from the middle of the neck. -/
lemma val_capTot {i : Fin n} (k : kerLoops (J i) (S i).1) (w : Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) {b : Bool} {q : ℝ × ℝ} (hq : (pos b (R i) q).1 < R i - 1) :
    Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (capTot hM (hl i) (hR4 i) (k, w)).1 q = Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b w) (pos b (R i) q) + kR ρ θ (R i) q.1 • k.1 (q.2 : S¹) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  rw [val_capTot_fst hM hk (hl i) (hR4 i) k w q, ← val_cyl (hℓ := hℓ) hδ w b q]
  have h1 := mulM_side (i := i) (R := R) hM hk (SFT.Orientation.B _ _ (hδ i) (R i) (w.2, reflE _ (ℓ + m + 1) (hδ i) w.1)) hq
  have h2 : w₀ ρ θ q.1 = 0 := by
    cases b
    · have := (pos_bd.2 rfl).1 hq
      rw [w₀, fc_right hM this.le, fs_right hM this.le]; norm_num
    · have := (pos_bd.1 rfl).1 hq
      rw [w₀, fc_left hM this.le, fs_left hM this.le]; norm_num
  rw [h1, h2, zero_smul, zero_add]

include N in
/-- The function `c` vanishes on the cylinders where the neck begins. -/
lemma cc_neck (Q : NeckCuts Φ R) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (hq : R i - 4 < (pos b (R i) q).1) : (Q.C b i).cc (pos b (R i) q) = 0 := by
  have h6 : R i - 6 < (pos b (R i) q).1 := by linarith
  exact ((Q.C b i).cc_mem ⟨N.mem b i _ h6, N.sub b i ((ed_mem_cap (N := N) h6).2 h6)⟩).trans (cut_ed (N := N) Q hq).2

include N hL in
/-- The functions on the cylinders after the exchanges, with the constants. -/
theorem NeckCuts.IsCstL.val_cylS (k x p) (b : Bool) (i : Fin n) (q : ℝ × ℝ) : Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (oth b ((𝓔.allS (x, p) + L k).2 i)) (pos b (R i) q) = (Q.C b i).cc (pos b (R i) q) • Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (capTot hM (hl i) (hR4 i) (k i, p i)).1 q
    - rd (Φ b i).φ (fun y => (Q.C b i).χ.χ y • (Φ b i).Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x)) (pos b (R i) q) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have e : Mdl.val hk (oth b ((𝓔.allS (x, p) + L k).2 i)) (pos b (R i) q) = Mdl.val hk (oth b ((𝓔.allS (x, p)).2 i)) (pos b (R i) q) + Mdl.val hk (oth b ((L k).2 i)) (pos b (R i) q) := by
    cases b <;> exact map_add (Mdl.valL hk _) _ _
  rw [e, NeckExs.val_allS N 𝓔, hL.on_cyl]
  by_cases hq : R i - 4 < (pos b (R i) q).1
  · rw [N.cc_neck Q hq]; simp only [zero_smul, add_zero]
  · rw [val_capTot (hℓ := hℓ) hM hl hR4 (k i) (p i) (by linarith : (pos b (R i) q).1 < R i - 1), smul_add]; abel

include hR hL hT hβ in
/-- **If the glued parts of the cylinders vanish**, the glued section and the functions on the cylinders vanish. -/
theorem NeckCuts.IsCstL.glued_S (k p) (h : ∀ i, (capTot hM (hl i) (hR4 i) (k i, p i)).1 = 0) : (T (k, (𝓔.allS (0, p) + L k).1)).1 = 0 ∧ (𝓔.allS (0, p) + L k).2 = 0 := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have z : ∀ i (q : ℝ × ℝ), Mdl.val hk (0 : Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) q = 0 := fun i q => map_zero (Mdl.valL hk q)
  constructor
  · refine BunMap.sev_ext fun y hy => ?_
    rw [hL.glueS_rel N 𝓔 hM hl hR hR4 eδ hT hβ (fun _ => 0) (k := k) (x := 0) (p := p) (fun y _ _ => map_zero _) (fun i q _ => by rw [h i, z, map_zero]; rfl) hy, map_zero]; rfl
  · have key : ∀ b i, oth b ((𝓔.allS (0, p) + L k).2 i) = 0 := fun b i => Mdl.val_injective hk fun q' => by
      obtain ⟨q, rfl⟩ := pos_surj b (R i) q'
      rw [hL.val_cylS N 𝓔 hM hl hR4, h i, z, smul_zero, zero_sub, z, neg_eq_zero, Frame.rd]
      simp only [map_zero, smul_zero, ite_self]
    exact funext fun i => Prod.ext (key false i) (key true i)

/-! ## 4. The complex structures -/

variable {JK : ∀ i, kerLoops (J i) (S i).1 →L[ℝ] kerLoops (J i) (S i).1} (hJK : ∀ i k t, (JK i k).1 t = (J i).J (k.1 t)) (hlam : ∀ i u, lam i (Orientation.jN (J i) _ (hδ i) u) = JK i (lam i u))

/-- The complex structure on the pairs of functions. -/
def pairJ (J : ∀ i, ComplexStr (V i)) (k : ℕ) (hδ : ∀ i, 0 ≤ δ i) (i : Fin n) : (Mdl.Sp (V i) k (hδ i) × Mdl.Sp (V i) k (hδ i)) →L[ℝ] (Mdl.Sp (V i) k (hδ i) × Mdl.Sp (V i) k (hδ i)) := (Orientation.jN (J i) k (hδ i)).prodMap (Orientation.jN (J i) k (hδ i))

lemma val_oth_pairJ {k : ℕ} (hk : 2 ≤ k) (b : Bool) (i : Fin n) (w : Mdl.Sp (V i) k (hδ i) × Mdl.Sp (V i) k (hδ i)) (q : ℝ × ℝ) : Mdl.val hk (oth b (pairJ J k hδ i w)) q = (J i).J (Mdl.val hk (oth b w) q) := by
  cases b <;> exact val_jN hk _ q

include hℓ hJK hlam in
/-- The glued part of the cylinders is complex linear. -/
theorem capTot_pairJ (i : Fin n) (k : kerLoops (J i) (S i).1) (w : Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) :
    (capTot hM (hl i) (hR4 i) (JK i k, pairJ J (ℓ + m + 1) hδ i w)).1 = Orientation.jN (J i) _ (hδ i) (capTot hM (hl i) (hR4 i) (k, w)).1 := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  set y := SFT.Orientation.B _ _ (hδ i) (R i) (w.2, reflE _ (ℓ + m + 1) (hδ i) w.1) with hy
  set y' := SFT.Orientation.B _ _ (hδ i) (R i) ((pairJ J (ℓ + m + 1) hδ i w).2, reflE _ (ℓ + m + 1) (hδ i) (pairJ J (ℓ + m + 1) hδ i w).1) with hy'
  have e1 : ∀ b q, Mdl.val hk (cmp b y') q = (J i).J (Mdl.val hk (cmp b y) q) := fun b q => by
    rw [hy, hy', val_cyl (hℓ := hℓ) hδ, val_cyl (hℓ := hℓ) hδ, val_oth_pairJ hk]
  have e2 : y'.1 + y'.2 = Orientation.jN (J i) _ (hδ i) (y.1 + y.2) := Mdl.val_injective hk fun q => by
    refine (map_add (Mdl.valL hk q) _ _).trans (Eq.trans ?_ ((val_jN hk _ q).trans (congrArg _ (map_add (Mdl.valL hk q) _ _))).symm)
    rw [map_add]; exact congrArg₂ (· + ·) (e1 true q) (e1 false q)
  have e3 : avP (lam i) y' = JK i (avP (lam i) y) := by
    change (1 / 2 : ℝ) • lam i (y'.1 + y'.2) = JK i ((1 / 2 : ℝ) • lam i (y.1 + y.2))
    rw [e2, hlam, map_smul]
  refine Mdl.val_injective hk fun q => ?_
  rw [val_jN, val_capTot_fst hM hk (hl i) (hR4 i), val_capTot_fst hM hk (hl i) (hR4 i)]
  change Mdl.val hk (mulM _ _ (hδ i) hM y').1 q + (w₀ ρ θ q.1 • (avP (lam i) y').1 _ + kR ρ θ (R i) q.1 • (JK i k).1 _) = (J i).J (Mdl.val hk (mulM _ _ (hδ i) hM y).1 q + (w₀ ρ θ q.1 • (avP (lam i) y).1 _ + kR ρ θ (R i) q.1 • k.1 _))
  rw [(val_mulM hk hM y' q).1, (val_mulM hk hM y q).1, e3, hJK, hJK, show Mdl.val hk y'.1 q = _ from e1 true q, show Mdl.val hk y'.2 q = _ from e1 false q]
  simp only [map_add, map_smul]; rfl

/-- `rd` and the complex structure. -/
lemma rd_K (h : IsCxMatched B) (N : NeckSurf a Φ J R) (Q : NeckCuts Φ R) (b : Bool) (i : Fin n) (f f' : X.S → F) (hf : ∀ y, y ∉ W.pts → B.P y (f y) = f y) (hf' : ∀ y, y ∉ W.pts → f' y = B.K y (f y)) (c : ℝ) (q : ℝ × ℝ) :
    rd (Φ b i).φ (fun y => (c * (Q.C b i).χ.χ y) • (Φ b i).Λ' y (f' y)) q = (J i).J (rd (Φ b i).φ (fun y => (c * (Q.C b i).χ.χ y) • (Φ b i).Λ' y (f y)) q) := by
  unfold Frame.rd
  split_ifs with hq
  · beta_reduce
    by_cases hy : X.polar (Φ b i).φ q ∈ tsupport (Q.C b i).χ.χ
    · have hU := (Q.C b i).χ.supp hy
      have hW : X.polar (Φ b i).φ q ∉ W.pts := (Φ b i).polar_notMem ⟨hq, hU⟩
      rw [hf' _ hW, frame_K (Φ b i) hU hW (hf _ hW), N.J_eq, map_smul]
    · rw [(Q.C b i).chi_zero hy, mul_zero, zero_smul, zero_smul, map_zero]
  · rw [map_zero]

include hl hR hR4 hL hT hβ hJK hlam in
/-- **The glued section and the functions on the cylinders are complex linear** in all variables. -/
theorem NeckCuts.IsCstL.complex_S (h : IsCxMatched B) (h' : IsCxMatched B') (k x p) :
    (T (piJ JK k, (𝓔.allS (secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) x, piJ (pairJ J (ℓ + m + 1) hδ) p) + L (piJ JK k)).1)).1 = secJ m hB' h' (hℓ.trans (Nat.le_succ ℓ)) (T (k, (𝓔.allS (x, p) + L k).1)).1 ∧
      (𝓔.allS (secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) x, piJ (pairJ J (ℓ + m + 1) hδ) p) + L (piJ JK k)).2 = piJ (pairJ J (ℓ + m + 1) hδ) (𝓔.allS (x, p) + L k).2 := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have c : ∀ i, capTot hM (hl i) (hR4 i) (piJ JK k i, piJ (pairJ J (ℓ + m + 1) hδ) p i) = capTot hM (hl i) (hR4 i) (JK i (k i), pairJ J (ℓ + m + 1) hδ i (p i)) := fun i => rfl
  have sJ : ∀ y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) x) = B.K y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x) := fun y => sev_secJ h _ x y
  constructor
  · refine BunMap.sev_ext fun y hy => ?_
    rw [hL.glueS_rel N 𝓔 hM hl hR hR4 eδ hT hβ (fun y => B'.K y) (k := k) (x := x) (p := p) (fun y h1 h2 => by rw [sJ, a.K y h1 h2]) (fun i q hq => by rw [c, capTot_pairJ (hℓ := hℓ) hM hl hR4 hJK hlam, val_jN, N.cplx i _ (pt_mem hq)]) hy]
    exact (sev_secJ h' _ _ y).symm
  · have key : ∀ b i, oth b ((𝓔.allS (secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) x, piJ (pairJ J (ℓ + m + 1) hδ) p) + L (piJ JK k)).2 i) = oth b (pairJ J (ℓ + m + 1) hδ i ((𝓔.allS (x, p) + L k).2 i)) := fun b i => Mdl.val_injective hk fun q' => by
      obtain ⟨q, rfl⟩ := pos_surj b (R i) q'
      have r1 := rd_K h N Q b i (fun y => sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x) (fun y => sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) x)) (fun y _ => sev_proj hB x y) (fun y _ => sJ y) 1 (pos b (R i) q)
      simp only [one_mul] at r1
      rw [val_oth_pairJ hk, hL.val_cylS N 𝓔 hM hl hR4, hL.val_cylS N 𝓔 hM hl hR4, c, capTot_pairJ (hℓ := hℓ) hM hl hR4 hJK hlam, val_jN, r1, map_sub, map_smul]
    exact funext fun i => Prod.ext (key false i) (key true i)

end NeckSurf

end SFT.Orientation
