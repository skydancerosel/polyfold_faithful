import SFT.Orientation.NeckLawSec

/-!
# The exchanges at the ends of the necks and the gluing map of the forms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4.

The same as for the sections, without constants: a form is read on a neck by its value on `∂_s`, and `∂_s` changes its sign at the second puncture.

* `NeckExs.ev_allF`: the values of the exchange at all pairs.
* **`NeckExs.anti_F`**: the anti-glued part of the gluing map after the exchanges is the one of the cylinders.
* **`NeckExs.glueF_rel`**: the values of the glued form; `NeckExs.glued_F`, `NeckExs.complex_F`: what one gets from this.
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

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {n : ℕ} {V : Fin n → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : Fin n → ℝ} (N : NeckSurf a Φ J R) {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {δ : Fin n → ℝ} {hδ : ∀ i, 0 ≤ δ i}
  {Q : NeckCuts Φ R} (𝓔 : NeckExs B V ℓ m hB hℓ Q hδ)

/-! ## 1. The values of the exchange -/

/-- **The values of the exchange near the punctures of the pairs.** -/
theorem NeckExs.ev_allF (x p) (b : Bool) (i : Fin n) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : B.ev hℓ m (N.ed b i q) (𝓔.allF (x, p)).1 (X.ds (Φ b i).φ (N.ed b i q)) =
    (Q.C b i).c (N.ed b i q) • B.ev hℓ m (N.ed b i q) x (X.ds (Φ b i).φ (N.ed b i q)) + (1 / 2 : ℝ) • (Q.C b i).χ.χ (N.ed b i q) • (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m by omega) (oth b (p i)) (pos b (R i) q)) := by
  obtain ⟨-, h2, h3⟩ := N.all_local Q 𝓔.isAt_F x p
  by_cases h : N.ed b i q ∈ tsupport (Q.C b i).χ.χ
  · refine (congrArg (fun f : E2 →L[ℝ] F => f _) (h2 b i _ h)).trans ?_
    rw [(𝓔.is b i).form₁, ← N.push_ed _ _ _ hq, ← (Φ b i).pushF_ds _ _ _ (ed_mem_U hq) (ed_notMem hq)]; rfl
  · refine (congrArg (fun f : E2 →L[ℝ] F => f _) (h3 _ fun b' i' => ed_notMem_supp Q hq h)).trans ?_
    rw [(Q.C b i).off _ h, (Q.C b i).chi_zero h, one_smul, zero_smul, smul_zero, add_zero]

include N in
/-- Away from the punctures of the pairs the form does not change. -/
theorem NeckExs.ev_allF_off (x p) {y : X.S} (hy : ∀ b i, y ∉ cap (Φ b i) (R i - 6)) : B.ev hℓ m y (𝓔.allF (x, p)).1 = B.ev hℓ m y x :=
  (N.all_local Q 𝓔.isAt_F x p).2.2 y fun b i h => hy b i (cap_anti (by linarith) (Q.supp b i h))

include N in
/-- The values of the exchange on the cylinders. -/
theorem NeckExs.val_allF (x p) (b : Bool) (i : Fin n) (q : ℝ × ℝ) : Mdl.val (show 2 ≤ ℓ + m by omega) (oth b ((𝓔.allF (x, p)).2 i)) q = (Q.C b i).cc q • Mdl.val (show 2 ≤ ℓ + m by omega) (oth b (p i)) q
    - Frame.rd (Φ b i).φ (fun y => (2 * (Q.C b i).χ.χ y) • (Φ b i).Λ' y (B.ev hℓ m y x (X.ds (Φ b i).φ y))) q := by
  have h := (N.all_local Q 𝓔.isAt_F x p).1 i
  rw [show (𝓔.allF (x, p)).2 i = _ from h]
  cases b
  · exact (𝓔.is false i).form₂ _ q
  · exact (𝓔.is true i).form₂ _ q

/-! ## 2. The gluing map after the exchanges -/

/-- The two functions on the cylinders, in the coordinate of the neck, with the sign of `∂_s`. -/
lemma val_cylF {k : ℕ} (hk : 2 ≤ k) {i : Fin n} (w : Mdl.Sp (V i) k (hδ i) × Mdl.Sp (V i) k (hδ i)) (b : Bool) (q : ℝ × ℝ) : Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (w.2, reflE' _ k (hδ i) w.1))) q = sg b • Mdl.val hk (oth b w) (pos b (R i) q) := by
  cases b
  · refine (val_B hk (R i) (w.2, reflE' _ k (hδ i) w.1) q).2.trans ((val_reflE' hk w.1 _).trans (Eq.trans ?_ (neg_one_smul ℝ _).symm))
    refine congrArg (fun p => -Mdl.val hk w.1 p) (Prod.ext ?_ rfl)
    change -(q.1 - R i) = R i - q.1; ring
  · exact (val_B hk (R i) (w.2, reflE' _ k (hδ i) w.1) q).1.trans (one_smul ℝ _).symm

variable {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) (eδ : ∀ b i, W.w m (Φ b i).x = δ i)

/-- The form, read in the neck. -/
theorem NeckExs.val_neckF (x p) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (hq : R i - 4 < (pos b (R i) q).1) :
    Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (𝓔.allF (x, p)).1))) q = Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) ((p i).2, reflE' _ (ℓ + m) (hδ i) (p i).1))) q := by
  have h6 : R i - 6 < (pos b (R i) q).1 := by linarith
  obtain ⟨c1, c2⟩ := cut_ed (N := N) Q hq
  rw [val_cylF, N.val_nz hδ hℓ eδ b i _ h6, NeckExs.ev_allF N 𝓔 x p b i h6, c1, c2, zero_smul, one_smul, zero_add, map_smul, N.frame_inv h6, smul_smul (2 : ℝ), mul_one_div_cancel two_ne_zero, one_smul]

/-- **The anti-glued part of the gluing map after the exchanges** is the one of the cylinders. -/
theorem NeckExs.anti_F (x p) (i : Fin n) : (N.ntF hδ hℓ eδ hM i (𝓔.allF (x, p)).1).2 = (capHat _ (ℓ + m) (hδ i) hM (reflE' _ (ℓ + m) (hδ i)) (R i) (p i)).2 := by
  have hk : 2 ≤ ℓ + m := by omega
  refine Mdl.val_injective hk fun q => ?_
  change Mdl.val hk (mulM _ _ (hδ i) hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (𝓔.allF (x, p)).1))).2 q = Mdl.val hk (mulM _ _ (hδ i) hM (SFT.Orientation.B _ _ (hδ i) (R i) ((p i).2, reflE' _ (ℓ + m) (hδ i) (p i).1))).2 q
  rw [(val_mulM hk hM _ q).2, (val_mulM hk hM _ q).2]
  congr 1
  · by_cases hq : q.1 < 3
    · exact congrArg _ (NeckExs.val_neckF N 𝓔 eδ x p (b := false) (by have h3 : R i - 3 < (pos false (R i) q).1 := (pos_bd'.2 rfl).2 hq; linarith))
    · rw [fc_right hM (by linarith), zero_smul, zero_smul]
  · by_cases hq : -3 < q.1
    · exact congrArg _ (NeckExs.val_neckF N 𝓔 eδ x p (b := true) (by have h3 : R i - 3 < (pos true (R i) q).1 := (pos_bd'.1 rfl).2 hq; linarith))
    · rw [fs_left hM (by linarith), zero_smul, zero_smul]

/-- The glued part in the middle of the neck is the one of the cylinders. -/
theorem NeckExs.mid_F (x p) (i : Fin n) {q : ℝ × ℝ} (hq : |q.1| < 3) : Mdl.val (show 2 ≤ ℓ + m by omega) (N.ntF hδ hℓ eδ hM i (𝓔.allF (x, p)).1).1 q = Mdl.val (show 2 ≤ ℓ + m by omega) (capHat _ (ℓ + m) (hδ i) hM (reflE' _ (ℓ + m) (hδ i)) (R i) (p i)).1 q := by
  have hk : 2 ≤ ℓ + m := by omega
  change Mdl.val hk (mulM _ _ (hδ i) hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (𝓔.allF (x, p)).1))).1 q = Mdl.val hk (mulM _ _ (hδ i) hM (SFT.Orientation.B _ _ (hδ i) (R i) ((p i).2, reflE' _ (ℓ + m) (hδ i) (p i).1))).1 q
  rw [(val_mulM hk hM _ q).1, (val_mulM hk hM _ q).1]
  refine congrArg₂ (· + ·) (congrArg _ (NeckExs.val_neckF N 𝓔 eδ x p (b := true) ?_)) (congrArg _ (NeckExs.val_neckF N 𝓔 eδ x p (b := false) ?_))
  · have h3 : R i - 3 < (pos true (R i) q).1 := (pos_bd'.1 rfl).2 (abs_lt.1 hq).1
    linarith
  · have h3 : R i - 3 < (pos false (R i) q).1 := (pos_bd'.2 rfl).2 (abs_lt.1 hq).2
    linarith

/-- The glued part of the cylinders away from the middle of the neck. -/
lemma val_capHat {k : ℕ} (hk : 2 ≤ k) {i : Fin n} (w : Mdl.Sp (V i) k (hδ i) × Mdl.Sp (V i) k (hδ i)) {b : Bool} {q : ℝ × ℝ} (hq : (pos b (R i) q).1 < R i - 1) :
    Mdl.val hk (capHat _ k (hδ i) hM (reflE' _ k (hδ i)) (R i) w).1 q = sg b • Mdl.val hk (oth b w) (pos b (R i) q) :=
  (mulM_side (i := i) (R := R) hM hk (SFT.Orientation.B _ _ (hδ i) (R i) (w.2, reflE' _ k (hδ i) w.1)) hq).trans (val_cylF hk w b q)

variable {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ} (hT : N.GlueF hδ hℓ eδ hM T')

/-- The value of the glued form on the sides of the necks. -/
theorem NeckExs.glueF_side (x p) {b : Bool} {i : Fin n} {q : ℝ × ℝ} (h1 : R i - 6 < (pos b (R i) q).1) (h2 : (pos b (R i) q).1 < R i - 1) :
    sg b • B.ev hℓ m (N.ed b i q) (𝓔.allF (x, p)).1 (X.ds (Φ b i).φ (N.ed b i q)) = (Q.C b i).c (N.ed b i q) • sg b • B.ev hℓ m (N.ed b i q) x (X.ds (Φ b i).φ (N.ed b i q)) +
      (1 / 2 : ℝ) • (Q.C b i).χ.χ (N.ed b i q) • (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m by omega) (capHat _ (ℓ + m) (hδ i) hM (reflE' _ (ℓ + m) (hδ i)) (R i) (p i)).1 q) := by
  rw [NeckExs.ev_allF N 𝓔 x p b i h1, val_capHat hM _ (p i) h2, map_smul]
  module

include hT in
/-- **The values of the glued form** after the exchanges depend only on the form and on the glued parts of the cylinders: if these are related by `r_y` for two pairs, the glued forms are. -/
theorem NeckExs.glueF_rel (r : X'.S → F →L[ℝ] F) (hr : ∀ y, y ∉ W'.pts → ∀ v, r y (B'.K y v) = B'.K y (r y v)) {x p x' p'} (h1 : ∀ y ∈ a.τ.source, y ∉ W'.pts → B.ev hℓ m (a.τ y) x' = r y ∘L B.ev hℓ m (a.τ y) x)
    (h2 : ∀ i q, |q.1| < 6 → N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m by omega) (capHat _ (ℓ + m) (hδ i) hM (reflE' _ (ℓ + m) (hδ i)) (R i) (p' i)).1 q) = r (N.pt i q) (N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m by omega) (capHat _ (ℓ + m) (hδ i) hM (reflE' _ (ℓ + m) (hδ i)) (R i) (p i)).1 q)))
    {y : X'.S} (hy : y ∉ W'.pts) : B'.ev hℓ m y (T' (𝓔.allF (x', p')).1).1 = r y ∘L B'.ev hℓ m y (T' (𝓔.allF (x, p)).1).1 := by
  have an := fun z => (B'.ev_mem_forms (T' z).1).1.anti y hy
  have an' : ∀ z v, (r y ∘L B'.ev hℓ m y (T' z).1) (X'.j.J y v) = -B'.K y ((r y ∘L B'.ev hℓ m y (T' z).1) v) := fun z v => by
    change r y (B'.ev hℓ m y (T' z).1 (X'.j.J y v)) = -B'.K y (r y _)
    rw [an z v, map_neg, hr y hy]; rfl
  rcases N.cases_glued y with ⟨a1, a2⟩ | ⟨a1, b, i, q, a2, a3, a4⟩ | ⟨i, q, a1, rfl⟩
  · rw [hT.core _ _ a1, hT.core _ _ a1, NeckExs.ev_allF_off N 𝓔 _ _ a2, NeckExs.ev_allF_off N 𝓔 _ _ a2, h1 y a1 hy]; rfl
  · obtain ⟨c0, c1, c2⟩ := N.core b i q a3 a4
    have hq : |q.1| < 6 := by
      cases b
      · exact abs_lt.2 ⟨by linarith [(pos_bd.2 rfl).1 a4], (pos_bd'.2 rfl).1 a3⟩
      · exact abs_lt.2 ⟨(pos_bd'.1 rfl).1 a3, by linarith [(pos_bd.1 rfl).1 a4]⟩
    obtain rfl : y = N.pt i q := a.τ.injOn a1 c0 (a2.trans c1.symm)
    have g1 := h1 _ a1 hy
    have g2 := h2 i q hq
    rw [show N.Λ i (N.pt i q) = _ from c2] at g2
    refine ext_vs (pt_mem hq) (an _) (an' _) ?_
    change _ = r _ (B'.ev hℓ m _ _ _)
    rw [hT.core _ _ a1, hT.core _ _ a1]
    change B.ev hℓ m (a.τ (N.pt i q)) _ (a.D _ _) = r _ (B.ev hℓ m (a.τ (N.pt i q)) _ (a.D _ _))
    rw [D_vs hq a4]
    rw [a2] at g1 ⊢
    rw [map_smul, map_smul, NeckExs.glueF_side N 𝓔 hM x' p' a3 a4, NeckExs.glueF_side N 𝓔 hM x p a3 a4, g1, map_add, map_smul, map_smul, map_smul, map_smul]
    exact congrArg (fun w => _ + (1 / 2 : ℝ) • (Q.C b i).χ.χ (N.ed b i q) • w) g2
  · have hq : |q.1| < 6 := by linarith
    refine ext_vs (pt_mem hq) (an _) (an' _) (smul_right_injective F (two_ne_zero (α := ℝ)) ?_)
    change (2 : ℝ) • _ = (2 : ℝ) • r _ (B'.ev hℓ m _ _ _)
    rw [← map_smul (r _), hT.neck _ i q hq, hT.neck _ i q hq, NeckExs.mid_F N 𝓔 hM eδ x' p' i a1, NeckExs.mid_F N 𝓔 hM eδ x p i a1]
    exact h2 i q hq

include N in
/-- The functions on the cylinders after the exchanges. -/
theorem NeckExs.val_cylF' (x p) (b : Bool) (i : Fin n) (q : ℝ × ℝ) : Mdl.val (show 2 ≤ ℓ + m by omega) (oth b ((𝓔.allF (x, p)).2 i)) (pos b (R i) q) = (Q.C b i).cc (pos b (R i) q) • sg b • Mdl.val (show 2 ≤ ℓ + m by omega) (capHat _ (ℓ + m) (hδ i) hM (reflE' _ (ℓ + m) (hδ i)) (R i) (p i)).1 q
    - Frame.rd (Φ b i).φ (fun y => (2 * (Q.C b i).χ.χ y) • (Φ b i).Λ' y (B.ev hℓ m y x (X.ds (Φ b i).φ y))) (pos b (R i) q) := by
  rw [NeckExs.val_allF N 𝓔]
  by_cases hq : R i - 4 < (pos b (R i) q).1
  · rw [N.cc_neck Q hq, zero_smul, zero_smul]
  · rw [val_capHat hM _ (p i) (by linarith : (pos b (R i) q).1 < R i - 1), sg_sg]

include hT in
/-- **If the glued parts of the cylinders vanish**, the glued form and the functions on the cylinders vanish. -/
theorem NeckExs.glued_F (p) (h : ∀ i, (capHat _ (ℓ + m) (hδ i) hM (reflE' _ (ℓ + m) (hδ i)) (R i) (p i)).1 = 0) : (T' (𝓔.allF (0, p)).1).1 = 0 ∧ (𝓔.allF (0, p)).2 = 0 := by
  have hk : 2 ≤ ℓ + m := by omega
  have z : ∀ i (q : ℝ × ℝ), Mdl.val hk (0 : Mdl.Sp (V i) (ℓ + m) (hδ i)) q = 0 := fun i q => map_zero (Mdl.valL hk q)
  constructor
  · refine BunMap.ev_ext fun y hy v => ?_
    rw [NeckExs.glueF_rel N 𝓔 hM eδ hT (fun _ => 0) (fun _ _ _ => (map_zero _).symm) (x := 0) (p := p) (fun y _ _ => map_zero _) (fun i q _ => by rw [h i, z, map_zero]; rfl) hy, map_zero]; rfl
  · have key : ∀ b i, oth b ((𝓔.allF (0, p)).2 i) = 0 := fun b i => Mdl.val_injective hk fun q' => by
      obtain ⟨q, rfl⟩ := pos_surj b (R i) q'
      rw [NeckExs.val_cylF' N 𝓔 hM, h i, z, smul_zero, smul_zero, zero_sub, z, neg_eq_zero, Frame.rd]
      simp only [map_zero, ContinuousLinearMap.zero_apply, smul_zero, ite_self]
    exact funext fun i => Prod.ext (key false i) (key true i)

/-- The glued part of the cylinders is complex linear. -/
theorem capHat_pairJ {k : ℕ} (hk : 2 ≤ k) (i : Fin n) (w : Mdl.Sp (V i) k (hδ i) × Mdl.Sp (V i) k (hδ i)) :
    (capHat _ k (hδ i) hM (reflE' _ k (hδ i)) (R i) (pairJ J k hδ i w)).1 = Orientation.jN (J i) _ (hδ i) (capHat _ k (hδ i) hM (reflE' _ k (hδ i)) (R i) w).1 := by
  refine Mdl.val_injective hk fun q => ?_
  have e : ∀ b, Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) ((pairJ J k hδ i w).2, reflE' _ k (hδ i) (pairJ J k hδ i w).1))) q = (J i).J (Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (w.2, reflE' _ k (hδ i) w.1))) q) := fun b => by
    rw [val_cylF, val_cylF, val_oth_pairJ hk, map_smul]
  rw [val_jN]
  change Mdl.val hk (mulM _ _ (hδ i) hM _).1 q = (J i).J (Mdl.val hk (mulM _ _ (hδ i) hM _).1 q)
  rw [(val_mulM hk hM _ q).1, (val_mulM hk hM _ q).1, map_add, map_smul, map_smul]
  exact congrArg₂ (· + ·) (congrArg _ (e true)) (congrArg _ (e false))

include hT in
/-- **The glued form and the functions on the cylinders are complex linear.** -/
theorem NeckExs.complex_F (h : IsCxMatched B) (h' : IsCxMatched B') (x p) :
    (T' (𝓔.allF (formJ m h hℓ x, piJ (pairJ J (ℓ + m) hδ) p)).1).1 = formJ m h' hℓ (T' (𝓔.allF (x, p)).1).1 ∧ (𝓔.allF (formJ m h hℓ x, piJ (pairJ J (ℓ + m) hδ) p)).2 = piJ (pairJ J (ℓ + m) hδ) (𝓔.allF (x, p)).2 := by
  have hk : 2 ≤ ℓ + m := by omega
  constructor
  · refine BunMap.ev_ext fun y hy v => ?_
    rw [NeckExs.glueF_rel N 𝓔 hM eδ hT (fun y => B'.K y) (fun _ _ _ => rfl) (x := x) (p := p) (fun y h1 h2 => by rw [ev_formJ, a.K y h1 h2]) (fun i q hq => by
      change N.Λ i _ (Mdl.val hk (capHat _ (ℓ + m) (hδ i) hM _ (R i) (pairJ J (ℓ + m) hδ i (p i))).1 q) = _
      rw [capHat_pairJ hM hk, val_jN, N.cplx i _ (pt_mem hq)]) hy, ev_formJ]
  · have key : ∀ b i, oth b ((𝓔.allF (formJ m h hℓ x, piJ (pairJ J (ℓ + m) hδ) p)).2 i) = oth b (pairJ J (ℓ + m) hδ i ((𝓔.allF (x, p)).2 i)) := fun b i => Mdl.val_injective hk fun q' => by
      obtain ⟨q, rfl⟩ := pos_surj b (R i) q'
      have r1 := rd_K h N Q b i (fun y => B.ev hℓ m y x (X.ds (Φ b i).φ y)) (fun y => B.ev hℓ m y (formJ m h hℓ x) (X.ds (Φ b i).φ y)) (fun y hy => (B.ev_mem_forms x).1.proj hy _) (fun y _ => by rw [ev_formJ]; rfl) 2 (pos b (R i) q)
      have c : piJ (pairJ J (ℓ + m) hδ) p i = pairJ J (ℓ + m) hδ i (p i) := rfl
      rw [val_oth_pairJ hk, NeckExs.val_cylF' N 𝓔 hM, NeckExs.val_cylF' N 𝓔 hM, c, capHat_pairJ hM hk, val_jN, r1, map_sub, map_smul, map_smul]
    exact funext fun i => Prod.ext (key false i) (key true i)

end NeckSurf

end SFT.Orientation
