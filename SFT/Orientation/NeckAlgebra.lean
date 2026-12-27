import SFT.Orientation.NeckSupport
import SFT.Orientation.FillOps
import SFT.Orientation.FillPath
import SFT.Building.NeckPatching

/-!
# The algebra of the operators in the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3 and §22; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5 (for nodes).

In each long neck the filled operator contains two operators: `A = η' N_v ρ`, of order zero, and the change of the values `Q = η' Q_a ρ'`. They see only the middle part of the neck and the parts beyond it.

* `NeckAlgOne`, `neckAlg_of_one`: the properties of one neck, and all necks.
* `chg_congr`, `chg_off`, `ord_congr`, `ord_off`: `Q ξ` depends only on the values for `s ≥ R/2 - 3`, and is zero for `s ≤ R/2 - 1`; the same for `A`.
* **`exists_neckAlgOne`**, **`exists_neckAlg`**: all properties hold when the necks are long.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef IsCoefMat IsSymm IsLoopSmooth kerLoops SmLoop)
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff IsCutoff glLength glTwist)
open SFT.Glue SFT.Filler
open SFT.Orbit (vecE CRData)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. One neck and all necks -/

/-- **The algebraic properties of the operators in one neck.** -/
structure NeckAlgOne {X Y W E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : (X × W) →L[ℝ] Y) (e : X →L[ℝ] E) (e' : Y →L[ℝ] F) (r : E →L[ℝ] X) (r' : F →L[ℝ] Y) (φ : X →L[ℝ] X) (φ' : Y →L[ℝ] Y) (A : E →L[ℝ] F) (Q : F →L[ℝ] F) : Prop where
  idem : ∀ y, Q (Q y) = Q y
  range_Q : ∀ y, e' (r' (Q y)) = Q y
  range_A : ∀ v, e' (r' (A v)) = A v
  A_res : ∀ v, A (e (r v)) = A v
  A_cut : ∀ x, A (e (φ x)) = A (e x)
  cut_A : ∀ v, φ' (r' (A v)) = r' (A v)
  Q_cut : ∀ y, Q (e' (φ' y)) = Q (e' y)
  cut_Q : ∀ y, φ' (r' (Q y)) = r' (Q y)
  Q_col : ∀ w, Q (e' (D (0, w))) = 0
  Q_model : ∀ x, Q (e' (D (φ x, 0))) = Q (e' (D (x, 0)))

/-- The properties of all necks from those of each neck, if different necks do not see each other. -/
theorem neckAlg_of_one {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : ∀ n, (X n × W n) →L[ℝ] Y n} {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F}
    {r : ∀ n, E →L[ℝ] X n} {r' : ∀ n, F →L[ℝ] Y n} {φ : ∀ n, X n →L[ℝ] X n} {φ' : ∀ n, Y n →L[ℝ] Y n} {A : 𝒩 → E →L[ℝ] F} {Q : 𝒩 → F →L[ℝ] F} (h : ∀ n, NeckAlgOne (D n) (e n) (e' n) (r n) (r' n) (φ n) (φ' n) (A n) (Q n))
    (hQA : ∀ n m, n ≠ m → ∀ v, Q n (A m v) = 0) : NeckAlg D e e' r r' φ φ' A Q where
  idem n := (h n).idem
  range_Q n := (h n).range_Q
  range_A n := (h n).range_A
  Q_A := hQA
  A_res n := (h n).A_res
  A_cut n := (h n).A_cut
  cut_A n := (h n).cut_A
  Q_cut n := (h n).Q_cut
  cut_Q n := (h n).cut_Q
  Q_col n := (h n).Q_col
  Q_model n := (h n).Q_model

/-! ## 2. The supports of the two operators -/

section Main

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] (𝒮 : NeckSystem B A 𝒩 ι) {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (n : 𝒩) (M : NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (m) in
/-- **The change of the values on the surface**, `η' Q_a ρ'`. -/
def chgS (a : ℂ) : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m := M.η' m ∘L chgOp (𝒮.h0 n) (𝒮.hmono n) hβ a m ∘L M.ρ' m

section Chg

variable {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4)

include ha ha' in
/-- `Q ξ` depends only on the values of `ξ` for `s ≥ R/2 - 3`. -/
theorem chg_congr (hL : 6 ≤ glLength a) {ξ ξ' : (B.sp ℓ hℓ) m} (h : ∀ b (p : ℝ × ℝ), 0 < p.1 → glLength a / 2 - 3 ≤ p.1 → B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) ξ = B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) ξ') : chgS 𝒮 m n M hβ a ξ = chgS 𝒮 m n M hβ a ξ' := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨f, h1, h2⟩ := M.ρ'_spec m hk (ξ - ξ')
  have h3 : chgOp (𝒮.h0 n) (𝒮.hmono n) hβ a m (M.ρ' m (ξ - ξ')) = 0 := chgOp_eq_zero hβ hk ha ha' hL h1 fun b y hy hy' => by
    rw [h2 b y hy, map_sub, h b y hy hy', sub_self, _root_.zero_apply, map_zero, smul_zero]
  rw [← sub_eq_zero, ← map_sub]
  change M.η' m (chgOp (𝒮.h0 n) (𝒮.hmono n) hβ a m (M.ρ' m (ξ - ξ'))) = 0
  rw [h3, map_zero]

include ha ha' in
/-- `Q ξ` is zero for `s ≤ R/2 - 1` and off the discs. -/
theorem chg_off (ξ : (B.sp ℓ hℓ) m) : (∀ b (p : ℝ × ℝ), 0 < p.1 → p.1 ≤ glLength a / 2 - 1 → B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) (chgS 𝒮 m n M hβ a ξ) = 0) ∧ ∀ y ∉ W.pts, (𝒮.𝓔 n).Off y → B.ev hℓ m y (chgS 𝒮 m n M hβ a ξ) = 0 := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨g, hg⟩ := SFT.Filler.exists_isRep_one hk (chgOp (𝒮.h0 n) (𝒮.hmono n) hβ a m (M.ρ' m ξ))
  obtain ⟨h1, h2⟩ := M.η'_spec m hk _ g hg
  refine ⟨fun b p hp hp' => ?_, h2⟩
  refine (𝒮.form_eq_at n (w' := 0) b hp ((h1 b p hp).trans ?_)).trans (map_zero _)
  rw [chgOp_near hβ hk ha ha' hg b hp hp', map_zero, smul_zero, map_zero, _root_.zero_apply]

include ha' in
/-- **`Q` is a projection** if the neck is long. -/
theorem chg_idem (ha : a ≠ 0) (hL : 6 ≤ glLength a) (hs : (𝒮.𝒯 n).s₀ + 5 ≤ glLength a / 2) (ξ : (B.sp ℓ hℓ) m) : chgS 𝒮 m n M hβ a (chgS 𝒮 m n M hβ a ξ) = chgS 𝒮 m n M hβ a ξ := by
  have hk : 2 ≤ ℓ + m := by omega
  set x := chgOp (𝒮.h0 n) (𝒮.hmono n) hβ a m (M.ρ' m ξ) with hx
  have h1 : chgOp (𝒮.h0 n) (𝒮.hmono n) hβ a m (M.ρ' m (M.η' m x)) = chgOp (𝒮.h0 n) (𝒮.hmono n) hβ a m x := by
    obtain ⟨f, hf⟩ := SFT.Filler.exists_isRep_one hk x
    have h2 := hf.lin (NeckSystem.isMulOp_ρη' M m hk x f hf) (-1)
    rw [← sub_eq_zero, ← map_sub]
    refine chgOp_eq_zero hβ hk ha ha' hL (f := fun b y => (-1 : ℝ) • f b y + ((𝒮.𝒯 n).κ y.1 * (𝒮.𝒯 n).κ y.1) • f b y) ?_ fun b y _ hy => ?_
    · have e : M.ρ' m (M.η' m x) - x = (-1 : ℝ) • x + M.ρ' m (M.η' m x) := by rw [neg_one_smul, sub_eq_add_neg, add_comm]
      rw [e]; exact h2
    · rw [(𝒮.𝒯 n).κ_one (by linarith)]; module
  change M.η' m (chgOp (𝒮.h0 n) (𝒮.hmono n) hβ a m (M.ρ' m (M.η' m x))) = M.η' m x
  rw [h1, hx, chgOp_idem (𝒮.h0 n) (𝒮.hmono n) hβ ha']

end Chg

variable {κ P' : Type} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] (N : NeckData P' (Option ι) κ) (Dx Dy : CRData P' ι) (h0 : 0 < 𝒮.δ n 0)

variable (m) in
/-- **The operator of order zero on the surface**, `η' N_v ρ`. -/
def ordS (v : P') : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m := M.η' m ∘L neckN N Dx Dy hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ v m ∘L M.ρ m

variable {N Dx Dy} {τ : ℝ} (hC : IsCRNeck N Dx Dy τ) (hc : IsNeckCoef N Dx) {v : P'} (hv : v ∈ N.D ∩ N.C) (ha : N.a v ≠ 0)

include hC hc hv ha in
/-- `A h` depends only on the values of `h` for `|s - R/2| < 1`. -/
theorem ord_congr {h h' : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (e : ∀ b (p : ℝ × ℝ), 0 < p.1 → |p.1 - glLength (N.a v) / 2| < 1 →
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar ((𝒮.𝓔 n).φ b) p) h = sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar ((𝒮.𝓔 n).φ b) p) h') : ordS 𝒮 m n M hβ N Dx Dy h0 v h = ordS 𝒮 m n M hβ N Dx Dy h0 v h' := by
  obtain ⟨f, h1, h2⟩ := M.ρ_spec m (by omega) (h - h')
  have h3 : neckN N Dx Dy hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ v m (M.ρ m (h - h')) = 0 := neckN_eq_zero hℓ hβ hC hc hv ha h1 fun b y hy hy' => by
    rw [h2 b y hy, map_sub, e b y hy hy', sub_self, map_zero, smul_zero]
  rw [← sub_eq_zero, ← map_sub]
  change M.η' m (neckN N Dx Dy hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ v m (M.ρ m (h - h'))) = 0
  rw [h3, map_zero]

include hC hc hv ha in
/-- `A h` is zero for `|s - R/2| ≥ 1` and off the discs. -/
theorem ord_off (h : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) :
    (∀ b (p : ℝ × ℝ), 0 < p.1 → p.1 ≤ glLength (N.a v) / 2 - 1 → B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) (ordS 𝒮 m n M hβ N Dx Dy h0 v h) = 0) ∧ ∀ y ∉ W.pts, (𝒮.𝓔 n).Off y → B.ev hℓ m y (ordS 𝒮 m n M hβ N Dx Dy h0 v h) = 0 := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨g, hg⟩ := SFT.Filler.exists_isRep_one hk (neckN N Dx Dy hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ v m (M.ρ m h))
  obtain ⟨h1, h2⟩ := M.η'_spec m hk _ g hg
  refine ⟨fun b p hp hp' => ?_, h2⟩
  refine (𝒮.form_eq_at n (w' := 0) b hp ((h1 b p hp).trans ?_)).trans (map_zero _)
  rw [neckN_near hℓ hβ hC hc hv ha hg b hp (le_abs.2 (Or.inr (by linarith))), map_zero, smul_zero, map_zero, _root_.zero_apply]

/-! ## 3. The restrictions and the extensions in the neck -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} (T : PairFrame B A J₀ ((𝒮.𝓔 n).x true) ((𝒮.𝓔 n).x false) ((𝒮.𝓔 n).φ true) ((𝒮.𝓔 n).φ false)) [FiniteDimensional ℝ (kerLoops J₀ T.S.1)]
  {C₁ : T.Φ₁.EndCut} {C₂ : T.Φ₂.EndCut} (c₁ : C₁.χ.χ T.Φ₁.x = 1) (c₂ : C₂.χ.χ T.Φ₂.x = 1) {d : ℝ} {hd : 0 ≤ d}
  (T₁ : EndTriple T.Φ₁ C₁ hB hℓ m hd) (T₂ : EndTriple T.Φ₂ C₂ hB hℓ m hd) (Q₁ : EndRes T.Φ₁ C₁ hℓ m hd) (Q₂ : EndRes T.Φ₂ C₂ hℓ m hd)

omit [FiniteDimensional ℝ (kerLoops J₀ T.S.1)] in
include c₁ c₂ in
/-- **`e' r' ξ = ξ`** for the forms which are zero except in the neck. -/
theorem exists_range : ∃ L : ℝ, ∀ R, L ≤ R → ∀ ξ : (B.sp ℓ hℓ) m, (∀ b (p : ℝ × ℝ), 0 < p.1 → p.1 ≤ R - 1 → B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) ξ = 0) → (∀ y ∉ W.pts, (𝒮.𝓔 n).Off y → B.ev hℓ m y ξ = 0) →
    T₁.pairF T₂ (Q₁.pairQ Q₂ ξ) = ξ ∧ cutE (finrank ℝ V) (ℓ + m) hd isEndCut_endCut R (Q₁.pairQ Q₂ ξ) = Q₁.pairQ Q₂ ξ := by
  have hk : 2 ≤ ℓ + m := by omega
  have x1 : T.Φ₁.x ∈ W.pts := by rw [T.at₁]; exact (𝒮.𝓔 n).mem true
  have x2 : T.Φ₂.x ∈ W.pts := by rw [T.at₂]; exact (𝒮.𝓔 n).mem false
  have ne : T.Φ₁.x ≠ T.Φ₂.x := by rw [T.at₁, T.at₂]; exact pairEnds_ne
  have pol₁ : ∀ p, X.polar T.Φ₁.φ p = X.polar ((𝒮.𝓔 n).φ true) (p.1, p.2 + T.ϑ₁) := fun p => by rw [T.chart₁, polar_rotChart]
  have pol₂ : ∀ p, X.polar T.Φ₂.φ p = X.polar ((𝒮.𝓔 n).φ false) (p.1, p.2 + T.ϑ₂) := fun p => by rw [T.chart₂, polar_rotChart]
  obtain ⟨s, hs⟩ := exists_cut_one c₁ c₂ x1 x2 ne
  refine ⟨s + 1, fun R hR ξ h1 h2 => ⟨EndSystem.EndBundle.ev_inj (B := B) fun y => ?_, ?_⟩⟩
  · rw [ev_pairF_pairQ]
    by_cases hy : y ∈ W.pts
    · rw [ev_of_pt hy, smul_zero]
    rcases (𝒮.𝓔 n).cases_pt y with hO | ⟨b, p, hp, rfl⟩
    · rw [h2 y hy hO, smul_zero]
    rcases le_or_gt p.1 (R - 1) with h | h
    · rw [h1 b p hp h, smul_zero]
    have e : C₁.χ.χ (X.polar ((𝒮.𝓔 n).φ b) p) * C₁.χ.χ (X.polar ((𝒮.𝓔 n).φ b) p) + C₂.χ.χ (X.polar ((𝒮.𝓔 n).φ b) p) * C₂.χ.χ (X.polar ((𝒮.𝓔 n).φ b) p) = 1 := by
      cases b
      · have h3 := (hs (p.1, p.2 - T.ϑ₂) (by change s ≤ p.1; linarith)).2
        rw [pol₂] at h3
        simp only [sub_add_cancel] at h3
        rw [h3.1, image_eq_zero_of_notMem_tsupport h3.2]; ring
      · have h3 := (hs (p.1, p.2 - T.ϑ₁) (by change s ≤ p.1; linarith)).1
        rw [pol₁] at h3
        simp only [sub_add_cancel] at h3
        rw [h3.1, image_eq_zero_of_notMem_tsupport h3.2]; ring
    rw [e, one_smul]
  · refine Prod.ext (Mdl.val_injective (V := V) hk fun p => ?_) (Mdl.val_injective (V := V) hk fun p => ?_)
    · rw [(val_cutE isEndCut_endCut hk R _ p).1]
      rcases le_or_gt (-4) (p.1 - R) with h | h
      · rw [endCut₁_one h, one_smul]
      · have : Mdl.val (V := V) hk (Q₁.pairQ Q₂ ξ).1 p = 0 := Q₁.val_q_zero fun h0 => by
          rw [pol₁, h1 true (p.1, p.2 + T.ϑ₁) h0 (by change p.1 ≤ _; linarith), _root_.zero_apply]
        rw [this, smul_zero]
    · rw [(val_cutE isEndCut_endCut hk R _ p).2]
      rcases le_or_gt (p.1 + R) 4 with h | h
      · rw [endCut₂_one h, one_smul]
      · have h3 : Mdl.val hk (Q₂.q ξ) (-p) = 0 := Q₂.val_q_zero fun h0 => by
          rw [pol₂, h1 false ((-p).1, (-p).2 + T.ϑ₂) h0 (by change -p.1 ≤ _; linarith), _root_.zero_apply]
        have h4 : Mdl.val (V := V) hk (Q₁.pairQ Q₂ ξ).2 p = 0 := by
          change Mdl.valL hk p (-(reflN _ _ hd (Q₂.q ξ))) = 0
          rw [map_neg, neg_eq_zero]
          exact (val_reflN hk _ p).trans h3
        rw [h4, smul_zero]

include hC hc c₁ c₂ in
/-- **All algebraic properties hold for a long neck.** -/
theorem exists_neckAlgOne : ∃ L : ℝ, ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → L ≤ glLength (N.a v) / 2 → NeckAlgOne (modL (J := J₀) (Mdl.bas V) (ℓ + m) hd T.S.2.1 T.S.2.2) (T₁.pairE T₂) (T₁.pairF T₂) (T₁.pairR T₂) (Q₁.pairQ Q₂)
    (cutE (finrank ℝ V) (ℓ + m + 1) hd isEndCut_endCut (glLength (N.a v) / 2)) (cutE (finrank ℝ V) (ℓ + m) hd isEndCut_endCut (glLength (N.a v) / 2)) (ordS 𝒮 m n M hβ N Dx Dy h0 v) (chgS 𝒮 m n M hβ (N.a v)) := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  have x1 : T.Φ₁.x ∈ W.pts := by rw [T.at₁]; exact (𝒮.𝓔 n).mem true
  have x2 : T.Φ₂.x ∈ W.pts := by rw [T.at₂]; exact (𝒮.𝓔 n).mem false
  have ne : T.Φ₁.x ≠ T.Φ₂.x := by rw [T.at₁, T.at₂]; exact pairEnds_ne
  have pol₁ : ∀ p : ℝ × ℝ, X.polar ((𝒮.𝓔 n).φ true) p = X.polar T.Φ₁.φ (p.1, p.2 - T.ϑ₁) := fun p => by rw [T.chart₁, polar_rotChart]; simp
  have pol₂ : ∀ p : ℝ × ℝ, X.polar ((𝒮.𝓔 n).φ false) p = X.polar T.Φ₂.φ (p.1, p.2 - T.ϑ₂) := fun p => by rw [T.chart₂, polar_rotChart]; simp
  obtain ⟨s₁, hs₁⟩ := sev_pairE T c₁ c₂ T₁ T₂
  obtain ⟨s₂, hs₂⟩ := ev_pairF T₁ T₂ c₁ c₂ x1 x2 ne
  obtain ⟨s₃, hs₃⟩ := exists_cut_one c₁ c₂ x1 x2 ne
  obtain ⟨L, hL⟩ := exists_range 𝒮 n T c₁ c₂ T₁ T₂ Q₁ Q₂
  refine ⟨max (max (s₁ + 3) (s₂ + 3)) (max (max (s₃ + 3) L) (max ((𝒮.𝒯 n).s₀ + 5) 6)), fun v hv ha hLv => ?_⟩
  simp only [max_le_iff] at hLv
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩, l5, l6⟩ := hLv
  have ha' : ‖N.a v‖ < 1 / 4 := N.small v hv.1
  set R := glLength (N.a v) / 2 with hR
  have h6 : 6 ≤ glLength (N.a v) := by linarith
  have rQ := fun ξ => hL R l4 _ (chg_off (m := m) 𝒮 n M hβ ha ha' ξ).1 (chg_off (m := m) 𝒮 n M hβ ha ha' ξ).2
  have rA := fun h => hL R l4 _ (ord_off (m := m) 𝒮 n M hβ h0 hC hc hv ha h).1 (ord_off (m := m) 𝒮 n M hβ h0 hC hc hv ha h).2
  -- two pairs with the same values near the middle have the same change
  have Qw : ∀ w w' : P (finrank ℝ V) (ℓ + m) hd, (∀ p : ℝ × ℝ, R - 3 ≤ p.1 → Mdl.val (V := V) hk w.1 p = Mdl.val (V := V) hk w'.1 p) → (∀ p : ℝ × ℝ, p.1 ≤ -(R - 3) → Mdl.val (V := V) hk w.2 p = Mdl.val (V := V) hk w'.2 p) →
      chgS 𝒮 m n M hβ (N.a v) (T₁.pairF T₂ w) = chgS 𝒮 m n M hβ (N.a v) (T₁.pairF T₂ w') := fun w w' h1 h2 => chg_congr 𝒮 n M hβ ha ha' h6 fun b p _ hp => by
    cases b
    · rw [pol₂, (hs₂ w _ (by change s₂ ≤ p.1; linarith)).2, (hs₂ w' _ (by change s₂ ≤ p.1; linarith)).2, h2 _ (by change -p.1 ≤ _; linarith)]
    · rw [pol₁, (hs₂ w _ (by change s₂ ≤ p.1; linarith)).1, (hs₂ w' _ (by change s₂ ≤ p.1; linarith)).1, h1 _ (by change _ ≤ p.1; linarith)]
  have cut1 : ∀ {k : ℕ} (hk : 2 ≤ k) (u : P (finrank ℝ V) k hd) (p : ℝ × ℝ), R - 4 ≤ p.1 → Mdl.val (V := V) hk (cutE (finrank ℝ V) k hd isEndCut_endCut R u).1 p = Mdl.val (V := V) hk u.1 p := fun hk u p hp => by
    rw [(val_cutE isEndCut_endCut hk R u p).1, endCut₁_one (by linarith), one_smul]
  have cut2 : ∀ {k : ℕ} (hk : 2 ≤ k) (u : P (finrank ℝ V) k hd) (p : ℝ × ℝ), p.1 ≤ -(R - 4) → Mdl.val (V := V) hk (cutE (finrank ℝ V) k hd isEndCut_endCut R u).2 p = Mdl.val (V := V) hk u.2 p := fun hk u p hp => by
    rw [(val_cutE isEndCut_endCut hk R u p).2, endCut₂_one (by linarith), one_smul]
  have z1 : ∀ p, Mdl.val (V := V) hk (0 : P (finrank ℝ V) (ℓ + m) hd).1 p = 0 := fun p => map_zero (Mdl.valL hk p)
  have z2 : ∀ p, Mdl.val (V := V) hk (0 : P (finrank ℝ V) (ℓ + m) hd).2 p = 0 := fun p => map_zero (Mdl.valL hk p)
  refine ⟨chg_idem 𝒮 n M hβ ha' ha h6 l5, fun y => (rQ y).1, fun h => (rA h).1, fun h => ?_, fun x => ?_, fun h => (rA h).2, fun w => ?_, fun y => (rQ y).2, fun w => ?_, fun x => ?_⟩
  · refine ord_congr 𝒮 n M hβ h0 hC hc hv ha fun b p hp hp' => ?_
    have h3 := (abs_lt.1 hp').1
    rw [sev_pairE_pairR T₁ T₂ h (((𝒮.𝓔 n).disk b).polar_notMem hp.le)]
    cases b
    · have h4 := (hs₃ (p.1, p.2 - T.ϑ₂) (by change s₃ ≤ p.1; linarith)).2
      rw [pol₂, h4.1, image_eq_zero_of_notMem_tsupport h4.2]; simp
    · have h4 := (hs₃ (p.1, p.2 - T.ϑ₁) (by change s₃ ≤ p.1; linarith)).1
      rw [pol₁, h4.1, image_eq_zero_of_notMem_tsupport h4.2]; simp
  · refine ord_congr 𝒮 n M hβ h0 hC hc hv ha fun b p hp hp' => ?_
    have h3 := (abs_lt.1 hp').1
    cases b
    · rw [pol₂, (hs₁ _ _ (by change s₁ ≤ p.1; linarith)).2, (hs₁ x _ (by change s₁ ≤ p.1; linarith)).2, cut2 hk1 x _ (by change -p.1 ≤ _; linarith)]
    · rw [pol₁, (hs₁ _ _ (by change s₁ ≤ p.1; linarith)).1, (hs₁ x _ (by change s₁ ≤ p.1; linarith)).1, cut1 hk1 x _ (by change _ ≤ p.1; linarith)]
  · exact Qw _ _ (fun p hp => cut1 hk w p (by linarith)) fun p hp => cut2 hk w p (by linarith)
  · refine (Qw _ 0 (fun p hp => ?_) fun p hp => ?_).trans (by rw [map_zero, map_zero])
    · rw [z1]
      exact (val_modL_local (hd := hd) hk hk1 le_rfl ((0, w) : CSp hd (finrank ℝ V) J₀ T.S.1 (ℓ + m + 1))).1 (fun q _ => map_zero (Mdl.valL hk1 q)) p (by linarith)
    · rw [z2]
      exact (val_modL_local (hd := hd) hk hk1 le_rfl ((0, w) : CSp hd (finrank ℝ V) J₀ T.S.1 (ℓ + m + 1))).2 (fun q _ => map_zero (Mdl.valL hk1 q)) p (by linarith)
  · set x' := cutE (finrank ℝ V) (ℓ + m + 1) hd isEndCut_endCut R x with hx'
    have e : modL (J := J₀) (Mdl.bas V) (ℓ + m) hd T.S.2.1 T.S.2.2 (x', 0) - modL (J := J₀) (Mdl.bas V) (ℓ + m) hd T.S.2.1 T.S.2.2 (x, 0) = modL (J := J₀) (Mdl.bas V) (ℓ + m) hd T.S.2.1 T.S.2.2 (x' - x, 0) := by
      rw [← map_sub]; congr 1; exact Prod.ext rfl (sub_zero _)
    have loc := val_modL_local (hd := hd) hk hk1 (show (1 : ℝ) ≤ R - 4 by linarith) ((x' - x, 0) : CSp hd (finrank ℝ V) J₀ T.S.1 (ℓ + m + 1))
    refine Qw _ _ (fun p hp => sub_eq_zero.1 ?_) fun p hp => sub_eq_zero.1 ?_
    · refine (map_sub (Mdl.valL hk p) _ _).symm.trans ((congrArg (fun w : P (finrank ℝ V) (ℓ + m) hd => Mdl.val (V := V) hk w.1 p) e).trans (loc.1 (fun q hq => ?_) p (by linarith)))
      exact (map_sub (Mdl.valL hk1 q) _ _).trans (sub_eq_zero.2 (cut1 hk1 x q hq.le))
    · refine (map_sub (Mdl.valL hk p) _ _).symm.trans ((congrArg (fun w : P (finrank ℝ V) (ℓ + m) hd => Mdl.val (V := V) hk w.2 p) e).trans (loc.2 (fun q hq => ?_) p (by linarith)))
      exact (map_sub (Mdl.valL hk1 q) _ _).trans (sub_eq_zero.2 (cut2 hk1 x q hq.le))

end Main

end SFT.Orientation
