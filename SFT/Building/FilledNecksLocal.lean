import SFT.Fredholm.NeckContracts
import SFT.Filler.ShearFill

/-!
# The filled operator of a neck is local away from the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.11.

The values of the filled operator `fillLvl` at `|s| > S` depend only on the values of `h = (h^x, h^y)` at `|s| > S`, if `S ≤ R/2 - 3`, `R` the length of the neck; without gluing there is no condition.  So the reading of a section on a neck may be changed near the boundary of the half-cylinders.

* `NearAt S x x'`: the pairs `x`, `x'` have the same values for `|s| > S`.
* `NearAt.rhoOp`, `NearAt.gluCut`, `NearAt.ctOp`, `NearAt.projOp`, `NearAt.crPair`, `NearAt.fillOp`: the operators in `fillLvl`.
* **`NearAt.fillLvl`**, **`fillLvl_eq_of_near`**: the filled operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.Comp51 SFT SFT.Fredholm
open SFT.Orbit (SobModel DerivPair CRData dpP dpN)

noncomputable section

namespace SFT.Filler

/-! ## 1. Functions which agree on an open set of `s` -/

section Model

variable {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {N : SobModel I F} {O : Set ℝ} {κ ι : Type} [Fintype ι] [Fintype κ]

/-- `w`, `w'` have the same values for `s ∈ O`. -/
def EqOnS (M : SobModel I E) (O : Set ℝ) {m : ℕ} (w w' : E m) : Prop := ∀ᵐ y ∂cyl, y.1 ∈ I → y.1 ∈ O → M.fn w y = M.fn w' y

lemma EqOnS.refl {m : ℕ} (w : E m) : EqOnS M O w w := Eventually.of_forall fun _ _ _ => rfl

lemma EqOnS.add {m : ℕ} {w w' v v' : E m} (h : EqOnS M O w w') (h' : EqOnS M O v v') : EqOnS M O (w + v) (w' + v') := by
  filter_upwards [h, h', SFT.Orbit.SobModel.fn_add (M := M) w v, SFT.Orbit.SobModel.fn_add (M := M) w' v'] with y e1 e2 e3 e4 hy hO
  rw [e3 hy, e4 hy, e1 hy hO, e2 hy hO]

lemma EqOnS.smul {m : ℕ} {w w' : E m} (h : EqOnS M O w w') (c : ℝ) : EqOnS M O (c • w) (c • w') := by
  filter_upwards [h, SFT.Orbit.SobModel.fn_smul (M := M) c w, SFT.Orbit.SobModel.fn_smul (M := M) c w'] with y e1 e3 e4 hy hO
  rw [e3 hy, e4 hy, e1 hy hO]

/-- The derivatives are local. -/
lemma EqOnS.deriv (h : DerivPair M N) (hO : IsOpen O) {m : ℕ} {w w' : E m} (hw : EqOnS M O w w') :
    EqOnS N O (h.ds m w) (h.ds m w') ∧ EqOnS N O (h.dt m w) (h.dt m w') ∧ EqOnS N O (h.incl m w) (h.incl m w') := by
  have h1 := SFT.Orbit.weakDeriv_local (h.isOpen.inter hO) (h.three_le m) (h.three_le m) (M.lift w) (M.lift w') (h.weak_dsT _) (h.weak_dtT _) (h.weak_dsT _) (h.weak_dtT _)
    (hw.mono fun y e hy => e hy.1 hy.2)
  have a := fun w : E m => SFT.Orbit.SobModel.fn_descOp (M := M) (N := N) (h.dsT m) (fun _ _ huv => (h.local_T _ _ huv).mono fun _ e hy => (e hy).1) w
  have b := fun w : E m => SFT.Orbit.SobModel.fn_descOp (M := M) (N := N) (h.dtT m) (fun _ _ huv => (h.local_T _ _ huv).mono fun _ e hy => (e hy).2) w
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1, a w, a w'] with y e1 e2 e3 hy hO
    exact (e2 hy).trans (((e1 ⟨hy, hO⟩).1).trans (e3 hy).symm)
  · filter_upwards [h1, b w, b w'] with y e1 e2 e3 hy hO
    exact (e2 hy).trans (((e1 ⟨hy, hO⟩).2).trans (e3 hy).symm)
  · filter_upwards [hw, h.fn_incl w, h.fn_incl w'] with y e1 e2 e3 hy hO
    rw [e2 hy, e3 hy, e1 hy hO]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Multiplication by loops of matrices. -/
lemma EqOnS.lvl (B : LoopMat P κ ι) (hk : ∀ m, 2 ≤ M.k m) (p : P) {m : ℕ} {w w' : ι → E m} (h : ∀ i, EqOnS M O (w i) (w' i)) (j : κ) : EqOnS M O (B.lvl M hk p m w j) (B.lvl M hk p m w' j) := by
  filter_upwards [B.fn_lvl M hk p m w j, B.fn_lvl M hk p m w' j, ae_all_iff.2 h] with y e1 e2 e3 hy hO
  rw [e1 hy, e2 hy]
  exact Finset.sum_congr rfl fun i _ => by rw [e3 i hy hO]

/-- The Cauchy–Riemann operators. -/
lemma EqOnS.crLvl (D : CRData P ι) (h : DerivPair M N) (hO : IsOpen O) (p : P) {m : ℕ} {w w' : Option ι → E m} (hw : ∀ i, EqOnS M O (w i) (w' i)) (i : Option ι) :
    EqOnS N O (D.crLvl h m (p, w) i) (D.crLvl h m (p, w') i) := by
  filter_upwards [D.vfn_crLvl h p w, D.vfn_crLvl h p w', ae_all_iff.2 hw, ae_all_iff.2 fun o => ((hw o).deriv h hO).1, ae_all_iff.2 fun o => ((hw o).deriv h hO).2.1] with y e1 e2 e3 e4 e5 hy hO
  have h1 := e1 hy
  have h2 := e2 hy
  have h3 : N.vfn (D.crLvl h m (p, w)) y = N.vfn (D.crLvl h m (p, w')) y := by
    rw [h1, h2]
    simp only [SobModel.vfn, e3 _ hy hO, e4 _ hy hO, e5 _ hy hO]
  exact congrFun ((SFT.Orbit.vecE ι).injective h3) i

/-- The operators `∂_s + J ∂_t + S`. -/
lemma EqOnS.dbarOp (J S : LoopMat P ι ι) (h : DerivPair M N) (hO : IsOpen O) (p : P) {m : ℕ} {w w' : ι → E m} (hw : ∀ i, EqOnS M O (w i) (w' i)) (i : ι) :
    EqOnS N O (dbarOp h J S p m w i) (dbarOp h J S p m w' i) := by
  have a := fun i => (hw i).deriv h hO
  have h1 := EqOnS.lvl J h.two_le p (fun i => (a i).2.1) i
  have h2 := EqOnS.lvl S h.two_le p (fun i => (a i).2.2) i
  exact (a i).1.add (h1.add h2)

end Model

/-! ## 2. Pairs with the same values for `|s| > S` -/

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {S : ℝ}

/-- **The pairs `x`, `x'` have the same values for `|s| > S`.** -/
def NearAt (S : ℝ) (x x' : (pairSc ℓ δ h0 hmono ι) m) : Prop :=
  (∀ i, EqOnS (SFT.Orbit.modP ℓ δ h0 hmono) (Ioi S) (x.1 i) (x'.1 i)) ∧ ∀ i, EqOnS (SFT.Orbit.modN ℓ δ h0 hmono) (Iio (-S)) (x.2 i) (x'.2 i)

lemma NearAt.refl (x : (pairSc ℓ δ h0 hmono ι) m) : NearAt S x x := ⟨fun _ => .refl _, fun _ => .refl _⟩

lemma NearAt.add {x x' y y' : (pairSc ℓ δ h0 hmono ι) m} (h : NearAt S x x') (h' : NearAt S y y') : NearAt S (x + y) (x' + y') := ⟨fun i => (h.1 i).add (h'.1 i), fun i => (h.2 i).add (h'.2 i)⟩

lemma NearAt.smul {x x' : (pairSc ℓ δ h0 hmono ι) m} (h : NearAt S x x') (c : ℝ) : NearAt S (c • x) (c • x') := ⟨fun i => (h.1 i).smul c, fun i => (h.2 i).smul c⟩

/-- In terms of the functions which represent the pairs. -/
theorem nearAt_pr (hk : 2 ≤ ℓ + m) (hS : 0 ≤ S) (u v u' v' : Cyl ℓ δ h0 hmono ι m) :
    NearAt S (pr m u v) (pr m u' v') ↔ (∀ i (y : ℝ × ℝ), S < y.1 → evC hk (u i) y = evC hk (u' i) y) ∧ ∀ i (y : ℝ × ℝ), y.1 < -S → evC hk (v i) y = evC hk (v' i) y := by
  have a : ∀ w : H (ℓ + m) (δ_nonneg δ h0 hmono m), ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → (SFT.Orbit.modP ℓ δ h0 hmono).fn (qPo ℓ δ h0 hmono m w) y = evC hk w y := fun w => by
    filter_upwards [((SFT.Orbit.modP ℓ δ h0 hmono).π_eq_iff _ _).1 ((SFT.Orbit.modP ℓ δ h0 hmono).π_lift (qPo ℓ δ h0 hmono m w)), evC_ae hk w] with y e1 e2 hy
    exact (e1 hy).trans e2
  have b : ∀ w : H (ℓ + m) (δ_nonneg δ h0 hmono m), ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn (qNo ℓ δ h0 hmono m w) y = evC hk w y := fun w => by
    filter_upwards [((SFT.Orbit.modN ℓ δ h0 hmono).π_eq_iff _ _).1 ((SFT.Orbit.modN ℓ δ h0 hmono).π_lift (qNo ℓ δ h0 hmono m w)), evC_ae hk w] with y e1 e2 hy
    exact (e1 hy).trans e2
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i y hy => eqOn_of_ae (J := Ioi S) isOpen_Ioi (continuous_evC hk _) (continuous_evC hk _) (evC_per hk _) (evC_per hk _) ?_ hy,
      fun i y hy => eqOn_of_ae (J := Iio (-S)) isOpen_Iio (continuous_evC hk _) (continuous_evC hk _) (evC_per hk _) (evC_per hk _) ?_ hy⟩
    · filter_upwards [h1 i, a (u i), a (u' i)] with y e1 e2 e3 hy
      have hy0 : y.1 ∈ Ioi (0 : ℝ) := lt_of_le_of_lt hS hy
      exact (e2 hy0).symm.trans ((e1 hy0 hy).trans (e3 hy0))
    · filter_upwards [h2 i, b (v i), b (v' i)] with y e1 e2 e3 hy
      have hy0 : y.1 ∈ Iio (0 : ℝ) := (mem_Iio.1 hy).trans_le (neg_nonpos.2 hS)
      exact (e2 hy0).symm.trans ((e1 hy0 hy).trans (e3 hy0))
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · filter_upwards [a (u i), a (u' i)] with y e2 e3 hy hO
      exact (e2 hy).trans ((h1 i y hO).trans (e3 hy).symm)
    · filter_upwards [b (v i), b (v' i)] with y e2 e3 hy hO
      exact (e2 hy).trans ((h2 i y hO).trans (e3 hy).symm)

/-- The values of the functions of two such pairs. -/
theorem NearAt.eq_rep {hk : 2 ≤ ℓ + m} {x x' : (pairSc ℓ δ h0 hmono (Option ι)) m} (h : NearAt S x x') (hS : 0 ≤ S) {f f' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f) (hf' : IsRep hk x' f')
    (b : Bool) {y : ℝ × ℝ} (hy : S < y.1) : f b y = f' b y := by
  obtain ⟨u, v, rfl, h1⟩ := hf.ex
  obtain ⟨u', v', rfl, h2⟩ := hf'.ex
  obtain ⟨k1, k2⟩ := (nearAt_pr hk hS u v u' v').1 h
  obtain ⟨a1, a2⟩ := h1 y (hS.trans_lt hy)
  obtain ⟨b1, b2⟩ := h2 y (hS.trans_lt hy)
  cases b
  · rw [a2, b2]; exact congrArg (SFT.Orbit.vecE ι) (funext fun o => k2 o _ (by simpa using hy))
  · rw [a1, b1]; exact congrArg (SFT.Orbit.vecE ι) (funext fun o => k1 o _ hy)

/-- The converse. -/
theorem nearAt_of_rep {hk : 2 ≤ ℓ + m} {x x' : (pairSc ℓ δ h0 hmono (Option ι)) m} (hS : 0 ≤ S) {f f' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f) (hf' : IsRep hk x' f')
    (h : ∀ b (y : ℝ × ℝ), S < y.1 → f b y = f' b y) : NearAt S x x' := by
  obtain ⟨u, v, rfl, h1⟩ := hf.ex
  obtain ⟨u', v', rfl, h2⟩ := hf'.ex
  refine (nearAt_pr hk hS u v u' v').2 ⟨fun i y hy => ?_, fun i y hy => ?_⟩
  · have e := h true y hy
    rw [(h1 y (hS.trans_lt hy)).1, (h2 y (hS.trans_lt hy)).1] at e
    exact congrFun ((SFT.Orbit.vecE ι).injective e) i
  · have hy' : S < (-y).1 := by simp only [Prod.fst_neg]; linarith
    have e := h false (-y) hy'
    rw [(h1 _ (hS.trans_lt hy')).2, (h2 _ (hS.trans_lt hy')).2, neg_neg] at e
    exact congrFun ((SFT.Orbit.vecE ι).injective e) i

/-- **The operators of the gluing**: the mixed terms occur only for `S < s < R - S`. -/
theorem IsGluOp.nearAt {hk : 2 ≤ ℓ + m} {A B A' B' : ℝ → ℝ} {R ϑ : ℝ} {T : (pairSc ℓ δ h0 hmono ι) m →L[ℝ] (pairSc ℓ δ h0 hmono ι) m} (hT : IsGluOp hk A B A' B' R ϑ T) (hS : 0 ≤ S)
    (hB : ∀ s, B s ≠ 0 → s < R - S) (hB' : ∀ s, B' s ≠ 0 → S - R < s) {x x' : (pairSc ℓ δ h0 hmono ι) m} (h : NearAt S x x') : NearAt S (T x) (T x') := by
  obtain ⟨u, v, rfl⟩ := exists_pr m x
  obtain ⟨u', v', rfl⟩ := exists_pr m x'
  obtain ⟨k1, k2⟩ := (nearAt_pr hk hS u v u' v').1 h
  obtain ⟨u₁, v₁, e1, f1, g1⟩ := hT u v
  obtain ⟨u₂, v₂, e2, f2, g2⟩ := hT u' v'
  rw [e1, e2]
  refine (nearAt_pr hk hS u₁ v₁ u₂ v₂).2 ⟨fun i y hy => ?_, fun i y hy => ?_⟩
  · rw [f1 i y (hS.trans_lt hy), f2 i y (hS.trans_lt hy), k1 i y hy]
    by_cases hb : B y.1 = 0
    · rw [hb, zero_mul, zero_mul]
    · rw [k2 i (y - (R, ϑ)) (by simp only [Prod.fst_sub]; linarith [hB _ hb])]
  · rw [g1 i y (by linarith), g2 i y (by linarith), k2 i y hy]
    by_cases hb : B' y.1 = 0
    · rw [hb, zero_mul, zero_mul]
    · rw [k1 i (y + (R, ϑ)) (by simp only [Prod.fst_add]; linarith [hB' _ hb])]

/-! ## 3. The operators of the gluing -/

section Ops

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : ‖a‖ < 1 / 4) (hS : 0 ≤ S) (hR : a ≠ 0 → S ≤ glLength a / 2 - 3)

include ha hS hR

lemma NearAt.rhoOp (hk : 2 ≤ ℓ + m) {x x' : (pairSc ℓ δ h0 hmono ι) m} (h : NearAt S x x') : NearAt S (rhoOp ℓ δ h0 hmono hβ a m x) (rhoOp ℓ δ h0 hmono hβ a m x') := by
  rcases eq_or_ne a 0 with rfl | h1
  · rwa [rhoOp_zero, rhoOp_zero]
  refine (isGluOp_rhoOp hk hβ h1 (ha.trans (by norm_num))).nearAt hS (fun s hs => ?_) (fun s hs => ?_) h
  · by_contra hn
    refine hs ?_
    rw [hβ.zero_of_ge (by linarith [hR h1]), mul_zero]
  · by_contra hn
    refine hs ?_
    rw [hβ.one_of_le _ (by linarith [hR h1]), sub_self, mul_zero, neg_zero]

lemma NearAt.block (hk : 2 ≤ ℓ + m) {f g : ℝ → ℝ} {c N N' : ℝ} (hf : IsStep f c N) (hg : IsStep g 0 N') (hN : N' ≤ 3) (h1 : a ≠ 0) {x x' : (pairSc ℓ δ h0 hmono ι) m} (h : NearAt S x x') :
    NearAt S (blockOp (vecOp (cutPP ℓ δ h0 hmono hf a)) (vecOp (cutPN ℓ δ h0 hmono hg a)) (vecOp (cutNN ℓ δ h0 hmono hf a)) (vecOp (cutNP ℓ δ h0 hmono hg a)) m x)
      (blockOp (vecOp (cutPP ℓ δ h0 hmono hf a)) (vecOp (cutPN ℓ δ h0 hmono hg a)) (vecOp (cutNN ℓ δ h0 hmono hf a)) (vecOp (cutNP ℓ δ h0 hmono hg a)) m x') := by
  refine (isGluOp_block hk hf hg h1 (ha.trans_le (quarter_le_stepRad (hN.trans (by norm_num))))).nearAt hS (fun s hs => ?_) (fun s hs => ?_) h
  · by_contra hn
    exact hs (hg.right _ (by linarith [hR h1]))
  · by_contra hn
    exact hs (hg.right _ (by linarith [hR h1]))

lemma NearAt.gluCut (hk : 2 ≤ ℓ + m) {x x' : (pairSc ℓ δ h0 hmono ι) m} (h : NearAt S x x') : NearAt S (gluCut ℓ δ h0 hmono hβ ι a m x) (gluCut ℓ δ h0 hmono hβ ι a m x') := by
  rcases eq_or_ne a 0 with rfl | h1
  · rwa [gluCut_zero, gluCut_zero]
  exact h.block ha hS hR hk (isStep_β3 hβ) (isStep_gCut hβ) le_rfl h1

lemma NearAt.ctOp (hk : 2 ≤ ℓ + m) {f : ℝ → ℝ} {N : ℝ} (hf : IsStep f 0 N) (hN : N ≤ 3) {x x' : (pairSc ℓ δ h0 hmono ι) m} (h : NearAt S x x') :
    NearAt S (SFT.Filler.ctOp ℓ δ h0 hmono hf a m x) (SFT.Filler.ctOp ℓ δ h0 hmono hf a m x') := by
  rcases eq_or_ne a 0 with rfl | h1
  · rw [ctOp_zero, ctOp_zero]; exact .refl _
  exact h.block ha hS hR hk hf hf hN h1

/-- The averages over the middle loop are the same. -/
lemma NearAt.rkOp_eq {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (ℓ' : ℕ) (hℓ : 2 ≤ ℓ) {x x' : (pairSc ℓ δ h0 hmono κ) m} (h : NearAt S x x') :
    rkOp ℓ δ h0 hmono hf ℓ' hℓ a m x = rkOp ℓ δ h0 hmono hf ℓ' hℓ a m x' := by
  rcases eq_or_ne a 0 with rfl | h1
  · rw [rkOp_zero, rkOp_zero]
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨u, v, rfl⟩ := exists_pr m x
  obtain ⟨u', v', rfl⟩ := exists_pr m x'
  obtain ⟨k1, k2⟩ := (nearAt_pr hk hS u v u' v').1 h
  have hR' := hR h1
  have e1 : ∀ j, trH (by omega : 1 ≤ ℓ + m) (glLength a / 2) (u j) = trH (by omega : 1 ≤ ℓ + m) (glLength a / 2) (u' j) := fun j => by
    rw [SFT.trH_eq_integral (h0 := h0) (hmono := hmono) hℓ, SFT.trH_eq_integral (h0 := h0) (hmono := hmono) hℓ]
    exact intervalIntegral.integral_congr fun t _ => k1 j (glLength a / 2, t) (by change S < glLength a / 2; linarith)
  have e2 : ∀ j, trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) (v j) = trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) (v' j) := fun j => by
    rw [SFT.trH_eq_integral (h0 := h0) (hmono := hmono) hℓ, SFT.trH_eq_integral (h0 := h0) (hmono := hmono) hℓ]
    exact intervalIntegral.integral_congr fun t _ => k2 j (-(glLength a / 2), t) (by change -(glLength a / 2) < -S; linarith)
  rw [rkOp_pr hk hf ℓ' hℓ h1 (ha.trans (by norm_num)), rkOp_pr hk hf ℓ' hℓ h1 (ha.trans (by norm_num))]
  simp only [e1, e2]

end Ops

/-! ## 4. The filled operator -/

section Neck

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {m : ℕ} {S : ℝ} {p : P} (ha : ‖N.a p‖ < 1 / 4) (hS : 0 ≤ S) (hR : N.a p ≠ 0 → S ≤ glLength (N.a p) / 2 - 3)

lemma NearAt.crPair {x x' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (h : NearAt S x x') : NearAt S (crPair Dx Dy hℓ δ h0 hmono m (p, x)) (crPair Dx Dy hℓ δ h0 hmono m (p, x')) :=
  ⟨fun i => EqOnS.crLvl Dx (dpP hℓ δ h0.le hmono) isOpen_Ioi p h.1 i, fun i => EqOnS.crLvl Dy (dpN hℓ δ h0.le hmono) isOpen_Iio p h.2 i⟩

lemma NearAt.yOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x x' : (pairSc ℓ δ h0.le hmono (Option ι)) m} (h : NearAt S x x') : NearAt S (N.yOp hℓ δ h0.le hmono p m x) (N.yOp hℓ δ h0.le hmono p m x') :=
  ⟨fun j => EqOnS.lvl N.Yx _ p h.1 j, fun j => EqOnS.lvl N.Yy _ p h.2 j⟩

include ha hS hR

lemma NearAt.kapOp_eq {f : ℝ → ℝ} {c M : ℝ} (hf : IsStep f c M) {ℓ ℓ' : ℕ} (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ') {x x' : (pairSc ℓ δ h0.le hmono (Option ι)) m} (h : NearAt S x x') :
    N.kapOp hℓ δ h0.le hmono hf hℓ' p m x = N.kapOp hℓ δ h0.le hmono hf hℓ' p m x' :=
  congrArg (N.xOp hℓ' δ h0.le hmono p m) ((h.yOp N h0 hmono hℓ).rkOp_eq ha hS hR hf ℓ' hℓ)

lemma NearAt.projOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x x' : (pairSc ℓ δ h0.le hmono (Option ι)) m} (h : NearAt S x x') : NearAt S (N.projOp hℓ δ h0.le hmono hβ p m x) (N.projOp hℓ δ h0.le hmono hβ p m x') := by
  have e : ∀ x, N.projOp hℓ δ h0.le hmono hβ p m x = SFT.Filler.rhoOp ℓ δ h0.le hmono hβ (N.a p) m x + (-(1 / 2) : ℝ) • N.kapOp hℓ δ h0.le hmono (isStep_F3 hβ) hℓ p m x := fun _ => rfl
  rw [e, e, h.kapOp_eq N h0 hmono ha hS hR]
  have h1 := h.rhoOp hβ ha hS hR (by omega)
  exact h1.add (.refl _)

omit ha hS hR in
lemma NearAt.dOp {x x' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (h : NearAt S x x') : NearAt S (N.dOp hℓ δ h0.le hmono p m x) (N.dOp hℓ δ h0.le hmono p m x') := by
  exact ⟨fun i => EqOnS.dbarOp N.Jx N.Sx (dpP hℓ δ h0.le hmono) isOpen_Ioi p h.1 i, fun i => EqOnS.dbarOp N.Jy N.Sy (dpN hℓ δ h0.le hmono) isOpen_Iio p h.2 i⟩

lemma NearAt.dcOp {x x' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (h : NearAt S x x') : NearAt S (N.dcOp hℓ δ h0.le hmono hβ p m x) (N.dcOp hℓ δ h0.le hmono hβ p m x') := by
  have h1 : NearAt S (NeckData.inPair hℓ δ h0.le hmono m x) (NeckData.inPair hℓ δ h0.le hmono m x') :=
    ⟨fun i => ((h.1 i).deriv (dpP hℓ δ h0.le hmono) isOpen_Ioi).2.2, fun i => ((h.2 i).deriv (dpN hℓ δ h0.le hmono) isOpen_Iio).2.2⟩
  have h2 := h1.ctOp ha hS hR (by omega) (isStep_deriv hβ) (by norm_num)
  have h3 : NearAt S (SFT.Filler.ctOp ℓ δ h0.le hmono (isStep_deriv hβ) (N.a p) m (NeckData.inPair hℓ δ h0.le hmono m x) + (-1 : ℝ) • N.kapOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono (isStep_deriv hβ) hℓ p m x)
      (SFT.Filler.ctOp ℓ δ h0.le hmono (isStep_deriv hβ) (N.a p) m (NeckData.inPair hℓ δ h0.le hmono m x') + (-1 : ℝ) • N.kapOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono (isStep_deriv hβ) hℓ p m x') := by
    rw [h.kapOp_eq N h0 hmono ha hS hR]
    exact h2.add (.refl _)
  exact (h.dOp N hℓ h0 hmono).add ⟨fun i => (h3.1 i).smul (-1), h3.2⟩

lemma NearAt.fillOp {x x' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (h : NearAt S x x') : NearAt S (N.fillOp hℓ δ h0.le hmono hβ p m x) (N.fillOp hℓ δ h0.le hmono hβ p m x') := by
  have h1 := h.dcOp N hℓ h0 hmono hβ ha hS hR
  exact h1.add ((h1.rhoOp hβ ha hS hR (by omega)).smul (-1))

/-- **The filled operator is local**: its values for `|s| > S` depend only on the values of `h` for `|s| > S`, `S ≤ R/2 - 3`. -/
theorem NearAt.fillLvl {x x' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (h : NearAt S x x') :
    NearAt S (SFT.Filler.fillLvl N Dx Dy hℓ δ h0 hmono hβ m p x) (SFT.Filler.fillLvl N Dx Dy hℓ δ h0 hmono hβ m p x') :=
  ((((h.projOp N h0 hmono hβ ha hS hR (by omega)).gluCut hβ ha hS hR (by omega)).crPair Dx Dy hℓ h0 hmono).rhoOp hβ ha hS hR (by omega)).add (h.fillOp N hℓ h0 hmono hβ ha hS hR)

/-- **The same for the functions which represent the pairs.** -/
theorem fillLvl_eq_of_near {hk : 2 ≤ ℓ + 1 + m} {hk' : 2 ≤ ℓ + m} {x x' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f f' g g' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f) (hf' : IsRep hk x' f')
    (h : ∀ b (y : ℝ × ℝ), S < y.1 → f b y = f' b y) (hg : IsRep hk' (SFT.Filler.fillLvl N Dx Dy hℓ δ h0 hmono hβ m p x) g) (hg' : IsRep hk' (SFT.Filler.fillLvl N Dx Dy hℓ δ h0 hmono hβ m p x') g')
    (b : Bool) {y : ℝ × ℝ} (hy : S < y.1) : g b y = g' b y :=
  ((nearAt_of_rep hS hf hf' h).fillLvl N Dx Dy hℓ h0 hmono hβ ha hS hR).eq_rep hS hg hg' b hy

end Neck

end SFT.Filler
