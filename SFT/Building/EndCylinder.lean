import SFT.Building.CRFirstOrder
import SFT.Building.EndCoefficients
import SFT.Fredholm.TwoWeights

/-!
# Sobolev spaces on the cylinder and functions with two ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3 and Definition 18.21. On `ℝ × S¹` the space
`H^{k;a,b}` with the weight `a` for `s → -∞` and `b` for `s → ∞` was defined in `SFT.Fredholm.TwoWeights` by classes of functions. Here its
elements are described as continuous functions on `ℝ²`, periodic in `t`, of class `H^k_loc`, and of class `(k, b)` and `(k, a)` in the
positive polar coordinates `(s, t)`, `(-s, -t)` at the two ends. This is the form of the spaces on a surface with ends.

* `EndCl k d g`, `CylCl k a b g`: the classes.
* `bddEnd_of_isCoef`, `isCoefL_facts`: the coefficients on the cylinder are bounded coefficients at both ends.
* **`CROp.rep`**: the continuous representative of an element of `H^{k;a,b}`; `CROp.rep_cl`, **`CROp.exists_rep`**: the representatives are the
  functions of the class `CylCl k a b` with values in the bundle.
* **`CROp.rep_full₂`**: the operator `(h, z) ↦ D(h + X_z)` on representatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (DomBy IsCoef IsCoefL CROp Cl vl chi_add)
open GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

local notation "chi" => SFT.Fredholm.chi
local notation "μc" => Polyfold.CylinderSobolev.cyl

noncomputable section

namespace SFT

/-! ## 1. Coefficients -/

theorem isCoef_iterated : ∀ (k : ℕ) {f : ℝ × ℝ → ℝ}, IsCoef f → ∃ C, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C
  | 0, f, h => by
    obtain ⟨C, hC⟩ := h.bound
    exact ⟨|C|, abs_nonneg _, fun x => by rw [norm_iteratedFDeriv_zero]; exact (hC x).trans (le_abs_self _)⟩
  | k + 1, f, h => by
    obtain ⟨C₁, h1, h1'⟩ := isCoef_iterated k h.ds
    obtain ⟨C₂, h2, h2'⟩ := isCoef_iterated k h.dt
    let L₁ : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let L₂ : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have e : fderiv ℝ f = (L₁ ∘ Ds f) + (L₂ ∘ Dt f) := funext fun x => ContinuousLinearMap.ext fun v => by
      have h3 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [h3, map_add, map_smul, map_smul]
      simp [L₁, L₂, Ds, Dt, mul_comm]
    refine ⟨‖L₁‖ * C₁ + ‖L₂‖ * C₂, by positivity, fun x => ?_⟩
    have c1 : ContDiff ℝ k (Ds f) := h.ds.smPer.1.of_le (by exact_mod_cast le_top)
    have c2 : ContDiff ℝ k (Dt f) := h.dt.smPer.1.of_le (by exact_mod_cast le_top)
    rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_add_apply (L₁.contDiff.comp c1).contDiffAt (L₂.contDiff.comp c2).contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (L₁.norm_iteratedFDeriv_comp_left c1.contDiffAt le_rfl).trans (mul_le_mul_of_nonneg_left (h1' x) (norm_nonneg _))
    · exact (L₂.norm_iteratedFDeriv_comp_left c2.contDiffAt le_rfl).trans (mul_le_mul_of_nonneg_left (h2' x) (norm_nonneg _))

/-- Coefficients on the cylinder are bounded at both ends. -/
theorem bddEnd_of_isCoef {f : ℝ × ℝ → ℝ} (h : IsCoef f) : BddEnd f ∧ BddEnd fun p => f (-p) := by
  have h1 : DomBy univ (fun _ => 1) f := ⟨h.smPer.1, fun k => by
    obtain ⟨C, h0, hC⟩ := isCoef_iterated k h
    exact ⟨C, h0, fun x _ => by rw [mul_one]; exact hC x⟩⟩
  have h2 : ∀ s t : ℝ, f (s, t - 1) = f (s, t) := fun s t => by rw [← h.smPer.2 s (t - 1), sub_add_cancel]
  refine ⟨⟨f, 0, h1.subset (subset_univ _), h.smPer.2, fun _ _ => rfl⟩, ⟨fun p => f (-p), 0, ?_, fun s t => ?_, fun _ _ => rfl⟩⟩
  · refine domBy_comp_map h1 (Ψ := fun p => -p) contDiff_neg ?_ fun _ _ => mem_univ _
    have e : fderiv ℝ (fun p : ℝ × ℝ => -p) = fun _ => -ContinuousLinearMap.id ℝ (ℝ × ℝ) := funext fun p => (hasFDerivAt_id p).neg.fderiv
    rw [e]; exact DomBy.const _
  · change f (-s, -(t + 1)) = f (-s, -t)
    rw [neg_add, ← sub_eq_add_neg, h2]

section Matrix

variable {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

lemma clm_eq_sum (A : (ν → ℝ) →L[ℝ] (κ → ℝ)) : A = ∑ i, ∑ j, (A (Pi.single i 1) j) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ν => ℝ) i).smulRight (Pi.single j (1 : ℝ) : κ → ℝ)) := by
  ext1 v
  have h1 : v = ∑ i, v i • (Pi.single i (1 : ℝ) : ν → ℝ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1, map_sum]
  funext l
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

/-- Matrices of coefficients: smooth, periodic, bounded at both ends. -/
theorem isCoefL_facts {A : ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)} (hA : IsCoefL A) :
    ContDiff ℝ ∞ A ∧ (∀ s t, A (s, t + 1) = A (s, t)) ∧ BddEnd A ∧ BddEnd fun p => A (-p) := by
  have e := fun p => clm_eq_sum (A p)
  have hs : ∀ (g : ℝ × ℝ → ℝ × ℝ), (∀ i j, BddEnd fun p => A (g p) (Pi.single i 1) j) → BddEnd fun p => A (g p) := fun g hg => by
    have key : ∀ {ι : Type} (s : Finset ι) {f : ι → ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)}, (∀ i, BddEnd (f i)) → BddEnd fun p => ∑ i ∈ s, f i p := by
      intro ι s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using BddEnd.const (0 : (ν → ℝ) →L[ℝ] (κ → ℝ))
      | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih
    have h1 := key Finset.univ fun i => key Finset.univ fun j => (hg i j).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ν => ℝ) i).smulRight (Pi.single j (1 : ℝ) : κ → ℝ)))
    exact h1.congr (s₁ := 0) fun p _ => (e (g p)).symm
  refine ⟨?_, fun s t => ?_, hs id fun i j => (bddEnd_of_isCoef (hA j i)).1, hs (fun p => -p) fun i j => (bddEnd_of_isCoef (hA j i)).2⟩
  · rw [show A = _ from funext e]
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hA j i).smPer.1.smul contDiff_const
  · rw [e, e (s, t)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [(hA j i).smPer.2 s t]

end Matrix

/-! ## 2. Functions with two ends -/

section Classes

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {a b d : ℝ}

/-- Periodic functions of class `H^k_loc` on the cylinder and of class `(k, d)` for `s → ∞`. -/
structure EndCl (k : ℕ) (d : ℝ) (g : ℝ × ℝ → F) : Prop where
  per : ∀ s t, g (s, t + 1) = g (s, t)
  loc : ∀ p, SobInvAt saGL k g p
  end_ : P1WiEnd k d g

/-- **Functions on the cylinder with two ends**: of class `(k, b)` for `s → ∞` and of class `(k, a)` for `s → -∞`. -/
structure CylCl (k : ℕ) (a b : ℝ) (g : ℝ × ℝ → F) : Prop where
  pos : EndCl k b g
  neg : EndCl k a fun p => g (-p)

lemma EndCl.continuous {g : ℝ × ℝ → F} (h : EndCl k d g) : Continuous g := continuous_iff_continuousAt.2 fun p => (h.loc p).1

lemma EndCl.smul {g : ℝ × ℝ → F} (h : EndCl k d g) (c : ℝ) : EndCl k d fun p => c • g p :=
  ⟨fun s t => by rw [h.per], fun p => SobInvAt.smul (h := fun _ => c) (h.loc p) (Eventually.of_forall fun _ => contDiffAt_const),
    (h.end_.clm (c • ContinuousLinearMap.id ℝ F))⟩

lemma CylCl.smul {g : ℝ × ℝ → F} (h : CylCl k a b g) (c : ℝ) : CylCl k a b fun p => c • g p := ⟨h.pos.smul c, h.neg.smul c⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma pi_eq_sum (v : ι → ℝ) : v = ∑ i, ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : ι → ℝ)) (v i) := by
  funext l; simp [Finset.sum_apply, Pi.single_apply]

/-- The class of a tuple of functions. -/
theorem EndCl.pi (hd : 0 ≤ d) {g : ℝ × ℝ → ι → ℝ} (h : ∀ i, EndCl k d fun p => g p i) : EndCl k d g := by
  have e := fun p => pi_eq_sum (g p)
  refine ⟨fun s t => funext fun i => (h i).per s t, fun p => ?_, ?_⟩
  · have key : ∀ s : Finset ι, SobInvAt saGL k (fun p => ∑ i ∈ s, ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : ι → ℝ)) (g p i)) p := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using sobInvAt_const saGL (0 : ι → ℝ) p
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        refine SobInvAt.add ?_ ih
        have h1 := ((h i).loc p)
        exact ⟨ContinuousAt.comp (g := fun x : ℝ => ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : ι → ℝ)) x) (ContinuousLinearMap.continuous _).continuousAt h1.1, h1.2.mono fun ε hε L => by
          have h2 := hε (L ∘L ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : ι → ℝ)))
          exact h2⟩
    exact (key Finset.univ).congr (Eventually.of_forall fun q => (e q).symm)
  · have h1 : EndClass k d (fun p => ∑ i, ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : ι → ℝ)) (g p i)) (∑ _i : ι, (0 : ι → ℝ)) := by
      refine EndClass.sum _ hd fun i _ => ?_
      have h2 : EndClass k d (fun p => g p i) 0 := P1WiEnd.congr (h i).end_ (s₁ := 0) fun p _ => (sub_zero _).symm
      simpa using h2.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : ι → ℝ))
    refine P1WiEnd.congr h1 (s₁ := 0) fun p _ => ?_
    simp only [Finset.sum_const_zero, sub_zero]
    exact (e p).symm

end Classes

/-! ## 3. The representatives -/

section Rep

variable {k : ℕ} {a b d : ℝ} {hd : 0 ≤ d}

lemma endCl_evC (hk : 2 ≤ k) (u : H k hd) : EndCl k d (evC hk u) := ⟨evC_per hk u, sobInvAt_evC hk u, end_evC hk u⟩

lemma evC_refl (hk : 2 ≤ k) (u : H k hd) : evC hk (reflH 0 0 u) = fun p => evC hk u (-p) := by
  refine evC_eq hk _ ((continuous_evC hk u).comp continuous_neg) (fun s t => ?_) ?_
  · change evC hk u (-s, -(t + 1)) = evC hk u (-s, -t)
    have := evC_per hk u (-s) (-(t + 1))
    rw [← this]; congr 2; ring
  · have q := (measurePreserving_rfT 0 0).quasiMeasurePreserving
    filter_upwards [val_reflH 0 0 u, q.ae (evC_ae hk u)] with p h1 h2
    refine h1.trans (h2.trans ?_)
    obtain ⟨n, hn⟩ := rot_int' 0 p.2
    have e : rfT 0 0 p = (-p.1, -p.2 + (n : ℝ)) := Prod.ext (zero_sub _) (hn.trans (by rw [zero_sub]))
    rw [e, evC_perInt]; rfl

lemma chi_true_one {s : ℝ} (h : 1 ≤ s) : chi true s = 1 := by
  have := SFT.Fredholm.chi_add s
  rwa [SFT.Fredholm.chi_false_right h, zero_add] at this

lemma chi_neg (s : ℝ) : chi false (-s) = chi true s := rfl

lemma chi_nonneg_cont (e : Bool) : Continuous fun p : ℝ × ℝ => chi e p.1 := (SFT.Fredholm.contDiff_chi e).continuous.comp continuous_fst

variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Rep

variable (T : CROp κ) {ha : 0 ≤ a} {hb : 0 ≤ b}

/-- **The continuous representative** of an element of `H^{k;a,b}`. -/
def rep (hk : 2 ≤ k) (x : T.Tan₂ k ha hb) (p : ℝ × ℝ) : κ → ℝ := fun i => evC hk (x.1.1.1 i) p

variable {T}

lemma rep_ae (hk : 2 ≤ k) (x : T.Tan₂ k ha hb) : ∀ᵐ y ∂μc, vl (T.inc₂ k ha hb x : κ → H k (le_min ha hb)) y = rep T hk x y := by
  filter_upwards [ae_all_iff.2 fun i => evC_ae hk (x.1.1.1 i)] with y hy
  exact funext hy

lemma rep_add (hk : 2 ≤ k) (x y : T.Tan₂ k ha hb) : rep T hk (x + y) = rep T hk x + rep T hk y :=
  funext fun p => funext fun i => map_add (evL hk p) (x.1.1.1 i) (y.1.1.1 i)

lemma rep_smul (hk : 2 ≤ k) (c : ℝ) (x : T.Tan₂ k ha hb) : rep T hk (c • x) = c • rep T hk x :=
  funext fun p => funext fun i => map_smul (evL hk p) c (x.1.1.1 i)

lemma rep_injective (hk : 2 ≤ k) : Injective (rep T hk (ha := ha) (hb := hb)) := fun _ _ h =>
  T.inc₂_injective (Subtype.ext (funext fun i => evC_injective hk (funext fun p => congrFun (congrFun h p) i)))

/-- The representative is of class `CylCl k a b`. -/
theorem rep_cl (hk : 2 ≤ k) (x : T.Tan₂ k ha hb) : CylCl k a b (rep T hk x) := by
  obtain ⟨h1, h2⟩ := T.mem_Tan₂.1 x.2
  have key : ∀ (e : Bool) {c : ℝ} (hc : 0 ≤ c) (u : κ → H k hc)
      (h : ∀ᵐ y ∂μc, vl u y = chi e y.1 • vl (x.1.1 : κ → H k (le_min ha hb)) y) (i : κ) (p : ℝ × ℝ), evC hk (u i) p = chi e p.1 * rep T hk x p i := by
    intro e c hc u h i p
    refine congrFun (evC_eq hk (u i) (g := fun p => chi e p.1 * rep T hk x p i) ((chi_nonneg_cont e).mul (continuous_evC hk _)) (fun s t => ?_) ?_) p
    · simp only [rep, evC_per]
    · filter_upwards [h, evC_ae hk (x.1.1.1 i)] with y e1 e2
      refine (congrFun e1 i).trans ?_
      rw [Pi.smul_apply, smul_eq_mul]
      exact congrArg (chi e y.1 * ·) e2
  constructor
  · refine .pi hb fun i => ⟨fun s t => evC_per hk _ s t, sobInvAt_evC hk _, (end_evC hk (x.1.2.2 i)).congr (s₁ := 1) fun p hp => ?_⟩
    rw [key true hb _ h2 i p, chi_true_one hp, one_mul]
  · refine .pi ha fun i => ?_
    have h3 := endCl_evC hk (reflH 0 0 (x.1.1.1 i))
    rw [evC_refl] at h3
    refine ⟨h3.per, h3.loc, ?_⟩
    have h4 := end_evC hk (reflH 0 0 (x.1.2.1 i))
    rw [evC_refl] at h4
    refine h4.congr (s₁ := 1) fun p hp => ?_
    rw [key false ha _ h1 i (-p), Prod.fst_neg, chi_neg, chi_true_one hp, one_mul]

/-- The representative has values in the bundle. -/
theorem rep_proj (hk : 2 ≤ k) (x : T.Tan₂ k ha hb) (p : ℝ × ℝ) : T.P p (rep T hk x p) = rep T hk x p := by
  obtain ⟨h1, h2, -, -⟩ := isCoefL_facts T.coef_P
  have hc := (rep_cl hk x).pos.continuous
  have hp := (rep_cl hk x).pos.per
  have e : ∀ᵐ y ∂μc, T.P y (rep T hk x y) = rep T hk x y := by
    filter_upwards [T.mem_Tan.1 x.1.1.2, rep_ae hk x] with y e1 e2
    rw [← e2]; exact e1
  funext i
  refine congrFun (gwIsoQ_rep_unique (g₁ := fun p => T.P p (rep T hk x p) i) (g₂ := fun p => rep T hk x p i) ((continuous_apply i).comp (h1.continuous.clm_apply hc))
    ((continuous_apply i).comp hc) (fun s t => by simp only [h2, hp]) (fun s t => by simp only [hp]) ?_) p
  filter_upwards [e] with y e1 using congrFun e1 i

/-- An element of `H^{k,d}` from a function of class `(k, d)` for `s → ∞`, cut off for `s ≤ -1`. -/
lemma exists_cut (hk : 2 ≤ k) {g : ℝ × ℝ → ℝ} (h : EndCl k d g) : ∃ u : H k hd, evC hk u = fun p => chi true p.1 * g p := by
  refine exists_H_of_end hk (fun s t => by simp only [h.per]) (fun p => ?_) (a := -1) (fun p hp => ?_) (h.end_.congr (s₁ := 1) fun p hp => ?_)
  · exact (h.loc p).smul (h := fun q : ℝ × ℝ => chi true q.1) (Eventually.of_forall fun q => ((SFT.Fredholm.contDiff_chi true).comp contDiff_fst).contDiffAt)
  · rw [SFT.Fredholm.chi_true_left hp, zero_mul]
  · rw [chi_true_one hp, one_mul]

lemma EndCl.coord {g : ℝ × ℝ → κ → ℝ} (h : EndCl k d g) (i : κ) : EndCl k d fun p => g p i := by
  have h1 := h.end_.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i)
  refine ⟨fun s t => by rw [h.per], fun p => ⟨(continuous_apply i).continuousAt.comp (h.loc p).1, (h.loc p).2.mono fun ε hε L => ?_⟩, h1⟩
  exact hε (L ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i)

/-- **Every function of class `CylCl k a b` with values in the bundle** is the representative of an element of `H^{k;a,b}`. -/
theorem exists_rep (hk : 2 ≤ k) {g : ℝ × ℝ → κ → ℝ} (hg : CylCl k a b g) (hP : ∀ p, T.P p (g p) = g p) : ∃ x : T.Tan₂ k ha hb, rep T hk x = g := by
  choose u hu using fun i => exists_cut (hd := hb) hk (EndCl.coord hg.pos i)
  choose v hv using fun i => exists_cut (hd := ha) hk (EndCl.coord hg.neg i)
  let v' : κ → H k ha := fun i => reflH 0 0 (v i)
  have hv' : ∀ i, evC hk (v' i) = fun p => chi false p.1 * g p i := fun i => by
    rw [evC_refl, hv]; funext p
    simp only [neg_neg, Prod.fst_neg, ← chi_neg]
  let w : κ → H k (le_min ha hb) := fun i => inclH (le_min ha hb) ha le_rfl (min_le_left a b) (v' i) + inclH (le_min ha hb) hb le_rfl (min_le_right a b) (u i)
  have hw : ∀ i, evC hk (w i) = fun p => g p i := fun i => by
    funext p
    have h1 : evC hk (w i) p = evC hk (inclH (le_min ha hb) ha le_rfl (min_le_left a b) (v' i)) p +
      evC hk (inclH (le_min ha hb) hb le_rfl (min_le_right a b) (u i)) p := map_add (evL hk p) _ _
    have h2 : evC hk (inclH (le_min ha hb) ha le_rfl (min_le_left a b) (v' i)) = evC hk (v' i) := evC_congr_val hk hk (valCLM_inclH (le_min ha hb) ha le_rfl (min_le_left a b) (v' i))
    have h3 : evC hk (inclH (le_min ha hb) hb le_rfl (min_le_right a b) (u i)) = evC hk (u i) := evC_congr_val hk hk (valCLM_inclH (le_min ha hb) hb le_rfl (min_le_right a b) (u i))
    rw [h1, h2, h3, hv', hu, ← add_mul,
      SFT.Fredholm.chi_add, one_mul]
  have e0 : ∀ᵐ y ∂μc, vl w y = g y := by
    filter_upwards [ae_all_iff.2 fun i => evC_ae hk (w i)] with y hy
    exact funext fun i => (hy i).trans (by rw [hw])
  have hw' : w ∈ T.Tan k (le_min ha hb) := T.mem_Tan.2 (by filter_upwards [e0] with y e; rw [e, hP])
  refine ⟨⟨(⟨w, hw'⟩, v', u), T.mem_Tan₂.2 ⟨?_, ?_⟩⟩, funext fun p => funext fun i => congrFun (hw i) p⟩
  · filter_upwards [e0, ae_all_iff.2 fun i => evC_ae hk (v' i)] with y e1 e2
    refine funext fun i => (e2 i).trans ?_
    rw [hv', Pi.smul_apply]
    exact congrArg (chi false y.1 * ·) (congrFun e1 i).symm
  · filter_upwards [e0, ae_all_iff.2 fun i => evC_ae hk (u i)] with y e1 e2
    refine funext fun i => (e2 i).trans ?_
    rw [hu, Pi.smul_apply]
    exact congrArg (chi true y.1 * ·) (congrFun e1 i).symm

/-- The representative is of class `C¹`. -/
theorem contDiff_rep (hk : 3 ≤ k) (x : T.Tan₂ k ha hb) : ContDiff ℝ 1 (rep T (by omega) x) :=
  contDiff_pi.2 fun i => contDiff_evC hk (x.1.1.1 i)

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)} {hX : ∀ z, ContDiff ℝ ∞ (X z)}
  {hf : ∀ z i, SmoothW (min a b) fun x => T.fn (X z) x i}

/-- **The operator on representatives.** -/
theorem rep_full₂ (hk : 2 ≤ k) (hz : T.AsymAt k a b X) (x : T.Tan₂ (k + 1) ha hb) (z : C) :
    ∀ᵐ y ∂μc, rep T hk (T.full₂ k ha hb hX hf hz (x, z)) y = T.fn (fun p => rep T (by omega) x p + X z p) y := by
  have h1 := T.inc₂_full₂ (ha := ha) (hb := hb) (hX := hX) (hf := hf) hz (x, z)
  have hd := (contDiff_rep (show 3 ≤ k + 1 by omega) x).differentiable one_ne_zero
  have e2 : ∀ (w : ℝ × ℝ) (y : ℝ × ℝ) i, fderiv ℝ (rep T (by omega) x) y w i = fderiv ℝ (evC (show 2 ≤ k + 1 by omega) (x.1.1.1 i)) y w := fun w y i => by
    have h2 : HasFDerivAt (fun p => rep T (show 2 ≤ k + 1 by omega) x p i) _ y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).hasFDerivAt.comp y (hd y).hasFDerivAt
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) h2.fderiv).symm
  filter_upwards [rep_ae hk (T.full₂ k ha hb hX hf hz (x, z)), rep_ae (show 2 ≤ k + 1 by omega) x, T.vl_op (k := k) (hd := le_min ha hb) x.1.1.1,
    SFT.Fredholm.vl_add (T.crTan k (le_min ha hb) (T.inc₂ (k + 1) ha hb x) : κ → H k (le_min ha hb)) (T.constSec k (le_min ha hb) X hX hf z : κ → H k (le_min ha hb)),
    T.vl_constSec (k := k) (hd := le_min ha hb) X hX hf z, ae_all_iff.2 fun i => evC_ae hk (dsH k (le_min ha hb) (x.1.1.1 i)),
    ae_all_iff.2 fun i => evC_ae hk (dtH k (le_min ha hb) (x.1.1.1 i))] with y e3 e4 e5 e6 e7 e8 e9
  rw [← e3, h1]
  refine e6.trans ?_
  rw [e7]
  have e10 : vl (SFT.Fredholm.dsN κ k (le_min ha hb) x.1.1.1) y = fderiv ℝ (rep T (by omega) x) y (1, 0) := funext fun i =>
    (e8 i).trans (((evC_deriv hk (x.1.1.1 i) y).1).trans (e2 _ _ _).symm)
  have e11 : vl (SFT.Fredholm.dtN κ k (le_min ha hb) x.1.1.1) y = fderiv ℝ (rep T (by omega) x) y (0, 1) := funext fun i =>
    (e9 i).trans (((evC_deriv hk (x.1.1.1 i) y).2).trans (e2 _ _ _).symm)
  have e12 : vl (T.crTan k (le_min ha hb) (T.inc₂ (k + 1) ha hb x) : κ → H k (le_min ha hb)) y = T.fn (rep T (by omega) x) y := by
    refine e5.trans ?_
    rw [e10, e11]
    exact congrArg (fun v => T.P y (_ + T.c y v)) e4
  rw [e12]
  have h3 : HasFDerivAt (fun p => rep T (show 2 ≤ k + 1 by omega) x p + X z p) _ y := (hd y).hasFDerivAt.add ((hX z).differentiable (by simp) y).hasFDerivAt
  simp only [CROp.fn, h3.fderiv, _root_.add_apply, map_add]
  abel

end Rep

end Rep

end SFT
