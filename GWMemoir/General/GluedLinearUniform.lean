import GWMemoir.General.CylinderSolution
import GWMemoir.General.CylinderClosedGraph
import GWMemoir.GlueFilledReflect

/-!
# Bounded families of functions on the cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.4.  The estimates for
the filled section hold with constants which do not depend on the gluing parameter.  This file
contains the notions with which such statements are proved: families of functions indexed by an
arbitrary set (a gluing length, a twist and an element of a unit ball, say) which are bounded in
`H^{k,δ}(ℝ × S¹)`, and families of smooth functions all derivatives of which are bounded by a given
family of weights.

* `UniH k δ f`: the functions `f i` are bounded in `H^{k,δ}(ℝ × S¹)`; `UniH.of_weakDeriv`,
  `UniH.succ`: boundedness from bounds of the weak derivatives.
* `UniSmooth w A`: `|D^n A_i| ≤ C_n w_i` for every `n`; sums, products, derivatives, translations
  and reflections of such families.
* **`UniH.mul_affine`**: if `w_i(s, t) e^{δ'|s|} ≤ K e^{δ|c_i + ε s|}`, then `f ↦ A_i(x) f(c_i + ε x)`,
  `ε = ± 1`, maps bounded families in `H^{k,δ}` to bounded families in `H^{k,δ'}`, for every `k`.
  This contains the estimates for translations by the gluing length and for the change of the weight
  across a neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (rfT)

variable {ι : Type*} {k : ℕ} {δ δ' : ℝ}

/-! ## 1. Uniformly bounded families of scalar functions -/

/-- **A bounded family in `H^{k,δ}(ℝ × S¹)`.** -/
def UniH (k : ℕ) (δ : ℝ) (f : ι → ℝ × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ i, ∃ (hδ : 0 ≤ δ) (a : H k hδ), (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] f i ∧ ‖a‖ ≤ C

namespace UniH

variable {f g : ι → ℝ × ℝ → ℝ}

lemma cls (h : UniH k δ f) (i : ι) : P1WiH k δ (f i) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨hδ, a, ha, -⟩ := hC i
  exact ⟨hδ, a, ha⟩

lemma add (hf : UniH k δ f) (hg : UniH k δ g) : UniH k δ fun i p => f i p + g i p := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨C + C', fun i => ?_⟩
  obtain ⟨hδ, a, ha, ha'⟩ := hC i
  obtain ⟨_, b, hb, hb'⟩ := hC' i
  refine ⟨hδ, a + b, ?_, (norm_add_le _ _).trans (add_le_add ha' hb')⟩
  filter_upwards [val_add_ae a b, ha, hb] with p h1 h2 h3
  exact h1.trans (congrArg₂ (· + ·) h2 h3)

lemma congr (hf : UniH k δ f) (h : ∀ i, f i =ᵐ[cyl] g i) : UniH k δ g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => let ⟨hδ, a, ha, ha'⟩ := hC i; ⟨hδ, a, ha.trans (h i), ha'⟩⟩

lemma congr' (hf : UniH k δ f) (h : ∀ i p, f i p = g i p) : UniH k δ g :=
  hf.congr fun i => Eventually.of_forall (h i)

lemma reindex {κ : Type*} (hf : UniH k δ f) (e : κ → ι) : UniH k δ fun j => f (e j) :=
  let ⟨C, hC⟩ := hf; ⟨C, fun j => hC (e j)⟩

/-- Smaller order and smaller weight. -/
lemma mono {k' : ℕ} (hf : UniH k δ f) (hk : k' ≤ k) (hδ' : 0 ≤ δ') (h : δ' ≤ δ) :
    UniH k' δ' f := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => (hι.false i).elim⟩
  obtain ⟨C, hC⟩ := hf
  have hδ := (hC i₀).choose
  refine ⟨‖(inclH hδ' hδ hk h : H k hδ →L[ℝ] H k' hδ')‖ * C, fun i => ?_⟩
  obtain ⟨_, a, ha, ha'⟩ := hC i
  refine ⟨hδ', inclH hδ' hδ hk h a, ?_, (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ha' (norm_nonneg _))⟩
  have e : H.val (inclH hδ' hδ hk h a) = H.val a := valCLM_inclH hδ' hδ hk h a
  rw [e]; exact ha

lemma const_mul (hf : UniH k δ f) {c : ι → ℝ} {B : ℝ} (hc : ∀ i, |c i| ≤ B) :
    UniH k δ fun i p => c i * f i p := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨B * C, fun i => ?_⟩
  obtain ⟨hδ, a, ha, ha'⟩ := hC i
  refine ⟨hδ, c i • a, ?_, ?_⟩
  · have e : H.val (c i • a) = c i • H.val a := rfl
    rw [e]
    filter_upwards [Lp.coeFn_smul (c i) (H.val a), ha] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc i) ha' (norm_nonneg _) ((abs_nonneg _).trans (hc i))

lemma pred (hf : UniH (k + 1) δ f) : UniH k δ f := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => (hι.false i).elim⟩
  have hδ : 0 ≤ δ := (hf.cls i₀).choose
  exact hf.mono (Nat.le_succ k) hδ le_rfl

/-- The weighted `L²` norms are bounded. -/
lemma weighted (hf : UniH k δ f) : ∃ C : ℝ, ∀ i, MemLp (fun x => wt δ x * f i x) 2 cyl ∧
    eLpNorm (fun x => wt δ x * f i x) 2 cyl ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun i => ?_⟩
  obtain ⟨hδ, a, ha, ha'⟩ := hC i
  have h1 := norm_wdv_le a (CylinderSobolev.idx0 k)
  have e : (wdv (H.toSub a) (CylinderSobolev.idx0 k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => wt δ x * f i x := by
    filter_upwards [coeFn_wdv (H.toSub a) (CylinderSobolev.idx0 k), dv_idx0 (H.toSub a), ha]
      with x h1 h2 h3
    rw [h1, h2]; exact congrArg (wt δ x * ·) h3
  refine ⟨(Lp.memLp _).ae_eq e, ?_⟩
  rw [← eLpNorm_congr_ae e, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact ENNReal.ofReal_le_ofReal (h1.trans ha')

/-- The weak derivatives of a bounded family. -/
lemma deriv (hf : UniH (k + 1) δ f) : ∃ gs gt : ι → ℝ × ℝ → ℝ, UniH k δ gs ∧ UniH k δ gt ∧
    (∀ i, HasWeakDeriv 1 0 (f i) (gs i)) ∧ ∀ i, HasWeakDeriv 0 1 (f i) (gt i) := by
  obtain ⟨C, hC⟩ := hf
  choose hδ a ha ha' using hC
  refine ⟨fun i => H.val (dsH k (hδ i) (a i)), fun i => H.val (dtH k (hδ i) (a i)),
    ⟨C, fun i => ⟨hδ i, _, ae_eq_refl _, (norm_dsH_le _).trans (ha' i)⟩⟩,
    ⟨C, fun i => ⟨hδ i, _, ae_eq_refl _, (norm_dtH_le _).trans (ha' i)⟩⟩, fun i => ?_, fun i => ?_⟩
  · exact (dv_spec (H.toSub (a i)) (idxS k)).1.congr_ae (ha i) (coeFn_dsH (a i)).symm
  · exact (dv_spec (H.toSub (a i)) (idxT k)).1.congr_ae (ha i) (coeFn_dtH (a i)).symm

/-- A bounded family from bounds of the weak derivatives. -/
lemma of_weakDeriv (hδ : 0 ≤ δ) (h0 : ∀ i, MemLp (fun x => wt δ x * f i x) 2 cyl)
    (h : ∀ a b, a + b ≤ k → ∃ C : ℝ, ∀ i, ∃ g, HasWeakDeriv a b (f i) g ∧
      MemLp (fun x => wt δ x * g x) 2 cyl ∧
      eLpNorm (fun x => wt δ x * g x) 2 cyl ≤ ENNReal.ofReal C) : UniH k δ f := by
  have h' : ∀ p : CylinderSobolev.idx k, ∃ C : ℝ, ∀ i, ∃ g, HasWeakDeriv p.1.1 p.1.2 (f i) g ∧
      MemLp (fun x => wt δ x * g x) 2 cyl ∧
        eLpNorm (fun x => wt δ x * g x) 2 cyl ≤ ENNReal.ofReal C := fun p =>
    h _ _ (mem_idx.1 p.2)
  choose C hC using h'
  choose g hg hgL hgb using hC
  refine ⟨Real.sqrt (∑ p, max (C p) 0 ^ 2), fun i => ?_⟩
  obtain ⟨hδ', a, ha⟩ : P1WiH k δ (f i) := p1wi_H_of hδ (memLp_of_weighted hδ (h0 i))
    fun a b hab => ⟨g ⟨(a, b), mem_idx.2 hab⟩ i, hg ⟨(a, b), mem_idx.2 hab⟩ i,
      hgL ⟨(a, b), mem_idx.2 hab⟩ i⟩
  refine ⟨hδ', a, ha, Real.le_sqrt_of_sq_le ?_⟩
  rw [norm_sq_H]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 : dv (H.toSub a) p =ᵐ[cyl] g p i := dv_unique (H.toSub a) p
    ((hg p i).congr_ae ha.symm (ae_eq_refl _)) (memLp_of_weighted hδ (hgL p i))
  have h2 : (wdv (H.toSub a) p : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => wt δ x * g p i x := by
    filter_upwards [coeFn_wdv (H.toSub a) p, h1] with x h1 h2
    rw [h1, h2]
  have h3 : ‖wdv (H.toSub a) p‖ ≤ max (C p) 0 := by
    rw [Lp.norm_def, eLpNorm_congr_ae h2]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((hgb p i).trans ?_)
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- The weak derivatives of a bounded family, all orders. -/
lemma weakDeriv (hf : UniH k δ f) {a b : ℕ} (hab : a + b ≤ k) : ∃ C : ℝ, ∀ i, ∃ g,
    HasWeakDeriv a b (f i) g ∧ MemLp (fun x => wt δ x * g x) 2 cyl ∧
      eLpNorm (fun x => wt δ x * g x) 2 cyl ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun i => ?_⟩
  obtain ⟨hδ, u, hu, hu'⟩ := hC i
  set p : CylinderSobolev.idx k := ⟨(a, b), mem_idx.2 hab⟩
  refine ⟨dv (H.toSub u) p, (dv_spec _ p).1.congr_ae hu (ae_eq_refl _), (dv_spec _ p).2, ?_⟩
  rw [← eLpNorm_congr_ae (coeFn_wdv (H.toSub u) p), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact ENNReal.ofReal_le_ofReal ((norm_wdv_le u p).trans hu')

/-- Order `k + 1` from the functions and their first derivatives. -/
lemma succ (hδ : 0 ≤ δ) {gs gt : ι → ℝ × ℝ → ℝ}
    (h0 : ∃ C : ℝ, ∀ i, MemLp (fun x => wt δ x * f i x) 2 cyl ∧
      eLpNorm (fun x => wt δ x * f i x) 2 cyl ≤ ENNReal.ofReal C)
    (hs : ∀ i, HasWeakDeriv 1 0 (f i) (gs i)) (ht : ∀ i, HasWeakDeriv 0 1 (f i) (gt i))
    (hs' : UniH k δ gs) (ht' : UniH k δ gt) : UniH (k + 1) δ f := by
  obtain ⟨C₀, hC₀⟩ := h0
  refine of_weakDeriv hδ (fun i => (hC₀ i).1) fun a b hab => ?_
  rcases a with _ | a
  · rcases b with _ | b
    · exact ⟨C₀, fun i => ⟨f i, hasWeakDeriv_zero _, hC₀ i⟩⟩
    · obtain ⟨C, hC⟩ := ht'.weakDeriv (a := 0) (b := b) (by omega)
      refine ⟨C, fun i => ?_⟩
      obtain ⟨g, hg, hgw⟩ := hC i
      refine ⟨g, fun φ hφ => ?_, hgw⟩
      have h1 := ht i (pD 0 b φ) (hφ.pD 0 b)
      have h2 := hg φ hφ
      have e : pD 0 1 (pD 0 b φ) = pD 0 (b + 1) φ := by
        simp only [pD, Function.iterate_zero, id, Function.iterate_succ_apply']
      rw [e, h2] at h1
      rw [h1]; ring
  · obtain ⟨C, hC⟩ := hs'.weakDeriv (a := a) (b := b) (by omega)
    refine ⟨C, fun i => ?_⟩
    obtain ⟨g, hg, hgw⟩ := hC i
    refine ⟨g, fun φ hφ => ?_, hgw⟩
    have h1 := hs i (pD a b φ) (hφ.pD a b)
    have h2 := hg φ hφ
    have e : pD 1 0 (pD a b φ) = pD (a + 1) b φ := by
      simp only [pD, Function.iterate_zero, id, Function.iterate_succ_apply']
    rw [e, h2] at h1
    rw [h1]; ring

end UniH

/-! ## 2. Smooth families with bounds of all derivatives -/

section Smooth

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **A family of smooth periodic functions, all derivatives of which are bounded by the function
`w`**, up to constants independent of the member of the family. -/
structure UniSmooth (w : ι → ℝ × ℝ → ℝ) (A : ι → ℝ × ℝ → V) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (A i)
  per : ∀ i s t, A i (s, t + 1) = A i (s, t)
  bound : ∀ n, ∃ C, ∀ i x, ‖iteratedFDeriv ℝ n (A i) x‖ ≤ C * w i x

namespace UniSmooth

variable {w w' : ι → ℝ × ℝ → ℝ} {A B : ι → ℝ × ℝ → V}

/-- The constants can be taken nonnegative, for a nonnegative `w`. -/
lemma bound' (h : UniSmooth w A) (hw : ∀ i x, 0 ≤ w i x) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i x, ‖iteratedFDeriv ℝ n (A i) x‖ ≤ C * w i x := by
  obtain ⟨C, hC⟩ := h.bound n
  exact ⟨max C 0, le_max_right _ _, fun i x => (hC i x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i x))⟩

lemma mono (h : UniSmooth w A) (hw : ∀ i x, 0 ≤ w i x) {K : ℝ} (hK : ∀ i x, w i x ≤ K * w' i x) :
    UniSmooth w' A := ⟨h.smooth, h.per, fun n => by
  obtain ⟨C, hC0, hC⟩ := h.bound' hw n
  exact ⟨C * K, fun i x => (hC i x).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK i x) hC0)⟩⟩

lemma add (hA : UniSmooth w A) (hB : UniSmooth w B) : UniSmooth w fun i p => A i p + B i p :=
  ⟨fun i => (hA.smooth i).add (hB.smooth i), fun i s t => by simp only [hA.per, hB.per], fun n => by
    obtain ⟨C, hC⟩ := hA.bound n
    obtain ⟨C', hC'⟩ := hB.bound n
    refine ⟨C + C', fun i x => ?_⟩
    have e : iteratedFDeriv ℝ n (fun p => A i p + B i p) x =
        iteratedFDeriv ℝ n (A i) x + iteratedFDeriv ℝ n (B i) x :=
      iteratedFDeriv_add_apply ((hA.smooth i).contDiffAt.of_le (by exact_mod_cast le_top))
        ((hB.smooth i).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC i x) (hC' i x))⟩

lemma clm (hA : UniSmooth w A) (L : V →L[ℝ] W) : UniSmooth w fun i p => L (A i p) :=
  ⟨fun i => L.contDiff.comp (hA.smooth i), fun i s t => by simp only [hA.per], fun n => by
    obtain ⟨C, hC⟩ := hA.bound n
    refine ⟨‖L‖ * C, fun i x => ?_⟩
    have := L.norm_iteratedFDeriv_comp_left ((hA.smooth i).contDiffAt (x := x)) (n := n)
      (by exact_mod_cast le_top)
    refine this.trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC i x) (norm_nonneg _)⟩

lemma neg (hA : UniSmooth w A) : UniSmooth w fun i p => -A i p := by
  simpa using hA.clm (-ContinuousLinearMap.id ℝ V)

lemma sub (hA : UniSmooth w A) (hB : UniSmooth w B) : UniSmooth w fun i p => A i p - B i p := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

/-- Products. -/
lemma bilin {A : ι → ℝ × ℝ → V} {B : ι → ℝ × ℝ → W} (hA : UniSmooth w A) (hB : UniSmooth w' B)
    (hw : ∀ i x, 0 ≤ w i x) (hw' : ∀ i x, 0 ≤ w' i x) (L : V →L[ℝ] W →L[ℝ] Z) :
    UniSmooth (fun i x => w i x * w' i x) fun i p => L (A i p) (B i p) :=
  ⟨fun i => (L.contDiff.comp (hA.smooth i)).clm_apply (hB.smooth i),
    fun i s t => by simp only [hA.per, hB.per], fun n => by
    choose C hC0 hC using fun n => hA.bound' hw n
    choose C' hC0' hC' using fun n => hB.bound' hw' n
    refine ⟨‖L‖ * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C j * C' (n - j),
      fun i x => ?_⟩
    refine (L.norm_iteratedFDeriv_le_of_bilinear (hA.smooth i) (hB.smooth i) x (n := n)
      (by exact_mod_cast le_top)).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (norm_nonneg _)
    have h1 := mul_le_mul (hC j i x) (hC' (n - j) i x) (norm_nonneg _)
      (mul_nonneg (hC0 j) (hw i x))
    calc _ = (n.choose j : ℝ) * (‖iteratedFDeriv ℝ j (A i) x‖ * ‖iteratedFDeriv ℝ (n - j) (B i) x‖)
          := by ring
      _ ≤ (n.choose j : ℝ) * (C j * w i x * (C' (n - j) * w' i x)) := by gcongr
      _ = _ := by ring⟩

/-- Derivatives. -/
lemma fderiv (hA : UniSmooth w A) (v : ℝ × ℝ) :
    UniSmooth w fun i p => _root_.fderiv ℝ (A i) p v := by
  have h1 : UniSmooth w fun i p => _root_.fderiv ℝ (A i) p := by
    refine ⟨fun i => (hA.smooth i).fderiv_right (m := ∞) le_rfl, fun i s t => ?_, fun n => ?_⟩
    · have h := fderiv_comp_add_right (𝕜 := ℝ) (f := A i) (x := (s, t)) ((0 : ℝ), (1 : ℝ))
      have e : (fun q => A i (q + ((0 : ℝ), (1 : ℝ)))) = A i := funext fun q => by
        rw [← hA.per i q.1 q.2]; congr 1; ext <;> simp
      rw [e] at h
      rw [h]; simp
    · obtain ⟨C, hC⟩ := hA.bound (n + 1)
      exact ⟨C, fun i x => by rw [norm_iteratedFDeriv_fderiv]; exact hC i x⟩
  exact h1.clm (ContinuousLinearMap.apply ℝ V v)

/-- Families of one function. -/
lemma of_const (F : ℝ × ℝ → V) (hF : ContDiff ℝ ∞ F) (hp : ∀ s t, F (s, t + 1) = F (s, t))
    {w : ℝ × ℝ → ℝ} (h : ∀ n, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n F x‖ ≤ C * w x) :
    UniSmooth (fun (_ : ι) => w) fun _ => F :=
  ⟨fun _ => hF, fun _ => hp, fun n => let ⟨C, hC⟩ := h n; ⟨C, fun _ => hC⟩⟩

/-- Bounded constants. -/
lemma const {c : ι → V} {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C) :
    UniSmooth (fun _ _ => 1) fun i (_ : ℝ × ℝ) => c i := by
  refine ⟨fun i => contDiff_const, fun i s t => rfl, fun n => ⟨max C 0, fun i x => ?_⟩⟩
  rw [mul_one]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero]; exact (hc i).trans (le_max_left _ _)
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

lemma reindex {κ : Type*} (h : UniSmooth w A) (e : κ → ι) :
    UniSmooth (fun j => w (e j)) fun j => A (e j) :=
  ⟨fun j => h.smooth _, fun j => h.per _, fun n => let ⟨C, hC⟩ := h.bound n; ⟨C, fun j => hC _⟩⟩

/-- Translations and reflections of the cylinder. -/
lemma comp_affine (h : UniSmooth w A) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (c : ι → ℝ × ℝ) :
    UniSmooth (fun i x => w i (c i + ε • x)) fun i x => A i (c i + ε • x) := by
  have hε' : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  refine ⟨fun i => (h.smooth i).comp (contDiff_const.add (contDiff_id.const_smul ε)),
    fun i s t => ?_, fun n => ?_⟩
  · have hq : ∀ s t, A i (s, t - 1) = A i (s, t) := fun s t => by
      rw [← h.per i s (t - 1), sub_add_cancel]
    rcases hε with rfl | rfl
    · have := h.per i ((c i).1 + s) ((c i).2 + t)
      convert this using 2 <;> ext <;> simp [add_assoc]
    · have := hq ((c i).1 - s) ((c i).2 - t)
      convert this using 2 <;> ext <;> simp <;> ring
  · obtain ⟨C, hC⟩ := h.bound n
    refine ⟨C, fun i x => ?_⟩
    have hs : ContDiff ℝ (n : WithTop ℕ∞) fun y => A i (c i + y) :=
      ((h.smooth i).comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast le_top)
    have e := congrFun (iteratedFDeriv_comp_const_smul ε hs) x
    rw [show iteratedFDeriv ℝ n (fun x => A i (c i + ε • x)) x =
      ε ^ n • iteratedFDeriv ℝ n (fun y => A i (c i + y)) (ε • x) from e, norm_smul, norm_pow, Real.norm_eq_abs, hε', one_pow, one_mul,
      iteratedFDeriv_comp_add_left]
    exact hC i _

end UniSmooth

end Smooth

/-! ## 3. Products with smooth families, composed with isometries of the cylinder -/

/-- A measure preserving map of the cylinder which acts on weak derivatives by a sign. -/
private structure CylMap (ε : ℝ) (τ : ℝ × ℝ → ℝ × ℝ) : Prop where
  mp : MeasurePreserving τ cyl cyl
  ds : ∀ {u g : ℝ × ℝ → ℝ}, MemLp u 2 cyl → MemLp g 2 cyl → HasWeakDeriv 1 0 u g →
    HasWeakDeriv 1 0 (fun x => u (τ x)) fun x => ε * g (τ x)
  dt : ∀ {u g : ℝ × ℝ → ℝ}, MemLp u 2 cyl → MemLp g 2 cyl → HasWeakDeriv 0 1 u g →
    HasWeakDeriv 0 1 (fun x => u (τ x)) fun x => ε * g (τ x)

private lemma cylMap_shT (R ϑ : ℝ) : CylMap 1 (Neck.shT R ϑ) where
  mp := Neck.measurePreserving_shT R ϑ
  ds hu hg h := by simpa using h.comp_shT hu.1 hg.1 R ϑ
  dt hu hg h := by simpa using h.comp_shT hu.1 hg.1 R ϑ

private lemma cylMap_rfT (R ϑ : ℝ) : CylMap (-1) (rfT R ϑ) where
  mp := Neck.measurePreserving_rfT R ϑ
  ds hu hg h := by simpa using h.comp_rfT hu.1 hg.1 R ϑ
  dt hu hg h := by simpa using h.comp_rfT hu.1 hg.1 R ϑ

private lemma uniH_mul_aux (hδ' : 0 ≤ δ') {ε : ℝ} {τ : ι → ℝ × ℝ → ℝ × ℝ}
    (hτ : ∀ i, CylMap ε (τ i)) {w : ι → ℝ × ℝ → ℝ} (hw : ∀ i x, 0 ≤ w i x) {K : ℝ}
    (hK : ∀ i x, w i x * wt δ' x ≤ K * wt δ (τ i x)) : ∀ {k : ℕ} {f A : ι → ℝ × ℝ → ℝ},
    UniH k δ f → UniSmooth w A → UniH k δ' fun i x => A i x * f i (τ i x) := by
  have zero : ∀ {k : ℕ} {f A : ι → ℝ × ℝ → ℝ}, UniH k δ f → UniSmooth w A → ∃ C : ℝ, ∀ i,
      MemLp (fun x => wt δ' x * (A i x * f i (τ i x))) 2 cyl ∧
        eLpNorm (fun x => wt δ' x * (A i x * f i (τ i x))) 2 cyl ≤ ENNReal.ofReal C := by
    intro k f A hf hA
    obtain ⟨C, hC⟩ := hf.weighted
    obtain ⟨B, hB0, hB⟩ := hA.bound' hw 0
    have key : ∀ i, ∀ x, ‖wt δ' x * (A i x * f i (τ i x))‖ ≤
        (B * |K|) * ‖wt δ (τ i x) * f i (τ i x)‖ := fun i x => by
      have h1 : |A i x| ≤ B * w i x := by simpa using hB i x
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ _)]
      calc wt δ' x * (|A i x| * |f i (τ i x)|) ≤ wt δ' x * (B * w i x * |f i (τ i x)|) := by
            gcongr; exact (wt_pos _ _).le
        _ = B * (w i x * wt δ' x) * |f i (τ i x)| := by ring
        _ ≤ B * (|K| * wt δ (τ i x)) * |f i (τ i x)| := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB0) (abs_nonneg _)
            exact (hK i x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (wt_pos _ _).le)
        _ = _ := by ring
    refine ⟨B * |K| * C, fun i => ?_⟩
    have hL := (hC i).1.comp_measurePreserving (hτ i).mp
    have hm : AEStronglyMeasurable (fun x => wt δ' x * (A i x * f i (τ i x))) cyl :=
      (continuous_wt _).aestronglyMeasurable.mul ((hA.smooth i).continuous.aestronglyMeasurable.mul
        ((hf.cls i).memLp.comp_measurePreserving (hτ i).mp).1)
    refine ⟨hL.of_le_mul hm (Eventually.of_forall (key i)), ?_⟩
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall (key i)) 2).trans ?_
    rw [ENNReal.ofReal_mul (p := B * |K|) (by positivity)]
    refine mul_le_mul_right ?_ _
    exact (eLpNorm_comp_measurePreserving (hC i).1.1 (hτ i).mp).le.trans (hC i).2
  intro k
  induction k with
  | zero =>
    intro f A hf hA
    obtain ⟨C, hC⟩ := zero hf hA
    refine UniH.of_weakDeriv hδ' (fun i => (hC i).1) fun a b hab => ?_
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact ⟨C, fun i => ⟨_, hasWeakDeriv_zero _, hC i⟩⟩
  | succ k ih =>
    intro f A hf hA
    obtain ⟨gs, gt, hgs, hgt, ds, dt⟩ := hf.deriv
    have hfk : UniH k δ f := hf.pred
    have hs := hA.fderiv (1, 0)
    have ht := hA.fderiv (0, 1)
    have hA' : UniSmooth w fun i x => ε * A i x := by
      simpa using hA.clm (ε • ContinuousLinearMap.id ℝ ℝ)
    have hL : ∀ i, MemLp (fun x => f i (τ i x)) 2 cyl := fun i =>
      (hf.cls i).memLp.comp_measurePreserving (hτ i).mp
    have hLs : ∀ i, MemLp (fun x => ε * gs i (τ i x)) 2 cyl := fun i =>
      ((hgs.cls i).memLp.comp_measurePreserving (hτ i).mp).const_mul ε
    have hLt : ∀ i, MemLp (fun x => ε * gt i (τ i x)) 2 cyl := fun i =>
      ((hgt.cls i).memLp.comp_measurePreserving (hτ i).mp).const_mul ε
    refine UniH.succ hδ' (zero hf hA)
      (fun i => hasWeakDeriv_mul_s ⟨hA.smooth i, hA.per i⟩ (hL i) (hLs i)
        ((hτ i).ds (hf.cls i).memLp (hgs.cls i).memLp (ds i)))
      (fun i => hasWeakDeriv_mul_t ⟨hA.smooth i, hA.per i⟩ (hL i) (hLt i)
        ((hτ i).dt (hf.cls i).memLp (hgt.cls i).memLp (dt i))) ?_ ?_
    · exact ((ih hgs hA').add (ih hfk hs)).congr' fun i x => by simp only [Ds]; ring
    · exact ((ih hgt hA').add (ih hfk ht)).congr' fun i x => by simp only [Dt]; ring

/-- **Products with smooth families, composed with translations or reflections**: if all
derivatives of `A_i` are bounded by `w_i` and `w_i(x) e^{δ'|s|} ≤ K e^{δ|c_i + ε s|}`, then
`f ↦ A_i(x) f(c_i + ε x)` maps bounded families in `H^{k,δ}` to bounded families in `H^{k,δ'}`. -/
theorem UniH.mul_affine {f A : ι → ℝ × ℝ → ℝ} (hf : UniH k δ f)
    (hp : ∀ i s t, f i (s, t + 1) = f i (s, t)) (hδ' : 0 ≤ δ') {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (c : ι → ℝ × ℝ) {w : ι → ℝ × ℝ → ℝ} (hA : UniSmooth w A) (hw : ∀ i x, 0 ≤ w i x) {K : ℝ}
    (hK : ∀ i x, w i x * wt δ' x ≤ K * wt δ (c i + ε • x)) :
    UniH k δ' fun i x => A i x * f i (c i + ε • x) := by
  have hpi : ∀ i s t (n : ℤ), f i (s, t + n) = f i (s, t) := fun i s t n => by
    have hper : Function.Periodic (fun t => f i (s, t)) 1 := fun t => hp i s t
    have h7 := hper.int_mul n t
    rwa [mul_one] at h7
  rcases hε with rfl | rfl
  · refine (uniH_mul_aux hδ' (τ := fun i => Neck.shT (-(c i).1) (-(c i).2)) (fun i => cylMap_shT _ _)
      hw (K := K) (fun i x => ?_) hf hA).congr' fun i x => ?_
    · have := hK i x
      simpa [wt, Neck.shT, add_comm] using this
    · obtain ⟨n, hn⟩ := Neck.rot_int (-(c i).2) x.2
      simp only [Neck.shT, hn]
      rw [hpi]
      congr 2
      ext <;> simp <;> ring
  · refine (uniH_mul_aux hδ' (τ := fun i => rfT (c i).1 (c i).2) (fun i => cylMap_rfT _ _)
      hw (K := K) (fun i x => ?_) hf hA).congr' fun i x => ?_
    · have := hK i x
      simpa [wt, rfT, sub_eq_add_neg] using this
    · obtain ⟨n, hn⟩ := Neck.rot_int' (c i).2 x.2
      simp only [rfT, hn]
      rw [hpi]
      congr 2
      ext <;> simp <;> ring

end GWMemoir.General
