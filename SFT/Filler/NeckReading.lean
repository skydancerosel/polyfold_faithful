import SFT.Filler.AntiGluing
import SFT.Filler.SmoothDecay

/-!
# Pairs of maps on the half-cylinders and functions

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–§4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11.

The elements `(h^x, h^y)` of the level `m` of `H^{ℓ,δ}(ℝ⁺ × S¹) × H^{ℓ,δ}(ℝ⁻ × S¹)` are restrictions of functions of the class `H^{ℓ+m,δ_m}(ℝ × S¹)`.  Here both components are read in a
coordinate `s > 0`: the second as `h^y(-s, -t)`.

* **`IsRep x f`**: the pair `f true`, `f false` of functions represents `x`; `IsRep.unique`, `IsRep.eq_on`, `IsRep.lin`, `IsRep.incl`.
* `exists_repFamily`: representatives, bounded on the unit ball; `exists_isRep`: bounded families of functions represent bounded families of pairs.
* **`exists_opFamily`**: linear operations on functions which preserve bounded families define families of operators with a common bound.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General GWMemoir.Neck
open SFT.Orbit (vecE SobModel)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι]

/-! ## 1. Tuples and functions with values in `ℝ × ℝ^ι` -/

section Tuples

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k)

/-- The continuous representative of a tuple. -/
def cv (u : Option ι → H k hd) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι := vecE ι fun o => evC hk (u o) y

lemma cv_add_smul (r : ℝ) (u v : Option ι → H k hd) (y : ℝ × ℝ) : cv hk (r • u + v) y = r • cv hk u y + cv hk v y := by
  simp only [cv, ← map_smul, ← map_add]
  congr 1; funext o
  exact (map_add (evL hk y) (r • u o) (v o)).trans (congrArg (· + _) (map_smul (evL hk y) r (u o)))

variable {I : Type*}

/-- Bounded families of tuples. -/
lemma uniCyl_cv {u : I → Option ι → H k hd} {C : ℝ} (hu : ∀ i, ‖u i‖ ≤ C) : UniCyl k d fun i => cv hk (u i) := by
  have h1 : ∀ o, UniCyl k d fun i => evC hk (u i o) := fun o =>
    ⟨fun i => continuous_evC hk _, fun i => evC_per hk _, fun L => by
      have h2 : UniH k d fun i => evC hk (u i o) := ⟨C, fun i => ⟨hd, u i o, evC_ae hk _, (norm_le_pi_norm _ o).trans (hu i)⟩⟩
      refine (h2.const_mul (c := fun _ => L 1) (B := |L 1|) fun _ => le_rfl).congr' fun i p => ?_
      conv_rhs => rw [← mul_one (evC hk (u i o) p), ← smul_eq_mul, map_smul, smul_eq_mul]
      rw [mul_comm]⟩
  classical
  have h3 : ∀ s : Finset (Option ι), UniCyl k d fun i y => vecE ι (∑ o ∈ s, Pi.single o (evC hk (u i o) y)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using UniCyl.zero (ι := I) (V := SFT.Orbit.Tgt ι) (k := k) hd
    | insert o s ho ih =>
      simp only [Finset.sum_insert ho, map_add]
      exact ((h1 o).clm ((vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι).comp (ContinuousLinearMap.single ℝ (fun _ : Option ι => ℝ) o))).add ih
  refine (h3 Finset.univ).congr fun i y => ?_
  rw [cv]; congr 1
  exact Finset.univ_sum_single (fun o => evC hk (u i o) y)

lemma cylClass_cv (u : Option ι → H k hd) : CylClass k d (cv hk u) := (uniCyl_cv hk (I := Unit) (u := fun _ => u) fun _ => le_rfl).member ()

/-- Families over `κ × Bool`. -/
lemma uniCyl_bool {κ : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {d : ℝ} {F : κ → Bool → ℝ × ℝ → V} (h1 : UniCyl k d fun i => F i false) (h2 : UniCyl k d fun i => F i true) :
    UniCyl k d fun i : κ × Bool => F i.1 i.2 := by
  refine ⟨fun ⟨i, b⟩ => ?_, fun ⟨i, b⟩ => ?_, fun L => ?_⟩
  · cases b; exacts [h1.cont i, h2.cont i]
  · cases b; exacts [h1.per i, h2.per i]
  · obtain ⟨C, hC⟩ := h1.cls L
    obtain ⟨C', hC'⟩ := h2.cls L
    refine ⟨max C C', fun ⟨i, b⟩ => ?_⟩
    cases b
    · obtain ⟨hδ, a, ha, hb⟩ := hC i; exact ⟨hδ, a, ha, hb.trans (le_max_left _ _)⟩
    · obtain ⟨hδ, a, ha, hb⟩ := hC' i; exact ⟨hδ, a, ha, hb.trans (le_max_right _ _)⟩

lemma refl_uniSmooth : UniSmooth (fun (_ : I) (_ : ℝ × ℝ) => (1 : ℝ)) fun _ _ => (1 : ℝ) := .const (C := 1) fun _ => by simp

/-- The reflection `(s, t) ↦ (-s, -t)`. -/
lemma uniCyl_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : I → ℝ × ℝ → V} (hd : 0 ≤ d) (h : UniCyl k d F) :
    UniCyl k d fun i y => F i (-y) := by
  refine (h.smul_affine hd (ε := -1) (Or.inr rfl) (fun _ => 0) refl_uniSmooth (fun _ _ => zero_le_one) (K := 1) fun i x => ?_).congr fun i x => ?_
  · simp [wt]
  · simp

lemma cylClass_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : ℝ × ℝ → V} (hd : 0 ≤ d) (h : CylClass k d F) : CylClass k d fun y => F (-y) :=
  (uniCyl_neg (I := Unit) hd h.uni).member ()

/-- Bounded families of functions come from bounded families of tuples. -/
lemma exists_cv {F : I → ℝ × ℝ → SFT.Orbit.Tgt ι} (hF : UniCyl k d F) : ∃ C, ∀ i, ∃ u : Option ι → H k hd, cv hk u = F i ∧ ‖u‖ ≤ C := by
  let L : Option ι → SFT.Orbit.Tgt ι →L[ℝ] ℝ := fun o => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) o).comp ((vecE ι).symm : SFT.Orbit.Tgt ι →L[ℝ] (Option ι → ℝ))
  choose C hC using fun o => hF.cls (L o)
  choose hd' a ha ha' using hC
  refine ⟨∑ o, |C o|, fun i => ⟨fun o => a o i, funext fun y => ?_, ?_⟩⟩
  · have h1 : ∀ o, evC hk (a o i) = fun p => L o (F i p) := fun o =>
      evC_eq hk _ ((L o).continuous.comp (hF.cont i)) (fun s t => by rw [hF.per]) (ha o i)
    simp only [cv, h1]
    exact (vecE ι).apply_symm_apply (F i y)
  · refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun o => ?_
    exact ((ha' o i).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun o => |C o|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o))

/-- Periodic continuous functions which agree almost everywhere on `I × S¹`, `I` open. -/
lemma eqOn_of_ae {f g : ℝ × ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hf : Continuous f) (hg : Continuous g) (pf : ∀ s t, f (s, t + 1) = f (s, t)) (pg : ∀ s t, g (s, t + 1) = g (s, t))
    (h : ∀ᵐ y ∂cyl, y.1 ∈ J → f y = g y) {y : ℝ × ℝ} (hy : y.1 ∈ J) : f y = g y := by
  have hO : IsOpen (J ×ˢ Ioo (0 : ℝ) 1) := hJ.prod isOpen_Ioo
  have h1 : EqOn (fun y => (f y - g y)) 0 (J ×ˢ Ioo (0 : ℝ) 1) := by
    have h2 : (volume : Measure (ℝ × ℝ)).restrict (J ×ˢ Ioo (0 : ℝ) 1) ≤ cyl := by
      rw [cyl_eq_vol_restrict]
      exact Measure.restrict_mono (Set.prod_mono (subset_univ _) Ioo_subset_Ioc_self) le_rfl
    have h3 : (fun y => f y - g y) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (J ×ˢ Ioo (0 : ℝ) 1)] fun _ => 0 := by
      filter_upwards [Measure.AbsolutelyContinuous.ae_le (Measure.absolutelyContinuous_of_le h2) h, ae_restrict_mem hO.measurableSet] with y e hy
      exact sub_eq_zero.2 (e hy.1)
    exact Measure.eqOn_open_of_ae_eq h3 hO (hf.sub hg).continuousOn continuousOn_const
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, f (y.1, t) = g (y.1, t) := fun t ht => by
    have h3 : t ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
    have h4 : IsClosed {t : ℝ | f (y.1, t) = g (y.1, t)} := isClosed_eq (hf.comp (by fun_prop)) (hg.comp (by fun_prop))
    exact h4.closure_subset_iff.2 (fun t ht => sub_eq_zero.1 (h1 (x := (y.1, t)) ⟨hy, ht⟩)) h3
  have h3 : ∀ {f : ℝ × ℝ → ℝ}, (∀ s t, f (s, t + 1) = f (s, t)) → f y = f (y.1, Int.fract y.2) := fun {f} pf => by
    have h4 : Function.Periodic (fun t => f (y.1, t)) 1 := pf y.1
    have h5 := h4.sub_zsmul_eq ⌊y.2⌋ (x := y.2)
    rw [zsmul_eq_mul, mul_one] at h5
    exact h5.symm
  rw [h3 pf, h3 pg]
  exact h2 _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

end Tuples

/-! ## 2. Representatives of pairs -/

section Pairs

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} (hk : 2 ≤ ℓ + m)

/-- **The functions `f true`, `f false` represent the pair** `x = (h^x, h^y)`: `f true (s, t) = h^x(s, t)`, `f false (s, t) = h^y(-s, -t)` for `s > 0`. -/
structure IsRep (x : (pairSc ℓ δ h0 hmono (Option ι)) m) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) : Prop where
  cls : ∀ b, CylClass (ℓ + m) (δ m) (f b)
  ex : ∃ u v : Cyl ℓ δ h0 hmono (Option ι) m, x = pr m u v ∧ ∀ y : ℝ × ℝ, 0 < y.1 → f true y = cv hk u y ∧ f false y = cv hk v (-y)

/-- The functions of a pair of tuples. -/
def repF (u v : Cyl ℓ δ h0 hmono (Option ι) m) (b : Bool) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι := if b then cv hk u y else cv hk v (-y)

lemma isRep_repF (u v : Cyl ℓ δ h0 hmono (Option ι) m) : IsRep hk (pr m u v) (repF hk u v) where
  cls b := by
    cases b
    · exact cylClass_neg (δ_nonneg δ h0 hmono m) (cylClass_cv hk v)
    · exact cylClass_cv hk u
  ex := ⟨u, v, rfl, fun y _ => ⟨rfl, rfl⟩⟩

/-- Equality of pairs in terms of the functions. -/
lemma pr_eq_iff (u v u' v' : Cyl ℓ δ h0 hmono (Option ι) m) : pr m u v = pr m u' v' ↔ ∀ y : ℝ × ℝ, 0 < y.1 → cv hk u y = cv hk u' y ∧ cv hk v (-y) = cv hk v' (-y) := by
  have e1 : ∀ (a b : H (ℓ + m) (δ_nonneg δ h0 hmono m)), qPo ℓ δ h0 hmono m a = qPo ℓ δ h0 hmono m b ↔ ∀ y : ℝ × ℝ, 0 < y.1 → evC hk a y = evC hk b y := fun a b => by
    refine ((SFT.Orbit.modP ℓ δ h0 hmono).π_eq_iff (m := m) a b).trans ⟨fun h y hy => ?_, fun h => ?_⟩
    · refine eqOn_of_ae isOpen_Ioi (continuous_evC hk a) (continuous_evC hk b) (evC_per hk a) (evC_per hk b) ?_ hy
      filter_upwards [h, evC_ae hk a, evC_ae hk b] with y e1 e2 e3 hy
      exact e2.symm.trans ((e1 hy).trans e3)
    · filter_upwards [evC_ae hk a, evC_ae hk b] with y e2 e3 hy
      exact e2.trans ((h y hy).trans e3.symm)
  have e2 : ∀ (a b : H (ℓ + m) (δ_nonneg δ h0 hmono m)), qNo ℓ δ h0 hmono m a = qNo ℓ δ h0 hmono m b ↔ ∀ y : ℝ × ℝ, 0 < y.1 → evC hk a (-y) = evC hk b (-y) := fun a b => by
    refine ((SFT.Orbit.modN ℓ δ h0 hmono).π_eq_iff (m := m) a b).trans ⟨fun h y hy => ?_, fun h => ?_⟩
    · refine eqOn_of_ae isOpen_Iio (continuous_evC hk a) (continuous_evC hk b) (evC_per hk a) (evC_per hk b) ?_ (y := -y) (neg_neg_of_pos hy)
      filter_upwards [h, evC_ae hk a, evC_ae hk b] with y e1 e2 e3 hy
      exact e2.symm.trans ((e1 hy).trans e3)
    · filter_upwards [evC_ae hk a, evC_ae hk b] with y e2 e3 hy
      have := h (-y) (neg_pos.2 hy)
      rw [neg_neg] at this
      exact e2.trans (this.trans e3.symm)
  have e3 : ∀ a b : Option ι → H (ℓ + m) (δ_nonneg δ h0 hmono m), ∀ y, cv hk a y = cv hk b y ↔ ∀ o, evC hk (a o) y = evC hk (b o) y := fun a b y =>
    (vecE ι).injective.eq_iff.trans funext_iff
  simp only [e3]
  refine Prod.ext_iff.trans ((and_congr funext_iff funext_iff).trans ?_)
  constructor
  · exact fun h y hy => ⟨fun o => (e1 _ _).1 (h.1 o) y hy, fun o => (e2 _ _).1 (h.2 o) y hy⟩
  · exact fun h => ⟨fun o => (e1 _ _).2 fun y hy => (h y hy).1 o, fun o => (e2 _ _).2 fun y hy => (h y hy).2 o⟩

variable {hk} {x x' : (pairSc ℓ δ h0 hmono (Option ι)) m} {f f' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}

/-- **The functions determine the pair.** -/
theorem IsRep.unique (h : IsRep hk x f) (h' : IsRep hk x' f') (e : ∀ b (y : ℝ × ℝ), 0 < y.1 → f b y = f' b y) : x = x' := by
  obtain ⟨u, v, rfl, h1⟩ := h.ex
  obtain ⟨u', v', rfl, h2⟩ := h'.ex
  exact (pr_eq_iff hk _ _ _ _).2 fun y hy => ⟨by rw [← (h1 y hy).1, ← (h2 y hy).1, e _ y hy], by rw [← (h1 y hy).2, ← (h2 y hy).2, e _ y hy]⟩

/-- The pair determines the functions for `s > 0`. -/
theorem IsRep.eq_on (h : IsRep hk x f) (h' : IsRep hk x f') (b : Bool) {y : ℝ × ℝ} (hy : 0 < y.1) : f b y = f' b y := by
  obtain ⟨u, v, e, h1⟩ := h.ex
  obtain ⟨u', v', e', h2⟩ := h'.ex
  have h3 := (pr_eq_iff hk _ _ _ _).1 (e.symm.trans e') y hy
  cases b
  · rw [(h1 y hy).2, (h2 y hy).2, h3.2]
  · rw [(h1 y hy).1, (h2 y hy).1, h3.1]

lemma IsRep.congr (h : IsRep hk x f) (h' : ∀ b, CylClass (ℓ + m) (δ m) (f' b)) (e : ∀ b (y : ℝ × ℝ), 0 < y.1 → f' b y = f b y) : IsRep hk x f' := by
  obtain ⟨u, v, e', h1⟩ := h.ex
  exact ⟨h', u, v, e', fun y hy => ⟨(e _ y hy).trans (h1 y hy).1, (e _ y hy).trans (h1 y hy).2⟩⟩

theorem IsRep.lin (h : IsRep hk x f) (h' : IsRep hk x' f') (r : ℝ) : IsRep hk (r • x + x') fun b y => r • f b y + f' b y := by
  obtain ⟨u, v, rfl, h1⟩ := h.ex
  obtain ⟨u', v', rfl, h2⟩ := h'.ex
  refine ⟨fun b => ((h.cls b).const_smul r).add (h'.cls b), r • u + u', r • v + v', Prod.ext (funext fun o => ?_) (funext fun o => ?_), fun y hy => ?_⟩
  · exact ((map_add (qPo ℓ δ h0 hmono m) (r • u o) (u' o)).trans (congrArg (· + _) (map_smul (qPo ℓ δ h0 hmono m) r (u o)))).symm
  · exact ((map_add (qNo ℓ δ h0 hmono m) (r • v o) (v' o)).trans (congrArg (· + _) (map_smul (qNo ℓ δ h0 hmono m) r (v o)))).symm
  · rw [cv_add_smul, cv_add_smul, (h1 y hy).1, (h1 y hy).2, (h2 y hy).1, (h2 y hy).2]; exact ⟨rfl, rfl⟩

/-- The inclusions of the levels do not change the functions. -/
theorem IsRep.incl {hk' : 2 ≤ ℓ + (m + 1)} {x : (pairSc ℓ δ h0 hmono (Option ι)) (m + 1)} (h : IsRep hk' x f) : IsRep hk ((pairSc ℓ δ h0 hmono (Option ι)).incl m x) f := by
  obtain ⟨u, v, rfl, h1⟩ := h.ex
  have hd := δ_nonneg δ h0 hmono m
  have hd' := δ_nonneg δ h0 hmono (m + 1)
  have hle : δ m ≤ δ (m + 1) := hmono.monotone (Nat.le_succ m)
  let j : H (ℓ + (m + 1)) hd' → H (ℓ + m) hd := inclH hd hd' (by omega : ℓ + m ≤ ℓ + (m + 1)) hle
  have hj : ∀ w y, evC hk (j w) y = evC hk' w y := fun w y => congrFun (evC_congr_val hk hk' (valCLM_inclH hd hd' (by omega : ℓ + m ≤ ℓ + (m + 1)) hle w)) y
  refine ⟨fun b => (h.cls b).mono (by omega) hd hle, fun o => j (u o), fun o => j (v o), rfl, fun y hy => ?_⟩
  rw [(h1 y hy).1, (h1 y hy).2]
  simp only [cv, hj, and_self]

/-! ## 3. Families -/

variable (hk)

/-- **Representatives**, bounded on the unit ball. -/
theorem exists_repFamily : ∃ f : (pairSc ℓ δ h0 hmono (Option ι)) m → Bool → ℝ × ℝ → SFT.Orbit.Tgt ι, (∀ x, IsRep hk x (f x)) ∧
    ∀ (κ : Type) (x : κ → (pairSc ℓ δ h0 hmono (Option ι)) m) (C : ℝ), (∀ i, ‖x i‖ ≤ C) → UniCyl (ℓ + m) (δ m) fun (i : κ × Bool) => f (x i.1) i.2 := by
  obtain ⟨C₁, -, h1⟩ := (qPo ℓ δ h0 hmono m).exists_preimage_norm_le (Submodule.mkQ_surjective _)
  obtain ⟨C₂, -, h2⟩ := (qNo ℓ δ h0 hmono m).exists_preimage_norm_le (Submodule.mkQ_surjective _)
  choose p1 hp1 hp1' using h1
  choose p2 hp2 hp2' using h2
  let u : (pairSc ℓ δ h0 hmono (Option ι)) m → Cyl ℓ δ h0 hmono (Option ι) m := fun x o => p1 (x.1 o)
  let v : (pairSc ℓ δ h0 hmono (Option ι)) m → Cyl ℓ δ h0 hmono (Option ι) m := fun x o => p2 (x.2 o)
  have hx : ∀ x, x = pr m (u x) (v x) := fun x => Prod.ext (funext fun o => (hp1 _).symm) (funext fun o => (hp2 _).symm)
  refine ⟨fun x => repF hk (u x) (v x), fun x => ?_, fun κ x C hC => ?_⟩
  · have := isRep_repF hk (u x) (v x)
    rwa [← hx] at this
  · have b1 : ∀ i, ‖u (x i)‖ ≤ |C₁| * C := fun i => (pi_norm_le_iff_of_nonneg (by have := (norm_nonneg _).trans (hC i); positivity)).2 fun o =>
      ((hp1' _).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (((norm_le_pi_norm (x i).1 o).trans (norm_fst_le (x i))).trans (hC i)) (abs_nonneg _))
    have b2 : ∀ i, ‖v (x i)‖ ≤ |C₂| * C := fun i => (pi_norm_le_iff_of_nonneg (by have := (norm_nonneg _).trans (hC i); positivity)).2 fun o =>
      ((hp2' _).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (((norm_le_pi_norm (x i).2 o).trans (norm_snd_le (x i))).trans (hC i)) (abs_nonneg _))
    have u1 := uniCyl_cv hk b1
    have u2 := uniCyl_neg (δ_nonneg δ h0 hmono m) (uniCyl_cv hk b2)
    exact uniCyl_bool (F := fun i => repF hk (u (x i)) (v (x i))) u2 u1

/-- **Bounded families of functions represent bounded families of pairs.** -/
theorem exists_isRep {κ : Type*} {F : κ × Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hF : UniCyl (ℓ + m) (δ m) F) :
    ∃ C, ∀ i, ∃ x : (pairSc ℓ δ h0 hmono (Option ι)) m, IsRep hk x (fun b => F (i, b)) ∧ ‖x‖ ≤ C := by
  obtain ⟨C₁, h1⟩ := exists_cv (hd := δ_nonneg δ h0 hmono m) hk (hF.reindex fun i : κ => (i, true))
  obtain ⟨C₂, h2⟩ := exists_cv (hd := δ_nonneg δ h0 hmono m) hk (uniCyl_neg (δ_nonneg δ h0 hmono m) (hF.reindex fun i : κ => (i, false)))
  refine ⟨max (‖qPo ℓ δ h0 hmono m‖ * C₁) (‖qNo ℓ δ h0 hmono m‖ * C₂), fun i => ?_⟩
  obtain ⟨u, hu, hu'⟩ := h1 i
  obtain ⟨v, hv, hv'⟩ := h2 i
  refine ⟨pr m u v, ⟨fun b => hF.member (i, b), u, v, rfl, fun y _ => ⟨by rw [hu], (by rw [hv]; change _ = F (i, false) (- -y); rw [neg_neg])⟩⟩, ?_⟩
  refine max_le_max ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hu'))).2 fun o => ?_
    exact ((qPo ℓ δ h0 hmono m).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm u o).trans hu') (norm_nonneg _))
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hv'))).2 fun o => ?_
    exact ((qNo ℓ δ h0 hmono m).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm v o).trans hv') (norm_nonneg _))

end Pairs

/-! ## 4. Families of operators -/

section Ops

variable {ℓ ℓ' : ℕ} {δ δ' : ℕ → ℝ} {h0 : 0 ≤ δ 0} {h0' : 0 ≤ δ' 0} {hmono : StrictMono δ} {hmono' : StrictMono δ'} {m m' : ℕ} (hk : 2 ≤ ℓ + m) (hk' : 2 ≤ ℓ' + m') {Λ : Type}

/-- **Linear operations on functions, which preserve bounded families, define a bounded family of operators.** -/
theorem exists_opFamily (Φ : Λ → (Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) → Bool → ℝ × ℝ → SFT.Orbit.Tgt ι)
    (hb : ∀ (κ : Type) (e : κ → Λ) (f : κ × Bool → ℝ × ℝ → SFT.Orbit.Tgt ι), UniCyl (ℓ + m) (δ m) f → UniCyl (ℓ' + m') (δ' m') fun i : κ × Bool => Φ (e i.1) (fun b => f (i.1, b)) i.2)
    (hl : ∀ l (r : ℝ) (f f' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι), (∀ b, CylClass (ℓ + m) (δ m) (f b)) → (∀ b, CylClass (ℓ + m) (δ m) (f' b)) →
      ∀ b (y : ℝ × ℝ), 0 < y.1 → Φ l (fun b y => r • f b y + f' b y) b y = r • Φ l f b y + Φ l f' b y)
    (hc : ∀ l (f f' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι), (∀ b (y : ℝ × ℝ), 0 < y.1 → f b y = f' b y) → ∀ b (y : ℝ × ℝ), 0 < y.1 → Φ l f b y = Φ l f' b y) :
    ∃ T : Λ → (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ' δ' h0' hmono' (Option ι)) m', (∃ C, ∀ l, ‖T l‖ ≤ C) ∧ ∀ l x f, IsRep hk x f → IsRep hk' (T l x) (Φ l f) := by
  let X := (pairSc ℓ δ h0 hmono (Option ι)) m
  obtain ⟨F, hF, hF'⟩ := exists_repFamily (ι := ι) (h0 := h0) (hmono := hmono) hk
  -- the class of the functions
  have hcls : ∀ l f, (∀ b, CylClass (ℓ + m) (δ m) (f b)) → ∀ b, CylClass (ℓ' + m') (δ' m') (Φ l f b) := fun l f hf b => by
    have h1 : UniCyl (ℓ + m) (δ m) fun i : Unit × Bool => f i.2 := uniCyl_bool (F := fun _ : Unit => f) (hf false).uni (hf true).uni
    exact (hb Unit (fun _ => l) _ h1).member ((), b)
  have hex : ∀ l f, (∀ b, CylClass (ℓ + m) (δ m) (f b)) → ∃ y : (pairSc ℓ' δ' h0' hmono' (Option ι)) m', IsRep hk' y (Φ l f) := fun l f hf => by
    have h1 : UniCyl (ℓ' + m') (δ' m') fun i : Unit × Bool => Φ l f i.2 := uniCyl_bool (F := fun _ : Unit => Φ l f) (hcls l f hf false).uni (hcls l f hf true).uni
    obtain ⟨C, h2⟩ := exists_isRep (h0 := h0') (hmono := hmono') hk' h1
    exact ⟨_, (h2 ()).choose_spec.1⟩
  choose! A hA using hex
  have hA1 : ∀ l x f, IsRep hk x f → IsRep hk' (A l (F x)) (Φ l f) := fun l x f h =>
    (hA l (F x) (hF x).cls).congr (hcls l f h.cls) fun b y hy => hc l _ _ (fun b y hy => h.eq_on (hF x) b hy) b y hy
  let L : Λ → X →ₗ[ℝ] (pairSc ℓ' δ' h0' hmono' (Option ι)) m' := fun l => LinearMap.mk
    ⟨fun x => A l (F x), fun x x' => by
      have h1 := (hF x).lin (hF x') 1
      have h2 := hA1 l _ _ h1
      rw [one_smul] at h2
      have h3 := (hA1 l x _ (hF x)).lin (hA1 l x' _ (hF x')) 1
      rw [one_smul] at h3
      exact h2.unique h3 fun b y hy => hl l 1 _ _ (hF x).cls (hF x').cls b y hy⟩ fun r x => by
      have h1 := (hF x).lin (hF 0) r
      have h2 := hA1 l _ _ h1
      rw [add_zero] at h2
      have z0 : A l (F 0) = 0 := by
        have h4 := (hF 0).lin (hF 0) 1
        have h5 := hA1 l _ _ h4
        rw [one_smul, add_zero] at h5
        have h6 := (hA1 l 0 _ (hF 0)).lin (hA1 l 0 _ (hF 0)) 1
        have h7 := h5.unique h6 fun b y hy => hl l 1 _ _ (hF 0).cls (hF 0).cls b y hy
        rw [one_smul] at h7
        exact left_eq_add.1 h7
      have h3 := (hA1 l x _ (hF x)).lin (hA1 l 0 _ (hF 0)) r
      rw [z0, add_zero] at h3
      exact h2.unique h3 fun b y hy => hl l r _ _ (hF x).cls (hF 0).cls b y hy
  -- the bound
  obtain ⟨C, hC⟩ := exists_isRep (h0 := h0') (hmono := hmono') hk'
    (hb (Λ × Metric.closedBall (0 : X) 1) Prod.fst (fun i => F i.1.2.1 i.2) (hF' _ (fun i : Λ × Metric.closedBall (0 : X) 1 => i.2.1) 1 fun i => mem_closedBall_zero_iff.1 i.2.2))
  have hb1 : ∀ l x, ‖x‖ ≤ 1 → ‖L l x‖ ≤ |C| := fun l x hx => by
    obtain ⟨y, hy, hy'⟩ := hC (l, ⟨x, mem_closedBall_zero_iff.2 hx⟩)
    have : L l x = y := (hA1 l x _ (hF x)).unique hy fun _ _ _ => rfl
    rw [this]; exact hy'.trans (le_abs_self _)
  have hb2 : ∀ l x, ‖L l x‖ ≤ |C| * ‖x‖ := fun l x => by
    by_cases hx : x = 0
    · simp [hx]
    · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have h2 := hb1 l (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1])
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (norm_pos_iff.2 hx)] at h2
      rwa [mul_comm]
  exact ⟨fun l => (L l).mkContinuous |C| (hb2 l), ⟨|C|, fun l => LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _⟩, fun l x f h => hA1 l x f h⟩

end Ops

end SFT.Filler
