import GWMemoir.P1WId8
import GWMemoir.P1NZeroReg

/-!
# The classes `H^{k,δ}` on the end of a half-cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 and §1.2
(pp. 3–8): the weighted classes in holomorphic polar coordinates at a nodal point.

* `P1WiH k δ f`: `f` is almost everywhere an element of `H^{k,δ}(ℝ × S¹)`; sums, products;
  `p1wi_H_of_cont`: a continuous periodic function with weak derivatives in the weighted spaces;
* `P1WiEnd k δ F`: `F(s, t)`, given for large `s`, continuous and `1`-periodic in `t`, is of class
  `H^{k,δ}` for large `s`;
* `P1WiMu F F₀`: `F → F₀` for `s → ∞` and `F - F₀` is of class `H^{3,0}`; `P1WiMu.bilin`: such `F`
  are multipliers of the class `(2, δ)`; `P1WiMu.comp`, `p1wi_mu_smooth`;
* **`p1wi_end_transfer`**: independence of the holomorphic coordinate.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck AreaR

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

/-! ## 1. Elements of `H^{k,δ}` -/

/-- **`f` is almost everywhere an element of `H^{k,δ}(ℝ × S¹)`.** -/
def P1WiH (k : ℕ) (δ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ (hδ : 0 ≤ δ) (a : H k hδ), (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] f

section Scalar

variable {k : ℕ} {δ : ℝ} {f g : ℝ × ℝ → ℝ}

lemma P1WiH.memLp (h : P1WiH k δ f) : MemLp f 2 cyl := by
  obtain ⟨hδ, a, ha⟩ := h
  exact (Lp.memLp (H.val a)).ae_eq ha

lemma P1WiH.memH (h : P1WiH k δ f) : MemH k δ f := by
  obtain ⟨hδ, a, ha⟩ := h
  exact memH_congr (H.toSub a).2 ha

lemma p1wi_H_of (hδ : 0 ≤ δ) (hL : MemLp f 2 cyl) (h : MemH k δ f) : P1WiH k δ f :=
  ⟨hδ, Hsub.toH ⟨hL.toLp f, mem_Hsub_toLp hδ hL h⟩, hL.coeFn_toLp⟩

lemma P1WiH.congr (h : P1WiH k δ f) (hfg : f =ᵐ[cyl] g) : P1WiH k δ g := by
  obtain ⟨hδ, a, ha⟩ := h
  exact ⟨hδ, a, ha.trans hfg⟩

lemma P1WiH.congr' (h : P1WiH k δ f) (hfg : ∀ p, f p = g p) : P1WiH k δ g :=
  h.congr (Eventually.of_forall hfg)

lemma P1WiH.mono {m : ℕ} (hm : m ≤ k) (h : P1WiH k δ f) : P1WiH m δ f :=
  p1wi_H_of h.choose h.memLp fun a b hab => h.memH a b (hab.trans hm)

lemma P1WiH.add (hf : P1WiH k δ f) (hg : P1WiH k δ g) : P1WiH k δ fun p => f p + g p := by
  obtain ⟨hδ, a, ha⟩ := hf
  obtain ⟨hδ', b, hb⟩ := hg
  refine ⟨hδ, a + b, ?_⟩
  filter_upwards [val_add_ae a b, ha, hb] with p h1 h2 h3
  exact h1.trans (congrArg₂ (· + ·) h2 h3)

lemma P1WiH.smul (c : ℝ) (hf : P1WiH k δ f) : P1WiH k δ fun p => c * f p := by
  obtain ⟨hδ, a, ha⟩ := hf
  refine ⟨hδ, c • a, ?_⟩
  filter_upwards [val_smul_ae c a, ha] with p h1 h2
  exact h1.trans (congrArg (c * ·) h2)

lemma p1wi_H_zero (hδ : 0 ≤ δ) : P1WiH k δ fun _ => 0 :=
  ⟨hδ, 0, val_zero_ae.trans (Eventually.of_forall fun _ => rfl)⟩

lemma P1WiH.sum {ι : Type*} (s : Finset ι) (hδ : 0 ≤ δ) {F : ι → ℝ × ℝ → ℝ}
    (h : ∀ i ∈ s, P1WiH k δ (F i)) : P1WiH k δ fun p => ∑ i ∈ s, F i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using p1wi_H_zero (k := k) hδ
  | insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr' fun p => ?_
    rw [Finset.sum_insert hi]

/-- **The product of the classes `(3, 0)` and `(2, δ)`.** -/
lemma P1WiH.mul (hf : P1WiH 3 0 f) (hg : P1WiH 2 δ g) : P1WiH 2 δ fun p => f p * g p := by
  obtain ⟨h0, a, ha⟩ := hf
  obtain ⟨hδ, b, hb⟩ := hg
  obtain ⟨c, hc, -⟩ := SobAlg.exists_mul (m := 3) (k := 2) le_rfl le_rfl (by norm_num) h0 hδ a b
  have h : P1WiH 2 (0 + δ) fun p => f p * g p :=
    ⟨add_nonneg h0 hδ, c, hc.trans (by filter_upwards [ha, hb] with p h1 h2; rw [h1, h2])⟩
  rwa [zero_add] at h

/-- Multiplication by the cut-off `β(s - a)`. -/
lemma P1WiH.cut (hf : P1WiH k δ f) (a : ℝ) : P1WiH k δ fun p => β (p.1 - a) * f p := by
  obtain ⟨hδ, u, hu⟩ := hf
  have hχ := areaQ_mult_tr a k
  have hmem : MemH k δ (mulχ _ hχ ((H.toSub u : Hsub k hδ) : Lp ℝ 2 cyl)) := mulχ_mem hχ (H.toSub u)
  have hae : (mulχ _ hχ ((H.toSub u : Hsub k hδ) : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => β (p.1 - a) * f p := by
    filter_upwards [coeFn_mulχ _ hχ ((H.toSub u : Hsub k hδ) : Lp ℝ 2 cyl), hu] with x h1 h2
    rw [h1]; exact congrArg _ h2
  exact (p1wi_H_of hδ (Lp.memLp _) hmem).congr hae

/-- A continuous periodic function is bounded on `|s| ≤ R`. -/
lemma p1wi_per_bdd (hc : Continuous f) (hp : ∀ s t, f (s, t + 1) = f (s, t)) (R : ℝ) :
    ∃ M, ∀ p : ℝ × ℝ, |p.1| ≤ R → |f p| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun p hpR => ?_⟩
  have hper : Function.Periodic (fun t => f (p.1, t)) 1 := fun t => hp p.1 t
  have h1 : f p = f (p.1, Int.fract p.2) := by
    have h2 := hper.sub_int_mul_eq (x := p.2) ⌊p.2⌋
    rw [mul_one] at h2
    exact h2.symm
  rw [h1]
  exact hM _ ⟨abs_le.1 hpR, (Int.fract_nonneg _), (Int.fract_lt_one _).le⟩

/-- **A continuous periodic function with weak derivatives in the weighted `L²`-spaces** is an
element of `H^{k,δ}`. -/
theorem p1wi_H_of_cont (hδ : 0 ≤ δ) (hc : Continuous f) (hp : ∀ s t, f (s, t + 1) = f (s, t))
    (h : MemH k δ f) : P1WiH k δ f := by
  obtain ⟨g, hg, hgw⟩ := h 0 0 (Nat.zero_le _)
  have hg2 : MemLp g 2 cyl := memLp_of_weighted hδ hgw
  have key : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Icc (-(n : ℝ)) n → f x = g x := by
    intro n
    obtain ⟨χ, hχ, hχ0, hχ1, hχb⟩ :=
      exists_cutoff (a := -(n : ℝ) - 1) (b := n + 1) (c := -(n : ℝ)) (d := n) (by linarith)
        (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by linarith)
    have hχab : ∀ s, |χ s| ≤ 1 := fun s => abs_le.2 ⟨by linarith [(hχb s).1], (hχb s).2⟩
    have hsm : SmPer (fun x : ℝ × ℝ => χ x.1) := ⟨hχ.comp contDiff_fst, fun _ _ => rfl⟩
    obtain ⟨M, hM⟩ := p1wi_per_bdd hc hp (n + 1)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by
      rw [Prod.fst_zero, abs_zero]; positivity))
    have h1 : ∀ x : ℝ × ℝ, |χ x.1 * f x| ≤ M := fun x => by
      by_cases hx : |x.1| ≤ n + 1
      · rw [abs_mul]
        calc |χ x.1| * |f x| ≤ 1 * M := mul_le_mul (hχab _) (hM x hx) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      · have h0 : χ x.1 = 0 := by
          apply hχ0
          rw [abs_le, not_and_or, not_le, not_le] at hx
          rcases hx with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr h.le
        rw [h0, zero_mul, abs_zero]; exact hM0
    have h2 : HasWeakDeriv 0 0 (fun x => χ x.1 * f x) fun x => χ x.1 * g x := fun φ hφ => by
      have e1 := hg _ (hφ.mul_smPer hsm)
      simp only [pD_zero, add_zero, pow_zero, one_mul] at e1 ⊢
      calc ∫ x, χ x.1 * f x * φ x ∂cyl = ∫ x, f x * (χ x.1 * φ x) ∂cyl := by
            congr 1; funext x; ring
        _ = ∫ x, g x * (χ x.1 * φ x) ∂cyl := e1
        _ = _ := by congr 1; funext x; ring
    have h3 := areaP_ae_eq_of_weak (((hχ.continuous.comp continuous_fst).mul
      hc).aestronglyMeasurable) h1 h2 (memLp_cutoff_mul hχ.continuous hχab hg2)
    filter_upwards [h3] with x hx hxn
    simpa [hχ1 x.1 hxn] using hx
  have hfg : f =ᵐ[cyl] g := by
    filter_upwards [ae_all_iff.2 key] with x hx
    obtain ⟨n, hn⟩ := exists_nat_ge |x.1|
    exact hx n (abs_le.1 hn)
  exact p1wi_H_of hδ (hg2.ae_eq hfg.symm) h

/-- A continuous periodic element of `H^{2,δ}` is bounded. -/
lemma P1WiH.bdd (h : P1WiH 2 δ f) (hc : Continuous f) (hp : ∀ s t, f (s, t + 1) = f (s, t)) :
    ∃ M, ∀ p, |f p| ≤ M := by
  obtain ⟨hδ, a, ha⟩ := h
  refine ⟨3 * ‖a‖, fun p => ?_⟩
  have := gwIsoQ_repH_bound a p
  rwa [gwIsoQ_repH_eq hc hp ha] at this

end Scalar

/-! ## 2. The end of a half-cylinder -/

section EndDef

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`F(s, t)`, given for large `s`, is of class `H^{k,δ}` for large `s`**: continuous,
`1`-periodic in `t`, with cut-offs in `H^{k,δ}(ℝ × S¹)`. -/
def P1WiEnd (k : ℕ) (δ : ℝ) (F : ℝ × ℝ → V) : Prop :=
  ∃ s₀ : ℝ, (∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt F p) ∧
    (∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t)) ∧
    ∀ s, s₀ ≤ s → ∀ ℓ : V →L[ℝ] ℝ, P1WiH k δ fun p => β (p.1 - s) * ℓ (F p)

/-- A cut-off reading is continuous. -/
lemma p1wi_rd_cont {f : ℝ × ℝ → ℝ} {s₀ s : ℝ} (hc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt f p)
    (hs : s₀ ≤ s) : Continuous fun p => β (p.1 - s) * f p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : s₀ ≤ p.1
  · exact ContinuousAt.mul (by fun_prop) (hc p hp)
  · push Not at hp
    have h : (fun p : ℝ × ℝ => β (p.1 - s) * f p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      have hq' : q.1 < s₀ := hq
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact continuousAt_const.congr h.symm

lemma p1wi_rd_per {F : ℝ × ℝ → V} {s₀ s : ℝ} (hp : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t))
    (hs : s₀ ≤ s) (ℓ : V →L[ℝ] ℝ) (a t : ℝ) : (fun p : ℝ × ℝ => β (p.1 - s) * ℓ (F p)) (a, t + 1) =
      (fun p : ℝ × ℝ => β (p.1 - s) * ℓ (F p)) (a, t) := by
  by_cases ha : s₀ ≤ a
  · simp only [hp a t ha]
  · push Not at ha
    simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

lemma p1wi_beta_mul {a b x : ℝ} (hab : a + 1 ≤ b) (c : ℝ) : β (x - b) * (β (x - a) * c) =
    β (x - b) * c := by
  by_cases hx : x ≤ b
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hx
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ x - a by linarith), one_mul]

/-- **The class from one cut-off.** -/
theorem p1wi_end_of {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {F : ℝ × ℝ → V} {s₀ : ℝ}
    (hc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt F p)
    (hp : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t))
    (h : ∀ ℓ : V →L[ℝ] ℝ, MemH k δ fun p => β (p.1 - s₀) * ℓ (F p)) : P1WiEnd k δ F := by
  refine ⟨s₀ + 1, fun p hps => hc p (by linarith), fun s t hs => hp s t (by linarith),
    fun s hs ℓ => ?_⟩
  have h1 := p1wi_H_of_cont hδ (p1wi_rd_cont (f := fun p => ℓ (F p))
    (fun p hps => ℓ.continuous.continuousAt.comp (hc p hps)) le_rfl)
    (p1wi_rd_per hp le_rfl ℓ) (h ℓ)
  exact (h1.cut s).congr' fun p => p1wi_beta_mul hs _

variable {k : ℕ} {δ : ℝ} {F G : ℝ × ℝ → V}

lemma P1WiEnd.nonneg (h : P1WiEnd k δ F) : 0 ≤ δ := by
  obtain ⟨s₀, -, -, h⟩ := h
  exact (h s₀ le_rfl 0).choose

lemma P1WiEnd.mono {m : ℕ} (hm : m ≤ k) (h : P1WiEnd k δ F) : P1WiEnd m δ F := by
  obtain ⟨s₀, h1, h2, h3⟩ := h
  exact ⟨s₀, h1, h2, fun s hs ℓ => (h3 s hs ℓ).mono hm⟩

/-- The class depends on the values for large `s` only. -/
lemma P1WiEnd.congr (h : P1WiEnd k δ F) {s₁ : ℝ} (hG : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → F p = G p) :
    P1WiEnd k δ G := by
  obtain ⟨s₀, h1, h2, h3⟩ := h
  refine ⟨max s₀ (s₁ + 1), fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · refine (h1 p ((le_max_left _ _).trans hp)).congr ?_
    have : s₁ < p.1 := by linarith [(le_max_right s₀ (s₁ + 1)).trans hp]
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds this)] with q hq
    exact hG q hq.le
  · have : s₁ ≤ s := by linarith [(le_max_right s₀ (s₁ + 1)).trans hs]
    rw [← hG (s, t + 1) this, ← hG (s, t) this]
    exact h2 s t ((le_max_left _ _).trans hs)
  · refine (h3 s ((le_max_left _ _).trans hs) ℓ).congr' fun p => ?_
    by_cases hp : s₁ ≤ p.1
    · rw [hG p hp]
    · push Not at hp
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [(le_max_right s₀ (s₁ + 1)).trans hs]),
        zero_mul, zero_mul]

lemma P1WiEnd.add (hF : P1WiEnd k δ F) (hG : P1WiEnd k δ G) : P1WiEnd k δ fun p => F p + G p := by
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  obtain ⟨s₁, h4, h5, h6⟩ := hG
  refine ⟨max s₀ s₁, fun p hp => (h1 p ((le_max_left _ _).trans hp)).add
    (h4 p ((le_max_right _ _).trans hp)), fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · simp only [h2 s t ((le_max_left _ _).trans hs), h5 s t ((le_max_right _ _).trans hs)]
  · refine ((h3 s ((le_max_left _ _).trans hs) ℓ).add
      (h6 s ((le_max_right _ _).trans hs) ℓ)).congr' fun p => ?_
    rw [map_add, mul_add]

/-- The image under a linear map. -/
lemma P1WiEnd.clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (hF : P1WiEnd k δ F)
    (L : V →L[ℝ] W) : P1WiEnd k δ fun p => L (F p) := by
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  exact ⟨s₀, fun p hp => L.continuous.continuousAt.comp (h1 p hp),
    fun s t hs => congrArg L (h2 s t hs), fun s hs ℓ => h3 s hs (ℓ.comp L)⟩

end EndDef

/-! ## 3. Multipliers -/

section Mu

variable {V W G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A multiplier with the limit `F₀`**: `F → F₀` for `s → ∞` and `F - F₀` is of class
`H^{3,0}` for large `s`. -/
structure P1WiMu (F : ℝ × ℝ → V) (F₀ : V) : Prop where
  lim : ∀ U ∈ 𝓝 F₀, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → F p ∈ U
  cls : P1WiEnd 3 0 fun p => F p - F₀

/-- **A multiplier acts on the class `(2, δ)`.** -/
theorem P1WiMu.bilin {F : ℝ × ℝ → V} {F₀ : V} (hF : P1WiMu F F₀) {g : ℝ × ℝ → W} {δ : ℝ}
    (hg : P1WiEnd 2 δ g) (B : V →L[ℝ] W →L[ℝ] G) : P1WiEnd 2 δ fun p => B (F p) (g p) := by
  have hδ := hg.nonneg
  obtain ⟨s₀, h1, h2, h3⟩ := hF.cls
  obtain ⟨s₁, h4, h5, h6⟩ := hg
  have hF1 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt F p := fun p hp => by
    have := (h1 p hp).add (continuousAt_const (y := F₀))
    exact this.congr (Eventually.of_forall fun q => sub_add_cancel _ _)
  have hF2 : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t) := fun s t hs => by
    have := h2 s t hs
    simpa using this
  set a := max (s₀ + 1) s₁ with ha
  have ha0 : s₀ + 1 ≤ a := le_max_left _ _
  have ha1 : s₁ ≤ a := le_max_right _ _
  refine ⟨a, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · exact (B.continuous.continuousAt.comp (hF1 p (by linarith))).clm_apply (h4 p (by linarith))
  · simp only [hF2 s t (by linarith), h5 s t (by linarith)]
  · have k1 := P1WiH.sum (k := 2) Finset.univ hδ fun i _ => P1WiH.sum (k := 2) Finset.univ hδ
      fun j _ => ((h3 s₀ le_rfl (p1wiCo V i)).mul (h6 s (by linarith) (p1wiCo W j))).smul
        (ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)))
    have k2 := h6 s (by linarith) (ℓ.comp (B F₀))
    refine (k1.add k2).congr' fun p => ?_
    have e1 : ∀ (x : V) (y : W), ∑ i, ∑ j, ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)) *
        (p1wiCo V i x * p1wiCo W j y) = ℓ (B x y) := fun x y => by
      conv_rhs => rw [← p1wiCo_sum x, ← p1wiCo_sum y]
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)) *
        ((β (p.1 - s₀) * p1wiCo V i (F p - F₀)) * (β (p.1 - s) * p1wiCo W j (g p))) =
        β (p.1 - s) * (β (p.1 - s₀) * ℓ (B (F p - F₀) (g p))) := by
      rw [← e1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, p1wi_beta_mul (by linarith), ← mul_add, map_sub, sub_apply, map_sub]
    congr 1
    change _ - _ + ℓ (B F₀ (g p)) = _
    ring

/-- **The composition of a multiplier with a smooth map.** -/
theorem P1WiMu.comp {F : ℝ × ℝ → V} {F₀ : V} (hF : P1WiMu F F₀) {T : V → G}
    (hT : ∀ᶠ y in 𝓝 F₀, ContDiffAt ℝ ∞ T y) : P1WiMu (fun p => T (F p)) (T F₀) := by
  obtain ⟨U, hUT, hU, hFU⟩ := _root_.eventually_nhds_iff.1 hT
  refine ⟨fun N hN => ?_, ?_⟩
  · exact hF.lim _ ((hUT _ hFU).continuousAt.preimage_mem_nhds hN)
  set L := nodeQH_L V with hL
  obtain ⟨ε, hε, hεU, hext⟩ := nodeQH_exists_ext L hU hFU
  obtain ⟨s₂, hs₂⟩ := hF.lim _ (Metric.ball_mem_nhds F₀ hε)
  obtain ⟨s₀, h1, h2, h3⟩ := hF.cls
  have hF1 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt F p := fun p hp => by
    have := (h1 p hp).add (continuousAt_const (y := F₀))
    exact this.congr (Eventually.of_forall fun q => sub_add_cancel _ _)
  have hF2 : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t) := fun s t hs => by
    have := h2 s t hs
    simpa using this
  set s₁ := max (s₀ + 1) s₂ with hs₁
  have ha0 : s₀ + 1 ≤ s₁ := le_max_left _ _
  have ha1 : s₂ ≤ s₁ := le_max_right _ _
  have hsm : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖F p - F₀‖ < ε := fun p hp => by
    have := hs₂ p (by linarith)
    rwa [mem_ball, dist_eq_norm] at this
  have hFU' : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → F p ∈ U := fun p hp => by
    have := hεU _ (hsm p hp)
    rwa [add_sub_cancel] at this
  refine ⟨s₁, fun p hp => ((hUT _ (hFU' p hp)).continuousAt.comp (hF1 p (by linarith))).sub
    continuousAt_const, fun s t hs => by simp only [hF2 s t (by linarith)], fun s hs ℓ => ?_⟩
  obtain ⟨g, hg, hg0, ⟨M, hM⟩, hgw⟩ := hext (fun y => ℓ (T y)) fun y hy =>
    ℓ.contDiff.contDiffAt.comp y (hUT y hy)
  set ℓl : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj l).comp (L : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ))
  set Fl : Fin (Module.finrank ℝ V) → ℝ × ℝ → ℝ := fun l p =>
    β (p.1 - s₀) * ℓl l (F p - F₀) with hFl
  have hFlH : ∀ l, P1WiH 3 0 (Fl l) := fun l => h3 s₀ le_rfl (ℓl l)
  have hFlc : ∀ l, Continuous (Fl l) := fun l => p1wi_rd_cont (f := fun p => ℓl l (F p - F₀))
    (fun p hp => (ℓl l).continuous.continuousAt.comp (h1 p hp)) le_rfl
  have hFlp : ∀ l, ∀ s t, Fl l (s, t + 1) = Fl l (s, t) := fun l =>
    p1wi_rd_per (F := fun p => F p - F₀) h2 le_rfl (ℓl l)
  have hcomp := nodeQH_memH_comp le_rfl le_rfl hg hg0 hFlc
    (fun l => ((hFlH l).mono (by norm_num)).bdd (hFlc l) (hFlp l)) fun l => (hFlH l).memH
  have hH := p1wi_H_of_cont le_rfl (hg.continuous.comp (continuous_pi hFlc))
    (fun a t => congrArg g (funext fun l => hFlp l a t)) hcomp
  refine (hH.cut s).congr' fun p => ?_
  by_cases hp : p.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    have hF1 : (fun l => Fl l p) = L (F p - F₀) := by
      funext l
      simp only [hFl]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rfl
    congr 1
    change g (fun l => Fl l p) = _
    rw [hF1, hgw _ (hsm p (by linarith)), add_sub_cancel, map_sub]

/-- Pairs of multipliers. -/
theorem P1WiMu.pair {F : ℝ × ℝ → V} {F₀ : V} (hF : P1WiMu F F₀) {g : ℝ × ℝ → W} {g₀ : W}
    (hg : P1WiMu g g₀) : P1WiMu (fun p => (F p, g p)) (F₀, g₀) := by
  refine ⟨fun U hU => ?_, ?_⟩
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨a, ha⟩ := hF.lim A hA
    obtain ⟨b, hb⟩ := hg.lim B hB
    exact ⟨max a b, fun p hp => hAB ⟨ha p ((le_max_left _ _).trans hp),
      hb p ((le_max_right _ _).trans hp)⟩⟩
  · refine ((hF.cls.clm (ContinuousLinearMap.inl ℝ V W)).add
      (hg.cls.clm (ContinuousLinearMap.inr ℝ V W))).congr (s₁ := 0) fun p _ => ?_
    simp

/-- **A smooth function of `e^{-2π(s+it)}`** is a multiplier. -/
theorem p1wi_mu_smooth {h : ℂ → V} (hh : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ h w) :
    P1WiMu (fun p => h (expPolar p)) (h 0) := by
  have hlim : ∀ U ∈ 𝓝 (h 0), ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → h (expPolar p) ∈ U := fun U hU =>
    areaR_exists_s_mem (hh.self_of_nhds.continuousAt.preimage_mem_nhds hU)
  refine ⟨hlim, ?_⟩
  obtain ⟨r, hr, hrh⟩ := Metric.eventually_nhds_iff_ball.1 hh
  let b : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsm : ContDiff ℝ ∞ fun w => b w • h w := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ ball (0 : ℂ) r
    · exact b.contDiff.contDiffAt.smul (hrh w hw)
    · have hz : (fun w => b w • h w) =ᶠ[𝓝 w] fun _ => 0 := by
        have h1 : w ∈ (closedBall (0 : ℂ) (r / 2))ᶜ := fun h2 =>
          hw (closedBall_subset_ball (by linarith) h2)
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h1] with z hz
        rw [b.zero_of_le_dist (by
          rw [mem_compl_iff, mem_closedBall, not_le] at hz; exact hz.le), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  obtain ⟨s₁, hs₁⟩ := areaR_exists_s_mem
    (Metric.ball_mem_nhds (0 : ℂ) (show 0 < r / 4 by positivity))
  have hb : ∀ w ∈ ball (0 : ℂ) (r / 4), b w = 1 := fun w hw =>
    b.one_of_mem_closedBall (ball_subset_closedBall hw)
  have hb0 : b 0 = 1 := hb 0 (mem_ball_self (by positivity))
  have hec : Continuous expPolar := by
    have := (contDiff_expPolar_sh 0 0).continuous
    simpa using this
  have key : P1WiEnd 3 0 fun p => (b (expPolar p) • h (expPolar p)) - (b 0 • h 0) := by
    refine p1wi_end_of le_rfl (s₀ := 0)
      (fun p _ => (hsm.continuous.comp hec).continuousAt.sub continuousAt_const)
      (fun s t _ => by simp only [expPolar_add_one]) fun ℓ => ?_
    have h1 := nodeSec_memH_neck (E := ℝ) (ℓ.contDiff.comp hsm) (ContinuousLinearMap.id ℝ ℝ) 3
      (δ := 0) (by positivity)
    convert h1 using 1
    funext p
    simp only [sub_zero, comp_apply, ContinuousLinearMap.id_apply, map_sub]
  refine key.congr (s₁ := s₁) fun p hp => ?_
  rw [hb _ (hs₁ p hp), hb0, one_smul, one_smul]

end Mu

/-! ## 4. The change of the holomorphic coordinate -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {δ : ℝ}

/-- **Independence of the holomorphic coordinate**: if `F'(p) = F(q)` for
`e^{-2πq} = ψ(e^{-2πp})`, `ψ` holomorphic with `ψ(0) = 0`, `ψ'(0) ≠ 0`, then `F'` is of the class
of `F`. -/
theorem p1wi_end_transfer {F F' : ℝ × ℝ → V} (hF : P1WiEnd k δ F) {ψ : ℂ → ℂ}
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0) (hd : deriv ψ 0 ≠ 0) {s₂ : ℝ}
    (hF' : ∀ p q : ℝ × ℝ, s₂ ≤ p.1 → expPolar q = ψ (expPolar p) → F' p = F q) :
    P1WiEnd k δ F' := by
  have hδ := hF.nonneg
  obtain ⟨D, hD⟩ := areaR_exists_chg hψ hψ0 hd
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  set a := max (max D.s₁ s₂) (s₀ + 1 + D.M) + 1 with ha
  have ha1 : D.s₁ + 1 ≤ a := by
    linarith [(le_max_left D.s₁ s₂).trans (le_max_left _ (s₀ + 1 + D.M))]
  have ha2 : s₂ + 1 ≤ a := by
    linarith [(le_max_right D.s₁ s₂).trans (le_max_left _ (s₀ + 1 + D.M))]
  have ha3 : s₀ + 1 + D.M + 1 ≤ a := by linarith [le_max_right (max D.s₁ s₂) (s₀ + 1 + D.M)]
  have hval : ∀ p : ℝ × ℝ, a - 1 ≤ p.1 → F' p = F (D.Φ p) := fun p hp =>
    hF' p _ (by linarith) (hD p (by linarith))
  have hbig : ∀ p : ℝ × ℝ, a - 1 ≤ p.1 → s₀ + 1 ≤ (D.Φ p).1 := fun p hp => by
    have := D.sShift p (by linarith)
    rw [abs_le] at this
    linarith
  refine ⟨a, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · refine ((h1 _ (by linarith [hbig p (by linarith)])).comp
      D.smooth.continuous.continuousAt).congr ?_
    have : a - 1 < p.1 := by linarith
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds this)] with q hq
    exact (hval q hq.le).symm
  · rw [hval (s, t + 1) (by simp only; linarith), hval (s, t) (by simp only; linarith), D.equiv]
    have h4 := h2 (D.Φ (s, t)).1 (D.Φ (s, t)).2 (by linarith [hbig (s, t) (by simp only; linarith)])
    have e : D.Φ (s, t) + (0, 1) = ((D.Φ (s, t)).1, (D.Φ (s, t)).2 + 1) := by ext <;> simp
    rw [e]; exact h4
  · have hχ : ContDiff ℝ ∞ fun t : ℝ => β (t - s) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have h4 := h3 s₀ le_rfl ℓ
    set R : ℝ × ℝ → ℝ := fun p => β (p.1 - s₀) * ℓ (F p) with hR
    have hRp : ∀ s t, R (s, t + 1) = R (s, t) := p1wi_rd_per h2 le_rfl ℓ
    have hχb : ∀ m : ℕ, ∃ C, ∀ t, |iteratedDeriv m (fun t : ℝ => β (t - s)) t| ≤ C := by
      intro m
      obtain ⟨C, hC⟩ := (areaQ_mult_tr s m).bdd
      exact ⟨C, hC m le_rfl⟩
    have h5 := D.memH_comp_fst hχ hχb (fun t ht => Real.smoothTransition.zero_of_nonpos
      (by linarith)) hδ h4.memLp hRp h4.memH
    have hRc : Continuous R := p1wi_rd_cont (f := fun p => ℓ (F p))
      (fun p hp => ℓ.continuous.continuousAt.comp (h1 p hp)) le_rfl
    have h6 := p1wi_H_of_cont hδ (((hχ.continuous.comp continuous_fst)).mul
      (hRc.comp D.smooth.continuous)) (fun u t => ?_) h5
    · refine h6.congr' fun p => ?_
      change β (p.1 - s) * (β ((D.Φ p).1 - s₀) * ℓ (F (D.Φ p))) = _
      by_cases hp : p.1 ≤ s
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
      · push Not at hp
        have h7 : 1 ≤ (D.Φ p).1 - s₀ := by have := hbig p (by linarith); linarith
        rw [hval p (by linarith), Real.smoothTransition.one_of_one_le h7, one_mul]
    · change β (u - s) * R (D.Φ (u, t + 1)) = β (u - s) * R (D.Φ (u, t))
      rw [D.equiv]
      have e : D.Φ (u, t) + (0, 1) = ((D.Φ (u, t)).1, (D.Φ (u, t)).2 + 1) := by ext <;> simp
      rw [e, hRp]

end Transfer

end GWMemoir
