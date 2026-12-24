import GWMemoir.General.GluedLinearUniform

/-!
# The Cauchy–Riemann equation on the cylinder for bounded families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3, Proposition 4.15, for
families of functions with values in a finite-dimensional space.

* `UniCyl k δ F`: the family `F i : ℝ × S¹ → V` is bounded in `H^{k,δ}`; `UniCyl.fderiv_s`,
  `UniCyl.fderiv_t`, `UniCyl.mul_affine`.
* `UniCyl.of_smooth`: smooth families with square integrable bounds.
* **`UniCyl.exists_sup`**: `|F_i(s, t)| ≤ C e^{-δ|s|}`.
* **`UniCyl.of_dbar`**: if `½ (∂_s h_i + J ∂_t h_i) = G_i` with `h_i` of class `H^{k+1,δ}` up to the
  asymptotic constants `0` and `-2 c_i`, and the `G_i` are bounded in `H^{k,δ}`, then the `c_i` are
  bounded and the `h_i + 2β c_i` are bounded in `H^{k+1,δ}`.
* `UniCyl.exists_norm_le`, `uniCyl_valAt`: the relation to the norm of the Hilbert spaces.
* `uniSmooth_cut`: translates of a cut-off function.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (stdCutoff isCutoff_stdCutoff IsCutoff)

variable {ι : Type*} {k : ℕ} {δ δ' : ℝ}

/-! ## 1. Cut-off functions -/

section Cut

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Functions of `s` alone. -/
lemma uniSmooth_fst {b : ι → ℝ → W} (hb : ∀ i, ContDiff ℝ ∞ (b i)) {v : ι → ℝ → ℝ}
    (h : ∀ n, ∃ C, ∀ i s, ‖iteratedFDeriv ℝ n (b i) s‖ ≤ C * v i s) :
    UniSmooth (fun i x => v i x.1) fun i (x : ℝ × ℝ) => b i x.1 := by
  refine ⟨fun i => (hb i).comp contDiff_fst, fun i s t => rfl, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h n
  refine ⟨C, fun i x => ?_⟩
  have e := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right (hb i) x (i := n)
    (by exact_mod_cast le_top)
  have e' : iteratedFDeriv ℝ n (fun x : ℝ × ℝ => b i x.1) x =
      iteratedFDeriv ℝ n (b i ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) x := rfl
  rw [e', e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine le_trans ?_ (hC i x.1)
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_fst_le ..

/-- A smooth function which is constant near `±∞` has bounded derivatives, and all of them vanish
off a closed set outside of which the function vanishes. -/
lemma exists_bound_cut {b : ℝ → W} (hb : ContDiff ℝ ∞ b) {S : Set ℝ} (hS : IsClosed S)
    (h0 : ∀ s, s ∉ S → b s = 0) {a₁ a₂ : ℝ} {c₁ c₂ : W} (h1 : ∀ s ≤ a₁, b s = c₁)
    (h2 : ∀ s, a₂ ≤ s → b s = c₂) (n : ℕ) :
    ∃ C, ∀ s, ‖iteratedFDeriv ℝ n b s‖ ≤ C * S.indicator (fun _ => 1) s := by
  have hcont : Continuous fun s => ‖iteratedFDeriv ℝ n b s‖ :=
    (hb.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a₁ - 1) (b := a₂ + 1)).bddAbove_image hcont.continuousOn
  have hloc : ∀ (c : W) s, (∀ᶠ y in 𝓝 s, b y = c) → ‖iteratedFDeriv ℝ n b s‖ ≤ ‖c‖ := by
    intro c s h
    have : iteratedFDeriv ℝ n b s = iteratedFDeriv ℝ n (fun _ => c) s :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ (f₁ := b) (f₂ := fun _ => c) h n).self_of_nhds
    rw [this]
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  refine ⟨max C (max ‖c₁‖ ‖c₂‖), fun s => ?_⟩
  by_cases hs : s ∈ S
  · rw [indicator_of_mem hs, mul_one]
    by_cases ha : s < a₁
    · exact (hloc c₁ s (by filter_upwards [Iio_mem_nhds ha] with y hy using h1 y (le_of_lt hy))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    by_cases ha' : a₂ < s
    · exact (hloc c₂ s (by filter_upwards [Ioi_mem_nhds ha'] with y hy using h2 y (le_of_lt hy))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hC ⟨s, ⟨by linarith [not_lt.1 ha], by linarith [not_lt.1 ha']⟩, rfl⟩).trans
        (le_max_left _ _)
  · rw [indicator_of_notMem hs, mul_zero]
    exact (hloc 0 s (by filter_upwards [hS.isOpen_compl.mem_nhds hs] with y hy using h0 y hy)).trans
      (by simp)

/-- **Translates of a cut-off function.** -/
theorem uniSmooth_cut {b : ℝ → W} (hb : ContDiff ℝ ∞ b) {S : Set ℝ} (hS : IsClosed S)
    (h0 : ∀ s, s ∉ S → b s = 0) {a₁ a₂ : ℝ} {c₁ c₂ : W} (h1 : ∀ s ≤ a₁, b s = c₁)
    (h2 : ∀ s, a₂ ≤ s → b s = c₂) (r : ι → ℝ) :
    UniSmooth (fun i x => S.indicator (fun _ => 1) (x.1 - r i))
      fun i (x : ℝ × ℝ) => b (x.1 - r i) := by
  have h : UniSmooth (fun (_ : ι) x => S.indicator (fun _ => (1 : ℝ)) x.1)
      fun _ (x : ℝ × ℝ) => b x.1 := uniSmooth_fst (fun _ => hb) fun n =>
    let ⟨C, hC⟩ := exists_bound_cut hb hS h0 h1 h2 n; ⟨C, fun _ => hC⟩
  have h' := h.comp_affine (Or.inl rfl) fun i => (-r i, 0)
  refine ⟨fun i => hb.comp (contDiff_fst.sub contDiff_const), fun i s t => rfl, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h'.bound n
  refine ⟨C, fun i x => ?_⟩
  have := hC i x
  simpa [add_comm, sub_eq_add_neg] using this

lemma indicator_one_nonneg (S : Set ℝ) (s : ℝ) : 0 ≤ S.indicator (fun _ => (1 : ℝ)) s :=
  indicator_nonneg (fun _ _ => zero_le_one) s

end Cut

/-! ## 2. Bounded families of vector functions -/

section Vector

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma UniH.zero (hδ : 0 ≤ δ) : UniH k δ fun (_ : ι) _ => 0 :=
  ⟨0, fun _ => ⟨hδ, 0, by
    have : H.val (0 : H k hδ) = 0 := rfl
    rw [this]; exact Lp.coeFn_zero _ _ _, by simp⟩⟩

lemma UniH.sum {κ : Type*} (s : Finset κ) (hδ : 0 ≤ δ) {f : κ → ι → ℝ × ℝ → ℝ}
    (h : ∀ j ∈ s, UniH k δ (f j)) : UniH k δ fun i p => ∑ j ∈ s, f j i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UniH.zero hδ
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj'))

/-- **A bounded family in `H^{k,δ}(ℝ × S¹, V)`** of continuous periodic functions. -/
structure UniCyl (k : ℕ) (δ : ℝ) (F : ι → ℝ × ℝ → V) : Prop where
  cont : ∀ i, Continuous (F i)
  per : ∀ i s t, F i (s, t + 1) = F i (s, t)
  cls : ∀ ℓ : V →L[ℝ] ℝ, UniH k δ fun i p => ℓ (F i p)

namespace UniCyl

variable {F G : ι → ℝ × ℝ → V}

lemma member (h : UniCyl k δ F) (i : ι) : CylClass k δ (F i) :=
  ⟨h.cont i, h.per i, fun ℓ => (h.cls ℓ).cls i⟩

lemma zero (hδ : 0 ≤ δ) : UniCyl k δ fun (_ : ι) _ => (0 : V) :=
  ⟨fun _ => continuous_const, fun _ _ _ => rfl, fun ℓ => by simpa using UniH.zero hδ⟩

lemma add (hF : UniCyl k δ F) (hG : UniCyl k δ G) : UniCyl k δ fun i p => F i p + G i p :=
  ⟨fun i => (hF.cont i).add (hG.cont i), fun i s t => by simp only [hF.per, hG.per],
    fun ℓ => ((hF.cls ℓ).add (hG.cls ℓ)).congr' fun i p => (map_add ℓ _ _).symm⟩

lemma clm (hF : UniCyl k δ F) (L : V →L[ℝ] W) : UniCyl k δ fun i p => L (F i p) :=
  ⟨fun i => L.continuous.comp (hF.cont i), fun i s t => by simp only [hF.per],
    fun ℓ => hF.cls (ℓ.comp L)⟩

lemma const_smul (c : ℝ) (hF : UniCyl k δ F) : UniCyl k δ fun i p => c • F i p :=
  hF.clm (c • ContinuousLinearMap.id ℝ V)

lemma neg (hF : UniCyl k δ F) : UniCyl k δ fun i p => -F i p := by simpa using hF.const_smul (-1)

lemma sub (hF : UniCyl k δ F) (hG : UniCyl k δ G) : UniCyl k δ fun i p => F i p - G i p := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

lemma mono {k' : ℕ} (hF : UniCyl k δ F) (hk : k' ≤ k) (hδ' : 0 ≤ δ') (h : δ' ≤ δ) :
    UniCyl k' δ' F := ⟨hF.cont, hF.per, fun ℓ => (hF.cls ℓ).mono hk hδ' h⟩

lemma congr (hF : UniCyl k δ F) (h : ∀ i p, F i p = G i p) : UniCyl k δ G := by
  have : F = G := funext fun i => funext (h i)
  rwa [← this]

lemma reindex {κ : Type*} (hF : UniCyl k δ F) (e : κ → ι) : UniCyl k δ fun j => F (e j) :=
  ⟨fun j => hF.cont _, fun j => hF.per _, fun ℓ => (hF.cls ℓ).reindex e⟩

/-- From coordinates. -/
lemma of_coord [FiniteDimensional ℝ V] (hc : ∀ i, Continuous (F i))
    (hp : ∀ i s t, F i (s, t + 1) = F i (s, t)) (hδ : 0 ≤ δ)
    (h : ∀ j, UniH k δ fun i p => p1wiCo V j (F i p)) : UniCyl k δ F := by
  refine ⟨hc, hp, fun ℓ => ?_⟩
  refine (UniH.sum Finset.univ hδ fun j _ => (h j).const_mul
    (c := fun _ => ℓ (Module.finBasis ℝ V j)) (B := |ℓ (Module.finBasis ℝ V j)|)
    fun _ => le_rfl).congr' fun i p => ?_
  conv_rhs => rw [← p1wiCo_sum (F i p)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Products with smooth matrices, composed with translations or reflections.** -/
theorem mul_affine [FiniteDimensional ℝ V] (hF : UniCyl k δ F) (hδ' : 0 ≤ δ') {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (c : ι → ℝ × ℝ) {w : ι → ℝ × ℝ → ℝ} {A : ι → ℝ × ℝ → V →L[ℝ] W}
    (hA : UniSmooth w A) (hw : ∀ i x, 0 ≤ w i x) {K : ℝ}
    (hK : ∀ i x, w i x * wt δ' x ≤ K * wt δ (c i + ε • x)) :
    UniCyl k δ' fun i x => A i x (F i (c i + ε • x)) := by
  have hp : ∀ i s t, F i (c i + ε • (s, t + 1)) = F i (c i + ε • (s, t)) := fun i s t => by
    have hq : ∀ s t, F i (s, t - 1) = F i (s, t) := fun s t => by
      rw [← hF.per i s (t - 1), sub_add_cancel]
    rcases hε with rfl | rfl
    · have := hF.per i ((c i).1 + s) ((c i).2 + t)
      convert this using 2 <;> ext <;> simp [add_assoc]
    · have := hq ((c i).1 - s) ((c i).2 - t)
      convert this using 2 <;> ext <;> simp <;> ring
  refine ⟨fun i => (hA.smooth i).continuous.clm_apply ((hF.cont i).comp
    (continuous_const.add (continuous_id.const_smul ε))),
    fun i s t => by simp only [hA.per, hp], fun ℓ => ?_⟩
  refine (UniH.sum Finset.univ hδ' fun j _ => UniH.mul_affine (hF.cls (p1wiCo V j))
    (fun i s t => by simp only [hF.per]) hδ' hε c
    (hA.clm (ℓ.comp (ContinuousLinearMap.apply ℝ W (Module.finBasis ℝ V j)))) hw hK).congr'
    fun i x => ?_
  conv_rhs => rw [← p1wiCo_sum (F i (c i + ε • x))]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Products with smooth matrices. -/
theorem mul [FiniteDimensional ℝ V] (hF : UniCyl k δ F) (hδ' : 0 ≤ δ') {w : ι → ℝ × ℝ → ℝ}
    {A : ι → ℝ × ℝ → V →L[ℝ] W} (hA : UniSmooth w A) (hw : ∀ i x, 0 ≤ w i x) {K : ℝ}
    (hK : ∀ i x, w i x * wt δ' x ≤ K * wt δ x) : UniCyl k δ' fun i x => A i x (F i x) := by
  simpa using hF.mul_affine hδ' (Or.inl rfl) (fun _ => 0) hA hw (K := K) (by simpa using hK)

/-- Products with smooth functions, composed with translations or reflections. -/
theorem smul_affine [FiniteDimensional ℝ V] (hF : UniCyl k δ F) (hδ' : 0 ≤ δ') {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (c : ι → ℝ × ℝ) {w : ι → ℝ × ℝ → ℝ} {A : ι → ℝ × ℝ → ℝ}
    (hA : UniSmooth w A) (hw : ∀ i x, 0 ≤ w i x) {K : ℝ}
    (hK : ∀ i x, w i x * wt δ' x ≤ K * wt δ (c i + ε • x)) :
    UniCyl k δ' fun i x => A i x • F i (c i + ε • x) :=
  hF.mul_affine hδ' hε c (hA.clm (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)) hw hK

theorem smul [FiniteDimensional ℝ V] (hF : UniCyl k δ F) (hδ' : 0 ≤ δ') {w : ι → ℝ × ℝ → ℝ}
    {A : ι → ℝ × ℝ → ℝ} (hA : UniSmooth w A) (hw : ∀ i x, 0 ≤ w i x) {K : ℝ}
    (hK : ∀ i x, w i x * wt δ' x ≤ K * wt δ x) : UniCyl k δ' fun i x => A i x • F i x := by
  simpa using hF.smul_affine hδ' (Or.inl rfl) (fun _ => 0) hA hw (K := K) (by simpa using hK)

/-- **The partial derivatives**, `k ≥ 2`. -/
theorem fderiv_s [FiniteDimensional ℝ V] (hk : 2 ≤ k) (hF : UniCyl (k + 1) δ F) :
    UniCyl k δ fun i p => fderiv ℝ (F i) p (1, 0) := by
  refine ⟨fun i => ((hF.member i).fderiv_s hk).cont, fun i => ((hF.member i).fderiv_s hk).per,
    fun ℓ => ?_⟩
  obtain ⟨C, hC⟩ := hF.cls ℓ
  refine ⟨C, fun i => ?_⟩
  obtain ⟨hδ, a, ha, ha'⟩ := hC i
  exact ⟨hδ, dsH k hδ a, ((CylClass.fderiv_aux hk ((hF.member i).clm ℓ) hδ a ha).1).trans
    (Eventually.of_forall fun p => ((hF.member i).fderiv_clm (by omega) ℓ p _).symm),
    (norm_dsH_le a).trans ha'⟩

theorem fderiv_t [FiniteDimensional ℝ V] (hk : 2 ≤ k) (hF : UniCyl (k + 1) δ F) :
    UniCyl k δ fun i p => fderiv ℝ (F i) p (0, 1) := by
  refine ⟨fun i => ((hF.member i).fderiv_t hk).cont, fun i => ((hF.member i).fderiv_t hk).per,
    fun ℓ => ?_⟩
  obtain ⟨C, hC⟩ := hF.cls ℓ
  refine ⟨C, fun i => ?_⟩
  obtain ⟨hδ, a, ha, ha'⟩ := hC i
  exact ⟨hδ, dtH k hδ a, ((CylClass.fderiv_aux hk ((hF.member i).clm ℓ) hδ a ha).2).trans
    (Eventually.of_forall fun p => ((hF.member i).fderiv_clm (by omega) ℓ p _).symm),
    (norm_dtH_le a).trans ha'⟩

/-- **Smooth families** whose bounds are square integrable against the weight. -/
theorem of_smooth (hδ : 0 ≤ δ) {w : ι → ℝ × ℝ → ℝ} (hw : ∀ i x, 0 ≤ w i x) {C : ℝ}
    (hL : ∀ i, MemLp (fun x => wt δ x * w i x) 2 cyl ∧
      eLpNorm (fun x => wt δ x * w i x) 2 cyl ≤ ENNReal.ofReal C)
    (hF : UniSmooth w F) : UniCyl k δ F := by
  refine ⟨fun i => (hF.smooth i).continuous, hF.per, fun ℓ => ?_⟩
  have key : ∀ {f : ι → ℝ × ℝ → ℝ}, UniSmooth w f → ∃ C' : ℝ, ∀ i,
      MemLp (fun x => wt δ x * f i x) 2 cyl ∧
        eLpNorm (fun x => wt δ x * f i x) 2 cyl ≤ ENNReal.ofReal C' := by
    intro f hf
    obtain ⟨B, hB0, hB⟩ := hf.bound' hw 0
    have h1 : ∀ i x, ‖wt δ x * f i x‖ ≤ B * ‖wt δ x * w i x‖ := fun i x => by
      have h2 : |f i x| ≤ B * w i x := by simpa using hB i x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wt_pos _ _),
        abs_of_nonneg (hw i x)]
      calc wt δ x * |f i x| ≤ wt δ x * (B * w i x) := mul_le_mul_of_nonneg_left h2 (wt_pos _ _).le
        _ = _ := by ring
    refine ⟨B * C, fun i => ⟨(hL i).1.of_le_mul ((continuous_wt _).mul
      (hf.smooth i).continuous).aestronglyMeasurable (Eventually.of_forall (h1 i)), ?_⟩⟩
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall (h1 i)) 2).trans ?_
    rw [ENNReal.ofReal_mul hB0]
    exact mul_le_mul_right (hL i).2 _
  have hd : ∀ a b, UniSmooth w fun i => pD a b fun p => ℓ (F i p) := fun a b => by
    have ht : ∀ b, UniSmooth w fun i => Dt^[b] fun p => ℓ (F i p) := fun b => by
      induction b with
      | zero => exact hF.clm ℓ
      | succ b ih => simp only [Function.iterate_succ_apply']; exact ih.fderiv (0, 1)
    induction a with
    | zero => exact ht b
    | succ a ih => simp only [pD, Function.iterate_succ_apply'] at ih ⊢; exact ih.fderiv (1, 0)
  refine UniH.of_weakDeriv hδ (fun i => ((key (hF.clm ℓ)).choose_spec i).1) fun a b _ => ?_
  obtain ⟨C', hC'⟩ := key (hd a b)
  exact ⟨C', fun i => ⟨_, SmPer.hasWeakDeriv ⟨(hF.clm ℓ).smooth i, (hF.clm ℓ).per i⟩ a b, hC' i⟩⟩

/-! ### The norm -/

/-- The norms of the tuples which represent the members of a bounded family are bounded. -/
theorem exists_norm_le [FiniteDimensional ℝ V] (hk : 2 ≤ k) (hF : UniCyl k δ F) :
    ∃ C, ∀ i (hδ : 0 ≤ δ) (t : Fin (finrank ℝ V) → H k hδ), (∀ p, valAt hk hδ p t = F i p) →
      ‖t‖ ≤ C := by
  choose C hC using fun j => hF.cls (p1wiCo V j)
  refine ⟨∑ j, |C j|, fun i hδ t ht => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun j => ?_
  obtain ⟨_, a, ha, ha'⟩ := hC j i
  have e : t j = a := valCLM_injective (Lp.ext (((ae_valAt hk t j).trans
    (Eventually.of_forall fun p => by simp only [ht p])).trans ha.symm))
  rw [e]
  exact (ha'.trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

/-- Bounded families of tuples. -/
theorem _root_.GWMemoir.General.uniCyl_valAt [FiniteDimensional ℝ V] (hk : 2 ≤ k) {hδ : 0 ≤ δ}
    {t : ι → Fin (finrank ℝ V) → H k hδ} {C : ℝ} (ht : ∀ i, ‖t i‖ ≤ C) :
    UniCyl k δ fun i p => valAt (E := V) hk hδ p (t i) :=
  of_coord (fun i => (cylClass_valAt hk (t i)).cont) (fun i => (cylClass_valAt hk (t i)).per) hδ
    fun j => ⟨C, fun i => ⟨hδ, t i j, ae_valAt hk (t i) j, (norm_le_pi_norm _ _).trans (ht i)⟩⟩

/-- **The pointwise estimate** `|F_i(s, t)| ≤ C e^{-δ|s|}`, `k ≥ 2`. -/
theorem exists_sup [FiniteDimensional ℝ V] (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hF : UniCyl k δ F) :
    ∃ C, ∀ i x, ‖F i x‖ * wt δ x ≤ C := by
  -- translate the point to the origin and multiply with a bump function
  obtain ⟨b, hb0, hbs, hb⟩ : ∃ b : ℝ → ℝ, b 0 = 1 ∧ (∀ s, s ∉ Icc (-2 : ℝ) 2 → b s = 0) ∧
      ContDiff ℝ ∞ b := by
    let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    refine ⟨f, f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), fun s hs => ?_, f.contDiff⟩
    refine f.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    by_contra h
    exact hs (abs_le.1 (not_le.1 h).le)
  have hcut := uniSmooth_cut (ι := ι × (ℝ × ℝ)) hb isClosed_Icc hbs (a₁ := -3) (a₂ := 3) (c₁ := 0)
    (c₂ := 0) (fun s hs => hbs s fun h => by linarith [h.1])
    (fun s hs => hbs s fun h => by linarith [h.2]) fun _ => 0
  have hA : UniSmooth (fun (j : ι × (ℝ × ℝ)) x =>
      wt δ j.2 * (Icc (-2 : ℝ) 2).indicator (fun _ => 1) x.1)
      fun j x => wt δ j.2 * b x.1 := by
    refine ⟨fun j => contDiff_const.mul (hb.comp contDiff_fst), fun j s t => rfl, fun n => ?_⟩
    obtain ⟨C, hC⟩ := hcut.bound n
    refine ⟨C, fun j x => ?_⟩
    have e : iteratedFDeriv ℝ n (fun x : ℝ × ℝ => wt δ j.2 * b x.1) x =
        wt δ j.2 • iteratedFDeriv ℝ n (fun x : ℝ × ℝ => b x.1) x :=
      iteratedFDeriv_const_smul_apply (a := wt δ j.2) (f := fun x : ℝ × ℝ => b x.1)
        ((hb.comp contDiff_fst).contDiffAt.of_le (by exact_mod_cast le_top))
    have := hC j x
    simp only [sub_zero] at this
    rw [e, norm_smul, Real.norm_of_nonneg (wt_pos _ _).le]
    calc _ ≤ wt δ j.2 * (C * (Icc (-2 : ℝ) 2).indicator (fun _ => 1) x.1) :=
          mul_le_mul_of_nonneg_left this (wt_pos _ _).le
      _ = _ := by ring
  have h1 : UniCyl k δ fun (j : ι × (ℝ × ℝ)) x => (wt δ j.2 * b x.1) • F j.1 (j.2 + (1 : ℝ) • x) := by
    refine (hF.reindex (fun j : ι × (ℝ × ℝ) => j.1)).smul_affine hδ (Or.inl rfl) (fun j => j.2) hA
      (fun j x => mul_nonneg (wt_pos _ _).le (indicator_one_nonneg _ _)) (K := Real.exp (δ * 4))
      fun j x => ?_
    by_cases hx : x.1 ∈ Icc (-2 : ℝ) 2
    · rw [indicator_of_mem hx, mul_one]
      simp only [wt, ← Real.exp_add, one_smul, Prod.fst_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : |x.1| ≤ 2 := abs_le.2 hx
      have h3 : |j.2.1| ≤ |j.2.1 + x.1| + |x.1| := by
        have := abs_sub (j.2.1 + x.1) x.1
        simpa using this
      nlinarith
    · rw [indicator_of_notMem hx, mul_zero, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
  obtain ⟨C, hC⟩ := h1.exists_norm_le hk
  refine ⟨‖valAt (E := V) hk hδ (0 : ℝ × ℝ)‖ * C, fun i x => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (finrank ℝ V) → H k hδ, ∀ p, valAt (E := V) hk hδ p t =
      (wt δ x * b p.1) • F i (x + (1 : ℝ) • p) := by
    have hc := h1.member (i, x)
    choose hδ' a ha using fun j => hc.cls (p1wiCo V j)
    exact ⟨a, valAt_eq hk hc.cont hc.per ha⟩
  have h2 := hC (i, x) hδ t ht
  have h3 := (valAt (E := V) hk hδ (0 : ℝ × ℝ)).le_opNorm t
  rw [ht 0] at h3
  simp only [Prod.fst_zero, hb0, mul_one, smul_zero, add_zero, norm_smul,
    Real.norm_of_nonneg (wt_pos δ x).le] at h3
  rw [mul_comm]
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-! ### The Cauchy–Riemann equation -/

/-- **Uniform bounds for the solutions** of `½ (∂_s h + J ∂_t h) = G` (Proposition 4.15). -/
theorem of_dbar [FiniteDimensional ℝ V] {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ)
    (h1 : δ < 2 * π) (hk : 2 ≤ k) (hG : UniCyl k δ G) {c : ι → V} {h : ι → ℝ × ℝ → V}
    (hh : ∀ i, AsymClass (k + 1) δ (c i) (h i)) (he : ∀ i p, dbarC J (h i) p = G i p) :
    (∃ C, ∀ i, ‖c i‖ ≤ C) ∧
      UniCyl (k + 1) δ fun i p => h i p + (2 * stdCutoff p.1) • c i := by
  obtain ⟨C, hC0, hC⟩ :=
    (cyl_dbar_iso_C (hδ := h0.le) (isCxMat_matOf hJ) isCutoff_stdCutoff h0 h1 k).2
  choose B hB using fun j => hG.cls (p1wiCo V j)
  choose hδ a ha using fun i j => (hh i).cls (p1wiCo V j)
  set x : ι → HcSp (k + 1) h0.le (finrank ℝ V) := fun i => (fun j => p1wiCo V j (c i), a i) with hx
  have hd : ∀ i, ‖dbarCL k h0.le (matOf J) isCutoff_stdCutoff (x i)‖ ≤ 2 * ∑ j, |B j| := fun i => by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg two_pos.le
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).2 fun j => ?_
    obtain ⟨_, g, hg, hg'⟩ := hB j i
    have e1 := dbarCL_ae hk J (hh i) (x i) (fun _ => rfl) (ha i) j
    have e : dbarCL k h0.le (matOf J) isCutoff_stdCutoff (x i) j = (2 : ℝ) • g := by
      refine valCLM_injective (Lp.ext (e1.trans ?_))
      have e2 : H.val ((2 : ℝ) • g) = (2 : ℝ) • H.val g := rfl
      change _ =ᵐ[cyl] (H.val ((2 : ℝ) • g) : ℝ × ℝ → ℝ)
      rw [e2]
      filter_upwards [Lp.coeFn_smul (2 : ℝ) (H.val g), hg] with p h1 h2
      rw [h1, Pi.smul_apply, h2, he, map_smul]
    rw [e, norm_smul, Real.norm_of_nonneg two_pos.le]
    refine mul_le_mul_of_nonneg_left ((hg'.trans (le_abs_self _)).trans ?_) two_pos.le
    exact Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hxn : ∀ i, ‖x i‖ ≤ C * (2 * ∑ j, |B j|) := fun i =>
    ((hC (x i)).1).trans (mul_le_mul_of_nonneg_left (hd i) hC0.le)
  constructor
  · refine ⟨∑ j, C * (2 * ∑ j, |B j|) * ‖finBasis ℝ V j‖, fun i => ?_⟩
    rw [← p1wiCo_sum (c i)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact ((norm_le_pi_norm (x i).1 j).trans (norm_fst_le (x i))).trans (hxn i)
  · refine of_coord (fun i => (hh i).cont) (fun i => CylClass.per (hh i)) h0.le fun j =>
      ⟨C * (2 * ∑ j, |B j|), fun i => ⟨h0.le, a i j, ha i j, ?_⟩⟩
    exact ((norm_le_pi_norm (x i).2 j).trans (norm_snd_le (x i))).trans (hxn i)

end UniCyl

end Vector

end GWMemoir.General
