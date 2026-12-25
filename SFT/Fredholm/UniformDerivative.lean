import SFT.Fredholm.ContractionForm

/-!
# A chain rule for the estimate in the contraction form

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11 (basic germs); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11 and 18.

The filled section at a neck is a composition of smooth maps between the spaces of one level and of families `T_p` of linear operators which are only strongly continuous in the gluing parameter `p`.  Here is the
class of maps to which these compositions belong.

* `StrongAt T p₀`: `(p, z) ↦ T_p z` is continuous at the points `(p₀, z)`; `StrongAt.exists_bound`: then `‖T_p‖` is bounded near `p₀`.
* **`UnifDeriv f L p₀ z₀`**: `f_p(z₀ + k) - f_p(z₀ + k') = L_p(k - k') + e`, `‖e‖ ≤ ε ‖k - k'‖`, for `p` near `p₀` and small `k`, `k'` (`Contracts`); `f` is continuous at `(p₀, z₀)`; `‖L_p‖` is bounded near `p₀`.
* **`UnifDeriv.comp_smooth`**, **`UnifDeriv.comp_clm`**: compositions with a map which has a strict derivative at the point, and with a family `T_p` as above. `UnifDeriv.add`, `UnifDeriv.prodMk`, `UnifDeriv.neg`.
* **`contracts_of_contDiff`**: if `F(q, z)` is of class `C¹` jointly in `(q, z)`, then `F(q, ·)`, `q` near `q₀`, has the estimate `Contracts` with the fixed operator `∂_z F(q₀, z₀)`. So parameters which enter
  only through smooth coefficients do not change the linear family. **`tendsto_norm_of_contDiff`**: if `F(q, z) = A_q z` is linear in `z`, then `‖A_q - A_{q₀}‖ → 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {p₀ : P} {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-! ## 1. Strongly continuous families -/

/-- **`(p, z) ↦ T_p z` is continuous at all points `(p₀, z)`.** -/
def StrongAt (T : P → V →L[ℝ] W) (p₀ : P) : Prop := ∀ z, ContinuousAt (fun x : P × V => T x.1 x.2) (p₀, z)

namespace StrongAt

variable {T : P → V →L[ℝ] W}

theorem const (T : V →L[ℝ] W) : StrongAt (fun _ : P => T) p₀ := fun _ => (T.continuous.comp continuous_snd).continuousAt

/-- The norms are bounded near `p₀`. -/
theorem exists_bound (h : StrongAt T p₀) : ∃ C > 0, ∀ᶠ p in 𝓝 p₀, ‖T p‖ ≤ C := by
  have h2 : ∀ᶠ q : P × V in 𝓝 (p₀, 0), ‖T q.1 q.2‖ < 1 := (h 0).norm.eventually (gt_mem_nhds (by simp))
  rw [nhds_prod_eq] at h2
  obtain ⟨S, hS, S', hS', h3⟩ := Filter.eventually_prod_iff.1 h2
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 hS'
  refine ⟨1 / (r / 2), by positivity, hS.mono fun p hp => (T p).opNorm_le_bound (by positivity) fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h5 := h3 hp (y := (r / 2 / ‖x‖) • x) (h4 (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx'.ne']; exact half_lt_self hr))
  change ‖T p ((r / 2 / ‖x‖) • x)‖ < 1 at h5
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_one hx'] at h5
  rw [one_div_mul_eq_div, le_div_iff₀ (half_pos hr), mul_comm]
  exact h5.le

theorem comp {S : P → W →L[ℝ] W'} (hS : StrongAt S p₀) (h : StrongAt T p₀) : StrongAt (fun p => (S p).comp (T p)) p₀ := fun z =>
  ContinuousAt.comp (f := fun x : P × V => (x.1, T x.1 x.2)) (g := fun y : P × W => S y.1 y.2) (x := (p₀, z)) (hS (T p₀ z)) (continuousAt_fst.prodMk (h z))

theorem add {T' : P → V →L[ℝ] W} (h : StrongAt T p₀) (h' : StrongAt T' p₀) : StrongAt (fun p => T p + T' p) p₀ := fun z => (h z).add (h' z)

theorem comap (h : StrongAt T p₀) {P' : Type*} [TopologicalSpace P'] {g : P' → P} {q₀ : P'} (hg : ContinuousAt g q₀) (e : g q₀ = p₀) : StrongAt (fun q => T (g q)) q₀ := fun z => by
  refine ContinuousAt.comp (f := fun x : P' × V => (g x.1, x.2)) (g := fun y : P × V => T y.1 y.2) (x := (q₀, z)) ?_ ((ContinuousAt.comp (x := (q₀, z)) hg continuousAt_fst).prodMk continuousAt_snd)
  change ContinuousAt _ (g q₀, z)
  rw [e]; exact h z

/-- A family which is continuous on `B × V`, for a neighbourhood `B` of `p₀`. -/
theorem of_continuousOn {B : Set P} (hB : B ∈ 𝓝 p₀) (h : ContinuousOn (fun x : P × V => T x.1 x.2) (B ×ˢ univ)) : StrongAt T p₀ := fun _ => h.continuousAt (prod_mem_nhds hB univ_mem)

end StrongAt

/-! ## 2. The class -/

/-- **Maps `f_p` with a uniform derivative `L_p` at `z₀`**, for `p` near `p₀`. -/
structure UnifDeriv (f : P → V → W) (L : P → V →L[ℝ] W) (p₀ : P) (z₀ : V) : Prop where
  contracts : Contracts (fun p k => f p (z₀ + k)) L p₀
  cont : ContinuousAt (fun x : P × V => f x.1 x.2) (p₀, z₀)
  bdd : ∃ C, ∀ᶠ p in 𝓝 p₀, ‖L p‖ ≤ C

namespace UnifDeriv

variable {f g : P → V → W} {L M : P → V →L[ℝ] W} {z₀ : V}

theorem congr (h : UnifDeriv f L p₀ z₀) (e : ∀ᶠ p in 𝓝 p₀, f p = g p) : UnifDeriv g L p₀ z₀ where
  contracts ε hε := by
    obtain ⟨r, hr, h1⟩ := h.contracts ε hε
    refine ⟨r, hr, (h1.and e).mono fun p hp k k' hk hk' => ?_⟩
    have := hp.1 k k' hk hk'
    simp only [hp.2] at this
    exact this
  cont := by
    refine h.cont.congr ?_
    rw [nhds_prod_eq]
    exact (Filter.Eventually.prod_inl e _).mono fun x hx => congrFun hx x.2
  bdd := h.bdd

theorem id : UnifDeriv (fun _ : P => fun z : V => z) (fun _ => ContinuousLinearMap.id ℝ V) p₀ z₀ where
  contracts ε hε := ⟨1, one_pos, Eventually.of_forall fun p k k' _ _ => by
    rw [ContinuousLinearMap.id_apply, add_sub_add_left_eq_sub, sub_self, norm_zero]; positivity⟩
  cont := continuousAt_snd
  bdd := ⟨_, Eventually.of_forall fun _ => le_rfl⟩

theorem add (h : UnifDeriv f L p₀ z₀) (h' : UnifDeriv g M p₀ z₀) : UnifDeriv (fun p z => f p z + g p z) (fun p => L p + M p) p₀ z₀ where
  contracts := h.contracts.add h'.contracts
  cont := h.cont.add h'.cont
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    obtain ⟨C', hC'⟩ := h'.bdd
    exact ⟨C + C', (hC.and hC').mono fun p hp => (norm_add_le _ _).trans (add_le_add hp.1 hp.2)⟩

/-- The increments of `f_p`. -/
lemma lipschitz (h : UnifDeriv f L p₀ z₀) : ∃ C > 0, ∃ r > 0, ∀ᶠ p in 𝓝 p₀, ∀ k k' : V, ‖k‖ < r → ‖k'‖ < r → ‖f p (z₀ + k) - f p (z₀ + k')‖ ≤ C * ‖k - k'‖ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨r, hr, h1⟩ := h.contracts 1 one_pos
  refine ⟨|C| + 1, by positivity, r, hr, (hC.and h1).mono fun p hp k k' hk hk' => ?_⟩
  have h2 := hp.2 k k' hk hk'
  have h3 : ‖L p (k - k')‖ ≤ |C| * ‖k - k'‖ := (L p).le_of_opNorm_le (hp.1.trans (le_abs_self C)) _
  have h4 := norm_add_le (f p (z₀ + k) - f p (z₀ + k') - L p (k - k')) (L p (k - k'))
  rw [sub_add_cancel] at h4
  linarith

/-- **Composition with a map with a strict derivative.** -/
theorem comp_smooth (h : UnifDeriv f L p₀ z₀) {G : W → W'} {G' : W →L[ℝ] W'} (hG : HasStrictFDerivAt G G' (f p₀ z₀)) : UnifDeriv (fun p z => G (f p z)) (fun p => G'.comp (L p)) p₀ z₀ where
  contracts ε hε := by
    obtain ⟨C, hC, r, hr, h1⟩ := h.lipschitz
    set c := ε / 2 / C
    have hc : 0 < c := by positivity
    have h2 : ∀ᶠ x : W × W in 𝓝 (f p₀ z₀, f p₀ z₀), ‖G x.1 - G x.2 - G' (x.1 - x.2)‖ ≤ c * ‖x.1 - x.2‖ := hG.isLittleO.bound hc
    rw [nhds_prod_eq] at h2
    obtain ⟨S, hS, S', hS', h3⟩ := Filter.eventually_prod_iff.1 h2
    have h4 : ∀ᶠ x : P × V in 𝓝 (p₀, z₀), S (f x.1 x.2) ∧ S' (f x.1 x.2) := (h.cont.eventually hS).and (h.cont.eventually hS')
    rw [nhds_prod_eq] at h4
    obtain ⟨T, hT, T', hT', h5⟩ := Filter.eventually_prod_iff.1 h4
    obtain ⟨r', hr', h6⟩ := Metric.eventually_nhds_iff.1 hT'
    obtain ⟨r₂, hr₂, h7⟩ := h.contracts (ε / 2 / (‖G'‖ + 1)) (by positivity)
    have hd : ∀ k : V, ‖k‖ < r' → T' (z₀ + k) := fun k hk => h6 (by simpa [dist_eq_norm] using hk)
    refine ⟨min r (min r' r₂), lt_min hr (lt_min hr' hr₂), ((h1.and hT).and h7).mono fun p hp k k' hk hk' => ?_⟩
    have a1 := hp.1.1 k k' (hk.trans_le (min_le_left _ _)) (hk'.trans_le (min_le_left _ _))
    have b1 := h5 hp.1.2 (hd k (hk.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have b2 := h5 hp.1.2 (hd k' (hk'.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have a2 := h3 b1.1 b2.2
    have a3 := hp.2 k k' (hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (hk'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have e : G (f p (z₀ + k)) - G (f p (z₀ + k')) - G'.comp (L p) (k - k') = (G (f p (z₀ + k)) - G (f p (z₀ + k')) - G' (f p (z₀ + k) - f p (z₀ + k'))) +
        G' (f p (z₀ + k) - f p (z₀ + k') - L p (k - k')) := by
      rw [ContinuousLinearMap.comp_apply, map_sub G' (f p (z₀ + k) - f p (z₀ + k'))]; abel
    change ‖G (f p (z₀ + k)) - G (f p (z₀ + k')) - G'.comp (L p) (k - k')‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a4 : ‖G (f p (z₀ + k)) - G (f p (z₀ + k')) - G' (f p (z₀ + k) - f p (z₀ + k'))‖ ≤ ε / 2 * ‖k - k'‖ :=
      a2.trans ((mul_le_mul_of_nonneg_left a1 hc.le).trans (le_of_eq (by simp only [c]; field_simp)))
    have a5 : ‖G' (f p (z₀ + k) - f p (z₀ + k') - L p (k - k'))‖ ≤ ε / 2 * ‖k - k'‖ := by
      refine (G'.le_opNorm _).trans ((mul_le_mul_of_nonneg_left a3 (norm_nonneg _)).trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg G']
    linarith
  cont := ContinuousAt.comp (f := fun x : P × V => f x.1 x.2) (x := (p₀, z₀)) (g := G) hG.continuousAt h.cont
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨‖G'‖ * C, hC.mono fun p hp => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))⟩

/-- **Composition with a strongly continuous family of linear operators.** -/
theorem comp_clm (h : UnifDeriv f L p₀ z₀) {T : P → W →L[ℝ] W'} (hT : StrongAt T p₀) : UnifDeriv (fun p z => T p (f p z)) (fun p => (T p).comp (L p)) p₀ z₀ where
  contracts ε hε := by
    obtain ⟨C, hC, h1⟩ := hT.exists_bound
    obtain ⟨r, hr, h2⟩ := h.contracts (ε / C) (by positivity)
    refine ⟨r, hr, (h1.and h2).mono fun p hp k k' hk hk' => ?_⟩
    have e : T p (f p (z₀ + k)) - T p (f p (z₀ + k')) - (T p).comp (L p) (k - k') = T p (f p (z₀ + k) - f p (z₀ + k') - L p (k - k')) := by
      rw [ContinuousLinearMap.comp_apply, ← map_sub, ← map_sub]
    change ‖T p (f p (z₀ + k)) - T p (f p (z₀ + k')) - (T p).comp (L p) (k - k')‖ ≤ _
    rw [e]
    refine ((T p).le_of_opNorm_le hp.1 _).trans ((mul_le_mul_of_nonneg_left (hp.2 k k' hk hk') hC.le).trans (le_of_eq ?_))
    field_simp
  cont := ContinuousAt.comp (f := fun x : P × V => (x.1, f x.1 x.2)) (g := fun y : P × W => T y.1 y.2) (x := (p₀, z₀)) (hT _) (continuousAt_fst.prodMk h.cont)
  bdd := by
    obtain ⟨C, hC, h1⟩ := hT.exists_bound
    obtain ⟨C', hC'⟩ := h.bdd
    exact ⟨C * C', (h1.and hC').mono fun p hp => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hp.1 hp.2 (norm_nonneg _) hC.le)⟩

theorem clm {T : P → V →L[ℝ] W} (hT : StrongAt T p₀) : UnifDeriv (fun p z => T p z) T p₀ z₀ := (UnifDeriv.id (z₀ := z₀)).comp_clm hT

/-- **Pairs.** -/
theorem prodMk {f' : P → V → W'} {L' : P → V →L[ℝ] W'} (h : UnifDeriv f L p₀ z₀) (h' : UnifDeriv f' L' p₀ z₀) : UnifDeriv (fun p z => (f p z, f' p z)) (fun p => (L p).prod (L' p)) p₀ z₀ := by
  have h1 := (h.comp_clm (StrongAt.const (ContinuousLinearMap.inl ℝ W W'))).add (h'.comp_clm (StrongAt.const (ContinuousLinearMap.inr ℝ W W')))
  have e1 : (fun p z => ContinuousLinearMap.inl ℝ W W' (f p z) + ContinuousLinearMap.inr ℝ W W' (f' p z)) = fun p z => (f p z, f' p z) := by funext p z; simp
  have e2 : (fun p => (ContinuousLinearMap.inl ℝ W W').comp (L p) + (ContinuousLinearMap.inr ℝ W W').comp (L' p)) = fun p => (L p).prod (L' p) := by
    funext p; refine ContinuousLinearMap.ext fun z => ?_; simp
  rw [e1, e2] at h1
  exact h1

theorem neg (h : UnifDeriv f L p₀ z₀) : UnifDeriv (fun p z => -f p z) (fun p => -L p) p₀ z₀ := by
  have h1 := h.comp_clm (StrongAt.const (-ContinuousLinearMap.id ℝ W))
  have e : (fun p => (-ContinuousLinearMap.id ℝ W).comp (L p)) = fun p => -L p := by funext p; exact ContinuousLinearMap.ext fun z => rfl
  rw [e] at h1
  exact h1

theorem sub (h : UnifDeriv f L p₀ z₀) (h' : UnifDeriv g M p₀ z₀) : UnifDeriv (fun p z => f p z - g p z) (fun p => L p - M p) p₀ z₀ := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Two linear families with the same values near `p₀`. -/
theorem congr_deriv (h : UnifDeriv f L p₀ z₀) (e : ∀ p, L p = M p) : UnifDeriv f M p₀ z₀ := (funext e : L = M) ▸ h

/-- A map of class `C¹`, without parameters. -/
theorem of_contDiff {F : V → W} (hF : ContDiff ℝ 1 F) : UnifDeriv (fun _ : P => F) (fun _ => fderiv ℝ F z₀) p₀ z₀ :=
  (UnifDeriv.id (p₀ := p₀) (z₀ := z₀)).comp_smooth (hF.contDiffAt.hasStrictFDerivAt (by simp))

end UnifDeriv

/-! ## 3. Parameters in smooth coefficients -/

section Smooth

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Parameters which enter through smooth coefficients**: if `F(q, z)` is of class `C¹`, then `F(q, z₀ + ·)` has, for `q` near `q₀`, the estimate with the operator `∂_z F(q₀, z₀)`. -/
theorem contracts_of_contDiff {F : Λ × V → W} (hF : ContDiff ℝ 1 F) (q₀ : Λ) (z₀ : V) :
    Contracts (fun q k => F (q, z₀ + k)) (fun _ => (fderiv ℝ F (q₀, z₀)).comp (ContinuousLinearMap.inr ℝ Λ V)) q₀ := by
  intro ε hε
  obtain ⟨r, hr, h1⟩ := (UnifDeriv.of_contDiff (P := Unit) (p₀ := ()) (z₀ := (q₀, z₀)) hF).contracts ε hε
  have h2 := h1.self_of_nhds
  refine ⟨r, hr, eventually_of_mem (Metric.ball_mem_nhds q₀ hr) fun q hq k k' hk hk' => ?_⟩
  have h3 : ∀ k : V, ‖k‖ < r → ‖((q - q₀, k) : Λ × V)‖ < r := fun k hk => by
    rw [Prod.norm_def]; exact max_lt (by rwa [← dist_eq_norm]) hk
  have h4 := h2 (q - q₀, k) (q - q₀, k') (h3 k hk) (h3 k' hk')
  have e : ∀ k : V, ((q₀, z₀) : Λ × V) + (q - q₀, k) = (q, z₀ + k) := fun k => Prod.ext (add_sub_cancel _ _) rfl
  have e' : ((q - q₀, k) : Λ × V) - (q - q₀, k') = (0, k - k') := Prod.ext (sub_self _) rfl
  simp only [e, e'] at h4
  refine h4.trans (le_of_eq ?_)
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

/-- **Norm convergence**: if `F(q, z) = A_q z` is of class `C¹` in `(q, z)`, then `‖A_q - A_{q₀}‖ → 0`. -/
theorem tendsto_norm_of_contDiff {F : Λ × V → W} (hF : ContDiff ℝ 1 F) {A : Λ → V →L[ℝ] W} (hA : ∀ q z, F (q, z) = A q z) (q₀ : Λ) : Tendsto (fun q => ‖A q - A q₀‖) (𝓝 q₀) (𝓝 0) := by
  have e : ∀ q, A q = (fderiv ℝ F (q, 0)).comp (ContinuousLinearMap.inr ℝ Λ V) := fun q => by
    have h1 : HasFDerivAt (fun z : V => F (q, z)) ((fderiv ℝ F (q, 0)).comp (ContinuousLinearMap.inr ℝ Λ V)) 0 :=
      ((hF.differentiable (by simp) (q, 0)).hasFDerivAt).comp (0 : V) (hasFDerivAt_prodMk_right q 0)
    have h2 : (fun z : V => F (q, z)) = A q := funext fun z => hA q z
    rw [h2] at h1
    exact (A q).hasFDerivAt.unique h1
  have hc : Continuous A := by
    rw [show A = fun q => (fderiv ℝ F (q, 0)).comp (ContinuousLinearMap.inr ℝ Λ V) from funext e]
    exact ((hF.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_comp continuous_const
  have := ((hc.sub (continuous_const (y := A q₀))).norm).tendsto q₀
  simpa using this

end Smooth

end SFT.Fredholm
