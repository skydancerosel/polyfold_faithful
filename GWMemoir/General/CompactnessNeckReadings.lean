import GWMemoir.General.CompactnessNeckMaps

/-!
# Convergence on the necks, read in a chart of the target

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.9 and Remark 4.10.

Let `f_n` be `J`-holomorphic maps on the annuli `|c_n| < |z| < 1`, `c_n → 0`, which converge with all derivatives to a smooth
map `F` for `0 < |z| ≤ 1`, and lose no energy on the necks (`NeckMaps`).  Let `ψ` be a chart of `Q` whose domain contains
the image of `F`.  In the coordinates `z = e^{-2π(s + it)}` and on `0 ≤ s ≤ R_n/2 + 1`, `|c_n| = e^{-2πR_n}`, or on
`s ≥ 0` for `c_n = 0` (`NeckMaps.range`):

* `NeckMaps.eventually_source`: the maps `f_n` take values in the domain of `ψ` and are smooth.
* **`NeckMaps.small`**: for `ν < 2π` all derivatives of order at least `1` of `ψ ∘ f_n - ψ ∘ F` are at most `ε e^{-νs}` for
  large `n`.
* `NeckMaps.reading`: the reading of `F`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

lemma expPolar_eq_cylMap (p : ℝ × ℝ) : expPolar p = cylMap (ptL p) := by
  rw [expPolar, cylMap, ptL_apply]
  congr 1
  have : pt p.1 p.2 = (p.1 : ℂ) + p.2 * Complex.I := by apply Complex.ext <;> simp
  rw [this]; push_cast; ring

lemma norm_expPolar_eq (p : ℝ × ℝ) : ‖expPolar p‖ = Real.exp (-(2 * Real.pi) * p.1) := by
  rw [expPolar_eq_cylMap, norm_cylMap, ptL_apply, pt_re]

lemma contDiff_expPolar : ContDiff ℝ ∞ expPolar := by
  have h : expPolar = fun p => cylMap (ptL p) := funext expPolar_eq_cylMap
  have h1 : ContDiff ℝ ∞ cylMap := by
    unfold cylMap
    exact (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ |>.comp (contDiff_const.mul contDiff_id)
  rw [h]; exact h1.comp ptL.contDiff

lemma expPolar_mem_closedBall {p : ℝ × ℝ} (hp : 0 ≤ p.1) : expPolar p ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_expPolar_eq]
  exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

lemma expPolar_ne_zero_all (p : ℝ × ℝ) : expPolar p ≠ 0 := Complex.exp_ne_zero _

lemma expPolar_period (s t : ℝ) : expPolar (s, t + 1) = expPolar (s, t) := by
  rw [expPolar_eq_cylMap, expPolar_eq_cylMap]
  have : ptL (s, t + 1) = ptL (s, t) + Complex.I := by
    rw [ptL_apply, ptL_apply]; apply Complex.ext <;> simp
  rw [this, cylMap_add_I]

/-- Translation by an integer in the angle. -/
lemma iteratedFDeriv_fract {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × ℝ → V}
    (hG : ∀ s t, G (s, t + 1) = G (s, t)) (k : ℕ) (p : ℝ × ℝ) :
    iteratedFDeriv ℝ k G p = iteratedFDeriv ℝ k G (p.1, Int.fract p.2) := by
  have h1 : ∀ (j : ℤ) (q : ℝ × ℝ), G (q + ((0 : ℝ), (j : ℝ))) = G q := fun j q => by
    have : Function.Periodic (fun t => G (q.1, t)) 1 := fun t => hG _ _
    have h2 := this.int_mul j q.2
    simp only [mul_one] at h2
    change G (q.1 + 0, q.2 + j) = G (q.1, q.2)
    rw [add_zero]; exact h2
  have h3 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := G) k ((0 : ℝ), ((⌊p.2⌋ : ℤ) : ℝ)) (p.1, Int.fract p.2)
  have h4 : (fun q => G (q + ((0 : ℝ), ((⌊p.2⌋ : ℤ) : ℝ)))) = G := funext (h1 _)
  rw [h4] at h3
  rw [h3]
  congr 1
  refine Prod.ext (by simp) ?_
  change p.2 = Int.fract p.2 + ⌊p.2⌋
  exact (Int.fract_add_floor _).symm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-- **`J`-holomorphic maps on long necks** which converge for `0 < |z| ≤ 1` to a map which is smooth at `0`, without loss of
energy. -/
structure NeckMaps (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (c : ℕ → ℂ) (f : ℕ → ℂ → Q) (F : ℂ → Q) :
    Prop where
  lim : Tendsto c atTop (𝓝 0)
  hol : ∀ᶠ n in atTop, IsJHol J (f n) (annulus ‖c n‖ 1)
  mass : LimMass (fun ρ n => energy om J (f n) (annulus (‖c n‖ / ρ) ρ)) 0
  conv : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → SmoothConvAt ℂ E atTop f F z
  smooth : ∀ z ∈ closedBall (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ F z

namespace NeckMaps

variable {c : ℕ → ℂ} {f : ℕ → ℂ → Q} {F : ℂ → Q} (h : NeckMaps om J c f F)

/-- The part `0 ≤ s ≤ R_n/2 + 1` of the neck, `|c_n| = e^{-2πR_n}`; for `c_n = 0` all `s ≥ 0`. -/
def range (c : ℕ → ℂ) (n : ℕ) : Set ℝ := {s | 0 ≤ s ∧ (c n ≠ 0 → s ≤ radLog ‖c n‖ / 2 + 1)}

include h

lemma conv' (z : ℂ) (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)) :=
  (h.conv z (mem_closedBall_zero_iff.2 hz1.le) hz).tendsto

lemma continuousAt_zero : ContinuousAt F 0 := (h.smooth 0 (mem_closedBall_self zero_le_one)).continuousAt

/-- **The parts `s ≥ S` of the necks are mapped near `F(0)`.** -/
theorem exists_values [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {O : Set Q} (hO : O ∈ 𝓝 (F 0)) :
    ∃ S : ℝ, 0 < S ∧ ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, S ≤ p.1 → p.1 ∈ range c n → f n (expPolar p) ∈ O := by
  obtain ⟨Λ⟩ := exists_actionCover (E := E) (om := om) (J := J) hJ.isTame
  obtain ⟨S, hS, h1⟩ := exists_neck_values Λ hJ h.lim h.hol h.mass rfl h.continuousAt_zero h.conv' hO
  refine ⟨S, hS, h1.mono fun n h2 p hp hr => ?_⟩
  have hre : (ptL p).re = p.1 := by rw [ptL_apply, pt_re]
  rw [expPolar_eq_cylMap]
  exact h2 _ (by rwa [hre]) (by rw [hre]; exact hr.2)

omit h in
/-- The parts `0 ≤ s ≤ S`, up to periodicity. -/
lemma eventually_bounded_part {P : ℕ → ℝ × ℝ → Prop} (hper : ∀ n (p : ℝ × ℝ), P n (p.1, Int.fract p.2) → P n p) (S : ℝ)
    (hP : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ∀ᶠ q : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝 p, P q.1 q.2) :
    ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S → P n p := by
  have h1 := eventually_forall_compact (l := (atTop : Filter ℕ)) ((isCompact_Icc (a := (0 : ℝ)) (b := S)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))) (P := P) fun p hp => hP p hp.1.1
  filter_upwards [h1] with n hn p h2 h3
  exact hper n p (hn _ ⟨⟨h2, h3⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

omit h in
lemma tendsto_expPolar (p : ℝ × ℝ) : Tendsto (fun q : ℕ × (ℝ × ℝ) => (q.1, expPolar q.2)) (atTop ×ˢ 𝓝 p)
    (atTop ×ˢ 𝓝 (expPolar p)) := tendsto_id.prodMap (continuous_expPolar.tendsto p)

omit h in
lemma expPolar_fract (p : ℝ × ℝ) : expPolar (p.1, Int.fract p.2) = expPolar p := by
  have h1 : Function.Periodic (fun t => expPolar (p.1, t)) 1 := fun t => expPolar_period _ _
  have h2 := h1.sub_int_mul_eq ⌊p.2⌋ (x := p.2)
  simp only [mul_one] at h2
  exact h2

variable {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
  (hF : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ ψ.source)

include hψ hF

/-- The readings converge with all derivatives for bounded `s`. -/
lemma pointJetConv {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    PointJetConv ⊤ atTop (fun n p => ψ (f n (expPolar p))) (fun p => ψ (F (expPolar p))) p := by
  have hz := expPolar_mem_closedBall hp
  have h1 := h.conv _ hz (expPolar_ne_zero_all p)
  have h2 : SmoothConvAt E E (atTop : Filter ℕ) (fun _ => ψ) ψ (F (expPolar p)) := smoothConvAt_const (by
    filter_upwards [ψ.open_source.mem_nhds (hF _ hz)] with q hq using contMDiffAt_of_mem_maximalAtlas hψ hq)
  have h3 := smoothConvAt_iff_pointJetConv.1 (h2.comp h1)
  exact h3.comp_smooth (.of_forall fun q => contDiff_expPolar.contDiffAt)

/-- **On the necks the maps take values in the domain of `ψ` and are smooth.** -/
theorem eventually_source [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) :
    ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ range c n → f n (expPolar p) ∈ ψ.source ∧
      ContDiffAt ℝ ∞ (fun p => ψ (f n (expPolar p))) p := by
  have h0 : F 0 ∈ ψ.source := hF 0 (mem_closedBall_self zero_le_one)
  obtain ⟨S, hS, h1⟩ := h.exists_values hJ (ψ.open_source.mem_nhds h0)
  have h2 := eventually_bounded_part (P := fun n p => f n (expPolar p) ∈ ψ.source)
    (fun n p hp => by rwa [expPolar_fract] at hp) S fun p hp =>
      ((h.conv _ (expPolar_mem_closedBall hp) (expPolar_ne_zero_all p)).tendsto.comp (tendsto_expPolar p)).eventually
        (ψ.open_source.mem_nhds (hF _ (expPolar_mem_closedBall hp)))
  have h3 := eventually_bounded_part (P := fun n p => ContDiffAt ℝ ∞ (fun p => ψ (f n (expPolar p))) p)
    (fun n p hp => by
      set v : ℝ × ℝ := (0, (⌊p.2⌋ : ℤ)) with hv
      have e1 : (p.1, Int.fract p.2) = p - v := Prod.ext (by simp [hv]) (Int.self_sub_floor p.2).symm
      have e2 : (fun p => ψ (f n (expPolar p))) = (fun p => ψ (f n (expPolar p))) ∘ fun q => q - v := by
        funext q
        have h4 := (show Function.Periodic (fun t => expPolar (q.1, t)) 1 from fun t => expPolar_period _ _).sub_int_mul_eq
          ⌊p.2⌋ (x := q.2)
        simp only [mul_one] at h4
        have h5 : expPolar (q - v) = expPolar q := by
          rw [← h4]; congr 1; exact Prod.ext (by simp [hv]) (by simp [hv])
        simp only [comp_apply, h5]
      rw [e2]
      exact ContDiffAt.comp p (by rw [← e1]; exact hp) (contDiffAt_id.sub contDiffAt_const)) S fun p hp =>
      (h.pointJetConv hψ hF hp).smooth
  filter_upwards [h1, h2, h3, h.hol, eventually_lt_radLog h.lim 4] with n a1 a2 a3 a4 a5 p hp
  rcases le_total p.1 S with h6 | h6
  · exact ⟨a2 p hp.1 h6, a3 p hp.1 h6⟩
  · have h7 := a1 p h6 hp
    refine ⟨h7, ?_⟩
    have hin : expPolar p ∈ annulus ‖c n‖ 1 := by
      rw [annulus, mem_ofPred_eq, norm_expPolar_eq]
      have hπ := Real.pi_pos
      refine ⟨?_, Real.exp_lt_one_iff.2 (by nlinarith)⟩
      by_cases hcn : c n = 0
      · rw [hcn, norm_zero]; exact Real.exp_pos _
      · rw [← exp_radLog (norm_pos_iff.2 hcn)]
        refine Real.exp_lt_exp.2 ?_
        have := a5 hcn; have := hp.2 hcn
        nlinarith
    have h8 := (contMDiffAt_of_mem_maximalAtlas hψ h7).comp _ (a4.smooth.contMDiffAt ((isOpen_annulus _ _).mem_nhds hin))
    exact (h8.contDiffAt).comp p contDiff_expPolar.contDiffAt

/-- The reading of the limit. -/
theorem reading {μ : ℝ} (hμ : μ ≤ 2 * Real.pi) :
    NeckReading μ (fun p => ψ (F (expPolar p))) (ψ (F 0)) := by
  have h1 := neckReading_of_smooth (G := fun z => ψ (F z)) (fun z hz =>
    ((contMDiffAt_of_mem_maximalAtlas hψ (hF z hz)).comp z (h.smooth z hz)).contDiffAt) hμ
  simpa only [← expPolar_eq_cylMap] using h1

/-- **The derivatives of the difference on the necks**, with any weight `ν < 2π`. -/
theorem small [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {ν : ℝ} (hν : 0 ≤ ν) (hν' : ν < 2 * Real.pi) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ range c n →
      ‖iteratedFDeriv ℝ (k + 1) (fun p => ψ (f n (expPolar p)) - ψ (F (expPolar p))) p‖ ≤ ε * Real.exp (-(ν * p.1)) := by
  obtain ⟨μ, hμ, hμ'⟩ := exists_between hν'
  obtain ⟨Λ⟩ := exists_actionCover (E := E) (om := om) (J := J) hJ.isTame
  obtain ⟨C, S, hC, h1⟩ := exists_neck_derivatives Λ hJ (hν.trans_lt hμ) hμ' h.lim h.hol h.mass rfl h.continuousAt_zero
    h.conv' hψ (hF 0 (mem_closedBall_self zero_le_one)) k
  simp only [← expPolar_eq_cylMap] at h1
  have hU := h.reading hψ hF hμ'.le
  obtain ⟨C', S', hC', h2⟩ := hU.decay (k + 1)
  have hs := h.eventually_source hψ hF hJ
  refine small_of_decay (F := fun n p => ‖iteratedFDeriv ℝ (k + 1) (fun p => ψ (f n (expPolar p)) - ψ (F (expPolar p))) p‖)
    (I := range c) hμ hν (C := C + C') (S := max S S') ?_ (fun S₁ ε₁ hε₁ => ?_) ε hε
  · filter_upwards [h1, hs] with n a1 a2 p hp hS
    have e1 : iteratedFDeriv ℝ (k + 1) (fun p => ψ (f n (expPolar p)) - ψ (F (expPolar p))) p =
        iteratedFDeriv ℝ (k + 1) (fun p => ψ (f n (expPolar p))) p -
          iteratedFDeriv ℝ (k + 1) (fun p => ψ (F (expPolar p))) p :=
      iteratedFDeriv_sub_apply ((a2 p hp).2.of_le (leInfty _)) ((hU.smooth p hp.1).of_le (leInfty _))
    have e2 : iteratedFDeriv ℝ (k + 1) (fun p => ψ (F (expPolar p)) - ψ (F 0)) p =
        iteratedFDeriv ℝ (k + 1) (fun p => ψ (F (expPolar p))) p := by
      have := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k + 1) (f := fun p => ψ (F (expPolar p)))
        (g := fun _ => ψ (F 0)) (x := p) ((hU.smooth p hp.1).of_le (leInfty _)) contDiffAt_const
      rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero] at this
      exact this
    rw [e1, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add (a1 p ((le_max_left _ _).trans hS) hp.2) ?_)
    rw [← e2]; exact h2 p ((le_max_right _ _).trans hS)
  · have h3 := eventually_bounded_part
      (P := fun n p => ‖iteratedFDeriv ℝ (k + 1) (fun p => ψ (f n (expPolar p)) - ψ (F (expPolar p))) p‖ ≤ ε₁)
      (fun n p hp => by
        rw [iteratedFDeriv_fract (fun s t => by simp only [expPolar_period])]; exact hp) S₁ fun p hp => by
      have h4 := h.pointJetConv hψ hF hp
      have h5 := (h4.prodMk (PointJetConv.const h4.smooth_lim)).smooth_comp
        (g₂ := fun z : E × E => z.1 - z.2) (.of_forall fun z => (contDiff_fst.sub contDiff_snd).contDiffAt)
      have h6 := (h5.tendsto (k + 1) le_top).norm
      have e : iteratedFDeriv ℝ (k + 1) (fun p : ℝ × ℝ => ψ (F (expPolar p)) - ψ (F (expPolar p))) p = 0 := by
        simp only [sub_self]
        exact congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (n := k + 1) (E := ℝ × ℝ) (F := E)) p
      have h7 : Tendsto (fun q : ℕ × (ℝ × ℝ) => ‖iteratedFDeriv ℝ (k + 1)
          (fun p => ψ (f q.1 (expPolar p)) - ψ (F (expPolar p))) q.2‖) (atTop ×ˢ 𝓝 p) (𝓝 0) := by
        rw [← norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) E), ← e]; exact h6
      exact (h7.eventually (gt_mem_nhds hε₁)).mono fun _ => le_of_lt
    filter_upwards [h3] with n hn p hp hS using hn p hp.1 hS

end NeckMaps

end GWMemoir.General
