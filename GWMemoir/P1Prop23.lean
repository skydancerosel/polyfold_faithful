import GWMemoir.P1Prop22

/-!
# The uniform convergence of the sections of a weakly convergent sequence

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the spaces
`H^{3,δ₀}_c(S, u*TQ)`, pp. 66–68) and Theorem 3.22.  Let `η_n`, `η` be continuous sections along
`u` represented by `v_n`, `v`, where `v_n` is bounded and converges weakly to `v`.  The blocks
converge in `H^{2,0} ⊂ C⁰` (`p1pq_blocks_strong`), so on every piece of the atlas (disc cores, and
neighbourhoods of the nodal points with the points included) the sections converge uniformly.

## Main results

* `p1pqKd`, `p1pqKn`: the pieces, compact and covering the surface;
* `p1pq_disc_sup`, `p1pq_neck_sup`: the sup bounds in the norm of `H^{2,0}`;
* **`p1pq_section_unif`**: `(u(y_n), η_n(y_n)) → (u(y), η(y))` in the tangent bundle whenever
  `y_n → y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {l : Ultrafilter ℕ}

/-- The sup bound on a half-cylinder in the norm of `H^{2,δ}`. -/
lemma p1pq_abs_le_half {d : ℝ} {hd : 0 ≤ d} (w : H 2 hd) {h : ℝ × ℝ → ℝ} {a : ℝ}
    (hh : ContinuousOn h (Ioi a ×ˢ univ)) (hper : ∀ s t, h (s, t + 1) = h (s, t))
    (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] h) {p : ℝ × ℝ} (hp : a < p.1) : |h p| ≤ 3 * ‖w‖ := by
  set U : Set (ℝ × ℝ) := Ioi a ×ˢ Ioo 0 1
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hb := abs_le_of_ae_eq w hU (prod_mono (subset_univ _) le_rfl)
    (hh.mono (prod_mono le_rfl (subset_univ _))) hw
  have hP : Function.Periodic (fun t => h (p.1, t)) 1 := fun t => hper p.1 t
  have e : h p = h (p.1, Int.fract p.2) := by
    have := hP.sub_int_mul_eq (x := p.2) ⌊p.2⌋
    simp only [mul_one] at this
    rw [Int.fract, this]
  rw [e]
  set q : ℝ × ℝ := (p.1, Int.fract p.2)
  have hq : q ∈ closure U := by
    rw [closure_prod_eq, closure_Ioi, closure_Ioo zero_ne_one]
    exact ⟨le_of_lt hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hne : (𝓝[U] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  have hc : ContinuousAt h q :=
    hh.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  exact le_of_tendsto ((hc.tendsto.mono_left nhdsWithin_le_nhds).abs)
    (eventually_nhdsWithin_of_forall hb)

section Sections

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (hu : Continuous u)
  (A : SectionAtlas (E := E) X u)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-! ## 1. The pieces -/

/-- The core of a disc of the atlas. -/
def p1pqKd (i : Fin A.nd) : Set X.S :=
  X.discPt (A.center i) (A.ε i) '' {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16}

/-- The neck piece at a nodal point, with the nodal point. -/
def p1pqKn (j : Fin A.nn) : Set X.S :=
  insert (A.node j) (X.polar (A.hol j) '' {p : ℝ × ℝ | A.s0 j + 1 ≤ p.1})

lemma p1pq_isCompact_Kd (i : Fin A.nd) : IsCompact (p1pqKd A i) := by
  refine IsCompact.image_of_continuousOn (isCompact_KP.of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun p hp => ?_) fun p hp =>
    (continuousAt_discPt A i (mem_discD_of_core hp)).continuousWithinAt
  exact (show p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 from le_trans hp (by norm_num))

lemma p1pq_isCompact_Kn (j : Fin A.nn) : IsCompact (p1pqKn A j) := by
  set r := Real.exp (-2 * Real.pi * (A.s0 j + 1))
  have hmem : ∀ z : ℂ, ‖z‖ ≤ r → z ≠ 0 → ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ expPolar p = z := by
    intro z hz h
    obtain ⟨p, hp, -⟩ := exists_expPolar_eq h
    refine ⟨p, ?_, hp⟩
    rw [← hp, norm_expPolar] at hz
    have := Real.exp_le_exp.1 hz
    nlinarith [Real.pi_pos]
  obtain ⟨hs, h0', -⟩ := A.isHol j
  have h0t : (0 : ℂ) ∈ (A.hol j).target := h0' ▸ (A.hol j).map_source hs
  have hsub : closedBall (0 : ℂ) r ⊆ (A.hol j).target := by
    intro z hz
    by_cases h : z = 0
    · rw [h]; exact h0t
    · obtain ⟨p, hp, rfl⟩ := hmem z (by simpa using hz) h
      exact (A.neck_chart j p (by linarith)).1
  have e : p1pqKn A j = (A.hol j).symm '' closedBall (0 : ℂ) r := by
    ext y
    constructor
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨0, by simp [r, (Real.exp_pos _).le], by rw [← h0', (A.hol j).left_inv hs]⟩
      · refine ⟨expPolar p, ?_, rfl⟩
        rw [mem_closedBall, dist_zero_right, norm_expPolar]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, show A.s0 j + 1 ≤ p.1 from hp])
    · rintro ⟨z, hz, rfl⟩
      by_cases h : z = 0
      · left; rw [h, ← h0', (A.hol j).left_inv hs]
      · obtain ⟨p, hp, rfl⟩ := hmem z (by simpa using hz) h
        exact Or.inr ⟨p, hp, rfl⟩
  rw [e]
  exact (isCompact_closedBall _ _).image_of_continuousOn ((A.hol j).continuousOn_symm.mono hsub)

lemma p1pq_Kd_source {i : Fin A.nd} {y : X.S} (hy : y ∈ p1pqKd A i) :
    u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.center i))).source := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact (A.disc_chart i p (mem_discD_of_core hp)).2

lemma p1pq_Kn_source {j : Fin A.nn} {y : X.S} (hy : y ∈ p1pqKn A j) :
    u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.node j))).source := by
  rcases hy with rfl | ⟨p, hp, rfl⟩
  · exact mem_extChartAt_source _
  · exact (A.neck_chart j p (by have : A.s0 j + 1 ≤ p.1 := hp; linarith)).2

/-! ## 2. The sup bounds -/

variable {A}

include hu in
/-- **The sup bound on a disc core** in the norm of `H^{2,0}`. -/
theorem p1pq_disc_sup {η : Section E X} {v : (blocks A δ h0 hmono) 0} (hc : IsContSection u η)
    (hr : IsRep η v) (i : Fin A.nd) {y : X.S} (hy : y ∈ p1pqKd A i) :
    ‖secAt u (A.center i) η y‖ ≤ ∑ k, (3 * ‖p1pqI δ h0 hmono (discBlock v i k)‖) *
      ‖Module.finBasis ℝ E k‖ := by
  obtain ⟨p, hp, rfl⟩ := hy
  refine (p1nz_norm_le_sum _).trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 := abs_le_of_ae_eq (p1pqI δ h0 hmono (discBlock v i k)) isOpen_discD discD_sub
    (continuousOn_discRep A hu hc i k) (hr.1 i k) p (mem_discD_of_core hp)
  have e : discRep A i k η p =
      crd k (secAt u (A.center i) η (X.discPt (A.center i) (A.ε i) p)) := by
    show discCut p * _ = _
    rw [discCut_eq_one hp, one_mul]
  rwa [e] at h1

include hu in
/-- **The sup bound on a neck piece** in the norm of `H^{2,0}`. -/
theorem p1pq_neck_sup {η : Section E X} {v : (blocks A δ h0 hmono) 0} (hc : IsContSection u η)
    (hr : IsRep η v) (j : Fin A.nn) {y : X.S} (hy : y ∈ p1pqKn A j) :
    ‖secAt u (A.node j) η y‖ ≤ ∑ k, (|(neckBlock v j k).1| +
      3 * ‖p1pqI δ h0 hmono (neckBlock v j k).2‖) * ‖Module.finBasis ℝ E k‖ := by
  refine (p1nz_norm_le_sum _).trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hn : crd k (η (A.node j)) = (neckBlock v j k).1 := (hr.2 j k).1.symm
  rcases hy with rfl | ⟨p, hp, rfl⟩
  · rw [p1nz_secAt_node, hn]
    exact le_add_of_nonneg_right (by positivity)
  · replace hp : A.s0 j + 1 ≤ p.1 := hp
    have hq : (0 : ℝ) < (p.1 - A.s0 j, p.2).1 := by change 0 < p.1 - A.s0 j; linarith
    have h1 := p1pq_abs_le_half (p1pqI δ h0 hmono (neckBlock v j k).2)
      (continuousOn_neckRep A hu hc j k) (fun s t => neckRep_add_one A j k η s t)
      (hr.2 j k).2 (p := (p.1 - A.s0 j, p.2)) hq
    rw [p1nz_neckRep_eq] at h1
    have e1 : Real.smoothTransition (p.1 - A.s0 j, p.2).1 = 1 :=
      Real.smoothTransition.one_of_one_le (by change 1 ≤ p.1 - A.s0 j; linarith)
    have e2 : ((p.1 - A.s0 j, p.2) : ℝ × ℝ).1 + A.s0 j = p.1 := by
      change p.1 - A.s0 j + A.s0 j = p.1; ring
    rw [e1, one_mul, e2, hn] at h1
    calc |crd k (secAt u (A.node j) η (X.polar (A.hol j) p))|
        = |(neckBlock v j k).1 + (crd k (secAt u (A.node j) η (X.polar (A.hol j) p)) -
            (neckBlock v j k).1)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by gcongr)

/-! ## 3. The convergence -/

/-- `ι : TQ ⊇ T_{chart at c} → `: a point of the tangent bundle read in the chart at `c`
converges if its base point and its reading converge. -/
lemma p1pq_tendsto_tangent {ι : Type*} {f : Filter ι} {q : ι → Q} {v : ι → E} {q₀ : Q} {v₀ : E}
    {c : Q} (hq : Tendsto q f (𝓝 q₀)) (hc : q₀ ∈ (extChartAt 𝓘(ℝ, E) c).source)
    (hv : Tendsto (fun i => tangentCoordChange 𝓘(ℝ, E) (q i) c (q i) (v i)) f
      (𝓝 (tangentCoordChange 𝓘(ℝ, E) q₀ c q₀ v₀))) :
    Tendsto (fun i => (⟨q i, v i⟩ : TangentBundle 𝓘(ℝ, E) Q)) f
      (𝓝 (⟨q₀, v₀⟩ : TangentBundle 𝓘(ℝ, E) Q)) := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) c
  have hsrc : ∀ {x : Q}, x ∈ (extChartAt 𝓘(ℝ, E) c).source → ∀ w : E,
      (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ e.source := fun {x} hx w => by
    rw [e.mem_source]
    simpa [e, extChartAt_source] using hx
  have hap : ∀ {x : Q} (w : E), e (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) Q) =
      (x, tangentCoordChange 𝓘(ℝ, E) x c x w) := fun {x} w => rfl
  have h0 := hsrc hc v₀
  have ht : (q₀, tangentCoordChange 𝓘(ℝ, E) q₀ c q₀ v₀) ∈ e.toOpenPartialHomeomorph.target := by
    rw [← hap v₀]; exact e.toOpenPartialHomeomorph.map_source h0
  have h1 := (e.toOpenPartialHomeomorph.continuousAt_symm ht).tendsto.comp (hq.prodMk_nhds hv)
  have e0 : e.toOpenPartialHomeomorph.symm (q₀, tangentCoordChange 𝓘(ℝ, E) q₀ c q₀ v₀) =
      (⟨q₀, v₀⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
    rw [← hap v₀]; exact e.toOpenPartialHomeomorph.left_inv h0
  rw [e0] at h1
  refine h1.congr' ?_
  filter_upwards [hq ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) c).mem_nhds hc)] with i hi
  change e.toOpenPartialHomeomorph.symm (q i, tangentCoordChange 𝓘(ℝ, E) (q i) c (q i) (v i)) = _
  rw [← hap (v i)]; exact e.toOpenPartialHomeomorph.left_inv (hsrc hi (v i))

variable (hmono)

include hu in
/-- **The sections of a weakly convergent bounded sequence converge uniformly**, in the form:
`(u(y_n), η_n(y_n)) → (u(y), η(y))` in `TQ` whenever `y_n → y`. -/
theorem p1pq_section_unif (hδ0 : 0 < δ 0) {η : ℕ → Section E X} {ζ : Section E X}
    {v : ℕ → (blocks A δ h0 hmono) 0} {w : (blocks A δ h0 hmono) 0} {R : ℝ}
    (hηc : ∀ n, IsContSection u (η n)) (hηr : ∀ n, IsRep (η n) (v n))
    (hζc : IsContSection u ζ) (hζr : IsRep ζ w) (hR : ∀ n, ‖v n‖ ≤ R)
    (h : ∀ f : (blocks A δ h0 hmono) 0 →L[ℝ] ℝ, Tendsto (fun n => f (v n)) l (𝓝 (f w)))
    {y : ℕ → X.S} {z : X.S} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun n => (⟨u (y n), η n (y n)⟩ : TangentBundle 𝓘(ℝ, E) Q)) l
      (𝓝 (⟨u z, ζ z⟩ : TangentBundle 𝓘(ℝ, E) Q)) := by
  obtain ⟨hd, hn⟩ := p1pq_blocks_strong hδ0 hR h
  -- the difference
  have hdc : ∀ n, IsContSection u (η n + (-1 : ℝ) • ζ) := fun n => (hηc n).add (hζc.smul _)
  have hdr : ∀ n, IsRep (η n + (-1 : ℝ) • ζ) (v n + (-1 : ℝ) • w) := fun n =>
    (hηr n).add (hζr.smul _)
  have hsec : ∀ (c : X.S) n x, secAt u c (η n) x =
      secAt u c (η n + (-1 : ℝ) • ζ) x + secAt u c ζ x := fun c n x => by
    simp only [secAt, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    module
  have fin : ∀ (c : X.S), u z ∈ (extChartAt 𝓘(ℝ, E) (u c)).source →
      Tendsto (fun n => secAt u c (η n + (-1 : ℝ) • ζ) (y n)) l (𝓝 0) →
      Tendsto (fun n => (⟨u (y n), η n (y n)⟩ : TangentBundle 𝓘(ℝ, E) Q)) l
        (𝓝 (⟨u z, ζ z⟩ : TangentBundle 𝓘(ℝ, E) Q)) := fun c hc h1 => by
    refine p1pq_tendsto_tangent (c := u c) ((hu.tendsto z).comp hy) hc ?_
    have h2 := h1.add ((continuousAt_secAt hu hζc hc).tendsto.comp hy)
    rw [zero_add] at h2
    exact h2.congr fun n => (hsec c n (y n)).symm
  -- one piece contains `y_n` for `l`-almost all `n`
  have hcov : ∀ᶠ n in (l : Filter ℕ), (∃ i, y n ∈ p1pqKd A i) ∨ ∃ j, y n ∈ p1pqKn A j :=
    Eventually.of_forall fun n => by
      rcases A.cover (y n) with ⟨i, p, hp, e⟩ | ⟨j, e | ⟨p, hp, e⟩⟩
      · exact Or.inl ⟨i, p, hp, e.symm⟩
      · exact Or.inr ⟨j, Or.inl e⟩
      · exact Or.inr ⟨j, Or.inr ⟨p, hp, e.symm⟩⟩
  rcases Ultrafilter.eventually_or.1 hcov with h1 | h1
  · obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h1
    have hz : z ∈ p1pqKd A i := (p1pq_isCompact_Kd A i).isClosed.mem_of_tendsto hy hi
    refine fin (A.center i) (p1pq_Kd_source A hz) ?_
    refine squeeze_zero_norm' (hi.mono fun n hn' => p1pq_disc_sup hu (hdc n) (hdr n) i hn') ?_
    have h2 : Tendsto (fun n => ∑ k, (3 * ‖p1pqI δ h0 hmono (discBlock (v n) i k -
        discBlock w i k)‖) * ‖Module.finBasis ℝ E k‖) l
        (𝓝 (∑ k : Fin (Module.finrank ℝ E), (3 * 0) * ‖Module.finBasis ℝ E k‖)) :=
      tendsto_finsetSum _ fun k _ => ((hd i k).const_mul 3).mul_const _
    simp only [mul_zero, zero_mul, Finset.sum_const_zero] at h2
    refine h2.congr fun n => Finset.sum_congr rfl fun k _ => ?_
    have e : discBlock (v n + (-1 : ℝ) • w) i k = discBlock (v n) i k - discBlock w i k := by
      change discBlock (v n) i k + (-1 : ℝ) • discBlock w i k = _
      module
    rw [e]
  · obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 h1
    have hz : z ∈ p1pqKn A j := (p1pq_isCompact_Kn A j).isClosed.mem_of_tendsto hy hj
    refine fin (A.node j) (p1pq_Kn_source A hz) ?_
    refine squeeze_zero_norm' (hj.mono fun n hn' => p1pq_neck_sup hu (hdc n) (hdr n) j hn') ?_
    have h2 : Tendsto (fun n => ∑ k, (|(neckBlock (v n) j k).1 - (neckBlock w j k).1| +
        3 * ‖p1pqI δ h0 hmono ((neckBlock (v n) j k).2 - (neckBlock w j k).2)‖) *
          ‖Module.finBasis ℝ E k‖) l
        (𝓝 (∑ k : Fin (Module.finrank ℝ E), (0 + 3 * 0) * ‖Module.finBasis ℝ E k‖)) :=
      tendsto_finsetSum _ fun k _ => ((hn j k).1.add ((hn j k).2.const_mul 3)).mul_const _
    simp only [mul_zero, add_zero, zero_mul, Finset.sum_const_zero] at h2
    refine h2.congr fun n => Finset.sum_congr rfl fun k _ => ?_
    have e1 : (neckBlock (v n + (-1 : ℝ) • w) j k).1 =
        (neckBlock (v n) j k).1 - (neckBlock w j k).1 := by
      change (neckBlock (v n) j k).1 + (-1 : ℝ) • (neckBlock w j k).1 = _
      simp [sub_eq_add_neg]
    have e2 : (neckBlock (v n + (-1 : ℝ) • w) j k).2 =
        (neckBlock (v n) j k).2 - (neckBlock w j k).2 := by
      change (neckBlock (v n) j k).2 + (-1 : ℝ) • (neckBlock w j k).2 = _
      module
    rw [e1, e2]

end Sections

end GWMemoir
