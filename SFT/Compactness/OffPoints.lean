import SFT.Compactness.SphereRemoval
import SFT.Compactness.PointLimit
import SFT.Compactness.CylinderPoints

/-!
# The limit off the special points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.2.  Holomorphic maps `(a_n, u_n)` on glued surfaces `Y_n`, whose gradients are bounded on the holomorphic discs which avoid the special points, have a subsequence
which converges off the special points, after a shift of `a_n` on each component of the limit surface.  The statements and the proofs are ours.

* `GradLE`: the bound for the gradient at the centre of each holomorphic unit disc without special points.
* `exists_diag`: a diagonal sequence.  `SmoothConvAt.add_tendsto`: a change by constants.
* `exists_limit_near`: subsequences which converge near one point, on a neighbourhood which does not depend on the subsequence.
* **`GluedSeq.exists_limit_off`**: the limit.
* `GluedSeq.exists_floor`: functions which are locally constant on `Y_n`, with finitely many values, do not depend on `n` for a subsequence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

/-! ## 1. Subsequences and constants -/

/-- **A diagonal sequence**: properties `P_i` of subsequences, each of which can be reached by a further subsequence and depends on the tail only, hold for one subsequence together. -/
theorem exists_diag (P : ℕ → (ℕ → ℕ) → Prop) (hP : ∀ i φ χ (t : ℕ → ℕ), Tendsto t atTop atTop → (∀ᶠ n in atTop, χ n = φ (t n)) → P i φ → P i χ) (h : ∀ i φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, P i φ := by
  choose! ψ hψ hψP using h
  let Φ : ℕ → ℕ → ℕ := fun i => Nat.rec id (fun i φ => φ ∘ ψ i φ) i
  have hs : ∀ i, Φ (i + 1) = Φ i ∘ ψ i (Φ i) := fun i => rfl
  have hm : ∀ i, StrictMono (Φ i) := fun i => by
    induction i with
    | zero => exact strictMono_id
    | succ i ih => rw [hs]; exact ih.comp (hψ i _ ih)
  have hk : ∀ i k, ∃ θ : ℕ → ℕ, StrictMono θ ∧ Φ (i + k) = Φ i ∘ θ := fun i k => by
    induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      obtain ⟨θ, h1, h2⟩ := ih
      exact ⟨θ ∘ ψ (i + k) (Φ (i + k)), h1.comp (hψ _ _ (hm _)), by rw [← add_assoc, hs]; nth_rewrite 1 [h2]; rfl⟩
  refine ⟨fun n => Φ n n, strictMono_nat_of_lt_succ fun n => ?_, fun i => ?_⟩
  · change Φ n n < Φ (n + 1) (n + 1)
    rw [hs]; exact hm n ((Nat.lt_succ_self n).trans_le ((hψ n _ (hm n)).id_le (n + 1)))
  · choose θ h1 h2 using hk (i + 1)
    refine hP i (Φ (i + 1)) _ (fun n => θ (n - (i + 1)) n) (tendsto_atTop_mono (fun n => (h1 _).id_le n) tendsto_id) ?_ (hψP i _ (hm i))
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have := congrFun (h2 (n - (i + 1))) n
    rwa [Nat.add_sub_cancel' hn] at this

/-- A sequence with finitely many values has a constant subsequence. -/
theorem exists_subseq_const_of_mem {α : Type*} {s : Set α} (hs : s.Finite) (f : ℕ → α) (hf : ∀ n, f n ∈ s) : ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = x := by
  obtain ⟨x, -, hx⟩ : ∃ x ∈ s, ∃ᶠ n in atTop, f n = x := by
    by_contra hcon
    push Not at hcon
    have h1 := (eventually_all_finite hs).2 hcon
    obtain ⟨n, hn⟩ := h1.exists
    exact hn _ (hf n) rfl
  obtain ⟨φ, h1, h2⟩ := extraction_of_frequently_atTop hx
  exact ⟨x, φ, h1, h2⟩

/-- **A change by constants which converge.** -/
theorem _root_.GWMemoir.General.SmoothConvAt.add_tendsto {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {f : ℕ → S → ℝ} {g : S → ℝ} {x : S} (h : SmoothConvAt E2 ℝ atTop f g x) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    SmoothConvAt E2 ℝ atTop (fun n p => f n p + c n) (fun p => g p + c₀) x := by
  have hid : ContDiff ℝ ∞ (fun y : ℝ => y) := contDiff_id
  have h1 : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have hle : ∀ i : ℕ, ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun i => by exact_mod_cast le_top
  have e : ∀ (i : ℕ) (d y : ℝ), iteratedFDeriv ℝ i (fun y : ℝ => y + d • (1 : ℝ)) y = iteratedFDeriv ℝ i (fun y : ℝ => y) y + d • iteratedFDeriv ℝ i (fun _ : ℝ => (1 : ℝ)) y := fun i d y => by
    rw [← iteratedFDeriv_const_smul_apply (h1.contDiffAt.of_le (hle i))]
    exact iteratedFDeriv_add_apply (hid.contDiffAt.of_le (hle i)) ((contDiff_const (c := d • (1 : ℝ))).contDiffAt)
  have h2 : PointJetConv ⊤ (atTop : Filter ℕ) (fun n (y : ℝ) => y + c n • (1 : ℝ)) (fun y => y + c₀ • (1 : ℝ)) (g x) := by
    refine ⟨Eventually.of_forall fun p => (hid.add contDiff_const).contDiffAt, Eventually.of_forall fun _ => (hid.add contDiff_const).contDiffAt, fun i _ => ?_⟩
    have h3 : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → Tendsto (fun p : ℕ × ℝ => iteratedFDeriv ℝ i F p.2) (atTop ×ˢ 𝓝 (g x)) (𝓝 (iteratedFDeriv ℝ i F (g x))) := fun hF =>
      ((hF.continuous_iteratedFDeriv (hle i)).tendsto _).comp tendsto_snd
    have h4 := (h3 hid).add ((hc.comp tendsto_fst).smul (h3 h1))
    rw [e]
    exact h4.congr fun p => (e i (c p.1) p.2).symm
  have h3 := SmoothConvAt.comp (f := f) (g := g) (f₂ := fun n (y : ℝ) => y + c n • (1 : ℝ)) (g₂ := fun y => y + c₀ • (1 : ℝ)) (smoothConvAt_iff_pointJetConv.2 h2) h
  exact h3.congr (Eventually.of_forall fun p => by simp) (Eventually.of_forall fun p => by simp)

variable {M : ℕ} {Y : ℕ → NodalSurface M}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V}

/-! ## 2. The limit near one point -/

/-- **The bound for the gradient**: `|d(F ∘ φ⁻¹)(0)| ≤ C` for each holomorphic `φ⁻¹ : 𝔻 → X` which avoids the special points of `X`. -/
def GradLE (Φ : Q → V) (X : NodalSurface M) (a : X.S → ℝ) (u : X.S → Q) (C : ℝ) : Prop :=
  ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ X.special) → ‖fderiv ℝ (ambC Φ (fun z => a (φ.symm z)) fun z => u (φ.symm z)) 0‖ ≤ C

/-- The bound on a disc of radius `s`, at the points of the disc of radius `s / 2`. -/
theorem GradLE.on_disc {J : H.CompatibleJ} (hΦ : IsProperEmbedding E Φ) {X : NodalSurface M} {a : X.S → ℝ} {u : X.S → Q} {C : ℝ} (h : GradLE Φ X a u C) {Ψ : OpenPartialHomeomorph X.S ℂ} (hΨ : HolChart X.j Ψ) {s : ℝ} (hs : 0 < s) (hst : ball 0 s ⊆ Ψ.target)
    (hsp : ∀ z ∈ ball (0 : ℂ) s, Ψ.symm z ∉ X.special) (hcur : IsPlaneCurve J (ball 0 s) (fun z => a (Ψ.symm z)) fun z => u (Ψ.symm z)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (s / 2)) :
    ‖fderiv ℝ (ambC Φ (fun z => a (Ψ.symm z)) fun z => u (Ψ.symm z)) w‖ ≤ C / (s / 2) := by
  rw [mem_ball_zero_iff] at hw
  have hs2 : 0 < s / 2 := by positivity
  have h1 : MapsTo (fun z : ℂ => w + (s / 2) • z) (ball 0 1) (ball 0 s) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hs2.le]; nlinarith
  let e : ℂ ≃ₜ ℂ := ((Homeomorph.smulOfNeZero (s / 2) hs2.ne').trans (Homeomorph.addLeft w)).symm
  let φ := Ψ.trans e.toOpenPartialHomeomorph
  have hφ : HolChart X.j φ := HolChart.trans_plane hΨ (fun z _ => by
      change ContDiffAt ℂ ∞ (fun z => (s / 2)⁻¹ • (-w + z)) z
      fun_prop) fun z _ => by
      change ContDiffAt ℂ ∞ (fun z => w + (s / 2) • z) z
      fun_prop
  have hsy : ∀ z, φ.symm z = Ψ.symm (w + (s / 2) • z) := fun z => rfl
  have h2 := h φ hφ (fun z hz => by rw [OpenPartialHomeomorph.trans_target]; exact ⟨trivial, hst (h1 hz)⟩) fun z hz => by rw [hsy]; exact hsp _ (h1 hz)
  have h3 := hcur.fderiv_ambC_affine hΦ isOpen_ball (x := w) (t := s / 2) (c := 0) (h1 (mem_ball_self one_pos))
  simp only [sub_zero, smul_zero, add_zero] at h3
  simp only [hsy] at h2
  rw [h3, norm_smul, Real.norm_of_nonneg hs2.le] at h2
  rw [le_div_iff₀ hs2, mul_comm]; exact h2

variable [CompactSpace Q] {J : H.CompatibleJ} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q}

/-- **Limits near a point which is not special**: the neighbourhood does not depend on the subsequence; the constants `τ_n` do. -/
theorem exists_limit_near (hΦ : IsProperEmbedding E Φ) (D : GluedSeq Y) (hh : ∀ n, ∀ y ∉ (Y n).special, CylHol J.Jtilde (Y n).j (a n) (u n) y) {C : ℝ} (hC : ∀ n, GradLE Φ (Y n) (a n) (u n) C) {q : D.X.S} (hq : q ∉ D.X.special) :
    ∃ W : Set D.X.S, IsOpen W ∧ q ∈ W ∧ ∀ κ : ℕ → ℕ, StrictMono κ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (τ : ℕ → ℝ) (a' : D.X.S → ℝ) (u' : D.X.S → Q), ∀ y ∈ W,
      SmoothConvAt E2 ℝ atTop (fun n p => a (κ (ψ n)) (D.toY (κ (ψ n)) p) - τ n) a' y ∧ SmoothConvAt E2 E atTop (fun n p => u (κ (ψ n)) (D.toY (κ (ψ n)) p)) u' y ∧ CylHol J.Jtilde D.X.j a' u' y := by
  have hqn : q ∉ nodalPts D.X := fun h => hq (Or.inr h)
  obtain ⟨V₀, hVo, hqV, hV⟩ := D.presentation.exists_injOn hqn
  have hspo : IsOpen D.X.specialᶜ := (Compactness.finite_special D.X).isClosed.isOpen_compl
  obtain ⟨φ, s, f, hφ, hqs, h0, hφW, hs, hst, hf, hΨ⟩ := D.exists_charts hqn (W := V₀ ∩ D.X.specialᶜ) (inter_mem (hVo.mem_nhds hqV) (hspo.mem_nhds hq))
  let _ : ∀ n, MeasurableSpace (Y n).S := fun n => borel _
  have hns : ∀ n, V₀ ⊆ D.𝒟.dom (D.c n) → ∀ y ∈ V₀ ∩ D.X.specialᶜ, D.toY n y ∉ (Y n).special := fun n hn y hy => toY_notMem_special (P := D.presentation) (hn hy.1) hy.2
  let A : ℕ → ℂ → ℝ := fun n z => a n (D.toY n (f n (φ.symm z)))
  let U : ℕ → ℂ → Q := fun n z => u n (D.toY n (f n (φ.symm z)))
  have hs2 : 0 < s / 2 := by positivity
  have hsub : ball (0 : ℂ) (s / 2) ⊆ ball 0 s := ball_subset_ball (by linarith)
  have hcur : ∀ᶠ n in atTop, IsPlaneCurve J (ball 0 (s / 2)) (A n) (U n) ∧ ∀ w ∈ ball (0 : ℂ) (s / 2), ‖fderiv ℝ (ambC Φ (A n) (U n)) w‖ ≤ C / (s / 2) := by
    filter_upwards [hΨ, hV] with n ⟨Ψ, k1, k2, k3⟩ hVn
    have hsp : ∀ z ∈ ball (0 : ℂ) s, Ψ.symm z ∉ (Y n).special := fun z hz => by rw [(k3 z hz).2]; exact hns n hVn.1 _ (k3 z hz).1
    have k4 : IsPlaneCurve J (ball 0 s) (fun z => a n (Ψ.symm z)) fun z => u n (Ψ.symm z) := CylHol.isPlaneCurve k1 k2 fun z hz => hh n _ (hsp z hz)
    have e1 : EqOn (A n) (fun z => a n (Ψ.symm z)) (ball 0 s) := fun z hz => congrArg (a n) (k3 z hz).2.symm
    have e2 : EqOn (U n) (fun z => u n (Ψ.symm z)) (ball 0 s) := fun z hz => congrArg (u n) (k3 z hz).2.symm
    refine ⟨(k4.congr isOpen_ball e1 e2).mono hsub, fun w hw => ?_⟩
    have h1 : ambC Φ (A n) (U n) =ᶠ[𝓝 w] ambC Φ (fun z => a n (Ψ.symm z)) fun z => u n (Ψ.symm z) := by
      filter_upwards [isOpen_ball.mem_nhds (hsub hw)] with z hz
      rw [ambC, ambC, e1 hz, e2 hz]
    rw [h1.fderiv_eq]; exact (hC n).on_disc hΦ k1 hs k2 hsp k4 hw
  refine ⟨φ.source ∩ φ ⁻¹' ball 0 (s / 2), φ.isOpen_inter_preimage isOpen_ball, ⟨hqs, by rw [mem_preimage, h0]; exact mem_ball_self hs2⟩, fun κ hκ => ?_⟩
  have hb : ∀ z ∈ ball (0 : ℂ) (s / 2), ball z (s / 2 - ‖z‖) ⊆ ball 0 (s / 2) := fun z hz => ball_subset_ball' (by rw [dist_zero_right]; linarith)
  obtain ⟨ψ, hψ, a', u', -, -, hK⟩ := exists_planeCurve_limit J hΦ isOpen_ball (convex_ball (0 : ℂ) (s / 2)).isPreconnected (mem_ball_self hs2) (a := fun n => A (κ n)) (u := fun n => U (κ n)) fun z hz =>
    ⟨s / 2 - ‖z‖, C / (s / 2), sub_pos.2 (mem_ball_zero_iff.1 hz), hb z hz, (hκ.tendsto_atTop.eventually hcur).mono fun n hn => ⟨hn.1.mono (hb z hz), fun w hw => hn.2 w (hb z hz hw)⟩⟩
  have hκψ : Tendsto (fun n => κ (ψ n)) atTop atTop := hκ.tendsto_atTop.comp hψ.tendsto_atTop
  have hpt : ∀ z ∈ ball (0 : ℂ) (s / 2), Tendsto (fun n => ambC Φ (fun z => A (κ (ψ n)) z - A (κ (ψ n)) 0) (U (κ (ψ n))) z) atTop (𝓝 (ambC Φ a' u' z)) := fun z hz => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (ℝ × V) (fun _ => 0)).continuous.tendsto _).comp ((hK {z} (singleton_subset_iff.2 hz) isCompact_singleton 0).tendsto_at (mem_singleton z))
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  obtain ⟨a₁, u₁, hcur₁, -, hj⟩ := exists_limit_across J hs2 hΦ (a := fun n z => A (κ (ψ n)) z - A (κ (ψ n)) 0) (u := fun n => U (κ (ψ n))) (C := C / (s / 2)) (by
    filter_upwards [hκψ.eventually hcur] with n ⟨h1, h2⟩
    refine ⟨?_, fun w hw => ?_⟩
    · have h3 := h1.affine isOpen_ball (O' := ball 0 (s / 2)) (x := 0) (t := 1) (fun w hw => by simpa using hw) (A (κ (ψ n)) 0)
      exact h3.congr isOpen_ball (fun z _ => by simp) fun z _ => by simp
    · have e : (fun z => ambC Φ (fun z => A (κ (ψ n)) z - A (κ (ψ n)) 0) (U (κ (ψ n))) z) = fun z => ambC Φ (A (κ (ψ n))) (U (κ (ψ n))) z - (A (κ (ψ n)) 0, 0) := funext fun z => Prod.ext rfl (sub_zero _).symm
      change ‖fderiv ℝ (fun z => ambC Φ (fun z => A (κ (ψ n)) z - A (κ (ψ n)) 0) (U (κ (ψ n))) z) w‖ ≤ _
      rw [e, fderiv_sub_const]; exact h2 w hw) (a₀ := a') (u₀ := u') fun z hz _ =>
    ⟨(continuous_fst.tendsto _).comp (hpt z hz), hΦ.isClosedEmbedding.isEmbedding.tendsto_nhds_iff.2 ((continuous_snd.tendsto _).comp (hpt z hz))⟩
  refine ⟨ψ, hψ, fun n => A (κ (ψ n)) 0, fun q => a₁ (φ q), fun q => u₁ (φ q), fun y hy => ?_⟩
  refine smoothConv_of_coords J (D.k_lim.comp hκψ) hφ (f := fun n => f (κ (ψ n))) (fun q => (hf q).comp_index hκψ) (g := fun n p => a (κ (ψ n)) (D.toY (κ (ψ n)) p) - A (κ (ψ n)) 0) (w := fun n p => u (κ (ψ n)) (D.toY (κ (ψ n)) p)) hcur₁ hj hy.1 hy.2 ?_
  have hyW := hφW hy.1
  filter_upwards [(hκψ.eventually hV).prod_mk ((hVo.inter hspo).mem_nhds hyW)] with z ⟨h1, h2⟩
  exact (CylHol.toY D (h1.1 h2.1) (hh _ _ (hns _ h1.1 _ h2))).sub_const _

/-! ## 3. The limit off the special points -/

/-- On each component there is a point which is not special. -/
theorem exists_notMem_special (X : NodalSurface M) (x : X.S) : ∃ y ∈ connectedComponent x, y ∉ X.special := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have := neBot_punctured (X := X) x
  have h1 : ∀ᶠ y in 𝓝[≠] x, y ∉ X.special := by
    have h8 : IsClosed (X.special \ {x}) := ((Compactness.finite_special X).subset sdiff_subset).isClosed
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h8.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y a1 a2 a3 using a2 ⟨a3, a1⟩
  obtain ⟨y, h2, h3⟩ := (h1.and (nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds mem_connectedComponent))).exists
  exact ⟨y, h3, h2⟩

/-- **The limit off the special points**, [BEHWZ], 10.2.2. -/
theorem _root_.GWMemoir.General.GluedSeq.exists_limit_off (hΦ : IsProperEmbedding E Φ) (D : GluedSeq Y) (hh : ∀ n, ∀ y ∉ (Y n).special, CylHol J.Jtilde (Y n).j (a n) (u n) y) {C : ℝ} (hC : ∀ n, GradLE Φ (Y n) (a n) (u n) C) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q), (∀ n, IsLocallyConstant (σ n)) ∧ ∀ p ∉ D.X.special,
      SmoothConvAt E2 ℝ atTop (fun n q => a (κ n) (D.toY (κ n) q) - σ n q) a₀ p ∧ SmoothConvAt E2 E atTop (fun n q => u (κ n) (D.toY (κ n) q)) u₀ p ∧ CylHol J.Jtilde D.X.j a₀ u₀ p := by
  classical
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  have : SecondCountableTopology D.X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 D.X.S
  rcases (D.X.specialᶜ).eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · exact ⟨id, strictMono_id, fun _ _ => 0, fun _ => 0, fun p => u 0 (D.toY 0 p), fun _ => IsLocallyConstant.const 0, fun p hp => absurd (show p ∈ D.X.specialᶜ from hp) (by rw [hS]; exact notMem_empty p)⟩
  have : Nonempty Q := ⟨u 0 (D.toY 0 x₀)⟩
  choose! W hWo hWq hW using fun q (hq : q ∈ D.X.specialᶜ) => exists_limit_near hΦ D hh hC hq
  obtain ⟨t, htS, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := D.X.specialᶜ) (f := W) fun q hq => mem_nhdsWithin_of_mem_nhds ((hWo q hq).mem_nhds (hWq q hq))
  have htne : t.Nonempty := by
    obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 (ht hx₀); exact ⟨q, hq⟩
  obtain ⟨q, rfl⟩ := htc.exists_eq_range htne
  have hqS : ∀ i, q i ∈ D.X.specialᶜ := fun i => htS (mem_range_self i)
  -- one subsequence for all neighbourhoods
  obtain ⟨κ, hκ, hP⟩ := exists_diag (fun i κ => ∃ (τ : ℕ → ℝ) (a' : D.X.S → ℝ) (u' : D.X.S → Q), ∀ y ∈ W (q i),
      SmoothConvAt E2 ℝ atTop (fun n p => a (κ n) (D.toY (κ n) p) - τ n) a' y ∧ SmoothConvAt E2 E atTop (fun n p => u (κ n) (D.toY (κ n) p)) u' y ∧ CylHol J.Jtilde D.X.j a' u' y)
    (fun i φ χ t ht he ⟨τ, a', u', h⟩ => ⟨fun n => τ (t n), a', u', fun y hy => by
      obtain ⟨h1, h2, h3⟩ := h y hy
      refine ⟨(h1.comp_index ht).congr ?_ .rfl, (h2.comp_index ht).congr ?_ .rfl, h3⟩
      · filter_upwards [tendsto_fst.eventually he] with z hz; rw [hz]
      · filter_upwards [tendsto_fst.eventually he] with z hz; rw [hz]⟩)
    fun i φ hφ => hW (q i) (hqS i) φ hφ
  choose τ a' u' hP using hP
  have hcov : ∀ y ∉ D.X.special, ∃ i, y ∈ W (q i) := fun y hy => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.1 (ht (show y ∈ D.X.specialᶜ from hy)); exact ⟨i, hi⟩
  have hpt : ∀ y : D.X.S, Tendsto (fun n : ℕ => (n, y)) atTop (atTop ×ˢ 𝓝 y) := fun y => tendsto_id.prodMk tendsto_const_nhds
  -- the shifts
  choose b hb hbs using fun x => exists_notMem_special D.X x
  let B : D.X.S → D.X.S := fun y => b (ConnectedComponents.mk y).out
  have hBc : ∀ {y y'}, y' ∈ connectedComponent y → B y' = B y := fun {y y'} h => congrArg (fun c : ConnectedComponents D.X.S => b c.out) (ConnectedComponents.coe_eq_coe'.2 h)
  have hBy : ∀ y, y ∈ connectedComponent (B y) := fun y => by
    have h1 : B y ∈ connectedComponent (ConnectedComponents.mk y).out := hb _
    have h2 : connectedComponent (ConnectedComponents.mk y).out = connectedComponent y := ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
    rw [h2] at h1
    rw [← connectedComponent_eq h1]; exact mem_connectedComponent
  let σ : ℕ → D.X.S → ℝ := fun n y => a (κ n) (D.toY (κ n) (B y))
  have hσ : ∀ n, IsLocallyConstant (σ n) := fun n => (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with y' hy'
    exact congrArg (fun x => a (κ n) (D.toY (κ n) x)) (hBc hy')
  -- the convergence at each point
  have hdiff : ∀ i, ∀ y ∈ W (q i), ∀ y' ∈ W (q i), ∀ x, (∃ l, Tendsto (fun n => a (κ n) (D.toY (κ n) y) - a (κ n) (D.toY (κ n) x)) atTop (𝓝 l)) → ∃ l, Tendsto (fun n => a (κ n) (D.toY (κ n) y') - a (κ n) (D.toY (κ n) x)) atTop (𝓝 l) := fun i y hy y' hy' x ⟨l, hl⟩ => by
    have h1 := (hP i y hy).1.tendsto.comp (hpt y)
    have h2 := (hP i y' hy').1.tendsto.comp (hpt y')
    refine ⟨_, ((h2.sub h1).add hl).congr fun n => ?_⟩
    simp only [Function.comp_apply]; ring
  have hgood : ∀ y ∉ D.X.special, ∃ l, Tendsto (fun n => a (κ n) (D.toY (κ n) y) - σ n y) atTop (𝓝 l) := fun y hy => by
    set x := B y with hx
    have hxs : x ∉ D.X.special := hbs _
    let good : D.X.S → Prop := fun y => ∃ l, Tendsto (fun n => a (κ n) (D.toY (κ n) y) - a (κ n) (D.toY (κ n) x)) atTop (𝓝 l)
    by_contra hcon
    have hpre := isPreconnected_component_sdiff (X := D.X) x (Compactness.finite_special D.X)
    obtain ⟨z, -, hz1, hz2⟩ := hpre (⋃ i ∈ {i | ∃ y ∈ W (q i), good y}, W (q i)) (⋃ i ∈ {i | ¬ ∃ y ∈ W (q i), good y}, W (q i)) (isOpen_biUnion fun i _ => hWo _ (hqS i)) (isOpen_biUnion fun i _ => hWo _ (hqS i))
      (fun z hz => by
        obtain ⟨i, hi⟩ := hcov z hz.2
        by_cases h1 : ∃ y ∈ W (q i), good y
        · exact Or.inl (mem_iUnion₂.2 ⟨i, h1, hi⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨i, h1, hi⟩))
      (by
        obtain ⟨i, hi⟩ := hcov x hxs
        exact ⟨x, ⟨mem_connectedComponent, hxs⟩, mem_iUnion₂.2 ⟨i, ⟨x, hi, 0, by simp⟩, hi⟩⟩)
      (by
        obtain ⟨i, hi⟩ := hcov y hy
        exact ⟨y, ⟨hBy y, hy⟩, mem_iUnion₂.2 ⟨i, fun ⟨y', hy', h1⟩ => hcon (hdiff i y' hy' y hi x h1), hi⟩⟩)
    obtain ⟨i, ⟨y₁, h1, h2⟩, h3⟩ := mem_iUnion₂.1 hz1
    obtain ⟨j, h4, h5⟩ := mem_iUnion₂.1 hz2
    exact h4 ⟨z, h5, hdiff i y₁ h1 z h3 x h2⟩
  choose! a₀ ha₀ using hgood
  have hu : ∀ y ∉ D.X.special, ∃ l, Tendsto (fun n => u (κ n) (D.toY (κ n) y)) atTop (𝓝 l) := fun y hy => by
    obtain ⟨i, hi⟩ := hcov y hy; exact ⟨_, (hP i y hi).2.1.tendsto.comp (hpt y)⟩
  choose! u₀ hu₀ using hu
  refine ⟨κ, hκ, σ, a₀, u₀, hσ, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := hcov p hp
  obtain ⟨c1, c2, c3⟩ := hP i p hi
  have hspo : IsOpen D.X.specialᶜ := (Compactness.finite_special D.X).isClosed.isOpen_compl
  have hNp : ∀ᶠ y in 𝓝 p, (y ∈ W (q i) ∧ y ∉ D.X.special) ∧ y ∈ connectedComponent p :=
    inter_mem (inter_mem ((hWo _ (hqS i)).mem_nhds hi) (hspo.mem_nhds hp)) (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  have hσp : ∀ n, ∀ y ∈ connectedComponent p, σ n y = σ n p := fun n y hy => congrArg (fun x => a (κ n) (D.toY (κ n) x)) (hBc hy)
  have hc : Tendsto (fun n => τ i n - σ n p) atTop (𝓝 (a₀ p - a' i p)) := by
    refine ((ha₀ p hp).sub (c1.tendsto.comp (hpt p))).congr fun n => ?_
    simp only [Function.comp_apply]; ring
  have ea : ∀ᶠ y in 𝓝 p, a₀ y = a' i y + (a₀ p - a' i p) := hNp.mono fun y ⟨⟨h1, h2⟩, h3⟩ => by
    refine tendsto_nhds_unique (ha₀ y h2) ((((hP i y h1).1.tendsto.comp (hpt y)).add hc).congr fun n => ?_)
    simp only [Function.comp_apply]; rw [hσp n y h3]; ring
  have eu : ∀ᶠ y in 𝓝 p, u₀ y = u' i y := hNp.mono fun y ⟨⟨h1, h2⟩, _⟩ => tendsto_nhds_unique (hu₀ y h2) ((hP i y h1).2.1.tendsto.comp (hpt y))
  refine ⟨(c1.add_tendsto hc).congr ?_ ea, c2.congr (Eventually.of_forall fun _ => rfl) eu, ?_⟩
  · filter_upwards [tendsto_snd.eventually hNp] with z hz
    rw [hσp _ _ hz.2]; ring
  · exact (c3.sub_const (-(a₀ p - a' i p))).congr (ea.mono fun y hy => hy.trans (sub_neg_eq_add _ _).symm) eu

/-! ## 4. The floors -/

/-- **Locally constant functions on `Y_n` with values in one finite set**: for a subsequence they do not depend on the index, off the nodal points. -/
theorem _root_.GWMemoir.General.GluedSeq.exists_floor (D : GluedSeq Y) {F : ∀ n, (Y n).S → ℕ} (hF : ∀ n, IsLocallyConstant (F n)) {N : ℕ} (hN : ∀ n y, F n y ≤ N) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ fl : D.X.S → ℕ, IsLocallyConstant fl ∧ ∀ p ∉ nodalPts D.X, ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, F (κ z.1) (D.toY (κ z.1) z.2) = fl z.2 := by
  classical
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  choose b hb hbs using fun x => exists_notMem_special D.X x
  let B : D.X.S → D.X.S := fun y => b (ConnectedComponents.mk y).out
  have hBy : ∀ y, y ∈ connectedComponent (B y) := fun y => by
    have h1 : B y ∈ connectedComponent (ConnectedComponents.mk y).out := hb _
    have h2 : connectedComponent (ConnectedComponents.mk y).out = connectedComponent y := ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
    rw [h2] at h1
    rw [← connectedComponent_eq h1]; exact mem_connectedComponent
  have hfin : Finite (ConnectedComponents D.X.S) := finite_components (S := (NodedSurface.ofNodal D.X).S)
  obtain ⟨v, κ, hκ, hv⟩ := exists_subseq_const_of_mem (s := {v : ConnectedComponents D.X.S → ℕ | ∀ c, v c ∈ Iic N}) (Set.Finite.pi' fun _ : ConnectedComponents D.X.S => finite_Iic N) (fun n c => F n (D.toY n (b c.out))) fun n c => hN n _
  -- near a point the functions are constant
  have hloc : ∀ p ∉ nodalPts D.X, ∃ O : Set D.X.S, IsOpen O ∧ p ∈ O ∧ ∀ᶠ n in atTop, ∀ y ∈ O, F n (D.toY n y) = F n (D.toY n p) := fun p hp => by
    obtain ⟨V₀, hVo, hpV, hV⟩ := D.presentation.exists_injOn hp
    refine ⟨connectedComponentIn V₀ p, hVo.connectedComponentIn, mem_connectedComponentIn hpV, hV.mono fun n hn y hy => ?_⟩
    have hc : ContinuousOn (D.toY n) V₀ := fun y hy => ((D.iso n).φ.continuous.continuousAt.comp (GluingRel.contMDiffAt_proj (G := D.𝒟.plumb (D.c n)) (hn.1 hy)).continuousAt).continuousWithinAt
    exact (hF n).apply_eq_of_isPreconnected (isPreconnected_connectedComponentIn.image _ (hc.mono (connectedComponentIn_subset _ _))) ⟨y, hy, rfl⟩ ⟨p, mem_connectedComponentIn hpV, rfl⟩
  have hvB : ∀ n y, F (κ n) (D.toY (κ n) (B y)) = v (ConnectedComponents.mk y) := fun n y => congrFun (hv n) _
  have hgood : ∀ y ∉ nodalPts D.X, ∀ᶠ n in atTop, F (κ n) (D.toY (κ n) y) = v (ConnectedComponents.mk y) := fun y hy => by
    set x := B y with hx
    have hxs : x ∉ nodalPts D.X := fun h => hbs _ (Or.inr h)
    choose! O hOo hOp hO using hloc
    have hO' : ∀ p ∉ nodalPts D.X, ∀ z ∈ O p, ∀ z' ∈ O p, (∀ᶠ n in atTop, F (κ n) (D.toY (κ n) z) = v (ConnectedComponents.mk y)) → ∀ᶠ n in atTop, F (κ n) (D.toY (κ n) z') = v (ConnectedComponents.mk y) := fun p hp z hz z' hz' h => by
      filter_upwards [h, hκ.tendsto_atTop.eventually (hO p hp)] with n h1 h2
      rw [h2 z' hz', ← h2 z hz, h1]
    let good : D.X.S → Prop := fun z => ∀ᶠ n in atTop, F (κ n) (D.toY (κ n) z) = v (ConnectedComponents.mk y)
    by_contra hcon
    have hpre := isPreconnected_component_sdiff (X := D.X) x (finite_nodalPts D.X)
    obtain ⟨z, hz0, hz1, hz2⟩ := hpre (⋃ p ∈ {p | p ∉ nodalPts D.X ∧ good p}, O p) (⋃ p ∈ {p | p ∉ nodalPts D.X ∧ ¬ good p}, O p) (isOpen_biUnion fun p hp => hOo p hp.1) (isOpen_biUnion fun p hp => hOo p hp.1)
      (fun z hz => by
        by_cases h1 : good z
        · exact Or.inl (mem_iUnion₂.2 ⟨z, ⟨hz.2, h1⟩, hOp z hz.2⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨z, ⟨hz.2, h1⟩, hOp z hz.2⟩))
      ⟨x, ⟨mem_connectedComponent, hxs⟩, mem_iUnion₂.2 ⟨x, ⟨hxs, Eventually.of_forall fun n => hvB n y⟩, hOp x hxs⟩⟩
      ⟨y, ⟨hBy y, hy⟩, mem_iUnion₂.2 ⟨y, ⟨hy, hcon⟩, hOp y hy⟩⟩
    obtain ⟨p, ⟨h1, h2⟩, h3⟩ := mem_iUnion₂.1 hz1
    obtain ⟨p', ⟨h4, h5⟩, h6⟩ := mem_iUnion₂.1 hz2
    exact h5 (hO' p' h4 z h6 p' (hOp p' h4) (hO' p h1 p (hOp p h1) z h3 h2))
  refine ⟨κ, hκ, fun y => v (ConnectedComponents.mk y), (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, fun p hp => ?_⟩
  · filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with y' hy'
    exact congrArg v (ConnectedComponents.coe_eq_coe'.2 hy')
  · obtain ⟨O, hOo, hpO, hO⟩ := hloc p hp
    filter_upwards [((hκ.tendsto_atTop.eventually hO).and (hgood p hp)).prod_mk (inter_mem (hOo.mem_nhds hpO) (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := p))))] with z ⟨⟨h1, h2⟩, h3, h4⟩
    rw [h1 z.2 h3, h2]; exact congrArg v (ConnectedComponents.coe_eq_coe'.2 h4).symm

end SFT.Compactness
