import GWMemoir.General.CoreParametrixSmall
import GWMemoir.General.CoreParametrixOperator
import GWMemoir.General.OrientationLinearized
import GWMemoir.General.RegularityExponential

/-!
# The complex structures of the spaces of sections near a map on a surface without nodes

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11 (complex linear parts of the linearized operators), §4.2.

At a section `k` along `u` the derivative of the Cauchy–Riemann section is `M_k ∘ D`, where
`M_k = Γ(exp_u k, u)⁻¹ ∘ T exp_u(k)` acts on the values and `D` is of Cauchy–Riemann type for the complex structure
`M_k⁻¹ J(u) M_k` of `u^*TQ`.  Since `Γ` is complex linear, this is the structure `J(exp_u k)`, carried to `T_uQ` by
the derivative of `exp`.

* **`IsCentre.exists_multFamily`**: multiplication by matrices which depend smoothly on `(y, k(y))` is continuous in
  `k` for the operator norm of every level, for a surface without nodes;
* `gaugeJ`, **`IsCentre.exists_gaugeFamily`**: the operators `η ↦ M_k⁻¹ J M_k η` depend continuously on `k`;
* **`isUnit_dex_of_lt`**: the derivative of `exp_q` is invertible within the radius of the exponential map;
* **`formClass_crDer_add_conj`**: at a smooth section `k` the derivative `D_k` of the Cauchy–Riemann section is complex
  linear up to an operator which raises the level: `D_k η + J D_k (M_k⁻¹ J M_k η)`.  Here nodes are allowed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. Multiplication operators -/

namespace IsCentre

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (n : ℕ)

/-- **Sections with given readings** `χ g`, as a bounded operator from `H^{3+n,δ_n}`, for a surface without
nodes. -/
theorem exists_placeSecL [hN : IsEmpty X.nodes] {a : Patch E u} {χ : X.S → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ a.κ.source) {x : X.S} (hx : x ∈ a.κ.source) :
    ∃ T : (Fin (finrank ℝ E) → H (3 + n) (h.nonneg n)) →L[ℝ] h.sections n,
      ∀ t, h.secL n (T t) =
        a.extSec χ 0 fun p => valAt (by omega : 2 ≤ 3 + n) (h.nonneg n) p t := by
  have hk : 2 ≤ 3 + n := by omega
  have hnn : ∀ y, y ∉ nodalPts X := by rintro y ⟨e, he, -⟩; exact hN.false ⟨e, he⟩
  let Φ : (Fin (finrank ℝ E) → H (3 + n) (h.nonneg n)) →ₗ[ℝ] Section E X :=
    { toFun := fun t => a.extSec χ 0 fun p => valAt hk (h.nonneg n) p t
      map_add' := fun t t' => by
        rw [← a.extSec_add, add_zero]; exact congrArg _ (funext fun p => map_add _ t t')
      map_smul' := fun c t => by
        rw [RingHom.id_apply, ← a.extSec_smul, smul_zero]; exact congrArg _ (funext fun p => map_smul _ c t) }
  have hΦ : ∀ t y, (Φ t y : E) = (a.extSec χ 0 (fun p => valAt hk (h.nonneg n) p t) y : E) := fun _ _ => rfl
  have hΦc : ∀ y, Continuous fun t => (Φ t y : E) := fun y => by
    simp only [hΦ]
    by_cases hy : y ∈ a.κ.source
    · simp only [Patch.extSec, Patch.secOf, if_pos hy, Patch.push_of_mem hy (hnn y)]
      exact (rdInv _ _).continuous.comp
        ((continuous_const.add (valAt hk (h.nonneg n) _).continuous).const_smul _)
    · simp only [Patch.extSec, Patch.secOf, if_neg hy]; exact continuous_const
  obtain ⟨T, hT⟩ := exists_clm_of_eval (h.secL_injective n) (h.continuous_secL n) Φ hΦc fun t =>
    h.exists_secL_eq n (fun x y hxy => (hN.false ⟨_, hxy⟩).elim)
      (Patch.secClass_extSec hχ hχs hx (halfClass_valAt hk (h.nonneg n) t) (h.nonneg n) (h.lt n) 0)
  exact ⟨T, hT⟩

variable {P : Type*} [TopologicalSpace P] {p₀ : P} {k : P → h.sections n}

/-- **Multiplication by matrices which depend on a section**, on one patch. -/
theorem exists_localMult [hN : IsEmpty X.nodes] (hk : ContinuousAt k p₀) {a : Patch E u} {χ : X.S → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ a.κ.source) {x₀ : X.S} (hx₀ : x₀ ∈ a.κ.source)
    {G : X.S → E → E →L[ℝ] E} {Ω : Set (ℂ × E)} (hΩ : IsOpen Ω) {Λ : ℂ × E → E →L[ℝ] E}
    (hΛ : ContDiffOn ℝ ∞ Λ Ω) (hread : ∀ y ∈ a.κ.source, ∀ w, (a.κ y, rd a.ψ (u y) w) ∈ Ω → ∀ b,
      rd a.ψ (u y) (G y w b) = Λ (a.κ y, rd a.ψ (u y) w) (rd a.ψ (u y) b))
    (h0 : ∀ y ∈ tsupport χ, (a.κ y, secRead u a.ψ (h.secL n (k p₀)) y) ∈ Ω) :
    ∃ B : P → (h.sections n →L[ℝ] h.sections n), ContinuousAt B p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ x y, (h.secL n (B p x) y : E) =
        χ y • G y (h.secL n (k p) y) (h.secL n x y) := by
  have h3 : 2 ≤ 3 + n := by omega
  have hnn : ∀ y, y ∉ nodalPts X := by rintro y ⟨e, he, -⟩; exact hN.false ⟨e, he⟩
  have hu := h.smooth
  set K : Set X.S := tsupport χ with hKdef
  have hKc : IsClosed K := isClosed_tsupport χ
  obtain ⟨θ, hθ, hθ1, hθs⟩ := exists_cut (X := X) hKc a.κ.open_source hχs
  obtain ⟨R, hR⟩ := h.exists_readL (a := a) n hθ hθs fun y hy => (hnn y hy).elim
  have hz := cylClass_coord (a := a) hθ hθs (k := 3 + n) (h.nonneg n) (h.lt n)
  have hdiff : ∀ (x : h.sections n) (y : X.S), y ∈ a.κ.source →
      a.DiffAt (secRead u a.ψ (h.secL n x)) y := fun x y hy =>
    CROperator.diffAt_secRead hu (h.nonneg n) (h.lt n)
      ((h.secClass_secL n x).mono (Nat.le_add_right 3 n) (h.nonneg n) le_rfl) hy (hnn y)
  set q : P → X.S → ℂ × E := fun p y => (a.κ y, secRead u a.ψ (h.secL n (k p)) y) with hq
  have hqc : ContinuousOn (q p₀) K := fun y hy => by
    have h1 : ContinuousAt a.κ y := a.κ.continuousAt (hχs hy)
    have h4 : ContinuousAt (secRead u a.ψ (h.secL n (k p₀))) y := by
      have h5 := (hdiff (k p₀) y (hχs hy)).continuousAt
      have h6 : ContinuousAt (fun z => secRead u a.ψ (h.secL n (k p₀)) (a.κ.symm (a.κ z))) y :=
        ContinuousAt.comp (g := fun z => secRead u a.ψ (h.secL n (k p₀)) (a.κ.symm z)) h5 h1
      refine h6.congr ?_
      filter_upwards [a.κ.open_source.mem_nhds (hχs hy)] with z hz
      rw [a.κ.left_inv hz]
    exact (h1.prodMk h4).continuousWithinAt
  have hK₀ : IsCompact (q p₀ '' K) := hKc.isCompact.image_of_continuousOn hqc
  obtain ⟨Φ, hΦ, N, hN', hK₀N, hND, hEq⟩ := exists_smooth_eqOn_nhds_vec hΩ hK₀
    (by rintro _ ⟨y, hy, rfl⟩; exact h0 y hy) hΛ
  obtain ⟨Pl, hPl⟩ := h.exists_placeSecL n hχ hχs hx₀
  -- the superposition operators
  obtain ⟨M, hM, hMv⟩ := exists_superposition (k := 3 + n) (j := 3 + n) (by omega) h3 le_rfl (h.nonneg n) hΦ
  obtain ⟨t₀, ht₀⟩ := (hz.clm (ContinuousLinearMap.inl ℝ ℂ E)).exists_tuple h3 (h.nonneg n)
  obtain ⟨O, hO⟩ := exists_clm_post h3 (h.nonneg n) (ContinuousLinearMap.inr ℝ ℂ E)
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, q p y ∈ N := by
    obtain ⟨ε, hε, hεN⟩ := hK₀.exists_thickening_subset_open hN' hK₀N
    obtain ⟨C, hC0, hC⟩ := exists_valAt_le (V := E) h3 (h.nonneg n)
    have h1 : Tendsto (fun p => C * ‖R (k p - k p₀)‖) (𝓝 p₀) (𝓝 0) := by
      have h5 : Tendsto (fun p => C * ‖R (k p - k p₀)‖) (𝓝 p₀) (𝓝 (C * ‖R (k p₀ - k p₀)‖)) :=
        ((R.continuous.continuousAt.comp (hk.sub continuousAt_const)).norm).const_mul C
      rwa [sub_self, map_zero, norm_zero, mul_zero] at h5
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with p hp y hy
    refine hεN (Metric.mem_thickening_iff.2 ⟨q p₀ y, mem_image_of_mem _ hy, ?_⟩)
    have h6 : ‖secRead u a.ψ (h.secL n (k p)) y - secRead u a.ψ (h.secL n (k p₀)) y‖ ≤
        C * ‖R (k p - k p₀)‖ := by
      have h7 := hC (R (k p - k p₀)) (a.coord y)
      have hm := Patch.coord_mem (hχs hy) (hnn y)
      rw [map_sub, map_sub, hR, hR, Patch.pull_of_mem hm, Patch.pull_of_mem hm,
        Patch.pt_coord (hχs hy) (hnn y), (hθ1 y hy).self_of_nhds, one_smul, one_smul] at h7
      rwa [map_sub]
    rw [dist_eq_norm]
    have h8 : q p y - q p₀ y = (0,
        secRead u a.ψ (h.secL n (k p)) y - secRead u a.ψ (h.secL n (k p₀)) y) :=
      Prod.ext (sub_self _) rfl
    rw [h8, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact h6.trans_lt hp
  refine ⟨fun p => Pl.comp ((M (0, t₀ + O (R (k p)))).comp R), ?_, ?_⟩
  · have h1 : ContinuousAt (fun p => M (0, t₀ + O (R (k p)))) p₀ := ContinuousAt.comp (g := M)
      hM.continuousAt (continuousAt_const.prodMk (continuousAt_const.add
        ((O.continuous.comp R.continuous).continuousAt.comp hk)))
    exact continuousAt_const.clm_comp (h1.clm_comp continuousAt_const)
  filter_upwards [hnear] with p hpN x y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPl]
  by_cases hyχ : y ∈ tsupport χ
  swap
  · rw [image_eq_zero_of_notMem_tsupport hyχ, zero_smul, Patch.extSec, Patch.secOf]
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport hyχ, zero_smul, map_zero]
    · rfl
  have hy : y ∈ a.κ.source := hχs hyχ
  have hm := Patch.coord_mem hy (hnn y)
  have e1 : a.push (fun c => valAt (E := E) h3 (h.nonneg n) c (M (0, t₀ + O (R (k p))) (R x))) y =
      rd a.ψ (u y) (G y (h.secL n (k p) y) (h.secL n x y)) := by
    rw [Patch.push_of_mem hy (hnn y), hMv, map_add, ht₀, hO, hR, hR, Patch.pull_of_mem hm,
      Patch.pull_of_mem hm, Patch.pull_of_mem hm, Patch.pt_coord hy (hnn y), (hθ1 y hyχ).self_of_nhds,
      one_smul, one_smul, one_smul]
    have e2 : (0 : ℂ × E) + (ContinuousLinearMap.inl ℝ ℂ E (a.κ y) +
        ContinuousLinearMap.inr ℝ ℂ E (secRead u a.ψ (h.secL n (k p)) y)) = q p y := by
      refine Prod.ext ?_ ?_
      · change (0 : ℂ) + (a.κ y + 0) = a.κ y; rw [zero_add, add_zero]
      · change (0 : E) + (0 + _) = _; rw [zero_add, zero_add]; rfl
    rw [e2, hEq (hpN y hyχ)]
    exact (hread y hy _ (hND (hpN y hyχ)) _).symm
  rw [Patch.extSec, Patch.secOf, if_pos hy, e1, zero_add]
  rw [map_smul, rdInv_rd a.mem (a.image y hy)]

/-- **Multiplication by matrices which depend on a section** is continuous in the operator norm. -/
theorem exists_multFamily [IsEmpty X.nodes] (hk : ContinuousAt k p₀) {G : X.S → E → E →L[ℝ] E}
    (Ω : Patch E u → Set (ℂ × E)) (hΩ : ∀ a, IsOpen (Ω a)) (Λ : Patch E u → ℂ × E → E →L[ℝ] E)
    (hΛ : ∀ a, ContDiffOn ℝ ∞ (Λ a) (Ω a))
    (hread : ∀ a : Patch E u, ∀ y ∈ a.κ.source, ∀ w, (a.κ y, rd a.ψ (u y) w) ∈ Ω a → ∀ b,
      rd a.ψ (u y) (G y w b) = Λ a (a.κ y, rd a.ψ (u y) w) (rd a.ψ (u y) b))
    (h0 : ∀ a : Patch E u, ∀ y ∈ a.κ.source, (a.κ y, secRead u a.ψ (h.secL n (k p₀)) y) ∈ Ω a) :
    ∃ B : P → (h.sections n →L[ℝ] h.sections n), ContinuousAt B p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ x y, (h.secL n (B p x) y : E) = G y (h.secL n (k p) y) (h.secL n x y) := by
  classical
  choose a ha using fun y : X.S =>
    (exists_patch (E := E) h.smooth.continuous y univ_mem).imp fun _ hb => hb.1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (a y).κ.source)
    (fun y => (a y).κ.open_source) (fun y _ => mem_iUnion.2 ⟨y, ha y⟩)
  have ht' : (univ : Set X.S) ⊆ ⋃ i : t, (a i.1).κ.source := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hyz⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) isClosed_univ
    (fun i : t => (a i.1).κ.source) (fun i => (a i.1).κ.open_source) ht'
  choose B hB hBv using fun i : t => h.exists_localMult n hk (a := a i.1)
    (χ i).contMDiff (hχ i) (ha i.1) (hΩ _) (hΛ _) (hread _) fun y hy => h0 _ y (hχ i hy)
  refine ⟨fun p => ∑ i, B i p, tendsto_finsetSum _ fun i _ => hB i, ?_⟩
  filter_upwards [eventually_all.2 hBv] with p hp x y
  have h1 : ∑ i, χ i y = 1 := by
    have := χ.sum_eq_one (mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at this
  rw [sum_apply, map_sum]
  refine (Finset.sum_apply _ _ _).trans ?_
  refine (Finset.sum_congr rfl fun i _ => hp i x y).trans ?_
  rw [← Finset.sum_smul, h1, one_smul]

end IsCentre

/-! ## 2. The complex structures `M⁻¹ J M` -/

section Gauge

private lemma gInv_apply {M : E →L[ℝ] E} (h : IsUnit M) (v : E) : Ring.inverse M (M v) = v :=
  congrArg (fun T : E →L[ℝ] E => T v) (Ring.inverse_mul_cancel _ h)

private lemma gApply_inv {M : E →L[ℝ] E} (h : IsUnit M) (v : E) : M (Ring.inverse M v) = v :=
  congrArg (fun T : E →L[ℝ] E => T v) (Ring.mul_inverse_cancel _ h)

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

/-- **The complex structure `M⁻¹ J M` of `T_qQ`**, `M = Γ(exp_q w, q)⁻¹ ∘ T exp_q(w)`. -/
def gaugeJ (q : Q) (w : E) : E →L[ℝ] E :=
  (Ring.inverse ((Ring.inverse (L.transport J q w)).comp (L.dex q w))).comp
    ((J.J q).comp ((Ring.inverse (L.transport J q w)).comp (L.dex q w)))

variable (u) in
lemma gaugeJ_eq (k : Section E X) (y : X.S) : gaugeJ J L (u y) (k y) =
    (Ring.inverse (gaugeMat u J L k y)).comp ((J.J (u y)).comp (gaugeMat u J L k y)) := rfl

variable (a : Patch E u)

/-- The reading of `M` on a patch. -/
def gaugeRead (t : ℂ × E) : E →L[ℝ] E :=
  (2 : ℝ) • (crFst J L a.ψ (mapAt u a.κ a.ψ t.1, t.2)).comp (ContinuousLinearMap.inr ℝ E E)

/-- The set where `Γ` is invertible, on a patch. -/
def gaugeDom₀ : Set (ℂ × E) := (a.κ.target ×ˢ univ) ∩ (fun t => (mapAt u a.κ a.ψ t.1, t.2)) ⁻¹' crDom J L a.ψ

/-- The set where `Γ` and `M` are invertible, on a patch. -/
def gaugeDom : Set (ℂ × E) := gaugeDom₀ J L a ∩ gaugeRead J L a ⁻¹' {T | IsUnit T}

variable {J L a} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hu

lemma contDiffOn_mapPair : ContDiffOn ℝ ∞ (fun t : ℂ × E => ((mapAt u a.κ a.ψ t.1, t.2) : E × E))
    (a.κ.target ×ˢ univ) := fun t ht =>
  (((contDiffAt_mapAt hu a.hol a.mem a.image ht.1).comp t contDiffAt_fst).prodMk contDiffAt_snd).contDiffWithinAt

lemma isOpen_gaugeDom₀ : IsOpen (gaugeDom₀ J L a) :=
  (contDiffOn_mapPair hu).continuousOn.isOpen_inter_preimage (a.κ.open_target.prod isOpen_univ) (isOpen_crDom a.mem)

lemma contDiffOn_gaugeRead : ContDiffOn ℝ ∞ (gaugeRead J L a) (gaugeDom₀ J L a) := by
  have h1 : ContDiff ℝ ∞ fun T : E × E →L[ℝ] E => (2 : ℝ) • T.comp (ContinuousLinearMap.inr ℝ E E) :=
    (contDiff_id.clm_comp contDiff_const).const_smul _
  exact h1.comp_contDiffOn ((contDiffOn_crFst a.mem).comp ((contDiffOn_mapPair hu).mono inter_subset_left)
    fun t ht => ht.2)

lemma isOpen_gaugeDom : IsOpen (gaugeDom J L a) :=
  (contDiffOn_gaugeRead hu).continuousOn.isOpen_inter_preimage (isOpen_gaugeDom₀ hu) Units.isOpen

variable (J L a) in
omit hu in
/-- The reading of `M⁻¹ J M` on a patch. -/
def gaugeJRead (t : ℂ × E) : E →L[ℝ] E := (Ring.inverse (gaugeRead J L a t)).comp
  ((readJ J a.ψ (mapAt u a.κ a.ψ t.1)).comp (gaugeRead J L a t))

lemma contDiffOn_gaugeJRead : ContDiffOn ℝ ∞ (gaugeJRead J L a) (gaugeDom J L a) := fun t ht => by
  have h1 := ((contDiffOn_gaugeRead hu).contDiffAt ((isOpen_gaugeDom₀ hu).mem_nhds ht.1))
  obtain ⟨w, hw⟩ := ht.2
  have h2 : ContDiffAt ℝ ∞ Ring.inverse (gaugeRead J L a t) := by
    rw [← hw]; exact contDiffAt_ringInverse ℝ w
  have h3 : ContDiffAt ℝ ∞ (fun t : ℂ × E => readJ J a.ψ (mapAt u a.κ a.ψ t.1)) t :=
    ContDiffAt.comp (g := readJ J a.ψ) t (contDiffAt_readJ J a.mem ht.1.2.1)
      ((contDiffAt_mapAt hu a.hol a.mem a.image ht.1.1.1).comp t contDiffAt_fst)
  exact ((h2.comp t h1).clm_comp (h3.clm_comp h1)).contDiffWithinAt

omit hu in
lemma gaugeRead_apply {y : X.S} (hy : y ∈ a.κ.source) {w : E} (hO : (⟨u y, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (b : E) : gaugeRead J L a (a.κ y, rd a.ψ (u y) w) (rd a.ψ (u y) b) =
      rd a.ψ (u y) ((Ring.inverse (L.transport J (u y) w)).comp (L.dex (u y) w) b) := by
  have h1 := crFst_inr (J := J) (L := L) (u := u) a.mem (a.image y hy) (k := fun _ => w) hO b
  have h2 : mapAt u a.κ a.ψ (a.κ y) = a.ψ (u y) := by rw [mapAt, a.κ.left_inv hy]
  change (2 : ℝ) • crFst J L a.ψ (mapAt u a.κ a.ψ (a.κ y), rd a.ψ (u y) w) (0, rd a.ψ (u y) b) = _
  rw [h2]
  refine (congrArg ((2 : ℝ) • ·) h1).trans ?_
  change (2 : ℝ) • (1 / 2 : ℝ) • _ = _
  rw [smul_smul]; norm_num; rfl

omit hu in
lemma isUnit_gaugeRead {y : X.S} (hy : y ∈ a.κ.source) {w : E}
    (hO : (⟨u y, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (hM : IsUnit ((Ring.inverse (L.transport J (u y) w)).comp (L.dex (u y) w))) :
    IsUnit (gaugeRead J L a (a.κ y, rd a.ψ (u y) w)) := by
  have h1 := gaugeRead_apply (J := J) hy hO
  set M := (Ring.inverse (L.transport J (u y) w)).comp (L.dex (u y) w)
  set N := gaugeRead J L a (a.κ y, rd a.ψ (u y) w)
  have hr := rd_rdInv a.mem (a.image y hy)
  have hl := rdInv_rd a.mem (a.image y hy)
  refine ⟨⟨N, (rd a.ψ (u y)).comp ((Ring.inverse M).comp (rdInv a.ψ (u y))), ?_, ?_⟩, rfl⟩
  · ext v
    change N (rd a.ψ (u y) (Ring.inverse M (rdInv a.ψ (u y) v))) = v
    rw [h1, gApply_inv hM, hr]
  · ext v
    change rd a.ψ (u y) (Ring.inverse M (rdInv a.ψ (u y) (N v))) = v
    conv_lhs => rw [← hr v, h1, hl, gInv_apply hM]
    exact hr v

omit hu in
lemma gaugeJRead_apply {y : X.S} (hy : y ∈ a.κ.source) {w : E}
    (hw : (a.κ y, rd a.ψ (u y) w) ∈ gaugeDom J L a) (b : E) :
    rd a.ψ (u y) (gaugeJ J L (u y) w b) = gaugeJRead J L a (a.κ y, rd a.ψ (u y) w) (rd a.ψ (u y) b) := by
  have h2 : mapAt u a.κ a.ψ (a.κ y) = a.ψ (u y) := by rw [mapAt, a.κ.left_inv hy]
  have hO : (⟨u y, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O := by
    have h3 := hw.1.2.2.1
    simp only [h2] at h3
    rwa [tvec_read a.mem (a.image y hy)] at h3
  have h1 := gaugeRead_apply (J := J) hy hO
  have hN := hw.2
  set M := (Ring.inverse (L.transport J (u y) w)).comp (L.dex (u y) w) with hMdef
  set N := gaugeRead J L a (a.κ y, rd a.ψ (u y) w)
  have hr := rd_rdInv a.mem (a.image y hy)
  have hl := rdInv_rd a.mem (a.image y hy)
  have hM : IsUnit M := by
    refine ⟨⟨M, (rdInv a.ψ (u y)).comp ((Ring.inverse N).comp (rd a.ψ (u y))), ?_, ?_⟩, rfl⟩
    · ext v
      change M (rdInv a.ψ (u y) (Ring.inverse N (rd a.ψ (u y) v))) = v
      refine rd_injective a.mem (a.image y hy) ?_
      rw [← h1, hr, gApply_inv hN]
    · ext v
      change rdInv a.ψ (u y) (Ring.inverse N (rd a.ψ (u y) (M v))) = v
      rw [← h1, gInv_apply hN, hl]
  have h3 : ∀ v, Ring.inverse N (rd a.ψ (u y) v) = rd a.ψ (u y) (Ring.inverse M v) := fun v => by
    have h4 := h1 (Ring.inverse M v)
    rw [gApply_inv hM] at h4
    rw [← h4, gInv_apply hN]
  change rd a.ψ (u y) (Ring.inverse M (J.J (u y) (M b))) =
    Ring.inverse N (readJ J a.ψ (mapAt u a.κ a.ψ (a.κ y)) (N (rd a.ψ (u y) b)))
  rw [h1, h2, readJ_apply (a.image y hy), hl, h3]

/-- **The operators `η ↦ M_k⁻¹ J M_k η`** on level `n` depend continuously on the section `k`, in the operator
norm, where `Γ` and `T exp` along the fibre are invertible. -/
theorem IsCentre.exists_gaugeFamily [IsEmpty X.nodes] {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ)
    (n : ℕ) {P : Type*} [TopologicalSpace P] {p₀ : P} {k : P → h.sections n} (hk : ContinuousAt k p₀)
    (h1 : ∀ y, vecAt u (h.secL n (k p₀)) y ∈ transportUnits L J)
    (h2 : ∀ y, IsUnit (L.dex (u y) (h.secL n (k p₀) y))) :
    ∃ B : P → (h.sections n →L[ℝ] h.sections n), ContinuousAt B p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ x y, (h.secL n (B p x) y : E) = gaugeJ J L (u y) (h.secL n (k p) y) (h.secL n x y) := by
  refine h.exists_multFamily n hk (G := fun y w => gaugeJ J L (u y) w) (gaugeDom J L)
    (fun a => isOpen_gaugeDom hu) (gaugeJRead J L) (fun a => contDiffOn_gaugeJRead hu)
    (fun a y hy w hw b => gaugeJRead_apply hy hw b) fun a y hy => ⟨⟨⟨a.κ.map_source hy, trivial⟩, ?_⟩, ?_⟩
  · have h3 : mapAt u a.κ a.ψ (a.κ y) = a.ψ (u y) := by rw [mapAt, a.κ.left_inv hy]
    change (mapAt u a.κ a.ψ (a.κ y), secRead u a.ψ (h.secL n (k p₀)) y) ∈ crDom J L a.ψ
    rw [h3]; exact mem_crDom_of a.mem (a.image y hy) (h1 y)
  · exact isUnit_gaugeRead hy (h1 y).1 ((h1 y).2.ringInverse.mul (h2 y))

end Gauge


/-! ## 3. The derivative of `exp` along the fibre -/

/-- **`T exp_q(w)` is invertible** within the radius of the exponential map. -/
theorem isUnit_dex_of_lt {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g) {q : Q} {w : E}
    (hw : metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ρ.ε) : IsUnit (L.dex q w) := by
  set e := chartAt E q
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q
  have hq : q ∈ e.source := mem_chart_source E q
  let ι : E → TangentBundle 𝓘(ℝ, E) Q := fun v => ⟨q, v⟩
  let T := tangentChart e he
  have hι : Continuous ι := FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓘(ℝ, E)) q
  have hι' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ ι w := by
    have h1 : ι = fun v => T.symm (e q, rd e q v) := funext fun v => (T.left_inv (x := ι v) hq).symm
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞ (fun v : E => (e q, rd e q v)) w :=
      (contDiffAt_const.prodMk (rd e q).contDiff.contDiffAt).contMDiffAt
    rw [h1]
    exact ContMDiffAt.comp (g := T.symm) w ((contMDiffOn_tangentChart_symm he).contMDiffAt
      (T.open_target.mem_nhds (T.map_source (x := ι w) hq))) h2
  let f : E → Q := fun v => L.ex (ι v)
  have hO : ι w ∈ L.O := ρ.subset _ hw
  have hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f w := (contMDiffAt_ex_of_mem L hO).comp w hι'
  have ht : (q, f w) ∈ ρ.pair.target := by
    have h1 := ρ.pair.map_source (x := ι w) (by rw [ρ.source_eq]; exact hw)
    rwa [ρ.coe_eq] at h1
  -- the inverse map
  let G : Q → E := fun p => vecCoord e (ρ.log (q, p))
  have hG : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G (f w) := by
    have h2 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun p : Q => (q, p)) (f w) :=
      contMDiffAt_const.prodMk contMDiffAt_id
    refine ContMDiffAt.comp (g := vecCoord e) (f w) ((contMDiffOn_vecCoord he).contMDiffAt
      ((isOpen_over e).mem_nhds ?_)) (ContMDiffAt.comp (g := ρ.log) (f w) (ρ.contMDiffAt_log ht) h2)
    change (ρ.log (q, f w)).proj ∈ e.source
    rw [ρ.log_proj ht]; exact hq
  have h1 : (fun v => G (f v)) =ᶠ[𝓝 w] rd e q := by
    have h2 : ∀ᶠ v in 𝓝 w, metricNorm g (ι v) < ρ.ε :=
      ((continuous_metricNorm g).comp hι).continuousAt.eventually_lt continuousAt_const hw
    filter_upwards [h2] with v hv
    change vecCoord e (ρ.log ((ι v).proj, L.ex (ι v))) = _
    rw [ρ.log_ex hv]; rfl
  have h2 := dAt_comp (g := G) (f := f) (hG.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have h3 : (dAt (fun v => G (f v)) w : E →L[ℝ] E) = rd e q := by
    refine (h1.mfderiv_eq).trans ?_
    exact (mfderiv_eq_fderiv).trans (rd e q).fderiv
  have h4 : ∀ v, (dAt G (f w) : E →L[ℝ] E) (L.dex q w v) = rd e q v := fun v => by
    have h5 := congrArg (fun T : E →L[ℝ] E => T v) (h2.symm.trans h3)
    exact h5
  have h5 : Injective (L.dex q w) := fun v v' h => rd_injective he hq (by rw [← h4, ← h4, h])
  have h6 : IsUnit (L.dex q w : E →ₗ[ℝ] E) := LinearMap.isUnit_iff_ker_eq_bot _ |>.2 (LinearMap.ker_eq_bot.2 h5)
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ((Module.End.isUnit_iff _).1 h6)

/-! ## 4. Complex linearity up to operators which raise the level -/

section Conj

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {k : Section E X}
  {κ : AlmostComplexStructure E2 X.S} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ)

include h

/-- **The derivative of the Cauchy–Riemann section at a smooth section `k` is complex linear up to operators
which raise the level**, for the complex structures `M_k⁻¹ J M_k` of the sections and `J ∘ ·` of the forms. -/
theorem formClass_crDer_add_conj (hκ : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z)
    (hi : ∀ y, IsUnit (deltaMap X κ y)) (hk : IsCoreSection J L u k) {n : ℕ} {η : Section E X}
    (hη : SecClass (3 + n) (δ n) u η) :
    FormClass u (3 + n) (δ (n + 1)) (fun y => crDer u J L κ k η y + (J.J (u y)).comp (crDer u J L κ k
      (fun z => Ring.inverse (gaugeMat u J L k z) (J.J (u z) (gaugeMat u J L k z (η z)))) y)) := by
  have hu := h.smooth
  have hinj : ∀ y, Injective (shiftJ X.j κ y) := fun y v w hvw => by
    have h1 := congrArg (fun b => Ring.inverse (shiftJ X.j κ y) b) hvw
    have h2 : ∀ v, Ring.inverse (shiftJ X.j κ y) (shiftJ X.j κ y v) = v := fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.inverse_mul_cancel _ (hi y))
    simpa only [h2] using h1
  obtain ⟨A', h'⟩ := h.exists_withJ κ
  have hk' : IsCoreSection (X := withJ X κ) J L u k := ⟨hk.smooth, hk.units, hk.dex, hk.node⟩
  let C := frozenCR (X := withJ X κ) hu hk'
  have hM := IsCoreSection.isAutField (X := withJ X κ) hu hk'
  let Φ := ComplexAlong.conjIso (X := withJ X κ) (ComplexAlong.of (X := withJ X κ) J hu) hM hu
    (IsCoreSection.matching (X := withJ X κ) hk')
  have hm : ((ComplexAlong.of (X := withJ X κ) J hu).conj hM hu).IsMatched := fun x y hxy => by
    have e1 : gaugeMat (X := withJ X κ) u J L k x = gaugeMat (X := withJ X κ) u J L k y := hk'.matching x y hxy
    have e2 : u x = u y := h.matching x y hxy
    change (Ring.inverse (gaugeMat (X := withJ X κ) u J L k x)).comp ((J.J (u x)).comp
        (gaugeMat (X := withJ X κ) u J L k x)) =
      (Ring.inverse (gaugeMat (X := withJ X κ) u J L k y)).comp ((J.J (u y)).comp
        (gaugeMat (X := withJ X κ) u J L k y))
    rw [e1, e2]
  have hC : ∀ η, Φ.mapForm (C.toFun η) = crDer (X := withJ X κ) u J L κ k η := fun η => funext fun y => by
    ext v
    exact congrArg (fun T : E →L[ℝ] E => T (crDer (X := withJ X κ) u J L κ k η y v))
      (Ring.mul_inverse_cancel _ (hM.unit y))
  have h1 := Φ.formClass_mapForm hu.continuous hu.continuous
    ((C.conj hu hm).formClass_sub C h' ((secClass_withJ hκ).2 hη))
  refine (formClass_shiftForm_iff (JJ := ComplexAlong.of J hu) hu hinj hκ fun y _ v => ?_).1 ?_
  · change crDer u J L κ k η y (X.j.J y v) + J.J (u y) (crDer u J L κ k _ y (X.j.J y v)) =
      -(J.J (u y) (crDer u J L κ k η y v + J.J (u y) (crDer u J L κ k _ y v)))
    rw [crDer_anti, crDer_anti, map_add, map_neg, neg_add]
  · convert h1 using 1
    funext y; ext v
    have e1 := fun η => congrArg (fun T : E2 →L[ℝ] E => T v) (congrFun (shiftForm_crDer
      (u := u) (J := J) (L := L) (k := k) hi η) y)
    have e2 := fun η => congrArg (fun T : E2 →L[ℝ] E => T v) (congrFun (hC η) y)
    set η' : Section E X := fun z => Ring.inverse (gaugeMat u J L k z) (J.J (u z) (gaugeMat u J L k z (η z)))
    have e3 : (C.conj hu hm).toFun η y v = -(Ring.inverse (gaugeMat (X := withJ X κ) u J L k y)
        (J.J (u y) (gaugeMat (X := withJ X κ) u J L k y (C.toFun η' y v)))) := by
      rw [CROperator.conj_apply]; rfl
    change crDer u J L κ k η y (shiftJ X.j κ y v) + J.J (u y) (crDer u J L κ k η' y (shiftJ X.j κ y v)) =
      Φ.T y (C.toFun η y v - (C.conj hu hm).toFun η y v)
    rw [e3, map_sub, map_neg, sub_neg_eq_add]
    have e4 : ∀ w, Φ.T y (Ring.inverse (gaugeMat (X := withJ X κ) u J L k y) w) = w := fun w =>
      congrArg (fun T : E →L[ℝ] E => T w) (Ring.mul_inverse_cancel _ (hM.unit y))
    rw [e4]
    exact congrArg₂ (· + ·) ((e1 _).trans (e2 _).symm) (congrArg (J.J (u y)) ((e1 _).trans (e2 _).symm))

/-- The structures `M_k⁻¹ J M_k` preserve the levels, for a smooth section `k`. -/
theorem secClass_conj (hk : IsCoreSection J L u k) {n : ℕ} {η : Section E X}
    (hη : SecClass (3 + n) (δ n) u η) : SecClass (3 + n) (δ n) u
      (fun z => Ring.inverse (gaugeMat u J L k z) (J.J (u z) (gaugeMat u J L k z (η z)))) := by
  have hu := h.smooth
  have hm : ((ComplexAlong.of J hu).conj (hk.isAutField hu) hu).IsMatched := fun x y hxy => by
    have e1 := hk.matching x y hxy
    have e2 : u x = u y := h.matching x y hxy
    change (Ring.inverse (gaugeMat u J L k x)).comp ((J.J (u x)).comp (gaugeMat u J L k x)) =
      (Ring.inverse (gaugeMat u J L k y)).comp ((J.J (u y)).comp (gaugeMat u J L k y))
    rw [e1, e2]
  exact (ComplexAlong.rotation hu hm).secClass_mapSec hu.continuous hu.continuous (Nat.le_add_right 3 n)
    (h.nonneg n) (h.lt n) hη

end Conj

end GWMemoir.General
