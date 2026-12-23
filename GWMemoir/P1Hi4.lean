import GWMemoir.P1Hi3
import GWMemoir.P1Hf7

/-!
# The change of the centre by a twist, and the constants which stay bounded

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Theorem
3.13: a stable map lies in the charts centred at nearby smooth maps.

By `GWMemoir.p1hi_shift` a map `B · ex_{u₀}(ξ)` is `(B A_{ξ'}) · ex_{u₀}(ξ - ξ')` for every flat
section `ξ'`, and flat sections are dense.  So the section of a map in the charts centred at the
twists `B A_{ξ'}` is as small as we like, while the centres stay in a compact set of families of
Möbius maps.

* `p1hiTr M`, **`p1hi_isCompact_tr`**: the translations by vectors of norm at most `M` form a compact
  subset of `Conf₃(S²)`; **`p1hiW_bdd`**: bounded sections have bounded translation vectors;
  **`p1hi_twist_cpt`**;
* **`p1hi_recentre_two`**, **`p1hi_recentre_tree`**: for every twist `B` and every point `x` of the
  section space there is a compact set `K` such that for every `ε > 0` there are a twist `T` with
  values in `K` and a point `y`, `‖y‖ < ε`, with `T · ex_{u₀}(η_y) = B · ex_{u₀}(η_x)`;
* **`p1hi_mod`**, **`p1hi_lip`**: the Möbius maps of a compact set are equicontinuous on `S²` and
  uniformly Lipschitz in the chart at `-e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Compact sets of Möbius maps -/

section Cpt

lemma p1hi_conf_cont {Y : Type*} [TopologicalSpace Y] {f : Y → p1Conf3}
    (h : ∀ i, Continuous fun y => p1Pt (f y) i) : Continuous f :=
  Continuous.subtype_mk ((h 0).prodMk ((h 1).prodMk (h 2))) fun y => (f y).2

lemma p1hi_pt_cont (i : Fin 3) : Continuous fun c : p1Conf3 => p1Pt c i := by
  have h : Continuous fun c : p1Conf3 => (c : S2 × S2 × S2) := continuous_subtype_val
  fin_cases i
  · exact continuous_fst.comp h
  · exact continuous_fst.comp (continuous_snd.comp h)
  · exact continuous_snd.comp (continuous_snd.comp h)

lemma p1hi_mul_cont : Continuous fun q : p1Conf3 × p1Conf3 => p1hdMul q.1 q.2 := by
  refine p1hi_conf_cont fun i => ?_
  have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      fun q : p1Conf3 × p1Conf3 => ((q.1, p1Pt q.2 i) : p1Conf3 × S2)) :=
    contMDiff_p1Mob.continuous.comp (continuous_fst.prodMk ((p1hi_pt_cont i).comp continuous_snd))
  refine h1.congr fun q => ?_
  fin_cases i <;> rfl

/-- The pairs `(c, w)`, `c` a unit vector, `w ⊥ c`, `‖w‖ ≤ M`. -/
def p1hiPr (M : ℝ) : Set (E3 × E3) := {p | ‖p.1‖ = 1 ∧ inner ℝ p.1 p.2 = 0 ∧ ‖p.2‖ ≤ M}

lemma p1hi_isCompact_pr (M : ℝ) : IsCompact (p1hiPr M) := by
  refine ((isCompact_closedBall (0 : E3) 1).prod (isCompact_closedBall (0 : E3) M)).of_isClosed_subset
    ?_ fun p hp => ⟨by simpa using hp.1.le, by simpa using hp.2.2⟩
  exact (isClosed_eq continuous_fst.norm continuous_const).inter
    ((isClosed_eq (continuous_fst.inner continuous_snd) continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))

/-- The triples of the translations by vectors of norm at most `M`. -/
def p1hiTr (M : ℝ) : Set p1Conf3 :=
  {c | ∃ p ∈ p1hiPr M, ∀ i, p1Pt c i = p1hiT p.1 p.2 (pt i)}

/-- **The translations by bounded vectors form a compact set.** -/
theorem p1hi_isCompact_tr (M : ℝ) : IsCompact (p1hiTr M) := by
  have : CompactSpace (p1hiPr M) := isCompact_iff_compactSpace.1 (p1hi_isCompact_pr M)
  let f : p1hiPr M → p1Conf3 := fun p => p1hiC p.2.1 p.2.2.1
  have hf : Continuous f := by
    refine p1hi_conf_cont fun i => ?_
    have h : Continuous fun p : p1hiPr M => p1hiT p.1.1 p.1.2 (pt i) := by
      rw [continuous_induced_rng]
      have h1 : ∀ p : p1hiPr M, ((p1hiT p.1.1 p.1.2 (pt i) : S2) : E3) =
          p1hiF p.1.1 p.1.2 (pt i : S2) := fun p => p1hiT_coe p.2.1 p.2.2.1 _
      refine Continuous.congr ?_ fun p => (h1 p).symm
      refine continuous_iff_continuousAt.2 fun p => ?_
      have h2 := (contDiffAt_p1hiF (q := (p.1.1, p.1.2, ((pt i : S2) : E3)))
        (p1hiD_pos p.2.1 p.2.2.1 (norm_eq_of_mem_sphere _)).ne').continuousAt
      exact ContinuousAt.comp (g := fun q : E3 × E3 × E3 => p1hiF q.1 q.2.1 q.2.2)
        (f := fun p : p1hiPr M => (p.1.1, p.1.2, ((pt i : S2) : E3))) h2
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const)).continuousAt
    refine h.congr fun p => ?_
    fin_cases i <;> rfl
  have e : p1hiTr M = range f := by
    ext c
    constructor
    · rintro ⟨p, hp, h⟩
      refine ⟨⟨p, hp⟩, Subtype.ext (Prod.ext (h 0).symm (Prod.ext (h 1).symm (h 2).symm))⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2, fun i => by fin_cases i <;> rfl⟩
  rw [e]
  exact isCompact_range hf

lemma p1hiA_mem {M : ℝ} {q : S2} {v : E2} (h : ‖p1hiW q v‖ ≤ M) : p1hiA q v ∈ p1hiTr M :=
  ⟨(p1lCen q, p1hiW q v), ⟨norm_p1lCen q, inner_p1hiW q v, h⟩, fun i => by fin_cases i <;> rfl⟩

lemma p1hi_lS_cont {p : E3 × E3} (h : 1 + inner ℝ p.1 p.2 ≠ 0) :
    ContinuousAt (fun p : E3 × E3 => p1lS p.1 p.2) p := by
  have h2 : Continuous fun p : E3 × E3 => inner ℝ p.1 p.2 := continuous_fst.inner continuous_snd
  unfold p1lS
  exact (continuousAt_const.div (continuous_const.add h2).continuousAt h).smul
    (continuous_snd.sub (h2.smul continuous_fst)).continuousAt

/-- Vectors which move the points little are small. -/
lemma p1hi_exists_small : ∃ e > 0, ∀ (q : S2) (v : E2), dist (p1NLoc.ex ⟨q, v⟩) q < e →
    ‖p1hiW q v‖ ≤ 1 := by
  set F : S2 × S2 → E3 := fun p => p1lS (p1lCen p.1) p.2 - p1lS (p1lCen p.1) p.1 with hF
  have hc : Continuous fun q : S2 => p1lCen q := continuous_iff_continuousAt.2 fun q =>
    (contDiffAt_p1lCen q).continuousAt.comp continuous_subtype_val.continuousAt
  have hF1 : ∀ q : S2, ContinuousAt (fun p : S2 × S2 => p1lS (p1lCen p.1) (p.2 : E3)) (q, q) :=
    fun q => ContinuousAt.comp (g := fun p : E3 × E3 => p1lS p.1 p.2)
      (f := fun p : S2 × S2 => (p1lCen p.1, (p.2 : E3))) (p1hi_lS_cont (p1lCen_ne q))
      ((hc.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hF2 : ∀ q : S2, ContinuousAt (fun p : S2 × S2 => p1lS (p1lCen p.1) (p.1 : E3)) (q, q) :=
    fun q => ContinuousAt.comp (g := fun p : E3 × E3 => p1lS p.1 p.2)
      (f := fun p : S2 × S2 => (p1lCen p.1, (p.1 : E3))) (p1hi_lS_cont (p1lCen_ne q))
      ((hc.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_fst)).continuousAt
  have hFc : ∀ q : S2, ContinuousAt F (q, q) := fun q => (hF1 q).sub (hF2 q)
  have hU : ∀ q : S2, ∀ᶠ p in 𝓝 (q, q), ‖F p‖ < 1 := fun q => by
    refine (hFc q).norm.eventually (gt_mem_nhds ?_)
    simp [hF]
  set O := interior {p : S2 × S2 | ‖F p‖ < 1} with hO
  have hdc : IsCompact (range fun q : S2 => (q, q)) :=
    isCompact_range (continuous_id.prodMk continuous_id)
  obtain ⟨e, he, hsub⟩ := hdc.exists_thickening_subset_open (t := O) isOpen_interior (by
    rintro _ ⟨q, rfl⟩; exact mem_interior_iff_mem_nhds.2 (hU q))
  refine ⟨e, he, fun q v hd => ?_⟩
  have h1 : (q, p1NLoc.ex ⟨q, v⟩) ∈ O := hsub (Metric.mem_thickening_iff.2
    ⟨(q, q), ⟨q, rfl⟩, by rw [Prod.dist_eq, dist_self]; exact max_lt he hd⟩)
  have h2 : ‖F (q, p1NLoc.ex ⟨q, v⟩)‖ < 1 :=
    interior_subset (s := {p : S2 × S2 | ‖F p‖ < 1}) h1
  have h3 : F (q, p1NLoc.ex ⟨q, v⟩) = p1hiW q v := by
    simp only [hF]
    rw [p1NLoc_ex_coe]
    have h4 : inner ℝ (p1lCen q) (p1lS (p1lCen q) q + p1hiW q v) = 0 := by
      rw [inner_add_right, inner_p1lS (norm_p1lCen q), inner_p1hiW, add_zero]
    have h5 := p1lS_p1lSinv (norm_p1lCen q) h4
    change p1lS (p1lCen q) (p1lSinv (p1lCen q) (p1lS (p1lCen q) q + p1hiW q v)) - _ = _
    rw [h5, add_sub_cancel_left]
  rw [← h3]; exact h2.le

lemma p1hiW_smul (q : S2) (t : ℝ) (v : E2) : p1hiW q (t • v) = t • p1hiW q v := by
  simp only [p1hiW, p1lT, map_smul]

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The translation vectors of bounded sections are bounded.** -/
theorem p1hiW_bdd (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) (hT : ChartsOnto X)
    (hd : DiscsInCharts A) (R : ℝ) : ∃ M : ℝ, ∀ (ξ : Section E2 X) (v : (blocks A δ h0 hmono) 0),
      IsContSection u₀ ξ → IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ v → ‖v‖ ≤ R →
      ∀ y, ‖p1hiW (u₀ y) (ξ y)‖ ≤ M := by
  obtain ⟨e, he, h1⟩ := p1hi_exists_small
  obtain ⟨r, hr, h2⟩ := p1c7_exists_close hT hu hd δ h0 hmono p1NLoc he
  set t : ℝ := r / (2 * (|R| + 1)) with ht
  have hR : 0 < |R| + 1 := by positivity
  have ht0 : 0 < t := by positivity
  refine ⟨t⁻¹, fun ξ v hc hrep hv y => ?_⟩
  have hc' : IsContSection u₀ (t • ξ) := fun x => by
    have := (hc x).const_smul t
    refine this.congr (Eventually.of_forall fun y => ?_)
    exact (map_smul _ t (ξ y)).symm
  have hv' : ‖t • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖v‖ ≤ t * (|R| + 1) := mul_le_mul_of_nonneg_left
          (hv.trans ((le_abs_self R).trans (by linarith))) ht0.le
      _ = r / 2 := by rw [ht]; field_simp
      _ < r := half_lt_self hr
  have h3 := h1 _ _ (h2 (t • ξ) (t • v) hc' (hrep.smul t) hv' y)
  rw [Pi.smul_apply, p1hiW_smul, norm_smul, Real.norm_of_nonneg ht0.le] at h3
  rw [← one_div, le_div_iff₀ ht0]; linarith

/-- **The changed centres stay in a compact set**: `A A_ξ` for flat sections `ξ` of bounded
norm. -/
theorem p1hi_twist_cpt (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) (hT : ChartsOnto X)
    (hd : DiscsInCharts A) (B : P1hdTw X) (R : ℝ) : ∃ K : Set p1Conf3, IsCompact K ∧
      ∀ (ξ : Section E2 X) (v : (blocks A δ h0 hmono) 0) (h : P1hiFlat X u₀ ξ),
        IsContSection u₀ ξ → IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ v → ‖v‖ ≤ R →
        ∀ y, (B.mul h.tw).c y ∈ K := by
  obtain ⟨M, hM⟩ := p1hiW_bdd (h0 := h0) (hmono := hmono) hu hT hd R
  refine ⟨(fun q : p1Conf3 × p1Conf3 => p1hdMul q.1 q.2) '' (range B.c ×ˢ p1hiTr M),
    ((isCompact_range B.smooth.continuous).prod (p1hi_isCompact_tr M)).image p1hi_mul_cont,
    fun ξ v h hc hr hv y => ⟨(B.c y, p1hiA (u₀ y) (ξ y)), ⟨⟨y, rfl⟩,
      p1hiA_mem (hM ξ v hc hr hv y)⟩, rfl⟩⟩

end Cpt

/-! ## 2. The change of the centre in the section spaces -/

section Recentre

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

include hG in
/-- **The change of the centre on two spheres**: a map `B · ex_{u₀}(η_x)` is
`T · ex_{u₀}(η_y)` for twists `T` in a fixed compact set and arbitrarily small `y`. -/
theorem p1hi_recentre_two (hS : P1NSigDisc A) (B : P1hdTw twoSpheres)
    (x : (p1NEuSc hA δ h0 hmono hD) 0) : ∃ K : Set p1Conf3, IsCompact K ∧ ∀ ε > 0,
      ∃ (T : P1hdTw twoSpheres) (y : (p1NEuSc hA δ h0 hmono hD) 0), ‖y‖ < ε ∧ (∀ z, T.c z ∈ K) ∧
        p1hfMap0 T (p1NEta hA δ h0 hmono hD y) = p1hfMap0 B (p1NEta hA δ h0 hmono hD x) := by
  obtain ⟨K, hK, h⟩ := p1hi_twist_cpt (δ := δ) (h0 := h0) (hmono := hmono) contMDiff_p1NFold
    twoSpheres_chartsOnto (p1NAtlas_discsInCharts hA) B (‖x‖ + 1)
  refine ⟨K, hK, fun ε hε => ?_⟩
  obtain ⟨x', hx', hf⟩ := p1hi_dense_two hA hG δ h0 hmono hD hS x (lt_min hε one_pos)
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x'
  refine ⟨B.mul hf.tw, x - x', hx'.trans_le (min_le_left _ _), h _ x'.1 hf hc hr ?_, ?_⟩
  · have h1 := norm_sub_norm_le x' x
    rw [norm_sub_rev] at h1
    have h2 := hx'.trans_le (min_le_right _ _)
    change ‖x'‖ ≤ _
    linarith
  · have e : p1NEta hA δ h0 hmono hD (x - x') = fun y => p1NEta hA δ h0 hmono hD x y -
        p1NEta hA δ h0 hmono hD x' y := by
      have h1 : x - x' = x + (-1 : ℝ) • x' := by rw [neg_one_smul, sub_eq_add_neg]
      rw [h1, p1NEta_add, p1NEta_smul]
      funext y
      rw [neg_one_smul, sub_eq_add_neg]
      rfl
    have h2 := p1hi_shift B hf (p1NEta hA δ h0 hmono hD x)
    funext y
    have h3 := congrFun h2 y
    change (B.mul hf.tw).act (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (x - x'))) y = _
    rw [e]
    exact h3

end Recentre

section RecentreTree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

lemma p1hi_eta_eq (x : (ntEuSc C) 0) : ntocEta C x = ntKEta C x :=
  (ntKEta_eq C (ntocEta_spec C x).1 (ntocEta_spec C x).2.2.1).symm

/-- **The change of the centre on trees of spheres.** -/
theorem p1hi_recentre_tree (B : P1hdTw T.X) (x : (ntEuSc C) 0) :
    ∃ K : Set p1Conf3, IsCompact K ∧ ∀ ε > 0, ∃ (S : P1hdTw T.X) (y : (ntEuSc C) 0), ‖y‖ < ε ∧
      (∀ z, S.c z ∈ K) ∧ S.act (fun z => p1NLoc.ex ⟨c.fold z, ntocEta C y z⟩) =
        B.act fun z => p1NLoc.ex ⟨c.fold z, ntocEta C x z⟩ := by
  obtain ⟨K, hK, h⟩ := p1hi_twist_cpt (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) c.contMDiff_fold
    T.chartsOnto (nt_discsInCharts C) B (‖x‖ + 1)
  refine ⟨K, hK, fun ε hε => ?_⟩
  obtain ⟨x', hx', hf⟩ := p1hi_dense_tree C x (lt_min hε one_pos)
  obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C x'
  refine ⟨B.mul hf.tw, x - x', hx'.trans_le (min_le_left _ _), h _ x'.1 hf hc hr ?_, ?_⟩
  · have h1 := norm_sub_norm_le x' x
    rw [norm_sub_rev] at h1
    have h2 := hx'.trans_le (min_le_right _ _)
    change ‖x'‖ ≤ _
    linarith
  · have e : ntocEta C (x - x') = fun y => ntocEta C x y - ntocEta C x' y := by
      have h1 : ntKEta C (x - x') + ntKEta C x' = ntKEta C x := by
        rw [← ntKEta_add, sub_add_cancel]
      rw [p1hi_eta_eq, p1hi_eta_eq, p1hi_eta_eq, ← h1]
      funext y
      exact (add_sub_cancel_right _ _).symm
    rw [e]
    exact p1hi_shift B hf (ntocEta C x)

end RecentreTree

/-! ## 3. The uniform constants -/

section Unif

/-- The Möbius maps in a compact set are equicontinuous. -/
theorem p1hi_mod {K : Set p1Conf3} (hK : IsCompact K) {κ : ℝ} (hκ : 0 < κ) :
    ∃ e > 0, ∀ c ∈ K, ∀ w w' : S2, dist w w' < e → dist (p1Mob c w) (p1Mob c w') < κ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      fun q : K × S2 => ((q.1.1, q.2) : p1Conf3 × S2)) :=
    contMDiff_p1Mob.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)
  have h3 : ∀ c : K, ∃ e > 0, ∀ᶠ c' in 𝓝 c, ∀ w w' : S2, dist w w' < e →
      dist (p1Mob c'.1 w) (p1Mob c'.1 w') < κ := by
    intro c
    have h4 := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous
      (contMDiff_p1Mob_left c.1).continuous) (κ / 3) (by positivity)
    obtain ⟨e, he, h5⟩ := h4
    refine ⟨e, he, ?_⟩
    have h6 : TendstoUniformly (fun (c' : K) (w : S2) => p1Mob c'.1 w) (fun w => p1Mob c.1 w)
        (𝓝 c) := by
      have h7 : Continuous (uncurry fun (c' : K) (w : S2) => p1Mob c'.1 w) := h1
      exact (ContinuousMap.tendsto_iff_tendstoUniformly.1
        ((ContinuousMap.curry ⟨_, h7⟩).continuous.tendsto c))
    filter_upwards [Metric.tendstoUniformly_iff.1 h6 (κ / 3) (by positivity)] with c' h8 w w' hw
    have a1 := h8 w
    have a2 := h8 w'
    have a3 := h5 hw
    rw [dist_comm] at a1
    calc _ ≤ dist (p1Mob c'.1 w) (p1Mob c.1 w) + dist (p1Mob c.1 w) (p1Mob c.1 w') +
          dist (p1Mob c.1 w') (p1Mob c'.1 w') := dist_triangle4 _ _ _ _
      _ < κ := by linarith
  choose e he h4 using h3
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun c => {c' : K | ∀ w w' : S2,
    dist w w' < e c → dist (p1Mob c'.1 w) (p1Mob c'.1 w') < κ}) fun c _ => h4 c
  by_cases hne : t.Nonempty
  · refine ⟨t.inf' hne e, (Finset.lt_inf'_iff hne).2 fun c _ => he c, fun c hc w w' hw => ?_⟩
    obtain ⟨c₀, h5, h6⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨c, hc⟩ : K)))
    exact h6 w w' (hw.trans_le (Finset.inf'_le _ h5))
  · refine ⟨1, one_pos, fun c hc => ?_⟩
    obtain ⟨c₀, h5, -⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨c, hc⟩ : K)))
    exact absurd ⟨c₀, h5⟩ hne

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

/-- A family which is `C¹` in all variables is uniformly Lipschitz near a point. -/
lemma p1hi_lip_of {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : M × V → W} {c : M} {x₁ : V} (hG : ContMDiffAt (IM.prod 𝓘(ℝ, V)) 𝓘(ℝ, W) ∞ G (c, x₁)) :
    ∃ s ∈ 𝓝 c, ∃ L : ℝ, 0 ≤ L ∧ ∃ t > 0, ∀ c' ∈ s, ∀ p ∈ ball x₁ t, ∀ q ∈ ball x₁ t,
      ‖G (c', p) - G (c', q)‖ ≤ L * ‖p - q‖ := by
  set e := extChartAt IM c with he
  have he0 : e.symm (e c) = c := e.left_inv (mem_extChartAt_source c)
  have h1 : ContMDiffAt 𝓘(ℝ, EM × V) 𝓘(ℝ, W) ∞ (fun q : EM × V => G (e.symm q.1, q.2))
      (e c, x₁) := by
    have he1 : ContMDiffAt 𝓘(ℝ, EM) IM ∞ e.symm (e c) :=
      (contMDiffOn_extChartAt_symm (I := IM) (n := ∞) c).contMDiffAt
        (extChartAt_target_mem_nhds (I := IM) c)
    have he2 : ContMDiffAt 𝓘(ℝ, EM × V) IM ∞ (fun q : EM × V => e.symm q.1) (e c, x₁) :=
      ContMDiffAt.comp (g := e.symm) (f := Prod.fst) (e c, x₁) he1 contDiffAt_fst.contMDiffAt
    refine ContMDiffAt.comp (g := G) (f := fun q : EM × V => (e.symm q.1, q.2)) (e c, x₁) ?_
      (he2.prodMk contDiffAt_snd.contMDiffAt)
    change ContMDiffAt _ _ _ G (e.symm (e c), x₁)
    rw [he0]; exact hG
  obtain ⟨L, U, hU, hL⟩ := (h1.contDiffAt.of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨t, ht, htW⟩ := Metric.mem_nhds_iff.1 hW
  have hV' : e ⁻¹' V ∩ e.source ∈ 𝓝 c := inter_mem
    ((continuousAt_extChartAt (I := IM) c).preimage_mem_nhds hV)
    (extChartAt_source_mem_nhds (I := IM) c)
  refine ⟨_, hV', L, L.2, t, ht, fun c' hc' p hp q hq => ?_⟩
  have h2 := hL.dist_le_mul (e c', p) (hVW ⟨hc'.1, htW hp⟩) (e c', q) (hVW ⟨hc'.1, htW hq⟩)
  have h3 : e.symm (e c') = c' := e.left_inv hc'.2
  rw [dist_eq_norm, Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)] at h2
  simp only [h3] at h2
  exact h2

lemma p1hi_mob_ψ : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    fun q : p1Conf3 × E2 => p1Mob q.1 ((ψm).symm q.2) := by
  have h2 : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ fun q : p1Conf3 × E2 => (ψm).symm q.2 :=
    fun q => (p1ngA_contMDiffAt_symm q.2).comp q contMDiffAt_snd
  have h1 : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) p1I3 ∞ fun q : p1Conf3 × E2 => q.1 := contMDiff_fst
  exact ContMDiff.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun q : p1Conf3 × E2 => (q.1, (ψm).symm q.2)) contMDiff_p1Mob (h1.prodMk h2)

lemma p1hi_mob_ψ3 : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E3) ∞
    fun q : p1Conf3 × E2 => ((p1Mob q.1 ((ψm).symm q.2) : S2) : E3) := by
  have hco : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2)
  exact hco.comp p1hi_mob_ψ

/-- The Möbius maps in a compact set are uniformly Lipschitz near a point of the chart `ψ`. -/
theorem p1hi_lip {K : Set p1Conf3} (hK : IsCompact K) (x₁ : E2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ t > 0, ∀ c ∈ K, ∀ p ∈ ball x₁ t, ∀ q ∈ ball x₁ t,
      ‖((p1Mob c ((ψm).symm p) : S2) : E3) - (p1Mob c ((ψm).symm q) : S2)‖ ≤ L * ‖p - q‖ := by
  refine hK.induction_on (p := fun K => ∃ L : ℝ, 0 ≤ L ∧ ∃ t > 0, ∀ c ∈ K, ∀ p ∈ ball x₁ t,
    ∀ q ∈ ball x₁ t, ‖((p1Mob c ((ψm).symm p) : S2) : E3) - (p1Mob c ((ψm).symm q) : S2)‖ ≤
      L * ‖p - q‖) ⟨0, le_rfl, 1, one_pos, fun c hc => absurd hc (notMem_empty c)⟩ ?_ ?_ ?_
  · rintro s s' hs ⟨L, hL, t, ht, h⟩
    exact ⟨L, hL, t, ht, fun c hc => h c (hs hc)⟩
  · rintro s s' ⟨L, hL, t, ht, h⟩ ⟨L', hL', t', ht', h'⟩
    refine ⟨max L L', hL.trans (le_max_left _ _), min t t', lt_min ht ht', fun c hc p hp q hq => ?_⟩
    rcases hc with hc | hc
    · exact (h c hc p (ball_subset_ball (min_le_left _ _) hp) q
        (ball_subset_ball (min_le_left _ _) hq)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h' c hc p (ball_subset_ball (min_le_right _ _) hp) q
        (ball_subset_ball (min_le_right _ _) hq)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro c hc
    obtain ⟨s, hs, h⟩ := p1hi_lip_of (p1hi_mob_ψ3 (c, x₁))
    exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, h⟩

end Unif

end GWMemoir
