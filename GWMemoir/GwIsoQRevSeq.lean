import GWMemoir.GwIsoQRevOp
import GWMemoir.GwIsoPairPropMixed

/-!
# The reverse sequence condition and the mixed condition (v1) for `(Ψ, Ψ')`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (pp. 81–83),
at the self-node of `sphereNode`, for the pair `{Ψ, Ψ'}` of `GWMemoir.GwIsoPairPropMixed`.

The reverse preimage operators of `GWMemoir.GwIsoQRevOp` give the reverse transition
`(a, w) ↦ v` near every `a ∈ W`: `v = T_b w(b, v)` with `T` bounded uniformly near `a` and
strongly continuous at `a`.  So for points `(a_k, v_k)` of `O` with `a_k → a ∈ W` and
`w(a_k, v_k) → w`, the sections `v_k` converge to `T_a w`.  The limit `(a, T_a w)` lies in `O`
when `|a| < a₁`, since `O` is the core over `{|a| < a₁}` and `(a, v) ↦ π_a v` is continuous on
level `0` there.

`gwIsoPr_RevSeq` asks for this at every `a ∈ W`, and `W` is cut out by `|a| < 1/2` and the shape
condition, not by `|a| < a₁`.  We read it under the hypothesis that every `a ∈ W` has
`|a| < a₁` (`gwIsoQR_W_sub`: it holds when `e^{1/a₁} + 1/4 ≤ e^{1/|a₀|}`, for instance for every
small `a₀`).  The mixed condition (v1) needs no such hypothesis: in its proof the limits of the
gluing parameters lie in a closed disc of radius `(|a(o)| + a₁)/2 < a₁`.

* `gwIsoQR_proj_continuousOn`, `gwIsoQR_core_of_tendsto`: the core is closed over `{|a| < a₁}`.
* **`gwIsoQR_revSeq_of_lt`**: the reverse sequence condition at every `a ∈ W` with `|a| < a₁`,
  for the whole sequence, with limit `(a, T_a w)`.
* **`gwIsoQR_revSeq_of_sub`**, **`gwIsoQR_mixedV1_of_sub`**: `gwIsoPr_RevSeq` and, through
  `gwIsoPr_mixedV1_of_revSeq`, `gwIsoPr_MixedV1`, when every `a ∈ W` has `|a| < a₁`.
* **`gwIsoQR_mixedV1`**: `gwIsoPr_MixedV1`, with no further hypothesis.
* `gwIsoQR_W_sub`, `gwIsoQR_exists_a0`: the hypothesis of `gwIsoQR_revSeq_of_sub` from
  `e^{1/a₁} + 1/4 ≤ e^{1/|a₀|}`, and such `a₀` exist.
* `gwIsoQR_a1_lt_half`, `gwIsoQR_exists_edge`: `a₁ < 1/2`, and for some `a₀` the set `W` contains
  points with `|a| = a₁`.
* **`gwIsoQR_not_revSeq`**: if `W` contains a point with `|a| = a₁`, `gwIsoPr_RevSeq` does not
  hold as stated (the points `((1 - s/(k+1)) a, 0)` of `O` have no limit in `O`).
* `gwIsoQR_trans_nonempty`: `M(Ψ, Ψ')` is not empty.
* `gwIsoQR_witness`: for every `E ≠ 0`, symplectic form and cut-off, data with
  `gwIsoPr_RevSeq` and `gwIsoPr_MixedV1`, and data with `gwIsoPr_MixedV1` where `gwIsoPr_RevSeq`
  does not hold as stated.
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The core is closed over `{|a| < a₁}` -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)

include hδ0 in
/-- **`(a, v) ↦ π_a v` is continuous on level `0` over `{|a| < a₁}`** (it is sc-smooth). -/
theorem gwIsoQR_proj_continuousOn :
    ContinuousOn (fun p : ℂ × SE 0 => gwIsoLS_proj S j hβ hF hD p.1 p.2)
      {p | ‖p.1‖ < gwIsoKP_a1 A hF} :=
  ((gwIsoLS_proj_isScSmooth S j hβ hF hD hδ0) 0).isSc0.continuousOn_base

/-- **A limit of points of the core with `|a| < a₁` lies in the core.** -/
theorem gwIsoQR_core_of_tendsto {p : ℕ → ℂ × SE 0} (hp : ∀ k, p k ∈ KK) {a : ℂ} {v : SE 0}
    (ha : ‖a‖ < gwIsoKP_a1 A hF) (hlim : Tendsto p atTop (𝓝 (a, v))) : (a, v) ∈ KK := by
  refine ⟨show ‖a‖ < gwIsoKP_a1 A hF from ha, ?_⟩
  have hU : {p : ℂ × SE 0 | ‖p.1‖ < gwIsoKP_a1 A hF} ∈ 𝓝 (a, v) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds ha
  have hc := ((gwIsoQR_proj_continuousOn S j hD hF hδ0 hβ).continuousAt hU).tendsto.comp hlim
  have e : (fun k => gwIsoLS_proj S j hβ hF hD (p k).1 (p k).2) = fun k => (p k).2 :=
    funext fun k => (hp k).2
  have h2 : Tendsto (fun k => (p k).2) atTop (𝓝 v) := (continuous_snd.tendsto _).comp hlim
  exact tendsto_nhds_unique (by rw [← e]; exact hc) h2

end Core

/-! ## 2. The reverse sequence condition -/

section Rev

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ACT" => gwIso_actG A S δ h0 hmono
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "TM" => gwIsoPb_tmap S j hD hF hβ ha0 ha1

/-- **The reverse sequence condition at `a ∈ W` with `|a| < a₁`**: for points `(a_k, v_k)` of `O`
with `a_k ∈ W`, `a_k → a` and `w(a_k, v_k) → w`, the whole sequence converges in `O`, to a
point over `a`. -/
theorem gwIsoQR_revSeq_of_lt (q : ℕ → (ΨF).O) {a : ℂ} {w : SE 0} (haW : a ∈ gwIsoPa_W a₀)
    (ha1a : ‖a‖ < gwIsoKP_a1 A hF)
    (hqa : Tendsto (fun k => (q k).down.1.1) atTop (𝓝 a))
    (hw : Tendsto (fun k => WW (q k).down.1) atTop (𝓝 w)) :
    ∃ q₀ : (ΨF).O, q₀.down.1.1 = a ∧ Tendsto q atTop (𝓝 q₀) := by
  obtain ⟨T, ⟨⟨C, hC⟩, hcont⟩, hT⟩ := gwIsoQR_locRev S j hD hS hF hδ0 hβ ha0 ha1 haW
  have hcore : ∀ k, (q k).down.1 ∈ ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0) :=
    fun k => (q k).down.2
  have hev : ∀ᶠ k in atTop,
      T (q k).down.1.1 (WW (q k).down.1) = (q k).down.1.2 :=
    (hqa.eventually hT).mono fun k hk => hk _ (hcore k)
  have h1 : Tendsto (fun k => T (q k).down.1.1 w) atTop (𝓝 (T a w)) :=
    (hcont w).tendsto.comp hqa
  have h2 : Tendsto (fun k => T (q k).down.1.1 (WW (q k).down.1 - w)) atTop (𝓝 0) := by
    have hn : Tendsto (fun k => C * ‖WW (q k).down.1 - w‖) atTop (𝓝 0) := by
      have := ((continuous_norm.tendsto _).comp ((hw.sub_const w))).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [hqa.eventually hC] with k hk
    exact ((T _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have hv : Tendsto (fun k => (q k).down.1.2) atTop (𝓝 (T a w)) := by
    have h3 := h2.add h1
    rw [zero_add] at h3
    refine h3.congr' (hev.mono fun k hk => ?_)
    simp only
    rw [← map_add, sub_add_cancel, hk]
  have hp : Tendsto (fun k => (q k).down.1) atTop (𝓝 (a, T a w)) := hqa.prodMk_nhds hv
  have h0 := gwIsoQR_core_of_tendsto S j hD hF hδ0 hβ hcore ha1a hp
  refine ⟨ULift.up ⟨(a, T a w), h0⟩, rfl, ?_⟩
  exact (gwIsoPr_isInducingF om S j hD hS hF hδ0 hδ hβ ha0 ha1).tendsto_nhds_iff.2 hp

/-- **The reverse sequence condition**, when every `a ∈ W` has `|a| < a₁`. -/
theorem gwIsoQR_revSeq_of_sub (hsub : ∀ a ∈ gwIsoPa_W a₀, ‖a‖ < gwIsoKP_a1 A hF) :
    gwIsoPr_RevSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
  intro q a w haW _ hqa hw
  obtain ⟨q₀, -, hq₀⟩ :=
    gwIsoQR_revSeq_of_lt om S j hD hS hF hδ0 hδ hβ ha0 ha1 q haW (hsub a haW) hqa hw
  exact ⟨id, strictMono_id, q₀, hq₀⟩

/-- **The mixed condition (v1) through `gwIsoPr_mixedV1_of_revSeq`**, when every `a ∈ W` has
`|a| < a₁`. -/
theorem gwIsoQR_mixedV1_of_sub (hsub : ∀ a ∈ gwIsoPa_W a₀, ‖a‖ < gwIsoKP_a1 A hF) :
    gwIsoPr_MixedV1 om S j hD hS hF hδ0 hδ hβ ha0 ha1 :=
  gwIsoPr_mixedV1_of_revSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (gwIsoQR_revSeq_of_sub om S j hD hS hF hδ0 hδ hβ ha0 ha1 hsub)

/-- **The mixed condition (v1) for `(Ψ, Ψ')`**, with `U(o)` the set of points of `O` with
`|a| < (|a(o)| + a₁)/2`.  The argument of `gwIsoPr_mixedV1_of_revSeq`, with the limits of the
gluing parameters in the closed disc of radius `(|a(o)| + a₁)/2 < a₁`, where the reverse
sequence condition holds (`gwIsoQR_revSeq_of_lt`). -/
theorem gwIsoQR_mixedV1 : gwIsoPr_MixedV1 om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
  intro o
  have ho : ‖o.down.1.1‖ < gwIsoKP_a1 A hF := o.down.2.1
  set r : ℝ := (‖o.down.1.1‖ + gwIsoKP_a1 A hF) / 2 with hr
  have hr1 : r < gwIsoKP_a1 A hF := by rw [hr]; linarith
  have hcF : Continuous fun q : (ΨF).O => q.down.1.1 :=
    continuous_fst.comp (gwIsoPr_isInducingF om S j hD hS hF hδ0 hδ hβ ha0 ha1).continuous
  have hcO : Continuous fun q : (ΨO).O => q.down.1 :=
    (gwIsoPr_isInducingO om S j hD hS hF hδ0 hδ hβ ha0 ha1).continuous
  refine ⟨{q | ‖q.down.1.1‖ < r}, isOpen_lt (continuous_norm.comp hcF) continuous_const,
    show ‖o.down.1.1‖ < r by rw [hr]; linarith, ?_⟩
  intro e he p hp
  have hgr := fun k => gwIsoPr_graph om S j hD hS hF hδ0 hδ hβ ha0 ha1 (e k)
  have hp' : Tendsto (fun k => (e k).tgt.down.1) atTop (𝓝 p.down.1) := (hcO.tendsto p).comp hp
  obtain ⟨φ₁, hφ₁, w', hsh, hw⟩ : ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧ ∃ w' : SE 0,
      Tendsto (fun k => gwIsoPa_shape a₀ (e (φ₁ k)).src.down.1.1) atTop (𝓝 p.down.1.1) ∧
      Tendsto (fun k => WW (e (φ₁ k)).src.down.1) atTop (𝓝 w') := by
    rcases Filter.frequently_or_distrib.1
      ((Eventually.of_forall (f := atTop) fun k => (hgr k).2.2.2).frequently) with h | h
    · obtain ⟨φ₁, hφ₁, hφ⟩ := Filter.extraction_of_frequently_atTop h
      have ht : Tendsto (fun k => TM (e (φ₁ k)).src.down.1) atTop (𝓝 p.down.1) :=
        (hp'.comp hφ₁.tendsto_atTop).congr fun k => hφ k
      exact ⟨φ₁, hφ₁, p.down.1.2, (continuous_fst.tendsto _).comp ht,
        (continuous_snd.tendsto _).comp ht⟩
    · obtain ⟨φ₁, hφ₁, hφ⟩ := Filter.extraction_of_frequently_atTop h
      have ht : Tendsto (fun k => Prod.map id (ACT (Multiplicative.ofAdd 1) 0)
          (TM (e (φ₁ k)).src.down.1)) atTop (𝓝 p.down.1) :=
        (hp'.comp hφ₁.tendsto_atTop).congr fun k => hφ k
      refine ⟨φ₁, hφ₁, ACT (Multiplicative.ofAdd 1) 0 p.down.1.2,
        (continuous_fst.tendsto _).comp ht, ?_⟩
      have h2 := (((ACT (Multiplicative.ofAdd 1) 0).continuous).tendsto _).comp
        ((continuous_snd.tendsto _).comp ht)
      exact h2.congr fun k => gwIsoPb_actG_invol S hD _ _
  have hball : ∀ k, (e (φ₁ k)).src.down.1.1 ∈ Metric.closedBall (0 : ℂ) r := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (he (φ₁ k)).le
  obtain ⟨a', ha'r, φ₂, hφ₂, ha⟩ := (isCompact_closedBall (0 : ℂ) r).tendsto_subseq hball
  have ha'1 : ‖a'‖ < gwIsoKP_a1 A hF := by
    rw [Metric.mem_closedBall, dist_zero_right] at ha'r
    linarith
  have hb4 : ‖p.down.1.1‖ < 1 / 4 := p.down.2.1
  have hW' : a' ∈ gwIsoPa_W a₀ := by
    refine gwIsoPr_W_boundary ha0 (fun k => (hgr _).2.1) ha (gwIsoKP_a1_half hF ha'1)
      (r := (‖p.down.1.1‖ + 1 / 4) / 2) (by linarith) ?_
    have := (continuous_norm.tendsto _).comp (hsh.comp hφ₂.tendsto_atTop)
    exact (this.eventually (gt_mem_nhds (by linarith :
      ‖p.down.1.1‖ < (‖p.down.1.1‖ + 1 / 4) / 2))).mono fun k hk => hk.le
  obtain ⟨q₀, hq₀a, hq₀⟩ := gwIsoQR_revSeq_of_lt om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (fun k => (e (φ₁ (φ₂ k))).src) hW' ha'1 ha (hw.comp hφ₂.tendsto_atTop)
  have hW₀ : q₀.down.1.1 ∈ gwIsoPa_W a₀ := hq₀a ▸ hW'
  obtain ⟨m, hm, -⟩ := gwIsoPr_trans_of om S j hD hS hF hδ0 hδ hβ ha0 ha1 q₀
    (gwIsoPr_tgtPt om S j hD hS hF hδ0 hδ hβ ha0 ha1 q₀ hW₀) hW₀ (Or.inl rfl)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, m, ?_⟩
  rw [hm]
  exact hq₀

end Rev

/-! ## 3. Where every point of `W` has `|a| < a₁`, and where some point has `|a| = a₁` -/

section Edge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (hF : gwIsoKI_Far A)

/-- **Every `a ∈ W` has `|a| < a₁` when `e^{1/a₁} + 1/4 ≤ e^{1/|a₀|}`**: on `W`,
`R_a > R_{a₀} - 1/4`. -/
theorem gwIsoQR_W_sub {a₀ : ℂ}
    (h : Real.exp (gwIsoKP_a1 A hF)⁻¹ + 1 / 4 ≤ Real.exp ‖a₀‖⁻¹) :
    ∀ a ∈ gwIsoPa_W a₀, ‖a‖ < gwIsoKP_a1 A hF := by
  intro a haW
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 (gwIsoPa_W_ne haW)
  have hre : |(gwIsoPa_shape a₀ a).re| < 1 / 4 :=
    (Complex.abs_re_le_norm _).trans_lt haW.2.2
  rw [gwIsoPa_shape_re, glLength, glLength, expProfile, expProfile] at hre
  have h1 : Real.exp (gwIsoKP_a1 A hF)⁻¹ < Real.exp ‖a‖⁻¹ := by
    linarith [(abs_lt.1 hre).1]
  exact (inv_lt_inv₀ (gwIsoKP_a1_pos hF) hpos).1 (Real.exp_lt_exp.1 h1)

/-- **Such `a₀` exist**: `a₀ ≠ 0` with `|a₀| < a₁` and `e^{1/a₁} + 1/4 ≤ e^{1/|a₀|}`. -/
theorem gwIsoQR_exists_a0 :
    ∃ a₀ : ℂ, a₀ ≠ 0 ∧ ‖a₀‖ < gwIsoKP_a1 A hF ∧
      Real.exp (gwIsoKP_a1 A hF)⁻¹ + 1 / 4 ≤ Real.exp ‖a₀‖⁻¹ := by
  obtain ⟨a', h0, h1, hX⟩ := gwIsoQR_exists_far (gwIsoKP_a1_pos hF)
    (Real.exp (gwIsoKP_a1 A hF)⁻¹ + 1 / 4 - Real.exp 1)
  refine ⟨a', h0, h1, ?_⟩
  rw [glLength, expProfile] at hX
  linarith

/-- `a₁ < 1/2`: the reinsertion cut is at least `1`, so `log(|2σ + 6| + e + 1) > 2`. -/
theorem gwIsoQR_a1_lt_half : gwIsoKP_a1 A hF < 1 / 2 := by
  have hs := gwIsoKI_sig_one hF
  have he := Real.exp_one_lt_d9
  have hp := Real.exp_pos 1
  have he2 : Real.exp 2 < |2 * gwIsoKI_sig A hF + 6| + Real.exp 1 + 1 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e, abs_of_pos (by linarith)]
    nlinarith
  have hl : 2 < Real.log (|2 * gwIsoKI_sig A hF + 6| + Real.exp 1 + 1) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 he2
  have hi : (Real.log (|2 * gwIsoKI_sig A hF + 6| + Real.exp 1 + 1))⁻¹ < 1 / 2 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) hl
  exact (min_le_right _ _).trans_lt hi

/-- **Points of `W` on the circle `|a| = a₁` occur**: there is `a₀ ≠ 0` with `|a₀| < a₁` such
that `W` contains `a₁` itself. -/
theorem gwIsoQR_exists_edge :
    ∃ a₀ : ℂ, a₀ ≠ 0 ∧ ‖a₀‖ < gwIsoKP_a1 A hF ∧
      ∃ a ∈ gwIsoPa_W a₀, ‖a‖ = gwIsoKP_a1 A hF := by
  set c := gwIsoKP_a1 A hF with hcdef
  have hc : 0 < c := gwIsoKP_a1_pos hF
  have hc2 : c < 1 / 2 := gwIsoQR_a1_lt_half hF
  have hcont : ContinuousAt (fun t : ℝ => Real.exp t⁻¹) c :=
    Real.continuous_exp.continuousAt.comp (continuousAt_inv₀ hc.ne')
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 hcont (1 / 4) (by norm_num)
  set r : ℝ := c - min η c / 2 with hrdef
  have hm0 : 0 < min η c := lt_min hη hc
  have hm1 : min η c ≤ η := min_le_left _ _
  have hm2 : min η c ≤ c := min_le_right _ _
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hrc : r < c := by rw [hrdef]; linarith
  have hdist : dist r c < η := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hnc : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hcr : (c : ℂ) / (r : ℂ) = ((c / r : ℝ) : ℂ) := by push_cast; rfl
  have hrr : (r : ℂ) / (r : ℂ) = 1 := div_self (Complex.ofReal_ne_zero.2 hr0.ne')
  have hsh : gwIsoPa_shape (r : ℂ) (c : ℂ) = ((glLength (c : ℂ) - glLength (r : ℂ) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [gwIsoPa_shape_re, Complex.ofReal_re]
    · simp only [gwIsoPa_shape_im, gwIsoPa_theta, Complex.ofReal_im, hcr, hrr,
        Complex.arg_ofReal_of_nonneg (div_pos hc hr0).le, Complex.arg_one]
      ring
  refine ⟨(r : ℂ), Complex.ofReal_ne_zero.2 hr0.ne', by rw [hnr]; exact hrc, (c : ℂ),
    ⟨?_, by rw [hnc]; exact hc2, ?_⟩, hnc⟩
  · change (c : ℂ) / (r : ℂ) ∈ Complex.slitPlane
    rw [hcr]
    exact Complex.ofReal_mem_slitPlane.2 (div_pos hc hr0)
  · rw [hsh, Complex.norm_real, Real.norm_eq_abs, glLength, glLength, expProfile, expProfile,
      hnr, hnc]
    have h := hηc hdist
    rw [Real.dist_eq] at h
    rw [abs_sub_comm]
    simpa using h

end Edge

/-! ## 4. The reverse sequence condition at the circle `|a| = a₁` -/

section NotRev

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1

/-- **`gwIsoPr_RevSeq` does not hold as stated when `W` meets the circle `|a| = a₁`**: for
`a ∈ W` with `|a| = a₁`, the points `((1 - s/(k+1)) a, 0)` of `O` have `w = 0` and gluing
parameters in `W` tending to `a`, and `O` has no point over `a`. -/
theorem gwIsoQR_not_revSeq {a : ℂ} (haW : a ∈ gwIsoPa_W a₀) (haa : ‖a‖ = gwIsoKP_a1 A hF) :
    ¬ gwIsoPr_RevSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
  intro hrev
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (gwIsoPa_isOpen_W a₀) a haW
  have hna : 0 < ‖a‖ := norm_pos_iff.2 (gwIsoPa_W_ne haW)
  set s : ℝ := min (1 / 2) (ρ / (2 * ‖a‖)) with hsdef
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s * ‖a‖ ≤ ρ / 2 := by
    have := min_le_right (1 / 2 : ℝ) (ρ / (2 * ‖a‖))
    rw [← hsdef] at this
    calc s * ‖a‖ ≤ ρ / (2 * ‖a‖) * ‖a‖ := mul_le_mul_of_nonneg_right this hna.le
      _ = ρ / 2 := by field_simp
  set t : ℕ → ℝ := fun k => s / (k + 1) with htdef
  have ht0 : ∀ k, 0 < t k := fun k => by positivity
  have ht1 : ∀ k, t k ≤ s := fun k =>
    div_le_self hs0.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  set b : ℕ → ℂ := fun k => ((1 - t k : ℝ) : ℂ) * a with hbdef
  have hnb : ∀ k, ‖b k‖ = (1 - t k) * ‖a‖ := fun k => by
    rw [hbdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht1 k])]
  have hb1 : ∀ k, ‖b k‖ < gwIsoKP_a1 A hF := fun k => by
    rw [hnb, ← haa]; nlinarith [ht0 k]
  have hbW : ∀ k, b k ∈ gwIsoPa_W a₀ := fun k => hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : b k - a = ((-t k : ℝ) : ℂ) * a := by
      rw [hbdef]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (ht0 k)]
    nlinarith [ht1 k])
  have hcore : ∀ k, (b k, (0 : SE 0)) ∈ ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0) :=
    fun k => ⟨show ‖b k‖ < gwIsoKP_a1 A hF from hb1 k, map_zero _⟩
  set q : ℕ → (ΨF).O := fun k => ULift.up ⟨(b k, 0), hcore k⟩ with hqdef
  have ht : Tendsto t atTop (𝓝 0) := by
    refine ((tendsto_const_div_atTop_nhds_zero_nat s).comp (tendsto_add_atTop_nat 1)).congr
      fun k => ?_
    simp [htdef, Nat.cast_add]
  have hba : Tendsto (fun k => (q k).down.1.1) atTop (𝓝 a) := by
    have h1 : Tendsto (fun k => ((1 - t k : ℝ) : ℂ)) atTop (𝓝 ((1 - 0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub ht)
    have h2 := h1.mul_const a
    simp only [sub_zero, Complex.ofReal_one, one_mul] at h2
    exact h2
  have hw0 : ∀ k, WW (q k).down.1 = 0 := fun k => by
    change WW (b k, 0) = 0
    rw [← gwIsoMix_wCLM_apply S j hD hS hF hδ0 hβ ha0 ha1 (hbW k), map_zero]
  have hw : Tendsto (fun k => WW (q k).down.1) atTop (𝓝 0) := by
    simp only [hw0]; exact tendsto_const_nhds
  obtain ⟨φ, hφ, q₀, hq₀⟩ := hrev q a 0 haW (fun k => hbW k) hba hw
  have hcF : Continuous fun q : (ΨF).O => q.down.1.1 :=
    continuous_fst.comp (gwIsoPr_isInducingF om S j hD hS hF hδ0 hδ hβ ha0 ha1).continuous
  have hq₀a : q₀.down.1.1 = a :=
    tendsto_nhds_unique ((hcF.tendsto q₀).comp hq₀) (hba.comp hφ.tendsto_atTop)
  have h0 : ‖q₀.down.1.1‖ < gwIsoKP_a1 A hF := q₀.down.2.1
  rw [hq₀a, haa] at h0
  exact lt_irrefl _ h0

/-- **`M(Ψ, Ψ')` is not empty**: the point `(a₀, 0)` of `O` is the source of an element. -/
theorem gwIsoQR_trans_nonempty :
    Nonempty ((ΨF).Trans (gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1)) := by
  have hW : a₀ ∈ gwIsoPa_W a₀ := gwIsoPa_mem_W ha0 (gwIsoKP_a1_half hF ha1)
  have hc : (a₀, (0 : SE 0)) ∈ ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0) :=
    ⟨show ‖a₀‖ < gwIsoKP_a1 A hF from ha1, map_zero _⟩
  set q : (ΨF).O := ULift.up ⟨(a₀, 0), hc⟩
  obtain ⟨m, -, -⟩ := gwIsoPr_trans_of om S j hD hS hF hδ0 hδ hβ ha0 ha1 q
    (gwIsoPr_tgtPt om S j hD hS hF hδ0 hδ hβ ha0 ha1 q hW) hW (Or.inl rfl)
  exact ⟨m⟩

end NotRev

/-! ## 5. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every `E ≠ 0`, every symplectic form and every cut-off there are an atlas,
an `R`-symmetry, a neck, weights and the standing hypotheses such that
* for some `a₀` every point of `W` has `|a| < a₁`, and then `gwIsoPr_RevSeq` and
  `gwIsoPr_MixedV1` hold, with `M(Ψ, Ψ')` not empty;
* for some other `a₀`, `W` meets the circle `|a| = a₁`, `gwIsoPr_RevSeq` does not hold as
  stated, and `gwIsoPr_MixedV1` holds, with `M(Ψ, Ψ')` not empty. -/
theorem gwIsoQR_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A),
      (∃ (a₀ : ℂ) (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
        (∀ a ∈ gwIsoPa_W a₀, ‖a‖ < gwIsoKP_a1 A hF) ∧
        gwIsoPr_RevSeq om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0 ha1 ∧
        gwIsoPr_MixedV1 om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0
          ha1 ∧
        Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
          ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
            (nodeWeights_spec.2.2 0) hβ ha0 ha1))) ∧
      (∃ (a₀ : ℂ) (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
        (∃ a ∈ gwIsoPa_W a₀, ‖a‖ = gwIsoKP_a1 A hF) ∧
        ¬ gwIsoPr_RevSeq om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0
          ha1 ∧
        gwIsoPr_MixedV1 om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0
          ha1 ∧
        Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
          ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
            (nodeWeights_spec.2.2 0) hβ ha0 ha1))) := by
  obtain ⟨A, S, j, hD, hS, hF, -, -, -, -⟩ := gwIsoPairProp_witness om hβ
  refine ⟨A, S, j, hD, hS, hF, ?_, ?_⟩
  · obtain ⟨a₀, ha0, ha1, hexp⟩ := gwIsoQR_exists_a0 hF
    have hsub := gwIsoQR_W_sub hF hexp
    exact ⟨a₀, ha0, ha1, hsub,
      gwIsoQR_revSeq_of_sub om S j hD hS hF _ _ hβ ha0 ha1 hsub,
      gwIsoQR_mixedV1 om S j hD hS hF _ _ hβ ha0 ha1,
      gwIsoQR_trans_nonempty om S j hD hS hF _ _ hβ ha0 ha1⟩
  · obtain ⟨a₀, ha0, ha1, a, haW, haa⟩ := gwIsoQR_exists_edge hF
    exact ⟨a₀, ha0, ha1, ⟨a, haW, haa⟩,
      gwIsoQR_not_revSeq om S j hD hS hF _ _ hβ ha0 ha1 haW haa,
      gwIsoQR_mixedV1 om S j hD hS hF _ _ hβ ha0 ha1,
      gwIsoQR_trans_nonempty om S j hD hS hF _ _ hβ ha0 ha1⟩

end Witness

end GWMemoir
