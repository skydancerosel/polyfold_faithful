import GWMemoir.GwIsoPairPropSelf
import GWMemoir.GwIsoMixAJoint

/-!
# Properness (v1) for the mixed pairs of `{Ψ, Ψ'}`: the boundary of `W` and the continuity of
# the transition maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 3.13 and 3.22,
read against the 2021 book, Definition 19.4.1 (v1) (p. 879), for the family
`F = {Ψ = gwIsoLF_unif, Ψ' = gwIsoO_unif}` on `gwIsoPb_cat` (`GWMemoir.GwIsoPairLCat`).

By `gwIsoPr_theorem_3_22_iff_mixed`, Theorem 3.22 for this family is the pair of sequence
conditions `gwIsoPr_MixedV1` (for `(Ψ, Ψ')`) and `gwIsoPr_MixedV1Inv` (for `(Ψ', Ψ)`, read on
`M(Ψ, Ψ')` by inversion).  The elements of `M(Ψ, Ψ')` are the pairs `((a, v), (b, w))` with
`a ∈ W` and `(b, w) = (τ̃(a) - τ₀, w(a, v))` or `(τ̃(a) - τ₀, R w(a, v))`
(`gwIsoPb_transSet_FO`, with `D = W × H^{3,δ₀}_c` by `gwIsoMix_D_eq`).

* **`gwIsoPr_W_boundary`** (the boundary condition on `W`): if `a_k ∈ W`, `a_k → a` with
  `|a| < 1/2`, and eventually `|τ̃(a_k) - τ₀| ≤ r < 1/4`, then `a ∈ W`.  The length
  `R(a_k) = e^{1/|a_k|} - e` stays bounded, so `a ≠ 0`; `|arg(a_k/a₀)| < π/2`, so `a` is off
  the slit of `V`; and `τ̃` is continuous on `V`.
* `gwIsoPr_RevSeq` (the reverse sequence condition): for `(a_k, v_k) ∈ O` with `a_k ∈ W`,
  `a_k → a ∈ W` and `w(a_k, v_k)` convergent, a subsequence of `(a_k, v_k)` converges in `O`.
  This is the sequential form of the continuity of `(a, w) ↦ v`.
* **`gwIsoPr_mixedV1_of_revSeq`**: the reverse sequence condition gives `gwIsoPr_MixedV1`, with
  `U(o) = {|a| < (|a(o)| + 1/2)/2}`.
* **`gwIsoPr_mixedV1Inv_of_continuousOn`**: the joint continuity of `(a, v) ↦ w(a, v)` on
  `W × H^{3,δ₀}_c` gives `gwIsoPr_MixedV1Inv`, with `U'(o') = {|b| < (|b(o')| + 1/4)/2}`.
* **`gwIsoPr_theorem_3_22_partial`**, **`gwIsoPr_polyfold_partial`**: the two continuity
  conditions give Theorem 3.22 for every transition data and, for `E ≠ 0`, the polyfold
  structure on the orbit space, with (ZHOU), effective.
* `gwIsoPairProp_witness`: the standing hypotheses are satisfiable, and for them (v1) holds
  for `(Ψ, Ψ)` and `(Ψ', Ψ')` and `M(Ψ, Ψ')` is not empty.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The boundary condition on `W` -/

section Boundary

/-- The imaginary part of `τ̃(a) - τ₀` is `-arg(a/a₀)/2π`. -/
lemma gwIsoPr_shape_im {a₀ : ℂ} (ha0 : a₀ ≠ 0) (a : ℂ) :
    (gwIsoPa_shape a₀ a).im = -(Complex.arg (a / a₀) / (2 * Real.pi)) := by
  rw [gwIsoPa_shape_im]
  simp [gwIsoPa_theta, div_self ha0]

/-- **The boundary condition on `W`**: if `a_k ∈ W`, `a_k → a` with `|a| < 1/2`, and eventually
`|τ̃(a_k) - τ₀| ≤ r` for some `r < 1/4`, then `a ∈ W`.  The limit is not `0`, since
`R(a_k) = e^{1/|a_k|} - e` stays below `R(a₀) + 1/4`; it is off the slit of `V`, since
`|arg(a_k/a₀)| < π/2`; and `τ̃` is continuous on `V`. -/
theorem gwIsoPr_W_boundary {a₀ : ℂ} (ha0 : a₀ ≠ 0) {a : ℕ → ℂ} {a' : ℂ} {r : ℝ}
    (hW : ∀ k, a k ∈ gwIsoPa_W a₀) (ha : Tendsto a atTop (𝓝 a')) (ha' : ‖a'‖ < 1 / 2)
    (hr : r < 1 / 4) (hb : ∀ᶠ k in atTop, ‖gwIsoPa_shape a₀ (a k)‖ ≤ r) :
    a' ∈ gwIsoPa_W a₀ := by
  have hne : a' ≠ 0 := by
    rintro rfl
    have hpos : Tendsto (fun k => ‖a k‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa [Function.comp_def] using (continuous_norm.tendsto (0 : ℂ)).comp ha
      · exact norm_pos_iff.2 (gwIsoPa_W_ne (hW k))
    have hinf : Tendsto (fun k => Real.exp ‖a k‖⁻¹) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp hpos)
    obtain ⟨k, hk⟩ := (hinf.eventually_gt_atTop (glLength a₀ + 1 / 4 + Real.exp 1)).exists
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hW k).2.2.le)).2
    rw [gwIsoPa_shape_re] at h1
    change Real.exp ‖a k‖⁻¹ - Real.exp 1 - glLength a₀ ≤ 1 / 4 at h1
    linarith
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hre : ∀ k, 0 ≤ (a k / a₀).re := fun k => by
    have him := (Complex.abs_im_le_norm _).trans_lt (hW k).2.2
    rw [gwIsoPr_shape_im ha0, abs_neg, abs_div, abs_of_pos hpi, div_lt_iff₀ hpi] at him
    have harg : |Complex.arg (a k / a₀)| < Real.pi / 2 := by linarith
    rcases Complex.abs_arg_lt_pi_div_two_iff.1 harg with h | h
    · exact h.le
    · rw [h, Complex.zero_re]
  have hre' : 0 ≤ (a' / a₀).re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (ha.div_const a₀))
      (Eventually.of_forall hre)
  have hV : a' ∈ gwIsoPa_V a₀ := by
    change a' / a₀ ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    rcases hre'.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr fun him => div_ne_zero hne ha0 (Complex.ext ?_ ?_)
      · exact h.symm.trans Complex.zero_re.symm
      · exact him.trans Complex.zero_im.symm
  have hc : ContinuousAt (gwIsoPa_shape a₀) a' :=
    (gwIsoPa_shape_continuousOn a₀).continuousAt ((gwIsoPa_isOpen_V a₀).mem_nhds hV)
  have hlim := (continuous_norm.tendsto _).comp (hc.tendsto.comp ha)
  have hle : ‖gwIsoPa_shape a₀ a'‖ ≤ r := le_of_tendsto hlim hb
  exact ⟨hV, ha', hle.trans_lt hr⟩

end Boundary

/-! ## 2. The two mixed conditions -/

section Mixed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "CP" => gwIsoPb_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "HB" => gwIsoPb_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ACT" => gwIso_actG A S δ h0 hmono
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "TM" => gwIsoPb_tmap S j hD hF hβ ha0 ha1

/-- **The reverse sequence condition**, the sequential form of the continuity of the reverse
transition `(a, w) ↦ v`: for points `(a_k, v_k)` of `O` with `a_k ∈ W`, `a_k → a ∈ W` and
`w(a_k, v_k)` convergent, a subsequence of `(a_k, v_k)` converges in `O`. -/
def gwIsoPr_RevSeq : Prop :=
  ∀ (q : ℕ → (ΨF).O) (a : ℂ) (w : SE 0), a ∈ gwIsoPa_W a₀ →
    (∀ k, (q k).down.1.1 ∈ gwIsoPa_W a₀) → Tendsto (fun k => (q k).down.1.1) atTop (𝓝 a) →
    Tendsto (fun k => WW (q k).down.1) atTop (𝓝 w) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q₀ : (ΨF).O, Tendsto (q ∘ φ) atTop (𝓝 q₀)

lemma gwIsoPr_isInducingF : Topology.IsInducing fun q : (ΨF).O => q.down.1 :=
  Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing

lemma gwIsoPr_isInducingO : Topology.IsInducing fun q : (ΨO).O => q.down.1 :=
  Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing

/-- An element of `M(Ψ, Ψ')`: its source has `a ≠ 0`, `a ∈ W`, `(a, v) ∈ D`, and its target is
`(τ̃(a) - τ₀, w(a, v))` or `(τ̃(a) - τ₀, R w(a, v))`. -/
lemma gwIsoPr_graph (e : (ΨF).Trans (ΨO)) :
    e.src.down.1.1 ≠ 0 ∧ e.src.down.1.1 ∈ gwIsoPa_W a₀ ∧
      e.src.down.1 ∈ gwIsoPb_D S j hD hF hβ ha0 ha1 ∧
      (e.tgt.down.1 = TM e.src.down.1 ∨
        e.tgt.down.1 = Prod.map id (ACT (Multiplicative.ofAdd 1) 0) (TM e.src.down.1)) :=
  (Set.ext_iff.1 (gwIsoPb_transSet_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1) (e.src, e.tgt)).1
    ⟨e, rfl, rfl⟩

/-- An element of `M(Ψ, Ψ')` with given source and target, for a source with `a ∈ W`. -/
lemma gwIsoPr_trans_of (q : (ΨF).O) (q' : (ΨO).O) (hW : q.down.1.1 ∈ gwIsoPa_W a₀)
    (h : q'.down.1 = TM q.down.1 ∨
      q'.down.1 = Prod.map id (ACT (Multiplicative.ofAdd 1) 0) (TM q.down.1)) :
    ∃ m : (ΨF).Trans (ΨO), m.src = q ∧ m.tgt = q' :=
  (Set.ext_iff.1 (gwIsoPb_transSet_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1) (q, q')).2
    ⟨gwIsoPa_W_ne hW, hW, gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hW _, h⟩

/-- The point `(τ̃(a) - τ₀, w(a, v))` of `O'`, for a point `(a, v)` of `O` with `a ∈ W`. -/
def gwIsoPr_tgtPt (q : (ΨF).O) (hW : q.down.1.1 ∈ gwIsoPa_W a₀) : (ΨO).O :=
  ULift.up ⟨TM q.down.1, hW.2.2,
    (gwIsoPb_w_spec S j hD hF hβ ha0 ha1
      (gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hW q.down.1.2)).choose_spec.1⟩

/-- The point `(τ̃(a) - τ₀, R w(a, v))` of `O'`. -/
def gwIsoPr_tgtPtR (q : (ΨF).O) (hW : q.down.1.1 ∈ gwIsoPa_W a₀) : (ΨO).O :=
  ULift.up (gwIsoIU_act S j hD hF hδ0 hβ ha1 (Multiplicative.ofAdd 1)
    (gwIsoPr_tgtPt om S j hD hS hF hδ0 hδ hβ ha0 ha1 q hW).down)

/-- **`gwIsoPr_MixedV1` from the reverse sequence condition**, with `U(o)` the set of points of
`O` with `|a| < (|a(o)| + 1/2)/2`.  Along a subsequence the twist by `R` is constant, so the
shapes `τ̃(a_k) - τ₀` and the sections `w(a_k, v_k)` converge; the `a_k` converge along a
further subsequence in the closed disc, to a point of `W` by the boundary condition; the
reverse sequence condition gives the limit `(a, v)` in `O`, and it is the source of the element
`((a, v), (τ̃(a) - τ₀, w(a, v)))` of `M(Ψ, Ψ')`. -/
theorem gwIsoPr_mixedV1_of_revSeq (hrev : gwIsoPr_RevSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    gwIsoPr_MixedV1 om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
  intro o
  have ho : ‖o.down.1.1‖ < 1 / 2 := gwIsoLG_core_lt S j hD hF hδ0 hβ o.down.2
  set r : ℝ := (‖o.down.1.1‖ + 1 / 2) / 2 with hr
  have hr2 : r < 1 / 2 := by rw [hr]; linarith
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
  have ha'2 : ‖a'‖ < 1 / 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at ha'r
    linarith
  have hb4 : ‖p.down.1.1‖ < 1 / 4 := p.down.2.1
  have hW' : a' ∈ gwIsoPa_W a₀ := by
    refine gwIsoPr_W_boundary ha0 (fun k => (hgr _).2.1) ha ha'2
      (r := (‖p.down.1.1‖ + 1 / 4) / 2) (by linarith) ?_
    have := (continuous_norm.tendsto _).comp (hsh.comp hφ₂.tendsto_atTop)
    exact (this.eventually (gt_mem_nhds (by linarith :
      ‖p.down.1.1‖ < (‖p.down.1.1‖ + 1 / 4) / 2))).mono fun k hk => hk.le
  obtain ⟨φ₃, hφ₃, q₀, hq₀⟩ := hrev (fun k => (e (φ₁ (φ₂ k))).src) a' w' hW'
    (fun k => (hgr _).2.1) ha (hw.comp hφ₂.tendsto_atTop)
  have hq₀a : q₀.down.1.1 = a' :=
    tendsto_nhds_unique ((hcF.tendsto q₀).comp hq₀) (ha.comp hφ₃.tendsto_atTop)
  have hW₀ : q₀.down.1.1 ∈ gwIsoPa_W a₀ := hq₀a ▸ hW'
  obtain ⟨m, hm, -⟩ := gwIsoPr_trans_of om S j hD hS hF hδ0 hδ hβ ha0 ha1 q₀
    (gwIsoPr_tgtPt om S j hD hS hF hδ0 hδ hβ ha0 ha1 q₀ hW₀) hW₀ (Or.inl rfl)
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), m, ?_⟩
  rw [hm]
  exact hq₀

/-- **`gwIsoPr_MixedV1Inv` from the joint continuity of `(a, v) ↦ w(a, v)` on
`W × H^{3,δ₀}_c`**, with `U'(o')` the set of points of `O'` with `|b| < (|b(o')| + 1/4)/2`.
The sources `(a_k, v_k)` converge to `(a, v) ∈ O`; the shapes `τ̃(a_k) - τ₀` are the first
coordinates of the targets, so `a ∈ W` by the boundary condition; along a subsequence the twist
by `R` is constant, and the targets converge to `(τ̃(a) - τ₀, w(a, v))` or to
`(τ̃(a) - τ₀, R w(a, v))`, the targets of elements of `M(Ψ, Ψ')`. -/
theorem gwIsoPr_mixedV1Inv_of_continuousOn
    (hc : ContinuousOn (WW) (gwIsoPa_W a₀ ×ˢ univ)) :
    gwIsoPr_MixedV1Inv om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
  intro o'
  have ho : ‖o'.down.1.1‖ < 1 / 4 := o'.down.2.1
  set r : ℝ := (‖o'.down.1.1‖ + 1 / 4) / 2 with hr
  have hiF := gwIsoPr_isInducingF om S j hD hS hF hδ0 hδ hβ ha0 ha1
  have hiO := gwIsoPr_isInducingO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  refine ⟨{q' | ‖q'.down.1.1‖ < r},
    isOpen_lt (continuous_norm.comp (continuous_fst.comp hiO.continuous)) continuous_const,
    show ‖o'.down.1.1‖ < r by rw [hr]; linarith, ?_⟩
  intro e he p hp
  have hgr := fun k => gwIsoPr_graph om S j hD hS hF hδ0 hδ hβ ha0 ha1 (e k)
  have hsrc : Tendsto (fun k => (e k).src.down.1) atTop (𝓝 p.down.1) :=
    (hiF.continuous.tendsto p).comp hp
  have ha := (continuous_fst.tendsto _).comp hsrc
  have hsh : ∀ k, gwIsoPa_shape a₀ (e k).src.down.1.1 = (e k).tgt.down.1.1 := fun k => by
    rcases (hgr k).2.2.2 with h | h <;> rw [h] <;> rfl
  have hW' : p.down.1.1 ∈ gwIsoPa_W a₀ :=
    gwIsoPr_W_boundary ha0 (fun k => (hgr k).2.1) ha (gwIsoLG_core_lt S j hD hF hδ0 hβ p.down.2)
      (r := r) (by rw [hr]; linarith) (Eventually.of_forall fun k => by rw [hsh k]; exact (he k).le)
  have hwc : ContinuousAt (WW) p.down.1 :=
    hc.continuousAt (((gwIsoPa_isOpen_W a₀).prod isOpen_univ).mem_nhds ⟨hW', mem_univ _⟩)
  have hshc : ContinuousAt (gwIsoPa_shape a₀) p.down.1.1 :=
    (gwIsoPa_shape_continuousOn a₀).continuousAt ((gwIsoPa_isOpen_V a₀).mem_nhds hW'.1)
  have htm : Tendsto (fun k => TM (e k).src.down.1) atTop (𝓝 (TM p.down.1)) :=
    (hshc.tendsto.comp ha).prodMk_nhds (hwc.tendsto.comp hsrc)
  rcases Filter.frequently_or_distrib.1
    ((Eventually.of_forall (f := atTop) fun k => (hgr k).2.2.2).frequently) with h | h
  · obtain ⟨φ, hφ, hφh⟩ := Filter.extraction_of_frequently_atTop h
    obtain ⟨m, -, hm⟩ := gwIsoPr_trans_of om S j hD hS hF hδ0 hδ hβ ha0 ha1 p
      (gwIsoPr_tgtPt om S j hD hS hF hδ0 hδ hβ ha0 ha1 p hW') hW' (Or.inl rfl)
    refine ⟨φ, hφ, m, ?_⟩
    rw [hm, hiO.tendsto_nhds_iff]
    exact (htm.comp hφ.tendsto_atTop).congr fun k => (hφh k).symm
  · obtain ⟨φ, hφ, hφh⟩ := Filter.extraction_of_frequently_atTop h
    obtain ⟨m, -, hm⟩ := gwIsoPr_trans_of om S j hD hS hF hδ0 hδ hβ ha0 ha1 p
      (gwIsoPr_tgtPtR om S j hD hS hF hδ0 hδ hβ ha0 ha1 p hW') hW' (Or.inr rfl)
    refine ⟨φ, hφ, m, ?_⟩
    rw [hm, hiO.tendsto_nhds_iff]
    have hR : Continuous (Prod.map id (ACT (Multiplicative.ofAdd 1) 0) :
        ℂ × SE 0 → ℂ × SE 0) :=
      continuous_id.prodMap (ACT (Multiplicative.ofAdd 1) 0).continuous
    exact ((hR.tendsto _).comp (htm.comp hφ.tendsto_atTop)).congr fun k => (hφh k).symm

/-- **Theorem 3.22 for `{Ψ, Ψ'}`, partial**, for every transition data: from the reverse
sequence condition (continuity of `(a, w) ↦ v`) and the joint continuity of `(a, v) ↦ w(a, v)`
on `W × H^{3,δ₀}_c`.  The self pairs and the boundary of `W` need no condition. -/
theorem gwIsoPr_theorem_3_22_partial
    (hrev : gwIsoPr_RevSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (hc : ContinuousOn (WW) (gwIsoPa_W a₀ ×ˢ univ)) (T : (UP).TransitionData) :
    Theorem_3_22 (UP) T :=
  gwIsoPr_theorem_3_22_of_mixed om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (gwIsoPr_mixedV1_of_revSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1 hrev)
    (gwIsoPr_mixedV1Inv_of_continuousOn om S j hD hS hF hδ0 hδ hβ ha0 ha1 hc) T

/-- **The polyfold structure on the orbit space of `{Ψ, Ψ'}`, partial**, for `E ≠ 0` and every
transition data: under the two continuity conditions the orbit space is metrizable, with
(ZHOU), effective, with its polyfold class. -/
theorem gwIsoPr_polyfold_partial [Nontrivial E]
    (hrev : gwIsoPr_RevSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (hc : ContinuousOn (WW) (gwIsoPa_W a₀ ×ˢ univ)) (T : (UP).TransitionData) :
    ∃ (hm : @MetrizableSpace (CP).OrbitSpace ((basicOf (UP) T).natTop (HB))),
      (basicOf (UP) T).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (UP) T).toGCTOfMetrizable (HB)
        hm).toGroupoidStr.OrbitSpace) :=
  gwIsoPr_polyfold_of_theorem_3_22 om S j hD hS hF hδ0 hδ hβ ha0 ha1 T
    (gwIsoPr_theorem_3_22_partial om S j hD hS hF hδ0 hδ hβ ha0 ha1 hrev hc T)

end Mixed

/-! ## 3. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every `E ≠ 0`, every symplectic form and every cut-off there are an atlas,
an `R`-symmetry, a neck, weights and `a₀ ≠ 0` with all standing hypotheses; for them (v1) holds
for `(Ψ, Ψ)` and `(Ψ', Ψ')` for every transition data, and `M(Ψ, Ψ')` is not empty, so the
two mixed conditions are not vacuous. -/
theorem gwIsoPairProp_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1)) ∧
      ∀ T : (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0
          ha1).TransitionData,
        gwIsoPr_PairV1 (basicOf _ T) (gwIsoPb_unifF om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1) (gwIsoPb_unifF om S j hD hS hF
          nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0 ha1) ∧
        gwIsoPr_PairV1 (basicOf _ T) (gwIsoPb_unifO om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1) (gwIsoPb_unifO om S j hD hS hF
          nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0 ha1) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -, hne, -⟩ := gwIsoPairRed_witness om hβ
  exact ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, hne, fun T =>
    ⟨gwIsoPr_pairV1_FF om S j hD hS hF _ _ hβ ha0 ha1 T,
      gwIsoPr_pairV1_OO om S j hD hS hF _ _ hβ ha0 ha1 T⟩⟩

end Witness

end GWMemoir
