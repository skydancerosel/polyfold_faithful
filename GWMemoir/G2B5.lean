import GWMemoir.G2B4
import GWMemoir.G1XA5
import GWMemoir.TorusModelCharts
import GWMemoir.Index46FBridge

/-!
# `∂̄_J` on the tori of shape `τ`: the family and the section over `{Re τ > 0} × Y`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118), 4.25 (p. 121), for the section `(τ, w) ↦ D_τ w` of the trivial bundle
with fibre `Z` over the open set `{Re τ > 0} × Y` of `ℂ ⊕ Y`.  The sc-spaces `Y`, `Z` have the
levels `H^{3+m}`, `H^{2+m}` of maps `S¹ × S¹ → E` (`GWMemoir.G2bRd`); no filling is needed.

* **`g2b_estimate_loc`**: the elliptic estimate for `D_τ` on level `m`, with one constant for all
  `τ` near `τ₀`.
* `g2b_parFamCompact`, **`g2b_PFam`**: the family `p ↦ D_{τ₀+p}` over the disc `|p| < Re τ₀`.
* **`g2b_germ_props`**: Propositions 4.7, 4.8, 4.23, 4.25 for `(p, w) ↦ D_{τ₀+p}(w₀ + w)` at a
  smooth point `(τ₀, w₀)`, of index `2`.
* `g2b_dom`, `g2b_sec`: the open set and the section; **`g2b_prop_4_7_section`**,
  **`g2b_chartProps`**, **`g2b_fillerIndex`** (index `2`), **`g2b_isScFredholmSectionTame`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x)

/-! ## 1. The estimate near `τ₀` and the family over a disc -/

lemma g2b_re_pos {τ₀ p : ℂ} (hp : ‖p‖ < τ₀.re) : 0 < (τ₀ + p).re := by
  have h := (abs_le.1 ((Complex.abs_re_le_norm p).trans hp.le)).1
  have h' : |p.re| < τ₀.re := (Complex.abs_re_le_norm p).trans_lt hp
  rw [Complex.add_re]; linarith [(abs_lt.1 h').1]

include hJ in
/-- **The elliptic estimate with one constant for all `τ` near `τ₀`**, on every level. -/
theorem g2b_estimate_loc {τ₀ : ℂ} (hτ : 0 < τ₀.re) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝 τ₀,
    ∀ y : Y m, ‖y‖ ≤ K * (‖g2b_incl hY hZ m y‖ + ‖g2b_op hY hZ J τ m y‖) := by
  obtain ⟨K, hK0, hK⟩ := g2b_estimate hτ hY hZ J hJ m
  refine ⟨2 * K, by positivity, ?_⟩
  have hc := (g2b_op_continuousAt hY hZ J hτ m)
  have hε : (0 : ℝ) < 1 / (2 * (K + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 hc _ hε] with τ h y
  rw [dist_eq_norm] at h
  have h1 := (g2b_op hY hZ J τ m - g2b_op hY hZ J τ₀ m).le_of_opNorm_le h.le y
  rw [sub_apply] at h1
  have h2 : ‖g2b_op hY hZ J τ₀ m y‖ ≤ ‖g2b_op hY hZ J τ m y‖ + 1 / (2 * (K + 1)) * ‖y‖ := by
    have := norm_sub_le (g2b_op hY hZ J τ m y) (g2b_op hY hZ J τ m y - g2b_op hY hZ J τ₀ m y)
    rw [sub_sub_cancel] at this
    linarith
  have h3 : K * (1 / (2 * (K + 1)) * ‖y‖) ≤ 1 / 2 * ‖y‖ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h4 := (hK y).trans (mul_le_mul_of_nonneg_left (add_le_add_right h2 _) hK0)
  nlinarith [h4, h3]

include hJ in
/-- **The compactness of the family** along `τ_j → τ₀`, on every level. -/
theorem g2b_exists_subseq {τ₀ : ℂ} (hτ : 0 < τ₀.re) {m : ℕ} {a : ℕ → ℂ} {h : ℕ → Y m}
    {y : ℕ → Z m} {z : ℕ → Z (m + 1)} (ha : Tendsto a atTop (𝓝 τ₀))
    (hh : ∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) (hD : ∀ j, g2b_op hY hZ J (a j) m (h j) = y j + Z.incl m (z j))
    (hy : Tendsto y atTop (𝓝 0)) (hz : ∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) :
    ∃ (h₀ : Y m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  obtain ⟨M, hM⟩ := hh
  obtain ⟨M', hM'⟩ := hz
  obtain ⟨b, -, φ, hφ, hb⟩ := ((g2b_incl_compact hY hZ m).isCompact_closure_image_closedBall
    M).tendsto_subseq (x := fun j => g2b_incl hY hZ m (h j))
    fun j => subset_closure ⟨h j, by simpa using hM j, rfl⟩
  obtain ⟨c, -, ψ, hψ, hc⟩ := ((Z.incl_isCompactOperator m).isCompact_closure_image_closedBall
    M').tendsto_subseq (x := fun j => Z.incl m (z (φ j)))
    fun j => subset_closure ⟨z (φ j), by simpa using hM' (φ j), rfl⟩
  obtain ⟨K, hK0, hK⟩ := g2b_estimate hτ hY hZ J hJ m
  have hθ := (hφ.comp hψ).tendsto_atTop
  set θ := φ ∘ ψ
  have h1 : Tendsto (fun j => g2b_incl hY hZ m (h (θ j))) atTop (𝓝 b) :=
    hb.comp hψ.tendsto_atTop
  have h2 : Tendsto (fun j => g2b_op hY hZ J (a (θ j)) m (h (θ j))) atTop (𝓝 (0 + c)) :=
    ((hy.comp hθ).add hc).congr fun j => (hD (θ j)).symm
  have hdiff : Tendsto (fun j => (g2b_op hY hZ J τ₀ m - g2b_op hY hZ J (a (θ j)) m) (h (θ j)))
      atTop (𝓝 0) := by
    have hn : Tendsto (fun j => ‖g2b_op hY hZ J τ₀ m - g2b_op hY hZ J (a (θ j)) m‖ * M) atTop
        (𝓝 0) := by
      have := (((g2b_op_continuousAt hY hZ J hτ m).tendsto.comp (ha.comp hθ)).const_sub
        (g2b_op hY hZ J τ₀ m)).norm.mul_const M
      simpa using this
    exact squeeze_zero_norm (fun j => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))) hn
  have h3 : Tendsto (fun j => g2b_op hY hZ J τ₀ m (h (θ j))) atTop (𝓝 (0 + c + 0)) :=
    (h2.add hdiff).congr fun j => by rw [sub_apply]; abel
  obtain ⟨x, hx1, hx2⟩ := g2b_closed hτ hY hZ J hJ h1 h3
  refine ⟨x, θ, hφ.comp hψ, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 : Tendsto (fun j => K * (‖g2b_incl hY hZ m (h (θ j)) - b‖ +
      ‖g2b_op hY hZ J τ₀ m (h (θ j)) - (0 + c + 0)‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 h1).add
      (tendsto_iff_norm_sub_tendsto_zero.1 h3)).const_mul K
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h4
  have := hK (h (θ j) - x)
  rwa [map_sub, map_sub, hx1, hx2] at this

include hJ in
/-- The compactness property of Proposition 4.23 (3) for `p ↦ D_{τ₀+p}`, `|p| < Re τ₀`. -/
theorem g2b_parFamCompact (τ₀ : ℂ) :
    ParFamCompact (fun p : ℂ => g2b_op hY hZ J (τ₀ + p)) τ₀.re :=
  fun _ hp₀ _ _ _ _ _ _ ha hh hD hy hz =>
    g2b_exists_subseq hY hZ J hJ (g2b_re_pos hp₀) (ha.const_add τ₀) hh hD hy hz

/-- **The family `p ↦ D_{τ₀+p}` over the disc `|p| < Re τ₀`.** -/
def g2b_PFam (τ₀ : ℂ) : PFam ℂ Y Z τ₀.re where
  T p := g2b_op hY hZ J (τ₀ + p)
  hT _ hp := g2b_isScFredholm (g2b_re_pos hp) hY hZ J hJ
  hTs := g2b_op_isScSmooth hY hZ J τ₀ isOpen_parU fun _ hx => g2b_re_pos hx
  hTc := g2b_parFamCompact hY hZ J hJ τ₀

include hJ in
/-- **Propositions 4.7, 4.8, 4.23 and 4.25 for `(p, w) ↦ D_{τ₀+p}(w₀ + w)`** on `|p| < Re τ₀`, for
`Re τ₀ > 0` and `w₀` smooth, with index `2 = 0 + dim_ℝ ℂ` at every smooth point. -/
theorem g2b_germ_props {τ₀ : ℂ} (hτ : 0 < τ₀.re) {w₀ : Y 0} (hw : w₀ ∈ Y.smooth) :
    P1NCProps (parU ℂ Y τ₀.re) (fun x => g2b_op hY hZ J (τ₀ + x.1) 0 (w₀ + x.2))
      (parA ℂ Y) (parH ℂ Y) 2 := by
  have h := g1xaGerm_props (g2b_PFam hY hZ J hJ τ₀) (p₀ := 0) hw (d := 0)
    (fun p hp => g2b_scIndex (g2b_re_pos hp) hY hZ J hJ) (by rwa [norm_zero])
  have e : g1xaGerm (g2b_PFam hY hZ J hJ τ₀) 0 w₀ =
      fun x => g2b_op hY hZ J (τ₀ + x.1) 0 (w₀ + x.2) := by
    funext x
    change g2b_op hY hZ J (τ₀ + (0 + x.1)) 0 (w₀ + x.2) = _
    rw [zero_add]
  rw [e, norm_zero, sub_zero, Complex.finrank_real_complex] at h
  exact h

/-! ## 2. The section over `{Re τ > 0} × Y` -/

variable (Y) in
/-- **The open set `{Re τ > 0} × Y` of `ℂ ⊕ Y`.** -/
def g2b_dom : Set ((parDom ℂ Y) 0) := {x | 0 < x.1.re}

lemma g2b_isOpen_dom : IsOpen (g2b_dom Y) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)

/-- **The principal part `(τ, w) ↦ D_τ w`.** -/
def g2b_sec (x : (parDom ℂ Y) 0) : Z 0 := g2b_op hY hZ J x.1 0 x.2

/-- `(τ, w) ↦ D_τ w` is sc-smooth on `{Re τ > 0} × Y`. -/
theorem g2b_sec_isScSmooth : IsScSmooth (g2b_dom Y) (g2b_sec hY hZ J) := by
  have h := g2b_op_isScSmooth hY hZ J 0 (U := g2b_dom Y) g2b_isOpen_dom
    fun x hx => by rw [zero_add]; exact hx
  simp only [zero_add] at h
  exact h

include hJ in
/-- **Proposition 4.7 for `(τ, w) ↦ D_τ w`** in coordinates: sc-smooth and regularizing. -/
theorem g2b_prop_4_7 : Prop_4_7 (g2b_dom Y) (g2b_sec hY hZ J) := by
  refine ⟨g2b_sec_isScSmooth hY hZ J, fun m x hx hfx => ?_⟩
  rw [ScBanach.mem_lvlSet, parDom_toBase] at hx
  rw [parDom_toBase] at hfx
  obtain ⟨y, hy⟩ := (g2b_isRegularizing hx hY hZ J hJ) (m + 1) (Y.toBase m x.2) hfx
  exact ⟨((x.1, y) : (parDom ℂ Y) (m + 1)), by rw [parDom_toBase, parDom_toBase, hy]⟩

/-- The fibres of `({Re τ > 0} × Y) ◁ Z` with the vector space structure of `Z₀`. -/
instance g2b_instAdd (x : g2b_dom Y) :
    AddCommGroup (LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {x}) :=
  (LocalBundle.fibEquiv x).addCommGroup

/-- The fibres of `({Re τ > 0} × Y) ◁ Z` with the vector space structure of `Z₀`. -/
instance g2b_instMod (x : g2b_dom Y) :
    Module ℝ (LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {x}) :=
  (LocalBundle.fibEquiv x).module ℝ

variable (u₀ : g2b_dom Y)

include hJ in
/-- **Memoir Proposition 4.7 for the section `(τ, w) ↦ ((τ, w), D_τ w)`** over `{Re τ > 0} × Y`. -/
theorem g2b_prop_4_7_section :
    Prop_4_7_section (LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀)
      (LocalBundle.sec (g2b_sec hY hZ J)) := by
  have hU := relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))
  have h47 := g2b_prop_4_7 hY hZ J hJ
  refine ⟨LocalBundle.isScSmoothSection_sec hU u₀ h47.1, fun m x hx hfx => ?_⟩
  rw [LocalBundle.mem_levelSet_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  have h2 := ((LocalBundle.mem_doubleLevel_iff hU u₀).1 hfx).2
  have hyU : y ∈ (parDom ℂ Y).lvlSet (g2b_dom Y) m := by
    change (parDom ℂ Y).toBase m y ∈ g2b_dom Y; rw [hy]; exact x.2
  have h3 := h47.2 m y hyU (by rw [hy]; exact h2)
  rwa [hy] at h3

/-- A smooth point `(τ₀, w₀)` of `{Re τ > 0} × Y` is a smooth point of `ℂ ⊕ Y`. -/
lemma g2b_smooth_of (x : g2b_dom Y)
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen g2b_isOpen_dom) u₀).smoothSet) :
    (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth :=
  (LocalBundle.mem_smoothSet_iff (relOpen_of_isOpen g2b_isOpen_dom) u₀).1 hx

/-- The chart `v = (τ, w) - (τ₀, w₀)` centred at a smooth point. -/
abbrev g2b_chart0 (Z : ScBanach) {x : g2b_dom Y}
    (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth) :=
  LocalBundle.centred (F := Z) (relOpen_of_isOpen g2b_isOpen_dom) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he

variable {x : g2b_dom Y} (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth)

lemma g2b_chart0_maps : MapsTo (StrongRetr.r (g2b_chart0 u₀ Z he).R)
    ((g2b_chart0 u₀ Z he).U ∩ parU ℂ Y x.1.1.re) (parU ℂ Y x.1.1.re) := by
  intro v hv
  have h : StrongRetr.r (g2b_chart0 u₀ Z he).R v = v :=
    congrArg Prod.fst (LocalBundle.centred_R_apply (relOpen_of_isOpen g2b_isOpen_dom) u₀
      (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he (v, 0))
  rw [h]; exact hv.2

/-- **The chart centred at a smooth point `(τ₀, w₀)`, over `|τ − τ₀| < Re τ₀`.** -/
def g2b_chart (Z : ScBanach) {x : g2b_dom Y} (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth) :
    StrongBundleChart (LocalBundle.basePolyfold (relOpen_of_isOpen g2b_isOpen_dom) u₀)
      (LocalBundle.proj (U := g2b_dom Y) (F := Z)) :=
  (g2b_chart0 u₀ Z he).shrink (W := parU ℂ Y x.1.1.re) isOpen_parU (g2b_chart0_maps u₀ he)

lemma g2b_chart_U : (g2b_chart u₀ Z he).U = parU ℂ Y x.1.1.re := by
  refine inter_eq_right.2 fun v hv => ?_
  refine ⟨⟨?_, fun i => i.elim0⟩, fun i => i.elim0⟩
  change 0 < (v.1 + x.1.1).re
  rw [add_comm]; exact g2b_re_pos hv

lemma g2b_chart_zero : (0 : (parDom ℂ Y) 0) ∈ (g2b_chart u₀ Z he).U := by
  rw [g2b_chart_U]
  change ‖(0 : ℂ)‖ < _
  rw [norm_zero]; exact x.2

lemma g2b_chart_isChart :
    (LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀).IsChart
      (g2b_chart u₀ Z he) :=
  (LocalBundle.isChart_centred (relOpen_of_isOpen g2b_isOpen_dom) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he).shrink isOpen_parU (g2b_chart0_maps u₀ he)

lemma g2b_chart_self : (g2b_chart u₀ Z he).φ x = 0 :=
  LocalBundle.centred_apply_self (F := Z) (relOpen_of_isOpen g2b_isOpen_dom) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he rfl

lemma g2b_chart_mem : x ∈ (g2b_chart u₀ Z he).φ.source := by
  refine ⟨LocalBundle.mem_centred_source (F := Z) (relOpen_of_isOpen g2b_isOpen_dom) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he rfl, ?_⟩
  change (g2b_chart0 u₀ Z he).φ x ∈ parU ℂ Y x.1.1.re
  rw [LocalBundle.centred_apply_self (F := Z) (relOpen_of_isOpen g2b_isOpen_dom) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he rfl]
  change ‖(0 : ℂ)‖ < _
  rw [norm_zero]; exact x.2

/-- The section in the chart centred at `(τ₀, w₀)`: `(p, w) ↦ D_{τ₀+p}(w₀ + w)`. -/
def g2b_loc (x₀ v : (parDom ℂ Y) 0) : Z 0 := g2b_op hY hZ J (x₀.1 + v.1) 0 (x₀.2 + v.2)

lemma g2b_chart_principal {v : (parDom ℂ Y) 0} (hv : v ∈ (g2b_chart u₀ Z he).U) :
    (g2b_chart u₀ Z he).principal (LocalBundle.sec (g2b_sec hY hZ J)) v =
      g2b_loc hY hZ J x v := by
  refine (LocalBundle.principal_centred (relOpen_of_isOpen g2b_isOpen_dom) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he (g2b_sec hY hZ J) hv.1).trans ?_
  change g2b_op hY hZ J (v.1 + x.1.1) 0 (v.2 + x.1.2) = _
  rw [add_comm v.1, add_comm v.2]; rfl

include hJ in
/-- Propositions 4.7, 4.8, 4.23, 4.25 for the section in the chart. -/
theorem g2b_chart_props : P1NCProps (g2b_chart u₀ Z he).U (g2b_loc hY hZ J x)
    (parA ℂ Y) (parH ℂ Y) 2 := by
  rw [g2b_chart_U]
  exact g2b_germ_props hY hZ J hJ x.2 (par_snd_mem_smooth he)

include hJ in
/-- The section is its own filling in the chart. -/
theorem g2b_chart_filling : IsFilling2021 (g2b_chart u₀ Z he).relOpen
    (g2b_chart u₀ Z he).isRetraction (g2b_chart_zero u₀ he)
    ((g2b_chart u₀ Z he).principal (LocalBundle.sec (g2b_sec hY hZ J)))
    (g2b_loc hY hZ J x) := by
  obtain ⟨hgs, -⟩ := g2b_chart_props hY hZ J hJ u₀ he
  have h := isFilling2021_of_R_eq_self (g2b_chart u₀ Z he).relOpen (g2b_chart u₀ Z he).isRetraction
    (LocalBundle.centred_R_apply (F := Z) (relOpen_of_isOpen g2b_isOpen_dom) u₀
      (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he) (g2b_chart_zero u₀ he) hgs
  obtain ⟨hr, hgerm⟩ := isFilling2021_iff.1 h
  exact isFilling2021_iff.2 ⟨hr, hgerm.congr _ _ (g2b_chart_zero u₀ he)
    (fun v hv => (g2b_chart_principal hY hZ J u₀ he
      (StrongRetr.mem_U_of_mem_O (g2b_chart u₀ Z he).isRetraction hv)).symm) fun _ _ => rfl⟩

include hJ in
/-- The data of Propositions 4.7, 4.23, 4.25 in the form of `ChartProps`, with `A = ℂ ⊕ 0`,
`H = 0 ⊕ Y`, and the index of the linearization at the centre. -/
theorem g2b_germ_data {x₀ : (parDom ℂ Y) 0} (hx₀ : 0 < x₀.1.re)
    (he : x₀ ∈ (parDom ℂ Y).smooth) {U : Set ((parDom ℂ Y) 0)} (hU : U = parU ℂ Y x₀.1.re) :
    ∃ (A H : Submodule ℝ ((parDom ℂ Y) 0)) (h47 : Prop_4_7 U (g2b_loc hY hZ J x₀))
      (_ : Prop_4_23 U (g2b_loc hY hZ J x₀) A H h47.1) (_ : Prop_4_25 U (g2b_loc hY hZ J x₀) A H)
      (_ : (parDom ℂ Y).IsScSplitting A H) (_ : FiniteDimensional ℝ A)
      (B' X' : Submodule ℝ ((parDom ℂ Y) 0)) (_ : (parDom ℂ Y).IsScSplitting B' X')
      (_ : FiniteDimensional ℝ B') (_ : A ≤ B') (_ : X' ≤ H),
      LinearMap.ker (scDeriv U (g2b_loc hY hZ J x₀) 0 : (parDom ℂ Y) 0 →ₗ[ℝ] Z 0) ≤ B' ∧
        (scDeriv U (g2b_loc hY hZ J x₀) 0).IsFredholm ∧
        fredholmIndex (scDeriv U (g2b_loc hY hZ J x₀) 0) = 2 := by
  subst hU
  obtain ⟨hgs, h47, h423, h425, -, hi⟩ := g2b_germ_props hY hZ J hJ hx₀ (par_snd_mem_smooth he)
  have h01 : (0 : (parDom ℂ Y) 1) ∈ (parDom ℂ Y).lvlSet (parU ℂ Y x₀.1.re) 1 :=
    par_zero_mem_lvlSet_parU hx₀ 1
  obtain ⟨hF, hn⟩ := hi 0 h01 (parDom ℂ Y).zero_mem_smoothLvl_one
  rw [scIndex_eq_fredholmIndex, derivOpAt_zero] at hn
  have hF1 := (isScFredholm_iff.1 hF).1
  rw [derivOpAt_zero] at hF1
  obtain ⟨s⟩ := hF
  have := s.finite_K
  have hKs : s.K ≤ (parDom ℂ Y).smooth := ((parDom ℂ Y).proposition_1_1_7_iff s.K).1 s.splitE.1
  set K' : Submodule ℝ (Y 0) := s.K.map (LinearMap.snd ℝ ℂ (Y 0)) with hK'
  have hK'f : FiniteDimensional ℝ K' := by rw [hK']; infer_instance
  have hK's : K' ≤ Y.smooth := by
    rintro v ⟨p, hp, rfl⟩
    exact par_snd_mem_smooth (hKs hp)
  obtain ⟨X', hX'⟩ := Y.proposition_1_1_7 K' hK's
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ ℂ).prod K') := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : K')), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ ℂ).prod K' →ₗ[ℝ] ℂ × K')
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : Y 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have hAB : parA ℂ Y ≤ (⊤ : Submodule ℝ ℂ).prod K' := Submodule.prod_mono le_rfl bot_le
  refine ⟨parA ℂ Y, parH ℂ Y, h47, h423, h425, par_isScSplitting,
    Submodule.finiteDimensional_of_le hAB, (⊤ : Submodule ℝ ℂ).prod K',
    (⊥ : Submodule ℝ ℂ).prod X',
    IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm hX', hB, hAB,
    Submodule.prod_mono le_rfl le_top, fun p hp => ?_, hF1, hn⟩
  have hp' : derivOpAt h47.1 h01 (parDom ℂ Y).zero_mem_smoothLvl_one 0 p = 0 := by
    rw [derivOpAt_zero]; exact hp
  have hpK : p ∈ s.K := by rw [s.ker_eq]; exact hp'
  exact ⟨Submodule.mem_top, ⟨p, hpK, rfl⟩⟩

include hJ in
/-- **Propositions 4.7, 4.23, 4.25 (the chart data of `ChartProps`) for the section
`(τ, w) ↦ D_τ w` at every smooth point of `{Re τ > 0} × Y`**: the chart is centred at the point,
the section is its own filling, `A = ℂ ⊕ 0`, `H = 0 ⊕ Y`. -/
theorem g2b_chartProps (x : g2b_dom Y)
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen g2b_isOpen_dom) u₀).smoothSet) :
    ChartProps (B := LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀)
      (LocalBundle.sec (g2b_sec hY hZ J)) x := by
  have he := g2b_smooth_of u₀ x hx
  obtain ⟨A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB', hAB, hXH, hker, -, -⟩ :=
    g2b_germ_data hY hZ J hJ x.2 he (U := (g2b_chart u₀ Z he).U) (g2b_chart_U u₀ he)
  have hC : (g2b_chart u₀ Z he).φ.model.C = univ :=
    ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) _
  exact ⟨g2b_chart u₀ Z he, g2b_chart_isChart u₀ he, g2b_chart_mem u₀ he, g2b_chart_self u₀ he,
    g2b_chart_zero u₀ he, by rw [g2b_chart_U]; exact isOpen_parU, g2b_loc hY hZ J x,
    g2b_chart_filling hY hZ J hJ u₀ he, A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB', hAB,
    hXH, hker, by rw [hC, interior_univ]; exact mem_univ _⟩

include hJ in
/-- **The index of the section is `2 = dim_ℝ ℂ + ind D_τ`** at every smooth point, through the
filling in the centred chart. -/
theorem g2b_fillerIndex (x : g2b_dom Y)
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen g2b_isOpen_dom) u₀).smoothSet) :
    Index46FFillerIndex (LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀)
      (LocalBundle.sec (g2b_sec hY hZ J)) x 2 := by
  have he := g2b_smooth_of u₀ x hx
  obtain ⟨_, _, h47, -, -, -, -, _, _, -, -, -, -, -, hF, hn⟩ :=
    g2b_germ_data hY hZ J hJ x.2 he (U := (g2b_chart u₀ Z he).U) (g2b_chart_U u₀ he)
  exact ⟨g2b_chart u₀ Z he, g2b_chart_isChart u₀ he, g2b_chart_mem u₀ he, g2b_chart_self u₀ he,
    g2b_chart_zero u₀ he, g2b_loc hY hZ J x, g2b_chart_filling hY hZ J hJ u₀ he, h47.1, hF, hn⟩

include hJ in
/-- **The section `(τ, w) ↦ D_τ w` over `{Re τ > 0} × Y` is sc-Fredholm with tame germs.** -/
theorem g2b_isScFredholmSectionTame :
    (LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀).IsScFredholmSection
        (LocalBundle.sec (g2b_sec hY hZ J)) ∧
      (LocalBundle.bundle Z (relOpen_of_isOpen
        (g2b_isOpen_dom (Y := Y))) u₀).IsScFredholmSectionTame
        (LocalBundle.sec (g2b_sec hY hZ J)) :=
  isScFredholmSection_of_chartProps (g2b_prop_4_7_section hY hZ J hJ u₀)
    fun x hx => g2b_chartProps hY hZ J hJ u₀ x hx

include hJ in
/-- **Proposition 4.8 at every smooth point `(τ₀, w₀)`**: the germ of
`(p, w) ↦ D_{τ₀+p}(w₀ + w) − D_{τ₀} w₀` is conjugate to a basic germ. -/
theorem g2b_prop_4_8 (x : g2b_dom Y)
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen g2b_isOpen_dom) u₀).smoothSet) :
    Prop_4_8 (parU ℂ Y x.1.1.re) (g2b_loc hY hZ J x) := by
  obtain ⟨-, -, -, -, h, -⟩ :=
    g2b_germ_props hY hZ J hJ x.2 (par_snd_mem_smooth (g2b_smooth_of u₀ x hx))
  exact h

end GWMemoir
