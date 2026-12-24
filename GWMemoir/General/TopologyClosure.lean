import GWMemoir.General.TopologyWeakLimits
import GWMemoir.General.TopologyPolyfold
import GWMemoir.General.GoodUniformizer

/-!
# The convergence of the stable maps in a good uniformizing family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 and its proof, pp. 78–83.

Let `q ↦ α_q`, `q ∈ O`, and `q' ↦ α'_{q'}`, `q' ∈ O'`, be good uniformizing families, `q₀ ∈ O`.  For a small closed
ball `V` about `q₀` a sequence `q_k ∈ V ∩ O` has a limit `q = (a, v, η) ∈ V ∩ O` along an ultrafilter, in which
`(a_k, v_k) → (a, v)` and `η_k → η` weakly in `H^{3,δ₀}`, hence uniformly.  If `α_{q_k} ≅ α'_{q'_k}` and `q'_k → q'`, then Lemma 3.4
applies, since it needs only the uniform convergence of the maps, and `α_q ≅ α'_{q'}`.  The strong convergence
of a subsequence of the `q_k` then follows from Theorem 3.13 and the finiteness of `G`.

* `HolAtlas.norm_projSec_le`: `|π_a η| ≤ 5 |η|` on the necks, uniformly in `a`.
* **`GoodData.exists_weak_limit_param`**: the limit `q` of a sequence in a closed ball lies in `O`.
* **`GoodData.exists_iso_of_weak`**: `α_q ≅ α'_{q'}`.
* `imageClosed_goodUniformizers`, **`objectsConverge_goodUniformizers`**: Theorem 3.22 for the objects.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ}

/-! ## 1. A bound for `π_a` -/

namespace HolAtlas

variable {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {σ : ℝ} {T : Set X.S}

/-- **`|π_a η| ≤ 5 |η|` on the necks**, uniformly in `a`. -/
theorem norm_projSec_le {β : ℝ → ℝ} (hβ : IsCutoff β) (hD : A.DeepNecks σ T) {a : X.nodes → ℂ}
    (hs : SmallFor σ a) {η : Section E X} {M : ℝ}
    (hM : ∀ x : nodalPts X, ∀ z ∈ A.deep x 0, ‖rd (A.neckQ x) (u z) (η z)‖ ≤ M) {x : nodalPts X}
    {z : X.S} (hz : z ∈ A.deep x 0) :
    ‖rd (A.neckQ x) (u z) (projSec A β a η z)‖ ≤ 5 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x z hz)
  by_cases ha : a (nodeOf x) = 0
  · rw [projSec_of_zero hD hs ha hz]
    exact (hM x z hz).trans (by linarith)
  have hnv : ∀ (y : nodalPts X) (p : ℝ × ℝ), 0 ≤ p.1 → ‖A.nv η y p‖ ≤ M := fun y p hp =>
    hM y _ ((neckPt_mem_deep hp).2 hp)
  have hR := hs.four_le ha
  have hint : ∀ y : nodalPts X, ‖∫ t in Ioc (0 : ℝ) 1, A.nv η y (lenAt a x / 2, t)‖ ≤ M := fun y => by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1)
      (f := fun t => A.nv η y (lenAt a x / 2, t)) (C := M) (by simp)
      (fun t _ => hnv y _ (by change 0 ≤ lenAt a x / 2; linarith))
    simpa using h1
  have hmean : ‖A.meanAt a η x‖ ≤ M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := hint x
    have h2 := hint (partner x)
    norm_num
    linarith
  rw [projSec_eq_formula hD hs hβ ha hz, capAt]
  split_ifs with hzx
  · exact hmean.trans (by linarith)
  have hw0 : A.neck x z ≠ 0 := fun h => hzx ((A.neck x).injOn hz.1 (A.neck_mem x)
    (h.trans (A.neck_zero x).symm))
  set p := logE (A.neck x z)
  have hp : 0 ≤ p.1 := by
    have h1 : ‖A.neck x z‖ ≤ 1 := by simpa using hz.2
    have h2 := Real.log_nonpos (norm_nonneg _) h1
    rw [gwIsoKD_logE_fst]
    have := Real.pi_pos
    exact div_nonneg (by linarith) (by positivity)
  rw [formulaAt, neckFormula]
  set b := Neck.βa β (lenAt a x) p.1 with hb
  have hb0 : 0 ≤ b ∧ b ≤ 1 := hβ.mem _
  by_cases hbz : b = 0
  · rw [hbz]
    simpa [Neck.F3_zero] using hmean.trans (by linarith)
  have hq : 0 ≤ lenAt a x - p.1 := by
    by_contra h
    exact hbz (Neck.βa_zero hβ (by linarith))
  have hF : 0 ≤ Neck.F3 b ∧ Neck.F3 b ≤ 2 := by
    have h1 : (1 : ℝ) / 2 ≤ b ^ 2 + (1 - b) ^ 2 := by nlinarith [sq_nonneg (2 * b - 1)]
    refine ⟨div_nonneg hb0.1 (by linarith), ?_⟩
    rw [Neck.F3, div_le_iff₀ (by linarith)]
    linarith [hb0.2]
  have h1 : ‖(1 - Neck.F3 b) • A.meanAt a η x‖ ≤ 3 * M := by
    rw [norm_smul]
    refine mul_le_mul ?_ hmean (norm_nonneg _) (by norm_num)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hF.1, hF.2]
  have h2 : ‖b • A.nv η x p + (1 - b) • A.nv η (partner x) (lenAt a x - p.1,
      Neck.glTwist (a (nodeOf x)) - p.2)‖ ≤ M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0.1, Real.norm_of_nonneg (by linarith [hb0.2])]
    have h3 := mul_le_mul_of_nonneg_left (hnv x p hp) hb0.1
    have h4 := mul_le_mul_of_nonneg_left (hnv (partner x) (lenAt a x - p.1,
      Neck.glTwist (a (nodeOf x)) - p.2) hq) (by linarith [hb0.2] : 0 ≤ 1 - b)
    nlinarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul (Neck.F3 b), Real.norm_of_nonneg hF.1]
  have h5 := mul_le_mul hF.2 h2 (norm_nonneg _) (by norm_num)
  linarith

end HolAtlas

/-! ## 2. The limit of a sequence of parameters -/

/-- The reading in a chart of a convergent family of vectors converges. -/
lemma tendsto_rd_of_vecAt {X : NodalSurface m} {u : X.S → Q} {κ : Type} {f : Filter κ}
    {η : κ → Section E X} {η₀ : Section E X} {pp : κ → X.S} {p : X.S}
    (h : Tendsto (fun k => vecAt u (η k) (pp k)) f (𝓝 (vecAt u η₀ p)))
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hp : u p ∈ ψ.source) :
    Tendsto (fun k => HolAtlas.rd ψ (u (pp k)) (η k (pp k))) f (𝓝 (HolAtlas.rd ψ (u p) (η₀ p))) :=
  (continuous_snd.tendsto _).comp
    (((tangentChart ψ hψ).continuousAt (x := vecAt u η₀ p) hp).tendsto.comp h)

namespace GoodData

open NodalSurface SmallDiskStructure

variable {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} {l : Ultrafilter ℕ}

variable (D) in
/-- **Uniform convergence of sections**: `η_n(p_n) → η(p)` for `p_n → p`, along ultrafilters above `l`. -/
def SecConv (l : Ultrafilter ℕ) (ww : ℕ → D.Eu 0) (w : D.Eu 0) : Prop :=
  ∀ {κ : Type} (𝒱 : Ultrafilter κ) {N : κ → ℕ}, Tendsto N 𝒱 l →
    ∀ {p : α.dom.S} {pp : κ → α.dom.S}, Tendsto pp 𝒱 (𝓝 p) →
      Tendsto (fun k => vecAt α.u (D.sec (ww (N k))) (pp k)) 𝒱 (𝓝 (vecAt α.u (D.sec w) p))

lemma sec_sub (w w' : D.Eu 0) : D.sec (w - w') = D.sec w - D.sec w' := by
  rw [sec, sec, sec, map_sub, map_sub]

/-- The differences tend to `0` uniformly on the necks. -/
theorem SecConv.eventually_small {ww : ℕ → D.Eu 0} {w : D.Eu 0} (h : SecConv D l ww w) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in (l : Filter ℕ), ∀ x : nodalPts α.dom, ∀ z ∈ D.A.deep x 0,
      ‖HolAtlas.rd (D.A.neckQ x) (α.u z) (D.sec (ww n - w) z)‖ ≤ ε := by
  have hfin := (finite_nodalPts α.dom).to_subtype
  by_contra hc
  have h1 : ∀ᶠ n in (l : Filter ℕ), ∃ x : nodalPts α.dom, ∃ z ∈ D.A.deep x 0,
      ε < ‖HolAtlas.rd (D.A.neckQ x) (α.u z) (D.sec (ww n - w) z)‖ := by
    filter_upwards [Ultrafilter.eventually_not.2 hc] with n hn
    push Not at hn
    exact hn
  obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.1 h1
  classical
  let zz : ℕ → α.dom.S := fun n => if hn : ∃ z ∈ D.A.deep x 0,
      ε < ‖HolAtlas.rd (D.A.neckQ x) (α.u z) (D.sec (ww n - w) z)‖ then hn.choose else x.1
  have hz : ∀ᶠ n in (l : Filter ℕ), zz n ∈ D.A.deep x 0 ∧
      ε < ‖HolAtlas.rd (D.A.neckQ x) (α.u (zz n)) (D.sec (ww n - w) (zz n))‖ := by
    filter_upwards [hx] with n hn
    simp only [zz, dif_pos hn]
    exact hn.choose_spec
  obtain ⟨p, hp, hlim⟩ := (D.A.isCompact_deep (x := x) le_rfl).ultrafilter_le_nhds (l.map zz)
    (le_principal_iff.2 (hz.mono fun _ hn => hn.1))
  have hlim' : Tendsto zz l (𝓝 p) := hlim
  have hps := D.A.neck_image x p hp.1
  have h2 := tendsto_rd_of_vecAt (h l tendsto_id hlim') (D.A.neckQ_mem x) hps
  have h3 := ((D.isContSection_sec w).continuousAt_rd α.continuous (D.A.neckQ_mem x)
    hps).tendsto.comp hlim'
  have h4 := (h2.sub h3).norm
  rw [sub_self, norm_zero] at h4
  obtain ⟨n, h5, h6⟩ := ((h4.eventually (gt_mem_nhds hε)).and hz).exists
  refine absurd h6.2 (not_lt.2 (le_of_eq_of_le ?_ h5.le))
  rw [sec_sub]
  exact congrArg norm (map_sub (HolAtlas.rd (D.A.neckQ x) (α.u (zz n))) _ _)

/-- The projection `π_a` on `E_u`. -/
def projEu (D : GoodData α) (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ScSplicing (ScBanach.const (α.dom.nodes → ℂ)) D.Eu univ :=
  HolAtlas.subspaceSplicing (o := o) (hβ := hβ) (hδ := D.centre.pos) D.constr_dense
    (HolAtlas.neckRadius_le D.σ)
    (HolAtlas.constraintSpace_invariant α.continuous α.matching D.deep D.constr_pt_mem)

/-- `π_a` on the sections. -/
lemma sec_projEu {a : α.dom.nodes → ℂ} (ha : ‖a‖ < HolAtlas.neckRadius D.σ) (w : D.Eu 0) :
    D.sec ((projEu D o hβ).proj a w) = HolAtlas.projSec D.A β a (D.sec w) := by
  have hs := HolAtlas.smallFor_of_lt ha
  have h1 := HolAtlas.isRep_projSec D.deep hs hβ (o := o) (hδ := D.centre.pos) α.continuous
    α.matching (D.isContSection_sec w) (D.isMatching_sec w) (D.isRep_sec w)
  refine HolAtlas.IsRep.section_unique α.continuous (D.isContSection_sec _)
    (HolAtlas.isContSection_projSec D.deep hs hβ α.continuous (D.isContSection_sec w))
    (D.isRep_sec _) ?_
  have h2 : ((projEu D o hβ).proj a w).1 = _ := HolAtlas.subspaceSplicing_proj_val
    (o := o) (hβ := hβ) (hδ := D.centre.pos) D.constr_dense (HolAtlas.neckRadius_le D.σ)
    (HolAtlas.constraintSpace_invariant α.continuous α.matching D.deep D.constr_pt_mem) ha w
  rw [h2]
  exact h1

/-- **The condition `π_a η = η` passes to the limit** `a_n → a`, `η_n → η` uniformly. -/
theorem projSec_eq_of_secConv (o : NodeOrder α.dom) (hβ : IsCutoff β) {ww : ℕ → D.Eu 0}
    {w : D.Eu 0} (h : SecConv D l ww w)
    {aa : ℕ → α.dom.nodes → ℂ} {a : α.dom.nodes → ℂ} (ha : Tendsto aa l (𝓝 a))
    (han : ∀ n, ‖aa n‖ < HolAtlas.neckRadius D.σ) (ha0 : ‖a‖ < HolAtlas.neckRadius D.σ)
    (hw : ∀ n, HolAtlas.projSec D.A β (aa n) (D.sec (ww n)) = D.sec (ww n)) :
    HolAtlas.projSec D.A β a (D.sec w) = D.sec w := by
  funext z
  by_cases hz : ∃ x : nodalPts α.dom, z ∈ D.A.deep x 0
  swap
  · exact HolAtlas.projSec_eq_self_of_near (HolAtlas.smallFor_of_lt ha0) fun x hx =>
      hz ⟨x, HolAtlas.deep_mono D.deep.nonneg hx⟩
  obtain ⟨x, hx⟩ := hz
  have hzs := D.A.neck_image x z hx.1
  refine HolAtlas.rd_injective (D.A.neckQ_mem x) hzs ?_
  have hψ := D.A.neckQ_mem x
  -- the projections of the limit
  have hc : ContinuousAt (fun a : α.dom.nodes → ℂ => (projEu D o hβ).proj a w) a := by
    have h1 := IsSc0.continuousOn_base ((projEu D o hβ).isScSmooth 0)
    have h2 : (projEu D o hβ).V ∈ 𝓝 a := by
      have : ball (0 : α.dom.nodes → ℂ) (HolAtlas.neckRadius D.σ) ∈ 𝓝 a :=
        isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha0)
      exact Filter.mem_of_superset this fun x hx => mem_ball_zero_iff.1 hx
    exact ContinuousAt.comp (f := fun a : α.dom.nodes → ℂ => (a, w))
      (h1.continuousAt (prod_mem_nhds h2 univ_mem))
      (continuous_id.prodMk continuous_const).continuousAt
  have h1 := tendsto_rd_of_vecAt (tendsto_vecAt_sec (hc.tendsto.comp ha)
    (tendsto_const_nhds (x := z))) hψ hzs
  have h2 := tendsto_rd_of_vecAt (h l tendsto_id (tendsto_const_nhds (x := z))) hψ hzs
  -- the projections of the differences
  have h3 : Tendsto (fun n => HolAtlas.rd (D.A.neckQ x) (α.u z)
      (HolAtlas.projSec D.A β (aa n) (D.sec (ww n - w)) z)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h.eventually_small (ε := ε / 6) (by positivity)] with n hn
    rw [dist_zero_right]
    refine lt_of_le_of_lt (HolAtlas.norm_projSec_le hβ D.deep
      (HolAtlas.smallFor_of_lt (han n)) hn hx) (by linarith)
  have h4 := h1.add h3
  rw [add_zero] at h4
  rw [← sec_projEu (o := o) (hβ := hβ) ha0]
  refine tendsto_nhds_unique h4 (h2.congr fun n => ?_)
  rw [← sec_projEu (o := o) (hβ := hβ) (han n)]
  change HolAtlas.rd (D.A.neckQ x) (α.u z) (D.sec (ww n) z) =
    HolAtlas.rd (D.A.neckQ x) (α.u z) (D.sec ((projEu D o hβ).proj (aa n) w) z) +
      HolAtlas.rd (D.A.neckQ x) (α.u z) (D.sec ((projEu D o hβ).proj (aa n) (ww n - w)) z)
  rw [← map_add]
  congr 1
  rw [map_sub, sec_sub, sec_projEu (han n) (ww n), hw n]
  exact (add_sub_cancel _ _).symm

/-- **Convergence of parameters with uniform convergence of the sections**: `a_n → a`, `v_n → v` and
`η_n → η` uniformly. -/
structure ParamConv (l : Ultrafilter ℕ) (qq : ℕ → D.params o hβ) (q : D.params o hβ) : Prop where
  a : Tendsto (fun n => (qq n).1.1) l (𝓝 q.1.1)
  v : Tendsto (fun n => (qq n).1.2.1) l (𝓝 q.1.2.1)
  sec : SecConv D l (fun n => (qq n).1.2.2) q.1.2.2

/-- The limits of the three components of a sequence in a closed ball. -/
theorem exists_weak_limit_triple (l : Ultrafilter ℕ) {q₀ : D.ParSp 0} {r : ℝ} {pp : ℕ → D.ParSp 0}
    (hn : ∀ n, ‖pp n - q₀‖ ≤ r) : ∃ (a : α.dom.nodes → ℂ) (v : D.Vsp 0) (w : D.Eu 0),
      ‖a - q₀.1‖ ≤ r ∧ ‖v - q₀.2.1‖ ≤ r ∧ ‖w - q₀.2.2‖ ≤ r ∧
      Tendsto (fun n => (pp n).1) l (𝓝 a) ∧ Tendsto (fun n => (pp n).2.1) l (𝓝 v) ∧
      SecConv D l (fun n => (pp n).2.2) w := by
  have h1 : ∀ n, ‖(pp n).1 - q₀.1‖ ≤ r := fun n => (norm_fst_le (pp n - q₀)).trans (hn n)
  have h2' : ∀ n, ‖(pp n).2 - q₀.2‖ ≤ r := fun n => (norm_snd_le (pp n - q₀)).trans (hn n)
  have h2 : ∀ n, ‖(pp n).2.1 - q₀.2.1‖ ≤ r := fun n =>
    (norm_fst_le ((pp n).2 - q₀.2)).trans (h2' n)
  have h3 : ∀ n, ‖(pp n).2.2 - q₀.2.2‖ ≤ r := fun n =>
    (norm_snd_le ((pp n).2 - q₀.2)).trans (h2' n)
  have : FiniteDimensional ℝ (D.Vsp 0) := inferInstanceAs (FiniteDimensional ℝ D.family.𝔡.E)
  have : ProperSpace (D.Vsp 0) := FiniteDimensional.proper_real _
  obtain ⟨a, ha, hla⟩ := p1pq_lim_of_mem (l := l) (isCompact_closedBall (q₀.1 : α.dom.nodes → ℂ) r)
    (f := fun n => (pp n).1) fun n => mem_closedBall_iff_norm.2 (h1 n)
  obtain ⟨v, hv, hlv⟩ := p1pq_lim_of_mem (l := l) (isCompact_closedBall (q₀.2.1 : D.Vsp 0) r)
    (f := fun n => (pp n).2.1) fun n => mem_closedBall_iff_norm.2 (h2 n)
  obtain ⟨w, hw, hlw⟩ := exists_weak_limit (l := l) (D := D) h3
  exact ⟨a, v, w, mem_closedBall_iff_norm.1 ha, mem_closedBall_iff_norm.1 hv, hw, hla, hlv, hlw⟩

/-- **A sequence of parameters in a closed ball has a limit in the ball**, in the sense of
`ParamConv`. -/
theorem exists_weak_limit_param (l : Ultrafilter ℕ) {q₀ : D.ParSp 0} {r : ℝ}
    (hb : ∀ p : D.ParSp 0, ‖p - q₀‖ ≤ r →
      p ∈ D.parOpen ∧ ‖(p.1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ)
    {qq : ℕ → D.params o hβ} (hq : ∀ n, ‖(qq n).1 - q₀‖ ≤ r) :
    ∃ q : D.params o hβ, ‖q.1 - q₀‖ ≤ r ∧ ParamConv l qq q := by
  obtain ⟨a, v, w, h1, h2, h3, hla, hlv, hlw⟩ :=
    exists_weak_limit_triple l (pp := fun n => (qq n).1) hq
  have hmem : ‖((a, (v, w)) : D.ParSp 0) - q₀‖ ≤ r :=
    norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h2, h3⟩⟩
  obtain ⟨hO, hO'⟩ := hb _ hmem
  have hlt : ∀ n, ‖((qq n).1.1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ := fun n => par_lt (qq n)
  have hpr : ∀ n, HolAtlas.projSec D.A β (qq n).1.1 (D.sec (qq n).1.2.2) = D.sec (qq n).1.2.2 :=
    fun n => projSec_secOf (qq n)
  have hp : HolAtlas.projSec D.A β a (D.sec w) = D.sec w :=
    projSec_eq_of_secConv o hβ (ww := fun n => (qq n).1.2.2) (aa := fun n => (qq n).1.1) hlw hla
      hlt hO' hpr
  have hq0 : ((a, (v, w)) : D.ParSp 0) ∈ D.params o hβ :=
    (D.mem_params_iff o hβ).2 ⟨hO.1, hO', hO.2, hp⟩
  refine ⟨⟨_, hq0⟩, hmem, ?_⟩
  exact { a := hla, v := hlv, sec := hlw }

/-! ## 3. The limit of the isomorphisms -/

section Limit

variable [T2Space Q] (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- `exp_u(η_n) → exp_u(η)` locally uniformly. -/
theorem ParamConv.tendsto_expMap {qq : ℕ → D.params o hβ} {q : D.params o hβ}
    (hq : ParamConv l qq q) (p : α.dom.S) :
    Tendsto (fun z : ℕ × α.dom.S => expMap D.L α.u (D.secOf (qq z.1).1) z.2) (l ×ˢ 𝓝 p)
      (𝓝 (expMap D.L α.u (D.secOf q.1) p)) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒱 h𝒱 => ?_
  have h2 : ContinuousAt D.L.ex (vecAt α.u (D.secOf q.1) p) :=
    (D.L.smooth.continuousOn).continuousAt (D.L.isOpen.mem_nhds (inDomain_secOf q p))
  exact h2.tendsto.comp (hq.sec 𝒱 (tendsto_fst.mono_left h𝒱) (tendsto_snd.mono_left h𝒱))

theorem ParamConv.tendsto_gl {qq : ℕ → D.params o hβ} {q : D.params o hβ}
    (hq : ParamConv l qq q) :
    Tendsto (fun n => (gl (qq n)).toPlumbing) l (𝓝 (gl q).toPlumbing) := by
  have h1 : Tendsto (fun n => gl (qq n)) l (𝓝 (gl q)) := tendsto_subtype_rng.2 hq.a
  exact (GluingPar.continuous_toPlumbing.tendsto _).comp h1

/-- **`α_{q_n} → α_q`** when the sections converge uniformly. -/
def ParamConv.convergentFamily {qq : ℕ → D.params o hβ} {q : D.params o hβ}
    (hq : ParamConv l qq q) : ConvergentFamily (l : Filter ℕ) D.𝒟 Q where
  c := (gl q).toPlumbing
  cc n := (gl (qq n)).toPlumbing
  tendsto_c := hq.tendsto_gl
  k := str q
  kk n := str (qq n)
  agrees := agreesOn_str q
  agrees' n := agreesOn_str (qq n)
  tendsto_k := (D.family.𝔡.smooth _ (D.family.v_mem (base q))).continuousAt.tendsto.comp hq.v
  u := (fam hT q).u
  U n := (fam hT (qq n)).u
  cont := (fam hT q).continuous
  core _ hp hn := core_gluedMap hq.tendsto_gl hq.tendsto_expMap hβ
    (fun n => glueCharts_expMap (small_secOf (qq n))) (glueCharts_expMap (small_secOf q))
    (longNecks_toPlumbing _) hp hn
  neck _ h0 _ hV := neck_gluedMap hq.tendsto_gl hq.tendsto_expMap hβ
    (fun n => glueCharts_expMap (small_secOf (qq n))) (glueCharts_expMap (small_secOf q))
    (fun x => (glueAdmissible q).map_matching _ _ (by rw [Sym2.eq_swap]; exact pair_mem x)) h0 hV
  stable := stableWith_stableMap (fam hT q)

/-- **`α_q ≅ α'_{q'}` for the limits** of `α_{q_n} ≅ α'_{q'_n}`. -/
theorem exists_iso_of_weak {α' : StableMap om m 3 (δ 0)} {D' : GoodData α'}
    {o' : NodeOrder α'.dom} {β' : ℝ → ℝ} {hβ' : IsCutoff β'}
    (hT' : SmallDiskStructure.TorusConstituents α'.dom) {qq : ℕ → D.params o hβ}
    {q : D.params o hβ} (hq : ParamConv l qq q) {qq' : ℕ → D'.params o' hβ'}
    {q' : D'.params o' hβ'} (hq' : Tendsto qq' l (𝓝 q'))
    (Φ : ∀ n, StableMap.Iso (fam hT (qq n)) (fam hT' (qq' n))) :
    Nonempty (StableMap.Iso (fam hT q) (fam hT' q')) := by
  obtain ⟨φ₀, h1, -⟩ := (hq.convergentFamily hT).exists_limit (convergentFamily hT' hq')
    (fun n => (Φ n).φ) (Eventually.of_forall fun n => (Φ n).comm)
  exact ⟨⟨φ₀, h1⟩⟩

end Limit

end GoodData

/-! ## 4. Theorem 3.22 for the objects -/

variable {om : SymplecticForm E Q} {δ : ℕ → ℝ} [T2Space Q]

open GoodData UniformizingDomain

/-- **Theorem 3.22, the limit of the source**, for two good uniformizers `V`, `V'`: the neighbourhood of `x₀` does
not depend on `V'`. -/
theorem exists_nbhd_source_limit {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom}
    {β : ℝ → ℝ} {hβ : IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom}
    (V : D.UniformizingDomain o hβ hT) (x₀ : V.Space) : ∃ N : Set V.Space, IsOpen N ∧ x₀ ∈ N ∧
      ∀ {α' : StableMap om m 3 (δ 0)} {D' : GoodData α'} {o' : NodeOrder α'.dom} {β' : ℝ → ℝ}
        {hβ' : IsCutoff β'} {hT' : SmallDiskStructure.TorusConstituents α'.dom}
        (V' : D'.UniformizingDomain o' hβ' hT') (y : ℕ → V.Space) (y' : ℕ → V'.Space)
        (z' : V'.Space), (∀ k, y k ∈ N) → Tendsto y' atTop (𝓝 z') →
        (∀ k, Nonempty (StableMap.Iso (fam hT (par (y k))) (fam hT' (par (y' k))))) →
        ∃ z : V.Space, Nonempty (StableMap.Iso (fam hT (par z)) (fam hT' (par z'))) := by
  let R : Set (D.ParSp 0) :=
    {p | p ∈ D.parOpen ∧ ‖(p.1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ} ∩ V.W
  have hR : IsOpen R := (D.isOpen_parOpen.inter
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)).inter V.isOpen
  have hx₀ : x₀.down.1 ∈ R := by
    have h := (D.mem_params_iff o hβ).1 x₀.down.2.1
    exact ⟨⟨⟨h.1, h.2.2.1⟩, h.2.1⟩, x₀.down.2.2⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hR.mem_nhds hx₀)
  refine ⟨(fun x : V.Space => x.down.1) ⁻¹' ball x₀.down.1 r,
    isOpen_ball.preimage (continuous_subtype_val.comp continuous_uliftDown), mem_ball_self hr, ?_⟩
  intro α' D' o' β' hβ' hT' V' y y' z' hy hy' Φ
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨p, hp, hconv⟩ := exists_weak_limit_param l (o := o) (hβ := hβ)
    (fun y hy => (hsub (mem_closedBall_iff_norm.2 hy)).1) (qq := fun k => par (y k))
    fun k => (mem_ball_iff_norm.1 (hy k)).le
  have hpar : Continuous (par (V := V')) :=
    (continuous_subtype_val.comp continuous_uliftDown).subtype_mk _
  obtain ⟨F⟩ := exists_iso_of_weak hT hT' hconv ((hpar.tendsto z').comp (hy'.mono_left hl))
    fun k => (Φ k).some
  exact ⟨ULift.up ⟨p.1, p.2, (hsub (mem_closedBall_iff_norm.2 hp)).2⟩, ⟨F⟩⟩

/-- **Theorem 3.22**: every point of `O` has a neighbourhood `N` such that the closure of `{[α_q] | q ∈ N}` in `Z` lies in
`{[α_q] | q ∈ O}`. -/
theorem imageClosed_goodUniformizers : ImageClosed (goodUniformizers om m δ) := by
  rintro ⟨_, a, -, α, D, -, o, β, hβ, hT, V, rfl⟩ x₀
  obtain ⟨N, hN, hx, h⟩ := exists_nbhd_source_limit V x₀
  refine ⟨N, hN, hx, ?_⟩
  rintro ⟨_, a', -, α', D', -, o', β', hβ', hT', V', rfl⟩
  intro y y' z' hy hy' e
  obtain ⟨z, hz⟩ := h V' y y' z' hy hy' fun k => (namedCategory_π_eq_iff le_rfl _ _).1 (e k)
  exact ⟨z, (namedCategory_π_eq_iff le_rfl _ _).2 hz⟩

/-- **Theorem 3.22 for the objects of the good uniformizing families**, from Theorem 3.13. -/
theorem objectsConverge_goodUniformizers {CS : CSPred (goodUniformizers om m δ)}
    (H : Thm313 (goodUniformizers om m δ) CS) (hB : (goodUniformizers om m δ).HasClassUniformizers) :
    ObjectsConverge (goodUniformizers om m δ) :=
  imageClosed_goodUniformizers.objectsConverge H hB

end GWMemoir.General
