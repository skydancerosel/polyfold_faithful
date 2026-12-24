import GWMemoir.General.NeckProjection
import GWMemoir.General.SectionReading
import GWMemoir.General.DiskStructure

/-!
# The projections `π_a` on the sections along a map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, (2.10), (2.11), §2.5
(implanting the gluing) and §3.1, p. 68: the projection `π_a` acts on the sections `η` along
`u : S → Q`, on an arbitrary nodal surface and for all the nodes at once.

Read in the chart of `Q` at the nodal value and in positive polar coordinates at the nodal point
`x`, with the partner `y`, the new section is `neckFormula` applied to the readings at `x` and `y`,
extended by the mean value at `x`; so it differs from `η` only for `s ≥ R/2 - 1`, and it is
constant for `s ≥ R/2 + 1`.  Off the necks, and at the nodes with `a = 0`, it is `η`.  The formula
is the same at the two points of the pair; no order of the pairs enters.

One section is represented in several overlapping blocks.  The deep part `s ≥ σ` of the necks does
not meet the other blocks (`HolAtlas.DeepNecks`), for `σ` large; this gives the invariance.

## Main results

* `HolAtlas.nv`: the reading of a section at a nodal point in polar coordinates.
* `HolAtlas.DeepNecks A σ T`, `HolAtlas.exists_deepNecks`: such a `σ` exists as soon as the closed
  coordinate disc at a nodal point contains no other nodal point and `T` is a finite set without
  nodal points.
* `HolAtlas.projSec`: the section `π_a η`; `projSec_eq_self_of_near`, `projSec_nodal`,
  `projSec_eq_formula`.
* **`HolAtlas.isRep_projSec`**: if `v` is the tuple of the local representatives of `η`, then
  `π_a v` is the one of `π_a η`.
* `HolAtlas.isContSection_projSec`, `HolAtlas.isMatchingSection_projSec`.
* `HolAtlas.neckRadius`: the bound `r` for `|a|`; it is `1/2` when `σ ≤ 4/3`.
* **`HolAtlas.sectionSpace_invariant`**, **`HolAtlas.constraintSpace_invariant`**: the space of the
  sections and `E_u` are invariant under `π_a`, `|a| < r`.
* **`HolAtlas.splicingProj_order`**: on these spaces `π_a` does not depend on the order chosen in
  the nodal pairs.
* `HolAtlas.sectionSplicing`, `HolAtlas.constraintSplicing`: the sc-smooth splicings on the
  sc-Banach spaces of the sections and on `E_u`; the splicing core and its open subsets are the
  ones of `HolAtlas.splicingCore`, `HolAtlas.isScRetract_splicingCore`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 F4 glLength glTwist)

/-! ## 1. Functions on the neck read through the logarithm -/

section Log

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma logE_fst_pos {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ < 1) : 0 < (logE w).1 := by
  rw [gwIsoKD_logE_fst]
  have := Real.log_neg (norm_pos_iff.2 h0) h1
  exact div_pos (by linarith) (by positivity)

/-- A `1`-periodic function read through `log` is continuous at `w ≠ 0` if it is continuous on the
circle `s = -log |w| / 2π`. -/
lemma continuousAt_comp_logE {F : ℝ × ℝ → V} (hF : ∀ s t, F (s, t + 1) = F (s, t)) {w : ℂ}
    (h0 : w ≠ 0) (hc : ∀ t, ContinuousAt F ((logE w).1, t)) :
    ContinuousAt (fun w => F (logE w)) w := by
  by_cases hs : w ∈ Complex.slitPlane
  · exact ContinuousAt.comp (g := F) (hc _) (contDiffAt_logE hs).continuousAt
  have hs' : -w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hs ⊢
    simp only [not_or, not_lt, ne_eq, not_not] at hs
    left
    have hre : w.re ≠ 0 := fun h => h0 (Complex.ext h hs.2)
    simp only [Complex.neg_re]
    exact neg_pos.2 (lt_of_le_of_ne hs.1 hre)
  have e : ∀ w' : ℂ, w' ≠ 0 → F (logE (-w') + (0, 1 / 2)) = F (logE w') := by
    intro w' hw'
    have h : expPolar (logE (-w') + (0, 1 / 2)) = w' := by
      rw [show logE (-w') + ((0 : ℝ), (1 / 2 : ℝ)) = ((logE (-w')).1, (logE (-w')).2 + 1 / 2) by
        ext <;> simp, expPolar_add_half, expPolar_logE (neg_ne_zero.2 hw'), neg_neg]
    obtain ⟨h1, n, h2⟩ := expPolar_injOn (h.trans (expPolar_logE hw').symm)
    have h3 : Function.Periodic (fun t => F ((logE w').1, t)) 1 := hF _
    rw [show logE (-w') + ((0 : ℝ), (1 / 2 : ℝ)) = ((logE w').1, (logE w').2 + n) from
      Prod.ext h1 h2]
    simpa using h3.int_mul n (logE w').2
  have h2 : ContinuousAt F (logE (-w) + (0, 1 / 2)) := by
    have h : logE (-w) + ((0 : ℝ), (1 / 2 : ℝ)) = ((logE w).1, (logE (-w)).2 + 1 / 2) := by
      ext
      · simp [gwIsoKD_logE_fst]
      · simp
    rw [h]; exact hc _
  have h3 : ContinuousAt (fun w => logE (-w) + ((0 : ℝ), (1 / 2 : ℝ))) w :=
    (ContinuousAt.comp (g := logE) (contDiffAt_logE hs').continuousAt
      continuous_neg.continuousAt).add continuousAt_const
  refine (ContinuousAt.comp (f := fun w => logE (-w) + ((0 : ℝ), (1 / 2 : ℝ))) (g := F)
    h2 h3).congr ?_
  filter_upwards [isOpen_ne.mem_nhds h0] with w' hw' using e w' hw'

/-- A `1`-periodic function, continuous for `s > 0`, read through `log`, is continuous on the
punctured unit disc. -/
lemma IsNeckFun.continuousAt_logE {F : ℝ × ℝ → V} (hF : IsNeckFun F) {w : ℂ} (h0 : w ≠ 0)
    (h1 : ‖w‖ < 1) : ContinuousAt (fun w => F (logE w)) w :=
  continuousAt_comp_logE hF.periodic h0 fun _ =>
    hF.cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨logE_fst_pos h0 h1, mem_univ _⟩)

lemma IsNeckFun.logE_expPolar {F : ℝ × ℝ → V} (hF : IsNeckFun F) (p : ℝ × ℝ) :
    F (logE (expPolar p)) = F p := by
  obtain ⟨n, hn⟩ := gwIsoKD_logE_expPolar p
  rw [hn, hF.periodic_int]

/-- The formula (2.10) is again a function on the neck, continuous for `s > 0`. -/
lemma isNeckFun_neckFormula {β : ℝ → ℝ} (hβ : IsCutoff β) {R ϑ : ℝ} (hR : 4 ≤ R) (M : V)
    {Fx Fy : ℝ × ℝ → V} (hx : IsNeckFun Fx) (hy : IsNeckFun Fy) :
    IsNeckFun (neckFormula β R ϑ M Fx Fy) := by
  refine ⟨neckFormula_periodic hx.periodic hy.periodic, ?_⟩
  rintro p ⟨hp, -⟩
  have hp0 : 0 < p.1 := hp
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_ge (R / 2 + 1) p.1 with h | h
  · refine (continuousAt_const (y := M)).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with q hq
    exact (neckFormula_far hβ (le_of_lt hq)).symm
  · have hb : Continuous fun q : ℝ × ℝ => βa β R q.1 :=
      hβ.smooth.continuous.comp (continuous_fst.sub continuous_const)
    have hF3 : Continuous fun q : ℝ × ℝ => F3 (βa β R q.1) :=
      Neck.contDiff_F3.continuous.comp hb
    have h1 : ContinuousAt Fx p :=
      hx.cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
    have h2 : ContinuousAt (fun q : ℝ × ℝ => Fy (R - q.1, ϑ - q.2)) p := by
      have hq : (R - p.1, ϑ - p.2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
        ⟨show (0 : ℝ) < R - p.1 by linarith, mem_univ _⟩
      exact ContinuousAt.comp (g := Fy)
        (hy.cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq))
        ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)).continuousAt
    exact ((continuous_const.sub hF3).continuousAt.smul continuousAt_const).add
      (hF3.continuousAt.smul ((hb.continuousAt.smul h1).add
        ((continuous_const.sub hb).continuousAt.smul h2)))

end Log

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace NodeOrder

variable (o : NodeOrder X)

lemma nodeOf_fst (n : X.nodes) : nodeOf (o.fst n) = n :=
  node_unique (mem_nodeOf _) (o.fst_mem n)

lemma nodeOf_snd (n : X.nodes) : nodeOf (o.snd n) = n :=
  node_unique (mem_nodeOf _) (o.snd_mem n)

lemma partner_fst (n : X.nodes) : partner (o.fst n) = o.snd n :=
  (mem_nodes_iff.1 (o.mem_nodes n)).symm

lemma partner_snd (n : X.nodes) : partner (o.snd n) = o.fst n := by
  rw [← o.partner_fst, partner_partner]

end NodeOrder

namespace HolAtlas

variable (A : HolAtlas (E := E) X u)

/-! ## 2. The readings of a section on the necks -/

/-- **The reading of `η` at the nodal point `x`** in the chart of `Q` and in positive polar
coordinates. -/
def nv (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  rd (A.neckQ x) (u (A.neckPt x p)) (η (A.neckPt x p))

variable {A}

lemma isNeckFun_nv (hu : Continuous u) {η : Section E X} (hη : IsContSection u η)
    (x : nodalPts X) : IsNeckFun (A.nv η x) := by
  refine ⟨fun s t => by simp only [nv, A.neckPt_add_one], ?_⟩
  rintro p ⟨hp, -⟩
  have hp0 : 0 ≤ p.1 := le_of_lt hp
  have h1 := hη.continuousAt_rd hu (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp0))
  exact (ContinuousAt.comp (f := A.neckPt x) (x := p) h1
    (A.continuousAt_neckPt hp0)).continuousWithinAt

lemma IsNeckFun.crd {F : ℝ × ℝ → E} (hF : IsNeckFun F) (k : Fin (finrank ℝ E)) :
    IsNeckFun fun p => crd k (F p) :=
  ⟨fun s t => by rw [hF.periodic], (continuous_crd k).comp_continuousOn hF.cont⟩

/-- The mean of the averages of `Fx`, `Fy : ℝ × ℝ → E` over the circle `s = R/2`. -/
def vecMean (R : ℝ) (Fx Fy : ℝ × ℝ → E) : E :=
  (1 / 2 : ℝ) • (∫ t in Ioc (0 : ℝ) 1, Fx (R / 2, t)) +
    (1 / 2 : ℝ) • ∫ t in Ioc (0 : ℝ) 1, Fy (R / 2, t)

lemma vecMean_comm (R : ℝ) (Fx Fy : ℝ × ℝ → E) : vecMean R Fx Fy = vecMean R Fy Fx :=
  add_comm _ _

lemma crd_vecMean {R : ℝ} (hR : 0 < R) {Fx Fy : ℝ × ℝ → E} (hx : IsNeckFun Fx)
    (hy : IsNeckFun Fy) (k : Fin (finrank ℝ E)) :
    crd k (vecMean R Fx Fy) =
      neckMean R (fun p => crd k (Fx p)) fun p => crd k (Fy p) := by
  have h : ∀ {F : ℝ × ℝ → E}, IsNeckFun F →
      crd k (∫ t in Ioc (0 : ℝ) 1, F (R / 2, t)) = circleMean (fun p => crd k (F p)) (R / 2) :=
    fun {F} hF =>
    ((LinearMap.toContinuousLinearMap (crd k : E →ₗ[ℝ] ℝ)).integral_comp_comm
      (hF.integrableOn (half_pos hR))).symm
  rw [vecMean, map_add, map_smul, map_smul, h hx, h hy]; rfl

/-! ## 3. The deep parts of the necks -/

variable (A) in
/-- The part `s ≥ σ` of the neck at `x`, with the nodal point. -/
def deep (x : nodalPts X) (σ : ℝ) : Set X.S :=
  {z | z ∈ (A.neck x).source ∧ ‖A.neck x z‖ ≤ Real.exp (-2 * Real.pi * σ)}

lemma deep_mono {x : nodalPts X} {σ σ' : ℝ} (h : σ ≤ σ') : A.deep x σ' ⊆ A.deep x σ :=
  fun _ hz => ⟨hz.1, hz.2.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))⟩

lemma self_mem_deep (x : nodalPts X) (σ : ℝ) : x.1 ∈ A.deep x σ :=
  ⟨A.neck_mem x, by rw [A.neck_zero, norm_zero]; exact (Real.exp_pos _).le⟩

lemma deep_eq_image {x : nodalPts X} {σ : ℝ} (hσ : 0 ≤ σ) :
    A.deep x σ = (A.neck x).symm '' closedBall 0 (Real.exp (-2 * Real.pi * σ)) := by
  have h1 : Real.exp (-2 * Real.pi * σ) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  ext z
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨A.neck x z, mem_closedBall_zero_iff.2 h3, (A.neck x).left_inv h2⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' := A.neck_target x (closedBall_subset_closedBall h1 hw)
    exact ⟨(A.neck x).map_target hw', by
      rw [(A.neck x).right_inv hw']; exact mem_closedBall_zero_iff.1 hw⟩

lemma isCompact_deep {x : nodalPts X} {σ : ℝ} (hσ : 0 ≤ σ) : IsCompact (A.deep x σ) := by
  have h1 : Real.exp (-2 * Real.pi * σ) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  rw [deep_eq_image hσ]
  exact (isCompact_closedBall _ _).image_of_continuousOn ((A.neck x).continuousOn_symm.mono
    ((closedBall_subset_closedBall h1).trans (A.neck_target x)))

lemma neckPt_mem_deep {x : nodalPts X} {p : ℝ × ℝ} {σ : ℝ} (hp : 0 ≤ p.1) :
    A.neckPt x p ∈ A.deep x σ ↔ σ ≤ p.1 := by
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp)
  constructor
  · intro h1
    exact le_of_norm_expPolar_le (by rw [← h]; exact h1.2)
  · intro h1
    refine ⟨A.neckPt_mem hp, ?_⟩
    rw [h, norm_expPolar]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

variable (A) in
/-- **The part `s ≥ σ` of the necks meets no other block and no point of `T`.** -/
structure DeepNecks (σ : ℝ) (T : Set X.S) : Prop where
  nonneg : 0 ≤ σ
  disc : ∀ i p x, discCut p ≠ 0 → A.discPt i p ∉ A.deep x σ
  neck : ∀ x x', x ≠ x' → Disjoint (A.deep x 0) (A.deep x' σ)
  pts : ∀ x, Disjoint T (A.deep x σ)

lemma DeepNecks.eq_of_mem {σ : ℝ} {T : Set X.S} (h : A.DeepNecks σ T) {x x' : nodalPts X} {z : X.S}
    (hz : z ∈ A.deep x 0) (hz' : z ∈ A.deep x' σ) : x = x' := by
  by_contra hne; exact (h.neck x x' hne).le_bot ⟨hz, hz'⟩

/-- A compact set without the point `x` misses the part `s ≥ σ` of the neck at `x`, for `σ`
large. -/
lemma exists_disjoint_deep {K : Set X.S} (hK : IsClosed K) (x : nodalPts X) (hx : x.1 ∉ K) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → Disjoint K (A.deep x σ) := by
  have h1 : (A.neck x).symm 0 = x.1 := by
    rw [← A.neck_zero x, (A.neck x).left_inv (A.neck_mem x)]
  have h0 : (0 : ℂ) ∈ (A.neck x).target := A.neck_target x (mem_closedBall_self zero_le_one)
  have h2 : (A.neck x).symm ⁻¹' Kᶜ ∈ 𝓝 (0 : ℂ) :=
    ((A.neck x).continuousAt_symm h0).preimage_mem_nhds (hK.isOpen_compl.mem_nhds (by
      rw [h1]; exact hx))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun σ hσ => Set.disjoint_left.2 fun z hz hz' => ?_⟩
  have h3 : Real.exp (-2 * Real.pi * σ) < ε := by
    rw [← Real.lt_log_iff_exp_lt hε]
    have hpi := Real.pi_pos
    have : -Real.log ε / (2 * Real.pi) < σ := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have h4 := hb (mem_ball_zero_iff.2 (lt_of_le_of_lt hz'.2 h3))
  rw [mem_preimage, (A.neck x).left_inv hz'.1] at h4
  exact h4 hz

variable (A) in
/-- **Such a `σ` exists** when the closed coordinate disc of a nodal point contains no other nodal
point (which holds for a small disc structure, where these discs are pairwise disjoint) and `T` is
a closed set without nodal points, for instance the finite set `Σ`. -/
theorem exists_deepNecks (hA : ∀ x x' : nodalPts X, x ≠ x' → x'.1 ∉ A.deep x 0) {T : Set X.S}
    (hT : IsClosed T) (hTn : Disjoint T (nodalPts X)) : ∃ σ, A.DeepNecks σ T := by
  classical
  have hK : ∀ i, IsCompact ((A.disc i).symm '' closedBall 0 2) := fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((A.disc i).continuousOn_symm.mono (A.disc_target i))
  have hKn : ∀ i (x : nodalPts X), x.1 ∉ (A.disc i).symm '' closedBall 0 2 := by
    rintro i x ⟨w, hw, h⟩
    exact Set.disjoint_left.1 (A.disc_avoid i)
      (by rw [← h]; exact (A.disc i).map_target (A.disc_target i hw)) x.2
  choose s1 h1 using fun (p : A.ι × nodalPts X) =>
    A.exists_disjoint_deep (hK p.1).isClosed p.2 (hKn p.1 p.2)
  choose s2 h2 using fun (p : {p : nodalPts X × nodalPts X // p.1 ≠ p.2}) =>
    A.exists_disjoint_deep (A.isCompact_deep (x := p.1.1) le_rfl).isClosed p.1.2 (hA _ _ p.2)
  choose s3 h3 using fun x : nodalPts X =>
    A.exists_disjoint_deep hT x fun h => Set.disjoint_left.1 hTn h x.2
  obtain ⟨M1, hM1⟩ := (Set.finite_range s1).bddAbove
  obtain ⟨M2, hM2⟩ := (Set.finite_range s2).bddAbove
  obtain ⟨M3, hM3⟩ := (Set.finite_range s3).bddAbove
  refine ⟨max 0 (max M1 (max M2 M3)), le_max_left _ _, fun i p x hp hmem => ?_,
    fun x x' hne => ?_, fun x => ?_⟩
  · refine Set.disjoint_left.1 (h1 (i, x) _ ((hM1 (mem_range_self _)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))) ⟨stripDisc p, ?_, rfl⟩ hmem
    refine mem_closedBall_zero_iff.2 (norm_stripDisc_le_two ?_)
    by_contra hc
    exact hp (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact h2 ⟨(x, x'), hne⟩ _ ((hM2 (mem_range_self _)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact h3 x _ ((hM3 (mem_range_self _)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-! ## 4. The section `π_a η` -/

variable (A) (β : ℝ → ℝ) (a : X.nodes → ℂ) (η : Section E X)

/-- The gluing length `R` at the nodal point `x`. -/
def lenAt (a : X.nodes → ℂ) (x : nodalPts X) : ℝ := glLength (a (nodeOf x))

/-- The value of `π_a η` at the nodal point `x`, in the chart: the mean of the averages. -/
def meanAt (x : nodalPts X) : E := vecMean (lenAt a x) (A.nv η x) (A.nv η (partner x))

/-- The reading of `π_a η` on the neck at `x`, in polar coordinates: formula (2.10). -/
def formulaAt (x : nodalPts X) : ℝ × ℝ → E :=
  neckFormula β (lenAt a x) (glTwist (a (nodeOf x))) (A.meanAt a η x) (A.nv η x)
    (A.nv η (partner x))

open Classical in
/-- The reading of `π_a η` on the coordinate disc at `x`. -/
def capAt (x : nodalPts X) (z : X.S) : E :=
  if z = x.1 then A.meanAt a η x else A.formulaAt β a η x (logE (A.neck x z))

open Classical in
/-- **The section `π_a η`.** -/
def projSec : Section E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1) then
    rdInv (A.neckQ h.choose) (u z) (A.capAt β a η h.choose z) else η z

variable {A β a η}

/-- The parameters are small enough for `σ`: `R/2 - 1 ≥ σ` at every node with `a ≠ 0`. -/
def SmallFor (σ : ℝ) (a : X.nodes → ℂ) : Prop :=
  ∀ n, ‖a n‖ < 1 / 2 ∧ (a n ≠ 0 → σ + 1 ≤ glLength (a n) / 2)

lemma meanAt_partner (x : nodalPts X) : A.meanAt a η (partner x) = A.meanAt a η x := by
  simp only [meanAt, lenAt, nodeOf_partner, partner_partner]
  exact vecMean_comm _ _ _

section Small

variable {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (hβ : IsCutoff β)

include hs in
lemma SmallFor.four_le {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) : 4 ≤ lenAt a x :=
  (Neck.four_lt_glLength ha (hs _).1).le

include hs in
lemma SmallFor.le_len {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) : σ ≤ lenAt a x / 2 - 1 := by
  have := (hs _).2 ha; simp only [lenAt]; linarith

include hD hs in
lemma projSec_of_mem {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S}
    (hz : z ∈ A.deep x (lenAt a x / 2 - 1)) :
    projSec A β a η z = rdInv (A.neckQ x) (u z) (A.capAt β a η x z) := by
  have h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1) := ⟨x, ha, hz⟩
  have hx : h.choose = x := by
    have h1 := h.choose_spec
    exact hD.eq_of_mem (deep_mono (hD.nonneg.trans (hs.le_len h1.1)) h1.2)
      (deep_mono (hs.le_len ha) hz)
  rw [projSec, dif_pos h, hx]

lemma projSec_of_not {z : X.S}
    (hz : ∀ x, a (nodeOf x) ≠ 0 → z ∉ A.deep x (lenAt a x / 2 - 1)) :
    projSec A β a η z = η z := dif_neg fun ⟨x, h1, h2⟩ => hz x h1 h2

include hs in
/-- `π_a η = η` outside the parts `s ≥ σ` of the necks. -/
theorem projSec_eq_self_of_near {z : X.S} (hz : ∀ x, z ∉ A.deep x σ) :
    projSec A β a η z = η z := projSec_of_not fun x ha h =>
  hz x (deep_mono (hs.le_len ha) h)

include hD hs in
/-- `π_a η = η` on the coordinate disc of a nodal point with `a = 0`. -/
lemma projSec_of_zero {x : nodalPts X} (ha : a (nodeOf x) = 0) {z : X.S} (hz : z ∈ A.deep x 0) :
    projSec A β a η z = η z := projSec_of_not fun x' ha' h => by
  have := hD.eq_of_mem hz (deep_mono (hs.le_len ha') h)
  subst this; exact ha' ha

include hD hs hβ in
/-- **On the coordinate disc of a nodal point with `a ≠ 0`** the section `π_a η` is given by the
formula (2.10), at `x` by the mean. -/
theorem projSec_eq_formula {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S}
    (hz : z ∈ A.deep x 0) :
    rd (A.neckQ x) (u z) (projSec A β a η z) = A.capAt β a η x z := by
  have hR := (hs (nodeOf x)).2 ha
  by_cases h : z ∈ A.deep x (lenAt a x / 2 - 1)
  · rw [projSec_of_mem hD hs ha h]
    exact rd_rdInv (A.neckQ_mem x) (A.neck_image x z hz.1) _
  · have h1 : projSec A β a η z = η z := projSec_of_not fun x' ha' h' => by
      have := hD.eq_of_mem hz (deep_mono (hs.le_len ha') h')
      subst this; exact h h'
    have hzx : z ≠ x.1 := fun e => h (e ▸ self_mem_deep x _)
    have hw : A.neck x z ≠ 0 := fun e => hzx ((A.neck x).injOn hz.1 (A.neck_mem x)
      (e.trans (A.neck_zero x).symm))
    set p := logE (A.neck x z) with hp
    have hp' : expPolar p = A.neck x z := expPolar_logE hw
    have hpt : A.neckPt x p = z := by rw [neckPt, hp', (A.neck x).left_inv hz.1]
    have hp0 : 0 ≤ p.1 := by
      refine le_of_norm_expPolar_le (T := 0) ?_
      rw [hp']; exact hz.2
    have hp1 : p.1 ≤ lenAt a x / 2 - 1 := by
      by_contra hc
      exact h (hpt ▸ (neckPt_mem_deep hp0).2 (not_le.1 hc).le)
    rw [h1, capAt, if_neg hzx, ← hp, formulaAt, neckFormula_near hβ hp1, nv, hpt]

include hD hs hβ in
/-- The reading of `π_a η` in polar coordinates. -/
lemma nv_projSec (hu : Continuous u) (hη : IsContSection u η) {x : nodalPts X}
    (ha : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.nv (projSec A β a η) x p = A.formulaAt β a η x p := by
  have hF : IsNeckFun (A.formulaAt β a η x) := isNeckFun_neckFormula hβ (hs.four_le ha) _
    (isNeckFun_nv hu hη x) (isNeckFun_nv hu hη (partner x))
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp)
  rw [nv, projSec_eq_formula hD hs hβ ha ((neckPt_mem_deep hp).2 hp), capAt,
    if_neg (A.neckPt_ne hp), h, hF.logE_expPolar]

include hD hs hβ in
/-- The value of `π_a η` at a nodal point. -/
lemma projSec_nodal {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) :
    rd (A.neckQ x) (u x.1) (projSec A β a η x.1) = A.meanAt a η x := by
  rw [projSec_eq_formula hD hs hβ ha (self_mem_deep x 0), capAt, if_pos rfl]

include hs hβ in
lemma continuousAt_capAt (hu : Continuous u) (hη : IsContSection u η) {x : nodalPts X}
    (ha : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ (A.neck x).source) (hz1 : ‖A.neck x z‖ < 1) :
    ContinuousAt (A.capAt β a η x) z := by
  have hF : IsNeckFun (A.formulaAt β a η x) := isNeckFun_neckFormula hβ (hs.four_le ha) _
    (isNeckFun_nv hu hη x) (isNeckFun_nv hu hη (partner x))
  have hc : ContinuousAt (A.neck x) z := (A.neck x).continuousAt hz
  by_cases hzx : z = x.1
  · subst hzx
    refine (continuousAt_const (y := A.meanAt a η x)).congr ?_
    have h1 : ∀ᶠ z in 𝓝 x.1, ‖A.neck x z‖ < Real.exp (-2 * Real.pi * (lenAt a x / 2 + 1)) := by
      have h0 : ‖A.neck x x.1‖ < Real.exp (-2 * Real.pi * (lenAt a x / 2 + 1)) := by
        rw [A.neck_zero, norm_zero]; exact Real.exp_pos _
      exact hc.norm.eventually (gt_mem_nhds h0)
    filter_upwards [h1, (A.neck x).open_source.mem_nhds hz] with z h2 h3
    by_cases h4 : z = x.1
    · rw [capAt, if_pos h4]
    · have hw : A.neck x z ≠ 0 := fun e => h4 ((A.neck x).injOn h3 (A.neck_mem x)
        (e.trans (A.neck_zero x).symm))
      rw [capAt, if_neg h4, formulaAt, neckFormula_far hβ]
      exact (lt_of_norm_expPolar_lt (by rw [expPolar_logE hw]; exact h2)).le
  · have hw : A.neck x z ≠ 0 := fun e => hzx ((A.neck x).injOn hz (A.neck_mem x)
      (e.trans (A.neck_zero x).symm))
    refine (ContinuousAt.comp (g := fun w => A.formulaAt β a η x (logE w))
      (hF.continuousAt_logE hw hz1) hc).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hzx] with z' h' using (if_neg h').symm

include hD hs hβ in
/-- **`π_a η` is continuous.** -/
theorem isContSection_projSec (hu : Continuous u) (hη : IsContSection u η) :
    IsContSection u (projSec A β a η) := by
  refine isContSection_of_rd hu fun z => ?_
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1)
  · obtain ⟨x, ha, hz⟩ := h
    have hR := hs.four_le ha
    have hz1 : ‖A.neck x z‖ < 1 := by
      refine lt_of_le_of_lt hz.2 ?_
      have h1 : Real.exp (-2 * Real.pi * (lenAt a x / 2 - 1)) < Real.exp 0 :=
        Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      rwa [Real.exp_zero] at h1
    refine ⟨A.neckQ x, A.neckQ_mem x, A.neck_image x z hz.1, ?_⟩
    refine (continuousAt_capAt hs hβ hu hη ha hz.1 hz1).congr ?_
    filter_upwards [(A.neck x).open_source.mem_nhds hz.1,
      ((A.neck x).continuousAt hz.1).norm.eventually (gt_mem_nhds hz1)] with z' h1 h2
    exact (projSec_eq_formula hD hs hβ ha ⟨h1, by simpa using h2.le⟩).symm
  · simp only [not_exists, not_and] at h
    refine ⟨chartAt E (u z), chartAt_mem (u z), mem_chart_source E (u z), ?_⟩
    refine (hη.continuousAt_rd hu (chartAt_mem (u z)) (mem_chart_source E (u z))).congr ?_
    have h1 : ∀ᶠ z' in 𝓝 z, ∀ x, a (nodeOf x) ≠ 0 → z' ∉ A.deep x (lenAt a x / 2 - 1) := by
      refine eventually_all.2 fun x => ?_
      by_cases ha : a (nodeOf x) = 0
      · exact Eventually.of_forall fun _ h' => absurd ha h'
      · have hR := hs.four_le ha
        filter_upwards [(isCompact_deep (A := A) (x := x) (σ := lenAt a x / 2 - 1)
          (by linarith)).isClosed.isOpen_compl.mem_nhds (h x ha)] with z' hz' _ using hz'
    filter_upwards [h1] with z' hz'
    rw [projSec_of_not hz']

include hD hs in
/-- **`π_a η` has equal values at the two points of a nodal pair**, if `u` and `η` have. -/
theorem isMatchingSection_projSec (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (hη : IsMatchingSection X η) : IsMatchingSection X (projSec A β a η) := by
  intro x y hxy
  let x' : nodalPts X := ⟨x, _, hxy, Sym2.mem_mk_left _ _⟩
  let y' : nodalPts X := ⟨y, _, hxy, Sym2.mem_mk_right _ _⟩
  have hy : y' = partner x' := mem_nodes_iff.1 hxy
  have hn : nodeOf y' = nodeOf x' := by rw [hy, nodeOf_partner]
  change projSec A β a η x'.1 = projSec A β a η y'.1
  by_cases ha : a (nodeOf x') = 0
  · rw [projSec_of_zero hD hs ha (self_mem_deep x' 0),
      projSec_of_zero hD hs (hn ▸ ha) (self_mem_deep y' 0)]
    exact hη x y hxy
  · rw [projSec_of_mem hD hs ha (self_mem_deep x' _),
      projSec_of_mem hD hs (hn ▸ ha) (self_mem_deep y' _), capAt, capAt, if_pos rfl, if_pos rfl,
      show u y'.1 = u x'.1 from (hun x y hxy).symm, A.neckQ_pair x' y' hxy, hy, meanAt_partner]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {o : NodeOrder X} {hδ : 0 < δ 0}

/-- The neck blocks of a section in the form used by `splicingProj_neck`. -/
lemma isNeckBlock_of_isRep {v : (A.blocks δ h0 hmono) 0} (hv : IsRep η v) (x : nodalPts X)
    (k : Fin (finrank ℝ E)) :
    IsNeckBlock (fun p => crd k (A.nv η x p)) (A.neckConst x k η) (neckBlock v x k) :=
  ⟨(hv.2 x k).1, (hv.2 x k).2⟩

include hD hs in
/-- **The local representatives of `π_a η`** are `π_a` of those of `η`, for every continuous
section with equal values at the nodal pairs. -/
theorem isRep_projSec (hu : Continuous u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (hη : IsContSection u η) (hm : IsMatchingSection X η) {v : (A.blocks δ h0 hmono) 0}
    (hv : IsRep η v) :
    IsRep (projSec A β a η) (A.splicingProj δ h0 hmono o hβ hδ a v) := by
  constructor
  · intro i k
    have e1 : discBlock (A.splicingProj δ h0 hmono o hβ hδ a v) i k = discBlock v i k :=
      congrFun (A.splicingProj_fst δ h0 hmono o hβ hδ a v) (i, k)
    have e2 : A.discRep i k (projSec A β a η) = A.discRep i k η := by
      funext p
      rw [discRep_apply, discRep_apply]
      by_cases hp : discCut p = 0
      · rw [hp, zero_mul, zero_mul]
      · rw [projSec_eq_self_of_near hs fun x => hD.disc i p x hp]
    rw [e1, e2]; exact hv.1 i k
  · intro x k
    have hnf : ∀ y : nodalPts X, IsNeckFun fun p => crd k (A.nv η y p) := fun y =>
      IsNeckFun.crd (isNeckFun_nv hu hη y) k
    have hcst : ∀ n, A.neckConst (o.snd n) k η = A.neckConst (o.fst n) k η := fun n => by
      rw [neckConst_eq, neckConst_eq, ← hun _ _ (o.mem_nodes n), ← A.neckQ_pair _ _ (o.mem_nodes n)]
      exact congrArg (fun w : E => crd k (rd (A.neckQ (o.fst n)) (u (o.fst n).1) w))
        (hm _ _ (o.mem_nodes n)).symm
    have key : ∀ w : ℝ × H 3 (Neck.δ_nonneg δ h0 hmono 0), a (nodeOf x) ≠ 0 →
        IsNeckBlock (neckFormula β (lenAt a x) (glTwist (a (nodeOf x)))
          (neckMean (lenAt a x) (fun p => crd k (A.nv η x p)) fun p => crd k (A.nv η (partner x) p))
          (fun p => crd k (A.nv η x p)) fun p => crd k (A.nv η (partner x) p))
          (neckMean (lenAt a x) (fun p => crd k (A.nv η x p))
            fun p => crd k (A.nv η (partner x) p)) w →
        w.1 = A.neckConst x k (projSec A β a η) ∧
          (H.val w.2 : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x k (projSec A β a η) := by
      intro w ha hw
      have hR := hs.four_le ha
      have hM : A.neckConst x k (projSec A β a η) =
          neckMean (lenAt a x) (fun p => crd k (A.nv η x p))
            fun p => crd k (A.nv η (partner x) p) := by
        rw [neckConst_eq, projSec_nodal hD hs hβ ha, meanAt,
          crd_vecMean (by linarith) (isNeckFun_nv hu hη x) (isNeckFun_nv hu hη (partner x))]
      refine ⟨hw.1.trans hM.symm, hw.2.trans (Eventually.of_forall fun p => ?_)⟩
      change Real.smoothTransition p.1 * _ = _
      rw [neckRep_apply, hM]
      rcases le_or_gt p.1 0 with hp | hp
      · rw [Real.smoothTransition.zero_of_nonpos hp, zero_mul, zero_mul]
      · congr 2
        have h1 := congrArg (crd k) (nv_projSec hD hs hβ hu hη ha hp.le)
        refine Eq.trans ?_ h1.symm
        rw [formulaAt, neckFormula_map, meanAt,
          crd_vecMean (by linarith) (isNeckFun_nv hu hη x) (isNeckFun_nv hu hη (partner x))]
    have key0 : a (nodeOf x) = 0 →
        neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) x k = neckBlock v x k →
        (neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) x k).1 =
            A.neckConst x k (projSec A β a η) ∧
          (H.val (neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) x k).2 : ℝ × ℝ → ℝ)
            =ᵐ[cyl] A.neckRep x k (projSec A β a η) := by
      intro ha h
      have e1 : A.neckConst x k (projSec A β a η) = A.neckConst x k η := by
        rw [neckConst_eq, projSec_of_zero hD hs ha (self_mem_deep x 0)]; rfl
      have e2 : A.neckRep x k (projSec A β a η) = A.neckRep x k η := by
        funext p
        rw [neckRep_apply, neckRep_apply, e1]
        rcases le_or_gt p.1 0 with hp | hp
        · rw [Real.smoothTransition.zero_of_nonpos hp, zero_mul, zero_mul]
        · rw [projSec_of_zero hD hs ha ((neckPt_mem_deep hp.le).2 hp.le)]
      rw [h, e1, e2]; exact hv.2 x k
    obtain ⟨n, hn⟩ := o.exists_eq x
    rcases hn with rfl | rfl
    · by_cases ha : a (nodeOf (o.fst n)) = 0
      · exact key0 ha (splicingProj_neck_zero (by rwa [o.nodeOf_fst] at ha) v k).1
      · refine key _ ha ?_
        have ha' : a n ≠ 0 := by rwa [o.nodeOf_fst] at ha
        have h := (splicingProj_neck (o := o) (hβ := hβ) (hδ := hδ) ha' (hs n).1 (hnf (o.fst n))
          (hnf (o.snd n)) (isNeckBlock_of_isRep hv (o.fst n) k)
          (by rw [← hcst n]; exact isNeckBlock_of_isRep hv (o.snd n) k)).1
        rw [lenAt, o.nodeOf_fst, o.partner_fst]
        exact h
    · by_cases ha : a (nodeOf (o.snd n)) = 0
      · exact key0 ha (splicingProj_neck_zero (by rwa [o.nodeOf_snd] at ha) v k).2
      · refine key _ ha ?_
        have ha' : a n ≠ 0 := by rwa [o.nodeOf_snd] at ha
        have h := (splicingProj_neck (o := o) (hβ := hβ) (hδ := hδ) ha' (hs n).1 (hnf (o.fst n))
          (hnf (o.snd n)) (isNeckBlock_of_isRep hv (o.fst n) k)
          (by rw [← hcst n]; exact isNeckBlock_of_isRep hv (o.snd n) k)).2
        rw [lenAt, o.nodeOf_snd, o.partner_snd, neckMean_comm]
        exact h

end Small

/-! ## 5. The invariance of the space of the sections and of `E_u` -/

/-- **The bound for `|a|`**: `1/2` if `σ ≤ 4/3`, and in general so small that `R/2 - 1 ≥ σ`. -/
def neckRadius (σ : ℝ) : ℝ := if σ ≤ 4 / 3 then 1 / 2 else glSmall (2 * σ + 2)

lemma neckRadius_pos (σ : ℝ) : 0 < neckRadius σ := by
  unfold neckRadius; split_ifs
  · norm_num
  · exact glSmall_pos _

lemma neckRadius_le (σ : ℝ) : neckRadius σ ≤ 1 / 2 := by
  unfold neckRadius; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma smallFor_of_lt {σ : ℝ} {a : X.nodes → ℂ} (ha : ‖a‖ < neckRadius σ) : SmallFor σ a := by
  intro n
  have h1 : ‖a n‖ < neckRadius σ := lt_of_le_of_lt (norm_le_pi_norm a n) ha
  have h2 : ‖a n‖ < 1 / 2 := lt_of_lt_of_le h1 (neckRadius_le σ)
  refine ⟨h2, fun h0 => ?_⟩
  unfold neckRadius at h1
  split_ifs at h1 with hσ
  · have h3 : Real.exp 2 - Real.exp 1 < glLength (a n) := by
      have h4 : (2 : ℝ) < ‖a n‖⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 h0)]; norm_num at h2 ⊢; exact h2
      have h5 : glLength (a n) = Real.exp (‖a n‖⁻¹) - Real.exp 1 := by
        simp [glLength, Neck.expProfile]
      rw [h5]
      linarith [Real.exp_lt_exp.2 h4]
    have h6 : (14 / 3 : ℝ) < Real.exp 2 - Real.exp 1 := by
      have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h8 := Real.exp_one_gt_d9
      rw [h7]; nlinarith
    linarith
  · have := lt_glLength h0 h1; linarith

section Invariant

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {o : NodeOrder X}
  {hβ : IsCutoff β} {hδ : 0 < δ 0} {σ : ℝ} {T : Set X.S}
  (hu : Continuous u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)

include hu hun in
/-- **The representatives of the sections are mapped to such by `π_a`.** -/
theorem sectionsSub_invariant (hD : A.DeepNecks σ T) :
    A.SplicingInvariant δ h0 hmono o hβ hδ (A.sectionsSub δ h0 hmono) (neckRadius σ) := by
  rintro a ha v ⟨η, hc, hm, hr⟩
  have hs := smallFor_of_lt ha
  exact ⟨projSec A β a η, isContSection_projSec hD hs hβ hu hc,
    isMatchingSection_projSec hD hs hun hm, isRep_projSec hD hs hβ hu hun hc hm hr⟩

include hu hun in
/-- **The space of the sections is invariant under `π_a`, `|a| < r`.** -/
theorem sectionSpace_invariant (hD : A.DeepNecks σ T) :
    A.SplicingInvariant δ h0 hmono o hβ hδ (A.sectionSpace δ h0 hmono) (neckRadius σ) :=
  (sectionsSub_invariant hu hun hD).closure

variable {C : LinearConstraints X E}

include hu hun in
/-- **`E_u` is invariant under `π_a`, `|a| < r`**: the points of `Σ` lie outside the deep parts of
the necks. -/
theorem constraintSpace_invariant (hD : A.DeepNecks σ T) (hC : ∀ l, C.pt l ∈ T) :
    A.SplicingInvariant δ h0 hmono o hβ hδ (A.constraintSpace δ h0 hmono C) (neckRadius σ) := by
  refine SplicingInvariant.closure ?_
  rintro a ha v ⟨η, hc, hm, hr, hl⟩
  have hs := smallFor_of_lt ha
  refine ⟨projSec A β a η, isContSection_projSec hD hs hβ hu hc,
    isMatchingSection_projSec hD hs hun hm, isRep_projSec hD hs hβ hu hun hc hm hr, fun l => ?_⟩
  rw [projSec_eq_self_of_near hs fun x => Set.disjoint_left.1 (hD.pts x) (hC l)]
  exact hl l

include hu hun in
/-- **`π_a` does not depend on the order of the nodal pairs**, on the space of the sections. -/
theorem splicingProj_order (hD : A.DeepNecks σ T) (o' : NodeOrder X) {a : X.nodes → ℂ}
    (ha : ‖a‖ < neckRadius σ) {v : (A.blocks δ h0 hmono) 0} (hv : v ∈ A.sectionSpace δ h0 hmono) :
    A.splicingProj δ h0 hmono o hβ hδ a v = A.splicingProj δ h0 hmono o' hβ hδ a v := by
  have hcl : IsClosed {v : (A.blocks δ h0 hmono) 0 |
      A.splicingProj δ h0 hmono o hβ hδ a v = A.splicingProj δ h0 hmono o' hβ hδ a v} :=
    isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  refine hcl.closure_subset_iff.2 ?_ hv
  rintro w ⟨η, hc, hm, hr⟩
  have hs := smallFor_of_lt ha
  exact (isRep_projSec (o := o) (hδ := hδ) hD hs hβ hu hun hc hm hr).unique
    (isRep_projSec (o := o') (hδ := hδ) hD hs hβ hu hun hc hm hr)

variable (δ h0 hmono o hβ hδ) in
/-- **The sc-smooth splicing of all the nodes on the sc-Banach space of the sections.** -/
def sectionSplicing (hd : A.SectionsDense δ h0 hmono) (hD : A.DeepNecks σ T) :
    ScSplicing (ScBanach.const (X.nodes → ℂ)) (A.sectionSc δ h0 hmono hd) univ :=
  subspaceSplicing (o := o) (hβ := hβ) (hδ := hδ) hd (neckRadius_le σ)
    (sectionSpace_invariant hu hun hD)

variable (δ h0 hmono o hβ hδ C) in
/-- **The sc-smooth splicing of all the nodes on `E_u`** (memoir p. 68). -/
def constraintSplicing (hd : A.ConstraintsDense δ h0 hmono C) (hD : A.DeepNecks σ T)
    (hC : ∀ l, C.pt l ∈ T) :
    ScSplicing (ScBanach.const (X.nodes → ℂ)) (A.constraintSc δ h0 hmono C hd) univ :=
  subspaceSplicing (o := o) (hβ := hβ) (hδ := hδ) hd (neckRadius_le σ)
    (constraintSpace_invariant hu hun hD hC)

end Invariant

end HolAtlas

end GWMemoir.General
