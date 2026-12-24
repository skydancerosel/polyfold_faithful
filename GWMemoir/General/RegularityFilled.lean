import GWMemoir.General.RegularityExponential
import GWMemoir.General.FredholmCRSectionFiller

/-!
# The regularizing property of the filled Cauchy–Riemann section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102), (4.4) and
Proposition 4.12; Hofer, Wysocki, Zehnder, *Polyfold and Fredholm Theory* (2021), Definition 3.1.16.

Let `f̂` be the filled section of a good uniformizing family.  If `p = (a, v, η)` is of level `n` and `f̂(p)` is of
level `n + 1`, then `p` is of level `n + 1`.  The two equations of (4.4) are used:

* `ρ_a f̂(a, v, η) = f̂(a, v, π_a η)`, and `f̂(a, v, π_a η)` is `∂̄_J` of the stable map `α_{(a, v, π_a η)}` in the lifted
  family.  By the regularity of stable maps (`StableMap.regularity`) this map is of class `(3 + n + 1, δ_{n+1})`, hence
  so are `⊕_a η` and `π_a η`.
* `(∂_s + J(u(x)) ∂_t) ⊖_a η` is the hat anti-gluing of `f̂(a, v, η)`.  A solution of class `(3 + n + 1, δ_{n+1})` of this
  linear equation on the cylinders exists and is unique, hence `η - π_a η` is of this class.

The sections in `U` are assumed to be within the radius of the exponential map (`GoodData.IsWithinExpRadius`).

## Main results

* `HolAtlas.gluedCR_projSec`, **`HolAtlas.projForm_filledCR_eq`**: `ρ_a f̂(a, v, η) = f̂(a, v, π_a η)`.
* `GoodData.secOf_fillBase`, `GoodData.fill_fillBase`: the same on the sc-Banach spaces.
* **`GoodData.secClass_of_fill_mem_params`**: the glued part.
* **`GoodData.eq_projSec_add`**: the anti-glued part.
* **`GoodData.fill_regularizing`**, **`GoodData.prop_4_7_fill`**: Proposition 4.7 for the filled section.
* `GoodData.params_regularizing`: the case of the points of `O`; `GoodData.mem_smooth_of_fill_eq_zero`: the solutions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The filled section at `(a, v, π_a η)` -/

namespace HolAtlas

section Proj

variable {n : ℕ} {X : NodalSurface n} {u : X.S → Q} {A : HolAtlas (E := E) X u}
  {β : ℝ → ℝ} {a : X.nodes → ℂ} {σ : ℝ} {T : Set X.S}
  (hβ : IsCutoff β) (hD : A.DeepNecks σ T) (hs : SmallFor σ a)

include hD hs in
/-- `π_a η = η` near the points outside the parts `s ≥ R/2 - 1` of the necks. -/
lemma projSec_eventuallyEq {η : Section E X} {z : X.S}
    (hz : ∀ x, a (nodeOf x) ≠ 0 → z ∉ A.deep x (lenAt a x / 2 - 1)) :
    projSec A β a η =ᶠ[𝓝 z] η := by
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ x, a (nodeOf x) ≠ 0 → z' ∉ A.deep x (lenAt a x / 2 - 1) := by
    refine eventually_all.2 fun x => ?_
    by_cases ha : a (nodeOf x) = 0
    · exact Eventually.of_forall fun _ h' => absurd ha h'
    · have hR := hs.four_le ha
      filter_upwards [(isCompact_deep (A := A) (x := x) (σ := lenAt a x / 2 - 1)
        (by linarith)).isClosed.isOpen_compl.mem_nhds (hz x ha)] with z' hz' _ using hz'
  filter_upwards [h1] with z' hz' using projSec_of_not hz'

include hD hs in
/-- The reading of `π_a η` near a point `s = 0` of a neck. -/
lemma nv_projSec_eventuallyEq {η : Section E X} {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 = 0) : A.nv (projSec A β a η) x =ᶠ[𝓝 p] A.nv η x := by
  have hR := hs.four_le hx
  have hz : ∀ x', a (nodeOf x') ≠ 0 → A.neckPt x p ∉ A.deep x' (lenAt a x' / 2 - 1) := fun x' hx' h' => by
    have h0 : A.neckPt x p ∈ A.deep x 0 := (neckPt_mem_deep hp.ge).2 hp.ge
    have := hD.eq_of_mem h0 (deep_mono (hs.le_len hx') h')
    subst this
    have := (neckPt_mem_deep hp.ge).1 h'
    linarith
  filter_upwards [(A.continuousAt_neckPt (x := x) hp.ge).eventually (projSec_eventuallyEq (β := β) (η := η) hD hs hz)]
    with q hq
  rw [nv, nv, hq]

include hβ hD hs in
/-- `⊕_a (π_a η) = ⊕_a η` on the necks, near all points with `0 ≤ s ≤ R`. -/
lemma glueH_projSec_eventuallyEq (hA : A.DisjointNecks) (hu : Continuous u) {η : Section E X}
    (hη : IsContSection u η) (hm : IsMatchingSection X η) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (lenAt a x)) :
    A.glueH β a (projSec A β a η) x =ᶠ[𝓝 p] A.glueH β a η x := by
  have hR := hs.four_le hx
  have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
  rcases hp.1.eq_or_lt with h0 | h0
  · filter_upwards [nv_projSec_eventuallyEq (β := β) (η := η) hD hs hx h0.symm,
      (continuous_fst.tendsto p).eventually (gt_mem_nhds (show p.1 < 1 by linarith))] with q hq hq1
    have hb : βa β (lenAt a x) q.1 = 1 := Neck.βa_one hβ (by linarith)
    simp only [glueH, glueVal, hb, hq, sub_self, zero_smul]
  rcases hp.2.eq_or_lt with h1 | h1
  · have hc : Tendsto (fun q : ℝ × ℝ => ((lenAt a x - q.1, glTwist (a (nodeOf x)) - q.2) : ℝ × ℝ)) (𝓝 p)
        (𝓝 (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)) :=
      (Continuous.prodMk (continuous_const.sub continuous_fst) (continuous_const.sub continuous_snd)).tendsto p
    filter_upwards [hc.eventually (nv_projSec_eventuallyEq (β := β) (η := η) hD hs hx' (by simp only; linarith)),
      (continuous_fst.tendsto p).eventually (lt_mem_nhds (show lenAt a x - 1 < p.1 by linarith))] with q hq hq1
    have hb : βa β (lenAt a x) q.1 = 0 := Neck.βa_zero hβ (by linarith)
    simp only [glueH, glueVal, hb, hq, zero_smul]
  · filter_upwards [(continuous_fst.tendsto p).eventually (lt_mem_nhds h0),
      (continuous_fst.tendsto p).eventually (gt_mem_nhds h1)] with q hq0 hq1
    have h2 := congrFun (congrFun (congrArg Prod.snd (totalGlue_projSec (β := β) hA hβ hD hs hu hη hm)) x) q
    rwa [totalGlue_neck hx ⟨hq0.le, hq1.le⟩, totalGlue_neck hx ⟨hq0.le, hq1.le⟩] at h2

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {j' : AlmostComplexStructure E2 X.S}

include hβ hD hs in
/-- **The Cauchy–Riemann section over `S_a` depends only on `⊕_a η`.** -/
theorem gluedCR_projSec (hA : A.DisjointNecks) (hu : Continuous u) {η : Section E X}
    (hη : IsContSection u η) (hm : IsMatchingSection X η) :
    A.gluedCR J L β a j' (projSec A β a η) = A.gluedCR J L β a j' η := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · simp only [gluedCR]
    by_cases hz : z ∈ A.glueCore a
    · rw [if_pos hz, if_pos hz]
      have hz' : ∀ x, a (nodeOf x) ≠ 0 → z ∉ A.deep x (lenAt a x / 2 - 1) := fun x hx h' => by
        have hR := hs.four_le hx
        refine hz x hx ⟨h'.1, h'.2.trans_lt ?_⟩
        have h1 : Real.exp (-2 * Real.pi * (lenAt a x / 2 - 1)) < Real.exp 0 :=
          Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
        rwa [Real.exp_zero] at h1
      have he := projSec_eventuallyEq (β := β) (η := η) hD hs hz'
      by_cases hn : z ∈ nodalPts X
      · rw [crSection_node hn, crSection_node hn]
      · have h2 : expMap L u (projSec A β a η) =ᶠ[𝓝 z] expMap L u η := by
          filter_upwards [he] with y hy
          simp only [expMap, vecAt, hy]
        have h3 : dbarStr J j' (expMap L u (projSec A β a η)) z = dbarStr J j' (expMap L u η) z := by
          have h4 : (dAt (expMap L u (projSec A β a η)) z : E2 →L[ℝ] E) = dAt (expMap L u η) z := h2.mfderiv_eq
          rw [dbarStr, dbarStr, h4, h2.self_of_nhds]
        rw [crSection_off hn, crSection_off hn, h3, he.self_of_nhds]
    · rw [if_neg hz, if_neg hz]
  · simp only [gluedCR]
    by_cases h : a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)
    · rw [if_pos h, if_pos h]
      have he := glueH_projSec_eventuallyEq hβ hD hs hA hu hη hm h.1 h.2
      rw [crNeck, crNeck, he.fderiv_eq, he.self_of_nhds]
    · rw [if_neg h, if_neg h]

variable {d : ℝ} {η : Section E X}

/-- **`ρ_a f̂(a, v, η) = f̂(a, v, π_a η)`.** -/
theorem projForm_filledCR_eq (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η)
    (hS : A.IsSeparated) (hA : A.DisjointNecks) (hβ : IsCutoff β) (hc : IsContSection u η)
    (hmη : IsMatchingSection X η) (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (h : A.CRAdmissible J L β a j' η) :
    A.projForm (ComplexAlong.of J hu) β a (A.filledCR J L β a (ComplexAlong.of J hu) j' η) =
      A.filledCR J L β a (ComplexAlong.of J hu) j' (projSec A β a η) := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have hpp : projSec A β a (projSec A β a η) = projSec A β a η := by
    rw [projSec_eq_unglue hA ha hβ hD hs hu.continuous (isContSection_projSec hD hs hβ hu.continuous hc),
      totalGlue_projSec hA hβ hD hs hu.continuous hc hmη, ← projSec_eq_unglue hA ha hβ hD hs hu.continuous hc]
  have h0 := (projSec_eq_self_iff_antiGlue hβ hD hs hu.continuous
    (isContSection_projSec hD hs hβ hu.continuous hc)).1 hpp
  rw [filledCR_eq_localCR h0, localCR, gluedCR_projSec hβ hD hs hA hu.continuous hc hmη,
    projForm_eq_unglue hA ha hβ hD hs (isForm_filledCR hu hm hd hd' hη hS hA hβ ha h),
    hatTotalGlue_filledCR hu hm hd hd' hη hS hA hβ hβ.smooth ha h]

end Proj

end HolAtlas

/-! ## 2. The two parts of `η` -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {J : AlmostComplexStructure E Q} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- The section of `(a, v, π_a η)` is `π_a η`. -/
theorem secOf_fillBase {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    D.secOf ((D.fillBase J o hβ).r p) = HolAtlas.projSec D.A β p.1 (D.secOf p) := by
  have hs := HolAtlas.smallFor_of_lt hp.2
  have h1 := HolAtlas.isRep_projSec D.deep hs hβ (o := o) (hδ := D.centre.pos) α.continuous
    α.matching (D.isContSection_sec p.2.2) (D.isMatching_sec p.2.2) (D.isRep_sec p.2.2)
  have h2 : D.A.splicingProj δ D.centre.pos.le D.centre.mono o hβ D.centre.pos p.1 p.2.2.1 =
      ((D.parSplicing o hβ).proj p.1 p.2).2.1 :=
    ((D.A.sectionInsertion δ D.centre.pos.le D.centre.mono o hβ D.centre.pos).projOn_val D.constr_dense
      (HolAtlas.constraintSpace_invariant α.continuous α.matching D.deep D.constr_pt_mem) hp.2 p.2.2).symm
  rw [h2] at h1
  rw [fillBase_apply]
  exact HolAtlas.IsRep.section_unique α.continuous (D.isContSection_sec _)
    (HolAtlas.isContSection_projSec D.deep hs hβ α.continuous (D.isContSection_sec p.2.2)) (D.isRep_sec _) h1

private lemma level_mem_range {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Φ : P1FibFam V) (a : V) {k : ℕ} {w : Φ.X 0} (h : w ∈ range (Φ.X.toBase k)) :
    Φ.P a 0 w ∈ range (Φ.X.toBase k) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨Φ.P a k w, (Φ.P a).toBase_comm k w⟩

/-- `ρ_a` preserves the levels. -/
lemma hatRho_mem_level (a : α.dom.nodes → ℂ) {k : ℕ} {w : D.Fu J 0} (h : w ∈ range ((D.Fu J).toBase k)) :
    D.hatRho J o hβ a w ∈ range ((D.Fu J).toBase k) := level_mem_range (D.hatFam J o hβ) a h

variable (hU : D.IsShort J)

/-- **`f̂(a, v, π_a η) = ρ_a f̂(a, v, η)`.** -/
theorem fill_fillBase {p : D.ParSp 0} (hp : p ∈ D.fillOpen J o hβ) :
    fill hβ hU ((D.fillBase J o hβ).r p) = D.hatRho J o hβ p.1 (fill hβ hU p) := by
  have hp' := fillOpen_subset o hβ hp
  have hr := params_subset_fillDom o hβ (p1bg_r_mem_O (D.fillBase J o hβ) hp)
  refine D.centre.form_injective (JJ := D.JJ J) ?_
  refine (formOf_fill hβ hU hr).trans (Eq.trans ?_ (formOf_hatRho o hβ hp'.2 _).symm)
  rw [formOf_fill hβ hU hp', secOf_fillBase hp']
  exact (HolAtlas.projForm_filledCR_eq D.centre.smooth D.centre.matching (D.centre.nonneg 0) (D.centre.lt 0)
    (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ (D.isContSection_sec _)
    (D.isMatching_sec _) D.deep (crAdmissible hβ hU hp').1 (crAdmissible hβ hU hp').2).symm

variable (hT : SmallDiskStructure.TorusConstituents α.dom) (hR : D.IsWithinExpRadius)

include hU hT hR in
/-- **The glued part**: if `q = (a, v, η) ∈ O` is of level `n` and `f̂(q)` is of level `n + 1`, then `η` is of class
`(3 + n + 1, δ_{n+1})`. -/
theorem secClass_of_fill_mem_params (q : D.params o hβ) {n : ℕ} (hq : SecClass (3 + n) (δ n) α.u (D.secOf q.1))
    (h : fill hβ hU q.1 ∈ range ((D.Fu J).toBase (n + 1))) :
    SecClass (3 + n + 1) (δ (n + 1)) α.u (D.secOf q.1) := by
  have hw : fill hβ hU q.1 ∈ hatFibre J q (n + 1) := mem_hatFibre_iff.2 ⟨fill_mem_hatTotal hU q.2, h⟩
  have h1 : FormClass (fam hT q).u (3 + n) (δ (n + 1)) (stableCR J (fam hT q)) := by
    have h2 := (liftFibreEquiv hT hU q le_rfl hq ⟨_, hw⟩).2.2.2
    rw [liftFibreEquiv_apply, liftForm_fill] at h2
    have e : 2 + (n + 1) = 3 + n := by omega
    rw [← e]; exact h2
  have h3 : MapClass (E := E) (3 + n + 1) (δ (n + 1)) (fam hT q).u :=
    StableMap.regularity (J := J) (fam hT q) (Nat.le_add_right 3 n) (D.centre.pos.trans_le (D.centre.mono.monotone (Nat.zero_le n))) (D.centre.mono n.lt_succ_self).le
      (D.centre.lt (n + 1)) (mapClass_fam hT q hq) h1
  have hcu : MapClass (E := E) (3 + n + 1) (δ (n + 1)) α.u := D.centre.regular.cls (n + 1)
  have hsm : D.𝒟.SmallOnDisks D.L D.A.neckQ α.u (D.secOf q.1) := D.ψ_eq ▸ small_secOf q
  have h4 : MapClass (E := E) (X := (fam hT q).dom) (3 + n + 1) (δ (n + 1))
      (D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u) :=
    SmallDiskStructure.mapClass_gluedMap (agreesOn_str q) hβ hsm.charts (longNecks_toPlumbing _) (by omega) hcu
  obtain ⟨ρ, hρ⟩ := hR
  have h5 : SecClass (X := (fam hT q).dom) (3 + n + 1) (δ (n + 1)) (D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u)
      (D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1)) := by
    refine secClass_of_mapClass_expMap (L := D.L) ρ (by omega) h4 (fun z => ?_) ?_
    · exact SmallDiskStructure.metricNorm_glueSection_lt D.isGluingData hβ D.centre.smooth
        (D.isContSection_sec _) (D.isMatching_sec _) hsm glueCharts_flat (hρ _ (sec_mem_U q)) z
    · have e : expMap D.L (D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u)
          (D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1)) = (fam hT q).u :=
        funext fun z => (fam_u_eq hT q z).symm
      rw [e]; exact h3
  exact (SmallDiskStructure.secClass_glueSection_iff D.isGluingData hβ D.deep (smallFor_gl q) (agreesOn_str q)
    (by omega) (D.centre.nonneg _) hcu ⟨D.isContSection_sec _, D.isMatching_sec _, projSec_secOf q⟩).1 h5

/-- **The anti-glued part**: if `f̂(a, v, η)` is of level `n + 1`, then `η = π_a η + η'` with `η'` of class
`(3 + n + 1, δ_{n+1})`. -/
theorem eq_projSec_add {p : D.ParSp 0} (hp : p ∈ D.fillOpen J o hβ) {n : ℕ}
    (h : fill hβ hU p ∈ range ((D.Fu J).toBase (n + 1))) :
    ∃ η' : Section E α.dom, SecClass (3 + n + 1) (δ (n + 1)) α.u η' ∧
      D.secOf p = HolAtlas.projSec D.A β p.1 (D.secOf p) + η' := by
  have hp' := fillOpen_subset o hβ hp
  have hs := HolAtlas.smallFor_of_lt hp'.2
  have ha : ∀ i, ‖p.1 i‖ < 1 / 2 := fun i => (hs i).1
  have hl : fillComplement o hβ hU p ∈ range ((D.Fu J).toBase (n + 1)) := by
    obtain ⟨w, hw⟩ := h
    obtain ⟨w', hw'⟩ := hatRho_mem_level (o := o) (hβ := hβ) p.1 ⟨w, hw⟩
    exact ⟨w - w', by rw [map_sub, hw, hw']; rfl⟩
  obtain ⟨η', h1, h2, h3, -, h5⟩ := HolAtlas.exists_hatCap_antiCR_eq (J := J) (k := 2 + (n + 1))
    (δ := δ (n + 1)) D.centre.sep D.isGluingData.disjointNecks hβ D.deep hs D.centre.smooth
    D.centre.matching (D.centre.pos.trans_le (D.centre.mono.monotone (Nat.zero_le _))) (D.centre.lt _) (by omega)
    (D.isForm_formOf J (fillComplement o hβ hU p)) (D.centre.mem_forms_level.1 hl)
    (by rw [← formOf_hatRho o hβ hp'.2, hatRho_fillComplement o hβ hU hp', map_zero])
  have h1' : SecClass (3 + n + 1) (δ (n + 1)) α.u η' := by
    have e : 2 + (n + 1) + 1 = 3 + n + 1 := by omega
    rw [← e]; exact h1
  refine ⟨η', h1', ?_⟩
  set η := D.secOf p with hη
  set η₁ := HolAtlas.projSec D.A β p.1 η with hη₁
  have k0 : SecClass 3 (δ 0) α.u η := D.centre.secClass_sec _
  have k1 : SecClass 3 (δ 0) α.u η₁ := by
    rw [hη₁, hη, ← secOf_fillBase (J := J) (o := o) (hβ := hβ) hp']; exact D.centre.secClass_sec _
  have k2 : SecClass 3 (δ 0) α.u η' := h1'.mono (by omega) (D.centre.nonneg 0) (D.centre.mono.monotone (Nat.zero_le _))
  have hcu := D.centre.regular.cls 0
  have c0 := k0.isContSection le_rfl α.continuous
  have c1 := k1.isContSection le_rfl α.continuous
  have c2 := k2.isContSection le_rfl α.continuous
  have hr := p1bg_r_mem_O (D.fillBase J o hβ) hp
  have hfix : HolAtlas.projSec D.A β p.1 η₁ = η₁ := by
    have := projSec_secOf (⟨_, hr⟩ : D.params o hβ)
    have e := secOf_fillBase (J := J) (o := o) (hβ := hβ) hp'
    change HolAtlas.projSec D.A β p.1 (D.secOf ((D.fillBase J o hβ).r p)) = D.secOf ((D.fillBase J o hβ).r p) at this
    rwa [e] at this
  have m1 : IsMatchingSection α.dom η₁ := by
    rw [hη₁, hη, ← secOf_fillBase (J := J) (o := o) (hβ := hβ) hp']; exact D.isMatching_sec _
  set ζ := (η + (-1 : ℝ) • η₁) + (-1 : ℝ) • η' with hζ
  have k3 : SecClass 3 (δ 0) α.u (η + (-1 : ℝ) • η₁) := k0.add le_rfl hcu (k1.smul _)
  have k4 : SecClass 3 (δ 0) α.u ζ := k3.add le_rfl hcu (k2.smul _)
  have mζ : IsMatchingSection α.dom ζ := fun x y hxy => by
    have a0 := D.isMatching_sec p.2.2 x y hxy
    have a1 := m1 x y hxy
    have a2 := h2 x y hxy
    change (D.secOf p x + (-1 : ℝ) • η₁ x) + (-1 : ℝ) • η' x = (D.secOf p y + (-1 : ℝ) • η₁ y) + (-1 : ℝ) • η' y
    rw [a1, a2, show D.secOf p x = D.secOf p y from a0]
  have hanti1 := (HolAtlas.projSec_eq_self_iff_antiGlue hβ D.deep hs α.continuous c1).1 hfix
  have key : ∀ x, p.1 (nodeOf x) ≠ 0 → ∀ z, D.A.antiCR J β p.1 ζ x z = 0 := fun x hx z => by
    have e1 : D.A.antiCR J β p.1 η₁ x z = 0 := by
      have h8 : D.A.antiGlue β p.1 η₁ x = fun _ => 0 := funext (hanti1 x hx)
      rw [HolAtlas.antiCR, h8]; simp
    have e2 : D.A.antiCR J β p.1 η' x z = D.A.antiCR J β p.1 η x z := by
      have h9 := HolAtlas.hatAntiGlue_hatCap (A := D.A) (JJ := D.JJ J)
        (K := D.A.antiCR J β p.1 η') D.isGluingData.disjointNecks ha hβ
        (HolAtlas.antiCR_periodic η') (HolAtlas.antiCR_partner hβ D.centre.matching η') hx z
      rw [h5, hatAntiGlue_fillComplement o hβ hU hp' hx] at h9
      exact h9.symm
    rw [hζ, HolAtlas.antiCR_add_smul D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) k3 k2 D.centre.sep hβ ha _ hx,
      HolAtlas.antiCR_add_smul D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) k0 k1 D.centre.sep hβ ha _ hx,
      e1, e2]
    module
  have hz1 : HolAtlas.projSec D.A β p.1 ζ = ζ :=
    (HolAtlas.projSec_eq_self_iff_antiGlue hβ D.deep hs α.continuous (k4.isContSection le_rfl α.continuous)).2
      fun x hx z => HolAtlas.antiGlue_eq_zero (J := J) D.centre.smooth D.centre.matching (D.centre.nonneg 0)
        (D.centre.lt 0) k4 D.centre.sep hβ (k4.isContSection le_rfl α.continuous) mζ ha hx (key x hx) z
  have hz2 : HolAtlas.projSec D.A β p.1 ζ = 0 := by
    have c1' := (k1.smul (-1 : ℝ)).isContSection le_rfl α.continuous
    have c2' := (k2.smul (-1 : ℝ)).isContSection le_rfl α.continuous
    rw [hζ, HolAtlas.projSec_add hβ D.deep hs α.continuous (k3.isContSection le_rfl α.continuous) c2',
      HolAtlas.projSec_add hβ D.deep hs α.continuous c0 c1', HolAtlas.projSec_smul D.deep hs,
      HolAtlas.projSec_smul D.deep hs, hfix, h3, smul_zero, add_zero, ← hη₁, neg_one_smul, add_neg_cancel]
  have hz3 : ζ = 0 := hz1.symm.trans hz2
  have : η = η₁ + η' + ζ := by rw [hζ]; module
  rw [this, hz3, add_zero]

/-! ## 3. Proposition 4.7 -/

include hU hT hR in
/-- **The filled section is regularizing**: if `p` is of level `n` and `f̂(p)` is of level `n + 1`, then `p` is of
level `n + 1`. -/
theorem fill_regularizing {n : ℕ} (x : D.ParSp n) (hx : D.ParSp.toBase n x ∈ D.fillOpen J o hβ)
    (h : fill hβ hU (D.ParSp.toBase n x) ∈ range ((D.Fu J).toBase (n + 1))) :
    D.ParSp.toBase n x ∈ range (D.ParSp.toBase (n + 1)) := by
  set p := D.ParSp.toBase n x with hp
  have hp' := fillOpen_subset o hβ hx
  -- the point `(a, v, π_a η)`
  have hr := p1bg_r_mem_O (D.fillBase J o hβ) hx
  obtain ⟨y, hy⟩ : (D.fillBase J o hβ).r p ∈ range (D.ParSp.toBase n) :=
    (D.fillBase J o hβ).r.isScSmooth.isSc1.isSc0.mem_range n x hx
  have h1 : SecClass (3 + n) (δ n) α.u (D.secOf ((D.fillBase J o hβ).r p)) := by
    rw [← hy]; exact secClass_secOf_toBase y
  have h2 : fill hβ hU ((D.fillBase J o hβ).r p) ∈ range ((D.Fu J).toBase (n + 1)) := by
    rw [fill_fillBase hU hx]; exact hatRho_mem_level p.1 h
  have h3 := secClass_of_fill_mem_params hU hT hR ⟨_, hr⟩ h1 h2
  obtain ⟨η', h4, h5⟩ := eq_projSec_add hU hx h
  have h6 : SecClass (3 + n + 1) (δ (n + 1)) α.u (D.secOf p) := by
    rw [h5, ← secOf_fillBase (J := J) (o := o) (hβ := hβ) hp']
    exact h3.add (by omega) (D.centre.regular.cls (n + 1)) h4
  obtain ⟨w, hw⟩ := D.mem_level_of_incE ((D.centre.mem_sections_level (n := n + 1)).2 h6)
  refine ⟨(x.1, x.2.1, w), ?_⟩
  rw [hp, ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (ScBanach.const_toBase _ _ _).trans (ScBanach.const_toBase _ _ _).symm
  · exact (ScBanach.const_toBase _ _ _).trans (ScBanach.const_toBase _ _ _).symm
  · refine hw.trans ?_
    rw [hp, ScBanach.prod_toBase, ScBanach.prod_toBase]

include hT hR in
/-- **Proposition 4.7 for the filled section** `f̂`, on every open subset of the domain of the retraction
`(a, v, η) ↦ (a, v, π_a η)`: it is sc-smooth and regularizing. -/
theorem prop_4_7_fill {W : Set (D.ParSp 0)} (hW : IsOpen W) :
    Prop_4_7 (D.fillOpen J o hβ ∩ W) (fill hβ hU) := by
  have hdom : IsScDomain D.ParSp (D.fillOpen J o hβ ∩ W) := by
    have h := (isScDomain_univ D.ParSp).inter_isOpen ((D.fillBase J o hβ).isOpen.inter hW)
    rwa [univ_inter] at h
  exact ⟨(isScSmooth_fill hβ hU).of_subset hdom (inter_subset_left.trans (fillOpen_subset o hβ)),
    fun n x hx h => fill_regularizing hU hT hR x hx.1 h⟩

include hU hT hR in
/-- **The Cauchy–Riemann section is regularizing on `O`**: if `(a, v, η) ∈ O` is of level `n` and the principal part
of the section at this point is of level `n + 1`, then `(a, v, η)` is of level `n + 1`. -/
theorem params_regularizing {n : ℕ} (x : D.ParSp n) (hx : D.ParSp.toBase n x ∈ D.params o hβ)
    (h : fill hβ hU (D.ParSp.toBase n x) ∈ range ((D.Fu J).toBase (n + 1))) :
    D.ParSp.toBase n x ∈ range (D.ParSp.toBase (n + 1)) :=
  fill_regularizing hU hT hR x (p1bg_mem_O_U (D.fillBase J o hβ) hx) h

include hT hR in
/-- **The solutions of `f̂ = 0` are smooth points.** -/
theorem mem_smooth_of_fill_eq_zero {p : D.ParSp 0} (hp : p ∈ D.fillOpen J o hβ) (h : fill hβ hU p = 0) :
    p ∈ D.ParSp.smooth := by
  refine D.ParSp.mem_smooth_iff.2 fun n => ?_
  induction n with
  | zero => exact ⟨p, rfl⟩
  | succ n ih =>
    obtain ⟨x, rfl⟩ := ih
    exact fill_regularizing hU hT hR x hp ⟨0, by rw [h, map_zero]⟩

end GoodData

end GWMemoir.General
