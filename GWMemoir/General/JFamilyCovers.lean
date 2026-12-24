import GWMemoir.General.JFamilySections
import GWMemoir.General.OrientationTypeCover

/-!
# Coverings by good uniformizing families for a path of almost complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017),
Definition 3.6, Proposition 3.10, Theorem 1.12 with the paragraph after Remark 1.13, Appendix 5.11.

Let `J_t` be the path of `CayleyPath`.  Since `[0, 1] × Q` is compact there is a radius such that the maps `Γ` for all
structures `J_t` are invertible along the shorter vectors, and such that these vectors satisfy the conditions for the estimates of
Chapter 4 for `J_0` and `J_1`.  Good data whose sections are shorter than this radius give families for the whole path
(`PathChart`).

## Main results

* **`CayleyPath.eventually_transportUnits`**: near the vectors `0 ∈ T_q Q` the maps `Γ` are invertible for all `J_t`;
* **`CayleyPath.exists_pathRadius`**: the radius;
* **`exists_pathChart_estimates`**: every stable map is isomorphic to a member of a family for the path with the estimates of
  Chapter 4 for `J_0` and `J_1`;
* **`exists_countable_pathCharts`**: countably many such families contain all stable maps, and the smooth maps on surfaces
  without nodes lie in families centred at such maps, with complex deformations and in given neighbourhoods of the centre;
* **`exists_countable_pathCharts_coversSmoothPart`**: the coverings have the property `CoversSmoothPart` for `J_0` and `J_1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ}

/-! ## 1. The radius -/

namespace CayleyPath

variable (P : CayleyPath om) (L : LocalAddition E Q)

/-- The maps `Γ` are invertible for the pairs near `(t₀, 0)`. -/
theorem eventually_isUnit_transport (t₀ : ℝ) (q₀ : Q) : ∀ᶠ y in 𝓝 ((t₀, ⟨q₀, 0⟩) : ℝ × TangentBundle 𝓘(ℝ, E) Q),
    y.2 ∈ transportUnits L (P.J y.1) := by
  set x₀ : TangentBundle 𝓘(ℝ, E) Q := ⟨q₀, 0⟩
  set y₀ : ℝ × TangentBundle 𝓘(ℝ, E) Q := (t₀, x₀)
  have hO : x₀ ∈ L.O := L.zero_mem q₀
  have hex : ContinuousAt (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => L.ex y.2) y₀ :=
    ContinuousAt.comp (g := L.ex) (f := Prod.snd) (x := y₀) (contMDiffAt_ex_of_mem L hO).continuousAt continuousAt_snd
  have hpr : ContinuousAt (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj) y₀ :=
    ContinuousAt.comp (g := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (f := Prod.snd) (x := y₀)
      continuous_proj'.continuousAt continuousAt_snd
  have h0 : ContinuousAt (inTC (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj) (fun y => y.2.proj)
      (fun y => (P.J y.1).J y.2.proj) y₀) y₀ :=
    ContinuousAt.comp (g := fun p : ℝ × Q => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (P.J p.1).J q₀ p.2)
      (f := fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => (y.1, y.2.proj)) (x := y₀) (P.smooth (t₀, q₀)).continuousAt
      (continuousAt_fst.prodMk hpr)
  have h1 : ContinuousAt (inTC (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => L.ex y.2) (fun y => L.ex y.2)
      (fun y => (P.J y.1).J (L.ex y.2)) y₀) y₀ :=
    ContinuousAt.comp (g := fun p : ℝ × Q => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (P.J p.1).J (L.ex x₀) p.2)
      (f := fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => (y.1, L.ex y.2)) (x := y₀) (P.smooth (t₀, L.ex x₀)).continuousAt
      (continuousAt_fst.prodMk hex)
  have h2 : ContinuousAt (inTC (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj) (fun y => L.ex y.2)
      (fun y => L.dex y.2.proj y.2.2) y₀) y₀ :=
    ContinuousAt.comp (g := inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) L.ex (fun x => L.dex x.proj x.2) x₀)
      (f := Prod.snd) (x := y₀) (contMDiffAt_dex L hO).continuousAt continuousAt_snd
  have h3 := (contDiff_complexPart (E := E)).continuous.continuousAt.comp (h0.prodMk (h1.prodMk h2))
  set φ : ℝ × TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E := fun y => L.transport (P.J y.1) y.2.proj y.2.2
  have e1 : ∀ᶠ y in 𝓝 y₀, inTC (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj) (fun y => L.ex y.2) φ y₀ y =
      complexPart (inTC (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj) (fun y => y.2.proj)
        (fun y => (P.J y.1).J y.2.proj) y₀ y) (inTC (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => L.ex y.2) (fun y => L.ex y.2)
        (fun y => (P.J y.1).J (L.ex y.2)) y₀ y) (inTC (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj)
          (fun y => L.ex y.2) (fun y => L.dex y.2.proj y.2.2) y₀ y) := by
    filter_upwards [eventually_mem_chart (E := E) hpr, eventually_mem_chart (E := E) hex] with y hy hy'
    exact inTC_complexPart (N := ℝ × TangentBundle 𝓘(ℝ, E) Q) (f := fun y => y.2.proj) (g := fun y => L.ex y.2)
      (J₀ := fun y => (P.J y.1).J y.2.proj) (J₁ := fun y => (P.J y.1).J (L.ex y.2)) (T := fun y => L.dex y.2.proj y.2.2) hy hy'
  have hc : ContinuousAt (inTC (fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj) (fun y => L.ex y.2) φ y₀) y₀ :=
    h3.congr (e1.mono fun _ h => h.symm)
  have hu : IsUnit (φ y₀) := (zeroAt_mem_transportUnits L (P.J t₀) q₀).2
  have hu' := (isUnit_inTC_iff (φ := φ) (f := fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj) (g := fun y => L.ex y.2)
    (x₀ := y₀) (x := y₀) (mem_chart_source E _) (mem_chart_source E _)).2 hu
  filter_upwards [hc.eventually_mem (Units.isOpen.mem_nhds hu'), eventually_mem_chart (E := E) hpr,
    eventually_mem_chart (E := E) hex, continuousAt_snd.preimage_mem_nhds (L.isOpen.mem_nhds hO)] with y a1 a2 a3 a4
  exact ⟨a4, (isUnit_inTC_iff (φ := φ) (f := fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2.proj) (g := fun y => L.ex y.2)
    a2 a3).1 a1⟩

/-- **Near the zero vectors the maps `Γ` are invertible for all structures `J_t`.** -/
theorem eventually_transportUnits (q₀ : Q) : ∀ᶠ x in 𝓝 (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q),
    ∀ t, x ∈ transportUnits L (P.J t) := by
  have h : ∀ᶠ x in 𝓝 (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q), ∀ t ∈ Icc (0 : ℝ) 1, x ∈ transportUnits L (P.J t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (continuous_swap.tendsto ((⟨q₀, 0⟩, t) : TangentBundle 𝓘(ℝ, E) Q × ℝ)).eventually
        (p := fun y : ℝ × TangentBundle 𝓘(ℝ, E) Q => y.2 ∈ transportUnits L (P.J y.1))
        (P.eventually_isUnit_transport L t q₀)
  refine h.mono fun x hx t => ?_
  rcases le_total t 0 with h0 | h0
  · rw [P.J_of_le (h0.trans (by norm_num))]; exact hx 0 ⟨le_rfl, zero_le_one⟩
  rcases le_total t 1 with h1 | h1
  · exact hx t ⟨h0, h1⟩
  · rw [P.J_of_ge (le_trans (by norm_num) h1)]; exact hx 1 ⟨zero_le_one, le_rfl⟩

variable [T2Space Q]

/-- **The radius for the path**: along the vectors shorter than `ε` the maps `Γ` are invertible for all `J_t`, and these vectors satisfy
the conditions `IsTightVec` for `J_0` and `J_1`. -/
theorem exists_pathRadius [CompactSpace Q] (g : RiemMetric E Q) : ∃ (ρ : ExpRadius L g) (ε : ℝ), ρ.ε < ε ∧
    (∀ (q : Q) (w : E), metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε → IsTightVec (P.J 0) L g q w) ∧
    (∀ (q : Q) (w : E), metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε → IsTightVec (P.J 1) L g q w) ∧
    ∀ x : TangentBundle 𝓘(ℝ, E) Q, metricNorm g x < ε → ∀ t, x ∈ transportUnits L (P.J t) := by
  obtain ⟨ρ₀, h0⟩ := exists_tightRadius (P.J 0) L g
  obtain ⟨ρ₁, h1⟩ := exists_tightRadius (P.J 1) L g
  obtain ⟨ε₂, hε₂, h2⟩ := exists_radius g (Ω := {x | ∀ t, x ∈ transportUnits L (P.J t)}) (P.eventually_transportUnits L)
  obtain ⟨ε₃, hε₃, h3⟩ := exists_expRadius L g
  set ε := min (min ρ₀.ε ρ₁.ε) ε₂
  have hε : 0 < ε := lt_min (lt_min ρ₀.pos ρ₁.pos) hε₂
  obtain ⟨ρ, hρ⟩ := h3 (min (ε / 2) ε₃) (lt_min (half_pos hε) hε₃) (min_le_right _ _)
  exact ⟨ρ, ε, hρ.le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)),
    fun q w hw => h0 q w (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    fun q w hw => h1 q w (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
    fun x hx => h2 x (hx.trans_le (min_le_right _ _))⟩

end CayleyPath

/-! ## 2. Good data with short sections -/

variable [T2Space Q] {α : StableMap om m 3 (δ 0)} {P : CayleyPath om}

namespace GoodData

variable (P) in
/-- **The sections of the good data are short for the path.** -/
structure IsPathShort (D : GoodData α) : Prop where
  zero : D.IsTightShort (P.J 0)
  one : D.IsTightShort (P.J 1)
  short : ∀ t, D.IsShort (P.J t)
  within : D.IsWithinExpRadius

/-- Sections shorter than the radius of the path are short for the path. -/
theorem isPathShort_of_lt {D : GoodData α} {ρ : ExpRadius D.L D.g} {ε : ℝ} (hρ : ρ.ε < ε)
    (h0 : ∀ (q : Q) (w : E), metricNorm D.g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε → IsTightVec (P.J 0) D.L D.g q w)
    (h1 : ∀ (q : Q) (w : E), metricNorm D.g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε → IsTightVec (P.J 1) D.L D.g q w)
    (h2 : ∀ x : TangentBundle 𝓘(ℝ, E) Q, metricNorm D.g x < ε → ∀ t, x ∈ transportUnits D.L (P.J t))
    (h : ∀ v ∈ D.U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε) : D.IsPathShort P :=
  ⟨⟨_, _, hρ, h0, h⟩, ⟨_, _, hρ, h1, h⟩, fun t => ⟨_, fun x hx => h2 x (hx.trans hρ) t, h⟩, ⟨ρ, h⟩⟩

/-- After `U` is replaced by a smaller neighbourhood the sections in `U` are shorter than a given radius. -/
theorem exists_restrict_lt (D : GoodData α) (ρ : ExpRadius D.L D.g) :
    ∃ (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U') (hs : U' ⊆ D.U)
      (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U'),
      ∀ v ∈ (D.restrict U' ho h0 hs hi).U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε := by
  have hVo : IsOpen {w : D.centre.sections 0 | ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec w) z) < ρ.ε} := by
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    have h1 : ∀ᶠ w' in 𝓝 w, ∀ y ∈ (univ : Set α.dom.S), vecAt α.u (D.centre.sec w') y ∈
        {x : TangentBundle 𝓘(ℝ, E) Q | metricNorm D.g x < ρ.ε} :=
      isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
        (HolAtlas.continuousAt_vecAt (A := D.A) (h0 := D.centre.pos.le) (hmono := D.centre.mono) α.continuous w
          y).preimage_mem_nhds ((isOpen_lt (continuous_metricNorm D.g) continuous_const).mem_nhds (hw y))
    exact h1.mono fun w' h z => h z (mem_univ z)
  set V : Set (D.centre.sections 0) := {w | ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec w) z) < ρ.ε}
  have h0V : (0 : D.centre.sections 0) ∈ V := fun z => by
    rw [map_zero]
    exact (metricNorm_zero D.g (α.u z)).trans_lt ρ.pos
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  refine ⟨D.U ∩ ⋂ g : StableMap.Iso α α, D.centre.act g 0 ⁻¹' V,
    D.isOpen_U.inter (isOpen_iInter_of_finite fun g => hVo.preimage (D.centre.act g 0).continuous),
    ⟨D.zero_mem_U, mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact h0V⟩, inter_subset_left,
    fun g v hv => ⟨D.invariant_U g v hv.1, mem_iInter.2 fun g' => ?_⟩, fun v hv z => ?_⟩
  · have h4 : D.centre.act (g' * g) 0 v ∈ V := mem_iInter.1 hv.2 (g' * g)
    have h5 : D.centre.act (g' * g) 0 v = D.centre.act g' 0 (D.centre.act g 0 v) :=
      D.centre.push_trans D.centre D.centre g.φ g.comm g'.φ g'.comm v
    rwa [h5] at h4
  · have h4 : D.centre.act (1 : StableMap.Iso α α) 0 v ∈ V := mem_iInter.1 hv.2 1
    have h5 : D.centre.act (1 : StableMap.Iso α α) 0 v = v := D.centre.push_refl v
    rw [h5] at h4
    exact h4 z

variable (P) in
/-- **After `U` is replaced by a smaller neighbourhood the sections are short for the path**; the deformation remains complex. -/
theorem exists_isPathShort [CompactSpace Q] (D : GoodData α) : ∃ D' : GoodData α, D'.IsPathShort P ∧
    (D.family.𝔡.IsComplex → D'.family.𝔡.IsComplex) := by
  obtain ⟨ρ, ε, hρ, h0, h1, h2⟩ := P.exists_pathRadius D.L D.g
  obtain ⟨U', ho, hz, hs, hi, h⟩ := D.exists_restrict_lt ρ
  exact ⟨D.restrict U' ho hz hs hi, isPathShort_of_lt (D := D.restrict U' ho hz hs hi) hρ h0 h1 h2 h, fun hc => hc⟩

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom}

/-- The estimates hold on smaller sets of parameters. -/
theorem UniformizingDomain.CRSectionEstimates.of_subset {J : AlmostComplexStructure E Q} {hU : D.IsShort J}
    {V V' : D.UniformizingDomain o hβ hT} (h : V.CRSectionEstimates hU) (hV : V'.W ⊆ V.W) : V'.CRSectionEstimates hU :=
  V'.crSectionEstimates_of_nhds V.isOpen h.regularizing (fun e he hep heV => by
    obtain ⟨N, hN, heN, hNs, hf, h1⟩ := h.estimates e he ⟨hep, heV⟩
    exact ⟨N, hN, heN, hNs.trans inter_subset_left, hf, h1⟩) hV

/-- **Smaller sets of parameters with the estimates for `J_0` and `J_1`.** -/
theorem UniformizingDomain.exists_subset_pathEstimates (V : D.UniformizingDomain o hβ hT) (hS : D.IsPathShort P)
    {q : D.ParSp 0} (hqV : q ∈ V.W) (hq : (D.finPart 0 q).1 = 0) (hfix : ∀ g : StableMap.Iso α α, D.act g q = q) :
    ∃ V' : D.UniformizingDomain o hβ hT, V'.W ⊆ V.W ∧ q ∈ V'.W ∧ V'.CRSectionEstimates (hS.short 0) ∧
      V'.CRSectionEstimates (hS.short 1) := by
  obtain ⟨V₁, h1, h2, h3⟩ := V.exists_subset_crSectionEstimates hS.zero hS.within hqV hq hfix
  obtain ⟨V₂, h4, h5, h6⟩ := V₁.exists_subset_crSectionEstimates hS.one hS.within h2 hq hfix
  exact ⟨V₂, h4.trans h1, h5, h3.of_subset h4, h6⟩

end GoodData

/-! ## 3. Families for the path -/

open GoodData GoodData.UniformizingDomain LiftedChart

/-- **Every stable map is isomorphic to a member of a family for the path**, with the estimates of Chapter 4 for `J_0` and `J_1`. -/
theorem exists_pathChart_estimates [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (P : CayleyPath om)
    (γ : StableMap om m 3 (δ 0)) : ∃ (B : PathChart m δ P) (x : B.V.Space), B.V.CRSectionEstimates (B.short 0) ∧
      B.V.CRSectionEstimates (B.short 1) ∧ Nonempty (StableMap.Iso γ (fam B.hT (par x))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  by_cases hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u
  · obtain ⟨D₀⟩ := exists_goodData (prop_2_7 Unit) h213 γ hs h0 hmono hlt
    obtain ⟨D, hD, -⟩ := D₀.exists_isPathShort P
    obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := Neck.isCutoff_stdCutoff) (hT := hT)
    obtain ⟨V', -, -, hE, hE'⟩ := V.exists_subset_pathEstimates hD V.zero_mem (by rw [map_zero]; rfl)
      fun g => congrArg Subtype.val (GoodData.smul_zeroPar (o := o) (hβ := Neck.isCutoff_stdCutoff) g)
    exact ⟨⟨γ, D, hD.short, hD.within, o, _, Neck.isCutoff_stdCutoff, hT, V'⟩, centrePt V', hE, hE', ⟨GoodData.isoZero hT⟩⟩
  · choose R ε hR hR0 hR1 hR2 using fun (L : LocalAddition E Q) (g : RiemMetric E Q) => P.exists_pathRadius L g
    obtain ⟨v, h, D, t, -, h2, htU, he, hinv, htan, haut⟩ := exists_goodData_near_short h213 R γ h0 hmono hlt hA
    have hD : D.IsPathShort P := isPathShort_of_lt (hR _ _) (hR0 _ _) (hR1 _ _) (hR2 _ _) h2
    obtain ⟨w, rfl⟩ := D.exists_sec_eq htan
    have he' : expMap D.L v (D.sec w) = γ.u := he
    have hinv' : ∀ g : StableMap.Iso (replaceMap γ v h) (replaceMap γ v h),
        pushSec g.φ (D.sec w) = D.sec w := fun g =>
      (D.centre.push_eq_iff D.centre g.φ g.comm _ _).1 (hinv g)
    obtain ⟨V, hV⟩ := D.exists_uniformizingDomain_sectionPar o Neck.isCutoff_stdCutoff hT htU hinv'
      (fun F hF => (haut F).2 fun p => by
        have h1 := hF p
        change expMap D.L v (D.sec w) (F.φ p) = expMap D.L v (D.sec w) p at h1
        rwa [he'] at h1)
      (by change ¬ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap D.L v (D.sec w)); rwa [he'])
    obtain ⟨V', -, hV', hE, hE'⟩ := V.exists_subset_pathEstimates hD hV rfl
      fun g => congrArg Subtype.val (GoodData.smul_sectionPar htU g (hinv' g))
    have e1 : ∀ p, expMap D.L (replaceMap γ v h).u (D.sec w) p = γ.u p := fun p => congrFun he' p
    have e2 : γ.dom = (replaceMap γ v h).dom := rfl
    have F := GoodData.sectionStableIso (D := D) (w := w) o Neck.isCutoff_stdCutoff hT htU γ e2 e1
    exact ⟨⟨replaceMap γ v h, D, hD.short, hD.within, o, _, Neck.isCutoff_stdCutoff, hT, V'⟩,
      ULift.up ⟨_, (D.sectionPar o Neck.isCutoff_stdCutoff w htU).2, hV'⟩, hE, hE', ⟨F⟩⟩

/-- **Families for the path centred at a given stable map** `γ` with a smooth map: with the estimates of Chapter 4 for `J_0` and
`J_1`, with a complex deformation, and with the set `O` in a given neighbourhood `S` of the centre. -/
theorem exists_pathChart_centre_isComplex [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (P : CayleyPath om)
    {γ : StableMap om m 3 (δ 0)} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u) (S : ∀ D : GoodData γ, Set (D.ParSp 0))
    (hS : ∀ D : GoodData γ, D.IsPathShort P → D.family.𝔡.IsComplex → IsOpen (S D) ∧ 0 ∈ S D) :
    ∃ (D : GoodData γ) (hD : D.IsPathShort P) (o : NodeOrder γ.dom)
      (hT : SmallDiskStructure.TorusConstituents γ.dom) (V : D.UniformizingDomain o Neck.isCutoff_stdCutoff hT),
      D.family.𝔡.IsComplex ∧ V.W ⊆ S D ∧ V.CRSectionEstimates (hD.short 0) ∧ V.CRSectionEstimates (hD.short 1) ∧
        Nonempty (StableMap.Iso γ (fam hT (par (centrePt V)))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨G₀, -⟩ := exists_goodDiscs_of_stab (prop_2_7 Unit) h213 γ hA
  obtain ⟨G, hG⟩ := G₀.exists_isComplex h213
  obtain ⟨D₀, rfl⟩ := G.exists_goodData hs h0 hmono hlt
  obtain ⟨D, hD, e⟩ := D₀.exists_isPathShort P
  have hcx : D.family.𝔡.IsComplex := e hG
  obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := Neck.isCutoff_stdCutoff) (hT := hT)
  have hfix : ∀ g : StableMap.Iso γ γ, D.act g 0 = 0 := fun g =>
    congrArg Subtype.val (GoodData.smul_zeroPar (o := o) (hβ := Neck.isCutoff_stdCutoff) g)
  obtain ⟨V₁, h1, h2⟩ := V.exists_subset_of_fixed (hS D hD hcx).1 (hS D hD hcx).2 V.zero_mem (hS D hD hcx).2 hfix
  obtain ⟨V₂, h3, -, h4, h5⟩ := V₁.exists_subset_pathEstimates hD h2 (by rw [map_zero]; rfl) hfix
  exact ⟨D, hD, o, hT, V₂, hcx, h3.trans (h1.trans inter_subset_right), h4, h5, ⟨GoodData.isoZero hT⟩⟩

/-! ## 4. Countable coverings -/

/-- **A countable covering by families for the path.**  Let `S(D)` be a neighbourhood of the centre in the parameters of the good
data `D`, for all good data at maps on surfaces without nodes with short sections and a complex deformation.  Countably many
families for the path, with the estimates of Chapter 4 for `J_0` and `J_1`, contain all stable maps, and every stable map with a
smooth map on a surface without nodes is isomorphic to a member of a family centred at such a map, with a complex
deformation and with `O ⊆ S(D)`. -/
theorem exists_countable_pathCharts [CompactSpace Q] {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS)
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (P : CayleyPath om) (S : ∀ {α : StableMap om m 3 (δ 0)} (D : GoodData α), Set (D.ParSp 0))
    (hS : ∀ {α : StableMap om m 3 (δ 0)} (D : GoodData α), IsEmpty α.dom.nodes → D.IsPathShort P →
      D.family.𝔡.IsComplex → IsOpen (S D) ∧ 0 ∈ S D) :
    ∃ (κ : Type) (_ : Countable κ) (B : κ → PathChart m δ P),
      (∀ i, (B i).V.CRSectionEstimates ((B i).short 0)) ∧ (∀ i, (B i).V.CRSectionEstimates ((B i).short 1)) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
        Nonempty (StableMap.Iso γ (fam (B i).hT (par x)))) ∧
      ∀ γ : StableMap om m 3 (δ 0), IsEmpty γ.dom.nodes → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u →
        ∃ (i : κ) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))) ∧
          IsEmpty (B i).α.dom.nodes ∧ (B i).D.family.𝔡.IsComplex ∧ (B i).V.W ⊆ S (B i).D := by
  choose B x hR hR' hx using exists_pathChart_estimates (om := om) (m := m) h213 h0 hmono hlt P
  let ι : Type 1 := {γ : StableMap om m 3 (δ 0) // IsEmpty γ.dom.nodes ∧ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u}
  have hc : ∀ γ : ι, ∃ (B : PathChart m δ P) (x : B.V.Space), Nonempty (StableMap.Iso γ.1 (fam B.hT (par x))) ∧
      (B.V.CRSectionEstimates (B.short 0) ∧ B.V.CRSectionEstimates (B.short 1)) ∧ IsEmpty B.α.dom.nodes ∧
        B.D.family.𝔡.IsComplex ∧ B.V.W ⊆ S B.D := fun γ => by
    obtain ⟨D', hD, o, hT, V, h1, h2, h3, h3', h4⟩ := exists_pathChart_centre_isComplex h213 h0 hmono hlt P γ.2.2
      (fun D => S D) fun D a b => hS D γ.2.1 a b
    exact ⟨⟨γ.1, D', hD.short, hD.within, o, _, Neck.isCutoff_stdCutoff, hT, V⟩, centrePt V, h4, ⟨h3, h3'⟩, γ.2.1, h1, h2⟩
  choose C y hy using hc
  obtain ⟨T, hTc, hT⟩ := exists_countable_subfamily D fun i => (B i).at 0
  obtain ⟨T', hTc', hT'⟩ := exists_countable_subfamily D fun i => (C i).at 0
  have i1 : Countable T := hTc
  have i2 : Countable T' := hTc'
  obtain ⟨f, hf⟩ := exists_injective_nat T
  obtain ⟨f', hf'⟩ := exists_injective_nat T'
  let e := Equiv.ofInjective f hf
  let e' := Equiv.ofInjective f' hf'
  refine ⟨range f ⊕ range f', inferInstance, Sum.elim (fun n => B (e.symm n).1) fun n => C (e'.symm n).1, ?_, ?_, ?_, ?_⟩
  · rintro (n | n)
    · exact hR _
    · exact (hy _).2.1.1
  · rintro (n | n)
    · exact hR' _
    · exact (hy _).2.1.2
  · intro γ
    obtain ⟨t, ht, z, hz⟩ := hT γ γ (x γ) (hx γ)
    have key : ∀ s : T, s = ⟨t, ht⟩ → ∃ z : (B s.1).V.Space, Nonempty (StableMap.Iso γ (fam (B s.1).hT (par z))) := by
      rintro _ rfl; exact ⟨z, hz⟩
    exact ⟨Sum.inl (e ⟨t, ht⟩), key _ (e.symm_apply_apply _)⟩
  · intro γ h1 h2
    obtain ⟨t, ht, z, hz⟩ := hT' γ ⟨γ, h1, h2⟩ (y _) (hy ⟨γ, h1, h2⟩).1
    have key : ∀ s : T', s = ⟨t, ht⟩ → ∃ z : (C s.1).V.Space, Nonempty (StableMap.Iso γ (fam (C s.1).hT (par z))) := by
      rintro _ rfl; exact ⟨z, hz⟩
    obtain ⟨z', hz'⟩ := key _ (e'.symm_apply_apply ⟨t, ht⟩)
    exact ⟨Sum.inr (e' ⟨t, ht⟩), z', hz', (hy _).2.2⟩

/-- **Countable coverings for the path which are adapted to the maps on surfaces without nodes**, for `J_0` and for `J_1`. -/
theorem exists_countable_pathCharts_coversSmoothPart [CompactSpace Q] {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS)
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (P : CayleyPath om) (hJ : IsTame om (P.J 0)) (hJ' : IsTame om (P.J 1)) :
    ∃ (κ : Type) (_ : Countable κ) (B : κ → PathChart m δ P),
      (∀ i, ((B i).at 0).V.CRSectionEstimates ((B i).at 0).short) ∧
      (∀ i, ((B i).at 1).V.CRSectionEstimates ((B i).at 1).short) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
        Nonempty (StableMap.Iso γ (fam (B i).hT (par x)))) ∧
      CoversSmoothPart hJ (fun i => (B i).at 0) ∧ CoversSmoothPart hJ' fun i => (B i).at 1 := by
  obtain ⟨κ, i, B, h1, h2, h3, h4⟩ := exists_countable_pathCharts D h213 h0 hmono hlt P
    (fun D => D.orientedSet hJ ∩ D.orientedSet hJ') fun D _ _ _ =>
      ⟨(D.isOpen_orientedSet hJ).inter (D.isOpen_orientedSet hJ'), D.zero_mem_orientedSet hJ, D.zero_mem_orientedSet hJ'⟩
  refine ⟨κ, i, B, h1, h2, h3, fun C x hx hx' => ?_, fun C x hx hx' => ?_⟩
  · obtain ⟨i, y, a, b, c, d⟩ := h4 _ (GoodData.isEmpty_nodes_fam (hT := C.hT) (par x) hx') (C.V.contMDiff_fam hx hx')
    exact ⟨i, y, a, b, c, d.trans inter_subset_left⟩
  · obtain ⟨i, y, a, b, c, d⟩ := h4 _ (GoodData.isEmpty_nodes_fam (hT := C.hT) (par x) hx') (C.V.contMDiff_fam hx hx')
    exact ⟨i, y, a, b, c, d.trans inter_subset_right⟩

end GWMemoir.General
