import GWMemoir.General.FilledCRSectionSmooth
import GWMemoir.General.LiftedFamily

/-!
# The filled Cauchy–Riemann section over a good uniformizing family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1–4.3 and Propositions 4.12, 4.20, 4.21.
Let `D` be good data centred at the stable map `α = (S, j, M, D, u)` with short sections
(`GoodData.IsShort`), `(a, v, η) ∈ N ⊕ E ⊕ E_u` the parameters, and `J` an almost complex structure on `Q`.

* `GoodData.fillDom`: the open set of the triples `(a, v, η)` with `(a, v) ∈ O`, `η ∈ U`, `|a| < r`; the set
  `O` of the parameters of the good family consists of its points with `π_a η = η`
  (`GoodData.mem_params_iff_fillDom`);
* `GoodData.exists_neckRange`, `GoodData.fillFamily`: the conditions for the local formulas hold on it;
* `GoodData.fill`: **the principal part `f̂(a, v, η) ∈ F` of the filled section**;
  `GoodData.formOf_fill`: its form is `HolAtlas.filledCR`, the solution of the equations (4.4);
* **`GoodData.isScSmooth_fill`**: `f̂` is sc-smooth on `fillDom`, from the levels
  `(a, v, η) ∈ ℂ^{#D} ⊕ E ⊕ H^{3+n,δ_n}` to the levels `H^{2+n,δ_n}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

open HolAtlas (rd rdInv rd_rdInv)

variable (D : GoodData α) (J : AlmostComplexStructure E Q)

/-! ## 1. The domain -/

/-- **The domain of the filled section**: `(a, v) ∈ O`, `η ∈ U`, `|a| < r`. -/
def fillDom : Set (D.ParSp 0) :=
  {p | p ∈ D.parOpen ∧ ‖(p.1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ}

lemma isOpen_fillDom : IsOpen D.fillDom :=
  D.isOpen_parOpen.inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

lemma isScDomain_fillDom : IsScDomain D.ParSp D.fillDom := by
  have h := (isScDomain_univ D.ParSp).inter_isOpen D.isOpen_fillDom
  rwa [univ_inter] at h

/-- The parameters of the good family are the points of the domain in the splicing core. -/
theorem mem_params_iff_fillDom (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {p : D.ParSp 0} : p ∈ D.params o hβ ↔ p ∈ D.fillDom ∧
      HolAtlas.projSec D.A β p.1 (D.secOf p) = D.secOf p := by
  rw [D.mem_params_iff o hβ]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩, fun ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

lemma zero_mem_fillDom : (0 : D.ParSp 0) ∈ D.fillDom := by
  refine ⟨⟨D.family.zero_mem, ?_⟩, ?_⟩
  · change D.incE 0 ∈ D.U; rw [map_zero]; exact D.zero_mem_U
  · change ‖(0 : α.dom.nodes → ℂ)‖ < _
    rw [norm_zero]; exact HolAtlas.neckRadius_pos _

/-- The structure `j(v)`. -/
def strAt (p : D.ParSp 0) : AlmostComplexStructure E2 α.dom.S := D.family.𝔡.j p.2.1

lemma v_mem_of_fillDom {p : D.ParSp 0} (hp : p ∈ D.fillDom) : p.2.1 ∈ D.family.𝔡.V :=
  (D.family.subset hp.1.1).2

/-- `δ(v)` is invertible. -/
lemma isUnit_deltaMap {v : D.family.𝔡.E} (hv : v ∈ D.family.𝔡.V) (z : α.dom.S) :
    IsUnit (deltaMap α.dom (D.family.𝔡.j v) z) := by
  have h : Injective (deltaMap α.dom (D.family.𝔡.j v) z) :=
    shiftJ_injective_of_orient (D.orient v hv) z
  have h' : LinearMap.ker (deltaMap α.dom (D.family.𝔡.j v) z : E2 →ₗ[ℝ] E2) = ⊥ :=
    LinearMap.ker_eq_bot.2 h
  let e := LinearEquiv.ofInjectiveEndo (deltaMap α.dom (D.family.𝔡.j v) z : E2 →ₗ[ℝ] E2) h
  exact ⟨ContinuousLinearEquiv.toUnit e.toContinuousLinearEquiv, by ext1 w; rfl⟩

lemma mem_cdisk_iff_deep {x : nodalPts α.dom} {z : α.dom.S} :
    z ∈ D.𝒟.cdisk x 1 ↔ z ∈ D.A.deep x 0 := by
  rw [HolAtlas.mem_deep_zero, D.neck_eq]; rfl

/-! ## 2. The ranges on the necks -/

variable {D J}

/-- The set `{|q| ≤ 1, |w| ≤ min(ρ, 1)}` of the pairs (point, vector) in a chart. -/
def pairBall (E : Type) [NormedAddCommGroup E] (ρ : ℝ) : Set (E × E) :=
  closedBall 0 1 ×ˢ closedBall 0 (min ρ 1)

/-- For `ρ < ε` the pairs in `pairBall` belong to the domains of `exp` and `Γ` in the charts at the nodal
values. -/
lemma neckRange_pairBall {ε : ℝ}
    (hε : ∀ x : TangentBundle 𝓘(ℝ, E) Q, metricNorm D.g x < ε → x ∈ transportUnits D.L J) {ρ : ℝ}
    (hρ : ρ < ε) : D.A.NeckRange J D.L fun _ => pairBall E ρ where
  convex _ := (convex_closedBall _ _).prod (convex_closedBall _ _)
  compact _ := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  pair _ := rfl
  sub x := by
    rintro ⟨q, w⟩ ⟨hq, hw⟩
    rw [mem_closedBall_zero_iff] at hq hw
    have hmem : α.u x.1 ∈ sliceValues α D.stabSet := mem_image_of_mem _ (Or.inl x.2)
    have ht : q ∈ (D.A.neckQ x).target := by
      rw [D.neckQ_eq, D.T.target_univ _ hmem]; trivial
    set y := (D.A.neckQ x).symm q
    have hy : y ∈ (D.A.neckQ x).source := (D.A.neckQ x).map_target ht
    have hyq : D.A.neckQ x y = q := (D.A.neckQ x).right_inv ht
    set V : E := rdInv (D.A.neckQ x) y w
    have hV : rd (D.A.neckQ x) y V = w := rd_rdInv (D.A.neckQ_mem x) hy w
    have e : tvec (D.A.neckQ x) (q, w) = (⟨y, V⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      rw [← hyq, ← hV]; exact tvec_read (D.A.neckQ_mem x) hy V
    have hn : metricNorm D.g (⟨y, V⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε := by
      rw [metricNorm_of_isFlatOver (glueCharts_flat x) hy
        (by change ‖D.A.neckQ x y‖ < 4; rw [hyq]; linarith)]
      change ‖rd (D.A.neckQ x) y V‖ < ε
      rw [hV]; exact (hw.trans (min_le_left _ _)).trans_lt hρ
    have hu := hε _ hn
    have haff : D.L.IsAffineIn (D.A.neckQ x) := by rw [D.neckQ_eq]; exact D.affine _ hmem
    refine ⟨⟨ht, ?_, ?_⟩, ht, ?_⟩
    · rw [e]; exact hu.1
    · rw [e]
      refine (ex_of_isAffineIn haff hy (by rw [hyq]; linarith) ?_).1
      change ‖rd (D.A.neckQ x) y V‖ ≤ 2
      rw [hV]; exact (hw.trans (min_le_right _ _)).trans one_le_two
    · rw [e]; exact hu

/-- **The conditions for the local formulas hold near every point of the domain.** -/
theorem exists_neckRange (hU : D.IsShort J) {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom) :
    ∃ O : Set (D.ParSp 0), IsOpen O ∧ p₀ ∈ O ∧ ∃ K, D.A.NeckRange J D.L K ∧
      ∀ p ∈ D.fillDom ∩ O, D.A.FillAdmissible J D.L K D.σ p.1 (D.strAt p) (D.secOf p) := by
  obtain ⟨ε, h1, h2⟩ := hU
  have hsm : ∀ p ∈ D.fillDom, D.𝒟.SmallOnDisks D.L D.A.neckQ α.u (D.secOf p) := fun p hp =>
    D.ψ_eq ▸ D.small _ hp.1.2
  have hsrc : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, α.u z ∈ (D.A.neckQ x).source := fun x z hz =>
    (hsm p₀ hp₀).charts.maps x z hz
  -- the joint continuity of the readings
  have hc : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, ContinuousAt (fun r : D.ParSp 0 × α.dom.S =>
      ‖rd (D.A.neckQ x) (α.u r.2) (D.secOf r.1 r.2)‖) (p₀, z) := fun x z hz => by
    have h3 := HolAtlas.continuousAt_readSec (h0 := D.centre.pos.le) (hmono := D.centre.mono)
      α.continuous (D.A.neckQ_mem x) (D.incE p₀.2.2) (hsrc x z hz)
    have h4 : ContinuousAt (fun r : D.ParSp 0 × α.dom.S => (D.incE r.1.2.2, r.2)) (p₀, z) :=
      ((D.incE.continuous.comp (continuous_snd.comp continuous_snd)).comp
        continuous_fst).continuousAt.prodMk continuousAt_snd
    exact (ContinuousAt.comp (g := fun r : D.centre.sections 0 × α.dom.S =>
      rd (D.A.neckQ x) (α.u r.2) (D.centre.sec r.1 r.2)) (f := fun r : D.ParSp 0 × α.dom.S =>
        (D.incE r.1.2.2, r.2)) (x := (p₀, z)) h3 h4).norm
  have hlt : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, ‖rd (D.A.neckQ x) (α.u z) (D.secOf p₀ z)‖ < ε :=
    fun x z hz => by
      have h3 := h2 _ hp₀.1.2 z
      rwa [metricNorm_of_isFlatOver (glueCharts_flat x) (hsrc x z hz)
        (((hsm p₀ hp₀).map_lt x z hz).trans (by norm_num))] at h3
  -- a radius `ρ < ε`
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ, (∀ x, ∀ z ∈ D.𝒟.cdisk x 1,
      ‖rd (D.A.neckQ x) (α.u z) (D.secOf p₀ z)‖ < ρ) ∧ ρ < ε := by
    have h3 : ∀ x, ∀ᶠ ρ in 𝓝[<] ε, ∀ z ∈ D.𝒟.cdisk x 1,
        ‖rd (D.A.neckQ x) (α.u z) (D.secOf p₀ z)‖ < ρ := fun x => by
      refine nhdsWithin_le_nhds ?_
      refine (SmallDiskStructure.isCompact_cdisk x le_rfl).eventually_forall_of_forall_eventually
        fun z hz => ?_
      have h4 : ContinuousAt (fun r : ℝ × α.dom.S =>
          ‖rd (D.A.neckQ x) (α.u r.2) (D.secOf p₀ r.2)‖) (ε, z) :=
        ContinuousAt.comp (g := fun r : D.ParSp 0 × α.dom.S =>
          ‖rd (D.A.neckQ x) (α.u r.2) (D.secOf r.1 r.2)‖) (f := fun r : ℝ × α.dom.S => (p₀, r.2))
          (hc x z hz) (continuousAt_const.prodMk continuousAt_snd)
      exact h4.eventually_lt continuousAt_fst (hlt x z hz)
    exact ((eventually_all.2 h3).and self_mem_nhdsWithin).exists
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ x, ∀ z ∈ D.𝒟.cdisk x 1,
      ‖rd (D.A.neckQ x) (α.u z) (D.secOf p z)‖ < ρ := by
    refine eventually_all.2 fun x => ?_
    exact (SmallDiskStructure.isCompact_cdisk x le_rfl).eventually_forall_of_forall_eventually
      fun z hz => (hc x z hz).eventually_lt continuousAt_const (hρ x z hz)
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.eventually_nhds_iff.1 hnear
  refine ⟨O, hOo, hpO, fun _ => pairBall E ρ, neckRange_pairBall h1 hρε, fun p hp => ⟨?_, ?_, ?_, ?_,
    ?_⟩⟩
  · exact HolAtlas.smallFor_of_lt hp.1.2
  · exact fun z => h1 _ (h2 _ hp.1.1.2 z)
  · exact D.isUnit_deltaMap (D.v_mem_of_fillDom hp.1)
  · exact fun x z hz => D.family.agrees _ (D.v_mem_of_fillDom hp.1) x z (D.mem_cdisk_iff_deep.2 hz)
  · intro x r hr
    have hz : D.A.neckPt x r ∈ D.𝒟.cdisk x 1 :=
      D.mem_cdisk_iff_deep.2 ((HolAtlas.neckPt_mem_deep hr).2 hr)
    exact ⟨mem_closedBall_zero_iff.2 ((hsm p hp.1).map_lt x _ hz).le,
      mem_closedBall_zero_iff.2 (le_min (hO p hp.2 x _ hz).le ((hsm p hp.1).sec_le x _ hz))⟩

/-! ## 3. The filled section -/

/-- The parameters as a sc-smooth family. -/
theorem fillFamily (hU : D.IsShort J) : D.A.FillFamily J D.L D.centre D.σ D.family.𝔡.j D.family.𝔡.V
    D.fillDom (fun p => p.1) (fun p => p.2.1) (fun p => D.incE p.2.2) := by
  have hdom := D.isScDomain_fillDom
  have hu := isScDomain_univ
  let Tv : ScOperator D.ParSp D.Vsp := (ScBanach.prodFstOp _ _).comp (ScBanach.prodSndOp _ _)
  let Te : ScOperator D.ParSp D.Eu := (ScBanach.prodSndOp _ _).comp (ScBanach.prodSndOp _ _)
  obtain ⟨Ti, hTi⟩ : ∃ T : ScOperator D.Eu D.centre.sections, ∀ w, T 0 w = D.incE w := by
    obtain ⟨T, hT⟩ := D.centre.exists_opSections
      { toFun := fun w : D.Eu 0 => D.sec w
        map_add' := fun w w' => by rw [sec, sec, sec, map_add, map_add]
        map_smul' := fun c w => by rw [sec, sec, map_smul, map_smul]; rfl }
      (fun y => (D.centre.continuous_sec y).comp D.incE.continuous) D.isMatching_sec
      fun n w => by
        have e : D.secOf (D.ParSp.toBase n (0, (0, w))) = D.sec (D.Eu.toBase n w) := by
          rw [secOf, ScBanach.prod_toBase, ScBanach.prod_toBase]
        have := secClass_secOf_toBase (D := D) (n := n) (0, (0, w))
        rwa [e] at this
    exact ⟨T, fun w => D.centre.sec_injective (hT w)⟩
  refine ⟨fun n => ?_, Tv.isScSmooth hdom, ?_, ?_, ?_, fun p hp => D.v_mem_of_fillDom hp,
    fun p hp => exists_neckRange hU hp⟩
  · exact IsScSmooth.comp hdom (hu _) ((ScOperator.ofConst (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : α.dom.nodes => ℂ) n)).isScSmooth (hu _))
        ((ScBanach.prodFstOp _ _).isScSmooth hdom) (mapsTo_univ _ _)
  · exact (continuous_fst.comp continuous_snd).continuousOn
  · refine IsScSmooth.congr hdom (fun p _ => ?_) (IsScSmooth.comp hdom (hu _) (Ti.isScSmooth (hu _))
      (Te.isScSmooth hdom) (mapsTo_univ _ _))
    exact hTi _
  · exact (D.incE.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
theorem exists_fill (hU : D.IsShort J) : ∃ F : D.ParSp 0 → D.Fu J 0, IsScSmooth D.fillDom F ∧
    ∀ p ∈ D.fillDom, D.formOf J (F p) =
      D.A.filledCR J D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p) :=
  HolAtlas.exists_fillForm (A := D.A) (J := J) (L := D.L) (h := D.centre) (σ := D.σ)
    (W := D.family.𝔡.E) (j := D.family.𝔡.j) (V := D.family.𝔡.V)
    (Y := D.ParSp) (U := D.fillDom) (a := fun p : D.ParSp 0 => p.1)
    (v := fun p : D.ParSp 0 => p.2.1) (q := fun p : D.ParSp 0 => D.incE p.2.2)
    D.isGluingData.disjointNecks hβ D.deep D.isOpen_fillDom D.isScDomain_fillDom
    D.family.𝔡.isOpen_V D.family.𝔡.smooth (fun _ => D.isUnit_deltaMap) (fillFamily hU)

/-- **The principal part `f̂ : (a, v, η) ↦ f̂(a, v, η) ∈ F` of the filled section** (4.4), (4.5). -/
def fill (hU : D.IsShort J) : D.ParSp 0 → D.Fu J 0 := (exists_fill hβ hU).choose

/-- The form of `f̂(a, v, η)`. -/
theorem formOf_fill (hU : D.IsShort J) {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    D.formOf J (fill hβ hU p) = D.A.filledCR J D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p) :=
  (exists_fill hβ hU).choose_spec.2 p hp

/-- **Propositions 4.20 and 4.21: the filled section is sc-smooth.** -/
theorem isScSmooth_fill (hU : D.IsShort J) : IsScSmooth D.fillDom (fill hβ hU) :=
  (exists_fill hβ hU).choose_spec.1

include hβ in
/-- The conditions for the local formulas hold on the domain. -/
theorem crAdmissible (hU : D.IsShort J) {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    HolAtlas.SmallFor D.σ p.1 ∧ D.A.CRAdmissible J D.L β p.1 (D.strAt p) (D.secOf p) :=
  (fillFamily hU).cr hβ hp

end GoodData

end GWMemoir.General
