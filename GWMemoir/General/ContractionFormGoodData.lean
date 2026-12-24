import GWMemoir.General.ContractionFormBase
import GWMemoir.General.ContractionFormLevels
import GWMemoir.General.FredholmCRSectionSmoothPoints

/-!
# Propositions 4.23 (2) and 4.25 for the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§4.4–4.5, pp. 113–121.

Let `f̂` be the filled section of good data, `f̂(a, v, η) ∈ F`, on its domain `{(a, v, η)}`.  Near every point of the domain
the local formulas hold for all sections `k` along `u` near the given one, not only for those in `E_u`.  So the results on
families given by coefficients apply.

* `GoodData.exists_secRange`, **`GoodData.fillData`**: the data of the filled section on a neighbourhood of a section
  `q₀ ∈ U`; `GoodData.parInc`: the inclusion `(a, v, η) ↦ (a, v, η)` of the parameters.
* `GoodData.fillNear`: the open neighbourhood of a point of the domain on which these data describe `f̂`; it is the same
  for all levels.
* `GoodData.levelMap_fill`: `f̂` on the level `m`.
* **`GoodData.levelDeriv_fill`**: `D₃f̂(p) h` on the level `m`, for `p` on the level `m + 1`, is the value of the operator
  `FillData.IsJet.levelOp`, which depends only on `p` as a point of the level `m`.
* **`GoodData.contDiffOn_fill`**: Proposition 4.23 (2) at every smooth point.
* **`GoodData.contraction_fill`**: Proposition 4.25 at every smooth point.
* **`GoodData.exists_nhds_fill`**: both statements on a neighbourhood in `fillOpen`, the same for all levels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {J : AlmostComplexStructure E Q}

/-! ## 1. The data of the filled section near a section -/

/-- **The conditions for the local formulas on the necks hold for all sections near a section of `U`.** -/
theorem exists_secRange (hU : D.IsShort J) {q₀ : D.centre.sections 0} (hq₀ : q₀ ∈ D.U) :
    ∃ G : Set (D.centre.sections 0), IsOpen G ∧ q₀ ∈ G ∧ G ⊆ D.U ∧ ∃ K, D.A.NeckRange J D.L K ∧
      ∀ q ∈ G, ∀ x, ∀ p : ℝ × ℝ, 0 ≤ p.1 → D.A.neckPair (D.centre.sec q) x p ∈ K x := by
  obtain ⟨ε, h1, h2⟩ := hU
  have hsm : ∀ q ∈ D.U, D.𝒟.SmallOnDisks D.L D.A.neckQ α.u (D.centre.sec q) := fun q hq =>
    D.ψ_eq ▸ D.small _ hq
  have hsrc : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, α.u z ∈ (D.A.neckQ x).source := fun x z hz =>
    (hsm q₀ hq₀).charts.maps x z hz
  have hc : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, ContinuousAt (fun r : D.centre.sections 0 × α.dom.S =>
      ‖rd (D.A.neckQ x) (α.u r.2) (D.centre.sec r.1 r.2)‖) (q₀, z) := fun x z hz =>
    (HolAtlas.continuousAt_readSec (h0 := D.centre.pos.le) (hmono := D.centre.mono)
      α.continuous (D.A.neckQ_mem x) q₀ (hsrc x z hz)).norm
  have hlt : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, ‖rd (D.A.neckQ x) (α.u z) (D.centre.sec q₀ z)‖ < ε :=
    fun x z hz => by
      have h3 := h2 _ hq₀ z
      rwa [metricNorm_of_isFlatOver (glueCharts_flat x) (hsrc x z hz)
        (((hsm q₀ hq₀).map_lt x z hz).trans (by norm_num))] at h3
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ, (∀ x, ∀ z ∈ D.𝒟.cdisk x 1,
      ‖rd (D.A.neckQ x) (α.u z) (D.centre.sec q₀ z)‖ < ρ) ∧ ρ < ε := by
    have h3 : ∀ x, ∀ᶠ ρ in 𝓝[<] ε, ∀ z ∈ D.𝒟.cdisk x 1,
        ‖rd (D.A.neckQ x) (α.u z) (D.centre.sec q₀ z)‖ < ρ := fun x => by
      refine nhdsWithin_le_nhds ?_
      refine (SmallDiskStructure.isCompact_cdisk x le_rfl).eventually_forall_of_forall_eventually
        fun z hz => ?_
      have h4 : ContinuousAt (fun r : ℝ × α.dom.S =>
          ‖rd (D.A.neckQ x) (α.u r.2) (D.centre.sec q₀ r.2)‖) (ε, z) :=
        ContinuousAt.comp (g := fun r : D.centre.sections 0 × α.dom.S =>
          ‖rd (D.A.neckQ x) (α.u r.2) (D.centre.sec r.1 r.2)‖) (f := fun r : ℝ × α.dom.S => (q₀, r.2))
          (hc x z hz) (continuousAt_const.prodMk continuousAt_snd)
      exact h4.eventually_lt continuousAt_fst (hlt x z hz)
    exact ((eventually_all.2 h3).and self_mem_nhdsWithin).exists
  have hnear : ∀ᶠ q in 𝓝 q₀, ∀ x, ∀ z ∈ D.𝒟.cdisk x 1,
      ‖rd (D.A.neckQ x) (α.u z) (D.centre.sec q z)‖ < ρ := by
    refine eventually_all.2 fun x => ?_
    exact (SmallDiskStructure.isCompact_cdisk x le_rfl).eventually_forall_of_forall_eventually
      fun z hz => (hc x z hz).eventually_lt continuousAt_const (hρ x z hz)
  obtain ⟨G, hG, hGo, hqG⟩ := _root_.eventually_nhds_iff.1 hnear
  refine ⟨G ∩ D.U, hGo.inter D.isOpen_U, ⟨hqG, hq₀⟩, inter_subset_right, fun _ => pairBall E ρ,
    neckRange_pairBall h1 hρε, fun q hq x r hr => ?_⟩
  have hz : D.A.neckPt x r ∈ D.𝒟.cdisk x 1 :=
    D.mem_cdisk_iff_deep.2 ((HolAtlas.neckPt_mem_deep hr).2 hr)
  exact ⟨mem_closedBall_zero_iff.2 ((hsm q hq.2).map_lt x _ hz).le,
    mem_closedBall_zero_iff.2 (le_min (hG q hq.1 x _ hz).le ((hsm q hq.2).sec_le x _ hz))⟩

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)

/-- **The data of the filled section** for all sections near `q₀ ∈ U`. -/
def fillData {q₀ : D.centre.sections 0} (hq₀ : q₀ ∈ D.U) : FillData D.centre J D.L D.family.𝔡.E where
  β := β
  isCutoff := hβ
  σ := D.σ
  T := _
  deep := D.deep
  disjoint := D.isGluingData.disjointNecks
  j := D.family.𝔡.j
  V := D.family.𝔡.V
  isOpen_V := D.family.𝔡.isOpen_V
  smooth_j := D.family.𝔡.smooth
  isUnit := fun _ => D.isUnit_deltaMap
  agrees := fun v hv x z hz => D.family.agrees v hv x z (D.mem_cdisk_iff_deep.2 hz)
  G := (exists_secRange hU hq₀).choose
  isOpen_G := (exists_secRange hU hq₀).choose_spec.1
  K := (exists_secRange hU hq₀).choose_spec.2.2.2.choose
  range := (exists_secRange hU hq₀).choose_spec.2.2.2.choose_spec.1
  transport := fun q hq z => by
    obtain ⟨ε, h1, h2⟩ := id hU
    exact h1 _ (h2 _ ((exists_secRange hU hq₀).choose_spec.2.2.1 hq) z)
  neck := (exists_secRange hU hq₀).choose_spec.2.2.2.choose_spec.2

lemma mem_fillData_G {q₀ : D.centre.sections 0} (hq₀ : q₀ ∈ D.U) : q₀ ∈ (D.fillData hβ hU hq₀).G :=
  (exists_secRange hU hq₀).choose_spec.2.1

/-! ## 2. The parameters -/

variable (D) in
/-- The inclusion `E_u → H^{3,δ₀}_c(S, u^*TQ)` as an sc-operator. -/
def incOp : ScOperator D.Eu D.centre.sections := D.isScOperator_incE.toScOperator

lemma incOp_zero : D.incOp 0 = D.incE := IsScOperator.toScOperator_zero _

variable (D) in
/-- **The inclusion of the parameters** `(a, v, η)`, `η ∈ E_u`, into the triples `(a, v, k)`, on the level `n`. -/
def parInc (n : ℕ) : D.ParSp n →L[ℝ] ((ScBanach.const (α.dom.nodes → ℂ)).prod
    ((ScBanach.const D.family.𝔡.E).prod D.centre.sections)) n :=
  (ContinuousLinearMap.fst ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)).prod
    (((ContinuousLinearMap.fst ℝ D.family.𝔡.E (D.Eu n)).comp
      (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n))).prod
      ((D.incOp n).comp ((ContinuousLinearMap.snd ℝ D.family.𝔡.E (D.Eu n)).comp
        (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)))))

lemma toBase_parInc (n : ℕ) (p : D.ParSp n) :
    ((ScBanach.const (α.dom.nodes → ℂ)).prod ((ScBanach.const D.family.𝔡.E).prod D.centre.sections)).toBase n
      (D.parInc n p) = D.parInc 0 (D.ParSp.toBase n p) := by
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase]
  exact Prod.ext rfl (Prod.ext rfl ((D.incOp).toBase_comm n _))

variable (D) in
/-- The section `η` of a triple `(a, v, η)`, as a section along `u`, on the level `n`. -/
def secPart (n : ℕ) : D.ParSp n →L[ℝ] D.centre.sections n :=
  (D.incOp n).comp ((ContinuousLinearMap.snd ℝ D.family.𝔡.E (D.Eu n)).comp
    (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)))

lemma toBase_secPart (n : ℕ) (p : D.ParSp n) :
    D.centre.sections.toBase n (D.secPart n p) = D.secPart 0 (D.ParSp.toBase n p) := by
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase]; exact (D.incOp).toBase_comm n _

variable (D) in
/-- The space `{(0, 0, η)}`. -/
abbrev etaSub : Submodule ℝ (D.ParSp 0) := parSnd (α.dom.nodes → ℂ) D.family.𝔡.E D.Eu

variable (D) in
/-- The space `{(a, v, 0)}`. -/
abbrev finSub : Submodule ℝ (D.ParSp 0) := parFst (α.dom.nodes → ℂ) D.family.𝔡.E D.Eu

lemma toBase_fst (n : ℕ) (p : D.ParSp n) : (D.ParSp.toBase n p).1 = p.1 := by
  rw [ScBanach.prod_toBase]; exact ScBanach.const_toBase _ n _

lemma toBase_snd_fst (n : ℕ) (p : D.ParSp n) : (D.ParSp.toBase n p).2.1 = p.2.1 := by
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase]; exact ScBanach.const_toBase _ n _

lemma toBase_snd_snd (n : ℕ) (p : D.ParSp n) : (D.ParSp.toBase n p).2.2 = D.Eu.toBase n p.2.2 := by
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase]

/-- The elements `(0, 0, η)` on the level `n`. -/
lemma parInc_of_mem {n : ℕ} {p : D.ParSp n} (hp : p ∈ D.ParSp.levelSub D.etaSub n) {q₀ : D.centre.sections 0}
    (hq₀ : q₀ ∈ D.U) : D.parInc n p = (D.fillData hβ hU hq₀).secInc n (D.secPart n p) := by
  have h1 : (D.ParSp.toBase n p).1 = 0 := hp.1
  have h2 : (D.ParSp.toBase n p).2.1 = 0 := hp.2.1
  rw [toBase_fst] at h1
  rw [toBase_snd_fst] at h2
  exact Prod.ext h1 (Prod.ext h2 rfl)

/-- The norm of an element `(a, v, 0)` is the same on all levels. -/
lemma norm_of_mem {n : ℕ} {p : D.ParSp n} (hp : D.ParSp.toBase n p ∈ D.finSub) :
    ‖p‖ = ‖D.ParSp.toBase n p‖ := by
  have h1 : (D.ParSp.toBase n p).2.2 = 0 := hp.2.2
  have h2 : p.2.2 = 0 := D.Eu.toBase_injective n (by rw [map_zero, ← toBase_snd_snd]; exact h1)
  have e1 : ‖p‖ = max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) := rfl
  have e2 : ‖D.ParSp.toBase n p‖ = max ‖(D.ParSp.toBase n p).1‖
    (max ‖(D.ParSp.toBase n p).2.1‖ ‖(D.ParSp.toBase n p).2.2‖) := rfl
  rw [e1, e2, h1, h2, toBase_fst, toBase_snd_fst, norm_zero, norm_zero]

/-! ## 3. The neighbourhood -/

lemma secMem {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom) : D.incE p₀.2.2 ∈ D.U := hp₀.1.2

/-- **The neighbourhood of a point of the domain on which the local formulas hold for all sections near `η₀`.** -/
def fillNear {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom) : Set (D.ParSp 0) :=
  D.fillDom ∩ {p | D.incE p.2.2 ∈ (D.fillData hβ hU (D.secMem hp₀)).G}

variable {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom)

lemma isOpen_fillNear : IsOpen (D.fillNear hβ hU hp₀) :=
  D.isOpen_fillDom.inter ((D.fillData hβ hU (D.secMem hp₀)).isOpen_G.preimage
    (D.incE.continuous.comp (continuous_snd.comp continuous_snd)))

lemma mem_fillNear : p₀ ∈ D.fillNear hβ hU hp₀ := ⟨hp₀, D.mem_fillData_G hβ hU (D.secMem hp₀)⟩

lemma parInc_mem_dom {p : D.ParSp 0} (hp : p ∈ D.fillNear hβ hU hp₀) :
    D.parInc 0 p ∈ (D.fillData hβ hU (D.secMem hp₀)).dom := by
  refine ⟨hp.1.2, D.v_mem_of_fillDom hp.1, ?_⟩
  change D.incOp 0 p.2.2 ∈ _
  rw [incOp_zero]; exact hp.2

/-- The form of `f̂` is that of the data. -/
lemma formOf_fill_eq_base {p : D.ParSp 0} (hp : p ∈ D.fillNear hβ hU hp₀) :
    D.formOf J (fill hβ hU p) = (D.fillData hβ hU (D.secMem hp₀)).base (D.parInc 0 p) := by
  rw [formOf_fill hβ hU hp.1]
  have e : D.secOf p = D.centre.sec (D.incOp 0 p.2.2) := by rw [incOp_zero]; rfl
  rw [e]; rfl

/-! ## 4. The filled section on the levels -/

section Jet

variable {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {O : D.A.ι → Set (D.family.𝔡.E × ℂ × V₁)}
  {Λ : D.A.ι → D.family.𝔡.E × ℂ × V₁ → ℝ × V₁ × V₁ →L[ℝ] E} {r : E × E →L[ℝ] V₁}
  {Φ₁ Φ₂ : nodalPts α.dom → V₂ → V₂ →L[ℝ] E} {P₁ P₂ : nodalPts α.dom → V₂ →L[ℝ] E}
  {R : (E × E) × (E × E) →L[ℝ] V₂}
  (H : (D.fillData hβ hU (D.secMem hp₀)).IsJet (fun p _ => (D.fillData hβ hU (D.secMem hp₀)).base p)
    O Λ r Φ₁ Φ₂ P₁ P₂ R)
  {N : Set (D.ParSp 0)} (hN : IsOpen N) (hNs : N ⊆ D.fillNear hβ hU hp₀)

include hNs in
lemma parInc_mem_lvl {n : ℕ} {p : D.ParSp n} (hp : p ∈ D.ParSp.lvlSet N n) :
    D.parInc n p ∈ (D.fillData hβ hU (D.secMem hp₀)).par.lvlSet (D.fillData hβ hU (D.secMem hp₀)).dom n := by
  rw [ScBanach.mem_lvlSet]
  exact (toBase_parInc n p).symm ▸ parInc_mem_dom hβ hU hp₀ (hNs hp)

include hNs in
/-- **The filled section on the level `n`.** -/
theorem levelMap_fill {n : ℕ} {p : D.ParSp n} (hp : p ∈ D.ParSp.lvlSet N n) :
    levelMap (F := D.Fu J) (fill hβ hU) n p = H.lvl n (D.parInc n p) 0 := by
  have hm := parInc_mem_lvl hβ hU hp₀ hNs hp
  have h1 : D.centre.form (D.fillData hβ hU (D.secMem hp₀)).JJ
      ((D.centre.forms (D.fillData hβ hU (D.secMem hp₀)).JJ).toBase n (H.lvl n (D.parInc n p) 0)) =
        (D.fillData hβ hU (D.secMem hp₀)).base (D.parInc 0 (D.ParSp.toBase n p)) := by
    rw [H.toBase_lvl hm, H.form_fam hm]
    exact congrArg _ (toBase_parInc n p)
  exact levelMap_eq_of_toBase_eq (D.centre.form_injective (JJ := D.JJ J)
    (h1.trans (formOf_fill_eq_base hβ hU hp₀ (hNs hp)).symm))

variable (hf : IsScSmooth N (fill (J := J) hβ hU))

include hN hNs hf in
/-- The derivative of the filled section in the direction of `η`. -/
theorem scDeriv_fill_eq {x : D.ParSp 1} (hx : x ∈ D.ParSp.lvlSet N 1) {k : D.ParSp 0} (hk : k ∈ D.etaSub) :
    scDeriv N (fill hβ hU) x k = H.levelOp 0 (D.parInc 0 (D.ParSp.toBase 1 x)) (D.secPart 0 k) := by
  have hx0 : D.ParSp.toBase 1 x ∈ N := hx
  have hfd := p1ncd_hasFDerivAt hN hf.isSc1 hx
  have key : ∀ w : D.Eu 1, scDeriv N (fill hβ hU) x (D.etaInc (D.Eu.toBase 1 w)) =
      H.levelOp 0 (D.parInc 0 (D.ParSp.toBase 1 x)) (D.secPart 0 (D.etaInc (D.Eu.toBase 1 w))) := fun w => by
    have ek : D.ParSp.toBase 1 ((0, (0, w)) : D.ParSp 1) = D.etaInc (D.Eu.toBase 1 w) :=
      Prod.ext (toBase_fst 1 _) (Prod.ext (toBase_snd_fst 1 _) (toBase_snd_snd 1 _))
    have hm : D.etaInc (D.Eu.toBase 1 w) ∈ D.ParSp.levelSub D.etaSub 0 := by
      rw [ScBanach.levelSub_zero]; exact ⟨rfl, rfl, trivial⟩
    have h1 := hasDerivAt_line hfd ((0, (0, w)) : D.ParSp 1)
    rw [ContinuousLinearMap.comp_apply, ek] at h1
    have hp := parInc_mem_lvl (n := 0) hβ hU hp₀ hNs hx0
    have h2 := (H.dirJet 0).der₁ _ hp (D.secPart 0 (D.etaInc (D.Eu.toBase 1 w)))
    rw [FillData.IsJet.levelOp, (H.dirJet 0).op_apply hp]
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have hc : Continuous fun t : ℝ => D.ParSp.toBase 1 (x + t • ((0, (0, w)) : D.ParSp 1)) :=
      (D.ParSp.toBase 1).continuous.comp (by fun_prop)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, D.ParSp.toBase 1 (x + t • ((0, (0, w)) : D.ParSp 1)) ∈ N :=
      hc.continuousAt.preimage_mem_nhds (hN.mem_nhds (by rw [zero_smul, add_zero]; exact hx0))
    filter_upwards [hev] with t ht
    have e1 := levelMap_fill (n := 0) hβ hU hp₀ H hNs ht
    rw [levelMap_zero] at e1
    refine e1.trans ?_
    rw [map_add, map_smul, ek, map_add, map_smul, parInc_of_mem hβ hU hm]
  have hd : DenseRange (D.Eu.toBase 1) := D.Eu.denseRange_inclK 0 1
  have h3 := congrFun (hd.equalizer
    ((scDeriv N (fill hβ hU) x).continuous.comp D.etaInc.continuous)
    ((H.levelOp 0 (D.parInc 0 (D.ParSp.toBase 1 x))).continuous.comp
      ((D.secPart 0).continuous.comp D.etaInc.continuous)) (funext key)) k.2.2
  have e : D.etaInc k.2.2 = k :=
    Prod.ext (show (0 : α.dom.nodes → ℂ) = k.1 from hk.1.symm)
      (Prod.ext (show (0 : D.family.𝔡.E) = k.2.1 from hk.2.1.symm) rfl)
  simp only [Function.comp_apply, e] at h3
  exact h3

include hN hNs hf in
/-- **`D₃f̂(p)` on the level `n` without loss of level**: for `p` on the level `n + 1` it is the operator of the data at `p`
as a point of the level `n`. -/
theorem levelDeriv_fill {n : ℕ} {x : D.ParSp (n + 1)} (hx : x ∈ D.ParSp.lvlSet N (n + 1)) {k : D.ParSp n}
    (hk : k ∈ D.ParSp.levelSub D.etaSub n) :
    levelDeriv (scDeriv N (fill (J := J) hβ hU)) n x k =
      H.levelOp n (D.parInc n (D.ParSp.incl n x)) (D.secPart n k) := by
  refine (D.Fu J).toBase_injective n ?_
  have hx1 : D.ParSp.incl n x ∈ D.ParSp.lvlSet N n := hx
  rw [hf.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx k]
  refine (scDeriv_fill_eq hβ hU hp₀ H hN hNs hf (D.ParSp.mem_lvlSet_shift_toBase.2 hx) hk).trans ?_
  refine Eq.trans ?_ (H.toBase_levelOp (parInc_mem_lvl hβ hU hp₀ hNs hx1) (D.secPart n k)).symm
  rw [toBase_secPart, ← D.ParSp.shift_toBase, D.ParSp.toBase_succ]
  exact congrArg (fun q => H.levelOp 0 q _) (toBase_parInc n _).symm

end Jet

/-! ## 5. Propositions 4.23 (2) and 4.25 -/

variable {N : Set (D.ParSp 0)} (hN : IsOpen N) (hNs : N ⊆ D.fillNear hβ hU hp₀)
  {e : D.ParSp 0} (he : e ∈ D.ParSp.smooth)

include hNs in
/-- **Proposition 4.23 (2)**: on every level `n` the map `η ↦ f̂(e + a + η)` is of class `C¹`, for every `a`. -/
theorem contDiffOn_fill (n : ℕ) (a : D.ParSp n) :
    ContDiffOn ℝ 1 (fun η : D.ParSp.levelSub D.etaSub n =>
      levelMap (F := D.Fu J) (fill hβ hU) n (a + η + ncMap_lift he n))
      {η | a + (η : D.ParSp n) + ncMap_lift he n ∈ D.ParSp.lvlSet N n} := by
  obtain ⟨Φ₁, Φ₂, -, H⟩ := (D.fillData hβ hU (D.secMem hp₀)).exists_isJet
  have h1 := H.contDiffOn_levelMap_line n (D.parInc n (a + ncMap_lift he n))
  have e1 : ∀ η : D.ParSp.levelSub D.etaSub n, D.parInc n (a + η + ncMap_lift he n) =
      D.parInc n (a + ncMap_lift he n) + (D.fillData hβ hU (D.secMem hp₀)).secInc n (D.secPart n η) :=
    fun η => by rw [add_right_comm, map_add, parInc_of_mem hβ hU η.2]
  have h2 := h1.comp (f := fun η : D.ParSp.levelSub D.etaSub n => D.secPart n η)
    ((D.secPart n).comp (D.ParSp.levelSub D.etaSub n).subtypeL).contDiff.contDiffOn
    (s := {η : D.ParSp.levelSub D.etaSub n | a + (η : D.ParSp n) + ncMap_lift he n ∈
      D.ParSp.lvlSet N n}) fun η hη => by
      have h3 := parInc_mem_lvl hβ hU hp₀ hNs hη
      rw [e1] at h3; exact h3
  refine h2.congr fun η hη => ?_
  rw [levelMap_fill hβ hU hp₀ H hNs hη, e1]; rfl

include hN hNs in
/-- **Proposition 4.25 at a smooth point `e`**: `|[D₃f̂(e + a) - D₃f̂(e + a + η)] h|_n ≤ λ |h|_n` for `a` small and `η` small
on the level `n`. -/
theorem contraction_fill (heN : e ∈ N) (hf : IsScSmooth N (fill (J := J) hβ hU)) (n : ℕ) {lam : ℝ} (hl : 0 < lam) :
    ∃ r > 0, ∀ a : D.ParSp (n + 1), D.ParSp.toBase (n + 1) a ∈ D.finSub →
      ‖D.ParSp.toBase (n + 1) a‖ < r → a + ncMap_lift he (n + 1) ∈ D.ParSp.lvlSet N (n + 1) →
      ∀ η : D.ParSp (n + 1), η ∈ D.ParSp.levelSub D.etaSub (n + 1) → ‖D.ParSp.incl n η‖ < r →
      a + η + ncMap_lift he (n + 1) ∈ D.ParSp.lvlSet N (n + 1) →
      ∀ h : D.ParSp n, h ∈ D.ParSp.levelSub D.etaSub n →
        ‖levelDeriv (scDeriv N (fill (J := J) hβ hU)) n (a + ncMap_lift he (n + 1)) h -
          levelDeriv (scDeriv N (fill (J := J) hβ hU)) n (a + η + ncMap_lift he (n + 1)) h‖ ≤ lam * ‖h‖ := by
  obtain ⟨Φ₁, Φ₂, -, H⟩ := (D.fillData hβ hU (D.secMem hp₀)).exists_isJet
  have he' : ncMap_lift he n ∈ D.ParSp.lvlSet N n := by
    rw [ScBanach.mem_lvlSet, ncMap_toBase_lift]; exact heN
  obtain ⟨C, hC, r, hr, -, hlip⟩ := H.exists_levelOp_lipschitz (parInc_mem_lvl hβ hU hp₀ hNs he')
  set M := ‖D.parInc n‖ + ‖D.secPart n‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hM1 : ‖D.parInc n‖ ≤ M := by rw [hM]; linarith [norm_nonneg (D.secPart n)]
  have hM2 : ‖D.secPart n‖ ≤ M := by rw [hM]; linarith [norm_nonneg (D.parInc n)]
  refine ⟨min (r / M) (lam / (C * M * M)), by positivity, fun a haA har haN η hη hηr haη h hh => ?_⟩
  have hηr1 : ‖D.ParSp.incl n η‖ < r / M := hηr.trans_le (min_le_left _ _)
  have hηr2 : ‖D.ParSp.incl n η‖ ≤ lam / (C * M * M) := (hηr.trans_le (min_le_right _ _)).le
  have hηm : D.ParSp.incl n η ∈ D.ParSp.levelSub D.etaSub n := hη
  -- the points on the level `n`
  have ha1 : ‖D.ParSp.incl n a‖ < r / M := by
    have : D.ParSp.toBase n (D.ParSp.incl n a) ∈ D.finSub := haA
    rw [norm_of_mem this]; exact lt_of_lt_of_le har (min_le_left _ _)
  have hp : D.parInc n (D.ParSp.incl n (a + ncMap_lift he (n + 1))) ∈ ball (D.parInc n (ncMap_lift he n)) r := by
    rw [mem_ball, dist_eq_norm, map_add, ncMap_incl_lift, map_add, add_sub_cancel_right]
    calc ‖D.parInc n (D.ParSp.incl n a)‖ ≤ M * ‖D.ParSp.incl n a‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ < M * (r / M) := by gcongr
      _ = r := mul_div_cancel₀ _ hM0.ne'
  have hs1 : ‖D.secPart n (D.ParSp.incl n η)‖ ≤ M * ‖D.ParSp.incl n η‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have hs2 : ‖D.secPart n (D.ParSp.incl n η)‖ < r := hs1.trans_lt (by
    calc M * ‖D.ParSp.incl n η‖ < M * (r / M) := by gcongr
      _ = r := mul_div_cancel₀ _ hM0.ne')
  have h1 := (hlip _ hp _ hs2).2
  have e1 : D.parInc n (D.ParSp.incl n (a + η + ncMap_lift he (n + 1))) =
      D.parInc n (D.ParSp.incl n (a + ncMap_lift he (n + 1))) +
        (D.fillData hβ hU (D.secMem hp₀)).secInc n (D.secPart n (D.ParSp.incl n η)) := by
    rw [add_right_comm, map_add, map_add, parInc_of_mem hβ hU hηm]
  rw [levelDeriv_fill hβ hU hp₀ H hN hNs hf haN hh, levelDeriv_fill hβ hU hp₀ H hN hNs hf haη hh, e1]
  refine (norm_sub_rev _ _).trans_le ?_
  calc _ ≤ ‖H.levelOp n (D.parInc n (D.ParSp.incl n (a + ncMap_lift he (n + 1))) +
          (D.fillData hβ hU (D.secMem hp₀)).secInc n (D.secPart n (D.ParSp.incl n η))) -
          H.levelOp n (D.parInc n (D.ParSp.incl n (a + ncMap_lift he (n + 1))))‖ * ‖D.secPart n h‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * (M * (lam / (C * M * M)))) * (M * ‖h‖) := by
        have h2 : ‖D.secPart n h‖ ≤ M * ‖h‖ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        have h3 := h1.trans (mul_le_mul_of_nonneg_left (hs1.trans (mul_le_mul_of_nonneg_left hηr2 hM0.le)) hC.le)
        exact mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
    _ = lam * ‖h‖ := by field_simp

variable {o : NodeOrder α.dom}

/-- **Propositions 4.23 (2) and 4.25 near every point of the domain of the retraction**, in the form of `FilledEstimates`: the
neighbourhood is the same for all levels, and the statements hold at all of its smooth points. -/
theorem exists_nhds_fill {e₀ : D.ParSp 0} (he₀ : e₀ ∈ D.fillOpen J o hβ) :
    ∃ N₀ : Set (D.ParSp 0), IsOpen N₀ ∧ e₀ ∈ N₀ ∧ N₀ ⊆ D.fillOpen J o hβ ∧
      ∀ N : Set (D.ParSp 0), IsOpen N → N ⊆ N₀ → ∀ (_ : IsScSmooth N (fill (J := J) hβ hU)) (e : D.ParSp 0)
        (he : e ∈ D.ParSp.smooth), e ∈ N →
        (∀ m : ℕ, ∃ r > 0, ∀ a : D.ParSp m, D.ParSp.toBase m a ∈ D.finSub → ‖D.ParSp.toBase m a‖ < r →
          ContDiffOn ℝ 1 (fun η : D.ParSp.levelSub D.etaSub m =>
            levelMap (F := D.Fu J) (fill hβ hU) m (a + η + ncMap_lift he m))
            {η | a + (η : D.ParSp m) + ncMap_lift he m ∈ D.ParSp.lvlSet N m}) ∧
        ∀ m : ℕ, ∀ lam > 0, ∃ r > 0, ∀ a : D.ParSp (m + 1), D.ParSp.toBase (m + 1) a ∈ D.finSub →
          ‖D.ParSp.toBase (m + 1) a‖ < r → a + ncMap_lift he (m + 1) ∈ D.ParSp.lvlSet N (m + 1) →
          ∀ η : D.ParSp (m + 1), η ∈ D.ParSp.levelSub D.etaSub (m + 1) → ‖D.ParSp.incl m η‖ < r →
          a + η + ncMap_lift he (m + 1) ∈ D.ParSp.lvlSet N (m + 1) →
          ∀ h : D.ParSp m, h ∈ D.ParSp.levelSub D.etaSub m →
            ‖levelDeriv (scDeriv N (fill (J := J) hβ hU)) m (a + ncMap_lift he (m + 1)) h -
              levelDeriv (scDeriv N (fill (J := J) hβ hU)) m (a + η + ncMap_lift he (m + 1)) h‖ ≤
                lam * ‖h‖ := by
  have h0 := fillOpen_subset o hβ he₀
  refine ⟨D.fillNear hβ hU h0 ∩ D.fillOpen J o hβ, (isOpen_fillNear hβ hU h0).inter (D.fillBase J o hβ).isOpen,
    ⟨mem_fillNear hβ hU h0, he₀⟩, inter_subset_right, fun N hN hNs hf e he heN => ⟨fun m => ?_, fun m lam hl => ?_⟩⟩
  · exact ⟨1, one_pos, fun a _ _ => contDiffOn_fill hβ hU h0 (hNs.trans inter_subset_left) he m a⟩
  · exact contraction_fill hβ hU h0 hN (hNs.trans inter_subset_left) he heN hf m hl

end GoodData

end GWMemoir.General
