import GWMemoir.General.CoreJoinEstimates
import GWMemoir.General.CoreJoinRadius

/-!
# The uniform parametrices of the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23, pp. 119–121.

For a smooth section `k₀` let `T_{(a, v)} = D₃ f̂(a, v, k₀)`.  Off the nodes a parametrix does not depend on the parameters, up to
small terms; on the necks it is given by the filled operators.  Both together give the uniform parametrices of `T`.

* `FillData.IsNeckParametrized`: the parametrices on the necks, over an atlas with smaller discs at the nodal points.
* **`FillData.exists_parametrices`**: the uniform parametrices from those on the necks.
* `FillData.HasNeckParametrices`: the parametrices on the necks for all sections with `‖k₀‖ ≤ b` and small `a₀`.
* `GoodData.IsTightShort`: the sections in `U` are shorter than the radius of `exists_tightRadius`; `GoodData.fillTight`: the data of
  the filled section for all sections in `U`; `GoodData.isTight_fillTight`: the conditions on the ranges on the necks.
* **`GoodData.hasParametrices`**, **`GoodData.exists_filledEstimates`**: the uniform parametrices, and the statements of
  Propositions 4.23 and 4.25 near the smooth points with small `a`, from the parametrices on the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff)
open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The join over the data of the filled section -/

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A A' : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

/-- The parts of the coordinate discs are neighbourhoods of the nodal points. -/
lemma HolAtlas.deep_mem_nhds (A : HolAtlas (E := E) X u) (x : nodalPts X) (σ : ℝ) : A.deep x σ ∈ 𝓝 x.1 := by
  have h1 : ContinuousAt (fun z => ‖A.neck x z‖) x.1 := ((A.neck x).continuousAt (A.neck_mem x)).norm
  filter_upwards [(A.neck x).open_source.mem_nhds (A.neck_mem x),
    h1.eventually_lt continuousAt_const (by rw [A.neck_zero, norm_zero]; exact Real.exp_pos (-2 * Real.pi * σ))]
    with z h2 h3 using ⟨h2, h3.le⟩

/-- A shifted atlas is an atlas for the same centre. -/
lemma HolAtlas.IsShift.centre {s₀ : ℝ} (hs : A.IsShift A' s₀) (h : IsCentre A δ) : IsCentre A' δ :=
  ⟨h.smooth, h.matching, hs.sep, h.pos, h.mono, h.lt⟩

/-- Sc-operators which are inverse to each other on the level `0` are so on all levels. -/
lemma scOperator_inv_level {E₁ E₂ : ScBanach} {S : ScOperator E₁ E₂} {S' : ScOperator E₂ E₁}
    (h : ∀ v, S' 0 (S 0 v) = v) (n : ℕ) (v : E₁ n) : S' n (S n v) = v :=
  E₁.toBase_injective n (by rw [S'.toBase_comm, S.toBase_comm, h])

namespace FillData

variable {h : IsCentre A δ} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {D : FillData h J L W}

variable (D) in
/-- **The family over the atlas `A'`**: `T_b` is `(a, v) ↦ D₃ f̂(a, v, k₀)`, read between the spaces of sections and forms of `A'`. -/
def IsFrozenFamily (h' : IsCentre A' δ) (k₀ : h.sections 0)
    (T : (X.nodes → ℂ) × W → ScOperator h'.sections (h'.forms (ComplexAlong.of J h'.smooth))) : Prop :=
  ∀ b, D.frozen k₀ b ∈ D.dom → ∀ (ζ' : h'.sections 0) (ζ : h.sections 0), h.sec ζ = h'.sec ζ' →
    h'.form (ComplexAlong.of J h'.smooth) (T b 0 ζ') = D.lin (D.frozen k₀ b) ζ

variable (D) in
/-- **The parametrices on the necks** near `b₀ = (a₀, v₀)`, over an atlas whose necks are those of `A` from `s₀` on, for glued
necks which are long compared with `s₀`. -/
def IsNeckParametrized (k₀ : h.sections 0) (b₀ : (X.nodes → ℂ) × W) : Prop :=
  ∃ (s₀ : ℝ) (A' : HolAtlas (E := E) X u) (h' : IsCentre A' δ), A.IsShift A' s₀ ∧ ‖b₀.1‖ < glSmall (2 * s₀ + 16) ∧
    ∀ T, D.IsFrozenFamily h' k₀ T → ∀ (n : ℕ) (C : CutPair h'.sections (h'.forms (ComplexAlong.of J h'.smooth))),
      h'.IsCutPair C → Nonempty (NeckParametrix T b₀ n C)

/-- **The uniform parametrices from those on the necks**: for a smooth section `k₀` such that along `t k₀`, `0 ≤ t ≤ 1`, the
transport and the derivative of `exp` are invertible. -/
theorem exists_parametrices {k₀ : h.sections 0} (hk₀ : k₀ ∈ h.sections.smooth) {b₀ : (X.nodes → ℂ) × W}
    (hb : D.frozen k₀ b₀ ∈ D.dom)
    (hO : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, vecAt u (t • h.sec k₀) y ∈ transportUnits L J ∧
      IsUnit (L.dex (u y) (t • h.sec k₀ y)))
    (hN : D.IsNeckParametrized k₀ b₀)
    {S : (X.nodes → ℂ) × W → ScOperator h.sections (h.forms D.JJ)}
    (hS : ∀ b, D.frozen k₀ b ∈ D.dom → ∀ ζ, h.form D.JJ (S b 0 ζ) = D.lin (D.frozen k₀ b) ζ) (n : ℕ) :
    Nonempty (LeftParametrixAt S b₀ n) ∧ Nonempty (RightParametrixAt S b₀ n) := by
  obtain ⟨s₀, A', h', hs, hr, hN⟩ := hN
  obtain ⟨Ψ, Ψ', hΨ, hΨ'⟩ := h.exists_sectionsIso h'
  obtain ⟨Φ, Φ', hΦ, hΦ', i1, i2⟩ := h.exists_formsIso h' (JJ := D.JJ)
  have j1 : ∀ v, Ψ' 0 (Ψ 0 v) = v := fun v => h.sec_injective (by rw [hΨ', hΨ])
  have j2 : ∀ v, Ψ 0 (Ψ' 0 v) = v := fun v => h'.sec_injective (by rw [hΨ, hΨ'])
  let T : (X.nodes → ℂ) × W → ScOperator h'.sections (h'.forms (ComplexAlong.of J h'.smooth)) := fun b =>
    ⟨fun n => (Φ n).comp ((S b n).comp (Ψ' n)), fun n x => by
      change _ = Φ n (S b n (Ψ' n (h'.sections.incl n x)))
      rw [← Ψ'.incl_comm, ← (S b).incl_comm, ← Φ.incl_comm]; rfl⟩
  have hT : D.IsFrozenFamily h' k₀ T := fun b hb ζ' ζ hζ => by
    have e : Ψ' 0 ζ' = ζ := h.sec_injective (by rw [hΨ', hζ])
    refine (hΦ (S b 0 (Ψ' 0 ζ'))).trans ?_
    rw [e]; exact hS b hb ζ
  obtain ⟨C, hC⟩ := h'.exists_cutPair (JJ := ComplexAlong.of J h'.smooth) hs.disjoint
  obtain ⟨w, hw⟩ := h.sections.mem_smooth_iff.1 hk₀ n
  have hk : h'.secL n (Ψ n w) = h.sec k₀ := by
    change h'.sec (h'.sections.toBase n (Ψ n w)) = _
    rw [Ψ.toBase_comm, hΨ, hw]
  have hcls : ∀ i, SecClass (3 + i) (δ i) u (h'.secL n (Ψ n w)) := fun i => by
    obtain ⟨w', hw'⟩ := h.sections.mem_smooth_iff.1 hk₀ i
    rw [hk, ← hw']; exact h.secClass_toBase w'
  obtain ⟨Co⟩ := h'.exists_coreParametrix n hs.disjoint hC (isCoreFamily hs hb hr hT hk)
    (continuous_snd.continuousAt) continuousAt_const
    (by filter_upwards [D.isOpen_V.mem_nhds hb.2.1] with v hv using ⟨D.smooth_j v hv, D.isUnit v hv⟩)
    (fun x hx => by
      filter_upwards [A.deep_mem_nhds ⟨x, hx⟩ 0] with z hz using D.agrees _ hb.2.1 ⟨x, hx⟩ z hz)
    hcls (fun y t ht => by rw [hk]; exact hO y t ht)
  obtain ⟨Ne⟩ := hN T hT n C hC
  have hconj : ∀ᶠ b in 𝓝 b₀, ∀ x, T b n (Ψ n x) = Φ n (S b n x) := Eventually.of_forall fun b x => by
    change Φ n (S b n (Ψ' n (Ψ n x))) = _
    rw [scOperator_inv_level j1]
  obtain ⟨Le⟩ := exists_leftParametrixAt Co Ne
  obtain ⟨Ri⟩ := exists_rightParametrixAt Co Ne
  exact ⟨leftParametrixAt_of_conj (Φ := Φ) (fun n x => scOperator_inv_level j1 n x) hconj Le,
    rightParametrixAt_of_conj (fun n x => scOperator_inv_level j2 n x) (fun n x => scOperator_inv_level i1 n x) hconj Ri⟩

variable (D) in
/-- **The parametrices on the necks**: for every bound `b` there is `r₀ > 0` such that the parametrices exist at the smooth sections
`k₀` with `‖k₀‖ ≤ b` for `|a₀| < r₀`. -/
def HasNeckParametrices : Prop :=
  ∀ b : ℝ, ∃ r₀ > 0, ∀ k₀ ∈ h.sections.smooth, ‖k₀‖ ≤ b → ∀ b₀ : (X.nodes → ℂ) × W, D.frozen k₀ b₀ ∈ D.dom →
    ‖b₀.1‖ < r₀ → D.IsNeckParametrized k₀ b₀

end FillData

/-! ## 2. Good data with short sections -/

namespace GoodData

variable [T2Space Q] {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {J : AlmostComplexStructure E Q}

variable (J) in
/-- **The sections in `U` are so short that the part of first order is close to `½ (∂_s + J ∂_t)`**: there are `0 < ε < ε'` such that
the conditions `IsTightVec` hold for the vectors of length `< ε'`, and `|η(z)| < ε` for `η ∈ U`, `z ∈ S`. -/
def IsTightShort (D : GoodData α) : Prop :=
  ∃ ε ε', ε < ε' ∧ (∀ (q : Q) (w : E), metricNorm D.g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε' → IsTightVec J D.L D.g q w) ∧
    ∀ v ∈ D.U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ε

variable {D : GoodData α} {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma IsTightShort.short (h : D.IsTightShort J) : D.IsShort J :=
  let ⟨ε, _, h1, h2, h3⟩ := h
  ⟨ε, fun x hx => (h2 x.proj x.2 (hx.trans h1)).units, h3⟩

/-- Along `t k`, `k ∈ U`, `0 ≤ t ≤ 1`, the transport and the derivative of `exp` are invertible. -/
lemma IsTightShort.units (h : D.IsTightShort J) {k : D.centre.sections 0} (hk : k ∈ D.U) (y : α.dom.S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : vecAt α.u (t • D.centre.sec k) y ∈ transportUnits D.L J ∧
      IsUnit (D.L.dex (α.u y) (t • D.centre.sec k y)) := by
  obtain ⟨ε, ε', h1, h2, h3⟩ := h
  have h4 := h2 (α.u y) (t • D.centre.sec k y)
    ((metricNorm_smul_le D.g (α.u y) (D.centre.sec k y) ht).trans_lt ((h3 k hk y).trans h1))
  exact ⟨h4.units, h4.dex⟩

/-- The ranges on the necks for all sections of `U`. -/
theorem IsTightShort.exists_range (h : D.IsTightShort J) : ∃ K : nodalPts α.dom → Set (E × E), D.A.NeckRange J D.L K ∧
    (∀ q ∈ D.U, ∀ x, ∀ p : ℝ × ℝ, 0 ≤ p.1 → D.A.neckPair (D.centre.sec q) x p ∈ K x) ∧
    (∀ x, ∀ w ∈ K x, ∀ t ∈ Icc (0 : ℝ) 1, (w.1, t • w.2) ∈ K x) ∧ (∀ x, K x ⊆ leadDom J D.L (D.A.neckQ x)) ∧
    ∀ x, ∀ w ∈ K x, ‖(crStr J D.L (D.A.neckQ x) w - readJ J (D.A.neckQ x) w.1).comp (readJ J (D.A.neckQ x) w.1)‖ < 1 := by
  obtain ⟨ε, ε', h1, h2, h3⟩ := h
  have hsm : ∀ q ∈ D.U, D.𝒟.SmallOnDisks D.L D.A.neckQ α.u (D.centre.sec q) := fun q hq =>
    D.ψ_eq ▸ D.small _ hq
  have hR := neckRange_pairBall (D := D) (J := J) (ε := ε') (fun x hx => (h2 x.proj x.2 hx).units) h1
  have key : ∀ x, ∀ w ∈ pairBall E ε, ∃ (q : Q) (W : E), q ∈ (D.A.neckQ x).source ∧ ‖D.A.neckQ x q‖ < 4 ∧
      IsTightVec J D.L D.g q W ∧ w = (D.A.neckQ x q, rd (D.A.neckQ x) q W) := by
    rintro x ⟨a, w⟩ hw
    have ht : a ∈ (D.A.neckQ x).target := (hR.sub x hw).2.1
    have hy := (D.A.neckQ x).map_target ht
    have hya : D.A.neckQ x ((D.A.neckQ x).symm a) = a := (D.A.neckQ x).right_inv ht
    have ha : ‖D.A.neckQ x ((D.A.neckQ x).symm a)‖ < 4 := by
      rw [hya]; exact (mem_closedBall_zero_iff.1 hw.1).trans_lt (by norm_num)
    have hW := rd_rdInv (D.A.neckQ_mem x) hy w
    refine ⟨_, rdInv (D.A.neckQ x) ((D.A.neckQ x).symm a) w, hy, ha, h2 _ _ ?_, Prod.ext hya.symm hW.symm⟩
    rw [metricNorm_of_isFlatOver (glueCharts_flat x) hy ha]
    change ‖rd (D.A.neckQ x) ((D.A.neckQ x).symm a) (rdInv (D.A.neckQ x) ((D.A.neckQ x).symm a) w)‖ < ε'
    rw [hW]
    exact ((mem_closedBall_zero_iff.1 hw.2).trans (min_le_left _ _)).trans_lt h1
  refine ⟨fun _ => pairBall E ε, hR, fun q hq x p hp => ?_, fun x w hw t ht => ⟨hw.1, ?_⟩, fun x w hw => ?_, fun x w hw => ?_⟩
  · have hz : D.A.neckPt x p ∈ D.𝒟.cdisk x 1 := D.mem_cdisk_iff_deep.2 ((HolAtlas.neckPt_mem_deep hp).2 hp)
    have h4 := h3 q hq (D.A.neckPt x p)
    have hs := (hsm q hq).map_lt x _ hz
    rw [metricNorm_of_isFlatOver (glueCharts_flat x) ((hsm q hq).charts.maps x _ hz) (hs.trans (by norm_num))] at h4
    exact ⟨mem_closedBall_zero_iff.2 hs.le, mem_closedBall_zero_iff.2 (le_min h4.le ((hsm q hq).sec_le x _ hz))⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_closedBall_zero_iff.1 hw.2)
  · obtain ⟨q, W, k1, -, k3, rfl⟩ := key x w hw
    exact k3.mem_leadDom (D.A.neckQ_mem x) k1
  · obtain ⟨q, W, k1, k2, k3, rfl⟩ := key x w hw
    exact (k3.norm_crStr_le (D.A.neckQ_mem x) k1 (glueCharts_flat x) k2).trans_lt (by norm_num)

/-- **The data of the filled section for all sections of `U`.** -/
def fillTight (h : D.IsTightShort J) : FillData D.centre J D.L D.family.𝔡.E where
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
  G := D.U
  isOpen_G := D.isOpen_U
  K := h.exists_range.choose
  range := h.exists_range.choose_spec.1
  transport := fun q hq z => by
    have := (h.units hq z ⟨zero_le_one, le_rfl⟩).1
    rwa [one_smul] at this
  neck := h.exists_range.choose_spec.2.1

/-- The ranges are tight. -/
theorem isTight_fillTight (h : D.IsTightShort J) : (fillTight hβ h).IsTight :=
  ⟨h.exists_range.choose_spec.2.2.1, h.exists_range.choose_spec.2.2.2.1, h.exists_range.choose_spec.2.2.2.2⟩

variable (hS : D.IsTightShort J) {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom)
  {O : D.A.ι → Set (D.family.𝔡.E × ℂ × E)} {Λ : D.A.ι → D.family.𝔡.E × ℂ × E → ℝ × E × E →L[ℝ] E}
  {r : E × E →L[ℝ] E} {Φ₁ Φ₂ : nodalPts α.dom → E × E → E × E →L[ℝ] E} {P₁ P₂ : nodalPts α.dom → E × E →L[ℝ] E}
  {R : (E × E) × (E × E) →L[ℝ] E × E}
  (H : (D.fillData hβ hS.short (D.secMem hp₀)).IsJet (fun p _ => (D.fillData hβ hS.short (D.secMem hp₀)).base p)
    O Λ r Φ₁ Φ₂ P₁ P₂ R)

lemma secPart_mem_U {p : D.ParSp 0} (hp : p ∈ D.fillDom) : D.secPart 0 p ∈ D.U := by
  change D.incOp 0 p.2.2 ∈ D.U
  rw [incOp_zero]; exact hp.1.2

lemma frozen_mem_dom {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    (fillTight hβ hS).frozen (D.secPart 0 p) (D.finPart 0 p) ∈ (fillTight hβ hS).dom :=
  ⟨hp.2, D.v_mem_of_fillDom hp, secPart_mem_U hp⟩

include H in
/-- The operators of the family have the values of the derivative of the filled section. -/
lemma form_frozenOp {k : D.centre.sections 0} (hk : k ∈ D.centre.sections.smooth)
    (hG : k ∈ (D.fillData hβ hS.short (D.secMem hp₀)).G) (b : (α.dom.nodes → ℂ) × D.family.𝔡.E)
    (hb : (fillTight hβ hS).frozen k b ∈ (fillTight hβ hS).dom) (ζ : D.centre.sections 0) :
    D.centre.form (fillTight hβ hS).JJ (frozenOp hβ hS.short hp₀ H k b 0 ζ) =
      (fillTight hβ hS).lin ((fillTight hβ hS).frozen k b) ζ :=
  H.form_linOp (p := (D.fillData hβ hS.short (D.secMem hp₀)).frozen k b) ⟨hb.1, hb.2.1, hG⟩
    (frozen_smooth hβ hS.short hp₀ hk b) ζ

/-- **The uniform parametrices of the filled section** near the smooth points at which the necks have parametrices. -/
theorem hasParametrices {N : Set (D.ParSp 0)} (hNs : N ⊆ D.fillNear hβ hS.short hp₀)
    (hN : ∀ p ∈ N, p ∈ D.ParSp.smooth → (fillTight hβ hS).IsNeckParametrized (D.secPart 0 p) (D.finPart 0 p)) :
    HasParametrices hβ hS.short hp₀ H N := fun p hp hs n => by
  have hk := secPart_smooth hs
  have hd := (hNs hp).1
  have hG : D.secPart 0 p ∈ (D.fillData hβ hS.short (D.secMem hp₀)).G :=
    (parInc_mem_dom hβ hS.short hp₀ (hNs hp)).2.2
  have h1 := form_frozenOp hβ hS hp₀ H hk hG
  exact FillData.exists_parametrices (D := fillTight hβ hS) (k₀ := D.secPart 0 p) (b₀ := D.finPart 0 p)
    hk (frozen_mem_dom hβ hS hd) (fun y t ht => hS.units (secPart_mem_U hd) y ht) (hN p hp hs)
    (S := frozenOp hβ hS.short hp₀ H (D.secPart 0 p)) h1 n

/-- **Propositions 4.23 and 4.25 near the smooth points of the domain with small `a`**: for every bound `b` there is `r₀ > 0` such
that the estimates hold near every smooth point `(a, v, η)` with `|a| < r₀` and `‖η‖ < b`. -/
theorem exists_filledEstimates (hN : (fillTight hβ hS).HasNeckParametrices) {o : NodeOrder α.dom} (b : ℝ) :
    ∃ r₀ > 0, ∀ e₀ ∈ D.fillOpen J o hβ, e₀ ∈ D.fillDom → ‖(D.finPart 0 e₀).1‖ < r₀ → ‖D.secPart 0 e₀‖ < b →
      ∃ N : Set (D.ParSp 0), IsOpen N ∧ e₀ ∈ N ∧ N ⊆ D.fillOpen J o hβ ∧
        ∃ hf : IsScSmooth N (fill (J := J) hβ hS.short), ∀ (e : D.ParSp 0) (he : e ∈ D.ParSp.smooth), e ∈ N →
          FilledEstimates N (fill (J := J) hβ hS.short) D.finSub D.etaSub he hf := by
  obtain ⟨r₀, hr₀, h1⟩ := hN b
  refine ⟨r₀, hr₀, fun e₀ he₀ hd ha hk => ?_⟩
  let N₁ : Set (D.ParSp 0) := {p | ‖(D.finPart 0 p).1‖ < r₀ ∧ ‖D.secPart 0 p‖ < b}
  have hN₁ : IsOpen N₁ := (isOpen_lt (continuous_fst.comp (D.finPart 0).continuous).norm continuous_const).inter
    (isOpen_lt (D.secPart 0).continuous.norm continuous_const)
  obtain ⟨N, k1, k2, k3, hf, k4⟩ := filledEstimates_of_parametrices hβ hS.short he₀ hd hN₁ ⟨ha, hk⟩
    fun O Λ r Φ₁ Φ₂ P₁ P₂ R H => hasParametrices hβ hS hd H (N := N₁ ∩ D.fillNear hβ hS.short hd) inter_subset_right
      fun p hp hs => h1 _ (secPart_smooth hs) hp.1.2.le _ (frozen_mem_dom hβ hS hp.2.1) hp.1.1
  exact ⟨N, k1, k2, k3.trans inter_subset_right, hf, k4⟩

end GoodData

end GWMemoir.General
