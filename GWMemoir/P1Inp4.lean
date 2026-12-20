import GWMemoir.P1Inp3

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the zeros near the family of solutions of the
smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the polyfold of a family `D : P1GData2` with `P1GBNodal` and `P1GBTrans` (`GWMemoir.P1Inp2`).

Near `obj y₀ = (sm, (χ̂⁻¹ ∘ y₀, 0))` the zeros of `∂̄_J` in the model are the `obj p`: on the set
`W(y₀, r)` of points `(sm, (q, ξ))` with `‖ξ‖ < p1SecRad`, `q` in the domain of `χ̂` and
`|χ̂ ∘ q − y₀| < r` (`p1inpW`, open), a zero is `J`-holomorphic, so `M_q ∘ ex_id(ξ) = M_q`
(`p1cls_sm_chart`), so `ξ = 0` (`p1SmStableMap_of_iso`), and it is `obj (χ̂ ∘ q)`.

## Main results

* `p1inpW`, `p1inpW_isOpen`, `p1inp_obj_mem_W`;
* **`p1inp_zero_sm_eq`**: a zero `(sm, (q, ξ))` with `‖ξ‖ < p1SecRad` has `ξ = 0`;
* **`p1inp_zeros_W`**: the zeros in `W(y₀, r)` are the `obj p`, `|p − y₀| < r`;
* `P1InpSmChart` (the graph charts `P1SmChartAt` of the sheet on `W₀ ∩ W(y₀, r)` for arbitrarily
  small `r`, without the local uniqueness of the zeros) and **`p1inp_smLoc`**: `P1InpSmLoc` from
  `P1InpSmChart`;
* `p1inp_smChart_iff`, `p1inp_smFamily_iff`: `P1InpSmChart ↔ P1InpSmLoc ↔ P1SmFamily` for
  `p1inpObj`, so the hypothesis `P1InpSmChart` (in `memoir_theorem_1_12_p1_inp` through
  `p1inp_smLoc`) asks no more than the input `ha` of `memoir_theorem_1_12_p1_of_nodal` for this
  family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The zeros near the zero section of the smooth chart -/

section Loc

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "SS" => p1inpS hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "EV" => p1inp_evaluation D In h322

/-- The points `(q, ξ)` of `Ψ_sm` with `‖ξ‖ < p1SecRad`, `q` in the domain of `χ̂` and
`|χ̂ ∘ q − y₀| < r`. -/
def p1inpV (y₀ : Fin 3 → E2) (r : ℝ) : Set (p1g2Psi D .sm).O :=
  {z | ‖z.2.down.1‖ < p1SecRad D.As ∧ (∀ i, p1Pt z.1 i ∈ t4fChi.source) ∧
    (fun i => t4fChi (p1Pt z.1 i)) ∈ ball y₀ r}

/-- **The neighbourhood `W(y₀, r)` of `obj y₀`** in the summand of `Ψ_sm`. -/
def p1inpW (y₀ : Fin 3 → E2) (r : ℝ) : Set (SA).Obj :=
  (fun z : (p1g2Psi D .sm).O => (⟨ULift.up .sm, z⟩ : (SA).Obj)) '' p1inpV D y₀ r

lemma p1inp_continuous_pt (i : Fin 3) : Continuous fun p : p1Conf3 => p1Pt p i := by
  fin_cases i
  · exact continuous_fst.comp continuous_subtype_val
  · exact (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  · exact (continuous_snd.comp continuous_snd).comp continuous_subtype_val

theorem p1inpV_isOpen (y₀ : Fin 3 → E2) (r : ℝ) : IsOpen (p1inpV D y₀ r) := by
  have hξ : Continuous fun z : (p1g2Psi D .sm).O => ‖z.2.down.1‖ :=
    continuous_norm.comp (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))
  have hq : ∀ i, Continuous fun z : (p1g2Psi D .sm).O => p1Pt z.1 i :=
    fun i => (p1inp_continuous_pt i).comp continuous_fst
  set S : Set (p1g2Psi D .sm).O := {z | ∀ i, p1Pt z.1 i ∈ t4fChi.source} with hS
  have hSo : IsOpen S := by
    have : S = ⋂ i, (fun z : (p1g2Psi D .sm).O => p1Pt z.1 i) ⁻¹' t4fChi.source := by
      ext z; simp [hS]
    rw [this]
    exact isOpen_iInter_of_finite fun i => t4fChi.open_source.preimage (hq i)
  have hc : ContinuousOn (fun z : (p1g2Psi D .sm).O => fun i => t4fChi (p1Pt z.1 i)) S :=
    continuousOn_pi.2 fun i => t4fChi.continuousOn.comp (hq i).continuousOn fun z hz => hz i
  have h2 := hc.isOpen_inter_preimage hSo (isOpen_ball (x := y₀) (ε := r))
  have e : p1inpV D y₀ r = {z | ‖z.2.down.1‖ < p1SecRad D.As} ∩
      (S ∩ (fun z : (p1g2Psi D .sm).O => fun i => t4fChi (p1Pt z.1 i)) ⁻¹' ball y₀ r) := rfl
  rw [e]
  exact (isOpen_lt hξ continuous_const).inter h2

theorem p1inpW_isOpen (y₀ : Fin 3 → E2) (r : ℝ) : IsOpen (p1inpW D In h322 N hT y₀ r) :=
  isOpenMap_sigmaMk _ (p1inpV_isOpen D y₀ r)

/-- **`obj y₀ ∈ W(y₀, r)`** for `r > 0`. -/
theorem p1inp_obj_mem_W {y₀ : Fin 3 → E2} (hy₀ : Injective y₀) {r : ℝ} (hr : 0 < r) :
    p1inpObj D In h322 N hT y₀ ∈ p1inpW D In h322 N hT y₀ r := by
  refine ⟨p1inpSm D (p1inpConf y₀), ⟨?_, fun i => ?_, ?_⟩, rfl⟩
  · change ‖(0 : (p1H0 D.hAs D.δs D.h0s D.hmonos) 0)‖ < _
    rw [norm_zero]; exact p1SecRad_pos D.As
  · change p1Pt (p1inpConf y₀) i ∈ _
    rw [p1inpConf_pt hy₀]; exact t4fChi_symm_mem_source _
  · change (fun i => t4fChi (p1Pt (p1inpConf y₀) i)) ∈ _
    rw [p1inpConf_pt hy₀]
    have e : (fun i => t4fChi (t4fChi.symm (y₀ i))) = y₀ :=
      funext fun i => t4fChi.right_inv (by rw [t4fChi_target]; exact mem_univ _)
    rw [e]; exact mem_ball_self hr

/-- **A zero `(sm, (q, ξ))` of the model with `‖ξ‖ < p1SecRad` is `(q, 0)`.** -/
theorem p1inp_zero_sm_eq (z : (p1g2Psi D .sm).O) (hz : (⟨ULift.up .sm, z⟩ : (SA).Obj) ∈ ZS)
    (hξ : ‖z.2.down.1‖ < p1SecRad D.As) : z = p1inpSm D z.1 := by
  have h1 := p1inp_nf_sm D In h322 N hT k' δ' z hz hξ
  have h2 := p1inp_sm_nf D z.1
  obtain ⟨f⟩ := p1cls_iso_sm h1 h2
  have e := (p1SmStableMap_of_iso
    (hξ := p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le z.2.down)
    (hξ' := p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le (p1inpSm D z.1).2.down) f).2
  refine Prod.ext rfl ?_
  change z.2 = ULift.up ⟨0, _⟩
  exact congrArg ULift.up (Subtype.ext e)

/-- **The zeros in `W(y₀, r)` are the `obj p`, `|p − y₀| < r`.** -/
theorem p1inp_zeros_W (y₀ : Fin 3 → E2) (r : ℝ) :
    ∀ y ∈ ZS ∩ p1inpW D In h322 N hT y₀ r, ∃ p ∈ ball y₀ r, p1inpObj D In h322 N hT p = y := by
  rintro _ ⟨hz, z, ⟨hξ, hsrc, hball⟩, rfl⟩
  have hz0 := p1inp_zero_sm_eq D In h322 N hT k' δ' z hz hξ
  set p : Fin 3 → E2 := fun i => t4fChi (p1Pt z.1 i) with hp
  have hinj : Injective p := fun a b hab =>
    p1Pt_injective z.1 (t4fChi.injOn (hsrc a) (hsrc b) hab)
  have hconf : p1inpConf p = z.1 := by
    apply Subtype.ext
    have e' : ∀ i, p1Pt (p1inpConf p) i = p1Pt z.1 i := fun i => by
      rw [p1inpConf_pt hinj]; exact t4fChi.left_inv (hsrc i)
    exact Prod.ext (e' 0) (Prod.ext (e' 1) (e' 2))
  refine ⟨p, hball, ?_⟩
  change (⟨ULift.up .sm, p1inpSm D (p1inpConf p)⟩ : (SA).Obj) = ⟨ULift.up .sm, z⟩
  rw [hconf, ← hz0]

/-- **The graph charts of the sheet near `obj y₀`** (the field `P1SmChartAt` of `P1SmFamily`):
for every `y₀` of distinct points and `ε > 0` there are `0 < r ≤ ε` and an open `W₀ ∋ obj y₀`
with `P1SmChartAt` at `obj y₀` with radius `r` on `W₀ ∩ W(y₀, r)`.  The local uniqueness of the
zeros is not part of it (`p1inp_zeros_W`). -/
def P1InpSmChart : Prop :=
  ∀ y₀, Injective y₀ → ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧ ∃ W₀ : Set (SA).Obj, IsOpen W₀ ∧
    p1inpObj D In h322 N hT y₀ ∈ W₀ ∧
    P1SmChartAt (SS) (p1EvF_isScSmoothMap (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D)
        (CV) (EV))
      (dbarFunctor (FB) (H39) (IV) (HD) (CV)) (zeroMultisection (SA)) (ZS)
      (p1inpObj D In h322 N hT) y₀ r (W₀ ∩ p1inpW D In h322 N hT y₀ r)

/-- `P1SmChartAt` passes to smaller sets `W ⊆ W₀`. -/
theorem p1inp_smChartAt_mono {r : ℝ} {y₀ : Fin 3 → E2} {W W₀ : Set (SA).Obj} (hW : W ⊆ W₀)
    (h : P1SmChartAt (SS) (p1EvF_isScSmoothMap (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D)
        (CV) (EV))
      (dbarFunctor (FB) (H39) (IV) (HD) (CV)) (zeroMultisection (SA)) (ZS)
      (p1inpObj D In h322 N hT) y₀ r W₀) :
    P1SmChartAt (SS) (p1EvF_isScSmoothMap (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D)
        (CV) (EV))
      (dbarFunctor (FB) (H39) (IV) (HD) (CV)) (zeroMultisection (SA)) (ZS)
      (p1inpObj D In h322 N hT) y₀ r W :=
  fun K U hU hxU hUW => h K U hU hxU (hUW.trans hW)

/-- **`P1InpSmLoc` from the graph charts**: the open sets `W₀ ∩ W(y₀, r)` contain `obj y₀`, and
their zeros are the `obj p`, `|p − y₀| < r` (`p1inp_zeros_W`). -/
theorem p1inp_smLoc (H : P1InpSmChart D In h322 N hT k' δ') : P1InpSmLoc D In h322 N hT k' δ' := by
  intro y₀ hy₀ ε hε
  obtain ⟨r, hr, hrε, W₀, hWo, hxW, hc⟩ := H y₀ hy₀ ε hε
  refine ⟨r, hr, hrε, W₀ ∩ p1inpW D In h322 N hT y₀ r,
    hWo.inter (p1inpW_isOpen D In h322 N hT y₀ r),
    ⟨hxW, p1inp_obj_mem_W D In h322 N hT hy₀ hr⟩, fun y hy => ?_, hc⟩
  exact p1inp_zeros_W D In h322 N hT k' δ' y₀ r y ⟨hy.1, hy.2.2⟩

/-- **`P1InpSmChart` is the fifth field of `P1SmFamily` for `p1inpObj`**: it is equivalent to
`P1InpSmLoc`. -/
theorem p1inp_smChart_iff : P1InpSmChart D In h322 N hT k' δ' ↔ P1InpSmLoc D In h322 N hT k' δ' := by
  refine ⟨p1inp_smLoc D In h322 N hT k' δ', fun H y₀ hy₀ ε hε => ?_⟩
  obtain ⟨r, hr, hrε, W₀, hWo, hxW, -, hc⟩ := H y₀ hy₀ ε hε
  exact ⟨r, hr, hrε, W₀, hWo, hxW, p1inp_smChartAt_mono D In h322 N hT k' δ' inter_subset_left hc⟩

/-- **`P1InpSmLoc` is the fifth field of `P1SmFamily` for `p1inpObj`**: `P1SmFamily` for
`p1inpObj` holds exactly when `P1InpSmLoc` does. -/
theorem p1inp_smFamily_iff :
    P1SmFamily (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) (EV)
      (p1inpObj D In h322 N hT) ↔ P1InpSmLoc D In h322 N hT k' δ' :=
  ⟨fun h => h.2.2.2.2, p1inp_smFamily D In h322 N hT k' δ'⟩

end Loc

end GWMemoir
