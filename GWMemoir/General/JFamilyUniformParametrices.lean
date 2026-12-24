import GWMemoir.General.JFamilyUniformRadius
import GWMemoir.General.CoreJoinConclusion

/-!
# The uniform parametrices along a path of almost complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017),
Propositions 4.7, 4.23 and 4.25, pp. 104, 119–122, and Theorem 1.12 with the paragraph after Remark 1.13.

The bound `|a| < r₀` in the estimates of Chapter 4 depends on the almost complex structure only through the size `ε` of the
neighbourhoods in which the coefficients of the part of first order on the necks are given.  Along the path `J_t` of `CayleyPath`
there is one such size for all `t`, hence there is one `r₀`.

## Main results

* **`FillData.exists_neckParametrix_radius`**: the parametrices on the necks, with a number `s₀` which depends only on the bound of
  the sections and on `ε`;
* `GoodData.IsPathTight`: the sections in `U` are short for all `J_t`; **`GoodData.exists_isPathTight`**;
* **`GoodData.exists_filledEstimates_path`**: Propositions 4.23 and 4.25 for all `J_t` with one bound for `a`;
* **`GoodData.UniformizingDomain.exists_subset_estimates_path`**: one set of parameters with the estimates for all `J_t`.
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

open Neck (IsCutoff βa F3 glLength glTwist βa_zero βa_one)
open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ}

/-! ## 1. The parametrices on the necks -/

private lemma level_inv {E₁ E₂ : ScBanach} {S : ScOperator E₁ E₂} {S' : ScOperator E₂ E₁}
    (h : ∀ v, S' 0 (S 0 v) = v) (n : ℕ) (v : E₁ n) : S' n (S n v) = v :=
  E₁.toBase_injective n (by rw [S'.toBase_comm, S.toBase_comm, h])

private lemma op_ext {E₁ E₂ : ScBanach} {S T : ScOperator E₁ E₂} (h : ∀ m, S m = T m) : S = T := by
  obtain ⟨a, ha⟩ := S
  obtain ⟨b, hb⟩ := T
  obtain rfl : a = b := funext h
  rfl

namespace FillData

variable {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h : IsCentre A δ} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable (h L W) in
/-- **The parametrix on the necks.**  For a bound `c` and a size `ε > 0` there is a number `s₀`, such that for every almost complex
structure whose coefficients on the necks are given in the neighbourhoods of size `ε`, over every atlas `A'` whose necks are those of `A`
from `s₀` on, for all smooth `k₀` with `‖k₀‖ ≤ c` the operators `D₃ f̂(a, v, k₀)` have near `(a₀, v₀)` a parametrix on the necks, on
every level, if the glued necks of `a₀` are long compared with `s₀`. -/
theorem exists_neckParametrix_radius (hdis : A.DisjointNecks) (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s₀ : ℝ, 0 ≤ s₀ ∧
    ∀ (J : AlmostComplexStructure E Q) (D : FillData h J L W), D.IsTight →
      ∀ CC : ∀ n : X.nodes, ChartCoeff J L (A.neckQ (repOf n)) (D.K (repOf n)), (∀ n, ε ≤ (CC n).ε) →
    ∀ A' : HolAtlas (E := E) X u, A.IsShift A' s₀ → ∀ (h' : IsCentre A' δ) (k₀ : h.sections 0), k₀ ∈ D.G →
      k₀ ∈ h.sections.smooth → ‖k₀‖ ≤ c → ∀ b₀ : (X.nodes → ℂ) × W, D.frozen k₀ b₀ ∈ D.dom →
      ‖b₀.1‖ < glSmall (2 * s₀ + 16) →
      ∀ T : (X.nodes → ℂ) × W → ScOperator h'.sections (h'.forms (ComplexAlong.of J h'.smooth)),
        (∀ b, D.frozen k₀ b ∈ D.dom → ∀ (ζ' : h'.sections 0) (ζ : h.sections 0), h.sec ζ = h'.sec ζ' →
          h'.form (ComplexAlong.of J h'.smooth) (T b 0 ζ') = D.lin (D.frozen k₀ b) ζ) →
        ∀ (n : ℕ) (C : CutPair h'.sections (h'.forms (ComplexAlong.of J h'.smooth))), h'.IsCutPair C →
          Nonempty (NeckParametrix T b₀ n C) := by
  obtain ⟨s₁, hs₁, hsm⟩ := h.exists_neckShift c hε
  obtain ⟨A₁, hA₁⟩ := HolAtlas.exists_shifted h.smooth.continuous h.sep hdis hs₁
  have h₁ : IsCentre A₁ δ := hA₁.isCentre h
  refine ⟨s₁ + 6, by linarith, fun J D hD CC hεn A' hA' h' k₀ hkG hk hkc b₀ hb₀ hr₀ T hT n C hC => ?_⟩
  have hs : A₁.IsShift A' 6 := hA₁.of_comp (by norm_num) hA'
  have hρ : 0 < δ (n + 2) := h.pos.trans_le (h.mono.monotone (Nat.zero_le _))
  have hr := h.uniSmooth_neckPairRem hk (n + 2)
  have hpc : ∀ x, A.neckPairConst (h.sec k₀) (partner x) = A.neckPairConst (h.sec k₀) x := fun x =>
    neckPairConst_partner h.matching (h.isMatching_sec _) x
  have hz : ∀ x, (nodeCoeff CC hkG (nodeOf x)).z = A.neckPairConst (h.sec k₀) x := nodeCoeff_z CC hkG
  have hs1 : ∀ x (p : ℝ × ℝ), s₁ - 1 ≤ p.1 → ‖A.neckPairRem (h.sec k₀) x p‖ < (nodeCoeff CC hkG (nodeOf x)).ε :=
    fun x p hp => (hsm k₀ hkc x p hp).trans_le (hεn _)
  have hs2 : ∀ x (p : ℝ × ℝ), s₁ + 6 - 1 ≤ p.1 → ‖A.neckPairRem (h.sec k₀) x p‖ < (nodeCoeff CC hkG (nodeOf x)).ε :=
    fun x p hp => hs1 x p (by linarith)
  have hCn : ∀ n, (nodeCoeff CC hkG n).IsContractible := fun n =>
    (CC n).isContractible (A.neckQ_mem _) (hD.star _) (const_mem hkG _)
  let Y₁ := nodeMapsOf D.β D.isCutoff hρ (h.sec k₀) s₁ hr hpc hz hs1 fun b : (X.nodes → ℂ) × W => b.1
  let Γ : GaugeData X E ((X.nodes → ℂ) × W) := Y₁.gauge hCn
  let U : Set ((X.nodes → ℂ) × W) := {b | D.frozen k₀ b ∈ D.dom ∧ ‖b.1‖ < glSmall (2 * (s₁ + 6) + 16)}
  let Y := nodeMapsOf D.β D.isCutoff hρ (h.sec k₀) (s₁ + 6) hr hpc hz hs2 fun b : U => b.1.1
  have hU : U ∈ 𝓝 b₀ := Filter.inter_mem
    ((continuous_frozen k₀).continuousAt.preimage_mem_nhds (isOpen_dom.mem_nhds hb₀))
    ((continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hr₀)
  have hlen : ∀ b ∈ U, ∀ n, b.1 n ≠ 0 → 2 * (s₁ + 6) + 16 < glLength (b.1 n) := fun b hb n hn =>
    lt_glLength hn ((norm_le_pi_norm b.1 _).trans_lt hb.2)
  have hR : ∀ b ∈ U, ∀ n, Γ.gl b n → 26 ≤ Γ.R b n := fun b hb n hn => by
    have := hlen b hb n hn.1
    change 26 ≤ glLength (b.1 n) - 2 * s₁; linarith
  obtain ⟨M, hMb, hM⟩ := GaugeData.exists_op D.JJ h₁ Γ
  obtain ⟨V, hVb, hV⟩ := GaugeData.exists_op D.JJ h₁ Γ.symm
  have hVM := GaugeData.op_inverse (hD := hA₁.disjoint) hM hV
  have hMV := GaugeData.op_inverse (hD := hA₁.disjoint) (D := Γ.symm) hV hM
  obtain ⟨Φ, Φ', hΦ, hΦ', i1, i2⟩ := h₁.exists_formsIso h' (JJ := D.JJ)
  let M' : (X.nodes → ℂ) × W → ScOperator (h'.forms D.JJ) (h'.forms D.JJ) := fun b => Φ.comp ((M b).comp Φ')
  let V' : (X.nodes → ℂ) × W → ScOperator (h'.forms D.JJ) (h'.forms D.JJ) := fun b => Φ.comp ((V b).comp Φ')
  have eΦ : ∀ n v, h'.formL D.JJ n (Φ n v) = h₁.formL D.JJ n v := fun n v => by
    rw [IsCentre.formL_apply, IsCentre.formL_apply, Φ.toBase_comm, hΦ]
  have eΦ' : ∀ n v, h₁.formL D.JJ n (Φ' n v) = h'.formL D.JJ n v := fun n v => by
    rw [IsCentre.formL_apply, IsCentre.formL_apply, Φ'.toBase_comm, hΦ']
  have eM : ∀ b n v, h'.formL D.JJ n (M' b n v) = Γ.formAct D.JJ h₁ b (h'.formL D.JJ n v) := fun b n v => by
    change h'.formL D.JJ n (Φ n (M b n (Φ' n v))) = _
    rw [eΦ, hM, eΦ']
  have eV : ∀ b n v, h'.formL D.JJ n (V' b n v) = Γ.symm.formAct D.JJ h₁ b (h'.formL D.JJ n v) := fun b n v => by
    change h'.formL D.JJ n (Φ n (V b n (Φ' n v))) = _
    rw [eΦ, hV, eΦ']
  have hi1 : ∀ n v, Φ' n (Φ n v) = v := fun n v => level_inv i1 n v
  have hi2 : ∀ n v, Φ n (Φ' n v) = v := fun n v => level_inv i2 n v
  have hVM' : ∀ b n v, V' b n (M' b n v) = v := fun b n v => by
    change Φ n (V b n (Φ' n (Φ n (M b n (Φ' n v))))) = v
    rw [hi1, hVM, hi2]
  have hMV' : ∀ b n v, M' b n (V' b n v) = v := fun b n v => by
    change Φ n (M b n (Φ' n (Φ n (V b n (Φ' n v))))) = v
    rw [hi1, hMV, hi2]
  have bd : ∀ {N : (X.nodes → ℂ) × W → ScOperator (h₁.forms D.JJ) (h₁.forms D.JJ)}, (∀ n, ∃ C, ∀ b, ‖N b n‖ ≤ C) →
      ∀ n, BddNear (fun b => Φ.comp ((N b).comp Φ') n) b₀ := fun hN n => by
    obtain ⟨C, hC⟩ := hN n
    exact (BddNear.const (Φ n)).comp (BddNear.comp ⟨C, Eventually.of_forall hC⟩ (BddNear.const (Φ' n)))
  let S : (X.nodes → ℂ) × W → ScOperator h'.sections (h'.forms D.JJ) := fun b => (V' b).comp (T b)
  obtain ⟨-, Ψ', -, hΨ'⟩ := h.exists_sectionsIso h'
  have hS : ∀ b ∈ U, ∀ ζ' : h'.sections 0, h'.form D.JJ (S b 0 ζ') =
      Γ.symm.formAct D.JJ h₁ b (D.lin (D.frozen k₀ b) (Ψ' 0 ζ')) := fun b hb ζ' => by
    rw [← hT b hb.1 ζ' _ (hΨ' ζ')]
    exact eV b 0 (T b 0 ζ')
  have hrep : h'.IsNeckRep Y.family fun b : U => S b := by
    constructor
    · intro b ζ' x p hp
      rw [formFun_neckPt (hA := h'.sep) _ _ hp.le, hS b.1 b.2, hs.formVal _ _ _ hp.le,
        ← formFun_neckPt (hA := h₁.sep) _ _ (by simp only [shiftPt]; linarith),
        GaugeData.formFun_formAct (hD := hA₁.disjoint) b.1 _ x (by simp only [shiftPt]; linarith)]
      have e : ∀ x (q : ℝ × ℝ), 0 ≤ q.1 → (A₁.neckPatch h₁.sep x).formFun (D.lin (D.frozen k₀ b) (Ψ' 0 ζ')) (A₁.neckPt x q) =
          A.formVal (D.lin (D.frozen k₀ b) (Ψ' 0 ζ')) x (shiftPt s₁ q) := fun x q hq => by
        rw [formFun_neckPt (hA := h₁.sep) _ _ hq, hA₁.formVal _ _ _ hq]
      rw [e x _ (by simp only [shiftPt]; linarith), shiftPt_shiftPt,
        GaugeData.act_congr (g' := fun x q => A.formVal (D.lin (D.frozen k₀ b) (Ψ' 0 ζ')) x (shiftPt s₁ q))
          fun x q hq => e x q (by linarith)]
      have key := gauge_neck CC hkG (hρ := hρ) (hr := hr) (hp' := hpc) (hz := hz) (hs := hs1) (hs' := hs2) hCn
        (a := fun b : (X.nodes → ℂ) × W => b.1) (i := fun b : U => b.1) hs₁ (b := b)
        (fun n hn => by have := hlen b.1 b.2 n hn; linarith) b.2.1 rfl rfl (Ψ' 0 ζ') x (q := p) hp
      refine key.trans ?_
      congr 1
      funext x q
      rw [hA'.nv, hΨ']
    · intro b ζ' y hy h0
      have hy' := (hA'.offNecks y).1 hy
      have hf : IsForm D.JJ (Γ.symm.formAct D.JJ h₁ b.1 (D.lin (D.frozen k₀ b) (Ψ' 0 ζ'))) := by
        rw [← hS b.1 b.2]; exact h'.isForm_form _
      rw [hS b.1 b.2]
      refine Γ.symm.formAct_eq_zero hA₁.disjoint hs (fun n hn => hR b.1 b.2 n hn) hf hy ?_
      rw [linForm_core b.2.1 _ hy'.1 fun x hx q hq he => ?_]
      · exact crDer_zero (by simpa only [hΨ'] using h0)
      · have hl : 2 * (s₁ + 6) + 16 < lenAt b.1.1 x := hlen b.1 b.2 _ hx
        have : q.1 ≤ s₁ + 6 := by
          by_contra hq'
          exact hy'.2 x q (not_le.1 hq') he
        change q.1 < lenAt b.1.1 x / 2 - 1
        linarith
  have hTb := D.bddNear_of_frozen h' hk hb₀ hT
  obtain ⟨Ne⟩ := GWMemoir.General.exists_neckParametrix hA'.disjoint hU hrep hC n
    (h.mono (Nat.lt_succ_self (n + 1))) ((bd hVb n).comp (hTb n))
  have hcomm : ∀ b ∈ U, ∀ y, M' b n (C.σF n y) = C.σF n (M' b n y) := fun b hb y => by
    refine h'.formL_injective (JJ := D.JJ) n ?_
    have e : ∀ v : h'.forms D.JJ n, h'.formL D.JJ n (C.σF n v) = fun y => A'.neckSum (cutAt 4) y • h'.formL D.JJ n v y :=
      fun v => funext fun y => IsCentre.form_cutF hC v y
    rw [e, eM, eM, e]
    refine Γ.formAct_smul hA₁.disjoint hs (hR b hb) ?_ ?_
    · have := h'.isForm_form (JJ := D.JJ) ((h'.forms D.JJ).toBase n (M' b n (C.σF n y)))
      rw [← IsCentre.formL_apply, eM, e] at this
      exact this
    · have := h'.isForm_form (JJ := D.JJ) ((h'.forms D.JJ).toBase n (C.σF n (M' b n y)))
      rw [← IsCentre.formL_apply, e, eM] at this
      exact this
  obtain ⟨Ne'⟩ := neckParametrix_comp_iso (M := M') (W := V') (Eventually.of_forall fun b y => hVM' b n y)
    (Eventually.of_forall fun b y => hMV' b n y) (by filter_upwards [hU] with b hb using hcomm b hb)
    (bd hMb (n + 1)) (bd hVb n) (bd hVb (n + 1)) Ne
  have hTe : (fun b => (M' b).comp (S b)) = T := by
    funext b
    exact op_ext fun j => ContinuousLinearMap.ext fun x => hMV' b j (T b j x)
  rw [hTe] at Ne'
  exact ⟨Ne'⟩

variable (h L W) in
/-- **One bound for `a`**, for all almost complex structures with coefficients in neighbourhoods of size `ε`. -/
theorem exists_neckRadius (hdis : A.DisjointNecks) (b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ r₀ > 0,
    ∀ (J : AlmostComplexStructure E Q) (D : FillData h J L W), D.IsTight →
      (∀ n : X.nodes, ∃ C : ChartCoeff J L (A.neckQ (repOf n)) (D.K (repOf n)), ε ≤ C.ε) →
      ∀ k₀ ∈ h.sections.smooth, ‖k₀‖ ≤ b → ∀ b₀ : (X.nodes → ℂ) × W, D.frozen k₀ b₀ ∈ D.dom →
        ‖b₀.1‖ < r₀ → D.IsNeckParametrized k₀ b₀ := by
  obtain ⟨s₀, h0, h1⟩ := exists_neckParametrix_radius h L W hdis b hε
  refine ⟨glSmall (2 * s₀ + 16), glSmall_pos _, fun J D hD hC k₀ hk hb b₀ hd hr => ?_⟩
  choose CC hCC using hC
  obtain ⟨A', hs⟩ := A.exists_shifted h.smooth.continuous h.sep hdis h0
  exact ⟨s₀, A', hs.centre h, hs, hr, fun T hT n C hC => h1 J D hD CC hCC A' hs (hs.centre h) k₀ hd.2.2 hk hb b₀ hd hr T hT n C hC⟩

end FillData

/-! ## 2. Good data with sections which are short for all `J_t` -/

namespace GoodData

variable [T2Space Q] {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {J : AlmostComplexStructure E Q}
  {D : GoodData α}

/-- The ranges on the necks are the sets `pairBall E ε`. -/
theorem range_pairBall {ε ε' : ℝ} (h1 : ε < ε')
    (h2 : ∀ (q : Q) (w : E), metricNorm D.g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε' → IsTightVec J D.L D.g q w)
    (h3 : ∀ v ∈ D.U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ε) :
    D.A.NeckRange J D.L (fun _ => pairBall E ε) ∧
    (∀ q ∈ D.U, ∀ x, ∀ p : ℝ × ℝ, 0 ≤ p.1 → D.A.neckPair (D.centre.sec q) x p ∈ pairBall E ε) ∧
    (∀ _x : nodalPts α.dom, ∀ w ∈ pairBall E ε, ∀ t ∈ Icc (0 : ℝ) 1, (w.1, t • w.2) ∈ pairBall E ε) ∧
    (∀ x, pairBall E ε ⊆ leadDom J D.L (D.A.neckQ x)) ∧
    ∀ x, ∀ w ∈ pairBall E ε,
      ‖(crStr J D.L (D.A.neckQ x) w - readJ J (D.A.neckQ x) w.1).comp (readJ J (D.A.neckQ x) w.1)‖ < 1 := by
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
  refine ⟨hR, fun q hq x p hp => ?_, fun x w hw t ht => ⟨hw.1, ?_⟩, fun x w hw => ?_, fun x w hw => ?_⟩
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

variable (P : CayleyPath om)

variable (D) in
/-- **The sections in `U` are so short that the conditions `IsTightVec` hold for all `J_t`**: there are `0 < ε < ε'` such that these
conditions hold for the vectors of length `< ε'`, and `|η(z)| < ε` for `η ∈ U`, `z ∈ S`. -/
def IsPathTight : Prop :=
  ∃ ε ε', ε < ε' ∧ (∀ t, ∀ (q : Q) (w : E), metricNorm D.g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε' →
    IsTightVec (P.J t) D.L D.g q w) ∧ ∀ v ∈ D.U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ε

variable {P}

lemma IsPathTight.tight (h : D.IsPathTight P) (t : ℝ) : D.IsTightShort (P.J t) :=
  let ⟨ε, ε', h1, h2, h3⟩ := h
  ⟨ε, ε', h1, h2 t, h3⟩

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The parametrices on the necks do not depend on the choice of the ranges. -/
private lemma isNeckParametrized_congr (hS : D.IsTightShort J) (K : nodalPts α.dom → Set (E × E))
    (hr : D.A.NeckRange J D.L K)
    (hn : ∀ q ∈ D.U, ∀ x, ∀ p : ℝ × ℝ, 0 ≤ p.1 → D.A.neckPair (D.centre.sec q) x p ∈ K x) {k₀ : D.centre.sections 0}
    {b₀ : (α.dom.nodes → ℂ) × D.family.𝔡.E}
    (h : FillData.IsNeckParametrized { fillTight hβ hS with K := K, range := hr, neck := hn } k₀ b₀) :
    (fillTight hβ hS).IsNeckParametrized k₀ b₀ := h

/-- **Propositions 4.23 and 4.25 for all `J_t` near the points with small `a`**: for every bound `b` there is `r₀ > 0`, which does not
depend on `t`, such that the estimates for `J_t` hold near every point `(a, v, η)` with `|a| < r₀` and `‖η‖ < b`. -/
theorem exists_filledEstimates_path (hS : D.IsPathTight P) {o : NodeOrder α.dom} (b : ℝ) :
    ∃ r₀ > 0, ∀ t, ∀ e₀ ∈ D.fillOpen (P.J t) o hβ, e₀ ∈ D.fillDom → ‖(D.finPart 0 e₀).1‖ < r₀ → ‖D.secPart 0 e₀‖ < b →
      ∃ N : Set (D.ParSp 0), IsOpen N ∧ e₀ ∈ N ∧ N ⊆ D.fillOpen (P.J t) o hβ ∧
        ∃ hf : IsScSmooth N (fill (J := P.J t) hβ (hS.tight t).short), ∀ (e : D.ParSp 0) (he : e ∈ D.ParSp.smooth), e ∈ N →
          FilledEstimates N (fill (J := P.J t) hβ (hS.tight t).short) D.finSub D.etaSub he hf := by
  obtain ⟨ε, ε', h1, h2, h3⟩ := id hS
  have hK := fun t => range_pairBall (J := P.J t) h1 (h2 t) h3
  -- one size of the neighbourhoods
  have hC : ∀ x : nodalPts α.dom, ∃ ε₁ > 0, ∀ t, ∃ C : ChartCoeff (P.J t) D.L (D.A.neckQ x) (pairBall E ε), C.ε = ε₁ := fun x =>
    P.exists_chartCoeff_path D.L (D.A.neckQ_mem x) ((hK 0).1.compact x) (fun t => (hK t).2.2.2.1 x) fun t => (hK t).2.2.2.2 x
  choose e he hCe using hC
  obtain ⟨ε₁, hε₁, hle⟩ : ∃ ε₁ > 0, ∀ n : α.dom.nodes, ε₁ ≤ e (repOf n) := by
    rcases isEmpty_or_nonempty α.dom.nodes with hn | hn
    · exact ⟨1, one_pos, fun n => isEmptyElim n⟩
    · obtain ⟨n, hn⟩ := Finite.exists_min fun n : α.dom.nodes => e (repOf n)
      exact ⟨_, he _, hn⟩
  obtain ⟨r₀, hr₀, h4⟩ := FillData.exists_neckRadius D.centre D.L D.family.𝔡.E D.isGluingData.disjointNecks b hε₁
  refine ⟨r₀, hr₀, fun t e₀ he₀ hd ha hk => ?_⟩
  let F : FillData D.centre (P.J t) D.L D.family.𝔡.E :=
    { fillTight hβ (hS.tight t) with K := fun _ => pairBall E ε, range := (hK t).1, neck := (hK t).2.1 }
  have hF : F.IsTight := ⟨(hK t).2.2.1, (hK t).2.2.2.1, (hK t).2.2.2.2⟩
  have h5 : ∀ k₀ ∈ D.centre.sections.smooth, ‖k₀‖ ≤ b → ∀ b₀ : (α.dom.nodes → ℂ) × D.family.𝔡.E,
      (fillTight hβ (hS.tight t)).frozen k₀ b₀ ∈ (fillTight hβ (hS.tight t)).dom → ‖b₀.1‖ < r₀ →
        (fillTight hβ (hS.tight t)).IsNeckParametrized k₀ b₀ := fun k₀ hk hb b₀ hd hr =>
    isNeckParametrized_congr hβ (hS.tight t) (fun _ => pairBall E ε) (hK t).1 (hK t).2.1
      (h4 (P.J t) F hF (fun n => let ⟨C, hC⟩ := hCe (repOf n) t; ⟨C, hC ▸ hle n⟩) k₀ hk hb b₀ hd hr)
  let N₁ : Set (D.ParSp 0) := {p | ‖(D.finPart 0 p).1‖ < r₀ ∧ ‖D.secPart 0 p‖ < b}
  have hN₁ : IsOpen N₁ := (isOpen_lt (continuous_fst.comp (D.finPart 0).continuous).norm continuous_const).inter
    (isOpen_lt (D.secPart 0).continuous.norm continuous_const)
  obtain ⟨N, k1, k2, k3, hf, k4⟩ := filledEstimates_of_parametrices hβ (hS.tight t).short he₀ hd hN₁ ⟨ha, hk⟩
    fun O Λ r Φ₁ Φ₂ P₁ P₂ R H => hasParametrices hβ (hS.tight t) hd H (N := N₁ ∩ D.fillNear hβ (hS.tight t).short hd) inter_subset_right
      fun p hp hs => h5 _ (secPart_smooth hs) hp.1.2.le _ (frozen_mem_dom hβ (hS.tight t) hp.2.1) hp.1.1
  exact ⟨N, k1, k2, k3.trans inter_subset_right, hf, k4⟩

/-! ## 3. One set of parameters for all `J_t` -/

variable (P) in
/-- After `U` is replaced by a smaller neighbourhood the sections in `U` are short for all `J_t`. -/
theorem exists_isPathTight [CompactSpace Q] (D : GoodData α) : ∃ (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U')
    (hs : U' ⊆ D.U) (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U'),
      (D.restrict U' ho h0 hs hi).IsPathTight P ∧ (D.restrict U' ho h0 hs hi).IsWithinExpRadius := by
  obtain ⟨ρ, ε, hρ, h1⟩ := P.exists_tightRadius_path D.L D.g
  obtain ⟨U', ho, h0, hs, hi, h2⟩ := D.exists_restrict_lt ρ
  exact ⟨U', ho, h0, hs, hi, ⟨_, _, hρ, h1, h2⟩, ⟨ρ, h2⟩⟩

variable {o : NodeOrder α.dom} {hβ} {hT : SmallDiskStructure.TorusConstituents α.dom}

/-- **Smaller sets of parameters with the estimates for all `J_t`**: every parameter `q ∈ O` with `a = 0` which is fixed by the
automorphisms lies in a set `O' ⊆ O` of parameters, which does not depend on `t`, at whose smooth points the statements of
Propositions 4.7, 4.23 and 4.25 hold for all `J_t`. -/
theorem UniformizingDomain.exists_subset_estimates_path (V : D.UniformizingDomain o hβ hT) (hS : D.IsPathTight P)
    (hR : D.IsWithinExpRadius) {q : D.ParSp 0} (hqV : q ∈ V.W) (hq : (D.finPart 0 q).1 = 0)
    (hfix : ∀ g : StableMap.Iso α α, D.act g q = q) :
    ∃ V' : D.UniformizingDomain o hβ hT, V'.W ⊆ V.W ∧ q ∈ V'.W ∧ (∀ t, V'.CRSectionEstimates (hS.tight t).short) ∧
      ∀ t, ∀ e₀ ∈ D.fillOpen (P.J t) o hβ, e₀ ∈ V'.W →
        ∃ N : Set (D.ParSp 0), IsOpen N ∧ e₀ ∈ N ∧ N ⊆ D.fillOpen (P.J t) o hβ ∧
          ∃ hf : IsScSmooth N (fill (J := P.J t) hβ (hS.tight t).short), ∀ (e : D.ParSp 0) (he : e ∈ D.ParSp.smooth), e ∈ N →
            FilledEstimates N (fill (J := P.J t) hβ (hS.tight t).short) D.finSub D.etaSub he hf := by
  obtain ⟨r₀, hr₀, h1⟩ := exists_filledEstimates_path hβ hS (o := o) (‖D.secPart 0 q‖ + 1)
  let U₀ : Set (D.ParSp 0) := {p | ‖(D.finPart 0 p).1‖ < r₀ ∧ ‖D.secPart 0 p‖ < ‖D.secPart 0 q‖ + 1}
  have h₀ : IsOpen U₀ := (isOpen_lt (continuous_fst.comp (D.finPart 0).continuous).norm continuous_const).inter
    (isOpen_lt (D.secPart 0).continuous.norm continuous_const)
  have h0 : (0 : D.ParSp 0) ∈ U₀ := by
    refine ⟨?_, ?_⟩
    · rw [map_zero]; exact norm_zero.trans_lt hr₀
    · rw [map_zero, norm_zero]; positivity
  obtain ⟨V', h2, h3⟩ := V.exists_subset_of_fixed h₀ h0 hqV ⟨by rw [hq, norm_zero]; exact hr₀, lt_add_one _⟩ hfix
  refine ⟨V', h2.trans inter_subset_left, h3, fun t => V'.crSectionEstimates_of_nhds (hU := (hS.tight t).short) h₀
    (prop_4_7_fill (hS.tight t).short hT hR h₀) (fun e he hep heU => ?_) (h2.trans inter_subset_right), fun t e₀ heo hV => ?_⟩
  · have heo : e ∈ D.fillOpen (P.J t) o hβ := p1bg_mem_O_U (D.fillBase (P.J t) o hβ) hep
    obtain ⟨N, k1, k2, k3, hf, k4⟩ := h1 t e heo (fillOpen_subset o hβ heo) heU.1 heU.2
    exact ⟨N, k1, k2, k3, hf, k4 e he k2⟩
  · exact h1 t e₀ heo (fillOpen_subset o hβ heo) (h2 hV).2.1 (h2 hV).2.2

end GoodData

end GWMemoir.General
