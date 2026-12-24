import GWMemoir.General.ContractionFormParametrix
import GWMemoir.General.ContractionFormLevels
import GWMemoir.General.CoreParametrixAbstract

/-!
# The parametrix on the necks for the derivative of the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 and Proposition 4.23, pp. 113–121.

For a smooth section `k₀` let `T_{(a, v)} = D₃ f̂(a, v, k₀)`.  On the necks `T = M̂ ∘ T'`, where `M̂` is the transformation of the
forms by the matrices `Γ⁻¹ D₂exp` along `k₀`, and `T'` is the filled operator of a family of coefficients which decay.

* `FillData.exists_gauged`: the operators `M̂` and `M̂⁻¹` over the smaller discs, and `T' = M̂⁻¹ ∘ T`.
* `FillData.bddNear_of_frozen`: the operators `T_{(a, v)}` are bounded near `(a₀, v₀)` on every level.
* **`FillData.exists_neckParametrix_frozen`**: for a bound `c` there is a number `s₀`, such that over every atlas `A'` whose necks
  are those of `A` from `s₀` on, for all smooth `k₀` with `‖k₀‖ ≤ c` the family `T` has a parametrix on the necks, on every level,
  near every `(a₀, v₀)` with small `a₀`.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A A₁ A' : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

open HolAtlas

private lemma level_inv {E₁ E₂ : ScBanach} {S : ScOperator E₁ E₂} {S' : ScOperator E₂ E₁}
    (h : ∀ v, S' 0 (S 0 v) = v) (n : ℕ) (v : E₁ n) : S' n (S n v) = v :=
  E₁.toBase_injective n (by rw [S'.toBase_comm, S.toBase_comm, h])

private lemma op_ext {E₁ E₂ : ScBanach} {S T : ScOperator E₁ E₂} (h : ∀ m, S m = T m) : S = T := by
  obtain ⟨a, ha⟩ := S
  obtain ⟨b, hb⟩ := T
  obtain rfl : a = b := funext h
  rfl

/-! ## 1. The transformations over the smaller discs -/

namespace GaugeData

variable {P : Type*} {h : IsCentre A₁ δ} {JJ : ComplexAlong (E := E) u} (Γ : GaugeData X E P)

/-- The transformed form vanishes at the points of the necks of `A₁` which are off the necks of `A'`, where the form vanishes. -/
lemma formAct_eq_zero (hD : A₁.DisjointNecks) (hs : A₁.IsShift A' 6) {b : P} (hR : ∀ n, Γ.gl b n → 26 ≤ Γ.R b n)
    {ξ : Form E X} (h2 : IsForm JJ (Γ.formAct JJ h b ξ)) {y : X.S} (hy : A'.OffNecks y) (h0 : ξ y = 0) :
    Γ.formAct JJ h b ξ y = 0 := by
  rcases A₁.cases_neck y with ⟨x, rfl⟩ | ⟨x, q, hq, rfl⟩ | hy1
  · exact h2.node _ x.2
  · have h6 : q.1 ≤ 6 := by
      by_contra h
      exact ((hs.offNecks _).1 hy).2 x q (not_le.1 h) rfl
    have hz : (A₁.neckPatch h.sep x).formFun ξ (A₁.neckPt x q) = 0 := by
      rw [Patch.formFun, h0, zero_apply, map_zero]
    have hact : Γ.act b (fun x p => (A₁.neckPatch h.sep x).formFun ξ (A₁.neckPt x p)) x q = 0 := by
      by_cases hx : Γ.gl b (nodeOf x)
      · rw [act_glued hx, ba_one (by linarith [hR _ hx]), hz, sub_self, zero_smul, smul_zero, sub_zero, map_zero, smul_zero]
      · rw [act_free hx, hz, map_zero]
    have e : (A₁.neckPatch h.sep x).formFun (Γ.formAct JJ h b ξ) (A₁.neckPt x q) = 0 := by
      rw [formFun_formAct (hD := hD) b _ x hq, hz, hact, add_zero]
    have hn := neckPt_off (A := A₁) h.sep (x := x) hq.le
    refine eq_of_nval (JJ := JJ) (ζ := 0) (x := x) (A₁.neckPt_mem hq.le) (neckPt_ne (A := A₁) hq.le) (h2.anti _ hn)
      ((isForm_zero (JJ := JJ)).anti _ hn) ?_
    rw [nval_neckPt _ _ hq.le, nval_neckPt _ _ hq.le, ← formFun_neckPt (hA := h.sep) _ _ hq.le, e,
      ← formFun_neckPt (hA := h.sep) _ _ hq.le, Patch.formFun, Pi.zero_apply, zero_apply, map_zero]
  · rw [formAct_off b ξ hy1, h0]

/-- The transformations commute with `σ`, as forms. -/
lemma formAct_smul (hD : A₁.DisjointNecks) (hs : A₁.IsShift A' 6) {b : P} (hR : ∀ n, Γ.gl b n → 26 ≤ Γ.R b n)
    {ξ : Form E X} (h1 : IsForm JJ (Γ.formAct JJ h b fun y => A'.neckSum (cutAt 4) y • ξ y))
    (h2 : IsForm JJ fun y => A'.neckSum (cutAt 4) y • Γ.formAct JJ h b ξ y) :
    (Γ.formAct JJ h b fun y => A'.neckSum (cutAt 4) y • ξ y) = fun y => A'.neckSum (cutAt 4) y • Γ.formAct JJ h b ξ y := by
  refine form_ext (hA := h.sep) h1 h2 (fun x p hp => ?_) fun y hy => ?_
  · rw [formAct_cut (h := h) hs hD hR ξ x hp]
    conv_rhs => rw [Patch.formFun, neckSum_shift h.sep hD hs x hp, smul_apply, map_smul]
    rfl
  · rw [formAct_off b _ hy, formAct_off b _ hy]

end GaugeData

namespace FillData

variable {h : IsCentre A δ} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {D : FillData h J L W}

/-! ## 2. The bounds of the family -/

variable (D) in
/-- **The operators `D₃ f̂(a, v, k₀)` are bounded near `(a₀, v₀)`** on every level, for a smooth `k₀`. -/
theorem bddNear_of_frozen (h' : IsCentre A' δ) {k₀ : h.sections 0} (hk : k₀ ∈ h.sections.smooth)
    {b₀ : (X.nodes → ℂ) × W} (hb : D.frozen k₀ b₀ ∈ D.dom)
    {T : (X.nodes → ℂ) × W → ScOperator h'.sections (h'.forms (ComplexAlong.of J h'.smooth))}
    (hT : ∀ b, D.frozen k₀ b ∈ D.dom → ∀ (ζ' : h'.sections 0) (ζ : h.sections 0), h.sec ζ = h'.sec ζ' →
      h'.form (ComplexAlong.of J h'.smooth) (T b 0 ζ') = D.lin (D.frozen k₀ b) ζ) (n : ℕ) :
    BddNear (fun b => T b n) b₀ := by
  obtain ⟨Φ₁, Φ₂, -, H⟩ := D.exists_isJet
  obtain ⟨-, Ψ', -, hΨ'⟩ := h.exists_sectionsIso h'
  obtain ⟨Φ, -, hΦ, -, -, -⟩ := h.exists_formsIso h' (JJ := D.JJ)
  have ev : ∀ᶠ b in 𝓝 b₀, D.frozen k₀ b ∈ D.dom :=
    (continuous_frozen k₀).continuousAt.preimage_mem_nhds (isOpen_dom.mem_nhds hb)
  have lift : ∀ n, ∃ q : (X.nodes → ℂ) × W → D.par n, (∀ b, D.par.toBase n (q b) = D.frozen k₀ b) ∧ Continuous q := by
    intro n
    obtain ⟨w, hw⟩ := h.sections.mem_smooth_iff.1 hk n
    refine ⟨fun b => (b.1, b.2, w), fun b => ?_, continuous_fst.prodMk (continuous_snd.prodMk continuous_const)⟩
    change D.par.toBase n (((b.1, (b.2, w)) : D.par n)) = _
    rw [ScBanach.prod_toBase, ScBanach.prod_toBase, hw]
    exact Prod.ext (ScBanach.const_toBase _ n _) (Prod.ext (ScBanach.const_toBase _ n _) rfl)
  have hsm : ∀ b, D.frozen k₀ b ∈ D.par.smooth := fun b => (ScScale.mem_smooth_iff _).2 fun n => by
    obtain ⟨q, hq, -⟩ := lift n
    exact ⟨q b, hq b⟩
  obtain ⟨q, hq, hc⟩ := lift n
  have h1 := (BddNear.const (P := (X.nodes → ℂ) × W) (p₀ := b₀) (Φ n)).comp
    ((H.bddNear_linOp hq hc.continuousAt ev hsm).comp (BddNear.const (Ψ' n)))
  obtain ⟨C, hC⟩ := h1
  refine ⟨C, ?_⟩
  filter_upwards [hC, ev] with b hC hb
  refine le_of_eq_of_le (congrArg norm ?_) hC
  ext ζ'
  refine (h'.forms _).toBase_injective n (h'.form_injective ?_)
  change h'.form _ ((h'.forms _).toBase n (T b n ζ')) =
    h'.form _ ((h'.forms _).toBase n (Φ n (H.linOp (D.frozen k₀ b) n (Ψ' n ζ'))))
  rw [(T b).toBase_comm, Φ.toBase_comm, (H.linOp (D.frozen k₀ b)).toBase_comm, Ψ'.toBase_comm,
    hT b hb _ (Ψ' 0 (h'.sections.toBase n ζ')) (hΨ' _), hΦ, H.form_linOp hb (hsm b)]
  rfl

/-! ## 3. The parametrix -/

/-- **The parametrix on the necks.**  For a bound `c` there is a number `s₀`, such that over every atlas `A'` whose necks are those
of `A` from `s₀` on, for all smooth `k₀` with `‖k₀‖ ≤ c` the operators `D₃ f̂(a, v, k₀)` have near `(a₀, v₀)` a parametrix on the
necks, on every level, if the glued necks of `a₀` are long compared with `s₀`. -/
theorem exists_neckParametrix_frozen (hD : D.IsTight) (c : ℝ) : ∃ s₀ : ℝ, 0 ≤ s₀ ∧
    ∀ A' : HolAtlas (E := E) X u, A.IsShift A' s₀ → ∀ (h' : IsCentre A' δ) (k₀ : h.sections 0), k₀ ∈ D.G →
      k₀ ∈ h.sections.smooth → ‖k₀‖ ≤ c → ∀ b₀ : (X.nodes → ℂ) × W, D.frozen k₀ b₀ ∈ D.dom →
      ‖b₀.1‖ < glSmall (2 * s₀ + 16) →
      ∀ T : (X.nodes → ℂ) × W → ScOperator h'.sections (h'.forms (ComplexAlong.of J h'.smooth)),
        (∀ b, D.frozen k₀ b ∈ D.dom → ∀ (ζ' : h'.sections 0) (ζ : h.sections 0), h.sec ζ = h'.sec ζ' →
          h'.form (ComplexAlong.of J h'.smooth) (T b 0 ζ') = D.lin (D.frozen k₀ b) ζ) →
        ∀ (n : ℕ) (C : CutPair h'.sections (h'.forms (ComplexAlong.of J h'.smooth))), h'.IsCutPair C →
          Nonempty (NeckParametrix T b₀ n C) := by
  have hCC : ∀ n : X.nodes, Nonempty (ChartCoeff J L (A.neckQ (repOf n)) (D.K (repOf n))) := fun n =>
    exists_chartCoeff (A.neckQ_mem (repOf n)) (D.range.compact (repOf n)) (hD.lead _) (hD.close _)
  let CC := fun n => (hCC n).some
  obtain ⟨ε, hε, hεn⟩ : ∃ ε > 0, ∀ n, ε ≤ (CC n).ε := by
    rcases isEmpty_or_nonempty X.nodes with hn | hn
    · exact ⟨1, one_pos, fun n => isEmptyElim n⟩
    · obtain ⟨n, hn⟩ := Finite.exists_min fun n => (CC n).ε
      exact ⟨_, (CC n).ε_pos, hn⟩
  obtain ⟨s₁, hs₁, hsm⟩ := h.exists_neckShift c hε
  obtain ⟨A₁, hA₁⟩ := HolAtlas.exists_shifted h.smooth.continuous h.sep D.disjoint hs₁
  have h₁ : IsCentre A₁ δ := hA₁.isCentre h
  refine ⟨s₁ + 6, by linarith, fun A' hA' h' k₀ hkG hk hkc b₀ hb₀ hr₀ T hT n C hC => ?_⟩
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

end FillData

end GWMemoir.General
