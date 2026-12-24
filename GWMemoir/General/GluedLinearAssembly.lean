import GWMemoir.General.GluedLinearReadings

/-!
# The parametrix near the nodal points of a nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: for a family of operators
`T_b : H^{3+n,δ_n}_c(u^*TQ) → H^{2+n,δ_n}(Λ)`, `b ∈ B`, which on the necks are the filled operators of
a `NeckFamily`, the parametrix near the nodal points, with bounds independent of `b`, at all the nodal
points at once.

* `IsCentre.IsNeckRep Z T`: `T_b` is given on the necks by the filled operator `Z.op b`, and is local
  elsewhere.
* `IsCentre.exists_cutPair`: the cut-off functions `σ`, `τ` as sc-operators.
* **`IsNeckRep.exists_par`**: the parametrix `N_b`; **`IsNeckRep.exists_left`**,
  **`IsNeckRep.exists_right`**, **`IsNeckRep.exists_comm`**: the remainders and the commutator with
  `σ`, which raise the level, bounded independently of `b`.
* **`exists_neckParametrix`**: the corresponding `NeckParametrix` near a parameter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

/-! ## 1. Differentiability of the parametrix -/

section Diff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}
  {k : ℕ} {δ : ℝ}

lemma NeckData.differentiable_par {D : NeckData E ι} {ξ : ι → ℝ × ℝ → E} (h0 : 0 < δ) (h1 : δ < 2 * π)
    (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : Differentiable ℝ (D.par ξ i) := by
  have d1 : Differentiable ℝ (D.q ξ i) := (((D.uniSmooth_Φ).smooth i).differentiable (by simp)).clm_apply
    (NeckData.differentiable_two (D := D) h0 h1 hk (NeckData.uni_rhs h0.le hξ) i)
  have d2 : Differentiable ℝ (D.antSol ξ i).2 :=
    (dbarSol_spec D.J_sq h0 h1 hk (NeckData.antC_class (D := D) i h0.le hξ)).2.differentiable
  have d3 : Differentiable ℝ (D.P ξ i) :=
    (d2.comp (differentiable_id.sub_const _)).add_const _
  have d4 : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Differentiable ℝ fun x => φ (D.b i x) := fun hφ =>
    ((D.uniSmooth_phi hφ).smooth i).differentiable (by simp)
  exact ((((d4 Neck.contDiff_F3).smul (d1.sub_const _)).const_add _)).sub
    ((d4 Neck.contDiff_F4).smul d3)

lemma NeckFamily.differentiable_par {m : ℕ} {X : NodalSurface m} {B : Type*} (Z : NeckFamily X E B)
    {f : nodalPts X → ℝ × ℝ → E} (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hf : UniCyl k δ f)
    (b : B) (x : nodalPts X) : Differentiable ℝ (Z.par b f x) := by
  rw [NeckFamily.par]
  split_ifs with hx
  · exact NeckData.differentiable_par h0 h1 hk
      (hf.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2) _
  · exact LinCoeff.differentiable_par _ h0 h1 hk
      (hf.reindex fun j : Z.Free (fun _ : Unit => b) (nodeOf x) => j.1.2) _

end Diff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}
  {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {B : Type*}

/-! ## 2. The hypotheses on the operators -/

/-- **The operators near the nodal points**: on the necks `T_b` is the filled operator `Z.op b`, and
`T_b η` vanishes at the points off the necks near which `η` vanishes. -/
structure IsCentre.IsNeckRep (h : IsCentre A δ) (Z : NeckFamily X E B)
    (T : B → ScOperator h.sections (h.forms JJ)) : Prop where
  neck : ∀ b v x p, 0 < p.1 → (A.neckPatch h.sep x).formFun (h.form JJ (T b 0 v)) (A.neckPt x p) =
    Z.op b (A.nv (h.sec v)) x p
  off : ∀ b v y, A.OffNecks y → (∀ᶠ z in 𝓝 y, (h.sec v z : E) = 0) → h.form JJ (T b 0 v) y = 0

/-- **The cut-off functions**: `σ` changes for `4 ≤ s ≤ 5`, `τ` for `5 ≤ s ≤ 6`. -/
structure IsCentre.IsCutPair (h : IsCentre A δ) (C : CutPair h.sections (h.forms JJ)) : Prop where
  σE : ∀ v y, (h.sec (C.σE 0 v) y : E) = A.neckSum (cutAt 4) y • h.sec v y
  σF : ∀ v y, h.form JJ (C.σF 0 v) y = A.neckSum (cutAt 4) y • h.form JJ v y
  τE : ∀ v y, (h.sec (C.τE 0 v) y : E) = A.neckSum (cutAt 5) y • h.sec v y
  τF : ∀ v y, h.form JJ (C.τF 0 v) y = A.neckSum (cutAt 5) y • h.form JJ v y

lemma theta4 : NeckTheta (cutAt 4) := neckTheta_cutAt (by norm_num) (by norm_num)
lemma theta3 : NeckTheta (cutAt 3) := neckTheta_cutAt (by norm_num) (by norm_num)
lemma theta5 : NeckTheta (cutAt 5) := neckTheta_cutAt (by norm_num) (by norm_num)

lemma cut_mul {θ θ' : ℝ → ℝ} {a : ℝ} (h1 : ∀ s, a ≤ s → θ s = 1) (h0 : ∀ s, s ≤ a → θ' s = 0) (s : ℝ) :
    θ s * θ' s = θ' s := by
  rcases le_total s a with h | h
  · rw [h0 s h, mul_zero]
  · rw [h1 s h, one_mul]

lemma capCut_four {s : ℝ} (hs : 4 ≤ s) : capCut s = 1 := capCut_one (by linarith)

lemma cutAt_one' {a b s : ℝ} (hs : b ≤ s) (hb : a + 1 ≤ b) : cutAt a s = 1 := cutAt_one (hb.trans hs)

lemma neckSum_mul (hD : A.DisjointNecks) (y : X.S) :
    A.neckSum (cutAt 4) y * A.neckSum (cutAt 5) y = A.neckSum (cutAt 5) y := by
  rcases A.cases_neck y with ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩ | hy
  · rw [neckSum_node hD theta4, neckSum_node hD theta5, one_mul]
  · rw [neckSum_pt hD theta4 hp, neckSum_pt hD theta5 hp]
    exact cut_mul (a := 5) (fun s hs => cutAt_one' hs (by norm_num)) (fun s hs => cutAt_zero hs) _
  · rw [neckSum_off theta5 fun x => hy.not_mem_farDisc, mul_zero]

lemma neckSum_near (hD : A.DisjointNecks) {θ : ℝ → ℝ} (hθ : NeckTheta θ) :
    ∀ x ∈ nodalPts X, ∀ᶠ y in 𝓝 x, A.neckSum θ y = 1 := fun x hx => by
  have h1 := neckFn_node (A := A) (x := ⟨x, hx⟩) hθ
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ (A.neck ⟨x, hx⟩).source ∧ ‖A.neck ⟨x, hx⟩ y‖ < 1 := by
    refine Filter.Eventually.and ((A.neck ⟨x, hx⟩).open_source.mem_nhds (A.neck_mem ⟨x, hx⟩)) ?_
    refine ((A.neck ⟨x, hx⟩).continuousAt (A.neck_mem ⟨x, hx⟩)).norm.eventually_lt_const ?_
    change ‖A.neck ⟨x, hx⟩ (⟨x, hx⟩ : nodalPts X).1‖ < 1
    rw [A.neck_zero ⟨x, hx⟩]; simp
  filter_upwards [h1, h2] with y h1 h2
  rw [neckSum_eq hθ hD (mem_deep_zero.2 ⟨h2.1, h2.2.le⟩), h1]

/-- **The cut-off functions exist.** -/
theorem IsCentre.exists_cutPair (h : IsCentre A δ) (hD : A.DisjointNecks) :
    ∃ C : CutPair h.sections (h.forms JJ), h.IsCutPair C := by
  obtain ⟨sE, h1⟩ := h.exists_cutSections (contMDiff_neckSum theta4) (neckSum_near hD theta4)
  obtain ⟨sF, h2⟩ := h.exists_cutForms (JJ := JJ) (contMDiff_neckSum theta4) (neckSum_near hD theta4)
  obtain ⟨tE, h3⟩ := h.exists_cutSections (contMDiff_neckSum theta5) (neckSum_near hD theta5)
  obtain ⟨tF, h4⟩ := h.exists_cutForms (JJ := JJ) (contMDiff_neckSum theta5) (neckSum_near hD theta5)
  refine ⟨⟨sE, sF, tE, tF, fun n x => ?_, fun n x => ?_, fun n x => ?_⟩, h1, h2, h3, h4⟩
  · refine h.sections.toBase_injective n (h.sec_injective (funext fun y => ?_))
    rw [sE.toBase_comm, tE.toBase_comm, h1, h3, smul_smul, neckSum_mul hD]
  · refine h.sections.toBase_injective n (h.sec_injective (funext fun y => ?_))
    rw [tE.toBase_comm, sE.toBase_comm, tE.toBase_comm, h3, h1, h3, smul_smul, mul_comm, neckSum_mul hD]
  · refine (h.forms JJ).toBase_injective n (h.form_injective (funext fun y => ?_))
    rw [tF.toBase_comm, sF.toBase_comm, tF.toBase_comm, h4, h2, h4, smul_smul, mul_comm, neckSum_mul hD]

/-! ## 3. The parametrix -/

namespace IsCentre

variable {h : IsCentre A δ} (hD : A.DisjointNecks) {Z : NeckFamily X E B}
  {T : B → ScOperator h.sections (h.forms JJ)} (hT : h.IsNeckRep Z T) {C : CutPair h.sections (h.forms JJ)}
  (hC : h.IsCutPair C) {n : ℕ} {ι : Type*}

include h in
lemma pos' (n : ℕ) : 0 < δ n := h.pos.trans_le (h.mono.monotone (Nat.zero_le n))

lemma _root_.GWMemoir.General.UniHalf.castk {k k' : ℕ} {d : ℝ} {ι : Type*} {q : ι → ℝ × ℝ → E}
    (hq : UniHalf k d q) (e : k = k') : UniHalf k' d q := e ▸ hq

lemma _root_.GWMemoir.General.UniCyl.castk {k k' : ℕ} {d : ℝ} {ι : Type*} {q : ι → ℝ × ℝ → E}
    (hq : UniCyl k d q) (e : k = k') : UniCyl k' d q := e ▸ hq

/-- **The parametrix of a bounded family of forms.** -/
theorem exists_parSec {w : ι → h.forms JJ n} {K : ℝ} (hw : ∀ i, ‖w i‖ ≤ K) (b : ι → B) :
    ∃ (s : ι → h.sections n) (K' : ℝ), (∀ i, ‖s i‖ ≤ K') ∧
      ∀ i, h.secL n (s i) = A.parSec h.sep Z (b i) (h.formL JJ n (w i)) := by
  have hf := h.uniCyl_formReads hw
  obtain ⟨⟨K₁, h1⟩, h2⟩ := NeckFamily.par_bound (Z := Z) (b := b)
    (f := fun i => A.formReads h.sep (h.formL JJ n (w i))) (h.pos' n) (h.lt n) (by omega) hf
  exact h.exists_sumSec theta3 ((h2.castk (by omega : 2 + n + 1 = 3 + n)) _ uniSmooth_halfCut)
    (fun i x => NeckFamily.cst_partner (Z := Z) (b := b)
      (f := fun i => A.formReads h.sep (h.formL JJ n (w i))) (h.pos' n) (h.lt n) (by omega) hf i x)
    (fun i x => h1 (i, x))

lemma parSec_lin (b : B) (r : ℝ) (v w : h.forms JJ n) :
    A.parSec h.sep Z b (h.formL JJ n (r • v + w)) =
      r • A.parSec h.sep Z b (h.formL JJ n v) + A.parSec h.sep Z b (h.formL JJ n w) := by
  have hv := (h.uniCyl_formReads (w := fun _ : Unit => v) (fun _ => le_rfl)).reindex
    fun x : nodalPts X => ((), x)
  have hw := (h.uniCyl_formReads (w := fun _ : Unit => w) (fun _ => le_rfl)).reindex
    fun x : nodalPts X => ((), x)
  have e : A.formReads h.sep (h.formL JJ n (r • v + w)) = fun x p =>
      r • A.formReads h.sep (h.formL JJ n v) x p + A.formReads h.sep (h.formL JJ n w) x p := by
    rw [map_add, map_smul]; exact formReads_lin _ _ _
  rw [parSec, parSec, parSec, ← sumSec_lin, e]
  congr 1
  · exact funext fun x => NeckFamily.cst_lin (h.pos' n) (h.lt n) (by omega) hv hw r b x
  · funext x p
    rw [NeckFamily.cst_lin (h.pos' n) (h.lt n) (by omega) hv hw r b x,
      NeckFamily.par_lin (h.pos' n) (h.lt n) (by omega) hv hw r b x p]
    simp only [Pi.add_apply, Pi.smul_apply]
    module

variable (h Z) in
/-- **The parametrix on a level**, bounded independently of the parameter. -/
theorem exists_par (n : ℕ) : ∃ N : B → h.forms JJ n →L[ℝ] h.sections n, (∃ K, ∀ b, ‖N b‖ ≤ K) ∧
    ∀ b w, h.secL n (N b w) = A.parSec h.sep Z b (h.formL JJ n w) :=
  h.exists_secOp n (fun b r v w => parSec_lin b r v w)
    (exists_parSec (w := fun i : B × {v : h.forms JJ n // ‖v‖ ≤ 1} => i.2.1) (fun i => i.2.2) fun i => i.1)

/-! ## 4. The left remainder -/

lemma sec_cutE (hC : h.IsCutPair C) (v : h.sections n) (y : X.S) :
    (h.secL n (C.σE n v) y : E) = A.neckSum (cutAt 4) y • h.secL n v y := by
  rw [secL_apply, C.σE.toBase_comm, hC.σE]; rfl

lemma form_cutF (hC : h.IsCutPair C) (v : h.forms JJ n) (y : X.S) :
    h.formL JJ n (C.σF n v) y = A.neckSum (cutAt 4) y • h.formL JJ n v y := by
  rw [formL_apply, C.σF.toBase_comm, hC.σF]; rfl

include hD in
lemma nv_cutE (hC : h.IsCutPair C) (v : h.sections n) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.nv (h.secL n (C.σE n v)) x p = cutAt 4 p.1 • A.nv (h.secL n v) x p := by
  rw [nv, sec_cutE hC, neckSum_pt hD theta4 hp, map_smul]; rfl

include hD in
lemma formFun_cutF (hC : h.IsCutPair C) (v : h.forms JJ n) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    (A.neckPatch h.sep x).formFun (h.formL JJ n (C.σF n v)) (A.neckPt x p) =
      cutAt 4 p.1 • (A.neckPatch h.sep x).formFun (h.formL JJ n v) (A.neckPt x p) := by
  rw [Patch.formFun, form_cutF hC, neckSum_pt hD theta4 hp, smul_apply, map_smul]; rfl

include hD in
lemma nodeVal_cutE (hC : h.IsCutPair C) (v : h.sections n) (x : nodalPts X) :
    h.nodeVal n (C.σE n v) x = h.nodeVal n v x := by
  rw [nodeVal, secRead, sec_cutE hC, neckSum_node hD theta4, one_smul]; rfl

include hT in
lemma neck_level (b : B) (v : h.sections n) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    (A.neckPatch h.sep x).formFun (h.formL JJ n (T b n v)) (A.neckPt x p) =
      Z.op b (A.nv (h.secL n v)) x p := by
  rw [formL_apply, (T b).toBase_comm]; exact hT.neck b _ x p hp

include hT in
lemma off_level (b : B) (v : h.sections n) {y : X.S} (hy : A.OffNecks y)
    (hv : ∀ᶠ z in 𝓝 y, (h.secL n v z : E) = 0) : h.formL JJ n (T b n v) y = 0 := by
  rw [formL_apply, (T b).toBase_comm]; exact hT.off b _ y hy hv

include hD hT hC in
/-- The readings of `T_b (σ v)`: the filled operator on `σ v`, on the whole cylinder. -/
lemma formReads_cut (b : B) (v : h.sections n) :
    A.formReads h.sep (h.formL JJ n (T b n (C.σE n v))) =
      Z.op b fun x p => cutAt 4 p.1 • A.nv (h.secL n v) x p := by
  funext x p
  have h0 : p.1 < 4 → Z.op b (fun x p => cutAt 4 p.1 • A.nv (h.secL n v) x p) x p = 0 := fun hp => by
    refine Z.op_zero b ?_ (by linarith)
    filter_upwards [(continuous_fst.tendsto p).eventually (gt_mem_nhds hp)] with q hq
    rw [cutAt_zero (le_of_lt hq), zero_smul]
  rcases lt_or_ge 0 p.1 with hp | hp
  · have h1 : Z.op b (fun x p => cutAt 4 p.1 • A.nv (h.secL n v) x p) x p =
        Z.op b (A.nv (h.secL n (C.σE n v))) x p :=
      Z.op_congr b (fun x p hp => h.differentiableAt_nv _ x hp) (fun x p hp => (nv_cutE hD hC v x hp).symm)
        x hp
    rw [formReads_pos hp, neck_level hT b _ x hp, ← h1]
    rcases lt_or_ge p.1 3 with h3 | h3
    · rw [h0 (by linarith), smul_zero]
    · rw [capCut_one h3, one_smul]
  · rw [formReads_neg hp, h0 (by linarith)]

include hD hT hC in
/-- **The left remainder** `N_b T_b σ - σ` raises the level, uniformly in `b`. -/
theorem exists_left (hρ : δ (n + 1) < Z.ρ) {N : B → h.forms JJ n →L[ℝ] h.sections n}
    (hN : ∀ b w, h.secL n (N b w) = A.parSec h.sep Z b (h.formL JJ n w))
    {K : ℝ} {b : ι → B} (hK : ∀ i, ‖T (b i) n‖ ≤ K) {w : ι → h.sections n} {K' : ℝ}
    (hw : ∀ i, ‖w i‖ ≤ K') :
    ∃ (s : ι → h.sections (n + 1)) (K'' : ℝ), (∀ i, ‖s i‖ ≤ K'') ∧
      ∀ i, h.secL (n + 1) (s i) = h.secL n (N (b i) (T (b i) n (C.σE n (w i))) - C.σE n (w i)) := by
  let H : ι → nodalPts X → ℝ × ℝ → E := fun i x p => cutAt 4 p.1 • A.nv (h.secL n (w i)) x p
  let c₀ : ι → nodalPts X → E := fun i => h.nodeVal n (w i)
  have hv : ∀ i, ‖C.σE n (w i)‖ ≤ ‖C.σE n‖ * K' := fun i => ((C.σE n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _))
  have hξ : ∀ i, ‖T (b i) n (C.σE n (w i))‖ ≤ K * (‖C.σE n‖ * K') := fun i =>
    ((T (b i) n).le_opNorm _).trans (mul_le_mul (hK i) (hv i) (norm_nonneg _)
      ((norm_nonneg _).trans (hK i)))
  have e1 : ∀ i, A.formReads h.sep (h.formL JJ n (T (b i) n (C.σE n (w i)))) = Z.op (b i) (H i) :=
    fun i => formReads_cut hD hT hC (b i) (w i)
  obtain ⟨K₀, hK₀⟩ := h.exists_nodeVal_le hw
  have hh : UniCyl (2 + n + 1) (δ n) fun (q : ι × nodalPts X) p => H q.1 q.2 p - capCut p.1 • c₀ q.1 q.2 := by
    refine ((h.uniCyl_secReads hv).castk (by omega : 3 + n = 2 + n + 1)).congr fun q p => ?_
    rw [nodeVal_cutE hD hC]
    rcases lt_or_ge 0 p.1 with hp | hp
    · rw [nv_cutE hD hC _ _ hp, smul_sub, smul_smul,
        cut_mul (a := 4) (fun s hs => capCut_four hs) (fun s hs => cutAt_zero hs)]
    · have h1 : H q.1 q.2 p = 0 := by
        change cutAt 4 p.1 • _ = _; rw [cutAt_zero (by linarith), zero_smul]
      rw [h1, capCut_zero (by linarith), zero_smul, zero_smul, sub_zero]
  have hop : UniCyl (2 + n) (δ n) fun q : ι × nodalPts X => Z.op (b q.1) (H q.1) q.2 :=
    (h.uniCyl_formReads hξ).congr fun q p => congrFun (congrFun (e1 q.1) q.2) p
  obtain ⟨⟨K₁, h1⟩, h2⟩ := NeckFamily.left_bound (Z := Z) (b := b) (h := H) (c₀ := c₀) (by omega)
    (h.pos' n) (h.lt n) (h.pos' (n + 1)) (h.lt (n + 1)) hρ
    (fun i x p hp => by change cutAt 4 p.1 • _ = _; rw [cutAt_zero (by linarith), zero_smul])
    (fun i x => nodeVal_partner _ x) hh hK₀ hop
  have hs : ∀ i x, Z.cst (b i) (Z.op (b i) (H i)) (partner x) = Z.cst (b i) (Z.op (b i) (H i)) x :=
    fun i x => NeckFamily.cst_partner (Z := Z) (b := b) (f := fun i => Z.op (b i) (H i)) (h.pos' n)
      (h.lt n) (by omega) hop i x
  obtain ⟨s, K₂, h3, h4⟩ := h.exists_sumSec (n := n + 1) theta3
    (g := fun i x p => halfCut p.1 • (Z.par (b i) (Z.op (b i) (H i)) x p - H i x p -
      (Z.cst (b i) (Z.op (b i) (H i)) x - c₀ i x)))
    ((h2.castk (by omega : 2 + n + 2 = 3 + (n + 1))) _ uniSmooth_halfCut)
    (c := fun i x => Z.cst (b i) (Z.op (b i) (H i)) x - c₀ i x)
    (fun i x => by rw [hs]; exact congrArg _ (nodeVal_partner _ x)) (fun i x => h1 (i, x))
  refine ⟨s, K₂, h3, fun i => ?_⟩
  have gper : ∀ x s t, halfCut (s, t + 1).1 • (Z.par (b i) (Z.op (b i) (H i)) x (s, t + 1) -
      H i x (s, t + 1) - (Z.cst (b i) (Z.op (b i) (H i)) x - c₀ i x)) = halfCut (s, t).1 •
        (Z.par (b i) (Z.op (b i) (H i)) x (s, t) - H i x (s, t) -
          (Z.cst (b i) (Z.op (b i) (H i)) x - c₀ i x)) := fun x s t =>
    (h2 _ uniSmooth_halfCut).per (i, x) s t
  have gper' : ∀ x s t, halfCut (s, t + 1).1 • (Z.par (b i) (Z.op (b i) (H i)) x (s, t + 1) -
      Z.cst (b i) (Z.op (b i) (H i)) x) = halfCut (s, t).1 •
        (Z.par (b i) (Z.op (b i) (H i)) x (s, t) - Z.cst (b i) (Z.op (b i) (H i)) x) := fun x s t =>
    ((NeckFamily.par_bound (Z := Z) (b := b) (f := fun i => Z.op (b i) (H i)) (h.pos' n) (h.lt n)
      (by omega) hop).2 _ uniSmooth_halfCut).per (i, x) s t
  rw [h4, map_sub, hN, parSec, e1]
  refine section_ext (A := A) (fun x => ?_) (fun x p hp => ?_) fun y hy => ?_
  · have e8 : ∀ (c : nodalPts X → E) (g : nodalPts X → ℝ × ℝ → E),
        (A.sumSec h.sep (cutAt 3) c g x.1 : E) = rdInv (A.neckQ x) (u x.1) (c x) :=
      fun c g => sumSec_node theta3
    refine (e8 _ _).trans (Eq.trans ?_ (congrArg (fun v : E => v - (h.secL n (C.σE n (w i)) x.1 : E))
      (e8 _ _).symm))
    have e5 : (h.secL n (C.σE n (w i)) x.1 : E) = rdInv (A.neckQ x) (u x.1) (c₀ i x) := by
      have e9 : c₀ i x = h.nodeVal n (C.σE n (w i)) x := (nodeVal_cutE hD hC (w i) x).symm
      rw [e9]
      exact (rdInv_rd (A.neckQ_mem x) (A.neck_image x _ (A.neck_mem x)) _).symm
    rw [e5, map_sub]
  · have e6 : ∀ η η' : Section E X, A.nv (η - η') x p = A.nv η x p - A.nv η' x p := fun η η' =>
      map_sub (rd (A.neckQ x) (u (A.neckPt x p))) _ _
    rw [e6, nv_sumSec hD theta3 gper hp, nv_sumSec hD theta3 gper' hp, nv_cutE hD hC _ _ hp]
    have e7 : cutAt 3 p.1 * cutAt 4 p.1 = cutAt 4 p.1 :=
      cut_mul (a := 4) (fun s hs => cutAt_one' hs (by norm_num)) (fun s hs => cutAt_zero hs) _
    rcases le_total p.1 2 with hp2 | hp2
    · rw [cutAt_zero (a := 3) (by linarith), cutAt_zero (a := 4) (by linarith)]; simp
    · rw [halfCut_one hp2]
      have e10 : ∀ a b c d : E, cutAt 3 p.1 • (a - b + (1 : ℝ) • (c - cutAt 4 p.1 • d - (a - b))) =
          cutAt 3 p.1 • (a + (1 : ℝ) • (c - a)) - cutAt 4 p.1 • d := fun a b c d => by
        have : cutAt 4 p.1 • d = (cutAt 3 p.1 * cutAt 4 p.1) • d := by rw [e7]
        refine Eq.trans ?_ (congrArg (fun v => cutAt 3 p.1 • (a + (1 : ℝ) • (c - a)) - v) this.symm)
        module
      exact e10 _ _ _ _
  · refine (sumSec_off theta3 hy).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· - ·) (sumSec_off theta3 hy).symm (sec_cutE hC (w i) y).symm)
    rw [neckSum_off theta4 fun x => hy.not_mem_farDisc, zero_smul, sub_zero]

/-! ## 5. The right remainder and the commutator -/

/-- The readings of `σ ξ` are not changed by the cut-off at `s = 2`. -/
lemma formReads_cutF (hD : A.DisjointNecks) (hC : h.IsCutPair C) (v : h.forms JJ n) (x : nodalPts X)
    {p : ℝ × ℝ} (hp : 0 < p.1) : A.formReads h.sep (h.formL JJ n (C.σF n v)) x p =
      cutAt 4 p.1 • (A.neckPatch h.sep x).formFun (h.formL JJ n v) (A.neckPt x p) := by
  rw [formReads_pos hp, formFun_cutF hD hC _ _ hp, smul_smul,
    cut_mul (a := 4) (fun s hs => capCut_four hs) (fun s hs => cutAt_zero hs)]

/-- Bounded constants, cut off by a function with compact support. -/
lemma uniCyl_near {k : ℕ} {d : ℝ} (hd : 0 ≤ d) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h0 : ∀ s, s < 3 ∨ 5 ≤ s → χ s = 0) {c : ι → E} {K : ℝ} (hc : ∀ i, ‖c i‖ ≤ K) :
    UniCyl k d fun i (x : ℝ × ℝ) => χ x.1 • c i :=
  ((uniHalf_near hχ (fun s hs => h0 s (Or.inr hs)) hc hd).cut hd neckTheta_capCut).congr fun i x => by
    rw [smul_smul]
    rcases lt_or_ge x.1 3 with hx | hx
    · rw [h0 _ (Or.inl hx), mul_zero]
    · rw [capCut_one hx, one_mul]

lemma contDiff_half_deriv (a : ℝ) : ContDiff ℝ ∞ fun s => (1 / 2 : ℝ) * deriv (cutAt a) s :=
  contDiff_const.mul (contDiff_deriv_cutAt a)

lemma half_deriv_zero {a s : ℝ} (hs : s < a ∨ a + 1 < s) : (1 / 2 : ℝ) * deriv (cutAt a) s = 0 := by
  rw [deriv_cutAt_zero hs, mul_zero]

/-- The derivative vanishes at the ends of the interval, too. -/
lemma half_deriv_zero' {a s : ℝ} (hs : s < a ∨ a + 1 ≤ s) : (1 / 2 : ℝ) * deriv (cutAt a) s = 0 := by
  rcases hs with hs | hs
  · exact half_deriv_zero (Or.inl hs)
  rcases eq_or_lt_of_le hs with h1 | h1
  · have h2 : IsLocalMax (cutAt a) s := Eventually.of_forall fun r => by
      rw [cutAt_one hs]; exact Real.smoothTransition.le_one _
    rw [h2.deriv_eq_zero, mul_zero]
  · exact half_deriv_zero (Or.inr h1)

lemma formFun_sub (a : Patch E u) (ξ ξ' : Form E X) (y : X.S) :
    a.formFun (ξ - ξ') y = a.formFun ξ y - a.formFun ξ' y := by
  simp only [Patch.formFun, Pi.sub_apply, sub_apply, map_sub]

include h in
/-- The readings of the right remainder. -/
lemma uniCyl_right (hρ : δ (n + 1) < Z.ρ) {f : ι → nodalPts X → ℝ × ℝ → E}
    (hf : UniCyl (2 + n) (δ n) fun q : ι × nodalPts X => f q.1 q.2) (b : ι → B) :
    UniCyl (2 + (n + 1)) (δ (n + 1)) fun (q : ι × nodalPts X) p =>
      cutAt 3 p.1 • (Z.op (b q.1) (Z.par (b q.1) (f q.1)) q.2 p - f q.1 q.2 p) +
        (1 / 2 * deriv (cutAt 3) p.1) • Z.par (b q.1) (f q.1) q.2 p := by
  obtain ⟨⟨K₁, h1⟩, h2⟩ := NeckFamily.par_bound (Z := Z) (b := b) (f := f) (h.pos' n) (h.lt n)
    (by omega) hf
  have h3 := NeckFamily.right_bound (Z := Z) (b := b) (f := f) (h.pos' n) (h.lt n) (by omega) hf
    (h.nonneg (n + 1)) (by linarith [h.pos' n])
  have hd := h.nonneg (n + 1)
  have g1 := (h3.castk (by omega : 2 + n + 1 = 2 + (n + 1))).cut hd theta3
  have g2 := (h2.castk (by omega : 2 + n + 1 = 2 + (n + 1))).raise (h.nonneg n) hd (contDiff_half_deriv 3)
    fun s hs => half_deriv_zero (hs.imp (fun h => by linarith) fun h => by linarith)
  have g3 := uniCyl_near (k := 2 + (n + 1)) hd (contDiff_half_deriv 3)
    (fun s hs => half_deriv_zero' (hs.imp id fun h => by linarith)) h1
  refine ((g1.add g2).add g3).congr fun q p => ?_
  module

include hD hC in
/-- The readings of the parametrix of `σ ξ`. -/
lemma nv_parSec (b : B) (v : h.forms JJ n) {s : h.sections n}
    (hs : h.secL n s = A.parSec h.sep Z b (h.formL JJ n v)) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.nv (h.secL n s) x p = cutAt 3 p.1 • Z.par b (A.formReads h.sep (h.formL JJ n v)) x p := by
  have hv := (h.uniCyl_formReads (w := fun _ : Unit => v) (fun _ => le_rfl))
  have h2 := (NeckFamily.par_bound (Z := Z) (b := fun _ : Unit => b)
    (f := fun _ => A.formReads h.sep (h.formL JJ n v)) (h.pos' n) (h.lt n) (by omega) hv).2
  rw [hs, parSec, nv_sumSec hD theta3 (fun x s t => (h2 _ uniSmooth_halfCut).per ((), x) s t) hp]
  rcases le_total p.1 2 with hp2 | hp2
  · rw [cutAt_zero (a := 3) (by linarith), zero_smul, zero_smul]
  · rw [halfCut_one hp2, one_smul, add_sub_cancel]

include hD hT hC in
/-- The readings of `T_b N_b σ ξ - σ ξ`. -/
lemma formFun_right (b : B) (v : h.forms JJ n) {s : h.sections n}
    (hs : h.secL n s = A.parSec h.sep Z b (h.formL JJ n (C.σF n v))) (x : nodalPts X) {p : ℝ × ℝ}
    (hp : 0 < p.1) :
    (A.neckPatch h.sep x).formFun (h.formL JJ n (T b n s)) (A.neckPt x p) -
        (A.neckPatch h.sep x).formFun (h.formL JJ n (C.σF n v)) (A.neckPt x p) =
      capCut p.1 • (cutAt 3 p.1 • (Z.op b (Z.par b (A.formReads h.sep (h.formL JJ n (C.σF n v)))) x p -
          A.formReads h.sep (h.formL JJ n (C.σF n v)) x p) +
        (1 / 2 * deriv (cutAt 3) p.1) • Z.par b (A.formReads h.sep (h.formL JJ n (C.σF n v))) x p) := by
  have hf := (h.uniCyl_formReads (w := fun _ : Unit => C.σF n v) (fun _ => le_rfl)).reindex
    fun x : nodalPts X => ((), x)
  have e4 := formReads_cutF hD hC v x hp
  have e5 := formFun_cutF hD hC v x hp
  set f := A.formReads h.sep (h.formL JJ n (C.σF n v)) with hfd
  have e1 : ∀ x p, 0 < p.1 → A.nv (h.secL n s) x p = cutAt 3 p.1 • Z.par b f x p :=
    fun x p hp => nv_parSec hD hC b _ hs x hp
  have e3 : cutAt 3 p.1 • f x p = f x p := by
    rw [e4, smul_smul,
      cut_mul (a := 4) (fun s hs => cutAt_one' hs (by norm_num)) (fun s hs => cutAt_zero hs)]
  have e6 := Z.op_mul (contDiff_cutAt 3) (fun s hs => cutAt_one' hs (by norm_num)) b
    (h := Z.par b f) (fun x p _ => Z.differentiable_par (h.pos' n) (h.lt n) (by omega) hf b x p) e1 x hp
  rw [neck_level hT _ _ x hp, e5, ← e4, e6, smul_sub, e3]
  rcases lt_or_ge p.1 3 with h6 | h6
  · have e7 : f x p = 0 := by rw [← e3, cutAt_zero (a := 3) h6.le, zero_smul]
    rw [half_deriv_zero (Or.inl h6), cutAt_zero (a := 3) h6.le, e7]; simp
  · rw [capCut_one h6, one_smul]; abel

include hD hT hC in
/-- `T_b N_b σ ξ - σ ξ` has the readings of `uniCyl_right`. -/
lemma form_right (b : B) (v : h.forms JJ n) {s : h.sections n}
    (hs : h.secL n s = A.parSec h.sep Z b (h.formL JJ n (C.σF n v))) {s' : h.forms JJ (n + 1)}
    {G : nodalPts X → ℝ × ℝ → E} (hG : ∀ x s t, G x (s, t + 1) = G x (s, t))
    (hGe : ∀ x p, G x p = cutAt 3 p.1 • (Z.op b (Z.par b (A.formReads h.sep
      (h.formL JJ n (C.σF n v)))) x p - A.formReads h.sep (h.formL JJ n (C.σF n v)) x p) +
        (1 / 2 * deriv (cutAt 3) p.1) • Z.par b (A.formReads h.sep (h.formL JJ n (C.σF n v))) x p)
    (hs' : h.formL JJ (n + 1) s' = A.sumForm JJ h.sep capCut G) :
    h.formL JJ (n + 1) s' = h.formL JJ n (T b n s - C.σF n v) := by
  rw [hs']
  refine form_ext (hA := h.sep) (hs' ▸ h.isForm_form _) (h.isForm_form _) (fun x p hp => ?_)
    fun y hy => ?_
  · refine (formFun_sumForm hD neckTheta_capCut hG hp).trans ?_
    rw [hGe]
    refine (formFun_right hD hT hC b v hs x hp).symm.trans ?_
    rw [← formFun_sub, ← map_sub]
  · rw [sumForm_off neckTheta_capCut hy, map_sub]
    refine (Eq.symm (sub_eq_zero.2 ?_))
    rw [form_cutF hC, neckSum_off theta4 fun x => hy.not_mem_farDisc, zero_smul]
    refine off_level hT _ _ hy ?_
    filter_upwards [hy.eventually theta3] with z hz
    rw [hs]; exact sumSec_zero hz

include hD hT hC in
/-- **The right remainder** `T_b N_b σ - σ` raises the level, uniformly in `b`. -/
theorem exists_right (hρ : δ (n + 1) < Z.ρ) {N : B → h.forms JJ n →L[ℝ] h.sections n}
    (hN : ∀ b w, h.secL n (N b w) = A.parSec h.sep Z b (h.formL JJ n w))
    {w : ι → h.forms JJ n} {K' : ℝ} (hw : ∀ i, ‖w i‖ ≤ K') (b : ι → B) :
    ∃ (s : ι → h.forms JJ (n + 1)) (K'' : ℝ), (∀ i, ‖s i‖ ≤ K'') ∧
      ∀ i, h.formL JJ (n + 1) (s i) =
        h.formL JJ n (T (b i) n (N (b i) (C.σF n (w i))) - C.σF n (w i)) := by
  have hv : ∀ i, ‖C.σF n (w i)‖ ≤ ‖C.σF n‖ * K' := fun i => ((C.σF n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _))
  obtain ⟨f, hf⟩ : ∃ f : ι → nodalPts X → ℝ × ℝ → E,
      ∀ i, f i = A.formReads h.sep (h.formL JJ n (C.σF n (w i))) := ⟨_, fun _ => rfl⟩
  have hf1 : UniCyl (2 + n) (δ n) fun q : ι × nodalPts X => f q.1 q.2 := by
    have e : (fun q : ι × nodalPts X => f q.1 q.2) = fun q => A.formReads h.sep
        (h.formL JJ n ((fun i => C.σF n (w i)) q.1)) q.2 := funext fun q => by rw [hf]
    rw [e]; exact h.uniCyl_formReads (w := fun i => C.σF n (w i)) hv
  obtain ⟨g, hg⟩ : ∃ g : ι → nodalPts X → ℝ × ℝ → E, ∀ i x p, g i x p =
      cutAt 3 p.1 • (Z.op (b i) (Z.par (b i) (f i)) x p - f i x p) +
        (1 / 2 * deriv (cutAt 3) p.1) • Z.par (b i) (f i) x p := ⟨_, fun _ _ _ => rfl⟩
  have hg1 : UniCyl (2 + (n + 1)) (δ (n + 1)) fun q : ι × nodalPts X => g q.1 q.2 :=
    (uniCyl_right (h := h) hρ hf1 b).congr fun q p => (hg _ _ _).symm
  obtain ⟨s, K₂, h4, h5⟩ := h.exists_sumForm (JJ := JJ) (n := n + 1) hg1
  refine ⟨s, K₂, h4, fun i => ?_⟩
  refine form_right hD hT hC (b i) (w i) (hN _ _) (fun x => hg1.per (i, x)) (fun x p => ?_) (h5 i)
  rw [hg, hf]

include hD hT hC in
/-- **The commutator** `T_b σ - σ T_b` raises the level, uniformly in `b`. -/
theorem exists_comm {w : ι → h.sections n} {K' : ℝ} (hw : ∀ i, ‖w i‖ ≤ K') (b : ι → B) :
    ∃ (s : ι → h.forms JJ (n + 1)) (K'' : ℝ), (∀ i, ‖s i‖ ≤ K'') ∧
      ∀ i, h.formL JJ (n + 1) (s i) =
        h.formL JJ n (T (b i) n (C.σE n (w i)) - C.σF n (T (b i) n (w i))) := by
  have hd := h.nonneg (n + 1)
  obtain ⟨K₀, hK₀⟩ := h.exists_nodeVal_le hw
  have g2 := (((h.uniCyl_secReads hw).castk (by omega : 3 + n = 2 + (n + 1))).toHalf (h.nonneg n)).raise
    (h.nonneg n) hd (contDiff_half_deriv 4)
    fun s hs => half_deriv_zero (hs.imp (fun h => by linarith) fun h => by linarith)
  have g3 := uniCyl_near (k := 2 + (n + 1)) hd (contDiff_half_deriv 4)
    (fun s hs => half_deriv_zero' (hs.imp (fun h => by linarith) fun h => by linarith))
    fun q : ι × nodalPts X => hK₀ q.1 q.2
  let g : ι → nodalPts X → ℝ × ℝ → E := fun i x p =>
    (1 / 2 * deriv (cutAt 4) p.1) • A.nv (h.secL n (w i)) x p
  have hg : UniCyl (2 + (n + 1)) (δ (n + 1)) fun q : ι × nodalPts X => g q.1 q.2 :=
    (g2.add g3).congr fun q p => by
      change _ = (1 / 2 * deriv (cutAt 4) p.1) • _
      rcases lt_or_ge p.1 4 with h6 | h6
      · rw [half_deriv_zero (Or.inl h6)]; simp
      · rw [capCut_one (by linarith)]; module
  obtain ⟨s, K₂, h4, h5⟩ := h.exists_sumForm (JJ := JJ) (n := n + 1) hg
  refine ⟨s, K₂, h4, fun i => ?_⟩
  refine form_ext (hA := h.sep) (h.isForm_form _) (h.isForm_form _) (fun x p hp => ?_) fun y hy => ?_
  · have e2 : ∀ ξ ξ' : Form E X, (A.neckPatch h.sep x).formFun (ξ - ξ') (A.neckPt x p) =
        (A.neckPatch h.sep x).formFun ξ (A.neckPt x p) -
          (A.neckPatch h.sep x).formFun ξ' (A.neckPt x p) := fun ξ ξ' => by
      simp only [Patch.formFun, Pi.sub_apply, sub_apply, map_sub]
    rw [h5, formFun_sumForm hD neckTheta_capCut (fun x => hg.per (i, x)) hp, map_sub, e2,
      neck_level hT _ _ x hp, formFun_cutF hD hC _ _ hp, neck_level hT _ _ x hp,
      Z.op_mul (contDiff_cutAt 4) (fun s hs => cutAt_one' hs (by norm_num)) (b i)
        (h := A.nv (h.secL n (w i))) (fun x p hp => h.differentiableAt_nv _ x hp)
        (fun x p hp => nv_cutE hD hC _ x hp) x hp, add_sub_cancel_left]
    change capCut p.1 • (1 / 2 * deriv (cutAt 4) p.1) • _ = _
    rcases lt_or_ge p.1 4 with h6 | h6
    · rw [half_deriv_zero (Or.inl h6)]; simp
    · rw [capCut_one (by linarith), one_smul]
  · rw [h5, sumForm_off neckTheta_capCut hy, map_sub]
    refine (Eq.symm (sub_eq_zero.2 ?_))
    rw [form_cutF hC, neckSum_off theta4 fun x => hy.not_mem_farDisc, zero_smul]
    refine off_level hT _ _ hy ?_
    filter_upwards [hy.eventually theta4] with z hz
    rw [sec_cutE hC, neckSum, Finset.sum_eq_zero fun x _ => hz x, zero_smul]

end IsCentre

/-! ## 6. The parametrix near a parameter -/

section Near

variable {P : Type*} [TopologicalSpace P] {p₀ : P}

open Classical in
/-- A family defined near `p₀`, extended by `0`. -/
private def extend {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set P} (G : U → V →L[ℝ] W) (p : P) : V →L[ℝ] W :=
  if h : p ∈ U then G ⟨p, h⟩ else 0

private lemma extend_mem {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set P} {G : U → V →L[ℝ] W} {p : P} (h : p ∈ U) :
    extend G p = G ⟨p, h⟩ := dif_pos h

private lemma extend_bdd {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set P} (hU : U ∈ 𝓝 p₀) {G : U → V →L[ℝ] W} (h : ∃ K, ∀ b, ‖G b‖ ≤ K) :
    BddNear (extend G) p₀ := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, by filter_upwards [hU] with p hp; rw [extend_mem hp]; exact hK _⟩

variable {h : IsCentre A δ} (hD : A.DisjointNecks) {U : Set P}
  (hU : U ∈ 𝓝 p₀) {Z : NeckFamily X E U} {T : P → ScOperator h.sections (h.forms JJ)}
  (hT : h.IsNeckRep Z fun b : U => T b) {C : CutPair h.sections (h.forms JJ)} (hC : h.IsCutPair C)

include hD hU hT hC in
/-- **The parametrix near all the nodal points**, with bounds independent of the parameter, on the level
`n`, if `δ_{n+1}` is smaller than the rate of the coefficients. -/
theorem exists_neckParametrix (n : ℕ) (hρ : δ (n + 1) < Z.ρ) (hb : BddNear (fun p => T p n) p₀) :
    Nonempty (NeckParametrix T p₀ n C) := by
  obtain ⟨K, hK⟩ := hb
  let V : Set P := {p | p ∈ U ∧ ‖T p n‖ ≤ K}
  have hV : V ∈ 𝓝 p₀ := by filter_upwards [hU, hK] with p h1 h2 using ⟨h1, h2⟩
  let j : V → U := fun p => ⟨p.1, p.2.1⟩
  obtain ⟨N, hN, hN1⟩ := IsCentre.exists_par (JJ := JJ) h Z n
  obtain ⟨N', hN', hN1'⟩ := IsCentre.exists_par (JJ := JJ) h Z (n + 1)
  obtain ⟨KL, hKL, hKL1⟩ := h.exists_secOp (n + 1) (P := V)
    (Φ := fun p v => h.secL n (N (j p) (T p n (C.σE n v)) - C.σE n v))
    (fun p r v w => by rw [← map_smul, ← map_add]; congr 1; simp only [map_add, map_smul]; module)
    (IsCentre.exists_left hD hT hC hρ hN1 (ι := V × {v : h.sections n // ‖v‖ ≤ 1})
      (b := fun i => j i.1) (K := K) (fun i => i.1.2.2) (w := fun i => i.2.1) fun i => i.2.2)
  obtain ⟨KR, hKR, hKR1⟩ := h.exists_formOp (JJ := JJ) (n + 1) (P := V)
    (Φ := fun p v => h.formL JJ n (T p n (N (j p) (C.σF n v)) - C.σF n v))
    (fun p r v w => by rw [← map_smul, ← map_add]; congr 1; simp only [map_add, map_smul]; module)
    (IsCentre.exists_right hD hT hC hρ hN1 (ι := V × {v : h.forms JJ n // ‖v‖ ≤ 1})
      (w := fun i => i.2.1) (fun i => i.2.2) fun i => j i.1)
  obtain ⟨Cσ, hCσ, hCσ1⟩ := h.exists_formOp (JJ := JJ) (n + 1) (P := V)
    (Φ := fun p v => h.formL JJ n (T p n (C.σE n v) - C.σF n (T p n v)))
    (fun p r v w => by rw [← map_smul, ← map_add]; congr 1; simp only [map_add, map_smul]; module)
    (IsCentre.exists_comm hD hT hC (ι := V × {v : h.sections n // ‖v‖ ≤ 1})
      (w := fun i => i.2.1) (fun i => i.2.2) fun i => j i.1)
  obtain ⟨K₁, hK₁⟩ := hN
  obtain ⟨K₂, hK₂⟩ := hN'
  have e1 : ∀ {a : h.sections (n + 1)} {b : h.sections n}, h.secL (n + 1) a = h.secL n b →
      h.sections.incl n a = b := fun hab => h.secL_injective n hab
  have e2 : ∀ {a : h.forms JJ (n + 1)} {b : h.forms JJ n}, h.formL JJ (n + 1) a = h.formL JJ n b →
      (h.forms JJ).incl n a = b := fun hab => h.formL_injective n hab
  refine ⟨⟨extend fun p : V => N (j p), extend fun p : V => N' (j p), extend KL, extend KR, extend Cσ,
    extend_bdd hV ⟨K₁, fun b => hK₁ _⟩, extend_bdd hV ⟨K₂, fun b => hK₂ _⟩, extend_bdd hV hKL,
    extend_bdd hV hKR, extend_bdd hV hCσ, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [hV] with p hp y
    rw [extend_mem hp, extend_mem hp]
    exact e1 ((hN1' _ _).trans (hN1 _ _).symm)
  · filter_upwards [hV] with p hp x
    rw [extend_mem hp, e2 (hCσ1 ⟨p, hp⟩ x), add_sub_cancel]
  · filter_upwards [hV] with p hp x
    rw [extend_mem hp, extend_mem hp, e1 (hKL1 ⟨p, hp⟩ x), add_sub_cancel]
  · filter_upwards [hV] with p hp x
    rw [extend_mem hp, extend_mem hp, e2 (hKR1 ⟨p, hp⟩ x), add_sub_cancel]

end Near

end GWMemoir.General
