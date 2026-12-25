import SFT.Filler.NeckFunctional
import SFT.Filler.NeckCoefficients
import SFT.Filler.NeckParametrix

/-!
# The operators near a broken orbit or a node, in frames, and their parametrices

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–§4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3.

Two half-cylinders end in the loops `q_b(p, t)`, `b` one of the two ends, with frames `G_b(p, t)`; the parameter `p` runs through a compact set.  The remainders `r_b(s, t)` are bounded with all
derivatives by `e^{-ρ|s|}` and small.

* `NeckFrame`: the frames, the class of the loops of endomorphisms, the projection onto the asymptotic constants, and the weights of the functional which gives the constants of the filler.
* **`NeckFrame.freeLoops`**, **`NeckFrame.neckLoops`**, **`NeckFrame.midFun`**: the coefficients in the frames for the ends which are not glued, and for the glued necks of length `R` and twist `ϑ`,
  in the form which is required in `SFT.Fredholm.LoopCoeff`.
* **`NeckFrame.freePar`**, **`NeckFrame.neckPar`**: the operators with their parametrices, with bounds uniform in the parameters, the lengths `R ≥ 14` and the twists.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Filler

variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Families over `κ × Bool`. -/
lemma uniSmooth_bool {κ : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : κ × Bool → ℝ × ℝ → ℝ} {A : κ × Bool → ℝ × ℝ → V} (hw : ∀ i x, 0 ≤ w i x)
    (h : ∀ b, UniSmooth (fun j => w (j, b)) fun j => A (j, b)) : UniSmooth w A := by
  refine ⟨fun ⟨j, b⟩ => (h b).smooth j, fun ⟨j, b⟩ => (h b).per j, fun n => ?_⟩
  choose C hC using fun b => (h b).bound n
  refine ⟨max (C false) (C true), fun ⟨j, b⟩ x => (hC b j x).trans (mul_le_mul_of_nonneg_right ?_ (hw _ _))⟩
  cases b
  exacts [le_max_left _ _, le_max_right _ _]

variable (P E F) in
/-- **The frames at the two ends** of a broken orbit or of a node, for the parameters in `K`. -/
structure NeckFrame (K : Set P) where
  /-- the model of the complex structures -/
  J₀ : E →L[ℝ] E
  /-- the projection onto the asymptotic constants -/
  pr : E →L[ℝ] E
  /-- the bound for the weights -/
  gap : ℝ
  /-- the class of the loops -/
  loops : Set (ℝ → E →L[ℝ] E)
  cls : LoopClass J₀ pr gap loops
  /-- the two ends -/
  side : Bool → EndFrame P E F K J₀
  S_mem : ∀ b, ∀ p ∈ K, (side b).S p ∈ loops
  comm : ∀ b, ∀ p ∈ K, ∀ t v, (side b).S p t ((side b).J₁ p (J₀ v)) = (side b).J₁ p (J₀ ((side b).S p t v))
  J₁_pr : ∀ b, ∀ p ∈ K, ∀ v, pr ((side b).J₁ p (J₀ (pr v))) = (side b).J₁ p (J₀ (pr v))
  /-- the weights for the constants of the filler -/
  W : Bool → P × ℝ → E →L[ℝ] E
  smooth_W : ∀ b, ContDiff ℝ ∞ (W b)
  per_W : ∀ b p t, W b (p, t + 1) = W b (p, t)
  int_W : ∀ b, ∀ p ∈ K, ∀ v, pr v = v → pr (∫ t in Ioc (0 : ℝ) 1, W b (p, t) v) = v

namespace NeckFrame

variable {K : Set P} (Φ : NeckFrame P E F K)

/-- **The two ends match** for the parameter `p` and the twist `ϑ`. -/
structure IsMatch (p : P) (ϑ : ℝ) : Prop where
  side : (Φ.side true).Match (Φ.side false) p ϑ
  W : ∀ t, Φ.W false (p, ϑ - t) = Φ.W true (p, t)

variable {Φ} in
lemma IsMatch.side' {p : P} {ϑ : ℝ} (h : Φ.IsMatch p ϑ) (b : Bool) : (Φ.side b).Match (Φ.side !b) p ϑ := by
  cases b
  · exact h.side.symm
  · exact h.side

variable {Φ} in
lemma IsMatch.W' {p : P} {ϑ : ℝ} (h : Φ.IsMatch p ϑ) (b : Bool) (t : ℝ) : Φ.W (!b) (p, ϑ - t) = Φ.W b (p, t) := by
  cases b
  · have := h.W (ϑ - t); rw [sub_sub_cancel] at this; exact this.symm
  · exact h.W t

/-- **A radius** for the remainders: `𝒥² = -1`, and `𝒥` is close to `J₀`. -/
def IsRadius (ε : ℝ) : Prop := ∀ b, ∀ p ∈ K, ∀ (r : ℝ × ℝ → F) x, ‖r x‖ ≤ ε →
  (∀ u, (Φ.side b).jj p r x ((Φ.side b).jj p r x u) = -u) ∧ ‖((Φ.side b).jj p r x - Φ.J₀).comp Φ.J₀‖ ≤ 1

theorem exists_isRadius (hK : IsCompact K) : ∃ ε > 0, Φ.IsRadius ε := by
  choose ε h0 h using fun b => (Φ.side b).exists_radius hK
  exact ⟨min (ε false) (ε true), lt_min (h0 _) (h0 _), fun b p hp r x hx => h b p hp r x (hx.trans (by cases b; exacts [min_le_left _ _, min_le_right _ _]))⟩

lemma exists_J₁_le : ∃ C, ∀ b, ∀ p ∈ K, ‖(Φ.side b).J₁ p‖ ≤ C := by
  refine ⟨‖Φ.J₀‖ + 1 / 2 * ‖Φ.J₀‖, fun b p hp => ?_⟩
  have e : (Φ.side b).J₁ p = Φ.J₀ - (((Φ.side b).J₁ p - Φ.J₀).comp Φ.J₀).comp Φ.J₀ := by
    ext v; simp [Φ.cls.J_sq]
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
  exact mul_le_mul_of_nonneg_right ((Φ.side b).close p hp) (norm_nonneg _)

/-- **The remainders** at the two ends: small, and bounded with all derivatives by `e^{-ρ|s|}`. -/
structure IsRem (ρ : ℝ) (r : Bool → ℝ × ℝ → F) : Prop where
  smooth : UniSmooth (fun _ x => wt (-ρ) x) r
  small : ∃ ε, Φ.IsRadius ε ∧ ∀ b x, ‖r b x‖ ≤ ε
  pos : 0 < ρ

variable {Φ} (hK : IsCompact K) {ρ : ℝ} {r : Bool → ℝ × ℝ → F} (hr : Φ.IsRem ρ r) {κ : Type} {p : κ → P} (hp : ∀ i, p i ∈ K)

lemma wt_neg_le (hρ : 0 < ρ) (x : ℝ × ℝ) : wt (-ρ) x ≤ 1 := by
  rw [wt]; exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x.1])

/-! ## 1. The ends without gluing -/

include hK hr hp in
/-- **The coefficients in the frames at the ends which are not glued.** -/
def freeCoeff : LinCoeff E fun (_ : κ × Bool) x => wt (-ρ) x where
  J₀ := Φ.J₀
  J₀_sq := Φ.cls.J_sq
  w_nonneg _ x := (wt_pos _ x).le
  w_le _ x := (wt_neg_le hr.pos x).trans (by norm_num)
  JJ i := (Φ.side i.2).jj (p i.1) (r i.2)
  J₁ i := (Φ.side i.2).J₁ (p i.1)
  N i := (Φ.side i.2).nn (p i.1) (r i.2)
  JJ_sq i x v := by obtain ⟨_, h1, h2⟩ := hr.small; exact (h1 i.2 _ (hp i.1) _ x (h2 i.2 x)).1 v
  J₁_le := by obtain ⟨C, hC⟩ := Φ.exists_J₁_le; exact ⟨C, fun i => hC _ _ (hp _)⟩
  close i x := by obtain ⟨_, h1, h2⟩ := hr.small; exact (h1 i.2 _ (hp i.1) _ x (h2 i.2 x)).2
  smooth_JJ := uniSmooth_bool (fun _ x => (wt_pos _ x).le) fun b =>
    (Φ.side b).uniSmooth_jj hK hp (fun _ x => (wt_pos _ x).le) (fun _ x => (wt_neg_le hr.pos x).trans (by norm_num)) (hr.smooth.reindex fun _ : κ => b)
  smooth_N := uniSmooth_bool (fun _ x => (wt_pos _ x).le) fun b =>
    (Φ.side b).uniSmooth_nn hK hp (fun _ x => (wt_pos _ x).le) (fun _ x => (wt_neg_le hr.pos x).trans (by norm_num)) (hr.smooth.reindex fun _ : κ => b)

/-- **The loops at the ends which are not glued.** -/
def freeLoops : EndLoops (freeCoeff hK hr hp) where
  pr := Φ.pr
  gap := Φ.gap
  loops := Φ.loops
  cls := Φ.cls
  S i := (Φ.side i.2).S (p i.1)
  S_mem _ := Φ.S_mem _ _ (hp _)
  comm _ t v := Φ.comm _ _ (hp _) t v
  J₁_pr _ v := Φ.J₁_pr _ _ (hp _) v

/-! ## 2. The glued necks -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R ϑ : κ → ℝ} (hR : ∀ i, 14 ≤ R i) (hM : ∀ i, Φ.IsMatch (p i) (ϑ i))

lemma neckWt_nonneg' {I : Type*} (ρ : ℝ) (R : I → ℝ) (i : I) (x : ℝ × ℝ) : 0 ≤ neckWt ρ R i x := neckWt_nonneg _ _

/-- **The coefficients in the frames on the glued necks.** -/
def neckCoeff : NeckCoeff E (κ × Bool) where
  β := β
  isCutoff := hβ
  inv i := (i.1, !i.2)
  inv_inv i := by simp
  R i := R i.1
  ϑ i := ϑ i.1
  R_le i := (by norm_num : (8 : ℝ) ≤ 14).trans (hR i.1)
  R_inv _ := rfl
  ϑ_inv _ := rfl
  ρ := ρ
  ρ_pos := hr.pos
  co :=
    { J₀ := Φ.J₀
      J₀_sq := Φ.cls.J_sq
      w_nonneg := fun _ _ => neckWt_nonneg _ _
      w_le := fun i x => neckWt_le hr.pos.le _ _
      JJ := fun i => (Φ.side i.2).jj (p i.1) (gluR β r (R i.1) (ϑ i.1) i.2)
      J₁ := fun i => (Φ.side i.2).J₁ (p i.1)
      N := fun i => (Φ.side i.2).nn (p i.1) (gluR β r (R i.1) (ϑ i.1) i.2)
      JJ_sq := fun i x v => by obtain ⟨_, h1, h2⟩ := hr.small; exact (h1 i.2 _ (hp i.1) _ x (norm_gluR_le hβ h2 _ _ i.2 x)).1 v
      J₁_le := by obtain ⟨C, hC⟩ := Φ.exists_J₁_le; exact ⟨C, fun i => hC _ _ (hp _)⟩
      close := fun i x => by obtain ⟨_, h1, h2⟩ := hr.small; exact (h1 i.2 _ (hp i.1) _ x (norm_gluR_le hβ h2 _ _ i.2 x)).2
      smooth_JJ := uniSmooth_bool (fun _ _ => neckWt_nonneg _ _) fun b =>
        (Φ.side b).uniSmooth_jj hK hp (fun _ _ => neckWt_nonneg _ _) (fun i x => neckWt_le hr.pos.le _ _) (uniSmooth_gluR hβ hr.smooth R ϑ fun _ => b)
      smooth_N := uniSmooth_bool (fun _ _ => neckWt_nonneg _ _) fun b =>
        (Φ.side b).uniSmooth_nn hK hp (fun _ _ => neckWt_nonneg _ _) (fun i x => neckWt_le hr.pos.le _ _) (uniSmooth_gluR hβ hr.smooth R ϑ fun _ => b) }
  JJ_refl i x := ((hM i.1).side' i.2).jj_eq (fun x => gluR_refl hβ _ _ _ x) x
  N_refl i x := ((hM i.1).side' i.2).nn_eq (fun x => gluR_refl hβ _ _ _ x)
    (((uniSmooth_gluR hβ hr.smooth R ϑ fun _ => !i.2).smooth i.1).differentiable (by simp)) x

/-- **The loops on the glued necks.** -/
def neckLoops : NeckLoops (neckCoeff hK hr hp hβ hR hM) where
  pr := Φ.pr
  gap := Φ.gap
  loops := Φ.loops
  cls := Φ.cls
  S i := (Φ.side i.2).S (p i.1)
  S_mem _ := Φ.S_mem _ _ (hp _)
  comm _ t v := Φ.comm _ _ (hp _) t v
  J₁_pr _ v := Φ.J₁_pr _ _ (hp _) v
  S_refl i t := ((hM i.1).side' i.2).S_eq t

include hK in
lemma exists_W_le : ∃ B, ∀ b, ∀ p ∈ K, ∀ t, ‖Φ.W b (p, t)‖ ≤ B := by
  have h : ∀ b, ∃ B, ∀ p ∈ K, ∀ t, ‖Φ.W b (p, t)‖ ≤ B := fun b => by
    obtain ⟨B, hB⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn (Φ.smooth_W b).continuous.continuousOn
    refine ⟨B, fun p hp t => ?_⟩
    have h1 : Function.Periodic (fun t => Φ.W b (p, t)) 1 := Φ.per_W b p
    have h2 := h1.sub_zsmul_eq ⌊t⌋ (x := t)
    rw [zsmul_eq_mul, mul_one] at h2
    have h3 : Φ.W b (p, t) = Φ.W b (p, Int.fract t) := h2.symm
    rw [h3]
    exact hB (p, Int.fract t) ⟨hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  choose B hB using h
  exact ⟨max (B false) (B true), fun b p hp t => (hB b p hp t).trans (by cases b; exacts [le_max_left _ _, le_max_right _ _])⟩

/-- **The functional for the constants of the filler.** -/
def midFun : MidFun (neckLoops hK hr hp hβ hR hM).data :=
  MidFun.ofWeight _ (fun i t => Φ.W i.2 (p i.1, t)) (fun i => (Φ.smooth_W i.2).continuous.comp (by fun_prop)) (fun i t => Φ.per_W _ _ t)
    (B := (exists_W_le (Φ := Φ) hK).choose) (fun i t => (exists_W_le (Φ := Φ) hK).choose_spec _ _ (hp _) t) (fun i t => (hM i.1).W' i.2 t) fun i v hv => Φ.int_W _ _ (hp _) v hv

/-! ## 3. The parametrices -/

variable {Λ : Type} {q : Λ → P} (hq : ∀ l, q l ∈ K) {k : ℕ} {δ δ' : ℝ} (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < ρ) (h3 : δ' < Φ.gap)

/-- **The parametrices at the ends which are not glued.** -/
def freePar : HalfPar E Λ k δ δ' where
  op l h b := (freeLoops hK hr (fun _ : Unit => hq l)).op (fun i => h i.2) ((), b)
  par l ξ b := (freeLoops hK hr (fun _ : Unit => hq l)).par (fun i => ξ i.2) ((), b)
  bound κ e ξ hξ := (freeLoops hK hr (fun i : κ => hq (e i))).par_bound h0 (h1.trans h3) hk hξ
  bound' κ e ξ hξ := (freeLoops hK hr (fun i : κ => hq (e i))).par_bound (h0.trans h1) h3 (by omega) hξ
  right κ e ξ hξ := (freeLoops hK hr (fun i : κ => hq (e i))).right_bound h0 (h1.trans h3) hk hξ (h0.trans h1).le (by linarith)
  left κ e h hz hh _ := by
    refine ((freeLoops hK hr (fun i : κ => hq (e i))).left_bound (h := h) (c₀ := fun _ => 0) hk h0 (h0.trans h1) h3 h2 (fun _ => map_zero _) (hh.congr fun i x => by simp) (B := 0) (by simp)).congr
      fun i x _ => ?_
    rw [smul_zero, add_zero]; rfl
  lin l ξ ξ' hξ hξ' r b x := (freeLoops hK hr (fun _ : Unit => hq l)).par_lin h0 (h1.trans h3) hk (hξ.reindex Prod.snd) (hξ'.reindex Prod.snd) r ((), b) x
  diff l ξ hξ b := (freeLoops hK hr (fun _ : Unit => hq l)).differentiable_par h0 (h1.trans h3) hk (hξ.reindex Prod.snd) ((), b)
  mul l θ hθ _ h hd b x hx := EndLoops.op_mul hθ (freeLoops hK hr (fun _ : Unit => hq l)) (q := fun i => h i.2) (i := ((), b)) (hd b x hx) (Eventually.of_forall fun _ => rfl)
  zero l h hh b x hx := (freeLoops hK hr (fun _ : Unit => hq l)).op_zero (q := fun i => h i.2) (i := ((), b)) (by
    filter_upwards [(continuous_fst.tendsto x).eventually (gt_mem_nhds hx)] with y hy using hh b y hy)

variable {R' ϑ' : Λ → ℝ} (hR' : ∀ l, 14 ≤ R' l) (hM' : ∀ l, Φ.IsMatch (q l) (ϑ' l))

/-- The operator vanishes where the functions vanish. -/
lemma _root_.SFT.Filler.MidFun.op_zero {I : Type*} {C : NeckCoeff E I} {L : NeckLoops C} (μ : MidFun L.data) (hR : ∀ i, 14 ≤ C.R i) {h : I → ℝ × ℝ → E} {i : I}
    (hh : ∀ x : ℝ × ℝ, x.1 < 2 → h i x = 0) {x : ℝ × ℝ} (hx : x.1 < 2) : μ.op h i x = 0 := by
  have e : μ.sh h i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(continuous_fst.tendsto x).eventually (gt_mem_nhds hx)] with y hy
    have h1 : L.data.b i y = 1 := NeckData.b_one (D := L.data.toNeckData) (by have := hR i; change y.1 ≤ C.R i / 2 - 1; linarith [show y.1 < 2 from hy])
    rw [MidFun.sh, hh y hy, h1, Neck.F3_one, sub_self, zero_smul, add_zero]
  exact (L.op_near ((differentiableAt_const (0 : E)).congr_of_eventuallyEq e) (by have := hR i; linarith)).trans (L.op_zero e)

/-- The operators of a family are the operators of its members. -/
lemma op_member (e : κ → Λ) (h : κ × Bool → ℝ × ℝ → E) (i : κ × Bool) (x : ℝ × ℝ) :
    (midFun hK hr (fun i : κ => hq (e i)) hβ (fun i => hR' (e i)) (fun i => hM' (e i))).op h i x =
      (midFun hK hr (fun _ : Unit => hq (e i.1)) hβ (fun _ => hR' (e i.1)) (fun _ => hM' (e i.1))).op (fun j => h (i.1, j.2)) ((), i.2) x := rfl

/-- The parametrices of a family are the parametrices of its members. -/
lemma par_member (e : κ → Λ) (ξ : κ × Bool → ℝ × ℝ → E) (i : κ × Bool) (x : ℝ × ℝ) :
    (midFun hK hr (fun i : κ => hq (e i)) hβ (fun i => hR' (e i)) (fun i => hM' (e i))).par ξ i x =
      (midFun hK hr (fun _ : Unit => hq (e i.1)) hβ (fun _ => hR' (e i.1)) (fun _ => hM' (e i.1))).par (fun j => ξ (i.1, j.2)) ((), i.2) x := rfl

/-- **The parametrices on the glued necks**, uniform in the lengths and the twists. -/
def neckPar : HalfPar E Λ k δ δ' where
  op l h b := (midFun hK hr (fun _ : Unit => hq l) hβ (fun _ => hR' l) (fun _ => hM' l)).op (fun i => h i.2) ((), b)
  par l ξ b := (midFun hK hr (fun _ : Unit => hq l) hβ (fun _ => hR' l) (fun _ => hM' l)).par (fun i => ξ i.2) ((), b)
  bound κ e ξ hξ := ((midFun hK hr (fun i : κ => hq (e i)) hβ (fun i => hR' (e i)) (fun i => hM' (e i))).par_bound h0 (h1.trans h3) hk hξ).congr fun _ _ _ => rfl
  bound' κ e ξ hξ := ((midFun hK hr (fun i : κ => hq (e i)) hβ (fun i => hR' (e i)) (fun i => hM' (e i))).par_bound (h0.trans h1) h3 (by omega) hξ).congr fun _ _ _ => rfl
  right κ e ξ hξ := ((midFun hK hr (fun i : κ => hq (e i)) hβ (fun i => hR' (e i)) (fun i => hM' (e i))).right_bound h0 (h1.trans h3) hk hξ (h0.trans h1).le h2).congr fun i x _ =>
    congrArg (· - ξ i x) ((op_member hK hr hβ hq hR' hM' e _ i x).trans (congrArg (fun g => (midFun hK hr (fun _ : Unit => hq (e i.1)) hβ (fun _ => hR' (e i.1)) (fun _ => hM' (e i.1))).op g ((), i.2) x)
      (funext fun j => funext fun y => par_member hK hr hβ hq hR' hM' e ξ (i.1, j.2) y)))
  left κ e h hz hh hop := ((midFun hK hr (fun i : κ => hq (e i)) hβ (fun i => hR' (e i)) (fun i => hM' (e i))).left_bound h0 (h1.trans h3) hk (h0.trans h1) h3 h2 hz hh (hop.congr fun i x => (op_member hK hr hβ hq hR' hM' e h i x).symm)).congr fun i x _ =>
    congrArg (· - h i x) ((par_member hK hr hβ hq hR' hM' e _ i x).trans (congrArg (fun g => (midFun hK hr (fun _ : Unit => hq (e i.1)) hβ (fun _ => hR' (e i.1)) (fun _ => hM' (e i.1))).par g ((), i.2) x)
      (funext fun j => funext fun y => op_member hK hr hβ hq hR' hM' e h (i.1, j.2) y)))
  lin l ξ ξ' hξ hξ' r b x := (midFun hK hr (fun _ : Unit => hq l) hβ (fun _ => hR' l) (fun _ => hM' l)).par_lin h0 (h1.trans h3) hk (hξ.reindex Prod.snd) (hξ'.reindex Prod.snd) r ((), b) x
  diff l ξ hξ b := (midFun hK hr (fun _ : Unit => hq l) hβ (fun _ => hR' l) (fun _ => hM' l)).differentiable_par h0 (h1.trans h3) hk (hξ.reindex Prod.snd) ((), b)
  mul l θ hθ hθ1 h hd b x hx := (midFun hK hr (fun _ : Unit => hq l) hβ (fun _ => hR' l) (fun _ => hM' l)).op_mul hθ hθ1 (fun _ => hR' l) (h := fun i => h i.2)
    (fun i x hx => hd i.2 x hx) (fun _ _ _ => rfl) (i := ((), b)) hx
  zero l h hh b x hx := (midFun hK hr (fun _ : Unit => hq l) hβ (fun _ => hR' l) (fun _ => hM' l)).op_zero (fun _ => hR' l) (h := fun i => h i.2) (i := ((), b)) (hh b) hx

end NeckFrame

end SFT.Filler
