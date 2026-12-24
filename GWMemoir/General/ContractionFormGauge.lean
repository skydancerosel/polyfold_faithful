import GWMemoir.General.GluedLinearFamily

/-!
# The gauge transformation of the forms on glued necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.4.  A family of matrices `P(s, t)` on a neck acts
on the hat-glued form `⊕̂_a ξ` and not on the hat-anti-glued form `⊖̂_a ξ`: the form `M̂ ξ` is given by
`⊕̂_a (M̂ ξ) = P ⊕̂_a ξ`, `⊖̂_a (M̂ ξ) = ⊖̂_a ξ`, that is `M̂ ξ = ξ + F₃(β_a) (P - 1) ⊕̂_a ξ`.

* `GaugeData X E B`: the matrices `P` and `P⁻¹` for the gluing parameters of a family, equal to `1` for `s ≤ 3`.
* `GaugeData.act`: the correction `F₃(β_a) (P - 1) ⊕̂_a ξ` of the readings; **`GaugeData.act_act`**: the action of `P⁻¹` is the
  inverse of the action of `P`; `GaugeData.uniCyl_act`: bounds on every level, uniform in the gluing parameters.
* **`GaugeData.exists_op`**: the transformations `M̂` as sc-operators of the space of forms, with uniform bounds on every
  level, inverse to those for `P⁻¹`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 F4)

section Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- **Matrices on the necks**, for the gluing parameters of a family. -/
structure GaugeData (X : NodalSurface m) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : Type*) where
  /-- The cut-off function (2.1). -/
  β : ℝ → ℝ
  isCutoff : IsCutoff β
  /-- The node is glued. -/
  gl : B → X.nodes → Prop
  /-- The lengths of the necks. -/
  R : B → X.nodes → ℝ
  /-- The twists. -/
  ϑ : B → X.nodes → ℝ
  R_ge : ∀ b n, gl b n → 14 ≤ R b n
  /-- The matrices. -/
  P : B → nodalPts X → ℝ × ℝ → E →L[ℝ] E
  /-- The inverse matrices. -/
  P' : B → nodalPts X → ℝ × ℝ → E →L[ℝ] E
  P_P' : ∀ b x p v, P b x p (P' b x p v) = v
  P'_P : ∀ b x p v, P' b x p (P b x p v) = v
  P_one : ∀ b x, ∀ p : ℝ × ℝ, p.1 ≤ 3 → P b x p = 1
  smooth : UniSmooth (fun (_ : B × nodalPts X) _ => 1) fun q p => P q.1 q.2 p
  smooth' : UniSmooth (fun (_ : B × nodalPts X) _ => 1) fun q p => P' q.1 q.2 p
  P_refl : ∀ b x, gl b (nodeOf x) → ∀ p : ℝ × ℝ, |p.1 - R b (nodeOf x) / 2| ≤ 1 →
    P b (partner x) ((R b (nodeOf x), ϑ b (nodeOf x)) - p) = P b x p

namespace GaugeData

variable {X : NodalSurface m} {B : Type*} (D : GaugeData X E B)

/-- The inverse matrices. -/
def symm : GaugeData X E B where
  β := D.β
  isCutoff := D.isCutoff
  gl := D.gl
  R := D.R
  ϑ := D.ϑ
  R_ge := D.R_ge
  P := D.P'
  P' := D.P
  P_P' := D.P'_P
  P'_P := D.P_P'
  P_one b x p hp := by
    ext v
    have := D.P'_P b x p v
    rwa [D.P_one b x p hp] at this
  smooth := D.smooth'
  smooth' := D.smooth
  P_refl b x hx p hp := by
    ext v
    have h1 := D.P_P' b x p v
    have h2 := D.P'_P b (partner x) ((D.R b (nodeOf x), D.ϑ b (nodeOf x)) - p) (D.P' b x p v)
    rwa [D.P_refl b x hx p hp, h1] at h2

/-- `β_a(s)`. -/
def ba (b : B) (x : nodalPts X) (p : ℝ × ℝ) : ℝ := D.β (p.1 - D.R b (nodeOf x) / 2)

open Classical in
/-- `⊕̂_a ξ` for a glued node, `ξ` for the other ones. -/
def hat (b : B) (g : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  if D.gl b (nodeOf x) then D.ba b x p • g x p -
    (1 - D.ba b x p) • g (partner x) ((D.R b (nodeOf x), D.ϑ b (nodeOf x)) - p) else g x p

open Classical in
/-- **The correction** `F₃(β_a) (P - 1) ⊕̂_a ξ`. -/
def act (b : B) (g : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  if D.gl b (nodeOf x) then F3 (D.ba b x p) • ((D.P b x p - 1) (D.hat b g x p))
    else (D.P b x p - 1) (g x p)

variable {D} {b : B} {g g' : nodalPts X → ℝ × ℝ → E} {x : nodalPts X} {p : ℝ × ℝ}

lemma act_glued (hx : D.gl b (nodeOf x)) : D.act b g x p = F3 (D.ba b x p) • ((D.P b x p - 1)
    (D.ba b x p • g x p - (1 - D.ba b x p) • g (partner x) ((D.R b (nodeOf x), D.ϑ b (nodeOf x)) - p))) := by
  rw [act, if_pos hx, hat, if_pos hx]

lemma act_free (hx : ¬D.gl b (nodeOf x)) : D.act b g x p = (D.P b x p - 1) (g x p) := by
  rw [act, if_neg hx]

lemma act_lin (r : ℝ) : D.act b (fun x p => r • g x p + g' x p) x p =
    r • D.act b g x p + D.act b g' x p := by
  by_cases hx : D.gl b (nodeOf x)
  · rw [act_glued hx, act_glued hx, act_glued hx]
    simp only [map_sub, map_smul, map_add, sub_apply, one_apply_eq_self]; module
  · rw [act_free hx, act_free hx, act_free hx, map_add, map_smul]

/-- The correction vanishes for `s ≤ 3`. -/
lemma act_zero (hp : p.1 ≤ 3) : D.act b g x p = 0 := by
  by_cases hx : D.gl b (nodeOf x)
  · rw [act_glued hx, D.P_one b x p hp]; simp
  · rw [act_free hx, D.P_one b x p hp]; simp

lemma ba_one (hp : p.1 ≤ D.R b (nodeOf x) / 2 - 1) : D.ba b x p = 1 := D.isCutoff.one_of_le _ (by linarith)

lemma ba_zero (hp : D.R b (nodeOf x) / 2 + 1 ≤ p.1) : D.ba b x p = 0 := D.isCutoff.zero_of_ge (by linarith)

lemma ba_partner : D.ba b (partner x) ((D.R b (nodeOf x), D.ϑ b (nodeOf x)) - p) = 1 - D.ba b x p := by
  have h := D.isCutoff.symm (p.1 - D.R b (nodeOf x) / 2)
  rw [ba, ba, nodeOf_partner, Prod.fst_sub,
    show D.R b (nodeOf x) - p.1 - D.R b (nodeOf x) / 2 = -(p.1 - D.R b (nodeOf x) / 2) by ring]
  linarith

private lemma F3_zero' : F3 0 = 0 := by norm_num [F3]

/-- The correction depends only on the readings on `s ≥ 3`. -/
lemma act_congr (h : ∀ x, ∀ p : ℝ × ℝ, 3 ≤ p.1 → g x p = g' x p) : D.act b g x p = D.act b g' x p := by
  rcases le_or_gt p.1 3 with hp | hp
  · rw [act_zero hp, act_zero hp]
  by_cases hx : D.gl b (nodeOf x)
  · have hR := D.R_ge b _ hx
    rw [act_glued hx, act_glued hx, h x p hp.le]
    rcases le_or_gt (D.R b (nodeOf x) / 2 + 1) p.1 with h1 | h1
    · rw [ba_zero h1, F3_zero', zero_smul, zero_smul]
    · rw [h (partner x) _ (by rw [Prod.fst_sub]; linarith)]
  · rw [act_free hx, act_free hx, h x p hp.le]

private lemma alg {c : ℝ} : (c ^ 2 + (1 - c) ^ 2) * F3 c = c ∧ (c ^ 2 + (1 - c) ^ 2) * F3 (1 - c) = 1 - c := by
  have h : c ^ 2 + (1 - c) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * c - 1)]
  constructor
  · rw [F3]; field_simp
  · rw [F3, sub_sub_cancel, add_comm ((1 - c) ^ 2)]; field_simp

/-- **The actions of `P` and `P⁻¹` are inverse to each other.** -/
theorem act_act : (g x p + D.act b g x p) + D.symm.act b (fun x p => g x p + D.act b g x p) x p = g x p := by
  by_cases hx : D.gl b (nodeOf x)
  · have hx' : D.gl b (nodeOf (partner x)) := by rwa [nodeOf_partner]
    set c := D.ba b x p with hc
    have hcs : D.symm.ba b x p = c := rfl
    set q := (D.R b (nodeOf x), D.ϑ b (nodeOf x)) - p with hq
    by_cases h0 : p.1 ≤ D.R b (nodeOf x) / 2 - 1
    · have h1 : c = 1 := ba_one h0
      rw [act_glued (D := D.symm) hx, act_glued hx, hcs, ← hc, h1]
      change _ + F3 1 • ((D.P' b x p - 1) _) = _
      have hF : F3 1 = 1 := by norm_num [F3]
      simp only [hF, sub_self, zero_smul, sub_zero, one_smul, sub_apply, one_apply_eq_self, add_sub_cancel, D.P'_P]
    by_cases h0' : D.R b (nodeOf x) / 2 + 1 ≤ p.1
    · have h1 : c = 0 := ba_zero h0'
      rw [act_glued (D := D.symm) hx, act_glued hx, hcs, ← hc, h1, F3_zero', zero_smul, zero_smul, add_zero, add_zero]
    have hR : |p.1 - D.R b (nodeOf x) / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    -- the reading at the other end
    have e1 : D.act b g (partner x) q = F3 (1 - c) • ((D.P b x p - 1)
        ((1 - c) • g (partner x) q - c • g x p)) := by
      have k1 : (D.R b (nodeOf (partner x)), D.ϑ b (nodeOf (partner x))) - q = p := by
        rw [nodeOf_partner, hq, sub_sub_cancel]
      rw [act_glued hx', k1, partner_partner, ba_partner, ← hc, D.P_refl b x hx p hR, sub_sub_cancel]
    set v := c • g x p - (1 - c) • g (partner x) q with hv
    have e2 : c • (g x p + D.act b g x p) - (1 - c) • (g (partner x) q + D.act b g (partner x) q) =
        D.P b x p v := by
      rw [e1, act_glued hx, ← hc, ← hv, show (1 - c) • g (partner x) q - c • g x p = -v by rw [hv]; abel, map_neg]
      obtain ⟨a1, a2⟩ := alg (c := c)
      have hn : c ^ 2 + (1 - c) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * c - 1)]
      have a3 : c * F3 c + (1 - c) * F3 (1 - c) = 1 := by
        apply mul_left_cancel₀ hn; linear_combination c * a1 + (1 - c) * a2
      have : c • (g x p + F3 c • (D.P b x p - 1) v) - (1 - c) • (g (partner x) q + F3 (1 - c) • -(D.P b x p - 1) v) =
          v + (c * F3 c + (1 - c) * F3 (1 - c)) • (D.P b x p - 1) v := by rw [hv]; module
      rw [this, a3, one_smul, sub_apply, one_apply_eq_self, add_sub_cancel]
    rw [act_glued (D := D.symm) hx, hcs]
    change _ + F3 c • ((D.P' b x p - 1) (c • (g x p + D.act b g x p) - (1 - c) • (g (partner x) q +
      D.act b g (partner x) q))) = _
    rw [e2, act_glued hx, ← hc, ← hv, sub_apply, sub_apply, D.P'_P, one_apply_eq_self, one_apply_eq_self]
    module
  · rw [act_free (D := D.symm) hx, act_free hx]
    change _ + (D.P' b x p - 1) _ = _
    simp only [sub_apply, one_apply_eq_self, add_sub_cancel, D.P'_P]

/-! ## 2. Bounds -/

private lemma uniSmooth_cutβ {ι : Type*} (q : ι → B × nodalPts X) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    UniSmooth (fun (_ : ι) _ => 1) fun i p => φ (D.ba (q i).1 (q i).2 p) :=
  (uniSmooth_cut (b := fun s => φ (D.β s)) (hφ.comp D.isCutoff.smooth) isClosed_univ
    (fun s hs => absurd (mem_univ s) hs) (a₁ := -1) (a₂ := 1) (c₁ := φ 1) (c₂ := φ 0)
    (fun s hs => by rw [D.isCutoff.one_of_le s hs]) (fun s hs => by rw [D.isCutoff.zero_of_ge hs])
    fun i => D.R (q i).1 (nodeOf (q i).2) / 2).mono (fun _ _ => indicator_one_nonneg _ _) (K := 1)
      fun i x => by simp

private lemma uniSmooth_midβ {ι : Type*} (q : ι → B × nodalPts X) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 0) : UniSmooth (fun i x => (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
      (x.1 - D.R (q i).1 (nodeOf (q i).2) / 2)) fun i p => φ (D.ba (q i).1 (q i).2 p) := by
  refine uniSmooth_cut (b := fun s => φ (D.β s)) (hφ.comp D.isCutoff.smooth) isClosed_Icc
    (fun s hs => ?_) (a₁ := -1) (a₂ := 1) (c₁ := φ 1) (c₂ := φ 0)
    (fun s hs => by rw [D.isCutoff.one_of_le s hs]) (fun s hs => by rw [D.isCutoff.zero_of_ge hs])
    fun i => D.R (q i).1 (nodeOf (q i).2) / 2
  rcases le_or_gt s (-1) with h | h
  · rw [D.isCutoff.one_of_le s h, h1]
  · rw [D.isCutoff.zero_of_ge (le_of_lt (not_le.1 fun h' => hs ⟨h.le, h'⟩)), h0]

/-- **The corrections are bounded on every level**, uniformly in the gluing parameters. -/
theorem uniCyl_act {ι : Type*} {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (b : ι → B) {g : ι → nodalPts X → ℝ × ℝ → E}
    (hg : UniCyl k δ fun q : ι × nodalPts X => g q.1 q.2) :
    UniCyl k δ fun q : ι × nodalPts X => D.act (b q.1) (g q.1) q.2 := by
  have hP : UniSmooth (fun (_ : ι × nodalPts X) _ => 1) fun q p => D.P (b q.1) q.2 p - 1 :=
    (D.smooth.reindex fun q : ι × nodalPts X => (b q.1, q.2)).sub
      (UniSmooth.const (c := fun _ => (1 : E →L[ℝ] E)) (C := ‖(1 : E →L[ℝ] E)‖) fun _ => le_rfl)
  let I : Bool → Type _ := fun c => {q : ι × nodalPts X // (D.gl (b q.1) (nodeOf q.2)) ↔ c = true}
  refine UniCyl.of_cover (κ := Bool) (I := I) (fun _ q => q.1) (fun q => ?_) ?_
  · by_cases h : D.gl (b q.1) (nodeOf q.2)
    · exact ⟨true, ⟨q, by simpa using h⟩, rfl⟩
    · exact ⟨false, ⟨q, by simpa using h⟩, rfl⟩
  rintro (_ | _)
  · refine ((hg.reindex fun q : I false => q.1).mul hδ (hP.reindex fun q : I false => q.1)
      (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl).congr fun q p => ?_
    exact (act_free (by have := q.2; simpa using this)).symm
  · set R' : I true → ℝ := fun q => D.R (b q.1.1) (nodeOf q.1.2) with hR'
    have hgl : ∀ q : I true, D.gl (b q.1.1) (nodeOf q.1.2) := fun q => q.2.2 rfl
    have a1 := (uniSmooth_cutβ (D := D) (fun q : I true => (b q.1.1, q.1.2)) (φ := fun c => F3 c * c)
      (Neck.contDiff_F3.mul contDiff_id)).bilin (hP.reindex fun q : I true => q.1) (fun _ _ => zero_le_one)
      (fun _ _ => zero_le_one) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E))
    have a2 := (uniSmooth_midβ (D := D) (fun q : I true => (b q.1.1, q.1.2)) (φ := fun c => F3 c * (c - 1))
      (Neck.contDiff_F3.mul (contDiff_id.sub contDiff_const)) (by rw [F3_zero', zero_mul]) (by simp)).bilin
      (hP.reindex fun q : I true => q.1) (fun _ _ => indicator_one_nonneg _ _)
      (fun _ _ => zero_le_one) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E))
    have t1 := (hg.reindex fun q : I true => q.1).mul hδ a1 (fun _ _ => by norm_num) (K := 1)
      fun _ _ => by norm_num
    have t2 := (hg.reindex fun q : I true => (q.1.1, partner q.1.2)).mul_affine hδ (ε := -1) (Or.inr rfl)
      (fun q => (D.R (b q.1.1) (nodeOf q.1.2), D.ϑ (b q.1.1) (nodeOf q.1.2))) a2
      (fun _ _ => mul_nonneg (indicator_one_nonneg _ _) zero_le_one) (K := Real.exp (δ * 2)) fun q x => by
        by_cases hx : x.1 - D.R (b q.1.1) (nodeOf q.1.2) / 2 ∈ Icc (-1 : ℝ) 1
        · have hR := D.R_ge _ _ (hgl q)
          rw [indicator_of_mem hx, mul_one, one_mul, wt, wt, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h1 : |x.1| ≤ |(((D.R (b q.1.1) (nodeOf q.1.2), D.ϑ (b q.1.1) (nodeOf q.1.2)) : ℝ × ℝ) +
              (-1 : ℝ) • x).1| + 2 := by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, neg_mul, one_mul]
            rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.2])]
            linarith [hx.2]
          nlinarith
        · rw [indicator_of_notMem hx, zero_mul, zero_mul]
          exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
    refine (t1.add t2).congr fun q p => ?_
    rw [act_glued (hgl q)]
    have e : ((D.R (b q.1.1) (nodeOf q.1.2), D.ϑ (b q.1.1) (nodeOf q.1.2)) : ℝ × ℝ) + (-1 : ℝ) • p =
        (D.R (b q.1.1) (nodeOf q.1.2), D.ϑ (b q.1.1) (nodeOf q.1.2)) - p := by
      rw [neg_smul, one_smul, ← sub_eq_add_neg]
    have e' : ∀ (c : ℝ) (T : E →L[ℝ] E) (v : E),
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) c T v = c • T v := fun _ _ _ => rfl
    rw [e, e', e', map_sub, map_smul, map_smul]
    module

end GaugeData

end Data

/-! ## 3. The transformations of the forms -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}
  {JJ : ComplexAlong (E := E) u} {B : Type*}

open HolAtlas

namespace GaugeData

variable (h : IsCentre A δ) (JJ) (D : GaugeData X E B)

/-- **The transformation** `M̂ ξ = ξ + F₃(β_a) (P - 1) ⊕̂_a ξ` of the forms. -/
def formAct (b : B) (ξ : Form E X) : Form E X :=
  ξ + A.sumForm JJ h.sep capCut (D.act b (A.formReads h.sep ξ))

variable {h JJ D} {hD : A.DisjointNecks}

lemma act_periodic {b : B} {g : nodalPts X → ℝ × ℝ → E} (hg : ∀ x s t, g x (s, t + 1) = g x (s, t))
    (x : nodalPts X) (s t : ℝ) : D.act b g x (s, t + 1) = D.act b g x (s, t) := by
  have hP : D.P b x (s, t + 1) = D.P b x (s, t) := D.smooth.per (b, x) s t
  by_cases hx : D.gl b (nodeOf x)
  · have e : ∀ c : ℝ × ℝ, g (partner x) (c - (s, t + 1)) = g (partner x) (c - (s, t)) := fun c => by
      have := hg (partner x) (c.1 - s) (c.2 - (t + 1))
      rw [show c.2 - (t + 1) + 1 = c.2 - t by ring] at this
      exact this.symm
    rw [act_glued hx, act_glued hx, hP, hg, e]; rfl
  · rw [act_free hx, act_free hx, hP, hg]

/-- The readings of a form are periodic. -/
lemma formReads_periodic (ξ : Form E X) (x : nodalPts X) (s t : ℝ) :
    A.formReads h.sep ξ x (s, t + 1) = A.formReads h.sep ξ x (s, t) := by
  rcases lt_or_ge 0 s with hs | hs
  · rw [formReads_pos (p := (s, t + 1)) hs, formReads_pos (p := (s, t)) hs, A.neckPt_add_one]
  · rw [formReads_neg (p := (s, t + 1)) hs, formReads_neg (p := (s, t)) hs]

include hD in
/-- **The readings of the transformed form.** -/
theorem formFun_formAct (b : B) (ξ : Form E X) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    (A.neckPatch h.sep x).formFun (D.formAct JJ h b ξ) (A.neckPt x p) =
      (A.neckPatch h.sep x).formFun ξ (A.neckPt x p) +
        D.act b (fun x p => (A.neckPatch h.sep x).formFun ξ (A.neckPt x p)) x p := by
  have e0 : (A.neckPatch h.sep x).formFun (D.formAct JJ h b ξ) (A.neckPt x p) =
      (A.neckPatch h.sep x).formFun ξ (A.neckPt x p) + (A.neckPatch h.sep x).formFun
        (A.sumForm JJ h.sep capCut (D.act b (A.formReads h.sep ξ))) (A.neckPt x p) :=
    map_add (rd (A.neckPatch h.sep x).ψ (u (A.neckPt x p))) _ _
  rw [e0, formFun_sumForm hD neckTheta_capCut (act_periodic (formReads_periodic (h := h) ξ)) hp]
  congr 1
  rcases le_or_gt p.1 3 with h3 | h3
  · rw [act_zero h3, act_zero h3, smul_zero]
  · rw [capCut_one h3.le, one_smul]
    refine act_congr fun x p hp => ?_
    rw [formReads_pos (by linarith), capCut_one hp, one_smul]

lemma formAct_off (b : B) (ξ : Form E X) {y : X.S} (hy : A.OffNecks y) : D.formAct JJ h b ξ y = ξ y := by
  rw [formAct, Pi.add_apply, sumForm_off neckTheta_capCut hy, add_zero]

private lemma sumForm_lin (r : ℝ) (g g' : nodalPts X → ℝ × ℝ → E) :
    A.sumForm JJ h.sep capCut (fun x p => r • g x p + g' x p) =
      r • A.sumForm JJ h.sep capCut g + A.sumForm JJ h.sep capCut g' := by
  rw [sumForm, sumForm, sumForm, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := ((A.neckPatch h.sep x).extFormL JJ (A.neckFn capCut x)).map_add (r • g x) (g' x)
  rw [LinearMap.map_smul] at h1
  exact h1

lemma formAct_lin (b : B) (r : ℝ) (ξ ξ' : Form E X) :
    D.formAct JJ h b (r • ξ + ξ') = r • D.formAct JJ h b ξ + D.formAct JJ h b ξ' := by
  have e : D.act b (A.formReads h.sep (r • ξ + ξ')) = fun x p =>
      r • D.act b (A.formReads h.sep ξ) x p + D.act b (A.formReads h.sep ξ') x p := by
    funext x p
    rw [formReads_lin, ← act_lin]
  rw [formAct, formAct, formAct, e, sumForm_lin (h := h)]
  module

variable (h JJ D) in
/-- **The transformations as sc-operators**, bounded on every level uniformly in the gluing parameters. -/
theorem exists_op : ∃ M : B → ScOperator (h.forms JJ) (h.forms JJ), (∀ n, ∃ C, ∀ b, ‖M b n‖ ≤ C) ∧
    ∀ b n v, h.formL JJ n (M b n v) = D.formAct JJ h b (h.formL JJ n v) := by
  have key : ∀ n, ∃ G : B → h.forms JJ n →L[ℝ] h.forms JJ n, (∃ C, ∀ b, ‖G b‖ ≤ C) ∧
      ∀ b v, h.formL JJ n (G b v) = D.formAct JJ h b (h.formL JJ n v) := fun n => by
    refine h.exists_formOp n (Φ := fun b (v : h.forms JJ n) => D.formAct JJ h b (h.formL JJ n v))
      (fun b r v w => by rw [map_add, map_smul, formAct_lin]) ?_
    have h1 := IsCentre.uniCyl_formReads (h := h) (JJ := JJ) (n := n)
      (w := fun i : B × {v : h.forms JJ n // ‖v‖ ≤ 1} => i.2.1) (C := 1) fun i => i.2.2
    obtain ⟨w, C, h2, h3⟩ := IsCentre.exists_sumForm (h := h) (JJ := JJ) (n := n)
      (g := fun i : B × {v : h.forms JJ n // ‖v‖ ≤ 1} => D.act i.1 (A.formReads h.sep (h.formL JJ n i.2.1)))
      (D.uniCyl_act (h.nonneg n) (fun i : B × {v : h.forms JJ n // ‖v‖ ≤ 1} => i.1)
        (g := fun i => A.formReads h.sep (h.formL JJ n i.2.1)) h1)
    refine ⟨fun i => i.2.1 + w i, 1 + C, fun i => (norm_add_le _ _).trans (add_le_add i.2.2 (h2 i)), fun i => ?_⟩
    rw [map_add, h3]; rfl
  choose G hG hG' using key
  have hb : ∀ b, IsScOperator (E := h.forms JJ) (F := h.forms JJ) (G 0 b) := fun b n =>
    ⟨G n b, fun v => h.form_injective (JJ := JJ) ((hG' n b v).trans (hG' 0 b ((h.forms JJ).toBase n v)).symm)⟩
  have hl : ∀ b n, (hb b).toScOperator n = G n b := fun b n => by
    ext1 v
    refine h.formL_injective (JJ := JJ) n ?_
    rw [hG']
    change h.form JJ ((h.forms JJ).toBase n _) = _
    rw [ScOperator.toBase_comm, IsScOperator.toScOperator_zero]
    exact hG' 0 b _
  refine ⟨fun b => (hb b).toScOperator, fun n => ?_, fun b n v => by rw [hl, hG']⟩
  obtain ⟨C, hC⟩ := hG n
  exact ⟨C, fun b => by rw [hl]; exact hC b⟩

include hD in
/-- **The transformations for `P` and `P⁻¹` are inverse to each other**, on forms of the space. -/
theorem formAct_formAct (b : B) {ξ : Form E X} (h1 : IsForm JJ ξ)
    (h2 : IsForm JJ (D.symm.formAct JJ h b (D.formAct JJ h b ξ))) :
    D.symm.formAct JJ h b (D.formAct JJ h b ξ) = ξ := by
  refine form_ext (hA := h.sep) h2 h1 (fun x p hp => ?_) fun y hy => ?_
  · rw [formFun_formAct (hD := hD) b _ x hp, formFun_formAct (hD := hD) b _ x hp]
    have e := act_act (D := D) (b := b)
      (g := fun x p => (A.neckPatch h.sep x).formFun ξ (A.neckPt x p)) (x := x) (p := p)
    have e' : D.symm.act b (fun x p => (A.neckPatch h.sep x).formFun (D.formAct JJ h b ξ) (A.neckPt x p)) x p =
        D.symm.act b (fun x p => (A.neckPatch h.sep x).formFun ξ (A.neckPt x p) +
          D.act b (fun x p => (A.neckPatch h.sep x).formFun ξ (A.neckPt x p)) x p) x p :=
      act_congr fun x p hp => formFun_formAct (hD := hD) b _ x (by linarith)
    rw [e']; exact e
  · rw [formAct_off b _ hy, formAct_off b _ hy]

include hD in
/-- The operators for `P` and `P⁻¹` are inverse to each other on every level. -/
theorem op_inverse {M W : B → ScOperator (h.forms JJ) (h.forms JJ)}
    (hM : ∀ b n v, h.formL JJ n (M b n v) = D.formAct JJ h b (h.formL JJ n v))
    (hW : ∀ b n v, h.formL JJ n (W b n v) = D.symm.formAct JJ h b (h.formL JJ n v)) (b : B) (n : ℕ)
    (v : h.forms JJ n) : W b n (M b n v) = v := by
  refine h.formL_injective (JJ := JJ) n ?_
  have h1 : h.formL JJ n (W b n (M b n v)) = D.symm.formAct JJ h b (D.formAct JJ h b (h.formL JJ n v)) := by
    rw [hW, hM]
  rw [h1]
  exact formAct_formAct (hD := hD) b (h.isForm_form _) (by rw [← h1]; exact h.isForm_form _)

end GaugeData

end GWMemoir.General
