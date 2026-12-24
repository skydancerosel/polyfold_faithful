import SFT.Orbit.LoopSuperposition
import SFT.ReebFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The flow of a smooth vector field is smooth

For the existence of special coordinates (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
Lemma 18.13) the flow of the Reeb vector field is used as a smooth map of time and initial value.

## Main definitions and results

* `exists_smooth_flow`: in a normed space the solutions `α(t, x)` for small `t` depend smoothly on `(t, x)`; the
  proof solves `c = x + t ∫₀ˢ f(c)` for `c ∈ C([-2, 2])` by the inverse function theorem.
* `Joins X t p q`: an integral curve of `X` leads from `p` to `q` in time `t`, `t ∈ ℝ`; `fl X (t, p)`: the flow.
* **`fl_good`**: along an integral curve `c : ℝ → Q` the flow is defined and smooth near `(t, c(0))` for all `t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

/-! ### Solutions for small times in a normed space -/

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The interval `[-2, 2]`. -/
abbrev II : Type := Icc (-2 : ℝ) 2

/-- The projection of `ℝ` onto `[-2, 2]`. -/
def pr (s : ℝ) : II := projIcc (-2) 2 (by norm_num) s

theorem continuous_pr : Continuous pr :=
  continuous_projIcc (h := by norm_num)

theorem pr_of_mem {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) : pr s = ⟨s, hs⟩ := projIcc_of_mem _ hs

/-- `h ↦ (s ↦ ∫₀ˢ h)` on `C([-2, 2], V)`. -/
def prim : C(II, V) →L[ℝ] C(II, V) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun s => ∫ r in (0 : ℝ)..s, h (pr r),
        (intervalIntegral.continuous_primitive (fun a b =>
          (h.continuous.comp continuous_pr).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
      map_add' := fun h h' => by
        ext s
        exact intervalIntegral.integral_add ((h.continuous.comp continuous_pr).intervalIntegrable _ _)
          ((h'.continuous.comp continuous_pr).intervalIntegrable _ _)
      map_smul' := fun c h => by
        ext s
        exact intervalIntegral.integral_smul c fun r => h (pr r) } 2 fun h => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (C := ‖h‖)
      (f := fun r => h (pr r)) fun r _ => h.norm_coe_le_norm _
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [sub_zero]; exact abs_le.2 s.2

theorem hasDerivAt_prim (h : C(II, V)) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, h (pr r)) (h (pr s)) s :=
  intervalIntegral.integral_hasDerivAt_right ((h.continuous.comp continuous_pr).intervalIntegrable _ _)
    ((h.continuous.comp continuous_pr).stronglyMeasurableAtFilter _ _)
    (h.continuous.comp continuous_pr).continuousAt

/-- **Solutions depend smoothly on time and initial value**, for small times. -/
theorem exists_smooth_flow {U : Set V} (hU : IsOpen U) {f : V → V} (hf : ContDiffOn ℝ ∞ f U) {x₀ : V}
    (hx₀ : x₀ ∈ U) : ∃ α : ℝ × V → V, ∃ δ > 0, ∃ N ∈ 𝓝 x₀, N ⊆ U ∧ (∀ x ∈ N, α (0, x) = x) ∧
      (∀ t ∈ Ioo (-δ) δ, ∀ x ∈ N, ContDiffAt ℝ ∞ α (t, x)) ∧
      ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ N, ∃ y : ℝ → V, ∃ ε > 0, y 0 = x ∧ y t = α (t, x) ∧
        ∀ u ∈ Ioo (-(|t| + ε)) (|t| + ε), y u ∈ U ∧ HasDerivAt y (f (y u)) u := by
  let kst : V →L[ℝ] C(II, V) := ContinuousLinearMap.const ℝ II
  let G : C(II, V) → C(II, V) := fun c => prim (superpose f c)
  let Φ : (ℝ × V) × C(II, V) → (ℝ × V) × C(II, V) := fun z =>
    (z.1, z.2 - kst z.1.2 - z.1.1 • G z.2)
  let O : Set ((ℝ × V) × C(II, V)) := univ ×ˢ valuedIn II U
  have hO : IsOpen O := isOpen_univ.prod (isOpen_valuedIn hU)
  have hG : ContDiffOn ℝ ∞ G (valuedIn II U) := prim.contDiff.comp_contDiffOn (contDiffOn_superpose hU hf)
  have hΦ : ContDiffOn ℝ ∞ Φ O := by
    have h1 : ContDiffOn ℝ ∞ (fun z : (ℝ × V) × C(II, V) => G z.2) O :=
      hG.comp contDiff_snd.contDiffOn fun z hz => hz.2
    exact contDiff_fst.contDiffOn.prodMk ((contDiff_snd.sub (kst.contDiff.comp
      (contDiff_snd.comp contDiff_fst))).contDiffOn.sub ((contDiff_fst.comp contDiff_fst).contDiffOn.smul h1))
  let c₀ : C(II, V) := kst x₀
  let z₀ : (ℝ × V) × C(II, V) := ((0, x₀), c₀)
  have hc₀ : c₀ ∈ valuedIn II U := fun _ => hx₀
  have hz₀ : z₀ ∈ O := ⟨mem_univ _, hc₀⟩
  let L : ℝ × V →L[ℝ] C(II, V) := kst.comp (ContinuousLinearMap.snd ℝ ℝ V) +
    (ContinuousLinearMap.fst ℝ ℝ V).smulRight (G c₀)
  let e : ((ℝ × V) × C(II, V)) ≃L[ℝ] (ℝ × V) × C(II, V) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _ - L.comp (ContinuousLinearMap.fst ℝ _ _)))
    ((ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _ + L.comp (ContinuousLinearMap.fst ℝ _ _)))
    (fun z => Prod.ext rfl (sub_add_cancel _ _)) (fun z => Prod.ext rfl (add_sub_cancel_right _ _))
  have hder : HasFDerivAt Φ (e : (ℝ × V) × C(II, V) →L[ℝ] (ℝ × V) × C(II, V)) z₀ := by
    have h1 : HasFDerivAt G (fderiv ℝ G c₀) c₀ :=
      ((hG.contDiffAt ((isOpen_valuedIn hU).mem_nhds hc₀)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : (ℝ × V) × C(II, V) => G z.2)
        ((fderiv ℝ G c₀).comp (ContinuousLinearMap.snd ℝ _ _)) z₀ :=
      HasFDerivAt.comp (g := G) (f := Prod.snd) z₀ h1 hasFDerivAt_snd
    have h3 : HasFDerivAt (fun z : (ℝ × V) × C(II, V) => z.1.1)
        ((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.fst ℝ _ _)) z₀ :=
      HasFDerivAt.comp (g := Prod.fst) (f := Prod.fst) z₀ hasFDerivAt_fst hasFDerivAt_fst
    have h4 : HasFDerivAt (fun z : (ℝ × V) × C(II, V) => z.2 - kst z.1.2)
        (ContinuousLinearMap.snd ℝ _ _ - kst.comp ((ContinuousLinearMap.snd ℝ ℝ V).comp
          (ContinuousLinearMap.fst ℝ _ _))) z₀ :=
      (ContinuousLinearMap.snd ℝ _ _ - kst.comp ((ContinuousLinearMap.snd ℝ ℝ V).comp
          (ContinuousLinearMap.fst ℝ _ _))).hasFDerivAt
    refine (hasFDerivAt_fst.prodMk (h4.sub (h3.smul h2))).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    refine Prod.ext rfl ?_
    change z.2 - kst z.1.2 - ((0 : ℝ) • fderiv ℝ G c₀ z.2 + z.1.1 • G c₀) = z.2 - (kst z.1.2 + z.1.1 • G c₀)
    rw [zero_smul, zero_add, sub_sub]
  have hat : ContDiffAt ℝ ∞ Φ z₀ := hΦ.contDiffAt (hO.mem_nhds hz₀)
  let P := hat.toOpenPartialHomeomorph Φ hder (by simp)
  have hPc : ∀ z, P z = Φ z := fun z =>
    congrFun (ContDiffAt.toOpenPartialHomeomorph_coe hat hder (by simp)) z
  have hP0 : z₀ ∈ P.source := hat.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hΦ0 : Φ z₀ = ((0, x₀), 0) := by
    refine Prod.ext rfl ?_
    change c₀ - kst x₀ - (0 : ℝ) • G c₀ = 0
    rw [zero_smul, sub_zero, sub_self]
  let R : Set ((ℝ × V) × C(II, V)) := {z | z ∈ O ∧
    fderiv ℝ Φ z ∈ range ((↑) : (((ℝ × V) × C(II, V)) ≃L[ℝ] (ℝ × V) × C(II, V)) → _)}
  have hR : R ∈ 𝓝 z₀ := by
    refine Filter.inter_mem (hO.mem_nhds hz₀) ?_
    have h1 : ContinuousAt (fderiv ℝ Φ) z₀ := (hat.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : range ((↑) : (((ℝ × V) × C(II, V)) ≃L[ℝ] (ℝ × V) × C(II, V)) → _) ∈ 𝓝 (fderiv ℝ Φ z₀) := by
      rw [hder.fderiv]; exact ContinuousLinearEquiv.nhds e
    exact h1 h2
  have hy₀ : ((0, x₀), (0 : C(II, V))) ∈ P.target := by
    rw [← hΦ0, ← hPc]; exact P.map_source hP0
  have hsy₀ : P.symm ((0, x₀), 0) = z₀ := by rw [← hΦ0, ← hPc]; exact P.left_inv hP0
  let j : ℝ × V → (ℝ × V) × C(II, V) := fun a => (a, 0)
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hS : ∀ᶠ a in 𝓝 ((0 : ℝ), x₀), j a ∈ P.target ∧ P.symm (j a) ∈ R := by
    refine (hj.continuous.continuousAt.eventually (P.open_target.mem_nhds hy₀)).and ?_
    have h1 : Tendsto (fun a => P.symm (j a)) (𝓝 (0, x₀)) (𝓝 z₀) := by
      have h2 : Tendsto P.symm (𝓝 (j (0, x₀))) (𝓝 (P.symm (j (0, x₀)))) := P.continuousAt_symm hy₀
      rw [show P.symm (j (0, x₀)) = z₀ from hsy₀] at h2
      exact h2.comp hj.continuous.continuousAt
    exact h1 hR
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hS
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hS
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpa
  have hSS : ∀ t ∈ Ioo (-δ) δ, ∀ x, pb x → j (t, x) ∈ P.target ∧ P.symm (j (t, x)) ∈ R := fun t ht x hx =>
    hab (hball (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ht)) hx
  let c : ℝ × V → C(II, V) := fun a => (P.symm (j a)).2
  have key : ∀ t ∈ Ioo (-δ) δ, ∀ x, pb x → c (t, x) ∈ valuedIn II U ∧
      c (t, x) = kst x + t • G (c (t, x)) ∧ ContDiffAt ℝ ∞ c (t, x) := fun t ht x hx => by
    obtain ⟨h1, h2⟩ := hSS t ht x hx
    have h3 := P.right_inv h1
    rw [hPc] at h3
    have h4 : (P.symm (j (t, x))).1 = (t, x) := congrArg Prod.fst h3
    have h5 : (P.symm (j (t, x))).2 - kst (P.symm (j (t, x))).1.2 -
      (P.symm (j (t, x))).1.1 • G (P.symm (j (t, x))).2 = 0 := congrArg Prod.snd h3
    rw [h4, sub_sub, sub_eq_zero] at h5
    refine ⟨h2.1.2, h5, ?_⟩
    obtain ⟨e', he'⟩ := h2.2
    have h6 : ContDiffAt ℝ ∞ Φ (P.symm (j (t, x))) := hΦ.contDiffAt (hO.mem_nhds h2.1)
    have h7 : HasFDerivAt P (e' : (ℝ × V) × C(II, V) →L[ℝ] (ℝ × V) × C(II, V)) (P.symm (j (t, x))) := by
      rw [show (P : _ → _) = Φ from funext hPc, he']
      exact (h6.differentiableAt (by simp)).hasFDerivAt
    have h8 := P.contDiffAt_symm h1 h7 (by rw [show (P : _ → _) = Φ from funext hPc]; exact h6)
    exact contDiff_snd.contDiffAt.comp _ (h8.comp (t, x) hj.contDiffAt)
  let ev : C(II, V) →L[ℝ] V := ContinuousMap.evalCLM ℝ (pr 1)
  have hx₀' : x₀ ∈ interior {x | pb x} := mem_interior_iff_mem_nhds.2 hpb
  -- the solution curves
  have curve : ∀ t ∈ Ioo (-δ) δ, t ≠ 0 → ∀ x, pb x → ∃ y : ℝ → V, y 0 = x ∧ y t = ev (c (t, x)) ∧
      ∀ u ∈ Ioo (-(|t| + |t|)) (|t| + |t|), y u ∈ U ∧ HasDerivAt y (f (y u)) u := fun t ht ht0 x hx => by
    obtain ⟨h1, h2, -⟩ := key t ht x hx
    set d := c (t, x) with hd
    have h3 : ∀ s : II, d s = x + t • ∫ r in (0 : ℝ)..s, superpose f d (pr r) := fun s =>
      congrArg (fun h : C(II, V) => h s) h2
    have h4 : ∀ s, superpose f d s = f (d s) := superpose_apply hU hf.continuousOn h1
    let y : ℝ → V := fun u => x + t • ∫ r in (0 : ℝ)..(u / t), superpose f d (pr r)
    have h5 : ∀ u ∈ Icc (-(|t| + |t|)) (|t| + |t|), y u = d (pr (u / t)) := fun u hu => by
      have h6 : u / t ∈ Icc (-2 : ℝ) 2 := by
        refine abs_le.1 ?_
        rw [abs_div, div_le_iff₀ (abs_pos.2 ht0), two_mul]; exact abs_le.2 hu
      rw [pr_of_mem h6, h3]
    refine ⟨y, by simp [y], ?_, fun u hu => ?_⟩
    · rw [h5 t ⟨by linarith [neg_abs_le t, abs_nonneg t], by linarith [le_abs_self t, abs_nonneg t]⟩,
        div_self ht0]; rfl
    · have h6 := h5 u ⟨hu.1.le, hu.2.le⟩
      refine ⟨by rw [h6]; exact h1 _, ?_⟩
      have h7 := (HasDerivAt.scomp u (hasDerivAt_prim (superpose f d) (u / t))
        ((hasDerivAt_id u).div_const t)).const_smul t |>.const_add x
      refine h7.congr_deriv ?_
      rw [h6, h4, smul_smul, mul_one_div_cancel ht0, one_smul]
  refine ⟨fun a => ev (c a), δ, hδ, {x | pb x ∧ x ∈ U}, Filter.inter_mem hpb (hU.mem_nhds hx₀),
    fun x hx => hx.2, fun x hx => ?_, fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · have h1 := (key 0 ⟨by linarith, hδ⟩ x hx.1).2.1
    rw [zero_smul, add_zero] at h1
    change ev (c (0, x)) = x
    rw [h1]; rfl
  · exact ev.contDiff.contDiffAt.comp _ (key t ht x hx.1).2.2
  · by_cases ht0 : t = 0
    · subst ht0
      obtain ⟨y, h1, -, h3⟩ := curve (δ / 2) ⟨by linarith, by linarith⟩ (by positivity) x hx.1
      refine ⟨y, δ / 2, by positivity, h1, ?_, fun u hu => h3 u ?_⟩
      · have h1' := (key 0 ⟨by linarith, hδ⟩ x hx.1).2.1
        rw [zero_smul, add_zero] at h1'
        change y 0 = ev (c (0, x))
        rw [h1', h1]; rfl
      · have : |δ / 2| = δ / 2 := abs_of_pos (by positivity)
        rw [abs_zero, zero_add] at hu
        rw [this]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · obtain ⟨y, h1, h2, h3⟩ := curve t ht ht0 x hx.1
      exact ⟨y, |t|, abs_pos.2 ht0, h1, h2, h3⟩

end Normed

/-! ### The flow on a manifold, for positive and negative times -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : VField E Q}

/-- **An integral curve of `X` leads from `p` to `q` in time `t`**, `t` of any sign. -/
def Joins (X : VField E Q) (t : ℝ) (p q : Q) : Prop :=
  ∃ (c : ℝ → Q) (a b : ℝ), a < 0 ∧ 0 < b ∧ t ∈ Ioo a b ∧ IsCurveOn X c (Ioo a b) ∧ c 0 = p ∧ c t = q

variable [T2Space Q]

theorem Joins.unique (hX : IsSmoothField X) {t : ℝ} {p q q' : Q} (h : Joins X t p q)
    (h' : Joins X t p q') : q = q' := by
  obtain ⟨c, a, b, ha, hb, ht, hc, h0, h1⟩ := h
  obtain ⟨c', a', b', ha', hb', ht', hc', h0', h1'⟩ := h'
  have := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓘(ℝ, E)) (t₀ := 0)
    (a := max a a') (b := min b b') ⟨max_lt ha ha', lt_min hb hb'⟩
    (hX.section.of_le (by norm_cast)) (hc.mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)))
    (hc'.mono (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _))) (h0.trans h0'.symm) (x := t)
    ⟨max_lt ht.1 ht'.1, lt_min ht.2 ht'.2⟩
  rw [← h1, ← h1', this]

theorem Joins.trans (hX : IsSmoothField X) {s t : ℝ} {p q r : Q} (h : Joins X s p q)
    (h' : Joins X t q r) : Joins X (s + t) p r := by
  obtain ⟨c, a, b, ha, hb, hs, hc, h0, h1⟩ := h
  obtain ⟨c', a', b', ha', hb', ht, hc', h0', h1'⟩ := h'
  have h2 : IsCurveOn X (fun u => c' (u - s)) (Ioo (s + a') (s + b')) := by
    have := (isMIntegralCurveOn_comp_sub (I := 𝓘(ℝ, E)) (γ := c') (v := X) (dt := s)
      (s := Ioo a' b')).2 hc'
    exact this.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hv := hX.section.of_le (m := 1) (by norm_cast)
  have hmem : s ∈ Ioo a b ∩ Ioo (s + a') (s + b') := ⟨hs, ⟨by linarith, by linarith⟩⟩
  have he : c s = (fun u => c' (u - s)) s := by simp [h1, h0']
  have h3 := isMIntegralCurveOn_piecewise (I := 𝓘(ℝ, E)) hv hc h2 hmem he
  have h4 := eqOn_piecewise_of_isMIntegralCurveOn_Ioo (I := 𝓘(ℝ, E)) hv hc h2 hmem he
  refine ⟨_, min a (s + a'), max b (s + b'), min_lt_of_left_lt ha, lt_max_of_lt_left hb,
    ⟨min_lt_of_right_lt (by linarith [ht.1]), lt_max_of_lt_right (by linarith [ht.2])⟩,
    h3.mono fun u hu => ?_, ?_, ?_⟩
  · by_cases h5 : u ∈ Ioo a b
    · exact Or.inl h5
    · refine Or.inr ?_
      rcases lt_or_ge a u with h6 | h6
      · have h7 : b ≤ u := not_lt.1 fun h7 => h5 ⟨h6, h7⟩
        refine ⟨by linarith [hs.2], (lt_max_iff.1 hu.2).resolve_left (not_lt.2 h7)⟩
      · exact ⟨(min_lt_iff.1 hu.1).resolve_left (not_lt.2 h6), by linarith [hs.1]⟩
  · rw [piecewise, if_pos ⟨ha, hb⟩, h0]
  · rw [h4 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    change c' (s + t - s) = r
    rw [add_sub_cancel_left, h1']

open Classical in
/-- **The flow** `(t, p) ↦ φ_t(p)`; where it is not defined the value is `p`. -/
def fl (X : VField E Q) (z : ℝ × Q) : Q := if h : ∃ q, Joins X z.1 z.2 q then h.choose else z.2

theorem Joins.fl_eq (hX : IsSmoothField X) {t : ℝ} {p q : Q} (h : Joins X t p q) : fl X (t, p) = q := by
  have h' : ∃ q, Joins X t p q := ⟨q, h⟩
  rw [fl, dif_pos h']
  exact h'.choose_spec.unique hX h

/-- The derivative of the flow in time is `X`. -/
theorem Joins.hasMFDerivAt (hX : IsSmoothField X) {t : ℝ} {p q : Q} (h : Joins X t p q) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => fl X (u, p)) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X q : E)) := by
  obtain ⟨c, a, b, ha, hb, ht, hc, h0, h1⟩ := h
  have h2 := (hc t ht).hasMFDerivAt (Ioo_mem_nhds ht.1 ht.2)
  rw [← h1]
  refine HasMFDerivAt.congr_of_eventuallyEq h2 ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact Joins.fl_eq hX ⟨c, a, b, ha, hb, hu, hc, h0, rfl⟩

/-- The flow is defined and smooth near `z`. -/
def FlGood (X : VField E Q) (z : ℝ × Q) : Prop := ∀ᶠ y in 𝓝 z, Joins X y.1 y.2 (fl X y) ∧
  ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fl X) y

theorem FlGood.trans (hX : IsSmoothField X) {t s : ℝ} {p : Q} (h : FlGood X (t, p))
    (h' : FlGood X (s, fl X (t, p))) : FlGood X (t + s, p) := by
  let i : ℝ × Q → ℝ × Q := fun z => (t, z.2)
  let m : ℝ × Q → ℝ × Q := fun z => (z.1 - t, fl X (t, z.2))
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ i :=
    contMDiff_const.prodMk contMDiff_snd
  have hi0 : Tendsto i (𝓝 (t + s, p)) (𝓝 (t, p)) := hi.continuous.continuousAt
  have hm : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fl X) (i z) →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ m z := fun z hz => by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Q => z.1 - t) z :=
      ((contDiff_id.sub contDiff_const).contMDiff (f := fun u : ℝ => u - t)).contMDiffAt.comp z
        contMDiffAt_fst
    exact h1.prodMk (hz.comp z hi.contMDiffAt)
  have hm0 : Tendsto m (𝓝 (t + s, p)) (𝓝 (s, fl X (t, p))) := by
    have h1 := (hm (t + s, p) h.self_of_nhds.2).continuousAt.tendsto
    have h2 : m (t + s, p) = (s, fl X (t, p)) := Prod.ext (add_sub_cancel_left _ _) rfl
    rwa [h2] at h1
  have h1 : ∀ᶠ z in 𝓝 (t + s, p), Joins X z.1 z.2 (fl X (m z)) := by
    filter_upwards [hi0.eventually h, hm0.eventually h'] with z h1 h2
    have h3 := h1.1.trans hX h2.1
    rwa [show t + (z.1 - t) = z.1 by ring] at h3
  have h2 : ∀ᶠ z in 𝓝 (t + s, p), fl X z = fl X (m z) := h1.mono fun z hz => hz.fl_eq hX
  filter_upwards [hi0.eventually h, hm0.eventually h', h1, eventually_eventually_nhds.2 h2] with z a1 a2 a3 a4
  refine ⟨by rw [a4.self_of_nhds]; exact a3, ?_⟩
  exact ContMDiffAt.congr_of_eventuallyEq (a2.2.comp z (hm z a1.2)) a4

variable [CompleteSpace E]

/-- For small times the flow is smooth. -/
theorem exists_flGood (hX : IsSmoothField X) (p₀ : Q) :
    ∃ δ > 0, ∀ᶠ p in 𝓝 p₀, ∀ t : ℝ, |t| < δ → FlGood X (t, p) := by
  set χ := extChartAt 𝓘(ℝ, E) p₀
  obtain ⟨α, δ, hδ, N, hN, hNU, h0, h1, h2⟩ := exists_smooth_flow (isOpen_extChartAt_target p₀) (hX p₀)
    (mem_extChartAt_target (I := 𝓘(ℝ, E)) p₀)
  let θ : ℝ × Q → Q := fun z => χ.symm (α (z.1, χ z.2))
  let N' : Set Q := (chartAt E p₀).source ∩ χ ⁻¹' interior N
  have hN' : IsOpen N' := by
    have := (continuousOn_extChartAt (I := 𝓘(ℝ, E)) p₀).isOpen_inter_preimage
      (isOpen_extChartAt_source p₀) (isOpen_interior (s := N))
    rwa [extChartAt_source] at this
  have hp₀ : p₀ ∈ N' := ⟨mem_chart_source E p₀, mem_interior_iff_mem_nhds.2 hN⟩
  have hJ : ∀ t ∈ Ioo (-δ) δ, ∀ p ∈ N', Joins X t p (θ (t, p)) := fun t ht p hp => by
    obtain ⟨y, ε, hε, a1, a2, a3⟩ := h2 t ht _ (interior_subset hp.2)
    have := abs_nonneg t
    refine ⟨fun u => χ.symm (y u), -(|t| + ε), |t| + ε, by linarith, by linarith,
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, isCurveOn_of_chart a3, ?_, ?_⟩
    · change χ.symm (y 0) = p
      rw [a1]; exact symm_extChartAt hp.1
    · change χ.symm (y t) = _
      rw [a2]
  have hθ : ∀ t ∈ Ioo (-δ) δ, ∀ p ∈ N', ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ θ (t, p) :=
      fun t ht p hp => by
    have hN1 := interior_subset hp.2
    have b1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × Q => χ z.2) (t, p) :=
      (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hp.1).comp (t, p) contMDiffAt_snd
    have b2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞ (fun z : ℝ × Q => (z.1, χ z.2)) (t, p) :=
      contMDiffAt_fst.prodMk_space b1
    have b3 := (h1 t ht _ hN1).contMDiffAt.comp (t, p) b2
    have b4 : α (t, χ p) ∈ χ.target := by
      obtain ⟨y, ε, hε, a1, a2, a3⟩ := h2 t ht _ hN1
      rw [← a2]
      exact (a3 t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).1
    exact ((contMDiffOn_extChartAt_symm p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds b4)).comp (t, p) b3
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hN'.mem_nhds hp₀] with p hp t ht
  have hnear : ∀ᶠ z in 𝓝 (t, p), z.1 ∈ Ioo (-δ) δ ∧ z.2 ∈ N' :=
    (isOpen_Ioo.prod hN').mem_nhds ⟨abs_lt.1 ht, hp⟩
  have heq : ∀ᶠ z in 𝓝 (t, p), fl X z = θ z := hnear.mono fun z hz => (hJ _ hz.1 _ hz.2).fl_eq hX
  filter_upwards [hnear, eventually_eventually_nhds.2 heq] with z hz h3
  refine ⟨by rw [h3.self_of_nhds]; exact hJ _ hz.1 _ hz.2, ?_⟩
  exact ContMDiffAt.congr_of_eventuallyEq (hθ _ hz.1 _ hz.2) h3

variable {c : ℝ → Q}

/-- An integral curve on `ℝ`. -/
theorem joins_curve (hc : IsCurveOn X c univ) (s t : ℝ) : Joins X t (c s) (c (s + t)) := by
  have h1 := (isMIntegralCurveOn_comp_add (I := 𝓘(ℝ, E)) (γ := c) (v := X) (dt := s) (s := univ)).2 hc
  refine ⟨fun u => c (u + s), -(|t| + 1), |t| + 1, by linarith [abs_nonneg t], by linarith [abs_nonneg t],
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, h1.mono fun u _ => mem_univ _, ?_, ?_⟩
  · change c (0 + s) = c s; rw [zero_add]
  · change c (t + s) = _; rw [add_comm]

theorem fl_curve (hX : IsSmoothField X) (hc : IsCurveOn X c univ) (s t : ℝ) :
    fl X (t, c s) = c (s + t) := (joins_curve hc s t).fl_eq hX

/-- **Along an integral curve on `ℝ` the flow is defined and smooth for all times.** -/
theorem fl_good (hX : IsSmoothField X) (hc : IsCurveOn X c univ) (t : ℝ) : FlGood X (t, c 0) := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t =>
    (hc.continuousWithinAt (mem_univ t)).continuousAt univ_mem
  let G : Set ℝ := {t | FlGood X (t, c 0)}
  have hloc : ∀ t₁ : ℝ, ∀ᶠ s in 𝓝 t₁, ∀ᶠ s' in 𝓝 t₁, FlGood X (s, c 0) → FlGood X (s', c 0) := fun t₁ => by
    obtain ⟨δ, hδ, h1⟩ := exists_flGood hX (c t₁)
    filter_upwards [hcc.continuousAt.eventually h1, Metric.ball_mem_nhds t₁ (half_pos hδ)] with s h2 h3
    filter_upwards [Metric.ball_mem_nhds t₁ (half_pos hδ)] with s' h4 h5
    have h6 : FlGood X (s' - s, fl X (s, c 0)) := by
      rw [fl_curve hX hc, zero_add]
      refine h2 _ ?_
      have := dist_triangle_right s' s t₁
      rw [Real.dist_eq] at this
      linarith [Metric.mem_ball.1 h3, Metric.mem_ball.1 h4]
    have h7 := h5.trans hX h6
    rwa [add_sub_cancel] at h7
  have hclopen : IsClopen G := by
    constructor
    · refine isClosed_of_closure_subset fun t₁ ht₁ => ?_
      obtain ⟨s, h1, h2⟩ := (mem_closure_iff_frequently.1 ht₁).and_eventually (hloc t₁) |>.exists
      exact h2.self_of_nhds h1
    · refine isOpen_iff_mem_nhds.2 fun t₁ ht₁ => ?_
      exact (hloc t₁).self_of_nhds.mono fun s' h => h ht₁
  have h0 : (0 : ℝ) ∈ G := by
    obtain ⟨δ, hδ, h1⟩ := exists_flGood hX (c 0)
    exact h1.self_of_nhds 0 (by rwa [abs_zero])
  have h1 : t ∈ G := by rw [hclopen.eq_univ ⟨0, h0⟩]; exact mem_univ t
  exact h1

end Flow

end SFT
