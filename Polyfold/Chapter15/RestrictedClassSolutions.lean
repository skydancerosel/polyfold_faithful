import Polyfold.Chapter15.RelativeParametric
import Polyfold.Chapter12.ReflexiveCompactnessEp

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021): the compactness part of the
perturbation theory: §5.2 and §12.4 (Definition 12.4.3, reflexive local compactness;
Theorems 5.2.8 and 12.4.6), and the compactness (15.2) in the proof of Theorem 15.3.7, p. 696.

# The solutions of `f(x) ∈ θ · Λ`, `θ ∈ Θ`

## The text, paraphrased

In the proof of Theorem 15.3.7 the solution sets of `(f, Λ_t)` stay in a given neighbourhood of
the solution set at `t = 0` for small `t`; the compactness comes from a set `U` on which
`N(f(x)) ≤ 1` has compact orbit closure.  Theorem 12.4.6 constructs such sets from the reflexive
local compactness of Definition 12.4.3.

## What is formalized (namespace `Polyfold.SBLocalization`)

* `scaledSol f Θ Λ`: the set of all `x` with `f(x) = θ e` for some `θ ∈ Θ` and `e ∈ W_x`,
  `Λ(e) > 0`.  `Θ = {1}` is `supp(Λ ∘ f)`; `Θ = [0, 1]` contains all solutions for the
  multisections `θ Λ`, `0 ≤ θ ≤ 1` (the family used in a cobordism from `Λ` to the trivial
  multisection).
* `isClosed_paramSec_eq`: `{(τ, y) | f(y) = Σ_j τ_j S_j(y)}` is closed for sc⁺-sections `S_j`.
* **`exists_nhds_notMem_scaledSol`**: for compact `Θ`, if `z ∉ scaledSol f Θ Λ₀` then a
  neighbourhood of `z` is free of points of `scaledSol f Θ (Λ₀ ⊕ Λ_t)` for all small `t`.  Hence
  `isClosed_scaledSol`.
* **`exists_nhds_scaledSol_subset_compact`**: with reflexive local compactness and a reflexive
  auxiliary norm, near every point the sets `scaledSol f [0, 1] (Λ₀ ⊕ Λ_t)` for small `t` lie in
  one compact set inside a prescribed open set.  No bound on `N(Λ₀)` is needed: the auxiliary norm
  is divided by a local bound.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold

variable {A : SEP.{u}}

/-- **The solutions of `f(x) ∈ θ Λ` with `θ ∈ Θ`**: `f(x) = θ e` with `e ∈ W_x`, `Λ(e) > 0`. -/
def scaledSol (f : A.Obj → A.W) (Θ : Set ℝ) (Λ : A.W → ℚ≥0) : Set A.Obj :=
  {x | ∃ θ ∈ Θ, ∃ e : A.P ⁻¹' {x}, 0 < Λ e ∧ f x = ((θ • e : A.P ⁻¹' {x}) : A.W)}

/-- `Θ = {1}` gives `supp(Λ ∘ f)`. -/
theorem mem_scaledSol_one {f : A.Obj → A.W} (hf : IsSection A.P f) {Λ : A.W → ℚ≥0} {x : A.Obj} :
    x ∈ scaledSol f {1} Λ ↔ 0 < Λ (f x) := by
  constructor
  · rintro ⟨θ, rfl, e, he, h⟩
    rw [one_smul] at h
    rw [h]; exact he
  · intro h
    exact ⟨1, rfl, ⟨f x, hf x⟩, h, by rw [one_smul]⟩

theorem scaledSol_mono {f : A.Obj → A.W} {Θ Θ' : Set ℝ} (h : Θ ⊆ Θ') (Λ : A.W → ℚ≥0) :
    scaledSol f Θ Λ ⊆ scaledSol f Θ' Λ := fun _ ⟨θ, hθ, e, he⟩ => ⟨θ, h hθ, e, he⟩

/-- Only the values of `Λ` over `x` matter. -/
theorem mem_scaledSol_congr {f : A.Obj → A.W} {Θ : Set ℝ} {Λ Λ' : A.W → ℚ≥0} {x : A.Obj}
    (h : ∀ w, A.P w = x → Λ w = Λ' w) : x ∈ scaledSol f Θ Λ ↔ x ∈ scaledSol f Θ Λ' := by
  constructor
  · rintro ⟨θ, hθ, e, he, hx⟩
    exact ⟨θ, hθ, e, by rw [← h e e.2]; exact he, hx⟩
  · rintro ⟨θ, hθ, e, he, hx⟩
    exact ⟨θ, hθ, e, by rw [h e e.2]; exact he, hx⟩

/-- A local representation of `Λ` near `x` describes `scaledSol` at `x`. -/
theorem IsLocalRepOn.mem_scaledSol_iff {f : A.Obj → A.W} {Θ : Set ℝ} {Λ : A.W → ℚ≥0}
    {O : Set A.Obj} {k : ℕ} {s : Fin k → A.Obj → A.W} {σ : Fin k → ℚ≥0}
    (h : IsLocalRepOn A Λ O s σ) (hs : ∀ i, IsSection A.P (s i)) {x : A.Obj} (hx : x ∈ O) :
    x ∈ scaledSol f Θ Λ ↔
      ∃ θ ∈ Θ, ∃ i, f x = ((θ • ⟨s i x, hs i x⟩ : A.P ⁻¹' {x}) : A.W) := by
  constructor
  · rintro ⟨θ, hθ, e, he, hfx⟩
    have hm : (e : A.W) ∈ suppAt Λ x := ⟨e.2, he⟩
    rw [h.suppAt_eq hx] at hm
    obtain ⟨i, hi⟩ := hm
    refine ⟨θ, hθ, i, ?_⟩
    rw [hfx, show e = ⟨s i x, hs i x⟩ from Subtype.ext hi.symm]
  · rintro ⟨θ, hθ, i, hfx⟩
    have hm : s i x ∈ suppAt Λ x := by rw [h.suppAt_eq hx]; exact ⟨i, rfl⟩
    exact ⟨θ, hθ, ⟨s i x, hs i x⟩, hm.2, hfx⟩

/-! ### A closed set of solutions with parameters -/

/-- **`{(τ, y) ∈ ℝ^m × O | f(y) = Σ_j τ_j S_j(y)}` is closed** for an sc-Fredholm section `f` with
tame germ data and sc⁺-sections `S_j` on `O` (Theorem 3.1.21: the section
`(τ, y) ↦ f(y) − Σ_j τ_j S_j(y)` is sc-smooth). -/
theorem isClosed_paramSec_eq {f : A.Obj → A.W} (hft : A.B.IsScFredholmSectionTame f)
    {O : Set A.Obj} (hO : IsOpen O) [Nonempty O] {m : ℕ} {S : Fin m → A.Obj → A.W}
    (hS : ∀ j, IsSection A.P (S j)) (hSp : ∀ j, IsScPlusSectionOn A (S j) O) :
    IsClosed {q : (Fin m → ℝ) × O | f q.2 = paramSec S q.1 q.2} := by
  have := A.X.PObj.paracompactSpace_subtype O
  have := paracompactSpace_pullbackSpace (f := (Subtype.val : O → A.Obj))
    (A.X.PObj.restrictOpen hO) A.B
  have := MPolyfold.paracompactSpace_prod (rnPolyfold m) (A.X.PObj.restrictOpen hO)
  have := paracompactSpace_pullbackSpace (f := (Prod.snd : (Fin m → ℝ) × O → O))
    ((rnPolyfold m).prod (A.X.PObj.restrictOpen hO)) (A.B.restrictOpen hO)
  have h0 : IsScPlusSectionOn A (fiberZero A.P) O := isScPlusSectionOn_fiberZero hO
  have h0s : IsSection A.P (fiberZero A.P) := fun y => (0 : A.P ⁻¹' {y}).2
  have hgO := isScFredholmSectionTame_subRestrict hO hft h0
  have htp : ∀ j, (A.B.restrictOpen hO).IsScPlusSection (negRestrict (O := O) (S j)) :=
    fun j => isScPlusSection_negRestrict hO (hSp j)
  have hcl := isClosed_solutionSet (theorem_3_1_21_tame hgO htp).isScSmooth
  convert hcl using 1
  ext ⟨τ, p⟩
  have hadd : Polyfold.sectionAdd A.P (fiberZero A.P) (paramSec S τ) p = paramSec S τ p := by
    rw [sectionAdd_apply h0s (isSection_paramSec S τ)]
    have : (⟨fiberZero A.P (p : A.Obj), h0s p⟩ : A.P ⁻¹' {(p : A.Obj)}) = 0 := Subtype.ext rfl
    rw [this, zero_add]
  change f p = paramSec S τ p ↔ IsZeroAt _ (paramSection _ _ _ _) (τ, p)
  rw [isZeroAt_paramSection_iff]
  change _ ↔ IsZeroAt _ (paramSlice _ _ _ _ τ) p
  rw [paramSlice_branch_eq_rel (O := O) hft.isScSmooth.1 h0s hS τ]
  unfold subRestrict
  rw [isZeroAt_restrictSection_iff, isZeroAt_subSec_iff hft.isScSmooth.1
    (fun y _ => h0s.sectionAdd (isSection_paramSec _ τ) y) p.2, hadd]

/-! ### The branches `θ (s⁰ + Σ_j t_j s_j)` -/

/-- The parameters `(θ, θ t)`. -/
def scaleParam {ℓ : ℕ} (θ : ℝ) (t : Fin ℓ → ℝ) : Fin (1 + ℓ) → ℝ :=
  Fin.append (fun _ : Fin 1 => θ) (θ • t)

theorem continuous_scaleParam {ℓ : ℕ} :
    Continuous fun q : ℝ × (Fin ℓ → ℝ) => scaleParam q.1 q.2 := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [scaleParam, Fin.append_left]
    exact continuous_fst
  · simp only [scaleParam, Fin.append_right, Pi.smul_apply, smul_eq_mul]
    exact continuous_fst.mul ((continuous_apply i).comp continuous_snd)

theorem abs_scaleParam_le {ℓ : ℕ} {θ : ℝ} {t : Fin ℓ → ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (ht : ‖t‖ ≤ 1) (j : Fin (1 + ℓ)) : |scaleParam θ t j| ≤ 1 := by
  have h1 : |θ| ≤ 1 := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [scaleParam, Fin.append_left] using h1
  · simp only [scaleParam, Fin.append_right, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) ((Real.norm_eq_abs _ ▸ norm_le_pi_norm t i).trans ht)

/-- `θ (s⁰(y) + Σ_j t_j s_j(y)) = Σ (θ, θ t)_j (s⁰, s)_j(y)`. -/
theorem smul_sectionAdd_paramSec {ℓ : ℕ} {s₀ : A.Obj → A.W} (hs₀ : IsSection A.P s₀)
    {s : Fin ℓ → A.Obj → A.W} (hs : ∀ j, IsSection A.P (s j)) (θ : ℝ) (t : Fin ℓ → ℝ)
    (y : A.Obj) :
    ((θ • ⟨Polyfold.sectionAdd A.P s₀ (paramSec s t) y, hs₀.sectionAdd (isSection_paramSec s t) y⟩ :
      A.P ⁻¹' {y}) : A.W) =
      paramSec (Fin.append (fun _ : Fin 1 => s₀) s) (scaleParam θ t) y := by
  have hS : ∀ j, IsSection A.P (Fin.append (fun _ : Fin 1 => s₀) s j) :=
    isSection_append (fun _ => hs₀) hs
  rw [paramSec_apply hS]
  congr 1
  have e : (⟨Polyfold.sectionAdd A.P s₀ (paramSec s t) y,
      hs₀.sectionAdd (isSection_paramSec s t) y⟩ : A.P ⁻¹' {y}) =
      ⟨s₀ y, hs₀ y⟩ + ∑ j, t j • ⟨s j y, hs j y⟩ := by
    refine Subtype.ext ?_
    change Polyfold.sectionAdd A.P s₀ (paramSec s t) y = _
    rw [sectionAdd_apply hs₀ (isSection_paramSec s t), paramFib hs t y]
  rw [e, smul_add, Finset.smul_sum, Fin.sum_univ_add, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [scaleParam, Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [scaleParam, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **Local data of `Λ₀ ⊕ Λ_t` near a point**: finitely many families of sc⁺-sections `S_n`
such that, for all `t` and `y` near `z`, `y ∈ scaledSol f Θ (Λ₀ ⊕ Λ_t)` means
`f(y) = Σ_j (θ, θ t)_j S_{n,j}(y)` for some `θ ∈ Θ` and `n`. -/
theorem exists_scaledSol_data {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) {ℓ : ℕ}
    {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0} (hΛ : IsLinearFamily Λ) (z : A.Obj) :
    ∃ (O : Set A.Obj) (K : ℕ) (S : Fin K → Fin (1 + ℓ) → A.Obj → A.W), IsOpen O ∧ z ∈ O ∧
      (∀ n j, IsSection A.P (S n j)) ∧ (∀ n j, IsScPlusSectionOn A (S n j) O) ∧
      ∀ (f : A.Obj → A.W) (Θ : Set ℝ) (t : Fin ℓ → ℝ), ∀ y ∈ O,
        (y ∈ scaledSol f Θ (multisectionAdd Λ₀ (Λ t)) ↔
          ∃ θ ∈ Θ, ∃ n, f y = paramSec (S n) (scaleParam θ t) y) := by
  classical
  obtain ⟨O₂, k₀, s₀', σ₀, hO₂, hzO₂, hrep₀'⟩ := hΛ₀.exists_isLocalRepOn z
  obtain ⟨O₁, k, s, σ, hO₁, hzO₁, hs, hrep₁⟩ := hΛ z
  set O := O₁ ∩ O₂ with hOdef
  have hO : IsOpen O := hO₁.inter hO₂
  set s₀ : Fin k₀ → A.Obj → A.W := fun a => extendZero O₂ (s₀' a) with hs₀def
  have hs₀ : ∀ a, IsSection A.P (s₀ a) := fun a => isSection_extendZero O₂ _
  have hrep₀ : IsLocalRepOn A Λ₀ O s₀ σ₀ := hrep₀'.extendZero.mono hO inter_subset_right
  have hrep : ∀ t, IsLocalRepOn A (Λ t) O (fun i => paramSec (s i) t) σ :=
    fun t => (hrep₁ t).mono hO inter_subset_left
  have hsp : ∀ i j, IsScPlusSectionOn A (s i j) O := fun i j =>
    (isScPlusSectionOn_of_paramSec hs hrep₁ i j).mono hO inter_subset_left
  let e := (Fintype.equivFin (Fin k₀ × Fin k)).symm
  refine ⟨O, _, fun n => Fin.append (fun _ : Fin 1 => s₀ (e n).1) (s (e n).2), hO, ⟨hzO₁, hzO₂⟩,
    fun n => isSection_append (fun _ => hs₀ _) (hs _), fun n j => ?_, fun f Θ t y hy => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact hrep₀.2.1 _
    · simp only [Fin.append_right]; exact hsp _ _
  · rw [(isLocalRepOn_multisectionAdd hO hs₀ (fun i => isSection_paramSec (s i) t) hrep₀
      (hrep t)).mem_scaledSol_iff (fun n => (hs₀ _).sectionAdd (isSection_paramSec _ t)) hy]
    refine exists_congr fun θ => and_congr_right fun _ => exists_congr fun n => ?_
    rw [smul_sectionAdd_paramSec (hs₀ _) (hs _) θ t y]

/-! ### Absence of solutions is stable -/

/-- **Points without solutions stay without solutions for small `t`** (the compactness (15.2),
p. 696, near one point): let `Θ` be compact and `z ∉ scaledSol f Θ Λ₀`.  Then there are an open
`Q ∋ z` and `ε > 0` with `Q ∩ scaledSol f Θ (Λ₀ ⊕ Λ_t) = ∅` for `‖t‖ < ε`. -/
theorem exists_nhds_notMem_scaledSol {f : A.Obj → A.W} (hft : A.B.IsScFredholmSectionTame f)
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) {ℓ : ℕ}
    {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0} (hΛ : IsLinearFamily Λ) {z : A.Obj}
    (hz : z ∉ scaledSol f Θ (multisectionAdd Λ₀ (Λ 0))) :
    ∃ Q : Set A.Obj, IsOpen Q ∧ z ∈ Q ∧ ∃ ε > (0 : ℝ), ∀ t : Fin ℓ → ℝ, ‖t‖ < ε →
      ∀ y ∈ Q, y ∉ scaledSol f Θ (multisectionAdd Λ₀ (Λ t)) := by
  classical
  obtain ⟨O, K, S, hO, hzO, hS, hSp, hiff⟩ := exists_scaledSol_data hΛ₀ hΛ z
  have : Nonempty O := ⟨⟨z, hzO⟩⟩
  set p₀ : O := ⟨z, hzO⟩
  have key : ∀ n, ∃ v ∈ 𝓝 ((0 : Fin ℓ → ℝ), p₀), ∀ θ ∈ Θ, ∀ q ∈ v,
      f (q.2 : A.Obj) ≠ paramSec (S n) (scaleParam θ q.1) q.2 := by
    intro n
    have hcl := isClosed_paramSec_eq hft hO (hS n) (hSp n)
    have hg : Continuous fun r : ℝ × ((Fin ℓ → ℝ) × O) => (scaleParam r.1 r.2.1, r.2.2) :=
      (continuous_scaleParam.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
    have hE := (hcl.preimage hg).isOpen_compl
    obtain ⟨u, v, -, hv, hΘu, hpv, huv⟩ := generalized_tube_lemma hΘ
      (isCompact_singleton (x := ((0 : Fin ℓ → ℝ), p₀))) hE (by
        rintro ⟨θ, q⟩ ⟨hθ, hq⟩ h
        have hq' : q = (0, p₀) := hq
        subst hq'
        exact hz ((hiff f Θ 0 z hzO).2 ⟨θ, hθ, n, h⟩))
    exact ⟨v, hv.mem_nhds (hpv rfl), fun θ hθ q hq h =>
      huv (show ((θ, q) : ℝ × ((Fin ℓ → ℝ) × O)) ∈ u ×ˢ v from ⟨hΘu hθ, hq⟩) h⟩
  choose v hv hvn using key
  have hv' : (⋂ n, v n) ∈ 𝓝 ((0 : Fin ℓ → ℝ), p₀) := iInter_mem.2 hv
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 hv'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨w', hw'sub, hw'o, hpw'⟩ := mem_nhds_iff.1 hw
  refine ⟨Subtype.val '' w', hO.isOpenMap_subtype_val w' hw'o, ⟨p₀, hpw', rfl⟩, ε, hε,
    fun t ht => ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hmem
  obtain ⟨θ, hθ, n, h⟩ := (hiff f Θ t p p.2).1 hmem
  exact hvn n θ hθ (t, p)
    (mem_iInter.1 (huw ⟨hball (mem_ball_zero_iff.2 ht), hw'sub hp⟩) n) h

/-- **`scaledSol f Θ Λ` is closed** for compact `Θ` and an sc⁺-multisection `Λ`. -/
theorem isClosed_scaledSol {f : A.Obj → A.W} (hft : A.B.IsScFredholmSectionTame f) {Θ : Set ℝ}
    (hΘ : IsCompact Θ) {Λ : A.W → ℚ≥0} (hΛ : IsScPlusMultisection A Λ) :
    IsClosed (scaledSol f Θ Λ) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨Q, hQ, hzQ, ε, hε, h⟩ := exists_nhds_notMem_scaledSol (Λ₀ := Λ) hft hΘ hΛ
    (isLinearFamily_zero (A := A)) (z := z) (by rw [multisectionAdd_zeroMultisection hΛ]; exact hz)
  refine ⟨Q, fun y hy => ?_, hQ, hzQ⟩
  have := h 0 (by rw [norm_zero]; exact hε) y hy
  rwa [multisectionAdd_zeroMultisection hΛ] at this

/-! ### Reflexive local compactness -/

/-- A positive multiple of a reflexive auxiliary norm is one (Definition 12.2.10). -/
theorem IsReflexiveAuxNorm_const_mul {N : A.B.One → ℝ} (hN : A.E.IsReflexiveAuxNorm N) {a : ℝ}
    (ha : 0 < a) : A.E.IsReflexiveAuxNorm fun w => a * N w :=
  EpStrongBundle.isReflexiveAuxNorm_of_mixedLscAt
    ⟨hN.isAuxNorm.const_mul ha, fun h k φ hk e => by rw [hN.map_μ h k φ hk e]⟩
    fun y => (hN.mixedLscAt y).const_mul ha.le

/-- `Σ_j t_j s_j(y)` lies in `W_{0,1}` if the `s_j(y)` do. -/
theorem paramSec_mem_oneSet {ℓ : ℕ} {s : Fin ℓ → A.Obj → A.W} (hs : ∀ j, IsSection A.P (s j))
    (t : Fin ℓ → ℝ) {y : A.Obj} (h1 : ∀ j, s j y ∈ A.B.oneSet) :
    paramSec s t y ∈ A.B.oneSet := by
  let v : Fin ℓ → A.B.oneFiber y := fun j => ⟨⟨s j y, hs j y⟩, h1 j⟩
  have hv : paramSec s t y = (((∑ j, t j • v j : A.B.oneFiber y) : A.P ⁻¹' {y}) : A.W) := by
    rw [paramSec_apply hs]
    congr 1
    rw [Submodule.coe_sum]
    rfl
  rw [hv]; exact (∑ j, t j • v j).2

/-- **The solutions for small `t` near a point lie in one compact set** (Definition 12.4.3 in the
form needed for (15.2)): let `f` have the reflexive local compactness property and let `N` be a
reflexive auxiliary norm.  For `z` in the open set `V` there are an open `Q`, `z ∈ Q ⊆ V`,
`ε > 0` and a compact `P ⊆ V` with `Q ∩ scaledSol f [0, 1] (Λ₀ ⊕ Λ_t) ⊆ P` for `‖t‖ < ε`. -/
theorem exists_nhds_scaledSol_subset_compact {f : A.Obj → A.W}
    (hlc : A.E.HasReflexiveLocalCompactnessEp f) {N : A.B.One → ℝ}
    (hN : A.E.IsReflexiveAuxNorm N) {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) {ℓ : ℕ}
    {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0} (hΛ : IsLinearFamily Λ) {z : A.Obj} {V : Set A.Obj}
    (hV : IsOpen V) (hzV : z ∈ V) :
    ∃ Q : Set A.Obj, IsOpen Q ∧ z ∈ Q ∧ Q ⊆ V ∧ ∃ ε > (0 : ℝ), ∃ P : Set A.Obj, IsCompact P ∧
      P ⊆ V ∧ ∀ t : Fin ℓ → ℝ, ‖t‖ < ε →
        Q ∩ scaledSol f (Icc 0 1) (multisectionAdd Λ₀ (Λ t)) ⊆ P := by
  classical
  have hNB : A.B.IsAuxNorm N := hN.toStrong.toIsAuxNorm
  obtain ⟨O, K, S, hO, hzO, hS, hSp, hiff⟩ := exists_scaledSol_data hΛ₀ hΛ z
  set g : A.Obj → ℝ := fun y => ∑ n, ∑ j, normW N (S n j y) with hg
  have hgc : ContinuousOn g O := continuousOn_finsetSum _ fun n _ =>
    continuousOn_finsetSum _ fun j _ => (hSp n j).continuousOn_normW hNB
  have hg0 : 0 ≤ g z := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun j _ =>
    normW_nonneg hNB _
  set R : ℝ := g z + 1 with hR
  have hR0 : 0 < R := by linarith
  have hQ1 : {y | y ∈ O ∧ g y < R} ∈ 𝓝 z := by
    have h1 := (hgc.continuousAt (hO.mem_nhds hzO)).eventually (gt_mem_nhds (by linarith : g z < R))
    filter_upwards [h1, hO.mem_nhds hzO] with y h2 h3 using ⟨h3, h2⟩
  obtain ⟨U, hU, hzU, hUc⟩ := hlc _ (IsReflexiveAuxNorm_const_mul hN (inv_pos.2 hR0)) z
  have := A.X.PObj.metrizableSpace
  obtain ⟨V', hV', hV'cl, hV'V⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hzV)
  obtain ⟨Q, hQsub, hQo, hzQ⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hQ1 (hU.mem_nhds hzU)) hV')
  refine ⟨Q, hQo, hzQ, fun y hy => hV'V (hQsub hy).2, 1, one_pos,
    closure {y ∈ U | A.B.AuxLe (fun w => R⁻¹ * N w) (f y) 1} ∩ V', hUc.inter_right hV'cl,
    fun y hy => hV'V hy.2, fun t ht => ?_⟩
  rintro y ⟨hyQ, hy⟩
  obtain ⟨⟨⟨hyO, hgy⟩, hyU⟩, hyV'⟩ := hQsub hyQ
  refine ⟨subset_closure ⟨hyU, ?_⟩, hyV'⟩
  obtain ⟨θ, hθ, n, h⟩ := (hiff f _ t y hyO).1 hy
  have h1 : ∀ j, S n j y ∈ A.B.oneSet := fun j => (hSp n j).mem_oneSet hyO
  have hmem : f y ∈ A.B.oneSet := by rw [h]; exact paramSec_mem_oneSet (hS n) _ h1
  refine ⟨hmem, ?_⟩
  have h2 : normW N (f y) ≤ g y := by
    rw [h]
    refine (normW_paramSec_le hNB (hS n) _ h1).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_left (normW_nonneg hNB _) (abs_scaleParam_le hθ ht.le j)) ?_
    exact Finset.single_le_sum (f := fun n => ∑ j, normW N (S n j y))
      (fun n _ => Finset.sum_nonneg fun j _ => normW_nonneg hNB _) (Finset.mem_univ n)
  rw [normW_of_mem N hmem] at h2
  rw [inv_mul_le_iff₀ hR0, mul_one]
  exact h2.trans hgy.le

end SBLocalization

end Polyfold
