import Polyfold.Chapter15.RestrictedClassCollar
import Polyfold.Chapter5.Book

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021): **Theorem 5.2.2** (p. 210), **Definition 12.4.3** and **Theorem 12.4.6**, with the solution sets of §15.3.

# Local compactness of an sc-Fredholm section at the smooth points

## The text, paraphrased

Theorem 5.2.2: an sc-Fredholm section with compact solution set is proper; the proof uses, at a zero, the contraction germ of the section.  Definition 12.4.3 asks for a reflexive auxiliary norm `N` that *every* point `x ∈ X`
has an open neighbourhood `U` such that the closure of `{y ∈ U | N(f(y)) ≤ 1}` is compact.

## What is formalized

* **`exists_nhds_isCompact_closure_auxLe`**: for an sc-Fredholm section `f`, an auxiliary norm `N` (reflexivity is not needed) and a **smooth** point `x ∈ X_∞` there is an open `V ∋ x` such that the closure of
  `{y ∈ V | N(f(y)) ≤ C}` is compact for every `C > 0`.  This is the argument of Theorem 5.2.2; the point need not be a zero.  Definition 3.1.16 gives a germ at the points of `X_∞` only.  At other points the property of
  Definition 12.4.3 is an additional condition on `f`.
* **`mem_smoothSet_of_mem_scaledSol`**: the solutions `x` of `f(x) ∈ θ Λ` are smooth points, since `f` is regularizing and `Λ` is given by sc⁺-sections.
* `exists_nhds_scaledSol_subset_compact_of_smooth`, `exists_nhds_scaledSol_subset_saturation_of_smooth`: hence near a compact set of solutions the solutions for small parameters lie in one compact set, without the condition of
  Definition 12.4.3.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

universe u v

namespace StrongBundle

section Local

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **Local compactness of an sc-Fredholm section at a smooth point** (the local step of Theorem 5.2.2, p. 210): there is an open `V ∋ x` such that the closure of `{y ∈ V | N(f(y)) ≤ C}` is compact for every `C > 0`. -/
theorem exists_nhds_isCompact_closure_auxLe (hf : B.IsScFredholmSection f) {N : B.One → ℝ} (hN : B.IsAuxNorm N) {x : X} (hx : x ∈ PX.smoothSet) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ C : ℝ, 0 < C → IsCompact (closure {y ∈ V | B.AuxLe N (f y) C}) := by
  have hsec := hf.isScSmooth.1
  obtain ⟨c, hc, hxc, V, hVo, hxV, hVc, hK⟩ := exists_nbhd_isCompact_closure_bdd (hf.germ x hx)
  obtain ⟨V₁, hV₁o, hxV₁, -, A, hA, hV₁⟩ := hN.exists_norm_liftOne_le hc hxc
  refine ⟨V ∩ V₁, hVo.inter hV₁o, ⟨hxV, hxV₁⟩, fun C _ => (hK (A * C)).of_isClosed_subset isClosed_closure (closure_mono ?_)⟩
  rintro y ⟨⟨hyV, hyV₁⟩, hy1, hyN⟩
  refine ⟨hyV, (c.liftOne (f y)).2, ?_, ?_⟩
  · exact toBase_liftOne_snd hc (c.mem_source_of_proj (by rw [hsec y]; exact hVc hyV)) hy1
  · have := hV₁ (B.oneMk (f y) hy1) (by rw [oneVal_oneMk, hsec y]; exact hyV₁)
    rw [oneVal_oneMk] at this
    exact this.trans (mul_le_mul_of_nonneg_left hyN hA.le)

end Local

end StrongBundle

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold

variable {A : SEP.{u}}

/-- An sc⁺-section maps `X_m` to `Y_{m,m+1}`. -/
theorem IsScPlusSectionOn.mem_doubleLevel {s : A.Obj → A.W} {O : Set A.Obj} (hs : IsScPlusSectionOn A s O) {x : A.Obj} (hx : x ∈ O) {m : ℕ} (hm : x ∈ A.X.PObj.levelSet m) :
    s x ∈ A.B.doubleLevel m (m + 1) := by
  obtain ⟨-, G, hG, hGs⟩ := hs
  rw [← hG x hx]
  exact (mem_levelSet1_iff_mem_doubleLevel A.B _ m).1 (hGs.mapsTo_levelSet m ⟨hx, hm⟩)

/-- **The solutions of `f(x) ∈ θ Λ` are smooth points**, for a regularizing section `f` and a multisection `Λ` given by sc⁺-sections near `x`. -/
theorem mem_smoothSet_of_mem_scaledSol {f : A.Obj → A.W} (hf : A.B.IsScFredholmSection f) {Θ : Set ℝ} {Λ : A.W → ℚ≥0} {x : A.Obj} (hrep : HasRepNear Λ x) (hx : x ∈ scaledSol f Θ Λ) :
    x ∈ A.X.PObj.smoothSet := by
  classical
  obtain ⟨O, k, s, σ, hO, hxO, h⟩ := hrep
  obtain ⟨θ, -, e, he, hfx⟩ := hx
  have hm : (e : A.W) ∈ suppAt Λ x := ⟨e.2, he⟩
  rw [h.suppAt_eq hxO] at hm
  obtain ⟨i, hi⟩ := hm
  have hs := h.2.1 i
  -- the section `s_i`, continued by zero to a section on all of `X`
  let s' : A.Obj → A.W := fun y => if y ∈ O then s i y else fiberZero A.P y
  have hs'O : ∀ y ∈ O, s' y = s i y := fun y hy => if_pos hy
  have hsec : IsSection A.P s' := fun y => by
    by_cases hy : y ∈ O
    · rw [hs'O y hy]; exact hs.1 y hy
    · change A.P (if y ∈ O then s i y else fiberZero A.P y) = y
      rw [if_neg hy]; exact proj_fiberZero _ y
  have hs' : IsScPlusSectionOn A s' O := hs.congr fun y hy => (hs'O y hy).symm
  have h1 := hs'.sectionSmul_const hO hsec θ
  have h2 : f x = Polyfold.sectionSmul A.P (fun _ => θ) s' x := by
    rw [hfx, Polyfold.sectionSmul, dif_pos (hsec x)]
    have h3 : e = ⟨s' x, hsec x⟩ := Subtype.ext (hi.symm.trans (hs'O x hxO).symm)
    rw [h3]
  refine mem_iInter.2 fun m => ?_
  induction m with
  | zero => rw [A.X.PObj.levelSet_zero]; exact mem_univ _
  | succ m ih => exact hf.regularizing m x ih (by rw [h2]; exact h1.mem_doubleLevel hxO ih)

/-- **The solutions for small `t` near a smooth point lie in one compact set.**  For `z ∈ X_∞` in the open set `V` there are an open `Q`, `z ∈ Q ⊆ V`, `ε > 0` and a compact `P ⊆ V` with
`Q ∩ scaledSol f [0, 1] (Λ₀ ⊕ Λ_t) ⊆ P` for `‖t‖ < ε`.  Only the contraction germ of `f` at `z` is used. -/
theorem exists_nhds_scaledSol_subset_compact_of_smooth {f : A.Obj → A.W}
    (hf : A.B.IsScFredholmSection f) {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) {ℓ : ℕ}
    {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0} (hΛ : IsLinearFamily Λ) {z : A.Obj} (hz : z ∈ A.X.PObj.smoothSet)
    {V : Set A.Obj}
    (hV : IsOpen V) (hzV : z ∈ V) :
    ∃ Q : Set A.Obj, IsOpen Q ∧ z ∈ Q ∧ Q ⊆ V ∧ ∃ ε > (0 : ℝ), ∃ P : Set A.Obj, IsCompact P ∧
      P ⊆ V ∧ ∀ t : Fin ℓ → ℝ, ‖t‖ < ε →
        Q ∩ scaledSol f (Icc 0 1) (multisectionAdd Λ₀ (Λ t)) ⊆ P := by
  classical
  obtain ⟨N, hNB⟩ := proposition_5_1_3_exists (B := A.B)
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
  obtain ⟨U, hU, hzU, hUc⟩ := A.B.exists_nhds_isCompact_closure_auxLe hf hNB hz
  have := A.X.PObj.metrizableSpace
  obtain ⟨V', hV', hV'cl, hV'V⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hzV)
  obtain ⟨Q, hQsub, hQo, hzQ⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hQ1 (hU.mem_nhds hzU)) hV')
  refine ⟨Q, hQo, hzQ, fun y hy => hV'V (hQsub hy).2, 1, one_pos,
    closure {y ∈ U | A.B.AuxLe N (f y) R} ∩ V', (hUc R hR0).inter_right hV'cl,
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
  exact h2.trans hgy.le

/-- **The solutions for small `t` along a compact set of smooth points lie in one compact set** (finitely many applications of `exists_nhds_scaledSol_subset_compact_of_smooth`). -/
theorem exists_nhds_scaledSol_subset_saturation_of_smooth {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hfr : A.B.IsScFredholmSection f) {Λ₀ : A.W → ℚ≥0}
    (hΛ₀ : IsScPlusMultisection A Λ₀) {ℓ : ℕ} {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0}
    (hΛs : ∀ t, IsScPlusMultisection A (Λ t)) (hΛ : IsLinearFamily Λ) {V C : Set A.Obj}
    (hV : IsOpen V) (hVs : A.X.IsSaturated V) (hC : IsCompact (A.X.π '' C)) (hCV : C ⊆ V)
    (hCs : C ⊆ A.X.PObj.smoothSet) :
    ∃ U P : Set A.Obj, IsOpen U ∧ A.X.IsSaturated U ∧ C ⊆ U ∧ U ⊆ V ∧ IsCompact P ∧ P ⊆ V ∧
      ∀ᶠ t in 𝓝 (0 : Fin ℓ → ℝ),
        U ∩ scaledSol f (Icc 0 1) (multisectionAdd Λ₀ (Λ t)) ⊆ A.X.saturation P := by
  classical
  choose Q hQo hzQ hQV ε hε P hP hPV hQP using fun z : C =>
    exists_nhds_scaledSol_subset_compact_of_smooth hfr hΛ₀ hΛ (hCs z.2) hV (hCV z.2)
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun z => A.X.π '' Q z)
    (fun z => A.X.proposition_7_1_8 _ (hQo z)) (by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_iUnion.2 ⟨⟨z, hz⟩, z, hzQ _, rfl⟩)
  refine ⟨A.X.saturation (⋃ z ∈ s, Q z), ⋃ z ∈ s, P z,
    A.X.isOpen_saturation (isOpen_biUnion fun z _ => hQo z), A.X.isSaturated_saturation _,
    fun z hz => ?_, EpGroupoid.saturation_subset_of_isSaturated (X := A.X) hVs
      (iUnion₂_subset fun z _ => hQV z), s.isCompact_biUnion fun z _ => hP z,
    iUnion₂_subset fun z _ => hPV z, ?_⟩
  · obtain ⟨a, ha, y, hy, hyz⟩ := mem_iUnion₂.1 (hs ⟨z, hz, rfl⟩)
    exact ⟨y, mem_iUnion₂.2 ⟨a, ha, hy⟩, hyz⟩
  · have hev : ∀ z ∈ s, ∀ᶠ t in 𝓝 (0 : Fin ℓ → ℝ), ‖t‖ < ε z := fun z _ =>
      (continuous_norm.tendsto' (0 : Fin ℓ → ℝ) 0 norm_zero).eventually (gt_mem_nhds (hε z))
    filter_upwards [(Finset.eventually_all s).2 hev] with t ht
    rintro y ⟨⟨a, ha, hay⟩, hy⟩
    obtain ⟨z, hz, haz⟩ := mem_iUnion₂.1 ha
    obtain ⟨φ, hφs, hφt⟩ := A.X.π_eq_π_iff.1 hay.symm
    have hsat := isSaturated_scaledSol hf (Θ := Icc 0 1) (definition_13_2_9 hΛ₀ (hΛs t)).1
    have ha' : a ∈ scaledSol f (Icc 0 1) (multisectionAdd Λ₀ (Λ t)) := by
      rw [← hφt]; exact A.X.isSaturated_iff.1 hsat φ (by rw [hφs]; exact hy)
    exact ⟨a, mem_iUnion₂.2 ⟨z, hz, hQP z t (ht z hz) ⟨haz, ha'⟩⟩, hay⟩

end SBLocalization

end Polyfold
