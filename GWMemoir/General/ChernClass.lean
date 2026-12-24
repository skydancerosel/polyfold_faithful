import GWMemoir.General.ChernForm
import GWMemoir.General.HomologyClass

/-!
# The first Chern class of `(TQ, J)` and the number `c₁(A)`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.3, Theorem 1.11: the Fredholm index `2 c₁(A) + (dim Q - 6)(1 - g) + 2m`, where `c₁(A)`
is the first Chern number of `(TQ, J)` on the class `A`.

For an almost complex structure `J` on `Q`, the complex vector bundle `(TQ, J)` is written as a
direct summand of a trivial complex bundle `Q × W`: complex linear maps `A_x : T_xQ → W` and
`B_x : W → T_xQ`, smooth in `x`, with `B_x A_x = id` (`TangentPresentation`).  The projections
`P = A B` define the connection `B d A` on `TQ`, and `c₁` is represented by the closed real `2`-form
`(1/4π) tr_ℝ(I P [dP, dP])`, that is `(i/2π) tr_ℂ` of the curvature.  Its class in `H²(Q; ℝ)` does not
depend on the presentation, and for closed `Q` presentations exist.  The class is real, as
everywhere in these files; its integrality is not used and not proved here.

## Main definitions and results

* `TangentPresentation W I J`; `TangentPresentation.chernForm`.
* **`TangentPresentation.deRhamClass_eq`**: the class is independent of the presentation.
* **`exists_tangentPresentation`**: presentations exist on a closed manifold.
* **`chernClass J : DeRhamH2 E Q`** for closed `Q`, **`chernClass_eq`**.
* **`chernNumber J A`**: the number `c₁(A)`; **`StableMap.chernNumber_eq`**: for the class of a stable
  map it is `∫_S u*c₁`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Coordinate changes of the tangent bundle -/

lemma tcc_comp {q r s x : Q} (hq : x ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hr : x ∈ (extChartAt 𝓘(ℝ, E) r).source) (hs : x ∈ (extChartAt 𝓘(ℝ, E) s).source) :
    (tangentCoordChange 𝓘(ℝ, E) r s x).comp (tangentCoordChange 𝓘(ℝ, E) q r x) =
      tangentCoordChange 𝓘(ℝ, E) q s x := by
  ext v
  exact tangentCoordChange_comp ⟨⟨hq, hr⟩, hs⟩

lemma tcc_self {q x : Q} (hq : x ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    tangentCoordChange 𝓘(ℝ, E) q q x = ContinuousLinearMap.id ℝ E := by
  ext v
  exact tangentCoordChange_self hq

lemma contMDiffAt_tcc {q r x : Q} (hq : x ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hr : x ∈ (extChartAt 𝓘(ℝ, E) r).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (tangentCoordChange 𝓘(ℝ, E) q r) x := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) Q := by
    rw [show (∞ + 1 : ℕ∞ω) = ∞ from rfl]; infer_instance
  have : (tangentBundleCore 𝓘(ℝ, E) Q).IsContMDiff 𝓘(ℝ, E) ∞ := tangentBundleCore.isContMDiff
  have h := (tangentBundleCore 𝓘(ℝ, E) Q).contMDiffOn_coordChange (n := ∞) 𝓘(ℝ, E)
    (achart E q) (achart E r)
  simp only [tangentBundleCore_baseSet, coe_achart, ← extChartAt_source 𝓘(ℝ, E)] at h
  exact h.contMDiffAt (((isOpen_extChartAt_source q).inter (isOpen_extChartAt_source r)).mem_nhds
    ⟨hq, hr⟩)

/-! ## 2. Presentations of `(TQ, J)` -/

section Presentation

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {I : W →L[ℝ] W} {I' : W' →L[ℝ] W'} {J : AlmostComplexStructure E Q}

variable (W I J) in
/-- **`(TQ, J)` as a direct summand of the trivial complex bundle** with fibre `(W, I)`.  Smoothness
is read in tangent coordinates. -/
structure TangentPresentation where
  sq : I.comp I = -ContinuousLinearMap.id ℝ W
  A : Q → E →L[ℝ] W
  B : Q → W →L[ℝ] E
  B_A : ∀ x, (B x).comp (A x) = ContinuousLinearMap.id ℝ E
  A_J : ∀ x, (A x).comp (J.J x) = I.comp (A x)
  B_I : ∀ x, (B x).comp I = (J.J x).comp (B x)
  smooth_A : ∀ x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] W) ∞
    (fun x => (A x).comp (tangentCoordChange 𝓘(ℝ, E) x₀ x x)) x₀
  smooth_B : ∀ x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] E) ∞
    (fun x => (tangentCoordChange 𝓘(ℝ, E) x x₀ x).comp (B x)) x₀

namespace TangentPresentation

variable (p : TangentPresentation W I J) (p' : TangentPresentation W' I' J)

/-- The composition `A' B` of two presentations is a smooth family of maps `W → W'`. -/
lemma contMDiff_comp :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W') ∞ fun x => (p'.A x).comp (p.B x) := by
  intro x₀
  refine ((p'.smooth_A x₀).clm_comp (p.smooth_B x₀)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
  have h := tcc_comp (E := E) (mem_extChartAt_source x) hx (mem_extChartAt_source x)
  rw [tcc_self (mem_extChartAt_source x)] at h
  ext w
  have h' := congrArg (fun T : E →L[ℝ] E => p'.A x (T (p.B x w))) h
  exact h'.symm

/-- The projection `P = A B`. -/
def proj (x : Q) : W →L[ℝ] W := (p.A x).comp (p.B x)

lemma B_A_apply (x : Q) (v : E) : p.B x (p.A x v) = v :=
  congrArg (fun T : E →L[ℝ] E => T v) (p.B_A x)

lemma A_J_apply (x : Q) (v : E) : p.A x (J.J x v) = I (p.A x v) :=
  congrArg (fun T : E →L[ℝ] W => T v) (p.A_J x)

lemma B_I_apply (x : Q) (w : W) : p.B x (I w) = J.J x (p.B x w) :=
  congrArg (fun T : W →L[ℝ] E => T w) (p.B_I x)

lemma proj_comm (x : Q) : I * p.proj x = p.proj x * I := by
  ext w
  change I (p.A x (p.B x w)) = p.A x (p.B x (I w))
  rw [p.B_I_apply, p.A_J_apply]

lemma proj_proj (x : Q) : p.proj x * p.proj x = p.proj x := by
  ext w
  change p.A x (p.B x (p.A x (p.B x w))) = p.A x (p.B x w)
  rw [p.B_A_apply]

/-- **The first Chern form of `(TQ, J)`** for a presentation: `(i/2π) tr_ℂ` of the curvature of the
connection `B d A`. -/
def chernForm : closedTwoForms E Q :=
  ⟨chernField I E p.proj, chernField_mem_closedTwoForms (p.contMDiff_comp p) p.proj_comm p.proj_proj⟩

end TangentPresentation

/-- The Chern form does not change if the bundle is embedded in a larger trivial bundle. -/
lemma chernField_embed {P : Q → W →L[ℝ] W} (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ P)
    (ι : W →L[ℝ] W') (π : W' →L[ℝ] W) (h1 : π.comp ι = ContinuousLinearMap.id ℝ W)
    (h2 : I'.comp ι = ι.comp I) :
    chernField I' E (fun x => ι.comp ((P x).comp π)) = chernField I E P := by
  -- conjugation by `ι` and `π`
  let Φ : (W →L[ℝ] W) →L[ℝ] (W' →L[ℝ] W') :=
    (ContinuousLinearMap.compL ℝ W' W W' ι).comp
      ((ContinuousLinearMap.compL ℝ W' W W).flip π)
  have hΦ : ∀ T, Φ T = ι.comp (T.comp π) := fun T => rfl
  have hπι : ∀ w, π (ι w) = w := fun w => congrArg (fun T : W →L[ℝ] W => T w) h1
  have hmul : ∀ S T, Φ S * Φ T = Φ (S * T) := fun S T => by
    ext w
    change ι (S (π (ι (T (π w))))) = ι (S (T (π w)))
    rw [hπι]
  have htr : ∀ T, traceI I' (Φ T) = traceI I T := fun T => by
    have e1 : ((I'.comp (Φ T) : W' →L[ℝ] W') : W' →ₗ[ℝ] W') =
        (ι : W →ₗ[ℝ] W').comp (((I.comp T).comp π : W' →L[ℝ] W) : W' →ₗ[ℝ] W) := by
      ext w
      exact congrArg (fun S : W →L[ℝ] W' => S (T (π w))) h2
    have e2 : (((I.comp T).comp π : W' →L[ℝ] W) : W' →ₗ[ℝ] W).comp (ι : W →ₗ[ℝ] W') =
        ((I.comp T : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
      ext w
      change I (T (π (ι w))) = I (T w)
      rw [hπι]
    rw [traceI_apply, traceI_apply, e1, LinearMap.trace_comp_comm', e2]
  funext x
  have hd : dEnd E (fun x => ι.comp ((P x).comp π)) x = Φ.comp (dEnd E P x) := by
    have h3 := Φ.hasMFDerivAt (x := P x)
    have h4 := ((hP x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (h3.comp x h4).mfderiv
  ext v w
  rw [chernField, chernField, curvForm_apply, curvForm_apply, hd]
  congr 1
  change traceI I' (Φ (P x) * (Φ (dEnd E P x v) * Φ (dEnd E P x w) -
    Φ (dEnd E P x w) * Φ (dEnd E P x v))) = _
  rw [hmul, hmul, ← map_sub, hmul, htr]

/-- **The class of the Chern form does not depend on the presentation.** -/
theorem TangentPresentation.deRhamClass_eq (p : TangentPresentation W I J)
    (p' : TangentPresentation W' I' J) : deRhamClass p'.chernForm = deRhamClass p.chernForm := by
  let II : (W × W') →L[ℝ] (W × W') := I.prodMap I'
  let i₁ := ContinuousLinearMap.inl ℝ W W'
  let i₂ := ContinuousLinearMap.inr ℝ W W'
  let π₁ := ContinuousLinearMap.fst ℝ W W'
  let π₂ := ContinuousLinearMap.snd ℝ W W'
  let a : Q → (W × W') →L[ℝ] (W × W') := fun x => i₂.comp (((p'.A x).comp (p.B x)).comp π₁)
  let b : Q → (W × W') →L[ℝ] (W × W') := fun x => i₁.comp (((p.A x).comp (p'.B x)).comp π₂)
  have ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (W × W') →L[ℝ] (W × W')) ∞ a :=
    contMDiff_const.clm_comp ((p.contMDiff_comp p').clm_comp contMDiff_const)
  have hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (W × W') →L[ℝ] (W × W')) ∞ b :=
    contMDiff_const.clm_comp ((p'.contMDiff_comp p).clm_comp contMDiff_const)
  have haa : ∀ x z, a x z = (0, p'.A x (p.B x z.1)) := fun _ _ => rfl
  have hbb : ∀ x z, b x z = (p.A x (p'.B x z.2), 0) := fun _ _ => rfl
  have hII : ∀ z, II z = (I z.1, I' z.2) := fun _ => rfl
  have h := isPrimitive_chernField_sub (E := E) (I := II) ha hb
    (fun x => ContinuousLinearMap.ext fun z => by
      change II (a x z) = a x (II z)
      rw [haa, haa, hII, hII, p.B_I_apply, p'.A_J_apply, map_zero])
    (fun x => ContinuousLinearMap.ext fun z => by
      change II (b x z) = b x (II z)
      rw [hbb, hbb, hII, hII, p'.B_I_apply, p.A_J_apply, map_zero])
    (fun x => ContinuousLinearMap.ext fun z => by
      change a x (b x (a x z)) = a x z
      rw [haa, hbb, haa, p.B_A_apply, p'.B_A_apply])
    (fun x => ContinuousLinearMap.ext fun z => by
      change b x (a x (b x z)) = b x z
      rw [hbb, haa, hbb, p'.B_A_apply, p.B_A_apply])
  have e1 : (fun x => a x * b x) = fun x => i₂.comp ((p'.proj x).comp π₂) := by
    funext x; refine ContinuousLinearMap.ext fun z => ?_
    change a x (b x z) = (0, p'.A x (p'.B x z.2))
    rw [hbb, haa, p.B_A_apply]
  have e2 : (fun x => b x * a x) = fun x => i₁.comp ((p.proj x).comp π₁) := by
    funext x; refine ContinuousLinearMap.ext fun z => ?_
    change b x (a x z) = (p.A x (p.B x z.1), 0)
    rw [haa, hbb, p'.B_A_apply]
  rw [e1, e2, chernField_embed (I := I') (P := p'.proj) (p'.contMDiff_comp p') i₂ π₂ (by ext w; rfl)
      (by ext w <;> simp [II, i₂]),
    chernField_embed (I := I) (P := p.proj) (p.contMDiff_comp p) i₁ π₁ (by ext w; rfl)
      (by ext w <;> simp [II, i₁])] at h
  exact deRhamClass_eq_iff.2 ⟨_, h⟩

end Presentation

/-! ## 3. Existence on closed manifolds -/

section Existence

variable (E) in
/-- The complex structure `(p, r) ↦ (-r, p)` on `W = V ⊕ V`, `V = ⊕_ι E`. -/
def stdI (ι : Type) [Fintype ι] : ((ι → E) × (ι → E)) →L[ℝ] ((ι → E) × (ι → E)) :=
  (-ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)

/-- Finitely many cut-offs, one of them equal to `1` at every point. -/
lemma exists_finite_cutoffs [CompactSpace Q] [T2Space Q] :
    ∃ (T : Finset Q) (c : Q → Q → ℝ), (∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (c k)) ∧
      (∀ k, tsupport (c k) ⊆ (extChartAt 𝓘(ℝ, E) k).source) ∧ ∀ x, ∃ k ∈ T, c k x = 1 := by
  have : SigmaCompactSpace Q := inferInstance
  have hloc : ∀ k : Q, ∃ c : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧
      tsupport c ⊆ (extChartAt 𝓘(ℝ, E) k).source ∧ ∀ᶠ z in 𝓝 k, c z = 1 := by
    intro k
    obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
      𝓘(ℝ, E) (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) k).isClosed_compl
      (isClosed_singleton (x := k))
      (disjoint_compl_left_iff_subset.2 (singleton_subset_iff.2 (mem_extChartAt_source k)))
    refine ⟨f, f.contMDiff, fun y hy => ?_, h1.filter_mono (nhds_le_nhdsSet (mem_singleton k))⟩
    by_contra hyO
    exact (notMem_tsupport_iff_eventuallyEq.2 (h0.filter_mono (nhds_le_nhdsSet hyO))) hy
  choose c h1 h2 h3 using hloc
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun k => {z | c k z = 1})
    fun k _ => h3 k
  refine ⟨T, c, h1, h2, fun x => ?_⟩
  obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (hT (mem_univ x))
  exact ⟨k, hk, hx⟩

/-- **Presentations of `(TQ, J)` exist on a closed manifold.** -/
theorem exists_tangentPresentation [CompactSpace Q] [T2Space Q] (J : AlmostComplexStructure E Q) :
    ∃ (ι : Type) (_ : Fintype ι),
      Nonempty (TangentPresentation ((ι → E) × (ι → E)) (stdI E ι) J) := by
  classical
  obtain ⟨T, c, hc, hcs, hc1⟩ := exists_finite_cutoffs (E := E) (Q := Q)
  let ι : Type := {k // k ∈ T}
  have hsrc : ∀ k x, c k x ≠ 0 → x ∈ (extChartAt 𝓘(ℝ, E) k).source := fun k x h =>
    hcs k (subset_tsupport _ h)
  -- the sum of the squares
  set s : Q → ℝ := fun x => ∑ k : ι, c k x * c k x with hs
  have hspos : ∀ x, 0 < s x := fun x => by
    obtain ⟨k, hk, hx⟩ := hc1 x
    refine Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
    simp [hx]
  have hssm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s :=
    ContMDiff.sum fun k _ => (hc k).mul (hc k)
  have hsinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun x => (s x)⁻¹ := fun x =>
    (contDiffAt_inv ℝ (hspos x).ne').contMDiffAt.comp x (hssm x)
  let e : ι → E →L[ℝ] (ι → E) := fun k => ContinuousLinearMap.single ℝ (fun _ : ι => E) k
  let pr : ι → (ι → E) →L[ℝ] E := fun k => ContinuousLinearMap.proj k
  have hpe : ∀ (k l : ι) (v : E), pr k (e l v) = if k = l then v else 0 := fun k l v => by
    change (Pi.single l v : ι → E) k = _
    rw [Pi.single_apply]
  let U : Q → E →L[ℝ] (ι → E) := fun x =>
    ∑ k : ι, c k x • (e k).comp (tangentCoordChange 𝓘(ℝ, E) x k x)
  let S : Q → (ι → E) →L[ℝ] E := fun x =>
    ∑ k : ι, ((s x)⁻¹ * c k x) • (tangentCoordChange 𝓘(ℝ, E) (k : Q) x x).comp (pr k)
  have hprU : ∀ x (k : ι) v, pr k (U x v) = c k x • tangentCoordChange 𝓘(ℝ, E) x k x v := by
    intro x k v
    simp only [U, ContinuousLinearMap.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, map_sum, map_smul, hpe, smul_ite, smul_zero]
    exact (Finset.sum_eq_single k (fun l _ hl => if_neg (Ne.symm hl))
      fun h => absurd (Finset.mem_univ k) h).trans (if_pos rfl)
  have hSU : ∀ x v, S x (U x v) = v := by
    intro x v
    have hterm : ∀ k : ι, ((s x)⁻¹ * c k x) • tangentCoordChange 𝓘(ℝ, E) (k : Q) x x (pr k (U x v)) =
        ((s x)⁻¹ * (c k x * c k x)) • v := by
      intro k
      rw [hprU, map_smul, smul_smul, mul_assoc]
      by_cases h : c k x = 0
      · simp [h]
      · have hk := tcc_comp (E := E) (mem_extChartAt_source x) (hsrc k x h)
          (mem_extChartAt_source x)
        rw [tcc_self (mem_extChartAt_source x)] at hk
        have hk' := congrArg (fun T : E →L[ℝ] E => T v) hk
        exact congrArg _ hk'
    simp only [S, ContinuousLinearMap.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply]
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_smul, ← Finset.mul_sum]
    change ((s x)⁻¹ * s x) • v = v
    rw [inv_mul_cancel₀ (hspos x).ne', one_smul]
  have hJJ : ∀ x v, J.J x (J.J x v) = -v := fun x v =>
    congrArg (fun T : E →L[ℝ] E => T v) (J.sq x)
  -- smoothness of the parts in tangent coordinates
  have hUs : ∀ x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] (ι → E)) ∞
      (fun x => (U x).comp (tangentCoordChange 𝓘(ℝ, E) x₀ x x)) x₀ := by
    intro x₀
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] (ι → E)) ∞
        (fun x => ∑ k : ι, c k x • (e k).comp (tangentCoordChange 𝓘(ℝ, E) x₀ k x)) x₀ := by
      refine ContMDiffAt.sum fun k _ => ?_
      by_cases hk : x₀ ∈ tsupport (c k)
      · exact (hc k x₀).smul (contMDiffAt_const.clm_comp
          (contMDiffAt_tcc (mem_extChartAt_source x₀) (hcs k hk)))
      · refine (contMDiffAt_const (c := (0 : E →L[ℝ] (ι → E)))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hk] with x hx
        rw [hx]; exact zero_smul _ _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    simp only [U, ContinuousLinearMap.finset_sum_comp, ContinuousLinearMap.smul_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : c k x = 0
    · simp [h]
    · rw [ContinuousLinearMap.comp_assoc, tcc_comp hx (mem_extChartAt_source x) (hsrc k x h)]
  have hSs : ∀ x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (ι → E) →L[ℝ] E) ∞
      (fun x => (tangentCoordChange 𝓘(ℝ, E) x x₀ x).comp (S x)) x₀ := by
    intro x₀
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (ι → E) →L[ℝ] E) ∞
        (fun x => ∑ k : ι, ((s x)⁻¹ * c k x) •
          (tangentCoordChange 𝓘(ℝ, E) (k : Q) x₀ x).comp (pr k)) x₀ := by
      refine ContMDiffAt.sum fun k _ => ?_
      by_cases hk : x₀ ∈ tsupport (c k)
      · exact ((hsinv x₀).mul (hc k x₀)).smul ((contMDiffAt_tcc (hcs k hk)
          (mem_extChartAt_source x₀)).clm_comp contMDiffAt_const)
      · refine (contMDiffAt_const (c := (0 : (ι → E) →L[ℝ] E))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hk] with x hx
        rw [hx]; simp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    simp only [S, ContinuousLinearMap.comp_finset_sum, ContinuousLinearMap.comp_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : c k x = 0
    · simp [h]
    · rw [← ContinuousLinearMap.comp_assoc, tcc_comp (hsrc k x h) (mem_extChartAt_source x) hx]
  have hJs : ∀ x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun x => (tangentCoordChange 𝓘(ℝ, E) x x₀ x).comp
        ((J.J x).comp (tangentCoordChange 𝓘(ℝ, E) x₀ x x))) x₀ := by
    intro x₀
    refine (J.smooth x₀).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    rw [extChartAt_source] at hx
    exact (inTangentCoordinates_eq id id J.J hx hx).symm
  have hcan : ∀ {x₀ x : Q}, x ∈ (extChartAt 𝓘(ℝ, E) x₀).source → ∀ v,
      tangentCoordChange 𝓘(ℝ, E) x₀ x x (tangentCoordChange 𝓘(ℝ, E) x x₀ x v) = v := by
    intro x₀ x hx v
    have h := tcc_comp (E := E) (mem_extChartAt_source x) hx (mem_extChartAt_source x)
    rw [tcc_self (mem_extChartAt_source x)] at h
    exact congrArg (fun T : E →L[ℝ] E => T v) h
  have hUJs : ∀ x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] (ι → E)) ∞
      (fun x => ((U x).comp (J.J x)).comp (tangentCoordChange 𝓘(ℝ, E) x₀ x x)) x₀ := by
    intro x₀
    refine ((hUs x₀).clm_comp (hJs x₀)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (U x) (hcan hx _).symm
  have hJSs : ∀ x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (ι → E) →L[ℝ] E) ∞
      (fun x => (tangentCoordChange 𝓘(ℝ, E) x x₀ x).comp ((J.J x).comp (S x))) x₀ := by
    intro x₀
    refine ((hJs x₀).clm_comp (hSs x₀)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (fun z => tangentCoordChange 𝓘(ℝ, E) x x₀ x (J.J x z)) (hcan hx _).symm
  let i₁ := ContinuousLinearMap.inl ℝ (ι → E) (ι → E)
  let i₂ := ContinuousLinearMap.inr ℝ (ι → E) (ι → E)
  let π₁ := ContinuousLinearMap.fst ℝ (ι → E) (ι → E)
  let π₂ := ContinuousLinearMap.snd ℝ (ι → E) (ι → E)
  let A : Q → E →L[ℝ] ((ι → E) × (ι → E)) := fun x =>
    i₁.comp (U x) - i₂.comp ((U x).comp (J.J x))
  let B : Q → ((ι → E) × (ι → E)) →L[ℝ] E := fun x =>
    (1 / 2 : ℝ) • ((S x).comp π₁ + ((J.J x).comp (S x)).comp π₂)
  have hA : ∀ x v, A x v = (U x v, -U x (J.J x v)) := fun x v => by
    change ((U x v, 0) : (ι → E) × (ι → E)) - (0, U x (J.J x v)) = _
    simp
  have hB : ∀ x z, B x z = (1 / 2 : ℝ) • (S x z.1 + J.J x (S x z.2)) := fun _ _ => rfl
  have hI : ∀ z : (ι → E) × (ι → E), stdI E ι z = (-z.2, z.1) := fun _ => rfl
  have half : ∀ v : E, (1 / 2 : ℝ) • (v + v) = v := fun v => by
    rw [← two_smul ℝ v, smul_smul]; norm_num
  refine ⟨ι, inferInstance, ⟨{
    sq := ?_
    A := A
    B := B
    B_A := fun x => ?_
    A_J := fun x => ?_
    B_I := fun x => ?_
    smooth_A := fun x₀ => ?_
    smooth_B := fun x₀ => ?_ }⟩⟩
  · refine ContinuousLinearMap.ext fun z => ?_
    change stdI E ι (stdI E ι z) = -z
    rw [hI, hI]; rfl
  · refine ContinuousLinearMap.ext fun v => ?_
    change B x (A x v) = v
    rw [hA, hB, hSU, map_neg, hSU, map_neg, hJJ, neg_neg, half]
  · refine ContinuousLinearMap.ext fun v => ?_
    change A x (J.J x v) = stdI E ι (A x v)
    rw [hA, hA, hI, hJJ, map_neg, neg_neg, neg_neg]
  · refine ContinuousLinearMap.ext fun z => ?_
    change B x (stdI E ι z) = J.J x (B x z)
    rw [hB, hB, hI, map_smul, map_add, hJJ, map_neg, add_comm]
  · have h := (contMDiffAt_const (c := i₁)).clm_comp (hUs x₀) |>.sub
      ((contMDiffAt_const (c := i₂)).clm_comp (hUJs x₀))
    exact h
  · have h := (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (x := x₀)
      (c := (1 / 2 : ℝ))).smul
      (((hSs x₀).clm_comp (contMDiffAt_const (c := π₁))).add
        ((hJSs x₀).clm_comp (contMDiffAt_const (c := π₂))))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    refine ContinuousLinearMap.ext fun z => ?_
    change tangentCoordChange 𝓘(ℝ, E) x x₀ x (B x z) = (1 / 2 : ℝ) •
      (tangentCoordChange 𝓘(ℝ, E) x x₀ x (S x z.1) +
        tangentCoordChange 𝓘(ℝ, E) x x₀ x (J.J x (S x z.2)))
    rw [hB, map_smul, map_add]

end Existence

/-! ## 4. The class and the number -/

variable [CompactSpace Q] [T2Space Q]

/-- There is exactly one class represented by the Chern forms of all presentations. -/
theorem existsUnique_chernClass (J : AlmostComplexStructure E Q) :
    ∃! c : DeRhamH2 E Q, ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [FiniteDimensional ℝ W] (I : W →L[ℝ] W) (p : TangentPresentation W I J),
        deRhamClass p.chernForm = c := by
  obtain ⟨ι, _, ⟨p₀⟩⟩ := exists_tangentPresentation J
  exact ⟨deRhamClass p₀.chernForm, fun W _ _ _ I p => p₀.deRhamClass_eq p,
    fun c hc => (hc _ _ p₀).symm⟩

/-- **The first Chern class `c₁(TQ, J) ∈ H²(Q; ℝ)`** of a closed almost complex manifold. -/
def chernClass (J : AlmostComplexStructure E Q) : DeRhamH2 E Q := (existsUnique_chernClass J).choose

/-- **The Chern form of every presentation represents `c₁(TQ, J)`.** -/
theorem chernClass_eq (J : AlmostComplexStructure E Q) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {I : W →L[ℝ] W} (p : TangentPresentation W I J) :
    deRhamClass p.chernForm = chernClass J :=
  (existsUnique_chernClass J).choose_spec.1 W I p

/-- **The number `c₁(A)`** for a class `A ∈ H₂(Q; ℝ)`. -/
def chernNumber (J : AlmostComplexStructure E Q) (A : Module.Dual ℝ (DeRhamH2 E Q)) : ℝ :=
  A (chernClass J)

/-- For an admissible map, `c₁([u]) = ∫_S u*c₁`, `c₁` the Chern form of any presentation. -/
theorem PunctAdm.chernNumber_eq {m : ℕ} {X : NodalSurface m} {P : Finset X.S} {u : X.S → Q}
    (hu : PunctAdm E X P u) (J : AlmostComplexStructure E Q) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {I : W →L[ℝ] W} (p : TangentPresentation W I J) :
    chernNumber J hu.homologyClass = X.surfaceIntegral (pullTwo X p.chernForm.1 u) := by
  rw [chernNumber, ← chernClass_eq J p]
  exact hu.homologyClass_apply p.chernForm

/-- **`c₁(A) = ∫_S u*c₁` for the class `A` of a stable map.** -/
theorem StableMap.chernNumber_eq {om : SymplecticForm E Q} {m k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (α : StableMap om m k δ) (J : AlmostComplexStructure E Q)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {I : W →L[ℝ] W}
    (p : TangentPresentation W I J) :
    chernNumber J (StableMap.homologyClass hk hδ hδ' α) =
      α.dom.surfaceIntegral (pullTwo α.dom p.chernForm.1 α.u) :=
  (StableMap.punctAdm hk hδ hδ' α).chernNumber_eq J p

end GWMemoir.General
