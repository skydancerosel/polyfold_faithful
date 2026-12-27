import SFT.Orientation.NeckGluedHyp
import SFT.Orientation.NeckCstFields

/-!
# The values of the constants of the necks on the surface with punctures

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

A solution `k(t)` of the asymptotic equation `J k' + S k = 0` at a pair of punctures gives a section on the surface with punctures, which is `Λ(y) k(t)` near the first and `Λ(y) k(-t)` near the second puncture. It does not decay, but the Cauchy–Riemann operator takes it to a form in the weighted spaces, since the coefficients of the operator tend to `S(t)` with their derivatives.

* `punctLoop`, `punctLoopFields`: a loop near one puncture, with a cut-off function; `end_punctLoop`: the operator on it is in the weighted class.
* `exists_cstFieldsAt`: the constants of all pairs, as a family `EndFields`.
* `exists_cstShift`: on a surface with long necks the constants differ from the sections `β k` with values in the necks (`IsCst`) by sections `σ k`, which vanish in the necks.
* **`exists_cstData`**: the values `b₀`, the forms `c₀ k` and the sections `σ k` together; `b₀` and `c₀` do not depend on the lengths of the necks. The values `b₀` satisfy the condition on the constants in `exists_stab_offNecks`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The constants at one puncture -/

section One

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (χ : W.Cut Φ.U)

/-- **A loop near a puncture**: `χ(y) Λ(y) k(t)`, `t` the angle of `y`. -/
def punctLoop (k : C(S¹, V)) (y : X.S) : F := χ.χ y • Φ.Λ y (k ((logE (Φ.φ y)).2 : S¹))

variable {Φ}

theorem punctLoop_polar (k : C(S¹, V)) {p : ℝ × ℝ} (hp : expPolar p ∈ Φ.φ.target) : punctLoop Φ χ k (X.polar Φ.φ p) = χ.χ (X.polar Φ.φ p) • Φ.Λ (X.polar Φ.φ p) (k (p.2 : S¹)) := by
  obtain ⟨n, hn⟩ := gwIsoKD_logE_expPolar p
  have hz : ((n : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  rw [punctLoop, show Φ.φ (X.polar Φ.φ p) = expPolar p from Φ.φ.right_inv hp, hn]
  change _ • Φ.Λ _ (k ((p.2 + n : ℝ) : S¹)) = _
  rw [AddCircle.coe_add, hz, add_zero]

theorem punctLoop_off (k : C(S¹, V)) {y : X.S} (hy : y ∉ tsupport χ.χ) : punctLoop Φ χ k y = 0 := by
  rw [punctLoop, image_eq_zero_of_notMem_tsupport hy, zero_smul]

theorem punctLoop_eventually_zero (k : C(S¹, V)) {y : X.S} (hy : y ∉ tsupport χ.χ) : ∀ᶠ z in 𝓝 y, punctLoop Φ χ k z = 0 := by
  filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds hy] with z hz using punctLoop_off χ k hz

theorem smooth_punctLoop {k : C(S¹, V)} (hk : ContDiff ℝ ∞ fun t : ℝ => k (t : S¹)) {y : X.S} (hy : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (punctLoop Φ χ k) y := by
  by_cases hs : y ∈ tsupport χ.χ
  · have hU := χ.supp hs
    have h1 : ContDiffAt ℝ ∞ (fun w => (fun p : ℝ × ℝ => k (p.2 : S¹)) (logE w)) (Φ.φ y) :=
      contDiffAt_comp_logE (hk.comp contDiff_snd) (fun s t => congrArg k (AddCircle.coe_add_period 1 t)) (Φ.ne_zero hU hy)
    exact χ.smooth.contMDiffAt.smul ((Φ.smooth y hU hy).clm_apply (h1.contMDiffAt.comp y (Φ.hφ.smooth y (Φ.sub hU))))
  · exact (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq (punctLoop_eventually_zero χ k hs)

theorem proj_punctLoop (k : C(S¹, V)) {y : X.S} (hy : y ∉ W.pts) : B.P y (punctLoop Φ χ k y) = punctLoop Φ χ k y := by
  by_cases hs : y ∈ tsupport χ.χ
  · rw [punctLoop, map_smul, Φ.proj_frame (χ.supp hs) hy]
  · rw [punctLoop_off χ k hs, map_zero]

/-- **The operator on a loop in the kernel** is in the weighted class at the puncture. -/
theorem end_punctLoop (hA : B.IsZeroOrder A) (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) {k : C(S¹, V)} (hk : k ∈ kerLoops Φ.J₀ Φ.S) (l m : ℕ) :
    P1WiEnd l (W.w m Φ.x) fun p => B.cr A (punctLoop Φ χ k) (X.polar Φ.φ p) (X.ds Φ.φ (X.polar Φ.φ p)) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => k (t : S¹) := IsEigenLoop.contDiff hk Φ.smooth_S
  set c := χ.χ Φ.x
  have b1 : BddEnd fun p : ℝ × ℝ => ContinuousLinearMap.apply ℝ V (k (p.2 : S¹)) :=
    (bddEnd_loop (w := fun t : ℝ => k (t : S¹)) hs fun t => by rw [AddCircle.coe_add_period]).clm (ContinuousLinearMap.apply ℝ V : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V)
  have h1 := ((Φ.bdd hx).mul_end (b1.mul_end (Φ.rest hx l m))).clm ((c / 2) • ContinuousLinearMap.id ℝ F)
  obtain ⟨s, hs'⟩ := Φ.exists_ge ((Φ.isOpen.mem_nhds hU |> fun h => inter_mem h (χ.near _ hx)))
  refine h1.congr (s₁ := s + 1) fun p hp => ?_
  obtain ⟨p1, ⟨p2, -⟩, p3⟩ := hs' p (by linarith)
  have hf : B.IsForm (B.cr A (punctLoop Φ χ k)) := ⟨fun y hy v => by rw [cr_off _ _ hy, _root_.add_apply, _root_.add_apply, (B.isForm_dbar _).anti y hy, hA.anti y hy, map_add, neg_add], fun y hy => cr_pt _ _ hy⟩
  have hv : HasFDerivAt (fun q : ℝ × ℝ => c • k (q.2 : S¹)) ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c • Φ.J₀.J (Φ.S (p.2 : S¹) (k (p.2 : S¹))))) p := by
    have h2 := hk p.2
    rw [zero_smul, add_zero] at h2
    exact ((h2.const_smul c).hasFDerivAt.comp p hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
  have key := Φ.cr_frame (h := punctLoop Φ χ k) (v := fun q => c • k (q.2 : S¹)) ⟨p1, p2⟩ ((smooth_punctLoop χ hs p3).mdifferentiableAt (by simp)) hv.differentiableAt (by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show s < p.1 by linarith)] with q hq
    obtain ⟨q1, ⟨-, q2⟩, -⟩ := hs' q (le_of_lt hq)
    rw [punctLoop_polar χ k q1, show χ.χ _ = c from q2, map_smul])
  rw [hv.fderiv] at key
  have e := hf.proj p3 (X.ds Φ.φ (X.polar Φ.φ p))
  rw [← Φ.proj _ p2 p3] at e
  rw [← e]
  have key' : Φ.Λ' (X.polar Φ.φ p) (B.cr A (punctLoop Φ χ k) (X.polar Φ.φ p) (X.ds Φ.φ (X.polar Φ.φ p))) = (c / 2) • (zoOf B A Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - Φ.S (p.2 : S¹)) (k (p.2 : S¹)) := by
    refine smul_right_injective V (two_ne_zero (α := ℝ)) (key.trans ?_)
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', map_smul, Φ.J₀.sq, zo, _root_.sub_apply, smul_smul]
    rw [mul_div_cancel₀ c two_ne_zero, smul_sub, smul_neg, zero_mul, zero_smul, one_mul, zero_add, neg_add_eq_sub]
  rw [key', map_smul]; rfl

/-- **The constants at one puncture**: a space `C` of loops in the kernel. -/
def punctLoopFields (hA : B.IsZeroOrder A) (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] (R : C →ₗ[ℝ] C(S¹, V)) (hR : ∀ c, R c ∈ kerLoops Φ.J₀ Φ.S) : B.EndFields A C where
  X := { toFun := fun c => punctLoop Φ χ (R c)
         map_add' := fun c c' => funext fun y => by simp only [punctLoop, map_add, ContinuousMap.add_apply, smul_add, Pi.add_apply]
         map_smul' := fun r c => funext fun y => by simp only [punctLoop, map_smul, ContinuousMap.smul_apply, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm] }
  smooth c _ hy := smooth_punctLoop χ (IsEigenLoop.contDiff (hR c) Φ.smooth_S) hy
  proj c _ hy := proj_punctLoop χ (R c) hy
  mem c ℓ m hℓ := by
    refine cr_mem_forms hA (fun y hy => smooth_punctLoop χ (IsEigenLoop.contDiff (hR c) Φ.smooth_S) hy) (fun x' hx' => ?_) hℓ
    by_cases hne : x' = Φ.x
    · subst hne; exact ⟨Φ.φ, Φ.hφ, end_punctLoop χ hA hx hU (hR c)⟩
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x'
      have hoff : x' ∉ tsupport χ.χ := fun h => hne (Φ.pt x' (χ.supp h) hx')
      refine ⟨φ, hφ, fun k m => ?_⟩
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x').and (nhdsWithin_le_nhds (eventually_eventually_nhds.2 (punctLoop_eventually_zero χ (R c) hoff))))
      refine (end_zero (W.w_pos m x').le).congr (s₁ := s) fun p hp => ?_
      obtain ⟨-, e1, e2⟩ := hs p hp
      have e4 : X.d (punctLoop Φ χ (R c)) (X.polar φ p) = 0 := by rw [NodedSurface.d, EventuallyEq.mfderiv_eq (f₁ := punctLoop Φ χ (R c)) (f := fun _ => (0 : F)) e2]; exact mfderiv_const
      change _ = B.cr A (punctLoop Φ χ (R c)) _ _
      rw [cr_off _ _ e1, _root_.add_apply, dbar_apply _ _ e1, e4, e2.self_of_nhds]
      simp

end One

/-! ## 2. The constants of the pairs -/

section Pairs

open NeckSurf

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {ℓ m : ℕ}
  {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩]

/-- The loop at the two punctures of a pair: `k(t)` and `k(-t)`. -/
def pairLoop {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Bool) : C(S¹, V) →ₗ[ℝ] C(S¹, V) :=
  bif b then LinearMap.id else { toFun := fun k => ⟨fun t => k (-t), k.continuous.comp continuous_neg⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem pairLoop_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Bool) (k : C(S¹, V)) (t : ℝ) : pairLoop b k (t : S¹) = k (tt b t : S¹) := by cases b <;> rfl

theorem pairLoop_false_mem {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)} {k : C(S¹, V)} (hk : k ∈ kerLoops J S) : pairLoop false k ∈ kerLoops J (negLoop S) := fun t => by
  have h := (hk (-t)).scomp t (hasDerivAt_neg t)
  refine h.congr_deriv ?_
  change (-1 : ℝ) • J.J (S ((-t : ℝ) : S¹) (k ((-t : ℝ) : S¹)) + _) = J.J (-S (-(t : S¹)) (k (-(t : S¹))) + _)
  rw [zero_smul, zero_smul, add_zero, add_zero, map_neg, neg_one_smul]; rfl

/-- The punctures of the pairs are all different. -/
theorem _root_.SFT.Orientation.FramePairs.eq_of_x {δ : 𝒩 → ℝ} (h : FramePairs (Φ true) (Φ false) m J (fun i => (S i).1) δ) (hx : ∀ n n', (Φ true n).x ≠ (Φ false n').x) (b : Bool) (i : 𝒩) (b' : Bool) (i' : 𝒩) (e : (Φ b i).x = (Φ b' i').x) : (b, i) = (b', i') := by
  cases b <;> cases b'
  · exact congrArg _ (h.inj₂ e)
  · exact absurd e.symm (hx _ _)
  · exact absurd e (hx _ _)
  · exact congrArg _ (h.inj₁ e)

/-- **The values of the constants of the pairs.** `b₀ y k` is `Λ(y) k_i(t)` near the first and `Λ(y) k_i(-t)` near the second puncture of the pair `i`, with cut-off functions. They are smooth sections, and the operator takes them to forms of every class. -/
theorem exists_cstFieldsAt (hA : B.IsZeroOrder A) (hΓ : ∀ b i, (Φ b i).x ∈ W.Γ) (hU : ∀ b i, (Φ b i).x ∈ (Φ b i).U) (hinj : ∀ b i b' i', (Φ b i).x = (Φ b' i').x → (b, i) = (b', i')) (hJ : ∀ b i, (Φ b i).J₀ = J i) (hS₁ : ∀ i, (Φ true i).S = (S i).1) (hS₂ : ∀ i, (Φ false i).S = negLoop (S i).1) :
    ∃ Z : B.EndFields A (Csts J S), (∃ r₁ : ℝ, ∀ k b i, ∀ p : ℝ × ℝ, r₁ < p.1 → expPolar p ∈ (Φ b i).φ.target → Z.X k (X.polar (Φ b i).φ p) = (Φ b i).Λ (X.polar (Φ b i).φ p) ((k i).1 (tt b p.2 : S¹))) ∧
      ∀ x ∈ W.pts, (∀ b i, x ≠ (Φ b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, Z.X k y = 0 := by
  classical
  choose χ hχ using fun b i => W.exists_cut (C := {(Φ b i).x}) isClosed_singleton (Φ b i).isOpen (singleton_subset_iff.2 (hU b i))
  have hR : ∀ (c : Bool × 𝒩) (a : kerLoops (J c.2) (S c.2).1), (pairLoop c.1 ∘ₗ (kerLoops (J c.2) (S c.2).1).subtype) a ∈ kerLoops (Φ c.1 c.2).J₀ (Φ c.1 c.2).S := by
    rintro ⟨b, i⟩ a
    cases b
    · rw [hJ, hS₂]; exact pairLoop_false_mem a.2
    · rw [hJ, hS₁]; exact a.2
  let Z₀ : Bool × 𝒩 → B.EndFields A (Csts J S) := fun c => (punctLoopFields (χ c.1 c.2) hA (Or.inl (hΓ _ _)) (hU _ _) _ (hR c)).compLin (LinearMap.proj c.2)
  let Z : B.EndFields A (Csts J S) := (EndFields.pi Z₀).compLin (LinearMap.pi fun _ => LinearMap.id)
  have hZ : ∀ k y, Z.X k y = ∑ c : Bool × 𝒩, punctLoop (Φ c.1 c.2) (χ c.1 c.2) (pairLoop c.1 (k c.2).1) y := fun k y => by
    change (∑ c, (Z₀ c).X ∘ₗ LinearMap.proj c) (fun _ => k) y = _
    rw [LinearMap.sum_apply, Finset.sum_apply]; rfl
  have hoff : ∀ x ∈ W.pts, ∀ b i, x ≠ (Φ b i).x → x ∉ tsupport (χ b i).χ := fun x hx b i hne h => hne ((Φ b i).pt x ((χ b i).supp h) hx)
  refine ⟨Z, ?_, fun x hx hne => ?_⟩
  · have h1 : ∀ c : Bool × 𝒩, ∃ r : ℝ, ∀ r', r ≤ r' → cap (Φ c.1 c.2) r' ⊆ {y | (χ c.1 c.2).χ y = 1 ∧ ∀ c', c' ≠ c → y ∉ tsupport (χ c'.1 c'.2).χ} := fun c => by
      refine (Φ c.1 c.2).exists_cap_subset ?_
      filter_upwards [(χ c.1 c.2).near _ (Or.inl (hΓ c.1 c.2)), eventually_all.2 fun c' : {c' // c' ≠ c} => (isClosed_tsupport (χ c'.1.1 c'.1.2).χ).isOpen_compl.mem_nhds (hoff _ (Or.inl (hΓ c.1 c.2)) c'.1.1 c'.1.2 fun e => c'.2 (hinj _ _ _ _ e).symm)] with y a1 a2
      exact ⟨a1.trans (hχ _ _ _ rfl), fun c' hc' => a2 ⟨c', hc'⟩⟩
    choose r hr using h1
    refine ⟨∑ c, |r c|, fun k b i p hp hpt => ?_⟩
    have h2 : r (b, i) ≤ ∑ c, |r c| := (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (b, i)))
    obtain ⟨a1, a2⟩ := hr (b, i) _ h2 ((polar_mem_cap hpt).2 hp)
    rw [hZ, Finset.sum_eq_single (b, i) (fun c _ hc => punctLoop_off _ _ (a2 c hc)) fun h => absurd (Finset.mem_univ _) h, punctLoop_polar _ _ hpt, a1, one_smul, pairLoop_apply]
  · filter_upwards [eventually_all.2 fun c : Bool × 𝒩 => (isClosed_tsupport (χ c.1 c.2).χ).isOpen_compl.mem_nhds (hoff x hx c.1 c.2 (hne _ _))] with y hy k
    rw [hZ]; exact Finset.sum_eq_zero fun c _ => punctLoop_off _ _ (hy c)

/-- **The forms of the constants**: `c₀ k = ∂̄ (b₀ k) + A (b₀ k)`. -/
theorem exists_cstForms (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (m : ℕ) (Z : B.EndFields A (Csts J S)) : ∃ c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m, ∀ k y, B.ev hℓ m y (c₀ k) = B.cr A (Z.X k) y := by
  refine ⟨Z.crFull hB hA hℓ m ∘L ContinuousLinearMap.inl ℝ _ _, fun k y => (Z.crFull_ev hB hA hℓ m k 0 y).trans ?_⟩
  exact congrArg (B.cr A · y) (funext fun z => by rw [map_zero, zero_add])

/-- The operator at a point depends only on the values near the point. -/
theorem cr_congr {f g : X.S → F} {y : X.S} (e : f =ᶠ[𝓝 y] g) : B.cr A f y = B.cr A g y := by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt _ _ hy, cr_pt _ _ hy]
  · ext v; rw [cr_off _ _ hy, cr_off _ _ hy, _root_.add_apply, _root_.add_apply, dbar_apply _ _ hy, dbar_apply _ _ hy, NodedSurface.d, NodedSurface.d, e.mfderiv_eq, e.self_of_nhds]

variable {X' : NodedSurface} {W' : EndSystem X'} {B' : W'.EndBundle F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {R : 𝒩 → ℝ}

/-- **The difference of the constants and the sections `β k`** is a section, for long necks. -/
theorem exists_cstShift (Z : B.EndFields A (Csts J S)) {r₁ : ℝ} (h₁ : ∀ k b i, ∀ p : ℝ × ℝ, r₁ < p.1 → expPolar p ∈ (Φ b i).φ.target → Z.X k (X.polar (Φ b i).φ p) = (Φ b i).Λ (X.polar (Φ b i).φ p) ((k i).1 (tt b p.2 : S¹)))
    (h₂ : ∀ x ∈ W.pts, (∀ b i, x ≠ (Φ b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, Z.X k y = 0) (N : NeckSurf a Φ J R) (hR : ∀ i, r₁ + 6 ≤ R i) {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst hB hℓ β) :
    ∃ σ : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, (∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0) ∧
      ∀ k, ∀ y ∈ a.τ.target, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k + β k) = Z.X k y := by
  classical
  let U : Set X.S := ⋃ c : Bool × 𝒩, cap (Φ c.1 c.2) (R c.2 - 6)
  have hUo : IsOpen U := isOpen_iUnion fun c => isOpen_cap _
  let f : Csts J S → X.S → F := fun k y => if y ∈ U then 0 else Z.X k y - sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k)
  have f0 : ∀ k, ∀ y ∈ U, f k y = 0 := fun k y hy => if_pos hy
  -- in the necks the two values agree
  have agree : ∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), y ∈ a.τ.target → Z.X k y = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k) := fun k b i y hy hyt => by
    rcases cases_polar hy.1 with rfl | ⟨p, hp, rfl⟩
    · exact absurd hyt ((N.target _).2 ⟨b, i, (Φ b i).hφ.1, by rw [(Φ b i).hφ.2.1, norm_zero]; exact (Real.exp_pos _).le⟩)
    · obtain ⟨q, rfl⟩ := pos_surj b (R i) p
      have a1 := (polar_mem_cap hp).1 hy
      have a2 : (pos b (R i) q).1 < R i - 1 := not_le.1 fun h => (N.target _).2 ⟨b, i, (polar_mem_ccap hp).2 h⟩ hyt
      have a3 : tt b (pos b (R i) q).2 = q.2 := by cases b; exacts [neg_neg _, rfl]
      rw [h₁ k b i _ (by linarith [hR i]) hp, a3]; exact (hβ k b i q a1 a2).symm
  have f1 : ∀ k, ∀ y ∈ a.τ.target, f k y = Z.X k y - sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k) := fun k y hy => by
    by_cases h : y ∈ U
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      rw [f0 k y h, agree k _ _ y hc hy, sub_self]
    · exact if_neg h
  have ht : ∀ y ∉ U, y ∈ a.τ.target := fun y hy => by
    by_contra h
    obtain ⟨b, i, hbi⟩ := (N.target y).1 h
    exact hy (mem_iUnion.2 ⟨(b, i), ccap_sub_cap (by linarith) hbi⟩)
  -- at the other points with weights the constants are zero
  have hz : ∀ y ∉ U, y ∈ W.pts → ∀ᶠ z in 𝓝 y, ∀ k, Z.X k z = 0 := fun y hy hW => h₂ y hW fun b i e => hy (mem_iUnion.2 ⟨(b, i), e ▸ ⟨(Φ b i).hφ.1, by rw [(Φ b i).hφ.2.1, norm_zero]; exact Real.exp_pos _⟩⟩)
  have f2 : ∀ k, ∀ y ∉ U, y ∈ W.pts → f k y = -sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k) := fun k y hy hW => by
    rw [f1 k y (ht y hy), (hz y hy hW).self_of_nhds, zero_sub]
  have hf : ∀ k, f k ∈ B.secs (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m := fun k => by
    have hβm := sev_mem hB (-β k)
    refine mem_secs_of_at (hℓ.trans (Nat.le_succ ℓ)) (fun y => ?_) (fun x hx => ?_) fun x y hxy => ?_
    · by_cases hy : y ∈ U
      · refine (secAt_of_mem (Submodule.zero_mem (B.secs (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m)) y).congr ?_
        filter_upwards [hUo.mem_nhds hy] with z hz' using f0 k z hz'
      · have hn := a.τ.open_target.mem_nhds (ht y hy)
        by_cases hW : y ∈ W.pts
        · refine (secAt_of_mem hβm y).congr ?_
          filter_upwards [hn, hz y hy hW] with z e1 e2
          rw [f1 k z e1, e2, zero_sub, map_neg]
        · refine ⟨fun _ => ⟨NodedSurface.hloc_congr (hloc_add (hloc_of_contMDiff _ ((EndSystem.eventually_notMem hW).mono fun z hz' => Z.smooth k z hz')) (EndSystem.hloc_of_mem hβm.1 hW)) ?_, ?_⟩, fun h => absurd h hW⟩
          · filter_upwards [hn] with z e1
            rw [f1 k z e1, map_neg, sub_eq_add_neg]
          · rw [f1 k y (ht y hy), map_sub, Z.proj k y hW, sev_proj]
    · by_cases hy : x ∈ U
      · exact f0 k x hy
      · rw [f2 k x hy (Or.inl hx), (mem_maps.1 (sev_mem hB (β k)).1).2.1 x hx, neg_zero]
    · have hU : ∀ z ∈ W.pts, z ∉ W.Γ → z ∉ U := fun z hz' hΓ h => by
        obtain ⟨c, hc⟩ := mem_iUnion.1 h
        exact hΓ (cap_pt (N := N) hc hz' ▸ N.x_mem _ _)
      have e1 := hU x (W.mem_pts_left hxy) (W.disj _ hxy x (Sym2.mem_mk_left x y))
      have e2 := hU y (W.mem_pts_right hxy) (W.disj _ hxy y (Sym2.mem_mk_right x y))
      rw [f2 k x e1 (W.mem_pts_left hxy), f2 k y e2 (W.mem_pts_right hxy), (mem_maps.1 (sev_mem hB (β k)).1).2.2.1 x y hxy]
  choose s hs using fun k => exists_sec hB (hf k)
  let σ : Csts J S →ₗ[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m :=
    { toFun := s
      map_add' := fun k k' => sev_inj hB fun y => by
        rw [map_add, hs, hs, hs]
        by_cases hy : y ∈ U
        · rw [f0 _ y hy, f0 _ y hy, f0 _ y hy, add_zero]
        · rw [f1 _ y (ht y hy), f1 _ y (ht y hy), f1 _ y (ht y hy), map_add, map_add, map_add, Pi.add_apply]; abel
      map_smul' := fun c k => sev_inj hB fun y => by
        rw [RingHom.id_apply, map_smul, hs, hs]
        by_cases hy : y ∈ U
        · rw [f0 _ y hy, f0 _ y hy, smul_zero]
        · rw [f1 _ y (ht y hy), f1 _ y (ht y hy), map_smul, map_smul, map_smul, Pi.smul_apply, smul_sub] }
  refine ⟨LinearMap.toContinuousLinearMap σ, fun k b i y hy => (hs k y).trans (f0 k y (mem_iUnion.2 ⟨(b, i), hy⟩)), fun k y hy => ?_⟩
  rw [map_add]
  exact (congrArg (· + _) ((hs k y).trans (f1 k y hy))).trans (sub_add_cancel _ _)

/-- **The constants, their forms, and the sections which compare them with `β`.** For punctures which are all different there are the values `b₀ y k` of the constants and the forms `c₀ k = ∂̄ (b₀ k) + A (b₀ k)`, and a number `R₀`, such that for every surface with necks of lengths `≥ R₀` and sections `β k` with the constants as values in the necks
there are sections `σ k`, zero in the necks, with `σ k + β k = b₀ k` on the part of the surface off the necks. So `c₀ k = D (σ k + β k)` there. -/
theorem exists_cstData (hA : B.IsZeroOrder A) (hΓ : ∀ b i, (Φ b i).x ∈ W.Γ) (hU : ∀ b i, (Φ b i).x ∈ (Φ b i).U) (hinj : ∀ b i b' i', (Φ b i).x = (Φ b' i').x → (b, i) = (b', i')) (hJ : ∀ b i, (Φ b i).J₀ = J i) (hS₁ : ∀ i, (Φ true i).S = (S i).1) (hS₂ : ∀ i, (Φ false i).S = negLoop (S i).1) :
    ∃ (b₀ : X.S → Csts J S →ₗ[ℝ] F) (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) (R₀ : ℝ),
      (∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Φ b i).φ.target → b₀ (X.polar (Φ b i).φ p) k = (Φ b i).Λ (X.polar (Φ b i).φ p) ((k i).1 (tt b p.2 : S¹))) ∧
      (∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => b₀ y k) y ∧ B.P y (b₀ y k) = b₀ y k) ∧ (∀ k y, B.ev hℓ m y (c₀ k) = B.cr A (fun z => b₀ z k) y) ∧
      ∀ {X' : NodedSurface} {W' : EndSystem X'} {B' : W'.EndBundle F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) (_ : ∀ i, R₀ ≤ R i) {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (_ : N.IsCst hB hℓ β)
        {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (_ : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y),
        ∃ σ : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, (∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0) ∧
          (∀ k, ∀ y ∈ a.τ.target, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k + β k) = b₀ y k) ∧ ∀ k, ∀ y ∈ a.τ.target, B.ev hℓ m y (c₀ k) = B.ev hℓ m y (D m (σ k + β k)) := by
  obtain ⟨Z, ⟨r₁, h₁⟩, h₂⟩ := exists_cstFieldsAt (S := S) hA hΓ hU hinj hJ hS₁ hS₂
  obtain ⟨c₀, hc₀⟩ := exists_cstForms hB hA hℓ m Z
  refine ⟨fun y => LinearMap.proj y ∘ₗ Z.X, c₀, r₁ + 6, fun k b i p hp => h₁ k b i p (by linarith), fun k y hy => ⟨Z.smooth k y hy, Z.proj k y hy⟩, hc₀, ?_⟩
  intro X' W' B' A' a R N hR β hβ D hD
  obtain ⟨σ, s1, s2⟩ := exists_cstShift Z h₁ h₂ N hR hβ
  refine ⟨σ, s1, s2, fun k y hy => ?_⟩
  rw [hc₀, hD]
  refine cr_congr ?_
  filter_upwards [a.τ.open_target.mem_nhds hy] with z hz using (s2 k z hz).symm

end Pairs

end SFT.Orientation
