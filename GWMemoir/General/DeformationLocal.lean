import GWMemoir.General.DeformationAtlas

/-!
# Solving `∂̄X = σ` locally, and representatives off the special points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 15–16.  In a holomorphic chart `φ` with values in a neighbourhood of the disc
`|z| ≤ 2` the equation `∂̄X = σ` is solved by the Cauchy transform `T`: with `T₀g = Tg - Tg(0)` and a
cut-off function `β`, the field `X = β T₀(βσ)` vanishes at the centre and `∂̄X = σ` where `β = 1`.

## Main results

* `extV φ f`, `extForm hφ ht s`: a function `f`, resp. `s`, with support in `|z| ≤ 2` as a vector field,
  resp. an antilinear form `s d\bar z`, on the surface; **`isDbar_extV`**: `∂̄(extV f) = ext(∂f/∂\bar z)`.
* `solveForm`, **`solveForm_mem`**: `β g + (∂β/∂\bar z) T₀g` is in the image of `Γ₀`.
* **`exists_representative`**: for disjoint holomorphic discs around the points of a finite set `Z`, every
  class in `H¹` has a representative which vanishes on the discs of radius `3/2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Extension by zero -/

/-- The antilinear map `w ↦ s \bar w`. -/
def conjL (s : ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ s).comp conjCLE.toContinuousLinearMap

@[simp] lemma conjL_apply (s w : ℂ) : conjL s w = s * (starRingEnd ℂ) w := rfl

lemma norm_conjL_le (s : ℂ) : ‖conjL s‖ ≤ ‖s‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => by
    rw [conjL_apply, norm_mul, RCLike.norm_conj]

/-- `s ↦ s d\bar z` as a linear map. -/
def conjLL : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := conjL
      map_add' := fun a b => by ext1 w; simp [add_mul]
      map_smul' := fun r a => by ext1 w; simp [mul_assoc] }

lemma conjLL_apply (s : ℂ) : conjLL s = conjL s := rfl

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S}
  {φ : OpenPartialHomeomorph X.S ℂ}

open Classical in
/-- The vector field which is `f` in the chart `φ`, and zero elsewhere. -/
def extV (φ : OpenPartialHomeomorph X.S ℂ) (f : ℂ → ℂ) (x : X.S) : E2 :=
  if x ∈ φ.source then dci φ x (f (φ x)) else 0

open Classical in
/-- The field of endomorphisms which is `s d\bar z` in the chart `φ`, and zero elsewhere. -/
def extE (φ : OpenPartialHomeomorph X.S ℂ) (s : ℂ → ℂ) (x : X.S) : E2 →L[ℝ] E2 :=
  if x ∈ φ.source then (dci φ x).comp ((conjL (s (φ x))).comp (dc φ x)) else 0

lemma extV_off (f : ℂ → ℂ) {x : X.S} (hx : x ∉ φ.source) : extV φ f x = 0 := if_neg hx

lemma extE_off (s : ℂ → ℂ) {x : X.S} (hx : x ∉ φ.source) : extE φ s x = 0 := if_neg hx

lemma extV_on (f : ℂ → ℂ) {x : X.S} (hx : x ∈ φ.source) : extV φ f x = dci φ x (f (φ x)) :=
  if_pos hx

lemma extE_on (s : ℂ → ℂ) {x : X.S} (hx : x ∈ φ.source) :
    extE φ s x = (dci φ x).comp ((conjL (s (φ x))).comp (dc φ x)) := if_pos hx

lemma readV_extV (hφ : SmoothChart φ) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ φ.target) :
    readV φ (extV φ f) z = f z := by
  rw [readV, extV_on f (φ.map_target hz), hφ.dc_dci (φ.map_target hz), φ.right_inv hz]

lemma readE_extE (hφ : SmoothChart φ) (s : ℂ → ℂ) {z : ℂ} (hz : z ∈ φ.target) :
    readE φ (extE φ s) z = conjL (s z) := by
  have hx := φ.map_target hz
  ext1 w
  rw [readE, extE_on s hx]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hφ.dc_dci hx, hφ.dc_dci hx, φ.right_inv hz]

/-- Points off the chart have neighbourhoods which avoid the disc of radius `2`. -/
lemma eventually_off_chart (ht : closedBall 0 2 ⊆ φ.target) {x : X.S} (hx : x ∉ φ.source) :
    ∀ᶠ y in 𝓝 x, y ∈ φ.source → 2 < ‖φ y‖ := by
  have hK : IsClosed (φ.symm '' closedBall 0 2) :=
    ((isCompact_closedBall (0 : ℂ) 2).image_of_continuousOn (φ.continuousOn_symm.mono ht)).isClosed
  have hx' : x ∉ φ.symm '' closedBall 0 2 := by
    rintro ⟨z, hz, rfl⟩
    exact hx (φ.map_target (ht hz))
  filter_upwards [hK.isOpen_compl.mem_nhds hx'] with y hy hys
  by_contra h
  exact hy ⟨φ y, mem_closedBall_zero_iff.2 (not_lt.1 h), φ.left_inv hys⟩

lemma extV_eventually (ht : closedBall 0 2 ⊆ φ.target) {f : ℂ → ℂ} (h0 : ∀ z, 2 < ‖z‖ → f z = 0)
    {x : X.S} (hx : x ∉ φ.source) : extV φ f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [eventually_off_chart ht hx] with y hy
  by_cases h : y ∈ φ.source
  · rw [extV_on f h, h0 _ (hy h), map_zero]
  · exact extV_off f h

lemma extE_eventually (ht : closedBall 0 2 ⊆ φ.target) {f : ℂ → ℂ} (h0 : ∀ z, 2 < ‖z‖ → f z = 0)
    {x : X.S} (hx : x ∉ φ.source) : extE φ f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [eventually_off_chart ht hx] with y hy
  by_cases h : y ∈ φ.source
  · rw [extE_on f h, h0 _ (hy h)]
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, conjL_apply, zero_mul, map_zero]
    rfl
  · exact extE_off f h

lemma smooth_extV (hφ : SmoothChart φ) (ht : closedBall 0 2 ⊆ φ.target) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ z, 2 < ‖z‖ → f z = 0) : SmoothVectorField (extV φ f) := by
  refine smoothVectorField_of_read (F := ℂ) fun x => ?_
  by_cases hx : x ∈ φ.source
  · refine ⟨φ, hφ, hx, hf.contDiffAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
    exact readV_extV hφ f hz
  · obtain ⟨ψ, hψ, hx'⟩ := exists_holChart X X.j x
    refine ⟨ψ, hψ.smoothChart, hx', ?_⟩
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      ((readV_congr ψ hx' (extV_eventually ht h0 hx)).trans (Eventually.of_forall fun z => ?_))
    exact map_zero (dc ψ (ψ.symm z))

lemma smooth_extE (hφ : HolChart k φ) (ht : closedBall 0 2 ⊆ φ.target) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ z, 2 < ‖z‖ → f z = 0) : SmoothField (extE φ f) := by
  refine smoothField_of_read (F := ℂ) fun x => ?_
  by_cases hx : x ∈ φ.source
  · refine ⟨φ, hφ.smoothChart, hx,
      (conjLL.contDiff.comp hf).contDiffAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
    exact readE_extE hφ.smoothChart f hz
  · obtain ⟨ψ, hψ, hx'⟩ := exists_holChart X k x
    refine ⟨ψ, hψ.smoothChart, hx', ?_⟩
    refine (contDiffAt_const (c := (0 : ℂ →L[ℝ] ℂ))).congr_of_eventuallyEq
      ((readE_congr ψ hx' (extE_eventually ht h0 hx)).trans (Eventually.of_forall fun z => ?_))
    ext1 w
    exact map_zero (dc ψ (ψ.symm z))

/-- The antilinear form `s d\bar z`, extended by zero. -/
def extForm (hφ : HolChart k φ) (ht : closedBall 0 2 ⊆ φ.target) (s : ℂ → ℂ)
    (hs : ContDiff ℝ ∞ s) (h0 : ∀ z, 2 < ‖z‖ → s z = 0) : Omega01 k :=
  Omega01.mk (extE φ s) (smooth_extE hφ ht hs h0) fun x v => by
    by_cases hx : x ∈ φ.source
    · rw [extE_on s hx]
      simp only [ContinuousLinearMap.comp_apply, conjL_apply]
      have h1 : dc φ x (k.J x v) = I * dc φ x v := hφ.holo x hx v
      rw [h1, ← hφ.dci_I hx, ← map_neg]
      congr 1
      rw [map_mul, conj_I]; ring
    · rw [extE_off s hx]; simp

lemma extForm_val (hφ : HolChart k φ) (ht : closedBall 0 2 ⊆ φ.target) (s : ℂ → ℂ)
    (hs : ContDiff ℝ ∞ s) (h0 : ∀ z, 2 < ‖z‖ → s z = 0) :
    (extForm hφ ht s hs h0).val = extE φ s := rfl

lemma dbar_support {f : ℂ → ℂ} (h0 : ∀ z, 2 < ‖z‖ → f z = 0) (z : ℂ) (hz : 2 < ‖z‖) :
    dbar nodeKS_J f z = 0 := by
  have h : f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw using h0 w hw
  rw [dbar_congr h, nodeKS_dbar_holo (differentiableAt_const _)]

/-- **`∂̄` of a vector field given in a chart.** -/
theorem isDbar_extV (hφ : HolChart k φ) (ht : closedBall 0 2 ⊆ φ.target) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ z, 2 < ‖z‖ → f z = 0) :
    IsDbar k (extV φ f) (extForm hφ ht (dbar nodeKS_J f) (nodeKS_contDiff_dbar hf)
      (dbar_support h0)).val := by
  have hs := hφ.smoothChart
  refine isDbar_of_coeff (smooth_extV hs ht hf h0) _ fun x => ?_
  by_cases hx : x ∈ φ.source
  · refine ⟨φ, hφ, hx, ?_⟩
    have h1 : readV φ (extV φ f) =ᶠ[𝓝 (φ x)] f := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
      exact readV_extV hs f hz
    rw [dbar_congr h1, extForm_val, coeff, readE_extE hs _ (φ.map_source hx), conjL_apply, map_one,
      mul_one]
  · obtain ⟨ψ, hψ, hx'⟩ := exists_holChart X k x
    refine ⟨ψ, hψ, hx', ?_⟩
    have h1 : readV ψ (extV φ f) =ᶠ[𝓝 (ψ x)] fun _ => 0 :=
      (readV_congr ψ hx' (extV_eventually ht h0 hx)).trans
        (Eventually.of_forall fun z => map_zero (dc ψ (ψ.symm z)))
    rw [dbar_congr h1, nodeKS_dbar_holo (differentiableAt_const _), extForm_val, coeff,
      readE_apply hx', extE_off _ hx]
    exact (map_zero (dc ψ x)).symm

/-! ## 2. The local solution -/

/-- `T₀g = Tg - Tg(0)`. -/
def cauchy0 (g : ℂ → ℂ) (z : ℂ) : ℂ := cauchyT nodeKS_J g z - cauchyT nodeKS_J g 0

lemma cauchy0_zero (g : ℂ → ℂ) : cauchy0 g 0 = 0 := sub_self _

lemma contDiff_cauchy0 {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (h0 : ∀ z, 2 < ‖z‖ → g z = 0) :
    ContDiff ℝ ∞ (cauchy0 g) :=
  (contDiff_cauchyT hg (hasCompactSupport_of_disc h0)).sub contDiff_const

lemma dbar_cauchy0 {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (h0 : ∀ z, 2 < ‖z‖ → g z = 0) (z : ℂ) :
    dbar nodeKS_J (cauchy0 g) z = g z := by
  have h1 := contDiff_cauchyT (J₀ := nodeKS_J) hg (hasCompactSupport_of_disc h0)
  have h2 := DiscAtlas.dbar_sub' (f := cauchyT nodeKS_J g) (g := fun _ => cauchyT nodeKS_J g 0) (z := z)
    (h1.differentiable (by simp) z) (differentiableAt_const _)
  refine h2.trans ?_
  rw [nodeKS_dbar_holo (differentiableAt_const _), sub_zero]
  exact dbar_cauchyT nodeKS_J_sq (hg.of_le (by simp)) (hasCompactSupport_of_disc h0) z

lemma bumpBar_eq_zero_of_le {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) : bumpBar z = 0 := by
  have h1 : closure (ball (0 : ℂ) (3 / 2)) ⊆ bumpBar ⁻¹' {0} :=
    closure_minimal (fun w hw => bumpBar_eq_zero (mem_ball_zero_iff.1 hw))
      (isClosed_singleton.preimage contDiff_bumpBar.continuous)
  rw [closure_ball _ (by norm_num)] at h1
  exact h1 (mem_closedBall_zero_iff.2 hz)

/-- The coefficient `β g + (∂β/∂\bar z) T₀ g`. -/
def solveCoeff (g : ℂ → ℂ) (z : ℂ) : ℂ := cutDisc g z + bumpBar z * cauchy0 g z

lemma contDiff_cutDisc' {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (cutDisc g) :=
  contDiff_cutDisc isOpen_univ hg.contDiffOn (subset_univ _)

lemma contDiff_solveCoeff {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (h0 : ∀ z, 2 < ‖z‖ → g z = 0) :
    ContDiff ℝ ∞ (solveCoeff g) :=
  (contDiff_cutDisc' hg).add (contDiff_bumpBar.mul (contDiff_cauchy0 hg h0))

lemma solveCoeff_support (g : ℂ → ℂ) (z : ℂ) (hz : 2 < ‖z‖) : solveCoeff g z = 0 := by
  rw [solveCoeff, cutDisc_eq_zero _ hz.le, bumpBar_eq_zero' hz, zero_mul, add_zero]

/-- The form `∂̄(β T₀g)`. -/
def solveForm (hφ : HolChart k φ) (ht : closedBall 0 2 ⊆ φ.target) (g : ℂ → ℂ)
    (hg : ContDiff ℝ ∞ g) (h0 : ∀ z, 2 < ‖z‖ → g z = 0) : Omega01 k :=
  extForm hφ ht (solveCoeff g) (contDiff_solveCoeff hg h0) (solveCoeff_support g)

/-- **`∂̄(β T₀ g)` is the image of a field which vanishes at the centre.** -/
theorem solveForm_mem (hφ : HolChart k φ) (ht : closedBall 0 2 ⊆ φ.target) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (h0 : ∀ z, 2 < ‖z‖ → g z = 0) {Z : Set X.S}
    (hZ : ∀ x ∈ Z, x ∈ φ.source → φ x = 0) : solveForm hφ ht g hg h0 ∈ imDbar k Z := by
  have hf := contDiff_cutDisc' (contDiff_cauchy0 hg h0)
  have hf0 : ∀ z, 2 < ‖z‖ → cutDisc (cauchy0 g) z = 0 := fun z hz => cutDisc_eq_zero _ hz.le
  refine ⟨extV φ (cutDisc (cauchy0 g)), ⟨smooth_extV hφ.smoothChart ht hf hf0,
    fun x hx => ?_⟩, ?_⟩
  · by_cases hxs : x ∈ φ.source
    · rw [extV_on _ hxs, hZ x hx hxs, cutDisc, cauchy0_zero, smul_zero, map_zero]
    · exact extV_off _ hxs
  · have h1 := isDbar_extV hφ ht hf hf0
    have e : dbar nodeKS_J (cutDisc (cauchy0 g)) = solveCoeff g := funext fun z => by
      rw [dbar_cutDisc fun _ => (contDiff_cauchy0 hg h0).differentiable (by simp) z, solveCoeff]
      congr 1
      rw [cutDisc, cutDisc, dbar_cauchy0 hg h0]
    rw [extForm_val, e] at h1
    exact h1

/-- The cut-off coefficient of a form in a chart. -/
lemma contDiff_cutCoeff (hφ : HolChart k φ) (ht : closedBall 0 2 ⊆ φ.target) (A : Omega01 k) :
    ContDiff ℝ ∞ (cutDisc (coeff φ A.val)) :=
  contDiff_cutDisc φ.open_target (DiscAtlas.contDiffOn_coeff hφ.smoothChart A.smooth) ht

/-- An antilinear form is determined by its coefficient. -/
lemma val_eq_ext (hφ : HolChart k φ) (A : Omega01 k) {x : X.S} (hx : x ∈ φ.source) {s : ℂ → ℂ}
    (h : s (φ x) = coeff φ A.val (φ x)) : A.val x = extE φ s x := by
  ext1 v
  refine hφ.dC_injective hx ?_
  change dc φ x (A.val x v) = dc φ x (extE φ s x v)
  have h1 := readE_antilinear hφ A (φ.map_source hx) (dc φ x v)
  rw [readE_apply hx, hφ.smoothChart.dci_dc hx] at h1
  rw [h1, extE_on s hx]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hφ.smoothChart.dc_dci hx, conjL_apply, h]

/-! ## 3. Representatives which vanish near the special points -/

/-- **Every class has a representative which vanishes near the special points**: for a finite set `Z` and
disjoint holomorphic discs `φ_z` centred at the points `z ∈ Z`, every `A` differs by an element of
`∂̄Γ₀` from a form which vanishes where `|φ_z| ≤ 3/2`. -/
theorem exists_representative {Z : Set X.S} [Finite Z] (φ : Z → OpenPartialHomeomorph X.S ℂ)
    (hφ : ∀ z, HolChart k (φ z)) (ht : ∀ z, closedBall 0 2 ⊆ (φ z).target)
    (h0 : ∀ z : Z, φ z z.1 = 0) (hm : ∀ z : Z, z.1 ∈ (φ z).source)
    (hd : ∀ z z', z ≠ z' → Disjoint (φ z).source (φ z').source) (A : Omega01 k) :
    ∃ B : Omega01 k, H1.mk k Z B = H1.mk k Z A ∧
      ∀ z, ∀ x ∈ (φ z).source, ‖φ z x‖ ≤ 3 / 2 → B.val x = 0 := by
  classical
  have := Fintype.ofFinite Z
  have hg := fun z => contDiff_cutCoeff (hφ z) (ht z) A
  have hg0 : ∀ z w, 2 < ‖w‖ → cutDisc (coeff (φ z) A.val) w = 0 := fun z w hw =>
    cutDisc_eq_zero _ hw.le
  set S : Z → Omega01 k := fun z => solveForm (hφ z) (ht z) _ (hg z) (hg0 z) with hS
  have hSm : ∑ z, S z ∈ imDbar k Z := Submodule.sum_mem _ fun z _ =>
    solveForm_mem (hφ z) (ht z) (hg z) (hg0 z) fun x hx hxs => by
      by_cases hxz : (⟨x, hx⟩ : Z) = z
      · rw [← hxz]; exact h0 ⟨x, hx⟩
      · exact (Set.disjoint_left.1 (hd _ _ hxz) (hm ⟨x, hx⟩) hxs).elim
  have hval : ∀ (s : Finset Z) (x : X.S), (∑ z ∈ s, S z).val x = ∑ z ∈ s, (S z).val x := by
    intro s x
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  refine ⟨A - ∑ z, S z, ?_, fun z x hx hxz => ?_⟩
  · refine (Submodule.Quotient.eq _).2 ?_
    rw [sub_sub_cancel_left]
    exact Submodule.neg_mem _ hSm
  · have h1 : (A - ∑ z, S z).val x = A.val x - (∑ z, S z).val x := rfl
    rw [h1, hval, Finset.sum_eq_single z, sub_eq_zero]
    · refine val_eq_ext (hφ z) A hx ?_
      rw [solveCoeff, cutDisc_eq _ hxz, cutDisc_eq _ hxz]
      rw [bumpBar_eq_zero_of_le hxz, zero_mul, add_zero]
    · intro z' _ hz'
      exact extE_off _ fun h => Set.disjoint_left.1 (hd _ _ hz') h hx
    · exact fun h => (h (Finset.mem_univ _)).elim

end GWMemoir.General
