import SFT.Fredholm.FrameIndex

/-!
# Different weights at the two ends of the cylinder

In the Lectures the weight `δ_m(γ)` depends on the periodic orbit `γ` (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 18.21), so on
`ℝ × S¹` there is a weight `a` for `s → -∞` and another weight `b` for `s → ∞`.  Here `H^{k;a,b}` is the space of the functions `h` with

  `χ₋ h ∈ H^{k,a}` and `χ₊ h ∈ H^{k,b}`,   `χ₋ + χ₊ = 1`, `χ₋ = 1` for `s ≤ -1`, `χ₊ = 1` for `s ≥ 1`,

where `H^{k,d}` has the weight `e^{d|s|}`.  It is contained in `H^{k,min(a,b)}`.

* `Cl k d f`: the function `f` is of class `H^{k,d}`; `Cl.of_compact`: multiplied by a function with compact support it is of class `H^{k,b}` for all `b ≥ 0`.
* `CROp.Tan₂ k a b`: **the sections of class `H^{k;a,b}`** of the bundle of an operator `D = P(∂_s + j ∂_t + c)`, a Banach space; `CROp.mem_Tan₂`.
* `CROp.full₂`: **the operator `(h, z) ↦ D(h + X_z)`** from `H^{k+1;a,b} ⊕ C` to `H^{k;a,b}`; it is the restriction of the operator for `min(a,b)`.
* **`CROp.index_full₂`**: if solutions have the decay of the right side (`CROp.RegAt`), both operators have the same kernel and isomorphic cokernels, so the same index.
* `index_restrict`: the lemma on Fredholm operators behind it.

This elementary argument is ours.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Fredholm

/-! ### Restriction of a Fredholm operator to dense subspaces -/

section Restrict

variable {E F E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- A bounded operator which maps a Banach space `E₂ → E` into a Banach space `F₂ ⊂ F` is bounded as an operator `E₂ → F₂`. -/
theorem exists_restrict [CompleteSpace E₂] [CompleteSpace F₂] (T : E →L[ℝ] F) (i : E₂ →L[ℝ] E) (j : F₂ →L[ℝ] F) (hj : Injective j)
    (h : ∀ x, ∃ y, j y = T (i x)) : ∃ T₂ : E₂ →L[ℝ] F₂, ∀ x, j (T₂ x) = T (i x) := by
  choose t ht using h
  let L : E₂ →ₗ[ℝ] F₂ :=
    { toFun := t
      map_add' := fun x y => hj (by simp only [ht, map_add])
      map_smul' := fun c x => hj (by simp only [ht, map_smul, RingHom.id_apply]) }
  have hL : Continuous L := L.continuous_of_seq_closed_graph fun v x w hv hw => hj (by
    have h1 := (j.continuous.tendsto w).comp hw
    have h2 := ((T.comp i).continuous.tendsto x).comp hv
    have h3 : (j ∘ ⇑L ∘ v) = ⇑(T.comp i) ∘ v := funext fun n => ht (v n)
    rw [← comp_assoc] at h1
    rw [show ((⇑j ∘ ⇑L) ∘ v) = ⇑(T.comp i) ∘ v from h3] at h1
    exact (tendsto_nhds_unique h1 h2).trans (ht x).symm)
  exact ⟨⟨L, hL⟩, ht⟩

/-- **The index of a restriction.**  Let `T₂ : E₂ → F₂` be the restriction of `T : E → F`, where `F₂` is dense in `F` and every solution of `T x = y` with
`y ∈ F₂` lies in `E₂`.  If `T` has a finite index and a closed image, so has `T₂`, and the indices are equal. -/
theorem index_restrict {T : E →L[ℝ] F} {T₂ : E₂ →L[ℝ] F₂} (i : E₂ →L[ℝ] E) (j : F₂ →L[ℝ] F) (hi : Injective i) (hj : Injective j)
    (h : ∀ x, j (T₂ x) = T (i x)) (hd : DenseRange j) (reg : ∀ x y, T x = j y → ∃ x₂, i x₂ = x) (hT : HasFiniteIndex T.toLinearMap)
    (hc : IsClosed (T.range : Set F)) : HasFiniteIndex T₂.toLinearMap ∧ IsClosed (T₂.range : Set F₂) ∧ fredholmIndex T₂ = fredholmIndex T := by
  have hr : ∀ y, j y ∈ T.range ↔ y ∈ T₂.range := fun y => by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨x₂, rfl⟩ := reg x y hx
      exact ⟨x₂, hj ((h x₂).trans hx)⟩
    · rintro ⟨x, rfl⟩; exact ⟨i x, (h x).symm⟩
  let f₁ : LinearMap.ker T₂.toLinearMap →ₗ[ℝ] LinearMap.ker T.toLinearMap := i.toLinearMap.restrict fun x hx => by
    have hx' : T₂ x = 0 := hx
    change T (i x) = 0
    rw [← h, hx', map_zero]
  have b₁ : Bijective f₁ := by
    refine ⟨fun x y hxy => Subtype.ext (hi (congrArg Subtype.val hxy)), fun x => ?_⟩
    have hx : T x.1 = 0 := x.2
    obtain ⟨x₂, h2⟩ := reg x.1 0 (by rw [hx, map_zero])
    exact ⟨⟨x₂, hj (show j (T₂ x₂) = j 0 by rw [h, h2, hx, map_zero])⟩, Subtype.ext h2⟩
  have hle : LinearMap.range T₂.toLinearMap ≤ (LinearMap.range T.toLinearMap).comap j.toLinearMap := fun y hy => (hr y).2 hy
  let f₂ := (LinearMap.range T₂.toLinearMap).mapQ (LinearMap.range T.toLinearMap) j.toLinearMap hle
  have b₂ : Bijective f₂ := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      have h1 : (LinearMap.range T.toLinearMap).mkQ (j y) = 0 := hq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hr y).1 h1)
    · have : IsClosed ((LinearMap.range T.toLinearMap : Submodule ℝ F) : Set F) := hc
      have := hT.finite_coker
      have h1 : DenseRange fun y => (LinearMap.range T.toLinearMap).mkQL (j y) :=
        (Submodule.mkQ_surjective _).denseRange.comp hd (LinearMap.range T.toLinearMap).mkQL.continuous
      have h2 : (LinearMap.range f₂ : Set (F ⧸ LinearMap.range T.toLinearMap)) = univ := by
        rw [← (Submodule.closed_of_finiteDimensional (LinearMap.range f₂)).closure_eq]
        refine (h1.mono ?_).closure_eq
        rintro _ ⟨y, rfl⟩
        exact ⟨Submodule.Quotient.mk y, rfl⟩
      exact range_eq_univ.1 h2
  let e₁ := LinearEquiv.ofBijective f₁ b₁
  let e₂ := LinearEquiv.ofBijective f₂ b₂
  have := hT.finite_ker
  have := hT.finite_coker
  refine ⟨⟨Module.Finite.equiv e₁.symm, Module.Finite.equiv e₂.symm⟩, ?_, ?_⟩
  · have h1 : (T₂.range : Set F₂) = j ⁻¹' T.range := Set.ext fun y => (hr y).symm
    rw [h1]; exact hc.preimage j.continuous
  · change linIndex _ = linIndex _
    rw [linIndex, linIndex, e₁.finrank_eq, e₂.finrank_eq]

end Restrict

/-! ### Functions of class `H^{k,d}` -/

variable {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {k : ℕ} {d a b c : ℝ} {hd : 0 ≤ d}

/-- **`f` is of class `H^{k,d}`**, `d ≥ 0`: it is equal almost everywhere to an element of this space. -/
def Cl (k : ℕ) (d : ℝ) (f : ℝ × ℝ → κ → ℝ) : Prop := ∃ (hd : 0 ≤ d) (u : κ → Polyfold.CylinderSobolev.H k hd), ∀ᵐ y ∂cyl, vl u y = f y

namespace Cl

variable {f g : ℝ × ℝ → κ → ℝ}

theorem of_vl (u : κ → Polyfold.CylinderSobolev.H k hd) : Cl k d (vl u) := ⟨hd, u, .of_forall fun _ => rfl⟩

theorem congr (h : Cl k d f) (e : ∀ᵐ y ∂cyl, f y = g y) : Cl k d g := by
  obtain ⟨hd, u, hu⟩ := h
  exact ⟨hd, u, by filter_upwards [hu, e] with y e1 e2 using e1.trans e2⟩

theorem add (h : Cl k d f) (h' : Cl k d g) : Cl k d fun y => f y + g y := by
  obtain ⟨hd, u, hu⟩ := h
  obtain ⟨_, v, hv⟩ := h'
  exact ⟨hd, u + v, by filter_upwards [vl_add u v, hu, hv] with y e1 e2 e3; rw [e1, e2, e3]⟩

theorem mul {A : ℝ × ℝ → (κ → ℝ) →L[ℝ] (ν → ℝ)} (hA : IsCoefL A) (h : Cl k d f) : Cl k d fun y => A y (f y) := by
  obtain ⟨hd, u, hu⟩ := h
  exact ⟨hd, mulL k hd A hA u, by filter_upwards [vl_mulL hA u, hu] with y e1 e2; rw [e1, e2]⟩

theorem neg (h : Cl k d f) : Cl k d fun y => -f y := by
  obtain ⟨hd, u, hu⟩ := h
  exact ⟨hd, (-1 : ℝ) • u, by filter_upwards [vl_smul (-1) u, hu] with y e1 e2; rw [e1, e2, neg_one_smul]⟩

theorem mono {k' : ℕ} (h : Cl k' b f) (hk : k ≤ k') (hd : 0 ≤ d) (hdb : d ≤ b) : Cl k d f := by
  obtain ⟨hb, u, hu⟩ := h
  exact ⟨hd, fun i => inclH hd hb hk hdb (u i), hu⟩

theorem of_smoothW (hd : 0 ≤ d) (hf : ∀ i, SmoothW d fun x => f x i) : Cl k d f := ⟨hd, mkN k hd f hf, vl_mkN hf⟩

/-- **After multiplication by a function with compact support, every weight is allowed.** -/
theorem of_compact (h : Cl k d f) {χ : ℝ → ℝ} (hχ : ExpEnds χ 0 0 0 0) (hb : 0 ≤ b) : Cl k b fun y => χ y.1 • f y := by
  obtain ⟨hd, u, hu⟩ := h
  have h1 : ∀ i, ∃ v : Polyfold.CylinderSobolev.H k hb, valCLM k hb v =ᵐ[cyl] fun x => χ x.1 * valCLM k hd (u i) x := fun i => by
    obtain ⟨v, hv⟩ := glue_memH isCutoff_stdCutoff hb (hχ.memW (a := b) (.inl rfl) (.inl rfl) (u i)) (hχ.memW (a := -b) (.inl rfl) (.inl rfl) (u i))
    refine ⟨v, hv.trans (.of_forall fun x => ?_)⟩
    have := isCutoff_stdCutoff.symm x.1
    simp only; rw [← add_mul, this, one_mul]
  choose v hv using h1
  refine ⟨hb, v, ?_⟩
  filter_upwards [ae_all_iff.2 hv, hu] with y e1 e2
  refine funext fun i => (e1 i).trans ?_
  rw [Pi.smul_apply, ← e2]; rfl

end Cl

/-! ### The two cut-off functions -/

/-- **`χ₋` and `χ₊`** are `stdCutoff s` and `stdCutoff (-s)`: `false` is the end `s → -∞`, `true` the end `s → ∞`. -/
def chi (e : Bool) (s : ℝ) : ℝ := bif e then stdCutoff (-s) else stdCutoff s

theorem chi_add (s : ℝ) : chi false s + chi true s = 1 := (add_comm _ _).trans (isCutoff_stdCutoff.symm s)

theorem contDiff_chi (e : Bool) : ContDiff ℝ ∞ (chi e) := by
  cases e
  · exact isCutoff_stdCutoff.smooth
  · exact isCutoff_stdCutoff.smooth.comp contDiff_neg

theorem mult_chi (e : Bool) (m : ℕ) : Mult m (chi e) := by
  cases e
  · have h := mult_cutM isCutoff_stdCutoff 0 m; simp only [zero_add] at h; exact h
  · have h := mult_cutP isCutoff_stdCutoff 0 m; simp only [zero_sub] at h; exact h

theorem isCoef_chi (e : Bool) : IsCoef fun x : ℝ × ℝ => chi e x.1 := isCoef_of_s (mult_chi e)

theorem isCoefL_smul {f : ℝ × ℝ → ℝ} (hf : IsCoef f) : IsCoefL fun x => f x • ContinuousLinearMap.id ℝ (κ → ℝ) := fun j i => by
  have h := hf.mul (IsCoef.const ((Pi.single i 1 : κ → ℝ) j))
  exact h

theorem chi_false_right {s : ℝ} (h : 1 ≤ s) : chi false s = 0 := stdCutoff_zero h

theorem chi_true_left {s : ℝ} (h : s ≤ -1) : chi true s = 0 := stdCutoff_zero (by linarith)

/-- `χ_±'` has support in `[-1, 1]`. -/
theorem expEnds_deriv_chi (e : Bool) : ExpEnds (deriv (chi e)) 0 0 0 0 := by
  have h0 : ∀ {s c : ℝ} {f : ℝ → ℝ}, f =ᶠ[𝓝 s] (fun _ => c) → deriv f s = 0 * Real.exp (0 * s) := fun h => by rw [h.deriv_eq]; simp
  have h1 : ∀ s : ℝ, 1 < s → stdCutoff s = 0 := fun s hs => stdCutoff_zero hs.le
  have h2 : ∀ s : ℝ, s < -1 → stdCutoff s = 1 := fun s hs => isCutoff_stdCutoff.one_of_le s hs.le
  refine ⟨(contDiff_infty_iff_deriv.1 (contDiff_chi e)).2, fun s hs => ?_, fun s hs => ?_⟩
  · cases e
    · exact h0 (c := 0) (by filter_upwards [lt_mem_nhds hs] with t ht using h1 t ht)
    · exact h0 (c := 1) (by filter_upwards [lt_mem_nhds hs] with t ht using h2 (-t) (by linarith))
  · cases e
    · exact h0 (c := 1) (by filter_upwards [gt_mem_nhds hs] with t ht using h2 t ht)
    · exact h0 (c := 0) (by filter_upwards [gt_mem_nhds hs] with t ht using h1 (-t) (by linarith))

/-! ### The operator and the cut-off functions -/

namespace CROp

variable (T : CROp κ)

/-- `D` does not depend on the weight. -/
theorem vl_op_congr {hb : 0 ≤ b} {u : κ → Polyfold.CylinderSobolev.H (k + 1) hd} {v : κ → Polyfold.CylinderSobolev.H (k + 1) hb} (h : ∀ᵐ y ∂cyl, vl u y = vl v y) :
    ∀ᵐ y ∂cyl, vl (T.op k hd u) y = vl (T.op k hb v) y := by
  have h1 : ∀ i, valCLM (k + 1) hd (u i) = valCLM (k + 1) hb (v i) := fun i => Lp.ext (by filter_upwards [h] with y e using congrFun e i)
  have h2 : vl (dsN κ k hd u) = vl (dsN κ k hb v) := funext fun y => funext fun i => congrArg (fun f : Lp ℝ 2 cyl => f y) (val_dsH_eq (u i) (v i) (h1 i))
  have h3 : vl (dtN κ k hd u) = vl (dtN κ k hb v) := funext fun y => funext fun i => congrArg (fun f : Lp ℝ 2 cyl => f y) (val_dtH_eq (u i) (v i) (h1 i))
  filter_upwards [T.vl_op u, T.vl_op v, h] with y e1 e2 e3
  rw [e1, e2, e3, h2, h3]

/-- `D (χ h) = χ D h + χ' h`. -/
theorem vl_op_chi (e : Bool) {h : κ → Polyfold.CylinderSobolev.H (k + 1) hd} (hh : h ∈ T.Tan (k + 1) hd) :
    ∀ᵐ y ∂cyl, vl (T.op k hd (mulL (k + 1) hd _ (isCoefL_smul (isCoef_chi e)) h)) y = chi e y.1 • vl (T.op k hd h) y + deriv (chi e) y.1 • vl h y := by
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => chi e x.1 • ContinuousLinearMap.id ℝ (κ → ℝ) := ((contDiff_chi e).comp contDiff_fst).smul contDiff_const
  have hf : ∀ (y w : ℝ × ℝ) (v : κ → ℝ), fderiv ℝ (fun x : ℝ × ℝ => chi e x.1 • ContinuousLinearMap.id ℝ (κ → ℝ)) y w v = (w.1 * deriv (chi e) y.1) • v := fun y w v => by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => chi e x.1) _ y := (((contDiff_chi e).differentiable (by simp) y.1).hasDerivAt.hasFDerivAt).comp y hasFDerivAt_fst
    rw [(h1.smul_const (ContinuousLinearMap.id ℝ (κ → ℝ))).fderiv]; simp
  filter_upwards [T.vl_op (k := k) (hd := hd) (mulL (k + 1) hd _ (isCoefL_smul (isCoef_chi e)) h), T.vl_op h, vl_dsN_mulL (isCoefL_smul (isCoef_chi e)) hs h,
    vl_dtN_mulL (isCoefL_smul (isCoef_chi e)) hs h, vl_mulL (isCoefL_smul (isCoef_chi e)) h, T.mem_Tan.1 hh] with y e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4, e5, hf, hf]
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, one_mul, zero_mul, zero_smul, add_zero, map_add, map_smul, smul_add, e6]
  abel

/-- The class of `χ D h` is that of `D (χ h)`, for every weight. -/
theorem cl_chi_iff (e : Bool) (hb : 0 ≤ b) {h : κ → Polyfold.CylinderSobolev.H (k + 1) hd} (hh : h ∈ T.Tan (k + 1) hd) :
    Cl k b (fun y => chi e y.1 • vl (T.op k hd h) y) ↔ Cl k b (vl (T.op k hd (mulL (k + 1) hd _ (isCoefL_smul (isCoef_chi e)) h))) := by
  have h1 : Cl k b fun y => deriv (chi e) y.1 • vl h y := ((Cl.of_vl h).mono (Nat.le_succ k) hd le_rfl).of_compact (expEnds_deriv_chi e) hb
  constructor
  · intro h2
    refine (h2.add h1).congr ?_
    filter_upwards [T.vl_op_chi e hh] with y e1 using e1.symm
  · intro h2
    refine (h2.add h1.neg).congr ?_
    filter_upwards [T.vl_op_chi e hh] with y e1
    rw [e1, add_neg_cancel_right]

/-! ### The spaces -/

/-- The inclusion for two weights `d ≤ c`. -/
def _root_.SFT.Fredholm.incN (κ : Type) [Fintype κ] (k : ℕ) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hdc : d ≤ c) : (κ → Polyfold.CylinderSobolev.H k hc) →L[ℝ] (κ → Polyfold.CylinderSobolev.H k hd) :=
  ContinuousLinearMap.pi fun i => (inclH hd hc le_rfl hdc).comp (ContinuousLinearMap.proj i)

variable (k) in
/-- The conditions `h₋ = χ₋ h`, `h₊ = χ₊ h` in `H^{k,min(a,b)}`. -/
def cond₂ (ha : 0 ≤ a) (hb : 0 ≤ b) : (T.Tan k (le_min ha hb) × (κ → Polyfold.CylinderSobolev.H k ha) × (κ → Polyfold.CylinderSobolev.H k hb)) →L[ℝ]
    (κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) × (κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) :=
  let p₀ := (T.Tan k (le_min ha hb)).subtypeL.comp (ContinuousLinearMap.fst ℝ (T.Tan k (le_min ha hb)) ((κ → Polyfold.CylinderSobolev.H k ha) × (κ → Polyfold.CylinderSobolev.H k hb)))
  let p₁ := (ContinuousLinearMap.snd ℝ (T.Tan k (le_min ha hb)) ((κ → Polyfold.CylinderSobolev.H k ha) × (κ → Polyfold.CylinderSobolev.H k hb)))
  ContinuousLinearMap.prod
    ((incN κ k (le_min ha hb) ha (min_le_left a b)).comp ((ContinuousLinearMap.fst ℝ _ _).comp p₁) - (mulL k (le_min ha hb) _ (isCoefL_smul (isCoef_chi false))).comp p₀)
    ((incN κ k (le_min ha hb) hb (min_le_right a b)).comp ((ContinuousLinearMap.snd ℝ _ _).comp p₁) - (mulL k (le_min ha hb) _ (isCoefL_smul (isCoef_chi true))).comp p₀)

variable (k) in
/-- **The sections of class `H^{k;a,b}`**: with the weight `a` for `s → -∞` and `b` for `s → ∞`.  The elements are written as `(h, χ₋ h, χ₊ h)`, which gives the
norm `max(‖h‖_{k,min(a,b)}, ‖χ₋ h‖_{k,a}, ‖χ₊ h‖_{k,b})`. -/
def Tan₂ (ha : 0 ≤ a) (hb : 0 ≤ b) : Submodule ℝ (T.Tan k (le_min ha hb) × (κ → Polyfold.CylinderSobolev.H k ha) × (κ → Polyfold.CylinderSobolev.H k hb)) :=
  LinearMap.ker (T.cond₂ k ha hb).toLinearMap

variable {ha : 0 ≤ a} {hb : 0 ≤ b}

instance : CompleteSpace (T.Tan₂ k ha hb) := ((T.cond₂ k ha hb).isClosed_ker).completeSpace_coe

theorem mem_Tan₂ {x : T.Tan k (le_min ha hb) × (κ → Polyfold.CylinderSobolev.H k ha) × (κ → Polyfold.CylinderSobolev.H k hb)} : x ∈ T.Tan₂ k ha hb ↔
    (∀ᵐ y ∂cyl, vl x.2.1 y = chi false y.1 • vl (x.1 : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) y) ∧
      ∀ᵐ y ∂cyl, vl x.2.2 y = chi true y.1 • vl (x.1 : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) y := by
  have key : ∀ {c : ℝ} (hc : 0 ≤ c) (hdc : min a b ≤ c) (e : Bool) (p : κ → Polyfold.CylinderSobolev.H k hc),
      (fun i => inclH (le_min ha hb) hc le_rfl hdc (p i)) - mulL k (le_min ha hb) _ (isCoefL_smul (isCoef_chi e)) (x.1 : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) = 0 ↔
        ∀ᵐ y ∂cyl, vl p y = chi e y.1 • vl (x.1 : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) y := fun hc hdc e p => by
    rw [sub_eq_zero]
    have h1 := vl_mulL (isCoefL_smul (isCoef_chi e)) (x.1 : κ → Polyfold.CylinderSobolev.H k (le_min ha hb))
    constructor
    · intro h
      rw [← h] at h1
      filter_upwards [h1] with y e1 using e1
    · intro h
      refine vl_ext ?_
      filter_upwards [h1, h] with y e1 e2
      rw [e1]; exact e2
  rw [Tan₂, LinearMap.mem_ker]
  exact Prod.ext_iff.trans (and_congr (key ha (min_le_left a b) false x.2.1) (key hb (min_le_right a b) true x.2.2))

variable (k ha hb) in
/-- The inclusion `H^{k;a,b} ⊂ H^{k,min(a,b)}`. -/
def inc₂ : T.Tan₂ k ha hb →L[ℝ] T.Tan k (le_min ha hb) := (ContinuousLinearMap.fst ℝ _ _).comp (T.Tan₂ k ha hb).subtypeL

theorem inc₂_injective : Injective (T.inc₂ k ha hb) := fun x y h => by
  have h1 : x.1.1 = y.1.1 := h
  obtain ⟨x1, x2⟩ := T.mem_Tan₂.1 x.2
  obtain ⟨y1, y2⟩ := T.mem_Tan₂.1 y.2
  rw [← h1] at y1 y2
  refine Subtype.ext (Prod.ext h1 (Prod.ext (vl_ext ?_) (vl_ext ?_)))
  · filter_upwards [x1, y1] with z e1 e2 using e1.trans e2.symm
  · filter_upwards [x2, y2] with z e1 e2 using e1.trans e2.symm

/-- **The sections in the image**: `χ₋ h` is of class `H^{k,a}` and `χ₊ h` of class `H^{k,b}`. -/
theorem mem_range_inc₂ {h : T.Tan k (le_min ha hb)} : h ∈ range (T.inc₂ k ha hb) ↔
    Cl k a (fun y => chi false y.1 • vl (h : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) y) ∧
      Cl k b fun y => chi true y.1 • vl (h : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) y := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨x1, x2⟩ := T.mem_Tan₂.1 x.2
    exact ⟨⟨ha, _, x1⟩, ⟨hb, _, x2⟩⟩
  · rintro ⟨⟨_, p, hp⟩, ⟨_, q, hq⟩⟩
    exact ⟨⟨(h, p, q), T.mem_Tan₂.2 ⟨hp, hq⟩⟩, rfl⟩

/-- `H^{k;a,b}` is dense in `H^{k,min(a,b)}`. -/
theorem denseRange_inc₂ : DenseRange (T.inc₂ k ha hb) := by
  let S : Set (κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) := Set.pi univ fun _ => {u | ∃ φ, ∃ hφ : IsTest φ, u = toH k (le_min ha hb) hφ}
  have hS : Dense S := dense_pi univ fun _ _ => dense_test k (le_min ha hb)
  let π : (κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) →L[ℝ] T.Tan k (le_min ha hb) :=
    (mulL k (le_min ha hb) T.P T.coef_P).codRestrict _ fun u => T.mem_of_proj (vl_mulL T.coef_P u)
  have hπ : Surjective π := fun h => ⟨h, Subtype.ext (vl_ext (by
    filter_upwards [vl_mulL T.coef_P (h : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)), T.mem_Tan.1 h.2] with y e1 e2 using e1.trans e2))⟩
  refine (hπ.denseRange.dense_image π.continuous hS).mono ?_
  rintro _ ⟨u, hu, rfl⟩
  choose φ hφ e using fun i => hu i (mem_univ i)
  have h1 : ∀ {c : ℝ}, 0 ≤ c → Cl k c (vl (π u : κ → Polyfold.CylinderSobolev.H k (le_min ha hb))) := fun {c} hc => by
    have h2 : Cl k c (vl u) := ⟨hc, fun i => toH k hc (hφ i), by
      filter_upwards [ae_all_iff.2 fun i => Neck.val_toH (m := k) (hδ := hc) (hφ i), ae_all_iff.2 fun i => Neck.val_toH (m := k) (hδ := le_min ha hb) (hφ i)] with y e1 e2
      refine funext fun i => (e1 i).trans ?_
      rw [← e2 i, ← e i]; rfl⟩
    refine (h2.mul T.coef_P).congr ?_
    filter_upwards [vl_mulL T.coef_P u] with y e1 using e1.symm
  exact T.mem_range_inc₂.2 ⟨(h1 ha).mul (isCoefL_smul (isCoef_chi false)), (h1 hb).mul (isCoefL_smul (isCoef_chi true))⟩

/-! ### The operator with the asymptotic constants -/

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)} {hX : ∀ z, ContDiff ℝ ∞ (X z)}
  {hf : ∀ z i, SmoothW (min a b) fun x => T.fn (X z) x i}

/-- The class of `χ D(h + X_z)`. -/
theorem cl_full_iff (e : Bool) (hc : 0 ≤ c) (hz : ∀ z, Cl k c fun y => chi e y.1 • T.fn (X z) y) (h : T.Tan (k + 1) (le_min ha hb)) (z : C) :
    Cl k c (fun y => chi e y.1 • vl (T.full k (le_min ha hb) X hX hf (h, z) : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) y) ↔
      Cl k c (vl (T.op k (le_min ha hb) (mulL (k + 1) (le_min ha hb) _ (isCoefL_smul (isCoef_chi e)) (h : κ → Polyfold.CylinderSobolev.H (k + 1) (le_min ha hb))))) := by
  rw [← T.cl_chi_iff e hc h.2]
  have e1 : ∀ᵐ y ∂cyl, vl (T.full k (le_min ha hb) X hX hf (h, z) : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) y =
      vl (T.op k (le_min ha hb) (h : κ → Polyfold.CylinderSobolev.H (k + 1) (le_min ha hb))) y + T.fn (X z) y := by
    filter_upwards [vl_add (T.crTan k (le_min ha hb) h : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) (T.constSec k (le_min ha hb) X hX hf z : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)),
      T.vl_constSec (k := k) (hd := le_min ha hb) X hX hf z] with y e2 e3
    rw [← e3]; exact e2
  constructor
  · intro h1
    refine (h1.add (hz z).neg).congr ?_
    filter_upwards [e1] with y e2
    rw [e2, smul_add, add_neg_cancel_right]
  · intro h1
    refine (h1.add (hz z)).congr ?_
    filter_upwards [e1] with y e2
    rw [e2, smul_add]

/-- **`D X_z` is of class `H^{k;a,b}`.** -/
structure AsymAt (k : ℕ) (a b : ℝ) (X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)) : Prop where
  left : ∀ z, Cl k a fun y => chi false y.1 • T.fn (X z) y
  right : ∀ z, Cl k b fun y => chi true y.1 • T.fn (X z) y

theorem exists_full₂ (hz : T.AsymAt k a b X) : ∃ T₂ : (T.Tan₂ (k + 1) ha hb × C) →L[ℝ] T.Tan₂ k ha hb,
    ∀ x, T.inc₂ k ha hb (T₂ x) = T.full k (le_min ha hb) X hX hf (T.inc₂ (k + 1) ha hb x.1, x.2) := by
  refine exists_restrict (T.full k (le_min ha hb) X hX hf) ((T.inc₂ (k + 1) ha hb).prodMap (ContinuousLinearMap.id ℝ C)) (T.inc₂ k ha hb) T.inc₂_injective fun x => ?_
  obtain ⟨h1, h2⟩ := T.mem_range_inc₂.1 ⟨x.1, rfl⟩
  have key : ∀ (e : Bool) {c : ℝ} (hc : 0 ≤ c), Cl (k + 1) c (fun y => chi e y.1 • vl (T.inc₂ (k + 1) ha hb x.1 : κ → Polyfold.CylinderSobolev.H (k + 1) (le_min ha hb)) y) →
      Cl k c (vl (T.op k (le_min ha hb) (mulL (k + 1) (le_min ha hb) _ (isCoefL_smul (isCoef_chi e)) (T.inc₂ (k + 1) ha hb x.1 : κ → Polyfold.CylinderSobolev.H (k + 1) (le_min ha hb))))) :=
    fun e c hc h => by
      obtain ⟨hc', p, hp⟩ := h
      refine (Cl.of_vl (T.op k hc' p)).congr (T.vl_op_congr ?_)
      filter_upwards [hp, vl_mulL (isCoefL_smul (isCoef_chi e)) (T.inc₂ (k + 1) ha hb x.1 : κ → Polyfold.CylinderSobolev.H (k + 1) (le_min ha hb))] with y e1 e2
      rw [e1, e2]; rfl
  exact T.mem_range_inc₂.2 ⟨(T.cl_full_iff (ha := ha) (hb := hb) false ha hz.left _ _).2 (key false ha h1), (T.cl_full_iff (ha := ha) (hb := hb) true hb hz.right _ _).2 (key true hb h2)⟩

variable (k ha hb hX hf) in
/-- **The operator `(h, z) ↦ D(h + X_z)`** from `H^{k+1;a,b} ⊕ C` to `H^{k;a,b}`. -/
def full₂ (hz : T.AsymAt k a b X) : (T.Tan₂ (k + 1) ha hb × C) →L[ℝ] T.Tan₂ k ha hb := (T.exists_full₂ (ha := ha) (hb := hb) (hX := hX) (hf := hf) hz).choose

/-- `full₂` is the restriction of the operator on `H^{k+1,min(a,b)} ⊕ C`. -/
theorem inc₂_full₂ (hz : T.AsymAt k a b X) (x : T.Tan₂ (k + 1) ha hb × C) :
    T.inc₂ k ha hb (T.full₂ k ha hb hX hf hz x) = T.full k (le_min ha hb) X hX hf (T.inc₂ (k + 1) ha hb x.1, x.2) :=
  (T.exists_full₂ (ha := ha) (hb := hb) (hX := hX) (hf := hf) hz).choose_spec x

/-- **Regularity at an end**: a section `h` of class `H^{k+1,d}` which vanishes where `χ` does, and for which `D h` is of class `H^{k,c}`, is of class
`H^{k+1,c}`. -/
def RegAt (k : ℕ) (hd : 0 ≤ d) (e : Bool) (c : ℝ) : Prop := ∀ h ∈ T.Tan (k + 1) hd, (∀ᵐ y ∂cyl, chi e y.1 = 0 → vl h y = 0) → Cl k c (vl (T.op k hd h)) → Cl (k + 1) c (vl h)

/-- **The index on `H^{k+1;a,b} ⊕ C`** is the index on `H^{k+1,min(a,b)} ⊕ C`. -/
theorem index_full₂ (hz : T.AsymAt k a b X) (hm : T.RegAt k (le_min ha hb) false a) (hp : T.RegAt k (le_min ha hb) true b)
    (hT : HasFiniteIndex (T.full k (le_min ha hb) X hX hf).toLinearMap) (hc : IsClosed ((T.full k (le_min ha hb) X hX hf).range : Set (T.Tan k (le_min ha hb)))) :
    HasFiniteIndex (T.full₂ k ha hb hX hf hz).toLinearMap ∧ IsClosed ((T.full₂ k ha hb hX hf hz).range : Set (T.Tan₂ k ha hb)) ∧
      fredholmIndex (T.full₂ k ha hb hX hf hz) = fredholmIndex (T.full k (le_min ha hb) X hX hf) := by
  refine index_restrict ((T.inc₂ (k + 1) ha hb).prodMap (ContinuousLinearMap.id ℝ C)) (T.inc₂ k ha hb)
    (fun x y h => Prod.ext (T.inc₂_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2) T.inc₂_injective (T.inc₂_full₂ hz) T.denseRange_inc₂ (fun x y h => ?_) hT hc
  obtain ⟨h1, h2⟩ := T.mem_range_inc₂.1 ⟨y, h.symm⟩
  have key : ∀ (e : Bool) {c : ℝ} (hc : 0 ≤ c) (hr : T.RegAt k (le_min ha hb) e c) (hz : ∀ z, Cl k c fun y => chi e y.1 • T.fn (X z) y)
      (h1 : Cl k c fun y => chi e y.1 • vl (T.full k (le_min ha hb) X hX hf x : κ → Polyfold.CylinderSobolev.H k (le_min ha hb)) y),
      Cl (k + 1) c fun y => chi e y.1 • vl (x.1 : κ → Polyfold.CylinderSobolev.H (k + 1) (le_min ha hb)) y := fun e c hc hr hz h1 => by
    have e1 := vl_mulL (isCoefL_smul (isCoef_chi e)) (x.1 : κ → Polyfold.CylinderSobolev.H (k + 1) (le_min ha hb))
    refine (hr _ (T.mem_Tan.2 ?_) ?_ ((T.cl_full_iff (ha := ha) (hb := hb) e hc hz x.1 x.2).1 h1)).congr ?_
    · filter_upwards [e1, T.mem_Tan.1 x.1.2] with y e2 e3
      rw [e2, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, e3]
    · filter_upwards [e1] with y e2 h0
      rw [e2, h0, zero_smul]; rfl
    · filter_upwards [e1] with y e2 using e2
  obtain ⟨x₂, hx⟩ := T.mem_range_inc₂.2 ⟨key false ha hm hz.left h1, key true hb hp hz.right h2⟩
  exact ⟨(x₂, x.2), Prod.ext hx rfl⟩

end CROp

end SFT.Fredholm
