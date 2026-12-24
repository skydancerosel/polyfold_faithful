import SFT.LoopOperator

/-!
# Unitary conjugation of the operators `-J₀ (d/dt - B(t))`

The functional analytic part of Proposition 18.18 of Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*.

## Main definitions

* `transOp c`: `(transOp c h)(t) = h(t + c)` on `L²(S¹, F)`.
* **`UnitaryLoop J₀`**: a loop of unitary maps `U(t) : F → F`.
* `UnitaryLoop.op U c`: `W h (t) = U(t + c) h(t + c)`, that is `(W h)(t - c) = U(t) h(t)`.

## Main results

* **`loopOp_conj`**: if `U' = B₂(t - c) U - U B₁(t)` then `W` maps the domain of `L₁ = -J₀(d/dt - B₁)`
  onto that of `L₂ = -J₀(d/dt - B₂)` and `L₂ W = W L₁`.
* **`specSet_conj`**: the spectra agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace ENNReal

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Translations -/

/-- `h ↦ h(· + c)` on `L²(S¹, F)`. -/
def transOp (c : S¹) : L2 F →ₗᵢ[ℝ] L2 F :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x + c) (measurePreserving_add_right volume c)

theorem coeFn_transOp (c : S¹) (h : L2 F) :
    (transOp c h : S¹ → F) =ᵐ[volume] fun x => h (x + c) :=
  Lp.coeFn_compMeasurePreserving h (measurePreserving_add_right volume c)

/-- The translation of a continuous loop. -/
def transC {X : Type*} [TopologicalSpace X] (c : S¹) (u : C(S¹, X)) : C(S¹, X) :=
  ⟨fun x => u (x + c), u.continuous.comp (continuous_id.add continuous_const)⟩

theorem ae_trans {p : S¹ → Prop} (h : ∀ᵐ x : S¹, p x) (c : S¹) : ∀ᵐ x : S¹, p (x + c) :=
  (measurePreserving_add_right (volume : Measure S¹) c).quasiMeasurePreserving.ae h

theorem transOp_toL2 (c : S¹) (u : C(S¹, F)) : transOp c (toL2 F u) = toL2 F (transC c u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_transOp c (toL2 F u), coeFn_toL2 (transC c u), ae_trans (coeFn_toL2 u) c]
    with x h1 h2 h3
  rw [h1, h2, h3]; rfl

theorem transOp_transOp_neg (c : S¹) (h : L2 F) : transOp c (transOp (-c) h) = h := by
  refine Lp.ext ?_
  filter_upwards [coeFn_transOp c (transOp (-c) h), ae_trans (coeFn_transOp (-c) h) c] with x h1 h2
  rw [h1, h2, add_neg_cancel_right]

theorem transOp_mulOp (c : S¹) (B : C(S¹, F →L[ℝ] F)) (h : L2 F) :
    transOp c (mulOp B h) = mulOp (transC c B) (transOp c h) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_transOp c (mulOp B h), ae_trans (coeFn_mulOp B h) c,
    coeFn_mulOp (transC c B) (transOp c h), coeFn_transOp c h] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]; rfl

/-- Translations commute with the derivative. -/
theorem IsDeriv.trans {u : C(S¹, F)} {g : L2 F} (h : IsDeriv u g) (c : S¹) :
    IsDeriv (transC c u) (transOp c g) := isDeriv_iff.2 fun s t hst ht => by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  have h1 := h (s + c) (t + c) (by linarith) (by linarith)
  rw [primL_apply]
  have h2 : ∫ r in s..t, transOp (c : S¹) g (r : S¹) = ∫ r in s..t, g ((r + c : ℝ) : S¹) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_comp_coe (coeFn_transOp (c : S¹) g)] with r hr _
    rw [hr]; rfl
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · refine Eq.trans ?_ h2.symm
    exact (intervalIntegral.integral_comp_add_right (fun r : ℝ => g (r : S¹)) c).symm

/-! ### The product rule -/

/-- **The product rule** `(U u)' = U u' + U' u` for `u ∈ H¹`. -/
theorem IsDeriv.mul {U U' : C(S¹, F →L[ℝ] F)}
    (hU : ∀ t : ℝ, HasDerivAt (fun t : ℝ => U (t : S¹)) (U' (t : S¹)) t) {u : C(S¹, F)} {g : L2 F}
    (h : IsDeriv u g) : IsDeriv (mulC U u) (mulOp U g + mulOp U' (toL2 F u)) := by
  have key : ∀ a : L2 F, IsDeriv (mulC U (solveOp a))
      (mulOp U (a - toL2 F (solveOp a)) + mulOp U' (toL2 F (solveOp a))) := fun a => by
    refine isDeriv_iff.2 fun s t hst ht => ?_
    have hc : Continuous fun a : L2 F => toL2 F (solveOp a) :=
      (toL2 F).continuous.comp solveOp.continuous
    refine denseRange_toL2.induction_on (p := fun a => mulC U (solveOp a) (t : S¹) -
      mulC U (solveOp a) (s : S¹) = primL hst ht (mulOp U (a - toL2 F (solveOp a)) +
        mulOp U' (toL2 F (solveOp a)))) a ?_ fun f => ?_
    · refine isClosed_eq ?_ ?_
      · have h1 : ∀ x : S¹, Continuous fun a : L2 F => U x (solveOp a x) := fun x =>
          (U x).continuous.comp ((continuous_eval_const x).comp solveOp.continuous)
        exact (h1 _).sub (h1 _)
      · exact (primL hst ht).continuous.comp
          (((mulOp U).continuous.comp (continuous_id.sub hc)).add ((mulOp U').continuous.comp hc))
    · rw [solveOp_toL2, ← map_sub (toL2 F), mulOp_toL2, mulOp_toL2, ← map_add (toL2 F)]
      refine isDeriv_iff.1 (isDeriv_toL2_iff.2 fun r => ?_) s t hst ht
      have h1 := (hU r).clm_apply (isDeriv_toL2_iff.1 (solveC_spec f) r)
      refine h1.congr_deriv (add_comm _ _)
  have h1 := key (g + toL2 F u)
  rwa [solveOp_of_isDeriv h, add_sub_cancel_right] at h1

/-! ### Conjugation -/

/-- A loop of unitary maps of `(F, J₀, ⟨·,·⟩)`: isometric and commuting with `J₀`. -/
structure UnitaryLoop (J : ComplexStr F) where
  /-- the loop `U` -/
  U : C(S¹, F →L[ℝ] F)
  complex : ∀ x v, U x (J.J v) = J.J (U x v)
  isom : ∀ x u v, ⟪U x u, U x v⟫ = ⟪u, v⟫

variable {J : ComplexStr F}

theorem UnitaryLoop.injective (U : UnitaryLoop J) (x : S¹) : Injective (U.U x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have := U.isom x v v
  rw [hv, inner_zero_left] at this
  exact inner_self_eq_zero.1 this.symm

theorem UnitaryLoop.surjective (U : UnitaryLoop J) (x : S¹) : Surjective (U.U x) :=
  LinearMap.surjective_of_injective (f := (U.U x).toLinearMap) (U.injective x)

theorem adjoint_comp_self (U : UnitaryLoop J) (x : S¹) (v : F) :
    ContinuousLinearMap.adjoint (U.U x) (U.U x v) = v :=
  ext_inner_right ℝ fun w => by rw [ContinuousLinearMap.adjoint_inner_left, U.isom]

/-- The pointwise inverted loop `U⁻¹`. -/
def UnitaryLoop.inv (U : UnitaryLoop J) : UnitaryLoop J where
  U := ⟨fun x => ContinuousLinearMap.adjoint (U.U x),
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).continuous.comp U.U.continuous⟩
  complex x v := by
    obtain ⟨w, rfl⟩ := U.surjective x v
    change ContinuousLinearMap.adjoint (U.U x) _ = J.J (ContinuousLinearMap.adjoint (U.U x) _)
    rw [← U.complex, adjoint_comp_self, adjoint_comp_self]
  isom x u v := by
    obtain ⟨u, rfl⟩ := U.surjective x u
    obtain ⟨v, rfl⟩ := U.surjective x v
    change ⟪ContinuousLinearMap.adjoint (U.U x) _, ContinuousLinearMap.adjoint (U.U x) _⟫ = _
    rw [adjoint_comp_self, adjoint_comp_self, U.isom]

theorem UnitaryLoop.inv_apply (U : UnitaryLoop J) (x : S¹) (v : F) : U.inv.U x (U.U x v) = v :=
  adjoint_comp_self U x v

theorem UnitaryLoop.apply_inv (U : UnitaryLoop J) (x : S¹) (v : F) : U.U x (U.inv.U x v) = v := by
  obtain ⟨w, rfl⟩ := U.surjective x v
  rw [U.inv_apply]

/-- **The unitary map** `W` of `L²(S¹, F)`: `(W h)(t - c) = U(t) h(t)`. -/
def UnitaryLoop.op (U : UnitaryLoop J) (c : S¹) : L2 F ≃ₗᵢ[ℝ] L2 F :=
  LinearIsometryEquiv.ofSurjective
    ((transOp c).comp ⟨(mulOp U.U).toLinearMap, fun h => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_mulOp U.U h] with x hx
      change ⟪mulOp U.U h x, mulOp U.U h x⟫ = _
      rw [hx, U.isom]⟩) fun h => ⟨mulOp U.inv.U (transOp (-c) h), by
        change transOp c (mulOp U.U (mulOp U.inv.U (transOp (-c) h))) = h
        rw [mulOp_comp, mulOp_eq_of, transOp_transOp_neg]
        exact fun x v => U.apply_inv x v⟩

theorem UnitaryLoop.op_apply (U : UnitaryLoop J) (c : S¹) (h : L2 F) :
    U.op c h = transOp c (mulOp U.U h) := rfl

/-- `(W h)(t - c) = U(t) h(t)` for almost all `t`. -/
theorem UnitaryLoop.op_ae (U : UnitaryLoop J) (c : S¹) (h : L2 F) :
    ∀ᵐ x : S¹, U.op c h (x - c) = U.U x (h x) := by
  have h1 := ae_trans (coeFn_transOp c (mulOp U.U h)) (-c)
  filter_upwards [h1, coeFn_mulOp U.U h] with x h2 h3
  rw [sub_eq_add_neg, UnitaryLoop.op_apply, h2, neg_add_cancel_right, h3]

variable {B₁ B₂ : C(S¹, F →L[ℝ] F)} {U : UnitaryLoop J} {c : S¹}

/-- `U` conjugates `d/dt - B₁` to `d/dt - B₂`, with phase `c`: `U'(t) + U(t) B₁(t) = B₂(t - c) U(t)`. -/
def Conjugates (U : UnitaryLoop J) (c : S¹) (B₁ B₂ : C(S¹, F →L[ℝ] F)) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun t : ℝ => U.U (t : S¹))
    ((B₂ ((t : S¹) - c)).comp (U.U (t : S¹)) - (U.U (t : S¹)).comp (B₁ (t : S¹))) t

theorem loopOp_conj_aux (hU : Conjugates U c B₁ B₂) (h : (loopOp J B₁).domain) :
    ∃ hW : U.op c (h : L2 F) ∈ (loopOp J B₂).domain,
      loopOp J B₂ ⟨U.op c (h : L2 F), hW⟩ = U.op c (loopOp J B₁ h) := by
  obtain ⟨u, hu, hu'⟩ := H1.exists_rep h
  let U' : C(S¹, F →L[ℝ] F) :=
    ⟨fun x => (B₂ (x - c)).comp (U.U x) - (U.U x).comp (B₁ x),
      ((B₂.continuous.comp (continuous_id.sub continuous_const)).clm_comp U.U.continuous).sub
        (U.U.continuous.clm_comp B₁.continuous)⟩
  have h1 := (IsDeriv.mul (U := U.U) (U' := U') hU hu').trans c
  have h2 : toL2 F (transC c (mulC U.U u)) = U.op c (h : L2 F) := by
    rw [U.op_apply, ← hu, mulOp_toL2, transOp_toL2]
  have hW : U.op c (h : L2 F) ∈ (loopOp J B₂).domain := ⟨_, _, h1, h2⟩
  refine ⟨hW, ?_⟩
  rw [loopOp_apply, loopOp_apply, map_neg]
  congr 1
  have h3 : derivH1 (⟨U.op c (h : L2 F), hW⟩ : H1 F) =
      transOp c (mulOp U.U (derivH1 h) + mulOp U' (toL2 F u)) :=
    derivH1_eq h1 h2.symm
  have h4 : derivH1 (⟨U.op c (h : L2 F), hW⟩ : H1 F) - mulOp B₂ (U.op c (h : L2 F)) =
      transOp c (mulOp U.U (derivH1 h - mulOp B₁ (h : L2 F))) := by
    rw [h3, hu]
    refine Lp.ext ?_
    have e1 := coeFn_mulOp B₂ (U.op c (h : L2 F))
    have e2 := coeFn_transOp c (mulOp U.U (h : L2 F))
    have e3 := ae_trans (coeFn_mulOp U.U (h : L2 F)) c
    have e4 := coeFn_transOp c (mulOp U.U (derivH1 h) + mulOp U' (h : L2 F))
    have e5 := ae_trans (Lp.coeFn_add (mulOp U.U (derivH1 h)) (mulOp U' (h : L2 F))) c
    have e6 := ae_trans (coeFn_mulOp U.U (derivH1 h)) c
    have e7 := ae_trans (coeFn_mulOp U' (h : L2 F)) c
    have e8 := coeFn_transOp c (mulOp U.U (derivH1 h - mulOp B₁ (h : L2 F)))
    have e9 := ae_trans (coeFn_mulOp U.U (derivH1 h - mulOp B₁ (h : L2 F))) c
    have e10 := ae_trans (Lp.coeFn_sub (derivH1 h) (mulOp B₁ (h : L2 F))) c
    have e11 := ae_trans (coeFn_mulOp B₁ (h : L2 F)) c
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, Lp.coeFn_sub
      (transOp c (mulOp U.U (derivH1 h) + mulOp U' (h : L2 F))) (mulOp B₂ (U.op c (h : L2 F)))]
      with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    rw [a12, Pi.sub_apply, a1, U.op_apply, a2, a3, a4, a5, Pi.add_apply, a6, a7, a8, a9, a10,
      Pi.sub_apply, a11, map_sub]
    change _ + ((B₂ (x + c - c)) (U.U (x + c) _) - U.U (x + c) (B₁ (x + c) _)) - _ = _
    rw [add_sub_cancel_right]
    abel
  have h5 : ∀ k : L2 F, J.op (transOp c (mulOp U.U k)) = transOp c (mulOp U.U (J.op k)) := fun k => by
    have e : ∀ k : L2 F, J.op (transOp c k) = transOp c (J.op k) := fun k =>
      (transOp_mulOp c (constLoop J.J) k).symm
    rw [e, ComplexStr.op, mulOp_comp, mulOp_comp]
    congr 3
    ext x v; exact (U.complex x v).symm
  exact (congrArg J.op h4).trans (h5 _)

/-- The pointwise inverted loop conjugates back. -/
theorem Conjugates.inv (hU : Conjugates U c B₁ B₂) :
    ∀ h : L2 F, U.op c h ∈ (loopOp J B₂).domain → h ∈ (loopOp J B₁).domain := by
  intro h hh
  -- the loop `t ↦ U(t + c)⁻¹`
  let V : UnitaryLoop J :=
    ⟨transC c U.inv.U, fun x v => U.inv.complex _ v, fun x u v => U.inv.isom _ u v⟩
  have hV : ∀ x : S¹, V.U x = ContinuousLinearMap.adjoint (U.U (x + c)) := fun x => rfl
  let V' : C(S¹, F →L[ℝ] F) :=
    ⟨fun x => ContinuousLinearMap.adjoint ((B₂ (x + c - c)).comp (U.U (x + c)) -
      (U.U (x + c)).comp (B₁ (x + c))),
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).continuous.comp
        (((B₂.continuous.comp ((continuous_id.add continuous_const).sub continuous_const)).clm_comp
          (U.U.continuous.comp (continuous_id.add continuous_const))).sub
        ((U.U.continuous.comp (continuous_id.add continuous_const)).clm_comp
          (B₁.continuous.comp (continuous_id.add continuous_const))))⟩
  have hVd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => V.U (t : S¹)) (V' (t : S¹)) t := fun t => by
    obtain ⟨c₀, hc₀⟩ := QuotientAddGroup.mk_surjective c
    have h1 := (hU (t + c₀)).comp_add_const t c₀
    have h2 := ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).toContinuousLinearEquiv
      |>.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h1
    have e : ∀ s : ℝ, ((s + c₀ : ℝ) : S¹) = (s : S¹) + c := fun s => by
      rw [← hc₀]; rfl
    simp only [e] at h2
    exact h2
  obtain ⟨u, g, hu, hu'⟩ := hh
  have h1 := (IsDeriv.mul hVd hu).trans (-c)
  refine ⟨_, _, h1, ?_⟩
  rw [← transOp_toL2, ← mulOp_toL2, hu']
  refine Lp.ext ?_
  have e1 := coeFn_transOp (-c) (mulOp V.U (U.op c h))
  have e2 := ae_trans (coeFn_mulOp V.U (U.op c h)) (-c)
  filter_upwards [e1, e2, U.op_ae c h] with x a1 a2 a3
  rw [a1, a2, ← sub_eq_add_neg, a3, hV, sub_add_cancel]
  exact U.inv_apply x _

/-- **Proposition 18.18**, for operators in `L²(S¹, F)`: `h ∈ D(L₁)` if and only if `W h ∈ D(L₂)`, and
`L₂ (W h) = W (L₁ h)`. -/
theorem loopOp_conj (hU : Conjugates U c B₁ B₂) (h : L2 F) :
    (U.op c h ∈ (loopOp J B₂).domain ↔ h ∈ (loopOp J B₁).domain) ∧
    ∀ (h₁ : h ∈ (loopOp J B₁).domain) (h₂ : U.op c h ∈ (loopOp J B₂).domain),
      loopOp J B₂ ⟨U.op c h, h₂⟩ = U.op c (loopOp J B₁ ⟨h, h₁⟩) :=
  ⟨⟨hU.inv h, fun h1 => (loopOp_conj_aux hU ⟨h, h1⟩).1⟩,
    fun h1 _ => (loopOp_conj_aux hU ⟨h, h1⟩).2⟩

/-- **The spectra of conjugate operators agree.** -/
theorem specSet_conj (hU : Conjugates U c B₁ B₂) :
    specSet (loopOp J B₁) = specSet (loopOp J B₂) := by
  ext μ
  rw [mem_specSet_iff_eigen, mem_specSet_iff_eigen]
  constructor
  · rintro ⟨h, h0, h1⟩
    obtain ⟨hW, h2⟩ := loopOp_conj_aux hU h
    refine ⟨⟨_, hW⟩, fun h3 => h0 (Subtype.ext ?_), ?_⟩
    · have h4 : U.op c (h : L2 F) = 0 := congrArg Subtype.val h3
      exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h4
    · rw [h2, h1, map_smul]
  · rintro ⟨k, k0, k1⟩
    obtain ⟨h, hh⟩ := (U.op c).surjective (k : L2 F)
    have hd : h ∈ (loopOp J B₁).domain := hU.inv h (by rw [hh]; exact k.2)
    obtain ⟨hW, h2⟩ := loopOp_conj_aux hU ⟨h, hd⟩
    have hk : (⟨U.op c h, hW⟩ : (loopOp J B₂).domain) = k := Subtype.ext hh
    refine ⟨⟨h, hd⟩, fun h3 => k0 (Subtype.ext ?_), (U.op c).injective ?_⟩
    · have h4 : h = 0 := congrArg Subtype.val h3
      rw [← hh, h4, map_zero]; rfl
    · rw [← h2, map_smul]
      exact ((congrArg (loopOp J B₂) hk).trans k1).trans (congrArg (μ • ·) hh.symm)

end SFT
