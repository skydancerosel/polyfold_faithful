import SFT.Orientation.NeckGluedNear
import SFT.Orientation.FloorTransit

/-!
# The hypotheses for the operator of a glued surface

For long necks the operator of a glued surface is compared with a model, which is the operator of the surface with punctures together with the operators of the necks. This file gives three things which the comparison uses and which do not depend on the lengths of the necks.

* `exists_near_cstShear`, `exists_totGlueOr_cstShear`: the isomorphism `(k, ξ) ↦ (k, ξ + σ k)`, for a finite-dimensional space of constants `k`, acts trivially on orientations, and it does not change the value of a gluing map.
* `exists_endTriples`: at each pair of punctures there are extension and restriction maps for which `D e - e' (∂_s + J ∂_t + S)` is compact, and the operator `c₀ k + D ξ` satisfies `SurfaceEnds` with these maps.
* `exists_stab_offNecks`: the operator `c₀ k + D ξ` has a stabilization by finitely many forms which vanish near the punctures, and by finitely many conditions on the value of `ξ + b₀ k` at points away from the punctures.

For the last one: the forms which vanish near the punctures are dense (`dense_farForms`), so they contain representatives of a basis of the cokernel, and the values at the points which are not punctures separate the elements of the kernel (`Stab.exists_good_of`). A section has the limit `0` at a puncture, so it does not compensate a constant `k ≠ 0` (`Frame.cst_eq_zero`).

Sources: Y. Eliashberg, A. Givental, H. Hofer, *Introduction to symplectic field theory*, §1.8 (orientations and gluing); J. Fish, H. Hofer, *Lectures on polyfolds and symplectic field theory*, §18.3; H. Hofer, K. Wysocki, E. Zehnder, *Applications of polyfold theory I*, §2.4 and §4.3–4.5 (the linearized operator near nodes). The statements here are a formulation in terms of the frames at the ends.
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

/-! ## 1. The shear -/

section Shear

variable {K X F G H G₀ H₀ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]

/-- `(k, ξ) ↦ (k, ξ + σ k)`. -/
def cstShear (σ : K →L[ℝ] X) : (K × X) ≃L[ℝ] (K × X) :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ K X).prod (ContinuousLinearMap.snd ℝ K X + σ ∘L ContinuousLinearMap.fst ℝ K X)) ((ContinuousLinearMap.fst ℝ K X).prod (ContinuousLinearMap.snd ℝ K X - σ ∘L ContinuousLinearMap.fst ℝ K X))
    (fun v => Prod.ext rfl (add_sub_cancel_right v.2 (σ v.1))) fun v => Prod.ext rfl (sub_add_cancel v.2 (σ v.1))

theorem cstShear_apply (σ : K →L[ℝ] X) (k : K) (ξ : X) : cstShear σ (k, ξ) = (k, ξ + σ k) := rfl

/-- **The shear acts trivially on orientations.** -/
theorem exists_near_cstShear (σ : K →L[ℝ] X) (T : FredholmOp (K × X) F) : ∃ n : Near (cstShear σ) (ContinuousLinearEquiv.refl ℝ F) T T, ∀ o : Or T, glue n o = o := by
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  have h₀ : Near (ContinuousLinearEquiv.refl ℝ (K × X)) (ContinuousLinearEquiv.refl ℝ F) T T := near_of_eq fun _ => rfl
  have e : ((cstShear σ : (K × X) ≃L[ℝ] (K × X)) : (K × X) →L[ℝ] (K × X)) - (ContinuousLinearEquiv.refl ℝ (K × X) : (K × X) →L[ℝ] (K × X)) = (ContinuousLinearMap.inr ℝ K X ∘L σ) ∘L ContinuousLinearMap.fst ℝ K X :=
    ContinuousLinearMap.ext fun v => Prod.ext (sub_self v.1) (add_sub_cancel_left v.2 (σ v.1))
  have hc : IsCompactOperator (((cstShear σ : (K × X) ≃L[ℝ] (K × X)) : (K × X) →L[ℝ] (K × X)) - (ContinuousLinearEquiv.refl ℝ (K × X) : (K × X) →L[ℝ] (K × X))) := by
    rw [e]; exact IsCompactOperator.comp_clm (NeckSurf.cpt_of_fin (ContinuousLinearMap.inr ℝ K X ∘L σ)) _
  refine ⟨near_of_sub h₀ hc, fun o => (glue_of_nilp h₀ _ hc (fun x y hxy => ?_) o).trans (glue_refl h₀ o)⟩
  have h1 : y.1 = 0 := (congrArg Prod.fst hxy).trans (sub_self x.1)
  exact Prod.ext rfl (by change y.2 + σ y.1 = y.2; rw [h1, map_zero, add_zero])

/-- **The shear does not change the value of gluing maps.** -/
theorem exists_totGlueOr_cstShear (σ : K →L[ℝ] X) {A : (K × X) ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {T : FredholmOp (K × X) F} {S : FredholmOp G H} {S₀ : FredholmOp G₀ H₀} (h₀ : IsIso S₀) (n : Near A Γ T (prodOp S S₀)) :
    ∃ n' : Near ((cstShear σ).trans A) Γ T (prodOp S S₀), ∀ o : Or T, totGlueOr n' h₀ o = totGlueOr n h₀ o := by
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨m, hm⟩ := exists_near_cstShear σ T
  have n' : Near ((cstShear σ).trans A) Γ T (prodOp S S₀) := m.trans n
  exact ⟨n', fun o => totGlueOr_eq_of n' h₀ (by rw [sumRay_totGlueOr]; exact (congrArg (glue n) (hm o)).symm.trans (glue_glue m n n' o))⟩

end Shear

/-! ## 2. Stabilizations with given data -/

section Data

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **A stabilization with parameters in a dense subspace and with conditions from a given family**, if the family separates the elements of the kernel. -/
theorem Stab.exists_good_of (T : FredholmOp E F) {𝓕 : Submodule ℝ F} (hd : Dense (𝓕 : Set F)) {ι : Type*} (Λ : ι → E →L[ℝ] ℝ) (hs : ∀ e, T.1 e = 0 → (∀ i, Λ i e = 0) → e = 0) :
    ∃ (n N : ℕ) (𝒮 : Stab E F (Fin n → ℝ) (Fin N → ℝ)) (j : Fin N → ι), 𝒮.Good T ∧ (∀ a, 𝒮.c a ∈ 𝓕) ∧ ∀ e i, 𝒮.π e i = Λ (j i) e := by
  have : FiniteDimensional ℝ (Ker T) := T.2.finite_ker
  have : FiniteDimensional ℝ (Coker T) := T.2.finite_coker
  -- the parameters
  let q := (LinearMap.range (T.1 : E →ₗ[ℝ] F)).mkQ
  have hq : ∀ e, q (T.1 e) = 0 := fun e => (Submodule.Quotient.mk_eq_zero _).2 ⟨e, rfl⟩
  have h1 : ∀ x, ∃ f ∈ 𝓕, q f = x := fun x => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    have hW : IsClosed ((LinearMap.range (T.1 : E →ₗ[ℝ] F) ⊔ 𝓕 : Submodule ℝ F) : Set F) := Submodule.isClosed_mono_of_finiteDimensional_quotient T.2.isClosed_range le_sup_left
    have hy : y ∈ LinearMap.range (T.1 : E →ₗ[ℝ] F) ⊔ 𝓕 := by
      have := (hd.mono (show (𝓕 : Set F) ⊆ _ from (le_sup_right : 𝓕 ≤ LinearMap.range (T.1 : E →ₗ[ℝ] F) ⊔ 𝓕))).closure_eq
      rw [hW.closure_eq] at this
      exact this.superset (mem_univ y)
    obtain ⟨_, ⟨e, rfl⟩, f, hf, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨f, hf, by change _ = q (T.1 e + f); rw [map_add, hq, zero_add]⟩
  let b := finBasis ℝ (Coker T)
  choose f hf hfq using fun i => h1 (b i)
  let c₀ : (Fin (finrank ℝ (Coker T)) → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ f
  have hc : ∀ x, q (c₀ x) = b.equivFun.symm x := fun x => by
    simp only [c₀, Fintype.linearCombination_apply, map_sum, map_smul, hfq, Basis.equivFun_symm_apply]
  -- the conditions
  let s : Set (Ker T →ₗ[ℝ] ℝ) := range fun i => (Λ i : E →ₗ[ℝ] ℝ) ∘ₗ (Ker T).subtype
  have hsp : ⊤ ≤ Submodule.span ℝ s := (Submodule.span_eq_top_of_ne_zero fun z hz => by
    by_contra h
    push Not at h
    exact hz (Subtype.ext (hs z.1 z.2 fun i => h _ ⟨i, rfl⟩))).ge
  obtain ⟨N, B', hB'⟩ : ∃ (N : ℕ) (B' : Basis (Fin N) ℝ (Ker T →ₗ[ℝ] ℝ)), ∀ i, ∃ j, (Λ j : E →ₗ[ℝ] ℝ) ∘ₗ (Ker T).subtype = B' i := by
    let B := Basis.ofSpan hsp
    let _ : Fintype _ := FiniteDimensional.fintypeBasisIndex B
    exact ⟨_, B.reindex (Fintype.equivFin _), fun i => by rw [Basis.reindex_apply]; exact Basis.ofSpan_subset hsp ⟨_, rfl⟩⟩
  choose j hj using hB'
  let p : E →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun i => Λ (j i)
  have hp : Bijective ((p : E →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ (Ker T).subtype) := by
    have hi : Injective ((p : E →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ (Ker T).subtype) := (injective_iff_map_eq_zero _).2 fun z hz => by
      refine (Module.forall_dual_apply_eq_zero_iff ℝ z).1 fun φ => ?_
      rw [← B'.sum_repr φ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.smul_apply, ← hj i]
      exact (congrArg _ (congrFun hz i)).trans (smul_zero _)
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
    rw [Module.finrank_fin_fun, ← Subspace.dual_finrank_eq (K := ℝ) (V := Ker T), Module.finrank_eq_card_basis B', Fintype.card_fin]
  refine ⟨_, _, ⟨LinearMap.toContinuousLinearMap c₀, p⟩, j, ⟨?_, fun y => ?_⟩, fun a => ?_, fun _ _ => rfl⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have a1 : T.1 v.1 + c₀ v.2 = 0 := congrArg Prod.fst hv
    have a2 : p v.1 = 0 := congrArg Prod.snd hv
    have a3 : v.2 = 0 := by
      have := congrArg q a1
      rw [map_add, hq, zero_add, hc, map_zero] at this
      exact (b.equivFun.symm.map_eq_zero_iff).1 this
    rw [a3, map_zero, add_zero] at a1
    exact Prod.ext (congrArg Subtype.val (hp.1 (a₁ := (⟨v.1, a1⟩ : Ker T)) (a₂ := 0) (a2.trans (map_zero p).symm))) a3
  · obtain ⟨e, he⟩ : ∃ e, T.1 e = y.1 - c₀ (b.equivFun (q y.1)) := by
      refine (Submodule.Quotient.mk_eq_zero (LinearMap.range (T.1 : E →ₗ[ℝ] F))).1 ?_
      change q _ = 0
      rw [map_sub, hc, LinearEquiv.symm_apply_apply, sub_self]
    obtain ⟨z, hz⟩ := hp.2 (y.2 - p e)
    have hz' : p z.1 = y.2 - p e := hz
    refine ⟨(e + z.1, b.equivFun (q y.1)), Prod.ext ?_ ?_⟩
    · change T.1 (e + z.1) + c₀ _ = y.1
      rw [map_add, show T.1 z.1 = 0 from z.2, add_zero, he]
      exact sub_add_cancel _ _
    · change p (e + z.1) = y.2
      rw [map_add, hz', add_sub_cancel]
  · change Fintype.linearCombination ℝ f a ∈ 𝓕
    rw [Fintype.linearCombination_apply]
    exact 𝓕.sum_mem fun i _ => 𝓕.smul_mem _ (hf i)

end Data

/-! ## 3. Forms which vanish near the punctures are dense -/

section Dense

/-- The value at `z` is bounded by the norm of the operator on the line of `z`. -/
theorem norm_apply_le_span {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (z : E) : ‖L z‖ ≤ ‖L ∘L ContinuousLinearMap.toSpanSingleton ℝ z‖ := by
  have h1 := (L ∘L ContinuousLinearMap.toSpanSingleton ℝ z).le_opNorm 1
  rwa [norm_one, mul_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1

/-- **The tail of a map on the cylinder is small**: a small `u'` which is `t u` with a function `t`, equal to `1` for large `s`. -/
theorem exists_small_tail {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hk : 2 ≤ k) (u : Mdl.Sp V k hδ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (t : ℝ × ℝ → ℝ) (u' : Mdl.Sp V k hδ), ‖u'‖ < ε ∧ (∀ p, Mdl.val hk u' p = t p • Mdl.val hk u p) ∧ ∀ p : ℝ × ℝ, r ≤ p.1 → t p = 1 := by
  obtain ⟨z, hz⟩ : ∃ z : P (finrank ℝ V) k hδ, z.1 = u := ⟨(u, 0), rfl⟩
  obtain ⟨R, hR⟩ := ((tendsto_tailC (V := V) (hδ := hδ) hk (NeckSurf.cpt_of_fin (ContinuousLinearMap.toSpanSingleton ℝ z))).eventually_lt_const hε).exists
  refine ⟨R - 1, fun p => tailP (p.1 - R), (loc R (tailC V k hδ) z).1, ?_, fun p => ?_, fun p hp => tailP_one (by linarith)⟩
  · exact ((norm_fst_le _).trans (norm_apply_le_span _ z)).trans_lt hR
  · have h1 := (val_B hk R (loc R (tailC V k hδ) z) (p.1 - R, p.2)).1
    have h2 := (val_B hk R z (p.1 - R, p.2)).1
    simp only [sub_add_cancel] at h1 h2
    rw [← h1, loc_apply, ContinuousLinearEquiv.apply_symm_apply, (val_tailC hk _ _).1, h2, hz]

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ}

/-- **One puncture**: a form is approximated by its products with functions which vanish near the puncture. -/
theorem exists_vanish_near {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) (w : (B.sp ℓ hℓ) m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (w' : (B.sp ℓ hℓ) m), ‖w' - w‖ < ε ∧ (∀ y, B.ev hℓ m y w = 0 → B.ev hℓ m y w' = 0) ∧ ∀ y ∈ cap Φ r, B.ev hℓ m y w' = 0 := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨C⟩ := Φ.exists_endCut hU
  obtain ⟨M⟩ := Φ.nonempty_endMaps C hB hℓ m hΓ hU
  obtain ⟨r, t, u, h1, h2, h3⟩ := exists_small_tail hk (M.rF w) (show 0 < ε / (‖M.eF‖ + 1) by positivity)
  have hχ : C.χ.χ Φ.x * C.χ.χ Φ.x = 1 := by have := C.sq Φ.x; rwa [C.at_x, mul_zero, zero_add] at this
  obtain ⟨r', h4⟩ := Φ.exists_cap_subset (C.χ.near _ (Or.inl hΓ))
  -- the values
  have key : ∀ y ∉ W.pts, ∃ c : ℝ, B.ev hℓ m y (w - M.eF u) = c • B.ev hℓ m y w ∧ (y ∈ cap Φ (max r r') → c = 0) := fun y hy => by
    by_cases hs : y ∈ tsupport C.χ.χ
    · have hyU := C.χ.supp hs
      obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl hyU hy
      have f0 := (B.ev_mem_forms w).1
      refine ⟨1 - t p * (C.χ.χ y * C.χ.χ y), ?_, fun hc => ?_⟩
      · rw [← map_smul]
        refine Φ.form_ext (B.ev_mem_forms (w - M.eF u)).1 (B.ev_mem_forms ((1 - t p * (C.χ.χ y * C.χ.χ y)) • w)).1 hyU hy ?_
        beta_reduce
        rw [map_sub, map_smul, M.eF_apply, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds C.χ hk _ hyU hy, push, ← hp, Mdl.pval_expPolar, h2, M.rF_apply, Φ.rd_mem hpU, hpy, map_smul, map_smul, Φ.proj y hyU hy, f0.proj hy, smul_smul, smul_smul, smul_smul, sub_smul, one_smul]
        exact congrArg (fun c : ℝ => B.ev hℓ m y w (X.ds Φ.φ y) - c • B.ev hℓ m y w (X.ds Φ.φ y)) (by ring)
      · have a1 : r < p.1 := (le_max_left r r').trans_lt ((polar_mem_cap (hp ▸ Φ.φ.map_source (Φ.sub hyU))).1 (hpy.symm ▸ hc))
        have a2 : C.χ.χ y = C.χ.χ Φ.x := h4 _ (le_max_right r r') hc
        rw [h3 p a1.le, a2, hχ, one_mul, sub_self]
    · refine ⟨1, ?_, fun hc => ?_⟩
      · rw [map_sub, M.eF_apply, Φ.pushF_off C.χ hk _ hs, smul_zero, sub_zero, one_smul]
      · have a2 : C.χ.χ y = C.χ.χ Φ.x := h4 _ (le_max_right r r') hc
        rw [← a2, image_eq_zero_of_notMem_tsupport hs, mul_zero] at hχ
        exact absurd hχ zero_ne_one
  refine ⟨max r r', w - M.eF u, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [sub_sub_cancel_left, norm_neg]
    refine (M.eF.le_opNorm u).trans_lt ?_
    have := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [norm_nonneg u, norm_nonneg M.eF]
  · by_cases hW : y ∈ W.pts
    · exact ev_of_pt hW
    · obtain ⟨c, hc, -⟩ := key y hW; rw [hc, hy, smul_zero]
  · by_cases hW : y ∈ W.pts
    · exact ev_of_pt hW
    · obtain ⟨c, hc, h0⟩ := key y hW; rw [hc, h0 hy, zero_smul]

variable {𝒩 : Type} [Finite 𝒩] {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] (Φ : Bool → ∀ i, B.Frame (V i) A)

/-- **The forms which vanish near the punctures of the pairs.** -/
def farForms (hℓ : 2 ≤ ℓ) (m : ℕ) : Submodule ℝ ((B.sp ℓ hℓ) m) where
  carrier := {w | ∃ r : ℝ, ∀ b i, ∀ y ∈ cap (Φ b i) r, B.ev hℓ m y w = 0}
  add_mem' := fun ⟨r, hr⟩ ⟨r', hr'⟩ => ⟨max r r', fun b i y hy => by rw [map_add, hr b i y (cap_anti (le_max_left _ _) hy), hr' b i y (cap_anti (le_max_right _ _) hy), add_zero]⟩
  zero_mem' := ⟨0, fun _ _ _ _ => map_zero _⟩
  smul_mem' := fun c _ ⟨r, hr⟩ => ⟨r, fun b i y hy => by rw [map_smul, hr b i y hy, smul_zero]⟩

/-- **The forms which vanish near the punctures are dense.** -/
theorem dense_farForms (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (hΓ : ∀ b i, (Φ b i).x ∈ W.Γ) (hU : ∀ b i, (Φ b i).x ∈ (Φ b i).U) : Dense (farForms Φ hℓ m : Set ((B.sp ℓ hℓ) m)) := by
  classical
  have _ := Fintype.ofFinite 𝒩
  have key : ∀ (s : Finset (Bool × 𝒩)) (w : (B.sp ℓ hℓ) m) (ε : ℝ), 0 < ε → ∃ (r : ℝ) (w' : (B.sp ℓ hℓ) m), ‖w' - w‖ < ε ∧ ∀ c ∈ s, ∀ y ∈ cap (Φ c.1 c.2) r, B.ev hℓ m y w' = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun w ε hε => ⟨0, w, by rwa [sub_self, norm_zero], fun c hc => absurd hc (Finset.notMem_empty c)⟩
    | insert c s hc ih =>
      intro w ε hε
      obtain ⟨r, w₁, h1, h2⟩ := ih w (ε / 2) (half_pos hε)
      obtain ⟨r', w₂, h3, h4, h5⟩ := exists_vanish_near (Φ c.1 c.2) hB hℓ (hΓ _ _) (hU _ _) w₁ (half_pos hε)
      refine ⟨max r r', w₂, ?_, fun c' hc' y hy => ?_⟩
      · rw [← sub_add_sub_cancel w₂ w₁ w]
        exact (norm_add_le _ _).trans_lt (by linarith)
      · rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact h5 y (cap_anti (le_max_right _ _) hy)
        · exact h4 y (h2 c' hc' y (cap_anti (le_max_left _ _) hy))
  refine Metric.dense_iff.2 fun w ε hε => ?_
  obtain ⟨r, w', h1, h2⟩ := key Finset.univ w ε hε
  exact ⟨w', by rwa [mem_ball, dist_eq_norm], r, fun b i => h2 (b, i) (Finset.mem_univ _)⟩

end Dense

/-! ## 4. The operator on the surface with the constants -/

section Surface

open NeckSurf

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {ℓ m : ℕ} {δ : 𝒩 → ℝ}
  {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩]

/-- **The ends of the operator `c₀ k + D ξ`**: for any cut-off functions there are maps for which `D e - e' (∂_s + J ∂_t + S)` is compact at each pair, and the operator satisfies `SurfaceEnds`. -/
theorem exists_endTriples (h : FramePairs (Φ true) (Φ false) m J (fun i => (S i).1) δ) (hx : ∀ n n', (Φ true n).x ≠ (Φ false n').x) (hA : B.IsZeroOrder A) (C : ∀ b i, (Φ b i).EndCut)
    {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) {T₀ : FredholmOp (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m)} (hT₀ : T₀.1 = c₀.coprod (D m)) :
    ∃ E : ∀ b i, EndTriple (Φ b i) (C b i) hB hℓ m (h.pos i).le,
      (∀ i, IsCompactOperator (D m ∘L (E true i).pairE (E false i) - (E true i).pairF (E false i) ∘L cylP (J i) (S i) (ℓ + m) (h.pos i).le)) ∧
        SurfaceEnds T₀.1 (fun i => modL (J := J i) (Mdl.bas (V i)) (ℓ + m) (h.pos i).le (h.symm i) (h.smooth i)) (fun i => psiR _ (ℓ + m + 1) (h.pos i).le)
          (fun i => ContinuousLinearMap.inr ℝ (Csts J S) ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ∘L (E true i).pairE (E false i)) (fun i => (E true i).pairF (E false i))
          (fun i => (E true i).pairR (E false i) ∘L ContinuousLinearMap.snd ℝ (Csts J S) ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) := by
  obtain ⟨T₁, T₂, hE⟩ := surfaceEnds_pairs (hB := hB) h hx hA (C true) (C false) hD
  have h1 := hE fun i => seesEnds_psiR (n := finrank ℝ (V i)) (k := ℓ + m + 1) (hδ := (h.pos i).le)
  let E : ∀ b i, EndTriple (Φ b i) (C b i) hB hℓ m (h.pos i).le := fun b => match b with
    | true => T₁
    | false => T₂
  refine ⟨E, fun i => ?_, fun i => ?_, h1.res_self, h1.res_ne⟩
  · have e : modL (J := J i) (Mdl.bas (V i)) (ℓ + m) (h.pos i).le (h.symm i) (h.smooth i) ∘L ContinuousLinearMap.inl ℝ (P (finrank ℝ (V i)) (ℓ + m + 1) (h.pos i).le) (kerLoops (J i) (S i).1 × kerLoops (J i) (S i).1) = cylP (J i) (S i) (ℓ + m) (h.pos i).le :=
      ContinuousLinearMap.ext fun u => (modL_zero (h.smooth i) (h.symm i) u).trans rfl
    exact e ▸ h1.ext i
  · have e : T₀.1 ∘L ContinuousLinearMap.inr ℝ (Csts J S) ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) = D m := by
      rw [hT₀]; exact ContinuousLinearMap.ext fun ξ => (congrArg (· + D m ξ) (map_zero c₀)).trans (zero_add _)
    have := h1.ext i
    rw [← e] at this
    exact this

/-- **A section does not compensate a constant** at a puncture: if `ξ + Λ k = 0` for large `s`, then `k = 0`. -/
theorem _root_.SFT.EndSystem.EndBundle.Frame.cst_eq_zero {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) (ξ : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (k : C(S¹, V)) {r : ℝ}
    (e : ∀ p : ℝ × ℝ, r < p.1 → expPolar p ∈ Φ.φ.target → X.polar Φ.φ p ∉ W.pts → sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar Φ.φ p) ξ + Φ.Λ (X.polar Φ.φ p) (k (p.2 : S¹)) = 0) : k = 0 := by
  have hx : Φ.x ∈ W.pts := Or.inl hΓ
  refine ContinuousMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨g, s₀, hg, -, hg2⟩ := Φ.bdd' hx
  obtain ⟨C, -, hC'⟩ := hg.bound 0
  have hC : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖g p‖ ≤ C := fun p hp => by simpa using hC' p hp
  have hh := (mem_maps.1 (sev_mem hB ξ).1)
  have h1 : Tendsto (fun s : ℝ => sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar Φ.φ (s, t)) ξ) atTop (𝓝 0) := by
    have := (hh.1.tendsto Φ.x).comp (Φ.hφ.tendsto_polar t)
    rwa [hh.2.1 _ hΓ] at this
  have h2 : Tendsto (fun s : ℝ => C * ‖sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar Φ.φ (s, t)) ξ‖) atTop (𝓝 0) := by simpa using h1.norm.const_mul C
  obtain ⟨s₁, h5⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
  refine norm_le_zero_iff.1 (ge_of_tendsto h2 ?_)
  filter_upwards [eventually_gt_atTop r, eventually_ge_atTop s₀, eventually_ge_atTop s₁] with s h3 h4 h6
  obtain ⟨a1, a2, a3⟩ := h5 (s, t) h6
  have e2 : k (t : S¹) = -Φ.Λ' (X.polar Φ.φ (s, t)) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar Φ.φ (s, t)) ξ) := by
    rw [eq_neg_of_add_eq_zero_left (e (s, t) h3 a1 a3), map_neg, neg_neg, Φ.inv _ a2 a3]
  change ‖k (t : S¹)‖ ≤ _
  rw [e2, norm_neg, show Φ.Λ' (X.polar Φ.φ (s, t)) = g (s, t) from hg2 (s, t) h4]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC _ h4) (norm_nonneg _))

/-- **A stabilization with data off the necks.** `b₀ y k` is the value of the constants `k` at `y`; only its form near the first puncture of each pair is used. The operator `c₀ k + D ξ` is stabilized by finitely many forms, which vanish on the ends `s > r₀` of the pairs, and by finitely many conditions, which are linear functions of the value of `ξ + b₀ k` at points off these ends. The number `r₀` does not depend on a length of the necks. -/
theorem exists_stab_offNecks (hΓ : ∀ b i, (Φ b i).x ∈ W.Γ) (hU : ∀ b i, (Φ b i).x ∈ (Φ b i).U) (T₀ : FredholmOp (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m)) (b₀ : X.S → Csts J S →ₗ[ℝ] F)
    (h₂ : ∃ r₁ : ℝ, ∀ k i, ∀ p : ℝ × ℝ, r₁ < p.1 → expPolar p ∈ (Φ true i).φ.target → b₀ (X.polar (Φ true i).φ p) k = (Φ true i).Λ (X.polar (Φ true i).φ p) ((k i).1 (p.2 : S¹))) :
    ∃ (n N : ℕ) (𝒮 : Stab (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) (Fin n → ℝ) (Fin N → ℝ)) (r₀ : ℝ) (y : Fin N → X.S) (f : Fin N → F →L[ℝ] ℝ), 𝒮.Good T₀ ∧
      (∀ a b i, ∀ z ∈ cap (Φ b i) r₀, B.ev hℓ m z (𝒮.c a) = 0) ∧ (∀ j, y j ∉ W.pts ∧ ∀ b i, y j ∉ cap (Φ b i) r₀) ∧ ∀ k ξ j, 𝒮.π (k, ξ) j = f j (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y j) ξ + b₀ (y j) k) := by
  classical
  obtain ⟨r₁, h₂⟩ := h₂
  let Λ : {y // y ∉ W.pts} × (F →L[ℝ] ℝ) → (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] ℝ := fun j =>
    j.2 ∘L ((sev hB (hℓ.trans (Nat.le_succ ℓ)) m j.1.1) ∘L ContinuousLinearMap.snd ℝ _ _ + (LinearMap.toContinuousLinearMap (b₀ j.1.1)) ∘L ContinuousLinearMap.fst ℝ _ _)
  have hs : ∀ e, T₀.1 e = 0 → (∀ i, Λ i e = 0) → e = 0 := fun ⟨k, ξ⟩ _ he => by
    have a1 : ∀ y ∉ W.pts, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y ξ + b₀ y k = 0 := fun y hy => by
      by_contra hne
      obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hne)
      have h3 : f (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y ξ + b₀ y k) = 0 := he (⟨y, hy⟩, f)
      rw [h3] at hf
      exact hne (norm_eq_zero.1 (by exact_mod_cast hf.symm))
    have a2 : k = 0 := funext fun i => Subtype.ext ((Φ true i).cst_eq_zero (hB := hB) (hℓ := hℓ) (hΓ _ _) (hU _ _) ξ (k i).1 (r := r₁) fun p hp hpt hpW => by
      rw [← h₂ k i p hp hpt]; exact a1 _ hpW)
    refine Prod.ext a2 (sev_inj hB fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB _).1 (sev_mem hB _).1 fun y hy => ?_) y)
    have := a1 y hy
    rwa [a2, map_zero, add_zero, ← map_zero (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y)] at this
  obtain ⟨n, N, 𝒮, j, s1, s2, s3⟩ := Stab.exists_good_of T₀ (dense_farForms (m := m) Φ hB hℓ hΓ hU) Λ hs
  choose r hr using fun l : Fin n => s2 fun l' => if l = l' then 1 else 0
  choose r' hr' using fun (q : Fin N) (b : Bool) (i : 𝒩) => (Φ b i).exists_cap_subset (U := {(j q).1.1}ᶜ) (isOpen_compl_singleton.mem_nhds fun e => (j q).1.2 (e ▸ Or.inl (hΓ b i)))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, (∀ l, r l ≤ r₀) ∧ ∀ q b i, r' q b i ≤ r₀ := by
    refine ⟨∑ l, |r l| + ∑ c : Fin N × Bool × 𝒩, |r' c.1 c.2.1 c.2.2|, fun l => ?_, fun q b i => ?_⟩
    · have := Finset.single_le_sum (f := fun l => |r l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
      have := Finset.sum_nonneg fun (c : Fin N × Bool × 𝒩) (_ : c ∈ Finset.univ) => abs_nonneg (r' c.1 c.2.1 c.2.2)
      linarith [le_abs_self (r l)]
    · have := Finset.single_le_sum (f := fun c : Fin N × Bool × 𝒩 => |r' c.1 c.2.1 c.2.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (q, b, i))
      have := Finset.sum_nonneg fun (l : Fin n) (_ : l ∈ Finset.univ) => abs_nonneg (r l)
      linarith [le_abs_self (r' q b i)]
  refine ⟨n, N, 𝒮, r₀, fun q => (j q).1.1, fun q => (j q).2, s1, fun a b i z hz => ?_, fun q => ⟨(j q).1.2, fun b i hc => hr' q b i r₀ (hr₀.2 q b i) hc rfl⟩, fun k ξ q => s3 (k, ξ) q⟩
  have e := ((B.ev hℓ m z ∘L 𝒮.c : (Fin n → ℝ) →L[ℝ] (E2 →L[ℝ] F)) : (Fin n → ℝ) →ₗ[ℝ] (E2 →L[ℝ] F)).pi_apply_eq_sum_univ a
  refine e.trans (Finset.sum_eq_zero fun l _ => ?_)
  refine (congrArg (a l • ·) ?_).trans (smul_zero _)
  exact hr l b i z (cap_anti (hr₀.1 l) hz)

end Surface

end SFT.Orientation
