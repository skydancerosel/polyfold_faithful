import SFT.Building.EndCylinderIndex

/-!
# Operators which agree in a constant linear change of the ambient space

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. Two bundles over the same surface with ends, which are images
of projections in the trivial bundles with the fibres `F` and `F'`, are carried to each other by an isomorphism `e : F ≃ F'`, and with them the terms of
order zero; the fields with asymptotic constants agree up to sections which decay. Then the Cauchy–Riemann operators with asymptotic constants are
carried to each other by isomorphisms on every level.

* **`EndFields.exists_transfer`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {B : W.EndBundle F} {B' : W.EndBundle F'}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X.S → F' →L[ℝ] E2 →L[ℝ] F'} {C C' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] {ℓ m : ℕ}

/-- Sections are carried to sections. -/
lemma secs_clm {hℓ : 2 ≤ ℓ} (e : F →L[ℝ] F') (hP : ∀ y ∉ W.pts, ∀ v, B'.P y (e v) = e (B.P y v)) {h : X.S → F} (hh : h ∈ B.secs ℓ hℓ m) :
    (fun y => e (h y)) ∈ B'.secs ℓ hℓ m := ⟨EndSystem.maps_clm hh.1 e, fun y hy => by rw [hP y hy, hh.2 y hy]⟩

/-- The operator is carried to the operator. -/
lemma cr_clm (e : F →L[ℝ] F') (hP : ∀ y ∉ W.pts, ∀ v, B'.P y (e v) = e (B.P y v)) (hK : ∀ y ∉ W.pts, ∀ v, B'.K y (e v) = e (B.K y v))
    (hA : ∀ y ∉ W.pts, ∀ v w, B.P y v = v → A' y (e v) w = e (A y v w)) {h : X.S → F} {y : X.S} (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y) (hp : B.P y (h y) = h y) :
    B'.cr A' (fun y => e (h y)) y = e ∘L B.cr A h y := by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt A _ hy, cr_pt A' _ hy, ContinuousLinearMap.comp_zero]
  · have h1 : ∀ w, X.d (fun y => e (h y)) y w = e (X.d h y w) := fun w =>
      congrArg (fun L : E2 →L[ℝ] F' => L w) ((e.hasFDerivAt.hasMFDerivAt.comp y hh.hasMFDerivAt).mfderiv)
    ext1 w
    rw [ContinuousLinearMap.comp_apply, cr_off A _ hy, cr_off A' _ hy, _root_.add_apply, _root_.add_apply, dbar_apply _ _ hy, dbar_apply _ _ hy, h1, h1, hP y hy, hK y hy,
      hA y hy _ _ hp, ← map_add, ← map_smul, ← map_add]

/-- **Transfer.** -/
theorem EndFields.exists_transfer (hB : B.IsMatched) (hB' : B'.IsMatched) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (Z : B.EndFields A C) (Z' : B'.EndFields A' C')
    (e : F ≃L[ℝ] F') (σ : C ≃ₗ[ℝ] C') (hP : ∀ y ∉ W.pts, ∀ v, B'.P y (e v) = e (B.P y v)) (hK : ∀ y ∉ W.pts, ∀ v, B'.K y (e v) = e (B.K y v))
    (hz : ∀ y ∉ W.pts, ∀ v w, B.P y v = v → A' y (e v) w = e (A y v w)) (hℓ : 2 ≤ ℓ) (m : ℕ)
    (hr : ∀ z, ∃ r ∈ B'.secs (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m, ∀ y ∉ W.pts, r y = e (Z.X z y) - Z'.X (σ z) y) :
    ∃ (S : ((ScBanach.const C).prod (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m ≃L[ℝ] ((ScBanach.const C').prod (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m)
      (T : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m), (∀ x, Z'.crFull hB' hA' hℓ m (S x) = T (Z.crFull hB hA hℓ m x)) ∧
        ∀ x, (S x).1 = σ x.1 ∧ ∀ y ∉ W.pts, sev hB' (hℓ.trans (Nat.le_succ ℓ)) m y (S x).2 + Z'.X (S x).1 y = e (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + Z.X x.1 y) := by
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  have hP' : ∀ y ∉ W.pts, ∀ v, B.P y (e.symm v) = e.symm (B'.P y v) := fun y hy v => e.injective (by rw [← hP y hy, e.apply_symm_apply, e.apply_symm_apply])
  have hK' : ∀ y ∉ W.pts, ∀ v, B.K y (e.symm v) = e.symm (B'.K y v) := fun y hy v => e.injective (by rw [← hK y hy, e.apply_symm_apply, e.apply_symm_apply])
  -- the forms
  obtain ⟨T, hT⟩ : ∃ T : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m, ∀ x y, B'.ev hℓ m y (T x) = (e : F →L[ℝ] F') ∘L B.ev hℓ m y x := by
    obtain ⟨f, hf⟩ := B.exists_mapOp B' (C := fun _ => (e : F →L[ℝ] F')) (EndSystem.IsCoeff.const _) (fun y hy v => (hK y hy v).symm) hℓ
    obtain ⟨g, hg⟩ := B'.exists_mapOp B (C := fun _ => (e.symm : F' →L[ℝ] F)) (EndSystem.IsCoeff.const _) (fun y hy v => (hK' y hy v).symm) hℓ
    refine ⟨ContinuousLinearEquiv.equivOfInverse (f m) (g m) (fun v => B.ev_inj fun y => ?_) fun v => B'.ev_inj fun y => ?_, fun x y => hf m x y⟩
    · rw [hg, hf]; ext w; exact e.symm_apply_apply _
    · rw [hf, hg]; ext w; exact e.apply_symm_apply _
  -- the sections with the constants
  let Y := Option {y : X.S // y ∉ W.pts}
  let f : Y → (C × (sec hB (ℓ + 1) hℓ') m) →L[ℝ] C' × F' := fun o => ContinuousLinearMap.prod (LinearMap.toContinuousLinearMap (σ : C →ₗ[ℝ] C') ∘L ContinuousLinearMap.fst ℝ _ _)
    (o.elim 0 fun y => (e : F →L[ℝ] F') ∘L (sev hB hℓ' m y.1 ∘L ContinuousLinearMap.snd ℝ _ _ + LinearMap.toContinuousLinearMap (LinearMap.proj y.1 ∘ₗ Z.X) ∘L ContinuousLinearMap.fst ℝ _ _))
  let g : Y → (C' × (sec hB' (ℓ + 1) hℓ') m) →L[ℝ] C' × F' := fun o => ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ _ _)
    (o.elim 0 fun y => (sev hB' hℓ' m y.1 ∘L ContinuousLinearMap.snd ℝ _ _ + LinearMap.toContinuousLinearMap (LinearMap.proj y.1 ∘ₗ Z'.X) ∘L ContinuousLinearMap.fst ℝ _ _))
  have f0 : ∀ o x, (f o x).1 = σ x.1 := fun _ _ => rfl
  have g0 : ∀ o x, (g o x).1 = x.1 := fun _ _ => rfl
  have f1 : ∀ y (hy : y ∉ W.pts) x, (f (some ⟨y, hy⟩) x).2 = e (sev hB hℓ' m y x.2 + Z.X x.1 y) := fun _ _ _ => rfl
  have g1 : ∀ y (hy : y ∉ W.pts) x, (g (some ⟨y, hy⟩) x).2 = sev hB' hℓ' m y x.2 + Z'.X x.1 y := fun _ _ _ => rfl
  have ext' : ∀ {p q : C' × F'}, p.1 = q.1 → p.2 = q.2 → p = q := fun h h' => Prod.ext h h'
  obtain ⟨S, hS⟩ := CylEnd.exists_equiv f g (fun x x' h => by
      have h1 : x.1 = x'.1 := σ.injective (congrArg Prod.fst (h none))
      refine Prod.ext h1 (sev_inj hB fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB x.2).1 (sev_mem hB x'.2).1 fun y hy => ?_) y)
      have h2 := congrArg Prod.snd (h (some ⟨y, hy⟩))
      rw [f1, f1, h1] at h2
      exact add_right_cancel (e.injective h2)) (fun x x' h => by
      have h1 : x.1 = x'.1 := congrArg (fun q : C' × F' => q.1) (h none)
      refine Prod.ext h1 (sev_inj hB' fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB' x.2).1 (sev_mem hB' x'.2).1 fun y hy => ?_) y)
      have h2 := congrArg Prod.snd (h (some ⟨y, hy⟩))
      rw [g1, g1, h1] at h2
      exact add_right_cancel h2) (fun x => by
      obtain ⟨r, hr1, hr2⟩ := hr x.1
      obtain ⟨w, hw⟩ := exists_sec hB' (Submodule.add_mem _ (secs_clm (e : F →L[ℝ] F') hP (sev_mem hB x.2)) hr1)
      refine ⟨(σ x.1, w), fun o => ?_⟩
      rcases o with - | ⟨y, hy⟩
      · rfl
      · refine ext' rfl ?_
        have h1 : sev hB' hℓ' m y w = e (sev hB hℓ' m y x.2) + (e (Z.X x.1 y) - Z'.X (σ x.1) y) := (hw y).trans (congrArg (e (sev hB hℓ' m y x.2) + ·) (hr2 y hy))
        refine (congrArg (· + Z'.X (σ x.1) y) h1).trans ?_
        rw [f1, map_add]; abel) fun x => by
      obtain ⟨r, hr1, hr2⟩ := hr (σ.symm x.1)
      obtain ⟨w, hw⟩ := exists_sec hB (Submodule.sub_mem _ (secs_clm (e.symm : F' →L[ℝ] F) hP' (sev_mem hB' x.2)) (secs_clm (e.symm : F' →L[ℝ] F) hP' hr1))
      refine ⟨(σ.symm x.1, w), fun o => ?_⟩
      rcases o with - | ⟨y, hy⟩
      · exact ext' (σ.apply_symm_apply _) rfl
      · refine ext' (σ.apply_symm_apply _) ?_
        have h1 : sev hB hℓ' m y w = e.symm (sev hB' hℓ' m y x.2) - e.symm (e (Z.X (σ.symm x.1) y) - Z'.X (σ (σ.symm x.1)) y) :=
          (hw y).trans (congrArg (e.symm (sev hB' hℓ' m y x.2) - e.symm ·) (hr2 y hy))
        refine (congrArg (fun q => e (q + Z.X (σ.symm x.1) y)) h1).trans ?_
        rw [g1, σ.apply_symm_apply, map_add, map_sub, e.apply_symm_apply, e.apply_symm_apply]; abel
  have hS2 : ∀ x, (S x).1 = σ x.1 := fun x => congrArg Prod.fst (hS x none)
  have hS3 : ∀ x, ∀ y ∉ W.pts, sev hB' hℓ' m y (S x).2 + Z'.X (S x).1 y = e (sev hB hℓ' m y x.2 + Z.X x.1 y) := fun x y hy => congrArg Prod.snd (hS x (some ⟨y, hy⟩))
  refine ⟨S, T, fun x => B'.ev_inj fun y => ?_, fun x => ⟨hS2 x, hS3 x⟩⟩
  refine (Z'.crFull_ev hB' hA' hℓ m (S x).1 (S x).2 y).trans (Eq.trans ?_ ((hT _ y).trans (congrArg _ (Z.crFull_ev hB hA hℓ m x.1 x.2 y))).symm)
  by_cases hy : y ∈ W.pts
  · rw [cr_pt A _ hy, cr_pt A' _ hy, ContinuousLinearMap.comp_zero]
  · have h1 : (fun y => sev hB' hℓ' m y (S x).2 + Z'.X (S x).1 y) =ᶠ[𝓝 y] fun y => e (sev hB hℓ' m y x.2 + Z.X x.1 y) :=
      (EndSystem.eventually_notMem hy).mono fun z hz => hS3 x z hz
    have h2 : X.d (fun y => sev hB' hℓ' m y (S x).2 + Z'.X (S x).1 y) y = X.d (fun y => e (sev hB hℓ' m y x.2 + Z.X x.1 y)) y := h1.mfderiv_eq
    refine Eq.trans ?_ (cr_clm (e : F →L[ℝ] F') hP hK hz ((mdiff_of_maps (by omega) (sev_mem hB x.2).1 hy).add ((Z.smooth x.1 y hy).mdifferentiableAt (by simp))) ?_)
    · rw [cr_off A' _ hy, cr_off A' _ hy, dbar, dbar, if_neg hy, if_neg hy, h2, hS3 x y hy]; rfl
    · rw [map_add, sev_proj, Z.proj _ y hy]

end SFT.EndSystem.EndBundle
