import SFT.Orientation.FloorSurfOr
import SFT.Building.CylRegularConst

/-!
# The orientation of a floor does not depend on the coordinates at the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

The constants `(b_x, λ_x)` at the punctures are described by holomorphic coordinates, parametrizations of the limit loops and cut-off functions, `D₀ : PunctChoice`. Here `D₀` and `D₁` are two such choices.

* `constrOr_iso`: the orientation `constrOr` is natural in the operator `D`.
* `hasLimits_fields`: the vector field of the constants `(b, λ)` for `D₀` has the limits `(b, λ A₀ / A₁)` for `D₁`, `A₀`, `A₁` the slopes. Both are compared with `b ∂_a + λ A₀ R`.
* **`exists_coordE`**: so there is an isomorphism `(c, s) ↦ (γ c, s + L c)` of the pairs (constants, sections) which does not change the values.
* `floorConstOr_coord`: it takes the orientation `floorConstOr` for `D₀` to the one for `D₁`.
* **`floorSecOr_coord`**: there is an isomorphism `Θ` of the spaces `{e = 0, ℓ = 0}` for `D₀` and `D₁` for which `Θ x` has the same variation of `j` and the same section as `x`. It takes one orientation to the other, for every orientation of `D`.
* **`floorSurfOr_coord`**: the same for `floorSurfOr`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

/-! ## 1. Another operator `D` -/

namespace SFT.Orientation

section Iso

variable {E E' F V N X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  {e : (V × E) →L[ℝ] N} {e' : (V × E') →L[ℝ] N} (c : ConstraintCut e X) (c' : ConstraintCut e' X') {B : V →L[ℝ] F} {D : FredholmOp E F} {D' : FredholmOp E' F} (T : E ≃L[ℝ] E')

/-- The description of `ker e'` by the space `X` of `ker e`. -/
def isoCut (he : ∀ w : V × E, e' (w.1, T w.2) = e w) : ConstraintCut e' X where
  toE := ((ContinuousLinearEquiv.refl ℝ V).prodCongr T).symm.trans c.toE
  fst_eq w := by
    change (c.toE (w.1, T.symm w.2)).1 = e' w
    rw [c.fst_eq, ← he]
    exact congrArg e' (Prod.ext rfl (T.apply_symm_apply w.2))

variable {T}

/-- **The isomorphism `ker e ≃ ker e'`**, `(v, x) ↦ (v, T x)`. -/
def isoE (he : ∀ w : V × E, e' (w.1, T w.2) = e w) : X ≃L[ℝ] X' := (isoCut c T he).change c'

theorem incl_isoE (he : ∀ w : V × E, e' (w.1, T w.2) = e w) (x : X) : c'.incl (isoE c c' he x) = ((c.incl x).1, T (c.incl x).2) := by
  rw [isoE, ConstraintCut.incl_change]; rfl

theorem isoE_op (he : ∀ w : V × E, e' (w.1, T w.2) = e w) (hT : ∀ x, D'.1 (T x) = ContinuousLinearEquiv.refl ℝ F (D.1 x)) (x : X) : (c'.op B D').1 (isoE c c' he x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := by
  change plusOp B D' (c'.incl (isoE c c' he x)) = plusOp B D (c.incl x)
  rw [incl_isoE, plusOp_apply, plusOp_apply, hT]; rfl

/-- **`constrOr` is natural in the operator `D`.** -/
theorem constrOr_iso (he : ∀ w : V × E, e' (w.1, T w.2) = e w) (hT : ∀ x, D'.1 (T x) = ContinuousLinearEquiv.refl ℝ F (D.1 x)) (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) :
    conjOr (isoE c c' he) (ContinuousLinearEquiv.refl ℝ F) (isoE_op c c' he hT) (constrOr c B κ ν o) = constrOr c' B κ ν (conjOr T (ContinuousLinearEquiv.refl ℝ F) hT o) := by
  let c₁ := isoCut c T he
  have h1 : ∀ x, (c₁.op B D').1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := fun x => by
    change B (c.incl x).1 + D'.1 (T (c.incl x).2) = B (c.incl x).1 + D.1 (c.incl x).2
    rw [hT]; rfl
  have key : constrOr c₁ B κ ν (conjOr T (ContinuousLinearEquiv.refl ℝ F) hT o) = conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) h1 (constrOr c B κ ν o) := by
    refine constrOr_eq_of ?_
    have q1 : ∀ v, (prodOp (zK N) (c₁.op B D')).1 ((ContinuousLinearEquiv.refl ℝ N).prodCongr (ContinuousLinearEquiv.refl ℝ X) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK N) (c.op B D)).1 v) := fun v => Prod.ext rfl (h1 v.2)
    have q2 : ∀ v, (prodOp (zK V) D').1 ((ContinuousLinearEquiv.refl ℝ V).prodCongr T v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK V) D).1 v) := fun v => Prod.ext rfl (hT v.2)
    have s1 := conj_sumRay _ _ (zK_equiv (ContinuousLinearEquiv.refl ℝ N)) _ _ h1 q1 ν (constrOr c B κ ν o)
    have s2 := conj_sumRay _ _ (zK_equiv (ContinuousLinearEquiv.refl ℝ V)) _ _ hT q2 κ o
    rw [conjOr_refl] at s1 s2
    rw [← s1, ← s2, constrOr_spec, ← glue_eq_conjOr (near_of_eq q1), ← glue_eq_conjOr (near_of_eq q2), glue_glue _ _ ((c.near B D).trans (near_of_eq q1)), glue_glue _ _ ((near_of_eq q2).trans (c₁.near B D'))]
    refine glue_congr _ _ (fun w => ?_) (fun _ => rfl) _
    change c.toE w = c.toE (w.1, T.symm (T w.2))
    rw [T.symm_apply_apply]
  have h3 := constrOr_change c₁ c' B κ ν (conjOr T (ContinuousLinearEquiv.refl ℝ F) hT o)
  rw [key, conjOr_conjOr_congr h1 (c₁.change_op c' B D') (isoE_op c c' he hT) (fun _ => rfl) (fun _ => rfl)] at h3
  exact h3

/-- **Columns and a triangular isomorphism** which intertwines the operators. -/
theorem conjOr_cols_tri (δ : V ≃L[ℝ] V) (L : V →L[ℝ] E) (B₁ B₂ : V →L[ℝ] F) (h : ∀ w, (colsOp B₂ D).1 (triE δ (ContinuousLinearEquiv.refl ℝ E) L w) = ContinuousLinearEquiv.refl ℝ F ((colsOp B₁ D).1 w)) (κ : Or (zK V)) (o : Or D) :
    conjOr (triE δ (ContinuousLinearEquiv.refl ℝ E) L) (ContinuousLinearEquiv.refl ℝ F) h (colsOr B₁ κ o) = colsOr B₂ (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) κ) o := by
  have i : ∀ v, D.1 (ContinuousLinearEquiv.refl ℝ E v) = ContinuousLinearEquiv.refl ℝ F (D.1 v) := fun _ => rfl
  have h1 := glue_cols_tri δ (near_of_eq i) L B₁ B₂ κ o
  rw [glue_eq_conjOr (near_of_eq i) i, conjOr_refl, glue_eq_conjOr _ h] at h1
  exact h1

end Iso

end SFT.Orientation

namespace SFT

open EndSystem EndSystem.EndBundle Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ D₁ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-! ## 2. The change of the coordinates -/

/-- The change of the constants: `(b, λ) ↦ (b, λ A₀ / A₁)`. -/
def coordC : (W.Γ → ℝ × ℝ) →L[ℝ] (W.Γ → ℝ × ℝ) := ContinuousLinearMap.pi fun x =>
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (((D₀ x).A * (D₁ x).A⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W.Γ => ℝ × ℝ) x

theorem coordC_apply (c : W.Γ → ℝ × ℝ) (x : W.Γ) : coordC D₀ D₁ c x = ((c x).1, ((D₀ x).A * (D₁ x).A⁻¹) * (c x).2) := rfl

include ho in
theorem coordC_coordC (c : W.Γ → ℝ × ℝ) : coordC D₁ D₀ (coordC D₀ D₁ c) = c := funext fun x => by
  have h0 := slope_ne_zero_of_orbit ho D₀ x
  have h1 := slope_ne_zero_of_orbit ho D₁ x
  rw [coordC_apply, coordC_apply]
  refine Prod.ext rfl ?_
  change (D₁ x).A * (D₀ x).A⁻¹ * ((D₀ x).A * (D₁ x).A⁻¹ * (c x).2) = (c x).2
  field_simp

/-- The change of the constants, as an isomorphism. -/
def coordG : (W.Γ → ℝ × ℝ) ≃L[ℝ] (W.Γ → ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse (coordC D₀ D₁) (coordC D₁ D₀) (coordC_coordC ho D₀ D₁) (coordC_coordC ho D₁ D₀)

/-- It is complex linear. -/
theorem coordG_rot (c : W.Γ → ℝ × ℝ) : coordG ho D₀ D₁ (constRot D₀ c) = constRot D₁ (coordG ho D₀ D₁ c) := funext fun x => by
  have h0 := slope_ne_zero_of_orbit ho D₀ x
  have h1 := slope_ne_zero_of_orbit ho D₁ x
  change coordC D₀ D₁ (constRot D₀ c) x = constRot D₁ (coordC D₀ D₁ c) x
  rw [coordC_apply, constRot_apply, constRot_apply, coordC_apply]
  refine Prod.ext ?_ ?_
  · change -(D₀ x).A * (c x).2 = -(D₁ x).A * ((D₀ x).A * (D₁ x).A⁻¹ * (c x).2)
    field_simp
  · change (D₀ x).A * (D₁ x).A⁻¹ * ((D₀ x).A⁻¹ * (c x).1) = (D₁ x).A⁻¹ * (c x).1
    field_simp

include ho in
/-- **The limits of the vector field of the constants in other coordinates.** -/
theorem hasLimits_fields (c : W.Γ → ℝ × ℝ) : HasLimits 𝒜 D₁ (coordC D₀ D₁ c) ((D₀.fields 𝒜 h).X c) where
  smooth := (D₀.fields 𝒜 h).smooth c
  proj := (D₀.fields 𝒜 h).proj c
  punct x k m := by
    have hx : x.1 ∈ W.pts := Or.inl x.2
    have hA := slope_ne_zero_of_orbit ho D₁ x
    -- the field for `D₀`, in the coordinates of `D₁`
    have h1 : P1WiEnd k (W.w m x) fun p => constSec H Φ u ((c x).1, (c x).2 * (D₀ x).A) (X.polar (D₁ x).φ p) - (D₀ x).field 𝒜 (c x) (X.polar (D₁ x).φ p) := by
      have e1 : EndClass k (W.w m x) (fun p => (fun y => constSec H Φ u ((c x).1, (c x).2 * (D₀ x).A) y - (D₀ x).field 𝒜 (c x) y) (X.polar (D₀ x).φ p)) 0 := by
        rw [EndClass]; simpa only [sub_zero] using (D₀ x).end_sub_constSec 𝒜 h (c x) k m
      have e2 := NodedSurface.endClass_change (f := fun y => constSec H Φ u ((c x).1, (c x).2 * (D₀ x).A) y - (D₀ x).field 𝒜 (c x) y) (D₀ x).end_.hol (D₁ x).end_.hol e1
      rw [EndClass] at e2
      simpa only [sub_zero] using e2
    have h2 := (D₁ x).end_sub_constSec 𝒜 h (coordC D₀ D₁ c x) k m
    have h3 := ((D₁ x).asy_field 𝒜 h (coordC D₀ D₁ c x)).cls k m
    have e3 : ((coordC D₀ D₁ c x).1, (coordC D₀ D₁ c x).2 * (D₁ x).A) = ((c x).1, (c x).2 * (D₀ x).A) := by
      rw [coordC_apply]
      refine Prod.ext rfl ?_
      change (D₀ x).A * (D₁ x).A⁻¹ * (c x).2 * (D₁ x).A = (c x).2 * (D₀ x).A
      field_simp
    rw [e3] at h2
    obtain ⟨s, hs⟩ := (D₁ x).end_.hol.exists_polar_mem (nhdsWithin_le_nhds (D₀.fields_near 𝒜 h c x))
    refine ((h2.add (h1.clm (-ContinuousLinearMap.id ℝ (ℝ × (ι → ℝ))))).add h3).congr (s₁ := s) fun p hp => ?_
    rw [show (D₀.fields 𝒜 h).X c (X.polar (D₁ x).φ p) = (D₀ x).field 𝒜 (c x) (X.polar (D₁ x).φ p) from (hs p hp).2]
    simp only [_root_.neg_apply, ContinuousLinearMap.id_apply]
    abel
  node x hx hΓ := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    have h0 := D₀.fields_off 𝒜 h c hx hΓ
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds h0)
    refine ⟨φ, hφ, fun k m => (end_zero (W.w_nonneg m x)).congr (s₁ := s) fun p hp => ?_⟩
    rw [show (D₀.fields 𝒜 h).X c (X.polar φ p) = 0 from (hs p hp).2, h0.self_of_nhds, sub_zero]
  pair x y hxy := by
    rw [(D₀.fields_off 𝒜 h c (mem_pts_left W hxy) (W.disj _ hxy x (Sym2.mem_mk_left _ _))).self_of_nhds, (D₀.fields_off 𝒜 h c (mem_pts_right W hxy) (W.disj _ hxy y (Sym2.mem_mk_right _ _))).self_of_nhds]

/-- **The change of the coordinates**: an isomorphism `(c, s) ↦ (γ c, s + L c)` which does not change the values. -/
theorem exists_coordSec : ∃ L : (W.Γ → ℝ × ℝ) →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m,
    ∀ (w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ), ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (triE (coordG ho D₀ D₁) (ContinuousLinearEquiv.refl ℝ _) L w) = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w := by
  choose q hq1 hq2 using fun c => exists_reps_map 𝒜 h D₁ (hasLimits_fields 𝒜 h ho D₀ D₁ c) hℓ m
  have uni : ∀ {p p' : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}, (∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y p = fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y p') → p = p' := fun {p p'} e =>
    sub_eq_zero.1 (fullEv_injective (D₀ := D₁) ho fun y hy => by rw [map_sub, e y hy, sub_self])
  let L₀ : (W.Γ → ℝ × ℝ) →ₗ[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m :=
    { toFun := fun c => (q c).2
      map_add' := fun c c' => congrArg Prod.snd (uni (p := q (c + c')) (p' := q c + q c') fun y hy => by
        rw [map_add, hq2 _ y hy, hq2 _ y hy, hq2 _ y hy, map_add]; rfl)
      map_smul' := fun r c => congrArg Prod.snd (uni (p := q (r • c)) (p' := r • q c) fun y hy => by
        rw [map_smul, hq2 _ y hy, hq2 _ y hy, map_smul]; rfl) }
  refine ⟨LinearMap.toContinuousLinearMap L₀, fun w y hy => ?_⟩
  have e1 : (D₀.fields 𝒜 h).X w.1 y = sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y (q w.1).2 + (D₁.fields 𝒜 h).X (coordC D₀ D₁ w.1) y := by
    have := hq2 w.1 y hy
    rw [fullEv_apply, hq1] at this; exact this.symm
  rw [fullEv_apply, fullEv_apply, e1]
  change sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y (w.2 + (q w.1).2) + (D₁.fields 𝒜 h).X (coordC D₀ D₁ w.1) y = _
  rw [map_add, add_assoc]

/-- The section by which the constants for `D₀` and `D₁` differ. -/
def coordSec : (W.Γ → ℝ × ℝ) →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m := (exists_coordSec 𝒜 h ho D₀ D₁ hℓ m).choose

/-- **The isomorphism of the pairs (constants, sections)** for `D₀` and `D₁`. -/
def coordE : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ ≃L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := triE (coordG ho D₀ D₁) (ContinuousLinearEquiv.refl ℝ _) (coordSec 𝒜 h ho D₀ D₁ hℓ m)

/-- **It does not change the values.** -/
theorem fullEv_coordE (w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {y : X.S} (hy : y ∉ W.pts) :
    fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (coordE 𝒜 h ho D₀ D₁ hℓ m w) = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w := (exists_coordSec 𝒜 h ho D₀ D₁ hℓ m).choose_spec w y hy

theorem reps_coordE {w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {ξ : X.S → ℝ × (ι → ℝ)} (hw : Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w ξ) : Reps m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (coordE 𝒜 h ho D₀ D₁ hℓ m w) ξ :=
  fun y hy => (fullEv_coordE 𝒜 h ho D₀ D₁ hℓ m w hy).trans (hw y hy)

/-- It intertwines the operators. -/
theorem floorMapOp_coord (w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) :
    (floorMapOp 𝒜 h ho D₁ hℓ m).1 (coordE 𝒜 h ho D₀ D₁ hℓ m w) = ContinuousLinearEquiv.refl ℝ _ ((floorMapOp 𝒜 h ho D₀ hℓ m).1 w) := EndSystem.EndBundle.ev_inj (B := mapBundle 𝒜 h) fun y => by
  have h1 : Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w := fun _ _ => rfl
  exact ((reps_coordE 𝒜 h ho D₀ D₁ hℓ m h1).crFull (isZeroOrder_mapTerm 𝒜 h) y).trans (h1.crFull (isZeroOrder_mapTerm 𝒜 h) y).symm

/-- **The orientation with the constants** does not depend on the coordinates. -/
theorem floorConstOr_coord (o : Or (floorSec 𝒜 h ho hℓ m)) : conjOr (coordE 𝒜 h ho D₀ D₁ hℓ m) (ContinuousLinearEquiv.refl ℝ _) (floorMapOp_coord 𝒜 h ho D₀ D₁ hℓ m) (floorConstOr 𝒜 h ho D₀ hℓ m o) = floorConstOr 𝒜 h ho D₁ hℓ m o := by
  have h1 : ∀ w, (colsOp (constCol 𝒜 h ho D₁ hℓ m) (floorSec 𝒜 h ho hℓ m)).1 (triE (coordG ho D₀ D₁) (ContinuousLinearEquiv.refl ℝ _) (coordSec 𝒜 h ho D₀ D₁ hℓ m) w) =
      ContinuousLinearEquiv.refl ℝ _ ((colsOp (constCol 𝒜 h ho D₀ hℓ m) (floorSec 𝒜 h ho hℓ m)).1 w) := fun w =>
    (floorMapOp_eq 𝒜 h ho D₁ hℓ m (coordE 𝒜 h ho D₀ D₁ hℓ m w)).symm.trans ((floorMapOp_coord 𝒜 h ho D₀ D₁ hℓ m w).trans (floorMapOp_eq 𝒜 h ho D₀ hℓ m w))
  have h2 := conjOr_cols_tri (coordG ho D₀ D₁) (coordSec 𝒜 h ho D₀ D₁ hℓ m) (constCol 𝒜 h ho D₀ hℓ m) (constCol 𝒜 h ho D₁ hℓ m) h1 (vcx (constRot_sq ho D₀)) o
  rw [conjOr_vcx (constRot_sq ho D₀) (constRot_sq ho D₁) (coordG ho D₀ D₁) (coordG_rot ho D₀ D₁) (zK_equiv _)] at h2
  have h3 : ∀ w, (floorMapOp 𝒜 h ho D₁ hℓ m).1 (coordE 𝒜 h ho D₀ D₁ hℓ m w) = ContinuousLinearEquiv.refl ℝ _ ((colsOp (constCol 𝒜 h ho D₀ hℓ m) (floorSec 𝒜 h ho hℓ m)).1 w) := fun w => (floorMapOp_coord 𝒜 h ho D₀ D₁ hℓ m w).trans (floorMapOp_eq 𝒜 h ho D₀ hℓ m w)
  rw [floorConstOr, floorConstOr, ← h2, conjOr_conjOr_congr (floorMapOp_eq 𝒜 h ho D₀ hℓ m) (floorMapOp_coord 𝒜 h ho D₀ D₁ hℓ m) h3 (fun _ => rfl) (fun _ => rfl),
    conjOr_conjOr_congr h1 (floorMapOp_eq 𝒜 h ho D₁ hℓ m) h3 (fun _ => rfl) (fun _ => rfl)]

/-! ## 3. The operator of a floor -/

variable {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hJ : IsHolAmb W 𝒜 a u) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (c₁ : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c₂ : ConstraintCut (𝒦.conV 𝒜 h D₁ hℓ m V) X₂)

/-- The columns of the variations do not depend on the coordinates. -/
theorem varCol_coord : varCol 𝒜 h ho D₁ hℓ m 𝒱 hW = varCol 𝒜 h ho D₀ hℓ m 𝒱 hW := ContinuousLinearMap.ext fun v => EndSystem.EndBundle.ev_inj (B := mapBundle 𝒜 h) fun y => (ev_varCol ..).trans (ev_varCol ..).symm

/-- The constraints of the changed pair are the same. -/
theorem conV_coord (w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : 𝒦.conV 𝒜 h D₁ hℓ m V (w.1, coordE 𝒜 h ho D₀ D₁ hℓ m w.2) = 𝒦.conV 𝒜 h D₀ hℓ m V w := by
  have h1 : Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2 fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w.2 := fun _ _ => rfl
  exact ((reps_coordE 𝒜 h ho D₀ D₁ hℓ m h1).con 𝒦).trans (h1.con 𝒦).symm

/-- **The orientation on `{e = 0}` does not depend on the coordinates.** -/
theorem floorOr_coord : ∃ (Θ : X₁ ≃L[ℝ] X₂) (hΘ : ∀ x, (c₂.op (varCol 𝒜 h ho D₁ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₁ hℓ m)).1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((c₁.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x)),
    (∀ x, c₂.incl (Θ x) = ((c₁.incl x).1, coordE 𝒜 h ho D₀ D₁ hℓ m (c₁.incl x).2)) ∧
    ∀ o : Or (floorSec 𝒜 h ho hℓ m), conjOr Θ (ContinuousLinearEquiv.refl ℝ _) hΘ (floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c₁ (floorConstOr 𝒜 h ho D₀ hℓ m o)) = floorOr 𝒜 h ho D₁ hℓ m 𝒱 𝒦 hW ht c₂ (floorConstOr 𝒜 h ho D₁ hℓ m o) := by
  have he := conV_coord 𝒜 h ho D₀ D₁ hℓ m (V := V) 𝒦
  have hT := floorMapOp_coord 𝒜 h ho D₀ D₁ hℓ m
  have key : ∀ (B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m) (_ : B = varCol 𝒜 h ho D₀ hℓ m 𝒱 hW),
      ∃ (hΘ : ∀ x, (c₂.op B (floorMapOp 𝒜 h ho D₁ hℓ m)).1 (isoE c₁ c₂ he x) = ContinuousLinearEquiv.refl ℝ _ ((c₁.op (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x)),
      ∀ o : Or (floorSec 𝒜 h ho hℓ m), conjOr (isoE c₁ c₂ he) (ContinuousLinearEquiv.refl ℝ _) hΘ (floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c₁ (floorConstOr 𝒜 h ho D₀ hℓ m o)) =
        constrOr c₂ B (vcx 𝒱.rot_rot) (𝒦.conOr ht) (floorConstOr 𝒜 h ho D₁ hℓ m o) := by
    rintro _ rfl
    refine ⟨isoE_op c₁ c₂ he hT, fun o => ?_⟩
    rw [floorOr, constrOr_iso c₁ c₂ he hT, floorConstOr_coord]
  obtain ⟨hΘ, h1⟩ := key _ (varCol_coord 𝒜 h ho D₀ D₁ hℓ m 𝒱 hW)
  exact ⟨isoE c₁ c₂ he, hΘ, incl_isoE c₁ c₂ he, h1⟩

/-- **The orientation of the operator of a floor does not depend on the coordinates at the punctures**, the parametrizations of the limit loops and the cut-off functions. `Θ x` has the same variation of `j` as `x`, and the same values up to a shift of the floors. -/
theorem floorSecOr_coord (τ : Or (Orientation.zK (I → ℝ))) :
    ∃ (Θ : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : ∀ x, (floorSplit 𝒜 h ho D₁ hℓ m 𝒱 𝒦 hJ hW c₂).op.1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hJ hW c₁).op.1 x)),
      (∀ x, c₂.incl ((floorSplit 𝒜 h ho D₁ hℓ m 𝒱 𝒦 hJ hW c₂).incl (Θ x)) = ((c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hJ hW c₁).incl x)).1, coordE 𝒜 h ho D₀ D₁ hℓ m (c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hJ hW c₁).incl x)).2)) ∧
      ∀ o : Or (floorSec 𝒜 h ho hℓ m), conjOr Θ (ContinuousLinearEquiv.refl ℝ _) hΘ (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hJ hW ht c₁ τ o) = floorSecOr 𝒜 h ho D₁ hℓ m 𝒱 𝒦 hJ hW ht c₂ τ o := by
  obtain ⟨Θ, hΘ, h1, h2⟩ := floorOr_coord 𝒜 h ho D₀ D₁ hℓ m 𝒱 𝒦 hW ht c₁ c₂
  let d₁ := floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hJ hW c₁
  let d₂ := floorSplit 𝒜 h ho D₁ hℓ m 𝒱 𝒦 hJ hW c₂
  have s₁ : ∀ w, c₁.incl (d₁.shift w) = (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 hJ w) := fun w => by
    have e : d₁.shift w = cutShift c₁ _ w := cutSplit_shift ..
    rw [e]; exact incl_cutShift c₁ _ (conV_shift 𝒜 h D₀ hℓ m 𝒦 hJ) _
  have s₂ : ∀ w, c₂.incl (d₂.shift w) = (0, floorShiftMap 𝒜 h D₁ hℓ m 𝓁 hJ w) := fun w => by
    have e : d₂.shift w = cutShift c₂ _ w := cutSplit_shift ..
    rw [e]; exact incl_cutShift c₂ _ (conV_shift 𝒜 h D₁ hℓ m 𝒦 hJ) _
  have hs : ∀ w, Θ (d₁.shift w) = d₂.shift w := fun w => c₂.incl_injective (by
    rw [h1, s₁, s₂]
    refine Prod.ext rfl (sub_eq_zero.1 (fullEv_injective (D₀ := D₁) ho fun y hy => ?_))
    change fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (coordE 𝒜 h ho D₀ D₁ hℓ m (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 hJ w) - floorShiftMap 𝒜 h D₁ hℓ m 𝓁 hJ w) = 0
    rw [map_sub, reps_coordE 𝒜 h ho D₀ D₁ hℓ m (reps_floorShift 𝒜 h D₀ hℓ m 𝓁 hJ w) y hy, reps_floorShift 𝒜 h D₁ hℓ m 𝓁 hJ w y hy, sub_self])
  -- the levels are the same, so there is no shift
  have hl : ∀ x, d₂.incl (d₁.trans d₂ Θ hs x) = Θ (d₁.incl x) := fun x => by
    have e0 : cutLevel c₂ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) (Θ (d₁.incl x)) = 0 := by
      change 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c₂.incl (Θ (d₁.incl x))).2 = 0
      rw [h1]
      have r1 : Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c₁.incl (d₁.incl x)).2 fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c₁.incl (d₁.incl x)).2 := fun _ _ => rfl
      have r2 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c₁.incl (d₁.incl x)).2 = 0 := congrArg Prod.fst (d₁.toE_incl x)
      exact funext fun i => ((reps_coordE 𝒜 h ho D₀ D₁ hℓ m r1).lev i).trans ((r1.lev i).symm.trans (congrFun r2 i))
    have e1 : (d₂.toE (Θ (d₁.incl x))).1 = 0 := e0
    have e2 := d₂.shift_add_incl (Θ (d₁.incl x))
    rw [e1, map_zero, zero_add] at e2
    exact e2
  refine ⟨d₁.trans d₂ Θ hs, d₁.trans_op d₂ Θ hs hΘ, fun x => (congrArg c₂.incl (hl x)).trans (h1 _), fun o => ?_⟩
  have e := levelOr_natural d₁ d₂ Θ hs hΘ τ (floorOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c₁ (floorConstOr 𝒜 h ho D₀ hℓ m o))
  rw [h2] at e
  exact e

/-- **The same for the orientation from the trivializations of the orbits.** -/
theorem floorSurfOr_coord [DecidableEq W.Γ] {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l) (τ : Or (Orientation.zK (I → ℝ))) :
    ∃ (Θ : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : ∀ x, (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₁ hℓ m 𝒱 𝒦 hJ hW c₂).op.1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hJ hW c₁).op.1 x)),
      (∀ x, c₂.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₁ hℓ m 𝒱 𝒦 hJ hW c₂).incl (Θ x)) =
        ((c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hJ hW c₁).incl x)).1, coordE 𝒜 h 𝒪.hasOrbitEnds D₀ D₁ hℓ m (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hJ hW c₁).incl x)).2)) ∧
      conjOr Θ (ContinuousLinearEquiv.refl ℝ _) hΘ (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hJ hW ht c₁ τ hU hl hl') = floorSurfOr 𝒜 h D₁ hℓ m 𝒱 𝒦 hJ hW ht c₂ τ hU hl hl' := by
  obtain ⟨Θ, hΘ, h1, h2⟩ := floorSecOr_coord 𝒜 h 𝒪.hasOrbitEnds D₀ D₁ hℓ m 𝒱 𝒦 hJ hW ht c₁ c₂ τ
  exact ⟨Θ, hΘ, h1, h2 _⟩

end SFT
