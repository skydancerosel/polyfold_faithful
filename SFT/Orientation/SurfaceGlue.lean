import SFT.Orientation.SurfaceModel
import SFT.Orientation.StackOrder

/-!
# Gluing of orientations on surfaces: finitely many necks between two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 3.1, §11, §15; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

The operators `D_u` of the upper and `D_v` of the lower floor have all their asymptotic constants as variables: those at the interface, `K = ∏_n ker A_n`, are the last variable, those at the other ends are a part of the first one. The matched operator is `(D_v, D_u)` on the pairs with equal constants at the interface.

* `totGlueOr`: an orientation of `T` gives one of `D`, if a total gluing map takes `T` to `D ⊕ D_{anti}` up to a compact operator and `D_{anti}` is an isomorphism.
* **`surf_glue_transport`**: the transport of orientations when the lengths of all necks tend to infinity, together with the total gluing.
* `NeckEnds.match`: the ends of the matched operator, from the positive ends of the lower and the negative ends of the upper floor.
* `stackSurfOr κ o_u o_v`: the glued orientation; `stackSurfOr_spec`: its characterization by `o_u ⊕ o_v`; **`stack_surf_transport`**: it is the transport through the long necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. The total gluing -/

section Tot

variable {E F G H G₀ H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
variable {A : E ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {T : FredholmOp E F} {S : FredholmOp G H} {S₀ : FredholmOp G₀ H₀}

/-- **The orientation of `S`** from one of `T`, if `T` is taken to `S ⊕ S₀` up to a compact operator and `S₀` is an isomorphism, with the orientation `1 ⊗ 1*`. -/
def totGlueOr (h : Near A Γ T (prodOp S S₀)) (h₀ : IsIso S₀) (o : Or T) : Or S := (exists_unique_sumRay (unitOr h₀) (glue h o)).choose

theorem sumRay_totGlueOr (h : Near A Γ T (prodOp S S₀)) (h₀ : IsIso S₀) (o : Or T) : sumRay (totGlueOr h h₀ o) (unitOr h₀) = glue h o := (exists_unique_sumRay (unitOr h₀) (glue h o)).choose_spec.1

theorem totGlueOr_eq_of (h : Near A Γ T (prodOp S S₀)) (h₀ : IsIso S₀) {o : Or T} {q : Or S} (e : sumRay q (unitOr h₀) = glue h o) : totGlueOr h h₀ o = q := ((exists_unique_sumRay (unitOr h₀) (glue h o)).choose_spec.2 q e).symm

theorem totGlueOr_sgn (h : Near A Γ T (prodOp S S₀)) (h₀ : IsIso S₀) (o : Or T) (m : ℕ) : totGlueOr h h₀ (sgn m o) = sgn m (totGlueOr h h₀ o) := totGlueOr_eq_of h h₀ (by rw [sumRay_sgn_left, sumRay_totGlueOr, glue_sgn])

/-- If the gluing map takes `T'` exactly to `S ⊕ S₀`, and `T' - T` is compact, then it takes `T` to `S ⊕ S₀` up to a compact operator. -/
theorem near_of_cpt {T' : FredholmOp E F} (k : Cpt T T') (e : ∀ v, (prodOp S S₀).1 (A v) = Γ (T'.1 v)) : Near A Γ T (prodOp S S₀) := by
  change Cpt (conjOp A Γ T) _
  rw [eq_conjOp A Γ e]
  exact Cpt.conj A Γ (conjOp_spec _ _ _) (conjOp_spec _ _ _) k

end Tot

/-! ## 2. The transport on a surface, with the total gluing -/

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩]

section Surf

variable {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n} (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
variable {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n}

include hD in
/-- **The transport of orientations when all necks become long.** If total gluing maps `A`, `Γ` take the operator with the necks to `S ⊕ S₀`, `S₀` an isomorphism, then the transport of an orientation `o` of `T` through the stabilized operators becomes `totGlueOr o ⊕ (1 ⊗ 1*)`. The spaces for the glued surface may depend on the lengths. -/
theorem surf_glue_transport (T : FredholmOp E F) (hE : NeckEnds T.1 D ψ η e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A₁ B₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁] (𝒮 : Stab E F A₁ B₁) (h𝒮 : 𝒮.Good T)
    {G H G₀ H₀ : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)] [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)] [∀ i, CompleteSpace (G₀ i)]
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, NormedSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)] {A : ∀ i, E ≃L[ℝ] (G i × G₀ i)} {Γ : ∀ i, F ≃L[ℝ] (H i × H₀ i)} {S : ∀ i, FredholmOp (G i) (H i)} {S₀ : ∀ i, FredholmOp (G₀ i) (H₀ i)} (h₀ : ∀ i, IsIso (S₀ i))
    (hA : ∀ i v, (prodOp (S i) (S₀ i)).1 (A i v) = Γ i ((surfOp T (fun n => (hD n).isCompact) e' r (R i)).1 v)) :
    ∀ᶠ i in l, ∃ h' : 𝒮.Good (surfOp T (fun n => (hD n).isCompact) e' r (R i)), ∀ o : Or T,
      conjOr (A i) (Γ i) (hA i) (Stab.move h𝒮 h' o) = sumRay (totGlueOr (near_of_cpt (cpt_surfOp T (fun n => (hD n).isCompact) e' r (R i)) (hA i)) (h₀ i) o) (unitOr (h₀ i)) := by
  filter_upwards [surf_transport hD T hE hR 𝒮 h𝒮] with i ⟨h', κ, e₁⟩
  refine ⟨h', fun o => ?_⟩
  rw [e₁, sumRay_totGlueOr]
  exact (tr_conj _ _ (conjOp_spec _ _ _) (hA i) κ (near_of_cpt κ (hA i)) o).symm

end Surf

/-! ## 3. Two floors -/

section Floors

variable {X₁ X₂ Y₁ Y₂ W W₁ W₂ : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X₁ n)] [∀ n, NormedSpace ℝ (X₁ n)] [∀ n, CompleteSpace (X₁ n)] [∀ n, NormedAddCommGroup (X₂ n)] [∀ n, NormedSpace ℝ (X₂ n)] [∀ n, CompleteSpace (X₂ n)]
  [∀ n, NormedAddCommGroup (Y₁ n)] [∀ n, NormedSpace ℝ (Y₁ n)] [∀ n, CompleteSpace (Y₁ n)] [∀ n, NormedAddCommGroup (Y₂ n)] [∀ n, NormedSpace ℝ (Y₂ n)] [∀ n, CompleteSpace (Y₂ n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)] [∀ n, NormedAddCommGroup (W₁ n)] [∀ n, NormedSpace ℝ (W₁ n)] [∀ n, CompleteSpace (W₁ n)] [∀ n, NormedAddCommGroup (W₂ n)] [∀ n, NormedSpace ℝ (W₂ n)] [∀ n, CompleteSpace (W₂ n)]
variable {E₁ E₂ F₁ F₂ K : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- `(x₁, x₂) ↦ ((e₁ x₁, e₂ x₂), 0)`. -/
def matchExt (e₁ : ∀ n, X₁ n →L[ℝ] (E₁ × K)) (e₂ : ∀ n, X₂ n →L[ℝ] (E₂ × K)) (n : 𝒩) : (X₁ n × X₂ n) →L[ℝ] ((E₁ × E₂) × K) := ContinuousLinearMap.inl ℝ (E₁ × E₂) K ∘L (ContinuousLinearMap.fst ℝ E₁ K ∘L e₁ n).prodMap (ContinuousLinearMap.fst ℝ E₂ K ∘L e₂ n)

/-- `((v₁, v₂), b) ↦ (r₁ (v₁, b), r₂ (v₂, b))`. -/
def matchRes (r₁ : ∀ n, (E₁ × K) →L[ℝ] X₁ n) (r₂ : ∀ n, (E₂ × K) →L[ℝ] X₂ n) (n : 𝒩) : ((E₁ × E₂) × K) →L[ℝ] (X₁ n × X₂ n) := matchL (r₁ n) (r₂ n)

/-- **The ends of the matched operator.** `T₁` is the operator of the lower floor with its positive ends, `T₂` the one of the upper floor with its negative ends; the columns for the constants do not appear in the extension maps. -/
theorem NeckEnds.match {T₁ : (E₁ × K) →L[ℝ] F₁} {T₂ : (E₂ × K) →L[ℝ] F₂} {D₁ : ∀ n, (X₁ n × W₁ n) →L[ℝ] Y₁ n} {D₂ : ∀ n, (X₂ n × W₂ n) →L[ℝ] Y₂ n} {ψ₁ : ∀ n, ℝ → X₁ n →L[ℝ] X₁ n} {ψ₂ : ∀ n, ℝ → X₂ n →L[ℝ] X₂ n} {η₁ : ∀ n, X₁ n →L[ℝ] X₁ n} {η₂ : ∀ n, X₂ n →L[ℝ] X₂ n}
    {e₁ : ∀ n, X₁ n →L[ℝ] (E₁ × K)} {e₂ : ∀ n, X₂ n →L[ℝ] (E₂ × K)} {e₁' : ∀ n, Y₁ n →L[ℝ] F₁} {e₂' : ∀ n, Y₂ n →L[ℝ] F₂} {r₁ : ∀ n, (E₁ × K) →L[ℝ] X₁ n} {r₂ : ∀ n, (E₂ × K) →L[ℝ] X₂ n}
    (h₁ : NeckEnds T₁ D₁ ψ₁ η₁ e₁ e₁' r₁) (h₂ : NeckEnds T₂ D₂ ψ₂ η₂ e₂ e₂' r₂) (z₁ : ∀ n x, (e₁ n x).2 = 0) (z₂ : ∀ n x, (e₂ n x).2 = 0)
    {D : ∀ n, ((X₁ n × X₂ n) × W n) →L[ℝ] (Y₁ n × Y₂ n)} {ψ : ∀ n, ℝ → (X₁ n × X₂ n) →L[ℝ] (X₁ n × X₂ n)} {η : ∀ n, (X₁ n × X₂ n) →L[ℝ] (X₁ n × X₂ n)} (hD : ∀ n x, D n (x, 0) = (D₁ n (x.1, 0), D₂ n (x.2, 0)))
    (hψ : ∀ n R x, ψ n R x = (ψ₁ n R x.1, ψ₂ n R x.2)) (hη : ∀ n x, η n x = (η₁ n x.1, η₂ n x.2)) :
    NeckEnds (matchL T₁ T₂) D ψ η (matchExt e₁ e₂) (fun n => (e₁' n).prodMap (e₂' n)) (matchRes r₁ r₂) := by
  have f₁ : ∀ n x, ((e₁ n x).1, (0 : K)) = e₁ n x := fun n x => Prod.ext rfl (z₁ n x).symm
  have f₂ : ∀ n x, ((e₂ n x).1, (0 : K)) = e₂ n x := fun n x => Prod.ext rfl (z₂ n x).symm
  have g : ∀ n m x, matchRes r₁ r₂ n (matchExt e₁ e₂ m x) = (r₁ n (e₁ m x.1), r₂ n (e₂ m x.2)) := fun n m x => Prod.ext (congrArg (r₁ n) (f₁ m x.1)) (congrArg (r₂ n) (f₂ m x.2))
  refine ⟨fun n => ?_, fun n R hR x => ?_, fun n m hnm R hR x => ?_⟩
  · obtain ⟨M₁, k₁⟩ := h₁.ext n
    obtain ⟨M₂, k₂⟩ := h₂.ext n
    refine ⟨M₁.prodMap M₂, fun x => ?_⟩
    rw [hD, hη]
    exact Prod.ext ((congrArg T₁ (f₁ n x.1)).trans (k₁ x.1)) ((congrArg T₂ (f₂ n x.2)).trans (k₂ x.2))
  · rw [g, hψ, hψ, h₁.res_self n R hR, h₂.res_self n R hR]
  · rw [g, hψ, h₁.res_ne n m hnm R hR, h₂.res_ne n m hnm R hR]; rfl

variable {T₁ : FredholmOp (E₁ × K) F₁} {T₂ : FredholmOp (E₂ × K) F₂}
variable {G H G₀ H₀ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
variable {A : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {S : FredholmOp G H} {S₀ : FredholmOp G₀ H₀}

/-- **The glued orientation on a surface, the upper floor first**: `κ` is an orientation of the space `K` of all constants at the interface, `o_u` one of the upper floor `T₂`, `o_v` one of the lower floor `T₁`. -/
def stackSurfOr (h : Near A Γ (matchOp T₁ T₂) (prodOp S S₀)) (h₀ : IsIso S₀) (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) : Or S := totGlueOr h h₀ (stackMatchOr κ o_u o_v)

/-- **The characterization by `o_u ⊕ o_v`**: the differences `b_u - b_v` at the interface, with the orientation `κ`, then the glued operator, then `D_{anti}` with `1 ⊗ 1*`. -/
theorem stackSurfOr_spec (h : Near A Γ (matchOp T₁ T₂) (prodOp S S₀)) (h₀ : IsIso S₀) (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (t : ℝ) :
    sumRay κ (sumRay (stackSurfOr h h₀ κ o_u o_v) (unitOr h₀)) = glue ((near_stackDiff T₁ T₂ t).trans ((near_id (zK K)).sum h)) (sumRay o_u o_v) := by
  rw [stackSurfOr, sumRay_totGlueOr, sumRay_glue_stackMatchOr]

theorem stackSurfOr_sgn_upper (h : Near A Γ (matchOp T₁ T₂) (prodOp S S₀)) (h₀ : IsIso S₀) (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (m : ℕ) : stackSurfOr h h₀ κ (sgn m o_u) o_v = sgn m (stackSurfOr h h₀ κ o_u o_v) := by
  rw [stackSurfOr, stackMatchOr_sgn_upper, totGlueOr_sgn]; rfl
theorem stackSurfOr_sgn_lower (h : Near A Γ (matchOp T₁ T₂) (prodOp S S₀)) (h₀ : IsIso S₀) (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (m : ℕ) : stackSurfOr h h₀ κ o_u (sgn m o_v) = sgn m (stackSurfOr h h₀ κ o_u o_v) := by
  rw [stackSurfOr, stackMatchOr_sgn_lower, totGlueOr_sgn]; rfl
theorem stackSurfOr_sgn_const (h : Near A Γ (matchOp T₁ T₂) (prodOp S S₀)) (h₀ : IsIso S₀) (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (m : ℕ) : stackSurfOr h h₀ (sgn m κ) o_u o_v = sgn m (stackSurfOr h h₀ κ o_u o_v) := by
  rw [stackSurfOr, stackMatchOr_sgn_const, totGlueOr_sgn]; rfl

end Floors

section Stack

variable {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)]
variable {E₁ E₂ F₁ F₂ K : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n} (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
variable {e : ∀ n, X n →L[ℝ] ((E₁ × E₂) × K)} {e' : ∀ n, Y n →L[ℝ] (F₁ × F₂)} {r : ∀ n, ((E₁ × E₂) × K) →L[ℝ] X n}

include hD in
/-- **The transport of orientations at an interface with finitely many punctures.** `T₁` is the operator of the lower, `T₂` the one of the upper floor, `K` the space of all constants at the interface; the constants at the other ends are contained in `E₁`, `E₂`. When all necks become long, the transport of the orientation of the
matched operator through the stabilized operators is `stackSurfOr κ o_u o_v ⊕ (1 ⊗ 1*)`. -/
theorem stack_surf_transport (T₁ : FredholmOp (E₁ × K) F₁) (T₂ : FredholmOp (E₂ × K) F₂) (hE : NeckEnds (matchL T₁.1 T₂.1) D ψ η e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A₁ B₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁] (𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) A₁ B₁) (h𝒮 : 𝒮.Good (matchOp T₁ T₂))
    {G H G₀ H₀ : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)] [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)] [∀ i, CompleteSpace (G₀ i)]
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, NormedSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)] {A : ∀ i, ((E₁ × E₂) × K) ≃L[ℝ] (G i × G₀ i)} {Γ : ∀ i, (F₁ × F₂) ≃L[ℝ] (H i × H₀ i)} {S : ∀ i, FredholmOp (G i) (H i)} {S₀ : ∀ i, FredholmOp (G₀ i) (H₀ i)} (h₀ : ∀ i, IsIso (S₀ i))
    (hA : ∀ i v, (prodOp (S i) (S₀ i)).1 (A i v) = Γ i ((surfOp (matchOp T₁ T₂) (fun n => (hD n).isCompact) e' r (R i)).1 v)) :
    ∀ᶠ i in l, ∃ h' : 𝒮.Good (surfOp (matchOp T₁ T₂) (fun n => (hD n).isCompact) e' r (R i)), ∀ (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁),
      conjOr (A i) (Γ i) (hA i) (Stab.move h𝒮 h' (stackMatchOr κ o_u o_v)) =
        sumRay (stackSurfOr (near_of_cpt (cpt_surfOp (matchOp T₁ T₂) (fun n => (hD n).isCompact) e' r (R i)) (hA i)) (h₀ i) κ o_u o_v) (unitOr (h₀ i)) := by
  filter_upwards [surf_glue_transport hD (matchOp T₁ T₂) hE hR 𝒮 h𝒮 h₀ hA] with i ⟨h', e₁⟩
  exact ⟨h', fun κ o_u o_v => e₁ _⟩

end Stack

end SFT.Orientation
