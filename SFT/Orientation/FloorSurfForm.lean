import SFT.Orientation.FloorSurfOr
import SFT.Orientation.FloorForm

/-!
# The orientation of a floor, with the constants at an interface next to the sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8.

`floorSurfOr` has the constants of all punctures next to the variations. For the gluing of two floors the punctures are divided into the free ends and the ends at the interface: the constants of the free ends stand with the variations, the constants at the interface with the sections.

* `endSplit p`: the constants of the punctures with `p` (the interface) and of the others; it is complex linear for `constRot`.
* `floorExt`: the operator on the sections and the constants at the interface.
* **`floorSecOr_split`**, **`floorSurfOr_split`**: the orientation of a floor is `levelOr` of `constrOr` of the orientation `extOr` of this operator, with the complex orientations of the variations and of both spaces of constants, without a sign. These are the orientations of the two floors in `orient_joined`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle Orientation

/-! ## 1. The constants at the interface -/

section Ends

variable {Γ : Type} [Fintype Γ] (p : Γ → Prop) [DecidablePred p]

/-- **The constants of the free ends and those at the interface**; `p` says that a puncture is at the interface. -/
def endSplit : (Γ → ℝ × ℝ) ≃L[ℝ] (({x // ¬p x} → ℝ × ℝ) × ({x // p x} → ℝ × ℝ)) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun c => (fun x => c x, fun x => c x)
    invFun := fun c x => if h : p x then c.2 ⟨x, h⟩ else c.1 ⟨x, h⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun c => funext fun x => by by_cases h : p x <;> simp [h]
    right_inv := fun c => Prod.ext (funext fun x => dif_neg x.2) (funext fun x => dif_pos x.2) }

theorem endSplit_fst (c : Γ → ℝ × ℝ) (x : {x // ¬p x}) : (endSplit p c).1 x = c x := rfl

theorem endSplit_snd (c : Γ → ℝ × ℝ) (x : {x // p x}) : (endSplit p c).2 x = c x := rfl

end Ends

theorem comp_symm_apply_self {V V' N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup N] [NormedSpace ℝ N] (A : V →L[ℝ] N) (b : V ≃L[ℝ] V') (w : V) : (A ∘L (b.symm : V' →L[ℝ] V)) (b w) = A w := congrArg A (b.symm_apply_apply w)

/-- The operator `(y, k) ↦ D y + A k` on the sections and finitely many constants. -/
def rowOp {K Y F : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (A : K →L[ℝ] F) (D : FredholmOp Y F) : FredholmOp (Y × K) F :=
  conjOp (ContinuousLinearEquiv.prodComm ℝ K Y) (ContinuousLinearEquiv.refl ℝ F) (colsOp A D)

theorem rowOp_apply {K Y F : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (A : K →L[ℝ] F) (D : FredholmOp Y F) (y : Y) (k : K) :
    (rowOp A D).1 (y, k) = D.1 y + A k := (conjOp_spec (ContinuousLinearEquiv.prodComm ℝ K Y) (ContinuousLinearEquiv.refl ℝ F) (colsOp A D) (k, y)).trans (add_comm _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-- `∂_a ↦ R` on the constants of some of the punctures. -/
def partRot (q : W.Γ → Prop) : ({x // q x} → ℝ × ℝ) →L[ℝ] ({x // q x} → ℝ × ℝ) := ContinuousLinearMap.pi fun x =>
  ((-(D₀ x.1).A • ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((D₀ x.1).A⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {x // q x} => ℝ × ℝ) x

theorem partRot_apply (q : W.Γ → Prop) (c : {x // q x} → ℝ × ℝ) (x : {x // q x}) : partRot D₀ q c x = (-(D₀ x.1).A * (c x).2, (D₀ x.1).A⁻¹ * (c x).1) := rfl

include ho in
theorem partRot_sq (q : W.Γ → Prop) (c : {x // q x} → ℝ × ℝ) : partRot D₀ q (partRot D₀ q c) = -c := funext fun x => by
  have hA := slope_ne_zero_of_orbit ho D₀ x.1
  rw [partRot_apply, partRot_apply]
  refine Prod.ext ?_ ?_
  · change -(D₀ x.1).A * ((D₀ x.1).A⁻¹ * (c x).1) = -(c x).1
    field_simp
  · change (D₀ x.1).A⁻¹ * (-(D₀ x.1).A * (c x).2) = -(c x).2
    field_simp

/-! ## 2. The operator with the constants at the interface -/

variable (p : W.Γ → Prop) [DecidablePred p]

/-- The columns of the constants, the free ends first. -/
def endCol : (({x // ¬p x} → ℝ × ℝ) × ({x // p x} → ℝ × ℝ)) →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m := constCol 𝒜 h ho D₀ hℓ m ∘L ((endSplit p).symm : _ →L[ℝ] (W.Γ → ℝ × ℝ))

/-- **The operator on the sections and the constants at the interface.** -/
def floorExt : FredholmOp (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({x // p x} → ℝ × ℝ)) ((mapBundle 𝒜 h).sp ℓ hℓ m) :=
  rowOp (endCol 𝒜 h ho D₀ hℓ m p ∘L .inr ℝ _ _) (floorSec 𝒜 h ho hℓ m)

theorem floorExt_apply (y : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (k : {x // p x} → ℝ × ℝ) : (floorExt 𝒜 h ho D₀ hℓ m p).1 (y, k) = (floorSec 𝒜 h ho hℓ m).1 y + endCol 𝒜 h ho D₀ hℓ m p (0, k) := rowOp_apply _ _ y k

theorem isExt_floorExt : IsExt (floorSec 𝒜 h ho hℓ m) (floorExt 𝒜 h ho D₀ hℓ m p) := fun y => by
  rw [floorExt_apply]
  exact (congrArg _ (map_zero _)).trans (add_zero _)

/-! ## 3. The orientation -/

variable {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (τ : Or (Orientation.zK (I → ℝ)))

variable (V) in
/-- `(v, (c, y)) ↦ ((v, c_free), (y, c_interface))`. -/
abbrev endSort : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) ≃L[ℝ] ((V × ({x // ¬p x} → ℝ × ℝ)) × (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({x // p x} → ℝ × ℝ))) := sortConst V _ (endSplit p)

/-- The constraints in the new variables. -/
def endCon : ((V × ({x // ¬p x} → ℝ × ℝ)) × (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({x // p x} → ℝ × ℝ))) →L[ℝ] (∀ p, N p) := 𝒦.conV 𝒜 h D₀ hℓ m V ∘L ((endSort 𝒜 h hℓ m p V).symm : _ →L[ℝ] _)

theorem endCon_sort (w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : endCon 𝒜 h D₀ hℓ m p 𝒦 (endSort 𝒜 h hℓ m p V w) = 𝒦.conV 𝒜 h D₀ hℓ m V w := comp_symm_apply_self _ _ w

/-- The columns of the variations and of the constants of the free ends. -/
def endVar : (V × ({x // ¬p x} → ℝ × ℝ)) →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m := (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW).coprod (endCol 𝒜 h ho D₀ hℓ m p ∘L .inl ℝ _ _)

/-- **The orientation of a floor in the form for the gluing**: the space `{e = 0, ℓ = 0}` is the same, `ρ` reads the shifts of the floors in `W'`, for one floor in `ℝ`. -/
theorem floorSecOr_split {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] (ρ : (I → ℝ) ≃L[ℝ] W') (o : Or (floorSec 𝒜 h ho hℓ m)) :
    ∃ (d : ShiftSplit ((c.regroup (endSort 𝒜 h hℓ m p V) (endCon_sort 𝒜 h D₀ hℓ m p 𝒦)).op (endVar 𝒜 h ho D₀ hℓ m p 𝒱 hW) (floorExt 𝒜 h ho D₀ hℓ m p)) W' (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)))
      (k : ∀ y, d.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op.1 y)), (∀ x, d.toE x = (ρ ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).toE x).1, ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).toE x).2)) ∧
      conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ o) = levelOr d (conjOr ρ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ρ) τ)
        (constrOr (c.regroup (endSort 𝒜 h hℓ m p V) (endCon_sort 𝒜 h D₀ hℓ m p 𝒦)) (endVar 𝒜 h ho D₀ hℓ m p 𝒱 hW) (sumK (vcx 𝒱.rot_rot) (vcx (partRot_sq ho D₀ fun x => ¬p x))) (𝒦.conOr ht) (extOr (isExt_floorExt 𝒜 h ho D₀ hℓ m p) o (vcx (partRot_sq ho D₀ p)))) := by
  have hK : Even (finrank ℝ ({x // p x} → ℝ × ℝ)) := by
    rw [finrank_pi_fintype, Finset.sum_const, finrank_prod, finrank_self]
    exact Even.mul_left (by decide) _
  have hκ : conjOr (endSplit p) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (endSplit p)) (vcx (constRot_sq ho D₀)) = sumK (vcx (partRot_sq ho D₀ fun x => ¬p x)) (vcx (partRot_sq ho D₀ p)) := by
    rw [sumK_vcx]; exact conjOr_vcx _ _ _ (fun _ => rfl) _
  exact levelOr_split (endSplit p) (constCol 𝒜 h ho D₀ hℓ m) c (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c) ρ hK (floorMapOp_eq 𝒜 h ho D₀ hℓ m) (floorExt_apply 𝒜 h ho D₀ hℓ m p) (isExt_floorExt 𝒜 h ho D₀ hℓ m p) rfl (endCon_sort 𝒜 h D₀ hℓ m p 𝒦) rfl τ (vcx 𝒱.rot_rot) hκ (𝒦.conOr ht) o rfl

variable [DecidableEq W.Γ] {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **`floorSurfOr` in the form for the gluing**, for a floor with one common shift. -/
theorem floorSurfOr_split [Unique I] :
    ∃ (s : ShiftSplit ((c.regroup (endSort 𝒜 h hℓ m p V) (endCon_sort 𝒜 h D₀ hℓ m p 𝒦)).op (endVar 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p 𝒱 hW) (floorExt 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p)) ℝ (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)))
      (k : ∀ y, s.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).op.1 y)), (∀ x, s.toE x = (((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).toE x).1 default, ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).toE x).2)) ∧
      conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl') = levelOr s (conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ)
        (constrOr (c.regroup (endSort 𝒜 h hℓ m p V) (endCon_sort 𝒜 h D₀ hℓ m p 𝒦)) (endVar 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p 𝒱 hW) (sumK (vcx 𝒱.rot_rot) (vcx (partRot_sq 𝒪.hasOrbitEnds D₀ fun x => ¬p x))) (𝒦.conOr ht)
          (extOr (isExt_floorExt 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p) (mapOr 𝒜 h hℓ hU hl hl') (vcx (partRot_sq 𝒪.hasOrbitEnds D₀ p)))) :=
  floorSecOr_split 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p 𝒱 𝒦 hW ht c τ (ContinuousLinearEquiv.funUnique I ℝ ℝ) (mapOr 𝒜 h hℓ hU hl hl')

end SFT
