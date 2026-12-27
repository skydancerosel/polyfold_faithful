import SFT.Orientation.MatchClose

/-!
# The value of the gluing map of two floors, for an operator known up to a compact operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6.

The operator `S` of the glued surface in `IsGluing` is written in the chart which is centred at the glued building. The path from the building with two floors ends at the operator `S₀` of the same map in the chart at the building with two floors. If the map is not holomorphic, the two operators agree under
the isomorphisms `(𝔞, 𝔤)` of the sections and of the forms only up to a compact operator. No smallness of this operator is used.

* `PathNear.toCpt`, `PathNear.map_toCpt`: a gluing map to `S` is one to `S'`, if `S - S'` is compact, and the maps of orientations differ by the transport.
* `IsGluing.toCpt`: the relations `IsGluing` do not depend on this change.
* **`IsGluing.map_stack_near`**: `IsGluing.map_stack` with the operator `S₀`: the equation at the end of the path, the forms, the conditions and the reading of the orientation concern `S₀`, and the value of `Q` is the orientation of `S` which `(𝔞, 𝔤)` gives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm Function
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

section Change

variable {E F G H G₀ H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {T : FredholmOp E F} {S S' : FredholmOp G H}

/-- The same path, for an operator at the end which differs by a compact operator. -/
def PathNear.toCpt (Q : PathNear A Γ T S) (k : Cpt S S') : PathNear A Γ T S' := ⟨Q.path, Q.start, Cpt.trans Q.stop k⟩

theorem PathNear.map_toCpt (Q : PathNear A Γ T S) (k : Cpt S S') (r : Or T) : (Q.toCpt k).map r = tr k (Q.map r) := (tr_trans Q.stop k (Cpt.trans Q.stop k) _).symm

end Change

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}

variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T (prodOp Df Φ)} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)}

/-- **The relations of the gluing maps** use only the path of `Q`. -/
theorem IsGluing.toCpt (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) {S' : FredholmOp G H} (k : Cpt (prodOp S Φ) (prodOp S' Φ)) : IsGluing s₂ s₁ d s sF c' M (Q.toCpt k) Θ a g δ δN lev v where
  var_slice := h.var_slice
  var_shift := h.var_shift
  var_upper := h.var_upper
  con := h.con
  onto := h.onto
  lev_slice := h.lev_slice
  lev_shift := h.lev_shift
  lev_upper := h.lev_upper
  lev_param := h.lev_param
  agree := h.agree
  target := h.target
  path := h.path

variable {𝒢 N₀ C W : Type*} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [CompleteSpace 𝒢] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [CompleteSpace N₂] [CompleteSpace N₁]
  {G₁ H₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]

set_option maxHeartbeats 1600000 in
/-- **The value of `Q` on orientations, from the operator `S₀` of the glued map in other coordinates.** `(𝔞, 𝔤)` takes `S₀` to `S` up to a compact operator. As in `IsGluing.map_stack` the hypotheses concern `M`, the operators and the stabilizations; those at the end of the path concern `S₀` and a stabilization `𝒮₀` of `S₀`. -/
theorem IsGluing.map_stack_near (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) (h₀ : IsIso Φ) (𝔰 : SliceSplit s₂ s₁ s 𝒢 N₀)
    {T' : FredholmOp E F} (hT : ∀ y, IsCommon s₂ s₁ 0 0 y → (matchOp T₁ T₂).1 (twoSec s₂ s₁ 0 0 y) = valE sF (T'.1 (s.symm (0, y))))
    {P : C(I, FredholmOp E F)} (hM : ∀ t, IsCompactOperator fun x : E => (P t).1 x - (M.path t).1 x)
    {𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) C (W × ((ℝ × ℝ) × (N₂ × N₁)))} (h𝒮 : 𝒮.Good (matchOp T₁ T₂)) (hB : ∀ m, (𝒮.π m).2 = (𝔰.e' m).2) (hP : ∀ k, GoodAlong T' P ((𝒮.cutK 𝔰.e' (valE sF)).extK 𝔰.e) k)
    -- the operator of the glued map
    {S₀ : FredholmOp G₁ H₁} {𝔞 : G₁ ≃L[ℝ] G} {𝔤 : H₁ ≃L[ℝ] H} (hN : Near 𝔞 𝔤 S₀ S)
    -- at the end of the path the operators agree on the glued sections `𝔞 z`
    (hs : ∀ y, IsCommon s₂ s₁ 0 0 y → ∀ z, 𝔞 z = gluedSec d s c' A Θ a y → 𝔤 (S₀.1 z) = g (Γ ((P 1).1 (s.symm (0, y)))).1 ∧ Φ.1 (A (s.symm (0, y))).2 = (Γ ((P 1).1 (s.symm (0, y)))).2)
    -- the glued forms, points, levels and constraints
    {𝒮₀ : Stab G₁ H₁ C (W × ((ℝ × ℝ) × (N₂ × N₁)))} (hc : ∀ x, g (Γ ((valE sF).symm (𝒮.c x))).1 = 𝔤 (𝒮₀.c x) ∧ (Γ ((valE sF).symm (𝒮.c x))).2 = 0)
    (hπK : ∀ y, IsCommon s₂ s₁ 0 0 y → ∀ z, 𝔞 z = gluedSec d s c' A Θ a y → (𝒮₀.π z).1 = (𝒮.π (twoSec s₂ s₁ 0 0 y)).1)
    (hπL : ∀ x : X, (c'.incl (Θ.symm x)).1 = 0 → ∀ z, 𝔞 z = (c'.incl (Θ.symm x)).2 → (𝒮₀.π z).2.1 = ((d.toE x).1 + lev x, (d.toE x).1)) (hπN : ∀ z, δN (𝒮₀.π z).2.2 = e' (0, 𝔞 z))
    -- the readings of the orientations
    {κK : Or (zK K)} {q₂ : Or T₂} {q₁ : Or T₁} {r₀ : Or S₀} {m : ℕ} (hr : ∀ h' : 𝒮₀.Good S₀, Stab.read h' (sgn m r₀) = Stab.read h𝒮 (stackMatchOr κK q₂ q₁)) :
    Q.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay (glue hN r₀) (unitOr h₀)) := by
  let S₁ : FredholmOp G H := conjOp 𝔞 𝔤 S₀
  have k : Cpt S₁ S := hN
  have k₁ : Cpt (prodOp S Φ) (prodOp S₁ Φ) := Cpt.sum k.symm (Cpt.refl Φ)
  have e : ∀ v, S₀.1 (𝔞.symm v) = 𝔤.symm (S₁.1 v) := fun v => (𝔤.symm_apply_apply _).symm
  have key := (h.toCpt k₁).map_stack h₀ 𝔰 hT hM h𝒮 hB hP (𝒮' := 𝒮₀.pull 𝔞.symm 𝔤.symm) (r := conjOr 𝔞 𝔤 (conjOp_spec 𝔞 𝔤 S₀) r₀) (m := m) (κK := κK) (q₂ := q₂) (q₁ := q₁)
    (fun y hy => hs y hy _ (𝔞.apply_symm_apply _)) hc (fun y hy => hπK y hy _ (𝔞.apply_symm_apply _)) (fun x hx => hπL x hx _ (𝔞.apply_symm_apply _))
    (fun z => (hπN (𝔞.symm z)).trans (by rw [𝔞.apply_symm_apply])) fun h' => by
      have h1 : 𝒮₀.Good S₀ := (Stab.pull_good_iff e).1 h'
      have h2 := Stab.read_pull e h' h1 (sgn m (conjOr 𝔞 𝔤 (conjOp_spec 𝔞 𝔤 S₀) r₀))
      rw [← h2, ← hr h1]
      congr 1
      rw [conjOr_sgn]
      refine congrArg (sgn m) ?_
      exact (conjOr_conjOr_congr (conjOp_spec 𝔞 𝔤 S₀) e (fun _ => rfl) (A'' := ContinuousLinearEquiv.refl ℝ G₁) (Γ'' := ContinuousLinearEquiv.refl ℝ H₁) (fun v => 𝔞.symm_apply_apply v) (fun v => 𝔤.symm_apply_apply v) r₀).trans (conjOr_refl _ _)
  rw [PathNear.map_toCpt] at key
  have h3 := congrArg (tr k₁.symm) key
  rw [tr_trans _ _ (Cpt.refl _), tr_self, tr_sgn, tr_sum k (Cpt.refl Φ), tr_self] at h3
  exact h3

end SFT.Orientation
