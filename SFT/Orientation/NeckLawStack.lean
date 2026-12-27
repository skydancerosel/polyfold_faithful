import SFT.Orientation.NeckLawSurf
import SFT.Orientation.StackExt
import SFT.Orientation.MapUnion

/-!
# The orientation of a surface glued from two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §2 and §3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

`X` is the disjoint union of the upper floor (operator `A₂`) and of the lower floor (operator `A₁`), and `X'` is obtained by gluing at `n ≥ 0` pairs of punctures `(z_i⁻, z_i⁺)`, `z_i⁻` in the upper and `z_i⁺` in the lower floor. `T₂`, `T₁` are the operators with the constants at the pairs as last variable.

* `NeckSurf.even_csts`: the space of the constants at the pairs has even dimension.
* **`NeckSurf.glue_stack`**: the gluing takes the orientation of the matched operator, the upper floor first, to `(-1)^K` times the orientation on `X'`. Here `K` is the exponent of the Koszul sign which takes the ends of the upper floor followed by those of the lower one into the order `z_1⁻ z_1⁺ … z_n⁻ z_n⁺`, followed by the free ends. The floors need not be connected, and the ends have any parities.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {n : ℕ} {δ : Fin n → ℝ}
variable {x : Bool → Fin n → W.Γ} {R : Fin n → ℝ} {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ]
  (h : IsCxMatched B) (h' : IsCxMatched B') (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (hA' : B'.IsZeroOrder A') (hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}

/-- The space of the constants at the pairs has even dimension. -/
theorem even_csts {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀] {J₀ : Fin n → ComplexStr V₀} {S₀ : Fin n → SmLoop V₀} [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (J₀ i)) (sumSmLoop (S₀ i)).1)] (h0 : ∀ i, (0 : ℝ) ∉ specSet (Fredholm.asymOp (J₀ i) (S₀ i).1)) :
    Even (finrank ℝ (Csts (fun i => sumCS (J₀ i)) fun i => sumSmLoop (S₀ i))) := by
  exact even_finrank_pi (P := fun i => kerLoops (sumCS (J₀ i)) (sumSmLoop (S₀ i)).1) (fun i => cstJ (h0 i)) fun i => cstJ_sq (h0 i)

section Split

variable {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀] {J₀ : Fin n → ComplexStr V₀} {S₀ : Fin n → SmLoop V₀} {Θ : ∀ _ : W.Γ, B.Frame (SumV V₀) A} {hx : ∀ x, (Θ x).x = x.1} {hU : ∀ x, (Θ x).x ∈ (Θ x).U}
  (N : NeckSurf a (fun b i => Θ (x b i)) (fun i => sumCS (J₀ i)) R) (𝒞 : Cuts (⟨fun _ => SumV V₀, Θ, hx, hU⟩ : B.PunctureFrames A) hB hℓ m) (v : EndOrs (⟨fun _ => SumV V₀, Θ, hx, hU⟩ : B.PunctureFrames A) m ℓ)
  (a₀ : ∀ i, CapGap (J₀ i) (S₀ i) (δ i)) (b₀ : ∀ i, CapGap (J₀ i) (S₀ i).neg (δ i)) (z₀ : ∀ i, CapGap (J₀ i) (Mdl.zeroLoop V₀) (δ i)) (hg : ∀ i, ∀ μ ∈ specSet (Fredholm.asymOp (J₀ i) (S₀ i).1), δ i < |μ|)
  (ca : ∀ i, CapGap (sumCS (J₀ i)) (sumSmLoop (S₀ i)) (δ i)) (cn : ∀ i, CapGap (sumCS (J₀ i)) (sumSmLoop (S₀ i).neg) (δ i)) (cb : ∀ i, CapGap (sumCS (J₀ i)) (sumSmLoop (S₀ i)).neg (δ i))
  (eδ : ∀ b i, W.w m (Θ (x b i)).x = δ i) (hS : ∀ b i, (Θ (x b i)).loop = lp (fun i => sumSmLoop (S₀ i)) b i)
  [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (J₀ i)) (sumSmLoop (S₀ i)).1)] [∀ i, CompleteSpace (kerLoops (sumCS (J₀ i)) (sumSmLoop (S₀ i)).1)] (h0 : ∀ i, (0 : ℝ) ∉ specSet (Fredholm.asymOp (J₀ i) (S₀ i).1))

variable {X₁ X₂ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
  {A₁ : FredholmOp X₁ Y₁} {A₂ : FredholmOp X₂ Y₂} {T₁ : FredholmOp (X₁ × Csts (fun i => sumCS (J₀ i)) fun i => sumSmLoop (S₀ i)) Y₁} {T₂ : FredholmOp (X₂ × Csts (fun i => sumCS (J₀ i)) fun i => sumSmLoop (S₀ i)) Y₂} {α : (X₂ × X₁) ≃L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {γ : (Y₂ × Y₁) ≃L[ℝ] (B.sp ℓ hℓ) m}

set_option maxHeartbeats 1000000 in
/-- **The orientation of a surface glued from two floors.** `w` is the order of all ends, those of the upper floor first (the last end stands first in the lists), `l` the order of the free ends. The sign is the Koszul sign of the passage from `w` to the pairs `z_i⁻ z_i⁺` followed by the free ends. -/
theorem glue_stack (zS : ∀ i, CapGap (sumCS (J₀ i)) (Mdl.zeroLoop (SumV V₀)) (δ i)) (hinj : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i') (hR : ∀ i, 7 ≤ R i) (hk : 2 ≤ ℓ + m)
    (gap : ∀ i, ∀ ν ∈ specSet (Fredholm.asymOp (sumCS (J₀ i)) (sumSmLoop (S₀ i)).1), |ν| ≤ δ i → ν = 0) (o : ∀ i, Or (capF (a₀ i) (ℓ + m))) (ht : ∀ i, N.endO v ca cb eδ hS true i = sumOr hk (a₀ i) (ca i) (o i))
    (hf : ∀ i, N.endO v ca cb eδ hS false i = loopOr (cn i) (cb i) rfl (sumSmLoop_neg (S₀ i)) (sumOr hk (b₀ i) (cn i) (negOr hk (a₀ i) (b₀ i) (z₀ i) (hg i) (o i))))
    {β : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {bv : X.S → Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) →ₗ[ℝ] F} (hb : N.CstFields hB hℓ (fun i => sumSmLoop (S₀ i)) β bv)
    {T : (Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) (ℓ + m + 1) fun i => (ca i).pos.le}
    (hT : N.GlueS (fun i => (ca i).pos.le) hB hB' hℓ eδ hM (fun i => avgL (J := sumCS (J₀ i)) (Mdl.bas (SumV V₀)) (ℓ + m + 1) (ca i).pos.le (sumSmLoop (S₀ i)).2.2) β T)
    {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF (fun _ => SumV V₀) (ℓ + m) fun i => (ca i).pos.le} (hT' : N.GlueF (fun i => (ca i).pos.le) hℓ eδ hM T')
    {O : Set X.S} (hO : IsOpen O) (hO1 : ∀ b i, Disjoint (cap (Θ (x b i)) (R i - 6)) O) (hO2 : ∀ y ∈ O, ∀ k, bv y k = 0) (e : FreeEnds (a.shr hO)) (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ (a.shr hO).τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ (a.shr hO).τ.target)
    (hx1 : ∀ i b j, e.f i ≠ x b j) (hx2 : ∀ y, (∃ i, e.f i = y) ∨ ∃ b j, x b j = y) (c : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) →L[ℝ] (B.sp ℓ hℓ) m)
    (n : Near T T' (colsOp c (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') (piF fun i => antiOp (Mdl.bas (SumV V₀)) (ℓ + m) (ca i).pos.le (sumSmLoop (S₀ i)).2.2 (ca i).pos (gap i) (sumSmLoop (S₀ i)).2.1)))
    {w : List W.Γ} {l : List W'.Γ} (hl' : ∀ i, i ∈ l) (hp : w.Perm (l.map e.f ++ pairList x)) (s : Near α γ (prodOp A₂ A₁) (crF m hB hℓ hA hE)) {r₂ : Or A₂} {r₁ : Or A₁} (hr : IsSurfOr 𝒞 h hA hE v w (glue s (sumRay r₂ r₁)))
    (𝒞' : Cuts (e.frames (⟨fun _ => SumV V₀, Θ, hx, hU⟩ : B.PunctureFrames A)) hB' hℓ m) {r' : Or (crF m hB' hℓ hA' hE')} (hr' : IsSurfOr 𝒞' h' hA' hE' (e.ends hℓ v) l r') (i₁ : IsExt A₁ T₁) (i₂ : IsExt A₂ T₂)
    (q : Near ((stackExtE _ α).trans T) (((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ).trans T') (matchOp T₁ T₂) (prodOp (crF m hB' hℓ hA' hE') (piF fun i => antiOp (Mdl.bas (SumV V₀)) (ℓ + m) (ca i).pos.le (sumSmLoop (S₀ i)).2.2 (ca i).pos (gap i) (sumSmLoop (S₀ i)).2.1))) :
    glue q (stackMatchOr (piK fun i => cstOr (h0 i)) (extOr i₂ r₂ (piK fun i => cstOr (h0 i))) (extOr i₁ r₁ (piK fun i => cstOr (h0 i)))) =
      sgZ (Weyl.koszulExp (endPr (⟨fun _ => SumV V₀, Θ, hx, hU⟩ : B.PunctureFrames A) m ℓ) w (l.map e.f ++ pairList x)) (sumRay r' (unitOr (isIso_piF fun i => isIso_antiOp (b := Mdl.bas (SumV V₀)) (k := ℓ + m) (hδ := (ca i).pos.le) (sumSmLoop (S₀ i)).2.2 (ca i).pos (gap i) (sumSmLoop (S₀ i)).2.1))) := by
  have g := N.isSurfOr_glue_sum h h' hA hE hA' hE' 𝒞 v a₀ b₀ z₀ hg ca cn cb eδ hS h0 zS hinj hR hk gap o ht hf hb hT hT' hO hO1 hO2 e h1 h2 hx1 hx2 c n hl' (hr.perm hp) 𝒞'
  exact stackMatchOr_ext_sgZ (even_csts (J₀ := J₀) (S₀ := S₀) h0) i₁ i₂ s n _ q _ r₂ r₁ _ (hr'.unique g)

end Split

end NeckSurf

end SFT.Orientation
