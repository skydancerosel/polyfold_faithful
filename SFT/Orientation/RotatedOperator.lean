import SFT.Orientation.FormFamily
import SFT.Orientation.TwistStructure
import SFT.Orientation.StructureFamily

/-!
# The rotated operator is continuous in the operator norm

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13, §17.2 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §1.1 and §2.2.

Let `e_t` be a family of diffeomorphisms of the surface which rotate the ends, `R_t s = c_t · (s ∘ e_t)` on sections and `R'_t η = c_t · (η ∘ e_t)(D_t ·)` on forms.
These isomorphisms are only strongly continuous in `t`.
For the Cauchy–Riemann operators `T_t` of the structures `κ_t`, with `e_t` holomorphic from `j_t` to `κ_t`, the operators `P_t = R'_t T_t R_t⁻¹` are nevertheless continuous in the operator norm: the difference of `P_t` and of the operator `S_t` for `j_t`, without substitution, is of order zero,

`(P_t - S_t) r (v) = -½ (P dc_t(χ⁻¹v) + K dc_t(j_t χ⁻¹v)) c_t⁻¹ r - A(y) r (v) + c_t A(e_t y) (c_t⁻¹ r) (D_t v)`,

and its coefficients are families in the sense of `DiffForm`.

* **`DiffForm.continuous_op`**: operators of order zero are continuous in the norm.
* `rotTerm`, `diffForm_rotTerm`: the coefficients of the difference. **`rotated_sub`**: the identity.
* **`continuous_rotated`**: `t ↦ R'_t T_t R_t⁻¹` is continuous in the norm.
* `shiftDiff`: the linear maps `D_t`. **`exists_rotated`**: the statement for the rotations at the punctures, on the bundle of a map asymptotic to cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open NodedSurface EndSystem EndSystem.EndBundle
open SFT.Fredholm (Ambient)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ}
  {B : W.EndBundle F} {hB : B.IsMatched} {ℓ m : ℕ} {hℓ : 2 ≤ ℓ}

/-! ## 1. Operators of order zero -/

/-- **Operators of order zero from the sections of order `ℓ + 1` to the forms of order `ℓ`** are continuous in the operator norm, if their coefficients are a family of forms. -/
theorem DiffForm.continuous_op (hD : W.D = ∅) (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {η : ℝ → X.S → E2 →L[ℝ] F →L[ℝ] F} (hη : DiffForm W φ η)
    {T : ℝ → (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m} (hT : ∀ t v, ∀ y ∉ W.pts, ∀ w, B.ev hℓ m y (T t v) w = η t y w (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v)) : Continuous T := by
  classical
  obtain ⟨I₁, hI₁⟩ := EndSystem.exists_opTo (E := sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (W := W) (hℓ := hℓ) (fun y => sev hB (hℓ.trans (Nat.le_succ ℓ)) 0 y) fun m v => by
    simp only [sev_base]; exact maps_of_succ hℓ (sev_mem hB v).1
  obtain ⟨I₂, -, hI₂, -⟩ := exists_free (F := F) hℓ hD
  let L : W.cov.Idx → (F →L[ℝ] F) →L[ℝ] F →L[ℝ] (W.cov.Idx → F) := fun a => ContinuousLinearMap.compL ℝ F F (W.cov.Idx → F) (ContinuousLinearMap.single ℝ (fun _ => F) a)
  have hc : DiffCoeff W φ fun t y => ∑ a, L a (W.part a y • η t y (X.ds (W.cov.ch a) y)) := .sum hφ _ fun a => (hη.diffCoeff hφ a).clm hφ (L a)
  refine DiffCoeff.continuous_of_free hφ hc (I₂ m ∘L I₁ m) (B.tup hℓ m) (K := 1) (fun v => by rw [one_mul, norm_tup]) fun t ζ y hy => ?_
  rw [B.ev_tup]
  funext a
  have e : W.free.ev F hℓ m y ((I₂ m ∘L I₁ m) ζ) = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y ζ := by
    rw [ContinuousLinearMap.comp_apply, hI₂, hI₁, sev_base]
  rw [res_apply, hT t ζ y hy, e, _root_.sum_apply, Finset.sum_apply, Finset.sum_eq_single a (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h]
  · exact (Pi.single_eq_same (M := fun _ : W.cov.Idx => F) a _).symm
  · exact Pi.single_eq_of_ne (M := fun _ : W.cov.Idx => F) hb.symm _

/-! ## 2. The difference of the operators -/

variable {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {e e' : ℝ → X.S → X.S} {De : ℝ → X.S → E2 →L[ℝ] E2} {c M : ℝ → X.S → F →L[ℝ] F} {j κ : ℝ → AlmostComplexStructure E2 X.S}

variable (B A e De c M j) in
/-- **The coefficients of `P_t - S_t`.** -/
def rotTerm (t : ℝ) (y : X.S) : E2 →L[ℝ] F →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ F F F).flip (M t y) ∘L (ContinuousLinearMap.compL ℝ F F F (c t y) ∘L ((A (e t y)).flip ∘L De t y) -
    (1 / 2 : ℝ) • (ContinuousLinearMap.compL ℝ F F F (B.P y) ∘L (X.d (c t) y ∘L shiftInv X.j (j t) y) + ContinuousLinearMap.compL ℝ F F F (B.K y) ∘L (X.d (c t) y ∘L ((j t).J y ∘L shiftInv X.j (j t) y)))) - (A y).flip

lemma rotTerm_apply (t : ℝ) (y : X.S) (v : E2) (r : F) : rotTerm B A e De c M j t y v r = c t y (A (e t y) (M t y r) (De t y v)) -
    (1 / 2 : ℝ) • (B.P y (X.d (c t) y (shiftInv X.j (j t) y v) (M t y r)) + B.K y (X.d (c t) y ((j t).J y (shiftInv X.j (j t) y v)) (M t y r))) - A y r v := rfl

/-- **They are a family of forms.** -/
theorem diffForm_rotTerm (hA : B.IsZeroOrder A) (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) (hc : DiffCoeff W φ c) (hM : DiffCoeff W φ M) (hj : ∀ t, SmoothJ j t) (hi : ∀ t y, Injective (shiftJ X.j (j t) y))
    {N : Set X.S} (hN : IsOpen N) (hW : W.pts ⊆ N) (hjN : ∀ t, ∀ y ∈ N, (j t).J y = X.j.J y) : DiffForm W φ (rotTerm B A e De c M j) := by
  have hφ := he.chart
  obtain ⟨l1, l2⟩ := endoFam_shift hφ hj hi hN hW hjN
  have d := hc.diffForm_d hφ
  have h1 := ((d.precomp hφ l1).prod (d.precomp hφ l2)).prod ((DiffForm.of_zeroOrder hA he hd).prod (DiffForm.of_isZeroOrder hφ hA))
  have h2 := ((DiffCoeff.of_isCoeff hφ B.P_coeff).prodMk hφ (DiffCoeff.of_isCoeff hφ B.K_coeff)).prodMk hφ (hc.prodMk hφ hM)
  let G : (((F →L[ℝ] F) × (F →L[ℝ] F)) × ((F →L[ℝ] F) × (F →L[ℝ] F))) × (((F →L[ℝ] F) × (F →L[ℝ] F)) × ((F →L[ℝ] F) × (F →L[ℝ] F))) → F →L[ℝ] F := fun w =>
    (w.1.2.1 ∘L w.2.2.1 - (1 / 2 : ℝ) • (w.1.1.1 ∘L w.2.1.1 + w.1.1.2 ∘L w.2.1.2)) ∘L w.1.2.2 - w.2.2.2
  have hG : ContDiff ℝ ∞ G := by
    have a1 := (contDiff_fst (𝕜 := ℝ) (n := ∞) (E := ((F →L[ℝ] F) × (F →L[ℝ] F)) × ((F →L[ℝ] F) × (F →L[ℝ] F))) (F := ((F →L[ℝ] F) × (F →L[ℝ] F)) × ((F →L[ℝ] F) × (F →L[ℝ] F))))
    have a2 := (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := ((F →L[ℝ] F) × (F →L[ℝ] F)) × ((F →L[ℝ] F) × (F →L[ℝ] F))) (F := ((F →L[ℝ] F) × (F →L[ℝ] F)) × ((F →L[ℝ] F) × (F →L[ℝ] F))))
    exact ((((a1.snd.fst).clm_comp a2.snd.fst).sub (((a1.fst.fst.clm_comp a2.fst.fst).add (a1.fst.snd.clm_comp a2.fst.snd)).const_smul (1 / 2 : ℝ))).clm_comp a1.snd.snd).sub a2.snd.snd
  exact h1.map hφ h2 hG fun t y _ v => rfl

section Identity
variable {T S : ℝ → (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m}
  {R : ℝ → (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {R' : ℝ → (B.sp ℓ hℓ) m ≃L[ℝ] (B.sp ℓ hℓ) m}

/-- **`R'_t T_t R_t⁻¹ - S_t` is of order zero**, with the coefficients `rotTerm`. -/
theorem rotated_sub (he : StrongSubst W φ e e') (hc : DiffCoeff W φ c)
    (hcP : ∀ t, ∀ y ∉ W.pts, ∀ v, c t y (B.P (e t y) v) = B.P y (c t y v)) (hcK : ∀ t, ∀ y ∉ W.pts, ∀ v, c t y (B.K (e t y) v) = B.K y (c t y v)) (hMc : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e t y) v = v → M t y (c t y v) = v)
    (h1 : ∀ t, ∀ y ∉ W.pts, ∀ v, shiftInv X.j (κ t) (e t y) (De t y v) = surfD e t y (shiftInv X.j (j t) y v)) (h2 : ∀ t, ∀ y ∉ W.pts, ∀ v, (κ t).J (e t y) (surfD e t y v) = surfD e t y ((j t).J y v))
    (hT : ∀ t v, ∀ y ∉ W.pts, ∀ w, B.ev hℓ m y (T t v) w = (1 / 2 : ℝ) • (B.P y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y (shiftInv X.j (κ t) y w)) +
      B.K y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y ((κ t).J y (shiftInv X.j (κ t) y w)))) + A y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v) w)
    (hS : ∀ t v, ∀ y ∉ W.pts, ∀ w, B.ev hℓ m y (S t v) w = (1 / 2 : ℝ) • (B.P y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y (shiftInv X.j (j t) y w)) +
      B.K y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y ((j t).J y (shiftInv X.j (j t) y w)))) + A y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v) w)
    (hR : ∀ t ζ, ∀ y ∉ W.pts, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (R t ζ) = c t y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (e t y) ζ))
    (hR' : ∀ t ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y (R' t ζ) v = c t y (B.ev hℓ m (e t y) ζ (De t y v)))
    (t : ℝ) (r : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) {y : X.S} (hy : y ∉ W.pts) (v : E2) :
    B.ev hℓ m y (((R' t : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m) ∘L T t ∘L ((R t).symm : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) - S t) r) v =
      rotTerm B A e De c M j t y v (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y r) := by
  obtain ⟨s, rfl⟩ := (R t).surjective r
  have hy' := he.notMem t hy
  have e0 : B.ev hℓ m y (((R' t : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m) ∘L T t ∘L ((R t).symm : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) - S t) (R t s)) v =
      B.ev hℓ m y (R' t (T t s)) v - B.ev hℓ m y (S t (R t s)) v := by
    rw [_root_.sub_apply, map_sub, _root_.sub_apply]
    change B.ev hℓ m y (R' t (T t ((R t).symm (R t s)))) v - _ = _
    rw [(R t).symm_apply_apply]
  set f : X.S → F := fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z s with hf
  set g : X.S → F := fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (R t s) with hg
  have hfd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f (e t y) := NodedSurface.mdiff_of_hloc (k := ℓ + 1 + m) (by omega) ((EndSystem.eventually_notMem hy').mono fun _ hz => EndSystem.hloc_of_mem (sev_mem hB s).1 hz)
  have hed : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e t) y := (he.smooth.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (e t)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) (c t) y :=
    (ContMDiffAt.comp (g := fun q : ℝ × X.S => c q.1 q.2) (f := fun y : X.S => (t, y)) y (hc.1.smooth t y hy) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  -- the product rule
  have hgd : ∀ w, X.d g y w = X.d (c t) y w (f (e t y)) + c t y (X.d f (e t y) (surfD e t y w)) := fun w => by
    have k1 : g =ᶠ[𝓝 y] fun z => c t z (f (e t z)) := (EndSystem.eventually_notMem hy).mono fun z hz => hR t s z hz
    have k2 : X.d g y = X.d (fun z => c t z (f (e t z))) y := k1.mfderiv_eq
    have k3 : X.d (fun z => f (e t z)) y w = X.d f (e t y) (surfD e t y w) := congrArg (fun L : E2 →L[ℝ] F => L w) (mfderiv_comp y hfd hed)
    have k4 : X.d (fun z => c t z (f (e t z))) y w = X.d (c t) y w (f (e t y)) + c t y (X.d (fun z => f (e t z)) y w) := d_clm (h := fun z => f (e t z)) hcd (hfd.comp y hed) w
    rw [k2, k4, k3]
  have hgy : g y = c t y (f (e t y)) := hR t s y hy
  have hMg : M t y (g y) = f (e t y) := by rw [hgy]; exact hMc t y hy _ (sev_proj hB s _)
  rw [e0, hR' t _ y hy, hT t _ _ hy', hS t _ y hy, rotTerm_apply, h1 t y hy, h2 t y hy]
  change c t y ((1 / 2 : ℝ) • (B.P (e t y) (X.d f (e t y) _) + B.K (e t y) (X.d f (e t y) _)) + A (e t y) (f (e t y)) (De t y v)) - ((1 / 2 : ℝ) • (B.P y (X.d g y _) + B.K y (X.d g y _)) + A y (g y) v) = _
  change _ = c t y (A (e t y) (M t y (g y)) (De t y v)) - (1 / 2 : ℝ) • (B.P y (X.d (c t) y _ (M t y (g y))) + B.K y (X.d (c t) y _ (M t y (g y)))) - A y (g y) v
  rw [hMg, hgd, hgd]
  simp only [map_add, map_smul, hcP t y hy, hcK t y hy]
  module

/-- **The operators `P_t = R'_t T_t R_t⁻¹` are continuous in the operator norm.** -/
theorem continuous_rotated (hD : W.D = ∅) (hA : B.IsZeroOrder A) (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) (hc : DiffCoeff W φ c) (hM : DiffCoeff W φ M) (hj : ∀ t, SmoothJ j t) (hi : ∀ t y, Injective (shiftJ X.j (j t) y))
    {N : Set X.S} (hN : IsOpen N) (hW : W.pts ⊆ N) (hjN : ∀ t, ∀ y ∈ N, (j t).J y = X.j.J y)
    (hcP : ∀ t, ∀ y ∉ W.pts, ∀ v, c t y (B.P (e t y) v) = B.P y (c t y v)) (hcK : ∀ t, ∀ y ∉ W.pts, ∀ v, c t y (B.K (e t y) v) = B.K y (c t y v)) (hMc : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e t y) v = v → M t y (c t y v) = v)
    (h1 : ∀ t, ∀ y ∉ W.pts, ∀ v, shiftInv X.j (κ t) (e t y) (De t y v) = surfD e t y (shiftInv X.j (j t) y v)) (h2 : ∀ t, ∀ y ∉ W.pts, ∀ v, (κ t).J (e t y) (surfD e t y v) = surfD e t y ((j t).J y v))
    (hT : ∀ t v, ∀ y ∉ W.pts, ∀ w, B.ev hℓ m y (T t v) w = (1 / 2 : ℝ) • (B.P y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y (shiftInv X.j (κ t) y w)) +
      B.K y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y ((κ t).J y (shiftInv X.j (κ t) y w)))) + A y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v) w)
    (hS : ∀ t v, ∀ y ∉ W.pts, ∀ w, B.ev hℓ m y (S t v) w = (1 / 2 : ℝ) • (B.P y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y (shiftInv X.j (j t) y w)) +
      B.K y (X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y ((j t).J y (shiftInv X.j (j t) y w)))) + A y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v) w)
    (hR : ∀ t ζ, ∀ y ∉ W.pts, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (R t ζ) = c t y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (e t y) ζ))
    (hR' : ∀ t ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y (R' t ζ) v = c t y (B.ev hℓ m (e t y) ζ (De t y v))) :
    Continuous fun t => (R' t : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m) ∘L T t ∘L ((R t).symm : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) := by
  have k1 := (diffForm_rotTerm hA he hd hc hM hj hi hN hW hjN).continuous_op (hB := hB) (hℓ := hℓ) (m := m) hD he.chart fun t r y hy v => rotated_sub he hc hcP hcK hMc h1 h2 hT hS hR hR' t r hy v
  have k2 : Continuous fun p : (univ : Set ℝ) => S p := continuous_shiftedOp (hB := hB) (hℓ := hℓ) (m := m) (κ := j) (A := A) (T := fun p : (univ : Set ℝ) => S p) (fun p v y hy w => hS p v y hy w) isOpen_univ (fun t _ => hj t) (fun t _ => hi t) hN hW fun t _ => hjN t
  have k3 : Continuous S := k2.comp (continuous_id.subtype_mk fun t => mem_univ t)
  exact (k1.add k3).congr fun t => sub_add_cancel _ (S t)

end Identity

/-! ## 3. The derivative for a change of the structure -/

/-- **`½ (Dσ χ⁻¹ - j Dσ j_t χ⁻¹)`**, `σ = e_t`, `χ = ½ (1 - j j_t)`: the map `T_yS → T_{σ(y)}S` which carries forms, if the structure of the surface is moved from `j_t` to `j`. -/
def shiftDiff (X : NodedSurface) (e : ℝ → X.S → X.S) (j : ℝ → AlmostComplexStructure E2 X.S) (t : ℝ) (y : X.S) : E2 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • (surfD e t y ∘L shiftInv X.j (j t) y - X.j.J (e t y) ∘L surfD e t y ∘L ((j t).J y ∘L shiftInv X.j (j t) y))

lemma shiftDiff_apply (t : ℝ) (y : X.S) (v : E2) :
    shiftDiff X e j t y v = (1 / 2 : ℝ) • (surfD e t y (shiftInv X.j (j t) y v) - X.j.J (e t y) (surfD e t y ((j t).J y (shiftInv X.j (j t) y v)))) := rfl

/-- **It is a family of derivatives.** -/
theorem strongDiff_shiftDiff (he : StrongSubst W φ e e') (hj : ∀ t, SmoothJ j t) (hi : ∀ t y, Injective (shiftJ X.j (j t) y)) {N : Set X.S} (hN : IsOpen N) (hW : W.pts ⊆ N) (hjN : ∀ t, ∀ y ∈ N, (j t).J y = X.j.J y) :
    StrongDiff W φ e (shiftDiff X e j) := by
  obtain ⟨l1, l2⟩ := endoFam_shift he.chart hj hi hN hW hjN
  have hd := strongDiff_mfderiv he
  refine ⟨fun t y hy ψ ψ' x x' hψ hψ' h h' b => ?_, fun t₀ x hx => ?_⟩
  · let g : (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun w => (1 / 2 : ℝ) • ((w.1.1.re • w.2.1 + w.1.1.im • w.2.2) - Complex.I * (w.1.2.re • w.2.1 + w.1.2.im • w.2.2))
    have hg : ContDiff ℝ ∞ g := by
      have a1 := (contDiff_fst (𝕜 := ℝ) (n := ∞) (E := ℂ × ℂ) (F := ℂ × ℂ))
      have a2 := (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := ℂ × ℂ) (F := ℂ × ℂ))
      exact ((((Complex.reCLM.contDiff.comp a1.fst).smul a2.fst).add ((Complex.imCLM.contDiff.comp a1.fst).smul a2.snd)).sub
        (contDiff_const.mul (((Complex.reCLM.contDiff.comp a1.snd).smul a2.fst).add ((Complex.imCLM.contDiff.comp a1.snd).smul a2.snd)))).const_smul (1 / 2 : ℝ)
    refine (hg.contMDiff.contMDiffAt.comp (t, y) (((l1.smooth t y hy ψ' x' hψ' h' b).prodMk_space (l2.smooth t y hy ψ' x' hψ' h' b)).prodMk_space
      ((hd.smooth t y hy ψ ψ' x x' hψ hψ' h h' 1).prodMk_space (hd.smooth t y hy ψ ψ' x x' hψ hψ' h h' Complex.I)))).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (ψ'.open_source.mem_nhds h'), (he.smooth.continuous.continuousAt (x := (t, y))).eventually (ψ.open_source.mem_nhds h)] with q h3 h4
    have h5 : ∀ w, X.dφ ψ (e q.1 q.2) (X.j.J (e q.1 q.2) w) = Complex.I * X.dφ ψ (e q.1 q.2) w := (hψ.2.2 _ h4).2
    have h6 : ∀ w : E2, X.dφ ψ (e q.1 q.2) (surfD e q.1 q.2 w) = (X.dφ ψ' q.2 w).re • X.dφ ψ (e q.1 q.2) (surfD e q.1 q.2 (X.vec ψ' q.2 1)) + (X.dφ ψ' q.2 w).im • X.dφ ψ (e q.1 q.2) (surfD e q.1 q.2 (X.vec ψ' q.2 Complex.I)) := fun w => by
      have k := DiffForm.vec_mul_eq (X.dφ ψ (e q.1 q.2) ∘L surfD e q.1 q.2) ψ' q.2 1 (X.dφ ψ' q.2 w)
      rw [one_mul, one_mul, one_mul, hψ'.vec_dφ h3] at k
      exact k
    rw [shiftDiff_apply, map_smul, map_sub, h5, h6, h6 ((j q.1).J q.2 _)]; rfl
  · have hφ := he.chart x hx
    obtain ⟨s₀, h1⟩ := hd.rot t₀ x hx
    obtain ⟨ϑ, s₁, h2⟩ := he.rot t₀ x hx
    obtain ⟨s₂, h3⟩ := hφ.exists_polar_nhds ((l1.near x hx).and (l2.near x hx))
    refine ⟨max s₀ (max s₁ s₂), ?_⟩
    filter_upwards [h1, h2] with t h4 h5 p hp b
    simp only [max_le_iff] at hp
    have hes : e t (X.polar (φ x) p) ∈ (φ x).source := by rw [h5.2 p hp.2.1]; exact (φ x).map_target (h3 (p.1, p.2 + ϑ t) hp.2.2).1
    have k1 := (h3 p hp.2.2).2.1 t (expPolar p * b)
    have k2 : (j t).J (X.polar (φ x) p) (shiftInv X.j (j t) (X.polar (φ x) p) (X.vec (φ x) (X.polar (φ x) p) (expPolar p * b))) = X.vec (φ x) (X.polar (φ x) p) (Complex.I * (expPolar p * b)) := (h3 p hp.2.2).2.2 t (expPolar p * b)
    rw [shiftDiff_apply, k2, k1, one_mul, show Complex.I * (expPolar p * b) = expPolar p * (Complex.I * b) by ring, h4 p hp.1, h4 p hp.1, hφ.J_vec hes,
      show Complex.I * (φ x (e t (X.polar (φ x) p)) * (Complex.I * b)) = -(φ x (e t (X.polar (φ x) p)) * b) by linear_combination (φ x (e t (X.polar (φ x) p)) * b) * Complex.I_mul_I,
      map_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num

section Holo
variable (hh : ∀ t y, ∀ v, (κ t).J (e t y) (surfD e t y v) = surfD e t y ((j t).J y v)) (hi : ∀ t y, Injective (shiftJ X.j (j t) y)) (hi' : ∀ t y, Injective (shiftJ X.j (κ t) y))
include hh

/-- It is `χ_κ ∘ Dσ ∘ χ⁻¹`, if `σ` is holomorphic from `j_t` to `κ_t`. -/
lemma shiftDiff_eq (t : ℝ) (y : X.S) (v : E2) : shiftDiff X e j t y v = shiftJ X.j (κ t) (e t y) (surfD e t y (shiftInv X.j (j t) y v)) := by
  rw [shiftDiff_apply, shiftJ_apply, hh]

include hi' in
lemma shiftInv_shiftDiff (t : ℝ) (y : X.S) (v : E2) : shiftInv X.j (κ t) (e t y) (shiftDiff X e j t y v) = surfD e t y (shiftInv X.j (j t) y v) := by
  rw [shiftDiff_eq hh]; exact DFunLike.congr_fun (shiftInv_comp_shiftJ (hi' t (e t y))) _

include hi in
/-- It is complex linear. -/
lemma shiftDiff_J (t : ℝ) (y : X.S) (v : E2) : shiftDiff X e j t y (X.j.J y v) = X.j.J (e t y) (shiftDiff X e j t y v) := by
  have h1 : shiftInv X.j (j t) y (X.j.J y v) = (j t).J y (shiftInv X.j (j t) y v) := by
    have k1 : shiftJ X.j (j t) y (shiftInv X.j (j t) y v) = v := DFunLike.congr_fun (shiftJ_comp_shiftInv (hi t y)) v
    have k2 := shiftJ_comp (j := X.j) (κ := j t) y (shiftInv X.j (j t) y v)
    rw [k1] at k2
    rw [← k2]; exact DFunLike.congr_fun (shiftInv_comp_shiftJ (hi t y)) _
  rw [shiftDiff_eq hh, shiftDiff_eq hh, h1, ← hh, shiftJ_comp]

include hi hi' in
/-- The maps for `σ` and `σ⁻¹` are inverse to each other. -/
lemma shiftDiff_shiftDiff (hh' : ∀ t y, ∀ v, (j t).J (e' t y) (surfD e' t y v) = surfD e' t y ((κ t).J y v)) (hl : ∀ t y, ∀ v, surfD e' t (e t y) (surfD e t y v) = v) (hey : ∀ t y, e' t (e t y) = y) (t : ℝ) (y : X.S) (v : E2) :
    shiftDiff X e' κ t (e t y) (shiftDiff X e j t y v) = v := by
  rw [shiftDiff_eq hh', shiftInv_shiftDiff hh hi', hl, hey]
  exact DFunLike.congr_fun (shiftJ_comp_shiftInv (hi t y)) v

end Holo

/-- The derivatives of inverse maps. -/
lemma surfD_surfD (he : StrongSubst W φ e e') (t : ℝ) (y : X.S) (v : E2) : surfD e' t (e t y) (surfD e t y v) = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e t) y := (he.smooth.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (e t)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e' t) (e t y) := (he.smooth'.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (e' t)).mdifferentiableAt (by simp)
  have h3 := h2.hasMFDerivAt.comp y h1.hasMFDerivAt
  rw [show e' t ∘ e t = id from funext (he.left t)] at h3
  exact DFunLike.congr_fun (hasMFDerivAt_unique h3 (hasMFDerivAt_id y)) v

/-! ## 4. The rotated model on the bundle of a map -/

section Map
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (T : TwistDisks W) [Fintype W.Γ]

/-- **The rotated model.** Let `ϑ(t)` be smooth small angles, `σ_t = ρ_{-ϑ(t)}`, `j_t` a smooth family of structures which agree with `j` near the punctures, and `κ_t = ρ_{ϑ(t)}^* j_t`.
There are isomorphisms `R_t s = N_t (s ∘ σ_t)` of the sections and `R'_t η = N_t (η ∘ σ_t)(D_t ·)` of the forms, `D_t = ½ (Dσ_t χ⁻¹ - j Dσ_t j_t χ⁻¹)`, which are strongly continuous in `t` together with their inverses, with locally bounded norms, such that for the operators `T_t` for `κ_t` the composition `R'_t T_t R_t⁻¹` is **continuous in the operator norm**. -/
theorem exists_rotated (hD : W.D = ∅) : ∃ r > 0, ∀ ϑ : ℝ → W.Γ → ℝ, ContDiff ℝ ∞ ϑ → (∀ t, ‖ϑ t‖ < r) → ∀ j : ℝ → AlmostComplexStructure E2 X.S, (∀ t, SmoothJ j t) →
    ∀ N : Set X.S, IsOpen N → W.pts ⊆ N → (∀ t, ∀ y ∈ N, (j t).J y = X.j.J y) → (∀ t y, Injective (shiftJ X.j (j t) y)) → (∀ t y, Injective (shiftJ X.j (T.rotJ (j t) (ϑ t)) y)) →
    ∀ {A : X.S → ℝ × (ι → ℝ) →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)}, (mapBundle 𝒜 h).IsZeroOrder A → ∀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
    (P S : ℝ → (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m),
    (∀ t v, ∀ y ∉ W.pts, ∀ w, (mapBundle 𝒜 h).ev hℓ m y (P t v) w = (1 / 2 : ℝ) • ((mapBundle 𝒜 h).P y (X.d (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y (shiftInv X.j (T.rotJ (j t) (ϑ t)) y w)) +
      (mapBundle 𝒜 h).K y (X.d (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y ((T.rotJ (j t) (ϑ t)).J y (shiftInv X.j (T.rotJ (j t) (ϑ t)) y w)))) + A y (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v) w) →
    (∀ t v, ∀ y ∉ W.pts, ∀ w, (mapBundle 𝒜 h).ev hℓ m y (S t v) w = (1 / 2 : ℝ) • ((mapBundle 𝒜 h).P y (X.d (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y (shiftInv X.j (j t) y w)) +
      (mapBundle 𝒜 h).K y (X.d (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y ((j t).J y (shiftInv X.j (j t) y w)))) + A y (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v) w) →
    ∃ (R : ℝ → (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (R' : ℝ → ((mapBundle 𝒜 h).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m),
      (∀ t ζ, ∀ y ∉ W.pts, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y (R t ζ) = cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (-ϑ t) y))) (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m (T.ρ (-ϑ t) y) ζ)) ∧
      (∀ t ζ, ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜 h).ev hℓ m y (R' t ζ) v = cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (-ϑ t) y))) ((mapBundle 𝒜 h).ev hℓ m (T.ρ (-ϑ t) y) ζ (shiftDiff X (fun t => T.ρ (-ϑ t)) j t y v))) ∧
      ((∀ ζ, Continuous fun t => R t ζ) ∧ (∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖(R t : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)‖ ≤ C) ∧
        (∀ ζ, Continuous fun t => (R t).symm ζ) ∧ ∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖((R t).symm : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)‖ ≤ C) ∧
      ((∀ ζ, Continuous fun t => R' t ζ) ∧ (∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖(R' t : ((mapBundle 𝒜 h).sp ℓ hℓ) m →L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m)‖ ≤ C) ∧
        (∀ ζ, Continuous fun t => (R' t).symm ζ) ∧ ∀ t₀, ∃ C, ∀ᶠ t in 𝓝 t₀, ‖((R' t).symm : ((mapBundle 𝒜 h).sp ℓ hℓ) m →L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m)‖ ≤ C) ∧
      Continuous fun t => (R' t : ((mapBundle 𝒜 h).sp ℓ hℓ) m →L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m) ∘L P t ∘L ((R t).symm : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) := by
  classical
  have hK := h.coeff 𝒜 contDiff_id
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_near_ρ T hD hK (contDiff_cxFull 𝒜).continuous (ε := 1 / 2) (by norm_num))
  refine ⟨r, hr, fun ϑ₀ hϑ₀ hsm j hj N hN hWN hjN hi hi' A hA ℓ hℓ m P S hP hS => ?_⟩
  obtain ⟨ϑ, rfl⟩ : ∃ ϑ : ℝ → W.Γ → ℝ, ϑ₀ = fun t => -ϑ t := ⟨fun t => -ϑ₀ t, by simp⟩
  simp only [neg_neg]
  have hϑ : ContDiff ℝ ∞ ϑ := by simpa using hϑ₀.neg
  have hb : ∀ t, ϑ t ∈ ball (0 : W.Γ → ℝ) r := fun t => mem_ball_zero_iff.2 (by simpa using hsm t)
  choose ψ hψ using fun x : X.S => X.exists_isHolChart x
  let φ : X.S → OpenPartialHomeomorph X.S ℂ := fun x => if hx : x ∈ W.Γ then T.φ ⟨x, hx⟩ else ψ x
  have hφ : ∀ x : W.Γ, φ x = T.φ x := fun x => dif_pos x.2
  have he := strongSubst_ρ T hD hφ hϑ
  -- the structures `κ_t`
  set κ : ℝ → AlmostComplexStructure E2 X.S := fun t => T.rotJ (j t) (-ϑ t) with hκ
  have hκs : ∀ t, SmoothJ κ t := fun t => SmoothFamilyAt.comp (τ := fun s : ℝ => (s, -ϑ s)) (T.smoothJ_rotJ (hj t) (-ϑ t)) (contDiffAt_id.prodMk hϑ₀.contDiffAt)
  obtain ⟨N', hN', hWN', -, hN''⟩ := T.exists_rotJ_eq hN hWN
  have hκN : ∀ t, ∀ y ∈ N', (κ t).J y = X.j.J y := fun t => hN'' (j t) (hjN t) (-ϑ t)
  have hh' : ∀ t y, ∀ v, (j t).J (T.ρ (-ϑ t) y) (surfD (fun t => T.ρ (-ϑ t)) t y v) = surfD (fun t => T.ρ (-ϑ t)) t y ((κ t).J y v) := fun t y v => by
    obtain ⟨L, h1, h2⟩ := T.intertwines_rotJ (j t) (-ϑ t) y
    have h3 : surfD (fun t => T.ρ (-ϑ t)) t y = L := h1.mfderiv
    rw [h3]; exact (h2 v).symm
  have hh : ∀ t y, ∀ v, (κ t).J (T.ρ (ϑ t) y) (surfD (fun t => T.ρ (ϑ t)) t y v) = surfD (fun t => T.ρ (ϑ t)) t y ((j t).J y v) := fun t y v => by
    have h1 := hh' t (T.ρ (ϑ t) y) (surfD (fun t => T.ρ (ϑ t)) t y v)
    rw [surfD_surfD he, TwistDisks.ρ_neg] at h1
    rw [h1]
    have h2 := surfD_surfD he.inv t (T.ρ (ϑ t) y) ((κ t).J (T.ρ (ϑ t) y) (surfD (fun t => T.ρ (ϑ t)) t y v))
    rw [TwistDisks.ρ_neg] at h2
    exact h2.symm
  -- the multiplications
  have hc₀ : DiffCoeff W φ fun _ y => Φ (u y) := .of_isCoeff he.chart hK
  have hc : DiffCoeff W φ fun t y => cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) := (hc₀.prodMk he.chart (DiffCoeff.subst_const hK he)).comp he.chart (contDiff_cxNear 𝒜)
  have hM : DiffCoeff W φ fun t y => cxInv 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) := (hc₀.prodMk he.chart (DiffCoeff.subst_const hK he)).comp he.chart (contDiff_cxInv 𝒜)
  have hc' : StrongCoeff W φ fun t y => cxInv 𝒜 (Φ (u (T.ρ (-ϑ t) y)), Φ (u y)) := ((hc₀.1.subst he.inv).prodMk he.chart hc₀.1).comp he.chart (contDiff_cxInv 𝒜)
  have hnr : ∀ t, ∀ y ∉ W.pts, ‖cxFull 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) - 1‖ ≤ 1 / 2 := fun t y hy => by
    have := hr' _ (hb t) y hy
    simpa only [id, cxFull_self] using this
  have hnr' : ∀ t, ∀ y ∉ W.pts, ‖cxFull 𝒜 (Φ (u (T.ρ (-ϑ t) y)), Φ (u y)) - 1‖ ≤ 1 / 2 := fun t y hy => by
    have := hnr t _ (he.inv.notMem t hy)
    rwa [TwistDisks.ρ_neg'] at this
  have k1 : ∀ t, ∀ y ∉ W.pts, ∀ v, 𝒜.aP (Φ (u (T.ρ (ϑ t) y))) v = v → cxInv 𝒜 (Φ (u (T.ρ (-ϑ t) (T.ρ (ϑ t) y))), Φ (u (T.ρ (ϑ t) y))) (cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) v) = v := fun t y hy v hv => by
    rw [TwistDisks.ρ_neg]; exact cxInv_cxNear 𝒜 v (hnr t y hy) hv
  have k2 : ∀ t, ∀ y ∉ W.pts, ∀ v, 𝒜.aP (Φ (u y)) v = v → cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) (cxInv 𝒜 (Φ (u (T.ρ (-ϑ t) (T.ρ (ϑ t) y))), Φ (u (T.ρ (ϑ t) y))) v) = v := fun t y hy v hv => by
    rw [TwistDisks.ρ_neg]; exact cxNear_cxInv 𝒜 v (hnr t y hy) hv
  have hd := strongDiff_shiftDiff he hj hi hN hWN hjN
  obtain ⟨R, h1, -, h2⟩ := exists_isoSecs (isMatched_mapBundle 𝒜 h) hD he hc.1 hc' (fun t y _ v _ => aP_cxNear 𝒜 _ _ v) (fun t y _ v _ => by
    change 𝒜.aP (Φ (u y)) (cxInv 𝒜 _ v) = _; rw [cxInv_apply, 𝒜.aP_aP]) k1 k2 (hℓ.trans (Nat.le_succ ℓ)) m
  obtain ⟨R', h3, -, h4⟩ := exists_isoForms (mapBundle 𝒜 h) he hd (strongDiff_shiftDiff he.inv hκs hi' hN' hWN' hκN) hc.1 hc' (fun t y _ v _ => cxNear_aK 𝒜 _ _ v) (fun t y hy v _ => cxInv_aK 𝒜 v (hnr' t y hy))
    (fun t y _ v => shiftDiff_J hh hi t y v) (fun t y _ v => shiftDiff_J hh' hi' t y v) k1 k2 (fun t y _ v => shiftDiff_shiftDiff hh hi hi' hh' (surfD_surfD he) he.left t y v)
    (fun t y _ v => by
      have := shiftDiff_shiftDiff hh' hi' hi hh (surfD_surfD he.inv) he.inv.left t (T.ρ (ϑ t) y) v
      rwa [TwistDisks.ρ_neg] at this) hℓ m
  exact ⟨R, R', h1, h3, h2, h4, continuous_rotated (κ := κ) hD hA he hd hc hM hj hi hN hWN hjN (fun t y _ v => (cxNear_aP 𝒜 _ _ v).trans (aP_cxNear 𝒜 _ _ v).symm) (fun t y _ v => cxNear_aK 𝒜 _ _ v)
    (fun t y hy v hv => cxInv_cxNear 𝒜 v (hnr t y hy) hv) (fun t y _ v => shiftInv_shiftDiff hh hi' t y v) (fun t y _ v => hh t y v) hP hS h1 h3⟩

end Map

end SFT.Orientation
