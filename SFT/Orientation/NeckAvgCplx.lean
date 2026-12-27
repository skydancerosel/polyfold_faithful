import SFT.Orientation.NeckGlueCplx
import SFT.Orientation.NeckFrameModel
import SFT.Orientation.ConstAverage

/-!
# Mean values which commute with the complex structure

Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §2 and §3.

If the space `ker A` of the constants is invariant under `J`, then there is a mean value with values in `ker A` which commutes with `J`: for a mean value `λ` one takes `½ (λ - J λ J)`.

* **`IsAverage.exists_cplx`**, `exists_isAverage_cplx`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm Polyfold.ZhouLine

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J S.1)] {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d}
  {jK : kerLoops J S.1 →L[ℝ] kerLoops J S.1} (hK : ∀ a t, (jK a).1 t = J.J (a.1 t))

include hK in
theorem jK_sq (a : kerLoops J S.1) : jK (jK a) = -a := Subtype.ext (ContinuousMap.ext fun t => by
  rw [hK, hK]; exact J.sq _)

include hk hK in
theorem cutL_jK {χ : ℝ → ℝ} (hχ : IsTest1 χ) (a : kerLoops J S.1) : cutL (Mdl.bas V) J k hd S.2.2 hχ (jK a) = jN J k hd (cutL (Mdl.bas V) J k hd S.2.2 hχ a) := Mdl.val_injective hk fun p => by
  rw [Filler.val_cutL' hk hχ]
  refine Eq.trans ?_ ((val_jN hk _ p).trans (congrArg J.J (Filler.val_cutL' hk hχ a p))).symm
  rw [map_smul]; exact congrArg _ (hK a _)

include hk hK in
/-- **A mean value which commutes with `J`.** -/
theorem IsAverage.exists_cplx {lam : Mdl.Sp V k hd →L[ℝ] kerLoops J S.1} {μ : (ℝ → ℝ) → ℝ} (hl : IsAverage (b := Mdl.bas V) S.2.2 lam μ) :
    ∃ lam' : Mdl.Sp V k hd →L[ℝ] kerLoops J S.1, IsAverage (b := Mdl.bas V) S.2.2 lam' μ ∧ ∀ u, lam' (jN J k hd u) = jK (lam' u) := by
  have e : ∀ u, ((1 / 2 : ℝ) • (lam - jK ∘L lam ∘L (jN J k hd : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd))) u = (1 / 2 : ℝ) • (lam u - jK (lam (jN J k hd u))) := fun _ => rfl
  refine ⟨(1 / 2 : ℝ) • (lam - jK ∘L lam ∘L (jN J k hd : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd)), ⟨fun {χ} hχ a => ?_, hl.pos, hl.one, fun {f} hf h u => ?_⟩, fun u => ?_⟩
  · rw [e, ← cutL_jK hk hK, hl.cut, hl.cut, map_smul, jK_sq hK]; module
  · rw [e, e, hl.loc hf h]
    have : jN J k hd (cutN _ k hd f hf u) = cutN _ k hd f hf (jN J k hd u) := Mdl.val_injective hk fun p => by
      rw [val_cutN hk hf, val_jN hk, val_jN hk, val_cutN hk hf, map_smul]
    rw [this, hl.loc hf h]
  · rw [e, e, jN_sq hk, map_neg, map_neg, map_smul, map_sub, jK_sq hK]; module

variable (J S k hd) in
include hk hK in
theorem exists_isAverage_cplx : ∃ (lam : Mdl.Sp V k hd →L[ℝ] kerLoops J S.1) (μ : (ℝ → ℝ) → ℝ), IsAverage (b := Mdl.bas V) S.2.2 lam μ ∧ ∀ u, lam (jN J k hd u) = jK (lam u) :=
  let ⟨l, h1, h2⟩ := (isAverage_avgL (b := Mdl.bas V) (J := J) (hδ := hd) (m := k) S.2.2).exists_cplx hk hK; ⟨l, _, h1, h2⟩

end SFT.Orientation
