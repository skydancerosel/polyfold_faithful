import SFT.Filler.FilledVersion

/-!
# The filled Cauchy–Riemann operator at a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and
Proposition 4.12, for a node.

`crGlue a (p, h) = 𝐋(a, p, h)` is the principal part of the Cauchy–Riemann operator near a periodic orbit (`SFT/Orbit/CauchyRiemannGlued.lean`);
`⊕̂_a 𝐋 = ½(∂_s w + 𝐉 ∂_t w)` for the glued map `w`.

* `N.crSec : (p, h) ↦ π̂_{a(p)} 𝐋(a(p), p, h)`, the Cauchy–Riemann operator over the retract `{(p, h) | π_p h = h}`.
* **`N.isFilledVersion_crSec`**: `(p, h) ↦ π̂_{a(p)} 𝐋(a(p), p, π_p h) + G_p h` is a filled version of it at every smooth point `(0, h₀)`, `a = 0` included,
  under the statement (F).

The three conditions do not use a relation between the coefficients of `N` and of `Dx`, `Dy`; the relation (`Jx = J(q̄)`, `Sx = zeroOrd`) is what the
Fredholm property needs, and the relation of `X_i` with the orbit is what identifies the retract with a set of maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler.NeckData

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The Cauchy–Riemann operator** `(p, h) ↦ π̂_{a(p)} 𝐋(a(p), p, h)`. -/
def crSec (x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) : (pairSc ℓ δ h0.le hmono (Option ι)) 0 :=
  rhoOp ℓ δ h0.le hmono hβ (N.a x.1) 0 (crGlue hℓ δ h0.le hmono hβ Dx Dy (N.a x.1) 0 x)

/-- **The filled Cauchy–Riemann operator is a filled version** of the Cauchy–Riemann operator over the retract `{(p, h) | π_p h = h}`, `p ∈ C`,
at every smooth point `(0, h₀)` of the retract, under the statement (F). -/
theorem isFilledVersion_crSec (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p)
    {V : Set (P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0)} {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0}
    (hC : IsPartialQuadrant (ScBanach.const P) N.C) (hV : IsOpen V) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
    (h1 : (0 : P) ∈ N.C) (h2 : (0 : P) ∈ N.D) (h3 : ((0 : P), h₀) ∈ V)
    (h4 : N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ 0 0 h₀ = h₀) :
    IsFilledVersion (SpliceFiller.relOpen h₀ hC hV) ((N.spliceFiller hℓ δ h0 hmono hβ hF).isStrongBundleRetraction hC hV hh)
      (SpliceFiller.zero_mem h1 h2 h3 h4) (fun x => N.crSec Dx Dy hℓ δ h0 hmono hβ (SpliceFiller.tr h₀ x))
      ((N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀) := by
  refine N.isFilledVersion hℓ δ h0 hmono hβ hF hC hV hh h1 h2 h3 h4 ?_ fun x hx => rhoOp_idem hβ (N.lt_half ⟨hx.2.1, hx.1⟩) 0 _
  set S := N.spliceFiller hℓ δ h0 hmono hβ hF
  have hd := SpliceFiller.isScDomain_dom (S := S) hC hV
  have f1 := (fstSc (ScBanach.const P) (pairSc (ℓ + 1) δ h0.le hmono (Option ι))).isScSmooth hd
  have f2 := isScSmooth_family_comp hd S.isOpen_D S.smooth_π f1
    ((sndSc (ScBanach.const P) (pairSc (ℓ + 1) δ h0.le hmono (Option ι))).isScSmooth hd) fun x hx => hx.2.1
  have f3 : IsScSmooth (E := (ScBanach.const P).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) (F := ScBanach.const ℂ) (S.dom V)
      fun x => N.a x.1 :=
    IsScSmooth.of_contDiffOn_finiteDimensional hd (N.smooth_a.comp contDiff_fst.contDiffOn fun x hx => hx.2.1)
  have f4 := isScSmooth_crGlue_comp hℓ hβ Dx Dy hd f3 f1 f2 fun x hx => N.small _ hx.2.1
  exact isScSmooth_family_comp hd S.isOpen_D S.smooth_ρ f1 f4 fun x hx => hx.2.1

end SFT.Filler.NeckData
