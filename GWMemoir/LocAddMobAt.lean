import GWMemoir.LocAddMobIso

/-!
# The section space and the fibre at the centre `φ` of a holomorphic automorphism

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and pp. 7, 51,
on `sphere3`, `Q = S²`, `J = jStd`.  For a holomorphic automorphism `φ` of `S²`
(`GWMemoir.HolAutS2`, e.g. the Möbius map `φ_l`) and an atlas `A` of `u = id` whose discs lie
in the charts at their centres and, after `φ`, in the charts at the images of their centres:

* `autAtlas`, `autSecSc`, `autFibSc`: the atlas of `u = φ` with the disc charts of `A`, the
  section space `H^{3,δ₀}_c(S², φ*TS²)` and the fibre of `W` over `φ`;
* **`exists_autSecIso`**: `H^{3,δ₀}_c(S², TS²) ≅ H^{3,δ₀}_c(S², φ*TS²)` by `η ↦ dφ ∘ η`;
* **`exists_autFibIso`**: the fibres over `id` and over `φ` are sc-isomorphic by `ξ ↦ dφ ∘ ξ`;
* **`exists_atlas_aut`**: such atlases exist.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

namespace HolAutS2

variable (Φ : HolAutS2)

/-- `dφ` is smooth in the charts where both points lie in the charts. -/
lemma bunSmoothD_d : BunSmoothD ncMU Φ.φ Φ.d := fun _ _ h1 h2 =>
  contMDiffAt_tcMat Φ.smooth_φ h1 h2

lemma bunMat_dinv (c y : S2) :
    bunMat Φ.φ ncMU Φ.dinv c y = tcMat Φ.ψ (Φ.φ c) (Φ.φ y) := by
  unfold tcMat
  rw [Φ.left, Φ.left]
  rfl

/-- `dφ⁻¹` is smooth in the charts where both points lie in the charts. -/
lemma bunSmoothD_dinv : BunSmoothD Φ.φ ncMU Φ.dinv := fun c y₁ h1 h2 => by
  have h2' : Φ.ψ (Φ.φ y₁) ∈ (chartAt E2 (Φ.ψ (Φ.φ c))).source := by
    have e1 : Φ.ψ (Φ.φ (y₁ : S2)) = y₁ := Φ.left y₁
    have e2 : Φ.ψ (Φ.φ (c : S2)) = c := Φ.left c
    rw [e1, e2]; exact h2
  refine ContMDiffAt.congr_of_eventuallyEq
    (f := fun y : S2 => tcMat Φ.ψ (Φ.φ c) (Φ.φ y)) ?_
    (Eventually.of_forall fun y => Φ.bunMat_dinv c y)
  exact (contMDiffAt_tcMat Φ.smooth_ψ h1 h2').comp y₁ (Φ.smooth_φ y₁)

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (hD : DiscsInChartsAt Φ.φ A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The atlas of `φ` with the disc charts of `A`. -/
abbrev autAtlas : SectionAtlas (E := E2) sphere3 Φ.φ := reAtlasD Φ.φ A hD

/-- `H^{3,δ₀}_c(S², φ*TS²)`. -/
abbrev autSecSc : ScBanach :=
  sectionSc (Φ.autAtlas hD) δ h0 hmono (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto
    Φ.smooth_φ (Φ.autAtlas hD) discsInCharts_reAtlasD δ h0 hmono)

/-- The fibre of `W` over `φ`. -/
abbrev autFibSc : ScBanach :=
  fibreSc jStd (Φ.autAtlas hD) δ h0 hmono (formsDense_of_discsInCharts rfl sphere3_chartsOnto
    Φ.smooth_φ jStd (Φ.autAtlas hD) discsInCharts_reAtlasD δ h0 hmono)

/-- **`H^{3,δ₀}_c(S², TS²) ≅ H^{3,δ₀}_c(S², φ*TS²)`** by `η ↦ dφ ∘ η`. -/
theorem exists_autSecIso :
    ∃ I : ScIso (s2SecSc hA δ h0 hmono) (Φ.autSecSc hD δ h0 hmono),
      ∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0), IsRep η v.1 →
        IsRep (A := Φ.autAtlas hD) (fun y => Φ.d y (η y)) (I 0 v).1 :=
  exists_bunSecIsoD contMDiff_ncMU Φ.smooth_φ Φ.bunSmoothD_d Φ.bunSmoothD_dinv Φ.dinv_d
    Φ.d_dinv hA δ h0 hmono _ _

/-- **The fibres over `id` and over `φ` are sc-isomorphic** by `ξ ↦ dφ ∘ ξ`. -/
theorem exists_autFibIso :
    ∃ K : ScIso (s2FibSc jStd hA δ h0 hmono) (Φ.autFibSc hD δ h0 hmono),
      ∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
        IsFormRep (A := Φ.autAtlas hD) (fun y => (Φ.d y).comp (ξ y)) (K 0 v).1 :=
  exists_bunFibIsoD contMDiff_ncMU Φ.smooth_φ Φ.bunSmoothD_d Φ.bunSmoothD_dinv Φ.dinv_d
    Φ.d_dinv hA δ h0 hmono Φ.holo_d Φ.holo_inv _ _

/-- **An atlas of `u = id` whose discs lie in the charts for `id` and for `φ`.** -/
theorem exists_atlas_aut :
    ∃ A : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A ∧ DiscsInChartsAt Φ.φ A :=
  exists_atlas_two contMDiff_ncMU.continuous Φ.smooth_φ.continuous

end HolAutS2

end GWMemoir
