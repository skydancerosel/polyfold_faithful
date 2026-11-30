import GWMemoir.S2HolChart

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 at a holomorphic automorphism, given a change of coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.7 (p. 102), 4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), on `sphere3`,
`Q = S²`, `J = jStd`, the radial local addition `ex`, at the centre `u = φ` for a holomorphic
automorphism `φ` of `S²` (`GWMemoir.HolAutS2`), with `ex' = φ^*ex`.  As in
`GWMemoir.LocAddMobProps`, with `φ_l` replaced by `φ`:

* `s2Fu_mob_lacTau`: `f_φ(dφ ∘ η) = dφ ∘ Γ(η) f_id(τ ∘ η)`;
* `LacRepMob`, `MobCentreProps`;
* `mob_rep`, `mob_conj_zero`;
* **`mob_centre_props`**: `MobCentreProps` for every change of coordinates `C` with `LacRepMob`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2Hol

/-- **The section at `φ` through `τ` and `Γ`** (Memoir (4.2), p. 102): where `ex'(y, η y)` lies
in the hemisphere of `y` for every `y` and `Γ(y, τ η y)` is invertible,
`f_φ(dφ ∘ η) = dφ ∘ Γ(η) f_id(τ ∘ η)`, with `ex' = φ^*ex`. -/
theorem s2Fu_mob_lacTau (Φ : HolAutS2) (η : Section E2 sphere3)
    (hdom : ∀ x, (mobL Φ).ex ⟨ncMU x, η x⟩ ∈ ncM_hemi (ncMU x)) (y : sphere3.S)
    (hu : IsUnit (ncM_localAddition.transport jStd (ncMU y)
      (lacTau (mobL Φ) (ncMU y) (η y)))) :
    s2Fu jStd (mobS Φ) (fun x => mobD Φ x (η x)) y =
      (mobD Φ y).comp (lacGam (mobL Φ) jStd (ncMU y) (η y) ∘L
        s2Fu jStd ncMU (fun x => lacTau (mobL Φ) (ncMU x) (η x)) y) := by
  have h : s2Fu jStd (mobS Φ) (fun x => mobD Φ x (η x)) y =
      (mobD Φ y).comp (s2FuL jStd (mobL Φ) ncMU η y) := Φ.s2FuL_pull ncM_localAddition ncMU η y
  rw [h, s2FuL_lacTau _ jStd ncMU η hdom y hu]

variable (Φ : HolAutS2)

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (hD : DiscsInChartsAt Φ.φ A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The change of coordinates reads `τ` and `Γ` on the representatives**: for `x ∈ W`
representing a continuous section `η`, `ex'(y, η y)` lies in the hemisphere of `y`, `Γ(y, τ η y)`
is invertible, `Φ x` represents the continuous section `τ ∘ η`, and `N(x)` maps the
representative of a form `ξ` to that of `Γ(η) ∘ ξ`. -/
def LacRepMob (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)) : Prop :=
  ∀ x ∈ C.W, ∀ η : Section E2 sphere3, IsContSection ncMU η → IsRep η x.1 →
    (∀ y, (mobL Φ).ex ⟨ncMU y, η y⟩ ∈ ncM_hemi (ncMU y)) ∧
    (∀ y, IsUnit (ncM_localAddition.transport jStd (ncMU y)
      (lacTau (mobL Φ) (ncMU y) (η y)))) ∧
    IsContSection ncMU (fun y => lacTau (mobL Φ) (ncMU y) (η y)) ∧
    IsRep (fun y => lacTau (mobL Φ) (ncMU y) (η y)) (C.Φ x).1 ∧
    ∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
      IsFormRep (fun y => (lacGam (mobL Φ) jStd (ncMU y) (η y)).comp (ξ y)) (C.M.NL 0 x v).1

/-- The section space at `φ`. -/
abbrev mobSecSc := Φ.autSecSc hD δ h0 hmono

/-- The fibre at `φ`. -/
abbrev mobFibSc := Φ.autFibSc hD δ h0 hmono

/-- The atlas at `φ`. -/
abbrev mobAtlas := Φ.autAtlas hD

/-- **The statement at the centre `φ`**: sc-isomorphisms `I` of the section spaces and `K` of
the fibres at `id` and `φ`, mapping the representatives of `η` and `ξ` to those of `dφ ∘ η`
and `dφ ∘ ξ`, such that on the open set `U = I(W ∩ Φ⁻¹(ball(0, s2RegRad A)))`, which contains
`0`, the map `g = K ∘ (N(·) s2F(Φ ·)) ∘ I⁻¹` vanishes at `0`, represents `f_{φ}` (every point
of `U` represents a continuous section `η` of `φ*TS²` and `g` takes it to the representative
of `f_{φ}(η)`), and satisfies Proposition 4.7, Proposition 4.23 with index `6` at every smooth
point of `U`, Proposition 4.25 and Proposition 4.8. -/
def MobCentreProps (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)) :
    Prop :=
  ∃ (I : ScIso (s2SecSc hA δ h0 hmono) (mobSecSc Φ hD δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (mobFibSc Φ hD δ h0 hmono))
    (hg : IsScSmooth ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)))),
    (∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0), IsRep η v.1 →
      IsRep (A := mobAtlas Φ hD) (fun y => mobD Φ y (η y)) (I 0 v).1) ∧
    (∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
      IsFormRep (A := mobAtlas Φ hD) (fun y => (mobD Φ y).comp (ξ y)) (K 0 v).1) ∧
    IsOpen ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A))) ∧
    (0 : (mobSecSc Φ hD δ h0 hmono) 0) ∈ (I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)) ∧
    scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)) 0 = 0 ∧
    (∀ w ∈ (I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)), ∃ η : Section E2 sphere3,
      IsContSection (mobS Φ) η ∧ IsRep (A := mobAtlas Φ hD) η w.1 ∧
      IsFormRep (A := mobAtlas Φ hD) (s2Fu jStd (mobS Φ) η)
        (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)) w).1) ∧
    Prop_4_7 ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono))) ∧
    Prop_4_23 ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono))) ⊥ ⊤ hg ∧
    (∀ (x : (mobSecSc Φ hD δ h0 hmono) 1)
      (hx : x ∈ (mobSecSc Φ hD δ h0 hmono).lvlSet
        ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A))) 1)
      (hs : x ∈ (mobSecSc Φ hD δ h0 hmono).smoothLvl 1),
      IsScFredholm (derivOpAt hg hx hs) ∧ scIndex (derivOpAt hg hx hs) = 6) ∧
    Prop_4_25 ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono))) ⊥ ⊤ ∧
    Prop_4_8 ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)))

variable {Φ hA hD G δ h0 hmono}

/-- **On `U`, the map represents `f_{φ}`.** -/
theorem mob_rep {C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)}
    (hC : LacRepMob Φ hA δ h0 hmono C)
    (I : ScIso (s2SecSc hA δ h0 hmono) (mobSecSc Φ hD δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (mobFibSc Φ hD δ h0 hmono))
    (hI : ∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0), IsRep η v.1 →
      IsRep (A := mobAtlas Φ hD) (fun y => mobD Φ y (η y)) (I 0 v).1)
    (hK : ∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
      IsFormRep (A := mobAtlas Φ hD) (fun y => (mobD Φ y).comp (ξ y)) (K 0 v).1)
    (w : (mobSecSc Φ hD δ h0 hmono) 0)
    (hw : w ∈ (I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A))) :
    ∃ η : Section E2 sphere3, IsContSection (mobS Φ) η ∧ IsRep (A := mobAtlas Φ hD) η w.1 ∧
      IsFormRep (A := mobAtlas Φ hD) (s2Fu jStd (mobS Φ) η)
        (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)) w).1 := by
  have hx : (I 0).symm w ∈ C.W ∧ C.Φ ((I 0).symm w) ∈ ball 0 (s2RegRad A) := hw
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono ((I 0).symm w)
  obtain ⟨hdom, hunit, hcτ, hrτ, hN⟩ := hC _ hx.1 η hc hr
  have h1 := s2F_rep_ball jStd hA G δ h0 hmono hcτ (ball_subset_ball (s2RegRad_le_rad A) hx.2)
    hrτ
  have h3 := hK _ _ (hN _ _ h1)
  have e : (fun y : sphere3.S => (mobD Φ y).comp ((lacGam (mobL Φ) jStd (ncMU y) (η y)).comp
      (s2Fu jStd ncMU (fun x => lacTau (mobL Φ) (ncMU x) (η x)) y))) =
      s2Fu jStd (mobS Φ) (fun y => mobD Φ y (η y)) :=
    funext fun y => (s2Fu_mob_lacTau Φ η hdom y (hunit y)).symm
  have hrw : IsRep (A := mobAtlas Φ hD) (fun y => mobD Φ y (η y)) w.1 := by
    have h := hI η _ hr
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  refine ⟨fun y => mobD Φ y (η y),
    isCont_bunD contMDiff_ncMU.continuous Φ.bunSmoothD_d hc, hrw, ?_⟩
  rw [← e]
  exact h3

/-- The map vanishes at `0`. -/
lemma mob_conj_zero (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono))
    (I : ScIso (s2SecSc hA δ h0 hmono) (mobSecSc Φ hD δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (mobFibSc Φ hD δ h0 hmono)) :
    scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)) 0 = 0 := by
  change K 0 (C.M.NL 0 ((I 0).symm 0) (s2F jStd hA G δ h0 hmono (C.Φ ((I 0).symm 0)))) = 0
  rw [map_zero, C.Φ_zero, s2F_zero, map_zero, map_zero]

/-- **Memoir Propositions 4.7, 4.8, 4.23 and 4.25 at the centre `φ`**: for every change of
coordinates `C` at `u = id` that reads `τ` and `Γ` on the representatives (`LacRepMob`),
`MobCentreProps` holds (with `0 < δ₀`). -/
theorem mob_centre_props (hδ : 0 < δ 0)
    (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono))
    (hC : LacRepMob Φ hA δ h0 hmono C) : MobCentreProps Φ hA hD G δ h0 hmono C := by
  obtain ⟨I, hI⟩ := Φ.exists_autSecIso hA hD δ h0 hmono
  obtain ⟨K, hK⟩ := Φ.exists_autFibIso hA hD δ h0 hmono
  obtain ⟨hgs, hO, h0', h47, h423, h425, h48, hind⟩ := s2F_lac_props hA G δ h0 hmono hδ C
  have h47' := prop_4_7_conj I K hO h47
  have h423' := prop_4_23_conj I K hO hgs h47'.1 h423
  rw [cSub_bot, cSub_top] at h423'
  have h425' := prop_4_25_conj I K hO hgs h425
  rw [cSub_bot, cSub_top] at h425'
  refine ⟨I, K, h47'.1, hI, hK, hO.preimage (I 0).symm.continuous, ?_,
    mob_conj_zero C I K, mob_rep hC I K hI hK, h47', h423', fun x hx hs => ?_, h425',
    prop_4_8_conj I K hO h48⟩
  · rw [Set.mem_preimage, map_zero]; exact h0'
  · have H := derivOpAt_conj_fredholm I K hO hgs h47'.1 hx hs
    obtain ⟨hF, hInd⟩ := hind _ (mem_lvlSet_conj.1 hx) (symm_mem_smoothLvl hs)
    exact ⟨(H.1 hF).1, (H.1 hF).2.trans hInd⟩

end S2Hol

end GWMemoir
