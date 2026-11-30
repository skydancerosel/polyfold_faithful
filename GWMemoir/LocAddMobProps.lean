import GWMemoir.LocAddMobAt

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 at the Möbius centre, given the block change of coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.7 (p. 102), 4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), on `sphere3`,
`Q = S²`, `J = jStd`, the radial local addition `ex`, at the centre `u = φ_l` (the Möbius map,
`GWMemoir.mobS`, of degree `1`, holomorphic, not an isometry for `l ≠ 1`).

With `ex' = φ_l^*ex` and `τ`, `Γ` as in `GWMemoir.LocAddCmpPt`,

  `f_{φ_l}(dφ_l ∘ η) = dφ_l ∘ Γ(η) f_{id}(τ ∘ η)`  (`s2Fu_mob_lacTau`).

Let `C` be a change of coordinates of the section space and the fibre at `u = id`
(`GWMemoir.LacChange`) which on its set `W` reads `η ↦ τ ∘ η` and `ξ ↦ Γ(η) ∘ ξ` on the
representatives (`LacRepMob`).  With the sc-isomorphisms `I`, `K` given by `dφ_l`
(`GWMemoir.HolAutS2.exists_autSecIso`, `exists_autFibIso`), the map

  `g = K ∘ (N(·) s2F(Φ ·)) ∘ I⁻¹`

represents `f_{φ_l}` on `U = I(W ∩ Φ⁻¹(ball))` and satisfies the four propositions there with
index `6` (**`mob_centre_props`**).  Such a `C` is built on the blocks in
`GWMemoir.LocAddBlkChange` (`GWMemoir.lbChange`, `GWMemoir.lbChange_rep`), which gives the
four propositions at `φ_2` (`GWMemoir.mob_two_centre_props`).

* `mobL`, `LacRepMob`, `MobCentreProps`;
* `mob_rep`: on `U`, `g` represents `f_{φ_l}`; `mob_conj_zero`: `g(0) = 0`;
* **`mob_centre_props`**: `MobCentreProps` for every `C` with `LacRepMob`;
* **`mob_spaces_witness`**: for `l = 2` the atlas, the glue data and the sc-isomorphisms exist,
  and `φ_2` is not an isometry.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

variable {l : ℝ} (hl : 0 < l)

/-- The pulled-back local addition `φ_l^*ex`. -/
abbrev mobL : LocalAddition E2 S2 := (mobAut hl).pull ncM_localAddition

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (hD : DiscsInChartsAt (mobAut hl).φ A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The change of coordinates reads `τ` and `Γ` on the representatives**: for `x ∈ W`
representing a continuous section `η`, `ex'(y, η y)` lies in the hemisphere of `y`, `Γ(y, τ η y)`
is invertible, `Φ x` represents the continuous section `τ ∘ η`, and `N(x)` maps the
representative of a form `ξ` to that of `Γ(η) ∘ ξ`. -/
def LacRepMob (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)) : Prop :=
  ∀ x ∈ C.W, ∀ η : Section E2 sphere3, IsContSection ncMU η → IsRep η x.1 →
    (∀ y, (mobL hl).ex ⟨ncMU y, η y⟩ ∈ ncM_hemi (ncMU y)) ∧
    (∀ y, IsUnit (ncM_localAddition.transport jStd (ncMU y)
      (lacTau (mobL hl) (ncMU y) (η y)))) ∧
    IsContSection ncMU (fun y => lacTau (mobL hl) (ncMU y) (η y)) ∧
    IsRep (fun y => lacTau (mobL hl) (ncMU y) (η y)) (C.Φ x).1 ∧
    ∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
      IsFormRep (fun y => (lacGam (mobL hl) jStd (ncMU y) (η y)).comp (ξ y)) (C.M.NL 0 x v).1

/-- The section space at `φ_l`. -/
abbrev mobSecSc := (mobAut hl).autSecSc hD δ h0 hmono

/-- The fibre at `φ_l`. -/
abbrev mobFibSc := (mobAut hl).autFibSc hD δ h0 hmono

/-- The atlas at `φ_l`. -/
abbrev mobAtlas := (mobAut hl).autAtlas hD

/-- **The statement at the centre `φ_l`**: sc-isomorphisms `I` of the section spaces and `K` of
the fibres at `id` and `φ_l`, mapping the representatives of `η` and `ξ` to those of `dφ_l ∘ η`
and `dφ_l ∘ ξ`, such that on the open set `U = I(W ∩ Φ⁻¹(ball(0, s2RegRad A)))`, which contains
`0`, the map `g = K ∘ (N(·) s2F(Φ ·)) ∘ I⁻¹` vanishes at `0`, represents `f_{φ_l}` (every point
of `U` represents a continuous section `η` of `φ_l*TS²` and `g` takes it to the representative
of `f_{φ_l}(η)`), and satisfies Proposition 4.7, Proposition 4.23 with index `6` at every smooth
point of `U`, Proposition 4.25 and Proposition 4.8. -/
def MobCentreProps (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)) :
    Prop :=
  ∃ (I : ScIso (s2SecSc hA δ h0 hmono) (mobSecSc hl hD δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (mobFibSc hl hD δ h0 hmono))
    (hg : IsScSmooth ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)))),
    (∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0), IsRep η v.1 →
      IsRep (A := mobAtlas hl hD) (fun y => mobD hl y (η y)) (I 0 v).1) ∧
    (∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
      IsFormRep (A := mobAtlas hl hD) (fun y => (mobD hl y).comp (ξ y)) (K 0 v).1) ∧
    IsOpen ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A))) ∧
    (0 : (mobSecSc hl hD δ h0 hmono) 0) ∈ (I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)) ∧
    scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)) 0 = 0 ∧
    (∀ w ∈ (I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)), ∃ η : Section E2 sphere3,
      IsContSection (mobS hl) η ∧ IsRep (A := mobAtlas hl hD) η w.1 ∧
      IsFormRep (A := mobAtlas hl hD) (s2Fu jStd (mobS hl) η)
        (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)) w).1) ∧
    Prop_4_7 ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono))) ∧
    Prop_4_23 ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono))) ⊥ ⊤ hg ∧
    (∀ (x : (mobSecSc hl hD δ h0 hmono) 1)
      (hx : x ∈ (mobSecSc hl hD δ h0 hmono).lvlSet
        ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A))) 1)
      (hs : x ∈ (mobSecSc hl hD δ h0 hmono).smoothLvl 1),
      IsScFredholm (derivOpAt hg hx hs) ∧ scIndex (derivOpAt hg hx hs) = 6) ∧
    Prop_4_25 ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono))) ⊥ ⊤ ∧
    Prop_4_8 ((I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A)))
      (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)))

variable {hl hA hD G δ h0 hmono}

/-- **On `U`, the map represents `f_{φ_l}`.** -/
theorem mob_rep {C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)}
    (hC : LacRepMob hl hA δ h0 hmono C)
    (I : ScIso (s2SecSc hA δ h0 hmono) (mobSecSc hl hD δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (mobFibSc hl hD δ h0 hmono))
    (hI : ∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0), IsRep η v.1 →
      IsRep (A := mobAtlas hl hD) (fun y => mobD hl y (η y)) (I 0 v).1)
    (hK : ∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
      IsFormRep (A := mobAtlas hl hD) (fun y => (mobD hl y).comp (ξ y)) (K 0 v).1)
    (w : (mobSecSc hl hD δ h0 hmono) 0)
    (hw : w ∈ (I 0).symm ⁻¹' C.dom (ball 0 (s2RegRad A))) :
    ∃ η : Section E2 sphere3, IsContSection (mobS hl) η ∧ IsRep (A := mobAtlas hl hD) η w.1 ∧
      IsFormRep (A := mobAtlas hl hD) (s2Fu jStd (mobS hl) η)
        (scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)) w).1 := by
  have hx : (I 0).symm w ∈ C.W ∧ C.Φ ((I 0).symm w) ∈ ball 0 (s2RegRad A) := hw
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono ((I 0).symm w)
  obtain ⟨hdom, hunit, hcτ, hrτ, hN⟩ := hC _ hx.1 η hc hr
  have h1 := s2F_rep_ball jStd hA G δ h0 hmono hcτ (ball_subset_ball (s2RegRad_le_rad A) hx.2)
    hrτ
  have h3 := hK _ _ (hN _ _ h1)
  have e : (fun y : sphere3.S => (mobD hl y).comp ((lacGam (mobL hl) jStd (ncMU y) (η y)).comp
      (s2Fu jStd ncMU (fun x => lacTau (mobL hl) (ncMU x) (η x)) y))) =
      s2Fu jStd (mobS hl) (fun y => mobD hl y (η y)) :=
    funext fun y => (s2Fu_mob_lacTau hl η hdom y (hunit y)).symm
  have hrw : IsRep (A := mobAtlas hl hD) (fun y => mobD hl y (η y)) w.1 := by
    have h := hI η _ hr
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  refine ⟨fun y => mobD hl y (η y),
    isCont_bunD contMDiff_ncMU.continuous (mobAut hl).bunSmoothD_d hc, hrw, ?_⟩
  rw [← e]
  exact h3

/-- The map vanishes at `0`. -/
lemma mob_conj_zero (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono))
    (I : ScIso (s2SecSc hA δ h0 hmono) (mobSecSc hl hD δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (mobFibSc hl hD δ h0 hmono)) :
    scIsoConjMap I K (C.g (s2F jStd hA G δ h0 hmono)) 0 = 0 := by
  change K 0 (C.M.NL 0 ((I 0).symm 0) (s2F jStd hA G δ h0 hmono (C.Φ ((I 0).symm 0)))) = 0
  rw [map_zero, C.Φ_zero, s2F_zero, map_zero, map_zero]

/-- **Memoir Propositions 4.7, 4.8, 4.23 and 4.25 at the Möbius centre**: for every change of
coordinates `C` at `u = id` that reads `τ` and `Γ` on the representatives (`LacRepMob`),
`MobCentreProps` holds (with `0 < δ₀`). -/
theorem mob_centre_props (hδ : 0 < δ 0)
    (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono))
    (hC : LacRepMob hl hA δ h0 hmono C) : MobCentreProps hl hA hD G δ h0 hmono C := by
  obtain ⟨I, hI⟩ := (mobAut hl).exists_autSecIso hA hD δ h0 hmono
  obtain ⟨K, hK⟩ := (mobAut hl).exists_autFibIso hA hD δ h0 hmono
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

/-- **The spaces at `φ_2` exist**: `φ_2` is not an isometry, and there are an atlas of `u = id`
whose discs lie in the charts for `id` and for `φ_2`, glue data, and for `δ_n = n + 1` the
sc-isomorphisms `I`, `K` of `MobCentreProps`. -/
theorem mob_spaces_witness :
    (∀ R : E3 ≃ₗᵢ[ℝ] E3, mobS (two_pos : (0 : ℝ) < 2) ≠ rotS R) ∧
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A)
      (hD : DiscsInChartsAt (mobAut (two_pos : (0 : ℝ) < 2)).φ A) (_ : GlueData A),
      0 < s2RegRad A ∧
      (∃ I : ScIso (s2SecSc hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
          (mobSecSc two_pos hD s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono),
        ∀ (η : Section E2 sphere3) (v : (s2SecSc hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 0),
          IsRep η v.1 → IsRep (A := mobAtlas two_pos hD) (fun y => mobD two_pos y (η y))
            (I 0 v).1) ∧
      ∃ K : ScIso (s2FibSc jStd hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
          (mobFibSc two_pos hD s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono),
        ∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 0),
          IsFormRep ξ v.1 → IsFormRep (A := mobAtlas two_pos hD)
            (fun y => (mobD two_pos y).comp (ξ y)) (K 0 v).1 := by
  obtain ⟨A, hA, hD⟩ := (mobAut (two_pos : (0 : ℝ) < 2)).exists_atlas_aut
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨fun R => mobS_ne_rotS two_pos (by norm_num) R, A, hA, hD, G, s2RegRad_pos A,
    (mobAut two_pos).exists_autSecIso hA hD _ _ _,
    (mobAut two_pos).exists_autFibIso hA hD _ _ _⟩

end GWMemoir
