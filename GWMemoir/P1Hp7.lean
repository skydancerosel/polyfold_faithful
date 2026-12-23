import GWMemoir.P1Hp6

/-!
# The change of the reading of forms with a variable point of `Conf₃(S²)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98), for the
maps `M_p ∘ ex_id(ξ)` of the smooth chart.

A form `ζ` along `w = M_p ∘ ex_id(ξ)` has the reading `(dM_p Γ_ξ)⁻¹ ζ` along the identity and, if
`w = ex(u, η)`, the reading `Γ_η⁻¹ ζ` along `u`.  For a fixed `p` the change between the readings is
given in `GWMemoir.P1OrjL3`.  Here `p` varies as well: in a chart of `Conf₃(S²)` the multipliers
are smooth in the coordinates of `p`, the point of `S²` and the value of `ξ`.

* `p1hpLp`, `p1hpPt`: the coordinates of `p` as parameters `≠ 0`;
* `p1hp_No_smooth`, `p1hp_Ni_smooth`: the multipliers are smooth in `(p, z, ξ(z))`;
* **`p1hp_exists_coefs`**: they are given by coefficients;
* **`p1hp_change`**: the two fibre maps, near a point `(p₀, ξ₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The parameters -/

/-- The coordinates of a point of `Conf₃(S²)` as parameters different from `0`. -/
def p1hpLp (x : E2 × E2 × E2) : P1zfL := p1zfLp x + p1nsEnc (1, 0)

lemma p1hpMp_Lp (x : E2 × E2 × E2) : p1zfMp (p1hpLp x) = x := by
  have e : p1nsEnc.symm (p1zfLp x) = (0, ![x.1, x.2.1, x.2.2]) :=
    p1nsEnc.symm_apply_apply _
  have e' : p1nsEnc.symm (p1hpLp x) = (0 + 1, ![x.1, x.2.1, x.2.2] + 0) := by
    rw [p1hpLp, map_add, e, p1nsEnc.symm_apply_apply]; rfl
  rw [p1zfMp, e', add_zero]
  rfl

lemma p1hpLp_ne (x : E2 × E2 × E2) : p1hpLp x ≠ 0 := fun h => by
  have e : p1nsEnc.symm (p1zfLp x) = (0, ![x.1, x.2.1, x.2.2]) :=
    p1nsEnc.symm_apply_apply _
  have h1 := congrArg (fun l => (p1nsEnc.symm l).1) h
  change (p1nsEnc.symm (p1hpLp x)).1 = (p1nsEnc.symm 0).1 at h1
  rw [p1hpLp, map_add, e, p1nsEnc.symm_apply_apply, map_zero] at h1
  change (0 : ℂ) + 1 = 0 at h1
  rw [zero_add] at h1
  exact one_ne_zero h1

/-- The point of `Conf₃(S²)` with the parameters `l`, in the chart at `p₀`. -/
def p1hpPt (p₀ : p1Conf3) (l : P1zfL) : p1Conf3 := (extChartAt p1I3 p₀).symm (p1zfMp l)

/-- **The family `M_p⁻¹`** in the chart at `p₀`. -/
theorem p1hp_fam_inv (p₀ : p1Conf3) :
    P1zfFam (p1zfLamP p₀) fun l => p1MobInv (p1hpPt p₀ l) := fun l hl q => by
  have h1 : ContMDiffAt 𝓘(ℝ, P1zfL) p1I3 ∞ (p1hpPt p₀) l :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds hl)).comp l contDiff_p1zfMp.contMDiff.contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun w : P1zfL × S2 => p1hpPt p₀ w.1) (l, q) :=
    ContMDiffAt.comp (g := p1hpPt p₀) (f := fun w : P1zfL × S2 => w.1) (l, q) h1 contMDiffAt_fst
  have h3 : ContMDiffAt (𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun w : P1zfL × S2 => w.2) (l, q) := contMDiffAt_snd
  exact ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2))
    (g := fun w : p1Conf3 × S2 => p1MobInv w.1 w.2)
    (f := fun w : P1zfL × S2 => (p1hpPt p₀ w.1, w.2)) (l, q)
    (contMDiff_p1MobInv _) (h2.prodMk h3)

/-! ## 2. The multipliers -/

section Mult

variable {p₀ : p1Conf3} {a z e : P1BvArg 8 → S2} {q : P1BvArg 8}

lemma p1hp_amb_smooth {F : P1zfL → S2 → S2} (hF : P1zfFam (p1zfLamP p₀) F)
    {e : P1BvArg 8 → S2} (hq : q.2.1 ∈ p1zfLamP p₀)
    (he : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ e q) :
    ContDiffAt ℝ ∞ (fun q : P1BvArg 8 =>
      p1bvAmb (fun r : P1zfL × S2 => F r.1 r.2) (q.2.1, (e q : E3))) q :=
  ContDiffAt.comp (g := p1bvAmb fun r : P1zfL × S2 => F r.1 r.2) q
    (p1bvAmb_smooth (Φ := fun r : P1zfL × S2 => F r.1 r.2) (l := q.2.1) (w := e q)
      (hF _ hq _)) ((contDiffAt_fst.comp q contDiffAt_snd).prodMk (p1bv_coe he))

lemma p1hp_fam_comp {F : P1zfL → S2 → S2} (hF : P1zfFam (p1zfLamP p₀) F)
    (hq : q.2.1 ∈ p1zfLamP p₀) (he : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ e q) :
    ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ (fun q : P1BvArg 8 => F q.2.1 (e q)) q := by
  have h1 : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, P1zfL) ∞ (fun q : P1BvArg 8 => q.2.1) q :=
    (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2))
    (g := fun w : P1zfL × S2 => F w.1 w.2) (f := fun q : P1BvArg 8 => (q.2.1, e q)) q
    (hF _ hq _) (h1.prodMk he)

/-- **The multiplier from the identity to `u` is smooth**, also in the point of `Conf₃(S²)`. -/
theorem p1hp_No_smooth (hq : q.2.1 ∈ p1zfLamP p₀)
    (ha : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ a q)
    (hz : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ z q)
    (he : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ e q)
    (h : p1Mob (p1hpPt p₀ q.2.1) (e q) ∈ ncM_hemi (a q)) :
    ContDiffAt ℝ ∞ (fun q => p1ollNo (p1MobAut (p1hpPt p₀ q.2.1)) (a q) (z q) (e q)) q := by
  have hge := p1bv_coe (p1hp_fam_comp (p1zf_fam_mob p₀) hq he)
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg 8 =>
      p1ollGi ((a q : E3), (p1zfFp p₀ q.2.1 (e q) : E3))) q :=
    ContDiffAt.comp (g := p1ollGi) q
      (p1oll_Gi_smooth (r := ((a q : E3), (p1zfFp p₀ q.2.1 (e q) : E3))) h)
      ((p1bv_coe ha).prodMk hge)
  have h3 : ContDiffAt ℝ ∞ (fun q => p1ollGm ((z q : E3), (e q : E3))) q :=
    p1oll_Gm_smooth.contDiffAt.comp q ((p1bv_coe hz).prodMk (p1bv_coe he))
  exact h1.clm_comp ((p1hp_amb_smooth (p1zf_fam_mob p₀) hq he).clm_comp h3)

/-- **The multiplier from `u` to the identity is smooth**, also in the point of `Conf₃(S²)`. -/
theorem p1hp_Ni_smooth (hq : q.2.1 ∈ p1zfLamP p₀)
    (ha : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ a q)
    (hz : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ z q)
    (he : ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ e q) (h : e q ∈ ncM_hemi (z q)) :
    ContDiffAt ℝ ∞ (fun q => p1ollNi (p1MobAut (p1hpPt p₀ q.2.1)) (a q) (z q) (e q)) q := by
  have hg := p1hp_fam_comp (p1zf_fam_mob p₀) hq he
  have h1 : ContDiffAt ℝ ∞ (fun q => p1ollGi ((z q : E3), (e q : E3))) q :=
    ContDiffAt.comp (g := p1ollGi) q (p1oll_Gi_smooth (r := ((z q : E3), (e q : E3))) h)
      ((p1bv_coe hz).prodMk (p1bv_coe he))
  have h3 : ContDiffAt ℝ ∞ (fun q : P1BvArg 8 =>
      p1ollGm ((a q : E3), (p1zfFp p₀ q.2.1 (e q) : E3))) q :=
    p1oll_Gm_smooth.contDiffAt.comp q ((p1bv_coe ha).prodMk (p1bv_coe hg))
  exact h1.clm_comp ((p1hp_amb_smooth (p1hp_fam_inv p₀) hq hg).clm_comp h3)

end Mult

/-! ## 3. The coefficients -/

section Coef

variable {A : SectionAtlas (E := E2) sphere3 ncMU}

/-- **The coefficients of the change of the reading**, near a section `ξ₀` and a point of
`Conf₃(S²)` with `M_p ex(y, ξ₀ y)` in the hemisphere of `c(y)`. -/
theorem p1hp_exists_coefs (hA : DiscsInCharts A) (p₀ : p1Conf3) {c : S2 → S2}
    (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c) {ξ₀ : Section E2 sphere3}
    (hξ₀ : IsContSection ncMU ξ₀) {l₀ : P1zfL} (hl₀ : l₀ ≠ 0) (hlΛ : l₀ ∈ p1zfLamP p₀)
    (hh : ∀ z : S2, p1Mob (p1hpPt p₀ l₀) (ncM_localAddition.ex ⟨ncMU z, ξ₀ z⟩) ∈
      ncM_hemi (c z)) :
    ∃ (k₁ k₂ : P1Bu1Coef A 8 (Module.finrank ℝ E3) (Module.finrank ℝ E3)) (ε : ℝ), 0 < ε ∧
      ∀ (l : P1zfL) (ξ : Section E2 sphere3), ‖l - l₀‖ < ε →
        (∀ i, ∀ p ∈ closedDisc, ‖p1bvRd A ξ i p - p1bvRd A ξ₀ i p‖ < ε) →
        ∀ i, ∀ p ∈ closedDisc,
          (∀ k m, k₁.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (p1ollNo (p1MobAut (p1hpPt p₀ l)) (c (p1bt9y (A.center i) (A.ε i) p))
              (p1bt9y (A.center i) (A.ε i) p)
              (ncM_localAddition.ex ⟨ncMU (p1bt9y (A.center i) (A.ε i) p),
                ξ (p1bt9y (A.center i) (A.ε i) p)⟩) (Module.finBasis ℝ E3 m))) ∧
          (∀ k m, k₂.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (p1ollNi (p1MobAut (p1hpPt p₀ l)) (c (p1bt9y (A.center i) (A.ε i) p))
              (p1bt9y (A.center i) (A.ε i) p)
              (ncM_localAddition.ex ⟨ncMU (p1bt9y (A.center i) (A.ε i) p),
                ξ (p1bt9y (A.center i) (A.ε i) p)⟩) (Module.finBasis ℝ E3 m))) := by
  have ha : ∀ (zi : S2) (ε : ℝ) (q : P1BvArg 8),
      ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ (fun q => c (p1ollY zi ε q)) q := fun zi ε q =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (hc _) (p1ollY_smooth zi ε q)
  have he : ∀ (zi : S2) (ε : ℝ) (q : P1BvArg 8),
      ContMDiffAt 𝓘(ℝ, P1BvArg 8) 𝓘(ℝ, E2) ∞ (p1bvE zi ε) q := fun zi ε q => p1bvE_smooth
  have hΛ : IsOpen {q : P1BvArg 8 | q.2.1 ∈ p1zfLamP p₀} :=
    (isOpen_p1zfLamP p₀).preimage (continuous_fst.comp continuous_snd)
  let Ω : Fin A.nd → Set (P1BvArg 8) := fun i => {q : P1BvArg 8 | q.2.1 ∈ p1zfLamP p₀} ∩
    {q | p1zfFp p₀ q.2.1 (p1bvE (A.center i) (A.ε i) q) ∈
      ncM_hemi (c (p1ollY (A.center i) (A.ε i) q))}
  have hΩ : ∀ i, IsOpen (Ω i) := fun i => by
    have h1 : Continuous fun q : P1BvArg 8 => c (p1ollY (A.center i) (A.ε i) q) :=
      continuous_iff_continuousAt.2 fun q => (ha _ _ q).continuousAt
    have h2 : ContinuousOn (fun q : P1BvArg 8 =>
        p1zfFp p₀ q.2.1 (p1bvE (A.center i) (A.ε i) q)) {q | q.2.1 ∈ p1zfLamP p₀} := fun q hq =>
      (p1hp_fam_comp (p1zf_fam_mob p₀) hq (he _ _ q)).continuousAt.continuousWithinAt
    have h3 : ContinuousOn (fun q : P1BvArg 8 =>
        (inner ℝ (c (p1ollY (A.center i) (A.ε i) q) : E3)
          (p1zfFp p₀ q.2.1 (p1bvE (A.center i) (A.ε i) q) : E3) : ℝ))
            {q | q.2.1 ∈ p1zfLamP p₀} :=
      (continuous_subtype_val.comp h1).continuousOn.inner
        (continuous_subtype_val.comp_continuousOn h2)
    exact h3.isOpen_inter_preimage hΛ (isOpen_Ioi (a := (0 : ℝ)))
  have hK : ∀ i, ∀ p ∈ closedDisc, (p, l₀, p1bvRd A ξ₀ i p) ∈ Ω i := fun i p _ => by
    have h := hh (p1bt9y (A.center i) (A.ε i) p)
    rw [← p1bvE_pt (l := l₀) (A.center i) (A.ε i) p] at h
    exact ⟨hlΛ, h⟩
  obtain ⟨k₁, e₁, he₁, H₁⟩ := p1bv_exists_coef hA hξ₀ hl₀ (f := fun i q =>
      p1ollNo (p1MobAut (p1hpPt p₀ q.2.1)) (c (p1ollY (A.center i) (A.ε i) q))
        (p1ollY (A.center i) (A.ε i) q) (p1bvE (A.center i) (A.ε i) q)) hΩ
    (fun i q hq => (p1hp_No_smooth hq.1 (ha _ _ q) (p1ollY_smooth _ _ q) (he _ _ q)
      hq.2).contDiffWithinAt) hK
  obtain ⟨k₂, e₂, he₂, H₂⟩ := p1bv_exists_coef hA hξ₀ hl₀ (f := fun i q =>
      p1ollNi (p1MobAut (p1hpPt p₀ q.2.1)) (c (p1ollY (A.center i) (A.ε i) q))
        (p1ollY (A.center i) (A.ε i) q) (p1bvE (A.center i) (A.ε i) q)) hΩ
    (fun i q hq => (p1hp_Ni_smooth hq.1 (ha _ _ q) (p1ollY_smooth _ _ q) (he _ _ q)
      (p1ollE_hemi _ _ q)).contDiffWithinAt) hK
  refine ⟨k₁, k₂, min e₁ e₂, lt_min he₁ he₂, fun l ξ hl hξ i p hp => ⟨fun k m => ?_, fun k m => ?_⟩⟩
  · rw [← p1bvE_pt (l := l) (A.center i) (A.ε i) p]
    exact (H₁ i p hp l _ (hl.trans_le (min_le_left _ _))
      ((hξ i p hp).trans_le (min_le_left _ _))).2 k m
  · rw [← p1bvE_pt (l := l) (A.center i) (A.ε i) p]
    exact (H₂ i p hp l _ (hl.trans_le (min_le_right _ _))
      ((hξ i p hp).trans_le (min_le_right _ _))).2 k m

end Coef

/-! ## 4. The two fibre maps -/

section Change

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A') (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- **The change of the reading as fibre maps** of the coordinates `(c, ξ)` of the smooth chart,
near `(c₀, ξ₀)`; `c` are the coordinates of the point `p` of `Conf₃(S²)` in the chart at `p₀`. -/
theorem p1hp_change (p₀ : p1Conf3) {v₀ : (parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos)) 0}
    (hv₀ : v₀.1 ∈ (extChartAt p1I3 p₀).target)
    (hh : ∀ y : S2, p1SmU hA' δs h0s hmonos ((extChartAt p1I3 p₀).symm v₀.1) v₀.2 y ∈
      ncM_hemi (u y)) :
    ∃ G' : Set ((parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos)) 0), IsOpen G' ∧ v₀ ∈ G' ∧
      ∃ (Ao : (parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos)) 0 →
          (s2FibSc jStd hA' δs h0s hmonos) 0 →L[ℝ] (S2DegLin.s2FibSc jStd hu hA δ h0 hmono) 0)
        (Bo : (parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos)) 0 →
          (S2DegLin.s2FibSc jStd hu hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA' δs h0s hmonos) 0),
        P1BvFib G' Ao ∧ P1BvFib G' Bo ∧
      ∀ v ∈ G', ∀ η : Section E2 sphere3,
        (∀ y : S2, p1SmU hA' δs h0s hmonos ((extChartAt p1I3 p₀).symm v.1) v.2 y =
          ncM_localAddition.ex ⟨u y, η y⟩) →
        ∀ Ki : S2 → E2 →L[ℝ] E2,
          (∀ y, (p1bvLS ((extChartAt p1I3 p₀).symm v.1)
            (p1H0Sec hA' δs h0s hmonos (v.2 : (p1H0 hA' δs h0s hmonos) 0).1) y).comp (Ki y) =
              ContinuousLinearMap.id ℝ E2) →
        ∀ ζ : Form E2 sphere3,
          (IsAntiOff jStd sphere3 u (p1ollRd u η ζ) → ∀ w : (s2FibSc jStd hA' δs h0s hmonos) 0,
            IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bu1Mz Ki ζ) w.1 →
            IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (p1ollRd u η ζ) (Ao v w).1) ∧
          (IsAntiOff jStd sphere3 ncMU (p1bu1Mz Ki ζ) →
            ∀ w : (S2DegLin.s2FibSc jStd hu hA δ h0 hmono) 0,
            IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (p1ollRd u η ζ) w.1 →
            IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos)
              (p1bu1Mz Ki ζ) (Bo v w).1) := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto A' rfl
  -- the coefficients
  let ξ₀ := p1H0Sec hA' δs h0s hmonos (v₀.2 : (p1H0 hA' δs h0s hmonos) 0).1
  obtain ⟨hc₀, hr₀⟩ := p1H0Sec_spec hA' δs h0s hmonos (v₀.2 : (p1H0 hA' δs h0s hmonos) 0).1
  let l₀ : P1zfL := p1hpLp v₀.1
  have hpt : ∀ x, p1hpPt p₀ (p1hpLp x) = (extChartAt p1I3 p₀).symm x := fun x => by
    rw [p1hpPt, p1hpMp_Lp]
  have hlΛ : l₀ ∈ p1zfLamP p₀ := by
    change p1zfMp (p1hpLp v₀.1) ∈ (extChartAt p1I3 p₀).target
    rw [p1hpMp_Lp v₀.1]; exact hv₀
  obtain ⟨k₁, k₂, ε, hε, hcoef⟩ := p1hp_exists_coefs hA' p₀ hu hc₀ (p1hpLp_ne v₀.1) hlΛ
    (fun z => by rw [hpt]; exact hh z)
  -- the fixed operators
  have hF' : FormsDense jStd A' δs h0s hmonos := ncM_formsDense δs h0s hmonos jStd A' hA'
  have hFu : FormsDense jStd A δ h0 hmono :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto hu jStd A hA δ h0 hmono
  obtain ⟨P', hP'⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_ncMU jStd
    A' hA' δs h0s hmonos hF'
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto hu jStd
    A hA δ h0 hmono hFu
  obtain ⟨I', hI'⟩ := p1oll_inc_op contMDiff_ncMU A' hA' δs h0s hmonos A' δs h0s hmonos
  obtain ⟨R', hR'⟩ := p1oll_ret_op contMDiff_ncMU A' hA' δs h0s hmonos A' δs h0s hmonos
  obtain ⟨I, hI⟩ := p1oll_inc_op hu A hA δ h0 hmono A' δs h0s hmonos
  obtain ⟨R, hR⟩ := p1oll_ret_op hu A hA δ h0 hmono A' δs h0s hmonos
  -- the neighbourhood
  let S : (parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos)) 0 → (blocks A' δs h0s hmonos) 0 :=
    fun v => (v.2 : (p1H0 hA' δs h0s hmonos) 0).1.1
  let L : (parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos)) 0 → P1zfL := fun v => p1hpLp v.1
  have hSs : IsScSmooth (E := parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos))
      (F := blocks A' δs h0s hmonos) univ S :=
    ((p1ncbIncl (ncM_sectionsDense δs h0s hmonos A' hA')).comp ((p1zfInc hA' δs h0s hmonos).comp
      ((ScBanach.const (E2 × E2 × E2)).prodSndOp (p1H0 hA' δs h0s hmonos)))).isScSmooth
        (isScDomain_univ _)
  have hLs : IsScSmooth (E := parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos))
      (F := ScBanach.const P1zfL) univ L := by
    have h1 : IsScSmooth (E := parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos))
        (F := ScBanach.const P1zfL) univ fun v => p1zfLp v.1 :=
      ((ScOperator.ofConst p1zfLp).isScSmooth (isScDomain_univ _)).comp (isScDomain_univ _)
        (isScDomain_univ _) (((ScBanach.const (E2 × E2 × E2)).prodFstOp
          (p1H0 hA' δs h0s hmonos)).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
    have h2 : IsScSmooth (E := parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos))
        (F := ScBanach.const P1zfL) univ fun _ => p1nsEnc (1, 0) :=
      UntamedCorner.isScSmooth_const (isScDomain_univ _) ((ScScale.mem_smooth_iff _).2
        fun m => ⟨p1nsEnc (1, 0), by rw [ScBanach.const_toBase]⟩)
    exact h1.add (isScDomain_univ _) h2
  have hSc : Continuous S := continuousOn_univ.1 hSs.isSc1.isSc0.continuousOn_base
  have hLc : Continuous L := continuousOn_univ.1 hLs.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos)) 0) :=
    S ⁻¹' {w | ‖w - S v₀‖ * (s2SupK A' + 1) < ε} ∩ L ⁻¹' {l | ‖l - l₀‖ < ε} with hG'
  have hG'o : IsOpen G' := ((isOpen_lt ((continuous_id.sub continuous_const).norm.mul
      continuous_const) continuous_const).preimage hSc).inter
    ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).preimage hLc)
  have hv₀' : v₀ ∈ G' := ⟨by
    change ‖S v₀ - S v₀‖ * _ < ε
    rw [sub_self, norm_zero, zero_mul]; exact hε, by
    change ‖l₀ - l₀‖ < ε
    rw [sub_self, norm_zero]; exact hε⟩
  have hdG : IsScDomain (parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos)) G' :=
    (relOpen_of_isOpen hG'o).isScDomain
  have hm : IsScSmooth (E := parDom (E2 × E2 × E2) (p1H0 hA' δs h0s hmonos))
      (F := p1buCX A' 8 δs h0s hmonos) G' fun v => (L v, S v) :=
    (hLs.of_subset hdG (subset_univ _)).scPair hdG (hSs.of_subset hdG (subset_univ _))
  -- the two maps
  refine ⟨G', hG'o, hv₀',
    fun v => (P 0).comp ((R 0).comp
      ((p1buC_clm k₁ hA' GS δs h0s hmonos ((L v, S v) : (p1buCX A' 8 δs h0s hmonos) 0)).comp
        ((I' 0).comp (p1ncbIncl hF' 0)))),
    fun v => (P' 0).comp ((R' 0).comp
      ((p1buC_clm k₂ hA' GS δs h0s hmonos ((L v, S v) : (p1buCX A' 8 δs h0s hmonos) 0)).comp
        ((I 0).comp (p1ncbIncl hFu 0)))), ?_, ?_, ?_⟩
  · exact P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.comp hG'o (P1BvFib.op hG'o R)
      (P1BvFib.comp hG'o (P1BvFib.coef k₁ hA' GS δs h0s hmonos hG'o hm)
        (P1BvFib.comp hG'o (P1BvFib.op hG'o I') (P1BvFib.op hG'o (p1ncbIncl hF')))))
  · exact P1BvFib.comp hG'o (P1BvFib.op hG'o P') (P1BvFib.comp hG'o (P1BvFib.op hG'o R')
      (P1BvFib.comp hG'o (P1BvFib.coef k₂ hA' GS δs h0s hmonos hG'o hm)
        (P1BvFib.comp hG'o (P1BvFib.op hG'o I) (P1BvFib.op hG'o (p1ncbIncl hFu)))))
  intro v hv η he Ki hK ζ
  let p : p1Conf3 := (extChartAt p1I3 p₀).symm v.1
  let ξ := p1H0Sec hA' δs h0s hmonos (v.2 : (p1H0 hA' δs h0s hmonos) 0).1
  obtain ⟨hcξ, hrξ⟩ := p1H0Sec_spec hA' δs h0s hmonos (v.2 : (p1H0 hA' δs h0s hmonos) 0).1
  have hcf := hcoef (L v) ξ hv.2 fun i p hp => p1bv_near hcξ hc₀ hrξ hr₀ hv.1 i hp
  rw [show p1hpPt p₀ (L v) = p from hpt v.1] at hcf
  refine ⟨fun hanti w hw => ?_, fun hanti w hw => ?_⟩
  · have f1 := hI' _ _ hw
    have f2 := p1oll_coef_rep (hA := hA') (G := GS) hrξ (L v)
      (L := fun z : S2 => p1ollNo (p1MobAut p) (u z) z
        (ncM_localAddition.ex ⟨ncMU z, ξ z⟩)) (fun i p hp => (hcf i p hp).1) f1
    have f3 := hR _ _ f2
    have e : p1bvMl (fun y => retrD (u y)) (p1bvMl (fun z : S2 =>
        p1ollNo (p1MobAut p) (u z) z (ncM_localAddition.ex ⟨ncMU z, ξ z⟩))
          (p1bvMl (fun y => incD (ncMU y)) (p1bu1Mz Ki ζ))) = p1ollRd u η ζ := by
      refine funext fun y : S2 => ContinuousLinearMap.ext fun x => ?_
      refine (p1oll_pt_out (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) p (he y) (Ki y (ζ y x))).trans ?_
      exact congrArg (fun r : E2 => Ring.inverse (ncM_localAddition.transport jStd (u y) (η y)) r)
        (congrArg (fun T : E2 →L[ℝ] E2 => T (ζ y x)) (hK y))
    replace f3 := (congrArg (fun r => IsFormRep (A := A) (δ := δ) (h0 := h0)
      (hmono := hmono) r _) e).mp f3
    have hmem := formsSub_le jStd A δ h0 hmono ⟨_, hanti, f3⟩
    exact (congrArg (fun r => IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ollRd u η ζ) r) (congrArg Subtype.val (hP _ hmem))).mpr f3
  · have f1 := hI _ _ hw
    have f2 := p1oll_coef_rep (hA := hA') (G := GS) hrξ (L v)
      (L := fun z : S2 => p1ollNi (p1MobAut p) (u z) z
        (ncM_localAddition.ex ⟨ncMU z, ξ z⟩)) (fun i p hp => (hcf i p hp).2) f1
    have f3 := hR' _ _ f2
    have e : p1bvMl (fun y => retrD (ncMU y)) (p1bvMl (fun z : S2 =>
        p1ollNi (p1MobAut p) (u z) z (ncM_localAddition.ex ⟨ncMU z, ξ z⟩))
          (p1bvMl (fun y => incD (u y)) (p1ollRd u η ζ))) = p1bu1Mz Ki ζ := by
      refine funext fun z : S2 => ContinuousLinearMap.ext fun x => ?_
      exact p1oll_pt_in (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) p hK (he z) (ζ z x)
    replace f3 := (congrArg (fun r => IsFormRep (A := A') (δ := δs) (h0 := h0s)
      (hmono := hmonos) r _) e).mp f3
    have hmem := formsSub_le jStd A' δs h0s hmonos ⟨_, hanti, f3⟩
    exact (congrArg (fun r => IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1bu1Mz Ki ζ) r) (congrArg Subtype.val (hP' _ hmem))).mpr f3

end Change

end GWMemoir
