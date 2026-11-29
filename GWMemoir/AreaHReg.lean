import GWMemoir.AreaPoinc
import GWMemoir.SobInvGlued
import GWMemoir.LinearCR
import GWMemoir.AreaExact

/-!
# Maps of class `H³_loc` are `C¹`, and the area of the glued maps of `H^{3,δ₀}` sections

* `areaH_contDiffOn_of_good`: a function representing an element of `H^{3,0}(ℝ × S¹)` and
  continuous on the disc `s² + (t - 1/2)² < 1/16` is `C¹` there (`exists_C1_rep`, `H³ ⊂ C¹`).
* `areaH_contDiffAt_of_sobInvAt`: the chart-free local class `SobInvAt` with `k ≥ 3` gives `C¹`.
* **`NodalSurface.contMDiffAt_of_isHlocNear`**: on a surface whose charts map onto `ℝ²`, a
  continuous map `u : S → E` of class `H^k_loc` (`IsHlocNear k`, `k ≥ 3`) near `x` is `C¹` at `x`.
* The glued maps `⊕_a exp_u(η)` at the nodal constant map for sections of class `H^{k,δ}`
  (`SobInvSec k δ`, `k ≥ 3`): `C¹` on `S_a` for `a ≠ 0` (`areaH_contMDiff_u`); on `twoSpheres` for
  `a = 0` when `η` is `C¹` at the nodal points (`areaH_contMDiff_glued0`).
* **`memoir_glued_stableMap_node_sob`**: for **every** symplectic form `ω` on `E`, every
  `(a, η)` in the splicing core with `η` of class `H^{k,δ}` (and, for `a = 0`, `C¹` at the nodal
  points) there is a stable map of class `(k, δ)` representing `α_{(a,η)}`; its area vanishes
  on every component.
* `memoir_glued_stableMap_node_any`: the same for smooth sections, for every symplectic `ω`.

## Readings

* At `a = 0` a section of class `(3, δ₀)` at the nodal points, `0 < δ₀ < 2π`, need not be `C¹`
  there: in the coordinate `z = e^{-2π(s+it)}` its derivative may grow like `|z|^{δ₀/2π - 1}`.
  The area integral `∫ u*ω` of such a map is still finite, but the Stokes argument here asks for
  a `C¹` map; the nodal points at `a = 0` are therefore taken with the extra condition that `η`
  is `C¹` there.  The sections of the slices (vanishing near the discs `D_x`, `D_y`) satisfy it.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `H³ ⊂ C¹` on the disc of the cut-off -/

/-- The open disc `s² + (t - 1/2)² < 1/16`, where the cut-off of `IsHlocNear` is `1`. -/
def areaHDisc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 16}

lemma isOpen_areaHDisc : IsOpen areaHDisc := isOpen_lt (by fun_prop) continuous_const

lemma areaHDisc_sub : areaHDisc ⊆ univ ×ˢ Ioo 0 1 := by
  intro p hp
  simp only [areaHDisc, mem_setOf_eq] at hp
  have h1 := sq_nonneg p.1
  have h2 : (p.2 - 1 / 2) ^ 2 < 1 / 16 := by linarith
  refine ⟨trivial, ?_, ?_⟩ <;> nlinarith

lemma areaHDisc_sub_K : areaHDisc ⊆ sobInv_K := fun p hp => by
  simp only [areaHDisc, mem_setOf_eq] at hp
  simp only [sobInv_K, mem_setOf_eq]
  linarith

lemma areaHDisc_center : ((0 : ℝ), (1 / 2 : ℝ)) ∈ areaHDisc := by
  simp [areaHDisc]

lemma SobInvGood.mono {k k' : ℕ} (hk : k ≤ k') {F : ℝ × ℝ → ℝ} (h : SobInvGood k' F) :
    SobInvGood k F :=
  sobInvGood_of h.memLp fun a b hab => h.memH a b (hab.trans hk)

/-- **`H³ ⊂ C¹` on the disc**: a function representing an element of `H^{3,0}(ℝ × S¹)`,
continuous on the disc, is `C¹` there. -/
lemma areaH_contDiffOn_of_good {F : ℝ × ℝ → ℝ} (hF : SobInvGood 3 F)
    (hc : ContinuousOn F areaHDisc) : ContDiffOn ℝ 1 F areaHDisc := by
  obtain ⟨w, hw⟩ := hF
  obtain ⟨G, gs, gt, hG, hgs, hgt, hwG, -, -, hder⟩ := exists_C1_rep w
  have hae : F =ᵐ[(volume : Measure (ℝ × ℝ)).restrict areaHDisc] G := by
    have h1 : F =ᵐ[cyl] G := hw.symm.trans hwG
    rw [cyl_eq_restrict] at h1
    exact ae_restrict_of_ae_restrict_of_subset
      (areaHDisc_sub.trans (prod_mono le_rfl Ioo_subset_Ioc_self)) h1
  have heq : EqOn F G areaHDisc :=
    Measure.eqOn_open_of_ae_eq hae isOpen_areaHDisc hc hG.continuousOn
  have hGc : ∀ x ∈ areaHDisc, ContDiffAt ℝ 1 G x := by
    intro x hx
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by simp, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => gs y • ContinuousLinearMap.fst ℝ ℝ ℝ + gt y • ContinuousLinearMap.snd ℝ ℝ ℝ,
      ⟨univ ×ˢ Ioo 0 1, isOpen_openStrip.mem_nhds (areaHDisc_sub hx), fun y hy => hder y hy⟩, ?_⟩
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨univ, univ_mem, ?_⟩
    exact ((hgs.smul continuous_const).add (hgt.smul continuous_const)).continuousOn
  intro x hx
  exact ((hGc x hx).contDiffWithinAt).congr (fun y hy => heq hy) (heq hx)

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map whose coordinates are `C¹` on a set is `C¹` there (finite dimensional target). -/
lemma areaH_contDiffOn_of_forall_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : W → E} {s : Set W} (h : ∀ ℓ : E →L[ℝ] ℝ, ContDiffOn ℝ 1 (fun y => ℓ (f y)) s) :
    ContDiffOn ℝ 1 f s := by
  set b := Module.finBasis ℝ E
  set e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFunL
  have he : ContDiffOn ℝ 1 (fun y => e (f y)) s := by
    refine contDiffOn_pi.2 fun i => ?_
    exact h ((ContinuousLinearMap.proj i).comp (e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)))
  have := e.symm.contDiff.comp_contDiffOn he
  simpa [Function.comp_def] using this

/-- **`SobInvAt` with `k ≥ 3` gives `C¹`**, for a map continuous near the point. -/
theorem areaH_contDiffAt_of_sobInvAt (L : (ℝ × ℝ) ≃L[ℝ] V) {k : ℕ} (hk : 3 ≤ k) {g : V → E}
    {z : V} {O : Set V} (hO : O ∈ 𝓝 z) (hgc : ContinuousOn g O) (h : SobInvAt L k g z) :
    ContDiffAt ℝ 1 g z := by
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  set c : ℝ := r / (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) with hc
  have hcpos : 0 < c := by positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := nhdsWithin_le_nhds (gt_mem_nhds hcpos)
  obtain ⟨ε, ⟨hgood, hεc⟩, hε0⟩ :=
    ((h.2.and hev).and self_mem_nhdsWithin).exists
  have hε0' : (0 : ℝ) < ε := hε0
  -- the placement maps the disc into `O`
  have hpl : ∀ p ∈ areaHDisc, sobInv_pl L z ε p ∈ O := by
    intro p hp
    apply hrO
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (sobInv_norm_pl_sub L z (areaHDisc_sub_K hp) hε0'.le) ?_
    have hL := norm_nonneg (L : (ℝ × ℝ) →L[ℝ] V)
    calc ε * ‖(L : (ℝ × ℝ) →L[ℝ] V)‖ ≤ ε * (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) := by gcongr; simp
      _ < c * (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) := by gcongr
      _ = r := by rw [hc]; field_simp
  have hplc : Continuous (sobInv_pl L z ε) := (sobInv_contDiff_pl L z ε).continuous
  have hgpl : ContinuousOn (fun p => g (sobInv_pl L z ε p)) areaHDisc :=
    hgc.comp hplc.continuousOn hpl
  -- every coordinate of `g ∘ pl` is `C¹` on the disc
  have hcoord : ∀ ℓ : E →L[ℝ] ℝ, ContDiffOn ℝ 1 (fun p => ℓ (g (sobInv_pl L z ε p))) areaHDisc := by
    intro ℓ
    have hF := areaH_contDiffOn_of_good ((hgood ℓ).mono hk)
      ((sobInv_contDiff_χ.continuous.continuousOn).mul (ℓ.continuous.comp_continuousOn hgpl))
    refine hF.congr fun p hp => ?_
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 := le_of_lt hp
    simp [sobInv_cut, sobInv_χ_eq_one hp']
  have hG := areaH_contDiffOn_of_forall_clm hcoord
  -- `g = (g ∘ pl) ∘ pl⁻¹`
  have hz : sobInv_plInv L z ε z = ((0 : ℝ), (1 / 2 : ℝ)) := by
    simp [sobInv_plInv]
  have e : g = (fun p => g (sobInv_pl L z ε p)) ∘ sobInv_plInv L z ε := by
    funext y; simp [sobInv_pl_plInv L z hε0'.ne']
  rw [e]
  refine (hG.contDiffAt (isOpen_areaHDisc.mem_nhds ?_)).comp z
    ((sobInv_contDiff_plInv L z ε).contDiffAt.of_le (by simp))
  rw [hz]; exact areaHDisc_center

end Chart

/-! ## 2. On a surface -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`H^k_loc ⊂ C¹` on a surface** (`k ≥ 3`): on a surface whose charts map onto `ℝ²`, a
continuous map of class `IsHlocNear k` near `x` is `C¹` at `x`. -/
theorem NodalSurface.contMDiffAt_of_isHlocNear {m : ℕ} (X : NodalSurface m)
    (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ) {k : ℕ} (hk : 3 ≤ k)
    {u : X.S → E} (hu : Continuous u) {x : X.S} (h : X.IsHlocNear (E := E) k u x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u x := by
  have hs := sobInvHloc_of_isHlocNear X hX hu h
  have hcs : Continuous (extChartAt 𝓘(ℝ, E2) x).symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [hX] at this
    exact continuousOn_univ.1 this
  have hg := areaH_contDiffAt_of_sobInvAt sobInv_LE2 hk univ_mem
    (hu.comp hcs).continuousOn hs
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1
      ((u ∘ (extChartAt 𝓘(ℝ, E2) x).symm) ∘ extChartAt 𝓘(ℝ, E2) x) x :=
    hg.contMDiffAt.comp x contMDiffAt_extChartAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy
  simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E2) x).left_inv hy]

/-! ## 3. The glued maps of sections of class `H^{k,δ}` -/

open Neck

variable {k : ℕ} {δ : ℝ}

/-- **The glued map over `a ≠ 0` is `C¹`** for a section of class `H^{k,δ}`, `k ≥ 3`. -/
theorem areaH_contMDiff_u {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (q : E) {η : twoSpheres.S → E} (hη : SobInvSec k δ η) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (nodeSec_u β a q η) := by
  obtain ⟨-, -, hc, hH⟩ := (memoir_glued_regular_node_sob hβ q hη).2 a ha0 ha
  exact fun x => (nodeSa_surf a ha0 ha).contMDiffAt_of_isHlocNear S2_target hk hc (hH x)

/-- **The glued map over `a = 0` is `C¹`** for a section of class `H^{k,δ}`, `k ≥ 3`, that is
`C¹` at the nodal points. -/
theorem areaH_contMDiff_glued0 (hk : 3 ≤ k) (q : E) {η : twoSpheres.S → E}
    (hη : SobInvSec k δ η)
    (hnode : ∀ p ∈ twoSpheres.nodes, ∀ x ∈ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 η x) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (nodeU_glued0 (Equiv.refl E) q η) := by
  obtain ⟨hc, -, hH⟩ := sobInv_regular_zero hη q
  have e : nodeU_glued0 (Equiv.refl E) q η = fun z => q + η z := rfl
  intro x
  by_cases hx : ∀ p ∈ twoSpheres.nodes, x ∉ p
  · exact twoSpheres.contMDiffAt_of_isHlocNear twoSpheres_target hk hc (hH x hx)
  · push Not at hx
    obtain ⟨p, hp, hxp⟩ := hx
    rw [e]
    exact contMDiffAt_const.add (hnode p hp x hxp)

variable (om : SymplecticForm E E) (k) (hδ : δ < 2 * Real.pi)

/-- **The glued map over `a = 0`** for a section of class `H^{k,δ}`, `C¹` at the nodal points and
matching at the node, as a stable map on `twoSpheres` into `(E, ω)`, `ω` any symplectic form. -/
def areaHGlued0 (hk : 3 ≤ k) (q : E) {η : twoSpheres.S → E} (hη : SobInvSec k δ η)
    (hnode : ∀ p ∈ twoSpheres.nodes, ∀ x ∈ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 η x)
    (hm : η nodeU_x = η nodeU_y) : StableMap om 4 k δ where
  dom := twoSpheres
  u := nodeU_glued0 (Equiv.refl E) q η
  continuous := (sobInv_regular_zero hη q).1
  nodal := (sobInv_regular_zero hη q).2.1
  regular := (sobInv_regular_zero hη q).2.2
  matching z z' hz := by
    have hz : s(z, z') = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hz
    rw [nodeSec_glued0_eq]
    have hm' : η (Sum.inl (pt 2)) = η (Sum.inr (pt 2)) := hm
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hm']
    · simp [hm']
  area_nonneg z :=
    (twoSpheres.area_eq_zero_of_C1 om (areaH_contMDiff_glued0 hk q hη hnode) z).symm.le
  stable z h := absurd h (twoSpheres_not_unstable z)

/-- **The glued map over `a ≠ 0`** for a section of class `H^{k,δ}`, as a stable map on `S_a`
into `(E, ω)`, `ω` any symplectic form. -/
def areaHGluedSa {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (a : ℂ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (q : E) {η : twoSpheres.S → E} (hη : SobInvSec k δ η) :
    StableMap om 4 k δ where
  dom := nodeSa_surf a ha0 ha
  u := nodeSec_u β a q η
  continuous := ((memoir_glued_regular_node_sob hβ q hη).2 a ha0 ha).2.2.1
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular z _ := ((memoir_glued_regular_node_sob hβ q hη).2 a ha0 ha).2.2.2 z
  matching _ _ hz := absurd hz (Set.notMem_empty _)
  area_nonneg z := ((nodeSa_surf a ha0 ha).area_eq_zero_of_C1 om
    (areaH_contMDiff_u hβ hk ha0 ha q hη) z).symm.le
  stable z h := absurd h (nodeSa_not_unstable z)

/-- **The glued maps of the sections of class `H^{k,δ}` are stable maps** (Memoir Definitions
1.4, 3.9, at the nodal constant map `u ≡ q`, target `(E, ω)` with `ω` any symplectic form): for a
cut-off `β`, `k ≥ 3` and every `(a, η)` in the splicing core `K` with `η` of class `H^{k,δ}`
(`SobInvSec k δ`), and `C¹` at the nodal points when `a = 0`, there is a stable map of class
`(k, δ)` representing `α_{(a,η)}`; its area vanishes on every component. -/
theorem memoir_glued_stableMap_node_sob {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (q : E)
    {a : ℂ} {η : twoSpheres.S → E} (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β)
    (hη : SobInvSec k δ η)
    (hnode : a = 0 → ∀ p ∈ twoSpheres.nodes, ∀ x ∈ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 η x) :
    ∃ α : StableMap om 4 k δ, nodeSa_IsFam (Equiv.refl E) q β α a hK.1 η ∧
      ∀ x, α.dom.area om α.u x = 0 := by
  have hm : η nodeU_x = η nodeU_y := hK.2.1.2.2.2.2
  by_cases h0 : a = 0
  · refine ⟨areaHGlued0 k om hk q hη (hnode h0) hm, ?_,
      twoSpheres.area_eq_zero_of_C1 om (areaH_contMDiff_glued0 hk q hη (hnode h0))⟩
    unfold nodeSa_IsFam
    rw [dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨areaHGluedSa k om hβ hk a h0 hK.1 q hη, ?_,
      (nodeSa_surf a h0 hK.1).area_eq_zero_of_C1 om (areaH_contMDiff_u hβ hk h0 hK.1 q hη)⟩
    unfold nodeSa_IsFam
    rw [dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi hβ h0 hK.1 q η z⟩

include hδ in
/-- **The glued maps of smooth sections are stable maps into `(E, ω)` for every symplectic form
`ω`** (not only those with constant coefficients): `memoir_glued_stableMap_node` with the area
from `NodalSurface.area_eq_zero_of_C1`. -/
theorem memoir_glued_stableMap_node_any {β : ℝ → ℝ} (hβ : IsCutoff β) (q : E)
    {a : ℂ} {η : twoSpheres.S → E} (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β)
    (hη : NodeSecSmooth η) :
    ∃ α : StableMap om 4 k δ, nodeSa_IsFam (Equiv.refl E) q β α a hK.1 η ∧
      ∀ x, α.dom.area om α.u x = 0 := by
  have hm : η nodeU_x = η nodeU_y := hK.2.1.2.2.2.2
  by_cases h0 : a = 0
  · refine ⟨{ dom := twoSpheres
              u := nodeU_glued0 (Equiv.refl E) q η
              continuous := (nodeSec_regular_zero hη q k hδ).1
              nodal := (nodeSec_regular_zero hη q k hδ).2.1
              regular := fun z _ => (nodeSec_regular_zero hη q k hδ).2.2 z
              matching := fun z z' hz => by
                have hz : s(z, z') = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hz
                rw [nodeSec_glued0_eq]
                have hm' : η (Sum.inl (pt 2)) = η (Sum.inr (pt 2)) := hm
                rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [hm']
                · simp [hm']
              area_nonneg := fun z => (twoSpheres.area_eq_zero_of_C1 om
                ((nodeSec_contMDiff_zero hη q).of_le (by simp)) z).symm.le
              stable := fun z h => absurd h (twoSpheres_not_unstable z) }, ?_,
      twoSpheres.area_eq_zero_of_C1 om ((nodeSec_contMDiff_zero hη q).of_le (by simp))⟩
    unfold nodeSa_IsFam
    rw [dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨{ dom := nodeSa_surf a h0 hK.1
              u := nodeSec_u β a q η
              continuous := (nodeSec_contMDiff_u hβ h0 hK.1 q hη).continuous
              nodal := fun p hp => absurd hp (Set.notMem_empty p)
              regular := fun z _ => ((memoir_glued_regular_node hβ q hη k hδ).2 a h0 hK.1).2.2.2 z
              matching := fun _ _ hz => absurd hz (Set.notMem_empty _)
              area_nonneg := fun z => ((nodeSa_surf a h0 hK.1).area_eq_zero_of_C1 om
                ((nodeSec_contMDiff_u hβ h0 hK.1 q hη).of_le (by simp)) z).symm.le
              stable := fun z h => absurd h (nodeSa_not_unstable z) }, ?_,
      (nodeSa_surf a h0 hK.1).area_eq_zero_of_C1 om
        ((nodeSec_contMDiff_u hβ h0 hK.1 q hη).of_le (by simp))⟩
    unfold nodeSa_IsFam
    rw [dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi hβ h0 hK.1 q η z⟩

end GWMemoir
