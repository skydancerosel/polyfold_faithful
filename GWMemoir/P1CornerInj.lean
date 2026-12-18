import GWMemoir.P1CornerInjSec
import GWMemoir.P1NBridgeOne

/-!
# The object map of the corner charts is injective

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Theorem 2.49 (p. 50) and Definition 3.9 (p. 70), for the corner charts of `M̄₀,₃(ℙ¹, 1)` on
the chain `chain3` (`GWMemoir.P1CornerObjMap`): two points `q = ((a₁, a₂), x)`,
`q' = ((a₁, a₂), x')` of the chart with the same gluing parameters and equal maps are equal.

Let `C : NTChart chain3 ntCentre3` be a chart with `C.L = p1NLoc` whose necks start at `s₀ = 1`,
and let `x`, `x'` lie in the splicing core over `(a₁, a₂)` (`π_a x = x`, `π_a x' = x'`,
`‖(a₁, a₂)‖ < a₁(C)`; with `‖x‖ < r` this is the set `ntO`).

* Over `a₁ = a₂ = 0` the map `M_κ ∘ exp_{c.fold}(η_x)` determines `η_x`, hence `x`
  (`p1ci_map00_inj`).
* Over a glued node the glued maps give equal readings (`GWMemoir.P1CornerInjSec`): `η_x = η_{x'}`
  off the discs `|χ| ≤ e^{-2π}` at the ends of the glued nodes, and equal glued sections
  `nodeSec_G β aⱼ ζⱼ` on the image of `Z_{aⱼ}`; the latter give `η_x = η_{x'}` on the caps of
  the node (`p1ci_eqOn_caps0`, `p1ci_eqOn_caps1`, from `ntpc_coord`), which contain the discs.

## Main statements

* **`p1ci_inj10`**, **`p1ci_inj01`**, **`p1ci_inj11`**: equal maps of type `10`, `01`, `11`
  imply `x = x'`;
* **`p1c_inj`**: for `q, q' ∈ p1coO C r` in the splicing core with equal gluing parameters,
  `HEq (p1CObj q).u (p1CObj q').u` implies `q = q'`;
* **`p1ci_witness`**: a chart with `s₀ = 1`, `C.L = p1NLoc`, `C.δ = nodeWeights` and a radius
  `P1coRad C κ r` for every `κ`; `p1ci_core_zero`: the points `((a₁, a₂), 0)` lie in the
  splicing core for every `(a₁, a₂)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3)

/-! ## 1. The three glued types -/

section Types

variable {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) {x x' : (ntEuSc C) 0}
  (hx : ntProj C hβ (p1ccrPar a) x = x) (hx' : ntProj C hβ (p1ccrPar a) x' = x')

include h1 hL ha hx hx'

/-- **Type `10`: the map determines the point**: for `x`, `x'` in the splicing core over
`(a₁, a₂)`, `a₁ ≠ 0`, equal maps `p1CMapE10` imply `x = x'`. -/
theorem p1ci_inj10 (ha0₁ : a.1 ≠ 0) (h : p1CMapE10 C κ β a.1 x = p1CMapE10 C κ β a.1 x') :
    x = x' := by
  unfold p1CMapE10 at h
  rw [hL] at h
  obtain ⟨hN, hAB, hC⟩ := p1ci_sec10 κ hβ ha0₁ (p1ci_half₁ C ha) h
  have hcap := p1ci_eqOn_caps0 C h1 hβ ha ha0₁ hx hx' fun p hp => hN p hp.1
  refine p1ci_eta_inj C (funext fun y => ?_)
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := 2) y
  fin_cases v
  · by_cases hz : nodeSa_disc z
    · exact hcap (p1ci_caps0 C h1 hz).1
    · exact (hAB z hz).1
  · by_cases hz : nodeSa_disc z
    · exact hcap (p1ci_caps0 C h1 hz).2
    · exact (hAB z hz).2
  · exact hC z

/-- **Type `01`: the map determines the point**: for `x`, `x'` in the splicing core over
`(a₁, a₂)`, `a₂ ≠ 0`, equal maps `p1CMapE01` imply `x = x'`. -/
theorem p1ci_inj01 (ha0₂ : a.2 ≠ 0) (h : p1CMapE01 C κ β a.2 x = p1CMapE01 C κ β a.2 x') :
    x = x' := by
  unfold p1CMapE01 at h
  rw [hL] at h
  obtain ⟨hN, hA, hBC⟩ := p1ci_sec01 κ hβ ha0₂ (p1ci_half₂ C ha) h
  have hcap := p1ci_eqOn_caps1 C h1 hβ ha ha0₂ hx hx' fun p _ => hN _
  refine p1ci_eta_inj C (funext fun y => ?_)
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := 2) y
  fin_cases v
  · exact hA z
  · by_cases hz : nodeSa_disc (rotS ntFlip z)
    · have e := hcap (p1ci_caps1 C h1 hz).1
      rwa [p1cg_flip_flip] at e
    · have e := (hBC _ hz).1
      rwa [p1cg_flip_flip] at e
  · by_cases hz : nodeSa_disc z
    · exact hcap (p1ci_caps1 C h1 hz).2
    · exact (hBC z hz).2

/-- **Type `11`: the map determines the point**: for `x`, `x'` in the splicing core over
`(a₁, a₂)`, `a₁, a₂ ≠ 0`, equal maps `p1CMapE11` imply `x = x'`. -/
theorem p1ci_inj11 (ha0₁ : a.1 ≠ 0) (ha0₂ : a.2 ≠ 0)
    (h : p1CMapE11 C κ β a.1 a.2 x = p1CMapE11 C κ β a.1 a.2 x') : x = x' := by
  unfold p1CMapE11 at h
  rw [hL] at h
  obtain ⟨hN1, hN2, hA, hB, hC⟩ :=
    p1ci_sec11 κ hβ ha0₁ (p1ci_half₁ C ha) ha0₂ (p1ci_half₂ C ha) h
  have hcap0 := p1ci_eqOn_caps0 C h1 hβ ha ha0₁ hx hx' hN1
  have hcap1 := p1ci_eqOn_caps1 C h1 hβ ha ha0₂ hx hx' fun p hp => hN2 p hp.1
  refine p1ci_eta_inj C (funext fun y => ?_)
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := 2) y
  fin_cases v
  · by_cases hz : nodeSa_disc z
    · exact hcap0 (p1ci_caps0 C h1 hz).1
    · exact hA z hz
  · by_cases hz : nodeSa_disc z
    · exact hcap0 (p1ci_caps0 C h1 hz).2
    · by_cases hr : nodeSa_disc (rotS ntFlip z)
      · have e := hcap1 (p1ci_caps1 C h1 hr).1
        rwa [p1cg_flip_flip] at e
      · exact hB z hz hr
  · by_cases hz : nodeSa_disc z
    · exact hcap1 (p1ci_caps1 C h1 hz).2
    · exact hC z hz

end Types

/-! ## 2. The object map -/

section Obj

variable {r : ℝ} (hR : P1coRad C κ r)

lemma p1ci_heq00 (q : p1coO C r) (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    HEq (p1CObj hR hβ q).u (p1CMapE00 C κ q.1.2) := by
  rw [p1CObj_of_00 hR hβ q h₁ h₂]
  exact HEq.rfl

lemma p1ci_heq01 (q : p1coO C r) (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) :
    HEq (p1CObj hR hβ q).u (p1CMapE01 C κ β q.1.1.2 q.1.2) := by
  rw [p1CObj_of_01 hR hβ q h₁ h₂]
  exact HEq.rfl

lemma p1ci_heq10 (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0) :
    HEq (p1CObj hR hβ q).u (p1CMapE10 C κ β q.1.1.1 q.1.2) := by
  rw [p1CObj_of_10 hR hβ q h₁ h₂]
  exact HEq.rfl

lemma p1ci_heq11 (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    HEq (p1CObj hR hβ q).u (p1CMapE11 C κ β q.1.1.1 q.1.1.2 q.1.2) := by
  rw [p1CObj_of_11 hR hβ q h₁ h₂]
  exact HEq.rfl

include h1 hL

/-- **Proposition 3.12 at the corner charts, injectivity**: let `q, q' ∈ p1coO C r` lie in the
splicing core (`π_{a} x = x` for `q = (a, x)`, `‖a‖ < a₁(C)`), with equal gluing parameters
`(a₁, a₂)`, and let the maps of the objects `p1CObj q`, `p1CObj q'` agree on their common
domain.  Then `q = q'`. -/
theorem p1c_inj (q q' : p1coO C r) (hA1 : ‖q.1.1‖ < ntSpA1 C)
    (hq : ntProj C hβ (p1ccrPar q.1.1) q.1.2 = q.1.2)
    (hq' : ntProj C hβ (p1ccrPar q'.1.1) q'.1.2 = q'.1.2) (ha : q.1.1 = q'.1.1)
    (hu : HEq (p1CObj hR hβ q).u (p1CObj hR hβ q').u) : q = q' := by
  have hq'' : ntProj C hβ (p1ccrPar q.1.1) q'.1.2 = q'.1.2 := by rw [ha]; exact hq'
  have ha₁ : q'.1.1.1 = q.1.1.1 := by rw [ha]
  have ha₂ : q'.1.1.2 = q.1.1.2 := by rw [ha]
  suffices hx : q.1.2 = q'.1.2 from Subtype.ext (Prod.ext ha hx)
  by_cases h₁ : q.1.1.1 = 0
  · have h₁' : q'.1.1.1 = 0 := ha₁.trans h₁
    by_cases h₂ : q.1.1.2 = 0
    · have h₂' : q'.1.1.2 = 0 := ha₂.trans h₂
      have e := eq_of_heq (((p1ci_heq00 C hβ κ hR q h₁ h₂).symm.trans hu).trans
        (p1ci_heq00 C hβ κ hR q' h₁' h₂'))
      exact p1ci_map00_inj C hL κ e
    · have h₂' : q'.1.1.2 ≠ 0 := ha₂ ▸ h₂
      have e := eq_of_heq (((p1ci_heq01 C hβ κ hR q h₁ h₂).symm.trans hu).trans
        (p1ci_heq01 C hβ κ hR q' h₁' h₂'))
      rw [ha₂] at e
      exact p1ci_inj01 C h1 hL hβ κ hA1 hq hq'' h₂ e
  · have h₁' : q'.1.1.1 ≠ 0 := ha₁ ▸ h₁
    by_cases h₂ : q.1.1.2 = 0
    · have h₂' : q'.1.1.2 = 0 := ha₂.trans h₂
      have e := eq_of_heq (((p1ci_heq10 C hβ κ hR q h₁ h₂).symm.trans hu).trans
        (p1ci_heq10 C hβ κ hR q' h₁' h₂'))
      rw [ha₁] at e
      exact p1ci_inj10 C h1 hL hβ κ hA1 hq hq'' h₁ e
    · have h₂' : q'.1.1.2 ≠ 0 := ha₂ ▸ h₂
      have e := eq_of_heq (((p1ci_heq11 C hβ κ hR q h₁ h₂).symm.trans hu).trans
        (p1ci_heq11 C hβ κ hR q' h₁' h₂'))
      rw [ha₁, ha₂] at e
      exact p1ci_inj11 C h1 hL hβ κ hA1 hq hq'' h₁ h₂ e

end Obj

/-! ## 3. Witnesses -/

/-- **The points `((a₁, a₂), 0)` lie in the splicing core** for every `(a₁, a₂)`: with
`‖(a₁, a₂)‖ < min (1/2) a₁(C)` and `r > 0` they satisfy the hypotheses of `p1c_inj`, for every
type. -/
theorem p1ci_core_zero (a : ℂ × ℂ) : ntProj C hβ (p1ccrPar a) 0 = 0 := map_zero _

/-- **Witness**: a chart on the chain whose necks start at `s₀ = 1`, with the local addition
`p1NLoc`, the weights `nodeWeights`, and a radius `P1coRad C κ r` for every Möbius map `M_κ`;
`p1c_inj` applies to it with the standard cut-off. -/
theorem p1ci_witness :
    ∃ C : NTChart chain3 ntCentre3, (∀ j, C.A.s0 j = 1) ∧ C.L = p1NLoc ∧
      C.δ = nodeWeights ∧ ∀ κ : p1Conf3, ∃ r, P1coRad C κ r := by
  have H : ∃ C : NTChart chain3 ntCentre3, (∀ j, C.A.s0 j = 1) ∧ NeckSmooth C.A ∧
      C.L = p1NLoc ∧ C.ρ = 1 ∧ C.δ = nodeWeights ∧ ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e :=
    p1nb_exists_chart chain3 {0} _ ntSig3 ntSig3_inj
      (fun l => by simp [ntSig3, NTSph.proj_comp])
      (fun l vb => nt_comp_not_mem_ntCap (by
        rw [nt_pt_coe2 (fun h => absurd h (Fin.castSucc_ne_last l)), abs_zero]; norm_num) vb)
  obtain ⟨C, h1, -, hL, -, hδ, -⟩ := H
  exact ⟨C, h1, hL, hδ, p1co_exists_rad C hL⟩

end GWMemoir
