import GWMemoir.P1BunN3Pt
import GWMemoir.P1BunN3Fam
import GWMemoir.NTFillGMain
import GWMemoir.P1OrNChart

/-!
# The bundle of `(0,1)`-forms along the glued map over a tree chart, and the Cauchy–Riemann
section in its filled version `f′`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (the bundle and the
Cauchy–Riemann section over a chart with gluing parameters, the filled version (4.4)–(4.6),
(4.18), Propositions 4.7, 4.23, 4.25, pp. 101–121), read through the 2021 book, Definitions
2.6.1–2.6.6, 3.1.4 and 3.1.16, for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, on a chart
`C : NTChart T c` on a tree of round spheres (`sphTree2`: the ghost-bubble chart `N_s`, one
node; `chain3`: two nodes).

## The base

* `p1b3Spl C`: the splicing `(π, E_c, {‖a‖ < a₂})` of `GWMemoir.ntSplicing` (cut-off
  `stdCutoff`) over the smaller ball `a₂ = min(a₁, ntA0 C)` (`p1b3A`), so that the parameters
  lie in the disc of the forms family;
* `p1b3O C r = K^S ∩ {‖η‖ < r}`, **`p1b3_isScRetract`**, `p1b3O0`; `p1b3_scale`: stable under
  the contraction of `GWMemoir.P1OrNCon`;
* `p1b3DB`: the base retraction `(a, η) ↦ (a, π_a η)` of
  `{‖a‖ < a₂, ‖π_a η‖ < r, ‖η‖ < ntIdxRad}` onto `O` (`p1b3Base`), for the forms family
  `ρ_a = p1b3Fam C` of `GWMemoir.P1BunN3Fam`.

## The bundle and the section

The bundle is `p1bgBundle` with fibre `ρ_a(F_c)` over `(a, η)`: the forms along the glued map.
The section is `(a, η) ↦ ((a, η), f′(a, η))`, `f′ = ntFillG C hcap e` the filled section of
`GWMemoir.NTFillG`, which is its own filled version in every re-centred chart.

* `P1B3InFib C hcap e r`: at every point of `O` and every node `j` with `aⱼ ≠ 0`, the node reading
  of `f′(a, η)` has `Θ⁽ʲ⁾_{aⱼ}`-part `0` (so `f′(a, η)` lies in the fibre, **`p1b3_hgK`**);
* **`p1b3_h47`**: Proposition 4.7 for `f′` on the domain of the base retraction, from step 7
  (`NTFinMainOf`, `GWMemoir.nt_mainG`);
* **`p1b3_tree_isScFredholmSectionTame`**: with `P1B3InFib` and the named inputs `P1B3Inputs` of
  `GWMemoir.P1BunN3Pt` for `f′`, the section is sc-Fredholm with tame germs;
* **`p1b3_tree_exists_sectionOr`**: every orientation of the linearization at the centre extends
  to an orientation of the section (`p1bg_exists_sectionOr`);
* **`p1b3_sphTree2`**, **`p1b3_chain3`**: the statements on the charts of `nt_mainG_sphTree2` and
  `nt_mainG_chain3`, for every smooth point `e`.

## What the named inputs are

On the stratum `a = 0` the filler condition holds (`GWMemoir.p1b3_filler_of_fst_eq_zero`); the
named inputs for `f′` are:

* `P1B3InFib`: the memoir's statement that over the core the filled section is the section
  ((1) of Definition 3.1.4).  `GWMemoir.nt_fillG_anti_core` gives on `(1, R − 1) × S¹` that the
  hat anti-gluing part of the node reading of `f′(a, η)` is `−⊖̂_{aⱼ}(K₂ⱼ η + D eⱼ)`; what is
  left is the support of `K₂ⱼ η + D eⱼ` away from the middle of the neck and the ends `[0, 1]`,
  `[R − 1, R]`;
* `P1B3Inputs.fixed`: (2) of Definition 3.1.4, the analogue for `f′` of
  `GWMemoir.mem_saO_of_rho` (Proposition 4.15 on the anti-glued cylinder);
* `P1B3Inputs.filler` at `aⱼ ≠ 0`: the anti-gluing Cauchy–Riemann operator on the anti-glued
  cylinder is an isomorphism from `ker π_a` onto `ker ρ_a` (the memoir's argument for (3));
  injectivity is the estimate `GWMemoir.glKE_anti_filled` in the constant-map model, the
  surjectivity is not formalized;
* `P1B3Inputs.coord`: Propositions 4.7, 4.23, 4.25 for `f′` in the chart re-centred at a smooth
  point `e ≠ 0`; `GWMemoir.nt_mainG` gives them at the centre.

`GWMemoir.p1b3_taut_inputs` shows that `P1B3Inputs` can be met (tautological section).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff)

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "EU" => ntEuSc C
local notation "VV" => Fin T.k → ℂ

/-! ## 1. The splicing over the smaller ball and the retract `O` -/

section Base

/-- The radius `a₂ = min(a₁, ntA0 C)` of the parameters. -/
def p1b3A : ℝ := min (ntSpA1 C) (ntA0 C)

lemma p1b3A_pos : 0 < p1b3A C := lt_min (ntSpA1_pos C) (ntA0_pos C)

lemma p1b3_parU : ({a : (ScBanach.const VV) 0 | ‖a‖ < p1b3A C} ×ˢ (univ : Set (EU 0))) =
    parU VV EU (p1b3A C) := by
  ext p; simp [parU]

/-- **The splicing of the tree chart over the ball `‖a‖ < a₂`.** -/
def p1b3Spl : ScSplicing (ScBanach.const VV) EU univ where
  V := {a | ‖a‖ < p1b3A C}
  proj := ntProj C isCutoff_stdCutoff
  relOpen := ⟨isPartialQuadrant_univ _, {a | ‖a‖ < p1b3A C},
    isOpen_lt continuous_norm continuous_const, (inter_univ _).symm⟩
  idem a ha := ntProj_idem C isCutoff_stdCutoff (lt_of_lt_of_le ha (min_le_left _ _))
  isScSmooth := by
    rw [p1b3_parU]
    exact (ntProj_isScSmooth C isCutoff_stdCutoff).of_subset isScDomain_parU
      fun p (hp : ‖p.1‖ < p1b3A C) => (lt_of_lt_of_le hp (min_le_left _ _) : ‖p.1‖ < ntSpA1 C)

lemma p1b3Spl_proj_zero (η : EU 0) : (p1b3Spl C).proj 0 η = η :=
  ntProj_zero C isCutoff_stdCutoff η

/-- **The set `O`** `= {(a, η) | ‖a‖ < a₂, π_a η = η, ‖η‖ < r}`. -/
def p1b3O (r : ℝ) : Set ((parDom VV EU) 0) := (p1b3Spl C).core ∩ {x | ‖x.2‖ < r}

/-- **`O` is an sc-smooth retract.** -/
theorem p1b3_isScRetract (r : ℝ) : IsScRetract (parDom VV EU) (univ ×ˢ univ) (p1b3O C r) :=
  proposition_2_3_1_one (p1b3Spl C).isScRetract_core
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

/-- The centre `(0, 0)` of `O`. -/
def p1b3O0 {r : ℝ} (hr : 0 < r) : p1b3O C r :=
  ⟨0, ⟨⟨by change ‖(0 : VV)‖ < p1b3A C; rw [norm_zero]; exact p1b3A_pos C, map_zero _⟩,
    by change ‖(0 : EU 0)‖ < r; rw [norm_zero]; exact hr⟩⟩

/-- **`O` is stable under the contraction** of `GWMemoir.P1OrNCon`. -/
theorem p1b3_scale (r : ℝ) : P1onScaleStable (p1b3O C r) := by
  intro q hq s u hs0 hs1 hu0 hu1 hor
  obtain ⟨⟨ha, hp⟩, hx⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (p1on_norm_smul_le hs0 hs1 q.1).trans_lt ha
  · change ntProj C isCutoff_stdCutoff (s • q.1) (u • q.2) = u • q.2
    exact p1on_proj_scale (fun a => (ntProj C isCutoff_stdCutoff a : _ →ₗ[ℝ] _)) q.1 (s • q.1)
      q.2 hp u (hor.imp id fun h => by rw [h, one_smul])
  · exact (p1on_norm_smul_le hu0 hu1 q.2).trans_lt hx

lemma p1b3_hSr : ∀ a, a ∈ (p1b3Spl C).V → ‖a‖ < (p1b3Fam C).r := fun _ ha =>
  lt_of_lt_of_le ha (min_le_right _ _)

variable (hcap : NTNodeDiscs c) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)

/-- **The base retraction** `(a, η) ↦ (a, π_a η)` of `{‖a‖ < a₂, ‖π_a η‖ < r, ‖η‖ < ntIdxRad}`
onto `O`, for the forms family `ρ_a`. -/
abbrev p1b3DB : P1BgBase (p1b3O C r) (p1b3Fam C) :=
  p1b3Base (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)

/-- The domain of the base retraction lies in the domain `ppDom` of step 7. -/
lemma p1b3_U_sub : (p1b3DB C hcap hrR).r.U ⊆
    ppDom VV EU (ntA0 C) {x : EU 0 | ‖x‖ < ntIdxRad C hcap} := fun p hp =>
  ⟨(lt_of_lt_of_le hp.1 (min_le_right _ _) : ‖p.1‖ < ntA0 C), hp.2.2⟩

end Base

/-! ## 2. The Cauchy–Riemann section `f′` -/

section Section

variable (hcap : NTNodeDiscs c)
  (e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0) (r : ℝ)

/-- **The filled section lies in the fibre over the core**: at every point of `O` and every node
`j` with `aⱼ ≠ 0`, the node reading of `f′(a, η)` has `Θ⁽ʲ⁾_{aⱼ}`-part `0`. -/
def P1B3InFib : Prop :=
  ∀ x ∈ p1b3O C r, ∀ j, x.1 j ≠ 0 →
    ntIdxTh C j (x.1 j) (ntRegQ₂ C j 0 (ntFillG C hcap e x)) = 0

variable {hcap e r}

/-- **`ρ_a f′(a, η) = f′(a, η)` on `O`**, from `P1B3InFib`. -/
theorem p1b3_hgK (hF : P1B3InFib C hcap e r) :
    ∀ x ∈ p1b3O C r, (p1b3Fam C).P x.1 0 (ntFillG C hcap e x) = ntFillG C hcap e x :=
  fun x hx => p1b3Rho_eq_self_of C x.1 _ (hF x hx)

/-- `P1B3InFib` is a condition at the nodes with `aⱼ ≠ 0` only: on the stratum `a = 0` it is
empty. -/
lemma p1b3_inFib_stratum (x : (parDom VV EU) 0) (hx : x.1 = 0) (j : Fin T.k) :
    ¬ x.1 j ≠ 0 := fun h => h (by rw [hx]; rfl)

/-- **A witness for the form of `P1B3InFib`**: for every map `g` into the forms of the chart, the
map `x ↦ ρ_{x.1}(g x)` has node readings with `Θ⁽ʲ⁾_{aⱼ}`-part `0` at every node. -/
lemma p1b3_inFib_witness (g : (parDom VV EU) 0 → (ntFib C) 0) (x : (parDom VV EU) 0)
    (j : Fin T.k) : ntIdxTh C j (x.1 j) (ntRegQ₂ C j 0 (p1b3Rho C x.1 0 (g x))) = 0 :=
  (p1b3Rho_eq_self_iff C x.1 _).1 (p1b3Rho_idem C x.1 (g x)) j

variable {n : ℤ} {dk dK : ℕ} (hrR : r ≤ ntIdxRad C hcap)

/-- **Proposition 4.7 for `f′` on the domain of the base retraction**, from the conclusions of
step 7. -/
theorem p1b3_h47 (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    Prop_4_7 (p1b3DB C hcap hrR).r.U (ntFillG C hcap e) := by
  obtain ⟨-, ⟨-, h47, -⟩, -⟩ := hmain
  exact h47.of_subset (p1b3DB C hcap hrR).r.isScDomain (p1b3_U_sub C hcap hrR)

variable (hr : 0 < r)

/-- **The Cauchy–Riemann section over a tree chart is sc-Fredholm with tame germs**: the section
`(a, η) ↦ ((a, η), f′(a, η))` of the bundle with fibres `ρ_a(F_c)` over `O`, given `P1B3InFib`
and the named inputs `P1B3Inputs` for `f′`. -/
theorem p1b3_tree_isScFredholmSectionTame
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) (hF : P1B3InFib C hcap e r)
    (hin : P1B3Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
      (ntFillG C hcap e)) :
    (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr) (p1b3DB C hcap hrR)).IsScFredholmSection
        (p1bgSec (p1b3_hgK C hF)) ∧
      (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
        (p1b3DB C hcap hrR)).IsScFredholmSectionTame (p1bgSec (p1b3_hgK C hF)) :=
  p1b3_isScFredholmSectionTame hrR (fun _ => Iff.rfl) (p1b3_hSr C) (p1b3_isScRetract C r)
    (p1b3O0 C hr) (p1b3_hgK C hF) (p1b3Spl_proj_zero C) (p1b3_h47 C hrR hmain) hin

/-- **`P1BgPoint` at every smooth point of `O`** for `f′`, from the named inputs. -/
theorem p1b3_tree_point
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK)
    (hin : P1B3Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
      (ntFillG C hcap e)) :
    ∀ x ∈ p1b3O C r, x ∈ (parDom VV EU).smooth →
      P1BgPoint (p1b3DB C hcap hrR) (ntFillG C hcap e) x :=
  p1b3_point hrR (fun _ => Iff.rfl) (p1b3_hSr C) (p1b3Spl_proj_zero C)
    (p1b3_h47 C hrR hmain).1 hin

/-- **Orientations of the Cauchy–Riemann section over a tree chart**: every orientation of the
linearization at the centre extends to an orientation of the section. -/
theorem p1b3_tree_exists_sectionOr
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) (hF : P1B3InFib C hcap e r)
    (hin : P1B3Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
      (ntFillG C hcap e))
    (a : Orx (p1bgSec (p1b3_hgK C hF))
      (p1bg_isScFredholmSectionTame (p1b3_isScRetract C r) (p1b3O0 C hr) (p1b3DB C hcap hrR)
        (p1b3_hgK C hF) (p1b3_h47 C hrR hmain)
        (p1b3_tree_point C hrR hmain hin)).2.toIsScFredholmSection
      (ULift.up (p1b3O0 C hr))
      (p1on_up_mem_smoothSet (p1b3_isScRetract C r) (p1b3O0 C hr) rfl)) :
    ∃ o : ∀ y (hy : y ∈ (saUPolyR (p1b3_isScRetract C r) (p1b3O0 C hr)).smoothSet),
        Orx (p1bgSec (p1b3_hgK C hF))
          (p1bg_isScFredholmSectionTame (p1b3_isScRetract C r) (p1b3O0 C hr) (p1b3DB C hcap hrR)
            (p1b3_hgK C hF) (p1b3_h47 C hrR hmain)
            (p1b3_tree_point C hrR hmain hin)).2.toIsScFredholmSection y hy,
      P1onIsSectionOr (p1bg_isScFredholmSectionTame (p1b3_isScRetract C r) (p1b3O0 C hr)
          (p1b3DB C hcap hrR) (p1b3_hgK C hF) (p1b3_h47 C hrR hmain)
          (p1b3_tree_point C hrR hmain hin)).2 o ∧
        o (ULift.up (p1b3O0 C hr))
          (p1on_up_mem_smoothSet (p1b3_isScRetract C r) (p1b3O0 C hr) rfl) = a :=
  p1bg_exists_sectionOr (p1b3_isScRetract C r) (p1b3O0 C hr) (p1b3DB C hcap hrR) (p1b3_hgK C hF)
    (quadDominated_ntEuSc C) (p1b3_scale C r) rfl (p1b3_h47 C hrR hmain)
    (p1b3_tree_point C hrR hmain hin) a

end Section

/-! ## 3. The charts of `sphTree2` and `chain3` -/

/-- **The ghost-bubble chart `N_s` (`sphTree2`, one node)**: on the chart of
`nt_mainG_sphTree2`, for every smooth point `e` and every `0 < r ≤ ntIdxRad`, given `P1B3InFib`
and the named inputs `P1B3Inputs` for `f′`, the Cauchy–Riemann section of the bundle with
fibres `ρ_a(F_c)` is sc-Fredholm with tame germs. -/
theorem p1b3_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        ∀ {r : ℝ} (hr : 0 < r) (hrR : r ≤ ntIdxRad C ntNodeDiscs_centre2)
          (hF : P1B3InFib C ntNodeDiscs_centre2 e r),
          P1B3Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
            (ntFillG C ntNodeDiscs_centre2 e) →
          (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre2 hrR)).IsScFredholmSection (p1bgSec (p1b3_hgK C hF)) ∧
            (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre2 hrR)).IsScFredholmSectionTame
                (p1bgSec (p1b3_hgK C hF)) := by
  obtain ⟨C, hN, hL, -, -, -, hmain⟩ := nt_mainG_sphTree2
  exact ⟨C, hN, hL, fun he _ hr hrR hF hin =>
    p1b3_tree_isScFredholmSectionTame C hrR hr (hmain he) hF hin⟩

/-- **The chart of `chain3` (two nodes)**: the same statement. -/
theorem p1b3_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      ∀ {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        ∀ {r : ℝ} (hr : 0 < r) (hrR : r ≤ ntIdxRad C ntNodeDiscs_centre3)
          (hF : P1B3InFib C ntNodeDiscs_centre3 e r),
          P1B3Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
            (ntFillG C ntNodeDiscs_centre3 e) →
          (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre3 hrR)).IsScFredholmSection (p1bgSec (p1b3_hgK C hF)) ∧
            (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre3 hrR)).IsScFredholmSectionTame
                (p1bgSec (p1b3_hgK C hF)) := by
  obtain ⟨C, hN, hL, -, -, -, hmain⟩ := nt_mainG_chain3
  exact ⟨C, hN, hL, fun he _ hr hrR hF hin =>
    p1b3_tree_isScFredholmSectionTame C hrR hr (hmain he) hF hin⟩

end GWMemoir
