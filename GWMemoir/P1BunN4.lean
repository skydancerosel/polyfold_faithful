import GWMemoir.P1BunN4Coord

/-!
# The Cauchy–Riemann section over a ghost-bubble chart is sc-Fredholm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4, Propositions 4.7,
4.8, 4.15, 4.23, 4.25 (pp. 102–121), read through the 2021 book, Definitions 3.1.4 and 3.1.16,
for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, on a chart `C : NTChart T c` on a tree of round
spheres: the bundle with fibres `ρ_a(F_c)` over the splicing core `O` (`p1b3Fam C`) and the
section `(a, η) ↦ ((a, η), f′(a, η))` with `f′ = ntFillG C hcap e`.

All named inputs of `GWMemoir.p1b3_tree_isScFredholmSectionTame` are discharged:

* `P1B3InFib` (`GWMemoir.p1b4_inFib`, under `NTCapBall` and `NTDeNear C e 1`);
* `fixed` (`GWMemoir.p1b4_fixed`, same hypotheses);
* `filler` (`GWMemoir.p1b4_filler`, under `NTCapBall`);
* `coord` (`GWMemoir.p1b4_coord`, for smooth `eⱼ` from the conclusions of step 7).

## Main results

* `p1b4_tree_inputs`: `P1B4Inputs` for `f′` from `NTCapBall`, smooth `eⱼ` and `NTFinMainOf`;
* **`p1b4_tree_fredholm`**: the section is sc-Fredholm with tame germs, under `NTCapBall`,
  `NTDeNear C e 1` and `NTFinMainOf`;
* **`p1b4_sphTree2_fredholm`** (one node), **`p1b4_chain3_fredholm`** (two nodes): on the charts
  of `GWMemoir.nt_mainG_sphTree2`, `GWMemoir.nt_mainG_chain3`, for every smooth `e` with
  `NTDeNear C e 1` (e.g. `e = 0`, `GWMemoir.p1b4_deNear_zero`) and every `0 < r ≤ ntIdxRad`,
  `f′` lies in the fibre over the core and the section is sc-Fredholm with tame germs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function
open Polyfold

noncomputable section

namespace GWMemoir

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)

variable (hcap : NTNodeDiscs c) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap) (hr : 0 < r)
  {n : ℤ} {dk dK : ℕ}

/-- **`P1B4Inputs` for `f′`**: the filler at every smooth point of `O` (Proposition 4.15) and
Propositions 4.7, 4.23, 4.25 in the re-centred charts, under `NTCapBall`, for smooth `eⱼ` and
the conclusions of step 7. -/
theorem p1b4_tree_inputs (hb : NTCapBall C (ntPtdRad C hcap)) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    P1B4Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
      (ntFillG C hcap e) :=
  ⟨fun _ hyO hys _ => p1b4_filler C hcap hrR hb (p1b3_h47 C hrR hmain).1 hyO hys,
    p1b4_coord C hcap hrR he hmain⟩

/-- **The Cauchy–Riemann section over a tree chart is sc-Fredholm with tame germs**, under
`NTCapBall`, `NTDeNear C e 1`, smooth `eⱼ` and the conclusions of step 7. -/
theorem p1b4_tree_fredholm (hb : NTCapBall C (ntPtdRad C hcap)) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (hDe : NTDeNear C e 1)
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr) (p1b3DB C hcap hrR)).IsScFredholmSection
        (p1bgSec (p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR))) ∧
      (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
        (p1b3DB C hcap hrR)).IsScFredholmSectionTame
          (p1bgSec (p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR))) :=
  p1b4_tree_isScFredholmSectionTame C hcap hrR hr hb hDe hmain
    (p1b4_tree_inputs C hcap hrR hb he hmain)

end Tree

/-- **The ghost-bubble chart `N_s` (`sphTree2`, one node)**: on the chart of
`nt_mainG_sphTree2`, for every smooth point `e` with `NTDeNear C e 1` (e.g. `e = 0`) and every
`0 < r ≤ ntIdxRad`, `f′` lies in the fibre over the core and the Cauchy–Riemann section of the
bundle with fibres `ρ_a(F_c)` over `O` is sc-Fredholm with tame germs. -/
theorem p1b4_sphTree2_fredholm :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      NTCapBall C (ntPtdRad C ntNodeDiscs_centre2) ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTDeNear C e 1 →
        ∀ {r : ℝ} (hr : 0 < r) (hrR : r ≤ ntIdxRad C ntNodeDiscs_centre2),
          ∃ hF : P1B3InFib C ntNodeDiscs_centre2 e r,
          (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre2 hrR)).IsScFredholmSection (p1bgSec (p1b3_hgK C hF)) ∧
            (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre2 hrR)).IsScFredholmSectionTame
                (p1bgSec (p1b3_hgK C hF)) := by
  obtain ⟨C, hN, hL, -, -, -, hmain⟩ := nt_mainG_sphTree2
  have hb := ntCapBall_p1NLoc C hL (ntPtdRad C ntNodeDiscs_centre2)
  exact ⟨C, hN, hL, hb, fun he hDe _ hr hrR =>
    ⟨p1b4_inFib C _ hb hDe hrR, p1b4_tree_fredholm C _ hrR hr hb he hDe (hmain he)⟩⟩

/-- **The chart of `chain3` (two nodes)**: the same statement. -/
theorem p1b4_chain3_fredholm :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      NTCapBall C (ntPtdRad C ntNodeDiscs_centre3) ∧
      ∀ {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTDeNear C e 1 →
        ∀ {r : ℝ} (hr : 0 < r) (hrR : r ≤ ntIdxRad C ntNodeDiscs_centre3),
          ∃ hF : P1B3InFib C ntNodeDiscs_centre3 e r,
          (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre3 hrR)).IsScFredholmSection (p1bgSec (p1b3_hgK C hF)) ∧
            (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre3 hrR)).IsScFredholmSectionTame
                (p1bgSec (p1b3_hgK C hF)) := by
  obtain ⟨C, hN, hL, -, -, -, hmain⟩ := nt_mainG_chain3
  have hb := ntCapBall_p1NLoc C hL (ntPtdRad C ntNodeDiscs_centre3)
  exact ⟨C, hN, hL, hb, fun he hDe _ hr hrR =>
    ⟨p1b4_inFib C _ hb hDe hrR, p1b4_tree_fredholm C _ hrR hr hb he hDe (hmain he)⟩⟩

end GWMemoir
