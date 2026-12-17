import GWMemoir.NTInstPar
import GWMemoir.NTFinEx

/-!
# The ghost-bubble chart from the tree layer, with the parameter `a ∈ ℂ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`.
The chart of step 7 (`GWMemoir.p1nca_step7`) lives on `twoSpheres` with the parameter `a ∈ ℂ`;
the tree layer (`GWMemoir.nt_main_sphTree2`) gives a chart on `sphTree2` with the parameter
`ℂ^{T.k}`, `T.k = 1`.  Read on `ℂ ⊕ E` through `GWMemoir.ntInstParIso`, the filled section of the
tree layer satisfies the conclusions of `GWMemoir.p1nca_main` and `GWMemoir.p1nca_step7`, with
`ker D'` in place of the holomorphic fields `p1ncK`.  The cut-offs of the two constructions
differ; the comparison is of the conclusions.

## The domain

`sphTree2.X = twoSpheres` (`GWMemoir.sphTree2_X`, the surfaces, `j` and the marked points agree
definitionally, the nodal pairs as sets), the neck charts are those of `twoSpheres`
(`GWMemoir.sphTree2_nodeChart`), the centre is `p1NFold` (`GWMemoir.ntCentre2_fold`) and the
stabilization point is `e₁` of the first sphere (`GWMemoir.ntSig2`, the point `inl e₁` of
`GWMemoir.P1NSigDisc`); `ntInst_sphTree2_dom` collects these.

## Main definitions

For a chart `C` on a tree with one node (`Unique (Fin T.k)`) and a single `e`:

* `ntInstDom C hcap = {|a| < ntA0 C} × {‖x‖ < ntIdxRad C hcap} ⊆ ℂ ⊕ E_c`;
* `ntInstFill C hcap e (a, x) = ntFill C hcap (fun _ => e) ((fun _ => a), x)`.

## Main results

* `ntInst_main_of`: `NTFinMain C hcap (fun _ => e) n dk dK` gives the conclusions of
  `GWMemoir.p1nca_main` for `ntInstFill C hcap e` on `ntInstDom C hcap`, with the index `n`, the
  kernel dimension `dk` and `K = ker D'` of dimension `dK`; `ntInst_ker_centre`: the kernel at
  the centre is `ℂ ⊕ ker D'`;
* **`ntInst_main_sphTree2`**: on `sphTree2`, the conclusions of `GWMemoir.p1nca_main` with
  `6, 6, 4`;
* **`ntInst_step7`**: the statement of `GWMemoir.p1nca_step7` on `sphTree2`.

## Comparison with `GWMemoir.p1nca_step7`

Matched: `f̃(0, 0) = 0`; `P1NCProps U f̃ (linFamA E) (linFamH E) 6` on `U = {|a| < a₀} × {‖x‖ < r}`;
the linearization at the centre sc-Fredholm of index `6`, onto, with kernel of dimension `6`;
a subspace of dimension `4` of `E` (here `ker D'`, there `p1ncK`); weights `nodeWeights`;
`1 ≤ s₀`; `P1NCZDdNear G`; the stabilization point `e₁` of the first sphere in a disc.
Not matched literally: `A.s0 j = 1` (the tree charts give `1 ≤ A.s0 j`); the atlas lives on
`sphTree2.X`, equal but not definitionally equal to `twoSpheres`, so `P1NSigDisc A` is stated as
`ntSig2 0 ∈ discSet (A.center i) (A.ε i)`; the spaces `E`, the fibre and the sections `e` are
those of the tree chart (`ntEuSc C`, `ntFib C`, `sectionSc`), not `p1NEuSc`, `p1ncgFib`,
`secScN`, and `p1ncK` (holomorphic fields along `u₀`) is replaced by `ker D'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module
open Polyfold

noncomputable section

namespace GWMemoir

section Chart

variable {m : ℕ} {T : SphTree m} [Unique (Fin T.k)] {c : NTCentre T} (C : NTChart T c)
  (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "EU" => ntEuSc C

/-- The domain `{|a| < ntA0 C} × {‖x‖ < ntIdxRad C hcap} ⊆ ℂ ⊕ E_c`. -/
def ntInstDom : Set ((linFamDom (ntEuSc C)) 0) :=
  linFamU (ntEuSc C) (ntA0 C) ∩ {p | p.2 ∈ {x : (ntEuSc C) 0 | ‖x‖ < ntIdxRad C hcap}}

lemma ntInstDom_eq :
    ntInstDom C hcap = ppDom ℂ (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap} := rfl

lemma ntInst_zero_mem_lvl :
    (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet (ntInstDom C hcap) 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]
  refine ⟨?_, ?_⟩
  · change ‖(0 : ℂ)‖ < ntA0 C
    rw [norm_zero]; exact ntA0_pos C
  · change ‖(0 : EU 0)‖ < ntIdxRad C hcap
    rw [norm_zero]; exact ntIdxRad_pos C hcap

/-- **The filled section of the tree chart on `ℂ ⊕ E_c`**:
`(a, x) ↦ ntFill C hcap (fun _ => e) ((fun _ => a), x)`. -/
def ntInstFill (e : SC 0) : (linFamDom (ntEuSc C)) 0 → (ntFib C) 0 :=
  ntInstPar (Fin T.k) (ntFill C hcap fun _ => e)

lemma ntInstFill_apply (e : SC 0) (p : (linFamDom EU) 0) :
    ntInstFill C hcap e p = ntFill C hcap (fun _ => e) ((fun _ => p.1), p.2) := rfl

set_option quotPrecheck false in
local notation "UI" => ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}

lemma ntInst_preimage :
    (ntInstParIso (Fin T.k) EU 0).symm ⁻¹' UI = ntInstDom C hcap :=
  ntInst_preimage_ppDom _ _

lemma ntInst_isOpen : IsOpen UI := isOpen_ppDom (isOpen_lt continuous_norm continuous_const)

lemma ntInst_symm_zero :
    (ntInstParIso (Fin T.k) EU 1).symm (0 : (linFamDom EU) 1) = 0 := map_zero _

variable {C hcap}

/-- **The conclusions of `GWMemoir.p1nca_main` from `NTFinMain`**, on a tree with one node:
for `NTFinMain C hcap (fun _ => e) n dk dK`, the filled section `f̃ = ntInstFill C hcap e` on
`U = {|a| < ntA0 C} × {‖x‖ < ntIdxRad C hcap} ⊆ ℂ ⊕ E_c` vanishes at the centre, satisfies
Propositions 4.7, 4.8, 4.23, 4.25 with index `n`, and at the centre its linearization is
sc-Fredholm of index `n`, onto, with kernel of dimension `dk`, containing `0 ⊕ ker D'`
(`dim ker D' = dK`) and projecting onto the gluing parameter; near the centre, every zero of
`f̃` on `a = 0` is a smooth point at which the linearization is onto with kernel of dimension
`dk`. -/
theorem ntInst_main_of {e : SC 0} {n : ℤ} {dk dK : ℕ}
    (h : NTFinMain C hcap (fun _ => e) n dk dK) :
    ntInstFill C hcap e 0 = 0 ∧
    P1NCProps (ntInstDom C hcap) (ntInstFill C hcap e) (linFamA EU) (linFamH EU) n ∧
    ∃ hgs : IsScSmooth (ntInstDom C hcap) (ntInstFill C hcap e),
      IsScFredholm (derivOpAt hgs (ntInst_zero_mem_lvl C hcap)
        (linFamDom EU).zero_mem_smoothLvl_one) ∧
      scIndex (derivOpAt hgs (ntInst_zero_mem_lvl C hcap)
        (linFamDom EU).zero_mem_smoothLvl_one) = n ∧
      (Surjective (derivOpAt hgs (ntInst_zero_mem_lvl C hcap)
          (linFamDom EU).zero_mem_smoothLvl_one 0) ∧
        finrank ℝ (LinearMap.ker
          (derivOpAt hgs (ntInst_zero_mem_lvl C hcap)
            (linFamDom EU).zero_mem_smoothLvl_one 0 : (linFamDom EU) 0 →ₗ[ℝ] (ntFib C) 0)) =
          dk ∧
        finrank ℝ (LinearMap.ker (ntD C 0 : EU 0 →ₗ[ℝ] (ntFib C) 0)) = dK ∧
        (∀ v ∈ LinearMap.ker (ntD C 0 : EU 0 →ₗ[ℝ] (ntFib C) 0),
          derivOpAt hgs (ntInst_zero_mem_lvl C hcap)
            (linFamDom EU).zero_mem_smoothLvl_one 0 ((0 : ℂ), v) = 0) ∧
        ∀ a : ℂ, ∃ v : EU 0,
          derivOpAt hgs (ntInst_zero_mem_lvl C hcap)
            (linFamDom EU).zero_mem_smoothLvl_one 0 (a, v) = 0) ∧
      ∃ ρ > 0, ∀ z : (linFamDom EU) 0, z ∈ ntInstDom C hcap → z ∈ linFamH EU → ‖z‖ < ρ →
        ntInstFill C hcap e z = 0 →
        ∃ (x : (linFamDom EU) 1) (hx : x ∈ (linFamDom EU).lvlSet (ntInstDom C hcap) 1)
          (hs : x ∈ (linFamDom EU).smoothLvl 1), (linFamDom EU).toBase 1 x = z ∧
          Surjective (derivOpAt hgs hx hs 0) ∧
          finrank ℝ (LinearMap.ker
            (derivOpAt hgs hx hs 0 : (linFamDom EU) 0 →ₗ[ℝ] (ntFib C) 0)) = dk := by
  obtain ⟨h0, hP, hf, hF, hI, ⟨hsurj, -, hfr, hK, hKv, hA⟩, Htr⟩ := h
  have hP' := ntInst_props_par (isOpen_lt continuous_norm continuous_const) hP
  obtain ⟨hg, -⟩ := id hP'
  have hU := ntInst_isOpen C hcap
  have hUU' := ntInst_preimage C hcap
  have hxy := ntInst_symm_zero C
  have hy := ntFin_zero_mem_lvl C hcap
  have hys := (parDom (Fin T.k → ℂ) EU).zero_mem_smoothLvl_one
  have hx := ntInst_zero_mem_lvl C hcap
  have hs := (linFamDom EU).zero_mem_smoothLvl_one
  have hD := ntInst_derivOpAt_conj (ntInstParIso (Fin T.k) EU) (ScIso.refl (ntFib C)) hU hUU' hf
    hg hx hs hy hys hxy
  have hFr := ntInst_fredholm_conj (ntInstParIso (Fin T.k) EU) (ScIso.refl (ntFib C)) hU hUU' hf
    hg hx hs hy hys hxy hF
  refine ⟨h0, hP', hg, hFr.1, hFr.2.trans hI,
    ⟨(ntInst_surj_conj (ntInstParIso (Fin T.k) EU) (ScIso.refl (ntFib C)) hU hUU' hf hg hx hs
      hy hys hxy).2 hsurj, ?_, hK, fun v hv => ?_, fun a => ⟨0, ?_⟩⟩, ?_⟩
  · exact (ntInst_finrank_ker_conj (ntInstParIso (Fin T.k) EU) (ScIso.refl (ntFib C)) hU hUU'
      hf hg hx hs hy hys hxy).trans hfr
  · exact (hD _).trans (hKv v hv)
  · exact (hD _).trans (hA fun _ => a)
  · exact ntInst_transversal_conj (ntInstParIso (Fin T.k) EU) (ScIso.refl (ntFib C)) hU hUU' hf
      hg ntInst_cSub_parH Htr

/-- **The kernel at the centre is `ℂ ⊕ ker D'`**, for `NTFinMain C hcap (fun _ => e) n dk dK`. -/
theorem ntInst_ker_centre {e : SC 0} {n : ℤ} {dk dK : ℕ}
    (h : NTFinMain C hcap (fun _ => e) n dk dK)
    (hgs : IsScSmooth (ntInstDom C hcap) (ntInstFill C hcap e)) :
    LinearMap.ker (derivOpAt hgs (ntInst_zero_mem_lvl C hcap)
        (linFamDom EU).zero_mem_smoothLvl_one 0 : (linFamDom EU) 0 →ₗ[ℝ] (ntFib C) 0) =
      (⊤ : Submodule ℝ ℂ).prod (LinearMap.ker (ntD C 0 : EU 0 →ₗ[ℝ] (ntFib C) 0)) := by
  obtain ⟨-, -, hf, -, -, ⟨-, hker, -⟩, -⟩ := h
  refine (ntInst_ker_conj (ntInstParIso (Fin T.k) EU) (ScIso.refl (ntFib C))
    (ntInst_isOpen C hcap) (ntInst_preimage C hcap) hf hgs (ntInst_zero_mem_lvl C hcap)
    (linFamDom EU).zero_mem_smoothLvl_one (ntFin_zero_mem_lvl C hcap)
    (parDom (Fin T.k → ℂ) EU).zero_mem_smoothLvl_one (ntInst_symm_zero C)).trans ?_
  rw [hker]
  ext p
  change (fun _ : Fin T.k => p.1) ∈ (⊤ : Submodule ℝ (Fin T.k → ℂ)) ∧
      p.2 ∈ LinearMap.ker (ntD C 0 : EU 0 →ₗ[ℝ] (ntFib C) 0) ↔
    p.1 ∈ (⊤ : Submodule ℝ ℂ) ∧ p.2 ∈ LinearMap.ker (ntD C 0 : EU 0 →ₗ[ℝ] (ntFib C) 0)
  simp only [Submodule.mem_top, true_and]

end Chart

/-! ## `sphTree2` -/

instance ntInstUniqueSph2 : Unique (Fin sphTree2.k) := inferInstanceAs (Unique (Fin 1))

/-- **The domain of the tree chart is `twoSpheres`**: `sphTree2.X = twoSpheres`, the neck charts
at the nodal points are those of `twoSpheres`, the centre `ntCentre2` is `p1NFold`, and the
stabilization point `ntSig2` is `e₁` of the first sphere. -/
theorem ntInst_sphTree2_dom :
    sphTree2.X = twoSpheres ∧
      (∀ x ∈ twoSpheres.nodalPts, sphTree2.nodeChart x = nodeChart x) ∧
      ntCentre2.fold = p1NFold ∧ ntSig2 0 = NTSph.comp sphTree2.k 0 (pt 1) :=
  ⟨sphTree2_X, sphTree2_nodeChart, ntCentre2_fold, rfl⟩

/-- **The conclusions of `GWMemoir.p1nca_main` on `sphTree2`**: the chart of
`GWMemoir.nt_main_sphTree2`, read on `ℂ ⊕ E_c`; index `6`, kernel at the centre of dimension
`6`, `dim ker D' = 4`. -/
theorem ntInst_main_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      ∀ {e : (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        e ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth →
        ntInstFill C ntNodeDiscs_centre2 e 0 = 0 ∧
        P1NCProps (ntInstDom C ntNodeDiscs_centre2) (ntInstFill C ntNodeDiscs_centre2 e)
          (linFamA (ntEuSc C)) (linFamH (ntEuSc C)) 6 ∧
        ∃ hgs : IsScSmooth (ntInstDom C ntNodeDiscs_centre2) (ntInstFill C ntNodeDiscs_centre2 e),
          IsScFredholm (derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
            (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one) ∧
          scIndex (derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
            (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one) = 6 ∧
          (Surjective (derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
              (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one 0) ∧
            finrank ℝ (LinearMap.ker
              (derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
                (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one 0 :
                (linFamDom (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) = 6 ∧
            finrank ℝ (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) = 4 ∧
            (∀ v ∈ LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0),
              derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
                (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one 0 ((0 : ℂ), v) = 0) ∧
            ∀ a : ℂ, ∃ v : (ntEuSc C) 0,
              derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
                (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one 0 (a, v) = 0) ∧
          ∃ ρ > 0, ∀ z : (linFamDom (ntEuSc C)) 0, z ∈ ntInstDom C ntNodeDiscs_centre2 →
            z ∈ linFamH (ntEuSc C) → ‖z‖ < ρ → ntInstFill C ntNodeDiscs_centre2 e z = 0 →
            ∃ (x : (linFamDom (ntEuSc C)) 1)
              (hx : x ∈ (linFamDom (ntEuSc C)).lvlSet (ntInstDom C ntNodeDiscs_centre2) 1)
              (hs : x ∈ (linFamDom (ntEuSc C)).smoothLvl 1),
              (linFamDom (ntEuSc C)).toBase 1 x = z ∧ Surjective (derivOpAt hgs hx hs 0) ∧
              finrank ℝ (LinearMap.ker (derivOpAt hgs hx hs 0 :
                (linFamDom (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) = 6 := by
  obtain ⟨C, hN, hL, hρ, hδ, hσ, H⟩ := nt_main_sphTree2
  exact ⟨C, hN, hL, hρ, hδ, hσ, fun he => ntInst_main_of (H fun _ => he)⟩

/-- **Step 7 at a ghost bubble from the tree layer**: with the weights `nodeWeights`, there is a
chart on `sphTree2` at `ntCentre2` (`= p1NFold`) with smooth neck charts, `s₀ ≥ 1`, gluing data
with `P1NCZDdNear`, and the stabilization point `e₁` of the first sphere in a disc, such that for
every smooth point `e` the filled section, read on `ℂ ⊕ E_c`, satisfies the conclusions of
`GWMemoir.p1nca_step7`: it vanishes at the centre, satisfies Propositions 4.7, 4.8, 4.23, 4.25
with index `6`, and at the centre its linearization is sc-Fredholm of index `6`, onto, with
kernel of dimension `6`; `dim ker D' = 4`. -/
theorem ntInst_step7 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      (∃ i, ntSig2 0 ∈ discSet (C.A.center i) (C.A.ε i)) ∧ (∀ j, 1 ≤ C.A.s0 j) ∧
      P1NCZDdNear C.G ∧
      ∀ {e : (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        e ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth →
        ntInstFill C ntNodeDiscs_centre2 e 0 = 0 ∧
        P1NCProps (ntInstDom C ntNodeDiscs_centre2) (ntInstFill C ntNodeDiscs_centre2 e)
          (linFamA (ntEuSc C)) (linFamH (ntEuSc C)) 6 ∧
        ∃ hgs : IsScSmooth (ntInstDom C ntNodeDiscs_centre2) (ntInstFill C ntNodeDiscs_centre2 e),
          IsScFredholm (derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
            (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one) ∧
          scIndex (derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
            (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one) = 6 ∧
          Surjective (derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
            (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one 0) ∧
          finrank ℝ (LinearMap.ker
            (derivOpAt hgs (ntInst_zero_mem_lvl C ntNodeDiscs_centre2)
              (linFamDom (ntEuSc C)).zero_mem_smoothLvl_one 0 :
              (linFamDom (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) = 6 ∧
          finrank ℝ (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) = 4 := by
  obtain ⟨C, hN, hL, -, hδ, ⟨hs, hσ⟩, H⟩ := ntInst_main_sphTree2
  have hdisc : ∃ i, ntSig2 0 ∈ discSet (C.A.center i) (C.A.ε i) := by
    obtain ⟨i, hi⟩ := C.hσdisc (Fin.cast hs.symm 0)
    rw [hσ] at hi
    exact ⟨i, hi⟩
  refine ⟨C, hN, hL, hδ, hdisc, C.hs0, C.hK, fun {e} he => ?_⟩
  obtain ⟨h1, h2, hgs, h3, h4, ⟨h5, h6, h7, -, -⟩, -⟩ := H he
  exact ⟨h1, h2, hgs, h3, h4, h5, h6, h7⟩

/-- `e = 0` is a smooth point: the hypothesis of `ntInst_step7` on `e` is met. -/
example : ∃ C : NTChart sphTree2 ntCentre2,
    ntInstFill C ntNodeDiscs_centre2 0 0 = 0 ∧
    P1NCProps (ntInstDom C ntNodeDiscs_centre2) (ntInstFill C ntNodeDiscs_centre2 0)
      (linFamA (ntEuSc C)) (linFamH (ntEuSc C)) 6 := by
  obtain ⟨C, -, -, -, -, -, -, H⟩ := ntInst_step7
  obtain ⟨h1, h2, -⟩ := H (Submodule.zero_mem _)
  exact ⟨C, h1, h2⟩

end GWMemoir
