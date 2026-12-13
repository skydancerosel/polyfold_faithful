import GWMemoir.NTReg
import GWMemoir.P1NCQMain

/-!
# The remainders of the models on the components raise the level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for the operator `D' = ntD C` along the centre `c` of a nodal chart on a tree of
spheres and the model on a component `v` (`GWMemoir.NTReg`): `D₁ᵥ = (I v).D` for an input
`I v : NTMainInput`, `R₁ᵥ = 1 − Σ χ₄` (`ntR₁`), `Q₁ᵥ = 1 − Σ χ₄` (`ntQ₁`).

For `η` along `c.fold`, `ξ = η ∘ comp v` and `ρ = 1 − Σ_{ends at v} χ₄` on `S²`, on a disc of
the component centred at `z`, read in the chart `ψ_z` (`h = ρ ∘ ψ_z⁻¹`, `c̃` the reading of `ξ`):

  `D₁ᵥ R₁ᵥ η − Q₁ᵥ D' η = ½ (ntTw (ρ ξ) − ρ ntTw ξ) = ½ (Dh(e_d) c̃ + Dh(j̃ e_d) J̃ c̃)`

(`GWMemoir.nt_reg_tw_smul`), an operator of order zero in the blocks of `η` with smooth
coefficients supported in `KP` (`GWMemoir.p1ncqCoef`); `J̃ = jStd` read in a chart of `S²` is
constant (`GWMemoir.nt_reg_s2J_const`).  On the discs at the nodal points of `v` both sides
vanish: `Σ χ₄ = 1` there.

## Main results

* `nt_reg_qC_smul`, **`nt_reg_tw_smul`**, `nt_reg_tw_zero`: the Leibniz rule for `ntTw` along a
  map `u : S² → S²`;
* `nt_reg_rd`, `nt_reg_jMat`, **`nt_reg_tw_eq`**: `ntTwAt` along `c.fold` at a point of the
  component `v` is `ntTw` along `c.u v`;
* **`nt_reg_cmp_pt`**: the pointwise identity on a disc of `C.A` centred on `v`;
* **`nt_raise₁`**: the remainder `D₁ᵥ R₁ᵥ − Q₁ᵥ D'` raises the level, for every input.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The Leibniz rule for `ntTw` -/

section Leibniz

variable {u : sphere3.S → S2}

/-- The reading of `ρ ξ` is `(ρ ∘ ψ_z⁻¹) · S2Q.qC u z ξ`. -/
lemma nt_reg_qC_smul (ρ : S2 → ℝ) (ξ : Section E2 sphere3) (z : S2) :
    S2Q.qC u z (fun q => ρ q • ξ q) =
      fun x => (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x • S2Q.qC u z ξ x := by
  funext x
  simp only [S2Q.qC, Function.comp_apply]
  exact map_smul _ _ _

/-- **The Leibniz rule for `ntTw`**: where the reading `c̃ = S2Q.qC u z ξ` is differentiable at
`x`, with `h = ρ ∘ ψ_z⁻¹`,
`ntTw u (ρ ξ) z x = h(x) ntTw u ξ z x + (Dh ⊗ c̃ + J̃ (Dh ⊗ c̃) j̃)`. -/
theorem nt_reg_tw_smul {ρ : S2 → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ)
    (ξ : Section E2 sphere3) {z : S2} {x : E2} (hd : DifferentiableAt ℝ (S2Q.qC u z ξ) x) :
    ntTw u (fun q => ρ q • ξ q) z x = (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x • ntTw u ξ z x +
      ((fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x).smulRight (S2Q.qC u z ξ x) +
        s2J jStd (u z) (S2Q.qU (E := E2) u z x) ∘L
          (fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x).smulRight (S2Q.qC u z ξ x) ∘L
            s2J jStd z x) := by
  set hr := ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm with hhr
  have hhd : DifferentiableAt ℝ hr x :=
    ((p1ncq_contDiff_read hρ z).differentiable (by simp)) x
  have hD : fderiv ℝ (S2Q.qC u z (fun q => ρ q • ξ q)) x =
      hr x • fderiv ℝ (S2Q.qC u z ξ) x + (fderiv ℝ hr x).smulRight (S2Q.qC u z ξ x) := by
    rw [nt_reg_qC_smul]
    exact fderiv_smul hhd hd
  unfold ntTw
  rw [hD]
  ext1 w
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_add, map_smul]
  rw [smul_add]
  abel

/-- **`ntTw` vanishes where the reading vanishes near the point.** -/
lemma nt_reg_tw_zero {ξ : Section E2 sphere3} {z : S2} {x : E2}
    (h : S2Q.qC u z ξ =ᶠ[𝓝 x] 0) : ntTw u ξ z x = 0 := by
  unfold ntTw
  rw [h.fderiv_eq]
  simp

/-- `jStd` read in a chart of `S²` is constant. -/
lemma nt_reg_s2J_const (q : S2) (x y : E2) : s2J jStd q x = s2J jStd q y := by
  obtain ⟨b, -, h⟩ := S2DegLin.s2J_rot_const q
  rw [h x, h y]

end Leibniz

/-! ## 2. The form along `c.fold` on a component -/

section Comp

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- The placement of a disc of the tree at a point of the component `v` is that of `S²`. -/
lemma nt_reg_place (v : Fin (T.k + 1)) (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    T.X.place (NTSph.comp T.k v z) ε p = sphere3.place z ε p := by
  change extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z) (NTSph.comp T.k v z) + _ =
    extChartAt 𝓘(ℝ, E2) z z + _
  rw [ntExtChart_apply]

/-- **The reading of `η` along `c.fold` at a point of `v` is the reading of `η ∘ comp v`
along `c.u v`.** -/
lemma nt_reg_rd (v : Fin (T.k + 1)) (η : Section E2 T.X) (z : S2) :
    ntRd c.fold (c.u v z) (NTSph.comp T.k v z) η =
      S2Q.qC (c.u v) z (fun q => η (NTSph.comp T.k v q)) := by
  funext x
  simp only [ntRd, S2Q.qC]
  rw [ntExtChart_symm]
  simp only [Function.comp_apply, c.fold_comp_apply]

/-- `j` of the tree read in the chart at a point of `v` is `jStd` read in the chart of `S²`. -/
lemma nt_reg_jMat (v : Fin (T.k + 1)) {z w : S2}
    (hw : w ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    jMat (X := T.X) (NTSph.comp T.k v z) (NTSph.comp T.k v w) =
      s2J jStd z (extChartAt 𝓘(ℝ, E2) z w) := by
  have hj : T.X.j.J (NTSph.comp T.k v w) = jStdMap w := NTSph.ntJ_comp T.k v w
  unfold jMat s2J qJMat
  rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hw, ntTcc_comp, ntTcc_comp, hj]
  rfl

/-- **`ntTwAt` along `c.fold` at a point of `v` is `ntTw` along `c.u v`.** -/
theorem nt_reg_tw_eq (v : Fin (T.k + 1)) (η : Section E2 T.X) {z w : S2}
    (hw : w ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    ntTwAt c.fold (c.u v z) (NTSph.comp T.k v z) η (NTSph.comp T.k v w) =
      ntTw (c.u v) (fun q => η (NTSph.comp T.k v q)) z (extChartAt 𝓘(ℝ, E2) z w) := by
  unfold ntTwAt ntTw
  rw [nt_reg_rd, ntExtChart_apply, nt_reg_jMat v hw,
    nt_reg_s2J_const (c.u v z) 0 (S2Q.qU (E := E2) (c.u v) z (extChartAt 𝓘(ℝ, E2) z w))]

/-- `1 − Σ_{ends at v} χ₄` on `S²` is smooth. -/
lemma nt_reg_rho_smooth (v : Fin (T.k + 1)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun z : S2 => 1 - ntCompChi T v z) := by
  have e : (fun z : S2 => 1 - ntCompChi T v z) = ntCompMul T v ∘ NTSph.comp T.k v :=
    funext fun z => (ntCompMul_comp v z).symm
  rw [e]
  exact (ntCompMul_smooth v).comp (NTSph.contMDiff_comp T.k v)

end Comp

/-! ## 3. The pointwise identity -/

section Pt

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The pointwise identity on a disc of `C.A` centred on the component `v`**: for `p` in the
open disc, with `z`, `ε` the centre on `S²` and the scale, `h = (1 − Σ χ₄) ∘ ψ_z⁻¹`,
`β e_k*(½ ntTw (ρ ξ) e_d) − β e_k*(formAt (ntCompForm (ntForm η)) e_d) = ∑_l a_{d,k,l} discRep_l η`.
-/
theorem nt_reg_cmp_pt (v : Fin (T.k + 1)) (η : Section E2 T.X) (i : Fin C.A.nd) {z : S2}
    (hz : C.A.center i = NTSph.comp T.k v z) {p : ℝ × ℝ} (hp : p ∈ discD)
    (hd : DifferentiableAt ℝ (S2Q.qC (c.u v) z (fun q => η (NTSph.comp T.k v q)))
      (sphere3.place z (C.A.ε i) p)) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    discCut p * crd k (((1 / 2 : ℝ) • ntTw (c.u v) (ntCompSec T v η) z
        (sphere3.place z (C.A.ε i) p)) (EuclideanSpace.single d 1)) -
      discCut p * crd k (formAt (c.u v) z (ntCompForm T v (ntForm c η))
        (sphere3.discPt z (C.A.ε i) p) (EuclideanSpace.single d 1)) =
      ∑ l, p1ncqCoef ((fun q : S2 => 1 - ntCompChi T v q) ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
          (sphere3.place z (C.A.ε i)) (s2J jStd z) (s2J jStd (c.u v z)) d k l p *
        discRep C.ntAtlas i l η p := by
  set ε := C.A.ε i
  set w := sphere3.discPt z ε p with hwdef
  set ξ : Section E2 sphere3 := fun q => η (NTSph.comp T.k v q) with hξ
  set ρ : S2 → ℝ := fun q => 1 - ntCompChi T v q with hρdef
  set X := sphere3.place z ε p with hXdef
  have hw : w ∈ (extChartAt 𝓘(ℝ, E2) z).source := discPt_mem_source sphere3_chartsOnto z ε p
  have hX : extChartAt 𝓘(ℝ, E2) z w = X := extChartAt_discPt sphere3_chartsOnto z ε p
  have hdT : T.X.discPt (C.A.center i) ε p = NTSph.comp T.k v w := by
    rw [hz, ntDiscPt_comp]
  have hK : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := closedDisc_sub_KP (discD_sub_closedDisc hp)
  -- the form side
  have hF : formAt (c.u v) z (ntCompForm T v (ntForm c η)) w =
      ρ w • ((1 / 2 : ℝ) • ntTw (c.u v) ξ z X) := by
    refine (ntCompForm_formAt c v (ntForm c η) z w).trans ?_
    congr 1
    have h1 := ntForm_disc C η i hK
    rw [hdT, hz] at h1
    rw [h1, c.fold_comp_apply, nt_reg_tw_eq c v η hw, hX]
  -- the Leibniz rule
  have hL : ntTw (c.u v) (ntCompSec T v η) z X =
      (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) X • ntTw (c.u v) ξ z X +
        ((fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) X).smulRight (S2Q.qC (c.u v) z ξ X) +
          s2J jStd (c.u v z) (S2Q.qU (E := E2) (c.u v) z X) ∘L
            (fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) X).smulRight
              (S2Q.qC (c.u v) z ξ X) ∘L s2J jStd z X) :=
    nt_reg_tw_smul (nt_reg_rho_smooth v) ξ hd
  have hρX : (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) X = ρ w := by
    rw [← hX, Function.comp_apply, (extChartAt 𝓘(ℝ, E2) z).left_inv hw]
  have hJ : s2J jStd (c.u v z) (S2Q.qU (E := E2) (c.u v) z X) = s2J jStd (c.u v z) X :=
    nt_reg_s2J_const _ _ _
  -- the blocks of `η`
  have hR : ∀ l, discRep C.ntAtlas i l η p = discCut p * crd l (S2Q.qC (c.u v) z ξ X) := by
    intro l
    change discCut p * crd l (ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) η
      (T.X.place (C.A.center i) ε p)) = _
    rw [hz, c.fold_comp_apply, nt_reg_rd, nt_reg_place]
  simp only [hR]
  rw [p1ncq_coef_sum, p1ncqM_apply, hF, hL, hρX, hJ]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
  ring

end Pt

/-! ## 4. The remainder on a component -/

section Raise

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "CA" v => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) hcap v
local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)

/-- **The remainder of the model on the component `v` raises the level**:
`D₁ᵥ((1 − Σ χ₄) η) − (1 − Σ χ₄) D' η` maps level `m` to level `m + 1`, for every input
`NTMainInput` on the components. -/
theorem nt_raise₁ (L : LocalAddition E2 S2) (ι : Fin (T.k + 1) → ℕ)
    (G₁ : ∀ v, GlueData (CA v))
    (I : ∀ v, NTMainInput L (c.contMDiff_u v) (HD v) (G₁ v) C.δ C.h0 C.hmono (ι v))
    (v : Fin (T.k + 1)) : NTRegRaise₁ C hcap (fun v => (I v).D) v := by
  rintro m' _ ⟨x', rfl⟩
  set x := (ntEuSc C).toBase m' x' with hx
  obtain ⟨η, hc, -, hr, -⟩ := (mem_ntEu_iff C).1 x.2
  refine p1ncr_reflect_ofSubspace _ (m' + 1) _ ?_
  refine p1ncq_fibre_raise m' _ (funext fun jk => jk.1.elim0) fun o => ?_
  obtain ⟨n, d, k⟩ := o
  have hR : IsRep (ntCompSec T v η) ((ntR₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
      (ntPart_discsInCharts C) (nt_isScSubspace_Eu C) (ntEu_le C)) 0 x).1 :=
    ntR₁B_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono hr
  have hT := (I v).disc (ntCompSec_cont c v hc) hR n d k
  have hS := (ntQ₁B_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
    (ntDN_rep C (ntLD C) x hc hr)).1 n d k
  rcases ho : (ntCompEquiv C.ntAtlas v).symm n with i | b
  · -- a disc of `C.A` centred on `v`
    have hcen : (CA v).center n = ntCompCen (A := C.ntAtlas) (Sum.inl i) := by
      rw [ntCompAtlas_center, ho]
    have hsc : (CA v).ε n = C.A.ε i.1 := by rw [ntCompAtlas_ε, ho]; rfl
    have hz : C.A.center i.1 = NTSph.comp T.k v (ntCompCen (A := C.ntAtlas) (Sum.inl i)) :=
      ntCompCen_inl (A := C.ntAtlas) i
    set z := ntCompCen (A := C.ntAtlas) (Sum.inl i)
    have hw : ∀ l, (H.val (x'.1.1 (i.1, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        discRep C.ntAtlas i.1 l η := fun l => by
      have e : H.val (x'.1.1 (i.1, l)) = H.val (x.1.1 (i.1, l)) := by
        rw [hx]
        erw [ScBanach.ofSubspace_toBase_coe, val_blocks_toBase]
        rfl
      rw [e]; exact hr.1 i.1 l
    refine p1ncq_sub_lift2 (h0 := C.h0) (hmono := C.hmono) m' _
      (fun l => contDiff_p1ncqCoef (p1ncq_contDiff_read (nt_reg_rho_smooth v) z)
        (contDiff_place (X := sphere3) z (C.A.ε i.1)) (contDiff_s2J jStd z)
        (contDiff_s2J jStd (c.u v z)) d k l)
      (fun l => tsupport_p1ncqCoef d k l) (fun l => x'.1.1 (i.1, l)) _ _ _ _ _ hT hS hw ?_
    filter_upwards [ae_disc_or_ext] with p hp
    rcases hp.2 with hpD | hpE
    · have hdcU := fun l => ((exists_discC1U T.chartsOnto c.contMDiff_fold
        (nt_discsInCharts C) C.δ C.h0 C.hmono hc hr i.1 l).some.cU_deriv hpD).1
      have hdr := (nt_rd_hasFDerivAt C i.1 η hdcU).1
      rw [hz, c.fold_comp_apply, nt_reg_rd, nt_reg_place] at hdr
      have key := nt_reg_cmp_pt C v η i.1 hz hpD hdr d k
      simp only [formDiscRep]
      rw [hcen, hsc]
      exact key
    · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
      simp [formDiscRep, discRep, h0']
  · -- a disc at a nodal point of `v`
    have hcen : (CA v).center n = ntSignPt b.1 := by rw [ntCompAtlas_center, ho]; rfl
    have hsc : (CA v).ε n = 1 := by rw [ntCompAtlas_ε, ho]; rfl
    refine p1ncq_sub_zero2 (h0 := C.h0) (hmono := C.hmono) m' _ _ _ _ hT hS ?_
    filter_upwards [ae_disc_or_ext] with p hp
    rcases hp.2 with hpD | hpE
    · have h1 : ntTw (c.u v) (ntCompSec T v η) ((CA v).center n)
          (sphere3.place ((CA v).center n) ((CA v).ε n) p) = 0 := by
        rw [hcen, hsc]
        refine nt_reg_tw_zero ?_
        filter_upwards [p1ncq_eventually_disc one_ne_zero
          (P := fun q => ntCompSec T v η q = 0) (fun p' hp' => by
            simp [ntCompSec, ntCompChi_disc b.2 hp']) hpD] with x' hx'
        simp only [S2Q.qC, Pi.zero_apply]
        rw [hx', map_zero]
      have h2 : formAt (c.u v) ((CA v).center n) (ntCompForm T v (ntForm c η))
          (sphere3.discPt ((CA v).center n) ((CA v).ε n) p) = 0 := by
        rw [hcen, hsc]
        exact ntCompForm_formAt_of_chi c v _ _ (ntCompChi_disc b.2 hpD)
      simp [formDiscRep, h1, h2]
    · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
      simp [formDiscRep, h0']

end Raise

end GWMemoir
