import GWMemoir.NTPtzPt

/-!
# The first identity of the patching of a tree chart on `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for the filled section `f̃` of a tree chart `C : NTChart T c`
(`GWMemoir.ntFill`) and the models of `GWMemoir.NTPtdMod`; the generalization of
`GWMemoir.p1ncy_I1_zero` from one node to the nodes of a tree.

On the component `v`, with `ρ = 1 − Σ χ₄`, `R₁ᵥ x` represents `ρ ξ` (`ξ = η ∘ comp v`), so
`qFᵥ(R₁ᵥ x)` represents `qFu(ρ ξ)`, `Q₁ᵥ ntN x` represents `ρ f_c(η)`, `Q₁ᵥ D' x` represents
`ρ ntForm c η`, and the disc blocks of `D₁ᵥ R₁ᵥ x` are those of `½ ntTw (c.u v) (ρ ξ)`
(`NTMainInput.disc`).  The first identity on `a = 0`,
`qFᵥ(R₁ᵥ x) = Q₁ᵥ ntN x + D₁ᵥ R₁ᵥ x − Q₁ᵥ D' x`, is then the pointwise identity
`GWMemoir.ntPtz_pt` on the discs of `C.A` centred on `v` and `GWMemoir.ntPtz_pt_node` on the
discs at the nodal points of `v`.

## Main results

* `NTPtzCapBall C r`: `NTPtzCapAt C η` for the sections of the ball of radius `r`;
  `ntPtzCapBall_p1NLoc`: it holds for every `r` for `p1NLoc` and `NTCentre.std`;
* **`ntPtz_Z1`**: `NTPtdZ1 I v` for every input `I` and component `v`, under `NTCapBall` and
  `NTPtzCapBall` on the ball of radius `ntPtdRad`;
* **`ntPtz_Z1_std`**: the same for `p1NLoc` and `NTCentre.std`, with no further hypothesis;
* **`ntPtz_coreZ_std`**: `PFCore` for the filled section of a chart at `NTCentre.std` with
  `p1NLoc`, from inputs and the Fredholm property of `S_a + D N(x)` alone;
* **`ntPtz_witness_sphTree2`**, **`ntPtz_witness_chain3`**: on the charts at `ntCentre2`,
  `ntCentre3` with `p1NLoc` there are inputs for which the first identity on `a = 0` holds at
  every component, and `PFCore` follows from the Fredholm property alone (`NTPtzHolds`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The hypothesis on a ball -/

section Cap

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`NTPtzCapAt` on the ball of radius `r`**: for every `x` with `‖x‖ < r` and every
continuous section `η` represented by `x`. -/
def NTPtzCapBall (r : ℝ) : Prop :=
  ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ η : Section E2 T.X, IsContSection c.fold η →
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 → NTPtzCapAt C η

/-- **`NTPtzCapBall` for `p1NLoc` and the centre `NTCentre.std`**, for every radius. -/
theorem ntPtzCapBall_p1NLoc {main : Finset (Fin (T.k + 1))}
    {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts} (C : NTChart T (NTCentre.std T main h))
    (hL : C.L = p1NLoc) (r : ℝ) : NTPtzCapBall C r :=
  fun _ _ η _ _ => ntPtzCapAt_p1NLoc C hL η

end Cap

/-! ## 2. The first identity on `a = 0` -/

section Z1

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "CA" v => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) hcap v
local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)
local notation "SB" v => S2Q.qSecSc (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "FS" v => S2Q.qFibSc jStd (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "R1" v => ntR₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_isScSubspace_Eu C) (ntEu_le C)
local notation "Q1" v => ntQ₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_formsDense C)

variable {C hcap} in
/-- **The first identity on `a = 0` at the component `v`**:
`qFᵥ(R₁ᵥ x) = Q₁ᵥ ntN x + K₁ᵥ x` on the ball of radius `ntPtdRad`, for every input, when the
supports of the node cut-offs (`NTCapBall`) and the caps of height `21/25` of the components
(`NTPtzCapBall`) lie in the affine region of the chart for the sections of the ball. -/
theorem ntPtz_Z1 {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι)
    (hb : NTCapBall C (ntPtdRad C hcap)) (hk : NTPtzCapBall C (ntPtdRad C hcap))
    (v : Fin (T.k + 1)) : NTPtdZ1 I v := by
  intro x (hx : ‖x‖ < ntPtdRad C hcap)
  obtain ⟨η, hc, -, hr, -⟩ := (mem_ntEu_iff C).1 x.2
  have hK := hk x hx η hc hr
  have hc' := ntCompSec_cont c v hc
  have hR : IsRep (A := CA v) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntCompSec T v η)
      ((R1 v) 0 x).1 :=
    ntR₁B_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono hr
  have hball : (R1 v) 0 x ∈ ball (0 : (SB v) 0) (S2Q.qRad (c.contMDiff_u v) (HD v) jStd C.L) :=
    ball_subset_ball (S2Q.qRegRad_le_rad jStd C.L (c.contMDiff_u v) (HD v))
      (ntPtd_R₁_mem C hcap hx v)
  have hL := S2Q.qF_rep_ball jStd C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v) C.δ C.h0
    C.hmono hc' hball hR
  have hN := ntN_rep C hcap (hx.trans_le (ntPtdRad_le C hcap)) hc hr (hb x hx η hc hr)
  have hD := ntDN_rep C (ntLD C) x hc hr
  have hQN := ntQ₁B_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono hN
  have hQD := ntQ₁B_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono hD
  have hdiff := hL.sub (hQN.sub hQD)
  have hT := (I v).disc hc' hR
  have key : (ntFiQ C hcap v ((R1 v) 0 x)).1 -
      (((Q1 v) 0 (ntN C hcap x)).1 - ((Q1 v) 0 (ntD C 0 x)).1) = ((I v).D 0 ((R1 v) 0 x)).1 := by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => jk.1.elim0)
    obtain ⟨n, d, k⟩ := o
    refine H_ext_ae ((hdiff.1 n d k).trans (EventuallyEq.trans ?_ (hT n d k).symm))
    filter_upwards [ae_disc_or_ext] with p hp
    rcases hp.2 with hpD | hpE
    · simp only [formDiscRep]
      erw [ntPtz_formAt_sub, ntPtz_formAt_sub]
      congr 2
      rcases ho : (ntCompEquiv C.ntAtlas v).symm n with i | b
      · have hcen : (CA v).center n = ntCompCen (A := C.ntAtlas) (Sum.inl i) := by
          rw [ntCompAtlas_center, ho]
        have hsc : (CA v).ε n = C.A.ε i.1 := by rw [ntCompAtlas_ε, ho]; rfl
        have hz : C.A.center i.1 = NTSph.comp T.k v (ntCompCen (A := C.ntAtlas) (Sum.inl i)) :=
          ntCompCen_inl (A := C.ntAtlas) i
        rw [hcen, hsc]
        exact congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single d 1))
          (ntPtz_pt C v hK i.1 hz hpD)
      · have hcen : (CA v).center n = ntSignPt b.1 := by rw [ntCompAtlas_center, ho]; rfl
        have hsc : (CA v).ε n = 1 := by rw [ntCompAtlas_ε, ho]; rfl
        rw [hcen, hsc]
        exact congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single d 1))
          (ntPtz_pt_node C v η b.2 hpD)
    · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
      simp [formDiscRep, h0']
  rw [ntPtdK₁v_apply]
  refine Subtype.ext ?_
  change (ntFiQ C hcap v ((R1 v) 0 x)).1 =
    ((Q1 v) 0 (ntN C hcap x)).1 + (((I v).D 0 ((R1 v) 0 x)).1 - ((Q1 v) 0 (ntD C 0 x)).1)
  rw [← key]
  abel

end Z1

/-! ## 3. Charts at the standard centres with `p1NLoc` -/

section Std

variable {m : ℕ} {T : SphTree m} {main : Finset (Fin (T.k + 1))}
  {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T main h)) (hcap : NTNodeDiscs (NTCentre.std T main h))

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

variable {C hcap} in
/-- **The first identity on `a = 0` at every component** of a chart at `NTCentre.std` with
`p1NLoc`, for every input. -/
theorem ntPtz_Z1_std (hL : C.L = p1NLoc) {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι)
    (v : Fin (T.k + 1)) : NTPtdZ1 I v :=
  ntPtz_Z1 I (ntCapBall_p1NLoc C hL _) (ntPtzCapBall_p1NLoc C hL _) v

variable {C hcap} in
/-- **`PFCore` for the filled section of a chart at `NTCentre.std` with `p1NLoc`**: for inputs
on the components and smooth points `eⱼ`, when the operators `S_a + D N(x)` on level `0` are
Fredholm of index `d` at the smooth points of the domain, the filled section satisfies `PFCore`
on `{‖a‖ < ntA0 C} × {‖x‖ < ntPtdRad C hcap}` with the index `d + 2 T.k`. -/
theorem ntPtz_coreZ_std (hL : C.L = p1NLoc) {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι)
    {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) {d : ℤ}
    (HF : ∀ a : VV, ‖a‖ < ntA0 C → ∀ x : (ntEuSc C) 0, ‖x‖ < ntPtdRad C hcap →
      x ∈ (ntEuSc C).smooth →
      (ppOp (ntS C) (ntDiscN C hcap) 0 a x).IsFredholm ∧
        fredholmIndex (ppOp (ntS C) (ntDiscN C hcap) 0 a x) = d) :
    PFCore VV (ppDom VV (ntEuSc C) (ntA0 C) WW) (ntFill C hcap e) (d + 2 * T.k) :=
  ntPtd_coreZ I he (ntPtz_Z1_std hL I) (ntCapBall_p1NLoc C hL _) HF

end Std

/-! ## 4. Witnesses -/

section Witness

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **The patching of a chart with the first identity on `a = 0`**: there are inputs on the
components for which `NTPtdZ1` holds at every component, and for which, for all smooth points
`eⱼ`, the Fredholm property of index `d` of `S_a + D N(x)` gives `PFCore` with the index
`d + 2 T.k`. -/
def NTPtzHolds : Prop :=
  ∃ (ι : Fin (T.k + 1) → ℕ) (I : NTPtdInputs C hcap ι), (∀ v, NTPtdZ1 I v) ∧
    ∀ (e : Fin T.k → SC 0), (∀ j, e j ∈ (SC).smooth) → ∀ d : ℤ,
      (∀ a : VV, ‖a‖ < ntA0 C → ∀ x : (ntEuSc C) 0, ‖x‖ < ntPtdRad C hcap →
        x ∈ (ntEuSc C).smooth →
        (ppOp (ntS C) (ntDiscN C hcap) 0 a x).IsFredholm ∧
          fredholmIndex (ppOp (ntS C) (ntDiscN C hcap) 0 a x) = d) →
      PFCore VV (ppDom VV (ntEuSc C) (ntA0 C) WW) (ntFill C hcap e) (d + 2 * T.k)

/-- `NTPtzHolds` on a chart at the centre `NTCentre.std` with the local addition `p1NLoc`. -/
theorem ntPtzHolds_std {main : Finset (Fin (T.k + 1))}
    {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts} (C : NTChart T (NTCentre.std T main h))
    (hcap : NTNodeDiscs (NTCentre.std T main h)) (hL : C.L = p1NLoc) : NTPtzHolds C hcap := by
  obtain ⟨ι, ⟨I⟩⟩ := ntPtd_inputs C hcap nt_std_main_id
  exact ⟨ι, I, ntPtz_Z1_std hL I, fun _ he _ HF => ntPtz_coreZ_std hL I he HF⟩

/-- **Witness on `sphTree2`** at the centre `ntCentre2` with the local addition `p1NLoc`. -/
theorem ntPtz_witness_sphTree2 :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      NTPtzHolds C hcap := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, ntNodeDiscs_centre2, hL, ntPtzHolds_std C ntNodeDiscs_centre2 hL⟩

/-- **Witness on `chain3`** at the centre `ntCentre3` with the local addition `p1NLoc`. -/
theorem ntPtz_witness_chain3 :
    ∃ (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3), C.L = p1NLoc ∧
      NTPtzHolds C hcap := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_chain3
  exact ⟨C, ntNodeDiscs_centre3, hL, ntPtzHolds_std C ntNodeDiscs_centre3 hL⟩

end Witness

end GWMemoir
