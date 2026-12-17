import GWMemoir.NTPtdG2

/-!
# The patching data of the filled section of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, for the filled
section `f̃ = ntFill C hcap e` of a tree chart `C : NTChart T c` with gluing parameters
`a ∈ V = ℂ^{T.k}`, written as `f̃(a, x) = S_a x + N(x) + c(a)` (`GWMemoir.nt_fill_eq`); the
generalization of `GWMemoir.P1NCTFill` §3 from one node to the nodes of a tree.

## The data (`GWMemoir.PPatchData`)

* `S = ntS C`, `N = ntDiscN C hcap` (`C^∞` level maps, `GWMemoir.ntPtd_lacLvl_N`),
  `c = ntc C e`, `r = ntA0 C`, `W` the ball of radius `ntPtdRad C hcap ≤ ntRad C hcap`;
* the ambient space: the blocks of `C.A`, `ι = ntIota C` (reflects the levels, closed
  embedding on every level);
* `M₁ = ∏ᵥ qFᵥ` over the components (`ntPtdM₁`), from inputs `NTMainInput` with the glue data
  `ntFiGlue`; `R₁ = (R₁ᵥ)ᵥ`, `S₁ = Σᵥ S₁ᵥ`, `Q₁ = (Q₁ᵥ)ᵥ`, `K₁ = (D₁ᵥ R₁ᵥ − Q₁ᵥ D')ᵥ`,
  `c₁ = 0`;
* `M₂ = ∏ⱼ T⁽ʲ⁾` over the nodes on `{‖a‖ < ntA0 C}` (`ntPtdM₂`), `e₂ = e`,
  `R₂ = (χ₄ⱼ Γ⁻¹)ⱼ`, `S₂ = Σⱼ χ₃ⱼ Γ`, `Q₂ = (χ₄ⱼ Γ⁻¹)ⱼ`, `K₂ = (D R₂ⱼ − Q₂ⱼ D')ⱼ`,
  `c₂ = (T⁽ʲ⁾_0 eⱼ)ⱼ`;
* the partition `S₁ R₁ + S₂ R₂ = ι` (`GWMemoir.ntPtd_partition`).

## Main results

* `ntPtdData I he h1 h2`: the data, from the identities `NTPtdI1 I e v` for every component and
  `NTPtdI2 C hcap e j` for every node; **`ntPtdDataZ`**: the same from `NTPtdZ1` (the first
  identity on `a = 0`) and `NTCapBall C (ntPtdRad C hcap)`, the second identity being
  `GWMemoir.ntPtd_I2`;
* **`ntPtd_core`**, **`ntPtd_coreZ`**: `PFCore` for `f̃` on
  `{‖a‖ < ntA0 C} × {‖x‖ < ntPtdRad C hcap}` with index `d + 2 T.k`, when moreover the operators
  `S_a + D N(x)` on level `0` are Fredholm of index `d` at the smooth points of the domain;
* **`ntPtd_witness_sphTree2`**, **`ntPtd_witness_chain3`**: on the charts at `ntCentre2`,
  `ntCentre3` with `p1NLoc` there are inputs on every component, `NTCapBall` holds, the second
  identity holds at every node, and the first identity holds on the part of the gluing
  parameters at every component (`NTPtdHolds`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

section Data

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)
local notation "SB" v => S2Q.qSecSc (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "FS" v => S2Q.qFibSc jStd (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "FC" => fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- The dimension of the space of gluing parameters is `2 T.k`. -/
lemma ntPtd_finrank : Module.finrank ℝ VV = 2 * T.k := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.finrank_real_complex, smul_eq_mul, mul_comm]

lemma ntPtd_isOpen_W : IsOpen WW := isOpen_lt continuous_norm continuous_const

/-- **The filled section in the form `S_a x + N(x) + c(a)` is sc-smooth on the domain.** -/
theorem ntPtd_isScSmooth {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) :
    IsScSmooth (ppDom VV (ntEuSc C) (ntA0 C) WW) (ppMap (ntS C) (ntDiscN C hcap) (ntc C e)) := by
  rw [← nt_fill_eq]
  exact (isScSmooth_ntFill C hcap he).of_subset
    (isScDomain_parU.inter_isOpen ((ntPtd_isOpen_W C hcap).preimage continuous_snd))
    inter_subset_left

variable {C hcap} in
/-- **The patching data of the filled section of a tree chart**, from the identities at the
components and at the nodes. -/
def ntPtdData {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (h1 : ∀ v, NTPtdI1 I e v) (h2 : ∀ j, NTPtdI2 C hcap e j) :
    PPatchData VV (ntEuSc C) (ntFib C) (blocks C.A C.δ C.h0 C.hmono)
      (finPiSc fun v => SB v) (finPiSc fun v => FS v)
      (finPiSc fun _ : Fin T.k => SC) (finPiSc fun _ : Fin T.k => FC) where
  S := ntS C
  N := ntDiscN C hcap
  c := ntc C e
  r := ntA0 C
  W := WW
  M₁ := ntPtdM₁ I
  M₂ := ntPtdM₂ C
  ι := ntIota C
  R₁ := ntPtdR₁ C hcap
  R₂ := ntPtdR₂ C
  S₁ := ntPtdS₁ C hcap
  S₂ := ntPtdS₂ C
  Q₁ := ntPtdQ₁ C hcap
  Q₂ := ntPtdQ₂ C
  K₁ := ntPtdK₁ I
  K₂ := ntPtdK₂ C
  e₂ := e
  c₁ := 0
  c₂ := fun j => (ntFiMod C j).M.T 0 0 (e j)
  hr := ntA0_pos C
  hW := ntPtd_isOpen_W C hcap
  hW0 := by
    change ‖(0 : (ntEuSc C) 0)‖ < _
    rw [norm_zero]; exact ntPtdRad_pos C hcap
  hN := ntPtd_lacLvl_N C hcap
  hc := ntc_smooth C he
  hf := ntPtd_isScSmooth C hcap he
  he₂ := nt_pi_mem_smooth.2 he
  hc₁ := (finPiSc fun v => FS v).smooth.zero_mem
  hc₂ := nt_pi_mem_smooth.2 fun j => ((ntFiMod C j).M.T 0).map_smooth (he j)
  hι := ntIota_reflect C
  hιe := ntIota_isClosedEmbedding C
  hS := ntPtd_partition C hcap
  hW₁ := fun _ hx => ntPtd_R₁_mem_U I hx
  hI₁ := fun p hp => by
    rw [add_zero, ← nt_fill_eq]
    exact funext fun v => h1 v p hp
  hI₂ := fun p hp => by
    rw [← nt_fill_eq]
    exact funext fun j => h2 j p hp

variable {C hcap} in
/-- **The patching data from the first identity on `a = 0`** at every component and
`NTCapBall`; the second identity is `GWMemoir.ntPtd_I2`. -/
def ntPtdDataZ {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (hz : ∀ v, NTPtdZ1 I v) (hb : NTCapBall C (ntPtdRad C hcap)) :
    PPatchData VV (ntEuSc C) (ntFib C) (blocks C.A C.δ C.h0 C.hmono)
      (finPiSc fun v => SB v) (finPiSc fun v => FS v)
      (finPiSc fun _ : Fin T.k => SC) (finPiSc fun _ : Fin T.k => FC) :=
  ntPtdData I he (fun v => ntPtd_I1_of e (hz v)) fun j => ntPtd_I2 C hcap hb e j

variable {C hcap} in
/-- The section of the data is the filled section. -/
lemma ntPtdData_f {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (h1 : ∀ v, NTPtdI1 I e v) (h2 : ∀ j, NTPtdI2 C hcap e j) :
    (ntPtdData I he h1 h2).f = ntFill C hcap e :=
  (nt_fill_eq C hcap e).symm

variable {C hcap} in
/-- The domain of the data is `{‖a‖ < ntA0 C} × {‖x‖ < ntPtdRad C hcap}`, inside `ntDom`. -/
lemma ntPtdData_U {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (h1 : ∀ v, NTPtdI1 I e v) (h2 : ∀ j, NTPtdI2 C hcap e j) :
    (ntPtdData I he h1 h2).U = ppDom VV (ntEuSc C) (ntA0 C) WW := rfl

lemma ntPtd_dom_subset : ppDom VV (ntEuSc C) (ntA0 C) WW ⊆ ntDom C hcap :=
  fun _ hp => ⟨hp.1, (show _ < _ from hp.2).trans_le (ntPtdRad_le C hcap)⟩

variable {C hcap} in
/-- **Propositions 4.7, 4.23 and 4.25 for the filled section of a tree chart**: for smooth
points `eⱼ`, inputs on the components and the two identities, and when the operators
`S_a + D N(x)` on level `0` are Fredholm of index `d` at the smooth points of the domain, the
filled section satisfies `PFCore` on `{‖a‖ < ntA0 C} × {‖x‖ < ntPtdRad C hcap}` with the index
`d + 2 T.k`. -/
theorem ntPtd_core {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (h1 : ∀ v, NTPtdI1 I e v) (h2 : ∀ j, NTPtdI2 C hcap e j)
    {d : ℤ}
    (HF : ∀ a : VV, ‖a‖ < ntA0 C → ∀ x : (ntEuSc C) 0, ‖x‖ < ntPtdRad C hcap →
      x ∈ (ntEuSc C).smooth →
      (ppOp (ntS C) (ntDiscN C hcap) 0 a x).IsFredholm ∧
        fredholmIndex (ppOp (ntS C) (ntDiscN C hcap) 0 a x) = d) :
    PFCore VV (ppDom VV (ntEuSc C) (ntA0 C) WW) (ntFill C hcap e) (d + 2 * T.k) := by
  have h := (ntPtdData I he h1 h2).core (d := d) fun a ha x hx hxs => HF a ha x hx hxs
  rw [ntPtdData_f, ntPtd_finrank] at h
  exact_mod_cast h

variable {C hcap} in
/-- **`PFCore` for the filled section of a tree chart from the first identity on `a = 0`**:
inputs on the components, `NTPtdZ1` at every component, `NTCapBall`, and the Fredholm property
of index `d` of `S_a + D N(x)` give `PFCore` with the index `d + 2 T.k`. -/
theorem ntPtd_coreZ {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (hz : ∀ v, NTPtdZ1 I v) (hb : NTCapBall C (ntPtdRad C hcap))
    {d : ℤ}
    (HF : ∀ a : VV, ‖a‖ < ntA0 C → ∀ x : (ntEuSc C) 0, ‖x‖ < ntPtdRad C hcap →
      x ∈ (ntEuSc C).smooth →
      (ppOp (ntS C) (ntDiscN C hcap) 0 a x).IsFredholm ∧
        fredholmIndex (ppOp (ntS C) (ntDiscN C hcap) 0 a x) = d) :
    PFCore VV (ppDom VV (ntEuSc C) (ntA0 C) WW) (ntFill C hcap e) (d + 2 * T.k) :=
  ntPtd_core I he (fun v => ntPtd_I1_of e (hz v)) (fun j => ntPtd_I2 C hcap hb e j) HF

end Data

/-! ## Witnesses -/

section Witness

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ
local notation "Q1" v => ntQ₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_formsDense C)

/-- **The proved part of the patching on a chart**: inputs on every component, `NTCapBall`,
the second identity at every node for every `e`, and `Q₁ᵥ` killing the part of the gluing
parameters at every component. -/
def NTPtdHolds : Prop :=
  0 < ntPtdRad C hcap ∧ 0 < ntA0 C ∧
    (∃ ι : Fin (T.k + 1) → ℕ, Nonempty (NTPtdInputs C hcap ι)) ∧
    NTCapBall C (ntPtdRad C hcap) ∧
    (∀ (e : Fin T.k → SC 0) (j : Fin T.k), NTPtdI2 C hcap e j) ∧
    ∀ (e : Fin T.k → SC 0) (v : Fin (T.k + 1)) (p : (parDom VV (ntEuSc C)) 0),
      ‖p.1‖ < ntA0 C → (Q1 v) 0 (ntGl C e p) = 0

/-- `NTPtdHolds` on a chart at the centre `NTCentre.std` with the local addition `p1NLoc`. -/
theorem ntPtdHolds_std {main : Finset (Fin (T.k + 1))}
    {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts} (C : NTChart T (NTCentre.std T main h))
    (hcap : NTNodeDiscs (NTCentre.std T main h)) (hL : C.L = p1NLoc) : NTPtdHolds C hcap := by
  have hb := ntCapBall_p1NLoc C hL (ntPtdRad C hcap)
  exact ⟨ntPtdRad_pos C hcap, ntA0_pos C, ntPtd_inputs C hcap nt_std_main_id, hb,
    fun e j => ntPtd_I2 C hcap hb e j, fun e v _ hp => ntPtd_glue1 C hcap e v hp⟩

/-- **Witness on `sphTree2`** at the centre `ntCentre2` with the local addition `p1NLoc`. -/
theorem ntPtd_witness_sphTree2 :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      NTPtdHolds C hcap := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, ntNodeDiscs_centre2, hL, ntPtdHolds_std C ntNodeDiscs_centre2 hL⟩

/-- **Witness on `chain3`** at the centre `ntCentre3` with the local addition `p1NLoc`. -/
theorem ntPtd_witness_chain3 :
    ∃ (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3), C.L = p1NLoc ∧
      NTPtdHolds C hcap := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_chain3
  exact ⟨C, ntNodeDiscs_centre3, hL, ntPtdHolds_std C ntNodeDiscs_centre3 hL⟩

end Witness

end GWMemoir
