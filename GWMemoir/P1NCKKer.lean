import GWMemoir.P1NCLFred
import GWMemoir.P1NCKNeck
import GWMemoir.P1NCKDisc
import GWMemoir.P1NCKSph

/-!
# The kernel of the Cauchy–Riemann operator along the centre of a ghost-bubble chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Theorem 1.12 (p. 9), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at the
centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`.

The operator `p1nclD` of `GWMemoir.P1NCLRep` is the Cauchy–Riemann operator along `u₀` on
`E_{u₀}`, with values in the fibre blocks.  This file identifies its kernel on level `0` with
the holomorphic fields along `u₀` (`GWMemoir.P1NCHol`): the fields which are holomorphic vector
fields of `S²` on the main sphere and constant on the ghost sphere.

## The kernel consists of holomorphic fields

Let `D x = 0`, `η = η_x`.

* On the disc cores the rows vanish at every point (`p1nck_disc_twist_zero`), so the reading of
  `η` in the disc chart satisfies the Cauchy–Riemann equation.  For a disc on the main sphere
  the reading is `s2C z (p1ncMain η)` and the equation is `D c̃ J̃ = J̃ D c̃`; for a disc on the
  ghost sphere it is `η ∘ inr ∘ ψ_z⁻¹` and `η ∘ inr` is holomorphic with values in
  `(T_{e₂}S², J₀)`.
* On the neck cores `ζ = χ Γ⁻¹ η` is holomorphic (`p1nck_neck_holo`); `χ = 1` near the points
  of the necks, so on the main sphere `ζ` is the reading of `η` in the chart of `S²` at `e₂`,
  and on the ghost sphere `ζ = η`.
* Hence the readings `p1kF (±1)` of `p1ncMain η` in the holomorphic charts are complex
  differentiable off the nodal point (`p1nck_F_iff`); the chart `σ₊` does not contain the
  nodal point, and in `σ₋` the singularity at `0` is removable by continuity.
* On the ghost sphere `η` is continuous and holomorphic off the nodal point, hence constant
  (`eq_const_of_holo_off_pt2`).

## The holomorphic fields are in the kernel

For a holomorphic field the readings in the charts of `S²` satisfy the Cauchy–Riemann equation
(`p1nck_F_iff`), so the disc rows vanish almost everywhere (`p1nck_disc_row_ae`), and
`½ (dζ + J₀ dζ j) = 0` at the points of the necks, so the neck rows vanish.

## Main results

* **`p1nck_hol_of_ker`**, **`p1nck_ker_of_hol`**: the two inclusions;
* **`p1nck_ker`**: `P1NCLKer (p1nclD N hA δ h0 hmono hD)`;
* `p1nck_ker_factor`: the same for a restriction of the codomain of `p1nclD`;
* **`p1nck_index`**, **`p1nck_transversal`**: a restriction `D'` of the codomain of `p1nclD`
  which is onto on every level (`δ_m < 2π`) is sc-Fredholm of index `4`, and
  `T(a, v) = D' v` is sc-Fredholm of index `6`, onto, with kernel of dimension `6`;
* `p1nck_ker_witness`: the hypotheses of `p1nck_ker` can be met.

## The remaining hypothesis

The disc rows of `p1nclD` are `½ (R v + P R v)`, with `P` the twist by `J_{u₀(z_i)}` and `j`,
and the rows of the different discs and necks are the representatives of one form; the values
of `p1nclD` lie in a proper subspace of the fibre blocks.  `p1nck_index` and
`p1nck_transversal` are therefore stated for a restriction of the codomain: an sc-Banach space
`F'`, an sc-operator `D' : E_{u₀} → F'` and an injective linear map `ι` from `F'₀` to the fibre
blocks of level `0` with `p1nclD = ι ∘ D'` on level `0` (for the fibre
`H^{2+m,δ_m}(u₀*TS² ⊗ Λ^{0,1})`: the blocks which represent an anti-linear form, with `ι` the
inclusion).  The hypothesis which is left is

  `∀ m, Surjective (D' m)`:

for every `m` and every element `y` of `F'_m` there is `v ∈ E_{u₀}` of level `m`
(`H^{3+m,δ_m}`) with `D' v = y`.  With the kernel of dimension `4` this is the Fredholm
property of index `4` of Proposition 4.23 for the operator along `u₀` together with the
vanishing of its cokernel on every level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The discs on the two spheres -/

lemma p1nck_s2J_sq (z : S2) (x w : E2) : s2J jStd z x (s2J jStd z x w) = -w := by
  have h := congrArg (fun T : E2 →L[ℝ] E2 => T w) (s2J_sq jStd z x)
  simpa using h

section Disc

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

/-- The twisted derivative of the disc `i` in terms of its centre. -/
lemma p1nckTw_eq (i : Fin A.nd) (η : Section E2 twoSpheres) (p : ℝ × ℝ) {c : twoSpheres.S}
    (hc : A.center i = c) :
    p1nckTw i η p = fderiv ℝ (p1nckC c η) (twoSpheres.place c (A.ε i) p) +
      s2J jStd (p1NFold c) 0 ∘L fderiv ℝ (p1nckC c η) (twoSpheres.place c (A.ε i) p) ∘L
        jMat (X := twoSpheres) c (twoSpheres.discPt c (A.ε i) p) := by
  subst hc
  rfl

lemma p1nck_place_inl (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.place (Sum.inl z) ε p = sphere3.place z ε p := by
  change extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl z) + _ = extChartAt 𝓘(ℝ, E2) z z + _
  rw [extChartAt_inl_apply]

lemma p1nck_place_inr (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.place (Sum.inr z) ε p = sphere3.place z ε p := by
  change extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22) (Sum.inr z) + _ = extChartAt 𝓘(ℝ, E2) z z + _
  rw [extChartAt_inr_apply]

lemma p1nck_jMat_inl (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    jMat (X := twoSpheres) (Sum.inl z) (twoSpheres.discPt (Sum.inl z) ε p) =
      s2J jStd z (sphere3.place z ε p) := by
  rw [discPt_inl_two]
  erw [jMat_inl_two]
  rfl

lemma p1nck_jMat_inr (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    jMat (X := twoSpheres) (Sum.inr z) (twoSpheres.discPt (Sum.inr z) ε p) =
      s2J jStd z (sphere3.place z ε p) := by
  rw [discPt_inr_two]
  erw [jMat_inr_two]
  rfl

/-- **A disc on the main sphere**: the reading `s2C z (p1ncMain η)` is differentiable at
`place_i(p)`, and `L + J₀ L j̃ = 0` if and only if its derivative commutes with `J̃`. -/
theorem p1nck_main_disc (i : Fin A.nd) {z : S2} (hci : A.center i = Sum.inl z)
    (η : Section E2 twoSpheres) {p : ℝ × ℝ}
    (hd : ∀ k, DifferentiableAt ℝ (cU (p1NAtlas A hA) i k η) p) :
    DifferentiableAt ℝ (s2C z (p1ncMain η)) (sphere3.place z (A.ε i) p) ∧
      (p1nckTw i η p = 0 ↔
        fderiv ℝ (s2C z (p1ncMain η)) (sphere3.place z (A.ε i) p) ∘L
            s2J jStd z (sphere3.place z (A.ε i) p) =
          s2J jStd z (sphere3.place z (A.ε i) p) ∘L
            fderiv ℝ (s2C z (p1ncMain η)) (sphere3.place z (A.ε i) p)) := by
  have h1 := (p1nckC_hasFDerivAt hA i η hd).1
  rw [hci, p1nckC_inl, p1nck_place_inl] at h1
  refine ⟨h1, ?_⟩
  have h0 : s2J jStd (p1NFold (Sum.inl z)) 0 = s2J jStd z (sphere3.place z (A.ε i) p) := by
    obtain ⟨b, -, hJ⟩ := S2DegLin.s2J_rot_const z
    change s2J jStd z 0 = _
    rw [hJ, hJ]
  rw [p1nckTw_eq i η p hci, p1nckC_inl, p1nck_place_inl, p1nck_jMat_inl, h0]
  exact p1nck_tw_iff (p1nck_s2J_sq z _) (p1nck_s2J_sq z _)

/-- **A disc on the ghost sphere**: the reading `η ∘ inr ∘ ψ_z⁻¹` is differentiable at
`place_i(p)`, and `L + J₀ L j̃ = 0` if and only if `L J̃ = J₀ L`. -/
theorem p1nck_ghost_disc (i : Fin A.nd) {z : S2} (hci : A.center i = Sum.inr z)
    (η : Section E2 twoSpheres) {p : ℝ × ℝ}
    (hd : ∀ k, DifferentiableAt ℝ (cU (p1NAtlas A hA) i k η) p) :
    DifferentiableAt ℝ (p1nckC (Sum.inr z) η) (sphere3.place z (A.ε i) p) ∧
      (p1nckTw i η p = 0 ↔
        fderiv ℝ (p1nckC (Sum.inr z) η) (sphere3.place z (A.ε i) p) ∘L
            s2J jStd z (sphere3.place z (A.ε i) p) =
          p1ncJ0 ∘L fderiv ℝ (p1nckC (Sum.inr z) η) (sphere3.place z (A.ε i) p)) := by
  have h1 := (p1nckC_hasFDerivAt hA i η hd).1
  rw [hci, p1nck_place_inr] at h1
  refine ⟨h1, ?_⟩
  have h0 : s2J jStd (p1NFold (Sum.inr z)) 0 = p1ncJ0 := rfl
  rw [p1nckTw_eq i η p hci, p1nck_place_inr, p1nck_jMat_inr, h0]
  exact p1nck_tw_iff (p1nck_s2J_sq z _) p1ncJ0_sq

end Disc

/-! ## 2. The necks -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A)

/-- `χ = 1` near the points of the necks. -/
lemma p1nck_chi_one (j : Fin A.nn) {p : ℝ × ℝ} (hp : A.s0 j < p.1) :
    ∀ᶠ y in 𝓝 (twoSpheres.polar (A.hol j) p), N.χ y = 1 := by
  filter_upwards [p1nck_polar_eventually (A.neck_chart j p hp.le).1 hp] with y hy
  obtain ⟨p', hp', rfl⟩ := hy
  exact N.cut.neck j p' hp'.le

include hA in
/-- **A point of a neck on the main sphere**: `ζ = χ Γ⁻¹ η` is holomorphic there if and only if
the reading of `p1ncMain η` in the chart of `S²` at `e₂` satisfies the Cauchy–Riemann
equation. -/
theorem p1nck_main_neck_iff (η : Section E2 twoSpheres) (j : Fin A.nn) {p : ℝ × ℝ}
    (hp : A.s0 j < p.1) {y : S2} (hy : twoSpheres.polar (A.hol j) p = Sum.inl y) :
    y ∈ (φp).source ∧
    ((MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ndDown N.χ η) (twoSpheres.polar (A.hol j) p) ∧
      ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ndDown N.χ η) (twoSpheres.polar (A.hol j) p)
          (twoSpheres.j.J (twoSpheres.polar (A.hol j) p) w) =
        p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ndDown N.χ η)
          (twoSpheres.polar (A.hol j) p) w)) ↔
      (DifferentiableAt ℝ (s2C (pt 2) (p1ncMain η)) (φp y) ∧
        fderiv ℝ (s2C (pt 2) (p1ncMain η)) (φp y) ∘L s2J jStd (pt 2) (φp y) =
          s2J jStd (pt 2) (φp y) ∘L fderiv ℝ (s2C (pt 2) (p1ncMain η)) (φp y))) := by
  have hsrc : y ∈ (φp).source := by
    have h := p1NFold_polar hA j p
    rw [hy] at h
    exact h
  refine ⟨hsrc, ?_⟩
  have hχ := p1nck_chi_one N j hp
  rw [hy] at hχ
  have hχ' : ∀ᶠ y' in 𝓝 y, N.χ (Sum.inl y') = 1 :=
    (continuous_inl.continuousAt (x := y)).eventually hχ
  have hev : (p1ndDown N.χ η ∘ Sum.inl) =ᶠ[𝓝 y] s2C (pt 2) (p1ncMain η) ∘ φp := by
    filter_upwards [hχ', (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hsrc]
      with y' h1 h2
    change N.χ (Sum.inl y') • tangentCoordChange 𝓘(ℝ, E2) y' (pt 2 : S2) y' (η (Sum.inl y')) =
      s2C (pt 2) (p1ncMain η) (φp y')
    rw [h1, one_smul]
    simp only [s2C]
    rw [(φp).left_inv h2]
    rfl
  rw [hy, p1nck_inl_iff, p1nck_chart_iff hsrc hev p1ncJ0, p1ncJ0_eq]

end Neck

/-! ## 3. The kernel -/

section Ker

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The elements of the kernel are holomorphic fields along `u₀`.** -/
theorem p1nck_hol_of_ker {x : EU 0} (hx : p1nclD N hA δ h0 hmono hD 0 x = 0) :
    P1NCHol (p1NEta hA δ h0 hmono hD x) := by
  obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  obtain ⟨hdisc, hneck⟩ := p1nclD_ker_rep N hA δ h0 hmono hD hx
  set η := p1NEta hA δ h0 hmono hD x with hη
  set ξ := p1ncMain η with hξ
  set ζ := p1ndDown N.χ η with hζ
  have hTw : ∀ (i : Fin A.nd) (p : ℝ × ℝ), p ∈ discD → p1nckTw i η p = 0 := fun i p hp =>
    p1nck_disc_twist_zero hA δ h0 hmono hc hr i (fun d k => hdisc i d k) hp
  have hdc : ∀ (i : Fin A.nd) (p : ℝ × ℝ), p ∈ discD → ∀ k,
      DifferentiableAt ℝ (cU (p1NAtlas A hA) i k η) p := fun i p hp k =>
    p1nck_differentiableAt_cU hA δ h0 hmono hc hr i k hp
  have hrw : IsRep (A := A) ζ (p1ndThDown N.cut δ h0 hmono N.χ_smooth 0 x.1) :=
    p1ndDown_isRep N.cut hA δ h0 hmono N.χ_smooth hr
  have hcw : IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) ζ :=
    isContSection_of_const (q := (pt 2 : S2)) (fun _ => rfl)
      (p1ndDown_cont N.χ_smooth.continuous N.cut hc)
  have hNk : ∀ (j : Fin A.nn) (p : ℝ × ℝ), A.s0 j < p.1 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (twoSpheres.polar (A.hol j) p) ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (twoSpheres.polar (A.hol j) p)
            (twoSpheres.j.J (twoSpheres.polar (A.hol j) p) w) =
          p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (twoSpheres.polar (A.hol j) p) w) :=
    fun j p hp => p1nck_neck_holo (neckSmooth_of_isStdNeck hA) hcw hrw p1ncJ0 p1ncJ0_sq j
      (hneck j) hp
  -- the main sphere off the nodal point
  have hmain : ∀ y : S2, y ≠ pt 2 → ∃ z : S2, y ∈ (extChartAt 𝓘(ℝ, E2) z).source ∧
      DifferentiableAt ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) ∧
      fderiv ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) ∘L s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) =
        s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) ∘L fderiv ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) := by
    intro y hy
    rcases A.cover (Sum.inl y) with ⟨i, p, hp, hyp⟩ | ⟨j, hj | ⟨p, hp, hyp⟩⟩
    · have hpD : p ∈ discD := mem_discD_of_core hp
      rcases hci : A.center i with z | z
      · rw [hci, discPt_inl_two] at hyp
        obtain rfl : y = sphere3.discPt z (A.ε i) p := Sum.inl_injective hyp
        obtain ⟨h1, h2⟩ := p1nck_main_disc hA i hci η (hdc i p hpD)
        have e : extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z (A.ε i) p) =
            sphere3.place z (A.ε i) p := extChartAt_discPt sphere3_chartsOnto z _ p
        refine ⟨z, discPt_mem_source sphere3_chartsOnto z _ p, ?_⟩
        rw [e]
        exact ⟨h1, h2.1 (hTw i p hpD)⟩
      · rw [hci, discPt_inr_two] at hyp
        exact absurd hyp Sum.inl_ne_inr
    · rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
      · rw [h] at hj
        exact absurd (Sum.inl_injective hj) hy
      · rw [h] at hj
        exact absurd hj Sum.inl_ne_inr
    · have hp' : A.s0 j < p.1 := by linarith
      obtain ⟨hsrc, hiff⟩ := p1nck_main_neck_iff N hA η j hp' hyp.symm
      exact ⟨pt 2, hsrc, hiff.1 (hNk j p hp')⟩
  have hFs : ∀ (s : ℝ) (hs : s ^ 2 = 1) (w : ℂ), (holChart s hs).symm w ≠ pt 2 →
      DifferentiableAt ℂ (p1kF s hs ξ) w := by
    intro s hs w hw
    obtain ⟨z, hz, h1, h2⟩ := hmain _ hw
    exact (p1nck_F_iff ξ s hs w z hz).2 ⟨h1, h2⟩
  refine ⟨fun w => hFs 1 _ w ((mem_sig_source_iff _).1 (sig.map_target (mem_univ w))), ?_, ?_⟩
  · -- the chart at the nodal point: a removable singularity
    have hoff : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (p1kF (-1) (by norm_num) ξ) w := by
      intro w hw
      refine hFs (-1) _ w ?_
      rw [tau_neg_eq hw]
      exact (mem_sig_source_iff _).1 (sig.map_target (mem_univ _))
    have hZ : ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ξ y))
        (pt 2) := by
      change ContinuousAt ((fun y : twoSpheres.S => tangentCoordChange 𝓘(ℝ, E2) (p1NFold y)
        (p1NFold (Sum.inl (pt 2))) (p1NFold y) (η y)) ∘ Sum.inl) (pt 2)
      exact (hc (Sum.inl (pt 2))).comp continuous_inl.continuousAt
    have hcont : ContinuousAt (p1kF (-1) (by norm_num) ξ) 0 := by
      refine p1nck_continuousAt_F ξ (-1) (by norm_num) 0 (pt 2) ?_ ?_
      · rw [holChart_neg_symm_zero]; exact mem_extChartAt_source _
      · rw [holChart_neg_symm_zero]; exact hZ
    have hdo : DifferentiableOn ℂ (p1kF (-1) (by norm_num) ξ) (univ \ {0}) := fun w hw =>
      (hoff w hw.2).differentiableWithinAt
    exact differentiableOn_univ.1
      ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff univ_mem).1 ⟨hdo, hcont⟩)
  · -- the ghost sphere
    set f : S2 → E2 := fun y => η (Sum.inr y) with hf
    have hfc : Continuous f := by
      refine continuous_iff_continuousAt.2 fun y => ?_
      have h : ContinuousAt ((fun y' : twoSpheres.S => tangentCoordChange 𝓘(ℝ, E2)
          (p1NFold y') (p1NFold (Sum.inr y)) (p1NFold y') (η y')) ∘ Sum.inr) y :=
        (hc (Sum.inr y)).comp continuous_inr.continuousAt
      refine h.congr (Eventually.of_forall fun y' => ?_)
      exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (pt 2 : S2))
    have hζf : ζ ∘ Sum.inr = f := by
      funext y'
      change N.χ (Sum.inr y') • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2)
        (η (Sum.inr y')) = η (Sum.inr y')
      rw [N.ghost, one_smul]
      exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (pt 2 : S2))
    have H : ∀ y : S2, y ≠ pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y (jStdMap y w) =
          p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y w) := by
      intro y hy
      rcases A.cover (Sum.inr y) with ⟨i, p, hp, hyp⟩ | ⟨j, hj | ⟨p, hp, hyp⟩⟩
      · have hpD : p ∈ discD := mem_discD_of_core hp
        rcases hci : A.center i with z | z
        · rw [hci, discPt_inl_two] at hyp
          exact absurd hyp Sum.inr_ne_inl
        · rw [hci, discPt_inr_two] at hyp
          obtain rfl : y = sphere3.discPt z (A.ε i) p := Sum.inr_injective hyp
          obtain ⟨h1, h2⟩ := p1nck_ghost_disc hA i hci η (hdc i p hpD)
          have hsrc := discPt_mem_source sphere3_chartsOnto z (A.ε i) p
          have hev : f =ᶠ[𝓝 (sphere3.discPt z (A.ε i) p)]
              p1nckC (Sum.inr z) η ∘ extChartAt 𝓘(ℝ, E2) z := by
            filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds hsrc]
              with y' hy'
            have e := congrFun (p1nckC_inr z η) (extChartAt 𝓘(ℝ, E2) z y')
            rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hy'] at e
            exact e.symm
          have e : extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z (A.ε i) p) =
              sphere3.place z (A.ε i) p := extChartAt_discPt sphere3_chartsOnto z _ p
          refine (p1nck_chart_iff hsrc hev p1ncJ0).2 ?_
          rw [e]
          exact ⟨h1, h2.1 (hTw i p hpD)⟩
      · rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
        · rw [h] at hj
          exact absurd hj Sum.inr_ne_inl
        · rw [h] at hj
          exact absurd (Sum.inr_injective hj) hy
      · have hp' : A.s0 j < p.1 := by linarith
        have h := hNk j p hp'
        rw [← hyp] at h
        have h' := (p1nck_inr_iff ζ p1ncJ0 y).1 h
        rwa [hζf] at h'
    exact fun y => eq_const_of_holo_off_pt2 hfc (fun y hy => (H y hy).1) p1ncJ0 p1ncJ0_sq
      (fun y hy => (H y hy).2) y

/-- **The holomorphic fields along `u₀` are in the kernel.** -/
theorem p1nck_ker_of_hol {x : EU 0} (h : P1NCHol (p1NEta hA δ h0 hmono hD x)) :
    p1nclD N hA δ h0 hmono hD 0 x = 0 := by
  obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  set η := p1NEta hA δ h0 hmono hD x with hη
  set ξ := p1ncMain η with hξ
  set ζ := p1ndDown N.χ η with hζ
  obtain ⟨hFp, hFm, hgh⟩ := h
  -- the readings of the field in the charts of `S²`
  have hread : ∀ (s : ℝ) (hs : s ^ 2 = 1), Differentiable ℂ (p1kF s hs ξ) → ∀ z y : S2,
      y ∈ (holChart s hs).source → y ∈ (extChartAt 𝓘(ℝ, E2) z).source →
      DifferentiableAt ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) ∧
      fderiv ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) ∘L s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) =
        s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) ∘L
          fderiv ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) := by
    intro s hs hF z y hys hy
    have hl : (holChart s hs).symm (holChart s hs y) = y := (holChart s hs).left_inv hys
    have h := (p1nck_F_iff ξ s hs (holChart s hs y) z (by rw [hl]; exact hy)).1 (hF _)
    rwa [hl] at h
  have hmain : ∀ z y : S2, y ∈ (extChartAt 𝓘(ℝ, E2) z).source →
      DifferentiableAt ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) ∧
      fderiv ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) ∘L s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) =
        s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) ∘L
          fderiv ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y) := by
    intro z y hy
    by_cases h1 : y ∈ (holChart 1 (by norm_num)).source
    · exact hread 1 _ hFp z y h1 hy
    · have h3 : (1 : ℝ) * (y : E3) 2 = 1 := not_not.1 h1
      have h' : y ∈ (holChart (-1) (by norm_num)).source := by
        change (-1 : ℝ) * (y : E3) 2 ≠ 1
        intro h4; linarith
      exact hread (-1) _ hFm z y h' hy
  have hdc : ∀ (i : Fin A.nd) (p : ℝ × ℝ), p ∈ discD → ∀ k,
      DifferentiableAt ℝ (cU (p1NAtlas A hA) i k η) p := fun i p hp k =>
    p1nck_differentiableAt_cU hA δ h0 hmono hc hr i k hp
  -- the discs
  have hTw : ∀ (i : Fin A.nd), ∀ p ∈ discD, p1nckTw i η p = 0 := by
    intro i p hpD
    rcases hci : A.center i with z | z
    · obtain ⟨-, h2⟩ := p1nck_main_disc hA i hci η (hdc i p hpD)
      have e : extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z (A.ε i) p) =
          sphere3.place z (A.ε i) p := extChartAt_discPt sphere3_chartsOnto z _ p
      have h3 := (hmain z _ (discPt_mem_source sphere3_chartsOnto z (A.ε i) p)).2
      rw [e] at h3
      exact h2.2 h3
    · obtain ⟨-, h2⟩ := p1nck_ghost_disc hA i hci η (hdc i p hpD)
      have hcst : p1nckC (Sum.inr z) η = fun _ => η (Sum.inr (pt 2)) :=
        (p1nckC_inr z η).trans (funext fun x => hgh _)
      refine h2.2 ?_
      rw [hcst, fderiv_fun_const]
      simp
  -- the necks
  have hζc : ζ ∘ Sum.inr = fun _ : S2 => η (Sum.inr (pt 2)) := by
    funext y'
    change N.χ (Sum.inr y') • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2)
      (η (Sum.inr y')) = η (Sum.inr (pt 2))
    rw [N.ghost, one_smul, hgh y']
    exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (pt 2 : S2))
  have hNk : ∀ (j : Fin A.nn) (p : ℝ × ℝ), A.s0 j < p.1 →
      projF p1ncJ0 (dForm ζ) (twoSpheres.polar (A.hol j) p) = 0 := by
    intro j p hp
    refine p1nck_projF_eq_zero p1ncJ0_sq ?_
    rcases hy : twoSpheres.polar (A.hol j) p with y | y
    · obtain ⟨hsrc, hiff⟩ := p1nck_main_neck_iff N hA η j hp hy
      have h := (hiff.2 (hmain (pt 2) y hsrc)).2
      rwa [hy] at h
    · refine ((p1nck_inr_iff ζ p1ncJ0 y).2 ?_).2
      rw [hζc]
      refine ⟨mdifferentiableAt_const, fun w => ?_⟩
      rw [mfderiv_const]
      exact (map_zero p1ncJ0).symm
  change p1nclOp N hA δ h0 hmono 0 x.1 = 0
  refine Prod.ext (funext fun ⟨i, d, k⟩ => ?_) (funext fun ⟨j, k⟩ => ?_)
  · apply H_ext_ae
    filter_upwards [p1nclOp_disc_rep N hA δ h0 hmono hc hr i d k,
      p1nck_disc_row_ae hA δ h0 hmono hc hr i (hTw i) d k,
      val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p h1 h2 h3
    rw [h1, h2]
    exact h3.symm
  · apply H_ext_ae
    filter_upwards [p1nclOp_neck_rep N hA δ h0 hmono hc hr j k,
      val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p h1 h3
    rw [h1]
    refine Eq.trans ?_ h3.symm
    simp only [formNeckRep]
    by_cases hp : A.s0 j < p.1
    · have hz : twoSpheres.formInPolar (fun _ => (pt 2 : S2)) (projF p1ncJ0 (dForm ζ)) (A.hol j)
          (A.node j) p = 0 := by
        unfold NodalSurface.formInPolar
        rw [hNk j p hp]
        exact map_zero _
      rw [hz, map_zero, mul_zero]
      rfl
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      rfl

/-- **The kernel of the Cauchy–Riemann operator along `u₀` is the space of the holomorphic
fields along `u₀`** (vanishing at the stabilization point, as all elements of `E_{u₀}`). -/
theorem p1nck_ker : P1NCLKer hA δ h0 hmono hD (p1nclD N hA δ h0 hmono hD) := fun _ =>
  ⟨p1nck_hol_of_ker N hA δ h0 hmono hD, p1nck_ker_of_hol N hA δ h0 hmono hD⟩

/-- The kernel of `D_{u₀}` is `p1ncK`. -/
theorem p1nck_ker_eq :
    LinearMap.ker (p1nclD N hA δ h0 hmono hD 0 : EU 0 →ₗ[ℝ] (fibreBlocks A δ h0 hmono) 0) =
      p1ncK hA δ h0 hmono hD :=
  (p1nck_ker N hA δ h0 hmono hD).ker_eq

/-- The kernel of `D_{u₀}` has dimension `4`, for `δ₀ < 2π`. -/
theorem p1nck_finrank_ker (hδ0 : δ 0 < 2 * Real.pi) :
    finrank ℝ (LinearMap.ker
      (p1nclD N hA δ h0 hmono hD 0 : EU 0 →ₗ[ℝ] (fibreBlocks A δ h0 hmono) 0)) = 4 := by
  rw [p1nck_ker_eq]
  exact p1ncK_finrank hA δ h0 hmono hD hδ0

/-- **The kernel of a restriction of the codomain**: an sc-operator `D'` on `E_{u₀}` with
`D_{u₀} = ι ∘ D'` on level `0`, `ι` injective, has the kernel `p1ncK`. -/
theorem p1nck_ker_factor {F' : ScBanach} {D' : ScOperator EU F'}
    (ι : F' 0 →ₗ[ℝ] (fibreBlocks A δ h0 hmono) 0) (hι : Injective ι)
    (h : ∀ v, p1nclD N hA δ h0 hmono hD 0 v = ι (D' 0 v)) : P1NCLKer hA δ h0 hmono hD D' :=
  (p1nck_ker N hA δ h0 hmono hD).of_factor ι hι h

/-! ## 4. Index and transversality -/

/-- **Index `4`**: an sc-operator `D'` on `E_{u₀}` with `D_{u₀} = ι ∘ D'` on level `0`, `ι`
injective, which is onto on every level, is sc-Fredholm of index `4`, for weights below
`2π`. -/
theorem p1nck_index (hδ : ∀ m, δ m < 2 * Real.pi) {F' : ScBanach} {D' : ScOperator EU F'}
    (ι : F' 0 →ₗ[ℝ] (fibreBlocks A δ h0 hmono) 0) (hι : Injective ι)
    (h : ∀ v, p1nclD N hA δ h0 hmono hD 0 v = ι (D' 0 v)) (hs : ∀ m, Surjective (D' m)) :
    IsScFredholm D' ∧ scIndex D' = 4 :=
  p1ncl_index hA δ h0 hmono hD hδ D' (p1nck_ker_factor N hA δ h0 hmono hD ι hι h) hs

/-- **The linearization `T(a, v) = D' v` at the centre of the chart**, for an sc-operator `D'`
on `E_{u₀}` with `D_{u₀} = ι ∘ D'` on level `0`, `ι` injective, which is onto on every level:
`T` is sc-Fredholm of index `6` on `ℂ ⊕ E_{u₀}`, the elements `(0, v)` of its kernel are
holomorphic fields, `T` is onto, its kernel has dimension `6`, the holomorphic fields form a
space of dimension `4` in the kernel, and every `a ∈ ℂ` is the first component of an element of
the kernel. -/
theorem p1nck_transversal (hδ : ∀ m, δ m < 2 * Real.pi) {F' : ScBanach}
    {D' : ScOperator EU F'} (ι : F' 0 →ₗ[ℝ] (fibreBlocks A δ h0 hmono) 0) (hι : Injective ι)
    (h : ∀ v, p1nclD N hA δ h0 hmono hD 0 v = ι (D' 0 v)) (hs : ∀ m, Surjective (D' m)) :
    IsScFredholm (p1nclT ℂ D') ∧ scIndex (p1nclT ℂ D') = 6 ∧
      P1NCKerHol hA δ h0 hmono hD (p1nclT ℂ D') ∧
      Surjective (p1nclT ℂ D' 0) ∧
      finrank ℝ (LinearMap.ker
        (p1nclT ℂ D' 0 : ((ScBanach.const ℂ).prod EU) 0 →ₗ[ℝ] F' 0)) = 6 ∧
      finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
      (∀ v ∈ p1ncK hA δ h0 hmono hD, p1nclT ℂ D' 0 ((0 : ℂ), v) = 0) ∧
      ∀ a : ℂ, ∃ v : EU 0, p1nclT ℂ D' 0 (a, v) = 0 :=
  p1ncl_transversal hA δ h0 hmono hD hδ D' (p1nck_ker_factor N hA δ h0 hmono hD ι hι h) hs

end Ker

/-! ## 5. The hypotheses can be met -/

/-- **The hypotheses of `p1nck_ker` can be met**: an atlas with the standard neck charts, the
weights `δ_m = π − 1/(m+2)` (below `2π`), the density of the smooth sections and the data of
the operator; for them the kernel of `D_{u₀}` is `p1ncK`, of dimension `4`. -/
theorem p1nck_ker_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
      (N : P1NCLData A), (∀ m, δ m < 2 * Real.pi) ∧
        P1NCLKer hA δ h0 hmono hD (p1nclD N hA δ h0 hmono hD) ∧
        finrank ℝ (LinearMap.ker (p1nclD N hA δ h0 hmono hD 0 :
          (p1NEuSc hA δ h0 hmono hD) 0 →ₗ[ℝ] (fibreBlocks A δ h0 hmono) 0)) = 4 := by
  obtain ⟨A, hA, hG, -, hD, -⟩ := p1n_exists_chart
  obtain ⟨N⟩ := p1ncl_nonempty_data hA (nonempty_glueDataN hG twoSpheres_target)
  have hδ : ∀ m, nodeWeights m < 2 * Real.pi := nodeWeights_spec.2.2
  exact ⟨A, hA, nodeWeights, nodeWeights_spec.1.le, nodeWeights_spec.2.1, hD, N, hδ,
    p1nck_ker N hA _ _ _ hD, p1nck_finrank_ker N hA _ _ _ hD (hδ 0)⟩

end GWMemoir
