import GWMemoir.P1NN109

/-!
# Sections depending sc-smoothly on a parameter, at a moving point of a disc

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Lemma 3.15 (pp. 57, 73).

Let `u : X → Q` be smooth on a nodal surface, `A` an atlas of sections along `u`, `S` an
sc-Banach space, and `x ↦ η_x`, `x ∈ S`, a family of continuous sections along `u` represented by
`Y(x)`, `Y` sc-smooth into the blocks of `A`.  For a disc `i` with centre `z` the reading is
`R(x, X) = Γ η_x(φ_z⁻¹ X)`.

* `p1ng1Cr i`: the image of the open core of the disc `i` in the chart at its centre;
* **`p1ng1Fam_isScSmooth`**: `(X, x) ↦ R(x, X)` is sc-smooth near every point of the core;
* **`p1ng1Fam_continuousAt`**: `R` is `C¹` in `X` on the core, `R` and `D_X R` are continuous in
  `(x, X)`.

So the family satisfies the hypotheses of `GWMemoir.p1ng1_sharp`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam)
open GWMemoir.Reparam255 GWMemoir.Reparam255Disc GWMemoir.Cor255

noncomputable section

namespace GWMemoir

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (E) in
/-- The coordinates `k` of a disc block: `∏ₖ H^{3+m,δ_m}(ℝ × S¹)`. -/
abbrev p1ng1B : ScBanach := finPiSc fun _ : Fin (Module.finrank ℝ E) => Zs δ h0 hmono 3

variable (E) in
/-- The evaluation at a point of the strip, coordinate by coordinate. -/
def p1ng1Ev (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) : (p1ng1B E δ h0 hmono) 0 →L[ℝ] E :=
  ∑ k : Fin (Module.finrank ℝ E),
    ((p1emEv q₀ hq₀).comp (ContinuousLinearMap.proj k)).smulRight (Module.finBasis ℝ E k)

lemma p1ng1Ev_apply (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) (w : (p1ng1B E δ h0 hmono) 0) :
    p1ng1Ev E δ h0 hmono q₀ hq₀ w = ∑ k, p1emEv q₀ hq₀ (w k) • Module.finBasis ℝ E k := by
  simp [p1ng1Ev]
  rfl

theorem p1ng1Ev_isScSmooth (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) :
    IsScSmooth (E := p1ng1B E δ h0 hmono) (F := ScBanach.const E) univ
      (p1ng1Ev E δ h0 hmono q₀ hq₀) :=
  IsScSmooth.of_contDiffOn_levels_finiteDimensional_text (isScDomain_univ _) fun l =>
    ((p1ng1Ev E δ h0 hmono q₀ hq₀).comp ((p1ng1B E δ h0 hmono).toBase l)).contDiff.contDiffOn

/-- The disc blocks `(v_{i,k})_k` at level `m`. -/
def p1ng1Bl (i : Fin A.nd) : ScOperator (blocks A δ h0 hmono) (p1ng1B E δ h0 hmono) where
  lvl m := ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => (Neck.scCyl δ h0 hmono) m)
      (i, k)).comp
    (ContinuousLinearMap.fst ℝ
      ((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Neck.scCyl δ h0 hmono) m)
      ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylC δ h0 hmono) m))
  incl_comm _ _ := rfl

/-- The image of the open core in the chart at the centre of the disc `i`. -/
def p1ng1Cr (A : SectionAtlas (E := E) X u) (i : Fin A.nd) : Set E2 :=
  placeInv (X := X) (A.center i) (A.ε i) ⁻¹' p1g23Core

lemma isOpen_p1ng1Cr (i : Fin A.nd) : IsOpen (p1ng1Cr A i) :=
  isOpen_p1g23Core.preimage (contDiff_placeInv _ _).continuous

/-- **The family read in the disc `i`.** -/
def p1ng1Fam {S : ScBanach} (A : SectionAtlas (E := E) X u) (i : Fin A.nd)
    (η : S 0 → Section E X) (x : S 0) : E2 → E := p1nzRd u (A.center i) (η x)

variable {S : ScBanach} {η : S 0 → Section E X} {Y : S 0 → (blocks A δ h0 hmono) 0}

/-- **The family at a moving point of a disc is sc-smooth.** -/
theorem p1ng1Fam_isScSmooth (hu : Continuous u) (hc : ∀ x, IsContSection u (η x))
    (hr : ∀ x, IsRep (η x) (Y x)) (hY : IsScSmooth univ Y) (i : Fin A.nd) {B : Set E2}
    (hB : IsOpen B) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hBρ : ∀ X' ∈ B, dist (placeInv (X := X) (A.center i) (A.ε i) X') q₀ < ρ)
    (hD' : ball q₀ (2 * ρ) ⊆ discD) :
    IsScSmooth (F := ScBanach.const E) (famDom S B)
      (fun w : ((ScBanach.const E2).prod S) 0 => p1ng1Fam A i η w.2 w.1) := by
  set q : E2 → ℝ × ℝ := placeInv (X := X) (A.center i) (A.ε i) with hq
  have hqs : ContDiffOn ℝ ∞ q B := (contDiff_placeInv _ _).contDiffOn
  have hF := p1em_embFamily hB (0 : E2) hqs hBρ hD'
  have eB : p1emV B (0 : E2) = B := by
    ext l
    change (0 : E2) + l ∈ B ↔ _
    rw [zero_add]
  have hDom : IsScDomain ((ScBanach.const E2).prod S) (famDom S B) := Neck.isScDomain_famDom hB
  have hq₀D : q₀ ∈ discD := hD' (mem_ball_self (by linarith))
  have hq₀ : q₀ ∈ openStrip := discD_sub hq₀D
  have hqD : ∀ κ ∈ B, q κ ∈ discD := fun κ hκ =>
    hD' (ball_subset_ball (by linarith) (hBρ κ hκ))
  have hK : ({rpD_κ q₀} : Set (ℝ × ℝ)) ⊆ p1emO q₀ ρ := by
    rintro _ rfl
    change dist (rpD_ι (rpD_κ q₀)) q₀ < ρ
    rw [rpD_ι_κ, dist_self]
    exact hρ
  set Cut := c255_cut hF.isOpen_O' isCompact_singleton hK
  set Tf : E2 → ScOperator (p1ng1B E δ h0 hmono) (p1ng1B E δ h0 hmono) := fun l =>
    rpD_diagOp (c255_T hF Cut 3 δ h0 hmono l) with hTf
  have hT : IsScSmooth (famDom (p1ng1B E δ h0 hmono) (p1emV B (0 : E2))) (famMap Tf) := fun n =>
    (rpD_isScFam_diag (c255_isScFam_T hF Cut 3 δ h0 hmono n)).isSck hF.isOpen
  rw [eB] at hT
  have hfst : IsScSmooth (F := ScBanach.const E2) (famDom S B)
      (fun w : ((ScBanach.const E2).prod S) 0 => w.1) :=
    (ScBanach.prodFstOp (ScBanach.const E2) S).isScSmooth hDom
  have hsnd : IsScSmooth (famDom S B) (fun w : ((ScBanach.const E2).prod S) 0 => w.2) :=
    (ScBanach.prodSndOp (ScBanach.const E2) S).isScSmooth hDom
  have hYs : IsScSmooth (famDom S B)
      (fun w : ((ScBanach.const E2).prod S) 0 => Y w.2) := by
    have h := IsScSmooth.comp hDom (isScDomain_univ _) hY hsnd (mapsTo_univ _ _)
    exact h
  have hbl : IsScSmooth (famDom S B)
      (fun w : ((ScBanach.const E2).prod S) 0 => p1ng1Bl δ h0 hmono i 0 (Y w.2)) := by
    have h := IsScSmooth.comp hDom (isScDomain_univ _)
      ((p1ng1Bl (A := A) δ h0 hmono i).isScSmooth (isScDomain_univ _)) hYs (mapsTo_univ _ _)
    exact h
  have hG : IsScSmooth (F := (ScBanach.const E2).prod (p1ng1B E δ h0 hmono)) (famDom S B) (fun w : ((ScBanach.const E2).prod S) 0 =>
      ((w.1, p1ng1Bl δ h0 hmono i 0 (Y w.2)) :
        ((ScBanach.const E2).prod (p1ng1B E δ h0 hmono)) 0)) := hfst.scPair hDom hbl
  have h1 := IsScSmooth.comp hDom (Neck.isScDomain_famDom hB) hT hG fun w hw => hw
  have h2 := IsScSmooth.comp hDom (isScDomain_univ _) (p1ng1Ev_isScSmooth δ h0 hmono q₀ hq₀) h1
    (mapsTo_univ _ _)
  -- the scalar `discCut(q(X))⁻¹`
  set a : ((ScBanach.const E2).prod S) 0 → ℝ := fun w => (discCut (q w.1))⁻¹ with ha_def
  have ha : IsScSmooth (F := ScBanach.const ℝ) (famDom S B) a := by
    have hs : ContDiffOn ℝ ∞ (fun l : E2 => (discCut (q l))⁻¹) B :=
      ContDiffOn.inv (contDiff_discCut.comp_contDiffOn hqs)
        fun l hl => (discCut_pos (hqD _ hl)).ne'
    have hs' : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const ℝ) B
        (fun l : E2 => (discCut (q l))⁻¹) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (p1nsi_isScDomain hB) hs
    have h := IsScSmooth.comp hDom (p1nsi_isScDomain hB) hs' hfst fun w hw => hw
    exact h
  refine (IsScSmooth.smul hDom ha h2).congr hDom fun z hz => ?_
  -- the identity
  have hκ : z.1 ∈ B := hz
  have hl : z.1 ∈ p1emV B (0 : E2) := by rw [eB]; exact hz
  have hyK : rpD_κ q₀ ∈ ({rpD_κ q₀} : Set (ℝ × ℝ)) := rfl
  have hφ : p1emφ q (0 : E2) q₀ (z.1, rpD_κ q₀) = rpD_κ (q z.1) := by
    simp only [p1emφ, add_sub_cancel, zero_add]
  have hε := (A.ε_pos i).ne'
  set w := p1ng1Fam A i η z.2 z.1 with hw
  have hk : ∀ k, p1emEv q₀ hq₀ (c255_T hF Cut 3 δ h0 hmono z.1 0 (discBlock (Y z.2) i k)) =
      discCut (q z.1) * crd k w := fun k => by
    refine (p1em_ev_T hF Cut δ h0 hmono hl hq₀ hyK (discBlock (Y z.2) i k)).trans ?_
    rw [hφ, rpD_ι_κ]
    refine (p1emRep_eq (discBlock (Y z.2) i k) isOpen_discD discD_sub
      (continuousOn_discRep A hu (hc z.2) i k) ((hr z.2).1 i k) (hqD _ hκ)).trans ?_
    rw [discRep_eq_cU]
    change discCut (q z.1) * cU A i k (η z.2) (q z.1) = _
    rw [cU_eq_p1nzRd, hq, place_placeInv _ hε]
    rfl
  change a z • p1ng1Ev E δ h0 hmono q₀ hq₀ (fun k => c255_T hF Cut 3 δ h0 hmono z.1 0
    (discBlock (Y z.2) i k)) = w
  erw [p1ng1Ev_apply]
  simp only [hk]
  have hc0 : discCut (q z.1) ≠ 0 := (discCut_pos (hqD _ hκ)).ne'
  rw [Finset.smul_sum]
  conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr w]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ha_def]
  simp only
  rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  rfl

variable (hT : ChartsOnto X) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : DiscsInCharts A)

include hT hu hA in
/-- A continuous represented section read in a disc is `C¹` on the open core. -/
theorem p1ng1_rd_contDiffOn {ξ : Section E X} (hc : IsContSection u ξ)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v) (i : Fin A.nd) :
    ContDiffOn ℝ 1 (p1nzRd u (A.center i) ξ) (p1ng1Cr A i) := by
  have hcU : ∀ k, ContDiffOn ℝ 1 (cU A i k ξ) p1g23Core := fun k => by
    have D := (exists_discC1U hT hu hA δ h0 hmono hc hr i k).some
    set G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun x =>
      D.gd 0 x • ContinuousLinearMap.fst ℝ ℝ ℝ + D.gd 1 x • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hG : Continuous G :=
      ((D.cont_gd 0).smul continuous_const).add ((D.cont_gd 1).smul continuous_const)
    have hg : ContDiffOn ℝ 1 D.g openStrip := by
      have hso : IsOpen openStrip := isOpen_univ.prod isOpen_Ioo
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hso]
      refine ⟨fun x hx => (D.deriv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hG.continuousOn.congr fun x hx => (D.deriv x hx).fderiv
    refine (hg.mono p1g23Core_sub_strip).congr fun p hp => ?_
    rw [D.eq (p1g23Core_sub_strip hp)]
    change cU A i k ξ p = discCut p * cU A i k ξ p
    rw [discCut_eq_one (le_of_lt hp), one_mul]
  have hε := (A.ε_pos i).ne'
  have e : EqOn (p1nzRd u (A.center i) ξ) (fun x => ∑ k, cU A i k ξ
      (placeInv (X := X) (A.center i) (A.ε i) x) • Module.finBasis ℝ E k) (p1ng1Cr A i) :=
    fun x _ => p1nzRd_eq_sum (A := A) i ξ hε x
  refine ContDiffOn.congr ?_ e
  refine ContDiffOn.sum fun k _ => ?_
  have hP : ContDiff ℝ 1 (placeInv (X := X) (A.center i) (A.ε i)) :=
    (contDiff_placeInv _ _).of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast le_top)
  exact ((hcU k).comp hP.contDiffOn fun x hx => hx).smul contDiffOn_const

include hT hu hA in
/-- **The family is `C¹` in the point of the core, `R` and its derivative are continuous in both
variables.** -/
theorem p1ng1Fam_continuousAt (hc : ∀ x, IsContSection u (η x))
    (hr : ∀ x, IsRep (η x) (Y x)) (hY : Continuous Y) (i : Fin A.nd) (v₀ : S 0) {x₀ : E2}
    (hx₀ : x₀ ∈ p1ng1Cr A i) :
    DifferentiableAt ℝ (p1ng1Fam A i η v₀) x₀ ∧
    ContinuousAt (fun p : S 0 × E2 => p1ng1Fam A i η p.1 p.2) (v₀, x₀) ∧
      ContinuousAt (fun p : S 0 × E2 => fderiv ℝ (p1ng1Fam A i η p.1) p.2) (v₀, x₀) := by
  obtain ⟨K, hK0, hK⟩ := p1nz_disc_bound hT hu hA δ h0 hmono
  have hO := isOpen_p1ng1Cr (A := A) i
  have hε := (A.ε_pos i).ne'
  have hCd : ∀ v, ContDiffOn ℝ 1 (p1ng1Fam A i η v) (p1ng1Cr A i) := fun v =>
    p1ng1_rd_contDiffOn δ h0 hmono hT hu hA (hc v) (hr v) i
  have hdf : ∀ v, ∀ x ∈ p1ng1Cr A i, DifferentiableAt ℝ (p1ng1Fam A i η v) x := fun v x hx =>
    ((hCd v).differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  -- the difference of two members
  have hbd : ∀ v, ∀ x ∈ p1ng1Cr A i,
      ‖p1ng1Fam A i η v x - p1ng1Fam A i η v₀ x‖ ≤ K * ‖Y v - Y v₀‖ ∧
      ‖fderiv ℝ (p1ng1Fam A i η v) x - fderiv ℝ (p1ng1Fam A i η v₀) x‖ ≤ K * ‖Y v - Y v₀‖ := by
    intro v x hx
    have hr' : IsRep (η v + (-1 : ℝ) • η v₀) (Y v - Y v₀) := by
      have := (hr v).add ((hr v₀).smul (-1))
      have e : Y v + (-1 : ℝ) • Y v₀ = Y v - Y v₀ := by rw [neg_one_smul, sub_eq_add_neg]
      rwa [e] at this
    have hc' : IsContSection u (η v + (-1 : ℝ) • η v₀) := (hc v).add ((hc v₀).smul (-1))
    have e : p1nzRd u (A.center i) (η v + (-1 : ℝ) • η v₀) =
        fun x => p1ng1Fam A i η v x - p1ng1Fam A i η v₀ x := by
      funext x
      simp only [p1ng1Fam, p1nzRd, secAt, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
      rw [neg_one_smul, sub_eq_add_neg]
    set p := placeInv (X := X) (A.center i) (A.ε i) x
    have hxp : X.place (A.center i) (A.ε i) p = x := place_placeInv _ hε x
    have h := hK _ _ hc' hr' i p (le_of_lt hx)
    rw [hxp, e] at h
    refine ⟨h.2.1, ?_⟩
    have h2 := h.2.2
    rwa [fderiv_fun_sub (hdf v x hx) (hdf v₀ x hx)] at h2
  have hev : ∀ᶠ p : S 0 × E2 in 𝓝 (v₀, x₀), p.2 ∈ p1ng1Cr A i :=
    continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hx₀)
  have hd0 : ContinuousAt (fderiv ℝ (p1ng1Fam A i η v₀)) x₀ :=
    ((hCd v₀).continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds hx₀)
  have hvn : Tendsto (fun p : S 0 × E2 => K * ‖Y p.1 - Y v₀‖) (𝓝 (v₀, x₀)) (𝓝 0) := by
    have h : Continuous fun p : S 0 × E2 => K * ‖Y p.1 - Y v₀‖ :=
      continuous_const.mul ((hY.comp continuous_fst).sub continuous_const).norm
    have h2 := h.tendsto (v₀, x₀)
    simpa using h2
  refine ⟨hdf v₀ x₀ hx₀, ?_, ?_⟩
  · have h1 : Tendsto (fun p : S 0 × E2 => p1ng1Fam A i η v₀ p.2) (𝓝 (v₀, x₀))
        (𝓝 (p1ng1Fam A i η v₀ x₀)) :=
      (hdf v₀ x₀ hx₀).continuousAt.tendsto.comp continuous_snd.continuousAt
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).add hvn
    rw [zero_add] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hev] with p hp
    have e : p1ng1Fam A i η p.1 p.2 - p1ng1Fam A i η v₀ x₀ =
      (p1ng1Fam A i η v₀ p.2 - p1ng1Fam A i η v₀ x₀) +
        (p1ng1Fam A i η p.1 p.2 - p1ng1Fam A i η v₀ p.2) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hbd p.1 p.2 hp).1)
  · have h1 : Tendsto (fun p : S 0 × E2 => fderiv ℝ (p1ng1Fam A i η v₀) p.2) (𝓝 (v₀, x₀))
        (𝓝 (fderiv ℝ (p1ng1Fam A i η v₀) x₀)) :=
      hd0.tendsto.comp continuous_snd.continuousAt
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).add hvn
    rw [zero_add] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hev] with p hp
    have e : fderiv ℝ (p1ng1Fam A i η p.1) p.2 - fderiv ℝ (p1ng1Fam A i η v₀) x₀ =
      (fderiv ℝ (p1ng1Fam A i η v₀) p.2 - fderiv ℝ (p1ng1Fam A i η v₀) x₀) +
        (fderiv ℝ (p1ng1Fam A i η p.1) p.2 - fderiv ℝ (p1ng1Fam A i η v₀) p.2) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hbd p.1 p.2 hp).2)

end Fam

end GWMemoir
