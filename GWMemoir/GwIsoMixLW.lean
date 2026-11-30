import GWMemoir.GwIsoMixLReg
import GWMemoir.GwIsoMixCont

/-!
# The transition map from `Ψ` to `Ψ'` keeps every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47), the scale of `H^{3,δ₀}_c` (p. 66) and Theorem 3.13 (pp. 69–70), for
`Ψ = gwIsoLF_unif` and `Ψ' = gwIsoO_unif` at the self-node of `sphereNode`
(`GWMemoir.GwIsoMixD`, `GWMemoir.GwIsoMixCont`).

For `a ∈ W` the second component `w(a, v)` of the transition map is defined by
`π_{a₀} w = w` and `⊕_{a₀} η_w = ⊕_a η_v ∘ φ_a⁻¹`.  If `v` lies on level `m`, the section `η_v`
is locally `H^{3+m}` off `±e₂`; then so is the glued map `⊕_a η_v` on `S_a`, and so is
`⊕_a η_v ∘ φ_a⁻¹` on `S_{a₀}` (on the lifts `φ_a⁻¹` is real-linear).  By the regularity of the
splicing isomorphism (`gwIsoMixL_reg`), `w(a, v)` lies on level `m`.

* `gwIsoMixL_hloc_disc`, `gwIsoMixL_hloc_neck`, **`gwIsoMixL_hloc`**: a section represented by
  the image of a level-`m` tuple is locally `H^{3+m}` at every point which is not nodal.
* `gwIsoMixL_chi`, `gwIsoMixL_sig`, `gwIsoMixL_sobInvAt_Gl`, `gwIsoMixL_sobInvAt_lift`,
  **`gwIsoMixL_glued`**: for `η` locally `H^k` off `±e₂`, `⊕_a η` is locally `H^k` on `S_a`.
* **`gwIsoMixL_reg_iff`**: for `w ∈ K_a`, `w` lies on level `m` iff `⊕_a η_w` is locally
  `H^{3+m}` at every point of `S_a`.
* **`gwIsoMixL_pull`**: `⊕_a η ∘ φ_a⁻¹` is locally `H^k` on `S_{a₀}`.
* **`gwIsoMixL_w_lvl`**: for `a ∈ W`, `w(a, v)` lies on level `m` whenever `v` does.
* **`gwIsoMixL_wCLM`**, **`gwIsoMixL_w_bound`**: for `a ∈ W`, `v ↦ w(a, v)` is a bounded linear
  operator on level `m` (closed graph).
* `gwIsoMixL_witness`: all hypotheses hold for an atlas, weights, a neck, a cut-off and `a₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Sections on level `m` are locally `H^{3+m}` off the nodal points -/

section Hloc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ}
  {v : (blocks A δ h0 hmono) m} {η : Section E sphereNode}

/-- The class `SobInvAt` read in the chart at `c` gives local `H^k` at the points of its
source. -/
lemma gwIsoMixL_hloc_of_chart {k : ℕ} {c y : S2} (hy : y ∈ (chartAt E2 c).source)
    {f : S2 → E}
    (h : SobInvAt sobInv_LE2 k (f ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c y)) :
    SobInvHloc k f y := by
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  exact (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).2 (by
    rw [gwIsoU_chart_coe, gwIsoU_chart_symm_coe]; exact h)

variable (A) in
/-- **Local `H^{3+m}` from the level-`m` disc blocks**, at every point of the region where the
cut-off is `1`. -/
theorem gwIsoMixL_hloc_disc (hc : Continuous η)
    (hr : IsRep η ((blocks A δ h0 hmono).toBase m v)) (i : Fin A.nd) {p₁ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    SobInvHloc (3 + m) η (sphereNode.discPt (A.center i) (A.ε i) p₁) := by
  set c := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set g : E2 → E := η ∘ e.symm
  set z := e c
  have hd : 0 ≤ δ m := Neck.δ_nonneg δ h0 hmono m
  set u : Fin (Module.finrank ℝ E) → H (3 + m) hd := fun l => v.1 (i, l)
  have hk : ∀ l, (H.val (u l) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      sobInv_cut sobInv_LE2 g (crdL l) z ε := fun l => by
    have h1 := hr.1 i l
    change (H.val (((blocks A δ h0 hmono).toBase m v).1 (i, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ at h1
    rw [val_blocks_toBase] at h1
    exact h1.trans (Eventually.of_forall fun p => by
      simp only [discRep, sobInv_cut, tcc_const, crdL_apply, NodalSurface.discPt,
        sobInv_place_eq]
      rfl)
  have hℓ : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood (3 + m) (sobInv_cut sobInv_LE2 g ℓ z ε) := fun ℓ =>
    saG_good_of_ae hd _ ((saG_val_sum hd Finset.univ (fun l => ℓ (Module.finBasis ℝ E l))
      u hk).trans (Eventually.of_forall fun p => by
        simp only [sobInv_cut, crdL_apply]
        rw [saG_clm_expand ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring))
  set w₁ := sobInv_pl sobInv_LE2 z ε p₁
  have hre : ∀ ℓ : E →L[ℝ] ℝ,
      SobInvGood (3 + m) (sobInv_cut sobInv_LE2 g ℓ w₁ (ε * (1 / 16))) :=
    fun ℓ => saG_recentre (hℓ ℓ) hp₁
  have ht : e.target = univ := S2_target c
  have hcs : Continuous e.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) c
    rw [ht] at this
    exact continuousOn_univ.1 this
  have hAt : SobInvAt sobInv_LE2 (3 + m) g w₁ :=
    saG_sobInvAt_of_cut (hc.comp hcs).continuousAt (mul_pos (A.ε_pos i) (by norm_num)) hre
  have hy : sphereNode.discPt c ε p₁ = e.symm w₁ := by
    simp only [NodalSurface.discPt, sobInv_place_eq]; rfl
  have hw₁ : w₁ ∈ e.target := by rw [ht]; trivial
  have hys : sphereNode.discPt c ε p₁ ∈ (chartAt E2 c).source := by
    rw [hy, ← extChartAt_source (I := 𝓘(ℝ, E2))]
    exact e.map_target hw₁
  refine gwIsoMixL_hloc_of_chart hys ?_
  rw [hy]
  exact (congrArg (SobInvAt sobInv_LE2 (3 + m) g) (e.right_inv hw₁)).mpr hAt

variable (A) in
/-- **Local `H^{3+m}` from the level-`m` neck blocks**, at every point with `s ≥ s₀ + 1`, for
stereographic neck charts. -/
theorem gwIsoMixL_hloc_neck (hS : gwIso2_IsStd A) (hc : Continuous η)
    (hr : IsRep η ((blocks A δ h0 hmono).toBase m v)) (j : Fin A.nn) {p₀ : ℝ × ℝ}
    (hp₀ : A.s0 j + 1 ≤ p₀.1) :
    SobInvHloc (3 + m) η (sphereNode.polar (A.hol j) p₀) := by
  have hd : 0 ≤ δ m := Neck.δ_nonneg δ h0 hmono m
  set f : ℝ × ℝ → E := fun p => η (sphereNode.polar (A.hol j) p)
  have hper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := fun s t n => by
    simp only [f, polar_add_int]
  have hcont : ContinuousAt f p₀ := by
    have hU : {p : ℝ × ℝ | A.s0 j ≤ p.1} ∈ 𝓝 p₀ :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show A.s0 j < p₀.1 by linarith)) fun p (hp : A.s0 j < p.1) =>
        (le_of_lt hp : A.s0 j ≤ p.1)
    exact hc.continuousAt.comp ((A.continuousOn_polar j).continuousAt hU)
  set u : Fin (Module.finrank ℝ E) → H (3 + m) hd := fun l => (v.2 (j, l)).2
  have hu : ∀ l, (H.val (u l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition p.1 * (crd l (f (p.1 + A.s0 j, p.2)) - crd l (η (A.node j))) :=
    fun l => by
      have h1 := (hr.2 j l).2
      change (H.val (((blocks A δ h0 hmono).toBase m v).2 (j, l)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] _
        at h1
      rw [gwIsoMixL_val_neck_toBase] at h1
      exact h1.trans (Eventually.of_forall fun p => by
        simp only [neckRep_const, vPolar, f])
  have hSA := saG_neck_sobInvAt hp₀ hper hcont hd u hu
  have hL : SobInvAt sobInv_Lℂ (3 + m) (η ∘ (A.hol j).symm) (expPolar p₀) :=
    saG_sobInvAt_expPolar (F := η ∘ (A.hol j).symm) hSA
  obtain ⟨⟨s, hs, hh⟩, -⟩ := hS j
  have hy : sphereNode.polar (A.hol j) p₀ = (holChart s hs).symm (expPolar p₀) := by
    rw [NodalSurface.polar_eq, hh]; rfl
  have hmem : (holChart s hs).symm (expPolar p₀) ∈ (holChart s hs).source :=
    (holChart s hs).map_target (mem_univ _)
  rw [hy]
  refine (sobInvHloc_iff_hol s hs hmem η).2 ?_
  rw [(holChart s hs).right_inv (mem_univ _)]
  rw [hh] at hL
  exact hL

variable (A) in
/-- **A section represented by the image of a level-`m` tuple is locally `H^{3+m}` at every
point which is not nodal.** -/
theorem gwIsoMixL_hloc (hS : gwIso2_IsStd A) (hc : Continuous η)
    (hr : IsRep η ((blocks A δ h0 hmono).toBase m v)) {x : S2} (h2 : x ≠ pt 2)
    (hn : x ≠ -pt 2) : SobInvHloc (3 + m) η x := by
  rcases A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact gwIsoMixL_hloc_disc A hc hr i hp
  · rcases gwIsoIR_node j with h | h
    · exact absurd h h2
    · exact absurd h hn
  · exact gwIsoMixL_hloc_neck A hS hc hr j hp

end Hloc

/-! ## 2. The glued map of a section which is locally `H^k` off the nodal points -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {η : S2 → E} {k : ℕ}

/-- `η` is locally `H^k` at every point of `S²` other than `±e₂`. -/
def GwIsoMixLSec (k : ℕ) (η : S2 → E) : Prop :=
  ∀ y, y ≠ pt 2 → y ≠ -pt 2 → SobInvHloc k η y

/-- `η ∘ χ⁻¹` is locally `H^k` off `0`. -/
lemma gwIsoMixL_chi (hη : GwIsoMixLSec k η) {w : ℂ} (hw : w ≠ 0) :
    SobInvAt sobInv_Lℂ k (fun w => η (nodeU_chart.symm w)) w := by
  have := (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem w) η).1
    (hη _ (sobInv_chi_symm_ne_pt2 hw) (nodeSa_chi_symm_ne w))
  rwa [nodeSa_chi_chi_symm] at this

/-- `η ∘ σ⁻¹` is locally `H^k` off `0`. -/
lemma gwIsoMixL_sig (hη : GwIsoMixLSec k η) {w : ℂ} (hw : w ≠ 0) :
    SobInvAt sobInv_Lℂ k (fun w => η (sig.symm w)) w := by
  have hne2 : sig.symm w ≠ pt 2 := (mem_sig_source_iff _).1 (sobInv_sig_symm_mem w)
  have hneg : sig.symm w ≠ -pt 2 := by
    intro h
    apply hw
    rw [← sobInv_sig_sig_symm w, h, nodeSa_sig_neg_pt2]
  have := (sobInvHloc_iff_hol 1 (by norm_num) (sobInv_sig_symm_mem w) η).1 (hη _ hne2 hneg)
  rwa [sobInv_sig_sig_symm] at this

variable {β : ℝ → ℝ} {a : ℂ}

/-- **The reading `gwIsoG_Gl` of the glued map on `ℂ` is locally `H^k` everywhere.** -/
theorem gwIsoMixL_sobInvAt_Gl (hβ : IsCutoff β) (hη : GwIsoMixLSec k η) (ζ₀ : ℂ) :
    SobInvAt sobInv_Lℂ k (gwIsoG_Gl β a η) ζ₀ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hr : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re - 1 - glLength a / 2 :=
    (Complex.reCLM.contDiff.sub contDiff_const).sub contDiff_const
  have hb : ContDiff ℝ ∞ fun ζ : ℂ => β (ζ.re - 1 - glLength a / 2) := hβ.smooth.comp hr
  have h1 : SobInvAt sobInv_Lℂ k
      (fun ζ => η (nodeU_chart.symm (Complex.exp (-2 * Real.pi * ζ)))) ζ₀ := by
    have := gwIsoG_sobInvAt_exp (f := fun w => η (nodeU_chart.symm w)) (c := -2 * Real.pi)
      (d := 0) (ζ₀ := ζ₀) (mul_ne_zero (by norm_num) hpi)
      (gwIsoMixL_chi hη (Complex.exp_ne_zero _))
    simpa using this
  have h2 : SobInvAt sobInv_Lℂ k
      (fun ζ => η (sig.symm (Complex.exp (-2 * Real.pi * (gwIsoG_lam a - ζ))))) ζ₀ := by
    have := gwIsoG_sobInvAt_exp (f := fun w => η (sig.symm w)) (c := 2 * Real.pi)
      (d := -2 * Real.pi * gwIsoG_lam a) (ζ₀ := ζ₀) (mul_ne_zero two_ne_zero hpi)
      (gwIsoMixL_sig hη (Complex.exp_ne_zero _))
    refine this.congr (Eventually.of_forall fun ζ => ?_)
    simp only
    congr 3
    ring
  exact (h1.smul (h := fun ζ => β (ζ.re - 1 - glLength a / 2))
    (Eventually.of_forall fun _ => hb.contDiffAt)).add
    (h2.smul (h := fun ζ => 1 - β (ζ.re - 1 - glLength a / 2))
      (Eventually.of_forall fun _ => (contDiff_const.sub hb).contDiffAt))

variable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **The lift of `⊕_a η` to `ℂ` is locally `H^k` everywhere.** -/
theorem gwIsoMixL_sobInvAt_lift (hβ : IsCutoff β) (hη : GwIsoMixLSec k η) (ζ₀ : ℂ) :
    SobInvAt sobInv_Lℂ k (gwIsoG_lift β ha0 ha η) ζ₀ := by
  obtain ⟨n, hn⟩ := gwIsoG_lift_eventually (η := η) hβ ha0 ha ζ₀
  have h := (gwIsoMixL_sobInvAt_Gl (a := a) hβ hη (ζ₀ - n * gwIsoG_lam a)).comp
    (L₁ := sobInv_Lℂ) (ψ := fun ζ => ζ - n * gwIsoG_lam a)
    (φ := fun ζ => ζ + n * gwIsoG_lam a) rfl (Eventually.of_forall fun ζ =>
      ⟨(contDiff_id.sub contDiff_const).contDiffAt, by simp, differentiableAt_id.add_const _⟩)
  exact h.congr hn.symm

/-- **A map on `S_a` whose lift to `ℂ` is locally `H^k` everywhere is locally `H^k` at every
point of `S_a`.** -/
theorem gwIsoMixL_sobInvHloc_of_lift {f : (gwIsoT_surf ha0 ha).S → E}
    (hf : ∀ ζ, SobInvAt sobInv_Lℂ k
      (fun ζ => f ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ))) ζ)
    (x : (gwIsoT_surf ha0 ha).S) : SobInvHloc k f x := by
  have hc := (hf (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x))).comp (L₁ := sobInv_LE2)
    (ψ := fun w => gwIsoT_E.symm w) (φ := fun ζ => gwIsoT_E ζ) rfl
    (Eventually.of_forall fun w =>
      ⟨gwIsoT_E.symm.toContinuousLinearEquiv.contDiff.contDiffAt, by simp,
        (gwIsoT_E.toContinuousLinearEquiv : ℂ →L[ℝ] E2).differentiableAt⟩)
  exact hc

/-- **`⊕_a η` is locally `H^k` at every point of `S_a`** when `η` is locally `H^k` off
`±e₂`. -/
theorem gwIsoMixL_glued (hβ : IsCutoff β) (hη : GwIsoMixLSec k η)
    (x : (gwIsoT_surf ha0 ha).S) :
    SobInvHloc k (fun x : (gwIsoT_surf ha0 ha).S => gwIsoG_u β a η x) x :=
  gwIsoMixL_sobInvHloc_of_lift ha0 ha (fun ζ => gwIsoMixL_sobInvAt_lift ha0 ha hβ hη ζ) x

end Glued

/-! ## 3. The pull-back by `φ_a⁻¹` -/

section Pull

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {β : ℝ → ℝ} {k : ℕ}

/-- **`⊕_a η ∘ φ_a⁻¹` is locally `H^k` at every point of `S_{a₀}`** when `η` is locally `H^k`
off `±e₂`. -/
theorem gwIsoMixL_pull (hβ : IsCutoff β) {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    {η : S2 → E} (hη : GwIsoMixLSec k η) (y : (gwIsoT_surf ha0 ha).S) :
    SobInvHloc k (gwIsoMix_pull (β := β) ha0 ha ha0' ha' η) y := by
  set P := gwIsoT_P a₀
  set Q := gwIsoO_P a₀ (gwIsoPa_shape a₀ a)
  refine gwIsoMixL_sobInvHloc_of_lift ha0 ha (fun ζ => ?_) y
  have hC := gwIsoO_contDiff_C P Q
  have hC' := gwIsoO_contDiff_C Q P
  have hc := (gwIsoMixL_sobInvAt_lift ha0' ha' hβ hη (gwIsoO_C P Q ζ)).comp
    (L₁ := sobInv_Lℂ) (ψ := gwIsoO_C P Q) (φ := gwIsoO_C Q P) rfl
    (Eventually.of_forall fun ξ =>
      ⟨hC.contDiffAt, gwIsoO_C_C P Q ξ, hC'.differentiable (by simp) _⟩)
  refine hc.congr (Eventually.of_forall fun ξ => ?_)
  exact (gwIsoMix_lift_pull ha0 ha ha0' ha' η ξ).symm

end Pull

/-! ## 4. The level of `w(a, v)` -/

section Lvl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1

include hS in
/-- **The section `η_v` of a point `v` on level `m` is locally `H^{3+m}` off `±e₂`.** -/
theorem gwIsoMixL_eta_lvl {m : ℕ} {v : SE 0} (hv : gwIsoMixL_OnLvl hD m v) :
    GwIsoMixLSec (3 + m) (gwIsoU_eta hD v) := by
  obtain ⟨v', rfl⟩ := hv
  have hb : ((sectionSc A δ h0 hmono hD).toBase m v').1 =
      (blocks A δ h0 hmono).toBase m v'.1 :=
    (blocks A δ h0 hmono).ofSubspaceScale_coe_toBase hD.isClosed m v'
  have hr := (gwIsoU_eta_spec hD ((sectionSc A δ h0 hmono hD).toBase m v')).2.2
  rw [hb] at hr
  have hc := continuous_of_isContSection (fun _ => rfl)
    (gwIsoU_eta_spec hD ((sectionSc A δ h0 hmono hD).toBase m v')).1
  exact fun y h2 hn => gwIsoMixL_hloc A hS hc hr h2 hn

include hS hδ0 hβ in
/-- **The regularity form of the splicing isomorphism**: for `0 < |a₀| < a₁` and `w` in the
core fibre `K_{a₀}`, `w` lies on level `m` iff `⊕_{a₀} η_w` is locally `H^{3+m}` at every point
of the torus `S_{a₀}`. -/
theorem gwIsoMixL_reg_iff (m : ℕ) (w : SE 0) (hw : gwIsoLS_proj S j hβ hF hD a₀ w = w) :
    gwIsoMixL_OnLvl hD m w ↔ ∀ x, SobInvHloc (3 + m)
      (fun y : (gwIsoT_surf ha0 (ha)).S => gwIsoG_u β a₀ (gwIsoU_eta hD w) y) x :=
  ⟨fun h x => gwIsoMixL_glued ha0 (ha) hβ (gwIsoMixL_eta_lvl hD hS h) x,
    gwIsoMixL_reg S j hD hS hF hδ0 hβ ha0 ha1 m w hw⟩

include hS hδ0 hβ in
/-- **`w(a, v)` lies on level `m` whenever `v` does**, for every `a ∈ W`. -/
theorem gwIsoMixL_w_lvl {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) {m : ℕ} {v : SE 0}
    (hv : gwIsoMixL_OnLvl hD m v) :
    gwIsoMixL_OnLvl hD m (gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)) := by
  set w := gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)
  have hrel := (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v w).1 rfl
  set φ := gwIsoPa_isoShape ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1
  have hpull := gwIsoMixL_pull (β := β) ha0 (ha) hβ (gwIsoPa_W_ne hW) hW.2.1
    (gwIsoMixL_eta_lvl hD hS hv)
  have he : (fun y : (gwIsoT_surf ha0 (ha)).S => gwIsoG_u β a₀ (gwIsoU_eta hD w) y) =
      gwIsoMix_pull (β := β) ha0 (ha) (gwIsoPa_W_ne hW) hW.2.1 (gwIsoU_eta hD v) := by
    funext y
    exact (congrArg (gwIsoG_u β a₀ (gwIsoU_eta hD w)) (φ.φ.apply_symm_apply y).symm).trans
      (hrel.2 (φ.φ.symm y))
  refine gwIsoMixL_reg S j hD hS hF hδ0 hβ ha0 ha1 m w hrel.1 fun x => ?_
  rw [he]
  exact hpull x

/-! ## 5. `v ↦ w(a, v)` is bounded linear on level `m` -/

include hS hδ0 hβ in
lemma gwIsoMixL_w_lvl_ex {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) (v : SE m) :
    ∃ w : SE m, (sectionSc A δ h0 hmono hD).toBase m w =
      gwIsoPb_w S j hD hF hβ ha0 ha1 (a, (sectionSc A δ h0 hmono hD).toBase m v) :=
  gwIsoMixL_w_lvl S j hD hS hF hδ0 hβ ha0 ha1 hW ⟨v, rfl⟩

/-- **`v ↦ w(a, v)` on level `m`**, as a map `SE m → SE m`. -/
def gwIsoMixL_wFun {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) (v : SE m) : SE m :=
  (gwIsoMixL_w_lvl_ex S j hD hS hF hδ0 hβ ha0 ha1 hW m v).choose

lemma gwIsoMixL_wFun_spec {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) (v : SE m) :
    (sectionSc A δ h0 hmono hD).toBase m (gwIsoMixL_wFun S j hD hS hF hδ0 hβ ha0 ha1 hW m v) =
      gwIsoPb_w S j hD hF hβ ha0 ha1 (a, (sectionSc A δ h0 hmono hD).toBase m v) :=
  (gwIsoMixL_w_lvl_ex S j hD hS hF hδ0 hβ ha0 ha1 hW m v).choose_spec

/-- The characterization of `gwIsoMixL_wFun` by its image on level `0`. -/
lemma gwIsoMixL_wFun_eq_iff {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) (v w : SE m) :
    gwIsoMixL_wFun S j hD hS hF hδ0 hβ ha0 ha1 hW m v = w ↔
      gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW ((sectionSc A δ h0 hmono hD).toBase m v) =
        (sectionSc A δ h0 hmono hD).toBase m w := by
  rw [gwIsoMix_wCLM_apply, ← gwIsoMixL_wFun_spec S j hD hS hF hδ0 hβ ha0 ha1 hW m v]
  exact ⟨fun h => by rw [h], fun h => (sectionSc A δ h0 hmono hD).toBase_injective m h⟩

/-- **`v ↦ w(a, v)` on level `m`**, a linear map. -/
def gwIsoMixL_wLin {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) : SE m →ₗ[ℝ] SE m where
  toFun := gwIsoMixL_wFun S j hD hS hF hδ0 hβ ha0 ha1 hW m
  map_add' v v' := by
    refine (gwIsoMixL_wFun_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 hW m _ _).2 ?_
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·)
      ((gwIsoMixL_wFun_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 hW m v _).1 rfl)
      ((gwIsoMixL_wFun_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 hW m v' _).1 rfl)
  map_smul' c v := by
    refine (gwIsoMixL_wFun_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 hW m _ _).2 ?_
    rw [map_smul, map_smul, map_smul]
    exact congrArg (c • ·) ((gwIsoMixL_wFun_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 hW m v _).1 rfl)

/-- The graph of `v ↦ w(a, v)` on level `m` is closed. -/
theorem gwIsoMixL_wLin_isClosed_graph {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) :
    IsClosed ((gwIsoMixL_wLin S j hD hS hF hδ0 hβ ha0 ha1 hW m).graph : Set (SE m × SE m)) := by
  have e : ((gwIsoMixL_wLin S j hD hS hF hδ0 hβ ha0 ha1 hW m).graph : Set (SE m × SE m)) =
      {p | gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW
        ((sectionSc A δ h0 hmono hD).toBase m p.1) = (sectionSc A δ h0 hmono hD).toBase m p.2} :=
    by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, eq_comm]
    exact gwIsoMixL_wFun_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 hW m p.1 p.2
  rw [e]
  exact isClosed_eq ((gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW).continuous.comp
    (((sectionSc A δ h0 hmono hD).toBase m).continuous.comp continuous_fst))
    (((sectionSc A δ h0 hmono hD).toBase m).continuous.comp continuous_snd)

/-- **`v ↦ w(a, v)` is a bounded linear operator on level `m`**, for every `a ∈ W`. -/
def gwIsoMixL_wCLM {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) : SE m →L[ℝ] SE m :=
  ContinuousLinearMap.ofIsClosedGraph
    (gwIsoMixL_wLin_isClosed_graph S j hD hS hF hδ0 hβ ha0 ha1 hW m)

/-- **The image on level `0` of `w(a, v)` on level `m` is `w(a, v)`.** -/
lemma gwIsoMixL_wCLM_toBase {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) (v : SE m) :
    (sectionSc A δ h0 hmono hD).toBase m (gwIsoMixL_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW m v) =
      gwIsoPb_w S j hD hF hβ ha0 ha1 (a, (sectionSc A δ h0 hmono hD).toBase m v) :=
  gwIsoMixL_wFun_spec S j hD hS hF hδ0 hβ ha0 ha1 hW m v

include hS hδ0 hβ in
/-- **The bound on level `m`**: for every `a ∈ W` and every `m` there is `C ≥ 0` such that every
`v` on level `m` has `w(a, v)` on level `m`, with `‖w(a, v)‖_m ≤ C ‖v‖_m`. -/
theorem gwIsoMixL_w_bound {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : SE m, ∃ w : SE m,
      (sectionSc A δ h0 hmono hD).toBase m w =
        gwIsoPb_w S j hD hF hβ ha0 ha1 (a, (sectionSc A δ h0 hmono hD).toBase m v) ∧
      ‖w‖ ≤ C * ‖v‖ :=
  ⟨‖gwIsoMixL_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW m‖, norm_nonneg _, fun v =>
    ⟨_, gwIsoMixL_wCLM_toBase S j hD hS hF hδ0 hβ ha0 ha1 hW m v,
      (gwIsoMixL_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW m).le_opNorm v⟩⟩

include hS hδ0 hβ in
/-- **For every `a ∈ W`, `v ↦ w(a, v)` is an sc-operator**: on every level `m` it is a bounded
linear operator `T_m`, and the `T_m` are compatible with the inclusions of levels. -/
theorem gwIsoMixL_w_sc {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) :
    ∃ T : ∀ m, SE m →L[ℝ] SE m, ∀ m (v : SE m),
      (sectionSc A δ h0 hmono hD).toBase m (T m v) =
        gwIsoPb_w S j hD hF hβ ha0 ha1 (a, (sectionSc A δ h0 hmono hD).toBase m v) :=
  ⟨fun m => gwIsoMixL_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW m,
    gwIsoMixL_wCLM_toBase S j hD hS hF hδ0 hβ ha0 ha1 hW⟩

end Lvl

/-! ## 6. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the atlas, involution, neck, weights `nodeWeights`,
cut-off `stdCutoff` and `a₀` of `gwIsoMix_witness`, at `a = a₀ ∈ W`, the map `v ↦ w(a₀, v)` is
a bounded linear operator on every level `m`. -/
theorem gwIsoMixL_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      ∃ T : ∀ m, sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD m →L[ℝ]
          sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD m,
        ∀ m v, (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD).toBase m
            (T m v) = gwIsoPb_w S j hD hF isCutoff_stdCutoff ha0 ha1
              (a₀, (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
                hD).toBase m v) := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  exact ⟨A, S, j, hD, hS, hF, a, ha0, hlt,
    gwIsoMixL_w_sc S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 hlt
      (gwIsoPa_mem_W ha0 (gwIsoKP_a1_half hF hlt))⟩

end Witness

end GWMemoir
