import GWMemoir.GwIsoIsoRep
import GWMemoir.GwIsoLenInj

/-!
# The splicing isomorphism at the self-node: every `H³` map on the torus is a glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism `(⊕_a, ⊖_a)`, pp. 45–47, and Theorem 2.49, p. 50), at the self-node of `sphereNode`,
for the constant map `u ≡ 0` into `Q = E` and an atlas with stereographic neck charts.

For `0 < |a| < a₁` the core fibre of the splicing at the length `φ(|a|) + 2` of `Ψ`
(`gwIsoLS_splicing`, whose anti-gluing has the length of the gluing of `Ψ`) is carried by
`v ↦ ⊕_a η_v` **onto** the maps `w : S_a → E` which are locally `H³` at every point of the
torus.  Injectivity is `gwIsoLI_eta_inj`; this file gives the surjectivity.  For such a `w`, the
section `η = gwIsoIS_eta w` of `GWMemoir.GwIsoIsoSec` satisfies:

* its blocks lie in `H^{3,δ₀}_c` (`GWMemoir.GwIsoIsoRep`: `η` is locally `H³` on `S²` and
  constant near `±e₂`);
* the remainder part of `⊖_a` vanishes (`gwIsoIS_antiC`), and so does the circle-average part
  (`gwIsoIC_av`): the circle averages of the two readings of `η` at the middle of the neck are
  `m(±L/2) (∫₀¹ W(L/2 + it) dt - c) = 0`, by the choice of `c`;
* `⊕_a η = w` (`gwIsoIS_u`).

* `gwIsoIC_av_eq`: the circle-average part of `⊖_a` of a node pair, as two circle integrals of
  the readings of the section.
* **`gwIsoIC_vec`**, **`gwIsoIC_core`**, **`gwIsoIC_glued`**: the vector `v` of `η` lies in the
  core fibre over `a`, and `⊕_a η_v = w`.
* **`gwIsoIC_equiv`**: the bijection between the core fibre `{v : π_a v = v}` and the maps
  `S_a → E` that are locally `H³` at every point, `v ↦ ⊕_a η_v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The circle-average part of the anti-gluing -/

section Av

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) {j : Fin A.nn}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "st" => Real.smoothTransition
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The circle-average part of `⊖_a` of a node pair, in the readings of the section**: for `v`
representing a continuous matching section `η`, at a length `L ≥ 2`,
`[r⁺]_{L/2}/2 + [r⁻]_{-L/2}/2` is the half sum of the circle integrals of the two neck readings
`st(s)(η(χ⁻¹(e^{-2π(s+it)})) - η(e₂))` at `s = L/2` and
`st(-s)(η(σ⁻¹(e^{-2π(-s-it)})) - η(e₂))` at `s = -L/2`. -/
theorem gwIsoIC_av_eq (hS : gwIso2_IsStd A) (hj : A.node j = pt 2) {L : ℝ} (hL2 : 2 ≤ L)
    (ϑ : ℝ) {v : (blocks A δ h0 hmono) 0} {η : Section E sphereNode} (hc : Continuous η)
    (hm : IsMatchingSection sphereNode η) (hr : IsRep η v) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ hL2 ϑ 0 (gwIsoK_pair S j δ h0 hmono 0 k v)).2.1 =
      (1 / 2) * (∫ t in Ioc (0 : ℝ) 1, st (L / 2) *
          (crd k (η (nodeU_chart.symm (expPolar (L / 2, t)))) - crd k (η (pt 2)))) +
        (1 / 2) * (∫ t in Ioc (0 : ℝ) 1, st (L / 2) *
          (crd k (η (sig.symm (expPolar (L / 2, -t)))) - crd k (η (pt 2)))) := by
  have hcrd : Continuous (crd k : E → ℝ) := (crd k).continuous_of_finiteDimensional
  have hs0 : A.s0 j = 0 := (hS j).2
  have hs0' : A.s0 (S.πn j) = 0 := (hS (S.πn j)).2
  have hnπ : A.node (S.πn j) = -pt 2 := by rw [S.node_π, hj, gwIso_R_pt2]
  set fP : ℝ × ℝ → ℝ := fun x => st x.1 *
    (crd k (η (nodeU_chart.symm (expPolar x))) - crd k (η (pt 2))) with hfP
  set fN : ℝ × ℝ → ℝ := fun x => st (-x.1) *
    (crd k (η (sig.symm (expPolar (-x.1, -x.2)))) - crd k (η (pt 2))) with hfN
  have hfPc : Continuous fP := by
    have hp : Continuous fun x : ℝ × ℝ => nodeU_chart.symm (expPolar x) :=
      nodeU_continuous_chart_symm.comp continuous_expPolar
    exact (Real.smoothTransition.continuous.comp continuous_fst).mul
      ((hcrd.comp (hc.comp hp)).sub continuous_const)
  have hfNc : Continuous fN := by
    have hp : Continuous fun x : ℝ × ℝ => sig.symm (expPolar (-x.1, -x.2)) :=
      gwIsoF_sig_cont.comp (continuous_expPolar.comp (continuous_fst.neg.prodMk
        continuous_snd.neg))
    exact (Real.smoothTransition.continuous.comp continuous_fst.neg).mul
      ((hcrd.comp (hc.comp hp)).sub continuous_const)
  have hP : (vl (neckWL δ h0 hmono 0 (j, k) v)) =ᵐ[cyl] fP := by
    filter_upwards [(hr.2 j k).2] with x hx
    refine hx.trans ?_
    rw [neckRep_const]
    simp only [vPolar, hs0, add_zero, gwIsoF_polar_pt2 hS hj, hj, hfP]
  have hN : (vl (reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v))) =ᵐ[cyl] fN := by
    have h2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp (hr.2 (S.πn j) k).2
    filter_upwards [val_reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v), h2] with x e1 e2
    rw [e1]
    simp only [Function.comp_apply] at e2
    refine e2.trans ?_
    rw [neckRep_const]
    obtain ⟨n, hn⟩ := rot_int x.2 0
    simp only [rfT, hn, vPolar, hs0', add_zero, hnπ, gwIsoF_match hm, zero_sub, hfN]
    rcases le_or_gt x.1 0 with hx | hx
    · rw [gwIsoF_polar_pi S hS hj (by simpa using hx)]
      congr 3
      rw [show -x.2 + n = -x.2 + ((n : ℤ) : ℝ) from rfl, expPolar_add_int]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  have e1 : Neck.trH (hm3 0) (L / 2) (neckWL δ h0 hmono 0 (j, k) v) =
      ∫ t in Ioc (0 : ℝ) 1, fP (L / 2, t) :=
    gwIsoIL_trH_eval (hm3 0) (L / 2) _ hP hfPc.continuousOn
  have e2 : Neck.trH (hm3 0) (-(L / 2)) (reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v)) =
      ∫ t in Ioc (0 : ℝ) 1, fN (-(L / 2), t) :=
    gwIsoIL_trH_eval (hm3 0) (-(L / 2)) _ hN hfNc.continuousOn
  change (1 / 2 : ℝ) • Neck.trH (hm3 0) (L / 2) (neckWL δ h0 hmono 0 (j, k) v) +
    (1 / 2 : ℝ) • Neck.trH (hm3 0) (-(L / 2)) (reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v)) = _
  rw [e1, e2, smul_eq_mul, smul_eq_mul]
  simp only [hfP, hfN, neg_neg]

end Av

/-! ## 2. Circle integrals of a periodic function -/

section Circle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The circle integral of a continuous `1`-periodic function is invariant under rotation. -/
lemma gwIsoIC_int_shift {G : ℝ → ℝ} (hper : ∀ t, G (t + 1) = G t) (d : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, G (t + d) = ∫ t in Ioc (0 : ℝ) 1, G t := by
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right G d, zero_add,
    show (1 : ℝ) + d = d + 1 by ring]
  have hP : Function.Periodic G 1 := hper
  have := hP.intervalIntegral_add_eq d 0
  rw [zero_add] at this
  exact this

/-- `∫₀¹ m (ℓ(g(t)) - ℓ(∫₀¹ g)) dt = 0`. -/
lemma gwIsoIC_int_avg {g : ℝ → E} (hg : Continuous g) (ℓ : E →L[ℝ] ℝ) (m : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, m * (ℓ (g t) - ℓ (∫ t in Ioc (0 : ℝ) 1, g t)) = 0 := by
  have hi : IntegrableOn g (Ioc (0 : ℝ) 1) :=
    (hg.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have hi' : IntegrableOn (fun t => ℓ (g t)) (Ioc (0 : ℝ) 1) :=
    ((ℓ.continuous.comp hg).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  rw [integral_const_mul, integral_sub hi' (integrableOn_const (by simp)),
    ℓ.integral_comp_comm hi, setIntegral_const]
  simp

end Circle

/-! ## 3. The vector of a map on the torus -/

section Vec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
  (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "st" => Real.smoothTransition

variable {w : (gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1)).S → E}
  (hw : ∀ x : (gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1)).S, SobInvHloc 3 w x)

local notation "ee" => gwIsoIS_eta ha0 (ha) β w

include hβ in
lemma gwIsoIC_nhds_pt2 : ∀ᶠ y in 𝓝 (pt 2), ee y = ee (pt 2) :=
  (gwIsoIS_eta_nhds_pt2 hβ).mono fun _ hy => hy.trans gwIsoIS_eta_pt2.symm

include hβ in
lemma gwIsoIC_nhds_neg : ∀ᶠ y in 𝓝 (-pt 2), ee y = ee (-pt 2) :=
  (gwIsoIS_eta_nhds_neg hβ).mono fun _ hy => hy.trans gwIsoIS_eta_neg.symm

lemma gwIsoIC_match : ee (pt 2) = ee (-pt 2) := gwIsoIS_eta_pt2.trans gwIsoIS_eta_neg.symm

/-- **The vector `v ∈ H^{3,δ₀}_c` of the section spliced from `w`.** -/
def gwIsoIC_vec : SE 0 :=
  ⟨gwIsoIR_blocks hS (gwIsoIS_sobInvHloc hβ hw) (gwIsoIC_nhds_pt2 hF hβ ha0 ha1)
      (gwIsoIC_nhds_neg hF hβ ha0 ha1),
    (ScBanach.mem_levelSub _).2 (Submodule.le_topologicalClosure _
      (gwIsoIR_mem hS (gwIsoIS_sobInvHloc hβ hw) (gwIsoIC_nhds_pt2 hF hβ ha0 ha1)
        (gwIsoIC_nhds_neg hF hβ ha0 ha1) (gwIsoIC_match hF ha0 ha1)))⟩

lemma gwIsoIC_vec_isRep : IsRep (A := A) ee (gwIsoIC_vec hD hS hF hβ ha0 ha1 hw).1 :=
  gwIsoIR_isRep hS (gwIsoIS_sobInvHloc hβ hw) (gwIsoIC_nhds_pt2 hF hβ ha0 ha1)
    (gwIsoIC_nhds_neg hF hβ ha0 ha1)

/-- **`η_v` is the spliced section.** -/
theorem gwIsoIC_eta_vec : gwIsoU_eta hD (gwIsoIC_vec hD hS hF hβ ha0 ha1 hw) = ee :=
  gwIsoU_eq_of_isRep (gwIsoU_eta_spec hD _).1 (gwIsoIR_isContSection (gwIsoIS_sobInvHloc hβ hw))
    (gwIsoU_eta_spec hD _).2.2 (gwIsoIC_vec_isRep hD hS hF hβ ha0 ha1 hw)

/-- **`⊕_a η_v = w`.** -/
theorem gwIsoIC_glued (x : (gwIsoT_surf ha0 (ha)).S) :
    gwIsoG_u β a (gwIsoU_eta hD (gwIsoIC_vec hD hS hF hβ ha0 ha1 hw)) x = w x := by
  rw [gwIsoIC_eta_vec]
  exact gwIsoIS_u hβ x

include hβ hw in
/-- **The circle-average part of `⊖_a` vanishes** on the node pair at `e₂` of the vector of the
spliced section. -/
theorem gwIsoIC_av {j' : Fin A.nn} (hj : A.node j' = pt 2) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ (gwIsoFC_two_le ⟨ha0, ha⟩) (glTwist a) 0
      (gwIsoK_pair S j' δ h0 hmono 0 k (gwIsoIC_vec hD hS hF hβ ha0 ha1 hw).1)).2.1 = 0 := by
  have hLP : (gwIsoT_P a).L = glLength a + 2 := gwIsoT_P_L ha0 (ha)
  have hR := four_lt_glLength ha0 (ha)
  have hc := gwIsoIS_continuous hβ hw
  rw [gwIsoIC_av_eq S hβ hS hj _ _ hc (gwIso2_isMatching (gwIsoIC_match hF ha0 ha1))
    (gwIsoIC_vec_isRep hD hS hF hβ ha0 ha1 hw) k]
  have hst : st ((glLength a + 2) / 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [hst, gwIsoIS_eta_pt2]
  have hWc : Continuous (gwIsoIS_W ha0 (ha) w) :=
    continuous_iff_continuousAt.2 fun ζ => (gwIsoIS_sobInvAt_W hw ζ).1
  set g : ℝ → E := fun t => gwIsoIS_W ha0 (ha) w ⟨(glLength a + 2) / 2, t⟩ with hg
  have hgc : Continuous g := by
    have e : (fun t : ℝ => (⟨(glLength a + 2) / 2, t⟩ : ℂ)) =
        fun t : ℝ => (((glLength a + 2) / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I :=
      funext fun t => Complex.mk_eq_add_mul_I _ _
    have : Continuous fun t : ℝ => (⟨(glLength a + 2) / 2, t⟩ : ℂ) := by
      rw [e]; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact hWc.comp this
  have hcg : gwIsoIS_c ha0 (ha) w = ∫ t in Ioc (0 : ℝ) 1, g t := by
    simp only [gwIsoIS_c, hLP, hg]
  -- the positive reading
  have h1 : ∀ t : ℝ, 1 * (crd k (ee (nodeU_chart.symm (expPolar ((glLength a + 2) / 2, t)))) -
      crd k (gwIsoIS_c ha0 (ha) w)) = gwIsoIS_m β (glLength a) ((glLength a + 2) / 2) *
        (crdL k (g t) - crdL k (∫ t in Ioc (0 : ℝ) 1, g t)) := fun t => by
    have e := gwIsoIS_eta_chi (β := β) (w := w)
      ((((glLength a + 2) / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    change ee (nodeU_chart.symm (expPolar ((glLength a + 2) / 2, t))) = _ at e
    rw [e, gwIsoIS_hat, ← hcg, ← Complex.mk_eq_add_mul_I]
    simp only [map_add, map_smul, map_sub, smul_eq_mul, crdL_apply, hg]
    ring
  -- the negative reading
  have hper : ∀ t, crdL k (g (t + 1)) = crdL k (g t) := fun t => by
    simp only [hg]
    have : (⟨(glLength a + 2) / 2, t + 1⟩ : ℂ) =
        ⟨(glLength a + 2) / 2, t⟩ + ((1 : ℤ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, gwIsoIS_W_add _ _ _ (gwIsoIS_pi_intI 1)]
  have h2 : ∀ t : ℝ, 1 * (crd k (ee (sig.symm (expPolar ((glLength a + 2) / 2, -t)))) -
      crd k (gwIsoIS_c ha0 (ha) w)) = gwIsoIS_m β (glLength a) (-((glLength a + 2) / 2)) *
        (crdL k (g (t + glTwist a)) - crdL k (∫ t in Ioc (0 : ℝ) 1, g t)) := fun t => by
    have e := gwIsoIS_eta_sig (β := β) (w := w) ⟨-((glLength a + 2) / 2), t⟩
    have hx : 2 * (Real.pi : ℂ) * (⟨-((glLength a + 2) / 2), t⟩ : ℂ) =
        -2 * Real.pi * ((((glLength a + 2) / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hx] at e
    change ee (sig.symm (expPolar ((glLength a + 2) / 2, -t))) = _ at e
    have hW : gwIsoIS_W ha0 (ha) w ⟨-((glLength a + 2) / 2), t⟩ = g (t + glTwist a) := by
      have : (⟨-((glLength a + 2) / 2), t⟩ : ℂ) =
          ⟨(glLength a + 2) / 2, t + glTwist a⟩ - gwIsoG_lam a := by
        apply Complex.ext
        · simp only [Complex.sub_re, gwIsoG_lam_re ha0 (ha)]; ring
        · simp [gwIsoG_lam, gwIsoT_P]
      rw [this, gwIsoIS_W_sub_lam]
    rw [e, gwIsoIS_hat, ← hcg, hW]
    simp only [map_add, map_smul, map_sub, smul_eq_mul, crdL_apply]
    ring
  have i1 := integral_congr_ae (μ := volume.restrict (Ioc (0 : ℝ) 1)) (Eventually.of_forall h1)
  have i2 := integral_congr_ae (μ := volume.restrict (Ioc (0 : ℝ) 1)) (Eventually.of_forall h2)
  erw [i1, i2]
  rw [gwIsoIC_int_avg hgc (crdL k)]
  have hsh := gwIsoIC_int_shift
    (G := fun t => gwIsoIS_m β (glLength a) (-((glLength a + 2) / 2)) *
      (crdL k (g t) - crdL k (∫ t in Ioc (0 : ℝ) 1, g t)))
    (fun t => by simp only [hper]) (glTwist a)
  rw [hsh, gwIsoIC_int_avg hgc (crdL k)]
  ring

include hβ hw in
/-- **The vector of the spliced section lies in the core at the length `φ(|a|) + 2`.** -/
theorem gwIsoIC_K : (a, (gwIsoIC_vec hD hS hF hβ ha0 ha1 hw).1) ∈ gwIsoFC_K S j δ h0 hmono hβ := by
  have hK : ∀ j' : Fin A.nn, A.node j' = pt 2 →
      (a, (gwIsoIC_vec hD hS hF hβ ha0 ha1 hw).1) ∈ gwIsoFC_K S j' δ h0 hmono hβ := by
    intro j' hj
    refine (gwIsoFC_K_iff_readings S hβ hS hj ha0 (ha)
      (gwIso2_isMatching (gwIsoIC_match hF ha0 ha1))
      (gwIsoIC_vec_isRep hD hS hF hβ ha0 ha1 hw)).2
      ⟨gwIsoU_mem hD _, fun k => ⟨gwIsoIC_av S hD hS hF hβ ha0 ha1 hw hj k, ?_⟩⟩
    refine Eventually.of_forall fun x => ?_
    rw [gwIsoIS_antiC hβ x.1 x.2, map_zero]
  rcases gwIsoIR_node j with h | h
  · exact hK j h
  · rw [← gwIsoFC_K_rev S j hβ]
    exact hK _ (by rw [S.node_π, h, gwIso_R_neg_pt2])

include hβ hw in
/-- **The vector of the spliced section lies in the core fibre of `gwIsoLS_splicing` over `a`.** -/
theorem gwIsoIC_core (hδ0 : 0 < δ 0) :
    (a, gwIsoIC_vec hD hS hF hβ ha0 ha1 hw) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core :=
  (gwIsoLS_core_iff S j hβ hF hD hδ0 a _).2 ⟨ha1, gwIsoIC_K S j hD hS hF hβ ha0 ha1 hw⟩

end Vec

/-! ## 4. The splicing isomorphism -/

section Iso

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Lin

variable {β : ℝ → ℝ} {a : ℂ}

/-- `⊕_a` is additive in the section. -/
lemma gwIsoIC_u_add (η η' : S2 → E) :
    gwIsoG_u β a (η + η') = gwIsoG_u β a η + gwIsoG_u β a η' := by
  funext x
  rcases x with p | z
  · rfl
  · change gwIsoG_u β a (η + η') (Sum.inr z : gwIsoT_Sa a) =
      gwIsoG_u β a η (Sum.inr z : gwIsoT_Sa a) + gwIsoG_u β a η' (Sum.inr z : gwIsoT_Sa a)
    rw [gwIsoG_u_cyl, gwIsoG_u_cyl, gwIsoG_u_cyl]
    simp only [Pi.add_apply, smul_add]
    abel

/-- `⊕_a` is homogeneous in the section. -/
lemma gwIsoIC_u_smul (c : ℝ) (η : S2 → E) : gwIsoG_u β a (c • η) = c • gwIsoG_u β a η := by
  funext x
  rcases x with p | z
  · rfl
  · change gwIsoG_u β a (c • η) (Sum.inr z : gwIsoT_Sa a) =
      c • gwIsoG_u β a η (Sum.inr z : gwIsoT_Sa a)
    rw [gwIsoG_u_cyl, gwIsoG_u_cyl]
    simp only [Pi.smul_apply, smul_add, smul_comm c]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]

variable (M E) in
/-- **The maps `M → E` which are locally `H³` at every point**, a subspace. -/
def gwIsoIC_H3 : Submodule ℝ (M → E) where
  carrier := {w | ∀ x, SobInvHloc 3 w x}
  zero_mem' _ := sobInvAt_const sobInv_LE2 (0 : E) _
  add_mem' h h' x := (h x).add (h' x)
  smul_mem' c _ h x := (h x).smul (h := fun _ => c) (Eventually.of_forall fun _ => contDiffAt_const)

end Lin

variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
  (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1

/-- `η_{x + y} = η_x + η_y`. -/
lemma gwIsoIC_eta_add (x y : SE 0) :
    gwIsoU_eta hD (x + y) = gwIsoU_eta hD x + gwIsoU_eta hD y :=
  gwIsoU_eq_of_isRep (gwIsoU_eta_spec hD _).1
    ((gwIsoU_eta_spec hD x).1.add (gwIsoU_eta_spec hD y).1)
    (gwIsoU_eta_spec hD _).2.2 ((gwIsoU_eta_spec hD x).2.2.add (gwIsoU_eta_spec hD y).2.2)

/-- `η_{c x} = c η_x`. -/
lemma gwIsoIC_eta_smul (c : ℝ) (x : SE 0) : gwIsoU_eta hD (c • x) = c • gwIsoU_eta hD x :=
  gwIsoU_eq_of_isRep (gwIsoU_eta_spec hD _).1 ((gwIsoU_eta_spec hD x).1.smul c)
    (gwIsoU_eta_spec hD _).2.2 ((gwIsoU_eta_spec hD x).2.2.smul c)

/-- **The core fibre over `a`**: the vectors fixed by the splicing projection `π_a` at the
length `φ(|a|) + 2`. -/
def gwIsoIC_fib : Submodule ℝ (SE 0) :=
  LinearMap.ker (((gwIsoLS_proj S j hβ hF hD a - ContinuousLinearMap.id ℝ (SE 0)) :
    SE 0 →L[ℝ] SE 0) : SE 0 →ₗ[ℝ] SE 0)

lemma gwIsoIC_mem_fib (x : SE 0) :
    x ∈ gwIsoIC_fib S j hD hF hβ (a := a) ↔ gwIsoLS_proj S j hβ hF hD a x = x := by
  simp [gwIsoIC_fib, sub_eq_zero]

include ha1 in
lemma gwIsoIC_fib_core (x : SE 0) :
    x ∈ gwIsoIC_fib S j hD hF hβ (a := a) ↔ (a, x) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core :=
  (gwIsoIC_mem_fib S j hD hF hβ x).trans ⟨fun h => ⟨ha1, h⟩, fun h => h.2⟩

/-- **`v ↦ ⊕_a η_v`** on the core fibre, into the maps which are locally `H³` on `S_a`. -/
def gwIsoIC_map :
    gwIsoIC_fib S j hD hF hβ (a := a) →ₗ[ℝ] gwIsoIC_H3 E (gwIsoT_surf ha0 (ha)).S where
  toFun x := ⟨fun y => gwIsoG_u β a (gwIsoU_eta hD x.1) y,
    gwIsoG_sobInvHloc ha0 (ha) hβ (gwIsoG_sec_eta hD hS x.1)⟩
  map_add' x y := Subtype.ext ((congrArg (gwIsoG_u β a) (gwIsoIC_eta_add hD x.1 y.1)).trans
    (gwIsoIC_u_add (gwIsoU_eta hD x.1) (gwIsoU_eta hD y.1)))
  map_smul' c x := Subtype.ext ((congrArg (gwIsoG_u β a) (gwIsoIC_eta_smul hD c x.1)).trans
    (gwIsoIC_u_smul c (gwIsoU_eta hD x.1)))

lemma gwIsoIC_map_apply (x : gwIsoIC_fib S j hD hF hβ (a := a)) (y : (gwIsoT_surf ha0 (ha)).S) :
    (gwIsoIC_map S j hD hS hF hβ ha0 ha1 x : (gwIsoT_surf ha0 (ha)).S → E) y =
      gwIsoG_u β a (gwIsoU_eta hD x.1) y := rfl

include hδ0 in
theorem gwIsoIC_map_injective : Injective (gwIsoIC_map S j hD hS hF hβ ha0 ha1) := by
  intro x x' h
  have he : gwIsoG_u β a (gwIsoU_eta hD x.1) = gwIsoG_u β a (gwIsoU_eta hD x'.1) :=
    congrArg Subtype.val h
  exact Subtype.ext (gwIsoLI_eta_inj S hβ hD hS hF hδ0 ha0
    ((gwIsoIC_fib_core S j hD hF hδ0 hβ ha1 x.1).1 x.2)
    ((gwIsoIC_fib_core S j hD hF hδ0 hβ ha1 x'.1).1 x'.2) he)

include hδ0 in
theorem gwIsoIC_map_surjective : Surjective (gwIsoIC_map S j hD hS hF hβ ha0 ha1) := by
  rintro ⟨w, hw⟩
  refine ⟨⟨gwIsoIC_vec hD hS hF hβ ha0 ha1 hw, (gwIsoIC_fib_core S j hD hF hδ0 hβ ha1 _).2
    (gwIsoIC_core S j hD hS hF hβ ha0 ha1 hw hδ0)⟩, Subtype.ext (funext fun y => ?_)⟩
  exact gwIsoIC_glued hD hS hF hβ ha0 ha1 hw y

include hδ0 in
/-- **The splicing isomorphism at the self-node** (§2.4): for `0 < |a| < a₁`,
`v ↦ ⊕_a η_v` is a linear bijection from the core fibre `{v ∈ H^{3,δ₀}_c : π_a v = v}` of the
splicing at the length `φ(|a|) + 2` onto the maps `S_a → E` which are locally `H³` at every
point of the torus `S_a`. -/
def gwIsoIC_equiv :
    gwIsoIC_fib S j hD hF hβ (a := a) ≃ₗ[ℝ] gwIsoIC_H3 E (gwIsoT_surf ha0 (ha)).S :=
  LinearEquiv.ofBijective (gwIsoIC_map S j hD hS hF hβ ha0 ha1)
    ⟨gwIsoIC_map_injective S j hD hS hF hδ0 hβ ha0 ha1,
      gwIsoIC_map_surjective S j hD hS hF hδ0 hβ ha0 ha1⟩

theorem gwIsoIC_equiv_apply (x : gwIsoIC_fib S j hD hF hβ (a := a))
    (y : (gwIsoT_surf ha0 (ha)).S) :
    (gwIsoIC_equiv S j hD hS hF hδ0 hβ ha0 ha1 x : (gwIsoT_surf ha0 (ha)).S → E) y =
      gwIsoG_u β a (gwIsoU_eta hD x.1) y := rfl

include hS in
/-- **Every locally `H³` map on the torus is a glued map `⊕_a η_v`** with `(a, v)` in the core
of the splicing at the length `φ(|a|) + 2`. -/
theorem gwIsoIC_exists (w : (gwIsoT_surf ha0 (ha)).S → E) (hw : ∀ x, SobInvHloc 3 w x) :
    ∃ v : SE 0, (a, v) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core ∧
      ∀ y, gwIsoG_u β a (gwIsoU_eta hD v) y = w y :=
  ⟨gwIsoIC_vec hD hS hF hβ ha0 ha1 hw, gwIsoIC_core S j hD hS hF hβ ha0 ha1 hw hδ0,
    gwIsoIC_glued hD hS hF hβ ha0 ha1 hw⟩

end Iso

end GWMemoir
