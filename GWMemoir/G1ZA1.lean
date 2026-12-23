import GWMemoir.GwIsoFormSaThm
import GWMemoir.GwIsoQOutScReg

/-!
# The reading of a vector of the fibre of the forms, on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §3.1
(p. 66), at the self-node of `sphereNode` along `u ≡ 0` into `Q = E`.

A vector `v` of level `0` of the fibre is represented by exactly one regular form, the glued form
`gwIsoCmpA_glue J F v`.  Its reading on `∂_s` is a map `f_v : S² → E`, `0` at `±e₂`.

* `g1za_disc_sobInvAt`, `g1za_neck_sobInvAt`, **`g1za_sobInvHloc_glue`**: when every block of `v`
  agrees with an element of `H^{k,δ'}`, the reading is locally `H^k` off `±e₂`.  This is
  `gwIsoCmpA_sobInvHloc_glue` with `k` in place of `2`.
* `g1za_rd J F v`: the reading `f_v` of a vector of the fibre; it is linear in `v`
  (`g1za_rd_add`, `g1za_rd_smul`, by the uniqueness of the regular form), determines `v`
  (`g1za_rd_inj`), and **`g1za_rd_continuous`**: `v ↦ f_v(y)` is continuous for every `y`.
* **`g1za_rd_hloc`**: for `v` on level `m`, `f_v` is locally `H^{2+m}` off `±e₂`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The disc terms -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} {r : ℕ}

/-- **A disc term is of class `SobInvAt r`**: `z ↦ ρ(τ z) · testForm φ i (τ z)(dτ(z) w(z))`,
for `ρ` smooth supported in the disc `i`, `w` smooth and readings `φ` of class `SobInvAt r`. -/
theorem g1za_disc_sobInvAt (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o x, SobInvAt saGL r (φ o) x)
    (i : Fin A.nd) {ρ : S2 → ℝ} (hρs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ)
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w)
    (z₀ : ℂ) :
    SobInvAt sobInv_Lℂ r (fun z => ρ (gwIsoCmpA_tau z) • testForm A φ i (gwIsoCmpA_tau z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau z (w z))) z₀ := by
  have hT : ChartsOnto sphereNode := S2_target
  have hτ := gwIsoCmpA_contMDiff_tau
  set τ := gwIsoCmpA_tau
  let c := A.center i
  let ε := A.ε i
  let V : Set ℂ := τ ⁻¹' discSet (X := sphereNode) c ε
  have hVo : IsOpen V := (isOpen_discSet (X := sphereNode) c ε).preimage hτ.continuous
  have hVs : ∀ z ∈ V, τ z ∈ (chartAt E2 c).source := fun z hz => by
    have := hz.1; rwa [extChartAt_source] at this
  let ψ : ℂ → E2 := fun z => chartAt E2 c (τ z)
  have hψ : ContDiffOn ℝ ∞ ψ V := fun z hz => by
    have h1 := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) (n := ∞) (x := c)
      (hVs z hz)).comp z (hτ z)
    exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt
  have hψ' : ContDiffOn ℝ ∞ (fun z => fderiv ℝ ψ z) V := hψ.fderiv_of_isOpen hVo (by simp)
  by_cases h₀ : τ z₀ ∈ tsupport ρ
  swap
  · have hopen : IsOpen {z | τ z ∉ tsupport ρ} :=
      (isClosed_tsupport ρ).isOpen_compl.preimage hτ.continuous
    refine (sobInvAt_const sobInv_Lℂ (0 : E) z₀).congr ?_
    filter_upwards [hopen.mem_nhds h₀] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hz₀ : z₀ ∈ V := hρ h₀
  have hV : V ∈ 𝓝 z₀ := hVo.mem_nhds hz₀
  let x : ℂ → ℝ × ℝ := fun z => placeInv (X := sphereNode) c ε (ψ z)
  have hx : ∀ z ∈ V, ContDiffAt ℝ ∞ x z := fun z hz =>
    (contDiff_placeInv (X := sphereNode) c ε).contDiffAt.comp z (hψ.contDiffAt (hVo.mem_nhds hz))
  have hcut : ∀ z ∈ V, discCut (x z) ≠ 0 := fun z hz => by
    have h : x z ∈ discD := hz.2
    exact (discCut_pos h).ne'
  -- the strip coordinate has the smooth left inverse `χ ∘ discPt`
  have hinv : ∀ z ∈ V, sphereNode.discPt c ε (x z) = τ z := fun z hz => by
    change (extChartAt 𝓘(ℝ, E2) c).symm (sphereNode.place c ε
      (placeInv (X := sphereNode) c ε (extChartAt 𝓘(ℝ, E2) c (τ z)))) = τ z
    rw [place_placeInv c (A.ε_pos i).ne']
    exact (extChartAt 𝓘(ℝ, E2) c).left_inv (by rw [extChartAt_source]; exact hVs z hz)
  have hφx : ∀ o, SobInvAt sobInv_Lℂ r (fun z => φ o (x z)) z₀ := fun o =>
    (hφ o (x z₀)).comp (ψ := x) (φ := fun p => nodeU_chart (sphereNode.discPt c ε p)) rfl (by
      filter_upwards [hV] with z hz
      refine ⟨hx z hz, ?_, ?_⟩
      · rw [hinv z hz]; exact nodeSa_chi_chi_symm z
      · have hy : sphereNode.discPt c ε (x z) ∈ nodeU_chart.source := by
          rw [hinv z hz]; exact nodeSa_chi_symm_mem z
        have h := (contMDiffAt_holChart (-1) (by norm_num) hy).comp (x z)
          (contMDiff_discPt hT c ε (x z))
        exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp))
  -- the coefficients are smooth
  have hρc : ContDiff ℝ ∞ fun z => ρ (τ z) := contMDiff_iff_contDiff.1 (hρs.comp hτ)
  have hcoef : ∀ d : Fin 2, ∀ z ∈ V, ContDiffAt ℝ ∞
      (fun z => ρ (τ z) * (discCut (x z))⁻¹ * (fderiv ℝ ψ z (w z)) d) z := fun d z hz =>
    (hρc.contDiffAt.mul ((contDiff_discCut.contDiffAt.comp z (hx z hz)).inv (hcut z hz))).mul
      ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.contDiffAt.comp z
        ((hψ'.contDiffAt (hVo.mem_nhds hz)).clm_apply hw.contDiffAt))
  have hmain : SobInvAt sobInv_Lℂ r (fun z => ∑ k : Fin (Module.finrank ℝ E), ∑ d : Fin 2,
      (ρ (τ z) * (discCut (x z))⁻¹ * (fderiv ℝ ψ z (w z)) d) •
        (φ (i, d, k) (x z) • Module.finBasis ℝ E k)) z₀ := by
    refine gwIsoQ_Out_sobInvAtSum _ fun k _ => gwIsoQ_Out_sobInvAtSum _ fun d _ => ?_
    exact (gwIsoCmpA_sobInvAt_vec (hφx (i, d, k)) _).smul
      (Filter.mem_of_superset hV fun z hz => hcoef d z hz)
  refine hmain.congr ?_
  filter_upwards [hV] with z hz
  have e : testForm A φ i (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z (w z)) =
      (discCut (x z))⁻¹ • (Module.finBasis ℝ E).equivFun.symm fun k =>
        ∑ d' : Fin 2, φ (i, d', k) (x z) * (fderiv ℝ ψ z (w z)) d' := by
    refine (testForm_applyX A φ i (τ z) _).trans ?_
    erw [tcc_mfderivX hτ (A.center i) (hVs z hz) (w z)]
    rfl
  refine Eq.trans ?_ (congrArg (ρ (τ z) • ·) e).symm
  simp only [Module.Basis.equivFun_symm_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  ring

end Disc

/-! ## 2. The neck terms -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} {r : ℕ}

/-- A periodic map of class `SobInvAt r`, read through `log`, is of class `SobInvAt r` at every
`u ≠ 0`. -/
lemma g1za_logE_sobInvAt {G : ℝ × ℝ → E} (hG : ∀ x, SobInvAt saGL r G x)
    (hper : ∀ s t, G (s, t + 1) = G (s, t)) {u₀ : ℂ} (hu₀ : u₀ ≠ 0) :
    SobInvAt sobInv_Lℂ r (fun u => G (logE u)) u₀ := by
  have h : SobInvAt saGL r ((fun u => G (logE u)) ∘ expPolar) (logE u₀) :=
    (hG (logE u₀)).congr (Eventually.of_forall fun p => (comp_logE_expPolar hper p).symm)
  have h2 := saG_sobInvAt_expPolar h
  rwa [expPolar_logE hu₀] at h2

/-- The polar values of the neck forms are of class `SobInvAt r` when the readings are. -/
lemma g1za_neckVal_sobInvAt (s₀ : ℝ) {γ : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
    (hγ : ∀ k x, SobInvAt saGL r (γ k) x) (x : ℝ × ℝ) : SobInvAt saGL r (neckVal E s₀ γ) x := by
  have h : SobInvAt saGL r (fun p => ∑ k, neckWt s₀ p.1 • (γ k p • Module.finBasis ℝ E k)) x :=
    gwIsoQ_Out_sobInvAtSum _ fun k _ => (gwIsoCmpA_sobInvAt_vec (hγ k x) _).smul
      (Eventually.of_forall fun p => ((contDiff_neckWt s₀).comp contDiff_fst).contDiffAt)
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only [neckVal, Module.Basis.equivFun_symm_apply, smul_smul]

/-- **A neck term is of class `SobInvAt r`** at every `z ≠ 0`:
`z ↦ χ_j(τ z) · ξN_j(τ z)(dτ(z) w(z))`, for `w` smooth and neck readings `γ` periodic of class
`SobInvAt r`. -/
theorem g1za_neck_sobInvAt (J : AlmostComplexStructure E E) (hS : gwIso2_IsStd A)
    (hC : gwIsoKD_Charts A) (γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (hγ : ∀ jk x, SobInvAt saGL r (γ jk) x) (hper : ∀ jk s t, γ jk (s, t + 1) = γ jk (s, t))
    (j : Fin A.nn) {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    SobInvAt sobInv_Lℂ r (fun z => chiSN (A.hol j) (A.s0 j) (gwIsoCmpA_tau z) •
      gwIsoFD_neckForm A (J.J 0) γ j (gwIsoCmpA_tau z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau z (w z))) z₀ := by
  have hτ := gwIsoCmpA_contMDiff_tau
  set τ := gwIsoCmpA_tau
  set φc := A.hol j
  set G : ℝ × ℝ → E := neckVal E (A.s0 j) fun k => γ (j, k)
  have hGper : ∀ s t, G (s, t + 1) = G (s, t) := neckVal_periodic _ fun k => hper (j, k)
  have hGs : ∀ x, SobInvAt saGL r G x := g1za_neckVal_sobInvAt _ fun k => hγ (j, k)
  have hsrc : ∀ z, z ≠ 0 → τ z ∈ φc.source := fun z hz => by
    rcases gwIsoCmp_hol hS j with ⟨h, -⟩ | ⟨h, -⟩
    · rw [show φc = nodeU_chart from h]; exact nodeSa_chi_symm_mem z
    · rw [show φc = sig from h]; exact (mem_sig_source_iff _).2 (sobInv_chi_symm_ne_pt2 hz)
  have hU : ∀ᶠ z in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀
  set θ : ℂ → ℂ := fun z => φc (τ z)
  have hθ : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ θ z := fun z hz =>
    contMDiffAt_iff_contDiffAt.1 ((hC.smooth j _ (hsrc z hz)).comp z (hτ z))
  have hθ0 : ∀ z, z ≠ 0 → θ z ≠ 0 := fun z hz h0 => by
    obtain ⟨hn, hn0, -⟩ := A.isHol j
    have e := φc.injOn (hsrc z hz) hn (h0.trans hn0.symm)
    rcases gwIsoIR_node j with h | h
    · exact sobInv_chi_symm_ne_pt2 hz (e.trans h)
    · exact nodeSa_chi_symm_ne z (e.trans h)
  have hd : ∀ z, z ≠ 0 → ∀ u : ℂ,
      dChart φc (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z u) = fderiv ℝ θ z u := by
    intro z hz u
    have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φc (τ z) := ((A.isHol j).2.2 _ (hsrc z hz)).1
    have h := mfderiv_comp z hφd ((hτ.mdifferentiable (by simp)) z)
    rw [mfderiv_eq_fderiv] at h
    exact (congrArg (fun L => L u) h).symm
  -- the coefficients
  let m : ℂ → ℂ := fun z =>
    Complex.conjCLE (dChart φc (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z (w z))) *
      Complex.conjCLE (-2 * Real.pi * θ z)⁻¹
  let g : ℂ → ℝ := fun z => gN (A.s0 j) (‖θ z‖ ^ 2)
  have hm : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ m z := fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun z => Complex.conjCLE (fderiv ℝ θ z (w z)) *
        Complex.conjCLE (-2 * Real.pi * θ z)⁻¹) z :=
      (Complex.conjCLE.contDiff.contDiffAt.comp z
        (((hθ z hz).fderiv_right (m := ∞) (by simp)).clm_apply hw.contDiffAt)).mul
        (Complex.conjCLE.contDiff.contDiffAt.comp z
          ((contDiffAt_inv ℝ (two_pi_mul_ne (hθ0 z hz))).comp z
            ((contDiff_const.mul contDiff_id).contDiffAt.comp z (hθ z hz))))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with z' hz'
    simp only [m, hd z' hz']
  have hg : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ g z := fun z hz =>
    (contDiff_gN _).contDiffAt.comp z ((contDiff_norm_sq ℝ).contDiffAt.comp z (hθ z hz))
  -- the term
  have hval : ∀ z, z ≠ 0 → chiSN φc (A.s0 j) (τ z) • gwIsoFD_neckForm A (J.J 0) γ j (τ z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z (w z)) =
      (g z * (m z).re) • G (logE (θ z)) + (g z * (m z).im) • J.J 0 (G (logE (θ z))) :=
    fun z hz => gwIsoCmpA_neckTerm_eq (J.J 0) (acs_sq J 0) (hsrc z hz) (A.s0 j) G _
  have hHs : SobInvAt sobInv_Lℂ r ((fun u => G (logE u)) ∘ θ) z₀ :=
    (g1za_logE_sobInvAt hGs hGper (hθ0 z₀ hz₀)).comp (ψ := θ)
      (φ := fun u => nodeU_chart (φc.symm u)) rfl (by
        filter_upwards [hU] with z hz
        have hl : φc.symm (θ z) = τ z := φc.left_inv (hsrc z hz)
        refine ⟨hθ z hz, ?_, ?_⟩
        · rw [hl]; exact nodeSa_chi_chi_symm z
        · have hy : φc.symm (θ z) ∈ nodeU_chart.source := by
            rw [hl]; exact nodeSa_chi_symm_mem z
          have h := (contMDiffAt_holChart (-1) (by norm_num) hy).comp (θ z)
            (hC.smooth_symm j (θ z))
          exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp))
  have hmain : SobInvAt sobInv_Lℂ r (fun z => (g z * (m z).re) • G (logE (θ z)) +
      (g z * (m z).im) • J.J 0 (G (logE (θ z)))) z₀ :=
    (hHs.smul (hU.mono fun z hz =>
      (hg z hz).mul (Complex.reCLM.contDiff.contDiffAt.comp z (hm z hz)))).add
      ((gwIsoIR_sobInvAt_clm hHs (J.J 0)).smul (hU.mono fun z hz =>
        (hg z hz).mul (Complex.imCLM.contDiff.contDiffAt.comp z (hm z hz))))
  refine hmain.congr ?_
  filter_upwards [hU] with z hz
  exact (hval z hz).symm

end Neck

/-! ## 3. The reading of the glued form -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (F : FormGlueN A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {r : ℕ}

/-- The blocks of `v` agree almost everywhere with elements of `H^{r,δ'}`. -/
def G1zaBlk (r : ℕ) (v : (fibreBlocks A δ h0 hmono) 0) : Prop :=
  (∀ o x, SobInvAt saGL r (gwIsoCmpA_phi v o) x) ∧
    ∀ jk x, SobInvAt saGL r (gwIsoCmpA_gam v jk) x

/-- **The glued form along `τ`** is of class `SobInvAt r` at every `z ≠ 0`. -/
theorem g1za_G_sobInvAt (hS : gwIso2_IsStd A) (hC : gwIsoKD_Charts A)
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : G1zaBlk r v) {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) {z₀ : ℂ}
    (hz₀ : z₀ ≠ 0) :
    SobInvAt sobInv_Lℂ r (fun z => glueForm F (testForm A (gwIsoCmpA_phi v))
      (gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v)) (gwIsoCmpA_tau z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau z (w z))) z₀ := by
  have hφ := hv.1
  have hγ := hv.2
  have h := (gwIsoQ_Out_sobInvAtSum Finset.univ fun i _ =>
      g1za_disc_sobInvAt (gwIsoCmpA_phi v) hφ i (F.ρ i).contMDiff (F.hρ i) hw z₀).add
    (gwIsoQ_Out_sobInvAtSum Finset.univ fun j _ =>
      g1za_neck_sobInvAt J hS hC (gwIsoCmpA_gam v) hγ (gwIsoCmpA_gam_per v) j hw hz₀)
  refine h.congr (Eventually.of_forall fun z => ?_)
  exact (gwIsoCmpA_glueForm_apply F _ _ (gwIsoCmpA_tau z) _).symm

/-- **The reading of the glued form is locally `H^r` off `±e₂`.** -/
theorem g1za_sobInvHloc_glue (hS : gwIso2_IsStd A) (hC : gwIsoKD_Charts A)
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : G1zaBlk r v) {y : S2} (h2 : y ≠ pt 2)
    (hn : y ≠ -pt 2) :
    SobInvHloc r (gwIsoCmp_read (gwIsoCmpA_glue J F v)) y := by
  have hy : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hn
  have hz₀ : nodeU_chart y ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hn).1 h)
  rw [gwIsoCmpA_glue, gwIsoCmpA_read_reset]
  refine (sobInvHloc_iff_hol (-1) (by norm_num) hy _).2 ?_
  have h1 := g1za_G_sobInvAt J F hS hC hv (w := fun z => -2 * Real.pi * z)
    (by fun_prop) hz₀
  have h2' := g1za_G_sobInvAt J F hS hC hv (w := fun z => Complex.I * (-2 * Real.pi * z))
    (by fun_prop) hz₀
  have hmain := (h1.add (gwIsoIR_sobInvAt_clm h2' (J.J 0))).smul (h := fun _ => (1 / 2 : ℝ))
    (Eventually.of_forall fun _ => contDiffAt_const)
  refine hmain.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
  change _ = gwIsoCmp_read _ (gwIsoCmpA_tau z)
  rw [gwIsoCmp_read_of (gwIsoCmpA_tau_not_nd hz), gwIsoCmpA_ds_tau hz]
  refine Eq.trans ?_ (gwIsoCmpA_projF_apply (J.J 0) _ (gwIsoCmpA_tau z) _).symm
  rw [gwIsoCmpA_j_tau hS]
  rfl

end Read

/-! ## 4. The reading of a vector -/

section Rd

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (F : FormGlueN A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The reading of a block tuple**: the reading on `∂_s` of the glued form of the continuous
representatives of its blocks. -/
def g1za_rd (v : (fibreBlocks A δ h0 hmono) 0) : S2 → E := gwIsoCmp_read (gwIsoCmpA_glue J F v)

lemma g1za_rd_pt2 (v : (fibreBlocks A δ h0 hmono) 0) : g1za_rd J F v (pt 2) = 0 :=
  gwIsoCmp_read_pt2 _

lemma g1za_rd_neg (v : (fibreBlocks A δ h0 hmono) 0) : g1za_rd J F v (-pt 2) = 0 :=
  gwIsoCmp_read_neg2 _

/-- A testForm value depends continuously on the blocks. -/
lemma g1za_testForm_continuous (i : Fin A.nd) (y : sphereNode.S) (W : E2) :
    Continuous fun v : (fibreBlocks A δ h0 hmono) 0 =>
      testForm A (gwIsoCmpA_phi v) i y W := by
  have hφ : ∀ o x, Continuous fun v : (fibreBlocks A δ h0 hmono) 0 => gwIsoCmpA_phi v o x :=
    fun o x => (gwIsoQ_repCLM (Neck.δ_nonneg δ h0 hmono 0) x).continuous.comp
      ((continuous_apply o).comp continuous_fst)
  have e : (fun v : (fibreBlocks A δ h0 hmono) 0 => testForm A (gwIsoCmpA_phi v) i y W) =
      fun v => (discCut (stripPt (A.center i) (A.ε i) y))⁻¹ •
        (LinearMap.toContinuousLinearMap (Module.finBasis ℝ E).equivFun.symm.toLinearMap)
          (fun k => ∑ d' : Fin 2, gwIsoCmpA_phi v (i, d', k) (stripPt (A.center i) (A.ε i) y) •
            (tangentCoordChange 𝓘(ℝ, E2) y (A.center i) y W) d') := by
    funext v
    simp only [testForm, smul_apply, ContinuousLinearMap.comp_apply]
    congr 2
  rw [e]
  refine continuous_const.smul ((ContinuousLinearMap.continuous _).comp
    (continuous_pi fun k => continuous_finsetSum _ fun d _ => (hφ _ _).smul continuous_const))

/-- A neck form value depends continuously on the blocks. -/
lemma g1za_neckForm_continuous (j : Fin A.nn) (y : sphereNode.S) (W : E2) :
    Continuous fun v : (fibreBlocks A δ h0 hmono) 0 =>
      gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v) j y W := by
  have hγ : ∀ o x, Continuous fun v : (fibreBlocks A δ h0 hmono) 0 => gwIsoCmpA_gam v o x :=
    fun o x => (gwIsoQ_repCLM (Neck.δ_nonneg δ h0 hmono 0) x).continuous.comp
      ((continuous_apply o).comp continuous_snd)
  by_cases hy : y ∈ (A.hol j).source
  · have hG : Continuous fun v : (fibreBlocks A δ h0 hmono) 0 =>
        neckVal E (A.s0 j) (fun k => gwIsoCmpA_gam v (j, k)) (logE (A.hol j y)) := by
      have e : (fun v : (fibreBlocks A δ h0 hmono) 0 =>
          neckVal E (A.s0 j) (fun k => gwIsoCmpA_gam v (j, k)) (logE (A.hol j y))) =
          fun v => ∑ k, neckWt (A.s0 j) (logE (A.hol j y)).1 •
            (gwIsoCmpA_gam v (j, k) (logE (A.hol j y)) • Module.finBasis ℝ E k) := by
        funext v
        simp only [neckVal, Module.Basis.equivFun_symm_apply, smul_smul]
      rw [e]
      exact continuous_finsetSum _ fun k _ => ((hγ _ _).smul continuous_const).const_smul _
    simp only [gwIsoFD_neckForm, neckFormN_apply_of_mem _ _ hy, neckCoef, cmulL_apply]
    fun_prop
  · have e : (fun v : (fibreBlocks A δ h0 hmono) 0 =>
        gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v) j y W) = fun _ => 0 := by
      funext v
      simp [gwIsoFD_neckForm, neckFormN, hy]
    rw [e]
    exact continuous_const

/-- A value of the glued form depends continuously on the blocks. -/
lemma g1za_glueForm_continuous (y : sphereNode.S) (W : E2) :
    Continuous fun v : (fibreBlocks A δ h0 hmono) 0 =>
      glueForm F (testForm A (gwIsoCmpA_phi v))
        (gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v)) y W := by
  simp only [gwIsoCmpA_glueForm_apply]
  exact (continuous_finsetSum _ fun i _ =>
    (g1za_testForm_continuous i y W).const_smul _).add
    (continuous_finsetSum _ fun j _ => (g1za_neckForm_continuous J j y W).const_smul _)

/-- **The value of the reading at a point is continuous in the vector.** -/
theorem g1za_rd_continuous (y : S2) :
    Continuous fun v : (fibreBlocks A δ h0 hmono) 0 => g1za_rd J F v y := by
  by_cases hy : gwIsoCmp_nd y
  · have e : (fun v : (fibreBlocks A δ h0 hmono) 0 => g1za_rd J F v y) = fun _ => 0 := by
      funext v
      rcases hy with rfl | rfl
      · exact g1za_rd_pt2 J F v
      · exact g1za_rd_neg J F v
    rw [e]; exact continuous_const
  have hG := g1za_glueForm_continuous J F (δ := δ) (h0 := h0) (hmono := hmono) y
  have e : (fun v : (fibreBlocks A δ h0 hmono) 0 => g1za_rd J F v y) = fun v =>
      (1 / 2 : ℝ) • (glueForm F (testForm A (gwIsoCmpA_phi v))
        (gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v)) y (gwIsoCmp_ds y) +
        J.J 0 (glueForm F (testForm A (gwIsoCmpA_phi v))
        (gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v)) y (sphereNode.j.J y (gwIsoCmp_ds y)))) := by
    funext v
    rw [g1za_rd, gwIsoCmpA_glue, gwIsoCmpA_read_reset, gwIsoCmp_read_of hy]
    exact gwIsoCmpA_projF_apply (J.J 0) _ y _
  rw [e]
  exact ((hG _).add ((J.J 0).continuous.comp (hG _))).const_smul _

/-! ## 5. The reading on the vectors of the fibre -/

variable {J}
variable (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)

include hS hF in
/-- **The reading determines the regular form**: a regular form representing `v` has the reading
`f_v`. -/
theorem g1za_rd_eq {v : (fibreBlocks A δ h0 hmono) 0} {ξ : Form E sphereNode}
    (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono) (hr : IsFormRep ξ v) :
    g1za_rd J F v = gwIsoCmp_read ξ := by
  have hv := gwIsoCmp_mem_fibreSpace hξ hr
  rw [g1za_rd, gwIsoCmp_rep_unique J hS (gwIsoCmpA_glue_mem_reg J hS hF F hv) hξ
    (gwIsoCmpA_isFormRep_glue J (gwIsoKD_charts_of_std hF hS) F hF hv) hr]

include hS hF in
theorem g1za_rd_add {v w : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace J A δ h0 hmono)
    (hw : w ∈ fibreSpace J A δ h0 hmono) :
    g1za_rd J F (v + w) = g1za_rd J F v + g1za_rd J F w := by
  have hC := gwIsoKD_charts_of_std hF hS
  rw [g1za_rd_eq F hS hF (add_mem (gwIsoCmpA_glue_mem_reg J hS hF F hv)
    (gwIsoCmpA_glue_mem_reg J hS hF F hw)) ((gwIsoCmpA_isFormRep_glue J hC F hF hv).add
      (gwIsoCmpA_isFormRep_glue J hC F hF hw)), gwIsoCmp_read_add]
  rfl

include hS hF in
theorem g1za_rd_smul (c : ℝ) {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace J A δ h0 hmono) : g1za_rd J F (c • v) = c • g1za_rd J F v := by
  have hC := gwIsoKD_charts_of_std hF hS
  rw [g1za_rd_eq F hS hF (Submodule.smul_mem _ c (gwIsoCmpA_glue_mem_reg J hS hF F hv))
    ((gwIsoCmpA_isFormRep_glue J hC F hF hv).smul c), gwIsoCmp_read_smul]
  rfl

include hS hF in
/-- **A vector of the fibre is determined by its reading.** -/
theorem g1za_rd_inj {v w : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace J A δ h0 hmono)
    (hw : w ∈ fibreSpace J A δ h0 hmono) (h : g1za_rd J F v = g1za_rd J F w) : v = w := by
  have hC := gwIsoKD_charts_of_std hF hS
  have e : gwIsoCmpA_glue J F v = gwIsoCmpA_glue J F w := by
    rw [← gwIsoCmp_form_read J (gwIsoCmpA_glue_mem J F v),
      ← gwIsoCmp_form_read J (gwIsoCmpA_glue_mem J F w)]
    exact congrArg _ h
  have h1 := gwIsoCmpA_isFormRep_glue J hC F hF hv
  rw [e] at h1
  exact h1.unique (gwIsoCmpA_isFormRep_glue J hC F hF hw)

lemma g1za_ae_of_eq {f g : Lp ℝ 2 cyl} (h : f = g) : (f : ℝ × ℝ → ℝ) =ᵐ[cyl] g := by rw [h]

/-- The blocks of a vector of level `m` are of class `SobInvAt (2 + m)`. -/
theorem g1za_blk_lvl (m : ℕ) (v : (fibreBlocks A δ h0 hmono) m) :
    G1zaBlk (2 + m) ((fibreBlocks A δ h0 hmono).toBase m v) := by
  refine ⟨fun o x => ?_, fun o x => ?_⟩
  · exact gwIsoQOS_rep_sobInvAt (v.1 o) (gwIsoQ_repH_continuous _) (gwIsoQ_repH_per _)
      ((g1za_ae_of_eq (val_fibre_toBase m v o).symm).trans (gwIsoQ_repH_ae _)) x
  · exact gwIsoQOS_rep_sobInvAt (v.2 o) (gwIsoQ_repH_continuous _) (gwIsoQ_repH_per _)
      ((g1za_ae_of_eq (val_fibreNeck_toBase δ h0 hmono m v o).symm).trans (gwIsoQ_repH_ae _)) x

include hS hF in
/-- **On level `m` the reading is locally `H^{2+m}` off `±e₂`.** -/
theorem g1za_rd_hloc (m : ℕ) (v : (fibreBlocks A δ h0 hmono) m) {y : S2} (h2 : y ≠ pt 2)
    (hn : y ≠ -pt 2) :
    SobInvHloc (2 + m) (g1za_rd J F ((fibreBlocks A δ h0 hmono).toBase m v)) y :=
  g1za_sobInvHloc_glue J F hS (gwIsoKD_charts_of_std hF hS) (g1za_blk_lvl m v) h2 hn

end Rd

end GWMemoir
