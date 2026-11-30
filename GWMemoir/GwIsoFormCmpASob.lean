import GWMemoir.GwIsoFormCmpARep
import GWMemoir.GwIsoIsoRep
import GWMemoir.GwIsoQOut

/-!
# The reading of the glued form is locally `H²` off the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4), §1.2 (p. 7) and §3.1 (p. 66), at the self-node of `sphereNode` along `u ≡ 0` into
`Q = E`, on an atlas with stereographic neck charts and `gwIsoKI_Far`.

The form `gwIsoCmpA_glue J F v` of `GWMemoir.GwIsoFormCmpARep` represents every vector `v` of
the fibre.  Its reading on `∂_s` is read in the chart `χ` at `e₂`, `τ = χ⁻¹ : ℂ → S²`: at
`τ(z)`, `z ≠ 0`, `∂_s = dτ(z)(-2πz)` (`gwIsoCmpA_ds_tau`) and `j ∂_s = dτ(z)(-2πiz)`
(`gwIsoCmpA_j_tau`).

* `gwIsoCmpA_rep_sobInvAt`: the continuous periodic representative of an element of `H^{2,δ}`
  is of class `SobInvAt 2` at every point (as `gwIsoQ_rep_sobInvAt` for `H³`).
* **`gwIsoCmpA_disc_sobInvAt`**: a disc term `ρ(τ z) · testForm(τ z)(dτ(z) w(z))` is of class
  `SobInvAt 2` at every point, for `w` smooth and readings of class `SobInvAt 2`; the strip
  coordinate `z ↦ placeInv(chart(τ z))` has the smooth left inverse `χ ∘ discPt`.
* **`gwIsoCmpA_neck_sobInvAt`**: a neck term `χ_j(τ z) · ξN_j(τ z)(dτ(z) w(z))` is of class
  `SobInvAt 2` at every `z ≠ 0`: it is `cmulL(m(z)) (F(log θ(z)))`, `θ = φ_j ∘ τ`, with `m`
  smooth, and `F` periodic of class `SobInvAt 2` (`saG_sobInvAt_expPolar`).
* **`gwIsoCmpA_sobInvHloc_glue`**: the reading of `gwIsoCmpA_glue J F v` is locally `H²`
  (`SobInvHloc 2`) at every point off `±e₂`; `gwIsoCmpA_continuousAt_glue`: it is continuous
  there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The continuous representatives of `H²` are of class `SobInvAt 2` -/

section Rep

variable {δ : ℝ} {hδ : 0 ≤ δ}

/-- **The continuous periodic representative of an element of `H^{2,δ}` is of class
`SobInvAt 2` at every point**, read in the strip coordinates. -/
theorem gwIsoCmpA_rep_sobInvAt (u : H 2 hδ) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (hug : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g)
    (z : ℝ × ℝ) : SobInvAt saGL 2 g z := by
  set ϑ := 1 / 2 - z.2
  have hrot : (H.val (Neck.shH 0 ϑ u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => g (x.1, x.2 - ϑ) := by
    have h1 := Neck.val_shH 0 ϑ u
    have h2 := (Neck.measurePreserving_shT 0 ϑ).quasiMeasurePreserving.ae_eq_comp hug
    refine h1.trans (h2.trans (Eventually.of_forall fun x => ?_))
    obtain ⟨n, hn⟩ := Neck.rot_int ϑ x.2
    simp only [Function.comp, Neck.shT, sub_zero]
    rw [hn, gwIsoQ_rep_perInt hper]
  have hG : SobInvGood 2 fun x => g (x.1, x.2 - ϑ) := saG_good_of_ae hδ _ hrot
  have hgood : ∀ ℓ : ℝ →L[ℝ] ℝ, SobInvGood 2 (sobInv_cut saGL g ℓ z (1 / 4)) := by
    intro ℓ
    have hℓ : ∀ r : ℝ, ℓ r = ℓ 1 * r := fun r => by
      rw [mul_comm, ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
    have h := saG_good_recut (k := 2) (hG.const_mul (ℓ 1)) (p₁ := (z.1, 1 / 2)) (ρ := 1 / 4)
      (by norm_num) (b := fun _ => 1)
      (G := fun p => ℓ (g (sobInv_pl saGL z (1 / 4) p))) contDiff_const
      (fun p _ => by
        simp only [saGTheta, sobInv_pl, ContinuousLinearEquiv.refl_apply, one_mul]
        conv_rhs => rw [hℓ]
        congr 2
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ϑ]; ring)
      (fun _ _ => one_ne_zero)
      (fun p hp => by
        have hb := abs_le.1 (sobInv_K_bdd hp).2
        refine ⟨mem_univ _, ?_, ?_⟩ <;> simp only [saGTheta] <;> linarith)
    exact h
  exact saG_sobInvAt_of_cut hg.continuousAt (by norm_num) hgood

/-- The same for the chosen representative `gwIsoQ_repH`. -/
theorem gwIsoCmpA_repH_sobInvAt (u : H 2 hδ) (z : ℝ × ℝ) : SobInvAt saGL 2 (gwIsoQ_repH u) z :=
  gwIsoCmpA_rep_sobInvAt u (gwIsoQ_repH_continuous u) (gwIsoQ_repH_per u) (gwIsoQ_repH_ae u) z

end Rep

/-! ## 2. Vectors, and the chart `τ = χ⁻¹` -/

section Tau

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- A scalar function of class `SobInvAt` times a constant vector. -/
lemma gwIsoCmpA_sobInvAt_vec {L : (ℝ × ℝ) ≃L[ℝ] V} {g : V → ℝ} {w : V} (hg : SobInvAt L k g w)
    (e : F) : SobInvAt L k (fun v => g v • e) w :=
  gwIsoIR_sobInvAt_clm hg ((ContinuousLinearMap.id ℝ ℝ).smulRight e)

/-- `τ = χ⁻¹ : ℂ → S²`. -/
abbrev gwIsoCmpA_tau : ℂ → S2 := nodeU_chart.symm

lemma gwIsoCmpA_contMDiff_tau : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ gwIsoCmpA_tau :=
  contMDiff_holChart_symm (-1) (by norm_num)

lemma gwIsoCmpA_tau_not_nd {z : ℂ} (hz : z ≠ 0) : ¬ gwIsoCmp_nd (gwIsoCmpA_tau z) :=
  gwIsoCmp_not_nd.2 ⟨sobInv_chi_symm_ne_pt2 hz, nodeSa_chi_symm_ne z⟩

/-- **`∂_s` in the chart `χ`**: `∂_s = dτ(z)(-2πz)` at `τ(z)`, `z ≠ 0`. -/
lemma gwIsoCmpA_ds_tau {z : ℂ} (hz : z ≠ 0) :
    gwIsoCmp_ds (gwIsoCmpA_tau z) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau z (-2 * Real.pi * z : ℂ) := by
  obtain ⟨p, rfl⟩ : ∃ p, expPolar p = z := ⟨logE z, expPolar_logE hz⟩
  have e1 : gwIsoCmpA_tau (expPolar p) = gwIsoCmp_P p := by rw [gwIsoCmp_P_eq]
  rw [e1, gwIsoCmp_ds_P]
  unfold gwIsoCmp_D
  have hτ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau (expPolar p) :=
    (gwIsoCmpA_contMDiff_tau.mdifferentiable (by simp)) _
  have hE : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar p :=
    (differentiable_expPolar p).mdifferentiableAt
  have h := mfderiv_comp p hτ hE
  have eP : gwIsoCmp_P = gwIsoCmpA_tau ∘ expPolar := rfl
  rw [eP, h, mfderiv_eq_fderiv]
  exact congrArg (fun v => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau (expPolar p) v)
    (fderiv_expPolar_one_zero p)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}

/-- The chart `χ` is a holomorphic chart at `e₂` (it is the neck chart of the atlas there). -/
lemma gwIsoCmpA_isHol_chi (hS : gwIso2_IsStd A) : sphereNode.IsHolChart nodeU_chart (pt 2) := by
  have hm : s(pt 2, -pt 2) ∈ sphereNode.nodes := rfl
  obtain ⟨j, hj⟩ := A.nodal_node _ hm (pt 2) (Sym2.mem_mk_left _ _)
  have h := A.isHol j
  rcases gwIsoCmp_hol hS j with ⟨h1, -⟩ | ⟨-, h2⟩
  · rw [h1, hj] at h; exact h
  · exact absurd (hj.symm.trans h2) gwIsoCmp_pt2_ne

/-- **`j ∂ = ∂(i ·)` in the chart `χ`**: `j dτ(z) u = dτ(z)(i u)`. -/
lemma gwIsoCmpA_j_tau (hS : gwIso2_IsStd A) (z u : ℂ) :
    sphereNode.j.J (gwIsoCmpA_tau z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau z u) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau z (Complex.I * u) :=
  (mfderiv_symm_I (gwIsoCmpA_isHol_chi hS) (mem_univ z)
    ((gwIsoCmpA_contMDiff_tau.mdifferentiable (by simp)) z) u).symm

end Tau

/-! ## 3. The disc terms -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}

/-- **A disc term is of class `SobInvAt 2`**: `z ↦ ρ(τ z) · testForm φ i (τ z)(dτ(z) w(z))`,
for `ρ` smooth supported in the disc `i`, `w` smooth and readings `φ` of class `SobInvAt 2`. -/
theorem gwIsoCmpA_disc_sobInvAt (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o x, SobInvAt saGL 2 (φ o) x)
    (i : Fin A.nd) {ρ : S2 → ℝ} (hρs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ)
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w)
    (z₀ : ℂ) :
    SobInvAt sobInv_Lℂ 2 (fun z => ρ (gwIsoCmpA_tau z) • testForm A φ i (gwIsoCmpA_tau z)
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
  have hφx : ∀ o, SobInvAt sobInv_Lℂ 2 (fun z => φ o (x z)) z₀ := fun o =>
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
  have hmain : SobInvAt sobInv_Lℂ 2 (fun z => ∑ k : Fin (Module.finrank ℝ E), ∑ d : Fin 2,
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

/-! ## 4. The neck terms -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}

/-- A periodic map of class `SobInvAt 2`, read through `log`, is of class `SobInvAt 2` at every
`u ≠ 0`. -/
lemma gwIsoCmpA_logE_sobInvAt {G : ℝ × ℝ → E} (hG : ∀ x, SobInvAt saGL 2 G x)
    (hper : ∀ s t, G (s, t + 1) = G (s, t)) {u₀ : ℂ} (hu₀ : u₀ ≠ 0) :
    SobInvAt sobInv_Lℂ 2 (fun u => G (logE u)) u₀ := by
  have h : SobInvAt saGL 2 ((fun u => G (logE u)) ∘ expPolar) (logE u₀) :=
    (hG (logE u₀)).congr (Eventually.of_forall fun p => (comp_logE_expPolar hper p).symm)
  have h2 := saG_sobInvAt_expPolar h
  rwa [expPolar_logE hu₀] at h2

/-- The polar values of the neck forms are of class `SobInvAt 2` when the readings are. -/
lemma gwIsoCmpA_neckVal_sobInvAt (s₀ : ℝ) {γ : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
    (hγ : ∀ k x, SobInvAt saGL 2 (γ k) x) (x : ℝ × ℝ) : SobInvAt saGL 2 (neckVal E s₀ γ) x := by
  have h : SobInvAt saGL 2 (fun p => ∑ k, neckWt s₀ p.1 • (γ k p • Module.finBasis ℝ E k)) x :=
    gwIsoQ_Out_sobInvAtSum _ fun k _ => (gwIsoCmpA_sobInvAt_vec (hγ k x) _).smul
      (Eventually.of_forall fun p => ((contDiff_neckWt s₀).comp contDiff_fst).contDiffAt)
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only [neckVal, Module.Basis.equivFun_symm_apply, smul_smul]

/-- A neck term at a point of the source of its chart, expanded. -/
lemma gwIsoCmpA_neckTerm_eq (J₀ : E →L[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    {φ : OpenPartialHomeomorph sphereNode.S ℂ} {y : sphereNode.S} (hy : y ∈ φ.source) (s₀ : ℝ)
    (G : ℝ × ℝ → E) (W : E2) :
    chiSN φ s₀ y • neckFormN J₀ φ (neckCoef J₀ G) y W =
      (gN s₀ (‖φ y‖ ^ 2) * (Complex.conjCLE (dChart φ y W) *
          Complex.conjCLE (-2 * Real.pi * φ y)⁻¹).re) • G (logE (φ y)) +
        (gN s₀ (‖φ y‖ ^ 2) * (Complex.conjCLE (dChart φ y W) *
          Complex.conjCLE (-2 * Real.pi * φ y)⁻¹).im) • J₀ (G (logE (φ y))) := by
  rw [neckFormN_apply_of_mem _ _ hy, neckCoef, ← cmulL_mul hJ, cmulL_apply]
  simp only [chiSN, hy, if_true, smul_add, smul_smul, Complex.conjCLE_apply]

/-- **A neck term is of class `SobInvAt 2`** at every `z ≠ 0`:
`z ↦ χ_j(τ z) · ξN_j(τ z)(dτ(z) w(z))`, for `w` smooth and neck readings `γ` periodic of class
`SobInvAt 2`. -/
theorem gwIsoCmpA_neck_sobInvAt (J : AlmostComplexStructure E E) (hS : gwIso2_IsStd A)
    (hC : gwIsoKD_Charts A) (γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (hγ : ∀ jk x, SobInvAt saGL 2 (γ jk) x) (hper : ∀ jk s t, γ jk (s, t + 1) = γ jk (s, t))
    (j : Fin A.nn) {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    SobInvAt sobInv_Lℂ 2 (fun z => chiSN (A.hol j) (A.s0 j) (gwIsoCmpA_tau z) •
      gwIsoFD_neckForm A (J.J 0) γ j (gwIsoCmpA_tau z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau z (w z))) z₀ := by
  have hτ := gwIsoCmpA_contMDiff_tau
  set τ := gwIsoCmpA_tau
  set φc := A.hol j
  set G : ℝ × ℝ → E := neckVal E (A.s0 j) fun k => γ (j, k)
  have hGper : ∀ s t, G (s, t + 1) = G (s, t) := neckVal_periodic _ fun k => hper (j, k)
  have hGs : ∀ x, SobInvAt saGL 2 G x := gwIsoCmpA_neckVal_sobInvAt _ fun k => hγ (j, k)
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
  have hHs : SobInvAt sobInv_Lℂ 2 ((fun u => G (logE u)) ∘ θ) z₀ :=
    (gwIsoCmpA_logE_sobInvAt hGs hGper (hθ0 z₀ hz₀)).comp (ψ := θ)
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
  have hmain : SobInvAt sobInv_Lℂ 2 (fun z => (g z * (m z).re) • G (logE (θ z)) +
      (g z * (m z).im) • J.J 0 (G (logE (θ z)))) z₀ :=
    (hHs.smul (hU.mono fun z hz =>
      (hg z hz).mul (Complex.reCLM.contDiff.contDiffAt.comp z (hm z hz)))).add
      ((gwIsoIR_sobInvAt_clm hHs (J.J 0)).smul (hU.mono fun z hz =>
        (hg z hz).mul (Complex.imCLM.contDiff.contDiffAt.comp z (hm z hz))))
  refine hmain.congr ?_
  filter_upwards [hU] with z hz
  exact (hval z hz).symm

end Neck

/-! ## 5. The reading of the glued form -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (F : FormGlueN A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

omit [FiniteDimensional ℝ E] in
lemma gwIsoCmpA_glueForm_apply (ξs : Fin A.nd → Form E sphereNode)
    (ξN : Fin A.nn → Form E sphereNode) (y : sphereNode.S) (W : E2) :
    glueForm F ξs ξN y W =
      ∑ i, F.ρ i y • ξs i y W + ∑ j, chiSN (A.hol j) (A.s0 j) y • ξN j y W := by
  simp only [glueForm, FunLike.coe_add, FunLike.coe_sum,
    FunLike.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]

omit [FiniteDimensional ℝ E] in
lemma gwIsoCmpA_projF_apply (J₀ : E →L[ℝ] E) (ξ : Form E sphereNode) (y : sphereNode.S)
    (W : E2) :
    projF J₀ ξ y W = (1 / 2 : ℝ) • (ξ y W + J₀ (ξ y (sphereNode.j.J y W))) := by
  simp only [projF, twist, Pi.smul_apply, Pi.add_apply, FunLike.coe_smul,
    FunLike.coe_add, ContinuousLinearMap.coe_comp, Function.comp_apply]

/-- **The glued form along `τ`** is of class `SobInvAt 2` at every `z ≠ 0`. -/
theorem gwIsoCmpA_G_sobInvAt (hS : gwIso2_IsStd A) (hC : gwIsoKD_Charts A)
    (v : (fibreBlocks A δ h0 hmono) 0) {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) {z₀ : ℂ}
    (hz₀ : z₀ ≠ 0) :
    SobInvAt sobInv_Lℂ 2 (fun z => glueForm F (testForm A (gwIsoCmpA_phi v))
      (gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v)) (gwIsoCmpA_tau z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) gwIsoCmpA_tau z (w z))) z₀ := by
  have hφ : ∀ o x, SobInvAt saGL 2 (gwIsoCmpA_phi v o) x := fun o x =>
    gwIsoCmpA_repH_sobInvAt _ x
  have hγ : ∀ jk x, SobInvAt saGL 2 (gwIsoCmpA_gam v jk) x := fun jk x =>
    gwIsoCmpA_repH_sobInvAt _ x
  have h := (gwIsoQ_Out_sobInvAtSum Finset.univ fun i _ =>
      gwIsoCmpA_disc_sobInvAt (gwIsoCmpA_phi v) hφ i (F.ρ i).contMDiff (F.hρ i) hw z₀).add
    (gwIsoQ_Out_sobInvAtSum Finset.univ fun j _ =>
      gwIsoCmpA_neck_sobInvAt J hS hC (gwIsoCmpA_gam v) hγ (gwIsoCmpA_gam_per v) j hw hz₀)
  refine h.congr (Eventually.of_forall fun z => ?_)
  exact (gwIsoCmpA_glueForm_apply F _ _ (gwIsoCmpA_tau z) _).symm

/-- **The reading of the glued form is locally `H²` off `±e₂`.** -/
theorem gwIsoCmpA_sobInvHloc_glue (hS : gwIso2_IsStd A) (hC : gwIsoKD_Charts A)
    (v : (fibreBlocks A δ h0 hmono) 0) {y : S2} (h2 : y ≠ pt 2) (hn : y ≠ -pt 2) :
    SobInvHloc 2 (gwIsoCmp_read (gwIsoCmpA_glue J F v)) y := by
  have hy : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hn
  have hz₀ : nodeU_chart y ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hn).1 h)
  rw [gwIsoCmpA_glue, gwIsoCmpA_read_reset]
  refine (sobInvHloc_iff_hol (-1) (by norm_num) hy _).2 ?_
  have h1 := gwIsoCmpA_G_sobInvAt J F hS hC v (w := fun z => -2 * Real.pi * z)
    (by fun_prop) hz₀
  have h2' := gwIsoCmpA_G_sobInvAt J F hS hC v (w := fun z => Complex.I * (-2 * Real.pi * z))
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

/-- **The reading of the glued form is continuous off `±e₂`.** -/
theorem gwIsoCmpA_continuousAt_glue (hS : gwIso2_IsStd A) (hC : gwIsoKD_Charts A)
    (v : (fibreBlocks A δ h0 hmono) 0) {y : S2} (hy : ¬ gwIsoCmp_nd y) :
    ContinuousAt (gwIsoCmp_read (gwIsoCmpA_glue J F v)) y :=
  (gwIsoCmpA_sobInvHloc_glue J F hS hC v (gwIsoCmp_not_nd.1 hy).1
    (gwIsoCmp_not_nd.1 hy).2).continuousAt

end Read

end GWMemoir
