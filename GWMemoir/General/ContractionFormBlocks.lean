import GWMemoir.General.ContractionFormDerivation
import GWMemoir.General.FilledCRSectionSmooth

/-!
# Families of forms given by coefficients in the blocks of the atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§4.4–4.5, pp. 110–121.

On a disc of the atlas the forms considered here have the values `Λ(v, z, w)(1, ∂_s w, ∂_t w)`, where `w` is the reading
of the sections, on the necks the values `neckFill`.

* `HolAtlas.isForm_of_readings`: a form with continuous readings in the blocks is a continuous form.
* `derDisc Λ`: the derived coefficients on a disc; `contDiffOn_derDisc`, `hasDerivAt_disc`.
* **`HolAtlas.isScCyl_disc_coef`**: `Λ(v, z, w)(1, ∂_s w, ∂_t w)` is sc-smooth in the parameters, without loss of
  differentiability in `w`.
* **`HolAtlas.isScCyl_neck_coef`**: the same on the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist Zs)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The derived coefficients on a disc -/

section Der

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map `(r, (a, a'), (b, b')) ↦ (r, a, b)`. -/
def disc₁ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ℝ × (V × V) × (V × V) →L[ℝ] ℝ × V × V :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    (((ContinuousLinearMap.fst ℝ V V).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))).prod
      ((ContinuousLinearMap.fst ℝ V V).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ ℝ _))))

/-- The linear map `(r, (a, a'), (b, b')) ↦ (0, a', b')`. -/
def disc₂ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ℝ × (V × V) × (V × V) →L[ℝ] ℝ × V × V :=
  (0 : ℝ × (V × V) × (V × V) →L[ℝ] ℝ).prod
    (((ContinuousLinearMap.snd ℝ V V).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))).prod
      ((ContinuousLinearMap.snd ℝ V V).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ ℝ _))))

/-- The point `(v, z, w)` of `(v, z, (w, ζ))`. -/
def discBase (t : W × ℂ × (V × V)) : W × ℂ × V := (t.1, t.2.1, t.2.2.1)

/-- **The derived coefficients on a disc**: the derivative of `Λ(v, z, w + τ ζ)(r, a + τ a', b + τ b')`. -/
def derDisc (Λ : W × ℂ × V → ℝ × V × V →L[ℝ] E) (t : W × ℂ × (V × V)) :
    ℝ × (V × V) × (V × V) →L[ℝ] E :=
  (fderiv ℝ Λ (discBase t) (0, 0, t.2.2.2)).comp (disc₁ V) + (Λ (discBase t)).comp (disc₂ V)

lemma contDiff_discBase : ContDiff ℝ ∞ (discBase : W × ℂ × (V × V) → W × ℂ × V) := by
  unfold discBase; fun_prop

lemma contDiffOn_derDisc {Λ : W × ℂ × V → ℝ × V × V →L[ℝ] E} {O : Set (W × ℂ × V)}
    (hO : IsOpen O) (h : ContDiffOn ℝ ∞ Λ O) :
    ContDiffOn ℝ ∞ (derDisc Λ) (discBase ⁻¹' O) := fun t ht => by
  have h0 : ContDiffAt ℝ ∞ Λ (discBase t) := h.contDiffAt (hO.mem_nhds ht)
  have h1 : ContDiffAt ℝ ∞ (fun t : W × ℂ × (V × V) => fderiv ℝ Λ (discBase t)) t :=
    ContDiffAt.comp (g := fderiv ℝ Λ) t (h0.fderiv_right (m := ∞) (by simp))
      contDiff_discBase.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun t : W × ℂ × (V × V) => ((0 : W), (0 : ℂ), t.2.2.2)) t := by
    fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun t : W × ℂ × (V × V) => Λ (discBase t)) t :=
    ContDiffAt.comp (g := Λ) t h0 contDiff_discBase.contDiffAt
  exact (((h1.clm_apply h2).clm_comp contDiffAt_const).add
    (h3.clm_comp contDiffAt_const)).contDiffWithinAt

theorem hasDerivAt_disc {Λ : W × ℂ × V → ℝ × V × V →L[ℝ] E} {v : W} {z : ℂ} {w ζ a a' b b' : V}
    {r τ : ℝ} (h : DifferentiableAt ℝ Λ (v, z, w + τ • ζ)) :
    HasDerivAt (fun t : ℝ => Λ (v, z, w + t • ζ) (r, a + t • a', b + t • b'))
      (derDisc Λ (v, z, (w + τ • ζ, ζ)) (r, (a + τ • a', a'), (b + τ • b', b'))) τ := by
  have h1 : ∀ a b : V, HasDerivAt (fun t : ℝ => a + t • b) b τ := fun a b => by
    simpa using ((hasDerivAt_id τ).smul_const b).const_add a
  have h0 : HasDerivAt (fun t : ℝ => ((v, z, w + t • ζ) : W × ℂ × V)) (0, 0, ζ) τ :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (h1 _ _))
  have h2 : HasDerivAt (fun t : ℝ => Λ (v, z, w + t • ζ))
      (fderiv ℝ Λ (v, z, w + τ • ζ) (0, 0, ζ)) τ :=
    HasFDerivAt.comp_hasDerivAt (l := Λ) (f := fun t : ℝ => ((v, z, w + t • ζ) : W × ℂ × V)) τ
      h.hasFDerivAt h0
  have h3 : HasDerivAt (fun t : ℝ => ((r, a + t • a', b + t • b') : ℝ × V × V)) (0, a', b') τ :=
    (hasDerivAt_const _ _).prodMk ((h1 _ _).prodMk (h1 _ _))
  exact h2.clm_apply h3

end Der

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable {A : HolAtlas (E := E) X u}

/-! ## 2. Continuous forms -/

/-- **A form with continuous readings in the blocks is continuous.** -/
theorem isForm_of_readings {JJ : ComplexAlong (E := E) u} {ξ : Form E X}
    (anti : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) (node : ∀ y ∈ nodalPts X, ξ y = 0)
    (disc : ∀ i, ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
      ContinuousAt (paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ) p)
    (neck : ∀ x, ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt (A.formVal ξ x) p) : IsForm JJ ξ where
  anti := anti
  node := node
  cont z hn := by
    rcases A.cover z with ⟨i, hz, hz1⟩ | ⟨x, hz, hz1⟩
    · refine ⟨A.disc i, A.disc_hol i, hz, A.discQ i, A.discQ_mem i, A.disc_image i z hz, ?_⟩
      let P : ℂ → ℝ × ℝ := fun w => (w.re / 4, w.im / 4 + 1 / 2)
      have hP : ∀ w, stripDisc (P w) = w := fun w => by
        apply Complex.ext <;> simp [P, stripDisc] <;> ring
      have hPc : Continuous P := by fun_prop
      have hp : (P (A.disc i z)).1 ^ 2 + ((P (A.disc i z)).2 - 1 / 2) ^ 2 < 1 / 8 := by
        have h1 := norm_stripDisc_sq (P (A.disc i z))
        rw [hP] at h1
        nlinarith [norm_nonneg (A.disc i z)]
      have h1 : ContinuousAt (fun y => (1 / 4 : ℝ) •
          paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ (P (A.disc i y))) z :=
        (ContinuousAt.comp (g := paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ)
          (f := fun y => P (A.disc i y)) (disc i _ hp)
          (hPc.continuousAt.comp ((A.disc i).continuousAt hz))).const_smul _
      refine h1.congr ?_
      filter_upwards [(A.disc i).open_source.mem_nhds hz] with y hy
      have e : (4 : ℂ) = (4 : ℝ) • (1 : ℂ) := by norm_num
      rw [paramRead, hP, (A.disc i).left_inv hy, dStrip, e, map_smul, map_smul, map_smul,
        smul_smul, formRead]
      norm_num
    · have hzx : z ≠ x.1 := fun e => hn (e ▸ x.2)
      have hdeep : z ∈ A.deep x 1 := ⟨hz, by simpa using hz1⟩
      have hdeep0 : z ∈ A.deep x 0 := ⟨hz, hz1.trans (by
        rw [mul_zero, Real.exp_zero]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))⟩
      obtain ⟨hw, h0, hpt⟩ := polar_of_mem_deep hdeep0 hzx
      have hs : 0 < (logE (A.neck x z)).1 := by
        have : (1 : ℝ) ≤ (logE (A.neck x z)).1 :=
          (neckPt_mem_deep (A := A) (x := x) h0).1 (by rw [hpt]; exact hdeep)
        linarith
      refine ⟨A.neck x, A.neck_hol x, hz, A.neckQ x, A.neckQ_mem x, A.neck_image x z hz, ?_⟩
      have h1 := (continuousAt_cmat_neck (JJ := JJ) hz hzx).clm_apply
        (ContinuousAt.comp (g := fun w => A.formVal ξ x (logE w))
          (continuousAt_comp_logE (A.formVal_periodic ξ x) (neck_ne_zero hz hzx)
            fun t => neck x ((logE (A.neck x z)).1, t) hs) ((A.neck x).continuousAt hz))
      refine h1.congr ?_
      have hop : ∀ᶠ y in 𝓝 z, y ∈ A.openDisc x := (isOpen_openDisc x).mem_nhds (by
        rw [← hpt]; exact neckPt_mem_openDisc hs)
      filter_upwards [hop, eventually_off hn] with y hy hyn
      have hyx : y ≠ x.1 := fun e => hyn (e ▸ x.2)
      rw [formRead_neck hy.1 hyx (anti y hyn), nval_eq (openDisc_subset x hy) hyx]
      rfl

/-! ## 3. The discs -/

/-- The closed disc of the strip coordinates which contains the support of the cut-off `discCut`. -/
def stripK : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8}

lemma isCompact_stripK : IsCompact stripK := isCompact_KP.of_isClosed_subset
  (isClosed_le (by fun_prop) continuous_const) fun p hp => by
    simp only [KP, stripK, mem_ofPred_eq] at hp ⊢; linarith

lemma lt_of_discCut_ne {p : ℝ × ℝ} (hp : discCut p ≠ 0) : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := by
  by_contra h
  exact hp (Real.smoothTransition.zero_of_nonpos (by linarith))

lemma chiP_eq_one_of {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8) : chiP p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

section Smooth

variable {δ : ℕ → ℝ} (h : IsCentre A δ) {Y : ScBanach} {U : Set (Y 0)}

/-- **Values `Λ(v, z, w)(1, ∂_s w, ∂_t w)` on a disc are sc-smooth** in the parameters, from class `3` to class `2`. -/
theorem isScCyl_disc_coef (hUo : IsOpen U) (hU : IsScDomain Y U) {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Λ : W × ℂ × V → ℝ × V × V →L[ℝ] E} {O : Set (W × ℂ × V)} (hO : IsOpen O)
    (hΛ : ContDiffOn ℝ ∞ Λ O) {v : Y 0 → W} (hv : IsScSmooth (F := ScBanach.const W) U v)
    {w : Y 0 → ℝ × ℝ → V} (hF : IsScCyl δ h.pos.le h.mono 3 U w)
    (hC1 : ∀ y ∈ U, ContDiff ℝ 1 (w y))
    (hcont : ∀ y₀ ∈ U, ∀ p ∈ stripK, ContinuousAt (fun x : Y 0 × (ℝ × ℝ) =>
      ((v x.1, stripDisc x.2, w x.1 x.2) : W × ℂ × V)) (y₀, p))
    (hmem : ∀ y ∈ U, ∀ p ∈ stripK, ((v y, stripDisc p, w y p) : W × ℂ × V) ∈ O) (i : A.ι) :
    IsScCyl δ h.pos.le h.mono 2 U fun y p => discCut p • Λ (v y, stripDisc p, w y p)
      (1, fderiv ℝ (w y) p (1, 0), fderiv ℝ (w y) p (0, 1)) := by
  have hsup : ∀ p, discCut p ≠ 0 → p ∈ stripK := fun p hp => (lt_of_discCut_ne hp).le
  have hoff : ∀ p ∉ KP, chiP p = 0 := fun p hp => Real.smoothTransition.zero_of_nonpos (by
    simp only [KP, mem_ofPred_eq, not_le] at hp; linarith)
  have hs := hF.fderiv_s hU (fun y hy => (hC1 y hy).continuous.continuousOn)
    fun y hy => Eventually.of_forall ((hC1 y hy).differentiable (by simp))
  have ht := hF.fderiv_t hU (fun y hy => (hC1 y hy).continuous.continuousOn)
    fun y hy => Eventually.of_forall ((hC1 y hy).differentiable (by simp))
  have hG : IsScCyl δ h.pos.le h.mono 2 U fun y p => (chiP p,
      fderiv ℝ (w y) p (1, 0), fderiv ℝ (w y) p (0, 1)) :=
    (isScCyl_smooth h hU i contDiff_chiP hoff 2 le_rfl).prodMk hU (hs.prodMk hU ht)
  have hz : IsScCyl δ h.pos.le h.mono 3 U fun _ : Y 0 => fun p => chiP p • stripDisc p :=
    isScCyl_smooth h hU i (contDiff_chiP.smul contDiff_stripDisc)
      (fun p hp => by
        change chiP p • stripDisc p = 0
        rw [hoff p hp, zero_smul]) 3 (by norm_num)
  have hdc : IsScCyl δ h.pos.le h.mono 3 U fun _ : Y 0 => discCut :=
    isScCyl_smooth h hU i contDiff_discCut (fun p hp => by
      by_contra hne
      have := lt_of_discCut_ne hne
      exact hp (by simp only [KP, mem_ofPred_eq]; linarith)) 3 (by norm_num)
  have h0 : IsScCyl δ h.pos.le h.mono 3 U fun _ : Y 0 => fun _ : ℝ × ℝ => (0 : W) := by
    have := (hdc.clm (0 : ℝ →L[ℝ] W)); simpa using this
  have hR : IsScCyl δ h.pos.le h.mono 3 U fun y p =>
      (((0 : W), chiP p • stripDisc p, w y p), discCut p) :=
    (h0.prodMk hU (hz.prodMk hU hF)).prodMk hU hdc
  refine IsScCyl.of_locally hU fun y₀ hy₀ => ?_
  set γ : ℝ × ℝ → W × ℂ × V := fun p => (v y₀, stripDisc p, w y₀ p)
  have hγ : ContinuousOn γ stripK := fun p hp =>
    ((hcont y₀ hy₀ p hp).comp (f := fun p => (y₀, p))
      (Continuous.prodMk_right y₀).continuousAt).continuousWithinAt
  have hKγ : γ '' stripK ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩; exact hmem y₀ hy₀ p hp
  obtain ⟨Λ', hΛ', N, hN, hKN, -, hEq⟩ := exists_smooth_eqOn_nhds_vec hO
    (isCompact_stripK.image_of_continuousOn hγ) hKγ hΛ
  have hnear : ∀ᶠ y in 𝓝 y₀, ∀ p ∈ stripK, ((v y, stripDisc p, w y p) : W × ℂ × V) ∈ N :=
    isCompact_stripK.eventually_forall_of_forall_eventually fun p hp =>
      (hcont y₀ hy₀ p hp).preimage_mem_nhds (hN.mem_nhds (hKN ⟨p, hp, rfl⟩))
  obtain ⟨O', hOs, hOo, hyO⟩ := eventually_nhds_iff.1 hnear
  refine ⟨O', hOo, hyO, ?_⟩
  have hUO : IsScDomain Y (U ∩ O') := hU.inter_isOpen hOo
  have hmo : ∀ {F : ScBanach} {r : Y 0 → F 0}, IsScSmooth U r → IsScSmooth (U ∩ O') r := fun hr =>
    IsScSmooth.of_subset hUO inter_subset_left hr
  let Φ : (W × ℂ × V) × ℝ → (ℝ × V × V →L[ℝ] E) := fun t => t.2 • Λ' t.1
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_snd.smul (hΛ'.comp contDiff_fst)
  have hc : ∀ ℓ : (W × ℂ × V) × ℝ →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) (U ∩ O')
      fun y => ℓ ((v y, 0, 0), 0) := fun ℓ => by
    let f : W →L[ℝ] ℝ := ℓ.comp ((ContinuousLinearMap.inl ℝ (W × ℂ × V) ℝ).comp
      (ContinuousLinearMap.inl ℝ W (ℂ × V)))
    exact IsScSmooth.comp hUO (isScDomain_univ _)
      ((ScOperator.ofConst f).isScSmooth (isScDomain_univ _)) (hmo hv) (mapsTo_univ _ _)
  refine (IsScCyl.subst hUO hΦ hc (hR.mono hUO inter_subset_left hmo)
    (hG.mono hUO inter_subset_left hmo)).congr fun y hy => funext fun p => ?_
  by_cases hp : discCut p = 0
  · simp only [Φ, hp, Prod.snd_add, zero_add, zero_smul, zero_apply]
  · have e1 := chiP_eq_one_of (lt_of_discCut_ne hp).le
    have hmem := hOs y hy.2 p (hsup p hp)
    simp only [Φ, Prod.mk_add_mk, add_zero, zero_add, e1, one_smul, smul_apply]
    rw [hEq hmem]

/-! ## 4. The necks -/

lemma cbdd_transition : saQJVA_CBdd Real.smoothTransition where
  smooth := Real.smoothTransition.contDiff
  bdd i := by
    have h1 : MidCut fun s => deriv Real.smoothTransition s := by
      refine ⟨((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 Real.smoothTransition.contDiff).2,
        fun s hs => ?_⟩
      rcases le_abs.1 hs with hs | hs
      · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < s by linarith)] with r hr using
            Real.smoothTransition.one_of_one_le (le_of_lt hr)
        rw [this.deriv_eq, deriv_const]
      · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (show s < 0 by linarith)] with r hr using
            Real.smoothTransition.zero_of_nonpos (le_of_lt hr)
        rw [this.deriv_eq, deriv_const]
    cases i with
    | zero =>
      refine ⟨1, fun s => ?_⟩
      rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact Real.smoothTransition.le_one s
    | succ i =>
      obtain ⟨C, hC⟩ := h1.cbdd.bdd i
      exact ⟨C, fun s => by rw [iteratedDeriv_succ']; exact hC s⟩

variable (A) in
/-- The pair of the readings `(ψ ∘ u, Tψ η)`, `(ψ ∘ u, Tψ ζ)` on a neck. -/
def neckTwo (η ζ : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : (E × E) × (E × E) :=
  (A.neckPair η x p, A.neckPair ζ x p)

/-- **Values `neckFill` of a linear image of the readings of two sections are sc-smooth** in the parameters, from
class `3` to class `2`. -/
theorem isScCyl_neck_coef (hU : IsScDomain Y U) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : (E × E) × (E × E) →L[ℝ] V) {a : Y 0 → X.nodes → ℂ}
    (ha : ∀ n, IsScSmooth (F := ScBanach.const ℂ) U fun y => a y n) (ha' : ∀ y ∈ U, ∀ n, ‖a y n‖ < 1 / 2)
    {k ζ : Y 0 → h.sections 0} (hk : IsScSmooth U k) (hζ : IsScSmooth U ζ) (x : nodalPts X)
    {K : Set V} (hK : Convex ℝ K)
    (Kx : ∀ y ∈ U, ∀ p : ℝ × ℝ, 0 < p.1 → R (A.neckTwo (h.sec (k y)) (h.sec (ζ y)) x p) ∈ K)
    (Ky : ∀ y ∈ U, ∀ p : ℝ × ℝ, 0 < p.1 →
      R (A.neckTwo (h.sec (k y)) (h.sec (ζ y)) (partner x) p) ∈ K)
    {Φ₁ Φ₂ Ψ₁ Ψ₂ : V → V →L[ℝ] E} (hΦ₁ : EqOn Φ₁ Ψ₁ K) (hΦ₂ : EqOn Φ₂ Ψ₂ K)
    (hΨ₁ : ContDiff ℝ ∞ Ψ₁) (hΨ₂ : ContDiff ℝ ∞ Ψ₂) (P₁ P₂ : V →L[ℝ] E) :
    IsScCyl δ h.pos.le h.mono 2 U fun y p => Real.smoothTransition p.1 •
      neckFill β Φ₁ Φ₂ P₁ P₂ (a y (nodeOf x))
        (fun p => R (A.neckTwo (h.sec (k y)) (h.sec (ζ y)) x p))
        (fun p => R (A.neckTwo (h.sec (k y)) (h.sec (ζ y)) (partner x) p)) p := by
  have hu := h.smooth
  have h0 := h.nonneg 0
  have h1 := h.lt 0
  have hcl : ∀ q, SecClass 3 (δ 0) u (h.sec q) := fun q => h.secClass_sec _
  have hC := fun q x => contDiff_neckPairRem (A := A) hu h0 h1 (hcl q) h.sep x
  let w : nodalPts X → Y 0 → ℝ × ℝ → V := fun x y p =>
    R (A.neckPairRem (h.sec (k y)) x p, A.neckPairRem (h.sec (ζ y)) x p)
  have hw : ∀ x, IsScCyl δ h.pos.le h.mono 3 U (w x) := fun x =>
    ((isScCyl_neckPairRem h hU hk x).prodMk hU (isScCyl_neckPairRem h hU hζ x)).clm R
  have hwC : ∀ x y, ContDiff ℝ 1 (w x y) := fun x y =>
    R.contDiff.comp ((hC _ x).prodMk (hC _ x))
  have hper : ∀ x y s t, w x y (s, t + 1) = w x y (s, t) := fun x y s t => by
    simp only [w, neckPairRem_periodic]
  let c : Y 0 → V := fun y => R (A.neckPairConst (h.sec (k y)) x, A.neckPairConst (h.sec (ζ y)) x)
  refine isScCyl_neckFill hU hβ (ha (nodeOf x)) (fun y hy => ha' y hy _) (c := c) (fun ℓ => ?_)
    (hw x) (hw (partner x)) (fun y _ => hper x y) (fun y _ => hper _ y)
    (fun y _ => (hwC x y).continuous) (fun y _ => (hwC _ y).continuous)
    (fun y _ p _ => (hwC x y).differentiable (by simp) p)
    (fun y _ p _ => (hwC _ y).differentiable (by simp) p) (fun y _ p hp => ?_) (fun y _ p hp => ?_)
    hK Kx Ky hΦ₁ hΦ₂ hΨ₁ hΨ₂ P₁ P₂ cbdd_transition
    (fun s hs => Real.smoothTransition.zero_of_nonpos hs)
  · have e1 := isScSmooth_neckPairConst h hU hk x ((ℓ.comp R).comp (ContinuousLinearMap.inl ℝ _ _))
    have e2 := isScSmooth_neckPairConst h hU hζ x ((ℓ.comp R).comp (ContinuousLinearMap.inr ℝ _ _))
    refine IsScSmooth.congr hU (fun y _ => ?_) fun n => IsSck.add hU (e1 n) (e2 n)
    change ℓ (R _) + ℓ (R _) = ℓ (R _)
    rw [← map_add, ← map_add]
    exact congrArg (fun z => ℓ (R z)) (by simp)
  · rw [neckTwo, neckPair_eq x hp.le, neckPair_eq x hp.le, ← map_add]; rfl
  · rw [neckTwo, neckPair_eq _ hp.le, neckPair_eq _ hp.le, neckPairConst_partner h.matching (h.isMatching_sec _),
      neckPairConst_partner h.matching (h.isMatching_sec _), ← map_add]; rfl

end Smooth

end HolAtlas

end GWMemoir.General
