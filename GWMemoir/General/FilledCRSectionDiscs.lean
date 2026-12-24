import GWMemoir.General.FilledCRSectionInputs
import GWMemoir.General.DeformationFamily

/-!
# The Cauchy–Riemann section on the discs of an atlas is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.20 and 4.21 on the
core of `S`.  `j(v)`, `v ∈ V`, is a smooth finite-dimensional family of almost complex structures on
`S` for which `δ(v) = ½(id - j ∘ j(v))` is invertible.  In a holomorphic coordinate of a disc and a
chart of `Q` the section `Γ⁻¹ ∘ ∂̄_{J,j(v)}(exp_u η) ∘ δ(v)⁻¹` is a smooth function of
`(v, z, η(z))` with values in the affine functions of the first derivatives of `η` at `z`.

* `discCoef`: this function; `contDiffOn_discCoef`: it is smooth;
* `HolAtlas.crSection_disc`: the section on the disc `i`;
* `exists_smooth_eqOn_nhds_vec`: smooth extensions from a neighbourhood of a compact set;
* `IsScCyl.of_locally`: sc-smoothness of a family is a local property;
* **`isScCyl_crSection_disc`**: the section on a disc is sc-smooth in `(v, η)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs δ_nonneg val_toBaseOff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Tools -/

/-- **A smooth function agrees near a compact set with a smooth function on the whole space.** -/
theorem exists_smooth_eqOn_nhds_vec {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {D K : Set V} (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D) {Φ : V → F} (hΦ : ContDiffOn ℝ ∞ Φ D) :
    ∃ Φ' : V → F, ContDiff ℝ ∞ Φ' ∧ ∃ N : Set V, IsOpen N ∧ K ⊆ N ∧ N ⊆ D ∧ EqOn Φ' Φ N := by
  obtain ⟨θ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, V) (n := (⊤ : ℕ∞))
    hD.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKD)
  have hθ : ContDiff ℝ ∞ θ := contMDiff_iff_contDiff.1 θ.contMDiff
  obtain ⟨N, hN, hKN, hN1⟩ := mem_nhdsSet_iff_exists.1 h1
  refine ⟨fun w => θ w • Φ w, contDiff_iff_contDiffAt.2 fun w => ?_, N ∩ D, hN.inter hD,
    subset_inter hKN hKD, inter_subset_right, fun w hw => ?_⟩
  · by_cases hw : w ∈ D
    · exact hθ.contDiffAt.smul (hΦ.contDiffAt (hD.mem_nhds hw))
    · have h2 : ContDiffAt ℝ ∞ (fun _ : V => (0 : F)) w := contDiffAt_const
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h0 w hw] with z hz
      rw [hz, zero_smul]
  · change θ w • Φ w = Φ w
    rw [show θ w = 1 from hN1 hw.1, one_smul]

/-- **Sc-smoothness of a family of functions is a local property.** -/
theorem IsScCyl.of_locally {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℕ → ℝ}
    {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {k : ℕ} {U : Set (X 0)}
    (hU : IsScDomain X U) {F : X 0 → ℝ × ℝ → V}
    (h : ∀ x ∈ U, ∃ O : Set (X 0), IsOpen O ∧ x ∈ O ∧ IsScCyl δ h0 hmono k (U ∩ O) F) :
    IsScCyl δ h0 hmono k U F := fun ℓ => by
  classical
  let r : X 0 → (Zs δ h0 hmono k) 0 := fun x =>
    if hx : ∃ v, HasVal δ h0 hmono v (fun p => ℓ (F x p)) then hx.choose else 0
  have hr : ∀ x, (∃ v, HasVal δ h0 hmono v (fun p => ℓ (F x p))) →
      HasVal δ h0 hmono (r x) fun p => ℓ (F x p) := fun x hx => by
    have e : r x = hx.choose := dif_pos hx
    rw [e]; exact hx.choose_spec
  refine ⟨r, IsScSmooth.of_locally hU fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨O, hO, hxO, hF⟩ := h x hx
    obtain ⟨s, hs, hv⟩ := hF ℓ
    refine ⟨O, hO, hxO, IsScSmooth.congr (hU.inter_isOpen hO) (fun y hy => ?_) hs⟩
    first
      | exact (hr y ⟨_, hv y hy⟩).unique (hv y hy)
      | exact (hv y hy).unique (hr y ⟨_, hv y hy⟩)
  · obtain ⟨O, hO, hxO, hF⟩ := h x hx
    obtain ⟨s, -, hv⟩ := hF ℓ
    exact hr x ⟨_, hv x ⟨hx, hxO⟩⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 2. The coefficients -/

section Coef

/-- `(e₀, e_s, e_t) ↦ (0, (Re c/4) e_s + (Im c/4) e_t)`. -/
def dirPart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℂ) :
    ℝ × E × E →L[ℝ] E × E :=
  (c.re / 4) • (ContinuousLinearMap.inr ℝ E E).comp
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) +
    (c.im / 4) • (ContinuousLinearMap.inr ℝ E E).comp
      ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))

lemma dirPart_apply (c : ℂ) (r : ℝ × E × E) :
    dirPart E c r = (0, (c.re / 4) • r.2.1 + (c.im / 4) • r.2.2) := by
  simp [dirPart]

lemma contDiff_dirPart : ContDiff ℝ ∞ (dirPart E) :=
  ((Complex.reCLM.contDiff.div_const 4).smul contDiff_const).add
    ((Complex.imCLM.contDiff.div_const 4).smul contDiff_const)

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (u)
  (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (j : W → AlmostComplexStructure E2 X.S)

/-- The reading of `u`. -/
def mapAt (z : ℂ) : E := ψ (u (κ.symm z))

/-- **The coefficients of the Cauchy–Riemann section on a disc**, at `(v, z, w)`: a linear map of
`(1, ∂_s η, ∂_t η)`. -/
def discCoef (t : W × ℂ × E) : ℝ × E × E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ (E × E)).smulRight
      (crFst J L ψ (mapAt u κ ψ t.2.1, t.2.2)
          (fderiv ℝ (mapAt u κ ψ) t.2.1 (strRead κ (j t.1) (κ.symm t.2.1) 4), 0) +
        crSnd J L ψ (mapAt u κ ψ t.2.1, t.2.2)
          (fderiv ℝ (mapAt u κ ψ) t.2.1 (strRead κ (j t.1) (κ.symm t.2.1) (Complex.I * 4)), 0)) +
    ((crFst J L ψ (mapAt u κ ψ t.2.1, t.2.2)).comp
        (dirPart E (strRead κ (j t.1) (κ.symm t.2.1) 4)) +
      (crSnd J L ψ (mapAt u κ ψ t.2.1, t.2.2)).comp
        (dirPart E (strRead κ (j t.1) (κ.symm t.2.1) (Complex.I * 4))))

/-- The domain of the coefficients. -/
def discDom (V : Set W) : Set (W × ℂ × E) :=
  {t | t.1 ∈ V ∧ t.2.1 ∈ κ.target ∧ (mapAt u κ ψ t.2.1, t.2.2) ∈ crDom J L ψ}

variable {J L u κ ψ j} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hκ : P1soHolChart X κ)
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hκu : ∀ y ∈ κ.source, u y ∈ ψ.source)

include hu hκ hψ hκu

lemma contDiffAt_mapAt {z : ℂ} (hz : z ∈ κ.target) : ContDiffAt ℝ ∞ (mapAt u κ ψ) z := by
  have hy := κ.map_target hz
  have h := contDiffAt_mapRead hκ hψ hy hu (hκu _ hy)
  rwa [κ.right_inv hz] at h

lemma isOpen_discDom {V : Set W} (hV : IsOpen V) : IsOpen (discDom u J L κ ψ V) := by
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  have h1 : ContinuousAt (fun t : W × ℂ × E => (mapAt u κ ψ t.2.1, t.2.2)) t :=
    (ContinuousAt.comp (f := fun t : W × ℂ × E => t.2.1)
      (contDiffAt_mapAt hu hκ hψ hκu ht.2.1).continuousAt (by fun_prop)).prodMk (by fun_prop)
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hV.mem_nhds ht.1),
    (show ContinuousAt (fun t : W × ℂ × E => t.2.1) t by fun_prop).preimage_mem_nhds
      (κ.open_target.mem_nhds ht.2.1),
    h1.preimage_mem_nhds ((isOpen_crDom hψ).mem_nhds ht.2.2)] with s h1 h2 h3 using ⟨h1, h2, h3⟩

/-- **The coefficients are smooth.** -/
theorem contDiffOn_discCoef {V : Set W} (hj : ∀ v ∈ V, SmoothJ j v)
    (hunit : ∀ v ∈ V, ∀ z, IsUnit (deltaMap X (j v) z)) :
    ContDiffOn ℝ ∞ (discCoef u J L κ ψ j) (discDom u J L κ ψ V) := by
  intro t ht
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 := contDiffAt_mapAt hu hκ hψ hκu ht.2.1
  have hz : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => t.2.1) t := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => t.2.2) t := by fun_prop
  have hv : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => (t.1, t.2.1)) t := by fun_prop
  have hU : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => (mapAt u κ ψ t.2.1, t.2.2)) t :=
    (ContDiffAt.comp (g := mapAt u κ ψ) t h0 hz).prodMk hw
  have hDU : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => fderiv ℝ (mapAt u κ ψ) t.2.1) t :=
    ContDiffAt.comp (g := fderiv ℝ (mapAt u κ ψ)) t (h0.fderiv_right (m := ∞) (by simp)) hz
  have hF : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => crFst J L ψ (mapAt u κ ψ t.2.1, t.2.2)) t :=
    ContDiffAt.comp (g := crFst J L ψ) t (contDiffAt_crFst hψ ht.2.2) hU
  have hS : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => crSnd J L ψ (mapAt u κ ψ t.2.1, t.2.2)) t :=
    ContDiffAt.comp (g := crSnd J L ψ) t (contDiffAt_crSnd hψ ht.2.2) hU
  have hP : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => strRead κ (j t.1) (κ.symm t.2.1)) t := by
    have h1 := contDiffAt_strRead (hj _ ht.1) hκ (κ.map_target ht.2.1) (hunit _ ht.1 _)
    rw [κ.right_inv ht.2.1] at h1
    exact ContDiffAt.comp (g := fun p : W × ℂ => strRead κ (j p.1) (κ.symm p.2))
      (f := fun t : W × ℂ × E => (t.1, t.2.1)) t h1 hv
  have hPc : ∀ c : ℂ, ContDiffAt ℝ ∞ (fun t : W × ℂ × E =>
      strRead κ (j t.1) (κ.symm t.2.1) c) t := fun c => hP.clm_apply contDiffAt_const
  have hpair : ∀ c : ℂ, ContDiffAt ℝ ∞ (fun t : W × ℂ × E =>
      ((fderiv ℝ (mapAt u κ ψ) t.2.1 (strRead κ (j t.1) (κ.symm t.2.1) c), 0) : E × E)) t :=
    fun c => (hDU.clm_apply (hPc c)).prodMk contDiffAt_const
  have hdir : ∀ c : ℂ, ContDiffAt ℝ ∞ (fun t : W × ℂ × E =>
      dirPart E (strRead κ (j t.1) (κ.symm t.2.1) c)) t := fun c =>
    (contDiff_dirPart (E := E)).contDiffAt.comp t (hPc c)
  have hc : ContDiffAt ℝ ∞ (fun _ : W × ℂ × E => ContinuousLinearMap.fst ℝ ℝ (E × E)) t :=
    contDiffAt_const
  exact (hc.smulRight ((hF.clm_apply (hpair 4)).add (hS.clm_apply (hpair _)))).add
    ((hF.clm_comp (hdir 4)).add (hS.clm_comp (hdir _)))

end Coef

/-! ## 3. The section on a disc -/

lemma hasFDerivAt_stripDisc (p : ℝ × ℝ) : HasFDerivAt stripDisc
    ((4 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => ((p.2 - 1 / 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_snd.sub_const _)
  have h3 := (h1.add (h2.mul_const Complex.I)).const_mul (4 : ℂ)
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [mul_add]
  ring

lemma contDiff_stripDisc : ContDiff ℝ ∞ stripDisc := by
  unfold stripDisc
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).mul contDiff_const))

private lemma chiP_eq_one {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8) : chiP p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma chiP_eq_zero {p : ℝ × ℝ} (hp : 3 / 16 ≤ p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) : chiP p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma lt_of_discCut {p : ℝ × ℝ} (hp : discCut p ≠ 0) :
    p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := by
  by_contra h
  exact hp (Real.smoothTransition.zero_of_nonpos (by linarith))

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {η : Section E X}

section Value

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi)
  (hη : SecClass 3 d u η)

include hu hd hd' hη

private lemma contDiffAt_discRead (i : A.ι) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4) :
    ContDiffAt ℝ 1 (fun z => secRead u (A.discQ i) η ((A.disc i).symm z)) (stripDisc p) := by
  have ht := A.mem_disc_target' (i := i) hp
  have hy := (A.disc i).map_target ht
  have h := contDiffAt_secRead (A.disc_hol i) (A.discQ_mem i) hy hu hd hd' hη
    (discPt_off hp) (A.disc_image i _ hy)
  rwa [(A.disc i).right_inv ht] at h

/-- The reading of `η` with the cut-off is `C¹`. -/
lemma contDiff_discSec (i : A.ι) : ContDiff ℝ 1 (A.discSec η i) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) (1 / 4) with hp | hp
  · have h1 : ContDiffAt ℝ 1 chiP p := (contDiff_chiP.of_le (by exact_mod_cast le_top)).contDiffAt
    have h2 : ContDiffAt ℝ 1 stripDisc p :=
      (contDiff_stripDisc.of_le (by exact_mod_cast le_top)).contDiffAt
    exact h1.smul ((contDiffAt_discRead hu hd hd' hη i hp.le).comp p h2)
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) p := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt hc (show (3 / 16 : ℝ) < _ by linarith)]
      with q hq
    rw [discSec, chiP_eq_zero hq.le, zero_smul]

/-- The derivatives of the reading, in the strip coordinates. -/
lemma fderiv_discSec (i : A.ι) {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8) (c : ℂ) :
    fderiv ℝ (fun z => secRead u (A.discQ i) η ((A.disc i).symm z)) (stripDisc p) c =
      (c.re / 4) • fderiv ℝ (A.discSec η i) p (1, 0) +
        (c.im / 4) • fderiv ℝ (A.discSec η i) p (0, 1) := by
  set F := fun z => secRead u (A.discQ i) η ((A.disc i).symm z)
  have hd1 : HasFDerivAt F (fderiv ℝ F (stripDisc p)) (stripDisc p) :=
    ((contDiffAt_discRead hu hd hd' hη i (by linarith)).differentiableAt (by simp)).hasFDerivAt
  have h1 := hd1.comp p (hasFDerivAt_stripDisc p)
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) p := by fun_prop
  have hev : A.discSec η i =ᶠ[𝓝 p] F ∘ stripDisc := by
    filter_upwards [hc.eventually_lt continuousAt_const hp] with q hq
    rw [discSec, chiP_eq_one hq.le, one_smul]; rfl
  have hsm : ∀ (T : ℂ →L[ℝ] E) (r : ℝ) (w : ℂ), r • T w = T (r • w) := fun T r w =>
    (map_smul T r w).symm
  rw [hev.fderiv_eq, h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hsm, hsm, ← map_add]
  refine congrArg _ ?_
  apply Complex.ext <;> simp <;> ring

/-- **The Cauchy–Riemann section on the disc `i`.** -/
theorem crSection_disc {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (j : W → AlmostComplexStructure E2 X.S) (v : W) (i : A.ι)
    (hO : ∀ z, vecAt u η z ∈ L.O) {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8) :
    paramRead u (A.disc i) (A.discQ i) stripDisc dStrip (crSection u J L (j v) η) p =
      discCoef u J L (A.disc i) (A.discQ i) j (v, stripDisc p, A.discSec η i p)
        (1, fderiv ℝ (A.discSec η i) p (1, 0), fderiv ℝ (A.discSec η i) p (0, 1)) := by
  have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by linarith
  have ht := A.mem_disc_target' (i := i) hp'
  have hy := (A.disc i).map_target ht
  have hκy := (A.disc i).right_inv ht
  have hd1 : DifferentiableAt ℝ (fun z => secRead u (A.discQ i) η ((A.disc i).symm z))
      (A.disc i ((A.disc i).symm (stripDisc p))) := by
    rw [hκy]; exact (contDiffAt_discRead hu hd hd' hη i hp').differentiableAt (by simp)
  have h := crSection_read (J := J) (L := L) (j' := j v) hu (A.disc_hol i) (A.discQ_mem i) hy
    (discPt_off hp') (A.disc_image i _ hy) hd1 (hO _) (4 : ℂ)
  rw [hκy] at h
  have hs : A.discSec η i p = secRead u (A.discQ i) η ((A.disc i).symm (stripDisc p)) := by
    rw [discSec, chiP_eq_one hp.le, one_smul]; rfl
  refine Eq.trans h ?_
  rw [hs]
  simp only [discCoef, crTot, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, dirPart_apply, ContinuousLinearMap.coe_fst', one_smul,
    ← fderiv_discSec hu hd hd' hη i hp]
  have hsum : ∀ (T : E × E →L[ℝ] E) (a b : E), T (a, b) = T (a, 0) + T (0, b) := fun T a b => by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  change crFst J L (A.discQ i) (mapAt u (A.disc i) (A.discQ i) (stripDisc p), _) (_, _) +
    crSnd J L (A.discQ i) (mapAt u (A.disc i) (A.discQ i) (stripDisc p), _) (_, _) = _
  rw [hsum (crFst J L _ _), hsum (crSnd J L _ _)]
  change _ + _ + (_ + _) = _ + _ + (_ + _)
  exact add_add_add_comm _ _ _ _

end Value

/-! ## 4. Sc-smoothness -/

section Smooth

variable {δ : ℕ → ℝ} (h : IsCentre A δ) {Y : ScBanach} {U : Set (Y 0)}

/-- A smooth function with support in the disc `r² ≤ 3/16` of the strip. -/
lemma isScCyl_smooth (hU : IsScDomain Y U) (i : A.ι) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : ℝ × ℝ → V} (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p ∉ KP, F p = 0) (k : ℕ)
    (hk : 2 ≤ k) : IsScCyl δ h.pos.le h.mono k U fun _ : Y 0 => F := by
  refine isScCyl_const hU fun ℓ n => ?_
  obtain ⟨a, ha⟩ := exists_disc_good (d := δ n) (k := k + n) (F := ℝ) (f := fun _ : X.S => (1 : ℝ)) i
    (fun y hy => ((PtClass.const (k := k + n) (y := y) (h.nonneg n) (1 : ℝ))).off fun hn =>
      disjoint_left.1 (A.disc_avoid i) hy hn) (ContinuousLinearMap.id ℝ ℝ)
    (ℓ.contDiff.comp hF) (fun p hp => by
      change ℓ (F p) = 0
      rw [hF0 p hp, map_zero]) (h.nonneg n)
  refine ⟨a, ha.trans (Eventually.of_forall fun p => ?_)⟩
  simp

/-- **The Cauchy–Riemann section on a disc is sc-smooth** in `(v, η)`, from class `3` to class `2`. -/
theorem isScCyl_crSection_disc (hUo : IsOpen U) (hU : IsScDomain Y U) {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {j : W → AlmostComplexStructure E2 X.S} {V : Set W} (hV : IsOpen V)
    (hj : ∀ v ∈ V, SmoothJ j v) (hunit : ∀ v ∈ V, ∀ z, IsUnit (deltaMap X (j v) z))
    {v : Y 0 → W} (hv : IsScSmooth (F := ScBanach.const W) U v) (hvc : ContinuousOn v U)
    {q : Y 0 → h.sections 0} (hq : IsScSmooth U q) (hqc : ContinuousOn q U)
    (hvV : ∀ y ∈ U, v y ∈ V) (hO : ∀ y ∈ U, ∀ z, vecAt u (h.sec (q y)) z ∈ transportUnits L J)
    (i : A.ι) :
    IsScCyl δ h.pos.le h.mono 2 U fun y p => discCut p • paramRead u (A.disc i) (A.discQ i)
      stripDisc dStrip (crSection u J L (j (v y)) (h.sec (q y))) p := by
  have hu := h.smooth
  have hκ := A.disc_hol i
  have hψ := A.discQ_mem i
  have hκu := A.disc_image i
  have hcl : ∀ y, SecClass 3 (δ 0) u (h.sec (q y)) := fun y => h.secClass_sec _
  have hC1 : ∀ y, ContDiff ℝ 1 (A.discSec (h.sec (q y)) i) := fun y =>
    contDiff_discSec hu (h.nonneg 0) (h.lt 0) (hcl y) i
  set KD : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8}
  have hKD : IsCompact KD := isCompact_KP.of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun p hp => by
      simp only [KP, KD, mem_ofPred_eq] at hp ⊢; linarith
  have hsup : ∀ p, discCut p ≠ 0 → p ∈ KD := fun p hp => (lt_of_discCut hp).le
  have hoff : ∀ p ∉ KP, chiP p = 0 := fun p hp => chiP_eq_zero (by
    simp only [KP, mem_ofPred_eq, not_le] at hp; exact hp.le)
  -- the derivatives
  have hF := isScCyl_discSec h hU hq i
  have hs := hF.fderiv_s hU (fun y _ => (hC1 y).continuous.continuousOn)
    fun y _ => Eventually.of_forall ((hC1 y).differentiable (by simp))
  have ht := hF.fderiv_t hU (fun y _ => (hC1 y).continuous.continuousOn)
    fun y _ => Eventually.of_forall ((hC1 y).differentiable (by simp))
  have hG : IsScCyl δ h.pos.le h.mono 2 U fun y p => (chiP p,
      fderiv ℝ (A.discSec (h.sec (q y)) i) p (1, 0), fderiv ℝ (A.discSec (h.sec (q y)) i) p (0, 1)) :=
    (isScCyl_smooth h hU i contDiff_chiP hoff 2 le_rfl).prodMk hU (hs.prodMk hU ht)
  -- the arguments of the coefficients
  have hz : IsScCyl δ h.pos.le h.mono 3 U fun _ : Y 0 => fun p => chiP p • stripDisc p :=
    isScCyl_smooth h hU i (contDiff_chiP.smul contDiff_stripDisc)
      (fun p hp => by
        change chiP p • stripDisc p = 0
        rw [hoff p hp, zero_smul]) 3 (by norm_num)
  have hdc : IsScCyl δ h.pos.le h.mono 3 U fun _ : Y 0 => discCut :=
    isScCyl_smooth h hU i contDiff_discCut (fun p hp => by
      by_contra hne
      have := lt_of_discCut hne
      exact hp (by simp only [KP, mem_ofPred_eq]; linarith)) 3 (by norm_num)
  have h0 : IsScCyl δ h.pos.le h.mono 3 U fun _ : Y 0 => fun _ : ℝ × ℝ => (0 : W) := by
    have := (hdc.clm (0 : ℝ →L[ℝ] W)); simpa using this
  have hR : IsScCyl δ h.pos.le h.mono 3 U fun y p =>
      (((0 : W), chiP p • stripDisc p, A.discSec (h.sec (q y)) i p), discCut p) :=
    (h0.prodMk hU (hz.prodMk hU hF)).prodMk hU hdc
  refine IsScCyl.of_locally hU fun y₀ hy₀ => ?_
  -- the coefficients near `y₀`
  have hcont : ∀ p ∈ KD, ContinuousAt (fun x : Y 0 × (ℝ × ℝ) =>
      ((v x.1, stripDisc x.2, A.discSec (h.sec (q x.1)) i x.2) : W × ℂ × E)) (y₀, p) := fun p hp => by
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by
      simp only [KD, mem_ofPred_eq] at hp; linarith
    have ht := A.mem_disc_target' (i := i) hp'
    have hy := (A.disc i).map_target ht
    have hqa : ContinuousAt q y₀ := hqc.continuousAt (hUo.mem_nhds hy₀)
    have hva : ContinuousAt v y₀ := hvc.continuousAt (hUo.mem_nhds hy₀)
    have hpt : ContinuousAt (A.discPt i) p :=
      ContinuousAt.comp (g := (A.disc i).symm) ((A.disc i).continuousAt_symm ht)
        contDiff_stripDisc.continuous.continuousAt
    have h1 : ContinuousAt (fun x : h.sections 0 × X.S => secRead u (A.discQ i) (h.sec x.1) x.2)
        (q y₀, A.discPt i p) :=
      continuousAt_readSec (h0 := h.pos.le) (hmono := h.mono) hu.continuous hψ (q y₀) (hκu _ hy)
    have h2 : ContinuousAt (fun x : Y 0 × (ℝ × ℝ) => (q x.1, A.discPt i x.2)) (y₀, p) :=
      (ContinuousAt.comp (g := q) (f := Prod.fst) (x := (y₀, p)) hqa continuousAt_fst).prodMk
        (ContinuousAt.comp (g := A.discPt i) (f := Prod.snd) (x := (y₀, p)) hpt continuousAt_snd)
    have h3 : ContinuousAt (fun x : Y 0 × (ℝ × ℝ) => A.discSec (h.sec (q x.1)) i x.2) (y₀, p) :=
      ((contDiff_chiP.continuous.comp continuous_snd).continuousAt).smul
        (ContinuousAt.comp (g := fun x : h.sections 0 × X.S =>
          secRead u (A.discQ i) (h.sec x.1) x.2)
          (f := fun x : Y 0 × (ℝ × ℝ) => (q x.1, A.discPt i x.2)) h1 h2)
    exact (ContinuousAt.comp (g := v) (f := Prod.fst) (x := (y₀, p)) hva continuousAt_fst).prodMk
      ((contDiff_stripDisc.continuous.comp continuous_snd).continuousAt.prodMk h3)
  set τ : ℝ × ℝ → W × ℂ × E := fun p => (v y₀, stripDisc p, A.discSec (h.sec (q y₀)) i p)
  have hτ : ContinuousOn τ KD := fun p hp =>
    ((hcont p hp).comp (f := fun p => (y₀, p)) (Continuous.prodMk_right y₀).continuousAt).continuousWithinAt
  have hKτ : τ '' KD ⊆ discDom u J L (A.disc i) (A.discQ i) V := by
    rintro _ ⟨p, hp, rfl⟩
    have hp8 : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp
    have ht := A.mem_disc_target' (i := i) (p := p) (by linarith)
    refine ⟨hvV y₀ hy₀, ht, ?_⟩
    have := mem_crDom_of (J := J) (L := L) hψ (hκu _ ((A.disc i).map_target ht))
      (hO y₀ hy₀ (A.discPt i p))
    change (mapAt u (A.disc i) (A.discQ i) (stripDisc p), A.discSec (h.sec (q y₀)) i p) ∈ _
    rw [discSec, chiP_eq_one hp8, one_smul]; exact this
  obtain ⟨Λ, hΛ, N, hN, hKN, -, hEq⟩ := exists_smooth_eqOn_nhds_vec
    (isOpen_discDom (J := J) (L := L) hu hκ hψ hκu hV) (hKD.image_of_continuousOn hτ) hKτ
    (contDiffOn_discCoef hu hκ hψ hκu hj hunit)
  have hnear : ∀ᶠ y in 𝓝 y₀, ∀ p ∈ KD,
      ((v y, stripDisc p, A.discSec (h.sec (q y)) i p) : W × ℂ × E) ∈ N :=
    hKD.eventually_forall_of_forall_eventually fun p hp =>
      (hcont p hp).preimage_mem_nhds (hN.mem_nhds (hKN ⟨p, hp, rfl⟩))
  obtain ⟨O, hOs, hOo, hyO⟩ := eventually_nhds_iff.1 hnear
  refine ⟨O, hOo, hyO, ?_⟩
  have hUO : IsScDomain Y (U ∩ O) := hU.inter_isOpen hOo
  have hmo : ∀ {F : ScBanach} {r : Y 0 → F 0}, IsScSmooth U r → IsScSmooth (U ∩ O) r := fun hr =>
    IsScSmooth.of_subset hUO inter_subset_left hr
  let Φ : (W × ℂ × E) × ℝ → (ℝ × E × E →L[ℝ] E) := fun t => t.2 • Λ t.1
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_snd.smul (hΛ.comp contDiff_fst)
  have hc : ∀ ℓ : (W × ℂ × E) × ℝ →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) (U ∩ O)
      fun y => ℓ ((v y, 0, 0), 0) := fun ℓ => by
    let f : W →L[ℝ] ℝ := ℓ.comp ((ContinuousLinearMap.inl ℝ (W × ℂ × E) ℝ).comp
      (ContinuousLinearMap.inl ℝ W (ℂ × E)))
    exact IsScSmooth.comp hUO (isScDomain_univ _)
      ((ScOperator.ofConst f).isScSmooth (isScDomain_univ _)) (hmo hv) (mapsTo_univ _ _)
  refine (IsScCyl.subst hUO hΦ hc (hR.mono hUO inter_subset_left hmo)
    (hG.mono hUO inter_subset_left hmo)).congr fun y hy => funext fun p => ?_
  by_cases hp : discCut p = 0
  · simp only [Φ, hp, Prod.snd_add, zero_add, zero_smul, zero_apply]
  · have hp8 := lt_of_discCut hp
    have e1 := chiP_eq_one hp8.le
    have hmem := hOs y hy.2 p (hsup p hp)
    simp only [Φ, Prod.mk_add_mk, add_zero, zero_add, e1, one_smul, smul_apply]
    rw [hEq hmem, crSection_disc hu (h.nonneg 0) (h.lt 0) (hcl y) j (v y) i
      (fun z => (hO y hy.1 z).1) hp8]

end Smooth

end HolAtlas

end GWMemoir.General
