import GWMemoir.General.JFamilyCrossSection
import GWMemoir.General.ContractionFormGoodData

/-!
# The coefficients of the derivative of the filled section in the direction of an anti-linear field

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 and §4.5; Theorem 1.12.

Let `S J = -J S`.  The form `HolAtlas.filledCross` has hat gluing `Γ⁻¹ ∘ ½ (S Tw + J S Tw j(v)) ∘ δ(v)⁻¹`, `w = ⊕_a exp_u η`,
and hat anti-gluing `S(u(x)) (∂_s - J(u(x)) ∂_t) ⊖_a η`.  In the blocks of the atlas it is given by coefficients of the same kind as
the filled section `f̂`, so that all statements of §4.5 for forms given by coefficients apply to it.

## Main results

* **`HolAtlas.formVal_filledCross_eq_neckFill`**: the value on a neck, also at `a = 0`;
* `HolAtlas.filledCross_disc`: on the discs of the atlas it is the form over `S`;
* `FillData.crossForm`: the form for the parameters of a `FillData`; **`FillData.exists_isJet_cross`**: it is given by coefficients;
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The values on the necks and the discs -/

namespace HolAtlas

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {J : AlmostComplexStructure E Q}
  {S : AntiField J} {L : LocalAddition E Q} {σ : ℝ} {β : ℝ → ℝ} {a : X.nodes → ℂ}
  {j' : AlmostComplexStructure E2 X.S} {η : Section E X}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
  {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β)

variable (A S L) in
/-- The first coefficient on the neck at `x`. -/
def crossFst (x : nodalPts X) (z : E × E) : E × E →L[ℝ] E :=
  (S.crossRead L (A.neckQ x) z).comp (crFst (conjStr J) L (A.neckQ x) z)

variable (A S L) in
/-- The second coefficient on the neck at `x`. -/
def crossSnd (x : nodalPts X) (z : E × E) : E × E →L[ℝ] E :=
  (S.crossRead L (A.neckQ x) z).comp (crSnd (conjStr J) L (A.neckQ x) z)

variable (A S) in
/-- The coefficient of `∂_t` in the additional equation. -/
def crossAnti (x : nodalPts X) : E →L[ℝ] E :=
  (A.nodeField S x).comp (readJ (conjStr J) (A.neckQ x) (A.neckQ x (u x.1)))

include hu hd hd' hη hS hA hβ in
/-- **The value of the form on a neck**, for all `a`. -/
theorem formVal_filledCross_eq_neckFill (JJ : ComplexAlong (E := E) u) (ha : ∀ n, ‖a n‖ < 1 / 2)
    (h : A.CRAdmissible J L β a j' η) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.formVal (A.filledCross S L β a JJ j' η) x p =
      neckFill β (A.crossFst S L x) (A.crossSnd S L x) ((A.nodeField S x).comp (ContinuousLinearMap.snd ℝ E E))
        ((A.crossAnti S x).comp (ContinuousLinearMap.snd ℝ E E))
        (a (nodeOf x)) (A.neckPair η x) (A.neckPair η (partner x)) p := by
  have h' := crAdmissible_conj h
  by_cases hx : a (nodeOf x) = 0
  · have hc : A.neckPt x p ∈ A.glueCore a := fun x' hx' hz => hx' (by
      rw [← hA.eq_of_mem ((neckPt_mem_deep hp.le).2 hp.le) (openDisc_subset _ hz)]; exact hx)
    have h1 := formVal_filledCR_eq_neckFill (J := conjStr J) (L := L) hu hd hd' hη hS hA hβ JJ ha h' x hp
    rw [neckFill, if_pos hx, formVal_apply, filledCR_core hc, ← formVal_apply] at h1
    rw [neckFill, if_pos hx, formVal_apply, filledCross_core hc, ← formVal_apply, formVal_crossSection x hp.le, h1,
      map_add]
    rfl
  · have hpair : ∀ {f g : ℝ × ℝ → E}, ContDiffAt ℝ 1 f p → ContDiffAt ℝ 1 g p → ∀ v,
        fderiv ℝ (fun q => (f q, g q)) p v = (fderiv ℝ f p v, fderiv ℝ g p v) := fun hf hg v => by
      rw [(hf.differentiableAt (by simp)).fderiv_prodMk (hg.differentiableAt (by simp))]; rfl
    have hR := four_lt_lenAt ha hx
    rw [neckFill, if_neg hx, formVal_filledCross hA ha hβ hx hp, crossVal]
    refine congrArg₂ (· - ·) ?_ ?_
    · rcases le_or_gt p.1 (lenAt a x) with hp' | hp'
      · refine congrArg (F3 _ • ·) ?_
        have eG : glueVal β (glLength (a (nodeOf x))) (glTwist (a (nodeOf x))) (A.neckPair η x)
            (A.neckPair η (partner x)) = fun q => (A.glueU β a x q, A.glueH β a η x q) :=
          funext fun q => glueVal_prod _ _ q
        have e := hpair (contDiffAt_glueU (A := A) (a := a) (x := x) hu hβ.smooth ⟨hp.le, hp'⟩)
          (contDiffAt_glueH hu hd hd' hη hS hβ.smooth ⟨hp.le, hp'⟩)
        rw [crossNeck, crNeck_eq_crTot h' hx ⟨hp.le, hp'⟩]
        simp only [eG]
        rw [e, e]
        exact map_add (S.crossRead L (A.neckQ x) _) _ _
      · have e : βa β (lenAt a x) p.1 = 0 := Neck.βa_zero hβ (by linarith)
        have e' : βa β (glLength (a (nodeOf x))) p.1 = 0 := e
        rw [e, e', Neck.F3_zero, zero_smul, zero_smul]
    · refine congrArg (F4 _ • ·) ?_
      set M := midMean (glLength (a (nodeOf x))) (A.neckPair η x) (A.neckPair η (partner x))
      set G := antiVal β (glLength (a (nodeOf x))) (glTwist (a (nodeOf x))) M (A.neckPair η x)
        (A.neckPair η (partner x))
      have hM : M.2 = A.meanAt a η x := snd_midMean hu hd hd' hη hS
        (by change 0 < lenAt a x; linarith) x
      have eG : A.antiGlue β a η x = fun q => (G q).2 := funext fun q => by
        simp only [G, antiGlue, antiVal, ← hM]; rfl
      have hm1 := A.margin_pos x
      have hG : ContDiffAt ℝ 1 G p := by
        rcases le_or_gt p.1 (lenAt a x) with hp' | hp'
        · exact contDiffAt_antiVal hβ.smooth
            (contDiffAt_neckPair hu hd hd' hη hS x (by linarith))
            (contDiffAt_neckPair hu hd hd' hη hS (partner x) (by
              have := A.margin_pos (partner x)
              have h3 := lenAt_partner_sub (a := a) (x := x) ⟨hp.le, hp'⟩
              exact (neg_nonpos.2 this.le).trans h3))
        · refine ((contDiffAt_neckPair hu hd hd' hη hS x (by linarith)).sub
            (contDiffAt_const (c := M))).neg.congr_of_eventuallyEq ?_
          have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, lenAt a x / 2 + 1 < q.1 :=
            continuousAt_const.eventually_lt continuousAt_fst (by linarith)
          filter_upwards [this] with q hq
          have e : βa β (glLength (a (nodeOf x))) q.1 = 0 := Neck.βa_zero hβ hq.le
          simp only [G, antiVal, e, zero_smul, sub_zero, one_smul, zero_sub]
      have eD : ∀ v, fderiv ℝ (A.antiGlue β a η x) p v = (fderiv ℝ G p v).2 := fun v => by
        rw [eG]
        exact congrArg (fun T : ℝ × ℝ →L[ℝ] E => T v)
          (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp p
            (hG.differentiableAt (by simp)).hasFDerivAt).fderiv)
      rw [antiCross, antiCR, eD, eD, map_add]; rfl

variable {T : Set X.S}

include hu hd hd' hη hS hA hβ in
/-- **On the discs of the atlas the form is the form over `S`.** -/
theorem filledCross_disc (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (h : A.CRAdmissible J L β a j' η)
    (i : A.ι) {p : ℝ × ℝ} (hp : discCut p ≠ 0) :
    A.filledCross S L β a (ComplexAlong.of J hu) j' η (A.discPt i p) =
      S.crossSection u L j' η (A.discPt i p) := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  by_cases hz : A.discPt i p ∈ A.glueCore a
  · exact filledCross_core hz
  simp only [glueCore, mem_ofPred_eq, not_forall, not_not] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  have hne : A.discPt i p ≠ x.1 := fun e => hD.disc i p x hp (e ▸ self_mem_deep x σ)
  obtain ⟨hw, h0, hpt⟩ := polar_of_mem_deep (openDisc_subset x hzx) hne
  have hlt : (logE (A.neck x (A.discPt i p))).1 < σ := by
    by_contra hge
    exact hD.disc i p x hp (by rw [← hpt]; exact (neckPt_mem_deep h0).2 (not_lt.1 hge))
  have hs' := (hs (nodeOf x)).2 hx
  change σ + 1 ≤ lenAt a x / 2 at hs'
  have hs0 : 0 < (logE (A.neck x (A.discPt i p))).1 := by
    refine lt_of_le_of_ne h0 fun e => ?_
    have h1 := norm_expPolar (logE (A.neck x (A.discPt i p)))
    rw [expPolar_logE hw, ← e] at h1
    have := hzx.2
    rw [h1] at this
    simp at this
  have hzn : A.discPt i p ∉ nodalPts X := by
    rw [← hpt]; exact neckPt_off hS h0
  refine eq_of_nval (JJ := ComplexAlong.of J hu) hzx.1 hne (isAnti_filledCross hA hu hzn)
    (fun v => AntiField.crossSection_anti j' η _ v) ?_
  rw [nval_eq (openDisc_subset x hzx) hne, nval_eq (openDisc_subset x hzx) hne,
    formVal_filledCross hA ha hβ hx hs0, crossVal, Neck.βa_one hβ (by linarith),
    crossNeck_eq_formVal hu hd hd' hη hS hβ h hx h0 (by linarith)]
  simp [F3, F4]

end HolAtlas

/-! ## 2. The coefficients -/

section Coef

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {J : AlmostComplexStructure E Q} (S : AntiField J)
  (L : LocalAddition E Q) (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (j : W → AlmostComplexStructure E2 X.S)

variable (u) in
/-- **The coefficients of the form on a disc**, at `(v, z, w)`: a linear map of `(1, ∂_s η, ∂_t η)`. -/
def crossCoef (t : W × ℂ × E) : ℝ × E × E →L[ℝ] E :=
  (S.crossRead L ψ (mapAt u κ ψ t.2.1, t.2.2)).comp (discCoef u (conjStr J) L κ ψ j t)

variable {S L κ ψ j} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hκ : P1soHolChart X κ)
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hκu : ∀ y ∈ κ.source, u y ∈ ψ.source)

include hu hκ hψ hκu in
/-- **The coefficients are smooth.** -/
theorem contDiffOn_crossCoef {V : Set W} (hj : ∀ v ∈ V, SmoothJ j v)
    (hunit : ∀ v ∈ V, ∀ z, IsUnit (deltaMap X (j v) z)) :
    ContDiffOn ℝ ∞ (crossCoef u S L κ ψ j) (discDom u J L κ ψ V) := by
  have h1 := contDiffOn_discCoef (J := conjStr J) (L := L) hu hκ hψ hκu hj hunit
  have e : discDom u (conjStr J) L κ ψ V = discDom u J L κ ψ V := by
    ext t; simp only [discDom, crDom_conj]
  rw [e] at h1
  refine ContDiffOn.clm_comp (fun t ht => ContDiffAt.contDiffWithinAt ?_) h1
  have hU : ContDiffAt ℝ ∞ (fun t : W × ℂ × E => (mapAt u κ ψ t.2.1, t.2.2)) t :=
    (ContDiffAt.comp (g := mapAt u κ ψ) (f := fun t : W × ℂ × E => t.2.1) t
      (contDiffAt_mapAt hu hκ hψ hκu ht.2.1) (by fun_prop)).prodMk (by fun_prop)
  exact ContDiffAt.comp (g := S.crossRead L ψ) t (S.contDiffAt_crossRead hψ ht.2.2) hU

end Coef

/-! ## 3. The form for the parameters of a `FillData` -/

namespace FillData

open HolAtlas GWMemoir.P1soHolChart

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}
  {h : IsCentre A δ} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (D : FillData h J L W) (S : AntiField J)

/-- **The form `ĝ_S(a, v, k)`.** -/
def crossForm (p : D.par 0) : Form E X :=
  A.filledCross S L D.β (D.aOf p) D.JJ (D.j (D.vOf p)) (h.sec (D.kOf p))

/-- **The form `ĝ_S` is given by coefficients** in the blocks of the atlas. -/
theorem exists_isJet_cross : ∃ Φ₁ Φ₂ : nodalPts X → E × E → E × E →L[ℝ] E,
    D.IsJet (fun p _ => D.crossForm S p) (fun i => discDom u J L (A.disc i) (A.discQ i) D.V)
      (fun i => crossCoef u S L (A.disc i) (A.discQ i) D.j) (ContinuousLinearMap.fst ℝ E E) Φ₁ Φ₂
      (fun x => (A.nodeField S x).comp (ContinuousLinearMap.snd ℝ E E))
      (fun x => (A.crossAnti S x).comp (ContinuousLinearMap.snd ℝ E E))
      (ContinuousLinearMap.fst ℝ (E × E) (E × E)) := by
  have hu := h.smooth
  have h0 := h.nonneg 0
  have h1 := h.lt 0
  have hcl : ∀ q, SecClass 3 (δ 0) u (h.sec q) := fun q => h.secClass_sec _
  have hs1 : ∀ x, ContDiffOn ℝ ∞ (A.crossFst S L x) (crDom J L (A.neckQ x)) := fun x =>
    (S.contDiffOn_crossRead (A.neckQ_mem x)).clm_comp
      (by have := contDiffOn_crFst (J := conjStr J) (L := L) (A.neckQ_mem x); rwa [crDom_conj] at this)
  have hs2 : ∀ x, ContDiffOn ℝ ∞ (A.crossSnd S L x) (crDom J L (A.neckQ x)) := fun x =>
    (S.contDiffOn_crossRead (A.neckQ_mem x)).clm_comp
      (by have := contDiffOn_crSnd (J := conjStr J) (L := L) (A.neckQ_mem x); rwa [crDom_conj] at this)
  choose Ψ₁ hΨ₁ N₁ hN₁ hKN₁ _ e₁ using fun x => exists_smooth_eqOn_nhds_vec
    (isOpen_crDom (J := J) (L := L) (A.neckQ_mem x)) (D.range.compact x)
    ((D.range.sub x).trans inter_subset_right) (hs1 x)
  choose Ψ₂ hΨ₂ N₂ hN₂ hKN₂ _ e₂ using fun x => exists_smooth_eqOn_nhds_vec
    (isOpen_crDom (J := J) (L := L) (A.neckQ_mem x)) (D.range.compact x)
    ((D.range.sub x).trans inter_subset_right) (hs2 x)
  refine ⟨Ψ₁, Ψ₂, ?_⟩
  exact
  { isOpen := fun i => isOpen_discDom (J := J) (L := L) hu (A.disc_hol i) (A.discQ_mem i)
      (A.disc_image i) D.isOpen_V
    smooth := fun i => contDiffOn_crossCoef hu (A.disc_hol i) (A.discQ_mem i) (A.disc_image i)
      D.smooth_j D.isUnit
    mem := fun p hp ζ i q hq => by
      have hq8 : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hq
      have ht := A.mem_disc_target' (i := i) (p := q) (by linarith)
      refine ⟨hp.2.1, ht, ?_⟩
      have := mem_crDom_of (J := J) (L := L) (A.discQ_mem i) (A.disc_image i _ ((A.disc i).map_target ht))
        (D.transport _ hp.2.2 (A.discPt i q))
      change (mapAt u (A.disc i) (A.discQ i) (stripDisc q), A.discSec (h.sec (D.kOf p)) i q) ∈ _
      rw [discSec, chiP_eq_one_of hq8, one_smul]; exact this
    smooth₁ := hΨ₁
    smooth₂ := hΨ₂
    anti := fun p hp ζ z hz => isAnti_filledCross D.disjoint hu hz
    node := fun p hp ζ z hz => filledCross_node D.disjoint ⟨z, hz⟩
    disc := fun p hp ζ i q hq => by
      have hq8 : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hq.le
      have ht := A.mem_disc_target' (i := i) (p := q) (by linarith)
      have e := filledCross_disc (S := S) hu h0 h1 (hcl (D.kOf p)) h.sep D.disjoint D.isCutoff D.deep
        (smallFor hp) (crAdmissible hp) i (discCut_pos hq).ne'
      have e2 := crSection_disc (J := conjStr J) (L := L) hu h0 h1 (hcl (D.kOf p)) D.j (D.vOf p) i
        (fun z => (D.transport _ hp.2.2 z).1) hq
      have e3 := AntiField.rd_crossSection (S := S) (L := L) (j' := D.j (D.vOf p)) (η := h.sec (D.kOf p))
        (A.discQ_mem i) (A.disc_image i _ ((A.disc i).map_target ht)) (Dsymm (A.disc i) (stripDisc q) (dStrip q))
      have e4 : A.discSec (h.sec (D.kOf p)) i q = secRead u (A.discQ i) (h.sec (D.kOf p)) (A.discPt i q) := by
        rw [discSec, chiP_eq_one_of hq8, one_smul]
      unfold discPt at e e4
      rw [paramRead] at e2
      rw [e2] at e3
      refine Eq.trans ?_ (e3.trans ?_)
      · rw [paramRead]
        exact congrArg _ (congrArg (fun T : E2 →L[ℝ] E => T _) e)
      · rw [← e4]; rfl
    neck := fun p hp ζ x q hq => by
      refine (formVal_filledCross_eq_neckFill hu h0 h1 (hcl _) h.sep D.disjoint D.isCutoff D.JJ
        (norm_a hp) (crAdmissible hp) x hq).trans ?_
      exact neckFill_congr_of_mem D.isCutoff (norm_a hp _) _ _ (D.range.convex x)
        (fun z hz => (e₁ x (hKN₁ x hz)).symm) (fun z hz => (e₂ x (hKN₂ x hz)).symm)
        (fun q hq => D.neck _ hp.2.2 x q hq)
        (fun q hq => D.range.pair x ▸ D.neck _ hp.2.2 (partner x) q hq) hq }

end FillData

end GWMemoir.General
