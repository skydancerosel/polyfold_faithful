import GWMemoir.P1Hs6

/-!
# The change of the centre on the `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), Theorem 1.8
(pp. 14–15), Theorem 2.55 and Lemma 3.17, for the target `S²`.

Let `u, u' : S² → S²` be smooth and `w = ex(u, η) = ex(u', η')`.  A form `ζ` along `w` is read
along `u` by `Γ(w, u)⁻¹ ζ` and along `u'` by `Γ(w, u')⁻¹ ζ` (`GWMemoir.p1ollRd`).  The change
between the two readings is the multiplication by `Γ(w, u')⁻¹ Γ(w, u)`, a smooth function of `u(y)`,
`u'(y)` and `w(y)` as long as `w(y)` lies in the hemispheres of `u(y)` and of `u'(y)`.

* `p1hsN a a' e = Γ(e, a')⁻¹ Γ(e, a)` in `ℝ³`; `p1hsN_incD`, `p1hsN_smooth`;
* `p1hsE`: the value `ex(u, η)` as a function of the point and the coordinates of `η`;
* **`p1hs_exists_coefs`**: the coefficients of the change of the reading near a section `η₀`;
* **`p1hs_change`**: fibre maps, sc-smooth on `[0]` and on `[1]` and depending on `η`, which carry
  the blocks of `Γ(ex(u, η), u)⁻¹ ζ` to those of `Γ(ex(u', η'), u')⁻¹ ζ`.  There is no condition on
  the size of `η` or `η'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The multiplier in `ℝ³` -/

/-- **`Γ(e, a')⁻¹ Γ(e, a)`** in `ℝ³`. -/
def p1hsN (a a' e : S2) : E3 →L[ℝ] E3 :=
  (p1ollGi ((a' : E3), (e : E3))).comp (p1ollGm ((a : E3), (e : E3)))

theorem p1hsN_incD {a a' : S2} {v v' : E2}
    (h : ncM_localAddition.ex ⟨a, v⟩ = ncM_localAddition.ex ⟨a', v'⟩) (w : E2) :
    p1hsN a a' (ncM_localAddition.ex ⟨a, v⟩) (incD a w) =
      incD a' (Ring.inverse (ncM_localAddition.transport jStd a' v')
        (ncM_localAddition.transport jStd a v w)) := by
  change p1ollGi ((a' : E3), ((ncM_ex ⟨a, v⟩ : S2) : E3))
    (p1ollGm ((a : E3), ((ncM_ex ⟨a, v⟩ : S2) : E3)) (incD a w)) = _
  rw [← p1oll_Gm_incD]
  have h' : ncM_ex ⟨a, v⟩ = ncM_ex ⟨a', v'⟩ := h
  rw [h', p1oll_Gi_incD]

variable {d : ℕ}

theorem p1hsN_smooth {a a' e : P1BvArg d → S2} {q : P1BvArg d}
    (ha : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ a q)
    (ha' : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ a' q)
    (he : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ e q) (h : e q ∈ ncM_hemi (a' q)) :
    ContDiffAt ℝ ∞ (fun q => p1hsN (a q) (a' q) (e q)) q :=
  (ContDiffAt.comp (g := p1ollGi) q (p1oll_Gi_smooth (r := ((a' q : E3), (e q : E3))) h)
    ((p1bv_coe ha').prodMk (p1bv_coe he))).clm_comp
      (p1oll_Gm_smooth.contDiffAt.comp q ((p1bv_coe ha).prodMk (p1bv_coe he)))

/-! ## 2. The coefficients -/

section Coef

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u}

variable (u) in
/-- **The value `ex(u, η)`** at the point of `p`, for `η` with the coordinates `c`. -/
def p1hsE (z : S2) (ε : ℝ) (q : P1BvArg d) : S2 :=
  s2Ex (u z) (S2DegLin.s2U u z (sphere3.place z ε q.1), q.2.2)

variable (u) in
/-- The arguments whose point is mapped by `u` into the chart at `u(z)`. -/
def p1hsEO (d : ℕ) (z : S2) (ε : ℝ) : Set (P1BvArg d) :=
  {q | sphere3.place z ε q.1 ∈ S2DegLin.s2UDom u z}

include hu in
lemma p1hsEO_isOpen (z : S2) (ε : ℝ) : IsOpen (p1hsEO u d z ε) := by
  have h : Continuous fun q : P1BvArg d => sphere3.place z ε q.1 :=
    (contDiff_place (X := sphere3) z ε).continuous.comp continuous_fst
  exact (S2DegLin.isOpen_s2UDom hu.continuous z).preimage h

include hu in
lemma p1hsE_smooth {z : S2} {ε : ℝ} {q : P1BvArg d} (hq : q ∈ p1hsEO u d z ε) :
    ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (p1hsE u z ε) q := by
  have h0 : ContDiffAt ℝ ∞ (S2DegLin.s2U u z) (sphere3.place z ε q.1) :=
    (S2DegLin.contDiffOn_s2U hu z).contDiffAt
      ((S2DegLin.isOpen_s2UDom hu.continuous z).mem_nhds hq)
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg d =>
      (S2DegLin.s2U u z (sphere3.place z ε q.1), q.2.2)) q :=
    (ContDiffAt.comp (g := S2DegLin.s2U u z) q h0
      ((contDiff_place (X := sphere3) z ε).comp contDiff_fst).contDiffAt).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffAt
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2 × E2)) q (contMDiff_s2Ex (u z) _) h1.contMDiffAt

lemma p1hsE_pt (hA : DiscsInCharts A) (ξ : Section E2 sphere3) (l : Fin d → ℝ) (i : Fin A.nd)
    {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    p1hsE u (A.center i) (A.ε i) (p, l, p1hsRd A ξ i p) =
      ncM_localAddition.ex ⟨u (p1bt9y (A.center i) (A.ε i) p),
        ξ (p1bt9y (A.center i) (A.ε i) p)⟩ :=
  S2DegLin.s2Ex_s2C ξ (S2DegLin.place_mem_s2UDom hA i (closedDisc_sub_KP hp))

include hu in
/-- **The coefficients of the change of the reading**, near a section `ξ₀` of `u*TS²` with
`ex(u, ξ₀)(y)` in the hemisphere of `u'(y)`. -/
theorem p1hs_exists_coefs (hA : DiscsInCharts A) {u' : S2 → S2}
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') {ξ₀ : Section E2 sphere3}
    (hξ₀ : IsContSection u ξ₀) {l₀ : Fin d → ℝ} (hl₀ : l₀ ≠ 0)
    (hh : ∀ y : S2, ncM_localAddition.ex ⟨u y, ξ₀ y⟩ ∈ ncM_hemi (u' y)) :
    ∃ (k : P1hsCoef A d (Module.finrank ℝ E3) (Module.finrank ℝ E3)) (ε : ℝ), 0 < ε ∧
      ∀ (l : Fin d → ℝ) (ξ : Section E2 sphere3), ‖l - l₀‖ < ε →
        (∀ i, ∀ p ∈ closedDisc, ‖p1hsRd A ξ i p - p1hsRd A ξ₀ i p‖ < ε) →
        ∀ i, ∀ p ∈ closedDisc, ∀ a b, k.g i a b (p1bvCoord p l (p1hsRd A ξ i p)) =
          crd a (p1hsN (u (p1bt9y (A.center i) (A.ε i) p)) (u' (p1bt9y (A.center i) (A.ε i) p))
            (ncM_localAddition.ex ⟨u (p1bt9y (A.center i) (A.ε i) p),
              ξ (p1bt9y (A.center i) (A.ε i) p)⟩) (Module.finBasis ℝ E3 b)) := by
  have ha : ∀ {f : S2 → S2}, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f → ∀ (z : S2) (ε : ℝ)
      (q : P1BvArg d), ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (fun q => f (p1ollY z ε q)) q :=
    fun hf z ε q => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (hf _) (p1ollY_smooth z ε q)
  let Ω : Fin A.nd → Set (P1BvArg d) := fun i => p1hsEO u d (A.center i) (A.ε i) ∩
    {q | p1hsE u (A.center i) (A.ε i) q ∈ ncM_hemi (u' (p1ollY (A.center i) (A.ε i) q))}
  have hΩ : ∀ i, IsOpen (Ω i) := fun i => by
    have h1 : Continuous fun q : P1BvArg d => u' (p1ollY (A.center i) (A.ε i) q) :=
      continuous_iff_continuousAt.2 fun q => (ha hu' _ _ q).continuousAt
    have h2 : ContinuousOn (p1hsE (d := d) u (A.center i) (A.ε i))
        (p1hsEO u d (A.center i) (A.ε i)) := fun q hq =>
      (p1hsE_smooth hu hq).continuousAt.continuousWithinAt
    have h3 : ContinuousOn (fun q : P1BvArg d =>
        (inner ℝ (u' (p1ollY (A.center i) (A.ε i) q) : E3)
          (p1hsE u (A.center i) (A.ε i) q : E3) : ℝ)) (p1hsEO u d (A.center i) (A.ε i)) :=
      (continuous_subtype_val.comp h1).continuousOn.inner
        (continuous_subtype_val.comp_continuousOn h2)
    exact h3.isOpen_inter_preimage (p1hsEO_isOpen hu _ _) (isOpen_Ioi (a := (0 : ℝ)))
  have hK : ∀ i, ∀ p ∈ closedDisc, (p, l₀, p1hsRd A ξ₀ i p) ∈ Ω i := fun i p hp => by
    refine ⟨S2DegLin.place_mem_s2UDom hA i (closedDisc_sub_KP hp), ?_⟩
    have h := hh (p1bt9y (A.center i) (A.ε i) p)
    rw [← p1hsE_pt hA ξ₀ l₀ i hp] at h
    exact h
  obtain ⟨k, e, he, H⟩ := p1hs_exists_coef hu hA hξ₀ hl₀ (f := fun i q =>
      p1hsN (u (p1ollY (A.center i) (A.ε i) q)) (u' (p1ollY (A.center i) (A.ε i) q))
        (p1hsE u (A.center i) (A.ε i) q)) hΩ
    (fun i q hq => (p1hsN_smooth (ha hu _ _ q) (ha hu' _ _ q) (p1hsE_smooth hu hq.1)
      hq.2).contDiffWithinAt) hK
  refine ⟨k, e, he, fun l ξ hl hξ i p hp a b => ?_⟩
  rw [← p1hsE_pt hA ξ l i hp]
  exact (H i p hp l _ hl (hξ i p hp)).2 a b

end Coef

/-! ## 3. The fibre maps -/

section Change

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
variable (C C' : P1ggCentre)

/-- **The change of the centre as fibre maps**, near `v₀`: `S` gives the blocks of sections `η_v`
of `u*TS²`, and `ex(u, η_{v₀})(y)` lies in the hemisphere of `u'(y)`. -/
theorem p1hs_change {G : Set ((parDom V W) 0)} (hG : IsOpen G) {v₀ : (parDom V W) 0} (hv₀ : v₀ ∈ G)
    {S : (parDom V W) 0 → C.W 0} (hS : IsScSmooth (E := parDom V W) (F := C.W) G S)
    (hh : ∀ y : S2, p1hsU C (S v₀) y ∈ ncM_hemi (C'.u y)) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ v₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ T : (parDom V W) 0 → (p1olbFb C) 0 →L[ℝ] (p1olbFb C') 0, P1BvFib G' T ∧
      ∀ v ∈ G', ∀ η η' : Section E2 sphere3, IsContSection C.u η → IsRep η (S v).1 →
        (∀ y : S2, ncM_localAddition.ex ⟨C.u y, η y⟩ = ncM_localAddition.ex ⟨C'.u y, η' y⟩) →
        ∀ ζ : Form E2 sphere3, IsAntiOff jStd sphere3 C'.u (p1ollRd C'.u η' ζ) →
          ∀ w : (p1olbFb C) 0, IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
              (p1ollRd C.u η ζ) w.1 →
            IsFormRep (A := C'.A) (δ := C'.δ) (h0 := C'.h0) (hmono := C'.hmono)
              (p1ollRd C'.u η' ζ) (T v w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto C.A rfl
  obtain ⟨As, hAs⟩ := exists_sectionAtlas_discsInCharts (E := E2) sphere3 ncMU
    contMDiff_ncMU.continuous rfl
  let ξ₀ := p1g20Sec C (S v₀)
  obtain ⟨hc₀, hr₀⟩ := p1g20Sec_spec C (S v₀)
  let l₀ : Fin 1 → ℝ := fun _ => 1
  have hl₀ : l₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨k, ε, hε, hcoef⟩ := p1hs_exists_coefs C.hu C.hA C'.hu hc₀ hl₀ hh
  have hF : FormsDense jStd C.A C.δ C.h0 C.hmono :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto C.hu jStd C.A C.hA C.δ C.h0 C.hmono
  have hF' : FormsDense jStd C'.A C'.δ C'.h0 C'.hmono :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto C'.hu jStd C'.A C'.hA C'.δ C'.h0 C'.hmono
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto C'.hu jStd
    C'.A C'.hA C'.δ C'.h0 C'.hmono hF'
  obtain ⟨I, hI⟩ := p1oll_inc_op C.hu C.A C.hA C.δ C.h0 C.hmono As C.δ C.h0 C.hmono
  obtain ⟨I₂, hI₂⟩ := p1bv_exists_transfer (p1nsCst E3 As) C.δ C.h0 C.hmono (p1nsCst E3 C.A)
    C.δ C.h0 C.hmono
  obtain ⟨R₂, hR₂⟩ := p1bv_exists_transfer (p1nsCst E3 C.A) C.δ C.h0 C.hmono (p1nsCst E3 As)
    C.δ C.h0 C.hmono
  obtain ⟨R, hR⟩ := p1oll_ret_op C'.hu C'.A C'.hA C'.δ C'.h0 C'.hmono As C.δ C.h0 C.hmono
  -- the neighbourhood
  have hSc : ContinuousOn S G := hS.isSc1.isSc0.continuousOn_base
  have hSc' : ContinuousOn (fun v => (S v).1) G := continuous_subtype_val.comp_continuousOn hSc
  set G' : Set ((parDom V W) 0) :=
    G ∩ (fun v => (S v).1) ⁻¹' {w | ‖w - (S v₀).1‖ * (S2DegLin.s2SupK C.hu C.A C.hA + 1) < ε}
    with hG'
  have hG'o : IsOpen G' := hSc'.isOpen_inter_preimage hG
    (isOpen_lt ((continuous_id.sub continuous_const).norm.mul continuous_const) continuous_const)
  have hv₀' : v₀ ∈ G' := ⟨hv₀, by
    change ‖(S v₀).1 - (S v₀).1‖ * _ < ε
    rw [sub_self, norm_zero, zero_mul]; exact hε⟩
  have hG'G : G' ⊆ G := inter_subset_left
  have hdG : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hS' : IsScSmooth (E := parDom V W) (F := blocks C.A C.δ C.h0 C.hmono) G'
      fun v => (S v).1 :=
    (p1ncbIncl _).isScSmooth (isScDomain_univ _) |>.comp hdG (isScDomain_univ _)
      (hS.of_subset hdG hG'G) (mapsTo_univ _ _)
  have hm : IsScSmooth (E := parDom V W) (F := p1hsCX C.A 1 C.δ C.h0 C.hmono) G'
      fun v => (l₀, (S v).1) := by
    have h1 : IsScSmooth (E := parDom V W) (F := ScBanach.const (Fin 1 → ℝ)) G' fun _ => l₀ :=
      UntamedCorner.isScSmooth_const hdG ((ScScale.mem_smooth_iff _).2
        fun m => ⟨l₀, by rw [ScBanach.const_toBase]⟩)
    exact h1.scPair hdG hS'
  refine ⟨G', hG'o, hv₀', hG'G,
    fun v => (P 0).comp ((R 0).comp ((R₂ 0).comp
      ((p1hsC_clm k C.hu C.hA GS C.δ C.h0 C.hmono
        ((l₀, (S v).1) : (p1hsCX C.A 1 C.δ C.h0 C.hmono) 0)).comp
        ((I₂ 0).comp ((I 0).comp (p1ncbIncl hF 0)))))), ?_, ?_⟩
  · exact P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.comp hG'o (P1BvFib.op hG'o R)
      (P1BvFib.comp hG'o (P1BvFib.op hG'o R₂) (P1BvFib.comp hG'o (p1hsFib_coef hG'o hm)
        (P1BvFib.comp hG'o (P1BvFib.op hG'o I₂)
          (P1BvFib.comp hG'o (P1BvFib.op hG'o I) (P1BvFib.op hG'o (p1ncbIncl hF)))))))
  intro v hv η η' hcη hrη he ζ hanti w hw
  have hcf := hcoef l₀ η (by rw [sub_self, norm_zero]; exact hε)
    fun i p hp => p1hs_near hcη hc₀ hrη hr₀ hv.2 i hp
  have f1 := hI₂ _ _ (hI _ _ hw)
  have f2 := p1hs_coef_rep (hu := C.hu) (hA := C.hA) (G := GS) hrη l₀
    (L := fun y : S2 => p1hsN (C.u y) (C'.u y) (ncM_localAddition.ex ⟨C.u y, η y⟩)) hcf f1
  have f3 := hR _ _ (hR₂ _ _ f2)
  have e : p1bvMl (fun y => retrD (C'.u y)) (p1bvMl (fun y : S2 =>
      p1hsN (C.u y) (C'.u y) (ncM_localAddition.ex ⟨C.u y, η y⟩))
        (p1bvMl (fun y => incD (C.u y)) (p1ollRd C.u η ζ))) = p1ollRd C'.u η' ζ := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun x => ?_
    change retrD (C'.u y) (p1hsN (C.u y) (C'.u y) (ncM_localAddition.ex ⟨C.u y, η y⟩)
      (incD (C.u y) (Ring.inverse (ncM_localAddition.transport jStd (C.u y) (η y)) (ζ y x)))) =
        Ring.inverse (ncM_localAddition.transport jStd (C'.u y) (η' y)) (ζ y x)
    rw [p1hsN_incD (he y), retrD_incD, p1oll_tr_inv]
  replace f3 := (congrArg (fun r => IsFormRep (A := C'.A) (δ := C'.δ) (h0 := C'.h0)
    (hmono := C'.hmono) r _) e).mp f3
  have hmem := formsSub_le jStd C'.A C'.δ C'.h0 C'.hmono ⟨_, hanti, f3⟩
  exact (congrArg (fun r => IsFormRep (A := C'.A) (δ := C'.δ) (h0 := C'.h0) (hmono := C'.hmono)
    (p1ollRd C'.u η' ζ) r) (congrArg Subtype.val (hP _ hmem))).mpr f3

end Change

end GWMemoir
