import GWMemoir.P1BunT28

/-!
# Coefficients from locally smooth functions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (pp. 101–121): the
multiplication of forms by functions of the parameters, the point and the value of a section, for
functions which are defined and smooth only near the values of a given section.

The coefficients `P1Bu1Coef` of `GWMemoir.P1BunT17` are smooth on the whole Euclidean space.  Let
`f_i(p, λ, c)`, with values in `E' →L E''`, be smooth on open sets `Ω_i` containing the compact sets
`{(p, λ₀, c̃_i ξ₀(p)) : p ∈ closedDisc}`, `λ₀ ≠ 0`.

* **`p1bv_exists_coef`**: there are coefficients `g` which are the entries of `f_i(p, λ, c)` for
  `λ` near `λ₀` and `c` near `c̃_i ξ₀(p)`;
* `p1bv_near`: `c̃_i ξ(p)` is near `c̃_i ξ₀(p)` when the representative of `ξ` is near that of
  `ξ₀`;
* `p1bv_coef_rows`: the rows of the product;
* **`p1bv_coef_rep_id`**, **`p1bv_coef_rep_cst`**: the product represents `y ↦ L(y) ∘ ζ(y)`, for
  `L(y) : E' → T_y S²`, `ζ` with values in `E'`, and for `L(y) : T_y S² → E''`, `ζ` along the
  identity.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Coef

variable {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  {A : SectionAtlas (E := E2) sphere3 ncMU} {d : ℕ}

/-- The space of the arguments `(p, λ, c)`. -/
abbrev P1BvArg (d : ℕ) : Type := (ℝ × ℝ) × (Fin d → ℝ) × E2

/-- The arguments `(p, λ, c)` from their coordinates. -/
def p1bvConv (d : ℕ) (q : Fin 2 ⊕ Fin d ⊕ Fin (Module.finrank ℝ E2) → ℝ) : P1BvArg d :=
  ((q (Sum.inl 0), q (Sum.inl 1)), fun j => q (Sum.inr (Sum.inl j)),
    ∑ l, q (Sum.inr (Sum.inr l)) • Module.finBasis ℝ E2 l)

lemma contDiff_p1bvConv : ContDiff ℝ ∞ (p1bvConv d) := by
  unfold p1bvConv
  fun_prop

lemma p1bvConv_zero : p1bvConv d 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change ∑ l, (0 : ℝ) • Module.finBasis ℝ E2 l = 0
  simp only [zero_smul, Finset.sum_const_zero]

/-- The coordinates of `(p, λ, c)`. -/
def p1bvCoord (p : ℝ × ℝ) (lam : Fin d → ℝ) (c : E2) :
    Fin 2 ⊕ Fin d ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
  Sum.elim (fun m => s2aPt m p) (Sum.elim lam fun l => crd l c)

lemma p1bvConv_coord {p : ℝ × ℝ} (hp : p ∈ closedDisc) (lam : Fin d → ℝ) (c : E2) :
    p1bvConv d (p1bvCoord p lam c) = (p, lam, c) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl ?_)
  · change s2aPt 0 p = p.1
    simp [s2aPt, chiP_eq_one hp]
  · change s2aPt 1 p = p.2
    simp [s2aPt, chiP_eq_one hp]
  · exact (Module.finBasis ℝ E2).sum_repr c

/-- The reading `c̃_i ξ(p)` of a section in the disc `i`. -/
def p1bvRd (A : SectionAtlas (E := E2) sphere3 ncMU) (ξ : Section E2 sphere3) (i : Fin A.nd)
    (p : ℝ × ℝ) : E2 := s2C (A.center i) ξ (sphere3.place (A.center i) (A.ε i) p)

lemma continuousOn_p1bvRd (hA : DiscsInCharts A) {ξ : Section E2 sphere3}
    (hc : IsContSection ncMU ξ) (i : Fin A.nd) : ContinuousOn (p1bvRd A ξ i) closedDisc := by
  have h : ∀ p, p1bvRd A ξ i p = ∑ k, cU A i k ξ p • Module.finBasis ℝ E2 k := fun p =>
    ((Module.finBasis ℝ E2).sum_repr _).symm
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  rw [show p1bvRd A ξ i = fun p => ∑ k, cU A i k ξ p • Module.finBasis ℝ E2 k from funext h]
  exact tendsto_finsetSum _ fun k _ => (continuousAt_cU sphere3_chartsOnto contMDiff_ncMU hA hc i k
    (closedDisc_sub_KP hp)).smul continuousAt_const

/-- **Coefficients from locally smooth functions.** -/
theorem p1bv_exists_coef (hA : DiscsInCharts A) {ξ₀ : Section E2 sphere3}
    (hc : IsContSection ncMU ξ₀) {lam₀ : Fin d → ℝ} (h0 : lam₀ ≠ 0)
    {f : Fin A.nd → P1BvArg d → E' →L[ℝ] E''} {Ω : Fin A.nd → Set (P1BvArg d)}
    (hΩ : ∀ i, IsOpen (Ω i)) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ω i))
    (hK : ∀ i, ∀ p ∈ closedDisc, (p, lam₀, p1bvRd A ξ₀ i p) ∈ Ω i) :
    ∃ (g : P1Bu1Coef A d (Module.finrank ℝ E'') (Module.finrank ℝ E')) (ε : ℝ), 0 < ε ∧
      ∀ i, ∀ p ∈ closedDisc, ∀ (lam : Fin d → ℝ) (c : E2), ‖lam - lam₀‖ < ε →
        ‖c - p1bvRd A ξ₀ i p‖ < ε → (p, lam, c) ∈ Ω i ∧
          ∀ k l, g.g i k l (p1bvCoord p lam c) =
            crd k (f i (p, lam, c) (Module.finBasis ℝ E' l)) := by
  -- the compact sets and the cut-offs
  let K : Fin A.nd → Set (P1BvArg d) := fun i =>
    (fun p => (p, lam₀, p1bvRd A ξ₀ i p)) '' closedDisc
  have hKc : ∀ i, IsCompact (K i) := fun i => isCompact_closedDisc.image_of_continuousOn
    (continuousOn_id.prodMk (continuousOn_const.prodMk (continuousOn_p1bvRd hA hc i)))
  let Ω' : Fin A.nd → Set (P1BvArg d) := fun i => Ω i ∩ {(0 : P1BvArg d)}ᶜ
  have hΩ' : ∀ i, IsOpen (Ω' i) := fun i => (hΩ i).inter isOpen_compl_singleton
  have hKΩ : ∀ i, K i ⊆ Ω' i := by
    rintro i _ ⟨p, hp, rfl⟩
    exact ⟨hK i p hp, fun h => h0 (congrArg (fun q : P1BvArg d => q.2.1) h)⟩
  have hex : ∀ i, ∃ χ : P1BvArg d → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, x ∉ Ω' i → χ =ᶠ[𝓝 x] 0) ∧
      ∃ O : Set (P1BvArg d), IsOpen O ∧ K i ⊆ O ∧ O ⊆ Ω' i ∧ ∀ x ∈ O, χ x = 1 := by
    intro i
    obtain ⟨χ, h0', h1', -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, P1BvArg d)
      (n := ⊤) (hΩ' i).isClosed_compl (hKc i).isClosed (disjoint_compl_left_iff_subset.2 (hKΩ i))
    obtain ⟨O, hO, hKO, hO1⟩ := eventually_nhdsSet_iff_exists.1 h1'
    refine ⟨χ, contMDiff_iff_contDiff.1 χ.contMDiff, fun x hx => ?_, O ∩ Ω' i,
      hO.inter (hΩ' i), subset_inter hKO (hKΩ i), inter_subset_right, fun x hx => hO1 x hx.1⟩
    exact Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) h0'
  choose χ hχ hχ0 O hOo hKO hOΩ hχ1 using hex
  have hsm : ∀ i k l, ContDiff ℝ ∞ fun x => χ i x * crd k (f i x (Module.finBasis ℝ E' l)) := by
    intro i k l
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω' i
    · have h1 : ContDiffAt ℝ ∞ (f i) x := (hf i).contDiffAt ((hΩ i).mem_nhds hx.1)
      exact (hχ i).contDiffAt.mul
        ((contDiff_crd k).contDiffAt.comp x (h1.clm_apply contDiffAt_const))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 i x hx] with y hy
      rw [hy]
      exact zero_mul _
  have hthick : ∀ i, ∃ ε > 0, Metric.thickening ε (K i) ⊆ O i := fun i =>
    (hKc i).exists_thickening_subset_open (hOo i) (hKO i)
  choose e he hesub using hthick
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε ∈ Ioi (0 : ℝ) ∧ ∀ i, ε < e i := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ ∀ i, ε < e i :=
      (eventually_mem_nhdsWithin).and (eventually_all.2 fun i =>
        (eventually_lt_nhds (he i)).filter_mono nhdsWithin_le_nhds)
    exact h.exists
  refine ⟨⟨fun i k l q => χ i (p1bvConv d q) * crd k (f i (p1bvConv d q) (Module.finBasis ℝ E' l)),
    fun i k l => (hsm i k l).comp contDiff_p1bvConv, fun i k l => ?_⟩, ε, hε.1,
    fun i p hp lam c hlam hcc => ?_⟩
  · have h : χ i (0 : P1BvArg d) = 0 := (hχ0 i 0 fun h => h.2 rfl).self_of_nhds
    rw [p1bvConv_zero, h, zero_mul]
  · have hm : (p, lam, c) ∈ O i := by
      refine hesub i (Metric.mem_thickening_iff.2 ⟨_, ⟨p, hp, rfl⟩, ?_⟩)
      refine lt_of_le_of_lt ?_ (hε.2 i)
      rw [dist_eq_norm]
      refine max_le ?_ (max_le hlam.le hcc.le)
      change ‖p - p‖ ≤ ε
      rw [sub_self, norm_zero]
      exact le_of_lt hε.1
    refine ⟨(hOΩ i hm).1, fun k l => ?_⟩
    change χ i (p1bvConv d (p1bvCoord p lam c)) *
      crd k (f i (p1bvConv d (p1bvCoord p lam c)) (Module.finBasis ℝ E' l)) = _
    rw [p1bvConv_coord hp, hχ1 i _ hm, one_mul]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The readings depend continuously on the representative.** -/
theorem p1bv_near {ξ ξ₀ : Section E2 sphere3} (hc : IsContSection ncMU ξ)
    (hc₀ : IsContSection ncMU ξ₀) {v v₀ : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v)
    (hr₀ : IsRep ξ₀ v₀) {ε : ℝ} (hv : ‖v - v₀‖ * (s2SupK A + 1) < ε) (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ closedDisc) : ‖p1bvRd A ξ i p - p1bvRd A ξ₀ i p‖ < ε := by
  have hK := s2SupK_nonneg A
  have h1 := s2_sup_bound (IsContSection.add hc (IsContSection.smul hc₀ (-1)))
    (IsRep.add hr (IsRep.smul hr₀ (-1))) i (closedDisc_sub_KP hp)
  have e : s2C (A.center i) (ξ + (-1 : ℝ) • ξ₀) (sphere3.place (A.center i) (A.ε i) p) =
      p1bvRd A ξ i p - p1bvRd A ξ₀ i p := by
    refine (map_add (tangentCoordChange 𝓘(ℝ, E2) _ _ _) _ _).trans ?_
    refine (congrArg (_ + ·) (map_smul (tangentCoordChange 𝓘(ℝ, E2) _ _ _) (-1 : ℝ) _)).trans ?_
    rw [neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [e, neg_one_smul, ← sub_eq_add_neg] at h1
  refine h1.trans_lt (lt_of_le_of_lt ?_ hv)
  nlinarith [norm_nonneg (v - v₀)]

variable {g : P1Bu1Coef A d (Module.finrank ℝ E'') (Module.finrank ℝ E')}
  {hA : DiscsInCharts A} {G : GlueData A}

local notation "ΛX" => p1buCX A d δ h0 hmono
local notation "FI" => fibreBlocks (p1nsCst E' A) δ h0 hmono

/-- **The rows of the product.** -/
theorem p1bv_coef_rows {ξ : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v)
    (lam : Fin d → ℝ) {T : Fin A.nd → ℝ × ℝ → E' →L[ℝ] E''}
    (hT : ∀ i, ∀ p ∈ closedDisc, ∀ k l, g.g i k l (p1bvCoord p lam (p1bvRd A ξ i p)) =
      crd k (T i p (Module.finBasis ℝ E' l)))
    {w : (FI) 0} {z : Fin A.nd → Fin 2 → ℝ × ℝ → E'}
    (hw : ∀ i e l, (H.val (w.1 (i, e, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * crd l (z i e p))
    (i : Fin A.nd) (e : Fin 2) (k : Fin (Module.finrank ℝ E'')) :
    (H.val ((p1buC_clm g hA G δ h0 hmono (((lam, v) : (ΛX) 0)) w).1 (i, e, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun p => discCut p * crd k (T i p (z i e p)) := by
  have h := p1buC_blk_pt (g := g) (hA := hA) (G := G) hr lam hw i e k
  rw [p1buC_clm_apply]
  refine h.trans (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ closedDisc
  · change discCut p * _ = discCut p * _
    congr 1
    rw [← p1bta_sum_crd (T i p) k (z i e p)]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact hT i p hp k l
  · change discCut p * _ = discCut p * _
    rw [discCut_eq_zero hp, zero_mul, zero_mul]

/-- **The product represents `y ↦ L(y) ∘ ζ(y)`**, `L(y) : E' → T_y S²`, along the identity. -/
theorem p1bv_coef_rep_id {g : P1Bu1Coef A d (Module.finrank ℝ E2) (Module.finrank ℝ E')}
    {ξ : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v)
    (lam : Fin d → ℝ) {L : S2 → E' →L[ℝ] E2}
    (hT : ∀ i, ∀ p ∈ closedDisc, ∀ k l, g.g i k l (p1bvCoord p lam (p1bvRd A ξ i p)) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p : S2) (A.center i)
        (sphere3.discPt (A.center i) (A.ε i) p : S2)
        (L (sphere3.discPt (A.center i) (A.ε i) p) (Module.finBasis ℝ E' l))))
    {ζ : Form E' sphere3} {w : (FI) 0} (hw : IsFormRep (A := p1nsCst E' A) ζ w) :
    IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun y : S2 => (L y).comp (ζ y) : Form E2 sphere3)
      (p1buC_clm g hA G δ h0 hmono (((lam, v) : (ΛX) 0)) w) := by
  refine ⟨fun i e k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  refine (p1bv_coef_rows (E'' := E2) (hA := hA) (G := G) hr lam
    (T := fun i p => (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p : S2)
      (A.center i) (sphere3.discPt (A.center i) (A.ε i) p : S2)).comp
        (L (sphere3.discPt (A.center i) (A.ε i) p)))
    (z := fun i e p => formAt (fun _ => (0 : E')) (A.center i) ζ
      (sphere3.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single e 1)) hT
    (fun i e l => hw.1 i e l) i e k).trans (Eventually.of_forall fun p => ?_)
  change discCut p * crd k _ = discCut p * crd k _
  rw [p1bt8_formAt_const (u := fun _ : sphere3.S => (0 : E')) (fun _ => rfl)]
  rfl

/-- **The product represents `y ↦ L(y) ∘ ζ(y)`**, `ζ` along the identity,
`L(y) : T_y S² → E''`. -/
theorem p1bv_coef_rep_cst {g : P1Bu1Coef A d (Module.finrank ℝ E'') (Module.finrank ℝ E2)}
    {ξ : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v)
    (lam : Fin d → ℝ) {L : S2 → E2 →L[ℝ] E''}
    (hT : ∀ i, ∀ p ∈ closedDisc, ∀ k l, g.g i k l (p1bvCoord p lam (p1bvRd A ξ i p)) =
      crd k (L (sphere3.discPt (A.center i) (A.ε i) p)
        (tangentCoordChange 𝓘(ℝ, E2) (A.center i) (sphere3.discPt (A.center i) (A.ε i) p : S2)
          (sphere3.discPt (A.center i) (A.ε i) p : S2) (Module.finBasis ℝ E2 l))))
    {ζ : Form E2 sphere3} {w : (fibreBlocks A δ h0 hmono) 0} (hw : IsFormRep (A := A) ζ w) :
    IsFormRep (A := p1nsCst E'' A) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun y : S2 => (L y).comp (ζ y) : Form E'' sphere3)
      (p1buC_clm (E' := E2) g hA G δ h0 hmono (((lam, v) : (ΛX) 0)) w) := by
  refine ⟨fun i e k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  refine (p1bv_coef_rows (E' := E2) (hA := hA) (G := G) hr lam
    (T := fun i p => (L (sphere3.discPt (A.center i) (A.ε i) p)).comp
      (tangentCoordChange 𝓘(ℝ, E2) (A.center i) (sphere3.discPt (A.center i) (A.ε i) p : S2)
          (sphere3.discPt (A.center i) (A.ε i) p : S2)))
    (z := fun i e p => formAt ncMU (A.center i) ζ
      (sphere3.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single e 1)) hT
    (fun i e l => hw.1 i e l) i e k).trans (Eventually.of_forall fun p => ?_)
  change discCut p * crd k _ = discCut p * crd k _
  refine congrArg (fun x => discCut p * crd k x) ?_
  refine Eq.trans ?_ (p1bt8_formAt_const (X := sphere3) (u := fun _ : sphere3.S => (0 : E''))
    (fun _ => rfl) (A.center i) _ _ _).symm
  exact congrArg (L (sphere3.discPt (A.center i) (A.ε i) p))
    (s2_tcc_inv (A.center i) _ (discPt_mem_source sphere3_chartsOnto _ _ p) _)

end Coef

end GWMemoir
