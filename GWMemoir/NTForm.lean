import GWMemoir.NTFormOp

/-!
# The linearized Cauchy–Riemann operator along the centre of a nodal chart on a tree, in the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Proposition 4.23 (p. 118) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at
a normalized centre `c : NTCentre T` on a tree of round spheres with the data `C : NTChart T c`;
the generalization of `GWMemoir.P1NCKDisc` §§1–2, `GWMemoir.P1NCOForm` §4 and
`GWMemoir.P1NCOOp` §2 from `twoSpheres` to trees.

## Main results

* `nt_rd_hasFDerivAt`, **`nt_row_eq`**: the expression of the disc row `(i, d, k)` of `ntOp` is
  `e_k*(ntTwAt c.fold (c.fold z_i) z_i η (z_i(p)) e_d)`, the twisted derivative of the reading
  of `η` in the disc `i`;
* **`ntForm_disc`**: `formAt c.fold z_i (ntForm c η) (z_i(p)) = ½ ntTwAt …` on the discs;
* **`ntForm_neck`**: on the necks `ntForm c η = χ Γ ∘ ½ (dζ + J₀ dζ j)`, `ζ = χ Γ⁻¹ η`;
* **`ntForm_isFormRep`**: for a continuous section `η` along `c.fold` with blocks `v`,
  `ntOp C N 0 v` is the tuple of representatives of `ntForm c η`;
* **`ntOp_mem_fibre`**: `ntOp` maps `H^{3,δ₀}_c(c*TS²)` into the fibre at `c.fold`;
* **`ntDN C N`**, **`ntD C`**: `D' : E_c → F_c`, `ntD C : ScOperator (ntEuSc C) (ntFib C)` (with
  the data `ntLD C`); `ntDN_coe`, **`ntDN_rep`**: on level `0` the value at the blocks of a
  section `η` is the tuple of representatives of `ntForm c η`;
* **`nt_exists_D_sphTree2`**, **`nt_exists_D_chain3`**: the operator at the chart data of
  `nt_exists_dense_sphTree2` and `nt_exists_dense_chain3`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "χ₄" => ntSumCut T (21 / 25) (43 / 50)

/-! ## 1. The disc rows as a twisted derivative -/

section Disc

lemma nt_cU_eq (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2)) (η : Section E2 T.X)
    (p : ℝ × ℝ) :
    cU C.ntAtlas i k η p =
      crd k (ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) η
        (T.X.place (C.A.center i) (C.A.ε i) p)) := rfl

/-- The reading is rebuilt from the disc coordinates. -/
lemma nt_rd_eq_sum (i : Fin C.A.nd) (η : Section E2 T.X) (x : E2) :
    ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) η x =
      ∑ k, cU C.ntAtlas i k η (placeInv (X := T.X) (C.A.center i) (C.A.ε i) x) •
        Module.finBasis ℝ E2 k := by
  simp only [nt_cU_eq, place_placeInv _ (C.A.ε_pos i).ne']
  conv_lhs => rw [← (Module.finBasis ℝ E2).sum_repr
    (ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) η x)]
  rfl

/-- **The derivative of the reading from the disc coordinates.** -/
theorem nt_rd_hasFDerivAt (i : Fin C.A.nd) (η : Section E2 T.X) {p : ℝ × ℝ}
    (hd : ∀ k, DifferentiableAt ℝ (cU C.ntAtlas i k η) p) :
    DifferentiableAt ℝ (ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) η)
        (T.X.place (C.A.center i) (C.A.ε i) p) ∧
      ∀ d : Fin 2, fderiv ℝ (ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) η)
        (T.X.place (C.A.center i) (C.A.ε i) p) (EuclideanSpace.single d 1) =
          (C.A.ε i)⁻¹ • ∑ k, fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d) •
            Module.finBasis ℝ E2 k := by
  have hε : C.A.ε i ≠ 0 := (C.A.ε_pos i).ne'
  set z := C.A.center i
  set ε := C.A.ε i
  set x := T.X.place z ε p
  set F := ntRd c.fold (c.fold z) z η with hF
  set g : ℝ × ℝ → E2 := fun p' => ∑ k, cU C.ntAtlas i k η p' • Module.finBasis ℝ E2 k
  have hpx : placeInv (X := T.X) z ε x = p := placeInv_place z hε p
  have hgd : DifferentiableAt ℝ g p :=
    DifferentiableAt.fun_sum fun k _ => (hd k).smul_const _
  have he : F = g ∘ placeInv (X := T.X) z ε := funext (nt_rd_eq_sum C i η)
  have hpi : DifferentiableAt ℝ (placeInv (X := T.X) z ε) x :=
    (contDiff_placeInv (X := T.X) z ε).differentiable (by simp) x
  have hdiff : DifferentiableAt ℝ F x := by
    rw [he]; exact (hpx ▸ hgd).comp x hpi
  refine ⟨hdiff, fun d => ?_⟩
  have hcp : F ∘ T.X.place z ε = g := by
    funext p'; simp only [Function.comp_apply, he, placeInv_place z hε p']
  have h1 : fderiv ℝ (F ∘ T.X.place z ε) p (dir2 d) =
      ε • fderiv ℝ F x (EuclideanSpace.single d 1) := by
    rw [fderiv_comp p hdiff (hasFDerivAt_place z ε p).differentiableAt,
      ContinuousLinearMap.comp_apply, fderiv_place_dir, map_smul]
  have h2 : fderiv ℝ g p (dir2 d) = ∑ k, fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d) •
      Module.finBasis ℝ E2 k := by
    have : HasFDerivAt g
        (∑ k, (fderiv ℝ (cU C.ntAtlas i k η) p).smulRight (Module.finBasis ℝ E2 k)) p :=
      HasFDerivAt.fun_sum fun k _ => (hd k).hasFDerivAt.smul_const _
    rw [this.fderiv, _root_.sum_apply]
    rfl
  rw [hcp, h2] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hε, one_smul]

lemma nt_chart_discPt (i : Fin C.A.nd) (p : ℝ × ℝ) :
    extChartAt 𝓘(ℝ, E2) (C.A.center i) (T.X.discPt (C.A.center i) (C.A.ε i) p) =
      T.X.place (C.A.center i) (C.A.ε i) p :=
  extChartAt_discPt T.chartsOnto _ _ p

/-- **The expression of the disc row `(i, d, k)` is `e_k*(ntTwAt … e_d)`** on the closed
disc. -/
theorem nt_row_eq (i : Fin C.A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2))
    (η : Section E2 T.X) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (hd : ∀ k, DifferentiableAt ℝ (cU C.ntAtlas i k η) p) :
    (C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
          ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1)) =
      crd k (ntTwAt c.fold (c.fold (C.A.center i)) (C.A.center i) η
        (T.X.discPt (C.A.center i) (C.A.ε i) p) (EuclideanSpace.single d 1)) := by
  set L := fderiv ℝ (ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) η)
    (T.X.place (C.A.center i) (C.A.ε i) p) with hLdef
  have hL : ∀ (d' : Fin 2) (k' : Fin (Module.finrank ℝ E2)),
      crd k' (L (EuclideanSpace.single d' 1)) =
        (C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i k' η) p (dir2 d') := by
    intro d' k'
    rw [hLdef, (nt_rd_hasFDerivAt C i η hd).2 d', map_smul, smul_eq_mul]
    congr 1
    simp only [Module.Basis.coord_apply, Module.Basis.repr_sum_self]
  set w : E2 := jMat (C.A.center i) (T.X.discPt (C.A.center i) (C.A.ε i) p)
    (EuclideanSpace.single d 1) with hw
  have hLw : ∀ k', crd k' (L w) =
      ∑ d' : Fin 2, w d' * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i k' η) p (dir2 d')) := by
    intro k'
    have := sum_fin2_coord w ((crdL k').comp L)
    simp only [ContinuousLinearMap.comp_apply, crdL_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun d' _ => by rw [hL]
  have e : ntTwAt c.fold (c.fold (C.A.center i)) (C.A.center i) η
      (T.X.discPt (C.A.center i) (C.A.ε i) p) (EuclideanSpace.single d 1) =
      L (EuclideanSpace.single d 1) + ntJd C i (L w) := by
    unfold ntTwAt
    rw [nt_chart_discPt C i p]
    rfl
  rw [e, map_add, hL, ← sum_Jc]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [hLw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  simp only [ntPCoef, aP, chiP_eq_one hp, one_mul]
  rw [← hw]
  ring

/-- **The form in the chart of a disc**:
`formAt c.fold z_i (ntForm c η) (z_i(p)) = ½ ntTwAt c.fold (c.fold z_i) z_i η (z_i(p))` on
`r² ≤ 3/16`. -/
theorem ntForm_disc (η : Section E2 T.X) (i : Fin C.A.nd) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16) :
    formAt c.fold (C.A.center i) (ntForm c η) (T.X.discPt (C.A.center i) (C.A.ε i) p) =
      (1 / 2 : ℝ) • ntTwAt c.fold (c.fold (C.A.center i)) (C.A.center i) η
        (T.X.discPt (C.A.center i) (C.A.ε i) p) :=
  ntForm_formAt c η (discPt_mem_source T.chartsOnto _ _ p) (C.hdisc i p hp)

end Disc

/-! ## 2. The necks -/

/-- `χ = ∑ⱼ χ₄ⱼ` is `1` near the points of the necks. -/
lemma nt_chi4_eventually_one (j : Fin C.A.nn) {p : ℝ × ℝ} (hp : C.A.s0 j ≤ p.1) :
    ∀ᶠ y in 𝓝 (T.X.polar (C.A.hol j) p), χ₄ y = 1 := by
  obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
  obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j hvb p hp
  have h := ntKap_eventually_zero (hvb ▸ C.node_nodal j) (by linarith : 43 / 50 < ntHt vb.2 z)
  rw [hz]
  filter_upwards [h] with y hy
  have := ntKap_add (T := T) y
  rw [hy] at this
  simpa using this

/-- **The form at the points of the necks**: `ntForm c η = χ Γ ∘ ½ (dζ + J₀ dζ j)`,
`ζ = χ Γ⁻¹ η`. -/
theorem ntForm_neck (η : Section E2 T.X) (j : Fin C.A.nn) {p : ℝ × ℝ} (hp : C.A.s0 j ≤ p.1) :
    ntForm c η (T.X.polar (C.A.hol j) p) =
      ntUpF c χ₄ (projF p1ncJ0 (dForm (ntDown c χ₄ η))) (T.X.polar (C.A.hol j) p) :=
  ntForm_up c η (nt_chi4_eventually_one C j hp) (C.fold_polar j p hp)

/-! ## 3. The representatives -/

section Rep

variable (N : NTLData C) {η : Section E2 T.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0}

lemma nt_formDiscRep_eq (ξ : Form E2 T.X) (i : Fin C.A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    formDiscRep C.ntAtlas i d k ξ p = discCut p * crd k (formAt c.fold (C.A.center i) ξ
      (T.X.discPt (C.A.center i) (C.A.ε i) p) (EuclideanSpace.single d 1)) := rfl

lemma nt_fDiscBlock_eq (w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) (i : Fin C.A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    fDiscBlock (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) w i d k =
      w.1 (i, d, k) := rfl

/-- Two forms equal on the points `s > s₀` of a neck have the same neck representatives. -/
lemma nt_formNeckRep_congr {ξ ξ' : Form E2 T.X} (j : Fin C.A.nn)
    (h : ∀ p : ℝ × ℝ, C.A.s0 j < p.1 →
      ξ (T.X.polar (C.A.hol j) p) = ξ' (T.X.polar (C.A.hol j) p))
    (k : Fin (Module.finrank ℝ E2)) :
    formNeckRep C.ntAtlas j k ξ = formNeckRep C.ntAtlas j k ξ' := by
  funext p
  by_cases hp : C.A.s0 j < p.1
  · change Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (c.fold (T.X.polar (C.A.hol j) p)) (c.fold (C.A.node j))
        (c.fold (T.X.polar (C.A.hol j) p))
        (ξ (T.X.polar (C.A.hol j) p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0)))) =
      Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (c.fold (T.X.polar (C.A.hol j) p)) (c.fold (C.A.node j))
        (c.fold (T.X.polar (C.A.hol j) p))
        (ξ' (T.X.polar (C.A.hol j) p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0))))
    rw [h p hp]
  · have h0' : Real.smoothTransition (p.1 - C.A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - C.A.s0 j) * _ = Real.smoothTransition (p.1 - C.A.s0 j) * _
    rw [h0', zero_mul, zero_mul]

/-- **The rows of `ntOp` are the representatives of one form**: for a continuous section `η`
along `c.fold` with blocks `v`, `ntOp C N 0 v` is the tuple of representatives of
`ntForm c η` in the atlas at `c.fold`. -/
theorem ntForm_isFormRep (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntForm c η)
      (ntOp C N 0 v) := by
  refine ⟨fun (i : Fin C.A.nd) d k => ?_, fun (j : Fin C.A.nn) k => ?_⟩
  · filter_upwards [ntOp_disc_rep C N hc hr i d k, ae_disc_or_ext] with p h1 hp
    rw [nt_formDiscRep_eq C (ntForm c η), nt_fDiscBlock_eq C, h1]
    rcases hp.2 with hpD | hpE
    · have hcl := discD_sub_closedDisc hpD
      rw [ntForm_disc C η i (closedDisc_sub_KP hcl)]
      have hrow := nt_row_eq C i d k η hcl fun k =>
        ((exists_discC1U T.chartsOnto c.contMDiff_fold (nt_discsInCharts C) C.δ C.h0 C.hmono
          hc hr i k).some.cU_deriv hpD).1
      have hcr : crd k (((1 / 2 : ℝ) • ntTwAt c.fold (c.fold (C.A.center i)) (C.A.center i) η
          (T.X.discPt (C.A.center i) (C.A.ε i) p)) (EuclideanSpace.single d 1)) =
          (1 / 2 : ℝ) * crd k (ntTwAt c.fold (c.fold (C.A.center i)) (C.A.center i) η
            (T.X.discPt (C.A.center i) (C.A.ε i) p) (EuclideanSpace.single d 1)) := by
        rw [smul_apply, ← crdL_apply, map_smul, smul_eq_mul, crdL_apply]
      have hs : ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
          (discCut p * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1))) =
          discCut p * ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
            ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hcr, ← hrow, hs]
      ring
    · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
      simp [h0']
  · refine (ntOp_neck_rep C N hc hr j k).trans (EventuallyEq.of_eq ?_)
    rw [← ntUpF_formNeckRep C (ntSum4_for C) (projF p1ncJ0 (dForm (ntDown c χ₄ η)))
      (S := fun _ => True) trivial k]
    exact nt_formNeckRep_congr C j (fun p hp => (ntForm_neck C η j hp.le).symm) k

/-- **`ntOp` maps `H^{3,δ₀}_c(c*TS²)` into the fibre at `c.fold`.** -/
theorem ntOp_mem_fibre (hv : v ∈ ntFu C) :
    ntOp C N 0 v ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := by
  obtain ⟨η, hc, -, hr⟩ := (mem_ntFu_iff C).1 hv
  exact formsSub_le jStd C.ntAtlas C.δ C.h0 C.hmono
    ⟨ntForm c η, ntForm_anti c η, ntForm_isFormRep C N hc hr⟩

end Rep

/-! ## 4. The operator with values in the fibre -/

section Fibre

variable (N : NTLData C)

/-- **The linearized Cauchy–Riemann operator along `c.fold` with values in the fibre**: the
sc-operator `D' : E_c → F_c`, on level `m` from the sections of class `(3 + m, δ_m)` vanishing at
the stabilization points to the anti-linear forms of class `(2 + m, δ_m)`. -/
def ntDN : ScOperator (ntEuSc C) (ntFib C) :=
  (ntDB C N).restrict (nt_isScSubspace_Eu C) (nt_formsDense C)
    fun _ hx => ntOp_mem_fibre C N (ntEu_le C hx)

/-- The values of `D'` are the values of `ntOp`. -/
lemma ntDN_coe (k : ℕ) (x : (ntEuSc C) k) :
    ((ntDN C N k x).1 : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) k) = ntOp C N k x.1 := rfl

/-- **On level `0`, `D'` maps the blocks of a section `η` to the representatives of
`ntForm c η`.** -/
theorem ntDN_rep (x : (ntEuSc C) 0) {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntForm c η)
      (ntDN C N 0 x).1 :=
  ntForm_isFormRep C N hc hr

/-- The values of `D'` on level `k` are the tuples of representatives of anti-linear forms along
`c.fold`, in the blocks of level `k`. -/
theorem ntDN_mem (k : ℕ) (x : (ntEuSc C) k) :
    ∃ ξ : Form E2 T.X, IsAntiOff jStd T.X c.fold ξ ∧
      IsFormRep ξ ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).toBase k (ntOp C N k x.1)) :=
  (ntFib_mem_iff C k _).1 (ntDN C N k x).2

/-- The data of the operator chosen for `C`. -/
def ntLD : NTLData C := Classical.choice (nt_nonempty_ldata C)

/-- **`D' = ntD C : E_c → F_c`**, with the data `ntLD C`. -/
abbrev ntD : ScOperator (ntEuSc C) (ntFib C) := ntDN C (ntLD C)

end Fibre

/-! ## 5. Witnesses -/

/-- **Witness on `sphTree2`** at the centre `ntCentre2` (`= p1NFold`) with the stabilization
point `inl e₁`: chart data with the weights `nodeWeights` and the operator `ntD C`, which maps the
blocks of every section of `E_c` to the representatives of its form `ntForm`. -/
theorem nt_exists_D_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.δ = nodeWeights ∧
      (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      ∀ (x : (ntEuSc C) 0) (η : Section E2 sphTree2.X), IsContSection ntCentre2.fold η →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (ntForm ntCentre2 η) (ntD C 0 x).1 := by
  obtain ⟨C, hδ, hσ, -⟩ := nt_exists_dense_sphTree2
  exact ⟨C, hδ, hσ, fun x η hc hr => ntDN_rep C (ntLD C) x hc hr⟩

/-- **Witness on `chain3`** at the centre `ntCentre3` (the identity on the first sphere) with the
stabilization points `e₀, e₁` of the first sphere. -/
theorem nt_exists_D_chain3 :
    ∃ C : NTChart chain3 ntCentre3, C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      ∀ (x : (ntEuSc C) 0) (η : Section E2 chain3.X), IsContSection ntCentre3.fold η →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (ntForm ntCentre3 η) (ntD C 0 x).1 := by
  obtain ⟨C, hδ, hσ, -⟩ := nt_exists_dense_chain3
  exact ⟨C, hδ, hσ, fun x η hc hr => ntDN_rep C (ntLD C) x hc hr⟩

end GWMemoir
