import GWMemoir.P1BunT10

/-!
# The transport `Γ(ex(u, η), u)⁻¹` on forms read in a chart of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1 (pp. 92–93) and
§4.3, for the fibre charts at the nodal maps of Section 4 (Theorem 1.12, the strong bundle
transitions; the hat gluing of forms is done on their readings in the chart at the nodal
value): on `sphere3`, at the centre `u = id`, with the radial local addition `ex` and an
almost complex structure `J` of `S²`.

Near the nodes the forms of a nodal chart are read in the chart of `S²` at a point `q₂`
(`e₂` for the charts of `ℙ¹`): a form `ζ` along a map `w` is given by its reading
`ζ̃(y) = Γ_{w(y) → q₂} ζ(y)`, with values in `ℝ²`, independent of `w`.  For `w = ex(u, η)` and a
cut-off `κ` of `S²` supported in the chart at `q₂`, the transport back of the form
`κ(w) Γ_{q₂ → w} ζ̃` to a form along `u` is

  `ζ̃ ↦ κ(w(y)) Γ(w(y), y)⁻¹ ∘ Γ_{q₂ → w(y)} ∘ ζ̃(y)`   (`p1btbForm`).

In the disc chart `i` at `z`, at `x = place p`, `c = c̃_i(x)`, its coefficient matrix is
`κ(ψ⁻¹ s2E(x, c)) · G(x, c) ∘ D(ψ_{q₂}⁻¹)(ψ_{q₂}(ψ⁻¹ s2E(x, c)))` with `G` the matrix of
`GWMemoir.P1BunT10`; cut off in `(p, c)` its entries are smooth functions vanishing at `0`
(`p1btbQ`), and the level maps of `GWMemoir.P1BunT10` apply.  Since `jStd` is constant in every
chart (`nt_reg_s2J_const`), the complex structure on the readings is one constant matrix
`J₀ = s2J jStd q₂ 0` (`p1btbJ0`), and the transport back intertwines `J₀` on the readings with
`j` on the forms along `u` (`p1btb_comm_J`).

## Main results

* `p1btbGq`, `p1btb_contDiffOn_Gq`, `p1btbG`, `contDiff_p1btbG`, `p1btbG_zero`, `p1btbG_eq`;
  `p1btbQ J A q₂ κ hκ : P1btaCoef A E2`;
* `p1btbForm` (the form-level map, with the cut-off `κ` built in), `p1btb_Gq_apply`,
  **`p1btb_isFormRep`** (no condition on `ζ̃`), **`p1btb_isFormRep_ball`**;
* complex structures: `p1btbJ0`, `p1btb_tcc_J`, **`p1btbForm_J`** (`J₀` on the readings goes
  to `j`), **`p1btb_comm_J`** (`p1btaF (p1btbQ …) (v, p1bt8Mul … J₀ 0 w)` is
  `p1bt9JOp A 0 (p1btaF (p1btbQ …) (v, w))` for `v` small and `w` a representative);
* anti-linearity: **`p1btb_form_mem`**, `p1btb_anti_of_J0`, **`p1btb_isAntiOff`**,
  **`p1btbF_mem_formsSub`**;
* witness: `p1btb_witness` (a cut-off `κ` supported in the chart at `q₂` with `κ(q₂) = 1`
  exists, `p1btb_exists_cut`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The coefficients -/

section Coef

variable (J : AlmostComplexStructure E2 S2) (q₂ : S2)

/-- **The transport back of a reading in the chart at `q₂`**, in the chart at `z`:
`G(x, c) ∘ D(ψ_{q₂}⁻¹)(ψ_{q₂}(ex))`, `ex = s2Ex z (x, c)`. -/
def p1btbGq (z : S2) (xc : E2 × E2) : E2 →L[ℝ] E2 :=
  (p1btaGm J z xc).comp (fderiv ℝ (chartInv q₂) (extChartAt 𝓘(ℝ, E2) q₂ (s2Ex z xc)))

/-- Where the local addition stays in the chart at `z`, the transport is invertible and the
point lies in the chart at `q₂`. -/
def p1btbDom (z : S2) : Set (E2 × E2) :=
  s2Good J z ∩ s2Ex z ⁻¹' (extChartAt 𝓘(ℝ, E2) q₂).source

lemma isOpen_p1btbDom (z : S2) : IsOpen (p1btbDom J q₂ z) :=
  isOpen_s2Good.inter ((isOpen_extChartAt_source q₂).preimage (contMDiff_s2Ex z).continuous)

theorem p1btb_contDiffOn_Gq (z : S2) : ContDiffOn ℝ ∞ (p1btbGq J q₂ z) (p1btbDom J q₂ z) := by
  have h3 : ContDiffOn ℝ ∞ (fun xc => extChartAt 𝓘(ℝ, E2) q₂ (s2Ex z xc))
      (s2Ex z ⁻¹' (extChartAt 𝓘(ℝ, E2) q₂).source) := by
    have h := (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := q₂)).comp
      (contMDiff_s2Ex z).contMDiffOn (s := s2Ex z ⁻¹' (extChartAt 𝓘(ℝ, E2) q₂).source)
      fun xc hxc => by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hxc
    exact contMDiffOn_iff_contDiffOn.1 h
  have h2 : ContDiffOn ℝ ∞ (fun xc => fderiv ℝ (chartInv q₂)
      (extChartAt 𝓘(ℝ, E2) q₂ (s2Ex z xc))) (p1btbDom J q₂ z) :=
    (((contDiff_chartInv q₂).fderiv_right (m := ∞) (by simp)).comp_contDiffOn h3).mono
      inter_subset_right
  exact ((p1bta_contDiffOn_Gm J z).mono inter_subset_left).clm_comp h2

variable (κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (z : S2) (ε ε₀ : ℝ)

/-- **The coefficient `(k, l)`**, cut off in the point, in `c` and by `κ` of the moved point:
`χ(p) bump(c) κ(ex) e_k*(G_q(place p, c) b_l)`. -/
def p1btbG (k l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * κ (s2Ex z (s2xc z ε y)) *
    crd k (p1btbGq J q₂ z (s2xc z ε y) (Module.finBasis ℝ E2 l))

lemma p1btbG_zero (k l) : p1btbG J q₂ κ z ε ε₀ k l 0 = 0 := by
  simp only [p1btbG, s2cut, s2pt_zero, chiP_zero, zero_mul]

lemma p1btb_contDiff_kap : ContDiff ℝ ∞ fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
    κ (s2Ex z (s2xc z ε y)) :=
  contMDiff_iff_contDiff.1 (κ.contMDiff.comp ((contMDiff_s2Ex z).comp
    (contDiff_s2xc z ε).contMDiff))

theorem contDiff_p1btbG (hκ : tsupport κ ⊆ (extChartAt 𝓘(ℝ, E2) q₂).source) (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good J z) (k l) :
    ContDiff ℝ ∞ (p1btbG J q₂ κ z ε ε₀ k l) := by
  obtain ⟨K, hK, hcK, hKU⟩ := s2cut_support hε₀ hW
  have hex : Continuous fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
      s2Ex z (s2xc z ε y) :=
    (contMDiff_s2Ex z).continuous.comp (contDiff_s2xc z ε).continuous
  refine s2_contDiff_mul_of_closed (K := K ∩ (fun y => s2Ex z (s2xc z ε y)) ⁻¹' tsupport κ)
    (U := s2xc z ε ⁻¹' p1btbDom J q₂ z)
    ((contDiff_s2cut ε₀).mul (p1btb_contDiff_kap κ z ε)) (fun y hy => ?_)
    (hK.inter ((isClosed_tsupport _).preimage hex))
    ((isOpen_p1btbDom J q₂ z).preimage (contDiff_s2xc z ε).continuous)
    (fun y hy => ⟨hKU hy.1, hκ hy.2⟩) ?_
  · rw [mem_inter_iff, not_and_or] at hy
    rcases hy with h | h
    · rw [hcK y h, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  · exact (crdL k).contDiff.comp_contDiffOn (((p1btb_contDiffOn_Gq J q₂ z).comp
      (contDiff_s2xc z ε).contDiffOn fun y hy => hy).clm_apply contDiffOn_const)

variable {J q₂ κ z ε ε₀}

lemma p1btbG_eq (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hp : s2pt y ∈ closedDisc) (hc : ‖s2cv y‖ ≤ ε₀ / 2) (k l) :
    p1btbG J q₂ κ z ε ε₀ k l y = κ (s2Ex z (s2xc z ε y)) *
      crd k (p1btbGq J q₂ z (s2xc z ε y) (Module.finBasis ℝ E2 l)) := by
  rw [p1btbG, s2cut_eq_one hε₀ hp hc, one_mul]

end Coef

/-- **The coefficients of the transport back of readings in the chart at `q₂`.** -/
def p1btbQ (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 ncMU) (q₂ : S2)
    (κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hκ : tsupport κ ⊆ (extChartAt 𝓘(ℝ, E2) q₂).source) :
    P1btaCoef A E2 where
  g i k l := p1btbG J q₂ κ (A.center i) (A.ε i) (s2BlkEps J A) k l
  cd i k l := contDiff_p1btbG J q₂ κ (A.center i) (A.ε i) _ hκ (s2BlkEps_pos J A)
    (s2BlkEps_spec J A i) k l
  g0 i k l := p1btbG_zero J q₂ κ (A.center i) (A.ε i) _ k l

/-! ## 2. The representatives -/

section Rep

variable (J : AlmostComplexStructure E2 S2) (q₂ : S2) (κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)

/-- **The transport back of readings in the chart at `q₂`**, cut off by `κ` of the moved point:
`ζ̃ ↦ κ(e) Γ(e, y)⁻¹ ∘ Γ_{q₂ → e} ∘ ζ̃(y)`, `e = ex(u, η)(y)`. -/
def p1btbForm (η : Section E2 sphere3) (ζ : Form E2 sphere3) : Form E2 sphere3 := fun y =>
  κ (ncM_localAddition.ex ⟨ncMU y, η y⟩) •
    (Ring.inverse (ncM_localAddition.transport J (ncMU y) (η y)) ∘L
      ((tangentCoordChange 𝓘(ℝ, E2) q₂ (ncM_localAddition.ex ⟨ncMU y, η y⟩)
        (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp (ζ y)))

/-- `T retr ∘ D(ψ_{q₂}⁻¹)(ψ_{q₂} e) = Γ_{q₂ → e}` in the chart at `q₂`. -/
lemma p1btb_retrD_chartInv {e : S2} (he : e ∈ (extChartAt 𝓘(ℝ, E2) q₂).source) (v : E2) :
    retrD e (fderiv ℝ (chartInv q₂) (extChartAt 𝓘(ℝ, E2) q₂ e) v) =
      tangentCoordChange 𝓘(ℝ, E2) q₂ e e v := by
  have h := incD_tcc q₂ (extChartAt 𝓘(ℝ, E2) q₂ e) v
  have hl : (extChartAt 𝓘(ℝ, E2) q₂).symm (extChartAt 𝓘(ℝ, E2) q₂ e) = e :=
    (extChartAt 𝓘(ℝ, E2) q₂).left_inv he
  have key : ∀ y : S2, y = e →
      retrD e (incD y (tangentCoordChange 𝓘(ℝ, E2) q₂ y y v)) =
        tangentCoordChange 𝓘(ℝ, E2) q₂ e e v := by
    rintro y rfl; exact retrD_incD _ _
  rw [← h]
  exact key _ hl

/-- **The coefficient matrix applied**: where `(x, c̃ x) ∈ s2Dom z` and `e = ex(q, η q)` lies in
the chart at `q₂`, `G_q(x, c̃ x) v = Γ_{q → z} Γ(e, q)⁻¹ Γ_{q₂ → e} v`. -/
theorem p1btb_Gq_apply (z : S2) (η : Section E2 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z)
    (he : ncM_localAddition.ex ⟨ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x),
      η ((extChartAt 𝓘(ℝ, E2) z).symm x)⟩ ∈ (extChartAt 𝓘(ℝ, E2) q₂).source) (v : E2) :
    p1btbGq J q₂ z (x, s2C z η x) v =
      tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x)
        (Ring.inverse (ncM_localAddition.transport J (ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x))
          (η ((extChartAt 𝓘(ℝ, E2) z).symm x)))
          (tangentCoordChange 𝓘(ℝ, E2) q₂ (ncM_localAddition.ex
            ⟨ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x), η ((extChartAt 𝓘(ℝ, E2) z).symm x)⟩)
            (ncM_localAddition.ex ⟨ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x),
              η ((extChartAt 𝓘(ℝ, E2) z).symm x)⟩) v)) := by
  have hex : s2Ex z (x, s2C z η x) = ncM_localAddition.ex ⟨ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x),
      η ((extChartAt 𝓘(ℝ, E2) z).symm x)⟩ := s2Ex_s2C z η x
  simp only [p1btbGq, ContinuousLinearMap.comp_apply]
  rw [p1bta_Gm_apply J z η hdom, hex, p1btb_retrD_chartInv q₂ he]

variable {J q₂ κ} {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hκ : tsupport κ ⊆ (extChartAt 𝓘(ℝ, E2) q₂).source)

include hκ in
/-- The pointwise identity behind `p1btb_isFormRep`, at a point `x` of the closed disc. -/
lemma p1btb_block_pt (η : Section E2 sphere3) (ζ : Form E2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) {x : ℝ × ℝ} (hxc : x ∈ closedDisc)
    (hsm : ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x)‖ ≤ s2BlkEps J A / 2) :
    ∑ l : Fin (Module.finrank ℝ E2), p1btbG J q₂ κ (A.center i) (A.ε i) (s2BlkEps J A) k l
        (Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x) *
        formDiscRep (p1nsCst E2 A) i d l ζ x =
      formDiscRep A i d k (p1btbForm J q₂ κ η ζ) x := by
  set y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
    Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x
  set z := A.center i
  set xp := sphere3.place z (A.ε i) x
  set q := (extChartAt 𝓘(ℝ, E2) z).symm xp
  set e : S2 := ncM_localAddition.ex ⟨ncMU q, η q⟩
  have hε₀ := s2BlkEps_pos J A
  have hpt : s2pt y = x := s2pt_aPt hxc _
  have hcv : s2cv y = s2C z η xp := by
    rw [s2cv_elim]
    simp only [cU_eq_s2C]
    exact ncAny_vec_crd _
  have hxy : s2xc z (A.ε i) y = (xp, s2C z η xp) := by
    change (sphere3.place z (A.ε i) (s2pt y), s2cv y) = _
    rw [hpt, hcv]
  have hsm' : ‖s2cv y‖ ≤ s2BlkEps J A / 2 := by rw [hcv]; exact hsm
  have hpy : s2pt y ∈ closedDisc := by rw [hpt]; exact hxc
  have hdom := (s2BlkEps_spec J A i x (closedDisc_sub_KP hxc) _
    (hsm.trans (by linarith))).1
  have hex : s2Ex z (s2xc z (A.ε i) y) = e := by rw [hxy]; exact s2Ex_s2C z η xp
  have hG : ∀ l, p1btbG J q₂ κ z (A.ε i) (s2BlkEps J A) k l y =
      κ e * crd k (p1btbGq J q₂ z (xp, s2C z η xp) (Module.finBasis ℝ E2 l)) :=
    fun l => (p1btbG_eq (J := J) (q₂ := q₂) (κ := κ) (z := z) (ε := A.ε i) hε₀ hpy hsm' k l).trans
      (by rw [hex, hxy])
  simp only [hG, formDiscRep]
  set W : E2 := formAt (fun _ => (0 : E2)) z ζ (sphere3.discPt z (A.ε i) x)
    (EuclideanSpace.single d 1)
  have hW : W = ζ q (tangentCoordChange 𝓘(ℝ, E2) z q q (EuclideanSpace.single d 1)) :=
    p1bt8_formAt_const (X := sphere3) (u := fun _ : sphere3.S => (0 : E2)) (fun _ => rfl)
      z ζ q _
  have hL : ∑ l : Fin (Module.finrank ℝ E2), κ e * crd k (p1btbGq J q₂ z (xp, s2C z η xp)
      (Module.finBasis ℝ E2 l)) * (discCut x * crd l W) =
      discCut x * (κ e * crd k (p1btbGq J q₂ z (xp, s2C z η xp) W)) := by
    rw [← p1bta_sum_crd (p1btbGq J q₂ z (xp, s2C z η xp)) k W, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hL]
  have hR : formAt ncMU z (p1btbForm J q₂ κ η ζ) (sphere3.discPt z (A.ε i) x)
      (EuclideanSpace.single d 1) = tangentCoordChange 𝓘(ℝ, E2) q z q (p1btbForm J q₂ κ η ζ q
        (tangentCoordChange 𝓘(ℝ, E2) z q q (EuclideanSpace.single d 1))) := rfl
  rw [hR]
  congr 1
  simp only [p1btbForm, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul,
    smul_eq_mul]
  by_cases hk : κ e = 0
  · have hk' : κ (ncM_localAddition.ex ⟨ncMU q, η q⟩) = 0 := hk
    rw [hk', zero_mul, zero_mul]
  · have he : e ∈ (extChartAt 𝓘(ℝ, E2) q₂).source := hκ (subset_tsupport _ hk)
    rw [p1btb_Gq_apply J q₂ z η hdom he, hW]
    rfl

variable {hA : DiscsInCharts A} {G : GlueData A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

include hκ in
/-- **The transport back of readings in the chart at `q₂` represents `p1btbForm`** for small `η`:
if `v` represents `η` with `‖c̃_i(place p)‖ ≤ ε₀/2` on the closed discs and `w` represents the
readings `ζ̃`, then `p1btaF (p1btbQ …) (v, w)` represents `κ(e) Γ(e, y)⁻¹ Γ_{q₂ → e} ζ̃`. -/
theorem p1btb_isFormRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ closedDisc,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A / 2)
    {ζ : Form E2 sphere3} {w : (fibreBlocks (p1nsCst E2 A) δ h0 hmono) 0}
    (hw : IsFormRep ζ w) :
    IsFormRep (p1btbForm J q₂ κ η ζ) (p1btaF (p1btbQ J A q₂ κ hκ) hA G δ h0 hmono (v, w)) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  change (H.val ((p1btaL (p1btbQ J A q₂ κ hκ) hA G δ h0 hmono 0 (v, w)).1 (i, d, k)) :
    ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [p1btaL_eq]
  filter_upwards [coeFn_p1btaBlk (p1btbQ J A q₂ κ hκ) hA G δ h0 hmono 0 (v, w) (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun l : Fin (Module.finrank ℝ E2) => hw.1 i d l, ae_disc_or_ext]
    with x h1 h2 h3 h4
  rw [h1]
  have h3' : ∀ l : Fin (Module.finrank ℝ E2),
      (H.val (w.1 (i, d, l)) : ℝ × ℝ → ℝ) x = formDiscRep (p1nsCst E2 A) i d l ζ x := h3
  simp only [h3']
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : s2yPt hA G δ h0 hmono 0 v i x =
        Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x := by
      simp only [s2yPt, h2, chiP_eq_one hxc, one_mul]
      rfl
    rw [hy]
    exact p1btb_block_pt hκ η ζ i d k hxc (hsmall i x hxc)
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul, mul_zero, Finset.sum_const_zero]

include hκ in
/-- **On the ball `‖v‖ < s2Rad J A`** the transport back represents `p1btbForm`. -/
theorem p1btb_isFormRep_ball {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (hv : ‖v‖ < s2Rad J A)
    {ζ : Form E2 sphere3} {w : (fibreBlocks (p1nsCst E2 A) δ h0 hmono) 0}
    (hw : IsFormRep ζ w) :
    IsFormRep (p1btbForm J q₂ κ η ζ) (p1btaF (p1btbQ J A q₂ κ hκ) hA G δ h0 hmono (v, w)) :=
  p1btb_isFormRep hκ hr
    (fun i p hp => s2_small_of_norm_lt J hc hr hv i p (closedDisc_sub_KP hp)) hw

end Rep

/-! ## 3. The complex structures -/

section Cx

/-- **`jStd` read in the chart at `q₂`**: the constant matrix `J₀ = s2J jStd q₂ 0`. -/
def p1btbJ0 (q₂ : S2) : E2 →L[ℝ] E2 := s2J jStd q₂ 0

/-- **`J₀` on the readings is `jStd` at the point**: in the chart at `q₂`,
`Γ_{q₂ → e} J₀ = jStd(e) Γ_{q₂ → e}`. -/
lemma p1btb_tcc_J (q₂ : S2) {e : S2} (he : e ∈ (extChartAt 𝓘(ℝ, E2) q₂).source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) q₂ e e (p1btbJ0 q₂ w) =
      jStd.J e (tangentCoordChange 𝓘(ℝ, E2) q₂ e e w) := by
  have h : p1btbJ0 q₂ = qJMat jStd q₂ e := by
    rw [p1btbJ0, nt_reg_s2J_const q₂ 0 (extChartAt 𝓘(ℝ, E2) q₂ e)]
    change qJMat jStd q₂ ((extChartAt 𝓘(ℝ, E2) q₂).symm (extChartAt 𝓘(ℝ, E2) q₂ e)) = _
    rw [(extChartAt 𝓘(ℝ, E2) q₂).left_inv he]
  rw [h, qJMat]
  simp only [ContinuousLinearMap.comp_apply]
  exact s2_tcc_inv q₂ e he _

variable {q₂ : S2} {κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯}
  (hκ : tsupport κ ⊆ (extChartAt 𝓘(ℝ, E2) q₂).source)

include hκ in
/-- **The transport back intertwines `J₀` on the readings and `j`**: where `Γ(e, y)` is
invertible, the transport back of `J₀ ∘ ζ̃` is `j_y ∘` the transport back of `ζ̃`. -/
theorem p1btbForm_J (η : Section E2 sphere3) (ζ : Form E2 sphere3) (y : sphere3.S)
    (h : IsUnit (ncM_localAddition.transport jStd (ncMU y) (η y))) :
    p1btbForm jStd q₂ κ η (fun y => (p1btbJ0 q₂).comp (ζ y)) y =
      (jStd.J (ncMU y)).comp (p1btbForm jStd q₂ κ η ζ y) := by
  set e : S2 := ncM_localAddition.ex ⟨ncMU y, η y⟩
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [p1btbForm, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  by_cases hk : κ e = 0
  · have hk' : κ (ncM_localAddition.ex ⟨ncMU y, η y⟩) = 0 := hk
    rw [hk', zero_smul, zero_smul]
  · have he : e ∈ (extChartAt 𝓘(ℝ, E2) q₂).source := hκ (subset_tsupport _ hk)
    rw [p1btb_tcc_J q₂ he, p1bta_inv_comm jStd η y h]

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {hA : DiscsInCharts A} {G : GlueData A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hκ in
/-- **On representatives the transport back intertwines `J₀` and `j`**: for `η` small in the
discs with blocks `v`, and blocks `w` of readings `ζ̃`,
`p1btaF (p1btbQ …) (v, J₀ w) = p1bt9JOp (p1btaF (p1btbQ …) (v, w))`. -/
theorem p1btb_comm_J {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ KP,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps jStd A / 2)
    {ζ : Form E2 sphere3} {w : (fibreBlocks (p1nsCst E2 A) δ h0 hmono) 0}
    (hw : IsFormRep ζ w) :
    p1btaF (p1btbQ jStd A q₂ κ hκ) hA G δ h0 hmono
        (v, p1bt8Mul (p1nsCst E2 A) δ h0 hmono (p1btbJ0 q₂) 0 w) =
      p1bt9JOp A 0 (p1btaF (p1btbQ jStd A q₂ κ hκ) hA G δ h0 hmono (v, w)) := by
  have hs' : ∀ i, ∀ p ∈ closedDisc,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps jStd A / 2 :=
    fun i p hp => hsmall i p (closedDisc_sub_KP hp)
  have hU : ∀ y, IsUnit (ncM_localAddition.transport jStd (ncMU y) (η y)) :=
    p1bta_isUnit_of_small η (fun i p hp => (hsmall i p hp).trans
      (by linarith [s2BlkEps_pos jStd A]))
  have hJw := p1bt8Mul_isFormRep (A := p1nsCst E2 A) (δ := δ) (h0 := h0) (hmono := hmono)
    (u := fun _ : sphere3.S => (0 : E2)) (fun _ => rfl) (isEmpty_neck_of_nodes_empty rfl _)
    (p1btbJ0 q₂) hw
  have h1 := p1btb_isFormRep (hA := hA) (G := G) hκ hr hs' hJw
  have h2 := p1bt9JOp_isFormRep (p1btb_isFormRep (hA := hA) (G := G) hκ hr hs' hw)
  have hf : p1btbForm jStd q₂ κ η (fun y => (p1btbJ0 q₂).comp (ζ y)) =
      fun y => (jStd.J y).comp (p1btbForm jStd q₂ κ η ζ y) :=
    funext fun y => p1btbForm_J hκ η ζ y (hU y)
  rw [hf] at h1
  exact h1.unique h2

end Cx

/-! ## 4. Anti-linearity -/

section Anti

variable (J : AlmostComplexStructure E2 S2) {q₂ : S2} {κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯}

/-- **The transport back keeps anti-linearity**: where `Γ(e, y)` is invertible and, if
`κ(e) ≠ 0`, `Γ_{q₂ → e} ∘ ζ̃(y)` is anti-linear for `(j_y, J(e))`, the form `p1btbForm` is
anti-linear at `y` for `(j_y, J(y))`. -/
theorem p1btb_form_mem (η : Section E2 sphere3) (ζ : Form E2 sphere3) (y : sphere3.S)
    (h : IsUnit (ncM_localAddition.transport J (ncMU y) (η y)))
    (hζ : κ (ncM_localAddition.ex ⟨ncMU y, η y⟩) ≠ 0 →
      (tangentCoordChange 𝓘(ℝ, E2) q₂ (ncM_localAddition.ex ⟨ncMU y, η y⟩)
        (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp (ζ y) ∈
      sphere3.antiLinearForms J (ncM_localAddition.ex ⟨ncMU y, η y⟩) y) :
    p1btbForm J q₂ κ η ζ y ∈ sphere3.antiLinearForms J (ncMU y) y := by
  by_cases hk : κ (ncM_localAddition.ex ⟨ncMU y, η y⟩) = 0
  · change κ _ • _ ∈ _
    rw [hk, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (p1bta_inv_mem J η y h (hζ hk))

/-- **Readings anti-linear for `J₀`** give forms anti-linear for `jStd` in the chart at `q₂`:
if `J₀ ζ̃(y) v = -ζ̃(y)(j_y v)`, then `Γ_{q₂ → e} ∘ ζ̃(y)` is anti-linear for `(j_y, jStd(e))`. -/
lemma p1btb_anti_of_J0 {e : S2} (he : e ∈ (extChartAt 𝓘(ℝ, E2) q₂).source) {y : sphere3.S}
    {L : E2 →L[ℝ] E2} (hL : ∀ v, p1btbJ0 q₂ (L v) = -L (sphere3.j.J y v)) :
    (tangentCoordChange 𝓘(ℝ, E2) q₂ e e).comp L ∈ sphere3.antiLinearForms jStd e y := by
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  rw [← p1btb_tcc_J q₂ he, hL v, map_neg]

variable {A : SectionAtlas (E := E2) sphere3 ncMU}

/-- **The transport back of anti-linear readings is anti-linear along `u`** for small `η`. -/
theorem p1btb_isAntiOff (η : Section E2 sphere3)
    (hη : ∀ i, ∀ p ∈ KP,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A)
    {ζ : Form E2 sphere3}
    (hζ : ∀ y : sphere3.S, κ (ncM_localAddition.ex ⟨ncMU y, η y⟩) ≠ 0 →
      (tangentCoordChange 𝓘(ℝ, E2) q₂ (ncM_localAddition.ex ⟨ncMU y, η y⟩)
        (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp (ζ y) ∈
      sphere3.antiLinearForms J (ncM_localAddition.ex ⟨ncMU y, η y⟩) y) :
    IsAntiOff J sphere3 ncMU (p1btbForm J q₂ κ η ζ) :=
  fun y _ => p1btb_form_mem J η ζ y (p1bta_isUnit_of_small η hη y) (hζ y)

variable {hA : DiscsInCharts A} {G : GlueData A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} (hκ : tsupport κ ⊆ (extChartAt 𝓘(ℝ, E2) q₂).source)

include hκ in
/-- **On the ball `‖v‖ < s2Rad J A` the transport back takes the representatives of readings
anti-linear along `ex(u, η)` into the representatives of anti-linear forms at `u`.** -/
theorem p1btbF_mem_formsSub {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (hv : ‖v‖ < s2Rad J A)
    {ζ : Form E2 sphere3} {w : (fibreBlocks (p1nsCst E2 A) δ h0 hmono) 0} (hw : IsFormRep ζ w)
    (hζ : ∀ y : sphere3.S, κ (ncM_localAddition.ex ⟨ncMU y, η y⟩) ≠ 0 →
      (tangentCoordChange 𝓘(ℝ, E2) q₂ (ncM_localAddition.ex ⟨ncMU y, η y⟩)
        (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp (ζ y) ∈
      sphere3.antiLinearForms J (ncM_localAddition.ex ⟨ncMU y, η y⟩) y) :
    p1btaF (p1btbQ J A q₂ κ hκ) hA G δ h0 hmono (v, w) ∈ formsSub J A δ h0 hmono :=
  ⟨p1btbForm J q₂ κ η ζ, p1btb_isAntiOff J η (fun i p hp =>
      (s2_small_of_norm_lt J hc hr hv i p hp).trans (by linarith [s2BlkEps_pos J A])) hζ,
    p1btb_isFormRep_ball hκ hc hr hv hw⟩

end Anti

/-! ## 5. The hypotheses are met -/

section Witness

/-- **A cut-off supported in the chart at `q₂`** with `κ(q₂) = 1` exists. -/
theorem p1btb_exists_cut (q₂ : S2) : ∃ κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯,
    tsupport κ ⊆ (extChartAt 𝓘(ℝ, E2) q₂).source ∧ κ q₂ = 1 := by
  obtain ⟨f⟩ := (inferInstance : Nonempty (SmoothBumpFunction 𝓘(ℝ, E2) q₂))
  exact ⟨⟨f, f.contMDiff⟩, f.tsupport_subset_extChartAt_source, f.eq_one⟩

/-- **The hypotheses of `p1btb_isFormRep_ball`, `p1btb_comm_J` and `p1btbF_mem_formsSub` are met
together**: `η = 0` with blocks `v = 0` and readings `ζ̃ = 0` with blocks `w = 0`, for any
cut-off. -/
theorem p1btb_witness (A : SectionAtlas (E := E2) sphere3 ncMU) (q₂ : S2)
    (κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsContSection ncMU (0 : Section E2 sphere3) ∧
    IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (0 : Section E2 sphere3) 0 ∧
    ‖(0 : (blocks A δ h0 hmono) 0)‖ < s2Rad jStd A ∧
    (∀ i, ∀ p ∈ KP, ‖s2C (A.center i) (0 : Section E2 sphere3)
      (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps jStd A / 2) ∧
    IsFormRep (A := p1nsCst E2 A) (δ := δ) (h0 := h0) (hmono := hmono)
      (0 : Form E2 sphere3) 0 ∧
    (∀ y : sphere3.S, κ (ncM_localAddition.ex ⟨ncMU y, (0 : Section E2 sphere3) y⟩) ≠ 0 →
      (tangentCoordChange 𝓘(ℝ, E2) q₂ (ncM_localAddition.ex ⟨ncMU y,
        (0 : Section E2 sphere3) y⟩) (ncM_localAddition.ex ⟨ncMU y,
          (0 : Section E2 sphere3) y⟩)).comp ((0 : Form E2 sphere3) y) ∈
      sphere3.antiLinearForms jStd (ncM_localAddition.ex ⟨ncMU y, (0 : Section E2 sphere3) y⟩)
        y) := by
  refine ⟨isContSection_zero, isRep_zero, by rw [norm_zero]; exact s2Rad_pos jStd A,
    fun i p _ => ?_, isFormRep_zero, fun y _ => ?_⟩
  · have h : s2C (A.center i) (0 : Section E2 sphere3) (sphere3.place (A.center i) (A.ε i) p) = 0 :=
      map_zero (tangentCoordChange 𝓘(ℝ, E2) _ _ _)
    rw [h, norm_zero]
    linarith [s2BlkEps_pos jStd A]
  · rw [show (0 : Form E2 sphere3) y = 0 from rfl, ContinuousLinearMap.comp_zero]
    exact Submodule.zero_mem _

end Witness

end GWMemoir
