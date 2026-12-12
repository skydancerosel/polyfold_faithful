import GWMemoir.P1NCLOp

/-!
# The operator along the centre of a ghost-bubble chart: the rows on the blocks of a section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, three marked points, `Q = ℙ¹ = S²`, at the centre
`u₀ = p1NFold` of the chart of a stratum `D_{ij}`.

The operator `p1nclOp` of `GWMemoir.P1NCLOp` is computed on the blocks `v` of a continuous
section `η` along `u₀` (`IsRep η v` in the atlas `p1NAtlas A hA`).  Write
`c_{i,k} = e_k*(Γ_{u₀(y) → u₀(z_i)} η(y))`, `y = z_i(p)`, for the reading of `η` in the chart of
`S²` at `u₀(z_i)` along the disc `i` (`GWMemoir.cU`).

## Main results

* **`p1nclD`**: the operator as an sc-operator from `E_{u₀}` to the fibre blocks,
  `H^{3+m,δ_m} → H^{2+m,δ_m}` on level `m`;
* `p1ncl_Zu_rep`, `p1ncl_Zp_rep`: the two pieces of the zeroth-order term are
  `χ² ∂_d β · c_{i,k}` and `(1 − χ²) ∂_d β · c_{i,k}`;
* **`p1nclR_rep`**: `(R v)_{i,d,k} = β · ε_i⁻¹ ∂_d c_{i,k}` almost everywhere;
* **`p1nclOp_disc_rep`**: the disc row `(i, d, k)` of the operator is
  `β · ½ (ε_i⁻¹ ∂_d c_{i,k} + ∑_{d',k'} a^P_{(d,k),(d',k')} ε_i⁻¹ ∂_{d'} c_{i,k'})`, the
  `(d, k)` coordinate of `½ (dc + J_{u₀(z_i)} dc j)` in the disc;
* **`p1nclOp_neck_rep`**: the neck row `(j, k)` is the neck representative of
  `½ (dζ + J₀ dζ j)`, `ζ = χ Γ⁻¹ η` the reading of `η` in the chart of `S²` at `e₂`;
* **`p1nclD_ker_rep`**: the elements of the kernel of `p1nclD` satisfy these equations with
  right-hand side `0` almost everywhere;
* `p1ncl_exists_data`: an atlas, weights, the density and the data of the operator.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The sc-operator on `E_{u₀}` -/

section ScOp

variable (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The Cauchy–Riemann operator along `u₀` as an sc-operator** from `E_{u₀}` to the fibre
blocks, with the levels `E_{u₀} ∩ H^{3+m,δ_m} → H^{2+m,δ_m}`. -/
def p1nclD : ScOperator EU (fibreBlocks A δ h0 hmono) where
  lvl m := (p1nclOp N hA δ h0 hmono m).comp
    ((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) m).subtypeL
  incl_comm m x := by
    apply (fibreBlocks A δ h0 hmono).toBase_injective m
    have h1 := toBase_p1nclOp N hA δ h0 hmono (m + 1) x.1
    have h2 := toBase_p1nclOp N hA δ h0 hmono m ((blocks A δ h0 hmono).incl m x.1)
    exact h1.trans h2.symm

lemma p1nclD_apply (m : ℕ) (x : EU m) :
    p1nclD N hA δ h0 hmono hD m x = p1nclOp N hA δ h0 hmono m x.1 := rfl

end ScOp

/-! ## 2. The zeroth-order term -/

section Rep

variable {η : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}

/-- The matrix of `χ Γ` along the disc `i` applied to the coordinates of `ζ`. -/
lemma p1ncl_up_sum (ζ : Section E2 twoSpheres) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    ∑ l, p1ndCoefUp A N.χ i k l p * crd l (ζ (twoSpheres.discPt (A.center i) (A.ε i) p)) =
      chiP p * cU (p1NAtlas A hA) i k (p1ndUp N.χ ζ) p := by
  have hB : cU (p1NAtlas A hA) i k (p1ndUp N.χ ζ) p =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
        (p1NFold (A.center i)) (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
        (N.χ (twoSpheres.discPt (A.center i) (A.ε i) p) •
          p1NGam (twoSpheres.discPt (A.center i) (A.ε i) p)
            (ζ (twoSpheres.discPt (A.center i) (A.ε i) p)))) := rfl
  rw [hB]
  simp only [p1ndCoefUp, p1ndEntry]
  set z := twoSpheres.discPt (A.center i) (A.ε i) p with hz
  by_cases hχz : N.χ z = 0
  · simp [hχz]
  have h2 : p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    N.cut.supp z (subset_tsupport _ hχz)
  have hx : p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold (A.center i))).source :=
    p1NFold_mem_source (discPt_mem_source twoSpheres_target _ _ p)
  rw [map_smul, p1n_tcc_gam h2 hx, map_smul, smul_eq_mul,
    ← sum_crd_basis (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold (A.center i))
      (p1NFold z)) k (ζ z), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **The piece `χ² ∂_d β · c_{i,k}` of the zeroth-order term on the blocks of a section.** -/
lemma p1ncl_Zu_rep (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (o : Ix A) :
    (H.val (p1nclZu N δ h0 hmono 0 o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      dCut o.2.1 x * (chiP x *
        cU (p1NAtlas A hA) o.1 o.2.2 (p1ndUp N.χ (p1ndDown N.χ η)) x) := by
  obtain ⟨i, d, k⟩ := o
  set w := p1ndThDown N.cut δ h0 hmono N.χ_smooth 0 v with hw
  have hrw : IsRep (A := A) (p1ndDown N.χ η) w :=
    p1ndDown_isRep N.cut hA δ h0 hmono N.χ_smooth hr
  have e : p1nclZu N δ h0 hmono 0 (i, d, k) v =
      ∑ l, idCC.op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (contDiff_p1ndCoefUp N.cut N.χ_smooth i k l)
        (tsupport_p1ndCoefUp (A := A) (χ := N.χ) i k l) (Neck.δ_nonneg δ h0 hmono 0)
          (zBlockNL twoSpheres_target N.G δ h0 hmono 0 (i, d, l) w) := by
    simp only [p1nclZu, ContinuousLinearMap.comp_apply, sum_apply, hw]
  have hz : ∀ l, (H.val (zBlockNL twoSpheres_target N.G δ h0 hmono 0 (i, d, l) w) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        dCut d x * crd l (p1ndDown N.χ η (twoSpheres.discPt (A.center i) (A.ε i) x)) := by
    intro l
    have h1 := valEqB_zBlockNL twoSpheres_target N.G δ h0 hmono 0 (i, d, l) w
    have h2 := coeFn_zBlockN twoSpheres_target N.G hrw (i, d, l)
    have h3 : (H.val (zBlockNL twoSpheres_target N.G δ h0 hmono 0 (i, d, l) w)) =
        H.val (zBlockN twoSpheres_target N.G δ h0 hmono (i, d, l) w) := h1
    rw [h3]
    exact h2
  rw [e]
  refine (coeFn_sumH _ _).trans ?_
  filter_upwards [ae_all_iff.2 fun l => ChartChange.coeFn_op (D := idCC)
      (contDiff_p1ndCoefUp N.cut N.χ_smooth i k l)
      (tsupport_p1ndCoefUp (A := A) (χ := N.χ) i k l) (Neck.δ_nonneg δ h0 hmono 0)
      (zBlockNL twoSpheres_target N.G δ h0 hmono 0 (i, d, l) w),
    ae_all_iff.2 hz] with x hx1 hx2
  rw [Finset.sum_congr rfl fun l _ => hx1 l]
  have hid : idCC.ψ x = x := rfl
  simp only [hid, hx2]
  rw [← p1ncl_up_sum N hA (p1ndDown N.χ η) i k x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- One piece of `(1 − χ²) ∂_d β · c_{i,k}` on the representative of a section. -/
lemma p1ncl_Zp_piece (d : Fin 2) (i j : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (η : Section E2 twoSpheres) (p : ℝ × ℝ) :
    ∑ l, p1nclZCoef N (i, d, k) (j, l) p *
        discRep (p1NAtlas A hA) j l η ((N.D i j).ψ p) =
      dCut d p * N.ρ j (twoSpheres.discPt (A.center i) (A.ε i) p) *
        cU (p1NAtlas A hA) i k η p := by
  set z := twoSpheres.discPt (A.center i) (A.ε i) p with hz
  by_cases hp : p ∈ pieceK (N.ρ j) (A.center i) (A.ε i)
  · have hpD := pieceK_sub (N.hρ j) hp
    have hy := discPt_trans (A.ε_pos j).ne' (pieceDom_sub hpD).1
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    rw [N.hDψ i j p (N.hDK i j ▸ hp)]
    have hzi : p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold (A.center i))).source :=
      p1nd_discsInCharts hA i p (closedDisc_sub_KP hp.1)
    have hzj : p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold (A.center j))).source :=
      mem_source_of_mem_discSet (p1NAtlas A hA) j (N.hρ j hp.2)
    have e1 : ∀ l, p1nclZCoef N (i, d, k) (j, l) p *
        discRep (p1NAtlas A hA) j l η (dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p) =
        dCut d p * N.ρ j z * (qMat p1NFold (A.center i) (A.ε i) (A.center j) k l p *
          crd l (tangentCoordChange 𝓘(ℝ, E2) (p1NFold z) (p1NFold (A.center j)) (p1NFold z)
            (η z))) := by
      intro l
      have hd : discRep (p1NAtlas A hA) j l η
          (dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p) =
          discCut (dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p) *
            crd l (tangentCoordChange 𝓘(ℝ, E2) (p1NFold z) (p1NFold (A.center j)) (p1NFold z)
              (η z)) := by
        change discCut _ * crd l (secAt p1NFold (A.center j) η
          (twoSpheres.discPt (A.center j) (A.ε j) _)) = _
        rw [hy]
      rw [hd]
      simp only [p1nclZCoef, coefZ]
      rw [← hz]
      field_simp
    rw [Finset.sum_congr rfl fun l _ => e1 l, ← Finset.mul_sum]
    simp only [qMat]
    rw [← hz, sum_crd_basis,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hzj⟩, hzi⟩]
    rfl
  · have h0' : ∀ l, p1nclZCoef N (i, d, k) (j, l) p = 0 := fun l =>
      image_eq_zero_of_notMem_tsupport fun h => hp (by
        have := tsupport_p1nclZCoef N (i, d, k) (j, l) h
        rwa [N.hDK] at this)
    simp only [h0', zero_mul, Finset.sum_const_zero]
    rw [pieceZ_zero d hp, zero_mul]

/-- **The piece `(1 − χ²) ∂_d β · c_{i,k}` of the zeroth-order term on the blocks of a
section.** -/
lemma p1ncl_Zp_rep (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (o : Ix A) :
    (H.val (p1nclZp N hA δ h0 hmono 0 o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      dCut o.2.1 x * ((1 - N.χ (twoSpheres.discPt (A.center o.1) (A.ε o.1) x) ^ 2) *
        cU (p1NAtlas A hA) o.1 o.2.2 η x) := by
  obtain ⟨i, d, k⟩ := o
  have e : p1nclZp N hA δ h0 hmono 0 (i, d, k) v =
      ∑ t : SIx A, (N.D i t.1).op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (contDiff_p1nclZCoef N hA (i, d, k) t) (tsupport_p1nclZCoef N (i, d, k) t)
        (Neck.δ_nonneg δ h0 hmono 0)
          (incl32L δ h0 hmono 0 (secProjL δ h0 hmono 0 t v)) := by
    simp only [p1nclZp, ContinuousLinearMap.comp_apply, sum_apply]
  have hval : ∀ t : SIx A, H.val (incl32L δ h0 hmono 0 (secProjL δ h0 hmono 0 t v)) =
      H.val (v.1 t) := fun t =>
    valEq_incl32L δ h0 hmono 0 _ _ (valEqB_secProjL δ h0 hmono 0 t v)
  rw [e]
  refine (coeFn_sumH _ _).trans ?_
  have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx A, p1nclZCoef N (i, d, k) t x *
      H.val (v.1 t) ((N.D i t.1).ψ x) =
        p1nclZCoef N (i, d, k) t x *
          discRep (p1NAtlas A hA) t.1 t.2 η ((N.D i t.1).ψ x) :=
    ae_all_iff.2 fun t => ChartChange.comp_congr (tsupport_p1nclZCoef N (i, d, k) t)
      (hr.1 t.1 t.2)
  filter_upwards [ae_all_iff.2 fun t : SIx A => ChartChange.coeFn_op
      (contDiff_p1nclZCoef N hA (i, d, k) t) (tsupport_p1nclZCoef N (i, d, k) t)
      (Neck.δ_nonneg δ h0 hmono 0) (incl32L δ h0 hmono 0 (secProjL δ h0 hmono 0 t v)),
    h1] with x hx1 hx2
  rw [Finset.sum_congr rfl fun t _ => hx1 t]
  simp only [hval, hx2]
  rw [Fintype.sum_prod_type,
    Finset.sum_congr rfl fun j _ => p1ncl_Zp_piece N hA d i j k η x, ← Finset.sum_mul,
    ← Finset.mul_sum, N.sum_ρ]
  ring

/-! ## 3. The disc rows -/

/-- The two pieces of the zeroth-order term recompose the reading of `η`. -/
lemma p1ncl_cU_recompose (η : Section E2 twoSpheres) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    cU (p1NAtlas A hA) i k (p1ndUp N.χ (p1ndDown N.χ η)) p +
        (1 - N.χ (twoSpheres.discPt (A.center i) (A.ε i) p) ^ 2) *
          cU (p1NAtlas A hA) i k η p =
      cU (p1NAtlas A hA) i k η p := by
  have h := congrFun (p1nd_recompose N.cut η) (twoSpheres.discPt (A.center i) (A.ε i) p)
  have h2 := congrArg (fun e => crd k (tangentCoordChange 𝓘(ℝ, E2)
    (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
    (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) e)) h
  simp only [Pi.add_apply, map_add, map_smul, smul_eq_mul] at h2
  exact h2

/-- **`R v` on the blocks of a section**: `(R v)_{i,d,k} = β · ε_i⁻¹ ∂_d c_{i,k}`. -/
theorem p1nclR_rep (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (H.val (p1nclR N hA δ h0 hmono 0 (i, d, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i k η) x (dir2 d)) := by
  have D := (exists_discC1U twoSpheres_target contMDiff_p1NFold (p1nd_discsInCharts hA)
    δ h0 hmono hc hr i k).some
  have e : p1nclR N hA δ h0 hmono 0 (i, d, k) v = (A.ε i)⁻¹ •
      (dHL δ h0 hmono 0 d (secProjL δ h0 hmono 0 (i, k) v) -
        (p1nclZu N δ h0 hmono 0 (i, d, k) v + p1nclZp N hA δ h0 hmono 0 (i, d, k) v)) := rfl
  have hval : H.val (dHL δ h0 hmono 0 d (secProjL δ h0 hmono 0 (i, k) v)) =
      H.val (dH δ h0 hmono d (v.1 (i, k))) :=
    valEq_dHL δ h0 hmono 0 d _ _ (valEqB_secProjL δ h0 hmono 0 (i, k) v)
  rw [e]
  filter_upwards [val_smul_ae (k := 2 + 0) (A.ε i)⁻¹ (dHL δ h0 hmono 0 d
      (secProjL δ h0 hmono 0 (i, k) v) -
        (p1nclZu N δ h0 hmono 0 (i, d, k) v + p1nclZp N hA δ h0 hmono 0 (i, d, k) v)),
    val_sub_ae (k := 2 + 0) (dHL δ h0 hmono 0 d (secProjL δ h0 hmono 0 (i, k) v))
      (p1nclZu N δ h0 hmono 0 (i, d, k) v + p1nclZp N hA δ h0 hmono 0 (i, d, k) v),
    val_add_ae (k := 2 + 0) (p1nclZu N δ h0 hmono 0 (i, d, k) v)
      (p1nclZp N hA δ h0 hmono 0 (i, d, k) v),
    D.ae_gd d, p1ncl_Zu_rep N hA δ h0 hmono hr (i, d, k),
    p1ncl_Zp_rep N hA δ h0 hmono hr (i, d, k), ae_disc_or_ext] with x h1 h2 h3 h4 h5 h6 h7
  have h4' : (H.val (dHL δ h0 hmono 0 d (secProjL δ h0 hmono 0 (i, k) v)) : ℝ × ℝ → ℝ) x =
      D.gd d x :=
    (congrArg (fun f : Lp ℝ 2 cyl => (f : ℝ × ℝ → ℝ) x) hval).trans h4
  rw [h1, h2, h3, h4', h5, h6, smul_eq_mul]
  rcases h7 with ⟨hxS, hxD | hxE⟩
  · rw [(D.cU_deriv hxD).2 d, chiP_eq_one (discD_sub_closedDisc hxD), one_mul]
    have hrec := p1ncl_cU_recompose N hA η i k x
    linear_combination (-(A.ε i)⁻¹ * dCut d x) * hrec
  · have hcl := not_mem_closedDisc_of_extD hxE
    rw [D.gd_eq_zero twoSpheres_target hxS hxE d, dCut_eq_zero d hcl, discCut_eq_zero hcl]
    ring

/-- **The disc rows on the blocks of a section**: the row `(i, d, k)` is
`½ (r_{d,k} + ∑_{d',k'} a^P_{(d,k),(d',k')} r_{d',k'})` with `r_{d,k} = β · ε_i⁻¹ ∂_d c_{i,k}`,
the `(d, k)` coordinate of `½ (dc + J_{u₀(z_i)} dc j)` in the disc. -/
theorem p1nclOp_disc_rep (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (H.val ((p1nclOp N hA δ h0 hmono 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      (1 / 2 : ℝ) * (discCut x * ((A.ε i)⁻¹ *
          fderiv ℝ (cU (p1NAtlas A hA) i k η) x (dir2 d)) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t x *
          (discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) x (dir2 t.1)))) := by
  have e : (p1nclOp N hA δ h0 hmono 0 v).1 (i, d, k) = (1 / 2 : ℝ) •
      (p1nclR N hA δ h0 hmono 0 (i, d, k) v +
        fDiscBlock (p1nclP A δ h0 hmono 0 (p1nclROp N hA δ h0 hmono 0 v)) i d k) := rfl
  have hP := coeFn_fOp (δ := δ) (h0 := h0) (hmono := hmono) (fun _ _ => idCC) (p1nclPCoef A)
    contDiff_p1nclPCoef tsupport_p1nclPCoef (srcP A) (p1nclROp N hA δ h0 hmono 0 v) (i, d, k)
  rw [e]
  filter_upwards [val_smul_ae (k := 2 + 0) (1 / 2 : ℝ) (p1nclR N hA δ h0 hmono 0 (i, d, k) v +
      fDiscBlock (p1nclP A δ h0 hmono 0 (p1nclROp N hA δ h0 hmono 0 v)) i d k),
    val_add_ae (k := 2 + 0) (p1nclR N hA δ h0 hmono 0 (i, d, k) v)
      (fDiscBlock (p1nclP A δ h0 hmono 0 (p1nclROp N hA δ h0 hmono 0 v)) i d k),
    p1nclR_rep N hA δ h0 hmono hc hr i d k, hP,
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      p1nclR_rep N hA δ h0 hmono hc hr i t.1 t.2] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, smul_eq_mul]
  erw [h4]
  congr 2
  exact Finset.sum_congr rfl fun t _ => congrArg (p1nclPCoef A (i, d, k) t x * ·) (h5 t)

/-! ## 4. The neck rows -/

/-- **The neck rows on the blocks of a section**: the row `(j, k)` is the neck representative
of `½ (dζ + J₀ dζ j)`, for `ζ = χ Γ⁻¹ η`, the reading of `η` in the chart of `S²` at `e₂` near
the node. -/
theorem p1nclOp_neck_rep (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) :
    (H.val ((p1nclOp N hA δ h0 hmono 0 v).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      formNeckRep A j k (projF p1ncJ0 (dForm (p1ndDown N.χ η))) := by
  have hrw : IsRep (A := A) (p1ndDown N.χ η) (p1ndThDown N.cut δ h0 hmono N.χ_smooth 0 v) :=
    p1ndDown_isRep N.cut hA δ h0 hmono N.χ_smooth hr
  have hcw : IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) (p1ndDown N.χ η) :=
    isContSection_of_const (q := (pt 2 : S2)) (fun _ => rfl)
      (p1ndDown_cont N.χ_smooth.continuous N.cut hc)
  have h1 : H.val ((p1nclOp N hA δ h0 hmono 0 v).2 (j, k)) =
      H.val (neckRowN N.G δ h0 hmono p1ncJ0 (j, k)
        (p1ndThDown N.cut δ h0 hmono N.χ_smooth 0 v)) :=
    valEqB_neckRowNL N.G δ h0 hmono 0 p1ncJ0 (j, k) _
  rw [h1]
  exact neckRowN_rep N.G (neckSmooth_of_isStdNeck hA) hcw hrw p1ncJ0 j k

end Rep

/-! ## 5. The kernel on `E_{u₀}` -/

section Ker

variable (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The elements of the kernel satisfy the Cauchy–Riemann equations in the discs and in the
necks, almost everywhere**: if `D_{u₀} x = 0` and `η = η_x`, then in every disc
`β · ½ (ε_i⁻¹ ∂_d c_{i,k} + ∑ a^P ε_i⁻¹ ∂_{d'} c_{i,k'}) = 0`, and on every neck the neck
representative of `½ (dζ + J₀ dζ j)`, `ζ = χ Γ⁻¹ η`, vanishes. -/
theorem p1nclD_ker_rep {x : EU 0} (hx : p1nclD N hA δ h0 hmono hD 0 x = 0) :
    (∀ (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)), ∀ᵐ p ∂cyl,
      (1 / 2 : ℝ) * (discCut p * ((A.ε i)⁻¹ *
          fderiv ℝ (cU (p1NAtlas A hA) i k (p1NEta hA δ h0 hmono hD x)) p (dir2 d)) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
          (discCut p * ((A.ε i)⁻¹ *
            fderiv ℝ (cU (p1NAtlas A hA) i t.2 (p1NEta hA δ h0 hmono hD x)) p
              (dir2 t.1)))) = 0) ∧
      ∀ (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)),
        formNeckRep A j k (projF p1ncJ0
          (dForm (p1ndDown N.χ (p1NEta hA δ h0 hmono hD x)))) =ᵐ[cyl] 0 := by
  have hs := p1NEta_spec hA δ h0 hmono hD x
  have hx' : p1nclOp N hA δ h0 hmono 0 x.1 = 0 := hx
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · filter_upwards [p1nclOp_disc_rep N hA δ h0 hmono hs.1 hs.2.2.1 i d k,
      val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p h1 h2
    rw [← h1, hx']
    exact h2
  · refine (p1nclOp_neck_rep N hA δ h0 hmono hs.1 hs.2.2.1 j k).symm.trans ?_
    rw [hx']
    exact val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)

end Ker

/-! ## 6. The data can be chosen -/

/-- **The data of the operator exist**: an atlas with the standard neck charts, the weights
`δ_m = π − 1/(m+2)`, the density of the smooth sections, and the data `P1NCLData`. -/
theorem p1ncl_exists_data :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (_ : P1NDense hA δ h0 hmono),
      Nonempty (P1NCLData A) := by
  obtain ⟨A, hA, hG, -, hD, -⟩ := p1n_exists_chart
  exact ⟨A, hA, nodeWeights, nodeWeights_spec.1.le, nodeWeights_spec.2.1, hD,
    p1ncl_nonempty_data hA (nonempty_glueDataN hG twoSpheres_target)⟩

end GWMemoir
