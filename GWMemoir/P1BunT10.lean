import GWMemoir.P1BunT9

/-!
# The transport `Γ(ex(u, η), u)⁻¹` on the forms, on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1 (pp. 92–93) and §4.3,
for the fibre charts of Section 4 (Theorem 1.12, the strong bundle transitions): on `sphere3`, at
the centre `u = id` with the radial local addition `ex` and an almost complex structure `J` of
`S²`.  A section `η` of `u*TS²` moves `u` to `w = ex(u, η)`; a form `ζ` along `w`, given through
`ι : TS² → ℝ³` as a form with values in `ℝ³`, is carried back to a form along `u` by

  `ζ ↦ Γ(w(y), y)⁻¹ ∘ T retr(w(y)) ∘ ζ(y)`.

Read in the disc chart `i` at `z = z_i`, at `x = place p` with `c = c̃_i(x)` the coordinates of
`η`, this is `G(x, c) ∘ ζ(y) ∘ T_{z → y}` with

  `G(x, c) = s2Gam(x, c)⁻¹ ∘ D(φ_z ∘ retr)(ψ⁻¹ s2E(x, c)) : ℝ³ → ℝ²`,

smooth where the transport is invertible.  Cut off in the point and in `c`, the entries of `G`
become smooth functions of `(p, c)` vanishing at `0`, composed with the coordinates of `η` by
`NcAny.compHVP` and multiplied with the blocks of `ζ` (`H^{3+n} · H^{2+n} ⊂ H^{2+n}`), exactly
as for the section itself (`GWMemoir.S2BlkMap`).

## Main results

* `p1bta_retr_ray`, **`p1bta_retrD_self`** (`T retr(y) y = 0`), **`p1bta_retrD_cross`**
  (`T retr(y) ∘ (y × ·) = j_y ∘ T retr(y)` on all of `ℝ³`), **`p1bta_retOp_X`** (`p1bt9RetOp`
  intertwines `p1bt9XOp` and `p1bt9JOp` on representatives);
* `p1btaGm`, `p1bta_contDiffOn_Gm`, `p1btaG`, `contDiff_p1btaG`, `p1btaG_zero`, `p1btaG_eq`;
* `P1btaCoef A E'` (smooth coefficients `g_{ikl}(p, c)` vanishing at `0`), `p1btaR J A` (those of
  the transport back through `ℝ³`); for any such coefficients: `p1btaX E' A` (the sc-Banach space
  of the pairs `(η, ζ)`, `ζ` with values in `E'`), `p1btaC`, `p1btaBlk`, **`p1btaOp`** (the map on
  level `n` for a given `η`, linear in `ζ`), `p1btaL`, **`contDiff_p1btaL`**,
  `coeFn_p1btaBlk`, **`toBase_p1btaL`**, **`lvl_p1btaF`**, **`p1btaF_isScSmooth`**;
* `p1btaForm` (the form-level map), `p1bta_Gm_apply`, `p1bta_formAt_eq`;
  **`p1bta_isFormRep`**: for `η` small in the discs, the level `0` map with the coefficients
  `p1btaR J A` sends the representatives of `ζ` to those of `p1btaForm J η ζ`;
  **`p1bta_isFormRep_ball`** on the ball `‖v‖ < s2Rad J A`;
* complex structures: **`p1bta_inv_comm`** (`J(y) Γ⁻¹ = Γ⁻¹ J(e)`), **`p1btaForm_cross`**
  (the transport back of `(e × ·) ∘ ζ` is `j ∘` the transport back of `ζ`, `J = jStd`);
* anti-linearity: `p1bta_inv_mem`, **`p1bta_form_mem`**, `p1bta_isUnit_of_small`,
  **`p1bta_isAntiOff`**, **`p1btaF_mem_formsSub`** (on the ball, forms anti-linear along
  `ex(u, η)` go to the fibre at `u`);
* witness: `p1bta_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The radial direction and the cross product -/

section Radial

/-- `retr` is constant on the ray through a point of `S²`. -/
theorem p1bta_retr_ray (y : S2) {t : ℝ} (ht : 0 < 1 + t) : retr ((1 + t) • (y : E3)) = y := by
  have hne : (1 + t) • (y : E3) ≠ 0 := smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere y)
  rw [retr, dif_pos hne]
  apply Subtype.ext
  change ‖(1 + t) • (y : E3)‖⁻¹ • ((1 + t) • (y : E3)) = y
  rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs, abs_of_pos ht, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul]

/-- **`T retr(y)` vanishes on the radial direction `y`.** -/
theorem p1bta_retrD_self (y : S2) : retrD y (y : E3) = 0 := by
  set L : ℝ →L[ℝ] E3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (y : E3)
  set γ : ℝ → E3 := fun t => (y : E3) + L t
  have hγ : HasFDerivAt γ L 0 := L.hasFDerivAt.const_add _
  have hγ0 : γ 0 = (y : E3) := by simp [γ]
  have hr : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (γ 0) (retrD y) := by
    rw [hγ0]
    exact ((contMDiffAt_retr y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := hr.comp 0 hγ.hasMFDerivAt
  have hev : (retr ∘ γ) =ᶠ[𝓝 0] fun _ => y := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < 1 + 0 by norm_num))
    filter_upwards [this] with t ht
    have e : γ t = (1 + t) • (y : E3) := by
      simp [γ, L, add_smul]
    simp only [Function.comp_apply, e]
    exact p1bta_retr_ray y ht
  have hk : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (retr ∘ γ) 0 0 :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E2)) y 0).congr_of_eventuallyEq hev
  have hu := hc.mfderiv.symm.trans hk.mfderiv
  have := congrArg (fun M : ℝ →L[ℝ] E2 => M 1) hu
  change retrD y (L 1) = (0 : E2) at this
  simpa [L] using this

/-- **`T retr(y) ∘ (y × ·) = j_y ∘ T retr(y)` on all of `ℝ³`.** -/
theorem p1bta_retrD_cross (y : S2) (w : E3) :
    retrD y (crossL (y : E3) w) = jStd.J y (retrD y w) := by
  set w' : E3 := w - inner ℝ (y : E3) w • (y : E3)
  have hy1 : inner ℝ (y : E3) (y : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y]; norm_num
  have hperp : inner ℝ (y : E3) w' = 0 := by
    simp only [w', inner_sub_right, inner_smul_right, hy1, mul_one, sub_self]
  have hw : w = w' + inner ℝ (y : E3) w • (y : E3) := by simp [w']
  have hyy : crossL (y : E3) (y : E3) = 0 := by
    rw [crossL_apply]; simp
  change _ = retrD y (crossL (y : E3) (incD y (retrD y w)))
  rw [hw, map_add (retrD y), map_smul, p1bta_retrD_self, smul_zero, add_zero,
    incD_retrD_of_perp y hperp, map_add, map_smul, hyy, smul_zero, add_zero]

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E3 Q'] [IsManifold 𝓘(ℝ, E3) ∞ Q']
  {q' : Q'} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The projection `T retr` intertwines `y × ·` and `j`** on the representatives of forms with
values in `ℝ³`. -/
theorem p1bta_retOp_X {A : SectionAtlas (E := E2) sphere3 ncMU}
    {A' : SectionAtlas (E := E3) sphere3 (fun _ => q')} {τ : Fin A.nd → Fin A'.nd}
    (hτ : ∀ i, A'.center (τ i) = A.center i ∧ A'.ε (τ i) = A.ε i) {ξ' : Form E3 sphere3}
    {v : (fibreBlocks A' δ h0 hmono) 0} (hv : IsFormRep ξ' v) :
    p1bt9RetOp A' A τ 0 (p1bt9XOp A' 0 v) = p1bt9JOp A 0 (p1bt9RetOp A' A τ 0 v) :=
  p1bt9_comm_of_rep (A := A') (A' := A) (p1bt9RetOp A' A τ 0) (p1bt9XOp A' 0) (p1bt9JOp A 0)
    (fun ξ' y => (retrD y).comp (ξ' y))
    (fun ξ' y => (crossL ((show S2 from y) : E3)).comp (ξ' y))
    (fun ξ y => (jStd.J y).comp (ξ y))
    (fun _ _ h => p1bt9RetOp_isFormRep hτ h) (fun _ _ h => p1bt9XOp_isFormRep h)
    (fun _ _ h => p1bt9JOp_isFormRep h)
    (fun _ => funext fun y => ContinuousLinearMap.ext fun _ => p1bta_retrD_cross y _) hv

end Radial

/-! ## 2. The coefficients of the transport in a chart -/

section Coef

variable (J : AlmostComplexStructure E2 S2)

/-- **The transport back in the chart at `z`**:
`G(x, c) = s2Gam(x, c)⁻¹ ∘ D(φ_z ∘ retr)(ψ⁻¹ s2E(x, c)) : ℝ³ → ℝ²`. -/
def p1btaGm (z : S2) (xc : E2 × E2) : E3 →L[ℝ] E2 :=
  Ring.inverse (s2Gam J z xc) ∘L fderiv ℝ (p1bt9fR z) (chartInv z (s2E z xc))

lemma p1bta_chartInv_s2E (z : S2) {xc : E2 × E2} (h : xc ∈ s2Dom z) :
    chartInv z (s2E z xc) = (s2Ex z xc : E3) :=
  congrArg Subtype.val (s2E_symm z h)

/-- `G` is smooth where the transport is invertible. -/
theorem p1bta_contDiffOn_Gm (z : S2) : ContDiffOn ℝ ∞ (p1btaGm J z) (s2Good J z) := by
  refine (contDiffOn_s2GamInv J z).clm_comp fun xc hxc => ?_
  have hdom : xc ∈ s2Dom z := s2Good_sub J z hxc
  have hg : ContDiffWithinAt ℝ ∞ (fun xc => chartInv z (s2E z xc)) (s2Good J z) xc :=
    ((contDiff_chartInv z).comp_contDiffOn ((contDiffOn_s2E z).mono (s2Good_sub J z))) xc hxc
  have hs : s2Ex z xc ∈ (extChartAt 𝓘(ℝ, E2) z).source := hdom
  have hf := p1bt9_contDiffAt_fR z (s2Ex z xc) hs
  have hf' : ContDiffAt ℝ ∞ (fderiv ℝ (p1bt9fR z)) (chartInv z (s2E z xc)) := by
    rw [p1bta_chartInv_s2E z hdom]
    exact hf.fderiv_right (m := ∞) (by simp)
  exact hf'.comp_contDiffWithinAt xc hg

/-- `∑_l e_k*(L b_l) e_l*(w) = e_k*(L w)` for `L : E₃ → E₂`. -/
lemma p1bta_sum_crd {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (L : E →L[ℝ] E') (k : Fin (Module.finrank ℝ E'))
    (w : E) : ∑ l, crd k (L (Module.finBasis ℝ E l)) * crd l w = crd k (L w) := by
  conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, crd, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

variable (z : S2) (ε ε₀ : ℝ)

/-- **The coefficient `(k, l)` of the transport back**, cut off in the point and in `c`:
`χ(p) bump(c) e_k*(G(place p, c) b_l)`. -/
def p1btaG (k : Fin (Module.finrank ℝ E2)) (l : Fin (Module.finrank ℝ E3))
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (p1btaGm J z (s2xc z ε y) (Module.finBasis ℝ E3 l))

lemma p1btaG_zero (k l) : p1btaG J z ε ε₀ k l 0 = 0 := by
  simp only [p1btaG, s2cut, s2pt_zero, chiP_zero, zero_mul]

theorem contDiff_p1btaG (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good J z) (k l) :
    ContDiff ℝ ∞ (p1btaG J z ε ε₀ k l) := by
  obtain ⟨K, hK, hcK, hKU⟩ := s2cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    (isOpen_s2Good.preimage (contDiff_s2xc z ε).continuous) hKU ?_
  exact (crdL k).contDiff.comp_contDiffOn (((p1bta_contDiffOn_Gm J z).comp
    (contDiff_s2xc z ε).contDiffOn fun y hy => hy).clm_apply contDiffOn_const)

variable {J z ε ε₀}

lemma p1btaG_eq (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hp : s2pt y ∈ closedDisc) (hc : ‖s2cv y‖ ≤ ε₀ / 2) (k l) :
    p1btaG J z ε ε₀ k l y = crd k (p1btaGm J z (s2xc z ε y) (Module.finBasis ℝ E3 l)) := by
  rw [p1btaG, s2cut_eq_one hε₀ hp hc, one_mul]

end Coef

/-! ## 3. The map on every level, for any smooth coefficients -/

/-- **Coefficients of a transport on the forms**: for every disc `i` and indices `(k, l)` a
smooth function of `(p, c)` vanishing at `0` (the shape asked by `NcAny.compHVP`). -/
structure P1btaCoef (A : SectionAtlas (E := E2) sphere3 ncMU) (E' : Type) [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] where
  g : Fin A.nd → Fin (Module.finrank ℝ E2) → Fin (Module.finrank ℝ E') →
    (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) → ℝ
  cd : ∀ i k l, ContDiff ℝ ∞ (g i k l)
  g0 : ∀ i k l, g i k l 0 = 0

/-- **The coefficients of the transport back through `ℝ³`**: `p1btaG` in every disc. -/
def p1btaR (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 ncMU) :
    P1btaCoef A E3 where
  g i k l := p1btaG J (A.center i) (A.ε i) (s2BlkEps J A) k l
  cd i k l := contDiff_p1btaG J (A.center i) (A.ε i) _ (s2BlkEps_pos J A) (s2BlkEps_spec J A i) k l
  g0 i k l := p1btaG_zero J (A.center i) (A.ε i) _ k l

section Lvl

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {A : SectionAtlas (E := E2) sphere3 ncMU} (g : P1btaCoef A E')
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (E' A) in
/-- **The pairs `(η, ζ)`**: the blocks of a section of `u*TS²` and the fibre blocks of a form
with values in `E'` (constant atlas `p1nsCst E' A` with the discs of `A`). -/
abbrev p1btaX : ScBanach :=
  (blocks A δ h0 hmono).prod (fibreBlocks (p1nsCst E' A) δ h0 hmono)

/-- The coefficient `g_{ikl}(p, rec_i η)` on level `n`. -/
def p1btaC (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (l : Fin (Module.finrank ℝ E')) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (g.cd i k l) (g.g0 i k l)
    (s2aT δ h0 hmono n) (s2recT hA G δ h0 hmono n v i)

/-- **The transport on level `n`, for a given `η`**: the disc block `(i, d, k)` is
`∑_l g_{ikl}(p, rec_i η) · ζ_{(i, d, l)}`; `0` on the neck blocks (there are none). -/
def p1btaOp (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks (p1nsCst E' A) δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o : Ix A => ∑ l : Fin (Module.finrank ℝ E'),
      (ncBlock_mulL δ h0 hmono n (p1btaC g hA G δ h0 hmono n v o.1 o.2.2 l)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Ix (p1nsCst E' A) => H (2 + n) (Neck.δ_nonneg δ h0 hmono n))
          (o.1, o.2.1, l)).comp (ContinuousLinearMap.fst ℝ _ _))).prod 0

/-- The disc block `(i, d, k)` on level `n`. -/
def p1btaBlk (n : ℕ) (x : (p1btaX E' A δ h0 hmono) n) (o : Ix A) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l : Fin (Module.finrank ℝ E'), ncBlock_mulL δ h0 hmono n
    (p1btaC g hA G δ h0 hmono n x.1 o.1 o.2.2 l) (x.2.1 (o.1, o.2.1, l))

/-- **The transport back on level `n`**, as a map of the pairs. -/
def p1btaL (n : ℕ) (x : (p1btaX E' A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  p1btaOp g hA G δ h0 hmono n x.1 x.2

lemma p1btaL_eq (n : ℕ) (x : (p1btaX E' A δ h0 hmono) n) :
    p1btaL g hA G δ h0 hmono n x =
      ((fun o : Ix A => p1btaBlk g hA G δ h0 hmono n x o),
        (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) =>
          Neck.scCylOff 2 δ h0 hmono) n)) := by
  refine Prod.ext (funext fun o => ?_) rfl
  change (∑ l : Fin (Module.finrank ℝ E'),
      (ncBlock_mulL δ h0 hmono n (p1btaC g hA G δ h0 hmono n x.1 o.1 o.2.2 l)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Ix (p1nsCst E' A) => H (2 + n) (Neck.δ_nonneg δ h0 hmono n))
          (o.1, o.2.1, l)).comp (ContinuousLinearMap.fst ℝ _ _))) x.2 = _
  erw [_root_.sum_apply]
  rfl

lemma contDiff_p1btaC (n : ℕ) (i k l) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => p1btaC g hA G δ h0 hmono n v i k l :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_s2recT hA G δ h0 hmono n i)

/-- **Every level of the transport back is `C^∞`** (jointly in `η` and `ζ`). -/
theorem contDiff_p1btaL (n : ℕ) : ContDiff ℝ ∞ (p1btaL g hA G δ h0 hmono n) := by
  rw [show p1btaL g hA G δ h0 hmono n = fun x => ((fun o : Ix A => p1btaBlk g hA G δ h0 hmono n
      x o), (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) =>
        Neck.scCylOff 2 δ h0 hmono) n)) from funext (p1btaL_eq g hA G δ h0 hmono n)]
  refine (contDiff_pi.2 fun o => ContDiff.sum fun l _ => ?_).prodMk contDiff_const
  exact ((ncBlock_mulL δ h0 hmono n).contDiff.comp
    ((contDiff_p1btaC g hA G δ h0 hmono n _ _ _).comp contDiff_fst)).clm_apply
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Ix (p1nsCst E' A) => H (2 + n) (Neck.δ_nonneg δ h0 hmono n))
      (o.1, o.2.1, l)).contDiff.comp (contDiff_fst.comp contDiff_snd))

/-! ### The blocks pointwise and the levels -/

lemma coeFn_p1btaC (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k l) :
    (H.val (p1btaC g hA G δ h0 hmono n v i k l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      g.g i k l (s2yPt hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (g.cd i k l) (g.g0 i k l) (s2aT δ h0 hmono n)
    (s2recT hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [p1btaC, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

/-- **The disc block `(i, d, k)` pointwise.** -/
lemma coeFn_p1btaBlk (n : ℕ) (x : (p1btaX E' A δ h0 hmono) n) (o : Ix A) :
    (H.val (p1btaBlk g hA G δ h0 hmono n x o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      ∑ l : Fin (Module.finrank ℝ E'),
        g.g o.1 o.2.2 l (s2yPt hA G δ h0 hmono n x.1 o.1 p) * H.val (x.2.1 (o.1, o.2.1, l)) p := by
  filter_upwards [s2_coeFn_sumH fun l : Fin (Module.finrank ℝ E') => ncBlock_mulL δ h0 hmono n
      (p1btaC g hA G δ h0 hmono n x.1 o.1 o.2.2 l) (x.2.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l : Fin (Module.finrank ℝ E') => ncBlock_val_mulL δ h0 hmono n
      (p1btaC g hA G δ h0 hmono n x.1 o.1 o.2.2 l) (x.2.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l : Fin (Module.finrank ℝ E') =>
      coeFn_p1btaC g hA G δ h0 hmono n x.1 o.1 o.2.2 l] with p h1 h2 h3
  rw [p1btaBlk, h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h2 l, h3 l]

lemma p1btaX_toBase (n : ℕ) (x : (p1btaX E' A δ h0 hmono) n) :
    (p1btaX E' A δ h0 hmono).toBase n x =
      ((blocks A δ h0 hmono).toBase n x.1,
        (fibreBlocks (p1nsCst E' A) δ h0 hmono).toBase n x.2) :=
  ScBanach.prod_toBase _ _ n x

/-- **The transport back on level `n` agrees with level `0` along the inclusions.** -/
theorem toBase_p1btaL (n : ℕ) (x : (p1btaX E' A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1btaL g hA G δ h0 hmono n x) =
      p1btaL g hA G δ h0 hmono 0 ((p1btaX E' A δ h0 hmono).toBase n x) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase n _ o).trans (Lp.ext ?_)
  rw [p1btaL_eq, p1btaL_eq]
  filter_upwards [coeFn_p1btaBlk g hA G δ h0 hmono n x o,
    coeFn_p1btaBlk g hA G δ h0 hmono 0 ((p1btaX E' A δ h0 hmono).toBase n x) o] with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [p1btaX_toBase]
  have e : s2yPt hA G δ h0 hmono n x.1 o.1 p =
      s2yPt hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n x.1) o.1 p := by
    simp only [s2yPt, val_recOp_toBase n x.1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [e]
  dsimp only
  rw [val_fibre_toBase (A := p1nsCst E' A) n x.2 (o.1, o.2.1, l)]

/-- **The transport back on level `0`**, a map `p1btaX → fibreBlocks A`. -/
def p1btaF : (p1btaX E' A δ h0 hmono) 0 → (fibreBlocks A δ h0 hmono) 0 :=
  p1btaL g hA G δ h0 hmono 0

/-- **The transport back has `C^∞` level maps.** -/
theorem lvl_p1btaF : LacLvl (E := p1btaX E' A δ h0 hmono) (F := fibreBlocks A δ h0 hmono)
    (p1btaF g hA G δ h0 hmono) where
  mem m x := ⟨p1btaL g hA G δ h0 hmono m x, toBase_p1btaL g hA G δ h0 hmono m x⟩
  cd m := by
    have e : levelMap (p1btaF g hA G δ h0 hmono) m = p1btaL g hA G δ h0 hmono m :=
      funext fun x => levelMap_eq_of_toBase_eq (toBase_p1btaL g hA G δ h0 hmono m x)
    rw [e]
    exact contDiff_p1btaL g hA G δ h0 hmono m

/-- **The transport back is sc-smooth** in `(η, ζ)` on every open set. -/
theorem p1btaF_isScSmooth {U : Set ((p1btaX E' A δ h0 hmono) 0)} (hU : IsOpen U) :
    IsScSmooth U (p1btaF g hA G δ h0 hmono) :=
  (lvl_p1btaF g hA G δ h0 hmono).isScSmooth hU

/-- On level `0` the map is the linear map `p1btaOp 0 η` applied to `ζ`. -/
lemma p1btaF_apply (v : (blocks A δ h0 hmono) 0) (w : (fibreBlocks (p1nsCst E' A) δ h0 hmono) 0) :
    p1btaF g hA G δ h0 hmono (v, w) = p1btaOp g hA G δ h0 hmono 0 v w := rfl

end Lvl

/-! ## 4. The representatives -/

section Rep

variable (J : AlmostComplexStructure E2 S2)

/-- **The transport back on the forms**: `ζ ↦ Γ(ex(u, η)(y), y)⁻¹ ∘ T retr(ex(u, η)(y)) ∘ ζ(y)`
at `u = id`. -/
def p1btaForm (η : Section E2 sphere3) (ζ : Form E3 sphere3) : Form E2 sphere3 := fun y =>
  Ring.inverse (ncM_localAddition.transport J (ncMU y) (η y)) ∘L
    ((retrD (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp (ζ y))

/-- **The coefficient matrix `G` applied**: where `(x, c̃ x) ∈ s2Dom z`, with `q = ψ⁻¹ x` and
`e = ex(q, η q)`, `G(x, c̃ x) w = Γ_{q → z} Γ(e, q)⁻¹ T retr(e) w`. -/
theorem p1bta_Gm_apply (z : S2) (η : Section E2 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z) (w : E3) :
    p1btaGm J z (x, s2C z η x) w =
      tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x)
        (Ring.inverse (ncM_localAddition.transport J (ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x))
          (η ((extChartAt 𝓘(ℝ, E2) z).symm x)))
          (retrD (ncM_localAddition.ex ⟨ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x),
            η ((extChartAt 𝓘(ℝ, E2) z).symm x)⟩) w)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set q := ψ.symm x
  set e : S2 := ncM_localAddition.ex ⟨ncMU q, η q⟩
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have he : s2Ex z (x, s2C z η x) = e := s2Ex_s2C z η x
  have hes : e ∈ ψ.source := by rw [← he]; exact hdom
  have hG : s2Gam J z (x, s2C z η x) = (s2TccUnit z e hes : E2 →L[ℝ] E2) *
      ncM_localAddition.transport J q (η q) * ((s2TccUnit z q hq)⁻¹ : (E2 →L[ℝ] E2)ˣ) := by
    rw [s2Gam_eq J z hdom]
    change _ = (tangentCoordChange 𝓘(ℝ, E2) e z e).comp
      ((ncM_localAddition.transport J q (η q)).comp (tangentCoordChange 𝓘(ℝ, E2) z q q))
    simp only [s2C_tcc, he]
    rfl
  have hinv : Ring.inverse (s2Gam J z (x, s2C z η x)) =
      (tangentCoordChange 𝓘(ℝ, E2) q z q).comp
        ((Ring.inverse (ncM_localAddition.transport J q (η q))).comp
          (tangentCoordChange 𝓘(ℝ, E2) z e e)) := by
    rw [hG, s2_inverse_conj, inv_inv]
    rfl
  have hpt : chartInv z (s2E z (x, s2C z η x)) = (e : E3) := by
    rw [p1bta_chartInv_s2E z hdom, he]
  simp only [p1btaGm, ContinuousLinearMap.comp_apply]
  rw [hpt, p1bt9_fderiv_fR z e hes, hinv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [s2_tcc_inv z e hes]
  rfl

/-- **The transport back read in the chart at `z`**: where `(x, c̃ x) ∈ s2Dom z`, the form
`p1btaForm J η ζ` read at `q = ψ⁻¹ x` is `G(x, c̃ x) ∘ ζ(q) ∘ T_{z → q}`. -/
theorem p1bta_formAt_eq (z : S2) (η : Section E2 sphere3) (ζ : Form E3 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z) :
    formAt ncMU z (p1btaForm J η ζ) ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      (p1btaGm J z (x, s2C z η x)).comp
        (formAt (fun _ => (0 : E3)) z ζ ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x
  refine ContinuousLinearMap.ext fun v => ?_
  have hc := p1bt8_formAt_const (X := sphere3) (u := fun _ : sphere3.S => (0 : E3)) (fun _ => rfl)
    z ζ q v
  rw [ContinuousLinearMap.comp_apply]
  erw [hc]
  rw [p1bta_Gm_apply J z η hdom]
  rfl

variable {J} {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The pointwise identity behind `p1bta_isFormRep`, at a point `x` of the closed disc. -/
lemma p1bta_block_pt (η : Section E2 sphere3) (ζ : Form E3 sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) {x : ℝ × ℝ} (hxc : x ∈ closedDisc)
    (hsm : ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x)‖ ≤ s2BlkEps J A / 2) :
    ∑ l : Fin (Module.finrank ℝ E3), p1btaG J (A.center i) (A.ε i) (s2BlkEps J A) k l
        (Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x) *
        formDiscRep (p1nsCst E3 A) i d l ζ x =
      formDiscRep A i d k (p1btaForm J η ζ) x := by
  set y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
    Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x
  have hε₀ := s2BlkEps_pos J A
  have hpt : s2pt y = x := s2pt_aPt hxc _
  have hcv : s2cv y = s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x) := by
    rw [s2cv_elim]
    simp only [cU_eq_s2C]
    exact ncAny_vec_crd _
  have hxy : s2xc (A.center i) (A.ε i) y = (sphere3.place (A.center i) (A.ε i) x,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) := by
    change (sphere3.place (A.center i) (A.ε i) (s2pt y), s2cv y) = _
    rw [hpt, hcv]
  have hsm' : ‖s2cv y‖ ≤ s2BlkEps J A / 2 := by rw [hcv]; exact hsm
  have hpy : s2pt y ∈ closedDisc := by rw [hpt]; exact hxc
  have hdom := (s2BlkEps_spec J A i x (closedDisc_sub_KP hxc) _
    (hsm.trans (by linarith))).1
  have hG : ∀ l, p1btaG J (A.center i) (A.ε i) (s2BlkEps J A) k l y =
      crd k (p1btaGm J (A.center i) (sphere3.place (A.center i) (A.ε i) x,
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) (Module.finBasis ℝ E3 l)) :=
    fun l => (p1btaG_eq (J := J) (z := A.center i) (ε := A.ε i) hε₀ hpy hsm' k l).trans
      (by rw [hxy])
  simp only [hG, formDiscRep]
  have e := p1bta_formAt_eq J (A.center i) η ζ hdom
  change _ = discCut x * crd k (formAt ncMU (A.center i) (p1btaForm J η ζ)
    ((extChartAt 𝓘(ℝ, E2) (A.center i)).symm (sphere3.place (A.center i) (A.ε i) x))
    (EuclideanSpace.single d 1))
  erw [e]
  rw [ContinuousLinearMap.comp_apply, ← p1bta_sum_crd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm]
  rfl

variable {hA G}

/-- **The transport back represents `p1btaForm` for small `η`**: if `v` represents `η` with
`‖c̃_i(place p)‖ ≤ ε₀/2` on the closed discs and `w` represents the form `ζ` with values in `ℝ³`,
then `p1btaF (v, w)` represents `Γ(ex(u, η), u)⁻¹ ∘ T retr ∘ ζ`. -/
theorem p1bta_isFormRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ closedDisc,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A / 2)
    {ζ : Form E3 sphere3} {w : (fibreBlocks (p1nsCst E3 A) δ h0 hmono) 0}
    (hw : IsFormRep ζ w) :
    IsFormRep (p1btaForm J η ζ) (p1btaF (p1btaR J A) hA G δ h0 hmono (v, w)) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  change (H.val ((p1btaL (p1btaR J A) hA G δ h0 hmono 0 (v, w)).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [p1btaL_eq]
  filter_upwards [coeFn_p1btaBlk (p1btaR J A) hA G δ h0 hmono 0 (v, w) (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun l : Fin (Module.finrank ℝ E3) => hw.1 i d l, ae_disc_or_ext]
    with x h1 h2 h3 h4
  rw [h1]
  have h3' : ∀ l : Fin (Module.finrank ℝ E3),
      (H.val (w.1 (i, d, l)) : ℝ × ℝ → ℝ) x = formDiscRep (p1nsCst E3 A) i d l ζ x := h3
  simp only [h3']
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : s2yPt hA G δ h0 hmono 0 v i x =
        Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x := by
      simp only [s2yPt, h2, chiP_eq_one hxc, one_mul]
      rfl
    rw [hy]
    exact p1bta_block_pt η ζ i d k hxc (hsmall i x hxc)
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul, mul_zero, Finset.sum_const_zero]

/-- **On the ball `‖v‖ < s2Rad J A`** the transport back represents `p1btaForm`. -/
theorem p1bta_isFormRep_ball {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (hv : ‖v‖ < s2Rad J A)
    {ζ : Form E3 sphere3} {w : (fibreBlocks (p1nsCst E3 A) δ h0 hmono) 0}
    (hw : IsFormRep ζ w) :
    IsFormRep (p1btaForm J η ζ) (p1btaF (p1btaR J A) hA G δ h0 hmono (v, w)) :=
  p1bta_isFormRep hr (fun i p hp => s2_small_of_norm_lt J hc hr hv i p (closedDisc_sub_KP hp)) hw

end Rep

/-! ## 5. Anti-linearity -/

section Anti

variable (J : AlmostComplexStructure E2 S2)

/-- **`Γ⁻¹` is complex linear**: where `Γ = Γ(ex(u, η)(y), y)` is invertible,
`J(y) Γ⁻¹ = Γ⁻¹ J(ex(u, η)(y))`. -/
theorem p1bta_inv_comm (η : Section E2 sphere3) (y : sphere3.S)
    (h : IsUnit (ncM_localAddition.transport J (ncMU y) (η y))) (x : E2) :
    J.J (ncMU y) (Ring.inverse (ncM_localAddition.transport J (ncMU y) (η y)) x) =
      Ring.inverse (ncM_localAddition.transport J (ncMU y) (η y))
        (J.J (ncM_localAddition.ex ⟨ncMU y, η y⟩) x) := by
  obtain ⟨U, hU⟩ := h
  have hc := ncM_localAddition.transport_comp_J J (ncMU y) (η y)
  rw [← hU] at hc
  have hinv : ∀ x, (↑U⁻¹ : E2 →L[ℝ] E2) ((U : E2 →L[ℝ] E2) x) = x := fun x => by
    change ((↑U⁻¹ * ↑U : E2 →L[ℝ] E2)) x = x
    rw [Units.inv_mul]; rfl
  have hinv' : ∀ x, (U : E2 →L[ℝ] E2) ((↑U⁻¹ : E2 →L[ℝ] E2) x) = x := fun x => by
    change ((↑U * ↑U⁻¹ : E2 →L[ℝ] E2)) x = x
    rw [Units.mul_inv]; rfl
  rw [← hU, Ring.inverse_unit]
  have h1 := congrArg (fun L => L ((↑U⁻¹ : E2 →L[ℝ] E2) x)) hc
  simp only [ContinuousLinearMap.comp_apply, hinv'] at h1
  rw [← h1, hinv]

/-- **`Γ⁻¹` keeps anti-linearity**: where `Γ(ex(u, η)(y), y)` is invertible and `L` is anti-linear
for `(j_y, J(ex(u, η)(y)))`, `Γ⁻¹ ∘ L` is anti-linear for `(j_y, J(y))`. -/
theorem p1bta_inv_mem (η : Section E2 sphere3) (y : sphere3.S)
    (h : IsUnit (ncM_localAddition.transport J (ncMU y) (η y))) {L : E2 →L[ℝ] E2}
    (hL : L ∈ sphere3.antiLinearForms J (ncM_localAddition.ex ⟨ncMU y, η y⟩) y) :
    Ring.inverse (ncM_localAddition.transport J (ncMU y) (η y)) ∘L L ∈
      sphere3.antiLinearForms J (ncMU y) y := by
  have hd := (NodalSurface.mem_antiLinearForms J sphere3).1 hL
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  rw [p1bta_inv_comm J η y h, hd v, map_neg]

/-- **The transport back keeps anti-linearity**: where `Γ(ex(u, η)(y), y)` is invertible and
`T retr ∘ ζ(y)` is anti-linear for `(j_y, J(ex(u, η)(y)))`, the form `p1btaForm J η ζ` is
anti-linear at `y` for `(j_y, J(y))`. -/
theorem p1bta_form_mem (η : Section E2 sphere3) (ζ : Form E3 sphere3) (y : sphere3.S)
    (h : IsUnit (ncM_localAddition.transport J (ncMU y) (η y)))
    (hζ : (retrD (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp (ζ y) ∈
      sphere3.antiLinearForms J (ncM_localAddition.ex ⟨ncMU y, η y⟩) y) :
    p1btaForm J η ζ y ∈ sphere3.antiLinearForms J (ncMU y) y :=
  p1bta_inv_mem J η y h hζ

/-- **The transport back intertwines `x × ·` and `j`** (for `J = jStd`): where
`Γ(e, y)` is invertible, `e = ex(u, η)(y)`, the transport back of `(e × ·) ∘ ζ(y)` is
`j_y ∘` the transport back of `ζ(y)`. -/
theorem p1btaForm_cross (η : Section E2 sphere3) (ζ : Form E3 sphere3) (y : sphere3.S)
    (h : IsUnit (ncM_localAddition.transport jStd (ncMU y) (η y))) :
    p1btaForm jStd η (fun y => (crossL ((ncM_localAddition.ex ⟨ncMU y, η y⟩ : S2) : E3)).comp
      (ζ y)) y = (jStd.J (ncMU y)).comp (p1btaForm jStd η ζ y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [p1btaForm, ContinuousLinearMap.comp_apply]
  rw [p1bta_retrD_cross, p1bta_inv_comm jStd η y h]

variable {J} {A : SectionAtlas (E := E2) sphere3 ncMU}

/-- **For small `η` the transport is invertible at every point**: `‖c̃_i(place p)‖ ≤ ε₀` on
every disc `i` and `p ∈ KP`, `ε₀ = s2BlkEps J A`. -/
theorem p1bta_isUnit_of_small (η : Section E2 sphere3)
    (hη : ∀ i, ∀ p ∈ KP,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A)
    (y : sphere3.S) : IsUnit (ncM_localAddition.transport J (ncMU y) (η y)) := by
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
    obtain ⟨hdom, hu⟩ := s2BlkEps_spec J A i p hpK _ (hη i p hpK)
    exact isUnit_transport_of_s2Gam J (A.center i) η hdom hu
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

/-- **The transport back of a form anti-linear along `ex(u, η)` is anti-linear along `u`** for
small `η`. -/
theorem p1bta_isAntiOff (η : Section E2 sphere3)
    (hη : ∀ i, ∀ p ∈ KP,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A)
    {ζ : Form E3 sphere3}
    (hζ : ∀ y : sphere3.S, (retrD (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp (ζ y) ∈
      sphere3.antiLinearForms J (ncM_localAddition.ex ⟨ncMU y, η y⟩) y) :
    IsAntiOff J sphere3 ncMU (p1btaForm J η ζ) :=
  fun y _ => p1bta_form_mem J η ζ y (p1bta_isUnit_of_small η hη y) (hζ y)

variable {hA : DiscsInCharts A} {G : GlueData A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

/-- **On the ball `‖v‖ < s2Rad J A` the transport back takes the representatives of forms
anti-linear along `ex(u, η)` into the representatives of anti-linear forms at `u`.** -/
theorem p1btaF_mem_formsSub {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (hv : ‖v‖ < s2Rad J A)
    {ζ : Form E3 sphere3} {w : (fibreBlocks (p1nsCst E3 A) δ h0 hmono) 0} (hw : IsFormRep ζ w)
    (hζ : ∀ y : sphere3.S, (retrD (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp (ζ y) ∈
      sphere3.antiLinearForms J (ncM_localAddition.ex ⟨ncMU y, η y⟩) y) :
    p1btaF (p1btaR J A) hA G δ h0 hmono (v, w) ∈ formsSub J A δ h0 hmono :=
  ⟨p1btaForm J η ζ, p1bta_isAntiOff η (fun i p hp => (s2_small_of_norm_lt J hc hr hv i p hp).trans
      (by linarith [s2BlkEps_pos J A])) hζ,
    p1bta_isFormRep_ball hc hr hv hw⟩

end Anti

/-! ## 6. The hypotheses are met -/

section Witness

/-- **The hypotheses of `p1bta_isFormRep_ball` and `p1btaF_mem_formsSub` are met together**:
`η = 0` with blocks `v = 0` (in the ball `‖v‖ < s2Rad J A`) and `ζ = 0` with blocks `w = 0`. -/
theorem p1bta_witness (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 ncMU)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsContSection ncMU (0 : Section E2 sphere3) ∧
    IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (0 : Section E2 sphere3) 0 ∧
    ‖(0 : (blocks A δ h0 hmono) 0)‖ < s2Rad J A ∧
    IsFormRep (A := p1nsCst E3 A) (δ := δ) (h0 := h0) (hmono := hmono)
      (0 : Form E3 sphere3) 0 ∧
    (∀ y : sphere3.S, (retrD (ncM_localAddition.ex ⟨ncMU y, (0 : Section E2 sphere3) y⟩)).comp
      ((0 : Form E3 sphere3) y) ∈ sphere3.antiLinearForms J
        (ncM_localAddition.ex ⟨ncMU y, (0 : Section E2 sphere3) y⟩) y) := by
  refine ⟨isContSection_zero, isRep_zero, by rw [norm_zero]; exact s2Rad_pos J A, isFormRep_zero,
    fun y => ?_⟩
  rw [show (0 : Form E3 sphere3) y = 0 from rfl, ContinuousLinearMap.comp_zero]
  exact Submodule.zero_mem _

end Witness

end GWMemoir
