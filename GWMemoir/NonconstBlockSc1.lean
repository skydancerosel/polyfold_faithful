import GWMemoir.NonconstBlock
import GWMemoir.SobolevCompC1

/-!
# The section at a nonconstant complex structure is sc¹

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
in the instance of `GWMemoir.NonconstSection` (`sphere3`, `Q = ℝ⁴`, `J = jR4`, `u ≡ 0`, `ex = +`),
for the block representative `ncBlock_F` of `f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` (`GWMemoir.NonconstBlock`).

The only nonlinear ingredient of `ncBlock_FL n` is the composition `u ↦ g ∘ u` on
`H^{3+n,δ_n}` with the matrix entries `g` of `M₁`, `M₂`; it is `C¹` with derivative
`h ↦ g'(u) h` (`SobAlg.CompC1.hasFDerivAt_compH`).  With the product rule for the continuous
bilinear product `H^{3+n} × H^{2+n} → H^{2+n}`:

* **`ncBlock_hasFDerivAt_FL`**: every level map `ncBlock_FL n` is Fréchet differentiable, with
  derivative `ncBlock_DFL n v`;
* **`ncBlock_continuous_DFL`**: `(v, h) ↦ DF_n(v) h` is continuous;
* `ncBlock_DFL_mem`: on the sc-subspaces, `DF_n(v)` maps sections of class `(3+n, δ_n)` to forms
  of class `(2+n, δ_n)` (the difference quotients do, and the fibre is closed);
* **`ncBlock_isSc1`**: `ncBlock_F` is sc¹ (Definition 1.1.15 of the book), by Proposition 1.2.1
  (`IsSc1Levels.isSc1With`), with `Df(v) = DF_0(v)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Two general facts -/

section General

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- If `f` maps a subspace `S` into a closed subspace `C`, its derivative at a point of `S` maps
`S` into `C` (limit of the difference quotients). -/
lemma ncBlock_deriv_mem {f : X → Y} {L : X →L[ℝ] Y} {x h : X} {S : Submodule ℝ X}
    {C : Submodule ℝ Y} (hC : IsClosed (C : Set Y)) (hf : HasFDerivAt f L x) (hx : x ∈ S)
    (hh : h ∈ S) (hmaps : ∀ y ∈ S, f y ∈ C) : L h ∈ C := by
  have hl : HasDerivAt (fun s : ℝ => x + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have hf' : HasFDerivAt f L (x + (0 : ℝ) • h) := by simpa using hf
  have hg : HasDerivAt (fun s : ℝ => f (x + s • h)) (L h) 0 := hf'.comp_hasDerivAt (0 : ℝ) hl
  refine hC.mem_of_tendsto hg.tendsto_slope_zero (Eventually.of_forall fun t => ?_)
  refine C.smul_mem _ (C.sub_mem (hmaps _ (S.add_mem hx (S.smul_mem _ hh))) ?_)
  simpa using hmaps x hx

/-- A derivative into a subspace, read in the ambient space. -/
lemma ncBlock_hasFDerivAt_subtype {C : Submodule ℝ Y} {φ : X → C} {L : X →L[ℝ] C} {x : X}
    (h : HasFDerivAt (fun y => (φ y : Y)) (C.subtypeL.comp L) x) : HasFDerivAt φ L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  rw [← Asymptotics.isLittleO_norm_left] at h ⊢
  exact h

end General

/-! ## 2. The derivative of the multiplication by `M(T v)` -/

section MulFormDeriv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {M : ℝ → E →L[ℝ] E} (hM : ContDiff ℝ ∞ M) (hM0 : M 0 = 0) (lam : E →L[ℝ] ℝ)

/-- The derivative of `v ↦ g_{kk'} ∘ T_i v`: `h ↦ g'_{kk'}(T_i v) · T_i h`. -/
def ncBlock_dcoefH (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k k' : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (SobAlg.CompC1.dComp (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_ncBlock_g hM k k') (ncBlock_evalL hT G δ h0 hmono n lam i v)).comp
      (ncBlock_evalL hT G δ h0 hmono n lam i)

lemma ncBlock_hasFDerivAt_coefH (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k k' : Fin (Module.finrank ℝ E)) :
    HasFDerivAt (fun v => ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v i k k')
      (ncBlock_dcoefH hT G δ h0 hmono hM lam n v i k k') v :=
  (SobAlg.CompC1.hasFDerivAt_compH (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_ncBlock_g hM k k') (ncBlock_g_zero hM0 k k')
    (ncBlock_evalL hT G δ h0 hmono n lam i v)).comp v
      (ncBlock_evalL hT G δ h0 hmono n lam i).hasFDerivAt

/-- The block `o` of the derivative in `v` of `M(T v) w`, for a given `w`. -/
def ncBlock_dMulBlock (n : ℕ) (v : (blocks A δ h0 hmono) n) (w : (fibreBlocks A δ h0 hmono) n)
    (o : Ix A) : (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ k', ((ncBlock_mulL δ h0 hmono n).flip (w.1 (o.1, o.2.1, k'))).comp
    (ncBlock_dcoefH hT G δ h0 hmono hM lam n v o.1 o.2.2 k')

/-- **The derivative in `v` of `M(T v) w`**, for a given `w`. -/
def ncBlock_dMulFormL (n : ℕ) (v : (blocks A δ h0 hmono) n) (w : (fibreBlocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => ncBlock_dMulBlock hT G δ h0 hmono hM lam n v w o).prod 0

variable (hnn : IsEmpty (Fin A.nn))

include hnn in
/-- **The product rule**: for a bounded operator `r`, `v ↦ M(T v) (r v)` has derivative
`h ↦ M(T v) (r h) + (∂_v M(T v)) h (r v)`. -/
theorem ncBlock_hasFDerivAt_mulForm (n : ℕ)
    (r : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n) (v : (blocks A δ h0 hmono) n) :
    HasFDerivAt (fun v => ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n v (r v))
      ((ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n v).comp r +
        ncBlock_dMulFormL hT G δ h0 hmono hM lam n v (r v)) v := by
  have hb : ∀ o : Ix A, HasFDerivAt
      (fun v => ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n v o (r v))
      (∑ k', (((ncBlock_mulL δ h0 hmono n).precompR _
        (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
          (((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp
            (ContinuousLinearMap.fst ℝ _ _)).comp r)) +
        (ncBlock_mulL δ h0 hmono n).precompL _
          (ncBlock_dcoefH hT G δ h0 hmono hM lam n v o.1 o.2.2 k')
          ((r v).1 (o.1, o.2.1, k')))) v := by
    intro o
    have e : (fun v => ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n v o (r v)) = fun v =>
        ∑ k', ncBlock_mulL δ h0 hmono n (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
          ((r v).1 (o.1, o.2.1, k')) := by
      funext v
      rw [ncBlock_mulBlock, _root_.sum_apply]
      rfl
    rw [e]
    refine HasFDerivAt.fun_sum fun k' _ => ?_
    exact (ncBlock_mulL δ h0 hmono n).hasFDerivAt_of_bilinear
      (ncBlock_hasFDerivAt_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
      (((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp
        (ContinuousLinearMap.fst ℝ _ _)).comp r).hasFDerivAt
  have h1 := hasFDerivAt_pi.2 hb
  have h2 := h1.prodMk (hasFDerivAt_const
    (ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n v (r v)).2 v)
  refine (h2.congr_fderiv ?_ :)
  refine ContinuousLinearMap.ext fun h => Prod.ext (funext fun o => ?_)
    (funext fun jk => isEmptyElim jk.1)
  refine Eq.trans ?_ (show ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n v o (r h) +
    ncBlock_dMulBlock hT G δ h0 hmono hM lam n v (r v) o h = _ from rfl)
  rw [ncBlock_mulBlock, ncBlock_dMulBlock, _root_.sum_apply, _root_.sum_apply,
    ← Finset.sum_add_distrib, ContinuousLinearMap.prod_apply]
  dsimp only
  rw [ContinuousLinearMap.pi_apply, _root_.sum_apply]
  rfl

/-- The derivative in `v` is continuous in `(v, w, h)`. -/
theorem ncBlock_continuous_dMulFormL (n : ℕ) :
    Continuous fun p : (blocks A δ h0 hmono) n × (fibreBlocks A δ h0 hmono) n ×
        (blocks A δ h0 hmono) n =>
      ncBlock_dMulFormL hT G δ h0 hmono hM lam n p.1 p.2.1 p.2.2 := by
  have hd : ∀ i k k', Continuous fun p : (blocks A δ h0 hmono) n × (fibreBlocks A δ h0 hmono) n ×
      (blocks A δ h0 hmono) n => ncBlock_dcoefH hT G δ h0 hmono hM lam n p.1 i k k' :=
    fun i k k' => ((SobAlg.CompC1.continuous_dComp _ _ _).comp
      ((ncBlock_evalL hT G δ h0 hmono n lam i).continuous.comp continuous_fst)).clm_comp
        continuous_const
  have hb : ∀ o : Ix A, Continuous fun p : (blocks A δ h0 hmono) n ×
      (fibreBlocks A δ h0 hmono) n × (blocks A δ h0 hmono) n =>
        ncBlock_dMulBlock hT G δ h0 hmono hM lam n p.1 p.2.1 o := fun o =>
    continuous_finsetSum _ fun k' _ =>
      (((ncBlock_mulL δ h0 hmono n).flip.continuous.comp
        ((continuous_apply (o.1, o.2.1, k')).comp
          (continuous_fst.comp (continuous_fst.comp continuous_snd))))).clm_comp
        (hd o.1 o.2.2 k')
  have e : (fun p : (blocks A δ h0 hmono) n × (fibreBlocks A δ h0 hmono) n ×
      (blocks A δ h0 hmono) n => ncBlock_dMulFormL hT G δ h0 hmono hM lam n p.1 p.2.1 p.2.2) =
        fun p => ((fun o : Ix A => ncBlock_dMulBlock hT G δ h0 hmono hM lam n p.1 p.2.1 o p.2.2),
          (ncBlock_dMulFormL hT G δ h0 hmono hM lam n p.1 p.2.1 p.2.2).2) := by
    funext p
    exact Prod.ext (funext fun o => rfl) rfl
  rw [e]
  exact Continuous.prodMk (continuous_pi fun o => (hb o).clm_apply
    (continuous_snd.comp continuous_snd)) continuous_const

end MulFormDeriv

/-! ## 3. The derivative of the section on every level -/

section Section

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `R` and `P R` on level `n`. -/
abbrev ncBlock_R (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  rOpL sphere3_chartsOnto G δ h0 hmono n

abbrev ncBlock_PR (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ncBlock_twL δ h0 hmono n).comp (rOpL sphere3_chartsOnto G δ h0 hmono n)

/-- **The derivative of the section on level `n`** at `v`:
`D₀ + ½ (M₁(T v) R + ∂_v M₁ (R v) + M₂(T v) P R + ∂_v M₂ (P R v))`, `D₀ = linOpL` at `J(0)`. -/
def ncBlock_DFL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  linOpL sphere3_chartsOnto G δ h0 hmono n (jR4.J 0) + (1 / 2 : ℝ) •
    (((ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1 ncBlock_M1_zero (pr4 2)
        n v).comp (ncBlock_R G δ h0 hmono n) +
      ncBlock_dMulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1 (pr4 2) n v
        (ncBlock_R G δ h0 hmono n v)) +
    ((ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2 ncBlock_M2_zero (pr4 2)
        n v).comp (ncBlock_PR G δ h0 hmono n) +
      ncBlock_dMulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2 (pr4 2) n v
        (ncBlock_PR G δ h0 hmono n v)))

/-- **Every level map of the section is differentiable**, with derivative `ncBlock_DFL`. -/
theorem ncBlock_hasFDerivAt_FL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    HasFDerivAt (ncBlock_FL G δ h0 hmono n) (ncBlock_DFL G δ h0 hmono n v) v := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have h1 := ncBlock_hasFDerivAt_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) hnn n (ncBlock_R G δ h0 hmono n) v
  have h2 := ncBlock_hasFDerivAt_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2
    ncBlock_M2_zero (pr4 2) hnn n (ncBlock_PR G δ h0 hmono n) v
  exact (linOpL sphere3_chartsOnto G δ h0 hmono n (jR4.J 0)).hasFDerivAt.add
    ((h1.add h2).const_smul (1 / 2 : ℝ))

/-- **The derivative is continuous** in `(v, h)`. -/
theorem ncBlock_continuous_DFL (n : ℕ) :
    Continuous fun p : (blocks A δ h0 hmono) n × (blocks A δ h0 hmono) n =>
      ncBlock_DFL G δ h0 hmono n p.1 p.2 := by
  have hR := (ncBlock_R G δ h0 hmono n).continuous
  have hP := (ncBlock_PR G δ h0 hmono n).continuous
  have a1 := (ncBlock_continuous_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) n).comp (continuous_fst.prodMk (hR.comp continuous_snd))
  have a2 := (ncBlock_continuous_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2
    ncBlock_M2_zero (pr4 2) n).comp (continuous_fst.prodMk (hP.comp continuous_snd))
  have b1 := (ncBlock_continuous_dMulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    (pr4 2) n).comp (continuous_fst.prodMk ((hR.comp continuous_fst).prodMk continuous_snd))
  have b2 := (ncBlock_continuous_dMulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2
    (pr4 2) n).comp (continuous_fst.prodMk ((hP.comp continuous_fst).prodMk continuous_snd))
  exact ((linOpL sphere3_chartsOnto G δ h0 hmono n (jR4.J 0)).continuous.comp continuous_snd).add
    (((a1.add b1).add (a2.add b2)).const_smul (1 / 2 : ℝ))

/-- **On the sc-subspaces the derivative maps sections of class `(3+n, δ_n)` to forms of class
`(2+n, δ_n)`.** -/
theorem ncBlock_DFL_mem (n : ℕ) {v h : (blocks A δ h0 hmono) n}
    (hv : v ∈ (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n)
    (hh : h ∈ (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n) :
    ncBlock_DFL G δ h0 hmono n v h ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) n :=
  ncBlock_deriv_mem ((fibreBlocks A δ h0 hmono).isClosed_levelSub
    (isClosed_fibreSpace jR4 A δ h0 hmono) n) (ncBlock_hasFDerivAt_FL G δ h0 hmono n v) hv hh
    fun y hy => ncBlock_FL_mem_level G δ h0 hmono n ⟨y, hy⟩

/-- The derivative on level `n`, between the levels of the sc-subspaces. -/
def ncBlock_DLn (n : ℕ) (v : (secSc A δ h0 hmono) n) :
    (secSc A δ h0 hmono) n →L[ℝ] (fibSc jR4 A δ h0 hmono) n :=
  ((ncBlock_DFL G δ h0 hmono n v.1).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL).codRestrict _
    fun h => ncBlock_DFL_mem G δ h0 hmono n v.2 h.2

/-- The level operators `Dl m x = DF_m(x)` (`x ∈ E_{m+1}`) of Proposition 1.2.1. -/
def ncBlock_Dl (m : ℕ) (x : (secSc A δ h0 hmono) (m + 1)) :
    (secSc A δ h0 hmono) m →L[ℝ] (fibSc jR4 A δ h0 hmono) m :=
  ncBlock_DLn G δ h0 hmono m ((secSc A δ h0 hmono).incl m x)

/-- The derivative of `F : E_{m+1} → F_m` at `x`. -/
theorem ncBlock_hasFDerivAt_level (m : ℕ) (x : (secSc A δ h0 hmono) (m + 1)) :
    HasFDerivAt (fun y => ncBlock_Fn G δ h0 hmono m ((secSc A δ h0 hmono).incl m y))
      ((ncBlock_Dl G δ h0 hmono m x).comp ((secSc A δ h0 hmono).incl m)) x := by
  apply ncBlock_hasFDerivAt_subtype
    (C := (fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) m)
  have hl : HasFDerivAt (fun y : (secSc A δ h0 hmono) (m + 1) =>
      (blocks A δ h0 hmono).incl m y.1) (((blocks A δ h0 hmono).incl m).comp
        ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) (m + 1)).subtypeL) x :=
    (((blocks A δ h0 hmono).incl m).comp
      ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) (m + 1)).subtypeL).hasFDerivAt
  have h := (ncBlock_hasFDerivAt_FL G δ h0 hmono m ((blocks A δ h0 hmono).incl m x.1)).comp x hl
  refine h.congr_fderiv ?_
  ext y : 1
  rfl

/-- The value of `Dl m x h` in the fibre blocks. -/
theorem ncBlock_val_Dl (m : ℕ) (x : (secSc A δ h0 hmono) (m + 1)) (h : (secSc A δ h0 hmono) m) :
    ((ncBlock_Dl G δ h0 hmono m x h).1 : (fibreBlocks A δ h0 hmono) m) =
      ncBlock_DFL G δ h0 hmono m ((blocks A δ h0 hmono).incl m x.1) h.1 :=
  rfl

/-- `(x, h) ↦ Dl m x h` is continuous. -/
theorem ncBlock_continuous_Dl (m : ℕ) :
    Continuous fun p : (secSc A δ h0 hmono) (m + 1) × (secSc A δ h0 hmono) m =>
      ncBlock_Dl G δ h0 hmono m p.1 p.2 := by
  have h1 : Continuous fun p : (secSc A δ h0 hmono) (m + 1) × (secSc A δ h0 hmono) m =>
      (p.1.1 : (blocks A δ h0 hmono) (m + 1)) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : (secSc A δ h0 hmono) (m + 1) × (secSc A δ h0 hmono) m =>
      (p.2.1 : (blocks A δ h0 hmono) m) :=
    continuous_subtype_val.comp continuous_snd
  have h3 : Continuous fun p : (secSc A δ h0 hmono) (m + 1) × (secSc A δ h0 hmono) m =>
      (blocks A δ h0 hmono).incl m p.1.1 :=
    ((blocks A δ h0 hmono).incl m).continuous.comp h1
  have h4 := h3.prodMk h2
  have hc := Continuous.comp (g := fun q : (blocks A δ h0 hmono) m × (blocks A δ h0 hmono) m =>
    ncBlock_DFL G δ h0 hmono m q.1 q.2) (ncBlock_continuous_DFL G δ h0 hmono m) h4
  refine continuous_induced_rng.2 ?_
  refine hc.congr fun p => ?_
  exact (ncBlock_val_Dl G δ h0 hmono m p.1 p.2).symm

/-- **The level conditions of Proposition 1.2.1** for `ncBlock_F`. -/
theorem ncBlock_isSc1Levels :
    IsSc1Levels (E := secSc A δ h0 hmono) (F := fibSc jR4 A δ h0 hmono) univ
      (ncBlock_F G δ h0 hmono) (ncBlock_Dl G δ h0 hmono) where
  hasFDerivWithinAt m x _ := by
    have e : levelMap (ncBlock_F G δ h0 hmono) m ∘ (secSc A δ h0 hmono).incl m =
        fun y => ncBlock_Fn G δ h0 hmono m ((secSc A δ h0 hmono).incl m y) :=
      funext fun y => ncBlock_levelMap_eq G δ h0 hmono m _
    rw [e]
    exact (ncBlock_hasFDerivAt_level G δ h0 hmono m x).hasFDerivWithinAt
  continuousOn m := (ncBlock_continuous_Dl G δ h0 hmono m).continuousOn

/-- **The section `f = Γ(η, 0)⁻¹ ∂̄_J(η)` at the nonconstant `J = jR4` is sc¹** (Definition 1.1.15
of the book, 2021), on all of `H^{3,δ₀}_c(S², u*TQ)`, with `Df(v) = DF_0(v)`. -/
theorem ncBlock_isSc1 : IsSc1 univ (ncBlock_F G δ h0 hmono) :=
  ⟨_, (ncBlock_isSc1Levels G δ h0 hmono).isSc1With (relOpen_of_isOpen isOpen_univ).isScDomain
    (ncBlock_isSc0 G δ h0 hmono)⟩

/-- **Witness**: the data exist (an atlas and gluing data for `sphere3` at `u ≡ 0` in `ℝ⁴`, the
weights `δ_n = n + 1`), and for them the block representative of `f` is sc⁰ and sc¹, vanishes at
`0`, and represents `f(η)` at every smooth `η`, in particular along `w = g e₂`, where `J(w(y))` is
not constant. -/
theorem ncBlock_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      IsSc0 (secSc A (fun n : ℕ => (n : ℝ) + 1) (by norm_num) (fun a b h => by simpa using h))
        (fibSc jR4 A (fun n : ℕ => (n : ℝ) + 1) (by norm_num) (fun a b h => by simpa using h)) univ
        (ncBlock_F G (fun n : ℕ => (n : ℝ) + 1) (by norm_num) (fun a b h => by simpa using h)) ∧
      IsSc1 univ
        (ncBlock_F G (fun n : ℕ => (n : ℝ) + 1) (by norm_num) (fun a b h => by simpa using h)) ∧
      ncBlock_F G (fun n : ℕ => (n : ℝ) + 1) (by norm_num) (fun a b h => by simpa using h) 0 = 0 ∧
      (∃ y₁ y₂ : sphere3.S, ncJv ncW y₁ ≠ ncJv ncW y₂) ∧
      IsFormRep (ncF ncW) (ncBlock_F G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) ⟨smoothBlocks A _ _ _ contMDiff_ncW,
          smoothBlocks_mem A _ _ _ contMDiff_ncW⟩).1 := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨y₁, y₂, hy⟩ := vcJ_nonconst
  exact ⟨A, G, ncBlock_isSc0 G _ _ _, ncBlock_isSc1 G _ _ _, ncBlock_F_zero G _ _ _,
    ⟨y₁, y₂, by rwa [ncJv_ncW, ncJv_ncW]⟩, ncBlock_F_rep_smooth G _ _ _ contMDiff_ncW⟩

end Section

end GWMemoir
