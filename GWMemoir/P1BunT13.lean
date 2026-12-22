import GWMemoir.Torus4ZX3
import GWMemoir.Torus4ZY3
import GWMemoir.P1BunT11

/-!
# The transfer of forms from the sphere to the two spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66), for the forms on the glued sphere read on the two sides of the node.

The form version of `GWMemoir.Torus4GlobK4`, in the direction opposite to
`GWMemoir.Torus4ZX3.zx_transOut_side`.  For a form `ϖ` on `S²` and a smooth `φ` vanishing near
`e₂`, the form `φ ϖ` is put on the sphere `b` of `twoSpheres` and `0` on the other (`p1bu1Ext`).

* `p1bu1_neckPieceF`: the pieces of the neck block from a disc `(z', ε')` of `S²`, in each
  direction `∂_d`: the coefficient of `t4kk_neckPiece` times the component `d` of
  `D(chart_{z'} ∘ σ)(∂_s)`;
* `p1bu1_in_disc`, `p1bu1_in_neck`: the disc and the neck blocks of `φ ϖ` on the sphere `b`.  The
  neck block reads the form on `∂_s σ` only, and no linearity over the complex structure is used;
* **`p1bu1_transIn_side`**: an sc-operator from the fibre blocks of an atlas of `sphere3` to the
  fibre blocks of an atlas of `twoSpheres` with the standard neck charts, mapping the
  representatives of `ϖ` to those of `φ ϖ` on the sphere `b`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. A form on one of the two spheres -/

section Ext

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The form equal to `ϖ` on the sphere `b` of `twoSpheres` and `0` on the other. -/
def p1bu1Ext (b : Bool) (ϖ : Form E sphere3) : Form E twoSpheres := fun x =>
  t4kkExt (E := E2 →L[ℝ] E) b ϖ x

lemma p1bu1Ext_same (b : Bool) (ϖ : Form E sphere3) (y : S2) :
    p1bu1Ext b ϖ (t4kkι b y) = ϖ y := t4kkExt_same b ϖ y

lemma p1bu1Ext_other {b b' : Bool} (h : b' ≠ b) (ϖ : Form E sphere3) (y : S2) :
    p1bu1Ext b ϖ (t4kkι b' y) = 0 := t4kkExt_other h ϖ y

lemma zwSide_p1bu1Ext (b : Bool) (ϖ : Form E sphere3) : zwSide (t4kkι b) (p1bu1Ext b ϖ) = ϖ :=
  funext fun y => p1bu1Ext_same b ϖ y

lemma zwSide_p1bu1Ext_other {b b' : Bool} (h : b' ≠ b) (ϖ : Form E sphere3) :
    zwSide (t4kkι b') (p1bu1Ext b ϖ) = 0 :=
  funext fun y => p1bu1Ext_other h ϖ y

end Ext

/-! ## 2. The pieces of the neck blocks -/

section NeckPiece

variable {z' : S2} {ε' s₀ S₁ : ℝ} {a : Fin 2}

variable (z' s₀ a) in
/-- The component `d` of `D(chart_{z'} ∘ σ_{s₀, θ_a})(∂_s)`. -/
def p1bu1Jd (d : Fin 2) (y : ℝ × ℝ) : ℝ :=
  (fderiv ℝ (fun y => extChartAt 𝓘(ℝ, E2) z' (t4kkP s₀ (thetaN a) y)) y ((1 : ℝ), (0 : ℝ))) d

lemma p1bu1_contDiffOn_Jd (d : Fin 2) : ContDiffOn ℝ ∞ (p1bu1Jd z' s₀ a d) (t4kkUd z' s₀ a) := by
  intro y hy
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z')
      (t4kkP s₀ (thetaN a) y) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hy.2)
  have h2 : ContDiffAt ℝ ∞ (fun y => extChartAt 𝓘(ℝ, E2) z' (t4kkP s₀ (thetaN a) y)) y :=
    contMDiffAt_iff_contDiffAt.1 (h1.comp y (t4kkP_contMDiff s₀ (thetaN a) y))
  have h3 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun y => extChartAt 𝓘(ℝ, E2) z'
      (t4kkP s₀ (thetaN a) y)) y ((1 : ℝ), (0 : ℝ))) y :=
    (h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.contDiffAt.comp y h3).contDiffWithinAt

/-- **A neck piece in the direction `∂_d`**: for a smooth `ρ` supported in the disc `(z', ε')` and
vanishing for `s > S₁`, one change of charts `D` and smooth coefficients `c_d` supported in `D.K`
with `c_d · (f ∘ ψ) = cutT τ_a β ρ(σ) · (D(chart ∘ σ)∂_s)_d · F(σ)` for every disc representative
`f = β_disc · (F ∘ discPt_{z',ε'})`. -/
theorem p1bu1_neckPieceF (hε' : ε' ≠ 0) (s₀ : ℝ) (a : Fin 2)
    {ρ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯} (hρ : tsupport ρ ⊆ discSet (X := sphere3) z' ε')
    {S₁ : ℝ} (hfar : ∀ β (y : ℝ × ℝ), S₁ < y.1 → ρ (t4kkP s₀ β y) = 0) :
    ∃ D : ChartChange, ∃ c : Fin 2 → ℝ × ℝ → ℝ, ∃ (_ : ∀ d, ContDiff ℝ ∞ (c d))
      (_ : ∀ d, tsupport (c d) ⊆ D.K), ∀ d (F : S2 → ℝ) (f : ℝ × ℝ → ℝ),
        f =ᵐ[cyl] (fun q => discCut q * F (sphere3.discPt z' ε' q)) →
        (fun y => c d y * f (D.ψ y)) =ᵐ[cyl]
          fun y => t4kkNd s₀ a ρ y * (p1bu1Jd z' s₀ a d y * F (t4kkP s₀ (thetaN a) y)) := by
  obtain ⟨D, hDK, hDψ⟩ := t4kk_exists_Dd (S₁ := S₁) (s₀ := s₀) (a := a) hε' hρ
  have hs0 : tsupport (t4kkCd z' ε' s₀ a ρ) ⊆ t4kkKd s₀ S₁ a ρ := t4kk_tsupport_Cd hfar
  have hs : ∀ d, tsupport (fun y => t4kkCd z' ε' s₀ a ρ y • p1bu1Jd z' s₀ a d y) ⊆ D.K :=
    fun d => hDK ▸ tsupport_mul_sub.trans hs0
  refine ⟨D, fun d y => t4kkCd z' ε' s₀ a ρ y • p1bu1Jd z' s₀ a d y, fun d =>
    contDiff_mul_of_tsupport (t4kk_contDiff_Cd ρ hρ) t4kk_isOpen_Ud
      (hs0.trans (t4kk_Kd_sub_Ud hρ)) (p1bu1_contDiffOn_Jd d), hs, fun d F f hf => ?_⟩
  refine (D.comp_congr (hs d) hf).trans (Eventually.of_forall fun y => ?_)
  by_cases hK : y ∈ D.K
  · have hK' : y ∈ t4kkKd s₀ S₁ a ρ := hDK ▸ hK
    have hsrc : t4kkP s₀ (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) z').source := (hρ hK'.2).1
    have hC := t4kk_Cd_mul hρ hfar hDK hDψ y
    have hP : sphere3.discPt z' ε' (D.ψ y) = t4kkP s₀ (thetaN a) y := by
      rw [hDψ y hK, t4kk_discPt_Fd hε' hsrc]
    change (t4kkCd z' ε' s₀ a ρ y * p1bu1Jd z' s₀ a d y) *
      (discCut (D.ψ y) * F (sphere3.discPt z' ε' (D.ψ y))) = _
    rw [hP]
    linear_combination (p1bu1Jd z' s₀ a d y * F (t4kkP s₀ (thetaN a) y)) * hC
  · have h0 : t4kkNd s₀ a ρ y = 0 := by
      by_contra h; exact hK (hDK ▸ t4kk_mem_Kd_of_ne hfar h)
    have h1 : t4kkCd z' ε' s₀ a ρ y = 0 := by simp [t4kkCd, h0]
    change (t4kkCd z' ε' s₀ a ρ y * p1bu1Jd z' s₀ a d y) * _ = t4kkNd s₀ a ρ y * _
    rw [h0, h1]
    ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']

lemma p1bu1_P_eq (α β : ℝ) (y : ℝ × ℝ) : t4kkP α β y = zyPS (y.1 + α, y.2 + β) := rfl

lemma p1bu1_mfderiv_P (α β : ℝ) (y : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (t4kkP α β) y ((1 : ℝ), (0 : ℝ)) =
      zyDS (y.1 + α, y.2 + β) := by
  have h := mfderiv_comp_add (X := sphere3) (f := zyPS) (y := y) (c := (α, β)) (zy_mdiff_PS _)
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L ((1 : ℝ), (0 : ℝ))) h

/-- **The form on `∂_s σ` through the disc `(z', ε')`**, summed over the directions. -/
lemma p1bu1_sum_Jd (q' : Q') (s₀ : ℝ) (a : Fin 2) (ϖ : Form E sphere3) {y : ℝ × ℝ}
    (hy : t4kkP s₀ (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) z').source)
    (k : Fin (Module.finrank ℝ E)) :
    ∑ d : Fin 2, p1bu1Jd z' s₀ a d y * crd k (formAt (X := sphere3) (fun _ => q') z' ϖ
        (t4kkP s₀ (thetaN a) y) (EuclideanSpace.single d 1)) =
      crd k (ϖ (zyPS (y.1 + s₀, y.2 + thetaN a)) (zyDS (y.1 + s₀, y.2 + thetaN a))) := by
  have h1 := form_mfderiv (X := sphere3) (q := q') ϖ (τ := t4kkP s₀ (thetaN a)) (z := y)
    ((t4kkP_contMDiff s₀ (thetaN a) y).mdifferentiableAt (by simp)) z' hy ((1 : ℝ), (0 : ℝ))
  replace h1 := h1.trans (formAt_expand (X := sphere3) (q := q') _ _ _ _)
  have h2 : ϖ (t4kkP s₀ (thetaN a) y) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (t4kkP s₀ (thetaN a)) y
      ((1 : ℝ), (0 : ℝ))) =
      ϖ (zyPS (y.1 + s₀, y.2 + thetaN a)) (zyDS (y.1 + s₀, y.2 + thetaN a)) :=
    congrArg (ϖ (t4kkP s₀ (thetaN a) y)) (p1bu1_mfderiv_P s₀ (thetaN a) y)
  have h3 := congrArg (crd k) (h1.symm.trans h2)
  rw [map_sum] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun d _ => by rw [map_smul, smul_eq_mul]; rfl

end NeckPiece

/-! ## 3. The disc and the neck blocks -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}
variable {c0 : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)} {δ : ℕ → ℝ}
  {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma p1bu1_formAt_zwMul (φ : S2 → ℝ) (ϖ : Form E sphere3) (z y : S2) (e : E2)
    (k : Fin (Module.finrank ℝ E)) :
    crd k (formAt (X := sphere3) (fun _ => q') z (zwMul (X := sphere3) φ ϖ) y e) =
      φ y * crd k (formAt (X := sphere3) (fun _ => q') z ϖ y e) := by
  have h : formAt (X := sphere3) (fun _ => q') z (zwMul (X := sphere3) φ ϖ) y e =
      φ y • formAt (X := sphere3) (fun _ => q') z ϖ y e := by
    simp only [formAt, ContinuousLinearMap.comp_apply]
    exact (tangentCoordChange 𝓘(ℝ, E) q' q' q').map_smul (φ y) _
  rw [h, map_smul, smul_eq_mul]

lemma p1bu1_discRep (b : Bool) (ϖ : Form E sphere3) {i : Fin A.nd} {z : S2}
    (hz : A.center i = t4kkι b z) (d : Fin 2) (k : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) :
    formDiscRep A i d k (p1bu1Ext b ϖ) p = discCut p * crd k (formAt (X := sphere3)
      (fun _ => q') z ϖ (sphere3.discPt z (A.ε i) p) (EuclideanSpace.single d 1)) := by
  simp only [formDiscRep, hz, t4kk_discPt_side]
  erw [zx_formAt_side b c0 q', zwSide_p1bu1Ext]

lemma p1bu1_discRep_other {b b' : Bool} (hb : b' ≠ b) (ϖ : Form E sphere3) {i : Fin A.nd} {z : S2}
    (hz : A.center i = t4kkι b' z) (d : Fin 2) (k : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) :
    formDiscRep A i d k (p1bu1Ext b ϖ) p = 0 := by
  have h0 : p1bu1Ext b ϖ (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
    rw [hz, t4kk_discPt_side]; exact p1bu1Ext_other hb ϖ _
  simp only [formDiscRep, formAt, h0]
  simp

variable (δs h0s hmonos δ h0 hmono) in
/-- **The disc blocks** of `φ ϖ` on the sphere `b` from the disc blocks of `ϖ` on `S²`. -/
theorem p1bu1_in_disc (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (i : Fin A.nd) :
    ∃ T : ∀ n, Fin 2 → Fin (Module.finrank ℝ E) →
        (fibreBlocks As δs h0s hmonos) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n),
      (∀ n d k, ValEqF n (T n d k) (T 0 d k)) ∧
      ∀ (ϖ : Form E sphere3) (x : (fibreBlocks As δs h0s hmonos) 0), IsFormRep (A := As) ϖ x →
        ∀ d k, (H.val (T 0 d k x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          formDiscRep A i d k (p1bu1Ext b (zwMul φ ϖ)) := by
  obtain ⟨b', z, hz⟩ := t4kk_exists_side (A.center i)
  by_cases hb : b' = b
  · subst hb
    obtain ⟨ρ, hρ⟩ := t4kk_partition As
    have hρ' : ∀ j, tsupport (t4kkMulρ φ ρ j) ⊆ discSet (X := sphere3) (As.center j) (As.ε j) :=
      fun j => (t4kk_tsupport_mulρ φ ρ j).trans (hρ j)
    choose D hDK hDψ using fun j : Fin As.nd =>
      exists_chartChange sphere3_chartsOnto (ρ := t4kkMulρ φ ρ j) (z := z) (A.ε_pos i).ne'
        (As.ε_pos j).ne' (hρ' j)
    have hc : ∀ j d e, ContDiff ℝ ∞
        (coef (t4kkMulρ φ ρ j) z (A.ε i) (As.center j) (As.ε j) d e) := fun j d e =>
      contDiff_coef sphere3_chartsOnto _ _ _ _ _ (hρ' j) d e
    have hs : ∀ j d e, tsupport (coef (t4kkMulρ φ ρ j) z (A.ε i) (As.center j) (As.ε j) d e)
        ⊆ (D j).K := fun j d e => by
      rw [hDK]; exact tsupport_coef_sub sphere3_chartsOnto _ _ _ _ _ _ _
    refine ⟨fun n d k => ∑ j, ∑ e, ((D j).op (2 + n) (Neck.δ_nonneg δs h0s hmonos n) (hc j d e)
        (hs j d e) (Neck.δ_nonneg δ h0 hmono n)).comp
          ((ContinuousLinearMap.proj (j, e, k)).comp (ContinuousLinearMap.fst ℝ _ _)),
      fun n d k => ValEqF.sum _ fun j => ValEqF.sum _ fun e =>
        (valEq_op _ _ _).compF (valEqF_projFst δs h0s hmonos n _),
      fun ϖ x hr d k => ?_⟩
    have e0 : (∑ j, ∑ e, ((D j).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j d e)
        (hs j d e) (Neck.δ_nonneg δ h0 hmono 0)).comp
          ((ContinuousLinearMap.proj (j, e, k)).comp (ContinuousLinearMap.fst ℝ _ _)) :
            (fibreBlocks As δs h0s hmonos) 0 →L[ℝ] H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) x =
        ∑ j, ∑ e, (D j).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j d e) (hs j d e)
          (Neck.δ_nonneg δ h0 hmono 0) (x.1 (j, e, k)) := by
      simp only [_root_.sum_apply]
      rfl
    beta_reduce
    rw [e0]
    have h1 : ∀ j e, (H.val ((D j).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j d e)
        (hs j d e) (Neck.δ_nonneg δ h0 hmono 0) (x.1 (j, e, k))) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
          coef (t4kkMulρ φ ρ j) z (A.ε i) (As.center j) (As.ε j) d e p *
            (discCut ((D j).ψ p) * crd k (formAt (X := sphere3) (fun _ => q') (As.center j) ϖ
              (sphere3.discPt (As.center j) (As.ε j) ((D j).ψ p))
              (EuclideanSpace.single e 1))) := fun j e =>
      (ChartChange.coeFn_op (hc j d e) (hs j d e) (Neck.δ_nonneg δ h0 hmono 0) _).trans
        ((D j).comp_congr (hs j d e) (hr.1 j e k))
    have h2 : ∀ j, (H.val (∑ e, (D j).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j d e)
        (hs j d e) (Neck.δ_nonneg δ h0 hmono 0) (x.1 (j, e, k))) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
          t4kkMulρ φ ρ j (sphere3.discPt z (A.ε i) p) * (discCut p * crd k (formAt (X := sphere3)
            (fun _ => q') z ϖ (sphere3.discPt z (A.ε i) p) (EuclideanSpace.single d 1))) := by
      intro j
      filter_upwards [coeFn_sumH _ _, ae_all_iff.2 (h1 j)] with p hp1 hp2
      rw [hp1, Finset.sum_congr rfl fun e _ => hp2 e]
      exact zx_piece_sum sphere3_chartsOnto (As.ε_pos j).ne' (hρ' j) (hDK j) (hDψ j) d k ϖ p
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 h2] with p hp1 hp2
    rw [hp1, Finset.sum_congr rfl fun j _ => hp2 j, ← Finset.sum_mul,
      p1bu1_discRep (q' := q') b' _ hz]
    erw [t4kk_sum_mulρ]
    have h3 := p1bu1_formAt_zwMul (q' := q') φ ϖ z (sphere3.discPt z (A.ε i) p)
      (EuclideanSpace.single d 1) k
    exact (mul_left_comm _ _ _).trans (congrArg (discCut p * ·) h3.symm)
  · refine ⟨fun _ _ _ => 0, fun n d k v => by
      rw [_root_.zero_apply, _root_.zero_apply, map_zero, map_zero], fun ϖ x _ d k => ?_⟩
    refine (val_zero_ae (k := 2 + 0)).trans (Eventually.of_forall fun p => ?_)
    rw [Pi.zero_apply, p1bu1_discRep_other hb _ hz]

/-- The neck representative of `ϖ` on the sphere `b` at the standard neck of that sphere. -/
lemma p1bu1_neckRep {j : Fin A.nn} {b : Bool} (hn : A.node j = t4kkι b (pt 2))
    (hh : A.hol j = nodeChart (t4kkι b (pt 2))) (ϖ : Form E sphere3)
    (k : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) :
    formNeckRep A j k (p1bu1Ext b ϖ) p =
      Real.smoothTransition (p.1 - A.s0 j) * crd k (ϖ (zyPS p) (zyDS p)) := by
  rw [formNeckRep, hh, hn]
  cases b
  · erw [zy_formInPolar_inr]; rfl
  · erw [zy_formInPolar_inl]; rfl

lemma p1bu1_neckRep_other {j : Fin A.nn} {b b' : Bool} (hb : b' ≠ b)
    (hh : A.hol j = nodeChart (t4kkι b' (pt 2)))
    (ϖ : Form E sphere3) (k : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) :
    formNeckRep A j k (p1bu1Ext b ϖ) p = 0 := by
  have h0 : p1bu1Ext b ϖ (twoSpheres.polar (A.hol j) p) = 0 := by
    rw [hh, t4kk_polar_side]; exact p1bu1Ext_other hb ϖ _
  have h1 : twoSpheres.formInPolar (fun _ => c0) (p1bu1Ext b ϖ) (A.hol j) (A.node j) p = 0 := by
    unfold NodalSurface.formInPolar
    rw [tcc_const]
    exact congrArg (fun L : E2 →L[ℝ] E => L (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2)
      (twoSpheres.polar (A.hol j)) p ((1 : ℝ), (0 : ℝ)))) h0
  rw [formNeckRep, h1, map_zero, mul_zero]

variable (δs h0s hmonos δ h0 hmono) in
/-- **The neck blocks** of `φ ϖ` on the sphere `b` from the disc blocks of `ϖ` on `S²`, for `φ`
vanishing near `e₂`. -/
theorem p1bu1_in_neck (hA : IsStdNeck A) (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) (j : Fin A.nn) :
    ∃ T : ∀ n, Fin (Module.finrank ℝ E) →
        (fibreBlocks As δs h0s hmonos) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n),
      (∀ n k, ValEqF n (T n k) (T 0 k)) ∧
      ∀ (ϖ : Form E sphere3) (x : (fibreBlocks As δs h0s hmonos) 0), IsFormRep (A := As) ϖ x →
        ∀ k, (H.val (T 0 k x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          formNeckRep A j k (p1bu1Ext b (zwMul φ ϖ)) := by
  obtain ⟨b', hn, hh⟩ := t4kk_node_side hA j
  by_cases hb : b' = b
  · subst hb
    obtain ⟨ρ, hρ⟩ := t4kk_partition As
    have hρ' : ∀ j, tsupport (t4kkMulρ φ ρ j) ⊆ discSet (X := sphere3) (As.center j) (As.ε j) :=
      fun j => (t4kk_tsupport_mulρ φ ρ j).trans (hρ j)
    obtain ⟨S₁, hS₁⟩ := t4kk_far_zero hφ (A.s0 j)
    have hfar : ∀ j' β (y : ℝ × ℝ), S₁ < y.1 → t4kkMulρ φ ρ j' (t4kkP (A.s0 j) β y) = 0 :=
      fun j' β y hy => by rw [t4kkMulρ_apply, hS₁ β y hy, zero_mul]
    choose D c hc hcK hD using fun (j' : Fin As.nd) (a : Fin 2) =>
      p1bu1_neckPieceF (As.ε_pos j').ne' (A.s0 j) a (hρ' j') (hfar j')
    refine ⟨fun n k => ∑ j', ∑ a, ∑ d, (Neck.shH (A.s0 j) (thetaN a)).comp
        (((D j' a).op (2 + n) (Neck.δ_nonneg δs h0s hmonos n) (hc j' a d) (hcK j' a d)
          (Neck.δ_nonneg δ h0 hmono n)).comp
            ((ContinuousLinearMap.proj (j', d, k)).comp (ContinuousLinearMap.fst ℝ _ _))),
      fun n k => ValEqF.sum _ fun j' => ValEqF.sum _ fun a => ValEqF.sum _ fun d =>
        (valEq_shH _ _).compF ((valEq_op _ _ _).compF (valEqF_projFst δs h0s hmonos n _)),
      fun ϖ x hr k => ?_⟩
    set F : Fin As.nd → Fin 2 → S2 → ℝ := fun j' d y => crd k (formAt (X := sphere3)
      (fun _ => q') (As.center j') ϖ y (EuclideanSpace.single d 1))
    have h1 : ∀ j' a d, (H.val (Neck.shH (A.s0 j) (thetaN a) ((D j' a).op (2 + 0)
        (Neck.δ_nonneg δs h0s hmonos 0) (hc j' a d) (hcK j' a d) (Neck.δ_nonneg δ h0 hmono 0)
          (x.1 (j', d, k)))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => t4kkNd (A.s0 j) a (t4kkMulρ φ ρ j') (Neck.shT (A.s0 j) (thetaN a) y) *
          (p1bu1Jd (As.center j') (A.s0 j) a d (Neck.shT (A.s0 j) (thetaN a) y) *
            F j' d (t4kkP (A.s0 j) (thetaN a) (Neck.shT (A.s0 j) (thetaN a) y))) :=
      fun j' a d => (Neck.val_shH (A.s0 j) (thetaN a) _).trans
        ((Neck.measurePreserving_shT (A.s0 j) (thetaN a)).quasiMeasurePreserving.ae_eq_comp
          ((ChartChange.coeFn_op (hc j' a d) (hcK j' a d) (Neck.δ_nonneg δ h0 hmono 0) _).trans
            (hD j' a d (F j' d) _ (hr.1 j' d k))))
    have h2 : ∀ j' a, (H.val (∑ d, Neck.shH (A.s0 j) (thetaN a) ((D j' a).op (2 + 0)
        (Neck.δ_nonneg δs h0s hmonos 0) (hc j' a d) (hcK j' a d) (Neck.δ_nonneg δ h0 hmono 0)
          (x.1 (j', d, k)))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => cutT (Neck.rot (thetaN a) y.2) * tauT a (Neck.rot (thetaN a) y.2 + thetaN a) *
          (Real.smoothTransition (y.1 - A.s0 j) * t4kkMulρ φ ρ j' (zyPS y) *
            crd k (ϖ (zyPS y) (zyDS y))) := by
      intro j' a
      filter_upwards [coeFn_sumH _ _, ae_all_iff.2 (h1 j' a)] with y hy1 hy2
      rw [hy1, Finset.sum_congr rfl fun d _ => hy2 d, ← Finset.mul_sum]
      obtain ⟨n, hn'⟩ := Neck.rot_int (thetaN a) y.2
      have hy' : ((Neck.shT (A.s0 j) (thetaN a) y).1 + A.s0 j,
          (Neck.shT (A.s0 j) (thetaN a) y).2 + thetaN a) = (y.1, y.2 + n) := by
        simp only [Neck.shT, hn']; ext <;> simp; ring
      have hP : t4kkP (A.s0 j) (thetaN a) (Neck.shT (A.s0 j) (thetaN a) y) = zyPS y := by
        rw [p1bu1_P_eq, hy', zyPS_add_int]
      have hN : t4kkNd (A.s0 j) a (t4kkMulρ φ ρ j') (Neck.shT (A.s0 j) (thetaN a) y) =
          cutT (Neck.rot (thetaN a) y.2) * tauT a (Neck.rot (thetaN a) y.2 + thetaN a) *
            Real.smoothTransition (y.1 - A.s0 j) * t4kkMulρ φ ρ j' (zyPS y) := by
        unfold t4kkNd
        rw [hP]
        rfl
      rw [hN]
      by_cases h0 : t4kkMulρ φ ρ j' (zyPS y) = 0
      · rw [h0]; ring
      · have hsrc : t4kkP (A.s0 j) (thetaN a) (Neck.shT (A.s0 j) (thetaN a) y) ∈
            (extChartAt 𝓘(ℝ, E2) (As.center j')).source := by
          rw [hP]; exact (hρ' j' (subset_tsupport _ h0)).1
        have hsum := p1bu1_sum_Jd (z' := As.center j') q' (A.s0 j) a ϖ hsrc k
        rw [hy', zyPS_add_int, zyDS_add_int] at hsum
        have hsum' : ∑ d, p1bu1Jd (As.center j') (A.s0 j) a d (Neck.shT (A.s0 j) (thetaN a) y) *
            F j' d (t4kkP (A.s0 j) (thetaN a) (Neck.shT (A.s0 j) (thetaN a) y)) =
            crd k (ϖ (zyPS y) (zyDS y)) := hsum
        rw [hsum']
        ring
    have e : (∑ j', ∑ a, ∑ d, (Neck.shH (A.s0 j) (thetaN a)).comp
        (((D j' a).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j' a d) (hcK j' a d)
          (Neck.δ_nonneg δ h0 hmono 0)).comp
            ((ContinuousLinearMap.proj (j', d, k)).comp (ContinuousLinearMap.fst ℝ _ _))) :
            (fibreBlocks As δs h0s hmonos) 0 →L[ℝ] H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) x =
        ∑ j', ∑ a, ∑ d, Neck.shH (A.s0 j) (thetaN a) ((D j' a).op (2 + 0)
          (Neck.δ_nonneg δs h0s hmonos 0) (hc j' a d) (hcK j' a d) (Neck.δ_nonneg δ h0 hmono 0)
            (x.1 (j', d, k))) := by
      simp only [_root_.sum_apply]
      rfl
    beta_reduce
    rw [e]
    have h3 : ∀ j', (H.val (∑ a, ∑ d, Neck.shH (A.s0 j) (thetaN a) ((D j' a).op (2 + 0)
        (Neck.δ_nonneg δs h0s hmonos 0) (hc j' a d) (hcK j' a d) (Neck.δ_nonneg δ h0 hmono 0)
          (x.1 (j', d, k)))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => t4kkMulρ φ ρ j' (zyPS y) * (Real.smoothTransition (y.1 - A.s0 j) *
            crd k (ϖ (zyPS y) (zyDS y))) := by
      intro j'
      filter_upwards [coeFn_sumH _ _, ae_all_iff.2 (h2 j')] with y hy1 hy2
      rw [hy1, Finset.sum_congr rfl fun a _ => hy2 a, ← Finset.sum_mul, sum_cutT_tauT]
      ring
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 h3] with y hy1 hy2
    rw [hy1, Finset.sum_congr rfl fun j' _ => hy2 j', ← Finset.sum_mul, t4kk_sum_mulρ,
      p1bu1_neckRep hn hh]
    change _ = _ * crd k (φ (zyPS y) • ϖ (zyPS y) (zyDS y))
    rw [map_smul, smul_eq_mul]
    ring
  · refine ⟨fun _ _ => 0, fun n k v => by
      rw [_root_.zero_apply, _root_.zero_apply, map_zero, map_zero], fun ϖ x _ k => ?_⟩
    refine (val_zero_ae (k := 2 + 0)).trans (Eventually.of_forall fun p => ?_)
    rw [Pi.zero_apply, p1bu1_neckRep_other hb hh]

end Blocks

/-! ## 4. The operator -/

section Side

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
variable {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable {As δs h0s hmonos A δ h0 hmono} in
/-- **Assembly**: disc and neck blocks on every level, agreeing along the inclusions, are the
blocks of an sc-operator between fibre blocks. -/
theorem p1bu1_assembleF
    (Td : ∀ n, Ix A →
      (fibreBlocks As δs h0s hmonos) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n))
    (hTd : ∀ n o, ValEqF n (Td n o) (Td 0 o))
    (Tw : ∀ n, Fin A.nn × Fin (Module.finrank ℝ E) →
      (fibreBlocks As δs h0s hmonos) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n))
    (hTw : ∀ n jk, ValEqF n (Tw n jk) (Tw 0 jk)) :
    ∃ G : ScOperator (fibreBlocks As δs h0s hmonos) (fibreBlocks A δ h0 hmono),
      ∀ v, (∀ o, (G 0 v).1 o = Td 0 o v) ∧ ∀ jk, (G 0 v).2 jk = Tw 0 jk v := by
  let T : ∀ n, (fibreBlocks As δs h0s hmonos) n →L[ℝ] (fibreBlocks A δ h0 hmono) n := fun n =>
    (ContinuousLinearMap.pi fun o => Td n o).prod (ContinuousLinearMap.pi fun jk => Tw n jk)
  have hop : IsScOperator (T 0) := fun n => ⟨T n, fun v => by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => ?_)
    · apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
      refine (val_fibre_toBase n _ o).trans ?_
      exact hTd n o v
    · apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
      refine (val_fibreNeck_toBase δ h0 hmono n _ jk).trans ?_
      exact hTw n jk v⟩
  refine ⟨hop.toScOperator, fun v => ⟨fun o => ?_, fun jk => ?_⟩⟩
  · rw [IsScOperator.toScOperator_zero]; rfl
  · rw [IsScOperator.toScOperator_zero]; rfl

/-- **The transfer of forms to the nodal atlas, on one sphere**: for `φ` smooth and vanishing near
`e₂`, an sc-operator from the fibre blocks of an atlas of `sphere3` to the fibre blocks of an atlas
of `twoSpheres` with the standard neck charts, mapping the representatives of `ϖ` to those of
`φ ϖ` on the sphere `b` and `0` on the other. -/
theorem p1bu1_transIn_side (hA : IsStdNeck A) (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) :
    ∃ G : ScOperator (fibreBlocks As δs h0s hmonos) (fibreBlocks A δ h0 hmono),
      ∀ (ϖ : Form E sphere3) (x : (fibreBlocks As δs h0s hmonos) 0), IsFormRep (A := As) ϖ x →
        IsFormRep (A := A) (p1bu1Ext b (zwMul φ ϖ)) (G 0 x) := by
  choose Td hTd hTdr using fun i => p1bu1_in_disc δs h0s hmonos δ h0 hmono (As := As) (A := A) b φ i
  choose Tw hTw hTwr using fun j =>
    p1bu1_in_neck δs h0s hmonos δ h0 hmono (As := As) hA b φ hφ j
  obtain ⟨G, hG⟩ := p1bu1_assembleF (As := As) (δs := δs) (h0s := h0s) (hmonos := hmonos)
    (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
    (fun n o => Td o.1 n o.2.1 o.2.2) (fun n o => hTd o.1 n o.2.1 o.2.2)
    (fun n jk => Tw jk.1 n jk.2) (fun n jk => hTw jk.1 n jk.2)
  refine ⟨G, fun ϖ x hr => ⟨fun i d k => ?_, fun j k => ?_⟩⟩
  · change (H.val ((G 0 x).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [(hG x).1 (i, d, k)]
    exact hTdr i ϖ x hr d k
  · change (H.val ((G 0 x).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [(hG x).2 (j, k)]
    exact hTwr j ϖ x hr k

end Side

end GWMemoir
