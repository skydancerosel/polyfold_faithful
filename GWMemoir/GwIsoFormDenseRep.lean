import GWMemoir.GwIsoFormDenseCoef

/-!
# The forms gluing operator on one sphere represents the glued form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), §2.4 (p. 51),
at a constant map, for a surface whose necks satisfy `gwIsoKD_Charts`, as at the self-node
`sphereNode`.  The proofs are those of `GWMemoir.LinearCRNodesDenseOp` (§3) and
`GWMemoir.LinearCRNodesDenseRep`; on the part `s < s₀` of a neck, where the neck functions of the
other necks need not vanish, the neck representative carries the factor `β(s - s₀) = 0`.

* `gwIsoFD_neckToDisc_pt`, `gwIsoFD_discToNeck_pt`: the two changes of charts, pointwise.
* `gwIsoFD_disc_glue`, `gwIsoFD_neck_glue`: the blocks of the glued tuple represent the glued
  form `∑ ρ_i ξs_i + ∑ χ_j ξN_j` (`glueForm`), and its anti-linear part along the necks.
* **`gwIsoFD_isFormRep_phi`**: if `IsGlueRep J v ξs ξN`, then `Φ v` represents
  `projF J(q) (glueForm F ξs ξN)`.
* **`gwIsoFD_phi_eq_self_fibre`**: when the polar coordinates avoid the nodal points, `Φ` is the
  identity on the fibre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The changes of charts, pointwise -/

section Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q}
  {A : SectionAtlas (E := E) X (fun _ => q)} (hC : gwIsoKD_Charts A) (F : FormGlueN A)

include hC hT

/-- **The neck blocks carried into the disc `i`**, piece `a`, pointwise: for an anti-linear form
`ξ` on the neck with neck representatives `g`, the result is `β χ_j τ_a · ξ(∂_d)`. -/
theorem gwIsoFD_neckToDisc_pt (J : AlmostComplexStructure E Q) (i : Fin A.nd) (j : Fin A.nn)
    (a d : Fin 2) (k : Fin (Module.finrank ℝ E)) {ξN : Form E X}
    (hξ : ∀ x : ℝ × ℝ, A.s0 j + 1 / 2 ≤ x.1 →
      ξN (X.polar (A.hol j) x) ∈ X.antiLinearForms J q (X.polar (A.hol j) x))
    {g : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
    (hg : ∀ l (x : ℝ × ℝ), A.s0 j + 1 / 2 ≤ x.1 → g l x = formNeckRep A j l ξN x)
    (x : ℝ × ℝ) :
    ∑ l, cFN A (J.J q) i j a d k l x *
        g l (Neck.shT (-A.s0 j) (thetaN a) ((F.Dn i j a).ψ x)) =
      discCut x * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) x) *
        tauAng a (wN A i j x) * crd k (formAt (fun _ : X.S => q) (A.center i) ξN
          (X.discPt (A.center i) (A.ε i) x) (EuclideanSpace.single d 1)) := by
  by_cases hK : x ∈ KDn A i j a
  swap
  · have h0 : ∀ l, cFN A (J.J q) i j a d k l x = 0 := fun l =>
      image_eq_zero_of_notMem_tsupport fun h => hK (gwIsoFD_tsupport_cFN_sub hC hT _ i j a d k l h)
    have h1 : discCut x * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) x) *
        tauAng a (wN A i j x) = 0 := by
      by_contra h; exact hK (mem_KDn_of_ne' h)
    simp [h0, h1]
  have hU := gwIsoKD_KDn_sub_UDn hC hT i j a hK
  have hw : wN A i j x ≠ 0 :=
    right_ne_zero_of_mul (Complex.slitPlane_ne_zero (show cSgn a * wN A i j x ∈
      Complex.slitPlane from hU.2))
  have hrN : ‖wN A i j x‖ ≤ rN (A.s0 j) :=
    norm_le_of_mem_zSet (hC.target j) (tsupport_chiSN_sub (hC.smooth_symm j).continuous hK.2.1)
  set y := fDn A i j a x with hy
  have hψ : (F.Dn i j a).ψ x = y := F.hDnψ i j a x ((F.hDnK i j a).symm ▸ hK)
  have hy1 : 1 / 2 ≤ y.1 := by rw [hy, gwIsoKD_fDn_fst hC]; exact lamN_ge_half hw hrN
  set x0 : ℝ × ℝ := (y.1 + A.s0 j, y.2 + -thetaN a) with hx0
  obtain ⟨n, hn⟩ := Neck.rot_int (thetaN a) y.2
  have hx' : Neck.shT (-A.s0 j) (thetaN a) y = (x0.1, x0.2 + n) := by
    simp only [Neck.shT, hn, hx0, sub_neg_eq_add]; ext <;> simp; ring
  have hpol : X.polar (A.hol j) (x0.1, x0.2 + n) = X.polar (A.hol j) x0 :=
    polar_add_int (A.hol j) _ _ n
  have hmf := gwIsoFD_mfderiv_polar_add_int hC j x0.1 x0.2 n
  have hY : X.polar (A.hol j) x0 = X.discPt (A.center i) (A.ε i) x :=
    gwIsoKD_polarSh_fDn hC a hU.1 hw
  set F0 := ξN (X.polar (A.hol j) x0)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x0 (1, 0)) with hF0
  have hgl : ∀ l, g l (Neck.shT (-A.s0 j) (thetaN a) y) =
      Real.smoothTransition y.1 * crd l F0 := by
    intro l
    rw [hx', hg l _ (by simp only [hx0]; linarith), formNeckRep]
    simp only [NodalSurface.formInPolar, tcc_const]
    rw [hpol, hmf]
    congr 2
    simp [hx0]
  have hdt := gwIsoFD_antiJ_dt hC J j x0 (hξ x0 (by simp only [hx0]; linarith))
  have hfa := gwIsoFD_formAt_eq_polar hC hT a hU ξN d
  set u := fderiv ℝ (fDn A i j a) x (dir2 d) with hu
  have hu' : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hval : crd k (formAt (fun _ : X.S => q) (A.center i) ξN
      (X.discPt (A.center i) (A.ε i) x) (EuclideanSpace.single d 1)) =
      (A.ε i)⁻¹ * (u.1 * crd k F0 - u.2 * ∑ l, Jm (J.J q) k l * crd l F0) := by
    rw [hfa, ← hY, ← hy, ← hx0]
    have hlin : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x0 u =
        u.1 • mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x0 ((1 : ℝ), (0 : ℝ)) +
          u.2 • mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x0 ((0 : ℝ), (1 : ℝ)) := by
      let L : ℝ × ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x0
      change L u = u.1 • L (1, 0) + u.2 • L (0, 1)
      conv_lhs => rw [hu']
      rw [L.map_add, L.map_smul, L.map_smul]
    rw [hlin]
    let M : E2 →L[ℝ] E := ξN (X.polar (A.hol j) x0)
    let L : ℝ × ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x0
    have h10 : M (L (1, 0)) = F0 := rfl
    have h01 : M (L (0, 1)) = -(J.J q) F0 := hdt
    change crd k ((A.ε i)⁻¹ • M (u.1 • L (1, 0) + u.2 • L (0, 1))) = _
    rw [M.map_add, M.map_smul, M.map_smul, h10, h01]
    simp only [map_smul, map_add, map_neg, smul_eq_mul, crd_J]
    ring
  rw [hval, hψ]
  have hb := gwIsoKD_bNf_mul hC hT (F.hDnK i j a) (F.hDnψ i j a) x
  rw [hψ] at hb
  have e1 : ∀ l, cFN A (J.J q) i j a d k l x * g l (Neck.shT (-A.s0 j) (thetaN a) y) =
      (bNf A i j a x * Real.smoothTransition y.1) * (mNf A (J.J q) i j a d k l x * crd l F0) := by
    intro l; rw [hgl, cFN, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun l _ => e1 l, ← Finset.mul_sum, hb]
  have e2 : ∑ l, mNf A (J.J q) i j a d k l x * crd l F0 =
      (A.ε i)⁻¹ * (u.1 * crd k F0 - u.2 * ∑ l, Jm (J.J q) k l * crd l F0) := by
    simp only [mNf, ← hu]
    have : ∀ l, (A.ε i)⁻¹ * ((if k = l then u.1 else 0) - Jm (J.J q) k l * u.2) * crd l F0 =
        (A.ε i)⁻¹ * ((if k = l then u.1 * crd l F0 else 0) -
          u.2 * (Jm (J.J q) k l * crd l F0)) := fun l => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun l _ => this l, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← Finset.mul_sum]
  rw [e2]

/-- **The disc blocks carried into the neck `j`**, piece `a`, pointwise: for a form `ξ` on the
disc `i` with disc representatives `f`, the result is
`nDf · ½ (ξ(∂_s σ) + J₀ ξ(∂_t σ))`. -/
theorem gwIsoFD_discToNeck_pt (J₀ : E →L[ℝ] E) (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (ξs : Form E X)
    {f : Fin 2 → Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
    (hf : ∀ d l p, discCut p ≠ 0 → f d l p = formDiscRep A i d l ξs p) (x : ℝ × ℝ) :
    ∑ d, ∑ l, cDN A J₀ j i a (F.ρ i) d k l (Neck.shT 0 (thetaN a) x) *
        f d l ((F.Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) =
      nDf A j a (F.ρ i) (Neck.shT 0 (thetaN a) x) * ((1 / 2 : ℝ) *
        (crd k (ξs (X.polar (A.hol j) x)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (1, 0))) +
          crd k (J₀ (ξs (X.polar (A.hol j) x)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (0, 1)))))) := by
  set z := Neck.shT 0 (thetaN a) x with hz
  by_cases hK : z ∈ KDd A j a (F.ρ i)
  swap
  · have h0 : ∀ d l, cDN A J₀ j i a (F.ρ i) d k l z = 0 := fun d l =>
      image_eq_zero_of_notMem_tsupport fun h =>
        hK (gwIsoFD_tsupport_cDN_sub hC hT J₀ j i a (F.hρn i j) d k l h)
    have h1 : nDf A j a (F.ρ i) z = 0 := by
      by_contra h; exact hK (mem_KDd_of_ne' (F.hρn i j) h)
    simp [h0, h1]
  have hzd := F.hρ i hK.2
  have hsrc : polarSh A j 0 (thetaN a) z ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source := hzd.1
  have hψ : (F.Dd j i a).ψ z = fDd A j i a z := F.hDdψ j i a z ((F.hDdK j i a).symm ▸ hK)
  have hdp : discCut (fDd A j i a z) ≠ 0 := (discCut_pos hzd.2).ne'
  have hdisc : X.discPt (A.center i) (A.ε i) (fDd A j i a z) = polarSh A j 0 (thetaN a) z :=
    gwIsoKD_discPt_fDd hC a hsrc
  have hpol : polarSh A j 0 (thetaN a) z = X.polar (A.hol j) x := gwIsoKD_polarSh_shT hC j a x
  obtain ⟨n, hn⟩ := Neck.rot_int (thetaN a) x.2
  have hmf : ∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (polarSh A j 0 (thetaN a)) z w =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x w := by
    intro w
    rw [gwIsoFD_mfderiv_polarSh hC]
    have e : ((z.1 + 0, z.2 + thetaN a) : ℝ × ℝ) = (x.1, x.2 + n) := by
      simp only [hz, Neck.shT, sub_zero, add_zero, hn]; ext <;> simp; ring
    rw [e, gwIsoFD_mfderiv_polar_add_int hC]
    rfl
  have hpe : ∀ w : ℝ × ℝ, ξs (X.polar (A.hol j) x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x w) = ∑ d,
        (fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E2) (A.center i) (polarSh A j 0 (thetaN a) z)) z w) d •
          formAt (fun _ : X.S => q) (A.center i) ξs (X.polar (A.hol j) x)
            (EuclideanSpace.single d 1) := by
    intro w
    have h := gwIsoFD_polar_eq_formAt (q := q) hC hT i j 0 (thetaN a) hsrc ξs w
    rw [hmf w, hpol] at h
    exact h
  have hb := gwIsoKD_bDf_mul hC hT (F.hρ i) (F.hρn i j) (F.hDdK j i a) (F.hDdψ j i a) z
  rw [hψ] at hb
  set c := fun d : Fin 2 => fun l : Fin (Module.finrank ℝ E) =>
    crd l (formAt (fun _ : X.S => q) (A.center i) ξs (X.polar (A.hol j) x)
      (EuclideanSpace.single d 1)) with hc
  have hfv : ∀ d l, f d l ((F.Dd j i a).ψ z) = discCut (fDd A j i a z) * c d l := by
    intro d l
    rw [hψ, hf d l _ hdp, formDiscRep, hdisc, hpol]
  have e1 : ∀ d l, cDN A J₀ j i a (F.ρ i) d k l z * f d l ((F.Dd j i a).ψ z) =
      (bDf A j i a (F.ρ i) z * discCut (fDd A j i a z)) *
        (mDf A J₀ j i a d k l z * c d l) := by
    intro d l; rw [hfv, cDN, smul_eq_mul]; ring
  simp only [Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => e1 d l,
    ← Finset.mul_sum, hb]
  congr 1
  have hs : ∀ w, crd k (ξs (X.polar (A.hol j) x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x w)) =
        ∑ d, (jDf A i j a w z) d * c d k := by
    intro w
    rw [hpe w]
    simp only [map_sum, map_smul, smul_eq_mul, hc, jDf]
  have hs' : ∀ w, crd k (J₀ (ξs (X.polar (A.hol j) x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x w))) =
        ∑ l, Jm J₀ k l * ∑ d, (jDf A i j a w z) d * c d l := by
    intro w
    rw [crd_J]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [hpe w]
    simp only [map_sum, map_smul, smul_eq_mul, hc, jDf]
  erw [hs (1, 0), hs' (0, 1)]
  simp only [mDf]
  have e2 : ∀ d, ∑ l, (1 / 2 : ℝ) * ((if k = l then jDf A i j a (1, 0) z d else 0) +
      Jm J₀ k l * jDf A i j a (0, 1) z d) * c d l =
      (1 / 2 : ℝ) * (jDf A i j a (1, 0) z d * c d k +
        ∑ l, Jm J₀ k l * (jDf A i j a (0, 1) z d * c d l)) := by
    intro d
    have : ∀ l, (1 / 2 : ℝ) * ((if k = l then jDf A i j a (1, 0) z d else 0) +
        Jm J₀ k l * jDf A i j a (0, 1) z d) * c d l =
        (1 / 2 : ℝ) * ((if k = l then jDf A i j a (1, 0) z d * c d l else 0) +
          Jm J₀ k l * (jDf A i j a (0, 1) z d * c d l)) := fun l => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun l _ => this l, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun d _ => e2 d, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]

end Pointwise

/-! ## 2. The glued tuple -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q}
  {A : SectionAtlas (E := E) X (fun _ => q)} (hC : gwIsoKD_Charts A) (F : FormGlueN A)
  (J : AlmostComplexStructure E Q) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hT hC

/-- **The disc blocks of the glued tuple** represent the glued form. -/
theorem gwIsoFD_disc_glue {v : (fibreBlocks A δ h0 hmono) 0} {ξs : Fin A.nd → Form E X}
    {ξN : Fin A.nn → Form E X} (hv : IsGlueRep J v ξs ξN) (o : Ix A) :
    (H.val ((gwIsoFD_glue hT hC F (J.J q) δ h0 hmono v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      formDiscRep A o.1 o.2.1 o.2.2 (glueForm F ξs ξN) := by
  obtain ⟨hd, hn, ha⟩ := hv
  choose f hf hf' using hd
  choose g hg hg' using hn
  have h1 : (H.val (fBlock δ h0 hmono (fun o t => F.D o.1 t.1) (aG A (fun j => F.ρ j))
      (F.hcG hT) (F.hsG hT) (srcG A) 0 o v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => ∑ i, F.ρ i (X.discPt (A.center o.1) (A.ε o.1) x) *
          formDiscRep A o.1 o.2.1 o.2.2 (ξs i) x := by
    refine G_ae hT (fun _ => rfl) F.hρ F.hDK F.hDψ (F.hcG hT) (F.hsG hT) ξs
      (fun o t => ?_) o
    refine (ChartChange.comp_congr (F.hsG hT o t) (hf t.1 t.2 o.2.2)).trans
      (Eventually.of_forall fun x => ?_)
    change aG A (fun j => F.ρ j) o t x * f t.1 t.2 o.2.2 ((F.D o.1 t.1).ψ x) =
      aG A (fun j => F.ρ j) o t x * formDiscRep A t.1 t.2 o.2.2 (ξs t.1) ((F.D o.1 t.1).ψ x)
    by_cases hx : aG A (fun j => F.ρ j) o t x = 0
    · rw [hx, zero_mul, zero_mul]
    have hxK : x ∈ pieceK (F.ρ t.1) (A.center o.1) (A.ε o.1) :=
      tsupport_coef_sub hT _ _ _ _ _ _ _ (subset_tsupport _ hx)
    have hxD := pieceK_sub (F.hρ t.1) hxK
    rw [F.hDψ o.1 t.1 x ((F.hDK o.1 t.1).symm ▸ hxK),
      hf' _ _ _ _ (discCut_pos (pieceDom_sub hxD).2).ne']
  have h2 : ∀ j a l, (H.val (((F.Dn o.1 j a).op 2 (Neck.δ_nonneg δ h0 hmono 0)
      (gwIsoFD_contDiff_cFN hC hT (J.J q) o.1 j a o.2.1 o.2.2 l)
      (gwIsoFD_hsN hT hC F (J.J q) o.1 j a o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono 0))
        (Neck.shH (-A.s0 j) (thetaN a) (v.2 (j, l)))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => cFN A (J.J q) o.1 j a o.2.1 o.2.2 l x *
        g j l (Neck.shT (-A.s0 j) (thetaN a) ((F.Dn o.1 j a).ψ x)) := by
    intro j a l
    refine (ChartChange.coeFn_op _ _ _ _).trans
      (ChartChange.comp_congr (gwIsoFD_hsN hT hC F (J.J q) o.1 j a o.2.1 o.2.2 l)
        (f' := fun y => g j l (Neck.shT (-A.s0 j) (thetaN a) y)) ?_)
    exact (Neck.val_shH _ _ _).trans
      ((Neck.measurePreserving_shT _ _).quasiMeasurePreserving.ae_eq_comp (hg j l))
  have e : (gwIsoFD_glue hT hC F (J.J q) δ h0 hmono v).1 o =
      fBlock δ h0 hmono (fun o t => F.D o.1 t.1) (aG A (fun j => F.ρ j))
        (F.hcG hT) (F.hsG hT) (srcG A) 0 o v +
      ∑ j, ∑ a, ∑ l, ((F.Dn o.1 j a).op 2 (Neck.δ_nonneg δ h0 hmono 0)
        (gwIsoFD_contDiff_cFN hC hT (J.J q) o.1 j a o.2.1 o.2.2 l)
        (gwIsoFD_hsN hT hC F (J.J q) o.1 j a o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono 0))
          (Neck.shH (-A.s0 j) (thetaN a) (v.2 (j, l))) := by
    change gwIsoFD_discOut hT hC F (J.J q) δ h0 hmono o v = _
    simp only [gwIsoFD_discOut, add_apply, FunLike.coe_sum,
      Finset.sum_apply]
    rfl
  rw [e]
  filter_upwards [val_add_ae _ _, h1, coeFn_sum3H fun j a l =>
      ((F.Dn o.1 j a).op 2 (Neck.δ_nonneg δ h0 hmono 0)
        (gwIsoFD_contDiff_cFN hC hT (J.J q) o.1 j a o.2.1 o.2.2 l)
        (gwIsoFD_hsN hT hC F (J.J q) o.1 j a o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono 0))
          (Neck.shH (-A.s0 j) (thetaN a) (v.2 (j, l))),
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => ae_all_iff.2 fun l => h2 j a l]
    with x e1 e2 e3 e4
  rw [e1, e2, e3]
  simp only [e4]
  have hN : ∀ j, ∑ a, ∑ l, cFN A (J.J q) o.1 j a o.2.1 o.2.2 l x *
      g j l (Neck.shT (-A.s0 j) (thetaN a) ((F.Dn o.1 j a).ψ x)) =
        chiSN (A.hol j) (A.s0 j) (X.discPt (A.center o.1) (A.ε o.1) x) *
          formDiscRep A o.1 o.2.1 o.2.2 (ξN j) x := by
    intro j
    rw [Finset.sum_congr rfl fun a _ =>
      gwIsoFD_neckToDisc_pt hT hC F J o.1 j a o.2.1 o.2.2 (ha j) (hg' j) x]
    have : ∀ a : Fin 2, discCut x * chiSN (A.hol j) (A.s0 j)
        (X.discPt (A.center o.1) (A.ε o.1) x) * tauAng a (wN A o.1 j x) *
          crd o.2.2 (formAt (fun _ : X.S => q) (A.center o.1) (ξN j)
            (X.discPt (A.center o.1) (A.ε o.1) x) (EuclideanSpace.single o.2.1 1)) =
        (chiSN (A.hol j) (A.s0 j) (X.discPt (A.center o.1) (A.ε o.1) x) *
          formDiscRep A o.1 o.2.1 o.2.2 (ξN j) x) * tauAng a (wN A o.1 j x) := fun a => by
      simp only [formDiscRep]; ring
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, sum_tauW, mul_one]
  rw [Finset.sum_congr rfl fun j _ => hN j]
  rw [show glueForm F ξs ξN = (fun y => ∑ i, F.ρ i y • ξs i y) +
      fun y => ∑ j, chiSN (A.hol j) (A.s0 j) y • ξN j y from rfl, formDiscRep_add,
    Pi.add_apply, formDiscRep_fsum, formDiscRep_fsum]

lemma gwIsoFD_sum_nDf (j : Fin A.nn) (ρ : X.S → ℝ) (x : ℝ × ℝ) :
    ∑ a, nDf A j a ρ (Neck.shT 0 (thetaN a) x) =
      Real.smoothTransition (x.1 - A.s0 j) * ρ (X.polar (A.hol j) x) := by
  have e : ∀ a, nDf A j a ρ (Neck.shT 0 (thetaN a) x) =
      (Real.smoothTransition (x.1 - A.s0 j) * ρ (X.polar (A.hol j) x)) *
        (cutT (Neck.rot (thetaN a) x.2) * tauT a (Neck.rot (thetaN a) x.2 + thetaN a)) := by
    intro a
    rw [nDf, gwIsoKD_polarSh_shT hC j a x]
    simp only [Neck.shT, sub_zero]
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum, sum_cutT_tauT, mul_one]

/-- `j ∂_s σ = ∂_t σ` in the polar coordinates of a neck chart. -/
lemma gwIsoFD_j_ds (j : Fin A.nn) (x : ℝ × ℝ) :
    X.j.J (X.polar (A.hol j) x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (1, 0)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (0, 1) := by
  have hp : expPolar x ∈ (A.hol j).target := by rw [hC.target j]; trivial
  exact (polar_deriv (A.isHol j) hp ((hC.smooth_symm j _).mdifferentiableAt (by simp))).2.symm

/-- **The neck blocks of the glued tuple** represent the anti-linear part of the glued form. -/
theorem gwIsoFD_neck_glue {v : (fibreBlocks A δ h0 hmono) 0} {ξs : Fin A.nd → Form E X}
    {ξN : Fin A.nn → Form E X} (hv : IsGlueRep J v ξs ξN)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (H.val ((gwIsoFD_glue hT hC F (J.J q) δ h0 hmono v).2 jk) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      formNeckRep A jk.1 jk.2 (projF (J.J q) (glueForm F ξs ξN)) := by
  obtain ⟨j, k⟩ := jk
  obtain ⟨hd, hn, ha⟩ := hv
  choose f hf hf' using hd
  choose g hg hg' using hn
  have h1 : (H.val ((Neck.mulHL (chiN (A.s0 j)) (mult_chiN _ 2)) (v.2 (j, k))) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => chiN (A.s0 j) x.1 * g j k x := by
    filter_upwards [Neck.val_mulHL (chiN (A.s0 j)) (mult_chiN _ 2) (v.2 (j, k)), hg j k]
      with x e1 e2
    rw [← e2]; exact e1
  have h2 : ∀ i a d l, (H.val (Neck.shH 0 (thetaN a) (((F.Dd j i a).op 2
      (Neck.δ_nonneg δ h0 hmono 0)
      (gwIsoFD_contDiff_cDN hC hT (J.J q) j i a (F.ρ i) (F.hρ i) (F.hρn i j) d k l)
      (gwIsoFD_hsD hT hC F (J.J q) j i a d k l) (Neck.δ_nonneg δ h0 hmono 0)) (v.1 (i, d, l)))) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => cDN A (J.J q) j i a (F.ρ i) d k l
          (Neck.shT 0 (thetaN a) x) * f i d l ((F.Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) := by
    intro i a d l
    exact (Neck.val_shH _ _ _).trans
      ((Neck.measurePreserving_shT _ _).quasiMeasurePreserving.ae_eq_comp
        ((ChartChange.coeFn_op
            (gwIsoFD_contDiff_cDN hC hT (J.J q) j i a (F.ρ i) (F.hρ i) (F.hρn i j) d k l)
            (gwIsoFD_hsD hT hC F (J.J q) j i a d k l) (Neck.δ_nonneg δ h0 hmono 0)
            (v.1 (i, d, l))).trans
          (ChartChange.comp_congr (gwIsoFD_hsD hT hC F (J.J q) j i a d k l) (hf i d l))))
  have e : (gwIsoFD_glue hT hC F (J.J q) δ h0 hmono v).2 (j, k) =
      (Neck.mulHL (chiN (A.s0 j)) (mult_chiN _ 2)) (v.2 (j, k)) +
      ∑ i, ∑ a, ∑ d, ∑ l, Neck.shH 0 (thetaN a) (((F.Dd j i a).op 2
        (Neck.δ_nonneg δ h0 hmono 0)
        (gwIsoFD_contDiff_cDN hC hT (J.J q) j i a (F.ρ i) (F.hρ i) (F.hρn i j) d k l)
        (gwIsoFD_hsD hT hC F (J.J q) j i a d k l) (Neck.δ_nonneg δ h0 hmono 0))
          (v.1 (i, d, l))) := by
    change gwIsoFD_neckOut hT hC F (J.J q) δ h0 hmono (j, k) v = _
    simp only [gwIsoFD_neckOut, add_apply, FunLike.coe_sum,
      Finset.sum_apply]
    rfl
  rw [e]
  filter_upwards [val_add_ae _ _, h1, coeFn_sum4H fun i a d l =>
      Neck.shH 0 (thetaN a) (((F.Dd j i a).op 2 (Neck.δ_nonneg δ h0 hmono 0)
        (gwIsoFD_contDiff_cDN hC hT (J.J q) j i a (F.ρ i) (F.hρ i) (F.hρn i j) d k l)
        (gwIsoFD_hsD hT hC F (J.J q) j i a d k l) (Neck.δ_nonneg δ h0 hmono 0)) (v.1 (i, d, l))),
    ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun d => ae_all_iff.2 fun l =>
      h2 i a d l] with x e1 e2 e3 e4
  rw [e1, e2, e3]
  simp only [e4]
  set Y := X.polar (A.hol j) x with hY
  set ds : E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (1, 0) with hds
  set dt : E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (0, 1) with hdt
  have hD : ∀ i, ∑ a, ∑ d, ∑ l, cDN A (J.J q) j i a (F.ρ i) d k l (Neck.shT 0 (thetaN a) x) *
      f i d l ((F.Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) =
        Real.smoothTransition (x.1 - A.s0 j) * F.ρ i Y *
          ((1 / 2 : ℝ) * (crd k (ξs i Y ds) + crd k (J.J q (ξs i Y dt)))) := by
    intro i
    rw [Finset.sum_congr rfl fun a _ =>
      gwIsoFD_discToNeck_pt hT hC F (J.J q) j i a k (ξs i) (hf' i) x, ← Finset.sum_mul,
      gwIsoFD_sum_nDf hT hC]
  rw [Finset.sum_congr rfl fun i _ => hD i]
  -- the glued form along the neck
  have hΞ : A.s0 j ≤ x.1 → ∀ w, glueForm F ξs ξN Y w =
      ∑ i, F.ρ i Y • ξs i Y w + chiN (A.s0 j) x.1 • ξN j Y w := by
    intro hx0 w
    simp only [glueForm, add_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, hY, gwIsoKD_chiSN_polar_cross hC j _ hx0, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hR : formNeckRep A j k (projF (J.J q) (glueForm F ξs ξN)) x =
      Real.smoothTransition (x.1 - A.s0 j) * ((1 / 2 : ℝ) *
        ((∑ i, F.ρ i Y * crd k (ξs i Y ds) + chiN (A.s0 j) x.1 * crd k (ξN j Y ds)) +
          (∑ i, F.ρ i Y * crd k (J.J q (ξs i Y dt)) +
            chiN (A.s0 j) x.1 * crd k (J.J q (ξN j Y dt))))) := by
    by_cases hx0 : A.s0 j ≤ x.1
    swap
    · have hz : Real.smoothTransition (x.1 - A.s0 j) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hx0])
      simp only [formNeckRep, hz, zero_mul]
    have h := neck_val k (glueForm F ξs ξN Y) (J.J q) (X.j.J Y) ds dt (gwIsoFD_j_ds hT hC j x)
    rw [hΞ hx0, hΞ hx0] at h
    simp only [map_add, map_sum, map_smul, smul_eq_mul] at h
    refine Eq.trans ?_ (congrArg (Real.smoothTransition (x.1 - A.s0 j) * ·) h)
    simp only [formNeckRep, NodalSurface.formInPolar, tcc_const]
    rfl
  rw [hR]
  have hN : chiN (A.s0 j) x.1 * g j k x = Real.smoothTransition (x.1 - A.s0 j) *
      ((1 / 2 : ℝ) * (chiN (A.s0 j) x.1 * crd k (ξN j Y ds) +
        chiN (A.s0 j) x.1 * crd k (J.J q (ξN j Y dt)))) := by
    by_cases hx : x.1 ≤ A.s0 j + 1 / 2
    · rw [chiN_zero hx]; ring
    have hx' : A.s0 j + 1 / 2 ≤ x.1 := (not_le.1 hx).le
    have hat := gwIsoFD_antiJ_dt hC J j x (ha j x hx')
    rw [← hY, ← hds, ← hdt] at hat
    have hJJ : J.J q (J.J q (ξN j Y ds)) = -ξN j Y ds := by
      have := congrArg (fun L : E →L[ℝ] E => L (ξN j Y ds)) (J.sq q)
      simpa using this
    rw [hg' j k x hx', hat, map_neg, hJJ, neg_neg]
    simp only [formNeckRep, NodalSurface.formInPolar, tcc_const]
    rw [← hY, ← hds]
    ring
  rw [hN]
  exact alg_glue _ _ _ _ (fun i => F.ρ i Y) (fun i => crd k (ξs i Y ds))
    (fun i => crd k (J.J q (ξs i Y dt)))

omit hT hC in
lemma gwIsoFD_val_half_add {hd : 0 ≤ δ 0} {a b : H 2 hd} {fa fb : ℝ × ℝ → ℝ}
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] fa) (hb : (H.val b : ℝ × ℝ → ℝ) =ᵐ[cyl] fb) :
    (H.val ((1 / 2 : ℝ) • (a + b)) : ℝ × ℝ → ℝ) =ᵐ[cyl] (1 / 2 : ℝ) • (fa + fb) := by
  filter_upwards [val_smul_ae (1 / 2 : ℝ) (a + b), val_add_ae a b, ha, hb] with x e1 e2 e3 e4
  rw [e1, e2, e3, e4]; rfl

/-- **`Φ` represents the anti-linear part of the glued form.** -/
theorem gwIsoFD_isFormRep_phi {v : (fibreBlocks A δ h0 hmono) 0} {ξs : Fin A.nd → Form E X}
    {ξN : Fin A.nn → Form E X} (hv : IsGlueRep J v ξs ξN) :
    IsFormRep (projF (J.J q) (glueForm F ξs ξN)) (gwIsoFD_phi hT hC F (J.J q) δ h0 hmono v) := by
  refine ⟨fun i d k => ?_, fun j k => gwIsoFD_neck_glue hT hC F J hv (j, k)⟩
  have e : fDiscBlock (gwIsoFD_phi hT hC F (J.J q) δ h0 hmono v) i d k =
      (1 / 2 : ℝ) • ((gwIsoFD_glue hT hC F (J.J q) δ h0 hmono v).1 (i, d, k) +
        (projPN hT (J.J q) δ h0 hmono (gwIsoFD_glue hT hC F (J.J q) δ h0 hmono v)).1 (i, d, k)) :=
    rfl
  rw [e, projF, formDiscRep_smul, formDiscRep_add]
  exact gwIsoFD_val_half_add (gwIsoFD_disc_glue hT hC F J hv (i, d, k))
    (proj_disc hT J (gwIsoFD_disc_glue hT hC F J hv) (i, d, k))

end Rep

/-! ## 3. The identity on the fibre -/

section Ident

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q}
  {A : SectionAtlas (E := E) X (fun _ => q)} (hC : gwIsoKD_Charts A) (F : FormGlueN A)
  (J : AlmostComplexStructure E Q) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (hpn : ∀ j (x : ℝ × ℝ), ∀ p ∈ X.nodes, X.polar (A.hol j) x ∉ p)
include hT hC hpn

/-- **`Φ` is the identity on the representatives of the forms anti-linear off the nodes**, when
the polar coordinates avoid the nodal points. -/
theorem gwIsoFD_phi_eq_self {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ formsSub J A δ h0 hmono) :
    gwIsoFD_phi hT hC F (J.J q) δ h0 hmono v = v := by
  obtain ⟨ξ, ha, hr⟩ := hv
  have hg : IsGlueRep J v (fun _ => ξ) (fun _ => ξ) :=
    ⟨fun i d k => ⟨_, hr.1 i d k, fun _ _ => rfl⟩, fun j k => ⟨_, hr.2 j k, fun _ _ => rfl⟩,
      fun j x _ => ha _ (hpn j x)⟩
  have hΞ : glueForm F (fun _ => ξ) (fun _ => ξ) = ξ := by
    funext y
    simp only [glueForm]
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, F.hsum y, one_smul]
  have h := gwIsoFD_isFormRep_phi hT hC F J hg
  rw [hΞ] at h
  refine (isFormRep_congr ?_ ?_ h).unique hr
  · intro i d k p
    by_cases hp : discCut p = 0
    · simp [formDiscRep, hp]
    have hoff := A.disc_avoid i p (discD_of_discCut_ne hp)
    simp only [formDiscRep, formAt_of_const (fun _ => rfl), projF_of_mem (ha _ hoff)]
  · intro j k x
    simp only [formNeckRep, NodalSurface.formInPolar, projF_of_mem (ha _ (hpn j x))]

/-- **`Φ` is the identity on the fibre.** -/
theorem gwIsoFD_phi_eq_self_fibre {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace J A δ h0 hmono) : gwIsoFD_phi hT hC F (J.J q) δ h0 hmono v = v := by
  rw [← SetLike.mem_coe, fibreSpace, Submodule.topologicalClosure_coe] at hv
  exact (show EqOn (gwIsoFD_phi hT hC F (J.J q) δ h0 hmono) id
      (formsSub J A δ h0 hmono : Set _) from
    fun v hv => gwIsoFD_phi_eq_self hT hC F J hpn hv).closure
      (gwIsoFD_phi hT hC F (J.J q) δ h0 hmono).continuous continuous_id hv

end Ident

end GWMemoir
