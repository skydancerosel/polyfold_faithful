import GWMemoir.Torus4ZX1

/-!
# The transfer of forms from the two spheres to the sphere, II: the neck pieces, pointwise

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66).

The form version of the neck pieces of `GWMemoir.Torus4GlobK5`, following
`GWMemoir.LinearCRNodesDenseOp.neckToDisc_pt`.  For a neck `j` of an atlas `A` of `twoSpheres`
with the standard neck chart at `ι_b(e₂)` and the glueing charts, read in a disc `(z, ε)` of `S²`
through the change of charts `t4kkFn` of `GWMemoir.Torus4GlobK3`:

* `zx_polarSh_side`, `zx_polar_off`: the shifted polar coordinates of the neck are those of
  `σ₋₁` on the sphere `b`, and they avoid the nodes;
* `zx_formAt_eq_polar`: `ξ(∂_d)` in the disc through the derivative of the polar coordinates;
* `zxMn`, `zxCn`: the Jacobian coefficient and the neck coefficient, smooth with support in the
  compact set of the piece (`zx_contDiff_Cn`, `zx_tsupport_Cn`);
* **`zx_neck_pt`**: for a form anti-linear on the neck, the neck blocks carried into the disc,
  piece `a`, are `β_disc · κ · τ_a · ξ(∂_d)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section NeckPt

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {c0 : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)}

lemma zx_polarSh_side {j : Fin A.nn} {b : Bool} (hh : A.hol j = nodeChart (t4kkι b (pt 2)))
    (α β : ℝ) (y : ℝ × ℝ) : polarSh A j α β y = t4kkι b (t4kkP α β y) := by
  rw [polarSh, hh, t4kk_polar_side]
  simp only [t4kkP, add_zero]

lemma zx_t4kkP_ne (α β : ℝ) (y : ℝ × ℝ) : t4kkP α β y ≠ pt 2 := fun h =>
  expPolar_ne_zero (y.1 + α, y.2 + β) (by rw [← t4kkH_t4kkP, h, t4kkH_pt2])

/-- The polar coordinates of a standard neck avoid the nodes. -/
lemma zx_polar_off {j : Fin A.nn} {b : Bool} (hh : A.hol j = nodeChart (t4kkι b (pt 2)))
    (x : ℝ × ℝ) : ∀ p ∈ twoSpheres.nodes, twoSpheres.polar (A.hol j) x ∉ p := by
  intro p hp hx
  rw [hh, t4kk_polar_side] at hx
  have hne := zx_t4kkP_ne 0 0 x
  have hp' : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  subst hp'
  rcases Sym2.mem_iff.1 hx with h | h <;> cases b <;>
    first | exact hne (Sum.inl_injective h) | exact hne (Sum.inr_injective h) |
      exact Sum.inl_ne_inr h | exact Sum.inr_ne_inl h

variable (hG : GlueCharts A)
include hG

/-- **`ξ(∂_d)` in a disc `(z, ε)` of the sphere `b` at a point of the neck `j`**:
`ε⁻¹ ξ(σ_*(DF e_d))`, `F` the change of charts `t4kkFn` from the disc to the neck (rotated by
`θ a`). -/
theorem zx_formAt_eq_polar {j : Fin A.nn} {b : Bool} (hh : A.hol j = nodeChart (t4kkι b (pt 2)))
    {z : S2} {ε : ℝ} (hε : ε ≠ 0) (a : Fin 2) {p : ℝ × ℝ} (hp : p ∈ t4kkUn z ε a)
    (ν : Form E twoSpheres) (d : Fin 2) :
    formAt (X := twoSpheres) (fun _ => c0) (t4kkι b z) ν (twoSpheres.discPt (t4kkι b z) ε p)
        (EuclideanSpace.single d 1) =
      ε⁻¹ • ν (twoSpheres.discPt (t4kkι b z) ε p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j))
          ((t4kkFn z ε (A.s0 j) a p).1 + A.s0 j, (t4kkFn z ε (A.s0 j) a p).2 + -thetaN a)
          (fderiv ℝ (t4kkFn z ε (A.s0 j) a) p (dir2 d))) := by
  rw [formAt_single_eq twoSpheres_chartsOnto _ hε]
  congr 2
  have hev : polarSh A j (A.s0 j) (-thetaN a) ∘ t4kkFn z ε (A.s0 j) a =ᶠ[𝓝 p]
      twoSpheres.discPt (t4kkι b z) ε := by
    filter_upwards [t4kk_isOpen_Un.mem_nhds hp] with p' hp'
    have h2 : cSgn a * t4kkW z ε p' ∈ Complex.slitPlane := hp'.2
    rw [Function.comp_apply, zx_polarSh_side hh,
      t4kkP_Fn hp'.1 (right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)), t4kk_discPt_side]
  rw [← hev.mfderiv_eq]
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (t4kkFn z ε (A.s0 j) a) p :=
    ((t4kk_contDiffAt_Fn hp).differentiableAt (by simp)).mdifferentiableAt
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (polarSh A j (A.s0 j) (-thetaN a))
      (t4kkFn z ε (A.s0 j) a p) := (contMDiff_polarSh hG j _ _ _).mdifferentiableAt (by simp)
  rw [mfderiv_comp p hg hf, mfderiv_eq_fderiv, mfderiv_polarSh hG]
  rfl

end NeckPt

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Jacobian coefficient `ε⁻¹ ((DF e_d)_s δ_{kl} - J_{kl} (DF e_d)_t)`. -/
def zxMn (J₀ : E →L[ℝ] E) (z : S2) (ε s₀ : ℝ) (a d : Fin 2) (k l : Fin (Module.finrank ℝ E))
    (p : ℝ × ℝ) : ℝ :=
  ε⁻¹ * ((if k = l then (fderiv ℝ (t4kkFn z ε s₀ a) p (dir2 d)).1 else 0) -
    Jm J₀ k l * (fderiv ℝ (t4kkFn z ε s₀ a) p (dir2 d)).2)

/-- **The neck coefficient** `c_n · m_{d k l}`. -/
def zxCn (J₀ : E →L[ℝ] E) (z : S2) (ε s₀ : ℝ) (a : Fin 2) (κ : S2 → ℝ) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) : ℝ :=
  t4kkCn z ε s₀ a κ p * zxMn J₀ z ε s₀ a d k l p

lemma zx_contDiffOn_Mn (J₀ : E →L[ℝ] E) (z : S2) (ε s₀ : ℝ) (a d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (zxMn J₀ z ε s₀ a d k l) (t4kkUn z ε a) := by
  intro p hp
  have hF : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (t4kkFn z ε s₀ a) p (dir2 d)) p :=
    ((t4kk_contDiffAt_Fn hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun p => (fderiv ℝ (t4kkFn z ε s₀ a) p (dir2 d)).1) p :=
    contDiff_fst.contDiffAt.comp p hF
  have h2 : ContDiffAt ℝ ∞ (fun p => (fderiv ℝ (t4kkFn z ε s₀ a) p (dir2 d)).2) p :=
    contDiff_snd.contDiffAt.comp p hF
  refine ContDiffAt.contDiffWithinAt ?_
  unfold zxMn
  split_ifs
  · exact contDiffAt_const.mul (h1.sub (contDiffAt_const.mul h2))
  · exact contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul h2))

lemma zx_contDiff_Cn (J₀ : E →L[ℝ] E) {z : S2} {ε s₀ : ℝ} {a : Fin 2}
    (κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hκ : T4kkNeckSupp s₀ κ) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (zxCn J₀ z ε s₀ a κ d k l) :=
  contDiff_mul_of_tsupport (t4kk_contDiff_Cn κ hκ) t4kk_isOpen_Un
    ((t4kk_tsupport_Cn hκ).trans (t4kk_Kn_sub_Un hκ)) (zx_contDiffOn_Mn J₀ z ε s₀ a d k l)

lemma zx_tsupport_Cn (J₀ : E →L[ℝ] E) {z : S2} {ε s₀ : ℝ} {a : Fin 2} {κ : S2 → ℝ}
    (hκ : T4kkNeckSupp s₀ κ) (d : Fin 2) (k l : Fin (Module.finrank ℝ E)) :
    tsupport (zxCn J₀ z ε s₀ a κ d k l) ⊆ t4kkKn z ε a κ :=
  (tsupport_mul_subset_left (f := t4kkCn z ε s₀ a κ)).trans (t4kk_tsupport_Cn hκ)

end Coef

section Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {c0 : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)} (hG : GlueCharts A)
include hG

/-- **The neck block `j` carried into the disc `(z, ε)` of the sphere `b`**, piece `a`,
pointwise: for a form anti-linear on the neck, `β_disc · κ · τ_a · ξ(∂_d)`. -/
theorem zx_neck_pt (J : AlmostComplexStructure E E) {j : Fin A.nn} {b : Bool}
    (hh : A.hol j = nodeChart (t4kkι b (pt 2))) {z : S2} {ε : ℝ} (hε : ε ≠ 0) (a : Fin 2)
    {κ : S2 → ℝ} (hκ : T4kkNeckSupp (A.s0 j) κ) {D : ChartChange}
    (hDK : D.K = t4kkKn z ε a κ) (hDψ : ∀ p ∈ D.K, D.ψ p = t4kkFn z ε (A.s0 j) a p)
    (d : Fin 2) (k : Fin (Module.finrank ℝ E)) {ν : Form E twoSpheres}
    (hν : ∀ x : ℝ × ℝ, ν (twoSpheres.polar (A.hol j) x) ∈
      twoSpheres.antiLinearForms J c0 (twoSpheres.polar (A.hol j) x)) (p : ℝ × ℝ) :
    ∑ l, zxCn (J.J c0) z ε (A.s0 j) a κ d k l p *
        formNeckRep A j l ν (Neck.shT (-A.s0 j) (thetaN a) (D.ψ p)) =
      discCut p * κ (sphere3.discPt z ε p) * tauAng a (t4kkW z ε p) *
        crd k (formAt (X := twoSpheres) (fun _ => c0) (t4kkι b z) ν
          (twoSpheres.discPt (t4kkι b z) ε p) (EuclideanSpace.single d 1)) := by
  by_cases hK : p ∈ t4kkKn z ε a κ
  swap
  · have h0 : ∀ l, zxCn (J.J c0) z ε (A.s0 j) a κ d k l p = 0 := fun l =>
      image_eq_zero_of_notMem_tsupport fun h => hK (zx_tsupport_Cn _ hκ d k l h)
    have h1 : discCut p * κ (sphere3.discPt z ε p) * tauAng a (t4kkW z ε p) = 0 := by
      by_contra h; exact hK (t4kk_mem_Kn_of_ne h)
    simp [h0, h1]
  have hU := t4kk_Kn_sub_Un hκ hK
  have hw : t4kkW z ε p ≠ 0 :=
    right_ne_zero_of_mul (Complex.slitPlane_ne_zero (show cSgn a * t4kkW z ε p ∈
      Complex.slitPlane from hU.2))
  set y := t4kkFn z ε (A.s0 j) a p with hy
  have hψ : D.ψ p = y := hDψ p (hDK ▸ hK)
  set x0 : ℝ × ℝ := (y.1 + A.s0 j, y.2 + -thetaN a) with hx0
  obtain ⟨n, hn⟩ := Neck.rot_int (thetaN a) y.2
  have hx' : Neck.shT (-A.s0 j) (thetaN a) y = (x0.1, x0.2 + n) := by
    simp only [Neck.shT, hn, hx0, sub_neg_eq_add]; ext <;> simp; ring
  have hpol : twoSpheres.polar (A.hol j) (x0.1, x0.2 + n) = twoSpheres.polar (A.hol j) x0 :=
    polar_add_int (A.hol j) _ _ n
  have hmf := mfderiv_polar_add_int hG j x0.1 x0.2 n
  have hY : twoSpheres.polar (A.hol j) x0 = twoSpheres.discPt (t4kkι b z) ε p := by
    have e : twoSpheres.polar (A.hol j) x0 = polarSh A j (A.s0 j) (-thetaN a) y := rfl
    rw [e, zx_polarSh_side hh, t4kkP_Fn hU.1 hw, t4kk_discPt_side]
  set F0 := ν (twoSpheres.polar (A.hol j) x0)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) x0 (1, 0)) with hF0
  have hgl : ∀ l, formNeckRep A j l ν (Neck.shT (-A.s0 j) (thetaN a) y) =
      Real.smoothTransition y.1 * crd l F0 := by
    intro l
    rw [hx', formNeckRep]
    simp only [NodalSurface.formInPolar, tcc_const]
    rw [hpol, hmf]
    congr 2
    simp [hx0]
  have hdt := antiJ_dt hG J j x0 (hν x0)
  have hfa := zx_formAt_eq_polar hG hh hε a hU ν d
  set u := fderiv ℝ (t4kkFn z ε (A.s0 j) a) p (dir2 d) with hu
  have hu' : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hval : crd k (formAt (X := twoSpheres) (fun _ => c0) (t4kkι b z) ν
      (twoSpheres.discPt (t4kkι b z) ε p) (EuclideanSpace.single d 1)) =
      ε⁻¹ * (u.1 * crd k F0 - u.2 * ∑ l, Jm (J.J c0) k l * crd l F0) := by
    rw [hfa, ← hY]
    have hlin : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) x0 u =
        u.1 • mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) x0 ((1 : ℝ), (0 : ℝ)) +
          u.2 • mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) x0
            ((0 : ℝ), (1 : ℝ)) := by
      let L : ℝ × ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) x0
      change L u = u.1 • L (1, 0) + u.2 • L (0, 1)
      conv_lhs => rw [hu']
      rw [L.map_add, L.map_smul, L.map_smul]
    rw [hlin]
    let M : E2 →L[ℝ] E := ν (twoSpheres.polar (A.hol j) x0)
    let L : ℝ × ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) x0
    have h10 : M (L (1, 0)) = F0 := rfl
    have h01 : M (L (0, 1)) = -(J.J c0) F0 := hdt
    change crd k (ε⁻¹ • M (u.1 • L (1, 0) + u.2 • L (0, 1))) = _
    rw [M.map_add, M.map_smul, M.map_smul, h10, h01]
    simp only [map_smul, map_add, map_neg, smul_eq_mul, crd_J]
    ring
  rw [hval, hψ]
  have hb := t4kk_Cn_mul hκ hDK hDψ p
  rw [hψ] at hb
  have e1 : ∀ l, zxCn (J.J c0) z ε (A.s0 j) a κ d k l p *
      formNeckRep A j l ν (Neck.shT (-A.s0 j) (thetaN a) y) =
      (t4kkCn z ε (A.s0 j) a κ p * Real.smoothTransition y.1) *
        (zxMn (J.J c0) z ε (A.s0 j) a d k l p * crd l F0) := by
    intro l; rw [hgl, zxCn]; ring
  rw [Finset.sum_congr rfl fun l _ => e1 l, ← Finset.mul_sum, hb]
  have e2 : ∑ l, zxMn (J.J c0) z ε (A.s0 j) a d k l p * crd l F0 =
      ε⁻¹ * (u.1 * crd k F0 - u.2 * ∑ l, Jm (J.J c0) k l * crd l F0) := by
    simp only [zxMn, ← hu]
    have : ∀ l, ε⁻¹ * ((if k = l then u.1 else 0) - Jm (J.J c0) k l * u.2) * crd l F0 =
        ε⁻¹ * ((if k = l then u.1 * crd l F0 else 0) -
          u.2 * (Jm (J.J c0) k l * crd l F0)) := fun l => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun l _ => this l, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← Finset.mul_sum]
  rw [e2]

end Pointwise

end GWMemoir
