import GWMemoir.SaDiskNlDisks

/-!
# The glued surface of a small disk structure with Möbius coordinates, and Lemma 3.14

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14) and §3.2, Lemma 3.14 (pp. 70–71), for the small disk structure `D'` of
`GWMemoir.SaDiskNlDisks`, whose coordinates at the nodal points are `ζ_x = h_{β_x} ∘ χ` and
`ζ_y = h_{β_y} ∘ χ` with `h_β(z) = z / (1 + β z)`, against the standard structure `D`.

* **`sdnl_Fa`**: the bijection `F_a : S_a → S'_a` of the glued surfaces of `D` and `D'` (same
  gluing parameter `a`), given by `M_{β_x} ⊔ M_{β_y}` on the cores and the identity on `Z_a`.
* **`SdnlM`**, **`sdnl_j`**: `S'_a` as a Riemann surface, with the complex structure `j'(a)`
  for which `Φ'_a = Φ_a ∘ F_a⁻¹ : S'_a → S²` is a holomorphic diffeomorphism
  (`sdnl_Phi'_holo`).  On the pieces, `Φ'_a` is `M_{β_x}⁻¹` on the first core and on `Z_a` read
  through `σ'_x` (`sdnl_Phi'_core1`, `sdnl_Phi'_cyl_σx`), and `χ⁻¹(c(a) · σ₁(M_{β_y}⁻¹ ·))` on
  the second core (`sdnl_Phi'_core2`); `M_β⁻¹` is holomorphic (`sdnl_Minv_holo`), so `j'(a)` is
  the complex structure of the pieces of `S'_a`.
* **`sdnl_FaM_holo`**: `F_a : (S_a, j(a)) → (S'_a, j'(a))` is smooth and holomorphic.
* **`memoir_lemma_3_14_node_mob_partial`**: what is proved of Lemma 3.14 between `D` and `D'`.
  `F_a` is a biholomorphism with `a' = a`, the identity on `Z_a`, but it moves the marked
  point `e₀` (`sdnl_Fa_marked_ne`), so it is not the `φ_a` of Lemma 3.14.  A biholomorphism
  `S_a → S'_{a'}` keeping the four marked points is `Φ'_{a'}⁻¹ ∘ μ ∘ Φ_a` with `μ` a Möbius map
  of `S²`; it exists exactly when the cross ratios of the four marked points agree, which
  determines `a'` as an implicit function of `a`.  That parameter map, its smoothness at
  `a = 0` through the gluing profile, and general holomorphic germs `h_x`, `h_y` (for which the
  glued surface has no explicit uniformization) are not formalized here.
* **`memoir_lemma_3_14_node_mob_witness_partial`**: at `β_x = β_y = -1`, `h(z) = z / (1 - z) =
  z + z² + …`, and `a = 1/4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The inverse `M_β⁻¹ = h_β` -/

section Minv

variable {β : ℂ} (hβ0 : β ≠ 0)

lemma sdnl_M_symm_chi {w : ℂ} (hw : 1 + β * w ≠ 0) :
    (sdnl_MD hβ0).symm (nodeU_chart.symm w) = nodeU_chart.symm (sdnl_h β w) := by
  have h1 : 1 - β * (w / (1 + β * w)) = 1 / (1 + β * w) := by field_simp; ring
  have h2 : 1 - β * sdnl_h β w ≠ 0 := by
    rw [sdnl_h, h1]; exact one_div_ne_zero hw
  have key : sdnl_MD hβ0 (nodeU_chart.symm (sdnl_h β w)) = nodeU_chart.symm w := by
    rw [sdnl_MD_apply, sdnl_M_chi hβ0 h2, sdnl_h, h1, div_div_eq_mul_div, div_one,
      div_mul_cancel₀ w hw]
  rw [← key, Diffeomorph.symm_apply_apply]

/-- **`M_β⁻¹` is holomorphic**: `T M_β⁻¹ ∘ j = j ∘ T M_β⁻¹` on `S²`. -/
theorem sdnl_Minv_holo (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((sdnl_MD hβ0).symm : S2 → S2) y).comp (jStdMap y) =
      (jStdMap ((sdnl_MD hβ0).symm y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((sdnl_MD hβ0).symm : S2 → S2) y) :=
  (nodeSaMfd_mob_smooth (p := 1) (q := -0) (r := -(-β)) (t := 1) (by rwa [neg_neg])
    (by simp) y).2

include hβ0 in
/-- `M_β` moves `e₀ = χ⁻¹(1)` when `β ≠ 0, 1`. -/
lemma sdnl_M_pt0_ne (hβ1 : β ≠ 1) : sdnl_M β (pt 0) ≠ pt 0 := by
  have h1 : 1 - β * 1 ≠ 0 := fun h => hβ1 (by linear_combination -h)
  have e0 : nodeU_chart.symm 1 = pt 0 := by
    rw [← nodeU_chart_pt0]; exact nodeU_chart.left_inv (nodeU_pt_mem_source 0 (by decide))
  rw [← e0, sdnl_M_chi hβ0 h1]
  intro h
  have h2 := nodeU_chart_symm_injective h
  rw [div_eq_one_iff_eq h1] at h2
  exact hβ0 (by linear_combination h2)

end Minv

/-! ## 2. The bijection `F_a : S_a → S'_a` and the glued surface `S'_a` -/

section Glue

variable {βx βy : ℂ} (hβx0 : βx ≠ 0) (hβy0 : βy ≠ 0) (hβx : ‖βx‖ ≤ 1) (hβy : ‖βy‖ ≤ 1)

lemma sdnl_core_iff (z : twoSpheres.S) :
    (z ∉ nodeU_stdDisks.Dx ∧ z ∉ nodeU_stdDisks.Dy) ↔
      (sdnl_E hβx0 hβy0 z ∉ (sdnl_Disks hβx0 hβy0 hβx hβy).Dx ∧
        sdnl_E hβx0 hβy0 z ∉ (sdnl_Disks hβx0 hβy0 hβx hβy).Dy) :=
  sdnl_map_core nodeU_stdDisks (sdnl_E hβx0 hβy0).injective (sdnl_E_continuous hβx0 hβy0)
    (congrArg Sum.inl (sdnl_M_pt2 hβx0)) (congrArg Sum.inr (sdnl_M_pt2 hβy0))
    (sdnl_marked hβx0 hβy0 hβx hβy) z

/-- **`F_a : S_a → S'_a`**: `M_{β_x} ⊔ M_{β_y}` on the cores, the identity on `Z_R`. -/
def sdnl_Fa (R : ℝ) :
    nodeU_Sa nodeU_stdDisks R ≃ nodeU_Sa (sdnl_Disks hβx0 hβy0 hβx hβy) R :=
  Equiv.sumCongr (Equiv.subtypeEquiv (sdnl_E hβx0 hβy0) (sdnl_core_iff hβx0 hβy0 hβx hβy))
    (Equiv.refl _)

lemma sdnl_Fa_cyl (R : ℝ) (z : Zcyl R) :
    sdnl_Fa hβx0 hβy0 hβx hβy R (Sum.inr z) = Sum.inr z := rfl

lemma sdnl_Fa_core (R : ℝ) (z : nodeU_Core nodeU_stdDisks) :
    sdnl_Fa hβx0 hβy0 hβx hβy R (Sum.inl z) =
      Sum.inl ⟨sdnl_E hβx0 hβy0 z.1, (sdnl_core_iff hβx0 hβy0 hβx hβy z.1).1 z.2⟩ := rfl

/-- `F_a` moves the marked point `e₀` when `β_x ≠ 1`. -/
theorem sdnl_Fa_marked_ne (hβx1 : βx ≠ 1) (R : ℝ) :
    sdnl_Fa hβx0 hβy0 hβx hβy R (nodeU_markedSa nodeU_stdDisks R 0) ≠
      nodeU_markedSa (sdnl_Disks hβx0 hβy0 hβx hβy) R 0 := by
  intro h
  have h1 := congrArg Subtype.val (Sum.inl_injective h)
  exact sdnl_M_pt0_ne hβx0 hβx1 (Sum.inl_injective h1)

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **`Φ'_a = Φ_a ∘ F_a⁻¹ : S'_a → S²`**. -/
def sdnl_Phi' (a : ℂ) : nodeU_Sa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength a) → S2 :=
  nodeSa_Phi a ∘ (sdnl_Fa hβx0 hβy0 hβx hβy (glLength a)).symm

/-- `Φ'_a` as an equivalence `S'_a ≃ S²`. -/
def sdnl_e : nodeU_Sa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength a) ≃ S2 :=
  (sdnl_Fa hβx0 hβy0 hβx hβy (glLength a)).symm.trans
    (Equiv.ofBijective (nodeSa_Phi a) (nodeSa_Phi_bijective ha0 ha))

lemma sdnl_e_apply (x : nodeU_Sa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength a)) :
    sdnl_e hβx0 hβy0 hβx hβy ha0 ha x = sdnl_Phi' hβx0 hβy0 hβx hβy a x := rfl

/-- `Φ'_a` on the first core: `M_{β_x}⁻¹`. -/
lemma sdnl_Phi'_core1 (q : S2) (hq) :
    sdnl_Phi' hβx0 hβy0 hβx hβy a (Sum.inl ⟨Sum.inl q, hq⟩) = (sdnl_MD hβx0).symm q := rfl

/-- `Φ'_a` on the second core: `χ⁻¹(c(a) · σ₁(M_{β_y}⁻¹ q))`. -/
lemma sdnl_Phi'_core2 (q : S2) (hq) :
    sdnl_Phi' hβx0 hβy0 hβx hβy a (Sum.inl ⟨Sum.inr q, hq⟩) =
      nodeU_chart.symm (nodeSa_c a * sig ((sdnl_MD hβy0).symm q)) := rfl

/-- `Φ'_a` on `Z_a`: `χ⁻¹(e^{-2π(s + 1 + it)})`. -/
lemma sdnl_Phi'_cyl (z : Zcyl (glLength a)) :
    sdnl_Phi' hβx0 hβy0 hβx hβy a (Sum.inr z) = nodeU_chart.symm (nodeU_ep (z.1.1, z.2)) := rfl

/-- `Φ'_a` on `Z_a`, read through the polar coordinates `σ'_x` of `D'`, is `M_{β_x}⁻¹`, the
map of the first core: the point `(s, t)` of `Z_a` is `σ'_x(s, t) = Sum.inl q`, and
`Φ'_a(s, t) = M_{β_x}⁻¹ q`. -/
lemma sdnl_Phi'_cyl_σx (z : Zcyl (glLength a)) (p : HalfP) (hs : p.1.1 = z.1.1)
    (ht : p.2 = z.2) (q : S2) (hq : (sdnl_Disks hβx0 hβy0 hβx hβy).σx p = Sum.inl q) :
    sdnl_Phi' hβx0 hβy0 hβx hβy a (Sum.inr z) = (sdnl_MD hβx0).symm q := by
  have hq' : sdnl_M βx (nodeU_chart.symm (nodeU_ep (p.1.1, p.2))) = q := Sum.inl_injective hq
  rw [sdnl_Phi'_cyl, ← hq', ← sdnl_MD_apply hβx0, Diffeomorph.symm_apply_apply, hs, ht]

/-- **`S'_a` as a Riemann surface**, with charts those of `S²` read through `Φ'_a`. -/
abbrev SdnlM : Type := SdlJT (sdnl_e hβx0 hβy0 hβx hβy ha0 ha)

/-- `Φ'_a` as a diffeomorphism `S'_a → S²`. -/
abbrev sdnl_Phi'_diffeo : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (SdnlM hβx0 hβy0 hβx hβy ha0 ha) S2 ∞ :=
  sdlJ_diffeo (sdnl_e hβx0 hβy0 hβx hβy ha0 ha)

/-- **The complex structure `j'(a)` of `S'_a`.** -/
abbrev sdnl_j : AlmostComplexStructure E2 (SdnlM hβx0 hβy0 hβx hβy ha0 ha) :=
  sdlJ_j (sdnl_e hβx0 hβy0 hβx hβy ha0 ha)

/-- **`Φ'_a : (S'_a, j'(a)) → (S², j)` is biholomorphic.** -/
theorem sdnl_Phi'_holo (x : SdnlM hβx0 hβy0 hβx hβy ha0 ha) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_Phi'_diffeo hβx0 hβy0 hβx hβy ha0 ha :
        SdnlM hβx0 hβy0 hβx hβy ha0 ha → S2) x).comp ((sdnl_j hβx0 hβy0 hβx hβy ha0 ha).J x) =
      (jStdMap (sdnl_Phi'_diffeo hβx0 hβy0 hβx hβy ha0 ha x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_Phi'_diffeo hβx0 hβy0 hβx hβy ha0 ha :
          SdnlM hβx0 hβy0 hβx hβy ha0 ha → S2) x) := by
  have h := sdlJ_mfderiv (sdnl_e hβx0 hβy0 hβx hβy ha0 ha) x
  rw [h, sdlJ_j_apply]
  ext v
  rfl

/-- `F_a` as a map of the Riemann surfaces `S_a → S'_a`. -/
def sdnl_FaM (x : NodeSaM a ha0 ha) : SdnlM hβx0 hβy0 hβx hβy ha0 ha :=
  sdnl_Fa hβx0 hβy0 hβx hβy (glLength a) x

local notation "ΦS" => (nodeSaMfd_Phi (ha0 := ha0) (ha := ha))
local notation "Φ'" => sdnl_Phi'_diffeo hβx0 hβy0 hβx hβy ha0 ha

lemma sdnl_FaM_eq (x : NodeSaM a ha0 ha) : Φ' (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha x) = ΦS x := by
  exact congrArg (nodeSa_Phi a) ((sdnl_Fa hβx0 hβy0 hβx hβy (glLength a)).symm_apply_apply x)

lemma sdnl_FaM_eq' (x : NodeSaM a ha0 ha) :
    sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha x = (Φ').symm (ΦS x) :=
  ((Φ').toEquiv.symm_apply_eq.2 (sdnl_FaM_eq hβx0 hβy0 hβx hβy ha0 ha x).symm).symm

/-- **`F_a` is smooth.** -/
theorem sdnl_FaM_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) :=
  fun x => ((Φ').symm.contMDiff.comp (ΦS).contMDiff x).congr_of_eventuallyEq
    (Eventually.of_forall fun y => sdnl_FaM_eq' hβx0 hβy0 hβx hβy ha0 ha y)

/-- **`F_a : (S_a, j(a)) → (S'_a, j'(a))` is holomorphic**: `TF_a ∘ j(a) = j'(a) ∘ TF_a`. -/
theorem sdnl_FaM_holo (x : NodeSaM a ha0 ha) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) x).comp
        ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x) =
      ((sdnl_j hβx0 hβy0 hβx hβy ha0 ha).J (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) x :=
    (sdnl_FaM_smooth hβx0 hβy0 hβx hβy ha0 ha x).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ' : SdnlM hβx0 hβy0 hβx hβy ha0 ha → S2)
      (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha x) := (Φ').contMDiff.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp x hd2 hd1
  have hc : (Φ' : SdnlM hβx0 hβy0 hβx hβy ha0 ha → S2) ∘ sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha =
      ΦS := funext fun y => sdnl_FaM_eq hβx0 hβy0 hβx hβy ha0 ha y
  rw [hc, sdlJ_mfderiv, nodeSaMfd_mfderiv_Phi] at e1
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) x =
      ContinuousLinearMap.id ℝ E2 :=
    ContinuousLinearMap.ext fun v => (congrArg (fun f => f v) e1).symm
  have h3 : sdnl_e hβx0 hβy0 hβx hβy ha0 ha (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha x) = ΦS x :=
    sdnl_FaM_eq hβx0 hβy0 hβx hβy ha0 ha x
  rw [e2, nodeSaMfd_j_apply, sdlJ_j_apply, h3]
  rfl

end Glue

/-! ## 3. Lemma 3.14 between `D` and `D'`: what is proved -/

/-- **Lemma 3.14 between the standard structure `D` and the structure `D'` with the Möbius
coordinates `h_{β_x}`, `h_{β_y}` at the nodal points, partial.**  For `0 < |a| < 1/2`:
`S'_a` with `j'(a)` is a compact connected Riemann surface, biholomorphic to `(S², j)` by
`Φ'_a`; `F_a : (S_a, j(a)) → (S'_a, j'(a))` is a bijection, smooth and holomorphic, the
identity on `Z_a` and `M_{β_x} ⊔ M_{β_y}` on the cores, with the same gluing parameter; and
`F_a` moves the marked point `e₀` when `β_x ≠ 1`.  The marked-point preserving `φ_a` and the
parameter map `a ↦ a'` of Lemma 3.14 are not part of this statement. -/
theorem memoir_lemma_3_14_node_mob_partial {βx βy : ℂ} (hβx0 : βx ≠ 0) (hβy0 : βy ≠ 0)
    (hβx : ‖βx‖ ≤ 1) (hβy : ‖βy‖ ≤ 1) (hβx1 : βx ≠ 1) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (CompactSpace (SdnlM hβx0 hβy0 hβx hβy ha0 ha) ∧
      ConnectedSpace (SdnlM hβx0 hβy0 hβx hβy ha0 ha) ∧ T2Space (SdnlM hβx0 hβy0 hβx hβy ha0 ha) ∧
      ∀ x : SdnlM hβx0 hβy0 hβx hβy ha0 ha,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_Phi'_diffeo hβx0 hβy0 hβx hβy ha0 ha :
            SdnlM hβx0 hβy0 hβx hβy ha0 ha → S2) x).comp ((sdnl_j hβx0 hβy0 hβx hβy ha0 ha).J x) =
          (jStdMap (sdnl_Phi'_diffeo hβx0 hβy0 hβx hβy ha0 ha x)).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_Phi'_diffeo hβx0 hβy0 hβx hβy ha0 ha :
              SdnlM hβx0 hβy0 hβx hβy ha0 ha → S2) x)) ∧
    Bijective (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) ∧
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) ∧
    (∀ x : NodeSaM a ha0 ha,
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) x).comp
          ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x) =
        ((sdnl_j hβx0 hβy0 hβx hβy ha0 ha).J (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha x)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_FaM hβx0 hβy0 hβx hβy ha0 ha) x)) ∧
    (∀ z : Zcyl (glLength a), sdnl_Fa hβx0 hβy0 hβx hβy (glLength a) (Sum.inr z) = Sum.inr z) ∧
    (∀ z : nodeU_Core nodeU_stdDisks, ∃ w : nodeU_Core (sdnl_Disks hβx0 hβy0 hβx hβy),
      sdnl_Fa hβx0 hβy0 hβx hβy (glLength a) (Sum.inl z) = Sum.inl w ∧
        w.1 = sdnl_E hβx0 hβy0 z.1) ∧
    sdnl_Fa hβx0 hβy0 hβx hβy (glLength a) (nodeU_markedSa nodeU_stdDisks (glLength a) 0) ≠
      nodeU_markedSa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength a) 0 :=
  ⟨⟨inferInstance, inferInstance, inferInstance, sdnl_Phi'_holo hβx0 hβy0 hβx hβy ha0 ha⟩,
    (sdnl_Fa hβx0 hβy0 hβx hβy (glLength a)).bijective,
    sdnl_FaM_smooth hβx0 hβy0 hβx hβy ha0 ha, sdnl_FaM_holo hβx0 hβy0 hβx hβy ha0 ha,
    fun _ => rfl, fun z => ⟨_, sdnl_Fa_core hβx0 hβy0 hβx hβy _ z, rfl⟩,
    sdnl_Fa_marked_ne hβx0 hβy0 hβx hβy hβx1 _⟩

/-! ## 4. The witness `h(z) = z / (1 - z) = z + z² + …` -/

lemma sdnl_neg_one_ne : (-1 : ℂ) ≠ 0 := by norm_num

lemma sdnl_norm_neg_one : ‖(-1 : ℂ)‖ ≤ 1 := by simp

lemma sdnl_quarter_ne : (1 / 4 : ℂ) ≠ 0 := by norm_num

lemma sdnl_norm_quarter : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

/-- **The witness, partial**: at `β_x = β_y = -1` the coordinate change at both nodal points is
`h(z) = z / (1 - z)`, with `h(0) = 0`, `h'(0) = 1`, and `h` is not a scaling on any disc around
`0`; the polar coordinates of `D'` differ from those of `D`; and at `a = 1/4` the conclusions of
`memoir_lemma_3_14_node_mob_partial` hold. -/
theorem memoir_lemma_3_14_node_mob_witness_partial :
    (∀ z : ℂ, sdnl_h (-1) z = z / (1 - z)) ∧ sdnl_h (-1) 0 = 0 ∧ HasDerivAt (sdnl_h (-1)) 1 0 ∧
    (∀ ε : ℝ, 0 < ε → ∀ l : ℂ, ¬ ∀ z : ℂ, ‖z‖ < ε → sdnl_h (-1) z = l * z) ∧
    (sdnl_Disks sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one).σx ≠
      nodeU_stdDisks.σx ∧
    Bijective (sdnl_FaM sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one
      sdnl_quarter_ne sdnl_norm_quarter) ∧
    (∀ x : NodeSaM (1 / 4) sdnl_quarter_ne sdnl_norm_quarter,
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_FaM sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one
          sdnl_norm_neg_one sdnl_quarter_ne sdnl_norm_quarter) x).comp
          ((nodeSaMfd_j : AlmostComplexStructure E2
            (NodeSaM (1 / 4) sdnl_quarter_ne sdnl_norm_quarter)).J x) =
        ((sdnl_j sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one
            sdnl_quarter_ne sdnl_norm_quarter).J
          (sdnl_FaM sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one
            sdnl_quarter_ne sdnl_norm_quarter x)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_FaM sdnl_neg_one_ne sdnl_neg_one_ne
            sdnl_norm_neg_one sdnl_norm_neg_one sdnl_quarter_ne sdnl_norm_quarter) x)) ∧
    sdnl_Fa sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one
        (glLength (1 / 4 : ℂ)) (nodeU_markedSa nodeU_stdDisks (glLength (1 / 4 : ℂ)) 0) ≠
      nodeU_markedSa (sdnl_Disks sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one
        sdnl_norm_neg_one) (glLength (1 / 4 : ℂ)) 0 := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  obtain ⟨-, hb, -, hh, -, -, hm⟩ := memoir_lemma_3_14_node_mob_partial sdnl_neg_one_ne
    sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one h1 sdnl_quarter_ne sdnl_norm_quarter
  refine ⟨fun z => by simp [sdnl_h, sub_eq_add_neg], sdnl_h_zero _, sdnl_hasDerivAt_h _,
    fun ε hε l => sdnl_h_not_linear sdnl_neg_one_ne sdnl_norm_neg_one hε l,
    sdnl_Disks_ne _ _ _ _, hb, hh, hm⟩

end GWMemoir
