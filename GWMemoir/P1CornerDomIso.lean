import GWMemoir.P1CornerDom
import GWMemoir.NodeUnifAut

/-!
# Isomorphisms between the domains of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (third
condition, p. 30) and Proposition 3.12 (p. 69), for the four types of domains of the corner
charts of `M̄₀,₃(ℙ¹, 1)` (`GWMemoir.P1CornerDom`).  An isomorphism of noded Riemann surfaces keeps
the labels of the marked points, so it keeps the cross-ratios of the special points of each
component; by the injectivity of the cross-ratio coordinates (`GWMemoir.P1CornerCoord`) it forces
equal gluing parameters.  Domains of different types are not isomorphic: they have `2`, `1`, `1`
and `0` nodal pairs, and in type `10` the points `σ₁` and `z_k` lie on one component, in type
`01` on different ones.

## Main results

* `p1cdMob a b c`: the Möbius map `d ↦ (a, b, c; d)` of `S²` (`a ↦ e₀`, `b ↦ -e₂`, `c ↦ e₂`),
  a `j`-holomorphic diffeomorphism (`p1cdMobD`);
* **`p1cd_cr_eq_of_holo`**: a `j`-holomorphic diffeomorphism of `S²` keeps the cross-ratio of
  four points, `a, b, c` distinct and `d ≠ b`;
* `p1cdRestrL`, `p1cdRestrR`: an isomorphism of re-marked `twoSpheres` fixing `inl e₀`, resp.
  `inr e₀`, read on the first, resp. second, sphere; `p1cd_node_inl`, `p1cd_node_inr`: it fixes
  the nodal point there;
* **`p1cd10_iso_eq`**, **`p1cd01_iso_eq`**, **`p1cd11_iso_eq`**: an isomorphism between two
  domains of one type forces equal gluing parameters (`0 < |a_i| < 1/2`);
* **`p1cd_not_iso_00_10`**, `p1cd_not_iso_00_01`, `p1cd_not_iso_00_11`, `p1cd_not_iso_10_11`,
  `p1cd_not_iso_01_11`, **`p1cd_not_iso_10_01`**: domains of different types are not isomorphic.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. The Möbius map of a cross-ratio -/

section Mob

variable {a b c : ℂ}

/-- **The Möbius map `d ↦ (a, b, c; d)` of `S²`**, read in `χ`: `(a - b)d - c(a - b)` over
`(a - c)d - b(a - c)`. -/
def p1cdMob (a b c : ℂ) : S2 → S2 :=
  nodeSaMfd_mob (a - b) (-(c * (a - b))) (a - c) (-(b * (a - c)))

lemma p1cdMob_det (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a - b) * -(b * (a - c)) - -(c * (a - b)) * (a - c) ≠ 0 := by
  have e : (a - b) * -(b * (a - c)) - -(c * (a - b)) * (a - c) =
      (a - b) * (a - c) * (c - b) := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hac))
    (sub_ne_zero.2 hbc.symm)

/-- `p1cdMob a b c` as a diffeomorphism of `S²`. -/
def p1cdMobD (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (sub_ne_zero.2 hac) (p1cdMob_det hab hac hbc)

lemma p1cdMobD_apply (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (y : S2) :
    p1cdMobD hab hac hbc y = p1cdMob a b c y := rfl

theorem p1cdMobD_holo (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cdMobD hab hac hbc) y).comp (jStdMap y) =
      (jStdMap (p1cdMobD hab hac hbc y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cdMobD hab hac hbc) y) :=
  (nodeSaMfd_mob_smooth (sub_ne_zero.2 hac) (p1cdMob_det hab hac hbc) y).2

lemma p1cdMob_pole (hac : a ≠ c) : -(-(b * (a - c))) / (a - c) = b := by
  rw [neg_neg, mul_div_cancel_right₀ _ (sub_ne_zero.2 hac)]

/-- **`p1cdMob a b c (χ⁻¹ d) = χ⁻¹ (a, b, c; d)`** for `d ≠ b`. -/
theorem p1cdMob_apply (hac : a ≠ c) {d : ℂ} (hdb : d ≠ b) :
    p1cdMob a b c (nodeU_chart.symm d) = nodeU_chart.symm (p1cco_cr a b c d) := by
  unfold p1cdMob
  rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne d)
    (by rw [nodeSa_chi_chi_symm, p1cdMob_pole hac]; exact hdb), nodeSa_chi_chi_symm]
  congr 1
  unfold nodeSaMfd_F p1cco_cr
  congr 1 <;> ring

lemma p1cdMob_b (hac : a ≠ c) : p1cdMob a b c (nodeU_chart.symm b) = -pt 2 :=
  nodeSaMfd_mob_pole (nodeSa_chi_symm_ne b) (by rw [nodeSa_chi_chi_symm, p1cdMob_pole hac])

lemma p1cdMob_a (hab : a ≠ b) (hac : a ≠ c) : p1cdMob a b c (nodeU_chart.symm a) = pt 0 := by
  rw [p1cdMob_apply hac hab, p1cd_pt0_eq]
  congr 1
  unfold p1cco_cr
  rw [mul_comm]
  exact div_self (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hac))

lemma p1cdMob_c (hac : a ≠ c) (hbc : b ≠ c) :
    p1cdMob a b c (nodeU_chart.symm c) = pt 2 := by
  rw [p1cdMob_apply hac hbc.symm, p1cd_pt2_eq]
  congr 1
  simp [p1cco_cr]

end Mob

/-! ## 2. Holomorphic diffeomorphisms of `S²` keep cross-ratios -/

/-- The standard three points `e₀, -e₂, e₂` (`χ = 1, ∞, 0`). -/
def p1cdStd : Fin 3 → S2 := ![pt 0, -pt 2, pt 2]

lemma p1cdStd_injective : Injective p1cdStd := by
  have h1 := pt_ne_neg 0; have h2 := p1cd_pt02; have h3 := pt_ne_neg 2
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [p1cdStd, eq_comm]

/-- Three points of `S² ∖ {-e₂}` given in `χ`. -/
def p1cdTri (a b c : ℂ) : Fin 3 → S2 :=
  ![nodeU_chart.symm a, nodeU_chart.symm b, nodeU_chart.symm c]

lemma p1cdTri_injective {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Injective (p1cdTri a b c) := by
  have h1 := p1cd_chi_symm_ne hab; have h2 := p1cd_chi_symm_ne hac
  have h3 := p1cd_chi_symm_ne hbc
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [p1cdTri, eq_comm]

/-- The normalization `p1cdMob a b c` as an isomorphism of marked spheres. -/
def p1cdMobIso {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (p1nmSph (p1cdTri a b c) (p1cdTri_injective hab hac hbc)).Iso
      (p1nmSph p1cdStd p1cdStd_injective) where
  φ := p1cdMobD hab hac hbc
  holo := p1cdMobD_holo hab hac hbc
  marked i := by
    fin_cases i
    · exact p1cdMob_a hab hac
    · exact p1cdMob_b hac
    · exact p1cdMob_c hac hbc
  nodes := Set.image_empty _

/-- **A `j`-holomorphic diffeomorphism of `S²` keeps the cross-ratio**: if `ψ` sends the points
`χ⁻¹ a, χ⁻¹ b, χ⁻¹ c, χ⁻¹ d` to `χ⁻¹ a', χ⁻¹ b', χ⁻¹ c', χ⁻¹ d'` (`a, b, c` distinct, `d ≠ b`), then
`(a, b, c; d) = (a', b', c'; d')`: the map `M' ∘ ψ ∘ M⁻¹` of the normalizations fixes
`e₀, -e₂, e₂`, so it is the identity (`p1nmSph_iso_eq_id`). -/
theorem p1cd_cr_eq_of_holo {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    (hholo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x))
    {a b c d a' b' c' d' : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hdb : d ≠ b)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') (hdb' : d' ≠ b')
    (ha : ψ (nodeU_chart.symm a) = nodeU_chart.symm a')
    (hb : ψ (nodeU_chart.symm b) = nodeU_chart.symm b')
    (hc : ψ (nodeU_chart.symm c) = nodeU_chart.symm c')
    (hd : ψ (nodeU_chart.symm d) = nodeU_chart.symm d') :
    p1cco_cr a b c d = p1cco_cr a' b' c' d' := by
  let Ψ : (p1nmSph (p1cdTri a b c) (p1cdTri_injective hab hac hbc)).Iso
      (p1nmSph (p1cdTri a' b' c') (p1cdTri_injective hab' hac' hbc')) :=
    { φ := ψ
      holo := hholo
      marked := fun i => by
        fin_cases i
        · exact ha
        · exact hb
        · exact hc
      nodes := Set.image_empty _ }
  let M := p1cdMobIso hab hac hbc
  let M' := p1cdMobIso hab' hac' hbc'
  have hid : ∀ x : S2,
      p1cdMobD hab' hac' hbc' (ψ ((p1cdMobD hab hac hbc).symm x)) = x := fun x =>
    (p1nmSph_iso_eq_id (M.symm.trans (Ψ.trans M')) (i₀ := 0) (i₁ := 1) (i₂ := 2)
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).1 x
  have h := hid (p1cdMobD hab hac hbc (nodeU_chart.symm d))
  rw [Diffeomorph.symm_apply_apply, hd, p1cdMobD_apply, p1cdMobD_apply,
    p1cdMob_apply hac' hdb', p1cdMob_apply hac hdb] at h
  exact (p1cd_chi_symm_inj h).symm

/-! ## 3. Isomorphisms of re-marked `twoSpheres`, read on one sphere -/

section Restr

variable (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S22 S22 ∞)

lemma p1cd_g_inl (hL : g (Sum.inl (pt 0)) = Sum.inl (pt 0)) (x : S2) :
    g (Sum.inl x) = Sum.inl (nodeU_prL (g (Sum.inl x))) := by
  obtain ⟨y, hy⟩ := nodeU_mapsTo_inl (g := g) g.continuous hL x
  rw [hy]; rfl

lemma p1cd_g_inr (hR : g (Sum.inr (pt 0)) = Sum.inr (pt 0)) (x : S2) :
    g (Sum.inr x) = Sum.inr (nodeU_prR (g (Sum.inr x))) := by
  obtain ⟨y, hy⟩ := nodeU_mapsTo_inr (g := g) g.continuous hR x
  rw [hy]; rfl

lemma p1cd_symm_fix {p : S22} (h : g p = p) : g.symm p = p := by
  conv_lhs => rw [← h]
  exact g.symm_apply_apply p

/-- The diffeomorphism `g` of `S² ⊔ S²`, with `g(inl e₀) = inl e₀`, read on the first sphere. -/
def p1cdRestrL (hL : g (Sum.inl (pt 0)) = Sum.inl (pt 0)) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun x := nodeU_prL (g (Sum.inl x))
  invFun x := nodeU_prL (g.symm (Sum.inl x))
  left_inv x := by
    simp only
    rw [← p1cd_g_inl g hL x]
    exact congrArg nodeU_prL (g.symm_apply_apply (Sum.inl x))
  right_inv x := by
    simp only
    rw [← p1cd_g_inl g.symm (p1cd_symm_fix g hL) x]
    exact congrArg nodeU_prL (g.apply_symm_apply (Sum.inl x))
  contMDiff_toFun := nodeU_contMDiff_prL.comp (g.contMDiff.comp ContMDiff.inl)
  contMDiff_invFun := nodeU_contMDiff_prL.comp (g.symm.contMDiff.comp ContMDiff.inl)

/-- The diffeomorphism `g` of `S² ⊔ S²`, with `g(inr e₀) = inr e₀`, read on the second
sphere. -/
def p1cdRestrR (hR : g (Sum.inr (pt 0)) = Sum.inr (pt 0)) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun x := nodeU_prR (g (Sum.inr x))
  invFun x := nodeU_prR (g.symm (Sum.inr x))
  left_inv x := by
    simp only
    rw [← p1cd_g_inr g hR x]
    exact congrArg nodeU_prR (g.symm_apply_apply (Sum.inr x))
  right_inv x := by
    simp only
    rw [← p1cd_g_inr g.symm (p1cd_symm_fix g hR) x]
    exact congrArg nodeU_prR (g.apply_symm_apply (Sum.inr x))
  contMDiff_toFun := nodeU_contMDiff_prR.comp (g.contMDiff.comp ContMDiff.inr)
  contMDiff_invFun := nodeU_contMDiff_prR.comp (g.symm.contMDiff.comp ContMDiff.inr)

lemma p1cdRestrL_apply (hL : g (Sum.inl (pt 0)) = Sum.inl (pt 0)) (x : S2) :
    p1cdRestrL g hL x = nodeU_prL (g (Sum.inl x)) := rfl

lemma p1cdRestrR_apply (hR : g (Sum.inr (pt 0)) = Sum.inr (pt 0)) (x : S2) :
    p1cdRestrR g hR x = nodeU_prR (g (Sum.inr x)) := rfl

lemma p1cdRestrL_of {hL : g (Sum.inl (pt 0)) = Sum.inl (pt 0)} {x y : S2}
    (h : g (Sum.inl x) = Sum.inl y) : p1cdRestrL g hL x = y := by
  rw [p1cdRestrL_apply, h]; rfl

lemma p1cdRestrR_of {hR : g (Sum.inr (pt 0)) = Sum.inr (pt 0)} {x y : S2}
    (h : g (Sum.inr x) = Sum.inr y) : p1cdRestrR g hR x = y := by
  rw [p1cdRestrR_apply, h]; rfl

variable (hg : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x).comp (twoSpheres.j.J x) =
  (twoSpheres.j.J (g x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x))
include hg

/-- **The restriction to the first sphere is `j`-holomorphic.** -/
theorem p1cdRestrL_holo (hL : g (Sum.inl (pt 0)) = Sum.inl (pt 0)) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cdRestrL g hL) x).comp (jStdMap x) =
      (jStdMap (p1cdRestrL g hL x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cdRestrL g hL) x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (g (Sum.inl x)) :=
    (nodeU_contMDiff_prL _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => g (Sum.inl y)) x :=
    ((g.contMDiff.comp ContMDiff.inl) x).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cdRestrL g hL) x : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inl x) := by
    have e : (p1cdRestrL g hL : S2 → S2) = nodeU_prL ∘ fun y : S2 => g (Sum.inl y) := rfl
    rw [e]
    erw [mfderiv_comp x hd1 hd2]
    have e2 := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) (g : S22 → S22) x
    have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (g (Sum.inl x)) =
        ContinuousLinearMap.id ℝ E2 := by
      rw [p1cd_g_inl g hL x]; exact nodeU_mfderiv_prL _
    erw [e3, ContinuousLinearMap.id_comp]
    exact e2.symm
  have h := hg (Sum.inl x)
  rw [p1cd_g_inl g hL x] at h
  rw [hD]
  exact h

/-- **The restriction to the second sphere is `j`-holomorphic.** -/
theorem p1cdRestrR_holo (hR : g (Sum.inr (pt 0)) = Sum.inr (pt 0)) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cdRestrR g hR) x).comp (jStdMap x) =
      (jStdMap (p1cdRestrR g hR x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cdRestrR g hR) x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (g (Sum.inr x)) :=
    (nodeU_contMDiff_prR _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => g (Sum.inr y)) x :=
    ((g.contMDiff.comp ContMDiff.inr) x).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cdRestrR g hR) x : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inr x) := by
    have e : (p1cdRestrR g hR : S2 → S2) = nodeU_prR ∘ fun y : S2 => g (Sum.inr y) := rfl
    rw [e]
    erw [mfderiv_comp x hd1 hd2]
    have e2 := mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) (g : S22 → S22) x
    have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (g (Sum.inr x)) =
        ContinuousLinearMap.id ℝ E2 := by
      rw [p1cd_g_inr g hR x]; exact nodeU_mfderiv_prR _
    erw [e3, ContinuousLinearMap.id_comp]
    exact e2.symm
  have h := hg (Sum.inr x)
  rw [p1cd_g_inr g hR x] at h
  rw [hD]
  exact h

end Restr

section TwoIso

variable {n : ℕ} {z z' : Fin n → S22} {hz : Injective z} {hz' : Injective z'}
  {hzn : ∀ i, ∀ p ∈ twoSpheres.nodes, z i ∉ p} {hzn' : ∀ i, ∀ p ∈ twoSpheres.nodes, z' i ∉ p}
  (f : (twoSpheres.setMarked z hz hzn).Iso (twoSpheres.setMarked z' hz' hzn'))

lemma p1cd_node_pair :
    s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) :=
  by
  have hmem : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) ∈ twoSpheres.nodes := by
    change _ ∈ (twoSpheres.setMarked z' hz' hzn').nodes
    rw [← f.nodes]
    exact ⟨_, rfl, rfl⟩
  exact hmem

/-- **An isomorphism fixing `inl e₀` fixes the nodal point `inl e₂`.** -/
theorem p1cd_node_inl (hL : f.φ (Sum.inl (pt 0)) = Sum.inl (pt 0)) :
    f.φ (Sum.inl (pt 2)) = Sum.inl (pt 2) := by
  rcases Sym2.eq_iff.1 (p1cd_node_pair f) with h | h
  · exact h.1
  · exfalso
    have hl := p1cd_g_inl f.φ hL (pt 2)
    exact Sum.inr_ne_inl (h.1.symm.trans hl)

/-- **An isomorphism fixing `inr e₀` fixes the nodal point `inr e₂`.** -/
theorem p1cd_node_inr (hR : f.φ (Sum.inr (pt 0)) = Sum.inr (pt 0)) :
    f.φ (Sum.inr (pt 2)) = Sum.inr (pt 2) := by
  rcases Sym2.eq_iff.1 (p1cd_node_pair f) with h | h
  · exact h.2
  · exfalso
    have hr := p1cd_g_inr f.φ hR (pt 2)
    exact Sum.inl_ne_inr (h.2.symm.trans hr)

end TwoIso

/-! ## 4. Injectivity within each type -/

/-- **Type `10`, over the constants**: an isomorphism `p1CDom10c c → p1CDom10c c'` gives
`X₁₀(c) = X₁₀(c')`, so `c = c'`. -/
theorem p1cd10c_iso_eq {c c' : ℂ} {hc : P1cdPar c} {hc' : P1cdPar c'}
    (f : (p1CDom10c c hc).Iso (p1CDom10c c' hc')) : c = c' := by
  have hL : f.φ (Sum.inl (pt 0)) = Sum.inl (pt 0) := f.marked 2
  have hg := f.holo
  have hP : p1cdRestrL f.φ hL (nodeU_chart.symm (1 / c)) = nodeU_chart.symm (1 / c') :=
    p1cdRestrL_of f.φ (f.marked 0)
  have hQ : p1cdRestrL f.φ hL (nodeU_chart.symm (Complex.I / c)) =
      nodeU_chart.symm (Complex.I / c') :=
    p1cdRestrL_of f.φ (f.marked 1)
  have h0 : p1cdRestrL f.φ hL (nodeU_chart.symm 1) = nodeU_chart.symm 1 := by
    rw [← p1cd_pt0_eq]; exact p1cdRestrL_of f.φ hL
  have h2 : p1cdRestrL f.φ hL (nodeU_chart.symm 0) = nodeU_chart.symm 0 := by
    rw [← p1cd_pt2_eq]; exact p1cdRestrL_of f.φ (p1cd_node_inl f hL)
  have hX := p1cd_cr_eq_of_holo (p1cdRestrL_holo f.φ hg hL) hc.inv_ne_I_div hc.inv_ne1
    hc.I_div_neI hc.I_div_ne0.symm hc'.inv_ne_I_div hc'.inv_ne1 hc'.I_div_neI
    hc'.I_div_ne0.symm hP hQ h0 h2
  exact p1cco_inj10 hc.ne0 hc'.ne0 hc.lt1 hc'.lt1 hX

/-- **Type `10`**: an isomorphism `p1CDom10 a₁ → p1CDom10 a₁'` forces `a₁ = a₁'`. -/
theorem p1cd10_iso_eq {a₁ a₁' : ℂ} {h0 : a₁ ≠ 0} {h : ‖a₁‖ < 1 / 2} {h0' : a₁' ≠ 0}
    {h' : ‖a₁'‖ < 1 / 2} (f : (p1CDom10 a₁ h0 h).Iso (p1CDom10 a₁' h0' h')) : a₁ = a₁' :=
  nodeSa_c_injective h0 h0' (p1cd10c_iso_eq f)

/-- **Type `01`, over the constants**: an isomorphism `p1CDom01c c → p1CDom01c c'` gives
`X₀₁(c) = X₀₁(c')`, so `c = c'`. -/
theorem p1cd01c_iso_eq {c c' : ℂ} {hc : P1cdPar c} {hc' : P1cdPar c'}
    (f : (p1CDom01c c hc).Iso (p1CDom01c c' hc')) : c = c' := by
  have hR : f.φ (Sum.inr (pt 0)) = Sum.inr (pt 0) := f.marked 2
  have hg := f.holo
  have h0 : p1cdRestrR f.φ hR (nodeU_chart.symm 1) = nodeU_chart.symm 1 := by
    rw [← p1cd_pt0_eq]; exact p1cdRestrR_of f.φ hR
  have h2 : p1cdRestrR f.φ hR (nodeU_chart.symm 0) = nodeU_chart.symm 0 := by
    rw [← p1cd_pt2_eq]; exact p1cdRestrR_of f.φ (p1cd_node_inr f hR)
  have hP : p1cdRestrR f.φ hR (nodeU_chart.symm (1 / c)) = nodeU_chart.symm (1 / c') :=
    p1cdRestrR_of f.φ (f.marked 3)
  have hQ : p1cdRestrR f.φ hR (nodeU_chart.symm (Complex.I / c)) =
      nodeU_chart.symm (Complex.I / c') :=
    p1cdRestrR_of f.φ (f.marked 4)
  have hX := p1cd_cr_eq_of_holo (p1cdRestrR_holo f.φ hg hR) one_ne_zero hc.inv_ne1.symm
    hc.inv_ne0.symm hc.I_div_ne0 one_ne_zero hc'.inv_ne1.symm hc'.inv_ne0.symm hc'.I_div_ne0
    h0 h2 hP hQ
  have e := p1cd01_cr hc.ne0
  have e' := p1cd01_cr hc'.ne0
  rw [p1cdP, p1cdQ, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm, p1cd_chi_pt0, p1cd_chi_pt2]
    at e e'
  rw [e, e'] at hX
  exact p1cco_inj01 hc.lt1 hc'.lt1 hX

/-- **Type `01`**: an isomorphism `p1CDom01 a₂ → p1CDom01 a₂'` forces `a₂ = a₂'`. -/
theorem p1cd01_iso_eq {a₂ a₂' : ℂ} {h0 : a₂ ≠ 0} {h : ‖a₂‖ < 1 / 2} {h0' : a₂' ≠ 0}
    {h' : ‖a₂'‖ < 1 / 2} (f : (p1CDom01 a₂ h0 h).Iso (p1CDom01 a₂' h0' h')) : a₂ = a₂' :=
  nodeSa_c_injective h0 h0' (p1cd01c_iso_eq f)

/-- **Type `11`, over the constants**: an isomorphism `p1CDom11c c₁ c₂ → p1CDom11c c₁' c₂'` keeps
the cross-ratios `X₁`, `X₂`. -/
theorem p1cd11c_iso_cr {c₁ c₂ c₁' c₂' : ℂ} {h₁ : P1cdPar c₁} {h₂ : P1cdPar c₂}
    {h₁' : P1cdPar c₁'} {h₂' : P1cdPar c₂'}
    (f : (p1CDom11c c₁ c₂ h₁ h₂).Iso (p1CDom11c c₁' c₂' h₁' h₂')) :
    p1cco_X1 c₁ c₂ = p1cco_X1 c₁' c₂' ∧ p1cco_X2 c₁ c₂ = p1cco_X2 c₁' c₂' := by
  have hv := p1cdV_injective h₁ h₂
  have hv' := p1cdV_injective h₁' h₂'
  have ne : ∀ {i j : Fin 5}, i ≠ j → p1cdV c₁ c₂ i ≠ p1cdV c₁ c₂ j := fun h e => h (hv e)
  have ne' : ∀ {i j : Fin 5}, i ≠ j → p1cdV c₁' c₂' i ≠ p1cdV c₁' c₂' j :=
    fun h e => h (hv' e)
  have hm : ∀ i, f.φ (nodeU_chart.symm (p1cdV c₁ c₂ i)) = nodeU_chart.symm (p1cdV c₁' c₂' i) :=
    f.marked
  have hX := fun (l : Fin 5) (hl : l ≠ 1) => p1cd_cr_eq_of_holo (ψ := f.φ) f.holo
    (ne (i := 0) (j := 1) (by decide)) (ne (i := 0) (j := 2) (by decide))
    (ne (i := 1) (j := 2) (by decide)) (ne hl) (ne' (i := 0) (j := 1) (by decide))
    (ne' (i := 0) (j := 2) (by decide)) (ne' (i := 1) (j := 2) (by decide)) (ne' hl)
    (hm 0) (hm 1) (hm 2) (hm l)
  exact ⟨hX 3 (by decide), hX 4 (by decide)⟩

/-- **Type `11`**: an isomorphism `p1CDom11 a₁ a₂ → p1CDom11 a₁' a₂'` forces `a₁ = a₁'` and
`a₂ = a₂'` (`p1cco_inj11_a`). -/
theorem p1cd11_iso_eq {a₁ a₂ a₁' a₂' : ℂ} {h01 : a₁ ≠ 0} {h1 : ‖a₁‖ < 1 / 2} {h02 : a₂ ≠ 0}
    {h2 : ‖a₂‖ < 1 / 2} {k01 : a₁' ≠ 0} {k1 : ‖a₁'‖ < 1 / 2} {k02 : a₂' ≠ 0}
    {k2 : ‖a₂'‖ < 1 / 2}
    (f : (p1CDom11 a₁ a₂ h01 h1 h02 h2).Iso (p1CDom11 a₁' a₂' k01 k1 k02 k2)) :
    a₁ = a₁' ∧ a₂ = a₂' := by
  obtain ⟨hX1, hX2⟩ := p1cd11c_iso_cr f
  exact p1cco_inj11_a h01 h1 h02 h2 k01 k1 k02 k2 hX1 hX2

/-! ## 5. Different types are not isomorphic -/

/-- An isomorphism keeps the number of nodal pairs. -/
theorem p1cd_nodes_ncard {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) :
    X.nodes.ncard = Y.nodes.ncard := by
  rw [← f.nodes]
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective f.φ.injective)).symm

theorem p1cd00_nodes_ncard : p1CDom00.nodes.ncard = 2 := by
  rw [chain3_nodes]
  refine Set.ncard_pair fun h => ?_
  rcases Sym2.eq_iff.1 h with h' | h'
  · exact absurd (NTSph.comp_inj.1 h'.1).1 (by decide)
  · exact absurd (NTSph.comp_inj.1 h'.1).1 (by decide)

theorem p1cd10c_nodes_ncard {c : ℂ} (hc : P1cdPar c) : (p1CDom10c c hc).nodes.ncard = 1 :=
  Set.ncard_singleton _

theorem p1cd01c_nodes_ncard {c : ℂ} (hc : P1cdPar c) : (p1CDom01c c hc).nodes.ncard = 1 :=
  Set.ncard_singleton _

theorem p1cd11c_nodes_ncard {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂) :
    (p1CDom11c c₁ c₂ h₁ h₂).nodes.ncard = 0 :=
  Set.ncard_empty _

/-- Types `00` and `10` are not isomorphic (`2` and `1` nodal pairs). -/
theorem p1cd_not_iso_00_10 {c : ℂ} {hc : P1cdPar c} (f : p1CDom00.Iso (p1CDom10c c hc)) :
    False := by
  have := p1cd_nodes_ncard f
  rw [p1cd00_nodes_ncard, p1cd10c_nodes_ncard] at this
  exact absurd this (by decide)

/-- Types `00` and `01` are not isomorphic (`2` and `1` nodal pairs). -/
theorem p1cd_not_iso_00_01 {c : ℂ} {hc : P1cdPar c} (f : p1CDom00.Iso (p1CDom01c c hc)) :
    False := by
  have := p1cd_nodes_ncard f
  rw [p1cd00_nodes_ncard, p1cd01c_nodes_ncard] at this
  exact absurd this (by decide)

/-- Types `00` and `11` are not isomorphic (`2` and `0` nodal pairs). -/
theorem p1cd_not_iso_00_11 {c₁ c₂ : ℂ} {h₁ : P1cdPar c₁} {h₂ : P1cdPar c₂}
    (f : p1CDom00.Iso (p1CDom11c c₁ c₂ h₁ h₂)) : False := by
  have := p1cd_nodes_ncard f
  rw [p1cd00_nodes_ncard, p1cd11c_nodes_ncard] at this
  exact absurd this (by decide)

/-- Types `10` and `11` are not isomorphic (`1` and `0` nodal pairs). -/
theorem p1cd_not_iso_10_11 {c c₁ c₂ : ℂ} {hc : P1cdPar c} {h₁ : P1cdPar c₁} {h₂ : P1cdPar c₂}
    (f : (p1CDom10c c hc).Iso (p1CDom11c c₁ c₂ h₁ h₂)) : False := by
  have := p1cd_nodes_ncard f
  rw [p1cd10c_nodes_ncard, p1cd11c_nodes_ncard] at this
  exact absurd this (by decide)

/-- Types `01` and `11` are not isomorphic (`1` and `0` nodal pairs). -/
theorem p1cd_not_iso_01_11 {c c₁ c₂ : ℂ} {hc : P1cdPar c} {h₁ : P1cdPar c₁} {h₂ : P1cdPar c₂}
    (f : (p1CDom01c c hc).Iso (p1CDom11c c₁ c₂ h₁ h₂)) : False := by
  have := p1cd_nodes_ncard f
  rw [p1cd01c_nodes_ncard, p1cd11c_nodes_ncard] at this
  exact absurd this (by decide)

/-- A continuous map of `S² ⊔ S²` does not send two points of the first sphere into
different spheres. -/
lemma p1cd_not_split {g : S22 → S22} (hg : Continuous g) {p p' q q' : S2}
    (h1 : g (Sum.inl p) = Sum.inl q) (h2 : g (Sum.inl p') = Sum.inr q') : False := by
  have hc : IsPreconnected (g '' range (Sum.inl : S2 → S22)) :=
    (isConnected_range continuous_inl).isPreconnected.image _ hg.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inl q) ⟨_, ⟨p, rfl⟩, h1⟩
  rw [connectedComponent_inl] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨p', rfl⟩, rfl⟩
  rw [h2] at hy
  exact Sum.inl_ne_inr hy

/-- **Types `10` and `01` are not isomorphic**: in type `10` the points `σ₁` and `z_k` lie on
one sphere, in type `01` on different spheres. -/
theorem p1cd_not_iso_10_01 {c c' : ℂ} {hc : P1cdPar c} {hc' : P1cdPar c'}
    (f : (p1CDom10c c hc).Iso (p1CDom01c c' hc')) : False :=
  p1cd_not_split (g := f.φ) f.φ.continuous (f.marked 0) (f.marked 2)

end GWMemoir
