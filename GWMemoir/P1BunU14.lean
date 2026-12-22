import GWMemoir.P1BunU13
import GWMemoir.P1BunWa7
import GWMemoir.P1BunX23
import GWMemoir.P1CCa23

/-!
# The forms of the corner charts as glued forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.  At a point `((a₁, a₂), ξ)` of a corner chart, with `η` the section of `ξ` and
`Φ = Γ F` the form of a form `F` along the nodal map, the forms represented by the vector of `F` are
`dM_κ ∘ Φ`, and for `a ≠ 0` the forms `dM_κ` of the glued forms of `Φ` (`GWMemoir.P1BunU7`).

* `p1buc14_B_anti`, `p1buc14_antiB10`: the inverse of the gluing keeps anti-linear forms;
* `p1bucRO`, `p1bucRI`: the two directions, for a realisation;
* **`p1buc14_00`**, **`p1buc14_10`**, **`p1buc14_01`**, **`p1buc14_11`**: the realisations of the
  corner charts have them, for each of the four types.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Anti-linearity of the inverse of the gluing -/

section Anti

variable {a : ℂ} (ha : a ∈ t4kΛ) {W : twoSpheres.S → S2} {M Mi : S2 → E2 →L[ℝ] E2}
  (hF : P1byFr W M Mi) (c : S2 → S2)
  (hJ : ∀ (z : S2) (v : E2), Mi z (jStd.J (W (Sum.inl z)) v) = jStd.J (c z) (Mi z v))

include hJ in
/-- **`B g` is anti-linear** along `(c, e₂)` for `g` anti-linear along the glued map. -/
theorem p1buc14_B_anti {g : Form E2 sphere3}
    (hg : ∀ z : S2, g z ∈ sphere3.antiLinearForms jStd (p1NGl stdCutoff a W z) z) :
    (∀ z : S2, z ≠ pt 2 →
      p1byL ((p1byTr ha hF).B g) z ∈ sphere3.antiLinearForms jStd (c z) z) ∧
    ∀ w : S2, w ≠ pt 2 →
      p1byR ((p1byTr ha hF).B g) w ∈ sphere3.antiLinearForms p1bvJ0 (0 : E2) w := by
  set T := p1byTr ha hF with hT
  have hg' : ∀ (z : S2) (v : E2), jStd.J (p1NGl stdCutoff a W z) (g z v) = -(g z (jStdMap z v)) :=
    fun z => (NodalSurface.mem_antiLinearForms _ _).1 (hg z)
  have hR : IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) (T.R₂ g) := by
    refine p1bx_anti0 fun z v => ?_
    have hv : ∀ v : E2, T.R₂ g z v = (1 - (1 - p1bu1Chi z ^ 2) ^ 2) • tangentCoordChange 𝓘(ℝ, E2)
        (p1NGl stdCutoff a W z) (pt 2 : S2) (p1NGl stdCutoff a W z) (g z v) := fun v => rfl
    rw [hv, hv]
    by_cases h : p1bu1Chi z = 0
    · rw [h]; norm_num
    · have h1 := p1nc_tcc_j (p1by_G_src hF (a := a) (z := z) (by linarith [p1bu1Chi_ht h])) (g z v)
      have h2 : jStdMap (p1NGl stdCutoff a W z) (g z v) = -(g z (jStdMap z v)) := hg' z v
      rw [h2, map_neg] at h1
      rw [map_smul, ← h1, smul_neg]
  have h0 := p1bx_cut_anti (a := a) hR
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · have e : p1byL (T.B g) z = T.U (p1bu1Cut a (T.R₂ g)) (Sum.inl z) +
        p1bu1Ext true (zwM (fun z => 1 - T.χ z ^ 2) (T.R₁ g)) (Sum.inl z) := rfl
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 : p1bu1Cut a (T.R₂ g) (Sum.inl z) ∈ sphere3.antiLinearForms p1bvJ0 (0 : E2) z :=
        h0 (Sum.inl z : S2 ⊕ S2) (zx_off_nodes (b := true) hz)
      have h2 : ∀ v : E2, p1ncJ0 (p1bu1Cut a (T.R₂ g) (Sum.inl z) v) =
          -(p1bu1Cut a (T.R₂ g) (Sum.inl z) (jStdMap z v)) :=
        (NodalSurface.mem_antiLinearForms _ _).1 h1
      refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
      have hv : ∀ v : E2, T.U (p1bu1Cut a (T.R₂ g)) (Sum.inl z) v = p1bu1Chi3 z •
          Mi z (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (W (Sum.inl z)) (W (Sum.inl z))
            (p1bu1Cut a (T.R₂ g) (Sum.inl z) v)) := fun v => rfl
      rw [hv]
      refine Eq.trans ?_ (congrArg Neg.neg (hv _)).symm
      by_cases h : p1bu1Chi3 z = 0
      · rw [h, zero_smul, zero_smul, map_zero, neg_zero]
      · have hz2 : 1 / 2 ≤ p1nsHt z := by
          by_contra hc
          exact h (p1nsCut_eq_zero (by norm_num) (by linarith))
        have hq := hF.src z hz2
        set w := p1bu1Cut a (T.R₂ g) (Sum.inl z) v
        have e1 := p1nc_tcc_j hq (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (W (Sum.inl z))
          (W (Sum.inl z)) w)
        rw [s2_tcc_inv' _ _ hq] at e1
        have e2 := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (W (Sum.inl z))
          (W (Sum.inl z))) e1
        rw [s2_tcc_inv _ _ hq, h2] at e2
        have e3 := hJ z (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (W (Sum.inl z))
          (W (Sum.inl z)) w)
        have e4 : jStd.J (W (Sum.inl z)) (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
          (W (Sum.inl z)) (W (Sum.inl z)) w) = _ := e2
        rw [map_smul, ← e3, e4, map_neg, map_neg, smul_neg]
        rfl
    · have hv : ∀ v : E2, p1bu1Ext true (zwM (fun z => 1 - T.χ z ^ 2) (T.R₁ g)) (Sum.inl z) v =
          (1 - p1bu1Chi z ^ 2) • (1 - p1bu1Chi z ^ 2) • Mi z (g z v) := fun v => rfl
      refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
      rw [hv]
      refine Eq.trans ?_ (congrArg Neg.neg (hv _)).symm
      by_cases h : p1bu1Chi z = 1
      · rw [h]; norm_num
      · have hG : p1NGl stdCutoff a W z = W (Sum.inl z) := by
          rw [← p1buc6_Pm1 ha.1]
          exact p1buc6_mfar (Or.inr (T.b_eq h))
        have h1 := hg' z v
        rw [hG] at h1
        rw [map_smul, map_smul, ← hJ, h1, map_neg, smul_neg, smul_neg]
        rfl
  · have e : p1byR (T.B g) w = p1bu1Cut a (T.R₂ g) (Sum.inr w) +
        p1bu1Ext true (zwM (fun z => 1 - T.χ z ^ 2) (T.R₁ g)) (Sum.inr w) := rfl
    rw [e]
    exact Submodule.add_mem _ (h0 (Sum.inr w : S2 ⊕ S2) (zx_off_nodes (b := false) hw))
      (Submodule.zero_mem _)

end Anti

section Anti10

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))

include hη

/-- `Γ⁻¹ j = j Γ⁻¹`. -/
lemma p1buc14_Li_J (y : chain3.X.S) (v : E2) :
    p1byLi η y (jStd.J (p1byU η y) v) = jStd.J (ntCentre3.fold y) (p1byLi η y v) := by
  have h1 : ∀ w, p1byLg η y (p1byLi η y w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (p1byLg_Li hη y)
  have h2 : ∀ w, p1byLi η y (p1byLg η y w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (p1byLi_Lg hη y)
  have h3 := congrArg (fun T : E2 →L[ℝ] E2 => T (p1byLi η y v)) (p1byLg_J η y)
  change p1byLg η y (jStd.J (ntCentre3.fold y) (p1byLi η y v)) =
    jStd.J (p1byU η y) (p1byLg η y (p1byLi η y v)) at h3
  rw [h1] at h3
  rw [← h3, h2]

lemma p1buc14_Li_anti {v : Fin (chain3.k + 1)} (hv : v ≠ 0) {L : E2 →L[ℝ] E2} {w : S2}
    (h : L ∈ sphere3.antiLinearForms jStd (p1byU η (NTSph.comp chain3.k v w)) w) :
    (p1byLi η (NTSph.comp chain3.k v w)).comp L ∈ sphere3.antiLinearForms p1bvJ0 (0 : E2) w := by
  refine p1bvc_anti_pt.1 ((NodalSurface.mem_antiLinearForms _ _).2 fun u => ?_)
  have h2 := (NodalSurface.mem_antiLinearForms _ _).1 h u
  have h3 := p1buc14_Li_J hη (NTSph.comp chain3.k v w) (L u)
  rw [p1ci_fold_ghost hv] at h3
  refine h3.symm.trans ((congrArg (p1byLi η (NTSph.comp chain3.k v w)) h2).trans ?_)
  exact map_neg _ _

/-- **The inverse of the gluing of type `10` keeps anti-linear forms.** -/
theorem p1buc14_antiB10 {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ) {h : Form E2 twoSpheres}
    (hh : ∀ y : twoSpheres.S, h y ∈ twoSpheres.antiLinearForms jStd
      (p1cgGl10 (p1byU η) stdCutoff a₁ y) y) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1byB10 hη ha₁ h) := by
  obtain ⟨k1, k2⟩ := p1buc14_B_anti ha₁ (p1byFr0 hη) (fun z => z) (fun z v => by
      have h := p1buc14_Li_J hη (NTSph.comp chain3.k 0 z) v
      rw [p1ci_fold_main] at h
      exact h) (g := zwPull (p1byS2 a₁).symm (p1byL h)) fun z => by
    have hol := zr_holo_symm (X := sphere3) (N := p1byS2 a₁) (sdlJ_scale_holo _)
    have h0 : p1byL h ((p1byS2 a₁).symm z) ∈ sphere3.antiLinearForms jStd
        (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl ((p1byS2 a₁).symm z))) ((p1byS2 a₁).symm z) :=
      hh (Sum.inl ((p1byS2 a₁).symm z))
    have h2 := zy_anti_pull jStd _ (p1byS2 a₁).symm hol h0
    have e : p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl ((p1byS2 a₁).symm z)) =
        p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) z :=
      congrArg (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η))) ((p1byS2 a₁).apply_symm_apply z)
    rw [e] at h2
    exact h2
  exact p1bvc_anti3.2 ⟨k1, fun w hw _ => k2 w hw, fun w _ =>
    p1buc14_Li_anti hη (v := 2) (by decide) (hh (Sum.inr w))⟩

/-- **The inverse of the gluing of type `01` keeps anti-linear forms.** -/
theorem p1buc14_antiB01 {a₂ : ℂ} (ha₂ : a₂ ∈ t4kΛ) {h : Form E2 twoSpheres}
    (hh : ∀ y : twoSpheres.S, h y ∈ twoSpheres.antiLinearForms jStd
      (p1cgGl01 (p1byU η) stdCutoff a₂ y) y) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1byB01 hη ha₂ h) := by
  obtain ⟨k1, k2⟩ := p1buc14_B_anti ha₂ (p1byFr1 hη) (fun _ => pt 2) (fun z v => by
      have h := p1buc14_Li_J hη (NTSph.comp chain3.k 1 (rotS ntFlip z)) v
      rw [p1ci_fold_ghost (by decide)] at h
      exact h) (g := p1byRot (p1byR h)) fun z => by
    have h0 : p1byR h (gwIso_R z) ∈ sphere3.antiLinearForms jStd
        (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) (gwIso_R (gwIso_R z))) (gwIso_R z) :=
      hh (Sum.inr (gwIso_R z))
    rw [gwIso_R_R] at h0
    exact zy_anti_pull jStd _ gwIso_R gwIso_R_holo h0
  refine p1bvc_anti3.2 ⟨fun z _ => ?_, fun w _ hw => p1bvc_rot_anti ?_, k2⟩
  · refine (NodalSurface.mem_antiLinearForms _ _).2 fun u => ?_
    have h2 := (NodalSurface.mem_antiLinearForms _ _).1 (hh (Sum.inl z)) u
    have h3 := p1buc14_Li_J hη (NTSph.comp chain3.k 0 z) (h (Sum.inl z) u)
    rw [p1ci_fold_main] at h3
    refine h3.symm.trans ((congrArg (p1byLi η (NTSph.comp chain3.k 0 z)) h2).trans ?_)
    exact map_neg _ _
  · exact p1bvc_anti_pt.1 (k1 _ (p1bvc_R_ne' hw))

/-- **The inverse of the gluing of type `11` keeps anti-linear forms.** -/
theorem p1buc14_antiB11 {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) {h : Form E2 sphere3}
    (hh : ∀ y : S2, h y ∈ sphere3.antiLinearForms jStd
      (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ y) y) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1byB11 hη ha₁ ha₂ h) := by
  rw [p1bvc_B11 hη ha₁ ha₂ (p1bu1_hU _)]
  refine p1bvcUp_anti ha₂ (p1bx_B_anti ha₁ _ _ fun z => ?_)
  have hol := zr_holo_symm (X := sphere3) (N := p1byS2 a₁) (sdlJ_scale_holo _)
  have h2 := zy_anti_pull jStd _ (p1byS2 a₁).symm hol (hh ((p1byS2 a₁).symm z))
  have e := p1bvc_gl η ha₁ ha₂ ((p1byS2 a₁).symm z)
  rw [(p1byS2 a₁).apply_symm_apply] at e
  exact (congrArg (fun q : S2 => zwPull (p1byS2 a₁).symm h z ∈
    sphere3.antiLinearForms jStd q z) e).mpr h2

end Anti10

/-! ## 2. The realisations -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "repC" => IsFormRep (A := D.CC.ntAtlas) (δ := D.CC.δ) (h0 := D.CC.h0)
  (hmono := D.CC.hmono)

variable {s : Fin 3} {j : Fin nC} (x : (p1gbΨ D In h322 (.C s j)).O)

/-- The form `dM_κ ∘ h` along `M_κ ∘ G`. -/
def p1bucM (κ : p1Conf3) {m : ℕ} {X : NodalSurface m} (G : X.S → S2) (h : Form E2 X) : Form E2 X :=
  fun y => ((p1MobAut κ).d (G y)).comp (h y)

variable {CF In h322 x}

/-- **A represented form is `dM_κ ∘ h(Γ F)`** with `F` anti-linear, represented by the vector. -/
def p1bucRO {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    (P : P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
      (p1bz13JC CF In h322 s j x) X ((p1MobAut (D.κC s j)).φ ∘ G))
    (h : Form E2 chain3.X → Form E2 X) : Prop :=
  ∀ v ζ, P.Rep v ζ → (∀ y, ζ y ∈ X.antiLinearForms jStd (p1Mob (D.κC s j) (G y)) y) ∧
    ∃ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F ∧
      repC F (v.1.down : (ntFib D.CC) 0).1 ∧
      ζ = p1bucM (D.κC s j) G (h (p1bucL (ntKEta D.CC x.down.1.2) F))

/-- **The converse**, for the vector `ρ_a V`. -/
def p1bucRI {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    (P : P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
      (p1bz13JC CF In h322 s j x) X ((p1MobAut (D.κC s j)).φ ∘ G))
    (h : Form E2 chain3.X → Form E2 X) : Prop :=
  ∀ v (V' : (ntFib D.CC) 0) (F : Form E2 chain3.X),
    (v.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x.down.1).1 0 V' →
    repC F V'.1 →
    (∀ y, p1bucM (D.κC s j) G (h (p1bucL (ntKEta D.CC x.down.1.2) F)) y ∈
      X.antiLinearForms jStd (p1Mob (D.κC s j) (G y)) y) →
    P.Rep v (p1bucM (D.κC s j) G (h (p1bucL (ntKEta D.CC x.down.1.2) F)))

lemma p1buc14_M_Di {m : ℕ} {X : NodalSurface m} (κ : p1Conf3) (G : X.S → S2) (ζ : Form E2 X) :
    p1bucM κ G (p1byDi (p1MobAut κ) G ζ) = ζ := by
  refine funext fun y => ContinuousLinearMap.ext fun v => ?_
  have h := (p1MobAut κ).d_dψ ((p1MobAut κ).φ (G y)) (ζ y v)
  rw [(p1MobAut κ).left] at h
  exact h

/-- **The two directions for a gluing.** -/
theorem p1buc14_glu {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    (Q : P1byGl D.CC (p1bcCL D.CC 0 x.down.1).1 X G
      (ntFillG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) (p1bcCL D.CC 0 x.down.1)))
    {h : Form E2 chain3.X → Form E2 X}
    (hH : ∀ F, Q.H F = h (p1bucL (ntKEta D.CC x.down.1.2) F))
    (hB : ∀ g : Form E2 X, (∀ y, g y ∈ X.antiLinearForms jStd (G y) y) →
      IsAntiOff jStd chain3.X ntCentre3.fold (Q.B g)) :
    p1bucRO (p1byAt CF In h322 s j x Q) h ∧ p1bucRI (p1byAt CF In h322 s j x Q) h := by
  constructor
  · rintro v ζ ⟨h1, h2⟩
    refine ⟨fun y => h1 y, Q.B (p1byDi (p1MobAut (D.κC s j)) G ζ), hB _ fun y => ?_, h2, ?_⟩
    · have h3 := congrFun (p1by_Di_anti (p1MobAut (D.κC s j)) h1) y
      change (jStd.J (G y)).comp (p1byDi (p1MobAut (D.κC s j)) G ζ y) =
        -((p1byDi (p1MobAut (D.κC s j)) G ζ y).comp (X.j.J y))
      rw [← neg_eq_iff_eq_neg]
      exact h3
    · rw [← hH, Q.HB, p1buc14_M_Di]
  · intro v V' F hv hF hz
    refine ⟨fun y => hz y, ?_⟩
    change repC (Q.B (p1byDi (p1MobAut (D.κC s j)) G _)) (v.1.down : (ntFib D.CC) 0).1
    have e : p1byDi (p1MobAut (D.κC s j)) G (p1bucM (D.κC s j) G
        (h (p1bucL (ntKEta D.CC x.down.1.2) F))) = h (p1bucL (ntKEta D.CC x.down.1.2) F) :=
      p1by_Di_d _ _ _
    rw [e, ← hH, Q.BH, hv]
    exact p1by_rho_rep D.CC D.hC1 (p1bw11_data CF In h322 s j x).2.1 (p1by_half In h322 s j x) hF

/-! ## 3. The four types -/

/-- The object of `C_{s,j}` over `(0, 0)`, with the stabilization points. -/
abbrev p1bucOb00 : StableMap omS2 5 3 (D.CC.δ 0) :=
  p1CObj00 (D.CC.δ 0) (p1CMapE00 D.CC (D.κC s j) x.down.1.2)
    ((D.hRC s j).obj _ (p1co_lt (p1cuPt x.down))).1 ((D.hRC s j).obj _ (p1co_lt (p1cuPt x.down))).2

/-- The object of `C_{s,j}` over `(a₁, 0)`, with the stabilization points. -/
abbrev p1bucOb10 (h1 : x.down.1.1.1 ≠ 0) : StableMap omS2 5 3 (D.CC.δ 0) :=
  p1CObj10 ((D.hRC s j).adm _ (p1co_lt (p1cuPt x.down))) isCutoff_stdCutoff (D.κC s j) h1
    (p1co_half₁ (p1cuPt x.down))

variable (CF In h322 x)

/-- The realisation over `(a₁, 0)` on the object `p1bucOb10`. -/
def p1bucCP10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1bucOb10 (x := x) h1).dom ((p1MobAut (D.κC s j)).φ ∘
        p1cgGl10 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1) :=
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  let P := p1byAt CF In h322 s j x (p1byA10 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2)
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

theorem p1buc14_10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    p1bucRO (p1bucCP10 CF In h322 hrC x h1 h2) (fun Φ => p1bucGf x.down.1.1.1
      (p1byU (ntKEta D.CC x.down.1.2)) Φ) ∧
    p1bucRI (p1bucCP10 CF In h322 hrC x h1 h2) (fun Φ => p1bucGf x.down.1.1.1
      (p1byU (ntKEta D.CC x.down.1.2)) Φ) := by
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  exact p1buc14_glu (CF := CF) (p1byA10 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2) 
    (h := fun Φ => p1bucGf x.down.1.1.1 (p1byU (ntKEta D.CC x.down.1.2)) Φ)
    (fun F => p1buc8_H10 _ _ F) fun g hg => p1buc14_antiB10 _ _ hg

theorem p1buc14_01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    p1bucRO (p1bwtCP01 CF In h322 hrC h1 h2) (fun Φ => p1byTwo (p1byCmp 0 Φ)
      (p1byRot (p1bucPf x.down.1.1.2 (p1cgW2 (p1byU (ntKEta D.CC x.down.1.2))) (p1byPull1 Φ)))) ∧
    p1bucRI (p1bwtCP01 CF In h322 hrC h1 h2) (fun Φ => p1byTwo (p1byCmp 0 Φ)
      (p1byRot (p1bucPf x.down.1.1.2 (p1cgW2 (p1byU (ntKEta D.CC x.down.1.2))) (p1byPull1 Φ)))) := by
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  exact p1buc14_glu (CF := CF) (p1byA01 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2) 
    (h := fun Φ => p1byTwo (p1byCmp 0 Φ)
      (p1byRot (p1bucPf x.down.1.1.2 (p1cgW2 (p1byU (ntKEta D.CC x.down.1.2))) (p1byPull1 Φ))))
    (fun F => p1buc8_H01 _ _ F) fun g hg => p1buc14_antiB01 _ _ hg

theorem p1buc14_11 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    p1bucRO (p1bvCP CF In h322 hrC h1 h2) (fun Φ => p1bucGl x.down.1.1.1 x.down.1.1.2
      (p1byU (ntKEta D.CC x.down.1.2)) Φ) ∧
    p1bucRI (p1bvCP CF In h322 hrC h1 h2) (fun Φ => p1bucGl x.down.1.1.1 x.down.1.1.2
      (p1byU (ntKEta D.CC x.down.1.2)) Φ) := by
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  exact p1buc14_glu (CF := CF) (p1byA11 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2) 
    (h := fun Φ => p1bucGl x.down.1.1.1 x.down.1.1.2 (p1byU (ntKEta D.CC x.down.1.2)) Φ)
    (fun F => p1buc8_H11 _ _ _ F) fun g hg => p1buc14_antiB11 _ _ _ hg

/-- The forms of the realisation over `(0, 0)`. -/
lemma p1buc14_C00_rep (h : D.rC s j ≤ p1bwCRad D) (h0 : x.down.1.1 = 0) :
    ∃ Ki : chain3.X.S → E2 →L[ℝ] E2,
      (∀ (z : chain3.X.S) (v : E2),
        (p1MobAut (D.κC s j)).d (ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2) z)
          (p1byLg (ntKEta D.CC x.down.1.2) z (Ki z v)) = v) ∧
      (∀ (z : chain3.X.S) (v : E2),
        Ki z ((p1MobAut (D.κC s j)).d (ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2) z)
          (p1byLg (ntKEta D.CC x.down.1.2) z v)) = v) ∧
      ∀ v ζ, (p1bz13C00 CF In h322 s j h x h0).Rep v ζ ↔
        (∀ y, ζ y ∈ chain3.X.antiLinearForms jStd ((p1MobAut (D.κC s j)).φ
          (ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2) y)) y) ∧
        repC (fun y => (Ki y).comp (ζ y)) (v.1.down : (ntFib D.CC) 0).1 := by
  have hU := (p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall
    ((p1bwC_norm_lt In h322 s j x).trans_le h)).1.unit
  have hK := fun z : chain3.X.S => Classical.choose_spec
    (p1bz10_tr (p1MobAut (D.κC s j)) D.CC.L (ntCentre3.fold z) (ntKEta D.CC x.down.1.2 z) (hU z))
  have hL : ∀ z, p1byLg (ntKEta D.CC x.down.1.2) z =
      D.CC.L.transport jStd (ntCentre3.fold z) (ntKEta D.CC x.down.1.2 z) := fun z => by
    rw [p1byLg, D.hL]
  refine ⟨_, fun z v => ?_, fun z v => ?_, fun v ζ => Iff.rfl⟩
  · rw [hL]; exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (hK z).1
  · rw [hL]; exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (hK z).2

theorem p1buc14_00 (h : D.rC s j ≤ p1bwCRad D) (h0 : x.down.1.1 = 0) :
    p1bucRO (G := ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2))
      (p1bz13C00 CF In h322 s j h x h0) (fun Φ => Φ) ∧
    p1bucRI (G := ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2))
      (p1bz13C00 CF In h322 s j h x h0) (fun Φ => Φ) := by
  obtain ⟨Ki, hK, hK', hR⟩ := p1buc14_C00_rep CF In h322 x h h0
  constructor
  · intro v ζ hv
    obtain ⟨h1, h2⟩ := (hR v ζ).1 hv
    refine ⟨h1, _, fun y _ => (NodalSurface.mem_antiLinearForms _ _).2 fun u => ?_, h2, ?_⟩
    · have e1 := (NodalSurface.mem_antiLinearForms _ _).1 (h1 y) u
      have e2 := congrArg (fun T : E2 →L[ℝ] E2 => T (Ki y (ζ y u)))
        (p1byLg_J (ntKEta D.CC x.down.1.2) y)
      change p1byLg _ y (jStd.J (ntCentre3.fold y) (Ki y (ζ y u))) =
        jStd.J (ntExp ntCentre3 p1NLoc (ntKEta D.CC x.down.1.2) y)
          (p1byLg _ y (Ki y (ζ y u))) at e2
      rw [← D.hL] at e2
      have e3 := congrArg (fun T : E2 →L[ℝ] E2 => T (p1byLg (ntKEta D.CC x.down.1.2) y
        (Ki y (ζ y u)))) (p1bz10_d_J (p1MobAut (D.κC s j))
          (ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2) y))
      change (p1MobAut (D.κC s j)).d _ (jStd.J _ _) = jStd.J _ ((p1MobAut (D.κC s j)).d _ _) at e3
      rw [hK, e1, ← e2] at e3
      have e4 := congrArg (Ki y) e3
      rw [hK'] at e4
      refine e4.trans ?_
      exact map_neg _ _
    · exact funext fun y => ContinuousLinearMap.ext fun u => (hK y (ζ y u)).symm
  · intro v V' F hv hF hz
    refine (hR v _).2 ⟨hz, ?_⟩
    have e : (fun y => (Ki y).comp (p1bucM (D.κC s j) (ntExp ntCentre3 D.CC.L
        (ntKEta D.CC x.down.1.2)) (p1bucL (ntKEta D.CC x.down.1.2) F) y)) = F :=
      funext fun y => ContinuousLinearMap.ext fun u => hK' y (F y u)
    have ha : (p1bcCL D.CC 0 x.down.1).1 = 0 := by
      funext i
      rcases p1bw9_fin2 i with rfl | rfl
      · exact congrArg Prod.fst h0
      · exact congrArg Prod.snd h0
    rw [e, hv, ha, p1b3Rho_zero D.CC V']
    exact hF

end C

end GWMemoir
