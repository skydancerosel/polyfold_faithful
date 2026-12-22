import GWMemoir.P1BunZ11

/-!
# The realisation of the fibres of `N_{s,j}` by `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre of
`W` over a stable map and `∂̄_J`), §2.4 (Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12
(p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

Over `(a, η)` with `a ≠ 0` the stable map is `u = M_c ∘ G ∘ M_a⁻¹` on `S²`, `G` the glued map and
`M_a = t4kM a`.  A vector `v` of the fibre `{v | ρ_a v = v}` represents an anti-linear form `ζ`
along `u` when its blocks represent the form `B (M_a^*((dM_c)⁻¹ ζ))` along the nodal map, `B` the
inverse of the hat gluing `H` along `G` (`P1Bu1Tr`).

* `p1bz12_H_j`: `H (F ∘ j) = (H F) ∘ j`;
* **`p1bz12Glu`**: this is a realisation (`P1Bz10At`) at every point over `a ≠ 0`: every vector of
  the fibre represents a form (`P1BunZ11`), the section `f′ ∘ L` represents `∂̄ u`
  (`GWMemoir.p1bv_isFormRep_N`), and `J` represents `ζ ↦ ζ ∘ j`;
* **`p1bz12N`**: the realisation at every point of `N_{s,j}`, with or without a node, when the
  radius of the chart is at most the radius of the zeros.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (stdCutoff isCutoff_stdCutoff)

/-! ## 1. `H` and the complex structure of the domain -/

section Dom

/-- `ν ↦ ν ∘ j` on the forms on two spheres. -/
def p1bz12Nj (F : Form E2 twoSpheres) : Form E2 twoSpheres := fun x => (F x).comp (twoSpheres.j.J x)

variable {a : ℂ} (T : P1Bu1Tr E2 a)

/-- The value of `H F` at a point on a vector. -/
lemma p1bz12_H_apply (F : Form E2 twoSpheres) (z : S2) (v : E2) :
    T.H F z v = (1 - T.χ z ^ 2) • T.M z (F (Sum.inl z) v) +
      T.χ z • T.K z (zyB a z • (T.χ z • T.Γ z (F (Sum.inl z) v)) +
        (1 - zyB a z) • F (Sum.inr (t4kI a z)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z v)) := rfl

/-- **`H (F ∘ j) = (H F) ∘ j`.** -/
theorem p1bz12_H_j (F : Form E2 twoSpheres) (z : S2) :
    T.H (p1bz12Nj F) z = (T.H F z).comp (jStd.J z) := by
  have hI : ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z (jStd.J z v) =
      jStd.J (t4kI a z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z v) := fun v =>
    congrArg (fun L : E2 →L[ℝ] E2 => L v) (zr_t4kN_holo _ _ _ _ a z)
  refine ContinuousLinearMap.ext fun v => ?_
  refine (p1bz12_H_apply T _ z v).trans (Eq.trans ?_ (p1bz12_H_apply T F z (jStd.J z v)).symm)
  exact congrArg (fun r : E2 => (1 - T.χ z ^ 2) • T.M z (F (Sum.inl z) (jStd.J z v)) +
      T.χ z • T.K z (zyB a z • (T.χ z • T.Γ z (F (Sum.inl z) (jStd.J z v))) +
        (1 - zyB a z) • F (Sum.inr (t4kI a z)) r)) (hI v).symm

/-- `H (-F) = -H F`. -/
lemma p1bz12_H_neg (F : Form E2 twoSpheres) (z : S2) : T.H (-F) z = -T.H F z := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine (p1bz12_H_apply T _ z v).trans (Eq.trans ?_
    (congrArg (fun r : E2 => -r) (p1bz12_H_apply T F z v)).symm)
  have key : ∀ (p q : E2), (1 - T.χ z ^ 2) • T.M z (-p) +
      T.χ z • T.K z (zyB a z • (T.χ z • T.Γ z (-p)) + (1 - zyB a z) • (-q)) =
      -((1 - T.χ z ^ 2) • T.M z p +
        T.χ z • T.K z (zyB a z • (T.χ z • T.Γ z p) + (1 - zyB a z) • q)) := fun p q => by
    simp only [map_neg, map_add, map_smul, smul_neg, smul_add, neg_add]
  exact key (F (Sum.inl z) v)
    (F (Sum.inr (t4kI a z)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z v))

end Dom

/-- Composition of an anti-linear map with complex linear ones. -/
lemma p1bz12_alg {D J₁ J₂ h K j j' : E2 →L[ℝ] E2} (hD : D.comp J₁ = J₂.comp D)
    (hh : J₁.comp h = -(h.comp j')) (hK : K.comp j = j'.comp K) :
    J₂.comp (D.comp (h.comp K)) = -((D.comp (h.comp K)).comp j) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 := congrArg (fun L : E2 →L[ℝ] E2 => L (h (K v))) hD
  have e2 := congrArg (fun L : E2 →L[ℝ] E2 => D (L (K v))) hh
  have e3 := congrArg (fun L : E2 →L[ℝ] E2 => D (h (L v))) hK
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at e1 e2 e3 ⊢
  rw [← e1, e2, e3]

/-! ## 2. The realisation over `a ≠ 0` -/

section Glu

variable (C : NTChart sphTree2 ntCentre2) {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)
  (N : HolAutS2)

/-- The map `N ∘ G ∘ M_a⁻¹`. -/
def p1bz12U (a : ℂ) (η : Section E2 twoSpheres) (N : HolAutS2) : S2 → S2 :=
  fun y => N.φ (p1bu1G a η ((t4kM a).symm y))

/-- `(dN)⁻¹` at `u(y)`. -/
def p1bz12Di (a : ℂ) (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (p1bz12U a η N y)

/-- `dN` at `G(M_a⁻¹ y)`. -/
def p1bz12D (a : ℂ) (y : S2) : E2 →L[ℝ] E2 := N.d (p1bu1G a η ((t4kM a).symm y))

lemma p1bz12_D_Di (y : S2) :
    (p1bz12D η N a y).comp (p1bz12Di η N a y) = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun w => by
    have h := N.d_dψ (p1bz12U a η N y) w
    rw [show N.ψ (p1bz12U a η N y) = p1bu1G a η ((t4kM a).symm y) from N.left _] at h
    exact h

lemma p1bz12_Di_D (y : S2) :
    (p1bz12Di η N a y).comp (p1bz12D η N a y) = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun w => N.dψ_d (p1bu1G a η ((t4kM a).symm y)) w

/-- `ζ ↦ M_a^*((dN)⁻¹ ζ)`: from the forms along `u` to the forms along `G`. -/
def p1bz12Pl (a : ℂ) (ζ : Form E2 sphere3) : Form E2 sphere3 :=
  zwPull (t4kM a) (p1bu1Mz (p1bz12Di η N a) ζ)

/-- `h ↦ dN (M_a⁻¹)^* h`: from the forms along `G` to the forms along `u`. -/
def p1bz12Ps (a : ℂ) (h : Form E2 sphere3) : Form E2 sphere3 :=
  p1bu1Mz (p1bz12D η N a) (zwPull (t4kM a).symm h)

lemma p1bz12_Pl_Ps (h : Form E2 sphere3) : p1bz12Pl η N a (p1bz12Ps η N a h) = h := by
  have e : p1bu1Mz (p1bz12Di η N a) (p1bz12Ps η N a h) = zwPull (t4kM a).symm h :=
    funext fun y : S2 => by
      change (p1bz12Di η N a y).comp ((p1bz12D η N a y).comp (zwPull (t4kM a).symm h y)) = _
      rw [← ContinuousLinearMap.comp_assoc, p1bz12_Di_D, ContinuousLinearMap.id_comp]
  rw [p1bz12Pl, e]
  exact p1bu1_pull_pull_symm (t4kM a) h

/-- `dN` intertwines the complex structures along `G` and along `u`. -/
lemma p1bz12_D_J (y : S2) : (p1bz12D η N a y).comp (jStd.J (p1bu1G a η ((t4kM a).symm y))) =
      (jStd.J (p1bz12U a η N y)).comp (p1bz12D η N a y) := p1bz10_d_J N _

lemma p1bz12_Di_J (y : S2) : (p1bz12Di η N a y).comp (jStd.J (p1bz12U a η N y)) =
    (jStd.J (p1bu1G a η ((t4kM a).symm y))).comp (p1bz12Di η N a y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : ∀ w, p1bz12D η N a y (p1bz12Di η N a y w) = w := fun w =>
    congrArg (fun L : E2 →L[ℝ] E2 => L w) (p1bz12_D_Di η N y)
  have h2 : ∀ w, p1bz12Di η N a y (p1bz12D η N a y w) = w := fun w =>
    congrArg (fun L : E2 →L[ℝ] E2 => L w) (p1bz12_Di_D η N y)
  have h3 := congrArg (fun L : E2 →L[ℝ] E2 => p1bz12Di η N a y (L (p1bz12Di η N a y v)))
    (p1bz12_D_J (a := a) η N y)
  simp only [ContinuousLinearMap.comp_apply] at h3 ⊢
  rw [h1, h2] at h3
  exact h3.symm

/-- `M_a^*((dN)⁻¹ (ζ ∘ j)) = -J ∘ M_a^*((dN)⁻¹ ζ)` for `ζ` anti-linear along `u`. -/
lemma p1bz12_Pl_j {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η N y) y) (z : S2) :
    p1bz12Pl η N a (fun p => (ζ p).comp (sphere3.j.J p)) z =
      -((jStd.J (p1bu1G a η z)).comp (p1bz12Pl η N a ζ z)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  set y : S2 := t4kM a z with hy
  set w : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) z v
  have h1 := congrArg (fun L : E2 →L[ℝ] E2 => p1bz12Di η N a y (L w))
    (show (jStd.J (p1bz12U a η N y)).comp (ζ y) = -((ζ y).comp (sphere3.j.J y)) from hz y)
  have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L (ζ y w)) (p1bz12_Di_J (a := a) η N y)
  have e : (t4kM a).symm y = z := (t4kM a).left_inv z
  rw [e] at h2
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at h1 h2
  change p1bz12Di η N a y (ζ y (sphere3.j.J y w)) =
    -(jStd.J (p1bu1G a η z) (p1bz12Di η N a y (ζ y w)))
  rw [← h2, h1, neg_neg]

local notation "TR" => p1bu1TrN ha η (p1bu1_hU η)

/-- **The realisation over `a ≠ 0`** on `S²`, for a fibre `L` read as `{w | ρ_a w = w}` by `rd`
and a section represented by `B (∂̄ G)`. -/
def p1bz12Glu (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) {L : Type 1} {g₀ : L} {J : L → L}
    (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hfix : ∀ v, p1b3Rho C (fun _ => a) 0 (rd v) = rd v)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (hmd : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    (hsec : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1bvF ha η (p1bu1_hU η) : Form E2 sphTree2.X) (rd g₀).1) :
    P1Bz10At L g₀ J sphere3 (p1bz12U a η N) where
  Rep v ζ := (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η N y) y) ∧
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      ((TR).B (p1bz12Pl η N a ζ) : Form E2 sphTree2.X) (rd v).1
  ex v := by
    classical
    obtain ⟨F, hF, hr⟩ := p1bz9_ex_form (rd v).2
    set F' : Form E2 sphTree2.X := fun y => if ∀ q ∈ sphTree2.X.nodes, y ∉ q then F y else 0
      with hF'
    have hr' : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F' (rd v).1 :=
      p1bz10_congr (fun y hy => (if_pos hy).symm) hr
    have ha' : ∀ y, (jStd.J (ntCentre2.fold y)).comp (F' y) =
        -((F' y).comp (sphTree2.X.j.J y)) := by
      intro y
      by_cases hy : ∀ q ∈ sphTree2.X.nodes, y ∉ q
      · rw [show F' y = F y from if_pos hy]; exact hF y hy
      · rw [show F' y = 0 from if_neg hy]; simp
    let G' : Form E2 twoSpheres := F'
    have hj : P1Bu1Tr.jN jStd.J p1ncJ0 G' = -p1bz12Nj G' := by
      funext x
      rcases x with z | w
      · have h := ha' (Sum.inl z)
        rw [ntCentre2_fold] at h
        exact h
      · have h := ha' (Sum.inr w)
        rw [ntCentre2_fold] at h
        refine Eq.trans ?_ h
        exact ContinuousLinearMap.ext fun v => (p1ncg_j_pt _).symm
    have hH : ∀ z : S2, (jStd.J (p1bu1G a η z)).comp ((TR).H G' z) =
        -(((TR).H G' z).comp (jStd.J z)) := fun z => by
      have h := congrFun (p1bu1TrN_J ha η (p1bu1_hU η) G') z
      rw [hj, p1bz12_H_neg, p1bz12_H_j] at h
      exact h.symm
    refine ⟨p1bz12Ps η N a ((TR).H G'), fun y => ?_, ?_⟩
    · exact p1bz12_alg (p1bz12_D_J (a := a) η N y) (hH ((t4kM a).symm y))
        (zr_holo_symm (X := sphere3) (p1bu1_holo_M a) y)
    · rw [p1bz12_Pl_Ps]
      have h := p1bz11_BH_rep ha η (p1bu1_hU η) C h1 hs (F := G') hr'
      rwa [hfix v] at h
  uniq v w ζ hv hw := hinj (Subtype.ext (hv.2.unique hw.2))
  sec := by
    refine ⟨fun y => sphere3.dbar_mem_antiLinearForms jStd _ y, ?_⟩
    have e : sphere3.dbar jStd (p1bz12U a η N) =
        p1bz12Ps η N a (sphere3.dbar jStd (p1bu1G a η)) := funext fun y : S2 => by
      have h2 := nb_dbar_comp_holo (t4kM a).symm
        (zr_holo_symm (X := sphere3) (p1bu1_holo_M a)) rfl (hmd ((t4kM a).symm y))
      exact (p1bz10_dbar_aut sphere3 N (p1bu1G a η ∘ (t4kM a).symm) y).trans
        (congrArg (fun K => (p1bz12D η N a y).comp K) h2)
    rw [e, p1bz12_Pl_Ps]
    exact hsec
  cx v ζ hv := by
    refine ⟨fun y => ?_, ?_⟩
    · have h : (jStd.J (p1bz12U a η N y)).comp (ζ y) = -((ζ y).comp (sphere3.j.J y)) := hv.1 y
      change (jStd.J (p1bz12U a η N y)).comp ((ζ y).comp (sphere3.j.J y)) =
        -(((ζ y).comp (sphere3.j.J y)).comp (sphere3.j.J y))
      rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.neg_comp]
    · set F₁ : Form E2 twoSpheres := (TR).B (p1bz12Pl η N a ζ) with hF₁
      let F₂ : Form E2 twoSpheres := (p1bz9Form ntCentre2.fold F₁ : Form E2 sphTree2.X)
      have hF₂ : F₂ = -P1Bu1Tr.jN jStd.J p1ncJ0 F₁ := by
        funext x
        rcases x with z | w
        · change -((jStd.J (ntCentre2.fold (Sum.inl z))).comp (F₁ (Sum.inl z))) = _
          rw [ntCentre2_fold]
          rfl
        · change -((jStd.J (ntCentre2.fold (Sum.inr w))).comp (F₁ (Sum.inr w))) = _
          rw [ntCentre2_fold]
          exact ContinuousLinearMap.ext fun v => congrArg (fun r : E2 => -r) (p1ncg_j_pt _)
      have hH : (TR).H F₂ = p1bz12Pl η N a fun p => (ζ p).comp (sphere3.j.J p) := by
        refine funext fun z : S2 => ?_
        have e1 : (TR).H F₁ = p1bz12Pl η N a ζ := (TR).HB ha _
        have e2 := congrFun (p1bu1TrN_J ha η (p1bu1_hU η) F₁) z
        rw [e1] at e2
        rw [hF₂]
        exact (p1bz12_H_neg (TR) _ z).trans
          ((congrArg (fun K : E2 →L[ℝ] E2 => -K) e2).trans (p1bz12_Pl_j η N hv.1 z).symm)
      have hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (F₂ : Form E2 sphTree2.X) (rd (J v)).1 := by
        rw [hrJ]
        exact p1bz9_isFormRep hv.2
      have h := p1bz11_BH_rep ha η (p1bu1_hU η) C h1 hs (F := F₂) hr
      rw [hfix (J v), hH] at h
      exact h

end Glu

/-! ## 3. The chart `N_{s,j}` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The complex structure of the fibre of `N_{s,j}` at `x`. -/
abbrev p1bz12J (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O) :
    (p1gb10B NF In h322 s j).rep.L x →L[ℝ] (p1gb10B NF In h322 s j).rep.L x :=
  p1bz9JL (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)) (p1bz9JC NF.C 0)
    (fun _ w => p1bz9_rho NF.C _ w) x.down.1.1

/-- **The realisation at every point `(a, η)` of `N_{s,j}` with `a ≠ 0`**, for
`rN s j ≤ p1bzRadF`. -/
def p1bz12Ne (s : Fin 3) (j : Fin nN) (hrN : D.rN s j ≤ p1bzRadF NF)
    (x : (p1gbΨ D In h322 (.N s j)).O) (ha0 : x.down.1.1 ≠ 0) :
    P1Bz10At ((p1gb10B NF In h322 s j).rep.L x) (p1gb10g NF In h322 s j x)
      (p1bz12J NF In h322 s j x) (p1bz7Ob D (.N s j) x).dom (p1bz7Ob D (.N s j) x).u := by
  have hy : x.down.1 ∈ p1gb10O D s j := x.down.2
  have hs : ‖x.down.1.1‖ < ntSpA1 NF.C :=
    (norm_le_pi_norm (p1gb10L NF x.down.1).1 p1nbJ).trans_lt (p1bv_data_N NF s j hrN hy).2.1
  have ha : x.down.1.1 ∈ t4kΛ := ⟨ha0, ntSpA1_half NF.C hs⟩
  let η := p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2
  let P := p1bz12Glu (L := (p1gb10B NF In h322 s j).rep.L x) (g₀ := p1gb10g NF In h322 s j x)
    (J := p1bz12J NF In h322 s j x) NF.C ha η (p1MobAut (D.cN s j)) NF.hs0 hs
    (fun v => v.1.down) (fun v w h => Subtype.ext (ULift.ext _ _ h))
    (fun v => (p1f_mem_LU _).1 v.2) (fun v => rfl)
    (p1bv_glued_mdiff_N NF s j hrN hy ha) (p1bv_isFormRep_N NF s j hrN hy ha)
  have hob : p1bz7Ob D (.N s j) x = _ := p1nfObj_of_ne s (D.hRN s j) x.down ha0
  have hu : p1bz12U x.down.1.1 η (p1MobAut (D.cN s j)) =
      p1NMapSa p1NLoc (D.cN s j) stdCutoff x.down.1.1 η := funext fun y => by
    change p1Mob (D.cN s j) (p1NGl stdCutoff x.down.1.1 (p1NPre p1NLoc η)
      ((t4kM x.down.1.1).symm y)) = _
    rw [t4kM_symm_eq ha]
    rfl
  rw [hu] at P
  rw [hob]
  exact ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

open scoped Classical in
/-- **The realisation of the fibres of `N_{s,j}` by forms**, at every point of the chart, for
`rN s j ≤ p1bzRadF`. -/
def p1bz12N (s : Fin 3) (j : Fin nN) (hrN : D.rN s j ≤ p1bzRadF NF)
    (x : (p1gbΨ D In h322 (.N s j)).O) :
    P1Bz10At ((p1gb10B NF In h322 s j).rep.L x) (p1gb10g NF In h322 s j x)
      (p1bz12J NF In h322 s j x) (p1bz7Ob D (.N s j) x).dom (p1bz7Ob D (.N s j) x).u :=
  if ha0 : x.down.1.1 = 0 then
    p1bz10N0 NF In h322 s j x ha0 (by
      have h := ((p1gb10_mem_iff NF (D.rN s j) x.down.1).1 x.down.2).2
      have h' : ‖(p1gb10L NF x.down.1).2‖ < D.rN s j := h
      have e : ‖(p1gb10L NF x.down.1).2‖ = ‖x.down.1.2‖ := p1bz_norm NF _
      rw [← e]
      exact h'.trans_le hrN)
  else p1bz12Ne NF In h322 s j hrN x ha0

end N

end GWMemoir
