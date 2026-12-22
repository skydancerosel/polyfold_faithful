import GWMemoir.P1BunU14

/-!
# The isomorphisms between two corner charts and the pull-back of the glued forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.  For two points of corner charts with related maps (`GWMemoir.P1CCa16`) the
isomorphism of the stable maps is `D_A ⊔ id ⊔ id`, `D_A ⊔ D_B`, `E ⊔ id` or `E`, by type.  The
pull-back of the forms `dM_κ ∘ (⊕_a Φ)` along it is `dM_{κ'} ∘ (⊕_{a'} Φ')` when `Φ'` satisfies the
conditions `P1bucCond` of `GWMemoir.P1BunU7`.

* `P1bucTr`: the maps of a transition at one point;
* **`p1buc15_iso00`**, **`p1buc15_iso01`**, **`p1buc15_iso10`**, **`p1buc15_iso11`**: the
  isomorphisms with the pull-back of the forms.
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

/-! ## 1. The maps of a transition at one point -/

/-- **The maps of a transition at one point**: `D_A`, `D_B`, `D_C`, `E`, the parameters `a`, `a'`
and the sections `η`, `η'`. -/
structure P1bucTr (κ κ' eA eB eC eE : p1Conf3) (a a' : ℂ × ℂ) (η η' : Section E2 chain3.X) :
    Prop where
  geo : P1bucGeo (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a'
  rel : P1ccRel stdCutoff (p1ng1Tg κ κ') (p1Mob eA) (p1Mob eB) (p1Mob eC) (p1Mob eE) a a'
    (p1byU η) (p1byU η')
  E0 : p1Mob eE (pt 0) = pt 0
  C0 : p1Mob eC (pt 0) = pt 0
  C1 : p1Mob eC (pt 1) = pt 1
  A2 : a.1 = 0 → p1Mob eA (pt 2) = pt 2
  B : a.1 = 0 → ∀ y, p1Mob eB y = y
  E2 : a.2 = 0 → p1Mob eE (pt 2) = pt 2
  C : a.2 = 0 → ∀ y, p1Mob eC y = y
  conj : a.2 ≠ 0 → ∀ z, p1Mob eE (p1ng1Inv (nodeSa_c a'.2) z) =
    p1ng1Inv (nodeSa_c a.2) (p1Mob eC z)
  src : ∀ (v : Fin (chain3.k + 1)) (w : S2), v ≠ 0 → p1byU η (NTSph.comp chain3.k v w) ∈ (φp).source
  src' : ∀ (v : Fin (chain3.k + 1)) (w : S2), v ≠ 0 →
    p1byU η' (NTSph.comp chain3.k v w) ∈ (φp).source

/-- `dM_{κ'} ∘ (dg ∘ D^* h) = D^*(dM_κ ∘ h)` at one point. -/
lemma p1buc15_dg (κ κ' : p1Conf3) (D : S2D) (h : Form E2 sphere3) {p p' : S2} (z : S2)
    (hp : p' = p1ng1Tg κ κ' p) {T : E2 →L[ℝ] E2}
    (hT : T = ((p1bxTg κ κ').d p).comp (zwPull D h z)) :
    ((p1MobAut κ').d p').comp T = (((p1MobAut κ).d p).comp (h (D z))).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z : E2 →L[ℝ] E2) := by
  subst hp
  rw [hT, ← ContinuousLinearMap.comp_assoc]
  exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp (zwPull D h z)) (p1bx19_dg κ κ' p)

/-- A linear map does not depend on the point where a map is differentiated, for equal maps. -/
lemma p1buc15_id {D : S2D} (hD : ∀ y, D y = y) (h : Form E2 sphere3) : zwPull D h = h := by
  have e : D = Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ := Diffeomorph.ext hD
  subst e
  refine funext fun z : S2 => ?_
  change (h z).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) z : E2 →L[ℝ] E2) = h z
  rw [mfderiv_id]
  exact ContinuousLinearMap.comp_id _

section Forms

variable {κ κ' eA eB eC eE : p1Conf3} {a a' : ℂ × ℂ} {η η' : Section E2 chain3.X}
  (H : P1bucTr κ κ' eA eB eC eE a a' η η') {Φ Φ' : Form E2 chain3.X}
  (Q : P1bucCond (p1bxTg κ κ') (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a'
    (p1byU η) (p1byU η') Φ Φ')

include H Q in
/-- The component `A` over `a₁ = 0`. -/
lemma p1buc15_A (h : a.1 = 0) (z : S2) :
    ((p1MobAut κ').d (p1byU η' (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 Φ' z) =
      (((p1MobAut κ).d (p1byU η (NTSph.comp chain3.k 0 (p1Mob eA z)))).comp
        (p1byCmp 0 Φ (p1Mob eA z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd eA) z : E2 →L[ℝ] E2) :=
  p1buc15_dg κ κ' (p1bxMd eA) (p1byCmp 0 Φ) z (H.rel.A h z) (Q.mainA H.geo h z)

include H Q in
/-- The component `C` over `a₂ = 0`. -/
lemma p1buc15_C (h : a.2 = 0) (z : S2) :
    ((p1MobAut κ').d (p1byU η' (NTSph.comp chain3.k 2 z))).comp (p1byCmp 2 Φ' z) =
      (((p1MobAut κ).d (p1byU η (NTSph.comp chain3.k 2 (p1Mob eC z)))).comp
        (p1byCmp 2 Φ (p1Mob eC z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd eC) z : E2 →L[ℝ] E2) :=
  p1buc15_dg κ κ' (p1bxMd eC) (p1byCmp 2 Φ) z (H.rel.C h z)
    (Q.mainC (fun w => H.src' 2 w (by decide)) H.geo h z)

include H Q in
/-- The glued sphere `B ∼ C` over `a₁ = 0`, read by the half-turn. -/
lemma p1buc15_BC (h : a.1 = 0) (h2 : a.2 ≠ 0) (z : S2) :
    ((p1MobAut κ').d (p1NGl stdCutoff a'.2 (p1cgW2 (p1byU η')) (gwIso_R z))).comp
        (p1byRot (p1bucPf a'.2 (p1cgW2 (p1byU η')) (p1byPull1 Φ')) z) =
      (((p1MobAut κ).d (p1NGl stdCutoff a.2 (p1cgW2 (p1byU η)) (gwIso_R (p1Mob eB z)))).comp
        (p1byRot (p1bucPf a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ)) (p1Mob eB z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd eB) z : E2 →L[ℝ] E2) := by
  have h1 := Q.main0 (fun w => H.src 1 w (by decide)) (fun w => H.src' 1 w (by decide)) H.geo h
    (gwIso_R z)
  have hc : p1Mob eE (gwIso_R z) = gwIso_R (p1Mob eB z) := H.geo.compat z
  refine p1buc15_dg κ κ' (p1bxMd eB) (p1byRot (p1bucPf a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ))) z
    (by rw [H.rel.BC h h2, hc]) ?_
  have e1 : zwPull (p1bxMd eB) (p1byRot (p1bucPf a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ))) =
      zwPull gwIso_R (zwPull (p1bxMd eE) (p1bucPf a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ))) := by
    rw [← zwPull_trans, ← zwPull_trans]
    exact congrArg (fun N => zwPull N _) (Diffeomorph.ext fun y => (H.geo.compat y).symm)
  rw [e1, p1byRot_apply, h1, p1buc7_Rp, p1buc6_Pm1 h2]
  have e2 : p1bxMd eE (gwIso_R z) = gwIso_R (p1Mob eB z) := hc
  rw [e2]
  rfl

include H Q in
/-- The component `B` over `a₁ = a₂ = 0`. -/
lemma p1buc15_B (h : a.1 = 0) (h2 : a.2 = 0) (z : S2) :
    ((p1MobAut κ').d (p1byU η' (NTSph.comp chain3.k 1 z))).comp (p1byCmp 1 Φ' z) =
      ((p1MobAut κ).d (p1byU η (NTSph.comp chain3.k 1 z))).comp (p1byCmp 1 Φ z) := by
  have hB : ∀ y, p1bxMd eB y = y := H.B h
  have hE : ∀ y, p1bxMd eE y = y := fun y => by
    have h := H.geo.compat (gwIso_R y)
    rwa [gwIso_R_R, hB, gwIso_R_R] at h
  have h1 := Q.main0 (fun w => H.src 1 w (by decide)) (fun w => H.src' 1 w (by decide)) H.geo h
    (gwIso_R z)
  have e0 : ∀ (b : ℂ) (_ : b = 0) (W : twoSpheres.S → S2) (Ψ : Form E2 chain3.X),
      p1bucPf b W (p1byPull1 Ψ) = p1byRot (p1byCmp 1 Ψ) := fun b hb W Ψ =>
    funext fun z => p1buc6_far (Or.inl hb)
  rw [e0 _ (H.geo.z₂.2 h2), p1buc7_Rp, e0 _ h2, p1buc15_id hE, p1buc6_Pm0 h2, hE] at h1
  have h3 := congrArg (fun L : E2 →L[ℝ] E2 => L.comp
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2)) h1
  have e4 : ∀ ξ : Form E2 sphere3, (p1byRot ξ (gwIso_R z)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) = ξ z := fun ξ => by
    have e5 : zwPull gwIso_R (zwPull gwIso_R ξ) = ξ := by
      rw [← zwPull_trans]
      exact p1buc15_id (D := gwIso_R.trans gwIso_R) (fun y => gwIso_R_R y) ξ
    exact congrFun e5 z
  have h4 : p1byCmp 1 Φ' z = ((p1bxTg κ κ').d (p1cgW2 (p1byU η) (Sum.inl (gwIso_R z)))).comp
      (p1byCmp 1 Φ z) := by
    refine (e4 _).symm.trans (h3.trans ?_)
    refine (ContinuousLinearMap.comp_assoc _ _ _).trans ?_
    exact congrArg (fun L : E2 →L[ℝ] E2 =>
      ((p1bxTg κ κ').d (p1cgW2 (p1byU η) (Sum.inl (gwIso_R z)))).comp L) (e4 _)
  have e6 : p1cgW2 (p1byU η) (Sum.inl (gwIso_R z)) = p1byU η (NTSph.comp chain3.k 1 z) := by
    change p1byU η (NTSph.comp chain3.k 1 (rotS ntFlip (gwIso_R z))) = _
    rw [← p1cg_R_eq_flip, gwIso_R_R]
  rw [e6] at h4
  have e7 : p1byU η' (NTSph.comp chain3.k 1 z) =
      p1ng1Tg κ κ' (p1byU η (NTSph.comp chain3.k 1 z)) := by
    have h' := H.rel.B h h2 z
    rwa [H.B h] at h'
  have h8 := p1buc15_dg κ κ' (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) (p1byCmp 1 Φ) z e7
    (T := p1byCmp 1 Φ' z) (by rw [p1buc15_id (fun y => rfl)]; exact h4)
  refine h8.trans ?_
  have e9 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) z : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := mfderiv_id
  rw [e9]; exact ContinuousLinearMap.comp_id _

include H Q in
/-- The glued sphere `A ∼ B` over `a₂ = 0`. -/
lemma p1buc15_AB (h : a.1 ≠ 0) (h2 : a.2 = 0) (z : S2) :
    ((p1MobAut κ').d (p1cgGl10 (p1byU η') stdCutoff a'.1 (Sum.inl z))).comp
        (p1bucGf a'.1 (p1byU η') Φ' (Sum.inl z)) =
      (((p1MobAut κ).d (p1cgGl10 (p1byU η) stdCutoff a.1 (Sum.inl (p1Mob eE z)))).comp
        (p1bucGf a.1 (p1byU η) Φ (Sum.inl (p1Mob eE z)))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd eE) z : E2 →L[ℝ] E2) := by
  have h1 := Q.main1 (fun w => H.src 1 w (by decide)) (fun w => H.src' 1 w (by decide)) H.geo h z
  have e0 : ∀ (b : ℂ) (_ : b = 0) (W : twoSpheres.S → S2) (Ψ : Form E2 twoSpheres),
      p1bucPf b W Ψ = fun z => Ψ (Sum.inl z) := fun b hb W Ψ =>
    funext fun z => p1buc6_far (Or.inl hb)
  rw [p1bucGl, e0 _ (H.geo.z₂.2 h2), p1buc7_Rp, e0 _ h2, p1buc6_Pm0 h2] at h1
  exact p1buc15_dg κ κ' (p1bxMd eE) (fun z => p1bucGf a.1 (p1byU η) Φ (Sum.inl z)) z
    (H.rel.AB h h2 z) h1

include H Q in
/-- The glued sphere over `a₁, a₂ ≠ 0`. -/
lemma p1buc15_ABC (h : a.1 ≠ 0) (h2 : a.2 ≠ 0) (z : S2) :
    ((p1MobAut κ').d (p1cgGl11 (p1byU η') stdCutoff a'.1 a'.2 z)).comp
        (p1bucGl a'.1 a'.2 (p1byU η') Φ' z) =
      (((p1MobAut κ).d (p1cgGl11 (p1byU η) stdCutoff a.1 a.2 (p1Mob eE z))).comp
        (p1bucGl a.1 a.2 (p1byU η) Φ (p1Mob eE z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd eE) z : E2 →L[ℝ] E2) := by
  have h1 := Q.main1 (fun w => H.src 1 w (by decide)) (fun w => H.src' 1 w (by decide)) H.geo h z
  rw [p1buc7_Rp, p1buc6_Pm1 h2] at h1
  exact p1buc15_dg κ κ' (p1bxMd eE) (p1bucGl a.1 a.2 (p1byU η) Φ) z (H.rel.ABC h h2 z) h1

end Forms

/-! ## 2. The isomorphisms -/

section Isos

variable {κ κ' eA eB eC eE : p1Conf3} {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc)
  {η η' : Section E2 chain3.X} {a a' : ℂ × ℂ} (H : P1bucTr κ κ' eA eB eC eE a a' η η')
  (τ : Equiv.Perm (Fin 3))

lemma p1buc15_hr0 : gwIso_R (pt 0) = pt 0 := by
  rw [← nodeSa_chi_symm_one, p1cg_R_chi one_ne_zero, inv_one]

lemma p1buc15_mob_g (p : S2) : p1Mob κ' (p1ng1Tg κ κ' p) = p1Mob κ p := p1Mob_p1MobInv κ' _

/-- The derivative of `Φ ⊔ id ⊔ id` on the first sphere. -/
lemma p1buc15_chain0 (Ψ : HolAutS2) (z : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1clsChainD Ψ) (NTSph.comp chain3.k 0 z) : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MAutDiffeo Ψ) z := by
  have hcomp : (p1clsChainD Ψ : chain3.X.S → chain3.X.S) ∘ NTSph.comp chain3.k 0 =
      NTSph.comp chain3.k 0 ∘ p1MAutDiffeo Ψ := funext fun z => p1clsChainD_comp Ψ 0 z
  rw [NTSph.mfderiv_comp_eq, hcomp, mfderiv_comp z
    ((NTSph.contMDiff_comp chain3.k 0 _).mdifferentiableAt (by simp))
    ((p1MAutDiffeo Ψ).contMDiff.mdifferentiableAt (by simp)), p1cls_mfderiv_comp]
  rfl

/-- The derivative of `Φ ⊔ id ⊔ id` on the ghosts. -/
lemma p1buc15_chain1 (Ψ : HolAutS2) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1clsChainD Ψ) (NTSph.comp chain3.k v z) : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := by
  have hcomp : (p1clsChainD Ψ : chain3.X.S → chain3.X.S) ∘ NTSph.comp chain3.k v =
      NTSph.comp chain3.k v := funext fun z => (p1clsChainD_comp Ψ v z).trans (by rw [if_neg hv])
  rw [NTSph.mfderiv_comp_eq, hcomp, p1cls_mfderiv_comp]

include H in
/-- **Type `00`**: the isomorphism `D_A ⊔ id ⊔ id`. -/
theorem p1buc15_iso00 (h₁ : a.1 = 0) (h₂ : a.2 = 0) {u u' : chain3.X.S → S2}
    (hu : u = p1Mob κ ∘ p1byU η) (hu' : u' = p1Mob κ' ∘ p1byU η') {d : ℝ}
    {hr : NTOCReg (T := chain3) d u} {har : P1coArea00 u}
    {hr' : NTOCReg (T := chain3) d u'} {har' : P1coArea00 u'} (hs hs') :
    ∃ k : ((p1CObj00 d u' hr' har').forgetMarked (p1cdLab τ) hs').Iso
        ((p1CObj00 d u hr har).forgetMarked (p1cdLab τ) hs),
      ∀ Φ Φ', P1bucCond (p1bxTg κ κ') (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a'
          (p1byU η) (p1byU η') Φ Φ' →
        k.φ.pullbackForm (p1bucM κ (p1byU η) Φ) = p1bucM κ' (p1byU η') Φ' := by
  subst hu hu'
  refine ⟨⟨p1clsChainIso τ (p1MobAut eA) (H.A2 h₁), fun x => ?_⟩, fun Φ Φ' Q => funext fun x => ?_⟩
  · change p1Mob κ (p1byU η (p1clsChainD (p1MobAut eA) x)) = p1Mob κ' (p1byU η' x)
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
    rw [p1clsChainD_comp]
    fin_cases v
    · exact ((congrArg (p1Mob κ') (H.rel.A h₁ z)).trans (p1buc15_mob_g _)).symm
    · have e := H.rel.B h₁ h₂ z
      rw [H.B h₁] at e
      exact ((congrArg (p1Mob κ') e).trans (p1buc15_mob_g _)).symm
    · have e := H.rel.C h₂ z
      rw [H.C h₂] at e
      exact ((congrArg (p1Mob κ') e).trans (p1buc15_mob_g _)).symm
  · obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
    let f : chain3.X.S → E2 →L[ℝ] E2 := fun x =>
      ((p1MobAut κ).d (p1byU η x)).comp (Φ x)
    have h0 : ∀ x : chain3.X.S, (p1clsChainIso τ (p1MobAut eA) (H.A2 h₁)).pullbackForm
        (p1bucM κ (p1byU η) Φ) x = (f (p1clsChainD (p1MobAut eA) x)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1clsChainD (p1MobAut eA)) x : E2 →L[ℝ] E2) := fun x => rfl
    refine (h0 _).trans ?_
    by_cases hv : v = 0
    · subst hv
      rw [p1buc15_chain0]
      exact (p1buc15_A H Q h₁ z).symm
    · rw [p1buc15_chain1 _ hv]
      refine (ContinuousLinearMap.comp_id _).trans ?_
      rw [p1clsChainD_comp, if_neg hv]
      fin_cases v
      · exact absurd rfl hv
      · exact (p1buc15_B H Q h₁ h₂ z).symm
      · refine Eq.trans ?_ (p1buc15_C H Q h₂ z).symm
        have hC : ∀ y, p1bxMd eC y = y := H.C h₂
        have e := congrFun (p1buc15_id hC (fun y => ((p1MobAut κ).d
          (p1byU η (NTSph.comp chain3.k 2 y))).comp (p1byCmp 2 Φ y))) z
        exact e.symm

include hL H in
/-- **Type `01`**: the isomorphism `D_A ⊔ D_B`. -/
theorem p1buc15_iso01 (h₁ : a.1 = 0) (h₂ : a.2 ≠ 0) (h₂' : a'.2 ≠ 0) (hn : ‖a.2‖ < 1 / 2)
    (hn' : ‖a'.2‖ < 1 / 2) (hη : P1CornerAdm C η) (hη' : P1CornerAdm C η') (hs hs') :
    ∃ k : ((p1CObj01 hη' isCutoff_stdCutoff κ' h₂' hn').forgetMarked (p1cdLab τ) hs').Iso
        ((p1CObj01 hη isCutoff_stdCutoff κ h₂ hn).forgetMarked (p1cdLab τ) hs),
      ∀ Φ Φ', P1bucCond (p1bxTg κ κ') (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a'
          (p1byU η) (p1byU η') Φ Φ' →
        k.φ.pullbackForm (p1bucM κ (p1cgGl01 (p1byU η) stdCutoff a.2) (p1byTwo (p1byCmp 0 Φ)
          (p1byRot (p1bucPf a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ))))) =
        p1bucM κ' (p1cgGl01 (p1byU η') stdCutoff a'.2) (p1byTwo (p1byCmp 0 Φ')
          (p1byRot (p1bucPf a'.2 (p1cgW2 (p1byU η')) (p1byPull1 Φ')))) := by
  have hcomp : ∀ y, p1Mob eE (gwIso_R y) = gwIso_R (p1Mob eB y) := H.geo.compat
  have hB0 : p1Mob eB (pt 0) = pt 0 := H.B h₁ _
  refine ⟨⟨p1ccIsoTwo (p1cdAdm01 (p1cdPar_c h₂ hn)) (p1cdAdm01 (p1cdPar_c h₂' hn'))
    (e := eA) (f := eB) (H.A2 h₁) (H.B h₁ _) _ fun i => ?_, ?_⟩,
    fun Φ Φ' Q => ?_⟩
  · rw [p1cdLab_apply]
    obtain ⟨p1, p2⟩ := p1cc_P_eq (nodeSa_c_ne_zero a.2)
    obtain ⟨p1', p2'⟩ := p1cc_P_eq (nodeSa_c_ne_zero a'.2)
    generalize τ i = j
    fin_cases j
    · change Sum.inr (p1Mob eB (p1cdP (nodeSa_c a'.2))) = (Sum.inr (p1cdP (nodeSa_c a.2)) : S22)
      rw [p1, p1', ← gwIso_R_R (p1Mob eB _), ← hcomp, gwIso_R_R, H.conj h₂, H.C0]
    · change Sum.inr (p1Mob eB (p1cdQ (nodeSa_c a'.2))) = (Sum.inr (p1cdQ (nodeSa_c a.2)) : S22)
      rw [p2, p2', ← gwIso_R_R (p1Mob eB _), ← hcomp, gwIso_R_R, H.conj h₂, H.C1]
    · change Sum.inr (p1Mob eB (pt 0)) = (Sum.inr (pt 0) : S22)
      rw [hB0]
  · rintro (y | y)
    · change p1CMap01 C.L κ stdCutoff a.2 η (Sum.inl (p1Mob eA y)) =
        p1CMap01 C.L κ' stdCutoff a'.2 η' (Sum.inl y)
      rw [hL]
      exact ((congrArg (p1Mob κ') (H.rel.A h₁ y)).trans (p1buc15_mob_g _)).symm
    · change p1CMap01 C.L κ stdCutoff a.2 η (Sum.inr (p1Mob eB y)) =
        p1CMap01 C.L κ' stdCutoff a'.2 η' (Sum.inr y)
      rw [hL]
      refine ((congrArg (p1Mob κ') (H.rel.BC h₁ h₂ (gwIso_R y))).trans
        ((p1buc15_mob_g _).trans ?_)).symm
      rw [hcomp]; rfl
  · refine funext fun x : S22 => ?_
    rcases x with z | z
    · refine Eq.trans ?_ (p1buc15_A H Q h₁ z).symm
      exact congrArg (fun L : E2 →L[ℝ] E2 => (((p1MobAut κ).d
        (p1byU η (NTSph.comp chain3.k 0 (p1Mob eA z)))).comp
        (p1byCmp 0 Φ (p1Mob eA z))).comp L) (nodeProp24_mfderiv_sum_inl (p1bxMd eA) (p1bxMd eB) z)
    · refine Eq.trans ?_ (p1buc15_BC H Q h₁ h₂ z).symm
      exact congrArg (fun L : E2 →L[ℝ] E2 => (((p1MobAut κ).d (p1NGl stdCutoff a.2
        (p1cgW2 (p1byU η)) (gwIso_R (p1Mob eB z)))).comp
        (p1byRot (p1bucPf a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ)) (p1Mob eB z))).comp L)
        (nodeProp24_mfderiv_sum_inr (p1bxMd eA) (p1bxMd eB) z)

include hL H in
/-- **Type `10`**: the isomorphism `E ⊔ id`. -/
theorem p1buc15_iso10 (h₁ : a.1 ≠ 0) (h₂ : a.2 = 0) (h₁' : a'.1 ≠ 0) (hn : ‖a.1‖ < 1 / 2)
    (hn' : ‖a'.1‖ < 1 / 2) (hη : P1CornerAdm C η) (hη' : P1CornerAdm C η') (hs hs') :
    ∃ k : ((p1CObj10 hη' isCutoff_stdCutoff κ' h₁' hn').forgetMarked (p1cdLab τ) hs').Iso
        ((p1CObj10 hη isCutoff_stdCutoff κ h₁ hn).forgetMarked (p1cdLab τ) hs),
      ∀ Φ Φ', P1bucCond (p1bxTg κ κ') (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a'
          (p1byU η) (p1byU η') Φ Φ' →
        k.φ.pullbackForm (p1bucM κ (p1cgGl10 (p1byU η) stdCutoff a.1) (p1bucGf a.1 (p1byU η) Φ)) =
        p1bucM κ' (p1cgGl10 (p1byU η') stdCutoff a'.1) (p1bucGf a'.1 (p1byU η') Φ') := by
  refine ⟨⟨p1ccIsoTwo (p1cdAdm10 (p1cdPar_c h₁ hn)) (p1cdAdm10 (p1cdPar_c h₁' hn'))
    (e := eE) (f := eC) (H.E2 h₂) (H.C h₂ _) _ fun i => ?_, ?_⟩,
    fun Φ Φ' Q => ?_⟩
  · rw [p1cdLab_apply]
    generalize τ i = j
    fin_cases j
    · change Sum.inr (p1Mob eC (pt 0)) = (Sum.inr (pt 0) : S22)
      rw [H.C0]
    · change Sum.inr (p1Mob eC (pt 1)) = (Sum.inr (pt 1) : S22)
      rw [H.C1]
    · change Sum.inl (p1Mob eE (pt 0)) = (Sum.inl (pt 0) : S22)
      rw [H.E0]
  · rintro (y | y)
    · change p1CMap10 C.L κ stdCutoff a.1 η (Sum.inl (p1Mob eE y)) =
        p1CMap10 C.L κ' stdCutoff a'.1 η' (Sum.inl y)
      rw [hL]
      exact ((congrArg (p1Mob κ') (H.rel.AB h₁ h₂ y)).trans (p1buc15_mob_g _)).symm
    · change p1CMap10 C.L κ stdCutoff a.1 η (Sum.inr (p1Mob eC y)) =
        p1CMap10 C.L κ' stdCutoff a'.1 η' (Sum.inr y)
      rw [hL]
      exact ((congrArg (p1Mob κ') (H.rel.C h₂ y)).trans (p1buc15_mob_g _)).symm
  · refine funext fun x : S22 => ?_
    rcases x with z | z
    · refine Eq.trans ?_ (p1buc15_AB H Q h₁ h₂ z).symm
      exact congrArg (fun L : E2 →L[ℝ] E2 => (((p1MobAut κ).d
        (p1cgGl10 (p1byU η) stdCutoff a.1 (Sum.inl (p1Mob eE z)))).comp
        (p1bucGf a.1 (p1byU η) Φ (Sum.inl (p1Mob eE z)))).comp L)
        (nodeProp24_mfderiv_sum_inl (p1bxMd eE) (p1bxMd eC) z)
    · refine Eq.trans ?_ (p1buc15_C H Q h₂ z).symm
      exact congrArg (fun L : E2 →L[ℝ] E2 => (((p1MobAut κ).d
        (p1byU η (NTSph.comp chain3.k 2 (p1Mob eC z)))).comp
        (p1byCmp 2 Φ (p1Mob eC z))).comp L) (nodeProp24_mfderiv_sum_inr (p1bxMd eE) (p1bxMd eC) z)

include hL H in
/-- **Type `11`**: the isomorphism `E`. -/
theorem p1buc15_iso11 (h₁ : a.1 ≠ 0) (h₂ : a.2 ≠ 0) (h₁' : a'.1 ≠ 0) (h₂' : a'.2 ≠ 0)
    (hn₁ : ‖a.1‖ < 1 / 2) (hn₂ : ‖a.2‖ < 1 / 2) (hn₁' : ‖a'.1‖ < 1 / 2) (hn₂' : ‖a'.2‖ < 1 / 2)
    (hη : P1CornerAdm C η) (hη' : P1CornerAdm C η') (hs hs') :
    ∃ k : ((p1CObj11 hη' isCutoff_stdCutoff κ' h₁' hn₁' h₂' hn₂').forgetMarked (p1cdLab τ) hs').Iso
        ((p1CObj11 hη isCutoff_stdCutoff κ h₁ hn₁ h₂ hn₂).forgetMarked (p1cdLab τ) hs),
      ∀ Φ Φ', P1bucCond (p1bxTg κ κ') (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a'
          (p1byU η) (p1byU η') Φ Φ' →
        k.φ.pullbackForm (p1bucM (X := sphere3) κ (p1cgGl11 (p1byU η) stdCutoff a.1 a.2)
          (p1bucGl a.1 a.2 (p1byU η) Φ)) =
        p1bucM (X := sphere3) κ' (p1cgGl11 (p1byU η') stdCutoff a'.1 a'.2)
          (p1bucGl a'.1 a'.2 (p1byU η') Φ') := by
  refine ⟨⟨p1tdSphIso (hu := (p1cdW_injective (p1cdPar_c h₁' hn₁') (p1cdPar_c h₂' hn₂')).comp
      (p1cdLab τ).injective) (hv := (p1cdW_injective (p1cdPar_c h₁ hn₁) (p1cdPar_c h₂ hn₂)).comp
      (p1cdLab τ).injective) (p1MAutDiffeo (p1MobAut eE)) (p1tt_mob_holo eE) fun i => ?_,
      fun y => ?_⟩, fun Φ Φ' Q => funext fun z => (p1buc15_ABC H Q h₁ h₂ z).symm⟩
  · change p1Mob eE (p1cdW _ _ (p1cdLab τ i)) = p1cdW _ _ (p1cdLab τ i)
    rw [p1cdLab_apply]
    obtain ⟨p1, p2⟩ := p1cc_V_eq (c := nodeSa_c a.2)
    obtain ⟨p1', p2'⟩ := p1cc_V_eq (c := nodeSa_c a'.2)
    generalize τ i = j
    fin_cases j
    · change p1Mob eE (nodeU_chart.symm (nodeSa_c a'.2)) = nodeU_chart.symm (nodeSa_c a.2)
      rw [p1, p1', H.conj h₂, H.C0]
    · change p1Mob eE (nodeU_chart.symm (-Complex.I * nodeSa_c a'.2)) =
        nodeU_chart.symm (-Complex.I * nodeSa_c a.2)
      rw [p2, p2', H.conj h₂, H.C1]
    · change p1Mob eE (nodeU_chart.symm 1) = nodeU_chart.symm 1
      rw [nodeSa_chi_symm_one, H.E0]
  · change p1CMap11 C.L κ stdCutoff a.1 a.2 η (p1Mob eE y) =
      p1CMap11 C.L κ' stdCutoff a'.1 a'.2 η' y
    rw [hL]
    exact ((congrArg (p1Mob κ') (H.rel.ABC h₁ h₂ y)).trans (p1buc15_mob_g _)).symm

end Isos

end GWMemoir
