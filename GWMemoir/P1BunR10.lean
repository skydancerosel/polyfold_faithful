import GWMemoir.P1BunR9
import GWMemoir.P1BunWa6
import GWMemoir.P1NCa16

/-!
# Glued forms on objects in normal form, and their pull-backs along isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), (4.18) (p. 116) and Theorem 1.12, for the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` with one node.
An object in the normal form `P1ncNF` is a pair of spheres (`a = 0`) or a sphere (`a ≠ 0`) with
the map `M_κ ∘ W`, `M_κ ∘ ⊕_a W`.

* `P1brcOut`: a form on such an object is `dM_κ` of the glued form of `Φ`;
* `P1brcInt`: the same along every isomorphism with the normal form;
* **`p1brc10_geo`**: the pull-back of such a form along the isomorphism given by the relations of
  the two objects is of this kind for the forms `Φ′` with `⊕_{a′}Φ′ = dg (⊕_a Φ) dD`;
* **`p1brc10_lift`**: the same for a lift `P1ncLift`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- **A form on an object in normal form is `dM_κ` of the glued form of `Φ`.** -/
structure P1brcOut (κ : p1Conf3) (a : ℂ) (W : twoSpheres.S → S2) (l : Fin 3 → Fin 3) {d : ℝ}
    (α : StableMap omS2 3 3 d) (Φ : Form E2 twoSpheres) (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∃ (hz : P1NMarkAdm fun i => p1ncZ (l i)) (f : (p1NDomM _ hz).Iso α.dom),
    (∀ y : S22, α.u (f.φ y) = p1Mob κ (W y)) ∧
      ∀ y : S22, f.pullbackForm ζ y = ((p1MobAut κ).d (W y)).comp (Φ y)
  ne : a ≠ 0 → ∃ (hQ : Injective fun i => p1ncQ a (l i)) (f : (p1nmSph _ hQ).Iso α.dom),
    (∀ y : S2, α.u (f.φ y) = p1Mob κ (p1NGl stdCutoff a W y)) ∧
      ∀ y : S2, f.pullbackForm ζ y =
        ((p1MobAut κ).d (p1NGl stdCutoff a W y)).comp (p1bucPf a W Φ y)

/-- The same along every isomorphism with the normal form. -/
structure P1brcInt (κ : p1Conf3) (a : ℂ) (W : twoSpheres.S → S2) (l : Fin 3 → Fin 3) {d : ℝ}
    (α : StableMap omS2 3 3 d) (Φ : Form E2 twoSpheres) (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∀ (hz : P1NMarkAdm fun i => p1ncZ (l i)) (f : (p1NDomM _ hz).Iso α.dom),
    (∀ y : S22, α.u (f.φ y) = p1Mob κ (W y)) →
      ∀ y : S22, f.pullbackForm ζ y = ((p1MobAut κ).d (W y)).comp (Φ y)
  ne : a ≠ 0 → ∀ (hQ : Injective fun i => p1ncQ a (l i)) (f : (p1nmSph _ hQ).Iso α.dom),
    (∀ y : S2, α.u (f.φ y) = p1Mob κ (p1NGl stdCutoff a W y)) →
      ∀ y : S2, f.pullbackForm ζ y =
        ((p1MobAut κ).d (p1NGl stdCutoff a W y)).comp (p1bucPf a W Φ y)

/-- `dM_{κ′} ∘ d(M_{κ′}⁻¹ ∘ M_κ) = dM_κ`, on the forms. -/
lemma p1brc10_dg (κ κ' : p1Conf3) {p q : S2} (h : q = (p1bxTg κ κ').φ p) (A B : E2 →L[ℝ] E2) :
    ((p1MobAut κ').d q).comp (((p1bxTg κ κ').d p).comp (A.comp B)) =
      (((p1MobAut κ).d p).comp A).comp B := by
  subst h
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (A (B v))) (p1bx19_dg κ κ' p)

/-- **The pull-back of the glued forms along the isomorphism of two objects in normal form.** -/
theorem p1brc10_geo {κ κ' : p1Conf3} {a a' : ℂ} {W W' : twoSpheres.S → S2}
    {l l' : Fin 3 → Fin 3} {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (huniq : ∀ g g' : α.Iso α', g = g') (h0 : a = 0 ↔ a' = 0) {f DB DC : p1Conf3}
    (hl : P1ncLab f l l')
    (hB0 : p1Mob DB (pt 0) = pt 0) (hC0 : p1Mob DC (pt 0) = p1Mob f (pt 0))
    (hC1 : p1Mob DC (pt 1) = p1Mob f (pt 1))
    (hz : a = 0 → p1Mob DB (pt 2) = pt 2 ∧ p1Mob DC (pt 2) = pt 2 ∧
      (∀ y, W' (Sum.inl y) = p1ng1Tg κ κ' (W (Sum.inl (p1Mob DB y)))) ∧
      ∀ y, W' (Sum.inr y) = p1ng1Tg κ κ' (W (Sum.inr (p1Mob DC y))))
    (hn : a ≠ 0 → (∀ y, p1NGl stdCutoff a' W' y =
        p1ng1Tg κ κ' (p1NGl stdCutoff a W (p1Mob DB y))) ∧
      ∀ y, p1Mob DB (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob DC y))
    {Φ Φ' : Form E2 twoSpheres}
    (hP : ∀ z, p1bucPf a' W' Φ' z = p1bucRp a W Φ (p1bxTg κ κ') (p1bxMd DB) z)
    (hR : a' = 0 → ∀ w, Φ' (Sum.inr w) = p1bucRm a W Φ (p1bxTg κ κ') (p1bxMd DC) w)
    {ζ : Form E2 α.dom} (hζ : P1brcOut κ a W l α Φ ζ) (g : α.Iso α') :
    P1brcInt κ' a' W' l' α' Φ' (g.symm.φ.pullbackForm ζ) := by
  have hT : ∀ p, p1Mob κ' (p1ng1Tg κ κ' p) = p1Mob κ p := fun p => p1Mob_p1MobInv κ' _
  have hCi : ∀ j : Fin 3, j ≠ 2 → p1Mob DC (pt j) = p1Mob f (pt j) := fun j hj => by
    fin_cases j
    · exact hC0
    · exact hC1
    · exact absurd rfl hj
  constructor
  · intro ha0' hz' F' hF'
    have ha0 := h0.2 ha0'
    obtain ⟨hzz, F, hF, hAt⟩ := hζ.zero ha0
    obtain ⟨he, hf, r1, r2⟩ := hz ha0
    let M := p1ccIsoTwo hzz hz' he hf (Function.Embedding.refl (Fin 3)) fun i => by
      change Sum.map (p1Mob DB) (p1Mob DC) (p1ncZ (l' i)) = p1ncZ (l i)
      rcases hl i with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · rw [e1, e2]; exact congrArg Sum.inl hB0
      · rw [p1ncZ_ghost e1, p1ncZ_ghost e2]
        exact congrArg Sum.inr ((hCi _ e1).trans e3)
    let G : (p1NDomM _ hz').Iso (p1NDomM _ hzz) := ⟨M.φ, M.holo, M.marked, M.nodes⟩
    have hG : G.φ = Diffeomorph.sumCongr (p1bxMd DB) (p1bxMd DC) := rfl
    have hcomm : ∀ y : S2 ⊕ S2, p1Mob κ (W (Diffeomorph.sumCongr (p1bxMd DB) (p1bxMd DC) y))
        = p1Mob κ' (W' y) := by
      rintro (y | y)
      · exact ((congrArg (p1Mob κ') (r1 y)).trans (hT _)).symm
      · exact ((congrArg (p1Mob κ') (r2 y)).trans (hT _)).symm
    let k : α'.Iso α := ⟨F'.symm.trans (G.trans F), fun x => by
      obtain ⟨y, rfl⟩ : ∃ y : S2 ⊕ S2, F'.φ y = x := ⟨F'.φ.symm x, F'.φ.apply_symm_apply x⟩
      refine (congrArg (fun z => α.u (F.φ (M.φ z))) (F'.φ.symm_apply_apply y)).trans ?_
      exact (hF _).trans ((hcomm y).trans (hF' y).symm)⟩
    have hk : g.symm = k := by
      have := huniq g k.symm
      rw [this]; rfl
    have e1 : F'.pullbackForm (g.symm.φ.pullbackForm ζ) = G.pullbackForm (F.pullbackForm ζ) := by
      rw [hk, ← NodalSurface.Iso.pullbackForm_trans, ← NodalSurface.Iso.pullbackForm_trans]
      congr 1
      refine NodalSurface.Iso.ext fun y => ?_
      exact congrArg (fun z => F.φ (M.φ z)) (F'.φ.symm_apply_apply y)
    rw [e1]
    rintro (y | y)
    · have e2 := congrFun (p1bwt_pull_two G hG (F.pullbackForm ζ)) (Sum.inl y)
      refine e2.trans ?_
      have e3 : Φ' (Sum.inl y) = ((p1bxTg κ κ').d (W (Sum.inl (p1bxMd DB y)))).comp
          ((Φ (Sum.inl (p1bxMd DB y))).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd DB) y : E2 →L[ℝ] E2)) := by
        have h := hP y
        rw [p1buc7_Rp, p1buc6_Pm0 ha0] at h
        have h' : p1bucPf a' W' Φ' y = Φ' (Sum.inl y) := if_pos (Or.inl ha0')
        refine h'.symm.trans (h.trans ?_)
        refine (congrArg (fun T : E2 →L[ℝ] E2 => ((p1bxTg κ κ').d _).comp T) ?_)
        exact congrArg (fun A : E2 →L[ℝ] E2 => A.comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd DB) y : E2 →L[ℝ] E2))
          (if_pos (Or.inl ha0) : p1bucPf a W Φ (p1bxMd DB y) = Φ (Sum.inl (p1bxMd DB y)))
      rw [e3]
      refine Eq.trans ?_ (p1brc10_dg κ κ' (r1 y) _ _).symm
      have e4 := hAt (Sum.inl (p1bxMd DB y))
      refine congrArg₂ (fun A B : E2 →L[ℝ] E2 => A.comp B) e4 ?_
      exact nodeProp24_mfderiv_sum_inl (p1bxMd DB) (p1bxMd DC) y
    · have e2 := congrFun (p1bwt_pull_two G hG (F.pullbackForm ζ)) (Sum.inr y)
      refine e2.trans ?_
      have e3 : Φ' (Sum.inr y) = ((p1bxTg κ κ').d (W (Sum.inr (p1bxMd DC y)))).comp
          ((Φ (Sum.inr (p1bxMd DC y))).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd DC) y : E2 →L[ℝ] E2)) := by
        have h := hR ha0' y
        rw [p1buc7_Rm, p1buc6_Mm0 ha0, p1buc6_Mf0 ha0] at h
        exact h
      rw [e3]
      refine Eq.trans ?_ (p1brc10_dg κ κ' (r2 y) _ _).symm
      have e4 := hAt (Sum.inr (p1bxMd DC y))
      refine congrArg₂ (fun A B : E2 →L[ℝ] E2 => A.comp B) e4 ?_
      exact nodeProp24_mfderiv_sum_inr (p1bxMd DB) (p1bxMd DC) y
  · intro ha0' hQ' F' hF'
    have ha0 : a ≠ 0 := fun h => ha0' (h0.1 h)
    obtain ⟨hQ, F, hF, hAt⟩ := hζ.ne ha0
    obtain ⟨r1, r2⟩ := hn ha0
    let G := p1tdSphIso (hu := hQ') (hv := hQ) (p1bxMd DB) (p1bxMd_holo DB) fun i => by
      change p1Mob DB (p1ncQ a' (l' i)) = p1ncQ a (l i)
      rcases hl i with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · rw [e1, e2]; exact hB0
      · rw [p1ncQ_ghost _ e1, p1ncQ_ghost _ e2, r2, hCi _ e1, e3]
    have hcomm : ∀ y : S2, p1Mob κ (p1NGl stdCutoff a W (p1Mob DB y)) =
        p1Mob κ' (p1NGl stdCutoff a' W' y) := fun y =>
      ((congrArg (p1Mob κ') (r1 y)).trans (hT _)).symm
    let k : α'.Iso α := ⟨F'.symm.trans (G.trans F), fun x => by
      obtain ⟨y, rfl⟩ : ∃ y : S2, F'.φ y = x := ⟨F'.φ.symm x, F'.φ.apply_symm_apply x⟩
      refine (congrArg (fun z => α.u (F.φ (G.φ z))) (F'.φ.symm_apply_apply y)).trans ?_
      exact (hF _).trans ((hcomm y).trans (hF' y).symm)⟩
    have hk : g.symm = k := by
      have := huniq g k.symm
      rw [this]; rfl
    have e1 : (F'.pullbackForm (g.symm.φ.pullbackForm ζ) : Form E2 sphere3) =
        zwPull (p1bxMd DB) (F.pullbackForm ζ) := by
      refine Eq.trans ?_ (p1bwt_pull_one G rfl (F.pullbackForm ζ))
      rw [hk]
      refine (NodalSurface.Iso.pullbackForm_trans _ _ _).symm.trans
        (Eq.trans ?_ (NodalSurface.Iso.pullbackForm_trans _ _ _))
      congr 1
      refine NodalSurface.Iso.ext fun y => ?_
      exact congrArg (fun z => F.φ (G.φ z)) (F'.φ.symm_apply_apply y)
    intro y
    refine (congrFun e1 y).trans ?_
    have h := hP y
    rw [p1buc7_Rp, p1buc6_Pm1 ha0] at h
    rw [h]
    refine Eq.trans ?_ (p1brc10_dg κ κ' (r1 y) (p1bucPf a W Φ (p1bxMd DB y))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd DB) y : E2 →L[ℝ] E2)).symm
    exact congrArg (fun A : E2 →L[ℝ] E2 => A.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd DB) y : E2 →L[ℝ] E2)) (hAt (p1bxMd DB y))

/-- **The same for a lift.** -/
theorem p1brc10_lift {κ κ' : p1Conf3} {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {a c : S 0 → ℂ}
    {V u : S 0 → S2 → S2} {e f : p1Conf3} {c₀' : ℂ} {P : S 0 → ℂ × P1tcW} {c' : S 0 → ℂ}
    {V' u' : S 0 → S2 → S2} (L : P1ncLift κ κ' U s₀ a c V u e f c₀' P c' V' u') {s : S 0}
    (hs : s ∈ U) {l l' : Fin 3 → Fin 3} (hl : P1ncLab f l l') {d : ℝ}
    {α α' : StableMap omS2 3 3 d} (huniq : ∀ g g' : α.Iso α', g = g')
    {Φ Φ' : Form E2 twoSpheres}
    (hP : ∀ z, p1bucPf (P s).1 (P1ncPair (V' s) (u' s) (c' s)) Φ' z =
      p1bucRp (a s) (P1ncPair (V s) (u s) (c s)) Φ (p1bxTg κ κ') (p1bwtD (P s)) z)
    (hR : (P s).1 = 0 → ∀ w, Φ' (Sum.inr w) =
      p1bucRm (a s) (P1ncPair (V s) (u s) (c s)) Φ (p1bxTg κ κ') (p1bwtC (P s)) w)
    {ζ : Form E2 α.dom} (hζ : P1brcOut κ (a s) (P1ncPair (V s) (u s) (c s)) l α Φ ζ)
    (g : α.Iso α') :
    P1brcInt κ' (P s).1 (P1ncPair (V' s) (u' s) (c' s)) l' α' Φ' (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨w, hd⟩ := L.dom
  refine p1brc10_geo (DB := p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
    (DC := p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) huniq (hd.zero s hs) hl (hd.B0 s hs) (hd.C0 s hs)
    (hd.C1 s hs) (fun h => ?_) (fun h => ⟨(L.rel s hs).ne h, L.conj hs h⟩) hP hR hζ g
  have hP := (hd.zero s hs).1 h
  obtain ⟨r1, r2⟩ := (L.rel s hs).zero h
  refine ⟨p1tt_cf_zero_at hP, ?_, fun y => ?_, r2⟩
  · change p1tcC (P s) (pt 2) = _
    rw [p1tcC, p1tc1_cg_eq]
    exact p1tt_cf_zero_at hP
  · rw [p1ncPair_inl, p1ncPair_inl, r1, hd.scale hs]

end GWMemoir
