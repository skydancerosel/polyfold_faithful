import GWMemoir.P1Hn6
import GWMemoir.P1BunR10
import GWMemoir.P1BunU15
import GWMemoir.P1He14

/-!
# The fibre maps for target maps depending on the point, as pull-backs of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Theorem 1.12 (p. 9), for the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` at the
centres `y ↦ M_{c(y)}(u₀(y))`.

An object of such a chart is read on a normal form `X` of its domain as `y ↦ M_{c(y)}(V(y))`, where
`V` is the map of the chart at `u₀`, and a form on it as `dM_{c(y)}(V(y)) ∘ Ψ(y)`, where `Ψ` is the
form of the chart at `u₀`.

* `P1hnOut`, `P1hnInt`: this reading of a form, along one, resp. every isomorphism with the normal
  form which carries the map to `y ↦ M_{c(y)}(V(y))`;
* `p1hn10_dg`: `dM_{c'(z)} ∘ d(M_{c'(z)}⁻¹ M_{c(Dz)}) ∘ Ψ(Dz) ∘ dD = (dM_c ∘ Ψ)(Dz) ∘ dD`;
* **`p1hn10_geo`**: the forms related in this way are carried to each other by the pull-back along
  the isomorphism of the objects;
* **`p1hn10_geo_two`**, **`p1hn10_geo_one`**: for objects on two spheres and on one sphere;
* `P1hnGoal.forms`: the relation `P1hnGoal` of the fibre maps, for the glued forms;
* **`p1hn10_GP`**: for the parameters `GWMemoir.p1hfC` on the glued sphere the change of target of
  the fibre maps is `M_{C'_{a'}(z)}⁻¹ M_{C_a(Dz)}`;
* **`p1hn10_goal_geo_zero`**, **`p1hn10_goal_geo_ne`**: `P1hnGoal` and the relation of the maps give
  the pull-back of forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The pull-back in general -/

section Gen

variable {X X' : NodalSurface 3} {d : ℝ}

/-- **A form on an object, read on the normal form `X`**: `f^*ζ = dM_c ∘ Ψ` for some isomorphism `f`
with `u ∘ f = M_c ∘ V`. -/
def P1hnOut (X : NodalSurface 3) (c : X.S → p1Conf3) (V : X.S → S2) (α : StableMap omS2 3 3 d)
    (Ψ : Form E2 X) (ζ : Form E2 α.dom) : Prop :=
  ∃ f : X.Iso α.dom, (∀ y, α.u (f.φ y) = p1Mob (c y) (V y)) ∧
    ∀ y, f.pullbackForm ζ y = ((p1MobAut (c y)).d (V y)).comp (Ψ y)

/-- The same for every isomorphism `f` with `u ∘ f = M_c ∘ V`. -/
def P1hnInt (X : NodalSurface 3) (c : X.S → p1Conf3) (V : X.S → S2) (α : StableMap omS2 3 3 d)
    (Ψ : Form E2 X) (ζ : Form E2 α.dom) : Prop :=
  ∀ f : X.Iso α.dom, (∀ y, α.u (f.φ y) = p1Mob (c y) (V y)) →
    ∀ y, f.pullbackForm ζ y = ((p1MobAut (c y)).d (V y)).comp (Ψ y)

/-- **The relation of the readings at one point**: `L' = d(M_{k'}⁻¹ M_k) ∘ L ∘ B` gives
`dM_{k'} ∘ L' = dM_k ∘ L ∘ B`. -/
lemma p1hn10_dg {k k' : p1Conf3} {p q : S2} (h : p1Mob k' q = p1Mob k p) {L L' B : E2 →L[ℝ] E2}
    (hL : L' = ((p1hnAut k k').d p).comp (L.comp B)) :
    ((p1MobAut k').d q).comp L' = (((p1MobAut k).d p).comp L).comp B := by
  have hq : q = (p1bxTg k k').φ p := by
    change q = p1MobInv k' (p1Mob k p)
    rw [← h, p1MobInv_p1Mob]
  rw [hL]
  exact p1brc10_dg k k' hq L B

/-- **The pull-back of forms along the isomorphism of two objects.**  `G` is an isomorphism of the
normal forms which carries the map and the form of the first object to those of the second one. -/
theorem p1hn10_geo {c : X.S → p1Conf3} {c' : X'.S → p1Conf3} {V : X.S → S2} {V' : X'.S → S2}
    {α α' : StableMap omS2 3 3 d} (huniq : ∀ g g' : α.Iso α', g = g') (G : X'.Iso X)
    (hV : ∀ y, p1Mob (c' y) (V' y) = p1Mob (c (G.φ y)) (V (G.φ y))) {Ψ : Form E2 X}
        {Ψ' : Form E2 X'}
    (hΨ : ∀ y, ((p1MobAut (c' y)).d (V' y)).comp (Ψ' y) =
      G.pullbackForm (fun x => ((p1MobAut (c x)).d (V x)).comp (Ψ x)) y)
    {ζ : Form E2 α.dom} (hζ : P1hnOut X c V α Ψ ζ) (g : α.Iso α') :
    P1hnInt X' c' V' α' Ψ' (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨F, hF, hAt⟩ := hζ
  intro F' hF' y
  let k : α'.Iso α := ⟨F'.symm.trans (G.trans F), fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, F'.φ y = x := ⟨F'.φ.symm x, F'.φ.apply_symm_apply x⟩
    refine (congrArg (fun z => α.u (F.φ (G.φ z))) (F'.φ.symm_apply_apply y)).trans ?_
    exact (hF _).trans ((hV y).symm.trans (hF' y).symm)⟩
  have hk : g.symm = k := by
    have := huniq g k.symm
    rw [this]; rfl
  have e1 : F'.pullbackForm (g.symm.φ.pullbackForm ζ) = G.pullbackForm (F.pullbackForm ζ) := by
    rw [hk, ← NodalSurface.Iso.pullbackForm_trans, ← NodalSurface.Iso.pullbackForm_trans]
    congr 1
    refine NodalSurface.Iso.ext fun y => ?_
    exact congrArg (fun z => F.φ (G.φ z)) (F'.φ.symm_apply_apply y)
  rw [e1, hΨ y]
  exact congrArg (fun Ξ : Form E2 X => G.pullbackForm Ξ y) (funext hAt)

/-- The reading does not depend on the isomorphism, if the object has no automorphism. -/
theorem P1hnOut.int {c : X.S → p1Conf3} {V : X.S → S2} {α : StableMap omS2 3 3 d}
    (haut : ∀ g g' : α.Iso α, g = g') {Ψ : Form E2 X} {ζ : Form E2 α.dom}
    (h : P1hnOut X c V α Ψ ζ) : P1hnInt X c V α Ψ ζ := by
  have h1 := p1hn10_geo (X' := X) (c' := c) (V' := V) (Ψ' := Ψ) haut (NodalSurface.Iso.refl X)
    (fun y => rfl) (fun y => ?_) h (StableMap.Iso.refl α)
  · have e : (StableMap.Iso.refl α).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun x => rfl) ζ
    rwa [e] at h1
  · exact (congrFun (NodalSurface.Iso.pullbackForm_of_eq_id (E := E2) (NodalSurface.Iso.refl X)
      (fun x => rfl) (fun x => ((p1MobAut (c x)).d (V x)).comp (Ψ x))) y).symm

end Gen

/-! ## 2. Two spheres and one sphere -/

section Shape

variable {d : ℝ} {α α' : StableMap omS2 3 3 d} (huniq : ∀ g g' : α.Iso α', g = g')
  {W W' : twoSpheres.S → S2} {DB DC : p1Conf3} {Φ Φ' : Form E2 twoSpheres}

include huniq in
/-- **Objects on two spheres**, with the domain map `D_B ⊔ D_C`. -/
theorem p1hn10_geo_two {c c' : twoSpheres.S → p1Conf3} {m m' : Fin 3 → S22} (hm : P1NMarkAdm m)
    (hm' : P1NMarkAdm m') (hB : p1Mob DB (pt 2) = pt 2) (hC : p1Mob DC (pt 2) = pt 2)
    (hmk : ∀ i, Sum.map (p1Mob DB) (p1Mob DC) (m' i) = m i)
    (hl : ∀ y, p1Mob (c' (Sum.inl y)) (W' (Sum.inl y)) =
      p1Mob (c (Sum.inl (p1Mob DB y))) (W (Sum.inl (p1Mob DB y))))
    (hr : ∀ y, p1Mob (c' (Sum.inr y)) (W' (Sum.inr y)) =
      p1Mob (c (Sum.inr (p1Mob DC y))) (W (Sum.inr (p1Mob DC y))))
    (hP : ∀ y : S2, Φ' (Sum.inl y) = p1bucRp 0 W Φ
      (p1hnAut (c (Sum.inl (p1Mob DB y))) (c' (Sum.inl y))) (p1bxMd DB) y)
    (hR : ∀ y : S2, Φ' (Sum.inr y) = p1bucRm 0 W Φ
      (p1hnAut (c (Sum.inr (p1Mob DC y))) (c' (Sum.inr y))) (p1bxMd DC) y)
    {ζ : Form E2 α.dom} (hζ : P1hnOut (p1NDomM m hm) c W α Φ ζ) (g : α.Iso α') :
    P1hnInt (p1NDomM m' hm') c' W' α' Φ' (g.symm.φ.pullbackForm ζ) := by
  let M := p1ccIsoTwo hm hm' hB hC (Function.Embedding.refl (Fin 3)) hmk
  let G : (p1NDomM _ hm').Iso (p1NDomM _ hm) := ⟨M.φ, M.holo, M.marked, M.nodes⟩
  have hG : G.φ = Diffeomorph.sumCongr (p1bxMd DB) (p1bxMd DC) := rfl
  refine p1hn10_geo huniq G ?_ ?_ hζ g
  · rintro (y | y)
    · exact hl y
    · exact hr y
  · rintro (y | y)
    · refine Eq.trans (p1hn10_dg (hl y) (L := Φ (Sum.inl (p1bxMd DB y)))
        (B := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd DB) y : E2 →L[ℝ] E2)) ?_) ?_
      · refine (hP y).trans ?_
        rw [p1buc7_Rp, p1buc6_Pm0 rfl]
        refine congrArg (fun T : E2 →L[ℝ] E2 =>
          ((p1hnAut (c (Sum.inl (p1Mob DB y))) (c' (Sum.inl y))).d _).comp T) ?_
        exact congrArg (fun A : E2 →L[ℝ] E2 => A.comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd DB) y : E2 →L[ℝ] E2)) (if_pos (Or.inl rfl))
      · refine Eq.trans ?_ (congrFun (p1bwt_pull_two G hG _) (Sum.inl y)).symm
        exact congrArg (fun B : E2 →L[ℝ] E2 =>
          (((p1MobAut (c (Sum.inl (p1Mob DB y)))).d (W (Sum.inl (p1Mob DB y)))).comp
            (Φ (Sum.inl (p1Mob DB y)))).comp B)
          (nodeProp24_mfderiv_sum_inl (p1bxMd DB) (p1bxMd DC) y).symm
    · refine Eq.trans (p1hn10_dg (hr y) (L := Φ (Sum.inr (p1bxMd DC y)))
        (B := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd DC) y : E2 →L[ℝ] E2)) ?_) ?_
      · refine (hR y).trans ?_
        rw [p1buc7_Rm, p1buc6_Mm0 rfl, p1buc6_Mf0 rfl]
        rfl
      · refine Eq.trans ?_ (congrFun (p1bwt_pull_two G hG _) (Sum.inr y)).symm
        exact congrArg (fun B : E2 →L[ℝ] E2 =>
          (((p1MobAut (c (Sum.inr (p1Mob DC y)))).d (W (Sum.inr (p1Mob DC y)))).comp
            (Φ (Sum.inr (p1Mob DC y)))).comp B)
          (nodeProp24_mfderiv_sum_inr (p1bxMd DB) (p1bxMd DC) y).symm

include huniq in
/-- **Objects on one sphere**, with the domain map `E` and any maps and forms. -/
theorem p1hn10_geo_one {c c' : S2 → p1Conf3} {V V' : S2 → S2} {E : p1Conf3} {Ψ Ψ' : Form E2 sphere3}
    {m m' : Fin 3 → S2} (hm : Injective m) (hm' : Injective m') (hmk : ∀ i, p1Mob E (m' i) = m i)
    (hV : ∀ y, p1Mob (c' y) (V' y) = p1Mob (c (p1Mob E y)) (V (p1Mob E y)))
    (hP : ∀ y : S2, Ψ' y = ((p1hnAut (c (p1Mob E y)) (c' y)).d (V (p1Mob E y))).comp
      (zwPull (p1bxMd E) Ψ y))
    {ζ : Form E2 α.dom} (hζ : P1hnOut (p1nmSph m hm) c V α Ψ ζ) (g : α.Iso α') :
    P1hnInt (p1nmSph m' hm') c' V' α' Ψ' (g.symm.φ.pullbackForm ζ) := by
  let G := p1tdSphIso (hu := hm') (hv := hm) (p1bxMd E) (p1bxMd_holo E) hmk
  refine p1hn10_geo huniq G hV (fun y => ?_) hζ g
  refine Eq.trans (p1hn10_dg (hV y) (L := Ψ (p1bxMd E y))
    (B := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd E) y : E2 →L[ℝ] E2)) (hP y)) ?_
  exact (congrFun (p1bwt_pull_one G rfl
    (fun x => ((p1MobAut (c x)).d (V x)).comp (Ψ x) : Form E2 sphere3)) y).symm

end Shape

/-! ## 3. The relation of the fibre maps -/

section Goal

variable {C : NTChart sphTree2 ntCentre2}

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **`P1hnGoal` for the glued forms**: with `Φ = (M F₁, K F₂)`, `W = exp(η)`, and the same over the
target. -/
theorem P1hnGoal.forms {gP gM : S2 → HolAutS2} {D Cd : S2D} {a a' : ℂ}
    {η η' : Section E2 twoSpheres} {w w' : (ntFib C) 0} (H : P1hnGoal C gP gM D Cd a a' η η' w w')
    (ha : ‖a‖ < 1 / 2) (ha' : ‖a'‖ < 1 / 2) {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    (hw : repC (F : Form E2 sphTree2.X) w.1) :
    ∃ F' : Form E2 twoSpheres, repC (F' : Form E2 sphTree2.X) w'.1 ∧
      (∀ z, p1bucPf a' (p1bxPre η') (p1bucOm η' F') z =
        p1hnRp a (p1bxPre η) (p1bucOm η F) gP D z) ∧
      (a' = 0 → ∀ z : S2, p1bucOm η' F' (Sum.inr z) =
        p1hnRm a (p1bxPre η) (p1bucOm η F) gM Cd z) := by
  obtain ⟨F', h1, h2, h3⟩ := H F hF hw
  have eP : ∀ z, p1hnOmP gP D a η F z = p1hnRp a (p1bxPre η) (p1bucOm η F) gP D z := fun z => by
    change ((gP z).d (p1bxMP a η (D z))).comp (zwPull D (p1bxWP a η F) z) = _
    rw [p1buc6_WP ha]; rfl
  have eM : ∀ z, p1hnOmM gM Cd a η F z = p1hnRm a (p1bxPre η) (p1bucOm η F) gM Cd z := fun z => by
    change ((gM z).d (p1bxMM a η (Cd z))).comp (zwPull Cd (p1bxWM a η F) z) = _
    rw [p1buc6_WM ha]; rfl
  refine ⟨F', h1, fun z => ?_, fun h z => ((h2 h).2 z).trans (eM z)⟩
  rw [← eP]
  by_cases h : a' = 0
  · exact (p1buc6_far (W := p1bxPre η') (Φ := p1bucOm η' F') (Or.inl h)).trans ((h2 h).1 z)
  · have hΛ := p1bx11_mem ha' h
    refine (congrFun (p1buc6_WP ha' η' F') z).symm.trans ?_
    rw [p1bxWP, dif_pos hΛ]
    exact congrFun (h3 hΛ) z

/-- **The change of target of the fibre maps, for the parameters `C_a` on the glued sphere**: the
two families `M_{c'}⁻¹ M_{c ∘ D}`, `M_{c'}⁻¹ M_{c ∘ D₂}` on the two spheres give
`M_{C'_{a'}(z)}⁻¹ M_{C_a(Dz)}`.  The hypotheses on `a`, `a'` are those of
`GWMemoir.p1he_hf_rel`. -/
theorem p1hn10_GP {A A' : P1hdTw twoSpheres} {ρ ρ' r : ℝ} (hA : P1hfFlat A ρ)
    (hA' : P1hfFlat A' ρ') {a a' : ℂ} (h0' : a' ≠ 0) (hh' : ‖a'‖ < 1 / 2)
    (h : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (h' : Real.exp (-Real.pi * glLength a') ≤ ρ') (hr : Real.exp (-Real.pi * glLength a') ≤ r)
    {D D₂ : S2 → S2}
    (hD : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → D y ≠ -pt 2 ∧ ‖nodeU_chart (D y)‖ ≤ ρ)
    (hD₂ : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → D₂ y ≠ -pt 2 ∧ ‖nodeU_chart (D₂ y)‖ ≤ ρ)
    (hc : ∀ y, D (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (D₂ y)) (y : S2) :
    p1hnGP a' (fun y => p1hnAut (A.c (Sum.inl (D y))) (A'.c (Sum.inl y)))
        (fun y => p1hnAut (A.c (Sum.inr (D₂ y))) (A'.c (Sum.inr y))) y =
      p1hnAut (p1hfC A a (D y)) (p1hfC A' a' y) := by
  have hβ := isCutoff_stdCutoff
  have hI : t4kI a' y = p1ng1Inv (nodeSa_c a') y := by
    rw [p1bx19_I ⟨h0', hh'⟩ y, sdnl_cZ_eq h0']
  set z : S2 := p1ng1Inv (nodeSa_c a') y with hz
  have hy : p1ng1Inv (nodeSa_c a') z = y := p1he_inv_inv a' y
  have hDy : D y = p1ng1Inv (nodeSa_c a) (D₂ z) := by rw [← hc, hy]
  have hs' : p1heSide stdCutoff a' y ↔ zyB a' y = 1 := by
    unfold p1heSide zyB t4kG
    by_cases h : y = -pt 2
    · simp [h]
    · rw [if_neg h]; exact ⟨fun k => k.resolve_left h, Or.inr⟩
  by_cases hs : p1heSide stdCutoff a' y
  · rw [p1hnGP_far (Or.inr (hs'.1 hs))]
    obtain ⟨z1, z2⟩ := p1he_side_disc hβ h' hs
    obtain ⟨z3, z4⟩ := p1he_side_disc hβ hr hs
    obtain ⟨d1, d2⟩ := hD₂ _ z3 z4
    have e1 : p1hfC A' a' y = A'.c (Sum.inl y) := p1hfC_main hA' h' (by
      have := p1he_inv_far (a := a') z1 z2
      rwa [p1he_inv_inv] at this)
    have e2 : p1hfC A a (D y) = A.c (Sum.inl (D y)) := p1hfC_main hA h (by
      rw [hDy]; exact p1he_inv_far d1 d2)
    rw [e1, e2]
  · have k : ¬ (a' = 0 ∨ zyB a' y = 1) := not_or.2 ⟨h0', fun e => hs (hs'.2 e)⟩
    rw [p1hnGP, if_neg k, hI]
    obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ h' hs
    obtain ⟨y3, y4⟩ := p1he_not_side_disc hβ hr hs
    obtain ⟨d1, d2⟩ := hD _ y3 y4
    have e1 : p1hfC A' a' y = A'.c (Sum.inr z) := by
      rw [p1hfC_ghost hA' y1 y2, p1he_theta]
    have e2 : p1hfC A a (D y) = A.c (Sum.inr (D₂ z)) := by
      rw [p1hfC_ghost hA d1 d2, p1he_theta, hDy, p1he_inv_inv]
    rw [e1, e2]

end Goal

section Twist

variable {C : NTChart sphTree2 ntCentre2} {d : ℝ} {α α' : StableMap omS2 3 3 d}
  (huniq : ∀ g g' : α.Iso α', g = g') {A A' : P1hdTw twoSpheres} {e f : p1Conf3} {a a' : ℂ}
  {η η' : Section E2 twoSpheres} {u u' : (ntFib C) 0}

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- The change of target on the first sphere, `M_{A'(y)}⁻¹ M_{A(M_e y)}`. -/
def p1hn10Gm (A A' : P1hdTw twoSpheres) (e : p1Conf3) (y : S2) : HolAutS2 :=
  p1hnAut (A.c (Sum.inl (p1Mob e y))) (A'.c (Sum.inl y))

/-- The change of target on the second sphere, `M_{A'(y)}⁻¹ M_{A(M_f y)}`. -/
def p1hn10Gg (A A' : P1hdTw twoSpheres) (f : p1Conf3) (y : S2) : HolAutS2 :=
  p1hnAut (A.c (Sum.inr (p1Mob f y))) (A'.c (Sum.inr y))

include huniq in
/-- **The pull-back of a represented form is represented, over `a = 0`.**  The maps of the objects
are `GWMemoir.p1hfMap0`; `u` represents a form `F` of the chart at `u₀`, and `ζ` is `dM_A` of its
image. -/
theorem p1hn10_goal_geo_zero (h0 : a = 0) (h0' : a' = 0) {m m' : Fin 3 → S22} (hm : P1NMarkAdm m)
    (hm' : P1NMarkAdm m') (he : p1Mob e (pt 2) = pt 2) (hf : p1Mob f (pt 2) = pt 2)
    (hmk : ∀ i, Sum.map (p1Mob e) (p1Mob f) (m' i) = m i)
    (hl : ∀ y, p1hfMap0 A' η' (Sum.inl y) = p1hfMap0 A η (Sum.inl (p1Mob e y)))
    (hr : ∀ y, p1hfMap0 A' η' (Sum.inr y) = p1hfMap0 A η (Sum.inr (p1Mob f y)))
    (H : P1hnGoal C (p1hnGP a' (p1hn10Gm A A' e) (p1hn10Gg A A' f))
      (p1hnGM a' (p1hn10Gm A A' e) (p1hn10Gg A A' f)) (p1bxMd e) (p1bxMd f) a a' η η' u u')
    {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    (hu : repC (F : Form E2 sphTree2.X) u.1) {ζ : Form E2 α.dom}
    (hζ : P1hnOut (p1NDomM m hm) A.c (p1bxPre η) α (p1bucOm η F) ζ) (g : α.Iso α') :
    ∃ F' : Form E2 twoSpheres, repC (F' : Form E2 sphTree2.X) u'.1 ∧
      P1hnInt (p1NDomM m' hm') A'.c (p1bxPre η') α' (p1bucOm η' F') (g.symm.φ.pullbackForm ζ) := by
  subst h0 h0'
  have z0 : ‖(0 : ℂ)‖ < 1 / 2 := by rw [norm_zero]; norm_num
  obtain ⟨F', r', hP, hR⟩ := H.forms z0 z0 hF hu
  refine ⟨F', r', p1hn10_geo_two huniq hm hm' he hf hmk hl hr (fun y => ?_) (fun y => ?_) hζ g⟩
  · have h : p1bucPf 0 (p1bxPre η') (p1bucOm η' F') y = p1bucRp 0 (p1bxPre η) (p1bucOm η F)
        (p1hnGP 0 (p1hn10Gm A A' e) (p1hn10Gg A A' f) y) (p1bxMd e) y := hP y
    rw [p1hnGP_far (Or.inl rfl)] at h
    exact (p1buc6_far (W := p1bxPre η') (Φ := p1bucOm η' F') (Or.inl rfl)).symm.trans h
  · have h : p1bucOm η' F' (Sum.inr y) = p1bucRm 0 (p1bxPre η) (p1bucOm η F)
        (p1hnGM 0 (p1hn10Gm A A' e) (p1hn10Gg A A' f) y) (p1bxMd f) y := hR rfl y
    rw [p1hnGM_far z0 (Or.inl rfl)] at h
    exact h

include huniq in
/-- **The pull-back of a represented form is represented, over `a ≠ 0`.**  The maps of the objects
are `GWMemoir.p1hfGl`. -/
theorem p1hn10_goal_geo_ne (h0 : a ≠ 0) (h0' : a' ≠ 0) (hh : ‖a‖ < 1 / 2) (hh' : ‖a'‖ < 1 / 2)
    {ρ ρ' r : ℝ} (hA : P1hfFlat A ρ) (hA' : P1hfFlat A' ρ')
    (h : Real.exp (-Real.pi * glLength a) ≤ ρ) (h' : Real.exp (-Real.pi * glLength a') ≤ ρ')
    (hr : Real.exp (-Real.pi * glLength a') ≤ r)
    (hD : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r →
      p1Mob e y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob e y)‖ ≤ ρ)
    (hD₂ : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r →
      p1Mob f y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob f y)‖ ≤ ρ)
    (hc : ∀ y, p1Mob e (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob f y))
    {m m' : Fin 3 → S2} (hm : Injective m) (hm' : Injective m') (hmk : ∀ i, p1Mob e (m' i) = m i)
    (hV : ∀ y, p1hfGl A' stdCutoff a' (p1bxPre η') y = p1hfGl A stdCutoff a (p1bxPre η) (p1Mob e y))
    (H : P1hnGoal C (p1hnGP a' (p1hn10Gm A A' e) (p1hn10Gg A A' f))
      (p1hnGM a' (p1hn10Gm A A' e) (p1hn10Gg A A' f)) (p1bxMd e) (p1bxMd f) a a' η η' u u')
    {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    (hu : repC (F : Form E2 sphTree2.X) u.1) {ζ : Form E2 α.dom}
    (hζ : P1hnOut (p1nmSph m hm) (p1hfC A a) (p1NGl stdCutoff a (p1bxPre η)) α
      (p1bucPf a (p1bxPre η) (p1bucOm η F)) ζ) (g : α.Iso α') :
    ∃ F' : Form E2 twoSpheres, repC (F' : Form E2 sphTree2.X) u'.1 ∧
      P1hnInt (p1nmSph m' hm') (p1hfC A' a') (p1NGl stdCutoff a' (p1bxPre η')) α'
        (p1bucPf a' (p1bxPre η') (p1bucOm η' F')) (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨F', r', hP, -⟩ := H.forms hh hh' hF hu
  refine ⟨F', r', p1hn10_geo_one huniq hm hm' hmk hV (fun y => ?_) hζ g⟩
  have h1 : p1bucPf a' (p1bxPre η') (p1bucOm η' F') y = p1bucRp a (p1bxPre η) (p1bucOm η F)
      (p1hnGP a' (p1hn10Gm A A' e) (p1hn10Gg A A' f) y) (p1bxMd e) y := hP y
  have e1 : p1hnGP a' (p1hn10Gm A A' e) (p1hn10Gg A A' f) y =
      p1hnAut (p1hfC A a (p1Mob e y)) (p1hfC A' a' y) :=
    p1hn10_GP hA hA' h0' hh' h h' hr hD hD₂ hc y
  rw [e1, p1buc7_Rp, p1buc6_Pm1 h0] at h1
  exact h1

end Twist

end GWMemoir
