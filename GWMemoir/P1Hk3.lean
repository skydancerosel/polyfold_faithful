import GWMemoir.P1Hk2
import GWMemoir.P1He14
import GWMemoir.P1NCa17

/-!
# The lift between two charts at twisted nodal centres near `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Proposition 3.39: the change of the good parametrizations near a map with one node, for two charts
with the twists `T` and `T'`.

A family `(a(s), x(s))` of points of the first model is given, with `a(s₀) = 0`, and a point `x₀'`
of the second model whose map is the one of `x(s₀)` up to Möbius maps `e`, `f` of the two spheres.
Then there are sc-smooth `a'(s)`, `X(s)`, with `X(s₀) = x₀'`, which give the same maps as
`(a(s), x(s))` up to domain maps.

* `p1hk3_inj_comp`: the derivative at the moved point is injective;
* **`P1hk3Lift`**: the lift with its data;
* **`p1hk3_lift`**: the lift exists.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The derivative at the moved point -/

/-- If `U' = U ∘ M_e` and `dU'(P)` is injective, then `dU(M_e P)` is injective. -/
theorem p1hk3_inj_comp {U U' : S2 → S2} {e : p1Conf3} {P Q : S2} (hPQ : p1Mob e P = Q)
    (hrel : ∀ y, U' y = U (p1Mob e y)) (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U' P)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U' P)) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U Q) := by
  subst hPQ
  have hi : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobInv e) (p1Mob e P) :=
    (contMDiff_p1MobInv_left e _).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob e) (p1MobInv e (p1Mob e P)) :=
    (contMDiff_p1Mob_left e _).mdifferentiableAt (by simp)
  have eU : U = U' ∘ p1MobInv e := funext fun y => by
    change U y = U' (p1MobInv e y); rw [hrel, p1Mob_p1MobInv]
  have hd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U' (p1MobInv e (p1Mob e P)) := by
    rw [p1MobInv_p1Mob]; exact hd
  have hinj' : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U' (p1MobInv e (p1Mob e P))) := by
    rw [p1MobInv_p1Mob]; exact hinj
  have i1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobInv e) (p1Mob e P)) := by
    have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) (p1Mob e P) hm hi
    have e1 : p1Mob e ∘ p1MobInv e = id := funext fun y => p1Mob_p1MobInv e y
    rw [e1, mfderiv_id] at h
    intro v v' hv
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L v) h
    have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L v') h
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob e) _) hv
  have hc := mfderiv_comp (I' := 𝓘(ℝ, E2)) (p1Mob e P) hd' hi
  rw [← eU] at hc
  have key := hinj'.comp i1
  intro v v' hv
  refine key ?_
  have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L v) hc
  have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L v') hc
  exact h1.symm.trans (hv.trans h2)

/-! ## 2. The lift -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- **A lift near `s₀` between two twisted nodal charts.**  `a'(s) = (P s).1` is the gluing
parameter and `X(s)` the section of the second chart; `D(s)`, `C(s)` are the domain maps of the main
and of the ghost sphere. -/
structure P1hk3Lift (T T' : P1hdTw twoSpheres) (β : ℝ → ℝ) {S : ScBanach} (V : Set (S 0)) (s₀ : S 0)
    (a : S 0 → ℂ) (x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0) (f : p1Conf3)
    (x₀' : (p1NEuSc hB δ h0 hmono hDB) 0) (a' : S 0 → ℂ)
    (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0) (D C : S 0 → p1Conf3) : Prop where
  isOpen : IsOpen V
  mem : s₀ ∈ V
  fst_smooth : IsScSmooth (F := ScBanach.const ℂ) V a'
  snd_smooth : IsScSmooth V X
  fst_base : a' s₀ = 0
  snd_base : X s₀ = x₀'
  zero : ∀ s ∈ V, a s = 0 ↔ a' s = 0
  D0 : ∀ s ∈ V, p1Mob (D s) (pt 0) = pt 0
  C0 : ∀ s ∈ V, p1Mob (C s) (pt 0) = p1Mob f (pt 0)
  C1 : ∀ s ∈ V, p1Mob (C s) (pt 1) = p1Mob f (pt 1)
  rel_zero : ∀ s ∈ V, a s = 0 → p1Mob (D s) (pt 2) = pt 2 ∧ p1Mob (C s) (pt 2) = pt 2 ∧
    (∀ y, p1hfMap0 T' (ηB (X s)) (Sum.inl y) = p1hfMap0 T (ηA (x s)) (Sum.inl (p1Mob (D s) y))) ∧
    ∀ y, p1hfMap0 T' (ηB (X s)) (Sum.inr y) = p1hfMap0 T (ηA (x s)) (Sum.inr (p1Mob (C s) y))
  rel_ne : ∀ s ∈ V, a s ≠ 0 →
    (∀ y, p1hfGl T' β (a' s) (p1NPre p1NLoc (ηB (X s))) y =
      p1hfGl T β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (D s) y)) ∧
    ∀ y, p1Mob (D s) (p1ng1Inv (nodeSa_c (a' s)) y) =
      p1ng1Inv (nodeSa_c (a s)) (p1Mob (C s) y)

set_option maxHeartbeats 1600000 in
-- the domain maps, the lift and the projection are combined
include hG hs1 hsB hδ0 hδ hW in
/-- **The lift between two twisted nodal charts near `a = 0`.** -/
theorem p1hk3_lift (T T' : P1hdTw twoSpheres) {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U)
    {s₀ : S 0} (hs₀ : s₀ ∈ U) {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth U x) (ha₀ : a s₀ = 0)
    (hadm₁ : ∀ s ∈ U, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {e f : p1Conf3} (he0 : p1Mob e (pt 0) = pt 0) (he2 : p1Mob e (pt 2) = pt 2)
    (hf2 : p1Mob f (pt 2) = pt 2)
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hrel : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inl y) =
      p1hfMap0 T (ηA (x s₀)) (Sum.inl (p1Mob e y)))
    (hrelg : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inr y) =
      p1hfMap0 T (ηA (x s₀)) (Sum.inr (p1Mob f y)))
    (hn : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀') (pt 1)))
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hx₀' : x₀' ∈ N₂) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (V : Set (S 0)) (a' : S 0 → ℂ) (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0)
      (D C : S 0 → p1Conf3), V ⊆ U ∧
      P1hk3Lift hA hD hB hDB T T' β V s₀ a x f x₀' a' X D C ∧
      ∀ s ∈ V, X s ∈ N₂ ∧ ‖a' s‖ < η₀ ∧ ‖a' s‖ < saA1 hGC ∧
        p1NProj hB δ h0 hmono hDB hGC hσD hβ (a' s) (X s) = X s := by
  have hCT := p1hf_smooth_inl T
  have hCT' := p1hf_smooth_inl T'
  have h12 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  -- the moved point
  set Q : S2 := p1Mob e (pt 1) with hQ
  have hQ2 : Q ≠ pt 2 := fun h => h12 (p1Mob_injective e (h.trans he2.symm))
  have hbase : p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) (x s₀) Q =
      p1Mob (T'.c (Sum.inl (pt 1))) (pt 1) :=
    (hrel (pt 1)).symm.trans (p1hk1U_sigma hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀')
  have hinjQ := p1hk3_inj_comp (e := e) (P := pt 1) (Q := Q)
    (U := p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) (x s₀)) rfl hrel
    (p1hk2_mdiff hB δ h0 hmono hDB hGC hsB hCT' x₀' h12) hn
  obtain ⟨O, w₁, hO, hx₀O, hw₁s, hw₁b, hw₁⟩ :=
    p1hk2_moved hA δ h0 hmono hD hG hs1 hCT hQ2 hbase hinjQ
  have hxc : ContinuousOn x U := hxs.isSc1.isSc0.continuousOn_base
  set U₁ : Set (S 0) := U ∩ x ⁻¹' O with hU₁
  have hU₁o : IsOpen U₁ := hxc.isOpen_inter_preimage hU hO
  have hs₁ : s₀ ∈ U₁ := ⟨hs₀, hx₀O⟩
  have hU₁d := p1nsi_isScDomain hU₁o
  have hw : IsScSmooth (F := ScBanach.const ℂ) U₁ fun s => w₁ (x s) :=
    IsScSmooth.comp hU₁d (p1nsi_isScDomain hO) hw₁s (hxs.of_subset hU₁d inter_subset_left)
      fun s hs => hs.2
  have hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U₁ fun s => ((1 : ℂ), w₁ (x s)) :=
    p1cc_sm_comp (f := fun v : ℂ => ((1 : ℂ), v)) (by fun_prop) hU₁o hw
  have hcs : IsScSmooth (F := ScBanach.const ℂ) U₁ fun _ => (1 : ℂ) :=
    p1cc_sm_comp (f := fun _ : ℂ => (1 : ℂ)) contDiff_const hU₁o hw
  have hU1 : p1ttU (1 : ℂ) = pt 0 := by
    rw [p1ttU_of one_ne_zero, one_div, inv_one, nodeSa_chi_symm_one]
  -- the domain maps
  obtain ⟨V₂, P, c', hV₂, Hd⟩ := p1nc1_dom hU₁o hs₁ (has.of_subset hU₁d inter_subset_left) hcs hws
    (fun _ _ => one_ne_zero) ha₀ (fun h => by
      have h' : p1Mob e (pt 0) = p1Mob e (pt 1) := by
        rw [he0, ← hU1, ← hQ, ← hw₁b]; exact congrArg p1ttU h
      exact absurd (pt_injective (p1Mob_injective e h')) (by decide)) (e := e) (f := f)
    one_ne_zero he2 (he0.trans hU1.symm) hw₁b.symm (by rw [nodeSa_chi_symm_one, he0]) hf2 hf
  have hc' : ∀ s ∈ V₂, c' s = 1 := fun s hs => by
    have h1 := Hd.scale hs (pt 0)
    rw [Hd.B0 s hs, p1nc1Sc_pt0 (Hd.c_ne s hs), nodeSa_chi_symm_one] at h1
    have h2 := p1Mob_injective _ (h1.trans ((Hd.A0 s hs).trans hU1).symm)
    rw [p1nc1Sc_pt0 (Hd.c'_ne s hs), ← nodeSa_chi_symm_one] at h2
    have h3 := congrArg nodeU_chart h2
    rwa [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h3
  have hDA : ∀ s ∈ V₂, ∀ y, p1tcD (P s) y = p1Mob (p1ncDA (P s) 1 (c' s)) y := fun s hs y => by
    have h1 := Hd.scale hs y
    rw [hc' s hs, p1nc1Sc_one] at h1
    rw [hc' s hs]
    exact ((p1nc1Sc_one _).symm.trans h1.symm)
  have hP₀ : P s₀ = ((0 : ℂ), (P s₀).2) := Prod.ext Hd.P_zero rfl
  have hD₀ : ∀ y, p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp ((0 : ℂ), (P s₀).2)) y = p1Mob e y :=
      fun y => by
    rw [← hP₀]; exact (hDA s₀ Hd.mem y).trans (Hd.DA_base y)
  have hC₀ : ∀ y, p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm ((0 : ℂ), (P s₀).2)) y = p1Mob f y :=
      fun y => by
    rw [← hP₀]; exact Hd.DC_base y
  have hV₂d := p1nsi_isScDomain Hd.isOpen
  have hV₂U : V₂ ⊆ U := hV₂.trans inter_subset_left
  -- the lift
  obtain ⟨V₃, hV₃o, hs₃, hV₃, X, hX, hX0, -, HX⟩ := p1he_lift_hf hA hD hG hs1 hB hDB hGC hσD hsB
    hδ0 hδ hW hβ T T' (p1tc1_coef (P s₀).2) Hd.isOpen (has.of_subset hV₂d hV₂U)
    (hxs.of_subset hV₂d hV₂U) Hd.P_smooth Hd.P_B Hd.zero Hd.mem hP₀
    (fun s hs => by
      have h1 : p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (pt 1) = p1ttU (w₁ (x s)) :=
        (hDA s hs (pt 1)).trans (Hd.A1 s hs)
      rw [h1]
      exact hw₁ (x s) (hV₂ hs).2)
    (fun s hs => hadm₁ s (hV₂U hs)) hN₂o hadm₂ hx₀'
    (fun y => (hrel y).trans (congrArg (fun z => p1hfMap0 T (ηA (x s₀)) (Sum.inl z)) (hD₀ y).symm))
    (fun y => (hrelg y).trans (congrArg (fun z => p1hfMap0 T (ηA (x s₀)) (Sum.inr z)) (hC₀ y).symm))
    (lt_min hη₀ (saA1_pos hGC))
  have hV₃d := p1nsi_isScDomain hV₃o
  -- the projection
  have hP1 : IsScSmooth (F := ScBanach.const ℂ) V₃ fun s => (P s).1 :=
    p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hV₃o (Hd.P_smooth.of_subset hV₃d hV₃)
  set X' : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0 := fun s =>
    p1NProj hB δ h0 hmono hDB hGC hσD hβ (P s).1 (X s) with hX'
  have hlt : ∀ s ∈ V₃, ‖(P s).1‖ < saA1 hGC := fun s hs =>
    (HX s hs).2.1.trans_le (min_le_right _ _)
  have hX's : IsScSmooth V₃ X' := p1ng1_proj_comp hB hDB hGC hσD hδ0 hβ hV₃d hP1 hX hlt
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hB δ h0 hmono hDB hGC hσD hβ _
  have hX'0 : X' s₀ = x₀' := (hX'z s₀ Hd.P_zero).trans hX0
  have hX'c : ContinuousOn X' V₃ := hX's.isSc1.isSc0.continuousOn_base
  set V₅ : Set (S 0) := V₃ ∩ X' ⁻¹' N₂ with hV₅
  have hV₅o : IsOpen V₅ := hX'c.isOpen_inter_preimage hV₃o hN₂o
  have hs₅ : s₀ ∈ V₅ := ⟨hs₃, (congrArg (· ∈ N₂) hX'0).mpr hx₀'⟩
  have hV₅d := p1nsi_isScDomain hV₅o
  refine ⟨V₅, fun s => (P s).1, X', fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s),
    fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s), fun s hs => hV₂U (hV₃ hs.1), ?_, fun s hs =>
      ⟨hs.2, (HX s hs.1).2.1.trans_le (min_le_left _ _), hlt s hs.1,
        congrArg (fun L => L (X s)) (p1NProj_idem hB δ h0 hmono hDB hGC hσD hβ (hlt s hs.1))⟩⟩
  exact
    { isOpen := hV₅o
      mem := hs₅
      fst_smooth := hP1.of_subset hV₅d inter_subset_left
      snd_smooth := hX's.of_subset hV₅d inter_subset_left
      fst_base := Hd.P_zero
      snd_base := hX'0
      zero := fun s hs => Hd.zero s (hV₃ hs.1)
      D0 := fun s hs => Hd.B0 s (hV₃ hs.1)
      C0 := fun s hs => Hd.C0 s (hV₃ hs.1)
      C1 := fun s hs => Hd.C1 s (hV₃ hs.1)
      rel_zero := fun s hs h => by
        obtain ⟨-, -, -, -, r, -⟩ := HX s hs.1
        have hPz := (Hd.zero s (hV₃ hs.1)).1 h
        refine ⟨p1tt_cf_zero_at hPz, ?_, fun y => ?_, fun y => ?_⟩
        · rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hPz
        · rw [hX'z s hPz]; exact (r h y).1
        · rw [hX'z s hPz]; exact (r h y).2
      rel_ne := fun s hs h => by
        obtain ⟨m1, -, -, -, -, r⟩ := HX s hs.1
        have ha' : (P s).1 ≠ 0 := fun h' => h ((Hd.zero s (hV₃ hs.1)).2 h')
        obtain ⟨ζ, hζ⟩ := hadm₂ _ m1
        obtain ⟨ζ', hζ'⟩ := hadm₂ _ hs.2
        refine ⟨fun y => Eq.trans ?_ ((r h).1 y), (r h).2⟩
        exact congrArg (p1Mob (p1hfC T' (P s).1 y)) (p1inw_gl_proj hB δ h0 hmono hDB hGC hσD hβ hsB
          ha' (hlt s hs.1) (X s) hζ hζ' y) }

end Lift

end GWMemoir
