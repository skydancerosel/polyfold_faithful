import GWMemoir.P1Kj13
import GWMemoir.P1Hn14
import GWMemoir.P1Hv3

/-!
# The transition between two families of glued maps on the chain, with fixed domain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Lemmas
3.14–3.17, for the chain `A – B – C` with the two gluing parameters `a = (a₁, a₂)`.

* `p1kjcMid`: the map on the pair of spheres of the second node: `(u_B, u_C)` for `a₁ = 0`, the
  glueing at the first node and `u_C` for `a₁ ≠ 0`; `p1kjcGm`: the target map on its first sphere;
* `P1kjcRel`: `u'` is obtained from `u` by the target maps `G_A`, `G_B`, `G_C` over `a`; `P1kjcSame`:
  the maps `u`, `u'` agree over `a`; the algebra of these relations;
* `p1kjc_dom_id`: the domain maps of the chain with the parameters `A = 1`, `B = 0` are the identity;
* **`p1kjc_lift`**: smooth families `G_A`, `G_B`, `G_C`, which are one map near each node, and a
  smooth point `b` give an sc-smooth `X(a, x)` near `(0, x₀)` with `U_{X(a, x)}` obtained from
  `U_{x + b}` by the target maps over `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-! ## 1. The relation over the two gluing parameters -/

section Rel

/-- **The map on the pair of spheres of the second node** over the first gluing parameter. -/
def p1kjcMid (β : ℝ → ℝ) (u : chain3.X.S → S2) (a₁ : ℂ) : twoSpheres.S → S2 :=
  open Classical in if a₁ = 0 then p1cgW2 u else p1cgGl10 u β a₁

/-- The function on the first sphere of the second node given by functions on `A` and `B`, over the
first gluing parameter. -/
def p1kjcGm {X : Type} (β : ℝ → ℝ) (a₁ : ℂ) (GA GB : S2 → X) (y : S2) : X :=
  open Classical in
  if a₁ = 0 then GB (gwIso_R y)
  else if p1heSide β a₁ (p1cgSc a₁ y) then GA (p1cgSc a₁ y) else GB (gwIso_R y)

/-- **`u'` is obtained from `u` by the target maps** over the gluing parameters `a = (a₁, a₂)`. -/
def P1kjcRel (β : ℝ → ℝ) (a : ℂ × ℂ) (GA GB GC : S2 → S2 → S2) (u u' : chain3.X.S → S2) : Prop :=
  (a.1 = 0 → ∀ y, p1cgCmp u' 0 y = GA y (p1cgCmp u 0 y)) ∧
  P1kjRel β a.2 (p1kjcGm β a.1 GA GB) GC (p1kjcMid β u a.1) (p1kjcMid β u' a.1)

/-- The maps `u`, `u'` agree over the gluing parameters. -/
def P1kjcSame (β : ℝ → ℝ) (a : ℂ × ℂ) (u u' : chain3.X.S → S2) : Prop :=
  (a.1 = 0 → p1cgCmp u 0 = p1cgCmp u' 0) ∧ P1kjSame β a.2 (p1kjcMid β u a.1) (p1kjcMid β u' a.1)

/-- The map `u` is `r`-close to `c` over the gluing parameters. -/
def P1kjcClose (β : ℝ → ℝ) (c : chain3.X.S → S2) (r : ℝ) (a : ℂ × ℂ) (u : chain3.X.S → S2) : Prop :=
  (a.1 = 0 → ∀ y, dist (p1cgCmp u 0 y) (p1cgCmp c 0 y) < r) ∧
  P1kjClose β (Sum.elim (p1kjcGm β a.1 (p1cgCmp c 0) (p1cgCmp c 1)) (p1cgCmp c 2)) r a.2
    (p1kjcMid β u a.1)

variable {β : ℝ → ℝ} {a : ℂ × ℂ} {u u' u₁ u₁' c : chain3.X.S → S2}
  {GA GB GC HA HB HC : S2 → S2 → S2} {r : ℝ}

lemma p1kjcMid_zero (h : a.1 = 0) : p1kjcMid β u a.1 = p1cgW2 u := if_pos h

lemma p1kjcMid_ne (h : a.1 ≠ 0) : p1kjcMid β u a.1 = p1cgGl10 u β a.1 := if_neg h

lemma P1kjcSame.symm (h : P1kjcSame β a u u') : P1kjcSame β a u' u :=
  ⟨fun e => (h.1 e).symm, P1kjSame.symm h.2⟩

lemma P1kjcSame.trans (h : P1kjcSame β a u u') (h' : P1kjcSame β a u' u₁) : P1kjcSame β a u u₁ :=
  ⟨fun e => (h.1 e).trans (h'.1 e), P1kjSame.trans h.2 h'.2⟩

lemma P1kjcRel.congr (h : P1kjcRel β a GA GB GC u u') (h₁ : P1kjcSame β a u u₁)
    (h₂ : P1kjcSame β a u' u₁') : P1kjcRel β a GA GB GC u₁ u₁' :=
  ⟨fun e => by rw [← h₁.1 e, ← h₂.1 e]; exact h.1 e, P1kjRel.congr h.2 h₁.2 h₂.2⟩

/-- Two maps with the same image under the target maps agree. -/
lemma P1kjcRel.unique (h : P1kjcRel β a GA GB GC u u') (h' : P1kjcRel β a GA GB GC u u₁) :
    P1kjcSame β a u' u₁ :=
  ⟨fun e => funext fun y => (h.1 e y).trans (h'.1 e y).symm, P1kjRel.unique h.2 h'.2⟩

/-- **The inverse relation**, for families which are inverse to each other near `c`. -/
lemma P1kjcRel.inv (h : P1kjcRel β a GA GB GC u u') (hc : P1kjcClose β c r a u)
    (hA : ∀ y z, dist z (p1cgCmp c 0 y) < r → HA y (GA y z) = z)
    (hB : ∀ y z, dist z (p1cgCmp c 1 y) < r → HB y (GB y z) = z)
    (hC : ∀ y z, dist z (p1cgCmp c 2 y) < r → HC y (GC y z) = z) :
    P1kjcRel β a HA HB HC u' u := by
  refine ⟨fun e y => ?_, P1kjRel.inv h.2 hc.2 (fun y z => ?_) hC⟩
  · rw [h.1 e, hA _ _ (hc.1 e y)]
  · rw [Sum.elim_inl]
    unfold p1kjcGm
    split_ifs
    · exact hB _ z
    · exact hA _ z
    · exact hB _ z

/-- **The relation `P1heCcRel` with the identity as domain maps.** -/
theorem p1kjc_rel_of (h : P1heCcRel β GA GB GC id id id id a a u u') :
    P1kjcRel β a GA GB GC u u' := by
  refine ⟨fun e y => h.A e y, fun e y => ⟨?_, ?_⟩, fun e y => ?_⟩
  · by_cases h₁ : a.1 = 0
    · rw [p1kjcMid_zero h₁, p1kjcMid_zero h₁, p1kjcGm, if_pos h₁]
      have k := h.B h₁ e (gwIso_R y)
      change u' (NTSph.comp chain3.k 1 (rotS ntFlip y)) =
        GB (gwIso_R y) (u (NTSph.comp chain3.k 1 (rotS ntFlip y)))
      rw [← p1cg_R_eq_flip]
      exact k
    · rw [p1kjcMid_ne h₁, p1kjcMid_ne h₁, p1kjcGm, if_neg h₁]
      split_ifs with hs
      · exact h.AB_main h₁ e y hs
      · exact h.AB_ghost h₁ e y hs
  · by_cases h₁ : a.1 = 0
    · rw [p1kjcMid_zero h₁, p1kjcMid_zero h₁]; exact h.C e y
    · rw [p1kjcMid_ne h₁, p1kjcMid_ne h₁]; exact h.C e y
  · by_cases h₁ : a.1 = 0
    · rw [p1kjcMid_zero h₁, p1kjcMid_zero h₁, p1kjcGm, if_pos h₁]
      exact ⟨h.BC_main h₁ e y, h.BC_ghost h₁ e y⟩
    · rw [p1kjcMid_ne h₁, p1kjcMid_ne h₁, p1kjcGm, if_neg h₁]
      refine ⟨fun hs => ?_, h.ABC_C h₁ e y⟩
      split_ifs with hs'
      · exact h.ABC_A h₁ e y hs'
      · exact h.ABC_B h₁ e y hs' hs

end Rel

/-! ## 2. The parameters with the identity as domain maps -/

section Dom

variable {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}

/-- The parameters `(a₁, a₂, 1, 0)`. -/
def p1kjcq (a : ℂ × ℂ) : ℂ × p1ccPar := (a.1, a.2, 1, 0)

lemma p1kjc_mob_id {c : p1Conf3} (hc : ∀ z : ℂ, p1Mob c (nodeU_chart.symm z) = nodeU_chart.symm z) :
    p1Mob c = id := by
  have h3 : p1Mob c = p1Mob p1Std := p1tt_mob_ext fun i => by
    rw [p1Mob_std, ← nodeSa_chi_symm_chi (pt_ne_neg i), hc]
  rw [h3]; exact funext fun y => p1Mob_std y

lemma p1kjc_coef (a : ℂ × ℂ) : p1ccQp1 (p1kjcq a) = 1 ∧ p1ccQm1 mI kI (p1kjcq a) = 1 ∧
    p1ccQp2 mI kI (p1ccSw (p1kjcq a)) = 1 ∧ p1ccQm2 kI (p1ccSw (p1kjcq a)) = 1 ∧
    p1ccK11 mI kI (p1kjcq a) = 0 ∧ p1ccK12 (p1kjcq a) = 0 ∧
    p1ccK21 mI kI (p1ccSw (p1kjcq a)) = 0 ∧ p1ccK22 (p1ccSw (p1kjcq a)) = 0 := by
  simp [p1ccQp1, p1ccQm1, p1ccQp2, p1ccQm2, p1ccK11, p1ccK12, p1ccK21, p1ccK22, p1ccU, p1ccS, p1ccE,
    p1ccSw, p1kjcq]

/-- The gluing parameters are unchanged. -/
lemma p1kjc_B (a : ℂ × ℂ) : p1ccB p1ccQp1 (p1ccQm1 mI kI) (p1kjcq a) = a.1 ∧
    p1ccB (p1ccQp2 mI kI) (p1ccQm2 kI) (p1ccSw (p1kjcq a)) = a.2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := p1kjc_coef a
  constructor
  · rw [p1ccB, h1, h2, mul_one, p1pm_one]; rfl
  · rw [p1ccB, h3, h4, mul_one, p1pm_one]; rfl

/-- **The domain maps are the identity.** -/
theorem p1kjc_dom_id (H : P1ccNd ((1 : ℂ), (0 : ℂ)) K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N)
    {a : ℂ × ℂ} (ha : p1kjcq a ∈ N) :
    p1Mob (p1ttCf K1 K2 Dp (p1kjcq a)) = id ∧ p1Mob (p1ttCg K1 K2 Dm (p1kjcq a)) = id ∧
    p1Mob (p1ttCg L1 L2 Em (p1ccSw (p1kjcq a))) = id ∧
    p1Mob (p1ttCf L1 L2 Ep (p1ccSw (p1kjcq a))) = id := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := p1kjc_coef a
  have k1 := (H.k1 _ ha).trans h5
  have k2 := (H.k2 _ ha).trans h6
  have l1 := (H.l1 _ ha).trans h7
  have l2 := (H.l2 _ ha).trans h8
  refine ⟨p1kjc_mob_id fun z => ?_, p1kjc_mob_id fun z => ?_, p1kjc_mob_id fun z => ?_,
    p1kjc_mob_id fun z => ?_⟩
  · rw [p1tt_cf_chi (H.la1 _ ha) (by rw [k2]; simp), H.dp _ ha, h1, k1, k2]; simp
  · rw [p1tt_cg_chi (H.la1 _ ha) (by rw [k1]; simp), H.dm _ ha, h2, k1, k2]; simp
  · rw [p1tt_cg_chi (H.la2 _ ha) (by rw [l1]; simp), H.em _ ha, h4, l1, l2]; simp
  · rw [p1tt_cf_chi (H.la2 _ ha) (by rw [l2]; simp), H.ep _ ha, h3, l1, l2]; simp

end Dom

/-! ## 3. The lift -/

section Lift

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The families of target maps on the chain**: smooth, one map near the first and one map near
the second node, and preserving the slice points of `A`. -/
structure P1kjcFam (g₁ g₂ : S2 → S2) (GA GB GC : S2 → S2 → S2) : Prop where
  A_smooth : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => GA p.1 p.2
  B_smooth : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => GB p.1 p.2
  C_smooth : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => GC p.1 p.2
  near_A : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, GA y w = g₁ w
  near_B : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, GB y w = g₁ w
  near_B' : ∀ᶠ y in 𝓝 (-pt 2 : S2), ∀ w, GB y w = g₂ w
  near_C : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, GC y w = g₂ w
  pt0 : GA (pt 0) (pt 0) = pt 0
  pt1 : GA (pt 1) (pt 1) = pt 1

lemma P1kjcFam.near {g₁ g₂ : S2 → S2} {GA GB GC : S2 → S2 → S2} (h : P1kjcFam g₁ g₂ GA GB GC) :
    P1heCcNear (Q := ℝ) g₁ g₂ (fun _ => GA) (fun _ => GB) (fun _ => GC) univ where
  g₁_smooth := by
    have e : g₁ = fun w => GA (pt 2) w := funext fun w => (h.near_A.self_of_nhds w).symm
    rw [e]; exact h.A_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  g₂_smooth := by
    have e : g₂ = fun w => GC (pt 2) w := funext fun w => (h.near_C.self_of_nhds w).symm
    rw [e]; exact h.C_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  isOpen := isOpen_univ
  A_smooth κ _ y w := (h.A_smooth (y, w)).comp (κ, y, w)
    (f := fun q : ℝ × S2 × S2 => q.2) contMDiffAt_snd
  B_smooth κ _ y w := (h.B_smooth (y, w)).comp (κ, y, w)
    (f := fun q : ℝ × S2 × S2 => q.2) contMDiffAt_snd
  C_smooth κ _ y w := (h.C_smooth (y, w)).comp (κ, y, w)
    (f := fun q : ℝ × S2 × S2 => q.2) contMDiffAt_snd
  near₁ := by
    filter_upwards [h.near_A, h.near_B] with y a1 a2 _ _ w using ⟨a1 w, a2 w⟩
  near₂ := by
    have h2 := gwIso_R.continuous.tendsto (pt 2 : S2)
    rw [gwIso_R_pt2] at h2
    filter_upwards [h2.eventually h.near_B', h.near_C] with y a1 a2 _ _ w using ⟨a1 w, a2 w⟩

include hσ in
/-- The maps `U_x` are the identity at the slice points of `A`. -/
lemma p1kjc_Ux_pt (x : (ntEuSc C) 0) : p1ccUx x (NTSph.comp chain3.k 0 (pt 0)) = pt 0 ∧
    p1ccUx x (NTSph.comp chain3.k 0 (pt 1)) = pt 1 := by
  obtain ⟨e, hσ⟩ := hσ
  have h : ∀ l : Fin 2, ntocEta C x (ntSig3 l) = 0 := fun l => by
    have k := (ntocEta_spec C x).2.2.2 (Fin.cast e.symm l)
    rw [hσ] at k
    exact k
  constructor
  · have k : ntocEta C x (NTSph.comp chain3.k 0 (pt 0)) = 0 := h 0
    rw [p1ccUx_A, k]; exact p1NLoc.ex_zero _
  · have k : ntocEta C x (NTSph.comp chain3.k 0 (pt 1)) = 0 := h 1
    rw [p1ccUx_A, k]; exact p1NLoc.ex_zero _

/-- `η_{x + x'} = η_x + η_{x'}`. -/
lemma p1kjc_eta_add (x x' : (ntEuSc C) 0) : ntocEta C (x + x') = ntocEta C x + ntocEta C x' := by
  have h := ntocEta_spec C (x + x')
  have h1 := ntocEta_spec C x
  have h2 := ntocEta_spec C x'
  exact p1n_rep_unique C.δ C.h0 C.hmono ntCentre3.contMDiff_fold.continuous C.ntAtlas h.1 h.2.2.1
    (h1.1.add h2.1) (h1.2.2.1.add h2.2.2.1)

set_option maxHeartbeats 1000000 in
-- the statement of the core has many arguments
include hσ hs1 in
/-- **The lift near `a = 0`** on the chain, for target maps depending on the point, with the
translation `b`. -/
theorem p1kjc_lift {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ ρ > 0, ∀ {g₁ g₂ : S2 → S2} {GA GB GC : S2 → S2 → S2}, P1kjcFam g₁ g₂ GA GB GC →
      ∀ {b : (ntEuSc C) 0}, b ∈ (ntEuSc C).smooth → ∀ {x₀ x₀' : (ntEuSc C) 0}, ‖x₀ + b‖ < ρ →
      ‖x₀'‖ < ρ →
      (∀ y, p1cgCmp (p1ccUx x₀') 0 y = GA y (p1cgCmp (p1ccUx (x₀ + b)) 0 y)) →
      (∀ y, p1cgCmp (p1ccUx x₀') 1 y = GB y (p1cgCmp (p1ccUx (x₀ + b)) 1 y)) →
      (∀ y, p1cgCmp (p1ccUx x₀') 2 y = GC y (p1cgCmp (p1ccUx (x₀ + b)) 2 y)) →
      ∃ (V : Set (ET 0)) (X : ET 0 → (ntEuSc C) 0), IsOpen V ∧ ((0 : ℂ × ℂ), x₀) ∈ V ∧
        IsScSmooth V X ∧ X ((0 : ℂ × ℂ), x₀) = x₀' ∧
        ∀ s ∈ V, P1heCcRel β GA GB GC id id id id s.1 s.1 (p1ccUx (s.2 + b)) (p1ccUx (X s)) := by
  obtain ⟨ρ, hρ, hcore⟩ := p1he_cccore (Q := ℝ) hσ hs1 hW hβ
  refine ⟨ρ, hρ, fun {g₁ g₂ GA GB GC} HG {b} hb {x₀ x₀'} hx₀ hx₀' rA rB rC => ?_⟩
  obtain ⟨K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, H⟩ :=
    p1cc_exists_nd (AB := ((1 : ℂ), (0 : ℂ))) one_ne_zero
  have hqd : ContDiff ℝ ∞ p1kjcq := by unfold p1kjcq; fun_prop
  set U : Set (ET 0) := {s | ‖s.2 + b‖ < ρ} ∩ {s | p1kjcq s.1 ∈ N} with hU
  have hUo : IsOpen U :=
    (isOpen_lt ((continuous_snd.add continuous_const).norm) continuous_const).inter
      (H.isOpen.preimage (hqd.continuous.comp continuous_fst))
  have hUd := p1nsi_isScDomain hUo
  have ha : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U fun s : ET 0 => s.1 :=
    (ScBanach.prodFstOp (ScBanach.const (ℂ × ℂ)) (ntEuSc C)).isScSmooth hUd
  have hx : IsScSmooth (F := ntEuSc C) U fun s : ET 0 => s.2 + b :=
    ((ScBanach.prodSndOp (ScBanach.const (ℂ × ℂ)) (ntEuSc C)).isScSmooth hUd).add hUd
      (p1kj_const hUo hb)
  have hq : IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) U fun s : ET 0 => p1kjcq s.1 :=
    p1cc_sm_comp hqd hUo ha
  have hl : IsScSmooth (F := ScBanach.const ℝ) U fun _ : ET 0 => (0 : ℝ) :=
    p1cc_sm_comp (f := fun _ : ℂ × ℂ => (0 : ℝ)) contDiff_const hUo ha
  have hd := fun s (hs : s ∈ U) => p1kjc_dom_id H hs.2
  have q0 : p1kjcq (0 : ℂ × ℂ) = ((0 : ℂ), ((0 : ℂ), ((1 : ℂ), (0 : ℂ)))) := rfl
  have h0U : ((0 : ℂ × ℂ), x₀) ∈ U := ⟨hx₀, by
    change p1kjcq (0 : ℂ × ℂ) ∈ N
    rw [q0]; exact H.mem⟩
  obtain ⟨V, hVo, h0V, hVU, X, hX, hX0, -, -, hV⟩ := hcore HG.near H (S := ET) hUo ha hx
    (fun s hs => hs.1) hq (fun s hs => hs.2) (fun s _ => (p1kjc_B s.1).1)
    (fun s _ => (p1kjc_B s.1).2) (fun s _ => Iff.rfl) (fun s _ => Iff.rfl) hl
    (fun s hs => by
      rw [(hd s hs).1, id, (p1kjc_Ux_pt hσ _).1, HG.pt0])
    (fun s hs => by
      rw [(hd s hs).1, id, (p1kjc_Ux_pt hσ _).2, HG.pt1])
    (s₀ := ((0 : ℂ × ℂ), x₀)) h0U q0 (mem_univ _) (x₀' := x₀') hx₀'
    (fun y => by rw [(hd _ h0U).1]; exact rA y) rB rC
  refine ⟨V, X, hVo, h0V, hX, hX0, fun s hs => ?_⟩
  obtain ⟨-, -, -, h⟩ := hV s hs
  obtain ⟨e1, e2, e3, e4⟩ := hd s (hVU hs)
  rw [e1, e2, e3, e4] at h
  exact h

end Lift

end GWMemoir
