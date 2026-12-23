import GWMemoir.P1Hv2
import GWMemoir.P1CCa21

/-!
# The lift near two nodes between two twisted charts on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73), for two
twisted charts at the chain `A – B – C` near points over `a₁ = a₂ = 0`.

* `P1hvTw`: the relation of two pairs `(a, u)`, `(a', u')` for the twists `A`, `A'`: the domain maps
  `D_A`, `D_B`, `D_C`, `E` are compatible with the gluing identifications, keep the marked points
  and identify the twisted glued maps, for each of the four types;
* `P1hvTw.proj`: the relation passes to the splicing projection of `u'`;
* **`p1hv3_exists_lift`**: let `U'_{x₀'} = U_{x₀} ∘ (M_e ⊔ id ⊔ id)` over `a = 0` for the twisted
  maps.  Near `(0, x₀)` there is an sc-smooth map `F(a, x) = (a', x')` into the splicing core,
  `F(0, x₀) = (0, x₀')`, such that `(a, x)` and `F(a, x)` are related in the sense of `P1hvTw`; here
  `|x₀|, |x₀'| < ρ` with a bound `ρ` which does not depend on the twists.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-! ## 1. The relation -/

/-- **The relation of two points of two twisted charts on the chain**, with the domain maps
`M_{e_A}`, `M_{e_B}`, `M_{e_C}` on the three spheres and `M_{e_E}` on the glued sphere which
contains `B`. -/
structure P1hvTw (β : ℝ → ℝ) (A A' : P1hdTw chain3.X) (eA eB eC eE : p1Conf3) (a a' : ℂ × ℂ)
    (u u' : chain3.X.S → S2) : Prop where
  z₁ : a'.1 = 0 ↔ a.1 = 0
  z₂ : a'.2 = 0 ↔ a.2 = 0
  compat : ∀ y, p1Mob eE (gwIso_R y) = gwIso_R (p1Mob eB y)
  markE : p1Mob eE (pt 0) = pt 0
  markC : p1Mob eC (pt 0) = pt 0 ∧ p1Mob eC (pt 1) = pt 1
  fixA : a.1 = 0 → p1Mob eA (pt 2) = pt 2
  idB : a.1 = 0 → ∀ y, p1Mob eB y = y
  fixE : a.2 = 0 → p1Mob eE (pt 2) = pt 2
  idC : a.2 = 0 → ∀ y, p1Mob eC y = y
  conj : a.2 ≠ 0 → ∀ z, p1Mob eE (p1ng1Inv (nodeSa_c a'.2) z) =
    p1ng1Inv (nodeSa_c a.2) (p1Mob eC z)
  mapA : a.1 = 0 → ∀ y, A'.act u' (NTSph.comp chain3.k 0 y) =
    A.act u (NTSph.comp chain3.k 0 (p1Mob eA y))
  mapB : a.1 = 0 → a.2 = 0 → ∀ y, A'.act u' (NTSph.comp chain3.k 1 y) =
    A.act u (NTSph.comp chain3.k 1 y)
  mapC : a.2 = 0 → ∀ y, A'.act u' (NTSph.comp chain3.k 2 y) =
    A.act u (NTSph.comp chain3.k 2 y)
  map10 : a.1 ≠ 0 → a.2 = 0 → ∀ w, p1hhMap10 A' β a'.1 u' (Sum.inl w) =
    p1hhMap10 A β a.1 u (Sum.inl (p1Mob eE w))
  map01 : a.1 = 0 → a.2 ≠ 0 → ∀ w, p1hhMap01 A' β a'.2 u' (Sum.inr w) =
    p1hhMap01 A β a.2 u (Sum.inr (p1Mob eB w))
  map11 : a.1 ≠ 0 → a.2 ≠ 0 → ∀ w, p1hhMap11 A' β a'.1 a'.2 u' w =
    p1hhMap11 A β a.1 a.2 u (p1Mob eE w)

section Proj

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β)

include h1 in
/-- **The relation passes to the splicing projection.** -/
theorem P1hvTw.proj {A A' : P1hdTw chain3.X} {eA eB eC eE : p1Conf3} {a a' : ℂ × ℂ}
    {u : chain3.X.S → S2} {x' : (ntEuSc C) 0}
    (H : P1hvTw β A A' eA eB eC eE a a' u (p1ccUx x')) (ha' : ‖a'‖ < ntSpA1 C) :
    P1hvTw β A A' eA eB eC eE a a' u (p1ccUx (ntProj C hβ (p1ccrPar a') x')) where
  z₁ := H.z₁
  z₂ := H.z₂
  compat := H.compat
  markE := H.markE
  markC := H.markC
  fixA := H.fixA
  idB := H.idB
  fixE := H.fixE
  idC := H.idC
  conj := H.conj
  mapA h y := by
    refine Eq.trans ?_ (H.mapA h y)
    rw [p1hv1_act, p1hv1_act]
    congr 1
    rw [p1ccUx_A, p1ccUx_A]
    congr 2
    refine p1ij_off C h1 hβ a' x' fun j hj hy => ?_
    rcases p1ij_node_cases C h1 j with rfl | rfl
    · exact hj (H.z₁.2 h)
    · rcases p1ij_mem_caps1 C h1 hy with h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
  mapB h h' y := by
    have e : a' = 0 := Prod.ext (H.z₁.2 h) (H.z₂.2 h')
    rw [e, map_zero, ntProj_zero]
    exact H.mapB h h' y
  mapC h y := by
    refine Eq.trans ?_ (H.mapC h y)
    rw [p1hv1_act, p1hv1_act, p1ccUx_gh _ (by decide), p1ccUx_gh _ (by decide),
      p1ij_offC C h1 hβ a' x' (Or.inl (H.z₂.2 h))]
  map10 h h' w := (congrArg (p1Mob (p1hhC10 A' a'.1 (Sum.inl w)))
    (p1ij_gl10_proj C h1 hβ ha' (fun e => h (H.z₁.1 e)) x' (H.z₂.2 h') (Sum.inl w))).trans
      (H.map10 h h' w)
  map01 h h' w := (congrArg (p1Mob (p1hhC01 A' a'.2 (Sum.inr w)))
    (p1cc_gl01_proj C h1 hβ ha' (H.z₁.2 h) (fun e => h' (H.z₂.1 e)) x' (gwIso_R w))).trans
      (H.map01 h h' w)
  map11 h h' w := (congrArg (p1Mob (p1hhC11 A' a'.1 a'.2 w))
    (p1ij_gl11_proj C h1 hβ ha' (fun e => h (H.z₁.1 e)) x' (fun e => h' (H.z₂.1 e)) w)).trans
      (H.map11 h h' w)

end Proj

/-! ## 2. The lift -/

section Lift

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

local notation "UA" => p1hk1U (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The relation of two points over `a₁ = a₂ = 0`**: the twisted maps are equal up to a Möbius map
`M_e` of `A` which fixes the node. -/
structure P1hvRel0 (A A' : P1hdTw chain3.X) (e : p1Conf3) (u u' : chain3.X.S → S2) : Prop where
  fix : p1Mob e (pt 2) = pt 2
  relA : ∀ y, A'.act u' (NTSph.comp chain3.k 0 y) = A.act u (NTSph.comp chain3.k 0 (p1Mob e y))
  relB : ∀ y, A'.act u' (NTSph.comp chain3.k 1 y) = A.act u (NTSph.comp chain3.k 1 y)
  relC : ∀ y, A'.act u' (NTSph.comp chain3.k 2 y) = A.act u (NTSph.comp chain3.k 2 y)

set_option maxHeartbeats 4000000 in
-- the moved points, the parameters, the target maps and the discs at the nodes are assembled
include hσ hs1 in
/-- **The lift near a point over `a₁ = a₂ = 0`** between two twisted charts. -/
theorem p1hv3_exists_lift {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ ρ > 0, ∀ (A A' : P1hdTw chain3.X) {x₀ x₀' : (ntEuSc C) 0} {e : p1Conf3}, ‖x₀‖ < ρ →
      ‖x₀'‖ < ρ → P1hvRel0 A A' e (p1ccUx x₀) (p1ccUx x₀') →
      (∀ q : S2, q = pt 0 ∨ q = pt 1 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (UA (p1hhCmp A' 0) (p1ccOA hσ 0 x₀')) q)) →
      ∀ {r' s' : ℝ}, ‖x₀'‖ < r' → 0 < s' →
      ∃ (W : Set (ET 0)) (F : ET 0 → ET 0), IsOpen W ∧ ((0 : ℂ × ℂ), x₀) ∈ W ∧
        IsScSmooth (E := ET) (F := ET) W F ∧ F ((0 : ℂ × ℂ), x₀) = (0, x₀') ∧
        ∀ z ∈ W, F z ∈ p1cuO C hβ r' ∧ ‖(F z).1‖ < s' ∧ ∃ eA eB eC eE : p1Conf3,
          P1hvTw β A A' eA eB eC eE z.1 (F z).1 (p1ccUx z.2) (p1ccUx (F z).2) := by
  obtain ⟨ρ₁, hρ₁, hcore⟩ := p1he_cccore (Q := ℂ × p1ccPar) hσ hs1 hW hβ
  refine ⟨ρ₁, hρ₁, fun A A' {x₀ x₀' e} hx₀ hx₀' hrel hinj {r' s'} hr' hs' => ?_⟩
  set z₀ : ET 0 := ((0 : ℂ × ℂ), x₀) with hz₀
  have hu := isScDomain_univ (parDom (ℂ × ℂ) (ntEuSc C))
  have hasm : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ)) univ
      fun z => z.1 := ((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth hu
  have hxsm : IsScSmooth (E := ET) (F := ntEuSc C) univ
      fun z => z.2 := ((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth hu
  -- the moved points
  obtain ⟨Uw, w, hUw, hxUw, hws, hwne, hwD0, hwD1, hwm⟩ := p1hv2_moved hσ hs1
    (p1hhCmp_smooth A 0) (c' := p1hhCmp A' 0) hrel.fix (fun y => hrel.relA y) hinj
  set U₀ : Set (ET 0) := (fun z : ET 0 => z.2) ⁻¹' (Uw ∩ {v | ‖v‖ < ρ₁}) with hU₀
  have hU₀o : IsOpen U₀ :=
    (hUw.inter (isOpen_lt continuous_norm continuous_const)).preimage continuous_snd
  have hz₀U : z₀ ∈ U₀ := ⟨hxUw, hx₀⟩
  have hU₀d : IsScDomain ET U₀ := p1nsi_isScDomain hU₀o
  have has₀ : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ)) U₀ fun z => z.1 :=
    hasm.of_subset hU₀d (subset_univ _)
  have hxs₀ : IsScSmooth (E := ET) (F := ntEuSc C) U₀ fun z => z.2 :=
    hxsm.of_subset hU₀d (subset_univ _)
  have hwx : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ)) U₀ fun z => w z.2 :=
    IsScSmooth.comp hU₀d (p1nsi_isScDomain hUw) hws hxs₀ fun s hs => hs.1
  -- the parameters
  obtain ⟨K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, H⟩ :=
    p1cc_exists_nd (AB := p1ccAB (w x₀).1 (w x₀).2) (p1ccAB_ne hwne)
  set AB := p1ccAB (w x₀).1 (w x₀).2 with hAB
  have hzs : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ × ℂ × ℂ)) U₀
      fun z => (z.1.1, z.1.2, (w z.2).1, (w z.2).2) := by
    have e1 := p1cc_sm_comp (S := ET) (f := fun v : ℂ × ℂ => (v.1, v.2, (0 : ℂ), (0 : ℂ)))
      (by fun_prop) hU₀o has₀
    have e2 := p1cc_sm_comp (S := ET) (f := fun v : ℂ × ℂ => ((0 : ℂ), (0 : ℂ), v.1, v.2))
      (by fun_prop) hU₀o hwx
    refine IsScSmooth.congr hU₀d (fun s _ => ?_) (e1.add hU₀d e2)
    change (s.1.1 + 0, s.1.2 + 0, 0 + (w s.2).1, 0 + (w s.2).2) = _
    simp only [add_zero, zero_add]
  obtain ⟨V₁, q, hV₁o, hs₀V₁, hV₁U, hqs, hq₀, hqN⟩ := p1cc_along (S := ET) hwne H hU₀o hzs hz₀U rfl
  have hV₁d : IsScDomain ET V₁ := p1nsi_isScDomain hV₁o
  have hqc : ContinuousOn q V₁ := (hqs 0).continuousOn_base
  have hsol := fun s hs => (hqN s hs).2
  have hN₀ : q z₀ ∈ N := (hqN z₀ hs₀V₁).1
  have hq1 : (q z₀).1 = 0 := by rw [hq₀]
  have hq2 : (q z₀).2.1 = 0 := by rw [hq₀]
  -- the domain maps
  set cA := p1ttCf K1 K2 Dp with hcA
  set cB := p1ttCg K1 K2 Dm with hcB
  set cC : ℂ × p1ccPar → p1Conf3 := fun κ => p1ttCg L1 L2 Em (p1ccSw κ) with hcC
  set cE : ℂ × p1ccPar → p1Conf3 := fun κ => p1ttCf L1 L2 Ep (p1ccSw κ) with hcE
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families H.co1.k1_smooth H.co1.k2_smooth H.co1.dp_smooth
    H.co1.dm_smooth
  obtain ⟨hΛo', hcf', hcg'⟩ := p1tt_families H.co2.k1_smooth H.co2.k2_smooth H.co2.dp_smooth
    H.co2.dm_smooth
  have hsw : ∀ κ, ContMDiffAt 𝓘(ℝ, ℂ × p1ccPar) 𝓘(ℝ, ℂ × p1ccPar) ∞ p1ccSw κ := fun κ =>
    p1ccSw_contDiff.contMDiff.contMDiffAt
  set Λ₀ : Set (ℂ × p1ccPar) := p1ttLa K1 K2 ∩ p1ccSw ⁻¹' p1ttLa L1 L2 with hΛ₀
  have hΛ₀o : IsOpen Λ₀ := hΛo.inter (hΛo'.preimage p1ccSw_contDiff.continuous)
  have hcCs : ∀ κ ∈ Λ₀, ContMDiffAt 𝓘(ℝ, ℂ × p1ccPar) p1I3 ∞ cC κ :=
    fun κ hκ => ContMDiffAt.comp κ (hcg' _ hκ.2) (hsw κ)
  have hcEs : ∀ κ ∈ Λ₀, ContMDiffAt 𝓘(ℝ, ℂ × p1ccPar) p1I3 ∞ cE κ :=
    fun κ hκ => ContMDiffAt.comp κ (hcf' _ hκ.2) (hsw κ)
  have hκ₀ : q z₀ ∈ Λ₀ := ⟨H.la1 _ hN₀, H.la2 _ hN₀⟩
  have hB0 : ∀ y, p1Mob (cB (q z₀)) y = y := H.base_B hN₀ hq1
  have hC0 : ∀ y, p1Mob (cC (q z₀)) y = y :=
    H.base_C hN₀ (by rw [hq1, sdnl_cZ_zero, zero_mul])
  have hE0 : ∀ y, p1Mob (cE (q z₀)) y = y := H.base_B' hN₀ hq1
  have hA2 : p1Mob (cA (q z₀)) (pt 2) = pt 2 := p1tt_cf_zero_at hq1
  -- the domain map on `A` at the centre
  have hDA0 : ∀ y, p1Mob (cA (q z₀)) y = p1Mob e y := by
    obtain ⟨m0, m1⟩ := H.marks hN₀ (hqN z₀ hs₀V₁).2
    refine congrFun (p1tt_mob_ext fun i => ?_)
    fin_cases i
    · exact m0.trans hwD0.symm
    · exact m1.trans hwD1.symm
    · exact hA2.trans hrel.fix.symm
  -- the target maps
  obtain ⟨c₁, nA, nB⟩ := p1hh_node0 A
  obtain ⟨c₂, nB₂, nC⟩ := p1hh_node1 A
  obtain ⟨c₁', nA', nB'⟩ := p1hh_node0 A'
  obtain ⟨c₂', nB₂', nC'⟩ := p1hh_node1 A'
  have hfl : ∀ {p : S2 → Prop}, (∀ᶠ y in 𝓝 (pt 2 : S2), p (rotS ntFlip y)) →
      ∀ᶠ y in 𝓝 (-pt 2 : S2), p y := fun {p} h => by
    have h2 := gwIso_R.continuous.tendsto (-pt 2 : S2)
    rw [gwIso_R_neg_pt2] at h2
    filter_upwards [h2.eventually h] with y hy
    rwa [← p1cg_R_eq_flip, gwIso_R_R] at hy
  obtain ⟨Λ, -, hκΛ, HG⟩ := p1he_ccNear_hdG (p1hhCmp_smooth A 0) (p1hhCmp_smooth A 1)
    (p1hhCmp_smooth A 2) (p1hhCmp_smooth A' 0) (p1hhCmp_smooth A' 1) (p1hhCmp_smooth A' 2)
    nA nB (hfl (p := fun y => p1hhCmp A 1 y = c₂) nB₂) nC nA' nB'
    (hfl (p := fun y => p1hhCmp A' 1 y = c₂') nB₂') nC' hΛ₀o (dA := cA) (dB := cB) (dC := cC)
    (fun κ hκ => hcf _ hκ.1) (fun κ hκ => hcg _ hκ.1) hcCs hκ₀ hA2 (hB0 _) (hB0 _) (hC0 _)
  -- the marked points along the lift
  have hmark : ∀ s ∈ V₁, p1hdG (p1hhCmp A 0) (p1hhCmp A' 0) cA (q s) (pt 0)
        (p1ccUx s.2 (NTSph.comp chain3.k 0 (p1Mob (cA (q s)) (pt 0)))) = pt 0 ∧
      p1hdG (p1hhCmp A 0) (p1hhCmp A' 0) cA (q s) (pt 1)
        (p1ccUx s.2 (NTSph.comp chain3.k 0 (p1Mob (cA (q s)) (pt 1)))) = pt 1 := fun s hs => by
    obtain ⟨m0, m1⟩ := H.marks (hqN s hs).1 (hqN s hs).2
    obtain ⟨n0, n1⟩ := hwm s.2 (hV₁U hs).1
    refine ⟨(p1he_hdG_iff.2 ?_).symm, (p1he_hdG_iff.2 ?_).symm⟩
    · rw [hcA, m0]; exact n0.symm
    · rw [hcA, m1]; exact n1.symm
  -- the core
  obtain ⟨V, hVo, h0V, hVV, X, hXs, hX0, -, -, hXV⟩ := hcore HG H (S := ET) (U := V₁) hV₁o
    (a := fun z => z.1) (has₀.of_subset hV₁d hV₁U) (x := fun z => z.2)
    (hxs₀.of_subset hV₁d hV₁U) (fun s hs => (hV₁U hs).2) (q := q) hqs (fun s hs => (hqN s hs).1)
    (fun s hs => (hsol s hs).b1) (fun s hs => (hsol s hs).b2) (fun s hs => (hsol s hs).zero1.symm)
    (fun s hs => (hsol s hs).zero2.symm) (l := q) hqs (fun s hs => (hmark s hs).1)
    (fun s hs => (hmark s hs).2) (s₀ := z₀) hs₀V₁ hq₀ hκΛ (x₀' := x₀') hx₀'
    (fun y => p1he_hdG_iff.2 (by
      have h := hrel.relA y
      rw [← hDA0] at h
      exact h))
    (fun y => p1he_hdG_iff.2 (by
      rw [hB0]; exact hrel.relB y))
    (fun y => p1he_hdG_iff.2 (by
      rw [hC0]; exact hrel.relC y))
  have hVd : IsScDomain ET V := p1nsi_isScDomain hVo
  -- the discs at the nodes
  obtain ⟨ρ, hT⟩ := p1hh_exists_flat A
  obtain ⟨ρ', hT'⟩ := p1hh_exists_flat A'
  obtain ⟨N₁, hN₁, h₁, r₁, hr₁, G₁⟩ := p1he_exists_radius (hcf _ hκ₀.1) hA2 hT.pos
  obtain ⟨N₂, hN₂, h₂, r₂, hr₂, G₂⟩ := p1he_exists_radius (hcg _ hκ₀.1) (hB0 _) hT.pos
  obtain ⟨N₃, hN₃, h₃, r₃, hr₃, G₃⟩ := p1he_exists_radius (hcCs _ hκ₀) (hC0 _) hT.pos
  obtain ⟨N₄, hN₄, h₄, r₄, hr₄, G₄⟩ := p1he_exists_radius (hcEs _ hκ₀) (hE0 _) hT.pos
  set rr : ℝ := min (min r₁ r₂) (min r₃ r₄) with hrr
  have hrr0 : 0 < rr := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  have hrr1 : rr ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr2 : rr ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrr3 : rr ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hrr4 : rr ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hT.pos
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hT'.pos hrr0)
  -- the smaller domain
  have hqV : ContinuousOn q V := hqc.mono hVV
  have hacV : ContinuousOn (fun z => ((q z).1, (q z).2.1)) V :=
    hqV.fst.prodMk hqV.snd.fst
  set b' : ℝ := min (min (ntSpA1 C) (p1cuRho C)) (min s' (min e₂ (1 / 2))) with hb'
  have hb'0 : 0 < b' := lt_min (lt_min (ntSpA1_pos C) (p1cuRho_pos C))
    (lt_min hs' (lt_min he₂ (by norm_num)))
  set V₂ : Set (ET 0) := (V ∩ (fun z => ((q z).1, (q z).2.1)) ⁻¹' {a | ‖a‖ < b'}) ∩
    ((V ∩ q ⁻¹' ((N₁ ∩ N₂) ∩ (N₃ ∩ N₄))) ∩ {z : ET 0 | ‖z.1‖ < min e₁ (1 / 2)}) with hV₂
  have hV₂o : IsOpen V₂ :=
    (hacV.isOpen_inter_preimage hVo (isOpen_lt continuous_norm continuous_const)).inter
      ((hqV.isOpen_inter_preimage hVo ((hN₁.inter hN₂).inter (hN₃.inter hN₄))).inter
        (isOpen_lt continuous_fst.norm continuous_const))
  have hV₂V : V₂ ⊆ V := fun z hz => hz.1.1
  have hV₂d : IsScDomain ET V₂ := p1nsi_isScDomain hV₂o
  have hz₀V₂ : z₀ ∈ V₂ := by
    refine ⟨⟨h0V, ?_⟩, ⟨h0V, ⟨h₁, h₂⟩, h₃, h₄⟩, ?_⟩
    · change ‖((q z₀).1, (q z₀).2.1)‖ < b'
      rw [hq₀]
      change ‖(0 : ℂ × ℂ)‖ < b'
      rwa [norm_zero]
    · change ‖(0 : ℂ × ℂ)‖ < _
      rw [norm_zero]; exact lt_min he₁ (by norm_num)
  have hFs := p1ccPrj_smooth (S := ET) C hβ hV₂o (hqs.of_subset hV₂d (hV₂V.trans hVV))
    (hXs.of_subset hV₂d hV₂V)
    fun z hz => (lt_of_lt_of_le hz.1.2 ((min_le_left _ _).trans (min_le_left _ _)))
  have hFc : ContinuousOn (fun z => p1ccPrj C hβ (q z) (X z)) V₂ := (hFs 0).continuousOn_base
  have h0 : p1ccPrj C hβ (q z₀) (X z₀) = (0, x₀') := by
    rw [hq₀, hX0]
    refine Prod.ext rfl ?_
    change ntProj C hβ (p1ccrPar (0 : ℂ × ℂ)) x₀' = x₀'
    rw [map_zero, ntProj_zero]
  have hWo : IsOpen (V₂ ∩ (fun z => p1ccPrj C hβ (q z) (X z)) ⁻¹' {v | ‖v.2‖ < r'}) :=
    hFc.isOpen_inter_preimage hV₂o (isOpen_lt continuous_snd.norm continuous_const)
  refine ⟨_, fun z => p1ccPrj C hβ (q z) (X z), hWo, ⟨hz₀V₂, ?_⟩,
    hFs.of_subset (p1nsi_isScDomain hWo) inter_subset_left, h0, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · change ‖(p1ccPrj C hβ (q z₀) (X z₀)).2‖ < r'
    rw [h0]; exact hr'
  · have hz1 : ‖((q z).1, (q z).2.1)‖ < ntSpA1 C :=
      lt_of_lt_of_le hz.1.1.2 ((min_le_left _ _).trans (min_le_left _ _))
    exact (p1cuO_mem_iff C hβ).2 ⟨hz1,
      DFunLike.congr_fun (ntProj_idem C hβ (p1ci_norm_par C hz1)) (X z), hz.2,
      lt_of_lt_of_le hz.1.1.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  · exact lt_of_lt_of_le hz.1.1.2 ((min_le_right _ _).trans (min_le_left _ _))
  · obtain ⟨⟨⟨hzV, hza⟩, ⟨-, ⟨n1, n2⟩, n3, n4⟩, hza1⟩, -⟩ := hz
    obtain ⟨-, cz1, cz2, R⟩ := hXV z hzV
    have hN := (hqN z (hVV hzV)).1
    have z1 : (q z).1 = 0 ↔ z.1.1 = 0 := (hsol z (hVV hzV)).zero1
    have z2 : (q z).2.1 = 0 ↔ z.1.2 = 0 := (hsol z (hVV hzV)).zero2
    have hconj₂ : z.1.2 ≠ 0 → ∀ y, p1Mob (cE (q z)) (p1ng1Inv (nodeSa_c (q z).2.1) y) =
        p1ng1Inv (nodeSa_c z.1.2) (p1Mob (cC (q z)) y) := fun h =>
      p1tt_conj (H.la2 _ hN) (fun e => h (z2.1 e)) h cz2
    have HD : P1hvDom (p1Mob (cA (q z))) (p1Mob (cB (q z))) (p1Mob (cC (q z)))
        (p1Mob (cE (q z))) z.1 ((q z).1, (q z).2.1) ρ rr :=
      { compat := H.compat hN
        conj₁ := fun h => p1tt_conj (H.la1 _ hN) (fun e => h (z1.1 e)) h cz1
        conj₂ := hconj₂
        dA := fun y hy hyr => G₁ _ n1 y hy (hyr.trans hrr1)
        dB := fun y hy hyr => G₂ _ n2 y hy (hyr.trans hrr2)
        dC := fun y hy hyr => G₃ _ n3 y hy (hyr.trans hrr3)
        dE := fun y hy hyr => G₄ _ n4 y hy (hyr.trans hrr4) }
    have n₁ : ‖z.1.1‖ < min e₁ (1 / 2) := (norm_fst_le z.1).trans_lt hza1
    have n₂ : ‖z.1.2‖ < min e₁ (1 / 2) := (norm_snd_le z.1).trans_lt hza1
    have hbe : b' ≤ min e₂ (1 / 2) := (min_le_right _ _).trans (min_le_right _ _)
    have n₁' : ‖(q z).1‖ < min e₂ (1 / 2) :=
      ((norm_fst_le ((q z).1, (q z).2.1)).trans_lt hza).trans_le hbe
    have n₂' : ‖(q z).2.1‖ < min e₂ (1 / 2) :=
      ((norm_snd_le ((q z).1, (q z).2.1)).trans_lt hza).trans_le hbe
    have t : ∀ c : ℂ, c ≠ 0 → ‖c‖ < min e₁ (1 / 2) → Real.exp (-Real.pi * glLength c) ≤ ρ :=
      fun c hc h => E₁ c hc (h.trans_le (min_le_left _ _))
    have t' : ∀ c : ℂ, c ≠ 0 → ‖c‖ < min e₂ (1 / 2) →
        Real.exp (-Real.pi * glLength c) ≤ min ρ' rr :=
      fun c hc h => E₂ c hc (h.trans_le (min_le_left _ _))
    have m1 : z.1.1 ≠ 0 → (q z).1 ≠ 0 := fun h e => h (z1.1 e)
    have m2 : z.1.2 ≠ 0 → (q z).2.1 ≠ 0 := fun h e => h (z2.1 e)
    have hT0 : P1hvTw β A A' (cA (q z)) (cB (q z)) (cC (q z)) (cE (q z)) z.1
        ((q z).1, (q z).2.1) (p1ccUx z.2) (p1ccUx (X z)) :=
      { z₁ := z1
        z₂ := z2
        compat := H.compat hN
        markE := H.mark_E hN
        markC := H.mark_C hN
        fixA := fun h => p1tt_cf_zero_at (z1.2 h)
        idB := fun h => H.base_B hN (z1.2 h)
        fixE := fun h => p1tt_cf_zero_at (κ := p1ccSw (q z)) (z2.2 h)
        idC := fun h => H.base_C hN (by rw [z2.2 h, sdnl_cZ_zero, mul_zero])
        conj := hconj₂
        mapA := fun h => p1hv1_A R h
        mapB := fun h h' y => by
          have e := p1hv1_B R h h' y
          rwa [H.base_B hN (z1.2 h)] at e
        mapC := fun h y => by
          have e := p1hv1_C R h y
          rwa [H.base_C hN (by rw [z2.2 h, sdnl_cZ_zero, mul_zero])] at e
        map10 := fun h h' => (p1hv1_map10 hβ hT hT' HD R h h' (t _ h n₁)
          ((t' _ (m1 h) n₁').trans (min_le_left _ _))
          ((t' _ (m1 h) n₁').trans (min_le_right _ _))).1
        map01 := fun h h' => (p1hv1_map01 hβ hT hT' HD R h h' (t _ h' n₂)
          ((t' _ (m2 h') n₂').trans (min_le_left _ _))
          ((t' _ (m2 h') n₂').trans (min_le_right _ _))).2
        map11 := fun h h' => p1hv1_map11 hβ hT hT' HD R h h' (t _ h n₁)
          ((t' _ (m1 h) n₁').trans (min_le_left _ _))
          ((t' _ (m1 h) n₁').trans (min_le_right _ _)) (t _ h' n₂)
          ((t' _ (m2 h') n₂').trans (min_le_left _ _))
          ((t' _ (m2 h') n₂').trans (min_le_right _ _))
          (p1hf_norm_c_lt_one h (n₁.trans_le (min_le_right _ _))).le
          (p1hf_norm_c_lt_one (m1 h) (n₁'.trans_le (min_le_right _ _))).le }
    exact ⟨_, _, _, _, hT0.proj C hs1 hβ
      (lt_of_lt_of_le hza ((min_le_left _ _).trans (min_le_left _ _)))⟩

end Lift

end GWMemoir
