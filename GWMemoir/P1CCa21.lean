import GWMemoir.P1CCa20

/-!
# The transition between two corner charts near a point with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

For two corner charts on one chart `C` of the chain, with triples `κ`, `κ'`, near a point over
`a₁ = a₂ = 0`:

* `P1ccRadF`: a radius function for `p1cc_exists_loc`;
* `P1ccAmb`: the data of the transition: `P1ccLoc` along the coordinates `(a, x)` of the source,
  and an open set on which the map `(a, x) ↦ (a', π_{a'} X)` is sc-smooth with values in the target
  set; **`p1cc_exists_amb`**: they exist;
* **`P1ccAmb.rel`**, **`P1ccAmb.iso`**: the relation of the maps, and the isomorphism of the
  objects;
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-! ## 1. The data of the transition -/

/-- **`R` is a radius function for the transitions near `a₁ = a₂ = 0`**: the conclusion of
`GWMemoir.p1cc_exists_loc`. -/
def P1ccRadF (C : NTChart chain3 ntCentre3) (β : ℝ → ℝ) (R : p1Conf3 → ℝ) : Prop :=
  (∀ κ, 0 < R κ) ∧ ∀ (κ κ' : p1Conf3) (x₀ x₀' : (ntEuSc C) 0) (D : HolAutS2),
      ‖x₀‖ < R κ → ‖x₀'‖ < R κ' → P1ccRel0 C κ κ' x₀ x₀' D →
      ∀ {S : ScBanach} {U : Set (S 0)}, IsOpen U → ∀ {a : S 0 → ℂ × ℂ},
        IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U a → ∀ {x : S 0 → (ntEuSc C) 0},
        IsScSmooth U x → ∀ {s₀ : S 0}, s₀ ∈ U → a s₀ = 0 → x s₀ = x₀ →
      ∃ AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X, V ⊆ U ∧
        P1ccLoc β κ κ' D a x s₀ x₀' AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X

/-- **The transition near a point `z₀` over `a₁ = a₂ = 0`**, in the coordinates
`z = ((a₁, a₂), x)` of the source: the parameters `q(z)` and the section `X(z)` of `P1ccLoc`, and
an open set `W` on which `(a, x) ↦ (a', π_{a'} X)` is sc-smooth with values in the target set. -/
structure P1ccAmb (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) (κ κ' : p1Conf3)
    (r' : ℝ) (D : HolAutS2) (z₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0) (x₀' : (ntEuSc C) 0)
    (AB : ℂ × ℂ) (K1 K2 Dp Dm : ℂ × p1ccPar → ℂ) (M : ℝ) (Vw : Set p1ccPar)
    (L1 L2 Ep Em : ℂ × p1ccPar → ℂ) (M' : ℝ) (Vw' : Set p1ccPar) (N : Set (ℂ × p1ccPar))
    (V : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)) (w : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × ℂ)
    (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × p1ccPar)
    (X : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntEuSc C) 0)
    (W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)) : Prop where
  loc : P1ccLoc (S := parDom (ℂ × ℂ) (ntEuSc C)) β κ κ' D (fun z => z.1) (fun z => z.2) z₀ x₀'
    AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X
  isOpen : IsOpen W
  mem : z₀ ∈ W
  sub : W ⊆ V
  smooth : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := parDom (ℂ × ℂ) (ntEuSc C)) W
    fun z => p1ccPrj C hβ (q z) (X z)
  mem_O : ∀ z ∈ W, p1ccPrj C hβ (q z) (X z) ∈ p1cuO C hβ r'
  zero : p1ccPrj C hβ (q z₀) (X z₀) = (0, x₀')

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hs1 : ∀ j, C.A.s0 j = 1)
  {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The transition data exist**, for points below the radii `R(κ)`, `R(κ')`. -/
theorem p1cc_exists_amb {R : p1Conf3 → ℝ} (hR : P1ccRadF C β R) {κ κ' : p1Conf3} {r' : ℝ}
    {D : HolAutS2} {z₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0} {x₀' : (ntEuSc C) 0} (hz : z₀.1 = 0)
    (hx : ‖z₀.2‖ < R κ) (hx' : ‖x₀'‖ < R κ') (hr' : ‖x₀'‖ < r')
    (hrel : P1ccRel0 C κ κ' z₀.2 x₀' D) :
    ∃ AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X W,
      P1ccAmb C hβ κ κ' r' D z₀ x₀' AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X W := by
  have hu := isScDomain_univ (parDom (ℂ × ℂ) (ntEuSc C))
  have ha : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × ℂ)) univ
      fun z => z.1 := ((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth hu
  have hxs : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) univ
      fun z => z.2 := ((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth hu
  obtain ⟨AB, K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, V, w, q, X, -, L⟩ :=
    hR.2 κ κ' z₀.2 x₀' D hx hx' hrel (S := parDom (ℂ × ℂ) (ntEuSc C)) isOpen_univ ha hxs
      (mem_univ z₀) hz rfl
  have hqc : ContinuousOn q V := (L.q_smooth 0).continuousOn_base
  have hac : ContinuousOn (fun z => ((q z).1, (q z).2.1)) V :=
    hqc.fst.prodMk hqc.snd.fst
  set V₁ := V ∩ (fun z => ((q z).1, (q z).2.1)) ⁻¹'
    {a | ‖a‖ < min (ntSpA1 C) (p1cuRho C)} with hV₁
  have hV₁o : IsOpen V₁ := hac.isOpen_inter_preimage L.isOpen
    (isOpen_lt continuous_norm continuous_const)
  have hV₁d := p1nsi_isScDomain hV₁o
  have hF := p1ccPrj_smooth C hβ hV₁o (L.q_smooth.of_subset hV₁d inter_subset_left)
    (L.X_smooth.of_subset hV₁d inter_subset_left)
    fun z hz => (lt_of_lt_of_le hz.2 (min_le_left _ _))
  have hFc : ContinuousOn (fun z => p1ccPrj C hβ (q z) (X z)) V₁ := (hF 0).continuousOn_base
  have h0 : p1ccPrj C hβ (q z₀) (X z₀) = (0, x₀') := by
    rw [L.q_zero, L.X_zero]
    refine Prod.ext rfl ?_
    change ntProj C hβ (p1ccrPar (0 : ℂ × ℂ)) x₀' = x₀'
    rw [map_zero, ntProj_zero]
  have hWo : IsOpen (V₁ ∩ (fun z => p1ccPrj C hβ (q z) (X z)) ⁻¹' {v | ‖v.2‖ < r'}) :=
    hFc.isOpen_inter_preimage hV₁o (isOpen_lt continuous_snd.norm continuous_const)
  refine ⟨AB, K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, V, w, q, X, _, L, hWo,
    ⟨⟨L.mem, ?_⟩, ?_⟩, fun z hz => hz.1.1, hF.of_subset (p1nsi_isScDomain hWo) inter_subset_left,
    fun z hz => ?_, h0⟩
  · change ‖((q z₀).1, (q z₀).2.1)‖ < _
    rw [L.q_zero]
    change ‖(0 : ℂ × ℂ)‖ < _
    rw [norm_zero]
    exact lt_min (ntSpA1_pos C) (p1cuRho_pos C)
  · change ‖(p1ccPrj C hβ (q z₀) (X z₀)).2‖ < r'
    rw [h0]; exact hr'
  · have hz1 : ‖((q z).1, (q z).2.1)‖ < ntSpA1 C := lt_of_lt_of_le hz.1.2 (min_le_left _ _)
    exact (p1cuO_mem_iff C hβ).2 ⟨hz1,
      DFunLike.congr_fun (ntProj_idem C hβ (p1ci_norm_par C hz1)) (X z), hz.2,
      lt_of_lt_of_le hz.1.2 (min_le_right _ _)⟩

namespace P1ccAmb

variable {κ κ' : p1Conf3} {r r' : ℝ} {D : HolAutS2} {z₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
  {x₀' : (ntEuSc C) 0}
  {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  {V : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)} {w : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × ℂ}
  {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × p1ccPar}
  {X : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntEuSc C) 0}
  {W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}
  (H : P1ccAmb C hβ κ κ' r' D z₀ x₀' AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X W)
  {z : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (hz : z ∈ W)

include H hz in
/-- The gluing parameters of source and target vanish together. -/
theorem zero_iff : ((q z).1 = 0 ↔ z.1.1 = 0) ∧ ((q z).2.1 = 0 ↔ z.1.2 = 0) :=
  ⟨(H.loc.sol z (H.sub hz)).zero1, (H.loc.sol z (H.sub hz)).zero2⟩

include H hz hs1 in
/-- **The relation of the maps along the transition**, for the section in the splicing core. -/
theorem rel : P1ccRel β (p1ng1Tg κ κ') (p1Mob (p1ttCf K1 K2 Dp (q z)))
    (p1Mob (p1ttCg K1 K2 Dm (q z))) (p1Mob (p1ttCg L1 L2 Em (p1ccSw (q z))))
    (p1Mob (p1ttCf L1 L2 Ep (p1ccSw (q z)))) z.1 (p1ccPrj C hβ (q z) (X z)).1
    (p1ccUx z.2) (p1ccUx (p1ccPrj C hβ (q z) (X z)).2) :=
  (H.loc.rel z (H.sub hz)).proj C hs1 hβ (p1cu_lt_spA1 ⟨_, H.mem_O z hz⟩) (H.zero_iff hz).1
    (H.zero_iff hz).2

include hL hs1 H in
/-- **The map of the transition data identifies the objects.** -/
theorem iso (hRr : P1coRad C κ r) (hRr' : P1coRad C κ' r') (y : p1coO C r) (y' : p1coO C r')
    (hy : y.1 ∈ W) (hy' : y'.1 = p1ccPrj C hβ (q y.1) (X y.1)) (s : Fin 3) :
    Nonempty ((p1CObjF hRr hβ y (p1cdTau s)).Iso (p1CObjF hRr' hβ y' (p1cdTau s))) := by
  have hN := H.loc.q_mem y.1 (H.sub hy)
  have hnd := H.loc.nd
  have hrel := H.rel hs1 hy
  obtain ⟨z1, z2⟩ := H.zero_iff hy
  rw [← hy'] at hrel
  have e1 : y'.1.1.1 = (q y.1).1 := by rw [hy']; rfl
  have e2 : y'.1.1.2 = (q y.1).2.1 := by rw [hy']; rfl
  refine p1cc_iso_of_ccRel hL hRr hRr' hβ y y' s hrel (e1 ▸ z1) (e2 ▸ z2)
    (hnd.compat hN) (hnd.mark_E hN) (hnd.mark_C hN).1 (hnd.mark_C hN).2
    (fun h => p1tt_cf_zero_at (z1.2 h)) (fun h => hnd.base_B hN (z1.2 h))
    (fun h => p1tt_cf_zero_at (κ := p1ccSw (q y.1)) (z2.2 h))
    (fun h => hnd.base_C hN (by rw [z2.2 h, sdnl_cZ_zero, mul_zero])) fun h => ?_
  have h' : (p1ccSw (q y.1)).1 ≠ 0 := fun h0 => h (z2.1 h0)
  rw [e2]
  exact p1tt_conj (hnd.la2 _ hN) h' h (H.loc.cz₂ y.1 (H.sub hy))

end P1ccAmb

end GWMemoir
