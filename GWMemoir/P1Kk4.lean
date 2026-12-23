import GWMemoir.P1Kk3
import GWMemoir.P1Kk2
import GWMemoir.P1Hv9

/-!
# Two charts on the chain with two tree charts at the objects with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13 (pp. 69–75), for the charts `GWMemoir.p1hhUnif` at two twisted centres on the chain
`A – B – C`, built with two tree charts `C`, `C'` with the same weights.

* `p1kk4_iso_zero`, `p1kk4_iso_of_rel`: the relation of the maps and the isomorphisms of the
  objects, for two tree charts;
* `p1kk4_isoLift`: near an object over `a₁ = a₂ = 0` the isomorphisms are given by an sc-smooth map
  of the ambient spaces; it is the lift for the second tree chart composed with the sc-operator of
  `p1kk_exists_C`;
* **`p1kk4_locAt`**: there is a bound `ρ` for the radius, which does not depend on the twists, such
  that any two charts of radius at most `ρ`, whose labels do not differ by the exchange of the two
  marked points on `C`, are locally comparable at the objects with two nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The relation and the isomorphisms -/

section Iso

variable {C C₀ : NTChart chain3 ntCentre3}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

variable {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hhDat}
  (h : P1hhOK C D) (h' : P1hhOK C' D') (hL : C.L = p1NLoc) (hL' : (C').L = p1NLoc)
  (q : p1hhO C hβ D) (q' : p1hhO C' hβ D')

include hL hL' in
/-- **Isomorphic objects over `a₁ = a₂ = 0`** of two twisted charts whose labels do not differ by
the exchange of the marked points on `C`: the labels are equal and the maps differ by a Möbius map
of `A` which fixes the node. -/
theorem p1kk4_iso_zero (hl : D'.lab ≠ Equiv.swap 0 1 * D.lab) (h₁ : q.1.1.1 = 0)
    (h₂ : q.1.1.2 = 0) (f : (p1hhObj h q).Iso (p1hhObj (C := C') h' q')) :
    D'.lab = D.lab ∧ q'.1.1.1 = 0 ∧ q'.1.1.2 = 0 ∧
      ∃ e : p1Conf3, P1hvRel0 D.A D'.A e (p1ccUx q.1.2) (p1ccUx q'.1.2) := by
  classical
  obtain ⟨h₁', h₂'⟩ := p1hv4_two h' q' (by
    rw [← p1cd_nodes_ncard f.φ, p1hhObj_ncard, if_pos h₁, if_pos h₂])
  obtain ⟨d, u⟩ := p1hhObj_dom_u_00 h q h₁ h₂
  obtain ⟨d', u'⟩ := p1hhObj_dom_u_00 h' q' h₁' h₂'
  rw [p1hv4_U hL] at u
  rw [p1hv4_U hL'] at u'
  have key : ∀ (α α' : StableMap omS2 3 3 (C.δ 0)), α.dom = chain3Dom D.lab →
      α'.dom = chain3Dom D'.lab → HEq α.u (D.A.act (p1ccUx q.1.2)) →
      HEq α'.u (D'.A.act (p1ccUx q'.1.2)) → α.Iso α' →
      ∃ g : (chain3Dom D.lab).Iso (chain3Dom D'.lab), ∀ y,
        D'.A.act (p1ccUx q'.1.2) (g.φ y) = D.A.act (p1ccUx q.1.2) y := by
    rintro ⟨X, v, _, _, _, _⟩ ⟨X', v', _, _, _, _⟩ rfl rfl hv hv' f
    obtain rfl := eq_of_heq hv
    obtain rfl := eq_of_heq hv'
    exact ⟨f.φ, f.comm⟩
  obtain ⟨g, hg⟩ := key _ _ d d' u u' f
  have hlab : D'.lab = D.lab := (p1hv4_lab g).resolve_right hl
  refine ⟨hlab, h₁', h₂', ?_⟩
  obtain ⟨g', hg'⟩ : ∃ g' : (chain3Dom D.lab).Iso (chain3Dom D.lab), ∀ y,
      D.A.act (p1ccUx q.1.2) (g'.φ y) = D'.A.act (p1ccUx q'.1.2) y := by
    clear f hl d' key
    revert g
    rw [hlab]
    intro g hg
    refine ⟨g.symm, fun y => ?_⟩
    rw [← hg]
    exact congrArg _ (g.φ.apply_symm_apply y)
  obtain ⟨hA, hB, hC, h2, hol⟩ := p1cc_iso_chain g'
  let Φ : HolAutS2 := ⟨p1ccA g', (p1ccA g').symm, (p1ccA g').contMDiff,
    (p1ccA g').symm.contMDiff, (p1ccA g').symm_apply_apply, (p1ccA g').apply_symm_apply,
    fun y v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) (hol y)).symm⟩
  let c : p1Conf3 := ⟨(Φ.φ (pt 0), Φ.φ (pt 1), Φ.φ (pt 2)),
    fun e => p1hd_pt_ne (by decide) ((p1ccA g').injective e),
    fun e => p1hd_pt_ne (by decide) ((p1ccA g').injective e),
    fun e => p1hd_pt_ne (by decide) ((p1ccA g').injective e)⟩
  have hc : ∀ y, p1Mob c y = p1ccA g' y := fun y =>
    (congrFun (p1Mob_unique c Φ fun i => by fin_cases i <;> rfl) y).symm
  refine ⟨c, (hc _).trans h2, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [hc]; exact (hg' _).symm.trans (congrArg _ (hA y))
  · exact (hg' _).symm.trans (congrArg _ (hB y))
  · exact (hg' _).symm.trans (congrArg _ (hC y))

/-! ## 3. The relation gives an isomorphism -/

include hL hL' in
/-- **The relation of the twisted maps gives an isomorphism of the objects**, for each of the four
types. -/
theorem p1kk4_iso_of_rel (hlab : D'.lab = D.lab) {eA eB eC eE : p1Conf3}
    (H : P1hvTw β D.A D'.A eA eB eC eE q.1.1 q'.1.1 (p1ccUx q.1.2) (p1ccUx q'.1.2)) :
    Nonempty ((p1hhObj h q).Iso (p1hhObj (C := C') h' q')) := by
  rw [← p1hv4_U hL, ← p1hv4_U hL'] at H
  have hr0 : gwIso_R (pt 0) = pt 0 := by
    rw [← nodeSa_chi_symm_one, p1cg_R_chi one_ne_zero, inv_one]
  have hB0 : p1Mob eB (pt 0) = pt 0 := by
    have k := H.compat (pt 0)
    rw [hr0, H.markE] at k
    rw [← gwIso_R_R (p1Mob eB (pt 0)), ← k, hr0]
  have red : ∀ (α α' : StableMap omS2 5 3 (C.δ 0)), α = p1hhObj5 h q →
      α' = p1hhObj5 (C := C') h' q' →
      (∀ hs hs', Nonempty ((α'.forgetMarked (p1cdLab D.lab) hs').Iso
        (α.forgetMarked (p1cdLab D.lab) hs))) →
      Nonempty ((p1hhObj h q).Iso (p1hhObj (C := C') h' q')) := by
    rintro _ _ rfl rfl K
    have hs := p1hhObj5_forget h' q' D'.lab
    have e : p1hhObj (C := C') h' q' = (p1hhObj5 (C := C') h' q').forgetMarked (p1cdLab D'.lab)
      hs := rfl
    rw [e]
    clear e
    revert hs
    rw [hlab]
    intro hs
    exact (K (p1hhObj5_forget h q D.lab) hs).map fun f => f.symm
  by_cases h₁ : q.1.1.1 = 0
  · have h₁' := H.z₁.2 h₁
    by_cases h₂ : q.1.1.2 = 0
    · -- type `00`
      have h₂' := H.z₂.2 h₂
      refine red _ _ (p1hhObj5_of_00 h q h₁ h₂).symm (p1hhObj5_of_00 h' q' h₁' h₂').symm
        fun hs hs' => ?_
      refine ⟨⟨p1clsChainIso D.lab (p1MobAut eA) (H.fixA h₁), fun x => ?_⟩⟩
      change D.A.act (p1hhU C q.1.2) (p1clsChainD (p1MobAut eA) x) =
        D'.A.act (p1hhU C' q'.1.2) x
      obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
      rw [p1clsChainD_comp]
      fin_cases v
      · exact (H.mapA h₁ z).symm
      · exact (H.mapB h₁ h₂ z).symm
      · exact (H.mapC h₂ z).symm
    · -- type `01`
      have h₂' : q'.1.1.2 ≠ 0 := fun k => h₂ (H.z₂.1 k)
      refine red _ _ (p1hhObj5_of_01 h q h₁ h₂).symm (p1hhObj5_of_01 h' q' h₁' h₂').symm
        fun hs hs' => ?_
      refine p1cc_iso_two (e := eA) (f := eB) (H.fixA h₁) (H.idB h₁ _) _ (fun i => ?_)
        (fun y => H.mapA h₁ y) (fun y => H.map01 h₁ h₂ y) _ _
      rw [p1cdLab_apply]
      obtain ⟨p1, p2⟩ := p1cc_P_eq (nodeSa_c_ne_zero q.1.1.2)
      obtain ⟨p1', p2'⟩ := p1cc_P_eq (nodeSa_c_ne_zero q'.1.1.2)
      generalize D.lab i = j
      fin_cases j
      · change Sum.inr (p1Mob eB (p1cdP (nodeSa_c q'.1.1.2))) =
          (Sum.inr (p1cdP (nodeSa_c q.1.1.2)) : S22)
        rw [p1, p1', ← gwIso_R_R (p1Mob eB _), ← H.compat, gwIso_R_R, H.conj h₂, H.markC.1]
      · change Sum.inr (p1Mob eB (p1cdQ (nodeSa_c q'.1.1.2))) =
          (Sum.inr (p1cdQ (nodeSa_c q.1.1.2)) : S22)
        rw [p2, p2', ← gwIso_R_R (p1Mob eB _), ← H.compat, gwIso_R_R, H.conj h₂, H.markC.2]
      · change Sum.inr (p1Mob eB (pt 0)) = (Sum.inr (pt 0) : S22)
        rw [hB0]
  · have h₁' : q'.1.1.1 ≠ 0 := fun k => h₁ (H.z₁.1 k)
    by_cases h₂ : q.1.1.2 = 0
    · -- type `10`
      have h₂' := H.z₂.2 h₂
      refine red _ _ (p1hhObj5_of_10 h q h₁ h₂).symm (p1hhObj5_of_10 h' q' h₁' h₂').symm
        fun hs hs' => ?_
      refine p1cc_iso_two (e := eE) (f := eC) (H.fixE h₂) (H.idC h₂ _) _ (fun i => ?_)
        (fun y => H.map10 h₁ h₂ y) (fun y => ?_) _ _
      · rw [p1cdLab_apply]
        generalize D.lab i = j
        fin_cases j
        · change Sum.inr (p1Mob eC (pt 0)) = (Sum.inr (pt 0) : S22)
          rw [H.markC.1]
        · change Sum.inr (p1Mob eC (pt 1)) = (Sum.inr (pt 1) : S22)
          rw [H.markC.2]
        · change Sum.inl (p1Mob eE (pt 0)) = (Sum.inl (pt 0) : S22)
          rw [H.markE]
      · rw [H.idC h₂]
        exact H.mapC h₂ y
    · -- type `11`
      have h₂' : q'.1.1.2 ≠ 0 := fun k => h₂ (H.z₂.1 k)
      refine red _ _ (p1hhObj5_of_11 h q h₁ h₂).symm (p1hhObj5_of_11 h' q' h₁' h₂').symm
        fun hs hs' => ?_
      refine p1cc_iso_sph (e := eE) _ (fun i => ?_) (fun y => H.map11 h₁ h₂ y) _ _
      rw [p1cdLab_apply]
      obtain ⟨p1, p2⟩ := p1cc_V_eq (c := nodeSa_c q.1.1.2)
      obtain ⟨p1', p2'⟩ := p1cc_V_eq (c := nodeSa_c q'.1.1.2)
      generalize D.lab i = j
      fin_cases j
      · change p1Mob eE (nodeU_chart.symm (nodeSa_c q'.1.1.2)) =
          nodeU_chart.symm (nodeSa_c q.1.1.2)
        rw [p1, p1', H.conj h₂, H.markC.1]
      · change p1Mob eE (nodeU_chart.symm (-Complex.I * nodeSa_c q'.1.1.2)) =
          nodeU_chart.symm (-Complex.I * nodeSa_c q.1.1.2)
        rw [p2, p2', H.conj h₂, H.markC.2]
      · change p1Mob eE (nodeU_chart.symm 1) = nodeU_chart.symm 1
        rw [nodeSa_chi_symm_one, H.markE]

end Iso

/-! ## 2. The lift for two tree charts -/

section Pair

variable {C C₀ : NTChart chain3 ntCentre3}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

variable (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (h1 : ∀ j, C.A.s0 j = 1)
  (hL : C.L = p1NLoc) (hσ' : ∃ e : (C').s = 2, (C').σ = ntSig3 ∘ Fin.cast e)
  (h1' : ∀ j, (C').A.s0 j = 1) (hL' : (C').L = p1NLoc) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

set_option hygiene false in
local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)
set_option hygiene false in
local notation "ET'" => parDom (ℂ × ℂ) (ntEuSc C')

include hσ h1 hL hσ' h1' hL' hW in
/-- **The lift of the isomorphisms near an object with two nodes**, for two tree charts. -/
theorem p1kk4_isoLift : ∃ ρ > 0, ∀ (D D' : P1hhDat) (h : P1hhOK C D) (h' : P1hhOK C' D'),
    D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    ∀ (q : p1hhO C hβ D) (q' : p1hhO C' hβ D'), q.1.1.1 = 0 → q.1.1.2 = 0 →
      Nonempty ((p1hhObj h q).Iso (p1hhObj (C := C') h' q')) →
      ∃ (V : Set (ET 0)) (F : ET 0 → ET' 0), IsOpen V ∧ q.1 ∈ V ∧
        IsScSmooth (E := ET) (F := ET') V F ∧ F q.1 = q'.1 ∧
        (∀ y ∈ V, y ∈ p1hhO C hβ D → F y ∈ p1hhO C' hβ D') ∧
        ∀ (y : p1hhO C hβ D) (y' : p1hhO C' hβ D'), y.1 ∈ V → y'.1 = F y.1 →
          Nonempty ((p1hhObj h y).Iso (p1hhObj (C := C') h' y')) := by
  obtain ⟨S, hS⟩ := p1kk_exists_C h1 hσ h1' hσ' hW
  have hU : ∀ x, p1ccUx (C := C') (S 0 x) = p1ccUx x := fun x =>
    congrArg (ntExp ntCentre3 p1NLoc) (hS x)
  obtain ⟨ρ, hρ, key⟩ := p1hv3_exists_lift (C := C') hσ' h1' hW hβ
  have hM : 0 < ‖S 0‖ + 1 := by positivity
  refine ⟨min ρ (ρ / (‖S 0‖ + 1)), lt_min hρ (div_pos hρ hM),
    fun D D' h h' hr hr' hl q q' h₁ h₂ hi => ?_⟩
  obtain ⟨f⟩ := hi
  obtain ⟨hlab, h₁', h₂', e, he⟩ := p1kk4_iso_zero h h' hL hL' q q' hl h₁ h₂ f
  have hx' := p1hh_norm_lt q'
  have hx : ‖S 0 q.1.2‖ < ρ := by
    have k1 := (p1hh_norm_lt q).trans_le (hr.trans (min_le_right _ _))
    rw [lt_div_iff₀ hM] at k1
    have k2 := (S 0).le_opNorm q.1.2
    nlinarith [norm_nonneg q.1.2]
  rw [← hU] at he
  obtain ⟨W, F, hWo, hqW, hFs, hF0, hF⟩ := key D.A D'.A hx
    (hx'.trans_le (hr'.trans (min_le_left _ _))) he
    (fun p hp => h'.nondeg hσ' h1' hL' hx' hp) hx' D'.spos
  have e0 : p1kkPar S q.1 = ((0 : ℂ × ℂ), S 0 q.1.2) := Prod.ext (Prod.ext h₁ h₂) rfl
  have e0' : q'.1 = ((0 : ℂ × ℂ), q'.1.2) := Prod.ext (Prod.ext h₁' h₂') rfl
  have hWo' := hWo.preimage (p1kkPar_continuous (P := ℂ × ℂ) S)
  refine ⟨_, fun z => F (p1kkPar S z), hWo', ?_,
    IsScSmooth.comp (p1nsi_isScDomain hWo') (p1nsi_isScDomain hWo) hFs (p1kkPar_smooth S hWo')
      fun _ hz => hz, ?_, fun y hy _ => ⟨(hF _ hy).1, (hF _ hy).2.1⟩, fun y y' hy hyy => ?_⟩
  · change p1kkPar S q.1 ∈ W
    rw [e0]; exact hqW
  · change F (p1kkPar S q.1) = _
    rw [e0, e0']; exact hF0
  · obtain ⟨-, -, eA, eB, eC, eE, H⟩ := hF (p1kkPar S y.1) hy
    replace hyy : y'.1 = F (p1kkPar S y.1) := hyy
    rw [← hyy] at H
    refine p1kk4_iso_of_rel h h' hL hL' y y' hlab (eA := eA) (eB := eB) (eC := eC) (eE := eE) ?_
    rw [← hU]
    exact H

end Pair

/-! ## 3. The local comparison -/

section LocAt

variable {C C₀ : NTChart chain3 ntCentre3}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

variable (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (h1 : ∀ j, C.A.s0 j = 1)
  (hL : C.L = p1NLoc) (hσ' : ∃ e : (C').s = 2, (C').σ = ntSig3 ∘ Fin.cast e)
  (h1' : ∀ j, (C').A.s0 j = 1) (hL' : (C').L = p1NLoc) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

include hσ hσ' hW in
/-- **Two charts on the chain with two tree charts are locally comparable at the objects with two
nodes.** -/
theorem p1kk4_locAt : ∃ ρ > 0, ∀ (D D' : P1hhDat) (h : P1hhOK C D) (h' : P1hhOK C' D'),
    D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    ∀ (q : (p1hhUnif C hβ h h1 hL).O) (q' : (p1hhUnif C' hβ h' h1' hL').O),
      q.down.1.1.1 = 0 → q.down.1.1.2 = 0 →
      Nonempty (StableMap.Iso ((p1hhUnif C hβ h h1 hL).obj q).1
        ((p1hhUnif C' hβ h' h1' hL').obj q').1) →
      P1zfLocAt (p1hhUnif C hβ h h1 hL).P (fun q => ((p1hhUnif C hβ h h1 hL).obj q).1)
        (p1hhUnif C' hβ h' h1' hL').P (fun q => ((p1hhUnif C' hβ h' h1' hL').obj q).1) q q' := by
  obtain ⟨ρ, hρ, key⟩ := p1kk4_isoLift (C₀ := C₀) hσ h1 hL hσ' h1' hL' hW hβ
  obtain ⟨ρ', hρ', key'⟩ := p1kk4_isoLift (C := C') (C₀ := C) hσ' h1' hL' hσ h1 hL hW hβ
  refine ⟨min ρ ρ', lt_min hρ hρ', fun D D' h h' hr hr' hl q q' h₁ h₂ hi => ?_⟩
  obtain ⟨-, h₁', h₂', -⟩ := p1kk4_iso_zero h h' hL hL' q.down q'.down hl h₁ h₂ hi.some
  have hi' : Nonempty ((p1hhObj (C := C') h' q'.down).Iso (p1hhObj (C := C) h q.down)) :=
    hi.map fun f => f.symm
  obtain ⟨V, F, k1, k2, k3, k4, k5, k6⟩ := key D D' h h' (hr.trans (min_le_left _ _))
    (hr'.trans (min_le_left _ _)) hl q.down q'.down h₁ h₂ hi
  obtain ⟨V', G, m1, m2, m3, m4, m5, m6⟩ :=
    key' D' D h' h (hr'.trans (min_le_right _ _)) (hr.trans (min_le_right _ _)) (p1hv5_swap hl)
      q'.down q.down h₁' h₂' hi'
  exact p1hk4_locAt (p1hh_isScRetract C hβ D) _ (p1hh_isScRetract C' hβ D') _
    (ob₁ := fun q => p1hhObj h q.down) (ob₂ := fun q => p1hhObj (C := C') h' q.down) univ_prod_univ
    univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h h1 hL _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h' h1' hL' _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

end LocAt

end GWMemoir
