import GWMemoir.P1Hv3

/-!
# The isomorphisms between the objects of two twisted charts on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12 (pp. 67–69), for the objects of the charts at two twisted centres on the chain
`A – B – C`.

* `p1hv4_lab`: isomorphic chains have the same labels up to the exchange of the two marked points on
  `C`;
* **`p1hv4_iso_zero`**: isomorphic objects over `a₁ = a₂ = 0`, whose labels do not differ by this
  exchange, have the same labels and satisfy the relation `P1hvRel0`;
* **`p1hv4_iso_of_rel`**: the relation `P1hvTw` gives an isomorphism of the objects, for each of the
  four types.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The labels -/

lemma p1hv4_perm : ∀ τ τ' : Equiv.Perm (Fin 3), τ' (τ.symm 0) ≠ 2 → τ' (τ.symm 1) ≠ 2 →
    τ' = τ ∨ τ' = Equiv.swap 0 1 * τ := by decide

/-- **The labels of isomorphic chains** are equal up to the exchange of the two marked points on
the last sphere. -/
theorem p1hv4_lab {τ τ' : Equiv.Perm (Fin 3)} (f : (chain3Dom τ).Iso (chain3Dom τ')) :
    τ' = τ ∨ τ' = Equiv.swap 0 1 * τ := by
  have hm : ∀ i, f.φ (chain3.X.marked (chain3Lab (τ i))) = chain3.X.marked (chain3Lab (τ' i)) :=
    fun i => f.marked i
  have par := fun (σ : Equiv.Perm (Fin 3)) (v : Fin 3) =>
    p1soG_par (k := 2) (ψ := (NodalSurface.Iso.refl (chain3Dom σ)).φ)
      (NodalSurface.Iso.refl (chain3Dom σ)).holo v
  have h0 := hm (τ.symm 0)
  have h1 := hm (τ.symm 1)
  rw [τ.apply_symm_apply] at h0 h1
  have key : ∀ (p p' : S2) (j j' : Fin 3), f.φ (NTSph.comp 2 2 p) = chain3.X.marked (chain3Lab j) →
      f.φ (NTSph.comp 2 2 p') = chain3.X.marked (chain3Lab j') → j = 2 → j' = 2 := by
    intro p p' j j' e e' hj
    subst hj
    obtain ⟨m, hm, -⟩ := p1hh_mob f (par τ 2) (par τ' 1) (p := p) (p' := pt 0) e
    have e2 : NTSph.comp 2 1 (m.φ p') = chain3.X.marked (chain3Lab j') := (hm p').symm.trans e'
    fin_cases j'
    · exact absurd (NTSph.comp_inj.1 (e2.trans (show _ = NTSph.comp 2 2 (pt 0) from rfl))).1
        (by decide)
    · exact absurd (NTSph.comp_inj.1 (e2.trans (show _ = NTSph.comp 2 2 (pt 1) from rfl))).1
        (by decide)
    · rfl
  have hne : τ' (τ.symm 0) ≠ τ' (τ.symm 1) := fun h =>
    absurd (τ.symm.injective (τ'.injective h)) (by decide)
  refine p1hv4_perm τ τ' (fun h => ?_) fun h => ?_
  · exact hne (h.trans (key (pt 0) (pt 1) _ _ h0 h1 h).symm)
  · exact hne ((key (pt 1) (pt 0) _ _ h1 h0 h).trans h.symm)

/-! ## 2. The objects with two nodes -/

section Iso

variable {C : NTChart chain3 ntCentre3} {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hhDat}
  (h : P1hhOK C D) (h' : P1hhOK C D') (hL : C.L = p1NLoc)
  (q : p1hhO C hβ D) (q' : p1hhO C hβ D')

/-- The number of nodes is `2` only over `a₁ = a₂ = 0`. -/
lemma p1hv4_two (hn : (p1hhObj h q).dom.nodes.ncard = 2) : q.1.1.1 = 0 ∧ q.1.1.2 = 0 := by
  classical
  rw [p1hhObj_ncard] at hn
  by_cases h₁ : q.1.1.1 = 0 <;> by_cases h₂ : q.1.1.2 = 0
  · exact ⟨h₁, h₂⟩
  all_goals simp [h₁, h₂] at hn

include hL in
lemma p1hv4_U (x : (ntEuSc C) 0) : p1hhU C x = p1ccUx x := p1hv2_U hL x

include hL in
/-- **Isomorphic objects over `a₁ = a₂ = 0`** of two twisted charts whose labels do not differ by
the exchange of the marked points on `C`: the labels are equal and the maps differ by a Möbius map
of `A` which fixes the node. -/
theorem p1hv4_iso_zero (hl : D'.lab ≠ Equiv.swap 0 1 * D.lab) (h₁ : q.1.1.1 = 0)
    (h₂ : q.1.1.2 = 0) (f : (p1hhObj h q).Iso (p1hhObj h' q')) :
    D'.lab = D.lab ∧ q'.1.1.1 = 0 ∧ q'.1.1.2 = 0 ∧
      ∃ e : p1Conf3, P1hvRel0 D.A D'.A e (p1ccUx q.1.2) (p1ccUx q'.1.2) := by
  classical
  obtain ⟨h₁', h₂'⟩ := p1hv4_two h' q' (by
    rw [← p1cd_nodes_ncard f.φ, p1hhObj_ncard, if_pos h₁, if_pos h₂])
  obtain ⟨d, u⟩ := p1hhObj_dom_u_00 h q h₁ h₂
  obtain ⟨d', u'⟩ := p1hhObj_dom_u_00 h' q' h₁' h₂'
  rw [p1hv4_U hL] at u u'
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

include hL in
/-- **The relation of the twisted maps gives an isomorphism of the objects**, for each of the four
types. -/
theorem p1hv4_iso_of_rel (hlab : D'.lab = D.lab) {eA eB eC eE : p1Conf3}
    (H : P1hvTw β D.A D'.A eA eB eC eE q.1.1 q'.1.1 (p1ccUx q.1.2) (p1ccUx q'.1.2)) :
    Nonempty ((p1hhObj h q).Iso (p1hhObj h' q')) := by
  rw [← p1hv4_U hL, ← p1hv4_U hL] at H
  have hr0 : gwIso_R (pt 0) = pt 0 := by
    rw [← nodeSa_chi_symm_one, p1cg_R_chi one_ne_zero, inv_one]
  have hB0 : p1Mob eB (pt 0) = pt 0 := by
    have k := H.compat (pt 0)
    rw [hr0, H.markE] at k
    rw [← gwIso_R_R (p1Mob eB (pt 0)), ← k, hr0]
  have red : ∀ (α α' : StableMap omS2 5 3 (C.δ 0)), α = p1hhObj5 h q → α' = p1hhObj5 h' q' →
      (∀ hs hs', Nonempty ((α'.forgetMarked (p1cdLab D.lab) hs').Iso
        (α.forgetMarked (p1cdLab D.lab) hs))) →
      Nonempty ((p1hhObj h q).Iso (p1hhObj h' q')) := by
    rintro _ _ rfl rfl K
    have hs := p1hhObj5_forget h' q' D'.lab
    have e : p1hhObj h' q' = (p1hhObj5 h' q').forgetMarked (p1cdLab D'.lab) hs := rfl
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
        D'.A.act (p1hhU C q'.1.2) x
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

end GWMemoir
