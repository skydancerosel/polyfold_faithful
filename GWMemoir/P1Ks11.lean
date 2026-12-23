import GWMemoir.P1Ks10

/-!
# Local comparison through a diffeomorphism of the sphere, at the maps with nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13.  Let `ψ` be a
diffeomorphism of `S²`.

* `p1ks_relC_zero`, `p1ks_relC_of_tw`, **`p1ks_isoLiftC`**: near an object with two nodes of a chart
  `C` there is an sc-smooth map `F` into the ambient space of a second chart `C'` with
  `obj'(F y) ≅ ψ ∘ obj(y)`;
* `P1ksLocAt ψ`: two charts are locally comparable through `ψ` at `(q, q')`: there is an
  sc-diffeomorphism `τ` of a neighbourhood of `q` onto a neighbourhood of `q'`, `τ q = q'`, with
  `obj'(τ x) ≅ ψ ∘ obj(x)`; **`p1ks_locAt`**: it follows from lifts in both directions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Maps on two spheres and on one sphere -/

/-- **Maps on two spheres** related by `ψ` and `M_e`, `M_f`. -/
theorem p1ks_iso_two {n : ℕ} {z z' : Fin n → S22} {hz : P1NMarkAdm z} {hz' : P1NMarkAdm z'}
    {e f : p1Conf3} (he : p1Mob e (pt 2) = pt 2) (hf : p1Mob f (pt 2) = pt 2)
    (lab : Fin 3 ↪ Fin n) (hm : ∀ i, Sum.map (p1Mob e) (p1Mob f) (z' (lab i)) = z (lab i))
    {d : ℝ} {ψ : S2 → S2} {u u' : twoSpheres.S → S2} {hr : P1NReg0 d u} {har : P1NArea0 u}
      {hr' : P1NReg0 d u'}
    {har' : P1NArea0 u'} (h1 : ∀ y, u' (Sum.inl y) = ψ (u (Sum.inl (p1Mob e y))))
    (h2 : ∀ y, u' (Sum.inr y) = ψ (u (Sum.inr (p1Mob f y)))) (hs hs') :
    P1ksRel ψ ((p1NObjM d u z hz hr har).forgetMarked lab hs)
      ((p1NObjM d u' z' hz' hr' har').forgetMarked lab hs') := by
  refine P1ksRel.of_inv (p1ccIsoTwo hz hz' he hf lab hm) ?_
  rintro (y | y)
  · exact h1 y
  · exact h2 y

/-- **Objects on one sphere** with maps related by `ψ` and `M_e`. -/
theorem p1ks_iso_sph {n : ℕ} {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} {w w' : Fin n → S2} {hw : Injective w} {hw' : Injective w'} {h3 : 3 ≤ n}
    {e : p1Conf3} (lab : Fin 3 ↪ Fin n) (hm : ∀ i, p1Mob e (w' (lab i)) = w (lab i))
    {d : ℝ} {ψ : S2 → S2} {u u' : S2 → S2} {hr : P1NRegSa a ha0 ha u} {har : P1NAreaSa a ha0 ha u}
    {hr' : P1NRegSa a' ha0' ha' u'} {har' : P1NAreaSa a' ha0' ha' u'}
    (h1 : ∀ y, u' y = ψ (u (p1Mob e y))) (hs hs') :
    P1ksRel ψ ((p1NObjSphM ha0 ha d u w hw h3 hr har).forgetMarked lab hs)
      ((p1NObjSphM ha0' ha' d u' w' hw' h3 hr' har').forgetMarked lab hs') :=
  P1ksRel.of_inv (p1tdSphIso (hu := hw'.comp lab.injective) (hv := hw.comp lab.injective)
    (p1MAutDiffeo (p1MobAut e)) (p1tt_mob_holo e) hm) h1

/-! ## 2. The objects with two nodes -/

section Iso

variable {C : NTChart chain3 ntCentre3} {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hhDat}
  (h : P1hhOK C D) (h' : P1hhOK C D') (hL : C.L = p1NLoc)
  (q : p1hhO C hβ D) (q' : p1hhO C hβ D')

variable (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

include hL in
/-- **The relation `β ≅ ψ ∘ α` over `a₁ = a₂ = 0`** for two twisted charts whose labels do not
differ by the exchange of the marked points on `C`: the labels are equal and the maps differ by `ψ`
and a Möbius map of `A` which fixes the node. -/
theorem p1ks_relC_zero (hl : D'.lab ≠ Equiv.swap 0 1 * D.lab) (h₁ : q.1.1.1 = 0)
    (h₂ : q.1.1.2 = 0) (hi : P1ksRel ψ (p1hhObj h q) (p1hhObj h' q')) :
    D'.lab = D.lab ∧ q'.1.1.1 = 0 ∧ q'.1.1.2 = 0 ∧
      ∃ e : p1Conf3, P1ksRelC0 ψ D.A D'.A e (p1ccUx q.1.2) (p1ccUx q'.1.2) := by
  classical
  obtain ⟨h₁', h₂'⟩ := p1hv4_two h' q' (by
    rw [← p1cd_nodes_ncard hi.choose, p1hhObj_ncard, if_pos h₁, if_pos h₂])
  obtain ⟨d, u⟩ := p1hhObj_dom_u_00 h q h₁ h₂
  obtain ⟨d', u'⟩ := p1hhObj_dom_u_00 h' q' h₁' h₂'
  rw [p1hv4_U hL] at u u'
  have key : ∀ (α α' : StableMap omS2 3 3 (C.δ 0)), α.dom = chain3Dom D.lab →
      α'.dom = chain3Dom D'.lab → HEq α.u (D.A.act (p1ccUx q.1.2)) →
      HEq α'.u (D'.A.act (p1ccUx q'.1.2)) → P1ksRel ψ α α' →
      ∃ g : (chain3Dom D.lab).Iso (chain3Dom D'.lab), ∀ y,
        D'.A.act (p1ccUx q'.1.2) (g.φ y) = ψ (D.A.act (p1ccUx q.1.2) y) := by
    rintro ⟨X, v, _, _, _, _⟩ ⟨X', v', _, _, _, _⟩ rfl rfl hv hv' ⟨f, hf⟩
    obtain rfl := eq_of_heq hv
    obtain rfl := eq_of_heq hv'
    exact ⟨f, hf⟩
  obtain ⟨g, hg⟩ := key _ _ d d' u u' hi
  have hlab : D'.lab = D.lab := (p1hv4_lab g).resolve_right hl
  refine ⟨hlab, h₁', h₂', ?_⟩
  obtain ⟨g', hg'⟩ : ∃ g' : (chain3Dom D.lab).Iso (chain3Dom D.lab), ∀ y,
      ψ (D.A.act (p1ccUx q.1.2) (g'.φ y)) = D'.A.act (p1ccUx q'.1.2) y := by
    clear hl d' key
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
  · rw [hc]; exact (hg' _).symm.trans
      (congrArg (fun z => ψ (D.A.act (p1ccUx q.1.2) z)) (hA y))
  · exact (hg' _).symm.trans
      (congrArg (fun z => ψ (D.A.act (p1ccUx q.1.2) z)) (hB y))
  · exact (hg' _).symm.trans
      (congrArg (fun z => ψ (D.A.act (p1ccUx q.1.2) z)) (hC y))

/-! ## 3. The relation gives an isomorphism -/

include hL in
/-- **The relation of the twisted maps gives `β ≅ ψ ∘ α`**, for each of the four
types. -/
theorem p1ks_relC_of_tw (hlab : D'.lab = D.lab) {eA eB eC eE : p1Conf3}
    (H : P1ksTwC β ψ D.A D'.A eA eB eC eE q.1.1 q'.1.1 (p1ccUx q.1.2) (p1ccUx q'.1.2)) :
    P1ksRel ψ (p1hhObj h q) (p1hhObj h' q') := by
  rw [← p1hv4_U hL, ← p1hv4_U hL] at H
  have hr0 : gwIso_R (pt 0) = pt 0 := by
    rw [← nodeSa_chi_symm_one, p1cg_R_chi one_ne_zero, inv_one]
  have hB0 : p1Mob eB (pt 0) = pt 0 := by
    have k := H.compat (pt 0)
    rw [hr0, H.markE] at k
    rw [← gwIso_R_R (p1Mob eB (pt 0)), ← k, hr0]
  have red : ∀ (α α' : StableMap omS2 5 3 (C.δ 0)), α = p1hhObj5 h q → α' = p1hhObj5 h' q' →
      (∀ hs hs', P1ksRel ψ (α.forgetMarked (p1cdLab D.lab) hs)
        (α'.forgetMarked (p1cdLab D.lab) hs')) →
      P1ksRel ψ (p1hhObj h q) (p1hhObj h' q') := by
    rintro _ _ rfl rfl K
    have hs := p1hhObj5_forget h' q' D'.lab
    have e : p1hhObj h' q' = (p1hhObj5 h' q').forgetMarked (p1cdLab D'.lab) hs := rfl
    rw [e]
    clear e
    revert hs
    rw [hlab]
    intro hs
    exact K (p1hhObj5_forget h q D.lab) hs
  by_cases h₁ : q.1.1.1 = 0
  · have h₁' := H.z₁.2 h₁
    by_cases h₂ : q.1.1.2 = 0
    · -- type `00`
      have h₂' := H.z₂.2 h₂
      refine red _ _ (p1hhObj5_of_00 h q h₁ h₂).symm (p1hhObj5_of_00 h' q' h₁' h₂').symm
        fun hs hs' => ?_
      refine P1ksRel.of_inv (p1clsChainIso D.lab (p1MobAut eA) (H.fixA h₁)) fun x => ?_
      change D'.A.act (p1hhU C q'.1.2) x =
        ψ (D.A.act (p1hhU C q.1.2) (p1clsChainD (p1MobAut eA) x))
      obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
      rw [p1clsChainD_comp]
      fin_cases v
      · exact H.mapA h₁ z
      · exact H.mapB h₁ h₂ z
      · exact H.mapC h₂ z
    · -- type `01`
      have h₂' : q'.1.1.2 ≠ 0 := fun k => h₂ (H.z₂.1 k)
      refine red _ _ (p1hhObj5_of_01 h q h₁ h₂).symm (p1hhObj5_of_01 h' q' h₁' h₂').symm
        fun hs hs' => ?_
      refine p1ks_iso_two (e := eA) (f := eB) (H.fixA h₁) (H.idB h₁ _) _ (fun i => ?_)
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
      refine p1ks_iso_two (e := eE) (f := eC) (H.fixE h₂) (H.idC h₂ _) _ (fun i => ?_)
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
      refine p1ks_iso_sph (e := eE) _ (fun i => ?_) (fun y => H.map11 h₁ h₂ y) _ _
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

/-! ## 3. The lift -/

section Pair

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)

include hσ h1 hL hW in
/-- **The lift of the relation `β ≅ ψ ∘ α` near an object with two nodes.** -/
theorem p1ks_isoLiftC (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) : ∃ ρ > 0, ∀ (D D' : P1hhDat)
    (h : P1hhOK C D) (h' : P1hhOK C D'),
    D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    ∀ (q : p1hhO C hβ D) (q' : p1hhO C hβ D'), q.1.1.1 = 0 → q.1.1.2 = 0 →
      P1ksRel ψ (p1hhObj h q) (p1hhObj h' q') →
      ∃ (V : Set (ET 0)) (F : ET 0 → ET 0), IsOpen V ∧ q.1 ∈ V ∧
        IsScSmooth (E := ET) (F := ET) V F ∧ F q.1 = q'.1 ∧
        (∀ y ∈ V, y ∈ p1hhO C hβ D → F y ∈ p1hhO C hβ D') ∧
        ∀ (y : p1hhO C hβ D) (y' : p1hhO C hβ D'), y.1 ∈ V → y'.1 = F y.1 →
          P1ksRel ψ (p1hhObj h y) (p1hhObj h' y') := by
  obtain ⟨ρ, hρ, key⟩ := p1ks_exists_liftC hσ h1 hW hβ ψ
  refine ⟨ρ, hρ, fun D D' h h' hr hr' hl q q' h₁ h₂ hi => ?_⟩
  obtain ⟨hlab, h₁', h₂', e, he⟩ := p1ks_relC_zero h h' hL q q' ψ hl h₁ h₂ hi
  have hx' := p1hh_norm_lt q'
  obtain ⟨W, F, hW, hqW, hFs, hF0, hF⟩ := key D.A D'.A ((p1hh_norm_lt q).trans_le hr)
    (hx'.trans_le hr') he (fun p hp => h'.nondeg hσ h1 hL hx' hp) hx' D'.spos
  have e0 : q.1 = ((0 : ℂ × ℂ), q.1.2) := Prod.ext (Prod.ext h₁ h₂) rfl
  have e0' : q'.1 = ((0 : ℂ × ℂ), q'.1.2) := Prod.ext (Prod.ext h₁' h₂') rfl
  refine ⟨W, F, hW, e0 ▸ hqW, hFs, ?_, fun y hy _ => ⟨(hF y hy).1, (hF y hy).2.1⟩,
    fun y y' hy hyy => ?_⟩
  · rw [e0, e0']; exact hF0
  · obtain ⟨-, -, eA, eB, eC, eE, H⟩ := hF y.1 hy
    rw [← hyy] at H
    exact p1ks_relC_of_tw h h' hL y y' ψ hlab H

end Pair

/-! ## 4. The local comparison -/

section Loc

variable {d : ℝ}

/-- **Two charts are locally comparable through `ψ` at `(q, q')`**: there is an sc-diffeomorphism
`τ` of an open neighbourhood `V` of `q` onto its image, `τ q = q'`, with `o₂(τ x) ≅ ψ ∘ o₁(x)` for
`x ∈ V`. -/
def P1ksLocAt (ψ : S2 → S2) {O₁ O₂ : Type 1} [TopologicalSpace O₁] [T2Space O₁]
    [ParacompactSpace O₁] [TopologicalSpace O₂] [T2Space O₂] [ParacompactSpace O₂]
    (P₁ : MPolyfold O₁) (o₁ : O₁ → StableMap omS2 3 3 d) (P₂ : MPolyfold O₂)
    (o₂ : O₂ → StableMap omS2 3 3 d) (q : O₁) (q' : O₂) : Prop :=
  ∃ (V : Set O₁) (τ : O₁ → O₂) (g : O₂ → O₁), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
    (∀ x ∈ V, P1ksRel ψ (o₁ x) (o₂ (τ x))) ∧ P₁.IsScDiffeoOn P₂ τ g V (τ '' V)

/-- The comparison through `ψ` of `o₁` with `o₂` is the comparison of the maps `ψ ∘ o₁` with `o₂`.
-/
theorem p1ks_locAt_iff (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {O₁ O₂ : Type 1}
    [TopologicalSpace O₁]
    [T2Space O₁] [ParacompactSpace O₁] [TopologicalSpace O₂] [T2Space O₂] [ParacompactSpace O₂]
    {P₁ : MPolyfold O₁} {o₁ o₁' : O₁ → StableMap omS2 3 3 d} {P₂ : MPolyfold O₂}
    {o₂ : O₂ → StableMap omS2 3 3 d} (h : ∀ x, P1ksRel ψ (o₁ x) (o₁' x)) {q : O₁} {q' : O₂} :
    P1ksLocAt ψ P₁ o₁ P₂ o₂ q q' ↔ P1zfLocAt P₁ o₁' P₂ o₂ q q' :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun H x hx => (h x).iso ψ (H x hx), fun H x hx => (h x).iso_right (H x hx)⟩

variable {W₁ W₂ : ScBanach} {C₁ O₁ : Set (W₁ 0)} {C₂ O₂ : Set (W₂ 0)}
  (hO₁ : IsScRetract W₁ C₁ O₁) (o₁ : O₁) (hO₂ : IsScRetract W₂ C₂ O₂) (o₂ : O₂)

/-- **The local comparison through `ψ` from lifts in both directions.** -/
theorem p1ks_locAt (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hψ : P1ksHas ψ d)
    {ob₁ : ULift.{1} O₁ → StableMap omS2 3 3 d}
    {ob₂ : ULift.{1} O₂ → StableMap omS2 3 3 d} (hC₁ : C₁ = univ) (hC₂ : C₂ = univ)
    (hi₁ : ∀ x x', Nonempty (StableMap.Iso (ob₁ x) (ob₁ x')) → x = x')
    (hi₂ : ∀ x x', Nonempty (StableMap.Iso (ob₂ x) (ob₂ x')) → x = x')
    {q : ULift.{1} O₁} {q' : ULift.{1} O₂}
    {V : Set (W₁ 0)} (hV : IsOpen V) (hq : q.down.1 ∈ V) {F : W₁ 0 → W₂ 0} (hF : IsScSmooth V F)
    (hFq : F q.down.1 = q'.down.1) (hFO : ∀ x ∈ V, x ∈ O₁ → F x ∈ O₂)
    (hFi : ∀ x x', x.down.1 ∈ V → x'.down.1 = F x.down.1 → P1ksRel ψ (ob₁ x) (ob₂ x'))
    {V' : Set (W₂ 0)} (hV' : IsOpen V') (hq' : q'.down.1 ∈ V') {G : W₂ 0 → W₁ 0}
    (hG : IsScSmooth V' G) (hGO : ∀ x ∈ V', x ∈ O₂ → G x ∈ O₁)
    (hGi : ∀ x x', x.down.1 ∈ V' → x'.down.1 = G x.down.1 → P1ksRel ψ.symm (ob₂ x) (ob₁ x')) :
    P1ksLocAt ψ (saUPolyR hO₁ o₁) ob₁ (saUPolyR hO₂ o₂) ob₂ q q' := by
  choose ob₁' h' using fun x => hψ (ob₁ x)
  refine (p1ks_locAt_iff ψ h').2 (p1hk4_locAt hO₁ o₁ hO₂ o₂ (ob₁ := ob₁') hC₁ hC₂
    (fun x x' hx => hi₁ x x' ?_) hi₂ hV hq hF hFq hFO
    (fun x x' h1 h2 => (h' x).iso ψ (hFi x x' h1 h2)) hV' hq' hG hGO fun x x' h1 h2 => ?_)
  · have h1 := ((h' x).iso_right hx).symm ψ
    exact (((h' x').symm ψ).iso ψ.symm h1).map fun f => f.symm
  · have h1 : P1ksRel ψ (ob₁ x') (ob₂ x) := by
      have h := (hGi x x' h1 h2).symm ψ.symm
      exact h
    exact (h1.iso ψ (h' x'))

end Loc

end GWMemoir
