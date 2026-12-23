import GWMemoir.P1Hw9
import GWMemoir.P1Hw5
import GWMemoir.P1Hk5

/-!
# Twisted charts on the chain and at nodal centres: comparison at the points with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73),
Proposition 3.17 and Theorem 3.13.

A chart at a twisted centre on the chain of three spheres has, near a point with `a₁ ≠ 0`, `a₂ = 0`,
objects with at most one node; two of the marked points and the node lie on the last sphere.  These
are objects of the charts at twisted nodal centres.

* `p1hw_srcC`, `p1hw_srcN`: the two kinds of charts as families of twisted maps near one node;
* **`p1hw_base_of_iso`**: the domain maps at a point with `a = 0` from an isomorphism;
* **`p1hw_type_N`**: isomorphic objects of the two kinds of charts have `a₁ ≠ 0`, and `a₂ = 0` if
  and only if `a' = 0`; in particular an object with `a₁ = 0 ≠ a₂` is not isomorphic to an object of
  a chart at a nodal centre;
* **`p1hw_isoLift_CN`**, **`p1hw_isoLift_NC`**: the lifts of the isomorphisms;
* **`p1hw_locAt_CN`**, **`p1hw_locAt_NC`**: the charts are locally comparable at every pair of
  isomorphic objects with a node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The domain maps from an isomorphism -/

/-- **The domain maps at a point with `a = 0`** from an isomorphism of two objects in normal form,
with the twists in the coordinate of the first sphere. -/
theorem p1hw_base_of_iso {T T' : P1hdTw twoSpheres} {a a' c c' : ℂ} {V u V' u' : S2 → S2}
    {m n m' n' : S2 → p1Conf3} {E E' : S2 → S2} {l l' : Fin 3 → Fin 3} {d : ℝ}
    {α α' : StableMap omS2 3 3 d} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl' : Surjective l')
    (hm : ∀ y, T.c (Sum.inl y : S22) = m (p1nc1Sc c y)) (hn : ∀ y, T.c (Sum.inr y : S22) = n y)
    (hm' : ∀ y, T'.c (Sum.inl y : S22) = m' (p1nc1Sc c' y))
    (hn' : ∀ y, T'.c (Sum.inr y : S22) = n' y)
    (H : P1hkNF (fun x => p1Mob (T.c x) (P1ncPair V u c x)) E a l α)
    (H' : P1hkNF (fun x => p1Mob (T'.c x) (P1ncPair V' u' c' x)) E' a' l' α') (ha : a = 0)
    (hiso : Nonempty (α.Iso α')) :
    a' = 0 ∧ ∃ e f : p1Conf3, p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      p1Mob e (nodeU_chart.symm c') = nodeU_chart.symm c ∧ P1ncLab f l l' ∧
      (∀ y, p1Mob (m' y) (V' y) = p1Mob (m (p1Mob e y)) (V (p1Mob e y))) ∧
      ∀ y, p1Mob (n' y) (u' y) = p1Mob (n (p1Mob f y)) (u (p1Mob f y)) := by
  obtain ⟨g⟩ := hiso
  obtain ⟨ha', eB, f, h1, h2, h3, h4, h5, h6⟩ := p1hk4_rel_of_iso hl' H H' ha g
  obtain ⟨e, he⟩ := p1nc1_exists_conj hc hc' eB
  refine ⟨ha', e, f, ?_, h2, ?_, h4, fun y => ?_, fun y => ?_⟩
  · have := he (pt 2)
    rwa [p1nc1Sc_pt2, h1, p1nc1Sc_pt2] at this
  · have := he (pt 0)
    rwa [p1nc1Sc_pt0 hc', h3, p1nc1Sc_pt0 hc] at this
  · obtain ⟨y', rfl⟩ := p1nc1Sc_surj c' y
    have h : p1Mob (T'.c (Sum.inl y' : S22)) (V' (p1nc1Sc c' y')) =
        p1Mob (T.c (Sum.inl (p1Mob eB y') : S22)) (V (p1nc1Sc c (p1Mob eB y'))) := h5 y'
    rw [hm', hm] at h
    rw [he]; exact h
  · have h : p1Mob (T'.c (Sum.inr y : S22)) (u' y) =
        p1Mob (T.c (Sum.inr (p1Mob f y) : S22)) (u (p1Mob f y)) := h6 y
    rwa [hn', hn] at h

/-! ## 2. The charts as source families -/

section SrcN

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **A chart at a twisted nodal centre as a source family** near a point with `a = 0`. -/
theorem p1hw_srcN {r ρ : ℝ} (hN : P1hkNeck hA δ h0 hmono hD r) {T : P1hdTw twoSpheres}
    (hT : P1hfFlat T ρ) {z₀ : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (ha : z₀.1 = 0) (hz : ‖z₀.2‖ < r) :
    P1hwSrc (S := (ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) (hA := hA) (h0 := h0)
      (hmono := hmono) (hD := hD) {z | ‖z.2‖ < r} z₀
      (fun z y => p1NPre p1NLoc (p1NEta hA δ h0 hmono hD z.2) (Sum.inl y))
      (fun z y => p1NEta hA δ h0 hmono hD z.2 (Sum.inr y)) (fun z => z.1) (fun _ => 1)
      (fun z => z.2) (fun (_ : ℂ) y => T.c (Sum.inl y : S22)) (fun _ y => T.c (Sum.inr y : S22))
      univ (fun z => z.1) (fun _ => T) ρ := by
  have hU : IsOpen {z : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 | ‖z.2‖ < r} :=
    isOpen_lt continuous_snd.norm continuous_const
  have h1 := (ScBanach.prodFstOp (ScBanach.const ℂ) (p1NEuSc hA δ h0 hmono hD)).isScSmooth
    (p1nsi_isScDomain hU)
  exact
    { src := p1nc1_src_N hU hz h1 ha
        ((ScBanach.prodSndOp (ScBanach.const ℂ) (p1NEuSc hA δ h0 hmono hD)).isScSmooth
          (p1nsi_isScDomain hU)) fun z hz => hN _ hz
      fm := P1hwFm.const T
      b_smooth := h1
      b_mem := fun _ _ => mem_univ _
      flat := fun _ _ => hT
      main := fun _ _ y => by rw [p1nc1Sc_one]
      ghost := fun _ _ _ => rfl }

end SrcN

section SrcC

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

include hσ in
/-- **A chart at a twisted centre on the chain as a source family** near a point with `a₁ ≠ 0`,
`a₂ = 0`. -/
theorem p1hw_srcC {r σ' ρ : ℝ} (hN : P1hwNkB C h1 r) {A : P1hdTw chain3.X} (hA : P1hhFlat A ρ)
    (hρ1 : ρ ≤ 1) (hσ' : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ' → Real.exp (-Real.pi * glLength a) ≤ ρ)
    {q₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (h₁ : q₀.1.1 ∈ p1hwL σ') (h₂ : q₀.1.2 = 0)
    (hq : ‖q₀.2‖ < r) :
    ∃ U Λ, P1hwSrc (S := parDom (ℂ × ℂ) (ntEuSc C)) (hA := p1csA2_isStdNeck C) (h0 := C.h0)
      (hmono := C.hmono) (hD := p1ccD2 C) U q₀ (fun q => p1nc1V q.1.1 q.2) (fun q => p1nc1Th q.2)
      (fun q => q.1.2) (fun q => sdnl_cZ q.1.1) (fun q => p1ccPB h1 q.2)
      (fun a y => p1hfC (p1hhT1 A) a y) (fun _ y => p1hhCmp A 2 y) Λ (fun q => q.1.1)
      (fun q => p1hwT10 hA q.1.1) ρ := by
  obtain ⟨N₂, -, hadm, hN⟩ := hN
  obtain ⟨Λ, hb, hΛ, HF⟩ := p1hw_fm_cut hA hσ' h₁
  set U : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) := {q | q.1.1 ∈ Λ ∧ ‖q.2‖ < r} with hU'
  have hU : IsOpen U := (HF.isOpen.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hpr := ((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth (p1nsi_isScDomain hU)
  have ht : ∀ q ∈ U, Real.exp (-Real.pi * glLength q.1.1) ≤ ρ := fun q hq =>
    p1hw_thin_L hσ' (hΛ hq.1)
  exact ⟨U, Λ,
    { src := p1nc1_src_C h1 hσ hU ⟨hb, hq⟩ hpr (fun q hq => (hΛ hq.1).1) h₂
        (((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth (p1nsi_isScDomain hU))
        fun q hq => hadm _ (hN _ hq.2)
      fm := HF
      b_smooth := p1cc_sm_comp (f := fun v : ℂ × ℂ => v.1) contDiff_fst hU hpr
      b_mem := fun q hq => hq.1
      flat := fun q hq => by
        rw [p1hwT10_eq hA (ht q hq)]; exact p1hh_flat10 hA (ht q hq) (p1hw_c_le hρ1 (ht q hq))
      main := fun q hq y => by
        rw [p1hwT10_eq hA (ht q hq), sdnl_cZ_eq (hΛ hq.1).1.1, p1nc1Sc_a]; rfl
      ghost := fun q hq y => by rw [p1hwT10_eq hA (ht q hq)]; rfl }⟩

end SrcC

/-! ## 3. The types -/

/-- **Three marked points on one sphere and the marked points of a nodal centre** are not
isomorphic. -/
lemma p1hw_not_iso_N {w : Fin 3 → S2} {hz : P1NMarkAdm fun i => (Sum.inr (w i) : S22)}
    {l : Fin 3 → Fin 3} (hl : Surjective l) {hz' : P1NMarkAdm fun i => p1ncZ (l i)}
    (f : (p1NDomM _ hz).Iso (p1NDomM _ hz')) : False := by
  obtain ⟨i, hi⟩ := hl 2
  obtain ⟨j, hj⟩ := hl 0
  have k1 : f.φ (Sum.inr (w i) : S22) = p1ncZ (l i) := f.marked i
  have k2 : f.φ (Sum.inr (w j) : S22) = p1ncZ (l j) := f.marked j
  rw [hi] at k1
  rw [hj] at k2
  exact p1hw_side (g := f.φ) f.φ.continuous k1 k2

section Pair

variable {C : NTChart chain3 ntCentre3} {hs1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {D : P1hhDat} (h : P1hhOK C D)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB C.δ C.h0 C.hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B}
  {D' : P1hfDat} (h' : P1hfOK hB C.δ C.h0 C.hmono hDB D')

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)
set_option quotPrecheck false in
local notation "EN" => ScBanach.prod (ScBanach.const ℂ) (p1NEuSc hB C.δ C.h0 C.hmono hDB)
local notation "OC" => p1hhO C isCutoff_stdCutoff D
local notation "ON" => p1hfO hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff D'

include h in
/-- The bounds of the twist of a chart on the chain. -/
lemma p1hw_OK_flat : ∃ _ : P1hhFlat D.A (p1hfRho D.s₁),
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ p1hfRho D.s₁) ∧
      p1hfRho D.s₁ ≤ 1 := by
  obtain ⟨κ, e, ε, hR⟩ := h
  exact ⟨hR.flat, fun a h1 h2 => hR.exp_le h1 h2, hR.rho_le⟩

include hL in
/-- **The types of isomorphic objects** of a chart on the chain and of a chart at a nodal centre. -/
theorem p1hw_type_N (q : OC) (z : ON) (f : (p1hhObj h q).Iso (p1hfObj h' z)) :
    q.1.1.1 ≠ 0 ∧ (q.1.1.2 = 0 ↔ z.1.1 = 0) := by
  obtain ⟨hA, hthin, hρ1⟩ := p1hw_OK_flat h
  have hn := p1cd_nodes_ncard f.φ
  rw [p1hhObj_ncard] at hn
  have HN := p1hk4_nf_N h' z
  by_cases hz : z.1.1 = 0
  · obtain ⟨hz', G, -⟩ := HN.1 hz
    have n1 : (p1hfObj h' z).dom.nodes.ncard = 1 := by
      rw [← p1cd_nodes_ncard G]; exact Set.ncard_singleton _
    rw [n1] at hn
    by_cases h₁ : q.1.1.1 = 0
    · exfalso
      by_cases h₂ : q.1.1.2 = 0
      · simp [h₁, h₂] at hn
      · obtain ⟨hw, g, -⟩ := (p1hw_nf_C01 hL h hA q h₂ hρ1 hthin).1 h₁
        exact p1hw_not_iso_N (p1ncLN_surj D'.lab) (g.trans (f.φ.trans G.symm))
    · by_cases h₂ : q.1.1.2 = 0
      · exact ⟨h₁, iff_of_true h₂ hz⟩
      · simp [h₁, h₂] at hn
  · obtain ⟨hQ, G, -⟩ := HN.2 hz
    have n1 : (p1hfObj h' z).dom.nodes.ncard = 0 := by
      rw [← p1cd_nodes_ncard G]; exact Set.ncard_empty _
    rw [n1] at hn
    by_cases h₁ : q.1.1.1 = 0 <;> by_cases h₂ : q.1.1.2 = 0 <;> simp [h₁, h₂] at hn
    exact ⟨h₁, iff_of_false h₂ hz⟩

/-! ## 4. The lifts -/

/-- `|a₁|, |a₂| < a₁(C)` on the set of the chart. -/
lemma p1hw_mem_L (q : OC) (h₁ : q.1.1.1 ≠ 0) : q.1.1.1 ∈ p1hwL D.s :=
  ⟨⟨h₁, p1hh_half₁ q⟩, p1hh_lt₁ q⟩

variable (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hsB : ∀ j, B.s0 j = 1)
  (hδ : ∀ m, C.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  (hN : P1hwNkB C hs1 D.r) (hN' : P1hkNeck hB C.δ C.h0 C.hmono hDB D'.r)

set_option maxHeartbeats 1000000 in
-- the assembly of the source, the lift and the target
include hL hσ hsB hδ hW hN in
/-- **The lift of the isomorphisms from a chart on the chain to a chart at a nodal centre**, near a
point with `a₂ = 0`. -/
theorem p1hw_isoLift_CN (q : OC) (z : ON) (h₂ : q.1.1.2 = 0)
    (hN' : P1hkNeck hB C.δ C.h0 C.hmono hDB D'.r)
    (hi : Nonempty ((p1hhObj h q).Iso (p1hfObj h' z))) :
    ∃ (U : Set ((DC) 0)) (G : (DC) 0 → (EN) 0), IsOpen U ∧ q.1 ∈ U ∧
      IsScSmooth (E := DC) (F := EN) U G ∧ G q.1 = z.1 ∧ (∀ y ∈ U, y ∈ OC → G y ∈ ON) ∧
      ∀ (y : OC) (y' : ON), y.1 ∈ U → y'.1 = G y.1 →
        Nonempty ((p1hhObj h y).Iso (p1hfObj h' y')) := by
  obtain ⟨hA, hthin, hρ1⟩ := p1hw_OK_flat h
  have h₁ : q.1.1.1 ≠ 0 := hi.elim fun f => (p1hw_type_N (hL := hL) h h' q z f).1
  have NF : ∀ y : OC, y.1.1.1 ≠ 0 →
      P1hkNF (fun x => p1Mob ((p1hwT10 hA y.1.1.1).c x)
        (P1ncPair (p1nc1V y.1.1.1 y.1.2) (fun w => (φp).symm (p1nc1Th y.1.2 w))
          (sdnl_cZ y.1.1.1) x))
      (p1hfGl (p1hwT10 hA y.1.1.1) stdCutoff y.1.1.2
        (P1ncPair (p1nc1V y.1.1.1 y.1.2) (fun w => (φp).symm (p1nc1Th y.1.2 w))
          (sdnl_cZ y.1.1.1))) y.1.1.2 D.lab (p1hhObj h y) := fun y hy => by
    rw [sdnl_cZ_eq hy, ← funext (p1nc1_U_eq (C := C) y.1.2)]
    exact p1hw_nf_C10 hL h hA y hy hthin
  obtain ⟨U, Λ, HS⟩ := p1hw_srcC hs1 hσ hN hA hρ1 hthin (q₀ := q.1) (p1hw_mem_L q h₁) h₂
    (p1hh_norm_lt q)
  have hsU := HS.src.far.mem
  have hx'n : ‖z.1.2‖ < D'.r := p1hf_norm_lt z
  obtain ⟨hz, e, f, he2, hf2, hcc, hl, rV, ru⟩ := p1hw_base_of_iso (T' := D'.A)
    (V' := fun y => p1NPre p1NLoc (p1NEta hB C.δ C.h0 C.hmono hDB z.1.2) (Sum.inl y))
    (u' := fun y => p1NPre p1NLoc (p1NEta hB C.δ C.h0 C.hmono hDB z.1.2) (Sum.inr y))
    (m' := fun y => D'.A.c (Sum.inl y : S22)) (n' := fun y => D'.A.c (Sum.inr y : S22))
    (HS.src.c_ne _ hsU) one_ne_zero (p1ncLN_surj D'.lab) (HS.main _ hsU) (HS.ghost _ hsU)
    (fun y => by rw [p1nc1Sc_one]) (fun _ => rfl) (NF q h₁)
    (by rw [p1ncPair_one]; exact p1hk4_nf_N h' z) h₂ hi
  obtain ⟨V, a', X, DD, CC, hVU, L⟩ := p1hw_liftN (p1csA2_isStdNeck C) (p1csA2_glueCharts C)
    (p1cc_s0A2 hs1) (p1ccD2 C) hB hDB hGC hσD hsB C.hδ0 hδ hW HS D'.A he2 hf2 hcc
    (hl.cases (p1ncLN_surj D'.lab)) (x₀' := z.1.2) rV ru (h'.nondeg hGC hsB hx'n)
    (N₂ := {y | ‖y‖ < D'.r}) (isOpen_lt continuous_norm continuous_const)
    (fun y hy => (hN' y hy).imp fun _ k => k.1) hx'n D'.spos
  refine ⟨V, scPair a' X, L.isOpen, L.mem,
    IsScSmooth.scPair (p1nsi_isScDomain L.isOpen) L.fst_smooth L.snd_smooth,
    Prod.ext (L.fst_base.trans hz.symm) L.snd_base, fun y hy _ => ?_, fun y y' hy hy' => ?_⟩
  · exact ⟨(mem_p1NO hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff).2
      ⟨(L.fst_lt y hy).2, L.proj y hy, L.mem_N y hy⟩, (L.fst_lt y hy).1⟩
  · have hyne : y.1.1.1 ≠ 0 := fun h0 => HS.src.c_ne _ (hVU hy) (p1pm_cZ_eq_zero.2 h0)
    have n2 := p1hk4_nf_N h' y'
    rw [hy'] at n2
    exact (L.rel _ hy).iso hl (NF y hyne) n2

set_option maxHeartbeats 1000000 in
-- the assembly of the source, the lift and the target
include hL hσ hsB hδ hW hN in
/-- **The lift of the isomorphisms from a chart at a nodal centre to a chart on the chain**, near a
point with `a = 0`. -/
theorem p1hw_isoLift_NC (q : OC) (z : ON) (hz : z.1.1 = 0)
    (hN' : P1hkNeck hB C.δ C.h0 C.hmono hDB D'.r)
    (hi : Nonempty ((p1hfObj h' z).Iso (p1hhObj h q))) :
    ∃ (U : Set ((EN) 0)) (G : (EN) 0 → (DC) 0), IsOpen U ∧ z.1 ∈ U ∧
      IsScSmooth (E := EN) (F := DC) U G ∧ G z.1 = q.1 ∧ (∀ y ∈ U, y ∈ ON → G y ∈ OC) ∧
      ∀ (y : ON) (y' : OC), y.1 ∈ U → y'.1 = G y.1 →
        Nonempty ((p1hfObj h' y).Iso (p1hhObj h y')) := by
  obtain ⟨hA, hthin, hρ1⟩ := p1hw_OK_flat h
  obtain ⟨h₁, h₂'⟩ := hi.elim fun f => p1hw_type_N (hL := hL) h h' q z f.symm
  have h₂ := h₂'.2 hz
  obtain ⟨ρ, hρ⟩ := p1hf_exists_flat D'.A
  have HS := p1hw_srcN hN' hρ (z₀ := z.1) hz (p1hf_norm_lt z)
  have hsU := HS.src.far.mem
  have NF : ∀ y : ON, P1hkNF (fun x => p1Mob (D'.A.c x)
        (P1ncPair (fun w => p1NPre p1NLoc (p1NEta hB C.δ C.h0 C.hmono hDB y.1.2) (Sum.inl w))
          (fun w => (φp).symm (p1NEta hB C.δ C.h0 C.hmono hDB y.1.2 (Sum.inr w))) 1 x))
      (p1hfGl D'.A stdCutoff y.1.1
        (P1ncPair (fun w => p1NPre p1NLoc (p1NEta hB C.δ C.h0 C.hmono hDB y.1.2) (Sum.inl w))
          (fun w => (φp).symm (p1NEta hB C.δ C.h0 C.hmono hDB y.1.2 (Sum.inr w))) 1))
      y.1.1 (p1ncLN D'.lab) (p1hfObj h' y) := fun y => by
    have e : P1ncPair
        (fun w => p1NPre p1NLoc (p1NEta hB C.δ C.h0 C.hmono hDB y.1.2) (Sum.inl w))
        (fun w => (φp).symm (p1NEta hB C.δ C.h0 C.hmono hDB y.1.2 (Sum.inr w))) 1 =
        p1NPre p1NLoc (p1NEta hB C.δ C.h0 C.hmono hDB y.1.2) := by
      refine Eq.trans (congrArg (fun u => P1ncPair _ u 1) (funext fun w => ?_))
        (p1ncPair_one (p1NPre p1NLoc (p1NEta hB C.δ C.h0 C.hmono hDB y.1.2)))
      exact (p1cc_ex_pt2 _).symm
    rw [e]
    exact p1hk4_nf_N h' y
  have ht := hthin _ h₁ (p1hh_lt₁ q)
  obtain ⟨-, e, f, he2, hf2, hcc, hl, rV, ru⟩ := p1hw_base_of_iso (T' := p1hwT10 hA q.1.1.1)
    (m := fun y => D'.A.c (Sum.inl y : S22)) (n := fun y => D'.A.c (Sum.inr y : S22))
    (m' := fun y => p1hfC (p1hhT1 D.A) q.1.1.1 y) (n' := fun y => p1hhCmp D.A 2 y)
    (HS.src.c_ne _ hsU) (nodeSa_c_ne_zero q.1.1.1) D.lab.surjective (HS.main _ hsU)
    (HS.ghost _ hsU) (fun y => by rw [p1hwT10_eq hA ht, p1nc1Sc_a]; rfl)
    (fun y => by rw [p1hwT10_eq hA ht]; rfl) (NF z) (p1hw_nf_C10 hL h hA q h₁ hthin) hz hi
  obtain ⟨N₂, hN₂, hadm, hNN⟩ := id hN
  obtain ⟨V, Y, DD, CC, hVU, L⟩ := p1hw_liftC hB hGC hsB hs1 hσ hL hDB hW hA hρ1 hthin HS he2 hf2
    (hl.cases D.lab.surjective) (q₀' := q.1) q.2 h₁ h₂ hcc rV ru
    (fun i hi => h.nondeg hσ hs1 hL (p1hh_norm_lt q) (by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hi))
    hN₂ (fun x hx => (hadm x hx).imp fun _ k => k.1) (hNN _ (p1hh_norm_lt q))
  refine ⟨V, Y, L.isOpen, L.mem, L.smooth, L.base, fun y hy _ => L.mem_O y hy,
    fun y y' hy hy' => ?_⟩
  have hne := L.fst_ne _ hy
  have R := L.rel _ hy
  rw [← hy'] at hne R
  exact R.iso hl (NF y) (p1hw_nf_C10 hL h hA y' hne hthin)

/-! ## 5. The local comparison -/

include hσ hδ hW hN hN' in
/-- **A chart at a twisted centre on the chain and a chart at a twisted nodal centre are locally
comparable** at every pair of isomorphic objects with a node. -/
theorem p1hw_locAt_CN (q : (p1hhUnif C isCutoff_stdCutoff h hs1 hL).O)
    (z : (p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff h' hsB).O)
    (hq : q.down.1.1.1 = 0 ∨ q.down.1.1.2 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hhUnif C isCutoff_stdCutoff h hs1 hL).obj q).1
      ((p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff h' hsB).obj z).1)) :
    P1zfLocAt (p1hhUnif C isCutoff_stdCutoff h hs1 hL).P
      (fun q => ((p1hhUnif C isCutoff_stdCutoff h hs1 hL).obj q).1)
      (p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff h' hsB).P
      (fun z => ((p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff h' hsB).obj
        z).1) q z := by
  obtain ⟨f⟩ := id hi
  obtain ⟨h₁, h2⟩ := p1hw_type_N (hL := hL) h h' q.down z.down f
  have h₂ := hq.resolve_left h₁
  obtain ⟨U, F, k1, k2, k3, k4, k5, k6⟩ := p1hw_isoLift_CN (hs1 := hs1) (hL := hL)
    h h' hσ hsB hδ hW hN q.down z.down h₂ hN' hi
  obtain ⟨U', G, m1, m2, m3, m4, m5, m6⟩ := p1hw_isoLift_NC (hs1 := hs1) (hL := hL)
    h h' hσ hsB hδ hW hN q.down z.down (h2.1 h₂) hN' (hi.map fun f => f.symm)
  exact p1hk4_locAt (p1hh_isScRetract C isCutoff_stdCutoff D) _
    (p1hf_isScRetract hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff D') _
    (ob₁ := fun q => p1hhObj h q.down) (ob₂ := fun z => p1hfObj h' z.down)
    univ_prod_univ univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h hs1 hL _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hf_iso_iff hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0
      isCutoff_stdCutoff h' hsB _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

include hσ hδ hW hN hN' in
/-- **A chart at a twisted nodal centre and a chart at a twisted centre on the chain are locally
comparable** at every pair of isomorphic objects with a node. -/
theorem p1hw_locAt_NC (q : (p1hhUnif C isCutoff_stdCutoff h hs1 hL).O)
    (z : (p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff h' hsB).O)
    (hz : z.down.1.1 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0
      isCutoff_stdCutoff h' hsB).obj z).1 ((p1hhUnif C isCutoff_stdCutoff h hs1 hL).obj q).1)) :
    P1zfLocAt (p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff h' hsB).P
      (fun z => ((p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff h' hsB).obj
        z).1) (p1hhUnif C isCutoff_stdCutoff h hs1 hL).P
      (fun q => ((p1hhUnif C isCutoff_stdCutoff h hs1 hL).obj q).1) z q := by
  obtain ⟨f⟩ := id hi
  have h₂ := (p1hw_type_N (hL := hL) h h' q.down z.down f.symm).2.2 hz
  obtain ⟨U, F, k1, k2, k3, k4, k5, k6⟩ := p1hw_isoLift_CN (hs1 := hs1) (hL := hL)
    h h' hσ hsB hδ hW hN q.down z.down h₂ hN' (hi.map fun f => f.symm)
  obtain ⟨U', G, m1, m2, m3, m4, m5, m6⟩ := p1hw_isoLift_NC (hs1 := hs1) (hL := hL)
    h h' hσ hsB hδ hW hN q.down z.down hz hN' hi
  exact p1hk4_locAt (p1hf_isScRetract hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 isCutoff_stdCutoff D')
    _ (p1hh_isScRetract C isCutoff_stdCutoff D) _
    (ob₁ := fun z => p1hfObj h' z.down) (ob₂ := fun q => p1hhObj h q.down)
    univ_prod_univ univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hf_iso_iff hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0
      isCutoff_stdCutoff h' hsB _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h hs1 hL _ _).1 hx))
    m1 m2 m3 m4 m5 (fun x x' hx hx' => m6 x.down x'.down hx hx') k1 k2 k3 k5
    fun x x' hx hx' => k6 x.down x'.down hx hx'

end Pair

end GWMemoir
