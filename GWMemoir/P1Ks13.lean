import GWMemoir.P1Ks12
import GWMemoir.P1Ks5
import GWMemoir.P1Kt5

/-!
# `Z` and its polyfold structure do not depend on `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 1.7, 3.13 and
1.12, for genus `0`, three marked points, the target `(S², J)` and the class `[ℙ¹]`.  Let `J` be a
smooth almost complex structure compatible with `ω` and `ψ : (S², jStd) → (S², J)` biholomorphic.

* `p1ks_locN`, `p1ks_locT`, `p1ks_locC`: two charts of the same kind are locally comparable through
  a diffeomorphism `ψ` at two nodal points `q`, `q'` with `obj'(q') ≅ ψ ∘ obj(q)`;
* `p1ks_form_push`: `ψ ∘ α` has the type of `α`;
* `p1ks_exists_loc`: for every `α` there are charts at `α` and at `ψ ∘ α` which are locally
  comparable through `ψ`;
* **`p1ks_loc_all`**: all pairs of charts of the family `p1hiFam` are locally comparable through `ψ`
  at all pairs of points with `obj'(q') ≅ ψ ∘ obj(q)`;
* `P1ksDiff U hJ`: the bijection `[α] ↦ [ψ ∘ α]` of `Z` is a homeomorphism, and it is an
  sc-diffeomorphism in the charts; **`p1ks_diff`**: this holds for every compatible `J` and every
  `ψ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

/-! ## 1. The charts at the nodal points -/

section N

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA δ h0 hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A}
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB δ h0 hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B}
  {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hfDat}

/-- **Two charts with one node** at two nodal points related by `ψ`. -/
theorem p1ks_locN (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hψ : P1ksHas ψ (δ 0))
    (hψ' : P1ksHas ψ.symm (δ 0)) (hs1 : ∀ j, A.s0 j = 1) (hsB : ∀ j, B.s0 j = 1)
    (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)
    (h : P1hfOK hA δ h0 hmono hD D) (h' : P1hfOK hB δ h0 hmono hDB D')
    (hN : P1hkNeck hA δ h0 hmono hD D.r) (hN' : P1hkNeck hB δ h0 hmono hDB D'.r)
    (q : (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h hs1).O)
    (q' : (p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB).O) (hq : q.down.1.1 = 0)
    (hq' : q'.down.1.1 = 0) (hi : P1ksRel ψ (p1hfObj h q.down) (p1hfObj h' q'.down)) :
    P1ksLocAt ψ (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h hs1).P
      (fun q => ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h hs1).obj q).1)
      (p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB).P
      (fun q => ((p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB).obj q).1) q q' := by
  obtain ⟨V, F, k1, k2, k3, k4, k5, k6⟩ :=
    p1ks_isoLiftN ψ hs1 hsB hδ hW h h' hN hN' q.down q'.down hq hψ hi
  obtain ⟨V', G, m1, m2, m3, m4, m5, m6⟩ :=
    p1ks_isoLiftN ψ.symm hsB hs1 hδ hW h' h hN' hN q'.down q.down hq' hψ' (hi.symm ψ)
  exact p1ks_locAt (p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ D) _
    (p1hf_isScRetract hB δ h0 hmono hDB hGC hσD hδ0 hβ D') _ ψ hψ
    (ob₁ := fun q => p1hfObj h q.down) (ob₂ := fun q => p1hfObj h' q.down) univ_prod_univ
    univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hf_iso_iff hA δ h0 hmono hD hG hσ hδ0 hβ h hs1 _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hf_iso_iff hB δ h0 hmono hDB hGC hσD hδ0 hβ h' hsB _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

end N

section T

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hE : P1TripObjE0 C}
  (hEc : P1TripEc C) {h1 : ∀ j, (ntA2 C).s0 j = 1} {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D')
  {hδ : ∀ m, C.δ m < 2 * Real.pi} {κw Dw : ℝ} {hW : P1ndtWt C.δ κw Dw}

include hEc h1 hδ hW in
/-- **Two charts at the triple points** at a nodal point `q` and a point `q'` related by `ψ`. -/
theorem p1ks_locT (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hψ : P1ksHas ψ (C.δ 0))
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hN' : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
    (q : (p1hgUnif C hle hE h1 hβ h).O) (q' : (p1hgUnif C hle hE h1 hβ h').O)
    (hq : q.down.1.1.2 = 0)
    (hi : P1ksRel ψ (p1hgObj h (p1hgParC hle hE q.down)) (p1hgObj h' (p1hgParC hle hE q'.down))) :
    P1ksLocAt ψ (p1hgUnif C hle hE h1 hβ h).P (fun q => ((p1hgUnif C hle hE h1 hβ h).obj q).1)
      (p1hgUnif C hle hE h1 hβ h').P (fun q => ((p1hgUnif C hle hE h1 hβ h').obj q).1) q q' := by
  obtain ⟨hq', U, F, k1, k2, k3, k4, k5, k6⟩ :=
    p1ks_isoLiftT (h1 := h1) (hδ := hδ) (hW := hW) hEc h h' hN hN' q.down q'.down hq hi
  obtain ⟨-, U', G, m1, m2, m3, m4, m5, m6⟩ :=
    p1ks_isoLiftT (h1 := h1) (hδ := hδ) (hW := hW) hEc h' h hN' hN q'.down q.down hq' (hi.symm ψ)
  exact p1ks_locAt (p1hg_isScRetract C hβ D) _ (p1hg_isScRetract C hβ D') _ ψ hψ
    (ob₁ := fun q => p1hgObj h (p1hgParC hle hE q.down))
    (ob₂ := fun q => p1hgObj h' (p1hgParC hle hE q.down)) univ_prod_univ univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hg_iso_iff C hle hE h1 hβ h _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hg_iso_iff C hle hE h1 hβ h' _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

end T

section C

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

include hσ h1 hL hW in
/-- **Two charts on the chain of three spheres** at two points over `a₁ = a₂ = 0` related by `ψ`,
for radii below a bound `ρ` which depends on `ψ`. -/
theorem p1ks_locC (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hψ : P1ksHas ψ (C.δ 0)) :
    ∃ ρ > 0, ∀ (D D' : P1hhDat) (h : P1hhOK C D) (h' : P1hhOK C D'),
    D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    ∀ (q : (p1hhUnif C hβ h h1 hL).O) (q' : (p1hhUnif C hβ h' h1 hL).O),
      q.down.1.1 = 0 → q'.down.1.1 = 0 → P1ksRel ψ (p1hhObj h q.down) (p1hhObj h' q'.down) →
      P1ksLocAt ψ (p1hhUnif C hβ h h1 hL).P (fun q => ((p1hhUnif C hβ h h1 hL).obj q).1)
        (p1hhUnif C hβ h' h1 hL).P (fun q => ((p1hhUnif C hβ h' h1 hL).obj q).1) q q' := by
  obtain ⟨ρ, hρ, key⟩ := p1ks_isoLiftC hσ h1 hL hW hβ ψ
  obtain ⟨ρ', hρ', key'⟩ := p1ks_isoLiftC hσ h1 hL hW hβ ψ.symm
  refine ⟨min ρ ρ', lt_min hρ hρ', fun D D' h h' hr hr' hl q q' hq hq' hi => ?_⟩
  obtain ⟨V, F, k1, k2, k3, k4, k5, k6⟩ := key D D' h h' (hr.trans (min_le_left _ _))
    (hr'.trans (min_le_left _ _)) hl q.down q'.down (congrArg Prod.fst hq) (congrArg Prod.snd hq) hi
  obtain ⟨V', G, m1, m2, m3, m4, m5, m6⟩ := key' D' D h' h (hr'.trans (min_le_right _ _))
    (hr.trans (min_le_right _ _)) (p1hv5_swap hl) q'.down q.down (congrArg Prod.fst hq')
    (congrArg Prod.snd hq') (hi.symm ψ)
  exact p1ks_locAt (p1hh_isScRetract C hβ D) _ (p1hh_isScRetract C hβ D') _ ψ hψ
    (ob₁ := fun q => p1hhObj h q.down) (ob₂ := fun q => p1hhObj h' q.down) univ_prod_univ
    univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h h1 hL _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h' h1 hL _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

end C

/-! ## 2. The maps `ψ ∘ α` -/

section Push

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-- `ψ ∘ α` is related to `α`. -/
lemma p1ks_rel_push (α : StableMap omS2 3 3 p1zfd) : P1ksRel U.ψ α (p1hqPush U hJ α) :=
  ⟨NodalSurface.Iso.refl _, fun _ => rfl⟩

include hJ in
lemma p1ks_has : P1ksHas U.ψ p1zfd := fun α => ⟨_, p1ks_rel_push U hJ α⟩

include hJ in
lemma p1ks_has_symm : P1ksHas U.ψ.symm p1zfd := fun α =>
  ⟨p1ksPull U hJ α, NodalSurface.Iso.refl _, fun _ => rfl⟩

/-- **The relation is `β ≅ ψ ∘ α`.** -/
lemma p1ks_rel_iff_push (α β : StableMap omS2 3 3 p1zfd) :
    P1ksRel U.ψ α β ↔ Nonempty ((p1hqPush U hJ α).Iso β) :=
  ⟨fun h => (p1ks_rel_push U hJ α).iso U.ψ h, fun h => (p1ks_rel_push U hJ α).iso_right h⟩

/-- **`ψ ∘ α` has the type of `α`.** -/
theorem p1ks_form_push {t : P1hcTy} {α : StableMap omS2 3 3 p1zfd} (h : P1hcForm t α) :
    P1hcForm t (p1hqPush U hJ α) := by
  obtain ⟨D, x₀, hd, M, hF⟩ := h
  have hr : P1jcReg D 3 p1zfd fun y => U.ψ (M.u y) :=
    M.reg.comp le_rfl p1hq_d_pos.le U.smooth
  have hA : ∀ x, D.area omS2 (fun y => U.ψ (M.u y)) x = D.area omS2 M.u x :=
    U.area hJ (hr.adm le_rfl p1hq_d_pos p1hq_d_le)
  exact ⟨D, x₀, hd,
    { u := fun y => U.ψ (M.u y)
      reg := hr
      matching := fun x y h => congrArg U.ψ (M.matching x y h)
      main := (hA x₀).trans M.main
      ghost := fun x hx => (hA x).trans (M.ghost x hx) },
    (p1ks_iso_iff U hJ α (M.toMap hd.stable)).2 hF⟩

end Push

/-! ## 3. All pairs of charts -/

section All

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)
  {B : P1hiBase} (Q : P1hiExt B)

include hJ in
/-- **Charts at `α` and at `ψ ∘ α` which are locally comparable through `ψ`.** -/
theorem p1ks_exists_loc {α β : p1hmZCat.Obj} (hαβ : P1ksRel U.ψ α.1 β.1) :
    ∃ (i j : P1hiIdx B Q) (x : (p1hiFam i).O) (y : (p1hiFam j).O),
      Nonempty (StableMap.Iso α.1 ((p1hiFam i).obj x).1) ∧
      Nonempty (StableMap.Iso β.1 ((p1hiFam j).obj y).1) ∧
      P1ksLocAt U.ψ (p1hiFam i).P (fun x => ((p1hiFam i).obj x).1) (p1hiFam j).P
        (fun x => ((p1hiFam j).obj x).1) x y := by
  have hψ := p1ks_has U hJ
  have hψ' := p1ks_has_symm U hJ
  have hR : ∀ {γ γ' : StableMap omS2 3 3 p1zfd}, Nonempty (α.1.Iso γ) → Nonempty (β.1.Iso γ') →
      P1ksRel U.ψ γ γ' := fun h h' =>
    (hαβ.iso_left (h.map fun f => f.symm)).iso_right h'
  obtain ⟨u, hu⟩ := p1hs_countable
  obtain ⟨rN, hrN, hNc⟩ := p1hi_exists_Nc B
  obtain ⟨rT, hrT, hTc⟩ := p1hi_exists_Tc B
  obtain ⟨rC, hrC, hCc⟩ := p1hi_exists_Cc B
  obtain ⟨ρ, hρ, hC⟩ := p1ks_locC B.C_hσ B.C_h1 B.C_hL (p1hi_ndtWt : P1ndtWt B.CC.δ 1 Real.pi)
    isCutoff_stdCutoff U.ψ hψ
  have qN := (p1hiSmN_of_rad (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
    (Q := P1hiNc B) hrN fun r _ h => hNc r h).and _ _ _ _ _ Q.smN
  have qT := (p1hiSmT_of_rad B.CT (Q := P1hiTc B) hrT one_pos fun r t _ h _ h' =>
    hTc r h t h').and _ Q.smT
  have qC := (p1hiSmC_of_rad B.CC (Q := fun r => P1hiCc B r ∧ r ≤ ρ) (lt_min hrC hρ) fun r _ h =>
    ⟨hCc r (h.trans (min_le_left _ _)), h.trans (min_le_right _ _)⟩).and _ Q.smC
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  obtain ⟨hg', hc'⟩ := p1hmZ_mem.1 β.2
  obtain ⟨t, ht, -⟩ := p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le hg hc
  have ht' : P1hcForm t β.1 := by
    obtain ⟨f⟩ := (p1ks_rel_iff_push U hJ _ _).1 hαβ
    exact (p1ks_form_push U hJ ht).of_iso f
  cases t with
  | sm =>
    have hn : ∀ {γ : StableMap omS2 3 3 p1zfd}, P1hcForm .sm γ → γ.dom.nodes = ∅ := by
      rintro γ ⟨D, x₀, hd, M, ⟨F⟩⟩
      cases hd
      have h1 := F.φ.nodes
      have h2 : (M.toMap (P1hcDom.stable P1hcDom.sm)).dom.nodes = ∅ := rfl
      rw [h2] at h1
      exact image_eq_empty.1 h1
    obtain ⟨n, m, z, hz⟩ := hu p1zfd α.1 hg (hn ht) hc p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    obtain ⟨n', m', z', hz'⟩ := hu p1zfd β.1 hg' (hn ht') hc' p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    exact ⟨.sm (u n) (m + 1) (Nat.cast_add_one_pos m), .sm (u n') (m' + 1)
      (Nat.cast_add_one_pos m'),
      z, z', hz, hz', p1ks_loc_sm U.ψ hψ (p1hiCen (u n)) (p1hiCen (u n'))
        (Nat.cast_add_one_pos m) (Nat.cast_add_one_pos m') z z' (hR hz hz')⟩
  | nod s =>
    obtain ⟨TN, -, okN, covN⟩ := p1hi_countable_nod (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff
      (fun j => (B.N_h1 j).ge) (B.CN.hδ 0) qN
    obtain ⟨D, hD, h, x, -, h0, hx⟩ := covN ht
    obtain ⟨D', hD', h', x', -, h0', hx'⟩ := covN ht'
    exact ⟨.N D h (okN _ hD).2.1 (okN _ hD).2.2, .N D' h' (okN _ hD').2.1 (okN _ hD').2.2,
      ULift.up x, ULift.up x', hx, hx', p1ks_locN U.ψ hψ hψ' B.N_h1 B.N_h1 p1mob8CT.hδ p1hi_ndtWt
        h h' (okN _ hD).2.1.rad.neck (okN _ hD').2.1.rad.neck (ULift.up x) (ULift.up x') h0 h0'
        (hR hx hx')⟩
  | trip =>
    obtain ⟨TT, -, okT, covT⟩ := p1hi_countable_trip B.CT B.T_hle B.T_hσ B.T_hE B.T_h1
      isCutoff_stdCutoff qT
    obtain ⟨D, hD, h, x, h0, hx⟩ := covT ht
    obtain ⟨D', hD', h', x', -, hx'⟩ := covT ht'
    exact ⟨.T D h (okT _ hD).2.1 (okT _ hD).2.2, .T D' h' (okT _ hD').2.1 (okT _ hD').2.2,
      ULift.up x, ULift.up x', hx, hx', p1ks_locT (h1 := B.T_h1) (hδ := p1mob8CT.hδ)
        (hW := p1hi_ndtWt) B.T_hEc h h'
        U.ψ hψ (okT _ hD).2.1.rad.neck (okT _ hD').2.1.rad.neck (ULift.up x) (ULift.up x') h0
        (hR hx hx')⟩
  | chain s =>
    obtain ⟨TC, -, okC, covC⟩ := p1hi_countable_chain B.CC B.C_hL B.C_hσ isCutoff_stdCutoff qC
    obtain ⟨D, hD, h, x, -, h0, hx⟩ := covC ht
    obtain ⟨D', hD', h', x', -, h0', hx'⟩ := covC ht'
    have hl : D'.lab ≠ Equiv.swap 0 1 * D.lab := by
      obtain ⟨m, e⟩ := (okC _ hD).2.1
      obtain ⟨m', e'⟩ := (okC _ hD').2.1
      rw [e, e']; exact p1hv9_tau_ne m m'
    exact ⟨.C D h (okC _ hD).2.1 (okC _ hD).2.2.1.1 (okC _ hD).2.2.2,
      .C D' h' (okC _ hD').2.1 (okC _ hD').2.2.1.1 (okC _ hD').2.2.2, ULift.up x, ULift.up x', hx,
      hx', hC D D' h h' (okC _ hD).2.2.1.2 (okC _ hD').2.2.1.2 hl (ULift.up x) (ULift.up x') h0 h0'
        (hR hx hx')⟩

variable {Q}

include hJ in
/-- **All pairs of charts are locally comparable through `ψ`**: for charts `i`, `j` of the family
and points `q`, `q'` with `obj_j(q') ≅ ψ ∘ obj_i(q)` there is an sc-diffeomorphism `τ` of a
neighbourhood of `q` onto a neighbourhood of `q'` with `τ q = q'` and `obj_j(τ x) ≅ ψ ∘ obj_i(x)`.
The hypothesis is the bound `P1kcNk` of the radii at the second node of the chain, under which the
transition maps are sc-smooth. -/
theorem p1ks_loc_all (hQ : P1kcNk Q) (i j : P1hiIdx B Q) (q : (p1hiFam i).O) (q' : (p1hiFam j).O)
    (hi : P1ksRel U.ψ ((p1hiFam i).obj q).1 ((p1hiFam j).obj q').1) :
    P1ksLocAt U.ψ (p1hiFam i).P (fun x => ((p1hiFam i).obj x).1) (p1hiFam j).P
      (fun x => ((p1hiFam j).obj x).1) q q' := by
  obtain ⟨i₀, j₀, x, y, hx, hy, L⟩ := p1ks_exists_loc U hJ Q (α := (p1hiFam i).obj q)
    (β := (p1hiFam j).obj q') hi
  have h₁ : P1zfLocAt (p1hiFam i).P (fun x => ((p1hiFam i).obj x).1) (p1hiFam i₀).P
      (fun x => ((p1hiFam i₀).obj x).1) q x := p1kc_locT₂ hQ hQ i i₀ q x hx
  have h₂ : P1zfLocAt (p1hiFam j₀).P (fun x => ((p1hiFam j₀).obj x).1) (p1hiFam j).P
      (fun x => ((p1hiFam j).obj x).1) y q' :=
    p1kc_locT₂ hQ hQ j₀ j y q' (hy.map fun f => f.symm)
  exact L.change h₁ h₂

end All

/-! ## 4. The space `Z` -/

section Z

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)
  {B : P1hiBase} {Q : P1hiExt B}

/-- `[β] = [ψ ∘ α]` means that `β` is related to `α`. -/
lemma p1ks_orb_iff (i j : P1hiIdx B Q) (q : (p1hiFam i).O) (q' : (p1hiFam j).O) :
    p1ksOrb U hJ (p1hmπ p1hiFam i q) = p1hmπ p1hiFam j q' ↔
      P1ksRel U.ψ ((p1hiFam i).obj q).1 ((p1hiFam j).obj q').1 := by
  refine Iff.trans ?_ (p1ks_rel_iff_push U hJ _ _).symm
  exact p1hm_π_iff (α := p1ksObj U hJ ((p1hiFam i).obj q)) (β := (p1hiFam j).obj q')

variable (B Q) in
/-- **`[α] ↦ [ψ ∘ α]` as a map of the space `Z` with its charts** `p1hiFam B Q`:

* `homeo`: it is a homeomorphism of `Z` for the topology `p1hmTop` of the charts;
* `chart`: for all charts `i`, `j` and all points `q`, `q'` with `[ψ ∘ obj_i(q)] = [obj_j(q')]`
  there are an open neighbourhood `V` of `q`, a map `τ` with `τ q = q'` which is an
  sc-diffeomorphism of `V` onto the open set `τ(V)`, such that `[ψ ∘ obj_i(x)] = [obj_j(τ x)]` for
  `x ∈ V`. -/
structure P1ksDiff : Prop where
  homeo : @IsHomeomorph _ _ (p1hmTop (p1hiFam (B := B) (Q := Q)))
    (p1hmTop (p1hiFam (B := B) (Q := Q))) (p1ksOrb U hJ)
  chart : ∀ (i j : P1hiIdx B Q) (q : (p1hiFam i).O) (q' : (p1hiFam j).O),
    p1ksOrb U hJ (p1hmπ p1hiFam i q) = p1hmπ p1hiFam j q' →
    ∃ (V : Set (p1hiFam i).O) (τ : (p1hiFam i).O → (p1hiFam j).O)
      (g : (p1hiFam j).O → (p1hiFam i).O), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
      (∀ x ∈ V, p1ksOrb U hJ (p1hmπ p1hiFam i x) = p1hmπ p1hiFam j (τ x)) ∧
      (p1hiFam i).P.IsScDiffeoOn (p1hiFam j).P τ g V (τ '' V)

/-- **The bijection `[α] ↦ [ψ ∘ α]` of the space of all stable maps is a homeomorphism and an
sc-diffeomorphism in the charts**, for every compatible `J` and every biholomorphic
`ψ : (S², jStd) → (S², J)`, for every base `B` and every family of charts with the bound `P1kcNk` of
the radii. -/
theorem p1ks_diff (hQ : P1kcNk Q) : P1ksDiff U hJ B Q := by
  have hch : ∀ (i j : P1hiIdx B Q) (q : (p1hiFam i).O) (q' : (p1hiFam j).O),
      p1ksOrb U hJ (p1hmπ p1hiFam i q) = p1hmπ p1hiFam j q' →
      ∃ (V : Set (p1hiFam i).O) (τ : (p1hiFam i).O → (p1hiFam j).O)
        (g : (p1hiFam j).O → (p1hiFam i).O), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
        (∀ x ∈ V, p1ksOrb U hJ (p1hmπ p1hiFam i x) = p1hmπ p1hiFam j (τ x)) ∧
        (p1hiFam i).P.IsScDiffeoOn (p1hiFam j).P τ g V (τ '' V) := fun i j q q' h => by
    obtain ⟨V, τ, g, hV, hq, hτ, hr, hd⟩ :=
      p1ks_loc_all U hJ hQ i j q q' ((p1ks_orb_iff U hJ i j q q').1 h)
    exact ⟨V, τ, g, hV, hq, hτ, fun x hx => (p1ks_orb_iff U hJ i j x (τ x)).2 (hr x hx), hd⟩
  have hcov : ∀ z : p1hmZCat.OrbitSpace, ∃ (i : P1hiIdx B Q) (x : (p1hiFam i).O),
      p1hmπ p1hiFam i x = z := fun z => by
    obtain ⟨α, rfl⟩ := Quotient.exists_rep z
    obtain ⟨i, x, hx, -⟩ := p1kt_rep B Q α
    exact ⟨i, x, (p1hm_π_iff.2 hx).symm⟩
  let _ := p1hmTop (p1hiFam (B := B) (Q := Q))
  refine ⟨?_, hch⟩
  have h1 : Continuous (p1ksOrb U hJ) := continuous_def.2 fun W hW =>
    p1hm_isOpen_iff.2 fun i => isOpen_iff_forall_mem_open.2 fun q hq => by
      obtain ⟨j, q', hq'⟩ := hcov (p1ksOrb U hJ (p1hmπ p1hiFam i q))
      obtain ⟨V, τ, g, hV, hqV, hτ, hr, hd⟩ := hch i j q q' hq'.symm
      refine ⟨V ∩ τ ⁻¹' (p1hmπ p1hiFam j ⁻¹' W), fun x hx => ?_,
        hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hV (p1hm_isOpen_iff.1 hW j), hqV, ?_⟩
      · change p1ksOrb U hJ (p1hmπ p1hiFam i x) ∈ W
        rw [hr x hx.1]; exact hx.2
      · change p1hmπ p1hiFam j (τ q) ∈ W
        rw [hτ, hq']; exact hq
  have h2 : IsOpenMap (p1ksOrb U hJ) := fun W hW => by
    refine p1hm_isOpen_iff.2 fun j => isOpen_iff_forall_mem_open.2 fun q' hq' => ?_
    obtain ⟨z, hz, e⟩ := hq'
    obtain ⟨i, q, rfl⟩ := hcov z
    obtain ⟨V, τ, g, hV, hqV, hτ, hr, hd⟩ := hch i j q q' e
    have hd' := hd.restrict (hV.inter (p1hm_isOpen_iff.1 hW i)) inter_subset_left
    rw [← hd'.image_eq] at hd'
    refine ⟨τ '' (V ∩ p1hmπ p1hiFam i ⁻¹' W), ?_, hd'.isOpen_target, q, ⟨hqV, hz⟩, hτ⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx.2, hr x hx.1⟩
  exact ⟨h1, h2, (p1ksOrb U hJ).bijective⟩

end Z

end GWMemoir
