import GWMemoir.P1Hw3
import GWMemoir.P1Hv2

/-!
# The lift at isomorphic objects, and the maps into the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 and
Proposition 3.39 (pp. 73, 94), near an object with one node whose ghost sphere carries the three
marked points, for families of twists.

* **`p1hw_exists_lift`**: the lift `GWMemoir.p1hw_lift_full` from an isomorphism of two objects in
  normal form;
* `P1hwNkC C r`: the glued sections of the chain with `|ξ| < r` have a small reading at the first
  node, for all `a₂`; `p1hw_exists_nkC`: such an `r > 0` exists (it does not depend on a twist);
* `p1hw_src_C`, `p1hw_src_T`: the two kinds of charts as sources of a lift;
* **`p1hw_tgt_C`**, **`p1hw_tgt_T`**: the maps into the sets of the charts given by a lift.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The lift from an isomorphism -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

include hGA hs1 hsB hδ0 hδ hW in
/-- **The lift near a point over `a = 0`** of a source family which is isomorphic there to a target
section, for the target marks `m(K)`. -/
theorem p1hw_exists_lift {m : ℂ → Fin 3 → ℂ} (hm : P1tcMk m) {T : Q → P1hdTw twoSpheres}
    {T' : ℂ → P1hdTw twoSpheres} {Λ : Set Q} {Λ' : Set ℂ} {ρ ρ' : ℝ} (HT : P1hwTw T Λ ρ)
    (HT' : P1hwTw T' Λ' ρ') {Cm Cm' : S2 → p1Conf3} (hCs : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ Cm)
    (hCs' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ Cm')
    (hCm : ∀ κ ∈ Λ, ∀ y : S2, (T κ).c (Sum.inl y) = Cm y)
    (hCm' : ∀ κ ∈ Λ', ∀ y : S2, (T' κ).c (Sum.inl y) = Cm' y) {S : ScBanach}
    {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {l : S 0 → Q} (hls : IsScSmooth (F := ScBanach.const Q) Us l) (hlΛ : ∀ s ∈ Us, l s ∈ Λ)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {w : S 0 → Fin 3 → ℂ} (hws : IsScSmooth (F := ScBanach.const (Fin 3 → ℂ)) Us w)
    (hadm : ∀ s ∈ Us, P1tcNk hA hD (x s))
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (ha₀ : a s₀ = 0) {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hx₀' : P1tcNk hB hDB x₀') (hη : ηB x₀' (Sum.inl (pt 0)) = 0)
    (hn : ∀ q, P1hgSl q → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hB δ h0 hmono hDB Cm' x₀') q))
    {a' K₀ : ℂ} (hK₀ : K₀ ≠ 0) (hKΛ : K₀ ∈ Λ') {d : ℝ} {α α' : StableMap omS2 3 3 d}
    {E E' : S2 → S2} (H : P1hwNF (p1hfMap0 (T (l s₀)) (ηA (x s₀))) E (a s₀) (w s₀) α)
    (H' : P1hwNF (p1hfMap0 (T' K₀) (ηB x₀')) E' a' (m K₀) α')
    (hiso : Nonempty (α.Iso α')) :
    a' = 0 ∧ ∃ N₂ V P K X, V ⊆ Us ∧
      P1hwLift hA hD hB hDB hGC hσD hβ m T T' Λ' N₂ a l x w s₀ x₀' K₀ V P K X := by
  obtain ⟨g⟩ := hiso
  obtain ⟨ha', e, f, he, hf, hmk, r1, r2⟩ := p1hw_rel_of_iso H H' ha₀ g
  have hne : ∀ i : Fin 3, i ≠ 2 → p1Mob e (pt i) ≠ pt 2 := fun i hi h =>
    hi (pt_injective (p1Mob_injective e (h.trans he.symm)))
  have hrel : ∀ y, p1hk1U hB δ h0 hmono hDB Cm' x₀' y =
      p1hk1U hA δ h0 hmono hD Cm (x s₀) (p1Mob e y) := fun y => by
    rw [p1hk1U, p1hk1U, ← hCm' _ hKΛ, ← hCm _ (hlΛ _ hs₀)]; exact r1 y
  have key : ∀ i : Fin 3, i ≠ 2 → P1hgSl (pt i) → ∃ (U : Set ((p1NEuSc hA δ h0 hmono hD) 0))
      (W : (p1NEuSc hA δ h0 hmono hD) 0 → ℂ), IsOpen U ∧ x s₀ ∈ U ∧
        IsScSmooth (F := ScBanach.const ℂ) U W ∧ p1ttU (W (x s₀)) = p1Mob e (pt i) ∧
        ∀ y ∈ U, p1hk1U hA δ h0 hmono hD Cm y (p1ttU (W y)) =
          p1hk1U hB δ h0 hmono hDB Cm' x₀' (pt i) := fun i hi hq =>
    p1hk2_moved hA δ h0 hmono hD hGA hs1 hCs (hne i hi) (hrel (pt i)).symm
      (p1hk3_inj_comp (e := e) (P := pt i) rfl hrel
        (p1hk2_mdiff hB δ h0 hmono hDB hGC hsB hCs' x₀' fun h => hi (pt_injective h)) (hn _ hq))
  obtain ⟨U₀, W₀, hU₀, hx₀, hW₀, b0, hv0⟩ := key 0 (by decide) (Or.inl rfl)
  obtain ⟨U₁, W₁, hU₁, hx₁, hW₁, b1, hv1⟩ := key 1 (by decide) (Or.inr rfl)
  obtain ⟨N₂, hN₂, hxN, hN⟩ := p1tc1_nbhd hB hDB hsB hx₀'
  set U' : Set (S 0) := Us ∩ x ⁻¹' (U₀ ∩ U₁) with hU'
  have hU'o : IsOpen U' :=
    (hxs 0).continuousOn_base.isOpen_inter_preimage hUs (hU₀.inter hU₁)
  have hU'd := p1nsi_isScDomain hU'o
  have hsub : U' ⊆ Us := inter_subset_left
  have hx' := hxs.of_subset hU'd hsub
  obtain ⟨V, P, K, X, hV, L⟩ := p1hw_lift_full hA hD hGA hs1 hB hDB hGC hσD hsB hδ0 hδ hW hβ hm
    HT HT' hCm hCm' hU'o (has.of_subset hU'd hsub) (hls.of_subset hU'd hsub)
    (fun s hs => hlΛ s hs.1) hx' (hws.of_subset hU'd hsub)
    (hW₀.comp hU'd (p1nsi_isScDomain hU₀) hx' fun s hs => hs.2.1)
    (hW₁.comp hU'd (p1nsi_isScDomain hU₁) hx' fun s hs => hs.2.2)
    (fun s hs => (hv0 _ hs.2.1).trans (p1hu1U_sigma hB δ h0 hmono hDB (pt 0) Cm' hη))
    (fun s hs => (hv1 _ hs.2.2).trans (p1hk1U_sigma hB δ h0 hmono hDB Cm' x₀'))
    ⟨hs₀, hx₀, hx₁⟩ ha₀ hK₀ hKΛ he hf r1 r2 b0 b1 hmk (fun s hs => hadm s hs.1) hN₂ hN hxN
  exact ⟨ha', N₂, V, P, K, X, hV.trans hsub, L⟩

end Lift

/-! ## 2. The charts on the chain -/

section Corner

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

set_option quotPrecheck false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The glued sections with `|ξ| < r` have a small reading at the first node**, for all `a₂`. -/
def P1hwNkC (r : ℝ) : Prop := ∀ (ξ : (ntEuSc C) 0) (a : ℂ) (v : (p1ccE1 C) 0),
  ‖ξ‖ < r → p1ccEt1 C v = p1tcGs a (ntocEta C ξ) →
    P1tcNk (p1csA1_isStdNeck C) (p1ccD1 C) v

variable {C} in
lemma P1hwNkC.mono {r r' : ℝ} (h : P1hwNkC C r) (hr : r' ≤ r) : P1hwNkC C r' :=
  fun ξ a v hξ => h ξ a v (hξ.trans_le hr)

include hσ hs1 in
/-- **Such a radius exists**; it depends only on the atlas. -/
theorem p1hw_exists_nkC : ∃ r > 0, P1hwNkC C r := by
  obtain ⟨r, hr, h⟩ := p1tc1_good_C C hσ hs1 p1Std
  exact ⟨r, hr, fun ξ a v hξ hv => (h ξ a v hξ hv).1⟩

include hσ hs1 in
/-- **A chart on the chain as a source**, near a point with `a₂ ≠ 0`. -/
theorem p1hw_src_C (τ : Equiv.Perm (Fin 3)) {r : ℝ} (hr : P1hwNkC C r)
    {q₀ : (DC) 0} (h₂ : q₀.1.2 ∈ t4kΛ) (hq : ‖q₀.2‖ < r) :
    ∃ (Us : Set ((DC) 0)) (x : (DC) 0 → (p1ccE1 C) 0), IsOpen Us ∧ q₀ ∈ Us ∧
      IsScSmooth (F := ScBanach.const ℂ) Us (fun q => q.1.1) ∧
      IsScSmooth (F := ScBanach.const ℂ) Us (fun q => q.1.2) ∧ IsScSmooth Us x ∧
      IsScSmooth (F := ScBanach.const (Fin 3 → ℂ)) Us (fun q => p1tcMC τ (sdnl_cZ q.1.2)) ∧
      ∀ q ∈ Us, q.1.2 ∈ t4kΛ ∧ P1tcNk (p1csA1_isStdNeck C) (p1ccD1 C) (x q) ∧
        p1ccEt1 C (x q) = p1tcGs q.1.2 (ntocEta C q.2) := by
  obtain ⟨B, hBo, haB, hBΛ, G, hG, hGe⟩ := p1tc1_exists_glue C hσ hs1 h₂
  set Us : Set ((DC) 0) := {q | q.1.2 ∈ B ∧ ‖q.2‖ < r} with hUs
  have hUo : IsOpen Us := (hBo.preimage (continuous_snd.comp continuous_fst)).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hUd : IsScDomain (DC) Us := p1nsi_isScDomain hUo
  have hf : IsScSmooth (E := DC) (F := ScBanach.const (ℂ × ℂ)) Us fun q => q.1 :=
    ((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth hUd
  have hs : IsScSmooth (E := DC) (F := ntEuSc C) Us fun q => q.2 :=
    ((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth hUd
  have key : ∀ {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
      [FiniteDimensional ℝ G'] {φ : ℂ × ℂ → G'}, ContDiff ℝ ∞ φ →
      IsScSmooth (E := DC) (F := ScBanach.const G') Us fun q => φ q.1 := fun hφ =>
    IsScSmooth.comp (E := DC) (F := ScBanach.const (ℂ × ℂ)) (G := ScBanach.const _) hUd
      (isScDomain_univ _)
      (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hφ.contDiffOn) hf
      (mapsTo_univ _ _)
  have h2 := key (φ := fun p => p.2) contDiff_snd
  have hp : IsScSmooth (E := DC) (F := (ScBanach.const ℂ).prod (ntEuSc C)) Us
      fun q => (q.1.2, q.2) := h2.scPair hUd hs
  refine ⟨Us, fun q => G (q.1.2, q.2), hUo, ⟨haB, hq⟩, key contDiff_fst, h2, ?_,
    key ((p1tcMC_contDiff τ).comp (sdnl_contDiff_cZ.comp contDiff_snd)), fun q hq => ?_⟩
  · exact hG.comp hUd (GWMemoir.Neck.isScDomain_famDom hBo) hp fun q hq => hq.1
  · have e := hGe (q.1.2, q.2) hq.1
    exact ⟨hBΛ hq.1, hr q.2 q.1.2 _ hq.2 e, e⟩

include hσ hs1 in
/-- **A chart on the chain as a target**, near a point with `a₁ = 0`, `a₂ ≠ 0`: the data of a lift
give an sc-smooth map `Q = ((a₁′, a₂′), ξ′)` into the set of the chart without twist. -/
theorem p1hw_tgt_C (hL : C.L = p1NLoc) {r' : ℝ}
    {N₂ : Set ((p1ccE1 C) 0)} {hσD : P1NSigDisc (p1csA1 C)} {S : ScBanach} {s₀ : S 0}
    {x₀' : (p1ccE1 C) 0} {V : Set (S 0)} {P : S 0 → ℂ × P1tcW} {K : S 0 → ℂ}
    {X : S 0 → (p1ccE1 C) 0} {q₀' : (DC) 0} (hq₀' : q₀' ∈ p1cuO C isCutoff_stdCutoff r')
    (h₁ : q₀'.1.1 = 0) (h₂ : q₀'.1.2 ≠ 0)
    (hx₀' : p1ccEt1 C x₀' = p1tcGs q₀'.1.2 (ntocEta C q₀'.2))
    (L : P1hwTgt (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_glueCharts C) hσD
      isCutoff_stdCutoff N₂ s₀ x₀' (sdnl_cZ q₀'.1.2) V P K X) :
    ∃ (V' : Set (S 0)) (Q : S 0 → (DC) 0), IsOpen V' ∧ s₀ ∈ V' ∧ V' ⊆ V ∧
      IsScSmooth (F := DC) V' Q ∧ Q s₀ = q₀' ∧ ∀ s ∈ V', Q s ∈ p1cuO C isCutoff_stdCutoff r' ∧
        (Q s).1.1 = (P s).1 ∧ (Q s).1.2 ≠ 0 ∧ sdnl_cZ (Q s).1.2 = K s ∧
        p1tcGs (Q s).1.2 (ntocEta C (Q s).2) = p1ccEt1 C (X s) ∧
        (Q s).1.2 = p1pm (K s / sdnl_cZ q₀'.1.2) q₀'.1.2 := by
  obtain ⟨m1, m2, m3, m4⟩ := (p1cuO_mem_iff C isCutoff_stdCutoff).1 hq₀'
  set b : ℂ := q₀'.1.2 with hb
  have hbA : ‖b‖ < ntSpA1 C := lt_of_le_of_lt (norm_snd_le q₀'.1) m1
  have hbη := p1tc1_cZ_small C hs1 h₂ hbA
  have hb0 : sdnl_cZ b ≠ 0 := fun h => h₂ (p1pm_cZ_eq_zero.1 h)
  have hVd := p1nsi_isScDomain L.isOpen
  -- the parameter `a₂′`
  set D : Set ℂ := {k | (k / sdnl_cZ b, b) ∈ p1pmDom} with hD
  have hιs : ContDiff ℝ ∞ fun k : ℂ => (k / sdnl_cZ b, b) :=
    (contDiff_id.div_const _).prodMk contDiff_const
  have hDo : IsOpen D := p1pm_isOpen_dom.preimage hιs.continuous
  have h0D : sdnl_cZ b ∈ D := by
    refine ⟨by rw [div_self hb0]; exact one_ne_zero, ?_⟩
    simp only
    rw [div_self hb0, one_mul]; exact hbη
  have hKc : ContinuousOn K V := (L.K_smooth 0).continuousOn_base
  set V₁ : Set (S 0) := V ∩ K ⁻¹' D with hV₁
  have hV₁o : IsOpen V₁ := hKc.isOpen_inter_preimage L.isOpen hDo
  have hV₁d := p1nsi_isScDomain hV₁o
  have hs₁ : s₀ ∈ V₁ := ⟨L.mem, (congrArg (· ∈ D) L.K_base).mpr h0D⟩
  set A₂ : S 0 → ℂ := fun s => p1pm (K s / sdnl_cZ b) b with hA₂
  have hpm : ContDiffOn ℝ ∞ (fun k : ℂ => p1pm (k / sdnl_cZ b) b) D :=
    p1pm_contDiffOn.comp (g := fun p : ℂ × ℂ => p1pm p.1 p.2) hιs.contDiffOn fun k hk => hk
  have hA₂s : IsScSmooth (F := ScBanach.const ℂ) V₁ A₂ :=
    (IsScSmooth.of_contDiffOn_finiteDimensional (E := ScBanach.const ℂ)
      (p1nsi_isScDomain hDo) hpm).comp hV₁d (p1nsi_isScDomain hDo)
      (L.K_smooth.of_subset hV₁d inter_subset_left) fun s hs => hs.2
  have hA₂0 : A₂ s₀ = b := by
    have e1 : A₂ s₀ = p1pm (sdnl_cZ b / sdnl_cZ b) b :=
      congrArg (fun k => p1pm (k / sdnl_cZ b) b) L.K_base
    rw [e1, div_self hb0, p1pm_one]
  have hA₂K : ∀ s ∈ V₁, sdnl_cZ (A₂ s) = K s := fun s hs => by
    rw [hA₂]; simp only; rw [p1pm_cZ hs.2, div_mul_cancel₀ _ hb0]
  obtain ⟨V₂, hV₂o, hs₂, hV₂, ξ, hξ, H⟩ := p1tc1_exists_unglue C hσ hs1 hV₁o hs₁ hA₂s
    (L.smooth.of_subset hV₁d inter_subset_left) (fun s hs => L.eta_zero s hs.1)
    (by rw [hA₂0]; exact ⟨h₂, ntSpA1_half C hbA⟩) (by rw [hA₂0]; exact hbA)
  have hV₂d := p1nsi_isScDomain hV₂o
  have hV₂V : V₂ ⊆ V := hV₂.trans inter_subset_left
  have hP1 : IsScSmooth (F := ScBanach.const ℂ) V₂ fun s => (P s).1 :=
    IsScSmooth.comp (E := S) (F := ScBanach.const (ℂ × P1tcW)) (G := ScBanach.const ℂ)
      (g := fun p => p.1) hV₂d (isScDomain_univ _)
      (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_fst.contDiffOn)
      (L.par_smooth.of_subset hV₂d hV₂V) (mapsTo_univ _ _)
  set Q : S 0 → (DC) 0 := fun s => (((P s).1, A₂ s), ξ s) with hQ
  have hQs : IsScSmooth (F := DC) V₂ Q :=
    (hP1.scPair hV₂d (hA₂s.of_subset hV₂d hV₂)).scPair hV₂d hξ
  -- the projection
  have hpr : ∀ s ∈ V₂, ‖(Q s).1‖ < ntSpA1 C →
      ntProj C isCutoff_stdCutoff (p1ccrPar (Q s).1) (Q s).2 = (Q s).2 := fun s hs hn => by
    refine (H s hs).2.2.2.2 _ ?_ (p1ci_norm_par C hn)
    by_cases h : (P s).1 = 0
    · exact Or.inl h
    · have hlt := L.fst_lt s (hV₂V hs)
      exact Or.inr ⟨⟨h, saA1_half _ hlt⟩, p1np_saK h hlt _ (L.proj s (hV₂V hs))⟩
  have hQ1 : (Q s₀).1 = q₀'.1 := by
    refine Prod.ext ?_ hA₂0
    change (P s₀).1 = _
    rw [L.par_base, h₁]
  have hQ0 : Q s₀ = q₀' := by
    refine Prod.ext hQ1 (p1tc1_Gs_inj C hs1 hL (a := q₀'.1) m1 h₂ ?_ m2 ?_)
    · rw [← hQ1]; exact hpr s₀ hs₂ (by rw [hQ1]; exact m1)
    · have e1 := (H s₀ hs₂).2.2.2.1
      rw [hA₂0, L.base, hx₀'] at e1
      exact e1
  have hQc : ContinuousOn Q V₂ := (hQs 0).continuousOn_base
  set V₃ : Set (S 0) := V₂ ∩ Q ⁻¹' {q | ‖q.1‖ < ntSpA1 C ∧ ‖q.2‖ < r' ∧ ‖q.1‖ < p1cuRho C} with hV₃
  have hV₃o : IsOpen V₃ := hQc.isOpen_inter_preimage hV₂o
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt continuous_fst.norm continuous_const)))
  refine ⟨V₃, Q, hV₃o, ⟨hs₂, by change _ ∧ _; rw [hQ0]; exact ⟨m1, m3, m4⟩⟩,
    inter_subset_left.trans hV₂V, hQs.of_subset (p1nsi_isScDomain hV₃o) inter_subset_left, hQ0,
    fun s hs => ⟨(p1cuO_mem_iff C isCutoff_stdCutoff).2 ⟨hs.2.1, hpr s hs.1 hs.2.1, hs.2.2⟩, rfl,
      (H s hs.1).1.1, hA₂K s (hV₂ hs.1), (H s hs.1).2.2.2.1, rfl⟩⟩

end Corner

/-! ## 3. The charts at triple points -/

section Tree

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)
set_option quotPrecheck false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)

/-- **A chart at a triple point as a source.** -/
theorem p1hw_src_T {l κ₀ : ℂ} (hl : l ≠ 0) {r : ℝ}
    (hr : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) r)
    {z₀ : (ET) 0} (hκ : κ₀ + z₀.1.1 ≠ 0) (hz : ‖(p1ttJ C hle z₀).2‖ < r) :
    ∃ Us : Set ((ET) 0), IsOpen Us ∧ z₀ ∈ Us ∧
      IsScSmooth (F := ScBanach.const ℂ) Us (fun z => (p1ttJ C hle z).1) ∧
      IsScSmooth (F := EU2) Us (fun z => (p1ttJ C hle z).2) ∧
      IsScSmooth (F := ScBanach.const (Fin 3 → ℂ)) Us (fun z => p1tcMT l (κ₀ + z.1.1)) ∧
      ∀ z ∈ Us, P1tcNk (p1nb_isStdNeck C) (p1nb_dense C) (p1ttJ C hle z).2 := by
  have hJ := isScSmooth_p1ttJ C hle
  have hJc : Continuous (p1ttJ C hle) := continuousOn_univ.1 (hJ 0).continuousOn_base
  set Us : Set ((ET) 0) := {z | κ₀ + z.1.1 ≠ 0 ∧ ‖(p1ttJ C hle z).2‖ < r} with hUs
  have hUo : IsOpen Us := (isOpen_ne.preimage (continuous_const.add
    (continuous_fst.comp continuous_fst))).inter (isOpen_lt (continuous_snd.comp hJc).norm
      continuous_const)
  have hUd : IsScDomain (ET) Us := p1nsi_isScDomain hUo
  have hJ' := hJ.of_subset hUd (subset_univ _)
  have hf : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) Us
      fun z => z.1 :=
    ((ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))).prodFstOp (ntEuSc C)).isScSmooth hUd
  have hO : IsOpen {p : ℂ × (Fin sphTree2.k → ℂ) | κ₀ + p.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add continuous_fst)
  have hw : ContDiffOn ℝ ∞ (fun p : ℂ × (Fin sphTree2.k → ℂ) => p1tcMT l (κ₀ + p.1))
      {p | κ₀ + p.1 ≠ 0} := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_const
    · have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × (Fin sphTree2.k → ℂ) => l * (κ₀ + p.1))
          {p | κ₀ + p.1 ≠ 0} :=
        (contDiff_const.mul (contDiff_const.add contDiff_fst)).contDiffOn
      have h2 := h1.inv fun p hp => mul_ne_zero hl hp
      exact h2.congr fun p _ => one_div _
  refine ⟨Us, hUo, ⟨hκ, hz⟩, ?_, ?_, ?_, fun z hz => hr _ hz.2⟩
  · exact IsScSmooth.comp (G := ScBanach.const ℂ) hUd (isScDomain_univ _)
      ((ScBanach.prodFstOp (ScBanach.const ℂ) (EU2)).isScSmooth (isScDomain_univ _)) hJ'
      (mapsTo_univ _ _)
  · exact IsScSmooth.comp hUd (isScDomain_univ _)
      ((ScBanach.prodSndOp (ScBanach.const ℂ) (EU2)).isScSmooth (isScDomain_univ _)) hJ'
      (mapsTo_univ _ _)
  · exact (IsScSmooth.of_contDiffOn_finiteDimensional
      (E := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) (p1nsi_isScDomain hO) hw).comp hUd
      (p1nsi_isScDomain hO) hf fun z hz => hz.1

/-- **A chart at a triple point as a target**: the data of a lift give an sc-smooth map
`Q = (κ′ - κ₀, a′, X)` into the set of the chart. -/
theorem p1hw_tgt_T (hEc : P1TripEc C) {κ₀ : ℂ} {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀) {r' ρ' : ℝ}
    {N₂ : Set ((EU2) 0)} {S : ScBanach} {s₀ : S 0}
    {x₀' : (EU2) 0} {V : Set (S 0)} {P : S 0 → ℂ × P1tcW} {K : S 0 → ℂ}
    {X : S 0 → (EU2) 0} {z₀' : (ET) 0} (hz₀' : z₀' ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r' ρ')
    (hr' : ‖(p1ttJ C hle z₀').2‖ < r') (h₁ : (p1ttJ C hle z₀').1 = 0)
    (hx₀' : x₀' = (p1ttJ C hle z₀').2)
    (L : P1hwTgt (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C)
      isCutoff_stdCutoff N₂ s₀ x₀' (κ₀ + z₀'.1.1) V P K X) :
    ∃ (V' : Set (S 0)) (Q : S 0 → (ET) 0), IsOpen V' ∧ s₀ ∈ V' ∧ V' ⊆ V ∧
      IsScSmooth (F := ET) V' Q ∧ Q s₀ = z₀' ∧
      ∀ s ∈ V', Q s ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r' ρ' ∧
        (p1ttJ C hle (Q s)).1 = (P s).1 ∧ κ₀ + (Q s).1.1 = K s ∧ (p1ttJ C hle (Q s)).2 = X s := by
  have hVd := p1nsi_isScDomain L.isOpen
  have hE' : ∀ s ∈ V, (X s).1 ∈ ntEu C := fun s hs => by
    obtain ⟨k1, -, k2, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (X s)
    exact hEc _ (X s).2 ⟨_, k1, k2, L.eta_zero s hs⟩
  set Y : S 0 → (ntEuSc C) 0 := scCod (nt_isScSubspace_Eu C) fun s => (X s).1 with hY
  have hXv : IsScSmooth (F := blocks C.A C.δ C.h0 C.hmono) V fun s => (X s).1 :=
    IsScSmooth.comp hVd (isScDomain_univ _) ((p1ncbIncl (p1n_isScSubspace_Eu
      (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))).isScSmooth (isScDomain_univ _)) L.smooth
      (mapsTo_univ _ _)
  have hYs : IsScSmooth V Y := isScSmooth_scCod _ L.isOpen hXv hE'
  have hYv : ∀ s ∈ V, (Y s).1 = (X s).1 := fun s hs => scCod_val _ (hE' s hs)
  have hYX : ∀ s ∈ V, p1nbIncl C hle (Y s) = X s := fun s hs =>
    Subtype.ext ((p1nbIncl_val C hle _).trans (hYv s hs))
  set Q : S 0 → (ET) 0 := fun s => ((K s - κ₀, fun _ => (P s).1), Y s) with hQ
  have hφ : ContDiff ℝ ∞ fun p : (ℂ × P1tcW) × ℂ =>
      ((p.2 - κ₀, fun _ => p.1.1) : ℂ × (Fin sphTree2.k → ℂ)) :=
    (contDiff_snd.sub contDiff_const).prodMk (contDiff_pi.2 fun _ =>
      contDiff_fst.comp contDiff_fst)
  have hφ₁ : IsScSmooth (E := (ScBanach.const (ℂ × P1tcW)).prod (ScBanach.const ℂ))
      (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) univ
      (fun p : (ℂ × P1tcW) × ℂ => ((p.2 - κ₀, fun _ => p.1.1) : ℂ × (Fin sphTree2.k → ℂ))) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hφ.contDiffOn
  have hQs : IsScSmooth (F := ET) V Q :=
    (hφ₁.comp hVd (isScDomain_univ _) (L.par_smooth.scPair hVd L.K_smooth)
      (mapsTo_univ _ _)).scPair hVd hYs
  have hJQ : ∀ s ∈ V, p1ttJ C hle (Q s) = ((P s).1, X s) := fun s hs => Prod.ext rfl (hYX s hs)
  have hQ0 : Q s₀ = z₀' := by
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
    · change K s₀ - κ₀ = _
      rw [L.K_base]; exact add_sub_cancel_left _ _
    · funext j
      change (P s₀).1 = _
      rw [L.par_base, ← h₁, p1ttJ_fst]
      rw [p1nb_fin_eq j]
    · rw [show (Q s₀).2 = Y s₀ from rfl, hYv s₀ L.mem, L.base, hx₀']
      exact p1ttJ_snd_val z₀'
  have hQc : ContinuousOn Q V := (hQs 0).continuousOn_base
  have hXc : ContinuousOn X V := (L.smooth 0).continuousOn_base
  have hP1c : ContinuousOn (fun s => (P s).1) V := (L.par_smooth 0).continuousOn_base.fst
  have hKc : ContinuousOn K V := (L.K_smooth 0).continuousOn_base
  obtain ⟨n1, n2⟩ := hz₀'
  have hρ' : 0 < ρ' := lt_of_le_of_lt (norm_nonneg _) n2
  set V' : Set (S 0) := (V ∩ K ⁻¹' Λ₀) ∩ ((V ∩ X ⁻¹' {x | ‖x‖ < r'}) ∩
    (V ∩ (fun s => (P s).1) ⁻¹' {p | ‖p‖ < min ρ' (ntSpA1 C)})) with hV'
  have hV'o : IsOpen V' := (hKc.isOpen_inter_preimage L.isOpen hΛo).inter
    ((hXc.isOpen_inter_preimage L.isOpen (isOpen_lt continuous_norm continuous_const)).inter
      (hP1c.isOpen_inter_preimage L.isOpen (isOpen_lt continuous_norm continuous_const)))
  have hsub : V' ⊆ V := fun s hs => hs.1.1
  refine ⟨V', Q, hV'o, ⟨⟨L.mem, ?_⟩, ⟨L.mem, ?_⟩, L.mem, ?_⟩, hsub,
    hQs.of_subset (p1nsi_isScDomain hV'o) hsub, hQ0, fun s hs => ⟨?_, ?_, ?_, ?_⟩⟩
  · change K s₀ ∈ Λ₀
    rw [L.K_base]; exact ((p1tuO_mem_iff C isCutoff_stdCutoff).1 n1).1
  · change ‖X s₀‖ < r'
    rw [L.base, hx₀']; exact hr'
  · change ‖(P s₀).1‖ < _
    rw [L.par_base, norm_zero]; exact lt_min hρ' (ntSpA1_pos C)
  · have hsV := hsub hs
    exact p1tc1_mem_O C hs.1.2 (L.fst_lt s hsV) (L.proj s hsV) hs.2.1.2 hs.2.2.2 (hE' s hsV)
      (z := Q s) rfl (fun _ => rfl) (hYv s hsV)
  · rw [hJQ s (hsub hs)]
  · exact add_sub_cancel _ _
  · rw [hJQ s (hsub hs)]

end Tree

end GWMemoir
