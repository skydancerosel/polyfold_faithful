import GWMemoir.P1Kd14

/-!
# The fibre maps between charts on the chain and charts at nodal centres near `a₁ ≠ 0 = a₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.55 (pp. 57–60) and §2.6, for the bundles of `(0,1)`-forms.

* `P1kdLf.restr`: a lift on a smaller set, with the families of maps in another form;
* **`p1kd15_formsCN`**, **`p1kd15_formsNC`**: near an object with one node on the chain with
  `a₂ = 0` the unique isomorphisms to the objects of a chart at a nodal centre pull back the
  `(0,1)`-forms by fibre maps of the class of the local models, and conversely.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. General lemmas -/

section Lf

variable {Q R : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] {S : ScBanach}

/-- A lift on a smaller set, with the families of maps in another form. -/
theorem P1kdLf.restr {T : Q → P1hdTw twoSpheres} {T' : R → P1hdTw twoSpheres} {Λ Λ₁ : Set Q}
    {Λ' : Set R} {U U₁ : Set (S 0)} {s₀ : S 0} {a : S 0 → ℂ} {l : S 0 → Q} {k : S 0 → R}
    {f : p1Conf3} {W W' W₁ W₁' : S 0 → twoSpheres.S → S2} {P : S 0 → ℂ × P1tcW}
    (L : P1kdLf T T' Λ Λ' U s₀ a l k f W W' P) (hU : IsOpen U₁) (hs : s₀ ∈ U₁) (h : U₁ ⊆ U)
    (hl : ∀ s ∈ U₁, l s ∈ Λ₁) (hW : ∀ s ∈ U₁, W s = W₁ s) (hW' : ∀ s ∈ U₁, W' s = W₁' s) :
    P1kdLf T T' Λ₁ Λ' U₁ s₀ a l k f W₁ W₁' P where
  isOpen := hU
  mem := hs
  a_smooth := L.a_smooth.of_subset (p1nsi_isScDomain hU) h
  l_smooth := L.l_smooth.of_subset (p1nsi_isScDomain hU) h
  k_smooth := L.k_smooth.of_subset (p1nsi_isScDomain hU) h
  P_smooth := L.P_smooth.of_subset (p1nsi_isScDomain hU) h
  l_mem := hl
  k_mem s hs := L.k_mem s (h hs)
  P_zero := L.P_zero
  rel s hs := by have k := L.rel s (h hs); rw [hW s hs, hW' s hs] at k; exact k

end Lf

section Gen

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

local notation "DD" => parDom (ℂ × ℂ) (ntEuSc C)

/-- The section at the second node is sc-smooth in the parameters. -/
lemma p1kd15_PB_smooth {S : ScBanach} {W : Set (S 0)} (hW : IsOpen W) {Q : S 0 → (DD) 0}
    (hQ : IsScSmooth (E := S) (F := DD) W Q) :
    IsScSmooth (E := S) (F := p1ccE2 C) W fun s => p1ccPB h1 (Q s).2 := by
  have hd := p1nsi_isScDomain hW
  have h2 : IsScSmooth (E := S) (F := ntEuSc C) W fun s => (Q s).2 := hQ.snd hd
  exact IsScSmooth.comp hd (isScDomain_univ _) (p1ccPB_smooth h1 (isScDomain_univ _)) h2
    (mapsTo_univ _ _)

/-- The forms of a chart on the chain on the two spheres `A ∪ B`, `C` are additive. -/
lemma p1kd15_FC_add (q : (DD) 0) (F₁ F₂ : Form E2 chain3.X) :
    p1brcFC C q (F₁ + F₂) = p1brcFC C q F₁ + p1brcFC C q F₂ := by
  have hL : ∀ v z, p1byCmp v (p1bucL (ntKEta C q.2) (F₁ + F₂)) z =
      p1byCmp v (p1bucL (ntKEta C q.2) F₁) z + p1byCmp v (p1bucL (ntKEta C q.2) F₂) z :=
    fun v z => ContinuousLinearMap.comp_add _ _ _
  funext y
  rcases y with z | w
  · have h0 : p1byPull0 (p1bucL (ntKEta C q.2) (F₁ + F₂)) =
        p1byPull0 (p1bucL (ntKEta C q.2) F₁) + p1byPull0 (p1bucL (ntKEta C q.2) F₂) := by
      funext y
      rcases y with y | y
      · exact hL 0 y
      · exact hL 1 y
    have h1 := p1brc15_Pf_add q.1.1 (p1cgW1 (p1byU (ntKEta C q.2)))
      (p1byPull0 (p1bucL (ntKEta C q.2) F₁)) (p1byPull0 (p1bucL (ntKEta C q.2) F₂))
      (p1byS2 q.1.1 z)
    rw [← h0] at h1
    refine (congrArg (fun L : E2 →L[ℝ] E2 => L.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 q.1.1) z : E2 →L[ℝ] E2)) h1).trans ?_
    exact ContinuousLinearMap.add_comp _ _ _
  · exact hL 2 w

end Gen

/-! ## 2. The normal forms -/

section Pair

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} (hle : P1NBLe CT)
  (hE : P1TripObjE0 CT) (hEc : P1TripEc CT) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)

set_option hygiene false in
local notation "CC" => p1gCC C₀ CT

variable (hs1 : ∀ j, (CC).A.s0 j = 1) (hL : (CC).L = p1NLoc) {D : P1hhDat} (h : P1hhOK CC D)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB CT.δ CT.h0 CT.hmono} (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  {D' : P1hfDat} (h' : P1hfOK hB CT.δ CT.h0 CT.hmono hDB D')
  (hσ : ∃ e : (CC).s = 2, (CC).σ = ntSig3 ∘ Fin.cast e) (hsB : ∀ j, B.s0 j = 1)
  (hδ : ∀ m, CT.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt CT.δ κw Dw)
  (hN : P1hwNkB CC hs1 D.r) (hN' : P1hkNeck hB CT.δ CT.h0 CT.hmono hDB D'.r)
  (hR : P1kdRn CC hs1 hB hDB D.r) (hR' : P1kdRn CC hs1 hB hDB D'.r)
  (C₂ : NTChart sphTree2 ntCentre2) (h2s : ∀ o, C₂.A.s0 o = 1) (h2w : CT.δ = C₂.δ)

set_option hygiene false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc CC)
set_option hygiene false in
local notation "EN" => parDom ℂ (p1NEuSc hB CT.δ CT.h0 CT.hmono hDB)
set_option hygiene false in
local notation "OC" => p1hhO CC isCutoff_stdCutoff D
set_option hygiene false in
local notation "ON" => p1hfO hB CT.δ CT.h0 CT.hmono hDB hGC hσD CT.hδ0 isCutoff_stdCutoff D'
set_option hygiene false in
local notation "ηB" => p1NEta hB CT.δ CT.h0 CT.hmono hDB
set_option hygiene false in
local notation "pC" => fun q : (DC) 0 =>
  P1ncPair (p1nc1V q.1.1 q.2) (fun w => (φp).symm (p1nc1Th q.2 w)) (sdnl_cZ q.1.1)
set_option hygiene false in
local notation "pN" => fun z : (EN) 0 =>
  P1ncPair (fun w => p1NPre p1NLoc (ηB z.2) (Sum.inl w))
    (fun w => (φp).symm (ηB z.2 (Sum.inr w))) 1

/-- The pair of a chart on the chain. -/
lemma p1kd15_pC {C : NTChart chain3 ntCentre3} {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
    (hq : q.1.1 ≠ 0) : P1ncPair (p1nc1V q.1.1 q.2) (fun w => (φp).symm (p1nc1Th q.2 w))
      (sdnl_cZ q.1.1) = p1brcWC C q := by
  rw [sdnl_cZ_eq hq, ← funext (p1nc1_U_eq (C := C) q.2)]
  exact (p1brc13_WC C q).symm

/-- The pair of a chart at a nodal centre. -/
lemma p1kd15_pN (η : Section E2 twoSpheres) :
    P1ncPair (fun w => p1NPre p1NLoc η (Sum.inl w)) (fun w => (φp).symm (η (Sum.inr w))) 1 =
      p1bxPre η := by
  refine Eq.trans (congrArg (fun u => P1ncPair _ u 1) (funext fun w => ?_)) (p1ncPair_one _)
  exact (p1cc_ex_pt2 _).symm

include hL in
/-- The normal form near the second node. -/
lemma p1kd15_nfC {ρ : ℝ} (hA : P1hhFlat D.A ρ)
    (hthin : ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ ρ) (y : OC)
    (hy : y.1.1.1 ≠ 0) :
    P1hkNF (fun x => p1Mob ((p1hwT10 hA y.1.1.1).c x) (pC y.1 x))
      (p1hfGl (p1hwT10 hA y.1.1.1) stdCutoff y.1.1.2 (pC y.1)) y.1.1.2 D.lab (p1hhObj h y) := by
  beta_reduce
  rw [sdnl_cZ_eq hy, ← funext (p1nc1_U_eq (C := CC) y.1.2)]
  exact p1hw_nf_C10 hL h hA y hy hthin

/-- The normal form at a nodal centre. -/
lemma p1kd15_nfN (y : ON) :
    P1hkNF (fun x => p1Mob (D'.A.c x) (pN y.1 x)) (p1hfGl D'.A stdCutoff y.1.1 (pN y.1)) y.1.1
      (p1ncLN D'.lab) (p1hfObj h' y) := by
  have e := p1kd15_pN (ηB y.1.2)
  change P1hkNF (fun x => p1Mob (D'.A.c x) (P1ncPair _ _ 1 x))
    (p1hfGl D'.A stdCutoff y.1.1 (P1ncPair _ _ 1)) _ _ _
  rw [e]
  exact p1hk4_nf_N h' y

/-! ## 3. From the chain to a nodal centre -/

include hle hE hEc hT1 hL hσ hsB hδ hW hN hN' hR hR' h2s h2w in
set_option maxHeartbeats 3200000 in
-- the source, the lift, the interfaces, the core theorem and the forms are combined
/-- **The fibre maps from a chart on the chain to a chart at a nodal centre** near a point with
`a₂ = 0`, and the pull-back of forms. -/
theorem p1kd15_formsCN (q : OC) (z : ON) (h₂ : q.1.1.2 = 0)
    (hi : Nonempty ((p1hhObj h q).Iso (p1hfObj h' z))) :
    ∃ (G : Set ((DC) 0)) (b : (DC) 0 → ℂ) (Tf : (DC) 0 → (ntFib CC) 0 →L[ℝ] (ntFib C₂) 0),
      IsOpen G ∧ q.1 ∈ G ∧ IsScSmooth (E := DC) (F := ScBanach.const ℂ) G b ∧ b q.1 = 0 ∧
      P1BvFib (V := ℂ × ℂ) (W := ntEuSc CC) (X := ntFib CC) (Y := ntFib C₂) G Tf ∧
      ∀ (y : OC) (y' : ON), y.1 ∈ G → Nonempty ((p1hhObj h y).Iso (p1hfObj h' y')) →
        y'.1.1 = b y.1 ∧
        ∀ (g : (p1hhObj h y).Iso (p1hfObj h' y')) (w : (ntFib CC) 0)
          (ζ : Form E2 (p1hhObj h y).dom),
          P1kdOut CC D.A D.lab y.1.1 (ntKEta CC y.1.2) w (p1hhObj h y) ζ →
          P1kaInt C₂ D'.A (p1ncLN D'.lab) y'.1.1 (ηB y'.1.2) (Tf y.1 w) (p1hfObj h' y')
            (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨hA, hthin, hρ1⟩ := p1hw_OK_flat h
  obtain ⟨As, r, hAs, hr0, kR, kR'⟩ := hR.pair hR'
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  have h₁ : q.1.1.1 ≠ 0 := hi.elim fun f => (p1hw_type_N (hL := hL) h h' q z f).1
  obtain ⟨U, Λ, HS⟩ := p1hw_srcC hs1 hσ hN hA hρ1 hthin (q₀ := q.1) (p1hw_mem_L q h₁) h₂
    (p1hh_norm_lt q)
  have hsU := HS.src.far.mem
  have hx'n : ‖z.1.2‖ < D'.r := p1hf_norm_lt z
  obtain ⟨hz, e, f, he2, hf2, hcc, hl, rV, ru⟩ := p1hw_base_of_iso (T' := D'.A)
    (V' := fun y => p1NPre p1NLoc (ηB z.1.2) (Sum.inl y))
    (u' := fun y => p1NPre p1NLoc (ηB z.1.2) (Sum.inr y))
    (m' := fun y => D'.A.c (Sum.inl y : S22)) (n' := fun y => D'.A.c (Sum.inr y : S22))
    (HS.src.c_ne _ hsU) one_ne_zero (p1ncLN_surj D'.lab) (HS.main _ hsU) (HS.ghost _ hsU)
    (fun y => by rw [p1nc1Sc_one]) (fun _ => rfl) (p1kd15_nfC hL h hA hthin q h₁)
    (by rw [p1ncPair_one]; exact p1hk4_nf_N h' z) h₂ hi
  obtain ⟨V, P, X, hVU, hPs, L⟩ := p1kd13_liftN (p1csA2_isStdNeck CC) (p1csA2_glueCharts CC)
    (p1cc_s0A2 hs1) (p1ccD2 CC) hB hDB hGC hσD hsB CT.hδ0 hδ hW HS D'.A he2 hf2 hcc
    (hl.cases (p1ncLN_surj D'.lab)) (x₀' := z.1.2) rV ru (h'.nondeg hGC hsB hx'n)
    (N₂ := {y | ‖y‖ < D'.r}) (isOpen_lt continuous_norm continuous_const)
    (fun y hy => (hN' y hy).imp fun _ k => k.1) hx'n D'.spos
  have hVd := p1nsi_isScDomain L.isOpen
  -- the lift over the points with `a₁ ≠ 0`
  set W : Set ((DC) 0) := V ∩ {s | s.1.1 ∈ p1hwL D.s} with hWdef
  have hWo : IsOpen W := L.isOpen.inter
    ((p1hw_isOpen_L D.s).preimage (continuous_fst.comp continuous_fst))
  have hWx : q.1 ∈ W := ⟨L.mem, p1hw_mem_L q h₁⟩
  have hWV : W ⊆ V := inter_subset_left
  have hWd := p1nsi_isScDomain hWo
  have L₁ : P1kdLf (S := DC) (p1hwT10 hA) (fun _ : ℂ => D'.A) (p1hwL D.s) univ W q.1
      (fun s => s.1.2) (fun s => s.1.1) (fun s => s.1.2) f (p1brcWC CC)
      (fun s => p1bxPre (ηB (X s))) P :=
    (P1hwLiftN.lf hB hDB hGC hσD (T := p1hwT10 hA) (l := fun s : (DC) 0 => s.1.1) (Λ := univ) L hPs
      (HS.src.a_smooth.of_subset hVd hVU) (HS.b_smooth.of_subset hVd hVU)
      fun _ _ => mem_univ _).restr hWo hWx hWV (fun s hs => hs.2)
      (fun s hs => p1kd15_pC hs.2.1.1) fun _ _ => rfl
  obtain ⟨ρN, hρN⟩ := p1hf_exists_flat D'.A
  have sx := kR.second q.1.2 (p1hh_norm_lt q)
  have sy := kR'.nodal z.1.2 hx'n
  have hXs : IsScSmooth (E := DC) (F := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB) V X := L.snd_smooth
  have hPX : IsScSmooth (E := DC) (F := EN) V fun s => ((P s).1, X s) :=
    IsScSmooth.scPair hVd L.fst_smooth L.snd_smooth
  obtain ⟨Is, hIs⟩ := p1brc_in_C CC hs1 As C₂ h2s
  obtain ⟨Ot, hOt⟩ := p1brc_ou_N (V := ℂ × ℂ) (W := ntEuSc CC) C₂ CT.hδ0 CT.hmono hδ h2w hB hDB
  obtain ⟨G, K, g1, g2, g3, g4, g5⟩ := p1kd12_core (p1brcCh C₂ CT.hδ0 CT.hmono hδ) h2s hAs GS
    (p1csA2_isStdNeck CC) (p1ccD2 CC) (p1csA2_glueCharts CC) (p1cc_s0A2 hs1) hB hDB hGC hsB
    (V₀ := ℂ × ℂ) (W₀ := ntEuSc CC) (X' := sphTree2.X)
    (x := fun s => p1ccPB hs1 s.2) (x' := X) (Fm := p1brcFC CC)
    (Fm' := fun s F => p1bucOm (ηB (X s)) F)
    (p1hw_tw10 hA hthin hρ1) (P1hwTw.const (Q := ℂ) hρN) L₁
    (p1kd15_PB_smooth CC hs1 hWo ((ScOperator.id (DC)).isScSmooth hWd))
    (hXs.of_subset hWd hWV) hr0 sx.1 (by rw [L.snd_base]; exact sy.1) sx.2
    (hIs W fun s hs => hs.2.1) (hOt W X)
    (fun t ht => p1kd14_far_C hle hE hEc hT1 hs1 hL hGC hσD hsB hDB C₂ hAs GS (q₀ := q.1) hWx.2.1
      hr0 (kR.glued q.1.2 (p1hh_norm_lt q) _ hWx.2.1
        ((norm_fst_le _).trans_lt ((p1cuO_mem_iff CC isCutoff_stdCutoff).1 q.2.1).1)) ht)
    (fun t ht => P1brcFar.pre (V := ℂ) (W := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB) L.isOpen L.mem hPX
      (p1brc_far_N C₂ C₂ h2s hAs GS CT.hδ0 CT.hmono hδ hB hDB hGC hsB hr0
        (by rw [L.snd_base]; exact sy.1) ht))
    (fun F₁ F₂ w₁ w₂ k1 k2 => p1brc13_Radd C₂ F₁ F₂ w₁ w₂ k1 k2)
    (fun s F₁ F₂ => p1brc13_OmAdd _ F₁ F₂)
  refine ⟨G, fun s => (P s).1, K, g1, g2, L.fst_smooth.of_subset (p1nsi_isScDomain g1)
    (g3.trans hWV), L.fst_base, g4, fun y y' hy hyy => ?_⟩
  have hyW := g3 hy
  have hyV := hWV hyW
  have hyne : y.1.1.1 ≠ 0 := hyW.2.1.1
  let y₂ : ON := ⟨((P y.1).1, X y.1),
    (mem_p1NO hB CT.δ CT.h0 CT.hmono hDB hGC hσD CT.hδ0 isCutoff_stdCutoff).2
      ⟨(L.fst_lt _ hyV).2, L.proj _ hyV, L.mem_N _ hyV⟩, (L.fst_lt _ hyV).1⟩
  have hiso : Nonempty ((p1hhObj h y).Iso (p1hfObj h' y₂)) :=
    (L.rel _ hyV).iso hl (p1kd15_nfC hL h hA hthin y hyne) (p1hk4_nf_N h' y₂)
  obtain rfl : y₂ = y' := by
    obtain ⟨i1⟩ := hiso
    obtain ⟨i2⟩ := hyy
    exact p1hf_inj h' _ _ hsB (i1.symm.trans i2)
  refine ⟨rfl, fun g w ζ hζ => ?_⟩
  obtain ⟨F, F1, F2, F3⟩ := p1kd14_out_C hA y.1 hyne (hthin _ hyne (p1hh_lt₁ y)) hζ
  obtain ⟨F', k1, k2⟩ := g5 y.1 hy F w F1 F2
  exact p1kd14_int_N k1 (k2 hl (p1kd5_uniq h y) (P1kdAdm.of_nf (p1hk4_nf_N h' y₂)) F3 g)

/-! ## 4. From a nodal centre to the chain -/

include hle hE hEc hT1 hL hσ hsB hδ hW hN hN' hR hR' h2s h2w in
set_option maxHeartbeats 3200000 in
-- the source, the lift, the interfaces, the core theorem and the forms are combined
/-- **The fibre maps from a chart at a nodal centre to a chart on the chain** near a point with
`a = 0`, and the pull-back of forms. -/
theorem p1kd15_formsNC (z : ON) (q : OC) (hz : z.1.1 = 0)
    (hi : Nonempty ((p1hfObj h' z).Iso (p1hhObj h q))) :
    ∃ (G : Set ((EN) 0)) (b : (EN) 0 → ℂ × ℂ) (Tf : (EN) 0 → (ntFib C₂) 0 →L[ℝ] (ntFib CC) 0),
      IsOpen G ∧ z.1 ∈ G ∧ IsScSmooth (E := EN) (F := ScBanach.const (ℂ × ℂ)) G b ∧
      b z.1 = q.1.1 ∧
      P1BvFib (V := ℂ) (W := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB) (X := ntFib C₂) (Y := ntFib CC)
        G Tf ∧
      ∀ (y : ON) (y' : OC), y.1 ∈ G → Nonempty ((p1hfObj h' y).Iso (p1hhObj h y')) →
        y'.1.1 = b y.1 ∧
        ∀ (g : (p1hfObj h' y).Iso (p1hhObj h y')) (w : (ntFib C₂) 0)
          (ζ : Form E2 (p1hfObj h' y).dom),
          P1kaOut C₂ D'.A (p1ncLN D'.lab) y.1.1 (ηB y.1.2) w (p1hfObj h' y) ζ →
          P1kdInt CC D.A D.lab y'.1.1 (ntKEta CC y'.1.2) (Tf y.1 w) (p1hhObj h y')
            (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨hA, hthin, hρ1⟩ := p1hw_OK_flat h
  obtain ⟨As, r, hAs, hr0, kR, kR'⟩ := hR.pair hR'
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨h₁, h₂'⟩ := hi.elim fun f => p1hw_type_N (hL := hL) h h' q z f.symm
  have h₂ := h₂'.2 hz
  obtain ⟨ρN, hρN⟩ := p1hf_exists_flat D'.A
  have HS := p1hw_srcN hN' hρN (z₀ := z.1) hz (p1hf_norm_lt z)
  have hsU := HS.src.far.mem
  have ht := hthin _ h₁ (p1hh_lt₁ q)
  obtain ⟨-, e, f, he2, hf2, hcc, hl, rV, ru⟩ := p1hw_base_of_iso (T' := p1hwT10 hA q.1.1.1)
    (m := fun y => D'.A.c (Sum.inl y : S22)) (n := fun y => D'.A.c (Sum.inr y : S22))
    (m' := fun y => p1hfC (p1hhT1 D.A) q.1.1.1 y) (n' := fun y => p1hhCmp D.A 2 y)
    (HS.src.c_ne _ hsU) (nodeSa_c_ne_zero q.1.1.1) D.lab.surjective (HS.main _ hsU)
    (HS.ghost _ hsU) (fun y => by rw [p1hwT10_eq hA ht, p1nc1Sc_a]; rfl)
    (fun y => by rw [p1hwT10_eq hA ht]; rfl) (p1kd15_nfN hGC hσD h' z)
    (p1hw_nf_C10 hL h hA q h₁ hthin) hz hi
  obtain ⟨N₂, hN₂, hadm, hNN⟩ := id hN
  obtain ⟨V, P, Y, hVU, hPs, hYP, hP0, L⟩ := p1kd13_liftC hB hGC hsB hs1 hσ hL hDB hW hA hρ1 hthin
    HS he2 hf2 (hl.cases D.lab.surjective) (q₀' := q.1) q.2 h₁ h₂ hcc rV ru
    (fun i hi => h.nondeg hσ hs1 hL (p1hh_norm_lt q) (by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hi))
    hN₂ (fun x hx => (hadm x hx).imp fun _ k => k.1) (hNN _ (p1hh_norm_lt q))
  have hVd := p1nsi_isScDomain L.isOpen
  have L₁ : P1kdLf (S := EN) (fun _ : ℂ => D'.A) (p1hwT10 hA) univ (p1hwL D.s) V z.1
      (fun s => s.1) (fun s => s.1) (fun s => (Y s).1.1) f
      (fun s => p1bxPre (ηB s.2)) (fun s => p1brcWC CC (Y s)) P :=
    (P1hwLiftC.lf hA (T := fun _ : ℂ => D'.A) (l := fun s : (EN) 0 => s.1) (Λ := univ) L hPs hYP hP0
      (HS.src.a_smooth.of_subset hVd hVU)
      (HS.b_smooth.of_subset hVd hVU) fun _ _ => mem_univ _).restr L.isOpen L.mem subset_rfl
      (fun _ _ => mem_univ _) (fun s _ => p1kd15_pN (ηB s.2)) fun s _ => (p1brc13_WC CC (Y s)).symm
  have sx := kR'.nodal z.1.2 (p1hf_norm_lt z)
  have sy := kR.second q.1.2 (p1hh_norm_lt q)
  have hgl : P1brcRadC CC As q.1.1.1 q.1.2 r := kR.glued q.1.2 (p1hh_norm_lt q) _
    (p1hw_mem_L q h₁).1
    ((norm_fst_le _).trans_lt ((p1cuO_mem_iff CC isCutoff_stdCutoff).1 q.2.1).1)
  have hYΛ : ∀ s ∈ V, (Y s).1.1 ∈ t4kΛ := fun s hs => (L₁.k_mem s hs).1
  set C₁ : NTChart sphTree2 ntCentre2 := p1bucC2 CC hs1 with hC₁
  have h01 : ∀ o, C₁.A.s0 o = 1 := p1cc_s0A2 hs1
  obtain ⟨Is, hIs⟩ := p1brc_in_N (V := ℂ) (W := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB) As C₂ C₁ h2s
    h01 CT.hδ0 CT.hmono hδ h2w hB hDB
  obtain ⟨Ot, hOt⟩ := p1brc_ou_C CC hs1
  have Nt := P1brcOu.pre (V₂ := ℂ) (W₂ := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB)
    (G₂ := V) (f := Y) (fun s hs => hYΛ s hs) (hOt {q | q.1.1 ∈ t4kΛ} fun q hq => hq)
  obtain ⟨G, K, g1, g2, g3, g4, g5⟩ := p1kd12_core (p1brcCh C₁ CT.hδ0 CT.hmono hδ) h01 hAs GS
    hB hDB hGC hsB (p1csA2_isStdNeck CC) (p1ccD2 CC) (p1csA2_glueCharts CC) (p1cc_s0A2 hs1)
    (V₀ := ℂ) (W₀ := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB)
    (x := fun s => s.2) (x' := fun s => p1ccPB hs1 (Y s).2) (Fm' := fun s => p1brcFC CC (Y s))
    (P1hwTw.const (Q := ℂ) hρN) (p1hw_tw10 hA hthin hρ1) L₁
    (((ScBanach.const ℂ).prodSndOp _).isScSmooth hVd)
    (p1kd15_PB_smooth CC hs1 L.isOpen L.smooth) hr0 sx.1 (by rw [L.base]; exact sy.1) sx.2
    (hIs V fun s => s.2) Nt
    (fun t ht => p1brc_far_N C₂ C₁ h2s hAs GS CT.hδ0 CT.hmono hδ hB hDB hGC hsB hr0 sx.1 ht)
    (fun t ht => P1brcFar.pre L.isOpen L.mem L.smooth
      (p1kd14_far_C hle hE hEc hT1 hs1 hL hGC hσD hsB hDB C₁ hAs GS (hYΛ _ L.mem) hr0
        (by rw [L.base]; exact hgl) ht))
    (fun F₁ F₂ w₁ w₂ k1 k2 => p1brc13_Radd CC F₁ F₂ w₁ w₂ k1 k2)
    (fun s F₁ F₂ => p1kd15_FC_add CC (Y s) F₁ F₂)
  have hGd := p1nsi_isScDomain (Y := EN) g1
  have hYG : IsScSmooth (E := EN) (F := DC) G Y := L.smooth.of_subset hGd g3
  refine ⟨G, fun s => (Y s).1, K, g1, g2, hYG.fst hGd, congrArg Prod.fst L.base, g4,
    fun y y' hy hyy => ?_⟩
  have hyV := g3 hy
  let y₂ : OC := ⟨Y y.1, L.mem_O _ hyV⟩
  have hne : y₂.1.1.1 ≠ 0 := L.fst_ne _ hyV
  have hiso : Nonempty ((p1hfObj h' y).Iso (p1hhObj h y₂)) :=
    (L.rel _ hyV).iso hl (p1kd15_nfN hGC hσD h' y) (p1hw_nf_C10 hL h hA y₂ hne hthin)
  obtain rfl : y₂ = y' := by
    obtain ⟨i1⟩ := hiso
    obtain ⟨i2⟩ := hyy
    exact (p1hh_iso_iff h hs1 hL _ _).1 ⟨i1.symm.trans i2⟩
  refine ⟨rfl, fun g w ζ hζ => ?_⟩
  obtain ⟨F, F1, F2, F3⟩ := p1kd14_out_N hζ
  obtain ⟨F', k1, k2⟩ := g5 y.1 hy F w F1 F2
  have eP : (P y.1).1 = y₂.1.1.2 := (hYP _ hyV).symm
  have hadm : P1kdAdm D.lab (P y.1).1 := by
    rw [eP]; exact P1kdAdm.of_nf (p1hw_nf_C10 hL h hA y₂ hne hthin)
  have k3 := k2 hl (p1ka4_uniq h' y) hadm F3 g
  rw [eP] at k3
  exact p1kd14_int_C hA y₂.1 hne (hthin _ hne (p1hh_lt₁ y₂)) k1 k3

end Pair

end GWMemoir
