import GWMemoir.P1BunR14

/-!
# The bundle transitions at the points with one node and `a₁ ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: the transitions
of the strong bundle over `Z̄_{0,3}(ℙ¹, [ℙ¹])` near the maps with one node (§2.4, §3.1, Lemma 3.17).

* `P1brcRadD`: the conditions on the radii of the charts of a family;
* **`p1brc_half_NC`**: at the points of `N_{s,j}` over `a = 0` in the overlap with `C_{s',j'}` the
  pull-back of forms is an sc-smooth local fibre map;
* **`p1brc_half_CN`**: the same from `C_{s',j'}` to `N_{s,j}`, at the points with `a₁ ≠ 0`,
  `a₂ = 0`;
* **`p1brc_half_CC`**: the same between two corner charts, at the points with `a₁ ≠ 0`, `a₂ = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

section Data

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

local notation "ENN" => parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)
local notation "ECC" => parDom (ℂ × ℂ) (ntEuSc D.CC)

/-- **The conditions on the radii** `ρ` of the charts with one node and `ρ'` of the corner charts:
the sections below them satisfy the conditions of the fibre maps, for an atlas with small discs. -/
def P1brcRadD (ρ ρ' : ℝ) : Prop :=
  ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (_ : DiscsInCharts As) (_ : GlueData As) (r : ℝ),
    0 < r ∧
    (∀ x : (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) 0, ‖x‖ < ρ →
      P1bwtRad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN As x r ∧
        ∀ᶠ y in 𝓝 x, P1bxSmN D.CT.δ D.CT.h0 D.CT.hmono D.hA D.hDN y) ∧
    ∀ ξ : (ntEuSc D.CC) 0, ‖ξ‖ < ρ' →
      (P1bwtRad (p1csA2_isStdNeck D.CC) D.CC.δ D.CC.h0 D.CC.hmono (p1ccD2 D.CC) As
          (p1ccPB D.hC1 ξ) r ∧
        ∀ᶠ y in 𝓝 (p1ccPB D.hC1 ξ),
          P1bxSmN D.CC.δ D.CC.h0 D.CC.hmono (p1csA2_isStdNeck D.CC) (p1ccD2 D.CC) y) ∧
        ∀ a₁ ∈ t4kΛ, ‖a₁‖ < ntSpA1 D.CC → P1brcRadC D.CC As a₁ ξ r

variable {D}

/-- The section at the second node is sc-smooth in the parameters. -/
lemma p1brc15_PB_smooth {S : ScBanach} {W : Set (S 0)} (hW : IsOpen W) {Q : S 0 → (ECC) 0}
    (hQ : IsScSmooth (E := S) (F := ECC) W Q) :
    IsScSmooth (E := S) (F := p1ccE2 D.CC) W fun s => p1ccPB D.hC1 (Q s).2 := by
  have hd := p1nsi_isScDomain hW
  have h2 : IsScSmooth (E := S) (F := ntEuSc D.CC) W fun s => (Q s).2 := hQ.snd hd
  exact IsScSmooth.comp hd (isScDomain_univ _) (p1ccPB_smooth D.hC1 (isScDomain_univ _)) h2
    (mapsTo_univ _ _)

/-- The parameter `a₂` is sc-smooth. -/
lemma p1brc15_a2_smooth {W : Set ((ECC) 0)} (hW : IsOpen W) :
    IsScSmooth (E := ECC) (F := ScBanach.const ℂ) W fun q => q.1.2 := by
  refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text (p1nsi_isScDomain hW) fun l => ?_
  let T : (ECC) 0 →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ((ntEuSc D.CC) 0))
  exact (T.comp ((ECC).toBase l)).contDiff.contDiffOn

/-- The parameter `a₁` of a point of a corner chart. -/
lemma p1brc15_a1 {s : Fin 3} {j : Fin nC} (y : (p1g2Psi D (.C s j)).O) :
    ‖y.down.1.1.1‖ < ntSpA1 D.CC :=
  (norm_fst_le _).trans_lt ((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 y.down.2).1

/-- The parameter `a₁ ≠ 0` of a point of the chart domain. -/
lemma p1brc15_O {r : ℝ} {q : (ECC) 0} (hq : q ∈ p1cuO D.CC isCutoff_stdCutoff r)
    (h : q.1.1 ≠ 0) : q.1.1 ∈ t4kΛ :=
  ⟨h, (norm_fst_le _).trans_lt ((((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 hq).1).trans_le
    (ntSpA1_le_half D.CC))⟩

/-- The glued forms are additive. -/
lemma p1brc15_Pf_add (b : ℂ) (W : twoSpheres.S → S2) (F₁ F₂ : Form E2 twoSpheres) (z : S2) :
    p1bucPf b W (F₁ + F₂) z = p1bucPf b W F₁ z + p1bucPf b W F₂ z := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_far h, p1buc6_far h, p1buc6_far h]; rfl
  · obtain ⟨h0, h⟩ := not_or.1 h
    rw [p1buc6_ne h0 h, p1buc6_ne h0 h, p1buc6_ne h0 h]
    have e1 : p1bucTp W (F₁ + F₂) z = p1bucTp W F₁ z + p1bucTp W F₂ z :=
      ContinuousLinearMap.comp_add _ _ _
    have e2 : zwPull (t4kI b) (p1bucTm W (F₁ + F₂)) z =
        zwPull (t4kI b) (p1bucTm W F₁) z + zwPull (t4kI b) (p1bucTm W F₂) z := by
      have : p1bucTm W (F₁ + F₂) (t4kI b z) = p1bucTm W F₁ (t4kI b z) + p1bucTm W F₂ (t4kI b z) :=
        ContinuousLinearMap.comp_add _ _ _
      refine (congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI b) z : E2 →L[ℝ] E2)) this).trans ?_
      exact ContinuousLinearMap.add_comp _ _ _
    rw [e1, e2, ← ContinuousLinearMap.comp_add]
    congr 1
    rw [smul_add, smul_add]; abel

/-- The forms of a corner chart on the two spheres `A ∪ B`, `C` are additive. -/
lemma p1brc15_FC_add (q : (ECC) 0) (F₁ F₂ : Form E2 chain3.X) :
    p1brcFC D.CC q (F₁ + F₂) = p1brcFC D.CC q F₁ + p1brcFC D.CC q F₂ := by
  have hL : ∀ v z, p1byCmp v (p1bucL (ntKEta D.CC q.2) (F₁ + F₂)) z =
      p1byCmp v (p1bucL (ntKEta D.CC q.2) F₁) z + p1byCmp v (p1bucL (ntKEta D.CC q.2) F₂) z :=
    fun v z => ContinuousLinearMap.comp_add _ _ _
  funext y
  rcases y with z | w
  · have h0 : p1byPull0 (p1bucL (ntKEta D.CC q.2) (F₁ + F₂)) =
        p1byPull0 (p1bucL (ntKEta D.CC q.2) F₁) + p1byPull0 (p1bucL (ntKEta D.CC q.2) F₂) := by
      funext y
      rcases y with y | y
      · exact hL 0 y
      · exact hL 1 y
    have h1 := p1brc15_Pf_add q.1.1 (p1cgW1 (p1byU (ntKEta D.CC q.2)))
      (p1byPull0 (p1bucL (ntKEta D.CC q.2) F₁)) (p1byPull0 (p1bucL (ntKEta D.CC q.2) F₂))
      (p1byS2 q.1.1 z)
    rw [← h0] at h1
    refine (congrArg (fun L : E2 →L[ℝ] E2 => L.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 q.1.1) z : E2 →L[ℝ] E2)) h1).trans ?_
    exact ContinuousLinearMap.add_comp _ _ _
  · exact hL 2 w

/-- The section of a point of a chart with one node is below the radius. -/
lemma p1brc15_norm_N {s : Fin 3} {j : Fin nN} (y : (p1g2Psi D (.N s j)).O) :
    ‖y.down.1.2‖ < D.rN s j :=
  ((mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 y.down.2).2.2

end Data

section Half

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "RR" => p1byReal (NF := NF) (TF := TF) CF In h322 hrN hrT hrC

set_option hygiene false in
local notation "ENN" => parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)
set_option hygiene false in
local notation "ECC" => parDom (ℂ × ℂ) (ntEuSc D.CC)

variable {R R' : p1Conf3 → ℝ} (HR : P1nc1RadD D R R') (hN : ∀ s j, D.rN s j ≤ R (D.cN s j))
  (hC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) {ρ ρ' : ℝ} (Hb : P1brcRadD D ρ ρ')
  (hρ : ∀ s j, D.rN s j ≤ ρ) (hρ' : ∀ s j, D.rC s j ≤ ρ')

/-! ## 1. From a chart with one node to a corner chart -/

set_option maxHeartbeats 1600000 in
-- the interfaces of the two charts, the core theorem and the realisations are combined
include HR hN hC Hb hρ hρ' in
/-- **The pull-back of forms from `N_{s,j}` to `C_{s',j'}`** at the points over `a = 0`. -/
theorem p1brc_half_NC (s : Fin 3) (j : Fin nN) (s' : Fin 3) (j' : Fin nC)
    (x : (p1gbΨ D In h322 (.N s j)).O) (ha : x.down.1.1 = 0)
    (hx : x ∈ p1bz8V D (.N s j) (.C s' j')) :
    P1byHalf (ΦN) (ΦC) (p1bz8Tau D (.N s j) (.C s' j')) (p1bz8V D (.N s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .N s j) (j := .C s' j') y y' t) x := by
  obtain ⟨y₀', h₁', h₂', e, f, W, P, Q, M, hτ⟩ := p1nc1_transition_NC HR hN hC hx ha
  obtain ⟨As, hAs, GS, r, hr0, HN, HC⟩ := Hb
  have LC := M.lift
  have L := LC.lift
  have hWo : IsOpen W := M.isOpen.1
  have hWx : x.down.1 ∈ W := M.isOpen.2
  have hWd := p1nsi_isScDomain hWo
  have hQs : IsScSmooth (E := ENN) (F := ECC) W Q := LC.smooth
  have hQ0 : Q x.down.1 = y₀'.down.1 := LC.base
  have hQΛ : ∀ z ∈ W, (Q z).1.1 ∈ t4kΛ := fun z hz =>
    p1brc15_O (LC.mem_O z hz) (LC.fst_ne z hz)
  have sx := HN x.down.1.2 ((p1brc15_norm_N x).trans_le (hρ s j))
  have sy := HC y₀'.down.1.2 ((p1co_lt (p1cuPt y₀'.down)).trans_le (hρ' s' j'))
  set C₀ : NTChart sphTree2 ntCentre2 := p1bucC2 D.CC D.hC1 with hC₀
  have h01 : ∀ o, C₀.A.s0 o = 1 := p1cc_s0A2 D.hC1
  obtain ⟨Is, hIs⟩ := p1brc_in_N (V := ℂ)
    (W := p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) As NF.C C₀ NF.hs0 h01 D.CT.hδ0 D.CT.hmono
    D.CT.hδ NF.hδ D.hA D.hDN
  obtain ⟨Ot, hOt⟩ := p1brc_ou_C D.CC D.hC1
  have Nt := P1brcOu.pre (V₂ := ℂ) (W₂ := p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)
    (G₂ := W) (f := Q) (fun z hz => hQΛ z hz) (hOt {q | q.1.1 ∈ t4kΛ} fun q hq => hq)
  obtain ⟨G, T, hG, hG₀, hGW, hTf, HT⟩ := p1brc13_core
    (p1brcCh C₀ D.CT.hδ0 D.CT.hmono D.CT.hδ) h01 hAs GS D.hA D.hDN D.hG D.h1
    (p1csA2_isStdNeck D.CC) (p1ccD2 D.CC) (p1csA2_glueCharts D.CC) (p1cc_s0A2 D.hC1)
    (V₀ := ℂ) (W₀ := p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)
    (x := fun z => z.2) (x' := fun z => p1ccPB D.hC1 (Q z).2)
    (Wq' := fun z => p1brcWC D.CC (Q z)) (Fm' := fun z => p1brcFC D.CC (Q z))
    L ha
    (((ScBanach.const ℂ).prodFstOp _).isScSmooth hWd)
    (((ScBanach.const ℂ).prodSndOp _).isScSmooth hWd)
    (p1brc15_PB_smooth hWo hQs)
    (fun z _ => p1brc13_WN _) (fun z _ => p1brc13_WC D.CC (Q z)) hr0 sx.1
    (by rw [hQ0]; exact sy.1.1) sx.2 (hIs W fun z => z.2) Nt
    (fun t ht => p1brc_far_N NF.C C₀ NF.hs0 hAs GS D.CT.hδ0 D.CT.hmono D.CT.hδ D.hA D.hDN D.hG D.h1
      hr0 sx.1 ht)
    (fun t ht => P1brcFar.pre hWo hWx hQs (p1brc_far_C D C₀ hAs GS (D.κC s' j')
      (hQΛ _ hWx) hr0 (by rw [hQ0]; exact sy.2 _ (p1nc1_a1 s' j' y₀' h₁') (p1brc15_a1 y₀')) ht))
    (fun F₁ F₂ w₁ w₂ h1 h2 => p1brc13_Radd D.CC F₁ F₂ w₁ w₂ h1 h2)
    (fun z F₁ F₂ => p1brc15_FC_add (Q z) F₁ F₂)
  have hGd := p1nsi_isScDomain hG
  have hQG : IsScSmooth (E := ENN) (F := ECC) G Q := hQs.of_subset hGd hGW
  have hrad : ∀ z ∈ G, ‖(Q z).1‖ < (ΦC).r := fun z hz =>
    ((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 (LC.mem_O z (hGW hz))).1.trans
      (p1bc_ntSpA1_lt_ntA0 D.CC)
  have hP := p1by_fib_P (V' := ℂ) (W := p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) (ΦC) hG
    (b := fun z => (Q z).1) (hQG.fst hGd) hrad
  refine p1by_half_of_fib hG hG₀ (P1BvFib.comp hG hP hTf) fun y _ hy y' hyy => ?_
  have hy1 : y'.down.1 = Q y.down.1 := by rw [← hyy]; exact (hτ y (hGW hy)).2
  refine ⟨fun ζ _ => ?_, fun t ht g w ξ hw => ?_⟩
  · have h := (ΦC).idem _ (hrad _ hy) (T y.down.1 ζ)
    rw [← hy1] at h ⊢
    exact h
  · obtain ⟨hz, F, hF, hr, hO⟩ := p1brc12_N_out NF In h322 (hrN s j) hw
    obtain ⟨F', hF', H⟩ := HT _ hy F _ hF hr
    have hI := H M.lab (fun g g' => p1by_iso_unique (In := In) (h322 := h322) rfl g g') hO g
    have e1 : (P y.down.1).1 = y'.down.1.1.2 := by rw [hy1]; exact (LC.snd _ (hGW hy)).symm
    have h1 : y'.down.1.1.1 ≠ 0 := by rw [hy1]; exact LC.fst_ne _ (hGW hy)
    rw [e1, ← hy1] at hI
    refine p1brc11_C_int CF In h322 hrC hrN hrT h1 (V := T y.down.1 w.1.down) ?_ hF'
      (p1brc11_anti g.symm hz) hI
    refine (ht w).trans ?_
    rw [← hy1]
    rfl

/-! ## 2. From a corner chart to a chart with one node -/

set_option maxHeartbeats 1600000 in
-- the interfaces of the two charts, the core theorem and the realisations are combined
include HR hN hC Hb hρ hρ' in
/-- **The pull-back of forms from `C_{s',j'}` to `N_{s,j}`** at the points with `a₁ ≠ 0`,
`a₂ = 0`. -/
theorem p1brc_half_CN (s : Fin 3) (j : Fin nN) (s' : Fin 3) (j' : Fin nC)
    (x : (p1gbΨ D In h322 (.C s' j')).O) (h₁ : x.down.1.1.1 ≠ 0) (h₂ : x.down.1.1.2 = 0)
    (hx : x ∈ p1bz8V D (.C s' j') (.N s j)) :
    P1byHalf (ΦC) (ΦN) (p1bz8Tau D (.C s' j') (.N s j)) (p1bz8V D (.C s' j') (.N s j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s' j') (j := .N s j) y y' t) x := by
  obtain ⟨y₀', ha', e, f, W₀, P, X, M, hτ⟩ := p1nc1_transition_CN HR hN hC hx h₁ h₂
  obtain ⟨As, hAs, GS, r, hr0, HN, HC⟩ := Hb
  have LN := M.lift
  have hW₀o : IsOpen W₀ := M.isOpen.1
  have hW₀x : x.down.1 ∈ W₀ := M.isOpen.2
  set W : Set ((ECC) 0) := W₀ ∩ {q | q.1.1 ∈ t4kΛ} with hWdef
  have hWo : IsOpen W := hW₀o.inter (isOpen_t4kΛ.preimage (continuous_fst.comp continuous_fst))
  have hWx : x.down.1 ∈ W := ⟨hW₀x, p1nc1_a1 s' j' x h₁⟩
  have hWd := p1nsi_isScDomain hWo
  have L := LN.lift.mono hWo hWx inter_subset_left
  have hXs := LN.smooth.of_subset hWd inter_subset_left
  have hX0 : X x.down.1 = y₀'.down.1.2 := LN.base
  have hPXs : IsScSmooth (E := ECC) (F := ENN) W₀ fun q => ((P q).1, X q) := M.smooth.1
  have sx := HC x.down.1.2 ((p1co_lt (p1cuPt x.down)).trans_le (hρ' s' j'))
  have sy := HN y₀'.down.1.2 ((p1brc15_norm_N y₀').trans_le (hρ s j))
  obtain ⟨Is, hIs⟩ := p1brc_in_C D.CC D.hC1 As NF.C NF.hs0
  obtain ⟨Ot, hOt⟩ := p1brc_ou_N (V := ℂ × ℂ) (W := ntEuSc D.CC) NF.C D.CT.hδ0 D.CT.hmono D.CT.hδ
    NF.hδ D.hA D.hDN
  obtain ⟨G, T, hG, hG₀, hGW, hTf, HT⟩ := p1brc13_core
    (p1brcCh NF.C D.CT.hδ0 D.CT.hmono D.CT.hδ) NF.hs0 hAs GS
    (p1csA2_isStdNeck D.CC) (p1ccD2 D.CC) (p1csA2_glueCharts D.CC) (p1cc_s0A2 D.hC1)
    D.hA D.hDN D.hG D.h1
    (V₀ := ℂ × ℂ) (W₀ := ntEuSc D.CC) (X' := sphTree2.X)
    (x := fun q => p1ccPB D.hC1 q.2) (x' := X)
    (Wq := p1brcWC D.CC) (Fm := p1brcFC D.CC)
    (Wq' := fun q => p1bxPre (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (X q)))
    (Fm' := fun q F => p1bucOm (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (X q)) F)
    L h₂ (p1brc15_a2_smooth hWo)
    (p1brc15_PB_smooth hWo ((ScOperator.id (ECC)).isScSmooth hWd))
    hXs
    (fun q hq => (p1brc13_WC D.CC q).trans (by rw [sdnl_cZ_eq hq.2.1]))
    (fun q _ => p1brc13_WN _) hr0 sx.1.1
    (by rw [hX0]; exact sy.1) sx.1.2 (hIs W fun q hq => hq.2) (hOt W X)
    (fun t ht => p1brc_far_C D NF.C hAs GS (D.κC s' j') hWx.2 hr0
      (sx.2 _ hWx.2 (p1brc15_a1 x)) ht)
    (fun t ht => P1brcFar.pre hW₀o hW₀x hPXs (p1brc_far_N NF.C NF.C NF.hs0 hAs GS D.CT.hδ0
      D.CT.hmono D.CT.hδ D.hA D.hDN D.hG D.h1 hr0 (by rw [hX0]; exact sy.1) ht))
    (fun F₁ F₂ w₁ w₂ h1 h2 => p1brc13_Radd NF.C F₁ F₂ w₁ w₂ h1 h2)
    (fun q F₁ F₂ => p1brc13_OmAdd _ F₁ F₂)
  have hGd := p1nsi_isScDomain hG
  have hGW₀ : G ⊆ W₀ := hGW.trans inter_subset_left
  have hQG := hPXs.of_subset hGd hGW₀
  have hrad : ∀ z ∈ G, ‖(P z).1‖ < (ΦN).r := fun z hz =>
    ((norm_le_pi_norm (p1gb10L NF (((P z).1, X z) : (ENN) 0)).1 p1nbJ).trans_lt
      (p1bv_data_N NF s j (hrN s j) (M.smooth.2.2 z (hGW₀ hz))).2.1).trans_le
        (p1gb9_ntSpA1_le_ntA0 NF.C)
  have hP := p1by_fib_P (V' := ℂ × ℂ) (W := ntEuSc D.CC) (ΦN) hG
    (b := fun z => (P z).1) (hQG.fst hGd) hrad
  refine p1by_half_of_fib hG hG₀ (P1BvFib.comp hG hP hTf) fun y _ hy y' hyy => ?_
  have hy1 : y'.down.1 = ((P y.down.1).1, X y.down.1) := by rw [← hyy]; exact (hτ y (hGW₀ hy)).2
  have e1 : (P y.down.1).1 = y'.down.1.1 := by rw [hy1]
  have e2 : X y.down.1 = y'.down.1.2 := by rw [hy1]
  refine ⟨fun ζ _ => ?_, fun t ht g w ξ hw => ?_⟩
  · have h := (ΦN).idem _ (hrad _ hy) (T y.down.1 ζ)
    rw [e1] at h ⊢
    exact h
  · have h1 : y.down.1.1.1 ≠ 0 := (hGW hy).2.1
    obtain ⟨hz, F, hF, hr, hO⟩ := p1brc11_C_out CF In h322 hrC hrN hrT h1 hw
    obtain ⟨F', hF', H⟩ := HT _ hy F _ hF hr
    have hI := H M.lab (fun g g' => p1by_iso_unique (In := In) (h322 := h322) rfl g g') hO g
    rw [e1, e2] at hI
    refine p1brc12_N_int NF In h322 (hrN s j) (V := T y.down.1 w.1.down) ?_ hF'
      (p1brc11_anti g.symm hz) hI
    refine (ht w).trans ?_
    rw [← e1]
    rfl

/-! ## 3. Between two corner charts -/

set_option maxHeartbeats 1600000 in
-- the interfaces of the two charts, the core theorem and the realisations are combined
include HR hC Hb hρ' in
/-- **The pull-back of forms from `C_{s,j}` to `C_{s',j'}`** at the points with `a₁ ≠ 0`,
`a₂ = 0`. -/
theorem p1brc_half_CC (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC)
    (x : (p1gbΨ D In h322 (.C s j)).O) (h₁ : x.down.1.1.1 ≠ 0) (h₂ : x.down.1.1.2 = 0)
    (hx : x ∈ p1bz8V D (.C s j) (.C s' j')) :
    P1byHalf (ΦC) (ΦC) (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j) (j := .C s' j') y y' t) x := by
  obtain ⟨y₀', h₁', h₂', e, f, W₀, P, Q, M, hτ⟩ := p1nc1_transition_CC HR hC hx h₁ h₂
  obtain ⟨As, hAs, GS, r, hr0, HN, HC⟩ := Hb
  have LC := M.lift
  have hW₀o : IsOpen W₀ := M.isOpen.1
  have hW₀x : x.down.1 ∈ W₀ := M.isOpen.2
  set W : Set ((ECC) 0) := W₀ ∩ {q | q.1.1 ∈ t4kΛ} with hWdef
  have hWo : IsOpen W := hW₀o.inter (isOpen_t4kΛ.preimage (continuous_fst.comp continuous_fst))
  have hWx : x.down.1 ∈ W := ⟨hW₀x, p1nc1_a1 s j x h₁⟩
  have hWd := p1nsi_isScDomain hWo
  have L := LC.lift.mono hWo hWx inter_subset_left
  have hQ₀ : IsScSmooth (E := ECC) (F := ECC) W₀ Q := LC.smooth
  have hQs := hQ₀.of_subset hWd inter_subset_left
  have hQ0 : Q x.down.1 = y₀'.down.1 := LC.base
  have hQΛ : ∀ z ∈ W₀, (Q z).1.1 ∈ t4kΛ := fun z hz =>
    p1brc15_O (LC.mem_O z hz) (LC.fst_ne z hz)
  have sx := HC x.down.1.2 ((p1co_lt (p1cuPt x.down)).trans_le (hρ' s j))
  have sy := HC y₀'.down.1.2 ((p1co_lt (p1cuPt y₀'.down)).trans_le (hρ' s' j'))
  set C₀ : NTChart sphTree2 ntCentre2 := p1bucC2 D.CC D.hC1 with hC₀
  have h01 : ∀ o, C₀.A.s0 o = 1 := p1cc_s0A2 D.hC1
  obtain ⟨Is, hIs⟩ := p1brc_in_C D.CC D.hC1 As C₀ h01
  obtain ⟨Ot, hOt⟩ := p1brc_ou_C D.CC D.hC1
  have Nt := P1brcOu.pre (V₂ := ℂ × ℂ) (W₂ := ntEuSc D.CC)
    (G₂ := W) (f := Q) (fun z hz => hQΛ z hz.1) (hOt {q | q.1.1 ∈ t4kΛ} fun q hq => hq)
  obtain ⟨G, T, hG, hG₀, hGW, hTf, HT⟩ := p1brc13_core
    (p1brcCh C₀ D.CT.hδ0 D.CT.hmono D.CT.hδ) h01 hAs GS
    (p1csA2_isStdNeck D.CC) (p1ccD2 D.CC) (p1csA2_glueCharts D.CC) (p1cc_s0A2 D.hC1)
    (p1csA2_isStdNeck D.CC) (p1ccD2 D.CC) (p1csA2_glueCharts D.CC) (p1cc_s0A2 D.hC1)
    (V₀ := ℂ × ℂ) (W₀ := ntEuSc D.CC)
    (x := fun q => p1ccPB D.hC1 q.2) (x' := fun z => p1ccPB D.hC1 (Q z).2)
    (Wq := p1brcWC D.CC) (Fm := p1brcFC D.CC)
    (Wq' := fun z => p1brcWC D.CC (Q z)) (Fm' := fun z => p1brcFC D.CC (Q z))
    L h₂ (p1brc15_a2_smooth hWo)
    (p1brc15_PB_smooth hWo ((ScOperator.id (ECC)).isScSmooth hWd))
    (p1brc15_PB_smooth hWo hQs)
    (fun q hq => (p1brc13_WC D.CC q).trans (by rw [sdnl_cZ_eq hq.2.1]))
    (fun z _ => p1brc13_WC D.CC (Q z)) hr0 sx.1.1
    (by rw [hQ0]; exact sy.1.1) sx.1.2 (hIs W fun q hq => hq.2) Nt
    (fun t ht => p1brc_far_C D C₀ hAs GS (D.κC s j) hWx.2 hr0 (sx.2 _ hWx.2 (p1brc15_a1 x)) ht)
    (fun t ht => P1brcFar.pre hW₀o hW₀x hQ₀ (p1brc_far_C D C₀ hAs GS (D.κC s' j')
      (hQΛ _ hW₀x) hr0 (by rw [hQ0]; exact sy.2 _ (p1nc1_a1 s' j' y₀' h₁') (p1brc15_a1 y₀')) ht))
    (fun F₁ F₂ w₁ w₂ h1 h2 => p1brc13_Radd D.CC F₁ F₂ w₁ w₂ h1 h2)
    (fun z F₁ F₂ => p1brc15_FC_add (Q z) F₁ F₂)
  have hGd := p1nsi_isScDomain hG
  have hGW₀ : G ⊆ W₀ := hGW.trans inter_subset_left
  have hQG : IsScSmooth (E := ECC) (F := ECC) G Q := hQ₀.of_subset hGd hGW₀
  have hrad : ∀ z ∈ G, ‖(Q z).1‖ < (ΦC).r := fun z hz =>
    ((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 (LC.mem_O z (hGW₀ hz))).1.trans
      (p1bc_ntSpA1_lt_ntA0 D.CC)
  have hP := p1by_fib_P (V' := ℂ × ℂ) (W := ntEuSc D.CC) (ΦC) hG
    (b := fun z => (Q z).1) (hQG.fst hGd) hrad
  refine p1by_half_of_fib hG hG₀ (P1BvFib.comp hG hP hTf) fun y _ hy y' hyy => ?_
  have hy1 : y'.down.1 = Q y.down.1 := by rw [← hyy]; exact (hτ y (hGW₀ hy)).2
  refine ⟨fun ζ _ => ?_, fun t ht g w ξ hw => ?_⟩
  · have h := (ΦC).idem _ (hrad _ hy) (T y.down.1 ζ)
    rw [← hy1] at h ⊢
    exact h
  · obtain ⟨hz, F, hF, hr, hO⟩ := p1brc11_C_out CF In h322 hrC hrN hrT (hGW hy).2.1 hw
    obtain ⟨F', hF', H⟩ := HT _ hy F _ hF hr
    have hI := H M.lab (fun g g' => p1by_iso_unique (In := In) (h322 := h322) rfl g g') hO g
    have e1 : (P y.down.1).1 = y'.down.1.1.2 := by rw [hy1]; exact (LC.snd _ (hGW₀ hy)).symm
    have h1 : y'.down.1.1.1 ≠ 0 := by rw [hy1]; exact LC.fst_ne _ (hGW₀ hy)
    rw [e1, ← hy1] at hI
    refine p1brc11_C_int CF In h322 hrC hrN hrT h1 (V := T y.down.1 w.1.down) ?_ hF'
      (p1brc11_anti g.symm hz) hI
    refine (ht w).trans ?_
    rw [← hy1]
    rfl

end Half

end GWMemoir
