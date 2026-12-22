import GWMemoir.P1BunWa10

/-!
# The bundle transitions between the charts at `D₁₂₃` and the corner charts at `a₁ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: the transitions
of the strong bundle over `Z̄_{0,3}(ℙ¹, [ℙ¹])` near the maps with one node and a stabilization by
the chain (§2.4, §3.1, Lemma 3.17).

* **`p1bwt_half_TC`**: at the points of `T_j` over `a = 0` in the overlap with `C_{s,j'}` the
  pull-back of forms is an sc-smooth local fibre map;
* **`p1bwt_half_CT`**: the same from `C_{s,j'}` to `T_j`, at the points with `a₁ = 0`, `a₂ ≠ 0`;
* **`p1bwt_half_CC`**: the same between two corner charts, at the points with `a₁ = 0`, `a₂ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
local notation "ΦT" => p1bcTFam D.CT

set_option hygiene false in
local notation "RR" => p1byReal (NF := NF) (TF := TF) CF In h322 hrN hrT hrC

set_option hygiene false in
local notation "ETT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)
set_option hygiene false in
local notation "ECC" => parDom (ℂ × ℂ) (ntEuSc D.CC)

/-! ## 1. The source and target data at the points of the charts -/

/-- The section of a point of `T_j` is below the radius. -/
lemma p1bwt_norm_T {j : Fin nT} (y : (p1g2Psi D (.T j)).O) :
    ‖(p1tc1X (D := D) y.down.1).2‖ < D.rT j :=
  p1to_lt (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In y.down)) (p1tuPt_lt (p1t1In y.down)))

/-- The parameter of a point of `C_{s,j}` lies in the domain of the projections. -/
lemma p1bwt_par_C {s : Fin 3} {j : Fin nC} (y : (p1g2Psi D (.C s j)).O) :
    ‖y.down.1.1‖ < (ΦC).r := by
  have h := (p1bv_par_C y).1
  rw [p1bcℓ_norm] at h
  exact h.trans (p1bc_ntSpA1_lt_ntA0 D.CC)

/-- The gluing parameter and the section of a chart at `D₁₂₃` are sc-smooth. -/
lemma p1bwt_X_smooth {V : Set (ETT 0)} (hV : IsOpen V) :
    IsScSmooth (E := ETT) (F := ScBanach.const ℂ) V (fun z => (p1tc1X (D := D) z).1) ∧
    IsScSmooth (E := ETT) (F := p1NEuSc (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT)) V (fun z => (p1tc1X (D := D) z).2) := by
  have hd : IsScDomain (ETT) V := p1nsi_isScDomain hV
  have h := (isScSmooth_p1ttJ D.CT D.hle).of_subset hd (subset_univ V)
  exact ⟨h.fst hd, h.snd hd⟩

/-- The normal-form data of `T_j` in terms of `p1tc1X`. -/
lemma p1bwt_eta_T {j : Fin nT} (y : (p1gbΨ D In h322 (.T j)).O) :
    p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
      (p1tc1X (D := D) y.down.1).2 = ntKEta D.CT y.down.1.2 :=
  p1bw_kEta D.CT D.hle y.down.1.2

variable (hCT : ∀ o, D.CT.A.s0 o = 1) {R R' : p1Conf3 → ℝ} (HR : P1tc1RadD D R R')
  (hT : ∀ j, D.rT j ≤ R (D.cT j)) (hC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) {r r' : ℝ}
  (Hb : P1bwtRadD D.CT D.CC₀ D.hC1 r r') (hr : ∀ j, D.rT j ≤ r) (hr' : ∀ s j, D.rC s j ≤ r')

/-! ## 2. From a chart at `D₁₂₃` to a corner chart -/

include hCT HR hT hC Hb hr hr' in
/-- **The pull-back of forms from `T_j` to `C_{s,j'}`** at the points over `a = 0`. -/
theorem p1bwt_half_TC (j : Fin nT) (s : Fin 3) (j' : Fin nC) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha : p1bvTa In h322 j x = 0) (hx : x ∈ p1bz8V D (.T j) (.C s j')) :
    P1byHalf (ΦT) (ΦC) (p1bz8Tau D (.T j) (.C s j')) (p1bz8V D (.T j) (.C s j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .T j) (j := .C s j') y y' t) x := by
  obtain ⟨y₀', h₁', h₂', x₀', e, f, N₂, V, P, K, X, W, Q, M, hτ⟩ :=
    p1tc1_transition_TC HR hT hC hx ha
  obtain ⟨ε, hε, H1, -, -, s1, s2⟩ := Hb
  have L := M.lift
  obtain ⟨ka, kx⟩ := p1bwt_X_smooth (D := D) L.isOpen
  have hxs := s1 (p1tc1X (D := D) x.down.1).2 ((p1bwt_norm_T x).trans_le (hr j))
  have hx' := s2 y₀'.down.1.2 y₀'.down.1.1.2 x₀'
    ((p1co_lt (p1cuPt y₀'.down)).trans_le (hr' s j')) M.sec
  obtain ⟨G, T, hG, hG₀, hGV, hTf, HT⟩ := H1 L ka kx ha hxs.1 hxs.2 (by rw [L.base]; exact hx'.1)
  obtain ⟨G', E, hG', hG₀', hEf, hEP, HE⟩ := p1bwt_tgtC (NF := NF) (TF := TF) CF In h322 hrN hrT
    hrC hCT (p1tc1_a2 s j' y₀' h₂') (p1bwt_par_C y₀')
  have hQs := M.map.smooth
  set G₁ : Set (ETT 0) := G ∩ (W ∩ Q ⁻¹' G') with hG₁def
  have hG₁ : IsOpen G₁ :=
    hG.inter ((hQs 0).continuousOn_base.isOpen_inter_preimage M.map.isOpen hG')
  have hxG : x.down.1 ∈ G₁ := ⟨hG₀, M.map.mem, by
    change Q x.down.1 ∈ G'
    rw [M.map.base]; exact hG₀'⟩
  have hA : P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc D.CT) (X := (ΦT).X)
      (Y := (ΦC).X) G₁ fun z => (E (Q z)).comp (T z) :=
    P1BvFib.comp hG₁ (p1by_fib_pre hG₁ hG'
      (hQs.of_subset (p1nsi_isScDomain hG₁) fun q hq => hq.2.1) (fun q hq => hq.2.2) hEf)
      (hTf.mono hG₁ inter_subset_left)
  refine p1by_half_of_fib hG₁ hxG hA fun y _ hy y' hyy => ?_
  have hy1 : y'.down.1 = Q y.down.1 := by rw [← hyy]; exact (hτ y hy.2.1).2
  have hyV := M.map.sub hy.2.1
  refine ⟨fun ζ _ => ?_, fun t ht g w ξ hw => ?_⟩
  · have h := hEP _ hy.2.2 (T y.down.1 ζ)
    rw [← hy1] at h ⊢
    exact h
  · have h0 := p1bwt_T_out TF In h322 (hrT j) hw
    rw [← p1bwt_eta_T In h322 y] at h0
    have h1 := (HT _ hy.1).2 (fun g g' => p1by_iso_unique (In := In) (h322 := h322) rfl g g') _ _ h0 g
    have e1 : (P y.down.1).1 = y'.down.1.1.1 := by rw [hy1]; exact (M.map.fst _ hy.2.1).symm
    have e2 : p1ccEt1 D.CC (X y.down.1) = p1bwtEC D y'.down.1 := by
      rw [hy1]; exact (M.map.glue _ hy.2.1).symm
    have e3 : K y.down.1 = nodeSa_c y'.down.1.1.2 := by
      rw [hy1]
      exact (M.map.cZ _ hy.2.1).symm.trans (sdnl_cZ_eq (M.map.snd_ne _ hy.2.1))
    have h2 : P1bwtInt D.CT (D.κC s j') y'.down.1.1.1 (p1bwtEC D y'.down.1)
        (p1tcMC (p1cdTau s) (nodeSa_c y'.down.1.1.2)) (p1bz7Ob D (.C s j') y')
        (T y.down.1 w.1.down) (g.symm.φ.pullbackForm ξ) := by
      rw [← e1, ← e2, ← e3]; exact h1
    refine HE s j' y' (by rw [hy1]; exact hy.2.2) (t w) _ _ ?_ h2
    exact (ht w).trans (congrArg (fun q => E q (T y.down.1 w.1.down)) hy1.symm)

/-! ## 3. From a corner chart to a chart at `D₁₂₃` -/

include hCT HR hT hC Hb hr hr' in
/-- **The pull-back of forms from `C_{s,j'}` to `T_j`** at the points with `a₁ = 0`, `a₂ ≠ 0`. -/
theorem p1bwt_half_CT (j : Fin nT) (s : Fin 3) (j' : Fin nC) (x : (p1gbΨ D In h322 (.C s j')).O)
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 ≠ 0) (hx : x ∈ p1bz8V D (.C s j') (.T j)) :
    P1byHalf (ΦC) (ΦT) (p1bz8Tau D (.C s j') (.T j)) (p1bz8V D (.C s j') (.T j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j') (j := .T j) y y' t) x := by
  obtain ⟨y₀', ha', x₁, e, f, N₂, V, P, K, X, W, Q, M, hτ⟩ :=
    p1tc1_transition_CT HR hT hC hx h₁ h₂
  obtain ⟨ε, hε, -, H1, -, s1, s2⟩ := Hb
  have hΛ := p1tc1_a2 s j' x h₂
  obtain ⟨V', hV', hxV', hVV', ka, kx⟩ := p1bwt_x_smooth HR.sig D.hC1 HR.radC (D.κC s j')
    M.lift.isOpen M.lift.mem hΛ ((p1co_lt (p1cuPt x.down)).trans_le (hC s j'))
    fun q hq => (M.src q hq).2
  have L := M.lift.restrict hV' hxV' hVV'
  have hxs := s2 x.down.1.2 x.down.1.1.2 (x₁ x.down.1)
    ((p1co_lt (p1cuPt x.down)).trans_le (hr' s j')) (M.src _ M.lift.mem).2
  have hx' := s1 (p1tc1X (D := D) y₀'.down.1).2 ((p1bwt_norm_T y₀').trans_le (hr j))
  obtain ⟨G, T, hG, hG₀, hGV, hTf, HT⟩ := H1 L ka kx h₁ hxs.1 hxs.2 (by rw [L.base]; exact hx'.1)
  obtain ⟨G', S, hG', hG₀', hSf, HS⟩ := p1bwt_srcC (NF := NF) (TF := TF) CF In h322 hrN hrT
    hrC hCT hΛ
  set G₁ : Set (ECC 0) := G ∩ (W ∩ G') with hG₁def
  have hG₁ : IsOpen G₁ := hG.inter (M.map.isOpen.inter hG')
  have hA : P1BvFib (V := ℂ × ℂ) (W := ntEuSc D.CC) (X := (ΦC).X) (Y := (ΦT).X) G₁
      fun z => (T z).comp (S z) :=
    P1BvFib.comp hG₁ (hTf.mono hG₁ inter_subset_left) (hSf.mono hG₁ fun q hq => hq.2.2)
  refine p1by_half_of_fib hG₁ ⟨hG₀, M.map.mem, hG₀'⟩ hA fun y _ hy y' hyy => ?_
  have hy1 : y'.down.1 = Q y.down.1 := by rw [← hyy]; exact (hτ y hy.2.1).2
  have hyV := M.map.sub hy.2.1
  have e1 : (P y.down.1).1 = p1bvTa In h322 j y' := by
    have h := M.map.fst _ hy.2.1
    rw [← hy1] at h
    exact h.symm
  refine ⟨fun ζ _ => ?_, fun t ht g w ξ hw => ?_⟩
  · have h := (HT _ hy.1).1 (S y.down.1 ζ)
    rw [e1] at h
    exact (congrArg (fun Z : ScOperator (ntFib D.CT) (ntFib D.CT) => Z 0 _) (p1bv_P_T y')).trans h
  · have h0 := HS s j' y hy.2.2 w ξ hw
    obtain ⟨k1, k2⟩ := M.src _ hyV
    have h0' : P1bwtOut D.CT (D.κC s j') y.down.1.1.1 (p1ccEt1 D.CC (x₁ y.down.1))
        (p1tcMC (p1cdTau s) (sdnl_cZ y.down.1.1.2)) (p1bz7Ob D (.C s j') y)
        (S y.down.1 w.1.down) ξ := by
      rw [k2, sdnl_cZ_eq k1]; exact h0
    have h1 := (HT _ hy.1).2 (fun g g' => p1by_iso_unique (In := In) (h322 := h322) rfl g g') _ _ h0' g
    have e2 : p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (X y.down.1) = ntKEta D.CT y'.down.1.2 := by
      rw [← M.map.sec _ hy.2.1, ← hy1]; exact p1bwt_eta_T In h322 y'
    have e3 : K y.down.1 = D.κT j + y'.down.1.1.1 := by
      rw [hy1]; exact (M.map.kap _ hy.2.1).symm
    refine p1bwt_T_int TF In h322 (hrT j) (v := t w) ?_
    have hu : (t w).1.down = T y.down.1 (S y.down.1 w.1.down) := ht w
    have e4 : p1bwtWT D In h322 j y' = p1tcMT (D.lT j) (K y.down.1) := by rw [e3]
    rw [hu, ← e1, ← e2, e4]
    exact h1

/-! ## 4. Between two corner charts -/

include hCT HR hC Hb hr' in
/-- **The pull-back of forms from `C_{s,j}` to `C_{s',j'}`** at the points with `a₁ = 0`,
`a₂ ≠ 0`. -/
theorem p1bwt_half_CC (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC)
    (x : (p1gbΨ D In h322 (.C s j)).O) (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 ≠ 0)
    (hx : x ∈ p1bz8V D (.C s j) (.C s' j')) :
    P1byHalf (ΦC) (ΦC) (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j) (j := .C s' j') y y' t) x := by
  obtain ⟨y₀', h₁', h₂', x₁, x₀', e, f, N₂, V, P, K, X, W, Q, M, hτ⟩ :=
    p1tc1_transition_CC HR hC hx h₁ h₂
  obtain ⟨ε, hε, -, -, H1, -, s2⟩ := Hb
  have hΛ := p1tc1_a2 s j x h₂
  obtain ⟨V', hV', hxV', hVV', ka, kx⟩ := p1bwt_x_smooth HR.sig D.hC1 HR.radC (D.κC s j)
    M.lift.isOpen M.lift.mem hΛ ((p1co_lt (p1cuPt x.down)).trans_le (hC s j))
    fun q hq => (M.src q hq).2
  have L := M.lift.restrict hV' hxV' hVV'
  have hxs := s2 x.down.1.2 x.down.1.1.2 (x₁ x.down.1)
    ((p1co_lt (p1cuPt x.down)).trans_le (hr' s j)) (M.src _ M.lift.mem).2
  have hx' := s2 y₀'.down.1.2 y₀'.down.1.1.2 x₀'
    ((p1co_lt (p1cuPt y₀'.down)).trans_le (hr' s' j')) M.sec
  obtain ⟨G, T, hG, hG₀, hGV, hTf, HT⟩ := H1 L ka kx h₁ hxs.1 hxs.2 (by rw [L.base]; exact hx'.1)
  obtain ⟨Gs, S, hGs, hGs₀, hSf, HS⟩ := p1bwt_srcC (NF := NF) (TF := TF) CF In h322 hrN hrT
    hrC hCT hΛ
  obtain ⟨G', E, hG', hG₀', hEf, hEP, HE⟩ := p1bwt_tgtC (NF := NF) (TF := TF) CF In h322 hrN hrT
    hrC hCT (p1tc1_a2 s' j' y₀' h₂') (p1bwt_par_C y₀')
  have hQs := M.map.smooth
  set G₁ : Set (ECC 0) := (G ∩ Gs) ∩ (W ∩ Q ⁻¹' G') with hG₁def
  have hG₁ : IsOpen G₁ := (hG.inter hGs).inter
    ((hQs 0).continuousOn_base.isOpen_inter_preimage M.map.isOpen hG')
  have hxG : x.down.1 ∈ G₁ := ⟨⟨hG₀, hGs₀⟩, M.map.mem, by
    change Q x.down.1 ∈ G'
    rw [M.map.base]; exact hG₀'⟩
  have hA : P1BvFib (V := ℂ × ℂ) (W := ntEuSc D.CC) (X := (ΦC).X) (Y := (ΦC).X) G₁
      fun z => (E (Q z)).comp ((T z).comp (S z)) :=
    P1BvFib.comp hG₁ (p1by_fib_pre hG₁ hG'
      (hQs.of_subset (p1nsi_isScDomain hG₁) fun q hq => hq.2.1) (fun q hq => hq.2.2) hEf)
      (P1BvFib.comp hG₁ (hTf.mono hG₁ fun q hq => hq.1.1) (hSf.mono hG₁ fun q hq => hq.1.2))
  refine p1by_half_of_fib hG₁ hxG hA fun y _ hy y' hyy => ?_
  have hy1 : y'.down.1 = Q y.down.1 := by rw [← hyy]; exact (hτ y hy.2.1).2
  have hyV := M.map.sub hy.2.1
  refine ⟨fun ζ _ => ?_, fun t ht g w ξ hw => ?_⟩
  · have h := hEP _ hy.2.2 (T y.down.1 (S y.down.1 ζ))
    rw [← hy1] at h ⊢
    exact h
  · have h0 := HS s j y hy.1.2 w ξ hw
    obtain ⟨k1, k2⟩ := M.src _ hyV
    have h0' : P1bwtOut D.CT (D.κC s j) y.down.1.1.1 (p1ccEt1 D.CC (x₁ y.down.1))
        (p1tcMC (p1cdTau s) (sdnl_cZ y.down.1.1.2)) (p1bz7Ob D (.C s j) y)
        (S y.down.1 w.1.down) ξ := by
      rw [k2, sdnl_cZ_eq k1]; exact h0
    have h1 := (HT _ hy.1.1).2 (fun g g' => p1by_iso_unique (In := In) (h322 := h322) rfl g g') _ _ h0' g
    have e1 : (P y.down.1).1 = y'.down.1.1.1 := by rw [hy1]; exact (M.map.fst _ hy.2.1).symm
    have e2 : p1ccEt1 D.CC (X y.down.1) = p1bwtEC D y'.down.1 := by
      rw [hy1]; exact (M.map.glue _ hy.2.1).symm
    have e3 : K y.down.1 = nodeSa_c y'.down.1.1.2 := by
      rw [hy1]
      exact (M.map.cZ _ hy.2.1).symm.trans (sdnl_cZ_eq (M.map.snd_ne _ hy.2.1))
    have h2 : P1bwtInt D.CT (D.κC s' j') y'.down.1.1.1 (p1bwtEC D y'.down.1)
        (p1tcMC (p1cdTau s') (nodeSa_c y'.down.1.1.2)) (p1bz7Ob D (.C s' j') y')
        (T y.down.1 (S y.down.1 w.1.down)) (g.symm.φ.pullbackForm ξ) := by
      rw [← e1, ← e2, ← e3]; exact h1
    refine HE s' j' y' (by rw [hy1]; exact hy.2.2) (t w) _ _ ?_ h2
    exact (ht w).trans
      (congrArg (fun q => E q (T y.down.1 (S y.down.1 w.1.down))) hy1.symm)

end GWMemoir
