import GWMemoir.P1BunT6

/-!
# The coordinate maps off the overlap with `Ψ_sm` from ambient fibre maps, and the bundle
transitions of `p1bcNodal`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39, with Lemma 3.17 and Theorem 2.55 for the fibres) and Section 4 (Theorem 1.12,
p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2` with the data `p1bcNodal`.

`P1BtOffFib` asks, for the ordered nodal pairs `(i, i')` of the fields `offNN`, `offNC`,
`offTT`, `offTC`, `offCC` of `P1G2TransIn`, the fibre part of the coordinate map `p1bt7M`
(`mbCoordMap` of the coordinates `p1btEc`, `p1btRc` along `τ = p1nstTau`) near every point of
`Ψ_i` isomorphic to no object of `Ψ_sm`.  Both bundles are `p1bgBundle`s, so by
`GWMemoir.P1BunT6` it is enough that the coordinate map reads `(τ(p k), A(k))` near the point
for an ambient `A`, with an ambient inverse `B` (`P1Bt7Amb`); the base part is the local
sc-diffeomorphism of the field of `P1G2TransIn`.

For the actual charts, `A` is the transport of `(0,1)`-forms on the nodal (or glued) domains
along the isomorphism of domains which gives `τ`, read through the coordinates `T` at the nodal
objects and `Φ` at the glued ones.

## Main results

* `P1Bt7Amb`, `p1bt7Inv`; **`p1bt7_fibPart`**: the fibre part near `x` from `P1Bt7Amb` and a
  local sc-diffeomorphism `τ : W → τ(W)`;
* `p1bt7M`; **`p1bt7_offNN`**, **`p1bt7_offNC`**, **`p1bt7_offTT`**, **`p1bt7_offTC`**,
  **`p1bt7_offCC`**: `P1BtOffFibPair` for the five kinds of pairs from `P1Bt7Amb`;
* `P1Bt7Off`, **`p1bt7_offFib`**: `P1BtOffFib` for `p1bcNodal`;
* **`p1bt7_trans`**: `P1GBTrans` for `p1bcNodal` from `P1Bt5Data` (the fibre charts over the
  overlaps with `Ψ_sm`), `P1BtZero` and `P1Bt7Off`; **`p1bt7_trans_w13`** on the covering family
  of `p1bw13Nodal`;
* witnesses: `p1bt7Amb_id` (all clauses at once for `τ = id`, `M = id`) and `p1bt7_trans_nil`
  (the hypotheses of `p1bt7_trans` together on the family with the smooth chart alone).

The ambient maps `A`, `B` of the actual coordinate maps and the coordinates `T` at the nodal
objects are not built here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Loc

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)}
  (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀' : O') {Φ' : P1FibFam V'}
  (DB' : P1BgBase O' Φ')

variable (Φ Φ') in
/-- **Ambient fibre maps of `M : K → K'` near `x`** along `τ` on `S`: opens `G₀ ∋ x`,
`G₀' ∋ τ x` and maps `A`, `B` sc-smooth on `G₀ × X`, `G₀' × X'` with sc-smooth restrictions to
the `[1]`-parts, such that over the points `y ∈ S` with `y ∈ G₀`, `τ y ∈ G₀'`: `M` reads
`(τ(p k), A(k))`, `B(τ y)` lands in the fibre over `y`, and `A(y)`, `B(τ y)` are inverse to each
other on the fibres. -/
def P1Bt7Amb (τ : ULift.{1} O → ULift.{1} O') (S : Set (ULift.{1} O))
    (M : P1bgY (O := O) Φ → P1bgY (O := O') Φ') (x : ULift.{1} O) : Prop :=
  ∃ (G₀ : Set ((parDom V W) 0)) (G₀' : Set ((parDom V' W') 0))
    (A : (parDom V W) 0 × Φ.X 0 → Φ'.X 0) (A₁ : (parDom V W) 0 × Φ.X 1 → Φ'.X 1)
    (B : (parDom V' W') 0 × Φ'.X 0 → Φ.X 0) (B₁ : (parDom V' W') 0 × Φ'.X 1 → Φ.X 1),
    IsOpen G₀ ∧ x.down.1 ∈ G₀ ∧ IsOpen G₀' ∧ (τ x).down.1 ∈ G₀' ∧
    IsScSmooth (E := (parDom V W).prod Φ.X) (F := Φ'.X) (G₀ ×ˢ univ) A ∧
    IsScSmooth (E := (parDom V W).prod Φ.X.shift) (F := Φ'.X.shift) (G₀ ×ˢ univ) A₁ ∧
    (∀ u ∈ G₀, ∀ ζ, Φ'.X.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ)) ∧
    IsScSmooth (E := (parDom V' W').prod Φ'.X) (F := Φ.X) (G₀' ×ˢ univ) B ∧
    IsScSmooth (E := (parDom V' W').prod Φ'.X.shift) (F := Φ.X.shift) (G₀' ×ˢ univ) B₁ ∧
    (∀ u ∈ G₀', ∀ w, Φ.X.toBase 1 (B₁ (u, w)) = B (u, Φ'.X.toBase 1 w)) ∧
    (∀ k, p1bgP Φ k ∈ S → (p1bgP Φ k).down.1 ∈ G₀ →
      ((M k).down : (parDom V' W') 0 × Φ'.X 0) = ((τ (p1bgP Φ k)).down.1, A k.down.1)) ∧
    (∀ y ∈ S, y.down.1 ∈ G₀ → (τ y).down.1 ∈ G₀' → ∀ w, Φ'.P (τ y).down.1.1 0 w = w →
      Φ.P y.down.1.1 0 (B ((τ y).down.1, w)) = B ((τ y).down.1, w)) ∧
    (∀ y ∈ S, y.down.1 ∈ G₀ → (τ y).down.1 ∈ G₀' → ∀ ζ, Φ.P y.down.1.1 0 ζ = ζ →
      B ((τ y).down.1, A (y.down.1, ζ)) = ζ) ∧
    (∀ y ∈ S, y.down.1 ∈ G₀ → (τ y).down.1 ∈ G₀' → ∀ w, Φ'.P (τ y).down.1.1 0 w = w →
      A (y.down.1, B ((τ y).down.1, w)) = w)

open scoped Classical in
/-- The map `k' ↦ (σ(p k'), B(k'))` where it lands in `K`, else the zero of the fibre. -/
def p1bt7Inv (σ : ULift.{1} O' → ULift.{1} O) (B : (parDom V' W') 0 × Φ'.X 0 → Φ.X 0)
    (k : P1bgY (O := O') Φ') : P1bgY (O := O) Φ :=
  if h : Φ.P (σ (p1bgP Φ' k)).down.1.1 0 (B k.down.1) = B k.down.1 then
    ULift.up ⟨((σ (p1bgP Φ' k)).down.1, B k.down.1), (σ (p1bgP Φ' k)).down.2, h⟩
  else ULift.up ⟨((σ (p1bgP Φ' k)).down.1, 0), (σ (p1bgP Φ' k)).down.2, map_zero _⟩

/-- **The fibre part near `x` from ambient fibre maps**, over a local sc-diffeomorphism
`τ : W → τ(W)` (`x ∈ W ⊆ S`). -/
theorem p1bt7_fibPart {τ : ULift.{1} O → ULift.{1} O'} {S : Set (ULift.{1} O)}
    {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'} {x : ULift.{1} O}
    (hbase : ∃ (Wb : Set (ULift.{1} O)) (g : ULift.{1} O' → ULift.{1} O), x ∈ Wb ∧ Wb ⊆ S ∧
      (saUPolyR hO o₀).IsScDiffeoOn (saUPolyR hO' o₀') τ g Wb (τ '' Wb))
    (H : P1Bt7Amb Φ Φ' τ S M x) :
    ∃ U : Set (ULift.{1} O), IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
      P1BtFibPart (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') M U (τ '' U) := by
  obtain ⟨Wb, g, hxW, hWS, hW⟩ := hbase
  obtain ⟨G₀, G₀', A, A₁, B, B₁, hG₀, hxG, hG₀', hxG', hA, hA₁, hAA, hB, hB₁, hBB, hM, hBK, hBA,
    hAB⟩ := H
  have hc : Continuous fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hc' : Continuous fun y : ULift.{1} O' => (y.down : (parDom V' W') 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set U := (Wb ∩ (fun y : ULift.{1} O => (y.down : (parDom V W) 0)) ⁻¹' G₀) ∩
    τ ⁻¹' ((fun y : ULift.{1} O' => (y.down : (parDom V' W') 0)) ⁻¹' G₀') with hUdef
  have hWo := hW.isOpen_source
  have hUo : IsOpen U :=
    (hW.isScSmoothOn.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hWo.inter (hG₀.preimage hc)) (hG₀'.preimage hc')
  have hUW : U ⊆ Wb := fun y hy => hy.1.1
  have hr := hW.restrict hUo hUW
  have hr' : (saUPolyR hO o₀).IsScDiffeoOn (saUPolyR hO' o₀') τ g U (τ '' U) := by
    rw [hr.image_eq]; exact hr
  have hgτ : ∀ y ∈ U, g (τ y) = y := fun y hy => hW.left_inv y (hUW hy)
  have hN : ∀ k, p1bgP Φ' k ∈ τ '' U →
      ((p1bt7Inv g B k).down : (parDom V W) 0 × Φ.X 0) =
        ((g (p1bgP Φ' k)).down.1, B k.down.1) := by
    rintro k ⟨y, hy, hyk⟩
    have e1 : g (p1bgP Φ' k) = y := by rw [← hyk]; exact hgτ y hy
    have e2 : (k.down.1.1 : (parDom V' W') 0) = (τ y).down.1 := by rw [hyk]; rfl
    have hw : Φ'.P (τ y).down.1.1 0 k.down.1.2 = k.down.1.2 := by
      have h := k.down.2.2
      rwa [e2] at h
    have hmem : Φ.P (g (p1bgP Φ' k)).down.1.1 0 (B k.down.1) = B k.down.1 := by
      have e3 : (k.down.1 : (parDom V' W') 0 × Φ'.X 0) = ((τ y).down.1, k.down.1.2) :=
        Prod.ext e2 rfl
      rw [e1, e3]
      exact hBK y (hWS (hUW hy)) hy.1.2 hy.2 _ hw
    unfold p1bt7Inv
    rw [dif_pos hmem]
  refine ⟨U, hUo, ⟨⟨hxW, hxG⟩, hxG'⟩, hUW.trans hWS, ?_⟩
  refine p1bt6_fibPart hO o₀ DB hO' o₀' DB' hr' hG₀ (fun y hy => hy.1.2) hG₀'
    (by rintro _ ⟨y, hy, rfl⟩; exact hy.2) hA hA₁ hAA hB hB₁ hBB
    (fun y hy ζ hζ => hBA y (hWS (hUW hy)) hy.1.2 hy.2 ζ hζ) ?_
    (fun k hk => hM k (hWS (hUW hk)) hk.1.2) hN
  rintro _ ⟨y, hy, rfl⟩ w hw
  rw [hgτ y hy]
  exact hAB y (hWS (hUW hy)) hy.1.2 hy.2 w hw

end Loc

/-! ## The nodal pairs -/

/-- The retract of `N_{s,j}`. -/
abbrev p1bt7HN {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nN) :=
  p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff
    (D.rN s j)

/-- The base point of `N_{s,j}`. -/
abbrev p1bt7N0 {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nN) :=
  p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff
    (D.hRN s j).pos

/-- The set `O` of `T_j`. -/
abbrev p1bt7OT {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (j : Fin nT) :=
  p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j)

/-- The retract of `T_j`. -/
abbrev p1bt7HT {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (j : Fin nT) :=
  p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j) (D.rT j) (D.ρT j)

/-- The base point of `T_j`. -/
abbrev p1bt7T0 {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (j : Fin nT) :=
  p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j)

/-- The set `O` of `C_{s,j}`. -/
abbrev p1bt7OC {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nC) :=
  p1cuO D.CC isCutoff_stdCutoff (D.rC s j)

/-- The retract of `C_{s,j}`. -/
abbrev p1bt7HC {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nC) :=
  p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j)

/-- The base point of `C_{s,j}`. -/
abbrev p1bt7C0 {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nC) :=
  p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos

section Pairs

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} {In : P1G2TransIn D} {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {hzN : P1GBNZeros NF In h322} {hzT : P1GBTZeros TF In h322} {hzC : P1GBCZeros CF In h322}
  {Y : Type 1} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option hygiene false in
local notation "NB" => p1bcNodal TF CF In h322 NF hzN hzT hzC
set_option hygiene false in
local notation "BB" => p1gbAllB NB
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "ΦT" => p1bcTFam D.CT
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
set_option hygiene false in
local notation "ZB" => p1btZ D In h322
set_option hygiene false in
local notation "ΨB" => p1gbΨ D In h322

variable {Φ : ∀ i (x : (p1gbΨ D In h322 i).O), (BB i).rep.L x →L[ℝ] Y}
  {Φi : ∀ i (x : (p1gbΨ D In h322 i).O), Y →L[ℝ] (BB i).rep.L x}
  {T : ∀ i (x : (p1gbΨ D In h322 i).O), (BB i).rep.L x →L[ℝ] X}
  {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (BB i).rep.L x}

/-- The coordinate map of the pair `(i, i')` along `τ = p1nstTau`. -/
abbrev p1bt7M (Φ : ∀ i (x : (p1gbΨ D In h322 i).O), (BB i).rep.L x →L[ℝ] Y)
    (Φi : ∀ i (x : (p1gbΨ D In h322 i).O), Y →L[ℝ] (BB i).rep.L x)
    (T : ∀ i (x : (p1gbΨ D In h322 i).O), (BB i).rep.L x →L[ℝ] X)
    (Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (BB i).rep.L x) (i i' : P1GIdx nN nT nC) :
    (BB i).K → (BB i').K :=
  mbCoordMap (p1btEc Φ T) (p1btRc Φi Ti) i i' (p1nstTau (p1g2Psi D i) (p1g2Psi D i'))

/-- The local sc-diffeomorphism off the overlap at a point isomorphic to no object of `Ψ_sm`. -/
lemma p1bt7_base {i i' : P1GIdx nN nT nC}
    (hbase : P1gScLocOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i)) {x : (ΨB i).O}
    {y : (ΨB i').O} (hx : ZB i x) (hxy : MBRel (ΨB) i x i' y) :
    ∃ (Wb : Set (ΨB i).O) (g : (ΨB i').O → (ΨB i).O), x ∈ Wb ∧
      Wb ⊆ p1nstV (p1g2Psi D i) (p1g2Psi D i') ∧
      (p1g2Psi D i).P.IsScDiffeoOn (p1g2Psi D i').P (p1nstTau (p1g2Psi D i) (p1g2Psi D i')) g
        Wb (p1nstTau (p1g2Psi D i) (p1g2Psi D i') '' Wb) :=
  hbase x ⟨y, (p1bt_rel_iff x y).1 hxy⟩ ((p1btZ_iff_not_mem x).1 hx)

/-- **`P1BtOffFibPair` for `(N_{s,j}, N_{s,j'})`, `j < j'`** from `P1Bt7Amb`. -/
theorem p1bt7_offNN (s : Fin 3) (j j' : Fin nN) (h : j < j')
    (H : ∀ x y, ZB (.N s j) x → MBRel (ΨB) (.N s j) x (.N s j') y →
      P1Bt7Amb ΦN ΦN (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')))
        (p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')))
        (p1bt7M Φ Φi T Ti (.N s j) (.N s j')) x) :
    P1BtOffFibPair D In h322 BB Φ Φi T Ti (.N s j) (.N s j') := fun x y hx hxy =>
  p1bt7_fibPart (p1bt7HN D s j) (p1bt7N0 D s j) (p1gb10DB NF s j) (p1bt7HN D s j')
    (p1bt7N0 D s j') (p1gb10DB NF s j') (p1bt7_base (In.offNN s j j' h) hx hxy) (H x y hx hxy)

/-- **`P1BtOffFibPair` for `(N_{s,j}, C_{s',j'})`** from `P1Bt7Amb`. -/
theorem p1bt7_offNC (s : Fin 3) (j : Fin nN) (s' : Fin 3) (j' : Fin nC)
    (H : ∀ x y, ZB (.N s j) x → MBRel (ΨB) (.N s j) x (.C s' j') y →
      P1Bt7Amb ΦN ΦC (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')))
        (p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')))
        (p1bt7M Φ Φi T Ti (.N s j) (.C s' j')) x) :
    P1BtOffFibPair D In h322 BB Φ Φi T Ti (.N s j) (.C s' j') := fun x y hx hxy =>
  p1bt7_fibPart (p1bt7HN D s j) (p1bt7N0 D s j) (p1gb10DB NF s j) (p1bt7HC D s' j')
    (p1bt7C0 D s' j') (p1bcCDBj CF s' j') (p1bt7_base (In.offNC s j s' j') hx hxy)
    (H x y hx hxy)

/-- **`P1BtOffFibPair` for `(T_j, T_{j'})`, `j < j'`** from `P1Bt7Amb`. -/
theorem p1bt7_offTT (j j' : Fin nT) (h : j < j')
    (H : ∀ x y, ZB (.T j) x → MBRel (ΨB) (.T j) x (.T j') y →
      P1Bt7Amb ΦT ΦT (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')))
        (p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j')))
        (p1bt7M Φ Φi T Ti (.T j) (.T j')) x) :
    P1BtOffFibPair D In h322 BB Φ Φi T Ti (.T j) (.T j') := fun x y hx hxy =>
  p1bt7_fibPart (p1bt7HT D j) (p1bt7T0 D j) (p1bcTDBj TF j) (p1bt7HT D j')
    (p1bt7T0 D j') (p1bcTDBj TF j') (p1bt7_base (In.offTT j j' h) hx hxy) (H x y hx hxy)

/-- **`P1BtOffFibPair` for `(T_j, C_{s,j'})`** from `P1Bt7Amb`. -/
theorem p1bt7_offTC (j : Fin nT) (s : Fin 3) (j' : Fin nC)
    (H : ∀ x y, ZB (.T j) x → MBRel (ΨB) (.T j) x (.C s j') y →
      P1Bt7Amb ΦT ΦC (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')))
        (p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')))
        (p1bt7M Φ Φi T Ti (.T j) (.C s j')) x) :
    P1BtOffFibPair D In h322 BB Φ Φi T Ti (.T j) (.C s j') := fun x y hx hxy =>
  p1bt7_fibPart (p1bt7HT D j) (p1bt7T0 D j) (p1bcTDBj TF j) (p1bt7HC D s j')
    (p1bt7C0 D s j') (p1bcCDBj CF s j') (p1bt7_base (In.offTC j s j') hx hxy) (H x y hx hxy)

/-- **`P1BtOffFibPair` for `(C_{s,j}, C_{s',j'})`** from `P1Bt7Amb`. -/
theorem p1bt7_offCC (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) (h : P1g2CLt s j s' j')
    (H : ∀ x y, ZB (.C s j) x → MBRel (ΨB) (.C s j) x (.C s' j') y →
      P1Bt7Amb ΦC ΦC (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')))
        (p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')))
        (p1bt7M Φ Φi T Ti (.C s j) (.C s' j')) x) :
    P1BtOffFibPair D In h322 BB Φ Φi T Ti (.C s j) (.C s' j') := fun x y hx hxy =>
  p1bt7_fibPart (p1bt7HC D s j) (p1bt7C0 D s j) (p1bcCDBj CF s j) (p1bt7HC D s' j')
    (p1bt7C0 D s' j') (p1bcCDBj CF s' j') (p1bt7_base (In.offCC s j s' j' h) hx hxy)
    (H x y hx hxy)

variable (Φ Φi T Ti) in
/-- **Ambient fibre maps of the coordinate maps off the overlap** for the ordered nodal pairs of
the fields `offNN`, `offNC`, `offTT`, `offTC`, `offCC` of `P1G2TransIn`: near every point `x` of
`Ψ_i` isomorphic to no object of `Ψ_sm` and to an object of `Ψ_{i'}`, `P1Bt7Amb` for the
coordinate map `p1bt7M` along `τ = p1nstTau`. -/
structure P1Bt7Off : Prop where
  offNN : ∀ s j j', j < j' → ∀ x y, ZB (.N s j) x → MBRel (ΨB) (.N s j) x (.N s j') y →
    P1Bt7Amb ΦN ΦN (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')))
      (p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')))
      (p1bt7M Φ Φi T Ti (.N s j) (.N s j')) x
  offNC : ∀ s j s' j', ∀ x y, ZB (.N s j) x → MBRel (ΨB) (.N s j) x (.C s' j') y →
    P1Bt7Amb ΦN ΦC (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')))
      (p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')))
      (p1bt7M Φ Φi T Ti (.N s j) (.C s' j')) x
  offTT : ∀ j j', j < j' → ∀ x y, ZB (.T j) x → MBRel (ΨB) (.T j) x (.T j') y →
    P1Bt7Amb ΦT ΦT (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')))
      (p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j')))
      (p1bt7M Φ Φi T Ti (.T j) (.T j')) x
  offTC : ∀ j s j', ∀ x y, ZB (.T j) x → MBRel (ΨB) (.T j) x (.C s j') y →
    P1Bt7Amb ΦT ΦC (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')))
      (p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')))
      (p1bt7M Φ Φi T Ti (.T j) (.C s j')) x
  offCC : ∀ s j s' j', P1g2CLt s j s' j' → ∀ x y, ZB (.C s j) x →
    MBRel (ΨB) (.C s j) x (.C s' j') y →
    P1Bt7Amb ΦC ΦC (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')))
      (p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')))
      (p1bt7M Φ Φi T Ti (.C s j) (.C s' j')) x

/-- **`P1BtOffFib` for `p1bcNodal` from the ambient fibre maps off the overlap.** -/
theorem p1bt7_offFib (H : P1Bt7Off (NF := NF) (TF := TF) (CF := CF) (hzN := hzN) (hzT := hzT)
    (hzC := hzC) Φ Φi T Ti) : P1BtOffFib D In h322 BB Φ Φi T Ti where
  offNN s j j' h := p1bt7_offNN s j j' h (H.offNN s j j' h)
  offNC s j s' j' := p1bt7_offNC s j s' j' (H.offNC s j s' j')
  offTT j j' h := p1bt7_offTT j j' h (H.offTT j j' h)
  offTC j s j' := p1bt7_offTC j s j' (H.offTC j s j')
  offCC s j s' j' h := p1bt7_offCC s j s' j' h (H.offCC s j s' j' h)

/-- **The bundle transitions `P1GBTrans` for `p1bcNodal`** from the ambient fibre maps of the
nodal charts over their overlaps with `Ψ_sm` (`P1Bt5Data`), the coordinates at the nodal objects
(`P1BtZero`) and the ambient fibre maps of the coordinate maps off the overlap (`P1Bt7Off`). -/
theorem p1bt7_trans (H : P1Bt5Data NF In h322)
    {T : ∀ i (x : (p1gbΨ D In h322 i).O), (BB i).rep.L x →L[ℝ] X}
    {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (BB i).rep.L x}
    (HZ : P1BtZero D In h322 BB (p1gbAllG NB) T Ti)
    (HO : P1Bt7Off (p1bt3Φ (p1bt5Charts H)) (p1bt3Φi (p1bt5Charts H)) T Ti) :
    P1GBTrans D In h322 BB (p1gbAllG NB) :=
  p1bt5_trans H HZ (p1bt7_offFib HO)

end Pairs

/-! ## On the covering family of `p1bw13Nodal` -/

section W13

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option hygiene false in
local notation "NW" => p1bw13Nodal CF In h322 hrN hrT hrC
set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

/-- **`P1GBTrans` for the data `p1bw13Nodal` of the covering family** from `P1Bt5Data`,
`P1BtZero` and `P1Bt7Off`. -/
theorem p1bt7_trans_w13 (H : P1Bt5Data NF In h322)
    {T : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB NW i).rep.L x →L[ℝ] X}
    {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (p1gbAllB NW i).rep.L x}
    (HZ : P1BtZero D In h322 (p1gbAllB NW) (p1gbAllG NW) T Ti)
    (HO : P1Bt7Off (hzN := p1bz6_zeros In h322 hrN) (hzT := p1bwT_zeros In h322 hrT)
      (hzC := p1bw13_zeros CF In h322 hrC) (p1bt3Φ (CW)) (p1bt3Φi (CW)) T Ti) :
    P1GBTrans D In h322 (p1gbAllB NW) (p1gbAllG NW) :=
  p1bt7_trans H HZ HO

end W13

/-! ## Witnesses -/

section Witness

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (Φ : P1FibFam V)

/-- **`P1Bt7Amb` is satisfiable with all clauses at once**: for `τ = id`, `M = id` on any `S`,
with `G₀ = G₀' = univ` and `A = B = A₁ = B₁ = pr₂`. -/
theorem p1bt7Amb_id (S : Set (ULift.{1} O)) (x : ULift.{1} O) :
    P1Bt7Amb Φ Φ id S (id : P1bgY (O := O) Φ → P1bgY (O := O) Φ) x :=
  ⟨univ, univ, fun p => p.2, fun p => p.2, fun p => p.2, fun p => p.2, isOpen_univ, mem_univ _,
    isOpen_univ, mem_univ _, p1bt6_snd_smooth, p1bt6_snd_smooth, fun _ _ _ => rfl,
    p1bt6_snd_smooth, p1bt6_snd_smooth, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ hw => hw, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

variable (D : P1GData2 0 0 0) (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D)
  (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hzN : P1GBNZeros NF In h322) (hzT : P1GBTZeros TF In h322) (hzC : P1GBCZeros CF In h322)

/-- **The hypotheses of `p1bt7_trans` hold together** on the family with the smooth chart
alone (no nodal chart; `T = 0`, `T⁻¹ = 0`). -/
theorem p1bt7_trans_nil :
    P1GBTrans D In h322 (p1gbAllB (p1bcNodal TF CF In h322 NF hzN hzT hzC))
      (p1gbAllG (p1bcNodal TF CF In h322 NF hzN hzT hzC)) :=
  p1bt7_trans (X := p1gbFsm D) (T := 0) (Ti := 0) (p1bt5Data_nil D NF In h322)
    { inv := by
        rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x hx
        · exact absurd hx (p1btZ_sm x)
        all_goals exact j.elim0
      proj := by
        rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x k y - hx
        · exact absurd hx (p1btZ_sm x)
        all_goals exact j.elim0
      sec := by
        rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x k y - hx
        · exact absurd hx (p1btZ_sm x)
        all_goals exact j.elim0 }
    { offNN := fun _ j _ _ => j.elim0
      offNC := fun _ j _ _ => j.elim0
      offTT := fun j _ _ => j.elim0
      offTC := fun j _ _ => j.elim0
      offCC := fun _ j _ _ _ => j.elim0 }

end Witness

end GWMemoir
