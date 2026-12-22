import GWMemoir.P1BunZ7

/-!
# The fibre transitions off `Ψ_sm` and the coordinate maps off the overlap from local pull-backs
of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (Proposition 3.39,
p. 98, with Lemma 3.17 and Theorem 2.55 for the fibres) and Section 4 (Theorem 1.12, p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2` with the data `p1bcNodal`.

`GWMemoir.p1bu1_ordTrans_w13` asks for coordinates `T` at the points isomorphic to no object of
`Ψ_sm` (`P1BtZero`) and for ambient fibre maps of the coordinate maps between nodal charts near
these points (`P1Bt7Off`).  Both follow from one local statement on the pull-back of
`(0,1)`-forms: for a realisation `R` of the fibres by forms (`GWMemoir.P1Bz7Real`), near every such
point `x` of `Ψ_i` with a partner in `Ψ_{i'}`, the pull-back of forms along the isomorphisms
`Ψ_i(y) ≅ Ψ_{i'}(τ y)` and its inverse are given on the fibres by ambient maps `A(y, ζ)`,
`B(τ y, w)` which are sc-smooth in all variables, on `[0]` and `[1]` (`P1Bz8Amb`).

## Main results

* `P1Bz8Amb`; **`p1bz8_amb7`**: `P1Bt7Amb` for a bundle map which is the pull-back of forms;
* `P1Bz8Loc R`: `P1Bz8Amb` for the five kinds of ordered nodal pairs; **`p1bz8_pairs`**: a
  continuous geometric map between any two isomorphic points off `Ψ_sm`; `p1bz8Coc`: the fibre
  transitions with the cocycle identity;
* **`p1bz8_off`**: `P1Bt7Off` for the coordinates of `p1bz8Coc`, if the fibre charts are geometric;
* **`p1bz8_ordTrans_w13`**: `P1ordTrans` for an explicit cocycle from `P1Bt5Data`, a realisation,
  `P1Bz7ChGeo` and `P1Bz8Loc`; **`p1bz8_cxFor_w13`**: this cocycle is complex linear for the
  complex structures which represent `ξ ↦ ξ ∘ j`;
* `p1bz8Amb_id`: `P1Bz8Amb` with all clauses for the identity.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Ambient maps which are a given family of fibre maps -/

section Loc

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (Φ : P1FibFam V)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)} (Φ' : P1FibFam V')

/-- **Ambient fibre maps near `x` with prescribed classes**: opens `G₀ ∋ x`, `G₀' ∋ τ x` and maps
`A`, `B` sc-smooth on `G₀ × X`, `G₀' × X'` with sc-smooth restrictions to the `[1]`-parts, such
that at the points `y ∈ S` near `x` the map `A(y, ·)` is on the fibres a continuous linear map of
the class `Ga y`, and `B(τ y, ·)` one of the class `Gb y`. -/
def P1Bz8Amb (τ : ULift.{1} O → ULift.{1} O') (S : Set (ULift.{1} O))
    (Ga : ∀ y : ULift.{1} O, (p1fLU Φ y.down.1.1 → p1fLU Φ' (τ y).down.1.1) → Prop)
    (Gb : ∀ y : ULift.{1} O, (p1fLU Φ' (τ y).down.1.1 → p1fLU Φ y.down.1.1) → Prop)
    (x : ULift.{1} O) : Prop :=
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
    (∀ y ∈ S, y.down.1 ∈ G₀ → ∃ t : p1fLU Φ y.down.1.1 →L[ℝ] p1fLU Φ' (τ y).down.1.1,
      Ga y t ∧ ∀ v, (t v).1.down = A (y.down.1, v.1.down)) ∧
    (∀ y ∈ S, y.down.1 ∈ G₀ → (τ y).down.1 ∈ G₀' →
      ∃ s : p1fLU Φ' (τ y).down.1.1 →L[ℝ] p1fLU Φ y.down.1.1,
        Gb y s ∧ ∀ w, (s w).1.down = B ((τ y).down.1, w.1.down))

variable {Φ Φ'} {τ : ULift.{1} O → ULift.{1} O'} {S : Set (ULift.{1} O)}
  {Ga : ∀ y : ULift.{1} O, (p1fLU Φ y.down.1.1 → p1fLU Φ' (τ y).down.1.1) → Prop}
  {Gb : ∀ y : ULift.{1} O, (p1fLU Φ' (τ y).down.1.1 → p1fLU Φ y.down.1.1) → Prop}
  {x : ULift.{1} O}

/-- The vector of the fibre `L(p k)` of a point `k` of the bundle. -/
def p1bz8Vec (k : P1bgY (O := O) Φ) : p1fLU Φ (p1bgP Φ k).down.1.1 :=
  ⟨ULift.up k.down.1.2, (p1f_mem_LU Φ).2 k.down.2.2⟩

/-- **`P1Bt7Amb` for a bundle map `M` which is on the fibres of the class `Ga`**, when the classes
`Ga y`, `Gb y` are inverse to each other. -/
theorem p1bz8_amb7 {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, p1bgP Φ k ∈ S → ∀ t : p1fLU Φ (p1bgP Φ k).down.1.1 →L[ℝ]
      p1fLU Φ' (τ (p1bgP Φ k)).down.1.1, Ga (p1bgP Φ k) t →
      ((M k).down : (parDom V' W') 0 × Φ'.X 0) =
        ((τ (p1bgP Φ k)).down.1, (t (p1bz8Vec k)).1.down))
    (hts : ∀ y ∈ S, ∀ t s, Ga y t → Gb y s → ∀ w, t (s w) = w)
    (hst : ∀ y ∈ S, ∀ t s, Ga y t → Gb y s → ∀ v, s (t v) = v)
    (H : P1Bz8Amb Φ Φ' τ S Ga Gb x) : P1Bt7Amb Φ Φ' τ S M x := by
  obtain ⟨G₀, G₀', A, A₁, B, B₁, hG, hx, hG', hx', hA, hA₁, hAA, hB, hB₁, hBB, hGa, hGb⟩ := H
  refine ⟨G₀, G₀', A, A₁, B, B₁, hG, hx, hG', hx', hA, hA₁, hAA, hB, hB₁, hBB, ?_, ?_, ?_, ?_⟩
  · intro k hk hkG
    obtain ⟨t, ht, htA⟩ := hGa _ hk hkG
    rw [hM k hk t ht, htA]
    rfl
  · intro y hy hyG hyG' w hw
    obtain ⟨s, -, hsB⟩ := hGb y hy hyG hyG'
    have h := hsB ⟨ULift.up w, (p1f_mem_LU Φ').2 hw⟩
    rw [show B ((τ y).down.1, w) = _ from h.symm]
    exact (p1f_mem_LU Φ).1 (s _).2
  · intro y hy hyG hyG' ζ hζ
    obtain ⟨t, ht, htA⟩ := hGa y hy hyG
    obtain ⟨s, hs, hsB⟩ := hGb y hy hyG hyG'
    set v : p1fLU Φ y.down.1.1 := ⟨ULift.up ζ, (p1f_mem_LU Φ).2 hζ⟩
    have h := hsB (t v)
    rw [hst y hy t s ht hs v, htA] at h
    exact h.symm
  · intro y hy hyG hyG' w hw
    obtain ⟨t, ht, htA⟩ := hGa y hy hyG
    obtain ⟨s, hs, hsB⟩ := hGb y hy hyG hyG'
    set v : p1fLU Φ' (τ y).down.1.1 := ⟨ULift.up w, (p1f_mem_LU Φ').2 hw⟩
    have h := htA (s v)
    rw [hts y hy t s ht hs v, hsB] at h
    exact h.symm

/-- At the point `x` itself. -/
theorem P1Bz8Amb.at_pt (H : P1Bz8Amb Φ Φ' τ S Ga Gb x) (hx : x ∈ S) :
    (∃ t : p1fLU Φ x.down.1.1 →L[ℝ] p1fLU Φ' (τ x).down.1.1, Ga x t) ∧
      ∃ s : p1fLU Φ' (τ x).down.1.1 →L[ℝ] p1fLU Φ x.down.1.1, Gb x s := by
  obtain ⟨G₀, G₀', A, A₁, B, B₁, -, hxG, -, hxG', -, -, -, -, -, -, hGa, hGb⟩ := H
  obtain ⟨t, ht, -⟩ := hGa x hx hxG
  obtain ⟨s, hs, -⟩ := hGb x hx hxG hxG'
  exact ⟨⟨t, ht⟩, s, hs⟩

/-- **`P1Bz8Amb` is satisfiable with all clauses at once**: for `τ = id` and the classes
`{identity}`, with `G₀ = G₀' = univ`, `A = B = pr₂`. -/
theorem p1bz8Amb_id (S : Set (ULift.{1} O)) (x : ULift.{1} O) :
    P1Bz8Amb Φ Φ (id : ULift.{1} O → ULift.{1} O) S (fun _ t => ∀ v, t v = v)
      (fun _ s => ∀ v, s v = v) x :=
  ⟨univ, univ, fun p => p.2, fun p => p.2, fun p => p.2, fun p => p.2, isOpen_univ, mem_univ _,
    isOpen_univ, mem_univ _, p1bt6_snd_smooth, p1bt6_snd_smooth, fun _ _ _ => rfl,
    p1bt6_snd_smooth, p1bt6_snd_smooth, fun _ _ _ => rfl,
    fun y _ _ => ⟨ContinuousLinearMap.id ℝ _, fun _ => rfl, fun _ => rfl⟩,
    fun y _ _ _ => ⟨ContinuousLinearMap.id ℝ _, fun _ => rfl, fun _ => rfl⟩⟩

end Loc

/-! ## 2. The nodal pairs -/

section Pairs

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} {In : P1G2TransIn D} {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {hzN : P1GBNZeros NF In h322} {hzT : P1GBTZeros TF In h322} {hzC : P1GBCZeros CF In h322}

set_option hygiene false in
local notation "NB" => p1bcNodal TF CF In h322 NF hzN hzT hzC
set_option hygiene false in
local notation "BB" => p1gbAllB NB
set_option hygiene false in
local notation "GB" => p1gbAllG NB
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

/-- The chart map `τ` of the pair `(i, i')`. -/
abbrev p1bz8Tau (D : P1GData2 nN nT nC) (i i' : P1GIdx nN nT nC) :
    (p1g2Psi D i).O → (p1g2Psi D i').O := p1nstTau (p1g2Psi D i) (p1g2Psi D i')

/-- The overlap of the pair `(i, i')`. -/
abbrev p1bz8V (D : P1GData2 nN nT nC) (i i' : P1GIdx nN nT nC) : Set (p1g2Psi D i).O :=
  p1nstV (p1g2Psi D i) (p1g2Psi D i')

theorem p1bz8_rel {i i' : P1GIdx nN nT nC} {y : (ΨB i).O} (hy : y ∈ p1bz8V D i i') :
    MBRel (ΨB) i y i' (p1bz8Tau D i i' y) := (p1bt_rel_iff y _).2 (p1nstTau_iso hy)

theorem p1bz8_tau_eq {i i' : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB i').O}
    (h : MBRel (ΨB) i x i' y) : p1bz8Tau D i i' x = y :=
  mb_eq_of_rel (p1gb_hG D In h322 i')
    ((p1bz8_rel (In := In) (h322 := h322) ⟨y, (p1bt_rel_iff x y).1 h⟩).symm.trans h)

/-- **The local pull-backs of forms between nodal charts**: for the ordered nodal pairs `(i, i')`
of the fields `offNN`, `offNC`, `offTT`, `offTC`, `offCC` of `P1G2TransIn`, near every point `x` of
`Ψ_i` isomorphic to no object of `Ψ_sm` and to an object of `Ψ_{i'}`, ambient fibre maps which are
at every point `y` of the overlap near `x` the pull-back of forms along `Ψ_i(y) ≅ Ψ_{i'}(τ y)`. -/
structure P1Bz8Loc (R : P1Bz7Real D In h322 BB GB) : Prop where
  offNN : ∀ s j j', j < j' → ∀ x y, ZB (.N s j) x → MBRel (ΨB) (.N s j) x (.N s j') y →
    P1Bz8Amb ΦN ΦN (p1bz8Tau D (.N s j) (.N s j')) (p1bz8V D (.N s j) (.N s j'))
      (fun y t => R.Geo (i := .N s j) (j := .N s j') y (p1bz8Tau D (.N s j) (.N s j') y) t)
      (fun y t => R.Geo (i := .N s j') (j := .N s j) (p1bz8Tau D (.N s j) (.N s j') y) y t) x
  offNC : ∀ s j s' j', ∀ x y, ZB (.N s j) x → MBRel (ΨB) (.N s j) x (.C s' j') y →
    P1Bz8Amb ΦN ΦC (p1bz8Tau D (.N s j) (.C s' j')) (p1bz8V D (.N s j) (.C s' j'))
      (fun y t => R.Geo (i := .N s j) (j := .C s' j') y (p1bz8Tau D (.N s j) (.C s' j') y) t)
      (fun y t => R.Geo (i := .C s' j') (j := .N s j) (p1bz8Tau D (.N s j) (.C s' j') y) y t) x
  offTT : ∀ j j', j < j' → ∀ x y, ZB (.T j) x → MBRel (ΨB) (.T j) x (.T j') y →
    P1Bz8Amb ΦT ΦT (p1bz8Tau D (.T j) (.T j')) (p1bz8V D (.T j) (.T j'))
      (fun y t => R.Geo (i := .T j) (j := .T j') y (p1bz8Tau D (.T j) (.T j') y) t)
      (fun y t => R.Geo (i := .T j') (j := .T j) (p1bz8Tau D (.T j) (.T j') y) y t) x
  offTC : ∀ j s j', ∀ x y, ZB (.T j) x → MBRel (ΨB) (.T j) x (.C s j') y →
    P1Bz8Amb ΦT ΦC (p1bz8Tau D (.T j) (.C s j')) (p1bz8V D (.T j) (.C s j'))
      (fun y t => R.Geo (i := .T j) (j := .C s j') y (p1bz8Tau D (.T j) (.C s j') y) t)
      (fun y t => R.Geo (i := .C s j') (j := .T j) (p1bz8Tau D (.T j) (.C s j') y) y t) x
  offCC : ∀ s j s' j', P1g2CLt s j s' j' → ∀ x y, ZB (.C s j) x →
    MBRel (ΨB) (.C s j) x (.C s' j') y →
    P1Bz8Amb ΦC ΦC (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y t => R.Geo (i := .C s j) (j := .C s' j') y (p1bz8Tau D (.C s j) (.C s' j') y) t)
      (fun y t => R.Geo (i := .C s' j') (j := .C s j) (p1bz8Tau D (.C s j) (.C s' j') y) y t) x

variable {R : P1Bz7Real D In h322 BB GB}

/-- Both orders of a pair have continuous geometric maps at the points off `Ψ_sm`. -/
def P1Bz8PairGeo (R : P1Bz7Real D In h322 BB GB) (i i' : P1GIdx nN nT nC) : Prop :=
  ∀ x y, ZB i x → MBRel (ΨB) i x i' y →
    (∃ t : (BB i).rep.L x →L[ℝ] (BB i').rep.L y, R.Geo x y t) ∧
      ∃ t : (BB i').rep.L y →L[ℝ] (BB i).rep.L x, R.Geo y x t

theorem P1Bz8PairGeo.symm {i i' : P1GIdx nN nT nC} (H : P1Bz8PairGeo R i i') :
    P1Bz8PairGeo R i' i := fun y x hy h =>
  (H x y ((p1btZ_iff h).1 hy) h.symm).symm

/-- A pair with the ambient maps `P1Bz8Amb`. -/
theorem p1bz8_pairGeo_of {i i' : P1GIdx nN nT nC}
    (H : ∀ x y, ZB i x → MBRel (ΨB) i x i' y →
      (∃ t : (BB i).rep.L x →L[ℝ] (BB i').rep.L (p1bz8Tau D i i' x),
          R.Geo x (p1bz8Tau D i i' x) t) ∧
        ∃ t : (BB i').rep.L (p1bz8Tau D i i' x) →L[ℝ] (BB i).rep.L x,
          R.Geo (p1bz8Tau D i i' x) x t) : P1Bz8PairGeo R i i' := by
  intro x y hx h
  obtain rfl := p1bz8_tau_eq h
  exact H x _ hx h

/-- **Continuous geometric maps between all isomorphic points off `Ψ_sm`.** -/
theorem p1bz8_pairs (H : P1Bz8Loc R) : ∀ i j x y, ZB i x → MBRel (ΨB) i x j y →
    ∃ t : (BB i).rep.L x →L[ℝ] (BB j).rep.L y, R.Geo x y t := by
  have hV : ∀ {i i'} {x : (ΨB i).O} {y : (ΨB i').O}, MBRel (ΨB) i x i' y → x ∈ p1bz8V D i i' :=
    fun {i i' x y} h => ⟨y, (p1bt_rel_iff x y).1 h⟩
  have hNN : ∀ s j j', j < j' → P1Bz8PairGeo R (.N s j) (.N s j') := fun s j j' h =>
    p1bz8_pairGeo_of fun x y hx hxy => (H.offNN s j j' h x y hx hxy).at_pt (hV hxy)
  have hNC : ∀ s j s' j', P1Bz8PairGeo R (.N s j) (.C s' j') := fun s j s' j' =>
    p1bz8_pairGeo_of fun x y hx hxy => (H.offNC s j s' j' x y hx hxy).at_pt (hV hxy)
  have hTT : ∀ j j', j < j' → P1Bz8PairGeo R (.T j) (.T j') := fun j j' h =>
    p1bz8_pairGeo_of fun x y hx hxy => (H.offTT j j' h x y hx hxy).at_pt (hV hxy)
  have hTC : ∀ j s j', P1Bz8PairGeo R (.T j) (.C s j') := fun j s j' =>
    p1bz8_pairGeo_of fun x y hx hxy => (H.offTC j s j' x y hx hxy).at_pt (hV hxy)
  have hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1Bz8PairGeo R (.C s j) (.C s' j') :=
    fun s j s' j' h =>
      p1bz8_pairGeo_of fun x y hx hxy => (H.offCC s j s' j' h x y hx hxy).at_pt (hV hxy)
  intro i j x y hx h
  by_cases hij : i = j
  · subst hij
    obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 i) h
    exact ⟨ContinuousLinearMap.id ℝ _, P1Bz7Real.geo_refl i x⟩
  have hi : i ≠ .sm := by rintro rfl; exact p1btZ_sm x hx
  have hj : j ≠ .sm := by rintro rfl; exact p1btZ_sm y ((p1btZ_iff h).1 hx)
  have hm := p1bt_meet_of_rel hij hi hj h
  suffices hp : P1Bz8PairGeo R i j from (hp x y hx h).1
  cases i with
  | sm => exact absurd rfl hi
  | N s k =>
    cases j with
    | sm => exact absurd rfl hj
    | N s' k' =>
      obtain ⟨rfl, hkk⟩ := hm
      rcases lt_or_gt_of_ne hkk with h' | h'
      · exact hNN s k k' h'
      · exact (hNN s k' k h').symm
    | T _ => exact hm.elim
    | C s' k' => exact hNC s k s' k'
  | T k =>
    cases j with
    | sm => exact absurd rfl hj
    | N _ _ => exact hm.elim
    | T k' =>
      rcases lt_or_gt_of_ne (hm : k ≠ k') with h' | h'
      · exact hTT k k' h'
      · exact (hTT k' k h').symm
    | C s' k' => exact hTC k s' k'
  | C s k =>
    cases j with
    | sm => exact absurd rfl hj
    | N s' k' => exact (hNC s' k' s k).symm
    | T k' => exact (hTC k' s k).symm
    | C s' k' =>
      rcases p1g2CLt_or hm with h' | h'
      · exact hCC s k s' k' h'
      · exact (hCC s' k' s k h').symm

/-- **The fibre transitions at the points off `Ψ_sm`**: the pull-back of forms, with the cocycle
identity and `t g_i = g_j`. -/
def p1bz8Coc (H : P1Bz8Loc R) : P1Bz7Coc D In h322 BB GB :=
  p1bz7_coc_of_geo R (p1bz8_pairs H)

variable {Y : Type 1} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Φ : ∀ i (x : (p1gbΨ D In h322 i).O), (BB i).rep.L x →L[ℝ] Y}
  {Φi : ∀ i (x : (p1gbΨ D In h322 i).O), Y →L[ℝ] (BB i).rep.L x}

/-- `T⁻¹_j(y) T_i(x)` is geometric. -/
theorem p1bz8_T_geo (H : P1Bz8Loc R) : ∀ i j x y, ZB i x → MBRel (ΨB) i x j y →
    R.Geo x y fun v => p1bz7Ti (p1bz8Coc H) j y (p1bz7T (p1bz8Coc H) i x v) := by
  intro i j x y hx h
  have e : (fun v => p1bz7Ti (p1bz8Coc H) j y (p1bz7T (p1bz8Coc H) i x v)) =
      (p1bz8Coc H).t i j x y := funext fun v => p1bz7_Ti_T _ hx h v
  rw [e]
  exact p1bz7_coc_geo R (p1bz8_pairs H) hx h

/-- The coordinate map `r_j(y) e_i(x)` is geometric at every pair of isomorphic points. -/
theorem p1bz8_coord_geo (HF : P1BtFib D In h322 BB GB Φ Φi) (HG : P1Bz7ChGeo R Φ Φi)
    (H : P1Bz8Loc R) {i j : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O}
    (h : MBRel (ΨB) i x j y) : R.Geo x y fun v =>
      p1btRc Φi (p1bz7Ti (p1bz8Coc H)) j y (p1btEc Φ (p1bz7T (p1bz8Coc H)) i x v) :=
  p1bz7_T_geo HF (p1bz7_zero (p1bz8Coc H)) HG (p1bz8_T_geo H) h

set_option maxHeartbeats 1600000 in
/-- **`P1Bt7Off` from the local pull-backs of forms**, for the coordinates `T` of `p1bz8Coc` and
geometric fibre charts. -/
theorem p1bz8_off (HF : P1BtFib D In h322 BB GB Φ Φi) (HG : P1Bz7ChGeo R Φ Φi)
    (H : P1Bz8Loc R) : P1Bt7Off (NF := NF) (TF := TF) (CF := CF) (hzN := hzN) (hzT := hzT)
      (hzC := hzC) Φ Φi (p1bz7T (p1bz8Coc H)) (p1bz7Ti (p1bz8Coc H)) := by
  have hts : ∀ {i i' : P1GIdx nN nT nC} (y : (ΨB i).O), y ∈ p1bz8V D i i' →
      ∀ (t : (BB i).rep.L y → (BB i').rep.L (p1bz8Tau D i i' y))
        (s : (BB i').rep.L (p1bz8Tau D i i' y) → (BB i).rep.L y),
        R.Geo y (p1bz8Tau D i i' y) t → R.Geo (p1bz8Tau D i i' y) y s →
          (∀ w, t (s w) = w) ∧ ∀ v, s (t v) = v := by
    intro i i' y hy t s ht hs
    have hr := p1bz8_rel (In := In) (h322 := h322) hy
    exact ⟨fun w => P1Bz7Real.geo_unique (i := i') (j := i') rfl
        (P1Bz7Real.geo_comp hr.symm hs ht) (P1Bz7Real.geo_refl i' _) w,
      fun v => P1Bz7Real.geo_unique (i := i) (j := i) rfl
        (P1Bz7Real.geo_comp hr ht hs) (P1Bz7Real.geo_refl i _) v⟩
  have hc : ∀ {i i' : P1GIdx nN nT nC} (y : (ΨB i).O), y ∈ p1bz8V D i i' →
      ∀ (t : (BB i).rep.L y → (BB i').rep.L (p1bz8Tau D i i' y)),
        R.Geo y (p1bz8Tau D i i' y) t → ∀ v,
          p1btRc Φi (p1bz7Ti (p1bz8Coc H)) i' (p1bz8Tau D i i' y)
            (p1btEc Φ (p1bz7T (p1bz8Coc H)) i y v) = t v := fun {i i'} y hy t ht v =>
    P1Bz7Real.geo_unique (p1bz8_rel (In := In) (h322 := h322) hy)
      (p1bz8_coord_geo HF HG H (p1bz8_rel hy)) ht v
  have hl : ∀ {i' : P1GIdx nN nT nC} (y : (ΨB i').O) (v : (BB i').rep.L y),
      (BB i').p ((BB i').lift y v) = y ∧ (BB i').ι ((BB i').lift y v) = v :=
    fun {i'} y v => ⟨(BB i').p_lift y v, (BB i').ι_lift y v⟩
  constructor
  · intro s j j' hjj x y hx hxy
    refine p1bz8_amb7 (fun k hk t ht => ?_)
      (fun y hy t r ht hr => (hts (i := .N s j) (i' := .N s j') y hy t r ht hr).1)
      (fun y hy t r ht hr => (hts (i := .N s j) (i' := .N s j') y hy t r ht hr).2)
      (H.offNN s j j' hjj x y hx hxy)
    have h1 := hl (i' := .N s j') (p1bz8Tau D (.N s j) (.N s j') (p1bgP ΦN k))
      (p1btRc Φi (p1bz7Ti (p1bz8Coc H)) (.N s j') _
        (p1btEc Φ (p1bz7T (p1bz8Coc H)) (.N s j) (p1bgP ΦN k) (p1bz8Vec k)))
    rw [hc (i := .N s j) (i' := .N s j') (p1bgP ΦN k) hk t ht (p1bz8Vec k)] at h1
    exact Prod.ext (congrArg (fun q => q.down.1) h1.1) 
      (congrArg (fun w => w.1.down)
        (hc (i := .N s j) (i' := .N s j') (p1bgP ΦN k) hk t ht (p1bz8Vec k)))
  · intro s j s' j' x y hx hxy
    refine p1bz8_amb7 (fun k hk t ht => ?_)
      (fun y hy t r ht hr => (hts (i := .N s j) (i' := .C s' j') y hy t r ht hr).1)
      (fun y hy t r ht hr => (hts (i := .N s j) (i' := .C s' j') y hy t r ht hr).2)
      (H.offNC s j s' j' x y hx hxy)
    have h1 := hl (i' := .C s' j') (p1bz8Tau D (.N s j) (.C s' j') (p1bgP ΦN k))
      (p1btRc Φi (p1bz7Ti (p1bz8Coc H)) (.C s' j') _
        (p1btEc Φ (p1bz7T (p1bz8Coc H)) (.N s j) (p1bgP ΦN k) (p1bz8Vec k)))
    rw [hc (i := .N s j) (i' := .C s' j') (p1bgP ΦN k) hk t ht (p1bz8Vec k)] at h1
    exact Prod.ext (congrArg (fun q => q.down.1) h1.1) 
      (congrArg (fun w => w.1.down)
        (hc (i := .N s j) (i' := .C s' j') (p1bgP ΦN k) hk t ht (p1bz8Vec k)))
  · intro j j' hjj x y hx hxy
    refine p1bz8_amb7 (fun k hk t ht => ?_)
      (fun y hy t r ht hr => (hts (i := .T j) (i' := .T j') y hy t r ht hr).1)
      (fun y hy t r ht hr => (hts (i := .T j) (i' := .T j') y hy t r ht hr).2)
      (H.offTT j j' hjj x y hx hxy)
    have h1 := hl (i' := .T j') (p1bz8Tau D (.T j) (.T j') (p1bgP ΦT k))
      (p1btRc Φi (p1bz7Ti (p1bz8Coc H)) (.T j') _
        (p1btEc Φ (p1bz7T (p1bz8Coc H)) (.T j) (p1bgP ΦT k) (p1bz8Vec k)))
    rw [hc (i := .T j) (i' := .T j') (p1bgP ΦT k) hk t ht (p1bz8Vec k)] at h1
    exact Prod.ext (congrArg (fun q => q.down.1) h1.1) 
      (congrArg (fun w => w.1.down)
        (hc (i := .T j) (i' := .T j') (p1bgP ΦT k) hk t ht (p1bz8Vec k)))
  · intro j s j' x y hx hxy
    refine p1bz8_amb7 (fun k hk t ht => ?_)
      (fun y hy t r ht hr => (hts (i := .T j) (i' := .C s j') y hy t r ht hr).1)
      (fun y hy t r ht hr => (hts (i := .T j) (i' := .C s j') y hy t r ht hr).2)
      (H.offTC j s j' x y hx hxy)
    have h1 := hl (i' := .C s j') (p1bz8Tau D (.T j) (.C s j') (p1bgP ΦT k))
      (p1btRc Φi (p1bz7Ti (p1bz8Coc H)) (.C s j') _
        (p1btEc Φ (p1bz7T (p1bz8Coc H)) (.T j) (p1bgP ΦT k) (p1bz8Vec k)))
    rw [hc (i := .T j) (i' := .C s j') (p1bgP ΦT k) hk t ht (p1bz8Vec k)] at h1
    exact Prod.ext (congrArg (fun q => q.down.1) h1.1) 
      (congrArg (fun w => w.1.down)
        (hc (i := .T j) (i' := .C s j') (p1bgP ΦT k) hk t ht (p1bz8Vec k)))
  · intro s j s' j' hlt x y hx hxy
    refine p1bz8_amb7 (fun k hk t ht => ?_)
      (fun y hy t r ht hr => (hts (i := .C s j) (i' := .C s' j') y hy t r ht hr).1)
      (fun y hy t r ht hr => (hts (i := .C s j) (i' := .C s' j') y hy t r ht hr).2)
      (H.offCC s j s' j' hlt x y hx hxy)
    have h1 := hl (i' := .C s' j') (p1bz8Tau D (.C s j) (.C s' j') (p1bgP ΦC k))
      (p1btRc Φi (p1bz7Ti (p1bz8Coc H)) (.C s' j') _
        (p1btEc Φ (p1bz7T (p1bz8Coc H)) (.C s j) (p1bgP ΦC k) (p1bz8Vec k)))
    rw [hc (i := .C s j) (i' := .C s' j') (p1bgP ΦC k) hk t ht (p1bz8Vec k)] at h1
    exact Prod.ext (congrArg (fun q => q.down.1) h1.1) 
      (congrArg (fun w => w.1.down)
        (hc (i := .C s j) (i' := .C s' j') (p1bgP ΦC k) hk t ht (p1bz8Vec k)))

end Pairs

/-! ## 3. On the covering family of `p1bw13Nodal` -/

section W13

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

set_option hygiene false in
local notation "NW" => p1bw13Nodal CF In h322 hrN hrT hrC
set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

/-- A realisation of the fibres of the data `p1bw13Nodal` by forms. -/
abbrev P1Bz8Real : Type 1 := P1Bz7Real D In h322 (p1gbAllB NW) (p1gbAllG NW)

variable {R : P1Bz8Real CF In h322 hrN hrT hrC}

/-- **The local pull-backs of forms** on the covering family. -/
abbrev P1Bz8LocW (R : P1Bz8Real CF In h322 hrN hrT hrC) : Prop :=
  P1Bz8Loc (hzN := p1bz6_zeros In h322 hrN) (hzT := p1bwT_zeros In h322 hrT)
    (hzC := p1bw13_zeros CF In h322 hrC) R

variable (H : P1Bt5Data NF In h322) (HG : P1Bz7ChGeo R (p1bt3Φ (CW)) (p1bt3Φi (CW)))
  (HL : P1Bz8LocW CF In h322 hrN hrT hrC R)

/-- **The cocycle of the bundle transitions** from the fibre charts over the overlaps with `Ψ_sm`
and the pull-back of forms at the other points. -/
def p1bz8Cocycle : MBCocycle (p1gbΨ D In h322) (p1gbAllB NW) :=
  p1bu1T_w13 CF In h322 hrN hrT hrC H (p1bz7_zero (p1bz8Coc HL))

include HG in
/-- **`P1ordTrans` for the explicit cocycle `p1bz8Cocycle`**, from the fibre charts over the
overlaps with `Ψ_sm` and the local pull-backs of forms between nodal charts. -/
theorem p1bz8_ordTrans_w13 : P1ordTrans D In h322 (p1gbAllB NW) (p1gbAllG NW)
    (p1bz8Cocycle CF In h322 hrN hrT hrC H HL) :=
  p1bu1_ordTrans_w13 CF In h322 hrN hrT hrC H (p1bz7_zero (p1bz8Coc HL))
    (p1bz8_off (p1bt3_fib (CW)) HG HL)

include HG in
/-- **The cocycle is complex linear** for complex structures `J_i(x)` of the fibres which represent
`ξ ↦ ξ ∘ j`. -/
theorem p1bz8_cxFor_w13
    {J : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB NW i).rep.L x →L[ℝ] (p1gbAllB NW i).rep.L x}
    (hJ2 : ∀ i x v, J i x (J i x v) = -v)
    (hJ : ∀ i x v ξ, R.Rep i x v ξ →
      R.Rep i x (J i x v) fun p => (ξ p).comp ((p1bz7Ob D i x).dom.j.J p)) :
    P1Bu1CxFor J (p1bz8Cocycle CF In h322 hrN hrT hrC H HL) :=
  p1bz7_cxFor (p1bt3_fib (CW)) (p1bz7_zero (p1bz8Coc HL)) HG (p1bz8_T_geo HL) hJ2 hJ

end W13

end GWMemoir
