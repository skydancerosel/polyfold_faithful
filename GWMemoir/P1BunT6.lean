import GWMemoir.P1BunT5

/-!
# Fibre parts between two nodal bundles `p1bgBundle` from ambient fibre maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39, with Lemma 3.17 and Theorem 2.55 for the fibres) and Section 4 (Theorem 1.12,
p. 9), read through the 2021 book, Definitions 2.6.4–2.6.8 (strong bundle charts).

Off the overlap with `Ψ_sm`, the bundle transitions of `P1GData2` (`P1BtOffFib`) go between two
nodal charts, both with bundles of the form `p1bgBundle hO o₀ DB`: `K = {(u, ζ) | u ∈ O,
P_{u₁} ζ = ζ}` over a retract `O ⊂ V ⊕ W`, with one chart (the inclusion).  Over a base map
`τ : O → O'`, a map `M : K → K'` which over `U` reads `k ↦ (τ(p k), A(k))` is read in the
inclusion charts as `(u, ζ) ↦ (τ̂(u), A(u, ζ))`, `τ̂` the reading of `τ` in the retract charts.

## Main results

* **`p1bt6_map0`**: `M` is sc-smooth on `P⁻¹(U)` when `τ` is sc-smooth on `U` and `A` is
  sc-smooth on `G₀ × X` (`G₀ ⊃ U` open), `M` being arbitrary off `P⁻¹(U)`;
* `p1bt6Map1`: the map of the `[1]`-parts (`M` where it lands in `Y_{0,1}`);
  **`p1bt6_map1`**: it is sc-smooth when `A` restricts to an sc-smooth `A₁ : (V ⊕ W) ⊕ X¹ → X'¹`
  over `G₀`;
* **`p1bt6_fibPart`**: over an sc-diffeomorphism `τ : U → U'` with inverse `σ`, maps `M`, `N`
  reading `(τ(p k), A(k))`, `(σ(p k), B(k))` over `U`, `U'`, with `A`, `B` sc-smooth on
  `G₀ × X`, `G₀' × X'`, restricting to sc-smooth `A₁`, `B₁`, and inverse to each other on the
  fibres, the fibre part `P1BtFibPart (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') M U U'`;
* `p1bt6_fibPart_nil`: a witness for its hypotheses (the zero maps over `U = U' = ∅`), and
  `p1bt6_fibPart_id`: the identity of `p1bgBundle` over any open `U` (all hypotheses at once,
  `A = B = pr₂`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

section Two

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)}
  (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀' : O') {Φ' : P1FibFam V'}
  (DB' : P1BgBase O' Φ')

/-- **A map of nodal bundles is sc-smooth on `[0]`** over `U` when it reads `(τ(p k), A(k))` there,
`τ` sc-smooth on `U` and `A` sc-smooth on `G₀ × X`. -/
theorem p1bt6_map0 {τ : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)}
    (hτ : (saUPolyR hO o₀).IsScSmoothOn (saUPolyR hO' o₀') τ U) {G₀ : Set ((parDom V W) 0)}
    (hG₀ : IsOpen G₀) (hUG : ∀ x ∈ U, x.down.1 ∈ G₀) {A : (parDom V W) 0 × Φ.X 0 → Φ'.X 0}
    (hA : IsScSmooth (E := (parDom V W).prod Φ.X) (F := Φ'.X) (G₀ ×ˢ univ) A)
    {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, p1bgP Φ k ∈ U →
      ((M k).down : (parDom V' W') 0 × Φ'.X 0) = ((τ (p1bgP Φ k)).down.1, A k.down.1)) :
    (p1bgBundle hO o₀ DB).toMPolyfold0.IsScSmoothOn (p1bgBundle hO' o₀' DB').toMPolyfold0 M
      (p1bgP Φ ⁻¹' U) := by
  have hU := hτ.isOpen
  have hPc := continuous_p1bgP (O := O) Φ
  have hVo : IsOpen (p1bgP Φ ⁻¹' U) := hU.preimage hPc
  refine p1bt4_ofCharts hVo fun k hk => ?_
  refine ⟨(p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous,
    (p1bgChart hO' o₀' DB').toMChart (p1bgBundle hO' o₀' DB').continuous, p1bgP Φ ⁻¹' U,
    (p1bgBundle hO o₀ DB).isChart_toMChart (mem_singleton _),
    (p1bgBundle hO' o₀' DB').isChart_toMChart (mem_singleton _), hVo, hk,
    fun k' hk' => ⟨hk', mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have hbase := hτ.smooth (saURetractChart hO o₀) (saURetractChart hO' o₀')
    ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _))
    ((saUPolyR hO' o₀').isChart_of_mem (mem_singleton _)) U hU
    (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => mem_univ _
  have hretV := ((p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous).isScRetract_image
    (fun _ _ => mem_univ _) hVo
  have hretB := (saURetractChart hO o₀).isScRetract_image (fun _ _ => mem_univ _) hU
  have hfst := (ScBanach.prodFstOp (parDom V W) Φ.X).isScSmoothRetractMap hretV
    (C₁ := univ ×ˢ univ) (O₁ := saURetractChart hO o₀ '' U) (by
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨p1bgP Φ k', hk', rfl⟩)
  have h1 := hbase.comp hfst hretB
  have h2 : IsScSmoothRetractMap ((parDom V W).prod Φ.X) ((univ ×ˢ univ) ×ˢ univ)
      ((p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous '' (p1bgP Φ ⁻¹' U))
      Φ'.X univ univ A :=
    hA.isScSmoothRetractMap_of_subset (p1bt4_relOpen hG₀) (by
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨hUG _ hk', mem_univ _⟩) (mapsTo_univ _ _)
  have heq : ∀ k' ∈ p1bgP Φ ⁻¹' U,
      scPair ((saURetractChart hO' o₀' ∘ τ ∘ (saURetractChart hO o₀).symm) ∘
        (ScBanach.prodFstOp (parDom V W) Φ.X 0)) A k'.down.1 =
        ((p1bgChart hO' o₀' DB').toMChart (p1bgBundle hO' o₀' DB').continuous) (M k') := by
    intro k' hk'
    change ((τ ((saURetractChart hO o₀).symm k'.down.1.1)).down.1, A k'.down.1) = (M k').down.1
    rw [p1bt4_chartO_symm, hM k' hk']
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨k', hk', rfl⟩
    exact (congrArg (· ∈ _) (heq k' hk')).mpr
      (((p1bgChart hO' o₀' DB').toMChart (p1bgBundle hO' o₀' DB').continuous).mapsTo_model _
        (mem_univ _))
  · rintro _ ⟨k', hk', rfl⟩
    refine (heq k' hk').trans ?_
    change _ = ((p1bgChart hO' o₀' DB').toMChart (p1bgBundle hO' o₀' DB').continuous)
      (M (((p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous).symm k'.down.1))
    rw [p1bt4_chartN_symm]

open scoped Classical in
/-- **The map of the `[1]`-parts**: `M` where it lands in `Y_{0,1}`. -/
def p1bt6Map1 (M : P1bgY (O := O) Φ → P1bgY (O := O') Φ') (y : (p1bgBundle hO o₀ DB).One) :
    (p1bgBundle hO' o₀' DB').One :=
  if h : M ((p1bgBundle hO o₀ DB).oneVal y) ∈ (p1bgBundle hO' o₀' DB').oneSet then
    (p1bgBundle hO' o₀' DB').oneMk _ h else p1bt4N1 hO' o₀' DB'

lemma p1bt6_mem {τ : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)}
    {G₀ : Set ((parDom V W) 0)} {A : (parDom V W) 0 × Φ.X 0 → Φ'.X 0}
    {A₁ : (parDom V W) 0 × Φ.X 1 → Φ'.X 1}
    (hAA : ∀ u ∈ G₀, ∀ ζ, Φ'.X.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ))
    {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, p1bgP Φ k ∈ U →
      ((M k).down : (parDom V' W') 0 × Φ'.X 0) = ((τ (p1bgP Φ k)).down.1, A k.down.1))
    {k : P1bgY (O := O) Φ} (hkU : p1bgP Φ k ∈ U) (hk : k.down.1.1 ∈ G₀)
    (hk1 : k ∈ (p1bgBundle hO o₀ DB).oneSet) :
    M k ∈ (p1bgBundle hO' o₀' DB').oneSet ∧
      (M k).down.1.2 = Φ'.X.toBase 1 (A₁ (k.down.1.1, invFun (Φ.X.toBase 1) k.down.1.2)) := by
  have h1 := (p1bt4_memN hO o₀ DB).1 hk1
  have e : (M k).down.1.2 =
      Φ'.X.toBase 1 (A₁ (k.down.1.1, invFun (Φ.X.toBase 1) k.down.1.2)) := by
    rw [hAA _ hk, invFun_eq h1, hM k hkU]
  exact ⟨(p1bt4_memN hO' o₀' DB').2 ⟨_, e.symm⟩, e⟩

lemma p1bt6_oneVal_map1 {τ : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)}
    {G₀ : Set ((parDom V W) 0)} {A : (parDom V W) 0 × Φ.X 0 → Φ'.X 0}
    {A₁ : (parDom V W) 0 × Φ.X 1 → Φ'.X 1}
    (hAA : ∀ u ∈ G₀, ∀ ζ, Φ'.X.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ))
    {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, p1bgP Φ k ∈ U →
      ((M k).down : (parDom V' W') 0 × Φ'.X 0) = ((τ (p1bgP Φ k)).down.1, A k.down.1))
    {y : (p1bgBundle hO o₀ DB).One} (hyU : p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal y) ∈ U)
    (hy : ((p1bgBundle hO o₀ DB).oneVal y).down.1.1 ∈ G₀) :
    (p1bgBundle hO' o₀' DB').oneVal (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y) =
      M ((p1bgBundle hO o₀ DB).oneVal y) := by
  unfold p1bt6Map1
  rw [dif_pos (p1bt6_mem hO o₀ DB hO' o₀' DB' hAA hM hyU hy
    ((p1bgBundle hO o₀ DB).oneVal_mem y)).1]
  rfl

/-- **A map of nodal bundles is sc-smooth on `[1]`** over `U`, when its fibre part `A` restricts
to an sc-smooth `A₁ : (V ⊕ W) ⊕ X¹ → X'¹` over `G₀`. -/
theorem p1bt6_map1 {τ : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)}
    (hτ : (saUPolyR hO o₀).IsScSmoothOn (saUPolyR hO' o₀') τ U) {G₀ : Set ((parDom V W) 0)}
    (hG₀ : IsOpen G₀) (hUG : ∀ x ∈ U, x.down.1 ∈ G₀) {A : (parDom V W) 0 × Φ.X 0 → Φ'.X 0}
    {A₁ : (parDom V W) 0 × Φ.X 1 → Φ'.X 1}
    (hA₁ : IsScSmooth (E := (parDom V W).prod Φ.X.shift) (F := Φ'.X.shift) (G₀ ×ˢ univ) A₁)
    (hAA : ∀ u ∈ G₀, ∀ ζ, Φ'.X.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ))
    {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, p1bgP Φ k ∈ U →
      ((M k).down : (parDom V' W') 0 × Φ'.X 0) = ((τ (p1bgP Φ k)).down.1, A k.down.1)) :
    (p1bgBundle hO o₀ DB).toMPolyfold1.IsScSmoothOn (p1bgBundle hO' o₀' DB').toMPolyfold1
      (p1bt6Map1 hO o₀ DB hO' o₀' DB' M) ((p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' U) := by
  have hU := hτ.isOpen
  have hPc : Continuous (p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) :=
    (continuous_p1bgP Φ).comp (p1bgBundle hO o₀ DB).continuous_oneVal
  have hVo : IsOpen ((p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' U) := hU.preimage hPc
  have hval : ∀ y' ∈ (p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' U,
      (p1bgBundle hO' o₀' DB').oneVal (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y') =
        M ((p1bgBundle hO o₀ DB).oneVal y') := fun y' hy' =>
    p1bt6_oneVal_map1 hO o₀ DB hO' o₀' DB' hAA hM hy' (hUG _ hy')
  refine p1bt4_ofCharts hVo fun y hy => ?_
  have hVs : (p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' U ⊆
      (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _)
        y).source := fun _ _ => mem_univ _
  refine ⟨oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _) y,
    oneChart (B := p1bgBundle hO' o₀' DB') (c := p1bgChart hO' o₀' DB') (mem_singleton _)
      (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y), _,
    (p1bgBundle hO o₀ DB).isChart_oneChart (mem_singleton _) y,
    (p1bgBundle hO' o₀' DB').isChart_oneChart (mem_singleton _) _, hVo, hy,
    fun y' hy' => ⟨hy', hVs hy'⟩, fun _ _ => mem_univ _, ?_⟩
  have hbase := hτ.smooth (saURetractChart hO o₀) (saURetractChart hO' o₀')
    ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _))
    ((saUPolyR hO' o₀').isChart_of_mem (mem_singleton _)) U hU
    (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => mem_univ _
  have hretV := (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB)
    (mem_singleton _) y).isScRetract_image hVs hVo
  have hretB := (saURetractChart hO o₀).isScRetract_image (fun _ _ => mem_univ _) hU
  have hfst := (ScBanach.prodFstOp (parDom V W) Φ.X.shift).isScSmoothRetractMap hretV
    (C₁ := univ ×ˢ univ) (O₁ := saURetractChart hO o₀ '' U) (by
      rintro _ ⟨y', hy', rfl⟩
      exact ⟨p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal y'), hy', rfl⟩)
  have h1 := hbase.comp hfst hretB
  have h2 : IsScSmoothRetractMap ((parDom V W).prod Φ.X.shift) ((univ ×ˢ univ) ×ˢ univ)
      (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _) y ''
        ((p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' U)) Φ'.X.shift univ univ A₁ :=
    hA₁.isScSmoothRetractMap_of_subset (p1bt4_relOpen (X := Φ.X.shift) hG₀) (by
      rintro _ ⟨y', hy', rfl⟩
      exact ⟨hUG _ hy', mem_univ _⟩) (mapsTo_univ _ _)
  have heq : ∀ y' ∈ (p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' U,
      scPair ((saURetractChart hO' o₀' ∘ τ ∘ (saURetractChart hO o₀).symm) ∘
        (ScBanach.prodFstOp (parDom V W) Φ.X.shift 0)) A₁
        (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _) y y') =
      oneChart (B := p1bgBundle hO' o₀' DB') (c := p1bgChart hO' o₀' DB') (mem_singleton _)
        (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y) (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y') := by
    intro y' hy'
    have e := hval y' hy'
    have hm := p1bt6_mem hO o₀ DB hO' o₀' DB' hAA hM hy' (hUG _ hy')
      ((p1bgBundle hO o₀ DB).oneVal_mem y')
    refine Prod.ext ?_ ?_
    · change (τ ((saURetractChart hO o₀).symm
          ((p1bgBundle hO o₀ DB).oneVal y').down.1.1)).down.1 =
        ((p1bgBundle hO' o₀' DB').oneVal (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y')).down.1.1
      rw [e, p1bt4_chartO_symm, hM _ hy']
    · change A₁ (((p1bgBundle hO o₀ DB).oneVal y').down.1.1,
          invFun (Φ.X.toBase 1) ((p1bgBundle hO o₀ DB).oneVal y').down.1.2) =
        invFun (Φ'.X.toBase 1)
          ((p1bgBundle hO' o₀' DB').oneVal (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y')).down.1.2
      rw [e, hm.2, leftInverse_invFun (Φ'.X.toBase_injective 1)]
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨y', hy', rfl⟩
    exact (congrArg (· ∈ _) (heq y' hy')).mpr
      ((oneChart (B := p1bgBundle hO' o₀' DB') (c := p1bgChart hO' o₀' DB') (mem_singleton _)
        (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y)).mapsTo_model _ (mem_univ _))
  · rintro _ ⟨y', hy', rfl⟩
    refine (heq y' hy').trans ?_
    change _ = oneChart (B := p1bgBundle hO' o₀' DB') (c := p1bgChart hO' o₀' DB')
      (mem_singleton _) (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y)
      (p1bt6Map1 hO o₀ DB hO' o₀' DB' M ((oneChart (B := p1bgBundle hO o₀ DB)
        (c := p1bgChart hO o₀ DB) (mem_singleton _) y).symm
        (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _) y y')))
    rw [MChart.symm_apply_apply _ (hVs hy')]

lemma p1bt6_P_map {τ : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)}
    {A : (parDom V W) 0 × Φ.X 0 → Φ'.X 0} {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, p1bgP Φ k ∈ U →
      ((M k).down : (parDom V' W') 0 × Φ'.X 0) = ((τ (p1bgP Φ k)).down.1, A k.down.1))
    {k : P1bgY (O := O) Φ} (hk : p1bgP Φ k ∈ U) : p1bgP Φ' (M k) = τ (p1bgP Φ k) := by
  apply ULift.ext
  apply Subtype.ext
  change (M k).down.1.1 = (τ (p1bgP Φ k)).down.1
  rw [hM k hk]

/-- **The fibre part between two nodal bundles** (`P1BtFibPart`) over an sc-diffeomorphism
`τ : U → U'` of the bases, from ambient fibre maps `A`, `B` sc-smooth on `G₀ × X`, `G₀' × X'`,
restricting to sc-smooth maps of the `[1]`-parts and inverse to each other on the fibres. -/
theorem p1bt6_fibPart {τ : ULift.{1} O → ULift.{1} O'} {σ : ULift.{1} O' → ULift.{1} O}
    {U : Set (ULift.{1} O)} {U' : Set (ULift.{1} O')}
    (hτ : (saUPolyR hO o₀).IsScDiffeoOn (saUPolyR hO' o₀') τ σ U U')
    {G₀ : Set ((parDom V W) 0)} (hG₀ : IsOpen G₀) (hUG : ∀ x ∈ U, x.down.1 ∈ G₀)
    {G₀' : Set ((parDom V' W') 0)} (hG₀' : IsOpen G₀') (hUG' : ∀ x ∈ U', x.down.1 ∈ G₀')
    {A : (parDom V W) 0 × Φ.X 0 → Φ'.X 0}
    (hA : IsScSmooth (E := (parDom V W).prod Φ.X) (F := Φ'.X) (G₀ ×ˢ univ) A)
    {A₁ : (parDom V W) 0 × Φ.X 1 → Φ'.X 1}
    (hA₁ : IsScSmooth (E := (parDom V W).prod Φ.X.shift) (F := Φ'.X.shift) (G₀ ×ˢ univ) A₁)
    (hAA : ∀ u ∈ G₀, ∀ ζ, Φ'.X.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ))
    {B : (parDom V' W') 0 × Φ'.X 0 → Φ.X 0}
    (hB : IsScSmooth (E := (parDom V' W').prod Φ'.X) (F := Φ.X) (G₀' ×ˢ univ) B)
    {B₁ : (parDom V' W') 0 × Φ'.X 1 → Φ.X 1}
    (hB₁ : IsScSmooth (E := (parDom V' W').prod Φ'.X.shift) (F := Φ.X.shift) (G₀' ×ˢ univ) B₁)
    (hBB : ∀ u ∈ G₀', ∀ w, Φ.X.toBase 1 (B₁ (u, w)) = B (u, Φ'.X.toBase 1 w))
    (hBA : ∀ x ∈ U, ∀ ζ, Φ.P x.down.1.1 0 ζ = ζ → B ((τ x).down.1, A (x.down.1, ζ)) = ζ)
    (hAB : ∀ x ∈ U', ∀ w, Φ'.P x.down.1.1 0 w = w → A ((σ x).down.1, B (x.down.1, w)) = w)
    {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, p1bgP Φ k ∈ U →
      ((M k).down : (parDom V' W') 0 × Φ'.X 0) = ((τ (p1bgP Φ k)).down.1, A k.down.1))
    {N : P1bgY (O := O') Φ' → P1bgY (O := O) Φ}
    (hN : ∀ k, p1bgP Φ' k ∈ U' →
      ((N k).down : (parDom V W) 0 × Φ.X 0) = ((σ (p1bgP Φ' k)).down.1, B k.down.1)) :
    P1BtFibPart (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') M U U' := by
  have h0 : (p1bgBundle hO o₀ DB).toMPolyfold0.IsScDiffeoOn
      (p1bgBundle hO' o₀' DB').toMPolyfold0 M N (p1bgP Φ ⁻¹' U) (p1bgP Φ' ⁻¹' U') :=
    { isScSmoothOn := p1bt6_map0 hO o₀ DB hO' o₀' DB' hτ.isScSmoothOn hG₀ hUG hA hM
      isScSmoothOn_inv := p1bt6_map0 hO' o₀' DB' hO o₀ DB hτ.isScSmoothOn_inv hG₀' hUG' hB hN
      mapsTo := fun k hk => by
        change p1bgP Φ' (M k) ∈ U'
        rw [p1bt6_P_map hM hk]
        exact hτ.mapsTo hk
      mapsTo_inv := fun k hk => by
        change p1bgP Φ (N k) ∈ U
        rw [p1bt6_P_map hN hk]
        exact hτ.mapsTo_inv hk
      left_inv := fun k hk => by
        have hk' : p1bgP Φ' (M k) ∈ U' := by rw [p1bt6_P_map hM hk]; exact hτ.mapsTo hk
        apply ULift.ext
        apply Subtype.ext
        rw [hN _ hk', p1bt6_P_map hM hk, hτ.left_inv _ hk, hM k hk]
        refine Prod.ext rfl ?_
        have e := hBA _ hk k.down.1.2 k.down.2.2
        rw [← e]
        rfl
      right_inv := fun k hk => by
        have hk' : p1bgP Φ (N k) ∈ U := by rw [p1bt6_P_map hN hk]; exact hτ.mapsTo_inv hk
        apply ULift.ext
        apply Subtype.ext
        rw [hM _ hk', p1bt6_P_map hN hk, hτ.right_inv _ hk, hN k hk]
        refine Prod.ext rfl ?_
        have e := hAB _ hk k.down.1.2 k.down.2.2
        rw [← e]
        rfl }
  have hv1 : ∀ y, p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal y) ∈ U →
      (p1bgBundle hO' o₀' DB').oneVal (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y) =
        M ((p1bgBundle hO o₀ DB).oneVal y) := fun y hy =>
    p1bt6_oneVal_map1 hO o₀ DB hO' o₀' DB' hAA hM hy (hUG _ hy)
  have hv2 : ∀ y, p1bgP Φ' ((p1bgBundle hO' o₀' DB').oneVal y) ∈ U' →
      (p1bgBundle hO o₀ DB).oneVal (p1bt6Map1 hO' o₀' DB' hO o₀ DB N y) =
        N ((p1bgBundle hO' o₀' DB').oneVal y) := fun y hy =>
    p1bt6_oneVal_map1 hO' o₀' DB' hO o₀ DB hBB hN hy (hUG' _ hy)
  refine ⟨⟨N, h0⟩, p1bt6Map1 hO o₀ DB hO' o₀' DB' M, p1bt6Map1 hO' o₀' DB' hO o₀ DB N, hv1, ?_⟩
  exact
    { isScSmoothOn := p1bt6_map1 hO o₀ DB hO' o₀' DB' hτ.isScSmoothOn hG₀ hUG hA₁ hAA hM
      isScSmoothOn_inv := p1bt6_map1 hO' o₀' DB' hO o₀ DB hτ.isScSmoothOn_inv hG₀' hUG' hB₁ hBB hN
      mapsTo := fun y hy => by
        change p1bgP Φ' ((p1bgBundle hO' o₀' DB').oneVal
          (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y)) ∈ U'
        rw [hv1 y hy]
        exact h0.mapsTo hy
      mapsTo_inv := fun y hy => by
        change p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal
          (p1bt6Map1 hO' o₀' DB' hO o₀ DB N y)) ∈ U
        rw [hv2 y hy]
        exact h0.mapsTo_inv hy
      left_inv := fun y hy => by
        apply (p1bgBundle hO o₀ DB).oneVal_injective
        have hy' : p1bgP Φ' ((p1bgBundle hO' o₀' DB').oneVal
            (p1bt6Map1 hO o₀ DB hO' o₀' DB' M y)) ∈ U' := by
          rw [hv1 y hy]; exact h0.mapsTo hy
        rw [hv2 _ hy', hv1 y hy]
        exact h0.left_inv _ hy
      right_inv := fun y hy => by
        apply (p1bgBundle hO' o₀' DB').oneVal_injective
        have hy' : p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal
            (p1bt6Map1 hO' o₀' DB' hO o₀ DB N y)) ∈ U := by
          rw [hv2 y hy]; exact h0.mapsTo_inv hy
        rw [hv1 _ hy', hv2 y hy]
        exact h0.right_inv _ hy }

/-! ### The hypotheses of `p1bt6_fibPart` are satisfiable -/

lemma p1bt6_snd_smooth {X : ScBanach} :
    IsScSmooth (E := (parDom V W).prod X) (F := X) (univ ×ˢ univ) fun p => p.2 :=
  ((parDom V W).prodSndOp X).isScSmooth p1bt5_dom

/-- **Witness for `p1bt6_fibPart`**: the identity of `p1bgBundle` over any open `U`, with
`τ = σ = id`, `G₀ = G₀' = univ` and `A = B = A₁ = B₁ = pr₂`: all hypotheses hold at once. -/
theorem p1bt6_fibPart_id {U : Set (ULift.{1} O)} (hU : IsOpen U) :
    P1BtFibPart (p1bgBundle hO o₀ DB) (p1bgBundle hO o₀ DB) id U U :=
  p1bt6_fibPart hO o₀ DB hO o₀ DB (MPolyfold.isScDiffeoOn_id hU) isOpen_univ (fun _ _ => mem_univ _)
    isOpen_univ (fun _ _ => mem_univ _) (A := fun p => p.2) p1bt6_snd_smooth
    (A₁ := fun p => p.2) p1bt6_snd_smooth (fun _ _ _ => rfl) (B := fun p => p.2)
    p1bt6_snd_smooth (B₁ := fun p => p.2) p1bt6_snd_smooth (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (M := id) (fun _ _ => rfl) (N := id) fun _ _ => rfl

end Two

end GWMemoir
