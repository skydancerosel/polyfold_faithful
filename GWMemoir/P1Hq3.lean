import GWMemoir.P1Hq2

/-!
# The family of solutions passes between matched models

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); read
through the 2021 book, Theorem 9.5.4 (p. 438), Theorem 15.4.1 and Definition 15.4.2 (pp. 701–702).

* `P1hqSmall`: the family of solutions over `Conf₃` in a model, with graph charts of the solution
  set whose frame reads `T(ev)` as `(Dχ̂³)⁻¹ B`, and with the orientation carried from the smooth
  chart;
* `p1hq_chart_transfer`: the graph charts along a local strong bundle isomorphism;
* `p1hq_carried_transfer`: the carried orientation along a local strong bundle isomorphism;
* **`P1hqMatch.lifts`**: the local lifts `P1hqLifts` in a model matched to one with `P1hqSmall`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.EpGroupoid MPolyfold StrongRetr StrongBundle

section Lift

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {rs : ℝ} (hrs : 0 < rs)
  (hrR : rs ≤ p1SmRad hAs δs h0s hmonos) (ds : ℝ) (hδs : 0 < δs 0) (hrS : rs ≤ s2RegRad As)

variable {Y Z Y' Z' : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y']
  [TopologicalSpace Z'] {pr : Y → Z} {pr' : Y' → Z'}
  {S : StrongPolyfoldBundleStructure pr} {S' : StrongPolyfoldBundleStructure pr'}
  {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  {f' : S'.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}

/-! ## 1. Graph charts with the frame of `(S²)³` -/

/-- **The graph chart `c` of a part `N` of the solution set reads the family `obj`**: its
coordinate at `obj p` is `p1Coord p` and `T(ev)` sends its frame at `obj p` to the vectors which
read `(Dχ̂³)⁻¹ B_j` in the charts of `(S²)³`. -/
def P1hqFrame (S : StrongPolyfoldBundleStructure pr)
    {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
    (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
    (obj : (Fin 3 → E2) → S.A.Obj) (B : Set (Fin 3 → E2)) {N : Set S.A.Obj}
    (c : S.A.X.PObj.GraphChart (5 + 1) N) : Prop :=
  (∀ p ∈ B, obj p ∈ N → c.coord (obj p) = p1Coord p) ∧
  ∀ p ∈ B, obj p ∈ N → ∀ j, ∀ y' : (powMPolyfold E2 S2 3).Level 1,
    (powMPolyfold E2 S2 3).levelVal 1 y' = f (obj p) →
    (MPolyfold.tangentChartMap (isChart_baseChart Homeomorph.ulift y')
      (MPolyfold.tangentMap hf (c.tvec (obj p) j))).2 =
      ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv ((f (obj p)).down i)) (p1Basis j)

/-- **A graph chart which reads `obj'` is carried to one which reads `Λ⁻¹ ∘ obj'`.** -/
theorem p1hq_chart_transfer {U : Set S.A.Obj} {U' : Set S'.A.Obj} {g : S.A.Obj → S'.A.Obj}
    {g' : S'.A.Obj → S.A.Obj} (hΛ : S.A.X.PObj.IsScDiffeoOn S'.A.X.PObj g g' U U')
    (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
    (hf' : S'.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f')
    (hff : ∀ y ∈ U', f (g' y) = f' y) {obj' : (Fin 3 → E2) → S'.A.Obj} {B : Set (Fin 3 → E2)}
    {N : Set S'.A.Obj} (hN : S'.A.X.PObj.IsSmoothSubmanifold N) (hNU : N ⊆ U')
    (c : S'.A.X.PObj.GraphChart (5 + 1) N) (hc : P1hqFrame S' hf' obj' B c)
    (hB : ∀ p ∈ B, obj' p ∈ U') :
    P1hqFrame S hf (fun p => g' (obj' p)) B (c.mapDiffeoCross hN hΛ.symm hNU) := by
  have hmem : ∀ p ∈ B, g' (obj' p) ∈ g' '' N → obj' p ∈ N := by
    rintro p hp ⟨z, hz, e⟩
    rwa [← hΛ.symm.injOn (hNU hz) (hB p hp) e]
  refine ⟨fun p hp hpN => ?_, fun p hp hpN j y' hy' => ?_⟩
  · exact (c.mapDiffeoCross_coord hN hΛ.symm hNU (hmem p hp hpN)).trans
      (hc.1 p hp (hmem p hp hpN))
  · have hp' := hmem p hp hpN
    have e1 : f (g' (obj' p)) = f' (obj' p) := hff _ (hB p hp)
    have key : MPolyfold.tangentMap hf ((c.mapDiffeoCross hN hΛ.symm hNU).tvec (g' (obj' p)) j) =
        MPolyfold.tangentMap hf' (c.tvec (obj' p) j) := by
      have hα : c.tvec (obj' p) j ∈ S'.A.X.PObj.tangentPreimage U' := by
        change _ ∈ U'
        rw [levelVal_tangentProj_of_mem (c.tvec_mem hp' j)]
        exact hB p hp
      have hfU : S'.A.X.PObj.IsScSmoothOn (powMPolyfold E2 S2 3) f' U' :=
        hf'.mono hΛ.symm.isScSmoothOn.isOpen (subset_univ _)
      have hfu : S.A.X.PObj.IsScSmoothOn (powMPolyfold E2 S2 3) f univ := hf
      rw [c.mapDiffeoCross_tvec hN hΛ.symm hNU hp']
      refine Eq.trans ?_ (tangentMapOn_eq_tangentMap hf' hfU hα)
      refine Eq.trans ?_ (tangentMapOn_congr (hfu.comp hΛ.symm.isScSmoothOn (mapsTo_univ _ _)) hfU
        hΛ.symm.isScSmoothOn.isOpen subset_rfl subset_rfl hff hα)
      exact (tangentMapOn_eq_tangentMap (U := univ) hf hfu (mem_univ _)).symm.trans
        (tangentMapOn_comp hfu hΛ.symm.isScSmoothOn (mapsTo_univ _ _) hα).symm
    rw [key]
    have h2 := hc.2 p hp hp' j y' (hy'.trans e1)
    rw [← e1] at h2
    exact h2

/-! ## 2. The carried orientation -/

variable {fS : S.A.Obj → S.A.W} {fS' : S'.A.Obj → S'.A.W} {hfF : S.A.B.IsScFredholmSection fS}
  {hfF' : S'.A.B.IsScFredholmSection fS'} {hsec : S.A.B.HasScPlusSectionsThrough}
  {hsec' : S'.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy}
  {o' : ∀ y (hy : y ∈ S'.A.X.PObj.smoothSet), Orx fS' hfF' y hy}

/-- **An orientation carried from the smooth chart stays so along a local strong bundle
isomorphism** which carries the sections, the evaluations and the orientations to each other. -/
theorem p1hq_carried_transfer {U : Set S.A.Obj} {U' : Set S'.A.Obj}
    (Λ : StrongBundle.LocalIso S.A.B S'.A.B U U') (h : EqOn fS (Λ.Ψ ∘ fS' ∘ Λ.ϕ) U)
    (hff : ∀ y ∈ U, f y = f' (Λ.ϕ y)) {x : S.A.Obj} (hx : x ∈ U)
    (ho : ∀ hs : x ∈ S.A.X.PObj.smoothSet, o x hs = Λ.orxVia hfF hfF' h hsec hsec' hx hs
      (o' (Λ.ϕ x) ((Λ.mem_smoothSet_iff hx).1 hs)))
    (H : P1SmCarriedAt hAs GS δs h0s hmonos hrs hrR ds hδs hrS S' f' hfF' hsec' o' (Λ.ϕ x)) :
    P1SmCarriedAt hAs GS δs h0s hmonos hrs hrR ds hδs hrS S f hfF hsec o x := by
  obtain ⟨V, V', L, hL, hxV, osm, p₀, hev, hϕ, hmz, ho'⟩ := H
  have hfr : (p1OrBun hAs δs h0s hmonos hrs hrR ds).IsScFredholmSection
      (p1OrSec hAs GS δs h0s hmonos hrs hrR ds) :=
    (p1Or_fredholmTame hAs GS δs h0s hmonos hrs hrR ds hδs hrS).toIsScFredholmSection
  have hb : (p1OrBun hAs δs h0s hmonos hrs hrR ds).HasScPlusSectionsThrough :=
    (p1Or_bump hAs δs h0s hmonos hrs hrR ds).hasScPlusSectionsThrough
  have hN : EqOn fS ((Λ.trans L).Ψ ∘ p1OrSec hAs GS δs h0s hmonos hrs hrR ds ∘ (Λ.trans L).ϕ)
      (U ∩ Λ.ϕ ⁻¹' V) := fun y hy => (h hy.1).trans (congrArg Λ.Ψ (hL hy.2))
  refine ⟨_, _, Λ.trans L, hN, ⟨hx, hxV⟩, osm, p₀, fun y hy => (hff y hy.1).trans (hev _ hy.2),
    hϕ, hmz, fun hs => ?_⟩
  rw [ho hs, ho' ((Λ.mem_smoothSet_iff hx).1 hs)]
  have key := StrongBundle.LocalIso.orxViaAt_triangle (L := L) (L₂ := Λ) (N := Λ.trans L) hfF hfF'
    hfr hL h hN hsec hsec' hb hx ⟨hx, hxV⟩ hs rfl hxV rfl rfl
    ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩
  exact congrArg (fun e => e (osm (L.ϕ (Λ.ϕ x))
    ((L.mem_smoothSet_iff hxV).1 ((Λ.mem_smoothSet_iff hx).1 hs)))) key

/-! ## 3. The family of solutions -/

/-- **The family of solutions over `Conf₃` in a model**: `obj y` is a solution with
`ev(obj y) = χ̂⁻¹ ∘ y`, continuous on the triples of distinct points; every solution with three
distinct marked images in the domain of `χ̂` has one of these classes; near every `y₀` the solution
set is the family, a smooth submanifold with a graph chart which reads the family (`P1hqFrame`);
and the orientation at `obj y₀` is carried from the smooth chart. -/
structure P1hqSmall (S : StrongPolyfoldBundleStructure pr)
    {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
    (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
    {fS : S.A.Obj → S.A.W} (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (obj : (Fin 3 → E2) → S.A.Obj) : Prop where
  zero : ∀ y, fS (obj y) = fiberZero S.A.P (obj y)
  ev : ∀ y, Injective y → (f (obj y)).down = fun i => t4fChi.symm (y i)
  cont : ContinuousOn obj {y | Injective y}
  cover : ∀ x, fS x = fiberZero S.A.P x → Injective (f x).down →
    (∀ i, (f x).down i ∈ t4fChi.source) → ∃ y, Injective y ∧ S.A.X.π (obj y) = S.A.X.π x
  graph : ∀ y₀, Injective y₀ → ∀ ε > 0, ∀ O : Set S.A.Obj, IsOpen O → obj y₀ ∈ O →
    ∃ r, 0 < r ∧ r ≤ ε ∧ ∃ W₀ : Set S.A.Obj, IsOpen W₀ ∧ obj y₀ ∈ W₀ ∧ W₀ ⊆ O ∧
      (∀ y ∈ {x | fS x = fiberZero S.A.P x} ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y) ∧
      S.A.X.PObj.IsSmoothSubmanifold ({x | fS x = fiberZero S.A.P x} ∩ W₀) ∧
      ∃ c : S.A.X.PObj.GraphChart (5 + 1) ({x | fS x = fiberZero S.A.P x} ∩ W₀),
        P1hqFrame S hf obj (Metric.ball y₀ r) c
  carried : ∀ y₀, Injective y₀ →
    P1SmCarriedAt hAs GS δs h0s hmonos hrs hrR ds hδs hrS S f hfF hsec o (obj y₀)

variable {R : S.A.Obj → S'.A.Obj → Prop}

/-- **The local lifts from a matched model.**  If a model is matched to a second one with the family
of solutions `P1hqSmall`, and its objects have no automorphisms, then it has the family of solutions
over `Conf₃` with local lifts. -/
theorem P1hqMatch.lifts (m : P1hqMatch S S' f f' hfF hfF' hsec hsec' o o' R)
    (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
    (hf' : S'.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f')
    (hiso : ∀ x, Nat.card (S.A.X.Isotropy x) = 1) {obj' : (Fin 3 → E2) → S'.A.Obj}
    (H : P1hqSmall hAs GS δs h0s hmonos hrs hrR ds hδs hrS S' hf' hfF' hsec' o' obj') :
    ∃ obj, P1hqLifts hAs GS δs h0s hmonos hrs hrR ds hδs hrS S hf fS hfF hsec o obj := by
  choose obj hobj using fun y => m.right (obj' y) (H.zero y)
  obtain ⟨h, hh, hh'⟩ := m.exists_map
  have hz : ∀ y, fS (obj y) = fiberZero S.A.P (obj y) := fun y =>
    (m.zero_iff (hobj y)).2 (H.zero y)
  refine ⟨obj, fun y _ => hz y, fun y hy => ?_, ?_, fun x hx hxi hxs => ?_, ?_⟩
  · rw [m.ev _ _ (hobj y)]
    exact H.ev y hy
  · have e : (fun y => S.A.X.π (obj y)) = fun y => h ⟨S'.A.X.π (obj' y), obj' y, H.zero y, rfl⟩ :=
      funext fun y => (hh' _ _ (hobj y) (H.zero y)).symm
    rw [e]
    refine hh.comp_continuousOn (continuousOn_iff_continuous_domRestrict.2 ?_)
    exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1
      (S'.A.X.continuous_π.comp_continuousOn H.cont)) _
  · obtain ⟨y, hxy⟩ := m.left x hx
    have e := m.ev _ _ hxy
    rw [e] at hxi hxs
    obtain ⟨p, hp, hpy⟩ := H.cover y ((m.zero_iff hxy).1 hx) hxi hxs
    exact ⟨p, hp, (m.orbit _ _ _ _ (hobj p) hxy).2 hpy⟩
  · intro y₀ hy₀ ε hε
    obtain ⟨U, U', Λ, hx, he, hΛx, hR, ho⟩ := m.near _ _ (hobj y₀) (Or.inr (H.zero y₀))
    have hy₀U : obj' y₀ ∈ U' := hΛx ▸ Λ.base.mapsTo hx
    have hopen : IsOpen ({y : Fin 3 → E2 | Injective y} ∩ obj' ⁻¹' U') :=
      H.cont.isOpen_inter_preimage p1inr_isOpen_inj Λ.isOpen_U'
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hopen y₀ ⟨hy₀, hy₀U⟩
    obtain ⟨r, hr0, hr, W₀, hW₀, hyW, hWU, hN, hsm, c, hc⟩ :=
      H.graph y₀ hy₀ (min ε r₁) (lt_min hε hr₁) U' Λ.isOpen_U' hy₀U
    have hB : ∀ p ∈ Metric.ball y₀ r, Injective p ∧ obj' p ∈ U' := fun p hp =>
      hball (Metric.ball_subset_ball (hr.trans (min_le_right _ _)) hp)
    have hgR : ∀ y ∈ U', R (Λ.g y) y := fun y hy => by
      have := hR _ (Λ.base.mapsTo_inv hy)
      rwa [Λ.base.right_inv y hy] at this
    have hgx : Λ.g (obj' y₀) = obj y₀ := by rw [← hΛx, Λ.base.left_inv _ hx]
    have hgz : ∀ y ∈ U', (fS (Λ.g y) = fiberZero S.A.P (Λ.g y) ↔
        fS' y = fiberZero S'.A.P y) := fun y hy => m.zero_iff (hgR y hy)
    refine ⟨r, hr0, hr.trans (min_le_left _ _), fun p => Λ.g (obj' p), U ∩ Λ.ϕ ⁻¹' W₀,
      Λ.base.isScSmoothOn.continuousOn.isOpen_inter_preimage Λ.isOpen_U hW₀, ?_, ?_, hiso _,
      ?_, ?_, ?_, ?_⟩
    · exact ⟨Λ.base.mapsTo_inv hy₀U, by rw [mem_preimage, Λ.base.right_inv _ hy₀U]; exact hyW⟩
    · exact (hgz _ hy₀U).2 (H.zero y₀)
    · intro p hp _
      exact (m.orbit _ _ _ _ (hgR _ (hB p hp).2) (hobj p)).2 rfl
    · rintro x ⟨hx0, hxU, hxW⟩
      obtain ⟨p, hp, e⟩ := hN _ ⟨(p1hq_zero_iff he hfF'.1.1 hxU).1 hx0, hxW⟩
      exact ⟨p, hp, by change Λ.g (obj' p) = x; rw [e, Λ.base.left_inv x hxU]⟩
    · intro K V hV _ hVW _ _
      have hV' : IsOpen (U' ∩ Λ.g ⁻¹' V) :=
        Λ.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage Λ.isOpen_U' hV
      have hNV := hsm.inter_isOpen hV'
      have hNU : ({x | fS' x = fiberZero S'.A.P x} ∩ W₀) ∩ (U' ∩ Λ.g ⁻¹' V) ⊆ U' :=
        fun y hy => hy.2.1
      have hc' : P1hqFrame S' hf' obj' (Metric.ball y₀ r) (c.restrict hV') :=
        ⟨fun p hp hpN => hc.1 p hp hpN.1, fun p hp hpN => hc.2 p hp hpN.1⟩
      have k := p1hq_chart_transfer Λ.base hf hf' (fun y hy => m.ev _ _ (hgR y hy)) hNV hNU
        (c.restrict hV') hc' fun p hp => (hB p hp).2
      have eI : Λ.g '' (({x | fS' x = fiberZero S'.A.P x} ∩ W₀) ∩ (U' ∩ Λ.g ⁻¹' V)) =
          {x | fS x = fiberZero S.A.P x} ∩ V := by
        ext x
        constructor
        · rintro ⟨y, ⟨⟨hy0, -⟩, hyU, hyV⟩, rfl⟩
          exact ⟨(hgz y hyU).2 hy0, hyV⟩
        · rintro ⟨hx0, hxV⟩
          obtain ⟨hxU, hxW⟩ := hVW hxV
          refine ⟨Λ.ϕ x, ⟨⟨(p1hq_zero_iff he hfF'.1.1 hxU).1 hx0, hxW⟩, Λ.base.mapsTo hxU, ?_⟩,
            Λ.base.left_inv x hxU⟩
          rw [mem_preimage, Λ.base.left_inv x hxU]
          exact hxV
      have k' : ∃ c : S.A.X.PObj.GraphChart (5 + 1)
          (Λ.g '' (({x | fS' x = fiberZero S'.A.P x} ∩ W₀) ∩ (U' ∩ Λ.g ⁻¹' V))),
          P1hqFrame S hf (fun p => Λ.g (obj' p)) (Metric.ball y₀ r) c := ⟨_, k⟩
      rw [eI] at k'
      obtain ⟨c₁, hc₁⟩ := k'
      have hzl : ∀ p ∈ Metric.ball y₀ r, fS (Λ.g (obj' p)) = fiberZero S.A.P (Λ.g (obj' p)) :=
        fun p hp => (hgz _ (hB p hp).2).2 (H.zero p)
      exact ⟨c₁, fun p hp hpV => hc₁.1 p hp ⟨hzl p hp, hpV⟩,
        fun p hp hpV => hc₁.2 p hp ⟨hzl p hp, hpV⟩⟩
    · change P1SmCarriedAt hAs GS δs h0s hmonos hrs hrR ds hδs hrS S f hfF hsec o (Λ.g (obj' y₀))
      rw [hgx]
      exact p1hq_carried_transfer hAs GS δs h0s hmonos hrs hrR ds hδs hrS Λ he
        (fun y hy => m.ev _ _ (hR y hy)) hx ho (hΛx ▸ H.carried y₀ hy₀)

end Lift

end GWMemoir
