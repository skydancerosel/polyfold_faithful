import GWMemoir.General.FredholmCRSectionTranslation
import GWMemoir.General.LiftedProposition339
import GWMemoir.G2C7

/-!
# The Fredholm germ of a filled section at a smooth point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.5, Proposition 4.8, pp. 117–122; Hofer,
Wysocki, Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 3.1.4, 3.1.11 and 3.1.16.

Let `O` be the image of a retraction `r` on an open subset `U` of `V ⊕ W`, which keeps the parameter `a ∈ V`, and
`K = {(u, ξ) | u ∈ O, P_a ξ = ξ}` the strong bundle over `O` for a family of projections `P_a`.  Let `g` be an
sc-smooth map on `U` with `P_a g(u) = g(u)` for `u ∈ O`.  Then `u ↦ (u, g(u))` is a section of `K → O`, and `g` fills
it at a smooth point `e ∈ O` if `P_a g(u) = g(u)` implies `u ∈ O` and the linearization of `[1 - P_a] g` at `e` is an
isomorphism of `ker Dr(e)` onto `ker P_{a(e)}`.

* `chartProps_of_point`: the chart data of Proposition 4.8 at one smooth point.
* `exists_localIso_of_subset`, **`chartProps_of_subset`**: the chart data depend only on the section near the point.
* `scDeriv_translate_sub`: the linearization of `v ↦ r(v + e) - e`.
* **`chartProps_of_filledEstimates`**: the chart data at `e` from the filling property at `e` and the statements of
  Propositions 4.23 and 4.25 at `e` on a neighbourhood of `e`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.StrongBundle

noncomputable section

namespace GWMemoir.General

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}

/-! ## 1. The chart data at one smooth point -/

section Point

variable (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
  {g : (parDom V W) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)

/-- **The chart data at a smooth point `e`**, in the chart centred at `e`, with the filled version
`v ↦ g(v + e)`. -/
theorem chartProps_of_point (hg : IsScSmooth D.r.U g) {e : (parDom V W) 0} (heO : e ∈ O)
    (he : e ∈ (parDom V W).smooth) (hpt : P1BgPoint D g e) :
    ChartProps (B := p1bgBundle hO o₀ D) (p1bgSec hgK) (ULift.up ⟨e, heO⟩) := by
  obtain ⟨A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB', hAB, hXH, hker⟩ := hpt.coord
  have hfv := p1bg_isFilledVersion hO o₀ he hgK hg heO hpt
  have hUeq := p1bg_Ue_eq D hO o₀ he
  have hcD : IsScDomain (parDom V W) (p1bgUe D hO o₀ he) :=
    (p1bgUe_relOpen D hO o₀ he).isScDomain
  have hsub : p1bgUe D hO o₀ he ⊆ (fun v => v + e) ⁻¹' D.r.U := hUeq.le
  have h47' := h47.of_subset hcD hsub
  have h423' := h423.of_subset hcD hsub h47.1
  have h425' := h425.of_subset hcD hsub h47.1.isSc1
  have hker' : LinearMap.ker (scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e))
      (0 : (parDom V W) 1) : (parDom V W) 0 →ₗ[ℝ] Φ.X 0) ≤ B' := by
    have h : scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e)) (0 : (parDom V W) 1) =
        scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0 := by rw [hUeq]
    rw [h]; exact hker
  have hopen : IsOpen (p1bgUe D hO o₀ he) := by rw [hUeq]; exact p1bg_isOpen_Ue D
  have hint : (0 : (parDom V W) 0) ∈ interior (p1bgCC D hO o₀ he) := by
    rw [p1bg_CC_eq, interior_univ]; exact mem_univ _
  refine ⟨p1bgCe D hO o₀ he, (isChart_p1bgChart hO o₀ D).recentre _ _ _ he,
    MChart.mem_recentre_source (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he
      (mem_univ _) rfl,
    MChart.recentre_apply_self (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he rfl,
    p1bg_zero_mem_Ue hO o₀ he heO, hopen,
    fun v : (parDom V W) 0 => g (v + e), hfv.isFilling2021 (p1bg_zero_mem_O hO o₀ he heO), A, H,
    h47', h423', h425', hAH, ?_, B', X', hBX, ?_, hAB, hXH, hker', hint⟩
  · exact hA
  · exact hB'

end Point

/-! ## 2. Open subsets of the base -/

section Subset

variable {O' : Set ((parDom V W) 0)}
  (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
  (hO' : IsScRetract (parDom V W) (univ ×ˢ univ) O') (o₀' : O') (D' : P1BgBase O' Φ)
  {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hE : O' = O ∩ G)

/-- The inclusion `O' → O`. -/
def baseIncl (h : O' ⊆ O) (x : ULift.{1} O') : ULift.{1} O := ULift.up ⟨x.down.1, h x.down.2⟩

include hG hE in
/-- **The bundle over an open subset `O' = O ∩ G`**: the inclusion is a local strong bundle isomorphism, for
any two retractions with the images `O'` and `O`. -/
theorem exists_localIso_of_subset (h : O' ⊆ O) :
    ∃ L : LocalIso (p1bgBundle hO' o₀' D') (p1bgBundle hO o₀ D) univ (baseIncl h '' univ),
      L.ϕ = baseIncl h ∧ ∀ k, ((L.Φ k).down : (parDom V W) 0 × Φ.X 0) = k.down.1 := by
  classical
  let σ : ULift.{1} O → ULift.{1} O' := fun y =>
    if hy : y.down.1 ∈ O' then ULift.up ⟨y.down.1, hy⟩ else ULift.up o₀'
  have hσ : ∀ y : ULift.{1} O, y.down.1 ∈ O' → (σ y).down.1 = y.down.1 := fun y hy => by
    simp only [σ, dif_pos hy]
  have himg : baseIncl h '' univ = {y : ULift.{1} O | y.down.1 ∈ G} := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      exact (hE ▸ x.down.2 : x.down.1 ∈ O ∩ G).2
    · intro hy
      have hy' : y.down.1 ∈ O' := by rw [hE]; exact ⟨y.down.2, hy⟩
      exact ⟨ULift.up ⟨y.down.1, hy'⟩, mem_univ _, rfl⟩
  have hopen : IsOpen (baseIncl h '' univ) := by
    rw [himg]; exact hG.preimage (continuous_subtype_val.comp continuous_uliftDown)
  have hmem : ∀ y ∈ baseIncl h '' univ, y.down.1 ∈ O' := by
    rintro _ ⟨x, -, rfl⟩; exact x.down.2
  have hid : IsScSmooth (E := parDom V W) (F := parDom V W) univ fun x => x :=
    (ScOperator.id (parDom V W)).isScSmooth (isScDomain_univ _)
  have hτ : (saUPolyR hO' o₀').IsScSmoothOn (saUPolyR hO o₀) (baseIncl h) univ :=
    saC_isScSmoothOn_retract hO' o₀' hO o₀ isOpen_univ (isScDomain_univ _) hid (fun _ _ => trivial)
      fun _ _ => rfl
  have hd : (saUPolyR hO' o₀').IsScDiffeoOn (saUPolyR hO o₀) (baseIncl h) σ univ
      (baseIncl h '' univ) :=
    { isScSmoothOn := hτ
      isScSmoothOn_inv := saC_isScSmoothOn_retract hO o₀ hO' o₀' hopen (isScDomain_univ _) hid
        (fun _ _ => trivial) fun y hy => hσ y (hmem y hy)
      mapsTo := mapsTo_image _ _
      mapsTo_inv := mapsTo_univ _ _
      left_inv := fun x _ => ULift.ext _ _ (Subtype.ext (hσ (baseIncl h x) x.down.2))
      right_inv := fun y hy => ULift.ext _ _ (Subtype.ext (hσ y (hmem y hy))) }
  have hA : P1BvFib (V := V) (W := W) univ fun _ => (ScOperator.id Φ.X) 0 := p1BvFib_const _
  obtain ⟨M, hM, hMv⟩ := exists_mbLocIso_of_fibreMaps hO' o₀' D' hO o₀ D hd isOpen_univ
    (fun _ _ => trivial) isOpen_univ (fun _ _ => trivial) hA hA (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  have hmap := isStrongBundleMap_of_fibreMaps hO' o₀' D' hO o₀ D hτ hA
    fun k => hMv k (mem_univ _)
  exact ⟨hM.toLocalIso (g2c_fibLin_of_map hmap), rfl, fun k => hMv k (mem_univ _)⟩

variable {g : (parDom V W) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)
  (hgK' : ∀ x ∈ O', Φ.P x.1 0 (g x) = g x)

include hG hE in
/-- **The chart data are local in the base**: they hold for the section over `O` at a point of `O' = O ∩ G` if they
hold for the section over `O'`. -/
theorem chartProps_of_subset {e : (parDom V W) 0} (heO : e ∈ O) (heO' : e ∈ O')
    (h : ChartProps (B := p1bgBundle hO' o₀' D') (p1bgSec hgK') (ULift.up ⟨e, heO'⟩)) :
    ChartProps (B := p1bgBundle hO o₀ D) (p1bgSec hgK) (ULift.up ⟨e, heO⟩) := by
  have hs : O' ⊆ O := by rw [hE]; exact inter_subset_left
  obtain ⟨L, hLϕ, hLΦ⟩ := exists_localIso_of_subset hO o₀ D hO' o₀' D' hG hE hs
  have hcomm : ∀ x ∈ (univ : Set (ULift.{1} O')),
      L.Φ (p1bgSec hgK' x) = p1bgSec hgK (L.ϕ x) := fun x _ => by
    refine ULift.ext _ _ (Subtype.ext ((hLΦ _).trans ?_))
    rw [hLϕ]; rfl
  have hsec' : IsSection (p1bgP (O := O') Φ) (p1bgSec hgK') := fun _ => rfl
  have hsec : IsSection (p1bgP (O := O) Φ) (p1bgSec hgK) := fun _ => rfl
  have hx : (ULift.up ⟨e, heO⟩ : ULift.{1} O) = L.ϕ (ULift.up ⟨e, heO'⟩) := by rw [hLϕ]; rfl
  rw [hx]
  refine g2c_chartProps_iso L.symm (g2c_eqOn_of_comm L.symm hsec (g2c_comm_symm L hsec' hcomm))
    hsec' (L.base.mapsTo (mem_univ _)) ?_
  have e1 : L.symm.ϕ (L.ϕ (ULift.up ⟨e, heO'⟩)) = ULift.up ⟨e, heO'⟩ :=
    L.base.left_inv _ (mem_univ _)
  rw [e1]; exact h

include hG hE in
/-- **Proposition 4.7 does not depend on the retraction with the image `O`**, and passes to open subsets. -/
theorem prop_4_7_section_of_subset
    (h : Prop_4_7_section (p1bgBundle hO o₀ D) (p1bgSec hgK)) :
    Prop_4_7_section (p1bgBundle hO' o₀' D') (p1bgSec hgK') := by
  have hs : O' ⊆ O := by rw [hE]; exact inter_subset_left
  obtain ⟨L, hLϕ, hLΦ⟩ := exists_localIso_of_subset hO o₀ D hO' o₀' D' hG hE hs
  have hsec' : IsSection (p1bgP (O := O') Φ) (p1bgSec hgK') := fun _ => rfl
  refine g2c_47_of_local (B' := p1bgBundle hO o₀ D) hsec' fun x =>
    ⟨univ, _, L, p1bgSec hgK, mem_univ _, g2c_eqOn_of_comm L hsec' fun y _ => ?_, h⟩
  refine ULift.ext _ _ (Subtype.ext ((hLΦ _).trans ?_))
  rw [hLϕ]; rfl

end Subset

/-! ## 3. The linearizations at a smooth point -/

/-- The linearization of `v ↦ f(v + e) - c` at `0` is that of `f` at `e`. -/
theorem scDeriv_translate_sub {G H : ScBanach} {U₀ U : Set (G 0)} (hU₀ : IsOpen U₀) (hU : IsOpen U)
    (hsub : U ⊆ U₀) {f : G 0 → H 0} {e : G 0} (he : e ∈ G.smooth) (heU : e ∈ U) (c : H 0)
    (hf : IsScSmooth U₀ f)
    (hg : IsSc1 ((fun v => v + e) ⁻¹' U) fun v => f (v + e) - c) :
    scDeriv ((fun v => v + e) ⁻¹' U) (fun v => f (v + e) - c) 0 =
      scDeriv U₀ f (ncMap_lift he 1) := by
  have hx : (0 : G 1) ∈ G.lvlSet ((fun v => v + e) ⁻¹' U) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; change 0 + e ∈ U; rwa [zero_add]
  refine p1ncd_scDeriv_eq (p1b4_isOpen_transl hU) hg hx ?_
  have h1 := (p1ncd_hasFDerivAt hU₀ hf.isSc1 (p1b4_mem_transl hsub he hx)).comp (0 : G 1)
    ((hasFDerivAt_id (0 : G 1)).add_const (ncMap_lift he 1))
  have h2 := h1.sub_const c
  rw [ContinuousLinearMap.comp_id, zero_add] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, id, map_add, ncMap_toBase_lift]

/-! ## 4. The chart data from the estimates at the point -/

section Main

variable (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (D : P1BgBase O Φ)
  {g : (parDom V W) 0 → Φ.X 0} (hgs : IsScSmooth D.r.U g)
  {e : (parDom V W) 0} (heO : e ∈ O) (he : e ∈ (parDom V W).smooth)
  (hfix : ∀ y ∈ D.r.U, Φ.P y.1 0 (g y) = g y → D.r y = y)
  (hker : ∃ Ψ : LinearMap.ker (scDeriv D.r.U D.r (ncMap_lift he 1) :
      (parDom V W) 0 →ₗ[ℝ] (parDom V W) 0) ≃L[ℝ]
      LinearMap.ker ((Φ.P e.1 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
    ∀ v, (Ψ v : Φ.X 0) = scDeriv D.r.U (fun y => g y - Φ.P y.1 0 (g y)) (ncMap_lift he 1)
      (v : (parDom V W) 0))
  {N : Set ((parDom V W) 0)} (hN : IsOpen N) (heN : e ∈ N) (hNU : N ⊆ D.r.U) (h47 : Prop_4_7 N g)
  {A H : Submodule ℝ ((parDom V W) 0)} (hAH : (parDom V W).IsScSplitting A H)
  [FiniteDimensional ℝ A] (hest : FilledEstimates N g A H he h47.1)
  (hsp : ∀ (K : Submodule ℝ ((parDom V W) 0)) [FiniteDimensional ℝ K], K ≤ (parDom V W).smooth →
    ∃ B X : Submodule ℝ ((parDom V W) 0), (parDom V W).IsScSplitting B X ∧ FiniteDimensional ℝ B ∧
      A ≤ B ∧ X ≤ H ∧ K ≤ B)

include hgs h47 heO hfix hker hNU hAH hest hsp heN in
/-- **The conditions at `e`** for the retraction restricted to a neighbourhood `N' ⊆ N` of `e`. -/
theorem p1BgPoint_of_filledEstimates {N' : Set ((parDom V W) 0)} (hN' : IsOpen N') (heN' : e ∈ N')
    (hs : N' ⊆ N) : P1BgPoint (D.interOpen hN') g e := by
  set D' := D.interOpen hN'
  have hU : IsOpen D.r.U := D.isOpen
  have hU' : IsOpen D'.r.U := D'.isOpen
  have hUs : D'.r.U ⊆ D.r.U := fun _ hy => hy.1.1
  have hUN : D'.r.U ⊆ N := fun _ hy => hs hy.2
  have heU' : e ∈ D'.r.U := p1bg_mem_O_U D' ⟨heO, heN'⟩
  have hT : IsOpen ((fun v => v + e) ⁻¹' D'.r.U) := p1b4_isOpen_transl hU'
  have hr : ∀ y, D'.r y = D.r y := fun _ => rfl
  refine ⟨Eventually.of_forall fun y hy hP => hfix y (hUs hy) hP, ?_, ?_⟩
  · -- the linearizations
    have hr1 : IsScSmooth ((fun v => v + e) ⁻¹' D'.r.U) fun v => D'.r (v + e) - e :=
      (p1b4_isScSmooth_transl hU' he D'.r.isScSmooth).sub (relOpen_of_isOpen hT).isScDomain
        (isScSmooth_const_of_mem_smooth (relOpen_of_isOpen hT).isScDomain he)
    have e1 := scDeriv_translate_sub hU hU' hUs (f := D.r) he heU' e D.r.isScSmooth hr1.isSc1
    have hk := p1bg_fill_smooth (D := D) hgs
    have hk' := p1b4_isScSmooth_transl hU' he (hk.of_subset D'.r.isScDomain hUs)
    have hx : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet ((fun v => v + e) ⁻¹' D'.r.U) 1 := by
      rw [ScBanach.mem_lvlSet, map_zero]; change (0 : (parDom V W) 0) + e ∈ D'.r.U; rwa [zero_add]
    have e2 := p1b4_scDeriv_transl hU hU' hUs he hk.isSc1 hk'.isSc1 hx
    rw [zero_add] at e2
    exact p1bg_kerEquiv_congr e1 rfl e2 hker
  · -- Propositions 4.7, 4.23, 4.25
    have h47' : Prop_4_7 ((fun v => v + e) ⁻¹' D'.r.U) fun v => g (v + e) :=
      p1b4_prop_4_7_transl hU' he (h47.of_subset D'.r.isScDomain hUN)
    have hest' := hest.mono hU' hUN
    have hAs : A ≤ (parDom V W).smooth := ((parDom V W).proposition_1_1_7_iff A).1 hAH.1
    have h423 := hest'.prop_4_23 hU' hAH hAs h47'.1
    have h425 := hest'.prop_4_25 hU' h47'.1
    have hx : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet ((fun v => v + e) ⁻¹' D'.r.U) 1 := by
      rw [ScBanach.mem_lvlSet, map_zero]; change (0 : (parDom V W) 0) + e ∈ D'.r.U; rwa [zero_add]
    obtain ⟨s⟩ := h423.1.1 0 hx (parDom V W).zero_mem_smoothLvl_one
    have := s.finite_K
    obtain ⟨B, X, hBX, hB, hAB, hXH, hKB⟩ := hsp s.K
      (((parDom V W).proposition_1_1_7_iff s.K).1 s.splitE.1)
    refine ⟨A, H, h47', h423, h425, hAH, inferInstance, B, X, hBX, hB, hAB, hXH, fun p hp => hKB ?_⟩
    have hp' : derivOpAt h47'.1 hx (parDom V W).zero_mem_smoothLvl_one 0 p = 0 := by
      rw [derivOpAt_zero]; exact hp
    rw [s.ker_eq]; exact hp'

include hO heO hgs h47 hfix hker hN heN hNU hAH hest hsp in
/-- **Proposition 4.8 at a smooth point `e` of the base**: the chart data for the section
`u ↦ (u, g(u))` of the bundle over an open subset `O' = O ∩ G`. -/
theorem chartProps_of_filledEstimates {O' : Set ((parDom V W) 0)}
    (hO' : IsScRetract (parDom V W) (univ ×ˢ univ) O') (o₀' : O') (D' : P1BgBase O' Φ)
    {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hE : O' = O ∩ G)
    (hgK : ∀ x ∈ O', Φ.P x.1 0 (g x) = g x) (heO' : e ∈ O') :
    ChartProps (B := p1bgBundle hO' o₀' D') (p1bgSec hgK) (ULift.up ⟨e, heO'⟩) := by
  have heG : e ∈ G := (hE ▸ heO' : e ∈ O ∩ G).2
  have hE' : O ∩ (N ∩ G) = O' ∩ N := by rw [hE]; ext x; simp only [mem_inter_iff]; tauto
  have hO₁ : IsScRetract (parDom V W) (univ ×ˢ univ) (O ∩ (N ∩ G)) :=
    proposition_2_3_1_one hO (hN.inter hG)
  have heO₁ : e ∈ O ∩ (N ∩ G) := ⟨heO, heN, heG⟩
  have hgK₁ : ∀ x ∈ O ∩ (N ∩ G), Φ.P x.1 0 (g x) = g x := fun x hx =>
    hgK x (by rw [hE' ] at hx; exact hx.1)
  have hpt := p1BgPoint_of_filledEstimates D hgs heO he hfix hker heN hNU h47 hAH hest hsp
    (hN.inter hG) ⟨heN, heG⟩ inter_subset_left
  exact chartProps_of_subset hO' o₀' D' hO₁ ⟨e, heO₁⟩ (D.interOpen (hN.inter hG)) hN hE' hgK hgK₁
    heO' heO₁ (chartProps_of_point hO₁ ⟨e, heO₁⟩ _ hgK₁
      (hgs.of_subset (D.interOpen (hN.inter hG)).r.isScDomain fun _ hy => hy.1.1) heO₁ he hpt)

end Main

end GWMemoir.General
