import GWMemoir.P1Hw2

/-!
# The lift with three points on the ghost sphere for families of twists

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Lemma 3.15 and Proposition 3.39 (pp. 73, 94).

The source is a family `s ↦ (a(s), x(s))` of gluing parameters and sections over the two spheres
with the twist `T(l(s))` and the ghost marks `w(s)`; the target is a second atlas with the twist
`T'(K)` and the ghost marks `m(K)`, where `K = K(s)` is the modulus of the target.

* `P1hwTw.comp_on`: change of the parameter of a family of twists by a map which is smooth on an
  open set;
* `P1hwTgt`: the smooth data `(P, K, X)` of a lift; `P1hwLift`: a lift with all its relations;
* **`p1hw_lift_full`**: the lift near `s₀`, `a(s₀) = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength)
open GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

variable {Q R : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R]
  [NormedSpace ℝ R]

/-- Change of the parameter by a map which is smooth on an open set. -/
theorem P1hwTw.comp_on {T : Q → P1hdTw twoSpheres} {Λ : Set Q} {ρ : ℝ} (h : P1hwTw T Λ ρ)
    {φ : R → Q} {O : Set R} (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) :
    P1hwTw (fun κ => T (φ κ)) (O ∩ φ ⁻¹' Λ) ρ := by
  have hm : ∀ (κ : R), κ ∈ O → ∀ (y : S2),
      ContMDiffAt (𝓘(ℝ, R).prod 𝓘(ℝ, E2)) (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) ∞
      (fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) := fun κ hκ y =>
    (ContMDiffAt.comp (I' := 𝓘(ℝ, R)) (g := φ) (f := fun q : R × S2 => q.1) (κ, y)
      (hφ.contDiffAt (hO.mem_nhds hκ)).contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd
  exact
    { isOpen := hφ.continuousOn.isOpen_inter_preimage hO h.isOpen
      main_smooth := fun κ hκ y => ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2))
        (g := fun q : Q × S2 => (T q.1).c (Sum.inl q.2 : S22))
        (f := fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) (h.main_smooth _ hκ.2 y)
        (hm κ hκ.1 y)
      ghost_smooth := fun κ hκ y => ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2))
        (g := fun q : Q × S2 => (T q.1).c (Sum.inr q.2 : S22))
        (f := fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) (h.ghost_smooth _ hκ.2 y)
        (hm κ hκ.1 y)
      flat := fun κ hκ => h.flat _ hκ.2
      node := let ⟨c₀, h⟩ := h.node; ⟨c₀, fun κ hκ => h _ hκ.2⟩ }

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EA" => p1NEuSc hA δ h0 hmono hD
local notation "EB" => p1NEuSc hB δ h0 hmono hDB
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- **The smooth data of a lift near `s₀`**: the parameters `P(s) = (a′, v)`, the modulus `K(s)` of
the target and the section `X(s)`. -/
structure P1hwTgt (N₂ : Set (EB 0)) {S : ScBanach} (s₀ : S 0) (x₀' : EB 0) (K₀ : ℂ)
    (V : Set (S 0)) (P : S 0 → ℂ × P1tcW) (K : S 0 → ℂ) (X : S 0 → EB 0) : Prop where
  isOpen : IsOpen V
  mem : s₀ ∈ V
  par_smooth : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V P
  K_smooth : IsScSmooth (F := ScBanach.const ℂ) V K
  smooth : IsScSmooth V X
  par_base : (P s₀).1 = 0
  K_base : K s₀ = K₀
  base : X s₀ = x₀'
  fst_lt : ∀ s ∈ V, ‖(P s).1‖ < saA1 hGC
  snd_mem : ∀ s ∈ V, X s ∈ N₂
  proj : ∀ s ∈ V, p1NProj hB δ h0 hmono hDB hGC hσD hβ (P s).1 (X s) = X s
  /-- The sections vanish at `inl e₀`. -/
  eta_zero : ∀ s ∈ V, ηB (X s) (Sum.inl (pt 0)) = 0

/-- **A lift near `s₀` with its relations**, for the twists `T(l(s))` and `T'(K(s))`. -/
structure P1hwLift (m : ℂ → Fin 3 → ℂ) (T : Q → P1hdTw twoSpheres) (T' : ℂ → P1hdTw twoSpheres)
    (Λ' : Set ℂ) (N₂ : Set (EB 0)) {S : ScBanach} (a : S 0 → ℂ) (l : S 0 → Q) (x : S 0 → EA 0)
    (w : S 0 → Fin 3 → ℂ) (s₀ : S 0) (x₀' : EB 0) (K₀ : ℂ) (V : Set (S 0))
    (P : S 0 → ℂ × P1tcW) (K : S 0 → ℂ) (X : S 0 → EB 0) : Prop
    extends P1hwTgt hB hDB hGC hσD hβ N₂ s₀ x₀' K₀ V P K X where
  K_mem : ∀ s ∈ V, K s ∈ Λ'
  zero_iff : ∀ s ∈ V, a s = 0 ↔ (P s).1 = 0
  /-- The images of the marked points of the ghost sphere. -/
  marks : ∀ s ∈ V, ∀ i, p1tcC (P s) (p1ttU (m (K s) i)) = p1ttU (w s i)
  /-- The relations over `a = 0`. -/
  rel_zero_main : ∀ s ∈ V, a s = 0 → ∀ y, p1hfMap0 (T' (K s)) (ηB (X s)) (Sum.inl y) =
    p1hfMap0 (T (l s)) (ηA (x s)) (Sum.inl (p1tcD (P s) y))
  rel_zero_ghost : ∀ s ∈ V, a s = 0 → ∀ y, p1hfMap0 (T' (K s)) (ηB (X s)) (Sum.inr y) =
    p1hfMap0 (T (l s)) (ηA (x s)) (Sum.inr (p1tcC (P s) y))
  /-- The relation of the glued maps over `a ≠ 0`. -/
  rel_ne : ∀ s ∈ V, a s ≠ 0 → ∀ y,
    p1hfGl (T' (K s)) β (P s).1 (p1NPre p1NLoc (ηB (X s))) y =
      p1hfGl (T (l s)) β (a s) (p1NPre p1NLoc (ηA (x s))) (p1tcD (P s) y)
  /-- The two domain maps correspond through the gluing identifications. -/
  conj : ∀ s ∈ V, a s ≠ 0 → ∀ y, p1tcD (P s) (p1ng1Inv (nodeSa_c (P s).1) y) =
    p1ng1Inv (nodeSa_c (a s)) (p1tcC (P s) y)

/-- **A lift gives isomorphisms**: if the objects `α(s)`, `α'(s)` have the normal forms of the
source and of the target of the lift, they are isomorphic. -/
theorem P1hwLift.iso {m : ℂ → Fin 3 → ℂ} {T : Q → P1hdTw twoSpheres} {T' : ℂ → P1hdTw twoSpheres}
    {Λ' : Set ℂ} {N₂ : Set (EB 0)} {S : ScBanach} {a : S 0 → ℂ} {l : S 0 → Q} {x : S 0 → EA 0}
    {w : S 0 → Fin 3 → ℂ} {s₀ : S 0} {x₀' : EB 0} {K₀ : ℂ} {V : Set (S 0)}
    {P : S 0 → ℂ × P1tcW} {K : S 0 → ℂ} {X : S 0 → EB 0}
    (L : P1hwLift hA hD hB hDB hGC hσD hβ m T T' Λ' N₂ a l x w s₀ x₀' K₀ V P K X) {s : S 0}
    (hs : s ∈ V) {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (H : P1hwNF (p1hfMap0 (T (l s)) (ηA (x s)))
      (p1hfGl (T (l s)) β (a s) (p1NPre p1NLoc (ηA (x s)))) (a s) (w s) α)
    (H' : P1hwNF (p1hfMap0 (T' (K s)) (ηB (X s)))
      (p1hfGl (T' (K s)) β (P s).1 (p1NPre p1NLoc (ηB (X s)))) (P s).1 (m (K s)) α') :
    Nonempty (α.Iso α') := by
  refine p1hw_iso_of_rel H H' (L.zero_iff s hs)
    (e := p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (f := p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))
    (fun i => L.marks s hs i) (fun h => ?_) fun h => ⟨L.rel_ne s hs h, L.conj s hs h⟩
  have hP := (L.zero_iff s hs).1 h
  refine ⟨p1tt_cf_zero_at hP, ?_, L.rel_zero_main s hs h, L.rel_zero_ghost s hs h⟩
  rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hP

variable [FiniteDimensional ℝ Q]

set_option maxHeartbeats 1600000 in
-- the assembly collects the parameters, the lift, the projection and the relations
include hGA hs1 hsB hδ0 hδ hW in
/-- **The lift near `s₀`, `a(s₀) = 0`**, for two families of twists and the target marks `m(K)`.
The twists of the two families on the main sphere are `Cm`, `Cm'`, and do not depend on the
parameter. -/
theorem p1hw_lift_full {m : ℂ → Fin 3 → ℂ} (hm : P1tcMk m) {T : Q → P1hdTw twoSpheres}
    {T' : ℂ → P1hdTw twoSpheres} {Λ : Set Q} {Λ' : Set ℂ} {ρ ρ' : ℝ} (HT : P1hwTw T Λ ρ)
    (HT' : P1hwTw T' Λ' ρ') {Cm Cm' : S2 → p1Conf3}
    (hCm : ∀ κ ∈ Λ, ∀ y : S2, (T κ).c (Sum.inl y) = Cm y)
    (hCm' : ∀ κ ∈ Λ', ∀ y : S2, (T' κ).c (Sum.inl y) = Cm' y) {S : ScBanach}
    {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {l : S 0 → Q} (hls : IsScSmooth (F := ScBanach.const Q) Us l) (hlΛ : ∀ s ∈ Us, l s ∈ Λ)
    {x : S 0 → EA 0} (hxs : IsScSmooth Us x)
    {w : S 0 → Fin 3 → ℂ} (hws : IsScSmooth (F := ScBanach.const (Fin 3 → ℂ)) Us w)
    {W₀ W₁ : S 0 → ℂ} (hW₀ : IsScSmooth (F := ScBanach.const ℂ) Us W₀)
    (hW₁ : IsScSmooth (F := ScBanach.const ℂ) Us W₁)
    (hv0 : ∀ s ∈ Us, p1hk1U hA δ h0 hmono hD Cm (x s) (p1ttU (W₀ s)) = p1Mob (Cm' (pt 0)) (pt 0))
    (hv1 : ∀ s ∈ Us, p1hk1U hA δ h0 hmono hD Cm (x s) (p1ttU (W₁ s)) = p1Mob (Cm' (pt 1)) (pt 1))
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (ha₀ : a s₀ = 0) {x₀' : EB 0} {e f : p1Conf3}
    {K₀ : ℂ} (hK₀ : K₀ ≠ 0) (hKΛ : K₀ ∈ Λ')
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hrel : ∀ y, p1hfMap0 (T' K₀) (ηB x₀') (Sum.inl y) =
      p1hfMap0 (T (l s₀)) (ηA (x s₀)) (Sum.inl (p1Mob e y)))
    (hrelg : ∀ y, p1hfMap0 (T' K₀) (ηB x₀') (Sum.inr y) =
      p1hfMap0 (T (l s₀)) (ηA (x s₀)) (Sum.inr (p1Mob f y)))
    (he0 : p1ttU (W₀ s₀) = p1Mob e (pt 0)) (he1 : p1ttU (W₁ s₀) = p1Mob e (pt 1))
    (hf : ∀ i, p1Mob f (p1ttU (m K₀ i)) = p1ttU (w s₀ i))
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set (EB 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hr₀' : x₀' ∈ N₂) :
    ∃ V P K X, V ⊆ Us ∧
      P1hwLift hA hD hB hDB hGC hσD hβ m T T' Λ' N₂ a l x w s₀ x₀' K₀ V P K X := by
  have hUsd := p1nsi_isScDomain hUs
  have h02 : (pt 0 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  -- the source data and the parameters
  obtain ⟨α, β', hα, hfa⟩ := p1tc1_affine hf2
  set z : S 0 → P1tcZ := fun s => (a s, (W₀ s, W₁ s), w s) with hz
  have hzs : IsScSmooth (F := ScBanach.const P1tcZ) Us z :=
    has.scPair hUsd ((hW₀.scPair hUsd hW₁).scPair hUsd hws)
  have hzc : ContinuousOn z Us := hzs.isSc1.isSc0.continuousOn_base
  have hWne : W₀ s₀ ≠ W₁ s₀ := fun h => by
    have h' : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [← he0, ← he1, h]
    exact absurd (pt_injective (p1Mob_injective e h')) (by decide)
  obtain ⟨N, F, κ, hN, hzN, hF, hκ, hF0, hκ0, hC0, H⟩ := hm (z s₀) K₀ α β' ha₀ hWne hK₀ hα
    fun i => p1ttU_injective ((hf i).symm.trans (hfa _))
  set N' : Set P1tcZ := N ∩ κ ⁻¹' Λ' with hN'
  have hN'o : IsOpen N' := hκ.continuousOn.isOpen_inter_preimage hN HT'.isOpen
  set U' : Set (S 0) := Us ∩ z ⁻¹' N' with hU'
  have hU'o : IsOpen U' := hzc.isOpen_inter_preimage hUs hN'o
  have hU'd := p1nsi_isScDomain hU'o
  have hU'U : U' ⊆ Us := inter_subset_left
  have hs₀' : s₀ ∈ U' := ⟨hs₀, hzN, (congrArg (· ∈ Λ') hκ0).mpr hKΛ⟩
  have hNd : IsScDomain (ScBanach.const P1tcZ) N := p1nsi_isScDomain hN
  have hPs : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) U' fun s => F (z s) :=
    (IsScSmooth.of_contDiffOn_finiteDimensional hNd hF).comp hU'd hNd
      (hzs.of_subset hU'd hU'U) fun s hs => hs.2.1
  have hKs : IsScSmooth (F := ScBanach.const ℂ) U' fun s => κ (z s) :=
    (IsScSmooth.of_contDiffOn_finiteDimensional hNd hκ).comp hU'd hNd
      (hzs.of_subset hU'd hU'U) fun s hs => hs.2.1
  set P : S 0 → ℂ × P1tcW := fun s => F (z s) with hP
  have hP1 : (P s₀).1 = 0 := congrArg Prod.fst hF0
  -- the domain maps at the base point
  have hDb : p1tcD (P s₀) = p1Mob e := by
    refine p1tt_mob_ext fun i => ?_
    obtain ⟨-, -, -, -, g5, g6, -⟩ := H (z s₀) hzN
    fin_cases i
    · exact g5.trans he0
    · exact g6.trans he1
    · exact (p1tt_cf_zero_at hP1).trans he2.symm
  have hCb : p1tcC (P s₀) = p1Mob f := by
    refine p1tt_mob_ext fun i => ?_
    fin_cases i
    · change p1tcC (P s₀) (pt 0) = p1Mob f (pt 0)
      rw [← p1ttU_one]; exact (hC0 1).trans (hfa 1).symm
    · change p1tcC (P s₀) (pt 1) = p1Mob f (pt 1)
      rw [← p1ttU_negI]; exact (hC0 _).trans (hfa _).symm
    · change p1tcC (P s₀) (pt 2) = p1Mob f (pt 2)
      rw [hf2, p1tcC, p1tc1_cg_eq]
      exact p1tt_cf_zero_at hP1
  have hP0 : P s₀ = ((0 : ℂ), (P s₀).2) := hF0
  -- the families over the product
  have HΛo : IsOpen (Λ ×ˢ Λ') := HT.isOpen.prod HT'.isOpen
  have J1 : P1hwTw (fun q : Q × ℂ => T q.1) (Λ ×ˢ Λ') ρ := by
    by_cases hne : Λ.Nonempty
    · obtain ⟨κ₁, hκ₁⟩ := hne
      exact (HT.comp (R := Q × ℂ) (φ := Prod.fst) contDiff_fst).mono HΛo (fun q hq => hq.1)
        (HT.flat _ hκ₁).pos le_rfl
    · exact absurd ⟨_, hlΛ _ hs₀⟩ hne
  have J2 : P1hwTw (fun q : Q × ℂ => T' q.2) (Λ ×ˢ Λ') ρ' :=
    (HT'.comp (R := Q × ℂ) (φ := Prod.snd) contDiff_snd).mono HΛo (fun q hq => hq.2)
      (HT'.flat _ hKΛ).pos le_rfl
  have hLs : IsScSmooth (F := ScBanach.const (Q × ℂ)) U' fun s => (l s, κ (z s)) :=
    (hls.of_subset hU'd hU'U).scPair hU'd hKs
  obtain ⟨V, hVo, h0V, hVU, X, hX, hX0, -, hV⟩ := p1hw_lift_hf hA hD hGA hs1 hB hDB hGC hσD
    hsB hδ0 hδ hW hβ J1 J2 (p1tc1_coef (P s₀).2) hU'o (has.of_subset hU'd hU'U)
    (hxs.of_subset hU'd hU'U) hPs (l := fun s => (l s, κ (z s))) hLs
    (fun s hs => ⟨hlΛ s hs.1, hs.2.2⟩)
    (fun s hs => (H (z s) hs.2.1).1) (fun s hs => (H (z s) hs.2.1).2.1)
    hs₀' hP0
    (fun s hs => by
      rw [show p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (pt 1) = p1ttU (W₁ s) from
        (H (z s) hs.2.1).2.2.2.2.2.1]
      change p1Mob ((T (l s)).c (Sum.inl (p1ttU (W₁ s)))) _ =
        p1Mob ((T' (κ (z s))).c (Sum.inl (pt 1))) _
      rw [hCm _ (hlΛ s hs.1), hCm' _ hs.2.2]
      exact hv1 s hs.1)
    (fun s hs => hadm₁ s hs.1) hN₂o hadm₂ hr₀'
    (fun y => by
      have h := hrel y
      rw [← hκ0, ← hDb, hP0] at h
      exact h)
    (fun y => by
      have h := hrelg y
      rw [← hκ0, ← hCb, hP0] at h
      exact h) (saA1_pos hGC)
  have hVd := p1nsi_isScDomain hVo
  have hVUs : V ⊆ Us := hVU.trans hU'U
  have hPV : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V P := hPs.of_subset hVd hVU
  have hP1s : IsScSmooth (F := ScBanach.const ℂ) V fun s => (P s).1 := by
    have h1 : IsScSmooth (E := ScBanach.const (ℂ × P1tcW)) (F := ScBanach.const ℂ) univ
        (fun κ : ℂ × P1tcW => κ.1) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_fst.contDiffOn
    exact h1.comp hVd (isScDomain_univ _) hPV (mapsTo_univ _ _)
  have hlt : ∀ s ∈ V, ‖(P s).1‖ < saA1 hGC := fun s hs => (hV s hs).2.1
  set X' : S 0 → EB 0 := fun s => p1NProj hB δ h0 hmono hDB hGC hσD hβ (P s).1 (X s) with hX'
  have hX's : IsScSmooth V X' := p1ng1_proj_comp hB hDB hGC hσD hδ0 hβ hVd hP1s hX hlt
  have hX'c : ContinuousOn X' V := hX's.isSc1.isSc0.continuousOn_base
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hB δ h0 hmono hDB hGC hσD hβ _
  -- the points far from the node
  obtain ⟨b, hb, hbn⟩ := p1hf_far_nhds (p1ttU_ne (W₀ s₀))
  obtain ⟨b', hb', hbn'⟩ := p1hf_far_nhds h02
  obtain ⟨O, hOb, hOo, hOm⟩ := _root_.mem_nhds_iff.1 hbn
  have hρ0 : 0 < ρ := (HT.flat _ (hlΛ _ hs₀)).pos
  have hρ0' : 0 < ρ' := (HT'.flat _ hKΛ).pos
  have hT1 : ∀ κ ∈ Λ, P1hfFlat (T κ) (min ρ b) := fun κ hκ =>
    (HT.flat κ hκ).mono (lt_min hρ0 hb) (min_le_left _ _)
  have hT1' : ∀ κ ∈ Λ', P1hfFlat (T' κ) (min ρ' b') := fun κ hκ =>
    (HT'.flat κ hκ).mono (lt_min hρ0' hb') (min_le_left _ _)
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin (lt_min hρ0 hb)
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hρ0' hb')
  have hdc : ContinuousOn (fun s => p1ttU (W₀ s)) V :=
    contMDiff_p1ttU.continuous.comp_continuousOn
      (hW₀.isSc1.isSc0.continuousOn_base.mono hVUs)
  have hac : ContinuousOn (fun s => ‖a s‖) V :=
    (has.isSc1.isSc0.continuousOn_base.mono hVUs).norm
  have hPc : ContinuousOn (fun s => ‖(P s).1‖) V := hP1s.isSc1.isSc0.continuousOn_base.norm
  set V' : Set (S 0) := ((V ∩ X' ⁻¹' N₂) ∩ (V ∩ (fun s => p1ttU (W₀ s)) ⁻¹' O)) ∩
      ((V ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) ∩ (V ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio e₂)) with hV'
  have hV'o : IsOpen V' := ((hX'c.isOpen_inter_preimage hVo hN₂o).inter
    (hdc.isOpen_inter_preimage hVo hOo)).inter
      ((hac.isOpen_inter_preimage hVo isOpen_Iio).inter (hPc.isOpen_inter_preimage hVo isOpen_Iio))
  have hX'0 : X' s₀ = x₀' := (hX'z s₀ hP1).trans hX0
  have h0V' : s₀ ∈ V' := by
    refine ⟨⟨⟨h0V, ?_⟩, h0V, hOm⟩, ⟨h0V, ?_⟩, h0V, ?_⟩
    · change X' s₀ ∈ N₂; rw [hX'0]; exact hr₀'
    · change ‖a s₀‖ < e₁; rw [ha₀, norm_zero]; exact he₁
    · change ‖(P s₀).1‖ < e₂; rw [hP1, norm_zero]; exact he₂
  have hsub : V' ⊆ V := fun s hs => hs.1.1.1
  have hV'd := p1nsi_isScDomain hV'o
  have hH : ∀ s ∈ V', z s ∈ N := fun s hs => (hVU (hsub hs)).2.1
  have hKm : ∀ s ∈ V', κ (z s) ∈ Λ' := fun s hs => (hVU (hsub hs)).2.2
  have hz' : ∀ s ∈ V', a s = 0 ↔ (P s).1 = 0 := fun s hs => (H (z s) (hH s hs)).2.1
  have hzero : ∀ s ∈ V', a s = 0 → ∀ y,
      p1hfMap0 (T' (κ (z s))) (ηB (X' s)) (Sum.inl y) =
        p1hfMap0 (T (l s)) (ηA (x s)) (Sum.inl (p1tcD (P s) y)) ∧
      p1hfMap0 (T' (κ (z s))) (ηB (X' s)) (Sum.inr y) =
        p1hfMap0 (T (l s)) (ηA (x s)) (Sum.inr (p1tcC (P s) y)) := fun s hs h y => by
    rw [hX'z s ((hz' s hs).1 h)]
    exact (hV s (hsub hs)).2.2.2.2.1 h y
  have hne : ∀ s ∈ V', a s ≠ 0 → ∀ y,
      p1hfGl (T' (κ (z s))) β (P s).1 (p1NPre p1NLoc (ηB (X' s))) y =
        p1hfGl (T (l s)) β (a s) (p1NPre p1NLoc (ηA (x s))) (p1tcD (P s) y) :=
    fun s hs h y => by
      obtain ⟨ζ, hζ⟩ := hadm₂ _ (hV s (hsub hs)).1
      obtain ⟨ζ', hζ'⟩ := hadm₂ _ hs.1.1.2
      refine Eq.trans ?_ (((hV s (hsub hs)).2.2.2.2.2 h).1 y)
      exact congrArg (p1Mob (p1hfC (T' (κ (z s))) (P s).1 y)) (p1inw_gl_proj hB δ h0 hmono hDB hGC
        hσD hβ hsB (fun e => h ((hz' s hs).2 e)) (hlt s (hsub hs)) (X s) hζ hζ' y)
  refine ⟨V', P, fun s => κ (z s), X', hsub.trans hVUs, ?_⟩
  exact
    { isOpen := hV'o
      mem := h0V'
      par_smooth := hPs.of_subset hV'd (hsub.trans hVU)
      K_smooth := hKs.of_subset hV'd (hsub.trans hVU)
      smooth := hX's.of_subset hV'd hsub
      par_base := hP1
      K_base := hκ0
      base := hX'0
      fst_lt := fun s hs => hlt s (hsub hs)
      snd_mem := fun s hs => hs.1.1.2
      proj := fun s hs => congrArg (fun L => L (X s))
        (p1NProj_idem hB δ h0 hmono hDB hGC hσD hβ (hlt s (hsub hs)))
      K_mem := hKm
      zero_iff := hz'
      eta_zero := fun s hs => by
        have hD0 : p1tcD (P s) (pt 0) = p1ttU (W₀ s) := (H (z s) (hH s hs)).2.2.2.2.1
        have hlΛs := hlΛ s (hVUs (hsub hs))
        have hval : p1hfMap0 (T (l s)) (ηA (x s)) (Sum.inl (p1ttU (W₀ s))) =
            p1Mob ((T' (κ (z s))).c (Sum.inl (pt 0))) (pt 0) := by
          rw [hCm' _ (hKm s hs), ← hv0 s (hVUs (hsub hs)), p1hk1U, ← hCm _ hlΛs]; rfl
        have key : p1hfMap0 (T' (κ (z s))) (ηB (X' s)) (Sum.inl (pt 0)) =
            p1Mob ((T' (κ (z s))).c (Sum.inl (pt 0))) (pt 0) := by
          by_cases ha : a s = 0
          · have h := (hzero s hs ha (pt 0)).1
            rw [hD0] at h
            exact h.trans hval
          · have ha' : (P s).1 ≠ 0 := fun h => ha ((hz' s hs).2 h)
            have h := hne s hs ha (pt 0)
            rw [hD0, p1hu_gl_far (hT1 _ hlΛs) hβ (E₁ _ ha hs.2.1.2) _
                ((hOb hs.1.2.2).mono (min_le_right _ _)),
              p1hu_gl_far (hT1' _ (hKm s hs)) hβ (E₂ _ ha' hs.2.2.2) _
                (hbn'.self_of_nhds.mono (min_le_right _ _))] at h
            exact h.trans hval
        exact p1tt_eta_zero_of (p1Mob_injective _ key)
      marks := fun s hs => (H (z s) (hH s hs)).2.2.2.2.2.2
      rel_zero_main := fun s hs h y => (hzero s hs h y).1
      rel_zero_ghost := fun s hs h y => (hzero s hs h y).2
      rel_ne := hne
      conj := fun s hs h => ((hV s (hsub hs)).2.2.2.2.2 h).2 }

end Lift

end GWMemoir
