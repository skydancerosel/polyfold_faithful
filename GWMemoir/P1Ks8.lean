import GWMemoir.P1Ks7

/-!
# The charts with one node through a diffeomorphism of the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Lemmas
3.14–3.17, for the maps `ψ ∘ u`, `ψ` a diffeomorphism of `S²`.

* `p1ks_hf`: the relation of the glued maps through `ψ` from the relations on the two sides of the
  neck;
* **`p1ks_lift_hf`**, **`p1ks_liftN`**: near `a = 0` there are sc-smooth `a'(s)`, `X(s)` such that
  the twisted map of `(a', X)` is `ψ` of the twisted map of `(a, x)`, up to the domain maps;
* **`p1ks_isoLiftN`**: near an object with one node of a chart `N` there is an sc-smooth map `F`
  into the ambient space of a second chart `N'` with `obj'(F y) ≅ ψ ∘ obj(y)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The relation of the glued maps -/

section Rel

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The relation with the target maps on the two sides of the neck is the equality of the
twisted glued map of the target with `ψ` of that of the source.**  Here `D`, `D₂` are the domain
maps of the main and of the ghost sphere, conjugate through the gluing identifications,
`v = ⊕_a(…)`, `v' = ⊕_{a'}(…)` the untwisted glued maps, and the gluing parameters `a`, `a'` are
small with respect to the discs where the twists are constant. -/
theorem p1ks_hf (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {A A' : P1hdTw twoSpheres} {ρ ρ' r : ℝ}
    (hA : P1hfFlat A ρ)
    (hA' : P1hfFlat A' ρ') {a a' : ℂ} (h : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (h' : Real.exp (-Real.pi * glLength a') ≤ ρ') (hr : Real.exp (-Real.pi * glLength a') ≤ r)
    {D D₂ : S2 → S2}
    (hD : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → D y ≠ -pt 2 ∧ ‖nodeU_chart (D y)‖ ≤ ρ)
    (hD₂ : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → D₂ y ≠ -pt 2 ∧ ‖nodeU_chart (D₂ y)‖ ≤ ρ)
    (hc : ∀ y, D (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (D₂ y)) {v v' : S2 → S2}
    (h₁ : ∀ y, p1heSide β a' y →
      p1Mob (A'.c (Sum.inl y)) (v' y) = ψ (p1Mob (A.c (Sum.inl (D y))) (v (D y))))
    (h₂ : ∀ y, ¬ p1heSide β a' y → p1Mob (A'.c (Sum.inr (p1ng1Inv (nodeSa_c a') y))) (v' y) =
      ψ (p1Mob (A.c (Sum.inr (D₂ (p1ng1Inv (nodeSa_c a') y)))) (v (D y)))) (y : S2) :
    p1Mob (p1hfC A' a' y) (v' y) = ψ (p1Mob (p1hfC A a (D y)) (v (D y))) := by
  refine p1ks_cut hβ ψ hA hA' h h' (z' := D₂ (p1ng1Inv (nodeSa_c a') y)) ?_ (fun hs => ?_)
    (fun hs => ?_) (h₁ y) (h₂ y)
  · rw [← hc, p1he_inv_inv]
  · obtain ⟨z1, z2⟩ := p1he_side_disc hβ hr hs
    exact hD₂ _ z1 z2
  · obtain ⟨z1, z2⟩ := p1he_not_side_disc hβ hr hs
    exact hD _ z1 z2

end Rel

/-- **The derivative at the moved point**: if `U' = ψ ∘ U ∘ M_e` and `dU'(P)` is injective, then
`dU(M_e P)` is injective. -/
theorem p1ks_inj_comp (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {U U' : S2 → S2} {e : p1Conf3}
    {P Q : S2} (hPQ : p1Mob e P = Q)
    (hrel : ∀ y, U' y = ψ (U (p1Mob e y))) (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U' P)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U' P)) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U Q) := by
  have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.symm (U' P) :=
    (ψ.symm.contMDiff _).mdifferentiableAt (by simp)
  have e1 : (ψ : S2 → S2) ∘ (ψ.symm ∘ U') = U' := funext fun y => ψ.apply_symm_apply _
  have hd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψ.symm ∘ U') P := hs.comp P hd
  refine p1hk3_inj_comp (U' := ψ.symm ∘ U') hPQ (fun y => ?_) hd' ?_
  · change ψ.symm (U' y) = _
    rw [hrel, ψ.symm_apply_apply]
  · have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) P
      ((ψ.contMDiff ((ψ.symm ∘ U') P)).mdifferentiableAt (by simp)) hd'
    rw [e1] at h
    rw [h] at hinj
    exact Injective.of_comp (f := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ ((ψ.symm ∘ U') P)) hinj

/-! ## 2. The lift -/

section Map0

variable {Pa : Type} {T T' : P1hdTw twoSpheres} {cf : Pa → p1Conf3} {κ : Pa}
  {η η' : Section E2 twoSpheres} {y : S2} {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}

/-- The relation over `a = 0` on the main sphere, with the target map `p1ksG`. -/
lemma p1ks_map0_inl : p1NPre p1NLoc η' (Sum.inl y) = p1ksG ψ (fun y => T.c (Sum.inl y))
      (fun y => T'.c (Sum.inl y)) cf κ y (p1NPre p1NLoc η (Sum.inl (p1Mob (cf κ) y))) ↔
    p1hfMap0 T' η' (Sum.inl y) = ψ (p1hfMap0 T η (Sum.inl (p1Mob (cf κ) y))) := p1ksG_iff

/-- The relation over `a = 0` on the ghost sphere, with the target map `p1ksG`. -/
lemma p1ks_map0_inr : p1NPre p1NLoc η' (Sum.inr y) = p1ksG ψ (fun y => T.c (Sum.inr y))
      (fun y => T'.c (Sum.inr y)) cf κ y (p1NPre p1NLoc η (Sum.inr (p1Mob (cf κ) y))) ↔
    p1hfMap0 T' η' (Sum.inr y) = ψ (p1hfMap0 T η (Sum.inr (p1Mob (cf κ) y))) := p1ksG_iff

/-- The condition at the point `e₁` of the main sphere, with the target map `p1ksG`. -/
lemma p1ks_map0_pt : p1ksG ψ (fun y => T.c (Sum.inl y)) (fun y => T'.c (Sum.inl y)) cf κ y
      (p1NPre p1NLoc η (Sum.inl (p1Mob (cf κ) y))) = y ↔
    ψ (p1hfMap0 T η (Sum.inl (p1Mob (cf κ) y))) = p1Mob (T'.c (Sum.inl y)) y :=
  eq_comm.trans (p1ksG_iff.trans eq_comm)

end Map0

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 1000000 in
-- the hypotheses of the lift for target maps depending on the point are collected
include hGA hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The lift near `a = 0` of `x ↦ ψ ∘ u_x` between two twisted nodal charts**, with the twists `T`
(source) and `T'` (target), and general neck coefficients.  The new section `X(s)` and the gluing
parameter `(P s).1` give the image under `ψ` of the twisted map of `x(s)`, `a(s)`, up to the domain
maps. -/
theorem p1ks_lift_hf (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (T T' : P1hdTw twoSpheres)
    {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
    (HC : P1tc1Coef w₀ bf k1 k2 dp dm M Vw)
    {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {P : S 0 → ℂ × W} (hPs : IsScSmooth (F := ScBanach.const (ℂ × W)) Us P)
    (hPb : ∀ s ∈ Us, bf (P s) = a s) (hPz : ∀ s ∈ Us, a s = 0 ↔ (P s).1 = 0)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (hP₀ : P s₀ = ((0 : ℂ), w₀))
    (hpt : ∀ s ∈ Us, ψ (p1hfMap0 T (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) (pt 1)))) =
      p1Mob (T'.c (Sum.inl (pt 1))) (pt 1))
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hr₀' : x₀' ∈ N₂)
    (hrel : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inl y) =
      ψ (p1hfMap0 T (ηA (x s₀)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) y))))
    (hrelg : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inr y) =
      ψ (p1hfMap0 T (ηA (x s₀)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) y))))
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∧
      ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf k1 k2 dp dm M Vw P V ∧
        ∀ s ∈ V, X s ∈ N₂ ∧ ‖(P s).1‖ < η₀ ∧ P s ∈ p1ttLa k1 k2 ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1 ∧
          (a s = 0 → ∀ y, p1hfMap0 T' (ηB (X s)) (Sum.inl y) =
              ψ (p1hfMap0 T (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
            p1hfMap0 T' (ηB (X s)) (Sum.inr y) =
              ψ (p1hfMap0 T (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y)))) ∧
          (a s ≠ 0 →
            (∀ y, p1hfGl T' β (P s).1 (p1NPre p1NLoc (ηB (X s))) y =
              ψ (p1hfGl T β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
            ∀ y, p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) y) =
              p1ng1Inv (nodeSa_c (a s)) (p1Mob (p1ttCg k1 k2 dm (P s)) y)) := by
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  have hκ : ((0 : ℂ), w₀) ∈ p1ttLa k1 k2 := p1ttLa_zero rfl
  have f2 : p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) (pt 2) = pt 2 := p1tt_cf_zero_at rfl
  have g2 : p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at rfl
  -- the target maps
  obtain ⟨c₀, hc₀⟩ := T.const _ p1hf_node_mem
  obtain ⟨c₀', hc₀'⟩ := T'.const _ p1hf_node_mem
  obtain ⟨Λ', hΛ', hκ', HG⟩ := p1ks_near ψ (p1hf_smooth_inl T) (p1hf_smooth_inr T)
    (p1hf_smooth_inl T') (p1hf_smooth_inr T')
    (continuous_inl.continuousAt.eventually (hc₀ _ (Sym2.mem_mk_left _ _)))
    (continuous_inr.continuousAt.eventually (hc₀ _ (Sym2.mem_mk_right _ _)))
    (continuous_inl.continuousAt.eventually (hc₀' _ (Sym2.mem_mk_left _ _)))
    (continuous_inr.continuousAt.eventually (hc₀' _ (Sym2.mem_mk_right _ _)))
    hΛo hcf hcg hκ f2 g2
  -- the discs
  obtain ⟨ρ, hT⟩ := p1hf_exists_flat T
  obtain ⟨ρ', hT'⟩ := p1hf_exists_flat T'
  obtain ⟨N₁, hN₁, h₁, r₁, hr₁, H₁⟩ := p1he_exists_radius (hcf _ hκ) f2 hT.pos
  obtain ⟨N₃, hN₃, h₃, r₂, hr₂, H₂⟩ := p1he_exists_radius (hcg _ hκ) g2 hT.pos
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hT.pos
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hT'.pos (lt_min hr₁ hr₂))
  -- the smaller domain
  have hac : ContinuousOn (fun s => ‖a s‖) Us := has.isSc1.isSc0.continuousOn_base.norm
  have hPc : ContinuousOn P Us := hPs.isSc1.isSc0.continuousOn_base
  have ha₀ : a s₀ = 0 := (hPz s₀ hs₀).2 (by rw [hP₀])
  set U : Set (S 0) := (Us ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) ∩ (Us ∩ P ⁻¹' (N₁ ∩ N₃)) with hU
  have hUo : IsOpen U := (hac.isOpen_inter_preimage hUs isOpen_Iio).inter
    (hPc.isOpen_inter_preimage hUs (hN₁.inter hN₃))
  have hUU : U ⊆ Us := fun s hs => hs.1.1
  have hUd := p1nsi_isScDomain hUo
  have hs₀' : s₀ ∈ U := by
    refine ⟨⟨hs₀, ?_⟩, hs₀, ?_⟩
    · change ‖a s₀‖ < e₁; rw [ha₀, norm_zero]; exact he₁
    · change P s₀ ∈ N₁ ∩ N₃; rw [hP₀]; exact ⟨h₁, h₃⟩
  have k2' := fun y => (p1ks_map0_inl (cf := p1ttCf k1 k2 dp) (κ := P s₀)).2 (by
    rw [hP₀]; exact hrel y)
  have k3' := fun y => (p1ks_map0_inr (cf := p1ttCg k1 k2 dm) (κ := P s₀)).2 (by
    rw [hP₀]; exact hrelg y)
  rw [hP₀] at k2' k3'
  have k4 : P s₀ ∈ Λ' := by rw [hP₀]; exact hκ'
  obtain ⟨V, hVo, h0V, hVU, X, hX, hX0, hneck, hV⟩ := p1he_lift_core hA hD hGA hs1 hB hDB hGC hσD
    hsB hδ0 hδ hW hβ HG HC hUo (has.of_subset hUd hUU) (hxs.of_subset hUd hUU)
    (hPs.of_subset hUd hUU) (l := P) (hPs.of_subset hUd hUU) (fun s hs => hPb s (hUU hs))
    (fun s hs => hPz s (hUU hs)) hs₀' hP₀ k4 (fun s hs => p1ks_map0_pt.2 (hpt s (hUU hs)))
    (fun s hs => hadm₁ s (hUU hs)) hN₂o
    hadm₂ hr₀' (fun y => (k2' y).trans (by rw [hP₀]))
    (fun y => (k3' y).trans (by rw [hP₀])) (lt_min hη₀ he₂)
  refine ⟨V, hVo, h0V, hVU.trans hUU, X, hX, hX0, hneck, fun s hs => ?_⟩
  obtain ⟨⟨b1, -⟩, b2, b3, b4, b5, b6⟩ := hV s hs
  refine ⟨b1, b2.trans_le (min_le_left _ _), b3, b4, fun h y => ?_, fun h => ?_⟩
  · exact ⟨p1ks_map0_inl.1 (b5 h y).1, p1ks_map0_inr.1 (b5 h y).2⟩
  · obtain ⟨c1, c2, c3⟩ := b6 h
    have hP : (P s).1 ≠ 0 := fun e => h ((hPz s (hUU (hVU hs))).2 e)
    have t1 := E₁ _ h (hVU hs).1.2
    have t2 := E₂ _ hP (b2.trans_le (min_le_right _ _))
    have q := (hVU hs).2.2
    have d1 := fun y hy => p1ksG_iff.1 (c1 y hy)
    have d2 := fun y hy => p1ksG_iff.1 (c2 y hy)
    refine ⟨fun y => ?_, c3⟩
    unfold p1hfGl
    exact p1ks_hf hβ ψ hT hT' t1 (t2.trans (min_le_left _ _)) (t2.trans (min_le_right _ _))
      (fun y hy hr => H₁ _ q.1 y hy (hr.trans (min_le_left _ _)))
      (fun y hy hr => H₂ _ q.2 y hy (hr.trans (min_le_right _ _))) c3 d1 d2 y

end Lift

/-! ## 3. The lift between two charts -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- **A lift near `s₀` of `x ↦ ψ ∘ u_x` between two twisted nodal charts.**  `a'(s) = (P s).1` is
the gluing parameter and `X(s)` the section of the second chart; `D(s)`, `C(s)` are the domain maps
of the main and of the ghost sphere. -/
structure P1ksLiftN (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (T T' : P1hdTw twoSpheres)
    (β : ℝ → ℝ) {S : ScBanach} (V : Set (S 0)) (s₀ : S 0)
    (a : S 0 → ℂ) (x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0) (f : p1Conf3)
    (x₀' : (p1NEuSc hB δ h0 hmono hDB) 0) (a' : S 0 → ℂ)
    (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0) (D C : S 0 → p1Conf3) : Prop where
  isOpen : IsOpen V
  mem : s₀ ∈ V
  fst_smooth : IsScSmooth (F := ScBanach.const ℂ) V a'
  snd_smooth : IsScSmooth V X
  fst_base : a' s₀ = 0
  snd_base : X s₀ = x₀'
  zero : ∀ s ∈ V, a s = 0 ↔ a' s = 0
  D0 : ∀ s ∈ V, p1Mob (D s) (pt 0) = pt 0
  C0 : ∀ s ∈ V, p1Mob (C s) (pt 0) = p1Mob f (pt 0)
  C1 : ∀ s ∈ V, p1Mob (C s) (pt 1) = p1Mob f (pt 1)
  rel_zero : ∀ s ∈ V, a s = 0 → p1Mob (D s) (pt 2) = pt 2 ∧ p1Mob (C s) (pt 2) = pt 2 ∧
    (∀ y, p1hfMap0 T' (ηB (X s)) (Sum.inl y) = ψ (p1hfMap0 T (ηA (x s)) (Sum.inl (p1Mob (D s) y))))
      ∧
    ∀ y, p1hfMap0 T' (ηB (X s)) (Sum.inr y) = ψ (p1hfMap0 T (ηA (x s)) (Sum.inr (p1Mob (C s) y)))
  rel_ne : ∀ s ∈ V, a s ≠ 0 →
    (∀ y, p1hfGl T' β (a' s) (p1NPre p1NLoc (ηB (X s))) y =
      ψ (p1hfGl T β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (D s) y))) ∧
    ∀ y, p1Mob (D s) (p1ng1Inv (nodeSa_c (a' s)) y) =
      p1ng1Inv (nodeSa_c (a s)) (p1Mob (C s) y)

set_option maxHeartbeats 1600000 in
-- the domain maps, the lift and the projection are combined
include hG hs1 hsB hδ0 hδ hW in
/-- **The lift of `x ↦ ψ ∘ u_x` between two twisted nodal charts near `a = 0`.** -/
theorem p1ks_liftN (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (T T' : P1hdTw twoSpheres)
    {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U)
    {s₀ : S 0} (hs₀ : s₀ ∈ U) {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth U x) (ha₀ : a s₀ = 0)
    (hadm₁ : ∀ s ∈ U, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {e f : p1Conf3} (he0 : p1Mob e (pt 0) = pt 0) (he2 : p1Mob e (pt 2) = pt 2)
    (hf2 : p1Mob f (pt 2) = pt 2)
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hrel : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inl y) =
      ψ (p1hfMap0 T (ηA (x s₀)) (Sum.inl (p1Mob e y))))
    (hrelg : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inr y) =
      ψ (p1hfMap0 T (ηA (x s₀)) (Sum.inr (p1Mob f y))))
    (hn : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀') (pt 1)))
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hx₀' : x₀' ∈ N₂) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (V : Set (S 0)) (a' : S 0 → ℂ) (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0)
      (D C : S 0 → p1Conf3), V ⊆ U ∧
      P1ksLiftN hA hD hB hDB ψ T T' β V s₀ a x f x₀' a' X D C ∧
      ∀ s ∈ V, X s ∈ N₂ ∧ ‖a' s‖ < η₀ ∧ ‖a' s‖ < saA1 hGC ∧
        p1NProj hB δ h0 hmono hDB hGC hσD hβ (a' s) (X s) = X s := by
  have hCT := p1hf_smooth_inl T
  have hCT' := p1hf_smooth_inl T'
  have h12 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  -- the moved point
  set Q : S2 := p1Mob e (pt 1) with hQ
  have hQ2 : Q ≠ pt 2 := fun h => h12 (p1Mob_injective e (h.trans he2.symm))
  have hbase : p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) (x s₀) Q =
      ψ.symm (p1Mob (T'.c (Sum.inl (pt 1))) (pt 1)) := by
    have h := (hrel (pt 1)).symm.trans
      (p1hk1U_sigma hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀')
    exact (ψ.symm_apply_apply _).symm.trans (congrArg ψ.symm h)
  have hinjQ := p1ks_inj_comp ψ (e := e) (P := pt 1) (Q := Q)
    (U := p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) (x s₀)) rfl hrel
    (p1hk2_mdiff hB δ h0 hmono hDB hGC hsB hCT' x₀' h12) hn
  obtain ⟨O, w₁, hO, hx₀O, hw₁s, hw₁b, hw₁⟩ :=
    p1hk2_moved hA δ h0 hmono hD hG hs1 hCT hQ2 hbase hinjQ
  have hxc : ContinuousOn x U := hxs.isSc1.isSc0.continuousOn_base
  set U₁ : Set (S 0) := U ∩ x ⁻¹' O with hU₁
  have hU₁o : IsOpen U₁ := hxc.isOpen_inter_preimage hU hO
  have hs₁ : s₀ ∈ U₁ := ⟨hs₀, hx₀O⟩
  have hU₁d := p1nsi_isScDomain hU₁o
  have hw : IsScSmooth (F := ScBanach.const ℂ) U₁ fun s => w₁ (x s) :=
    IsScSmooth.comp hU₁d (p1nsi_isScDomain hO) hw₁s (hxs.of_subset hU₁d inter_subset_left)
      fun s hs => hs.2
  have hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U₁ fun s => ((1 : ℂ), w₁ (x s)) :=
    p1cc_sm_comp (f := fun v : ℂ => ((1 : ℂ), v)) (by fun_prop) hU₁o hw
  have hcs : IsScSmooth (F := ScBanach.const ℂ) U₁ fun _ => (1 : ℂ) :=
    p1cc_sm_comp (f := fun _ : ℂ => (1 : ℂ)) contDiff_const hU₁o hw
  have hU1 : p1ttU (1 : ℂ) = pt 0 := by
    rw [p1ttU_of one_ne_zero, one_div, inv_one, nodeSa_chi_symm_one]
  -- the domain maps
  obtain ⟨V₂, P, c', hV₂, Hd⟩ := p1nc1_dom hU₁o hs₁ (has.of_subset hU₁d inter_subset_left) hcs hws
    (fun _ _ => one_ne_zero) ha₀ (fun h => by
      have h' : p1Mob e (pt 0) = p1Mob e (pt 1) := by
        rw [he0, ← hU1, ← hQ, ← hw₁b]; exact congrArg p1ttU h
      exact absurd (pt_injective (p1Mob_injective e h')) (by decide)) (e := e) (f := f)
    one_ne_zero he2 (he0.trans hU1.symm) hw₁b.symm (by rw [nodeSa_chi_symm_one, he0]) hf2 hf
  have hc' : ∀ s ∈ V₂, c' s = 1 := fun s hs => by
    have h1 := Hd.scale hs (pt 0)
    rw [Hd.B0 s hs, p1nc1Sc_pt0 (Hd.c_ne s hs), nodeSa_chi_symm_one] at h1
    have h2 := p1Mob_injective _ (h1.trans ((Hd.A0 s hs).trans hU1).symm)
    rw [p1nc1Sc_pt0 (Hd.c'_ne s hs), ← nodeSa_chi_symm_one] at h2
    have h3 := congrArg nodeU_chart h2
    rwa [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h3
  have hDA : ∀ s ∈ V₂, ∀ y, p1tcD (P s) y = p1Mob (p1ncDA (P s) 1 (c' s)) y := fun s hs y => by
    have h1 := Hd.scale hs y
    rw [hc' s hs, p1nc1Sc_one] at h1
    rw [hc' s hs]
    exact ((p1nc1Sc_one _).symm.trans h1.symm)
  have hP₀ : P s₀ = ((0 : ℂ), (P s₀).2) := Prod.ext Hd.P_zero rfl
  have hD₀ : ∀ y, p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp ((0 : ℂ), (P s₀).2)) y = p1Mob e y :=
      fun y => by
    rw [← hP₀]; exact (hDA s₀ Hd.mem y).trans (Hd.DA_base y)
  have hC₀ : ∀ y, p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm ((0 : ℂ), (P s₀).2)) y = p1Mob f y :=
      fun y => by
    rw [← hP₀]; exact Hd.DC_base y
  have hV₂d := p1nsi_isScDomain Hd.isOpen
  have hV₂U : V₂ ⊆ U := hV₂.trans inter_subset_left
  -- the lift
  obtain ⟨V₃, hV₃o, hs₃, hV₃, X, hX, hX0, -, HX⟩ := p1ks_lift_hf hA hD hG hs1 hB hDB hGC hσD hsB
    hδ0 hδ hW hβ ψ T T' (p1tc1_coef (P s₀).2) Hd.isOpen (has.of_subset hV₂d hV₂U)
    (hxs.of_subset hV₂d hV₂U) Hd.P_smooth Hd.P_B Hd.zero Hd.mem hP₀
    (fun s hs => by
      have h1 : p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (pt 1) = p1ttU (w₁ (x s)) :=
        (hDA s hs (pt 1)).trans (Hd.A1 s hs)
      rw [h1]
      exact (congrArg ψ (hw₁ (x s) (hV₂ hs).2)).trans (ψ.apply_symm_apply _))
    (fun s hs => hadm₁ s (hV₂U hs)) hN₂o hadm₂ hx₀'
    (fun y => (hrel y).trans (congrArg (fun z => ψ (p1hfMap0 T (ηA (x s₀)) (Sum.inl z)))
      (hD₀ y).symm))
    (fun y => (hrelg y).trans (congrArg (fun z => ψ (p1hfMap0 T (ηA (x s₀)) (Sum.inr z)))
      (hC₀ y).symm))
    (lt_min hη₀ (saA1_pos hGC))
  have hV₃d := p1nsi_isScDomain hV₃o
  -- the projection
  have hP1 : IsScSmooth (F := ScBanach.const ℂ) V₃ fun s => (P s).1 :=
    p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hV₃o (Hd.P_smooth.of_subset hV₃d hV₃)
  set X' : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0 := fun s =>
    p1NProj hB δ h0 hmono hDB hGC hσD hβ (P s).1 (X s) with hX'
  have hlt : ∀ s ∈ V₃, ‖(P s).1‖ < saA1 hGC := fun s hs =>
    (HX s hs).2.1.trans_le (min_le_right _ _)
  have hX's : IsScSmooth V₃ X' := p1ng1_proj_comp hB hDB hGC hσD hδ0 hβ hV₃d hP1 hX hlt
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hB δ h0 hmono hDB hGC hσD hβ _
  have hX'0 : X' s₀ = x₀' := (hX'z s₀ Hd.P_zero).trans hX0
  have hX'c : ContinuousOn X' V₃ := hX's.isSc1.isSc0.continuousOn_base
  set V₅ : Set (S 0) := V₃ ∩ X' ⁻¹' N₂ with hV₅
  have hV₅o : IsOpen V₅ := hX'c.isOpen_inter_preimage hV₃o hN₂o
  have hs₅ : s₀ ∈ V₅ := ⟨hs₃, (congrArg (· ∈ N₂) hX'0).mpr hx₀'⟩
  have hV₅d := p1nsi_isScDomain hV₅o
  refine ⟨V₅, fun s => (P s).1, X', fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s),
    fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s), fun s hs => hV₂U (hV₃ hs.1), ?_, fun s hs =>
      ⟨hs.2, (HX s hs.1).2.1.trans_le (min_le_left _ _), hlt s hs.1,
        congrArg (fun L => L (X s)) (p1NProj_idem hB δ h0 hmono hDB hGC hσD hβ (hlt s hs.1))⟩⟩
  exact
    { isOpen := hV₅o
      mem := hs₅
      fst_smooth := hP1.of_subset hV₅d inter_subset_left
      snd_smooth := hX's.of_subset hV₅d inter_subset_left
      fst_base := Hd.P_zero
      snd_base := hX'0
      zero := fun s hs => Hd.zero s (hV₃ hs.1)
      D0 := fun s hs => Hd.B0 s (hV₃ hs.1)
      C0 := fun s hs => Hd.C0 s (hV₃ hs.1)
      C1 := fun s hs => Hd.C1 s (hV₃ hs.1)
      rel_zero := fun s hs h => by
        obtain ⟨-, -, -, -, r, -⟩ := HX s hs.1
        have hPz := (Hd.zero s (hV₃ hs.1)).1 h
        refine ⟨p1tt_cf_zero_at hPz, ?_, fun y => ?_, fun y => ?_⟩
        · rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hPz
        · rw [hX'z s hPz]; exact (r h y).1
        · rw [hX'z s hPz]; exact (r h y).2
      rel_ne := fun s hs h => by
        obtain ⟨m1, -, -, -, -, r⟩ := HX s hs.1
        have ha' : (P s).1 ≠ 0 := fun h' => h ((Hd.zero s (hV₃ hs.1)).2 h')
        obtain ⟨ζ, hζ⟩ := hadm₂ _ m1
        obtain ⟨ζ', hζ'⟩ := hadm₂ _ hs.2
        refine ⟨fun y => Eq.trans ?_ ((r h).1 y), (r h).2⟩
        exact congrArg (p1Mob (p1hfC T' (P s).1 y)) (p1inw_gl_proj hB δ h0 hmono hDB hGC hσD hβ hsB
          ha' (hlt s hs.1) (X s) hζ hζ' y) }

end Lift

/-! ## 4. The comparison at the nodal points -/

section Pair

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA δ h0 hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A}
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB δ h0 hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B}
  {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hfDat}

variable (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

/-- **The relation `β ≅ ψ ∘ α` for nodal objects** of two charts: the labels agree, and the maps
differ by `ψ` and a Möbius map `e` of the main sphere with `e(e₀) = e₀`, `e(e₂) = e₂`. -/
theorem p1ks_relN_zero (h : P1hfOK hA δ h0 hmono hD D) (h' : P1hfOK hB δ h0 hmono hDB D')
    (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (x' : p1hfO hB δ h0 hmono hDB hGC hσD hδ0 hβ D')
    (hx : x.1.1 = 0) (hψ : P1ksHas ψ (δ 0)) (hi : P1ksRel ψ (p1hfObj h x) (p1hfObj h' x')) :
    x'.1.1 = 0 ∧ D.lab = D'.lab ∧ ∃ e f : p1Conf3, p1Mob e (pt 0) = pt 0 ∧
      p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1 ∧
      p1Mob f (pt 2) = pt 2 ∧
      (∀ y, p1hfMap0 D'.A (p1NEta hB δ h0 hmono hDB x'.1.2) (Sum.inl y) =
        ψ (p1hfMap0 D.A (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inl (p1Mob e y)))) ∧
      ∀ y, p1hfMap0 D'.A (p1NEta hB δ h0 hmono hDB x'.1.2) (Sum.inr y) =
        ψ (p1hfMap0 D.A (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inr (p1Mob f y))) := by
  obtain ⟨γ, hγ⟩ := hψ (p1hfObj h x)
  obtain ⟨g⟩ := hγ.iso ψ hi
  obtain ⟨k1, e, f, e2, f2, e0, hl, r1, r2⟩ :=
    p1hk4_rel_of_iso (p1ncLN_surj D'.lab) (p1ks_nf (p1hk4_nf_N h x) hγ) (p1hk4_nf_N h' x') hx g
  obtain ⟨l1, l2, l3⟩ := p1hk4_lab hl
  exact ⟨k1, l1, e, f, e0, e2, l2, l3, f2, r1, r2⟩

/-- **The lift of the relation `β ≅ ψ ∘ α` near a nodal point.** -/
theorem p1ks_isoLiftN (hs1 : ∀ j, A.s0 j = 1) (hsB : ∀ j, B.s0 j = 1)
    (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)
    (h : P1hfOK hA δ h0 hmono hD D) (h' : P1hfOK hB δ h0 hmono hDB D')
    (hN : P1hkNeck hA δ h0 hmono hD D.r) (hN' : P1hkNeck hB δ h0 hmono hDB D'.r)
    (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (x' : p1hfO hB δ h0 hmono hDB hGC hσD hδ0 hβ D')
    (hx : x.1.1 = 0) (hψ : P1ksHas ψ (δ 0)) (hi : P1ksRel ψ (p1hfObj h x) (p1hfObj h' x')) :
    ∃ (V : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0))
      (F : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →
        ((ScBanach.const ℂ).prod (p1NEuSc hB δ h0 hmono hDB)) 0),
      IsOpen V ∧ x.1 ∈ V ∧ IsScSmooth V F ∧ F x.1 = x'.1 ∧
      (∀ y ∈ V, y ∈ p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D →
        F y ∈ p1hfO hB δ h0 hmono hDB hGC hσD hδ0 hβ D') ∧
      ∀ (y : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D)
        (y' : p1hfO hB δ h0 hmono hDB hGC hσD hδ0 hβ D'), y.1 ∈ V → y'.1 = F y.1 →
        P1ksRel ψ (p1hfObj h y) (p1hfObj h' y') := by
  obtain ⟨hx', hlab, e, f, e0, e2, f0, f1, f2, r1, r2⟩ := p1ks_relN_zero ψ h h' x x' hx hψ hi
  set EA := p1NEuSc hA δ h0 hmono hD
  set EB := p1NEuSc hB δ h0 hmono hDB
  set S : ScBanach := (ScBanach.const ℂ).prod EA with hS
  set U : Set (S 0) := {y | ‖y.2‖ < D.r} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hUd := p1nsi_isScDomain hUo
  have hn : ‖x'.1.2‖ < D'.r := p1hf_norm_lt x'
  obtain ⟨V, a', X, DD, CC, hVU, L, hV⟩ := p1ks_liftN hA hD hG hs1 hB hDB hGC hσD hsB hδ0 hδ hW hβ
    ψ D.A D'.A (S := S) (U := U) hUo (s₀ := x.1) (p1hf_norm_lt x) (a := fun y => y.1)
    ((ScBanach.prodFstOp (ScBanach.const ℂ) EA).isScSmooth hUd) (x := fun y => y.2)
    ((ScBanach.prodSndOp (ScBanach.const ℂ) EA).isScSmooth hUd) hx (fun s hs => hN _ hs)
    e0 e2 f2 (Or.inl ⟨f0, f1⟩) r1 r2 (h'.nondeg hGC hsB hn)
    (N₂ := {y | ‖y‖ < D'.r}) (isOpen_lt continuous_norm continuous_const)
    (fun y hy => (hN' y hy).imp fun _ k => k.1) hn D'.spos
  have hF : IsScSmooth (F := (ScBanach.const ℂ).prod EB) V (scPair a' X) :=
    IsScSmooth.scPair (p1nsi_isScDomain L.isOpen) L.fst_smooth L.snd_smooth
  refine ⟨V, _, L.isOpen, L.mem, hF, Prod.ext (L.fst_base.trans hx'.symm) L.snd_base,
    fun y hy _ => ?_, fun y y' hy hy' => ?_⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hV y hy
    exact ⟨(mem_p1NO hB δ h0 hmono hDB hGC hσD hδ0 hβ).2 ⟨m3, m4, m1⟩, m2⟩
  · obtain ⟨γ, hγ⟩ := hψ (p1hfObj h y)
    have n1 := p1ks_nf (p1hk4_nf_N h y) hγ
    have n2 := p1hk4_nf_N h' y'
    rw [← hlab, hy'] at n2
    refine hγ.iso_right ?_
    refine p1hk4_iso_of_rel (f := p1Std) (DB := DD y.1) (DC := CC y.1) n1 n2 (L.zero _ hy)
      (fun i => ?_) (L.D0 _ hy) ?_ ?_ (fun ha => L.rel_zero _ hy ha) fun ha => L.rel_ne _ hy ha
    · by_cases hi : p1ncLN D.lab i = 2
      · exact Or.inl ⟨hi, hi⟩
      · exact Or.inr ⟨hi, hi, p1Mob_std _⟩
    · rw [L.C0 _ hy, f0, p1Mob_std]
    · rw [L.C1 _ hy, f1, p1Mob_std]

end Pair

end GWMemoir
