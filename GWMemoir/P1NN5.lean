import GWMemoir.P1NN4

/-!
# Two ghost-bubble charts of one stratum: the moved stabilization point as a function of `η`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (the implicit
function `λ(a, η)` of the transitions between charts of the same type), over `a = 0`, for the
ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

By `GWMemoir.p1nn_tau_zero_spec`, for a point `q = (0, η)` of the overlap of `N_s(c)` and
`N_s(c')` the transition moves the stabilization point to a point `q₀` of the main sphere with
`u_η(q₀) = c'₁`, `u_η = M_c ∘ exp_{u₀}(η)`.  Here `q₀` is written as an sc-smooth function of `η`.

* `p1nn_disc_of`: a point of the main sphere outside the neck region `p1nzpN A` is `ψ_z⁻¹ κ₀`
  for `κ₀` in the core of a disc of the atlas centred at `z` on the main sphere.
* **`p1nn_q0_fun`**: if `y' = M_c⁻¹(c'₁)` lies outside the neck region, there are `r > 0`, a
  chart point `κ₀` at `z` and `G : E_{u₀} → ℝ²` such that for `‖x‖ < r` the point
  `ψ_z⁻¹(κ₀ + G x)` solves `u_x(y) = c'₁` and is its only solution on the main sphere;
  `G` is continuous and sc-smooth on `{‖x‖ < r}`.
* **`p1nn_tau_zero_q0`**: for a point `q = (0, η)` of the overlap with `‖η‖ < r`, the point
  `q₀` of `p1nn_tau_zero_spec` is `ψ_z⁻¹(κ₀ + G η)`: `u_{τ q} = u_q ∘ D_{q₀(η)}` and
  `η_{τ q}(y) = ex_{u₀(y)}⁻¹(M_{c'}⁻¹ u_q(D_{q₀(η)} y))`.
* `p1nn_q0_fun_hyp`: the hypothesis holds for `c' = (c₀, M_c(−e₂), c₂)` (`y' = −e₂`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Points outside the neck region lie in disc cores -/

section Disc

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

include hA in
/-- **A point outside the neck region is the chart point of a disc core**: `y = ψ_z⁻¹ κ₀` with
`A.center i = inl z` and `placeInv κ₀` in the core of the disc `i`. -/
theorem p1nn_disc_of {y : S2} (hy : y ∉ p1nzpN A) :
    ∃ (i : Fin A.nd) (z : S2) (κ₀ : E2), A.center i = Sum.inl z ∧
      (p1nnQ i κ₀).1 ^ 2 + ((p1nnQ i κ₀).2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      (extChartAt 𝓘(ℝ, E2) z).symm κ₀ = y := by
  obtain ⟨k, p, hp, hkp⟩ := p1nzp_cover hA hy
  have hε := (A.ε_pos k).ne'
  rcases hc : A.center k with z | w
  · refine ⟨k, z, twoSpheres.place (A.center k) (A.ε k) p, hc, ?_, ?_⟩
    · rw [p1nnQ, placeInv_place _ hε]; exact hp
    · have e : (Sum.inl y : twoSpheres.S) = Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm
          (twoSpheres.place (A.center k) (A.ε k) p)) := by
        rw [hkp]
        unfold NodalSurface.discPt
        rw [hc]
        exact congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) z) _
      exact (Sum.inl_injective e).symm
  · exfalso
    unfold NodalSurface.discPt at hkp
    rw [hc] at hkp
    exact Sum.inl_ne_inr (hkp.trans
      (congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) w) _))

end Disc

/-! ## 2. The moved stabilization point as a function of `η` -/

section Fun

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

lemma p1nn_isOpen_normLt (r : ℝ) :
    IsOpen {x : (p1NEuSc hA δ h0 hmono hD) 0 | ‖x‖ < r} :=
  isOpen_lt continuous_norm continuous_const

/-- **The moved stabilization point over `a = 0` as an sc-smooth function of `η`**: if
`y' = M_c⁻¹(c'₁)` lies outside the neck region, there are `r > 0`, `z`, `κ₀` and `G` with:
for `‖x‖ < r`, `u_x(ψ_z⁻¹(κ₀ + G x)) = c'₁`, every `y` of the main sphere with `u_x(y) = c'₁` is
`ψ_z⁻¹(κ₀ + G x)`, and `G` is continuous and sc-smooth on `{‖x‖ < r}`. -/
theorem p1nn_q0_fun {c c' : p1Conf3} (hN : p1MobInv c (p1Pt c' 1) ∉ p1nzpN A) :
    ∃ (r : ℝ) (z : S2) (κ₀ : E2) (G : (p1NEuSc hA δ h0 hmono hD) 0 → E2), 0 < r ∧
      (∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
        p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))) = p1Pt c' 1) ∧
      (∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ y : S2,
        p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) ∧
      ContinuousOn G {x | ‖x‖ < r} ∧
      IsScSmooth (F := ScBanach.const E2) {x : (p1NEuSc hA δ h0 hmono hD) 0 | ‖x‖ < r} G := by
  obtain ⟨i, z, κ₀, hz, hκ, hy⟩ := p1nn_disc_of hA hN
  have hT : p1nnT z c κ₀ = p1Pt c' 1 := by rw [p1nnT, hy, p1Mob_p1MobInv]
  have hN' : (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ∉ p1nzpN A := hy ▸ hN
  obtain ⟨r, s, ρ, g, hr, hs, hρ, hgU, -, hgc, hsm, r₁, hr₁, huniq⟩ :=
    p1nn_q0_pt hA δ h0 hmono hD hz c κ₀ hκ hN'
  set π₀ : E2 := extChartAt 𝓘(ℝ, E2) (p1nnT z c κ₀) (p1nnT z c κ₀) with hπ₀
  set ι : (p1NEuSc hA δ h0 hmono hD) 0 →
      ((ScBanach.const E2).prod (p1NEuSc hA δ h0 hmono hD)) 0 :=
    scPair (fun _ => (π₀ : (ScBanach.const E2) 0)) id with hι
  set U := {x : (p1NEuSc hA δ h0 hmono hD) 0 | ‖x‖ < min r r₁} with hU
  have hmem : MapsTo ι U (p1nnO hA δ h0 hmono hD z c κ₀ r s) := fun x hx => by
    refine ⟨?_, lt_of_lt_of_le hx (min_le_left _ _)⟩
    change ‖π₀ - π₀‖ < s
    rw [sub_self, norm_zero]; exact hs
  have hUo : IsOpen U := p1nn_isOpen_normLt hA δ h0 hmono hD _
  have hUd : IsScDomain (p1NEuSc hA δ h0 hmono hD) U := p1nsi_isScDomain hUo
  have hιc : Continuous ι := continuous_const.prodMk continuous_id
  refine ⟨min r r₁, z, κ₀, g ∘ ι, lt_min hr hr₁, fun x hx => ?_, fun x hx y hy' => ?_,
    hgc.comp hιc.continuousOn hmem, ?_⟩
  · obtain ⟨-, hsrc, hF⟩ := hgU _ (hmem hx)
    rw [← hT]
    exact (extChartAt 𝓘(ℝ, E2) (p1nnT z c κ₀)).injOn hsrc (mem_extChartAt_source _) hF
  · exact huniq _ (hmem hx) (lt_of_lt_of_le hx (min_le_right _ _)) rfl y (hT ▸ hy')
  · have hιs : IsScSmooth U ι :=
      (IsScSmooth.of_contDiffOn_finiteDimensional hUd contDiffOn_const).scPair hUd
        (isScSmooth_id hUd)
    exact IsScSmooth.comp hUd (p1nsi_isScDomain (isOpen_p1nnO hA δ h0 hmono hD z c κ₀ r s))
      hsm hιs hmem

end Fun

/-! ## 3. The transition over `a = 0` with the moved stabilization point -/

section Pair

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)

/-- **The transition over `a = 0` with the moved stabilization point `Q(η)`**: if `Q(x)` is the
only solution of `u_x(y) = c'₁` on the main sphere for `‖x‖ < r₀`, then for `q = (0, η)` in the
overlap with `‖η‖ < r₀`, `τ(q) = (0, η')` with `u_{τ q} = u_q ∘ D_{Q(η)}` and
`η'(y) = ex_{u₀(y)}⁻¹(M_{c'}⁻¹ u_q(D_{Q(η)} y))`. -/
theorem p1nn_tau_zero_q0 {Q : (p1NEuSc hA δ h0 hmono hD) 0 → S2} {r₀ : ℝ}
    (hQ : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r₀ → ∀ y : S2,
      p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = Q x)
    {q : (Φ₁).O} (hq : q ∈ p1nstV Φ₁ Φ₂) (ha : q.down.1.1 = 0) (hx : ‖q.down.1.2‖ < r₀) :
    (p1nstTau Φ₁ Φ₂ q).down.1.1 = 0 ∧
      ∃ (hq0 : Q q.down.1.2 ≠ pt 0) (hq2 : Q q.down.1.2 ≠ pt 2),
        (∀ y, p1nnU0 c' (p1nstTau Φ₁ Φ₂ q).down.1.2 y =
          p1nnU0 c q.down.1.2 ((p1nnDom s (Q q.down.1.2) hq0 hq2).φ y)) ∧
        ∀ y, p1NEta hA δ h0 hmono hD (p1nstTau Φ₁ Φ₂ q).down.1.2 y =
          p1NLocInv (p1NFold y)
            (p1MobInv c' (p1nnU0 c q.down.1.2 ((p1nnDom s (Q q.down.1.2) hq0 hq2).φ y))) := by
  obtain ⟨ha', q₀, hq0, hq2, hrel, hsig, heta⟩ :=
    p1nn_tau_zero_spec s h hS h' hS' h1 hN hN' hq ha
  have e : q₀ = Q q.down.1.2 := hQ _ hx q₀ hsig
  subst e
  exact ⟨ha', hq0, hq2, hrel, heta⟩

end Pair

/-! ## 4. Witness -/

/-- The triple `(c₀, M_c(−e₂), c₂)`. -/
def p1nnConfNeg (c : p1Conf3) : p1Conf3 :=
  ⟨(p1Pt c 0, p1Mob c (-pt 2), p1Pt c 2), by
    refine ⟨fun e => ?_, (p1Pt_injective c).ne (show (0 : Fin 3) ≠ 2 by decide), fun e => ?_⟩
    · rw [← p1Mob_eval c 0] at e
      exact (pt_ne_neg 0) (p1Mob_injective c e)
    · rw [← p1Mob_eval c 2] at e
      exact (pt_ne_neg 2) (p1Mob_injective c e).symm⟩

/-- **The hypothesis of `p1nn_q0_fun` is satisfiable**: for `c' = (c₀, M_c(−e₂), c₂)`,
`M_c⁻¹(c'₁) = −e₂`, which lies outside the neck region. -/
theorem p1nn_q0_fun_hyp (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)))
    (c : p1Conf3) : p1MobInv c (p1Pt (p1nnConfNeg c) 1) ∉ p1nzpN A := by
  change p1MobInv c (p1Mob c (-pt 2)) ∉ p1nzpN A
  rw [p1MobInv_p1Mob]
  exact fun hm => p1nzp_N_ne A hm rfl

end GWMemoir
