import GWMemoir.P1NSmInv4
import GWMemoir.P1SmArea

/-!
# The point `y♯` of the smooth chart: uniqueness, continuity and the partial derivative

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map of a ghost-bubble chart into the smooth chart
`Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  The point `y♯` with
`M_p(ex_id(ξ)(y♯)) = t` is read in the coordinates of a disc of the atlas of the sections
(`GWMemoir.P1NSmInv4`).  For sections of small norm the map `ex_id(ξ)`, read in the chart at the
centre `z` of the disc, is `W(x) = s2E z (x, c̃(x))` with `‖DW − 1‖ < 1/2` on the disc
(the uniform `C¹` bound `p1sa_s2C_bound` of the disc coordinates `c̃`).  Hence:

* `p1nsi_eventually_near_id`, **`p1nsi_exists_rad`**, `p1nsiRad`: a radius `r > 0` such that for
  `‖ξ‖ < r`, on every disc core, `(x, c̃(x)) ∈ s2Dom z`, `c̃` is differentiable and
  `‖DW(x) − 1‖ < 1/2`;
* **`p1nsi_W_injOn`**: `W` is injective on the ball `ball(ψ_z(z), ε/4)` (mean value inequality);
* **`p1nsi_unique`**: the solution of `M_{p(π)}(ex_id(ξ)(y(κ₀ + λ))) = t` is unique in `λ`;
* **`p1nsi_continuousOn_of_unique`**: a solution with values in a compact set, unique there,
  of an equation continuous on level `0`, is continuous;
* **`p1nsi_inj`**: the partial derivative along `λ` of the equation `p1nsiFq` at a solution is
  injective (`DH ∘ DW ∘ DX`, each factor injective: `H = ψ_t ∘ M_p ∘ ψ_z⁻¹` has a left inverse,
  `‖DW − 1‖ < 1/2`, and `X = place ∘ q`);
* **`p1nsi_sharp_of_sol`**: a solution `g` on an open set of `(ℝ²)³ ⊕ H₀` of sections of norm
  `< p1nsiRad`, with values in a compact set of moving points of the open disc core, is
  sc-smooth.  The only hypothesis on `g` is that it solves the equation.

## Witness

`p1nsi_wq_hyp2`: the moving points `p1nsiWq` on the unit ball satisfy the hypotheses on `q`
(injective, injective derivative, values in the open core), and `closedBall 0 (1/2)` is a
compact set of parameters; `p1nsiRad_pos`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. Continuity of a unique solution -/

section Cont

/-- **A unique solution in a compact set is continuous**: if `G` is continuous on `O × K`, `K`
compact, `g` maps `O` into `K` with `G(x, g x) = t`, and `g x` is the only `λ ∈ K` with
`G(x, λ) = t`, then `g` is continuous on `O`. -/
theorem p1nsi_continuousOn_of_unique {X Λ Y : Type*} [TopologicalSpace X] [TopologicalSpace Λ]
    [TopologicalSpace Y] [T1Space Y] {O : Set X} {K : Set Λ} (hK : IsCompact K)
    {G : X × Λ → Y} (hG : ContinuousOn G (O ×ˢ K)) {t : Y} {g : X → Λ}
    (hgK : ∀ x ∈ O, g x ∈ K) (hGg : ∀ x ∈ O, G (x, g x) = t)
    (huniq : ∀ x ∈ O, ∀ l ∈ K, G (x, l) = t → l = g x) : ContinuousOn g O := by
  intro x₀ hx₀
  refine hK.tendsto_nhds_of_unique_mapClusterPt (eventually_nhdsWithin_of_forall hgK)
    fun l hl hcl => huniq x₀ hx₀ l hl ?_
  by_contra hne
  have hU : ∀ᶠ w in 𝓝[O ×ˢ K] (x₀, l), G w ≠ t :=
    (hG (x₀, l) ⟨hx₀, hl⟩).eventually (isOpen_ne.mem_nhds hne)
  rw [nhdsWithin_prod_eq, eventually_prod_iff] at hU
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hU
  obtain ⟨V, hV, hVK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpb
  have hfr := mapClusterPt_iff_frequently.1 hcl V hV
  have hev : ∀ᶠ x in 𝓝[O] x₀, pa x ∧ x ∈ O := hpa.and self_mem_nhdsWithin
  obtain ⟨x, hxV, hpx, hxO⟩ := (hfr.and_eventually hev).exists
  exact hab hpx (hVK ⟨hxV, hgK x hxO⟩) (hGg x hxO)

/-- The triple `((π, x), λ) ↦ (π, λ, Rd(λ, x))` is continuous where `Rd` is. -/
lemma p1nsi_continuousOn_triple {P Λ Ev : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Ev] {S : ScBanach} {B : Set Λ}
    {Rd : ((ScBanach.const Λ).prod S) 0 → Ev} (hRd : ContinuousOn Rd (famDom S B)) :
    ContinuousOn (fun w : ((ScBanach.const P).prod S) 0 × Λ =>
      ((w.1.1, w.2, Rd (w.2, w.1.2)) : P × Λ × Ev)) {w | w.2 ∈ B} :=
  (continuous_fst.comp continuous_fst).continuousOn.prodMk
    (continuous_snd.continuousOn.prodMk (hRd.comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn fun _ hw => hw))

end Cont

/-! ## 2. `ex_id(ξ)` read in a chart is close to the identity -/

section Near

/-- **`‖D₁ s2E (x, c) + D₂ s2E (x, c) ∘ Λ − 1‖ < 1/2` near `(c, Λ) = 0`**, uniformly for `x` in a
compact set, with `(x, c) ∈ s2Dom z`. -/
theorem p1nsi_eventually_near_id (z : S2) {K : Set E2} (hK : IsCompact K) :
    ∀ᶠ cΛ : E2 × (E2 →L[ℝ] E2) in 𝓝 0, ∀ x ∈ K,
      (x, cΛ.1) ∈ s2Dom z ∧
        ‖s2D1 z (x, cΛ.1) + (s2D2 z (x, cΛ.1)).comp cΛ.2 - ContinuousLinearMap.id ℝ E2‖ <
          1 / 2 := by
  set P : (E2 × (E2 →L[ℝ] E2)) → E2 → Prop := fun cΛ x =>
    (x, cΛ.1) ∈ s2Dom z ∧
      ‖s2D1 z (x, cΛ.1) + (s2D2 z (x, cΛ.1)).comp cΛ.2 - ContinuousLinearMap.id ℝ E2‖ < 1 / 2
    with hPdef
  have hopen : IsOpen {w : (E2 × (E2 →L[ℝ] E2)) × E2 | P w.1 w.2} := by
    set G : (E2 × (E2 →L[ℝ] E2)) × E2 → E2 × E2 := fun w => (w.2, w.1.1)
    have hG : Continuous G := continuous_snd.prodMk (continuous_fst.comp continuous_fst)
    set V := G ⁻¹' s2Dom z
    have hV : IsOpen V := (isOpen_s2Dom z).preimage hG
    have hmaps : MapsTo G V (s2Dom z) := fun w hw => hw
    have hD1 : ContinuousOn (fun w => s2D1 z (G w)) V :=
      (contDiffOn_s2D1 z).continuousOn.comp hG.continuousOn hmaps
    have hD2 : ContinuousOn (fun w => s2D2 z (G w)) V :=
      (contDiffOn_s2D2 z).continuousOn.comp hG.continuousOn hmaps
    have hΛ : ContinuousOn (fun w : (E2 × (E2 →L[ℝ] E2)) × E2 => w.1.2) V :=
      (continuous_snd.comp continuous_fst).continuousOn
    have hN : ContinuousOn (fun w => ‖s2D1 z (G w) + (s2D2 z (G w)).comp w.1.2 -
        ContinuousLinearMap.id ℝ E2‖) V :=
      ((hD1.add (hD2.clm_comp hΛ)).sub continuousOn_const).norm
    exact hN.isOpen_inter_preimage hV isOpen_Iio
  have hev : ∀ x ∈ K, ∀ᶠ w in 𝓝 ((0 : E2 × (E2 →L[ℝ] E2)), x), P w.1 w.2 := by
    intro x _
    refine hopen.mem_nhds ⟨zero_mem_s2Dom z x, ?_⟩
    change ‖s2D1 z (x, 0) + (s2D2 z (x, 0)).comp 0 - ContinuousLinearMap.id ℝ E2‖ < 1 / 2
    rw [p1sa_D1_zero, ContinuousLinearMap.comp_zero, add_zero, sub_self, norm_zero]
    norm_num
  exact hK.eventually_forall_of_forall_eventually hev

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
/-- **The radius of injectivity**: there is `r > 0` such that for every continuous section `ξ`
represented by `v` with `‖v‖ < r`, on every disc core, `(x, c̃(x)) ∈ s2Dom z`, `c̃ = s2C z ξ` is
differentiable at `x`, `W = s2W z ξ` is differentiable at `x` and `‖DW(x) − 1‖ < 1/2`. -/
theorem p1nsi_exists_rad : ∃ r > 0, ∀ (η : Section E2 sphere3) (v : (blocks A δ h0 hmono) 0),
    IsContSection ncMU η → IsRep η v → ‖v‖ < r → ∀ i : Fin A.nd, ∀ p : ℝ × ℝ,
      p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        (sphere3.place (A.center i) (A.ε i) p,
          s2C (ncMU (A.center i)) η (sphere3.place (A.center i) (A.ε i) p)) ∈
            s2Dom (ncMU (A.center i)) ∧
        DifferentiableAt ℝ (s2C (ncMU (A.center i)) η) (sphere3.place (A.center i) (A.ε i) p) ∧
        DifferentiableAt ℝ (s2W (ncMU (A.center i)) η) (sphere3.place (A.center i) (A.ε i) p) ∧
        ‖fderiv ℝ (s2W (ncMU (A.center i)) η) (sphere3.place (A.center i) (A.ε i) p) -
          ContinuousLinearMap.id ℝ E2‖ < 1 / 2 := by
  obtain ⟨K, hK0, hK⟩ := p1sa_s2C_bound hA δ h0 hmono
  have hev : ∀ᶠ cΛ : E2 × (E2 →L[ℝ] E2) in 𝓝 0, ∀ i : Fin A.nd,
      ∀ x ∈ sphere3.place (A.center i) (A.ε i) '' closedDisc,
        (x, cΛ.1) ∈ s2Dom (ncMU (A.center i)) ∧
          ‖s2D1 (ncMU (A.center i)) (x, cΛ.1) + (s2D2 (ncMU (A.center i)) (x, cΛ.1)).comp cΛ.2 -
            ContinuousLinearMap.id ℝ E2‖ < 1 / 2 :=
    Filter.eventually_all.2 fun i => p1nsi_eventually_near_id (ncMU (A.center i))
      (isCompact_closedDisc.image (continuous_place _ _))
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ / (K + 1), by positivity, fun η v hc hr hv i p hp => ?_⟩
  obtain ⟨hdiff, hc0, hc1⟩ := hK η v hc hr i p hp
  have hKv : K * ‖v‖ < ρ := by
    have h1 : K * ‖v‖ ≤ (K + 1) * ‖v‖ := by nlinarith [norm_nonneg v]
    have h2 : (K + 1) * ‖v‖ < (K + 1) * (ρ / (K + 1)) :=
      mul_lt_mul_of_pos_left hv (by linarith)
    rw [mul_div_cancel₀ _ (by linarith : K + 1 ≠ 0)] at h2
    linarith
  have hdist : dist ((s2C (ncMU (A.center i)) η (sphere3.place (A.center i) (A.ε i) p),
      fderiv ℝ (s2C (ncMU (A.center i)) η) (sphere3.place (A.center i) (A.ε i) p)) :
        E2 × (E2 →L[ℝ] E2)) 0 < ρ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨lt_of_le_of_lt hc0 hKv, lt_of_le_of_lt hc1 hKv⟩
  obtain ⟨hdom, hN⟩ := hρP hdist i _ ⟨p, p1sa_core_sub hp, rfl⟩
  obtain ⟨hWd, hDW⟩ := fderiv_s2W (ncMU (A.center i)) η hdom hdiff
  refine ⟨hdom, hdiff, hWd, ?_⟩
  rw [hDW]
  exact hN

/-- **The radius of injectivity** (`p1nsi_exists_rad`). -/
def p1nsiRad : ℝ := (p1nsi_exists_rad hA δ h0 hmono).choose

lemma p1nsiRad_pos : 0 < p1nsiRad hA δ h0 hmono := (p1nsi_exists_rad hA δ h0 hmono).choose_spec.1

lemma p1nsiRad_spec : ∀ (η : Section E2 sphere3) (v : (blocks A δ h0 hmono) 0),
    IsContSection ncMU η → IsRep η v → ‖v‖ < p1nsiRad hA δ h0 hmono → ∀ i : Fin A.nd,
      ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        (sphere3.place (A.center i) (A.ε i) p,
          s2C (ncMU (A.center i)) η (sphere3.place (A.center i) (A.ε i) p)) ∈
            s2Dom (ncMU (A.center i)) ∧
        DifferentiableAt ℝ (s2C (ncMU (A.center i)) η) (sphere3.place (A.center i) (A.ε i) p) ∧
        DifferentiableAt ℝ (s2W (ncMU (A.center i)) η) (sphere3.place (A.center i) (A.ε i) p) ∧
        ‖fderiv ℝ (s2W (ncMU (A.center i)) η) (sphere3.place (A.center i) (A.ε i) p) -
          ContinuousLinearMap.id ℝ E2‖ < 1 / 2 :=
  (p1nsi_exists_rad hA δ h0 hmono).choose_spec.2

end Near

/-! ## 3. Injectivity of `W` on a ball of the disc -/

section Inj

/-- `‖a e₀ + b e₁‖ = √(a² + b²)` in `ℝ²`. -/
lemma p1nsi_norm_single (a b : ℝ) :
    ‖(EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : E2)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two]

/-- `‖place p − ψ_z(z)‖ = ε √(r²)`, `r² = p₁² + (p₂ − 1/2)²`. -/
lemma p1nsi_norm_place (z : S2) {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖sphere3.place z ε p - extChartAt 𝓘(ℝ, E2) z z‖ =
      ε * Real.sqrt (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) := by
  change ‖(extChartAt 𝓘(ℝ, E2) z z + ε • (EuclideanSpace.single 0 p.1 +
    EuclideanSpace.single 1 (p.2 - 1 / 2))) - extChartAt 𝓘(ℝ, E2) z z‖ = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le, p1nsi_norm_single]

/-- A point of the open core is placed in the ball `ball(ψ_z(z), ε/4)`. -/
lemma p1nsi_place_mem_ball (z : S2) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 16) :
    sphere3.place z ε p ∈ ball (extChartAt 𝓘(ℝ, E2) z z) (ε / 4) := by
  rw [mem_ball, dist_eq_norm, p1nsi_norm_place z hε]
  have h : Real.sqrt (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) < 1 / 4 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  nlinarith

/-- A point of the ball `ball(ψ_z(z), ε/4)` is the placement of a point of the core. -/
lemma p1nsi_core_of_ball (z : S2) {ε : ℝ} (hε : 0 < ε) {w : E2}
    (hw : w ∈ ball (extChartAt 𝓘(ℝ, E2) z z) (ε / 4)) :
    sphere3.place z ε (placeInv (X := sphere3) z ε w) = w ∧
      (placeInv (X := sphere3) z ε w).1 ^ 2 + ((placeInv (X := sphere3) z ε w).2 - 1 / 2) ^ 2 ≤
        1 / 16 := by
  have e := place_placeInv (X := sphere3) z hε.ne' w
  refine ⟨e, ?_⟩
  rw [mem_ball, dist_eq_norm, ← e, p1nsi_norm_place z hε] at hw
  set r := (placeInv (X := sphere3) z ε w).1 ^ 2 + ((placeInv (X := sphere3) z ε w).2 - 1 / 2) ^ 2
  have hr : 0 ≤ r := by positivity
  have h1 : Real.sqrt r < 1 / 4 := by nlinarith
  have h2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 4)).1 h1
  linarith

/-- A linear map with `‖L − 1‖ < 1` is injective. -/
lemma p1nsi_injective_of_near_id {L : E2 →L[ℝ] E2} (h : ‖L - ContinuousLinearMap.id ℝ E2‖ < 1) :
    Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have h1 : ‖(L - ContinuousLinearMap.id ℝ E2) v‖ ≤ ‖L - ContinuousLinearMap.id ℝ E2‖ * ‖v‖ :=
    (L - ContinuousLinearMap.id ℝ E2).le_opNorm v
  rw [_root_.sub_apply, hv, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at h1
  by_contra hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hne
  nlinarith

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The ball `ball(ψ_z(z), ε/4)` of the disc `i`. -/
abbrev p1nsiBall (i : Fin A.nd) : Set E2 :=
  ball (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (ncMU (A.center i))) (A.ε i / 4)

/-- On the ball of the disc, the data of `p1nsiRad_spec` hold at every point. -/
lemma p1nsi_spec_ball {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection ncMU η) (hr : IsRep η v) (hv : ‖v‖ < p1nsiRad hA δ h0 hmono)
    (i : Fin A.nd) {w : E2} (hw : w ∈ p1nsiBall i) :
    (w, s2C (ncMU (A.center i)) η w) ∈ s2Dom (ncMU (A.center i)) ∧
      DifferentiableAt ℝ (s2C (ncMU (A.center i)) η) w ∧
      DifferentiableAt ℝ (s2W (ncMU (A.center i)) η) w ∧
      ‖fderiv ℝ (s2W (ncMU (A.center i)) η) w - ContinuousLinearMap.id ℝ E2‖ < 1 / 2 := by
  obtain ⟨e, hp⟩ := p1nsi_core_of_ball (ncMU (A.center i)) (A.ε_pos i) hw
  have h := p1nsiRad_spec hA δ h0 hmono η v hc hr hv i _ hp
  change sphere3.place (A.center i) (A.ε i) _ = w at e
  rw [e] at h
  exact h

/-- **`W` is injective on the ball of the disc** for sections of norm `< p1nsiRad`: by the mean
value inequality, `‖W w' − W w − (w' − w)‖ ≤ ‖w' − w‖ / 2`. -/
theorem p1nsi_W_injOn {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection ncMU η) (hr : IsRep η v) (hv : ‖v‖ < p1nsiRad hA δ h0 hmono)
    (i : Fin A.nd) : InjOn (s2W (ncMU (A.center i)) η) (p1nsiBall i) := by
  intro w hw w' hw' e
  have hmv := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le'
    (f := s2W (ncMU (A.center i)) η) (φ := ContinuousLinearMap.id ℝ E2) (C := 1 / 2)
    (fun x hx => (p1nsi_spec_ball hA δ h0 hmono hc hr hv i hx).2.2.1)
    (fun x hx => (p1nsi_spec_ball hA δ h0 hmono hc hr hv i hx).2.2.2.le) hw hw'
  rw [e, sub_self, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at hmv
  have h0' : ‖w' - w‖ = 0 := by nlinarith [norm_nonneg (w' - w)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0')).symm

end Inj

/-! ## 4. The equation on the sections: uniqueness and the partial derivative -/

section Eq

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The moving evaluation is the section read in the chart at the disc centre:
`Γ ξ_x(y) = c̃(X(λ))`. -/
lemma p1nsi_rdH_eq (i : Fin A.nd) (q : E2 → ℝ × ℝ) (κ₀ : E2)
    (z : ((ScBanach.const E2).prod (p1H0 hA δ h0 hmono)) 0) :
    p1nsiRdH hA δ h0 hmono i q κ₀ z =
      s2C (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono z.2.1) (p1nsiX i q κ₀ z.1) := rfl

/-- `ex_id(ξ)` at the disc point `y = ψ_z⁻¹(X)` is `ψ_z⁻¹(W(X))` where `(X, c̃ X) ∈ s2Dom z`. -/
lemma p1nsi_ex_eq_W (z : S2) (η : Section E2 sphere3) {x : E2} (hdom : (x, s2C z η x) ∈ s2Dom z) :
    p1SmEx η ((extChartAt 𝓘(ℝ, E2) z).symm x) = (extChartAt 𝓘(ℝ, E2) z).symm (s2W z η x) := by
  rw [p1sr_ex_chart, s2W, s2E_symm z hdom]

/-- The disc point `y(κ₀ + λ)` lies in the ball of the disc when `q(κ₀ + λ)` lies in the open
core. -/
lemma p1nsiX_mem_ball (i : Fin A.nd) {q : E2 → ℝ × ℝ} {κ₀ l : E2}
    (h : (q (κ₀ + l)).1 ^ 2 + ((q (κ₀ + l)).2 - 1 / 2) ^ 2 < 1 / 16) :
    p1nsiX i q κ₀ l ∈ p1nsiBall i :=
  p1nsi_place_mem_ball (ncMU (A.center i)) (A.ε_pos i) h

/-- **Uniqueness of `y♯`**: for a section of norm `< p1nsiRad` and moving points `q` injective
on `Λ₀` with values in the open core, `M_p(ex_id(ξ)(y(κ₀ + λ))) = M_p(ex_id(ξ)(y(κ₀ + λ')))`
forces `λ = λ'`. -/
theorem p1nsi_unique (i : Fin A.nd) {Λ₀ : Set E2} {q : E2 → ℝ × ℝ} (hqi : InjOn q Λ₀)
    (hqc : ∀ κ ∈ Λ₀, (q κ).1 ^ 2 + ((q κ).2 - 1 / 2) ^ 2 < 1 / 16) (κ₀ : E2) (p : p1Conf3)
    {ξ : (p1H0 hA δ h0 hmono) 0} (hξ : ‖ξ‖ < p1nsiRad hA δ h0 hmono) {l l' : E2}
    (hl : l ∈ p1emV Λ₀ κ₀) (hl' : l' ∈ p1emV Λ₀ κ₀)
    (e : p1Mob p (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) (ncMU (p1nsiPt (A := A) i (q (κ₀ + l))))) =
      p1Mob p (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) (ncMU (p1nsiPt (A := A) i (q (κ₀ + l')))))) :
    l = l' := by
  have hs := p1H0Sec_spec hA δ h0 hmono ξ.1
  set η := p1H0Sec hA δ h0 hmono ξ.1
  set z := ncMU (A.center i)
  have hv : ‖ξ.1.1‖ < p1nsiRad hA δ h0 hmono := hξ
  have hb := p1nsiX_mem_ball (A := A) i (hqc _ hl)
  have hb' := p1nsiX_mem_ball (A := A) i (hqc _ hl')
  have hd := (p1nsi_spec_ball hA δ h0 hmono hs.1 hs.2 hv i hb).1
  have hd' := (p1nsi_spec_ball hA δ h0 hmono hs.1 hs.2 hv i hb').1
  have e1 := p1Mob_injective p e
  change p1SmEx η ((extChartAt 𝓘(ℝ, E2) z).symm (p1nsiX i q κ₀ l)) =
    p1SmEx η ((extChartAt 𝓘(ℝ, E2) z).symm (p1nsiX i q κ₀ l')) at e1
  rw [p1nsi_ex_eq_W z η hd, p1nsi_ex_eq_W z η hd'] at e1
  have e2 := congrArg (extChartAt 𝓘(ℝ, E2) z) e1
  rw [(extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z _),
    (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z _)] at e2
  have e3 := p1nsi_W_injOn hA δ h0 hmono hs.1 hs.2 hv i hb hb' e2
  have e4 := congrArg (placeInv (X := sphere3) (A.center i) (A.ε i)) e3
  simp only [p1nsiX, placeInv_place _ (A.ε_pos i).ne'] at e4
  have e5 := hqi hl hl' e4
  exact add_left_cancel e5

/-- `fderiv` of a map with a left inverse near the point is injective. -/
lemma p1nsi_inj_of_leftInv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {a : E}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g (f a)) (h : g ∘ f =ᶠ[𝓝 a] id) :
    Injective (fderiv ℝ f a) := by
  have e : (fderiv ℝ g (f a)).comp (fderiv ℝ f a) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp a hg hf, h.fderiv_eq, fderiv_id]
  intro v w hvw
  have := congrArg (fun L : E →L[ℝ] E => L v) e
  have h' := congrArg (fun L : E →L[ℝ] E => L w) e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h'
  rw [← this, ← h', hvw]

/-- `H(u) = ψ_t(M_p(ψ_z⁻¹ u)) − ψ_t(t)`. -/
def p1nsiH (z t : S2) (p : p1Conf3) (u : E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) t (p1Mob p ((extChartAt 𝓘(ℝ, E2) z).symm u)) - extChartAt 𝓘(ℝ, E2) t t

/-- Its left inverse `v ↦ ψ_z(M_p⁻¹(ψ_t⁻¹(v + ψ_t(t))))`. -/
def p1nsiH' (z t : S2) (p : p1Conf3) (v : E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) z (p1MobInv p ((extChartAt 𝓘(ℝ, E2) t).symm (v + extChartAt 𝓘(ℝ, E2) t t)))

lemma p1nsiH_differentiableAt (z t : S2) (p : p1Conf3) {u : E2}
    (hu : p1Mob p ((extChartAt 𝓘(ℝ, E2) z).symm u) ∈ (extChartAt 𝓘(ℝ, E2) t).source) :
    DifferentiableAt ℝ (p1nsiH z t p) u := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun u => extChartAt 𝓘(ℝ, E2) t (p1Mob p ((extChartAt 𝓘(ℝ, E2) z).symm u))) u := by
    refine (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) ?_).comp u
      ((contMDiff_p1Mob_left p).comp (contMDiff_s2_symm z) u)
    rw [← extChartAt_source 𝓘(ℝ, E2)]
    exact hu
  exact ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)).sub_const _

lemma p1nsiH'_differentiableAt (z t : S2) (p : p1Conf3) {v : E2}
    (hv : p1MobInv p ((extChartAt 𝓘(ℝ, E2) t).symm (v + extChartAt 𝓘(ℝ, E2) t t)) ∈
      (extChartAt 𝓘(ℝ, E2) z).source) :
    DifferentiableAt ℝ (p1nsiH' z t p) v := by
  have h0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun v : E2 => v + extChartAt 𝓘(ℝ, E2) t t) v :=
    (contDiff_id.add contDiff_const).contMDiff v
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1nsiH' z t p) v := by
    refine (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) ?_).comp v
      ((contMDiff_p1MobInv_left p).comp (contMDiff_s2_symm t) |>.contMDiffAt.comp v h0)
    rw [← extChartAt_source 𝓘(ℝ, E2)]
    exact hv
  exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)

/-- **`DH` is injective** at points mapped into the chart at `t`. -/
lemma p1nsiH_inj (z t : S2) (p : p1Conf3) {u : E2}
    (hu : p1Mob p ((extChartAt 𝓘(ℝ, E2) z).symm u) ∈ (extChartAt 𝓘(ℝ, E2) t).source) :
    Injective (fderiv ℝ (p1nsiH z t p) u) := by
  set ψz := extChartAt 𝓘(ℝ, E2) z
  set ψt := extChartAt 𝓘(ℝ, E2) t
  have hleft : ∀ u', p1Mob p (ψz.symm u') ∈ ψt.source → p1nsiH' z t p (p1nsiH z t p u') = u' := by
    intro u' hu'
    simp only [p1nsiH', p1nsiH, sub_add_cancel]
    change ψz (p1MobInv p (ψt.symm (ψt (p1Mob p (ψz.symm u'))))) = u'
    rw [ψt.left_inv hu', p1MobInv_p1Mob, ψz.right_inv (s2_mem_target z u')]
  have hopen : ∀ᶠ u' in 𝓝 u, p1Mob p (ψz.symm u') ∈ ψt.source :=
    (((contMDiff_p1Mob_left p).comp
      (contMDiff_s2_symm z)).continuous.continuousAt).preimage_mem_nhds
        ((isOpen_extChartAt_source t).mem_nhds hu)
  refine p1nsi_inj_of_leftInv (p1nsiH_differentiableAt z t p hu)
    (p1nsiH'_differentiableAt z t p ?_) ?_
  · simp only [p1nsiH, sub_add_cancel]
    change p1MobInv p (ψt.symm (ψt (p1Mob p (ψz.symm u)))) ∈ ψz.source
    rw [ψt.left_inv hu, p1MobInv_p1Mob]
    exact s2_symm_mem_source z u
  · filter_upwards [hopen] with u' hu'
    exact hleft u' hu'

/-- **`DX` is injective**: `X = place ∘ q ∘ (κ₀ + ·)` with `Dq` injective. -/
lemma p1nsiX_hasFDerivAt_inj (i : Fin A.nd) {Λ₀ : Set E2} (hΛ : IsOpen Λ₀) {q : E2 → ℝ × ℝ}
    (hq : ContDiffOn ℝ ∞ q Λ₀) (hqd : ∀ κ ∈ Λ₀, Injective (fderiv ℝ q κ)) (κ₀ : E2) {l : E2}
    (hl : l ∈ p1emV Λ₀ κ₀) :
    DifferentiableAt ℝ (p1nsiX i q κ₀) l ∧ Injective (fderiv ℝ (p1nsiX i q κ₀) l) := by
  have hqa : DifferentiableAt ℝ q (κ₀ + l) :=
    (hq.contDiffAt (hΛ.mem_nhds hl)).differentiableAt (by simp)
  have hsh : HasFDerivAt (fun l' : E2 => κ₀ + l') (ContinuousLinearMap.id ℝ E2) l :=
    (hasFDerivAt_id l).const_add κ₀
  have hpl : DifferentiableAt ℝ (sphere3.place (A.center i) (A.ε i)) (q (κ₀ + l)) :=
    (contDiff_place (X := sphere3) (A.center i) (A.ε i)).differentiable (by simp) _
  have hX : HasFDerivAt (p1nsiX i q κ₀)
      ((fderiv ℝ (sphere3.place (A.center i) (A.ε i)) (q (κ₀ + l))).comp
        ((fderiv ℝ q (κ₀ + l)).comp (ContinuousLinearMap.id ℝ E2))) l :=
    hpl.hasFDerivAt.comp l (hqa.hasFDerivAt.comp l hsh)
  refine ⟨hX.differentiableAt, ?_⟩
  rw [hX.fderiv]
  have hpi : Injective (fderiv ℝ (sphere3.place (A.center i) (A.ε i)) (q (κ₀ + l))) := by
    refine p1nsi_inj_of_leftInv hpl
      ((contDiff_placeInv (X := sphere3) (A.center i) (A.ε i)).differentiable (by simp) _) ?_
    exact Eventually.of_forall fun p => placeInv_place _ (A.ε_pos i).ne' p
  exact hpi.comp ((hqd _ hl).comp injective_id)

/-- **The partial derivative along `λ` of the equation at a solution is injective**: for a
section of norm `< p1nsiRad`, moving points with injective derivative and values in the open core,
and `λ` with `M_{p(π)}(ex_id(ξ)(y(κ₀ + λ))) = t`, the map `λ' ↦ p1nsiFq(…)((π, ξ), λ')` has an
injective derivative at `λ`. -/
theorem p1nsi_inj (i : Fin A.nd) {Λ₀ : Set E2} (hΛ : IsOpen Λ₀) {q : E2 → ℝ × ℝ}
    (hq : ContDiffOn ℝ ∞ q Λ₀) (hqd : ∀ κ ∈ Λ₀, Injective (fderiv ℝ q κ))
    (hqc : ∀ κ ∈ Λ₀, (q κ).1 ^ 2 + ((q κ).2 - 1 / 2) ^ 2 < 1 / 16) (κ₀ : E2) (t : S2)
    (p₀ : p1Conf3) {x : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0}
    (hξ : ‖x.2‖ < p1nsiRad hA δ h0 hmono) {l : E2} (hl : l ∈ p1emV Λ₀ κ₀)
    (hsol : p1Mob (p1nsiCf p₀ x.1)
      (p1SmEx (p1H0Sec hA δ h0 hmono x.2.1) (ncMU (p1nsiPt (A := A) i (q (κ₀ + l))))) = t) :
    ∃ L : E2 →L[ℝ] E2, HasFDerivAt (fun l' => p1nsiFq (p1nsiRdH hA δ h0 hmono i q κ₀)
      (p1nsiPhi (ncMU (A.center i)) t p₀ (p1nsiX i q κ₀)) (x, l')) L l ∧ Injective L := by
  have hs := p1H0Sec_spec hA δ h0 hmono x.2.1
  set η := p1H0Sec hA δ h0 hmono x.2.1
  set z := ncMU (A.center i)
  set p := p1nsiCf p₀ x.1
  have hv : ‖x.2.1.1‖ < p1nsiRad hA δ h0 hmono := hξ
  set X := p1nsiX i q κ₀
  have hBo : IsOpen (p1emV Λ₀ κ₀) := hΛ.preimage (continuous_const.add continuous_id)
  have hXc : ContinuousAt X l :=
    ((p1nsiX_contDiffOn (A := A) i hq κ₀).contDiffAt (hBo.mem_nhds hl)).continuousAt
  have hb := p1nsiX_mem_ball (A := A) i (hqc _ hl)
  obtain ⟨hdom, hcd, hWd, hWn⟩ := p1nsi_spec_ball hA δ h0 hmono hs.1 hs.2 hv i hb
  obtain ⟨hXd, hXi⟩ := p1nsiX_hasFDerivAt_inj (A := A) i hΛ hq hqd κ₀ hl
  -- the value of `W(X l)` is mapped to `t`
  have hWt : p1Mob p ((extChartAt 𝓘(ℝ, E2) z).symm (s2W z η (X l))) = t := by
    rw [← p1nsi_ex_eq_W z η hdom]
    exact hsol
  have hsrc : p1Mob p ((extChartAt 𝓘(ℝ, E2) z).symm (s2W z η (X l))) ∈
      (extChartAt 𝓘(ℝ, E2) t).source := by
    rw [hWt]; exact mem_extChartAt_source t
  -- the equation is `H ∘ W ∘ X` near `l`
  have hev : (fun l' => p1nsiFq (p1nsiRdH hA δ h0 hmono i q κ₀)
      (p1nsiPhi z t p₀ X) (x, l')) =ᶠ[𝓝 l] p1nsiH z t p ∘ s2W z η ∘ X := by
    have h1 : ∀ᶠ u in 𝓝 (X l), ncM_localAddition.ex ⟨(extChartAt 𝓘(ℝ, E2) z).symm u,
        η ((extChartAt 𝓘(ℝ, E2) z).symm u)⟩ = (extChartAt 𝓘(ℝ, E2) z).symm (s2W z η u) :=
      s2W_eventually z η hdom hcd.continuousAt
    filter_upwards [hXc.eventually h1] with l' hl'
    have hl'' : p1SmEx η (ncMU (p1nsiPt (A := A) i (q (κ₀ + l')))) =
        (extChartAt 𝓘(ℝ, E2) z).symm (s2W z η (X l')) := hl'
    rw [p1nsi_Fq_eq]
    dsimp only
    rw [hl'']
    rfl
  have hH := (p1nsiH_differentiableAt z t p hsrc).hasFDerivAt
  have hcomp := hH.comp l (hWd.hasFDerivAt.comp l hXd.hasFDerivAt)
  refine ⟨_, hcomp.congr_of_eventuallyEq hev, ?_⟩
  exact (p1nsiH_inj z t p hsrc).comp
    ((p1nsi_injective_of_near_id (L := fderiv ℝ (s2W z η) (X l)) (by linarith)).comp hXi)

end Eq

/-! ## 5. The point `y♯` is sc-smooth -/

section Main

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `G((π, ξ), λ) = M_{p(π)}(ex_id(ξ)(y(κ₀ + λ)))`. -/
def p1nsiGv (i : Fin A.nd) (q : E2 → ℝ × ℝ) (κ₀ : E2) (p₀ : p1Conf3)
    (w : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 × E2) : S2 :=
  p1Mob (p1nsiCf p₀ w.1.1)
    (p1SmEx (p1H0Sec hA δ h0 hmono w.1.2.1) (ncMU (p1nsiPt (A := A) i (q (κ₀ + w.2)))))

/-- **`G` is continuous on level `0`**, for `π` in the chart target and `κ₀ + λ ∈ Λ₀`. -/
theorem p1nsiGv_continuousOn (i : Fin A.nd) {Λ₀ : Set E2} (hΛ : IsOpen Λ₀) (κ₀ : E2)
    {q : E2 → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD) (p₀ : p1Conf3) :
    ContinuousOn (p1nsiGv hA δ h0 hmono i q κ₀ p₀)
      ({x | x.1 ∈ (extChartAt p1I3 p₀).target} ×ˢ p1emV Λ₀ κ₀) := by
  have hRd := ((p1nsi_rdH_isScSmooth hA δ h0 hmono i hΛ κ₀ hq hρ hqρ hD) 0).continuousOn_base
  have e : p1nsiGv hA δ h0 hmono i q κ₀ p₀ = fun w => p1Mob (p1nsiCf p₀ w.1.1)
      (s2Ex (ncMU (A.center i)) (p1nsiX i q κ₀ w.2,
        p1nsiRdH hA δ h0 hmono i q κ₀ (w.2, w.1.2))) := by
    funext w
    rw [p1nsi_rdH_eq, s2Ex_s2C]
    rfl
  rw [e]
  have hT := p1nsi_continuousOn_triple (P := E2 × E2 × E2) (Ev := E2) hRd
  have hΨ : ContinuousOn (fun v : (E2 × E2 × E2) × E2 × E2 =>
      p1Mob (p1nsiCf p₀ v.1) (s2Ex (ncMU (A.center i)) (p1nsiX i q κ₀ v.2.1, v.2.2)))
      {v | v.1 ∈ (extChartAt p1I3 p₀).target ∧ v.2.1 ∈ p1emV Λ₀ κ₀} :=
    (contMDiff_p1Mob.comp_contMDiffOn (p1nsi_contMDiffOn_pair (z := ncMU (A.center i))
      (p₀ := p₀) (p1nsiX_contDiffOn (A := A) i hq κ₀))).continuousOn
  have hc := hΨ.comp (hT.mono fun w (hw : w ∈ {x : ((ScBanach.const (E2 × E2 × E2)).prod
    (p1H0 hA δ h0 hmono)) 0 × E2 | x.1.1 ∈ (extChartAt p1I3 p₀).target} ∩ {w | w.2 ∈ p1emV Λ₀ κ₀})
      => hw.2) (fun w hw => ⟨hw.1, hw.2⟩)
  refine (hc.mono fun w hw => ⟨hw.1, hw.2⟩).congr fun w _ => ?_
  rfl

/-- **The point `y♯` of the smooth chart is sc-smooth**: let `q` be moving strip coordinates of
the disc `i`, `C^∞`, injective, with injective derivative and values in the open disc core
(`r² < 1/16`) on an open `Λ₀`, `K ⊆ {λ | κ₀ + λ ∈ Λ₀}` compact, `t ∈ S²`, and `O` an open set of
`(ℝ²)³ ⊕ H₀` of points with `π` in the chart target at `p₀` and `‖ξ‖ < p1nsiRad`.  If `g` maps `O`
into `K` and solves `M_{p(π)}(ex_id(ξ)(y(κ₀ + g(π, ξ)))) = t`, then `g` is sc-smooth on `O`. -/
theorem p1nsi_sharp_of_sol (i : Fin A.nd) {Λ₀ : Set E2} (hΛ : IsOpen Λ₀) (κ₀ : E2)
    {q : E2 → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) (hqi : InjOn q Λ₀)
    (hqd : ∀ κ ∈ Λ₀, Injective (fderiv ℝ q κ))
    (hqc : ∀ κ ∈ Λ₀, (q κ).1 ^ 2 + ((q κ).2 - 1 / 2) ^ 2 < 1 / 16)
    {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ)
    (hD : ball q₀ (2 * ρ) ⊆ discD) {K : Set E2} (hK : IsCompact K) (hKΛ : K ⊆ p1emV Λ₀ κ₀)
    (t : S2) (p₀ : p1Conf3)
    {O : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0)} (hO : IsOpen O)
    (hOt : ∀ x ∈ O, x.1 ∈ (extChartAt p1I3 p₀).target)
    (hOr : ∀ x ∈ O, ‖x.2‖ < p1nsiRad hA δ h0 hmono)
    {g : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 → (ScBanach.const E2) 0}
    (hgK : ∀ x ∈ O, g x ∈ K) (hFg : ∀ x ∈ O, p1nsiGv hA δ h0 hmono i q κ₀ p₀ (x, g x) = t) :
    IsScSmooth (F := ScBanach.const E2) O g := by
  have hcont : ContinuousOn g O := by
    refine p1nsi_continuousOn_of_unique hK ((p1nsiGv_continuousOn hA δ h0 hmono i hΛ κ₀ hq hρ
      hqρ hD p₀).mono fun w hw => ⟨hOt _ hw.1, hKΛ hw.2⟩) hgK hFg fun x hx l hl e => ?_
    exact p1nsi_unique hA δ h0 hmono i hqi hqc κ₀ _ (hOr x hx) (hKΛ hl) (hKΛ (hgK x hx))
      (e.trans (hFg x hx).symm)
  refine p1nsi_sharp_concrete hA δ h0 hmono i hΛ κ₀ hq hρ hqρ hD t p₀ hO hcont
    (fun x hx => ⟨hKΛ (hgK x hx), hOt x hx, hKΛ (hgK x hx), ?_⟩) hFg fun x hx => ?_
  · change p1Mob (p1nsiCf p₀ x.1) (s2Ex (ncMU (A.center i))
      (sphere3.place (A.center i) (A.ε i) (q (κ₀ + g x)), tangentCoordChange 𝓘(ℝ, E2)
        (ncMU (p1nsiPt (A := A) i (q (κ₀ + g x)))) (ncMU (A.center i))
        (ncMU (p1nsiPt (A := A) i (q (κ₀ + g x))))
        (p1H0Ev hA δ h0 hmono (p1nsiPt (A := A) i (q (κ₀ + g x))) x.2.1))) ∈ _
    rw [p1nsi_s2Ex_tcc]
    have h := hFg x hx
    change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hA δ h0 hmono x.2.1)
      (ncMU (p1nsiPt (A := A) i (q (κ₀ + g x))))) = t at h
    change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hA δ h0 hmono x.2.1)
      (ncMU (p1nsiPt (A := A) i (q (κ₀ + g x))))) ∈ _
    rw [h]
    exact mem_extChartAt_source t
  · exact p1nsi_inj hA δ h0 hmono i hΛ hq hqd hqc κ₀ t p₀ (hOr _ hx) (hKΛ (hgK _ hx)) (hFg _ hx)

end Main

/-! ## 6. Witness -/

section Witness

/-- **The hypotheses on the moving points are satisfiable**: `q = p1nsiWq` on the unit ball of
`ℝ²` is `C^∞`, injective, with injective derivative and values in the open core, and
`closedBall 0 (1/2)` is a compact subset of the parameters. -/
theorem p1nsi_wq_hyp2 :
    ContDiffOn ℝ ∞ p1nsiWq (ball 0 1) ∧ InjOn p1nsiWq (ball 0 1) ∧
      (∀ κ ∈ ball (0 : E2) 1, Injective (fderiv ℝ p1nsiWq κ)) ∧
      (∀ κ ∈ ball (0 : E2) 1, (p1nsiWq κ).1 ^ 2 + ((p1nsiWq κ).2 - 1 / 2) ^ 2 < 1 / 16) ∧
      IsCompact (closedBall (0 : E2) (1 / 2)) ∧
        closedBall (0 : E2) (1 / 2) ⊆ p1emV (ball 0 1) 0 := by
  obtain ⟨h1, -, -, h4⟩ := p1nsi_wq_hyp
  set L : E2 →L[ℝ] ℝ × ℝ := ((1 / 32 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).prod
    ((1 / 32 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) with hL
  have hD : ∀ κ, HasFDerivAt p1nsiWq L κ := by
    intro κ
    have e : p1nsiWq = fun κ => ((0 : ℝ), (1 / 2 : ℝ)) + L κ := by
      funext κ
      simp only [p1nsiWq, hL, ContinuousLinearMap.prod_apply, FunLike.coe_smul,
        Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, Prod.mk_add_mk, zero_add]
      congr 1 <;> ring
    rw [e]
    exact L.hasFDerivAt.const_add _
  refine ⟨h1, h4.injOn, fun κ _ => ?_, fun κ hκ => ?_, isCompact_closedBall _ _, fun κ hκ => ?_⟩
  · rw [(hD κ).fderiv]
    intro a b hab
    simp only [hL, ContinuousLinearMap.prod_apply, FunLike.coe_smul,
      Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, Prod.mk.injEq] at hab
    ext j
    fin_cases j
    · simpa using hab.1
    · simpa using hab.2
  · rw [mem_ball, dist_zero_right] at hκ
    have hk : ∀ j : Fin 2, |κ j| < 1 := fun j =>
      lt_of_le_of_lt (by simpa using PiLp.norm_apply_le κ j) hκ
    have h0 := abs_lt.1 (hk 0)
    have h1' := abs_lt.1 (hk 1)
    simp only [p1nsiWq]
    nlinarith
  · change 0 + κ ∈ ball (0 : E2) 1
    rw [zero_add]
    exact closedBall_subset_ball (by norm_num) hκ

/-- **The radius of injectivity is positive** for every atlas (`p1nsi_exists_rad`). -/
theorem p1nsiRad_witness {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : 0 < p1nsiRad hA δ h0 hmono :=
  p1nsiRad_pos hA δ h0 hmono

end Witness

end GWMemoir
