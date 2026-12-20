import GWMemoir.P1Prop13

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the field `nodal` at nodal points, glued targets

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points), for the family `P1GData2` (`GWMemoir.P1Glob2T3`): the part of
`P1p12NodalNod` (`GWMemoir.P1Prop12`) whose targets are glued points.

Let `o ∉ V_i` be a point of a nodal chart `Ψ_i` over the nodal strata, and let
`π : O_i → P` be its gluing parameters (`a` for `N_{s,j}`, `(λ, a)` for `T_j`, `(a₁, a₂)` for
`C_{s,j}`; `P` finite-dimensional) and `ν = ‖η‖` the norm of its section part.  The
neighbourhood is `U = {‖π − π(o)‖ < ε, ν < r''}`.  For `p_n ∈ U`, `q_n → q` glued with
`Ψ_i(p_n) ≅ Ψ_{i'}(q_n)`, the objects are represented at points `z_n → z` of the model at the
centre `C'` of `q` (`P1g10CChartsOne`); a subsequence of the parameters `π(p_n)` converges to
some `a` with `‖a − π(o)‖ ≤ ε`.

* `a` nodal: bubbling, uniform in the parameters (`p1p15_bub_N`, `p1p15_bub_T`,
  `p1p15_bub_C`), excludes representations near `z`;
* `a` glued: the limit `z` represents an object of `Ψ_i` (inverse gluing at the limit,
  `P1p15InvLimAt`, the analogue in the models at smooth centres of `p1prop8_mem_of_lim`,
  `p1prop10_mem_of_lim`, `p1prop11_mem_of_lim`).

## Main results

* `P1p15InvLimAt`, `P1p15BubAt`, **`p1p15_closedOff`**: the closure condition for targets with
  local charts into the models at smooth centres, from parameter compactness, bubbling and inverse
  gluing at limits;
* **`p1p15_bub_N`**, **`p1p15_bub_T`**, **`p1p15_bub_C`**: bubbling against a ball of the model at
  any centre, uniform in the gluing parameters;
* `P1p15InvLim`, `P1p15InvLimFam`: inverse gluing at limits at the nodal points of the charts;
* **`p1p15_nodGl_N`**, **`p1p15_nodGl_T`**, **`p1p15_nodGl_C`**, **`p1p15_nodGl`**: the part of
  `P1p12NodalNod` with glued targets, from `P1p15InvLimFam`;
* `P1p15NodZ`, **`p1p15_nodalNod`**: `P1p12NodalNod` from `P1p15InvLimFam` and its part with
  nodal targets `P1p15NodZ`; `p1p15_nod` on every `F : P1FinFam`; witnesses `p1p15_nodZ_of`,
  `p1p15_nodZ_of_322` (from Theorem 3.22), `p1p15_invLim_nil`, `p1p15_nodZ_nil`.

Not proved here: `P1p15InvLimFam` (inverse gluing at limits in the models at smooth centres)
and `P1p15NodZ` (the targets over the nodal strata).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The closure condition from parameter compactness -/

section Abs

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ Φ' : (t4gCat Ob haut).Uniformizer} {P : Type} [MetricSpace P] [ProperSpace P]

/-- **Inverse gluing at limits at the parameter value `a`**: if the objects `Ψ(p_n)`,
`ν(p_n) ≤ r`, `π(p_n) → a`, are represented at points `z_n → z₀` of the model at a smooth centre
`C'`, then every stable map represented at `z₀` is isomorphic to an object of `Ψ`. -/
def P1p15InvLimAt (π : Φ.O → P) (ν : Φ.O → ℝ) (r : ℝ) (a : P) : Prop :=
  ∀ (C' : P1ggCentre) (R' : ℝ) (ps : ℕ → Φ.O) (z : ℕ → p1ggcO C'.W R') (z₀ : p1ggcO C'.W R')
    (α₀ : StableMap omS2 3 3 d), (∀ n, ν (ps n) ≤ r) →
    (∀ᶠ n in atTop, p1ggcRep C' R' (Φ.obj (ps n)).1 (z n)) → Tendsto z atTop (𝓝 z₀) →
    Tendsto (fun n => π (ps n)) atTop (𝓝 a) → p1ggcRep C' R' α₀ z₀ →
    ∃ p : Φ.O, Nonempty (StableMap.Iso (Φ.obj p).1 α₀)

/-- **Bubbling at the parameter value `a`**: for every point `x₀` of the model at a smooth centre
there is `ρ > 0` such that the objects at the points with parameters near `a` are represented
at no point `z` with `‖z − x₀‖ < ρ`. -/
def P1p15BubAt (π : Φ.O → P) (a : P) : Prop :=
  ∀ (C' : P1ggCentre) (x₀ : C'.W 0), ∃ ρ > 0, ∀ᶠ b in 𝓝 a, ∀ p : Φ.O, π p = b →
    ∀ (R : ℝ) (z : p1ggcO C'.W R), ‖z.down.1 - x₀‖ < ρ → ¬ p1ggcRep C' R (Φ.obj p).1 z

/-- **The closure condition from parameter compactness**: if every parameter value `a` with
`‖a − π(o)‖ ≤ ε` is either a bubbling value (`a ∈ Z`) or a value with inverse gluing at limits,
and every `q ∉ S` of `Ψ'` has a local chart into the model at a smooth centre, then
`T4gClosedOff Ψ Ψ' S U` for `U = {‖π − π(o)‖ < ε, ν < r}`. -/
theorem p1p15_closedOff [FirstCountableTopology Φ'.O] {π : Φ.O → P} {ν : Φ.O → ℝ} {Z : Set P}
    {o : Φ.O} {ε r : ℝ} (hB : ∀ a ∈ closedBall (π o) ε, a ∈ Z → P1p15BubAt π a)
    (hI : ∀ a ∈ closedBall (π o) ε, a ∉ Z → P1p15InvLimAt π ν r a)
    {S : Set Φ'.O} (HS : ∀ q, q ∉ S → ∃ C' : P1ggCentre, P1gcChartAt C' Φ' q) :
    T4gClosedOff Φ Φ' S (π ⁻¹' ball (π o) ε ∩ ν ⁻¹' Iio r) := by
  refine p1p12_closedOff_of_seq fun q hqS hE p q' hpU hiso hq => ?_
  obtain ⟨C', R', hR', W', τ₀', g₀', hqW', hd', hr'⟩ := HS q hqS
  have hτq : Tendsto (fun n => τ₀' (q' n)) atTop (𝓝 (τ₀' q)) :=
    (hd'.isScSmoothOn.continuousOn.continuousAt (hd'.isOpen_source.mem_nhds hqW')).tendsto.comp
      hq
  have hz' : ∀ᶠ n in atTop, p1ggcRep C' R' (Φ.obj (p n)).1 (τ₀' (q' n)) := by
    filter_upwards [hq.eventually (hd'.isOpen_source.mem_nhds hqW')] with n hn
    exact p1ggc_rep_of_iso (hiso n).some (hr' _ hn)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_closedBall (π o) ε).tendsto_subseq
    (x := fun n => π (p n)) fun n => ball_subset_closedBall (hpU n).1
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  by_cases haZ : a ∈ Z
  · obtain ⟨ρ, hρ, hev⟩ := hB a ha haZ C' (τ₀' q).down.1
    have hd : Tendsto (fun n => (τ₀' (q' n)).down.1) atTop (𝓝 (τ₀' q).down.1) :=
      (p1g10_continuous_down.tendsto _).comp hτq
    have hclose : ∀ᶠ n in atTop, ‖(τ₀' (q' n)).down.1 - (τ₀' q).down.1‖ < ρ := by
      filter_upwards [hd.eventually (Metric.ball_mem_nhds _ hρ)] with n hn
      rwa [dist_eq_norm] at hn
    obtain ⟨n, h1, h2, h3⟩ :=
      ((hlim.eventually hev).and ((hφt.eventually hclose).and (hφt.eventually hz'))).exists
    exact h1 (p (φ n)) rfl R' _ h2 h3
  · obtain ⟨p₀, ⟨f⟩⟩ := hI a ha haZ C' R' (p ∘ φ) (fun n => τ₀' (q' (φ n))) (τ₀' q)
      (Φ'.obj q).1 (fun n => (hpU (φ n)).2.le) (hφt.eventually hz') (hτq.comp hφt) hlim
      (hr' q hqW')
    exact (hE p₀).false f

/-- **The neighbourhood `U` is open and contains `o`** when `ν(o) < r` and `ε > 0`. -/
lemma p1p15_isOpen_U {π : Φ.O → P} {ν : Φ.O → ℝ} (hπ : Continuous π) (hν : Continuous ν)
    {o : Φ.O} {ε r : ℝ} (hε : 0 < ε) (hνo : ν o < r) :
    IsOpen (π ⁻¹' ball (π o) ε ∩ ν ⁻¹' Iio r) ∧ o ∈ π ⁻¹' ball (π o) ε ∩ ν ⁻¹' Iio r :=
  ⟨(isOpen_ball.preimage hπ).inter (isOpen_Iio.preimage hν), mem_ball_self hε, hνo⟩

end Abs

/-! ## 2. Bubbling, uniform in the gluing parameters -/

section Bub

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **Bubbling at `N_{s,j}`, uniform in `a`**: for every point `x₀` of the model at a centre there
are `ρ, a₀ > 0` such that no object at a point with `|a| < a₀` is represented at a point `z` with
`‖z − x₀‖ < ρ` (the argument of `p1p12_bub_N`, with the neighbourhood `{|a| < a₀}`). -/
theorem p1p15_bub_N (s : Fin 3) (j : Fin nN)
    (hmid : D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) (C : P1ggCentre)
    (x₀ : C.W 0) : ∃ ρ > 0, ∃ a₀ > 0, ∀ x : (p1g2Psi D (.N s j)).O, ‖x.down.1.1‖ < a₀ →
      ∀ (R : ℝ) (z : p1ggcO C.W R), ‖z.down.1 - x₀‖ < ρ →
        ¬ p1ggcRep C R ((p1g2Psi D (.N s j)).obj x).1 z := by
  obtain ⟨η₀, hc₀, hr₀⟩ := S2Deg.deg_exists_rep C.hu C.hA C.δ C.h0 C.hmono x₀
  have hv₀ := p1g10_continuous_ex C.hu.continuous hc₀
  have hK := p1g10K_nonneg C.hu C.A C.hA
  set K := p1g10KC C
  set m := p1NMain s
  set c₀ := p1Pt (D.cN s j) 0
  set c₁ := p1Pt (D.cN s j) 1
  set v₀ : S2 → S2 := fun y => ncM_localAddition.ex ⟨C.u y, η₀ y⟩ with hv₀def
  have hKb : ∀ {g : ℝ}, 0 < g → ∀ {t : ℝ}, 0 ≤ t → t < g / (K + 1) → K * t < g := by
    intro g hg t ht htg
    have h1 : K * t ≤ K * (g / (K + 1)) := mul_le_mul_of_nonneg_left htg.le hK
    have h2 : K * (g / (K + 1)) < g := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hNc : p1propNc D s j m = c₀ := if_pos rfl
  by_cases hcase : v₀ (pt m) = c₁
  · -- the value at the main marked point
    set gap := dist c₁ c₀ - D.εN
    have hgap : 0 < gap := by simp only [gap]; linarith
    refine ⟨gap / (K + 1), by positivity, 1, one_pos, fun x _ R z hz hrep => ?_⟩
    obtain ⟨η, hc, hr⟩ := hrep.1
    have hev := p1prop_N_ev D s j x m
    rw [p1p12_rep_marked hrep hc hr m, hNc] at hev
    have hd := p1p12_dist_ex hc₀ hr₀ hc hr (pt m)
    have hKt := hKb hgap (norm_nonneg _) hz
    have hd' : dist (ncM_localAddition.ex ⟨C.u (pt m), η (pt m)⟩) c₁ ≤ K * ‖z.down.1 - x₀‖ := by
      rw [← hcase]; exact hd
    have htri := dist_triangle_left c₁ c₀ (ncM_localAddition.ex ⟨C.u (pt m), η (pt m)⟩)
    have hgd : gap = dist c₁ c₀ - D.εN := rfl
    linarith
  · set g := dist (v₀ (pt m)) c₁
    have hg : 0 < g := dist_pos.2 hcase
    obtain ⟨δ', hδ', hcont⟩ := Metric.continuous_iff.1 hv₀ (pt m) (g / 3) (by positivity)
    obtain ⟨a₀, ha₀, hW⟩ := p1prop_mobInv_W s hδ'
    refine ⟨g / 3 / (K + 1), by positivity, a₀, ha₀, fun x hx R z hz hrep => ?_⟩
    by_cases ha0 : x.down.1.1 = 0
    · exact (p1nst_isEmpty_zero (β := stdCutoff) (hβ := isCutoff_stdCutoff) s (D.hRN s j)
        x.down ha0 (p1p12_rep_nodes hrep)).false (StableMap.Iso.refl _)
    obtain ⟨η, hc, hr⟩ := hrep.1
    set y := p1MobInv (p1nstWx s x.down ha0) (-pt 2)
    have hy : dist y (pt m) < δ' := hW _ ha0 (p1nst_half _ _ _ _ _ _ _ _ _ x.down) hx
    have e := p1p12_N_read D s j x ha0 hrep hc hr
    have h1 : dist (v₀ y) (v₀ (pt m)) < g / 3 := hcont y hy
    have h2 := p1p12_dist_ex hc₀ hr₀ hc hr y
    rw [e] at h2
    have hKt := hKb (g := g / 3) (by positivity) (norm_nonneg _) hz
    have h3 := dist_triangle (v₀ (pt m)) (v₀ y) c₁
    have h4 : dist (v₀ y) c₁ ≤ K * ‖z.down.1 - x₀‖ := by rw [dist_comm]; exact h2
    have h5 : dist (v₀ (pt m)) (v₀ y) < g / 3 := by rw [dist_comm]; exact h1
    have hgd : g = dist (v₀ (pt m)) c₁ := rfl
    linarith

/-- **Bubbling at `T_j`, uniform in `(λ, a)`**: for a value `λ_s` with `P1TripLam l (κ₀ + λ_s)`
and every point `x₀` of the model at a centre there are `ρ, η > 0` such that no object at a
point with `|a| < η`, `|λ − λ_s| < η` is represented at a point `z` with `‖z − x₀‖ < ρ` (the
argument of `p1p12_bub_T`). -/
theorem p1p15_bub_T (j : Fin nT) {ls : ℂ} (hs : P1TripLam (D.lT j) (D.κT j + ls))
    (C : P1ggCentre) (x₀ : C.W 0) : ∃ ρ > 0, ∃ η > 0, ∀ q' : (p1g2Psi D (.T j)).O,
      ‖p1propTa D j q'‖ < η → ‖p1propTl D j q' - ls‖ < η →
      ∀ (R : ℝ) (z : p1ggcO C.W R), ‖z.down.1 - x₀‖ < ρ →
        ¬ p1ggcRep C R ((p1g2Psi D (.T j)).obj q').1 z := by
  set c := D.cT j
  have hg0 : 0 < dist (p1Pt c 0) (p1Pt c 1) :=
    dist_pos.2 fun e => absurd (p1Pt_injective c e) (by decide)
  obtain ⟨ρ, hρ, δ', hδ', hequi⟩ := p1p12_equi x₀ hg0
  obtain ⟨η, hη, hW⟩ := p1prop_mobInv_T hs hδ'
  refine ⟨ρ, hρ, η, hη, fun q' hqa hql R z hz hrep => ?_⟩
  have hs' := p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
    (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
    (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
    (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q'
  by_cases ha0 : p1propTa D j q' = 0
  · exact (p1tst_isEmpty_zero hs' (D.hRT j) (p1tstX q') ha0
      (p1p12_rep_nodes hrep)).false (StableMap.Iso.refl _)
  obtain ⟨ηz, hc, hr⟩ := hrep.1
  have hu := p1p12_rep_sph
    ((p1TripObjF_dom_ne hs' (D.hRT j) (p1tstX q') ha0).trans (p1TripDomSaF_eq_sph _ _ hs'))
    (p1TripObj_ne_dom_u hs' (D.hRT j) (p1tstX q') ha0).2 (p1tstWx hs' (p1tstX q') ha0)
    (p1Pt_p1tstW ha0 (p1to_half (p1tstX q')) hs') hrep hc hr
  have e0 := hu (p1MobInv (p1tstWx hs' (p1tstX q') ha0) (pt 0))
  rw [p1Mob_p1MobInv] at e0
  replace e0 := e0.trans (p1prop_nstU_e0 (p1tstX q') ha0 (p1to_eta_zero D.CT D.hle D.hE _))
  have e1 := hu (p1MobInv (p1tstWx hs' (p1tstX q') ha0) (-pt 2))
  rw [p1Mob_p1MobInv] at e1
  replace e1 := e1.trans (p1prop_nstU_sig (p1tstX q') ha0)
  have hd := hW (p1propTa D j q') (D.κT j + p1propTl D j q') ha0 (p1to_half (p1tstX q')) hs'
    hqa (by rw [add_sub_add_left_eq_sub]; exact hql)
  have h := hequi R z hz ηz hc hr _ _ hd
  exact lt_irrefl _ (lt_of_eq_of_lt (congrArg₂ dist e0.symm e1.symm) h)

/-- **Bubbling at `C_{s,j}`, uniform in `(a₁, a₂)`**: for a value `b` with `b₁ = 0` or `b₂ = 0`,
`|b₂| < 1/2`, and every point `x₀` of the model at a centre there are `ρ, η > 0` such that no
object at a point with `|a₁ − b₁|, |a₂ − b₂| < η` is represented at a point `z` with
`‖z − x₀‖ < ρ` (the argument of `p1p12_bub_C`). -/
theorem p1p15_bub_C (s : Fin 3) (j : Fin nC) {b : ℂ × ℂ} (hb₂ : ‖b.2‖ < 1 / 2)
    (hb0 : b.1 = 0 ∨ b.2 = 0) (C : P1ggCentre) (x₀ : C.W 0) :
    ∃ ρ > 0, ∃ η > 0, ∀ q' : (p1g2Psi D (.C s j)).O,
      ‖q'.down.1.1.1 - b.1‖ < η → ‖q'.down.1.1.2 - b.2‖ < η →
      ∀ (R : ℝ) (z : p1ggcO C.W R), ‖z.down.1 - x₀‖ < ρ →
        ¬ p1ggcRep C R ((p1g2Psi D (.C s j)).obj q').1 z := by
  set c := D.κC s j
  have hg0 : 0 < dist (p1Pt c 0) (p1Pt c 1) :=
    dist_pos.2 fun e => absurd (p1Pt_injective c e) (by decide)
  obtain ⟨ρ, hρ, δ', hδ', hequi⟩ := p1p12_equi x₀ hg0
  obtain ⟨η, hη, hW⟩ := p1prop6_mobInv_C (p1cdTau s) hb₂ hb0 hδ'
  refine ⟨ρ, hρ, η, hη, fun q' hq1 hq2 R z hz hrep => ?_⟩
  by_cases h0 : q'.down.1.1.1 = 0 ∨ q'.down.1.1.2 = 0
  · exact (p1cst_isEmpty_zero (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q'.down) h0
      (p1p12_rep_nodes hrep)).false (StableMap.Iso.refl _)
  push Not at h0
  obtain ⟨h₁, h₂⟩ := h0
  obtain ⟨ηz, hc, hr⟩ := hrep.1
  have hob := p1cst_obj_ne (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q'.down) h₁ h₂
  have hu := p1p12_rep_sph hob.1 hob.2 (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
    (p1Pt_p1cstWc (p1cdTau s) _ _) hrep hc hr
  have hx : ‖(p1cuPt q'.down).1.2‖ < D.rC s j := (p1cuPt q'.down).2.2.2
  have hIn := (D.hDC s j).2 _ hx
  have hcore := p1CMap11_core D.CC.L (D.κC s j) isCutoff_stdCutoff h₁
    (p1co_half₁ (p1cuPt q'.down)) h₂ (p1co_half₂ (p1cuPt q'.down))
    (ntocEta D.CC (p1cuPt q'.down).1.2)
  obtain ⟨e0', e1', -⟩ := p1cd11_nodeTwo q'.down.1.1.1 q'.down.1.1.2
  have e0 : ncM_localAddition.ex ⟨C.u (p1MobInv (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
      (p1cdW (nodeSa_c q'.down.1.1.1) (nodeSa_c q'.down.1.1.2) 0)), ηz (p1MobInv
      (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
      (p1cdW (nodeSa_c q'.down.1.1.1) (nodeSa_c q'.down.1.1.2) 0))⟩ = p1Pt c 0 := by
    rw [hu]; erw [p1Mob_p1MobInv]
    change p1CMap11 D.CC.L (D.κC s j) stdCutoff q'.down.1.1.1 q'.down.1.1.2
      (ntocEta D.CC (p1cuPt q'.down).1.2) _ = _
    rw [← e0', hcore.1 (pt 0) p1cd_not_disc_pt0]
    change p1Mob (D.κC s j) (p1cgCmp (ntExp ntCentre3 D.CC.L (ntocEta D.CC (p1cuPt q'.down).1.2))
      0 (pt 0)) = _
    rw [(hIn.main (pt 0) (Or.inl rfl) (pt 0)).2 rfl, p1Mob_eval]
  have e1 : ncM_localAddition.ex ⟨C.u (p1MobInv (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
      (p1cdW (nodeSa_c q'.down.1.1.1) (nodeSa_c q'.down.1.1.2) 1)), ηz (p1MobInv
      (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
      (p1cdW (nodeSa_c q'.down.1.1.1) (nodeSa_c q'.down.1.1.2) 1))⟩ = p1Pt c 1 := by
    rw [hu]; erw [p1Mob_p1MobInv]
    change p1CMap11 D.CC.L (D.κC s j) stdCutoff q'.down.1.1.1 q'.down.1.1.2
      (ntocEta D.CC (p1cuPt q'.down).1.2) _ = _
    rw [← e1', hcore.1 (pt 1) p1cd_not_disc_pt1]
    change p1Mob (D.κC s j) (p1cgCmp (ntExp ntCentre3 D.CC.L (ntocEta D.CC (p1cuPt q'.down).1.2))
      0 (pt 1)) = _
    rw [(hIn.main (pt 1) (Or.inr rfl) (pt 1)).2 rfl, p1Mob_eval]
  have hd := hW q'.down.1.1.1 q'.down.1.1.2 h₁ (p1co_half₁ (p1cuPt q'.down)) h₂
    (p1co_half₂ (p1cuPt q'.down)) hq1 hq2
  have h := hequi R z hz ηz hc hr _ _ hd
  exact lt_irrefl _ (lt_of_eq_of_lt (congrArg₂ dist e0.symm e1.symm) h)

end Bub

/-! ## 3. The gluing parameters and inverse gluing at limits -/

section Par

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {P : Type} [MetricSpace P] [ProperSpace P]

/-- **Inverse gluing at limits at the nodal points of a chart**: at every point `o` with nodal
parameters (`π(o) ∈ Z`) there are `ε > 0` and `r > ν(o)` such that `P1p15InvLimAt π ν r a`
holds at every glued parameter value `a` with `‖a − π(o)‖ ≤ ε`.  For the nodal charts `ε` is
taken with the closed `ε`-ball inside the parameter domain and `r` below the radius of the
chart; then it is the analogue, in the models at smooth centres, of `p1prop8_mem_of_lim`,
`p1prop10_mem_of_lim`, `p1prop11_mem_of_lim` (the inverse of the gluing at the limit point, with
`‖η‖ ≤ r` passing to the limit). -/
def P1p15InvLim (Φ : (t4gCat Ob haut).Uniformizer) (π : Φ.O → P) (ν : Φ.O → ℝ) (Z : Set P) :
    Prop :=
  ∀ o : Φ.O, π o ∈ Z → ∃ ε > 0, ∃ r > ν o, ∀ a ∈ closedBall (π o) ε, a ∉ Z →
    P1p15InvLimAt π ν r a

end Par

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The gluing parameter `a` of a point of `N_{s,j}`. -/
abbrev p1p15PN (s : Fin 3) (j : Fin nN) (x : (p1g2Psi D (.N s j)).O) : ℂ := x.down.1.1

/-- The norm of the section part of a point of `N_{s,j}`. -/
abbrev p1p15NuN (s : Fin 3) (j : Fin nN) (x : (p1g2Psi D (.N s j)).O) : ℝ := ‖x.down.1.2‖

/-- The parameters `(λ, a)` of a point of `T_j`. -/
abbrev p1p15PT (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : ℂ × (Fin sphTree2.k → ℂ) :=
  q.down.1.1

/-- The norm of the section part of a point of `T_j`. -/
abbrev p1p15NuT (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : ℝ := ‖q.down.1.2‖

/-- The gluing parameters `(a₁, a₂)` of a point of `C_{s,j}`. -/
abbrev p1p15PC (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O) : ℂ × ℂ := q.down.1.1

/-- The norm of the section part of a point of `C_{s,j}`. -/
abbrev p1p15NuC (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O) : ℝ := ‖q.down.1.2‖

/-- The nodal parameters of `T_j`: `a = 0`. -/
def p1p15ZT : Set (ℂ × (Fin sphTree2.k → ℂ)) := {b | b.2 p1nbJ = 0}

/-- The nodal parameters of `C_{s,j}`: `a₁ = 0` or `a₂ = 0`. -/
def p1p15ZC : Set (ℂ × ℂ) := {b | b.1 = 0 ∨ b.2 = 0}

/-- **Inverse gluing at limits at the nodal points of the nodal charts.** -/
structure P1p15InvLimFam : Prop where
  N : ∀ s j, P1p15InvLim (p1g2Psi D (.N s j)) (p1p15PN D s j) (p1p15NuN D s j) {0}
  T : ∀ j, P1p15InvLim (p1g2Psi D (.T j)) (p1p15PT D j) (p1p15NuT D j) p1p15ZT
  C : ∀ s j, P1p15InvLim (p1g2Psi D (.C s j)) (p1p15PC D s j) (p1p15NuC D s j) p1p15ZC

lemma p1p15_continuous_PN (s : Fin 3) (j : Fin nN) : Continuous (p1p15PN D s j) :=
  p1prop_continuous_a D s j

lemma p1p15_continuous_NuN (s : Fin 3) (j : Fin nN) : Continuous (p1p15NuN D s j) :=
  continuous_norm.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown))

lemma p1p15_continuous_PT (j : Fin nT) : Continuous (p1p15PT D j) :=
  continuous_fst.comp (p1prop_continuous_Tv D j)

lemma p1p15_continuous_NuT (j : Fin nT) : Continuous (p1p15NuT D j) :=
  continuous_norm.comp (continuous_snd.comp (p1prop_continuous_Tv D j))

lemma p1p15_continuous_PC (s : Fin 3) (j : Fin nC) : Continuous (p1p15PC D s j) :=
  p1prop6_continuous_Ca D s j

lemma p1p15_continuous_NuC (s : Fin 3) (j : Fin nC) : Continuous (p1p15NuC D s j) :=
  continuous_norm.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown))

/-- **The condition `P1TripLam l κ` is open in `κ`.** -/
lemma p1p15_isOpen_lam (l : ℂ) : IsOpen {κ : ℂ | P1TripLam l κ} := by
  have h1 : IsOpen {κ : ℂ | κ ≠ 0} := isOpen_ne
  have h2 : IsOpen {κ : ℂ | κ ≠ 1} := isOpen_ne
  have h3 : IsOpen {κ : ℂ | Real.exp (-2 * Real.pi) < ‖l‖} := isOpen_const
  have h4 : IsOpen {κ : ℂ | Real.exp (-2 * Real.pi) < ‖l * κ‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_const.mul continuous_id))
  exact h1.inter (h2.inter (h3.inter h4))

/-! ## 4. The part of `P1p12NodalNod` with glued targets -/

variable {D}

/-- The targets off `V_{i'}` and glued have local charts into the models at smooth centres. -/
lemma p1p15_chart_off {i' : P1GIdx nN nT nC} (H' : P1g10CChartsOne D i') :
    ∀ q, q ∉ p1g2V D i' ∪ {q | ¬ P1p12Gl D i' q} →
      ∃ C' : P1ggCentre, P1gcChartAt C' (p1g2Psi D i') q := fun q hq => by
  have hqV : q ∉ p1g2V D i' := fun h => hq (Or.inl h)
  have hqg : P1p12Gl D i' q := by
    by_contra h
    exact hq (Or.inr h)
  exact p1p12_chartAt_of_gl D H' hqg hqV

/-- **The part of `P1p12NodalNod` with glued targets at `N_{s,j}`.** -/
theorem p1p15_nodGl_N {s : Fin 3} {j : Fin nN}
    (hmid : D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (hI : P1p15InvLim (p1g2Psi D (.N s j)) (p1p15PN D s j) (p1p15NuN D s j) {0})
    {i' : P1GIdx nN nT nC} (H' : P1g10CChartsOne D i') {o : (p1g2Psi D (.N s j)).O}
    (hg : ¬ P1p12Gl D (.N s j) o) :
    ∃ U : Set (p1g2Psi D (.N s j)).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D (.N s j)) (p1g2Psi D i') (p1g2V D i' ∪ {q | ¬ P1p12Gl D i' q}) U := by
  have : SecondCountableTopology (p1g2Psi D i').O := p1g2_hSC D i'
  have ho : p1p15PN D s j o ∈ ({0} : Set ℂ) := by
    by_contra h
    exact hg h
  obtain ⟨ε, hε, r, hr, hI'⟩ := hI o ho
  obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (p1p15_continuous_PN D s j) (p1p15_continuous_NuN D s j)
    hε hr
  refine ⟨_, hUo, hoU, p1p15_closedOff (fun a _ ha C' x₀ => ?_) hI' (p1p15_chart_off H')⟩
  rw [mem_singleton_iff] at ha
  subst ha
  obtain ⟨ρ, hρ, a₀, ha₀, h⟩ := p1p15_bub_N D s j hmid C' x₀
  refine ⟨ρ, hρ, Filter.mem_of_superset (Metric.ball_mem_nhds _ ha₀) fun b hb p hp => ?_⟩
  subst hp
  refine h p ?_
  simpa [mem_ball, dist_zero_right] using hb

/-- **The part of `P1p12NodalNod` with glued targets at `T_j`.** -/
theorem p1p15_nodGl_T {j : Fin nT}
    (hI : P1p15InvLim (p1g2Psi D (.T j)) (p1p15PT D j) (p1p15NuT D j) p1p15ZT)
    {i' : P1GIdx nN nT nC} (H' : P1g10CChartsOne D i') {o : (p1g2Psi D (.T j)).O}
    (hg : ¬ P1p12Gl D (.T j) o) :
    ∃ U : Set (p1g2Psi D (.T j)).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D (.T j)) (p1g2Psi D i') (p1g2V D i' ∪ {q | ¬ P1p12Gl D i' q}) U := by
  have : SecondCountableTopology (p1g2Psi D i').O := p1g2_hSC D i'
  have ho : p1p15PT D j o ∈ p1p15ZT := by
    by_contra h
    exact hg h
  obtain ⟨ε₁, hε₁, r, hr, hI'⟩ := hI o ho
  have hs₀ : P1TripLam (D.lT j) (D.κT j + p1propTl D j o) :=
    p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
      (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
      (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
      (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) o
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (p1p15_isOpen_lam (D.lT j)) _ hs₀
  set ε := min ε₁ (δ / 2) with hεdef
  have hε : 0 < ε := lt_min hε₁ (half_pos hδ)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (p1p15_continuous_PT D j) (p1p15_continuous_NuT D j)
    hε hr
  refine ⟨_, hUo, hoU, p1p15_closedOff (Z := p1p15ZT) (fun a ha haZ C' x₀ => ?_)
    (fun a ha haZ => hI' a (closedBall_subset_closedBall (min_le_left _ _) ha) haZ)
    (p1p15_chart_off H')⟩
  have hs : P1TripLam (D.lT j) (D.κT j + a.1) := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub]
    have h1 : ‖a.1 - (p1p15PT D j o).1‖ ≤ ‖a - p1p15PT D j o‖ := norm_fst_le (a - p1p15PT D j o)
    have h2 : ‖a - p1p15PT D j o‖ ≤ ε := by rw [← dist_eq_norm]; exact ha
    have e : (p1p15PT D j o).1 = p1propTl D j o := rfl
    rw [e] at h1
    linarith
  obtain ⟨ρ, hρ, η, hη, h⟩ := p1p15_bub_T D j hs C' x₀
  refine ⟨ρ, hρ, ?_⟩
  have hN : {b : ℂ × (Fin sphTree2.k → ℂ) | ‖b.2 p1nbJ‖ < η ∧ ‖b.1 - a.1‖ < η} ∈ 𝓝 a := by
    refine IsOpen.mem_nhds ((isOpen_lt ((continuous_apply p1nbJ).comp continuous_snd).norm
      continuous_const).inter (isOpen_lt (continuous_fst.sub continuous_const).norm
      continuous_const)) ⟨?_, ?_⟩
    · rw [show a.2 p1nbJ = 0 from haZ, norm_zero]; exact hη
    · rw [sub_self, norm_zero]; exact hη
  filter_upwards [hN] with b hb p hp
  subst hp
  exact h p hb.1 hb.2

/-- **The part of `P1p12NodalNod` with glued targets at `C_{s,j}`.** -/
theorem p1p15_nodGl_C {s : Fin 3} {j : Fin nC}
    (hI : P1p15InvLim (p1g2Psi D (.C s j)) (p1p15PC D s j) (p1p15NuC D s j) p1p15ZC)
    {i' : P1GIdx nN nT nC} (H' : P1g10CChartsOne D i') {o : (p1g2Psi D (.C s j)).O}
    (hg : ¬ P1p12Gl D (.C s j) o) :
    ∃ U : Set (p1g2Psi D (.C s j)).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D (.C s j)) (p1g2Psi D i')
        (p1g2V D i' ∪ {q | ¬ P1p12Gl D i' q}) U := by
  have : SecondCountableTopology (p1g2Psi D i').O := p1g2_hSC D i'
  have ho : p1p15PC D s j o ∈ p1p15ZC := by
    by_contra h
    exact hg ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
  obtain ⟨ε₁, hε₁, r, hr, hI'⟩ := hI o ho
  have hh : ‖(p1p15PC D s j o).2‖ < 1 / 2 := p1co_half₂ (p1cuPt o.down)
  set ε := min ε₁ ((1 / 2 - ‖(p1p15PC D s j o).2‖) / 2) with hεdef
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have hε2 : ε ≤ (1 / 2 - ‖(p1p15PC D s j o).2‖) / 2 := min_le_right _ _
  obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (p1p15_continuous_PC D s j) (p1p15_continuous_NuC D s j)
    hε hr
  refine ⟨_, hUo, hoU, p1p15_closedOff (Z := p1p15ZC) (fun a ha haZ C' x₀ => ?_)
    (fun a ha haZ => hI' a (closedBall_subset_closedBall (min_le_left _ _) ha) haZ)
    (p1p15_chart_off H')⟩
  have hb₂ : ‖a.2‖ < 1 / 2 := by
    have h1 : ‖a.2 - (p1p15PC D s j o).2‖ ≤ ‖a - p1p15PC D s j o‖ :=
      norm_snd_le (a - p1p15PC D s j o)
    have h2 : ‖a - p1p15PC D s j o‖ ≤ ε := by rw [← dist_eq_norm]; exact ha
    have h3 := norm_le_insert' a.2 (p1p15PC D s j o).2
    linarith
  obtain ⟨ρ, hρ, η, hη, h⟩ := p1p15_bub_C D s j hb₂ haZ C' x₀
  refine ⟨ρ, hρ, ?_⟩
  have hN : {b : ℂ × ℂ | ‖b.1 - a.1‖ < η ∧ ‖b.2 - a.2‖ < η} ∈ 𝓝 a := by
    refine IsOpen.mem_nhds ((isOpen_lt (continuous_fst.sub continuous_const).norm
      continuous_const).inter (isOpen_lt (continuous_snd.sub continuous_const).norm
      continuous_const)) ⟨?_, ?_⟩
    · rw [sub_self, norm_zero]; exact hη
    · rw [sub_self, norm_zero]; exact hη
  filter_upwards [hN] with b hb p hp
  subst hp
  exact h p hb.1 hb.2

/-! ## 5. `P1p12NodalNod` from its two parts -/

/-- **The part of `P1p12NodalNod` with glued targets**, at every nodal chart, from inverse
gluing at limits `P1p15InvLimFam`, the charts at glued points and `ε_N < d(c₁, c₀)`. -/
theorem p1p15_nodGl (H : ∀ i, P1g10CChartsOne D i)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (hI : P1p15InvLimFam D) :
    ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ¬ P1p12Gl D i o →
      ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
        T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i' ∪ {q | ¬ P1p12Gl D i' q}) U
  | .sm, _, _, _, _, hg => absurd trivial hg
  | .N s j, i', _, _, _, hg => p1p15_nodGl_N (hmid s j) (hI.N s j) (H i') hg
  | .T j, i', _, _, _, hg => p1p15_nodGl_T (hI.T j) (H i') hg
  | .C s j, i', _, _, _, hg => p1p15_nodGl_C (hI.C s j) (H i') hg

variable (D) in
/-- **The part of `P1p12NodalNod` with nodal targets**: every point `o ∉ V_i` over the nodal
strata has an open neighbourhood `U` with `T4gClosedOff Ψ_i Ψ_{i'} (V_{i'} ∪ {q glued}) U`. -/
def P1p15NodZ : Prop :=
  ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ¬ P1p12Gl D i o →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i' ∪ {q | P1p12Gl D i' q}) U

/-- **`P1p12NodalNod` from inverse gluing at limits and its part with nodal targets.** -/
theorem p1p15_nodalNod (H : ∀ i, P1g10CChartsOne D i)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (hI : P1p15InvLimFam D) (hZ : P1p15NodZ D) : P1p12NodalNod D := by
  intro i i' hm o hV hg
  obtain ⟨U₁, hU₁, ho₁, h₁⟩ := p1p15_nodGl H hmid hI i i' hm o hV hg
  obtain ⟨U₂, hU₂, ho₂, h₂⟩ := hZ i i' hm o hV hg
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨ho₁, ho₂⟩,
    p1p12_closedOff_anti (p1p12_closedOff_inter h₁ h₂) fun q hq => ?_⟩
  rcases hq.1 with h | h
  · exact h
  · rcases hq.2 with h' | h'
    · exact h'
    · exact absurd h' h

/-! ## 6. Witnesses -/

/-- **`P1p15NodZ` follows from `P1p12NodalNod`** (it asks no more). -/
theorem p1p15_nodZ_of (hN : P1p12NodalNod D) : P1p15NodZ D := fun i i' hm o hV hg => by
  obtain ⟨U, hU, hoU, hc⟩ := hN i i' hm o hV hg
  exact ⟨U, hU, hoU, p1p12_closedOff_anti hc subset_union_left⟩

/-- **`P1p15NodZ` follows from Theorem 3.22** for the transition data of `In`. -/
theorem p1p15_nodZ_of_322 (In : P1G2TransIn D) (h : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    P1p15NodZ D :=
  p1p15_nodZ_of (p1p13_nod_of D In h)

/-- **`P1p15InvLimFam` on a family without nodal charts.** -/
theorem p1p15_invLim_nil (D₀ : P1GData2 0 0 0) : P1p15InvLimFam D₀ :=
  ⟨fun _ j => j.elim0, fun j => j.elim0, fun _ j => j.elim0⟩

/-- **`P1p15NodZ` on a family without nodal charts.** -/
theorem p1p15_nodZ_nil (D₀ : P1GData2 0 0 0) : P1p15NodZ D₀ :=
  p1p15_nodZ_of (p1p13_nod_nil D₀)

end Fam

/-! ## 7. The covering families -/

/-- **`P1p12NodalNod` on every covering family `F : P1FinFam`** from inverse gluing at limits
`P1p15InvLimFam` and the part with nodal targets `P1p15NodZ`; with
`memoir_theorem_1_12_p1_p12` this is Theorem 1.12 with these two inputs in place of
`P1p12NodalNod`. -/
theorem p1p15_nod (F : P1FinFam) (hI : P1p15InvLimFam F.D) (hZ : P1p15NodZ F.D) :
    P1p12NodalNod F.D :=
  p1p15_nodalNod F.charts F.mid hI hZ

end GWMemoir
