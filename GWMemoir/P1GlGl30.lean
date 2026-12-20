import GWMemoir.P1GlGl29

/-!
# Local charts from a forward map and a local inverse; the glued points at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = S²`;
continued from `GWMemoir.P1GlGl29`.

* **`p1g30_locChart_of_inv`**: a local chart of a uniformizer with a trivial group into a model
  `(X₀, P₀, Rep)` at `q₀` from a map `τ₀`, sc-smooth on an open `W ∋ q₀` with `Ψ(q)` represented
  at `τ₀(q)`, and a map `G`, sc-smooth on an open `Z ∋ τ₀(q₀)` with `Ψ(G z)` represented at `z`.
* `p1g30_ne_of_rep`: a point of `N_{s,j}` represented at a smooth centre has `a ≠ 0`.
* `p1g30_Tx_gl`: `T_x(y) = M_c(⊕_a exp(η_x)(Θ_a y))`.
* `p1g30_mem_core_iff`: the open core of the disc `i` is the ball `‖x - φ(zᵢ)‖ < εᵢ/4`.
* **`p1g30_continuous_ex₂`**: `(v, y) ↦ ex(u(y), ξ_v(y))` is jointly continuous on the model at
  a smooth centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Local charts from a local inverse -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {X₀ : Type*} [TopologicalSpace X₀] [T2Space X₀] [ParacompactSpace X₀]
  {P₀ : MPolyfold X₀} {Rep : StableMap om m k d → X₀ → Prop}
  {Φ : (t4gCat Ob haut).Uniformizer}

/-- **A local chart from a forward map and a local inverse**: `τ₀` sc-smooth on an open
`W ∋ q₀` with `Ψ(q)` represented at `τ₀(q)`, and `G` sc-smooth on an open `Z ∋ τ₀(q₀)` with
`Ψ(G z)` represented at `z`. -/
theorem p1g30_locChart_of_inv [Subsingleton Φ.G] (hU : P1ggRepUniq Rep) (hI : P1ggRepIso Rep)
    {q₀ : Φ.O} {W : Set Φ.O} {τ₀ : Φ.O → X₀} (hq₀ : q₀ ∈ W)
    (hτ : Φ.P.IsScSmoothOn P₀ τ₀ W) (hτr : ∀ q ∈ W, Rep (Φ.obj q).1 (τ₀ q))
    {Z : Set X₀} {G : X₀ → Φ.O} (hZ : τ₀ q₀ ∈ Z) (hG : P₀.IsScSmoothOn Φ.P G Z)
    (hGr : ∀ z ∈ Z, Rep (Φ.obj (G z)).1 z) :
    P1ggLocChart Φ P₀ Rep q₀ := by
  have hWo : IsOpen W := hτ.isOpen
  have hZo : IsOpen Z := hG.isOpen
  -- `G ∘ τ₀ = id` where defined
  have hGτ : ∀ q ∈ W, τ₀ q ∈ Z → G (τ₀ q) = q := fun q hq hz => by
    obtain ⟨f⟩ := hI _ _ _ (hGr _ hz) (hτr q hq)
    exact t4g_eq_of_iso f
  -- `τ₀ ∘ G = id` where defined
  have hτG : ∀ z ∈ Z, G z ∈ W → τ₀ (G z) = z := fun z hz hw =>
    hU _ _ _ _ ⟨StableMap.Iso.refl _⟩ (hτr _ hw) (hGr z hz)
  set W' := W ∩ τ₀ ⁻¹' Z with hW'
  have hW'o : IsOpen W' := hτ.continuousOn.isOpen_inter_preimage hWo hZo
  have himg : τ₀ '' W' = Z ∩ G ⁻¹' W' := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq.2, ?_⟩
      change G (τ₀ q) ∈ W'
      rw [hGτ q hq.1 hq.2]
      exact hq
    · rintro ⟨hz, hGz⟩
      exact ⟨G z, hGz, hτG z hz hGz.1⟩
  have himgo : IsOpen (τ₀ '' W') := by
    rw [himg]
    exact hG.continuousOn.isOpen_inter_preimage hZo hW'o
  refine ⟨W', τ₀, G, ⟨hq₀, hZ⟩, ⟨hτ.mono hW'o inter_subset_left,
    hG.mono himgo (fun z hz => (himg ▸ hz).1), fun q hq => ⟨q, hq, rfl⟩,
    fun z hz => (himg ▸ hz).2, fun q hq => hGτ q hq.1 hq.2,
    fun z hz => hτG z (himg ▸ hz).1 (himg ▸ hz).2.1⟩, fun q hq => hτr q hq.1⟩

end Gen

/-! ## 2. The glued points -/

section Glued

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}

/-- **A point of `N_s` represented at a smooth centre lies over `a ≠ 0`.** -/
theorem p1g30_ne_of_rep (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) {C : P1ggCentre} {R : ℝ} {z : p1ggcO C.W R}
    (hr : p1ggcRep C R (p1nfObj s h x) z) : x.1.1 ≠ 0 := by
  intro ha0
  obtain ⟨-, φ, -⟩ := hr
  have hn := φ.nodes
  have hne : (p1nfObj s h x).dom.nodes.Nonempty := by
    rw [p1nfObj_of_zero s h x ha0]
    exact ⟨_, mem_singleton _⟩
  exact (hne.image _).ne_empty hn

/-- **The glued point is `M_c` of the glued map**: `T_x(y) = M_c(⊕_a exp(η_x)(Θ_a y))`. -/
theorem p1g30_Tx_gl (s : Fin 3) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (y : S2) :
    p1g14Tx c hA δ h0 hmono hD s x.1 y =
      p1Mob c (p1NGl stdCutoff x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
        (p1nsTh s x.1.1 y)) := by
  have ha : x.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ x ha0
  rw [p1g14_Tx_eq s x ha0 y]
  have hW : p1nstWx s x ha0 = p1nsW s x.1.1 := (p1nsW_eq s ha).symm
  rw [hW]
  change p1Mob c (p1NGl stdCutoff x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) (p1Mob (p1nsW s x.1.1) y))) = _
  have e : nodeSa_mobInv (nodeSa_c x.1.1) (p1Mob (p1nsW s x.1.1) y) = p1nsTh s x.1.1 y := by
    rw [p1nsTh_eq s ha, p1nsW_eq s ha]
  rw [e]

end Glued

/-! ## 3. The open cores and the joint continuity at a smooth centre -/

section Cont

variable {C : P1ggCentre}

/-- **The open core of the disc `i` is the ball `‖x - φ(zᵢ)‖ < εᵢ/4`.** -/
lemma p1g30_mem_core_iff (i : Fin C.A.nd) (x : E2) :
    x ∈ p1g23O C i ↔
      x ∈ ball (extChartAt 𝓘(ℝ, E2) (C.A.center i) (C.A.center i)) (C.A.ε i / 4) := by
  have hε := C.A.ε_pos i
  set w := x - extChartAt 𝓘(ℝ, E2) (C.A.center i) (C.A.center i)
  have hn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  change (((C.A.ε i)⁻¹ • w) 0) ^ 2 + (((C.A.ε i)⁻¹ • w) 1 + 1 / 2 - 1 / 2) ^ 2 < 1 / 16 ↔
    dist x _ < C.A.ε i / 4
  rw [dist_eq_norm, add_sub_cancel_right, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_pow, mul_pow, ← mul_add, ← hn, inv_pow]
  constructor
  · intro h1
    have h2 : ‖w‖ ^ 2 < (C.A.ε i / 4) ^ 2 := by
      rw [inv_mul_lt_iff₀ (by positivity)] at h1
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  · intro h1
    have h2 : ‖w‖ ^ 2 < (C.A.ε i / 4) ^ 2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    rw [inv_mul_lt_iff₀ (by positivity)]
    nlinarith

/-- The sup bound `‖ι ξ_v(y)‖ ≤ K ‖v‖` at the centre. -/
lemma p1g30_incD_le (v : C.W 0) (y : S2) :
    ‖incD (C.u y) (p1g20Sec C v y)‖ ≤ p1g10K C.hu C.A C.hA * ‖v‖ :=
  p1g10_incD_le C.hu C.hA (p1g20Sec_spec C v).1 (p1g20Sec_spec C v).2 y

/-- **`(v, y) ↦ ι ξ_v(y)` is jointly continuous.** -/
theorem p1g30_continuous_incD₂ :
    Continuous fun p : C.W 0 × S2 => incD (C.u p.2) (p1g20Sec C p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hh : Continuous fun y : S2 => incD (C.u y) (p1g20Sec C p₀.1 y) :=
    p1g10_continuous_incD C.hu.continuous (p1g20Sec_spec C p₀.1).1
  have hg : Tendsto (fun p : C.W 0 × S2 =>
      incD (C.u p.2) (p1g20Sec C (p.1 - p₀.1) p.2)) (𝓝 p₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun p => p1g30_incD_le _ _) ?_
    have ht : Tendsto (fun p : C.W 0 × S2 => ‖p.1 - p₀.1‖) (𝓝 p₀) (𝓝 0) := by
      have := ((continuous_fst.sub continuous_const).norm.tendsto p₀ :
        Tendsto (fun p : C.W 0 × S2 => ‖p.1 - p₀.1‖) (𝓝 p₀) (𝓝 ‖p₀.1 - p₀.1‖))
      simpa using this
    simpa using ht.const_mul (p1g10K C.hu C.A C.hA)
  have hs := hg.add ((hh.comp continuous_snd).tendsto p₀)
  rw [zero_add] at hs
  refine hs.congr fun p => ?_
  change incD (C.u p.2) (p1g20Sec C (p.1 - p₀.1) p.2) + incD (C.u p.2) (p1g20Sec C p₀.1 p.2) = _
  rw [p1g20Sec_sub]
  change incD (C.u p.2) (p1g20Sec C p.1 p.2 - p1g20Sec C p₀.1 p.2) +
    incD (C.u p.2) (p1g20Sec C p₀.1 p.2) = _
  rw [map_sub, sub_add_cancel]

/-- **`(v, y) ↦ ex(u(y), ξ_v(y))` is jointly continuous.** -/
theorem p1g30_continuous_ex₂ :
    Continuous fun p : C.W 0 × S2 =>
      (ncM_localAddition.ex ⟨C.u p.2, p1g20Sec C p.1 p.2⟩ : S2) := by
  have hW : Continuous fun p : C.W 0 × S2 =>
      ((C.u p.2 : S2) : E3) + incD (C.u p.2) (p1g20Sec C p.1 p.2) :=
    (continuous_subtype_val.comp (C.hu.continuous.comp continuous_snd)).add
      p1g30_continuous_incD₂
  refine continuous_induced_rng.2 ?_
  have e : ((↑) : S2 → E3) ∘ (fun p : C.W 0 × S2 =>
      (ncM_localAddition.ex ⟨C.u p.2, p1g20Sec C p.1 p.2⟩ : S2)) =
      fun p => ‖((C.u p.2 : S2) : E3) + incD (C.u p.2) (p1g20Sec C p.1 p.2)‖⁻¹ •
        (((C.u p.2 : S2) : E3) + incD (C.u p.2) (p1g20Sec C p.1 p.2)) :=
    funext fun p => p1g9_ex_coe _ _
  rw [e]
  exact (hW.norm.inv₀ fun p => norm_ne_zero_iff.2 (ncM_lift_ne_zero _ _)).smul hW

end Cont

end GWMemoir
