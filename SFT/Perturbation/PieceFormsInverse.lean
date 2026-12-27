import SFT.Building.SideRules
import SFT.Building.StraightenPieceOps
import SFT.Building.StraightenNodeConst
import SFT.Perturbation.FormsLocalPull

/-!
# The inverse of the embedding of a piece

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6; blueprint for the
consistent perturbations, D1.7 (κ4).

A form on a piece is carried to the whole building along the inverse of the embedding of the piece.

* `SideEmb 𝔊 𝔊'`: a holomorphic embedding `Θ` of an open part `V` of the first glued surface into the second one, which respects the special points and the weights.
* **`SideEmb.inv`**: its inverse as a `SideMap`; `SideEmb.rel`, `SideEmb.inv_holo`.
* **`VaryGluing.exists_rawInverse`**: near a point which is not nodal the maps `ϑ_y` have representatives for the inverse, smooth in `y` and the point.
* **`VaryGluing.exists_neckInverse`**: the normal form of the inverse of `ϑ_y` in a neck at which the coordinates are not changed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface EndSystem SmallDiskStructure

/-! ## 1. Embeddings of parts of glued surfaces -/

section Emb

variable {S S' : NodedSurface} {W : EndSystem S} {W' : EndSystem S'} {I I' : Type} [Fintype I] [Fintype I'] {N : W.Necks I} {N' : W'.Necks I'}

/-- **A holomorphic embedding `Θ` of the open part `V` of a glued surface into another one**, which respects the special points and the weights at them. -/
structure SideEmb (𝔊 : NeckSide N) (𝔊' : NeckSide N') where
  Θ : 𝔊.S₁.S → 𝔊'.S₁.S
  V : Set 𝔊.S₁.S
  isOpen : IsOpen V
  inj : InjOn Θ V
  hol : ∀ x ∈ V, Intertwines 𝔊.S₁.j 𝔊'.S₁.j Θ x
  pts : ∀ x ∈ V, (x ∈ 𝔊.W₁.pts ↔ Θ x ∈ 𝔊'.W₁.pts)
  weight : ∀ x ∈ V, x ∈ 𝔊.W₁.pts → ∀ k, 𝔊'.W₁.w k (Θ x) = 𝔊.W₁.w k x

namespace SideEmb

variable {𝔊 : NeckSide N} {𝔊' : NeckSide N'} (E : SideEmb 𝔊 𝔊')

theorem isLocalHolIso {x : 𝔊.S₁.S} (hx : x ∈ E.V) : IsLocalHolIso 𝔊.S₁ 𝔊'.S₁ E.Θ x :=
  ⟨(E.isOpen.eventually_mem hx).mono fun q hq => E.hol q hq, E.V, E.isOpen.mem_nhds hx, E.inj⟩

variable [Nonempty 𝔊.S₁.S]

/-- The inverse map. -/
def back : 𝔊'.S₁.S → 𝔊.S₁.S := invFunOn E.Θ E.V

theorem back_apply {x : 𝔊.S₁.S} (hx : x ∈ E.V) : E.back (E.Θ x) = x := E.inj.leftInvOn_invFunOn hx

/-- **The inverse map is a local diffeomorphism**, and its differential is the inverse of the differential of `Θ`. -/
theorem back_spec {x : 𝔊.S₁.S} (hx : x ∈ E.V) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) E.back (E.Θ x) ∧
    (∀ v, tm 𝔊'.S₁ 𝔊.S₁ E.back (E.Θ x) (tm 𝔊.S₁ 𝔊'.S₁ E.Θ x v) = v) ∧ ∀ v, tm 𝔊.S₁ 𝔊'.S₁ E.Θ x (tm 𝔊'.S₁ 𝔊.S₁ E.back (E.Θ x) v) = v := by
  have hl := E.isLocalHolIso hx
  obtain ⟨γ, c1, c2, c3, c4⟩ := hl.locInv
  have e1 : E.back =ᶠ[𝓝 (E.Θ x)] γ := by
    have h1 : ∀ᶠ y in 𝓝 (E.Θ x), γ y ∈ E.V := c2.continuousAt.eventually (by rw [c1]; exact E.isOpen.mem_nhds hx)
    filter_upwards [h1, c4] with y a b
    have h2 := E.back_apply a
    rwa [b] at h2
  have d1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) E.back (E.Θ x) := (c2.mdifferentiableAt (by simp)).congr_of_eventuallyEq e1
  have d2 := hl.mdifferentiableAt
  refine ⟨d1, fun v => ?_, ?_⟩
  · have h1 := d1.hasMFDerivAt.comp x d2.hasMFDerivAt
    have h2 : (E.back ∘ E.Θ) =ᶠ[𝓝 x] id := (E.isOpen.eventually_mem hx).mono fun y hy => E.back_apply hy
    have h3 := (hasMFDerivAt_id (I := 𝓘(ℝ, E2)) x).congr_of_eventuallyEq h2
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (hasMFDerivAt_unique h1 h3)
  · intro v
    obtain ⟨w, rfl⟩ := hl.tm_surjective v
    have h1 := d1.hasMFDerivAt.comp x d2.hasMFDerivAt
    have h2 : (E.back ∘ E.Θ) =ᶠ[𝓝 x] id := (E.isOpen.eventually_mem hx).mono fun y hy => E.back_apply hy
    have h3 := (hasMFDerivAt_id (I := 𝓘(ℝ, E2)) x).congr_of_eventuallyEq h2
    have h4 : tm 𝔊'.S₁ 𝔊.S₁ E.back (E.Θ x) (tm 𝔊.S₁ 𝔊'.S₁ E.Θ x w) = w := congrArg (fun T : E2 →L[ℝ] E2 => T w) (hasMFDerivAt_unique h1 h3)
    rw [h4]

/-- **The inverse of the embedding**, defined on the image of `V`. -/
def inv : SideMap 𝔊 𝔊' where
  m := E.back
  Ω := E.Θ '' E.V
  diff := by rintro _ ⟨x, hx, rfl⟩; exact (E.back_spec hx).1
  inj := by rintro _ ⟨x, hx, rfl⟩; exact LeftInverse.injective (E.back_spec hx).2.2
  pts := by rintro _ ⟨x, hx, rfl⟩; rw [E.back_apply hx]; exact (E.pts x hx).symm
  weight := by rintro _ ⟨x, hx, rfl⟩ h k; rw [E.back_apply hx]; exact E.weight x hx ((E.pts x hx).2 h) k

/-- Corresponding points. -/
theorem rel {y : S.S} {y' : S'.S} (hy : 𝔊.π y ∈ E.V) (h : E.Θ (𝔊.π y) = 𝔊'.π y') : E.inv.Rel y y' := by
  refine ⟨⟨_, hy, h⟩, ?_⟩
  change E.back (𝔊'.π y') = _
  rw [← h, E.back_apply hy]

/-- The inverse is holomorphic. -/
theorem inv_holo : ∀ x ∈ E.inv.Ω, ∀ v, tm 𝔊'.S₁ 𝔊.S₁ E.inv.m x (𝔊'.S₁.j.J x v) = 𝔊.S₁.j.J (E.inv.m x) (tm 𝔊'.S₁ 𝔊.S₁ E.inv.m x v) := by
  rintro _ ⟨x, hx, rfl⟩ v
  obtain ⟨-, b1, b2⟩ := E.back_spec hx
  obtain ⟨T, t1, t2⟩ := E.hol x hx
  have e : tm 𝔊.S₁ 𝔊'.S₁ E.Θ x = T := t1.mfderiv
  change tm 𝔊'.S₁ 𝔊.S₁ E.back (E.Θ x) _ = 𝔊.S₁.j.J (E.back (E.Θ x)) (tm 𝔊'.S₁ 𝔊.S₁ E.back (E.Θ x) v)
  rw [E.back_apply hx]
  have h1 := t2 (tm 𝔊'.S₁ 𝔊.S₁ E.back (E.Θ x) v)
  rw [← e, b2] at h1
  rw [← h1, b1]

end SideEmb

end Emb

/-! ## 2. The inverse of `ϑ_y` off the nodes -/

section Vary

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- **Representatives for the inverse of `ϑ_y`** near a point which is not nodal. -/
theorem VaryGluing.exists_rawInverse (S : VaryGluing F B τ₀) {p₀ : α.X.S} (hp : p₀ ∉ nodalPts α.X) : ∃ G : (P × F.Param) × α.X.S → α.X.S, G ((τ₀, 0), p₀) = p₀ ∧
    (∀ᶠ q in 𝓝 ((τ₀, (0 : F.Param)), p₀), ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G q) ∧
    ∀ᶠ q in 𝓝 ((τ₀, (0 : F.Param)), p₀), F.𝒟.proj (F.c .exponential (S.o q.1)) q.2 = S.map q.1 (G q) := by
  have : LocallyCompactSpace α.X.S := ChartedSpace.locallyCompactSpace E2 _
  have : Nonempty α.X.S := ⟨p₀⟩
  have hn : (nodalPts α.X)ᶜ ∈ 𝓝 p₀ := (finite_nodalPts α.X).isClosed.isOpen_compl.mem_nhds hp
  obtain ⟨C, hC1, hC2, hC⟩ := local_compact_nhds hn
  obtain ⟨ρ, hρ, h1⟩ := exists_off_compact (𝒟 := F.𝒟) hC fun p hp => hC2 hp
  obtain ⟨θ, a1, -, a3⟩ := S.core ρ hρ.1 hρ.2
  have hd : ∀ p ∈ C, ∀ x, p ∉ F.𝒟.disk x ρ := fun p hp x h => h1 p hp x ⟨h.1, h.2.le⟩
  have e0 : ∀ p ∈ C, θ ((τ₀, 0), p) = p := fun p hp => a3.self_of_nhds rfl p (hd p hp)
  have hC0 : ∀ p ∈ interior C, (fun p => θ ((τ₀, 0), p)) =ᶠ[𝓝 p] id := fun p hp => (isOpen_interior.eventually_mem hp).mono fun q hq => e0 q (interior_subset hq)
  -- the compact set is replaced by a smaller one in the interior
  obtain ⟨C', b1, b2, b3⟩ := local_compact_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hC1))
  obtain ⟨g, g1, g2⟩ := exists_compact_inverse (θ := θ) (w₀ := (τ₀, (0 : F.Param))) b3 (a1.mono fun y hy p hp => (hy p (hd p (interior_subset (b2 hp)))).1)
    (fun p hp => immersive_id.congr (hC0 p (b2 hp))) fun p hp q hq h => by
      have h' : θ ((τ₀, 0), p) = θ ((τ₀, 0), q) := h
      rwa [e0 p (interior_subset (b2 hp)), e0 q (interior_subset (b2 hq))] at h'
  have hp1 : p₀ ∈ interior C' := mem_interior_iff_mem_nhds.2 b1
  have k0 := e0 p₀ (interior_subset (b2 (interior_subset hp1)))
  have k1 := g2 p₀ hp1
  have k2 := g1.self_of_nhds p₀ (interior_subset hp1)
  rw [k0] at k1 k2
  refine ⟨g, k2, k1.mono fun q hq => hq.1, ?_⟩
  filter_upwards [k1, (continuous_fst.tendsto ((τ₀, (0 : F.Param)), p₀)).eventually a1] with q c1 c2
  have h2 := (c2 (g q) (hd _ (interior_subset (b2 c1.2.1)))).2.2.2.1
  rw [c1.2.2] at h2
  exact h2

/-! ## 3. The inverse of `ϑ_y` in the necks -/

/-- **The normal form of the inverse of `ϑ_y` in a neck** at which `h_x = z_x`, `h_{x'} = z_{x'}`; the values `ζ` satisfy `|ζ| < R` and `|c(b_x)| < R |ζ|`. -/
theorem VaryGluing.exists_neckInverse (S : VaryGluing F B τ₀) (x : nodalPts α.X) (hx : ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z) (hx' : ∀ w ∈ O, ∀ z, (B.Γ (partner x)).G (w, z) = z) {R : ℝ} (hR : 0 < R) :
    ∃ (A Bf : P × F.Param → ℂ) (U : (P × F.Param) × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ A w) ∧
      (∀ᶠ w in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ Bf w) ∧ (∀ᶠ z in 𝓝 ((τ₀, (0 : F.Param)), (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧ (∀ w, U (w, 0) = 0) ∧
      ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), S.cst y (nodeOf x) = gluingConst (y.2.1 (nodeOf x)) * Complex.exp (Bf y) ∧
        ∀ z : ℂ, ‖z‖ < ρ → (gluingConst (y.2.1 (nodeOf x)) ≠ 0 → ‖gluingConst (y.2.1 (nodeOf x))‖ / ρ < ‖z‖) →
          ‖neckFactor A U y (gluingConst (y.2.1 (nodeOf x))) z‖ < R ∧ (S.cst y (nodeOf x) ≠ 0 → ‖S.cst y (nodeOf x)‖ < R * ‖neckFactor A U y (gluingConst (y.2.1 (nodeOf x))) z‖) ∧
          F.𝒟.proj (F.c .exponential (S.o y)) (F.𝒟.pt x z) = S.map y (F.𝒟.pt x (neckFactor A U y (gluingConst (y.2.1 (nodeOf x))) z)) := by
  obtain ⟨β, b1, b2⟩ := S.exists_neckConst x hx hx'
  obtain ⟨v, v0, v1, v2⟩ := exists_neckSolve (S.smooth_U x) (S.U_zero x)
  set y₀ : P × F.Param := (τ₀, 0) with hy₀
  have c0 : Tendsto (fun y : P × F.Param => (y, ((0 : ℂ), (0 : ℂ)))) (𝓝 y₀) (𝓝 (y₀, (0, 0))) := (Continuous.prodMk_left _).tendsto y₀
  have hv0 : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ (fun y => v (y, (0, 0))) y := by
    filter_upwards [c0.eventually v1] with y hy using ContDiffAt.comp y hy (contDiffAt_id.prodMk contDiffAt_const)
  have hsmall : ∀ᶠ q : (P × F.Param) × (ℂ × ℂ) in 𝓝 (y₀, ((0 : ℂ), (0 : ℂ))), ‖v q‖ < 1 := by
    have h1 := v1.self_of_nhds.continuousAt.norm
    refine h1.eventually (gt_mem_nhds ?_)
    change ‖v (y₀, (0, 0))‖ < 1; rw [v0, norm_zero]; exact one_pos
  -- a product neighbourhood
  obtain ⟨p₁, h1, p₂, h2, h3⟩ := eventually_prod_iff.1 ((nhds_prod_eq (x := y₀) (y := ((0 : ℂ), (0 : ℂ)))) ▸ (v2.and hsmall))
  obtain ⟨ε, e0, e1⟩ := Metric.eventually_nhds_iff.1 h2
  have hS := S.ρ_pos
  have he := Real.exp_pos 1
  have cM : ContinuousAt (fun y => ‖Complex.exp (-β y)‖) y₀ := (Complex.continuous_exp.continuousAt.comp b1.self_of_nhds.continuousAt.neg).norm
  set M : ℝ := ‖Complex.exp (-β y₀)‖ + 1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [norm_nonneg (Complex.exp (-β y₀))]
  have hM0 : 0 < M := by linarith
  set ρ : ℝ := min (min ε (S.ρ / Real.exp 1)) (min (1 / 2) (R / (Real.exp 1 * M))) with hρ
  have r0 : 0 < ρ := lt_min (lt_min e0 (by positivity)) (lt_min (by norm_num) (by positivity))
  have r3 : ρ * Real.exp 1 * M ≤ R := by
    have h : ρ ≤ R / (Real.exp 1 * M) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), ← mul_assoc] at h
  have r1 : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ * Real.exp 1 ≤ S.ρ := by
    have h : ρ ≤ S.ρ / Real.exp 1 := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ he] at h
  refine ⟨fun y => -v (y, (0, 0)), fun y => -β y, fun q => -(v q - v (q.1, (0, 0))), ρ, r0, ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num), hv0.mono fun y hy => hy.neg, b1.mono fun y hy => hy.neg, ?_, fun w => ?_, ?_⟩
  · filter_upwards [v1, (continuous_fst.tendsto (y₀, (0 : ℂ × ℂ))).eventually hv0] with q a1 a2
    exact (a1.sub (ContDiffAt.comp (g := fun y => v (y, (0, 0))) (f := Prod.fst) q a2 contDiffAt_fst)).neg
  · change -(v (w, 0) - v (w, 0)) = 0
    rw [sub_self, neg_zero]
  · filter_upwards [b2, h1, S.neck, cM.eventually (gt_mem_nhds (lt_add_one _))] with y a1 a2 a3 a4
    have a0 : S.cst y (nodeOf x) = gluingConst (y.2.1 (nodeOf x)) * Complex.exp (-β y) := by
      rw [a1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; rfl
    refine ⟨a0, fun z hz hz' => ?_⟩
    · set c : ℂ := gluingConst (y.2.1 (nodeOf x)) with hc
      have g0 : ρ * Real.exp 1 ≤ R := (le_mul_of_one_le_right (by positivity) hM1).trans r3
      have hq : ‖c / z‖ < ρ := by
        by_cases h0 : c = 0
        · rw [h0, zero_div, norm_zero]; exact r0
        · have h4 := hz' h0
          have h5 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) h4
          rw [norm_div, div_lt_iff₀ h5]
          rwa [div_lt_iff₀ r0, mul_comm] at h4
      have hp2 : p₂ (z, c / z) := e1 (by
        rw [show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, dist_zero_right]
        exact (max_lt hz hq).trans_le r1)
      obtain ⟨k1, k2⟩ := h3 a2 hp2
      set u : ℂ := v (y, (z, c / z)) with hu
      have hN : neckFactor (fun y => -v (y, (0, 0))) (fun q => -(v q - v (q.1, (0, 0)))) y c z = z * Complex.exp (-u) := by
        unfold neckFactor
        congr 2
        change -v (y, (0, 0)) + -(v (y, (z, c / z)) - v (y, (0, 0))) = -u
        rw [← hu]; ring
      have hb : ∀ s : ℂ, ‖s‖ < 1 → ‖Complex.exp s‖ < Real.exp 1 := fun s hs => by
        rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 (((le_abs_self _).trans (Complex.abs_re_le_norm s)).trans_lt hs)
      have g1' : ‖z * Complex.exp (-u)‖ < ρ * Real.exp 1 := by
        rw [norm_mul]
        calc ‖z‖ * ‖Complex.exp (-u)‖ ≤ ‖z‖ * Real.exp 1 := mul_le_mul_of_nonneg_left (hb _ (by rwa [norm_neg])).le (norm_nonneg _)
          _ < ρ * Real.exp 1 := mul_lt_mul_of_pos_right hz he
      have g1 := g1'.trans_le r2
      have g2 : c / (z * Complex.exp (-u)) = c / z * Complex.exp u := by
        rw [Complex.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]
      have g3' : c ≠ 0 → ‖c‖ < ρ * Real.exp 1 * ‖z * Complex.exp (-u)‖ := fun h4 => by
        have h5 := hz' h4
        have h6 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) h5
        have h7 : z * Complex.exp (-u) ≠ 0 := mul_ne_zero (norm_pos_iff.1 h6) (Complex.exp_ne_zero _)
        have h8 : ‖c / (z * Complex.exp (-u))‖ < ρ * Real.exp 1 := by
          rw [g2, norm_mul]
          calc ‖c / z‖ * ‖Complex.exp u‖ ≤ ‖c / z‖ * Real.exp 1 := mul_le_mul_of_nonneg_left (hb _ k2).le (norm_nonneg _)
            _ < ρ * Real.exp 1 := mul_lt_mul_of_pos_right hq he
        rwa [norm_div, div_lt_iff₀ (norm_pos_iff.2 h7)] at h8
      have g3 : y.2.1 (nodeOf x) ≠ 0 → ‖c‖ / S.ρ < ‖z * Complex.exp (-u)‖ := fun h0 => by
        rw [div_lt_iff₀ hS, mul_comm]
        exact (g3' fun h => h0 (gluingConst_eq_zero_iff.1 h)).trans_le (mul_le_mul_of_nonneg_right r2 (norm_nonneg _))
      obtain ⟨-, -, -, m4⟩ := a3 x _ g1 g3
      rw [hN]
      refine ⟨g1'.trans_le g0, fun h0 => ?_, ?_⟩
      · have h4 : c ≠ 0 := fun h => h0 (by rw [a0, h, zero_mul])
        have h5 := g3' h4
        have h6 : 0 < ‖z * Complex.exp (-u)‖ := by
          rcases (norm_nonneg (z * Complex.exp (-u))).lt_or_eq with h | h
          · exact h
          · rw [← h, mul_zero] at h5; exact absurd h5 (not_lt.2 (norm_nonneg _))
        rw [a0, norm_mul]
        calc ‖c‖ * ‖Complex.exp (-β y)‖ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left a4.le (norm_nonneg _)
          _ < ρ * Real.exp 1 * ‖z * Complex.exp (-u)‖ * M := mul_lt_mul_of_pos_right h5 hM0
          _ = ρ * Real.exp 1 * M * ‖z * Complex.exp (-u)‖ := by ring
          _ ≤ R * ‖z * Complex.exp (-u)‖ := mul_le_mul_of_nonneg_right r3 h6.le
      rw [m4, ← hc, g2]
      have k1' : S.U x (y, (z * Complex.exp (-u), c / z * Complex.exp u)) = u := k1.symm
      rw [k1', mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end Vary

end SFT
