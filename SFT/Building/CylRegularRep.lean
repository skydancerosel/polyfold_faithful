import SFT.Building.CylRegularRepIso
import SFT.Building.CylRegularRepFlat
import SFT.Building.CylinderMaps
import SFT.Building.AreaLocal

/-!
# Holomorphic cylinders without energy are regular

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1 (trivial cylinders) and §18.3.

* `exists_sphereIso`: a sphere with two points is isomorphic to `(S², 0, ∞)`.
* **`exists_iso_cyl`**: a `J̃`-holomorphic map `(a, u)` on a sphere without nodes, with a positive puncture `z` and a negative puncture `z'` at the same periodic orbit `P` and with `u^*ω = 0`, is the trivial
  cylinder `(T s, γ(k t))` after a holomorphic isomorphism of the sphere and a shift in `ℝ`.
* **`cyl_regular_rep`**: its linearized operator with asymptotic constants is onto, on every level and with any admissible weights at the two punctures; the kernel has dimension `2` and consists of the
  fields `b ∂_a + λ R(u)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. The sphere -/

section Sphere

variable {X : NodedSurface} {z z' : X.S}

/-- **A sphere with two points is `(S², 0, ∞)`.** -/
theorem exists_sphereIso (hs : SimplyConnectedSpace (connectedComponent z)) (hC : connectedComponent z = univ) (hN : X.nodes = ∅) (hne : z ≠ z') :
    ∃ e : X.Iso (spheres Unit), e.φ z = sp () zeroS ∧ e.φ z' = sp () inftyS := by
  have : Nonempty X.S := ⟨z⟩
  obtain ⟨g₀, hg₀⟩ := exists_spherePar (X := X.conn) (p := z) hs
  obtain ⟨g, hg, hg1, hg2⟩ := exists_spherePar_two hg₀ hne.symm (hC ▸ mem_univ z' : z' ∈ connectedComponent z) mem_connectedComponent
  let G : (spheres Unit).S → X.S := fun y => g y.2
  have hGs : ∀ p, G (sp () p) = g p := fun _ => rfl
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ G := fun y => by
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    exact contMDiffAt_sp_iff.2 (hg.smooth p)
  have hD : ∀ p, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G (sp () p) : E2 →L[ℝ] E2) = p1soDg X.conn g p := fun p => mfderiv_sp hGs p
  have hb : Bijective G := by
    constructor
    · intro y y' h
      obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
      obtain ⟨⟨⟩, p', rfl⟩ := sp_surj y'
      exact congrArg (sp ()) (hg.inj h)
    · intro y
      have hy : y ∈ range g := by
        rw [hg.range_eq]; exact (hC ▸ mem_univ y : y ∈ connectedComponent z)
      obtain ⟨p, rfl⟩ := hy
      exact ⟨sp () p, rfl⟩
  obtain ⟨ψ, hψ⟩ := p1so_diffeo hsm hb fun y => by
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    rw [hD]; exact hg.dinj p
  refine ⟨⟨ψ, fun q => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hb.2 q
    set S : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y with hS
    set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ (G y) with hT
    have hTS : ∀ v, T (S v) = v := fun v => by
      have h1 := mfderiv_comp y ((ψ.contMDiff (G y)).mdifferentiableAt (by simp)) ((hsm y).mdifferentiableAt (by simp))
      have h2 : ψ ∘ G = id := funext hψ
      rw [h2, mfderiv_id] at h1
      exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm
    have hSs : Surjective S := (LinearMap.injective_iff_surjective (f := (S : E2 →ₗ[ℝ] E2))).1 fun a b h => by rw [← hTS a, ← hTS b]; exact congrArg T h
    have hSJ : ∀ v, S ((spheres Unit).j.J y v) = X.j.J (G y) (S v) := fun v => by
      obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
      rw [hS, hD, hGs]
      exact hg.holo p v
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := hSs w
    change T (X.j.J (G y) (S v)) = (spheres Unit).j.J (ψ (G y)) (T (S v))
    rw [← hSJ, hTS, hTS, hψ]
  · rw [hN, image_empty, nodes_spheres]
  · change ψ z = _
    rw [← hg2]; exact hψ (sp () zeroS)
  · change ψ z' = _
    rw [← hg1]; exact hψ (sp () inftyS)

end Sphere

/-! ## 2. The map -/

section Map

open NodedSurface CylEnd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {z z' : X.S} {P : PeriodicOrbit E Q}

include 𝒜 in
/-- **A `J̃`-holomorphic map without energy on a cylinder with the same orbit at both ends is a trivial cylinder**, up to an isomorphism of the domain and a shift in `ℝ`. -/
theorem exists_iso_cyl (hs : SimplyConnectedSpace (connectedComponent z)) (hC : connectedComponent z = univ) (hN : X.nodes = ∅) (hne : z ≠ z') (hΓ : W.pts = {z, z'})
    (h : W.IsSmoothCylMap J.Jtilde a u) (hol : ∀ y ∉ W.pts, ∀ v, X.tmap a u y (X.j.J y v) = J.Jtilde (u y) (X.tmap a u y v)) (h0 : ∀ y ∉ W.pts, ∀ v, pullOm H.om u y v (X.j.J y v) = 0)
    {φ φ' : OpenPartialHomeomorph X.S ℂ} {c c' : ℝ} {γ γ' : EmbeddedLoop E Q} (h1 : OrbitEndAt W J a u z φ 1 c P γ) (h2 : OrbitEndAt W J a u z' φ' (-1) c' P γ') :
    ∃ (e : X.Iso (spheres Unit)) (c₀ : ℝ), ∃ γ₁ ∈ P.reps, e.φ z = sp () zeroS ∧ e.φ z' = sp () inftyS ∧ (∀ y ∉ W.pts, a y = cylA P (e.φ y) + c₀) ∧ ∀ y ∉ W.pts, u y = cylU P γ₁ (e.φ y) := by
  obtain ⟨e, ez, ez'⟩ := exists_sphereIso hs hC hN hne
  have hφ : X.IsHolChart (e.chart zt) z := NodedSurface.IsHolChart.comp_iso e (by rw [ez]; exact hz)
  have hφ' : X.IsHolChart (e.chart et) z' := NodedSurface.IsHolChart.comp_iso e (by rw [ez']; exact he)
  let w : ℝ × ℝ → X.S := fun p => X.polar (e.chart zt) p
  have hw : ∀ p, e.φ (w p) = pt p := fun p => (e.φ_polar zt p).trans (polar_z p)
  have hw' : ∀ p, X.polar (e.chart et) p = w (-p) := fun p => e.φ.injective ((e.φ_polar et p).trans ((polar_e p).trans (hw _).symm))
  have hwt : ∀ p, expPolar p ∈ (e.chart zt).target := fun p => by rw [e.chart_target]; exact tz _
  have hpt : ∀ y ∉ W.pts, ∃ p, w p = y := fun y hy => by
    obtain ⟨⟨⟩, q, hq⟩ := sp_surj (e.φ y)
    have h3 : q ≠ zeroS := fun h' => hy (hΓ ▸ Or.inl (e.φ.injective (hq.trans ((congrArg (sp ()) h').trans ez.symm))))
    have h4 : q ≠ inftyS := fun h' => hy (hΓ ▸ Or.inr (e.φ.injective (hq.trans ((congrArg (sp ()) h').trans ez'.symm))))
    have h5 := mem_zetaS_source.2 h4
    obtain ⟨p, hp, -⟩ := exists_expPolar_eq (zetaS_ne_zero h5 h3)
    refine ⟨p, e.φ.injective ((hw p).trans (Eq.trans ?_ hq.symm))⟩
    rw [CylEnd.pt, hp, zetaS.left_inv h5]
  have hwp : ∀ p, w p ∉ W.pts := fun p hp => by
    rw [hΓ] at hp
    have h3 : zt (pt p) ≠ 0 := by rw [zt_pt]; exact expPolar_ne_zero p
    rcases hp with hp | hp
    · refine h3 ?_
      rw [← hw, hp, ez]; exact hz.2.1
    · have h4 : sp () inftyS ∈ (liftChart () zetaS).source := by rw [← ez', ← hp, hw]; exact pt_zs p
      rw [liftChart, OpenPartialHomeomorph.lift_openEmbedding_source] at h4
      obtain ⟨q, hq, h5⟩ := h4
      exact mem_zetaS_source.1 hq (sp_inj.1 h5).2
  have hsm : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X.S → V}, (∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ g y) → ContDiff ℝ ∞ fun p => g (w p) := fun {V _ _ g} hg =>
    contDiff_iff_contDiffAt.2 fun p => (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) (expPolar p) (hg _ (hwp p)) (hφ.smooth_symm _ (hwt p)))).comp p contDiff_expPolar.contDiffAt
  have sa : ContDiff ℝ ∞ fun p => a (w p) := hsm fun y hy => (h.smooth y hy).1
  have sv : ContDiff ℝ ∞ fun p => Φ (u (w p)) := hsm fun y hy => smooth_emb 𝒜 (h.smooth y hy).2
  let ρ : (ι → ℝ) → ι → ℝ := fun x => (𝒜.A x (1, 0)).2
  have hρ : ContDiff ℝ ∞ ρ := contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const)
  have hρ' : ∀ q, ρ (Φ q) = tanMap E Φ q (H.reeb q) := fun q => congrArg Prod.snd (𝒜.A_one q)
  -- the derivative of `u`
  have hdu : ∀ y ∉ W.pts, ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v = -(X.d a y (X.j.J y v)) • H.reeb (u y) := fun y hy v => by
    have h3 := hol y hy v
    rw [J.Jtilde_apply] at h3
    have h4 : X.d a y (X.j.J y v) = -H.lam (u y) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v] := congrArg Prod.fst h3
    have h5 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) (X.j.J y v) = X.d a y v • H.reeb (u y) + J.J (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v) := congrArg Prod.snd h3
    have h6 : pullOm H.om u y v (X.j.J y v) = 0 := h0 y hy v
    have h7 : H.om (u y) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) (X.j.J y v)] = 0 :=
      (twoL_apply _ _ _).symm.trans ((pullOm_apply _ _).symm.trans h6)
    rw [h5] at h7
    rw [h4, neg_neg]
    exact eq_smul_reeb_of_om J _ h7
  have hJJ : ∀ (y : X.S) (v : E2), X.j.J y (X.j.J y v) = -v := fun y v => EndSystem.EndBundle.J_J v
  have hdV : ∀ y ∉ W.pts, ∀ v, X.d (fun y => Φ (u y)) y v = -(X.d a y (X.j.J y v)) • ρ (Φ (u y)) := fun y hy v => by
    have h3 := (𝒜.hasMFDerivAt_emb (u y)).comp y ((h.smooth y hy).2.mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : X.d (fun y => Φ (u y)) y v = tanMap E Φ (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v) := congrArg (fun L : E2 →L[ℝ] ι → ℝ => L v) h3.mfderiv
    rw [h4, hdu y hy, map_smul, hρ']
  have dA := fun p => hφ.fderiv_st (hwt p) ((h.smooth _ (hwp p)).1.mdifferentiableAt (by simp))
  have dV := fun p => hφ.fderiv_st (hwt p) ((smooth_emb 𝒜 (h.smooth _ (hwp p)).2).mdifferentiableAt (by simp))
  -- the ends
  have hw0 : ∀ x, 0 < W.w 0 x ∧ W.w 0 x < 2 * Real.pi := fun x => ⟨W.w_pos 0 x, W.lt 0 x⟩
  have r1 : X.EndRep 3 (W.w 0 z) 1 P a u φ c γ := ⟨h1.end_.a_cls 3 0, fun f hf => h1.end_.u_cls f hf 3 0⟩
  have r2 : X.EndRep 3 (W.w 0 z') (-1) P a u φ' c' γ' := ⟨h2.end_.a_cls 3 0, fun f hf => h2.end_.u_cls f hf 3 0⟩
  obtain ⟨ζ₁, -, t1⟩ := r1.change h1.sign (by omega) (hw0 _).1.le (hw0 _).2 h1.end_.hol hφ
  obtain ⟨ζ₂, -, t2⟩ := r2.change h2.sign (by omega) (hw0 _).1.le (hw0 _).2 h2.end_.hol hφ'
  have hbd : ∃ M, ∀ p, |a (w p) - P.T * p.1| ≤ M := by
    have b1 := tendsto_of_end (by omega) (hw0 _).1 t1.a_cls
    have b2 := tendsto_of_end (by omega) (hw0 _).1 t2.a_cls
    generalize c + 1 * P.T * ζ₁.re = d₁ at b1
    generalize c' + -1 * P.T * ζ₂.re = d₂ at b2
    have hev : ∀ {f : ℝ × ℝ → ℝ}, Tendsto f (comap Prod.fst atTop) (𝓝 0) → ∃ s, ∀ p : ℝ × ℝ, s ≤ p.1 → |f p| ≤ 1 := fun {f} hf => by
      obtain ⟨t, ht, h4⟩ := mem_comap.1 (hf.eventually (closedBall_mem_nhds (0 : ℝ) one_pos))
      obtain ⟨s, hs⟩ := mem_atTop_sets.1 ht
      exact ⟨s, fun p hp => by simpa using h4 (hs p.1 hp)⟩
    obtain ⟨s₁, hs₁⟩ := hev b1
    obtain ⟨s₂, hs₂⟩ := hev b2
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -s₂) (b := s₁)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn (f := fun p => a (w p) - P.T * p.1)
      (sa.continuous.sub (continuous_const.mul continuous_fst)).continuousOn
    refine ⟨max M (max (1 + |d₁|) (1 + |d₂|)), fun p => ?_⟩
    rcases le_total s₁ p.1 with h4 | h4
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      have h5 := hs₁ p h4
      have h6 : a (w p) - P.T * p.1 = (a (w p) - (1 * P.T * p.1 + d₁)) + d₁ := by ring
      rw [h6]; exact (abs_add_le _ _).trans (by linarith)
    rcases le_total s₂ (-p.1) with h5 | h5
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      have h6 := hs₂ (-p) h5
      rw [hw', neg_neg] at h6
      have h7 : a (w p) - P.T * p.1 = (a (w p) - (-1 * P.T * (-p).1 + d₂)) + d₂ := by rw [Prod.fst_neg]; ring
      rw [h7]; exact (abs_add_le _ _).trans (by linarith)
    · refine le_trans ?_ (le_max_left _ _)
      have h6 : w (p.1, Int.fract p.2) = w p := by
        have hpp : Function.Periodic (fun t => X.polar (e.chart zt) (p.1, t)) 1 := fun t => X.polar_add_one _ p.1 t
        have := hpp.sub_int_mul_eq (x := p.2) ⌊p.2⌋
        rwa [mul_one] at this
      have h7 := hM (p.1, Int.fract p.2) ⟨⟨by linarith, h4⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rwa [h6] at h7
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨⟨c₀, hc₀⟩, hv⟩ := flat_cylinder (ρ := ρ) (T := P.T) sa sv hρ (fun p => by rw [(dV p).1, (dA p).2, hdV _ (hwp p)]) (fun p => by rw [(dV p).2, (dA p).1, hdV _ (hwp p), hJJ, map_neg, neg_neg])
    (fun p => by
      rw [hρ']
      intro h3
      have h4 := 𝒜.injective_tan _ (h3.trans (map_zero _).symm)
      have h5 := H.lam_reeb (u (w p))
      rw [h4] at h5
      have h6 := H.lam_smul (u (w p)) 0 0
      rw [zero_smul, zero_mul] at h6
      rw [h6] at h5; exact zero_ne_one h5) hM
  refine ⟨e, c₀, _, loopRot_mem h1.mem ((1 * P.k * ζ₁.im : ℝ) : AddCircle (1 : ℝ)), ez, ez', fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨p, rfl⟩ := hpt y hy
    rw [hw, cylA_pt]; exact hc₀ p
  · obtain ⟨⟨s, t⟩, rfl⟩ := hpt y hy
    rw [hw, cylU_pt]
    refine 𝒜.emb.injective ?_
    have h3 := (𝒜.emb.contMDiff.continuous.tendsto _).comp (t1.tendsto_u le_rfl t)
    have h4 : (Φ ∘ fun s => u (X.polar (e.chart zt) (s, t))) = fun _ => Φ (u (w (s, t))) := funext fun s' => hv s' s t
    rw [h4] at h3
    refine (tendsto_nhds_unique tendsto_const_nhds h3).trans (congrArg Φ ?_)
    exact congrArg (fun r : ℝ => (loopRot γ ((1 * P.k * ζ₁.im : ℝ) : AddCircle (1 : ℝ))).1 (r : AddCircle (1 : ℝ))) (by rw [one_mul])

/-- **The linearized operator with asymptotic constants is onto at every `J̃`-holomorphic cylinder without energy which has the same orbit, possibly multiply covered, at both ends**; the parametrization is
arbitrary. The kernel has dimension `2` and consists of the constants `b ∂_a + λ R(u)`. All choices at the punctures are allowed, and all admissible weights, which may be different at `z` and `z'`. -/
theorem cyl_regular_rep (hs : SimplyConnectedSpace (connectedComponent z)) (hC : connectedComponent z = univ) (hN : X.nodes = ∅) (hne : z ≠ z') (hΓ : W.pts = {z, z'})
    (h : W.IsSmoothCylMap J.Jtilde a u) (hol : ∀ y ∉ W.pts, ∀ v, X.tmap a u y (X.j.J y v) = J.Jtilde (u y) (X.tmap a u y v)) (h0 : ∀ y ∉ W.pts, ∀ v, pullOm H.om u y v (X.j.J y v) = 0)
    {φ φ' : OpenPartialHomeomorph X.S ℂ} {c c' : ℝ} {γ γ' : EmbeddedLoop E Q} (h1 : OrbitEndAt W J a u z φ 1 c P γ) (h2 : OrbitEndAt W J a u z' φ' (-1) c' P γ')
    [Fintype W.Γ] (D : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    Surjective ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) ∧
      finrank ℝ (LinearMap.ker ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) = 2 ∧
      ∀ x : ((ScBanach.const (W.Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m,
        (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m x = 0 ↔ ∃ c : ℝ × ℝ, ∀ y ∉ W.pts,
          EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + (D.fields 𝒜 h).X x.1 y = constSec H Φ u c y := by
  classical
  obtain ⟨e, c₀, γ₁, hγ₁, ez, ez', ha, hu⟩ := exists_iso_cyl 𝒜 hs hC hN hne hΓ h hol h0 h1 h2
  have hWD : W.D = ∅ := eq_empty_of_forall_notMem fun p hp => by have := W.sub hp; rw [hN] at this; exact this
  have hWΓ : W.Γ = {z, z'} := by
    rw [← hΓ]
    refine Subset.antisymm (fun x hx => Or.inl hx) ?_
    rintro x (hx | ⟨p, hp, -⟩)
    · exact hx
    · rw [hWD] at hp; exact hp.elim
  let w : Weights (fun m => W.w m z') (fun m => W.w m z) := ⟨fun m => W.w_pos m _, fun m => W.w_pos m _, W.mono _, W.mono _, fun m => W.lt m _, fun m => W.lt m _⟩
  have hc : EndSystem.CompatOn e W (sphEnd w) := by
    refine ⟨fun x => ?_, fun x y => ?_, fun m x hx => ?_⟩
    · rw [hWΓ]
      change (x = z ∨ x = z') ↔ (e.φ x = sp () zeroS ∨ e.φ x = sp () inftyS)
      rw [← ez, ← ez']
      exact or_congr e.φ.injective.eq_iff.symm e.φ.injective.eq_iff.symm
    · rw [hWD]; exact Iff.rfl
    · rw [hΓ] at hx
      change _ = if e.φ x = pI then W.w m z' else W.w m z
      rcases hx with rfl | rfl
      · rw [if_neg]; rw [ez]; exact fun h' => zeroS_ne_inftyS (sp_inj.1 h').2
      · rw [if_pos ez']
  have h' : (sphEnd w).IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ₁) := EndSystem.IsSmoothCylMap.pull (c₀ := -c₀) hc.symm
    (fun y hy => by rw [ha _ fun h1 => hy ((hc.symm.pts y).2 h1), e.φ_symm_apply]; ring) (fun y hy => by rw [hu _ fun h1 => hy ((hc.symm.pts y).2 h1), e.φ_symm_apply]) h rfl
  have : Fintype (sphEnd w).Γ := (sphEnd w).finite.fintype
  obtain ⟨D', hD⟩ := exists_choice_push hc ha hu 𝒜 D
  obtain ⟨S, T, e1, e2⟩ := exists_conj_map hc ha hu 𝒜 h h' D D' hD hℓ m
  obtain ⟨φ₀, hφ₀⟩ := lemma_18_13_std (J := J) h1.reeb γ₁ hγ₁
  obtain ⟨r1, r2, r3⟩ := cyl_regular_sphEnd 𝒜 w h1.reeb hγ₁ h' hφ₀ w.monoa w.monob w.lta w.ltb h2.adm h1.adm D' hℓ m
  have e3 : ∀ x, (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m x = 0 ↔ (D'.fields 𝒜 h').crFull (isMatched_mapBundle 𝒜 h') (isZeroOrder_mapTerm 𝒜 h') hℓ m (S x) = 0 := fun x => by
    rw [← e1, map_eq_zero_iff _ T.injective]
  refine ⟨fun y => ?_, ?_, fun x => (e3 x).trans ((r3 (S x)).trans (exists_congr fun c => ?_))⟩
  · obtain ⟨x, hx⟩ := r1 (T y)
    refine ⟨S.symm x, T.injective ?_⟩
    rw [e1, S.apply_symm_apply, hx]
  · refine Eq.trans ?_ r2
    let K : LinearMap.ker ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap ≃ₗ[ℝ]
        LinearMap.ker ((D'.fields 𝒜 h').crFull (isMatched_mapBundle 𝒜 h') (isZeroOrder_mapTerm 𝒜 h') hℓ m).toLinearMap :=
      S.toLinearEquiv.ofSubmodules _ _ (by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (e3 x).1 hx
        · intro hy
          exact ⟨S.symm y, (e3 _).2 (by rw [S.apply_symm_apply]; exact hy), S.apply_symm_apply y⟩)
    exact K.finrank_eq
  · constructor
    · intro h3 y hy
      rw [e2 x y hy, h3 _ fun h4 => hy ((hc.pts y).2 h4), constSec, constSec, hu y hy]
    · intro h3 y hy
      obtain ⟨y, rfl⟩ := e.surjective y
      have hy' : y ∉ W.pts := fun h4 => hy ((hc.pts y).1 h4)
      rw [← e2 x y hy', h3 y hy', constSec, constSec, hu y hy']

end Map

end SFT
