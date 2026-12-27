import SFT.Building.ConvergesNeckEnds
import SFT.Building.LimitAnglesGlue
import SFT.Building.DropCylinderAngle

/-!
# The derivative of the `ℝ`-component at an end

HWZ, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), Section 5;
Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3, Definition 3.2.

* `NodedSurface.EndRep.eventually_ds_le`: if `a - (± T s + c)` is of class `H^{3,δ}` at an end, then `|a_s| ≤ T + 1` for all large `s`.
* **`DomRep.eventually_ds_le`**: this holds for the `B_n` at the necks which are not glued, in the coordinates of the discs of the limit.
* **`DomRep.eventually_match`**: the phases at the two sides of an interface which is not glued satisfy the matching condition of `B_n`, with the direction of the gluing parameter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `s` from `e^{-2π(s + it)}`. -/
theorem neg_log_expPolar (p : ℝ × ℝ) : -Real.log ‖expPolar p‖ / (2 * Real.pi) = p.1 := by
  have := Real.pi_pos
  rw [GWMemoir.norm_expPolar, Real.log_exp]; field_simp

/-- Statements near `0` hold on the half-cylinders far out. -/
theorem eventually_expPolar {T : ℂ → Prop} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), T w) : ∀ᶠ s : ℝ in atTop, ∀ t, T (expPolar (s, t)) := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  have h2 : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  filter_upwards [h2.eventually (gt_mem_nhds hr)] with s hs t
  exact h1 (by rw [dist_zero_right, GWMemoir.norm_expPolar]; exact hs) (expPolar_ne_zero _)

/-- **The derivative `a_s` is bounded far out on an end.** -/
theorem NodedSurface.EndRep.eventually_ds_le {X : NodedSurface} {δ ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {c : ℝ} {γ : EmbeddedLoop E Q}
    (h : X.EndRep 3 δ ε P a u φ c γ) (hε : IsEndSign ε) (hδ : 0 < δ) (hφ : X.IsHolChart φ x) (ha : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 a y) :
    ∀ᶠ s : ℝ in atTop, ∀ t, |fderiv ℝ (fun p => a (X.polar φ p)) (s, t) (1, 0)| ≤ P.T + 1 := by
  have : Nonempty X.S := ⟨x⟩
  set F : ℂ → ℝ := fun w => a (φ.symm w) - ε * P.T * (-Real.log ‖w‖ / (2 * Real.pi)) with hF
  have hFp : ∀ p, F (expPolar p) = a (X.polar φ p) - ε * P.T * p.1 := fun p => by simp only [hF, neg_log_expPolar]; rfl
  have hFc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 F w := by
    filter_upwards [hφ.contDiffAt_read (f := id) ha contMDiff_id, self_mem_nhdsWithin] with w h1 h2
    exact h1.sub (contDiffAt_const.mul (((contDiffAt_norm ℝ h2).log (norm_ne_zero_iff.2 h2)).neg.div_const _))
  have h1 : PolBd F := polBd_of_end (k := 3) le_rfl hδ hFc (g := fun _ => c) contDiff_const (M := 0) (fun t => by simp) (by
    convert h.a_cls using 2 with p
    rw [hFp]; ring)
  obtain ⟨g, C, hg, hC, h2⟩ := h1
  have h3 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), C * ‖w‖ ^ g * (2 * Real.pi) < 1 := by
    have h4 : Tendsto (fun w : ℂ => C * ‖w‖ ^ g * (2 * Real.pi)) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖ ^ g * (2 * Real.pi))) :=
      ((tendsto_const_nhds.mul ((continuous_norm.tendsto (0 : ℂ)).rpow_const (Or.inr hg.le))).mul_const _)
    rw [norm_zero, Real.zero_rpow hg.ne', mul_zero, zero_mul] at h4
    exact nhdsWithin_le_nhds (h4.eventually (gt_mem_nhds one_pos))
  filter_upwards [eventually_expPolar (h2.and h3)] with s hs t
  obtain ⟨⟨h4, h5, -⟩, h6⟩ := hs t
  have h7 : HasFDerivAt (fun p => a (X.polar φ p)) ((fderiv ℝ F (expPolar (s, t))).comp (expPolar (s, t) • areaPLin) + (ε * P.T) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := by
    have h8 := ((h4.differentiableAt one_ne_zero).hasFDerivAt.comp (s, t) (areaP_hasFDerivAt_expPolar (s, t))).add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (ε * P.T))
    refine h8.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    change a (X.polar φ p) = F (expPolar p) + ε * P.T * p.1
    rw [hFp]; ring
  have h9 : expPolar (s, t) * areaPLin (1, 0) = (-2 * Real.pi : ℝ) • expPolar (s, t) := by
    rw [areaPLin_apply, Complex.real_smul]; push_cast; ring
  rw [h7.fderiv]
  change |fderiv ℝ F (expPolar (s, t)) (expPolar (s, t) * areaPLin (1, 0)) + ε * P.T * 1| ≤ _
  rw [h9, map_smul, smul_eq_mul, mul_one]
  have hπ := Real.pi_pos
  have b1 : |ε * P.T| = P.T := by rcases hε with rfl | rfl <;> simp [abs_of_pos P.T_pos]
  have b2 : |-2 * Real.pi * fderiv ℝ F (expPolar (s, t)) (expPolar (s, t))| ≤ 1 := by
    rw [abs_mul, show |(-2 * Real.pi : ℝ)| = 2 * Real.pi by rw [neg_mul, abs_neg, abs_of_pos (by positivity)]]
    rw [Real.norm_eq_abs] at h5
    nlinarith
  linarith [abs_add_le (-2 * Real.pi * fderiv ℝ F (expPolar (s, t)) (expPolar (s, t))) (ε * P.T)]

private theorem mem_of_eqs {S V : Type} (A : S → S → Set (V × V)) {y y' z z' : S} {a a' b b' : V} (h1 : y = z) (h2 : y' = z') (h3 : a = b) (h4 : a' = b') (h : (b, b') ∈ A z z') : (a, a') ∈ A y y' := by
  subst h1 h2 h3 h4; exact h

variable {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {δ₀ : OrbitsStar H → ℝ} {B : BuildingData H (NodedSurface.sigma X)} {P F₀ : Set (NodedSurface.sigma X).S}

namespace DomRep

variable {ι : Type} {𝒰 : Ultrafilter ι} {Z : ι → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕)

/-- **The derivative `a_s` of the `B_n` is bounded far out** at the punctures which are not glued. -/
theorem eventually_ds_le (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsBuilding 3 δ₀) (hδ : ∀ o, 0 < δ₀ o) (hδ' : ∀ o, δ₀ o < 2 * Real.pi) :
    ∀ᶠ i in 𝒰, ∀ z ∈ B.punct, (R.cc i).at' z = 0 → ∀ O : orbits H, B.orbit z = some O → ∀ᶠ s : ℝ in atTop, ∀ t, |fderiv ℝ (R.cylA i z) (s, t) (1, 0)| ≤ O.1.T + 1 := by
  filter_upwards [R.eventually_endRep hB hBn hδ hδ'] with i ⟨hk, e, he, h1⟩ z hz h0 O hO
  obtain ⟨ε, hε⟩ : ∃ ε, B.IsSign z ε := hz.elim (fun h => ⟨1, Or.inl ⟨h, rfl⟩⟩) fun h => ⟨-1, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨φ', k1, k2, -, c, γ, -, h2⟩ := h1 z hz h0 O hO ε hε
  have hpb := (hBn i).pull e le_rfl hδ
  refine (h2.eventually_ds_le hε.isEndSign (hδ _) k1 ((hpb.eventually_punct _).mono fun y hy => hpb.contMDiffAt_a le_rfl hy.1 hy.2.1)).mono fun s hs t => ?_
  have h3 : R.cylA i z = fun p => ((Bn i).pull e).a ((MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).polar φ' p) - Λ.s (B.floor z) i := funext fun p => by
    rw [k2]
    exact congrArg (fun y => (Bn i).a y - Λ.s (B.floor z) i) (he _ _).1.symm
  rw [h3, fderiv_sub_const]
  exact hs t

/-- **The matching condition of `B_n` at an interface which is not glued**: along the rays `t = 0` and `t = ϑ` the maps have the same limit, if the direction of the parameter is `e^{-2πiϑ}`. -/
theorem eventually_match (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsBuilding 3 δ₀) (hδ : ∀ o, 0 < δ₀ o) (hδ' : ∀ o, δ₀ o < 2 * Real.pi) {c : I} {x : General.nodalPts (X c)}
    (h : B.IsIface (inc X c x.1) (inc X c (partner x).1)) {d : ι → ℂ}
    (hd : ∀ᶠ n in 𝒰, (R.cc n c).at' x = 0 → ∀ v : E2 × E2,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.ψ n c) ((𝓕.𝔅.𝒟 c).proj (R.cc n c) x.1) (((𝓕.𝔅.𝒟 c).plumb (R.cc n c)).dproj x.1 v.1),
          mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.ψ n c) ((𝓕.𝔅.𝒟 c).proj (R.cc n c) (partner x).1) (((𝓕.𝔅.𝒟 c).plumb (R.cc n c)).dproj (partner x).1 v.2)) ∈
            (Bn n).angle (inc (Z n) c (R.pt n c x.1)) (inc (Z n) c (R.pt n c (partner x).1)) ↔
          ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 v = r * d n) :
    ∀ᶠ i in 𝒰, (R.cc i c).at' x = 0 → ∀ ϑ : ℝ, d i = Complex.exp (-2 * Real.pi * ϑ * Complex.I) →
      ∃ q, Tendsto (fun s : ℝ => R.cylU i (inc X c x.1) (s, 0)) atTop (𝓝 q) ∧ Tendsto (fun s : ℝ => R.cylU i (inc X c (partner x).1) (s, ϑ)) atTop (𝓝 q) := by
  filter_upwards [R.eventually_endRep hB hBn hδ hδ', hd] with i ⟨hk, e, he, h1⟩ hd h0 ϑ hϑ
  have hz : inc X c x.1 ∈ B.posAll := Or.inr ⟨_, h⟩
  have hz' : inc X c (partner x).1 ∈ B.negAll := Or.inr ⟨_, h⟩
  have h0a : (R.cc i).at' (inc X c x.1) = 0 := ((R.cc i).at_mk x).trans h0
  have h0b : (R.cc i).at' (inc X c (partner x).1) = 0 := ((R.cc i).at_mk (partner x)).trans (((R.cc i c).at_partner x).trans h0)
  obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 fun h' => (hB.orbit_none _).1 h' (Or.inl hz)
  have hO' : B.orbit (inc X c (partner x).1) = some O := (hB.orbit_iface _ _ h).symm.trans hO
  obtain ⟨φ₁, a1, a2, a3, c₁, γ₁, -, a4⟩ := h1 _ (Or.inl hz) h0a O hO 1 (Or.inl ⟨hz, rfl⟩)
  obtain ⟨φ₂, b1, b2, b3, c₂, γ₂, -, b4⟩ := h1 _ (Or.inr hz') h0b O hO' (-1) (Or.inr ⟨hz', rfl⟩)
  have hpb := (hBn i).pull e le_rfl hδ
  have hc := mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) h.1 h0a
  have hx : inc X c x.1 ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inl (Or.inl hz)
  have hx' : inc X c (partner x).1 ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inl (Or.inr hz')
  obtain ⟨v, hv⟩ := (𝓕.𝔅.isHolChart hx).1.dφ_surjective 1
  obtain ⟨w, hw⟩ := (𝓕.𝔅.isHolChart hx').1.dφ_surjective (Complex.exp (-2 * Real.pi * ϑ * Complex.I))
  have hcx : 𝓕.𝔅.chart (inc X c x.1) = sigmaChart c ((𝓕.𝔅.𝒟 c).chart x) := chart_iface hB 𝓕.𝔅 x
  have hcx' : 𝓕.𝔅.chart (inc X c (partner x).1) = sigmaChart c ((𝓕.𝔅.𝒟 c).chart (partner x)) := chart_iface hB 𝓕.𝔅 (partner x)
  have m1 := (hd h0 (v, w)).2 ⟨1, one_pos, by
    have e1 := areaMD_piece ((𝓕.𝔅.𝒟 c).chart x) x.1 v
    have e2 := areaMD_piece ((𝓕.𝔅.𝒟 c).chart (partner x)) (partner x).1 w
    rw [← hcx, hv] at e1
    rw [← hcx', hw] at e2
    rw [dProd, ← e1, ← e2, hϑ]; push_cast; ring⟩
  have m2 : (MultiDisks.D 𝓕.𝔅.𝒟 (R.cc i) hk (inc X c x.1) v, MultiDisks.D 𝓕.𝔅.𝒟 (R.cc i) hk (inc X c (partner x).1) w) ∈
      ((Bn i).pull e).angle (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk (inc X c x.1)) (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk (inc X c (partner x).1)) := by
    change (e.D _ _, e.D _ _) ∈ (Bn i).angle _ _
    exact mem_of_eqs (Bn i).angle (he c x.1).1 (he c (partner x).1).1 ((he c x.1).2 (MultiDisks.core_subset_dom hc.1) v) ((he c (partner x).1).2 (MultiDisks.core_subset_dom hc.2) w) m1
  obtain ⟨q, q1, q2⟩ := hpb.angle_match _ _ _ m2
  have r1 := (a4.isDirLimit_iff (Or.inl rfl) le_rfl (hδ' _) a1 (r := 1) (θ := 0) one_pos (by rw [a3, hv]; simp)).1 q1
  have r2 := (b4.isDirLimit_iff (Or.inr rfl) le_rfl (hδ' _) b1 (r := 1) (θ := ϑ) one_pos (by rw [b3, hw]; simp)).1 q2
  have t1 := a4.tendsto_u le_rfl 0
  have t2 := b4.tendsto_u le_rfl ϑ
  rw [← r1] at t1
  rw [← r2] at t2
  refine ⟨q, t1.congr fun s => ?_, t2.congr fun s => ?_⟩
  · rw [a2]; exact congrArg (Bn i).u (he _ _).1
  · rw [b2]; exact congrArg (Bn i).u (he _ _).1

end DomRep

end SFT
