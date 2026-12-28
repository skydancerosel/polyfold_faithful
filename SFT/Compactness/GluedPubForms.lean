import SFT.Compactness.GluedPubLim
import SFT.Compactness.FloorForms

/-!
# From the forms at the special points to the convergence of the compactness theorem

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.3 and 10.2.  The conditions `PlumbConv` follow from limit data, the forms at the nodal points and at the marked points, and the floors.

* `endLim`: the limits along the directions of a trivial cylinder, or a point.
* `SpecialForm.tendsto_u`, `SpecialForm.tendsto_a`: the limits of the maps on one half of a neck.
* `NodeForms.phase`: the numbers `ρ n x` of the angles.
* `MarkedLim`: the limits at the marked points, from `MarkedForms` or `MarkedFormsStd`; `IsMadeFrom`: the building made from the limit data.
* **`plumbConv_of_forms`**: the conditions `PlumbConv`; **`exists_pubLim_of_forms`**: the convergence `PubLim`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N M : ℕ}

/-! ## 1. The limits of a trivial cylinder along the directions -/

/-- **The limit in the direction `θ`**: `γ(± k t + m)` for `θ = e^{-2πit}`, or the point `q`. -/
def endLim (κ : EndKind H) (m : ℝ) (q : Q) (θ : Circle) : Q :=
  match κ with
  | none => q
  | some (P, b) => (rep P.1).1 (EndKind.wind (some (P, b)) • (-(AddCircle.homeomorphCircle one_ne_zero).symm θ) + (m : S¹))

theorem tendsto_coe_of_dirOf {T : Type*} {𝓕 : Filter T} {p : T → ℝ × ℝ} {θ : Circle} (h : Tendsto (fun t => dirOf (expPolar (p t))) 𝓕 (𝓝 (θ : ℂ))) :
    Tendsto (fun t => ((p t).2 : S¹)) 𝓕 (𝓝 (-(AddCircle.homeomorphCircle one_ne_zero).symm θ)) := by
  have h1 : Tendsto (fun t => AddCircle.toCircle ((-(p t).2 : ℝ) : S¹)) 𝓕 (𝓝 θ) := tendsto_subtype_rng.2 (by simpa only [dirOf_expPolar] using h)
  have h2 := (((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous.tendsto θ).comp h1).neg
  refine h2.congr fun t => ?_
  rw [comp_apply, ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.symm_apply_apply, AddCircle.coe_neg, neg_neg]

variable {Φ : Q → RN N}

/-- The models with convergent constants converge along the directions. -/
theorem tendsto_neckModel (hΦ : IsProperEmbedding E Φ) (κ : EndKind H) {T : Type*} {𝓕 : Filter T} {p : T → ℝ × ℝ} {c m : T → ℝ} {q : T → Q} {m₀ : ℝ} {q₀ : Q} {θ : Circle} (hm : Tendsto m 𝓕 (𝓝 m₀)) (hq : Tendsto q 𝓕 (𝓝 q₀))
    (hp : Tendsto (fun t => dirOf (expPolar (p t))) 𝓕 (𝓝 (θ : ℂ))) : Tendsto (fun t => (neckModel Φ κ (c t) (m t) (q t) (p t)).2) 𝓕 (𝓝 (Φ (endLim κ m₀ q₀ θ))) := by
  rcases κ with _ | ⟨P, b⟩
  · exact (hΦ.contMDiff.continuous.tendsto q₀).comp hq
  · have h1 : Tendsto (fun t => EndKind.wind (some (P, b)) • ((p t).2 : S¹) + (m t : S¹)) 𝓕 (𝓝 (EndKind.wind (some (P, b)) • (-(AddCircle.homeomorphCircle one_ne_zero).symm θ) + (m₀ : S¹))) :=
      ((tendsto_coe_of_dirOf hp).const_smul _).add ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hm)
    have h2 : Continuous (Φ ∘ (rep P.1).1) := hΦ.contMDiff.continuous.comp (rep P.1).2.continuous
    refine ((h2.tendsto _).comp h1).congr fun t => ?_
    rw [neckModel_snd, loopR, comp_apply]
    congr 1
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- **Maps near the models converge along the directions.** -/
theorem tendsto_of_near (hΦ : IsProperEmbedding E Φ) (κ : EndKind H) {S C μ : ℝ} (hμ : 0 < μ) {fin : ℕ → Prop} {R : ℕ → ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {F : ℕ → ℝ × ℝ → SFT.Tgt N} {m₀ : ℝ} {q₀ : Q}
    (near : ∀ᶠ n in atTop, DecaysBoth S C μ (fin n) (R n) (F n) (neckModel Φ κ (c n) (m n) (q n))) (hm : Tendsto m atTop (𝓝 m₀)) (hq : Tendsto q atTop (𝓝 q₀))
    {T : Type*} {𝓕 : Filter T} {n : T → ℕ} {p : T → ℝ × ℝ} {θ : Circle} (hn : Tendsto n 𝓕 atTop) (hp : Tendsto (fun t => (p t).1) 𝓕 atTop) (hR : ∀ᶠ t in 𝓕, fin (n t) → (p t).1 < R (n t) / 2 + 2)
    (hd : Tendsto (fun t => dirOf (expPolar (p t))) 𝓕 (𝓝 (θ : ℂ))) :
    Tendsto (fun t => F (n t) (p t) - neckModel Φ κ (c (n t)) (m (n t)) (q (n t)) (p t)) 𝓕 (𝓝 0) ∧ Tendsto (fun t => (F (n t) (p t)).2) 𝓕 (𝓝 (Φ (endLim κ m₀ q₀ θ))) := by
  have h1 : Tendsto (fun t => F (n t) (p t) - neckModel Φ κ (c (n t)) (m (n t)) (q (n t)) (p t)) 𝓕 (𝓝 0) := by
    have h2 : Tendsto (fun t => C * Real.exp (-(μ * (p t).1))) 𝓕 (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hp.const_mul_atTop hμ)).const_mul C
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hn.eventually near, hp.eventually (eventually_gt_atTop S), hR] with t h3 h4 h5
    have h6 := h3.left.bound 0 (by norm_num) (p t) h4 h5
    rwa [norm_iteratedFDeriv_zero] at h6
  refine ⟨h1, ?_⟩
  have h3 := ((continuous_snd.tendsto (0 : SFT.Tgt N)).comp h1).add (tendsto_neckModel hΦ κ (c := fun t => c (n t)) (hm.comp hn) (hq.comp hn) hd)
  rw [Prod.snd_zero, zero_add] at h3
  exact h3.congr fun t => sub_add_cancel _ _

theorem tendsto_cyl_fst : Tendsto (fun w : ℂ => (SFT.cyl w).1) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[≠] 0) atBot := Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have h2 := (tendsto_neg_atBot_atTop.comp h1).atTop_div_const Real.two_pi_pos
  exact h2.congr fun w => by rw [comp_apply, SFT.cyl, Complex.log_re]

/-- On the half `|w| ≥ √|c|` the distance from the end is at most half of the length. -/
theorem cyl_fst_le {c w : ℂ} (hc : c ≠ 0) (h : √‖c‖ ≤ ‖w‖) : (SFT.cyl w).1 < neckLen c / 2 + 2 := by
  have h1 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h2 : Real.log ‖c‖ / 2 ≤ Real.log ‖w‖ := by
    rw [← Real.log_sqrt h1.le]; exact Real.log_le_log (Real.sqrt_pos.2 h1) h
  have h3 : (SFT.cyl w).1 ≤ neckLen c / 2 := by
    have e1 : (SFT.cyl w).1 = -Real.log ‖w‖ / (2 * Real.pi) := by rw [SFT.cyl, Complex.log_re]
    have e2 : neckLen c / 2 = -(Real.log ‖c‖ / 2) / (2 * Real.pi) := by rw [neckLen]; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) Real.two_pi_pos.le
  linarith

section Special

variable {Y : ℕ → NodalSurface M} {D : GluedSeq Y} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {x : D.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} {ζ : ℕ → ℂ → D.X.S}
  {κ : EndKind H} {S C μ : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {c₀ m₀ : ℝ} {q₀ : Q}

theorem SpecialForm.tendsto_aux (h : SpecialForm D Φ a u σ a₀ u₀ x χ ζ κ S C μ c m q c₀ m₀ q₀) (hΦ : IsProperEmbedding E Φ) (hμ : 0 < μ) {T : Type*} {𝓕 : Filter T} {n : T → ℕ} {w : T → ℂ} {θ : Circle} (hn : Tendsto n 𝓕 atTop)
    (hw : Tendsto w 𝓕 (rayF θ)) (hc : ∀ᶠ t in 𝓕, √‖parAt x (D.c (n t))‖ ≤ ‖w t‖) :
    Tendsto (fun t => ((a (n t) (D.toY (n t) (ζ (n t) (w t))), Φ (u (n t) (D.toY (n t) (ζ (n t) (w t))))) : SFT.Tgt N) - neckModel Φ κ (c (n t)) (m (n t)) (q (n t)) (SFT.cyl (w t))) 𝓕 (𝓝 0) ∧
      Tendsto (fun t => Φ (u (n t) (D.toY (n t) (ζ (n t) (w t))))) 𝓕 (𝓝 (Φ (endLim κ m₀ q₀ θ))) := by
  have h0 : ∀ᶠ t in 𝓕, w t ≠ 0 := hw.eventually (rayF_le θ self_mem_nhdsWithin)
  have h1 := tendsto_of_near hΦ κ hμ h.near h.angle h.point (n := n) (p := fun t => SFT.cyl (w t)) (θ := θ) hn (tendsto_cyl_fst.comp (hw.mono_right (rayF_le θ))) (hc.mono fun t ht hf => cyl_fst_le hf ht)
    (((tendsto_dirOf_rayF θ).comp hw).congr' (h0.mono fun t ht => congrArg dirOf (SFT.expPolar_cyl ht).symm))
  refine ⟨h1.1.congr' (h0.mono fun t ht => ?_), h1.2.congr' (h0.mono fun t ht => ?_)⟩
  · dsimp only [neckRead]; rw [SFT.expPolar_cyl ht]
  · dsimp only [neckRead]; rw [SFT.expPolar_cyl ht]

/-- **The maps have limits along the directions, uniformly on the necks.** -/
theorem SpecialForm.tendsto_u (h : SpecialForm D Φ a u σ a₀ u₀ x χ ζ κ S C μ c m q c₀ m₀ q₀) (hΦ : IsProperEmbedding E Φ) (hμ : 0 < μ) {T : Type*} {𝓕 : Filter T} {n : T → ℕ} {w : T → ℂ} {θ : Circle} (hn : Tendsto n 𝓕 atTop)
    (hw : Tendsto w 𝓕 (rayF θ)) (hc : ∀ᶠ t in 𝓕, √‖parAt x (D.c (n t))‖ ≤ ‖w t‖) : Tendsto (fun t => u (n t) (D.toY (n t) (ζ (n t) (w t)))) 𝓕 (𝓝 (endLim κ m₀ q₀ θ)) :=
  (IsProperEmbedding.isClosedEmbedding (E := E) hΦ).isInducing.tendsto_nhds_iff.2 (h.tendsto_aux hΦ hμ hn hw hc).2

/-- At a point of kind `none` the `ℝ`-components converge after subtraction of the shift. -/
theorem SpecialForm.tendsto_a (h : SpecialForm D Φ a u σ a₀ u₀ x χ ζ (none : EndKind H) S C μ c m q c₀ m₀ q₀) (hΦ : IsProperEmbedding E Φ) (hμ : 0 < μ) {T : Type*} {𝓕 : Filter T} {n : T → ℕ} {w : T → ℂ} {θ : Circle} (hn : Tendsto n 𝓕 atTop)
    (hw : Tendsto w 𝓕 (rayF θ)) (hc : ∀ᶠ t in 𝓕, √‖parAt x (D.c (n t))‖ ≤ ‖w t‖) : Tendsto (fun t => a (n t) (D.toY (n t) (ζ (n t) (w t))) - σ (n t) x) 𝓕 (𝓝 c₀) := by
  have h1 := ((continuous_fst.tendsto (0 : SFT.Tgt N)).comp (h.tendsto_aux hΦ hμ hn hw hc).1).add (h.shift.comp hn)
  rw [Prod.fst_zero, zero_add] at h1
  refine h1.congr fun t => ?_
  change a (n t) _ - (neckModel Φ (none : EndKind H) (c (n t)) (m (n t)) (q (n t)) (SFT.cyl (w t))).1 + (c (n t) - σ (n t) x) = _
  rw [neckModel_fst]; change _ - (0 * _ + _) + _ = _; ring

end Special

/-! ## 2. Convergence near a point -/

section Points

variable {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z] [RegularSpace Z] {F : ℕ → S → Z} {p : S} {v : Z}

/-- Convergence near `p` off `p` gives convergence near `p`, if the maps are continuous at `p`. -/
theorem tendsto_of_punctured [(𝓝[≠] p).NeBot] (h : Tendsto (fun q : ℕ × S => F q.1 q.2) (atTop ×ˢ 𝓝[≠] p) (𝓝 v)) (hF : ∀ᶠ n in atTop, ContinuousAt (F n) p) : Tendsto (fun q : ℕ × S => F q.1 q.2) (atTop ×ˢ 𝓝 p) (𝓝 v) := by
  refine (closed_nhds_basis v).tendsto_right_iff.2 fun K hK => ?_
  obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 (h.eventually hK.1)
  refine eventually_prod_iff.2 ⟨fun n => A n ∧ ContinuousAt (F n) p, hA.and hF, fun q => q ≠ p → O q, eventually_nhdsWithin_iff.1 hO, fun {n} hn {q} hq => ?_⟩
  by_cases hqp : q = p
  · subst hqp
    exact hK.2.mem_of_tendsto (hn.2.tendsto.mono_left nhdsWithin_le_nhds) (hO.mono fun q' hq' => hAO hn.1 hq')
  · exact hAO hn.1 (hq hqp)

/-- The limits converge. -/
theorem tendsto_lim {G : Filter S} {L : S → Z} (h : Tendsto (fun q : ℕ × S => F q.1 q.2) (atTop ×ˢ G) (𝓝 v)) (hL : ∀ᶠ q in G, Tendsto (fun n => F n q) atTop (𝓝 (L q))) : Tendsto L G (𝓝 v) := by
  refine (closed_nhds_basis v).tendsto_right_iff.2 fun K hK => ?_
  obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 (h.eventually hK.1)
  filter_upwards [hL, hO] with q h1 h2 using hK.2.mem_of_tendsto h1 (hA.mono fun n hn => hAO hn h2)

end Points

/-! ## 3. The coordinates at the marked points -/

theorem dirOf_mul_dirOf (z w : ℂ) : dirOf (z * w) = dirOf z * dirOf w := by
  rw [dirOf, dirOf, dirOf, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

/-- Maps which converge to the identity with all derivatives, and fix `0`, keep the directions at `0`. -/
theorem tendsto_rayF_of_conv {g : ℕ → ℂ → ℂ} (h0 : ∀ n, g n 0 = 0) (hg : SmoothConvAt ℂ ℂ atTop g (fun z => z) 0) (θ : Circle) : Tendsto (fun p : ℕ × ℂ => g p.1 p.2) (atTop ×ˢ rayF θ) (rayF θ) := by
  have hj : PointJetConv ⊤ atTop g (fun z : ℂ => z) 0 := hg.jet
  have h1 : Tendsto (fun p : ℕ × ℂ => fderiv ℝ (g p.1) p.2) (atTop ×ˢ 𝓝 0) (𝓝 (ContinuousLinearMap.id ℝ ℂ)) := by
    have h2 := hj.fderiv_top.tendsto_zero
    rwa [show fderiv ℝ (fun z : ℂ => z) 0 = ContinuousLinearMap.id ℝ ℂ from fderiv_fun_id] at h2
  have h2 : Tendsto (fun p : ℕ × ℂ => g p.1 p.2 / p.2) (atTop ×ˢ rayF θ) (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 (hj.smooth.and (h1.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
    have h3 : ∀ᶠ w : ℂ in rayF θ, w ≠ 0 ∧ w ∈ ball (0 : ℂ) r := (rayF_le θ) (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ hr)))
    filter_upwards [tendsto_fst.eventually hA, tendsto_snd.eventually h3] with p hp hw
    have h4 := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := g p.1) (φ := ContinuousLinearMap.id ℝ ℂ) (C := ε / 2) (fun z hz => (hAO hp (hrO hz)).1.differentiableAt (by simp)) (fun z hz => by
      have := (hAO hp (hrO hz)).2; rw [dist_eq_norm] at this; exact this.le) (mem_ball_self hr) hw.2
    rw [h0, sub_zero, sub_zero, ContinuousLinearMap.id_apply] at h4
    have h5 : 0 < ‖p.2‖ := norm_pos_iff.2 hw.1
    rw [dist_eq_norm, div_sub_one hw.1, norm_div, div_lt_iff₀ h5]
    nlinarith
  have h3 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ rayF θ, p.2 ≠ 0 := tendsto_snd.eventually (rayF_le θ self_mem_nhdsWithin)
  have h4 : Tendsto (fun p : ℕ × ℂ => p.2) (atTop ×ˢ rayF θ) (𝓝 0) := tendsto_snd.mono_right ((rayF_le θ).trans nhdsWithin_le_nhds)
  refine tendsto_inf.2 ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, tendsto_comap_iff.2 ?_⟩
  · have h5 := h2.mul h4
    rw [mul_zero] at h5
    exact h5.congr' (h3.mono fun p hp => div_mul_cancel₀ _ hp)
  · filter_upwards [h3, h2.eventually (isOpen_ne.mem_nhds one_ne_zero)] with p h5 h6 h7
    exact h6 (by rw [show g p.1 p.2 = 0 from h7, zero_div])
  · have h5 := ((continuousAt_dirOf one_ne_zero).tendsto.comp h2).mul ((tendsto_dirOf_rayF θ).comp (tendsto_snd (f := atTop (α := ℕ)) (g := rayF θ)))
    have h6 : dirOf 1 = 1 := by simp [dirOf]
    rw [h6, one_mul] at h5
    refine h5.congr' (h3.mono fun p hp => ?_)
    change dirOf (g p.1 p.2 / p.2) * dirOf p.2 = dirOf (g p.1 p.2)
    rw [← dirOf_mul_dirOf, div_mul_cancel₀ _ hp]

section Marked

variable {Y : ℕ → NodalSurface M} {D : GluedSeq Y} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {x : D.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} {ζ : ℕ → ℂ → D.X.S} {ρ : ℝ}
  {κ : EndKind H} {S C μ : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {c₀ m₀ : ℝ} {q₀ : Q}

/-- The limits along the directions at a point which is not nodal, in the coordinate `χ`. -/
theorem SpecialForm.tendsto_u_marked (h : SpecialForm D Φ a u σ a₀ u₀ x χ ζ κ S C μ c m q c₀ m₀ q₀) (hx : x ∉ nodalPts D.X) (hζ : NeckCoord D x χ ζ ρ) (hΦ : IsProperEmbedding E Φ) (hμ : 0 < μ) (θ : Circle) :
    Tendsto (fun p : ℕ × ℂ => u p.1 (D.toY p.1 (χ.symm p.2))) (atTop ×ˢ rayF θ) (𝓝 (endLim κ m₀ q₀ θ)) := by
  obtain ⟨g, g0, g1, g2⟩ := hζ.inv
  have g3 := (Filter.prod_mono_right atTop ((rayF_le θ).trans nhdsWithin_le_nhds)) g2
  refine (h.tendsto_u hΦ hμ (n := fun p : ℕ × ℂ => p.1) (θ := θ) tendsto_fst (tendsto_rayF_of_conv g0 g1 θ) (Eventually.of_forall fun p => ?_)).congr' ?_
  · rw [parAt_of_notMem hx, norm_zero, Real.sqrt_zero]; exact norm_nonneg _
  · filter_upwards [g3] with p hp using congrArg (fun y => u p.1 (D.toY p.1 y)) hp

theorem SpecialForm.tendsto_a_marked (h : SpecialForm D Φ a u σ a₀ u₀ x χ ζ (none : EndKind H) S C μ c m q c₀ m₀ q₀) (hx : x ∉ nodalPts D.X) (hζ : NeckCoord D x χ ζ ρ) (hΦ : IsProperEmbedding E Φ) (hμ : 0 < μ) (θ : Circle) :
    Tendsto (fun p : ℕ × ℂ => a p.1 (D.toY p.1 (χ.symm p.2)) - σ p.1 x) (atTop ×ˢ rayF θ) (𝓝 c₀) := by
  obtain ⟨g, g0, g1, g2⟩ := hζ.inv
  have g3 := (Filter.prod_mono_right atTop ((rayF_le θ).trans nhdsWithin_le_nhds)) g2
  refine (h.tendsto_a hΦ hμ (n := fun p : ℕ × ℂ => p.1) (θ := θ) tendsto_fst (tendsto_rayF_of_conv g0 g1 θ) (Eventually.of_forall fun p => ?_)).congr' ?_
  · rw [parAt_of_notMem hx, norm_zero, Real.sqrt_zero]; exact norm_nonneg _
  · filter_upwards [g3] with p hp using congrArg (fun y => a p.1 (D.toY p.1 y) - σ p.1 x) hp

/-- The limits along the directions, for forms in the coordinate `χ` itself. -/
theorem SpecialForm.tendsto_std (h : SpecialForm D Φ a u σ a₀ u₀ x χ (fun _ => χ.symm) κ S C μ c m q c₀ m₀ q₀) (hx : x ∉ nodalPts D.X) (hΦ : IsProperEmbedding E Φ) (hμ : 0 < μ) (θ : Circle) :
    Tendsto (fun p : ℕ × ℂ => u p.1 (D.toY p.1 (χ.symm p.2))) (atTop ×ˢ rayF θ) (𝓝 (endLim κ m₀ q₀ θ)) ∧ (κ = none → Tendsto (fun p : ℕ × ℂ => a p.1 (D.toY p.1 (χ.symm p.2)) - σ p.1 x) (atTop ×ˢ rayF θ) (𝓝 c₀)) := by
  have h1 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ rayF θ, √‖parAt x (D.c p.1)‖ ≤ ‖p.2‖ := Eventually.of_forall fun p => by
    rw [parAt_of_notMem hx, norm_zero, Real.sqrt_zero]; exact norm_nonneg _
  refine ⟨h.tendsto_u hΦ hμ (n := fun p : ℕ × ℂ => p.1) (w := fun p => p.2) (θ := θ) tendsto_fst tendsto_snd h1, fun hκ => ?_⟩
  subst hκ
  exact h.tendsto_a hΦ hμ (n := fun p : ℕ × ℂ => p.1) (w := fun p => p.2) (θ := θ) tendsto_fst tendsto_snd h1

/-- From the directions to a neighbourhood of `x`. -/
theorem tendsto_of_rays {Z : Type*} [TopologicalSpace Z] {F : ℕ → D.X.S → Z} {v : Z} (hx : x ∈ χ.source) (h0 : χ x = 0) (h : ∀ θ, Tendsto (fun p : ℕ × ℂ => F p.1 (χ.symm p.2)) (atTop ×ˢ rayF θ) (𝓝 v)) :
    Tendsto (fun p : ℕ × D.X.S => F p.1 p.2) (atTop ×ˢ 𝓝[≠] x) (𝓝 v) := by
  have h1 : Tendsto (fun p : ℕ × ℂ => F p.1 (χ.symm p.2)) (atTop ×ˢ 𝓝[≠] 0) (𝓝 v) := fun U hU => eventually_of_rayF fun θ => h θ hU
  have h2 : Tendsto χ (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (χ.continuousAt hx).tendsto; rw [h0] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (χ.open_source.mem_nhds hx)] with q hq hq' h3
      exact hq (χ.injOn hq' hx (h3.trans h0.symm))
  refine (h1.comp (tendsto_fst.prodMk (h2.comp tendsto_snd))).congr' ?_
  filter_upwards [tendsto_snd.eventually (nhdsWithin_le_nhds (χ.open_source.mem_nhds hx))] with p hp
  exact congrArg (F p.1) (χ.left_inv hp)

end Marked

/-! ## 4. The coordinates and the numbers of the angles -/

section Phase

variable {Y : ℕ → NodalSurface M} (D : GluedSeq Y)

theorem continuousAt_toY {n : ℕ} {p : D.X.S} (hp : p ∈ D.𝒟.dom (D.c n)) : ContinuousAt (D.toY n) p :=
  (D.iso n).φ.continuous.continuousAt.comp (GluingRel.continuousAt_proj (G := D.𝒟.plumb (D.c n)) hp)

theorem toY_marked (n : ℕ) (i : Fin M) : D.toY n (D.X.marked i) = (Y n).marked i := (D.iso n).marked i

/-- The data of the gluing for one `n`, without a turn. -/
def plainOne (n : ℕ) : GlueOne D.X (Y n) where
  𝒟 := D.𝒟
  c := D.c n
  k := D.k n
  agrees := D.agrees n
  iso := D.iso n
  τ _ := 0
  ζ := 1
  r x := Circle.exp ((D.c n).at' x).arg
  τ_symm _ := rfl
  phase x _ := by rw [mul_zero, Circle.exp_zero, one_mul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

variable {D}

theorem holChart_nodeChartY {n : ℕ} {x : nodalPts D.X} (h0 : (D.c n).at' x = 0) : HolChart (Y n).j (nodeChartY D n x) := by
  have h1 : (NodedSurface.ofNodal (Y n)).IsHolChart (nodeChartY D n x) (D.toY n x.1) := GlueOne.nodeChart_hol (G := plainOne D n) h0
  have : Nonempty (NodedSurface.ofNodal (Y n)).S := ⟨D.toY n x.1⟩
  exact ⟨h1.holChart.smooth, h1.holChart.smooth_symm, h1.holChart.holo⟩

theorem nodeChartY_symm {n : ℕ} {x : nodalPts D.X} (h0 : (D.c n).at' x = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ∈ (nodeChartY D n x).target ∧ (nodeChartY D n x).symm z = D.toY n ((D.𝒟.chart x).symm z) := by
  have h1 : D.toY n ((D.𝒟.chart x).symm z) ∈ (nodeChartY D n x).source ∧ nodeChartY D n x (D.toY n ((D.𝒟.chart x).symm z)) = z := GlueOne.nodeChart_toZ (G := plainOne D n) (mem_ball_zero_iff.1 hz) h0
  exact ⟨h1.2 ▸ (nodeChartY D n x).map_source h1.1, by rw [← (nodeChartY D n x).left_inv h1.1, h1.2]⟩

variable {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {rate : EndKind H → ℝ} {κ : nodalPts D.X → EndKind H} {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q}

open Classical in
/-- **The numbers of the angles**: `c_n / |c_n|` at a pair which is glued, the number of the angle of `B_n` at an interface of `B_n`. -/
theorem NodeForms.exists_phase (h : NodeForms D Bn Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) {r : nodalPts D.X → Circle} (hr : ∀ x, (r x : ℂ) = expPolar (0, ϑ₀ x)) :
    ∃ ρ : ℕ → nodalPts D.X → Circle, (∀ n x, ρ n (partner x) = ρ n x) ∧ (∀ x, Tendsto (fun n => ρ n x) atTop (𝓝 (r x))) ∧ (∀ n x, (D.c n).at' x ≠ 0 → (D.c n).at' x = (‖(D.c n).at' x‖ : ℂ) * ρ n x) ∧
      ∀ x, (∀ n, (D.c n).at' x = 0) → ∀ P, κ x = some (P, true) → ∀ᶠ n in atTop,
        AngleNum (NodedSurface.ofNodal (Y n)) ((Bn n).angle (D.toY n x.1) (D.toY n (partner x).1)) (nodeChartY D n x) (nodeChartY D n (partner x)) (D.toY n x.1) (D.toY n (partner x).1) (ρ n x) := by
  have hrs : ∀ x, r (partner x) = r x := fun x => Subtype.ext (by rw [hr, hr, h.angle_eq])
  have h1 : ∀ x, ∃ R : ℕ → Circle, Tendsto R atTop (𝓝 (r x)) ∧ ((∀ n, (D.c n).at' x = 0) → ∀ P, κ x = some (P, true) → ∀ᶠ n in atTop,
        AngleNum (NodedSurface.ofNodal (Y n)) ((Bn n).angle (D.toY n x.1) (D.toY n (partner x).1)) (nodeChartY D n x) (nodeChartY D n (partner x)) (D.toY n x.1) (D.toY n (partner x).1) (R n)) ∧ (κ x = none → R = fun _ => r x) := fun x => by
    by_cases h2 : (∀ n, (D.c n).at' x = 0) ∧ ∃ P, κ x = some (P, true)
    · obtain ⟨h2, P, hP⟩ := h2
      obtain ⟨R, hR, hR'⟩ := h.angleNum x h2 P hP
      refine ⟨R, tendsto_subtype_rng.2 (by rw [hr]; exact hR), fun _ _ _ => ?_, fun h3 => by rw [hP] at h3; cases h3⟩
      have h3 : ∀ n, (D.c n).at' (partner x) = 0 := fun n => by rw [(D.c n).at_partner, h2]
      filter_upwards [hR'] with n hn
      exact hn _ _ (holChart_nodeChartY (h2 n)) (holChart_nodeChartY (h3 n)) (fun z hz => (nodeChartY_symm (h2 n) hz).1) (fun z hz => (nodeChartY_symm (h3 n) hz).1) (fun z hz => (nodeChartY_symm (h2 n) hz).2) fun z hz => (nodeChartY_symm (h3 n) hz).2
    · exact ⟨fun _ => r x, tendsto_const_nhds, fun h3 P hP => absurd ⟨h3, P, hP⟩ h2, fun _ => rfl⟩
  choose R hR1 hR2 hR3 using h1
  refine ⟨fun n x => if (D.c n).at' x ≠ 0 then Circle.exp ((D.c n).at' x).arg else if ∃ P, κ x = some (P, false) then R (partner x) n else R x n, fun n x => ?_, fun x => ?_, fun n x hx => ?_, fun x hx P hP => ?_⟩
  · dsimp only
    rw [(D.c n).at_partner]
    by_cases h2 : (D.c n).at' x ≠ 0
    · rw [if_pos h2, if_pos h2]
    rw [if_neg h2, if_neg h2, h.kind, partner_partner]
    rcases h3 : κ x with _ | ⟨P, b⟩
    · rw [if_neg (by rintro ⟨P, hP⟩; cases hP), if_neg (by rintro ⟨P, hP⟩; cases hP), hR3 x h3, hR3 (partner x) (by rw [h.kind, h3]; rfl), hrs]
    · cases b
      · rw [if_neg (by rintro ⟨P', hP⟩; cases hP), if_pos ⟨P, rfl⟩]
      · rw [if_pos ⟨P, rfl⟩, if_neg (by rintro ⟨P', hP⟩; cases hP)]
  · rcases h.par x with h2 | h2
    · by_cases h3 : ∃ P, κ x = some (P, false)
      · refine (hrs x ▸ hR1 (partner x)).congr fun n => ?_
        dsimp only
        rw [if_neg (not_not.2 (h2 n)), if_pos h3]
      · refine (hR1 x).congr fun n => ?_
        dsimp only
        rw [if_neg (not_not.2 (h2 n)), if_neg h3]
    · refine tendsto_subtype_rng.2 ?_
      rw [hr]
      refine (h.dir x h2).congr fun n => ?_
      dsimp only
      rw [if_pos (h2 n), Circle.coe_exp]
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I ((D.c n).at' x)]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (h2 n))
  · dsimp only
    rw [if_pos hx, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  · filter_upwards [hR2 x hx P hP] with n hn
    rwa [if_neg (not_not.2 (hx n)), if_neg (by rw [hP]; rintro ⟨P', hP'⟩; cases hP')]

end Phase

/-! ## 5. The floors -/

/-- **The floors correspond**, uniformly, if they correspond at each point which is not nodal. -/
theorem eventually_floor {Y : ℕ → NodalSurface M} (D : GluedSeq Y) {fl : ∀ n, (Y n).S → ℕ} {lev : D.X.S → ℕ} {g : ℕ → ℕ} (h1 : ∀ n, IsLocallyConstant (fl n)) (h2 : IsLocallyConstant lev) (h3 : ∀ x ∉ nodalPts D.X, ∀ᶠ n in atTop, fl n (D.toY n x) = g (lev x)) :
    ∀ᶠ n in atTop, ∀ q ∈ D.𝒟.dom (D.c n), q ∉ nodalPts D.X → fl n (D.toY n q) = g (lev q) := by
  have hloc : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  have key : ∀ n (V : Set D.X.S), IsPreconnected V → V ⊆ D.𝒟.dom (D.c n) → ∀ p ∈ V, ∀ q ∈ V, fl n (D.toY n p) = g (lev p) → fl n (D.toY n q) = g (lev q) := fun n V hV hd p hp q hq h4 => by
    have h5 := (hV.image (D.toY n) fun y hy => (continuousAt_toY D (hd hy)).continuousWithinAt)
    rw [(h1 n).apply_eq_of_isPreconnected h5 (mem_image_of_mem _ hq) (mem_image_of_mem _ hp), h4, h2.apply_eq_of_isPreconnected hV hq hp]
  have h4 : ∀ p : D.X.S, ∀ᶠ q : ℕ × D.X.S in atTop ×ˢ 𝓝 p, q.2 ∈ D.𝒟.dom (D.c q.1) → q.2 ∉ nodalPts D.X → fl q.1 (D.toY q.1 q.2) = g (lev q.2) := fun p => by
    by_cases hp : p ∈ nodalPts D.X
    · obtain ⟨x, rfl⟩ : ∃ x : nodalPts D.X, x.1 = p := ⟨⟨p, hp⟩, rfl⟩
      have hw : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h5 := h3 (D.𝒟.pt x (1 / 2)) (pt_notMem_nodalPts (by rw [hw]; norm_num) (by norm_num))
      have h6 : ∀ᶠ n in atTop, ‖(D.c n).at' x‖ < 1 / 2 := (by simpa using (D.c_lim x).norm : Tendsto (fun n => ‖(D.c n).at' x‖) atTop (𝓝 0)).eventually (gt_mem_nhds (by norm_num))
      filter_upwards [tendsto_fst.eventually (h5.and h6), tendsto_snd.eventually ((isOpen_disk x 1).mem_nhds (self_mem_disk x one_pos))] with q h7 h8 h9 h10
      have h8' := disk_subset_cdisk _ _ h8
      have h0 := norm_pos_iff.2 (chart_ne_zero h8' h10)
      obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t : ℝ, 0 < t ∧ ((D.c q.1).at' x ≠ 0 → ‖(D.c q.1).at' x‖ ≤ t) ∧ t < ‖D.𝒟.chart x q.2‖ ∧ t < 1 / 2 := by
        by_cases h11 : (D.c q.1).at' x = 0
        · exact ⟨min (‖D.𝒟.chart x q.2‖ / 2) (1 / 4), by positivity, fun h => absurd h11 h, (min_le_left _ _).trans_lt (half_lt_self h0), (min_le_right _ _).trans_lt (by norm_num)⟩
        · exact ⟨_, norm_pos_iff.2 h11, fun _ => le_rfl, (mem_dom_iff h8').1 h9 h11, h7.2⟩
      refine key q.1 (D.𝒟.pt x '' {z | t < ‖z‖ ∧ ‖z‖ < 1}) (isPreconnected_image_pt (isPreconnected_annulus ht0) fun z hz => mem_closedBall_zero_iff.2 hz.2.le) ?_ _ ⟨1 / 2, ⟨by rw [hw]; exact ht3, by rw [hw]; norm_num⟩, rfl⟩ _ ⟨D.𝒟.chart x q.2, ⟨ht2, h8.2⟩, (D.𝒟.chart x).left_inv h8.1⟩ h7.1
      rintro _ ⟨z, hz, rfl⟩
      exact (mem_dom_iff (pt_mem_cdisk hz.2.le hz.2.le)).2 fun h11 => by rw [chart_pt hz.2.le]; exact (ht1 h11).trans_lt hz.1
    · obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 (D.eventually_mem_dom hp)
      obtain ⟨V, ⟨hV1, hV2, hV3⟩, hV4⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.1 hO
      filter_upwards [tendsto_fst.eventually (hA.and (h3 p hp)), tendsto_snd.eventually (hV1.mem_nhds hV2)] with q h5 h6 _ _
      exact key q.1 V hV3.isPreconnected (fun y hy => hAO h5.1 (hV4 hy)) p hV2 q.2 h6 h5.2
  have h5 : ∀ᶠ q : ℕ × D.X.S in atTop ×ˢ 𝓝ˢ univ, q.2 ∈ D.𝒟.dom (D.c q.1) → q.2 ∉ nodalPts D.X → fl q.1 (D.toY q.1 q.2) = g (lev q.2) := isCompact_univ.mem_prod_nhdsSet_of_forall fun p _ => h4 p
  rw [nhdsSet_univ] at h5
  obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 h5
  filter_upwards [hA] with n hn q using hAO hn (eventually_top.1 hO q)

/-! ## 6. The conditions -/

section MarkedLim

variable {Y : ℕ → NodalSurface M} {D : GluedSeq Y} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
  {rate : EndKind H → ℝ} {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κm : Fin M → EndKind H} {cm mm : Fin M → ℝ} {qm : Fin M → Q}

/-- **The limits at the marked points**: along the directions the maps converge to the limits of a trivial cylinder, or to a point. -/
structure MarkedLim (D : GluedSeq Y) (Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (σ : ℕ → D.X.S → ℝ) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q) : Prop where
  hol : ∀ i, (NodedSurface.ofNodal D.X).IsHolChart (χ i) (D.X.marked i)
  lim_u : ∀ i θ, Tendsto (fun p : ℕ × ℂ => (Bn p.1).u (D.toY p.1 ((χ i).symm p.2))) (atTop ×ˢ rayF θ) (𝓝 (endLim (κm i) (mm i) (qm i) θ))
  lim_a : ∀ i, κm i = none → ∀ θ, Tendsto (fun p : ℕ × ℂ => (Bn p.1).a (D.toY p.1 ((χ i).symm p.2)) - σ p.1 (D.X.marked i)) (atTop ×ˢ rayF θ) (𝓝 (cm i))
  smooth : ∀ i, κm i = none → ∀ᶠ n in atTop, (Y n).marked i ∉ (Bn n).punct
  punct : ∀ i P b, κm i = some (P, b) → ∀ᶠ n in atTop, if b then (Y n).marked i ∈ (Bn n).pos else (Y n).marked i ∈ (Bn n).neg

/-- The limits from the forms in coordinates which vary with `n`. -/
theorem MarkedForms.markedLim (h : MarkedForms D Bn Φ σ a₀ u₀ rate χ κm cm mm qm) (hΦ : IsProperEmbedding E Φ) (hrate : ∀ κ, 0 < rate κ) (hχ : ∀ i, (NodedSurface.ofNodal D.X).IsHolChart (χ i) (D.X.marked i)) : MarkedLim D Bn σ χ κm cm mm qm where
  hol := hχ
  lim_u i θ := by
    obtain ⟨ζ, δ, h7, S, C, c, m, q', h8⟩ := h.form i
    exact h8.tendsto_u_marked (GWMemoir.General.marked_not_mem_nodalPts i) h7 hΦ (hrate _) θ
  lim_a i hi θ := by
    obtain ⟨ζ, δ, h7, S, C, c, m, q', h8⟩ := h.form i
    rw [hi] at h8
    exact h8.tendsto_a_marked (GWMemoir.General.marked_not_mem_nodalPts i) h7 hΦ (hrate _) θ
  smooth := h.smooth
  punct i P b hi := (h.punct i P b hi).mono fun _ h => h.2

/-- The limits from the forms in fixed coordinates. -/
theorem MarkedFormsStd.markedLim (h : MarkedFormsStd D Bn Φ σ a₀ u₀ rate χ κm cm mm qm) (hΦ : IsProperEmbedding E Φ) (hrate : ∀ κ, 0 < rate κ) (hχ : MarkedDiscs D χ) : MarkedLim D Bn σ χ κm cm mm qm where
  hol i := ⟨(hχ.disc i).mem, (hχ.disc i).zero, fun y hy => ⟨((hχ.disc i).hol.smooth y hy).mdifferentiableAt (by simp), (hχ.disc i).hol.holo y hy⟩⟩
  lim_u i θ := by
    obtain ⟨S, C, c, m, q', h8⟩ := h.form i
    exact (h8.tendsto_std (GWMemoir.General.marked_not_mem_nodalPts i) hΦ (hrate _) θ).1
  lim_a i hi θ := by
    obtain ⟨S, C, c, m, q', h8⟩ := h.form i
    exact (h8.tendsto_std (GWMemoir.General.marked_not_mem_nodalPts i) hΦ (hrate _) θ).2 hi
  smooth := h.smooth
  punct i P b hi := (h.punct i P b hi).mono fun _ h => h.2

end MarkedLim

section Final

variable {J : H.CompatibleJ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] {D : GluedSeq Y} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {ν : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
  {rate : EndKind H → ℝ} {κ : nodalPts D.X → EndKind H} {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q} {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κm : Fin M → EndKind H} {cm mm : Fin M → ℝ} {qm : Fin M → Q} {top : ℕ} {lev : D.X.S → ℕ} {g : ℕ → ℕ}
  {B : BuildingData H (NodedSurface.ofNodal D.X)} {r : nodalPts D.X → Circle} {s : ℕ → ℕ → ℝ} {e : D.X.S → ℝ}

/-- **The building `B` is made from the limit data**: the free punctures are the marked points of the kinds `(P, b)`, the floors are `lev`, the maps are `u₀` and `a₀ + e` off the special points and are continuous off the punctures, and the angle at an interface has the number `r x = e^{-2πi ϑ₀(x)}`.
Here `e x` is the limit of `σ_n(x) - s_n(lev x)`, for shifts `s_n(j)` of the floors. -/
structure IsMadeFrom (D : GluedSeq Y) (Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (ϑ₀ : nodalPts D.X → ℝ) (κm : Fin M → EndKind H) (top : ℕ) (lev : D.X.S → ℕ) (B : BuildingData H (NodedSurface.ofNodal D.X))
    (r : nodalPts D.X → Circle) (s : ℕ → ℕ → ℝ) (e : D.X.S → ℝ) : Prop where
  neg : B.neg = {x | ∃ i P, κm i = some (P, false) ∧ D.X.marked i = x}
  pos : B.pos = {x | ∃ i P, κm i = some (P, true) ∧ D.X.marked i = x}
  mark_sub : B.mark ⊆ range D.X.marked
  mark : ∀ᶠ n in atTop, (Bn n).mark = D.toY n '' B.mark
  top : B.top = top
  floor : B.floor = lev
  map : ∀ x ∉ nodalPts D.X, x ∉ range D.X.marked → B.u x = u₀ x ∧ B.a x = a₀ x + e x
  cont : ∀ x ∉ nodalPts D.X, x ∉ B.punct → ContinuousAt B.u x ∧ ContinuousAt B.a x
  num : ∀ x, (r x : ℂ) = expPolar (0, ϑ₀ x)
  angle : ∀ x : nodalPts D.X, B.IsIface x.1 (partner x).1 → AngleNum (NodedSurface.ofNodal D.X) (B.angle x.1 (partner x).1) (D.𝒟.chart x) (D.𝒟.chart (partner x)) x.1 (partner x).1 (r x)
  shift : ∀ x, Tendsto (fun n => σ n x - s (lev x) n) atTop (𝓝 (e x))

/-- The convergence at the points which are neither nodal nor marked. -/
theorem IsMadeFrom.conv_free (hB : IsMadeFrom D Bn σ a₀ u₀ ϑ₀ κm top lev B r s e) (hD : LimitData (E := E) D (fun n => (Bn n).a) (fun n => (Bn n).u) ν σ a₀ u₀) {q : D.X.S} (hq : q ∉ nodalPts D.X) (hq' : q ∉ range D.X.marked) :
    Tendsto (fun p : ℕ × D.X.S => (Bn p.1).u (D.toY p.1 p.2)) (atTop ×ˢ 𝓝 q) (𝓝 (B.u q)) ∧ Tendsto (fun p : ℕ × D.X.S => (Bn p.1).a (D.toY p.1 p.2) - s (lev q) p.1) (atTop ×ˢ 𝓝 q) (𝓝 (B.a q)) := by
  have hloc : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  rw [(hB.map q hq hq').1, (hB.map q hq hq').2]
  refine ⟨(hD.conv_u q hq hq').tendsto, ?_⟩
  have h1 := (hD.conv_a q hq hq').tendsto.add ((hB.shift q).comp (tendsto_fst (f := atTop) (g := 𝓝 q)))
  refine h1.congr' ?_
  filter_upwards [tendsto_snd.eventually (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := q)))] with p hp
  have h2 : σ p.1 p.2 = σ p.1 q := (hD.shift p.1).apply_eq_of_isPreconnected isPreconnected_connectedComponent hp mem_connectedComponent
  change _ - σ p.1 p.2 + (σ p.1 q - _) = _
  rw [h2]; ring

/-- **The conditions `PlumbConv` from the limit data, the forms at the special points and the floors.** -/
theorem plumbConv_of_forms (hΦ : IsProperEmbedding E Φ) (hrate : ∀ κ, 0 < rate κ) (hBn : ∀ n, (Bn n).IsCurveBuilding J) (hfree : ∀ n, (Bn n).neg ∪ (Bn n).pos ⊆ range (Y n).marked)
    (hD : LimitData (E := E) D (fun n => (Bn n).a) (fun n => (Bn n).u) ν σ a₀ u₀) (hN : NodeForms D Bn Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hM : MarkedLim D Bn σ χ κm cm mm qm)
    (hF : IsFloored D Bn σ a₀ u₀ κ κm top lev g) (hB : IsMadeFrom D Bn σ a₀ u₀ ϑ₀ κm top lev B r s e) : ∃ ρ, PlumbConv D B Bn r ρ g s := by
  have hemb := IsProperEmbedding.isClosedEmbedding (E := E) hΦ
  have hT2 : T2Space Q := hemb.isEmbedding.t2Space
  have hreg : RegularSpace Q := hemb.isInducing.regularSpace
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hN.exists_phase hB.num
  have hkind : ∀ᶠ n in atTop, ∀ i, (κm i = none → (Y n).marked i ∉ (Bn n).punct) ∧ (∀ P, κm i = some (P, true) → (Y n).marked i ∈ (Bn n).pos) ∧ ∀ P, κm i = some (P, false) → (Y n).marked i ∈ (Bn n).neg := eventually_all.2 fun i => by
    rcases h5 : κm i with _ | ⟨P, b⟩
    · exact (hM.smooth i h5).mono fun n h => ⟨fun _ => h, fun P hP => (by cases hP), fun P hP => (by cases hP)⟩
    · cases b
      · exact (hM.punct i P _ h5).mono fun n h => ⟨fun h => (by cases h), fun P hP => (by cases hP), fun P hP => h⟩
      · exact (hM.punct i P _ h5).mono fun n h => ⟨fun h => (by cases h), fun P hP => h, fun P hP => (by cases hP)⟩
  have hmn : ∀ i, D.X.marked i ∉ nodalPts D.X := GWMemoir.General.marked_not_mem_nodalPts
  have hpunct : ∀ q ∈ B.punct, q ∉ nodalPts D.X → ∃ i P b, κm i = some (P, b) ∧ D.X.marked i = q := by
    rintro q ((h5 | ⟨y, h5⟩) | (h5 | ⟨y, h5⟩)) hq
    · rw [hB.pos] at h5; obtain ⟨i, P, h6⟩ := h5; exact ⟨i, P, _, h6⟩
    · exact absurd ⟨_, h5.1, Sym2.mem_mk_left _ _⟩ hq
    · rw [hB.neg] at h5; obtain ⟨i, P, h6⟩ := h5; exact ⟨i, P, _, h6⟩
    · exact absurd ⟨_, h5.1, Sym2.mem_mk_right _ _⟩ hq
  have hconv : ∀ q ∉ nodalPts D.X, q ∉ B.punct → Tendsto (fun p : ℕ × D.X.S => (Bn p.1).u (D.toY p.1 p.2)) (atTop ×ˢ 𝓝 q) (𝓝 (B.u q)) ∧ Tendsto (fun p : ℕ × D.X.S => (Bn p.1).a (D.toY p.1 p.2) - s (lev q) p.1) (atTop ×ˢ 𝓝 q) (𝓝 (B.a q)) := fun q hq hq' => by
    by_cases h5 : q ∈ range D.X.marked
    swap
    · exact hB.conv_free hD hq h5
    obtain ⟨i, rfl⟩ := h5
    have h6 : κm i = none := by
      rcases h6 : κm i with _ | ⟨P, b⟩
      · rfl
      · cases b
        · exact absurd (Or.inr (Or.inl (by rw [hB.neg]; exact ⟨i, P, h6, rfl⟩))) hq'
        · exact absurd (Or.inl (Or.inl (by rw [hB.pos]; exact ⟨i, P, h6, rfl⟩))) hq'
    have hχ := hM.hol
    have h8 := hM.lim_u i
    rw [h6] at h8
    have hne : (𝓝[≠] D.X.marked i).NeBot := (PlumbConv.tendsto_symm_ne (hχ i).1 (hχ i).2.1).neBot
    have h9 : Tendsto (fun p : ℕ × D.X.S => (Bn p.1).u (D.toY p.1 p.2)) (atTop ×ˢ 𝓝[≠] D.X.marked i) (𝓝 (qm i)) :=
      tendsto_of_rays (F := fun n y => (Bn n).u (D.toY n y)) (hχ i).1 (hχ i).2.1 h8
    have h10 : Tendsto (fun p : ℕ × D.X.S => (Bn p.1).a (D.toY p.1 p.2) - s (lev (D.X.marked i)) p.1) (atTop ×ˢ 𝓝[≠] D.X.marked i) (𝓝 (cm i + e (D.X.marked i))) :=
      tendsto_of_rays (F := fun n y => (Bn n).a (D.toY n y) - s (lev (D.X.marked i)) n) (hχ i).1 (hχ i).2.1 fun θ =>
        ((hM.lim_a i h6 θ).add ((hB.shift _).comp tendsto_fst)).congr fun p => sub_add_sub_cancel _ _ _
    have h11 : ∀ᶠ y in 𝓝[≠] D.X.marked i, y ∉ nodalPts D.X ∧ y ∉ range D.X.marked := by
      have a1 : ∀ᶠ y in 𝓝[≠] D.X.marked i, y ∉ nodalPts D.X := PlumbConv.eventually_notMem_ne (finite_nodalPts D.X) _
      exact a1.and (PlumbConv.eventually_notMem_ne (finite_range D.X.marked) _)
    have hloc : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
    have h12 : ∀ᶠ y in 𝓝[≠] D.X.marked i, lev y = lev (D.X.marked i) := nhdsWithin_le_nhds ((hF.const.eventually_eq _))
    have hcu : ContinuousAt (X := D.X.S) B.u (D.X.marked i) := (hB.cont _ hq hq').1
    have hca : ContinuousAt (X := D.X.S) B.a (D.X.marked i) := (hB.cont _ hq hq').2
    have h13 : B.u (D.X.marked i) = qm i := tendsto_nhds_unique (hcu.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_lim (F := fun n y => (Bn n).u (D.toY n y)) h9 (h11.mono fun y hy => (hB.conv_free hD hy.1 hy.2).1.comp (tendsto_id.prodMk tendsto_const_nhds)))
    have h14 : B.a (D.X.marked i) = cm i + e (D.X.marked i) := tendsto_nhds_unique (hca.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_lim (F := fun n y => (Bn n).a (D.toY n y) - s (lev (D.X.marked i)) n) h10 ((h11.and h12).mono fun y hy => by
        have := (hB.conv_free hD hy.1.1 hy.1.2).2.comp (tendsto_id.prodMk tendsto_const_nhds); rw [hy.2] at this; exact this))
    have h15 : ∀ᶠ n in atTop, ContinuousAt (fun y => (Bn n).u (D.toY n y)) (D.X.marked i) ∧ ContinuousAt (fun y => (Bn n).a (D.toY n y)) (D.X.marked i) := by
      filter_upwards [hkind] with n hn
      have a1 := (hn i).1 h6
      rw [← toY_marked D n i] at a1
      have a2 := continuousAt_toY D (marked_mem_dom (𝒟 := D.𝒟) (c := D.c n) i)
      exact ⟨((hBn n).smooth_u _ a1).continuousAt.comp a2, ((hBn n).smooth_a _ a1).continuousAt.comp a2⟩
    rw [h13, h14]
    exact ⟨tendsto_of_punctured (F := fun n y => (Bn n).u (D.toY n y)) h9 (h15.mono fun n h => h.1),
      tendsto_of_punctured (F := fun n y => (Bn n).a (D.toY n y) - s (lev (D.X.marked i)) n) h10 (h15.mono fun n h => h.2.sub continuousAt_const)⟩
  refine ⟨ρ,
  { marked := ?_
    neg := ?_
    mark := hB.mark
    pos := ?_
    r_symm := fun x => Subtype.ext (by rw [hB.num, hB.num, hN.angle_eq])
    ρ_symm := h1
    ρ_lim := h2
    phase := h3
    angle := hB.angle
    angle_n := eventually_all.2 fun x => ?_
    g_zero := hF.zero
    g_succ := fun j _ => ?_
    g_top := by rw [hB.top]; exact hF.top_eq
    floor_const := by rw [hB.floor]; exact hF.const
    floor := by rw [hB.floor]; exact eventually_floor D (fun n => (hBn n).floor_const) hF.const hF.floor
    conv_u := fun q hq hq' => (hconv q hq hq').1
    conv_a := fun q hq hq' => by rw [hB.floor]; exact (hconv q hq hq').2
    neck := fun x => ?_
    punct := fun q hq hq' => ?_ }⟩
  · rintro x ((h5 | h5) | h5)
    · rw [hB.neg] at h5; obtain ⟨i, _, _, h6⟩ := h5; exact ⟨i, h6⟩
    · exact hB.mark_sub h5
    · rw [hB.pos] at h5; obtain ⟨i, _, _, h6⟩ := h5; exact ⟨i, h6⟩
  · filter_upwards [hkind] with n hn
    rw [hB.neg]
    ext y
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := hfree n (Or.inl hy)
      rcases h6 : κm i with _ | ⟨P, b⟩
      · exact absurd (Or.inr (Or.inl hy)) ((hn i).1 h6)
      · cases b
        · exact ⟨_, ⟨i, P, h6, rfl⟩, toY_marked D n i⟩
        · exact absurd ((hn i).2.1 P h6) (disjoint_left.1 (hBn n).neg_pos hy)
    · rintro ⟨_, ⟨i, P, h6, rfl⟩, rfl⟩
      rw [toY_marked]; exact (hn i).2.2 P h6
  · filter_upwards [hkind] with n hn
    rw [hB.pos]
    ext y
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := hfree n (Or.inr hy)
      rcases h6 : κm i with _ | ⟨P, b⟩
      · exact absurd (Or.inl (Or.inl hy)) ((hn i).1 h6)
      · cases b
        · exact absurd hy (disjoint_left.1 (hBn n).neg_pos ((hn i).2.2 P h6))
        · exact ⟨_, ⟨i, P, h6, rfl⟩, toY_marked D n i⟩
    · rintro ⟨_, ⟨i, P, h6, rfl⟩, rfl⟩
      rw [toY_marked]; exact (hn i).2.1 P h6
  · rcases hN.par x with h5 | h5
    swap
    · exact Eventually.of_forall fun n hn => absurd hn (h5 n)
    rcases h6 : κ x with _ | ⟨P, b⟩
    · exact (hN.node x h5 h6).mono fun n hn _ hi => absurd (Or.inl (Or.inr ⟨_, hi⟩)) hn
    · cases b
      · filter_upwards [hN.iface x h5 P _ h6] with n hn _ hi
        have h7 : (Bn n).IsIface (D.toY n (partner x).1) (D.toY n x.1) := hn.2
        have h8 := h7.2; have h9 := hi.2; omega
      · exact (h4 x h5 P h6).mono fun n hn _ _ => hn
  · have h5 := hF.succ j; have h6 : g j ≤ g (j + 1) := hF.mono (Nat.le_add_right j 1); omega
  · obtain ⟨S, C, c, m, q, h5⟩ := hN.form x
    refine ⟨endLim (κ x) (m₀ x) (q₀ x), fun θ => h5.tendsto_u hΦ (hrate _) (n := fun p : ℕ × ℂ => p.1) (w := fun p => p.2) (θ := θ) (tendsto_fst.mono_left inf_le_left) (tendsto_snd.mono_left inf_le_left) ?_⟩
    have h6 : ∀ᶠ p : ℕ × ℂ in neckF (fun n => (D.c n).at' x) θ, √‖(D.c p.1).at' x‖ ≤ ‖p.2‖ := mem_inf_of_right (mem_principal_self _)
    filter_upwards [h6] with p hp
    rwa [parAt_of_eq x.1 (D.c p.1) (y := x) rfl]
  · obtain ⟨i, P, b, h5, rfl⟩ := hpunct q hq hq'
    exact ⟨χ i, endLim (κm i) (mm i) (qm i), hM.hol i, hM.lim_u i⟩

/-- The maps of the convergence lead the marked points to the marked points. -/
theorem PlumbConv.pubLim_marked {ρ : ℕ → nodalPts D.X → Circle} (h : PlumbConv D B Bn r ρ g s) : ∀ᶠ n in atTop, ∀ i, h.pubLim.φ n (D.X.marked i) = (Y n).marked i :=
  h.small.mono fun n hn i => (GlueOne.φ_marked (G := h.one n) hn i).trans (toY_marked D n i)

/-- **The convergence in the sense of the compactness theorem**, BEHWZ, 7.3 and 10.2, by maps which lead the marked points to the marked points. -/
theorem exists_pubLim_of_forms (hΦ : IsProperEmbedding E Φ) (hrate : ∀ κ, 0 < rate κ) (hBn : ∀ n, (Bn n).IsCurveBuilding J) (hfree : ∀ n, (Bn n).neg ∪ (Bn n).pos ⊆ range (Y n).marked)
    (hD : LimitData (E := E) D (fun n => (Bn n).a) (fun n => (Bn n).u) ν σ a₀ u₀) (hN : NodeForms D Bn Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hM : MarkedLim D Bn σ χ κm cm mm qm)
    (hF : IsFloored D Bn σ a₀ u₀ κ κm top lev g) (hB : IsMadeFrom D Bn σ a₀ u₀ ϑ₀ κm top lev B r s e) :
    ∃ P : PubLim (Zn := fun n => NodedSurface.ofNodal (Y n)) B Bn, ∀ᶠ n in atTop, ∀ i, P.φ n (D.X.marked i) = (Y n).marked i :=
  (plumbConv_of_forms hΦ hrate hBn hfree hD hN hM hF hB).elim fun _ h => ⟨h.pubLim, h.pubLim_marked⟩

end Final

end SFT.Compactness
