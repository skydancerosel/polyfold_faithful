import SFT.Building.BundleTransitionOperator

/-!
# The transport of forms along a map between parts of two glued surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the consistent perturbations, D1.7 (κ4).

The local rules of `BundleTransitionLocalRules.lean` are stated for an isomorphism between two buildings of two charts.  For the decomposition of a building into pieces a form on a piece is carried to a form on
the whole building by a map which is defined only on a part of the surface, and it is multiplied by a cut-off.  Only the following is used of the surfaces: the surface before gluing with its necks, a complex
structure `κ` on it, and the projection `π` onto the glued surface.

* `NeckSide N`: a surface glued along the necks `N`, with the gluing parameters `a` and the structure `κ`.
* `SideMap 𝔊 𝔊'`: a map `m` from the open part `Ω` of the second glued surface to the first one, a local diffeomorphism which respects the special points and the weights.
* `SideMap.Corr`: corresponding points and vectors.
* **`SideMap.Transported`**: the form `η'` is the form `η`, transported by `m` and multiplied by the cut-off `μ`.
* **`SideMap.Transported.endRel`**: the values of the transported form in a neck.
* **`SideMap.transported_pullRead`**: the relation holds for the reading of the form `μ · m^* ζ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open NodedSurface EndSystem

/-- **A surface glued along the necks `N` of `S`**: the parameters `a`, the complex structure `κ` on `S`, equal to `j` on the discs, and the projection `π` onto the glued surface. -/
structure NeckSide {S : NodedSurface} {W : EndSystem S} {I : Type} [Fintype I] (N : W.Necks I) where
  a : I → ℂ
  ha : a ∈ polydisc I
  κ : AlmostComplexStructure E2 S.S
  S₁ : NodedSurface
  W₁ : EndSystem S₁
  π : S.S → S₁.S
  G : N.NeckGluing κ W₁ π a
  inj : ∀ y, Injective (shiftJ S.j κ y)
  disc : ∀ q, ∀ z ∈ N.disc q, κ.J z = S.j.J z

variable {S S' : NodedSurface} {W : EndSystem S} {W' : EndSystem S'} {I I' : Type} [Fintype I] [Fintype I'] {N : W.Necks I} {N' : W'.Necks I'}

namespace NeckSide

variable (𝔊 : NeckSide N)

/-- The points which are used for the glued surface. -/
abbrev dom : Set S.S := N.below 𝔊.a fun i => glLength (𝔊.a i)

/-- The points with `s < R/2 + 1`. -/
abbrev mid : Set S.S := N.mid 𝔊.a

theorem mid_subset : 𝔊.mid ⊆ 𝔊.dom := Necks.NeckGluing.mid_subset 𝔊.ha

/-- The differential of `π`. -/
abbrev Dπ (y : S.S) : E2 →L[ℝ] E2 := tm S 𝔊.S₁ 𝔊.π y

theorem Dπ_bijective {y : S.S} (hy : y ∈ 𝔊.dom) : Bijective (𝔊.Dπ y) := 𝔊.G.cover.tm_bijective hy

theorem hasMFDerivAt {y : S.S} (hy : y ∈ 𝔊.dom) : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 𝔊.π y (𝔊.Dπ y) :=
  MDifferentiableAt.hasMFDerivAt (𝔊.G.cover.diff y hy)

/-- `χ = Id` on the discs. -/
theorem shiftJ_disc (q : I × Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) (v : E2) : shiftJ S.j 𝔊.κ ((N.φ q).symm z) v = v :=
  shiftJ_eq_id (j := S.j) (κ := 𝔊.κ) (𝔊.disc q _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩) v

/-- Points of the disc of a neck with parameter `0` are used for the glued surface. -/
theorem mem_below_of_zero {q : I × Bool} (h0 : 𝔊.a q.1 = 0) {h : I → ℝ} (hh : ∀ i, 𝔊.a i ≠ 0 → 0 ≤ h i) {z : ℂ} (hz : ‖z‖ ≤ 1) : (N.φ q).symm z ∈ N.below 𝔊.a h := fun i hi b hb => by
  have hne : q ≠ (i, b) := fun e => hi (by rw [← h0, e])
  exact Set.disjoint_left.1 (N.disj q (i, b) hne) ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩ (image_mono (closedBall_subset_closedBall (Necks.exp_le_one (hh i hi))) hb)

theorem polar_mem_mid {q : I × Bool} {r : ℝ × ℝ} (h0 : 0 ≤ r.1) (h : 𝔊.a q.1 ≠ 0 → r.1 < glLength (𝔊.a q.1) / 2 + 1) : S.polar (N.φ q) r ∈ 𝔊.mid := by
  have h1 := Necks.NeckGluing.mid_pos 𝔊.ha
  by_cases h2 : 𝔊.a q.1 = 0
  · exact 𝔊.mem_below_of_zero h2 h1 (by rw [GWMemoir.norm_expPolar]; exact Necks.exp_le_one h0)
  · exact (Necks.polar_mem_below (N := N) h2 q.2 h0 h1).2 (h h2)

end NeckSide

/-- **A map `m` from the part `Ω` of the second glued surface to the first one**, which respects the special points and the weights at them. -/
structure SideMap (𝔊 : NeckSide N) (𝔊' : NeckSide N') where
  m : 𝔊'.S₁.S → 𝔊.S₁.S
  Ω : Set 𝔊'.S₁.S
  diff : ∀ x ∈ Ω, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) m x
  inj : ∀ x ∈ Ω, Injective (tm 𝔊'.S₁ 𝔊.S₁ m x)
  pts : ∀ x ∈ Ω, (x ∈ 𝔊'.W₁.pts ↔ m x ∈ 𝔊.W₁.pts)
  weight : ∀ x ∈ Ω, x ∈ 𝔊'.W₁.pts → ∀ k, 𝔊'.W₁.w k x = 𝔊.W₁.w k (m x)

namespace SideMap

variable {𝔊 : NeckSide N} {𝔊' : NeckSide N'} (𝔪 : SideMap 𝔊 𝔊')

/-- **Corresponding points**: `m[y'] = [y]`, and `[y']` lies in `Ω`. -/
def Rel (y : S.S) (y' : S'.S) : Prop := 𝔊'.π y' ∈ 𝔪.Ω ∧ 𝔪.m (𝔊'.π y') = 𝔊.π y

/-- **Corresponding points and vectors.** -/
structure Corr (y : S.S) (y' : S'.S) (v v' : E2) : Prop where
  point : 𝔪.Rel y y'
  vec : tm 𝔊'.S₁ 𝔊.S₁ 𝔪.m (𝔊'.π y') (𝔊'.Dπ y' v') = 𝔊.Dπ y v

variable {𝔪}

/-- Corresponding points are special at the same time. -/
theorem Rel.pts_iff {y : S.S} {y' : S'.S} (h : 𝔪.Rel y y') (hy : y ∈ 𝔊.dom) (hy' : y' ∈ 𝔊'.dom) : y ∈ W.pts ↔ y' ∈ W'.pts := by
  rw [← 𝔊.G.pts y hy, ← 𝔊'.G.pts y' hy', 𝔪.pts _ h.1, h.2]

theorem Rel.weight_eq {y : S.S} {y' : S'.S} (h : 𝔪.Rel y y') (hy : y ∈ 𝔊.dom) (hy' : y' ∈ 𝔊'.dom) (hp : y' ∈ W'.pts) (k : ℕ) : W'.w k y' = W.w k y := by
  have hp1 := (h.pts_iff hy hy').2 hp
  rw [← 𝔊'.G.weight y' hy' hp k, 𝔪.weight _ h.1 ((𝔊'.G.pts y' hy').2 hp) k, h.2, 𝔊.G.weight y hy hp1 k]

theorem Corr.of_curve {γ : ℝ → S.S} {γ' : ℝ → S'.S} {s : ℝ} {v v' : E2} (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ s (ContinuousLinearMap.toSpanSingleton ℝ v))
    (hγ' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ' s (ContinuousLinearMap.toSpanSingleton ℝ v')) (hd : γ s ∈ 𝔊.dom) (hd' : γ' s ∈ 𝔊'.dom) (h : ∀ᶠ r in 𝓝 s, 𝔪.Rel (γ r) (γ' r)) :
    𝔪.Corr (γ s) (γ' s) v v' where
  point := h.self_of_nhds
  vec := by
    have h1 := (𝔊.hasMFDerivAt hd).comp s hγ
    have h2 := (𝔊'.hasMFDerivAt hd').comp s hγ'
    have h3 := (𝔪.diff _ h.self_of_nhds.1).hasMFDerivAt.comp s h2
    have h4 := hasMFDerivAt_unique h3 (h1.congr_of_eventuallyEq (h.mono fun r hr => hr.2))
    have h5 := congrArg (fun T : ℝ →L[ℝ] E2 => T 1) h4
    change tm 𝔊'.S₁ 𝔊.S₁ 𝔪.m (𝔊'.π (γ' s)) (𝔊'.Dπ (γ' s) ((1 : ℝ) • v')) = 𝔊.Dπ (γ s) ((1 : ℝ) • v) at h5
    rwa [one_smul, one_smul] at h5

theorem Corr.of_lift {G : S'.S → S.S} {y' : S'.S} (hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y') (hd : G y' ∈ 𝔊.dom) (hd' : y' ∈ 𝔊'.dom) (h : ∀ᶠ y in 𝓝 y', 𝔪.Rel (G y) y) (v' : E2) :
    𝔪.Corr (G y') y' (tm S' S G y' v') v' where
  point := h.self_of_nhds
  vec := by
    have h1 := (𝔊.hasMFDerivAt hd).comp y' hG.hasMFDerivAt
    have h3 := (𝔪.diff _ h.self_of_nhds.1).hasMFDerivAt.comp y' (𝔊'.hasMFDerivAt hd')
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v') (hasMFDerivAt_unique h3 (h1.congr_of_eventuallyEq (h.mono fun r hr => hr.2)))

/-! ## The relation between the forms -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (𝔪) in
/-- **The form `η'` is `μ · m^* η`**: `η`, `η'` are anti-linear, and at corresponding points with `s < R/2 + 1`, `η'(χ' v') = μ η(χ v)`; `η' = 0` where `μ = 0`. -/
structure Transported (J₀ : F →L[ℝ] F) (μ : S'.S → ℝ) (η : S.S → E2 →L[ℝ] F) (η' : S'.S → E2 →L[ℝ] F) : Prop where
  anti : ∀ y v, η y (S.j.J y v) = -J₀ (η y v)
  anti' : ∀ y v, η' y (S'.j.J y v) = -J₀ (η' y v)
  zero' : ∀ y ∈ W'.pts, η' y = 0
  off : ∀ y ∈ 𝔊'.mid, μ y = 0 → η' y = 0
  val : ∀ y ∉ W.pts, y ∈ 𝔊.mid → ∀ y' ∈ 𝔊'.mid, ∀ v v', 𝔪.Corr y y' v v' → η' y' (shiftJ S'.j 𝔊'.κ y' v') = μ y' • η y (shiftJ S.j 𝔊.κ y v)

variable {J₀ : F →L[ℝ] F} {μ : S'.S → ℝ} {η : S.S → E2 →L[ℝ] F} {η' : S'.S → E2 →L[ℝ] F}

/-- **The values of the transported form on `∂_s`**, if `m` is given by `σ` in polar coordinates in the discs of two necks. -/
theorem Transported.val_polar (hK : 𝔪.Transported J₀ μ η η') {q₁ : I × Bool} {q' : I' × Bool} {σ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} (hσ : ContDiff ℝ ∞ σ) (hq : 0 ≤ q.1) (hσq : 0 ≤ (σ q).1)
    (hμ : μ (S'.polar (N'.φ q') q) = 1) (hm : S.polar (N.φ q₁) (σ q) ∈ 𝔊.mid) (hm' : S'.polar (N'.φ q') q ∈ 𝔊'.mid) (h : ∀ᶠ r in 𝓝 q, 𝔪.Rel (S.polar (N.φ q₁) (σ r)) (S'.polar (N'.φ q') r)) :
    η' (S'.polar (N'.φ q') q) (S'.ds (N'.φ q') (S'.polar (N'.φ q') q)) =
      conjMul J₀ ⟨(fderiv ℝ σ q (1, 0)).1, (fderiv ℝ σ q (1, 0)).2⟩ (η (S.polar (N.φ q₁) (σ q)) (S.ds (N.φ q₁) (S.polar (N.φ q₁) (σ q)))) := by
  obtain ⟨s, t⟩ := q
  have hφ := N.disk q₁
  have hψ := N'.disk q'
  have a1 : HasDerivAt (fun r : ℝ => ((r, t) : ℝ × ℝ)) (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have a2 : HasDerivAt (fun r : ℝ => σ (r, t)) (fderiv ℝ σ (s, t) (1, 0)) s := ((hσ.differentiable (by simp) (s, t)).hasFDerivAt).comp_hasDerivAt s a1
  have b1 := ChartData.hasMFDerivAt_polar_curve hφ.hol a2 (hφ.expPolar_mem hσq)
  have b2 := ChartData.hasMFDerivAt_polar_curve hψ.hol a1 (hψ.expPolar_mem hq)
  have a3 : Tendsto (fun r : ℝ => ((r, t) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, t)) := a1.continuousAt
  have c := Corr.of_curve (𝔪 := 𝔪) b1 b2 (𝔊.mid_subset hm) (𝔊'.mid_subset hm') (a3.eventually h)
  have d := hK.val _ (hφ.polar_notMem hσq) hm _ hm' _ _ c
  have hz : ∀ u : ℝ × ℝ, 0 ≤ u.1 → ‖expPolar u‖ ≤ 1 := fun u hu => by rw [GWMemoir.norm_expPolar]; exact Necks.exp_le_one hu
  have e1 : ∀ v, shiftJ S.j 𝔊.κ (S.polar (N.φ q₁) (σ (s, t))) v = v := 𝔊.shiftJ_disc q₁ (hz _ hσq)
  have e2 : ∀ v, shiftJ S'.j 𝔊'.κ (S'.polar (N'.φ q') (s, t)) v = v := 𝔊'.shiftJ_disc q' (hz _ hq)
  rw [e1, e2, hμ, one_smul, one_smul, zero_smul, add_zero, map_add, map_smul, map_smul, hK.anti] at d
  rw [d, conjMul_apply, smul_neg, sub_eq_add_neg]

/-- **The relation `EndRel` at a neck.** -/
theorem Transported.endRel {q : I × Bool} {q' : I' × Bool} {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hf : ∀ z : ℂ, ‖z‖ < ρ → (gluingConst (𝔊'.a q'.1) ≠ 0 → ‖gluingConst (𝔊'.a q'.1)‖ / ρ < ‖z‖) → 𝔪.Rel ((N.φ q).symm (f z)) ((N'.φ q').symm z))
    (hs : ‖gluingConst (𝔊'.a q'.1)‖ * Real.exp (4 * Real.pi) < ρ ^ 2) (hμ : ∀ z : ℂ, ‖z‖ < ρ → μ ((N'.φ q').symm z) = 1) (hK : 𝔪.Transported J₀ μ η η') :
    EndRel J₀ (N.φ q) (N.φ (q.1, !q.2)) (N'.φ q') f (𝔊.a q.1) 𝔊'.mid (-Real.log ρ) η η' := by
  intro σ r hσ hr hσr hrM hσf
  have hr0 : 0 ≤ r.1 := le_trans (by linarith [Real.log_neg hρ hρ1]) hr
  have h1 : 𝔊'.a q'.1 ≠ 0 → r.1 < glLength (𝔊'.a q'.1) / 2 + 1 := fun h => (Necks.polar_mem_below (N := N') h q'.2 hr0 (Necks.NeckGluing.mid_pos 𝔊'.ha)).1 hrM
  have cn : ContinuousAt (fun r => ‖expPolar r‖) r := continuous_expPolar.norm.continuousAt
  have hr1 := ChartData.norm_expPolar_lt hρ hρ1 hr
  have c1 : ∀ᶠ u in 𝓝 r, ‖expPolar u‖ < ρ := cn.eventually (gt_mem_nhds hr1)
  have c2 : ∀ᶠ u in 𝓝 r, gluingConst (𝔊'.a q'.1) ≠ 0 → ‖gluingConst (𝔊'.a q'.1)‖ / ρ < ‖expPolar u‖ := by
    by_cases h : gluingConst (𝔊'.a q'.1) = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have h' : 𝔊'.a q'.1 ≠ 0 := fun e => h (by rw [e, gluingConst_zero])
      exact (cn.eventually (lt_mem_nhds (ChartData.lt_norm_expPolar hρ h' hs (h1 h')))).mono fun _ hu _ => hu
  have key : ∀ᶠ u in 𝓝 r, 𝔪.Rel (S.polar (N.φ q) (σ u)) (S'.polar (N'.φ q') u) := by
    filter_upwards [c1, c2, hσf] with u u1 u2 u3
    have := hf (expPolar u) u1 u2
    rw [← u3] at this
    exact this
  have hμ1 : μ (S'.polar (N'.φ q') r) = 1 := hμ _ hr1
  constructor
  · intro h
    exact hK.val_polar hσ hr0 (by linarith) hμ1 (𝔊.polar_mem_mid (by linarith) h) hrM key
  · intro h h2 h3
    set R := glLength (𝔊.a q.1)
    set ϑ := glTwist (𝔊.a q.1)
    let σ' : ℝ × ℝ → ℝ × ℝ := fun u => (R, ϑ) - σ u
    have cσ : ContinuousAt (fun u => (σ u).1) r := (continuous_fst.comp hσ.continuous).continuousAt
    have key' : ∀ᶠ u in 𝓝 r, 𝔪.Rel (S.polar (N.φ (q.1, !q.2)) (σ' u)) (S'.polar (N'.φ q') u) := by
      filter_upwards [key, cσ.eventually (gt_mem_nhds h3), cσ.eventually (lt_mem_nhds (show (0 : ℝ) < (σ r).1 by linarith))] with u u1 u2 u3
      exact ⟨u1.1, u1.2.trans (𝔊.G.glue q.1 h q.2 (σ u).1 (σ u).2 u3 u2)⟩
    have hd : fderiv ℝ σ' r = -fderiv ℝ σ r := fderiv_const_sub _
    have h4 := hK.val_polar (σ := σ') (q₁ := (q.1, !q.2)) (q' := q') (contDiff_const.sub hσ) hr0 (show 0 ≤ R - (σ r).1 by linarith) hμ1
      (𝔊.polar_mem_mid (show 0 ≤ R - (σ r).1 by linarith) fun _ => show R - (σ r).1 < R / 2 + 1 by linarith) hrM key'
    rw [h4, hd]
    simp only [conjMul_apply, _root_.neg_apply, Prod.fst_neg, Prod.snd_neg, neg_smul]
    change _ = -(_ • (η (S.polar (N.φ (q.1, !q.2)) (σ' r))) _ - _)
    abel

open Classical in
variable (𝔪) in
/-- **The reading of `μ · m^* ζ`** for a form `ζ` on the first glued surface, on the surface before gluing. -/
def pullRead (μ : S'.S → ℝ) (ζ : 𝔊.S₁.S → E2 →L[ℝ] F) (y : S'.S) : E2 →L[ℝ] F :=
  if y ∈ 𝔊'.mid ∧ y ∉ W'.pts ∧ 𝔊'.π y ∈ 𝔪.Ω then μ y • (ζ (𝔪.m (𝔊'.π y))).comp ((tm 𝔊'.S₁ 𝔊.S₁ 𝔪.m (𝔊'.π y)).comp ((𝔊'.Dπ y).comp (shiftInv S'.j 𝔊'.κ y))) else 0

/-- The values of `pullRead`: `η'(χ' v') = μ · ζ(Tm Tπ' v')`. -/
theorem pullRead_apply {ζ : 𝔊.S₁.S → E2 →L[ℝ] F} {y : S'.S} (h1 : y ∈ 𝔊'.mid) (h2 : y ∉ W'.pts) (h3 : 𝔊'.π y ∈ 𝔪.Ω) (v : E2) :
    𝔪.pullRead μ ζ y (shiftJ S'.j 𝔊'.κ y v) = μ y • ζ (𝔪.m (𝔊'.π y)) (tm 𝔊'.S₁ 𝔊.S₁ 𝔪.m (𝔊'.π y) (𝔊'.Dπ y v)) := by
  have e : shiftInv S'.j 𝔊'.κ y (shiftJ S'.j 𝔊'.κ y v) = v := DFunLike.congr_fun (shiftInv_comp_shiftJ (𝔊'.inj y)) v
  rw [pullRead, if_pos ⟨h1, h2, h3⟩]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [e]

/-- **The reading of `μ · m^* ζ` is the transported form of the reading `η` of `ζ`**, if `m` is holomorphic.  It is enough that `η` reads `ζ` at the points which correspond to points with `μ ≠ 0`. -/
theorem transported_pullRead (hm : ∀ x ∈ 𝔪.Ω, ∀ v, tm 𝔊'.S₁ 𝔊.S₁ 𝔪.m x (𝔊'.S₁.j.J x v) = 𝔊.S₁.j.J (𝔪.m x) (tm 𝔊'.S₁ 𝔊.S₁ 𝔪.m x v)) (hη : ∀ y v, η y (S.j.J y v) = -J₀ (η y v))
    {ζ : 𝔊.S₁.S → E2 →L[ℝ] F} (hζ : ∀ x v, ζ x (𝔊.S₁.j.J x v) = -J₀ (ζ x v))
    (h : ∀ y ∉ W.pts, y ∈ 𝔊.mid → ∀ y' ∈ 𝔊'.mid, 𝔪.Rel y y' → μ y' ≠ 0 → ∀ v, η y (shiftJ S.j 𝔊.κ y v) = ζ (𝔊.π y) (𝔊.Dπ y v)) : 𝔪.Transported J₀ μ η (𝔪.pullRead μ ζ) where
  anti := hη
  anti' y v := by
    by_cases hy : y ∈ 𝔊'.mid ∧ y ∉ W'.pts ∧ 𝔊'.π y ∈ 𝔪.Ω
    · obtain ⟨w, rfl⟩ : ∃ w, shiftJ S'.j 𝔊'.κ y w = v := ⟨shiftInv S'.j 𝔊'.κ y v, DFunLike.congr_fun (shiftJ_comp_shiftInv (𝔊'.inj y)) v⟩
      have e1 : 𝔊'.Dπ y (𝔊'.κ.J y w) = 𝔊'.S₁.j.J (𝔊'.π y) (𝔊'.Dπ y w) := 𝔊'.G.cover.holo y (𝔊'.mid_subset hy.1) w
      rw [← shiftJ_comp, pullRead_apply hy.1 hy.2.1 hy.2.2, pullRead_apply hy.1 hy.2.1 hy.2.2, e1, hm _ hy.2.2, hζ, smul_neg, map_smul]
    · rw [pullRead, if_neg hy]; simp
  zero' y hy := if_neg fun h => h.2.1 hy
  off y _ hy := by rw [pullRead, hy]; simp
  val y hy hym y' hy' v v' hc := by
    have h1 : y' ∉ W'.pts := fun e => hy ((hc.point.pts_iff (𝔊.mid_subset hym) (𝔊'.mid_subset hy')).2 e)
    rw [pullRead_apply hy' h1 hc.point.1, hc.vec, hc.point.2]
    by_cases h0 : μ y' = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [h y hy hym y' hy' hc.point h0]

end SideMap

end SFT
