import SFT.Orientation.NeckBuildingDisks
import SFT.Orientation.NeckBuildingRate
import SFT.Orientation.NeckCoefSmall
import SFT.Orientation.NeckGluedApply
import SFT.Perturbation.PieceLimitsMap

/-!
# The glued surfaces of a building are surfaces with necks

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §2.6 and §4.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §3.

* `NeckGlue.reindex`: other index sets for the necks.
* **`glueAt_outer`**: outside the middle parts of the necks the glued map is the map of the building, up to a constant for each floor.
* `IsFitted`: frames at a pair which tend to frames over the loop of the end; `GluedMaps`: a family of glued maps, all pairs glued.
* **`exists_neckSurf_building`**: for long necks the glued surfaces are surfaces with necks, and the coefficients on the necks tend to those of the orbit cylinders faster than the weight (`SmallNecks`).

The set of pairs may be empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue
open GWMemoir.Neck (glLength glTwist IsCutoff)

noncomputable section

namespace SFT.Orientation

open EndSystem EndBundle EndSystem.EndBundle.Frame BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

/-- **Other index sets for the necks.** -/
theorem NeckGlue.reindex {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {𝒩 𝒩' : Type} {π : X.S → X'.S} {U : Set X.S} {Φ : Bool → 𝒩 → B.Frame V A} {R : 𝒩 → ℝ} (G : NeckGlue (V := fun _ => V) W' π U Φ R) (σ : 𝒩' ≃ 𝒩) : NeckGlue (V := fun _ => V) W' π U (fun b i => Φ b (σ i)) fun i => R (σ i) := by
  have e : outer (V := fun _ => V) (fun b i => Φ b (σ i)) (fun i => R (σ i)) = outer (V := fun _ => V) Φ R := by
    ext y
    exact ⟨fun h b i => by simpa using h b (σ.symm i), fun h b i => h b (σ i)⟩
  exact {
    cover := G.cover
    pts := G.pts
    w := G.w
    Γ := G.Γ
    D := G.D
    x_mem := fun b i => G.x_mem b (σ i)
    mem := fun b i => G.mem b (σ i)
    sub := fun b i => G.sub b (σ i)
    sep := fun b i b' i' h => G.sep b (σ i) b' (σ i') fun h' => h (Prod.ext (Prod.ext_iff.1 h').1 (σ.injective (Prod.ext_iff.1 h').2))
    outer_sub := e ▸ G.outer_sub
    ring_sub := fun i => G.ring_sub (σ i)
    glue := fun i => G.glue (σ i)
    inj := by rw [e]; exact G.inj
    inj_ring := fun i => G.inj_ring (σ i)
    outer_ring := fun i q hq y hy h => G.outer_ring (σ i) q hq y (by rwa [e] at hy) h
    ring_ring := fun i i' q q' h => G.ring_ring (σ i) (σ i') q q' fun h' => h (σ.injective h')
    surj := fun ζ => by
      rcases G.surj ζ with ⟨y, hy, h⟩ | ⟨i, q, hq, h⟩
      · exact Or.inl ⟨y, by rwa [e], h⟩
      · refine Or.inr ⟨σ.symm i, q, hq, ?_⟩
        rw [← h]
        change π (nkPt (V := fun _ => V) Φ R true (σ (σ.symm i)) q) = _
        rw [σ.apply_symm_apply] }

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Outer

variable {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {𝔅 : BuildingDisks B} {hB : B.IsBuilding 3 (δ.δ 0).δ} {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
  {W : EndSystem (NodedSurface.sigma Y)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℬ : W.EndBundle F} {A : (NodedSurface.sigma Y).S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V}
  (T : ∀ j : GluedPairs x, PairFrame ℬ A J₀ (pairPt (j.1, false)) (pairPt (j.1, true)) (𝔅.chart (pairPt (j.1, false))) (𝔅.chart (pairPt (j.1, true))))

include hx in
/-- **The glued map outside the middle parts of the necks** is the map of the building, up to a constant for each floor. -/
theorem glueAt_outer {β : ℝ → ℝ} (hβ : IsCutoff β) {L : BaseLoops B N} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {y : (NodedSurface.sigma Y).S} (hy : y ∈ outer (V := fun _ => V) (gpF T) (gpR x)) (hd : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hp : y ∉ B.punct) :
    glueAt β 𝔅 L hk x y = tShift (gluedShift x.1 (flo hB y)) (mapOf δ 𝔅 L hB x.2.2 y) := by
  refine glueAt_one hβ hk hd hp fun z hz h0 w hw e => ?_
  obtain ⟨z', hz'⟩ : ∃ z', s(z, z') ∈ (NodedSurface.sigma Y).nodes := by
    obtain ⟨c, y, rfl⟩ : ∃ (c : I) (y : nodalPts (Y c)), z = ⟨c, y.1⟩ := ⟨z.1, ⟨z.2, mem_nodalPts_sigma.1 hz⟩, rfl⟩
    exact ⟨⟨c, (partner y).1⟩, mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩⟩
  obtain ⟨j, b, h1, h2⟩ := exists_pair (hB := hB) hz'
  have e0 : (gluePar x).at' z = gluingConst (pairGl x j) := by rw [gluePar_at_nodes hx hz', ← h1, ← h2, glPar_pair]
  have hj : pairGl x j ≠ 0 := fun h => h0 (by rw [e0, h, gluingConst_zero])
  have h3 := hy (!b) ⟨j, hj⟩
  have hc : (gpF T (!b) ⟨j, hj⟩).φ = rotChart (gpθ T (!b) ⟨j, hj⟩) (𝔅.chart z) := by rw [gpF_chart, Bool.not_not, ← h1]
  have hw' : w ∈ (𝔅.chart z).target := (𝔅.isHolChart (Or.inr hz)).2 (mem_closedBall_zero_iff.2 hw.le)
  have h4 : ¬ ‖w‖ ≤ Real.exp (-2 * Real.pi * (gpR x ⟨j, hj⟩ - 1)) := fun h => h3 ⟨by
    rw [hc, e]; exact (𝔅.chart z).map_target hw', by
    rw [hc, e]
    change ‖Complex.exp (2 * Real.pi * (gpθ T (!b) ⟨j, hj⟩ * Complex.I)) * (𝔅.chart z) ((𝔅.chart z).symm w)‖ ≤ _
    rw [(𝔅.chart z).right_inv hw', norm_mul, Complex.norm_exp]
    simpa using h⟩
  have h5 : w ≠ 0 := fun h => h4 (by rw [h, norm_zero]; exact (Real.exp_pos _).le)
  refine weight_one hβ ?_
  rw [e0, gluingConst_eq hj, radius_expPolar]
  exact (radius_le_iff h5 _).2 (not_le.1 h4).le

end Outer

/-! ## 3. Uniform bounds on a neck, and the loops at rotated coordinates -/

/-- **A uniform bound for `|s| ≤ r`**, for maps which are periodic in `t`. -/
theorem RateConv.unif {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {ρ : ι → ℝ} (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {f : ι → ℝ × ℝ → F} {g : ℝ × ℝ → F} (h : ∀ y, RateConv l ρ f g y) (pf : ∀ i s t, f i (s, t + 1) = f i (s, t)) (pg : ∀ s t, g (s, t + 1) = g (s, t)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ q : ℝ × ℝ, |q.1| ≤ r → ‖f i q - g q‖ ≤ ε := by
  have key : ∀ᶠ i in l, ∀ q ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1, ‖f i q - g q‖ ≤ ε := by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on (p := fun s => ∀ᶠ i in l, ∀ q ∈ s, ‖f i q - g q‖ ≤ ε) (by simp) (fun s t hst ht => ht.mono fun i hi q hq => hi q (hst hq)) (fun s t hs ht => ?_) fun y _ => ?_
    · filter_upwards [hs, ht] with i h1 h2 q hq using hq.elim (h1 q) (h2 q)
    · have h1 := ((h y).conv.tendsto 0 (by simp)).norm.eventually_lt_const (show ‖iteratedFDeriv ℝ 0 (fun _ : ℝ × ℝ => (0 : F)) y‖ < ε by rwa [norm_iteratedFDeriv_zero, norm_zero])
      obtain ⟨P, hP, Q, hQ, h2⟩ := eventually_prod_iff.1 h1
      refine ⟨{q | Q q}, mem_nhdsWithin_of_mem_nhds hQ, ?_⟩
      filter_upwards [hP, hρ] with i h3 h4 q hq
      have h5 := h2 h3 hq
      rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (by linarith)] at h5
      nlinarith [norm_nonneg (f i q - g q)]
  filter_upwards [key] with i hi q hq
  have e : ∀ {f : ℝ × ℝ → F}, (∀ s t, f (s, t + 1) = f (s, t)) → f q = f (q.1, Int.fract q.2) := fun {f} hf => by
    have hp : Function.Periodic (fun t => f (q.1, t)) 1 := hf q.1
    have := hp.sub_int_mul_eq (x := q.2) ⌊q.2⌋
    rw [mul_one] at this
    exact this.symm
  rw [e (pf i), e pg]
  exact hi _ ⟨abs_le.1 hq, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- **The loop of an end in rotated coordinates.** -/
theorem _root_.SFT.CylEndAt.rot_eq {X : NodedSurface} {W : EndSystem X} {κ : Type} [Fintype κ] [DecidableEq κ] {Ψ : Q → κ → ℝ} (𝒜 : Ambient J Ψ) {a : X.S → ℝ} {u : X.S → Q} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {ϑ A A' c c' : ℝ} {q q' : ℝ → Q}
    (h1 : CylEndAt W J.Jtilde a u x φ A c q) (h2 : CylEndAt W J.Jtilde a u x (rotChart ϑ φ) A' c' q') : (∀ t, q' t = q (t + ϑ)) ∧ A' = A ∧ c' = c := by
  have key : ∀ t, q' t = q (t + ϑ) := fun t => 𝒜.emb.injective <| funext fun i => by
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun z => Ψ z i := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).contDiff.contMDiff).comp 𝒜.emb.contMDiff
    have l1 : Tendsto (fun s : ℝ => ((s, t + ϑ) : ℝ × ℝ)) atTop (comap Prod.fst atTop) := tendsto_comap_iff.2 tendsto_id
    have l2 : Tendsto (fun s : ℝ => ((s, t) : ℝ × ℝ)) atTop (comap Prod.fst atTop) := tendsto_comap_iff.2 tendsto_id
    have t1 := (tendsto_of_end le_rfl (W.w_pos 0 x) (h1.u_cls _ hf 2 0)).comp l1
    have t2 := (tendsto_of_end le_rfl (W.w_pos 0 x) (h2.u_cls _ hf 2 0)).comp l2
    have t3 : _ = Ψ (q' t) i - Ψ (q (t + ϑ)) i := tendsto_nhds_unique (t1.sub t2) (tendsto_const_nhds.congr fun s => ?_)
    · rw [sub_zero] at t3; linarith
    · simp only [Function.comp, polar_rotChart]; ring
  refine ⟨key, ?_⟩
  have e : q' = q ∘ fun t => t + ϑ := funext key
  have h3 := h1.eq (0 + ϑ)
  have h4 := h2.eq 0
  have h5 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q' 0 : ℝ →L[ℝ] E) 1 = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q (0 + ϑ) : ℝ →L[ℝ] E) 1 := by
    have h6 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + ϑ) 0 (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id (0 : ℝ)).add_const ϑ).hasMFDerivAt
    rw [e, (((h1.smooth.mdifferentiable (by simp)) (0 + ϑ)).hasMFDerivAt.comp 0 h6).mfderiv]; rfl
  rw [h5, key 0] at h4
  have hA : A' = A := by simpa using congrArg Prod.fst (h4.trans h3.symm)
  refine ⟨hA, ?_⟩
  have t1 := (tendsto_of_end le_rfl (W.w_pos 0 x) (h1.a_cls 2 0)).comp (tendsto_comap_iff.2 tendsto_id : Tendsto (fun s : ℝ => ((s, 0 + ϑ) : ℝ × ℝ)) atTop (comap Prod.fst atTop))
  have t2 := (tendsto_of_end le_rfl (W.w_pos 0 x) (h2.a_cls 2 0)).comp (tendsto_comap_iff.2 tendsto_id : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) atTop (comap Prod.fst atTop))
  have t3 : _ = c' - c := tendsto_nhds_unique (t1.sub t2) (tendsto_const_nhds.congr fun s => ?_)
  · rw [sub_zero] at t3; linarith
  · simp only [Function.comp, polar_rotChart, hA]; ring

/-! ## 4. The necks of a building -/

section Building

variable {X : ChartData δ} (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

/-- **Frames along the orbit cylinder.** The frames at the two points of a pair tend to frames `G`, `L` over the loop of the end, with all derivatives and all weights, and the loop `S` is the one of the asymptotic operator in these frames. -/
structure IsFitted {j : Pr X.B} (T : PairFrameAt 𝒜 h j) : Prop where
  loop : ∃ (A c : ℝ) (q : ℝ → Q), CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (pairPt (j, false)) (rotChart T.ϑ₁ (X.𝓕.𝔅.chart (pairPt (j, false)))) A c q ∧ LoopFrame 𝒜 (sumCS (stdCS (n - 1))) T.S.1 (fun t => emC X.L (q t)) T.G T.L
  asy₁ : ∀ k m, P1WiEnd k ((endSystem δ X.hB).w m (pairPt (j, false))) fun p => T.Φ₁.Λ ((NodedSurface.sigma X.Y).polar T.Φ₁.φ p) - T.G p.2
  asy₂ : ∀ k m, P1WiEnd k ((endSystem δ X.hB).w m (pairPt (j, true))) fun p => T.Φ₂.Λ ((NodedSurface.sigma X.Y).polar T.Φ₂.φ p) - T.G (-p.2)

variable (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)

/-- **A family of glued maps.** All pairs are glued, the sections are those of the centre, the parameters at the nodes are positive, and `(a', u')` is the glued map with values in `ℝ × Q`. -/
structure GluedMaps (κ : Type) where
  x : κ → (GSp δ X.hB X.N) 0
  dom : ∀ t, x t ∈ glueDom X.hB
  centre : ∀ t, (x t).2.2 = X.v₀
  real : ∀ t e, 0 ≤ ((x t).2.1 e).re ∧ ((x t).2.1 e).im = 0
  ne : ∀ t j, pairGl (x t) j ≠ 0
  W' : ∀ t, EndSystem (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar (x t)) hk)
  ends : ∀ t, GlueEnds hk (endSystem δ X.hB).free (W' t)
  a' : ∀ t, (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar (x t)) hk).S → ℝ
  u' : ∀ t, (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar (x t)) hk).S → Q
  smooth : ∀ t, (W' t).IsSmoothCylMap J.Jtilde (a' t) (u' t)
  map_a : ∀ t, ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (x t)), y ∉ X.B.punct → a' t (MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar (x t)) hk y) = (glueAt X.β X.𝓕.𝔅 X.L hk (x t) y).1
  map_u : ∀ t, ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (x t)), y ∉ X.B.punct → X.L.emb (u' t (MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar (x t)) hk y)) = X.R.toFun (glueAt X.β X.𝓕.𝔅 X.L hk (x t) y).2

variable {𝒜 h}

/-- The frames at the pairs, the first one of a pair at `true`. -/
def nbF {M : ℕ} (e : Fin M ≃ Pr X.B) (T : ∀ j, PairFrameAt 𝒜 h j) (b : Bool) (i : Fin M) : (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u) := bif b then (T (e i)).Φ₁ else (T (e i)).Φ₂

variable {hk} {κ : Type} (𝒢 : GluedMaps hk κ)

/-- Half of the lengths of the necks. -/
def GluedMaps.R {M : ℕ} (e : Fin M ≃ Pr X.B) (t : κ) (i : Fin M) : ℝ := glLength (pairGl (𝒢.x t) (e i)) / 2

/-- The projection to the glued surface. -/
def GluedMaps.pr (t : κ) : (NodedSurface.sigma X.Y).S → (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) hk).S := MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) hk

variable {M : ℕ} (e : Fin M ≃ Pr X.B) (T : ∀ j, PairFrameAt 𝒜 h j)

/-- All pairs are glued. -/
def GluedMaps.idx (t : κ) : Fin M ≃ GluedPairs (𝒢.x t) := e.trans (Equiv.subtypeUnivEquiv (𝒢.ne t)).symm

theorem GluedMaps.neckGlue {t : κ} (tw : ∀ j, ∃ n : ℤ, (T j).ϑ₁ + (T j).ϑ₂ = glTwist (pairGl (𝒢.x t) j) + n) (le : ∀ i, 7 ≤ 𝒢.R e t i) (sub : ∀ b i, cap (nbF e T b i) (𝒢.R e t i - 6) ⊆ (nbF e T b i).U) :
    NeckGlue (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (𝒢.W' t) (𝒢.pr t) (MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (𝒢.x t))) (nbF e T) (𝒢.R e t) := by
  have hj : ∀ j : GluedPairs (𝒢.x t), ∃ i, e i = j.1 := fun j => e.surjective j.1
  refine NeckGlue.reindex (neckGlue_building (W := (endSystem δ X.hB).free) (𝒢.dom t) (fun j : GluedPairs (𝒢.x t) => T j.1) (fun j => tw j.1) (fun j => ?_) hk (𝒢.ends t) (fun j b => pairPt_mem_free (j.1, b)) fun b j => ?_) (𝒢.idx e t)
  · obtain ⟨i, hi⟩ := hj j
    have := le i
    rw [GluedMaps.R, hi] at this; linarith
  · obtain ⟨i, hi⟩ := hj j
    have := sub b i
    obtain ⟨j, hj'⟩ := j
    subst hi
    exact this

/-- The glued map outside the middle parts of the necks. -/
theorem GluedMaps.outer_eq {t : κ} {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t)) (hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (𝒢.x t))) (hp : y ∉ X.B.punct) :
    𝒢.u' t (𝒢.pr t y) = X.B.u y ∧ 𝒢.a' t (𝒢.pr t y) = X.B.a y + gluedShift (𝒢.x t).1 (flo X.hB y) := by
  have h1 := glueAt_outer (W := (endSystem δ X.hB).free) (𝒢.dom t) (fun j : GluedPairs (𝒢.x t) => T j.1) X.hβ (L := X.L) hk (fun b j => by
    obtain ⟨i, hi⟩ := e.surjective j.1
    have := hy b i
    obtain ⟨j, hj'⟩ := j
    subst hi
    exact this) hd hp
  rw [𝒢.centre t, X.h₀.1 y hp] at h1
  refine ⟨X.L.embedding.injective ?_, ?_⟩
  · refine (𝒢.map_u t y hd hp).trans ?_
    rw [h1]; exact X.R.apply_emb _
  · refine (𝒢.map_a t y hd hp).trans ?_
    rw [h1]; rfl

/-- **The glued surface is a surface with necks**, if the necks are long and the map and the frames are near their limits on the necks. -/
theorem GluedMaps.exists_neck [Nonempty (NodedSurface.sigma X.Y).S] (t : κ) (tw : ∀ j, ∃ n : ℤ, (T j).ϑ₁ + (T j).ϑ₂ = glTwist (pairGl (𝒢.x t) j) + n) (le : ∀ i, 9 ≤ 𝒢.R e t i)
    (m7 : ∀ b i (p : ℝ × ℝ), 𝒢.R e t i - 7 < p.1 → expPolar p ∈ (nbF e T b i).φ.target) (s7 : ∀ b i, cap (nbF e T b i) (𝒢.R e t i - 7) ⊆ (nbF e T b i).U)
    {C ε : Fin M → ℝ} (hC : ∀ i, 1 ≤ C i) (hε : ∀ i, 6 * C i ^ 3 * ε i ≤ 1) (nG : ∀ i r, ‖(T (e i)).G r‖ ≤ C i) (nL : ∀ i r, ‖(T (e i)).L r‖ ≤ C i) (LG : ∀ i r v, (T (e i)).L r ((T (e i)).G r v) = v)
    (nΛ : ∀ b i (q : ℝ × ℝ), |q.1| < 6 → ‖(nbF e T b i).Λ (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) b i q) - (T (e i)).G q.2‖ ≤ ε i)
    (nP : ∀ i (q : ℝ × ℝ), |q.1| < 6 → ‖𝒜.aP (emC X.L (𝒢.u' t (𝒢.pr t (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q)))) - (T (e i)).G q.2 ∘L (T (e i)).L q.2‖ ≤ ε i)
    (nK : ∀ i (q : ℝ × ℝ), |q.1| < 6 → ‖𝒜.aK (emC X.L (𝒢.u' t (𝒢.pr t (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q)))) - (T (e i)).G q.2 ∘L ((sumCS (stdCS (n - 1))).J ∘L (T (e i)).L q.2)‖ ≤ ε i) :
    ∃ (al : SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))) (N : NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) al (nbF e T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R e t)),
      (∀ i (q : ℝ × ℝ), |q.1| < 6 → N.pt i q = 𝒢.pr t (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q)) ∧ (al.τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ∧ ∀ y, al.τ.symm y = 𝒢.pr t y) ∧
      ∀ i (q : ℝ × ℝ), |q.1| < 6 → N.Λ i (N.pt i q) = cxAvg (𝒜.aP (emC X.L (𝒢.u' t (N.pt i q)))) (𝒜.aK (emC X.L (𝒢.u' t (N.pt i q)))) (sumCS (stdCS (n - 1))).J (NeckGlue.midN (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) i q) := by
  have G := 𝒢.neckGlue e T tw (fun i => by linarith [le i]) fun b i => (cap_anti (by linarith)).trans (s7 b i)
  have hp : ∀ y ∉ (endSystem δ X.hB).free.pts, y ∉ X.B.punct := fun y hy h' => hy (by rw [EndSystem.free_pts]; exact Or.inl h')
  have hc : IsLocallyConstant fun y => gluedShift (𝒢.x t).1 (flo X.hB y) := (IsLocallyConstant.iff_eventually_eq _).2 fun y => ((IsLocallyConstant.iff_eventually_eq _).1 X.hB.floor_const y).mono fun z hz => congrArg _ (Fin.ext hz)
  obtain ⟨K, hK⟩ := NeckGlue.exists_neckBdl_map_Lam (J := fun _ => sumCS (stdCS (n - 1))) 𝒜 (h := h.free) (𝒢.smooth t) G (c := fun y => gluedShift (𝒢.x t).1 (flo X.hB y)) hc (fun y hy hy' => (𝒢.outer_eq e T hy (G.outer_sub hy) (hp y hy')).1)
    (fun y hy hy' => (𝒢.outer_eq e T hy (G.outer_sub hy) (hp y hy')).2) (fun b i => by cases b; exacts [(T (e i)).J₂, (T (e i)).J₁]) hC hε nG nL LG nΛ nP nK
  have key : ∀ b i, ∃ C : (nbF e T b i).EndCut, ∀ y ∈ cap (nbF e T b i) (𝒢.R e t i - 6), C.χ.χ y = 1 := fun b i => by
    obtain ⟨C, -, -, h⟩ := exists_endCut_cap (Φ := nbF e T b i) (Or.inl (G.x_mem b i)) (r := 𝒢.R e t i - 7) (r' := 𝒢.R e t i - 6) (by linarith [le i]) (by linarith) (m7 b i) (s7 b i)
    exact ⟨C, fun y hy => (h y ⟨hy.1, hy.2.le⟩).1⟩
  choose C hC using key
  refine ⟨_, G.neckSurf K C hC, fun i q _ => rfl, ⟨rfl, fun y => rfl⟩, fun i q hq => ?_⟩
  change K.Λ i (𝒢.pr t (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q)) = _
  rw [hK, NeckGlue.LamN_eq G hq]; rfl

/-- The coordinates of a frame at a pair are those of the discs, rotated. -/
lemma nbF_true (i : Fin M) : (nbF e T true i).φ = rotChart (T (e i)).ϑ₁ (X.𝓕.𝔅.chart (pairPt (e i, false))) := (T (e i)).chart₁

/-- A bound for a continuous periodic map. -/
lemma exists_bound_per {F : Type*} [NormedAddCommGroup F] {g : ℝ → F} (hg : Continuous g) (hp : ∀ t, g (t + 1) = g t) : ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hg.continuousOn
  refine ⟨C, fun t => ?_⟩
  obtain ⟨y, hy, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := g) hp one_pos t
  rw [e]; exact hC y (Ico_subset_Icc_self hy)

/-- **The points of a neck and their images.** -/
theorem GluedMaps.neck_map {t : κ} (tw : ∀ j, ∃ n : ℤ, (T j).ϑ₁ + (T j).ϑ₂ = glTwist (pairGl (𝒢.x t) j) + n) (le : ∀ i, 7 ≤ 𝒢.R e t i) (sub : ∀ b i, cap (nbF e T b i) (𝒢.R e t i - 6) ⊆ (nbF e T b i).U) (i : Fin M) {q : ℝ × ℝ} (hq : |q.1| < 6) :
    ambMap (emC X.L) (𝒢.a' t) (𝒢.u' t) (𝒢.pr t (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q)) =
      let z := glueAt X.β X.𝓕.𝔅 X.L hk (𝒢.x t) ((NodedSurface.sigma X.Y).polar (rotChart (T (e i)).ϑ₁ (X.𝓕.𝔅.chart (pairPt (e i, false)))) (q.1 + 𝒢.R e t i, q.2))
      amb X.N (z.1, X.R.toFun z.2) := by
  have G := 𝒢.neckGlue e T tw le sub
  have e1 : nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q = (NodedSurface.sigma X.Y).polar (rotChart (T (e i)).ϑ₁ (X.𝓕.𝔅.chart (pairPt (e i, false)))) (q.1 + 𝒢.R e t i, q.2) := by
    rw [← nbF_true e T i]; rfl
  have hd := G.ring_sub i q hq
  have hp : nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q ∉ X.B.punct := fun h' => G.ring_notMem hq true (by rw [EndSystem.free_pts]; exact Or.inl h')
  have h1 := 𝒢.map_a t _ hd hp
  have h2 := 𝒢.map_u t _ hd hp
  rw [← e1]
  exact Prod.ext h1 (congrArg (crdN X.N) h2)

set_option maxHeartbeats 1600000 in
/-- **The glued surfaces of a building are surfaces with necks, and the coefficients on the necks are small.** For a family of glued maps with necks whose lengths tend to `∞`, and for frames which are fitted to the loops and to the twists, there is a set `s ∈ l` of parameters with surfaces with necks, for which `SmallNecks` holds with the weights of each level and for each `k`. The set of pairs may be empty. -/
theorem exists_neckSurf_building [Nonempty (NodedSurface.sigma X.Y).S] (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hT : ∀ j, IsFitted 𝒜 h (T j)) (tw : ∀ t j, ∃ n : ℤ, (T j).ϑ₁ + (T j).ϑ₂ = glTwist (pairGl (𝒢.x t) j) + n)
    {l : Filter κ} (hR : ∀ i, Tendsto (fun t => 𝒢.R e t i) l atTop) :
    ∃ s ∈ l, ∃ (al : ∀ t : s, SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))) (N : ∀ t : s, NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (al t) (nbF e T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R e t)),
      (∀ t i (q : ℝ × ℝ), |q.1| < 6 → (N t).pt i q = 𝒢.pr t (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q)) ∧ (∀ t, (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ∧ ∀ y, (al t).τ.symm y = 𝒢.pr t y) ∧
      ∀ m k, SmallNecks (comap (↑) l) N (fun i => (T (e i)).S) (fun i => (endSystem δ X.hB).w m (pairPt (e i, false))) k := by
  choose A₀ c₀ q₀ hcyl hFr using fun i => (hT (e i)).loop
  choose A c₁ q₁ h1 rate using fun i => exists_neck_rate_tgt h 𝒜 hB (e i)
  have hrot := fun i => CylEndAt.rot_eq 𝒜 (h1 i) (hcyl i)
  have hw : ∀ i m, (endSystem δ X.hB).w m (pairPt (e i, true)) = (endSystem δ X.hB).w m (pairPt (e i, false)) := fun i m => (T (e i)).weight m
  have hw1 : ∀ i m, (endSystem δ X.hB).w m (pairPt (e i, false)) < (endSystem δ X.hB).w (m + 1) (pairPt (e i, false)) := fun i m => δ.strictMono _ (Nat.lt_succ_self m)
  have w0 : ∀ i m, 0 < (endSystem δ X.hB).w m (pairPt (e i, false)) := fun i m => (endSystem δ X.hB).w_pos m _
  -- the rate of the map, for each family with the index in a set
  have hmap : ∀ {κ' : Type} {l' : Filter κ'} (φ : κ' → κ), Tendsto φ l' l → ∀ i m (y : ℝ × ℝ), RateConv l' (fun t => Real.exp ((endSystem δ X.hB).w m (pairPt (e i, false)) * 𝒢.R e (φ t) i))
      (fun t q => let z := glueAt X.β X.𝓕.𝔅 X.L hk (𝒢.x (φ t)) ((NodedSurface.sigma X.Y).polar (rotChart (T (e i)).ϑ₁ (X.𝓕.𝔅.chart (pairPt (e i, false)))) (q.1 + 𝒢.R e (φ t) i, q.2))
        amb X.N (z.1, X.R.toFun z.2) - (flS X.hB (𝒢.x (φ t)).1 (e i) + A i * 𝒢.R e (φ t) i, 0)) (fun q => (A i * q.1 + c₁ i, emC X.L (q₀ i q.2))) y := fun φ hφ i m y => by
    have := rate i (T (e i)).ϑ₁ (w0 i m) (hw1 i m) (by rw [hw]; exact hw1 i m) (fun t => 𝒢.x (φ t)) (fun _ => hk) (fun t => 𝒢.dom _) (fun t => 𝒢.centre _) (fun t => 𝒢.real _) (fun t => 𝒢.ne _ _) ((hR i).comp hφ) y
    simp only [← (hrot i).1] at this
    exact this
  -- the rate of the frames
  have hfr : ∀ {κ' : Type} {l' : Filter κ'} (φ : κ' → κ), Tendsto φ l' l → ∀ i m b (y : ℝ × ℝ), RateConv l' (fun t => Real.exp ((endSystem δ X.hB).w m (pairPt (e i, false)) * 𝒢.R e (φ t) i))
      (fun t q => (nbF e T b i).Λ (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e (φ t)) b i q)) (fun q => (T (e i)).G q.2) y := fun φ hφ i m b y => by
    cases b
    · have := frame_rate (T (e i)).Φ₂ (T (e i)).nhd₂ (G := fun t => (T (e i)).G (-t)) ((hFr i).smooth_G.comp contDiff_neg) (w0 i (m + 1)).le (hw1 i m) (fun k => by rw [← hw]; exact (hT (e i)).asy₂ k (m + 1)) ((hR i).comp hφ) false y
      simp only [cond_false, neg_neg] at this
      exact this
    · exact frame_rate (T (e i)).Φ₁ (T (e i)).nhd₁ (hFr i).smooth_G (w0 i (m + 1)).le (hw1 i m) (fun k => (hT (e i)).asy₁ k (m + 1)) ((hR i).comp hφ) true y
  -- the constants
  have hb : ∀ i, ∃ C : ℝ, 1 ≤ C ∧ (∀ r, ‖(T (e i)).G r‖ ≤ C) ∧ ∀ r, ‖(T (e i)).L r‖ ≤ C := fun i => by
    obtain ⟨C₁, d1⟩ := exists_bound_per (hFr i).smooth_G.continuous (hFr i).per_G
    obtain ⟨C₂, d2⟩ := exists_bound_per (hFr i).smooth_L.continuous (hFr i).per_L
    exact ⟨max 1 (max C₁ C₂), le_max_left _ _, fun r => (d1 r).trans ((le_max_left _ _).trans (le_max_right _ _)), fun r => (d2 r).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose C hC nG nL using hb
  have hC3 : ∀ i, 0 < 6 * C i ^ 3 := fun i => by have := hC i; positivity
  have hq0 : ∀ i r, q₀ i (r + 1) = q₀ i r := fun i => (hcyl i).per
  have hρ : ∀ i, ∀ᶠ t in l, 1 ≤ Real.exp ((endSystem δ X.hB).w 0 (pairPt (e i, false)) * 𝒢.R e t i) := fun i => one_le_rate (hR i) (w0 i 0).le
  have hρ' : ∀ i, Tendsto (fun t => (Real.exp ((endSystem δ X.hB).w 0 (pairPt (e i, false)) * 𝒢.R e t i))⁻¹) l (𝓝 0) := fun i => tendsto_rate_inv (hR i) (w0 i 0)
  have hpr : ∀ i, (∀ r, (T (e i)).G r ∘L (T (e i)).L r = 𝒜.aP (emC X.L (q₀ i r))) ∧ ∀ r, (T (e i)).G r ∘L ((sumCS (stdCS (n - 1))).J ∘L (T (e i)).L r) = 𝒜.aK (emC X.L (q₀ i r)) := fun i =>
    ⟨fun r => ContinuousLinearMap.ext fun w => (hFr i).proj r w, fun r => ContinuousLinearMap.ext fun w => by
      change (T (e i)).G r ((sumCS (stdCS (n - 1))).J ((T (e i)).L r w)) = 𝒜.A _ (𝒜.aP _ w)
      rw [← (hFr i).complex, (hFr i).proj]⟩
  -- a smooth map of the second component
  have hval : ∀ {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {f : (Fin X.N → ℝ) → V'}, ContDiff ℝ ∞ f → ∀ i, ∀ᶠ t in l, ∀ q : ℝ × ℝ, |q.1| ≤ 6 →
      ‖f (crdN X.N (X.R.toFun (glueAt X.β X.𝓕.𝔅 X.L hk (𝒢.x t) ((NodedSurface.sigma X.Y).polar (rotChart (T (e i)).ϑ₁ (X.𝓕.𝔅.chart (pairPt (e i, false)))) (q.1 + 𝒢.R e t i, q.2))).2)) - f (emC X.L (q₀ i q.2))‖ ≤ (6 * C i ^ 3)⁻¹ := fun {V'} _ _ _ {f} hf i => by
    refine RateConv.unif (hρ i) (fun y => ((hmap id tendsto_id i 0 y).smooth_comp (hf.comp contDiff_snd) (hρ i) (hρ' i)).congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun q => rfl)) (fun t s r => ?_) (fun s r => ?_) 6 (inv_pos.2 (hC3 i))
    · change _ = f (crdN X.N _ - 0)
      rw [sub_zero]; rfl
    · rw [NodedSurface.polar_add_one]
    · rw [hq0]
  have hfrm : ∀ b i, ∀ᶠ t in l, ∀ q : ℝ × ℝ, |q.1| ≤ 6 → ‖(nbF e T b i).Λ (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) b i q) - (T (e i)).G q.2‖ ≤ (6 * C i ^ 3)⁻¹ := fun b i =>
    RateConv.unif (hρ i) (hfr id tendsto_id i 0 b) (fun t s r => by have := nkPt_per (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (Φ := nbF e T) (R := 𝒢.R e t) b i (s, r) 1; rw [Int.cast_one] at this; exact congrArg _ this) (fun s r => (hFr i).per_G r) 6 (inv_pos.2 (hC3 i))
  have hcap : ∀ b i, ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → cap (nbF e T b i) r ⊆ (nbF e T b i).U := fun b i => (nbF e T b i).exists_cap_subset ((nbF e T b i).isOpen.mem_nhds (by cases b; exacts [(T (e i)).nhd₂, (T (e i)).nhd₁]))
  choose r₀ hr₀ using hcap
  have hdom : ∀ b i, ∃ r₁ : ℝ, ∀ p : ℝ × ℝ, r₁ < p.1 → expPolar p ∈ (nbF e T b i).φ.target := fun b i => by
    have h1 : (nbF e T b i).φ.target ∈ 𝓝 (0 : ℂ) := (nbF e T b i).φ.open_target.mem_nhds (by rw [← (nbF e T b i).hφ.2.1]; exact (nbF e T b i).φ.map_source (nbF e T b i).hφ.1)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨-Real.log ε / (2 * Real.pi), fun p hp => h2 (mem_ball_zero_iff.2 ?_)⟩
    rw [GWMemoir.norm_expPolar, ← Real.lt_log_iff_exp_lt hε]
    rw [div_lt_iff₀ (by positivity)] at hp
    linarith
  choose r₁ hr₁ using hdom
  have good : ∀ᶠ t in l, (∀ i, 9 ≤ 𝒢.R e t i) ∧ (∀ b i, r₀ b i ≤ 𝒢.R e t i - 7) ∧ (∀ b i, r₁ b i ≤ 𝒢.R e t i - 7) ∧ (∀ b i (q : ℝ × ℝ), |q.1| ≤ 6 → ‖(nbF e T b i).Λ (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) b i q) - (T (e i)).G q.2‖ ≤ (6 * C i ^ 3)⁻¹) ∧
      ∀ i, (∀ q : ℝ × ℝ, |q.1| ≤ 6 → ‖𝒜.aP (crdN X.N (X.R.toFun (glueAt X.β X.𝓕.𝔅 X.L hk (𝒢.x t) ((NodedSurface.sigma X.Y).polar (rotChart (T (e i)).ϑ₁ (X.𝓕.𝔅.chart (pairPt (e i, false)))) (q.1 + 𝒢.R e t i, q.2))).2)) - 𝒜.aP (emC X.L (q₀ i q.2))‖ ≤ (6 * C i ^ 3)⁻¹) ∧
        ∀ q : ℝ × ℝ, |q.1| ≤ 6 → ‖𝒜.aK (crdN X.N (X.R.toFun (glueAt X.β X.𝓕.𝔅 X.L hk (𝒢.x t) ((NodedSurface.sigma X.Y).polar (rotChart (T (e i)).ϑ₁ (X.𝓕.𝔅.chart (pairPt (e i, false)))) (q.1 + 𝒢.R e t i, q.2))).2)) - 𝒜.aK (emC X.L (q₀ i q.2))‖ ≤ (6 * C i ^ 3)⁻¹ := by
    refine (eventually_all.2 fun i => (hR i).eventually_ge_atTop 9).and (.and ?_ (.and ?_ (.and (eventually_all.2 fun b => eventually_all.2 fun i => hfrm b i) (eventually_all.2 fun i => (hval 𝒜.contDiff_aP i).and (hval 𝒜.contDiff_aK i)))))
    · exact eventually_all.2 fun b => eventually_all.2 fun i => ((hR i).eventually_ge_atTop (r₀ b i + 7)).mono fun t ht => by linarith
    · exact eventually_all.2 fun b => eventually_all.2 fun i => ((hR i).eventually_ge_atTop (r₁ b i + 7)).mono fun t ht => by linarith
  obtain ⟨s, hs, hs'⟩ := Filter.eventually_iff_exists_mem.1 good
  have hnm : ∀ t ∈ s, ∀ i {q : ℝ × ℝ}, |q.1| < 6 → _ := fun t ht i q hq => 𝒢.neck_map e T (tw t) (fun i => by linarith [(hs' t ht).1 i]) (fun b i => (cap_anti (by linarith)).trans (hr₀ b i _ ((hs' t ht).2.1 b i))) i hq
  have hex := fun t : s => 𝒢.exists_neck e T t (tw t) (hs' t t.2).1 (fun b i p hp => hr₁ b i p (((hs' t t.2).2.2.1 b i).trans_lt hp)) (fun b i => hr₀ b i _ ((hs' t t.2).2.1 b i)) hC (ε := fun i => (6 * C i ^ 3)⁻¹) (fun i => (mul_inv_cancel₀ (hC3 i).ne').le) nG nL
    (fun i => (hFr i).inv) (fun b i q hq => (hs' t t.2).2.2.2.1 b i q hq.le)
    (fun i q hq => by
      rw [(hpr i).1, show emC X.L (𝒢.u' t _) = _ from congrArg Prod.snd (hnm t t.2 i hq)]
      exact ((hs' t t.2).2.2.2.2 i).1 q hq.le)
    (fun i q hq => by
      rw [(hpr i).2, show emC X.L (𝒢.u' t _) = _ from congrArg Prod.snd (hnm t t.2 i hq)]
      exact ((hs' t t.2).2.2.2.2 i).2 q hq.le)
  choose al N hN1 hN2 hN3 using hex
  refine ⟨s, hs, al, N, hN1, hN2, fun m k i ε hε => ?_⟩
  have ht : Tendsto (Subtype.val : s → κ) (comap (↑) l) l := tendsto_comap
  have hc1 := hcyl i
  rw [(hrot i).2.1, (hrot i).2.2] at hc1
  refine eventually_small_coef 𝒜 (h := h.free) (h' := fun t : s => 𝒢.smooth t) (one_le_rate ((hR i).comp ht) (w0 i m).le) (tendsto_rate_inv ((hR i).comp ht) (w0 i m)) N i (x := pairPt (e i, false)) (A := A i) (c := c₁ i) (q₁ := q₀ i) hc1.free (hFr i) (fun t q hq => hN3 t i q hq)
    (fun t => flS X.hB (𝒢.x t).1 (e i) + A i * 𝒢.R e t i) (fun y hy => (hmap _ ht i m y).congr ?_ (Eventually.of_forall fun q => rfl)) (fun b y _ => hfr _ ht i m b y) k hε
  filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds hy |> eventually_snd] with p hp
  rw [hN1 p.1 i p.2 hp, hnm p.1 p.1.2 i hp]

end Building

end SFT.Orientation
