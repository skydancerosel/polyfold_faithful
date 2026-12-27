import SFT.Orientation.BuildingShift

/-!
# Stabilizations near a building

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7, §6.3 and §6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4.

At smooth points `p = c + v` near a building `c` the linearizations `D(f - s_p)(p)` converge to `D(f - s_c)(c)` at each vector, not in the norm.

* `exists_bound_scDeriv`: the derivatives of an sc¹-map are bounded near a point of the level `1`.
* **`BuildingNecks.exists_ball`**: a stabilization which is good at `D(f - s_c)(c)` is good at all operators at a distance less than `ρ` from `D(f - s_p)(p)`, with `ρ` independent of `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt
open SFT.Orientation (CollCpt)

noncomputable section

namespace SFT.Orientation

/-- **The derivatives of an sc¹-map are bounded** near a point of the level `1`. -/
theorem exists_bound_scDeriv {E F : ScBanach} {U : Set (E 0)} {φ : E 0 → F 0} (hφ : IsSc1 U φ) {x : E 1} (hx : E.toBase 1 x ∈ U) {I : Type*} {l : Filter I} {v : I → E 1} (hv : Tendsto v l (𝓝 x)) (hvU : ∀ᶠ i in l, E.toBase 1 (v i) ∈ U) :
    ∃ M : ℝ, ∀ᶠ i in l, ‖scDeriv U φ (v i)‖ ≤ M := by
  have k1 := hφ.isSc1With_scDeriv.continuousOn_deriv (x, 0) hx
  have k2 : Tendsto (fun q : I × E 0 => scDeriv U φ (v q.1) q.2) (l ×ˢ 𝓝 0) (𝓝 0) := by
    have t1 := k1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hv.comp tendsto_fst).prodMk_nhds tendsto_snd, (tendsto_fst.eventually hvU).mono fun q hq => hq⟩)
    have e : scDeriv U φ x (0 : E 0) = 0 := map_zero _
    change Tendsto _ _ (𝓝 (scDeriv U φ x (0 : E 0))) at t1
    rw [e] at t1; exact t1
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 (k2.eventually (Metric.closedBall_mem_nhds (0 : F 0) one_pos))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hq
  refine ⟨2 / ε, hp.mono fun i hi => ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_⟩
  have h3 : ‖scDeriv U φ (v i) ((ε / 2) • w)‖ ≤ 1 := by
    have := hpq hi (hε' (y := (ε / 2) • w) (by rw [dist_zero_right, norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity)]; exact half_lt_self hε))
    exact (dist_zero_right _).symm.le.trans this
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h3
  rw [le_div_iff₀ hε]; linarith

end SFT.Orientation

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {O : Set ((KSrc X 𝒜 h) 0)}

variable {r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)} (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O)

set_option maxHeartbeats 2000000 in
/-- **One stabilization is good in balls of a fixed radius around `D(f - s_p)(p)`**, for smooth points `p = c + v_i` with positive gluing parameters which converge to the building `c` in the level `2`. The operators `D(f - s_p)(p)` are bounded and converge to `D(f - s_c)(c)` at each vector. -/
theorem BuildingNecks.exists_ball [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU r)) (hrO : r.retract ⊆ O) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ (trU r))
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU r) fun q => f (kcen X 𝒜 h + q))
    {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = dShift f r 𝓜 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU r)) :
    ∃ ρ M : ℝ, 0 < ρ ∧ (∀ᶠ i in l, ‖dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i))‖ ≤ M) ∧ (∀ᶠ i in l, ∀ S : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0, ‖S - dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i))‖ < ρ → Function.Bijective (𝒮.opL S)) ∧
      ∀ w, Tendsto (fun i => dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i)) w) l (𝓝 (T.1 w)) := by
  have hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) (trU r) := (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have z1 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have z2 : (KSrc X 𝒜 h).toBase 2 0 = 0 := map_zero _
  have hz : (0 : (KSrc X 𝒜 h) 0) ∈ (KSrc X 𝒜 h).smooth := (ScScale.mem_smooth_iff _).2 fun m => ⟨0, map_zero _⟩
  -- the points in the level `1`
  have t1 : Tendsto (fun i => (KSrc X 𝒜 h).incl 1 (v i)) l (𝓝 0) := by
    have := (((KSrc X 𝒜 h).incl 1).continuous.tendsto 0).comp hv
    rwa [map_zero] at this
  have t2 : Tendsto (fun i => (KSrc X 𝒜 h).incl 1 (v i)) l (𝓝[rayPts (trU r)] 0) := tendsto_nhdsWithin_iff.2 ⟨t1, hvr⟩
  have tU : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i)) ∈ (trU r) := hvr.mono fun i hi => hi.1
  -- the values in the level `2`
  let F₀ := (mapBundle 𝒜 h).sp 2 le_rfl
  let g : (KSrc X 𝒜 h) 0 → F₀ 0 := fun q => f (kcen X 𝒜 h + q)
  let η : I → F₀ 2 := fun i => levelMap (E := KSrc X 𝒜 h) (F := F₀) g 2 (v i)
  let η₀ : F₀ 2 := levelMap (E := KSrc X 𝒜 h) (F := F₀) g 2 0
  have g0 : IsSc0 (KSrc X 𝒜 h) F₀ (trU r) g := hf.isSc1.isSc0
  have m0 : (0 : (KSrc X 𝒜 h) 2) ∈ (KSrc X 𝒜 h).lvlSet (trU r) 2 := by change (KSrc X 𝒜 h).toBase 2 0 ∈ (trU r); rw [z2]; exact h0
  have mi : ∀ᶠ i in l, v i ∈ (KSrc X 𝒜 h).lvlSet (trU r) 2 := tU
  have e0 : F₀.toBase 2 η₀ = g 0 := (g0.toBase_levelMap m0).trans (by rw [z2])
  have ei : ∀ᶠ i in l, F₀.toBase 2 (η i) = g ((KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i))) := mi.mono fun i hi => g0.toBase_levelMap hi
  have tη : Tendsto η l (𝓝 η₀) := (g0.continuousOn 2 0 m0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv, mi⟩)
  have s0 : F₀.toBase 2 η₀ ∈ F₀.smooth := by rw [e0]; exact hf.mem_smooth h0 hz
  have si : ∀ᶠ i in l, F₀.toBase 2 (η i) ∈ F₀.smooth := by
    filter_upwards [ei, tU, hvs] with i a b d
    rw [a]; exact hf.mem_smooth b d
  -- the derivatives of the sc⁺-sections
  have hA := scFibMap_shift 𝓜 hrO
  have x0 : (KSrc X 𝒜 h).toBase 1 0 ∈ (trU r) := by rw [z1]; exact h0
  have c1 := ScFibMap.collCpt_scDeriv hU hA t1 tU x0 tη si
  have c2 := fun w => ScFibMap.tendsto_scDeriv hU hA t1 tU x0 tη si s0 w
  have a0 : (KSrc X 𝒜 h).toBase 1 0 ∈ (KSrc X 𝒜 h).smooth := by rw [z1]; exact hz
  have fs0 : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0) ∈ F₀.smooth := by rw [z1]; exact hf.mem_smooth h0 hz
  have hT' : T.1 = dF f (trU r) 0 - scDeriv (E := KSrc X 𝒜 h) (F := F₀) (trU r) (fun q => 𝓜.gam (r (kcen X 𝒜 h + q)) (F₀.toBase 2 η₀)) 0 := by
    rw [hT, dShift_eq 𝓜 hrO hf x0 fs0, e0, z1]; rfl
  have hK : IsCompactOperator (scDeriv (E := KSrc X 𝒜 h) (F := F₀) (trU r) (fun q => 𝓜.gam (r (kcen X 𝒜 h + q)) (F₀.toBase 2 η₀)) 0) := by
    have hp : IsScPlus (E := KSrc X 𝒜 h) (F := F₀) (trU r) fun q => 𝓜.gam (r (kcen X 𝒜 h + q)) (F₀.toBase 2 η₀) := hA.isScPlus_apply hU s0
    exact (hp.isCompactOperator_deriv hU.isScDomain (x := 0) x0 (by
      obtain ⟨z', h1, h2⟩ := exists_smoothLvl_one_of_mem_smooth a0
      rwa [← (KSrc X 𝒜 h).toBase_injective 1 h1])).1
  have h4 : ∀ (j : Pr X.B) (g : mdP (fun j => (𝔅.S j).T) 0 j →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L mdC 0 (fun j => (𝔅.S j).T) j R‖) atTop (𝓝 0) := fun j g => tendsto_functional_cutE isEndCut_endCut g
  have eS : ∀ᶠ i in l, dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i)) = dF f (trU r) ((KSrc X 𝒜 h).incl 1 (v i)) - scDeriv (E := KSrc X 𝒜 h) (F := F₀) (trU r) (fun q => 𝓜.gam (r (kcen X 𝒜 h + q)) (F₀.toBase 2 (η i))) ((KSrc X 𝒜 h).incl 1 (v i)) := by
    filter_upwards [ei, tU, hvs] with i b d e
    have fsi : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i))) ∈ F₀.smooth := hf.mem_smooth d e
    rw [dShift_eq 𝓜 hrO hf d fsi, b]; rfl
  have c3 : ∀ w, Tendsto (fun i => dF f (trU r) ((KSrc X 𝒜 h).incl 1 (v i)) w) l (𝓝 (dF f (trU r) 0 w)) := fun w => tendsto_scDeriv_apply hf.isSc1 x0 t1 tU w
  -- a small operator is added
  have tf : Tendsto (Prod.fst : I × ((KSrc X 𝒜 h) 0 →L[ℝ] F₀ 0) → I) (l ×ˢ 𝓝 0) l := tendsto_fst
  have ts : Tendsto (Prod.snd : I × ((KSrc X 𝒜 h) 0 →L[ℝ] F₀ 0) → _) (l ×ˢ 𝓝 0) (𝓝 0) := tendsto_snd
  have key := ends_fill_near_sub (isNeckModel_choice 𝔅.S) h4 (𝔅.necks.comp (t2.comp tf)) (fun j => (𝔅.len j).comp (t2.comp tf)) 𝔅.ends hK hT' (S₁ := fun q => dF f (trU r) ((KSrc X 𝒜 h).incl 1 (v q.1)) + q.2)
    (κ := fun q => scDeriv (E := KSrc X 𝒜 h) (F := F₀) (trU r) (fun p => 𝓜.gam (r (kcen X 𝒜 h + p)) (F₀.toBase 2 (η q.1))) ((KSrc X 𝒜 h).incl 1 (v q.1))) (by
      have n1 := (𝔅.near.comp (t2.comp tf)).add ts.norm
      rw [norm_zero, add_zero] at n1
      refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) n1
      rw [add_sub_right_comm]
      exact norm_add_le _ _) (fun w => by
      have n1 := ((c3 w).comp tf).add (((ContinuousLinearMap.apply ℝ (F₀ 0) w).continuous.tendsto _).comp ts)
      rw [map_zero, add_zero] at n1
      exact n1) (by
      obtain ⟨Q, hQ, hQ'⟩ := c1
      exact ⟨Q, hQ, tf.eventually hQ'⟩) (fun w => (c2 w).comp tf) 𝒮 h𝒮
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 key
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hq
  obtain ⟨M₁, hM₁⟩ := exists_bound_scDeriv hf.isSc1 x0 t1 tU
  obtain ⟨M₂, -, hM₂⟩ := c1.bound
  refine ⟨ρ, M₁ + M₂, hρ, ?_, ?_, fun w => ?_⟩
  · filter_upwards [eS, hM₁, hM₂] with i a b d
    rw [a]; exact (norm_sub_le _ _).trans (add_le_add b d)
  · filter_upwards [eS, hp] with i a b S hS
    obtain ⟨S', -, -, s1, hF, H⟩ := hpq b (hρ' (y := S - dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i))) (by rwa [dist_zero_right]))
    obtain ⟨-, h', -⟩ := H (FillData.triv _)
    have h1 : Function.Bijective (𝒮.opL (S' 1)) := h'
    have g3 : ∀ x y z : (KSrc X 𝒜 h) 0 →L[ℝ] F₀ 0, x + (z - (x - y)) - y = z := fun x y z => by abel
    have h2 : S' 1 = S := by rw [s1, a]; exact g3 _ _ _
    rwa [h2] at h1
  · rw [hT']
    exact ((c3 w).sub (c2 w)).congr' (eS.mono fun i hi => (congrArg (fun L : (KSrc X 𝒜 h) 0 →L[ℝ] F₀ 0 => L w) hi).symm)

end SFT.Filler
