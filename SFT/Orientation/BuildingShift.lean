import SFT.Orientation.PathShift

/-!
# The gluing map at the points near a building where the section does not vanish

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7 and §6.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3, §18.4.

At a smooth point `p = c + v` of the model near the building `c` the linearization is the one of `f - s_p`, where `s_p(q) = Γ(r(q)) f(p)`. The value `f(c)` need not vanish. For `v → 0` the linearizations `Ds_p(p)` are collectively compact and converge at each vector to `Ds_c(c)`.

* `ScFibMap.scDeriv_apply`: the derivative of `u ↦ A(u) η` factors through the level `1`.
* `ScFibMap.collCpt_scDeriv`, `ScFibMap.tendsto_scDeriv`: the derivatives of `u ↦ A(u) η_i` at `x_i`.
* **`BuildingNecks.eventually_path_sub`**: the path to `D(f - s_p)(p)` from the operator with the necks of the models, for all stabilizations which are good at `D(f - s_c)(c)`.
* **`BuildingNecks.eventually_pathNear_sub`**: the corresponding `PathNear` with the total gluing maps of the filler for `f - s_p`.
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

/-- The operators in the necks along a map of filters. -/
theorem FillNecks.comp {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n}
    {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} {r' : ∀ n, F →L[ℝ] Y n} {ι κ : Type*} {l : Filter ι} {k : Filter κ} {R : ι → 𝒩 → ℝ} {A : ι → 𝒩 → E →L[ℝ] F} {Q : ι → 𝒩 → F →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q)
    {g : κ → ι} (hg : Tendsto g k l) : FillNecks T D N ψ ψ' e e' r r' k (fun i => R (g i)) (fun i => A (g i)) fun i => Q (g i) where
  alg := hg.eventually h.alg
  bound := h.bound.imp fun _ hC => hg.eventually hC
  lim n y := (h.lim n y).comp hg
  res n := (h.res n).comp hg
  near n := (h.near n).comp hg

end SFT.Orientation

/-! ## 1. The derivatives of sc⁺-sections with different values -/

namespace SFT.ScFibMap

variable {E F F' : ScBanach} {C G : Set (E 0)} {A : E 0 → F 0 →L[ℝ] F' 0}

/-- `u ↦ A(u) η` is sc-smooth for a smooth `η`. -/
theorem isScSmooth_apply (hG : IsRelOpenInQuadrant E C G) (hA : ScFibMap G A) {η : F 0} (hη : η ∈ F.smooth) : IsScSmooth G fun u => A u η := (hA.isScPlus_apply hG hη).isScSmooth hG.isScDomain

/-- **The derivative of `u ↦ A(u) η` at `x`** is `v ↦ DA₁(x, η)(v, 0)`, `A₁` the map with values in the level `1`; for this `η` has to be in the level `2`. -/
theorem scDeriv_apply (hG : IsRelOpenInQuadrant E C G) (hA : ScFibMap G A) {A₁ : E 0 × F 1 → F' 1} (h1 : IsScSmooth (E := E.prod F.shift) (F := F'.shift) (G ×ˢ univ) A₁) (h2 : ∀ u ∈ G, ∀ ξ, F'.toBase 1 (A₁ (u, ξ)) = A u (F.toBase 1 ξ))
    {x : E 1} (hx : E.toBase 1 x ∈ G) (η : F 2) (hη : F.toBase 2 η ∈ F.smooth) (v : E 0) :
    scDeriv G (fun u => A u (F.toBase 2 η)) x v = F'.toBase 1 (scDeriv (E := E.prod F.shift) (F := F'.shift) (G ×ˢ univ) A₁ ((x, η) : E 1 × F 2) ((v, 0) : E 0 × F 1)) := by
  set T : E 0 × F 1 →L[ℝ] F' 1 := scDeriv (E := E.prod F.shift) (F := F'.shift) (G ×ˢ univ) A₁ ((x, η) : E 1 × F 2) with hT
  have hxl : x ∈ E.lvlSet G 1 := hx
  have dK := ((hA.isScSmooth_apply hG hη).isSc1.isSc1With_scDeriv).hasFDerivWithinAt x hxl
  have b1 : ∀ (u : E 1) (ζ : F 2), (E.prod F.shift).toBase 1 ((u, ζ) : E 1 × F 2) = ((E.toBase 1 u, F.incl 1 ζ) : E 0 × F 1) := fun u ζ => (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext rfl rfl)
  have b2 : ∀ (u : E 1) (ζ : F 2), E.toBase 1 u ∈ G → ((u, ζ) : E 1 × F 2) ∈ (E.prod F.shift).lvlSet (G ×ˢ (univ : Set (F 1))) 1 := fun u ζ hu => by
    change (E.prod F.shift).toBase 1 ((u, ζ) : E 1 × F 2) ∈ (G ×ˢ univ : Set (E 0 × F 1))
    rw [b1]; exact ⟨hu, mem_univ _⟩
  have hxl' := b2 x η hx
  have dA := (h1.isSc1.isSc1With_scDeriv).hasFDerivWithinAt ((x, η) : E 1 × F 2) hxl'
  have dj : HasFDerivWithinAt (fun u : E 1 => ((u, η) : E 1 × F 2)) (ContinuousLinearMap.inl ℝ (E 1) (F 2)) (E.lvlSet G 1) x := hasFDerivWithinAt_id x _ |>.prodMk (hasFDerivWithinAt_const η x _)
  have dc := (F'.toBase 1).hasFDerivAt.comp_hasFDerivWithinAt x (dA.comp x dj fun u hu => b2 u η hu)
  have e0 : ∀ u ∈ E.lvlSet G 1, F'.toBase 1 (A₁ ((E.prod F.shift).toBase 1 ((u, η) : E 1 × F 2))) = A (E.toBase 1 u) (F.toBase 2 η) := fun u hu => by
    rw [b1, h2 _ hu]; rfl
  have h3 := (hG.isScDomain.uniqueDiffWithinAt 1 x hxl).eq dK (dc.congr (fun u hu => (e0 u hu).symm) (e0 x hxl).symm)
  have h4 : ∀ u : E 1, scDeriv G (fun u => A u (F.toBase 2 η)) x (E.toBase 1 u) = F'.toBase 1 (T ((E.toBase 1 u, 0) : E 0 × F 1)) := fun u => by
    have := DFunLike.congr_fun h3 u
    refine this.trans (congrArg (F'.toBase 1) (congrArg T ?_))
    exact (b1 u 0).trans (Prod.ext rfl (map_zero _))
  exact congrFun ((E.denseRange_inclK 0 1).equalizer (scDeriv G (fun u => A u (F.toBase 2 η)) x).continuous ((F'.toBase 1).continuous.comp (T.continuous.comp (continuous_id.prodMk continuous_const))) (funext h4)) v

variable {I : Type*} {l : Filter I} {x : I → E 1} {x₀ : E 1} {η : I → F 2} {η₀ : F 2}

theorem tendsto_scDeriv (hG : IsRelOpenInQuadrant E C G) (hA : ScFibMap G A) (hx : Tendsto x l (𝓝 x₀)) (hxG : ∀ᶠ i in l, E.toBase 1 (x i) ∈ G) (hx₀ : E.toBase 1 x₀ ∈ G) (hη : Tendsto η l (𝓝 η₀)) (hs : ∀ᶠ i in l, F.toBase 2 (η i) ∈ F.smooth) (hs₀ : F.toBase 2 η₀ ∈ F.smooth) (v : E 0) :
    Tendsto (fun i => scDeriv G (fun u => A u (F.toBase 2 (η i))) (x i) v) l (𝓝 (scDeriv G (fun u => A u (F.toBase 2 η₀)) x₀ v)) := by
  obtain ⟨A₁, h1, h2⟩ := hA.one
  have b1 : ∀ (u : E 1) (ζ : F 2), (E.prod F.shift).toBase 1 ((u, ζ) : E 1 × F 2) = ((E.toBase 1 u, F.incl 1 ζ) : E 0 × F 1) := fun u ζ => (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext rfl rfl)
  have t1 := SFT.Filler.tendsto_scDeriv_apply (E₀ := E.prod F.shift) (F₀ := F'.shift) h1.isSc1 (x := ((x₀, η₀) : E 1 × F 2)) (by rw [b1]; exact ⟨hx₀, mem_univ _⟩) (v := fun i => ((x i, η i) : E 1 × F 2)) (hx.prodMk_nhds hη) (hxG.mono fun i hi => by rw [b1]; exact ⟨hi, mem_univ _⟩) ((v, 0) : E 0 × F 1)
  have t2 := ((F'.toBase 1).continuous.tendsto _).comp t1
  rw [scDeriv_apply hG hA h1 h2 hx₀ η₀ hs₀]
  exact t2.congr' (by filter_upwards [hxG, hs] with i a b using (scDeriv_apply hG hA h1 h2 a (η i) b v).symm)

theorem collCpt_scDeriv (hG : IsRelOpenInQuadrant E C G) (hA : ScFibMap G A) (hx : Tendsto x l (𝓝 x₀)) (hxG : ∀ᶠ i in l, E.toBase 1 (x i) ∈ G) (hx₀ : E.toBase 1 x₀ ∈ G) (hη : Tendsto η l (𝓝 η₀)) (hs : ∀ᶠ i in l, F.toBase 2 (η i) ∈ F.smooth) :
    CollCpt (fun i => scDeriv G (fun u => A u (F.toBase 2 (η i))) (x i)) l := by
  obtain ⟨A₁, h1, h2⟩ := hA.one
  have b1 : ∀ (u : E 1) (ζ : F 2), (E.prod F.shift).toBase 1 ((u, ζ) : E 1 × F 2) = ((E.toBase 1 u, F.incl 1 ζ) : E 0 × F 1) := fun u ζ => (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext rfl rfl)
  let T : I → E 0 × F 1 →L[ℝ] F' 1 := fun i => scDeriv (E := E.prod F.shift) (F := F'.shift) (G ×ˢ univ) A₁ ((x i, η i) : E 1 × F 2)
  have b2 : ∀ (u : E 1) (ζ : F 2), E.toBase 1 u ∈ G → ((u, ζ) : E 1 × F 2) ∈ (E.prod F.shift).lvlSet (G ×ˢ (univ : Set (F 1))) 1 := fun u ζ hu => by
    change (E.prod F.shift).toBase 1 ((u, ζ) : E 1 × F 2) ∈ (G ×ˢ univ : Set (E 0 × F 1))
    rw [b1]; exact ⟨hu, mem_univ _⟩
  -- the derivatives are bounded near `(x₀, η₀)`
  have hb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ w : E 0 × F 1, ‖w‖ ≤ 1 → ‖T i w‖ ≤ c := by
    have k1 := h1.isSc1.isSc1With_scDeriv.continuousOn_deriv ((((x₀, η₀) : E 1 × F 2), (0 : E 0 × F 1)) : (E.prod F.shift) 1 × (E.prod F.shift) 0) (b2 x₀ η₀ hx₀)
    have k2 : Tendsto (fun q : I × (E 0 × F 1) => T q.1 q.2) (l ×ˢ 𝓝 0) (𝓝 0) := by
      have t0 : Tendsto (fun q : I × (E 0 × F 1) => ((((x q.1, η q.1) : E 1 × F 2), q.2) : (E.prod F.shift) 1 × (E.prod F.shift) 0)) (l ×ˢ 𝓝 0) (𝓝 (((x₀, η₀) : E 1 × F 2), (0 : E 0 × F 1))) := (((hx.prodMk_nhds hη).comp tendsto_fst).prodMk_nhds tendsto_snd)
      have t1 := k1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t0, (tendsto_fst.eventually hxG).mono fun q hq => b2 _ _ hq⟩)
      have e : scDeriv (E := E.prod F.shift) (F := F'.shift) (G ×ˢ univ) A₁ ((x₀, η₀) : E 1 × F 2) (0 : E 0 × F 1) = 0 := map_zero _
      change Tendsto _ _ (𝓝 (scDeriv (E := E.prod F.shift) (F := F'.shift) (G ×ˢ univ) A₁ ((x₀, η₀) : E 1 × F 2) (0 : E 0 × F 1))) at t1
      rw [e] at t1; exact t1
    have k3 := k2.eventually (Metric.closedBall_mem_nhds (0 : F' 1) one_pos)
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 k3
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hq
    refine ⟨2 / ε, by positivity, hp.mono fun i hi w hw => ?_⟩
    have h3 : ‖T i ((ε / 2) • w)‖ ≤ 1 := by
      have := hpq hi (hε' (y := (ε / 2) • w) (by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]; exact (mul_le_of_le_one_right (by positivity) hw).trans_lt (half_lt_self hε)))
      exact (dist_zero_right (T i ((ε / 2) • w))).symm.le.trans this
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h3
    rw [le_div_iff₀ hε]; linarith
  obtain ⟨c, c0, hc⟩ := hb
  obtain ⟨Q, hQ, hQ'⟩ := (F'.incl_isCompactOperator 0).image_closedBall_subset_compact (f := (F'.incl 0 : F' 1 →ₗ[ℝ] F' 0)) c
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [hc, hxG, hs] with i a b d v hv
  rw [scDeriv_apply hG hA h1 h2 b (η i) d]
  refine hQ' ⟨T i ((v, 0) : E 0 × F 1), mem_closedBall_zero_iff.2 (a _ ?_), rfl⟩
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]; exact hv

end SFT.ScFibMap

/-! ## 2. The path -/

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {O : Set ((KSrc X 𝒜 h) 0)}

/-- **The linearization of `f - s_p` at `p = c + v`**, `s_p(q) = Γ(r(q)) f(p)`, in the coordinates centred at `c`. -/
def dShift (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O) (v : (KSrc X 𝒜 h) 1) :
    (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 :=
  scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U (fun q => f (kcen X 𝒜 h + q) - 𝓜.shiftSec r (kcen X 𝒜 h) (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) q) v

variable {r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)} (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O)

/-- The maps `q ↦ Γ(r(c + q))` are a strong bundle map. -/
theorem scFibMap_shift (hrO : r.retract ⊆ O) : ScFibMap (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).U fun q => 𝓜.gam (r (kcen X 𝒜 h + q)) := by
  have hU := (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have h1 : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).U fun v => kcen X 𝒜 h + v := (isScSmooth_const_of_mem_smooth hU.isScDomain kcen_mem_smooth).add hU.isScDomain (isScSmooth_id hU.isScDomain)
  have h2 := ScFibMap.comp hU 𝓜.relOpen (IsScSmooth.comp hU.isScDomain r.isScDomain r.isScSmooth h1 fun v hv => hv) (fun v hv => 𝓜.mem_U (hrO (r.apply_mem_retract hv))) 𝓜.scFibMap_gam (ScFibMap.const hU (ScOperator.id _))
  exact h2.congr hU fun _ _ => ContinuousLinearMap.ext fun _ => rfl

/-- `D(f - s_p)(p) = Df(p) - Ds_p(p)`. -/
theorem dShift_eq (hrO : r.retract ⊆ O) (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U fun q => f (kcen X 𝒜 h + q)) {v : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).U)
    (hs : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth) :
    dShift f r 𝓜 v = dF f (trRetr r kcen_mem_smooth kcen_add_mem).U v - scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U (𝓜.shiftSec r (kcen X 𝒜 h) (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) v := by
  have hU := (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen.isScDomain
  have hp := (𝓜.isScPlus_shiftSec r kcen_mem_smooth kcen_add_mem hrO hs).isScSmooth hU
  have d1 := (hf.isSc1.isSc1With_scDeriv).hasFDerivWithinAt v hv
  have d2 := (hp.isSc1.isSc1With_scDeriv).hasFDerivWithinAt v hv
  have d3 := ((hf.sub hU hp).isSc1.isSc1With_scDeriv).hasFDerivWithinAt v hv
  have h1 := (hU.uniqueDiffWithinAt 1 v hv).eq d3 (d1.sub d2)
  exact ContinuousLinearMap.ext fun w => congrFun (((KSrc X 𝒜 h).denseRange_inclK 0 1).equalizer (dShift f r 𝓜 v).continuous (dF f (trRetr r kcen_mem_smooth kcen_add_mem).U v - scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U (𝓜.shiftSec r (kcen X 𝒜 h) (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) v).continuous (funext fun x => DFunLike.congr_fun h1 x)) w

variable (r) in
/-- The domain of the retraction in the coordinates centred at `c`. -/
abbrev trU : Set ((KSrc X 𝒜 h) 0) := (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).U

set_option maxHeartbeats 2000000 in
/-- **The path to `D(f - s_p)(p)`** for smooth points `p = c + v_i` with positive gluing parameters, which converge to the building `c` in the level `2`. `T` is the operator `D(f - s_c)(c)` and `𝒮` any stabilization which is good at `T`; `f(c)` need not vanish. -/
theorem BuildingNecks.eventually_path_sub [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU r)) (hrO : r.retract ⊆ O) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ (trU r))
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU r) fun q => f (kcen X 𝒜 h + q))
    {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = dShift f r 𝓜 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU r)) :
    ∀ᶠ i in l, GoodPath T (𝔅.mdlOp T ((KSrc X 𝒜 h).incl 1 (v i))).1 (dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i))) 𝒮 h𝒮 := by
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
  have key := ends_fill_near_sub (isNeckModel_choice 𝔅.S) h4 (𝔅.necks.comp t2) (fun j => (𝔅.len j).comp t2) 𝔅.ends hK hT' (𝔅.near.comp t2) (fun w => tendsto_scDeriv_apply hf.isSc1 x0 t1 tU w) c1 c2 𝒮 h𝒮
  filter_upwards [key, ei, tU, hvs] with i a b d e
  have fsi : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i))) ∈ F₀.smooth := hf.mem_smooth d e
  have : dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i)) = dF f (trU r) ((KSrc X 𝒜 h).incl 1 (v i)) - scDeriv (E := KSrc X 𝒜 h) (F := F₀) (trU r) (fun q => 𝓜.gam (r (kcen X 𝒜 h + q)) (F₀.toBase 2 (η i))) ((KSrc X 𝒜 h).incl 1 (v i)) := by
    rw [dShift_eq 𝓜 hrO hf d fsi, b]; rfl
  rw [this]; exact a

/-- **The gluing map `M` at a point where the section does not vanish**, with the total gluing maps of the filler for `f - s_p`: `(d.totA w).1 = d.p w`, `(d.totA w).2 = w - d.p w`. -/
theorem BuildingNecks.eventually_pathNear_sub [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU r)) (hrO : r.retract ⊆ O) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU r)
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU r) fun q => f (kcen X 𝒜 h + q))
    {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = dShift f r 𝓜 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU r)) :
    ∀ᶠ i in l, ∀ d : FillData (dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i))), ∃ (hF : (dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i))).IsFredholm) (M : PathNear d.totA d.totG T (SFT.Orientation.prodOp (d.resOp hF) d.isoOp))
      (h' : 𝒮.Good ⟨dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i)), hF⟩), (M.path 0).1 = (𝔅.mdlOp T ((KSrc X 𝒜 h).incl 1 (v i))).1 ∧ (M.path 1).1 = dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i)) ∧
        ∀ o : Or T, M.map o = sumRay (d.orn hF (Stab.move h𝒮 h' o)) (unitOr d.isIso_isoOp) :=
  (𝔅.eventually_path_sub 𝓜 hrO h0 hf hT 𝒮 h𝒮 hv hvs hvr).mono fun _ hi d => hi.exists_pathNear d

end SFT.Filler
