import SFT.Orientation.BuildingStab
import SFT.Orientation.AlongPath

/-!
# The path of operators at the points near a building

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7 and §6.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4.

Let `c` be a building and `p = c + v` a smooth point near it with positive gluing parameters.

* `BuildingNecks.path`: the path from the operator with the necks of the models to an operator `S₁`, by a formula in the operators of the necks at `p`.
* **`BuildingNecks.eventually_goodAlong`**: for every stabilization which is good at `D(f - s_c)(c)`, the transport along this path to `D(f - s_p)(p)` is the one through the stabilized operators, for `p` near `c`.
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

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {O : Set ((KSrc X 𝒜 h) 0)}

variable {r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)} (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O)

/-- **The path at the point `c + v`** from the operator with the necks of the models to `S₁`. -/
def BuildingNecks.path {U : Set ((KSrc X 𝒜 h) 0)} [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f U) (T : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (v : (KSrc X 𝒜 h) 1) (S₁ : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (t : ℝ) :
    (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 :=
  fillPath (mdD fun j => (𝔅.S j).T) (mdN 𝔅.S) (fun j => secJ 𝔅.Φ ∘L (𝔅.T₁ j).pairE (𝔅.T₂ j)) (fun j => (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L (𝔅.T₁ j).pairF (𝔅.T₂ j)) (fun j => (𝔅.T₁ j).pairR (𝔅.T₂ j) ∘L secRest X 𝒜 h)
    (fun j => (𝔅.Q₁ j).pairQ (𝔅.Q₂ j) ∘L ((frI 𝒜 h).symm : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)) T (lenK 𝔅.S v) (ordK 𝔅.S 𝔅.M v) (chgK 𝔅.S 𝔅.M v) S₁ t

theorem BuildingNecks.continuous_path {U : Set ((KSrc X 𝒜 h) 0)} [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f U) (T : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (v : (KSrc X 𝒜 h) 1) (S₁ : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) :
    Continuous (𝔅.path T v S₁) := continuous_fillPath _ _ _ _ _

theorem BuildingNecks.path_one {U : Set ((KSrc X 𝒜 h) 0)} [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f U) (T : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (v : (KSrc X 𝒜 h) 1) (S₁ : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) :
    𝔅.path T v S₁ 1 = S₁ := fillPath_one _ _ _ _ _

/-- The paths for `(T, S₁)` and `(T - K, S₁ - κ)` differ by `(1 - t) K + t κ`. -/
theorem BuildingNecks.path_sub {U : Set ((KSrc X 𝒜 h) 0)} [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f U) (T K : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (v : (KSrc X 𝒜 h) 1) (S₁ κ : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (t : ℝ) :
    𝔅.path (T - K) v (S₁ - κ) t = 𝔅.path T v S₁ t - ((1 - t) • K + t • κ) := fillPath_sub _ _ _ _ _ _ _ _

set_option maxHeartbeats 2000000 in
/-- **The transport along the path to `D(f - s_p)(p)`** for smooth points `p = c + v_i` with positive gluing parameters, which converge to the building `c` in the level `2`. `T` is the operator `D(f - s_c)(c)`; the path does not depend on the stabilization `𝒮`, which is any one that is good at `T`. -/
theorem BuildingNecks.eventually_goodAlong [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU r)) (hrO : r.retract ⊆ O) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ (trU r))
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU r) fun q => f (kcen X 𝒜 h + q))
    {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = dShift f r 𝓜 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU r)) :
    ∀ᶠ i in l, ∃ hF : ∀ t : unitInterval, (𝔅.path T.1 ((KSrc X 𝒜 h).incl 1 (v i)) (dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i))) t).IsFredholm, GoodAlong T (toPath _ (𝔅.continuous_path _ _ _) hF) 𝒮 h𝒮 := by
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
  have key := FillNecks.eventually_goodAlong_sub (isNeckModel_choice 𝔅.S) h4 (𝔅.necks.comp t2) (fun j => (𝔅.len j).comp t2) 𝔅.ends hK hT' (𝔅.near.comp t2) (fun w => tendsto_scDeriv_apply hf.isSc1 x0 t1 tU w) c1 c2 𝒮 h𝒮
  filter_upwards [key, ei, tU, hvs] with i a b d e
  have fsi : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i))) ∈ F₀.smooth := hf.mem_smooth d e
  have : dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i)) = dF f (trU r) ((KSrc X 𝒜 h).incl 1 (v i)) - scDeriv (E := KSrc X 𝒜 h) (F := F₀) (trU r) (fun q => 𝓜.gam (r (kcen X 𝒜 h + q)) (F₀.toBase 2 (η i))) ((KSrc X 𝒜 h).incl 1 (v i)) := by
    rw [dShift_eq 𝓜 hrO hf d fsi, b]; rfl
  exact a.2 _ this

end SFT.Filler
