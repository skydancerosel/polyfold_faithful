import SFT.Building.TransitionPunctures
import SFT.Building.TransitionIface
import SFT.Building.CRUnglued
import SFT.Building.FormPatching
import SFT.Building.PairReading
import SFT.Building.EmbeddingChange

/-!
# Assembly of a map from its values off the discs and its coordinates on the discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.1: the last step in the proof that the transition maps are sc-smooth.

* `scAt_chart`: an sc-smooth family near a point of the surface, in a smooth coordinate.
* `IsAssembled`: an element `V` of the space of maps over a building has given values `u` off the discs, given parameters `P` and given coordinates on the discs of the interface pairs, of the nodal pairs and
  of the free punctures.
* **`exists_assembled`**: if the values are sc-smooth near all points off the discs and the parameters and the coordinates on the discs are sc-smooth, and if the values agree on the discs away from the centres,
  there is an sc-smooth family of such elements.
* **`IsAssembled.glueAt_eq`**: the glued map of an assembled element.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

local notation "S¹" => AddCircle (1 : ℝ)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

private instance finrankE2a : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩
private instance finrankCCa : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

/-! ## 1. Families near a point of the surface -/

section Local

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {X : ScBanach} {x₀ : X 0}

/-- A family which is sc-smooth near a point, in a smooth coordinate. -/
theorem scAt_chart {φ : OpenPartialHomeomorph S ℂ} (h1 : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ y) (h2 : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z)
    {F : X 0 → S → V} {z : ℂ} (hz : z ∈ φ.target) (hF : SurfScAt (A := E2) (E := V) w w0 wmono F x₀ (φ.symm z)) : ScAt w w0 wmono (fun x z => F x (φ.symm z)) x₀ z := by
  refine surfScAt_iff_scAt.1 (hF.comp (A₁ := ℂ) (S₁ := ℂ) isOpen_univ (mem_univ x₀) (θ := fun _ => (0 : ℝ)) (isScSmooth_const_val (isScDomain_univ _) (0 : ℝ))
    (G := fun q : ℝ × ℂ => φ.symm q.2) (Φ := fun q => q.2) ?_ rfl ?_ (Eventually.of_forall fun _ => contMDiffAt_snd))
  · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), z)).eventually (φ.open_target.mem_nhds hz)] with q hq
    exact ContMDiffAt.comp (g := φ.symm) q (h2 _ hq) contMDiffAt_snd
  · have h3 := (h1 _ (φ.map_target hz)).mdifferentiableAt (by simp)
    have h4 := (h2 _ hz).mdifferentiableAt (by simp)
    have h5 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ φ.symm) z = ContinuousLinearMap.id ℝ ℂ := by
      rw [Filter.EventuallyEq.mfderiv_eq (f := id) (by filter_upwards [φ.open_target.mem_nhds hz] with y hy using φ.right_inv hy)]
      exact mfderiv_id
    rw [mfderiv_comp z h3 h4] at h5
    exact Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm z)) fun v => DFunLike.congr_fun h5 v

theorem eventually_continuousAt_of_surfScAt {F : X 0 → S → V} {y₀ : S} (hF : SurfScAt (A := E2) (E := V) w w0 wmono F x₀ y₀) :
    ∀ᶠ q : X 0 × S in 𝓝 (x₀, y₀), ContinuousAt (F q.1) q.2 := by
  obtain ⟨M, ρ, hx, h⟩ := surfScAt_vec.1 hF
  have h1 : ∀ᶠ y in 𝓝 y₀, y ∈ (extChartAt 𝓘(ℝ, E2) y₀).source := extChartAt_source_mem_nhds y₀
  have h2 := (contMDiffAt_toPlane (A := E2) y₀).mono fun y hy => hy.continuousAt
  have h3 : ∀ᶠ y in 𝓝 y₀, toPlane (A := E2) y₀ y ∈ ball (toPlane (A := E2) y₀ y₀) ρ := (continuousAt_toPlane (A := E2) y₀).eventually (ball_mem_nhds _ h.pos)
  filter_upwards [prod_mem_nhds (h.isOpen.mem_nhds hx) (inter_mem h1.eventually_nhds (inter_mem h2 h3))] with q hq
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  have h5 := ((h.continuousOn_joint.2.1 q.1 hq1).continuousOn).continuousAt (isOpen_ball.mem_nhds hq4)
  refine (ContinuousAt.comp (f := toPlane (A := E2) y₀) h5 hq3).congr ?_
  filter_upwards [hq2] with y hy
  exact congrArg (F q.1) (ofPlane_toPlane hy)

end Local

/-- An element of `H^{3,δ}` of the two half-cylinders is determined by its values for `s > 0`. -/
theorem val_ext_of_pos {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {h h' : (orbitSc N δ h0 hmono) 0} (h1 : ∀ p : ℝ × ℝ, 0 < p.1 → valP h (upP p) = valP h' (upP p))
    (h2 : ∀ p : ℝ × ℝ, 0 < p.1 → valN h (dnP p) = valN h' (dnP p)) : h = h' := by
  have cP : ∀ h : (orbitSc N δ h0 hmono) 0, Continuous (valP h) := fun h => continuous_ofCrd.comp (continuous_pi fun i => continuous_restrC _ _ _)
  have cN : ∀ h : (orbitSc N δ h0 hmono) 0, Continuous (valN h) := fun h => continuous_ofCrd.comp (continuous_pi fun i => continuous_restrC _ _ _)
  have cu : ∀ t : ℝ, Continuous fun s : ℝ => upP (s, t) := fun t => (Continuous.subtype_mk (by fun_prop) _).prodMk (by dsimp only; exact continuous_const)
  have cd : ∀ t : ℝ, Continuous fun s : ℝ => dnP (s, t) := fun t => (Continuous.subtype_mk (by fun_prop) _).prodMk (by dsimp only; exact continuous_const)
  refine val_ext (funext fun y => ?_) (funext fun y => ?_)
  · obtain ⟨p, hp, rfl, -⟩ := exists_upP y
    rcases hp.lt_or_eq with hp | hp
    · exact h1 p hp
    · obtain ⟨s, t⟩ := p
      obtain rfl : 0 = s := hp
      exact tendsto_nhds_unique_of_eventuallyEq ((((cP h).comp (cu t)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ((((cP h').comp (cu t)).tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun s hs => h1 (s, t) hs)
  · obtain ⟨p, hp, rfl, -⟩ := exists_dnP y
    rcases hp.lt_or_eq with hp | hp
    · exact h2 p hp
    · obtain ⟨s, t⟩ := p
      obtain rfl : 0 = s := hp
      exact tendsto_nhds_unique_of_eventuallyEq ((((cN h).comp (cd t)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ((((cN h').comp (cd t)).tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun s hs => h2 (s, t) hs)

/-! ## 2. The assembled map -/

section Assembly

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- **The map with the parameters `P`** which is `u` off the discs, and which on the discs is `β(s) (q + h) + (1 - β(s)) u`, `q` the standard map with the parameters `P` or a constant,
`h` a given remainder. -/
structure IsAssembled (V : (ZSp δ hB N) 0) (u : (NodedSurface.sigma Y).S → Tgt N) (P : NPar B) (hi : ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0)
    (hn : FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0) (hf : ∀ z : FreePunct B, (frSc N δ B z.1) 0) : Prop where
  par : ZSp.par V = P
  off : ∀ y ∉ deep 𝔅 hB 0, mapOf δ 𝔅 L hB V y = u y
  low : ∀ z : IfacePair B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) =
    β₀ p.1 • ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (P.1 z) (hi z) p + (1 - β₀ p.1) • u ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p)
  up : ∀ z : IfacePair B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) =
    β₀ p.1 • ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (P.1 z) (hi z) p + (1 - β₀ p.1) • u ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p)
  ndL : ∀ e : FloorNode B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) =
    β₀ p.1 • nodeX (hn e).1 (hn e).2 p + (1 - β₀ p.1) • u ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p)
  ndR : ∀ e : FloorNode B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) =
    β₀ p.1 • nodeY (hn e).1 (hn e).2 p + (1 - β₀ p.1) • u ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p)
  node : ∀ e : FloorNode B, mapOf δ 𝔅 L hB V (nodeL e) = (hn e).1
  free : ∀ z : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) =
    β₀ p.1 • (frStd L z.1 (P.2 z) p + halfP (hf z) (upP p)) + (1 - β₀ p.1) • u ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p)

/-- **The assembly is sc-smooth.** Let `v_x` be a family of maps which is sc-smooth near every point of `S` with `s < 2` on the discs, let `P(x)` be sc-smooth parameters and
`hi(x)`, `hn(x)`, `hf(x)` sc-smooth remainders at the interface pairs, the nodal pairs and the free punctures. Then near `x₀` the assembled maps depend sc-smoothly on `x`. -/
theorem exists_assembled {Z : ScBanach} {x₀ : Z 0} {O : Set (Z 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O) {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {v : Z 0 → (NodedSurface.sigma Y).S → Tgt N}
    (hv : ∀ y ∉ (endSystem δ hB).pts, y ∉ deep 𝔅 hB 2 → SurfScAt (A := E2) (E := Tgt N) w w0 wmono v x₀ y) {P : Z 0 → NPar B} (hP : haveI := hB.fintypeFree; IsScSmooth (E := Z) (F := ScBanach.const (NPar B)) O P)
    {hi : ∀ z : IfacePair B, Z 0 → (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0} (hhi : ∀ z, IsScSmooth O (hi z))
    {hn : FloorNode B → Z 0 → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0} (hhn : ∀ e, IsScSmooth O (hn e))
    {hf : ∀ z : FreePunct B, Z 0 → (frSc N δ B z.1) 0} (hhf : ∀ z, IsScSmooth O (hf z)) :
    ∃ O₁ : Set (Z 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ V : Z 0 → (ZSp δ hB N) 0, IsScSmooth O₁ V ∧
      ∀ x ∈ O₁, IsAssembled 𝔅 L hB (V x) (v x) (P x) (fun z => hi z x) (fun e => hn e x) (fun z => hf z x) := by
  classical
  let _ := hB.fintypeFree
  set W := endSystem δ hB with hW
  let χ : (NodedSurface.sigma Y).S → ℝ := fun y => 1 - ptsCut 𝔅 hB 0 y
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_const.sub (contMDiff_ptsCut 𝔅 hB le_rfl)
  have hχ1 : ∀ y ∈ deep 𝔅 hB (0 + 1), χ y = 0 := fun y hy => by simp only [χ, ptsCut_deep 𝔅 hB le_rfl hy, sub_self]
  -- near the points and the parts `s ≥ 2` of the discs the cut-off is `0`
  have near : ∀ y, y ∈ W.pts ∨ y ∈ deep 𝔅 hB 2 → ∀ᶠ y' in 𝓝 y, χ y' = 0 := by
    rintro y (hy | hy)
    · filter_upwards [deep_mem_nhds 𝔅 hB (s₀ := 0 + 1) hy] with y' hy' using hχ1 y' hy'
    · obtain ⟨x, hx, z, hz, rfl⟩ := mem_iUnion₂.1 hy
      have hx := W.finite_pts.mem_toFinset.1 hx
      have hd := 𝔅.isDisk hB hx
      have hlt : Real.exp (-2 * Real.pi * 2) < Real.exp (-2 * Real.pi * (0 + 1)) := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      have hz' : ‖z‖ < Real.exp (-2 * Real.pi * (0 + 1)) := (mem_closedBall_zero_iff.1 hz).trans_lt hlt
      have hzt : z ∈ (𝔅.chart x).target := hd.target (mem_closedBall_zero_iff.2 (hz'.le.trans (Necks.exp_le_one (by norm_num))))
      have h1 : (𝔅.chart x) ⁻¹' ball 0 (Real.exp (-2 * Real.pi * (0 + 1))) ∈ 𝓝 ((𝔅.chart x).symm z) :=
        ((𝔅.chart x).continuousAt ((𝔅.chart x).map_target hzt)).preimage_mem_nhds (by rw [(𝔅.chart x).right_inv hzt]; exact isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz'))
      filter_upwards [h1, (𝔅.chart x).open_source.mem_nhds ((𝔅.chart x).map_target hzt)] with y hy hys
      exact hχ1 y (mem_iUnion₂.2 ⟨x, W.finite_pts.mem_toFinset.2 hx, _, ball_subset_closedBall hy, (𝔅.chart x).left_inv hys⟩)
  have hpt : ∀ y ∈ W.pts, χ y = 0 := fun y hy => (near y (Or.inl hy)).self_of_nhds
  have cut : ∀ y ∉ W.pts, SurfScAt (A := E2) (E := Tgt N) w w0 wmono (fun x y => χ y • v x y) x₀ y := fun y hy => by
    by_cases h : y ∈ deep 𝔅 hB 2
    · refine SurfScAt.congr (surfScAt_const (P := ℝ) (Φ := fun _ : ℝ × (NodedSurface.sigma Y).S => (0 : Tgt N)) hO hx₀ (θ := fun _ => 0) (isScSmooth_const_val (isScDomain_open hO) (0 : ℝ))
        (Eventually.of_forall fun _ => contMDiffAt_const)) ?_
      filter_upwards [(continuous_snd.tendsto (x₀, y)).eventually (near y (Or.inr h))] with q hq
      rw [hq, zero_smul]
    · refine (hv y hy h).smooth hO hx₀ (P := ℝ) (θ := fun _ => 0) (isScSmooth_const_val (isScDomain_open hO) (0 : ℝ)) (Φ := fun q : (ℝ × (NodedSurface.sigma Y).S) × Tgt N => χ q.1.2 • q.2)
        (Eventually.of_forall fun q => ?_)
      exact ((hχ.contMDiffAt).comp q (contMDiffAt_snd.comp q contMDiffAt_fst)).smul contMDiffAt_snd
  obtain ⟨O₁, hO₁, hx₁, hs, R, hR, hRv⟩ := W.exists_isScSmooth_of_local (F := ℝ × RN N) (ℓ := 3) (by norm_num) (δ := w) (h0 := w0) (hmono := wmono) (f := fun x y => χ y • v x y) hO hx₀
    (fun c φ hφ z hz hp => ScAt.scFormAt (scAt_chart hφ.smooth hφ.smooth_symm hz (cut _ hp))) (fun y hy => eventually_continuousAt_of_surfScAt (cut y hy))
    (fun x _ y hy => by simp only [hpt y ((mem_pts_iff hB).2 (Or.inl hy)), zero_smul])
    (fun x _ y y' hy => by
      have h1 : y ∈ W.pts := (mem_pts_iff hB).2 (Or.inr ⟨_, hy.1, Sym2.mem_mk_left _ _⟩)
      have h2 : y' ∈ W.pts := (mem_pts_iff hB).2 (Or.inr ⟨_, hy.1, Sym2.mem_mk_right _ _⟩)
      simp only [hpt y h1, hpt y' h2, zero_smul])
    (fun z hz => by simp only [hpt z hz, zero_smul]; exact isScSmooth_const_val (isScDomain_open hO) (0 : ℝ × RN N))
    (fun z hz => ⟨𝔅.chart z, 1, fun _ _ => 0, 𝔅.isDisk hB hz, zero_le_one, isScCyl_zero (by norm_num) (isScDomain_open hO), fun x _ => ⟨⟨continuous_const, fun _ _ => rfl⟩, fun p hp => by
      have h1 : χ ((NodedSurface.sigma Y).polar (𝔅.chart z) p) = 0 := by
        simp only [χ, ptsCut_polar 𝔅 hB le_rfl hz (zero_le_one.trans hp), sub_zero, Real.smoothTransition.one_of_one_le hp, sub_self]
      simp only [hpt z hz, h1, zero_smul, sub_self]⟩⟩)
  have hd := isScDomain_open (X := Z) hO₁
  let V : Z 0 → (ZSp δ hB N) 0 := fun x => ZSp.mk (P x) (R x + ∑ z, extIf 𝔅 hB L z 0 (hi z x) + ∑ e, extNd N 𝔅 hB e 0 (hn e x) + ∑ z, extFr 𝔅 hB z 0 (hf z x))
  have hV : ∀ x ∈ O₁, ∀ y, mapOf δ 𝔅 L hB (V x) y = χ y • v x y + ∑ z, W.ev (ℝ × RN N) (by norm_num) 0 y (extIf 𝔅 hB L z 0 (hi z x)) +
      ∑ e, W.ev (ℝ × RN N) (by norm_num) 0 y (extNd N 𝔅 hB e 0 (hn e x)) + ∑ z, W.ev (ℝ × RN N) (by norm_num) 0 y (extFr 𝔅 hB z 0 (hf z x)) + stdMap 𝔅 L (P x) y := fun x hx y => by
    rw [mapOf_eq, ZSp.par_mk, ZSp.rest_mk, map_add, map_add, map_add, map_sum, map_sum, map_sum, hRv x hx y]
  have hVs : IsScSmooth (E := Z) (F := ZSp δ hB N) O₁ V := by
    refine IsScSmooth.scPair hd (IsScSmooth.of_subset hd hs hP) (((hR.add hd (IsScSmooth.finsetSum hd _ fun z _ => ?_)).add hd (IsScSmooth.finsetSum hd _ fun e _ => ?_)).add hd
      (IsScSmooth.finsetSum hd _ fun z _ => ?_))
    · exact IsScSmooth.comp hd (isScDomain_univ _) ((extIf 𝔅 hB L z).isScSmooth (isScDomain_univ _)) (IsScSmooth.of_subset hd hs (hhi z)) (mapsTo_univ _ _)
    · exact IsScSmooth.comp hd (isScDomain_univ _) ((extNd N 𝔅 hB e).isScSmooth (isScDomain_univ _)) (IsScSmooth.of_subset hd hs (hhn e)) (mapsTo_univ _ _)
    · exact IsScSmooth.comp hd (isScDomain_univ _) ((extFr 𝔅 hB z).isScSmooth (isScDomain_univ _)) (IsScSmooth.of_subset hd hs (hhf z)) (mapsTo_univ _ _)
  refine ⟨O₁, hO₁, hx₁, hs, V, hVs, fun x hx => ?_⟩
  have hV := hV x hx
  -- the terms on the discs
  have dj : ∀ {a b y : (NodedSurface.sigma Y).S}, a ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts → b ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts → a ≠ b → y ∈ 𝔅.disc a → y ∉ 𝔅.disc b :=
    fun ha hb h hy hy' => Set.disjoint_left.1 (𝔅.disjoint_disc ha hb h) hy hy'
  have fp : ∀ z : FreePunct B, z.1 ∈ B.punct := fun z => PEnd.pt_mem (.inr (.inr z))
  have fpq : ∀ (z : FreePunct B) q, z.1 ≠ pairPt (B := B) q := by
    rintro z ⟨z' | e, _ | _⟩ h
    · exact absurd (PEnd.pt_injective hB (a₁ := .inr (.inr z)) (a₂ := .inl z') h) (by simp)
    · exact absurd (PEnd.pt_injective hB (a₁ := .inr (.inr z)) (a₂ := .inr (.inl z')) h) (by simp)
    · exact nodeL_notMem e (Eq.mp (congrArg (· ∈ B.punct) h) (fp z))
    · exact nodeR_notMem e (Eq.mp (congrArg (· ∈ B.punct) h) (fp z))
  have f0 : ∀ q, ∀ y ∈ 𝔅.disc (pairPt (B := B) q), ∑ z, W.ev (ℝ × RN N) (by norm_num) 0 y (extFr 𝔅 hB z 0 (hf z x)) = 0 := fun q y hy =>
    Finset.sum_eq_zero fun z _ => (extFr_spec _).2 y (dj (pairPt_mem q) (Or.inl (fp z)) (fpq z q).symm hy)
  have cχ : ∀ a ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ p : ℝ × ℝ, 0 ≤ p.1 → χ ((NodedSurface.sigma Y).polar (𝔅.chart a) p) = 1 - β₀ p.1 := fun a ha p hp => by
    simp only [χ, ptsCut_polar 𝔅 hB le_rfl ((mem_pts_iff hB).2 ha) hp, sub_zero]
  have iI : ∀ (z : IfacePair B) (b : Bool), ∀ y ∈ 𝔅.disc (pairPt (.inl z, b)), mapOf δ 𝔅 L hB (V x) y = χ y • v x y + W.ev (ℝ × RN N) (by norm_num) 0 y (extIf 𝔅 hB L z 0 (hi z x)) + stdMap 𝔅 L (P x) y :=
    fun z b y hy => by
      rw [hV, f0 _ y hy, Finset.sum_eq_single z, Finset.sum_eq_zero (fun e _ => ev_extNd_of_mem hy (by simp) _), add_zero, add_zero]
      · exact fun z' _ hz' => ev_extIf_of_mem hy (fun h => hz' (Sum.inl_injective h).symm) _
      · exact fun h => absurd (Finset.mem_univ _) h
  have iN : ∀ (e : FloorNode B) (b : Bool), ∀ y ∈ 𝔅.disc (pairPt (.inr e, b)), mapOf δ 𝔅 L hB (V x) y = χ y • v x y + W.ev (ℝ × RN N) (by norm_num) 0 y (extNd N 𝔅 hB e 0 (hn e x)) :=
    fun e b y hy => by
      have hs : stdMap 𝔅 L (P x) y = 0 := stdMap_of_notMem _ fun z hz => dj (pairPt_mem (.inr e, b)) (Or.inl hz) (fun h => by
        subst h
        cases b
        · exact nodeL_notMem e hz
        · exact nodeR_notMem e hz) hy
      rw [hV, hs, f0 _ y hy, Finset.sum_eq_single e, Finset.sum_eq_zero (fun z _ => ev_extIf_of_mem hy (by simp) _), add_zero, add_zero, add_zero]
      · exact fun e' _ he' => ev_extNd_of_mem hy (fun h => he' (Sum.inr_injective h).symm) _
      · exact fun h => absurd (Finset.mem_univ _) h
  have eo : ∀ z : IfacePair B, perOf B z.1.2 = perOf B z.1.1 ∧ covOf B z.1.2 = covOf B z.1.1 ∧ L.γ z.1.2 = L.γ z.1.1 := fun z =>
    ⟨by rw [perOf, perOf, hB.orbit_iface _ _ z.2], by rw [covOf, covOf, hB.orbit_iface _ _ z.2], (L.iface _ _ z.2).symm⟩
  have s1 : ∀ (z : IfacePair B) (p : ℝ × ℝ), 0 ≤ p.1 → stdMap 𝔅 L (P x) ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) =
      β₀ p.1 • stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (ifaceOrb δ L hB z).T (ifaceOrb δ L hB z).k ((P x).1 z).1 ((P x).1 z).2.2.1 p := fun z p hp =>
    (stdMap_polar hB (P x) (.inl z) hp).trans (congrArg (β₀ p.1 • ·) (stdVal_pos _ _ _ _ _ _))
  have s2 : ∀ (z : IfacePair B) (p : ℝ × ℝ), 0 ≤ p.1 → stdMap 𝔅 L (P x) ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) =
      β₀ p.1 • stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-(ifaceOrb δ L hB z).T) (-((ifaceOrb δ L hB z).k : ℤ)) ((P x).1 z).2.1 (((P x).1 z).2.2.1 + (ifaceOrb δ L hB z).k * ((P x).1 z).2.2.2) p := fun z p hp => by
    refine (stdMap_polar hB (P x) (.inr (.inl z)) hp).trans (congrArg (β₀ p.1 • ·) ((stdVal_neg _ _ _ _ _ _).trans ?_))
    simp only [PEnd.pt, (eo z).1, (eo z).2.1, (eo z).2.2, PEnd.cst, PEnd.phase]; rfl
  have s3 : ∀ (z : FreePunct B) (p : ℝ × ℝ), 0 ≤ p.1 → stdMap 𝔅 L (P x) ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) = β₀ p.1 • frStd L z.1 ((P x).2 z) p := fun z p hp =>
    (stdMap_polar hB (P x) (.inr (.inr z)) hp).trans (congrArg (β₀ p.1 • ·) (frStd_eq L z ((P x).2 z) p))
  refine ⟨ZSp.par_mk _ _, fun y hy => ?_, fun z p hp => ?_, fun z p hp => ?_, fun e p hp => ?_, fun e p hp => ?_, fun e => ?_, fun z p hp => ?_⟩
  · have hno : ∀ a ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ 𝔅.disc a := fun a ha h => hy (mem_iUnion₂.2 ⟨a, W.finite_pts.mem_toFinset.2 ((mem_pts_iff hB).2 ha), by
      rwa [mul_zero, Real.exp_zero]⟩)
    rw [hV, Finset.sum_eq_zero (fun z _ => (extIf_spec _).2 y (hno _ (pairPt_mem (.inl z, false))) (hno _ (pairPt_mem (.inl z, true)))),
      Finset.sum_eq_zero (fun e _ => (extNd_spec _).2.2.2 y (hno _ (pairPt_mem (.inr e, false))) (hno _ (pairPt_mem (.inr e, true)))),
      Finset.sum_eq_zero (fun z _ => (extFr_spec _).2 y (hno _ (Or.inl (fp z)))), stdMap_of_notMem _ fun z hz => hno z (Or.inl hz)]
    simp only [χ, ptsCut_of_notMem 𝔅 hB hy, sub_zero, one_smul, add_zero]
  · refine (iI z false ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) (polar_mem_disc (𝔅.chart z.1.1) hp)).trans ?_
    rw [show χ ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) = 1 - β₀ p.1 from cχ _ (pairPt_mem (.inl z, false)) p hp, ((extIf_spec (hi z x)).1 p hp).1, s1 z p hp, ifX, smul_add]
    exact (add_assoc _ _ _).trans ((add_comm _ _).trans (congrArg (· + _) (add_comm _ _)))
  · refine (iI z true ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) (polar_mem_disc (𝔅.chart z.1.2) hp)).trans ?_
    rw [show χ ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) = 1 - β₀ p.1 from cχ _ (pairPt_mem (.inl z, true)) p hp, ((extIf_spec (hi z x)).1 p hp).2, s2 z p hp, ifY, smul_add]
    exact (add_assoc _ _ _).trans ((add_comm _ _).trans (congrArg (· + _) (add_comm _ _)))
  · refine (iN e false ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) (polar_mem_disc (𝔅.chart (nodeL e)) hp)).trans ?_
    rw [show χ ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) = 1 - β₀ p.1 from cχ _ (pairPt_mem (.inr e, false)) p hp, ((extNd_spec (hn e x)).1 p hp).1]
    exact add_comm _ _
  · refine (iN e true ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) (polar_mem_disc (𝔅.chart (nodeR e)) hp)).trans ?_
    rw [show χ ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) = 1 - β₀ p.1 from cχ _ (pairPt_mem (.inr e, true)) p hp, ((extNd_spec (hn e x)).1 p hp).2]
    exact add_comm _ _
  · refine (iN e false (nodeL e) (𝔅.mem_disc (pairPt_mem (.inr e, false)))).trans ?_
    rw [show χ (nodeL e) = 0 from hpt _ ((mem_pts_iff hB).2 (pairPt_mem (.inr e, false))), zero_smul, zero_add]
    exact (extNd_spec (hn e x)).2.1
  · have hy := polar_mem_disc (X := NodedSurface.sigma Y) (𝔅.chart z.1) hp
    rw [hV, cχ _ (Or.inl (fp z)) p hp, Finset.sum_eq_zero (fun z' _ => (extIf_spec _).2 _ (dj (Or.inl (fp z)) (pairPt_mem (.inl z', false)) (fpq z (.inl z', false)) hy) (dj (Or.inl (fp z)) (pairPt_mem (.inl z', true)) (fpq z (.inl z', true)) hy)),
      Finset.sum_eq_zero (fun e _ => (extNd_spec _).2.2.2 _ (dj (Or.inl (fp z)) (pairPt_mem (.inr e, false)) (fpq z (.inr e, false)) hy) (dj (Or.inl (fp z)) (pairPt_mem (.inr e, true)) (fpq z (.inr e, true)) hy)),
      Finset.sum_eq_single z, (extFr_spec (hf z x)).1 p hp, s3 z p hp, smul_add, add_zero, add_zero]
    · exact (add_assoc _ _ _).trans ((add_comm _ _).trans (congrArg (· + _) (add_comm _ _)))
    · exact fun z' _ hz' => (extFr_spec _).2 _ (dj (Or.inl (fp z)) (Or.inl (fp z')) (fun h => hz' (Subtype.ext h.symm)) hy)
    · exact fun h => absurd (Finset.mem_univ _) h

/-! ## 3. The glued map of the assembled map -/

variable {𝔅 L hB} {V : (ZSp δ hB N) 0} {u : (NodedSurface.sigma Y).S → Tgt N} {P : NPar B} {hi : ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0}
  {hn : FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0} {hf : ∀ z : FreePunct B, (frSc N δ B z.1) 0}

private lemma cut_eq {s : ℝ} {a b : Tgt N} (hab : s ≤ 1 → b = a) : β₀ s • a + (1 - β₀ s) • b = a := by
  rcases le_total s 1 with h | h
  · rw [hab h, ← add_smul, add_sub_cancel, one_smul]
  · rw [Real.smoothTransition.one_of_one_le h, one_smul, sub_self, zero_smul, add_zero]

/-- If `u` has the coordinates `(P, h)` near the boundary of the discs of an interface pair, then the remainder of the assembled map is `h`. -/
theorem IsAssembled.ifaceH_eq (hA : IsAssembled 𝔅 L hB V u P hi hn hf) (z : IfacePair B)
    (h : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ 1 → u ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) = ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (P.1 z) (hi z) p ∧
      u ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) = ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (P.1 z) (hi z) p) : ifaceH 𝔅 L hB z V = hi z := by
  have key : ∀ p : ℝ × ℝ, 0 < p.1 → valP (ifaceH 𝔅 L hB z V) (upP p) = valP (hi z) (upP p) ∧ valN (ifaceH 𝔅 L hB z V) (dnP p) = valN (hi z) (dnP p) := fun p hp => by
    have h1 := hA.low z p hp.le
    have h2 := hA.up z p hp.le
    rw [cut_eq fun h' => (h p hp h').1, mapOf_lower 𝔅 L z V hp.le, hA.par] at h1
    rw [cut_eq fun h' => (h p hp h').2, mapOf_upper 𝔅 L z V hp.le, hA.par] at h2
    exact ⟨add_left_cancel h1, add_left_cancel h2⟩
  exact val_ext_of_pos (fun p hp => (key p hp).1) fun p hp => (key p hp).2

/-- The same at a nodal pair inside a floor. -/
theorem IsAssembled.ndIn_eq (hA : IsAssembled 𝔅 L hB V u P hi hn hf) (e : FloorNode B)
    (h : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ 1 → u ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) = nodeX (hn e).1 (hn e).2 p ∧
      u ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) = nodeY (hn e).1 (hn e).2 p) {x : (GSp δ hB N) 0} (hx : x.2.2 = V) : ndIn 𝔅 L hB e x = hn e := by
  subst hx
  have key : ∀ p : ℝ × ℝ, 0 < p.1 → valP (nodeH 𝔅 L hB (node_mem e) (nodeL_notMem e) x.2.2) (upP p) = valP (hn e).2 (upP p) ∧
      valN (nodeH 𝔅 L hB (node_mem e) (nodeL_notMem e) x.2.2) (dnP p) = valN (hn e).2 (dnP p) := fun p hp => by
    have h1 := hA.ndL e p hp.le
    have h2 := hA.ndR e p hp.le
    rw [cut_eq fun h' => (h p hp h').1, mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) _ hp.le, hA.node] at h1
    rw [cut_eq fun h' => (h p hp h').2, mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) _ hp.le, hA.node] at h2
    exact ⟨add_left_cancel h1, add_left_cancel h2⟩
  exact Prod.ext (hA.node e) (val_ext_of_pos (fun p hp => (key p hp).1) fun p hp => (key p hp).2)

/-- **The glued map of the assembled map is `s_i ∗ u`** on the surface before gluing, if `u` has the given coordinates on the discs. -/
theorem IsAssembled.glueAt_eq {β : ℝ → ℝ} (hβ : IsCutoff β) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hA : IsAssembled 𝔅 L hB x.2.2 u P hi hn hf)
    (hI : ∀ z : IfacePair B, IsIfaceVal β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (P.1 z) (hi z) (fun ζ => u ((𝔅.chart z.1.1).symm ζ)) (fun ζ => u ((𝔅.chart z.1.2).symm ζ)))
    (hN : ∀ e : FloorNode B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (x.2.1 e ≠ 0 → p.1 < glLength (x.2.1 e)) → u ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) = nodeLow β (x.2.1 e) (hn e).1 (hn e).2 p ∧
      u ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) = nodeUp β (x.2.1 e) (hn e).1 (hn e).2 p)
    (hN0 : ∀ e : FloorNode B, x.2.1 e = 0 → u (nodeL e) = (hn e).1 ∧ u (nodeR e) = (hn e).1)
    (hF : ∀ z : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → u ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) = frStd L z.1 (P.2 z) p + halfP (hf z) (upP p)) :
    (∀ z, ifaceH 𝔅 L hB z x.2.2 = hi z) ∧ (∀ e, ndIn 𝔅 L hB e x = hn e) ∧
      ∀ (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct →
        glueAt β 𝔅 L hk x q = tShift (gluedShift x.1 (flo hB q)) (u q) := by
  have hreg : GlueReg x := .of_mem hx
  have hpar : ∀ z, ifPar hB z x.2.2 = P.1 z := fun z => congrFun (congrArg Prod.fst hA.par) z
  have hgl : ∀ z, pairGl x (.inl z) = parGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), P.1 z) := fun z => by rw [← hpar]; rfl
  -- the lengths of the necks
  have hlen : ∀ j, pairGl x j ≠ 0 → 4 < glLength (pairGl x j) := fun j h => Neck.four_lt_glLength h (by rw [pairGl_eq]; exact hreg.lt _)
  have hne : ∀ z, x.1 (ifaceIdx hB z) ≠ 0 → pairGl x (.inl z) ≠ 0 := fun z h h' => h ((orbitGluing_eq_zero_iff (hx.1.2.2 z).1 _).1 h')
  have hne' : ∀ z, pairGl x (.inl z) ≠ 0 → x.1 (ifaceIdx hB z) ≠ 0 := fun z h h' => h (by rw [pairGl, h']; exact orbitGluing_zero _ _ _)
  -- the values for `r_m > 0`
  have low : ∀ z p, 0 ≤ p.1 → (x.1 (ifaceIdx hB z) ≠ 0 → p.1 ≤ glLength (pairGl x (.inl z)) / 2 - 1) →
      u ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) = ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (P.1 z) (hi z) p := fun z p hp h => by
    by_cases h0 : x.1 (ifaceIdx hB z) = 0
    · exact ((hI z).zero h0 p hp).1
    · have h1 := h h0
      have h2 := hlen _ (hne z h0)
      refine ((hI z).neck (lt_of_le_of_ne (hx.2 _) (Ne.symm h0)) p hp (by rw [← hgl]; linarith)).trans ?_
      have b1 : β (p.1 - glLength (pairGl x (.inl z)) / 2) = 1 := hβ.one_of_le _ (by linarith)
      have b2 : β (-(p.1 - glLength (pairGl x (.inl z)) / 2)) = 0 := hβ.zero_of_ge (by linarith)
      rw [ifNeck, ← hgl, b1, b2, one_smul, zero_smul, add_zero]
  have up : ∀ z p, 0 < p.1 → (x.1 (ifaceIdx hB z) ≠ 0 → p.1 ≤ glLength (pairGl x (.inl z)) / 2 - 1) →
      u ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) = ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (P.1 z) (hi z) p := fun z p hp h => by
    by_cases h0 : x.1 (ifaceIdx hB z) = 0
    · exact ((hI z).zero h0 p hp.le).2
    · have h1 := h h0
      have h2 := hlen _ (hne z h0)
      have hr := lt_of_le_of_ne (hx.2 (ifaceIdx hB z)) (Ne.symm h0)
      have h3 := (hI z).rev hr (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2) (by simp only; linarith) (by rw [← hgl]; simp only; linarith)
      have h4 := (hI z).neck hr (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2) (by simp only; linarith) (by rw [← hgl]; simp only; linarith)
      have b1 : β (glLength (pairGl x (.inl z)) - p.1 - glLength (pairGl x (.inl z)) / 2) = 0 := hβ.zero_of_ge (by linarith)
      have b2 : β (-(glLength (pairGl x (.inl z)) - p.1 - glLength (pairGl x (.inl z)) / 2)) = 1 := hβ.one_of_le _ (by linarith)
      rw [h3, ifNeck, ← hgl] at h4
      simp only [b1, b2, one_smul, zero_smul, zero_add, sub_sub_cancel] at h4
      exact tShift_injective _ h4
  have ndl : ∀ e p, 0 ≤ p.1 → (x.2.1 e ≠ 0 → p.1 ≤ glLength (x.2.1 e) / 2 - 1) → u ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) = nodeX (hn e).1 (hn e).2 p ∧
      u ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) = nodeY (hn e).1 (hn e).2 p := fun e p hp h => by
    by_cases h0 : x.2.1 e = 0
    · have h1 := hN e p hp fun h => absurd h0 h
      rwa [nodeLow, nodeUp, if_pos h0, if_pos h0] at h1
    · have h1 := h h0
      have h2 := hlen (.inr e) h0
      rw [show pairGl x (.inr e) = x.2.1 e from rfl] at h2
      have h3 := hN e p hp fun _ => by linarith
      have b1 : β (p.1 - glLength (x.2.1 e) / 2) = 1 := hβ.one_of_le _ (by linarith)
      have b2 : β (-(p.1 - glLength (x.2.1 e) / 2)) = 0 := hβ.zero_of_ge (by linarith)
      have b3 : β (glLength (x.2.1 e) - p.1 - glLength (x.2.1 e) / 2) = 0 := hβ.zero_of_ge (by linarith)
      have b4 : β (-(glLength (x.2.1 e) - p.1 - glLength (x.2.1 e) / 2)) = 1 := hβ.one_of_le _ (by linarith)
      rw [nodeLow, nodeUp, if_neg h0, if_neg h0, nodeZ, nodeZ] at h3
      simpa only [b1, b2, b3, b4, one_smul, zero_smul, zero_add, add_zero, sub_sub_cancel] using h3
  have eH : ∀ z, ifaceH 𝔅 L hB z x.2.2 = hi z := fun z => hA.ifaceH_eq z fun p hp hp' =>
    ⟨low z p hp.le fun h0 => by linarith [hlen _ (hne z h0)], up z p hp fun h0 => by linarith [hlen _ (hne z h0)]⟩
  have eN : ∀ e, ndIn 𝔅 L hB e x = hn e := fun e => hA.ndIn_eq e (fun p hp hp' => ndl e p hp.le fun h0 => by have := hlen (.inr e) h0; change 4 < glLength (x.2.1 e) at this; linarith) rfl
  refine ⟨eH, eN, fun k hk q hq hqp => ?_⟩
  have pp : ∀ {a y : (NodedSurface.sigma Y).S}, a ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts → y ∈ 𝔅.disc a → y ≠ a → ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ y = (NodedSurface.sigma Y).polar (𝔅.chart a) p :=
    fun ha hy hne => (𝔅.isDisk hB ((mem_pts_iff hB).2 ha)).exists_polar hy hne
  rcases dom_cases (hB := hB) hx hq with hoff | ⟨j, b, p, h0, hp, hp', rfl⟩
  · refine (glueAt_off hβ hk hx hoff hqp).trans (congrArg (tShift _) ?_)
    by_cases hq0 : q ∈ deep 𝔅 hB 0
    swap
    · exact hA.off q hq0
    obtain ⟨a, ha, hqa⟩ := mem_iUnion₂.1 hq0
    rw [mul_zero, Real.exp_zero] at hqa
    have ha := (mem_pts_iff hB).1 ((endSystem δ hB).finite_pts.mem_toFinset.1 ha)
    by_cases hap : a ∈ B.punct
    · obtain ⟨p, hp, rfl⟩ := pp ha hqa fun h => hqp (h ▸ hap)
      obtain ⟨z | z | z, rfl⟩ := PEnd.exists_pt hap
      · have h0 : x.1 (ifaceIdx hB z) = 0 := by_contra fun h => hoff _ (hne z h) false hqa
        exact (hA.low z p hp).trans ((cut_eq fun _ => low z p hp fun h => absurd h0 h).trans (low z p hp fun h => absurd h0 h).symm)
      · have h0 : x.1 (ifaceIdx hB z) = 0 := by_contra fun h => hoff _ (hne z h) true hqa
        have h1 := ((hI z).zero h0 p hp).2
        exact (hA.up z p hp).trans ((cut_eq fun _ => h1).trans h1.symm)
      · exact (hA.free z p hp).trans ((cut_eq fun _ => hF z p hp).trans (hF z p hp).symm)
    · obtain ⟨e, he, hae⟩ := ha.resolve_left hap
      obtain ⟨a', rfl⟩ := Sym2.mem_iff_exists.1 hae
      obtain ⟨z | e, b, rfl, -⟩ := exists_pair (hB := hB) he
      · cases b
        · exact absurd (iface_punct z).1 hap
        · exact absurd (iface_punct z).2 hap
      have h0 : x.2.1 e = 0 := by_contra fun h => hoff (.inr e) h b hqa
      by_cases hqe : q = pairPt (.inr e, b)
      · subst hqe
        cases b
        · exact (hA.node e).trans (hN0 e h0).1.symm
        · exact (mapOf_node 𝔅 L (node_mem e) (nodeL_notMem e) _).trans ((hA.node e).trans (hN0 e h0).2.symm)
      · obtain ⟨p, hp, rfl⟩ := pp (pairPt_mem _) hqa hqe
        have h1 := ndl e p hp fun h => absurd h0 h
        cases b
        · exact (hA.ndL e p hp).trans ((cut_eq fun _ => h1.1).trans h1.1.symm)
        · exact (hA.ndR e p hp).trans ((cut_eq fun _ => h1.2).trans h1.2.symm)
  · have hfl : flo hB ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) = flo hB (pairPt (j, b)) := flo_polar 𝔅 hB ((mem_pts_iff hB).2 (pairPt_mem _)) hp
    rcases j with z | e
    · have hz := hne' z h0
      have hr := lt_of_le_of_ne (hx.2 (ifaceIdx hB z)) (Ne.symm hz)
      obtain ⟨g1, g2⟩ := glueAt_iface hβ hk hx z hz hp hp'
      rw [eH, hpar] at g1 g2
      cases b
      · refine g1.trans ?_
        rw [hfl, show flo hB (pairPt (B := B) (.inl z, false)) = (ifaceIdx hB z).castSucc from Fin.ext rfl]
        exact congrArg (tShift _) ((hI z).neck hr p hp (by rwa [← hgl])).symm
      · refine g2.trans ?_
        rw [hfl, show flo hB (pairPt (B := B) (.inl z, true)) = (ifaceIdx hB z).succ from Fin.ext z.2.2, (gluedShift_succ _).2 hz, add_comm (gluedShift _ _), ← tShift_add]
        refine congrArg (tShift _) ?_
        rw [hgl] at hp'
        rcases hp.lt_or_eq with hp0 | hp0
        · have h3 := (hI z).rev hr (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2) (by rw [hgl]; simp only; linarith) (by rw [hgl]; simp only; linarith)
          have h4 := (hI z).neck hr (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2) (by rw [hgl]; simp only; linarith) (by rw [hgl]; simp only; linarith)
          rw [h4, ← hgl] at h3
          simp only [sub_sub_cancel] at h3
          exact h3
        · -- the boundary of the disc
          have h2 := hlen _ h0
          have b1 : β (glLength (pairGl x (.inl z)) - p.1 - glLength (pairGl x (.inl z)) / 2) = 0 := hβ.zero_of_ge (by linarith)
          have b2 : β (-(glLength (pairGl x (.inl z)) - p.1 - glLength (pairGl x (.inl z)) / 2)) = 1 := hβ.one_of_le _ (by linarith)
          have h3 := hA.up z p hp
          rw [← hp0, Real.smoothTransition.zero_of_nonpos le_rfl, zero_smul, zero_add, sub_zero, one_smul, mapOf_upper 𝔅 L z _ hp, eH, hA.par] at h3
          rw [ifNeck, ← hgl]
          simp only [b1, b2, one_smul, zero_smul, zero_add, sub_sub_cancel]
          exact congrArg (tShift _) h3
    · obtain ⟨g1, g2⟩ := glueAt_node hβ hk hx (𝔅 := 𝔅) (L := L) e h0 hp hp'
      rw [eN] at g1 g2
      have h1 := hN e p hp fun _ => hp'
      have h0' : x.2.1 e ≠ 0 := h0
      rw [nodeLow, nodeUp, if_neg h0', if_neg h0'] at h1
      cases b
      · refine g1.trans ?_
        rw [hfl]
        exact congrArg (tShift _) h1.1.symm
      · refine g2.trans ?_
        have h2 : flo hB (nodeR e) = flo hB (nodeL e) := Fin.ext (notMem_punct_of_node hB (node_mem e) (nodeL_notMem e)).2.symm
        rw [hfl, show flo hB (pairPt (B := B) (.inr e, true)) = flo hB (nodeL e) from h2]
        exact congrArg (tShift _) h1.2.symm

end Assembly

end SFT
