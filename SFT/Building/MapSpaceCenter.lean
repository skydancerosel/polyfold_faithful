import SFT.Building.MapSpace

/-!
# Maps with asymptotic cylinders are elements of the space of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1.

* `IsMapWith`: a map into `ℝ × ℝᴺ` of class `H^{3+m}_loc` whose difference from the standard map `q_n` is of class
  `H^{3+m, δ_m}` at the ends. **`IsMapWith.exists_rest`**, **`isMapWith_mapOf`**: these maps are the maps `q_n + h`.
* **`exists_center`**: the map and the matching angles of a building are of the form `(n, h)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Smooth functions of maps of class `(k, δ)` -/

section Post

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {k : ℕ} {δ : ℝ}

/-- A function which is smooth near `c` agrees near `c` with a smooth function. -/
theorem exists_smooth_ext {G : V → W} {c : V} (hG : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ G y) :
    ∃ G' : V → W, ContDiff ℝ ∞ G' ∧ ∀ᶠ y in 𝓝 c, G' y = G y := by
  obtain ⟨r, hr, hrG⟩ := Metric.eventually_nhds_iff_ball.1 hG
  let b : ContDiffBump c := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun w => b w • G w, contDiff_iff_contDiffAt.2 fun w => ?_, ?_⟩
  · by_cases hw : w ∈ ball c r
    · exact b.contDiff.contDiffAt.smul (hrG w hw)
    · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      have h1 : w ∈ (closedBall c (r / 2))ᶜ := fun h2 => hw (closedBall_subset_ball (by linarith) h2)
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h1] with z hz
      rw [b.zero_of_le_dist (by rw [mem_compl_iff, mem_closedBall, not_le] at hz; exact hz.le), zero_smul]
  · filter_upwards [b.eventuallyEq_one] with y hy
    rw [show b y = 1 from hy, one_smul]

/-- **`G ∘ f` is of class `(k, δ)` with `f`** if `G` is smooth near the limit. -/
theorem endClass_comp (hk : 3 ≤ k) {f : ℝ × ℝ → V} {c : V} (h : EndClass k δ f c) {G : V → W}
    (hG : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ G y) : EndClass k δ (fun p => G (f p)) (G c) := by
  obtain ⟨G', hG', he⟩ := exists_smooth_ext hG
  obtain ⟨s₁, hs₁⟩ := h.eventually hk he
  have h1 : EndClass k δ (fun p => G' (f p)) (G' c) := by
    obtain ⟨s₀, h0⟩ := end_comp_loop (by omega) h (w := fun _ => c) contDiff_const fun _ => rfl
    obtain ⟨s₂, h2, h3, -⟩ := h
    refine ⟨max s₀ s₂, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
    · have h4 : ContinuousAt f p := ((h2 p ((le_max_right _ _).trans hp)).add (continuousAt_const (y := c))).congr
        (Eventually.of_forall fun q => sub_add_cancel _ _)
      exact (hG'.continuous.continuousAt.comp h4).sub continuousAt_const
    · have h4 := h3 s t ((le_max_right _ _).trans hs)
      simp only [sub_left_inj] at h4
      simp only [h4]
    · refine (congrArg (P1WiH k δ) (funext fun p => ?_)).mp (h0 (fun y => ℓ (G' y)) (ℓ.contDiff.comp hG') s ((le_max_left _ _).trans hs))
      simp only [add_sub_cancel, map_sub]
  rw [he.self_of_nhds] at h1
  exact h1.congr hs₁

variable {X : NodedSurface} {x : X.S}

/-- A function whose reading in a holomorphic coordinate at `x` has the limit `f(x)`, uniformly in `t`, is continuous at `x`. -/
theorem continuousAt_of_endClass (hk : 3 ≤ k) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {f : X.S → V}
    (h : EndClass k δ (fun p => f (X.polar φ p)) (f x)) : ContinuousAt f x := by
  intro U hU
  obtain ⟨s, hs⟩ := h.eventually hk hU
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ φ.source ∧ φ y ∈ ball (0 : ℂ) (Real.exp (-2 * Real.pi * s)) := by
    refine Filter.Eventually.and (φ.open_source.mem_nhds hφ.1) ((φ.continuousAt hφ.1).eventually (isOpen_ball.mem_nhds ?_))
    rw [hφ.2.1]; exact mem_ball_self (Real.exp_pos _)
  refine mem_map.2 ?_
  filter_upwards [h1] with y hy
  by_cases h0 : φ y = 0
  · rw [show y = x from φ.injOn hy.1 hφ.1 (h0.trans hφ.2.1.symm)]
    exact mem_preimage.2 (mem_of_mem_nhds hU)
  · obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
    have h2 := hy.2
    rw [← hp, mem_ball_zero_iff, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h2
    have h3 := hs p (by nlinarith [Real.pi_pos])
    rwa [NodedSurface.polar, hp, φ.left_inv hy.1] at h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q]
  [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem contDiffAt_read {g : Q → W} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ g) (q : Q) :
    ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E) q q), ContDiffAt ℝ ∞ (g ∘ (extChartAt 𝓘(ℝ, E) q).symm) y := by
  filter_upwards [(isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)] with y hy
  exact contMDiffAt_iff_contDiffAt.1 (hg.contMDiffAt.comp y
    ((contMDiffOn_extChartAt_symm q y hy).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)))

/-- `g ∘ u` is of class `H^k_loc` with `u`, for smooth `g : Q → W`. -/
theorem hloc_comp [FiniteDimensional ℝ W] (hk : 3 ≤ k) {u : X.S → Q} (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y)
    (h : X.IsHlocNear (F := E) k u x) {g : Q → W} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ g) : SobInvHloc k (fun y => g (u y)) x := by
  have h1 := (isHlocNear_iff hu).1 h
  obtain ⟨U, hUG, hU, hxU⟩ := _root_.eventually_nhds_iff.1 (contDiffAt_read hg (u x))
  have h2 : SobInvHloc k (fun y => (g ∘ (extChartAt 𝓘(ℝ, E) (u x)).symm) (extChartAt 𝓘(ℝ, E) (u x) (u y))) x :=
    nodeQH_sobInvAt_comp hk h1 hU (by simpa only [comp_apply, extChartAt_to_inv] using hxU) hUG
  refine hloc_congr h2 ?_
  filter_upwards [hu.self_of_nhds.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u x))] with y hy
  simp only [comp_apply, (extChartAt 𝓘(ℝ, E) (u x)).left_inv hy]

/-- `g ∘ u` is of class `(k, δ)` with `u`, for smooth `g : Q → W`. -/
theorem endClass_read_comp (hk : 3 ≤ k) (hδ : 0 ≤ δ) {u : X.S → Q} (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y)
    (h : X.IsClassNear (F := E) k δ u x) {g : Q → W} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ g) :
    ∃ φ, X.IsHolChart φ x ∧ EndClass k δ (fun p => g (u (X.polar φ p))) (g (u x)) := by
  have h1 : X.IsClassNear (F := E) k δ (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) x := by
    obtain ⟨φ, s₀, h1, -, h3⟩ := h
    exact ⟨φ, s₀, h1, fun p _ => by simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ], fun ℓ => by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using h3 ℓ⟩
  have hs := hu.self_of_nhds.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (u x)).mem_nhds (mem_extChartAt_source (u x)))
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) y := by
    filter_upwards [hu, hs] with y hy hy'
    exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) (u x)) (continuousAt_extChartAt' hy') hy
  obtain ⟨φ, hφ, h2⟩ := (isClassNear_iff_exists hδ hc).1 h1
  have h3 := endClass_comp hk h2 (contDiffAt_read hg (u x))
  obtain ⟨s, hsp⟩ := hφ.exists_polar_nhds hs
  simp only [comp_apply, extChartAt_to_inv] at h3
  exact ⟨φ, hφ, h3.congr (s₁ := s) fun p hp => by rw [(extChartAt 𝓘(ℝ, E) (u x)).left_inv (hsp p hp).2]⟩

end Post

/-! ## 2. Angles in coordinates -/

section Angles

variable {X : NodedSurface} {x y : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ}

/-- **The class of `(v, w)`**, `dφ(v) = r₀ e^{-2πiθ₀}`, `dφ'(w) = r₁ e^{-2πiθ₁}`: the pairs with
`dφ(v') dφ'(w') ∈ ℝ_{>0} e^{-2πi(θ₀+θ₁)}`. -/
theorem mem_angleClass_iff (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' y) {v w : E2} {r₀ r₁ θ₀ θ₁ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : 0 < r₁) (hv : X.dφ φ x v = r₀ * Complex.exp (-2 * Real.pi * θ₀ * Complex.I))
    (hw : X.dφ φ' y w = r₁ * Complex.exp (-2 * Real.pi * θ₁ * Complex.I)) (z : E2 × E2) :
    z ∈ X.angleClass x y v w ↔ ∃ r : ℝ, 0 < r ∧
      X.dφ φ x z.1 * X.dφ φ' y z.2 = r * Complex.exp (-2 * Real.pi * ((θ₀ + θ₁ : ℝ) : ℂ) * Complex.I) := by
  constructor
  · rintro ⟨r, r', hr, hr', θ, rfl⟩
    refine ⟨r * r' * r₀ * r₁, by positivity, ?_⟩
    have h1 : Complex.exp (2 * Real.pi * θ * Complex.I) * Complex.exp (2 * Real.pi * (-θ : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    have h2 : Complex.exp (-2 * Real.pi * ((θ₀ + θ₁ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-2 * Real.pi * θ₀ * Complex.I) * Complex.exp (-2 * Real.pi * θ₁ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [map_smul, hφ.dφ_rot, hφ'.dφ_rot, hv, hw, Complex.real_smul, h2]
    push_cast at h1 ⊢
    linear_combination (r * r' * r₀ * r₁ * Complex.exp (-2 * Real.pi * θ₀ * Complex.I) *
      Complex.exp (-2 * Real.pi * θ₁ * Complex.I) : ℂ) * h1
  · rintro ⟨R, hR, h⟩
    have h0 : z.1 ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at h
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _) h.symm
    obtain ⟨ρ, hρ, α, hα⟩ := hφ.exists_dir h0
    refine ⟨ρ / r₀, R / (ρ * r₁), by positivity, by positivity, θ₀ - α, Prod.ext ?_ ?_⟩
    · refine hφ.dφ_injective ?_
      have h1 : Complex.exp (2 * Real.pi * (θ₀ - α : ℝ) * Complex.I) * Complex.exp (-2 * Real.pi * θ₀ * Complex.I) =
          Complex.exp (-2 * Real.pi * α * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hr : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₀.ne'
      simp only [map_smul, hφ.dφ_rot, hv, hα, Complex.real_smul]
      rw [← h1]; push_cast; field_simp
    · refine hφ'.dφ_injective ?_
      have hr : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₁.ne'
      have hr' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
      have h1 : Complex.exp (-2 * Real.pi * α * Complex.I) * (Complex.exp (2 * Real.pi * (-(θ₀ - α) : ℝ) * Complex.I) *
          Complex.exp (-2 * Real.pi * θ₁ * Complex.I)) = Complex.exp (-2 * Real.pi * ((θ₀ + θ₁ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      refine mul_left_cancel₀ (fun h1 => h0 (hφ.dφ_injective (h1.trans (map_zero _).symm))) (h.trans ?_)
      simp only [map_smul, hφ'.dφ_rot, hw, hα, Complex.real_smul]
      rw [← h1]; push_cast; field_simp

end Angles

/-! ## 3. The maps `q_n + h` -/

section Center

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-- **Maps of class `(3 + m, δ_m)` with the asymptotic data `n`**: `f : S ∖ Γ → ℝ × ℝᴺ` is of class `H^{3+m}_loc`, has at the nodes
which are not interface pairs one value and the class `(3 + m, δ_m(∅))`, and is asymptotic to
`(ε T s + c, γ(ε k t + m))` at every puncture, with a difference of class `H^{3+m,δ_m}`. -/
structure IsMapWith (𝔅 : BuildingDisks B) (L : BaseLoops B N) (δ : WeightSequence J) (l : ℕ) (m : NPar B)
    (f : (NodedSurface.sigma Y).S → ℝ × RN N) : Prop where
  cont : ∀ x ∉ B.punct, ContinuousAt f x
  hloc : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma Y).nodalPts → (NodedSurface.sigma Y).IsHlocNear (F := ℝ × RN N) (3 + l) f x
  node : ∀ x y, s(x, y) ∈ (NodedSurface.sigma Y).nodes → x ∉ B.punct → f x = f y
  nodal : ∀ x ∉ B.punct, x ∈ (NodedSurface.sigma Y).nodalPts →
    (NodedSurface.sigma Y).IsClassNear (F := ℝ × RN N) (3 + l) ((δ.δ l).δ none) f x
  ends : ∀ a : PEnd B, P1WiEnd (3 + l) ((δ.δ l).δ (B.orbit a.pt)) fun p =>
    f ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) p) - stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst m) (a.phase m) p

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N}

theorem hloc_stdMap {k k' : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (m : NPar B) {x : (NodedSurface.sigma Y).S}
    (hx : x ∉ B.punct) : SobInvHloc (3 + k') (stdMap 𝔅 L m) x := by
  let _ := hB.fintypeFree
  have h1 : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) ∞ (stdMap 𝔅 L m) y :=
    (hB.eventually_nhds hx).mono fun y hy => ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2)
      (f := fun y => (m, y)) y (contMDiffAt_stdMap (𝔅 := 𝔅) (L := L) hB (q := (m, y)) hy.1) (contMDiffAt_const.prodMk contMDiffAt_id)
  exact (isHlocNear_iff_model (h1.mono fun y hy => hy.continuousAt)).1 (isHlocNear_of_contMDiffAt (Nat.le_add_right 3 k') h1)

theorem continuousAt_stdMap {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (m : NPar B) {x : (NodedSurface.sigma Y).S}
    (hx : x ∉ B.punct) : ContinuousAt (stdMap 𝔅 L m) x := (hloc_stdMap (k' := 0) hB m hx).continuousAt

/-- **Every map of this class is of the form `q_n + h`, with `h` of level `l`.** -/
theorem IsMapWith.exists_rest (hB : B.IsBuilding 3 (δ.δ 0).δ) {l : ℕ} {m : NPar B} {f : (NodedSurface.sigma Y).S → ℝ × RN N}
    (hf : IsMapWith 𝔅 L δ l m f) : ∃ h : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) l, ∀ x ∉ B.punct,
      mapOf δ 𝔅 L hB (ZSp.mk m (((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)).toBase l h)) x = f x := by
  classical
  let h : (NodedSurface.sigma Y).S → ℝ × RN N := fun x => if x ∈ B.punct then 0 else f x - stdMap 𝔅 L m x
  have h0 : ∀ x ∈ B.punct, h x = 0 := fun x hx => if_pos hx
  have h1 : ∀ x ∉ B.punct, h x = f x - stdMap 𝔅 L m x := fun x hx => if_neg hx
  have hne : ∀ x ∉ B.punct, ∀ᶠ y in 𝓝 x, y ∉ B.punct := fun x hx => (hB.eventually_nhds hx).mono fun y hy => hy.1
  have hk : 3 ≤ 3 + l := Nat.le_add_right 3 l
  have hc1 : ∀ x ∉ B.punct, ContinuousAt h x := fun x hx =>
    ((hf.cont x hx).sub (continuousAt_stdMap hB m hx)).congr ((hne x hx).mono fun y hy => (h1 y hy).symm)
  -- the class at the punctures
  have he : ∀ a : PEnd B, EndClass (3 + l) ((δ.δ l).δ (B.orbit a.pt)) (fun p => h ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) p)) (h a.pt) := by
    intro a
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) a.pt).exists_polar_mem (hB.eventually_punct a.pt)
    refine P1WiEnd.congr (hf.ends a) (s₁ := max s 1) fun p hp => ?_
    have h2 := (le_max_right _ _).trans hp
    change _ = h _ - _
    rw [h0 _ a.pt_mem, sub_zero, h1 _ (hs p ((le_max_left _ _).trans hp)).2.1, stdMap_polar hB m a (by linarith),
      Real.smoothTransition.one_of_one_le h2, one_smul]
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ B.punct
    · obtain ⟨a, rfl⟩ := PEnd.exists_pt hx
      exact continuousAt_of_endClass hk (chart_hol _) (he a)
    · exact hc1 x hx
  have hm : h ∈ (endSystem δ hB).maps (ℝ × RN N) 3 (by norm_num) l := by
    refine EndSystem.mem_maps.2 ⟨hc, h0, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have hx : x ∉ B.punct := hxy.2 x (Sym2.mem_mk_left _ _)
      have hy : y ∉ B.punct := hxy.2 y (Sym2.mem_mk_right _ _)
      have e1 := (stdMap_near_node (𝔅 := 𝔅) (L := L) hB hx ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩).self_of_nhds m
      have e2 := (stdMap_near_node (𝔅 := 𝔅) (L := L) hB hy ⟨_, hxy.1, Sym2.mem_mk_right _ _⟩).self_of_nhds m
      rw [h1 x hx, h1 y hy, e1, e2, hf.node x y hxy.1 hx]
    · by_cases hx' : x ∈ B.punct
      · obtain ⟨a, rfl⟩ := PEnd.exists_pt hx'
        exact ⟨_, chart_hol _, he a⟩
      · have hn := ((mem_pts_iff hB).1 hx).resolve_left hx'
        have hw : (endSystem δ hB).w l x = (δ.δ l).δ none := congrArg (δ.δ l).δ ((hB.orbit_none x).2 hx')
        have e1 := stdMap_near_node (𝔅 := 𝔅) (L := L) hB hx' hn
        have h2 : ∀ᶠ y in 𝓝 x, h y = f y := by
          filter_upwards [e1, hne x hx'] with y h3 h4
          rw [h1 y h4, h3 m, sub_zero]
        have h3 := (hf.nodal x hx' hn).read ((δ.δ l).pos _).le ((hne x hx').mono fun y hy => hf.cont y hy) (chart_hol (𝔅 := 𝔅) x)
        obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) x).exists_polar_nhds h2
        refine ⟨_, chart_hol (𝔅 := 𝔅) x, ?_⟩
        rw [hw, h2.self_of_nhds]
        exact h3.congr (s₁ := s) fun p hp => (hs p hp).2.symm
    · have hx' : x ∉ B.punct := fun hc => hx (Or.inl hc)
      have hn : x ∉ (NodedSurface.sigma Y).nodalPts := fun hc => hx ((mem_pts_iff hB).2 (Or.inr hc))
      have h2 := (isHlocNear_iff_model ((hne x hx').mono fun y hy => hf.cont y hy)).1 (hf.hloc x hx' hn)
      have h3 := hloc_clm (hloc_stdMap (𝔅 := 𝔅) (L := L) (k' := l) hB m hx') (-ContinuousLinearMap.id ℝ (ℝ × RN N))
      have h4 : SobInvHloc (3 + l) (fun y => f y + (-ContinuousLinearMap.id ℝ (ℝ × RN N)) (stdMap 𝔅 L m y)) x := SobInvAt.add h2 h3
      refine hloc_congr h4 ((hne x hx').mono fun y hy => ?_)
      exact (h1 y hy).trans (sub_eq_add_neg _ _) |>.symm
  obtain ⟨v, hv⟩ := EndSystem.exists_ev hm
  refine ⟨v, fun x hx => ?_⟩
  rw [mapOf_eq, ZSp.par_mk, ZSp.rest_mk, EndSystem.ev_toBase, hv, h1 x hx, sub_add_cancel]

/-- **The maps `q_n + h` are of this class.** -/
theorem isMapWith_mapOf (hB : B.IsBuilding 3 (δ.δ 0).δ) (l : ℕ) (m : NPar B)
    (h : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) l) :
    IsMapWith 𝔅 L δ l m (mapOf δ 𝔅 L hB (ZSp.mk m (((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)).toBase l h))) := by
  have hm := EndSystem.ev_mem h
  set g := fun y => (endSystem δ hB).ev (ℝ × RN N) (by norm_num) l y h with hg
  have e : mapOf δ 𝔅 L hB (ZSp.mk m (((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)).toBase l h)) = fun x => g x + stdMap 𝔅 L m x := by
    funext x; rw [mapOf_eq, ZSp.par_mk, ZSp.rest_mk, EndSystem.ev_toBase]
  have hgc : Continuous g := (EndSystem.mem_maps.1 hm).1
  have hc : ∀ x ∉ B.punct, ContinuousAt (fun x => g x + stdMap 𝔅 L m x) x := fun x hx =>
    hgc.continuousAt.add (continuousAt_stdMap hB m hx)
  have hce : ∀ x ∉ B.punct, ∀ᶠ y in 𝓝 x, ContinuousAt (fun x => g x + stdMap 𝔅 L m x) y := fun x hx =>
    (hB.eventually_nhds hx).mono fun y hy => hc y hy.1
  rw [e]
  refine ⟨hc, fun x hx hn => ?_, fun x y hxy hx => ?_, fun x hx hn => ?_, fun a => ?_⟩
  · refine (isHlocNear_iff_model (hce x hx)).2 (SobInvAt.add (EndSystem.hloc_of_mem hm fun hc => ?_) (hloc_stdMap hB m hx))
    exact ((mem_pts_iff hB).1 hc).elim hx hn
  · have hy := (notMem_punct_of_node hB hxy hx).1
    have e1 := (stdMap_near_node (𝔅 := 𝔅) (L := L) hB hx ⟨_, hxy, Sym2.mem_mk_left _ _⟩).self_of_nhds m
    have e2 := (stdMap_near_node (𝔅 := 𝔅) (L := L) hB hy ⟨_, hxy, Sym2.mem_mk_right _ _⟩).self_of_nhds m
    simp only [e1, e2]
    refine congrArg (· + _) ((EndSystem.mem_maps.1 hm).2.2.1 x y ⟨hxy, fun z hz => ?_⟩)
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    exacts [hx, hy]
  · have hp : x ∈ (endSystem δ hB).pts := (mem_pts_iff hB).2 (Or.inr hn)
    have hw : (endSystem δ hB).w l x = (δ.δ l).δ none := congrArg (δ.δ l).δ ((hB.orbit_none x).2 hx)
    have h2 := EndSystem.end_of_mem hm hp (chart_hol (𝔅 := 𝔅) x)
    rw [hw] at h2
    have e1 := stdMap_near_node (𝔅 := 𝔅) (L := L) hB hx hn
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) x).exists_polar_nhds e1
    refine (isClassNear_iff_exists ((δ.δ l).pos _).le (hce x hx)).2 ⟨_, chart_hol (𝔅 := 𝔅) x, ?_⟩
    rw [e1.self_of_nhds m, add_zero]
    exact h2.congr (s₁ := s) fun p hp => by rw [(hs p hp).2 m, add_zero]
  · have h2 : EndClass (3 + l) ((δ.δ l).δ (B.orbit a.pt)) (fun p => g ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) p)) (g a.pt) :=
      EndSystem.end_of_mem hm (Or.inl a.pt_mem) (chart_hol (𝔅 := 𝔅) a.pt)
    rw [show g a.pt = 0 from (EndSystem.mem_maps.1 hm).2.1 _ a.pt_mem] at h2
    refine P1WiEnd.congr h2 (s₁ := 1) fun p hp => ?_
    rw [stdMap_polar hB m a (by linarith), Real.smoothTransition.one_of_one_le hp, one_smul, sub_zero, add_sub_cancel_right]

/-- `γ(θ + ·)` for the rotated loop, in the form of the standard maps. -/
theorem stdVal_loopRot {ε T : ℝ} {k : ℕ} {g : Q → RN N} {γ : EmbeddedLoop E Q} (c m : ℝ) (p : ℝ × ℝ) :
    stdVal ε T k (g ∘ γ.1) c m p = (ε * T * p.1 + c, g ((loopRot γ (m : S¹)).1 ((ε * k * p.2 : ℝ) : S¹))) := by
  refine Prod.ext rfl ?_
  simp only [stdVal, comp_apply, AddCircle.coe_add]; rfl

/-- **The class at a puncture in `ℝ × ℝᴺ`** from the class of `(a, u)`. -/
theorem end_of_endRep {X : NodedSurface} {k : ℕ} {d ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q}
    {φ : OpenPartialHomeomorph X.S ℂ} {c m : ℝ} {γ : EmbeddedLoop E Q} (h : X.EndRep k d ε P a u φ c (loopRot γ (m : S¹)))
    {g : Q → RN N} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ g) :
    P1WiEnd k d fun p => ((a (X.polar φ p), g (u (X.polar φ p))) : ℝ × RN N) - stdVal ε P.T P.k (g ∘ γ.1) c m p := by
  have h1 : P1WiEnd k d fun p => g (u (X.polar φ p)) - g ((loopRot γ (m : S¹)).1 ((ε * P.k * p.2 : ℝ) : S¹)) :=
    end_of_coords h.a_cls.nonneg fun ℓ => (h.u_cls (fun q => ℓ (g q)) (ℓ.contDiff.contMDiff.comp hg)).congr (s₁ := 0)
      fun p _ => (map_sub ℓ _ _).symm
  have h2 : EndClass k d (fun p => a (X.polar φ p) - (ε * P.T * p.1 + c)) 0 :=
    P1WiEnd.congr h.a_cls (s₁ := 0) fun p _ => (sub_zero _).symm
  have h3 : EndClass k d (fun p => g (u (X.polar φ p)) - g ((loopRot γ (m : S¹)).1 ((ε * P.k * p.2 : ℝ) : S¹))) 0 :=
    P1WiEnd.congr h1 (s₁ := 0) fun p _ => (sub_zero _).symm
  refine P1WiEnd.congr (h2.pair h3) (s₁ := 0) fun p _ => ?_
  rw [stdVal_loopRot, Prod.mk_zero_zero, sub_zero, Prod.mk_sub_mk]

/-- `(a, φ ∘ u)`, off the ends, is of the required class. -/
theorem isMapWith_of_building [T2Space Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) {m : NPar B}
    (h : ∀ (a : PEnd B) (P : orbits H), B.orbit a.pt = some P → ∀ γ : EmbeddedLoop E Q, γ ∈ P.1.reps → L.γ a.pt = γ.1 →
      (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) a.sgn P.1 B.a B.u (𝔅.chart a.pt) (a.cst m) (loopRot γ (a.phase m : S¹))) :
    IsMapWith 𝔅 L δ 0 m fun x => (B.a x, L.emb (B.u x)) := by
  have hne : ∀ x ∉ B.punct, ∀ᶠ y in 𝓝 x, ContinuousAt B.a y ∧ ContinuousAt B.u y := fun x hx =>
    (hB.eventually_nhds hx).mono fun y hy => hB.continuousAt hy.1
  have hc : ∀ x ∉ B.punct, ContinuousAt (fun x => (B.a x, L.emb (B.u x))) x := fun x hx =>
    (hB.continuousAt hx).1.prodMk (L.smooth.continuous.continuousAt.comp (hB.continuousAt hx).2)
  have hce : ∀ x ∉ B.punct, ∀ᶠ y in 𝓝 x, ContinuousAt (fun x => (B.a x, L.emb (B.u x))) y := fun x hx =>
    (hB.eventually_nhds hx).mono fun y hy => hc y hy.1
  refine ⟨hc, fun x hx hn => ?_, fun x y hxy hx => ?_, fun x hx hn => ?_, fun a => ?_⟩
  · obtain ⟨h1, h2⟩ := hB.regular x hx hn
    have h3 := (isHlocNear_iff_model ((hne x hx).mono fun y hy => hy.1)).1 h1
    have h4 := hloc_comp le_rfl ((hne x hx).mono fun y hy => hy.2) h2 L.smooth
    have h5 : SobInvHloc 3 (fun y => ContinuousLinearMap.inl ℝ ℝ (RN N) (B.a y) + ContinuousLinearMap.inr ℝ ℝ (RN N) (L.emb (B.u y))) x :=
      SobInvAt.add (hloc_clm h3 _) (hloc_clm h4 _)
    exact (isHlocNear_iff_model (hce x hx)).2 (hloc_congr h5 (Eventually.of_forall fun y => by simp))
  · obtain ⟨y', hy'⟩ := hB.exists_isNode hx ⟨_, hxy, Sym2.mem_mk_left _ _⟩
    obtain rfl := nodes_unique hxy hy'.1
    obtain ⟨-, -, h1, h2⟩ := hB.nodal x y hy'
    simp only [h1, h2]
  · obtain ⟨y, hy⟩ := hB.exists_isNode hx hn
    obtain ⟨h1, h2, -, -⟩ := hB.nodal x y hy
    obtain ⟨φ, hφ, h3⟩ := endClass_read_comp le_rfl ((δ.δ 0).pos _).le ((hne x hx).mono fun y hy => hy.2) h2 L.smooth
    exact (isClassNear_iff_exists ((δ.δ 0).pos _).le (hce x hx)).2
      ⟨φ, hφ, (h1.read ((δ.δ 0).pos _).le ((hne x hx).mono fun y hy => hy.1) hφ).pair h3⟩
  · obtain ⟨P, γ, hP, hγ, h1, h2, h3⟩ := L.exists_rep (z := a.pt) fun h => (hB.orbit_none _).1 h a.pt_mem
    have h4 := end_of_endRep (h a P hP γ hγ h1) L.smooth
    rw [h1, h2, h3, hP]
    exact h4

/-- **The centre**: `(a, φ ∘ u)` together with the angles of the building is of the form `(n, h)`. -/
theorem exists_center [T2Space Q] (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ v : (ZSp δ hB N) 0, (∀ x ∉ B.punct, mapOf δ 𝔅 L hB v x = (B.a x, L.emb (B.u x))) ∧
      ∀ z z', angleOf δ 𝔅 hB v z z' = B.angle z z' := by
  have hδ : ∀ o, 0 ≤ (δ.δ 0).δ o := fun o => ((δ.δ 0).pos o).le
  have hδ' : ∀ o, (δ.δ 0).δ o < 2 * Real.pi := (δ.δ 0).lt
  -- the constants at the ends
  have hpos : ∀ z ∈ B.posAll, ∃ c m : ℝ, ∀ P : orbits H, B.orbit z = some P → ∀ γ : EmbeddedLoop E Q, γ ∈ P.1.reps → L.γ z = γ.1 →
      (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) 1 P.1 B.a B.u (𝔅.chart z) c (loopRot γ (m : S¹)) := fun z hz => by
    obtain ⟨P, γ, hP, hγ, h1, -⟩ := L.exists_rep (z := z) fun h => (hB.orbit_none _).1 h (Or.inl hz)
    obtain ⟨c, θ, h2⟩ := (hB.end_read (by norm_num) hδ hδ' hP (chart_hol (𝔅 := 𝔅) z) hγ).1 hz
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨c, m, fun P' hP' γ' _ h1' => ?_⟩
    obtain rfl : P = P' := Option.some_injective _ (hP.symm.trans hP')
    obtain rfl : γ = γ' := Subtype.ext (h1.symm.trans h1')
    exact h2
  have hneg : ∀ z ∈ B.negAll, ∃ c m : ℝ, ∀ P : orbits H, B.orbit z = some P → ∀ γ : EmbeddedLoop E Q, γ ∈ P.1.reps → L.γ z = γ.1 →
      (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) (-1) P.1 B.a B.u (𝔅.chart z) c (loopRot γ (m : S¹)) := fun z hz => by
    obtain ⟨P, γ, hP, hγ, h1, -⟩ := L.exists_rep (z := z) fun h => (hB.orbit_none _).1 h (Or.inr hz)
    obtain ⟨c, θ, h2⟩ := (hB.end_read (by norm_num) hδ hδ' hP (chart_hol (𝔅 := 𝔅) z) hγ).2 hz
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨c, m, fun P' hP' γ' _ h1' => ?_⟩
    obtain rfl : P = P' := Option.some_injective _ (hP.symm.trans hP')
    obtain rfl : γ = γ' := Subtype.ext (h1.symm.trans h1')
    exact h2
  -- the parameters at an interface pair
  have hif : ∀ z : IfacePair B, ∃ q : ℝ × ℝ × ℝ × ℝ, ∀ P : orbits H, B.orbit z.1.1 = some P → ∀ γ : EmbeddedLoop E Q, γ ∈ P.1.reps →
      L.γ z.1.1 = γ.1 →
      (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) 1 P.1 B.a B.u (𝔅.chart z.1.1) q.1 (loopRot γ (q.2.2.1 : S¹)) ∧
      (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) (-1) P.1 B.a B.u (𝔅.chart z.1.2) q.2.1
        (loopRot γ ((q.2.2.1 + covOf B z.1.1 * q.2.2.2 : ℝ) : S¹)) ∧
      ∀ w, w ∈ B.angle z.1.1 z.1.2 ↔ ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma Y).dφ (𝔅.chart z.1.1) z.1.1 w.1 *
        (NodedSurface.sigma Y).dφ (𝔅.chart z.1.2) z.1.2 w.2 = r * Complex.exp (-2 * Real.pi * q.2.2.2 * Complex.I) := by
    rintro ⟨⟨z, z'⟩, hz⟩
    obtain ⟨c, m, h1⟩ := hpos z (Or.inr ⟨z', hz⟩)
    obtain ⟨c', m', h1'⟩ := hneg z' (Or.inr ⟨z, hz⟩)
    obtain ⟨v, w, hv, hw, hA⟩ := hB.angle_iface z z' hz
    obtain ⟨r₀, hr₀, θ₀, h2⟩ := (chart_hol (𝔅 := 𝔅) z).exists_dir hv
    obtain ⟨r₁, hr₁, θ₁, h3⟩ := (chart_hol (𝔅 := 𝔅) z').exists_dir hw
    refine ⟨(c, c', m, θ₀ + θ₁), fun P hP γ hγ hL => ?_⟩
    have e1 := h1 P hP γ hγ hL
    have e2 := h1' P ((hB.orbit_iface _ _ hz).symm.trans hP) γ hγ ((L.iface _ _ hz).symm.trans hL)
    refine ⟨e1, ?_, fun u => ?_⟩
    · have hmem : ((v, w) : E2 × E2) ∈ B.angle z z' := by
        rw [hA]
        refine (mem_angleClass_iff (chart_hol (𝔅 := 𝔅) z) (chart_hol (𝔅 := 𝔅) z') hr₀ hr₁ h2 h3 _).2 ⟨r₀ * r₁, by positivity, ?_⟩
        rw [h2, h3, mul_mul_mul_comm, ← Complex.exp_add]; push_cast; congr 2; ring
      obtain ⟨q, h4, h5⟩ := hB.angle_match z z' _ hmem
      have h6 := (e1.isDirLimit_iff (Or.inl rfl) le_rfl (hδ' _) (chart_hol (𝔅 := 𝔅) z) hr₀ h2).1 h4
      have h7 := (e2.isDirLimit_iff (Or.inr rfl) le_rfl (hδ' _) (chart_hol (𝔅 := 𝔅) z') hr₁ h3).1 h5
      rw [h6, loopRot_apply, loopRot_apply] at h7
      have h8 := γ.2.inj h7
      have hk : covOf B z = P.1.k := by rw [covOf, hP]; rfl
      have h9 : ((m + covOf B z * (θ₀ + θ₁) : ℝ) : S¹) = (m' : S¹) := by
        have h10 : ((m + covOf B z * (θ₀ + θ₁) : ℝ) : S¹) =
            (((1 * P.1.k * θ₀ : ℝ) : S¹) + (m : S¹)) - ((-1 * P.1.k * θ₁ : ℝ) : S¹) := by
          rw [← AddCircle.coe_add, ← AddCircle.coe_sub, hk]; congr 1; ring
        rw [h10, h8, add_sub_cancel_left]
      simp only [h9]
      exact e2
    · rw [show B.angle z z' = _ from hA]
      exact mem_angleClass_iff (chart_hol (𝔅 := 𝔅) z) (chart_hol (𝔅 := 𝔅) z') hr₀ hr₁ h2 h3 u
  have hfr : ∀ z : FreePunct B, ∃ q : ℝ × ℝ, ∀ P : orbits H, B.orbit z.1 = some P → ∀ γ : EmbeddedLoop E Q, γ ∈ P.1.reps → L.γ z.1 = γ.1 →
      (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) (PEnd.sgn (B := B) (.inr (.inr z))) P.1 B.a B.u (𝔅.chart z.1) q.1
        (loopRot γ (q.2 : S¹)) := fun z => by
    by_cases hz : z.1 ∈ B.pos
    · obtain ⟨c, m, h1⟩ := hpos z.1 (Or.inl hz)
      refine ⟨(c, m), ?_⟩
      rw [show PEnd.sgn (B := B) (.inr (.inr z)) = 1 from if_pos hz]; exact h1
    · obtain ⟨c, m, h1⟩ := hneg z.1 (Or.inl (z.2.resolve_right hz))
      refine ⟨(c, m), ?_⟩
      rw [show PEnd.sgn (B := B) (.inr (.inr z)) = -1 from if_neg hz]; exact h1
  choose q hq using hif
  choose q' hq' using hfr
  have hM : IsMapWith 𝔅 L δ 0 (q, q') fun x => (B.a x, L.emb (B.u x)) := by
    refine isMapWith_of_building hB ?_
    rintro (z | z | z) P hP γ hγ h1
    · exact (hq z P hP γ hγ h1).1
    · exact (hq z P ((hB.orbit_iface _ _ z.2).trans hP) γ hγ ((L.iface _ _ z.2).trans h1)).2.1
    · exact hq' z P hP γ hγ h1
  obtain ⟨h, hh⟩ := hM.exists_rest hB
  refine ⟨_, hh, fun z z' => ?_⟩
  ext w
  refine (mem_angleOf _).trans ?_
  by_cases hz : B.IsIface z z'
  · obtain ⟨P, γ, hP, hγ, h1, -⟩ := L.exists_rep (z := z) fun h => (hB.orbit_none _).1 h (Or.inl (Or.inr ⟨z', hz⟩))
    exact (exists_prop_of_true hz).trans ((hq ⟨(z, z'), hz⟩ P hP γ hγ h1).2.2 w).symm
  · rw [hB.angle_empty z z' hz]
    exact ⟨fun h => absurd h.1 hz, fun h => absurd h (notMem_empty _)⟩

end Center

end SFT
