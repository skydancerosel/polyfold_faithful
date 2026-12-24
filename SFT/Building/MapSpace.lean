import SFT.AsymptoticOperator
import SFT.Building.BuildingIso
import SFT.Building.Decoration
import SFT.Building.EndLocalization
import SFT.Building.SphereSurface

/-!
# The space of maps near a building, before gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1. The domain is a finite family `sigma Y` of closed noded
surfaces. The target `ℝ × Q` is embedded in `ℝ × ℝᴺ`.

* `endTerm`, `stdVal`: the asymptotic cylinder `(ε T s + c, γ(ε k t + m))` in the coordinates of an end, cut off by `β`.
* `BuildingDisks`: holomorphic coordinates at the nodal points and at the free punctures, with disjoint closed unit discs
  without marked points; `BuildingDisks.chart`, `BuildingDisks.isHolChart`, `BuildingDisks.disjoint_disc`.
* `IfacePair`, `FreePunct`, `PEnd`: the interface pairs, the free punctures and all ends. `NPar`: the parameters
  `(c, c', m, ϑ)` at an interface pair and `(c, m)` at a free puncture. `BaseLoops`: an embedding of `Q` and base
  parametrizations of the periodic orbits.
* `endSystem`: the weights `δ_m(γ_z)` at the punctures and `δ_m(∅)` at the nodes. **`ZSp`**: the sc-Banach space of the pairs
  `(n, h)`. **`mapOf`**: the map `q_n + h`. **`angleOf`**: its matching angles.
* `stdMap`: the standard part `q_n`; `mapOf_eq`, `contMDiffAt_stdMap`.

The parameters `m` and `ϑ` are real numbers, not classes modulo the periods, so a map with angles is given by the elements of a
coset of a lattice, see `same_iff` in `MapSpaceGroup.lean`.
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

/-! ## 1. The standard maps at the ends -/

section EndTerm

variable {X : NodedSurface} {N : ℕ}

/-- `χ_z q_z`: with `φ(x) = e^{-2π(s+it)}`, `|φ(x)| < 1`, the value `χ(s) (ε T s + c, γ(ε k t + m))`. -/
def endTerm (φ : OpenPartialHomeomorph X.S ℂ) (ε T : ℝ) (k : ℕ) (g : S¹ → RN N) (c m : ℝ) (x : X.S) : ℝ × RN N :=
  open Classical in
  if x ∈ φ.source ∧ φ x ≠ 0 ∧ ‖φ x‖ < 1 then
    β (radius (φ x)) •
      (ε * T * radius (φ x) + c, g ((ε * k * (-Complex.arg (φ x) / (2 * Real.pi)) + m : ℝ) : S¹))
  else 0

/-- `(ε T s + c, γ(ε k t + m))`. -/
def stdVal (ε T : ℝ) (k : ℕ) (g : S¹ → RN N) (c m : ℝ) (p : ℝ × ℝ) : ℝ × RN N :=
  (ε * T * p.1 + c, g ((ε * k * p.2 + m : ℝ) : S¹))

variable {φ : OpenPartialHomeomorph X.S ℂ} {z : X.S} {ε T : ℝ} {k : ℕ} {g : S¹ → RN N}

lemma stdVal_add_one (hε : IsEndSign ε) (c m s t : ℝ) : stdVal ε T k g c m (s, t + 1) = stdVal ε T k g c m (s, t) := by
  simp only [stdVal, AddCircle.coe_add (1 : ℝ) (_ * _) m, hε.coe_add_one]

/-- The formula holds in the whole chart, as the cut-off vanishes for `|φ(x)| ≥ 1`. -/
lemma endTerm_eq {c m : ℝ} {x : X.S} (hx : x ∈ φ.source) (h0 : φ x ≠ 0) :
    endTerm φ ε T k g c m x = β (cyl (φ x)).1 • stdVal ε T k g c m (cyl (φ x)) := by
  have h1 : (cyl (φ x)).1 = radius (φ x) := by rw [cyl, Complex.log_re, radius]
  have h2 : (cyl (φ x)).2 = -Complex.arg (φ x) / (2 * Real.pi) := by rw [cyl, Complex.log_im]
  rw [endTerm, stdVal, h1, h2]
  split_ifs with h
  · rfl
  · have h3 : 1 ≤ ‖φ x‖ := not_lt.1 fun h3 => h ⟨hx, h0, h3⟩
    rw [Real.smoothTransition.zero_of_nonpos, zero_smul]
    rw [radius]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.log_nonneg h3)) (by positivity)

/-- **The term in the polar coordinates.** -/
lemma endTerm_polar (hε : IsEndSign ε) {c m : ℝ} {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) :
    endTerm φ ε T k g c m (X.polar φ p) = β p.1 • stdVal ε T k g c m p := by
  have h1 : φ (X.polar φ p) = expPolar p := φ.right_inv hp
  rw [endTerm_eq (x := X.polar φ p) (φ.map_target hp) (by rw [h1]; exact expPolar_ne_zero p), h1]
  exact per_cyl (G := fun p => β p.1 • stdVal ε T k g c m p) (fun s t => by simp only [stdVal_add_one hε]) p

/-- Off the disc the term is zero. -/
lemma endTerm_eq_zero {c m : ℝ} {x : X.S} (h : x ∉ φ.symm '' closedBall 0 1) : endTerm φ ε T k g c m x = 0 := by
  rw [endTerm, if_neg]
  rintro ⟨h1, -, h2⟩
  exact h ⟨φ x, mem_closedBall_zero_iff.2 h2.le, φ.left_inv h1⟩

/-- The term is zero at the centre. -/
lemma endTerm_center (h : X.IsHolChart φ z) {c m : ℝ} : endTerm φ ε T k g c m z = 0 := by
  rw [endTerm, if_neg]
  exact fun h1 => h1.2.1 h.2.1

theorem isClosed_disc (ht : closedBall 0 1 ⊆ φ.target) : IsClosed (φ.symm '' closedBall 0 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (φ.continuousOn_symm.mono ht)).isClosed

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The term is smooth in the constants and in the point of the surface**, away from the centre. -/
theorem contMDiffAt_endTerm (hε : IsEndSign ε) (h : X.IsHolChart φ z) (ht : closedBall 0 1 ⊆ φ.target)
    (hg : ContDiff ℝ ∞ fun t : ℝ => g (t : S¹)) {c m : P → ℝ} (hc : ContDiff ℝ ∞ c) (hm : ContDiff ℝ ∞ m) {q : P × X.S}
    (hq : q.2 ≠ z) :
    ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN N) ∞ (fun q : P × X.S => endTerm φ ε T k g (c q.1) (m q.1) q.2) q := by
  obtain ⟨p, x⟩ := q
  by_cases hx : x ∈ φ.symm '' closedBall 0 1
  · obtain ⟨w, hw, rfl⟩ := hx
    have hs : φ.symm w ∈ φ.source := φ.map_target (ht hw)
    have h0 : φ (φ.symm w) ≠ 0 := fun h0 => hq (φ.injOn hs h.1 (h0.trans h.2.1.symm))
    obtain ⟨κ, hκ, hκe⟩ := exists_local_cyl h0
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : P × X.S => κ (φ q.2)) (p, φ.symm w) :=
      ContMDiffAt.comp (g := fun x => κ (φ x)) (p, φ.symm w) (hκ.contMDiffAt.comp _ (h.smooth _ hs)) contMDiffAt_snd
    have h2 : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => β q.2.1 • stdVal ε T k g (c q.1) (m q.1) q.2 := by
      refine (Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_snd)).smul ?_
      refine ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add (hc.comp contDiff_fst)).prodMk ?_
      exact hg.comp ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).add (hm.comp contDiff_fst))
    have h3 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, P × ℝ × ℝ) ∞ (fun q : P × X.S => (q.1, κ (φ q.2))) (p, φ.symm w) :=
      contMDiffAt_fst.prodMk_space h1
    refine (ContMDiffAt.comp (p, φ.symm w) h2.contMDiff.contMDiffAt h3).congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ x in 𝓝 (φ.symm w), x ∈ φ.source ∧ φ x ≠ 0 ∧ expPolar (κ (φ x)) = φ x :=
      Filter.Eventually.and (φ.open_source.mem_nhds hs) (((φ.continuousAt hs).eventually_ne h0).and ((φ.continuousAt hs).eventually hκe))
    filter_upwards [continuousAt_snd.eventually h4] with q ⟨h5, h6, h7⟩
    rw [endTerm_eq h5 h6]
    conv_lhs => rw [← h7]
    exact per_cyl (G := fun p => β p.1 • stdVal ε T k g (c q.1) (m q.1) p) (fun s t => by simp only [stdVal_add_one hε]) _
  · refine (contMDiffAt_const (c := (0 : ℝ × RN N))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((isClosed_disc ht).isOpen_compl.mem_nhds hx)] with q hq
    exact endTerm_eq_zero hq

end EndTerm

/-! ## 2. Coordinates at the nodal points and at the punctures -/

section SigmaChart

variable {I : Type} [Finite I] {Y : I → NodalSurface 0}

/-- The point `p` of the piece `c`. -/
def pieceMk (c : I) (p : (Y c).S) : (NodedSurface.sigma Y).S := ⟨c, p⟩

theorem isOpenEmbedding_pieceMk (c : I) : IsOpenEmbedding (pieceMk c : (Y c).S → (NodedSurface.sigma Y).S) :=
  IsOpenEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)

/-- A chart of the piece `c`. -/
def sigmaChart (c : I) (φ : OpenPartialHomeomorph (Y c).S ℂ) : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ :=
  haveI := (Y c).nonempty
  φ.lift_openEmbedding (isOpenEmbedding_pieceMk c)

variable (c : I) (φ : OpenPartialHomeomorph (Y c).S ℂ)

theorem sigmaChart_apply (p : (Y c).S) : sigmaChart c φ ⟨c, p⟩ = φ p :=
  have := (Y c).nonempty
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem sigmaChart_symm (z : ℂ) : (sigmaChart c φ).symm z = ⟨c, φ.symm z⟩ := by
  have := (Y c).nonempty
  rw [sigmaChart, OpenPartialHomeomorph.lift_openEmbedding_symm]; rfl

theorem sigmaChart_target : (sigmaChart c φ).target = φ.target :=
  have := (Y c).nonempty
  OpenPartialHomeomorph.lift_openEmbedding_target _ _

theorem sigmaChart_source : (sigmaChart c φ).source = Sigma.mk c '' φ.source :=
  have := (Y c).nonempty
  OpenPartialHomeomorph.lift_openEmbedding_source _ _

/-- The derivative of a map on the piece `c`. -/
theorem mfderiv_piece {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (NodedSurface.sigma Y).S → V} {g : (Y c).S → V}
    (h : ∀ p, f ⟨c, p⟩ = g p) (q : (Y c).S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) f (⟨c, q⟩ : (NodedSurface.sigma Y).S) : E2 →L[ℝ] V) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g q := by
  obtain rfl : g = fun p => f ⟨c, p⟩ := funext fun p => (h p).symm
  exact mfderiv_sigma (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, V)) f c q

theorem sigmaChart_isHolChart {p : (Y c).S} (h : (Y c).IsHolChart φ p) :
    (NodedSurface.sigma Y).IsHolChart (sigmaChart c φ) ⟨c, p⟩ := by
  refine ⟨?_, (sigmaChart_apply c φ p).trans h.2.1, ?_⟩
  · rw [sigmaChart_source]; exact ⟨p, h.1, rfl⟩
  · intro y hy
    rw [sigmaChart_source] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    have h1 : (fun p => sigmaChart c φ (⟨c, p⟩ : (NodedSurface.sigma Y).S)) = φ := funext fun p => sigmaChart_apply c φ p
    have h2 := mfderiv_piece c (fun p => sigmaChart_apply c φ p) q
    refine ⟨?_, fun v => ?_⟩
    · refine (mdifferentiableAt_sigma_iff (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, ℂ))).2 ?_
      exact (congrArg (fun f : (Y c).S → ℂ => MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) f q) h1).mpr (h.2.2 q hq).1
    · exact (congrArg (fun T : E2 →L[ℝ] ℂ => T ((Y c).j.J q v)) h2).trans
        (((h.2.2 q hq).2 v).trans (congrArg (fun T : E2 →L[ℝ] ℂ => Complex.I * T v) h2).symm)

theorem mem_nodalPts_sigma {x : (NodedSurface.sigma Y).S} : x ∈ (NodedSurface.sigma Y).nodalPts ↔ x.2 ∈ nodalPts (Y x.1) := by
  constructor
  · rintro ⟨_, ⟨c, q, hq, rfl⟩, hx⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
    exact ⟨q, hq, ha⟩
  · rintro ⟨q, hq, hx⟩
    exact ⟨_, ⟨x.1, q, hq, rfl⟩, Sym2.mem_map.2 ⟨x.2, hx, rfl⟩⟩

end SigmaChart

section Disks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} (B : BuildingData H (NodedSurface.sigma Y))

/-- Holomorphic coordinates at the nodal points, componentwise, and at the free punctures, whose closed unit discs are disjoint
and contain no marked points. -/
structure BuildingDisks where
  𝒟 : ∀ c, SmallDiskStructure (Y c)
  free : ∀ z, z ∈ B.neg ∪ B.pos → OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ
  free_hol : ∀ z hz, (NodedSurface.sigma Y).IsHolChart (free z hz) z
  free_target : ∀ z hz, closedBall 0 1 ⊆ (free z hz).target
  free_disjoint : ∀ z hz z' hz', z ≠ z' →
    Disjoint ((free z hz).symm '' closedBall 0 1) ((free z' hz').symm '' closedBall 0 1)
  free_nodal : ∀ z hz c x, Disjoint ((free z hz).symm '' closedBall 0 1) (Sigma.mk c '' (𝒟 c).cdisk x 1)
  free_mark : ∀ z hz, Disjoint ((free z hz).symm '' closedBall 0 1) B.mark
  node_mark : ∀ c x, Disjoint (Sigma.mk c '' (𝒟 c).cdisk x 1) B.mark

variable {B} (𝔅 : BuildingDisks B)

open Classical in
/-- The coordinate at a puncture or nodal point `z`; some coordinate at the other points. -/
def BuildingDisks.chart (z : (NodedSurface.sigma Y).S) : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ :=
  if h : z ∈ B.neg ∪ B.pos then 𝔅.free z h else
    if h : z.2 ∈ nodalPts (Y z.1) then sigmaChart z.1 ((𝔅.𝒟 z.1).chart ⟨z.2, h⟩) else
      ((NodedSurface.sigma Y).exists_isHolChart z).choose

namespace BuildingDisks

variable {𝔅} {z z' : (NodedSurface.sigma Y).S}

lemma chart_free (h : z ∈ B.neg ∪ B.pos) : 𝔅.chart z = 𝔅.free z h := dif_pos h

lemma chart_nodal (h : z ∉ B.neg ∪ B.pos) (h' : z.2 ∈ nodalPts (Y z.1)) :
    𝔅.chart z = sigmaChart z.1 ((𝔅.𝒟 z.1).chart ⟨z.2, h'⟩) := (dif_neg h).trans (dif_pos h')

/-- The coordinate at a nodal point of the piece `c`. -/
lemma chart_nodal' {c : I} (x : nodalPts (Y c)) (h : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos) :
    𝔅.chart ⟨c, x.1⟩ = sigmaChart c ((𝔅.𝒟 c).chart x) := chart_nodal h x.2

lemma chart_hol (z : (NodedSurface.sigma Y).S) : (NodedSurface.sigma Y).IsHolChart (𝔅.chart z) z := by
  by_cases h : z ∈ B.neg ∪ B.pos
  · rw [chart_free h]; exact 𝔅.free_hol z h
  · by_cases h' : z.2 ∈ nodalPts (Y z.1)
    · rw [chart_nodal h h']
      exact sigmaChart_isHolChart z.1 _ (SmallDiskStructure.isHolChart (𝒟 := 𝔅.𝒟 z.1) ⟨z.2, h'⟩)
    · rw [chart, dif_neg h, dif_neg h']
      exact ((NodedSurface.sigma Y).exists_isHolChart z).choose_spec

lemma free_or_nodal (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) : z ∈ B.neg ∪ B.pos ∨ z.2 ∈ nodalPts (Y z.1) := by
  rcases hz with hz | hz
  · rcases BuildingData.punct_subset_special hz with ((h | h) | h) | h
    · exact Or.inl (Or.inl h)
    · rcases hz with (hz | ⟨z', hz⟩) | (hz | ⟨z', hz⟩)
      · exact Or.inl (Or.inr hz)
      · exact Or.inr (mem_nodalPts_sigma.1 hz.mem_nodalPts.1)
      · exact Or.inl (Or.inl hz)
      · exact Or.inr (mem_nodalPts_sigma.1 hz.mem_nodalPts.2)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_nodalPts_sigma.1 h)
  · exact Or.inr (mem_nodalPts_sigma.1 hz)

theorem isHolChart (𝔅 : BuildingDisks B) (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    (NodedSurface.sigma Y).IsHolChart (𝔅.chart z) z ∧ closedBall 0 1 ⊆ (𝔅.chart z).target := by
  refine ⟨chart_hol z, ?_⟩
  by_cases h : z ∈ B.neg ∪ B.pos
  · rw [chart_free h]; exact 𝔅.free_target z h
  · have h' := (free_or_nodal hz).resolve_left h
    rw [chart_nodal h h', sigmaChart_target]
    exact (𝔅.𝒟 z.1).target _

/-- The disc at a nodal point. -/
lemma image_nodal {c : I} (x : nodalPts (Y c)) :
    (sigmaChart c ((𝔅.𝒟 c).chart x)).symm '' closedBall 0 1 = Sigma.mk c '' (𝔅.𝒟 c).cdisk x 1 := by
  rw [SmallDiskStructure.cdisk_eq_image le_rfl, image_image]
  exact image_congr fun w _ => sigmaChart_symm c _ w

/-- **The closed discs at different points are disjoint.** -/
theorem disjoint_disc (𝔅 : BuildingDisks B) (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts)
    (hz' : z' ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hne : z ≠ z') :
    Disjoint ((𝔅.chart z).symm '' closedBall 0 1) ((𝔅.chart z').symm '' closedBall 0 1) := by
  by_cases h : z ∈ B.neg ∪ B.pos <;> by_cases h' : z' ∈ B.neg ∪ B.pos
  · rw [chart_free h, chart_free h']; exact 𝔅.free_disjoint z h z' h' hne
  · rw [chart_free h, chart_nodal h' ((free_or_nodal hz').resolve_left h'), image_nodal]
    exact 𝔅.free_nodal z h _ _
  · rw [chart_free h', chart_nodal h ((free_or_nodal hz).resolve_left h), image_nodal]
    exact (𝔅.free_nodal z' h' _ _).symm
  · have h1 := (free_or_nodal hz).resolve_left h
    have h1' := (free_or_nodal hz').resolve_left h'
    rw [chart_nodal h h1, chart_nodal h' h1', image_nodal, image_nodal]
    obtain ⟨c, x⟩ := z
    obtain ⟨c', x'⟩ := z'
    by_cases hc : c = c'
    · subst hc
      refine (disjoint_image_iff sigma_mk_injective).2 (Set.disjoint_left.2 fun p hp hp' => ?_)
      have h2 := SmallDiskStructure.eq_of_mem hp hp'
      exact hne (congrArg (Sigma.mk c) (congrArg Subtype.val h2))
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, -, rfl⟩ ⟨p', -, h2⟩
      exact hc (congrArg Sigma.fst h2).symm

/-- **The discs contain no marked points.** -/
theorem disjoint_mark (𝔅 : BuildingDisks B) (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    Disjoint ((𝔅.chart z).symm '' closedBall 0 1) B.mark := by
  by_cases h : z ∈ B.neg ∪ B.pos
  · rw [chart_free h]; exact 𝔅.free_mark z h
  · rw [chart_nodal h ((free_or_nodal hz).resolve_left h), image_nodal]
    exact 𝔅.node_mark _ _

lemma mem_disc (𝔅 : BuildingDisks B) (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    z ∈ (𝔅.chart z).symm '' closedBall 0 1 :=
  ⟨0, mem_closedBall_self zero_le_one, by
    have h := (𝔅.isHolChart hz).1
    rw [← h.2.1]; exact (𝔅.chart z).left_inv h.1⟩

end BuildingDisks

end Disks

/-! ## 3. The parameters and the space of maps -/

section Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}

section Params

variable (B : BuildingData H (NodedSurface.sigma Y))

/-- The interface pairs, lower point first. -/
abbrev IfacePair := {z : (NodedSurface.sigma Y).S × (NodedSurface.sigma Y).S // B.IsIface z.1 z.2}

/-- The free punctures. -/
abbrev FreePunct := {z : (NodedSurface.sigma Y).S // z ∈ B.neg ∪ B.pos}

instance : Finite (IfacePair B) :=
  have : Finite ↥((NodedSurface.sigma Y).nodalPts ×ˢ (NodedSurface.sigma Y).nodalPts) :=
    ((NodedSurface.sigma Y).finite_nodalPts.prod (NodedSurface.sigma Y).finite_nodalPts).to_subtype
  Finite.of_injective
    (fun z : IfacePair B => (⟨z.1, z.2.mem_nodalPts⟩ : ↥((NodedSurface.sigma Y).nodalPts ×ˢ (NodedSurface.sigma Y).nodalPts)))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

instance : Fintype (IfacePair B) := Fintype.ofFinite _

variable {B} in
/-- The free punctures of a building are finite in number. -/
abbrev BuildingData.IsBuilding.fintypeFree {k : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ) : Fintype (FreePunct B) :=
  (hB.finite_neg.union hB.finite_pos).fintype

/-- The lifted parameters `(c^x, c^y, m, ϑ)` at the interface pairs, `(c, m)` at the free punctures. -/
abbrev NPar := (IfacePair B → ℝ × ℝ × ℝ × ℝ) × (FreePunct B → ℝ × ℝ)

/-- The period of the orbit at `z`; `1` away from the punctures. -/
def perOf (z : (NodedSurface.sigma Y).S) : ℝ := (B.orbit z).elim 1 fun P => P.1.T

/-- The covering number of the orbit at `z`; `1` away from the punctures. -/
def covOf (z : (NodedSurface.sigma Y).S) : ℕ := (B.orbit z).elim 1 fun P => P.1.k

/-- An embedding of `Q` in `ℝᴺ`, and base parametrizations of the orbits, the same at both points of an interface pair. -/
structure BaseLoops (N : ℕ) where
  emb : Q → RN N
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ emb
  embedding : IsEmbedding emb
  immersion : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) emb q)
  γ : (NodedSurface.sigma Y).S → AddCircle (1 : ℝ) → Q
  mem : ∀ z P, B.orbit z = some P → ∃ γ' ∈ P.1.reps, γ z = γ'.1
  iface : ∀ z z', B.IsIface z z' → γ z = γ z'

/-- The ends of the punctured surface: lower ends and upper ends of the interface pairs, and free punctures. -/
abbrev PEnd := IfacePair B ⊕ IfacePair B ⊕ FreePunct B

end Params

variable {B : BuildingData H (NodedSurface.sigma Y)}

namespace PEnd

/-- The puncture. -/
def pt : PEnd B → (NodedSurface.sigma Y).S
  | .inl z => z.1.1
  | .inr (.inl z) => z.1.2
  | .inr (.inr z) => z.1

open Classical in
/-- The sign of the puncture. -/
def sgn : PEnd B → ℝ
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr z) => if z.1 ∈ B.pos then 1 else -1

/-- The asymptotic constant of `n`. -/
def cst : PEnd B → NPar B → ℝ
  | .inl z, n => (n.1 z).1
  | .inr (.inl z), n => (n.1 z).2.1
  | .inr (.inr z), n => (n.2 z).1

/-- The phase of `n`: `m` at the lower end, `m + kϑ` at the upper end of an interface pair. -/
def phase : PEnd B → NPar B → ℝ
  | .inl z, n => (n.1 z).2.2.1
  | .inr (.inl z), n => (n.1 z).2.2.1 + covOf B z.1.1 * (n.1 z).2.2.2
  | .inr (.inr z), n => (n.2 z).2

lemma isEndSign : ∀ e : PEnd B, IsEndSign e.sgn
  | .inl _ => Or.inl rfl
  | .inr (.inl _) => Or.inr rfl
  | .inr (.inr z) => by
    by_cases h : z.1 ∈ B.pos
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)

lemma pt_mem : ∀ e : PEnd B, e.pt ∈ B.punct
  | .inl z => Or.inl (Or.inr ⟨_, z.2⟩)
  | .inr (.inl z) => Or.inr (Or.inr ⟨_, z.2⟩)
  | .inr (.inr z) => z.2.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)

theorem exists_pt {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct) : ∃ e : PEnd B, e.pt = z := by
  rcases hz with (hz | ⟨z', hz⟩) | (hz | ⟨z', hz⟩)
  · exact ⟨.inr (.inr ⟨z, Or.inr hz⟩), rfl⟩
  · exact ⟨.inl ⟨(z, z'), hz⟩, rfl⟩
  · exact ⟨.inr (.inr ⟨z, Or.inl hz⟩), rfl⟩
  · exact ⟨.inr (.inl ⟨(z', z), hz⟩), rfl⟩

end PEnd

section Combinatorics

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀)

/-- The partner of a nodal point is unique. -/
theorem nodes_unique {X : NodedSurface} {x y z : X.S} (h : s(x, y) ∈ X.nodes) (h' : s(x, z) ∈ X.nodes) : y = z :=
  Sym2.congr_right.1 (X.disjoint _ h _ h' x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))

include hB in
theorem PEnd.pt_injective : Injective (PEnd.pt : PEnd B → (NodedSurface.sigma Y).S) := by
  have hfree : ∀ (z : FreePunct B) {x y : (NodedSurface.sigma Y).S}, s(x, y) ∈ (NodedSurface.sigma Y).nodes → z.1 ≠ x := by
    rintro ⟨z, hz⟩ x y hxy rfl
    refine Set.disjoint_left.1 hB.free_nodal ?_ ⟨_, hxy, Sym2.mem_mk_left _ _⟩
    exact hz.elim (fun h => Or.inl (Or.inl h)) Or.inr
  have hud : ∀ z z' : IfacePair B, z.1.1 ≠ z'.1.2 := fun ⟨⟨a, b⟩, h1, h2⟩ ⟨⟨a', b'⟩, h1', h2'⟩ h => by
    simp only at h h1 h2 h1' h2'
    subst h
    have h3 := nodes_unique h1 (Sym2.eq_swap ▸ h1')
    subst h3; omega
  rintro (z | z | z) (z' | z' | z') h
  · obtain ⟨⟨a, b⟩, h1⟩ := z
    obtain ⟨⟨a', b'⟩, h1'⟩ := z'
    obtain rfl : a = a' := h
    obtain rfl := nodes_unique h1.1 h1'.1
    rfl
  · exact absurd h (hud z z')
  · exact absurd h.symm (hfree z' z.2.1)
  · exact absurd h.symm (hud z' z)
  · obtain ⟨⟨a, b⟩, h1⟩ := z
    obtain ⟨⟨a', b'⟩, h1'⟩ := z'
    obtain rfl : b = b' := h
    obtain rfl := nodes_unique (Sym2.eq_swap ▸ h1.1) (Sym2.eq_swap ▸ h1'.1)
    rfl
  · exact absurd h.symm (hfree z' (Sym2.eq_swap ▸ z.2.1))
  · exact absurd h (hfree z z'.2.1)
  · exact absurd h (hfree z (Sym2.eq_swap ▸ z'.2.1))
  · rw [show z = z' from Subtype.ext h]

include hB in
/-- The partner of a nodal point which is not a puncture is not a puncture, and lies on the same floor. -/
theorem notMem_punct_of_node {x y : (NodedSurface.sigma Y).S} (h : s(x, y) ∈ (NodedSurface.sigma Y).nodes)
    (hx : x ∉ B.punct) : y ∉ B.punct ∧ B.floor x = B.floor y := by
  have h1 : B.floor x = B.floor y := by
    rcases hB.floor_node x y h with h1 | h1 | h1
    · exact h1
    · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
    · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx
  refine ⟨fun hy => ?_, h1⟩
  have hf : y ∉ B.neg ∪ B.mark ∪ B.pos := fun h' => Set.disjoint_left.1 hB.free_nodal h' ⟨_, h, Sym2.mem_mk_right _ _⟩
  rcases hy with (hy | ⟨z, hz⟩) | (hy | ⟨z, hz⟩)
  · exact hf (Or.inr hy)
  · have h2 := nodes_unique (Sym2.eq_swap ▸ h) hz.1
    subst h2; have := hz.2; omega
  · exact hf (Or.inl (Or.inl hy))
  · have h2 := nodes_unique (Sym2.eq_swap ▸ h) (Sym2.eq_swap ▸ hz.1)
    subst h2; have := hz.2; omega

end Combinatorics

section Space

variable (δ : WeightSequence J)

/-- The weights of `B`: `δ_m(γ_z)` at the punctures, `δ_m(∅)` elsewhere. -/
def endSystem (hB : B.IsBuilding 3 (δ.δ 0).δ) : EndSystem (NodedSurface.sigma Y) where
  Γ := B.punct
  D := {p | p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ x ∈ p, x ∉ B.punct}
  finite := hB.finite_punct
  sub _ h := h.1
  disj _ h := h.2
  w m x := (δ.δ m).δ (B.orbit x)
  pos _ := (δ.δ 0).pos _
  mono _ := δ.strictMono _
  lt m _ := (δ.δ m).lt _

variable {δ}

theorem mem_pts_iff (hB : B.IsBuilding 3 (δ.δ 0).δ) {x : (NodedSurface.sigma Y).S} :
    x ∈ (endSystem δ hB).pts ↔ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := by
  constructor
  · rintro (h | ⟨p, hp, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp.1, hx⟩
  · intro h
    by_cases hx : x ∈ B.punct
    · exact Or.inl hx
    · obtain ⟨p, hp, hxp⟩ := h.resolve_left hx
      refine Or.inr ⟨p, ⟨hp, ?_⟩, hxp⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxp
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hx
      · exact (notMem_punct_of_node hB hp hx).1

theorem BuildingDisks.isDisk (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ) {z : (NodedSurface.sigma Y).S}
    (hz : z ∈ (endSystem δ hB).pts) : (endSystem δ hB).IsDisk (𝔅.chart z) z where
  hol := chart_hol z
  target := (𝔅.isHolChart ((mem_pts_iff hB).1 hz)).2
  sep y hy hys hy1 := by
    by_contra hne
    refine Set.disjoint_left.1 (𝔅.disjoint_disc ((mem_pts_iff hB).1 hy) ((mem_pts_iff hB).1 hz) hne)
      (𝔅.mem_disc ((mem_pts_iff hB).1 hy)) ⟨𝔅.chart z y, mem_closedBall_zero_iff.2 hy1, (𝔅.chart z).left_inv hys⟩

variable (δ)

/-- **The model space** `ℝ^{…} ⊕ H_σ`, values in `ℝ × ℝᴺ`. -/
def ZSp (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) : ScBanach :=
  haveI := hB.fintypeFree
  (ScBanach.const (NPar B)).prod ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))

namespace ZSp

variable {δ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}

/-- The element `(n, h)`. -/
def mk (m : NPar B) (h : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0) : (ZSp δ hB N) 0 := (m, h)

/-- The parameters `n` of `(n, h)`. -/
def par (v : (ZSp δ hB N) 0) : NPar B := v.1

/-- The part `h` of `(n, h)`. -/
def rest (v : (ZSp δ hB N) 0) : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0 := v.2

@[simp] lemma par_mk (m : NPar B) (h : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0) : par (mk m h : (ZSp δ hB N) 0) = m := rfl
@[simp] lemma rest_mk (m : NPar B) (h : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0) : rest (mk m h : (ZSp δ hB N) 0) = h := rfl

theorem ext {v w : (ZSp δ hB N) 0} (h : par v = par w) (h' : rest v = rest w) : v = w := Prod.ext h h'

end ZSp

/-- **The map `q_n + h`** of `v = (n, h)`, `q_n = Σ_z χ_z q_z`. At an interface pair with `n = (c, c', m, ϑ)` the lower
end is `(Ts + c, γ(kt + m))`, the upper one `(Ts' + c', γ(kt' + m + kϑ))`. The value at a puncture is not used. -/
def mapOf (𝔅 : BuildingDisks B) {N : ℕ} (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) (v : (ZSp δ hB N) 0)
    (x : (NodedSurface.sigma Y).S) : ℝ × RN N :=
  let n : NPar B := ZSp.par v
  ((endSystem δ hB).fnEquiv (ℝ × RN N) 3 (by norm_num) 0 (ZSp.rest v) : (NodedSurface.sigma Y).S → ℝ × RN N) x +
  (∑ᶠ z : IfacePair B, (endTerm (𝔅.chart z.1.1) 1 (perOf B z.1.1) (covOf B z.1.1) (L.emb ∘ L.γ z.1.1) (n.1 z).1
      (n.1 z).2.2.1 x +
    endTerm (𝔅.chart z.1.2) (-1) (perOf B z.1.1) (covOf B z.1.1) (L.emb ∘ L.γ z.1.1) (n.1 z).2.1
      ((n.1 z).2.2.1 + covOf B z.1.1 * (n.1 z).2.2.2) x)) +
  ∑ᶠ z : FreePunct B, open Classical in endTerm (𝔅.chart z.1) (if z.1 ∈ B.pos then 1 else -1) (perOf B z.1) (covOf B z.1)
      (L.emb ∘ L.γ z.1) (n.2 z).1 (n.2 z).2 x

/-- **The angles of `(n, h)`**: at an interface pair the class of the `(v, w)` with `dφ_z(v) dφ_z'(w) ∈ ℝ_{>0} e^{-2πiϑ}`. -/
def angleOf (𝔅 : BuildingDisks B) {N : ℕ} (hB : B.IsBuilding 3 (δ.δ 0).δ) (v : (ZSp δ hB N) 0)
    (z z' : (NodedSurface.sigma Y).S) : Set (E2 × E2) :=
  {w | ∃ h : B.IsIface z z', ∃ r : ℝ, 0 < r ∧
    (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝔅.chart z) z w.1) * (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝔅.chart z') z' w.2) =
      r * Complex.exp (-2 * Real.pi * ((ZSp.par v).1 ⟨(z, z'), h⟩).2.2.2 * Complex.I)}

theorem mem_angleOf {𝔅 : BuildingDisks B} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v : (ZSp δ hB N) 0}
    {z z' : (NodedSurface.sigma Y).S} {w : E2 × E2} : w ∈ angleOf δ 𝔅 hB v z z' ↔ ∃ h : B.IsIface z z', ∃ r : ℝ, 0 < r ∧
      (NodedSurface.sigma Y).dφ (𝔅.chart z) z w.1 * (NodedSurface.sigma Y).dφ (𝔅.chart z') z' w.2 =
        r * Complex.exp (-2 * Real.pi * ((ZSp.par v).1 ⟨(z, z'), h⟩).2.2.2 * Complex.I) := Iff.rfl

end Space

end Local

/-! ## 4. The standard part `q_n` -/

section Standard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}

/-- The term of `q_n` at the end `e`. -/
def endPart (𝔅 : BuildingDisks B) (L : BaseLoops B N) (e : PEnd B) (n : NPar B) (x : (NodedSurface.sigma Y).S) : ℝ × RN N :=
  endTerm (𝔅.chart e.pt) e.sgn (perOf B e.pt) (covOf B e.pt) (L.emb ∘ L.γ e.pt) (e.cst n) (e.phase n) x

/-- `q_n = Σ_z χ_z q_z`. -/
def stdMap (𝔅 : BuildingDisks B) (L : BaseLoops B N) (n : NPar B) (x : (NodedSurface.sigma Y).S) : ℝ × RN N :=
  ∑ᶠ e : PEnd B, endPart 𝔅 L e n x

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N}

theorem mapOf_eq {δ : WeightSequence J} (hB : B.IsBuilding 3 (δ.δ 0).δ) (v : (ZSp δ hB N) 0) (x : (NodedSurface.sigma Y).S) :
    mapOf δ 𝔅 L hB v x = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 x (ZSp.rest v) + stdMap 𝔅 L (ZSp.par v) x := by
  have := hB.fintypeFree
  have hT : ∀ z : IfacePair B, perOf B z.1.2 = perOf B z.1.1 := fun z => by rw [perOf, perOf, hB.orbit_iface _ _ z.2]
  have hk : ∀ z : IfacePair B, covOf B z.1.2 = covOf B z.1.1 := fun z => by rw [covOf, covOf, hB.orbit_iface _ _ z.2]
  have hγ : ∀ z : IfacePair B, L.γ z.1.2 = L.γ z.1.1 := fun z => (L.iface _ _ z.2).symm
  rw [mapOf, stdMap, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Finset.sum_add_distrib, EndSystem.fnEquiv_apply, add_assoc, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ => ?_) rfl))
  simp only [endPart, PEnd.pt, PEnd.sgn, PEnd.cst, PEnd.phase, hT, hk, hγ]

theorem endPart_eq_zero {e : PEnd B} {m : NPar B} {x : (NodedSurface.sigma Y).S}
    (h : x ∉ (𝔅.chart e.pt).symm '' closedBall 0 1) : endPart 𝔅 L e m x = 0 := endTerm_eq_zero h

theorem finite_pEnd {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) : Finite (PEnd B) := by
  have := hB.fintypeFree; infer_instance

section Building

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀)
include hB

/-- **In the disc at `z` only the term of `z` is present.** -/
theorem stdMap_of_mem (m : NPar B) {e : PEnd B} {x : (NodedSurface.sigma Y).S} (hx : x ∈ (𝔅.chart e.pt).symm '' closedBall 0 1) :
    stdMap 𝔅 L m x = endPart 𝔅 L e m x :=
  finsum_eq_single _ e fun e' he => endPart_eq_zero fun hx' =>
    Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl e'.pt_mem) (Or.inl e.pt_mem) fun h => he (PEnd.pt_injective hB h)) hx' hx

/-- `q_n` in the polar coordinates at a puncture. -/
theorem stdMap_polar (m : NPar B) (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    stdMap 𝔅 L m ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) =
      β p.1 • stdVal e.sgn (perOf B e.pt) (covOf B e.pt) (L.emb ∘ L.γ e.pt) (e.cst m) (e.phase m) p := by
  have h1 : expPolar p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by
    rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
  refine (stdMap_of_mem hB m (e := e) ⟨_, h1, rfl⟩).trans ?_
  exact endTerm_polar e.isEndSign ((𝔅.isHolChart (Or.inl e.pt_mem)).2 h1)

omit hB in
/-- `q_n` vanishes off the discs of the punctures. -/
theorem stdMap_of_notMem (m : NPar B) {x : (NodedSurface.sigma Y).S}
    (hx : ∀ z ∈ B.punct, x ∉ (𝔅.chart z).symm '' closedBall 0 1) : stdMap 𝔅 L m x = 0 := by
  rw [stdMap, finsum_congr fun e => endPart_eq_zero (hx _ e.pt_mem), finsum_zero]

/-- `q_n` vanishes near the nodal points which are not punctures. -/
theorem stdMap_near_node {x : (NodedSurface.sigma Y).S} (hx : x ∉ B.punct)
    (hx' : x ∈ (NodedSurface.sigma Y).nodalPts) : ∀ᶠ y in 𝓝 x, ∀ m : NPar B, stdMap 𝔅 L m y = 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ z ∈ B.punct, y ∉ (𝔅.chart z).symm '' closedBall 0 1 := by
    refine (eventually_all_finite hB.finite_punct).2 fun z hz => ?_
    refine (isClosed_disc (𝔅.isHolChart (Or.inl hz)).2).isOpen_compl.mem_nhds fun hcon => ?_
    exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inr hx') (Or.inl hz) fun h => hx (h ▸ hz)) (𝔅.mem_disc (Or.inr hx')) hcon
  filter_upwards [h1] with y hy m
  exact stdMap_of_notMem m hy

omit hB in
lemma BaseLoops.exists_rep (L : BaseLoops B N) {z : (NodedSurface.sigma Y).S} (hz : B.orbit z ≠ none) :
    ∃ (P : orbits H) (γ : EmbeddedLoop E Q), B.orbit z = some P ∧ γ ∈ P.1.reps ∧ L.γ z = γ.1 ∧ perOf B z = P.1.T ∧
      covOf B z = P.1.k := by
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 hz
  obtain ⟨γ, hγ, h1⟩ := L.mem z P hP
  exact ⟨P, γ, hP, hγ, h1, by rw [perOf, hP]; rfl, by rw [covOf, hP]; rfl⟩

lemma BaseLoops.contDiff (L : BaseLoops B N) {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct) :
    ContDiff ℝ ∞ fun t : ℝ => (L.emb ∘ L.γ z) (t : S¹) := by
  obtain ⟨P, γ, -, -, h1, -⟩ := L.exists_rep (z := z) fun h => (hB.orbit_none z).1 h hz
  rw [h1]
  exact (L.smooth.comp γ.2.smooth).contDiff

variable [Fintype (FreePunct B)]

omit hB in
theorem PEnd.contDiff_cst : ∀ e : PEnd B, ContDiff ℝ ∞ e.cst
  | .inl z => contDiff_fst.comp ((contDiff_apply _ _ z).comp contDiff_fst)
  | .inr (.inl z) => contDiff_fst.comp (contDiff_snd.comp ((contDiff_apply _ _ z).comp contDiff_fst))
  | .inr (.inr z) => contDiff_fst.comp ((contDiff_apply _ _ z).comp contDiff_snd)

omit hB in
theorem PEnd.contDiff_phase : ∀ e : PEnd B, ContDiff ℝ ∞ e.phase
  | .inl z => contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp ((contDiff_apply _ _ z).comp contDiff_fst)))
  | .inr (.inl z) => (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp ((contDiff_apply _ _ z).comp contDiff_fst)))).add
      (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp ((contDiff_apply _ _ z).comp contDiff_fst)))))
  | .inr (.inr z) => contDiff_snd.comp ((contDiff_apply _ _ z).comp contDiff_snd)

/-- **`q_n(x)` is smooth in `(n, x)`** for `x` off the punctures. -/
theorem contMDiffAt_stdMap {q : NPar B × (NodedSurface.sigma Y).S} (hq : q.2 ∉ B.punct) :
    ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN N) ∞
      (fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) q := by
  simp only [stdMap, finsum_eq_sum_of_fintype]
  refine ContMDiffAt.sum fun e _ => ?_
  have h1 := 𝔅.isHolChart (Or.inl e.pt_mem)
  exact contMDiffAt_endTerm e.isEndSign h1.1 h1.2 (L.contDiff hB e.pt_mem) e.contDiff_cst e.contDiff_phase
    fun h => hq (h ▸ e.pt_mem)

end Building

end Standard

end SFT
