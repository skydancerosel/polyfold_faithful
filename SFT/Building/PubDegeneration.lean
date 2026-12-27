import SFT.Building.NeckSides

/-!
# The degeneration which belongs to a convergent sequence of buildings

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4 and 4.5.  From the maps `φ_n` of a sequence with `PubLim` we obtain coordinates near the points which are not nodal, and coordinates
`z w = c_n` on the necks.

* `exists_symm_choice`: a choice for each pair of an involution without fixed points.
* `PubMap.nbhd`: the neighbourhoods of the necks.
* **`PubLim.exists_degInput`**: the data `DegInput` for the maps `φ_n` along an ultrafilter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure

noncomputable section

namespace SFT

/-- **A symmetric choice for the pairs `{x, τ x}`.** -/
theorem exists_symm_choice {I D T : Type} {τ : I → I} (hτ : ∀ x, τ (τ x) = x) (hne : ∀ x, τ x ≠ x) {R : I → D → T → T → Prop} (h : ∀ x, ∃ c a b, R x c a b) (hs : ∀ x c a b, R x c a b → R (τ x) c b a) :
    ∃ (c : I → D) (W : I → T), (∀ x, c (τ x) = c x) ∧ ∀ x, R x (c x) (W x) (W (τ x)) := by
  classical
  choose c a b hR using h
  let s : I → Prop := fun x => WellOrderingRel x (τ x)
  have h1 : ∀ x, s x → ¬ s (τ x) := fun x hx hx' => by
    simp only [s, hτ] at hx'; exact _root_.asymm_of WellOrderingRel hx hx'
  have h2 : ∀ x, ¬ s x → s (τ x) := fun x hx => by
    simp only [s, hτ]
    exact ((trichotomous_of WellOrderingRel x (τ x)).resolve_left hx).resolve_left (hne x).symm
  refine ⟨fun x => if s x then c x else c (τ x), fun x => if s x then a x else b (τ x), fun x => ?_, fun x => ?_⟩
  · by_cases hx : s x
    · simp only [hτ, if_neg (h1 x hx), if_pos hx]
    · simp only [if_pos (h2 x hx), if_neg hx]
  · by_cases hx : s x
    · simp only [hτ, if_neg (h1 x hx), if_pos hx]; exact hR x
    · simp only [if_pos (h2 x hx), if_neg hx]
      have := hs _ _ _ _ (hR (τ x)); rwa [hτ] at this

/-- Approximate solutions give a sequence of solutions. -/
theorem exists_lift_seq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {T : ℕ → ℂ → Prop} {ζ : ℕ → ℂ} {z : ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 z)) (h : ∀ ε, 0 < ε → ∀ᶠ n in 𝒰, ∃ z', ‖z' - ζ n‖ ≤ ε ∧ T n z') :
    ∃ ζ' : ℕ → ℂ, Tendsto ζ' 𝒰 (𝓝 z) ∧ ∀ᶠ n in 𝒰, T n (ζ' n) := by
  classical
  have key : ∀ n, (∃ z', T n z') → ∃ z', T n z' ∧ dist (ζ n) z' < infDist (ζ n) {z' | T n z'} + 1 / (n + 1 : ℝ) := fun n hn => by
    obtain ⟨y, hy, h1⟩ := (infDist_lt_iff (s := {z' | T n z'}) hn).1 (lt_add_of_pos_right (infDist (ζ n) {z' | T n z'}) (by positivity : 0 < 1 / (n + 1 : ℝ)))
    exact ⟨y, hy, h1⟩
  let ζ' : ℕ → ℂ := fun n => if hn : ∃ z', T n z' then (key n hn).choose else 0
  have hζ' : ∀ n (hn : ∃ z', T n z'), T n (ζ' n) ∧ dist (ζ n) (ζ' n) < infDist (ζ n) {z' | T n z'} + 1 / (n + 1 : ℝ) := fun n hn => by
    simp only [ζ', dif_pos hn]; exact (key n hn).choose_spec
  refine ⟨ζ', ?_, (h 1 one_pos).mono fun n ⟨z', _, hz'⟩ => (hζ' n ⟨z', hz'⟩).1⟩
  have h1 : Tendsto (fun n => dist (ζ n) (ζ' n)) 𝒰 (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left h𝒰 |>.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h (ε / 2) (half_pos hε), h2] with n ⟨z', h3, h4⟩ h5
    have h6 := (hζ' n ⟨z', h4⟩).2
    have h7 : infDist (ζ n) {z' | T n z'} ≤ ε / 2 := (infDist_le_dist_of_mem h4).trans (by rw [dist_comm, dist_eq_norm]; exact h3)
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]; linarith
  exact (tendsto_iff_of_dist h1).1 hζ

theorem SideChart.congr {𝒰 : Ultrafilter ℕ} {Z : ℕ → NodalSurface 0} {f : ∀ n, ℂ → (Z n).S} {c : ℕ → ℂ} {W : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} {A A' : ∀ n, ℝ → Set (Z n).S} (h : SideChart 𝒰 f c W A)
    (hA : ∀ᶠ n in 𝒰, ∀ κ, A' n κ = A n κ) : SideChart 𝒰 f c W A' :=
  ⟨h.hol, h.target, h.app, h.inv, fun κ h1 h2 => by filter_upwards [h.sub κ h1 h2, hA] with n a1 a2 t ht; exact a1 t (a2 κ ▸ ht),
    fun κ h1 h2 => by filter_upwards [h.sup κ h1 h2, hA] with n a1 a2 t b1 b2 b3; rw [a2]; exact a1 t b1 b2 b3⟩

/-- **A coordinate of radius `16`** at a point which is not nodal, off a finite set. -/
theorem exists_wide_coord (X : NodalSurface 0) {q : X.S} (hq : q ∉ General.nodalPts X) {F : Set X.S} (hF : F.Finite) :
    ∃ ψ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X ψ ∧ q ∈ ψ.source ∧ ψ q = 0 ∧ closedBall 0 16 ⊆ ψ.target ∧ ∀ z, ‖z‖ ≤ 16 → ψ.symm z ∉ General.nodalPts X ∧ (z ≠ 0 → ψ.symm z ∉ F) := by
  obtain ⟨χ, h1, h2, h3⟩ := p1so_exists_holChart X q
  have h0 : (0 : ℂ) ∈ χ.target := h3 ▸ χ.map_source h2
  have hs : χ.symm 0 = q := by rw [← h3]; exact χ.left_inv h2
  have hN : (General.nodalPts X)ᶜ ∩ (F \ {q})ᶜ ∈ 𝓝 (χ.symm 0) := by
    rw [hs]
    exact inter_mem ((General.finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hq) ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ χ.target := χ.open_target.mem_nhds h0
  obtain ⟨ε, hε, h5⟩ := Metric.nhds_basis_ball.mem_iff.1 (h4.and ((χ.continuousAt_symm h0).eventually hN))
  let l : SphereScale := ⟨max 2 (17 / ε), le_max_left _ _⟩
  have hl : ∀ z : ℂ, ‖z‖ ≤ 16 → z / l.1 ∈ ball (0 : ℂ) ε := fun z hz => by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg l.pos.le, div_lt_iff₀ l.pos]
    have : 17 / ε ≤ l.1 := le_max_right _ _
    rw [div_le_iff₀ hε] at this; linarith
  have hh := holChart_scl_chart (k := X.j) ⟨h1.smooth, h1.smooth_symm, h1.holo⟩ l
  refine ⟨scl l χ, ⟨hh.smooth, hh.smooth_symm, hh.holo⟩, by rw [scl_source]; exact h2, by rw [scl_apply, h3, mul_zero], fun z hz => mem_scl_target (h5 (hl z (mem_closedBall_zero_iff.1 hz))).1, fun z hz => ?_⟩
  have h6 := h5 (hl z hz)
  rw [scl_symm]
  refine ⟨h6.2.1, fun hz0 hF' => h6.2.2 ⟨hF', fun h7 => hz0 ?_⟩⟩
  have h8 : z / l.1 = 0 := by rw [← χ.right_inv h6.1, show χ.symm (z / l.1) = q from h7, h3]
  exact (div_eq_zero_iff.1 h8).resolve_right l.ne_zero

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m}

/-! ## 1. The neighbourhoods of the necks -/

section One

variable {X Z : NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {B' : BuildingData H (NodedSurface.ofNodal Z)} {χ : X.S → OpenPartialHomeomorph X.S ℂ} {r : X.S → X.S → Circle} {φ : X.S → Z.S}
  {gl : X.S → X.S → Prop} {Γ : X.S → X.S → Circle → Z.S} {pt : X.S → Z.S} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale}

namespace PubMap

/-- The image of the punctured disc of radius `κ` at `x`. -/
def side (φ : X.S → Z.S) (𝒟 : SmallDiskStructure X) (x : General.nodalPts X) (κ : ℝ) : Set Z.S := (fun z => φ (𝒟.pt x z)) '' {z | 0 < ‖z‖ ∧ ‖z‖ < κ}

/-- **The neighbourhoods of the neck, or of the nodal point, at `x`**. -/
def nbhd (φ : X.S → Z.S) (gl : X.S → X.S → Prop) (Γ : X.S → X.S → Circle → Z.S) (pt : X.S → Z.S) (𝒟 : SmallDiskStructure X) (x : General.nodalPts X) (κ : ℝ) : Set Z.S :=
  {t | t ∈ side φ 𝒟 x κ ∨ t ∈ range (limC gl Γ pt x) ∨ (gl x.1 (partner x).1 ∧ t ∈ side φ 𝒟 (partner x) κ)}

theorem side_mono {x : General.nodalPts X} {κ κ' : ℝ} (h : κ ≤ κ') : side φ 𝒟 x κ ⊆ side φ 𝒟 x κ' := image_mono fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

theorem nbhd_mono {x : General.nodalPts X} {κ κ' : ℝ} (h : κ ≤ κ') : nbhd φ gl Γ pt 𝒟 x κ ⊆ nbhd φ gl Γ pt 𝒟 x κ' := by
  rintro t (h1 | h1 | h1)
  · exact Or.inl (side_mono h h1)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨h1.1, side_mono h h1.2⟩)

theorem nbhd_of_not {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) (κ : ℝ) : nbhd φ gl Γ pt 𝒟 x κ = pointSet (fun z => φ (𝒟.pt x z)) (pt x.1) κ := by
  ext t
  rw [nbhd, mem_setOf_eq, limC_of_not hx]
  exact ⟨fun h => h.elim Or.inl fun h => h.elim Or.inr fun h => absurd h.1 hx, fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)⟩

theorem nbhd_of {x : General.nodalPts X} (hx : gl x.1 (partner x).1) (κ : ℝ) : nbhd φ gl Γ pt 𝒟 x κ = neckSet ![fun z => φ (𝒟.pt x z), fun z => φ (𝒟.pt (partner x) z)] (Γ x.1 (partner x).1) κ := by
  ext t
  rw [nbhd, mem_setOf_eq, limC_of hx, neckSet, Set.mem_union, mem_iUnion, Fin.exists_fin_two]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h.2)
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hx, h⟩)
    · exact Or.inr (Or.inl h)

variable (h : PubMap (Z := NodedSurface.ofNodal Z) B B' χ r φ gl Γ pt)
include h

theorem nbhd_partner {x : General.nodalPts X} (hx : gl x.1 (partner x).1) (κ : ℝ) : nbhd φ gl Γ pt 𝒟 (partner x) κ = nbhd φ gl Γ pt 𝒟 x κ := by
  ext t
  rw [nbhd, nbhd, mem_setOf_eq, mem_setOf_eq, h.range_partner hx, partner_partner]
  have h1 := h.gl_symm _ _ hx
  tauto

theorem nbhd_disjoint (w : WideDisks χ 𝒟 F l) {x y : General.nodalPts X} (h1 : y ≠ x) (h2 : y = partner x → ¬ gl x.1 (partner x).1) : Disjoint (nbhd φ gl Γ pt 𝒟 x 1) (nbhd φ gl Γ pt 𝒟 y 1) := by
  have hs : ∀ a b : General.nodalPts X, a ≠ b → ∀ t, t ∈ side φ 𝒟 a 1 → t ∉ side φ 𝒟 b 1 := by
    rintro a b hab _ ⟨z, ⟨b1, b2⟩, rfl⟩ ⟨z', ⟨b3, b4⟩, b5⟩
    exact hab (h.inj_side w b3 (b4.trans (by norm_num)) b1 (b2.trans (by norm_num)) b5).1.symm
  have hr : ∀ a b : General.nodalPts X, ∀ t, t ∈ side φ 𝒟 a 1 → t ∉ range (limC gl Γ pt b) := by
    rintro a b _ ⟨z, ⟨b1, b2⟩, rfl⟩
    exact h.notMem_limC (w.notMem_nodal b1 (b2.le.trans (by norm_num))) b
  have h3 : partner x ≠ partner y := fun e => h1 (partner_injective e).symm
  have h4 : gl x.1 (partner x).1 → y ≠ partner x := fun hg e => h2 e hg
  have h5 : gl y.1 (partner y).1 → x ≠ partner y := fun hg e => by
    have e1 : y = partner x := by rw [e, partner_partner]
    refine h2 e1 ?_
    rw [e, partner_partner]; exact h.gl_symm _ _ hg
  refine disjoint_left.2 ?_
  rintro t (a | a | a) (b | b | b)
  · exact hs _ _ h1.symm _ a b
  · exact hr _ _ _ a b
  · exact hs _ _ (h5 b.1) _ a b.2
  · exact hr _ _ _ b a
  · exact disjoint_left.1 (h.disjoint_limC h1 h2) a b
  · exact hr _ _ _ b.2 a
  · exact hs _ _ (h4 a.1).symm _ a.2 b
  · exact hr _ _ _ a.2 b
  · exact hs _ _ h3 _ a.2 b.2

theorem of_mem_nbhd (w : WideDisks χ 𝒟 F l) {x : General.nodalPts X} {κ : ℝ} (hκ : κ ≤ 1) {q : X.S} (hq : q ∉ General.nodalPts X) (h1 : φ q ∈ nbhd φ gl Γ pt 𝒟 x κ) : q ∈ 𝒟.disk x κ ∨ q ∈ 𝒟.disk (partner x) κ := by
  have key : ∀ y : General.nodalPts X, φ q ∈ side φ 𝒟 y κ → q ∈ 𝒟.disk y κ := by
    rintro y ⟨z, ⟨h2, h3⟩, h4⟩
    have h5 := h.injOn (w.notMem_nodal h2 (by linarith)) hq h4
    have h6 : z ∈ (𝒟.chart y).target := w.target y (mem_closedBall_zero_iff.2 (by linarith))
    rw [← h5]
    exact ⟨(𝒟.chart y).map_target h6, by rw [SmallDiskStructure.pt, (𝒟.chart y).right_inv h6]; exact h3⟩
  rcases h1 with h1 | h1 | h1
  · exact Or.inl (key _ h1)
  · exact absurd h1 (h.notMem_limC hq x)
  · exact Or.inr (key _ h1.2)

theorem rayLim_of (w : WideDisks χ 𝒟 F l) {x : General.nodalPts X} (hx : gl x.1 (partner x).1) : RayLim (fun z => φ (𝒟.pt x z)) (Γ x.1 (partner x).1) := by
  have := h.rayLim w x; rwa [limC_of hx] at this

theorem rayLim_of' (w : WideDisks χ 𝒟 F l) {x : General.nodalPts X} (hx : gl x.1 (partner x).1) : RayLim (fun z => φ (𝒟.pt (partner x) z)) fun θ => Γ x.1 (partner x).1 (r x.1 (partner x).1 * θ⁻¹) := by
  have := h.rayLim w (partner x); rwa [h.limC_partner hx] at this

theorem rayLim_of_not (w : WideDisks χ 𝒟 F l) {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) : RayLim (fun z => φ (𝒟.pt x z)) fun _ => pt x.1 := by
  have := h.rayLim w x; rwa [limC_of_not hx] at this

theorem notMem_curve {x : General.nodalPts X} (hx : gl x.1 (partner x).1) {q : X.S} (hq : q ∉ General.nodalPts X) : φ q ∉ range (Γ x.1 (partner x).1) := by
  have := h.notMem_limC hq x; rwa [limC_of hx] at this

theorem ne_pt {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) {q : X.S} (hq : q ∉ General.nodalPts X) : φ q ≠ pt x.1 := fun e => by
  have := h.notMem_limC hq x; rw [limC_of_not hx] at this; exact this ⟨1, e.symm⟩

omit h in
theorem pointSet_eq_image {φ : X.S → Z.S} {ψ : OpenPartialHomeomorph X.S ℂ} {q : X.S} (h0 : ψ.symm 0 = q) {κ : ℝ} (hκ : 0 < κ) : pointSet (fun z => φ (ψ.symm z)) (φ q) κ = φ '' (ψ.symm '' ball 0 κ) := by
  rw [pointSet, range_const]
  ext t; constructor
  · rintro (⟨z, hz, rfl⟩ | rfl)
    · exact ⟨_, ⟨z, mem_ball_zero_iff.2 hz.2, rfl⟩, rfl⟩
    · exact ⟨_, ⟨0, mem_ball_self hκ, h0⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    by_cases hz0 : z = 0
    · exact Or.inr (by rw [hz0, h0]; rfl)
    · exact Or.inl ⟨z, ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, rfl⟩

end PubMap

end One

/-! ## 2. The coordinates for the sequence -/

section Seq

variable {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))} {𝒟 : SmallDiskStructure X} {l : SphereScale} {F : Set X.S} {𝒰 : Ultrafilter ℕ}

namespace PubLim

/-- **The coordinates on a neck**: parameters `c_n → 0` and coordinates `a_n`, `b_n` at the two ends. -/
structure NeckCoords (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn) (𝒟 : SmallDiskStructure X) (𝒰 : Ultrafilter ℕ) (x : General.nodalPts X) (c : ℕ → ℂ) (a b : ∀ n, OpenPartialHomeomorph (Z n).S ℂ) : Prop where
  lim : Tendsto c 𝒰 (𝓝 0)
  side : SideChart 𝒰 (fun n z => P.φ n (𝒟.pt x z)) c a fun n => PubMap.nbhd (P.φ n) (P.gl n) (P.Γ n) (P.pt n) 𝒟 x
  side' : SideChart 𝒰 (fun n z => P.φ n (𝒟.pt (partner x) z)) c b fun n => PubMap.nbhd (P.φ n) (P.gl n) (P.Γ n) (P.pt n) 𝒟 (partner x)
  symm : ∀ᶠ n in 𝒰, c n ≠ 0 → ∀ z, ‖c n‖ < ‖z‖ → ‖z‖ < 1 → (a n).symm z = (b n).symm (c n / z)
  symm' : ∀ᶠ n in 𝒰, c n ≠ 0 → ∀ z, ‖c n‖ < ‖z‖ → ‖z‖ < 1 → (b n).symm z = (a n).symm (c n / z)
  glued : (∀ᶠ n in 𝒰, P.gl n x.1 (partner x).1 ∧ c n ≠ 0) ∨ (∀ᶠ n in 𝒰, ¬ P.gl n x.1 (partner x).1 ∧ (a n).symm 0 = P.pt n x.1 ∧ (b n).symm 0 = P.pt n (partner x).1) ∧ ∀ n, c n = 0

variable (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn)

theorem gl_partner_iff {n : ℕ} (hn : PubMap B (Bn n) P.χ P.r (P.φ n) (P.gl n) (P.Γ n) (P.pt n)) (x : General.nodalPts X) : P.gl n (partner x).1 (partner (partner x)).1 ↔ P.gl n x.1 (partner x).1 := by
  rw [partner_partner]; exact ⟨hn.gl_symm _ _, hn.gl_symm _ _⟩

theorem NeckCoords.swap (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn} {x : General.nodalPts X} {c : ℕ → ℂ} {a b : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} (h : P.NeckCoords 𝒟 𝒰 x c a b) :
    P.NeckCoords 𝒟 𝒰 (partner x) c b a := by
  refine ⟨h.lim, h.side', by rw [partner_partner]; exact h.side, h.symm', h.symm, h.glued.imp (fun h1 => ?_) fun h1 => ⟨?_, h1.2⟩⟩
  · filter_upwards [h1, h𝒰 P.map] with n a1 a2; exact ⟨(P.gl_partner_iff a2 x).2 a1.1, a1.2⟩
  · filter_upwards [h1.1, h𝒰 P.map] with n a1 a2; exact ⟨fun h => a1.1 ((P.gl_partner_iff a2 x).1 h), a1.2.2, by rw [partner_partner]; exact a1.2.1⟩

variable (w : WideDisks P.χ 𝒟 F l) (hE : P.E ⊆ F) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
include w hE h𝒰

theorem exists_neckCoords (x : General.nodalPts X) : ∃ c a b, P.NeckCoords 𝒟 𝒰 x c a b := by
  have hh : ∀ y, P1soHolChart X (𝒟.chart y) := fun y => ⟨(𝒟.hol y).smooth, (𝒟.hol y).smooth_symm, (𝒟.hol y).holo⟩
  rcases 𝒰.em fun n => P.gl n x.1 (partner x).1 with hg | hg
  · -- a curve
    let e₀ : Fin 2 → General.nodalPts X := ![x, partner x]
    have he : Injective e₀ := by
      intro a b
      have h1 := partner_ne x
      revert a b
      refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd h.symm h1⟩, Fin.forall_fin_two.2 ⟨fun h => absurd h h1, fun _ => rfl⟩⟩
    let f : Fin 2 → ∀ n, ℂ → (Z n).S := fun e n z => P.φ n (𝒟.pt (e₀ e) z)
    have hf : ∀ n, (fun e => f e n) = ![fun z => P.φ n (𝒟.pt x z), fun z => P.φ n (𝒟.pt (partner x) z)] := fun n => by
      funext e; fin_cases e <;> rfl
    have hS := P.sides (fun e => 𝒟.chart (e₀ e)) (fun e => hh _) (fun e => ball_subset_closedBall.trans (w.target _)) (fun e z h0 h1 => ⟨w.notMem_nodal h0 h1.le, fun h => w.notMem _ z h1.le (hE h)⟩)
      fun e e' z z' _ h1 _ h2 h3 => he (w.inj h1.le h2.le h3).1
    obtain ⟨c, W, h1, h2, h3, h4, h5⟩ := exists_curve_sides (f := f) h𝒰 hS (Γ := fun n => P.Γ n x.1 (partner x).1) (r := fun _ => P.r x.1 (partner x).1) (inter_mem hg (h𝒰 P.map)) (fun n hn e => PubMap.continuousOn_side hn.2 w _)
      (fun n hn e e' z z' a1 a2 a3 a4 a5 => by obtain ⟨b1, b2⟩ := PubMap.inj_side hn.2 w a1 a2 a3 a4 a5; exact ⟨he b1, b2⟩) (fun n hn => ⟨(PubMap.curveAt hn.2 hn.1).continuous, (PubMap.curveAt hn.2 hn.1).injective⟩)
      (fun n hn => PubMap.rayLim_of hn.2 w hn.1)
      (fun n hn => PubMap.rayLim_of' hn.2 w hn.1)
      (fun n hn e z a1 a2 => PubMap.notMem_curve hn.2 hn.1 (w.notMem_nodal (x := e₀ e) a1 a2.le))
      (fun n hn κ a1 a2 => by rw [hf]; exact PubMap.isOpen_neckSet hn.2 w P.hol hn.1 a1 (by linarith))
    refine ⟨c, W 0, W 1, h1, (h3 0).congr ?_, (h3 1).congr ?_, h4.mono fun n hn _ => hn, h5.mono fun n hn _ => hn, Or.inl (hg.and h2)⟩
    · filter_upwards [hg] with n hn κ; rw [hf]; exact PubMap.nbhd_of hn κ
    · filter_upwards [hg, h𝒰 P.map] with n hn hm κ; rw [hf, PubMap.nbhd_partner hm hn]; exact PubMap.nbhd_of hn κ
  · -- a nodal pair
    have key : ∀ y : General.nodalPts X, (∀ᶠ n in 𝒰, ¬ P.gl n y.1 (partner y).1) → ∃ W, SideChart 𝒰 (fun n z => P.φ n (𝒟.pt y z)) (fun _ => 0) W (fun n => PubMap.nbhd (P.φ n) (P.gl n) (P.Γ n) (P.pt n) 𝒟 y) ∧
        ∀ᶠ n in 𝒰, (W n).symm 0 = P.pt n y.1 := fun y hy => by
      have hS := P.sides (N := 1) (fun _ => 𝒟.chart y) (fun e => hh _) (fun e => ball_subset_closedBall.trans (w.target _)) (fun e z h0 h1 => ⟨w.notMem_nodal h0 h1.le, fun h => w.notMem _ z h1.le (hE h)⟩)
        fun e e' z z' _ h1 _ h2 h3 => Subsingleton.elim _ _
      obtain ⟨W, h1, h2⟩ := exists_point_side (f := fun n z => P.φ n (𝒟.pt y z)) h𝒰 hS (y := fun n => P.pt n y.1) (inter_mem hy (h𝒰 P.map)) (fun n hn => PubMap.continuousOn_side hn.2 w _)
        (fun n hn z z' a1 a2 a3 a4 a5 => (PubMap.inj_side hn.2 w a1 a2 a3 a4 a5).2)
        (fun n hn => PubMap.rayLim_of_not hn.2 w hn.1)
        (fun n hn z a1 a2 => PubMap.ne_pt hn.2 hn.1 (w.notMem_nodal (x := y) a1 a2.le))
        (fun n hn κ a1 a2 => PubMap.isOpen_pointSet hn.2 w P.hol hn.1 a1 (by linarith))
      refine ⟨W, h1.congr (hy.mono fun n hn κ => PubMap.nbhd_of_not hn κ), h2.mono fun n hn => ?_⟩
      rw [← hn.2]; exact (W n).left_inv hn.1
    obtain ⟨a, ha, ha'⟩ := key x hg
    obtain ⟨b, hb, hb'⟩ := key (partner x) (by filter_upwards [hg, h𝒰 P.map] with n a1 a2 h; exact a1 ((P.gl_partner_iff a2 x).1 h))
    refine ⟨fun _ => 0, a, b, tendsto_const_nhds, ha, hb, Eventually.of_forall fun n h => absurd rfl h, Eventually.of_forall fun n h => absurd rfl h, Or.inr ⟨?_, fun _ => rfl⟩⟩
    filter_upwards [hg, ha', hb'] with n a1 a2 a3; exact ⟨a1, a2, a3⟩

/-- **The coordinates at a point which is not nodal.** -/
theorem exists_pointCoords {q : X.S} (hq : q ∉ General.nodalPts X) (hF : F.Finite) :
    ∃ (ψ : OpenPartialHomeomorph X.S ℂ) (V : ∀ n, OpenPartialHomeomorph (Z n).S ℂ), (P1soHolChart X ψ ∧ q ∈ ψ.source ∧ ψ q = 0 ∧ closedBall 0 16 ⊆ ψ.target ∧ ∀ z, ‖z‖ ≤ 16 → ψ.symm z ∉ General.nodalPts X ∧ (z ≠ 0 → ψ.symm z ∉ F)) ∧
      SideChart 𝒰 (fun n z => P.φ n (ψ.symm z)) (fun _ => 0) V (fun n => pointSet (fun z => P.φ n (ψ.symm z)) (P.φ n q)) ∧ ∀ᶠ n in 𝒰, P.φ n q ∈ (V n).source ∧ V n (P.φ n q) = 0 := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_wide_coord X hq hF
  have h0 : ψ.symm 0 = q := by rw [← h3]; exact ψ.left_inv h2
  have hS := P.sides (N := 1) (fun _ => ψ) (fun _ => h1) (fun _ => ball_subset_closedBall.trans h4) (fun _ z a1 a2 => ⟨(h5 z a2.le).1, fun h => (h5 z a2.le).2 (norm_pos_iff.1 a1) (hE h)⟩) fun e e' _ _ _ _ _ _ _ => Subsingleton.elim _ _
  have ht : ∀ z : ℂ, ‖z‖ ≤ 16 → z ∈ ψ.target := fun z hz => h4 (mem_closedBall_zero_iff.2 hz)
  obtain ⟨V, a1, a2⟩ := exists_point_side (f := fun n z => P.φ n (ψ.symm z)) h𝒰 hS (y := fun n => P.φ n q) (h𝒰 P.map)
    (fun n hn => (PubMap.continuousOn hn).comp (ψ.continuousOn_symm.mono fun z hz => ht z hz.2.le) fun z hz => (h5 z hz.2.le).1)
    (fun n hn z z' b1 b2 b3 b4 b5 => ψ.symm.injOn (ht z b2.le) (ht z' b4.le) (hn.injOn (h5 z b2.le).1 (h5 z' b4.le).1 b5))
    (fun n hn => rayLim_of_tendsto (by
      have c1 : ContinuousAt (P.φ n) (ψ.symm 0) := by rw [h0]; exact (hn.smooth q hq).continuousAt
      have c2 := (ContinuousAt.comp c1 (ψ.continuousAt_symm (ht 0 (by simp)))).tendsto
      have c3 : (P.φ n ∘ ψ.symm) 0 = P.φ n q := congrArg (P.φ n) h0
      rwa [c3] at c2))
    (fun n hn z b1 b2 b3 => norm_pos_iff.1 b1 (ψ.symm.injOn (ht z b2.le) (ht 0 (by simp)) ((hn.injOn (h5 z b2.le).1 hq b3).trans h0.symm)))
    (fun n hn κ b1 b2 => by
      have e := PubMap.pointSet_eq_image (φ := P.φ n) h0 b1
      refine Eq.subst (motive := IsOpen) e.symm ?_
      have hsub : closedBall (0 : ℂ) κ ⊆ ψ.target := fun z hz => ht z ((mem_closedBall_zero_iff.1 hz).trans (by linarith))
      refine PubMap.isOpen_image hn P.hol (ψ.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsub)) fun x hx hx' => ?_
      obtain ⟨z, hz, h6⟩ := closure_symm_image ball_subset_closedBall (isCompact_closedBall _ _) hsub hx'
      exact (h5 z ((mem_closedBall_zero_iff.1 hz).trans (by linarith))).1 (h6 ▸ hx))
  exact ⟨ψ, V, ⟨h1, h2, h3, h4, h5⟩, a1, a2⟩

end PubLim

end Seq

end SFT
