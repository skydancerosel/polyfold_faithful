import SFT.Compactness.NeckPair
import SFT.Compactness.NeckLoss
import SFT.Compactness.FloorForms
import SFT.Compactness.LimitGlue

/-!
# The forms of the maps at the special points of the limit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.3: at a node and at a puncture of the limit the maps extend, or converge to an orbit, and the ends on the two sides of a node correspond to each other.  The proofs are ours.

The buildings `B_n` on `Y_n` have bounded energy, and `(σ_n, a₀, u₀)` are limit data for a presentation `D` of the surfaces `Y_n`.

* `SpecialCoord`: coordinates at a nodal or marked point in which no area is lost.
* `SpecialCoord.eventually_window`: on a cylinder far in the neck the area is small.  `SpecialCoord.conv`: the convergence in the coordinates `(s, t)`.
* **`nodeForms_of_pairData`**, **`form_of_near`**: the limits of the forms, if the kinds do not depend on `n` and the constants converge.
* **`exists_forms`**: after passing to a subsequence the maps have a form at every nodal point and every marked point (`NodeForms`, `MarkedForms`); for discs on which the structures do not vary, in the coordinates of the discs (`MarkedFormsStd`).
* `MarkedFormsStd.markedForms`: the second form gives the first.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {Φ : Q → RN N} {M : ℕ} {Y : ℕ → NodalSurface M}

attribute [local instance] ofNodalMeasurable ofNodalBorel

section Main

variable [∀ n, MeasurableSpace (Y n).S]

/-! ## 1. Coordinates at the special points -/

/-- **Coordinates at a special point in which no area is lost.** -/
structure SpecialCoord (D : GluedSeq Y) (ν : ∀ n, Measure (Y n).S) (x : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) (ζ : ℕ → ℂ → D.X.S) (ρ : ℝ) : Prop extends NeckCoord D x χ ζ ρ where
  off : ∀ᶠ n in atTop, ∀ z ∈ annulus (‖parAt x (D.c n)‖ / ρ) ρ, ζ n z ∈ D.𝒟.dom (D.c n) ∧ ζ n z ∉ D.X.special
  disk : AttachDisk D.𝒟 x χ
  small : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ν n ((fun z => D.toY n (ζ n z)) '' annulus (‖parAt x (D.c n)‖ / r) r) < ε

theorem specialCoord_nodal {D : GluedSeq Y} {ν : ∀ n, Measure (Y n).S} (h : NoNeckLoss D ν) (y : nodalPts D.X) : SpecialCoord D ν y.1 (D.𝒟.chart y) (fun _ => (D.𝒟.chart y).symm) 1 :=
  { neckCoord_nodal D y with
    off := Eventually.of_forall fun n z hz => neck_off_nodal D y n hz
    disk := attachDisk_nodal y
    small := fun ε hε => (h.node y).upper ε hε }

theorem MarkedCoord.specialCoord {D : GluedSeq Y} {ν : ∀ n, Measure (Y n).S} (h : NoNeckLoss D ν) {i : Fin M} {χ : OpenPartialHomeomorph D.X.S ℂ} (hχ : AttachDisk D.𝒟 (D.X.marked i) χ) {ζ : ℕ → ℂ → D.X.S} {ρ : ℝ} (hζ : MarkedCoord D (D.X.marked i) χ ζ ρ) :
    SpecialCoord D ν (D.X.marked i) χ ζ ρ :=
  { hζ.toNeckCoord with
    off := hζ.off
    disk := hχ
    small := fun ε hε => by
      obtain ⟨r, hr, h1⟩ := (h.marked i χ hχ).upper ε hε
      obtain ⟨r', hr', h2⟩ := hζ.exists_image_subset (GWMemoir.General.marked_not_mem_nodalPts (X := D.X) i) (Or.inl ⟨i, rfl⟩) hχ hr
      exact ⟨r', hr', (h1.and h2).mono fun n hn => (measure_mono hn.2).trans_lt hn.1⟩ }

theorem tendsto_parAt (D : GluedSeq Y) (x : D.X.S) : Tendsto (fun n => parAt x (D.c n)) atTop (𝓝 0) := by
  by_cases hx : x ∈ nodalPts D.X
  · exact (D.c_lim ⟨x, hx⟩).congr fun n => (parAt_of_eq x (D.c n) (y := ⟨x, hx⟩) rfl).symm
  · exact tendsto_const_nhds.congr fun n => (parAt_of_notMem hx (D.c n)).symm

section Coord

variable {D : GluedSeq Y} {ν : ∀ n, Measure (Y n).S} {x : D.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} {ζ : ℕ → ℂ → D.X.S} {ρ : ℝ}

/-- **Far in the neck the area is small**, for every depth `S₀ ≥ s₀`. -/
theorem SpecialCoord.eventually_window (h : SpecialCoord D ν x χ ζ ρ) {ε : ℝ≥0∞} (hε : 0 < ε) (L : ℝ) : ∃ s₀ : ℝ, radLog ρ ≤ s₀ ∧ ∀ S₀ ≥ s₀, ∀ᶠ n in atTop, ∃ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ ∧ (∀ z, φ.symm z = D.toY n (ζ n z)) ∧
    (parAt x (D.c n) ≠ 0 → 2 * S₀ + 2 * L ≤ neckLen (parAt x (D.c n))) ∧
    (∀ p : ℝ × ℝ, S₀ < p.1 → (parAt x (D.c n) ≠ 0 → p.1 < neckLen (parAt x (D.c n)) - S₀) → expPolar p ∈ φ.target ∧ φ.symm (expPolar p) ∉ (Y n).special) ∧
    ν n ((fun p => φ.symm (expPolar p)) '' {p | S₀ < p.1 ∧ (parAt x (D.c n) ≠ 0 → p.1 < neckLen (parAt x (D.c n)) - S₀)}) < ε := by
  obtain ⟨r, hr, h1⟩ := h.small ε hε
  refine ⟨max (radLog ρ) (radLog r), le_max_left _ _, fun S₀ hS₀ => ?_⟩
  have a1 : radLog ρ ≤ S₀ := (le_max_left _ _).trans hS₀
  have a2 : radLog r ≤ S₀ := (le_max_right _ _).trans hS₀
  filter_upwards [h1, h.chart, h.off, tendsto_neckLen (tendsto_parAt D x) (2 * S₀ + 2 * L)] with n h2 ⟨φ, hφ, h3, h4⟩ h5 h6
  refine ⟨φ, hφ, h4, fun h0 => (h6 h0).le, fun p hp hp' => ?_, (measure_mono ?_).trans_lt h2⟩
  · have h7 := (expPolar_mem_annulus h.pos p).2 ⟨a1.trans_lt hp, fun h0 => (hp' h0).trans_le (by linarith)⟩
    refine ⟨h3 h7, ?_⟩
    rw [h4]
    exact toY_neck_notMem (h5 _ h7)
  · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    exact ⟨expPolar p, (expPolar_mem_annulus hr p).2 ⟨a2.trans_lt hp, fun h0 => (hp' h0).trans_le (by linarith)⟩, (h4 _).symm⟩

/-- The points of the disc are not special in `X` and lie in the component of the centre. -/
theorem AttachDisk.symm_notMem (hχ : AttachDisk D.𝒟 x χ) {z : ℂ} (hz : ‖z‖ < 1) (h0 : z ≠ 0) : χ.symm z ∉ nodalPts D.X ∧ χ.symm z ∉ range D.X.marked ∧ χ.symm z ∈ connectedComponent x := by
  have hzc : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hne : χ.symm z ≠ x := fun h => h0 (by rw [← χ.right_inv (hχ.target hzc), h, hχ.zero])
  refine ⟨fun h => ?_, ?_, ?_⟩
  · exact Set.disjoint_left.1 (hχ.disjoint ⟨_, h⟩ hne) (SmallDiskStructure.self_mem_cdisk (x := ⟨_, h⟩) zero_le_one) ⟨z, hzc, rfl⟩
  · rintro ⟨i, hi⟩
    exact hχ.marked i (hi ▸ hne) ⟨z, hzc, hi.symm⟩
  · have h1 : IsPreconnected (χ.symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (χ.continuousOn_symm.mono hχ.target)
    exact h1.subset_connectedComponent ⟨0, mem_closedBall_self zero_le_one, by rw [← hχ.zero, χ.left_inv hχ.mem]⟩ ⟨z, hzc, rfl⟩

/-- **The convergence in the coordinates `(s, t)`.** -/
theorem SpecialCoord.conv_read (h : SpecialCoord D ν x χ ζ ρ) (hΦ : IsProperEmbedding E Φ) {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν' : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (hD : LimitData (E := E) D a u ν' σ a₀ u₀)
    {p : ℝ × ℝ} (hp : radLog ρ < p.1) : PointJetConv ⊤ atTop (fun n p => neckRead Φ (a n) (u n) (fun z => D.toY n (ζ n z)) p - ((σ n x, 0) : SFT.Tgt N)) (neckRead Φ a₀ u₀ χ.symm) p := by
  have h1 : ‖expPolar p‖ < ρ := by rw [GWMemoir.norm_expPolar]; exact (exp_lt_iff_radLog h.pos).2 hp
  have h2 : expPolar p ≠ 0 := norm_pos_iff.1 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_pos _)
  obtain ⟨g1, g2, g3⟩ := AttachDisk.symm_notMem h.disk (h1.trans_le h.le_one) h2
  have e1 : SmoothConvAt (ℝ × ℝ) ℂ (atTop : Filter ℕ) (fun _ => expPolar) expPolar p := smoothConvAt_const (Eventually.of_forall fun q => GWMemoir.contDiff_expPolar.contMDiff.contMDiffAt)
  have e2 := SmoothConvAt.comp (h.conv _ (mem_ball_zero_iff.2 h1)) e1
  have e3 := SmoothConvAt.comp (g := fun q => χ.symm (expPolar q)) (hD.conv_a _ g1 g2) e2
  have e4 := SmoothConvAt.comp (g₂ := Φ) (f₂ := fun _ => Φ) (smoothConvAt_const (Eventually.of_forall fun q => hΦ.contMDiff.contMDiffAt)) (SmoothConvAt.comp (g := fun q => χ.symm (expPolar q)) (hD.conv_u _ g1 g2) e2)
  have e5 := (smoothConvAt_iff_pointJetConv.1 e3).prodMk (smoothConvAt_iff_pointJetConv.1 e4)
  refine e5.congr ?_ (Eventually.of_forall fun q => rfl)
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  have hW : connectedComponent x ∈ 𝓝 (χ.symm (expPolar p)) := isOpen_connectedComponent.mem_nhds g3
  filter_upwards [e2.tendsto.eventually hW] with q hq
  have h3 : σ q.1 (ζ q.1 (expPolar q.2)) = σ q.1 x := (hD.shift q.1).apply_eq_of_isPreconnected isPreconnected_connectedComponent hq mem_connectedComponent
  refine Prod.ext ?_ (sub_zero _)
  change _ - σ q.1 x = _ - σ q.1 (ζ q.1 (expPolar q.2))
  rw [h3]; rfl

/-! ## 2. The limits of the forms -/

/-- **The form at one point**, if the kind does not depend on `n` and the constants converge. -/
theorem form_of_near (h : SpecialCoord D ν x χ ζ ρ) (hΦ : IsProperEmbedding E Φ) {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν' : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (hD : LimitData (E := E) D a u ν' σ a₀ u₀)
    {κ : EndKind H} {S C μ : ℝ} (hμ : 0 < μ) (hS : radLog ρ ≤ S) {c m : ℕ → ℝ} {q : ℕ → Q} {m₀ : ℝ} {q₀ : Q}
    (near : ∀ᶠ n in atTop, DecaysBoth S C μ (parAt x (D.c n) ≠ 0) (neckLen (parAt x (D.c n))) (neckRead Φ (a n) (u n) fun z => D.toY n (ζ n z)) (neckModel Φ κ (c n) (m n) (q n))) (hm : Tendsto m atTop (𝓝 m₀)) (hq : Tendsto q atTop (𝓝 q₀)) :
    ∃ c₀, SpecialForm D Φ a u σ a₀ u₀ x χ ζ κ S C μ c m q c₀ m₀ q₀ := by
  obtain ⟨c₀, h1, h2⟩ := exists_limit_of_near hΦ hμ near (fun r => tendsto_neckLen (tendsto_parAt D x) r) hm hq fun p hp => h.conv_read hΦ hD (hS.trans_lt hp)
  exact ⟨c₀, near, h2, h1, hm, hq⟩

end Coord

section Nodes

variable {D : GluedSeq Y} {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {rate : EndKind H → ℝ} {S C : ℝ} {K : Set (EndKind H)}

/-- **The forms at the nodal points**, if the kinds do not depend on `n` and the constants converge. -/
theorem nodeForms_of_pairData (hΦ : IsProperEmbedding E Φ) (hr : ∀ κ, 0 < rate κ) {ν : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (hD : LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀)
    (hS : radLog 1 ≤ S) (hpar : ∀ y, (∀ n, (D.c n).at' y = 0) ∨ ∀ n, (D.c n).at' y ≠ 0) {ϑ : ℕ → nodalPts D.X → ℝ} {W : ℕ → nodalPts D.X → SideData H} (hϑ : ∀ n y, ϑ n (partner y) = ϑ n y)
    (h : ∀ n y, PairData D n (B n) Φ rate S C K y (ϑ n y) (W n y) (W n (partner y))) {κ : nodalPts D.X → EndKind H} (hκ : ∀ n y, (W n y).κ = κ y) {m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q}
    (hm : ∀ y, Tendsto (fun n => (W n y).m) atTop (𝓝 (m₀ y))) (hϑ₀ : ∀ y, Tendsto (fun n => ϑ n y) atTop (𝓝 (ϑ₀ y))) (hq : ∀ y, Tendsto (fun n => (W n y).q) atTop (𝓝 (q₀ y))) :
    ∃ c₀, NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ := by
  have hform : ∀ y, ∃ c₀, SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ y.1 (D.𝒟.chart y) (fun _ => (D.𝒟.chart y).symm) (κ y) S C (rate (κ y)) (fun n => (W n y).c) (fun n => (W n y).m) (fun n => (W n y).q) c₀ (m₀ y) (q₀ y) := fun y => by
    refine form_of_near (specialCoord_nodal hD.necks y) hΦ hD (hr _) hS (Eventually.of_forall fun n => ?_) (hm y) (hq y)
    have h1 := (h n y).near
    rw [hκ n y] at h1
    rw [parAt_of_eq y.1 (D.c n) rfl]
    exact h1
  choose c₀ hc using hform
  have hk : ∀ y, κ (partner y) = (κ y).flip := fun y => by rw [← hκ 0, ← hκ 0]; exact (h 0 y).kind
  have hcoe : Continuous fun t : ℝ => (t : S¹) := AddCircle.continuous_mk' 1
  have hpol : Continuous fun t : ℝ => expPolar (0, t) := GWMemoir.contDiff_expPolar.continuous.comp (by fun_prop)
  refine ⟨c₀, hpar, fun y => ⟨S, C, _, _, _, hc y⟩, hk, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy h0 => Eventually.of_forall fun n => ?_, fun y hy P b h0 => Eventually.of_forall fun n => ?_, fun y hy P h0 => ?_⟩
  · exact tendsto_nhds_unique (hϑ₀ (partner y)) ((hϑ₀ y).congr fun n => (hϑ n y).symm)
  · refine tendsto_nhds_unique ((hcoe.tendsto _).comp (hm (partner y))) (((hcoe.tendsto _).comp ((hm y).add ((hϑ₀ y).const_mul ((κ y).wind : ℝ)))).congr fun n => ?_)
    have h1 := (h n y).angle
    rw [hκ n y] at h1
    exact h1.symm
  · exact tendsto_nhds_unique (hq (partner y)) ((hq y).congr fun n => (h n y).point.symm)
  · refine ((hc y).shift.sub (hc (partner y)).shift).congr fun n => ?_
    have h1 := (h n y).shift (hy.imp (fun h => h n) fun h => by rw [hκ n y, h])
    rw [hκ n y] at h1
    rw [h1]; ring
  · exact ((hpol.tendsto _).comp (hϑ₀ y)).congr fun n => ((h n y).dir (hy n)).symm
  · exact ((h n y).node (hy n) (by rw [hκ n y, h0])).1
  · cases b with
    | true =>
      obtain ⟨g1, -, g3, -⟩ := (h n y).pos (hy n) P (by rw [hκ n y, h0])
      exact ⟨g1, g3⟩
    | false =>
      obtain ⟨g1, -, g3, -⟩ := (h n y).neg (hy n) P (by rw [hκ n y, h0])
      exact ⟨g1, g3⟩
  · choose r hr1 hr2 using fun n => ((h n y).pos (hy n) P (by rw [hκ n y, h0])).2.2.2
    exact ⟨r, ((hpol.tendsto _).comp (hϑ₀ y)).congr fun n => (hr1 n).symm, Eventually.of_forall hr2⟩

end Nodes

end Main

/-! ## 3. The forms for one `n` -/

/-- **The form at finitely many special points, for all large `n`**, with rates which are the same on the two sides of a node. -/
theorem exists_near (J : H.CompatibleJ) (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (Λ : ℝ) :
    ∃ (μ : orbits H → Bool → ℝ) (K : Set (EndKind H)), (∀ P b, δ.δ (some P) < μ P b) ∧ (∀ P b, μ P (!b) = μ P b) ∧ K.Finite ∧ ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (D : GluedSeq Y)
      (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))), (∀ n, (B n).IsCurveBuilding J) → (∀ n, (B n).EnergyLE Λ) → (∀ n, (B n).punct ⊆ (Y n).special) →
      ∀ {ι : Type} [Finite ι] (x : ι → D.X.S) (χ : ι → OpenPartialHomeomorph D.X.S ℂ) (ζ : ι → ℕ → ℂ → D.X.S) (ρ : ι → ℝ), (∀ i, SpecialCoord D (fun n => (B n).areaMeasure) (x i) (χ i) (ζ i) (ρ i)) →
        ∃ S C : ℝ, 0 ≤ S ∧ 0 ≤ C ∧ (∀ i, radLog (ρ i) ≤ S) ∧ ∀ᶠ n in atTop, ∀ i, ∃ κ ∈ K, ∃ c, ∃ m ∈ Icc (0 : ℝ) 1, ∃ q : Q,
          DecaysBoth S C (κ.rate μ μ₀) (parAt (x i) (D.c n) ≠ 0) (neckLen (parAt (x i) (D.c n))) (neckRead (S := (NodedSurface.ofNodal (Y n)).S) Φ (B n).a (B n).u fun z => D.toY n (ζ i n z)) (neckModel Φ κ c m q) := by
  obtain ⟨ħ, L, μ, K, hħ, hL, hμ, hK, key⟩ := exists_form_of_small_area J hn hN hΦ δ h0 h2 Λ
  refine ⟨fun P b => min (μ P b) (μ P (!b)), K, fun P b => lt_min (hμ P b) (hμ P _), fun P b => by dsimp only; rw [Bool.not_not, min_comm], hK, fun {M Y} _ _ D B hB hΛ hp {ι} _ x χ ζ ρ hc => ?_⟩
  choose s₀ h3 h4 using fun i => (hc i).eventually_window (ENNReal.ofReal_pos.2 hħ) L
  obtain ⟨s, hs⟩ := (finite_range s₀).bddAbove
  have hs' : ∀ i, s₀ i ≤ max s 0 := fun i => (hs (mem_range_self i)).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := key (max s 0)
  have hS0 : 0 ≤ max s 0 + L := add_nonneg (le_max_right _ _) hL.le
  refine ⟨max s 0 + L, max C 0, hS0, le_max_right _ _, fun i => by linarith [h3 i, hs' i], ?_⟩
  filter_upwards [eventually_all.2 fun i => h4 i (max s 0) (hs' i)] with n h5 i
  obtain ⟨φ, hφ, h6, h7, h8, h9⟩ := h5 i
  obtain ⟨κ, hκ, c, m, hm, q, h10⟩ := hC (NodedSurface.ofNodal (Y n)) (B n) (hB n) (hΛ n) φ hφ (parAt (x i) (D.c n) ≠ 0) (neckLen (parAt (x i) (D.c n))) h7 (fun p hp' => by
    rw [mem_cylI_top] at hp'
    obtain ⟨g1, g2⟩ := h8 p hp'.1 hp'.2
    exact ⟨g1, fun h => g2 (hp n h)⟩) (by
      refine (measure_mono ?_).trans_lt h9
      rintro _ ⟨p, hp', rfl⟩
      rw [mem_ofPred_eq, mem_cylI_top] at hp'
      exact ⟨p, hp', rfl⟩)
  refine ⟨κ, hκ, c, m, hm, q, ?_⟩
  have eF : (fun p => (((B n).a ((NodedSurface.ofNodal (Y n)).polar φ p), Φ ((B n).u ((NodedSurface.ofNodal (Y n)).polar φ p))) : SFT.Tgt N)) = neckRead (S := (NodedSurface.ofNodal (Y n)).S) Φ (B n).a (B n).u fun z => D.toY n (ζ i n z) :=
    funext fun p => congrArg (fun x : (NodedSurface.ofNodal (Y n)).S => (((B n).a x, Φ ((B n).u x)) : SFT.Tgt N)) (h6 (expPolar p))
  rw [eF] at h10
  have h11 : DecaysBoth (max s 0 + L) (max C 0) (κ.rate μ μ₀) (parAt (x i) (D.c n) ≠ 0) (neckLen (parAt (x i) (D.c n))) (neckRead (S := (NodedSurface.ofNodal (Y n)).S) Φ (B n).a (B n).u fun z => D.toY n (ζ i n z)) (neckModel Φ κ c m q) :=
    h10.mono le_rfl (le_max_left _ _)
  refine h11.mono_rate hS0 (le_max_right _ _) ?_
  rcases κ with _ | ⟨P, b⟩
  · exact le_rfl
  · exact min_le_left _ _

/-- **The kind at a marked point** for one building. -/
theorem kind_marked {D : GluedSeq Y} {n : ℕ} {B : BuildingData H (NodedSurface.ofNodal (Y n))} (hB : B.IsCurveBuilding J) (hn : 2 ≤ k) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ : orbits H → Bool → ℝ} {μ₀ : ℝ} (h0 : 0 < μ₀) (hμ : ∀ P b, δ.δ (some P) < μ P b) {i : Fin M}
    {ζ : ℂ → D.X.S} {ρ : ℝ} (hρ : 0 < ρ) (hζ : ζ 0 = D.X.marked i) (hd : ∃ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ ∧ ball 0 ρ ⊆ φ.target ∧ ∀ z, φ.symm z = D.toY n (ζ z)) {κ : EndKind H} {S C R c m : ℝ} {q : Q}
    (h : DecaysBoth S C (κ.rate μ μ₀) (parAt (D.X.marked i) (D.c n) ≠ 0) R (neckRead (S := (NodedSurface.ofNodal (Y n)).S) Φ B.a B.u fun z => D.toY n (ζ z)) (neckModel Φ κ c m q)) :
    (κ = none → (Y n).marked i ∉ B.punct) ∧ ∀ P b, κ = some (P, b) → B.orbit ((Y n).marked i) = some P ∧ (if b then (Y n).marked i ∈ B.pos else (Y n).marked i ∈ B.neg) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hd
  have hnod := GWMemoir.General.marked_not_mem_nodalPts (X := Y n) i
  have h3 : φ.symm 0 = (Y n).marked i := by rw [h2, hζ]; exact (D.iso n).marked i
  have h4 : (NodedSurface.ofNodal (Y n)).IsHolChart φ ((Y n).marked i) := by
    refine ⟨h3 ▸ φ.map_target (h1 (mem_ball_self hρ)), by rw [← h3]; exact φ.right_inv (h1 (mem_ball_self hρ)), fun z hz => ⟨(hφ.smooth z hz).mdifferentiableAt (by simp), hφ.holo z hz⟩⟩
  have h5 : DecaysOn S C (κ.rate μ μ₀) False 0 fun p => neckRead (S := (NodedSurface.ofNodal (Y n)).S) Φ B.a B.u φ.symm p - neckModel Φ κ c m q p := by
    have h6 := h.left_inf (not_not.2 (parAt_of_notMem (GWMemoir.General.marked_not_mem_nodalPts (X := D.X) i) (D.c n)))
    refine h6.congr' fun p _ _ => ?_
    exact congrArg (fun x : (NodedSurface.ofNodal (Y n)).S => ((B.a x, Φ (B.u x)) : SFT.Tgt N) - neckModel Φ κ c m q p) (h2 (expPolar p))
  by_cases hp : (Y n).marked i ∈ B.punct
  · obtain ⟨P, hP⟩ := hB.exists_orbit hp
    rcases hp with hp | hp
    · obtain rfl := kind_of_mem hB hn hΦ δ h4 (hB.end_pos _ hp P hP) h0 hμ h5
      refine ⟨fun h => (nomatch h), fun P' b h => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h)
      refine ⟨hP, ?_⟩
      rcases hp with hp | ⟨z, hp⟩
      · exact hp
      · exact absurd ⟨_, hp.1, Sym2.mem_mk_left _ _⟩ hnod
    · obtain rfl := kind_of_mem hB hn hΦ δ h4 (hB.end_neg _ hp P hP) h0 hμ h5
      refine ⟨fun h => (nomatch h), fun P' b h => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h)
      refine ⟨hP, ?_⟩
      rcases hp with hp | ⟨z, hp⟩
      · exact hp
      · exact absurd ⟨_, hp.1, Sym2.mem_mk_right _ _⟩ hnod
  · have h7 : 0 < κ.rate μ μ₀ := by
      rcases κ with _ | ⟨P, b⟩
      · exact h0
      · exact (δ.pos _).trans (hμ P b)
    obtain ⟨rfl, -, -⟩ := kind_of_notMem hB hΦ h4 hp h7 h5
    exact ⟨fun _ => hp, fun P b h => (nomatch h)⟩

/-! ## 4. The subsequence -/

/-- A subsequence on which a property holds, a function with finitely many values is constant and a function into a compact set converges. -/
theorem exists_subseq {A X : Type} [TopologicalSpace X] [FirstCountableTopology X] {P : ℕ → Prop} (hP : ∀ᶠ n in atTop, P n) {f : ℕ → A} {F : Set A} (hF : F.Finite) (hf : ∀ n, P n → f n ∈ F) {g : ℕ → X} {G : Set X} (hG : IsCompact G) (hg : ∀ n, P n → g n ∈ G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, P (φ n)) ∧ (∃ a, ∀ n, f (φ n) = a) ∧ ∃ x ∈ G, Tendsto (fun n => g (φ n)) atTop (𝓝 x) := by
  have h1 : ∃ᶠ n in atTop, ∃ a ∈ F, P n ∧ f n = a := (hP.mono fun n h => ⟨f n, hf n h, h, rfl⟩).frequently
  obtain ⟨a, -, h2⟩ := (Filter.frequently_exists_finite hF).1 h1
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop h2
  obtain ⟨x, hx, ψ, hψ, h4⟩ := hG.tendsto_subseq fun n => hg _ (h3 n).1
  exact ⟨φ ∘ ψ, hφ.comp hψ, fun n => (h3 _).1, ⟨a, fun n => (h3 _).2⟩, x, hx, h4⟩

theorem NeckCoord.comp {D : GluedSeq Y} {x : D.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} {ζ : ℕ → ℂ → D.X.S} {ρ : ℝ} (h : NeckCoord D x χ ζ ρ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : NeckCoord (D.comp hφ) x χ (fun n => ζ (φ n)) ρ where
  pos := h.pos
  le_one := h.le_one
  center n := h.center (φ n)
  conv z hz := (h.conv z hz).comp_index hφ.tendsto_atTop
  inv := by
    obtain ⟨g, g0, g1, g2⟩ := h.inv
    exact ⟨fun n => g (φ n), fun n => g0 _, g1.comp_index hφ.tendsto_atTop, (hφ.tendsto_atTop.prodMap tendsto_id).eventually g2⟩
  chart := hφ.tendsto_atTop.eventually h.chart

theorem MarkedCoord.comp {D : GluedSeq Y} {x : D.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} {ζ : ℕ → ℂ → D.X.S} {ρ : ℝ} (h : MarkedCoord D x χ ζ ρ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : MarkedCoord (D.comp hφ) x χ (fun n => ζ (φ n)) ρ :=
  { h.toNeckCoord.comp hφ with
    off := hφ.tendsto_atTop.eventually h.off
    disc := hφ.tendsto_atTop.eventually h.disc }

/-- The data of a pair for a member of a subsequence. -/
theorem PairData.comp {D : GluedSeq Y} {φ : ℕ → ℕ} (hφ : StrictMono φ) {n : ℕ} {B : BuildingData H (NodedSurface.ofNodal (Y (φ n)))} {rate : EndKind H → ℝ} {S C ϑ : ℝ} {K : Set (EndKind H)} {y : nodalPts D.X} {d d' : SideData H} (h : PairData D (φ n) B Φ rate S C K y ϑ d d') :
    PairData (D.comp hφ) n B Φ rate S C K y ϑ d d' :=
  ⟨h.near, h.near', h.mem, h.phase, h.kind, h.shift, h.angle, h.point, h.dir, h.node, h.pos, h.neg⟩

/-! ## 5. The forms at all special points -/

/-- The forms, with given coordinates `ζ` at the marked points. -/
theorem exists_forms_of_coord (J : H.CompatibleJ) (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) :
    ∃ rate : EndKind H → ℝ, RateAbove J rate ∧ (∀ κ, 0 < rate κ) ∧ (∀ κ, rate (EndKind.flip κ) = rate κ) ∧ ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (D : GluedSeq Y)
      (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))), (∀ n, (B n).IsCurveBuilding J) → (∀ n, (B n).EnergyLE Λ) → (∀ n, ∀ p ∈ (B n).punct, p ∈ nodalPts (Y n) ∨ p ∈ range (Y n).marked) →
      ∀ {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}, LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) (fun n => (B n).areaMeasure) σ a₀ u₀ →
      ∀ (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (ζ : Fin M → ℕ → ℂ → D.X.S) (ρ : Fin M → ℝ), (∀ i, AttachDisk D.𝒟 (D.X.marked i) (χ i)) → (∀ i, MarkedCoord D (D.X.marked i) (χ i) (ζ i) (ρ i)) →
        ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q),
          NodeForms (D.comp hφ) (fun n => B (φ n)) Φ (fun n => σ (φ n)) a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ ∧
          (∀ i, ∃ (S C : ℝ) (c m : ℕ → ℝ) (q : ℕ → Q), SpecialForm (D.comp hφ) Φ (fun n => (B (φ n)).a) (fun n => (B (φ n)).u) (fun n => σ (φ n)) a₀ u₀ (D.X.marked i) (χ i) (fun n => ζ i (φ n)) (κm i) S C (rate (κm i)) c m q (cm i) (mm i) (qm i)) ∧
          (∀ i, κm i = none → ∀ n, (Y (φ n)).marked i ∉ (B (φ n)).punct) ∧
          ∀ i P b, κm i = some (P, b) → ∀ n, (B (φ n)).orbit ((Y (φ n)).marked i) = some P ∧ (if b then (Y (φ n)).marked i ∈ (B (φ n)).pos else (Y (φ n)).marked i ∈ (B (φ n)).neg) := by
  obtain ⟨δ⟩ := exists_weightSelector (J := J) hN
  obtain ⟨μ, K, hμ, hμs, hK, key⟩ := exists_near J hn hN hΦ δ one_pos (by linarith [Real.pi_gt_three]) Λ
  have h0 : (0 : ℝ) < 1 := one_pos
  have habove : RateAbove J (EndKind.rate μ 1) := rateAbove_of_lt δ one_pos hμ
  have hrate : ∀ κ : EndKind H, 0 < κ.rate μ 1 := habove.pos
  have hflip : ∀ κ : EndKind H, κ.flip.rate μ 1 = κ.rate μ 1 := by
    rintro (_ | ⟨P, b⟩)
    · rfl
    · exact hμs P b
  refine ⟨EndKind.rate μ 1, habove, hrate, hflip, fun {M Y} _ _ D B hB hΛ hp {σ a₀ u₀} hD χ ζ ρ hχ hζ => ?_⟩
  obtain ⟨S, C, hS, hC, hρ, hnear⟩ := key D B hB hΛ (fun n p h => (hp n p h).symm) (ι := nodalPts D.X ⊕ Fin M) (Sum.elim (fun y => y.1) D.X.marked) (Sum.elim D.𝒟.chart χ) (Sum.elim (fun y _ => (D.𝒟.chart y).symm) ζ) (Sum.elim (fun _ => 1) ρ) (by
    rintro (y | i)
    · exact specialCoord_nodal hD.necks y
    · exact (hζ i).specialCoord hD.necks (hχ i))
  -- the data for one `n`
  let R : ℕ → (nodalPts D.X → ℝ) × (nodalPts D.X → SideData H) × (Fin M → SideData H) → Prop := fun n d =>
    (∀ y, d.1 (partner y) = d.1 y) ∧ (∀ y, PairData D n (B n) Φ (EndKind.rate μ 1) S C K y (d.1 y) (d.2.1 y) (d.2.1 (partner y))) ∧
    ∀ i, (d.2.2 i).κ ∈ K ∧ (d.2.2 i).m ∈ Icc (0 : ℝ) 1 ∧ DecaysBoth S C ((d.2.2 i).κ.rate μ 1) (parAt (D.X.marked i) (D.c n) ≠ 0) (neckLen (parAt (D.X.marked i) (D.c n))) (neckRead (S := (NodedSurface.ofNodal (Y n)).S) Φ (B n).a (B n).u fun z => D.toY n (ζ i n z)) (neckModel Φ (d.2.2 i).κ (d.2.2 i).c (d.2.2 i).m (d.2.2 i).q) ∧
      ((d.2.2 i).κ = none → (Y n).marked i ∉ (B n).punct) ∧ ∀ P b, (d.2.2 i).κ = some (P, b) → (B n).orbit ((Y n).marked i) = some P ∧ (if b then (Y n).marked i ∈ (B n).pos else (Y n).marked i ∈ (B n).neg)
  have hR : ∀ᶠ n in atTop, ∃ d, R n d := by
    filter_upwards [hnear, eventually_all.2 fun y : nodalPts D.X => tendsto_neckLen (D.c_lim y) (2 * S + 4), eventually_all.2 fun i => (hζ i).disc] with n h1 h3 h4
    have a1 := fun y : nodalPts D.X => exists_pairData (Φ := Φ) (K := K) (hB n) hn hΦ δ h0 hμ hμs hS (fun y h => (h3 y h).le) (fun y => by
      obtain ⟨κ, hκ, c, m, hm, q, h5⟩ := h1 (Sum.inl y)
      dsimp only [Sum.elim_inl] at h5
      rw [parAt_of_eq y.1 (D.c n) rfl] at h5
      exact ⟨κ, hκ, c, m, hm, q, h5⟩) y
    obtain ⟨ϑ, W, a2, a3⟩ := exists_symm_choice (τ := partner) partner_partner partner_ne a1 fun y _ _ _ h => h.symm
    choose κ hκ c m hm q h5 using fun i => h1 (Sum.inr i)
    refine ⟨(ϑ, W, fun i => ⟨κ i, c i, m i, q i⟩), a2, a3, fun i => ⟨hκ i, hm i, h5 i, ?_⟩⟩
    exact kind_marked (hB n) hn hΦ δ h0 hμ (hζ i).pos ((hζ i).center n) (h4 i) (h5 i)
  obtain ⟨n₀, d₀, -⟩ := hR.exists
  have : Nonempty ((nodalPts D.X → ℝ) × (nodalPts D.X → SideData H) × (Fin M → SideData H)) := ⟨d₀⟩
  obtain ⟨d, hd⟩ := hR.choice
  -- the subsequence
  have : SecondCountableTopology Q := ChartedSpace.secondCountable_of_sigmaCompact E Q
  obtain ⟨φ, hφ, h3, ⟨⟨par, κ, κm⟩, h4⟩, ⟨v, w⟩, -, h5⟩ := exists_subseq (P := fun n => R n (d n)) hd
    (f := fun n => ((fun y => (D.c n).at' y = 0, fun y => ((d n).2.1 y).κ, fun i => ((d n).2.2 i).κ) : (nodalPts D.X → Prop) × (nodalPts D.X → EndKind H) × (Fin M → EndKind H)))
    (F := univ ×ˢ (Set.univ.pi fun _ => K ∪ EndKind.flip '' K) ×ˢ (Set.univ.pi fun _ => K)) (finite_univ.prod ((Set.Finite.pi fun _ => hK.union (hK.image _)).prod (Set.Finite.pi fun _ => hK)))
    (fun n hn => ⟨trivial, fun y _ => (hn.2.1 y).mem.imp id fun h => ⟨_, h, by rw [(hn.2.1 y).kind, EndKind.flip_flip]⟩, fun i _ => (hn.2.2 i).1⟩)
    (g := fun n => ((fun y => ((d n).1 y, ((d n).2.1 y).m, ((d n).2.1 y).q), fun i => (((d n).2.2 i).m, ((d n).2.2 i).q)) : (nodalPts D.X → ℝ × ℝ × Q) × (Fin M → ℝ × Q)))
    (G := (Set.univ.pi fun _ => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ (Set.univ.pi fun _ => Icc (0 : ℝ) 1 ×ˢ univ))
    ((isCompact_univ_pi fun _ => isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).prod (isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_univ))
    (fun n hn => ⟨fun y _ => ⟨(hn.2.1 y).phase.2.2, (hn.2.1 y).phase.1, trivial⟩, fun i _ => ⟨(hn.2.2 i).2.1, trivial⟩⟩)
  have g1 : ∀ n y, ((D.c (φ n)).at' y = 0) = par y := fun n y => congrFun (congrArg Prod.fst (h4 n)) y
  have g2 : ∀ n y, ((d (φ n)).2.1 y).κ = κ y := fun n y => congrFun (congrArg (fun z => z.2.1) (h4 n)) y
  have g3 : ∀ n i, ((d (φ n)).2.2 i).κ = κm i := fun n i => congrFun (congrArg (fun z => z.2.2) (h4 n)) i
  have t1 := fun y => (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h5)) y
  have t2 := fun i => (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp h5)) i
  have hD' := hD.comp hφ
  have hr1 : radLog 1 ≤ S := by rw [radLog, Real.log_one, neg_zero, zero_div]; exact hS
  obtain ⟨c₀, h6⟩ := nodeForms_of_pairData (D := D.comp hφ) (B := fun n => B (φ n)) hΦ hrate hD' hr1 (fun y => by
      by_cases hy : par y
      · exact Or.inl fun n => (g1 n y).mpr hy
      · exact Or.inr fun n h => hy ((g1 n y).mp h)) (ϑ := fun n => (d (φ n)).1) (W := fun n => (d (φ n)).2.1) (fun n => (h3 n).1) (S := S) (C := C) (K := K) (fun n y => ((h3 n).2.1 y).comp hφ) (κ := κ) g2 (m₀ := fun y => (v y).2.1) (ϑ₀ := fun y => (v y).1) (q₀ := fun y => (v y).2.2)
    (fun y => ((continuous_fst.comp continuous_snd).tendsto _).comp (t1 y)) (fun y => (continuous_fst.tendsto _).comp (t1 y)) (fun y => ((continuous_snd.comp continuous_snd).tendsto _).comp (t1 y))
  have h7 : ∀ i, ∃ cm, SpecialForm (D.comp hφ) Φ (fun n => (B (φ n)).a) (fun n => (B (φ n)).u) (fun n => σ (φ n)) a₀ u₀ (D.X.marked i) (χ i) (fun n => ζ i (φ n)) (κm i) S C ((κm i).rate μ 1) (fun n => ((d (φ n)).2.2 i).c) (fun n => ((d (φ n)).2.2 i).m) (fun n => ((d (φ n)).2.2 i).q) cm (w i).1 (w i).2 := fun i => by
    refine form_of_near (((hζ i).comp hφ).specialCoord hD'.necks (hχ i)) hΦ hD' (hrate _) (hρ (Sum.inr i)) (Eventually.of_forall fun n => ?_) ((continuous_fst.tendsto _).comp (t2 i)) ((continuous_snd.tendsto _).comp (t2 i))
    have a1 := ((h3 n).2.2 i).2.2.1
    rw [g3 n i] at a1
    exact a1
  choose cm h8 using h7
  refine ⟨φ, hφ, κ, c₀, _, _, _, κm, cm, _, _, h6, fun i => ⟨S, C, _, _, _, h8 i⟩, fun i hi n => ?_, fun i P b hi n => ?_⟩
  · exact ((h3 n).2.2 i).2.2.2.1 (by rw [g3 n i, hi])
  · exact ((h3 n).2.2 i).2.2.2.2 P b (by rw [g3 n i, hi])

/-- **The forms at the special points of the limit.**  Let the orbits be non-degenerate and `2 ≤ k`.  For every bound `Λ` there are rates, positive, larger than admissible weights and equal on the two sides of a node, such that the following holds for every presentation `D` of surfaces `Y_n` with limit data of holomorphic buildings with energy at most `Λ`,
whose punctures are nodal or marked points, and for all discs `χ` at the marked points: a subsequence has the forms at all nodal points and all marked points. -/
theorem exists_forms (J : H.CompatibleJ) (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) :
    ∃ rate : EndKind H → ℝ, RateAbove J rate ∧ (∀ κ, 0 < rate κ) ∧ (∀ κ, rate (EndKind.flip κ) = rate κ) ∧ ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (D : GluedSeq Y)
      (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))), (∀ n, (B n).IsCurveBuilding J) → (∀ n, (B n).EnergyLE Λ) → (∀ n, ∀ p ∈ (B n).punct, p ∈ nodalPts (Y n) ∨ p ∈ range (Y n).marked) →
      ∀ {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}, LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) (fun n => (B n).areaMeasure) σ a₀ u₀ → ∀ χ : Fin M → OpenPartialHomeomorph D.X.S ℂ,
        ((∀ i, AttachDisk D.𝒟 (D.X.marked i) (χ i)) →
          ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q),
            NodeForms (D.comp hφ) (fun n => B (φ n)) Φ (fun n => σ (φ n)) a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ ∧ MarkedForms (D.comp hφ) (fun n => B (φ n)) Φ (fun n => σ (φ n)) a₀ u₀ rate χ κm cm mm qm) ∧
        (MarkedDiscs D χ →
          ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q),
            NodeForms (D.comp hφ) (fun n => B (φ n)) Φ (fun n => σ (φ n)) a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ ∧ MarkedFormsStd (D.comp hφ) (fun n => B (φ n)) Φ (fun n => σ (φ n)) a₀ u₀ rate χ κm cm mm qm) := by
  obtain ⟨rate, h1, h2, h3, key⟩ := exists_forms_of_coord J hn hN hΦ Λ
  refine ⟨rate, h1, h2, h3, fun {M Y} _ _ D B hB hΛ hp {σ a₀ u₀} hD χ => ⟨fun hχ => ?_, fun hχ => ?_⟩⟩
  · choose ζ ρ hζ using fun i => exists_neckCoord D (GWMemoir.General.marked_not_mem_nodalPts (X := D.X) i) (hχ i)
    obtain ⟨φ, hφ, κ, c₀, m₀, ϑ₀, q₀, κm, cm, mm, qm, h5, h6, h7, h8⟩ := key D B hB hΛ hp hD χ ζ ρ hχ hζ
    exact ⟨φ, hφ, κ, c₀, m₀, ϑ₀, q₀, κm, cm, mm, qm, h5, fun i => ⟨fun n => ζ i (φ n), ρ i, (hζ i).toNeckCoord.comp hφ, h6 i⟩, fun i hi => Eventually.of_forall (h7 i hi), fun i P b hi => Eventually.of_forall (h8 i P b hi)⟩
  · obtain ⟨φ, hφ, κ, c₀, m₀, ϑ₀, q₀, κm, cm, mm, qm, h5, h6, h7, h8⟩ := key D B hB hΛ hp hD χ (fun i _ => (χ i).symm) (fun _ => 1) hχ.disc fun i => markedCoord_std D (GWMemoir.General.marked_not_mem_nodalPts (X := D.X) i) (hχ.disc i) (hχ.struct i)
    exact ⟨φ, hφ, κ, c₀, m₀, ϑ₀, q₀, κm, cm, mm, qm, h5, h6, fun i hi => Eventually.of_forall (h7 i hi), fun i P b hi => Eventually.of_forall (h8 i P b hi)⟩

/-- The forms in the coordinates of the discs are forms at the marked points. -/
theorem MarkedFormsStd.markedForms {D : GluedSeq Y} {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {rate : EndKind H → ℝ} {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κ : Fin M → EndKind H} {c₀ m₀ : Fin M → ℝ} {q₀ : Fin M → Q}
    (h : MarkedFormsStd D B Φ σ a₀ u₀ rate χ κ c₀ m₀ q₀) (hχ : MarkedDiscs D χ) : MarkedForms D B Φ σ a₀ u₀ rate χ κ c₀ m₀ q₀ :=
  ⟨fun i => ⟨_, 1, (markedCoord_std D (GWMemoir.General.marked_not_mem_nodalPts (X := D.X) i) (hχ.disc i) (hχ.struct i)).toNeckCoord, h.form i⟩, h.smooth, h.punct⟩

end SFT.Compactness
