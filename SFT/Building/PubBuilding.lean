import SFT.Building.EndRate
import SFT.Building.AreaStrip
import SFT.Building.PiecesNearWalkCurve
import SFT.Building.SphereSurface

/-!
# Holomorphic buildings with the asymptotics of the compactness theorem

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Sections 5 and 7: a holomorphic building consists of smooth `J̃`-holomorphic maps of finite
energy, which converge at the punctures to periodic orbits in `C^∞(S¹)` (Proposition 5.6).  Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Definitions 3.1 and 3.2, ask for the
class `(3, δ₀)`, that is for exponential convergence.  For non-degenerate orbits the second condition follows from the first.

* `PubEnd`: the asymptotics at a puncture, without a rate, with bounded `ω`-area of the end.
* `IsPubBuilding`: the conditions on a holomorphic building, where the maps are smooth and the asymptotics are `PubEnd`.
* **`PubEnd.hasEnd`**: the class `(3, d)` at the puncture for every admissible weight `d < 2π`.
* **`IsPubBuilding.isBuilding`**: such a building is a stable building of class `(3, δ₀)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. The class at a puncture -/

theorem isEndSign_sgn (b : Bool) : IsEndSign (sgn b) := by cases b <;> simp [IsEndSign, sgn_true, sgn_false]

/-- **The class at a puncture from the exponential rate.** -/
theorem endRep_of_decay {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {a : X.S → ℝ} {u : X.S → Q} {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ) {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {b : Bool}
    {d μ c m S M : ℝ} (hd : 0 ≤ d) (hμ : d < μ)
    (h : DecaysOn S M μ False 0 fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p) :
    X.EndRep 3 d (sgn b) P a u φ c (loopRot γ (m : S1)) := by
  have h1 := end_of_decay hd hμ h
  have h5 := P1WiEnd.clm h1 (ContinuousLinearMap.fst ℝ ℝ (RN N))
  have h6 := P1WiEnd.clm h1 (ContinuousLinearMap.snd ℝ ℝ (RN N))
  set γ' := loopRot γ (m : S1) with hγ'
  have e : ∀ p : ℝ × ℝ, loopR (Φ ∘ γ.1) (sgnK b P.k * p.2 + m) = Φ (γ'.1 ((sgn b * P.k * p.2 : ℝ) : S1)) := fun p => by
    rw [loopR, comp_apply, hγ', loopRot_apply, cast_sgnK, AddCircle.coe_add]
  refine ⟨h5.congr (s₁ := 0) fun p _ => ?_, fun F hF => ?_⟩
  · rfl
  obtain ⟨F', hF', hF''⟩ := exists_contDiff_extension hΦ hF
  have hw : ContDiff ℝ ∞ fun t : ℝ => Φ (γ'.1 ((sgn b * P.k * t : ℝ) : S1)) := by
    have : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, RN N) ∞ fun t : ℝ => Φ (γ'.1 (t : S1)) := hΦ.contMDiff.comp γ'.2.smooth
    exact this.contDiff.comp (contDiff_const.mul contDiff_id)
  have h7 := end_comp_sub (by omega) (g := fun p => Φ (u (X.polar φ p))) (h6.congr (s₁ := 0) fun p _ => by rw [← e]; rfl) hw (fun t => by rw [(isEndSign_sgn b).coe_add_one]) hF'
  exact h7.congr (s₁ := 0) fun p _ => by rw [hF'', hF'']

/-- **The asymptotics at a puncture**: in some holomorphic coordinate `u(s, ·) → γ(± k ·)` and `a(s, ·)/s → ± T` in `C^∞(S¹)`, and the `ω`-area of the end is finite. -/
def PubEnd (X : NodedSurface) (H : StableHamiltonian E Q n) (b : Bool) (P : PeriodicOrbit E Q) (a : X.S → ℝ) (u : X.S → Q) (z : X.S) : Prop :=
  ∃ φ, X.IsHolChart φ z ∧ ∃ γ ∈ P.reps, EndLimit b P γ.1 (fun p => a (X.polar φ p)) (fun p => u (X.polar φ p)) ∧
    ∃ A S : ℝ, ∀ s₁ s₂ τ, S ≤ s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (fun p => u (X.polar φ p)) q ≤ A

/-- **The exponential class at a puncture.** -/
theorem PubEnd.hasEnd [T2Space Q] [CompactSpace Q] {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {z : X.S} {b : Bool} {P : PeriodicOrbit E Q} (hn : 2 ≤ n) (hP : IsReebOrbit H P) (h : PubEnd X H b P a u z)
    (hh : ∀ᶠ y in 𝓝[≠] z, CylHol J.Jtilde X.j a u y) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) : X.HasEnd 3 d (sgn b) P a u z := by
  obtain ⟨φ, hφ, γ, hγ, h1, A, S, hA⟩ := h
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨s₀, h3⟩ := hφ.exists_polar_mem hh
  have hu : IsJCyl J (Ioi s₀) (fun p => a (X.polar φ p)) fun p => u (X.polar φ p) :=
    isJCyl_of_curveHol (fun p hp => (h3 p (le_of_lt hp)).2.strip (holStrip_polar hφ (h3 p (le_of_lt hp)).1)) (fun s t => by rw [NodedSurface.polar_add_one]) fun s t => by rw [NodedSurface.polar_add_one]
  obtain ⟨μ, hμ, c, m, S', M, h4⟩ := exists_rate hn hP hγ hu h1 hA hΦ hd h2
  exact (endRep_of_decay hΦ hd.1.le hμ h4).hasEnd (isEndSign_sgn b) le_rfl hφ (loopRot_mem hγ _)

/-! ## 2. The class at a nodal point -/

/-- **Maps which are smooth near `x` are of class `(3, d)` at `x`**, for `d < 2π`. -/
theorem isClassNear_of_smooth {F R : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace R] [ChartedSpace F R] [IsManifold 𝓘(ℝ, F) ∞ R] {X : NodedSurface} {x : X.S} {u : X.S → R}
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ u y) {d : ℝ} (hd : 0 ≤ d) (h2 : d < 2 * Real.pi) : X.IsClassNear (F := F) 3 d u x := by
  have hne : Nonempty X.S := ⟨x⟩
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have hx : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have ht : ContinuousAt φ.symm 0 := φ.continuousAt_symm (hφ.2.1 ▸ φ.map_source hφ.1)
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun w => extChartAt 𝓘(ℝ, F) (u x) (u (φ.symm w))) w := by
    have h4 : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ u y ∧ u y ∈ (extChartAt 𝓘(ℝ, F) (u x)).source :=
      hu.and (hu.self_of_nhds.continuousAt.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, F)) (u x)).mem_nhds (mem_extChartAt_source (u x))))
    filter_upwards [φ.open_target.mem_nhds (hφ.2.1 ▸ φ.map_source hφ.1), ht.eventually (by rw [hx]; exact h4)] with w hw hw'
    refine contMDiffAt_iff_contDiffAt.1 ?_
    exact (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, F)]; exact hw'.2)).comp w (hw'.1.comp w (hφ.smooth_symm w hw))
  have h5 := EndClass.of_smooth (k := 3) hd h2 h3
  rw [hx] at h5
  exact isClassNear_of_endClass hd hφ (hu.mono fun _ h => h.continuousAt) h5

/-! ## 3. Buildings -/

namespace BuildingData

variable {X : NodedSurface} (B : BuildingData H X)

/-- **Holomorphic buildings in the sense of the compactness theorem**: smooth `J̃`-holomorphic maps which have the asymptotics `PubEnd` at the punctures; the remaining conditions are those of `IsBuilding`. -/
structure IsPubBuilding (J : H.CompatibleJ) : Prop where
  finite_neg : B.neg.Finite
  finite_mark : B.mark.Finite
  finite_pos : B.pos.Finite
  neg_mark : Disjoint B.neg B.mark
  neg_pos : Disjoint B.neg B.pos
  mark_pos : Disjoint B.mark B.pos
  free_nodal : Disjoint (B.neg ∪ B.mark ∪ B.pos) X.nodalPts
  floor_const : IsLocallyConstant B.floor
  floor_le : ∀ x, B.floor x ≤ B.top
  floor_node : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x
  floor_neg : ∀ x ∈ B.neg, B.floor x = 0
  floor_pos : ∀ x ∈ B.pos, B.floor x = B.top
  orbit_none : ∀ x, B.orbit x = none ↔ x ∉ B.punct
  orbit_iface : ∀ z z', B.IsIface z z' → B.orbit z = B.orbit z'
  smooth_a : ∀ x ∉ B.punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ B.a x
  smooth_u : ∀ x ∉ B.punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ B.u x
  hol : ∀ x ∉ B.punct, ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)
  nodal : ∀ x y, B.IsNode x y → B.a x = B.a y ∧ B.u x = B.u y
  end_pos : ∀ z ∈ B.posAll, ∀ P, B.orbit z = some P → PubEnd X H true P.1 B.a B.u z
  end_neg : ∀ z ∈ B.negAll, ∀ P, B.orbit z = some P → PubEnd X H false P.1 B.a B.u z
  angle_iface : ∀ z z', B.IsIface z z' → X.IsAngle z z' (B.angle z z')
  angle_empty : ∀ z z', ¬ B.IsIface z z' → B.angle z z' = ∅
  angle_match : ∀ z z', ∀ v ∈ B.angle z z', ∃ q, X.IsDirLimit B.u z v.1 q ∧ X.IsDirLimit B.u z' v.2 q
  stable : ∀ x, ¬ B.IsTrivialCyl x → B.IsUnstable x → 0 < B.area x
  nontrivial : ∀ i ≤ B.top, ∃ x, B.floor x = i ∧ ¬ B.IsTrivialCyl x

variable {B}

namespace IsPubBuilding

theorem finite_punct (h : B.IsPubBuilding J) : B.punct.Finite :=
  (((h.finite_neg.union h.finite_mark).union h.finite_pos).union X.finite_nodalPts).subset punct_subset_special

/-- The points of a node inside a floor are not punctures. -/
theorem notMem_punct (h : B.IsPubBuilding J) {x y : X.S} (hxy : B.IsNode x y) : x ∉ B.punct := fun hx => by
  have hxn : x ∈ X.nodalPts := ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩
  have huniq : ∀ z, s(x, z) ∈ X.nodes → z = y := fun z hz => Sym2.congr_right.1 (X.disjoint _ hz _ hxy.1 x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
  have hfree : x ∉ B.neg ∪ B.mark ∪ B.pos := fun h' => disjoint_left.1 h.free_nodal h' hxn
  rcases hx with (hx | ⟨z, hz⟩) | (hx | ⟨z, hz⟩)
  · exact hfree (Or.inr hx)
  · have := hz.2; rw [huniq z hz.1, hxy.2] at this; omega
  · exact hfree (Or.inl (Or.inl hx))
  · have h1 := hz.2
    rw [huniq z (by rw [Sym2.eq_swap]; exact hz.1), hxy.2] at h1; omega

theorem cylHol (h : B.IsPubBuilding J) {x : X.S} (hx : x ∉ B.punct) : CylHol J.Jtilde X.j B.a B.u x := ⟨h.smooth_a x hx, h.smooth_u x hx, h.hol x hx⟩

theorem eventually_cylHol (h : B.IsPubBuilding J) (x : X.S) : ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j B.a B.u y := by
  have h1 : (B.punct \ {x}).Finite := h.finite_punct.subset sdiff_subset
  have h2 : ∀ᶠ y in 𝓝 x, y ∉ B.punct \ {x} := h1.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
  exact h.cylHol fun h3 => hy ⟨h3, hy'⟩

/-- The area of a component is not negative. -/
theorem area_nonneg [T2Space Q] (h : B.IsPubBuilding J) (x : X.S) : 0 ≤ B.area x := by
  classical
  have hne : Nonempty X.S := ⟨x⟩
  obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X.conn
  have hpos : ∀ z ∉ B.punct, ∀ v, 0 ≤ pullOm H.om B.u z v (X.j.J z v) := fun z hz v => om_nonneg_of_hol (h.hol z hz v)
  have e : B.area x = ∑ i ∈ s, X.conn.chartIntegral i fun y => ρ i y • (connectedComponent x).indicator (pullOm H.om B.u) y := hsum _
  rw [e]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [NodalSurface.chartIntegral_eq_areaDens]
  refine integral_nonneg_of_ae ?_
  have e2 : (fun y => ρ i y • (connectedComponent x).indicator (pullOm H.om B.u) y) = fun y => (ρ i y * (connectedComponent x).indicator (fun _ => (1 : ℝ)) y) • pullOm H.om B.u y := funext fun y => by
    by_cases hy : y ∈ connectedComponent x
    · have e3 : (connectedComponent x).indicator (pullOm H.om B.u) y = pullOm H.om B.u y := indicator_of_mem hy _
      have e4 : (connectedComponent x).indicator (fun _ => (1 : ℝ)) y = 1 := indicator_of_mem hy _
      rw [e3, e4, mul_one]
    · have e3 : (connectedComponent x).indicator (pullOm H.om B.u) y = 0 := indicator_of_notMem hy _
      have e4 : (connectedComponent x).indicator (fun _ => (1 : ℝ)) y = 0 := indicator_of_notMem hy _
      rw [e3, e4, mul_zero, smul_zero, zero_smul]
  rw [e2]
  exact ae_dens_nonneg (X := X.conn) h.finite_punct hpos fun y => mul_nonneg (ρ.nonneg i y) (indicator_nonneg (fun _ _ => zero_le_one) y)

/-- **The exponential rate at the punctures need not be assumed.** For a non-degenerate stable Hamiltonian structure on a closed manifold a holomorphic building with the asymptotics of Proposition 5.6 is a stable building of
class `(3, δ₀)`, for every weight sequence. -/
theorem isBuilding [T2Space Q] [CompactSpace Q] (hn : 2 ≤ n) (δ : WeightSequence J) (h : B.IsPubBuilding J) : B.IsBuilding 3 (δ.δ 0).δ where
  finite_neg := h.finite_neg
  finite_mark := h.finite_mark
  finite_pos := h.finite_pos
  neg_mark := h.neg_mark
  neg_pos := h.neg_pos
  mark_pos := h.mark_pos
  free_nodal := h.free_nodal
  floor_const := h.floor_const
  floor_le := h.floor_le
  floor_node := h.floor_node
  floor_neg := h.floor_neg
  floor_pos := h.floor_pos
  orbit_none := h.orbit_none
  orbit_iface := h.orbit_iface
  continuousOn_a := fun x hx => (h.smooth_a x hx).continuousAt.continuousWithinAt
  continuousOn_u := fun x hx => (h.smooth_u x hx).continuousAt.continuousWithinAt
  regular := fun x hx _ => by
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ B.punct := h.finite_punct.isClosed.isOpen_compl.mem_nhds hx
    exact ⟨isHlocNear_of_contMDiffAt le_rfl (h1.mono h.smooth_a), isHlocNear_of_contMDiffAt le_rfl (h1.mono h.smooth_u)⟩
  nodal := fun x y hxy => by
    have hx : x ∉ B.punct := h.notMem_punct hxy
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ B.punct := h.finite_punct.isClosed.isOpen_compl.mem_nhds hx
    exact ⟨isClassNear_of_smooth (h1.mono h.smooth_a) ((δ.δ 0).pos _).le ((δ.δ 0).lt _), isClassNear_of_smooth (h1.mono h.smooth_u) ((δ.δ 0).pos _).le ((δ.δ 0).lt _), h.nodal x y hxy⟩
  end_pos := fun z hz P hP => by
    have h1 := (h.end_pos z hz P hP).hasEnd (J := J) hn P.2 (h.eventually_cylHol z) ((δ.δ 0).admissible P) ((δ.δ 0).lt _)
    rwa [sgn_true] at h1
  end_neg := fun z hz P hP => by
    have h1 := (h.end_neg z hz P hP).hasEnd (J := J) hn P.2 (h.eventually_cylHol z) ((δ.δ 0).admissible P) ((δ.δ 0).lt _)
    rwa [sgn_false] at h1
  angle_iface := h.angle_iface
  angle_empty := h.angle_empty
  angle_match := h.angle_match
  area_nonneg := h.area_nonneg
  stable := h.stable
  nontrivial := h.nontrivial

end IsPubBuilding

end BuildingData

end SFT
