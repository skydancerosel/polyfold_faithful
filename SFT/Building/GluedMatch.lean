import SFT.Building.FamilyConverge

/-!
# The matching condition of glued data at the interfaces which are not glued

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and 17.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*,
Geom. Topol. 7 (2003), 7.2.

* **`BuildingFamily.gluedData_match`**: if the glued data with the map `(a', u')` are a building, then at an interface with parameter `0` the map `u'` has the same limit along the ray `t = 0` of the lower end
  and along the ray `t = ϑ` of the upper end, where `ϑ` is the parameter of the angle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-- The matching condition, with the angle of the glued data at the given pair. -/
theorem BuildingData.IsBuilding.match_rays {X : NodedSurface} {C : BuildingData H X} (hC : C.IsBuilding 3 (δ.δ 0).δ) {ζ ζ' : X.S} (h : C.IsIface ζ ζ') {φ φ' : OpenPartialHomeomorph X.S ℂ}
    (hφ : X.IsHolChart φ ζ) (hφ' : X.IsHolChart φ' ζ') {v w : E2} {ϑ : ℝ} (hv : X.dφ φ ζ v = 1) (hw : X.dφ φ' ζ' w = Complex.exp (-2 * Real.pi * ϑ * Complex.I)) (hvw : (v, w) ∈ C.angle ζ ζ') :
    ∃ q, Tendsto (fun s : ℝ => C.u (X.polar φ (s, 0))) atTop (𝓝 q) ∧ Tendsto (fun s : ℝ => C.u (X.polar φ' (s, ϑ))) atTop (𝓝 q) := by
  have hz : ζ ∈ C.posAll := Or.inr ⟨_, h⟩
  have hz' : ζ' ∈ C.negAll := Or.inr ⟨_, h⟩
  have hπ : ∀ o, (δ.δ 0).δ o < 2 * Real.pi := (δ.δ 0).lt
  obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 fun h' => (hC.orbit_none _).1 h' (Or.inl hz)
  have hO' : C.orbit ζ' = some O := (hC.orbit_iface _ _ h).symm.trans hO
  have hev : ∀ y₀, ∀ᶠ y in 𝓝[≠] y₀, ContinuousAt C.a y ∧ ContinuousAt C.u y := fun y₀ => by
    filter_upwards [hC.eventually_punct y₀] with y hy
    have hop := hC.finite_punct.isClosed.isOpen_compl.mem_nhds hy.1
    exact ⟨hC.continuousOn_a.continuousAt hop, hC.continuousOn_u.continuousAt hop⟩
  obtain ⟨c₁, γ₁, -, e1⟩ := (hC.end_pos _ hz O hO).read (Or.inl rfl) (by norm_num) ((δ.δ 0).pos _).le (hπ _) ((hev _).mono fun y h => h.1) ((hev _).mono fun y h => h.2) hφ
  obtain ⟨c₂, γ₂, -, e2⟩ := (hC.end_neg _ hz' O hO').read (Or.inr rfl) (by norm_num) ((δ.δ 0).pos _).le (hπ _) ((hev _).mono fun y h => h.1) ((hev _).mono fun y h => h.2) hφ'
  obtain ⟨q, q1, q2⟩ := hC.angle_match _ _ _ hvw
  have r1 := (e1.isDirLimit_iff (Or.inl rfl) le_rfl (hπ _) hφ (r := 1) (θ := 0) one_pos (by rw [hv]; simp)).1 q1
  have r2 := (e2.isDirLimit_iff (Or.inr rfl) le_rfl (hπ _) hφ' (r := 1) (θ := ϑ) one_pos (by rw [hw]; simp)).1 q2
  have t1 := e1.tendsto_u le_rfl 0
  have t2 := e2.tendsto_u le_rfl ϑ
  rw [← r1] at t1
  rw [← r2] at t2
  exact ⟨q, t1, t2⟩

/-- **The matching condition of the glued data** at an interface with parameter `0`. -/
theorem BuildingFamily.gluedData_match (𝓕 : BuildingFamily B P₀ F₀) {p : (𝓕.PSp N hB) 0} (hp : p.1 ∈ glueDom hB) {a' : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).S → ℝ}
    {u' : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).S → Q} (hb : (𝓕.gluedData p a' u').IsBuilding 3 (δ.δ 0).δ) (z : IfacePair B) (h0 : (gluePar p.1).at' z.1.1 = 0) :
    ∃ q, Tendsto (fun s : ℝ => u' (𝓕.prP p ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) (s, 0)))) atTop (𝓝 q) ∧
      Tendsto (fun s : ℝ => u' (𝓕.prP p ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) (s, ((ZSp.par p.1.2.2).1 z).2.2.2)))) atTop (𝓝 q) := by
  have hk := 𝓕.agrees_parO p
  have hz := z.2
  obtain ⟨n1, n2⟩ := hz.mem_nodalPts
  have hc := mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) hz.1 h0
  have h1 : (𝓕.gluedData p a' u').IsIface (𝓕.prP p z.1.1) (𝓕.prP p z.1.2) := ((isShape_withAngles 𝓕.𝔅 _).glue_isIface hk (admissible_withAngles hp)).2 ⟨_, _, hz, h0, rfl, rfl⟩
  have H1 := 𝓕.𝔅.isHolChart (z := z.1.1) (Or.inr n1)
  have H2 := 𝓕.𝔅.isHolChart (z := z.1.2) (Or.inr n2)
  obtain ⟨φ₁, a1, a2, a3⟩ := exists_coreChart (𝒟 := 𝓕.𝔅.𝒟) hk hc.1 (eventually_agrees_nodal (𝒟 := 𝓕.𝔅.𝒟) hk (nodal_piece.1 n1)) H1.1
  obtain ⟨φ₂, b1, b2, b3⟩ := exists_coreChart (𝒟 := 𝓕.𝔅.𝒟) hk hc.2 (eventually_agrees_nodal (𝒟 := 𝓕.𝔅.𝒟) hk (nodal_piece.1 n2)) H2.1
  set ϑ := ((ZSp.par p.1.2.2).1 z).2.2.2 with hϑ
  obtain ⟨v, hv⟩ := H1.1.dφ_surjective 1
  obtain ⟨w, hw⟩ := H2.1.dφ_surjective (Complex.exp (-2 * Real.pi * ϑ * Complex.I))
  have m1 : (v, w) ∈ angleOf δ 𝓕.𝔅 hB p.1.2.2 z.1.1 z.1.2 := (mem_angleOf _).2 ⟨hz, 1, one_pos, by
    refine (congrArg₂ (· * ·) hv hw).trans ?_
    push_cast; rfl⟩
  obtain ⟨q, q1, q2⟩ := hb.match_rays h1 a1 b1 (v := MultiDisks.D 𝓕.𝔅.𝒟 (gluePar p.1) hk z.1.1 v) (w := MultiDisks.D 𝓕.𝔅.𝒟 (gluePar p.1) hk z.1.2 w) (ϑ := ϑ) ((a3 v).trans hv) ((b3 w).trans hw)
    ⟨_, _, hz, h0, rfl, rfl, _, m1, rfl⟩
  exact ⟨q, q1.congr fun s => congrArg u' (a2 _), q2.congr fun s => congrArg u' (b2 _)⟩

end SFT
