import SFT.Compactness.GluedPubForms
import SFT.Compactness.LimitBuildingExample
import SFT.Compactness.BuildingSurface

/-!
# An example for the convergence from the plumbing data

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.3.

* **`exists_plumbConv_const`**: each holomorphic building satisfies the conditions `PlumbConv` for the constant sequence.
* `exists_plumbConv_breaking`: a building of height two on an ellipsoid, with an interface and a free puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure SFT.Orbit

noncomputable section

namespace SFT.Compactness

/-- Limits along the rays, uniformly in the direction, are limits along `rayF`. -/
theorem tendsto_rayF_of_rayLim {T : Type} [TopologicalSpace T] {f : ℂ → T} {q : Circle → T} (h : RayLim f q) (θ : Circle) : Tendsto f (rayF θ) (𝓝 (q θ)) := by
  have h0 : ∀ᶠ w : ℂ in rayF θ, w ≠ 0 := rayF_le θ self_mem_nhdsWithin
  have h1 : Tendsto (fun w : ℂ => ‖w‖) (rayF θ) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero.mono_left (rayF_le θ)
  have h2 : Tendsto (fun w : ℂ => Circle.exp w.arg) (rayF θ) (𝓝 θ) := by
    refine tendsto_subtype_rng.2 ((tendsto_dirOf_rayF θ).congr' (h0.mono fun w hw => ?_))
    change dirOf w = ((Circle.exp w.arg : Circle) : ℂ)
    rw [Circle.coe_exp, dirOf]
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hw)
  refine ((h θ).comp (h1.prodMk h2)).congr fun w => ?_
  change f ((‖w‖ : ℂ) * (Circle.exp w.arg : ℂ)) = f w
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n M : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- The coordinates of the constant sequence at a nodal point. -/
theorem nodeChartY_constSeq {X : NodalSurface M} (𝒟 : SmallDiskStructure X) (i : ℕ) (x : nodalPts X) : nodeChartY (constSeq 𝒟) i x =ᶠ[𝓝 x.1] 𝒟.chart x := by
  filter_upwards [(isOpen_disk (𝒟 := 𝒟) x 1).mem_nhds (self_mem_disk x one_pos)] with q hq
  have h1 := GlueOne.nodeChart_toZ (G := plainOne (constSeq 𝒟) i) (x := x) (z := 𝒟.chart x q) hq.2 (show (0 : PlumbingPar X).at' x = 0 from rfl)
  have h2 : (plainOne (constSeq 𝒟) i).toZ (𝒟.pt x (𝒟.chart x q)) = q := (constSeq_toY 𝒟 i _).trans ((𝒟.chart x).left_inv hq.1)
  exact (congrArg _ h2).symm.trans h1.2

open Classical in
/-- **The constant sequence of a holomorphic building satisfies the conditions.** -/
theorem exists_plumbConv_const (hn : 2 ≤ n) (δ : WeightSequence J) {X : NodalSurface M} (𝒟 : SmallDiskStructure X) {B : BuildingData H (NodedSurface.ofNodal X)} (h : B.IsCurveBuilding J) (hm : B.neg ∪ B.mark ∪ B.pos ⊆ range X.marked) :
    ∃ r, PlumbConv (constSeq 𝒟) B (fun _ => B) r (fun _ => r) id fun _ _ => 0 := by
  have hY : ∀ i, (constSeq 𝒟).toY i = id := fun i => funext (constSeq_toY 𝒟 i)
  have h0 : ∀ i x, ((constSeq 𝒟).c i).at' x = 0 := fun _ _ => rfl
  have hr : ∀ x : nodalPts X, ∃ r, B.IsIface x.1 (partner x).1 → AngleNum (NodedSurface.ofNodal X) (B.angle x.1 (partner x).1) (𝒟.chart x) (𝒟.chart (partner x)) x.1 (partner x).1 r := fun x => by
    by_cases hx : B.IsIface x.1 (partner x).1
    · exact (exists_angleNum (h.angle_iface _ _ hx) (𝒟.isHolChart x) (𝒟.isHolChart (partner x))).imp fun _ h _ => h
    · exact ⟨1, fun h => absurd h hx⟩
  choose r₀ hr₀ using hr
  let r : nodalPts X → Circle := fun x => if B.IsIface x.1 (partner x).1 then r₀ x else if B.IsIface (partner x).1 x.1 then r₀ (partner x) else 1
  have hr1 : ∀ x, B.IsIface x.1 (partner x).1 → r x = r₀ x := fun x hx => if_pos hx
  have hrs : ∀ x, r (partner x) = r x := fun x => by
    simp only [r, partner_partner]
    by_cases h1 : B.IsIface x.1 (partner x).1
    · have h2 : ¬ B.IsIface (partner x).1 x.1 := fun h2 => by have := h1.2; have := h2.2; omega
      rw [if_neg h2, if_pos h1, if_pos h1]
    · by_cases h2 : B.IsIface (partner x).1 x.1
      · rw [if_pos h2, if_neg h1, if_pos h2]
      · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
  have hang : ∀ x : nodalPts X, B.IsIface x.1 (partner x).1 → AngleNum (NodedSurface.ofNodal X) (B.angle x.1 (partner x).1) (𝒟.chart x) (𝒟.chart (partner x)) x.1 (partner x).1 (r x) := fun x hx => by rw [hr1 x hx]; exact hr₀ x hx
  have hray : ∀ x : X.S, ∀ φ : OpenPartialHomeomorph X.S ℂ, (NodedSurface.ofNodal X).IsHolChart φ x → ∃ q : Circle → Q, ∀ θ, Tendsto (fun w => B.u (φ.symm w)) (rayF θ) (𝓝 (q θ)) := fun x φ hφ => by
    by_cases hx : x ∈ B.punct
    · have h1 : ∃ (P : orbits H) (b : Bool), PubEnd (NodedSurface.ofNodal X) H b P.1 B.a B.u x := by
        rcases hx with hx | hx
        · obtain ⟨P, hP⟩ := h.exists_orbit (Or.inl hx); exact ⟨P, _, h.end_pos x hx P hP⟩
        · obtain ⟨P, hP⟩ := h.exists_orbit (Or.inr hx); exact ⟨P, _, h.end_neg x hx P hP⟩
      obtain ⟨P, b, h1⟩ := h1
      obtain ⟨q, hq⟩ := exists_rayLim hn δ h1 (h.eventually_cylHol x) hφ
      exact ⟨q, tendsto_rayF_of_rayLim hq⟩
    · have h1 : Tendsto φ.symm (𝓝[≠] 0) (𝓝[≠] x) := PlumbConv.tendsto_symm_ne hφ.1 hφ.2.1
      have h2 : ContinuousAt (X := X.S) B.u x := (h.smooth_u x hx).continuousAt
      exact ⟨fun _ => B.u x, fun θ => h2.tendsto.comp ((h1.mono_right nhdsWithin_le_nhds).mono_left (rayF_le θ))⟩
  refine ⟨r,
  { marked := hm
    neg := Eventually.of_forall fun i => by rw [hY]; exact (image_id _).symm
    mark := Eventually.of_forall fun i => by rw [hY]; exact (image_id _).symm
    pos := Eventually.of_forall fun i => by rw [hY]; exact (image_id _).symm
    r_symm := hrs
    ρ_symm := fun _ => hrs
    ρ_lim := fun _ => tendsto_const_nhds
    phase := fun i x hx => absurd (h0 i x) hx
    angle := hang
    angle_n := Eventually.of_forall fun i x _ hi => ?_
    g_zero := rfl
    g_succ := fun j _ => Or.inr rfl
    g_top := Eventually.of_forall fun _ => rfl
    floor_const := h.floor_const
    floor := Eventually.of_forall fun i q _ _ => by rw [hY]; rfl
    conv_u := fun q _ hq => ?_
    conv_a := fun q _ hq => ?_
    neck := fun x => ?_
    punct := fun q hq _ => ?_ }⟩
  · have e1 : ∀ y : nodalPts X, (NodedSurface.ofNodal X).dφ (nodeChartY (constSeq 𝒟) i y) y.1 = (NodedSurface.ofNodal X).dφ (𝒟.chart y) y.1 := fun y => (nodeChartY_constSeq 𝒟 i y).mfderiv_eq
    rw [hY] at hi ⊢
    intro v w
    refine (hang x hi v w).trans ?_
    have e2 : ∀ (y : nodalPts X) (v : E2), (NodedSurface.ofNodal X).dφ (nodeChartY (constSeq 𝒟) i y) y.1 v = (NodedSurface.ofNodal X).dφ (𝒟.chart y) y.1 v := fun y v => congrArg (fun T : E2 →L[ℝ] ℂ => T v) (e1 y)
    exact exists_congr fun ρ => and_congr_right fun _ => Iff.of_eq (congrArg (fun z : ℂ => z = (ρ : ℂ) * r x) (congrArg₂ (fun z z' : ℂ => z * z') (e2 x v) (e2 (partner x) w)).symm)
  · have h2 : ContinuousAt (X := X.S) B.u q := (h.smooth_u q hq).continuousAt
    exact (h2.tendsto.comp (tendsto_snd (f := atTop (α := ℕ)))).congr fun p => congrArg B.u (constSeq_toY 𝒟 p.1 p.2).symm
  · have h2 : ContinuousAt (X := X.S) B.a q := (h.smooth_a q hq).continuousAt
    refine (h2.tendsto.comp (tendsto_snd (f := atTop (α := ℕ)))).congr fun p => ?_
    rw [sub_zero]; exact congrArg B.a (constSeq_toY 𝒟 p.1 p.2).symm
  · obtain ⟨q, hq⟩ := hray x.1 (𝒟.chart x) (𝒟.isHolChart x)
    exact ⟨q, fun θ => ((hq θ).comp (tendsto_snd.mono_left inf_le_left)).congr fun p => congrArg B.u (constSeq_toY 𝒟 p.1 _).symm⟩
  · obtain ⟨φ, hφ⟩ := (NodedSurface.ofNodal X).exists_isHolChart q
    obtain ⟨l, hl⟩ := hray q φ hφ
    exact ⟨φ, l, hφ, fun θ => ((hl θ).comp tendsto_snd).congr fun p => congrArg B.u (constSeq_toY 𝒟 p.1 _).symm⟩

open Ellipsoid in
/-- **Example of height two**, on the ellipsoid with the weights `1`, `√2`: the constant sequence of a building with one interface and one free positive puncture. -/
theorem exists_plumbConv_breaking : ∃ (b : ℝ) (hb : 1 ≤ b) (X : NodalSurface 1) (𝒟 : SmallDiskStructure X) (B : BuildingData (ellSH hb) (NodedSurface.ofNodal X)) (r : nodalPts X → Circle),
    B.IsCurveBuilding (ellCJ hb) ∧ B.top = 1 ∧ B.pos.Nonempty ∧ (∃ x y, B.IsIface x y) ∧ PlumbConv (constSeq 𝒟) B (fun _ => B) r (fun _ => r) id fun _ _ => 0 := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have h3 := irrational_sqrt_two
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ h1) (isNondegenerate_ell h1 h3)
  let F := ordB h1 h2 h3
  have hF : F.IsAdded [] 1 := ⟨connected_quot genera_brkX, List.nodup_nil, fun x hx => (List.not_mem_nil hx).elim, rfl⟩
  let B : BuildingData (ellSH h1) (NodedSurface.ofNodal (F.toNodal hF)) := F.B
  have hB : B.IsCurveBuilding (ellCJ h1) := F.curve
  obtain ⟨𝒟⟩ : Nonempty (SmallDiskStructure (F.toNodal hF)) := inferInstance
  have hm : B.neg ∪ B.mark ∪ B.pos ⊆ range (F.toNodal hF).marked := fun x hx =>
    (F.range_marked_toNodal hF).symm.subset (OrderedBuilding.mem_points.2 (Or.inl hx))
  obtain ⟨r, hr⟩ := exists_plumbConv_const le_rfl δ 𝒟 hB hm
  exact ⟨√2, h1, F.toNodal hF, 𝒟, B, r, hB, rfl, ⟨bp true inftyS, rfl⟩, ⟨bp false inftyS, bp true zeroS, ⟨rfl, rfl⟩⟩, hr⟩

end SFT.Compactness
