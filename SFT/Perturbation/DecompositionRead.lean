import SFT.Perturbation.DecompositionNear
import SFT.Perturbation.DiscFieldForm

/-!
# The coordinates of the surfaces before the gluing, read in the chart

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 12; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

* **`exists_fixedRead_vary`**: the maps `ϑ_y` of `VaryGluing` near a marked point off the discs are `ζ ↦ f(y, ζ)` in the coordinates at this point, with an `IsHolFam` `f`, `f(y, 0) = 0`, and `f(y₀, ζ) = ζ`.
* **`exists_endCoord`**: the coordinate `h_y` at a free puncture of the surface before the gluing is, in the disc of the chart, `ζ exp E((τ, (a, v)), ζ)` with an `IsHolFam` `E`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

/-! ## 1. One family -/

section Family

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- **The maps `ϑ_y` near a marked point**, in a coordinate at this point. -/
theorem exists_fixedRead_vary (S : VaryGluing F B τ₀) {p : α.X.S} (hp : p ∈ α.marks) (hpu : p ∉ F.𝒟.union) {φ : OpenPartialHomeomorph α.X.S ℂ} (hφ : P1soHolChart α.X φ) (h1 : p ∈ φ.source) (h0 : φ p = 0)
    (hj : ∀ᶠ q in 𝓝 p, ∀ v ∈ F.𝔡.V, (F.𝔡.j v).J q = α.X.j.J q) :
    ∃ f : (P × F.Param) × ℂ → ℂ, IsHolFam f (τ₀, 0) ∧ (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), f (y, 0) = 0) ∧ deriv (fun ζ => f ((τ₀, 0), ζ)) 0 ≠ 0 ∧
      ∀ᶠ q : (P × F.Param) × ℂ in 𝓝 ((τ₀, (0 : F.Param)), (0 : ℂ)), F.𝒟.proj (F.c .exponential (S.o q.1)) (φ.symm (f q)) = S.map q.1 (φ.symm q.2) := by
  classical
  obtain ⟨θ, a1, -, a3⟩ := S.core 1 one_pos le_rfl
  have hoff : ∀ᶠ q in 𝓝 p, q ∉ F.𝒟.union := F.𝒟.isClosed_union.isOpen_compl.mem_nhds hpu
  have hoff' : ∀ {q : α.X.S}, q ∉ F.𝒟.union → ∀ x, q ∉ F.𝒟.disk x 1 := fun h x hx => h (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have hs : φ.symm 0 = p := by rw [← h0]; exact φ.left_inv h1
  have ht : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source h1
  have e0 : θ ((τ₀, 0), p) = p := a3.self_of_nhds rfl p (hoff' hpu)
  have t0 : Tendsto φ.symm (𝓝 0) (𝓝 p) := by have := φ.continuousAt_symm ht; rwa [ContinuousAt, hs] at this
  have t1 : Tendsto (fun q : (P × F.Param) × ℂ => (q.1, φ.symm q.2)) (𝓝 ((τ₀, 0), 0)) (𝓝 ((τ₀, 0), p)) :=
    (continuous_fst.tendsto _).prodMk_nhds (t0.comp (continuous_snd.tendsto ((τ₀, (0 : F.Param)), (0 : ℂ))))
  have tθ : Tendsto θ (𝓝 ((τ₀, 0), p)) (𝓝 p) := by
    have := (a1.self_of_nhds p (hoff' hpu)).1.continuousAt.tendsto
    rwa [e0] at this
  have b1 : ∀ᶠ q : (P × F.Param) × α.X.S in 𝓝 ((τ₀, 0), p), (∀ p, (∀ x, p ∉ F.𝒟.disk x 1) → ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (q.1, p) ∧
      p ∈ B.dom F.𝒟 S.r (S.b q.1) (q.1.1, S.v q.1) ∧ θ (q.1, p) ∈ F.𝒟.dom (F.c .exponential (S.o q.1)) ∧ F.𝒟.proj (F.c .exponential (S.o q.1)) (θ (q.1, p)) = S.map q.1 p ∧ (∀ x, θ (q.1, p) ∉ F.𝒟.disk x (1 / 2)) ∧
      Intertwines (F.𝔡.j (S.v q.1)) (F.𝔡.j q.1.2.2) (fun p => θ (q.1, p)) p) ∧ q.2 ∉ F.𝒟.union :=
    ((continuous_fst.tendsto ((τ₀, (0 : F.Param)), p)).eventually a1).and ((continuous_snd.tendsto ((τ₀, (0 : F.Param)), p)).eventually hoff)
  have c1 : ∀ᶠ q : (P × F.Param) × ℂ in 𝓝 ((τ₀, 0), 0), q.2 ∈ φ.target := (continuous_snd.tendsto ((τ₀, (0 : F.Param)), (0 : ℂ))).eventually (φ.open_target.mem_nhds ht)
  have c2 := t1.eventually b1
  have c3 := t1.eventually (tθ.eventually (φ.open_source.mem_nhds h1))
  have c4 : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), S.v y ∈ F.𝔡.V ∧ y.2.2 ∈ F.𝔡.V := by
    refine (S.mem.mono fun _ h => h.2).and ?_
    have : Tendsto (fun y : P × F.Param => y.2.2) (𝓝 (τ₀, 0)) (𝓝 0) := (continuous_snd.comp continuous_snd).tendsto _
    exact this.eventually (F.𝔡.isOpen_V.mem_nhds F.𝔡.zero_mem)
  have c5 := (continuous_fst.tendsto ((τ₀, (0 : F.Param)), (0 : ℂ))).eventually c4
  have hid : ∀ᶠ ζ in 𝓝 (0 : ℂ), φ (θ ((τ₀, 0), φ.symm ζ)) = ζ := by
    filter_upwards [φ.open_target.mem_nhds ht, t0.eventually hoff] with ζ d1 d2
    rw [a3.self_of_nhds rfl _ (hoff' d2)]; exact φ.right_inv d1
  refine ⟨fun q => φ (θ (q.1, φ.symm q.2)), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [c1, c2, c3] with q d1 d2 d3
    have e1 : ContMDiffAt 𝓘(ℝ, (P × F.Param) × ℂ) (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) ∞ (fun q : (P × F.Param) × ℂ => (q.1, φ.symm q.2)) q :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp q (hφ.smooth_symm _ d1) contDiff_snd.contMDiff.contMDiffAt)
    exact (ContMDiffAt.comp (g := φ) q (hφ.smooth _ d3) (ContMDiffAt.comp (g := θ) q (d2.1 _ (hoff' d2.2)).1 e1)).contDiffAt
  · filter_upwards [c1, c2, c3, c5, t1.eventually ((continuous_snd.tendsto ((τ₀, (0 : F.Param)), p)).eventually hj), t1.eventually (tθ.eventually hj)] with q d1 d2 d3 d4 d5 d6
    obtain ⟨T, e1, e2⟩ := (d2.1 _ (hoff' d2.2)).2.2.2.2.2
    refine (read_holo (σ := fun p => θ (q.1, p)) hφ hφ d1 e1.mdifferentiableAt d3 fun v => ?_).1
    rw [e1.mfderiv]
    have e3 := e2 v
    rw [d5 _ d4.1] at e3
    exact e3.trans (congrArg (fun A : E2 →L[ℝ] E2 => A _) (d6 _ d4.2))
  · have t2 : Tendsto (fun y : P × F.Param => (y, p)) (𝓝 (τ₀, 0)) (𝓝 ((τ₀, 0), p)) := (Continuous.prodMk_left p).tendsto _
    filter_upwards [t2.eventually b1, S.mark, t2.eventually (tθ.eventually hoff)] with y d1 d2 d3
    have e1 := (d1.1 _ (hoff' d1.2)).2.2
    have e2 : θ (y, p) = p := by
      rcases (proj_eq_iff e1.1 (mem_dom_of_not_mem fun x hx => hoff' hpu x hx)).1 (e1.2.1.trans (d2 p hp).2) with h | ⟨x, h⟩
      · exact h
      · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) d3
    change φ (θ (y, φ.symm 0)) = 0
    rw [hs, e2, h0]
  · rw [show deriv (fun ζ => φ (θ ((τ₀, 0), φ.symm ζ))) 0 = deriv (fun ζ : ℂ => ζ) 0 from Filter.EventuallyEq.deriv_eq hid, deriv_id'']
    exact one_ne_zero
  · filter_upwards [c2, c3] with q d2 d3
    have e1 : φ.symm (φ (θ (q.1, φ.symm q.2))) = θ (q.1, φ.symm q.2) := φ.left_inv d3
    exact (congrArg _ e1).trans (d2.1 _ (hoff' d2.2)).2.2.2.1

end Family

/-! ## 2. The coordinates at the free punctures -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-- **The coordinate at a free puncture before the gluing**, in the disc of the chart: it is `ζ exp E((τ, (a, v)), ζ)`. -/
theorem exists_endCoord (hO : ∀ c, IsOpen (OΛ c)) (y₀ : FreePunct X.B) :
    ∃ Ec : (Λ × (X.𝓕.T.F y₀.1.1).Param) × ℂ → ℂ, IsHolFam Ec (τ₀, 0) ∧ ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), IsCoord (fun ζ => ζ * Complex.exp (Ec (splitPar X.𝓕 y₀.1.1 z, ζ))) ∧
      ∀ (hp : z.2 ∈ X.O) (Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S), IsRaw S z hp Θr → ∀ e : (∀ ζ : (surf X z.2).S, DiscAt (surf X z.2) ζ), Reads X z.2 y₀.2 e (fun ζ => ζ * Complex.exp (Ec (splitPar X.𝓕 y₀.1.1 z, ζ))) →
        ∃ h : CoordAt (surf X z.2) (X.pr z.2 y₀.1), e (X.pr z.2 y₀.1) = DiscAt.mk h ∧ ∀ᶠ y in 𝓝 y₀.1, h.1 (Θr y) = rawMap Γf D (rawPar S z) (.inr y₀) (X.𝓕.𝔅.free y₀.1 y₀.2 y) := by
  obtain ⟨⟨c, x⟩, hx⟩ := y₀
  set φ := pieceChart c (X.𝓕.𝔅.free _ hx) with hφd
  have cφ : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → (⟨c, φ.symm w⟩ : (NodedSurface.sigma X.Y).S) = (X.𝓕.𝔅.free _ hx).symm w := fun hw => (pieceChart_free_symm X.𝓕.𝔅 hx hw).2
  have hxu : x ∉ (X.𝓕.T.F c).𝒟.union := X.𝓕.free_notMem_union hx ⟨0, mem_closedBall_self zero_le_one, free_symm_zero hx⟩
  have hv0 : (S c).v (τ₀, 0) = 0 := ((S c).ident.self_of_nhds rfl).2
  have hm0 : (τ₀, (0 : (X.𝓕.T.F c).𝔡.E)) ∈ OΛ c := by have := (S c).mem.self_of_nhds.1; rwa [hv0] at this
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_fixedRead_vary (S c) (mem_marks_markedPieces.2 (Or.inl (by rcases hx with h | h; exacts [Or.inl (Or.inl h), Or.inr h]))) hxu (pieceChart_isHolChart (X.𝓕.𝔅.free_hol _ hx))
    ((pieceChart_source c _ _).2 (X.𝓕.𝔅.free_hol _ hx).1) (X.𝓕.𝔅.free_hol _ hx).2.1 (X.𝓕.free_agrees_near hx)
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := f1.exists_inverse f2 f3
  -- the coordinate as a function of `(τ, (a, v))`
  have g1 : IsHolFam (fun q : (Λ × (X.𝓕.T.F c).𝔡.E) × ℂ => (Γf c x).G q) (τ₀, 0) :=
    ⟨(eventually_fst ((hO c).mem_nhds hm0)).mono fun q hq => (Γf c x).smooth q.1 hq q.2, (Γf c x).holo _ hm0⟩
  have hπ : ∀ᶠ y in 𝓝 (τ₀, (0 : (X.𝓕.T.F c).Param)), ContDiffAt ℝ ∞ (fun y : Λ × (X.𝓕.T.F c).Param => (y.1, (S c).v y)) y := (S c).smooth.mono fun y hy => contDiffAt_fst.prodMk (contDiffAt_snd.comp y hy)
  have hπ0 : ((τ₀, (0 : (X.𝓕.T.F c).Param)).1, (S c).v (τ₀, 0)) = (τ₀, 0) := Prod.ext rfl hv0
  have hκ0 : κ ((τ₀, 0), 0) = 0 := k2.self_of_nhds
  have g2 := g1.comp (π := fun y : Λ × (X.𝓕.T.F c).Param => (y.1, (S c).v y)) hπ0 hπ k1 hκ0
  have g3 : ∀ᶠ y in 𝓝 (τ₀, (0 : (X.𝓕.T.F c).Param)), (Γf c x).G ((y.1, (S c).v y), κ (y, 0)) = 0 := by
    filter_upwards [k2, (S c).mem] with y d1 d2
    rw [d1]; exact (Γf c x).zero _ d2.1
  have g4 : deriv (fun ζ => (Γf c x).G ((τ₀, (S c).v (τ₀, 0)), κ ((τ₀, 0), ζ))) 0 ≠ 0 := by
    have d1 : DifferentiableAt ℂ (fun ζ => (Γf c x).G ((τ₀, (S c).v (τ₀, 0)), ζ)) (κ ((τ₀, 0), 0)) := by
      rw [hκ0, hv0]; exact g1.holo.self_of_nhds
    have d2 : DifferentiableAt ℂ (fun ζ => κ ((τ₀, 0), ζ)) 0 := k1.holo.self_of_nhds
    have d3 := (d1.hasDerivAt.comp (0 : ℂ) d2.hasDerivAt).deriv
    refine fun h => ?_
    rw [show deriv (fun ζ => (Γf c x).G ((τ₀, (S c).v (τ₀, 0)), κ ((τ₀, 0), ζ))) 0 = _ from d3] at h
    rcases mul_eq_zero.1 h with h | h
    · rw [hκ0, hv0] at h; exact (Γf c x).deriv_ne hm0 h
    · exact k3 h
  obtain ⟨V, v1, v2⟩ := g2.exists_log g3 g4
  refine ⟨V, v1, ?_⟩
  have ts : Tendsto (splitPar (Λ := Λ) X.𝓕 c) (𝓝 (τ₀, X.center)) (𝓝 (τ₀, 0)) := tendsto_splitPar (𝓕 := X.𝓕) (τ₀ := τ₀) X.v₀ c
  have w1 : ∀ᶠ y in 𝓝 (τ₀, (0 : (X.𝓕.T.F c).Param)), IsCoord fun ζ => ζ * Complex.exp (V (y, ζ)) := by
    filter_upwards [v1.analyticAt] with y hy using isCoord_mul_exp (a := 1) one_ne_zero hy (Eventually.of_forall fun ζ => (one_mul _).symm)
  filter_upwards [ts.eventually w1, ts.eventually (eventually_slices v2), ts.eventually (eventually_slices f4), ts.eventually (eventually_slices k4), ts.eventually f2, ts.eventually (eventually_slices (f1.smooth.mono fun _ h => h.continuousAt))]
    with z d1 d2 d3 d4 d5 d6
  refine ⟨d1, fun hp Θr hΘ e he => ?_⟩
  obtain ⟨h, h1, h2⟩ := he
  refine ⟨h, h1, ?_⟩
  -- the point `y` near the puncture
  have t1 : Tendsto (X.𝓕.𝔅.free _ hx) (𝓝 (⟨c, x⟩ : (NodedSurface.sigma X.Y).S)) (𝓝 0) := tendsto_chart (X.𝓕.𝔅.free_hol _ hx)
  have t2 : Tendsto (fun ζ => f (splitPar X.𝓕 c z, ζ)) (𝓝 0) (𝓝 0) := by
    have := (d6.self_of_nhds.comp (f := fun ζ : ℂ => (splitPar X.𝓕 c z, ζ)) (Continuous.prodMk_right _).continuousAt).tendsto
    simp only [comp_def] at this
    rwa [d5] at this
  have t3 : Tendsto (fun y => (X.𝓕.𝔅.free _ hx).symm (f (splitPar X.𝓕 c z, X.𝓕.𝔅.free _ hx y))) (𝓝 (⟨c, x⟩ : (NodedSurface.sigma X.Y).S)) (𝓝 ⟨c, x⟩) := (tendsto_chart_symm (X.𝓕.𝔅.free_hol _ hx)).comp (t2.comp t1)
  filter_upwards [t3.eventually h2, eventually_left_inv (X.𝓕.𝔅.free_hol _ hx), t1.eventually (closedBall_mem_nhds (0 : ℂ) one_pos), (t2.comp t1).eventually (closedBall_mem_nhds (0 : ℂ) one_pos), t1.eventually d3, t1.eventually d4,
    (t2.comp t1).eventually d2, (t2.comp t1).eventually (eventually_right_inv hx)] with y e1 e2 e3 e4 e5 e6 e7 e8
  have e9 : RawTo S z y ((X.𝓕.𝔅.free _ hx).symm (f (splitPar X.𝓕 c z, X.𝓕.𝔅.free _ hx y))) :=
    ⟨c, φ.symm (X.𝓕.𝔅.free _ hx y), φ.symm (f (splitPar X.𝓕 c z, X.𝓕.𝔅.free _ hx y)), ((cφ e3).trans e2).symm, (cφ e4).symm, e5⟩
  rw [hΘ _ _ e9]
  refine e1.trans ?_
  simp only [comp_def] at e7 e8
  rw [e8, ← e7]
  change (Γf c x).G ((z.1, (S c).v (splitPar X.𝓕 c z)), κ (splitPar X.𝓕 c z, f (splitPar X.𝓕 c z, X.𝓕.𝔅.free _ hx y))) = _
  rw [e6]; rfl

end SFT.Perturbation
