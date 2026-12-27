import SFT.Perturbation.UniqueSurfacesForms
import SFT.Perturbation.DecompositionCoherent

/-!
# The coordinates of the discs in the family of a piece

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 4 (a).

Let `A` be a family at a piece, `X'` a chart at the same piece, and `C` the transition. The coordinates `ζ exp G'_{z'}(λ, ζ)` of the chart become `ζ exp G_z((λ, w), ζ)` in the discs of `A`, where `w` is the parameter of the coordinate change at the punctures. Both `λ` and `w` are free here;
the parameter `w = F₂(p)` of a member `p`, and the value `F₁(p)` of the function `l'` at the image `f(p)`, satisfy `LevelSmoothOn`.

* `FamChange.exists_pairForm_at`: one free puncture.
* **`FamChange.exists_pairForm`**: all free punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype CenterFam.freeFintype

variable {A : CenterFam δ} {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')} {m : ℕ}

/-- The germ of the coordinates with the parameters of the coordinate change in `ℝ^m₂`. -/
def pairGerm {V₂ : Type} {m₂ : ℕ} (e : (Fin m₂ → ℝ) → V₂) (W κ : V₂ × ℂ → ℂ) (G' : (Fin m → ℝ) × ℂ → ℂ) (q : ((Fin m → ℝ) × (Fin m₂ → ℝ)) × ℂ) : ℂ := normGerm W κ G' ((q.1.1, e q.1.2), q.2)

theorem isHolFam_pairGerm {V₂ : Type} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {W κ : V₂ × ℂ → ℂ} {G' : (Fin m → ℝ) × ℂ → ℂ} {l₀ : Fin m → ℝ} {t₀ : V₂} (hW : IsHolFam W t₀) (hκ : IsHolFam κ t₀) (hκ0 : κ (t₀, 0) = 0) (hG' : IsHolFam G' l₀) {m₂ : ℕ}
    (e : V₂ ≃L[ℝ] (Fin m₂ → ℝ)) : IsHolFam (pairGerm e.symm W κ G') (l₀, e t₀) := by
  have hG₀ : IsHolFam (normGerm W κ G') (l₀, t₀) := isHolFam_normGerm hW hκ hG' hκ0
  have hπ : ContDiff ℝ ∞ fun v : (Fin m → ℝ) × (Fin m₂ → ℝ) => (v.1, e.symm v.2) := contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)
  have h1 : (fun v : (Fin m → ℝ) × (Fin m₂ → ℝ) => (v.1, e.symm v.2)) (l₀, e t₀) = (l₀, t₀) := Prod.ext rfl (e.symm_apply_apply t₀)
  exact hG₀.comp_par (π := fun v : (Fin m → ℝ) × (Fin m₂ → ℝ) => (v.1, e.symm v.2)) h1 (Eventually.of_forall fun _ => hπ.contDiffAt)

theorem mul_exp_pairGerm {V₂ : Type} {W κ : V₂ × ℂ → ℂ} {G' : (Fin m → ℝ) × ℂ → ℂ} (hG0 : ∀ l, G' (l, 0) = 0) {m₂ : ℕ} (e : (Fin m₂ → ℝ) → V₂) {u : Fin m₂ → ℝ} {t : V₂} (hu : e u = t) {ζ : ℂ} (h : κ (t, ζ) = ζ * Complex.exp (W (t, ζ))) (l : Fin m → ℝ) (s : ℂ) :
    ζ * Complex.exp (pairGerm e W κ G' ((l, u), ζ) + s) = κ (t, ζ) * Complex.exp (G' (l, κ (t, ζ)) + s) := by
  subst hu
  have h1 := mul_exp_normGerm (G := G') (l := l) (s := s) h
  rw [hG0, sub_zero] at h1
  exact h1

/-- Coordinates on a vector space of finite dimension. -/
theorem exists_equivFun (V₂ : Type) [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] : ∃ m₂ : ℕ, Nonempty (V₂ ≃L[ℝ] (Fin m₂ → ℝ)) := ⟨_, ⟨(Module.finBasis ℝ V₂).equivFunL⟩⟩

set_option maxHeartbeats 800000 in
/-- **One free puncture**: near `z` the isomorphisms map `[y]` to the point with the coordinate `η`, and `ζ exp(G((l, w), ζ) + s) = η exp(G'(l, η) + s)` for the coordinate `ζ` of `y` and all `l`, `s`, if `w = F₂(p)`. -/
theorem FamChange.exists_pairForm_at (C : FamChange A X' hp' Φ₀) {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) {z' : (NodedSurface.sigma X'.Y).S} (hz' : z' ∈ X'.B.neg ∪ X'.B.pos) (h0 : Φ₀.φ.φ (A.pr A.center z) = X'.pr p₀' z')
    {G' : (Fin m → ℝ) × ℂ → ℂ} {l₀ : Fin m → ℝ} (hG' : IsHolFam G' l₀) (hG0 : ∀ l, G' (l, 0) = 0) :
    ∃ (m₂ : ℕ) (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (F₂ : A.Par → A.CoreMap → Fin m₂ → ℝ) (G : ((Fin m → ℝ) × (Fin m₂ → ℝ)) × ℂ → ℂ), A.Core K ∧ LevelSmoothOn K 𝒰 F₂ ∧
      (A.𝓕.famPar A.center, A.uOf A.center) ∈ 𝒰 ∧ IsHolFam G (l₀, F₂ (A.𝓕.famPar A.center) (A.uOf A.center)) ∧
      ∀ᶠ p in 𝓝 A.center, ∀ (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ → Ψ.φ.φ (A.pr p z) = X'.pr (C.f p) z' ∧
        ∀ᶠ y in 𝓝 z, ∃ η : ℂ, ‖η‖ < 1 ∧ Ψ.φ.φ (A.pr p y) = X'.pr (C.f p) ((X'.𝓕.𝔅.free z' hz').symm η) ∧
          ∀ (l : Fin m → ℝ) (s : ℂ), A.𝓕.𝔅.free z hz y * Complex.exp (G ((l, F₂ (A.𝓕.famPar p) (A.uOf p)), A.𝓕.𝔅.free z hz y) + s) = η * Complex.exp (G' (l, η) + s) := by
  obtain ⟨c, κ, k1, k2, k3, k4⟩ := C.exists_read hz hz' h0
  obtain ⟨W, hW, hκW⟩ := k1.exists_log k2 k3
  obtain ⟨K₂, 𝒰₂, F₂, b1, b2, b3⟩ := C.exists_theta c
  obtain ⟨n1, n2⟩ := b3.self_of_nhds
  obtain ⟨m₂, ⟨e⟩⟩ := exists_equivFun (C.D.WSp c)
  have g1 := isHolFam_pairGerm hW k1 k2.self_of_nhds hG' e
  rw [n2] at g1
  have ht : Tendsto (fun p => C.M.theta p c) (𝓝 A.center) (𝓝 (C.M.theta A.center c)) := by
    have := ((contDiff_wB (D := C.D) (K' := X'.K) c).continuous.tendsto C.b₀).comp C.tendsto_parAt
    rw [← C.parAt_center] at this; exact this
  refine ⟨m₂, K₂, 𝒰₂, fun b u => e (F₂ b u), _, b1, b2.clm_comp e.toContinuousLinearMap, n1, g1, ?_⟩
  filter_upwards [k4, b3, ht.eventually (eventually_slices hκW)] with p e1 e3 e6 hp hq Ψ hΨ
  obtain ⟨i1, i2⟩ := e1 hp
  have i2 := i2 hq Ψ hΨ
  constructor
  · have := i2.self_of_nhds
    have q : κ (C.M.theta p c, 0) = 0 := i1.2.1
    rwa [CenterFam.free_symm_zero, q, SFT.Perturbation.free_symm_zero] at this
  have t1 := tendsto_chart (A.𝓕.𝔅.free_hol z hz)
  have t2 := i1.tendsto.comp t1
  filter_upwards [t1.eventually i2, eventually_left_inv (A.𝓕.𝔅.free_hol z hz), t2.eventually (ball_mem_nhds (0 : ℂ) one_pos), t1.eventually e6] with y r1 r2 r3 r5
  rw [r2] at r1
  refine ⟨_, mem_ball_zero_iff.1 r3, r1, fun l s => ?_⟩
  rw [← e3.2]
  exact mul_exp_pairGerm hG0 e.symm (e.symm_apply_apply _) r5 l s

set_option maxHeartbeats 800000 in
/-- **The coordinates `ζ exp(G_z((l, w), ζ) + σ)` of the family correspond to `ζ exp(G'_{z'}(l, ζ) + σ)` of the chart**, for all `l`, if `w = F₂(p)` is the parameter of the coordinate change of the member `p`; and `F₁(p) = l'(f(p))`. -/
theorem FamChange.exists_pairForm (C : FamChange A X' hp' Φ₀) {K' : Set (NodedSurface.sigma X'.Y).S} {𝒰' : Set (ParOf X' × CoreMap X')} {l' : ParOf X' → CoreMap X' → Fin m → ℝ} {G' : (NodedSurface.sigma X'.Y).S → (Fin m → ℝ) × ℂ → ℂ}
    (hK' : Core X' K') (hv' : Visible X' K' p₀') (hl' : LevelSmoothOn K' 𝒰' l') (hm' : (X'.𝓕.famPar p₀', uOf p₀') ∈ 𝒰') (hG' : ∀ z ∈ X'.B.neg ∪ X'.B.pos, IsHolFam (G' z) (l' (X'.𝓕.famPar p₀') (uOf p₀'))) (hG0 : ∀ z l, G' z (l, 0) = 0) :
    ∃ (m₂ : ℕ) (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (F₁ : A.Par → A.CoreMap → Fin m → ℝ) (F₂ : A.Par → A.CoreMap → Fin m₂ → ℝ) (G : (NodedSurface.sigma A.Y).S → ((Fin m → ℝ) × (Fin m₂ → ℝ)) × ℂ → ℂ),
      A.Core K ∧ LevelSmoothOn K 𝒰 F₁ ∧ LevelSmoothOn K 𝒰 F₂ ∧ (A.𝓕.famPar A.center, A.uOf A.center) ∈ 𝒰 ∧ F₁ (A.𝓕.famPar A.center) (A.uOf A.center) = l' (X'.𝓕.famPar p₀') (uOf p₀') ∧
      (∀ z ∈ A.B.neg ∪ A.B.pos, IsHolFam (G z) (l' (X'.𝓕.famPar p₀') (uOf p₀'), F₂ (A.𝓕.famPar A.center) (A.uOf A.center))) ∧
      ∀ᶠ p in 𝓝 A.center, ∀ (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ → F₁ (A.𝓕.famPar p) (A.uOf p) = l' (X'.𝓕.famPar (C.f p)) (uOf (C.f p)) ∧
        ∀ (l : Fin m → ℝ) (σ : ℝ), ∀ z ∈ A.B.neg ∪ A.B.pos, A.readDiscs (fun z q => G z q + σ) (l, F₂ (A.𝓕.famPar p) (A.uOf p)) p (A.pr p z) ⊆ pullDiscs Ψ (formDiscs X' G' l σ (C.f p) hq) (A.pr p z) := by
  classical
  obtain ⟨K₁, 𝒰₁, F₁, a1, a2, a3⟩ := C.exists_pull hK' hv' hl' hm'
  obtain ⟨m1, -, m2⟩ := a3.self_of_nhds A.center_mem
  rw [C.f_center] at m2
  choose z' hz' h0 using fun i : (A.B.neg ∪ A.B.pos : Set (NodedSurface.sigma A.Y).S) => CenterFam.exists_punct Φ₀ i.2
  choose m₂ K 𝒰 F₂ G b1 b2 b3 b4 b5 using fun i : (A.B.neg ∪ A.B.pos : Set (NodedSurface.sigma A.Y).S) => C.exists_pairForm_at i.2 (hz' i) (h0 i) (hG' _ (hz' i)) (hG0 _)
  have h1 : ∀ i, LevelSmoothOn (K₁ ∪ ⋃ i, K i) (𝒰 i) (F₂ i) := fun i => (b2 i).superset ((subset_iUnion K i).trans subset_union_right)
  have h1' : LevelSmoothOn (K₁ ∪ ⋃ i, K i) 𝒰₁ F₁ := a2.superset subset_union_left
  have h2 : IsDom (K₁ ∪ ⋃ i, K i) {q | ∀ i, q ∈ 𝒰 i} := IsDom.forall fun i => (h1 i).dom
  have h3 : IsDom (K₁ ∪ ⋃ i, K i) (𝒰₁ ∩ {q | ∀ i, q ∈ 𝒰 i}) := h1'.dom.inter h2
  have h4 : LevelSmoothOn (K₁ ∪ ⋃ i, K i) (𝒰₁ ∩ {q | ∀ i, q ∈ 𝒰 i}) fun (b : A.Par) (u : A.CoreMap) (i) => F₂ i b u := LevelSmoothOn.pi h3 fun i => (h1 i).mono h3 fun q hq => hq.2 i
  obtain ⟨m₃, ⟨e⟩⟩ := exists_equivFun (∀ i, Fin (m₂ i) → ℝ)
  refine ⟨_, K₁ ∪ ⋃ i, K i, 𝒰₁ ∩ {q | ∀ i, q ∈ 𝒰 i}, F₁, fun b u => e fun i => F₂ i b u, fun z q => if hz : z ∈ A.B.neg ∪ A.B.pos then G ⟨z, hz⟩ ((q.1.1, e.symm q.1.2 ⟨z, hz⟩), q.2) else 0,
    a1.union ⟨isCompact_iUnion fun i => (b1 i).1, fun x hx => let ⟨i, hi⟩ := mem_iUnion.1 hx; (b1 i).2 x hi⟩, h1'.mono h3 inter_subset_left, h4.clm_comp e.toContinuousLinearMap, ⟨m1, b3⟩, m2.symm, fun z hz => ?_, ?_⟩
  · simp only [dif_pos hz]
    have hπ : ContDiff ℝ ∞ fun v : (Fin m → ℝ) × (Fin m₃ → ℝ) => (v.1, e.symm v.2 ⟨z, hz⟩) := contDiff_fst.prodMk (((contDiff_pi.1 contDiff_id) _).comp (e.symm.contDiff.comp contDiff_snd))
    exact (b4 ⟨z, hz⟩).comp_par (π := fun v : (Fin m → ℝ) × (Fin m₃ → ℝ) => (v.1, e.symm v.2 ⟨z, hz⟩)) (by rw [e.symm_apply_apply]) (Eventually.of_forall fun _ => hπ.contDiffAt)
  filter_upwards [a3, eventually_all.2 b5] with p c1 c2 hp hq Ψ hΨ
  refine ⟨(c1 hp).2.2.symm, fun l σ z hz h hh => ?_⟩
  obtain ⟨c3, c4⟩ := c2 ⟨z, hz⟩ hp hq Ψ hΨ
  have c5 := hh z hz rfl
  simp only [dif_pos hz, e.symm_apply_apply] at c5
  obtain ⟨χ, d1, -, d3, d4⟩ := exists_bigDiscChart (C.f p) (hz' ⟨z, hz⟩)
  -- the formula on the member of the family
  have c6 : ∀ᶠ x in 𝓝 (A.pr p z), h.1 x = (Real.exp σ : ℝ) * (χ (Ψ.φ.φ x) * Complex.exp (G' (z' ⟨z, hz⟩) (l, χ (Ψ.φ.φ x)))) := by
    refine CenterFam.eventually_pr (P := fun x => h.1 x = (Real.exp σ : ℝ) * (χ (Ψ.φ.φ x) * Complex.exp (G' (z' ⟨z, hz⟩) (l, χ (Ψ.φ.φ x))))) hz ?_
    filter_upwards [c4, c5] with y ⟨η, f1, f2, f3⟩ f4
    have f5 : χ (Ψ.φ.φ (A.pr p y)) = η := by
      rw [f2]
      have hη := mem_closedBall_zero_iff.2 f1.le
      have f6 := (X'.𝓕.𝔅.free (z' ⟨z, hz⟩) (hz' ⟨z, hz⟩)).right_inv (X'.𝓕.𝔅.free_target _ (hz' ⟨z, hz⟩) hη)
      refine (d4 _ ((X'.𝓕.𝔅.free _ (hz' ⟨z, hz⟩)).map_target (X'.𝓕.𝔅.free_target _ (hz' ⟨z, hz⟩) hη)) (by rw [f6]; exact f1)).trans f6
    rw [f4, f5]
    refine (f3 l σ).trans ?_
    rw [Complex.exp_add, Complex.ofReal_exp]; ring
  obtain ⟨φ, hφ, he⟩ := h.2
  obtain ⟨φ', g1, g2, -, -⟩ := hφ.push_iso Ψ.φ
  refine ⟨CoordAt.ofChart g1, ?_, he.mono fun y hy => hy.trans (g2 y).symm⟩
  rintro z'' hz'' e1
  obtain rfl : z'' = z' ⟨z, hz⟩ := MultiDisks.injOn_core _ (free_mem_core hz'' _) (free_mem_core (hz' ⟨z, hz⟩) _) (e1.trans c3)
  refine ⟨1, norm_one, ?_⟩
  have hh' := X'.𝓕.𝔅.free_hol _ hz''
  have hpr : Tendsto (X'.pr (C.f p)) (𝓝 (z' ⟨z, hz⟩)) (𝓝 (X'.pr (C.f p) (z' ⟨z, hz⟩))) := MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz'' _))
  have t0 : Ψ.φ.symm.φ (X'.pr (C.f p) (z' ⟨z, hz⟩)) = A.pr p z := (congrArg Ψ.φ.symm.φ c3).symm.trans (Ψ.φ.symm_φ_apply _)
  have t : Tendsto (fun y => Ψ.φ.symm.φ (X'.pr (C.f p) y)) (𝓝 (z' ⟨z, hz⟩)) (𝓝 (A.pr p z)) := by
    have := (Ψ.φ.symm.φ.continuous.tendsto _).comp hpr
    rw [t0] at this; exact this
  filter_upwards [t.eventually (c6.and he), (X'.𝓕.𝔅.free _ hz'').open_source.mem_nhds hh'.1, (tendsto_chart hh').eventually (ball_mem_nhds (0 : ℂ) one_pos)] with y ⟨r1, r2⟩ r3 r4
  have r5 : Ψ.φ.φ (Ψ.φ.symm.φ (X'.pr (C.f p) y)) = X'.pr (C.f p) y := Ψ.φ.φ_symm_apply _
  have r6 : φ' (X'.pr (C.f p) y) = h.1 (Ψ.φ.symm.φ (X'.pr (C.f p) y)) := ((congrArg φ' r5).symm.trans (g2 _)).trans r2.symm
  rw [r5] at r1
  have r7 : χ (X'.pr (C.f p) y) = X'.𝓕.𝔅.free _ hz'' y := d4 y r3 (mem_ball_zero_iff.1 r4)
  rw [r7] at r1
  exact (r6.trans r1).trans (by rw [one_mul])

end SFT.Perturbation
