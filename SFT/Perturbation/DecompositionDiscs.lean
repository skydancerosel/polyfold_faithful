import SFT.Perturbation.Decomposition

/-!
# The coordinates of a field of discs in the parameters of a family

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13–16 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179.

The straightening of a piece of a building refers to coordinates with a normalized leading coefficient (`normDiscs`).  For a field of discs of local form these coordinates are, in the parameters of a family
with a centre, `ζ exp G_z(λ, ζ)`, where `λ` satisfies `LevelSmoothOn`; they correspond to the coordinates in the chart under the isomorphisms over the transition.

* `CenterFam.readDiscs`: the coordinates which are given by functions `G_z(λ, ζ)` in the discs of the family.
* `exists_mem_normDiscs`: normalized coordinates of the scale `σ` exist.
* **`FamChange.exists_normForm`**: the statement above.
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

attribute [local instance] marksFintype

/-- **The coordinates `ζ exp G_z(λ, ζ)`** in the discs of the family, at the free punctures `[z]` of the member `p`. -/
def CenterFam.readDiscs (A : CenterFam δ) {Λ : Type} (G : (NodedSurface.sigma A.Y).S → Λ × ℂ → ℂ) (lam : Λ) (p : A.Sp 0) (x : (A.surf p).S) : Set (CoordAt (A.surf p) x) :=
  {h | ∀ z (hz : z ∈ A.B.neg ∪ A.B.pos), A.pr p z = x → ∀ᶠ y in 𝓝 z, h.1 (A.pr p y) = A.𝓕.𝔅.free z hz y * Complex.exp (G z (lam, A.𝓕.𝔅.free z hz y))}

theorem free_ne_zero {X : ChartData δ} {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) : ∀ᶠ y in 𝓝[≠] z, X.𝓕.𝔅.free z hz y ≠ 0 := by
  have hh := X.𝓕.𝔅.free_hol z hz
  filter_upwards [nhdsWithin_le_nhds (eventually_left_inv hh), self_mem_nhdsWithin] with y a b h
  rw [h, free_symm_zero] at a
  exact b a.symm

/-- **Normalized coordinates exist**: if the class `d` is given by `ζ exp g(ζ)` in the disc of the chart, then `ζ exp(g(ζ) - g(0) + σ)` belongs to a normalized coordinate of the scale `σ`. -/
theorem exists_mem_normDiscs {X : ChartData δ} {d : DiscFam δ} {p : X.Sp 0} (hp : p ∈ X.O) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (h : Reads X p hz (d (X.glued p hp)) fun ζ => ζ * Complex.exp (g ζ)) (σ : ℝ) :
    ∃ h' ∈ normDiscs X d σ p hp (X.pr p z), ∀ᶠ y in 𝓝 z, h'.1 (X.pr p y) = X.𝓕.𝔅.free z hz y * Complex.exp (g (X.𝓕.𝔅.free z hz y) - g 0 + σ) := by
  have h1 : IsCoord fun ζ => ζ * Complex.exp (g ζ - g 0 + σ) := by
    have a : AnalyticAt ℂ (fun ζ => ζ * Complex.exp (g ζ - g 0 + σ)) 0 := analyticAt_id.mul ((hg.sub analyticAt_const).add analyticAt_const).cexp
    refine ⟨a, zero_mul _, ?_⟩
    have b := (hasDerivAt_id (0 : ℂ)).mul (((hg.differentiableAt.hasDerivAt.sub_const (g 0)).add_const (σ : ℂ)).cexp)
    have c : deriv (fun ζ => ζ * Complex.exp (g ζ - g 0 + σ)) 0 = _ := b.deriv
    rw [c]; simp
  have h2 : SameDisc (fun ζ => ζ * Complex.exp (g ζ)) fun ζ => ζ * Complex.exp (g ζ - g 0 + σ) :=
    ⟨Complex.exp (g 0 - σ), Complex.exp_ne_zero _, Eventually.of_forall fun ζ => by
      change ζ * Complex.exp (g ζ) = Complex.exp (g 0 - σ) * (ζ * Complex.exp (g ζ - g 0 + σ))
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring⟩
  obtain ⟨h', e1, e2⟩ := h.congr h1 h2
  refine ⟨h', ⟨e1, fun z₂ hz₂ he => ?_⟩, e2⟩
  obtain rfl : z₂ = z := MultiDisks.injOn_core _ (free_mem_core hz₂ p) (free_mem_core hz p) he
  have t1 : Tendsto (fun y => ‖Complex.exp (g (X.𝓕.𝔅.free z₂ hz₂ y) - g 0 + σ)‖) (𝓝[≠] z₂) (𝓝 (Real.exp σ)) := by
    have b : ContinuousAt (fun ζ => ‖Complex.exp (g ζ - g 0 + σ)‖) 0 := ((hg.continuousAt.sub continuousAt_const).add continuousAt_const).cexp.norm
    have b1 : Tendsto (fun ζ => ‖Complex.exp (g ζ - g 0 + σ)‖) (𝓝 0) (𝓝 (Real.exp σ)) := by
      have := b.tendsto; simpa [Complex.norm_exp] using this
    exact b1.comp ((tendsto_chart (X.𝓕.𝔅.free_hol z₂ hz₂)).mono_left nhdsWithin_le_nhds)
  refine t1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds e2, free_ne_zero hz₂] with y a b
  rw [a, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 b)]

/-- The logarithm of `κ(w, ζ) exp(G(l, κ(w, ζ)) - G(l, 0)) / ζ`, if `κ = ζ exp W`. -/
def normGerm {V₁ V₂ : Type} (W κ : V₂ × ℂ → ℂ) (G : V₁ × ℂ → ℂ) (q : (V₁ × V₂) × ℂ) : ℂ := W (q.1.2, q.2) + (G (q.1.1, κ (q.1.2, q.2)) - G (q.1.1, 0))

theorem isHolFam_normGerm {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {W κ : V₂ × ℂ → ℂ} {G : V₁ × ℂ → ℂ} {x₀ : V₁ × V₂}
    (w1 : IsHolFam W x₀.2) (w2 : IsHolFam κ x₀.2) (w3 : IsHolFam G x₀.1) (w4 : κ (x₀.2, 0) = 0) : IsHolFam (normGerm W κ G) x₀ :=
  (w1.comp_par (π := Prod.snd) rfl (Eventually.of_forall fun _ => contDiffAt_snd)).add
    ((IsHolFam.comp (π := Prod.fst) rfl w3 (Eventually.of_forall fun _ => contDiffAt_fst) (w2.comp_par (π := Prod.snd) rfl (Eventually.of_forall fun _ => contDiffAt_snd)) w4).sub
      ((IsHolFam.of_par w3.at_zero).comp_par (π := Prod.fst) rfl (Eventually.of_forall fun _ => contDiffAt_fst)))

theorem mul_exp_normGerm {V₁ V₂ : Type} {W κ : V₂ × ℂ → ℂ} {G : V₁ × ℂ → ℂ} {l : V₁} {w : V₂} {ζ s : ℂ} (h : κ (w, ζ) = ζ * Complex.exp (W (w, ζ))) :
    ζ * Complex.exp (normGerm W κ G ((l, w), ζ) + s) = κ (w, ζ) * Complex.exp (G (l, κ (w, ζ)) - G (l, 0) + s) := by
  rw [normGerm, add_assoc, Complex.exp_add, ← mul_assoc, ← h]

variable {A : CenterFam δ} {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')}

set_option maxHeartbeats 800000 in
/-- **The normalized coordinates of a field of discs in the parameters of the family**, at one free puncture. -/
theorem FamChange.exists_normForm_at (C : FamChange A X' hp' Φ₀) {d : DiscFam δ} (h : ∀ z' (hz' : z' ∈ X'.B.neg ∪ X'.B.pos), HasDiscForm X' p₀' hz' d)
    {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) :
    ∃ (m : ℕ) (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (l : A.Par → A.CoreMap → (Fin m → ℝ)) (G : (Fin m → ℝ) × ℂ → ℂ), A.Core K ∧ LevelSmoothOn K 𝒰 l ∧
      (A.𝓕.famPar A.center, A.uOf A.center) ∈ 𝒰 ∧ IsHolFam G (l (A.𝓕.famPar A.center) (A.uOf A.center)) ∧
      ∀ᶠ p in 𝓝 A.center, ∀ (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ →
        ∀ σ : ℝ, ∃ h' ∈ normDiscs X' d σ (C.f p) hq (Ψ.φ.φ (A.pr p z)), ∀ᶠ y in 𝓝 z, h'.1 (Ψ.φ.φ (A.pr p y)) = A.𝓕.𝔅.free z hz y * Complex.exp (G (l (A.𝓕.famPar p) (A.uOf p), A.𝓕.𝔅.free z hz y) + σ) := by
  obtain ⟨z', hz', h0⟩ := CenterFam.exists_punct Φ₀ hz
  obtain ⟨m, K', 𝒰', l', G', hK', hv', hl', hm', hG', hr⟩ := h z' hz'
  obtain ⟨c, κ, k1, k2, k3, k4⟩ := C.exists_read hz hz' h0
  obtain ⟨W, hW, hκW⟩ := k1.exists_log k2 k3
  obtain ⟨K₁, 𝒰₁, F₁, a1, a2, a3⟩ := C.exists_pull hK' hv' hl' hm'
  obtain ⟨K₂, 𝒰₂, F₂, b1, b2, b3⟩ := C.exists_theta c
  have hdom : IsDom (K₁ ∪ K₂) (𝒰₁ ∩ 𝒰₂) := (a2.superset subset_union_left).dom.inter (b2.superset subset_union_right).dom
  have hl : LevelSmoothOn (K₁ ∪ K₂) (𝒰₁ ∩ 𝒰₂) fun (b : A.Par) (u : A.CoreMap) => (F₁ b u, F₂ b u) :=
    ((a2.superset subset_union_left).mono hdom inter_subset_left).prodMk ((b2.superset subset_union_right).mono hdom inter_subset_right)
  obtain ⟨m1, -, m2⟩ := a3.self_of_nhds A.center_mem
  obtain ⟨n1, n2⟩ := b3.self_of_nhds
  rw [C.f_center] at m2
  set x₀ : (Fin m → ℝ) × C.D.WSp c := (F₁ (A.𝓕.famPar A.center) (A.uOf A.center), F₂ (A.𝓕.famPar A.center) (A.uOf A.center)) with hx₀
  have w1 : IsHolFam W x₀.2 := by rw [hx₀, ← n2]; exact hW
  have w2 : IsHolFam κ x₀.2 := by rw [hx₀, ← n2]; exact k1
  have w3 : IsHolFam G' x₀.1 := by rw [hx₀, ← m2]; exact hG'
  have w4 : κ (x₀.2, 0) = 0 := by rw [hx₀, ← n2]; exact k2.self_of_nhds
  have hG₀ : IsHolFam (normGerm W κ G') x₀ := isHolFam_normGerm w1 w2 w3 w4
  have ht : Tendsto (fun p => C.M.theta p c) (𝓝 A.center) (𝓝 (C.M.theta A.center c)) := by
    have := ((contDiff_wB (D := C.D) (K' := X'.K) c).continuous.tendsto C.b₀).comp C.tendsto_parAt
    rw [← C.parAt_center] at this; exact this
  have hl'' : ∀ᶠ p in 𝓝 A.center, p ∈ A.O → AnalyticAt ℂ (fun ζ => G' (l' (X'.𝓕.famPar (C.f p)) (SFT.Perturbation.uOf (C.f p)), ζ)) 0 := by
    have q1 : ContinuousAt (fun p : A.Sp 0 => F₁ (A.𝓕.famPar p) (A.uOf p)) A.center := (a2.contDiffAt le_rfl (A.isFam_uOf a1) m1).continuousAt
    filter_upwards [q1.eventually (show ∀ᶠ w in 𝓝 (F₁ (A.𝓕.famPar A.center) (A.uOf A.center)), _ from w3.analyticAt), a3] with p r1 r2 hp
    rw [(r2 hp).2.2]; exact r1
  let e : ((Fin m → ℝ) × C.D.WSp c) ≃L[ℝ] (Fin (Module.finrank ℝ ((Fin m → ℝ) × C.D.WSp c)) → ℝ) := (Module.finBasis ℝ ((Fin m → ℝ) × C.D.WSp c)).equivFunL
  refine ⟨_, K₁ ∪ K₂, 𝒰₁ ∩ 𝒰₂, fun b u => e (F₁ b u, F₂ b u), fun q => normGerm W κ G' (e.symm q.1, q.2), a1.union b1, hl.clm_comp e.toContinuousLinearMap, ⟨m1, n1⟩,
    hG₀.comp_par (π := e.symm) (e.symm_apply_apply _) (Eventually.of_forall fun _ => e.symm.contDiff.contDiffAt), ?_⟩
  filter_upwards [k4, a3, b3, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hr), ht.eventually (eventually_slices hκW), hl''] with p e1 e2 e3 e5 e6 e7 hp hq Ψ hΨ σ
  obtain ⟨i1, i2⟩ := e1 hp
  have i2 := i2 hq Ψ hΨ
  obtain ⟨h', j1, j2⟩ := exists_mem_normDiscs hq hz' (e7 hp) (e5 hp hq) σ
  have hpt : Ψ.φ.φ (A.pr p z) = X'.pr (C.f p) z' := by
    have := i2.self_of_nhds
    have q : κ (C.M.theta p c, 0) = 0 := i1.2.1
    rwa [CenterFam.free_symm_zero, q, SFT.Perturbation.free_symm_zero] at this
  obtain ⟨h₁, j3, j4⟩ : ∃ h₁ ∈ normDiscs X' d σ (C.f p) hq (Ψ.φ.φ (A.pr p z)), h₁.1 = h'.1 := by rw [hpt]; exact ⟨h', j1, rfl⟩
  refine ⟨h₁, j3, ?_⟩
  have t1 := tendsto_chart (A.𝓕.𝔅.free_hol z hz)
  have t2 := i1.tendsto.comp t1
  filter_upwards [t1.eventually i2, eventually_left_inv (A.𝓕.𝔅.free_hol z hz), t2.eventually ((tendsto_chart_symm (X'.𝓕.𝔅.free_hol z' hz')).eventually j2),
    t2.eventually (SFT.Perturbation.eventually_right_inv hz'), t1.eventually e6] with y r1 r2 r3 r4 r5
  rw [j4]
  rw [r2] at r1
  rw [r1]
  refine r3.trans ?_
  change X'.𝓕.𝔅.free z' hz' ((X'.𝓕.𝔅.free z' hz').symm (κ (C.M.theta p c, A.𝓕.𝔅.free z hz y))) = _ at r4
  simp only [comp_apply] at r3 ⊢
  rw [r4, e.symm_apply_apply, ← (e2 hp).2.2, ← e3.2]
  exact (mul_exp_normGerm r5).symm

/-- The free punctures of the building at the centre are a finite set. -/
@[instance_reducible] def CenterFam.freeFintype (A : CenterFam δ) : Fintype (A.B.neg ∪ A.B.pos : Set (NodedSurface.sigma A.Y).S) := (A.hB.finite_neg.union A.hB.finite_pos).fintype

attribute [local instance] CenterFam.freeFintype

/-- A property of the points `[y]`, `y` near `z`, holds near `[z]`. -/
theorem CenterFam.eventually_pr {p : A.Sp 0} {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) {P : (A.surf p).S → Prop} (h : ∀ᶠ y in 𝓝 z, P (A.pr p y)) : ∀ᶠ x in 𝓝 (A.pr p z), P x := by
  obtain ⟨φ, h1, h2, -⟩ := CenterFam.exists_discChart (A := A) p hz
  filter_upwards [(tendsto_chart h1).eventually ((tendsto_chart_symm (A.𝓕.𝔅.free_hol z hz)).eventually h), eventually_left_inv h1] with x a b
  rwa [← h2, b] at a

/-- **The normalized coordinates of a field of discs in the parameters of the family.**  Let `d` be of the local form near `p₀'` in the chart `X'`.  Then there are `λ = l((ã, v), ũ)`, which satisfies
`LevelSmoothOn`, and `G_z`, smooth and holomorphic in `ζ`, such that the coordinates `ζ exp(G_z(λ(p), ζ) + σ)` correspond to normalized coordinates of the class `d` and the scale `σ` under the isomorphisms `Ψ(p) → Ψ'(f(p))`. -/
theorem FamChange.exists_normForm (C : FamChange A X' hp' Φ₀) {d : DiscFam δ} (h : ∀ z' (hz' : z' ∈ X'.B.neg ∪ X'.B.pos), HasDiscForm X' p₀' hz' d) :
    ∃ (m : (A.B.neg ∪ A.B.pos : Set (NodedSurface.sigma A.Y).S) → ℕ) (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (l : A.Par → A.CoreMap → ∀ i, Fin (m i) → ℝ)
      (G : (NodedSurface.sigma A.Y).S → (∀ i, Fin (m i) → ℝ) × ℂ → ℂ), A.Core K ∧ LevelSmoothOn K 𝒰 l ∧ (A.𝓕.famPar A.center, A.uOf A.center) ∈ 𝒰 ∧
      (∀ z ∈ A.B.neg ∪ A.B.pos, IsHolFam (G z) (l (A.𝓕.famPar A.center) (A.uOf A.center))) ∧
      ∀ᶠ p in 𝓝 A.center, ∀ (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ → ∀ σ : ℝ, ∀ z ∈ A.B.neg ∪ A.B.pos,
        A.readDiscs (fun z q => G z q + σ) (l (A.𝓕.famPar p) (A.uOf p)) p (A.pr p z) ⊆ pullDiscs Ψ (normDiscs X' d σ (C.f p) hq) (A.pr p z) := by
  classical
  choose m K 𝒰 l G a1 a2 a3 a4 a5 using fun i : (A.B.neg ∪ A.B.pos : Set (NodedSurface.sigma A.Y).S) => C.exists_normForm_at h i.2
  have h1 : ∀ i, LevelSmoothOn (⋃ i, K i) (𝒰 i) (l i) := fun i => (a2 i).superset (subset_iUnion K i)
  have h2 : IsDom (⋃ i, K i) {q | ∀ i, q ∈ 𝒰 i} := IsDom.forall fun i => (h1 i).dom
  refine ⟨m, ⋃ i, K i, _, fun b u i => l i b u, fun z q => if hz : z ∈ A.B.neg ∪ A.B.pos then G ⟨z, hz⟩ (q.1 ⟨z, hz⟩, q.2) else 0, ⟨isCompact_iUnion fun i => (a1 i).1, fun x hx => ?_⟩,
    LevelSmoothOn.pi h2 fun i => (h1 i).mono h2 fun q hq => hq i, a3, fun z hz => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact (a1 i).2 x hi
  · simp only [dif_pos hz]
    exact (a4 ⟨z, hz⟩).comp_par (π := fun w : (∀ i, Fin (m i) → ℝ) => w ⟨z, hz⟩) rfl (Eventually.of_forall fun w => ((contDiff_pi.1 contDiff_id) (⟨z, hz⟩ : (A.B.neg ∪ A.B.pos : Set (NodedSurface.sigma A.Y).S))).contDiffAt)
  · filter_upwards [eventually_all.2 a5] with p a hp hq Ψ hΨ σ z hz h₀ hh
    obtain ⟨h', b1, b2⟩ := a ⟨z, hz⟩ hp hq Ψ hΨ σ
    refine ⟨h', b1, CenterFam.eventually_pr (P := fun x => h₀.1 x = h'.1 (Ψ.φ.φ x)) hz ?_⟩
    filter_upwards [hh z hz rfl, b2] with y c1 c2
    rw [c1, c2]
    simp only [dif_pos hz]

end SFT.Perturbation
