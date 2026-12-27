import SFT.Orientation.VariationsNeckFamily
import SFT.Orientation.VariationsAnchors
import SFT.Orientation.BreakCylinder

/-!
# The variations which come from the points on the trivial cylinders, for short necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `z_e` be points on components of the closed surface `S` which are spheres, such that on the component of `z_e` there are at most two further points `a_e, b_e` of `Z`.

* **`exists_cylinder_fields`**: for every choice of vectors `t_e` at `z_e` there is a holomorphic field `τ_t` with these values, which is `0` at the other points of `Z` and on the components without a point `z_e`. It is bounded by `M |t|`.
* **`exists_short_bound`**: a field `U` on a glued surface with `∂̄U` in the variations, which is `0` at the points of `Z` other than `z_e`, is bounded by `C ε |U(z)|` at given points off the components of the `z_e`.
* **`IsAnchorMap.injective_of_small`**: so `1 + t S`, `S` the compensation of the values at the anchors, is injective if the values at the anchors are at most half of the values at the points `z_q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily SFT.Orientation

noncomputable section

namespace SFT

/-! ## 1. The fields on the cylinders -/

/-- **The holomorphic fields on the components of the points `z_e`.** -/
theorem exists_cylinder_fields {X : NodalSurface 0} {Z : Set X.S} (𝒜 : DiscAtlas X.j Z) {C : Type} [Finite C] {z : C → X.S} (hz : Injective z) (hZ : ∀ e, z e ∈ Z)
    (hcyl : ∀ e, SimplyConnectedSpace (connectedComponent (z e)) ∧ ∃ a b, a ≠ b ∧ z e ≠ a ∧ z e ≠ b ∧ a ∈ connectedComponent (z e) ∧ b ∈ connectedComponent (z e) ∧ Z ∩ connectedComponent (z e) ⊆ {a, b, z e}) :
    ∃ M, 0 ≤ M ∧ ∀ t : C → E2, ∃ τ : X.S → E2, SmoothVectorField τ ∧ IsDbar X.j τ (0 : Omega01 X.j).val ∧ (∀ e, τ (z e) = t e) ∧ (∀ p ∈ Z, p ∉ range z → τ p = 0) ∧ (∀ p, (∀ e, p ∉ connectedComponent (z e)) → τ p = 0) ∧ ∀ T, 0 ≤ T → (∀ e, ‖t e‖ ≤ T) → 𝒜.BddV τ (M * T) := by
  classical
  have := Fintype.ofFinite C
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  -- the field with the value `b_i` at `z_e` and `0` at the other points
  have h1 : ∀ e i, ∃ Y : X.S → E2, SmoothVectorField Y ∧ IsDbar X.j Y (0 : Omega01 X.j).val ∧ Y (z e) = b i ∧ (∀ p ∈ Z, p ≠ z e → Y p = 0) ∧ ∀ p ∉ connectedComponent (z e), Y p = 0 := fun e i => by
    obtain ⟨hs, a, a', h1, h2, h3, h4, h5, h6⟩ := hcyl e
    obtain ⟨Y, k1, k2, k3, k4, k5, k6⟩ := NodedSurface.exists_holField (X := NodedSurface.ofNodal X) hs h4 h5 h2 h3 h1 (b i)
    refine ⟨Y, k1, k2, k3, fun p hp hne => ?_, k6⟩
    by_cases hc : p ∈ connectedComponent (z e)
    · rcases h6 ⟨hp, hc⟩ with rfl | rfl | h
      exacts [k4, k5, absurd h hne]
    · exact k6 p hc
  choose Y k1 k2 k3 k4 k5 using h1
  choose B hB0 hB using fun e i => 𝒜.exists_bddV (k1 e i)
  -- sums of the fields
  have hsum : ∀ (s : Finset (C × Fin 2)) (r : C × Fin 2 → ℝ), SmoothVectorField (fun p => ∑ c ∈ s, r c • Y c.1 c.2 p) ∧ IsDbar X.j (fun p => ∑ c ∈ s, r c • Y c.1 c.2 p) (0 : Omega01 X.j).val := fun s r => by
    have h0 : ∀ f : X.S → E2, f ∈ holFields X.j (∅ : Set X.S) ↔ SmoothVectorField f ∧ IsDbar X.j f (0 : Omega01 X.j).val := fun f =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun _ hx => absurd hx (notMem_empty _)⟩, h.2⟩⟩
    have h2 : (∑ c ∈ s, r c • Y c.1 c.2) ∈ holFields X.j (∅ : Set X.S) := Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ((h0 _).2 ⟨k1 c.1 c.2, k2 c.1 c.2⟩)
    have e : (∑ c ∈ s, r c • Y c.1 c.2) = fun p => ∑ c ∈ s, r c • Y c.1 c.2 p := funext fun p => by rw [Finset.sum_apply]; rfl
    rw [e] at h2
    exact (h0 _).1 h2
  refine ⟨∑ c : C × Fin 2, B c.1 c.2, Finset.sum_nonneg fun c _ => hB0 _ _, fun t => ?_⟩
  obtain ⟨a1, a2⟩ := hsum Finset.univ fun c => t c.1 c.2
  refine ⟨_, a1, a2, fun e => ?_, fun p hp hr => ?_, fun p hp => ?_, fun T hT ht i w hw => ?_⟩
  · change ∑ c : C × Fin 2, t c.1 c.2 • Y c.1 c.2 (z e) = t e
    rw [Fintype.sum_prod_type, Finset.sum_eq_single e (fun e' _ he => Finset.sum_eq_zero fun i _ => by
      change t e' i • Y e' i (z e) = 0
      rw [k4 e' i (z e) (hZ e) fun h => he (hz h).symm, smul_zero]) fun h => absurd (Finset.mem_univ _) h]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr (t e))
    change t e i • Y e i (z e) = _
    rw [k3]; rfl
  · exact Finset.sum_eq_zero fun c _ => by rw [k4 c.1 c.2 p hp fun h => hr ⟨_, h.symm⟩, smul_zero]
  · exact Finset.sum_eq_zero fun c _ => by rw [k5 c.1 c.2 p (hp c.1), smul_zero]
  · change ‖dc (𝒜.ψ i) ((𝒜.ψ i).symm w) (∑ c : C × Fin 2, t c.1 c.2 • Y c.1 c.2 ((𝒜.ψ i).symm w))‖ ≤ _
    rw [map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul (hB c.1 c.2 i w hw) ((PiLp.norm_apply_le (t c.1) c.2).trans (ht c.1)) (norm_nonneg _) (hB0 _ _)

/-! ## 2. The bound for short necks -/

/-- The value of a field at a point is bounded by its norm. -/
theorem exists_point_bound {X : NodalSurface 0} {Z : Set X.S} (𝒜 : DiscAtlas X.j Z) (p : X.S) : ∃ c, 0 ≤ c ∧ ∀ (V : X.S → E2) (b : ℝ), 𝒜.BddV V b → ‖V p‖ ≤ c * b := by
  obtain ⟨i, hi, hi'⟩ := 𝒜.cover p
  refine ⟨‖dci (𝒜.ψ i) p‖, norm_nonneg _, fun V b h => ?_⟩
  have h1 := h i (𝒜.ψ i p) hi'.le
  rw [readV, (𝒜.ψ i).left_inv hi] at h1
  calc ‖V p‖ = ‖dci (𝒜.ψ i) p (dc (𝒜.ψ i) p (V p))‖ := by rw [(𝒜.smooth i).dci_dc hi]
    _ ≤ _ := ((dci (𝒜.ψ i) p).le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α}

/-- **The bound for short necks.** `U` is a field on the glued surface `α_{o₀}` with `∂̄U = κ A'`, `A'` the variation in the direction `w`, which is `0` at the points of `Z` other than the `z_e`. Then `U` at a point off the discs and off the components of the `z_e`, and the part of `w` in the deformations, are bounded by `C ε T`, if `|U(z_e)| ≤ T`. -/
theorem exists_short_bound (hF : IsUniformizing .exponential F) {Z : Set α.X.S} (𝒱 : DomainVar α.X.j Z F.𝔡.E) (h𝒱 : ∀ v p, (𝒱.A v).val p = fderiv ℝ (fun w => (F.𝔡.j w).J p) 0 v) (𝒜 : DiscAtlas α.X.j Z) (hol : holFields α.X.j Z = ⊥) {κ : ℂ} (hκ : κ ≠ 0)
    (hZd : ∀ p ∈ Z, p ∈ nodalPts α.X ∨ ∀ x, p ∉ F.𝒟.cdisk x 1) {C : Type} [Finite C] {z : C → α.X.S} (hz : Injective z) (hzZ : ∀ e, z e ∈ Z) (hzn : ∀ e, z e ∉ nodalPts α.X)
    (hcyl : ∀ e, SimplyConnectedSpace (connectedComponent (z e)) ∧ ∃ a b, a ≠ b ∧ z e ≠ a ∧ z e ≠ b ∧ a ∈ connectedComponent (z e) ∧ b ∈ connectedComponent (z e) ∧ Z ∩ connectedComponent (z e) ⊆ {a, b, z e}) (Υ : Finset α.X.S) :
    ∃ K, 0 ≤ K ∧ ∀ (ε : ℝ) (o₀ : F.O), 0 ≤ ε → ε ≤ 1 / 64 → K * ε ≤ 1 / 2 → o₀.1.2 = 0 → (∀ x, (frozenBase (short_exponential F) o₀).c₀.at' x ≠ 0 ∧ ‖(frozenBase (short_exponential F) o₀).c₀.at' x‖ ≤ ε) →
      ∀ (w : F.Npar o₀ × F.𝔡.E) (U : (F.surf .exponential o₀).X.S → E2) (T : ℝ), SmoothVectorField U → IsDbar (F.surf .exponential o₀).X.j U (κ • (neckVar o₀ hF).A w).val →
      (∀ p ∈ Z, p ∉ nodalPts α.X → p ∉ range z → pullF (frozenBase (short_exponential F) o₀) U p = 0) → 0 ≤ T → (∀ e, ‖pullF (frozenBase (short_exponential F) o₀) U (z e)‖ ≤ T) →
      (∀ p ∈ Υ, (∀ x, p ∉ F.𝒟.cdisk x 1) → (∀ e, p ∉ connectedComponent (z e)) → ‖pullF (frozenBase (short_exponential F) o₀) U p‖ ≤ K * ε * T) ∧ ‖w.2‖ ≤ K * ε * T := by
  classical
  obtain ⟨K₀, hK₀, h0⟩ := exists_family_bound hF 𝒱 h𝒱 𝒜 hol hκ
  obtain ⟨M, hM, h1⟩ := exists_cylinder_fields 𝒜 hz hzZ hcyl
  choose c hc hcb using exists_point_bound 𝒜
  have hS : 0 ≤ ∑ p ∈ Υ, c p := Finset.sum_nonneg fun p _ => hc p
  have a0 : 0 ≤ K₀ * M := mul_nonneg hK₀ hM
  refine ⟨K₀ + K₀ * M + (∑ p ∈ Υ, c p) * (K₀ * M), by positivity, fun ε o₀ hε hε1 hK ho hcs w U T hU hd hU0 hT hUT => ?_⟩
  obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ := h1 fun e => pullF (frozenBase (short_exponential F) o₀) U (z e)
  have a1 : 0 ≤ K₀ * M * ε := mul_nonneg a0 hε
  have a2 : 0 ≤ (∑ p ∈ Υ, c p) * (K₀ * M) * ε := mul_nonneg (mul_nonneg hS a0) hε
  have a3 : 0 ≤ K₀ * ε := mul_nonneg hK₀ hε
  obtain ⟨⟨V, hV, hVb⟩, hw⟩ := h0 ε o₀ hε hε1 (by nlinarith) ho hcs w U τ (M * T) hU hd t1 t2 (mul_nonneg hM hT) (t6 T hT hUT) fun p hp => by
    by_cases hn : p ∈ nodalPts α.X
    · exact Or.inl ⟨t4 p hp fun ⟨e, he⟩ => hzn e (he ▸ hn), hn⟩
    · refine Or.inr ⟨?_, (hZd p hp).resolve_left hn⟩
      by_cases hr : p ∈ range z
      · obtain ⟨e, rfl⟩ := hr; exact (t3 e).symm
      · rw [hU0 p hp hn hr, t4 p hp hr]
  refine ⟨fun p hp hpd hpc => ?_, hw.trans ?_⟩
  · have b1 := hcb p _ _ hVb
    rw [hV p hpd, t5 p hpc, sub_zero] at b1
    have b2 : c p ≤ ∑ p ∈ Υ, c p := Finset.single_le_sum (fun p _ => hc p) hp
    refine b1.trans ?_
    have b3 : 0 ≤ K₀ * ε * (M * T) := by positivity
    have b4 := mul_le_mul_of_nonneg_right b2 b3
    have b5 := mul_nonneg a1 hT
    have b6 := mul_nonneg a3 hT
    nlinarith
  · have b5 := mul_nonneg a2 hT
    have b6 := mul_nonneg a3 hT
    nlinarith

/-! ## 3. The values of the map -/

/-- **The derivative of a function on the glued surface** in the direction of `U` is that of the function on `S°` in the direction of `q^*U`. -/
theorem mfderiv_pullF {X Y : NodalSurface 0} {B : FrozenBase X Y} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Y.S → G} {g : X.S → G} {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, G) g p) (h : ∀ᶠ p' in 𝓝 p, f (B.q p') = g p') (U : Y.S → E2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) f (B.q p) : E2 →L[ℝ] G) (U (B.q p)) = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) g p : E2 →L[ℝ] G) (pullF B U p) := by
  have hsec := (contMDiffAt_sec hp).continuousAt
  rw [ContinuousAt, sec_q hp] at hsec
  have e : f =ᶠ[𝓝 (B.q p)] fun y => g (B.sec hp y) := by
    filter_upwards [hsec.eventually h, eventually_q_sec hp] with y h3 h4
    rw [← h3, h4]
  have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, G) (fun y => g (B.sec hp y)) (B.q p) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) g p : E2 →L[ℝ] G).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p) : E2 →L[ℝ] E2)) := by
    refine HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (B.q p) (g := g) (f := B.sec hp) ?_ ((contMDiffAt_sec hp).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [sec_q hp]; exact hg.hasMFDerivAt
  rw [pullF_of_mem U hp]
  exact congrArg (fun T : E2 →L[ℝ] G => T (U (B.q p))) (a1.congr_of_eventuallyEq e).mfderiv

/-! ## 4. The compensation of the values at the anchors -/

section Anchor

variable {Q : Type} [TopologicalSpace Q] [T2Space Q] {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {a : X.S → ℝ} {u : X.S → Q} [Fintype W.Γ]
  {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar X.j Z' V'}
  {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] {𝒦' : FreeCon W ι P' N'}

/-- **`1 + t S` is injective for `0 ≤ t ≤ 1`**, if for the fields of the variations with `π v = 0` the values at the anchors are at most half of the values at the points `z_q`. -/
theorem IsAnchorMap.injective_of_small {S : V' →L[ℝ] V'} (hS : IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (ht' : 𝒦'.IsTransversal Φ a u)
    (hsm : ∀ v, DomainVar.proj 𝒱 𝒱' v = 0 → ∀ Y : X.S → E2, SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v).val → ∀ T, 0 ≤ T → (∀ q, ‖𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y (𝒦'.pt q)))‖ ≤ T) → ∀ q, ‖anchorVal 𝒦' Φ a u Y q‖ ≤ T / 2)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (v : V') (hv : v + t • S v = 0) : v = 0 := by
  refine hS.injective_of_ker (t := t) (fun v hk hv => ?_) v hv
  obtain ⟨Y, hY, -⟩ := exists_fieldsN 𝒱 𝒱' hZf hZ' 𝒦'.inj hoff
  obtain ⟨b1, b2, b3⟩ := hY v
  obtain ⟨c1, c2, c3⟩ := hY (S v)
  have e1 := (hS v).2 (Y v) (Y (S v)) b1 b2 b3 c1 c2 c3
  -- the value at `z_q` is `t` times the value at the anchors
  have e2 : ∀ q, 𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y v (𝒦'.pt q))) = t • anchorVal 𝒦' Φ a u (Y v) q := fun q => by
    have h2 : v = (-t) • S v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv
    have h3 : Y v (𝒦'.pt q) = (-t) • Y (S v) (𝒦'.pt q) := congrFun ((congrArg Y h2).trans (map_smul Y (-t) (S v))) (𝒦'.pt q)
    have h4 : (1 / 2 : ℝ) • X.j.J (𝒦'.pt q) ((-t) • Y (S v) (𝒦'.pt q)) = (-t) • ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y (S v) (𝒦'.pt q))) := by
      rw [show X.j.J (𝒦'.pt q) ((-t) • Y (S v) (𝒦'.pt q)) = (-t) • X.j.J (𝒦'.pt q) (Y (S v) (𝒦'.pt q)) from map_smul _ _ _, smul_comm]
    rw [h3, h4, (𝒦'.tan Φ a u q).map_smul, e1 q, smul_neg, neg_smul, neg_neg]
  rw [hk, map_zero, sub_zero] at b3
  set g : ∀ q, N' q := fun q => 𝒦'.tan Φ a u q ((1 / 2 : ℝ) • X.j.J (𝒦'.pt q) (Y v (𝒦'.pt q))) with hg
  have e3 : ‖g‖ ≤ ‖g‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => by
    rw [hg]; dsimp only
    rw [e2, norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hsm v hk (Y v) b1 b2 b3 _ (norm_nonneg g) (norm_le_pi_norm g) q)
  have e4 : ∀ q, g q = 0 := congrFun (norm_le_zero_iff.1 (by linarith))
  exact eq_zero_of_field hZ' hk b1 b2 (by rw [hk, map_zero, sub_zero]; exact b3) fun q => zero_of_tan ht' (e4 q)

end Anchor

end SFT
