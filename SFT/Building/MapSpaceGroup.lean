import SFT.Building.MapSpaceCenter
import SFT.Building.MapSpaceTransition
import SFT.Building.BuildingAut

/-!
# The automorphisms act on the space of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1.

* **`same_iff`**: two elements of `ZSp` have the same map and the same angles if and only if their parameters differ by an element
  of the lattice `Latt`. **`lift_unique`**: two continuous families with the same maps and angles, equal at one point, are equal.
* `IsPullOf`: `v'` is `v ∘ e` with the transported angles. **`exists_unique_transition`**: there is one and only one continuous
  transition map with a given value at one point; it is sc-smooth.
* **`exists_action`**: the automorphism group of a building acts on `ZSp` by sc-smooth maps which fix the building.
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

open BuildingDisks NodedSurface

/-! ## 1. Integers -/

theorem circle_eq_iff {a b : ℝ} : ((a : ℝ) : S¹) = b ↔ ∃ n : ℤ, a = b + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul, mul_one, eq_sub_iff_add_eq, add_comm, eq_comm]

/-- `r e^{-2πiϑ} = r' e^{-2πiϑ'}` for `r, r' > 0` only if `ϑ = ϑ'` in `S¹`. -/
theorem ray_eq {r r' ϑ ϑ' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : (r : ℂ) * Complex.exp (-2 * Real.pi * ϑ * Complex.I) = r' * Complex.exp (-2 * Real.pi * ϑ' * Complex.I)) :
    ((ϑ : ℝ) : S¹) = ϑ' := by
  have key : ∀ {r ϑ : ℝ}, 0 < r → (r : ℂ) * Complex.exp (-2 * Real.pi * ϑ * Complex.I) = expPolar (-Real.log r / (2 * Real.pi), ϑ) := by
    intro r ϑ hr
    have h1 : (r : ℂ) = Complex.exp (Real.log r : ℝ) := by rw [← Complex.ofReal_exp, Real.exp_log hr]
    conv_lhs => rw [h1]
    rw [← Complex.exp_add, expPolar]
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp; ring
  rw [key hr, key hr'] at h
  obtain ⟨-, n, hn⟩ := expPolar_injOn h
  exact circle_eq_iff.2 ⟨n, hn⟩

theorem ray_congr {ϑ ϑ' : ℝ} (h : ((ϑ : ℝ) : S¹) = ϑ') :
    Complex.exp (-2 * Real.pi * ϑ * Complex.I) = Complex.exp (-2 * Real.pi * ϑ' * Complex.I) := by
  obtain ⟨n, rfl⟩ := circle_eq_iff.1 h
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
  push_cast; ring

/-- A continuous function with integer values on a connected space, zero at one point, is zero. -/
theorem eq_zero_of_int {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {f : Z → ℝ} (hf : Continuous f)
    (hn : ∀ z, ∃ n : ℤ, f z = n) {z₀ : Z} (h0 : f z₀ = 0) (z : Z) : f z = 0 := by
  choose n hn using hn
  have h1 : Continuous n := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 (hf.congr hn)
  rw [hn, PreconnectedSpace.constant ‹_› h1 (x := z) (y := z₀), ← hn, h0]

/-! ## 2. Limits at a puncture -/

namespace NodedSurface

variable {X : NodedSurface} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ}

theorem IsHolChart.tendsto_polar (hφ : X.IsHolChart φ x) (t : ℝ) : Tendsto (fun s : ℝ => X.polar φ (s, t)) atTop (𝓝 x) := by
  intro U hU
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds hU
  exact mem_map.2 (mem_of_superset (Ici_mem_atTop s) fun r hr => (hs (r, t) hr).2)

theorem IsHolChart.dφ_surjective (hφ : X.IsHolChart φ x) : Surjective (X.dφ φ x) := by
  have h : Module.finrank ℝ E2 = Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := (X.dφ φ x : E2 →ₗ[ℝ] ℂ))).1 hφ.dφ_injective

end NodedSurface

/-! ## 3. The elements with the same map and the same angles -/

section Fibres

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

variable (B) in
/-- The lattice of the integers in the parameters `m` and `ϑ`. -/
abbrev Latt := (IfacePair B → ℤ × ℤ) × (FreePunct B → ℤ)

/-- An element of the lattice as a parameter. -/
def Latt.vec (l : Latt B) : NPar B := (fun z => (0, 0, (l.1 z).1, (l.1 z).2), fun z => (0, l.2 z))

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N}

theorem stdMap_congr {m m' : NPar B} (h : ∀ a : PEnd B, a.cst m = a.cst m' ∧ ((a.phase m : ℝ) : S¹) = a.phase m') :
    stdMap 𝔅 L m = stdMap 𝔅 L m' := by
  funext x
  refine finsum_congr fun a => ?_
  simp only [endPart, endTerm, AddCircle.coe_add (1 : ℝ), (h a).1, (h a).2]

/-- **The map determines `h`, the constants `c`, and the phases modulo `ℤ`.** -/
theorem mapOf_eq_iff (hB : B.IsBuilding 3 (δ.δ 0).δ) {v v' : (ZSp δ hB N) 0} :
    (∀ x ∉ B.punct, mapOf δ 𝔅 L hB v x = mapOf δ 𝔅 L hB v' x) ↔ ZSp.rest v = ZSp.rest v' ∧
      ∀ a : PEnd B, a.cst (ZSp.par v) = a.cst (ZSp.par v') ∧ ((a.phase (ZSp.par v) : ℝ) : S¹) = a.phase (ZSp.par v') := by
  constructor
  · intro h
    have key : ∀ a : PEnd B, a.cst (ZSp.par v) = a.cst (ZSp.par v') ∧ ((a.phase (ZSp.par v) : ℝ) : S¹) = a.phase (ZSp.par v') := by
      intro a
      set D : (NodedSurface.sigma Y).S → ℝ × RN N := fun y => (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y (ZSp.rest v') -
        (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest v) with hD
      have hDc : Continuous D := (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v'))).1.sub
        (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v))).1
      have hD0 : D a.pt = 0 := by
        have h1 := (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v))).2.1 a.pt a.pt_mem
        have h2 := (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v'))).2.1 a.pt a.pt_mem
        rw [hD]; simp only [h1, h2, sub_zero]
      have h1 : stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst (ZSp.par v)) (a.phase (ZSp.par v)) (1, 0) =
          stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst (ZSp.par v')) (a.phase (ZSp.par v')) (1, 0) := by
        have h2 := (hDc.tendsto a.pt).comp ((chart_hol (𝔅 := 𝔅) a.pt).tendsto_polar 0)
        rw [hD0] at h2
        obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) a.pt).exists_polar_mem (hB.eventually_punct a.pt)
        refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2)
        filter_upwards [eventually_ge_atTop (max s 1)] with r hr
        have h3 := h _ (hs (r, 0) ((le_max_left _ _).trans hr)).2.1
        have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
        rw [mapOf_eq, mapOf_eq, stdMap_polar hB _ a (by simp only; linarith), stdMap_polar hB _ a (by simp only; linarith),
          Real.smoothTransition.one_of_one_le hr1, one_smul, one_smul] at h3
        have h4 : stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst (ZSp.par v)) (a.phase (ZSp.par v)) (r, 0) -
            stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst (ZSp.par v')) (a.phase (ZSp.par v')) (r, 0) =
              D ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) (r, 0)) :=
          sub_eq_sub_iff_add_eq_add.2 ((add_comm _ _).trans h3)
        refine Eq.trans ?_ h4
        refine Prod.ext ?_ ?_
        · simp only [stdVal, Prod.fst_sub]; ring
        · simp only [stdVal, Prod.snd_sub]
      refine ⟨add_left_cancel (congrArg Prod.fst h1), ?_⟩
      obtain ⟨P, γ, -, -, h2, -⟩ := L.exists_rep (z := a.pt) fun h => (hB.orbit_none _).1 h a.pt_mem
      have h3 := L.embedding.injective (congrArg Prod.snd h1)
      rw [h2] at h3
      have h4 := γ.2.inj h3
      simpa only [mul_zero, zero_add] using h4
    refine ⟨EndSystem.ev_injective fun y => ?_, key⟩
    by_cases hy : y ∈ B.punct
    · rw [(EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v))).2.1 y hy, (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v'))).2.1 y hy]
    · have h1 := h y hy
      rw [mapOf_eq, mapOf_eq, stdMap_congr key] at h1
      exact add_right_cancel h1
  · rintro ⟨h1, h2⟩ x -
    rw [mapOf_eq, mapOf_eq, h1, stdMap_congr h2]

/-- **The angle determines `ϑ` modulo `ℤ`.** -/
theorem angleOf_eq_iff (hB : B.IsBuilding 3 (δ.δ 0).δ) {v v' : (ZSp δ hB N) 0} (z : IfacePair B) :
    angleOf δ 𝔅 hB v z.1.1 z.1.2 = angleOf δ 𝔅 hB v' z.1.1 z.1.2 ↔
      ((((ZSp.par v).1 z).2.2.2 : ℝ) : S¹) = (((ZSp.par v').1 z).2.2.2 : ℝ) := by
  constructor
  · intro h
    obtain ⟨w₁, hw₁⟩ := (chart_hol (𝔅 := 𝔅) z.1.1).dφ_surjective 1
    obtain ⟨w₂, hw₂⟩ := (chart_hol (𝔅 := 𝔅) z.1.2).dφ_surjective (Complex.exp (-2 * Real.pi * ((ZSp.par v).1 z).2.2.2 * Complex.I))
    have h1 : ((w₁, w₂) : E2 × E2) ∈ angleOf δ 𝔅 hB v z.1.1 z.1.2 :=
      (mem_angleOf _).2 ⟨z.2, 1, one_pos, by rw [hw₁, hw₂, one_mul, Complex.ofReal_one, one_mul]⟩
    rw [h] at h1
    obtain ⟨_, r, hr, h2⟩ := (mem_angleOf _).1 h1
    rw [hw₁, hw₂] at h2
    exact ray_eq one_pos hr (by rw [Complex.ofReal_one]; exact h2)
  · intro h
    ext w
    refine (mem_angleOf _).trans (Iff.trans ?_ (mem_angleOf _).symm)
    refine exists_congr fun hz => exists_congr fun r => and_congr_right fun _ => ?_
    rw [ray_congr h]

/-- **Two elements give the same map and the same angles if and only if they differ by an element of the lattice.** So the
space `Z_σ` of the source is the quotient of the sc-Banach space `ZSp` by a lattice in its finite-dimensional part. -/
theorem same_iff (hB : B.IsBuilding 3 (δ.δ 0).δ) {v v' : (ZSp δ hB N) 0} :
    ((∀ x ∉ B.punct, mapOf δ 𝔅 L hB v x = mapOf δ 𝔅 L hB v' x) ∧ ∀ z z', angleOf δ 𝔅 hB v z z' = angleOf δ 𝔅 hB v' z z') ↔
      ∃ l : Latt B, v = ZSp.mk (ZSp.par v' + l.vec) (ZSp.rest v') := by
  rw [mapOf_eq_iff hB]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    choose l₁ hl₁ using fun z : IfacePair B => circle_eq_iff.1 (h2 (.inl z)).2
    choose l₂ hl₂ using fun z : IfacePair B => circle_eq_iff.1 ((angleOf_eq_iff hB z).1 (h3 z.1.1 z.1.2))
    choose l₃ hl₃ using fun z : FreePunct B => circle_eq_iff.1 (h2 (.inr (.inr z))).2
    refine ⟨(fun z => (l₁ z, l₂ z), l₃), ZSp.ext (Prod.ext (funext fun z => ?_) (funext fun z => ?_)) h1⟩
    · exact Prod.ext ((h2 (.inl z)).1.trans (add_zero _).symm) (Prod.ext ((h2 (.inr (.inl z))).1.trans (add_zero _).symm)
        (Prod.ext (hl₁ z) (hl₂ z)))
    · exact Prod.ext ((h2 (.inr (.inr z))).1.trans (add_zero _).symm) (hl₃ z)
  · rintro ⟨l, rfl⟩
    rw [ZSp.rest_mk, ZSp.par_mk]
    refine ⟨⟨rfl, ?_⟩, fun z z' => ?_⟩
    · rintro (z | z | z)
      · exact ⟨add_zero _, circle_eq_iff.2 ⟨_, rfl⟩⟩
      · refine ⟨add_zero _, circle_eq_iff.2 ⟨(l.1 z).1 + covOf B z.1.1 * (l.1 z).2, ?_⟩⟩
        simp only [PEnd.phase, Latt.vec, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        push_cast; ring
      · exact ⟨add_zero _, circle_eq_iff.2 ⟨_, rfl⟩⟩
    · by_cases hz : B.IsIface z z'
      · refine (angleOf_eq_iff hB ⟨(z, z'), hz⟩).2 (circle_eq_iff.2 ⟨(l.1 ⟨(z, z'), hz⟩).2, ?_⟩)
        rw [ZSp.par_mk]; rfl
      · ext w
        exact ⟨fun h => absurd ((mem_angleOf _).1 h).1 hz, fun h => absurd ((mem_angleOf _).1 h).1 hz⟩

/-- **Continuous families with the same maps and angles**, equal at one point of a connected space, are equal. -/
theorem lift_unique (hB : B.IsBuilding 3 (δ.δ 0).δ) {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {f g : Z → (ZSp δ hB N) 0}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, (∀ x ∉ B.punct, mapOf δ 𝔅 L hB (f z) x = mapOf δ 𝔅 L hB (g z) x) ∧
      ∀ x y, angleOf δ 𝔅 hB (f z) x y = angleOf δ 𝔅 hB (g z) x y) {z₀ : Z} (h0 : f z₀ = g z₀) : f = g := by
  let _ := hB.fintypeFree
  have hp : Continuous fun z => ZSp.par (f z) - ZSp.par (g z) := by
    have h1 : Continuous (ZSp.par : (ZSp δ hB N) 0 → NPar B) := continuous_fst
    exact (h1.comp hf).sub (h1.comp hg)
  have hp1 : ∀ q, Continuous fun z => (ZSp.par (f z) - ZSp.par (g z)).1 q := fun q => (continuous_apply q).comp (continuous_fst.comp hp)
  have hp2 : ∀ q, Continuous fun z => (ZSp.par (f z) - ZSp.par (g z)).2 q := fun q => (continuous_apply q).comp (continuous_snd.comp hp)
  choose l hl using fun z => (same_iff hB).1 (h z)
  have h1 : ∀ z, ZSp.par (f z) - ZSp.par (g z) = (l z).vec := fun z => by
    conv_lhs => rw [hl z]
    rw [ZSp.par_mk, add_sub_cancel_left]
  have h2 : ∀ z, (l z).vec = 0 := by
    have h3 : ∀ z, (l z).vec = ZSp.par (f z) - ZSp.par (g z) := fun z => (h1 z).symm
    have h4 : ZSp.par (f z₀) - ZSp.par (g z₀) = 0 := by rw [h0, sub_self]
    intro z
    refine Prod.ext (funext fun q => Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))) (funext fun q => Prod.ext rfl ?_)
    · rw [h3]
      refine eq_zero_of_int (f := fun z => ((ZSp.par (f z) - ZSp.par (g z)).1 q).2.2.1) (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (hp1 q)))) (fun z => ⟨((l z).1 q).1, ?_⟩)
        (z₀ := z₀) (by rw [h4]; rfl) z
      simp only [h1 z]; rfl
    · rw [h3]
      refine eq_zero_of_int (f := fun z => ((ZSp.par (f z) - ZSp.par (g z)).1 q).2.2.2) (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (hp1 q)))) (fun z => ⟨((l z).1 q).2, ?_⟩)
        (z₀ := z₀) (by rw [h4]; rfl) z
      simp only [h1 z]; rfl
    · rw [h3]
      refine eq_zero_of_int (f := fun z => ((ZSp.par (f z) - ZSp.par (g z)).2 q).2) (continuous_snd.comp (hp2 q)) (fun z => ⟨(l z).2 q, ?_⟩)
        (z₀ := z₀) (by rw [h4]; rfl) z
      simp only [h1 z]; rfl
  funext z
  rw [hl z, h2 z, add_zero]; rfl

end Fibres

/-! ## 4. The normalized transition maps, the action of the automorphisms -/

section Group

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0}
  {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')}
  {N : ℕ} {δ : WeightSequence J}

/-- `v'` is the element `v` transported by `e`: the map is `ṽ ∘ e`, the angles are transported by `De`. -/
def IsPullOf (e : (NodedSurface.sigma Y').Iso (NodedSurface.sigma Y)) {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
    {hB : B.IsBuilding 3 (δ.δ 0).δ} (𝔅' : BuildingDisks B') (𝔅 : BuildingDisks B) (L' : BaseLoops B' N) (L : BaseLoops B N)
    (v' : (ZSp δ hB' N) 0) (v : (ZSp δ hB N) 0) : Prop :=
  (∀ x ∉ B'.punct, mapOf δ 𝔅' L' hB' v' x = mapOf δ 𝔅 L hB v (e.φ x)) ∧
    ∀ z z', angleOf δ 𝔅' hB' v' z z' = {w | (e.D z w.1, e.D z' w.2) ∈ angleOf δ 𝔅 hB v (e.φ z) (e.φ z')}

variable {e : (NodedSurface.sigma Y').Iso (NodedSurface.sigma Y)} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {𝔅' : BuildingDisks B'} {𝔅 : BuildingDisks B} {L' : BaseLoops B' N} {L : BaseLoops B N}

theorem IsPullOf.same {v' v'' : (ZSp δ hB' N) 0} {v : (ZSp δ hB N) 0} (h : IsPullOf e 𝔅' 𝔅 L' L v' v)
    (h' : IsPullOf e 𝔅' 𝔅 L' L v'' v) : (∀ x ∉ B'.punct, mapOf δ 𝔅' L' hB' v' x = mapOf δ 𝔅' L' hB' v'' x) ∧
      ∀ z z', angleOf δ 𝔅' hB' v' z z' = angleOf δ 𝔅' hB' v'' z z' :=
  ⟨fun x hx => (h.1 x hx).trans (h'.1 x hx).symm, fun z z' => (h.2 z z').trans (h'.2 z z').symm⟩

theorem isScSmooth_translate (hB : B.IsBuilding 3 (δ.δ 0).δ) (m : NPar B) : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ
    fun v => ZSp.mk (ZSp.par v + m) (ZSp.rest v) := by
  let _ := hB.fintypeFree
  have hu := isScDomain_univ (ZSp δ hB N)
  have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ ZSp.par :=
    (ScBanach.prodFstOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))).isScSmooth hu
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) univ ZSp.rest :=
    (ScBanach.prodSndOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))).isScSmooth hu
  have h3 : IsScSmooth (E := ScBanach.const (NPar B)) (F := ScBanach.const (NPar B)) univ fun q => (q + m : NPar B) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) (contDiff_id.add contDiff_const).contDiffOn
  exact IsScSmooth.scPair hu (IsScSmooth.comp hu (isScDomain_univ _) h3 h1 (mapsTo_univ _ _)) h2

theorem continuous_of_isScSmooth {F G : ScBanach} {f : F 0 → G 0} (h : IsScSmooth (E := F) (F := G) univ f) : Continuous f :=
  continuousOn_univ.1 (IsSck.isSc0 (h 0)).continuousOn_base

/-- **The transition map with a given value at one point** `v₀`; it is the only continuous one. -/
theorem exists_unique_transition (h : CombIso e B' B) (𝔅' : BuildingDisks B') (𝔅 : BuildingDisks B) (L' : BaseLoops B' N)
    (L : BaseLoops B N) (hL : L'.emb = L.emb) {v₀' : (ZSp δ hB' N) 0} {v₀ : (ZSp δ hB N) 0} (h₀ : IsPullOf e 𝔅' 𝔅 L' L v₀' v₀) :
    ∃ Θ : (ZSp δ hB N) 0 → (ZSp δ hB' N) 0, IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB' N) univ Θ ∧
      (∀ v, IsPullOf e 𝔅' 𝔅 L' L (Θ v) v) ∧ Θ v₀ = v₀' ∧
      ∀ Θ' : (ZSp δ hB N) 0 → (ZSp δ hB' N) 0, Continuous Θ' → (∀ v, IsPullOf e 𝔅' 𝔅 L' L (Θ' v) v) → Θ' v₀ = v₀' → Θ' = Θ := by
  obtain ⟨Θ, hΘ, h1, h2⟩ := exists_transition h hB' hB 𝔅' 𝔅 L' L hL
  obtain ⟨l, hl⟩ := (same_iff hB').1 (h₀.same (⟨h1 v₀, h2 v₀⟩ : IsPullOf e 𝔅' 𝔅 L' L (Θ v₀) v₀))
  have h3 : ∀ v, IsPullOf e 𝔅' 𝔅 L' L (ZSp.mk (ZSp.par (Θ v) + l.vec) (ZSp.rest (Θ v))) v := fun v => by
    obtain ⟨h4, h5⟩ := (same_iff (𝔅 := 𝔅') (L := L') hB' (v := ZSp.mk (ZSp.par (Θ v) + l.vec) (ZSp.rest (Θ v))) (v' := Θ v)).2 ⟨l, rfl⟩
    exact ⟨fun x hx => (h4 x hx).trans (h1 v x hx), fun z z' => (h5 z z').trans (h2 v z z')⟩
  have h4 := IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_translate hB' l.vec) hΘ (mapsTo_univ _ _)
  have : PreconnectedSpace ((ZSp δ hB N) 0) := inferInstance
  exact ⟨_, h4, h3, hl.symm, fun Θ' hc h5 h6 => lift_unique (𝔅 := 𝔅') (L := L') hB' hc (continuous_of_isScSmooth h4)
    (fun v => (h5 v).same (h3 v)) (h6.trans hl)⟩

end Group

section Action

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- `v` is the building itself: the map `(a, φ ∘ u)` with the angles of `B`. -/
def IsCenter (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v : (ZSp δ hB N) 0) : Prop :=
  (∀ x ∉ B.punct, mapOf δ 𝔅 L hB v x = (B.a x, L.emb (B.u x))) ∧ ∀ z z', angleOf δ 𝔅 hB v z z' = B.angle z z'

variable (hB) in
/-- The building with this data. -/
abbrev bld : Building H 3 (δ.δ 0).δ := ⟨NodedSurface.sigma Y, B, hB⟩

theorem isPullOf_center [T2Space Q] {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (h : IsCenter 𝔅 L v₀)
    (f : Building.Iso (bld hB) (bld hB)) : IsPullOf f.φ 𝔅 𝔅 L L v₀ v₀ := by
  have hc := f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  refine ⟨fun x hx => ?_, fun z z' => ?_⟩
  · have hx' : f.φ.φ x ∉ B.punct := fun h1 => hx ((hc.mem_punct x).2 h1)
    rw [h.1 x hx, h.1 _ hx']
    exact Prod.ext (f.comm_a_self le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt hx).symm (congrArg L.emb (f.comm_u x hx).symm)
  · rw [h.2, h.2]
    exact (congrFun (congrFun f.rel.angle z) z').symm

theorem IsPullOf.comp {e e' : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)} {𝔅 : BuildingDisks B} {L : BaseLoops B N}
    {v v' v'' : (ZSp δ hB N) 0} (h : IsPullOf e 𝔅 𝔅 L L v' v) (h' : IsPullOf e' 𝔅 𝔅 L L v'' v')
    (he' : CombIso e' B B) : IsPullOf (e'.trans e) 𝔅 𝔅 L L v'' v := by
  refine ⟨fun x hx => (h'.1 x hx).trans (h.1 _ fun h1 => hx ((he'.mem_punct x).2 h1)), fun z z' => ?_⟩
  rw [h'.2 z z', h.2 (e'.φ z) (e'.φ z')]
  ext w
  simp only [mem_ofPred_eq, NodedSurface.Iso.D_trans]
  rfl

/-- **The automorphism group of the building acts on the space of maps by sc-smooth maps**: `g ∗ ũ = ũ ∘ g⁻¹`, with the angles
transported by `Tg`, and the building itself is a fixed point. The action law holds on the sc-Banach space `ZSp`, not only
modulo the lattice. -/
theorem exists_action [T2Space Q] (𝔅 : BuildingDisks B) (L : BaseLoops B N) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝔅 L v₀) :
    ∃ Θ : Building.Iso (bld hB) (bld hB) → (ZSp δ hB N) 0 → (ZSp δ hB N) 0,
      (∀ g, IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ (Θ g)) ∧ (∀ g v, IsPullOf g.symm.φ 𝔅 𝔅 L L (Θ g v) v) ∧
      (∀ g, Θ g v₀ = v₀) ∧ (∀ v, Θ (Building.Iso.refl _) v = v) ∧ ∀ g g' v, Θ (g.trans g') v = Θ g' (Θ g v) := by
  have hc := fun g : Building.Iso (bld hB) (bld hB) => g.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  choose Θ h1 h2 h3 h4 using fun g : Building.Iso (bld hB) (bld hB) =>
    exists_unique_transition (hc g.symm) 𝔅 𝔅 L L rfl (isPullOf_center h₀ g.symm)
  refine ⟨Θ, h1, h2, h3, fun v => ?_, fun g g' v => ?_⟩
  · refine (congrFun (h4 (Building.Iso.refl _) _root_.id continuous_id (fun v => ⟨fun x _ => rfl, fun z z' => ?_⟩) rfl) v).symm
    ext w
    have h5 : (Building.Iso.refl (bld hB)).symm.φ.D = (NodedSurface.Iso.refl (NodedSurface.sigma Y)).D := rfl
    rw [h5, mem_ofPred_eq, NodedSurface.Iso.D_refl, NodedSurface.Iso.D_refl]
    rfl
  · have h5 : (g.trans g').symm.φ = g'.symm.φ.trans g.symm.φ := NodedSurface.Iso.ext fun x => rfl
    refine (congrFun (h4 (g.trans g') (fun v => Θ g' (Θ g v)) ((continuous_of_isScSmooth (h1 g')).comp (continuous_of_isScSmooth (h1 g)))
      (fun v => ?_) (by simp only [h3])) v).symm
    rw [h5]
    exact (h2 g v).comp (h2 g' (Θ g v)) (hc g'.symm)

end Action

end SFT
