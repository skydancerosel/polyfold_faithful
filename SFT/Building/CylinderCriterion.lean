import SFT.Building.CylinderMaps
import SFT.Building.OrbitDeformation

/-!
# A criterion for trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1, the definition of a trivial cylinder.

* `CylHomotopy γ k w w'`: homotopies of maps of `[-1, 1] × S¹` which are rotations of `γ(kt)` at both ends; `CylHomotopy.trans`.
* `NodedSurface.HasEnd.mono`: a class with a weight contains the classes with larger weights; `NodedSurface.HasEnd.tendsto_cylMap`: the
  convergence at a puncture in every holomorphic coordinate, for all weights `δ > 0`.
* **`BuildingData.isTrivialCyl_of_deform`**: a sphere with one positive and one negative puncture, with the same orbit, is a trivial cylinder if `u`
  is homotopic, by a homotopy which is constant near the punctures, to a map with values in a neighbourhood of periodic orbits which can be deformed
  onto them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. The ends -/

theorem memH_mono {k : ℕ} {δ δ' : ℝ} (h : δ' ≤ δ) {f : ℝ × ℝ → ℝ} (hf : MemH k δ f) : MemH k δ' f := fun a b hab => by
  obtain ⟨g, hg, hgw⟩ := hf a b hab
  refine ⟨g, hg, hgw.of_le ?_ (Eventually.of_forall fun x => ?_)⟩
  · refine ((continuous_wt (δ' - δ)).aestronglyMeasurable.mul hgw.1).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, wt, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  · simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ x)]
    exact mul_le_mul_of_nonneg_right (wt_mono h x) (abs_nonneg _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

namespace NodedSurface

variable {X : NodedSurface} {κ : ℕ} {δ δ' ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q} {z : X.S}

theorem HasEnd.mono (h : X.HasEnd κ δ ε P a u z) (hδ : δ' ≤ δ) : X.HasEnd κ δ' ε P a u z := by
  obtain ⟨φ, s₀, h1, c, γ, hγ, h2, h3⟩ := h
  exact ⟨φ, s₀, h1, c, γ, hγ, memH_mono hδ h2, fun f hf => memH_mono hδ (h3 f hf)⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]

/-- **The convergence at a puncture** in the coordinates `(s, t)`, `w = e^{-2π(s+it)}`, of any holomorphic chart, for every weight `δ > 0`. -/
theorem HasEnd.tendsto_cylMap (hκ : 3 ≤ κ) (hδ : 0 < δ) (hε : IsEndSign ε) (h : X.HasEnd κ δ ε P a u z)
    (ha : ∀ᶠ y in 𝓝[≠] z, ContinuousAt a y) (hu : ∀ᶠ y in 𝓝[≠] z, ContinuousAt u y) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : X.IsHolChart φ z) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {d : ℤ} (hd : (d : ℝ) = ε * P.k) :
    ∃ θ : S¹, ∀ t₀, Tendsto (fun p : ℝ × S¹ => u (φ.symm (cylMap p))) (atTop ×ˢ 𝓝 t₀) (𝓝 (γ.1 (d • t₀ + θ))) := by
  have h1 : X.HasEnd κ (min δ 1) ε P a u z := h.mono (min_le_left _ _)
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  have hδ2 : min δ 1 < 2 * Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  obtain ⟨c, γ', hγ', h2⟩ := h1.read hε (by omega) hδ1.le hδ2 ha hu hφ
  obtain ⟨θ, rfl⟩ := exists_loopRot hγ hγ'
  refine ⟨θ, fun t₀ U hU => ?_⟩
  obtain ⟨s, I, hI, h3⟩ := h2.tendsto_u_circle hκ hd t₀ hU
  refine mem_map.2 ?_
  filter_upwards [prod_mem_prod (Ici_mem_atTop s) hI] with p hp
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.2
  have h4 := h3 (p.1, t) hp.1 (by change ((t : ℝ) : S¹) ∈ I; exact ht ▸ hp.2)
  have h5 : cylMap p = expPolar (p.1, t) := by rw [← cylMap_coe]; exact congrArg (fun q => cylMap (p.1, q)) ht.symm
  change u (φ.symm (cylMap p)) ∈ U
  rw [h5]; exact h4

end NodedSurface

/-! ## 2. Homotopies of maps of the cylinder -/

/-- Homotopies of maps of `[-1, 1] × S¹` which are rotations of `γ(kt)` at both ends. -/
def CylHomotopy (γ : EmbeddedLoop E Q) (k : ℕ) (w w' : ℝ × S¹ → Q) : Prop :=
  ∃ (h : ℝ × ℝ × S¹ → Q) (θ θ' : ℝ → S¹), ContinuousOn h (Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ univ) ∧
    (∀ p ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)), h (0, p) = w p) ∧ (∀ p ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)), h (1, p) = w' p) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, h (τ, 1, t) = γ.1 (k • t + θ τ) ∧ h (τ, -1, t) = γ.1 (k • t + θ' τ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Q] in
theorem continuousOn_concat {Z : Type*} [TopologicalSpace Z] {K : Set Z} {h₁ h₂ : ℝ × Z → Q} (c1 : ContinuousOn h₁ (Icc 0 1 ×ˢ K))
    (c2 : ContinuousOn h₂ (Icc 0 1 ×ˢ K)) (he : ∀ p ∈ K, h₁ (1, p) = h₂ (0, p)) :
    ContinuousOn (fun q : ℝ × Z => if q.1 ≤ 1 / 2 then h₁ (2 * q.1, q.2) else h₂ (2 * q.1 - 1, q.2)) (Icc 0 1 ×ˢ K) := by
  have hcl : IsClosed {q : ℝ × Z | q.1 ≤ 1 / 2} := isClosed_le continuous_fst continuous_const
  have hcl' : closure {q : ℝ × Z | ¬ q.1 ≤ 1 / 2} ⊆ {q | 1 / 2 ≤ q.1} :=
    closure_minimal (fun q hq => (not_le.1 hq).le) (isClosed_le continuous_const continuous_fst)
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro q ⟨hq, hq'⟩
    have h1 : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq'
    rw [h1]; norm_num
    exact he _ hq.2
  · refine c1.comp (f := fun q : ℝ × Z => (2 * q.1, q.2)) (by fun_prop) fun q hq => ⟨?_, hq.1.2⟩
    have h1 : q ∈ {q : ℝ × Z | q.1 ≤ 1 / 2} := by rw [← hcl.closure_eq]; exact hq.2
    replace h1 : q.1 ≤ 1 / 2 := h1
    exact ⟨by linarith [hq.1.1.1], by linarith⟩
  · refine c2.comp (f := fun q : ℝ × Z => (2 * q.1 - 1, q.2)) (by fun_prop) fun q hq => ⟨?_, hq.1.2⟩
    have h1 : 1 / 2 ≤ q.1 := hcl' hq.2
    exact ⟨by linarith, by linarith [hq.1.1.2]⟩

theorem CylHomotopy.trans {γ : EmbeddedLoop E Q} {k : ℕ} {w₀ w₁ w₂ : ℝ × S¹ → Q} (h : CylHomotopy γ k w₀ w₁)
    (h' : CylHomotopy γ k w₁ w₂) : CylHomotopy γ k w₀ w₂ := by
  obtain ⟨h₁, θ₁, θ₁', a1, a2, a3, a4⟩ := h
  obtain ⟨h₂, θ₂, θ₂', b1, b2, b3, b4⟩ := h'
  refine ⟨_, fun τ => if τ ≤ 1 / 2 then θ₁ (2 * τ) else θ₂ (2 * τ - 1), fun τ => if τ ≤ 1 / 2 then θ₁' (2 * τ) else θ₂' (2 * τ - 1),
    continuousOn_concat a1 b1 fun p hp => (a3 p hp).trans (b2 p hp).symm, fun p hp => ?_, fun p hp => ?_, fun τ hτ t => ?_⟩
  · norm_num; exact a2 p hp
  · norm_num; exact b3 p hp
  · by_cases h1 : τ ≤ 1 / 2
    · simp only [if_pos h1]; exact a4 _ ⟨by linarith [hτ.1], by linarith⟩ t
    · simp only [if_neg h1]; exact b4 _ ⟨by linarith, by linarith [hτ.2]⟩ t

/-! ## 3. The criterion -/

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {X : NodedSurface}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] in
/-- One end of the cylinder: the extended homotopy is continuous there. -/
theorem continuousWithinAt_end {z : X.S} {g : Ioo (-1 : ℝ) 1 × S¹ → X.S} (hgz : ∀ p, g p ≠ z)
    {f : ℝ → X.S → Q} {u : X.S → Q} (hf : ∀ᶠ y in 𝓝[≠] z, ∀ τ ∈ Icc (0 : ℝ) 1, f τ y = u y) {L : ℝ} {l : Filter ℝ}
    (hl : ∀ N ∈ l, ∀ᶠ s in 𝓝 L, s ∈ Ioo (-1 : ℝ) 1 → s ∈ N)
    (hg : Tendsto g (comap (fun p => (p.1 : ℝ)) l) (𝓝 z)) {η : S¹ → Q} (hη : Continuous η)
    (hu : ∀ t₀, Tendsto (fun p => u (g p)) (comap Subtype.val l ×ˢ 𝓝 t₀) (𝓝 (η t₀))) {F : ℝ × ℝ × S¹ → Q}
    (hF : ∀ τ s t, ∀ hs : s ∈ Ioo (-1 : ℝ) 1, F (τ, s, t) = f τ (g (⟨s, hs⟩, t)))
    (hF' : ∀ᶠ s in 𝓝 L, s ∈ Icc (-1 : ℝ) 1 → s ∉ Ioo (-1 : ℝ) 1 → ∀ τ t, F (τ, s, t) = η t) (hL : L ∈ Icc (-1 : ℝ) 1)
    (hL' : L ∉ Ioo (-1 : ℝ) 1) (τ₀ : ℝ) (t₀ : S¹) :
    ContinuousWithinAt F (Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ univ) (τ₀, L, t₀) := by
  intro U hU
  rw [hF'.self_of_nhds hL hL' τ₀ t₀] at hU
  -- the maps are constant in `τ` near the end
  have h1 : ∀ᶠ s in 𝓝 L, ∀ hs : s ∈ Ioo (-1 : ℝ) 1, ∀ t, ∀ τ ∈ Icc (0 : ℝ) 1, f τ (g (⟨s, hs⟩, t)) = u (g (⟨s, hs⟩, t)) := by
    obtain ⟨N, hN, hN'⟩ := mem_comap.1 (hg (eventually_nhdsWithin_iff.1 hf))
    filter_upwards [hl N hN] with s h2 hs t using hN' (show ((⟨s, hs⟩, t) : Ioo (-1 : ℝ) 1 × S¹) ∈ (fun p => (p.1 : ℝ)) ⁻¹' N from h2 hs) (hgz _)
  -- and `u` is close to `η`
  have h2 : ∀ᶠ p : ℝ × S¹ in 𝓝 (L, t₀), ∀ hs : p.1 ∈ Ioo (-1 : ℝ) 1, u (g (⟨p.1, hs⟩, p.2)) ∈ U := by
    obtain ⟨A, hA, I, hI, h3⟩ := mem_prod_iff.1 (hu t₀ hU)
    obtain ⟨N, hN, hN'⟩ := mem_comap.1 hA
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (hl N hN) hI] with p hp hs
    exact h3 (show ((⟨p.1, hs⟩, p.2) : Ioo (-1 : ℝ) 1 × S¹) ∈ A ×ˢ I from ⟨hN' (hp.1 hs), hp.2⟩)
  have h3 : ∀ᶠ t in 𝓝 t₀, η t ∈ U := hη.continuousAt.eventually hU
  have p1 : Tendsto (fun q : ℝ × ℝ × S¹ => q.2) (𝓝 (τ₀, L, t₀)) (𝓝 (L, t₀)) := continuous_snd.continuousAt
  have p2 : Tendsto (fun q : ℝ × ℝ × S¹ => q.2.1) (𝓝 (τ₀, L, t₀)) (𝓝 L) := (continuous_fst.comp continuous_snd).continuousAt
  have p3 : Tendsto (fun q : ℝ × ℝ × S¹ => q.2.2) (𝓝 (τ₀, L, t₀)) (𝓝 t₀) := (continuous_snd.comp continuous_snd).continuousAt
  refine mem_map.2 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (p2.eventually h1), nhdsWithin_le_nhds (p1.eventually h2),
    nhdsWithin_le_nhds (p3.eventually h3), nhdsWithin_le_nhds (p2.eventually hF')] with q q1 q2 q3 q4 q5
  obtain ⟨τ, s, t⟩ := q
  change F (τ, s, t) ∈ U
  by_cases hs : s ∈ Ioo (-1 : ℝ) 1
  · rw [hF τ s t hs, q2 hs t τ q1.1]; exact q3 hs
  · rw [q5 q1.2.1 hs]; exact q4

/-- **The criterion.** -/
theorem BuildingData.isTrivialCyl_of_deform {B : BuildingData H X} {x z z' : X.S} (hs : SimplyConnectedSpace (connectedComponent x))
    (hz : z ∈ B.posAll) (hz' : z' ∈ B.negAll) (hne : z ≠ z') (hsp : B.special ∩ connectedComponent x = {z, z'}) {P : orbits H}
    (ho : B.orbit z = some P) (ho' : B.orbit z' = some P) {κ : ℕ} (hκ : 3 ≤ κ) {δ : ℝ} (hδ : 0 < δ) {a : X.S → ℝ}
    (he : X.HasEnd κ δ 1 P.1 a B.u z) (he' : X.HasEnd κ δ (-1) P.1 a B.u z') (ha : ∀ᶠ y in 𝓝[≠] z, ContinuousAt a y ∧ ContinuousAt B.u y)
    (ha' : ∀ᶠ y in 𝓝[≠] z', ContinuousAt a y ∧ ContinuousAt B.u y) {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite) (hd : LoopsApart E Γ)
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) (hγΓ : γ ∈ Γ) {W : Set Q} {r : ℝ → Q → Q} (hr : IsDeform Γ W r) {f : ℝ → X.S → Q}
    (hf : ContinuousOn (uncurry f) (Icc 0 1 ×ˢ (connectedComponent x \ {z, z'}))) (hf0 : ∀ y ∈ connectedComponent x \ {z, z'}, f 0 y = B.u y)
    (hf1 : ∀ y ∈ connectedComponent x \ {z, z'}, f 1 y ∈ W) (hfz : ∀ᶠ y in 𝓝[≠] z, ∀ τ ∈ Icc (0 : ℝ) 1, f τ y = B.u y)
    (hfz' : ∀ᶠ y in 𝓝[≠] z', ∀ τ ∈ Icc (0 : ℝ) 1, f τ y = B.u y) : B.IsTrivialCyl x := by
  classical
  have hzC : z ∈ connectedComponent x := (hsp.symm ▸ mem_insert z _ : z ∈ B.special ∩ connectedComponent x).2
  have hzC' : z' ∈ connectedComponent x := (hsp.symm ▸ mem_insert_of_mem z rfl : z' ∈ B.special ∩ connectedComponent x).2
  obtain ⟨φ, φ', ι, g, hφ, hφ', g1, g2, ι1, ι2, t1, t2⟩ := NodedSurface.exists_cylinder hs hzC hzC' hne
  obtain ⟨θ, hθ⟩ := he.tendsto_cylMap hκ hδ (Or.inl rfl) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) hφ hγ (d := P.1.k) (by simp)
  obtain ⟨θ', hθ'⟩ := he'.tendsto_cylMap hκ hδ (Or.inr rfl) (ha'.mono fun _ h => h.1) (ha'.mono fun _ h => h.2) hφ' hγ (d := -P.1.k) (by simp)
  have hu1 : ∀ t₀, Tendsto (fun p => B.u (g p)) (comap Subtype.val (𝓝[<] 1) ×ˢ 𝓝 t₀) (𝓝 (γ.1 (P.1.k • t₀ + θ))) := fun t₀ => by
    have h1 := (hθ t₀).comp ((ι1.comp tendsto_fst).prodMk (tendsto_snd (f := comap Subtype.val (𝓝[<] (1 : ℝ))) (g := 𝓝 t₀)))
    rw [natCast_zsmul] at h1
    exact h1.congr fun p => congrArg B.u (g1 p).symm
  have hu2 : ∀ t₀, Tendsto (fun p => B.u (g p)) (comap Subtype.val (𝓝[>] (-1)) ×ˢ 𝓝 t₀) (𝓝 (γ.1 (P.1.k • t₀ + θ'))) := fun t₀ => by
    have h1 := (hθ' (-t₀)).comp (((tendsto_neg_atBot_atTop.comp ι2).comp tendsto_fst).prodMk
      ((continuous_neg.tendsto t₀).comp (tendsto_snd (f := comap Subtype.val (𝓝[>] (-1 : ℝ))) (g := 𝓝 t₀))))
    rw [neg_smul, smul_neg, neg_neg, natCast_zsmul] at h1
    exact h1.congr fun p => congrArg B.u (g2 p).symm
  -- the homotopy on the closed cylinder
  let F : ℝ × ℝ × S¹ → Q := fun p => if hs : p.2.1 ∈ Ioo (-1 : ℝ) 1 then f p.1 (g (⟨p.2.1, hs⟩, p.2.2)) else
    if 0 < p.2.1 then γ.1 (P.1.k • p.2.2 + θ) else γ.1 (P.1.k • p.2.2 + θ')
  have hF : ∀ τ s t, ∀ hs : s ∈ Ioo (-1 : ℝ) 1, F (τ, s, t) = f τ (g (⟨s, hs⟩, t)) := fun τ s t hs => dif_pos hs
  have hF1 : ∀ s, 0 < s → s ∉ Ioo (-1 : ℝ) 1 → ∀ τ t, F (τ, s, t) = γ.1 (P.1.k • t + θ) := fun s h0 hs τ t => by
    simp only [F, dif_neg hs, if_pos h0]
  have hF2 : ∀ s, s < 0 → s ∉ Ioo (-1 : ℝ) 1 → ∀ τ t, F (τ, s, t) = γ.1 (P.1.k • t + θ') := fun s h0 hs τ t => by
    simp only [F, dif_neg hs, if_neg (not_lt.2 h0.le)]
  have hηc : ∀ θ : S¹, Continuous fun t : S¹ => γ.1 (P.1.k • t + θ) := fun θ =>
    γ.2.continuous.comp ((continuous_nsmul _).add continuous_const)
  have hFc : ContinuousOn F (Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ univ) := by
    rintro ⟨τ₀, s₀, t₀⟩ ⟨hτ, hs₀, -⟩
    by_cases hs' : s₀ ∈ Ioo (-1 : ℝ) 1
    · have h1 : ContinuousOn F (Icc 0 1 ×ˢ Ioo (-1) 1 ×ˢ univ) := by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        have h2 : Continuous fun p : ↥(Icc 0 1 ×ˢ Ioo (-1) 1 ×ˢ univ : Set (ℝ × ℝ × S¹)) =>
            (p.1.1, (g (⟨p.1.2.1, p.2.2.1⟩, p.1.2.2) : X.S)) := by
          refine Continuous.prodMk (by fun_prop) (continuous_subtype_val.comp (g.continuous.comp (Continuous.prodMk ?_ (by fun_prop))))
          exact Continuous.subtype_mk (by fun_prop) _
        exact (hf.comp_continuous h2 fun p => ⟨p.2.1, (g _).2⟩).congr fun p => (hF _ _ _ p.2.2.1).symm
      refine (h1 (τ₀, s₀, t₀) ⟨hτ, hs', mem_univ _⟩).mono_of_mem_nhdsWithin ?_
      have h2 : ∀ᶠ q : ℝ × ℝ × S¹ in 𝓝 (τ₀, s₀, t₀), q.2.1 ∈ Ioo (-1 : ℝ) 1 :=
        (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs')
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with q q1 q2 using ⟨q1.1, q2, mem_univ _⟩
    · have h1 : s₀ = 1 ∨ s₀ = -1 := by
        by_contra h
        push Not at h
        exact hs' ⟨lt_of_le_of_ne hs₀.1 (Ne.symm h.2), lt_of_le_of_ne hs₀.2 h.1⟩
      rcases h1 with rfl | rfl
      · refine continuousWithinAt_end (fun p h => (g p).2.2 (Or.inl h)) hfz (fun N hN => ?_) t1
          (hηc θ) hu1 hF ?_ hs₀ hs' τ₀ t₀
        · filter_upwards [mem_nhdsWithin_iff_eventually.1 hN] with s h2 hs using h2 hs.2
        · filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with s h2 _ hs using hF1 s h2 hs
      · refine continuousWithinAt_end (fun p h => (g p).2.2 (Or.inr h)) hfz' (fun N hN => ?_) t2
          (hηc θ') hu2 hF ?_ hs₀ hs' τ₀ t₀
        · filter_upwards [mem_nhdsWithin_iff_eventually.1 hN] with s h2 hs using h2 hs.1
        · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s h2 _ hs using hF2 s h2 hs
  have n1 : (1 : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun h => lt_irrefl _ h.2
  have n2 : (-1 : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun h => lt_irrefl _ h.1
  have hγL : ∀ t, γ.1 t ∈ loopSet Γ ∅ := fun t => mem_loopSet_empty.2 ⟨γ, hγΓ, t, rfl⟩
  have hFW : ∀ p ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)), F (1, p) ∈ W := fun p hp => by
    by_cases hs' : p.1 ∈ Ioo (-1 : ℝ) 1
    · rw [show F (1, p) = _ from hF 1 p.1 p.2 hs']; exact hf1 _ (g _).2
    · rcases lt_trichotomy p.1 0 with h1 | h1 | h1
      · rw [show F (1, p) = _ from hF2 p.1 h1 hs' 1 p.2]; exact hr.subset (hγL _)
      · exact absurd (h1 ▸ ⟨by norm_num, by norm_num⟩) hs'
      · rw [show F (1, p) = _ from hF1 p.1 h1 hs' 1 p.2]; exact hr.subset (hγL _)
  have hF1c : ContinuousOn (fun p => F (1, p)) (Icc (-1) 1 ×ˢ univ) :=
    hFc.comp (f := fun p : ℝ × S¹ => ((1 : ℝ), p)) (by fun_prop) fun p hp => ⟨⟨zero_le_one, le_rfl⟩, hp⟩
  have e1 : CylHomotopy γ P.1.k (fun p => F (0, p)) fun p => F (1, p) :=
    ⟨F, fun _ => θ, fun _ => θ', hFc, fun _ _ => rfl, fun _ _ => rfl, fun τ _ t =>
      ⟨hF1 1 one_pos n1 τ t, hF2 (-1) (by norm_num) n2 τ t⟩⟩
  have e2 : CylHomotopy γ P.1.k (fun p => F (1, p)) fun p => r 1 (F (1, p)) := by
    refine ⟨fun q => r q.1 (F (1, q.2)), fun _ => θ, fun _ => θ', ?_, fun p _ => hr.zero _, fun _ _ => rfl, fun τ _ t => ⟨?_, ?_⟩⟩
    · refine hr.cont.comp (f := fun q : ℝ × ℝ × S¹ => (q.1, F (1, q.2))) ?_ fun q hq => ⟨hq.1, hFW _ hq.2⟩
      exact continuousOn_fst.prodMk (hF1c.comp continuousOn_snd fun q hq => hq.2)
    · change r τ (F (1, 1, t)) = _
      rw [hF1 1 one_pos n1]; exact hr.fix _ (hγL _) _
    · change r τ (F (1, -1, t)) = _
      rw [hF2 (-1) (by norm_num) n2]; exact hr.fix _ (hγL _) _
  have hw : ContinuousOn (fun p => r 1 (F (1, p))) (Icc (-1) 1 ×ˢ univ) :=
    hr.cont.comp (f := fun p : ℝ × S¹ => ((1 : ℝ), F (1, p))) (continuousOn_const.prodMk hF1c) fun p hp => ⟨⟨zero_le_one, le_rfl⟩, hFW p hp⟩
  have hw1 : ∀ t, r 1 (F (1, 1, t)) = γ.1 (P.1.k • t + θ) := fun t => by rw [hF1 1 one_pos n1]; exact hr.fix _ (hγL _) _
  have hw2 : ∀ t, r 1 (F (1, -1, t)) = γ.1 (P.1.k • t + θ') := fun t => by rw [hF2 (-1) (by norm_num) n2]; exact hr.fix _ (hγL _) _
  have hrange : ∀ p ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)), r 1 (F (1, p)) ∈ range γ.1 := by
    have h1 : IsPreconnected (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)) := isPreconnected_Icc.prod isPreconnected_univ
    have h2 := subset_range_of_isPreconnected hΓ hd (h1.image _ hw) (by rintro _ ⟨p, hp, rfl⟩; exact hr.one _ (hFW p hp)) hγΓ
      (q := r 1 (F (1, 1, 0))) ⟨(1, 0), ⟨by norm_num, mem_univ _⟩, rfl⟩ ⟨_, (hw1 0).symm⟩
    exact fun p hp => h2 ⟨p, hp, rfl⟩
  have e3 : CylHomotopy γ P.1.k (fun p => r 1 (F (1, p))) fun p => γ.1 (P.1.k • p.2) := by
    obtain ⟨h, η, η', c1, c2, c3, c4⟩ := exists_loopHomotopy γ P.1.k hw hrange hw1 hw2
    exact ⟨h, η, η', c1.mono (prod_mono (subset_univ _) Subset.rfl), c2, fun p _ => c3 p, fun τ _ t => c4 τ t⟩
  obtain ⟨h, η, η', c1, c2, c3, c4⟩ := (e1.trans e2).trans e3
  have hIcc : ∀ p : Ioo (-1 : ℝ) 1 × S¹, ((p.1 : ℝ), p.2) ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)) := fun p =>
    ⟨⟨p.1.2.1.le, p.1.2.2.le⟩, mem_univ _⟩
  refine ⟨hs, z, hz, z', hz', hne, hsp, ho.trans ho'.symm, P, ho, γ, hγ, g, h, η, η', t1, t2, c1, fun p => ?_, fun p => c3 _ (hIcc p), c4⟩
  rw [c2 _ (hIcc p)]
  exact (hF 0 p.1 p.2 p.1.2).trans (hf0 _ (g p).2)

end SFT
