import SFT.Perturbation.InductionNearGood

/-!
# The coordinates of a coherent field are determined by a decomposition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C5.

* `linear_of_homeomorph`: a holomorphic homeomorphism of `ℂ` with the fixed point `0` is linear.
* **`IsCylDisc.unique`**: the coordinate `w` of a trivial cylinder at a free puncture is unique up to a constant factor.
* **`Decomposition.IsExact.eq_of_carriesDiscs`**: two fields which are carried by the same exact decomposition of `α` and which are the coordinates `w` on the trivial cylinders agree at all free punctures of `α`.
* **`IsCoherentAt.eventually_eq`**: two natural fields which are coherent near `p`, for the same fields `d_b` on the pieces, agree near `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

/-! ## 1. Holomorphic homeomorphisms of the plane -/

/-- **A holomorphic homeomorphism `T` of `ℂ` with `T(0) = 0`, `T'(0) ≠ 0` is linear.** -/
theorem linear_of_homeomorph (T : ℂ ≃ₜ ℂ) (hT : Differentiable ℂ T) (h0 : T 0 = 0) (hd : deriv T 0 ≠ 0) (w : ℂ) : T w = deriv T 0 * w := by
  have hne : ∀ w, w ≠ 0 → T w ≠ 0 := fun w hw h => hw (T.injective (h.trans h0.symm))
  have hsl : ∀ w, w ≠ 0 → dslope T 0 w = T w / w := fun w hw => by
    rw [dslope_of_ne _ hw, slope_def_field, h0, sub_zero, sub_zero]
  have hg : Differentiable ℂ (dslope T 0) := fun w => ((Complex.differentiableOn_dslope (s := univ) Filter.univ_mem).2 hT.differentiableOn).differentiableAt univ_mem
  have hg0 : ∀ w, dslope T 0 w ≠ 0 := fun w => by
    by_cases hw : w = 0
    · rw [hw, dslope_same]; exact hd
    · rw [hsl w hw]; exact div_ne_zero (hne w hw) hw
  -- the map in the coordinate `1 / w`
  let S : ℂ → ℂ := fun w => (T w⁻¹)⁻¹
  have hS0 : S 0 = 0 := by change (T 0⁻¹)⁻¹ = 0; rw [inv_zero, h0, inv_zero]
  have hinf : Tendsto T (cocompact ℂ) (cocompact ℂ) := T.isClosedEmbedding.tendsto_cocompact
  have hSt : Tendsto S (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto T (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by rwa [Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded.comp (h1.comp Filter.tendsto_inv₀_nhdsNE_zero)
  have hSc : ContinuousAt S 0 := by
    rw [continuousAt_iff_punctured_nhds, hS0]; exact hSt
  have hSd : DifferentiableAt ℂ S 0 := by
    refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (s := univ) Filter.univ_mem).1 ⟨fun w hw => ?_, hSc⟩).differentiableAt Filter.univ_mem
    have hw : w ≠ 0 := hw.2
    exact (((hT _).comp w (differentiableAt_inv hw)).inv (hne _ (inv_ne_zero hw))).differentiableWithinAt
  -- the quotient `w / T(w)` has a limit at infinity
  have hlim : Tendsto (fun w => (dslope T 0 w)⁻¹) (cocompact ℂ) (𝓝 (deriv S 0)) := by
    have h1 : Tendsto (slope S 0) (𝓝[≠] 0) (𝓝 (deriv S 0)) := hasDerivAt_iff_tendsto_slope.1 hSd.hasDerivAt
    refine (h1.comp (Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded')).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
    have hw : w ≠ 0 := hw
    rw [comp_apply, slope_def_field, hS0, hsl w hw]
    change ((T w⁻¹⁻¹)⁻¹ - 0) / (w⁻¹ - 0) = _
    rw [inv_inv, sub_zero, sub_zero, inv_div, div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  have hc : ∀ w, (dslope T 0 w)⁻¹ = deriv S 0 := fun w => (show Differentiable ℂ fun w => (dslope T 0 w)⁻¹ from fun w => (hg w).inv (hg0 w)).apply_eq_of_tendsto_cocompact w hlim
  by_cases hw : w = 0
  · rw [hw, h0, mul_zero]
  · have h1 : dslope T 0 w = dslope T 0 0 := inv_injective ((hc w).trans (hc 0).symm)
    rw [dslope_same, hsl w hw] at h1
    rw [← h1, div_mul_cancel₀ _ hw]

/-- **Two holomorphic coordinates at `x` with the same domain and the image `ℂ`** differ by a constant factor. -/
theorem exists_smul_of_target {X : NodedSurface} {x : X.S} {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hψ : X.IsHolChart ψ x) (h1 : φ.target = univ) (h2 : ψ.target = univ) (hs : φ.source = ψ.source) : ∃ c : ℂ, c ≠ 0 ∧ ∀ y ∈ ψ.source, φ y = c * ψ y := by
  have : Nonempty X.S := ⟨x⟩
  have t1 : ∀ w, w ∈ φ.target := fun w => h1 ▸ mem_univ w
  have t2 : ∀ w, w ∈ ψ.target := fun w => h2 ▸ mem_univ w
  have s1 : ∀ w, ψ.symm w ∈ φ.source := fun w => hs ▸ ψ.map_target (t2 w)
  have s2 : ∀ w, φ.symm w ∈ ψ.source := fun w => hs ▸ φ.map_target (t1 w)
  let T : ℂ ≃ₜ ℂ :=
    { toFun := fun w => φ (ψ.symm w)
      invFun := fun w => ψ (φ.symm w)
      left_inv := fun w => by change ψ (φ.symm (φ (ψ.symm w))) = w; rw [φ.left_inv (s1 w), ψ.right_inv (t2 w)]
      right_inv := fun w => by change φ (ψ.symm (ψ (φ.symm w))) = w; rw [ψ.left_inv (s2 w), φ.right_inv (t1 w)]
      continuous_toFun := continuous_iff_continuousAt.2 fun w => (φ.continuousAt (s1 w)).comp (ψ.continuousAt_symm (t2 w))
      continuous_invFun := continuous_iff_continuousAt.2 fun w => (ψ.continuousAt (s2 w)).comp (φ.continuousAt_symm (t1 w)) }
  have hT : Differentiable ℂ T := fun w => (p1ua_trans_analyticAt hψ.holChart hφ.holChart (t2 w) (s1 w)).differentiableAt
  obtain ⟨-, hT0, hd⟩ := hφ.analytic_change hψ
  refine ⟨deriv T 0, hd, fun y hy => ?_⟩
  have h3 := linear_of_homeomorph T hT hT0 hd (ψ y)
  change φ (ψ.symm (ψ y)) = _ at h3
  rwa [ψ.left_inv hy] at h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 2. The coordinate of a trivial cylinder -/

/-- **The coordinate `w` of a trivial cylinder** at a free puncture is unique up to a constant factor. -/
theorem IsCylDisc.unique {α : Building H 3 (δ.δ 0).δ} {x : α.dom.S} (hx : x ∈ α.data.neg ∪ α.data.pos) (hc : α.data.IsTrivialCyl x) {D D' : Perturbation.DiscAt α.dom x} (h : IsCylDisc α x D) (h' : IsCylDisc α x D') : D = D' := by
  obtain ⟨φ, hφ, h1, ⟨x₁, a1, a2, a3⟩, rfl⟩ := h
  obtain ⟨ψ, hψ, h2, ⟨x₂, b1, b2, b3⟩, rfl⟩ := h'
  have hsp : ∀ y ∈ α.data.punct, y ∈ α.data.special := by
    have hn : ∀ y y', α.data.IsIface y y' → y ∈ α.dom.nodalPts ∧ y' ∈ α.dom.nodalPts := fun y y' h => ⟨⟨_, h.1, Sym2.mem_mk_left _ _⟩, ⟨_, h.1, Sym2.mem_mk_right _ _⟩⟩
    rintro y ((h | ⟨z, h⟩) | (h | ⟨z, h⟩))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hn _ _ h).1
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr (hn _ _ h).2
  -- the other puncture lies on the component, since the component is compact
  have hC : ∀ (χ : OpenPartialHomeomorph α.dom.S ℂ) (x' : α.dom.S), χ.target = univ → χ.source = connectedComponent x \ {x'} → x' ∈ connectedComponent x := fun χ x' ht hs => by
    by_contra hx'
    rw [sdiff_singleton_eq_self hx'] at hs
    have h3 : IsCompact (connectedComponent x) := isClosed_connectedComponent.isCompact
    rw [← hs] at h3
    have h4 := h3.image_of_continuousOn χ.continuousOn
    rw [χ.image_source_eq_target, ht] at h4
    exact NoncompactSpace.noncompact_univ (X := ℂ) h4
  obtain ⟨-, z, -, z', -, -, h3, -⟩ := hc
  have hm : ∀ y, y ∈ α.data.special → y ∈ connectedComponent x → y = z ∨ y = z' := fun y k1 k2 => by
    have : y ∈ ({z, z'} : Set α.dom.S) := h3 ▸ ⟨k1, k2⟩
    exact this
  have h4 := hm x (hx.elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h => Or.inl (Or.inr h)) mem_connectedComponent
  have h5 := hm x₁ (hsp _ a1) (hC φ x₁ h1 a3)
  have h6 := hm x₂ (hsp _ b1) (hC ψ x₂ h2 b3)
  have h7 : x₁ = x₂ := by
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> first | exact h5.trans h6.symm | exact absurd (h5.trans h4.symm) a2 | exact absurd (h6.trans h4.symm) b2
  obtain ⟨c, hc, h8⟩ := exists_smul_of_target hφ hψ h1 h2 (by rw [a3, b3, h7])
  exact DiscAt.mk_eq.2 ⟨c, hc, eventually_of_mem (ψ.open_source.mem_nhds hψ.1) h8⟩

/-! ## 3. Fields carried by the same decomposition -/

/-- **A free puncture off the trivial cylinders is joined only to itself.** -/
theorem Perturbation.CylJoined.eq_of_free {α : Building H 3 (δ.δ 0).δ} {x y : α.dom.S} (hx : x ∈ α.data.neg ∪ α.data.pos) (hc : ¬ α.data.IsTrivialCyl x) (h : CylJoined α.data y x) : y = x := by
  have hn : x ∉ α.dom.nodalPts := fun h => disjoint_left.1 α.isBuilding.free_nodal (hx.elim (fun h => Or.inl (Or.inl h)) Or.inr) h
  rcases h.cases_tail with h | ⟨z, -, (h | h) | h | h⟩
  · exact h.symm
  · exact absurd ⟨_, h.1, Sym2.mem_mk_right _ _⟩ hn
  · exact absurd ⟨_, h.1, Sym2.mem_mk_left _ _⟩ hn
  · exact absurd ((BuildingData.isTrivialCyl_congr (connectedComponent_eq h.2.2.1)).1 h.2.2.2) hc
  · exact absurd h.2.2.2 hc

namespace Decomposition

variable {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

/-- **A free puncture of `α` off the trivial cylinders is the image of an end which is not paired.** -/
theorem IsExact.exists_end (hD : D.IsExact N) {x : α.dom.S} (hx : x ∈ α.data.neg ∪ α.data.pos) (hc : ¬ α.data.IsTrivialCyl x) : ∃ e ∈ freeEnds β, e ∉ D.𝔓.A ∧ D.Θ e = x := by
  rcases hD.exists_free x hx with ⟨b, ζ, h1, h2, h3⟩ | ⟨x', -, h1, h2⟩
  · exact ⟨⟨b, ζ⟩, h1, h2, h3.eq_of_free hx hc⟩
  · exact absurd (h2.symm.eq_of_free hx hc) h1

/-- `Θ` is a local isomorphism on the discs at the ends which are not paired. -/
theorem isLocalHolIso_disc (D : Decomposition ρ L d β α) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (hA : e ∉ D.𝔓.A) {y : (β e.1).dom.S} (hy : (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e) : IsLocalHolIso (β e.1).dom α.dom (fun y => D.Θ ⟨e.1, y⟩) y := by
  have h1 : {y : (β e.1).dom.S | (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e} ∈ 𝓝 y :=
    (((isTop_endDiscs D.discs).isOpen e he).preimage (continuous_sigmaMk (σ := fun b => (β b).dom.S))).mem_nhds hy
  refine ⟨?_, _, h1, fun u hu v hv h => ?_⟩
  · filter_upwards [h1] with z hz using D.hol e.1 z (D.disc_dom he hA hz)
  · rcases (D.gluing.eq_iff _ (D.disc_dom he hA hu) _ (D.disc_dom he hA hv)).1 h with h | ⟨e₁, h2, -, ⟨h3, -⟩, -⟩
    · exact eq_of_heq (Sigma.mk.inj h).2
    · exact absurd (D.discs.disj e he e₁ (D.ends h2) _ hu h3 ▸ h2) hA

theorem self_mem_disc (D : Decomposition ρ L d β α) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) : (⟨e.1, e.2⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e := by
  obtain ⟨hφ, -⟩ := D.isDisc e he
  exact mem_endDiscs.2 ⟨hφ.1, by rw [hφ.2.1, norm_zero]; exact one_pos⟩

/-- **`Θ` is open at the ends which are not paired**: a property which holds at `Θ(y)` for `y` near the end holds near the image of the end. -/
theorem eventually_of_Θ (D : Decomposition ρ L d β α) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (hA : e ∉ D.𝔓.A) {P : α.dom.S → Prop} (h : ∀ᶠ y in 𝓝 e.2, P (D.Θ ⟨e.1, y⟩)) : ∀ᶠ z in 𝓝 (D.Θ e), P z := by
  obtain ⟨g, h1, h2, -⟩ := (D.isLocalHolIso_disc he hA (D.self_mem_disc he)).exists_local_homeo
  have h3 : g e.2 = D.Θ e := h2 _
  rw [← h3, ← g.map_nhds_eq h1, eventually_map]
  exact h.mono fun y hy => by rw [h2]; exact hy

/-- **Two fields which are carried by the same exact decomposition** and which are the coordinates `w` on the trivial cylinders agree at all free punctures of `α`. -/
theorem IsExact.eq_of_carriesDiscs (hD : D.IsExact N) {d₁ d₂ : DiscFam δ} (h₁ : D.CarriesDiscs d₁) (h₂ : D.CarriesDiscs d₂) (c₁ : ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d₁ α x)) (c₂ : ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d₂ α x)) :
    ∀ x ∈ α.data.neg ∪ α.data.pos, d₁ α x = d₂ α x := by
  intro x hx
  by_cases hc : α.data.IsTrivialCyl x
  · exact (c₁ x hx hc).unique hx hc (c₂ x hx hc)
  obtain ⟨⟨b, ζ⟩, h1, h2, rfl⟩ := hD.exists_end hx hc
  obtain ⟨h, h', a1, a2, a3⟩ := h₁ b ζ h1 h2 hx
  obtain ⟨k, k', b1, b2, b3⟩ := h₂ b ζ h1 h2 hx
  obtain ⟨c, hc, e1⟩ := DiscAt.mk_eq.1 (a1.symm.trans b1)
  rw [a2, b2]
  refine DiscAt.mk_eq.2 ⟨c, hc, D.eventually_of_Θ h1 h2 (P := fun z => h'.1 z = c * k'.1 z) ?_⟩
  filter_upwards [a3, b3, e1] with y q1 q2 q3
  rw [q1, q2, q3]

end Decomposition

/-! ## 4. Coherent fields near a building -/

variable [HasProperEmbedding E Q] [CompactSpace Q]

/-- The coordinate `w` of a cylinder and isomorphisms. -/
theorem IsCylDisc.pull {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) {x : α.dom.S} {D : Perturbation.DiscAt β.dom (f.φ.φ x)} (h : IsCylDisc β (f.φ.φ x) D) : IsCylDisc α x (DiscAt.pull f.φ D) := by
  obtain ⟨φ, hφ, h1, ⟨x', a1, a2, a3⟩, rfl⟩ := h
  obtain ⟨x', rfl⟩ := f.φ.surjective x'
  refine ⟨f.φ.chart φ, NodedSurface.IsHolChart.comp_iso f.φ hφ, ?_, ⟨x', (f.mem_punct _).1 a1, fun h => a2 (congrArg _ h), ?_⟩, rfl⟩
  · rw [NodedSurface.Iso.chart, OpenPartialHomeomorph.trans_target, h1]
    simp
  · rw [NodedSurface.Iso.chart_source, a3, preimage_sdiff]
    have h2 : f.φ.φ ⁻¹' connectedComponent (f.φ.φ x) = connectedComponent x := preimage_connectedComponent f.φ x
    rw [h2]
    congr 1
    ext y
    exact f.φ.φ.injective.eq_iff

/-- **Two natural fields which are coherent near `p`**, for the same fields `d_b` on the pieces, agree at the free punctures of the buildings near `p`. -/
theorem IsCoherentAt.eventually_eq {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) (hU : UniqueEndsNearId p db)
    {W₁ W₂ : Set (Building H 3 (δ.δ 0).δ)} {d₁ d₂ : DiscFam δ} (hd₁ : IsDiscField W₁ d₁) (hW₁ : p ∈ W₁) (hd₂ : IsDiscField W₂ d₂) (hW₂ : p ∈ W₂) (h₁ : IsCoherentAt stdRho p db d₁) (h₂ : IsCoherentAt stdRho p db d₂)
    (X : ChartData δ) (hX : X.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∀ ζ ∈ (X.glued x hx).data.neg ∪ (X.glued x hx).data.pos, d₁ (X.glued x hx) ζ = d₂ (X.glued x hx) ζ := by
  choose Xb hXb Φb' using fun b => Perturbation.exists_center (p.piece b)
  let Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem) := fun b => (Φb' b).some
  obtain ⟨σ, ⟨U, hUn, 𝒩, a1⟩, a2, a3⟩ := ((hU V hdb hVb X Xb Φ Φb hX hXb).and ((h₁ X Xb Φ Φb hX hXb).and (h₂ X Xb Φ Φb hX hXb))).exists
  obtain ⟨L, hL, b1, b2, b3⟩ := ((eventually_gt_atTop (0 : ℝ)).and (a1.and ((a2 U hUn 𝒩).and (a3 U hUn 𝒩)))).exists
  filter_upwards [b1, b2, b3, hd₁.near X (hd₁.invariant _ _ ⟨Φ⟩ hW₁), hd₂.near X (hd₂.invariant _ _ ⟨Φ⟩ hW₂)] with x c1 c2 c3 w1 w2 hx ζ hζ
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, e1, D, e2, e3, e4, e5⟩ := c2 hx
  obtain ⟨α', Ψ₀', q', hq', β', Ψ', f1, D', f2, f3, f4, f5⟩ := c3 hx
  obtain ⟨F, T, g1, g2, g3⟩ := c1 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' e1 f1 e2 f2 e3 f3
  have hα : α ∈ W₁ := hd₁.invariant _ _ ⟨Ψ₀.symm⟩ (w1 hx)
  have hα' : α' ∈ W₁ := hd₁.invariant _ _ ⟨Ψ₀'.symm⟩ (w1 hx)
  -- `d₁` is carried by the second decomposition as well
  have h4 : D'.CarriesDiscs d₁ := by
    refine T.carriesDiscs hL (fun e he h => ?_) hd₁.natural hα' e4
    obtain ⟨⟨⟨b, z⟩, hz⟩, rfl⟩ := exists_endAt Ψ he
    intro h'
    have h3 := g1 ⟨b, z⟩ hz
    refine h ?_
    change (⟨b, (F b).φ (pieceAt Ψ b z).2⟩ : Σ b, (β' b).dom.S) ∈ D'.𝔓.A
    rw [show (F b).φ (pieceAt Ψ b z).2 = (pieceAt Ψ' b z).2 from h3]
    exact (g3.mem ⟨b, z⟩ hz).2 ((g2.mem ⟨b, z⟩ hz).1 h')
  have h5 : ∀ x ∈ α'.data.neg ∪ α'.data.pos, α'.data.IsTrivialCyl x → IsCylDisc α' x (d₁ α' x) := fun y hy hc => by
    let G : Building.Iso α' α := Ψ₀'.trans Ψ₀.symm
    rw [← hd₁.natural _ _ G hα' y hy]
    exact (e5 _ ((G.mem_free y).2 hy) ((Building.isTrivialCyl_iso G y).2 hc)).pull G
  have h6 := f2.eq_of_carriesDiscs h4 f4 h5 f5
  have h7 := hd₁.natural _ _ Ψ₀'.symm (w1 hx) ζ hζ
  have h8 := hd₂.natural _ _ Ψ₀'.symm (w2 hx) ζ hζ
  rw [← h7, ← h8, h6 _ ((Ψ₀'.symm.mem_free ζ).2 hζ)]

end SFT
