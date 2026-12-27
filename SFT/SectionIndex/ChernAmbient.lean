import SFT.Building.IndexGlueOrbit
import SFT.Orientation.FrameAsy

/-!
# The first Chern number does not depend on the embedding

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 8; preparation for the index formula at a building, where the first Chern number is a number of the building alone.

The linearized operator of a map into `ℝ × Q` is written with the help of a proper embedding `Φ : Q → ℝ^ι` and extensions `𝒜` of `J̃` and of the projections. The number `c₁` of `OrbitData` is defined with the bundle
`(a, u)^* T(ℝ × Q)` as a summand of the trivial bundle with fibre `ℝ × ℝ^ι`. Here it is compared for two embeddings.

* `Trans 𝒜 𝒜'`: a smooth map `T(w)` with `T(Φ(q)) = TΦ' ∘ TΦ⁻¹` on the tangent spaces; `exists_trans`.
* `OrbitData.c1_eq_frames`: `c₁` can be computed with arbitrary frames at the punctures with the given loops.
* `exists_frame_pair`: frames at a puncture for both embeddings which correspond to each other in the limit.
* **`OrbitData.c1_ambient`**: the numbers for `𝒜` and `𝒜'` are equal.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap SumV sumCS SmLoop sumSmLoop)
open SFT.EndSystem.EndBundle SFT.Global

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ}
  (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')

/-! ## 1. The change of the embedding -/

/-- **The change of the embedding**: a smooth family of linear maps which at `Φ(q)` is `(b, TΦ ξ) ↦ (b, TΦ' ξ)`, composed with the projection onto the tangent space. -/
structure Trans (𝒜 : Ambient J Φ) (_𝒜' : Ambient J Φ') where
  T : (ι → ℝ) → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι' → ℝ)
  smooth : ContDiff ℝ ∞ T
  tv : ∀ (q : Q) (b : ℝ) (ξ : E), T (Φ q) (b, tanMap E Φ q ξ) = (b, tanMap E Φ' q ξ)
  proj : ∀ (q : Q) v, T (Φ q) (𝒜.aP (Φ q) v) = T (Φ q) v

theorem exists_trans : Nonempty (Trans 𝒜 𝒜') := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨⟨fun _ => 0, contDiff_const, fun q => hQ.elim q, fun q => hQ.elim q⟩⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction 𝒜.emb
  obtain ⟨χ, O₁, a1, a2, a3, -, a5, a6, -⟩ := exists_contDiff_cutoff 𝒜.emb.isClosed_range hO (range_subset_iff.2 h1)
  let ρ : (ι → ℝ) → ι' → ℝ := fun y => χ y • Φ' (π y)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_cutoff_smul a1 hO a6 (𝒜'.emb.contMDiff.comp_contMDiffOn h3).contDiffOn
  have e : ρ ∘ Φ = Φ' := funext fun q => by
    change χ (Φ q) • Φ' (π (Φ q)) = Φ' q
    rw [a5 _ (a3 (mem_range_self q)), one_smul, h2]
  have hd : ∀ (q : Q) (ξ : E), fderiv ℝ ρ (Φ q) (tanMap E Φ q ξ) = tanMap E Φ' q ξ := fun q ξ => by
    have d1 := ((hρ.differentiable (by simp) (Φ q)).hasFDerivAt.hasMFDerivAt).comp q (𝒜.hasMFDerivAt_emb q)
    rw [e] at d1
    exact (congrArg (fun L : E →L[ℝ] (ι' → ℝ) => L ξ) (hasMFDerivAt_unique (𝒜'.hasMFDerivAt_emb q) d1)).symm
  let T₀ : (ι → ℝ) → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι' → ℝ) := fun w => (ContinuousLinearMap.inl ℝ ℝ (ι' → ℝ)) ∘L (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)) +
    (ContinuousLinearMap.inr ℝ ℝ (ι' → ℝ)) ∘L (fderiv ℝ ρ w ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))
  have h0 : ∀ (q : Q) (b : ℝ) (ξ : E), T₀ (Φ q) (b, tanMap E Φ q ξ) = (b, tanMap E Φ' q ξ) := fun q b ξ => by
    change ((b, 0) : ℝ × (ι' → ℝ)) + (0, fderiv ℝ ρ (Φ q) (tanMap E Φ q ξ)) = _
    rw [hd, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨⟨fun w => T₀ w ∘L 𝒜.aP w, ?_, fun q b ξ => ?_, fun q v => ?_⟩⟩
  · exact (contDiff_const.add (contDiff_const.clm_comp ((hρ.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const))).clm_comp 𝒜.contDiff_aP
  · exact (congrArg (T₀ (Φ q)) (𝒜.aP_tv b ξ)).trans (h0 q b ξ)
  · exact congrArg (T₀ (Φ q)) (𝒜.aP_aP v)

namespace Trans

variable {𝒜 𝒜'} (𝒯 : Trans 𝒜 𝒜') (𝒮 : Trans 𝒜' 𝒜) {q : Q}

/-- The two changes are inverse to each other on the tangent spaces. -/
lemma left (v : ℝ × (ι → ℝ)) : 𝒮.T (Φ' q) (𝒯.T (Φ q) v) = 𝒜.aP (Φ q) v := by
  obtain ⟨b, ξ, h⟩ := 𝒜.exists_tv (q := q) v
  rw [← 𝒯.proj, h]
  exact (congrArg (𝒮.T (Φ' q)) (𝒯.tv q b ξ)).trans (𝒮.tv q b ξ)

lemma aP (v : ℝ × (ι → ℝ)) : 𝒜'.aP (Φ' q) (𝒯.T (Φ q) v) = 𝒯.T (Φ q) v := by
  obtain ⟨b, ξ, h⟩ := 𝒜.exists_tv (q := q) v
  have h1 : 𝒯.T (Φ q) v = (b, tanMap E Φ' q ξ) := by rw [← 𝒯.proj, h]; exact 𝒯.tv q b ξ
  rw [h1]
  exact 𝒜'.aP_tv b ξ

/-- They are complex linear. -/
lemma aK (v : ℝ × (ι → ℝ)) : 𝒜'.aK (Φ' q) (𝒯.T (Φ q) v) = 𝒯.T (Φ q) (𝒜.aK (Φ q) v) := by
  obtain ⟨b, ξ, h⟩ := 𝒜.exists_tv (q := q) v
  have h1 : 𝒯.T (Φ q) v = (b, tanMap E Φ' q ξ) := by rw [← 𝒯.proj, h]; exact 𝒯.tv q b ξ
  have h2 : 𝒜.aK (Φ q) v = ((J.Jtilde q (b, ξ)).1, tanMap E Φ q (J.Jtilde q (b, ξ)).2) := by
    change 𝒜.A (Φ q) (𝒜.aP (Φ q) v) = _
    rw [h]; exact 𝒜.ext_A q b ξ
  have h3 : 𝒜'.aK (Φ' q) (b, tanMap E Φ' q ξ) = ((J.Jtilde q (b, ξ)).1, tanMap E Φ' q (J.Jtilde q (b, ξ)).2) :=
    (congrArg (𝒜'.A (Φ' q)) (𝒜'.aP_tv b ξ)).trans (𝒜'.ext_A q b ξ)
  rw [h1, h2, h3]
  exact (𝒯.tv q _ _).symm

section Orbit

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₁ : ComplexStr F} {P : PeriodicOrbit E Q} {ψ : SpecialCoord J J₁}

/-- **The frames over a periodic orbit correspond to each other.** -/
lemma oG (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) (r : ℝ) (v : SumV F) : 𝒯.T (Φ (ψ.loop (r : S¹))) (SFT.oG 𝒜 P ψ r v) = SFT.oG 𝒜' P ψ r v := by
  rw [SFT.oG, SFT.oG, SFT.Fredholm.orbG_apply 𝒜 hP hψ, SFT.Fredholm.orbG_apply 𝒜' hP hψ, show (P.k * 0 + r : ℝ) = r by ring]
  exact 𝒯.tv _ _ _

end Orbit

/-! ## 2. The frame of the bundle on the surface -/

variable {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts)

include h in
/-- The change of the embedding along the map is a coefficient. -/
lemma coeff : (W.addP hZ hd).IsCoeff fun y => 𝒯.T (Φ (u y)) := isCoeff_addP hZ hd (h.coeff 𝒜 𝒯.smooth)

/-- The behaviour of a product at a nodal point. -/
lemma _root_.SFT.endClass_comp_clm {V₁ V₂ V₃ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [FiniteDimensional ℝ V₃] {d : ℕ → ℝ} {f : ℝ × ℝ → V₂ →L[ℝ] V₃} {g : ℝ × ℝ → V₁ →L[ℝ] V₂} {f₀ : V₂ →L[ℝ] V₃} {g₀ : V₁ →L[ℝ] V₂} (hf : BddEnd f) (hg : BddEnd g)
    (cf : ∀ k m, 2 ≤ k → EndClass k (d m) f f₀) (cg : ∀ k m, 2 ≤ k → EndClass k (d m) g g₀) (k m : ℕ) : EndClass k (d m) (fun p => f p ∘L g p) (f₀ ∘L g₀) := by
  have a1 : Asy d f fun _ => f₀ := ⟨hf, .const _, fun k m => P1WiEnd.mono (le_max_left k 2) (cf (max k 2) m (le_max_right k 2))⟩
  have a2 : Asy d g fun _ => g₀ := ⟨hg, .const _, fun k m => P1WiEnd.mono (le_max_left k 2) (cg (max k 2) m (le_max_right k 2))⟩
  exact (a1.comp a2).cls k m

/-- **The image of a frame** under the change of the embedding. -/
def surfFrame (𝒢 : SurfFrame (CxE n) ((mapBundle 𝒜 h).addP hZ hd)) : SurfFrame (CxE n) ((mapBundle 𝒜' h).addP hZ hd) where
  G y := 𝒯.T (Φ (u y)) ∘L 𝒢.G y
  L y := 𝒢.L y ∘L 𝒮.T (Φ' (u y))
  G_coeff := (𝒯.coeff h hZ hd).comp 𝒢.G_coeff
  L_coeff := 𝒢.L_coeff.comp (𝒮.coeff h hZ hd)
  inv y hy v := by
    change 𝒢.L y (𝒮.T (Φ' (u y)) (𝒯.T (Φ (u y)) (𝒢.G y v))) = v
    rw [𝒯.left 𝒮]
    exact (𝒢.L_P hy _).trans (𝒢.inv y hy v)
  proj y hy v := by
    change 𝒯.T (Φ (u y)) (𝒢.G y (𝒢.L y (𝒮.T (Φ' (u y)) v))) = 𝒜'.aP (Φ' (u y)) v
    rw [𝒢.proj y hy]
    exact (𝒯.proj _ _).trans (𝒮.left 𝒯 v)
  cplx y hy v := by
    change 𝒜'.aK (Φ' (u y)) (𝒯.T (Φ (u y)) (𝒢.G y v)) = 𝒯.T (Φ (u y)) (𝒢.G y (Complex.I • v))
    rw [𝒯.aK, ← 𝒢.cplx y hy]; rfl
  lim_G x hx hΓ := by
    obtain ⟨φ, hφ, h1⟩ := 𝒢.lim_G x hx hΓ
    obtain ⟨φ', hφ', h2⟩ := h.lim_node 𝒜 (node_addP hZ hd hx hΓ).1 (node_addP hZ hd hx hΓ).2
    exact ⟨φ, hφ, fun k m _ => endClass_comp_clm ((𝒯.coeff h hZ hd).bdd x hx φ hφ) (𝒢.G_coeff.bdd x hx φ hφ) (fun k m _ => NodedSurface.endClass_change (f := fun y => 𝒯.T (Φ (u y))) hφ' hφ (h2 𝒯.smooth k m)) h1 k m⟩
  lim_L x hx hΓ := by
    obtain ⟨φ, hφ, h1⟩ := 𝒢.lim_L x hx hΓ
    obtain ⟨φ', hφ', h2⟩ := h.lim_node 𝒜' (node_addP hZ hd hx hΓ).1 (node_addP hZ hd hx hΓ).2
    exact ⟨φ, hφ, fun k m _ => endClass_comp_clm (𝒢.L_coeff.bdd x hx φ hφ) ((𝒮.coeff h hZ hd).bdd x hx φ hφ) h1 (fun k m _ => NodedSurface.endClass_change (f := fun y => 𝒮.T (Φ' (u y))) hφ' hφ (h2 𝒮.smooth k m)) k m⟩
  pair_G x y hxy := by rw [h.pair x y hxy, 𝒢.pair_G x y hxy]
  pair_L x y hxy := by rw [h.pair x y hxy, 𝒢.pair_L x y hxy]

end Trans

/-! ## 3. The frames at the punctures -/

/-- A unitary loop for an equal complex structure. -/
lemma exists_loop_cast {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ J₀' : ComplexStr V} (e : J₀ = J₀') (β : UnitaryLoop J₀) (hβ : β.IsSmooth) :
    ∃ β' : UnitaryLoop J₀', β'.IsSmooth ∧ (∀ t, β'.U t = β.U t) ∧ maslov (spLoop β') = maslov (spLoop β) := by
  subst e; exact ⟨β, hβ, fun _ => rfl, rfl⟩

namespace OrbitData

variable {𝒜} {a : X.S → ℝ} {u : X.S → Q} (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u) {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts)

variable (𝒜) in
/-- **A frame at a puncture or an additional point** with the loop given by `𝒪`. -/
structure IsFrameAt (x : (W.addP hZ hd).Γ) (Θ : ((mapBundle 𝒜 h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)) : Prop where
  at_x : Θ.x = x.1
  mem : Θ.x ∈ Θ.U
  J_eq : Θ.J₀ = sumCS (stdCS (n - 1))
  loop_Γ : ∀ hx : x.1 ∈ W.Γ, Θ.loop = 𝒪.loop ⟨x.1, hx⟩
  loop_Z : x.1 ∈ Z → Θ.loop = Mdl.zeroLoop _

variable (𝒜) in
/-- The frames at all punctures. -/
def mkFrames {Θ : ∀ _ : (W.addP hZ hd).Γ, ((mapBundle 𝒜 h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)} (hΘ : ∀ x, 𝒪.IsFrameAt 𝒜 h hZ hd x (Θ x)) :
    ((mapBundle 𝒜 h).addP hZ hd).PunctureFrames (mapTerm 𝒜 a u) where
  V _ := SumV (GWMemoir.StdE (n - 1))
  Φ := Θ
  at_x x := (hΘ x).at_x
  mem x := (hΘ x).mem

/-- **The first Chern number can be computed with every system of frames with these loops.** -/
theorem c1_eq_frames [Nonempty X.S] [Fintype (W.addP hZ hd).Γ] (hc : ∀ z : X.S, ∃ x ∈ (W.addP hZ hd).Γ, z ∈ connectedComponent x)
    {Θ : ∀ _ : (W.addP hZ hd).Γ, ((mapBundle 𝒜 h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)} (hΘ : ∀ x, 𝒪.IsFrameAt 𝒜 h hZ hd x (Θ x))
    (𝒢 : GlobalFrame (CxE n) (𝒪.mkFrames 𝒜 h hZ hd hΘ)) : 𝒪.c1 𝒜 h = 𝒢.chern := by
  let _ : Fintype W.Γ := W.finite.fintype
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : (W.addP hZ hd).Γ, ε < (W.addP hZ hd).w 1 x.1 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : (W.addP hZ hd).Γ, ε < (W.addP hZ hd).w 1 x.1 := Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds ((W.addP hZ hd).w_pos 1 x.1))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  rw [𝒪.c1_eq_chernP 𝒜 h hZ hd hc, chernP]
  have h1 := chern_change (isMatched_addP hZ hd (isMatched_mapBundle 𝒜 h)) (isZeroOrder_addP hZ hd (isZeroOrder_mapTerm 𝒜 h))
    ((values_addP hZ hd (values_mapBundle 𝒜 h)).exists_globalFrame (𝒪.framesP 𝒜 h hZ hd) hc).some 𝒢 hε fun x hx => hε' ⟨x, hx⟩
  have h2 : ∀ x, czE ((𝒪.framesP 𝒜 h hZ hd).Φ x).J₀ ((𝒪.framesP 𝒜 h hZ hd).Φ x).loop ε = czE ((𝒪.mkFrames 𝒜 h hZ hd hΘ).Φ x).J₀ ((𝒪.mkFrames 𝒜 h hZ hd hΘ).Φ x).loop ε := fun x => by
    obtain ⟨-, -, a1, a2, a3⟩ := (𝒪.exists_frameP 𝒜 h hZ hd x).choose_spec
    have b1 : ((𝒪.framesP 𝒜 h hZ hd).Φ x).J₀ = ((𝒪.mkFrames 𝒜 h hZ hd hΘ).Φ x).J₀ := a1.trans (hΘ x).J_eq.symm
    have b2 : ((𝒪.framesP 𝒜 h hZ hd).Φ x).loop = ((𝒪.mkFrames 𝒜 h hZ hd hΘ).Φ x).loop := by
      rcases x.2 with hx | hx
      · exact (a2 hx).trans ((hΘ x).loop_Γ hx).symm
      · exact (a3 hx).trans ((hΘ x).loop_Z hx).symm
    rw [b1, b2]; rfl
  rw [Finset.sum_congr rfl fun x _ => h2 x] at h1
  linarith

/-- **Frames for both embeddings at a puncture or an additional point**, in the same coordinate, which correspond to each other in the limit. -/
theorem exists_frame_pair (𝒯 : Trans 𝒜 𝒜') (𝒮 : Trans 𝒜' 𝒜) (x : (W.addP hZ hd).Γ) :
    ∃ (Θ : ((mapBundle 𝒜 h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)) (Θ' : ((mapBundle 𝒜' h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜' a u)),
      𝒪.IsFrameAt 𝒜 h hZ hd x Θ ∧ 𝒪.IsFrameAt 𝒜' h hZ hd x Θ' ∧ Θ'.φ = Θ.φ ∧
        Asy (fun m => W.w m x.1) (fun p => Θ'.Λ' (X.polar Θ.φ p) ∘L (𝒯.T (Φ (u (X.polar Θ.φ p))) ∘L Θ.Λ (X.polar Θ.φ p))) fun _ => ContinuousLinearMap.id ℝ _ := by
  have hA := isZeroOrder_mapTerm 𝒜 h
  have hA' := isZeroOrder_mapTerm 𝒜' h
  have hw : ∀ m, 0 ≤ W.w m x.1 := fun m => (W.w_pos m x.1).le
  have key : ∀ (Ψ : ((mapBundle 𝒜 h).addP hZ hd).AsymForm (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u) x.1) (Ψ' : ((mapBundle 𝒜' h).addP hZ hd).AsymForm (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜' a u) x.1)
      (τ : ℝ → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι' → ℝ)), Ψ'.φ = Ψ.φ → Ψ.J₀ = sumCS (stdCS (n - 1)) → Ψ'.J₀ = sumCS (stdCS (n - 1)) → (∀ hx : x.1 ∈ W.Γ, Ψ.S = (𝒪.loop ⟨x.1, hx⟩).1 ∧ Ψ'.S = (𝒪.loop ⟨x.1, hx⟩).1) →
      (x.1 ∈ Z → Ψ.S = 0 ∧ Ψ'.S = 0) → Asy (fun m => W.w m x.1) (fun p => 𝒯.T (Φ (u (X.polar Ψ.φ p)))) (fun p => τ p.2) → (∀ t v, Ψ'.L t (τ t (Ψ.G t v)) = v) →
      ∃ (Θ : ((mapBundle 𝒜 h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)) (Θ' : ((mapBundle 𝒜' h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜' a u)),
        𝒪.IsFrameAt 𝒜 h hZ hd x Θ ∧ 𝒪.IsFrameAt 𝒜' h hZ hd x Θ' ∧ Θ'.φ = Θ.φ ∧
          Asy (fun m => W.w m x.1) (fun p => Θ'.Λ' (X.polar Θ.φ p) ∘L (𝒯.T (Φ (u (X.polar Θ.φ p))) ∘L Θ.Λ (X.polar Θ.φ p))) fun _ => ContinuousLinearMap.id ℝ _ := by
    intro Ψ Ψ' τ hφ b1 b1' b2 b3 b4 b5
    have hx : x.1 ∈ (W.addP hZ hd).pts := Or.inl x.2
    obtain ⟨Θ, c1, c2, c3, c4, c5, c6, -⟩ := Ψ.exists_frame_asy (isZeroOrder_addP hZ hd hA) hx
    obtain ⟨Θ', d1, d2, d3, d4, d5, -, d7⟩ := Ψ'.exists_frame_asy (isZeroOrder_addP hZ hd hA') hx
    refine ⟨Θ, Θ', ⟨c1, c2, c3.trans b1, fun hx => Subtype.ext (c4.trans (b2 hx).1), fun hz => Subtype.ext (c4.trans (b3 hz).1)⟩,
      ⟨d1, d2, d3.trans b1', fun hx => Subtype.ext (d4.trans (b2 hx).2), fun hz => Subtype.ext (d4.trans (b3 hz).2)⟩, d5.trans (hφ.trans c5.symm), ?_⟩
    rw [c5]
    have e1 : Asy (fun m => W.w m x.1) (fun p => Θ.Λ (X.polar Ψ.φ p)) fun p => Ψ.G p.2 := by
      refine ⟨?_, bddEnd_loop Ψ.smooth_G Ψ.per_G, c6⟩
      have := Θ.bdd (by rw [c1]; exact hx)
      rwa [c5] at this
    have e2 : Asy (fun m => W.w m x.1) (fun p => Θ'.Λ' (X.polar Ψ.φ p)) fun p => Ψ'.L p.2 := by
      refine ⟨?_, bddEnd_loop Ψ'.smooth_L Ψ'.per_L, fun k m => ?_⟩
      · have := Θ'.bdd' (by rw [d1]; exact hx)
        rwa [d5, hφ] at this
      · have := d7 k m
        rwa [hφ] at this
    exact (e2.comp (b4.comp e1)).congr (s := 0) (fun _ _ => rfl) fun p _ => ContinuousLinearMap.ext fun v => b5 p.2 v
  by_cases hx : x.1 ∈ W.Γ
  · obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := 𝒪.exists_asymForm_eq 𝒜 h ⟨x.1, hx⟩
    obtain ⟨Ψ', h1', h2', h3', h4', h5'⟩ := 𝒪.exists_asymForm_eq 𝒜' h ⟨x.1, hx⟩
    have hz : x.1 ∉ Z := fun hz => disjoint_left.1 (disjoint_punct hd) hx hz
    have hE := 𝒪.end_ ⟨x.1, hx⟩
    have hu := (h.eventually x.1).2
    have hF := 𝒪.isFor ⟨x.1, hx⟩
    have e : ∀ t : ℝ, (𝒪.ψ ⟨x.1, hx⟩).loop ((𝒪.sk ⟨x.1, hx⟩ * t : ℝ) : S¹) = (𝒪.γ ⟨x.1, hx⟩).1 ((𝒪.ε ⟨x.1, hx⟩ * (𝒪.P ⟨x.1, hx⟩).k * t : ℝ) : S¹) := fun t => by rw [𝒪.hψ]; rfl
    refine key (Ψ.addP hZ hd) (Ψ'.addP hZ hd) (fun t => 𝒯.T (Φ ((𝒪.γ ⟨x.1, hx⟩).1 ((𝒪.ε ⟨x.1, hx⟩ * (𝒪.P ⟨x.1, hx⟩).k * t : ℝ) : S¹)))) (h3'.trans h3.symm) h1 h1' (fun _ => ⟨h2, h2'⟩) (fun h' => absurd h' hz) ?_ fun t v => ?_
    · change Asy _ (fun p => 𝒯.T (Φ (u (X.polar Ψ.φ p)))) _
      rw [h3]
      exact (hE.end_.asy_emb 𝒜 hu).comp_loop (w := fun t => Φ ((𝒪.γ ⟨x.1, hx⟩).1 ((𝒪.ε ⟨x.1, hx⟩ * (𝒪.P ⟨x.1, hx⟩).k * t : ℝ) : S¹))) (hE.end_.smooth_loop 𝒜) hE.end_.per_loop 𝒯.smooth
    · change Ψ'.L t (𝒯.T _ (Ψ.G t v)) = v
      rw [h4, h5', ← e]
      beta_reduce
      rw [𝒯.oG hE.reeb hF, oL_oG 𝒜' hE.reeb hF]
  · have hz : x.1 ∈ Z := x.2.resolve_left hx
    have hzp := notMem_pts hd hz
    have hV : Global.IsCxMap (CxE n) ((mapBundle 𝒜 h).K x.1) := isCxMap_aK 𝒜 _
    set J₀ := sumCS (stdCS (n - 1))
    obtain ⟨g₀, a1, a2⟩ := Global.exists_fib hV
    obtain ⟨e, he⟩ := Global.exists_cx_equiv (CxE n) (J₀.J : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] _) J₀.sq (by rw [J₀.finrank_eq, cdim_sum 𝒪])
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x.1
    set g : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ) := g₀ ∘L (e : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] CxE n)
    set l : ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1)) := (e.symm : CxE n →L[ℝ] SumV (GWMemoir.StdE (n - 1))) ∘L Global.lInv g₀ ((mapBundle 𝒜 h).K x.1)
    have hKg : ∀ v, 𝒜.aK (Φ (u x.1)) (g v) = g (J₀.J v) := fun v => by
      change (mapBundle 𝒜 h).K x.1 (g₀ (e v)) = g₀ (e (J₀.J v))
      rw [a2, he]
    have hgl : ∀ v, g (l v) = 𝒜.aP (Φ (u x.1)) v := fun v => by
      change g₀ (e (e.symm _)) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (Global.lInv_right hV a1 a2 v).trans (by rw [(mapBundle 𝒜 h).K_K _ hzp, neg_neg]; rfl)
    have hlg : ∀ v, l (g v) = v := fun v => by
      change e.symm (Global.lInv g₀ ((mapBundle 𝒜 h).K x.1) (g₀ (e v))) = v
      exact (congrArg e.symm (Global.lInv_left a1 a2 (e v))).trans (e.symm_apply_apply v)
    have hlP : ∀ v, l (𝒜.aP (Φ (u x.1)) v) = l v := fun v => by rw [← hgl, hlg]
    obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_asymForm_const (B := mapBundle 𝒜 h) hZ hd hzp hA J₀ hφ (g := g) (l := l) hKg hgl hlg
    obtain ⟨Ψ', h1', h2', h3', h4', h5'⟩ := exists_asymForm_const (B := mapBundle 𝒜' h) hZ hd hzp hA' J₀ hφ (g := 𝒯.T (Φ (u x.1)) ∘L g) (l := l ∘L 𝒮.T (Φ' (u x.1)))
      (fun v => by
        change 𝒜'.aK (Φ' (u x.1)) (𝒯.T (Φ (u x.1)) (g v)) = 𝒯.T (Φ (u x.1)) (g (J₀.J v))
        rw [𝒯.aK, hKg])
      (fun v => by
        change 𝒯.T (Φ (u x.1)) (g (l (𝒮.T (Φ' (u x.1)) v))) = 𝒜'.aP (Φ' (u x.1)) v
        rw [hgl, 𝒯.proj, 𝒮.left 𝒯])
      fun v => by
        change l (𝒮.T (Φ' (u x.1)) (𝒯.T (Φ (u x.1)) (g v))) = v
        rw [𝒯.left 𝒮, hlP, hlg]
    have hs : SmNear (fun y => 𝒯.T (Φ (u y))) x.1 := smNear_coeff (h.coeff 𝒜 𝒯.smooth) hzp
    refine key Ψ Ψ' (fun _ => 𝒯.T (Φ (u x.1))) (h3'.trans h3.symm) h1 h1' (fun h' => absurd h' hx) (fun _ => ⟨h2, h2'⟩) ?_ fun t v => ?_
    · rw [h3]
      exact ⟨hs.bddEnd hφ, .const _, fun k m => hs.end_sub hφ k (hw m) (W.lt m x.1)⟩
    · rw [h4, h5']
      change l (𝒮.T (Φ' (u x.1)) (𝒯.T (Φ (u x.1)) (g v))) = v
      rw [𝒯.left 𝒮, hlP, hlg]

/-! ## 4. The comparison -/

include h in
/-- The limit of the frame on the surface at a puncture, after the change of the embedding. -/
theorem lim_frame_pair (𝒯 : Trans 𝒜 𝒜') (x : (W.addP hZ hd).Γ) {Θ : ((mapBundle 𝒜 h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)}
    {Θ' : ((mapBundle 𝒜' h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜' a u)} (hΘ : 𝒪.IsFrameAt 𝒜 h hZ hd x Θ) (hφ : Θ'.φ = Θ.φ)
    (hasy : Asy (fun m => W.w m x.1) (fun p => Θ'.Λ' (X.polar Θ.φ p) ∘L (𝒯.T (Φ (u (X.polar Θ.φ p))) ∘L Θ.Λ (X.polar Θ.φ p))) fun _ => ContinuousLinearMap.id ℝ _)
    (𝒢 : SurfFrame (CxE n) ((mapBundle 𝒜 h).addP hZ hd)) (e : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] CxE n) {β : UnitaryLoop Θ.J₀} (hβ : β.IsSmooth) {β' : UnitaryLoop Θ'.J₀} (b2 : ∀ t, β'.U t = β.U t)
    (hlim : ∀ k m, P1WiEnd k (W.w m x.1) fun p => Θ.Λ' (X.polar Θ.φ p) ∘L (𝒢.G (X.polar Θ.φ p) ∘L e) - β.U (p.2 : S¹)) (k m : ℕ) :
    P1WiEnd k (W.w m x.1) fun p => Θ'.Λ' (X.polar Θ'.φ p) ∘L ((𝒯.T (Φ (u (X.polar Θ'.φ p))) ∘L 𝒢.G (X.polar Θ'.φ p)) ∘L e) - β'.U (p.2 : S¹) := by
  rw [hφ]
  have hx : x.1 ∈ (W.addP hZ hd).pts := Or.inl x.2
  have hol : X.IsHolChart Θ.φ x.1 := hΘ.at_x ▸ Θ.hφ
  have c1 : BddEnd fun p => Θ.Λ' (X.polar Θ.φ p) ∘L (𝒢.G (X.polar Θ.φ p) ∘L e) :=
    (Θ.bdd' (by rw [hΘ.at_x]; exact hx)).bilin (ContinuousLinearMap.compL ℝ _ _ _) ((𝒢.G_coeff.bdd x.1 hx _ hol).bilin (ContinuousLinearMap.compL ℝ _ _ _) (.const e))
  have c2 : Asy (fun m => W.w m x.1) (fun p => Θ.Λ' (X.polar Θ.φ p) ∘L (𝒢.G (X.polar Θ.φ p) ∘L e)) fun p => β.U (p.2 : S¹) :=
    ⟨c1, bddEnd_loop hβ fun t => by rw [AddCircle.coe_add_period], fun k m => hlim k m⟩
  obtain ⟨s, hs⟩ := hol.exists_polar_mem (inter_mem (nhdsWithin_le_nhds (Θ.isOpen.mem_nhds (hΘ.at_x ▸ hΘ.mem))) (EndSystem.eventually_ne_notMem (W := W.addP hZ hd) x.1))
  refine ((hasy.comp c2).cls k m).congr (s₁ := s) fun p hp => ?_
  obtain ⟨-, q1, q2⟩ := hs p hp
  rw [b2]
  refine congrArg₂ (· - ·) (ContinuousLinearMap.ext fun v => ?_) (ContinuousLinearMap.id_comp _)
  change Θ'.Λ' _ (𝒯.T _ (Θ.Λ _ (Θ.Λ' _ (𝒢.G _ (e v))))) = Θ'.Λ' _ (𝒯.T _ (𝒢.G _ (e v)))
  rw [Θ.proj _ q1 q2]
  exact congrArg _ (𝒯.proj _ _)

variable (𝒜) in
/-- **The first Chern number does not depend on the embedding** of `Q` and on the extensions. -/
theorem c1_ambient [Nonempty X.S] : 𝒪.c1 𝒜 h = 𝒪.c1 𝒜' h := by
  classical
  obtain ⟨𝒯⟩ := exists_trans 𝒜 𝒜'
  obtain ⟨𝒮⟩ := exists_trans 𝒜' 𝒜
  obtain ⟨Z, hZ, hd, hc, -⟩ := exists_regular_points W
  let _ : Fintype (W.addP hZ hd).Γ := (W.addP hZ hd).finite.fintype
  choose Θ Θ' hΘ hΘ' hφ hasy using fun x => 𝒪.exists_frame_pair (𝒜 := 𝒜) 𝒜' h hZ hd 𝒯 𝒮 x
  obtain ⟨𝒢⟩ := (values_addP hZ hd (values_mapBundle 𝒜 h)).exists_globalFrame (𝒪.mkFrames 𝒜 h hZ hd hΘ) hc
  have hJ : ∀ x, (Θ x).J₀ = (Θ' x).J₀ := fun x => (hΘ x).J_eq.trans (hΘ' x).J_eq.symm
  choose β' b1 b2 b3 using fun x => exists_loop_cast (hJ x) (𝒢.β x) (𝒢.smooth_β x)
  let 𝒢' : GlobalFrame (CxE n) (𝒪.mkFrames 𝒜' h hZ hd hΘ') :=
    { toSurfFrame := 𝒯.surfFrame 𝒮 h hZ hd 𝒢.toSurfFrame
      e := 𝒢.e
      e_cplx := fun x v => by
        change 𝒢.e x ((Θ' x).J₀.J v) = _
        rw [← hJ x]; exact 𝒢.e_cplx x v
      β := β'
      smooth_β := b1
      lim := fun x => 𝒪.lim_frame_pair 𝒜' h hZ hd 𝒯 x (hΘ x) (hφ x) (hasy x) 𝒢.toSurfFrame (𝒢.e x).toContinuousLinearMap (𝒢.smooth_β x) (b2 x) (𝒢.lim x) }
  rw [𝒪.c1_eq_frames h hZ hd hc hΘ 𝒢, 𝒪.c1_eq_frames h hZ hd hc hΘ' 𝒢']
  exact congrArg Neg.neg (Finset.sum_congr rfl fun x _ => (b3 x).symm)

end OrbitData

end SFT
