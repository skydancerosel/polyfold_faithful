import SFT.Orientation.FloorIso
import SFT.Orientation.ChartIndep

/-!
# The orientation of the operator of a floor and transitions between charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4 and Lecture 11.1.

Two descriptions of the same map are given, on surfaces `X` and `Y` with an isomorphism `e : X ≅ Y` and `(a, u) = (a' + c, u') ∘ e`. Each has its own embedding of the target, coordinates at the punctures, family of variations of the complex structure, points with constraints and anchors.
The derivative of a transition between two charts of the space of maps relates the variables `(v, ξ)` and `(v', ξ')` by

  `ξ'(e(y)) = g_y (ξ(y) + T(a, u) η(y) + r ∂_a)`, `∂̄ η = ½ i (A_v - e^* A'_{v'})`, `η = 0` at the punctures and at the nodal points,

`g_y` the change of the embedding, `r` a shift of the floors (`IsRelatedAlong` for `t = 0`).

* `DomainVar.SplitsOff.pull`, `holFields_pull`: two hypotheses for the composed data.
* **`floorSurfOr_transfer`**: every isomorphism with this property takes the orientation `floorSurfOr` for the data on `X` to the one for the data on `Y`, if the asymptotic markers at the punctures and the orders of the punctures correspond to each other. The map need not be holomorphic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

/-- A relation between `x` and `Θ x`, for the inverse. -/
theorem rel_symm {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [AddCommMonoid A] [AddCommMonoid B] [Module ℝ A] [Module ℝ B] (Θ : A ≃L[ℝ] B) {R : A → B → Prop} (h : ∀ x, R x (Θ x)) (z : B) : R (Θ.symm z) z := by
  have h1 := h (Θ.symm z)
  rwa [Θ.apply_symm_apply] at h1

section Var

variable {X Y : NodedSurface} (e : X.Iso Y) {Z' : Set Y.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem DomainVar.SplitsOff.pull [Nonempty X.S] [Nonempty Y.S] {𝒱' : DomainVar Y.j Z' V} {S : Set Y.S} (h : 𝒱'.SplitsOff S) : (𝒱'.pull e).SplitsOff (e.φ ⁻¹' S) := fun v => by
  obtain ⟨v', h1, h2⟩ := h v
  refine ⟨v', fun y hy => (isoHol e).pullΩ_eq_zero (h1 _ hy), fun y hy => ContinuousLinearMap.ext fun w => ?_⟩
  exact congrArg (fun L : E2 →L[ℝ] E2 => tf (isoHol e).g ((isoHol e).f y) (L (tf (isoHol e).f y w))) (h2 _ hy)

/-- Holomorphic vector fields with zeros correspond to each other. -/
theorem holFields_pull [Nonempty X.S] [Nonempty Y.S] (h : holFields Y.j Z' = ⊥) : holFields X.j (e.φ ⁻¹' Z') = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ => ?_
  obtain ⟨h1, h2⟩ := hξ
  let f := isoHol e.symm
  have k1 : f.pullV ξ ∈ Gamma0 Z' := f.pullV_mem (Z := e.φ ⁻¹' Z') (fun y hy => by change e.φ (e.φ.symm y) ∈ Z'; rwa [e.φ.apply_symm_apply]) h1
  have k2 : IsDbar Y.j (f.pullV ξ) (f.pullΩ (0 : Omega01 X.j)).val := f.isDbar_pull (X := X.conn) (X' := Y.conn) (A := (0 : Omega01 X.j)) h1.1 h2
  rw [map_zero] at k2
  have k3 : f.pullV ξ = 0 := (Submodule.eq_bot_iff _).1 h _ ⟨k1, k2⟩
  refine funext fun x => ?_
  have k4 : f.pullV ξ (e.φ x) = 0 := congrFun k3 _
  have k5 := f.tf_tg (e.φ x) (ξ (f.f (e.φ x)))
  rw [show tf f.g (f.f (e.φ x)) (ξ (f.f (e.φ x))) = 0 from k4, map_zero] at k5
  rw [show f.f (e.φ x) = x from e.φ.symm_apply_apply x] at k5
  exact k5.symm

end Var

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ} (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')
  {X Y : NodedSurface} (e : X.Iso Y) {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ}
  (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W.Γ] [Fintype W'.Γ]
  (D₀ : PunctChoice W J a u) (D₁ : PunctChoice W' J a' u') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {I : Type} [Fintype I] [DecidableEq I]

section Rel

variable (Z₀ : Set X.S) {Z : Set X.S} {Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar Y.j Z' V') (𝓁 : FloorLevels W I)

/-- **The variables `w` on `X` and `w'` on `Y` describe the same variation**, up to a vector field `η` with zeros in `Z₀` and a shift `r` of the floors; `t = 0` for the derivative of a transition. -/
def IsRelatedAlong (w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ) (t : ℝ) : Prop :=
  ∃ (r : I → ℝ) (η : X.S → E2), SmoothVectorField η ∧ (∀ x ∈ Z₀, η x = 0) ∧ IsDbar X.j η ((Complex.I / 2) • (𝒱.A w.1 - (isoHol e).pullΩ (𝒱'.A w'.1))).val ∧
    ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w'.2 =
      tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w.2 + (tanField Φ a u η y + (𝓁.shiftF ι r y - t • 𝓁.cylF ι r y)))

end Rel

include hu in
/-- On the fibres of the bundle `g_y` is injective. -/
theorem tanG_injOn {y : X.S} (hy : y ∉ W.pts) {w w' : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Φ (u y)) w = w) (hw' : 𝒜.aP (Φ (u y)) w' = w') (h1 : tanG e 𝒜 𝒜' u' y w = tanG e 𝒜 𝒜' u' y w') : w = w' := by
  obtain ⟨v, hv⟩ := exists_aP 𝒜 (u y) w
  obtain ⟨v', hv'⟩ := exists_aP 𝒜 (u y) w'
  rw [hw] at hv
  rw [hw'] at hv'
  have h2 : (w.1, tanMap E Φ' (u y) v) = (w'.1, tanMap E Φ' (u y) v') := (tanG_apply 𝒜 𝒜' hu hy _ _).symm.trans ((congrArg _ hv.symm).trans (h1.trans ((congrArg _ hv').trans (tanG_apply 𝒜 𝒜' hu hy _ _))))
  have h3 : v = v' := (𝒜'.injective_tan _) (Prod.mk.inj h2).2
  have h4 : w.1 = w'.1 := (Prod.mk.inj h2).1
  rw [hv, hv', h3, h4]

variable [Nonempty X.S] [Nonempty Y.S] {Z₀ Z : Set X.S} {Z₀' Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar Y.j Z' V') {𝓁 : FloorLevels W I} {𝓁' : FloorLevels W' I} {P P' : Type} [Fintype P] [Fintype P']
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]
  (𝒦 : PointCon 𝓁 ι P N) (𝒦' : PointCon 𝓁' ι' P' N') (hW : W.pts ⊆ Z) (hW' : W'.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ' a' u')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c₁ : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c₂ : ConstraintCut (𝒦'.conV 𝒜' h' D₁ hℓ m V') X₂)
  [DecidableEq W.Γ] [DecidableEq W'.Γ] {𝒪 : OrbitData W J a u} {𝒪' : OrbitData W' J a' u'} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m) (τ : Or (Orientation.zK (I → ℝ)))

omit [CompleteSpace V] [CompleteSpace V'] in
/-- The relation along `e` as a relation on `X`, for the data on `Y` composed with `e`. -/
theorem IsRelatedAlong.pull {w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ} {w'' : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {t : ℝ} (hw : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w w' t)
    (j1 : w''.1 = w'.1) (j2 : ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w'.2 = tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ y w''.2)) :
    IsRelated 𝒜 h D₀ (D₁.pullL hc hl ha hu) hℓ m Z₀ 𝒱 (𝒱'.pull e) 𝓁 w w'' t := by
  obtain ⟨r, η, k1, k2, k3, k4⟩ := hw
  refine ⟨r, η, k1, k2, ?_, fun y hy => ?_⟩
  · rw [← j1] at k3; exact k3
  · refine tanG_injOn 𝒜 𝒜' e hu hy (aP_fullEv 𝒜 h hℓ m _ _ hy) ?_ ((j2 y hy).symm.trans (k4 y hy))
    have a1 := aP_fullEv 𝒜 h hℓ m D₀ w.2 hy
    have a2 : 𝒜.aP (Φ (u y)) (tanField Φ a u η y) = tanField Φ a u η y := aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp)) _
    have a3 : 𝒜.aP (Φ (u y)) (𝓁.shiftF ι r y) = 𝓁.shiftF ι r y := aP_one 𝒜 _ _
    have a4 : 𝒜.aP (Φ (u y)) (𝓁.cylF ι r y) = 𝓁.cylF ι r y := by
      by_cases hy' : y ∈ 𝓁.cyl
      · rw [𝓁.cylF_mem r hy']; exact aP_one 𝒜 _ _
      · rw [𝓁.cylF_notMem r hy', map_zero]
    rw [map_add, map_add, map_sub, map_smul, a1, a2, a3, a4]

/-- **Transitions between charts preserve the orientation of the operator of a floor.** `M` is an isomorphism of the variables such that `M x` is related to `x`. The floors and the trivial cylinders correspond to each other, the families of variations split off the trivial cylinders, the sets of points
with zeros of the vector fields are `Z = Z₀ ∪ P` and `Z' = Z₀' ∪ P'`, the asymptotic markers at the punctures are the same and the orders of the punctures correspond to each other. The points `P`, `P'`, the anchors, the coordinates and the families are arbitrary. The isomorphism `T` of the targets is
`(T ζ)(e(y)) (Te v) = g_y (ζ(y) v)`. -/
theorem floorSurfOr_transfer (hfl : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y) (hcyl : ∀ y, e.φ y ∈ 𝓁'.cyl ↔ y ∈ 𝓁.cyl) (hs : 𝒱.SplitsOff 𝓁.cyl) (hs' : 𝒱'.SplitsOff 𝓁'.cyl) (hZ₀ : Z₀.Finite) (hWZ : W.pts ⊆ Z₀) (hZZ : e.φ ⁻¹' Z₀' = Z₀)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hP' : ∀ p, 𝒦'.pt p ∉ Z₀') (hol : holFields X.j Z = ⊥) (hol' : holFields Y.j Z' = ⊥)
    {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (𝒪'.φ ((along_map hc 𝒜 hl ha hu h h').pt x))) 0) {t : ℝ}
    (M : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) : X₂ →ₗ[ℝ] I → ℝ))
    (hM : ∀ x, IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁).incl x)) (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (M x))) t) :
    ∃ (T : (mapBundle 𝒜 h).sp ℓ hℓ m ≃L[ℝ] (mapBundle 𝒜' h').sp ℓ hℓ m) (hN : Orientation.Near M T (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁).op (floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).op),
      (∀ ζ, ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜' h').ev hℓ m (e.φ y) (T ζ) (e.D y v) = tanG e 𝒜 𝒜' u' y ((mapBundle 𝒜 h).ev hℓ m y ζ v)) ∧
      glue hN (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c₁ τ hU hn hn') = floorSurfOr 𝒜' h' D₁ hℓ m 𝒱' 𝒦' hW' ht' c₂ τ hU' hm hm' := by
  -- the data of `Y` composed with `e`
  let D₂ := D₁.pullL hc hl ha hu
  let 𝒦₂ := 𝒦'.pull hc 𝒜 𝒜' u'
  let 𝒱₂ := 𝒱'.pull e
  have ht₂ : 𝒦₂.IsTransversal Φ a u := 𝒦'.isTransversal_pull hc 𝒜 𝒜' hl ha hu h' ht'
  have hW₂ : W.pts ⊆ e.φ ⁻¹' Z' := fun x hx => hW' ((hc.pts x).1 hx)
  obtain ⟨c₃, -⟩ := ConstraintCut.exists_ofKer (𝒦₂.conV_surjective (V := V') 𝒜 h D₂ hℓ m ht₂)
  obtain ⟨T, Θ, hΘ, hT, h1, h2⟩ := floorSurfOr_iso 𝒜 𝒜' hc hl ha hu h h' D₁ hℓ m 𝒱' 𝒦' hW₂ hW' ht₂ ht' c₃ c₂ hU' hn hn' e₁ hm hm' τ
  have hZ₂ : e.φ ⁻¹' Z' = Z₀ ∪ range 𝒦₂.pt := by
    ext y
    rw [hZ', ← hZZ, preimage_union]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, (congrArg e.φ.symm hp).trans (e.φ.symm_apply_apply y)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, (e.φ.apply_symm_apply _).symm⟩
  have hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀ := fun p hp => hP' p (by
    rw [← hZZ] at hp
    have : e.φ (e.φ.symm (𝒦'.pt p)) ∈ Z₀' := hp
    rwa [e.φ.apply_symm_apply] at this)
  have hcyl₂ : (𝓁'.pull hc).cyl = 𝓁.cyl := ext hcyl
  have hs₂ : 𝒱₂.SplitsOff 𝓁.cyl := hcyl₂ ▸ hs'.pull e
  -- the comparison on `X`
  have hM₂ : ∀ x, IsRelated 𝒜 h D₀ D₂ hℓ m Z₀ 𝒱 𝒱₂ 𝓁 (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁).incl x)) (c₃.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₂ hℓ m 𝒱₂ 𝒦₂ hW₂ c₃).incl ((M.trans Θ.symm) x))) t := fun x => by
    have j := rel_symm Θ (R := fun x z => (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl z)).1 = (c₃.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₂ hℓ m 𝒱₂ 𝒦₂ hW₂ c₃).incl x)).1 ∧
      ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl z)).2 =
        tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) (D₂.fields 𝒜 h) hℓ y (c₃.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₂ hℓ m 𝒱₂ 𝒦₂ hW₂ c₃).incl x)).2)) h1 (M x)
    exact (hM x).pull 𝒜 𝒜' e hc hl ha hu h h' D₀ D₁ hℓ m 𝒱 𝒱' j.1.symm j.2
  obtain ⟨hN₂, h3⟩ := glue_of_related 𝒜 h 𝒪.hasOrbitEnds hℓ m (𝓁 := 𝓁) (𝓁' := 𝓁'.pull hc) (funext hfl) hcyl₂ 𝒱 𝒱₂ hW hW₂ ht ht₂ c₁ c₃ τ hs hs₂ hZ₀ hWZ hZ hZ₂ hP hP₂ hol (holFields_pull e hol') (M.trans Θ.symm) hM₂
  have hN : Orientation.Near M T (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁).op (floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).op :=
    near_congr₂ (hN₂.trans hΘ) (fun x => Θ.apply_symm_apply _) fun _ => rfl
  refine ⟨T, hN, hT, ?_⟩
  -- the coordinates with the same markers
  have h4 : mapOr 𝒜 h hℓ (hU'.pull hc 𝒜 hl ha hu h h') hn hn' = mapOr 𝒜 h hℓ hU hn hn' := mapOr_marker hn hn' hU (hU'.pull hc 𝒜 hl ha hu h h') hϑ
  have h5 := h3 (mapOr 𝒜 h hℓ hU hn hn')
  have h6 : floorSecOr 𝒜 h 𝒪.hasOrbitEnds D₂ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₃ τ (mapOr 𝒜 h hℓ hU hn hn') = floorSurfOr 𝒜 h D₂ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₃ τ (hU'.pull hc 𝒜 hl ha hu h h') hn hn' := congrArg (floorSecOr 𝒜 h 𝒪.hasOrbitEnds D₂ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₃ τ) h4.symm
  rw [← h2, ← h6, ← h5, glue_glue hN₂ hΘ (hN₂.trans hΘ)]
  exact Orientation.glue_congr _ _ (fun x => (Θ.apply_symm_apply _).symm) (fun _ => rfl) _

end SFT
