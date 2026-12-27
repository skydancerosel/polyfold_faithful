import SFT.Perturbation.UniqueSurfacesAnchor
import SFT.Perturbation.SameShapeRatio

/-!
# Uniqueness of the decomposition for given discs

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

* `JoinedFamily.Placed.Agree`: the parameters of the pieces agree, and there are isomorphisms `F_b` of the pieces with `F_b[y] = [y]` and `Θ' ∘ F_b = Ξ ∘ Θ`.
* **`JoinedFamily.exists_agree`**: near the centre and near the identity this holds for any two exact decompositions with the same parameter `λ` of the discs, of large depths which may be different.
* `JoinedFamily.Placed.Agree.surfaceIso`: for equal depths this gives a `SurfaceIso`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L L' : ℝ} {d d' : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}

/-- A building with one floor in a chart with one floor. -/
theorem top_of_iso {Y : ChartData δ} (h : Y.B.top = 0) {y : Y.Sp 0} (hy : y ∈ Y.O) {γ : Building H 3 (δ.δ 0).δ} (Ψ : Building.Iso γ (Y.glued y hy)) : γ.data.top = 0 := by
  refine Ψ.top.symm.trans ?_
  rw [ChartData.glued_top hy]
  exact Nat.le_zero.1 ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin, h]))

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}
  {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l l₀ : Λ₀} {M ε σ : ℝ}

/-- **The two decompositions agree.** -/
structure Placed.Agree {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}
    (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (Ξ : Building.Iso α α') (F : ∀ b, (β b).dom.Iso (β' b).dom) : Prop where
  par : ∀ b, (Xb b).𝓕.famPar (q b) = (Xb b).𝓕.famPar (q' b)
  iso : ∀ b w, (F b).φ ((Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w)
  rep : ∀ b z, (F b).φ (pieceAt Ψ b z).2 = (pieceAt Ψ' b z).2
  comp : ∀ b (s : (β b).dom.S), (⟨b, s⟩ : Σ b, (β b).dom.S) ∈ 𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ → (⟨b, (F b).φ s⟩ : Σ b, (β' b).dom.S) ∈ 𝔡'.𝔓.dom (endDiscs 𝔡'.φ) 𝔡'.r univ → 𝔡'.Θ ⟨b, (F b).φ s⟩ = Ξ.φ.φ (𝔡.Θ ⟨b, s⟩)

/-- The isomorphisms of the pieces respect the representatives, if the parameters are the same. -/
theorem iso_rep {j : ∀ b, ∀ o : ParOf (Xb b), (NodedSurface.sigma (Xb b).Y).S → (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ o))).S} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))} {b : p.floorPieces}
    {θ : (multi ((𝓙.𝓕' b).T.member (𝓙.pieceParam tr q b))).Iso (β b).dom} {θ' : (multi ((𝓙.𝓕' b).T.member (𝓙.pieceParam tr q' b))).Iso (β' b).dom} (h : ∀ z, (pieceAt Ψ b z).2 = θ.φ (j b ((Xb b).𝓕.famPar (q b)) z)) (h' : ∀ z, (pieceAt Ψ' b z).2 = θ'.φ (j b ((Xb b).𝓕.famPar (q' b)) z))
    (e : (Xb b).𝓕.famPar (q b) = (Xb b).𝓕.famPar (q' b)) {F : (β b).dom.Iso (β' b).dom} (hF : ∀ w, F.φ (θ.φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = θ'.φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w)) (z : (NodedSurface.sigma (Xb b).Y).S) :
    F.φ (pieceAt Ψ b z).2 = (pieceAt Ψ' b z).2 := by
  rw [h, h']
  have key : ∀ (o o' : ParOf (Xb b)) (_ : o = o') (t : (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ o))).Iso (β b).dom) (t' : (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ o'))).Iso (β' b).dom),
      (∀ w, F.φ (t.φ ((𝓙.𝓕' b).prAt (parMap (tr b).μ o) w)) = t'.φ ((𝓙.𝓕' b).prAt (parMap (tr b).μ o') w)) → F.φ (t.φ (j b o z)) = t'.φ (j b o' z) := by
    rintro o _ rfl t t' h
    obtain ⟨w, -, hw⟩ := (𝓙.𝓕' b).T.exists_rep (parMap (tr b).μ o) (j b o z).1 (j b o z).2
    have hw' : (𝓙.𝓕' b).prAt (parMap (tr b).μ o) ⟨(j b o z).1, w⟩ = j b o z := congrArg (Sigma.mk (j b o z).1) hw
    rw [← hw']; exact h _
  exact key _ _ e θ θ' hF

/-- The constants are small in terms of `ε`, if the depth is large. -/
theorem exists_long {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℝ, ∀ L ≥ L₀, Real.exp (-2 * Real.pi * (L + 4)) ^ 2 ≤ ε := by
  have t : Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * (L + 4)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ 4 tendsto_id).const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))).pow 2
  rw [zero_pow two_ne_zero] at t
  exact eventually_atTop.1 (t.eventually (eventually_le_nhds hε))

/-- The pieces with test points are placed. -/
def Anchored.placed {j : ∀ b, ∀ o : ParOf (Xb b), (NodedSurface.sigma (Xb b).Y).S → (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ o))).S} {ι : Type} {i : ι → D.I₀} {k : ∀ s, 𝓙.Idx (i s)} {U : ∀ s, Set ((Xb (k s).b).Y (k s).c).S} {C : ∀ s, Set (D.W (i s)).S}
    {y : ι → (NodedSurface.sigma X.Y).S} {x : X.Sp 0} {hx : x ∈ X.O} {𝔡 : Decomposition ρ L d β α} {Ψ₀ : Building.Iso α (X.glued x hx)} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (𝓙.pieceParam tr q b))).Iso (β b).dom}
    (A : 𝓙.Anchored tr j k U C y 𝔡 Ψ₀ Ψ θ) {υ : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → ℂ} (hG : 𝔡.HasGerm Ψ M G l υ) (hA : 𝔡.IsAdapted Φb Ψ) (hc : ∀ e : chartEnds Xb, 𝓙.endChange tr q e 0 = 0 ∧ ContinuousAt (𝓙.endChange tr q e) 0)
    {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} (hE : 𝔡.IsExact N) (hL : Real.exp (-2 * Real.pi * (L + 4)) ^ 2 ≤ ε) : 𝓙.Placed tr 𝔡 Ψ M G l ε where
  θ := θ
  piece := A.piece
  υ := υ
  germ := hG
  adapted := hA
  change := hc
  long e he := (hE.long e he).trans_le (by rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right hL (sq_nonneg _))

/-- Points with the same place in the member of `X`. -/
theorem trans_symm_eq {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx)) (Ψ₀' : Building.Iso α' (X.glued x hx)) {s : α.dom.S} {s' : α'.dom.S} (h : Ψ₀.φ.φ s = Ψ₀'.φ.φ s') : (Ψ₀.trans Ψ₀'.symm).φ.φ s = s' :=
  (congrArg Ψ₀'.φ.symm.φ h).trans (Ψ₀'.φ.symm_φ_apply s')

variable (D) in
/-- The index set of the test points: the points of the sets `T_i` which are not ends, and one more point on each `W_i`. -/
abbrev TestIdx (T : ∀ i : D.I₀, Finset (D.W i).S) : Type := {s : Σ i : D.I₀, (D.W i).S // D.pre ⟨s.1, s.2⟩ ∉ chartEnds Xb ∧ (s.2 ∈ T s.1 ∨ s.2 = (D.exists_regular s.1).choose)}

theorem finite_testIdx (T : ∀ i : D.I₀, Finset (D.W i).S) : Finite (TestIdx D T) := by
  have h : ({s : Σ i : D.I₀, (D.W i).S | D.pre ⟨s.1, s.2⟩ ∉ chartEnds Xb ∧ (s.2 ∈ T s.1 ∨ s.2 = (D.exists_regular s.1).choose)}).Finite := by
    refine ((finite_iUnion fun i => (T i).finite_toSet.image (Sigma.mk (β := fun i => (D.W i).S) i)).union (finite_range fun i : D.I₀ => (⟨i, (D.exists_regular i).choose⟩ : Σ i, (D.W i).S))).subset ?_
    rintro ⟨i, t⟩ ⟨-, h | h⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, t, h, rfl⟩)
    · exact Or.inr ⟨i, congrArg (Sigma.mk i) h.symm⟩
  exact h.to_subtype

/-- The neighbourhoods of the test points. -/
def testNhd {T : ∀ i : D.I₀, Finset (D.W i).S} (C : ∀ i : D.I₀, (D.W i).S → Set (D.W i).S) (s : TestIdx D T) : Set (D.W s.1.1).S := {w | s.1.2 ∈ T s.1.1 → w ∈ C s.1.1 s.1.2}

section Common

variable {T : ∀ i : D.I₀, Finset (D.W i).S} {Cn : ∀ i : D.I₀, (D.W i).S → Set (D.W i).S} {j : ∀ b, ∀ o : ParOf (Xb b), (NodedSurface.sigma (Xb b).Y).S → (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ o))).S} {k : ∀ s : TestIdx D T, 𝓙.Idx s.1.1}
  {U : ∀ s, Set ((Xb (k s).b).Y (k s).c).S} {y : TestIdx D T → (NodedSurface.sigma X.Y).S} {x : X.Sp 0} {hx : x ∈ X.O} {𝔡 : Decomposition ρ L d β α} {Ψ₀ : Building.Iso α (X.glued x hx)} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {𝔡' : Decomposition ρ L' d' β' α'}
  {Ψ₀' : Building.Iso α' (X.glued x hx)} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}

/-- The points near a test point with the same place in `Ψ(x)`. -/
theorem Anchored.exists_pair {θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (𝓙.pieceParam tr q b))).Iso (β b).dom} {θ' : ∀ b, (multi ((𝓙.𝓕' b).T.member (𝓙.pieceParam tr q' b))).Iso (β' b).dom} (A : 𝓙.Anchored tr j k U (testNhd Cn) y 𝔡 Ψ₀ Ψ θ) (A' : 𝓙.Anchored tr j k U (testNhd Cn) y 𝔡' Ψ₀' Ψ' θ')
    (s : TestIdx D T) : ∃ w ∈ U s, ∃ w' ∈ U s, pieceAt Ψ (k s).b ⟨(k s).c, w⟩ ∈ 𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ ∧ pieceAt Ψ' (k s).b ⟨(k s).c, w'⟩ ∈ 𝔡'.𝔓.dom (endDiscs 𝔡'.φ) 𝔡'.r univ ∧
      (Ψ₀.trans Ψ₀'.symm).φ.φ (𝔡.Θ (pieceAt Ψ (k s).b ⟨(k s).c, w⟩)) = 𝔡'.Θ (pieceAt Ψ' (k s).b ⟨(k s).c, w'⟩) := by
  obtain ⟨w, h1, h2, h3⟩ := A.pt s
  obtain ⟨w', h1', h2', h3'⟩ := A'.pt s
  exact ⟨w, h1, w', h1', h2, h2', trans_symm_eq Ψ₀ Ψ₀' (h3.trans h3'.symm)⟩

/-- **The common points**, at the test points which are not ends. -/
theorem Placed.meets_of_anchored (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (A : 𝓙.Anchored tr j k U (testNhd Cn) y 𝔡 Ψ₀ Ψ Pl.θ) (A' : 𝓙.Anchored tr j k U (testNhd Cn) y 𝔡' Ψ₀' Ψ' Pl'.θ)
    (s : TestIdx D T) (hs : s.1.2 ∈ T s.1.1) : Pl.Meets Pl' (Ψ₀.trans Ψ₀'.symm) s.1.1 (Cn s.1.1 s.1.2) := by
  obtain ⟨w, h1, w', h1', -, -, h3⟩ := A.exists_pair A' s
  exact Pl.meets_of_respects Pl' (k := k s) (U := U s) (fun w hw => let ⟨v, a, b⟩ := A.resp s w hw; ⟨v, a hs, b⟩) (fun w hw => let ⟨v, a, b⟩ := A'.resp s w hw; ⟨v, a hs, b⟩) h1 h1' h3

/-- **The images of the domains over `W_i` meet.** -/
theorem Placed.exists_common (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (A : 𝓙.Anchored tr j k U (testNhd Cn) y 𝔡 Ψ₀ Ψ Pl.θ) (A' : 𝓙.Anchored tr j k U (testNhd Cn) y 𝔡' Ψ₀' Ψ' Pl'.θ)
    (s : TestIdx D T) : ∃ t ∈ Pl.imageOver s.1.1, (Ψ₀.trans Ψ₀'.symm).φ.φ t ∈ Pl'.imageOver s.1.1 := by
  obtain ⟨w, h1, w', h1', h2, h2', h3⟩ := A.exists_pair A' s
  obtain ⟨v, -, h4⟩ := A.resp s w h1
  obtain ⟨v', -, h4'⟩ := A'.resp s w' h1'
  exact ⟨_, mem_image_of_mem _ ⟨h2, ⟨_, h4.symm⟩⟩, mem_of_eq_of_mem h3 (mem_image_of_mem _ ⟨h2', ⟨_, h4'.symm⟩⟩)⟩

end Common

/-- The test points of the comparison data satisfy the conditions of `exists_anchored`. -/
theorem testNhd_mem {T : ∀ i : D.I₀, Finset (D.W i).S} {Cn : ∀ i : D.I₀, (D.W i).S → Set (D.W i).S} (h : ∀ i, ∀ t ∈ T i, t ∉ nodalPts (D.W i) ∧ Cn i t ∈ 𝓝 t) (s : TestIdx D T) : s.1.2 ∉ nodalPts (D.W s.1.1) ∧ testNhd Cn s ∈ 𝓝 s.1.2 := by
  obtain ⟨⟨i, t⟩, -, hs⟩ := s
  constructor
  · rcases hs with hs | hs
    · exact (h i t hs).1
    · exact fun h' => (D.exists_regular i).choose_spec.1 (hs ▸ h')
  · by_cases ht : t ∈ T i
    · exact mem_of_superset (h i t ht).2 fun w hw _ => hw
    · exact univ_mem' fun w hw => (ht hw).elim

variable [HasProperEmbedding E Q] [CompactSpace Q]

set_option maxHeartbeats 1000000 in
/-- **Uniqueness for given discs, near the centre and near the identity.** `G_e(λ, ζ)` are the germs of the discs, `D`, `D'` two exact decompositions with the coordinates `υ_e e^σ ζ exp G_e(λ, ζ)`, `|υ_e| = 1`, with the same `λ`, and with depths `L`, `L'` which are large and may be different. -/
theorem exists_agree (hsh : ShapeOfRatioArea p) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (hX : X.IsFull) (hA : X.AreaNear) (hXb : ∀ b, (Xb b).IsFull) (𝓙 : JoinedFamily D) (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)) (hG : ∀ e ∈ chartEnds Xb, IsHolFam (G e) l₀) :
    ∀ᶠ σ : ℝ in atTop, ∃ ε, ∃ C₀ ∈ 𝓝 l₀, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ L' ≥ L₀, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∀ l ∈ C₀,
      ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b)))
        (N : ∀ b, ∀ y : ((Xb b).glued (q b) (hq b)).dom.S, Set (CoordAt ((Xb b).glued (q b) (hq b)).dom y)) (d : p.floorPieces → DiscFam δ) (𝔡 : Decomposition stdRho L d β α)
        (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b)))
        (N' : ∀ b, ∀ y : ((Xb b).glued (q' b) (hq' b)).dom.S, Set (CoordAt ((Xb b).glued (q' b) (hq' b)).dom y)) (d' : p.floorPieces → DiscFam δ) (𝔡' : Decomposition stdRho L' d' β' α') (υ υ' : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → ℂ),
        (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → (∀ b, RatioDiscs (Xb b) σ (q b) (hq b) (N b)) → (∀ b, RatioDiscs (Xb b) σ (q' b) (hq' b) (N' b)) →
        𝔡.IsExact (fun b => pullDiscs (Ψ b) (N b)) → 𝔡'.IsExact (fun b => pullDiscs (Ψ' b) (N' b)) → 𝔡.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → 𝔡'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' → 𝔡.HasGerm Ψ (Real.exp σ) G l υ → 𝔡'.HasGerm Ψ' (Real.exp σ) G l υ' →
        ∃ (Pl : 𝓙.Placed tr 𝔡 Ψ (Real.exp σ) G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' (Real.exp σ) G l ε) (F : ∀ b, (β b).dom.Iso (β' b).dom), Pl.Agree Pl' (Ψ₀.trans Ψ₀'.symm) F := by
  have htop := fun b => top_eq_zero Φb b
  have C := fun i => (𝓙.exists_cutData tr hG i).some
  obtain ⟨S⟩ := exists_sameData C
  filter_upwards [Real.tendsto_exp_atTop.eventually S.exists_bound, hsh X Xb Φ Φb hX hA hXb] with σ ⟨ε, hS⟩ ⟨U₁, hU₁, 𝒩₁, L₁, h1⟩
  obtain ⟨U₂, hU₂, h2⟩ := 𝓙.eventually_change tr
  have hT := testNhd_mem (D := D) (T := fun i => (C i).cmp.T) (Cn := fun i => (C i).cmp.C) fun i t ht => ⟨((C i).cmp.mem ⟨t, ht⟩).1, ((C i).cmp.mem ⟨t, ht⟩).2.2⟩
  have := finite_testIdx (D := D) fun i => (C i).cmp.T
  obtain ⟨j, k, U₃, y, L₂, U₄, hU₄, 𝒩₂, h3⟩ := 𝓙.exists_anchored (ρ := stdRho) tr htop Φ (fun s : TestIdx D (fun i => (C i).cmp.T) => s.1.1) (fun s => s.1.2) (fun s => (hT s).1) (fun s => s.2.1) (testNhd fun i => (C i).cmp.C) (fun s => (hT s).2) σ
  obtain ⟨L₃, h4⟩ := exists_long hS.pos
  refine ⟨ε, S.C₀, S.C₀_mem, fun b => (U₁ b ∩ U₂ b) ∩ (U₄ b ∩ S.U b), fun b => inter_mem (inter_mem (hU₁ b) (hU₂ b)) (inter_mem (hU₄ b) (S.U_mem b)), 𝒩₁.union 𝒩₂, max L₁ (max L₂ L₃), fun L hL L' hL' => ?_⟩
  filter_upwards [h1 L ((le_max_left _ _).trans hL) L' ((le_max_left _ _).trans hL'), h3] with x h5 h6 hx l hl α Ψ₀ q hq β Ψ N d 𝔡 α' Ψ₀' q' hq' β' Ψ' N' d' 𝔡' υ υ' hqU hqU' hN hN' hE hE' hI hI' hg hg'
  obtain ⟨hA₁, hA₂, hs⟩ := h5 hx α Ψ₀ q hq β Ψ N d 𝔡 α' Ψ₀' q' hq' β' Ψ' N' d' 𝔡' (fun b => (hqU b).1.1) (fun b => (hqU' b).1.1) hN hN' hE hE' hI.left hI'.left
  have hL2 : max L₂ L₃ ≤ L := (le_max_right _ _).trans hL
  have hL2' : max L₂ L₃ ≤ L' := (le_max_right _ _).trans hL'
  obtain ⟨θ, A⟩ := h6 hx L ((le_max_left _ _).trans hL2) α Ψ₀ q hq β Ψ d 𝔡 _ (fun b => (hqU b).2.1) (Decomposition.hasRatio hE hN) hE hI.right
  obtain ⟨θ', A'⟩ := h6 hx L' ((le_max_left _ _).trans hL2') α' Ψ₀' q' hq' β' Ψ' d' 𝔡' _ (fun b => (hqU' b).2.1) (Decomposition.hasRatio hE' hN') hE' hI'.right
  let Pl := A.placed hg hA₁ (h2 q fun b => (hqU b).1.2) hE (h4 L ((le_max_right _ _).trans hL2))
  let Pl' := A'.placed hg' hA₂ (h2 q' fun b => (hqU' b).1.2) hE' (h4 L' ((le_max_right _ _).trans hL2'))
  have m1 : ∀ i, ∀ t : (C i).cmp.T, Pl.Meets Pl' (Ψ₀.trans Ψ₀'.symm) i ((C i).cmp.C t) := fun i t => by
    by_cases he : D.pre ⟨i, t.1⟩ ∈ chartEnds Xb
    · exact Pl.meets_of_end Pl' hs ((C i).cmp.mem t).1 he (mem_of_mem_nhds ((C i).cmp.mem t).2.2)
    · exact Pl.meets_of_anchored Pl' A A' ⟨⟨i, t.1⟩, he, Or.inl t.2⟩ t.2
  have m2 : ∀ i, ∃ t ∈ Pl.imageOver i, (Ψ₀.trans Ψ₀'.symm).φ.φ t ∈ Pl'.imageOver i := fun i => Pl.exists_common Pl' A A' ⟨⟨i, _⟩, (D.exists_regular i).choose_spec.2, Or.inr rfl⟩
  obtain ⟨k1, k2⟩ := S.same hS hl Pl Pl' (fun b => (hqU b).2.2) (fun b => (hqU' b).2.2) hs hE hE' (fun b => top_of_iso (htop b) (hq b) (Ψ b)) (fun b => top_of_iso (htop b) (hq' b) (Ψ' b)) m1 m2
  obtain ⟨F, hF⟩ := Pl.exists_iso Pl' k1
  exact ⟨Pl, Pl', F, ⟨k1, hF, fun b z => iso_rep (A.rep b) (A'.rep b) (k1 b) (hF b) z, fun b s h h' => Pl.comp_of_dom Pl' hF k2 h h'⟩⟩

theorem hol_congr {Y : NodedSurface} {φ : OpenPartialHomeomorph Y.S ℂ} {x x' : Y.S} (h : x = x') (hφ : Y.IsHolChart φ x) : Y.IsHolChart φ x' := h ▸ hφ

/-- **The discs at the ends correspond to each other**, with equal absolute values of the coordinates. -/
theorem Placed.Agree.mem_disc_iff {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))} {Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε} {Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε}
    {Ξ : Building.Iso α α'} {F : ∀ b, (β b).dom.Iso (β' b).dom} (h : Pl.Agree Pl' Ξ F) (e : chartEnds Xb) (y : (β e.1.1).dom.S) :
    (((F e.1.1).φ y ∈ (𝔡'.φ (endAt Ψ' e)).source ∧ ‖𝔡'.φ (endAt Ψ' e) ((F e.1.1).φ y)‖ < 1) ↔ (y ∈ (𝔡.φ (endAt Ψ e)).source ∧ ‖𝔡.φ (endAt Ψ e) y‖ < 1)) ∧
      (y ∈ (𝔡.φ (endAt Ψ e)).source → ‖𝔡.φ (endAt Ψ e) y‖ < 1 → ‖𝔡'.φ (endAt Ψ' e) ((F e.1.1).φ y)‖ = ‖𝔡.φ (endAt Ψ e) y‖) := by
  obtain ⟨u, h1, h2⟩ := Pl.iso_coord Pl' h.iso h.par e
  have he := endAt_mem Ψ e
  have he' := endAt_mem Ψ' e
  obtain ⟨hφ, -⟩ := 𝔡.isDisc _ he
  obtain ⟨hφ', -⟩ := 𝔡'.isDisc _ he'
  have h3 : (F e.1.1).φ (endAt Ψ e).2 = (endAt Ψ' e).2 := h.rep e.1.1 e.1.2
  have h4 := mem_disc_unit (f := F e.1.1) (x := (endAt Ψ e).2) hφ (hol_congr h3.symm hφ') (fun z hz => mem_target_of_isDiscs 𝔡.discs he (mem_ball_zero_iff.1 hz)) (fun z hz => mem_target_of_isDiscs 𝔡'.discs he' (mem_ball_zero_iff.1 hz)) h1 h2 y
  exact ⟨h4.1, fun a b => (congrArg norm (h4.2 a b)).trans (by rw [norm_mul, h1, one_mul])⟩

theorem Placed.Agree.mem_shallow {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))} {Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε} {Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε}
    {Ξ : Building.Iso α α'} {F : ∀ b, (β b).dom.Iso (β' b).dom} (h : Pl.Agree Pl' Ξ F) {K : ℝ} {b : p.floorPieces} {s : (β b).dom.S} (hs : (⟨b, s⟩ : Σ b, (β b).dom.S) ∈ 𝔡.shallow K) : (⟨b, (F b).φ s⟩ : Σ b, (β' b).dom.S) ∈ 𝔡'.shallow K := by
  intro e he hd
  obtain ⟨e, rfl⟩ := exists_endAt Ψ' he
  obtain ⟨⟨b', z⟩, hz⟩ := e
  obtain ⟨y, h1, h2, h3⟩ := exists_of_mem_endDiscs hd
  obtain ⟨rfl, h4⟩ := Sigma.mk.inj h1
  obtain rfl := eq_of_heq h4
  obtain ⟨h5, h6⟩ := h.mem_disc_iff ⟨⟨b, z⟩, hz⟩ s
  obtain ⟨h7, h8⟩ := h5.1 ⟨h2, h3⟩
  have h9 := hs _ (endAt_mem Ψ ⟨⟨b, z⟩, hz⟩) (mem_endDiscs.2 ⟨h7, h8⟩)
  have e1 := endDiscs_h 𝔡.φ (endAt Ψ ⟨⟨b, z⟩, hz⟩) s
  have e2 := endDiscs_h 𝔡'.φ (endAt Ψ' ⟨⟨b, z⟩, hz⟩) ((F b).φ s)
  refine lt_of_lt_of_eq h9 ((congrArg norm e1).trans ((h6 h7 h8).symm.trans (congrArg norm e2).symm))

/-- **The isomorphism of the surfaces**, for equal depths. -/
theorem Placed.Agree.surfaceIso {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {𝔡' : Decomposition ρ L d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))} {Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε} {Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε}
    {Ξ : Building.Iso α α'} {F : ∀ b, (β b).dom.Iso (β' b).dom} (h : Pl.Agree Pl' Ξ F) {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} {N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)} (hE : 𝔡.IsExact N) (hE' : 𝔡'.IsExact N') (hL : 0 < L) : 𝔡.SurfaceIso 𝔡' Ξ F := by
  exact Pl.surfaceIso Pl' h.iso h.par fun b s hs => h.comp b s (hE.shallow_dom hL hs) (hE'.shallow_dom hL (h.mem_shallow hs))

end JoinedFamily

end SFT
