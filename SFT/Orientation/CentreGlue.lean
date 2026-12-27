import SFT.Orientation.CentreForms
import SFT.Orientation.DecoSign
import SFT.Orientation.CentreSplit
import SFT.Perturbation.InductionForms

/-!
# The orientations of two charts and an isomorphism of their centres

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4 and Lecture 11.1.

* `glue_through`: two unipotent changes of the variables with trivial action, and a gluing map between them.
* `floorSurfOr_transfer_fin`: `floorSurfOr_transfer` for two buildings with one floor, with the orientation `+ ∂_a` of the space of the levels.
* **`CentreSetup.exists_glue_opOr`**: let `A` be the derivative of a transition between two charts, read in the parametrizations. If the markers and the orders of the punctures correspond to each other, then `A` takes the orientation of the first chart to the one of the second chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 1. Compositions of gluing maps -/

/-- The isomorphism `L' P' A P⁻¹ L⁻¹`. -/
theorem exists_between {E₀ E₁ C₀ C₁ : Type*} [TopologicalSpace E₀] [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace C₀] [AddCommGroup C₀] [Module ℝ C₀] [TopologicalSpace C₁] [AddCommGroup C₁] [Module ℝ C₁]
    (P : E₀ ≃L[ℝ] E₀) (P' : E₁ ≃L[ℝ] E₁) (L : E₀ ≃L[ℝ] C₀) (L' : E₁ ≃L[ℝ] C₁) (A : E₀ ≃L[ℝ] E₁) : ∃ M : C₀ ≃L[ℝ] C₁, (∀ q, M (L (P q)) = L' (P' (A q))) ∧ ∀ x, ∃ q, x = L (P q) ∧ M x = L' (P' (A q)) := by
  have h1 : ∀ q, (L.symm.trans (P.symm.trans (A.trans (P'.trans L')))) (L (P q)) = L' (P' (A q)) := fun q => by
    change L' (P' (A (P.symm (L.symm (L (P q)))))) = _
    rw [L.symm_apply_apply, P.symm_apply_apply]
  refine ⟨_, h1, fun x => ?_⟩
  obtain ⟨q', rfl⟩ := L.surjective x
  obtain ⟨q, rfl⟩ := P.surjective q'
  exact ⟨q, rfl, h1 q⟩

/-- The same for the levels `0` of sc-Banach spaces and closed subspaces. -/
theorem exists_between_sub {G G' : ScBanach} {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] {K : Submodule ℝ X₁} {K' : Submodule ℝ X₂} (L : G 0 ≃L[ℝ] K) (L' : G' 0 ≃L[ℝ] K') (A : G 0 ≃L[ℝ] G' 0)
    {N : G 0 →L[ℝ] G 0} (n1 : ∀ q, N (N q) = 0) {N' : G' 0 →L[ℝ] G' 0} (n1' : ∀ q, N' (N' q) = 0) :
    ∃ M : K ≃L[ℝ] K', (∀ q, M (L (unip N n1 q)) = L' (unip N' n1' (A q))) ∧ ∀ x, ∃ q, x = L (unip N n1 q) ∧ M x = L' (unip N' n1' (A q)) := exists_between (unip N n1) (unip N' n1') L L' A

section Abstract

variable {E₀ F₀ E₁ F₁ C₀ C₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [CompleteSpace C₁]

/-- **A gluing map between two changes of the variables.** `P`, `P'` act trivially on the orientations of `S`, `S'`; the operators `S`, `S'` are `T`, `T'` in the variables given by `L`, `L'`. If `M L P = L' P' A`, then `A` acts as `M`. -/
theorem glue_through {S : FredholmOp E₀ F₀} {S' : FredholmOp E₁ F₁} {T : FredholmOp C₀ F₀} {T' : FredholmOp C₁ F₁} {P : E₀ ≃L[ℝ] E₀} {P' : E₁ ≃L[ℝ] E₁} {L : E₀ ≃L[ℝ] C₀} {L' : E₁ ≃L[ℝ] C₁} {M : C₀ ≃L[ℝ] C₁} {Γ : F₀ ≃L[ℝ] F₁} {A : E₀ ≃L[ℝ] E₁}
    (hP : Orientation.Near P (ContinuousLinearEquiv.refl ℝ F₀) S S) (hP1 : ∀ r, glue hP r = r) (hP' : Orientation.Near P' (ContinuousLinearEquiv.refl ℝ F₁) S' S') (hP1' : ∀ r, glue hP' r = r) (h0 : Orientation.Near L.symm (ContinuousLinearEquiv.refl ℝ F₀) T S)
    (h0' : Orientation.Near L'.symm (ContinuousLinearEquiv.refl ℝ F₁) T' S') (hN : Orientation.Near M Γ T T') (hA : ∀ q, M (L (P q)) = L' (P' (A q))) :
    ∃ h : Orientation.Near A Γ S S', ∀ o, glue h (glue h0 o) = glue h0' (glue hN o) := by
  have k1 := h0.symm.trans (hN.trans h0')
  have k2 := hP.trans k1
  have e : ∀ q, L'.symm (M (L (P q))) = P' (A q) := fun q => by rw [hA, L'.symm_apply_apply]
  have h : Orientation.Near A Γ S S' := near_congr₂ (k2.trans hP'.symm) (fun q => (congrArg P'.symm (e q)).trans (P'.symm_apply_apply _)) fun _ => rfl
  refine ⟨h, fun o => ?_⟩
  have a1 : ∀ r, glue h r = glue k2 r := fun r => by
    rw [← hP1' (glue h r), glue_glue h hP' (h.trans hP')]
    exact Orientation.glue_congr _ _ (fun q => (e q).symm) (fun _ => rfl) r
  have a2 : glue h0.symm (glue h0 o) = o := by
    rw [glue_glue h0 h0.symm (h0.trans h0.symm)]
    exact (Orientation.glue_congr _ (near_of_eq fun _ => rfl) (fun q => L.apply_symm_apply q) (fun _ => rfl) o).trans (glue_refl _ o)
  rw [a1, ← glue_glue hP k1 k2, hP1, ← glue_glue h0.symm (hN.trans h0') k1, a2, ← glue_glue hN h0' (hN.trans h0')]

/-- **`A` takes the orientation `o` to `o'`**: there is an isomorphism `T` of the targets with `R ζ (T ζ)` for all `ζ`, such that `S' A = T S` up to a compact operator and the gluing map takes `o` to `o'`. -/
def Moves {S : FredholmOp E₀ F₀} {S' : FredholmOp E₁ F₁} (A : E₀ ≃L[ℝ] E₁) (o : Or S) (o' : Or S') (R : F₀ → F₁ → Prop) : Prop :=
  ∃ (T : F₀ ≃L[ℝ] F₁) (hN : Orientation.Near A T S S'), (∀ ζ, R ζ (T ζ)) ∧ glue hN o = o'

/-- `glue_through` for the operators in other variables. -/
theorem Moves.through {T : FredholmOp C₀ F₀} {T' : FredholmOp C₁ F₁} {M : C₀ ≃L[ℝ] C₁} {o : Or T} {o' : Or T'} {R : F₀ → F₁ → Prop} (hm : Moves M o o' R) {L : E₀ ≃L[ℝ] C₀} {L' : E₁ ≃L[ℝ] C₁} {A : E₀ ≃L[ℝ] E₁} {N : E₀ →L[ℝ] E₀} (n1 : ∀ q, N (N q) = 0) (n2 : IsCompactOperator N)
    {N' : E₁ →L[ℝ] E₁} (n1' : ∀ q, N' (N' q) = 0) (n2' : IsCompactOperator N') (hA : ∀ q, M (L (unip N n1 q)) = L' (unip N' n1' (A q))) :
    Moves A (conjOr L.symm (ContinuousLinearEquiv.refl ℝ F₀) (conjOp_spec _ _ _) o) (conjOr L'.symm (ContinuousLinearEquiv.refl ℝ F₁) (conjOp_spec _ _ _) o') R := by
  obtain ⟨T₀, hN, hv, hG⟩ := hm
  obtain ⟨hP, hP1⟩ := exists_glue_unip (conjOp L.symm (ContinuousLinearEquiv.refl ℝ F₀) T) n1 n2
  obtain ⟨hP', hP1'⟩ := exists_glue_unip (conjOp L'.symm (ContinuousLinearEquiv.refl ℝ F₁) T') n1' n2'
  have h0 : Orientation.Near L.symm (ContinuousLinearEquiv.refl ℝ F₀) T (conjOp L.symm (ContinuousLinearEquiv.refl ℝ F₀) T) := near_of_eq (conjOp_spec _ _ _)
  have h0' : Orientation.Near L'.symm (ContinuousLinearEquiv.refl ℝ F₁) T' (conjOp L'.symm (ContinuousLinearEquiv.refl ℝ F₁) T') := near_of_eq (conjOp_spec _ _ _)
  obtain ⟨hh, h1⟩ := glue_through hP hP1 hP' hP1' h0 h0' hN hA
  refine ⟨T₀, hh, hv, ?_⟩
  have h2 := h1 o
  rw [hG, glue_eq_conjOr h0 (conjOp_spec _ _ _), glue_eq_conjOr h0' (conjOp_spec _ _ _)] at h2
  exact h2

end Abstract

/-! ## 2. Two buildings with one floor -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

section Fin

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ} (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')
  {X Y : NodedSurface} (e : X.Iso Y) {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ}
  (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W.Γ] [Fintype W'.Γ]
  (D₀ : PunctChoice W J a u) (D₁ : PunctChoice W' J a' u') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {k k' : ℕ} [IsEmpty (Fin k)] [IsEmpty (Fin k')]
  [Nonempty X.S] [Nonempty Y.S] {Z₀ Z : Set X.S} {Z₀' Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar Y.j Z' V') {𝓁 : FloorLevels W (Fin (k + 1))} {𝓁' : FloorLevels W' (Fin (k' + 1))} {P P' : Type} [Fintype P] [Fintype P']
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]
  (𝒦 : PointCon 𝓁 ι P N) (𝒦' : PointCon 𝓁' ι' P' N') (hW : W.pts ⊆ Z) (hW' : W'.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ' a' u')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c₁ : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c₂ : ConstraintCut (𝒦'.conV 𝒜' h' D₁ hℓ m V') X₂)
  [DecidableEq W.Γ] [DecidableEq W'.Γ] {𝒪 : OrbitData W J a u} {𝒪' : OrbitData W' J a' u'} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m)

omit [IsEmpty (Fin k)] [Nonempty X.S] [Nonempty Y.S] [CompleteSpace V] [CompleteSpace V'] in
/-- The relation for equal variables. -/
theorem related_congr {w₁ w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₁' w₂' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ} {t : ℝ} (hw : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w₁ w₁' t) (e₁ : w₂ = w₁) (e₂ : w₂' = w₁') :
    IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w₂ w₂' t := by
  subst e₁ e₂; exact hw

/-- **The forms `ζ` on `X` and `ζ'` on `Y` correspond to each other**: `ζ'(e(y)) (Te v) = g_y (ζ(y) v)`. -/
def FormRel (ζ : (mapBundle 𝒜 h).sp ℓ hℓ m) (ζ' : (mapBundle 𝒜' h').sp ℓ hℓ m) : Prop :=
  ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜' h').ev hℓ m (e.φ y) ζ' (e.D y v) = tanG e 𝒜 𝒜' u' y ((mapBundle 𝒜 h).ev hℓ m y ζ v)

/-- `floorSurfOr_transfer` for one floor. -/
theorem floorSurfOr_transfer_fin (hcyl : ∀ y, e.φ y ∈ 𝓁'.cyl ↔ y ∈ 𝓁.cyl) (hs : 𝒱.SplitsOff 𝓁.cyl) (hs' : 𝒱'.SplitsOff 𝓁'.cyl) (hZ₀ : Z₀.Finite) (hWZ : W.pts ⊆ Z₀) (hZZ : e.φ ⁻¹' Z₀' = Z₀)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hP' : ∀ p, 𝒦'.pt p ∉ Z₀') (hol : holFields X.j Z = ⊥) (hol' : holFields Y.j Z' = ⊥)
    {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (𝒪'.φ ((along_map hc 𝒜 hl ha hu h h').pt x))) 0) {t : ℝ}
    (M : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] Fin (k + 1) → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) : X₂ →ₗ[ℝ] Fin (k' + 1) → ℝ))
    (hM : ∀ x, IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁).incl x)) (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (M x))) t) :
    Moves M (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c₁ (oneFloorOr k) hU hn hn') (floorSurfOr 𝒜' h' D₁ hℓ m 𝒱' 𝒦' hW' ht' c₂ (oneFloorOr k') hU' hm hm') (FormRel 𝒜 𝒜' e h h' hℓ m) := by
  have key : ∀ k : ℕ, IsEmpty (Fin k) → k = 0 := fun k hk => by by_contra h0; exact hk.false ⟨0, Nat.pos_of_ne_zero h0⟩
  obtain rfl : k = k' := (key k inferInstance).trans (key k' inferInstance).symm
  haveI := uniqueFloor k
  exact floorSurfOr_transfer 𝒜 𝒜' e hc hl ha hu h h' D₀ D₁ hℓ m 𝒱 𝒱' 𝒦 𝒦' hW hW' ht ht' c₁ c₂ hU hU' (oneFloorOr k) (fun _ => Subsingleton.elim _ _) hcyl hs hs' hZ₀ hWZ hZZ hZ hZ' hP hP' hol hol' hn hn' e₁ hm hm' hϑ M hM

end Fin

/-! ## 3. Two charts -/

section Charts

variable {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

namespace ChartData

variable {X X' : ChartData δ}

theorem condPts_notSpecial (X : ChartData δ) (z : X.K.pts) : z.1 ∉ X.B.special := fun h => (X.con z.1 z.2).1 h

theorem marked_eq (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) : {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} = X.B.special ∪ range (X.pointCon 𝒜).pt := by
  ext x
  refine mem_marked_iff.trans (or_congr Iff.rfl ?_)
  refine (Set.ext_iff.1 X.pts_eq x).symm.trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, ?_⟩
  rintro ⟨z, rfl⟩; exact z.2

theorem pts_subset_special (X : ChartData δ) : (endSystem δ X.hB).pts ⊆ X.B.special := fun _ hx =>
  ((mem_pts_iff X.hB).1 hx).elim (fun h1 => BuildingData.punct_subset_special h1) Or.inr

theorem finite_special (X : ChartData δ) : X.B.special.Finite := X.finite_marked.subset subset_union_left

/-- The shift of an isomorphism between two buildings with one floor. -/
theorem exists_isoShift (hT : X.B.top = 0) (f : Building.Iso (bld X.hB) (bld X'.hB)) : ∃ c : ℝ, ∀ y ∉ (endSystem δ X.hB).pts, X.B.a y = X'.B.a (f.φ.φ y) + c := by
  obtain ⟨c, hc⟩ := f.comm_a
  refine ⟨-c 0, fun y hy => ?_⟩
  have h1 := hc y fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))
  have h2 : X.B.floor y = 0 := Nat.le_zero.1 (hT ▸ X.hB.floor_le y)
  have h3 : X'.B.a (f.φ.φ y) = X.B.a y + c (X.B.floor y) := h1
  rw [h3, h2]; ring

section Incl

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)

/-- The variables `(v, ξ)` of an element of the space on which the operator of the floor is defined. -/
theorem incl_split (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (hD : CutVanishes D₀ X.condPts) (p : (KSrc X 𝒜 h) 0) :
    c.incl ((floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl (floorIso c hD p)) = X.lamOp 𝒜 h p := by
  have e : (floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl (floorIso c hD p) = (floorIso c hD p : X₁) :=
    (congrArg (· + (floorIso c hD p : X₁)) (map_zero (cutShift c (floorShiftMap 𝒜 h D₀ (le_refl 2) 0 X.floorLev)))).trans (zero_add _)
  rw [e]; exact incl_floorIsoL c hD p

theorem incl_split_of (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (hD : CutVanishes D₀ X.condPts) {p : (KSrc X 𝒜 h) 0} {x : CutKer c} (e : x = floorIso c hD p) :
    c.incl ((floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl x) = X.lamOp 𝒜 h p := by
  subst e; exact incl_split c ho hD p

end Incl

/-! ### The punctures -/

theorem shift_eq {f : Building.Iso (bld X.hB) (bld X'.hB)} {r : ℝ} (hr : ∀ y ∉ (endSystem δ X.hB).pts, X.B.a y = X'.B.a (f.φ.φ y) + r) : ∀ y ∉ (endSystem δ X.hB).pts, X.B.a y = X'.B.a (f.φ.φ y) + (fun _ : X.Srf.S => r) y := hr

theorem u_iso (f : Building.Iso (bld X.hB) (bld X'.hB)) : ∀ y ∉ (endSystem δ X.hB).pts, X.B.u y = X'.B.u (f.φ.φ y) :=
  fun y hy => (f.comm_u y fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))).symm

section Transfer

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)]
  {𝒜 : Ambient J (emC X.L)} {𝒜' : Ambient J (emC X'.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u}
  {f : Building.Iso (bld X.hB) (bld X'.hB)} {r : ℝ} (hr : ∀ y ∉ (endSystem δ X.hB).pts, X.B.a y = X'.B.a (f.φ.φ y) + r)

variable (𝒜 h h') in
/-- The punctures of two isomorphic buildings. -/
def ptIso : (endSystem δ X.hB).Γ → (endSystem δ X'.hB).Γ := (along_map (compatOn_iso f) 𝒜 (IsLocallyConstant.const r) (shift_eq hr) (u_iso f) h h').pt

theorem ptIso_val (x : (endSystem δ X.hB).Γ) : (ptIso 𝒜 h h' hr x).1 = f.φ.φ x.1 := rfl

/-- **The orders of the punctures** correspond to each other. -/
theorem order_iso {l : List (endSystem δ X.hB).Γ} {l' : List (endSystem δ X'.hB).Γ} (h1 : l'.map (fun x => x.1) = (l.map fun x => x.1).map f.φ.φ) : l' = l.map (ptIso 𝒜 h h' hr) := by
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  refine h1.trans ?_
  rw [List.map_map, List.map_map]
  rfl

/-- **Coordinates with corresponding markers** have the same markers. -/
theorem angle_iso {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {𝒪' : OrbitData (endSystem δ X'.hB) J X'.B.a X'.B.u} {ray : X.Srf.S → E2} {ray' : X'.Srf.S → E2} (hm : 𝒪.Marked ray) (hm' : 𝒪'.Marked ray')
    (h1 : ∀ y ∈ X.B.punct, ∃ s : ℝ, 0 < s ∧ ray' (f.φ.φ y) = s • f.φ.D y (ray y)) (x : (endSystem δ X.hB).Γ) : Angle (𝒪.φ x) (f.φ.chart (𝒪'.φ (ptIso 𝒜 h h' hr x))) 0 := by
  have h2 : (𝒪'.pull (compatOn_iso f) 𝒜 (IsLocallyConstant.const r) (shift_eq hr) (u_iso f) h h').Marked ray := fun x => by
    obtain ⟨s, hs, e1⟩ := h1 x.1 x.2
    obtain ⟨t, ht, e2⟩ := hm' (ptIso 𝒜 h h' hr x)
    refine ⟨s⁻¹ * t, mul_pos (inv_pos.2 hs) ht, ?_⟩
    refine (NodedSurface.Iso.dφ_chart f.φ (𝒪'.end_ (ptIso 𝒜 h h' hr x)).end_.hol (ray x.1)).trans ?_
    rw [ptIso_val, e1, map_smul] at e2
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [Complex.ofReal_mul, Complex.ofReal_inv, ← e2, Complex.real_smul, inv_mul_cancel_left₀ hs0]
  exact hm.angle h2 x

variable {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} {D₁ : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u}
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)
  {X₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c' : ConstraintCut ((X'.pointCon 𝒜').conV 𝒜' h' D₁ (le_refl 2) 0 X'.𝓕.DefPar) X₂)
  {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {𝒪' : OrbitData (endSystem δ X'.hB) J X'.B.a X'.B.u} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hU : 𝒪.Uses 𝔉 0) (hU' : 𝒪'.Uses 𝔉 0)
  {l : List (endSystem δ X.hB).Γ} (hn : l.Nodup) (hl : ∀ x, x ∈ l) {l' : List (endSystem δ X'.hB).Γ} (hn' : l'.Nodup) (hl' : ∀ x, x ∈ l')

theorem holFields_marked' (X : ChartData δ) : holFields X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} = ⊥ := by
  rw [show {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} = X.B.special ∪ X.P from Set.ext fun _ => mem_marked_iff]
  exact X.holFields_marked

include hr in
/-- **`floorSurfOr_transfer` for two charts.** -/
theorem floorSurfOr_charts (hT : X.B.top = 0) (hT' : X'.B.top = 0) (e₁ : l' = l.map (ptIso 𝒜 h h' hr)) (hϑ : ∀ x, Angle (𝒪.φ x) (f.φ.chart (𝒪'.φ (ptIso 𝒜 h h' hr x))) 0) (M : CutKer c ≃L[ℝ] CutKer c')
    (hM : ∀ x, IsRelatedAlong 𝒜 𝒜' f.φ h h' D₀ D₁ (le_refl 2) 0 X.B.special X.𝓕.domainVar X'.𝓕.domainVar X.floorLev (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl x))
      (c'.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ (le_refl 2) 0 X'.𝓕.domainVar (X'.pointCon 𝒜') pts_subset_marked c').incl (M x))) 0) :
    Moves M (floorSurfOr 𝒜 h D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked (X.pointCon_isTransversal 𝒜 h) c (oneFloorOr X.B.top) hU hn hl)
      (floorSurfOr 𝒜' h' D₁ (le_refl 2) 0 X'.𝓕.domainVar (X'.pointCon 𝒜') pts_subset_marked (X'.pointCon_isTransversal 𝒜' h') c' (oneFloorOr X'.B.top) hU' hn' hl') (FormRel 𝒜 𝒜' f.φ h h' (le_refl 2) 0) := by
  haveI : Nonempty X.Srf.S := ⟨(X.A.nonempty 0).choose⟩
  haveI : Nonempty X'.Srf.S := ⟨(X'.A.nonempty 0).choose⟩
  have H := floorSurfOr_transfer_fin 𝒜 𝒜' f.φ (compatOn_iso f) (IsLocallyConstant.const r) (shift_eq hr) (u_iso f) h h' D₀ D₁ (le_refl 2) 0 X.𝓕.domainVar X'.𝓕.domainVar (𝓁 := X.floorLev) (𝓁' := X'.floorLev) (X.pointCon 𝒜) (X'.pointCon 𝒜')
    pts_subset_marked pts_subset_marked (X.pointCon_isTransversal 𝒜 h) (X'.pointCon_isTransversal 𝒜' h') c c' hU hU' (Z₀ := X.B.special) (Z₀' := X'.B.special)
  have a1 : ∀ y, f.φ.φ y ∈ X'.floorLev.cyl ↔ y ∈ X.floorLev.cyl := fun y => Building.isTrivialCyl_iso f y
  have a2 := H a1
  have a3 := a2 (X.splitsOff_cyl hT) (X'.splitsOff_cyl hT') X.finite_special X.pts_subset_special (Set.ext fun y => (mem_special_isoAt f y).symm)
  have a4 := a3 (X.marked_eq 𝒜) (X'.marked_eq 𝒜') X.condPts_notSpecial X'.condPts_notSpecial
  have a5 := fun hh => a4 X.holFields_marked' X'.holFields_marked' hn hl hh hn' hl'
  have a6 := a5 e₁
  have a7 := a6 hϑ (t := 0)
  have a8 := a7 M
  have a9 := a8 hM
  exact a9

/-- The isomorphism between the variables of the operators of the floors. -/
theorem exists_between_charts (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (ho' : HasOrbitEnds (endSystem δ X'.hB) J X'.B.a X'.B.u) (hD : CutVanishes D₀ X.condPts) (hD' : CutVanishes D₁ X'.condPts)
    (A : (KSrc X 𝒜 h) 0 ≃L[ℝ] (KSrc X' 𝒜' h') 0) {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} (n1 : ∀ q, N (N q) = 0) {N' : (KSrc X' 𝒜' h') 0 →L[ℝ] (KSrc X' 𝒜' h') 0} (n1' : ∀ q, N' (N' q) = 0)
    (hM : ∀ q, IsRelatedAlong 𝒜 𝒜' f.φ h h' D₀ D₁ (le_refl 2) 0 X.B.special X.𝓕.domainVar X'.𝓕.domainVar X.floorLev (X.lamOp 𝒜 h (unip N n1 q)) (X'.lamOp 𝒜' h' (unip N' n1' (A q))) 0) :
    ∃ M : CutKer c ≃L[ℝ] CutKer c', (∀ q, M (floorIso c hD (unip N n1 q)) = floorIso c' hD' (unip N' n1' (A q))) ∧
      ∀ x, IsRelatedAlong 𝒜 𝒜' f.φ h h' D₀ D₁ (le_refl 2) 0 X.B.special X.𝓕.domainVar X'.𝓕.domainVar X.floorLev (c.incl ((floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl x))
        (c'.incl ((floorSplit 𝒜' h' ho' D₁ (le_refl 2) 0 X'.𝓕.domainVar (X'.pointCon 𝒜') pts_subset_marked c').incl (M x))) 0 :=
  (exists_between_sub (G := KSrc X 𝒜 h) (G' := KSrc X' 𝒜' h') (floorIso c hD) (floorIso c' hD') A n1 n1').imp fun _ hh => ⟨hh.1, fun x => (hh.2 x).elim fun q e =>
    related_congr 𝒜 𝒜' f.φ h h' D₀ D₁ (le_refl 2) 0 X.𝓕.domainVar X'.𝓕.domainVar (hM q) (incl_split_of c ho hD e.1) (incl_split_of c' ho' hD' e.2)⟩

include hr in
/-- **The orientations of two charts.** `A` is an isomorphism of the variables such that `Λ (P q)` and `Λ' (P' A q)` describe the same variation, `P = 1 + N` and `P' = 1 + N'` unipotent with compact `N`, `N'`. -/
theorem chartOr_transfer (hD : CutVanishes D₀ X.condPts) (hD' : CutVanishes D₁ X'.condPts) (hT : X.B.top = 0) (hT' : X'.B.top = 0) (e₁ : l' = l.map (ptIso 𝒜 h h' hr)) (hϑ : ∀ x, Angle (𝒪.φ x) (f.φ.chart (𝒪'.φ (ptIso 𝒜 h h' hr x))) 0)
    (A : (KSrc X 𝒜 h) 0 ≃L[ℝ] (KSrc X' 𝒜' h') 0) {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} (n1 : ∀ q, N (N q) = 0) (n2 : IsCompactOperator N) {N' : (KSrc X' 𝒜' h') 0 →L[ℝ] (KSrc X' 𝒜' h') 0} (n1' : ∀ q, N' (N' q) = 0) (n2' : IsCompactOperator N')
    (hM : ∀ q, IsRelatedAlong 𝒜 𝒜' f.φ h h' D₀ D₁ (le_refl 2) 0 X.B.special X.𝓕.domainVar X'.𝓕.domainVar X.floorLev (X.lamOp 𝒜 h (unip N n1 q)) (X'.lamOp 𝒜' h' (unip N' n1' (A q))) 0) :
    Moves A (chartOr c hD hU hn hl) (chartOr c' hD' hU' hn' hl') (FormRel 𝒜 𝒜' f.φ h h' (le_refl 2) 0) := by
  obtain ⟨M, hM₁, hM₂⟩ := exists_between_charts c c' 𝒪.hasOrbitEnds 𝒪'.hasOrbitEnds hD hD' A n1 n1' hM
  exact (floorSurfOr_charts hr c c' hU hU' hn hl hn' hl' hT hT' e₁ hϑ M hM₂).through n1 n2 n1' n2' hM₁

end Transfer

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x x' : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hx' : x' ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx) (S' : CentreSetup a 𝔉 bp hx')

namespace CentreSetup

/-- **The decorations of two charts correspond to each other** under an isomorphism `f` of the centres: the orders of the punctures, and the rays up to positive factors. -/
def SameEnds (f : Building.Iso (bld S.T.i.X.hB) (bld S'.T.i.X.hB)) : Prop :=
  S'.d.toDeco.ends = S.d.toDeco.ends.map f.φ.φ ∧ ∀ y ∈ S.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S'.d.ray (f.φ.φ y) = r • f.φ.D y (S.d.ray y)

/-- **The derivative of a transition between two charts takes the orientation of the first chart to that of the second chart.** `A` is the derivative in the parametrizations; the decorations correspond to each other. The isomorphism `T` of the targets is `(T ζ)(e(y)) (Te v) = g_y (ζ(y) v)`. -/
theorem exists_glue_opOr {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S'.T.i.X.glued S'.T.i.X.center S'.T.i.X.center_mem)} (C : Perturbation.Change S.T.i.X S'.T.i.X S'.T.i.X.center_mem Φ₀) (A : S.Src 0 ≃L[ℝ] S'.Src 0)
    (hA : ∀ q, S'.Dgc (A q) = S.dtr S' C (S.Dgc q)) (hE : S.SameEnds S' (ChartData.isoAt Φ₀)) :
    Moves A S.opOr S'.opOr (FormRel S.𝒜 S'.𝒜 (ChartData.isoAt Φ₀).φ S.h S'.h (le_refl 2) 0) := by
  obtain ⟨r, hr⟩ := exists_isoShift S.top_eq (ChartData.isoAt Φ₀)
  obtain ⟨N, n1, n2, n3⟩ := S.exists_isVarOf
  obtain ⟨N', n1', n2', n3'⟩ := S'.exists_isVarOf
  have k1 : S'.l = S.l.map (ptIso S.𝒜 S.h S'.h hr) := order_iso hr (S'.order.trans (hE.1.trans (congrArg (List.map _) S.order.symm)))
  have k2 := angle_iso (𝒜 := S.𝒜) (h := S.h) (h' := S'.h) hr S.marked S'.marked hE.2
  have k3 := S.related S' C (A := (A : S.Src 0 →L[ℝ] S'.Src 0)) hA n3 n3'
  exact chartOr_transfer hr S.c S'.c S.uses S'.uses S.nodup S.all S'.nodup S'.all S.cut S'.cut S.top_eq S'.top_eq k1 k2 A n1 n2 n1' n2' k3

end CentreSetup

end Charts

end SFT
