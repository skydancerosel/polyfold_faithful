import SFT.Orientation.VariationsThin
import SFT.Orientation.BreakConstraints
import SFT.Orientation.ChartFloors

/-!
# The orientation of the constraints of two floors and of the glued surface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 9.2.

Let `X'` be a chart centred at a building with several floors, and `y` a building with one floor which is isomorphic to a member `Ψ'(p₀')` with all gluing parameters `≠ 0`, whose map is the one of the centre at the points off the discs of the nodal points. The section of `p₀'` itself is not the one of the centre, because the retraction of the chart changes it at the necks. The constraint points `z` of `X'` are points of the floors, and they are points of `y` (`CentreSetup.glPoint`).
The values of the constraint at `z` are in the same space `N_z` in both cases, so that the products over the points are the same space up to the order of the factors. The orientation of `∏ N_z` is the image of the complex orientation of `∏ T_z S`. Here these orientations are compared.

* `Orientation.ptsOr`: the orientation of `∏ N_p` from isomorphisms `ℝ² ≅ N_p` and complex structures on `ℝ²`; `PointCon.conOr`, `FreeCon.conOr` are of this form.
* `Orientation.joinPts`, **`Orientation.conjOr_joinPts`**: a set of points in two parts, in any order, with a complex linear change at every point.
* **`PointCon.conjOr_joinPts_restr`**: the orientation of the constraints is the sum of those on two parts of the surface.
* **`CentreSetup.conjOr_joinPts_glued`**: at `y`, the orientations of the constraints which are given up and of those which are kept have the sum `conOr` at the centre of `X'`.
* `ChartData.glueN`, `ChartData.glueN_apply`, **`CentreSetup.conjOr_glueN`**: the isomorphism `N₂ × N₁ ≅ N'` which is the identity of `N_z` for every point `z`; it takes the orientation of the constraints of the two parts to the one at `y`. **`CentreSetup.conjOr_glueN_floors`**: for the upper floors and the lowest floor of `X'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. Points with isomorphisms `ℝ² ≅ N_p` -/

namespace Orientation

section Join

variable {P P₂ P₁ : Type} (i₂ : P₂ → P) (i₁ : P₁ → P) (hi : Bijective (Sum.elim i₂ i₁)) (N : P → Type) [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)]

/-- The families over the two parts. -/
def splitPtsL : (∀ p, N p) →L[ℝ] ((∀ q, N (i₂ q)) × (∀ q, N (i₁ q))) := (ContinuousLinearMap.pi fun q => .proj (i₂ q)).prod (ContinuousLinearMap.pi fun q => .proj (i₁ q))

include hi in
theorem splitPtsL_bijective : Bijective (splitPtsL i₂ i₁ N) := by
  constructor
  · intro v w e
    funext p
    obtain ⟨q | q, rfl⟩ := hi.2 p
    · exact congrFun (congrArg Prod.fst e) q
    · exact congrFun (congrArg Prod.snd e) q
  · rintro ⟨v, w⟩
    let g := Equiv.ofBijective _ hi
    let f : ∀ s : P₂ ⊕ P₁, N (g s) := fun s => match s with
      | .inl q => v q
      | .inr q => w q
    have h : ∀ s, (Equiv.piCongrLeft N g) f (g s) = f s := Equiv.piCongrLeft_apply_apply N g f
    exact ⟨Equiv.piCongrLeft N g f, Prod.ext (funext fun q => h (.inl q)) (funext fun q => h (.inr q))⟩

variable [Fintype P] [Fintype P₂] [Fintype P₁] [∀ p, CompleteSpace (N p)]

/-- **The families over a set of points in two parts.** -/
def joinPts : ((∀ q, N (i₂ q)) × (∀ q, N (i₁ q))) ≃L[ℝ] (∀ p, N p) :=
  (ContinuousLinearEquiv.ofBijective (splitPtsL i₂ i₁ N) (LinearMap.ker_eq_bot.2 (splitPtsL_bijective i₂ i₁ hi N).1) (LinearMap.range_eq_top.2 (splitPtsL_bijective i₂ i₁ hi N).2)).symm

variable {N}

theorem eq_joinPts_iff {v} {w : ∀ p, N p} : w = joinPts i₂ i₁ hi N v ↔ (∀ q, w (i₂ q) = v.1 q) ∧ ∀ q, w (i₁ q) = v.2 q := by
  rw [joinPts, ContinuousLinearEquiv.eq_symm_apply]
  exact ⟨fun h => ⟨fun q => congrFun (congrArg Prod.fst h) q, fun q => congrFun (congrArg Prod.snd h) q⟩, fun h => Prod.ext (funext h.1) (funext h.2)⟩

theorem joinPts_left (v) (q : P₂) : joinPts i₂ i₁ hi N v (i₂ q) = v.1 q := ((eq_joinPts_iff i₂ i₁ hi).1 rfl).1 q
theorem joinPts_right (v) (q : P₁) : joinPts i₂ i₁ hi N v (i₁ q) = v.2 q := ((eq_joinPts_iff i₂ i₁ hi).1 rfl).2 q

theorem joinPts_symm_fst (w : ∀ p, N p) (q : P₂) : ((joinPts i₂ i₁ hi N).symm w).1 q = w (i₂ q) := by
  rw [← joinPts_left i₂ i₁ hi, ContinuousLinearEquiv.apply_symm_apply]
theorem joinPts_symm_snd (w : ∀ p, N p) (q : P₁) : ((joinPts i₂ i₁ hi N).symm w).2 q = w (i₁ q) := by
  rw [← joinPts_right i₂ i₁ hi, ContinuousLinearEquiv.apply_symm_apply]

end Join

section Pts

variable {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]

/-- The complex structure of `∏ ℝ²`. -/
def ptsRot (R : P → E2 →L[ℝ] E2) : (P → E2) →L[ℝ] (P → E2) := ContinuousLinearMap.pi fun p => R p ∘L .proj p

theorem ptsRot_sq {R : P → E2 →L[ℝ] E2} (hR : ∀ p v, R p (R p v) = -v) (v : P → E2) : ptsRot R (ptsRot R v) = -v := funext fun p => hR p (v p)

/-- **The orientation of `∏ N_p`** from isomorphisms `T_p : ℝ² ≅ N_p` and complex structures on `ℝ²`. -/
def ptsOr (T : ∀ p, E2 ≃L[ℝ] N p) {R : P → E2 →L[ℝ] E2} (hR : ∀ p v, R p (R p v) = -v) : Or (zK (∀ p, N p)) :=
  conjOr (ContinuousLinearEquiv.piCongrRight T) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (vcx (ptsRot_sq hR))

variable {P₂ P₁ : Type} [Fintype P₂] [Fintype P₁] (i₂ : P₂ → P) (i₁ : P₁ → P) (hi : Bijective (Sum.elim i₂ i₁))

/-- **A set of points in two parts.** If at every point the isomorphisms and the complex structures of the parts are those of the whole, up to a complex linear isomorphism `A_q` of `ℝ²`, then the orientation is the sum of those of the parts. -/
theorem conjOr_joinPts {T : ∀ p, E2 ≃L[ℝ] N p} {R : P → E2 →L[ℝ] E2} (hR : ∀ p v, R p (R p v) = -v)
    {T₂ : ∀ q, E2 ≃L[ℝ] N (i₂ q)} {R₂ : P₂ → E2 →L[ℝ] E2} (hR₂ : ∀ p v, R₂ p (R₂ p v) = -v) {T₁ : ∀ q, E2 ≃L[ℝ] N (i₁ q)} {R₁ : P₁ → E2 →L[ℝ] E2} (hR₁ : ∀ p v, R₁ p (R₁ p v) = -v)
    (h₂ : ∀ q, ∃ A : E2 ≃L[ℝ] E2, (∀ v, A (R₂ q v) = R (i₂ q) (A v)) ∧ ∀ v, T₂ q v = T (i₂ q) (A v)) (h₁ : ∀ q, ∃ A : E2 ≃L[ℝ] E2, (∀ v, A (R₁ q v) = R (i₁ q) (A v)) ∧ ∀ v, T₁ q v = T (i₁ q) (A v)) :
    conjOr (joinPts i₂ i₁ hi N) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (ptsOr T₂ hR₂) (ptsOr T₁ hR₁)) = ptsOr T hR := by
  choose A₂ a₂ b₂ using h₂
  choose A₁ a₁ b₁ using h₁
  rw [ptsOr, ptsOr, ← conjOr_sumK, sumK_vcx, ptsOr]
  let σ := ((ContinuousLinearEquiv.piCongrRight A₂).prodCongr (ContinuousLinearEquiv.piCongrRight A₁)).trans (joinPts i₂ i₁ hi fun _ => E2)
  have s₂ : ∀ v q, σ v (i₂ q) = A₂ q (v.1 q) := fun v q => joinPts_left i₂ i₁ hi (N := fun _ => E2) _ q
  have s₁ : ∀ v q, σ v (i₁ q) = A₁ q (v.2 q) := fun v q => joinPts_right i₂ i₁ hi (N := fun _ => E2) _ q
  have hσ : ∀ v, σ ((ptsRot R₂).prodMap (ptsRot R₁) v) = ptsRot R (σ v) := fun v => funext fun p => by
    obtain ⟨q | q, rfl⟩ := hi.2 p
    · exact (s₂ _ q).trans ((a₂ q _).trans (congrArg (R (i₂ q)) (s₂ v q).symm))
    · exact (s₁ _ q).trans ((a₁ q _).trans (congrArg (R (i₁ q)) (s₁ v q).symm))
  rw [← conjOr_vcx (prodJ_sq' (ptsRot_sq hR₂) (ptsRot_sq hR₁)) (ptsRot_sq hR) σ hσ (zK_equiv σ)]
  refine (conjOr_conjOr_congr _ _ (zK_equiv (σ.trans (ContinuousLinearEquiv.piCongrRight T))) (fun v => ?_) (fun _ => rfl) _).trans (conjOr_conjOr_congr _ _ (zK_equiv (σ.trans (ContinuousLinearEquiv.piCongrRight T))) (fun _ => rfl) (fun _ => rfl) _).symm
  refine ((eq_joinPts_iff i₂ i₁ hi).2 ⟨fun q => ?_, fun q => ?_⟩).symm
  · exact (congrArg (T (i₂ q)) (s₂ v q)).trans (b₂ q _).symm
  · exact (congrArg (T (i₁ q)) (s₁ v q)).trans (b₁ q _).symm

end Pts

end Orientation

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle EndSystem.Partition ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 2. The constraints on two parts of a surface -/

section Restr

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ]
  {K : Type} [Fintype K] {ϖ : K → Bool} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N) (hϖ : ∀ x i, x ∈ 𝒰.U i ↔ ϖ (𝓁.fl x) = i)

/-- The points of the two parts are all points. -/
theorem bijective_parts (f : P → Bool) : Bijective (Sum.elim (Subtype.val : {p // f p = true} → P) (Subtype.val : {p // f p = false} → P)) := by
  constructor
  · rintro (x | x) (y | y) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact absurd ((x.2.symm.trans (congrArg f e)).trans y.2) (by simp)
    · exact absurd ((x.2.symm.trans (congrArg f e)).trans y.2) (by simp)
    · exact congrArg Sum.inr (Subtype.ext e)
  · intro p
    cases hp : f p
    · exact ⟨.inr ⟨p, hp⟩, rfl⟩
    · exact ⟨.inl ⟨p, hp⟩, rfl⟩

include 𝒜 h

/-- The derivative of the map of a part at a point of a constraint. -/
theorem PointCon.d_restr (i : Bool) (q : {p // ϖ (𝓁.fl (𝒦.pt p)) = i}) : (𝒰.surf i).d (ambMap Φ (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)) ((𝒦.restr hϖ i).pt q) = X.d (ambMap Φ a u) (𝒦.pt q.1) := by
  have h1 : 𝒰.val i ((𝒦.restr hϖ i).pt q) = 𝒦.pt q.1 := 𝒦.restr_pt hϖ i q
  have h2 : 𝒰.val i ((𝒦.restr hϖ i).pt q) ∉ W.pts := h1 ▸ 𝒦.off q.1
  exact (d_part (hU := 𝒰.closed i) (h := ambMap Φ a u) ((smooth_ambMap 𝒜 (h.smooth _ h2).1 (h.smooth _ h2).2).mdifferentiableAt (n := ∞) (by simp))).trans (congrArg (X.d (ambMap Φ a u)) h1)

/-- The constraints on a part are transversal. -/
theorem PointCon.isTransversal_restr (ht : 𝒦.IsTransversal Φ a u) (i : Bool) : (𝒦.restr hϖ i).IsTransversal Φ (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y) := fun q => by
  have e : (𝒦.restr hϖ i).tan Φ (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) q = 𝒦.tan Φ a u q.1 := congrArg (𝒦.L q.1 ∘L ·) (𝒦.d_restr 𝒜 h 𝒰 hϖ i q)
  rw [e]; exact ht q.1

variable [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]

/-- **The orientation of the constraints is the sum of those on the two parts.** -/
theorem PointCon.conjOr_joinPts_restr (ht : 𝒦.IsTransversal Φ a u) (ht₂ : (𝒦.restr hϖ true).IsTransversal Φ (fun y => a (𝒰.val true y)) fun y => u (𝒰.val true y)) (ht₁ : (𝒦.restr hϖ false).IsTransversal Φ (fun y => a (𝒰.val false y)) fun y => u (𝒰.val false y)) :
    conjOr (joinPts _ _ (bijective_parts fun p => ϖ (𝓁.fl (𝒦.pt p))) N) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK ((𝒦.restr hϖ true).conOr ht₂) ((𝒦.restr hϖ false).conOr ht₁)) = 𝒦.conOr ht := by
  refine conjOr_joinPts (R := fun p => X.j.J (𝒦.pt p)) (R₂ := fun q => (𝒰.surf true).j.J ((𝒦.restr hϖ true).pt q)) (R₁ := fun q => (𝒰.surf false).j.J ((𝒦.restr hϖ false).pt q)) _ _ (bijective_parts _)
    (fun p => GWMemoir.General.J_J X.j (𝒦.pt p)) (fun q => GWMemoir.General.J_J _ _) (fun q => GWMemoir.General.J_J _ _)
    (fun q => ⟨.refl ℝ E2, fun v => ?_, fun v => ?_⟩) fun q => ⟨.refl ℝ E2, fun v => ?_, fun v => ?_⟩
  · exact congrArg (fun y => X.j.J y v) (𝒦.restr_pt hϖ true q)
  · exact congrArg (fun T : E2 →L[ℝ] ℝ × (ι → ℝ) => 𝒦.L q.1 (T v)) (𝒦.d_restr 𝒜 h 𝒰 hϖ true q)
  · exact congrArg (fun y => X.j.J y v) (𝒦.restr_pt hϖ false q)
  · exact congrArg (fun T : E2 →L[ℝ] ℝ × (ι → ℝ) => 𝒦.L q.1 (T v)) (𝒦.d_restr 𝒜 h 𝒰 hϖ false q)

end Restr

/-! ## 3. The constraints at the glued building -/

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {δ : WeightSequence J}

namespace ChartData

/-- At the centre of a chart the derivative of the constraint is `conTan`. -/
theorem tan_pointCon {X' : ChartData δ} (𝒜 : Ambient J (emC X'.L)) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) (z : X'.K.pts) (v : E2) : (X'.pointCon 𝒜).tan (emC X'.L) X'.B.a X'.B.u z v = X'.conTan z v := by
  have hs := h'.smooth _ (con_notMem_pts z.2)
  have ha := hs.1.mdifferentiableAt (by simp)
  have hu := hs.2.mdifferentiableAt (by simp)
  refine (congrArg ((X'.pointCon 𝒜).L z) (d_ambMap_eq 𝒜 (y := z.1) ha hu v)).trans ?_
  refine Prod.ext ((trL_tan 𝒜.emb _ _ _).trans ?_) (funext fun _ => rfl)
  exact congrArg (fun T : E2 →L[ℝ] _ => T v) ((((X'.K.type z).H.hasMFDerivAt (X'.B.u z)).comp (z : (NodedSurface.sigma X'.Y).S) hu.hasMFDerivAt).mfderiv).symm

/-- The points on trivial cylinders and the others are all constraint points. -/
theorem bijective_cylF_keptF (X' : ChartData δ) : Bijective (Sum.elim (fun z : X'.cylF => (⟨z, X'.cylF_subset z.2⟩ : X'.K.pts)) fun z : X'.keptF => (⟨z, X'.keptF_subset z.2⟩ : X'.K.pts)) := by
  constructor
  · rintro (x | x) (y | y) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : X'.K.pts → _) e))
    · exact absurd ((congrArg (Subtype.val : X'.K.pts → _) e : x.1 = y.1) ▸ x.2 : y.1 ∈ X'.cylF) (Finset.disjoint_left.1 X'.disjoint_keptF_cylF y.2)
    · exact absurd ((congrArg (Subtype.val : X'.K.pts → _) e : x.1 = y.1) ▸ y.2 : x.1 ∈ X'.cylF) (Finset.disjoint_left.1 X'.disjoint_keptF_cylF x.2)
    · exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : X'.K.pts → _) e))
  · intro z
    rcases (X'.pts_eq_keptF_union.subset (Finset.mem_coe.2 z.2)) with h | h
    · exact ⟨.inr ⟨z, h⟩, rfl⟩
    · exact ⟨.inl ⟨z, h⟩, rfl⟩

/-- **The identification of the values of the constraints** of two parts with those at `y`, for a decomposition `f` of the constraint points of `X'` into two sets: the identity of `N_z` for every point `z`. The points on trivial cylinders stand first at `y`. -/
def glueN (X' : ChartData δ) (f : X'.K.pts → Bool) : ((∀ z : {z // f z = true}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)) × (∀ z : {z // f z = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ))) ≃L[ℝ]
    ((∀ z : X'.cylF, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) × (∀ z : X'.keptF, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ))) :=
  (joinPts _ _ (bijective_parts f) fun z : X'.K.pts => RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)).trans (joinPts _ _ X'.bijective_cylF_keptF fun z : X'.K.pts => RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)).symm

/-- `glueN` takes the restrictions of a family over all points to its restrictions. -/
theorem glueN_apply (X' : ChartData δ) (f : X'.K.pts → Bool) (w : ∀ z : X'.K.pts, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) : X'.glueN f (fun z => w z.1, fun z => w z.1) = (fun z : X'.cylF => w ⟨z, X'.cylF_subset z.2⟩, fun z : X'.keptF => w ⟨z, X'.keptF_subset z.2⟩) := by
  have h1 : w = joinPts _ _ (bijective_parts f) (fun z : X'.K.pts => RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) (fun z => w z.1, fun z => w z.1) := (eq_joinPts_iff _ _ _).2 ⟨fun _ => rfl, fun _ => rfl⟩
  refine (congrArg (joinPts _ _ X'.bijective_cylF_keptF fun z : X'.K.pts => RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)).symm h1.symm).trans ?_
  exact Prod.ext (funext fun z => joinPts_symm_fst _ _ X'.bijective_cylF_keptF w z) (funext fun z => joinPts_symm_snd _ _ X'.bijective_cylF_keptF w z)

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

namespace CentreSetup

/-- **The derivative of the maps of `y` at a constraint point** is the one at the centre of `X'`, composed with a complex linear isomorphism. -/
theorem exists_glConL_cx (𝒜 : Ambient J (emC X'.L)) (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) (z : X'.K.pts) :
    ∃ A : E2 ≃L[ℝ] E2, (∀ v, A (S.T.i.X.Srf.j.J (S.glPoint C z) v) = X'.Srf.j.J z.1 (A v)) ∧
      ∀ v : E2, S.glConL C z (S.T.i.X.Srf.d (ambMap (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (S.glPoint C z) v) = (X'.pointCon 𝒜).tan (emC X'.L) X'.B.a X'.B.u z (A v) := by
  obtain ⟨T, t1, t2, t3⟩ := S.exists_glConL_tan C hr hv h0 h' z.2
  have hoff := (ChartData.off_con z.2).1
  obtain ⟨T', -, hT1, hT2, -⟩ := exists_glBack (F := X'.𝓕.T.F z.1.1) (X'.𝓕.parO p₀' z.1.1) (ChartData.parO_snd_eq_zero hp' h0 z.1.1) (S.glEmb C z.1.1) (p := z.1.2) fun w hw => hoff (mem_union.2 ⟨w, hw⟩)
  rw [S.glEmb_q C hoff] at hT1 hT2
  -- both maps transfer the fields
  have e1 : ∀ v, T (S.T.i.X.Srf.j.J (S.glPoint C z) v) = X'.Srf.j.J z.1 (T' v) := fun v => by
    have h1 := (t2 fun _ => v).trans (congrArg (fun w => (1 / 2 : ℝ) • (NodedSurface.sigma X'.Y).j.J z.1 w) (hT2 fun _ => v))
    rw [map_smul] at h1
    exact smul_right_injective E2 (by norm_num : (1 / 2 : ℝ) ≠ 0) h1
  have e2 : ∀ v, T' (S.T.i.X.Srf.j.J (S.glPoint C z) v) = X'.Srf.j.J z.1 (T' v) := hT1
  have e3 : ∀ v, T v = T' v := fun v => by
    have h1 := (e1 (S.T.i.X.Srf.j.J (S.glPoint C z) v)).trans (e2 _).symm
    rw [GWMemoir.General.J_J, map_neg, map_neg] at h1
    exact neg_injective h1
  refine ⟨.ofBijective T (LinearMap.ker_eq_bot.2 t1.1) (LinearMap.range_eq_top.2 t1.2), fun v => ?_, fun v => (t3 v).trans (ChartData.tan_pointCon 𝒜 h' z _).symm⟩
  exact (e1 v).trans (congrArg (X'.Srf.j.J z.1) (e3 v).symm)

variable (hc : S.T.i.X.floorLev.cyl = ∅) (j : Fin (X'.B.top + 1))

/-- **The orientation of the constraints at `y`.** The sum of the orientations of the constraints at the points on trivial cylinders of `X'` and of those which are kept is the orientation of the constraints at the centre of `X'`. -/
theorem conjOr_joinPts_glued (𝒜 : Ambient J (emC X'.L)) (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u)
    (ht : (X'.pointCon 𝒜).IsTransversal (emC X'.L) X'.B.a X'.B.u) (htk : (S.glCon C hc X'.keptF_subset X'.lev_keptF j).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (htf : (S.glFree C X'.cylF X'.cylF_subset).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) :
    conjOr (joinPts _ _ X'.bijective_cylF_keptF fun z : X'.K.pts => RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _)
      (sumK ((S.glFree C X'.cylF X'.cylF_subset).conOr htf) ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conOr htk)) = (X'.pointCon 𝒜).conOr ht :=
  conjOr_joinPts (R := fun z : X'.K.pts => X'.Srf.j.J z.1) (R₂ := fun z : X'.cylF => S.T.i.X.Srf.j.J (S.glPoint C z)) (R₁ := fun z : X'.keptF => S.T.i.X.Srf.j.J (S.glPoint C z)) _ _ X'.bijective_cylF_keptF
    (fun _ => GWMemoir.General.J_J _ _) (fun _ => GWMemoir.General.J_J _ _) (fun _ => GWMemoir.General.J_J _ _)
    (fun z => S.exists_glConL_cx C 𝒜 hr hv h0 h' ⟨z, X'.cylF_subset z.2⟩) fun z => S.exists_glConL_cx C 𝒜 hr hv h0 h' ⟨z, X'.keptF_subset z.2⟩

/-- **The orientation of the constraints of two parts and at `y`.** Let `X'` be centred at a building whose floors are divided into two parts, the part `true` first. Let `y` be isomorphic to the member `p₀'`, which has the complex structure of the centre, the maps of the centre off the discs, and all `r_l ≠ 0`.
Then `glueN` takes the sum of the orientations of the constraints on the two parts to the orientation of the constraints at `y` which is used in `floorOrFree`: first the points on trivial cylinders of `X'`, then the points which are kept. There is no sign, because all spaces `N_z` are even-dimensional. -/
theorem conjOr_glueN (𝒜 : Ambient J (emC X'.L)) (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u)
    (𝒰 : (endSystem δ X'.hB).Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {ϖ : Fin (X'.B.top + 1) → Bool} (hϖ : ∀ x i, x ∈ 𝒰.U i ↔ ϖ (X'.floorLev.fl x) = i)
    (ht₂ : ((X'.pointCon 𝒜).restr hϖ true).IsTransversal (emC X'.L) (fun y => X'.B.a (𝒰.val true y)) fun y => X'.B.u (𝒰.val true y)) (ht₁ : ((X'.pointCon 𝒜).restr hϖ false).IsTransversal (emC X'.L) (fun y => X'.B.a (𝒰.val false y)) fun y => X'.B.u (𝒰.val false y))
    (htk : (S.glCon C hc X'.keptF_subset X'.lev_keptF j).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (htf : (S.glFree C X'.cylF X'.cylF_subset).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) :
    conjOr (X'.glueN fun z => ϖ (X'.floorLev.fl z.1)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (((X'.pointCon 𝒜).restr hϖ true).conOr ht₂) (((X'.pointCon 𝒜).restr hϖ false).conOr ht₁)) =
      sumK ((S.glFree C X'.cylF X'.cylF_subset).conOr htf) ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conOr htk) := by
  have ht := X'.pointCon_isTransversal 𝒜 h'
  refine conjOr_injective (joinPts _ _ X'.bijective_cylF_keptF fun z : X'.K.pts => RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) ?_
  refine (conjOr_conjOr_congr _ _ (zK_equiv _) (fun v => ?_) (fun _ => rfl) _).trans (((X'.pointCon 𝒜).conjOr_joinPts_restr 𝒜 h' 𝒰 hϖ ht ht₂ ht₁).trans (S.conjOr_joinPts_glued C hc j 𝒜 hr hv h0 h' ht htk htf).symm)
  exact ContinuousLinearEquiv.apply_symm_apply _ _

/-- **The same for the upper floors and the lowest floor** of `X'`, with the constraints `partCon`, for which the splitting of the operators of the two parts is stated. -/
theorem conjOr_glueN_floors (𝒜 : Ambient J (emC X'.L)) (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) [∀ i, Fintype (X'.floorPart.sys i).Γ]
    (ht₂ : (X'.partCon 𝒜 true).IsTransversal (emC X'.L) (fun y => X'.B.a (X'.floorPart.val true y)) fun y => X'.B.u (X'.floorPart.val true y)) (ht₁ : (X'.partCon 𝒜 false).IsTransversal (emC X'.L) (fun y => X'.B.a (X'.floorPart.val false y)) fun y => X'.B.u (X'.floorPart.val false y))
    (htk : (S.glCon C hc X'.keptF_subset X'.lev_keptF j).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (htf : (S.glFree C X'.cylF X'.cylF_subset).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) :
    conjOr (X'.glueN fun z => X'.isUpper (X'.floorLev.fl z.1)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK ((X'.partCon 𝒜 true).conOr ht₂) ((X'.partCon 𝒜 false).conOr ht₁)) =
      sumK ((S.glFree C X'.cylF X'.cylF_subset).conOr htf) ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conOr htk) :=
  S.conjOr_glueN C hc j 𝒜 hr hv h0 h' X'.floorPart X'.mem_floorPart ht₂ ht₁ htk htf

end CentreSetup

end All

end SFT
