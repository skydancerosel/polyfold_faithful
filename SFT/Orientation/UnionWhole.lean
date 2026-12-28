import SFT.Orientation.UnionBlocks
import SFT.Orientation.UnionPartition
import SFT.Orientation.FaceCentreRead

/-!
# The block form when the part is the whole building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17, §18.3–18.4.

The building `B` has one floor and no nodes between floors, and `j : C → B` is the inclusion of a part. If `j` is onto, then there are no other components, and the second factor of the block form of `UnionBlocks.lean` is `0 → 0`.

* **`BuildingData.Agree.exists_isoOnto`**: the isomorphism `σ : B → C` with `j ∘ σ = id`.
* `CentreSetup.IsoRel`: the tangent vectors at `C` are the restrictions of those at `B`, read by an isomorphism; `CentreSetup.isoRel_of_agree`: this follows from `CentreSetup.IsRestrPair`.
* **`CentreSetup.exists_glue_onto`**: the isomorphisms of the tangent spaces and of the fibres, which take the linearization at `B` into the one at `C` and the orientations into each other.
* **`CentreSetup.exists_isSplit_onto`**: the same as a block form with the second factor `0 → 0`, whose orientation does not depend on the buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

/-! ## 1. The second factor `0 → 0` -/

section Trivial

/-- The operator `0 → 0`. -/
def Orientation.voidOp : FredholmOp PUnit.{1} PUnit.{1} := zK PUnit.{1}

theorem Orientation.isIso_voidOp : IsIso voidOp := ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

/-- The orientation `1 ⊗ 1*` of the operator `0 → 0`. -/
def Orientation.voidOr : Or voidOp := unitOr isIso_voidOp

variable {E K E₁ K₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [CompleteSpace K₁]
  {S : FredholmOp E K} {r : Or S} {S₁ : FredholmOp E₁ K₁} {r₁ : Or S₁}

/-- **An isomorphism of the operators is a block form with the second factor `0 → 0`.** -/
theorem Orientation.isSplit_of_glue {α : E ≃L[ℝ] E₁} {γ : K ≃L[ℝ] K₁} (n : Orientation.Near α γ S S₁) (h : glue n r = r₁) (hop : ∀ t, γ (S.1 t) = S₁.1 (α t)) :
    Orientation.IsSplit S r S₁ r₁ S₁ voidOp voidOr (α.trans (inlEquiv E₁ PUnit.{1})) (γ.trans (inlEquiv K₁ PUnit.{1})) (ContinuousLinearEquiv.refl ℝ E₁) (ContinuousLinearEquiv.refl ℝ K₁) 0 where
  fst x x₁ hx := (congrArg S₁.1 (show x₁ = α x from hx)).trans (hop x).symm
  or := by
    have h1 : Orientation.Near (inlEquiv E₁ PUnit.{1}) (inlEquiv K₁ PUnit.{1}) S₁ (prodOp S₁ voidOp) := near_of_eq fun _ => rfl
    have h2 : Orientation.Near (ContinuousLinearEquiv.refl ℝ E₁) (ContinuousLinearEquiv.refl ℝ K₁) S₁ S₁ := near_of_eq fun _ => rfl
    refine ⟨n.trans h1, h2, ?_⟩
    rw [← glue_glue n h1 (n.trans h1), h, glue_inlEquiv h1 isIso_voidOp, glue_refl, sgn_of_even Even.zero]
    rfl

end Trivial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The isomorphism -/

section Onto

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {j : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

theorem tm_id' (X : NodedSurface) (y : X.S) (t : E2) : tm X X id y t = t := congrArg (fun L : E2 →L[ℝ] E2 => L t) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := y))

/-- **The isomorphism `σ` with `j ∘ σ = id`**, if the inclusion `j` is onto. -/
theorem BuildingData.Agree.exists_isoOnto (h : BuildingData.Agree j C B 0) (hj : Surjective j) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hC : C.IsBuilding 3 (δ.δ 0).δ) :
    ∃ σ : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y'), (∀ z, j (σ.φ z) = z) ∧ CompatOn σ (endSystem δ hB) (endSystem δ hC) := by
  have hp : IsPartOf (J := J) (endSystem δ hB) (bld hB) (id : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S) :=
    ⟨isEmb_iso (NodedSurface.Iso.refl _), tm_id' _, fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  have hr : range (fun z => (Building.Iso.refl (bld hB)).φ.φ (id z)) = range fun y => (Building.Iso.refl (bld hB)).φ.φ (j y) := by
    ext x
    exact ⟨fun _ => hj x, fun _ => ⟨x, rfl⟩⟩
  obtain ⟨σ, hσ⟩ := hp.exists_iso (v := bld hC) (γ := bld hB) h (Building.Iso.refl _) (Building.Iso.refl _) hr
  have hc := hp.compatOn (v := bld hC) (γ := bld hB) h hσ (Building.Iso.refl _)
  exact ⟨σ, hσ, ⟨hc.Γ, hc.D, hc.w⟩⟩

variable {h : BuildingData.Agree j C B 0} {σ : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y')} (hσ : ∀ z, j (σ.φ z) = z)
include h hσ

/-- The differential of `j` along the isomorphism. -/
theorem BuildingData.Agree.tm_isoOnto (z) (t : E2) : tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) j (σ.φ z) (σ.D z t) = t :=
  (h.emb.tm_comp (isEmb_iso σ) z t).symm.trans ((congrArg (fun φ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S => tm (NodedSurface.sigma Y) (NodedSurface.sigma Y) φ z t) (funext hσ)).trans (tm_id' _ z t))

theorem BuildingData.Agree.a_isoOnto (z) : B.a z = C.a (σ.φ z) := (congrArg B.a (hσ z)).symm.trans (h.a _).symm

theorem BuildingData.Agree.u_isoOnto (z) : B.u z = C.u (σ.φ z) := (congrArg B.u (hσ z)).symm.trans (h.u _).symm

theorem BuildingData.Agree.special_isoOnto (hB : B.IsBuilding 3 (δ.δ 0).δ) : σ.φ ⁻¹' C.special = B.special := by
  ext z
  exact (h.special hB.floor_node (σ.φ z)).symm.trans (iff_of_eq (congrArg (· ∈ B.special) (hσ z)))

theorem BuildingData.Agree.pull_isoOnto {A : Omega01 (NodedSurface.sigma Y).j} {A' : Omega01 (NodedSurface.sigma Y').j}
    (hA : ∀ y v, tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) j y (A'.val y v) = A.val (j y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) j y v)) :
    (isoHol (NodedSurface.Iso.refl (NodedSurface.sigma Y))).pullΩ A = (isoHol σ).pullΩ A' :=
  Omega01.ext fun z v => σ.D_injective z (h.emb.tm_injective (σ.φ z) (by
    have e3 : ((isoHol (NodedSurface.Iso.refl (NodedSurface.sigma Y))).pullΩ A).val z v = A.val z v := by
      have h1 := D_pullΩ (e := NodedSurface.Iso.refl (NodedSurface.sigma Y)) A z v
      rw [NodedSurface.Iso.D_refl] at h1
      exact h1
    have e4 := hA (σ.φ z) (σ.D z v)
    rw [h.tm_isoOnto hσ z v, hσ z] at e4
    exact (h.tm_isoOnto hσ z _).trans (e3.trans (e4.symm.trans (congrArg (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) j (σ.φ z)) (D_pullΩ (e := σ) A' z v)).symm))))

end Onto

/-! ## 3. Values and forms read by two isomorphisms -/

section Read

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {Ψ : Q → κ → ℝ} {Ψ' : Q → κ' → ℝ}

/-- The change of the embedding depends only on the point of the image. -/
theorem tanG_congr_point {X X' X₂ : NodedSurface} {e : X.Iso X₂} {e' : X'.Iso X₂} (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ') (u' : X₂.S → Q) {z : X.S} {z' : X'.S} (h : e.φ z = e'.φ z') (w : ℝ × (κ → ℝ)) : tanG e ℬ ℬ' u' z w = tanG e' ℬ ℬ' u' z' w :=
  congrArg (fun y => (tanChange ℬ ℬ' (Ψ (u' y)) ∘L ℬ.aP (Ψ (u' y))) w) h

theorem values_shift_iso {X X₂ : NodedSurface} {W : EndSystem X} {u : X.S → Q} (𝒜 : Ambient J Φ) (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ') {σ : X.Iso X₂} {u' : X₂.S → Q} (hu : ∀ z, u z = u' (σ.φ z))
    (g : X.S → ℝ × (κ → ℝ)) (g' : X₂.S → ℝ × (κ' → ℝ)) {φ : X.S → ℝ × (ι → ℝ)} {r : ℝ} (hg : ∀ z ∉ W.pts, g' (σ.φ z) = tanG σ ℬ ℬ' u' z (g z + (r, 0)))
    (hw : ∀ z ∉ W.pts, 𝒜.aP (Φ (u z)) (φ z) = φ z ∧ g z = tanG (NodedSurface.Iso.refl X) 𝒜 ℬ u z (φ z)) :
    ∀ z ∉ W.pts, 𝒜.aP (Φ (u z)) (φ z + (r, 0)) = φ z + (r, 0) ∧ g' (σ.φ z) = tanG σ 𝒜 ℬ' u' z (φ z + (r, 0)) := fun z hz =>
  ⟨aP_add_shift 𝒜 _ (hw z hz).1 r, (hg z hz).trans ((congrArg (fun w => tanG σ ℬ ℬ' u' z (w + (r, 0))) (hw z hz).2).trans
    (tanG_shift_trans (W := W) (u := u) 𝒜 ℬ ℬ' (fun z _ => hu z) hz (hw z hz).1 (e₂ := NodedSurface.Iso.refl X) (u₂ := u) (y₂ := z) rfl r))⟩

theorem form_eq_of_ev {X X₂ : NodedSurface} {W : EndSystem X} {W₂ : EndSystem X₂} [Fintype W.Γ] [DecidableEq W.Γ] [Fintype W₂.Γ] [DecidableEq W₂.Γ] {a : X.S → ℝ} {u : X.S → Q} (𝒜 : Ambient J Φ) (hm : W.IsSmoothCylMap J.Jtilde a u)
    (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ') {σ : X.Iso X₂} {a' : X₂.S → ℝ} {u' : X₂.S → Q} (hm' : W₂.IsSmoothCylMap J.Jtilde a' u') (hu : ∀ z, u z = u' (σ.φ z))
    (η : ((mapBundle ℬ hm).sp 2 (le_refl 2)) 0) (η' : ((mapBundle ℬ' hm').sp 2 (le_refl 2)) 0)
    (hg : ∀ z ∉ W.pts, ∀ v, (mapBundle ℬ' hm').ev (le_refl 2) 0 (σ.φ z) η' (σ.D z v) = tanG σ ℬ ℬ' u' z ((mapBundle ℬ hm).ev (le_refl 2) 0 z η v))
    {ζ ζ' : ((mapBundle 𝒜 hm).sp 2 (le_refl 2)) 0} (hζ : ∀ z ∉ W.pts, ∀ v, (mapBundle ℬ hm).ev (le_refl 2) 0 ((NodedSurface.Iso.refl X).φ z) η ((NodedSurface.Iso.refl X).D z v) = tanG (NodedSurface.Iso.refl X) 𝒜 ℬ u z ((mapBundle 𝒜 hm).ev (le_refl 2) 0 z ζ v))
    (hζ' : ∀ z ∉ W.pts, ∀ v, (mapBundle ℬ' hm').ev (le_refl 2) 0 (σ.φ z) η' (σ.D z v) = tanG σ 𝒜 ℬ' u' z ((mapBundle 𝒜 hm).ev (le_refl 2) 0 z ζ' v)) : ζ = ζ' := by
  refine (mapBundle 𝒜 hm).ev_inj fun z => ?_
  by_cases hz : z ∈ W.pts
  · exact (((mapBundle 𝒜 hm).ev_mem_forms _).1.zero z hz).trans (((mapBundle 𝒜 hm).ev_mem_forms _).1.zero z hz).symm
  · refine ContinuousLinearMap.ext fun v => ?_
    have p2 : ∀ ξ, 𝒜.aP (Φ (u z)) ((mapBundle 𝒜 hm).ev (le_refl 2) 0 z ξ v) = (mapBundle 𝒜 hm).ev (le_refl 2) 0 z ξ v := fun ξ => ((mapBundle 𝒜 hm).ev_mem_forms ξ).1.proj hz v
    have e4 := tanG_shift_trans (W := W) (u := u) 𝒜 ℬ ℬ' (fun z _ => hu z) hz (p2 ζ) (e₂ := NodedSurface.Iso.refl X) (u₂ := u) (y₂ := z) rfl 0
    rw [show ((0 : ℝ), (0 : κ → ℝ)) = 0 from rfl, show ((0 : ℝ), (0 : ι → ℝ)) = 0 from rfl, add_zero, add_zero] at e4
    have e5 := (hζ' z hz v).symm.trans ((hg z hz v).trans ((congrArg (tanG σ ℬ ℬ' u' z) ((congrArg (fun L : E2 →L[ℝ] E2 => (mapBundle ℬ hm).ev (le_refl 2) 0 z η (L v)) (NodedSurface.Iso.D_refl z)).symm.trans (hζ _ hz v))).trans e4))
    exact (tanG_injOn (W := W) (u := u) (hu := fun z _ => hu z) (𝒜 := 𝒜) (𝒜' := ℬ') (e := σ) hz (p2 _) (p2 _) e5).symm

end Read

section Unique

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} {𝒜 : Ambient J Φ} {h : W.IsSmoothCylMap J.Jtilde a u} {D₀ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty X.S] {Z₀ Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar X.j Z V} {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {𝒦 : PointCon 𝓁 ι P N}

/-- Two elements of a floor with the same variation and with values which differ by a shift are equal. -/
theorem VarRel.eq_of_floor_shift (ho : HasOrbitEnds W J a u) (hcyl : 𝓁.cyl = ∅) (hW : W.pts ⊆ Z) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁}
    {x₁ x₂ : LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)} {Z₁ : Set X.S} (hZ₁ : Z₁ = Z₀) {φ : X.S → ℝ × (ι → ℝ)} {A : Omega01 X.j} {r r₁ r₂ : ℝ}
    (h₁ : VarRel Φ W.pts a u Z₀ (fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x₁)).2) (𝒱.A (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x₁)).1) φ A r₁)
    (h₂ : VarRel Φ W.pts a u Z₁ (fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x₂)).2) (𝒱.A (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x₂)).1) (fun y => φ y + (r, 0)) A r₂) : x₁ = x₂ := by
  subst hZ₁
  exact (VarRel.eq_of_floor ho hcyl hW hZ hol ht ((h₁.trans (VarRel.of_shift rfl fun _ _ => rfl)).trans h₂.symm)).1

end Unique

/-! ## 4. The operators and the orientations -/

section Centre

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {x' : R.S.A.X.PObj.Level 1} {hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet} (S' : CentreSetup R 𝔉 bp hys') {p' : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x')}
  (𝒜 : Ambient J Φ) (σ : S.T.i.X.Srf.Iso S'.T.i.X.Srf)

/-- **The tangent vectors at `x'` are those at `x`**, read by the isomorphism `σ`, up to a shift, and the operators `T`, `T'` correspond to each other. -/
structure CentreSetup.IsoRel (T : ↥p.T →L[ℝ] ↥p.K) (T' : ↥p'.T →L[ℝ] ↥p'.K) (Rel : ↥p.T → ↥p'.T → Prop) : Prop where
  total : ∀ t, ∃ t', Rel t t'
  reads : ∀ t t', Rel t t' → ∀ φ A, S.Reads (endSystem δ S.T.i.X.hB) 𝒜 S.T.i.X.B.u (NodedSurface.Iso.refl S.T.i.X.Srf) t φ A → ∃ r : ℝ, S'.Reads (endSystem δ S.T.i.X.hB) 𝒜 S.T.i.X.B.u σ t' (fun y => φ y + (r, 0)) A
  op : ∀ t t', Rel t t' → ∀ ζ ζ', S.IsReadK 𝒜 S.h (NodedSurface.Iso.refl S.T.i.X.Srf) p (T t) ζ → S'.IsReadK 𝒜 S.h σ p' (T' t') ζ' → ζ = ζ'

variable {S S'} {j : S'.T.i.X.Srf.S → S.T.i.X.Srf.S} {h : BuildingData.Agree j S'.T.i.X.B S.T.i.X.B 0} {h0 : S.T.i.X.B.top = 0} {τ : ((h.parts h0 S.T.i.X.hB).surf true).Iso S'.T.i.X.Srf} {σ}

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- **The restriction along an inclusion which is onto.** If `Rel t t'` gives that `t'` and `T' t'` are the restrictions of `t` and `T t`, then `Rel` has the properties of `CentreSetup.IsoRel`. -/
theorem CentreSetup.isoRel_of_agree (hσ : ∀ z, j (σ.φ z) = z) (hj : Surjective j) (hτ : ∀ z, j (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z)
    {T : ↥p.T →L[ℝ] ↥p.K} {T' : ↥p'.T →L[ℝ] ↥p'.K} {Rel : ↥p.T → ↥p'.T → Prop} (total : ∀ t, ∃ t', Rel t t') (hr : ∀ t t', Rel t t' → CentreSetup.IsRestrPair S S' j h h0 τ t t' (T t) (T' t')) :
    CentreSetup.IsoRel S S' 𝒜 σ T T' Rel := by
  have hz : ∀ z : S.T.i.X.Srf.S, ∃ z', (h.parts h0 S.T.i.X.hB).val true z' = z := fun z => exists_pval (hU := (h.parts h0 S.T.i.X.hB).closed true) (hj z)
  have hp : ∀ z', (h.parts h0 S.T.i.X.hB).val true z' ∉ (endSystem δ S.T.i.X.hB).pts → z' ∉ ((h.parts h0 S.T.i.X.hB).sys true).pts := fun z' h1 h2 => h1 ((pts_restr ((h.parts h0 S.T.i.X.hB).sat true)).1 h2)
  have he : ∀ z', σ.φ ((h.parts h0 S.T.i.X.hB).val true z') = τ.φ z' := fun z' => h.emb.emb.injective ((hσ _).trans (hτ z').symm)
  have hD : ∀ z' v, σ.D ((h.parts h0 S.T.i.X.hB).val true z') v = τ.D z' v := fun z' v => h.emb.tm_injective (τ.φ z') (by
    have e1 := h.tm_isoOnto hσ ((h.parts h0 S.T.i.X.hB).val true z') v
    rw [he z'] at e1
    exact e1.trans (h.tm_partIso hτ z' v).symm)
  refine ⟨total, fun t t' hrel φ A hφ => ?_, fun t t' hrel ζ ζ' hζ hζ' => ?_⟩
  · refine Exists.elim hφ fun w₁ G₁ => Exists.elim ((hr t t' hrel).vals w₁ G₁.1) fun w' G => Exists.elim G.2.1 fun r hr' => ⟨r, w', G.1, G₁.2.1.trans (h.pull_isoOnto hσ G.2.2), ?_⟩
    refine values_shift_iso (W := endSystem δ S.T.i.X.hB) 𝒜 S.𝒜 S'.𝒜 (h.u_isoOnto hσ) (fun y => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) y w₁.2) (fun y => fullEv 0 (isMatched_mapBundle S'.𝒜 S'.h) (S'.D₀.fields S'.𝒜 S'.h) (le_refl 2) y w'.2) (fun z hz1 => ?_) G₁.2.2
    refine Exists.elim (hz z) fun z' e => ?_
    subst e
    exact (congrArg (fun y => fullEv 0 (isMatched_mapBundle S'.𝒜 S'.h) (S'.D₀.fields S'.𝒜 S'.h) (le_refl 2) y w'.2) (he z')).trans ((hr' z' (hp z' hz1)).trans (tanG_congr_point S.𝒜 S'.𝒜 S'.T.i.X.B.u (he z').symm _))
  · have key := form_eq_of_ev (X := S.T.i.X.Srf) (X₂ := S'.T.i.X.Srf) (W := endSystem δ S.T.i.X.hB) (W₂ := endSystem δ S'.T.i.X.hB) (a := S.T.i.X.B.a) (u := S.T.i.X.B.u) (a' := S'.T.i.X.B.a) (u' := S'.T.i.X.B.u) (σ := σ) 𝒜 S.h S.𝒜 S'.𝒜 S'.h (h.u_isoOnto hσ) (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) (T t)) (readK p' (p' := S'.T.centrePt S'.T.mem hys') (S'.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) (T' t')) (fun z hz1 v => by
      refine Exists.elim (hz z) fun z' e => ?_
      subst e
      exact (congrArg₂ (fun y v => (mapBundle S'.𝒜 S'.h).ev (le_refl 2) 0 y (readK p' (p' := S'.T.centrePt S'.T.mem hys') (S'.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) (T' t')) v) (he z') (hD z' v)).trans (((hr t t' hrel).forms z' (hp z' hz1) v).trans (tanG_congr_point S.𝒜 S'.𝒜 S'.T.i.X.B.u (he z').symm _))) (ζ := ζ) (ζ' := ζ')
    unfold CentreSetup.IsReadK at hζ hζ'
    with_reducible exact key hζ hζ'

include h in
set_option maxHeartbeats 4000000 in
-- the types of the choices are large
/-- **The operators and the orientations at a building and at a part `j : C → B` which is the whole building.** The orders of the punctures and the markers correspond to each other under `j`. Then there are isomorphisms `α` of the tangent spaces and `γ` of the fibres, where `α` is the restriction, which take the linearizations and the orientations into each other. -/
theorem CentreSetup.exists_glue_onto (hσ : ∀ z, j (σ.φ z) = z) (hcσ : CompatOn σ (endSystem δ S.T.i.X.hB) (endSystem δ S'.T.i.X.hB))
    (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hcy' : ∀ z, ¬ S'.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T' : ↥p'.T →L[ℝ] ↥p'.K} (hT' : T' ∈ p'.linSet R.F)
    {Rel : ↥p.T → ↥p'.T → Prop} (hR : CentreSetup.IsoRel S S' 𝒜 σ T T' Rel)
    (hray : ∀ y ∈ S.T.i.X.B.punct, ∃ s : ℝ, 0 < s ∧ S'.d.ray (σ.φ y) = s • σ.D y (S.d.ray y)) (el : S'.l.map (fun x => x.1) = S.l.map fun x => σ.φ x.1) :
    ∃ (α : ↥p.T ≃L[ℝ] ↥p'.T) (γ : ↥p.K ≃L[ℝ] ↥p'.K) (n : Orientation.Near α γ (ptOpr hF.2 p hT) (ptOpr hF.2 p' hT')),
      glue n (readOr hF.2 hys (S.or hd hF hsec) hT) = readOr hF.2 hys' (S'.or hd hF hsec) hT' ∧ (∀ t t', Rel t t' → t' = α t) ∧ ∀ t, γ (T t) = T' (α t) := by
  have n1 : Nonempty S.T.i.X.Srf.S := S.T.i.X.nonempty_srf
  let c₀ := compatOn_refl (endSystem δ S.T.i.X.hB)
  have l₀ : IsLocallyConstant fun _ : S.T.i.X.Srf.S => (0 : ℝ) := IsLocallyConstant.const (0 : ℝ)
  have hcl : (S.curveLev c₀ Unit).cyl = ∅ := eq_empty_of_forall_notMem fun z hz => hcy _ hz
  have ht := S.curveCon_isTransversal 𝒜 c₀ l₀ (fun _ _ => (add_zero _).symm) (fun _ _ => rfl) Unit
  refine Exists.elim (exists_cut ((S.curveCon 𝒜 c₀ Unit).conV 𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.DefPar) ((S.curveCon 𝒜 c₀ Unit).conV_surjective 𝒜 S.h S.D₀ (le_refl 2) 0 ht)) fun X₁ C => Exists.elim C fun _ C => Exists.elim C fun _ C => Exists.elim C fun _ C => Exists.elim (exists_true_iff_nonempty.2 C) fun c _ => ?_
  have hsp : σ.φ ⁻¹' S'.T.i.X.B.special = (NodedSurface.Iso.refl S.T.i.X.Srf).φ ⁻¹' S.T.i.X.B.special := h.special_isoOnto hσ S.T.i.X.hB
  have hcx : ∀ z ∉ (endSystem δ S.T.i.X.hB).pts, S.T.i.X.B.a z = S'.T.i.X.B.a (σ.φ z) + 0 := fun z _ => (h.a_isoOnto hσ z).trans (add_zero _).symm
  have hcu : ∀ z ∉ (endSystem δ S.T.i.X.hB).pts, S.T.i.X.B.u z = S'.T.i.X.B.u (σ.φ z) := fun z _ => h.u_isoOnto hσ z
  refine Exists.elim (S.exists_glue_any (𝒜 := 𝒜) (K := Unit) (p := p) (e := NodedSurface.Iso.refl S.T.i.X.Srf) S.h c₀ l₀ (fun _ _ => (add_zero _).symm) (fun _ _ => rfl) hcy hd hF hsec hT S.D₀ (S.T.i.X.𝓕.domainVar.pull (NodedSurface.Iso.refl S.T.i.X.Srf)) hcl (S.curveCon 𝒜 c₀ Unit) (S.pts_subset_curveZ c₀) ht c (S.curveZ_eq 𝒜 c₀ Unit) (S.curveCon_notMem 𝒜 c₀ Unit) S.holFields_curveZ
    S.uses S.nodup S.all (order_eq (c := fun _ => (0 : ℝ)) c₀ 𝒜 l₀ (fun _ _ => (add_zero _).symm) (fun _ _ => rfl) S.h S.h rfl) (angle_of_marked (c := fun _ => (0 : ℝ)) c₀ 𝒜 l₀ (fun _ _ => (add_zero _).symm) (fun _ _ => rfl) S.h S.h S.marked S.marked fun y _ => ⟨1, one_pos, by rw [one_smul, NodedSurface.Iso.D_refl]; rfl⟩)) fun α G => Exists.elim G fun γ G => Exists.elim G fun nc G => ?_
  refine Exists.elim (S'.exists_glue_any (𝒜 := 𝒜) (K := Unit) (p := p') (e := σ) S.h hcσ l₀ hcx hcu hcy' hd hF hsec hT' S.D₀ (S.T.i.X.𝓕.domainVar.pull (NodedSurface.Iso.refl S.T.i.X.Srf)) hcl (S.curveCon 𝒜 c₀ Unit) (S.pts_subset_curveZ c₀) ht c ((S.curveZ_eq 𝒜 c₀ Unit).trans (congrArg (· ∪ range (S.curveCon 𝒜 c₀ Unit).pt) hsp.symm)) (fun q hq => S.curveCon_notMem 𝒜 c₀ Unit q (hsp.subset hq)) S.holFields_curveZ
    S.uses S.nodup S.all (order_eq (c := fun _ => (0 : ℝ)) hcσ 𝒜 l₀ hcx hcu S.h S'.h el) (angle_of_marked (c := fun _ => (0 : ℝ)) hcσ 𝒜 l₀ hcx hcu S.h S'.h S.marked S'.marked hray)) fun α' G' => Exists.elim G' fun γ' G' => Exists.elim G' fun nc' G' => ?_
  have h1 : ∀ t t', Rel t t' → α.symm t = α'.symm t' := fun t t' hr => by
    refine Exists.elim (G.1 t) fun φ hh => Exists.elim hh fun A' hφ => ?_
    refine Exists.elim (hR.reads t t' hr φ A' hφ) fun r₀ h2 => ?_
    refine Exists.elim (G'.2.1 t' _ _ h2) fun r₁ h3 => ?_
    refine Exists.elim (G.2.1 t φ A' hφ) fun r₂ h4 => ?_
    exact VarRel.eq_of_floor_shift S.𝒪.hasOrbitEnds hcl (S.pts_subset_curveZ c₀) (S.curveZ_eq 𝒜 c₀ Unit) S.holFields_curveZ ht hsp h4 h3
  have h2 : ∀ t t', Rel t t' → t' = (α.symm.trans α') t := fun t t' hr => ((congrArg α' (h1 t t' hr)).trans (α'.apply_symm_apply t')).symm
  refine ⟨α.symm.trans α', γ.symm.trans γ', nc.symm.trans nc', ?_, h2, fun t => ?_⟩
  · refine (glue_glue nc.symm nc' (nc.symm.trans nc') _).symm.trans ((congrArg (glue nc') ?_).trans G'.2.2.2)
    exact (congrArg (glue nc.symm) G.2.2.2.symm).trans (glue_symm_glue nc _)
  · refine Exists.elim (hR.total t) fun t' hr => ?_
    have h3 := hR.op t t' hr _ _ (G.2.2.1 (T t)) (G'.2.2.1 (T' t'))
    exact ((congrArg γ' h3).trans (γ'.apply_symm_apply (T' t'))).trans (congrArg T' (h2 t t' hr))

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- **The block form at a building and at a part `j : C → B` which is the whole building.** The second factor is the operator `0 → 0` with the orientation `voidOr`, the same for all buildings; the first component of `A` is the restriction. -/
theorem CentreSetup.exists_isSplit_onto (hj : Surjective j) (hτ : ∀ z, j (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z)
    (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hcy' : ∀ z, ¬ S'.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) {T' : ↥p'.T →L[ℝ] ↥p'.K} (hT' : T' ∈ p'.linSet R.F)
    {Rel : ↥p.T → ↥p'.T → Prop} (total : ∀ t, ∃ t', Rel t t') (hr : ∀ t t', Rel t t' → CentreSetup.IsRestrPair S S' j h h0 τ t t' (T t) (T' t'))
    (hray : ∀ y ∈ S'.T.i.X.B.punct, ∃ r : ℝ, 0 < r ∧ S.d.ray (j y) = r • tm S'.T.i.X.Srf S.T.i.X.Srf j y (S'.d.ray y)) (el : S'.l.map (fun x => j x.1) = S.l.map fun x => x.1) :
    ∃ (A : ↥p.T ≃L[ℝ] ↥p'.T × PUnit.{1}) (Γ : ↥p.K ≃L[ℝ] ↥p'.K × PUnit.{1}),
      Orientation.IsSplit (ptOpr hF.2 p hT) (readOr hF.2 hys (S.or hd hF hsec) hT) (ptOpr hF.2 p' hT') (readOr hF.2 hys' (S'.or hd hF hsec) hT') (ptOpr hF.2 p' hT') voidOp voidOr A Γ (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) 0 ∧
      ∀ t t', Rel t t' → t' = (A t).1 := by
  refine Exists.elim (h.exists_isoOnto hj S.T.i.X.hB S'.T.i.X.hB) fun σ hσ => ?_
  have hi : ∀ y, σ.φ (j y) = y := fun y => h.emb.emb.injective (hσ.1 (j y))
  have hray' : ∀ y ∈ S.T.i.X.B.punct, ∃ s : ℝ, 0 < s ∧ S'.d.ray (σ.φ y) = s • σ.D y (S.d.ray y) := fun y hy => by
    refine Exists.elim (hray (σ.φ y) ((hσ.2.Γ y).1 hy)) fun r e => ⟨r⁻¹, inv_pos.2 e.1, h.emb.tm_injective (σ.φ y) ?_⟩
    have e2 := e.2
    rw [hσ.1 y] at e2
    rw [map_smul, h.tm_isoOnto hσ.1 y, e2, inv_smul_smul₀ e.1.ne']
  have el' : S'.l.map (fun x => x.1) = S.l.map fun x => σ.φ x.1 := by
    have e1 := congrArg (List.map σ.φ) el
    rw [List.map_map, List.map_map] at e1
    exact (List.map_congr_left fun x _ => (hi x.1).symm).trans e1
  refine Exists.elim (CentreSetup.exists_glue_onto (S := S) (S' := S') (h := h) S.𝒜 hσ.1 hσ.2 hcy hcy' hd hF hsec hT hT' (CentreSetup.isoRel_of_agree S.𝒜 hσ.1 hj hτ total hr) hray' el') fun α G => Exists.elim G fun γ G => Exists.elim G fun n G => ?_
  exact ⟨_, _, Orientation.isSplit_of_glue n G.1 G.2.2, G.2.1⟩

end Centre

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_isoOnto", "pull_isoOnto", "tm_isoOnto", "values_shift_iso", "form_eq_of_ev", "eq_of_floor_shift", "IsoRel", "reads", "op", "isoRel_of_agree", "exists_glue_onto", "exists_isSplit_onto"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
