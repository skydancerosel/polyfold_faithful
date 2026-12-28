import SFT.Orientation.NeckChartInput
import SFT.Orientation.NeckFaceInput
import SFT.Orientation.CentreEmbedding
import SFT.Orientation.FloorSurfForm

/-!
# The value of the gluing map at one glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `y` be a building with one floor near a building with two floors, `S` the chart centred at `y`, and `S'` the glued surface with its map, in the embedding of the chart `X'` of the building with two floors. The isomorphism of `S'` with the centre of `S` takes the operator and the orientation of the glued map to those at `y`.

* **`CentreSetup.map_stack`**: if the orientation of the glued map in `X'`, times the sign `(-1)^m`, is read as `stackMatchOr` of the orientations of the two floors, then every gluing map `Q` of the two floors takes `stackMatchOr` to `(-1)^m` times the orientation at `y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace CentreSetup

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy)
  -- the glued surface in the chart `X'`, with its map
  {X' : ChartData δ} {𝒜 : Ambient J (emC X'.L)} {S' : MapOn X'} {e : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).Iso S.T.i.X.Srf} {r : ℝ} (he : S'.IsoTo S.T.i.X e r) (h' : S'.2.1.IsSmoothCylMap J.Jtilde S'.2.2.1 S'.2.2.2) [Fintype S'.2.1.Γ] [DecidableEq S'.2.1.Γ]
  (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p]
-- the two floors, `2` the upper and `1` the lower one, with one space `K` of constants at the interface
variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ Y₂ Y₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [CompleteSpace N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [CompleteSpace N₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁}
-- the building with two floors, the slice at `y`, and the splittings
variable {EE FF R R' G₀ H₀ X₁ X₂ L V' N' : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R'] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {Df : FredholmOp R R'} {Φ : FredholmOp G₀ H₀} {A : EE ≃L[ℝ] (R × G₀)} {Γ : FF ≃L[ℝ] (R' × H₀)} {L₀ T₀ : FredholmOp EE FF} {M : PathNear A Γ L₀ (SFT.Orientation.prodOp Df Φ)}
  {e' : (V' × (((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ))) →L[ℝ] N'} {c' : ConstraintCut e' X₂} {Dg : FredholmOp X₁ (((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0)} {d : ShiftSplit Dg ℝ L} {Θ : X₂ ≃L[ℝ] X₁} {b : R ≃L[ℝ] L} {g₁ : R' ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0} {δN : (N₂ × N₁) ≃L[ℝ] N'}
  {𝒢 M₀ A₀ W : Type} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [CompleteSpace 𝒢] [NormedAddCommGroup M₀] [NormedSpace ℝ M₀] [FiniteDimensional ℝ M₀] [CompleteSpace M₀] [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [CompleteSpace A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]

set_option maxHeartbeats 1600000 in
-- the statement contains the spaces of sections and forms at the glued surface and at the chart centred at it
/-- **The value of the gluing map on the orientations of the two floors at one glued building.** `hr` is the reading of the orientation of the glued map in the chart `X'` by the stabilization `𝒮₀`, `𝒮` is the stabilization of the building with two floors and `ϖ` the change of its conditions at points. `hs`, `hc`, `hπK`, `hπL` and `hπN` compare the glued surface with the building,
for the isomorphisms `𝔞` and `𝔤` of the sections and the forms given by the isomorphism of the surfaces. The elements of the slices have no variation at the glued surface (`hvar` in `hs` and `hπK`); this is a relation of each gluing. The level `lev'` need not be the one of the gluing. -/
theorem map_stack (hp0 : ∀ x, ¬p x) (h₀ : IsIso Φ) (𝔰 : SliceSplit s₂ s₁ s 𝒢 M₀) (hT : ∀ u, IsCommon s₂ s₁ 0 0 u → (matchOp T₁ T₂).1 (twoSec s₂ s₁ 0 0 u) = valE sF (T₀.1 (s.symm (0, u))))
    {P : C(unitInterval, FredholmOp EE FF)} (hM : ∀ t, IsCompactOperator fun x => (P t).1 x - (M.path t).1 x)
    -- the stabilization of the building and its change
    {𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) A₀ (W × ((ℝ × ℝ) × (N₂ × N₁)))} (h𝒮 : 𝒮.Good (matchOp T₁ T₂)) (hB : ∀ m, (𝒮.π m).2 = (𝔰.e' m).2)
    {ϖ : 𝒢 →L[ℝ] W} (h₁ : (𝒮.addK 𝔰.e' ϖ).Good (matchOp T₁ T₂)) (hϖ : ∀ o, Stab.read h₁ o = Stab.read h𝒮 o) {k : (((𝒮.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE sF)).extK 𝔰.e).Good T₀} (hP : GoodAlong T₀ P (((𝒮.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE sF)).extK 𝔰.e) k)
    -- the orientation of the glued map, read by the stabilization `𝒮₀`
    {l' : List S'.2.1.Γ} (hn : l'.Nodup) (hn' : ∀ x, x ∈ l') (hl : S.l.map Subtype.val = l'.map fun x => e.φ x.1)
    {𝒮₀ : Stab ((sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 h').sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × (N₂ × N₁)))} {κK : Or (zK K)} {q₂ : Or T₂} {q₁ : Or T₁} {Pm : ℕ → Prop}
    (hr : ∃ m, Pm m ∧ ∀ h'' : 𝒮₀.Good (floorSec 𝒜 h' (he.pull 𝒜 h' S.h S.𝒪).hasOrbitEnds (le_refl 2) 0), Stab.read h'' (sgn m (mapOr 𝒜 h' (le_refl 2) (he.uses 𝒜 h' S.h S.uses) hn hn')) = Stab.read h𝒮 (stackMatchOr κK q₂ q₁)) :
    ∃ m, Pm m ∧ ∀ (lev' : X₁ →L[ℝ] ℝ)
      -- the comparison of the glued surface with the building
      (_ : (∀ u, IsCommon s₂ s₁ 0 0 u → (c'.incl (Θ.symm (sliceGlue d s A b u).1)).1 = 0) →
        ∀ {g : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).S → ℝ × (Fin X'.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)} {𝔤 : ((mapBundle 𝒜 h').sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0} {𝔞 : (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0} {𝔞' : (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ))}
          (_ : ∀ z ∉ S'.2.1.pts, ∀ s v, g z (s, tanMap E (emC X'.L) (S'.2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) (S'.2.2.2 z) v)) (_ : ∀ ξ z w, (mapBundle S.𝒜 S.h).ev le_rfl 0 (e.φ z) (𝔤 ξ) (e.D z w) = g z ((mapBundle 𝒜 h').ev le_rfl 0 z ξ w))
          (_ : ∀ v z, sev (isMatched_mapBundle S.𝒜 S.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 (e.φ z) (𝔞 v) = g z (sev (isMatched_mapBundle 𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0 z v)) (_ : ∀ v, 𝔞' v = (𝔞 v, 0)),
          (∀ u, IsCommon s₂ s₁ 0 0 u → ∀ z, 𝔞' z = gluedSec d s c' A Θ b u →
            𝔤 ((floorSec 𝒜 h' (he.pull 𝒜 h' S.h S.𝒪).hasOrbitEnds (le_refl 2) 0).1 z) = g₁ (Γ ((P 1).1 (s.symm (0, u)))).1 ∧ Φ.1 (A (s.symm (0, u))).2 = (Γ ((P 1).1 (s.symm (0, u)))).2) ∧
          (∀ x, g₁ (Γ ((valE sF).symm (𝒮.c x))).1 = 𝔤 (𝒮₀.c x) ∧ (Γ ((valE sF).symm (𝒮.c x))).2 = 0) ∧
          (∀ x z, 𝔞' z = gluedSec d s c' A Θ b (𝔰.y x) → (𝒮₀.π z).1 = (𝒮.π (twoSec s₂ s₁ 0 0 (𝔰.y x))).1 + ϖ x) ∧
          (∀ x, (c'.incl (Θ.symm x)).1 = 0 → ∀ z, 𝔞' z = (c'.incl (Θ.symm x)).2 → (𝒮₀.π z).2.1 = ((d.toE x).1 + lev' x, (d.toE x).1)) ∧
          ∀ z, δN (𝒮₀.π z).2.2 = e' (0, 𝔞' z))
      -- the levels, and the gluing
      (_ : ∀ u : L₂ × L₁, lev' (sliceGlue d s A b u).1 = 0) (_ : lev' (d.shift 1) = 0) (_ : 0 < lev' (d.incl (b (A (s.symm (1, 0))).1))) {δv : ((V₂ × V₁) × K) ≃L[ℝ] V'} {lev : X₁ →L[ℝ] ℝ} {κ : ℝ} (_ : 0 < κ)
      {Q₁ : ((E₁ × E₂) × K) ≃L[ℝ] ((((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ)) × G₀)} {Q₂ : (F₁ × F₂) ≃L[ℝ] (((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 × H₀)} (Q' : PathNear Q₁ Q₂ (matchOp T₁ T₂) (SFT.Orientation.prodOp (floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p) Φ)),
      IsGluing s₂ s₁ d s sF c' M Q' Θ b g₁ δv δN lev (κ • d.incl (b (A (s.symm (1, 0))).1), κ • (A (s.symm (1, 0))).2) →
      Q'.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay (extOr (isExt_floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p) (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all) (vcx (partRot_sq S.𝒪.hasOrbitEnds S.D₀ p))) (unitOr h₀)) := by
  have hsub : IsEmpty {x // p x} := ⟨fun x => hp0 x.1 x.2⟩
  obtain ⟨m, hm, hr⟩ := hr
  refine ⟨m, hm, fun lev' H l₁ l₂ l₃ δv lev κ hκ Q₁ Q₂ Q' hG => ?_⟩
  obtain ⟨g, 𝔞, 𝔤, n, hg, h𝔞, h𝔤, hmap⟩ := he.exists_embed 𝒜 S.𝒜 h' S.h (le_refl 2) S.uses hn hn' S.nodup S.all hl
  have i := isExt_floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p
  have n' := n.toExt i
  have e1 := glue_toExt n i n' (partRot_sq S.𝒪.hasOrbitEnds S.D₀ p) (mapOr 𝒜 h' (le_refl 2) (he.uses 𝒜 h' S.h S.uses) hn hn')
  rw [hmap] at e1
  have hvar : ∀ u, IsCommon s₂ s₁ 0 0 u → (c'.incl (Θ.symm (sliceGlue d s A b u).1)).1 = 0 := fun u hu => by
    have h1 := hG.var_common hu
    rwa [sub_zero, zero_smul, map_zero, add_zero, Prod.mk_zero_zero, zero_add] at h1
  obtain ⟨k0, k1, k2, k3, k4⟩ := H hvar hg h𝔤 h𝔞 (𝔞' := 𝔞.trans (inlEquiv _ ({x // p x} → ℝ × ℝ))) fun _ => rfl
  exact ((hG.with_lev l₁ l₂ l₃ hκ rfl).map_stack_near_addK h₀ 𝔰 hT hM h𝒮 hB h₁ hϖ hP n' k0 k1 k2 k3 k4 hr).trans (by rw [e1])

end CentreSetup

end SFT
