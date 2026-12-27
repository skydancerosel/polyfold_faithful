import SFT.Orientation.GluedConstraintOr
import SFT.Orientation.FloorGluingLevels

/-!
# The levels and the constraints of the glued surface as conditions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 9.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `X'` be a chart centred at a building with several floors, and `y` a building with one floor which is isomorphic to a member of `X'`. The levels at the anchors of the floors of `X'` and the constraints at its points are conditions on the sections over the centre of `X'` and on the sections over `y`. Both are read from the values at the same finitely many points.

* `CentreSetup.SameVal`: a section `η` over `y` and a section `ξ` over the centre of `X'` have the same value at a point `x`.
* **`CentreSetup.lvl_glLevels`**: then the level of `η` at the anchors of the floor `j` is the level of `ξ` on this floor.
* **`CentreSetup.glueN_conF`**: and the constraints of `ξ` on the two parts of `X'` are taken by `glueN` to the constraints of `η`.
* **`levels_of_fst_eq_zero`**: on the sections without variations the function `levAnchor` is the difference of the two levels.
* `CentreSetup.glCond`: the levels at two floors of `X'` and the constraints on the two parts of `X'`, as one map on the sections over `y`; **`CentreSetup.glCond_eq`**: its values on sections with the values of `ξ`; `CentreSetup.glCond_levels`, `CentreSetup.glueN_glCond`: its components in a chart of the sections over `y`.
* **`ChartData.exists_condSum`**, `ChartData.exists_condSum_parts`: the levels and the constraints are finite sums of values.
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

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. The adjusted difference of the levels on the sections without variations -/

section Diff

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₁ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar X.j Z' V'}
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] {𝒦 : PointCon 𝓁 ι P N} {𝒦' : FreeCon W ι P' N'}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut (𝒦.conV 𝒜 h D₁ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₁ hℓ m 𝒦 𝒦') X₂} {Θ : X₂ ≃L[ℝ] X₁} (𝓁u 𝓁v : FloorLevels W I) {S : V' →L[ℝ] V'} (hi : ∀ v, v + S v = 0 → v = 0) (μ : V' →L[ℝ] (I → ℝ)) (i : I)

/-- **On the sections without variations** the element `x` and `Θ⁻¹ x` have the same section. -/
theorem snd_incl_of_fst_eq_zero {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1)) {x : X₁} (hx : (c'.incl (Θ.symm x)).1 = 0) :
    (c.incl x).2 = (c'.incl (Θ.symm x)).2 := by
  have h1 := congrArg Prod.snd (hΘ (Θ.symm x))
  rw [Θ.apply_symm_apply, hx, map_zero] at h1
  exact h1.trans ((congrArg ((c'.incl (Θ.symm x)).2 + ·) (map_zero C)).trans (add_zero _))

/-- **The levels as conditions**: let `x` have the variation `0`, and let `d` split off the level of the lower anchors. Then the levels of its section at the upper and at the lower anchors are `(ℓ + λ, ℓ)`, `ℓ` the component of `d` and `λ` the value of `levAnchor`. -/
theorem levels_of_fst_eq_zero {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    {F L : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L] [NormedSpace ℝ L] {Dg : FredholmOp X₁ F} {d : ShiftSplit Dg ℝ L} (hd : ∀ x, (d.toE x).1 = 𝓁v.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c.incl x).2 i)
    {x : X₁} (hx : (c'.incl (Θ.symm x)).1 = 0) :
    (𝓁u.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c'.incl (Θ.symm x)).2 i, 𝓁v.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c'.incl (Θ.symm x)).2 i) = ((d.toE x).1 + levAnchor c c' Θ 𝓁u 𝓁v S hi μ i x, (d.toE x).1) := by
  rw [levAnchor_apply, hx, map_zero, map_zero, Pi.zero_apply, sub_zero, levDiff_apply, hd, snd_incl_of_fst_eq_zero hΘ hx, add_sub_cancel]

end Diff

/-! ## 2. The conditions at the points of the glued building -/

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {δ : WeightSequence J} {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

namespace CentreSetup

/-- **The sections `η` over `y` and `ξ` over the centre of `X'` have the same value at the point `x`** of `X'`: the same component in `ℝ`, and components in `ℝᴺ` which come from the same vector tangent to `Q`. The embeddings of `Q` may be different. -/
def SameVal (η : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ)) (ξ : X'.Srf.S → ℝ × (Fin X'.N → ℝ)) (x : X'.Srf.S) : Prop :=
  (η (S.glPoint C x)).1 = (ξ x).1 ∧ ∃ e : E, (η (S.glPoint C x)).2 = tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (S.glPoint C x)) e ∧ (ξ x).2 = tanMap E (emC X'.L) (X'.B.u x) e

variable {η : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ)} {ξ : X'.Srf.S → ℝ × (Fin X'.N → ℝ)}

/-- **The level at the anchors of the floor `j`.** -/
theorem lvl_glLevels (hc : S.T.i.X.floorLev.cyl = ∅) (j : Fin (X'.B.top + 1)) (h : ∀ x ∈ X'.A.Υ j, S.SameVal C η ξ x) (i : Fin (S.T.i.X.B.top + 1)) : (S.glLevels C hc j).lvl η i = X'.floorLev.lvl ξ j := by
  classical
  have hinj : InjOn (S.glPoint C) (X'.A.Υ j : Set X'.Srf.S) := fun x hx x' hx' h => S.glPoint_injOn C (off_anchor hx).1 (off_anchor hx').1 h
  change (((X'.A.Υ j).image (S.glPoint C)).card : ℝ)⁻¹ * ∑ x ∈ (X'.A.Υ j).image (S.glPoint C), (η x).1 = ((X'.A.Υ j).card : ℝ)⁻¹ * ∑ x ∈ X'.A.Υ j, (ξ x).1
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj, Finset.sum_congr rfl fun x hx => (h x hx).1]

/-- The constraint at a point, on vectors which are the same vector in the two embeddings. -/
theorem glConL_same (𝒜 : Ambient J (emC X'.L)) {z : X'.K.pts} (hu : S.T.i.X.B.u (S.glPoint C z) = X'.B.u z) (h : S.SameVal C η ξ z) (t : ℝ) : S.glConL C z (η (S.glPoint C z) - (t, 0)) = (X'.pointCon 𝒜).L z (ξ z - (t, 0)) := by
  obtain ⟨h1, e, h2, h3⟩ := h
  refine Prod.ext ?_ (funext fun _ => congrArg (· - t) h1)
  change trL S.𝒜.emb (X'.K.type z).H _ ((η (S.glPoint C z)).2 - 0) = trL 𝒜.emb (X'.K.type z).H _ ((ξ z).2 - 0)
  rw [sub_zero, sub_zero, h2, h3, trL_tan, trL_tan, hu]

variable [Fintype (endSystem δ S.T.i.X.hB).Γ] {q : Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} {D₁ : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u}

/-- The constraints at `y` which are given up. -/
theorem con_glFree (𝒜 : Ambient J (emC X'.L)) (hu : ∀ z : X'.K.pts, S.T.i.X.B.u (S.glPoint C z) = X'.B.u z) (hq : ∀ x ∈ X'.condPts, S.SameVal C (fun x => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) x q) ξ x) {F : Finset X'.Srf.S} (hF : F ⊆ X'.K.pts) (z : F) :
    (S.glFree C F hF).con S.𝒜 S.h D₁ (le_refl 2) 0 q z = (X'.pointCon 𝒜).conF ξ ⟨z, hF z.2⟩ := by
  have h1 : (S.glFree C F hF).lvl S.𝒜 S.h D₁ (le_refl 2) 0 z q = X'.floorLev.lvl ξ (X'.floorLev.fl z) := by
    rw [FreeCon.lvl_apply, S.glFree_card C hF, S.glFree_sum C hF z fun x => (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) x q).1, Finset.sum_congr rfl fun x hx => (hq x (Or.inl ⟨_, hx⟩)).1]
    rfl
  rw [FreeCon.con_apply, h1]
  exact S.glConL_same C 𝒜 (z := ⟨z, hF z.2⟩) (hu _) (hq z (Or.inr (hF z.2))) _

/-- The constraints at `y` which are kept. They do not depend on the levels. -/
theorem con_glCon (hc : S.T.i.X.floorLev.cyl = ∅) (j : Fin (X'.B.top + 1)) (𝒜 : Ambient J (emC X'.L)) (hu : ∀ z : X'.K.pts, S.T.i.X.B.u (S.glPoint C z) = X'.B.u z)
    (hq : ∀ x ∈ X'.condPts, S.SameVal C (fun x => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) x q) ξ x) (z : X'.keptF) :
    (S.glCon C hc X'.keptF_subset X'.lev_keptF j).con 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) q z = (X'.pointCon 𝒜).conF ξ ⟨z, X'.keptF_subset z.2⟩ := by
  have e : IsEmpty (Fin (levN X' z)) := by rw [levN, X'.lev_keptF z z.2]; exact Fin.isEmpty
  refine (S.glConL_same C 𝒜 (z := ⟨z, X'.keptF_subset z.2⟩) (hu _) (hq z (Or.inr (X'.keptF_subset z.2))) _).trans ?_
  exact Prod.ext rfl (Subsingleton.elim _ _)

/-- **The constraints as conditions**: if `q` has at the anchors and at the constraint points the values of `ξ`, then `glueN` takes the constraints of `ξ` on the two parts of `X'` to the constraints of `q` at `y`. -/
theorem glueN_conF (hc : S.T.i.X.floorLev.cyl = ∅) (j : Fin (X'.B.top + 1)) (𝒜 : Ambient J (emC X'.L)) (hu : ∀ z : X'.K.pts, S.T.i.X.B.u (S.glPoint C z) = X'.B.u z) (hq : ∀ x ∈ X'.condPts, S.SameVal C (fun x => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) x q) ξ x) {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (f : X'.K.pts → Bool) :
    X'.glueN f (fun z => (X'.pointCon 𝒜).conF ξ z.1, fun z => (X'.pointCon 𝒜).conF ξ z.1) =
      conFree (V' := V') S.𝒜 S.h D₁ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) (0, q) := by
  rw [X'.glueN_apply f fun z => (X'.pointCon 𝒜).conF ξ z]
  exact Prod.ext (funext fun z => (S.con_glFree C 𝒜 hu hq X'.cylF_subset z).symm) (funext fun z => (S.con_glCon C hc j 𝒜 hu hq z).symm)

variable (V' : Type) [NormedAddCommGroup V'] [NormedSpace ℝ V'] (D₁)

/-- **The levels and the constraints of the glued surface as conditions** on the sections over `y`: the levels at the anchors of the floors `j_u`, `j_v` of `X'`, and the constraints, read on the two parts of `X'` by `glueN`. -/
def glCond (hc : S.T.i.X.floorLev.cyl = ∅) (j ju jv : Fin (X'.B.top + 1)) (i : Fin (S.T.i.X.B.top + 1)) (f : X'.K.pts → Bool) :
    Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2) →L[ℝ] (ℝ × ℝ) × ((∀ z : {z // f z = true}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)) × (∀ z : {z // f z = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ))) :=
  (((ContinuousLinearMap.proj i) ∘L (S.glLevels C hc ju).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2)).prod ((ContinuousLinearMap.proj i) ∘L (S.glLevels C hc jv).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2))).prod
    ((X'.glueN f).symm.toContinuousLinearMap ∘L conFree (V' := V') S.𝒜 S.h D₁ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) ∘L .inr ℝ V' _)

variable (hc : S.T.i.X.floorLev.cyl = ∅) (j ju jv : Fin (X'.B.top + 1)) (i : Fin (S.T.i.X.B.top + 1)) (f : X'.K.pts → Bool)

/-- The constraints among these conditions are, by `glueN`, the constraints at `y`. -/
theorem glueN_glCond : X'.glueN f (S.glCond C D₁ V' hc j ju jv i f q).2 = conFree (V' := V') S.𝒜 S.h D₁ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) (0, q) :=
  (X'.glueN f).apply_symm_apply _

/-- **On the glued sections the conditions have the values at the centre of `X'`**: if `q` has at the anchors and at the constraint points the values of `ξ`, they are the levels of the floors `j_u`, `j_v` and the constraints of `ξ` on the two parts. -/
theorem glCond_eq (𝒜 : Ambient J (emC X'.L)) (hu : ∀ z : X'.K.pts, S.T.i.X.B.u (S.glPoint C z) = X'.B.u z) (hq : ∀ x ∈ X'.condPts, S.SameVal C (fun x => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) x q) ξ x) :
    S.glCond C D₁ V' hc j ju jv i f q = ((X'.floorLev.lvl ξ ju, X'.floorLev.lvl ξ jv), (fun z : {z // f z = true} => (X'.pointCon 𝒜).conF ξ z.1, fun z : {z // f z = false} => (X'.pointCon 𝒜).conF ξ z.1)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ((X'.glueN f).injective ((S.glueN_glCond C D₁ V' hc j ju jv i f).trans (S.glueN_conF C hc j 𝒜 hu hq f).symm))
  · exact ((S.glLevels C hc ju).lev_apply q i).trans (S.lvl_glLevels C hc ju (fun x hx => hq x (Or.inl ⟨_, hx⟩)) i)
  · exact ((S.glLevels C hc jv).lev_apply q i).trans (S.lvl_glLevels C hc jv (fun x hx => hq x (Or.inl ⟨_, hx⟩)) i)

variable {V'}

/-- **The levels among these conditions**: on the elements of the chart with variation `0` they are `(ℓ + λ, ℓ)`, `ℓ` the component of the splitting `d` by the level of the floor `j_v` and `λ` the function `levAnchor`. -/
theorem glCond_levels [FiniteDimensional ℝ V'] [CompleteSpace V'] {Z Z' : Set S.T.i.X.Srf.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j Z V} {𝒱' : DomainVar S.T.i.X.Srf.j Z' V'}
    {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h D₁ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := V') S.𝒜 S.h D₁ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂}
    {Θ : X₂ ≃L[ℝ] X₁} {Kc : V' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))
    {R : V' →L[ℝ] V'} (hi : ∀ v, v + R v = 0 → v = 0) (μ : V' →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ)) {F L : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L] [NormedSpace ℝ L] {Dg : FredholmOp X₁ F} {d : ShiftSplit Dg ℝ L}
    (hd : ∀ x, (d.toE x).1 = (S.glLevels C hc jv).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) (c.incl x).2 i) {x : X₁} (hx : (c'.incl (Θ.symm x)).1 = 0) :
    (S.glCond C D₁ V' hc j ju jv i f (c'.incl (Θ.symm x)).2).1 = ((d.toE x).1 + levAnchor c c' Θ (S.glLevels C hc ju) (S.glLevels C hc jv) R hi μ i x, (d.toE x).1) :=
  levels_of_fst_eq_zero (S.glLevels C hc ju) (S.glLevels C hc jv) hi μ i hΘ hd hx

end CentreSetup

end All

/-! ## 3. The conditions as sums of values -/

section Sum

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {δ : WeightSequence J}

/-- **The levels and the constraints are finite sums of values** at the anchors and the constraint points. -/
theorem ChartData.exists_condSum {X' : ChartData δ} [Fintype X'.condPts] (𝒜 : Ambient J (emC X'.L)) : ∃ f : X'.condPts → ℝ × (Fin X'.N → ℝ) →L[ℝ] (Fin (X'.B.top + 1) → ℝ) × (∀ z : X'.K.pts, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)),
    ∀ ξ : X'.Srf.S → ℝ × (Fin X'.N → ℝ), (X'.floorLev.lvl ξ, (X'.pointCon 𝒜).conF ξ) = ∑ x, f x (ξ x) := by
  classical
  let ext : (X'.condPts → ℝ × (Fin X'.N → ℝ)) → X'.Srf.S → ℝ × (Fin X'.N → ℝ) := fun v y => if h : y ∈ X'.condPts then v ⟨y, h⟩ else 0
  have e1 : ∀ v w, ext (v + w) = ext v + ext w := fun v w => funext fun y => by
    by_cases h : y ∈ X'.condPts <;> simp [ext, h]
  have e2 : ∀ (r : ℝ) v, ext (r • v) = fun y => r • ext v y := fun r v => funext fun y => by
    by_cases h : y ∈ X'.condPts <;> simp [ext, h]
  have l2 : ∀ (r : ℝ) (ξ : X'.Srf.S → ℝ × (Fin X'.N → ℝ)) i, X'.floorLev.lvl (fun y => r • ξ y) i = r * X'.floorLev.lvl ξ i := fun r ξ i => by
    change _ * ∑ x ∈ X'.floorLev.Υ i, r * (ξ x).1 = r * (_ * ∑ x ∈ X'.floorLev.Υ i, (ξ x).1)
    rw [← Finset.mul_sum]; ring
  let Ψ : (X'.condPts → ℝ × (Fin X'.N → ℝ)) →ₗ[ℝ] (Fin (X'.B.top + 1) → ℝ) × (∀ z : X'.K.pts, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) :=
    { toFun := fun v => (X'.floorLev.lvl (ext v), (X'.pointCon 𝒜).conF (ext v))
      map_add' := fun v w => by
        refine Prod.ext (funext fun i => ?_) (funext fun z => ?_)
        · change X'.floorLev.lvl (ext (v + w)) i = _; rw [e1, X'.floorLev.lvl_add]; rfl
        · change (X'.pointCon 𝒜).conF (ext (v + w)) z = _
          rw [e1]
          change (X'.pointCon 𝒜).L z _ = (X'.pointCon 𝒜).L z _ + (X'.pointCon 𝒜).L z _
          rw [← map_add, X'.floorLev.lvl_add]
          refine congrArg _ ?_
          rw [Pi.add_apply, sub_add_sub_comm]
          exact congrArg _ (Prod.ext rfl (add_zero (0 : Fin X'.N → ℝ)).symm)
      map_smul' := fun r v => by
        refine Prod.ext (funext fun i => ?_) (funext fun z => ?_)
        · change X'.floorLev.lvl (ext (r • v)) i = _; rw [e2, l2]; rfl
        · change (X'.pointCon 𝒜).conF (ext (r • v)) z = r • (X'.pointCon 𝒜).L z _
          rw [e2, ← map_smul]
          change (X'.pointCon 𝒜).L z _ = _
          rw [l2]
          refine congrArg _ ?_
          rw [smul_sub]
          exact congrArg _ (Prod.ext rfl (smul_zero (A := Fin X'.N → ℝ) r).symm) }
  refine ⟨fun x => (LinearMap.toContinuousLinearMap Ψ) ∘L ContinuousLinearMap.single ℝ (fun _ : X'.condPts => ℝ × (Fin X'.N → ℝ)) x, fun ξ => ?_⟩
  have h1 : ∑ x : X'.condPts, Pi.single (M := fun _ => ℝ × (Fin X'.N → ℝ)) x (ξ x) = fun x : X'.condPts => ξ x := Finset.univ_sum_single fun x : X'.condPts => ξ x
  have h2 : ∑ x : X'.condPts, Ψ (Pi.single (M := fun _ => ℝ × (Fin X'.N → ℝ)) x (ξ x)) = Ψ fun x => ξ x := by rw [← map_sum, h1]
  have h3 : ∀ x ∈ X'.condPts, ext (fun x => ξ x) x = ξ x := fun x hx => dif_pos hx
  refine Eq.trans ?_ h2.symm
  have h4 : ∀ i, X'.floorLev.lvl (ext fun x => ξ x) i = X'.floorLev.lvl ξ i := fun i => X'.floorLev.lvl_congr fun x hx => h3 x (Or.inl ⟨i, hx⟩)
  refine Prod.ext (funext fun i => (h4 i).symm) (funext fun z => ?_)
  change (X'.pointCon 𝒜).L z (ξ z - (X'.floorLev.lvl ξ _, 0)) = (X'.pointCon 𝒜).L z (ext (fun x => ξ x) z - (X'.floorLev.lvl (ext fun x => ξ x) _, 0))
  rw [h3 z (Or.inr z.2), h4]

/-- **The same for the levels of two floors and the constraints on two parts of the points.** -/
theorem ChartData.exists_condSum_parts {X' : ChartData δ} [Fintype X'.condPts] (𝒜 : Ambient J (emC X'.L)) (ju jv : Fin (X'.B.top + 1)) (f : X'.K.pts → Bool) :
    ∃ g : X'.condPts → ℝ × (Fin X'.N → ℝ) →L[ℝ] (ℝ × ℝ) × ((∀ z : {z // f z = true}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)) × (∀ z : {z // f z = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ))),
      ∀ ξ : X'.Srf.S → ℝ × (Fin X'.N → ℝ), ((X'.floorLev.lvl ξ ju, X'.floorLev.lvl ξ jv), ((fun z : {z // f z = true} => (X'.pointCon 𝒜).conF ξ z.1), (fun z : {z // f z = false} => (X'.pointCon 𝒜).conF ξ z.1))) = ∑ x, g x (ξ x) := by
  obtain ⟨g, hg⟩ := ChartData.exists_condSum (X' := X') 𝒜
  let Λ : (Fin (X'.B.top + 1) → ℝ) × (∀ z : X'.K.pts, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) →L[ℝ] (ℝ × ℝ) × ((∀ z : {z // f z = true}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)) × (∀ z : {z // f z = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ))) :=
    (((ContinuousLinearMap.proj ju).prod (ContinuousLinearMap.proj jv)) ∘L .fst ℝ _ _).prod (((ContinuousLinearMap.pi fun z : {z // f z = true} => ContinuousLinearMap.proj z.1).prod (ContinuousLinearMap.pi fun z : {z // f z = false} => ContinuousLinearMap.proj z.1)) ∘L .snd ℝ _ _)
  refine ⟨fun x => Λ ∘L g x, fun ξ => ?_⟩
  exact (congrArg Λ (hg ξ)).trans (map_sum Λ _ _)

end Sum

end SFT
