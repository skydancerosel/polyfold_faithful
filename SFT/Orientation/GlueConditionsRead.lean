import SFT.Orientation.GlueConditions
import SFT.Orientation.CentreEmbeddingChange

/-!
# The levels and the constraints on the glued surface of a chart at a building with two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`X'` is a chart centred at a building with several floors, `y` a building with one floor which is a member of `X'`, and `e` the isomorphism of the glued surface of `X'` with the surface of `y`. The sections on both surfaces are compared by `(𝔞 v)(e(z)) = g_z v(z)`. A stabilization of the operator on the glued surface has as conditions sums of values at the images of points of `X'`.
If these sums are the levels and the constraints at the centre of `X'`, then on `𝔞 v` they are the levels at the anchors of `y` which come from `X'` and the constraints at `y`.

* **`CentreSetup.sameVal_embed`**: `v` and `𝔞 v` have the same values at the points.
* **`CentreSetup.cond_embed`**: the conditions of `v` are `glCond (0, 𝔞 v)`.
* **`CentreSetup.cond_con`**, **`CentreSetup.cond_levels`**: the two components in the form of `IsGluing.map_stack_near`, for the variables in which the constants at the free ends stand with the variations.
* `ChartData.exists_condJoin`: such conditions exist, next to any given ones.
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
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

/-- The space of the constraints on a part of the points. -/
abbrev ChartData.PartN (X' : ChartData δ) (f : X'.K.pts → Bool) (b : Bool) : Type := ∀ z : {z // f z = b}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)

/-- **The levels of the floors `j_u`, `j_v` and the constraints of `ξ` on the two parts of the points**, at the centre of `X'`. -/
def ChartData.centCond (X' : ChartData δ) (𝒜 : Ambient J (emC X'.L)) (ju jv : Fin (X'.B.top + 1)) (f : X'.K.pts → Bool) (ξ : X'.Srf.S → ℝ × (Fin X'.N → ℝ)) : (ℝ × ℝ) × (X'.PartN f true × X'.PartN f false) :=
  ((X'.floorLev.lvl ξ ju, X'.floorLev.lvl ξ jv), (fun z => (X'.pointCon 𝒜).conF ξ z.1, fun z => (X'.pointCon 𝒜).conF ξ z.1))

/-- **Conditions whose second component are the levels and constraints** exist, next to any given conditions `f₀` at points `y₀`, and all points are off the punctures if the `y₀` are. -/
theorem ChartData.exists_condJoin {X' : ChartData δ} (𝒜 : Ambient J (emC X'.L)) (ju jv : Fin (X'.B.top + 1)) (f : X'.K.pts → Bool) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι₀ : Type} [Fintype ι₀] (y₀ : ι₀ → X'.Srf.S) (f₀ : ι₀ → ℝ × (Fin X'.N → ℝ) →L[ℝ] W) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → X'.Srf.S) (g : ι → ℝ × (Fin X'.N → ℝ) →L[ℝ] W × ((ℝ × ℝ) × (X'.PartN f true × X'.PartN f false))), (∀ j, y j ∈ range y₀ ∨ y j ∈ X'.condPts) ∧
      ∀ ξ : X'.Srf.S → ℝ × (Fin X'.N → ℝ), ∑ j, g j (ξ (y j)) = (∑ j, f₀ j (ξ (y₀ j)), X'.centCond 𝒜 ju jv f ξ) := by
  have : Fintype X'.condPts := X'.condPts_finite.fintype
  obtain ⟨g, hg⟩ := ChartData.exists_condSum_parts (X' := X') 𝒜 ju jv f
  refine ⟨ι₀ ⊕ X'.condPts, inferInstance, Sum.elim y₀ Subtype.val, Sum.elim (fun j => .inl ℝ W _ ∘L f₀ j) (fun x => .inr ℝ W _ ∘L g x), ?_, fun ξ => ?_⟩
  · rintro (j | x)
    exacts [Or.inl ⟨j, rfl⟩, Or.inr x.2]
  · rw [Fintype.sum_sum_type]
    have h1 : ∑ j, (ContinuousLinearMap.inl ℝ W ((ℝ × ℝ) × (X'.PartN f true × X'.PartN f false))) (f₀ j (ξ (y₀ j))) = (∑ j, f₀ j (ξ (y₀ j)), 0) := (map_sum _ _ _).symm
    have h2 : ∑ x : X'.condPts, (ContinuousLinearMap.inr ℝ W ((ℝ × ℝ) × (X'.PartN f true × X'.PartN f false))) (g x (ξ x)) = (0, ∑ x, g x (ξ x)) := (map_sum _ _ _).symm
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    rw [← hg ξ]
    exact Prod.ext (add_zero _) (zero_add _)

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

namespace CentreSetup

/-- At the points of the conditions the maps of `y` and of the centre of `X'` have the same value in `Q`. -/
theorem u_condPts (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) {x : X'.Srf.S} (hx : x ∈ X'.condPts) : S.T.i.X.B.u (S.glPoint C x) = X'.B.u x := by
  have h1 : Perturbation.Change.OffDiscs X' x ∧ x ∉ X'.B.punct := hx.elim (fun ⟨_, h⟩ => off_anchor h) off_con
  exact (S.map_glPoint C hr hv h1.1 h1.2).2

theorem glPoint_notMem_pts {x : X'.Srf.S} (hx : x ∈ X'.condPts) : S.glPoint C x ∉ (endSystem δ S.T.i.X.hB).pts := by
  have h1 : Perturbation.Change.OffDiscs X' x ∧ x ∉ X'.B.punct := hx.elim (fun ⟨_, h⟩ => off_anchor h) off_con
  exact Corr.notMem_pts S C (S.corrOf C h1.1 h1.2)

variable {S₁ : MapOn X'} {e : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S₁.1.1.1 S₁.1.2).Iso S.T.i.X.Srf} {r : ℝ} (he : S₁.IsoTo S.T.i.X e r) {π : X'.Srf.S → (MultiDisks.glued X'.𝓕.𝔅.𝒟 S₁.1.1.1 S₁.1.2).S} (hπ : ∀ z, e.φ (π z) = S.glPoint C z)
  {𝒜' : Ambient J (emC X'.L)} {h' : S₁.2.1.IsSmoothCylMap J.Jtilde S₁.2.2.1 S₁.2.2.2} {g : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S₁.1.1.1 S₁.1.2).S → ℝ × (Fin X'.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)}
  (hg : ∀ z ∉ S₁.2.1.pts, ∀ s v, g z (s, tanMap E (emC X'.L) (S₁.2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) (S₁.2.2.2 z) v))
  {𝔞 : (sec (isMatched_mapBundle 𝒜' h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0}
  (h𝔞 : ∀ v z, sev (isMatched_mapBundle S.𝒜 S.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 (e.φ z) (𝔞 v) = g z (sev (isMatched_mapBundle 𝒜' h') ((le_refl 2).trans (Nat.le_succ 2)) 0 z v))
  (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x)
  {D₁ : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u}

set_option maxHeartbeats 1600000 in
include he hπ hg h𝔞 hr hv in
/-- **A section `v` on the glued surface and `𝔞 v`** have the same values at the anchors and at the constraint points. -/
theorem sameVal_embed (v) {x : X'.Srf.S} (hx : x ∈ X'.condPts) :
    S.SameVal C (fun x => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) x (0, 𝔞 v)) (fun x => sev (isMatched_mapBundle 𝒜' h') ((le_refl 2).trans (Nat.le_succ 2)) 0 (π x) v) x := by
  have h1 : π x ∉ S₁.2.1.pts := fun h => S.glPoint_notMem_pts C hx (by rw [← hπ]; exact (he.compat.pts _).1 h)
  have h2 : S₁.2.2.2 (π x) = X'.B.u x := (he.u_eq _ h1).trans ((congrArg S.T.i.X.B.u (hπ x)).trans (S.u_condPts C hr hv hx))
  obtain ⟨s, w, h3⟩ := 𝒜'.exists_tv_of (sev_proj (isMatched_mapBundle 𝒜' h') v (π x))
  have h4 : fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) (S.glPoint C x) (0, 𝔞 v) = (s, tanMap E (emC S.T.i.X.L) (S₁.2.2.2 (π x)) w) := by
    rw [fullEv_apply, map_zero, Pi.zero_apply, add_zero, ← hπ, h𝔞]
    exact (congrArg (g (π x)) h3).trans (hg _ h1 s w)
  refine ⟨(congrArg Prod.fst h4).trans (congrArg Prod.fst h3).symm, w, ?_, ?_⟩
  · refine (congrArg Prod.snd h4).trans ?_
    change tanMap E (emC S.T.i.X.L) (S₁.2.2.2 (π x)) w = _
    rw [h2, S.u_condPts C hr hv hx]
  · refine (congrArg Prod.snd h3).trans ?_
    change tanMap E (emC X'.L) (S₁.2.2.2 (π x)) w = _
    rw [h2]

variable (hc : S.T.i.X.floorLev.cyl = ∅) (j ju jv : Fin (X'.B.top + 1)) (i : Fin (S.T.i.X.B.top + 1)) (f : X'.K.pts → Bool) (V' : Type) [NormedAddCommGroup V'] [NormedSpace ℝ V'] (D₁)

set_option maxHeartbeats 1600000 in
include he hπ hg h𝔞 hr hv in
/-- **The conditions of `v` are the levels and the constraints of `𝔞 v` at `y`.** -/
theorem cond_embed (𝒜 : Ambient J (emC X'.L)) (v) : X'.centCond 𝒜 ju jv f (fun x => sev (isMatched_mapBundle 𝒜' h') ((le_refl 2).trans (Nat.le_succ 2)) 0 (π x) v) = S.glCond C D₁ V' hc j ju jv i f (0, 𝔞 v) :=
  (S.glCond_eq C D₁ V' hc j ju jv i f 𝒜 (fun z => S.u_condPts C hr hv (Or.inr z.2)) fun _ hx => S.sameVal_embed C he hπ hg h𝔞 hr hv v hx).symm

/-! ## The two components, in the variables with the constants at the free ends next to the variations -/

variable (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p]

/-- **The constraints at `y`** in the new variables. -/
def endFree : ((V' × ({x // ¬p x} → ℝ × ℝ)) × (((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ))) →L[ℝ] (∀ z : X'.cylF, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) × (∀ z : X'.keptF, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) :=
  conFree (V' := V') S.𝒜 S.h D₁ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) ∘L ((endSort S.𝒜 S.h (le_refl 2) 0 p V').symm : _ →L[ℝ] _)

variable {V' p} {𝔞' : (sec (isMatched_mapBundle 𝒜' h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] ((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ)} (h𝔞' : ∀ v, 𝔞' v = (𝔞 v, 0))
  {A₀ W : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] {𝒜 : Ambient J (emC X'.L)}
  {𝒮₀ : Stab ((sec (isMatched_mapBundle 𝒜' h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) H₁ A₀ (W × ((ℝ × ℝ) × (X'.PartN f true × X'.PartN f false)))}
  (h𝒮 : ∀ v, (𝒮₀.π v).2 = X'.centCond 𝒜 ju jv f (fun x => sev (isMatched_mapBundle 𝒜' h') ((le_refl 2).trans (Nat.le_succ 2)) 0 (π x) v))

set_option maxHeartbeats 1600000 in
include he hπ hg h𝔞 hr hv h𝔞' h𝒮 in
/-- **The constraints**: the condition `hπN` of `IsGluing.map_stack_near`, with `δN = glueN`. -/
theorem cond_con (z) : X'.glueN f (𝒮₀.π z).2.2 = S.endFree C D₁ hc j V' p (0, 𝔞' z) := by
  have h1 : (endSort S.𝒜 S.h (le_refl 2) 0 p V').symm (0, 𝔞' z) = (0, (0, 𝔞 z)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, h𝔞']; rfl
  rw [h𝒮, S.cond_embed C he hπ hg h𝔞 hr hv D₁ hc j ju jv 0 f V' 𝒜 z, glueN_glCond]
  exact congrArg _ h1.symm

set_option maxHeartbeats 1600000 in
include he hπ hg h𝔞 hr hv h𝔞' h𝒮 in
/-- **The levels**: the condition `hπL` of `IsGluing.map_stack_near`, with `lev = levAnchor`. `c''` is the splitting `c'` in the new variables, and `d` splits off the level of the anchors of the floor `j_v`. -/
theorem cond_levels [FiniteDimensional ℝ V'] [CompleteSpace V'] {Z Z' : Set S.T.i.X.Srf.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j Z V} {𝒱' : DomainVar S.T.i.X.Srf.j Z' V'}
    {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h D₁ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := V') S.𝒜 S.h D₁ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂}
    {N' : Type*} [NormedAddCommGroup N'] [NormedSpace ℝ N'] {e' : _ →L[ℝ] N'} {c'' : ConstraintCut e' X₂} (hc'' : ∀ x, c''.incl x = endSort S.𝒜 S.h (le_refl 2) 0 p V' (c'.incl x))
    {Θ : X₂ ≃L[ℝ] X₁} {Kc : V' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))
    {R : V' →L[ℝ] V'} (hi : ∀ v, v + R v = 0 → v = 0) (μ : V' →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ)) {F L : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L] [NormedSpace ℝ L] {Dg : FredholmOp X₁ F} {d : ShiftSplit Dg ℝ L}
    (hd : ∀ x, (d.toE x).1 = (S.glLevels C hc jv).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) (c.incl x).2 i) (x : X₁) (hx : (c''.incl (Θ.symm x)).1 = 0) (z) (hz : 𝔞' z = (c''.incl (Θ.symm x)).2) :
    (𝒮₀.π z).2.1 = ((d.toE x).1 + levAnchor c c' Θ (S.glLevels C hc ju) (S.glLevels C hc jv) R hi μ i x, (d.toE x).1) := by
  have h1 : c'.incl (Θ.symm x) = (0, (0, 𝔞 z)) := by
    refine (endSort S.𝒜 S.h (le_refl 2) 0 p V').injective ?_
    rw [← hc'']
    refine Prod.ext (hx.trans rfl) ?_
    rw [← hz, h𝔞']; rfl
  have h2 := S.glCond_levels C D₁ hc j ju jv i f hΘ hi μ hd (congrArg Prod.fst h1)
  rw [h1] at h2
  rw [h𝒮, S.cond_embed C he hπ hg h𝔞 hr hv D₁ hc j ju jv i f V' 𝒜 z]
  exact h2

end CentreSetup

end All

end SFT
