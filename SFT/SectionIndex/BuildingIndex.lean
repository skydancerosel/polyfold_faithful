import SFT.SectionIndex.CountIndex
import SFT.SectionIndex.ChernAmbient
import SFT.Building.IndexGlueNear
import SFT.Hamiltonian.IndexSolutions
import SFT.Perturbation.EndBlindSupport
import Polyfold.Chapter10.StrongBundleLocalIso

/-!
# The index formula for the Cauchy–Riemann section on the space of buildings

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Proposition 1.7.1 and Theorem 1.2.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

For a stable building `α` with the free punctures `Γ₊, Γ₋` and `r` marked points let `E(α)` be the Euler characteristic of its domain after gluing at all nodes and interfaces (`2 - 2g` for a connected domain of genus `g`).

* `Building.indNum`: the number `(n - 3)(E - #Γ₊ - #Γ₋) + ∑_{Γ₊} μ - ∑_{Γ₋} μ + 2 c₁ + 2 r`; **`Building.Iso.indNum_eq`**: it is the same for isomorphic buildings, also for different embeddings of `Q`.
* `StrongBundle.IsLocalIso₂.toLocalIso`, `ChartTriv.Φ_section`, `ChartTriv.hasGermIndex`: the index in a representative of `∂̄_J̃` is the index in a chart.
* **`hasInd_indNum`**: `ind D_α` is this number, for every stable building `α` of all classes, whether it is a solution or not.
* `HasInd.isLevel`: a building with an index is of all classes. `HasInd.unique`, **`hasInd_iff`**: it is the only one; `isIndexAt_iff`: the index at every object over `α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

/-! ## 1. Local isomorphisms -/

namespace Polyfold.StrongBundle

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'} {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {f : X → X'} {g : X' → X} {Φ : Y → Y'} {Ψ : Y' → Y} {U : Set X} {U' : Set X'}

/-- The two forms of a local strong bundle isomorphism: the maps on `Y[1]` are chosen. -/
def IsLocalIso₂.toLocalIso (h : B.IsLocalIso₂ B' f g Φ Ψ U U') : LocalIso B B' U U' where
  ϕ := f
  g := g
  Φ := Φ
  Ψ := Ψ
  Φ₁ := h.one.choose
  Ψ₁ := h.one.choose_spec.choose
  base := h.base
  zero := h.zero
  one := h.one.choose_spec.choose_spec.2.2
  covers _ hy := h.covers hy
  oneVal_Φ₁ := h.one.choose_spec.choose_spec.1
  fiber_linear x x' hx hx' := by
    subst hx'
    obtain ⟨L, hL⟩ := h.fiber_linear x hx
    exact ⟨fun v w => Subtype.ext ((hL (v + w)).symm.trans ((congrArg Subtype.val (L.map_add v w)).trans (congrArg Subtype.val (congrArg₂ (· + ·) (Subtype.ext (hL v)) (Subtype.ext (hL w)))))),
      fun c v => Subtype.ext ((hL (c • v)).symm.trans ((congrArg Subtype.val (L.map_smul c v)).trans (congrArg Subtype.val (congrArg (c • ·) (Subtype.ext (hL v))))))⟩

end Polyfold.StrongBundle

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle EndSystem.EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 2. The number of the index formula -/

namespace Building

/-- **The number of the index formula** `(n - 3)(E - #Γ₊ - #Γ₋) + ∑_{Γ₊} μ - ∑_{Γ₋} μ + 2 c + 2 r`. -/
def indNum (α : Building H 3 (δ.δ 0).δ) (𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u) (c : ℤ) : ℤ :=
  ((n : ℤ) - 3) * (α.dom.nodalEuler univ - α.data.pos.ncard - α.data.neg.ncard) + (∑ᶠ x ∈ α.data.pos, muF 𝒪 x - ∑ᶠ x ∈ α.data.neg, muF 𝒪 x) + 2 * c + 2 * α.data.mark.ncard

variable {α β : Building H 3 (δ.δ 0).δ} {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} {𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u} {𝒪' : OrbitData (β.ends δ) J β.data.a β.data.u}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ}

/-- **Isomorphic buildings have the same number**, for the same trivializations of the orbits and for all embeddings of `Q`. -/
theorem Iso.indNum_eq [CompactSpace Q] [Nonempty α.dom.S] [Nonempty β.dom.S] (f : Iso α β) {γ : orbits H → EmbeddedLoop E Q} (hψ : ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1)
    (hl : ∀ m, α.IsLevel δ m) (hl' : ∀ m, β.IsLevel δ m) (h : HasTriv ψ 𝒪) (h' : HasTriv ψ 𝒪') (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ') :
    α.indNum 𝒪 (𝒪.c1 𝒜 (isSmoothCylMap hl)) = β.indNum 𝒪' (𝒪'.c1 𝒜' (isSmoothCylMap hl')) := by
  have h1 : 𝒪.c1 𝒜 (isSmoothCylMap hl) = 𝒪'.c1 𝒜' (isSmoothCylMap hl') := (f.c1_eq 𝒜 hψ hl hl' h h').trans (𝒪'.c1_ambient 𝒜 𝒜' _)
  have h2 : α.dom.nodalEuler univ = β.dom.nodalEuler univ := nodalEuler_iso f.φ isClopen_univ
  have ho : ∀ x, α.data.orbit x = β.data.orbit (f.φ.φ x) := fun x => (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x).symm
  have p1 : β.data.pos.ncard = α.data.pos.ncard := by rw [← f.pos, f.φ.injective.injOn.ncard_image]
  have p2 : β.data.neg.ncard = α.data.neg.ncard := by rw [← f.neg, f.φ.injective.injOn.ncard_image]
  have p3 : β.data.mark.ncard = α.data.mark.ncard := by rw [← f.mark, f.φ.injective.injOn.ncard_image]
  have q1 : ∑ᶠ y ∈ β.data.pos, muF 𝒪' y = ∑ᶠ x ∈ α.data.pos, muF 𝒪 x := by
    rw [← f.pos, finsum_mem_image f.φ.injective.injOn]
    exact finsum_mem_congr rfl fun x hx => (h.muF_eq h' (Or.inl (Or.inl hx)) (Or.inl (Or.inl ((f.mem_pos x).2 hx))) (ho x)).symm
  have q2 : ∑ᶠ y ∈ β.data.neg, muF 𝒪' y = ∑ᶠ x ∈ α.data.neg, muF 𝒪 x := by
    rw [← f.neg, finsum_mem_image f.φ.injective.injOn]
    exact finsum_mem_congr rfl fun x hx => (h.muF_eq h' (Or.inr (Or.inl hx)) (Or.inr (Or.inl ((f.mem_neg x).2 hx))) (ho x)).symm
  rw [indNum, indNum, h1, h2, p1, p2, p3, q1, q2]

/-- The domain of a building is not empty. -/
instance nonempty_dom (α : Building H 3 (δ.δ 0).δ) : Nonempty α.dom.S := let ⟨x, _⟩ := α.isBuilding.nontrivial 0 (Nat.zero_le _); ⟨x⟩

end Building

/-! ## 3. The section in a trivialization -/

namespace ChartTriv

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} (T : ChartTriv a x)

/-- **In a trivialization the representative of `∂̄_J̃` is the Cauchy–Riemann section of the chart.** -/
theorem Φ_section (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) {y : a.S.A.Obj} (hy : y ∈ T.V) (h : a.S.A.P (a.F y) = y) : T.Φ (a.F y) = T.i.D.sec (T.ψ y) := by
  have h1 := form_section (T := T) ha hy h
  rw [T.form_apply hy ⟨a.F y, h⟩ (proj_Φ hy ⟨a.F y, h⟩)] at h1
  exact congrArg Subtype.val ((T.i.D.toForms (T.ψ y)).injective (h1.trans (toForms_sec_of_eq (D := T.i.D) (T.i.D.proj_sec (T.ψ y))).symm))

/-- **The index can be read in a chart.** -/
theorem hasGermIndex (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hs : IsSection a.S.A.P a.F) {i : ℤ} (h : T.i.D.bundle.HasGermIndex T.i.D.sec (T.ψ x) i) : a.S.A.B.HasGermIndex a.F x i :=
  T.iso.toLocalIso.hasGermIndex (fun y hy => by
    change a.F y = T.Φinv (T.i.D.sec (T.ψ y))
    rw [← T.Φ_section ha hy (hs y)]
    exact (T.iso.left_inv ((hs y).symm ▸ hy)).symm) (fun y => T.i.D.proj_sec y) T.mem h

end ChartTriv

/-! ## 4. The index formula -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {α : Building H 3 (δ.δ 0).δ}

/-- An object over `α` with a trivialization centred there, and the isomorphism to the building at the centre. -/
theorem exists_triv_iso (R : CRRep δ) (α : Building H 3 (δ.δ 0).δ) : ∃ (y : R.S.A.Obj) (T : ChartTriv R y), R.g y = buildingClass δ α ∧ T.ψ y = T.i.X.centerPt ∧ Nonempty (Building.Iso α (bld T.i.X.hB)) := by
  obtain ⟨y, T, hy, hT⟩ := exists_triv_center R α
  obtain ⟨e⟩ := (hy.π_eq_iff (T.rep T.mem)).1 rfl
  have hg : R.g y = buildingClass δ α := (buildingClass_bld T T.mem).symm.trans (buildingClass_eq.2 ⟨e.symm⟩)
  exact ⟨y, T, hg, hT, exists_iso_center T hT hg⟩

/-- **Every object over a building of all classes is smooth.** -/
theorem mem_smoothSet_of_isLevel (hl : ∀ m, α.IsLevel δ m) {y : R.S.A.Obj} (hy : R.g y = buildingClass δ α) : y ∈ R.S.A.X.PObj.smoothSet := by
  obtain ⟨_, T, _, _, ⟨f⟩⟩ := exists_triv_iso R α
  obtain ⟨T₀⟩ := ChartTriv.nonempty R y
  obtain ⟨e⟩ := buildingClass_eq.1 ((buildingClass_bld T₀ T₀.mem).trans hy)
  obtain ⟨t⟩ := exists_trivAt (T₀.rep T₀.mem) (e.trans f)
  exact t.mem_smoothSet fun m => f.isLevel_near (hl m)

/-- **A building with an index is of all classes**: the section has an index only at smooth points. -/
theorem HasInd.isLevel (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {i : ℤ} (h : HasInd R α i) (m : ℕ) : α.IsLevel δ m := by
  obtain ⟨x, hx, s, h1, h2, -⟩ := h
  have h3 : x ∈ R.S.A.X.PObj.smoothSet := by
    refine mem_iInter.2 fun m => ?_
    induction m with
    | zero => rw [MPolyfold.levelSet_zero]; exact mem_univ _
    | succ m ih =>
      refine regularizing_sectionAdd hF.2 h1 m x ih ?_
      rw [h2]; exact R.S.A.B.fiberZero_mem_doubleLevel ih
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  exact f.isLevel_near (T.isLevel_of_smooth T.mem h3 m)

/-- **There is at most one index**, at a building of all classes. -/
theorem HasInd.unique (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hl : ∀ m, α.IsLevel δ m) {i j : ℤ} (h : HasInd R α i) (h' : HasInd R α j) : i = j := by
  obtain ⟨x, hx, h1⟩ := h
  obtain ⟨y, hy, h2⟩ := h'
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hx.trans hy.symm))
  have := (isIndexAt_of_mor hF (hasScPlusSectionsThrough_rep R) φ h3 h4 (mem_smoothSet_of_isLevel hl hx) (mem_smoothSet_of_isLevel hl hy) h1).unique hF.2 h2
  omega

section Formula

variable {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} {𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- **The index formula**, Proposition 1.7.1 of EGH for the section `∂̄_J̃` on the space of stable buildings: at every building of all classes, solution or not,
`ind D_α = (n - 3)(E(α) - #Γ₊ - #Γ₋) + ∑_{Γ₊} μ - ∑_{Γ₋} μ + 2 c₁(α) + 2 r`. The indices `μ` and `c₁` are taken for one trivialization `ψ_P` for every periodic orbit. -/
theorem hasInd_indNum (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hl : ∀ m, α.IsLevel δ m)
    {γ : orbits H → EmbeddedLoop E Q} (hψ : ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1) (h𝒪 : HasTriv ψ 𝒪) (𝒜 : Ambient J Φ) :
    HasInd R α (α.indNum 𝒪 (𝒪.c1 𝒜 (isSmoothCylMap hl))) := by
  obtain ⟨y, T, hy, hT, ⟨f⟩⟩ := exists_triv_iso R α
  have i1 : Nonempty α.dom.S := α.nonempty_dom
  have i2 : Nonempty (bld T.i.X.hB).dom.S := (bld T.i.X.hB).nonempty_dom
  have i3 : Nonempty T.i.X.Srf.S := i2
  have hl' : ∀ m, (bld T.i.X.hB).IsLevel δ m := fun m => f.isLevel_near (hl m)
  obtain ⟨𝒜'⟩ := SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC T.i.X.L)
  obtain ⟨C, hL⟩ := SFT.Filler.exists_secCoord_near hn T.i.X 𝒜' (isSmoothCylMap hl') hl'
  choose χ hχ using fun z : (bld T.i.X.hB).dom.S => (bld T.i.X.hB).dom.exists_isHolChart z
  obtain ⟨𝒪', -, -, h𝒪'⟩ := SFT.Glue.exists_orbitData_chart hl' hψ (fun z => χ z.1) fun z => hχ z.1
  have h1 := SFT.Filler.hasGermIndex_model hl' h𝒪' 𝒜' (isSmoothCylMap hl') C hL T.i.D ⟨_, T.i.X.center_mem⟩
  have h2 : T.i.D.bundle.HasGermIndex T.i.D.sec (T.ψ y) ((bld T.i.X.hB).indNum 𝒪' (𝒪'.c1 𝒜' (isSmoothCylMap hl')) - 1) := by rw [hT]; exact h1
  refine ⟨y, hy, ?_⟩
  rw [f.indNum_eq hψ hl hl' h𝒪 h𝒪' 𝒜 𝒜']
  exact (T.hasGermIndex hR hF.1.1.1 h2).isIndexAt (admitsBumpFunctions_rep R) hF.2

/-- **The index formula as an equivalence.** -/
theorem hasInd_iff (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hl : ∀ m, α.IsLevel δ m)
    {γ : orbits H → EmbeddedLoop E Q} (hψ : ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1) (h𝒪 : HasTriv ψ 𝒪) (𝒜 : Ambient J Φ) {i : ℤ} :
    HasInd R α i ↔ i = α.indNum 𝒪 (𝒪.c1 𝒜 (isSmoothCylMap hl)) :=
  ⟨fun h => h.unique hF hl (hasInd_indNum hn hR hF hl hψ h𝒪 𝒜), fun h => h ▸ hasInd_indNum hn hR hF hl hψ h𝒪 𝒜⟩

/-- **The index at every object over `α`** is the number of the index formula minus `1`, for the shift of the target. By the implicit function theorem this is the dimension of the space of solutions of a perturbation in general position. -/
theorem isIndexAt_iff (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hl : ∀ m, α.IsLevel δ m)
    {γ : orbits H → EmbeddedLoop E Q} (hψ : ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1) (h𝒪 : HasTriv ψ 𝒪) (𝒜 : Ambient J Φ) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) {j : ℤ} :
    R.S.A.B.IsIndexAt R.F x j ↔ j = α.indNum 𝒪 (𝒪.c1 𝒜 (isSmoothCylMap hl)) - 1 := by
  obtain ⟨y, hy, h1⟩ := hasInd_indNum hn hR hF hl hψ h𝒪 𝒜
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hy.trans hx.symm))
  have h2 := isIndexAt_of_mor hF (hasScPlusSectionsThrough_rep R) φ h3 h4 (mem_smoothSet_of_isLevel hl hy) (mem_smoothSet_of_isLevel hl hx) h1
  exact ⟨fun h => h.unique hF.2 h2, fun h => h ▸ h2⟩

end Formula

variable (J) in
/-- Extensions for some embedding of `Q` exist. -/
theorem exists_ambient_some : ∃ (N : ℕ) (Φ : Q → Fin N → ℝ), Nonempty (Ambient J Φ) := by
  obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  exact ⟨N, _, SFT.Fredholm.exists_ambient J (hφ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))⟩

/-- Every building of all classes has orbit data with the trivializations `ψ_P`. -/
theorem Building.exists_hasTriv {β : Building H 3 (δ.δ 0).δ} (hl : ∀ m, β.IsLevel δ m) {γ : orbits H → EmbeddedLoop E Q} {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} (hψ : ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1) :
    ∃ 𝒪 : OrbitData (β.ends δ) J β.data.a β.data.u, HasTriv ψ 𝒪 := by
  choose χ hχ using fun z : β.dom.S => β.dom.exists_isHolChart z
  obtain ⟨𝒪, -, -, h⟩ := SFT.Glue.exists_orbitData_chart hl hψ (fun z => χ z.1) fun z => hχ z.1
  exact ⟨𝒪, h⟩

end SFT
