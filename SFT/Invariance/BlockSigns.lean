import SFT.Hamiltonian.SquareZero
import SFT.Invariance.BlockBoundary

/-!
# The signs of the rigid blocks, and the identity `H₀ U = U H₁`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15 and 18.

`Λ` is a perturbation for the buildings with a marked sphere, given by `Λ₀` below the block and by `Λ₁` above it (`MarkedPerturbation`); `q₀` is a generic value of the marked sphere. The signs of the linearized branches at the rigid blocks, and at the boundary points `IsBlockFace`, are described as in `OrientationSigns`.

* **`BranchSigns R Λ par bp P`**: signs of the linearized branches at the buildings with a property `P`, with their behaviour under isomorphisms and changes of the decorations; `BranchSigns.count`, **`BranchSigns.count_eq`**, `BranchSigns.weight`: the signed counts;
* **`CurveSigns R 𝒰 Λ par bp`**: the signs at the rigid curves and at the boundary points `IsFace`, without conditions on products and sums; `BranchSigns.rigidCount`, `BranchSigns.hamiltonian`: the counts of the rigid curves and their generating series;
* `BranchSigns.isProductCount_of_join`: the product rule holds at all objects if it holds at one object;
* **`BlockSigns S₀ S₁ 𝒰 Λ q₀`**: the signs at the rigid blocks and at the boundary points, with the product rules `IsAboveProduct`, `IsBelowProduct` and the vanishing sum `IsBlockSumZero`;
* `BlockSigns.blockCount`: the signed counts of the rigid blocks, as a `BlockCount`;
* **`BlockSigns.blockBoundaryIdentity`**: the boundary identity with one block;
* `BlockSigns.ofNoRigid`: the conditions can be satisfied.

*Hypotheses.* `MarkedPerturbation`; `ConsistentPerturbation` for `Λ₀` and `Λ₁`; `NoLowIndex` and `IsGenericValue` for `q₀`; compactness (`ModuliCompact`, proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean`); the signs. For the finite counts it is sufficient that `q₀` is generic, that is, the rigid blocks and the boundary points over `q₀` are isolated. Signs with the condition `stokes` are to be expected only for a regular value `q₀` (`IsRegularValue`, `SFT/Invariance/RegularValue.lean`): for the map `x ↦ x²` the value `0` is isolated, but a count of its preimages is not a degree. No interior regularity of the solutions with `ind D = 2 n + 1` is used outside of the condition `stokes`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {q₀ : Q}

/-! ## 1. Signs of the linearized branches -/

/-- **The signed counts at the source and at the target of a morphism agree** if the signs of the operators which correspond to each other agree, for a functor `Λ` with a local section structure near the source. -/
theorem branchSum_mor_of (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (φ : R.S.A.Mor) {x y : R.S.A.X.PObj.Level 1} (hd : Nonempty (LocalLinData R.S.A (pullΛ R Λ) x))
    (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 y = R.S.A.X.tgt φ) {s : Op R x → ℚ} {s' : Op R y → ℚ} (hs : ∀ L ∈ branchOps R Λ x, s' (conjOp φ (mem_levelSet_one_of_src hx) hx hy L) = s L) :
    branchSum R Λ s' = branchSum R Λ s := by
  have h1 := linearization_functor_of_rep hF (fun q => by rw [pullΛ, pullΛ, EpStrongBundle.π_μ]) φ hd hx hy
  unfold branchSum
  rw [h1, grfPush, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ a b => by push_cast; ring]
  exact Finset.sum_congr rfl fun L hL => congrArg _ (hs L hL)

variable (R Λ par bp) in
/-- **Signs of the linearized branches at the buildings with the property `P`**, with the behaviour which comes from orientations: the values are `1` or `-1`; the independence of the object over a building; another order of the ends gives the Koszul sign of the odd ends; the rotation of a marker by `1/κ` changes the signs at a bad orbit only. For the rigid curves and the boundary points these are the fields of `OrientationSigns` of the same names. -/
structure BranchSigns (P : Building H 3 (δ.δ 0).δ → Prop) where
  sgn : SignFn R bp
  unit : ∀ x T d, P (T.bld (R.S.A.X.PObj.levelVal 1 x)) → ∀ L ∈ branchOps R Λ x, sgn x T d L = 1 ∨ sgn x T d L = -1
  natural : ∀ {x x'} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')) (f : Building.Iso (T.bld (R.S.A.X.PObj.levelVal 1 x)) (T'.bld (R.S.A.X.PObj.levelVal 1 x'))) d d', Deco.Along f d d' →
    P (T.bld (R.S.A.X.PObj.levelVal 1 x)) →
      ∃ (φ : R.S.A.Mor) (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 x' = R.S.A.X.tgt φ), ∀ L ∈ branchOps R Λ x, sgn x' T' d' (conjOp φ (mem_levelSet_one_of_src hx) hx hy L) = sgn x T d L
  renumber : ∀ x T d d', P (T.bld (R.S.A.X.PObj.levelVal 1 x)) → d.ray = d'.ray →
    ∀ L ∈ branchOps R Λ x, sgn x T d' L = Weyl.koszul (fun z => Building.ptPar par (T.bld (R.S.A.X.PObj.levelVal 1 x)) z = 1) (d.P ++ d.N) (d'.P ++ d'.N) * sgn x T d L
  rotate : ∀ x T d d' z (o : orbits H), P (T.bld (R.S.A.X.PObj.levelVal 1 x)) → d.N = d'.N → d.P = d'.P →
    z ∈ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.pos ∨ z ∈ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.neg → (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit z = some o → (∀ y, y ≠ z → d'.ray y = d.ray y) →
      d'.ray z = (T.bld (R.S.A.X.PObj.levelVal 1 x)).dom.rot z (1 / o.1.k) (d.ray z) → ∀ L ∈ branchOps R Λ x, open Classical in sgn x T d' L = (if IsBad H o.1 then -1 else 1) * sgn x T d L

/-- The signs at the rigid curves and at the boundary points. -/
def OrientationSigns.toBranchSigns (S : OrientationSigns R 𝒰 Λ par bp) : BranchSigns R Λ par bp fun α => IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α := ⟨S.sgn, S.unit, S.natural, S.renumber, S.rotate⟩

variable (R Λ) in
/-- A property of buildings for which the counts are defined: it is invariant under isomorphisms, there is an object over each of these buildings, and `Λ` has a local section structure at these objects. -/
structure IsCountable (P : Building H 3 (δ.δ 0).δ → Prop) : Prop where
  iso : ∀ {α β : Building H 3 (δ.δ 0).δ}, P α → Building.Iso α β → P β
  exists_triv : ∀ {α : Building H 3 (δ.δ 0).δ}, P α → ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)), Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x)))
  lin : ∀ {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}, P (T.bld (R.S.A.X.PObj.levelVal 1 x)) → Nonempty (LocalLinData R.S.A (pullΛ R Λ) x)

namespace BranchSigns

variable {P : Building H 3 (δ.δ 0).δ → Prop} (S : BranchSigns R Λ par bp P)

open Classical in
/-- **The signed count of the branches at a building** `α` with the decoration `d`: the sum over the branches of their weights with the signs of their linearizations, at an object over `α`. -/
def count (α : Building H 3 (δ.δ 0).δ) (d : Deco bp α) : ℚ :=
  if h : ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)), Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) then branchSum R Λ (S.sgn h.choose h.choose_spec.choose (d.map h.choose_spec.choose_spec.some)) else 0

variable (hP : IsCountable R Λ P) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {α β : Building H 3 (δ.δ 0).δ}

include hP hF in
/-- **The signed count does not depend on the object over the building**, nor on the trivialization and on the isomorphism. -/
theorem count_eq (hα : P α) {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))} {d : Deco bp α} {d' : Deco bp _} (hd : Deco.Along f d d') : S.count α d = branchSum R Λ (S.sgn x T d') := by
  have h1 : ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)), Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) := ⟨x, T, ⟨f⟩⟩
  rw [count, dif_pos h1]
  have h2 := hP.iso hα h1.choose_spec.choose_spec.some
  obtain ⟨φ, hx, hy, h3⟩ := S.natural _ _ _ _ _ ((Deco.Along.map h1.choose_spec.choose_spec.some d).symm.trans hd) h2
  exact (branchSum_mor_of hF φ (hP.lin h2) hx hy h3).symm

include hP hF in
/-- Isomorphisms preserve the signed counts. -/
theorem count_iso (hα : P α) {f : Building.Iso α β} {d : Deco bp α} {d' : Deco bp β} (hd : Deco.Along f d d') : S.count β d' = S.count α d := by
  obtain ⟨x, T, ⟨g⟩⟩ := hP.exists_triv (hP.iso hα f)
  rw [S.count_eq hP hF (hP.iso hα f) (Deco.Along.map g d'), S.count_eq hP hF hα (hd.trans (Deco.Along.map g d'))]

open Classical in
/-- **The signed counts as weights of decorated buildings**, `0` for the buildings without the property `P`. -/
def weight : DecoWeight δ par bp where
  σ α d := if P α then S.count α d else 0
  iso {α β} f d d' h1 h2 h3 := by
    by_cases hc : P α
    · rw [if_pos hc, if_pos (hP.iso hc f)]
      exact S.count_iso hP hF hc ⟨h1, h2, h3⟩
    · rw [if_neg hc, if_neg fun h => hc (hP.iso h f.symm)]
  renumber α d d' hr := by
    by_cases hc : P α
    · rw [if_pos hc, if_pos hc]
      obtain ⟨x, T, ⟨g⟩⟩ := hP.exists_triv hc
      rw [S.count_eq hP hF hc (Deco.Along.map g d), S.count_eq hP hF hc (Deco.Along.map g d')]
      refine OrientationSigns.branchSum_smul fun L hL => ?_
      rw [S.renumber x T (d.map g) (d'.map g) (hP.iso hc g) (by funext y; exact congrArg (fun r : α.dom.S → E2 => g.φ.D _ (r (g.φ.φ.symm y))) hr) L hL]
      congr 1
      change Weyl.koszul _ (d.P.map g.φ.φ ++ d.N.map g.φ.φ) (d'.P.map g.φ.φ ++ d'.N.map g.φ.φ) = _
      rw [← List.map_append, ← List.map_append, koszul_map g.φ.injective]
      simp only [Building.ptPar, g.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt]
    · rw [if_neg hc, if_neg hc, mul_zero]
  rotate α d d' z o hN hP' hz ho hy hr := by
    by_cases hc : P α
    · rw [if_pos hc, if_pos hc]
      obtain ⟨x, T, ⟨g⟩⟩ := hP.exists_triv hc
      rw [S.count_eq hP hF hc (Deco.Along.map g d), S.count_eq hP hF hc (Deco.Along.map g d')]
      refine OrientationSigns.branchSum_smul fun L hL => ?_
      refine S.rotate x T (d.map g) (d'.map g) (g.φ.φ z) o (hP.iso hc g) (congrArg (List.map _) hN) (congrArg (List.map _) hP') (by rwa [g.mem_pos, g.mem_neg]) ((g.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt z).trans ho) (fun y' hy' => ?_) ?_ L hL
      · obtain ⟨y, rfl⟩ : ∃ y, g.φ.φ y = y' := ⟨_, g.φ.φ.apply_symm_apply y'⟩
        rw [Deco.map_ray, Deco.map_ray, hy y fun e => hy' (e ▸ rfl)]
      · rw [Deco.map_ray, Deco.map_ray, hr, g.φ.D_rot]
    · rw [if_neg hc, if_neg hc, mul_zero]

theorem weight_apply (hα : P α) (d : Deco bp α) : (S.weight hP hF).σ α d = S.count α d := if_pos hα

theorem weight_zero (hα : ¬ P α) (d : Deco bp α) : (S.weight hP hF).σ α d = 0 := if_neg hα

end BranchSigns

/-! ## 2. The rigid curves -/

variable (R 𝒰 Λ par bp) in
/-- **Signs at the rigid curves and at the boundary points** of the solution spaces of dimension one. These are the fields of `OrientationSigns` without `product` and `stokes`. -/
abbrev CurveSigns : Type _ := BranchSigns R Λ par bp fun α => IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α

theorem ConsistentPerturbation.isCountable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) : IsCountable R Λ fun α => IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α where
  iso h1 f := h1.imp (fun h => h.iso f) fun h => h.iso f
  exists_triv h1 := h.exists_triv hR hF (isSolutionFor_of h1)
  lin {_ T} h1 := h.nonempty_localLinData (buildingClass_bld T T.mem ▸ (isSolutionFor_of h1).1)

namespace BranchSigns

variable (S : CurveSigns R 𝒰 Λ par bp) (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

open Classical in
include hn hR in
/-- **The signed counts of the rigid curves.** -/
def rigidCount (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hp : IndOdd R par bp) : RigidCount δ par bp where
  σ α d := if IsRigid R 𝒰 Λ α then S.count α d else 0
  rigid α d hd := by
    have h1 : IsRigid R 𝒰 Λ α := by_contra fun h1 => hd (if_neg h1)
    have h2 := (h.of_ind_one hR hF h1.1.1 h1.1.2).1
    exact ⟨h2, h1.2.2, h1.2.1, Building.not_isTrivialCyl_of_isConn h1.2.1 h2⟩
  finite := RigidCount.finite_of_hol hc hN _ (fun α d hd => (by_contra fun h1 => hd (if_neg h1) : IsRigid R 𝒰 Λ α).2.2)
    (fun α d hd => have h1 : IsRigid R 𝒰 Λ α := by_contra fun h1 => hd (if_neg h1); h.maxHeight_ne_zero α h1.1.1.1 h1.1.1.2)
    fun a => (OrientationSigns.finite_rigid h hn hR a).subset fun z ⟨⟨d, hd⟩, hz⟩ => ⟨by_contra fun h1 => hd (if_neg h1), hz⟩
  odd α d hd := hp α d (by_contra fun h1 => hd (if_neg h1) : IsRigid R 𝒰 Λ α).1.2
  iso {α β} f d d' h1 h2 h3 := by
    by_cases hα : IsRigid R 𝒰 Λ α
    · rw [if_pos hα, if_pos (hα.iso f)]
      exact S.count_iso (h.isCountable hR hF) hF (Or.inl hα) ⟨h1, h2, h3⟩
    · rw [if_neg hα, if_neg fun h => hα (h.iso f.symm)]
  renumber α d d' hr := by
    by_cases hα : IsRigid R 𝒰 Λ α
    · have h1 := (S.weight (h.isCountable hR hF) hF).renumber α d d' hr
      rwa [S.weight_apply (h.isCountable hR hF) hF (Or.inl hα), S.weight_apply (h.isCountable hR hF) hF (Or.inl hα), ← if_pos (c := IsRigid R 𝒰 Λ α) (t := S.count α d') (e := 0) hα, ← if_pos (c := IsRigid R 𝒰 Λ α) (t := S.count α d) (e := 0) hα] at h1
    · rw [if_neg hα, if_neg hα, mul_zero]
  rotate α d d' z o hN hP hz ho hy hr := by
    by_cases hα : IsRigid R 𝒰 Λ α
    · have h1 := (S.weight (h.isCountable hR hF) hF).rotate α d d' z o hN hP hz ho hy hr
      rwa [S.weight_apply (h.isCountable hR hF) hF (Or.inl hα), S.weight_apply (h.isCountable hR hF) hF (Or.inl hα), ← if_pos (c := IsRigid R 𝒰 Λ α) (t := S.count α d') (e := 0) hα, ← if_pos (c := IsRigid R 𝒰 Λ α) (t := S.count α d) (e := 0) hα] at h1
    · rw [if_neg hα, if_neg hα, mul_zero]

theorem rigidCount_apply (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hp : IndOdd R par bp) {α : Building H 3 (δ.δ 0).δ} (hα : IsRigid R 𝒰 Λ α) (d : Deco bp α) : (S.rigidCount h hn hR hF hc hN hp).σ α d = S.count α d := if_pos hα

theorem rigidCount_zero (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hp : IndOdd R par bp) {α : Building H 3 (δ.δ 0).δ} (hα : ¬ IsRigid R 𝒰 Λ α) (d : Deco bp α) : (S.rigidCount h hn hR hF hc hN hp).σ α d = 0 := if_neg hα

/-- **The Hamiltonian of a consistent perturbation** `Λ` with the signs `S`: the generating series of the signed counts of the rigid curves. The decorations `dec` play no role (`Building.RigidCount.hamiltonian_indep`). -/
def hamiltonian (S : CurveSigns R 𝒰 Λ (czParity J) bp) (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (hN : H.IsNondegenerate)
    (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : Weyl.W (vars hN (czParity J)) := (S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 hc hN (indOdd_czParity hn hR)).hamiltonian hN dec

end BranchSigns

/-! ## 3. The signs at the blocks -/

/-- The buildings where signs are needed: the rigid blocks over `q₀` and the boundary points. -/
def IsBlockPoint (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (q₀ : Q) (α : Building H 3 (δ.δ 0).δ) : Prop := IsRigidBlock R 𝒰 Λ q₀ α ∨ IsBlockFace R 𝒰 Λ q₀ α

/-- **The product rule for a joined building** of `v` (below) and `u` (above), with the factor `ε`. `s`, `sv`, `su` are signs of the branches of `Λ`, `Λv`, `Λu`. At each object over the joined building there is a decoration, with the free ends in the order `P_u P_v'`, `N_u' N_v` (`'` for the ends which are not matched), for which the signed count of the branches is `ε · faceSign M d d'` times the product of the signed counts at `u` and at `v`. The matching `M` can be empty. -/
def IsProductCount (Λ Λv Λu : FormSpace δ → ℚ≥0) (par : orbits H → ZMod 2) (s sv su : SignFn R bp) (ε : ℚ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) : Prop :=
  ∀ {x xv xu : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)) (Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)) (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))) (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu))),
    Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x))) →
      ∃ e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)), e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
        branchSum R Λ (s x T e) = ε * faceSign M d d' par * branchSum R Λu (su xu Tu (d'.map fu)) * branchSum R Λv (sv xv Tv (d.map fv))

/-- **The product rule at all objects from the product rule at one object** over the joined building and one object over each floor. The signed counts at the floors have to be independent of the objects over them. -/
theorem BranchSigns.isProductCount_of_join {P : Building H 3 (δ.δ 0).δ → Prop} (S : BranchSigns R Λ par bp P) (hP : IsCountable R Λ P) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {Λv Λu : FormSpace δ → ℚ≥0} {sv su : SignFn R bp} {ε : ℚ} {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u)
    (hα : P (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (hsv : ∀ {z z' : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 z)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 z')} (f : Building.Iso v (T.bld (R.S.A.X.PObj.levelVal 1 z))) (f' : Building.Iso v (T'.bld (R.S.A.X.PObj.levelVal 1 z'))), branchSum R Λv (sv z T (d.map f)) = branchSum R Λv (sv z' T' (d.map f')))
    (hsu : ∀ {z z' : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 z)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 z')} (f : Building.Iso u (T.bld (R.S.A.X.PObj.levelVal 1 z))) (f' : Building.Iso u (T'.bld (R.S.A.X.PObj.levelVal 1 z'))), branchSum R Λu (su z T (d'.map f)) = branchSum R Λu (su z' T' (d'.map f')))
    {x xv xu : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)} {Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)} (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))) (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu)))
    (hw : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)))
    (heN : e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit) (heP : e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit)
    (key : branchSum R Λ (S.sgn x T e) = ε * faceSign M d d' par * branchSum R Λu (su xu Tu (d'.map fu)) * branchSum R Λv (sv xv Tv (d.map fv))) : IsProductCount Λ Λv Λu par S.sgn sv su ε hv hu M d d' := by
  intro z zv zu T' Tv' Tu' fv' fu' hw'
  obtain ⟨f⟩ := hw
  obtain ⟨f'⟩ := hw'
  have ha := Deco.Along.map (f.symm.trans f') e
  refine ⟨e.map (f.symm.trans f'), ha.orbits.1.trans heN, ha.orbits.2.trans heP, ?_⟩
  have hP' : P (T.bld (R.S.A.X.PObj.levelVal 1 x)) := hP.iso hα f
  obtain ⟨φ, h1, h2, h3⟩ := S.natural T T' (f.symm.trans f') e _ ha hP'
  rw [branchSum_mor_of hF φ (hP.lin hP') h1 h2 h3, key, hsv fv fv', hsu fu fu']

variable (𝒰₀ Λ₀ 𝒰 Λ par q₀) in
/-- **A rigid curve of `Λ₀` below a rigid block**: the factor is `(-1)^{2 n} = 1`, since the operator of the block has the index `2 n` before the division by the shift. -/
def IsAboveProduct (s₀ s : SignFn R bp) : Prop :=
  ∀ {v β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : β.data.top = 0) (M : PMatching v β) (d : Deco bp v) (d' : Deco bp β), IsRigid R 𝒰₀ Λ₀ v → IsRigidBlock R 𝒰 Λ q₀ β → Fits M d d' → IsProductCount Λ Λ₀ Λ par s s₀ s 1 hv hu M d d'

variable (𝒰₁ Λ₁ 𝒰 Λ par q₀) in
/-- **A rigid curve of `Λ₁` above a rigid block**: the factor is `-1`, since the operator of a rigid curve has the index `1` before the division by the shift. -/
def IsBelowProduct (s₁ s : SignFn R bp) : Prop :=
  ∀ {β u : Building H 3 (δ.δ 0).δ} (hv : β.data.top = 0) (hu : u.data.top = 0) (M : PMatching β u) (d : Deco bp β) (d' : Deco bp u), IsRigidBlock R 𝒰 Λ q₀ β → IsRigid R 𝒰₁ Λ₁ u → Fits M d d' → IsProductCount Λ Λ Λ₁ par s s s₁ (-1) hv hu M d d'

variable (𝒰 Λ par q₀) in
/-- **The sum over the boundary points is zero.** Let `i` be an invariant with good orbits at the ends, no odd orbit twice at the ends of the same sign. For every boundary point `z` of the solution space of dimension one over `q₀` with the invariant `i` let `x(z)` be an object over `z`, and `e(z)` a decoration for which the orbits at the ends stand in a fixed order. Then `∑_z (1/#Aut z) ∑_L w(L) s(L) = 0`. The solutions with the invariant `i` can have different genera of the components; the sum is taken over all of them. -/
def IsBlockSumZero (s : SignFn R bp) : Prop :=
  ∀ i : Invariants H, AllGood i.2.1 → AllGood i.2.2 → OddOnce par i.2.1 → OddOnce par i.2.2 → ∀ (LN LP : List (OrbitsStar H)) (x : {z : Cl H 3 (δ.δ 0).δ // z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out} → R.S.A.X.PObj.Level 1) (T : ∀ z, ChartTriv R (R.S.A.X.PObj.levelVal 1 (x z)))
    (e : ∀ z, Deco bp ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z)))),
    (∀ z, Nonempty (Building.Iso z.1.out ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z)))) ∧ (e z).N.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LN ∧ (e z).P.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LP) →
      ∑ᶠ z, Building.wt z.1.out * branchSum R Λ (s (x z) (T z) (e z)) = 0

/-- **The orientations of the solutions with one block as signs of the linearized branches.** `S₀`, `S₁` are the signs for the perturbations `Λ₀` below and `Λ₁` above the block.

At a rigid block over `q₀` the kernel of `L` has the dimension `2 n - 1` and is mapped isomorphically to `T_{q₀} Q` by the derivative of the value of the marked sphere; the sign compares the orientation of `det L` with the one of `T_{q₀} Q`. At a boundary point the kernel has one dimension more, and the sign compares the orientation with the outward vector followed by `T_{q₀} Q`.

* `above`, `below`: the product rules, for all partial matchings, also for `M = ∅`. They are stated for the signed counts of the branches, not for the single operators; their derivation from the gluing of the operators is not part of this file;
* `stokes`: the signed number of the boundary points with a given invariant is zero.

*The signs `S₀` and `S₁` have to come from the same orientations at the orbits.* The signs at the rigid curves of `Λ₀` and of `Λ₁`, also if they are `OrientationSigns`, do not contain a relation between `S₀` and `S₁`, so a `BlockSigns S₀ S₁` need not exist. Example: let `Λ₁ = Λ₀`, and let `S₁` be `S₀` with the opposite signs at the rigid curves and the same signs at the boundary points. Then `S₁` also satisfies `OrientationSigns`, and `H₁ = -H₀`. The identity `H₀ U = U H₁` with `U = 1 + N` would give `2 H₀ = -(H₀ N + N H₀)`, which is not possible if `H₀` is one monomial different from zero. In the same way the orientation at one orbit can be changed for `S₁` only. -/
structure BlockSigns (S₀ : CurveSigns R 𝒰₀ Λ₀ par bp) (S₁ : CurveSigns R 𝒰₁ Λ₁ par bp) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (q₀ : Q) extends BranchSigns R Λ par bp (IsBlockPoint R 𝒰 Λ q₀) where
  above : IsAboveProduct 𝒰₀ 𝒰 Λ₀ Λ par q₀ S₀.sgn sgn
  below : IsBelowProduct 𝒰₁ 𝒰 Λ₁ Λ par q₀ S₁.sgn sgn
  stokes : IsBlockSumZero 𝒰 Λ par q₀ sgn

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)

include h in
theorem nonempty_localLinData {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰) : Nonempty (LocalLinData R.S.A (pullΛ R Λ) x) := by
  obtain ⟨O, k, s, σ, hO, hxO, hrep⟩ := (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ hx)
  obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem R.S.A.B (R.S.A.X.PObj.levelVal 1 x)
  exact ⟨⟨O, hO, k, s, σ, hrep, c.restrict (s := c.φ.source ∩ O) inter_subset_left (c.φ.isOpen_source.inter hO), (R.S.A.B.isChart_of_mem hc).restrict _ _, fun _ hy => hy.2, ⟨hxc, hxO⟩⟩⟩

include h in
/-- An object with a trivialization over a given solution. -/
theorem exists_triv (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) :
    ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)), Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have hpos : 0 < pullΛ R Λ (R.F x) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  obtain ⟨h1, -⟩ := h.generalPos x (hx ▸ hα.1) hpos
  have hy := R.S.A.X.PObj.levelVal_levelMk 1 x h1
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 x h1))
  exact ⟨_, T, buildingClass_eq.1 (hx.symm.trans ((congrArg R.g hy).symm.trans (buildingClass_bld T T.mem).symm))⟩

include h in
theorem isCountable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) : IsCountable R Λ (IsBlockPoint R 𝒰 Λ q₀) where
  iso h1 f := h1.imp (fun h => h.iso f) fun h => h.iso f
  exists_triv h1 := h.exists_triv hR hF (h1.elim (fun h => h.1) fun h => h.1)
  lin {_ T} h1 := h.nonempty_localLinData (buildingClass_bld T T.mem ▸ (h1.elim (fun h => h.1) fun h => h.1 : IsSolutionFor 𝒰 Λ _).1)

end MarkedPerturbation

/-! ## 4. The counts -/

namespace BlockSigns

variable {S₀ : CurveSigns R 𝒰₀ Λ₀ (czParity J) bp} {S₁ : CurveSigns R 𝒰₁ Λ₁ (czParity J) bp} (S : BlockSigns S₀ S₁ 𝒰 Λ q₀)
  (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁)
  (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hq : NoLowIndex R 𝒰 Λ q₀) (hg : IsGenericValue R 𝒰 Λ q₀)

/-- The signs at the rigid blocks only. -/
def rigidSigns : BranchSigns R Λ (czParity J) bp (IsRigidBlock R 𝒰 Λ q₀) where
  sgn := S.sgn
  unit x T d h1 := S.unit x T d (Or.inl h1)
  natural T T' f d d' h1 h2 := S.natural T T' f d d' h1 (Or.inl h2)
  renumber x T d d' h1 := S.renumber x T d d' (Or.inl h1)
  rotate x T d d' z o h1 := S.rotate x T d d' z o (Or.inl h1)

include h hR in
theorem isCountable_rigid (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) : IsCountable R Λ (IsRigidBlock R 𝒰 Λ q₀) where
  iso h1 f := h1.iso f
  exists_triv h1 := h.exists_triv hR hF h1.1
  lin {_ T} h1 := h.nonempty_localLinData (buildingClass_bld T T.mem ▸ h1.1.1)

/-- **The signed counts of the rigid blocks** over the generic value `q₀`. -/
def blockCount : BlockCount δ (czParity J) bp :=
  h.blockCount hc hN hn hR hg (S.rigidSigns.weight (isCountable_rigid h hR (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).1) fun _ _ hd => by_contra fun h1 => hd (if_neg h1)

theorem blockCount_apply {β : Building H 3 (δ.δ 0).δ} (hβ : IsRigidBlock R 𝒰 Λ q₀ β) (d : Deco bp β) : (S.blockCount h hn hR hc hN hg).σ β d = S.count β d := if_pos hβ

theorem isRigidBlock_of_blockCount {β : Building H 3 (δ.δ 0).δ} {d : Deco bp β} (hd : (S.blockCount h hn hR hc hN hg).σ β d ≠ 0) : IsRigidBlock R 𝒰 Λ q₀ β := by_contra fun h1 => hd (if_neg h1)

/-! ## 5. The term of a boundary point -/

variable (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)

open Classical in
/-- **The term of a boundary point** `α`: its signed count times the word of its ends; `0` if `α` is not a boundary point or if an end lies over a bad orbit. -/
def blockTerm (α : Building H 3 (δ.δ 0).δ) : Weyl.W (vars hN (czParity J)) :=
  if IsBlockFace R 𝒰 Λ q₀ α ∧ EndsGood α then S.count α (dec α) • Weyl.word (vars hN (czParity J)) (goodWord α (dec α).N) (goodWord α (dec α).P) else 0

include h hn hR in
/-- The term does not depend on the decoration. -/
theorem blockTerm_eq {α : Building H 3 (δ.δ 0).δ} (hα : IsBlockFace R 𝒰 Λ q₀ α) (hgood : EndsGood α) (d : Deco bp α) : S.blockTerm hN dec α = S.count α d • Weyl.word (vars hN (czParity J)) (goodWord α d.N) (goodWord α d.P) := by
  have hF := (isTameFredholm_rep hn hR).1
  have hP := h.isCountable (q₀ := q₀) hR hF
  have h1 := (S.weight hP hF).smul_word_indep hN hgood d (dec α)
  rw [S.weight_apply hP hF (Or.inr hα), S.weight_apply hP hF (Or.inr hα)] at h1
  rw [blockTerm, if_pos ⟨hα, hgood⟩, h1]

include h hn hR in
/-- **The term at an object over the boundary point.** -/
theorem blockTerm_eq_branchSum {α : Building H 3 (δ.δ 0).δ} (hα : IsBlockFace R 𝒰 Λ q₀ α) (hgood : EndsGood α) {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) :
    S.blockTerm hN dec α = branchSum R Λ (S.sgn x T e) • Weyl.word (vars hN (czParity J)) (goodWord _ e.N) (goodWord _ e.P) := by
  have hF := (isTameFredholm_rep hn hR).1
  have h1 : Deco.Along f (e.map f.symm) e := (Deco.Along.map f.symm e).symm
  rw [S.blockTerm_eq h hn hR hN dec hα hgood (e.map f.symm), S.count_eq (h.isCountable hR hF) hF (Or.inr hα) h1, goodWord_congr h1.orbits.1.symm, goodWord_congr h1.orbits.2.symm]

/-- The free ends of a building are good if the invariant has good orbits. -/
theorem _root_.SFT.endsGood_iff_inv {α : Building H 3 (δ.δ 0).δ} (d : Deco bp α) : EndsGood α ↔ AllGood α.inv.2.1 ∧ AllGood α.inv.2.2 := by rw [← α.inv_cls]; exact endsGood_iff d

include h hn hR in
theorem blockTerm_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : S.blockTerm hN dec α = S.blockTerm hN dec β := by
  have hF := (isTameFredholm_rep hn hR).1
  have hgi : EndsGood β ↔ EndsGood α := by rw [endsGood_iff_inv (dec α), endsGood_iff_inv (dec β), inv_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt]
  by_cases hα : IsBlockFace R 𝒰 Λ q₀ α ∧ EndsGood α
  · have h1 := Deco.Along.map f (dec α)
    rw [S.blockTerm_eq h hn hR hN dec (hα.1.iso f) (hgi.2 hα.2) ((dec α).map f), S.blockTerm_eq h hn hR hN dec hα.1 hα.2 (dec α), S.count_iso (h.isCountable hR hF) hF (Or.inr hα.1) h1, goodWord_congr h1.orbits.1, goodWord_congr h1.orbits.2]
  · rw [blockTerm, blockTerm, if_neg hα, if_neg fun h3 => hα ⟨h3.1.iso f.symm, hgi.1 h3.2⟩]

include h hn hR in
/-- The term of a joined building, from the product rule. -/
theorem blockTerm_of_product {Λv Λu : FormSpace δ → ℚ≥0} {sv su : SignFn R bp} {ε a b : ℚ} {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (hp : IsProductCount Λ Λv Λu (czParity J) S.sgn sv su ε hv hu M d d')
    (hα : IsBlockFace R 𝒰 Λ q₀ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hgood : EndsGood (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (ha : ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso v (T.bld (R.S.A.X.PObj.levelVal 1 x))), a = branchSum R Λv (sv x T (d.map f)))
    (hb : ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso u (T.bld (R.S.A.X.PObj.levelVal 1 x))), b = branchSum R Λu (su x T (d'.map f))) :
    S.blockTerm hN dec (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) = (ε * faceSign M d d' (czParity J) * b * a) • joinWord M d d' (vars hN (czParity J)) := by
  have hF := (isTameFredholm_rep hn hR).1
  obtain ⟨x, T, ⟨f⟩⟩ := h.exists_triv hR hF hα.1
  obtain ⟨xv, Tv, fv, rfl⟩ := ha
  obtain ⟨xu, Tu, fu, rfl⟩ := hb
  obtain ⟨e, eN, eP, he⟩ := hp T Tv Tu fv fu ⟨f⟩
  rw [S.blockTerm_eq_branchSum h hn hR hN dec hα hgood f e, he]
  congr 1
  have h4 : ∀ {w : Building H 3 (δ.δ 0).δ} (L : List w.dom.S), goodWord w L = (L.map w.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
  rw [joinWord, h4 e.N, h4 e.P, eN, eP, List.filterMap_append, List.filterMap_append, ← h4, ← h4, ← h4, ← h4]

/-! ## 6. The boundary identity -/

include h hn hR in
/-- **The sum of the terms of the boundary points with a given invariant is zero.** -/
theorem sum_blockTerm (i : Invariants H) (g1 : AllGood i.2.1) (g2 : AllGood i.2.2) : ∑ᶠ z : {z : Cl H 3 (δ.δ 0).δ // z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out}, Building.wt z.1.out • S.blockTerm hN dec z.1.out = 0 := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hgood : ∀ z : {z : Cl H 3 (δ.δ 0).δ // z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out}, EndsGood z.1.out := fun z => (endsGood_iff_inv (dec _)).2 (by rw [z.2.1]; exact ⟨g1, g2⟩)
  obtain ⟨LN, hLN⟩ := Quot.exists_rep i.2.1
  obtain ⟨LP, hLP⟩ := Quot.exists_rep i.2.2
  choose x T f using fun z : {z : Cl H 3 (δ.δ 0).δ // z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out} => h.exists_triv hR hF z.2.2.1
  have he : ∀ z, ∃ e : Deco bp ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))), e.N.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LN ∧ e.P.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LP := fun z => by
    have h1 : ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).cls.inv = i := (Building.inv_cls _).trans ((inv_iso (f z).some le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans z.2.1)
    obtain ⟨d, -, h2, h3⟩ := Deco.exists_order (dec _) (LN := LN) (LP := LP) ((congrArg (fun a : Invariants H => a.2.1) h1).trans hLN.symm) ((congrArg (fun a : Invariants H => a.2.2) h1).trans hLP.symm)
    exact ⟨d, h2, h3⟩
  choose e heN heP using he
  -- all words are the same
  let W : Weyl.W (vars hN (czParity J)) := Weyl.word (vars hN (czParity J)) (LN.filterMap toGood) (LP.filterMap toGood)
  have h1 : ∀ z, S.blockTerm hN dec z.1.out = branchSum R Λ (S.sgn (x z) (T z) (e z)) • W := fun z => by
    have h4 : ∀ {w : Building H 3 (δ.δ 0).δ} (L : List w.dom.S), goodWord w L = (L.map w.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
    rw [S.blockTerm_eq_branchSum h hn hR hN dec z.2.2 (hgood z) (f z).some (e z), h4, h4, heN, heP]
  by_cases hodd : OddOnce (czParity J) i.2.1 ∧ OddOnce (czParity J) i.2.2
  · have h2 := S.stokes i g1 g2 hodd.1 hodd.2 LN LP x T e fun z => ⟨f z, heN z, heP z⟩
    have h3 : ∀ z : {z : Cl H 3 (δ.δ 0).δ // z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out}, Building.wt z.1.out • S.blockTerm hN dec z.1.out = (Building.wt z.1.out * branchSum R Λ (S.sgn (x z) (T z) (e z))) • W := fun z => by rw [h1, smul_smul]
    rw [finsum_congr h3, ← finsum_smul, h2, zero_smul]
  · -- an odd orbit is repeated: the word is zero
    have h2 : W = 0 := by
      by_contra h2
      have h3 := (Weyl.word_ne_zero_iff _ _).1 h2
      have e1 : (LN : Multiset (OrbitsStar H)) = i.2.1 := hLN
      have e2 : (LP : Multiset (OrbitsStar H)) = i.2.2 := hLP
      refine hodd ⟨?_, ?_⟩
      · rw [← e1]; exact oddOnce_of_count (e1 ▸ g1) fun g hg => (count_lawful _ _ inferInstance inferInstance _ _).le.trans (h3 g hg).1
      · rw [← e2]; exact oddOnce_of_count (e2 ▸ g2) fun g hg => (count_lawful _ _ inferInstance inferInstance _ _).le.trans (h3 g hg).2
    exact finsum_eq_zero_of_forall_eq_zero fun z => by rw [h1, h2, smul_zero, smul_zero]

include dec h₀ h₁ hq in
/-- **The boundary identity with one block.** For a perturbation `Λ` of the buildings with a marked sphere, given by `Λ₀` below and by `Λ₁` above the block, a generic value `q₀` and signs `S`, the signed counts of the rigid curves of `Λ₀`, `Λ₁` and of the rigid blocks satisfy `BlockBoundaryIdentity`. The decorations `dec` play no role. -/
theorem blockBoundaryIdentity : BlockBoundaryIdentity hN (S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 hc hN (indOdd_czParity hn hR)) (S.blockCount h hn hR hc hN hg) (S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 hc hN (indOdd_czParity hn hR)) := by
  have hF := (isTameFredholm_rep hn hR).1
  have r₀ : ∀ {v : Building H 3 (δ.δ 0).δ} (rv : IsRigid R 𝒰₀ Λ₀ v) (d : Deco bp v), ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso v (T.bld (R.S.A.X.PObj.levelVal 1 x))), S₀.count v d = branchSum R Λ₀ (S₀.sgn x T (d.map f)) := fun rv d => by
    obtain ⟨x, T, ⟨f⟩⟩ := h₀.exists_triv hR hF rv.1.1
    exact ⟨x, T, f, S₀.count_eq (h₀.isCountable hR hF) hF (Or.inl rv) (Deco.Along.map f d)⟩
  have r₁ : ∀ {v : Building H 3 (δ.δ 0).δ} (rv : IsRigid R 𝒰₁ Λ₁ v) (d : Deco bp v), ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso v (T.bld (R.S.A.X.PObj.levelVal 1 x))), S₁.count v d = branchSum R Λ₁ (S₁.sgn x T (d.map f)) := fun rv d => by
    obtain ⟨x, T, ⟨f⟩⟩ := h₁.exists_triv hR hF rv.1.1
    exact ⟨x, T, f, S₁.count_eq (h₁.isCountable hR hF) hF (Or.inl rv) (Deco.Along.map f d)⟩
  have rb : ∀ {v : Building H 3 (δ.δ 0).δ} (rv : IsRigidBlock R 𝒰 Λ q₀ v) (d : Deco bp v), ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso v (T.bld (R.S.A.X.PObj.levelVal 1 x))), S.count v d = branchSum R Λ (S.sgn x T (d.map f)) := fun rv d => by
    obtain ⟨x, T, ⟨f⟩⟩ := h.exists_triv hR hF rv.1
    exact ⟨x, T, f, S.count_eq (h.isCountable hR hF) hF (Or.inl rv) (Deco.Along.map f d)⟩
  have hdis : ∀ {𝒰' : Set (BldSpace δ)} {Λ' : FormSpace δ → ℚ≥0} (v : Building H 3 (δ.δ 0).δ), IsRigid R 𝒰' Λ' v → ¬ IsRigidBlock R 𝒰 Λ q₀ v := fun v hv hb => by
    have h1 := (h.isMarked hb.1).marks
    rw [hv.2.2, ncard_empty] at h1
    exact absurd h1 (by decide)
  have hset : ∀ i, blockClasses (IsRigid R 𝒰₀ Λ₀) (IsRigidBlock R 𝒰 Λ q₀) (IsRigid R 𝒰₁ Λ₁) i = {z : Cl H 3 (δ.δ 0).δ | z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out} := fun i => Set.ext fun z => h.mem_blockClasses_iff hn hR h₀ h₁ hq
  refine blockBoundaryIdentity_of_sum (P₀ := IsRigid R 𝒰₀ Λ₀) (Pb := IsRigidBlock R 𝒰 Λ q₀) (P₁ := IsRigid R 𝒰₁ Λ₁) (fun v d hd => by_contra fun h1 => hd (if_neg h1)) (fun β d hd => S.isRigidBlock_of_blockCount h hn hR hc hN hg hd) (fun v d hd => by_contra fun h1 => hd (if_neg h1))
    (fun v ht hv => not_isTrivialCyl_of_conn ht hv.2.1) (fun v ht hv => h.not_isTrivialCyl_of_top hv.1 ht) (fun v ht hv => not_isTrivialCyl_of_conn ht hv.2.1) hdis hdis (S.blockTerm hN dec) (fun α β ⟨f⟩ => S.blockTerm_iso h hn hR hN dec f) ?_ ?_ ?_ ?_
  · intro x p1 p2 M d d' hd g1 g2
    rw [S.blockCount_apply h hn hR hc hN hg p2, S₀.rigidCount_apply h₀ hn hR hF hc hN _ p1, ← one_mul (faceSign M d d' (czParity J))]
    exact S.blockTerm_of_product h hn hR hN dec x.1.2 x.2.2 M d d' (S.above x.1.2 x.2.2 M d d' p1 p2 hd) (h.isBlockFace_join_upp hn hR x.1.2 x.2.2 p1 p2 M) ((endsGood_iff_inv (dec _)).2 ⟨g1, g2⟩) (r₀ p1 d) (rb p2 d')
  · intro x p1 p2 M d d' hd g1 g2
    rw [S.blockCount_apply h hn hR hc hN hg p1, S₁.rigidCount_apply h₁ hn hR hF hc hN _ p2]
    exact S.blockTerm_of_product h hn hR hN dec x.1.2 x.2.2 M d d' (S.below x.1.2 x.2.2 M d d' p1 p2 hd) (h.isBlockFace_join_low hn hR x.1.2 x.2.2 p2 p1 M) ((endsGood_iff_inv (dec _)).2 ⟨g1, g2⟩) (rb p1 d) (r₁ p2 d')
  · intro i _ _
    refine (h.finite_blockFaces hn hR h₀ h₁ hq hc hN hg i).subset fun z hz => ?_
    have h1 := hz.1
    rwa [hset i] at h1
  · intro i g1 g2
    rw [hset i, ← S.sum_blockTerm h hn hR hN dec i g1 g2, finsum_subtype_eq_finsum_cond (fun z : Cl H 3 (δ.δ 0).δ => z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out) (f := fun z => Building.wt z.out • S.blockTerm hN dec z.out)]
    rfl

/-! ## 7. The conditions on the signs can be satisfied -/

include h hn hR h₀ h₁ hq in
/-- **All signs `1`**: if there are no rigid curves for `Λ₀` and `Λ₁`, and the rigid blocks over `q₀` have no ends, for example if the constant sphere is the only one, then the conditions on the signs at the blocks are satisfied. -/
def ofNoRigid (n₀ : ∀ α, ¬ IsRigid R 𝒰₀ Λ₀ α) (n₁ : ∀ α, ¬ IsRigid R 𝒰₁ Λ₁ α) (hb : ∀ β : Building H 3 (δ.δ 0).δ, IsRigidBlock R 𝒰 Λ q₀ β → β.data.pos = ∅ ∧ β.data.neg = ∅) : BlockSigns S₀ S₁ 𝒰 Λ q₀ :=
  have hf : ∀ α, ¬ IsBlockFace R 𝒰 Λ q₀ α := fun α hα => by
    rcases h.exists_join_of_isBlockFace hn hR h₀ h₁ hq hα with ⟨v, -, -, -, -, h1, -⟩ | ⟨-, u, -, -, -, -, h1, -⟩
    exacts [n₀ _ h1, n₁ _ h1]
  { sgn := fun _ _ _ _ => 1
    unit := fun _ _ _ _ _ _ => Or.inl rfl
    natural := fun {x x'} T T' f _ _ _ _ => by
      have h2 : R.g (R.S.A.X.PObj.levelVal 1 x) = R.g (R.S.A.X.PObj.levelVal 1 x') := (buildingClass_bld T T.mem).symm.trans ((buildingClass_eq.2 ⟨f⟩).trans (buildingClass_bld T' T'.mem))
      obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 h2)
      exact ⟨φ, h3.symm, h4.symm, fun _ _ => rfl⟩
    renumber := fun x T d d' hc _ L _ => by
      obtain ⟨h1, h2⟩ := hb _ (hc.resolve_right (hf _))
      have h3 : d.P = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => (h1 ▸ (d.memP z).1 hz : z ∈ (∅ : Set _)).elim
      have h4 : d.N = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => (h2 ▸ (d.memN z).1 hz : z ∈ (∅ : Set _)).elim
      rw [h3, h4, List.append_nil, koszul_eq_one List.nodup_nil fun x hx => by cases hx]; exact (mul_one (1 : ℚ)).symm
    rotate := fun x T d d' z o hc _ _ hz => by
      obtain ⟨h1, h2⟩ := hb _ (hc.resolve_right (hf _))
      rw [h1, h2] at hz
      exact (hz.elim id id : z ∈ (∅ : Set _)).elim
    above := fun _ _ _ _ _ h1 => (n₀ _ h1).elim
    below := fun _ _ _ _ _ _ h1 => (n₁ _ h1).elim
    stokes := fun i _ _ _ _ LN LP x T e _ => by
      have : IsEmpty {z : Cl H 3 (δ.δ 0).δ // z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out} := ⟨fun z => hf _ z.2.2⟩
      exact finsum_of_isEmpty _ }

end BlockSigns

end SFT
