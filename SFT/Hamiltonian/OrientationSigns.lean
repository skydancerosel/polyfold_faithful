import SFT.Hamiltonian.JoinSolutions
import SFT.Hamiltonian.DecoOrder
import SFT.Lift.AdmissiblePart

/-!
# Orientations of the solutions as signs of the linearized branches

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15 and 18; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Theorem 15.1.1.

`Λ` is a consistent perturbation of `∂̄_J̃` over `𝒰`, and `R` a representative of the section. The branches of `Λ` at an object `x` have linearizations `L : T_x → W_x` with weights. An orientation of `∂̄_J̃` gives a sign to each of these operators: at a rigid curve, where `L` is an isomorphism, the
sign of `L`; at a building with two floors and `ind D = 2`, where the kernel of `L` is a line with an outward direction, the sign of the outward vector. This file states what is used of such signs, in terms of the operators `L` only.

* `linearization_functor_of_rep`, **`ConsistentPerturbation.branchSum_mor`**: the linearized branches at the source and at the target of a morphism correspond to each other;
* `IsRigid`, `IsFace`: the connected solutions without marked points with `ind D = 1`, and those with `ind D = 2` and two floors;
* **`OrientationSigns R 𝒰 Λ par bp`**: the signs, with their properties;
* `OrientationSigns.count`: the signed count of the branches at a building with a decoration; **`OrientationSigns.count_eq`**: it does not depend on the object over the building;
* **`OrientationSigns.weight`**: the signed counts as weights of decorated buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

/-! ## 1. The linearized branches along a morphism -/

namespace Polyfold.SBLocalization

universe u

variable {A : SEP.{u}}

/-- **Theorem 15.1.1, the functor property, at one morphism**: for a functor `Λ` on `W` with a local section structure near the source `x` of `φ : x → y` the linearized branches at `y` are the images of those at `x`. -/
theorem linearization_functor_of_rep {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} (hΛ : IsWFunctor A Λ) (φ : A.Mor) {x y : A.X.PObj.Level 1} (hd : Nonempty (LocalLinData A Λ x))
    (hx : A.X.PObj.levelVal 1 x = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) : linearization f Λ y = grfPush φ (mem_levelSet_one_of_src hx) hx hy (linearization f Λ x) := by
  set hφ := mem_levelSet_one_of_src hx
  obtain ⟨d⟩ := hd
  set L := A.E.morIso φ
  have hso : IsOpen (d.c.φ.source ∩ (A.X.sheetAt φ).srcSet) := d.c.φ.isOpen_source.inter L.isOpen_U'
  set c := d.c.restrict inter_subset_left hso
  have hc : A.B.IsChart c := d.isChart.restrict inter_subset_left hso
  have hsub : c.φ.source ⊆ (A.X.sheetAt φ).srcSet := fun z hz => hz.2
  have hsubO : c.φ.source ⊆ d.O := fun z hz => d.sub hz.1
  have hx' : A.X.PObj.levelVal 1 x ∈ c.φ.source := ⟨d.mem, by rw [hx]; exact A.X.src_mem_sheetAt φ⟩
  have hy' : A.X.PObj.levelVal 1 y ∈ (L.transportChart c hsub).φ.source := by
    refine ⟨by rw [hy]; exact A.X.tgt_mem_sheetAt φ, ?_⟩
    change L.ϕ (A.X.PObj.levelVal 1 y) ∈ c.φ.source
    rw [hy, EpStrongBundle.morIso_ϕ_tgt, ← hx]; exact hx'
  set O := d.O ∩ (A.X.sheetAt φ).srcSet
  have hO : IsOpen O := d.isOpen.inter L.isOpen_U'
  have hrep : IsLocalRepOn A Λ O d.s d.σ := d.rep.mono hO inter_subset_left
  have hsubO' : c.φ.source ⊆ O := fun z hz => ⟨hsubO hz, hsub hz⟩
  let dx : LocalLinData A Λ x := ⟨O, hO, d.k, d.s, d.σ, hrep, c, hc, hsubO', hx'⟩
  let dy : LocalLinData A Λ y :=
    ⟨transSet φ O, isOpen_transSet φ hO, d.k, fun i => transSec φ (d.s i), d.σ, isLocalRepOn_transSec hΛ hO inter_subset_right hrep, L.transportChart c hsub, L.isChart_transportChart c hsub hc, fun z hz => ⟨hz.1, hsubO' hz.2⟩, hy'⟩
  rw [linearization_eq hf dy, linearization_eq hf dx]
  exact linSumIntr_transportChart hf hφ hx hy hrep.2.1 hc hsub hsubO' hx' hy'

end Polyfold.SBLocalization

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- The operators `T_x → W_x` at an object `x`. -/
abbrev Op (R : CRRep δ) (x : R.S.A.X.PObj.Level 1) : Type _ := R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}

/-- **The linearizations of the branches** of `Λ` through `∂̄_J̃(x)`. -/
def branchOps (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) (x : R.S.A.X.PObj.Level 1) : Finset (Op R x) := (linearization R.F (pullΛ R Λ) x).support

section Mor

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **The signed counts at the source and at the target of a morphism agree** if the signs of the operators which correspond to each other agree. -/
theorem ConsistentPerturbation.branchSum_mor (h : ConsistentPerturbation R 𝒰 Λ) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (φ : R.S.A.Mor) {x y : R.S.A.X.PObj.Level 1} (hU : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰)
    (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 y = R.S.A.X.tgt φ) {s : Op R x → ℚ} {s' : Op R y → ℚ} (hs : ∀ L ∈ branchOps R Λ x, s' (conjOp φ (mem_levelSet_one_of_src hx) hx hy L) = s L) :
    branchSum R Λ s' = branchSum R Λ s := by
  have h1 := linearization_functor_of_rep hF (fun q => by rw [pullΛ, pullΛ, EpStrongBundle.π_μ]) φ (h.nonempty_localLinData hU) hx hy
  unfold branchSum
  rw [h1, grfPush, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ a b => by push_cast; ring]
  exact Finset.sum_congr rfl fun L hL => congrArg _ (hs L hL)

end Mor

/-! ## 2. The solutions of index one and two -/

/-- **A rigid curve**: a connected solution without marked points with `ind D = 1`. -/
def IsRigid (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (α : Building H 3 (δ.δ 0).δ) : Prop := (IsSolutionFor 𝒰 Λ α ∧ HasInd R α 1) ∧ α.cls.IsConn ∧ α.data.mark = ∅

/-- **A boundary point of a solution space of dimension one**: a connected solution without marked points with `ind D = 2` and two floors. -/
def IsFace (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (α : Building H 3 (δ.δ 0).δ) : Prop := (IsSolutionFor 𝒰 Λ α ∧ HasInd R α 2 ∧ α.data.top = 1) ∧ α.cls.IsConn ∧ α.data.mark = ∅

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q}

theorem mark_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : β.data.mark = ∅ ↔ α.data.mark = ∅ := by rw [← f.mark, image_eq_empty]

theorem isConn_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : β.cls.IsConn ↔ α.cls.IsConn := by rw [cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt]

theorem IsRigid.iso {α β : Building H 3 (δ.δ 0).δ} (h : IsRigid R 𝒰 Λ α) (f : Building.Iso α β) : IsRigid R 𝒰 Λ β := ⟨⟨h.1.1.iso ⟨f⟩, h.1.2.congr ⟨f⟩⟩, (isConn_iso f).2 h.2.1, (mark_iso f).2 h.2.2⟩

theorem IsFace.iso {α β : Building H 3 (δ.δ 0).δ} (h : IsFace R 𝒰 Λ α) (f : Building.Iso α β) : IsFace R 𝒰 Λ β := ⟨⟨h.1.1.iso ⟨f⟩, h.1.2.1.congr ⟨f⟩, f.top.trans h.1.2.2⟩, (isConn_iso f).2 h.2.1, (mark_iso f).2 h.2.2⟩

theorem isSolutionFor_of {α : Building H 3 (δ.δ 0).δ} (h : IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α) : IsSolutionFor 𝒰 Λ α := h.elim (fun h => h.1.1) fun h => h.1.1

/-! ## 3. The signs -/

variable (R bp) in
/-- Numbers `s(x, T, d, L)` for the objects `x`, the trivializations `T` near `x`, which give a building `T.bld x` over `x`, the decorations `d` of this building, and the operators `L : T_x → W_x`. -/
abbrev SignFn : Type _ := ∀ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)), Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)) → Op R x → ℚ

variable (𝒰 Λ par) in
/-- **The boundary orientation at a building with two floors.** Let `v` (below) and `u` (above) be rigid curves, `M` a partial matching of the positive ends of `v` with the negative ends of `u`, not empty, and `d`, `d'` decorations of `v`, `u` which fit to `M`. Let `x` be an object over the joined building, `x_{b_v}`, `x_{b_u}` objects
over `v` and `u`, and `𝔤` a germ of variations of the building over `x` together with its pieces. Let `L` be the operator of a branch at `x` which restricts to the operators `L_v`, `L_u` of branches at the two curves. Then

`s(L) = - K s(L_u) s(L_v)`, `K = faceSign M d d'`,

where `s(L)` is formed with a decoration of the joined building in which the free ends stand in the order `P_u P_v'`, `N_u' N_v` (`'` for the ends which are not matched).

*The sign.* The orientation of a glued operator is glued from the orientations of the floors, the upper floor first. The outward vector `h` at the building with two floors is the direction in which the distance of the floors grows; in terms of the shifts of the floors it is the shift of the upper floor. If `o(u)`, `o(v)` are the
orientations of the operators `D_u`, `D_v` before the quotient by the shifts, then the glued orientation is `(-1)^{ind D_u} h ∧ o(u) ⊗ o(v)`, up to the sign of the ends, where on the right `o(u)`, `o(v)` are read after the quotient; for a rigid curve `u` this gives the factor `-1`. The ends of the two floors stand in the order `P_u N_u P_v N_v`;
the factor `K` is the Koszul sign which brings them into the order (matched pairs) `P_u P_v'` `N_u' N_v`. A matched pair consists of two ends over the same orbit, so it is even, and it can be omitted without a further sign. This is the sign which belongs to the product in the Weyl algebra, see `Weyl.PMatch.wsign_eq_ksign`.

The decoration of the joined building is asserted to exist; if the free ends are good and no odd orbit is repeated at the ends of the same sign, the value of `s(L)` is determined by the order of the orbits. -/
def IsProductSign (s : SignFn R bp) : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), IsRigid R 𝒰 Λ v → IsRigid R 𝒰 Λ u → M.dom.Nonempty → Fits M d d' →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι), IsFaceGerm T xb Tb 𝔤 → PieceVariations T xb Tb 𝒜 𝔤 → Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x))) →
        ∃ (bv bu : 𝒥) (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))), bv ≠ bu ∧ (∀ b, b = bv ∨ b = bu) ∧
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
            ∀ L ∈ branchOps R Λ x, ∀ Lb : ∀ b, Op R (xb b), (∀ b, Lb b ∈ branchOps R Λ (xb b)) → 𝔤.Related L Lb →
              s x T e L = -1 * faceSign M d d' par * s (xb bu) (Tb bu) (d'.map fu) (Lb bu) * s (xb bv) (Tb bv) (d.map fv) (Lb bv)

variable (𝒰 Λ par) in
/-- **The sum over the boundary points is zero.** Let `a` be a class: one genus, no marked points, good orbits at the ends, no odd orbit twice at the ends of the same sign, and an area. For every boundary point `z` of the solution space of dimension one in the class `a` let `x(z)` be an object over `z`, and `e(z)` a decoration for which the orbits at the ends stand in a fixed
order. Then `∑_z (1/#Aut z) ∑_L w(L) s(L) = 0`, where `L` runs over the branches at `x(z)`, with the weights `w(L)`. The sum is finite for a consistent perturbation, see `OrientationSigns.finite_faces`. -/
def IsBoundarySumZero (s : SignFn R bp) : Prop :=
  ∀ a : BClass H, a.IsAdmissible par → a.1.2.1 = 0 → ∀ (LN LP : List (OrbitsStar H)) (x : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} → R.S.A.X.PObj.Level 1) (T : ∀ z, ChartTriv R (R.S.A.X.PObj.levelVal 1 (x z))) (e : ∀ z, Deco bp ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z)))),
    (∀ z, Nonempty (Building.Iso z.1.out ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z)))) ∧ (e z).N.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LN ∧ (e z).P.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LP) →
      ∑ᶠ z, Building.wt z.1.out * branchSum R Λ (s (x z) (T z) (e z)) = 0

variable (R 𝒰 Λ par bp) in
/-- **The orientations of the solutions as signs of the linearized branches.**

`sgn x T d L = ± 1` is the sign of the operator `L` of a branch at the object `x`, for the decoration `d` (an order of the ends and a marker at each end) of the building `T.bld x` over `x`. At a rigid curve `L` is an isomorphism, and `sgn` is its sign for the orientation of `∂̄_J̃` which belongs to `d`. At a building with two
floors and `ind D = 2` the kernel of `L` is a line, and `sgn` is the sign of the outward vector of this line.

* `unit`: the values are `1` or `-1`.
* `natural`: the independence of the object over a building. An isomorphism of the buildings over `x` and `x'` which carries the decorations to each other belongs to a morphism `φ : x → x'`, and the operators `L` and `φ_* L` have the same sign. This holds in particular for the automorphisms of a building.
* `renumber`: another order of the ends changes the signs by the Koszul sign of the odd ends.
* `rotate`: the rotation of one marker by `1/κ` changes the signs at a bad orbit, and does not change them at a good orbit (Eliashberg–Givental–Hofer, 1.8).
* `product`: the comparison of the boundary orientation with the orientations of the two floors, see `IsProductSign`.
* `stokes`: the signed number of the boundary points in a class is zero, see `IsBoundarySumZero`. -/
structure OrientationSigns where
  sgn : SignFn R bp
  unit : ∀ x T d, IsRigid R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) ∨ IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) → ∀ L ∈ branchOps R Λ x, sgn x T d L = 1 ∨ sgn x T d L = -1
  natural : ∀ {x x'} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')) (f : Building.Iso (T.bld (R.S.A.X.PObj.levelVal 1 x)) (T'.bld (R.S.A.X.PObj.levelVal 1 x'))) d d', Deco.Along f d d' →
    IsRigid R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) ∨ IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) →
      ∃ (φ : R.S.A.Mor) (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 x' = R.S.A.X.tgt φ), ∀ L ∈ branchOps R Λ x, sgn x' T' d' (conjOp φ (mem_levelSet_one_of_src hx) hx hy L) = sgn x T d L
  renumber : ∀ x T d d', IsRigid R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) ∨ IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) → d.ray = d'.ray →
    ∀ L ∈ branchOps R Λ x, sgn x T d' L = Weyl.koszul (fun z => Building.ptPar par (T.bld (R.S.A.X.PObj.levelVal 1 x)) z = 1) (d.P ++ d.N) (d'.P ++ d'.N) * sgn x T d L
  rotate : ∀ x T d d' z (o : orbits H), IsRigid R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) ∨ IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) → d.N = d'.N → d.P = d'.P →
    z ∈ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.pos ∨ z ∈ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.neg → (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit z = some o → (∀ y, y ≠ z → d'.ray y = d.ray y) →
      d'.ray z = (T.bld (R.S.A.X.PObj.levelVal 1 x)).dom.rot z (1 / o.1.k) (d.ray z) → ∀ L ∈ branchOps R Λ x, open Classical in sgn x T d' L = (if IsBad H o.1 then -1 else 1) * sgn x T d L
  product : IsProductSign 𝒰 Λ par sgn
  stokes : IsBoundarySumZero 𝒰 Λ par sgn

/-! ## 4. The signed count of the branches at a building -/

/-- An object with a trivialization over a given building. -/
theorem ConsistentPerturbation.exists_triv (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) :
    ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)), Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨y, hy, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 y)
  exact ⟨y, T, buildingClass_eq.1 (hx.symm.trans ((congrArg R.g hy).symm.trans (buildingClass_bld T T.mem).symm))⟩

namespace OrientationSigns

variable (S : OrientationSigns R 𝒰 Λ par bp)

open Classical in
/-- **The signed count of the branches at a building** `α` with the decoration `d`: the sum over the branches of their weights with the signs of their linearizations, at an object over `α`. -/
def count (α : Building H 3 (δ.δ 0).δ) (d : Deco bp α) : ℚ :=
  if h : ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)), Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) then branchSum R Λ (S.sgn h.choose h.choose_spec.choose (d.map h.choose_spec.choose_spec.some)) else 0

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {α β : Building H 3 (δ.δ 0).δ}

include h hF in
theorem branchSum_natural {x x' : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')} {f : Building.Iso (T.bld (R.S.A.X.PObj.levelVal 1 x)) (T'.bld (R.S.A.X.PObj.levelVal 1 x'))} {d : Deco bp _} {d' : Deco bp _} (hd : Deco.Along f d d')
    (hc : IsRigid R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) ∨ IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) : branchSum R Λ (S.sgn x' T' d') = branchSum R Λ (S.sgn x T d) := by
  obtain ⟨φ, hx, hy, h1⟩ := S.natural T T' f d d' hd hc
  exact h.branchSum_mor hF φ ((buildingClass_bld T T.mem) ▸ (isSolutionFor_of hc).1) hx hy h1

include h hF in
/-- **The signed count does not depend on the object over the building**, nor on the trivialization and on the isomorphism. -/
theorem count_eq (hc : IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))} {d : Deco bp α} {d' : Deco bp _} (hd : Deco.Along f d d') : S.count α d = branchSum R Λ (S.sgn x T d') := by
  have h1 : ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)), Nonempty (Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) := ⟨x, T, ⟨f⟩⟩
  rw [count, dif_pos h1]
  exact (S.branchSum_natural h hF ((Deco.Along.map _ d).symm.trans hd) (hc.imp (fun h => h.iso h1.choose_spec.choose_spec.some) fun h => h.iso h1.choose_spec.choose_spec.some)).symm

include h hR hF in
/-- Isomorphisms preserve the signed counts. -/
theorem count_iso (hc : IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α) {f : Building.Iso α β} {d : Deco bp α} {d' : Deco bp β} (hd : Deco.Along f d d') : S.count β d' = S.count α d := by
  have hc' : IsRigid R 𝒰 Λ β ∨ IsFace R 𝒰 Λ β := hc.imp (fun h => h.iso f) fun h => h.iso f
  obtain ⟨x, T, ⟨g⟩⟩ := h.exists_triv hR hF (isSolutionFor_of hc')
  rw [S.count_eq h hF hc' (Deco.Along.map g d'), S.count_eq h hF hc (hd.trans (Deco.Along.map g d'))]

theorem branchSum_smul {x : R.S.A.X.PObj.Level 1} {s s' : Op R x → ℚ} {c : ℚ} (hs : ∀ L ∈ branchOps R Λ x, s' L = c * s L) : branchSum R Λ s' = c * branchSum R Λ s := by
  unfold branchSum Finsupp.sum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun L hL => by
    change _ * s' L = c * (_ * s L)
    rw [hs L hL]; ring

open Classical in
include hR in
/-- **The signed counts as weights of decorated buildings**, `0` for the buildings which are neither rigid curves nor boundary points of a solution space of dimension one. -/
def weight : DecoWeight δ par bp where
  σ α d := if IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α then S.count α d else 0
  iso {α β} f d d' h1 h2 h3 := by
    by_cases hc : IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α
    · rw [if_pos hc, if_pos (hc.imp (fun h => h.iso f) fun h => h.iso f)]
      exact S.count_iso h hR hF hc ⟨h1, h2, h3⟩
    · rw [if_neg hc, if_neg fun h => hc (h.imp (fun h => h.iso f.symm) fun h => h.iso f.symm)]
  renumber α d d' hr := by
    by_cases hc : IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α
    · rw [if_pos hc, if_pos hc]
      obtain ⟨x, T, ⟨g⟩⟩ := h.exists_triv hR hF (isSolutionFor_of hc)
      rw [S.count_eq h hF hc (Deco.Along.map g d), S.count_eq h hF hc (Deco.Along.map g d')]
      refine branchSum_smul fun L hL => ?_
      rw [S.renumber x T (d.map g) (d'.map g) (hc.imp (fun h => h.iso g) fun h => h.iso g) (by funext y; exact congrArg (fun r : α.dom.S → E2 => g.φ.D _ (r (g.φ.φ.symm y))) hr) L hL]
      congr 1
      change Weyl.koszul _ (d.P.map g.φ.φ ++ d.N.map g.φ.φ) (d'.P.map g.φ.φ ++ d'.N.map g.φ.φ) = _
      rw [← List.map_append, ← List.map_append, koszul_map g.φ.injective]
      simp only [Building.ptPar, g.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt]
    · rw [if_neg hc, if_neg hc, mul_zero]
  rotate α d d' z o hN hP hz ho hy hr := by
    by_cases hc : IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α
    · rw [if_pos hc, if_pos hc]
      obtain ⟨x, T, ⟨g⟩⟩ := h.exists_triv hR hF (isSolutionFor_of hc)
      rw [S.count_eq h hF hc (Deco.Along.map g d), S.count_eq h hF hc (Deco.Along.map g d')]
      refine branchSum_smul fun L hL => ?_
      refine S.rotate x T (d.map g) (d'.map g) (g.φ.φ z) o (hc.imp (fun h => h.iso g) fun h => h.iso g) (congrArg (List.map _) hN) (congrArg (List.map _) hP) (by rwa [g.mem_pos, g.mem_neg]) ((g.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt z).trans ho) (fun y' hy' => ?_) ?_ L hL
      · obtain ⟨y, rfl⟩ : ∃ y, g.φ.φ y = y' := ⟨_, g.φ.φ.apply_symm_apply y'⟩
        rw [Deco.map_ray, Deco.map_ray, hy y fun e => hy' (e ▸ rfl)]
      · rw [Deco.map_ray, Deco.map_ray, hr, g.φ.D_rot]
    · rw [if_neg hc, if_neg hc, mul_zero]

theorem weight_apply (hc : IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α) (d : Deco bp α) : (S.weight h hR hF).σ α d = S.count α d := if_pos hc

end OrientationSigns

end SFT
