import GWMemoir.General.JFamilyEstimates
import GWMemoir.General.JFamilyFilledFamily
import GWMemoir.General.RegularityFilled

/-!
# The filled section of the family of almost complex structures is regularizing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1–4.2, Proposition 4.7, (4.4), (4.5), and Theorem 1.12 with the
paragraph after Remark 1.13.

If `1 + c S` is an isomorphism from `J'` to `J`, then `f̂_J + c ĝ_S = Θ f̂_{J'}`, where the isomorphisms `Θ(p)` preserve the levels
`(n, n + 1)`.  Hence `f̂_J + c ĝ_S` is regularizing, as `f̂_{J'}` is, and the same holds for the family with the parameter `t`, which
is finite-dimensional.

## Main results

* `IsFibreMap.mem_range`: fibre maps preserve the levels `(n, n + 1)`;
* `GoodData.fillOpen_eq`: the domain of the retraction does not depend on the almost complex structure;
* **`GoodData.fill_add_crossFill_regularizing`**: `f̂_J + c ĝ_S` is regularizing;
* **`GoodData.prop_4_7_familyFill`**: Proposition 4.7 for the filled section of the family;
* `GoodData.liftForm_familyFill`: at the points of `ℝ × O` it is the principal part of `w ↦ ∂̄_J w + c(t) ½ (S ∘ Tw + J ∘ S ∘ Tw ∘ j)`;
  `GoodData.familyFill_mem_hatTotal`: it takes values in `K̂`;
* `GoodData.mem_params_of_fixed_add`: a point at which `ρ_a (f̂_J + c ĝ_S) = f̂_J + c ĝ_S` lies in `O`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-- **Fibre maps preserve the levels `(n, n + 1)`.** -/
theorem IsFibreMap.mem_range {P X Y : ScBanach} {U : Set (P 0)} {M : P 0 → X 0 →L[ℝ] Y 0} (h : IsFibreMap U M) {n : ℕ}
    (x : P n) (hx : P.toBase n x ∈ U) {ξ : X 0} (hξ : ξ ∈ range (X.toBase (n + 1))) :
    M (P.toBase n x) ξ ∈ range (Y.toBase (n + 1)) := by
  obtain ⟨M₁, hM, hM'⟩ := h.shift
  obtain ⟨ζ, rfl⟩ := hξ
  obtain ⟨y, hy⟩ := (hM.isSc1.isSc0).mem_range n (⟨x, ζ⟩ : P n × X (n + 1)) (by
    rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase]; exact ⟨hx, mem_univ _⟩)
  refine ⟨y, ?_⟩
  have h1 := hM' _ hx (X.shift.toBase n ζ)
  rw [← X.shift_toBase] at h1
  rw [← h1, Y.shift_toBase]
  refine congrArg (Y.toBase 1) (hy.trans (congrArg M₁ ?_))
  rw [ScBanach.prod_toBase]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {J' J : AlmostComplexStructure E Q} {o : NodeOrder α.dom} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The domain of the retraction `(a, v, η) ↦ (a, v, π_a η)` does not depend on the almost complex structure. -/
lemma fillOpen_eq : D.fillOpen J' o hβ = D.fillOpen J o hβ := rfl

variable (hU' : D.IsShort J') (hU : D.IsShort J) (B : ComplexIso J' J) (S : AntiField J) {s : ℝ}
  (hB : ∀ x v, B.map x v = v + s • S.map x v) (hT : SmallDiskStructure.TorusConstituents α.dom) (hR : D.IsWithinExpRadius)

include hU' hB hT hR in
/-- **`f̂_J + c ĝ_S` is regularizing.** -/
theorem fill_add_crossFill_regularizing {n : ℕ} (x : D.ParSp n) (hx : D.ParSp.toBase n x ∈ D.fillOpen J o hβ)
    (h : fill hβ hU (D.ParSp.toBase n x) + s • crossFill hβ hU S (D.ParSp.toBase n x) ∈ range ((D.Fu J).toBase (n + 1))) :
    D.ParSp.toBase n x ∈ range (D.ParSp.toBase (n + 1)) := by
  have hd := fillOpen_subset o hβ hx
  have h1 := (isFibreMap_fillChange hβ hU hU' B.symm D.isOpen_fillDom subset_rfl).mem_range x hd h
  rw [← fillChange_fill hβ hU' hU B S hB hd, fillChange_symm hβ hU' hU B hd] at h1
  exact fill_regularizing (J := J') hU' hT hR x hx h1

include hU' hB in
/-- **The filling property**: a point of the domain at which `ρ_a (f̂_J + c ĝ_S) = f̂_J + c ĝ_S` lies in `O`. -/
theorem mem_params_of_fixed_add {p : D.ParSp 0} (hp : p ∈ D.fillDom)
    (h : D.hatRho J o hβ p.1 (fill hβ hU p + s • crossFill hβ hU S p) = fill hβ hU p + s • crossFill hβ hU S p) :
    p ∈ D.params o hβ := by
  refine mem_params_of_fixed (J := J') hU' hp ((hatFam_eq_iff o hβ hp.2 _).2 ?_)
  have h1 := projForm_fillChange_eq_self hβ hU hU' B.symm hp ((hatFam_eq_iff o hβ hp.2 _).1 h)
  rwa [← fillChange_fill hβ hU' hU B S hB hp, fillChange_symm hβ hU' hU B hp] at h1

omit hβ in
private lemma liftForm_add_smul {hβ : IsCutoff β} (hT : SmallDiskStructure.TorusConstituents α.dom) (hU : D.IsShort J) (r : ℝ)
    (q : D.params o hβ) (w w' : hatFibre J q 0) :
    liftForm hT q (w.1 + r • w'.1) = liftForm hT q w.1 + r • liftForm hT q w'.1 := by
  have h := congrArg Subtype.val ((liftFibre hT hU q).map_add w (r • w'))
  rw [map_smul] at h
  exact h

/-- The values over `O`, for a fixed parameter. -/
theorem fill_add_crossFill_mem_hatFibre (r : ℝ) (q : D.params o hβ) :
    fill hβ hU q.1 + r • crossFill hβ hU S q.1 ∈ hatFibre J q 0 := by
  have h1 : fill hβ hU q.1 ∈ hatFibre J q 0 := mem_hatFibre_zero.2 (fill_mem_hatTotal hU q.2)
  have h2 : crossFill hβ hU S q.1 ∈ hatFibre J q 0 := mem_hatFibre_zero.2 (crossFill_mem_hatTotal hU S q.2)
  exact Submodule.add_mem _ h1 (Submodule.smul_mem _ r h2)

/-- The section in the lifted family, for a fixed parameter. -/
theorem liftForm_fill_add_crossFill (r : ℝ) (q : D.params o hβ) :
    liftForm hT q (fill hβ hU q.1 + r • crossFill hβ hU S q.1) =
      stableCR J (fam hT q) + r • stableCRField J S.map (fam hT q) := by
  have h1 : fill hβ hU q.1 ∈ hatFibre J q 0 := mem_hatFibre_zero.2 (fill_mem_hatTotal hU q.2)
  have h2 : crossFill hβ hU S q.1 ∈ hatFibre J q 0 := mem_hatFibre_zero.2 (crossFill_mem_hatTotal hU S q.2)
  rw [← liftForm_fill hT hU q, ← liftForm_crossFill hU S hT q]
  exact liftForm_add_smul hT hU r q ⟨_, h1⟩ ⟨_, h2⟩

variable {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)

variable (c) in
/-- **The filled section of the family takes values in `K̂` over `ℝ × O`.** -/
theorem familyFill_mem_hatTotal {x : D.ParSpT 0} (hx : D.parLine.proj 0 x ∈ D.params o hβ) :
    (D.parLine.proj 0 x, familyFill hβ hU S c x) ∈ D.hatTotal J o hβ :=
  (mem_hatFibre_zero (q := ⟨D.parLine.proj 0 x, hx⟩) (w := familyFill hβ hU S c x)).1
    (fill_add_crossFill_mem_hatFibre hβ hU S (c (D.parLine.coord x)) ⟨D.parLine.proj 0 x, hx⟩)

variable (c) in
/-- **The section of the family in the lifted family**: over `ℝ × O` the filled section is the principal part of
`w ↦ ∂̄_J w + c(t) ½ (S ∘ Tw + J ∘ S ∘ Tw ∘ j)`. -/
theorem liftForm_familyFill {x : D.ParSpT 0} (hx : D.parLine.proj 0 x ∈ D.params o hβ) :
    liftForm hT ⟨_, hx⟩ (familyFill hβ hU S c x) =
      stableCR J (fam hT ⟨_, hx⟩) + c (D.parLine.coord x) • stableCRField J S.map (fam hT ⟨_, hx⟩) :=
  liftForm_fill_add_crossFill hβ hU S hT (c (D.parLine.coord x)) ⟨_, hx⟩

include hc hT hR in
/-- **Proposition 4.7 for the filled section of the family**, on every open subset of the domain of the retraction on which
`1 + c(t) S` is an isomorphism from an almost complex structure `J_t` to `J`: it is sc-smooth and regularizing. -/
theorem prop_4_7_familyFill {W : Set (D.ParSpT 0)} (hW : IsOpen W)
    (hJ : ∀ x ∈ W, ∃ J' : AlmostComplexStructure E Q, D.IsShort J' ∧ ∃ B : ComplexIso J' J,
      ∀ q v, B.map q v = v + c (D.parLine.coord x) • S.map q v) :
    Prop_4_7 (D.parLine.proj 0 ⁻¹' D.fillOpen J o hβ ∩ W) (familyFill hβ hU S c) := by
  have hO : IsOpen (D.parLine.proj 0 ⁻¹' D.fillOpen J o hβ ∩ W) :=
    ((D.fillBase J o hβ).isOpen.preimage (D.parLine.proj 0).continuous).inter hW
  refine ⟨(isScSmooth_familyFill hβ hU S hc).of_subset (isScDomain_open hO) fun x hx => fillOpen_subset o hβ hx.1,
    fun n x hx h => ?_⟩
  obtain ⟨J', hU', B, hB⟩ := hJ _ hx.2
  have e := D.parLine.proj.toBase_comm n x
  have h1 : D.parLine.proj 0 (D.ParSpT.toBase n x) ∈ range (D.ParSp.toBase (n + 1)) := by
    rw [← e]
    refine fill_add_crossFill_regularizing hβ hU' hU B S hB hT hR (D.parLine.proj n x) (by rw [e]; exact hx.1) ?_
    rw [e]; exact h
  obtain ⟨y, hy⟩ := h1
  obtain ⟨d, hd⟩ := D.ParSpT.mem_smooth_iff.1 D.parLine.dir_smooth (n + 1)
  refine ⟨D.parLine.sec (n + 1) y + D.parLine.coord (D.ParSpT.toBase n x) • d, ?_⟩
  rw [map_add, map_smul, D.parLine.sec.toBase_comm, hy, hd]
  exact (D.parLine.decomp _).symm

end GoodData

end GWMemoir.General
