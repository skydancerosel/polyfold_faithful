import GWMemoir.General.RenumberingCategory

/-!
# The numbering of the marked points: the strong bundles of the forms

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–96), Proposition 3.39.

A permutation `σ` of `{1, …, m}` changes neither the forms along `u` nor the projections `ρ_a`.  So the bundles `K̂ → O` for `D` and
for `D^σ` are the same: `(q, ξ) ↦ (q, ξ)` is an isomorphism of strong bundles, and it is compatible with the transitions of the
lifted families.

## Main definitions and results

* `bundleRenumbering`: the map `(q, ξ) ↦ (q, ξ)` of the total spaces; `isStrongBundleMap_bundleRenumbering`,
  **`isStrongBundleIsoOn_bundleRenumbering`**;
* **`bundleRenumbering_trans`**: it is compatible with the transitions of lifted charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.EpStrongBundle
open GWMemoir.Neck (IsCutoff)
open GroupoidStr (TransitionSet)

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m)) (J : AlmostComplexStructure E Q)
  {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
  (V : D.UniformizingDomain o hβ hT)

/-! ## 1. The map of the total spaces -/

variable {V J} in
/-- The points of the total space over `q` are the points of the fibre of `K̂`. -/
private theorem mem_total (q : V.Space) (w : D.Fu J 0) :
    (q.down.1, w) ∈ p1bgK (O := V.dom) (Φ := V.formFam J) ↔ w ∈ hatFibre J (par q) 0 :=
  ⟨fun h => (formFam_apply_iff q w).1 h.2, fun h => ⟨q.down.2, (formFam_apply_iff q w).2 h⟩⟩

variable {V J} in
private theorem fibre_proj (k : V.Total J) : k.down.1.2 ∈ hatFibre J (par (V.proj J k)) 0 := (mem_total (V.proj J k) k.down.1.2).1 k.down.2

variable {V J} in
private theorem total_ext {k k' : V.Total J} (h : V.proj J k = V.proj J k') (h' : k.down.1.2 = k'.down.1.2) : k = k' :=
  ULift.ext _ _ (Subtype.ext (Prod.ext (congrArg (fun x : V.Space => x.down.1) h) h'))

/-- The inverse of `O → O^σ`. -/
private def unpoint : (permutedDomain σ hTσ V).Space → V.Space := (domainHomeo σ hTσ V).symm

private theorem unpoint_point (x : V.Space) : unpoint σ hTσ V (domainPoint σ hTσ V x) = x := (domainHomeo σ hTσ V).symm_apply_apply x

private theorem point_unpoint (x : (permutedDomain σ hTσ V).Space) : domainPoint σ hTσ V (unpoint σ hTσ V x) = x :=
  (domainHomeo σ hTσ V).apply_symm_apply x

private theorem mem_renumbered (x : V.Space) (w : D.Fu J 0) :
    permutedForms σ D J 0 w ∈ hatFibre J (par (domainPoint σ hTσ V x)) 0 ↔ w ∈ hatFibre J (par x) 0 :=
  permutedForms_mem_hatFibre σ (q := par x)

/-- **The map `(q, ξ) ↦ (q, ξ)`** of the total spaces of the bundles for `D` and `D^σ`. -/
def bundleRenumbering (k : V.Total J) : (permutedDomain σ hTσ V).Total J :=
  ULift.up ⟨((domainPoint σ hTσ V (V.proj J k)).down.1, permutedForms σ D J 0 k.down.1.2),
    (mem_total _ _).2 ((mem_renumbered σ J hTσ V _ _).2 (fibre_proj k))⟩

private theorem mem_unrenumbered (k : (permutedDomain σ hTσ V).Total J) :
    unpermutedForms σ D J 0 k.down.1.2 ∈ hatFibre J (par (unpoint σ hTσ V ((permutedDomain σ hTσ V).proj J k))) 0 := by
  refine (mem_renumbered σ J hTσ V _ _).1 ?_
  have h := fibre_proj k
  rw [← point_unpoint σ hTσ V ((permutedDomain σ hTσ V).proj J k)] at h
  exact (congrArg (· ∈ hatFibre J (par (domainPoint σ hTσ V (unpoint σ hTσ V ((permutedDomain σ hTσ V).proj J k)))) 0)
    (permutedForms_unpermutedForms σ (D := D) (J := J) k.down.1.2)).mpr h

/-- Its inverse. -/
def bundleUnrenumbering (k : (permutedDomain σ hTσ V).Total J) : V.Total J :=
  ULift.up ⟨((unpoint σ hTσ V ((permutedDomain σ hTσ V).proj J k)).down.1, unpermutedForms σ D J 0 k.down.1.2),
    (mem_total _ _).2 (mem_unrenumbered σ J hTσ V k)⟩

theorem proj_bundleRenumbering (k : V.Total J) :
    (permutedDomain σ hTσ V).proj J (bundleRenumbering σ J hTσ V k) = domainPoint σ hTσ V (V.proj J k) := rfl

theorem bundleUnrenumbering_bundleRenumbering (k : V.Total J) : bundleUnrenumbering σ J hTσ V (bundleRenumbering σ J hTσ V k) = k :=
  total_ext (unpoint_point σ hTσ V (V.proj J k)) (unpermutedForms_permutedForms σ (D := D) k.down.1.2)

theorem bundleRenumbering_bundleUnrenumbering (k : (permutedDomain σ hTσ V).Total J) :
    bundleRenumbering σ J hTσ V (bundleUnrenumbering σ J hTσ V k) = k :=
  total_ext (point_unpoint σ hTσ V ((permutedDomain σ hTσ V).proj J k)) (permutedForms_unpermutedForms σ (D := D) k.down.1.2)

/-! ## 2. The isomorphism of strong bundles -/

private theorem isScSmoothMap_unpoint :
    (permutedDomain σ hTσ V).polyfold.IsScSmoothMap V.polyfold (unpoint σ hTσ V) :=
  ((isLocalScDiffeo_domainPoint σ hTσ V).isScDiffeoOn_of_bijective (domainHomeo σ hTσ V).toEquiv fun _ => rfl).isScSmoothOn_inv

theorem isStrongBundleMap_bundleRenumbering :
    (V.bundle J).IsStrongBundleMap ((permutedDomain σ hTσ V).bundle J) (domainPoint σ hTσ V) (bundleRenumbering σ J hTσ V) :=
  isStrongBundleMap_of_fibreMaps V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J) (permutedDomain σ hTσ V).isScRetract
    ⟨0, (permutedDomain σ hTσ V).zero_mem_dom⟩ ((permutedDomain σ hTσ V).bundleBase J)
    (isLocalScDiffeo_domainPoint σ hTσ V).isScSmoothMap (p1BvFib_const (permutedForms σ D J)) fun _ => rfl

theorem isStrongBundleMap_bundleUnrenumbering :
    ((permutedDomain σ hTσ V).bundle J).IsStrongBundleMap (V.bundle J) (unpoint σ hTσ V) (bundleUnrenumbering σ J hTσ V) :=
  isStrongBundleMap_of_fibreMaps (permutedDomain σ hTσ V).isScRetract ⟨0, (permutedDomain σ hTσ V).zero_mem_dom⟩
    ((permutedDomain σ hTσ V).bundleBase J) V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J)
    (isScSmoothMap_unpoint σ hTσ V) (p1BvFib_const (unpermutedForms σ D J)) fun _ => rfl

/-- **The bundles `K̂ → O` for `D` and `D^σ` are isomorphic** as strong bundles. -/
theorem isStrongBundleIsoOn_bundleRenumbering :
    (V.bundle J).IsStrongBundleIsoOn ((permutedDomain σ hTσ V).bundle J) (isStrongBundleMap_bundleRenumbering σ J hTσ V) univ univ :=
  StrongBundle.isStrongBundleIsoOn_univ_of_inverse _ (isStrongBundleMap_bundleUnrenumbering σ J hTσ V)
    (isLocalScDiffeo_domainPoint σ hTσ V).isScSmoothMap (isScSmoothMap_unpoint σ hTσ V) (unpoint_point σ hTσ V) (point_unpoint σ hTσ V)
    (bundleUnrenumbering_bundleRenumbering σ J hTσ V) (bundleRenumbering_bundleUnrenumbering σ J hTσ V)

theorem oneSet_bundleRenumbering (k : V.Total J) (h : bundleRenumbering σ J hTσ V k ∈ ((permutedDomain σ hTσ V).bundle J).oneSet) :
    k ∈ (V.bundle J).oneSet := by
  have h1 := (isStrongBundleMap_bundleUnrenumbering σ J hTσ V).mapsTo_oneSet h
  rwa [bundleUnrenumbering_bundleRenumbering] at h1

/-! ## 3. The transitions of the lifted charts -/

variable {J}

/-- **The transitions on the fibres**: `ξ'^σ = ξ'`. -/
theorem trans_permutedTrans {A B : LiftedChart om m δ J} (a : A.unif.Trans B.unif) (v : A.data.rep.L a.src)
    (v' : (permutedChart σ A).data.rep.L (permutedTrans σ A B a).src) (h : v'.1.down = permutedForms σ A.D J 0 v.1.down) :
    (LiftedChart.trans (permutedTrans σ A B a) v').1.down = permutedForms σ B.D J 0 (LiftedChart.trans a v).1.down := by
  refine (LiftedChart.trans_val (permutedTrans σ A B a) v').trans ?_
  refine (congrArg (fun Φ => (GoodData.fibreMap (permutedChart σ A).hT (permutedChart σ B).hT (permutedChart σ A).short
    (permutedChart σ B).short Φ ((permutedChart σ A).fibreEquiv (permutedTrans σ A B a).src v')).1)
      (trIso_domainTrans σ (permutedChart σ A).hT (permutedChart σ B).hT a)).trans ?_
  exact fibreMap_permuted σ A.hT B.hT (permutedChart σ A).hT (permutedChart σ B).hT A.short B.short (LiftedChart.transIso a)
    (A.fibreEquiv a.src v) ((permutedChart σ A).fibreEquiv (permutedTrans σ A B a).src v') h

/-- **`(q, ξ) ↦ (q, ξ)` is compatible with the transitions** of the lifted charts. -/
theorem bundleRenumbering_trans {A B : LiftedChart om m δ J} (a : A.unif.Trans B.unif) (w : A.V.Total J) (hw : A.V.proj J w = a.src)
    (hw' : (permutedChart σ A).V.proj J (bundleRenumbering σ J (permutedChart σ A).hT A.V w) = (permutedTrans σ A B a).src) :
    bundleRenumbering σ J (permutedChart σ B).hT B.V (B.data.lift a.tgt (LiftedChart.trans a (A.data.fiber _ ⟨w, hw⟩))) =
      (permutedChart σ B).data.lift (permutedTrans σ A B a).tgt (LiftedChart.trans (permutedTrans σ A B a)
        ((permutedChart σ A).data.fiber _ ⟨bundleRenumbering σ J (permutedChart σ A).hT A.V w, hw'⟩)) :=
  total_ext rfl (trans_permutedTrans σ a (A.data.fiber _ ⟨w, hw⟩) _ rfl).symm

end GWMemoir.General
