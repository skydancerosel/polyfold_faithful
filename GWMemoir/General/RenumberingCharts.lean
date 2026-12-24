import GWMemoir.General.RenumberingForms

/-!
# The numbering of the marked points: the lifted charts

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 and Chapter 4.

## Main definitions and results

* **`crSectionEstimates_permuted`**: Propositions 4.7, 4.23 and 4.25 for the filled section of `D^σ`;
* `permutedChart`: **the lifted chart `A^σ`**, `estimates_permutedChart`: its estimates;
* `permutedPoint`: the map `O → O^σ`, `q ↦ q`; **`isLocalScDiffeo_permutedPoint`**, `bijective_permutedPoint`;
* `fam_permutedPoint`: `(α^σ)_q = (α_q)^σ`;
* `permutedMap_symm`, **`covers_permutedChart`**: the charts `A_i^σ` cover the space of stable maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m))

/-! ## 1. The estimates -/

section Abstract

variable {P F F' : ScBanach}

/-- The statements of Propositions 4.7, 4.23 and 4.25 for a map `f` near the points of `O ⊆ U`. -/
private def EstimatesOn (U O : Set (P 0)) (f : P 0 → F 0) (A H : Submodule ℝ (P 0)) : Prop :=
  Prop_4_7 U f ∧ ∀ (e : P 0) (he : e ∈ P.smooth), e ∈ O → ∃ N : Set (P 0), IsOpen N ∧ e ∈ N ∧ N ⊆ U ∧
    ∃ hf : IsScSmooth N f, FilledEstimates N f A H he hf

private theorem EstimatesOn.congr {U O : Set (P 0)} {f : P 0 → F 0} {A H : Submodule ℝ (P 0)} (h : EstimatesOn U O f A H)
    (eF : F = F') {f' : P 0 → F' 0} (hU : IsScDomain P U) (e : ∀ x ∈ U, f' x = scOperatorOfEq eF 0 (f x)) :
    EstimatesOn U O f' A H := by
  subst eF
  refine ⟨h.1.congr_space rfl hU e, fun p hp hpO => ?_⟩
  obtain ⟨N, h1, h2, h3, hf, h4⟩ := h.2 p hp hpO
  have hN : IsScDomain P N := by
    have := (isScDomain_univ P).inter_isOpen h1
    rwa [univ_inter] at this
  have hf' : IsScSmooth N f' := fun k => (hf k).congr hN fun x hx => (e x (h3 hx)).symm
  exact ⟨N, h1, h2, h3, hf', h4.congr_space rfl hN (fun x hx => e x (h3 hx)) hf'⟩

end Abstract

open GoodData

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {J : AlmostComplexStructure E Q} {o : NodeOrder α.dom} {β : ℝ → ℝ}
  {hβ : IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom}
  (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)

theorem forms_permuted : D.Fu J = (permutedData σ D).Fu J :=
  forms_renumbered (permutedMarked σ α.dom) (range_permutedMarked σ α.dom) (D.JJ J) D.centre

theorem permutedForms_eq (w : D.Fu J 0) : permutedForms σ D J 0 w = scOperatorOfEq (forms_permuted σ) 0 w := rfl

set_option maxHeartbeats 4000000 in
theorem fillOpen_permuted : (permutedData σ D).fillOpen J (permutedOrder σ o) hβ = (show Set ((permutedData σ D).ParSp 0) from D.fillOpen J o hβ) := by
  rfl

private theorem crSectionEstimates_iff {V : D.UniformizingDomain o hβ hT} (hU : D.IsShort J) :
    V.CRSectionEstimates hU ↔ EstimatesOn (P := D.ParSp) (D.fillOpen J o hβ ∩ V.W) V.dom (fill hβ hU)
      (parFst (α.dom.nodes → ℂ) D.family.𝔡.E D.Eu) (parSnd (α.dom.nodes → ℂ) D.family.𝔡.E D.Eu) :=
  ⟨fun h => ⟨h.regularizing, h.estimates⟩, fun h => ⟨h.1, h.2⟩⟩

theorem dom_permutedDomain (V : D.UniformizingDomain o hβ hT) :
    (permutedDomain σ hTσ V).dom = (show Set ((permutedData σ D).ParSp 0) from V.dom) := by
  ext p
  exact and_congr (mem_params_permuted σ D o hβ p) Iff.rfl

set_option maxHeartbeats 4000000 in
/-- **Propositions 4.7, 4.23 and 4.25** for the filled section of `D^σ`. -/
theorem crSectionEstimates_permuted {V : D.UniformizingDomain o hβ hT} (hU : D.IsShort J) (h : V.CRSectionEstimates hU) :
    (permutedDomain σ hTσ V).CRSectionEstimates (isShort_permuted σ D J hU) := by
  have hd : IsScDomain D.ParSp (D.fillOpen J o hβ ∩ V.W) := by
    have := (isScDomain_univ D.ParSp).inter_isOpen ((D.fillBase J o hβ).isOpen.inter V.isOpen)
    rwa [univ_inter] at this
  have h1 := ((crSectionEstimates_iff hU).1 h).congr (forms_permuted σ)
    (f' := fill (D := permutedData σ D) hβ (isShort_permuted σ D J hU)) hd
    fun x hx => fill_permuted σ hU (fillOpen_subset o hβ hx.1)
  refine (crSectionEstimates_iff (D := permutedData σ D) (isShort_permuted σ D J hU)).2 ?_
  rw [fillOpen_permuted, dom_permutedDomain]
  exact h1

/-! ## 2. The lifted charts -/

/-- **The lifted chart `A^σ`**: the good uniformizing family centred at `α^σ` with the same parameters. -/
def permutedChart (A : LiftedChart om m δ J) : LiftedChart om m δ J where
  α := permutedMap σ A.α
  D := permutedData σ A.D
  short := isShort_permuted σ A.D J A.short
  within := isWithinExpRadius_permuted σ A.D A.within
  o := permutedOrder σ A.o
  β := A.β
  hβ := A.hβ
  hT := torusConstituents_renumbered _ (range_permutedMarked σ A.α.dom) A.hT
  V := permutedDomain σ _ A.V

/-- **The estimates of Chapter 4 hold for `A^σ`.** -/
theorem estimates_permutedChart {A : LiftedChart om m δ J} (h : A.V.CRSectionEstimates A.short) :
    (permutedChart σ A).V.CRSectionEstimates (permutedChart σ A).short := crSectionEstimates_permuted σ _ A.short h

section Retract

variable {W : Type} {O O' : Set W} (e : O = O')

/-- The identity between equal sets of parameters. -/
private def castPoint (x : ULift.{1} O) : ULift.{1} O' := ⟨⟨x.down.1, e ▸ x.down.2⟩⟩

private theorem bijective_castPoint : Bijective (castPoint e) := by
  subst e; exact bijective_id

private theorem isLocalScDiffeo_castPoint {P : ScBanach} {C O O' : Set (P 0)} (e : O = O') (h : IsScRetract P C O) (h' : IsScRetract P C O')
    (x₀ : O) (x₀' : O') (hx : x₀.1 = x₀'.1) : (saUPolyR h x₀).IsLocalScDiffeo (saUPolyR h' x₀') (castPoint e) := by
  subst e
  obtain rfl := Subtype.ext hx
  exact Polyfold.MPolyfold.isLocalScDiffeo_id (P := saUPolyR h x₀)

end Retract

/-- **The map `O → O^σ`** of the sets of parameters: `q ↦ q`. -/
def permutedPoint (A : LiftedChart om m δ J) (x : A.V.Space) : (permutedChart σ A).V.Space :=
  castPoint (dom_permutedDomain σ (permutedChart σ A).hT A.V).symm x

theorem par_permutedPoint (A : LiftedChart om m δ J) (x : A.V.Space) :
    UniformizingDomain.par (permutedPoint σ A x) = permutedPar σ (UniformizingDomain.par x) := rfl

/-- The member of the family of `A^σ`. -/
theorem fam_permutedPoint (A : LiftedChart om m δ J) (x : A.V.Space) :
    fam (permutedChart σ A).hT (UniformizingDomain.par (permutedPoint σ A x)) =
      permutedMap σ (fam A.hT (UniformizingDomain.par x)) :=
  fam_permutedPar σ A.hT (permutedChart σ A).hT (UniformizingDomain.par x)

theorem bijective_permutedPoint (A : LiftedChart om m δ J) : Bijective (permutedPoint σ A) :=
  bijective_castPoint (dom_permutedDomain σ (permutedChart σ A).hT A.V).symm

set_option maxHeartbeats 2000000 in
/-- **It is an sc-diffeomorphism.** -/
theorem isLocalScDiffeo_permutedPoint (A : LiftedChart om m δ J) :
    A.V.polyfold.IsLocalScDiffeo (permutedChart σ A).V.polyfold (permutedPoint σ A) :=
  isLocalScDiffeo_castPoint (P := A.D.ParSp) (dom_permutedDomain σ (permutedChart σ A).hT A.V).symm A.V.isScRetract
    (permutedChart σ A).V.isScRetract _ _ rfl

/-! ## 3. The coverings -/

/-- The permutations act on the stable maps: `(α^{σ⁻¹})^σ = α`. -/
theorem permutedMap_symm {k : ℕ} {δ₀ : ℝ} (γ : StableMap om m k δ₀) : permutedMap σ (permutedMap σ.symm γ) = γ := by
  have key : ∀ (e : Fin m ↪ γ.dom.S) (h : range e = range γ.dom.marked), e = γ.dom.marked → renumberedMap γ e h = γ := by
    intro e h he; subst he; rfl
  refine key (permutedMarked σ (permutedMap σ.symm γ).dom)
    ((range_permutedMarked σ (permutedMap σ.symm γ).dom).trans (range_permutedMarked σ.symm γ.dom)) ?_
  ext i
  exact congrArg γ.dom.marked (σ.symm_apply_apply i)

/-- **The charts `A_i^σ` cover the space of stable maps.** -/
theorem covers_permutedChart {κ : Type} {A : κ → LiftedChart om m δ J}
    (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space), Nonempty (StableMap.Iso γ (fam (A i).hT (UniformizingDomain.par x)))) (γ : StableMap om m 3 (δ 0)) :
    ∃ (i : κ) (x : (permutedChart σ (A i)).V.Space), Nonempty (StableMap.Iso γ (fam (permutedChart σ (A i)).hT (UniformizingDomain.par x))) := by
  obtain ⟨i, x, ⟨f⟩⟩ := hcov (permutedMap σ.symm γ)
  refine ⟨i, permutedPoint σ (A i) x, ?_⟩
  rw [fam_permutedPoint]
  have h := permutedIso σ f
  rw [permutedMap_symm] at h
  exact ⟨h⟩

end GWMemoir.General
