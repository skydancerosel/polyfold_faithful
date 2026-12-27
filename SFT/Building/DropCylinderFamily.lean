import SFT.Building.DropCylinder
import GWMemoir.General.StabilizationLabels
import GWMemoir.General.StabilizationMapTheorem
import GWMemoir.General.StableCurvesTopology
import GWMemoir.General.GenusOneAbelian

/-!
# Removing trivial cylinders, 2: families of surfaces

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lecture 8 (additional marked points).

`α` is a connected noded surface with marked points, `A` a set of marked points which are forgotten (the additional points on the trivial cylinders), and `F` a family of surfaces `α_{(a, v)}` near `α`, with any discs.

* `three_le_of_components`: if every component of a connected surface is stable without the points of `A` or is a sphere with exactly two special points, and at least one is stable, then `2 g + m ≥ 3`,
  where `m` is the number of the marked points which are left. So the points on the other components are kept, and the condition needed below holds.
* `pointed α`: every marked point is its own label. `pointedSurf F κ o`: the surface `α_o` with these labels.
* `DropChart F A`: a universal family `F'` for the logarithmic profile, a map `μ` from the parameters of `F` to the parameters of `F'`, `C^∞` near `0` with `μ(0) = 0`, and maps `E_o` such that `F'_{μ(o)}` is the stabilization
  of `α_o` without the points of `A`; the maps `E_o` depend continuously on `o` off the nodal points.
* **`exists_dropChart`**: the chart exists for every family `F` and `2 g + m ≥ 3`.

The parameters of `F` are here the gluing constants (`GluingProfile.logarithmic`): the constant of a chain is the product of the constants, and it is a smooth function. For the parameter `r` of the exponential profile this does not hold at `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace SFT

open GWMemoir GWMemoir.General GWMemoir.General.MarkedSurface

/-! ## 1. The condition `2 g + m ≥ 3` -/

/-- **`2 g + m ≥ 3`.** Every component of the connected surface `X` is stable with the points of `P` and the nodal points, or it has at least two such points (a trivial cylinder without its additional points), and at least
one component is stable. -/
theorem three_le_of_components {X : NodalSurface 0} {P : Set X.S} (hP : P.Finite) (hPn : Disjoint P (nodalPts X))
    (h : ∀ x, ¬ IsUnstableWith X P x ∨ 2 ≤ ((P ∪ nodalPts X) ∩ connectedComponent x).ncard)
    {x₀ : X.S} (h0 : ¬ IsUnstableWith X P x₀) : 3 ≤ 2 * X.arithGenus + P.ncard := by
  classical
  have := hP.to_subtype
  let _ := Fintype.ofFinite P
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let z : Fin (Fintype.card P) → X.S := fun i => (e i).1
  have hz : Injective z := Subtype.val_injective.comp e.injective
  have hr : range z = P := (e.surjective.range_comp Subtype.val).trans Subtype.range_val
  have hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p := fun i p hp h1 => disjoint_left.1 hPn (e i).2 ⟨p, hp, h1⟩
  let X' : NodalSurface (Fintype.card P) := X.setMarked z hz hzn
  have hsp : X'.special = P ∪ nodalPts X := congrArg (· ∪ nodalPts X) hr
  have hst : ∀ x, ¬ IsUnstableWith X P x → 1 ≤ stabilityNumber X' x := fun x hx => by
    refine one_le_stabilityNumber fun h1 => hx ?_
    have h2 : IsUnstableWith X (range z) x := h1
    rwa [hr] at h2
  have hnn : ∀ x, 0 ≤ stabilityNumber X' x := fun x => by
    rcases h x with h1 | h1
    · exact zero_le_one.trans (hst x h1)
    · have h2 : 2 ≤ (X'.special ∩ connectedComponent x).ncard := by rw [hsp]; exact h1
      rw [stabilityNumber]; omega
  have : LocallyConnectedSpace X'.S := ChartedSpace.locallyConnectedSpace E2 X'.S
  let _ := Fintype.ofFinite (ConnectedComponents X'.S)
  have h1 := sum_stabilityNumber (X := X')
  have h2 : 1 ≤ stabilityNumber X' (Quotient.out (ConnectedComponents.mk x₀ : ConnectedComponents X'.S)) := by
    refine hst _ fun h3 => h0 ?_
    have h4 : connectedComponent (Quotient.out (ConnectedComponents.mk x₀ : ConnectedComponents X'.S) : X.S) = connectedComponent x₀ := p1so_out_comp (X := X') x₀
    have h5 : IsUnstableOn X P (connectedComponent (Quotient.out (ConnectedComponents.mk x₀ : ConnectedComponents X'.S) : X.S)) := h3
    rw [h4] at h5; exact h5
  have h3 := Finset.single_le_sum (f := fun C : ConnectedComponents X'.S => stabilityNumber X' (Quotient.out C)) (fun C _ => hnn _) (Finset.mem_univ (ConnectedComponents.mk x₀ : ConnectedComponents X'.S))
  have h4 : X'.arithGenus = X.arithGenus := rfl
  have h5 : P.ncard = Fintype.card P := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h6 := h2.trans (h3.trans_eq h1)
  rw [h4] at h6
  rw [h5]
  linarith

/-! ## 2. Every marked point as its own label -/

/-- **The surface with every marked point as its own label.** -/
def pointed {L : Type} (α : MarkedSurface L) : MarkedSurface α.marks := α.relabel fun z => {z.1}

variable {L : Type} {α : MarkedSurface L}

theorem marks_pointed : (pointed α).marks = α.marks := by
  ext x
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨⟨x, h⟩, rfl⟩⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 h
  exact (mem_singleton_iff.1 hz : x = z.1) ▸ z.2

theorem aut_pointed_le : (pointed α).Aut ≤ α.Aut := fun g hg => by
  intro l
  have h1 : ∀ x ∈ α.P l, g.φ x = x := fun x hx =>
    singleton_injective (image_singleton.symm.trans (hg ⟨x, mem_iUnion.2 ⟨l, hx⟩⟩))
  refine Subset.antisymm ?_ fun x hx => ⟨x, hx, h1 x hx⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h1 x hx).symm ▸ hx

theorem admissible_pointed (hα : α.Admissible) : (pointed α).Admissible where
  finite := (congrArg Set.Finite marks_pointed).mpr hα.finite
  disjoint _ _ hz := disjoint_singleton.2 fun h => hz (Subtype.ext h)
  off_nodes := (congrArg (fun M : Set α.X.S => Disjoint M (nodalPts α.X)) marks_pointed).mpr hα.off_nodes

theorem isStable_pointed (hα : α.IsStable) : (pointed α).IsStable := by
  have : Finite α.Aut := hα
  exact (Finite.of_injective (relabelAut aut_pointed_le) (Subgroup.inclusion_injective aut_pointed_le) : Finite (pointed α).Aut)

/-- The family with the marked points as labels. -/
def pointedFamily (F : LocalFamily α) : LocalFamily (pointed α) := F.relabel aut_pointed_le marks_pointed

/-- **The surface `α_{(a, v)}` with every marked point as its own label.** -/
def pointedSurf (F : LocalFamily α) (κ : GluingProfile) (o : F.O) : MarkedSurface α.marks :=
  (pointed α).glue F.𝒟 (F.c κ o) (F.𝔡.j o.1.2) (F.agreesOn o)

/-- The labels of the points of `A`. -/
def dropLabels (α : MarkedSurface L) (A : Set α.X.S) : Set α.marks := {z | z.1 ∈ A}

theorem marks_eraseSet_pointed (A : Set α.X.S) : ((pointed α).eraseSet (dropLabels α A)).marks = α.marks \ A := by
  ext x
  constructor
  · intro h
    obtain ⟨z, hz⟩ := mem_iUnion.1 h
    obtain ⟨h1, h2⟩ := mem_eraseSet.1 hz
    obtain rfl : x = z.1 := mem_singleton_iff.1 h2
    exact ⟨z.2, h1⟩
  · exact fun h => mem_iUnion.2 ⟨⟨x, h.1⟩, mem_eraseSet.2 ⟨h.2, rfl⟩⟩

/-! ## 3. The chart -/

/-- **A chart for the surfaces without the points of `A`.** `F'` is a universal family for the logarithmic profile, `μ` a map from the parameters `o = (a, v)` of `F`, `a` the gluing constants, to the parameters
of `F'`, `C^∞` near `0` with `μ(0) = 0`, and `F'_{μ(o)}` is, with the inclusion `E_o`, the stabilization of `α_o` without the points of `A`. The surfaces `α_o` are glued with the profile `κ`; the family `F'` belongs to
the logarithmic profile in all cases, so `μ` has as values the gluing constants of the surfaces without the trivial cylinders. -/
structure DropChart (κ : GluingProfile) (F : LocalFamily α) (A : Set α.X.S) where
  γ : MarkedSurface α.marks
  F' : LocalFamily γ
  universal : IsUniversalFamily .logarithmic F'
  μ : F.O → F'.O
  E : ∀ o, F'.𝒟.Glued (F'.c .logarithmic (μ o)) → F.𝒟.Glued (F.c κ o)
  zero : μ 0 = 0
  smooth : ∀ᶠ o in 𝓝 (0 : F.O), ContinuousAt μ o ∧ ∃ f : F.Param → F'.Param, ContDiffAt ℝ ∞ f o.1 ∧ ∀ᶠ o' in 𝓝 o, (μ o').1 = f o'.1
  stab : ∀ᶠ o in 𝓝 (0 : F.O), StabilizesTo ((pointedSurf F κ o).eraseSet (dropLabels α A)) (F'.surf .logarithmic (μ o)) (E o)
  cont : ∀ᶠ o in 𝓝 (0 : F.O), StabContinuousAt F.𝒟 (F.c κ) F' μ E o

/-- **Existence of the chart**, for every family `F`, with any discs and deformations, if `2 g + m ≥ 3` for the number `m` of the points which are left. -/
theorem exists_dropChart (hα : α.Admissible) (hst : α.IsStable) (F : LocalFamily α) (A : Set α.X.S)
    (h3 : 3 ≤ 2 * α.X.arithGenus + (α.marks \ A).ncard) : Nonempty (DropChart .logarithmic F A) := by
  have hα₁ := admissible_pointed hα
  let F₀ : LocalFamily (pointed α) := pointedFamily F
  obtain ⟨F₁, hF₁⟩ := hasUniversalFamilies α.marks .logarithmic (pointed α) hα₁ (isStable_pointed hst)
  have hsh : IsShort twoScale (F₀.c .logarithmic 0) := fun x => by
    have h1 : F₀.c .logarithmic 0 = 0 := GluingProfile.par_zero _
    rw [h1]
    change _ * ‖(0 : ℂ)‖ < 1
    simp
  obtain ⟨μ₀, f₀, r1, -, r2⟩ := exists_familyTransition (F := F₀) hα₁ hF₁.universal hsh ((F₀.isoZero .logarithmic).symm.trans (F₁.isoZero .logarithmic))
  obtain ⟨γ, F', hF', μ, E, hμ0, hμ⟩ := stabilizationInFamilies (hasUniversalFamilies α.marks .logarithmic) (pointed α) (dropLabels α A) hα₁ (isStable_pointed hst)
    (fun z _ => ⟨z.1, rfl⟩) (by rw [marks_eraseSet_pointed]; exact h3) F₁ hF₁
  -- the inverse isomorphisms
  have hne₀ : ∀ o, Nonempty (F₀.𝒟.Glued (F₀.c .logarithmic o)) := fun o => ⟨F₀.𝒟.proj _ (F₀.𝒟.plumb (F₀.c .logarithmic o)).nonempty_dom.some⟩
  let g₀ : ∀ o, F₁.𝒟.Glued (F₁.c .logarithmic (μ₀ o)) → F₀.𝒟.Glued (F₀.c .logarithmic o) := fun o => invFun (f₀ o)
  have hg₀ : ∀ o, IsTransition .logarithmic F₀ F₁ μ₀ f₀ o → ∀ ζ, g₀ o (f₀ o ζ) = ζ := fun o h => by
    obtain ⟨φ, hφ⟩ := h.iso
    exact leftInverse_invFun fun ζ ζ' e => φ.φ.injective ((hφ ζ).trans (e.trans (hφ ζ').symm))
  have c0 : ContinuousAt μ₀ 0 := r2.self_of_nhds.continuousAt
  have c0' : Tendsto μ₀ (𝓝 0) (𝓝 0) := by rw [ContinuousAt, r1] at c0; exact c0
  have key := r2.and ((c0'.eventually hμ).and (_root_.eventually_eventually_nhds.2 r2))
  refine ⟨⟨γ, F', hF', fun o => μ (μ₀ o), fun o ζ => g₀ o (E (μ₀ o) ζ), (congrArg μ r1).trans hμ0, ?_, ?_, ?_⟩⟩
  · filter_upwards [key] with o ho
    obtain ⟨a0, a1, -⟩ := ho
    refine ⟨ContinuousAt.comp (g := μ) a1.1 a0.continuousAt, ?_⟩
    obtain ⟨m₀, x0, y0⟩ := a0.smooth
    obtain ⟨m₁, x1, y1⟩ := a1.2.1
    have z0 : (μ₀ o).1 = m₀ o.1 := y0.self_of_nhds
    refine ⟨fun x => m₁ (m₀ x), ContDiffAt.comp o.1 (g := m₁) (by rw [← z0]; exact x1) x0, ?_⟩
    filter_upwards [y0, a0.continuousAt.eventually y1] with o' u0 u1
    exact u1.trans (congrArg m₁ u0)
  · filter_upwards [key] with o ho
    obtain ⟨a0, a1, -⟩ := ho
    obtain ⟨φ, hφ⟩ := a0.iso
    have h1 := a1.2.2.1.iso_left (φ.symm.eraseSet (dropLabels α A))
    have b0 : ∀ ξ, g₀ o ξ = φ.symm.φ ξ := fun ξ => by
      have h7 : f₀ o (φ.symm.φ ξ) = ξ := (hφ _).symm.trans (φ.apply_symm_apply ξ)
      exact (congrArg (g₀ _) h7.symm).trans (hg₀ _ a0 _)
    have e1 : (φ.symm.eraseSet (dropLabels α A)).φ ∘ E (μ₀ o) = fun ζ => g₀ o (E (μ₀ o) ζ) := funext fun ζ => (b0 _).symm
    exact e1 ▸ h1
  · filter_upwards [key] with o ho
    obtain ⟨a0, a1, a3⟩ := ho
    have b1 := a1.2.2.2.pullback (lam := μ₀) a0.continuousAt
    exact b1.comp_left (a0.coreContinuousAt_inv (g := g₀) (a3.mono hg₀)) fun ζ hζ => a0.isNode_inv (hg₀ _ a0) hζ

/-! ## 4. The parameters of the exponential profile -/

/-- **The gluing constants** `(a', v)`, `a' = e^{-2π(R + iϑ)}`, of the surface with the parameters `(a, v)` for the exponential profile. -/
def dropConstPar (F : LocalFamily α) (o : F.O) : F.toGluingData.family.O :=
  ⟨(fun e => gluingConst (o.1.1 e), o.1.2), fun e => norm_gluingConst_lt_half ((F.subset o.2).1 e), (F.subset o.2).2⟩

theorem contDiff_constPar (F : LocalFamily α) : ContDiff ℝ ∞ fun p : F.Param => ((fun e => gluingConst (p.1 e), p.2) : F.Param) :=
  (contDiff_pi.2 fun e => contDiff_gluingConst.comp ((contDiff_apply ℝ ℂ e).comp contDiff_fst)).prodMk contDiff_snd

theorem continuous_constPar (F : LocalFamily α) : Continuous (dropConstPar F) :=
  ((contDiff_constPar F).continuous.comp continuous_subtype_val).subtype_mk _

theorem constPar_zero (F : LocalFamily α) : dropConstPar F 0 = 0 :=
  Subtype.ext (Prod.ext (funext fun _ => gluingConst_zero) rfl)

/-- The surface is the same. -/
theorem pointedSurf_constPar (F : LocalFamily α) (o : F.O) : pointedSurf F.toGluingData.family .logarithmic (dropConstPar F o) = pointedSurf F .exponential o := rfl

/-- **The chart in the parameters of the exponential profile.** The gluing constants of the surfaces without the trivial cylinders are `C^∞` functions of the parameters `(a, v)` of the family `F`, up to `a = 0`. -/
def DropChart.exponential {F : LocalFamily α} {A : Set α.X.S} (C : DropChart .logarithmic F.toGluingData.family A) : DropChart .exponential F A :=
  have h0 : Tendsto (dropConstPar F) (𝓝 0) (𝓝 0) := by
    have h := (continuous_constPar F).tendsto 0
    rwa [constPar_zero] at h
  { γ := C.γ
    F' := C.F'
    universal := C.universal
    μ := fun o => C.μ (dropConstPar F o)
    E := fun o => C.E (dropConstPar F o)
    zero := (congrArg C.μ (constPar_zero F)).trans C.zero
    smooth := (h0.eventually C.smooth).mono fun o h => by
      obtain ⟨h1, f, h2, h3⟩ := h
      exact ⟨ContinuousAt.comp (g := C.μ) h1 (continuous_constPar F).continuousAt, fun p => f (fun e => gluingConst (p.1 e), p.2),
        ContDiffAt.comp o.1 (g := f) h2 (contDiff_constPar F).contDiffAt, (continuous_constPar F).continuousAt.eventually h3⟩
    stab := (h0.eventually C.stab).mono fun o h => h
    cont := (h0.eventually C.cont).mono fun o h => h.pullback (lam := dropConstPar F) (continuous_constPar F).continuousAt }

/-- **Existence of the chart for the exponential profile.** -/
theorem exists_dropChart_exponential (hα : α.Admissible) (hst : α.IsStable) (F : LocalFamily α) (A : Set α.X.S)
    (h3 : 3 ≤ 2 * α.X.arithGenus + (α.marks \ A).ncard) : Nonempty (DropChart .exponential F A) :=
  (exists_dropChart hα hst F.toGluingData.family A h3).map DropChart.exponential

end SFT
