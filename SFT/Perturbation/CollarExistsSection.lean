import SFT.Building.RetractBundle
import Polyfold.Chapter18.LinearizationSetLocal
import Polyfold.Chapter3.ParamPerturbation
import Polyfold.Chapter3.GlobalIFTCenter

/-!
# Sections of the bundle models in coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12 and 13; blueprint for the consistent perturbations, D1.4, step 4. For a bundle `K → O` given by a strong bundle retraction (`RetractBundle`):

* `RetractBundle.exists_coord`, `RetractBundle.isScPlusSectionOn_of_coord`: a section is an sc⁺-section on `U` if and only if its fibre part is given by an sc-smooth map from `U` to the shifted space `F¹`.
* **`RetractBundle.isScPlusSectionOn_sum`**: let `κ_b` be sc-smooth maps of the bases and `A_b(u) : F_b → F` families of fibre maps (`ScFibMap`); then `u ↦ ∑_b A_b(u) s_b(κ_b(u))` is an sc⁺-section for sc⁺-sections `s_b`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir

noncomputable section

namespace SFT

namespace RetractBundle

variable {E F : ScBanach} {C O : Set (E 0)} (D : RetractBundle E F C O) (o₀ : O)

/-- The points of `U ⊆ O` in the model space. -/
def pts (U : Set (ULift.{1} O)) : Set (E 0) := (fun x : ULift.{1} O => x.down.1) '' U

include D o₀ in
theorem isScRetract_pts {U : Set (ULift.{1} O)} (hU : IsOpen U) : IsScRetract E C (pts U) := (saURetractChart D.isScRetract o₀).isScRetract_image (fun _ _ => mem_univ _) hU

/-- **The coordinates of an sc⁺-section** form an sc-smooth map to `F¹`. -/
theorem exists_coord {s : ULift.{1} O → D.Total} {U : Set (ULift.{1} O)} (hs : (D.bundle o₀).IsScPlusSectionOn s U) :
    ∃ c : E 0 → F 1, IsScSmoothRetractMap E C (pts U) F.shift univ univ c ∧ ∀ x ∈ U, F.toBase 1 (c x.down.1) = (s x).down.1.2 := by
  obtain ⟨-, g, hg, hgs⟩ := hs
  have hU := hgs.isOpen
  have hO := D.isScRetract
  let c : E 0 → F 1 := fun u => invFun (F.toBase 1) (s ((saURetractChart hO o₀).symm u)).down.1.2
  have hsy : ∀ x : ULift.{1} O, (saURetractChart hO o₀).symm x.down.1 = x := fun x => (saURetractChart hO o₀).symm_apply_apply (x := x) (mem_univ _)
  refine ⟨c, ?_, fun x hx => ?_⟩
  · refine .of_locally (mapsTo_univ _ _) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    rw [inter_univ]
    have h1 := hgs.smooth (saURetractChart hO o₀) (oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) (g x)) ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _)) ((D.bundle o₀).isChart_oneChart (mem_singleton _) _)
      U hU (fun _ h => ⟨h, mem_univ _⟩) fun _ _ => mem_univ _
    refine (isScSmoothRetractMap_iff_exists (D.isScRetract_pts o₀ hU)).2 ⟨mapsTo_univ _ _, ?_⟩
    obtain ⟨R, hR⟩ := D.isScRetract_pts o₀ hU
    refine ⟨R, hR, ((h1.comp_isScSmooth R hR).snd R.isScDomain).congr R.isScDomain fun u hu => ?_⟩
    obtain ⟨y, hy, hyu⟩ : R u ∈ pts U := hR ▸ R.apply_mem_retract hu
    change invFun (F.toBase 1) ((D.bundle o₀).oneVal (g ((saURetractChart hO o₀).symm (R u)))).down.1.2 = c (R u)
    rw [← hyu]
    change _ = invFun (F.toBase 1) (s ((saURetractChart hO o₀).symm y.down.1)).down.1.2
    rw [hsy, hg y hy]
  · have h1 := (mem_oneSet o₀ (D := D)).1 ((D.bundle o₀).oneVal_mem (g x))
    rw [hg x hx] at h1
    change F.toBase 1 (invFun (F.toBase 1) (s ((saURetractChart hO o₀).symm x.down.1)).down.1.2) = _
    rw [hsy, invFun_eq h1]

/-- **An sc-smooth map to `F¹` gives an sc⁺-section.** -/
theorem isScPlusSectionOn_of_coord {s : ULift.{1} O → D.Total} {U : Set (ULift.{1} O)} (hU : IsOpen U) (hs : ∀ x ∈ U, D.proj (s x) = x) {c : E 0 → F 1} (hc : IsScSmoothRetractMap E C (pts U) F.shift univ univ c)
    (h : ∀ x ∈ U, F.toBase 1 (c x.down.1) = (s x).down.1.2) : (D.bundle o₀).IsScPlusSectionOn s U := by
  classical
  have hO := D.isScRetract
  have hm : ∀ x ∈ U, s x ∈ (D.bundle o₀).oneSet := fun x hx => (mem_oneSet o₀).2 ⟨_, h x hx⟩
  let g : ULift.{1} O → (D.bundle o₀).One := fun x => if h : s x ∈ (D.bundle o₀).oneSet then (D.bundle o₀).oneMk _ h else D.onePt o₀
  have hg : ∀ x ∈ U, (D.bundle o₀).oneVal (g x) = s x := fun x hx => by
    change (D.bundle o₀).oneVal (if h : s x ∈ (D.bundle o₀).oneSet then (D.bundle o₀).oneMk _ h else D.onePt o₀) = _
    rw [dif_pos (hm x hx)]; rfl
  refine ⟨hs, g, hg, p1bt4_ofCharts hU fun x hx => ?_⟩
  refine ⟨saURetractChart hO o₀, oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) (g x), U, (saUPolyR hO o₀).isChart_of_mem (mem_singleton _), (D.bundle o₀).isChart_oneChart (mem_singleton _) _,
    hU, hx, fun _ h => ⟨h, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have h1 : IsScSmoothRetractMap E C (pts U) (E.prod F.shift) (C ×ˢ univ) univ fun u => (u, c u) := by
    refine (isScSmoothRetractMap_iff_exists (D.isScRetract_pts o₀ hU)).2 ⟨mapsTo_univ _ _, ?_⟩
    obtain ⟨R, hR⟩ := D.isScRetract_pts o₀ hU
    exact ⟨R, hR, R.isScSmooth.scPair R.isScDomain (hc.comp_isScSmooth R hR)⟩
  have heq : ∀ y ∈ U, (y.down.1, c y.down.1) = oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) (g x) (g y) := fun y hy => by
    refine Prod.ext ?_ ?_
    · change _ = ((D.bundle o₀).oneVal (g y)).down.1.1
      rw [hg y hy]; exact (congrArg (fun z : ULift.{1} O => z.down.1) (hs y hy)).symm
    · change _ = invFun (F.toBase 1) ((D.bundle o₀).oneVal (g y)).down.1.2
      rw [hg y hy, ← h y hy, leftInverse_invFun (F.toBase_injective 1)]
  refine (h1.mono_target ?_).congr ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (congrArg (· ∈ _) (heq y hy)).mpr ((oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) (g x)).mapsTo_model _ (mem_univ _))
  · rintro _ ⟨y, hy, rfl⟩
    refine (heq y hy).trans ?_
    change _ = oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) (g x) (g ((saURetractChart hO o₀).symm (saURetractChart hO o₀ y)))
    rw [(saURetractChart hO o₀).symm_apply_apply (x := y) (mem_univ _)]

/-- **Sums of transported sections.** -/
theorem isScPlusSectionOn_sum {K : Type} [Fintype K] {E' F' : K → ScBanach} {C' O' : ∀ b, Set ((E' b) 0)} (D' : ∀ b, RetractBundle (E' b) (F' b) (C' b) (O' b)) (o₀' : ∀ b, O' b)
    {s' : ∀ b, ULift.{1} (O' b) → (D' b).Total} {U' : ∀ b, Set (ULift.{1} (O' b))} (hs' : ∀ b, ((D' b).bundle (o₀' b)).IsScPlusSectionOn (s' b) (U' b))
    {G : Set (E 0)} (hG : IsRelOpenInQuadrant E C G) {κ : ∀ b, E 0 → (E' b) 0} (hκ : ∀ b, IsScSmooth G (κ b)) {A : ∀ b, E 0 → (F' b) 0 →L[ℝ] F 0} (hA : ∀ b, ScFibMap G (A b))
    {U : Set (ULift.{1} O)} (hU : IsOpen U) (hUG : ∀ x ∈ U, x.down.1 ∈ G) (hO' : ∀ b, ∀ x ∈ U, κ b x.down.1 ∈ O' b) (hUU : ∀ b, ∀ x, ∀ hx : x ∈ U, ULift.up ⟨κ b x.down.1, hO' b x hx⟩ ∈ U' b)
    {s : ULift.{1} O → D.Total} (hs : ∀ x ∈ U, D.proj (s x) = x) (h : ∀ x, ∀ hx : x ∈ U, (s x).down.1.2 = ∑ b, A b x.down.1 (s' b (ULift.up ⟨κ b x.down.1, hO' b x hx⟩)).down.1.2) :
    (D.bundle o₀).IsScPlusSectionOn s U := by
  classical
  choose c hc hc' using fun b => (D' b).exists_coord (o₀' b) (hs' b)
  choose A₁ hA₁ hAA using fun b => (hA b).one
  have hr := D.isScRetract_pts o₀ hU
  have key : ∀ b, IsScSmoothRetractMap E C (pts U) F.shift univ univ fun u => A₁ b (u, c b (κ b u)) := fun b => by
    have h1 : IsScSmoothRetractMap E C (pts U) (E' b) (C' b) (pts (U' b)) (κ b) := by
      refine (hκ b).isScSmoothRetractMap_of_subset hG ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩; exact hUG x hx
      · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hUU b x hx, rfl⟩
    have h2 := (hc b).comp h1 ((D' b).isScRetract_pts (o₀' b) (hs' b).2.choose_spec.2.isOpen)
    refine (isScSmoothRetractMap_iff_exists hr).2 ⟨mapsTo_univ _ _, ?_⟩
    obtain ⟨R, hR⟩ := hr
    have h3 : IsScSmooth R.U (scPair (E := E) (F := E) (G := (F' b).shift) R fun u => c b (κ b (R u))) := R.isScSmooth.scPair R.isScDomain (h2.comp_isScSmooth R hR)
    refine ⟨R, hR, IsScSmooth.comp (E := E) (F := E.prod (F' b).shift) (G := F.shift) R.isScDomain (hG.prod_univ (F' b).shift).isScDomain (hA₁ b) h3 fun u hu => ⟨?_, mem_univ _⟩⟩
    obtain ⟨y, hy, hyu⟩ : R u ∈ pts U := hR ▸ R.apply_mem_retract hu
    exact hyu ▸ hUG y hy
  have hsum : IsScSmoothRetractMap E C (pts U) F.shift univ univ fun u => ∑ b, A₁ b (u, c b (κ b u)) := by
    refine (isScSmoothRetractMap_iff_exists hr).2 ⟨mapsTo_univ _ _, ?_⟩
    obtain ⟨R, hR⟩ := hr
    exact ⟨R, hR, IsScSmooth.finsetSum (F := F.shift) R.isScDomain Finset.univ fun b _ => (key b).comp_isScSmooth R hR⟩
  refine D.isScPlusSectionOn_of_coord o₀ hU hs hsum fun x hx => ?_
  rw [h x hx, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hAA b _ (hUG x hx)]
  exact congrArg (A b x.down.1) (hc' b _ (hUU b x hx))

end RetractBundle

end SFT
