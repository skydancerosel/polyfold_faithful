import SFT.Perturbation.EndBlindSame
import SFT.Perturbation.EndBlindIndependent
import SFT.Perturbation.EndBlindBuildings
import SFT.Building.EnoughSections
import SFT.Building.BundleTransitionFibres

/-!
# End-blind sections from forms at the centre of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1 and §18.3; HWZ, *Polyfold and Fredholm Theory*, Definition 13.2.9.

Let `X` be a chart whose centre has no interfaces, and `η` a form on the surface of the centre which is smooth and vanishes near the punctures and the nodal points.  With the strong bundle retraction `R(p, ξ) = (r(p), Γ(p, ξ))` of the
bundle `K → O` over the chart, `p ↦ Γ(p, η)` is an sc⁺-section.

* `RetractBundle.retSec`, **`RetractBundle.isScPlusSection_retSec`**: the section `p ↦ (p, Γ(p, η))` of a strong bundle retract, sc⁺ for smooth `η`.
* `offF X`, `dense_offF`: the forms which vanish near the punctures and the nodal points are dense.
* `FormData.offForm`, **`offForm_vanish`**, **`offForm_same`**: the form along `Ψ(p)`; it vanishes where `η` vanishes, and it is the same at two points of the chart which agree where `η` does not vanish.
* `eventually_hatRho_eq`: near the centre the projection of the forms at the nodes fixes `η`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor

/-! ## 0. The section `y ↦ Φ⁻¹(φ(y), R(φ(y), ê))` -/

namespace Polyfold

open StrongRetr

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **In a chart over the whole base the section `y ↦ Φ⁻¹(φ(y), R(φ(y), ê))` is an sc⁺-section** for a smooth point `ê` of the fibre (the proof of Lemma 5.3.3 of the book with the cut-off `1`). -/
theorem isScPlusSection_through {c : StrongBundleChart PX P} (hc : c ∈ B.atlas.charts) (hsrc : c.φ.source = univ) {η₁ : c.F 1} (hs : η₁ ∈ c.F.shift.smooth) :
    B.IsScPlusSection (StrongBundle.cutoffSection c (fun _ => (1 : ℝ)) fun z => (shiftFiber c.R (z, η₁)).2) ∧
      MapsTo (fun z => (z, (shiftFiber c.R (z, η₁)).2)) c.φ.model.O (strongShiftOne c.K) := by
  have hR := c.isRetraction
  set τ : c.φ.model.E 0 → c.F 1 := fun z => (shiftFiber c.R (z, η₁)).2 with hτdef
  have hOU : ∀ z ∈ c.φ.model.O, z ∈ c.U := fun z hz => (hR.baseRetraction c.relOpen).retract_subset (by rw [c.base_retract]; exact hz)
  have hshift : ∀ z ∈ c.φ.model.O, shiftFiber c.R (z, η₁) = (z, τ z) := fun z hz => by
    refine Prod.ext ?_ rfl
    change (c.R (z, c.F.toBase 1 η₁)).1 = z
    rw [hR.apply_fst (hOU z hz)]
    exact (hR.baseRetraction c.relOpen).apply_eq_self_of_mem_retract (by rw [c.base_retract]; exact hz)
  have hτ : IsScSmoothRetractMap c.φ.model.E c.φ.model.C c.φ.model.O (c.φ.model.E.prod c.F.shift) (c.φ.model.C ×ˢ univ) (strongShiftOne c.K) (fun z => (z, τ z)) := by
    refine ⟨fun z hz => ?_, fun R' hR' => ?_⟩
    · change (z, τ z) ∈ strongShiftOne c.K
      rw [← hshift z hz]
      have := (hR.toScRetractionOne c.relOpen).apply_mem_retract (show ((z, η₁) : (c.φ.model.E.prod c.F.shift) 0) ∈ c.U ×ˢ univ from ⟨hOU z hz, mem_univ _⟩)
      rw [hR.toScRetractionOne_retract c.relOpen] at this
      exact this
    · have hU' := R'.isScDomain
      have hRO : ∀ u ∈ R'.U, R' u ∈ c.φ.model.O := fun u hu => hR' ▸ R'.apply_mem_retract hu
      have hpair := R'.isScSmooth.scPair hU' (isScSmooth_const_of_mem_smooth hU' hs)
      have hcomp := IsScSmooth.comp hU' (c.relOpen.prod_univ c.F.shift).isScDomain hR.isScSmooth_one hpair fun u hu => ⟨hOU _ (hRO u hu), mem_univ _⟩
      exact hcomp.congr hU' fun u hu => hshift _ (hRO u hu)
  exact ⟨StrongBundle.isScPlusSection_cutoffSection hc (isScSmoothMap_real_const 1) (by rw [hsrc]; exact subset_univ _) hτ, hτ.mapsTo⟩

end Polyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

/-! ## 1. The hat retraction fixes forms which vanish near the necks -/

section Hat

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {W : EndSystem X}
  {I : Type} [Fintype I] (N : W.Necks I) {ι : Type} [Fintype ι] (e : F ≃L[ℝ] (ι → ℝ)) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **For small `a` the hat retraction `ρ_a` fixes a form which vanishes near the points with weights.** -/
theorem eventually_hatOp_eq {η : (W.cform hJ 2 le_rfl) 0} (h0 : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, (EndBundle.const W J₀ hJ).ev le_rfl 0 z η = 0) :
    ∀ᶠ a : I → ℂ in 𝓝 0, N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 η = η := by
  have h1 : ∀ q : I × Bool, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → (EndBundle.const W J₀ hJ).ev le_rfl 0 (X.polar (N.φ q) p) η = 0 := fun q => by
    obtain ⟨s, hs⟩ := (N.disk q).hol.exists_polar_mem (nhdsWithin_le_nhds (h0 _ (N.mem q)))
    exact ⟨s, fun p hp => (hs p hp).2⟩
  choose s hs using h1
  obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ q, s q ≤ S := ⟨∑ q, |s q|, fun q => (le_abs_self _).trans (Finset.single_le_sum (f := fun q => |s q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q))⟩
  have h2 : ∀ i, ∀ᶠ a : I → ℂ in 𝓝 0, a i ≠ 0 → 2 * S + 10 < glLength (a i) := fun i => ((continuous_apply i).tendsto (0 : I → ℂ)).eventually (eventually_lt_glLength _)
  have h3 : (0 : I → ℂ) ∈ polydisc I := fun i => by rw [Pi.zero_apply, norm_zero]; norm_num
  filter_upwards [eventually_all.2 h2, (isOpen_polydisc I).mem_nhds h3] with a ha ha'
  refine (N.fixed_iff hJ e hβ ha' η).2 fun i hi => ?_
  have hR := ha i hi
  have h10 := EndSystem.ten_lt ha' hi
  have zP : ∀ p : ℝ × ℝ, S ≤ p.1 → N.sideP hJ e i η p = 0 := fun p hp => by
    unfold Necks.sideP; rw [hs (i, true) p ((hS _).trans hp)]; simp
  have zN : ∀ p : ℝ × ℝ, S ≤ p.1 → N.sideN hJ e i η p = 0 := fun p hp => by
    unfold Necks.sideN; rw [hs (i, false) p ((hS _).trans hp)]; simp
  refine ⟨fun s t h => ⟨zP _ (by dsimp only; linarith), zN _ (by dsimp only; linarith)⟩, fun s t h0 h1 => ?_⟩
  by_cases c1 : s ≤ glLength (a i) / 2 - 1
  · have e1 : S ≤ glLength (a i) - s := by linarith
    rw [zN (_, _) e1, zP (glLength (a i) - s, glTwist (a i) - t) e1, hβ.one_of_le _ (by linarith : s - glLength (a i) / 2 ≤ -1), hβ.one_of_le _ (by linarith : s - glLength (a i) / 2 - 2 ≤ -1),
      hβ.zero_of_ge (by linarith : 1 ≤ glLength (a i) / 2 - s)]
    simp
  · have e1 : S ≤ s := by linarith
    rw [zP (s, t) e1, zN (s, t) e1]
    by_cases c2 : S ≤ glLength (a i) - s
    · rw [zN (_, _) c2, zP (_, _) c2]; simp
    · rw [hβ.zero_of_ge (by linarith : 1 ≤ s - glLength (a i) / 2 - 2)]; simp

end Hat

/-! ## 2. The sections `u ↦ (u, Γ(u, η))` -/

namespace RetractBundle

variable {E F : ScBanach} {C O : Set (E 0)} (D : RetractBundle E F C O)

theorem apply_mem_K (η : F 0) (u : O) : (u.1, D.fibMap u η) ∈ D.K := by
  have h2 : D.R (u.1, η) = (u.1, D.fibMap u η) := Prod.ext (D.fst_eq u.2 η) rfl
  exact h2 ▸ (D.image_eq ▸ mem_image_of_mem D.R ⟨D.mem_U u.2, mem_univ _⟩ : D.R (u.1, η) ∈ D.K)

/-- **The section `u ↦ (u, Γ(u, η))`.** -/
def retSec (η : F 0) (x : ULift.{1} O) : D.Total := ULift.up ⟨(x.down.1, D.fibMap x.down η), D.apply_mem_K η x.down⟩

/-- **For a smooth point `η` of the fibre the section `u ↦ (u, Γ(u, η))` is an sc⁺-section** (Lemma 5.3.3 of the book, in one chart). -/
theorem isScPlusSection_retSec (o₀ : O) {η : F 0} (hη : η ∈ F.smooth) : (D.bundle o₀).IsScPlusSection (D.retSec η) := by
  classical
  obtain ⟨η₁, hη₁⟩ := F.mem_smooth_iff.1 hη 1
  have hs : η₁ ∈ F.shift.smooth := by
    have h1 : η₁ ∈ F.smoothLvl 1 := by change F.toBase 1 η₁ ∈ F.smooth; rw [hη₁]; exact hη
    rw [← F.shift_smoothLvl 0] at h1
    exact h1
  have hsrc : (D.chart o₀).φ.source = univ := rfl
  have h1 := Polyfold.isScPlusSection_through (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) hsrc (η₁ := η₁) hs
  convert h1.1 using 1
  funext x
  have hx : x ∈ (D.chart o₀).φ.source := mem_univ x
  refine (D.chart o₀).toPartialEquiv.injOn (mem_univ _) (StrongBundle.cutoffSection_mem_source h1.2 hx) ?_
  rw [StrongBundle.apply_cutoffSection h1.2 hx]
  refine Prod.ext rfl ?_
  have h2 := D.isRetraction.toBase_shiftFiber_snd (p := (x.down.1, η₁)) (D.mem_U x.down.2)
  change (D.R (x.down.1, η)).2 = F.toBase 1 ((1 : ℝ) • (shiftFiber D.R (x.down.1, η₁)).2)
  rw [one_smul, h2, hη₁]

end RetractBundle

/-! ## 3. The forms `Γ(p, η)` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

variable (X) in
/-- **The smooth forms on the surface of the centre which vanish near the punctures and the nodal points.** -/
def offF : Submodule ℝ (X.Fm 0) := EndBundle.offForms (X.Wt.cxBundle (RN X.N)) 2 0 le_rfl

theorem offF_zero {η : X.Fm 0} (h : η ∈ X.offF) : ∀ x ∈ X.Wt.pts, ∀ᶠ z in 𝓝 x, evF 0 z η = 0 := EndBundle.IsOffForm.zero h

/-- They are smooth points of the space of forms. -/
theorem offF_smooth {η : X.Fm 0} (h : η ∈ X.offF) : η ∈ X.Fm.smooth := by
  refine (X.Fm.mem_smooth_iff).2 fun m => ?_
  refine ⟨((X.Wt.cxBundle (RN X.N)).formEquiv 2 le_rfl m).symm ⟨_, EndBundle.IsOffForm.mem_forms h 2 m⟩, EndBundle.ev_inj _ fun y => ?_⟩
  rw [EndBundle.ev_base, ← EndBundle.formEquiv_apply, LinearEquiv.apply_symm_apply]

theorem dense_offF : Dense (X.offF : Set (X.Fm 0)) := EndBundle.dense_offForms (EndBundle.isMatched_const _ _ _) (EndBundle.isZeroOrder_zero _) (EndBundle.isAsymptotic_const _ _ _) le_rfl 0

/-- Points with the same domain have the same gluing parameters. -/
theorem AgreesOff.hatPar_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) : hatPar q.1.1 = hatPar p.1.1 := funext fun i => by
  obtain ⟨i, hi⟩ := i
  induction i using Sym2.ind with | _ z z' => ?_
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 hi
  have h1 : glPar q.1.1 (Sym2.map (Sigma.mk c) (nodeOf x).1) = glPar p.1.1 (Sym2.map (Sigma.mk c) (nodeOf x).1) := congrFun (congrArg Prod.fst (congrFun h.famPar_eq c)) (nodeOf x)
  rw [nodeOf_eq] at h1
  exact h1

namespace FormData

variable (D : X.FormData)

/-- **The form `Γ(p, η)`.** -/
def offVec (η : X.Fm 0) (p : X.O) : X.Fm 0 := D.model.fibMap p η

theorem offVec_mem (η : X.Fm 0) (p : X.O) : D.offVec η p ∈ X.Fm.levelSub (D.model.fib p) 0 := by
  rw [ScBanach.levelSub_zero, RetractBundle.mem_fib]
  have h2 : D.model.R (p.1, η) = (p.1, D.offVec η p) := Prod.ext (D.model.fst_eq p.2 η) rfl
  have h3 : D.model.R (p.1, η) ∈ D.model.K := D.model.image_eq ▸ mem_image_of_mem D.model.R ⟨D.model.mem_U p.2, mem_univ _⟩
  rw [h2] at h3
  exact h3.2

/-- **The form along `Ψ(p)`.** -/
def offForm (η : X.Fm 0) (p : X.O) : (glued p.1 p.2).mu δ 0 := D.fibreEquiv₀ p (m := 0) (Nat.zero_le 1) ⟨D.offVec η p, D.offVec_mem η p⟩

theorem ev_offVec {η : X.Fm 0} {p : X.O} (h : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1.1) 0 η = η) {y : X.Srf.S} (hy : y ∉ X.Wt.pts) (hyk : y ∈ X.Nk.kept (hatPar p.1.1)) :
    evF 0 y (D.offVec η p) = (D.Pr (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) p.1.1 X.β y)).comp (evF 0 y η) := by
  have h1 : X.retr p.1 = p.1 := X.retr.apply_eq_self_of_mem_retract p.2
  have h2 : tgtRet X.hβ X.𝓕.𝔅 X.R X.hB p.1.1 = p.1.1 := tgt_eq p.2
  have h3 := isBundleBase_tgt (hB := X.hB) X.hβ X.R fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)
  change evF 0 y (bundleRet X.hβ h3 D.isCxProj.isProjFamily ((X.retr p.1).1, η)).2 = _
  rw [h1]
  refine (ev_bundleRet X.hβ h3 D.isCxProj.isProjFamily (tgtDom_of_mem p.2) η hy (by rwa [h2])).trans ?_
  rw [h2, h]
  have h4 := mem_dom_of_kept (mem_hatDom p.2) hy hyk
  have h5 := (glueMap_proj X.𝓕.𝔅 X.L (fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) X.hβ p.1.1 h4).trans (glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p.1) X.hβ p.1.1 h4).symm
  exact congrArg (fun w => (D.Pr w).comp (evF 0 y η)) (congrArg Prod.snd h5)

/-- **The values of the form along `Ψ(p)`**: `Pr(ũ) η` at the points with `s < R/2 + 1`. -/
theorem offForm_apply {η : X.Fm 0} {p : X.O} (h : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1.1) 0 η = η) {y : X.Srf.S} (hy : y ∈ X.Nk.mid (hatPar p.1.1)) (v : E2) :
    embC X.L.emb J.Jtilde ((glued p.1 p.2).data.u (pr p.1 y)) ((D.offForm η p).1 (pr p.1 y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1) y v)) =
      D.Pr (X.L.emb ((glued p.1 p.2).data.u (pr p.1 y))) (evF 0 y η (shiftJ X.Srf.j (MultiDisks.withK (X.str p.1)).j y v)) := by
  refine (D.fibreEquiv_apply p Building.isLevel_zero (Nat.zero_le 1) ⟨D.offVec η p, D.offVec_mem η p⟩ hy v).trans ?_
  by_cases hyp : y ∈ X.Wt.pts
  · have h0 : ∀ ξ : X.Fm 0, evF 0 y ξ = 0 := fun ξ => (EndBundle.ev_mem_forms _ ξ).1.zero y hyp
    rw [h0, h0]; simp
  · have hk := mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom p.2) hy
    dsimp only
    rw [D.ev_offVec h hyp hk]
    exact congrArg (fun w => D.Pr w _) (emb_glueQ (X.𝓕.agrees_parO p.1) (wAt_mem p.2 y hyp hk)).symm

/-- **The form vanishes at the points of `S`**, if `η` vanishes on `S`. -/
theorem offForm_vanish {η : X.Fm 0} {p : X.O} (h : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1.1) 0 η = η) {S : Set X.Srf.S} (hS : ∀ y ∈ S, evF 0 y η = 0) : VanishesOn S (D.offForm η p) := fun ζ hζ => by
  obtain ⟨(y : X.Srf.S), hy, rfl⟩ := ((neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) (mem_hatDom p.2) (D.good p.1 p.2).free (isBuilding p.2)).cover_mid (hatPar_mem (mem_hatDom p.2))).surj ζ
  have hyd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1) := by
    rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom p.2)]; exact Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom p.2)) hy
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p.1) hyd).2 v
  have h1 := D.offForm_apply h hy v
  rw [hS y (hζ y hyd rfl)] at h1
  exact embC_injective D.proper J.Jtilde _ (h1.trans (by simp))

/-- **The forms agree at two points with the same domain at which the maps agree off `S`**, if `η` vanishes on `S`. -/
theorem offForm_same {η : X.Fm 0} {p p' : X.O} (h : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1.1) 0 η = η) {S : Set X.Srf.S} (hS : ∀ y ∈ S, evF 0 y η = 0) (hp : AgreesOff S p p') :
    SameForm (D.offForm η p) (D.offForm η p') := fun e he ζ v => by
  have h' : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p'.1.1) 0 η = η := by rw [hp.hatPar_eq]; exact h
  obtain ⟨(y : X.Srf.S), hy, rfl⟩ := ((neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) (mem_hatDom p.2) (D.good p.1 p.2).free (isBuilding p.2)).cover_mid (hatPar_mem (mem_hatDom p.2))).surj ζ
  have hyd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1) := by
    rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom p.2)]; exact Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom p.2)) hy
  have hyd' : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p'.1.1) := hp.1 ▸ hyd
  have hy' : y ∈ X.Nk.mid (hatPar p'.1.1) := by rw [hp.hatPar_eq]; exact hy
  obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p.1) hyd).2 v
  have h1 := D.offForm_apply h hy v
  have h2 := D.offForm_apply h' hy' v
  have e1 : e.φ (pr p.1 y) = pr p'.1 y := he y hyd
  have e2 : e.D (pr p.1 y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1) y v) = MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p'.1.1) (X.𝓕.agrees_parO p'.1) y v := by
    refine (MultiDisks.mfderiv_comp_proj (X.𝓕.agrees_parO p.1) (f := e.φ) hyd (e.mdiff _) v).symm.trans ?_
    have h3 : (e.φ ∘ MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1)) =ᶠ[𝓝 y] MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p'.1.1) (X.𝓕.agrees_parO p'.1) :=
      Filter.mem_of_superset (MultiDisks.isOpen_dom.mem_nhds hyd) fun q hq => he q hq
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h3.mfderiv_eq
  change (D.offForm η p').1 (e.φ (pr p.1 y)) (e.D (pr p.1 y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1) y v)) = (D.offForm η p).1 (pr p.1 y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1) y v)
  rw [e2, e1]
  by_cases h0 : evF 0 y η = 0
  · rw [h0] at h1 h2
    have z1 := embC_injective D.proper J.Jtilde _ (h1.trans (by simp) : _ = embC X.L.emb J.Jtilde _ 0)
    have z2 := embC_injective D.proper J.Jtilde _ (h2.trans (by simp) : _ = embC X.L.emb J.Jtilde _ 0)
    exact z2.trans z1.symm
  -- the maps agree at `y`
  have h4 : (glued p'.1 p'.2).data.u (pr p'.1 y) = (glued p.1 p.2).data.u (pr p.1 y) := by
    obtain ⟨-, e', he', ha⟩ := hp
    have h5 : pr p.1 y ∉ (glued p.1 p.2).data.punct := fun hq => h0 ((EndBundle.ev_mem_forms _ η).1.zero y ((mem_pts_iff X.hB).2 (Or.inl
      (((isShape_withAngles X.𝓕.𝔅 p.1.1.2.2).proj_mem_glue_punct (X.𝓕.agrees_parO p.1) (admissible_withAngles (mem_glueDom p.2)) (X.𝓕.𝔅.free_subset_core _) hyd).1 hq))))
    have h6 := ha.comm_u _ h5 fun hq => h0 (hS y (hq y hyd rfl))
    rwa [he' y hyd] at h6
  have h7 : X.str p'.1 = X.str p.1 := funext fun c => congrArg (fun o : X.𝓕.T.Par => (X.𝓕.S.G c).𝔡.j (o c).1.2) hp.parO_eq
  rw [h4, h7] at h2
  exact embC_injective D.proper J.Jtilde _ (h2.trans h1.symm)

/-- The section in the total space, and its forms. -/
theorem toForms_retSec (η : X.Fm 0) (x : X.Space) (h : D.proj (D.model.retSec η x) = x) : D.toForms x ⟨D.model.retSec η x, h⟩ = D.offForm η x.down := rfl

end FormData

/-- Near the centre of a chart without interfaces `ρ_a` fixes the forms of `offF`. -/
theorem eventually_hatRho_eq (h0 : X.B.top = 0) {η : X.Fm 0} (hη : η ∈ X.offF) : ∀ᶠ p : X.Sp 0 in 𝓝 X.center, hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 η = η := by
  have h1 : Tendsto (fun p : X.Sp 0 => hatPar p.1) (𝓝 X.center) (𝓝 0) := tendsto_pi_nhds.2 fun i => by
    rcases nodes_cases X.hB i with ⟨z, -⟩ | ⟨e, rfl⟩
    · exact absurd (ifaceIdx X.hB z).2 (by omega)
    · simp only [hatPar_node]
      exact (((continuous_apply e).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).tendsto X.center : Tendsto (fun p : X.Sp 0 => p.1.2.1 e) _ _)
  exact h1.eventually (eventually_hatOp_eq mulI_mulI X.Nk (crdCx X.N) X.hβ (offF_zero hη))

end ChartData

end SFT
