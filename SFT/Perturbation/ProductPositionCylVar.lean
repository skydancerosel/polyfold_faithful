import SFT.Perturbation.ProductPositionCylVarDeriv
import SFT.Perturbation.ProductPositionCylInterface
import SFT.Perturbation.ProductPositionRestrValue
import SFT.Perturbation.FormsLocalPull

/-!
# Variations of a building along a trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9.3 and 12, §18.3.

* `Building.exists_extForm`: a form over a closed and open part of the domain which contains no nodal pair in part is, extended by `0`, a form along the building.
* `CylDatum.exists_form_val`: the values of the linearized operator over a trivial cylinder, extended by `0`, are a form `ε ∈ μ(α)`.
* **`ontoCylStatement`**: in a chart with a natural family of domains, at a building with all levels which is holomorphic on its trivial cylinders, all pairs of asymptotic constants and all sections of class `(3, δ₀)` over a trivial cylinder are variations which do not change the
  parts without trivial cylinders, and the derivative of the values of the section is the linearized operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Extension by `0` -/

section Ext

variable {X : NodedSurface} {W : EndSystem X} {U : Opens X.S} {hU : IsClosed (U : Set X.S)}

/-- The inverse of the inclusion of a part is a local isomorphism. -/
theorem exists_partInv (y₀ : (X.part U hU).S) : ∃ Θ : X.S → (X.part U hU).S, (∀ y, Θ (pval hU y) = y) ∧ ∀ y, IsLocalHolIso X (X.part U hU) Θ (pval hU y) ∧ tm X (X.part U hU) Θ (pval hU y) = ContinuousLinearMap.id ℝ E2 := by
  classical
  let Θ : X.S → (X.part U hU).S := fun x => if hx : x ∈ U then (⟨x, hx⟩ : U) else y₀
  have h1 : ∀ y, Θ (pval hU y) = y := fun y => dif_pos (show U from y).2
  have h2 : ∀ y, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ (pval hU y) (ContinuousLinearMap.id ℝ E2) := fun y => by
    obtain ⟨g, g1, g2⟩ := (isEmb_pval U hU).inv y
    have h3 : g =ᶠ[𝓝 (pval hU y)] Θ := by
      filter_upwards [U.isOpen.mem_nhds (pval_mem y)] with z hz
      obtain ⟨z, rfl⟩ := exists_pval (hU := hU) hz
      rw [g1, h1]
    have h4 := (g2.mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 := HasMFDerivAt.comp y h4 (hasMFDerivAt_pval y)
    have h6 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ pval hU) y (ContinuousLinearMap.id ℝ E2) := (hasMFDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall g1)
    have h7 := hasMFDerivAt_unique h5 h6
    exact (h4.congr_mfderiv ((ContinuousLinearMap.comp_id _).symm.trans h7)).congr_of_eventuallyEq h3.symm
  refine ⟨Θ, h1, fun y => ⟨⟨?_, U, U.isOpen.mem_nhds (pval_mem y), fun a ha b hb hab => ?_⟩, (h2 y).mfderiv⟩⟩
  · filter_upwards [U.isOpen.mem_nhds (pval_mem y)] with z hz
    obtain ⟨z, rfl⟩ := exists_pval (hU := hU) hz
    refine ⟨_, h2 z, fun v => ?_⟩
    rw [h1]; rfl
  · obtain ⟨a, rfl⟩ := exists_pval (hU := hU) ha
    obtain ⟨b, rfl⟩ := exists_pval (hU := hU) hb
    rw [h1, h1] at hab
    rw [hab]

/-- **A form over a saturated closed and open part, extended by `0`, is a form.** -/
theorem exists_extForm (hs : W.IsSaturated U) {J : Q → ℝ × E →L[ℝ] ℝ × E} {u : X.S → Q} {ℓ m : ℕ} {ξ : (X.part U hU).S → E2 →L[ℝ] ℝ × E} (h : ξ ∈ (W.restr U hU).along J (fun y => u (pval hU y)) ℓ m) :
    ∃ e ∈ W.along J u ℓ m, (∀ y, e (pval hU y) = ξ y) ∧ ∀ z ∉ U, e z = 0 := by
  have hap : ∀ y, EmbCompat.ext0 (X := X) (pval hU) ξ (pval hU y) = ξ y := fun y => EmbCompat.ext0_apply pval_injective ξ y
  have hoff : ∀ z ∉ U, EmbCompat.ext0 (X := X) (pval hU) ξ z = 0 := fun z hz => EmbCompat.ext0_off ξ (by rintro ⟨y, rfl⟩; exact hz (pval_mem y))
  refine ⟨_, mem_along_of_local h (fun y hy => ?_) (fun y => ?_), hap, hoff⟩
  · by_cases hyU : y ∈ U
    · obtain ⟨y, rfl⟩ := exists_pval (hU := hU) hyU
      rw [hap]; exact h.1.zero y ((pts_restr hs).2 hy)
    · exact hoff y hyU
  · by_cases hyU : y ∈ U
    · obtain ⟨y, rfl⟩ := exists_pval (hU := hU) hyU
      obtain ⟨Θ, t1, t2⟩ := exists_partInv y
      have hn : ∀ᶠ z in 𝓝 (pval hU y), z ∈ U := U.isOpen.mem_nhds (pval_mem y)
      refine Or.inr ⟨Θ, (t2 y).1, by rw [t1]; exact pts_restr hs, fun _ => by rw [t1]; rfl, hn.mono fun z hz _ => ?_, hn.mono fun z hz => ?_⟩
      · obtain ⟨z, rfl⟩ := exists_pval (hU := hU) hz
        rw [t1]
      · obtain ⟨z, rfl⟩ := exists_pval (hU := hU) hz
        rw [hap, (t2 z).2, t1]; rfl
    · exact Or.inl ((show ∀ᶠ z in 𝓝 y, z ∉ U from hU.isOpen_compl.mem_nhds hyU).mono hoff)

end Ext

variable [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ}

/-- **The values of the linearized operator over a trivial cylinder, extended by `0`, are a form along the building.** -/
theorem Building.CylDatum.exists_form_val {α : Building H 3 (δ.δ 0).δ} (d : Building.CylDatum α 𝒜) : ∃ ε : α.mu δ 0, (∀ y, hatV E Φ (α.data.u (pval d.closed y)) ∘L ε.1 (pval d.closed y) = d.val y) ∧ ∀ z ∉ d.U, ε.1 z = 0 := by
  letI := d.fin
  have hs := Building.isSaturated_cyl (δ := δ) d.triv d.comp
  obtain ⟨ξ, ⟨h1, h2⟩, -⟩ := existsUnique_form 𝒜 d.h le_rfl ((mapBundle 𝒜 d.h).ev_mem_forms (hℓ := le_rfl) ((d.D.fields 𝒜 d.h).crFull (isMatched_mapBundle 𝒜 d.h) (isZeroOrder_mapTerm 𝒜 d.h) le_rfl 0 d.q))
  obtain ⟨e, e1, e2, e3⟩ := exists_extForm (u := α.data.u) hs h1
  exact ⟨⟨e, e1⟩, fun y => (congrArg (fun T => hatV E Φ (α.data.u (pval d.closed y)) ∘L T) (e2 y)).trans (congrFun h2 y), e3⟩

/-! ## 2. The statement -/

/-- **Everything on the trivial cylinders is a variation with fixed pieces** (`OntoCylStatement`). -/
theorem ontoCylStatement [CompactSpace Q] : OntoCylStatement (δ := δ) 𝒜 := by
  intro I _ Y B hB N L R D β hβ S K ρ hnat' hfull hl h0 d
  let X : ChartData δ := D.chart S
  have hnat : ∀ c, IsNatural (X.𝓕.S.G c).𝔡 := hnat'.natural
  obtain ⟨F, hF⟩ := X.exists_isoCenter
  have hl' : ∀ m, (bld X.hB).IsLevel δ m := fun m => F.isLevel (hl m)
  have h0' : ∀ z, X.B.IsTrivialCyl z → (bld X.hB).crSection δ z = 0 := fun z hz => by
    have h1 := Building.act_crSection (d := δ) F
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 := Building.Iso.act_apply_φ F ⟨(bld X.hB).crSection δ, (bld X.hB).crSection_mem⟩ z v
    rw [h1] at h2
    refine h2.symm.trans ?_
    have h3 : (X.glued X.center X.center_mem).crSection δ (F.φ.φ z) = 0 := h0 _ ((Building.isTrivialCyl_iso F z).2 hz)
    exact congrArg (fun T : E2 →L[ℝ] ℝ × E => T (F.φ.D z v)) h3
  obtain ⟨ε, ε1, ε2⟩ := d.exists_form_val
  let ε₀ := (F.act 0).symm ε
  let x₀ : X.Srf.S := F.φ.symm.φ d.x₀
  have hx₀ : F.φ.φ x₀ = d.x₀ := F.φ.φ.apply_symm_apply d.x₀
  have ht : X.B.IsTrivialCyl x₀ := (Building.isTrivialCyl_iso F x₀).1 (hx₀ ▸ d.triv)
  obtain ⟨C⟩ := Perturbation.Change.nonempty X.center_mem (Building.Iso.refl (X.glued X.center X.center_mem))
  obtain ⟨w, hw⟩ := C.evF_scDeriv_of_form ht hnat (fun _ => rfl) K hl' h0' ε₀
  have h := ChartData.center_smooth_of_isLevel hl'
  have hcomp : ∀ y, y ∈ connectedComponent x₀ ↔ F.φ.φ y ∈ d.U := fun y => by
    have h1 : F.φ.φ y ∈ (d.U : Set _) ↔ F.φ.φ y ∈ connectedComponent (F.φ.φ x₀) := by rw [d.comp, hx₀]
    refine Iff.trans ?_ h1.symm
    rw [← SFT.preimage_connectedComponent F.φ x₀]; rfl
  refine ⟨C.varF ht hnat w, fun I' _ Y' C' hC ε' 𝔮 S' => scDeriv_varb_varF S 𝔮 S' C ht hnat h w, fun z => ε.1 z.1, fun z y hy hyz v => ?_, fun z y hyz => ?_, fun z hz => ?_⟩
  · have e1 : shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str X.center)).j y v = v := Perturbation.Change.chP_center y v
    have hyz' : F.φ.φ y = z.1 := (hF y).trans hyz
    have hyt : X.B.IsTrivialCyl y := (Building.isTrivialCyl_iso F y).1 (hyz' ▸ z.2)
    refine (congrArg _ e1).trans ?_
    by_cases hyU : y ∈ connectedComponent x₀
    · refine (hw y hyU hy v).trans ?_
      have hu : X.B.u y = (X.glued X.center X.center_mem).data.u z.1 := by
        rw [← hyz']; exact (F.rel.comm_u y fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))).symm
      have hD : F.φ.D y = MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y := by
        have h1 : (F.φ.φ : X.Srf.S → (X.glued X.center X.center_mem).dom.S) = ChartData.pr X.center := funext hF
        change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F.φ.φ y = _
        rw [h1]; rfl
      have he : ε₀.1 y v = ε.1 z.1 (F.φ.D y v) := by
        rw [← Building.Iso.act_apply_φ F ε₀ y v, ← hyz']
        exact congrArg (fun e : (X.glued X.center X.center_mem).mu δ 0 => e.1 (F.φ.φ y) (F.φ.D y v)) ((F.act 0).apply_symm_apply ε)
      rw [hu, he, hD]
    · refine (C.evF_scDeriv_off ht hnat K hl' h0' w hyU hyt hy v).trans ?_
      have h1 : ε.1 z.1 = 0 := ε2 _ fun h2 => hyU ((hcomp y).2 (hyz' ▸ h2))
      beta_reduce
      rw [h1, zero_apply, map_zero]
  · beta_reduce
    rw [← hyz]; exact ε1 y
  · beta_reduce
    rw [ε2 _ hz, ContinuousLinearMap.comp_zero]

end SFT
