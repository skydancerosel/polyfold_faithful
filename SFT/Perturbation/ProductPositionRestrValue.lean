import SFT.Perturbation.ProductPositionRestrDeriv
import SFT.Perturbation.ProductPositionCylInterface

/-!
# The values of the forms on the trivial cylinders, in a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

`K` is a chart of the bundle at the building `Ψ(p₀)` at the centre; `[y]` is the point of a glued domain given by the point `y`.

* `ChartData.mem_pts_center`: the points with weights at the centre are the ones of `B`.
* `ChartData.FormData.evF_eq_zero`: if the form of `ξ` vanishes at a point `[y]` of a trivial cylinder, and `r = 0`, then `ξ` vanishes at `y`.
* **`ChartData.exists_cylEval`**: for the points `z` of the trivial cylinders of `Ψ(p₀)` there are bounded linear maps `Λ_z` on the forms before gluing such that `Λ_z ξ` is the value of the form of `ξ` at `z` for `ξ` over the centre; `Λ_z ξ = 0` for all `ξ` over the points with `r = 0` whose form
  vanishes on the trivial cylinders; and `Λ_z` carries the derivative of the section along a variation with `CylValue K v e` to `e(z)`.
* **`ChartData.CRData.exists_cylValue`**: the derivative of the section along every variation is on the trivial cylinders the value of a form over the centre, if the centre is holomorphic there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- Isomorphisms carry the points with weights to each other. -/
theorem Building.Iso.mem_pts_ends {α β : Building H 3 (δ.δ 0).δ} (f : α.Iso β) (x : α.dom.S) : f.φ.φ x ∈ (β.ends δ).pts ↔ x ∈ (α.ends δ).pts := by
  rw [Building.mem_pts_ends, Building.mem_pts_ends]
  refine or_congr ?_ (Set.ext_iff.1 f.φ.preimage_nodalPts x)
  have h1 := f.rel.punct
  rw [BuildingData.punct_pull] at h1
  exact Set.ext_iff.1 h1 x

namespace ChartData

variable {X : ChartData δ}

/-- The points with weights at the centre are the ones of `B`. -/
theorem mem_pts_center (y : (NodedSurface.sigma X.Y).S) : pr X.center y ∈ ((X.glued X.center X.center_mem).ends δ).pts ↔ y ∈ (endSystem δ X.hB).pts := by
  obtain ⟨f, hf⟩ := X.exists_isoCenter
  rw [← hf y]
  exact f.mem_pts_ends y

/-- The trivial cylinders at the centre are the ones of `B`. -/
theorem cyl_center (y : (NodedSurface.sigma X.Y).S) : (X.glued X.center X.center_mem).data.IsTrivialCyl (pr X.center y) ↔ X.B.IsTrivialCyl y := by
  obtain ⟨f, hf⟩ := X.exists_isoCenter
  rw [← hf y]
  exact Building.isTrivialCyl_iso f y

theorem center_r (m : Fin X.B.top) : X.center.1.1 m = 0 := by
  rw [← X.var_zero]; exact X.var_r 0 m

/-- The fibre coordinates at a point are onto. -/
theorem FormData.shiftJ_surjective (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (y : (NodedSurface.sigma X.Y).S) : Surjective (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y) :=
  LinearMap.surjective_of_injective (f := (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y).toLinearMap) ((K.good p hp).inj y)

/-- **If the form of `ξ` vanishes at a point `[y]` of a trivial cylinder, then `ξ` vanishes at `y`**, for `r = 0`. -/
theorem FormData.evF_eq_zero (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) (ξ : X.Fm.levelSub (K.model.fib ⟨p, hp⟩) 0)
    (h : (K.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ).1 (pr p y) = 0) : evF 0 y ξ.1 = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := K.shiftJ_surjective hp y w
  refine (K.fibreEquiv_apply ⟨p, hp⟩ Building.isLevel_zero (Nat.zero_le 1) ξ (cyl_mem_mid hp hr ht) v).symm.trans ?_
  refine (congrArg (fun L : E2 →L[ℝ] ℝ × E => embC X.L.emb J.Jtilde ((glued p hp).data.u (pr p y)) (L (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v))) h).trans ?_
  exact map_zero _

/-- The section vanishes on the trivial cylinders before gluing, if the centre is holomorphic there. -/
theorem CRData.evF_center (K : X.CRData) (h : ∀ z, (X.glued X.center X.center_mem).data.IsTrivialCyl z → (X.glued X.center X.center_mem).crSection δ z = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) :
    evF 0 y (K.s X.center) = 0 :=
  K.toFormData.evF_eq_zero X.center_mem X.center_r ht ⟨K.s X.center, K.mem_fib ⟨X.center, X.center_mem⟩⟩ ((congrFun (K.cr ⟨X.center, X.center_mem⟩) _).trans (h _ ((cyl_center y).2 ht)))

/-- **The derivative of the section is on the trivial cylinders the value of a form over the centre**, for every variation. -/
theorem CRData.exists_cylValue (K : X.CRData) (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (h : ∀ z, (X.glued X.center X.center_mem).data.IsTrivialCyl z → (X.glued X.center X.center_mem).crSection δ z = 0) (v : X.Var 0) :
    ∃ e₁ : (X.glued X.center X.center_mem).mu δ 0, CylValue K v fun z => e₁.1 z.1 := by
  obtain ⟨η, h1, h2⟩ := K.exists_form_deriv hs (fun y _ ht => K.evF_center h ht) v
  refine ⟨K.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ⟨η, h1⟩, ?_⟩
  rintro ⟨z, hz⟩ y hy hyz w
  subst hyz
  have ht : X.B.IsTrivialCyl y := (cyl_center y).1 hz
  rw [← h2 y hy ht]
  exact (K.fibreEquiv_apply ⟨X.center, X.center_mem⟩ Building.isLevel_zero (Nat.zero_le 1) ⟨η, h1⟩ (cyl_mem_mid X.center_mem X.center_r ht) w).symm

/-- **The values at the points of the trivial cylinders**, as bounded linear maps on the forms before gluing. -/
theorem exists_cylEval (hX : IsProperEmbedding E X.L.emb) {ι : Type} [Fintype ι] (Φ : Q → ι → ℝ) :
    ∃ Λ : Building.CylPt (X.glued X.center X.center_mem) → X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ),
      (∀ (K : X.FormData) (p : X.Sp 0) (hp : p ∈ X.O), (∀ m, p.1.1 m = 0) → (∀ y, X.B.IsTrivialCyl y → (X.glued p hp).data.IsTrivialCyl (pr p y)) → ∀ ξ : X.Fm.levelSub (K.model.fib ⟨p, hp⟩) 0,
        (∀ z, (X.glued p hp).data.IsTrivialCyl z → (K.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ).1 z = 0) → ∀ z, Λ z ξ.1 = 0) ∧
      (∀ (K : X.FormData) (ξ : X.Fm.levelSub (K.model.fib ⟨X.center, X.center_mem⟩) 0) z, Λ z ξ.1 = hatV E Φ ((X.glued X.center X.center_mem).data.u z.1) ∘L (K.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ξ).1 z.1) ∧
      ∀ (K : X.CRData) (v : X.Var 0) (e : Building.CylPt (X.glued X.center X.center_mem) → E2 →L[ℝ] ℝ × E), CylValue K v e → ∀ z,
        (z.1 ∉ ((X.glued X.center X.center_mem).ends δ).pts → Λ z (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) = hatV E Φ ((X.glued X.center X.center_mem).data.u z.1) ∘L e z) ∧
        (z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts → Λ z (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) = 0) := by
  classical
  have key : ∀ z : Building.CylPt (X.glued X.center X.center_mem), ∃ Λ : X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ), (z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts → Λ = 0) ∧
      (z.1 ∉ ((X.glued X.center X.center_mem).ends δ).pts → ∃ y, pr X.center y = z.1 ∧ X.B.IsTrivialCyl y ∧ y ∉ (endSystem δ X.hB).pts ∧ ∀ (ξ : X.Fm 0) (e : E2 →L[ℝ] ℝ × E),
        (∀ w, evF 0 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str X.center)).j y w) = embC X.L.emb J.Jtilde ((X.glued X.center X.center_mem).data.u z.1) (e (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y w))) →
          Λ ξ = hatV E Φ ((X.glued X.center X.center_mem).data.u z.1) ∘L e) := fun z => by
    by_cases hz : z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts
    · exact ⟨0, fun _ => rfl, fun h => absurd hz h⟩
    · obtain ⟨y, hy, hyz⟩ := exists_pr X.center z.1
      obtain ⟨Λ, hΛ⟩ := exists_eval hX Φ X.center hy ((X.glued X.center X.center_mem).data.u z.1)
      exact ⟨Λ, fun h => absurd h hz, fun _ => ⟨y, hyz, (cyl_center y).1 (Eq.mpr (congrArg _ hyz) z.2), fun h => hz (Eq.mp (congrArg (· ∈ ((X.glued X.center X.center_mem).ends δ).pts) hyz) ((mem_pts_center y).2 h)), hΛ⟩⟩
  choose Λ h0 h1 using key
  refine ⟨Λ, fun K p hp hr hcyl ξ hξ z => ?_, fun K ξ z => ?_, fun K v e he z => ⟨fun hz => ?_, fun hz => by rw [h0 z hz]; rfl⟩⟩
  · by_cases hz : z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts
    · rw [h0 z hz]; rfl
    · obtain ⟨y, hyz, ht, -, h2⟩ := h1 z hz
      refine (h2 ξ.1 0 fun w => ?_).trans (ContinuousLinearMap.comp_zero _)
      rw [K.evF_eq_zero hp hr ht ξ (hξ _ (hcyl y ht))]
      exact (map_zero _).symm
  · by_cases hz : z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts
    · have h3 : (K.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ξ).1 z.1 = 0 := (K.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ξ).2.1.zero _ hz
      rw [h0 z hz, h3]
      exact (ContinuousLinearMap.comp_zero _).symm
    · obtain ⟨y, hyz, ht, -, h2⟩ := h1 z hz
      refine h2 ξ.1 _ fun w => ?_
      rw [← hyz]
      exact (K.fibreEquiv_apply ⟨X.center, X.center_mem⟩ Building.isLevel_zero (Nat.zero_le 1) ξ (cyl_mem_mid X.center_mem X.center_r ht) w).symm
  · obtain ⟨y, hyz, ht, hy, h2⟩ := h1 z hz
    exact h2 _ _ (he z y hy hyz)

end ChartData

/-- The values of a datum on a trivial cylinder vanish at the punctures. -/
theorem Building.CylDatum.val_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {α : Building H 3 (δ.δ 0).δ} (d : CylDatum α 𝒜) {y : (α.dom.part d.U d.closed).S} (hy : pval d.closed y ∈ (α.ends δ).pts) : d.val y = 0 :=
  letI := d.fin
  (EndSystem.EndBundle.ev_mem_forms (B := mapBundle 𝒜 d.h) (hℓ := le_rfl) (m := 0) _).1.zero y ((EndSystem.pts_restr (Building.isSaturated_cyl d.triv d.comp)).2 hy)

/-- **Values of a datum**: it is enough to know them off the punctures. -/
theorem Building.CylDatum.IsValue.of_off {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {α : Building H 3 (δ.δ 0).δ} {d : CylDatum α 𝒜} {F G : CylPt α → E2 →L[ℝ] ℝ × (ι → ℝ)} (hG : d.IsValue G)
    (h1 : ∀ z, z.1 ∉ (α.ends δ).pts → F z = G z) (h2 : ∀ z, z.1 ∈ (α.ends δ).pts → F z = 0) : d.IsValue F := by
  refine ⟨fun z y hy => ?_, fun z hz => ?_⟩
  · by_cases h : z.1 ∈ (α.ends δ).pts
    · rw [h2 z h, d.val_eq_zero (Eq.mpr (congrArg (· ∈ (α.ends δ).pts) hy) h)]
    · exact (h1 z h).trans (hG.1 z y hy)
  · by_cases h : z.1 ∈ (α.ends δ).pts
    · exact h2 z h
    · exact (h1 z h).trans (hG.2 z hz)

end SFT
