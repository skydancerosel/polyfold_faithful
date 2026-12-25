import SFT.Filler.SectionKernel
import SFT.Building.BundleUniformizer

/-!
# The strong bundle and the Cauchy–Riemann section in the coordinates by sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.4;
HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 2.6.8.

* `RetractBundle.pull`: the pull-back of a strong bundle retraction by an sc-smooth map into its base; `pull_fib`, `pull_mem_K`: the fibre over `p` is the fibre over `g(p)`; `IsSmoothSec`, `pull_isSmoothSec`: the pull-back
  of an sc-smooth section.
* **`RetractBundle.pull_isLocIsoOver`**: if the map has a local inverse, then `(p, ξ) ↦ (g(p), ξ)` is a strong bundle isomorphism onto the part over an open set.
* **`SecCoord.exists_bundle`**: over the image of the retraction in `KSrc = ((r, a, k), v)`, `k ∈ ker conOp`, the strong bundle whose fibre at `p` is the fibre of the bundle of the chart at the map `F(p)`: the forms `ξ` with
  `π̂_a ξ = ξ` on the necks and with values in the image of `T(ℝ × Q)` along the map. The Cauchy–Riemann section is an sc-smooth section of it, and it corresponds to `½ (T ũ + J̃ T ũ j)` on the glued building.
* `Building.exists_secCoord_crData`: all data exist at every building over a closed manifold which is in all levels; `exists_bundle_height_two`: an example of height two.

The fibres are spaces of forms with values in `(ℝ × ℝᴺ) ⊗ ℂ`. The change of the fibres to the forms along the building at the centre, by the family `M` of the plan, is not part of this file.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. The pull-back of a strong bundle retraction -/

namespace RetractBundle

variable {E E' F : ScBanach} {C O : Set (E 0)} {C' : Set (E' 0)} (D : RetractBundle E F C O) (R' : ScRetraction E' C') {g : E' 0 → E 0}

theorem isMap_of_smooth (hg : IsScSmooth R'.U g) (hm : MapsTo g R'.retract O) : IsScSmoothRetractMap E' C' R'.retract E C (D.isRetraction.baseRetraction D.relOpen).retract g := by
  rw [D.retract_eq]
  exact (isScSmoothRetractMap_iff_exists R'.isScRetract).2 ⟨hm, R', rfl, IsScSmooth.comp R'.isScDomain R'.isScDomain hg R'.isScSmooth R'.mapsTo⟩

/-- **The pull-back** `(p, ξ) ↦ (r'(p), Γ(g(r'(p)), ξ))` by an sc-smooth map `g` which maps the image of `r'` to `O`. -/
def pull (hg : IsScSmooth R'.U g) (hm : MapsTo g R'.retract O) : RetractBundle E' F C' R'.retract where
  U := R'.U
  R := pullbackRetraction D.R R' g
  relOpen := R'.relOpen
  isRetraction := isStrongBundleRetraction_pullback D.relOpen D.isRetraction R' (D.isMap_of_smooth R' hg hm)
  retract_eq := by
    ext p
    rw [ScRetraction.mem_retract_iff]
    exact R'.mem_retract_iff.symm

variable (hg : IsScSmooth R'.U g) (hm : MapsTo g R'.retract O)

/-- **The fibre over `p` is the fibre over `g(p)`.** -/
theorem pull_fib (p : R'.retract) : (D.pull R' hg hm).fib p = D.fib ⟨g p.1, hm p.2⟩ := by
  ext ξ
  rw [mem_fib, mem_fib]
  change (D.R (g (R' p.1), ξ)).2 = ξ ↔ _
  rw [R'.apply_eq_self_of_mem_retract p.2]

theorem pull_mem_K {p : E' 0} (hp : p ∈ R'.retract) {ξ : F 0} : (p, ξ) ∈ (D.pull R' hg hm).K ↔ (g p, ξ) ∈ D.K := by
  rw [mem_K_iff_fib _ hp, D.mem_K_iff_fib (hm hp), pull_fib]

/-- **The pull-back of a section** `u ↦ (u, s(u))`. -/
theorem pull_sec {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) : ∀ p ∈ R'.retract, (D.pull R' hg hm).R (p, s (g p)) = (p, s (g p)) := fun _ hp =>
  ((D.pull R' hg hm).mem_K_iff.1 ((D.pull_mem_K R' hg hm hp).2 (D.mem_K_iff.2 ⟨hm hp, hs _ (hm hp)⟩))).2

include hg hm in
theorem pull_smooth_sec {s : E 0 → F 0} (hs : IsScSmooth D.U fun u => s (D.R (u, 0)).1) : IsScSmooth R'.U fun p => s (g (R' p)) := by
  have h1 : IsScSmooth R'.U (g ∘ R') := IsScSmooth.comp R'.isScDomain R'.isScDomain hg R'.isScSmooth R'.mapsTo
  have h2 : ∀ p ∈ R'.U, g (R' p) ∈ O := fun p hp => hm (R'.apply_mem_retract hp)
  refine (IsScSmooth.comp R'.isScDomain D.relOpen.isScDomain hs h1 fun p hp => D.mem_U (h2 p hp)).congr R'.isScDomain fun p hp => ?_
  exact congrArg s (D.fst_eq (h2 p hp) 0)

/-- **`u ↦ (u, s(u))` is an sc-smooth section of the strong bundle `K → O`.** -/
def IsSmoothSec (s : E 0 → F 0) : Prop := ∃ hs : ∀ u ∈ O, D.R (u, s u) = (u, s u), ∀ o : O, (D.bundle o).IsScSmoothSection (D.sec hs)

theorem pull_isSmoothSec {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) (hs' : IsScSmooth D.U fun u => s (D.R (u, 0)).1) :
    (D.pull R' hg hm).IsSmoothSec fun p => s (g p) :=
  ⟨D.pull_sec R' hg hm hs, fun o => (D.pull R' hg hm).isScSmoothSection_sec o _ (D.pull_smooth_sec R' hg hm hs')⟩

theorem relOpen_inter {V : Set (E 0)} (hV : IsOpen V) : IsRelOpenInQuadrant E C (V ∩ D.U) := by
  obtain ⟨hC, W, hW, e⟩ := D.relOpen
  exact ⟨hC, V ∩ W, hV.inter hW, by rw [e, inter_assoc]⟩

/-- A map between retracts which is given by an sc-smooth map of the ambient spaces is sc-smooth. -/
theorem isScSmoothOn_of_ambient {O' : Set (E' 0)} (hO : IsScRetract E C O) (hO' : IsScRetract E' C' O') (o₀ : O) (o₀' : O') {G : Set (E 0)} (hG : IsRelOpenInQuadrant E C G) {f : E 0 → E' 0}
    (hf : IsScSmooth G f) {τ : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)} (hU : IsOpen U) (hUG : ∀ x ∈ U, x.down.1 ∈ G) (hτ : ∀ x ∈ U, (τ x).down.1 = f x.down.1) :
    (saUPolyR hO o₀).IsScSmoothOn (saUPolyR hO' o₀') τ U := by
  refine p1bt4_ofCharts hU fun x hx => ?_
  refine ⟨saURetractChart hO o₀, saURetractChart hO' o₀', U, (saUPolyR hO o₀).isChart_of_mem (mem_singleton _), (saUPolyR hO' o₀').isChart_of_mem (mem_singleton _), hU, hx,
    fun y hy => ⟨hy, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have hret := (saURetractChart hO o₀).isScRetract_image (fun _ _ => mem_univ _) hU
  have e : ∀ y ∈ U, f (saURetractChart hO o₀ y) = saURetractChart hO' o₀' (τ y) := fun y hy => (hτ y hy).symm
  refine (hf.isScSmoothRetractMap_of_subset hG ?_ ?_).congr ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact hUG y hy
  · rintro _ ⟨y, hy, rfl⟩
    rw [e y hy]
    exact (saURetractChart hO' o₀').mapsTo_model _ (mem_univ _)
  · rintro _ ⟨y, hy, rfl⟩
    refine (e y hy).trans ?_
    change _ = saURetractChart hO' o₀' (τ ((saURetractChart hO o₀).symm (saURetractChart hO o₀ y)))
    rw [(saURetractChart hO o₀).symm_apply_apply (mem_univ _)]

/-- **A strong bundle isomorphism over `g` onto the part over the open set `V`**, which is the identity on the fibres: `(p, ξ) ↦ (g(p), ξ)`. -/
def IsLocIsoOver {O' : Set (E' 0)} (D' : RetractBundle E' F C' O') (D : RetractBundle E F C O) (g : E' 0 → E 0) (V : Set (E 0)) : Prop :=
  ∀ (o : O') (o₀ : O), ∃ (τ : ULift.{1} O' → ULift.{1} O) (Θ : D'.Total → D.Total), (∀ x, (τ x).down.1 = g x.down.1) ∧ (∀ k, (Θ k).down.1 = (g k.down.1.1, k.down.1.2)) ∧
    MBLocIso (D'.bundle o) (D.bundle o₀) τ Θ univ {x | x.down.1 ∈ V}

/-- **The pull-back is locally isomorphic to the bundle**: if `g` has on an open set `V` an sc-smooth inverse `g'`, then `(p, ξ) ↦ (g(p), ξ)` is a strong bundle isomorphism onto the part of `K` over `V ∩ O`. -/
theorem pull_isLocIsoOver {V : Set (E 0)} (hV : IsOpen V) {g' : E 0 → E' 0} (hg' : IsScSmooth (V ∩ D.U) g') (h1 : ∀ p ∈ R'.retract, g p ∈ V ∧ g' (g p) = p)
    (h2 : ∀ w ∈ V ∩ O, g' w ∈ R'.retract ∧ g (g' w) = w) :
    (D.pull R' hg hm).IsLocIsoOver D g V := by
  intro o o₀
  classical
  let τ : ULift.{1} R'.retract → ULift.{1} O := fun x => ULift.up ⟨g x.down.1, hm x.down.2⟩
  let σ : ULift.{1} O → ULift.{1} R'.retract := fun x => if hx : x.down.1 ∈ V then ULift.up ⟨g' x.down.1, (h2 _ ⟨hx, x.down.2⟩).1⟩ else ULift.up o
  have hσ : ∀ x : ULift.{1} O, x.down.1 ∈ V → (σ x).down.1 = g' x.down.1 := fun x hx => by simp only [σ, dif_pos hx]
  have hU' : IsOpen {x : ULift.{1} O | x.down.1 ∈ V} := hV.preimage (continuous_subtype_val.comp continuous_uliftDown)
  have hG' := relOpen_inter D hV
  let Θ : (D.pull R' hg hm).Total → D.Total := fun k => ULift.up ⟨(g k.down.1.1, k.down.1.2), (D.pull_mem_K R' hg hm k.down.2.1).1 k.down.2⟩
  let Θ' : D.Total → (D.pull R' hg hm).Total := fun k => if hk : k.down.1.1 ∈ V then ULift.up ⟨(g' k.down.1.1, k.down.1.2),
    (D.pull_mem_K R' hg hm (h2 _ ⟨hk, k.down.2.1⟩).1).2 (by rw [(h2 _ ⟨hk, k.down.2.1⟩).2]; exact k.down.2)⟩ else ULift.up ⟨_, (D.pull R' hg hm).zero_mem_K o⟩
  have hd : (saUPolyR (D.pull R' hg hm).isScRetract o).IsScDiffeoOn (saUPolyR D.isScRetract o₀) τ σ univ {x | x.down.1 ∈ V} :=
    { isScSmoothOn := isScSmoothOn_of_ambient _ _ o o₀ R'.relOpen hg isOpen_univ (fun x _ => R'.retract_subset x.down.2) fun _ _ => rfl
      isScSmoothOn_inv := isScSmoothOn_of_ambient _ _ o₀ o hG' hg' hU' (fun x hx => ⟨hx, D.mem_U x.down.2⟩) hσ
      mapsTo := fun x _ => (h1 _ x.down.2).1
      mapsTo_inv := fun _ _ => mem_univ _
      left_inv := fun x _ => ULift.ext _ _ (Subtype.ext ((hσ (τ x) (h1 _ x.down.2).1).trans (h1 _ x.down.2).2))
      right_inv := fun x hx => ULift.ext _ _ (Subtype.ext ((congrArg g (hσ x hx)).trans (h2 _ ⟨hx, x.down.2⟩).2)) }
  refine ⟨τ, Θ, fun _ => rfl, fun _ => rfl, mbLocIso o o₀ hd R'.relOpen (fun x _ => R'.retract_subset x.down.2) (.const R'.relOpen (ScOperator.id F)) (fun k _ => rfl) hG'
    (fun x hx => ⟨hx, D.mem_U x.down.2⟩) (.const hG' (ScOperator.id F)) (M' := Θ') (fun k hk => ?_) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  have hk' : k.down.1.1 ∈ V := hk
  have h3 : (Θ' k).down.1 = (g' k.down.1.1, k.down.1.2) := by simp only [Θ', dif_pos hk']
  rw [h3]
  exact Prod.ext (hσ (D.proj k) hk').symm rfl

end RetractBundle

/-! ## 2. The bundle over the retract in `ker conOp` -/

namespace Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

open ChartData

attribute [local instance] fintypeFreeX

namespace SecCoord

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

/-- **The strong bundle and the Cauchy–Riemann section over the retract in `ker conOp`.** Let `F = fwd ∘ inclK` be the chart by sections of `exists_chart`, `R` its retraction and `𝒱` the open set in the parameters. There is a
strong bundle retraction `𝓑` over the image of `R` such that:
the fibre over `p` consists of the forms `ξ` which are fixed by the hat retraction `ρ_a` of the necks and have values in the image of `T(ℝ × Q)` along the map `F(p)`, and it is the fibre of the bundle of the chart over
`F(p)`; `(p, ξ) ↦ (F(p), ξ)` is a strong bundle isomorphism of `𝓑` onto the part over `𝒱` of the bundle of the chart (the one of `FormData.bundleData`); the map `p ↦ s(F(p))`, `s` the Cauchy–Riemann section of the chart, is an sc-smooth section of `𝓑`; and its value at `p` corresponds to `½ (T ũ + J̃ T ũ j)` on the glued building of `F(p)`. -/
theorem exists_bundle (D : X.CRData) {𝒱' : Set (X.Sp 0)} (h𝒱 : 𝒱' ∈ 𝓝 X.center) :
    ∃ (R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (𝒱 : Set (X.Sp 0)) (𝓑 : RetractBundle (KSrc X 𝒜 h) X.Fm (kquad X 𝒜 h) R.retract) (hO : ∀ p ∈ R.retract, C.fwd (inclK p) ∈ X.O),
      R.IsTame ∧ (∀ p, R p = C.kret p) ∧ R.retract = R.U ∩ C.kcore ∧ kcen X 𝒜 h ∈ R.retract ∧ IsOpen 𝒱 ∧ X.center ∈ 𝒱 ∧ 𝒱 ⊆ 𝒱' ∧ C.fwd (inclK (kcen X 𝒜 h)) = X.center ∧
      IsScSmooth (E := KSrc X 𝒜 h) (F := X.Sp) R.U (fun p => C.fwd (inclK p)) ∧ IsScSmooth (E := X.Sp) (F := KSrc X 𝒜 h) 𝒱 (fun w => projK (C.inv w)) ∧
      (∀ p ∈ R.retract, C.fwd (inclK p) ∈ 𝒱 ∧ projK (C.inv (C.fwd (inclK p))) = p) ∧ (∀ w ∈ 𝒱 ∩ X.O, projK (C.inv w) ∈ R.retract ∧ C.fwd (inclK (projK (C.inv w))) = w) ∧
      𝓑.U = R.U ∧ (∀ p : R.retract, 𝓑.fib p = D.model.fib ⟨_, hO p.1 p.2⟩) ∧
      (∀ (p : R.retract) (ξ : X.Fm 0), ξ ∈ 𝓑.fib p ↔ ξ ∈ gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO (C.fwd (inclK p.1))) D.Pr (C.fwd (inclK p.1)).1) ∧
      IsScSmooth (E := KSrc X 𝒜 h) (F := X.Fm) R.U (fun p => D.s (C.fwd (inclK (R p)))) ∧
      𝓑.IsLocIsoOver D.model (fun p => C.fwd (inclK p)) 𝒱 ∧ 𝓑.IsSmoothSec (fun p => D.s (C.fwd (inclK p))) ∧
      ∀ (p : (KSrc X 𝒜 h) 0) (hp : p ∈ R.retract),
        (D.fibreEquiv₀ ⟨_, hO p hp⟩ (m := 0) (Nat.zero_le 1) ⟨D.s (C.fwd (inclK p)), D.mem_fib ⟨_, hO p hp⟩⟩).1 = (glued _ (hO p hp)).crSection δ := by
  obtain ⟨R, 𝒱, r1, r2, r3, r4, v1, v2, v3, f1, f2, f3, f4, f5⟩ := C.exists_chart h𝒱
  have hm : MapsTo (fun p => C.fwd (inclK p)) R.retract X.O := fun p hp => (f4 p hp).1.2
  have hs : IsScSmooth D.model.U fun u => D.s (D.model.R (u, 0)).1 := D.smooth
  have h1 := D.model.pull_smooth_sec R f1 hm hs
  refine ⟨R, 𝒱, D.model.pull R f1 hm, hm, r1, r2, r3, r4, v1, v2, v3, f3, f1, f2, fun p hp => ⟨(f4 p hp).1.1, (f4 p hp).2⟩, f5, rfl, D.model.pull_fib R f1 hm, fun p ξ => ?_, h1,
    D.model.pull_isLocIsoOver R f1 hm v1 (f2.of_subset (D.model.relOpen_inter v1).isScDomain inter_subset_left) (fun p hp => ⟨(f4 p hp).1.1, (f4 p hp).2⟩) f5, D.model.pull_isSmoothSec R f1 hm D.model_sec hs, fun p hp => D.cr ⟨_, hm hp⟩⟩
  rw [D.model.pull_fib R f1 hm p]
  exact D.mem_fib_iff ⟨_, hm p.2⟩ ξ

end SecCoord

/-! ## 3. Existence -/

/-- **At every building over a closed manifold which is in all levels there are data of a chart with coordinates by sections, a strong bundle and a Cauchy–Riemann section.** -/
theorem _root_.SFT.Building.exists_secCoord_crData [CompactSpace Q] (hn : 2 ≤ n) (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u), X.IsFull ∧ X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧
      Nonempty (SecCoord X 𝒜 h) ∧ Nonempty X.CRData := by
  obtain ⟨X, h1, ⟨e⟩, h2⟩ := α.exists_chartData δ hβ
  have hl' : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ := fun m => e.isLevel (hl m)
  have h := BuildingData.IsBuilding.isSmoothCylMap hl' X.hB.finite_punct
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC X.L)
  obtain ⟨W, hW, h3⟩ := X.exists_nhds_nonempty_crData
  obtain ⟨U, a1, a2, a3, a4, h4, -, h5⟩ := X.exists_isFull hW
  exact ⟨X.withU U a1 a2 a3 a4, 𝒜, h, h5, h1, ⟨e⟩, h2, SFT.Filler.exists_secCoord hn (X.withU U a1 a2 a3 a4) 𝒜 h hl', h3 U a1 a2 a3 a4 h4⟩

open Ellipsoid in
/-- **An example**: a building of height two over an ellipsoid, with an interface pair, for which all data of `SecCoord.exists_bundle` exist. -/
theorem exists_bundle_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (𝒜 : Ambient (ellCJ hb) (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u),
      X.B.top = 1 ∧ Nonempty (IfacePair X.B) ∧ Nonempty (SecCoord X 𝒜 h) ∧ Nonempty X.CRData := by
  obtain ⟨δ, α, z, z', -, -, -, -, h1, h2, -, h3, -⟩ := SFT.Building.exists_sectionChart_height_two hb hirr
  obtain ⟨X, 𝒜, h, -, -, ⟨e⟩, h4, h5, h6⟩ := α.exists_secCoord_crData le_rfl h3 Neck.isCutoff_stdCutoff
  obtain ⟨x, rfl⟩ := e.φ.surjective z
  obtain ⟨x', rfl⟩ := e.φ.surjective z'
  exact ⟨δ, X, 𝒜, h, h4.trans h1, ⟨⟨(x, x'), ((e.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).isIface x x').2 h2⟩⟩, h5, h6⟩

end Filler

end SFT
