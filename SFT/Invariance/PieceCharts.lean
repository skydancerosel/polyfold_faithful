import SFT.Invariance.UnionValue
import SFT.Invariance.PartDiscs
import SFT.Perturbation.DecompositionTransport

/-!
# A chart at a building with one floor and at the unions of its components

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 13 and §18.3.

* `CompCharts γ`: a chart at the building `γ` and compatible charts at the unions of its components; **`nonempty_compCharts`**: they exist if `γ` has one floor and no trivial cylinder.
* `CompCharts.idx A`: the set of the components of a part `A`; `CompCharts.mem_iff`.
* **`CompCharts.exists_centerIso`**: the part `A` is the building at the centre of the chart which belongs to `idx A`.
* **`CompCharts.eventually_member`**: near the centre the part of the member `Ψ(q)` over a set `T` of components is isomorphic to a member `Ψ_T(q')` near the centre of the chart which belongs to `T`, by `[e(y)] ↦ [y]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

/-- **A chart at `γ` and compatible charts at all unions of its components.** -/
structure CompCharts (γ : Building H 3 (δ.δ 0).δ) where
  I : Type
  fin : Fintype I
  Y : I → NodalSurface 0
  B : BuildingData H (NodedSurface.sigma Y)
  hB : B.IsBuilding 3 (δ.δ 0).δ
  N : ℕ
  L : BaseLoops B N
  R : TargetProj L
  D : PreChart δ B hB L R
  β : ℝ → ℝ
  hβ : IsCutoff β
  S : D.Dom hβ
  F : D.UnionFam β hβ
  top : B.top = 0
  not_cyl : ∀ x, ¬ B.IsTrivialCyl x
  full : (D.chart S).IsFull
  /-- the areas of the parts are constant near the centre -/
  area : (D.chart S).AreaNear
  fullT : ∀ T hT, (F.X T hT).IsFull
  Φ : Building.Iso γ ((D.chart S).glued (D.chart S).center (D.chart S).center_mem)

attribute [instance] CompCharts.fin

/-- **Such charts exist.** -/
theorem nonempty_compCharts {γ : Building H 3 (δ.δ 0).δ} (hγ : γ.IsPlain) : Nonempty (CompCharts γ) := by
  obtain ⟨I, hI, Y, ⟨φ⟩⟩ := γ.dom.exists_iso_sigma
  let _ := Fintype.ofFinite I
  have hB : (γ.data.pull φ).IsBuilding 3 (δ.δ 0).δ := γ.isBuilding.pull φ le_rfl (δ.δ 0).pos
  have hc : ∀ x, ¬ (γ.data.pull φ).IsTrivialCyl x := fun x h => hγ.not_cyl _ ((BuildingData.isTrivialCyl_pull _ φ x).1 h)
  have hβ := GWMemoir.Neck.isCutoff_stdCutoff
  obtain ⟨N, L, R, D, ⟨S⟩, hA, h1⟩ := exists_indexParts hB hγ.top hc hβ
  obtain ⟨S', -, hS'⟩ := S.exists_full (W := univ) univ_mem
  choose P hP using h1
  choose T' _ hT' using fun T hT => (hP T hT).some.exists_full (W := univ) univ_mem
  obtain ⟨Θ, -⟩ := (D.chart S').exists_isoCenter
  exact ⟨⟨I, inferInstance, Y, _, hB, N, L, R, D, _, hβ, S', ⟨P, T'⟩, hγ.top, hc, hS', hA S', hT', (γ.transportIso le_rfl (δ.δ 0).pos _ φ).symm.trans Θ⟩⟩

namespace CompCharts

variable {γ : Building H 3 (δ.δ 0).δ} (U : CompCharts γ)

/-- The chart at `γ`. -/
abbrev X : ChartData δ := U.D.chart U.S

theorem top_glued {q : U.X.Sp 0} (hq : q ∈ U.X.O) : (U.X.glued q hq).data.top = 0 := by
  rw [ChartData.glued_top hq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m
  exact absurd (U.top ▸ m.2 : m.1 < 0) (Nat.not_lt_zero _)

/-- The chart at the union `T` of components. -/
abbrev XT (T : Set U.I) (hT : T.Nonempty) : ChartData δ := U.F.X T hT

/-- The inclusion of the surface of the chart at the union `T`. -/
abbrev incl (T : Set U.I) (hT : T.Nonempty) : (NodedSurface.sigma (U.XT T hT).Y).S → (NodedSurface.sigma U.X.Y).S := (U.F.P T hT).e

theorem mem_range_incl {T : Set U.I} {hT : T.Nonempty} (x : (NodedSurface.sigma U.X.Y).S) : x ∈ range (U.incl T hT) ↔ x.1 ∈ T := by
  rw [show range (U.incl T hT) = _ from (U.F.P T hT).range]; exact Iff.rfl

/-- **The components which lie in a part `A`.** -/
def idx (A : Set γ.dom.S) : Set U.I := {c | ∃ y : (NodedSurface.sigma U.X.Y).S, y.1 = c ∧ (readIso U.Φ).φ.φ y ∈ A}

theorem mem_iff {A : Set γ.dom.S} (hA : γ.data.IsPart A 0 0) (hγ : γ.data.top = 0) (y : (NodedSurface.sigma U.X.Y).S) : (readIso U.Φ).φ.φ y ∈ A ↔ y.1 ∈ U.idx A := by
  refine ⟨fun h => ⟨y, rfl, h⟩, fun ⟨z, hz, h⟩ => ?_⟩
  have hf : ∀ y, γ.data.floor y = 0 := fun y => Nat.le_zero.1 ((γ.isBuilding.floor_le y).trans hγ.le)
  have h1 : (NodedSurface.sigma U.X.Y).pieceOf z = (NodedSurface.sigma U.X.Y).pieceOf y := (NodedSurface.pieceOf_sigma z y).2 hz
  exact NodedSurface.mem_of_pieceOf_eq hA.clopen (fun a b hab ha => hA.node a b ⟨hab, by rw [hf, hf]⟩ ha) ((Building.pieceOf_iso (readIso U.Φ).φ z y).2 h1) h

theorem idx_nonempty {A : Set γ.dom.S} (hA : γ.data.IsPart A 0 0) : (U.idx A).Nonempty := by
  obtain ⟨x, hx, -⟩ := hA.nontrivial 0 le_rfl le_rfl
  obtain ⟨y, rfl⟩ := (readIso U.Φ).φ.φ.surjective x
  exact ⟨_, y, rfl, hx⟩

/-- **The part `A` is the building at the centre of the chart at the components of `A`.** -/
theorem exists_centerIso {A : Set γ.dom.S} (hA : γ.data.IsPart A 0 0) (hγ : γ.data.top = 0) (hT : (U.idx A).Nonempty) :
    ∃ Ψ : Building.Iso (Building.part hA) ((U.XT _ hT).glued (U.XT _ hT).center (U.XT _ hT).center_mem),
      ∀ y, Building.partIncl hA (Ψ.φ.symm.φ ((U.XT _ hT).pr (U.XT _ hT).center y)) = (readIso U.Φ).φ.φ (U.incl _ hT y) := by
  have hf : ∀ y, γ.data.floor y = 0 := fun y => Nat.le_zero.1 ((γ.isBuilding.floor_le y).trans hγ.le)
  have h1 := (U.F.part _ hT).agree
  have hi : ((U.F.part _ hT).i : ℕ) = 0 := by have := (U.F.part _ hT).i.2; have := U.top; omega
  rw [hi] at h1
  have h1 : BuildingData.Agree (U.incl _ hT) (bld (U.XT _ hT).hB).data (bld U.X.hB).data 0 := h1
  have h2 := agree_part hA
  have hr : (fun z => (readIso U.Φ).φ.φ (U.incl _ hT z)) '' univ = range (Building.partIncl hA) := by
    rw [image_univ, show range (Building.partIncl hA) = A from γ.dom.range_incl hA.clopen]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (U.mem_iff hA hγ _).2 ((U.mem_range_incl _).1 ⟨z, rfl⟩)
    · intro hx
      obtain ⟨y, rfl⟩ := (readIso U.Φ).φ.φ.surjective x
      obtain ⟨z, rfl⟩ := (U.mem_range_incl (hT := hT) y).2 ((U.mem_iff hA hγ y).1 hx)
      exact ⟨z, rfl⟩
  let g := isoOfAgree (α₁ := bld (U.XT _ hT).hB) (β₁ := bld U.X.hB) h1 h2 (readIso U.Φ) hr
  have hg : ∀ z, Building.partIncl hA (g.φ.φ z) = (readIso U.Φ).φ.φ (U.incl _ hT z) := isoOfAgree_apply (α₁ := bld (U.XT _ hT).hB) (β₁ := bld U.X.hB) h1 h2 (readIso U.Φ) hr
  obtain ⟨Θ, hΘ⟩ := (U.XT _ hT).exists_isoCenter
  refine ⟨g.symm.trans Θ, fun y => ?_⟩
  have h3 : (g.symm.trans Θ).φ.symm.φ ((U.XT _ hT).pr (U.XT _ hT).center y) = g.φ.φ y := by
    have h4 : (g.symm.trans Θ).φ.φ (g.φ.φ y) = (U.XT _ hT).pr (U.XT _ hT).center y := (congrArg Θ.φ.φ (g.φ.symm_φ_apply y)).trans (hΘ y)
    rw [← h4]; exact (g.symm.trans Θ).φ.symm_φ_apply _
  rw [h3]; exact hg y

/-- **The part of a member over `T` is a member of the chart at `T`.** -/
theorem eventually_member {T : Set U.I} (hT : T.Nonempty) {V : Set ((U.XT T hT).Sp 0)} (hV : V ∈ 𝓝 (U.XT T hT).center) :
    ∀ᶠ q in 𝓝 U.X.center, ∀ hq : q ∈ U.X.O, ∃ q' ∈ V, ∃ P : (U.F.part T hT).PieceIso U.S (U.F.S T hT) q q', ∃ hW : (U.X.glued q hq).data.IsPart {ζ | ζ.1 ∈ T} 0 0,
      ∃ Ψ : Building.Iso (Building.part hW) ((U.XT T hT).glued q' P.hq), (∀ y ∈ MultiDisks.dom (U.XT T hT).𝓕.𝔅.𝒟 (gluePar q'.1), Building.partIncl hW (Ψ.φ.symm.φ ((U.XT T hT).pr q' y)) = U.X.pr q (U.incl T hT y)) ∧
        ∀ {V' : Set (Building H 3 (δ.δ 0).δ)} {d d' : DiscFam δ}, Natural V' d' → Building.part hW ∈ V' → ∀ (σ : ℝ) (x : (Building.part hW).dom.S), x ∈ (Building.part hW).data.neg ∪ (Building.part hW).data.pos →
          DiscAlong (Building.partIncl hW) x (d' _ x) (d _ (Building.partIncl hW x)) → ∀ (h : CoordAt (Building.part hW).dom x), ∀ h' ∈ normDiscs U.X d σ q hq (Building.partIncl hW x), (∀ᶠ y in 𝓝 x, h.1 y = h'.1 (Building.partIncl hW y)) →
            h ∈ pullDiscs Ψ (normDiscs (U.XT T hT) d' σ q' P.hq) x := by
  have hc : ∀ᶠ q in 𝓝 U.X.center, U.F.κ U.S T hT q ∈ V := by
    have h0 := (U.F.part T hT).res_center U.S (U.F.S T hT)
    have h1 := (U.F.part T hT).continuous_res.continuousAt (x := U.X.center)
    have h2 : ContinuousAt (U.XT T hT).retr (U.XT T hT).center := (U.XT T hT).retr.isSc1.isSc0.continuousOn_base.continuousAt (((U.F.part T hT).isOpen_retr_U (U.F.S T hT)).mem_nhds ((U.XT T hT).retr.retract_subset (U.XT T hT).center_mem))
    have h3 : (U.XT T hT).retr (U.XT T hT).center = (U.XT T hT).center := (U.XT T hT).retr.apply_eq_self_of_mem_retract (U.XT T hT).center_mem
    have h4 : Tendsto (U.F.κ U.S T hT) (𝓝 U.X.center) (𝓝 (U.XT T hT).center) := by
      have h5 : Tendsto (U.F.part T hT).res (𝓝 U.X.center) (𝓝 (U.XT T hT).center) := h0 ▸ h1.tendsto
      have h6 := h2.tendsto.comp h5
      rwa [h3] at h6
    exact h4 hV
  filter_upwards [hc, PreChart.UnionFam.eventually_near (F := U.F) (S := U.S) U.top] with q h1 h2 hq
  obtain ⟨P⟩ := h2.nonempty_pieceIso hq T hT
  refine ⟨_, h1, P, ?_⟩
  have hl : P.l = 0 := by
    obtain ⟨ζ, -, h3, -⟩ := P.hW.nontrivial P.l le_rfl le_rfl
    exact Nat.le_zero.1 (h3.symm.le.trans (((U.X.glued q hq).isBuilding.floor_le ζ).trans (U.top_glued hq).le))
  suffices h : ∀ (W : Set (U.X.glued q hq).dom.S) (l : ℕ), ChartData.pr (X := U.X) q '' (range (U.incl T hT) ∩ MultiDisks.dom U.D.𝓕.𝔅.𝒟 (gluePar q.1)) = W → P.l = l → ∃ hW : (U.X.glued q hq).data.IsPart W l l,
      ∃ Ψ : Building.Iso (Building.part hW) ((U.XT T hT).glued _ P.hq), (∀ y ∈ MultiDisks.dom (U.XT T hT).𝓕.𝔅.𝒟 (gluePar (U.F.κ U.S T hT q).1), Building.partIncl hW (Ψ.φ.symm.φ ((U.XT T hT).pr _ y)) = U.X.pr q (U.incl T hT y)) ∧
        ∀ {V' : Set (Building H 3 (δ.δ 0).δ)} {d d' : DiscFam δ}, Natural V' d' → Building.part hW ∈ V' → ∀ (σ : ℝ) (x : (Building.part hW).dom.S), x ∈ (Building.part hW).data.neg ∪ (Building.part hW).data.pos →
          DiscAlong (Building.partIncl hW) x (d' _ x) (d _ (Building.partIncl hW x)) → ∀ (h : CoordAt (Building.part hW).dom x), ∀ h' ∈ normDiscs U.X d σ q hq (Building.partIncl hW x), (∀ᶠ y in 𝓝 x, h.1 y = h'.1 (Building.partIncl hW y)) →
            h ∈ pullDiscs Ψ (normDiscs (U.XT T hT) d' σ _ P.hq) x from h _ _ (U.F.partSet_eq T hT) hl
  rintro _ _ rfl rfl
  exact ⟨P.hW, P.Φ, fun y hy => P.incl_symm hy, fun hd' hV σ x hx hdd h h' hh' hh => P.mem_pullDiscs U.top hd' hV hx hdd hh' hh⟩

end CompCharts

end SFT
