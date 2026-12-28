import SFT.Invariance.ReplChart
import SFT.Invariance.SphereContinuous
import SFT.Invariance.SphereDiscs
import SFT.Invariance.BlockInvariants

/-!
# Pairs of charts for the replacement of the marked sphere exist

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 13 and 15.

* `pullDiscs_repl_subset`: two charts with the same discs at the free punctures give the same coordinates at the free punctures of `β` and of the building with a constant marked sphere.
* `replChart_of_charts`: a pair of charts whose buildings correspond near the centres is a `ReplChart`.
* **`exists_replChart`**: at every building there is a `ReplChart`. If the building has a marked sphere, then the charts are a chart adapted to the marked sphere and the chart with the value `q` on it; otherwise the two charts are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

/-- **A coordinate moved by an isomorphism of surfaces.** -/
theorem Perturbation.exists_coordAt_push {X Y : NodedSurface} (e : X.Iso Y) {x : X.S} (h : CoordAt X x) : ∃ k : CoordAt Y (e.φ x), ∀ y, k.1 (e.φ y) = h.1 y := by
  obtain ⟨φ, hφ, h1⟩ := h.2
  obtain ⟨φ', h2, h3, -⟩ := hφ.push_iso e
  have h4 : ∀ y, h.1 (e.symm.φ (e.φ y)) = h.1 y := fun y => congrArg h.1 (e.symm_φ_apply y)
  refine ⟨⟨fun y => h.1 (e.symm.φ y), φ', h2, ?_⟩, h4⟩
  have h5 : Tendsto e.symm.φ (𝓝 (e.φ x)) (𝓝 x) := by
    have h6 := e.symm.φ.continuous.continuousAt (x := e.φ x)
    have h7 : e.symm.φ (e.φ x) = x := e.symm_φ_apply x
    rwa [ContinuousAt, h7] at h6
  filter_upwards [h5.eventually h1] with y hy
  have h8 : e.φ (e.symm.φ y) = y := e.φ_symm_apply y
  exact hy.trans ((h3 _).symm.trans (congrArg φ' h8))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-- Equal data on one surface give an isomorphism which is the identity on the points. -/
theorem Building.exists_iso_of_data_eq {S : NodedSurface} {B₁ B₂ : BuildingData H S} (h₁ : B₁.IsBuilding 3 (δ.δ 0).δ) (h₂ : B₂.IsBuilding 3 (δ.δ 0).δ) (h : B₁ = B₂) :
    ∃ f : Building.Iso (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ) ⟨S, B₂, h₂⟩, ∀ y : S.S, f.φ.φ y = y := by
  subst h
  exact ⟨Building.Iso.refl _, fun _ => rfl⟩

/-- `repl q α` is `α.setSphere h q`, if `α` has a marked sphere. -/
theorem Building.exists_iso_repl_setSphere {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (q : Q) : ∃ f : Building.Iso (repl q α) (α.setSphere h q), ∀ y : α.dom.S, f.φ.φ y = y :=
  Building.exists_iso_of_data_eq (repl q α).isBuilding (α.setSphere h q).isBuilding (show α.data.constOn α.replSet α.replLevel q = α.data.constOn α.sphereSet (α.sphereLevel h) q by rw [replSet_of_marked h, replLevel_of_marked h])

/-- `repl q α` is `α`, if `α` has no marked sphere. -/
theorem Building.exists_iso_repl_self {α : Building H 3 (δ.δ 0).δ} (h : ¬ α.IsMarked) (q : Q) : ∃ f : Building.Iso (repl q α) α, ∀ y : α.dom.S, f.φ.φ y = y :=
  Building.exists_iso_of_data_eq (repl q α).isBuilding α.isBuilding (BuildingData.constOn_of_empty (replSet_of_not h))

section Pair

variable {q : Q} {X X' : ChartData δ} (θ : (NodedSurface.sigma X.Y).S ≃ₜ (NodedSurface.sigma X'.Y).S) (hfree : ∀ z, θ z ∈ X'.B.neg ∪ X'.B.pos ↔ z ∈ X.B.neg ∪ X.B.pos)
  (hdisc : ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos) (hz' : θ z ∈ X'.B.neg ∪ X'.B.pos) y, X'.𝓕.𝔅.free (θ z) hz' (θ y) = X.𝓕.𝔅.free z hz y)

include hfree hdisc

/-- **The normalized coordinates at the free punctures of `β` are normalized coordinates of `repl q β`**, for two charts whose discs at the free punctures correspond to each other. -/
theorem pullDiscs_repl_subset {x : X.Sp 0} (hx : x ∈ X.O) {x' : X'.Sp 0} (hx' : x' ∈ X'.O) (f : Building.Iso (repl q (X.glued x hx)) (X'.glued x' hx')) (hf : ∀ s, f.φ.φ (X.pr x s) = X'.pr x' (θ s))
    {d d' : DiscFam δ} {V : Set (Building H 3 (δ.δ 0).δ)} {σ : ℝ} {β : Building H 3 (δ.δ 0).δ} (Ψ : Building.Iso β (X.glued x hx)) (hV : Natural V d') (hβ : repl q β ∈ V) {ζ : β.dom.S} (hζ : ζ ∈ β.data.neg ∪ β.data.pos)
    (h1 : d' (repl q β) ζ = d β ζ) (h2 : d β ζ = DiscAt.pull Ψ.φ (d (X.glued x hx) (Ψ.φ.φ ζ))) : pullDiscs Ψ (normDiscs X d σ x hx) ζ ⊆ pullDiscs ((Ψ.repl q).trans f) (normDiscs X' d' σ x' hx') ζ := by
  rintro h ⟨h', ⟨a1, a2⟩, a3⟩
  let e : (X.glued x hx).dom.Iso (X'.glued x' hx').dom := f.φ
  obtain ⟨k, hk⟩ := exists_coordAt_push e h'
  refine ⟨k, ⟨?_, fun z hz hz1 => ?_⟩, a3.mono fun y hy => hy.trans (hk _).symm⟩
  · refine Perturbation.DiscAt.pull_injective (((Ψ.repl q).trans f).φ) ζ ?_
    refine (hV _ _ ((Ψ.repl q).trans f) hβ ζ hζ).trans (h1.trans (h2.trans ?_))
    rw [a1]
    have h3 : CoordAt.pull Ψ.φ h' = CoordAt.pull (((Ψ.repl q).trans f).φ) k := Subtype.ext (funext fun y => (hk _).symm)
    exact congrArg Perturbation.DiscAt.mk h3
  · obtain ⟨w, rfl⟩ := θ.surjective z
    have hw := (hfree w).1 hz
    have h3 : X.pr x w = Ψ.φ.φ ζ := e.φ.injective ((hf w).trans hz1)
    rw [← θ.map_punctured_nhds_eq, tendsto_map'_iff]
    refine (a2 w hw h3).congr fun y => ?_
    change _ = ‖k.1 (X'.pr x' (θ y))‖ / ‖X'.𝓕.𝔅.free (θ w) hz (θ y)‖
    rw [hdisc w hw hz y, ← hf y]
    exact congrArg (fun t : ℂ => ‖t‖ / ‖X.𝓕.𝔅.free w hw y‖) (hk (X.pr x y)).symm

/-- **A pair of charts whose buildings correspond near the centres is a `ReplChart`.** -/
theorem replChart_of_charts {p : Building H 3 (δ.δ 0).δ} (full : X.IsFull) (full' : X'.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (punct : ∀ z, θ z ∈ X'.B.punct ↔ z ∈ X.B.punct)
    (nodal : ∀ z, θ z ∈ (NodedSurface.sigma X'.Y).nodalPts ↔ z ∈ (NodedSurface.sigma X.Y).nodalPts) (ρ : X.Sp 0 → X'.Sp 0) (hρ : ContinuousAt ρ X.center) (hc : ρ X.center = X'.center)
    (near : ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∃ (hx' : ρ x ∈ X'.O) (f : Building.Iso (repl q (X.glued x hx)) (X'.glued (ρ x) hx')), ∀ s, f.φ.φ (X.pr x s) = X'.pr (ρ x) (θ s)) : Nonempty (ReplChart q p) := by
  have h1 : ∀ x', ρ X.center = x' → ∃ (hx' : x' ∈ X'.O) (f : Building.Iso (repl q (X.glued X.center X.center_mem)) (X'.glued x' hx')), ∀ s, f.φ.φ (X.pr X.center s) = X'.pr x' (θ s) := by
    rintro _ rfl
    exact near.self_of_nhds X.center_mem
  obtain ⟨_, g, hg⟩ := h1 _ hc
  exact ⟨{
    X := X
    X' := X'
    full := full
    full' := full'
    Φ := Φ
    Φ' := (Φ.repl q).trans g
    θ := θ
    punct := punct
    nodal := nodal
    free := hfree
    center := fun y s => by
      rw [← hg s]
      exact g.φ.φ.injective.eq_iff (a := X.pr X.center s) (b := Φ.φ.φ y)
    ρ := ρ
    tendsto := by have h2 := hρ.tendsto; rwa [hc] at h2
    near := near.mono fun x hx1 hx => by
      obtain ⟨hx', f, hf⟩ := hx1 hx
      exact ⟨hx', f, hf, fun d d' V σ β Ψ hV hβ ζ hζ a1 a2 => pullDiscs_repl_subset θ hfree hdisc hx hx' f hf Ψ hV hβ hζ a1 a2⟩ }⟩

end Pair

variable [HasProperEmbedding E Q]

set_option maxHeartbeats 1000000 in
/-- **At every building there is a pair of charts for the replacement of the marked sphere.** -/
theorem exists_replChart (q : Q) (p : Building H 3 (δ.δ 0).δ) : Nonempty (ReplChart q p) := by
  obtain ⟨R, -⟩ := Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  have hcl := isClopen_markedSet (δ := δ)
  by_cases h : p.IsMarked
  · obtain ⟨X, hF, hA, ⟨e⟩, ⟨i, hX⟩, hZ⟩ := exists_full_sphereChart p h (finite_singleton q)
    have hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q := hZ
    obtain ⟨g, -⟩ := X.exists_isoCenter
    let Φ : Building.Iso p (X.glued X.center X.center_mem) := e.symm.trans g
    have hm0 : (X.glued X.center X.center_mem).IsMarked := (isMarked_iff_of_iso Φ).2 h
    obtain ⟨U, a1, a2, a3, a4, -, hO, hF'⟩ := (hX.chart q hq).exists_isFull univ_mem
    refine replChart_of_charts (X := X) (X' := (hX.chart q hq).withU U a1 a2 a3 a4) (Homeomorph.refl _) (fun _ => Iff.rfl) (fun _ _ _ _ => rfl) hF hF' Φ (fun _ => Iff.rfl) (fun _ => Iff.rfl) (hX.rep q) (hX.continuous_rep q).continuousAt rfl ?_
    filter_upwards [(hX.continuous_rep q).continuousAt.eventually (a1.mem_nhds a2), (isLevelOpen_buildingClass R hcl.isOpen).near X (mem_markedSet.2 hm0), hA] with x h1 h2 h3 hx
    have hm : (X.glued x hx).IsMarked := mem_markedSet.1 (h2 hx)
    have hx1 : hX.rep q x ∈ (hX.chart q hq).O := hX.rep_mem_self hq hx (a4 h1)
    have hx' : hX.rep q x ∈ ((hX.chart q hq).withU U a1 a2 a3 a4).O := hO ▸ ⟨hx1, h1⟩
    obtain ⟨f, hf⟩ := hX.exists_iso_glued_val hq q hx hx1 (hX.sphereSet_glued hx (h3 hx)) hm
    obtain ⟨f₀, hf₀⟩ := Building.exists_iso_repl_setSphere hm q
    exact ⟨hx', f₀.trans f, fun s => (congrArg f.φ.φ (hf₀ _)).trans (hf _)⟩
  · obtain ⟨X, hF, ⟨Φ⟩⟩ := Perturbation.exists_center p
    have hm0 : ¬ (X.glued X.center X.center_mem).IsMarked := fun h1 => h ((isMarked_iff_of_iso Φ).1 h1)
    refine replChart_of_charts (X := X) (X' := X) (Homeomorph.refl _) (fun _ => Iff.rfl) (fun _ _ _ _ => rfl) hF hF Φ (fun _ => Iff.rfl) (fun _ => Iff.rfl) id continuousAt_id rfl ?_
    filter_upwards [(isLevelOpen_buildingClass R hcl.compl.isOpen).near X fun h1 => hm0 (mem_markedSet.1 h1)] with x h1 hx
    obtain ⟨f, hf⟩ := Building.exists_iso_repl_self (fun h2 => h1 hx (mem_markedSet.2 h2)) q
    exact ⟨hx, f, fun s => hf _⟩

end SFT
