import SFT.Perturbation.InductionStepBasics
import SFT.Perturbation.InductionCompose
import SFT.Perturbation.PieceLimitsSeq
import SFT.Perturbation.ModuliParts

/-!
# The collar formula for isomorphic buildings, and trivial cylinders of parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7, D1.11.

* **`IsCollar.iso`**: if `Λ` is given by the collar formula near `q`, then also near every building isomorphic to `q`.
* **`exists_open_member`**: the buildings near `p` are the members of a full chart at `p` with parameter in a given neighbourhood of the centre.
* **`PartData.cylHolomorphic`**: if `p` is holomorphic on its trivial cylinders, then so are its parts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q]

/-- **The parts of a building which is holomorphic on its trivial cylinders** have the same property. -/
theorem PartData.cylHolomorphic {p : Building H 3 (δ.δ 0).δ} (P : PartData p) (h : p.CylHolomorphic) : P.y.CylHolomorphic := fun z hz => by
  have D := P.drop
  by_cases h0 : z ∈ P.y.data.punct ∨ z ∈ P.y.dom.nodalPts
  · rw [Building.crSection, crForm_of_mem (Building.mem_pts_ends.2 h0)]
  obtain ⟨h1, h2⟩ := not_or.1 h0
  have h3 : P.ε z ∉ p.data.punct := fun h => h1 (h.elim (fun h => .inl ((D.posAll z).1 h)) fun h => .inr ((D.negAll z).1 h))
  have h4 : P.ε z ∉ p.dom.nodalPts := by
    rintro ⟨q, hq, hzq⟩
    obtain ⟨s, rfl⟩ := Sym2.mem_iff_exists.1 hzq
    rcases p.isBuilding.floor_node _ _ hq with k | k | k
    · obtain ⟨z', rfl⟩ := D.node_mem P.range z s ⟨hq, k⟩
      exact h2 ⟨_, ((D.node z z').2 ⟨hq, k⟩).1, Sym2.mem_mk_left _ _⟩
    · exact h3 (.inl (.inr ⟨_, k⟩))
    · exact h3 (.inr (.inr ⟨_, k⟩))
  have h5 := h (P.ε z) ((D.trivial z).1 hz)
  refine ContinuousLinearMap.ext fun v => ?_
  have h6 := congrArg (fun L : E2 →L[ℝ] ℝ × E => L (tm P.y.dom p.dom P.ε z v)) h5
  rw [Building.crSection_apply h1 h2, isDrop_tmap_eq D p.isBuilding le_rfl h3 h4, isDrop_tmap_eq D p.isBuilding le_rfl h3 h4, D.emb.holo, D.u]
  exact (Building.crSection_apply h3 h4 _).symm.trans h6

/-- **The buildings near `p` are members of the chart**, with parameter in a given neighbourhood of the centre. -/
theorem exists_open_member {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (hX : X.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) {N : Set (X.Sp 0)} (hN : N ∈ 𝓝 X.center) :
    ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧ ∀ q : Building H 3 (δ.δ 0).δ, buildingClass δ q ∈ V → ∃ x ∈ N, ∃ hx : x ∈ X.O, Nonempty (Building.Iso q (X.glued x hx)) := by
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have h2 : IsOpen {q : X.Space | q.down.1 ∈ interior N} := isOpen_interior.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous)
  refine ⟨(fun q => (buildings δ).π (Ψ.1.obj q)) '' {q : X.Space | q.down.1 ∈ interior N}, isOpen_image_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ h2,
    ⟨X.centerPt, mem_interior_iff_mem_nhds.2 hN, ((buildingClass_eq_iff _).2 ⟨Φ⟩).symm⟩, ?_⟩
  rintro q ⟨x, hx, hx'⟩
  exact ⟨x.down.1, interior_subset hx, x.down.2, (buildingClass_eq_iff _).1 hx'.symm⟩

variable [HasProperEmbedding E Q]

/-- **The collar formula for isomorphic buildings.** -/
theorem IsCollar.iso {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ} {a : K} {q q' : Building H 3 (δ.δ 0).δ} {Λ : FormSpace δ → ℚ≥0} (hq' : DataKeys.Mem a q') (h : IsCollar stdRho 𝒟 a q' Λ) (f : Building.Iso q' q) : IsCollar stdRho 𝒟 a q Λ := by
  letI := DataKeys.part a q
  letI := DataKeys.part a q'
  obtain ⟨κ₀, hκ, hg⟩ := Building.exists_partsEquiv f (DataKeys.carries a q' q hq' f)
  choose g hg using hg
  let κ : q'.floorPieces ≃ q.floorPieces := Equiv.ofBijective κ₀ hκ
  have hcls : ∀ c, DataKeys.key a q' c = DataKeys.key a q (κ c) := fun c => (DataKeys.key_iso a q' q hq' f c (κ c) (g c) (hg c)).symm
  have h' : IsCollarAt stdRho q' (fun c => (𝒟 (DataKeys.key a q (κ c))).d) (fun c => (𝒟 (DataKeys.key a q (κ c))).Λ) Λ := by
    have e1 : (fun c => (𝒟 (DataKeys.key a q' c)).d) = fun c => (𝒟 (DataKeys.key a q (κ c))).d := funext fun c => by rw [hcls c]
    have e2 : (fun c => (𝒟 (DataKeys.key a q' c)).Λ) = fun c => (𝒟 (DataKeys.key a q (κ c))).Λ := funext fun c => by rw [hcls c]
    unfold IsCollar at h
    rwa [e1, e2] at h
  intro X Xb Φ Φb hX hXb
  filter_upwards [h' X (fun c => Xb (κ c)) (f.trans Φ) (fun c => (g c).trans (Φb (κ c))) hX fun c => hXb _] with σ h1 U hU 𝒩
  let 𝒩' : PieceTest (Xb := fun c => Xb (κ c)) (f.trans Φ) (fun c => (g c).trans (Φb (κ c))) :=
    { m := fun c => 𝒩.m (κ c)
      C := fun c => 𝒩.C (κ c)
      V := fun c => 𝒩.V (κ c)
      compact := fun c => 𝒩.compact _
      off := fun c => 𝒩.off _
      isOpen := fun c => 𝒩.isOpen _
      mem := fun c j y hy s hs => 𝒩.mem (κ c) j y hy s (by
        refine Eq.trans hs (congrArg Φ.φ.φ ?_)
        refine (hg c _).symm.trans (congrArg (q.pieceIncl (κ c)) ?_)
        exact (g c).φ.φ_symm_apply _) }
  filter_upwards [h1 (fun c => U (κ c)) (fun c => hU _) 𝒩'] with L h2
  filter_upwards [h2] with x h3 hx
  obtain ⟨α, Ψ₀, r, hr, β, Ψ, a1, D, a2, a3, a4⟩ := h3 hx
  obtain ⟨r', hr', β', Ψ', D', b1, b2, b3, b4⟩ := Decomposition.exists_renamed_pieces κ (Xb := Xb) (db := fun b => (𝒟 (DataKeys.key a q b)).d) Ψ a2
  refine ⟨α, Ψ₀, r', hr', β', Ψ', b2 U a1, D', b1, fun b j z hz => ?_, fun e => b4 (fun b => (𝒟 (DataKeys.key a q b)).Λ) e _ (a4 e)⟩
  exact b3 (fun b z u => ∀ j, z ∈ 𝒩.C b j → ∃ s ∈ 𝒩.V b j, Ψ₀.φ.φ u = X.pr x s) (fun c z j hz => a3 c j z hz) b z j hz

end SFT
