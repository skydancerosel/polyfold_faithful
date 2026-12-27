import SFT.Perturbation.ProductPositionPairs
import SFT.Building.DropCylinderChain

/-!
# The linearized equation on the trivial cylinders of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `Building.ZeroOnCyl`: the form is `0` on the trivial cylinders;
* **`Building.exists_cyl_solution`**: if `(a, u)` is `J̃`-holomorphic on a trivial cylinder `U` of the building `α`, then for every form `ε ∈ μ(α)` there are asymptotic constants at both ends and a section over `U`, of class `(3, δ₀)`, which the linearized operator over `U`
  carries to `ε|_U` (regularity of the trivial cylinders, on the level `0`);
* `Building.CylDatum`: a trivial cylinder of `α` with asymptotic constants and a section over it, `CylDatum.IsValue`: a family of values at the points of the trivial cylinders is the value of the linearized operator over this cylinder, and `0` on the others;
  **`Building.exists_cylData`**: for every form `ε ∈ μ(α)` finitely many such data have values with the sum `ε`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface EndSystem.EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- **The form vanishes on the trivial cylinders of the building.** -/
def ZeroOnCyl (e : α.mu δ 0) : Prop := ∀ z, α.data.IsTrivialCyl z → e.1 z = 0

/-- `(a, u)` is `J̃`-holomorphic at a point where `½(Tũ + J̃ Tũ j)` vanishes. -/
theorem holomorphicAt_of_crSection_eq_zero {y : α.dom.S} (h : α.crSection δ y = 0) (h1 : y ∉ α.data.punct) (h2 : y ∉ α.dom.nodalPts) (v : E2) :
    α.dom.tmap α.data.a α.data.u y (α.dom.j.J y v) = J.Jtilde (α.data.u y) (α.dom.tmap α.data.a α.data.u y v) := by
  have h3 := crSection_apply (d := δ) h1 h2 v
  rw [h] at h3
  have h4 := (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)).1 h3.symm
  have h5 : ∀ v, J.Jtilde (α.data.u y) (J.Jtilde (α.data.u y) v) = -v := J.toCylJ.sq _
  rw [eq_neg_of_add_eq_zero_left h4, map_neg, h5, neg_neg]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- No nodal pair without interface has a point on a trivial cylinder. -/
theorem isSaturated_cyl {x : α.dom.S} (ht : α.data.IsTrivialCyl x) {U : Opens α.dom.S} (hx : (U : Set α.dom.S) = connectedComponent x) : (α.ends δ).IsSaturated U := fun y y' hyy hy => by
  exfalso
  obtain ⟨-, z, hz, z', hz', -, hsp, -⟩ := id ht
  have h2 : y ∈ α.data.special ∩ connectedComponent x := ⟨Or.inr ⟨_, hyy.1, Sym2.mem_mk_left _ _⟩, hx ▸ hy⟩
  rw [hsp] at h2
  refine hyy.2 y (Sym2.mem_mk_left _ _) ?_
  rcases h2 with rfl | h2
  · exact Or.inl hz
  · rw [mem_singleton_iff.1 h2]; exact Or.inr hz'

/-- **The linearized equation on a trivial cylinder has a solution for every form.** -/
theorem exists_cyl_solution [CompactSpace Q] (hl : ∀ m, α.IsLevel δ m) (h0 : ∀ z, α.data.IsTrivialCyl z → α.crSection δ z = 0) {x : α.dom.S} (ht : α.data.IsTrivialCyl x) {U : Opens α.dom.S} (hU : IsClosed (U : Set α.dom.S))
    (hx : (U : Set α.dom.S) = connectedComponent x) [Fintype ((α.ends δ).restr U hU).Γ] (D : PunctChoice ((α.ends δ).restr U hU) J (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y))) (ε : α.mu δ 0) :
    ∃ (h : ((α.ends δ).restr U hU).IsSmoothCylMap J.Jtilde (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y)))
      (q : ((ScBanach.const (((α.ends δ).restr U hU).Γ → ℝ × ℝ)).prod (sec (isMatched_mapBundle 𝒜 h) 3 (by norm_num))) 0),
      ∀ y, (mapBundle 𝒜 h).ev le_rfl 0 y ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) le_rfl 0 q) = hatV E Φ (α.data.u (pval hU y)) ∘L ε.1 (pval hU y) := by
  have hU' : ∀ y ∈ U, α.data.IsTrivialCyl y := fun y hy => (BuildingData.isTrivialCyl_congr (connectedComponent_eq (show y ∈ connectedComponent x from hx ▸ hy))).1 ht
  obtain ⟨h, hh⟩ := cyl_regular_component 𝒜 hl ht hU hx (fun y hy h1 h2 => holomorphicAt_of_crSection_eq_zero (h0 y (hU' y hy)) h1 h2) D
  have hsat := isSaturated_cyl ht hx
  have h1 : (fun y => ε.1 (pval hU y)) ∈ ((α.ends δ).restr U hU).along J.Jtilde (fun y => α.data.u (pval hU y)) 2 0 := EndSystem.comp_pval_mem_along (fun y => EndSystem.pts_restr hsat) (fun _ _ => rfl) ε.2
  obtain ⟨η, hη⟩ := (mapBundle 𝒜 h).exists_form (hℓ := le_rfl) ((mem_forms_map_iff 𝒜 h le_rfl).2 h1)
  obtain ⟨q, hq⟩ := (hh le_rfl 0).1 η
  exact ⟨h, q, fun y => by rw [hq]; exact hη y⟩

/-- The points of the trivial cylinders of a building. -/
abbrev CylPt (α : Building H 3 (δ.δ 0).δ) : Type := {z : α.dom.S // α.data.IsTrivialCyl z}

variable (α) in
/-- **A field along one trivial cylinder**: a component `U` of the domain which is a trivial cylinder, asymptotic constants at both ends and a section of class `(3, δ₀)` over `U`. -/
structure CylDatum where
  x₀ : α.dom.S
  triv : α.data.IsTrivialCyl x₀
  U : Opens α.dom.S
  closed : IsClosed (U : Set α.dom.S)
  comp : (U : Set α.dom.S) = connectedComponent x₀
  fin : Fintype ((α.ends δ).restr U closed).Γ
  D : PunctChoice ((α.ends δ).restr U closed) J (fun y => α.data.a (pval closed y)) (fun y => α.data.u (pval closed y))
  h : ((α.ends δ).restr U closed).IsSmoothCylMap J.Jtilde (fun y => α.data.a (pval closed y)) (fun y => α.data.u (pval closed y))
  q : ((ScBanach.const (((α.ends δ).restr U closed).Γ → ℝ × ℝ)).prod (sec (isMatched_mapBundle 𝒜 h) 3 (by norm_num))) 0

variable {𝒜}

/-- The value of the linearized operator over `U` at a point of `U`. -/
def CylDatum.val (d : CylDatum α 𝒜) (y : (α.dom.part d.U d.closed).S) : E2 →L[ℝ] ℝ × (ι → ℝ) :=
  letI := d.fin
  (mapBundle 𝒜 d.h).ev le_rfl 0 y ((d.D.fields 𝒜 d.h).crFull (isMatched_mapBundle 𝒜 d.h) (isZeroOrder_mapTerm 𝒜 d.h) le_rfl 0 d.q)

/-- **The family `F` consists of the values of the linearized operator** at the constants and the section of the datum on `U`, and is `0` on the other trivial cylinders. -/
def CylDatum.IsValue (d : CylDatum α 𝒜) (F : CylPt α → E2 →L[ℝ] ℝ × (ι → ℝ)) : Prop :=
  (∀ z y, pval d.closed y = z.1 → F z = d.val y) ∧ ∀ z, z.1 ∉ d.U → F z = 0

/-- **On the trivial cylinders every form is a finite sum of values of the linearized operators.** -/
theorem exists_cylData [CompactSpace Q] (hl : ∀ m, α.IsLevel δ m) (h0 : ∀ z, α.data.IsTrivialCyl z → α.crSection δ z = 0) (ε : α.mu δ 0) :
    ∃ (I : Type) (_ : Fintype I) (d : I → CylDatum α 𝒜), ∀ F : I → CylPt α → E2 →L[ℝ] ℝ × (ι → ℝ), (∀ i, (d i).IsValue (F i)) → ∀ z, ∑ i, F i z = hatV E Φ (α.data.u z.1) ∘L ε.1 z.1 := by
  classical
  have : Finite (ConnectedComponents α.dom.S) := inferInstance
  let I := {C : ConnectedComponents α.dom.S // ∃ x, α.data.IsTrivialCyl x ∧ (x : ConnectedComponents α.dom.S) = C}
  have hI : Fintype I := Fintype.ofFinite I
  have key : ∀ i : I, ∃ d : CylDatum α 𝒜, (∀ z, z ∈ d.U ↔ (z : ConnectedComponents α.dom.S) = i.1) ∧ ∀ y, d.val y = hatV E Φ (α.data.u (pval d.closed y)) ∘L ε.1 (pval d.closed y) := by
    rintro ⟨C, x, hx, rfl⟩
    let U : Opens α.dom.S := ⟨connectedComponent x, isOpen_connectedComponent⟩
    have hU : IsClosed (U : Set α.dom.S) := isClosed_connectedComponent
    have hfin : Fintype ((α.ends δ).restr U hU).Γ := ((α.ends δ).restr U hU).finite.fintype
    obtain ⟨D⟩ := nonempty_punctChoice ((isSmoothCylMap hl).restr (isSaturated_cyl hx rfl : (α.ends δ).IsSaturated U))
    obtain ⟨h, q, hq⟩ := exists_cyl_solution 𝒜 hl h0 hx hU rfl D ε
    exact ⟨⟨x, hx, U, hU, rfl, hfin, D, h, q⟩, fun z => ConnectedComponents.coe_eq_coe'.symm, hq⟩
  choose d hd hd' using key
  refine ⟨I, hI, d, fun F hF z => ?_⟩
  let i₀ : I := ⟨(z.1 : ConnectedComponents α.dom.S), z.1, z.2, rfl⟩
  rw [Finset.sum_eq_single i₀ (fun i _ hi => (hF i).2 z fun hz => hi (Subtype.ext ((hd i z.1).1 hz).symm)) fun h => absurd (Finset.mem_univ _) h]
  obtain ⟨y, hy⟩ := exists_pval (hU := (d i₀).closed) ((hd i₀ z.1).2 rfl)
  rw [(hF i₀).1 z y hy, hd' i₀ y, hy]

end Building

end SFT
