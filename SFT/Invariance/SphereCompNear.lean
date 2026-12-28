import SFT.Invariance.SphereParts
import SFT.Invariance.PartsNear

/-!
# The parts of the solutions near `p`, each together with the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18.

Let `p` be a product of solutions with a marked sphere `c`, and `α` a building near `p` with one floor, `Λ(α, e) > 0`, `∂̄α = s e`. The parts `α_i = b_i ⊔ c` of `α` have the sphere in common, so they are not the parts of a partition of `α`.

* `exists_partsNear_of_collar`: every part of `α` with one floor is near a part of `p`, in the norm of the chart; `s` is arbitrary, so this holds for all `t ∈ [0, 1]` at once.
* **`compNear_of_collar`**: the parts `α_i` are near parts of `p` which contain the marked points of the sphere, by isomorphisms which are compatible with the inclusions.
* **`comp_mem_of_collar`**: if for every part `P` of `p` an open set `N_P` of the space of buildings contains the class of `P`, then for `α` near `p` the class of every `α_i` lies in some `N_P`, where `P` contains the marked points of the sphere and belongs to the same class of buildings as `α_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]

variable {K : Type} [DataKeys δ K] {R : CRRep δ} {𝒟 : K → ClassData δ} {a : K} {p : Building H 3 (δ.δ 0).δ} {t : ℝ} {Λ : FormSpace δ → ℚ≥0}

/-- **All parts of the solutions near `p` are near parts of `p`.** Let `p` be a product of solutions, and `Λ` given by the collar formula near `p`. There is a full chart `X` at `p`, such that for every finite family of parts of `p` with charts, neighbourhoods and tests which contains all parts, and `x` near the centre with `∂̄Ψ(x) = s e`, `Λ(e) > 0`:
every part `S` of `Ψ(x)` with one floor is near a part `P` of the family; if `S` contains the marked points of the sphere, then so does `P`. -/
theorem exists_partsNear_of_collar (hn : 2 ≤ n) (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 a) (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a) (hΛ : IsCollar stdRho 𝒟 a p Λ) :
    ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull ∧ ∀ 𝒞 : PartCover Φ p.cls, ∀ᶠ r in 𝓝 X.center, ∀ hr : r ∈ X.O,
      (∃ (s : ℝ) (e : (X.glued r hr).Forms), 0 < Λ (formClass (X.glued r hr) e) ∧ (X.glued r hr).cr = s • e) →
      ∀ (S : Set (X.glued r hr).dom.S) (m : ℕ) (hS : (X.glued r hr).data.IsPart S m m), ∃ i, ((X.glued r hr).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (𝒞.partChart i).Near hr hS := by
  obtain ⟨X, Φ, ℓ₀, x1, x2, x3⟩ := exists_vanish_of_collar hE hU hc h𝒟 hp hΛ
  refine ⟨X, Φ, x1, fun 𝒞 => ?_⟩
  filter_upwards [x3, partsNear_of_holOff hn (mem_prodSols.1 hp).2.2.1 𝒞 ℓ₀] with r h1 h2 hr ⟨s, e, he, hs⟩
  obtain ⟨h3, h4⟩ := h1 hr e he
  have h5 : ∀ S : Set X.Srf.S, VanishesOn (p := ⟨r, hr⟩) S e.down → VanishesOn (p := ⟨r, hr⟩) S (X.glued r hr).cr.down := fun S h ζ hζ => by
    have h6 := congrArg (fun e : (X.glued r hr).Forms => e.down.1 ζ) hs
    exact h6.trans ((congrArg (s • ·) (h ζ hζ)).trans (smul_zero _))
  exact h2 hr (h5 _ h3) (h5 _ h4)

/-- **The parts `α_i = b_i ⊔ c` of the solutions `α` near `p` are near parts `p_i` of `p`**, in the norm of the charts, for all `t ∈ [0, 1]` at once. The part `p_i` contains the marked points of the sphere of `p`. -/
theorem compNear_of_collar (hn : 2 ≤ n) (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 a) (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a) (hΛ : IsCollar stdRho 𝒟 a p Λ) :
    ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull ∧ ∀ 𝒞 : PartCover Φ p.cls, ∀ᶠ r in 𝓝 X.center, ∀ (hr : r ∈ X.O) (h : (X.glued r hr).IsMarked) (ht : (X.glued r hr).data.top = 0),
      (∃ (s : ℝ) (e : (X.glued r hr).Forms), 0 < Λ (formClass (X.glued r hr) e) ∧ (X.glued r hr).cr = s • e) →
      ∀ i, ∃ j, p.data.sphereMark ⊆ (𝒞.P j).W ∧ (𝒞.partChart j).Near hr (isPart_withSphere h ht i) := by
  obtain ⟨X, Φ, x1, x2⟩ := exists_partsNear_of_collar hn hE hU hc h𝒟 hp hΛ
  refine ⟨X, Φ, x1, fun 𝒞 => ?_⟩
  filter_upwards [x2 𝒞] with r h1 hr h ht hs i
  obtain ⟨j, h2, h3⟩ := h1 hr hs _ 0 (isPart_withSphere h ht i)
  exact ⟨j, h2 ((mark_subset_sphereIdx h).trans subset_union_right), h3⟩

/-- **The classes of the parts `α_i = b_i ⊔ c` of the solutions near `p`.** For every part `P` of `p` let `N_P` be an open set of the space of buildings which contains the class of `P`. Then for all solutions `α` near `p` with one floor, every `α_i` lies in a set `N_P`, where `P` contains the marked points of the sphere and has the same class as `α_i`. -/
theorem comp_mem_of_collar (hn : 2 ≤ n) (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 a) (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a) (hΛ : IsCollar stdRho 𝒟 a p Λ)
    (N : PartData p → Set (BldSpace δ)) (hN : ∀ P, IsOpen (N P)) (hN' : ∀ P, p.data.sphereMark ⊆ P.W → buildingClass δ P.y ∈ N P) :
    ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ V → (∃ (s : ℝ) (e : α.Forms), 0 < Λ (formClass α e) ∧ α.cr = s • e) →
      ∀ i, ∃ P : PartData p, p.data.sphereMark ⊆ P.W ∧ (comp h ht i).cls = P.y.cls ∧ buildingClass δ (comp h ht i) ∈ N P := by
  obtain ⟨X, Φ, hX, key⟩ := exists_partsNear_of_collar hn hE hU hc h𝒟 hp hΛ
  let N₁ : PartData p → Set (BldSpace δ) := fun P => N P ∩ classSet δ P.y.cls
  have hN₁ : ∀ P, IsOpen (N₁ P) := fun P => (hN P).inter (isClopen_classSet _).2
  have hN₂ : ∀ P, p.data.sphereMark ⊆ P.W → buildingClass δ P.y ∈ N₁ P := fun P hP => ⟨hN' P hP, (π_mem_classSet (P.y, none)).2 rfl⟩
  obtain ⟨𝒞, h𝒞⟩ := exists_partCover Φ p.cls (mem_prodSols.1 hp).2.2.1 (fun P Xc _ => {r | Xc.IsFull → p.data.sphereMark ⊆ P.W → ∀ hr : r ∈ Xc.O, buildingClass δ (Xc.glued r hr) ∈ N₁ P}) (fun P Xc Φc => by
    by_cases h1 : Xc.IsFull ∧ p.data.sphereMark ⊆ P.W
    · obtain ⟨Φ', -⟩ := Xc.exists_isoCenter
      filter_upwards [h1.1.eventually_class_mem (hN₁ P) (by rw [← buildingClass_eq.2 ⟨Φc.trans Φ'.symm⟩]; exact hN₂ P h1.2)] with r h2 _ _ hr
      exact h2 hr
    · exact univ_mem' fun r h2 h3 => absurd ⟨h2, h3⟩ h1) fun _ _ _ => NearTest.empty _ _ _ _
  obtain ⟨V, v1, v2, v3⟩ := exists_open_member hX Φ (key 𝒞)
  refine ⟨V, v1, v2, fun α h ht hα ⟨s, e, he, hs⟩ i => ?_⟩
  obtain ⟨x, h1, hx, ⟨f⟩⟩ := v3 α hα
  have hS := isPart_image f (isPart_withSphere h ht i)
  obtain ⟨j, j1, r, hr, G, hrU, -⟩ := h1 hx ⟨s, f.actCLE e, by rwa [formClass_iso], by rw [← Building.actCLE_cr f, hs, map_smul]⟩ _ 0 hS
  obtain ⟨g, -⟩ := exists_iso_isPart f (isPart_withSphere h ht i) hS rfl
  have hm : p.data.sphereMark ⊆ (𝒞.P j).W := j1 (by rw [← f.sphereMark]; exact image_mono ((mark_subset_sphereIdx h).trans subset_union_right))
  have hrU' : r ∈ 𝒞.U j := hrU
  rw [(h𝒞 j).1] at hrU'
  have h2 := hrU' (𝒞.full j) hm hr
  have h3 : buildingClass δ (comp h ht i) = buildingClass δ ((𝒞.Xc j).glued r hr) := buildingClass_eq.2 ⟨g.trans G.symm⟩
  rw [← h3] at h2
  exact ⟨𝒞.P j, hm, (π_mem_classSet (comp h ht i, none)).1 h2.2, h2.1⟩

end SFT
