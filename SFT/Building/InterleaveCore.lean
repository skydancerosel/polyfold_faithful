import SFT.Perturbation.ProductPositionExt
import SFT.Building.RestrictTransition

/-!
# Interleaving: maps on a building from maps on its parts

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, Theorem 3.12, Lecture 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3.

A building `B` contains disjoint buildings `C_c`; each is the building of the floors of a part of `B` which are not dropped (`BuildingData.IsDrop`).

* `BuildingData.IsDrop.exists_extE`: the extension by `0` from `C` to `B` is an sc-operator on the spaces `H_σ`.
* **`exists_core_sum`**: if maps `x^c_i` on `C_c` and maps `y_i` on `B` converge, then the maps which are `x^c_i` on the image of `C_c` and `y_i` off all these images converge.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

namespace BuildingData.IsDrop

variable {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {W : Set (NodedSurface.sigma Y).S} {l m : ℕ}

/-- **Extension of the maps by `0`** from the building of the floors which are not dropped. -/
theorem exists_extE (hD : IsDrop B W m C e) (hW : B.IsRange W l m) (hC : C.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) :
    ∃ T : ScOperator ((endSystem δ hC).sp (ℝ × RN N) 3 (by norm_num)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)),
      (∀ m v y, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) m (e y) (T m v) = (endSystem δ hC).ev (ℝ × RN N) (by norm_num) m y v) ∧ ∀ m v, ∀ x ∉ Set.range e, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) m x (T m v) = 0 :=
  have hR := hD.isRestr hW hB hC
  (hR.embCompat hC hB).exists_extOp (fun y => (hR.punct y).1)
    (by
      rintro x y hxy ⟨x, rfl⟩
      exact hD.node_mem hW x y ⟨hxy.1, (notMem_punct_of_node hB hxy.1 (hxy.2 _ (Sym2.mem_mk_left _ _))).2⟩)
    (fun x y hxy => by
      have h1 := (hD.node x y).2 ⟨hxy.1, (notMem_punct_of_node hB hxy.1 (hxy.2 _ (Sym2.mem_mk_left _ _))).2⟩
      refine ⟨h1.1, fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact fun h => hxy.2 _ (Sym2.mem_mk_left _ _) ((hR.punct _).2 h)
      · exact fun h => hxy.2 _ (Sym2.mem_mk_right _ _) ((hR.punct _).2 h)) (by norm_num)

end BuildingData.IsDrop

/-- **Maps put together from the parts.** The images of the `C_c` are disjoint. If `x^c_i → x^c_0` and `y_i → y_0`, then the maps `z_i`, equal to `x^c_i` on the image of `C_c` and to `y_i` off all images, converge to the map made in the same way from `x^c_0` and `y_0`. -/
theorem exists_core_sum {K : Type*} [Finite K] {I' : K → Type} [∀ c, Finite (I' c)] {Y' : ∀ c, I' c → NodalSurface 0} {C : ∀ c, BuildingData H (NodedSurface.sigma (Y' c))}
    {e : ∀ c, (NodedSurface.sigma (Y' c)).S → (NodedSurface.sigma Y).S} {W : K → Set (NodedSurface.sigma Y).S} {l m : K → ℕ} (hD : ∀ c, BuildingData.IsDrop B (W c) (m c) (C c) (e c)) (hW : ∀ c, B.IsRange (W c) (l c) (m c))
    (hC : ∀ c, (C c).IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hd : ∀ c c', c ≠ c' → Disjoint (range (e c)) (range (e c'))) (N : ℕ) {ι : Type*} {l' : Filter ι}
    {x : ∀ c, ι → ((endSystem δ (hC c)).sp (ℝ × RN N) 3 (by norm_num)) 0} {x₀ : ∀ c, ((endSystem δ (hC c)).sp (ℝ × RN N) 3 (by norm_num)) 0} (hx : ∀ c, Tendsto (x c) l' (𝓝 (x₀ c)))
    {y : ι → ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0} {y₀ : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0} (hy : Tendsto y l' (𝓝 y₀)) :
    ∃ (z : ι → ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0) (z₀ : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0), Tendsto z l' (𝓝 z₀) ∧
      (∀ i, (∀ c q, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 (e c q) (z i) = (endSystem δ (hC c)).ev (ℝ × RN N) (by norm_num) 0 q (x c i)) ∧
        ∀ q, (∀ c, q ∉ range (e c)) → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (z i) = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (y i)) ∧
      (∀ c q, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 (e c q) z₀ = (endSystem δ (hC c)).ev (ℝ × RN N) (by norm_num) 0 q (x₀ c)) ∧
        ∀ q, (∀ c, q ∉ range (e c)) → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q z₀ = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q y₀ := by
  classical
  have := Fintype.ofFinite K
  have hR := fun c => (hD c).isRestr (hW c) hB (hC c)
  choose T T1 T2 using fun c => (hD c).exists_extE (hW c) (hC c) hB N
  let Φ : (∀ c, ((endSystem δ (hC c)).sp (ℝ × RN N) 3 (by norm_num)) 0) → ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0 → ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0 :=
    fun x y => y + ∑ c, T c 0 (x c - (hR c).compE (hC c) hB N 0 y)
  have k1 : ∀ x y c q, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 (e c q) (Φ x y) = (endSystem δ (hC c)).ev (ℝ × RN N) (by norm_num) 0 q (x c) := fun x y c q => by
    simp only [Φ, map_add, map_sum]
    rw [Finset.sum_eq_single c (fun c' _ hc => T2 c' 0 _ _ (disjoint_right.1 (hd c' c hc) ⟨q, rfl⟩)) (fun h => absurd (Finset.mem_univ c) h), T1, map_sub, (hR c).ev_compE]
    abel
  have k2 : ∀ x y q, (∀ c, q ∉ range (e c)) → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (Φ x y) = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q y := fun x y q hq => by
    simp only [Φ, map_add, map_sum]
    rw [Finset.sum_eq_zero fun c _ => T2 c 0 _ _ (hq c), add_zero]
  refine ⟨fun i => Φ (fun c => x c i) (y i), Φ x₀ y₀, ?_, fun i => ⟨k1 _ _, k2 _ _⟩, k1 _ _, k2 _ _⟩
  exact hy.add (tendsto_finsetSum _ fun c _ => ((T c 0).continuous.tendsto _).comp ((hx c).sub ((((hR c).compE (hC c) hB N 0).continuous.tendsto _).comp hy)))

end SFT
