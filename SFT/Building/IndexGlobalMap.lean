import SFT.Building.IndexGlobal
import SFT.Building.IndexBundleMap

/-!
# The index of the linearized operator of a map with punctures in every component

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Proposition 1.7.1 and §18.3.

* `values_mapBundle`: the bundle `(a, u)^* T(ℝ × Q)` has rank `n`, also at the points of the nodal pairs.
* `mapChern`: its first Chern number relative to the frames at the punctures; `chern_eq_mapChern`: every global frame gives this number.
* **`index_mapBundle_of_punctures`**: `ind = 2n (1 + #N - g_a - #W.D) - n #Γ + Σ_x μ(Φ_{S_x - ε}) + 2 c₁` on the decaying sections. The frame over the punctured surface is not given, it is
  constructed; every component of the surface has to contain a puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop Ambient tanMap)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

/-- **The complex structure of `T(ℝ × Q)`** has rank `n`, for `dim Q = 2n - 1`. -/
theorem isCxMap_aK (q : Q) : Global.IsCxMap (CxE n) (𝒜.aK (Φ q)) := by
  refine ⟨fun v => by rw [𝒜.aK_aK, 𝒜.aP_aK], ?_⟩
  let T : ℝ × E →ₗ[ℝ] ℝ × (ι → ℝ) := LinearMap.prodMap LinearMap.id (tanMap E Φ q : E →ₗ[ℝ] ι → ℝ)
  have hT : Injective T := fun v w hvw => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
    exact Prod.ext h1 (𝒜.injective_tan q h2)
  have e : LinearMap.range (𝒜.aK (Φ q) : ℝ × (ι → ℝ) →ₗ[ℝ] ℝ × (ι → ℝ)) = LinearMap.range T := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨b, ξ, h1⟩ := 𝒜.exists_tv_of (𝒜.aP_aK (q := q) w)
      exact ⟨(b, ξ), h1.symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨-𝒜.aK (Φ q) (T w), ?_⟩
      change 𝒜.aK (Φ q) (-𝒜.aK (Φ q) (T w)) = T w
      rw [map_neg, 𝒜.aK_aK, neg_neg]
      exact 𝒜.aP_tv w.1 w.2
  have h1 := LinearMap.finrank_range_of_inj hT
  rw [e, h1, finrank_prod, finrank_self, H.dim, finrank_euclideanSpace_fin]
  have := H.one_le
  omega

theorem values_mapBundle : Global.Values (CxE n) (mapBundle 𝒜 h) where
  cx _ _ := isCxMap_aK 𝒜 _
  lim x hx hΓ := by
    obtain ⟨φ, h1, h2⟩ := h.lim_node 𝒜 hx hΓ
    exact ⟨φ, h1, fun k m _ => h2 𝒜.contDiff_aK k m⟩
  pair x y hxy := by rw [mapBundle_K, mapBundle_K, h.pair x y hxy]

/-- **The first Chern number of `(a, u)^* T(ℝ × Q)`** relative to the frames at the punctures. -/
def mapChern [Fintype W.Γ] (𝓕 : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u)) (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) : ℤ :=
  ((values_mapBundle 𝒜 h).exists_globalFrame 𝓕 hc).some.chern

/-- **It does not depend on the global frame.** -/
theorem chern_eq_mapChern [Nonempty X.S] [Fintype W.Γ] {𝓕 : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u)} (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x)
    (𝒢 : GlobalFrame (CxE n) 𝓕) : 𝒢.chern = mapChern 𝒜 h 𝓕 hc :=
  GlobalFrame.chern_eq (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) _ _

/-- **The index of the linearized Cauchy–Riemann operator on the decaying sections**, if every component of the surface contains a puncture. `S_x` are the loops of the operator in the frames `𝓕` at
the punctures. -/
theorem index_mapBundle_of_punctures [Nonempty X.S] [Fintype W.Γ] (𝓕 : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u)) (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x)
    {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ) {D : ScOperator (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 h).sp ℓ hℓ)}
    (hD : ∀ m v y, (mapBundle 𝒜 h).ev hℓ m y (D m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    {ε : ℝ} (hε : 0 < ε) (hε' : ∀ x ∈ W.Γ, ε < W.w (m + 1) x) :
    (D m).IsFredholm ∧ fredholmIndex (D m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - n * W.Γ.ncard + ∑ x, czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε + 2 * mapChern 𝒜 h 𝓕 hc :=
  index_mapBundle 𝒜 h ((values_mapBundle 𝒜 h).exists_globalFrame 𝓕 hc).some m hD hε hε'

end SFT.EndSystem.EndBundle
