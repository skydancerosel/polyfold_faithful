import SFT.Perturbation.DecompositionFamily

/-!
# Representatives along the transition from a family into a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 12; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19 and §3.6.

Let `C : FamChange A X'` be the transition from a uniformizing family `A` of the domain of a building into a chart `X'`, and `Ψ_p` the isomorphisms over it (`FamChange.eventually_iso`).  The transport of forms
along `Ψ_p`, in both directions, uses only the following facts.  In the parameters `θ(p) = (ã(p), v, x(p))` the points `Ψ_p[y]` and `Ψ_p⁻¹[q]` have smooth representatives, in a neighbourhood of a point which is not nodal, and
in the discs at a nodal pair with parameter `0` the isomorphisms have the normal form `z ↦ z exp(A(θ) + U(θ, z, ã/z))`.  The pieces of the surfaces need not be connected.

* `FamChange.over_iff`: the condition `Over` in terms of `φ_p`.
* **`FamChange.exists_rep`**, **`FamChange.exists_rep_symm`**: the representatives of `Ψ_p[y]` and `Ψ_p⁻¹[q]`.
* **`FamChange.exists_neck`**, **`FamChange.exists_neck_symm`**: the normal forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

variable {A : CenterFam δ} {X' : ChartData δ}

namespace FamChange

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')} (C : FamChange A X' hp' Φ₀)

/-- The parameter `τ(p)` of the germ on the piece `c`. -/
abbrev tauAt (p : A.Sp 0) (c : A.I) := C.D.tau X'.K (p, C.M.x p) c

/-- **Corresponding points**: `Ψ[y] = [q]` for all isomorphisms `Ψ` over `f`. -/
def Rel (p : A.Sp 0) (y : (NodedSurface.sigma A.Y).S) (q : (NodedSurface.sigma X'.Y).S) : Prop :=
  ∀ (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ → Ψ.φ.φ (A.pr p y) = X'.pr (C.f p) q

variable {C}

/-- **The isomorphisms over `f`** in terms of the maps `φ_p`. -/
theorem over_iff {p : A.Sp 0} {hp : p ∈ A.O} {hq : C.f p ∈ X'.O} {Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)} (h : C.Over hp hq Ψ) (hU : p ∈ C.M.U) (c : A.I) (y : (A.Y c).S) (q : (X'.Y (C.D.e c)).S) :
    Ψ.φ.φ (A.pr p ⟨c, y⟩) = X'.pr (C.f p) ⟨C.D.e c, q⟩ ↔ (C.D.g c).φ (C.tauAt p c) ((A.𝓕.S.G c).𝒟.proj (A.𝓕.T.plumb (A.𝓕.parO p) c) y) = C.M.tgtPr p c q := by
  have h1 := PtGerm.inv_apply (C.D.g c) (C.M.germ p hU _ (C.M.mem_V p hU) c)
  refine (h c y q).trans ⟨fun e => ?_, fun e => ?_⟩
  · exact (congrArg _ e.symm).trans (h1.2 _)
  · exact (congrArg _ e.symm).trans (h1.1 _)

variable (C)

/-- **The points `Ψ_p[y]` have smooth representatives** near a point `y₀` which is used for the glued surface and is not nodal. -/
theorem exists_rep {p₁ : A.Sp 0} (hU : p₁ ∈ C.M.U) (c : A.I) {y₀ : (A.Y c).S} (hy : y₀ ∈ (A.𝓕.S.G c).𝒟.dom (A.𝓕.T.plumb (A.𝓕.parO p₁) c)) (hn : y₀ ∉ nodalPts (A.Y c)) :
    ∃ G : C.D.WSp c × (A.Y c).S → (X'.Y (C.D.e c)).S, (∀ᶠ z in 𝓝 (C.M.theta p₁ c, y₀), ContMDiffAt (𝓘(ℝ, C.D.WSp c).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G z) ∧ G (C.M.theta p₁ c, y₀) ∉ nodalPts (X'.Y (C.D.e c)) ∧
      ∀ᶠ z in 𝓝 (p₁, y₀), G (C.M.theta z.1 c, z.2) ∈ (X'.𝓕.S.G (C.D.e c)).𝒟.dom ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt z.1 c))) ∧
        C.Rel z.1 ⟨c, z.2⟩ ⟨C.D.e c, G (C.M.theta z.1 c, z.2)⟩ := by
  obtain ⟨G, a1, a2, a3⟩ := (C.M.smoothIsoAt_theta hU c).lifts y₀ hy hn
  refine ⟨G, a1, a2, ?_⟩
  filter_upwards [a3, (continuous_fst.tendsto (p₁, y₀)).eventually (C.M.isOpen_U.mem_nhds hU)] with z h1 h2
  exact ⟨h1.1, fun hp hq Ψ h => (over_iff h h2 c _ _).2 h1.2.symm⟩

/-- **The points `Ψ_p⁻¹[q]` have smooth representatives** near a point `q₀` which is used for the glued surface and is not nodal. -/
theorem exists_rep_symm {p₁ : A.Sp 0} (hU : p₁ ∈ C.M.U) (c : A.I) {q₀ : (X'.Y (C.D.e c)).S} (hy : q₀ ∈ (X'.𝓕.S.G (C.D.e c)).𝒟.dom ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt p₁ c))))
    (hn : q₀ ∉ nodalPts (X'.Y (C.D.e c))) :
    ∃ G : C.D.WSp c × (X'.Y (C.D.e c)).S → (A.Y c).S, (∀ᶠ z in 𝓝 (C.M.theta p₁ c, q₀), ContMDiffAt (𝓘(ℝ, C.D.WSp c).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G z) ∧ G (C.M.theta p₁ c, q₀) ∉ nodalPts (A.Y c) ∧
      ∀ᶠ z in 𝓝 (p₁, q₀), G (C.M.theta z.1 c, z.2) ∈ (A.𝓕.S.G c).𝒟.dom (A.𝓕.T.plumb (A.𝓕.parO z.1) c) ∧
        C.Rel z.1 ⟨c, G (C.M.theta z.1 c, z.2)⟩ ⟨C.D.e c, z.2⟩ := by
  obtain ⟨G, a1, a2, a3⟩ := (C.M.smoothIsoAt_theta hU c).lifts' q₀ hy hn
  exact ⟨G, a1, a2, a3.mono fun z h1 => ⟨h1.1, fun hp hq Ψ h => (h c _ _).2 h1.2.symm⟩⟩

/-- **The normal form of `Ψ_p` in the disc at a nodal point `x`** whose parameter is `0` at `p₁`: `[z] ↦ [z exp(A(θ) + U(θ, z, ã_x/z))]`, and `ã'_y = ã_x exp B(θ)`. -/
theorem exists_neck {p₁ : A.Sp 0} (hU : p₁ ∈ C.M.U) (c : A.I) (x : nodalPts (A.Y c)) (hx : (A.𝓕.T.plumb (A.𝓕.parO p₁) c).at' x = 0) :
    ∃ (y : nodalPts (X'.Y (C.D.e c))) (a b : C.D.WSp c → ℂ) (u : C.D.WSp c × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 (C.M.theta p₁ c), ContDiffAt ℝ ∞ a w) ∧ (∀ᶠ w in 𝓝 (C.M.theta p₁ c), ContDiffAt ℝ ∞ b w) ∧
      (∀ᶠ z in 𝓝 (C.M.theta p₁ c, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ u z) ∧ (∀ w, u (w, 0) = 0) ∧
      ∀ᶠ p in 𝓝 p₁, ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt p c))).at' y = (A.𝓕.T.plumb (A.𝓕.parO p) c).at' x * Complex.exp (b (C.M.theta p c)) ∧
        ∀ z : ℂ, ‖z‖ < ρ → ((A.𝓕.T.plumb (A.𝓕.parO p) c).at' x ≠ 0 → ‖(A.𝓕.T.plumb (A.𝓕.parO p) c).at' x‖ / ρ < ‖z‖) →
            ‖neckFactor a u (C.M.theta p c) ((A.𝓕.T.plumb (A.𝓕.parO p) c).at' x) z‖ < 1 ∧
            C.Rel p ⟨c, (A.𝓕.S.G c).𝒟.pt x z⟩ ⟨C.D.e c, (X'.𝓕.S.G (C.D.e c)).𝒟.pt y (neckFactor a u (C.M.theta p c) ((A.𝓕.T.plumb (A.𝓕.parO p) c).at' x) z)⟩ := by
  obtain ⟨y, ⟨a, b, u, ρ, h1, h2, h3, h4, h5, h6, -, h7⟩, -⟩ := (C.M.smoothIsoAt_theta hU c).nodes x hx
  refine ⟨y, a, b, u, ρ, h1, h2, h3, h4, h5, h6, ?_⟩
  filter_upwards [h7, C.M.isOpen_U.mem_nhds hU] with p k1 k2
  exact ⟨k1.1, fun z hz hz' => ⟨(k1.2 z hz hz').2.1, fun hp hq Ψ h => (over_iff h k2 c _ _).2 (k1.2 z hz hz').2.2.2⟩⟩

/-- **The normal form of `Ψ_p⁻¹` in the disc at a nodal point `y`** of the chart whose parameter is `0` at `p₁`. -/
theorem exists_neck_symm {p₁ : A.Sp 0} (hU : p₁ ∈ C.M.U) (c : A.I) (y : nodalPts (X'.Y (C.D.e c))) (hy : ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt p₁ c))).at' y = 0) :
    ∃ (x : nodalPts (A.Y c)) (a b : C.D.WSp c → ℂ) (u : C.D.WSp c × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 (C.M.theta p₁ c), ContDiffAt ℝ ∞ a w) ∧ (∀ᶠ w in 𝓝 (C.M.theta p₁ c), ContDiffAt ℝ ∞ b w) ∧
      (∀ᶠ z in 𝓝 (C.M.theta p₁ c, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ u z) ∧ (∀ w, u (w, 0) = 0) ∧
      ∀ᶠ p in 𝓝 p₁, (A.𝓕.T.plumb (A.𝓕.parO p) c).at' x = ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt p c))).at' y * Complex.exp (b (C.M.theta p c)) ∧
        ∀ z : ℂ, ‖z‖ < ρ → (((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt p c))).at' y ≠ 0 → ‖((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt p c))).at' y‖ / ρ < ‖z‖) →
            ‖neckFactor a u (C.M.theta p c) (((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt p c))).at' y) z‖ < 1 ∧
            C.Rel p ⟨c, (A.𝓕.S.G c).𝒟.pt x (neckFactor a u (C.M.theta p c) (((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt p c))).at' y) z)⟩ ⟨C.D.e c, (X'.𝓕.S.G (C.D.e c)).𝒟.pt y z⟩ := by
  obtain ⟨x, ⟨a, b, u, ρ, h1, h2, h3, h4, h5, h6, -, h7⟩, -⟩ := (C.M.smoothIsoAt_theta hU c).nodes' y hy
  refine ⟨x, a, b, u, ρ, h1, h2, h3, h4, h5, h6, ?_⟩
  filter_upwards [h7] with p k1
  exact ⟨k1.1, fun z hz hz' => ⟨(k1.2 z hz hz').2.1, fun hp hq Ψ h => (h c _ _).2 (k1.2 z hz hz').2.2.2⟩⟩

end FamChange

end SFT.Perturbation
