import GWMemoir.P1CCa3
import GWMemoir.P1NN71
import GWMemoir.P1NN72

/-!
# The neck part of a transition, one neck at a time

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57, and
§3.2, Lemmas 3.14–3.17, for the transitions between the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The neck step on the space `D₂` of pairs of node pairs (`p1ndtD2`), without a reference to a domain
or an atlas.  Let `S` be an sc-Banach space, `a : S → ℂ` a gluing parameter, `ξ : S → D₂` the node
pairs of a section and `P : S → ℂ × W` a parameter map with `b(P s) = a(s)`.  The new node pairs are

  `n_k(s) = Φ(P(s), [Ξ(a(s), ξ(s))]_k)`,  `k = 0, 1`,

where `Ξ` is the change of the target (`p1ndtXi`) and `Φ` the map of Theorem 2.57.  They are
sc-smooth in `s`, also across `a = 0`, and solve the equations of Theorem 2.57.

For the corner chart this applies to each of the two nodes, with the data `p1cc_nk1`,
`p1cc_nk2` and the parameter map of `p1cc_param`.

## Main results

* **`p1cc_nk_sol`**: Theorem 2.57 with its equations for neck coefficients `p1ccNk`.
* `p1ccN`, **`p1ccN_isScSmooth`**, **`p1ccN_solves`**: the neck part.
* **`p1cc_two_necks`**: the data for both nodes of the corner chart near `(0, 0, A₀, B₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist IsCutoff famDom scPair isScDomain_famDom)
open Neck.Trans257

/-! ## 1. Theorem 2.57 for neck coefficients -/

section Sol

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **What Theorem 2.57 gives at the height `h`** for the coefficients `κ₁, κ₂, d₊, d₋` on
`V`: hypotheses `H` with `ε ≤ r`, and an open `O ⊇ {0} × V` on which `Φ` is sc-smooth and solves
its equations. -/
structure p1ccSolAt (b K1 K2 Dp Dm : ℂ × W → ℂ) (M r h ε : ℝ) (V : Set W)
    (H : p1ncLfHyp ε V h b K1 K2 Dp Dm M) (O : Set (ℂ × W)) : Prop where
  ε_le : ε ≤ r
  isOpen : IsOpen O
  sub : O ⊆ (p1ncLfData H).dom
  zero_mem : ∀ v ∈ V, ((0 : ℂ), v) ∈ O
  smooth : IsScSmooth (famDom (scPair δ h0 hmono) O) (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H))
  solves : ∀ q ∈ famDom (scPair δ h0 hmono) O,
    tr257_Solves δ h0 hmono hβ hβ' (h257_α h q.1.1) (b q.1)
      (tr257_cylMap fun z => p1ncLfNp K1 K2 Dp q.1 (z + h))
      (tr257_cylMap fun z => p1ncLfNm K1 K2 Dm q.1 (z - h)) q.2
      (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H) q)

/-- **Theorem 2.57 with its equations for neck coefficients** near `(0, v₀)`. -/
theorem p1cc_nk_sol (hδ : 0 < δ 0) {U : Set (ℂ × W)} {v₀ : W} {k1 k2 Qp Qm : ℂ × W → ℂ}
    (N : p1ccNk U v₀ k1 k2 Qp Qm) :
    ∃ K1 K2 Dp Dm : ℂ × W → ℂ, ∃ M, 0 ≤ M ∧ ∃ r > 0, ball ((0 : ℂ), v₀) r ⊆ U ∧
      (∀ p ∈ ball ((0 : ℂ), v₀) r, K1 p = k1 p ∧ K2 p = k2 p ∧
        Complex.exp (-2 * Real.pi * Dp p) = Qp p ∧ Complex.exp (2 * Real.pi * Dm p) = Qm p ∧
        (Qp p * Qm p, p.1) ∈ p1pmW) ∧
      ∃ h₀, 1 ≤ h₀ ∧ ∀ h, h₀ ≤ h → ∃ ε > 0,
        ∃ H : p1ncLfHyp ε (ball v₀ r) h (p1ccB Qp Qm) K1 K2 Dp Dm M, ∃ O : Set (ℂ × W),
          p1ccSolAt δ h0 hmono hβ hβ' (p1ccB Qp Qm) K1 K2 Dp Dm M r h ε (ball v₀ r) H O := by
  obtain ⟨K1, K2, Dp, Dm, hK1, hK2, -, -, M, hM, r, hr, hrU, hval, hall⟩ := p1cc_hyp N
  obtain ⟨h₀, hh₀, hsol⟩ := p1cc_theorem_2_57_sol δ h0 hmono hβ hβ' hδ
    (isCompact_closedBall v₀ r) ball_subset_closedBall hM hK1 hK2
    (hall (ball v₀ r) isOpen_ball Subset.rfl)
  refine ⟨K1, K2, Dp, Dm, M, hM, r, hr, hrU, hval, h₀, hh₀, fun h hh => ?_⟩
  obtain ⟨ε, hε, hεr, H, O, hO, hOd, hO0, hsm, hs⟩ := hsol h hh
  exact ⟨ε, hε, H, O, hεr, hO, hOd, hO0, hsm, hs⟩

end Sol

/-! ## 2. The neck part -/

section Neck

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
  {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {κ D : ℝ} (hW : P1ndtWt δ κ D)
  {S : ScBanach}

/-- **The neck part** `n_k(s) = Φ(P(s), [Ξ(a(s), ξ(s))]_k)`. -/
def p1ccN (Φ : ((ScBanach.const (ℂ × W)).prod (scPair δ h0 hmono)) 0 → (scPair δ h0 hmono) 0)
    (a : S 0 → ℂ) (ξ : S 0 → (p1ndtD2 δ h0 hmono) 0) (P : S 0 → ℂ × W) (k : Fin 2) (s : S 0) :
    (scPair δ h0 hmono) 0 :=
  Φ (P s, p1nexQk δ h0 hmono k 0 (p1ndtXi hG hβ δ h0 hmono hW (a s, ξ s)))

/-- **The neck part is sc-smooth** where `|a| < 1/2` and `P` has its values in `O`. -/
theorem p1ccN_isScSmooth {U : Set (S 0)} (hU : IsScDomain S U) {O : Set (ℂ × W)} (hO : IsOpen O)
    {Φ : ((ScBanach.const (ℂ × W)).prod (scPair δ h0 hmono)) 0 → (scPair δ h0 hmono) 0}
    (hΦ : IsScSmooth (famDom (scPair δ h0 hmono) O) Φ) {a : S 0 → ℂ}
    (ha : IsScSmooth (F := ScBanach.const ℂ) U a) (ha2 : ∀ s ∈ U, ‖a s‖ < 1 / 2)
    {ξ : S 0 → (p1ndtD2 δ h0 hmono) 0} (hξ : IsScSmooth U ξ) {P : S 0 → ℂ × W}
    (hP : IsScSmooth (F := ScBanach.const (ℂ × W)) U P) (hPO : MapsTo P U O) (k : Fin 2) :
    IsScSmooth U (p1ccN δ h0 hmono hβ hG hW Φ a ξ P k) := by
  have hXi : IsScSmooth U (fun s => p1ndtXi hG hβ δ h0 hmono hW (a s, ξ s)) :=
    (p1ndt_isScSmooth_Xi hG hβ δ h0 hmono hW).comp hU
      (isScDomain_famDom (X := p1ndtD2 δ h0 hmono) p1ndt_isOpen_ball) (ha.scPair hU hξ)
      fun s hs => ha2 s hs
  exact p1nex_isScSmooth_famCompSc hU hO hΦ hP hPO
    (((p1nexQk δ h0 hmono k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hXi
      fun _ _ => mem_univ _)

/-- **The neck part solves the equations of Theorem 2.57** where `b(P s) = a(s)`. -/
theorem p1ccN_solves {b K1 K2 Dp Dm : ℂ × W → ℂ} {M r h ε : ℝ} {V : Set W}
    {H : p1ncLfHyp ε V h b K1 K2 Dp Dm M} {O : Set (ℂ × W)}
    (hs : p1ccSolAt δ h0 hmono hβ hβ' b K1 K2 Dp Dm M r h ε V H O) {a : S 0 → ℂ}
    (ξ : S 0 → (p1ndtD2 δ h0 hmono) 0) {P : S 0 → ℂ × W} {s : S 0} (hP : P s ∈ O)
    (hb : b (P s) = a s) (k : Fin 2) :
    tr257_Solves δ h0 hmono hβ hβ' (h257_α h (P s).1) (a s)
      (tr257_cylMap fun z => p1ncLfNp K1 K2 Dp (P s) (z + h))
      (tr257_cylMap fun z => p1ncLfNm K1 K2 Dm (P s) (z - h))
      (p1nexQk δ h0 hmono k 0 (p1ndtXi hG hβ δ h0 hmono hW (a s, ξ s)))
      (p1ccN δ h0 hmono hβ hG hW (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) a ξ P k s) := by
  have := hs.solves (P s, p1nexQk δ h0 hmono k 0 (p1ndtXi hG hβ δ h0 hmono hW (a s, ξ s))) hP
  rwa [hb] at this

end Neck

/-! ## 3. Both nodes of the corner chart -/

section Two

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-- **The data for both nodes of the corner chart** near `(0, 0, A₀, B₀)`, `A₀ ≠ 0`, at one
common height `h`: with the coefficients of `p1cc_nk1` at `A ∼ B` and those of `p1cc_nk2` at
`B ∼ C`. -/
theorem p1cc_two_necks (hδ : 0 < δ 0) {A₀ : ℂ} (hA : A₀ ≠ 0) (B₀ : ℂ) :
    ∃ K₁ K₂ : Fin 4 → ℂ × p1ccPar → ℂ, ∃ M₁, 0 ≤ M₁ ∧ ∃ M₂, 0 ≤ M₂ ∧ ∃ r > 0, ∃ r' > 0,
      ball ((0 : ℂ), ((0 : ℂ), A₀, B₀)) r ⊆ p1ccU1 mI kI ∧
      ball ((0 : ℂ), ((0 : ℂ), A₀, B₀)) r' ⊆ p1ccU2 mI kI ∧
      (∀ p ∈ ball ((0 : ℂ), ((0 : ℂ), A₀, B₀)) r, K₁ 0 p = p1ccK11 mI kI p ∧ K₁ 1 p = p1ccK12 p ∧
        Complex.exp (-2 * Real.pi * K₁ 2 p) = p1ccQp1 p ∧
        Complex.exp (2 * Real.pi * K₁ 3 p) = p1ccQm1 mI kI p) ∧
      (∀ p ∈ ball ((0 : ℂ), ((0 : ℂ), A₀, B₀)) r', K₂ 0 p = p1ccK21 mI kI p ∧
        K₂ 1 p = p1ccK22 p ∧ Complex.exp (-2 * Real.pi * K₂ 2 p) = p1ccQp2 mI kI p ∧
        Complex.exp (2 * Real.pi * K₂ 3 p) = p1ccQm2 kI p) ∧
      ∃ h₀, 1 ≤ h₀ ∧ ∀ h, h₀ ≤ h → ∃ ε₁ > 0, ∃ ε₂ > 0,
        ∃ H₁ : p1ncLfHyp ε₁ (ball ((0 : ℂ), A₀, B₀) r) h (p1ccB p1ccQp1 (p1ccQm1 mI kI))
          (K₁ 0) (K₁ 1) (K₁ 2) (K₁ 3) M₁,
        ∃ H₂ : p1ncLfHyp ε₂ (ball ((0 : ℂ), A₀, B₀) r') h (p1ccB (p1ccQp2 mI kI) (p1ccQm2 kI))
          (K₂ 0) (K₂ 1) (K₂ 2) (K₂ 3) M₂,
        ∃ O₁ O₂ : Set (ℂ × p1ccPar),
          p1ccSolAt δ h0 hmono hβ hβ' _ (K₁ 0) (K₁ 1) (K₁ 2) (K₁ 3) M₁ r h ε₁ _ H₁ O₁ ∧
          p1ccSolAt δ h0 hmono hβ hβ' _ (K₂ 0) (K₂ 1) (K₂ 2) (K₂ 3) M₂ r' h ε₂ _ H₂ O₂ := by
  obtain ⟨a1, a2, a3, a4, M₁, hM₁, r, hr, hrU, hval, h₁, hh₁, hs₁⟩ :=
    p1cc_nk_sol δ h0 hmono hβ hβ' hδ (p1cc_nk1 mI kI hA B₀)
  obtain ⟨b1, b2, b3, b4, M₂, hM₂, r', hr', hrU', hval', h₂, hh₂, hs₂⟩ :=
    p1cc_nk_sol δ h0 hmono hβ hβ' hδ (p1cc_nk2 mI kI hA B₀)
  refine ⟨![a1, a2, a3, a4], ![b1, b2, b3, b4], M₁, hM₁, M₂, hM₂, r, hr, r', hr', hrU, hrU',
    fun p hp => ?_, fun p hp => ?_, max h₁ h₂, le_max_of_le_left hh₁, fun h hh => ?_⟩
  · obtain ⟨c1, c2, c3, c4, -⟩ := hval p hp
    exact ⟨c1, c2, c3, c4⟩
  · obtain ⟨c1, c2, c3, c4, -⟩ := hval' p hp
    exact ⟨c1, c2, c3, c4⟩
  · obtain ⟨ε₁, hε₁, H₁, O₁, hO₁⟩ := hs₁ h ((le_max_left _ _).trans hh)
    obtain ⟨ε₂, hε₂, H₂, O₂, hO₂⟩ := hs₂ h ((le_max_right _ _).trans hh)
    exact ⟨ε₁, hε₁, ε₂, hε₂, H₁, H₂, O₁, O₂, hO₁, hO₂⟩

end Two

end GWMemoir
