import GWMemoir.P1NN67
import GWMemoir.P1NN70

/-!
# The neck part of the transition between two ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57, and
Lemmas 3.14–3.17 (transitions between the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

The neck part of the transition from a first ghost-bubble chart to a second one is the composite

  `(a, x) ↦ Φ(P(a, x), [Ξ(a, NB x + b)]_k)`,   `k ∈ Fin 2`,

of the adjusted target change `Ξ` on the blocks (`GWMemoir.P1NN67`), the classes of the node
pairs on `ℝ^± × S¹` (`Glue249.Qrep`) in the coordinate `k`, and the map `Φ` of Theorem 2.57 for
neck data with parameter `P(a, x) ∈ ℂ × W` (for the transition: the inverse neck data of
`GWMemoir.P1NN70` at `P(a, x) = (a′(a, Z), v)`).  Since `Φ` is sc-smooth on `O ⊕ E`
(Theorem 2.57) and `P` is a `C^∞` map into a finite-dimensional space, the composite is
sc-smooth (chain rule; Corollary 1.2.5 for `P`).

## Main results

* `p1nexQk k`: the sc-operator `D₂ → E`, `(ξ₀, ξ₁) ↦ [ξ_k]`.
* **`p1nex_isScSmooth_famComp`**: `x ↦ Φ(P x, ξ x)` is sc-smooth for `Φ` sc-smooth on `O ⊕ E`,
  `P` `C^∞` with values in `O` and `ξ` sc-smooth.
* **`p1nexNk`**, **`p1nex_isScSmooth_Nk`**: the neck part, sc-smooth on `{|a| < 1/2} × blocks`
  across `a = 0`; **`p1nex_isScSmooth_Nk_inv`**: for the inverse neck data; witness
  `p1nex_isScSmooth_Nk_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. The classes of one coordinate -/

section Qk

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The coordinate `k` of a node pair in `ℝ²`. -/
def p1nexPk (k : Fin 2) : ScOperator (p1ndtD2 δ h0 hmono) (p1ndtE1 δ h0 hmono) :=
  p1ndtV (ScBanach.prodFstOp _ _) (ScBanach.prodSndOp _ _) k

/-- **The class of the coordinate `k`**: `(ξ₀, ξ₁) ↦ (c_k, [u_k], [v_k])`. -/
def p1nexQk (k : Fin 2) : ScOperator (p1ndtD2 δ h0 hmono) (scPair δ h0 hmono) :=
  (Glue249.Qrep δ h0 hmono).comp (p1nexPk δ h0 hmono k)

lemma p1nexQk_zero (ξ : (p1ndtD2 δ h0 hmono) 0) :
    p1nexQk δ h0 hmono 0 0 ξ = Glue249.Qrep δ h0 hmono 0 ξ.1 := rfl

lemma p1nexQk_one (ξ : (p1ndtD2 δ h0 hmono) 0) :
    p1nexQk δ h0 hmono 1 0 ξ = Glue249.Qrep δ h0 hmono 0 ξ.2 := rfl

end Qk

/-! ## 2. Composition with a map of Theorem 2.57 -/

section Comp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {X Y : ScBanach} {U : Set (X 0)}

/-- **Composition with an sc-smooth family map**: for `Φ` sc-smooth on `O ⊕ Y`, a `C^∞` map
`P : U → O` and an sc-smooth `ξ : U → Y`, `x ↦ Φ(P x, ξ x)` is sc-smooth. -/
theorem p1nex_isScSmooth_famComp (hU : IsScDomain X U) {O : Set W} (hO : IsOpen O)
    {Φ : ((ScBanach.const W).prod Y) 0 → Y 0} (hΦ : IsScSmooth (famDom Y O) Φ)
    {P : X 0 → W} (hP : ContDiffOn ℝ ∞ P U) (hPO : MapsTo P U O)
    {ξ : X 0 → Y 0} (hξ : IsScSmooth U ξ) :
    IsScSmooth U (fun x => Φ (P x, ξ x)) := by
  have hP' : IsScSmooth U (F := ScBanach.const W) P :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU hP
  have hin := hP'.scPair hU hξ
  exact hΦ.comp hU (isScDomain_famDom (X := Y) hO) hin fun x hx => hPO hx

end Comp

/-! ## 3. The neck part -/

section Neck

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)
  (b : (p1ndtD2 δ h0 hmono) 0)

/-- **The neck part of the transition**: `(a, x) ↦ Φ(P(a, x), [Ξ(a, NB x + b)]_k)`. -/
def p1nexNk (Φ : ((ScBanach.const (ℂ × W)).prod (scPair δ h0 hmono)) 0 → (scPair δ h0 hmono) 0)
    (P : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 → ℂ × W) (k : Fin 2)
    (p : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0) : (scPair δ h0 hmono) 0 :=
  Φ (P p, p1nexQk δ h0 hmono k 0 (p1nexXiB hG hβ δ h0 hmono hW b p))

/-- **The neck part is sc-smooth** on `{|a| < 1/2} × blocks`, across `a = 0`, for `Φ`
sc-smooth on `O ⊕ E` and `P` a `C^∞` map into `O`. -/
theorem p1nex_isScSmooth_Nk (hb : b ∈ (p1ndtD2 δ h0 hmono).smooth) {O : Set (ℂ × W)}
    (hO : IsOpen O)
    {Φ : ((ScBanach.const (ℂ × W)).prod (scPair δ h0 hmono)) 0 → (scPair δ h0 hmono) 0}
    (hΦ : IsScSmooth (famDom (scPair δ h0 hmono) O) Φ)
    {P : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 → ℂ × W}
    (hP : ContDiffOn ℝ ∞ P (p1nexDom (A := A) δ h0 hmono))
    (hPO : MapsTo P (p1nexDom (A := A) δ h0 hmono) O) (k : Fin 2) :
    IsScSmooth (p1nexDom (A := A) δ h0 hmono) (p1nexNk hG hβ δ h0 hmono hW b Φ P k) := by
  have hDom := isScDomain_famDom (X := blocks A δ h0 hmono) p1ndt_isOpen_ball
  have hXi := p1nex_isScSmooth_XiB (A := A) hG hβ δ h0 hmono hW b hb
  have hQ : IsScSmooth (p1nexDom (A := A) δ h0 hmono)
      (fun p => p1nexQk δ h0 hmono k 0 (p1nexXiB hG hβ δ h0 hmono hW b p)) :=
    ((p1nexQk δ h0 hmono k).isScSmooth (isScDomain_univ _)).comp hDom (isScDomain_univ _) hXi
      fun _ _ => mem_univ _
  exact p1nex_isScSmooth_famComp hDom hO hΦ hP hPO hQ

/-- **The neck part for the inverse neck data of a transition** (`GWMemoir.P1NN70`): for
`p1nexIB z₀ h ρ`, smooth `Z`, compact `K`, there are `δ′, h₀` such that for every open `V ⊆ K`
with `|Z − z₀| < δ′` and `h₁ ≥ h₀` there are data `H` and an open `O ⊇ {0} × V` such that for
every `C^∞` parameter map `P` into `O` the neck part with `Φ = h257_Φ (p1ncLfData H)` is
sc-smooth. -/
theorem p1nex_isScSmooth_Nk_inv {β' : ℝ → ℝ} (hβ' : IsCutoff β') (hδ : 0 < δ 0)
    (hb : b ∈ (p1ndtD2 δ h0 hmono).smooth) {z₀ : ℂ} {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hIB : p1nexIB z₀ h ρ) {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) {Kv : Set W}
    (hKv : IsCompact Kv) :
    ∃ M, 0 ≤ M ∧ ∃ δ' > 0, ∃ h₀, 1 ≤ h₀ ∧ ∀ V : Set W, IsOpen V → V ⊆ Kv →
      (∀ v ∈ V, ‖Z v - z₀‖ < δ') → ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
          (p1ncLfKc z₀ ρ (p1nexSm h) Z) M,
        ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ (p1ncLfData H).dom ∧
          (∀ v ∈ V, ((0 : ℂ), v) ∈ O) ∧
          ∀ P : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 → ℂ × W,
            ContDiffOn ℝ ∞ P (p1nexDom (A := A) δ h0 hmono) →
            MapsTo P (p1nexDom (A := A) δ h0 hmono) O → ∀ k : Fin 2,
            IsScSmooth (p1nexDom (A := A) δ h0 hmono)
              (p1nexNk hG hβ δ h0 hmono hW b (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) P k) := by
  obtain ⟨M, hM, δ', hδ', h₀, hh₀, hall⟩ :=
    p1nex_theorem_2_57 δ h0 hmono hβ hβ' hδ hρ hIB hZ hKv
  refine ⟨M, hM, δ', hδ', h₀, hh₀, fun V hV hVK hZV h₁ hh => ?_⟩
  obtain ⟨ε, hε, H, O, hO, hOd, hV0, hΦ⟩ := hall V hV hVK hZV h₁ hh
  exact ⟨ε, hε, H, O, hO, hOd, hV0, fun P hP hPO k =>
    p1nex_isScSmooth_Nk hG hβ δ h0 hmono hW b hb hO hΦ hP hPO k⟩

end Neck

/-! ## 4. Witness -/

/-- **The hypotheses are satisfiable**: the nodal weights, the Möbius change for `c′ = c`, the
standard cut-off, `b = 0`, the inverse neck data at `z₀ = i` with `Z = i` on the unit disc and
the constant parameter `P = (0, 0)`. -/
theorem p1nex_isScSmooth_Nk_witness (c : p1Conf3)
    (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M, 0 ≤ M ∧ ∃ h₀, 1 ≤ h₀ ∧
      ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε (Metric.ball (0 : ℂ) 1) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M,
        ∀ k : Fin 2, IsScSmooth (p1nexDom (A := A) nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1)
          (p1nexNk (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
            isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            p1ndtWt_nodeWeights 0
            (h257_Φ nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 isCutoff_stdCutoff
              isCutoff_stdCutoff (p1ncLfData H))
            (fun _ => ((0 : ℂ), (0 : ℂ))) k) := by
  have hδ0 : 0 < nodeWeights 0 := nodeWeights_spec.1
  obtain ⟨h0, hD, hl, hs⟩ := p1nc_lf_G_witness
  obtain ⟨h, ρ, hρ, hIB⟩ := p1nex_inv_ball h0 hD hl hs
  obtain ⟨M, hM, δ', hδ', h₀, hh₀, hall⟩ :=
    p1nex_isScSmooth_Nk_inv (A := A)
      (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
      isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      p1ndtWt_nodeWeights 0 isCutoff_stdCutoff hδ0
      ((p1ndtD2 nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1).mem_smooth_iff.2
        fun _ => ⟨0, map_zero _⟩) hρ hIB (Z := fun _ : ℂ => Complex.I) contDiff_const
      (isCompact_closedBall (0 : ℂ) 1)
  refine ⟨h, ρ, hρ, hIB, M, hM, h₀, hh₀, fun h₁ hh => ?_⟩
  obtain ⟨ε, hε, H, O, -, -, hV0, hsm⟩ := hall _ Metric.isOpen_ball
    Metric.ball_subset_closedBall (fun v _ => by simpa using hδ') h₁ hh
  refine ⟨ε, hε, H, fun k => hsm _ contDiffOn_const (fun _ _ => hV0 0 (by simp)) k⟩

end GWMemoir
