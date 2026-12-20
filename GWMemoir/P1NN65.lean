import GWMemoir.P1NN64
import Polyfold.Chapter2.FibredProduct
import Polyfold.Chapter2.StrongBundleSectionOps
import Polyfold.Chapter2.TangentBundle
import Polyfold.Chapter2.Retracts

/-!
# The target change in the neck: sc-smoothness across `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorems 2.49,
2.50, pp. 49–52) and Prop 4.12 (2), (3), for the transitions between two ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` (Lemmas 3.14–3.17, Prop 3.12, Thm 3.13).

For a smooth `G : ℝ² → ℝ²` (the reading of a change of target chart), a gluing cut-off `β` and
weights with `2κ < δ_0`, `δ_m ≤ D < 4κ` (`P1ndtWt`), the **adjusted target change**

  `Ξ(a, ξ) = (G(c), G(c + u) − G(c) + Δ⁺_a, G(c + v) − G(c) + Δ⁻_a)`,

`ξ = (c, u, v)` a node pair in `ℝ²` represented on the whole cylinder, is defined by

  `Δ⁺_a = e^{−2κR} N̂(s − R/2, t)`,  `Δ⁻_a = e^{−2κR} N̂(s' + R/2, t' + ϑ)`,
  `N̂ = M(c, e^{κR} ψ (û − v̂), û, v̂)`,  `û = ψ u(σ + R/2, t)`,  `v̂ = ψ v(σ − R/2, t − ϑ)`,

with the window map `M` of `GWMemoir.P1NN64`, and `Δ^±_0 = 0`.  It satisfies

* **`p1ndt_isScSmooth_Xi`**: `Ξ` is sc-smooth on `{|a| < 1/2} × D₂` (including `a = 0`);
* **`p1ndt_Xi_zero`**: `Ξ(0, ξ)` is the sidewise target change `p1ndtS ξ`.

The glued identity `⊕_a Ξ(a, ξ) = G ∘ ⊕_a ξ` is in `GWMemoir.P1NN66`.

The extraction and placement operators are shift families (`GWMemoir.P1NN63`), assembled with
the closure of the class `IsScFam` (sums, composition with fixed sc-operators), and the nonlinear
parts are the sc-smooth maps `p1ndtS`, `p1ndtM`; the chain rule (`IsScSmooth.comp`) gives `Ξ`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The constants of a node pair -/

section Cop

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `ξ ↦ (c₀, c₁)` on level `m`. -/
def p1ndtCvL (m : ℕ) : (p1ndtD2 δ h0 hmono) m →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 2 => p1ndtV
    ((ContinuousLinearMap.fst ℝ ℝ ((Zs δ h0 hmono 3) m × (Zs δ h0 hmono 3) m)).comp
      (ContinuousLinearMap.fst ℝ ((p1ndtE1 δ h0 hmono) m) ((p1ndtE1 δ h0 hmono) m)))
    ((ContinuousLinearMap.fst ℝ ℝ ((Zs δ h0 hmono 3) m × (Zs δ h0 hmono 3) m)).comp
      (ContinuousLinearMap.snd ℝ ((p1ndtE1 δ h0 hmono) m) ((p1ndtE1 δ h0 hmono) m))) i

lemma p1ndtCvL_apply (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) :
    p1ndtCvL δ h0 hmono m ξ = p1ndtCv δ h0 hmono m ξ := by
  funext i; fin_cases i <;> rfl

/-- **The constants** `ξ ↦ (c₀, c₁)` as an sc-operator `D₂ → ℝ²`. -/
def p1ndtCop : ScOperator (p1ndtD2 δ h0 hmono) (ScBanach.const (Fin 2 → ℝ)) where
  lvl := p1ndtCvL δ h0 hmono
  incl_comm m x := by
    funext i; fin_cases i <;> rfl

end Cop

/-! ## 2. The families -/

section Fam

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

/-- `(c, u, v) ↦ u`. -/
def p1ndtUP : ScOperator (p1ndtE1 δ h0 hmono) (Zs δ h0 hmono 3) :=
  (fstSc _ _).comp (sndSc (ScBanach.const ℝ) _)

/-- `(c, u, v) ↦ v`. -/
def p1ndtVP : ScOperator (p1ndtE1 δ h0 hmono) (Zs δ h0 hmono 3) :=
  (sndSc _ _).comp (sndSc (ScBanach.const ℝ) _)

/-- `e^{κR} ψ u(σ + R/2, t)`. -/
def p1ndtFUk : ℂ → ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) :=
  p1ndtF (p1ndtExtU δ h0 hmono hW κ le_rfl)

/-- `e^{κR} ψ v(σ − R/2, t − ϑ)`. -/
def p1ndtFVk : ℂ → ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) :=
  p1ndtF (p1ndtExtV δ h0 hmono hW κ le_rfl)

/-- `ψ u(σ + R/2, t)`. -/
def p1ndtFU0 : ℂ → ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) :=
  p1ndtF (p1ndtExtU δ h0 hmono hW 0 hW.pos.le)

/-- `ψ v(σ − R/2, t − ϑ)`. -/
def p1ndtFV0 : ℂ → ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) :=
  p1ndtF (p1ndtExtV δ h0 hmono hW 0 hW.pos.le)

/-- `e^{−2κR} z(s − R/2, t)`. -/
def p1ndtFP : ℂ → ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) :=
  p1ndtF (p1ndtPlP δ h0 hmono hW)

/-- `e^{−2κR} z(s' + R/2, t' + ϑ)`. -/
def p1ndtFM : ℂ → ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) :=
  p1ndtF (p1ndtPlM δ h0 hmono hW)

/-- **The window inputs of one coordinate**: `(c, u, v) ↦ (ŵ, û, v̂)`. -/
def p1ndtExt1 (a : ℂ) : ScOperator (p1ndtE1 δ h0 hmono) (p1ndtW1 δ h0 hmono) :=
  (inlSc _ _).comp ((p1ndtFUk δ h0 hmono hW a).comp (p1ndtUP δ h0 hmono)) +
  ((inlSc _ _).comp (smulSc (-1) (ScOperator.id _))).comp
    ((p1ndtFVk δ h0 hmono hW a).comp (p1ndtVP δ h0 hmono)) +
  ((inrSc _ _).comp (inlSc _ _)).comp ((p1ndtFU0 δ h0 hmono hW a).comp (p1ndtUP δ h0 hmono)) +
  ((inrSc _ _).comp (inrSc _ _)).comp ((p1ndtFV0 δ h0 hmono hW a).comp (p1ndtVP δ h0 hmono))

/-- **The window inputs**: `D₂ → W₂`. -/
def p1ndtExt2 (a : ℂ) : ScOperator (p1ndtD2 δ h0 hmono) (p1ndtW2 δ h0 hmono) :=
  (inlSc _ _).comp ((p1ndtExt1 δ h0 hmono hW a).comp (fstSc _ _)) +
  (inrSc _ _).comp ((p1ndtExt1 δ h0 hmono hW a).comp (sndSc _ _))

/-- **The extraction** `ξ ↦ (c, (ŵ, û, v̂))`: `D₂ → ℝ² ⊕ W₂`. -/
def p1ndtT (a : ℂ) : ScOperator (p1ndtD2 δ h0 hmono) (p1ndtMD δ h0 hmono) :=
  (inlSc _ _).comp (p1ndtCop δ h0 hmono) +
  (inrSc _ _).comp ((p1ndtExt2 δ h0 hmono hW a).comp (ScOperator.id _))

/-- **The placement of one coordinate**: `z ↦ (0, e^{−2κR} z(s − R/2), e^{−2κR} z(s' + R/2))`. -/
def p1ndtPl1 (a : ℂ) : ScOperator (Zs δ h0 hmono 3) (p1ndtE1 δ h0 hmono) :=
  ((inrSc _ _).comp (inlSc _ _)).comp ((p1ndtFP δ h0 hmono hW a).comp (ScOperator.id _)) +
  ((inrSc _ _).comp (inrSc _ _)).comp ((p1ndtFM δ h0 hmono hW a).comp (ScOperator.id _))

/-- **The placement** `H² → D₂`. -/
def p1ndtP (a : ℂ) : ScOperator (p1ndtZ2 δ h0 hmono) (p1ndtD2 δ h0 hmono) :=
  (inlSc _ _).comp ((p1ndtPl1 δ h0 hmono hW a).comp (fstSc _ _)) +
  (inrSc _ _).comp ((p1ndtPl1 δ h0 hmono hW a).comp (sndSc _ _))

theorem isScFam_p1ndtExt1 (n : ℕ) :
    IsScFam n ℂ (p1ndtE1 δ h0 hmono) (p1ndtW1 δ h0 hmono) p1ndtBall (p1ndtExt1 δ h0 hmono hW) :=
  ((((isScFam_p1ndtF (p1ndtExtU δ h0 hmono hW κ le_rfl) n).sandwich _ _).add
    ((isScFam_p1ndtF (p1ndtExtV δ h0 hmono hW κ le_rfl) n).sandwich _ _)).add
    ((isScFam_p1ndtF (p1ndtExtU δ h0 hmono hW 0 hW.pos.le) n).sandwich _ _)).add
    ((isScFam_p1ndtF (p1ndtExtV δ h0 hmono hW 0 hW.pos.le) n).sandwich _ _)

theorem isScFam_p1ndtExt2 (n : ℕ) :
    IsScFam n ℂ (p1ndtD2 δ h0 hmono) (p1ndtW2 δ h0 hmono) p1ndtBall (p1ndtExt2 δ h0 hmono hW) :=
  ((isScFam_p1ndtExt1 δ h0 hmono hW n).sandwich _ _).add
    ((isScFam_p1ndtExt1 δ h0 hmono hW n).sandwich _ _)

theorem isScFam_p1ndtT (n : ℕ) :
    IsScFam n ℂ (p1ndtD2 δ h0 hmono) (p1ndtMD δ h0 hmono) p1ndtBall (p1ndtT δ h0 hmono hW) :=
  (isScFam_const n _ _).add ((isScFam_p1ndtExt2 δ h0 hmono hW n).sandwich _ _)

theorem isScFam_p1ndtPl1 (n : ℕ) :
    IsScFam n ℂ (Zs δ h0 hmono 3) (p1ndtE1 δ h0 hmono) p1ndtBall (p1ndtPl1 δ h0 hmono hW) :=
  ((isScFam_p1ndtF (p1ndtPlP δ h0 hmono hW) n).sandwich _ _).add
    ((isScFam_p1ndtF (p1ndtPlM δ h0 hmono hW) n).sandwich _ _)

theorem isScFam_p1ndtP (n : ℕ) :
    IsScFam n ℂ (p1ndtZ2 δ h0 hmono) (p1ndtD2 δ h0 hmono) p1ndtBall (p1ndtP δ h0 hmono hW) :=
  ((isScFam_p1ndtPl1 δ h0 hmono hW n).sandwich _ _).add
    ((isScFam_p1ndtPl1 δ h0 hmono hW n).sandwich _ _)

end Fam

/-! ## 3. The adjusted target change -/

section Xi

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

/-- **The adjusted target change**
`Ξ(a, ξ) = p1ndtS ξ + P_a(M(c, T_a ξ))`: sidewise `G`, plus the placed window term. -/
def p1ndtXi (p : ((ScBanach.const ℂ).prod (p1ndtD2 δ h0 hmono)) 0) : (p1ndtD2 δ h0 hmono) 0 :=
  p1ndtS hG δ h0 hmono p.2 +
    famMap (p1ndtP δ h0 hmono hW) (p.1, p1ndtM hG hβ δ h0 hmono (famMap (p1ndtT δ h0 hmono hW) p))

lemma p1ndt_isOpen_ball : IsOpen p1ndtBall := isOpen_ballπ _

/-- **The adjusted target change is sc-smooth** on `{|a| < 1/2} × D₂`, across `a = 0`. -/
theorem p1ndt_isScSmooth_Xi :
    IsScSmooth (E := (ScBanach.const ℂ).prod (p1ndtD2 δ h0 hmono)) (F := p1ndtD2 δ h0 hmono)
      (famDom (p1ndtD2 δ h0 hmono) p1ndtBall) (p1ndtXi hG hβ δ h0 hmono hW) := by
  have hDom := isScDomain_famDom (X := p1ndtD2 δ h0 hmono) p1ndt_isOpen_ball
  have hDomZ := isScDomain_famDom (X := p1ndtZ2 δ h0 hmono) p1ndt_isOpen_ball
  have hT : IsScSmooth (famDom (p1ndtD2 δ h0 hmono) p1ndtBall) (famMap (p1ndtT δ h0 hmono hW)) :=
    fun n => (isScFam_p1ndtT δ h0 hmono hW n).isSck p1ndt_isOpen_ball
  have hP : IsScSmooth (famDom (p1ndtZ2 δ h0 hmono) p1ndtBall) (famMap (p1ndtP δ h0 hmono hW)) :=
    fun n => (isScFam_p1ndtP δ h0 hmono hW n).isSck p1ndt_isOpen_ball
  have hfst : IsScSmooth (famDom (p1ndtD2 δ h0 hmono) p1ndtBall)
      ((ScBanach.prodFstOp (ScBanach.const ℂ) (p1ndtD2 δ h0 hmono)) 0) :=
    (ScBanach.prodFstOp _ _).isScSmooth hDom
  have hsnd : IsScSmooth (famDom (p1ndtD2 δ h0 hmono) p1ndtBall)
      ((ScBanach.prodSndOp (ScBanach.const ℂ) (p1ndtD2 δ h0 hmono)) 0) :=
    (ScBanach.prodSndOp _ _).isScSmooth hDom
  have h1 := hfst.scPair hDom hT
  have hUU : IsScDomain ((ScBanach.const ℂ).prod (p1ndtMD δ h0 hmono))
      (univ ×ˢ univ) := by
    rw [univ_prod_univ]; exact isScDomain_univ _
  have h2 : IsScSmooth (E := (ScBanach.const ℂ).prod (p1ndtMD δ h0 hmono))
      (F := (ScBanach.const ℂ).prod (p1ndtZ2 δ h0 hmono)) (univ ×ˢ univ)
      (Prod.map _root_.id (p1ndtM hG hβ δ h0 hmono)) :=
    IsScSmooth.prodMap (isScDomain_univ _) (isScDomain_univ _) hUU
      (isScSmooth_id (isScDomain_univ _)) (p1ndt_isScSmooth_M hG hβ δ h0 hmono)
  have h21 := IsScSmooth.comp hDom hUU h2 h1 (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have h321 := IsScSmooth.comp hDom hDomZ hP h21 (fun p hp => hp)
  have hS := IsScSmooth.comp hDom (isScDomain_univ _) (p1ndt_isScSmooth_S hG δ h0 hmono) hsnd
    (fun _ _ => mem_univ _)
  exact (hS.add hDom h321).congr hDom fun p _ => rfl

lemma p1ndt_comp_zero {X Y Z : ScBanach} (S : ScOperator Y Z) :
    S.comp (ScOperator.zeroOp X Y) = ScOperator.zeroOp X Z :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun x => map_zero (S 0))

lemma p1ndt_zero_comp {X Y Z : ScBanach} (T : ScOperator X Y) :
    (ScOperator.zeroOp Y Z).comp T = ScOperator.zeroOp X Z :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun x => rfl)

lemma p1ndt_zero_add {X Y : ScBanach} :
    ScOperator.zeroOp X Y + ScOperator.zeroOp X Y = ScOperator.zeroOp X Y :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun x => add_zero (0 : Y 0))

/-- `P_0 = 0`. -/
lemma p1ndt_famMap_P_zero (z : (p1ndtZ2 δ h0 hmono) 0) :
    famMap (p1ndtP δ h0 hmono hW) ((0 : ℂ), z) = 0 := by
  have hFP : p1ndtFP δ h0 hmono hW 0 = ScOperator.zeroOp _ _ := by
    simp only [p1ndtFP, p1ndtF, p1ndtFam]; exact if_neg (fun h => h.1 rfl)
  have hFM : p1ndtFM δ h0 hmono hW 0 = ScOperator.zeroOp _ _ := by
    simp only [p1ndtFM, p1ndtF, p1ndtFam]; exact if_neg (fun h => h.1 rfl)
  change p1ndtP δ h0 hmono hW 0 0 z = 0
  have h1 : p1ndtPl1 δ h0 hmono hW 0 = ScOperator.zeroOp _ _ := by
    simp only [p1ndtPl1, hFP, hFM, p1ndt_zero_comp, p1ndt_comp_zero, p1ndt_zero_add]
  have h2 : p1ndtP δ h0 hmono hW 0 = ScOperator.zeroOp _ _ := by
    simp only [p1ndtP, h1, p1ndt_zero_comp, p1ndt_comp_zero, p1ndt_zero_add]
  rw [h2]; rfl

/-- **At `a = 0` the adjusted target change is the sidewise one.** -/
theorem p1ndt_Xi_zero (ξ : (p1ndtD2 δ h0 hmono) 0) :
    p1ndtXi hG hβ δ h0 hmono hW ((0 : ℂ), ξ) = p1ndtS hG δ h0 hmono ξ := by
  simp only [p1ndtXi]
  rw [p1ndt_famMap_P_zero, add_zero]

end Xi

/-! ## 4. A witness -/

/-- The data are satisfiable: the nodal weights with `κ = 1`, `D = π`, a linear (hence smooth)
`G`, and every cut-off. -/
example {β : ℝ → ℝ} (hβ : IsCutoff β) :
    IsScSmooth (famDom (p1ndtD2 nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      p1ndtBall) (p1ndtXi (G := fun x => x) contDiff_id hβ nodeWeights
        nodeWeights_spec.1.le nodeWeights_spec.2.1 p1ndtWt_nodeWeights) :=
  p1ndt_isScSmooth_Xi _ hβ _ _ _ _

end GWMemoir
