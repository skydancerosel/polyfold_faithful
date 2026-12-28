import SFT.Invariance.FloorGluing
import SFT.Hamiltonian.FaceBlockOrientation
import SFT.Hamiltonian.FaceCoordinates
import SFT.Hamiltonian.CylinderWords
import SFT.Orientation.MatchGluing
import SFT.Orientation.GluingBefore

/-!
# The sign rule at a joined building from inputs at the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`IsGluedFloors` is the statement that the orientations of `∂̄_J̃` at a building with two floors and no nodes are glued from the orientations at the floors, with the sign `faceSign`. Here it is derived from a list of inputs.

* `BlockInputs`: the inputs for one pair of related operators between Banach spaces. The numbers are: (1) the operator at the building `x` is the sum of the operators of its two floors, up to the common shift; (2) a path from `x` to a building `y` with one floor; (3), (4) the operator at `y`, with constraints and variations; (5) the vectors at `y` which are glued from the floors; (6) the gluing at the necks; (7), (8) each floor is its curve and its trivial cylinders; (9) the signs of the words.
* `HasFloorInputs`: `BlockInputs` at all joined buildings, for an orientation `o` of `∂̄_J̃` which depends on decorations.
* **`isGluedFloors_of_inputs`**: `HasFloorInputs` implies `IsGluedFloors`.

`HasFloorInputs` is a hypothesis here. The index `2` is the upper floor, `1` the lower one; `Vᵢ` are variations, `Nᵢ` constraints, `K` the constants at the interface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

section Block

variable {VV EE FF CC₀ DD₀ ZZ : Type} {𝒥 : Type} [Fintype 𝒥] {XX WW : 𝒥 → Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF]
  [∀ b, NormedAddCommGroup (XX b)] [∀ b, NormedSpace ℝ (XX b)] [∀ b, CompleteSpace (XX b)] [∀ b, NormedAddCommGroup (WW b)] [∀ b, NormedSpace ℝ (WW b)] [∀ b, CompleteSpace (WW b)] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
  [NormedAddCommGroup CC₀] [NormedSpace ℝ CC₀] [CompleteSpace CC₀] [NormedAddCommGroup DD₀] [NormedSpace ℝ DD₀] [CompleteSpace DD₀]

/-- The coordinates at the face from those of the floors, for one pair of related operators. -/
theorem coordinates_of_inputs {𝔅 : BlockData VV EE FF (∀ b, XX b) (∀ b, WW b) ZZ} {h : EE} (𝔉 : FaceBlock 𝔅 h) {u v : 𝒥} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v) (hc : 𝔅.constVec = ⊥) {T : FredholmOp EE FF} {Sb : ∀ b, XX b →L[ℝ] WW b} (hrel : 𝔅.Related T.1 (ContinuousLinearMap.piMap Sb))
    {E₁ : EE ≃L[ℝ] (ℝ × ((XX u × XX v) × CC₀))} {G₁ : FF ≃L[ℝ] ((WW u × WW v) × DD₀)} {Cc : CC₀ →L[ℝ] DD₀} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (H : 𝔅.IsFloorCoord u v E₁ G₁ T.1 Cc ρ₀) :
    ∃ (ac : CC₀ ≃L[ℝ] 𝔅.TC) (gc : DD₀ ≃L[ℝ] 𝔅.KC) (N₀ : (XX u × XX v) →L[ℝ] 𝔅.TC) (N₀' : (WW u × WW v) →L[ℝ] 𝔅.KC) (x₀ : (XX u × XX v) × 𝔅.TC), (∀ x, (𝔉.opC hc).1 (ac x) = gc (Cc x)) ∧
      (∀ t, 𝔉.a₂ huv hall t = (ρ₀ * (E₁ t).1, ((E₁ t).2.1, ac (E₁ t).2.2 + N₀ (E₁ t).2.1) + (E₁ t).1 • x₀)) ∧ ∀ f, 𝔉.g₂ huv hall f = ((G₁ f).1, gc (G₁ f).2 + N₀' (G₁ f).1) :=
  𝔉.exists_floor_change huv hall hc hrel hρ₀.ne' H

end Block

section Abstract

variable {EE FF E₀ F₀ E₀' F₀' CC DD : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₀'] [NormedSpace ℝ E₀'] [CompleteSpace E₀'] [NormedAddCommGroup F₀'] [NormedSpace ℝ F₀'] [CompleteSpace F₀'] [NormedAddCommGroup CC] [NormedSpace ℝ CC] [CompleteSpace CC] [NormedAddCommGroup DD] [NormedSpace ℝ DD] [CompleteSpace DD]
  {T : FredholmOp EE FF} {Tu : FredholmOp E₀ F₀} {Tv : FredholmOp E₀' F₀'} {Tc : FredholmOp CC DD} {w : Orientation.Or T} {ou : Orientation.Or Tu} {ov : Orientation.Or Tv} {a₂ : EE ≃L[ℝ] (ℝ × ((E₀ × E₀') × CC))} {g₂ : FF ≃L[ℝ] ((F₀ × F₀') × DD)}
variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {G' H' G₀ H₀ V' N' X' X L P P' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P']
  {C D C' D' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D']
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : Orientation.ConstraintCut e₂ X₂} {c₁ : Orientation.ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G' H'} {Φ : FredholmOp G₀ H₀} {e' : (V' × G') →L[ℝ] N'} {c' : Orientation.ConstraintCut e' X'} {B' : V' →L[ℝ] H'} {Dg : FredholmOp X H'} {Df : FredholmOp P P'}
  {A : EE ≃L[ℝ] (P × G₀)} {Γ : FF ≃L[ℝ] (P' × H₀)} {Θ : X' ≃L[ℝ] X} {a : P ≃L[ℝ] L} {g : P' ≃L[ℝ] H'} {δv : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v₀ : X × G₀}
  {s₂ : Orientation.ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : Orientation.ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : Orientation.ShiftSplit Dg ℝ L}

/-- The proof for operators between Banach spaces. -/
theorem equation_of_inputs
    -- (1) the two floors at `x`; even dimensions
    (nT : Orientation.Near s sF T (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp s₂.op s₁.op))) (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁))
    -- (2) the transport from `x` to `y`, all `r_l(y) > 0`: `w` is the limit of the orientations at `y`
    (M : Orientation.PathNear A Γ T (Orientation.prodOp Df Φ)) (h₀ : Orientation.IsIso Φ) {op : Orientation.Or Df} (hw : M.map w = Orientation.sumRay op (Orientation.unitOr h₀))
    -- (3) the chart centred at `y`, with the kept points and the anchor of the lower floor
    (ha : Orientation.Near a g Df d.op) {o : Orientation.Or Dg} (hop : Orientation.glue ha op = Orientation.levelOr d Orientation.lineK o)
    -- (4) the points on the cylinders are removed; the orientations of variations and constraints
    (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ H') (c'.op B' S) Dg) {κK : Orientation.Or (Orientation.zK K)} {κ₂ : Orientation.Or (Orientation.zK V₂)} {κ₁ : Orientation.Or (Orientation.zK V₁)} {ν₂ : Orientation.Or (Orientation.zK N₂)} {ν₁ : Orientation.Or (Orientation.zK N₁)} {q₂ : Orientation.Or T₂} {q₁ : Orientation.Or T₁} {rS : Orientation.Or S}
    (ho : Orientation.glue hΘ (Orientation.constrOr c' B' (Orientation.conjOr δv (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δv) (Orientation.sumK (Orientation.sumK κ₂ κ₁) κK)) (Orientation.conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δN) (Orientation.sumK ν₂ ν₁)) rS) = o)
    -- (5) variations, constraints and levels of the glued vectors
    (hfl : Orientation.IsFloorGluing s₂ s₁ d s c' A Θ a δv lev v₀)
    -- (6) the necks: `(-1)^m = K⁺`
    {m : ℕ} (hQ : ∀ {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G' × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H' × H₀)} (Q : Orientation.PathNear A₀ Γ₀ (Orientation.matchOp T₁ T₂) (Orientation.prodOp S Φ)), Orientation.IsGluing s₂ s₁ d s sF c' M Q Θ a g δv δN lev v₀ → Q.map (Orientation.stackMatchOr κK q₂ q₁) = Orientation.sgn m (Orientation.sumRay rS (Orientation.unitOr h₀)))
    -- (7) each floor is its curve and its cylinders; `(-1)^{k_u}`, `(-1)^{k_v}` split the words of the floors
    {Au : L₂ ≃L[ℝ] (E₀ × C)} {Gu : F₂ ≃L[ℝ] (F₀ × D)} {Av : L₁ ≃L[ℝ] (E₀' × C')} {Gv : F₁ ≃L[ℝ] (F₀' × D')} {Cu : FredholmOp C D} {Cv : FredholmOp C' D'}
    (nu : Orientation.Near Au Gu s₂.op (Orientation.prodOp Tu Cu)) (nv : Orientation.Near Av Gv s₁.op (Orientation.prodOp Tv Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) {ku kv : ℕ}
    (h₂ : Orientation.glue nu (Orientation.levelOr s₂ Orientation.lineK (Orientation.constrOr c₂ B₂ κ₂ ν₂ q₂)) = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)))
    (h₁ : Orientation.glue nv (Orientation.levelOr s₁ Orientation.lineK (Orientation.constrOr c₁ B₁ κ₁ ν₁ q₁)) = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)))
    (nr : Orientation.Near a₂ g₂ T (Orientation.colsOp 0 (Orientation.prodOp (Orientation.prodOp Tu Tv) Tc))) (ic : Orientation.IsIso Tc) (ac : (C × C') ≃L[ℝ] CC) (gc : (D × D') ≃L[ℝ] DD) (e1 : ∀ x, Tc.1 (ac x) = gc ((Orientation.prodOp Cu Cv).1 x)) {N₀ : (E₀ × E₀') →L[ℝ] CC} {N₀' : (F₀ × F₀') →L[ℝ] DD} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (x₀ : (E₀ × E₀') × CC)
    (e2 : ∀ t, a₂ t = (ρ₀ * (Orientation.faceE s Au Av t).1, ((Orientation.faceE s Au Av t).2.1, ac (Orientation.faceE s Au Av t).2.2 + N₀ (Orientation.faceE s Au Av t).2.1) + (Orientation.faceE s Au Av t).1 • x₀)) (e3 : ∀ f, g₂ f = ((Orientation.faceF sF Gu Gv f).1, gc (Orientation.faceF sF Gu Gv f).2 + N₀' (Orientation.faceF sF Gu Gv f).1)) :
    ∃ j, Even (j + (1 + Orientation.par Tu + (m + (ku + kv)))) ∧ Orientation.IsFaceEquation a₂ g₂ ic w ou ov j := by
  obtain ⟨A₀, Γ₀, Q', hG⟩ := hfl.exists_isGluing M nT hΘ ha δN
  exact ⟨_, ⟨1 + Orientation.par Tu + (m + (ku + kv)), by ring⟩, (Orientation.IsFaceGluing.mk hG nT h₀ hV hN (hQ Q' hG) hΘ ho hw ha hop nu nv iu iv h₂ h₁ ac gc e1 (Orientation.isCompact_offdiag nT nu nv ac gc x₀ e2 e3 nr) hρ₀ x₀ e2 e3).isFaceEquation ic⟩

end Abstract

section BlockEquation

variable {VV EE FF ZZ : Type} {𝒥 : Type} [Fintype 𝒥] {XX WW : 𝒥 → Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF]
  [∀ b, NormedAddCommGroup (XX b)] [∀ b, NormedSpace ℝ (XX b)] [∀ b, CompleteSpace (XX b)] [∀ b, NormedAddCommGroup (WW b)] [∀ b, NormedSpace ℝ (WW b)] [∀ b, CompleteSpace (WW b)] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
  {bv bu : 𝒥} {𝔅 : BlockData VV EE FF (∀ b, XX b) (∀ b, WW b) ZZ} {h : EE} {T : FredholmOp EE FF} {Tu : FredholmOp (XX bu) (WW bu)} {Tv : FredholmOp (XX bv) (WW bv)} {Sb : ∀ b, XX b →L[ℝ] WW b} {ox : Orientation.Or T} {ou : Orientation.Or Tu} {ov : Orientation.Or Tv} {r : ℚ}
/-- **The inputs of the proof**, numbered, for one pair of related operators. The types are part of the data. -/
inductive BlockInputs (𝔅 : BlockData VV EE FF (∀ b, XX b) (∀ b, WW b) ZZ) (bu bv : 𝒥) (T : FredholmOp EE FF) (Tu : FredholmOp (XX bu) (WW bu)) (Tv : FredholmOp (XX bv) (WW bv)) (ox : Orientation.Or T) (ou : Orientation.Or Tu) (ov : Orientation.Or Tv) (r : ℚ) : Prop
  | mk {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {G' H' G₀ H₀ V' N' X' X L P P' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P']
  {C D C' D' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D']
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : Orientation.ConstraintCut e₂ X₂} {c₁ : Orientation.ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G' H'} {Φ : FredholmOp G₀ H₀} {e' : (V' × G') →L[ℝ] N'} {c' : Orientation.ConstraintCut e' X'} {B' : V' →L[ℝ] H'} {Dg : FredholmOp X H'} {Df : FredholmOp P P'}
  {A : EE ≃L[ℝ] (P × G₀)} {Γ : FF ≃L[ℝ] (P' × H₀)} {Θ : X' ≃L[ℝ] X} {a : P ≃L[ℝ] L} {g : P' ≃L[ℝ] H'} {δv : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v₀ : X × G₀}
  {s₂ : Orientation.ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : Orientation.ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : Orientation.ShiftSplit Dg ℝ L}
    -- `V₂`, `V₁` contain the variations of the domain and the constants at the free ends; the index `2` (upper floor) is first
    -- (1) the two floors at `x`; even dimensions
    (nT : Orientation.Near s sF T (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp s₂.op s₁.op))) (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁))
    -- (2) the transport from `x` to `y`, all `r_l(y) > 0`: `w` is the limit of the orientations at `y`
    (M : Orientation.PathNear A Γ T (Orientation.prodOp Df Φ)) (h₀ : Orientation.IsIso Φ) {op : Orientation.Or Df} (hw : M.map ox = Orientation.sumRay op (Orientation.unitOr h₀))
    -- (3) the chart centred at `y`, with the kept points and the anchor of the lower floor
    (ha : Orientation.Near a g Df d.op) {o : Orientation.Or Dg} (hop : Orientation.glue ha op = Orientation.levelOr d Orientation.lineK o)
    -- (4) the points on the cylinders are removed; the orientations of variations and constraints
    (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ H') (c'.op B' S) Dg) {κK : Orientation.Or (Orientation.zK K)} {κ₂ : Orientation.Or (Orientation.zK V₂)} {κ₁ : Orientation.Or (Orientation.zK V₁)} {ν₂ : Orientation.Or (Orientation.zK N₂)} {ν₁ : Orientation.Or (Orientation.zK N₁)} {q₂ : Orientation.Or T₂} {q₁ : Orientation.Or T₁} {rS : Orientation.Or S}
    (ho : Orientation.glue hΘ (Orientation.constrOr c' B' (Orientation.conjOr δv (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δv) (Orientation.sumK (Orientation.sumK κ₂ κ₁) κK)) (Orientation.conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δN) (Orientation.sumK ν₂ ν₁)) rS) = o)
    -- (5) variations, constraints and levels of the glued vectors
    (hfl : Orientation.IsFloorGluing s₂ s₁ d s c' A Θ a δv lev v₀)
    -- (6) the necks: `(-1)^m = K⁺`
    {m : ℕ} (hQ : ∀ {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G' × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H' × H₀)} (Q : Orientation.PathNear A₀ Γ₀ (Orientation.matchOp T₁ T₂) (Orientation.prodOp S Φ)), Orientation.IsGluing s₂ s₁ d s sF c' M Q Θ a g δv δN lev v₀ → Q.map (Orientation.stackMatchOr κK q₂ q₁) = Orientation.sgn m (Orientation.sumRay rS (Orientation.unitOr h₀)))
    -- (7) each floor is its curve and its cylinders; `(-1)^{k_u}`, `(-1)^{k_v}` split the words of the floors and nothing else.
    -- Orbits which are not good: at a cylinder with one end free and one end at the interface the marker of `e` at the free end is on the line of the marker of `d` or `d'` at the interface; at a matched pair the frames of (6) are those of the markers of `d'`, `d`
    {Au : L₂ ≃L[ℝ] (XX bu × C)} {Gu : F₂ ≃L[ℝ] (WW bu × D)} {Av : L₁ ≃L[ℝ] (XX bv × C')} {Gv : F₁ ≃L[ℝ] (WW bv × D')} {Cu : FredholmOp C D} {Cv : FredholmOp C' D'}
    (nu : Orientation.Near Au Gu s₂.op (Orientation.prodOp Tu Cu)) (nv : Orientation.Near Av Gv s₁.op (Orientation.prodOp Tv Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) {ku kv : ℕ}
    (h₂ : Orientation.glue nu (Orientation.levelOr s₂ Orientation.lineK (Orientation.constrOr c₂ B₂ κ₂ ν₂ q₂)) = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)))
    (h₁ : Orientation.glue nv (Orientation.levelOr s₁ Orientation.lineK (Orientation.constrOr c₁ B₁ κ₁ ν₁ q₁)) = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hcoord : BlockData.IsFloorCoord (X := XX) (W := WW) (C := C × C') (D := D × D') 𝔅 bu bv (Orientation.faceE s Au Av) (Orientation.faceF sF Gu Gv) T.1 (Orientation.prodOp Cu Cv).1 ρ₀)
    -- (9) the words: `K⁺ K_{u⁺} K_{v⁺} = faceSign`
    (hr : (-1 : ℚ) ^ (m + (ku + kv)) = r) : BlockInputs 𝔅 bu bv T Tu Tv ox ou ov r

/-- The proof for block data between Banach spaces. -/
theorem equation_of_block (𝔉 : FaceBlock 𝔅 h) (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) (hc : 𝔅.constVec = ⊥) (hrel : 𝔅.Related T.1 (ContinuousLinearMap.piMap Sb))
    (nr : Orientation.Near (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) T (Orientation.colsOp 0 (Orientation.prodOp (Orientation.prodOp Tu Tv) (𝔉.opC hc))))
    (H : BlockInputs 𝔅 bu bv T Tu Tv ox ou ov r) :
    ∃ j m : ℕ, (-1 : ℚ) ^ m = r ∧ Even (j + (1 + Orientation.par Tu + m)) ∧
      Orientation.IsFaceEquation (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (𝔉.isIso_opC hc) ox ou ov j := by
  obtain ⟨nT, hV, hN, M, h₀, hw, ha, hop, hΘ, ho, hfl, hQ, nu, nv, iu, iv, h₂, h₁, hρ₀, hcoord, hr⟩ := H
  obtain ⟨ac, gc, N₀, N₀', x₀, e1, e2, e3⟩ := coordinates_of_inputs (XX := XX) (WW := WW) 𝔉 hne hall hc hrel hρ₀ hcoord
  obtain ⟨j, hj, he⟩ := equation_of_inputs nT hV hN M h₀ hw ha hop hΘ ho hfl hQ nu nv iu iv h₂ h₁ nr (𝔉.isIso_opC hc) ac gc e1 hρ₀ x₀ e2 e3
  exact ⟨j, _, hr, hj, he⟩

end BlockEquation

section Chart


variable {EE FF : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF]
  {T : FredholmOp EE FF}
variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {G' H' G₀ H₀ V' N' X' X L P P' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P']
  {C D C' D' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D']
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : Orientation.ConstraintCut e₂ X₂} {c₁ : Orientation.ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G' H'} {Φ : FredholmOp G₀ H₀} {e' : (V' × G') →L[ℝ] N'} {c' : Orientation.ConstraintCut e' X'} {B' : V' →L[ℝ] H'} {Dg : FredholmOp X H'} {Df : FredholmOp P P'}
  {A : EE ≃L[ℝ] (P × G₀)} {Γ : FF ≃L[ℝ] (P' × H₀)} {Θ : X' ≃L[ℝ] X} {a : P ≃L[ℝ] L} {g : P' ≃L[ℝ] H'} {δv : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v₀ : X × G₀}
  {s₂ : Orientation.ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : Orientation.ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : Orientation.ShiftSplit Dg ℝ L}



variable {VV EB FB ZZ : Type} {𝒥 : Type} [Fintype 𝒥] {XX WW : 𝒥 → Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [NormedAddCommGroup FB] [NormedSpace ℝ FB] [CompleteSpace FB]
  [∀ b, NormedAddCommGroup (XX b)] [∀ b, NormedSpace ℝ (XX b)] [∀ b, CompleteSpace (XX b)] [∀ b, NormedAddCommGroup (WW b)] [∀ b, NormedSpace ℝ (WW b)] [∀ b, CompleteSpace (WW b)] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
  {bv bu : 𝒥} {𝔅 : BlockData VV EB FB (∀ b, XX b) (∀ b, WW b) ZZ} {T₀ : FredholmOp EB FB} {Tu : FredholmOp (XX bu) (WW bu)} {Tv : FredholmOp (XX bv) (WW bv)} {ox : Orientation.Or T₀} {ou : Orientation.Or Tu} {ov : Orientation.Or Tv} {r : ℚ}

/-- **The inputs in the coordinates of a chart.** `T₀` is the operator of the block data, `T` the operator in the chart, and `(t, k)` takes `T₀` to `T` up to a compact operator. -/
theorem BlockInputs.of_chart {t : EB ≃L[ℝ] EE} {k : FB ≃L[ℝ] FF} (n : Orientation.Near t k T₀ T)
    -- (1) the two floors at `x`; even dimensions
    (nT : Orientation.Near s sF T (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp s₂.op s₁.op))) (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁))
    -- (2) the transport from `x` to `y`, all `r_l(y) > 0`: `w` is the limit of the orientations at `y`
    (M : Orientation.PathNear A Γ T (Orientation.prodOp Df Φ)) (h₀ : Orientation.IsIso Φ) {op : Orientation.Or Df} (hw : M.map (Orientation.glue n ox) = Orientation.sumRay op (Orientation.unitOr h₀))
    -- (3) the chart centred at `y`, with the kept points and the anchor of the lower floor
    (ha : Orientation.Near a g Df d.op) {o : Orientation.Or Dg} (hop : Orientation.glue ha op = Orientation.levelOr d Orientation.lineK o)
    -- (4) the points on the cylinders are removed; the orientations of variations and constraints
    (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ H') (c'.op B' S) Dg) {κK : Orientation.Or (Orientation.zK K)} {κ₂ : Orientation.Or (Orientation.zK V₂)} {κ₁ : Orientation.Or (Orientation.zK V₁)} {ν₂ : Orientation.Or (Orientation.zK N₂)} {ν₁ : Orientation.Or (Orientation.zK N₁)} {q₂ : Orientation.Or T₂} {q₁ : Orientation.Or T₁} {rS : Orientation.Or S}
    (ho : Orientation.glue hΘ (Orientation.constrOr c' B' (Orientation.conjOr δv (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δv) (Orientation.sumK (Orientation.sumK κ₂ κ₁) κK)) (Orientation.conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δN) (Orientation.sumK ν₂ ν₁)) rS) = o)
    -- (5) variations, constraints and levels of the glued vectors
    (hfl : Orientation.IsFloorGluing s₂ s₁ d s c' A Θ a δv lev v₀)
    -- (6) the necks: `(-1)^m = K⁺`
    {m : ℕ} (hQ : ∀ {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G' × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H' × H₀)} (Q : Orientation.PathNear A₀ Γ₀ (Orientation.matchOp T₁ T₂) (Orientation.prodOp S Φ)), Orientation.IsGluing s₂ s₁ d s sF c' M Q Θ a g δv δN lev v₀ → Q.map (Orientation.stackMatchOr κK q₂ q₁) = Orientation.sgn m (Orientation.sumRay rS (Orientation.unitOr h₀)))
    -- (7) each floor is its curve and its cylinders; `(-1)^{k_u}`, `(-1)^{k_v}` split the words of the floors and nothing else.
    -- Orbits which are not good: at a cylinder with one end free and one end at the interface the marker of `e` at the free end is on the line of the marker of `d` or `d'` at the interface; at a matched pair the frames of (6) are those of the markers of `d'`, `d`
    {Au : L₂ ≃L[ℝ] (XX bu × C)} {Gu : F₂ ≃L[ℝ] (WW bu × D)} {Av : L₁ ≃L[ℝ] (XX bv × C')} {Gv : F₁ ≃L[ℝ] (WW bv × D')} {Cu : FredholmOp C D} {Cv : FredholmOp C' D'}
    (nu : Orientation.Near Au Gu s₂.op (Orientation.prodOp Tu Cu)) (nv : Orientation.Near Av Gv s₁.op (Orientation.prodOp Tv Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) {ku kv : ℕ}
    (h₂ : Orientation.glue nu (Orientation.levelOr s₂ Orientation.lineK (Orientation.constrOr c₂ B₂ κ₂ ν₂ q₂)) = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)))
    (h₁ : Orientation.glue nv (Orientation.levelOr s₁ Orientation.lineK (Orientation.constrOr c₁ B₁ κ₁ ν₁ q₁)) = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hcoord : BlockData.IsFloorCoord (X := XX) (W := WW) (C := C × C') (D := D × D') 𝔅 bu bv (Orientation.faceE (t.trans s) Au Av) (Orientation.faceF (k.trans sF) Gu Gv) T₀.1 (Orientation.prodOp Cu Cv).1 ρ₀)
    -- (9) the words: `K⁺ K_{u⁺} K_{v⁺} = faceSign`
    (hr : (-1 : ℚ) ^ (m + (ku + kv)) = r) : BlockInputs 𝔅 bu bv T₀ Tu Tv ox ou ov r :=
  .mk (n.trans nT) hV hN (M.before n) h₀ ((M.map_before n ox).trans hw) ha hop hΘ ho (hfl.before t) (fun Q h => hQ Q h.of_before) nu nv iu iv h₂ h₁ hρ₀ hcoord hr

/-- `BlockInputs.of_chart` with the inputs (3) and (4) as statements of existence. -/
theorem BlockInputs.of_chart_ex {t : EB ≃L[ℝ] EE} {k : FB ≃L[ℝ] FF} (n : Orientation.Near t k T₀ T)
    -- (1) the two floors at `x`; even dimensions
    (nT : Orientation.Near s sF T (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp s₂.op s₁.op))) (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁))
    -- (2) the transport from `x` to `y`, all `r_l(y) > 0`: `w` is the limit of the orientations at `y`
    (M : Orientation.PathNear A Γ T (Orientation.prodOp Df Φ)) (h₀ : Orientation.IsIso Φ) {op : Orientation.Or Df} (hw : M.map (Orientation.glue n ox) = Orientation.sumRay op (Orientation.unitOr h₀))
    -- (3) the chart centred at `y`, with the kept points and the anchor of the lower floor
    {o : Orientation.Or Dg} (hop : ∃ ha : Orientation.Near a g Df d.op, Orientation.glue ha op = Orientation.levelOr d Orientation.lineK o)
    -- (4) the points on the cylinders are removed; the orientations of variations and constraints
    {κK : Orientation.Or (Orientation.zK K)} {κ₂ : Orientation.Or (Orientation.zK V₂)} {κ₁ : Orientation.Or (Orientation.zK V₁)} {ν₂ : Orientation.Or (Orientation.zK N₂)} {ν₁ : Orientation.Or (Orientation.zK N₁)} {q₂ : Orientation.Or T₂} {q₁ : Orientation.Or T₁} {rS : Orientation.Or S}
    (ho : ∃ hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ H') (c'.op B' S) Dg, Orientation.glue hΘ (Orientation.constrOr c' B' (Orientation.conjOr δv (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δv) (Orientation.sumK (Orientation.sumK κ₂ κ₁) κK)) (Orientation.conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δN) (Orientation.sumK ν₂ ν₁)) rS) = o)
    -- (5) variations, constraints and levels of the glued vectors
    (hfl : Orientation.IsFloorGluing s₂ s₁ d s c' A Θ a δv lev v₀)
    -- (6) the necks: `(-1)^m = K⁺`
    {m : ℕ} (hQ : ∀ {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G' × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H' × H₀)} (Q : Orientation.PathNear A₀ Γ₀ (Orientation.matchOp T₁ T₂) (Orientation.prodOp S Φ)), Orientation.IsGluing s₂ s₁ d s sF c' M Q Θ a g δv δN lev v₀ → Q.map (Orientation.stackMatchOr κK q₂ q₁) = Orientation.sgn m (Orientation.sumRay rS (Orientation.unitOr h₀)))
    -- (7) each floor is its curve and its cylinders; `(-1)^{k_u}`, `(-1)^{k_v}` split the words of the floors and nothing else.
    -- Orbits which are not good: at a cylinder with one end free and one end at the interface the marker of `e` at the free end is on the line of the marker of `d` or `d'` at the interface; at a matched pair the frames of (6) are those of the markers of `d'`, `d`
    {Au : L₂ ≃L[ℝ] (XX bu × C)} {Gu : F₂ ≃L[ℝ] (WW bu × D)} {Av : L₁ ≃L[ℝ] (XX bv × C')} {Gv : F₁ ≃L[ℝ] (WW bv × D')} {Cu : FredholmOp C D} {Cv : FredholmOp C' D'}
    (nu : Orientation.Near Au Gu s₂.op (Orientation.prodOp Tu Cu)) (nv : Orientation.Near Av Gv s₁.op (Orientation.prodOp Tv Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) {ku kv : ℕ}
    (h₂ : Orientation.glue nu (Orientation.levelOr s₂ Orientation.lineK (Orientation.constrOr c₂ B₂ κ₂ ν₂ q₂)) = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)))
    (h₁ : Orientation.glue nv (Orientation.levelOr s₁ Orientation.lineK (Orientation.constrOr c₁ B₁ κ₁ ν₁ q₁)) = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hcoord : BlockData.IsFloorCoord (X := XX) (W := WW) (C := C × C') (D := D × D') 𝔅 bu bv (Orientation.faceE (t.trans s) Au Av) (Orientation.faceF (k.trans sF) Gu Gv) T₀.1 (Orientation.prodOp Cu Cv).1 ρ₀)
    -- (9) the words: `K⁺ K_{u⁺} K_{v⁺} = faceSign`
    (hr : (-1 : ℚ) ^ (m + (ku + kv)) = r) : BlockInputs 𝔅 bu bv T₀ Tu Tv ox ou ov r :=
  hop.elim fun ha hop => ho.elim fun hΘ ho => .of_chart n nT hV hN M h₀ hw ha hop hΘ ho hfl hQ nu nv iu iv h₂ h₁ hρ₀ hcoord hr

end Chart


/-! ## 3. The statement -/

/-- What has to be proved about the actual objects: for one germ whose parts are the floors, the isomorphisms, the decoration with the free ends in the right order, and the inputs for each pair of related operators. In the last instance `par` is the parity `𝔉.orbPar` of the frames and `o` the orientation `limDeco`. -/
def HasFloorInputs (par : orbits H → ZMod 2) (Cls : Building H 3 (δ.δ 0).δ → Prop) (o : DecoOrientation hF bp) : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0), Cls v → Cls u → ∀ (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), Fits M d d' →
    ∀ {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) {bv bu : 𝒥}, IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu →
        ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
              (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T), FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h → (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥ →
              (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) →
              ∀ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hS : S ∈ (𝔤.point hys).linSet R.F) (Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F), (𝔤.blockData hys hyb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) →
                BlockInputs (XX := fun b => ↥(𝔤.pointb hyb b).T) (WW := fun b => ↥(𝔤.pointb hyb b).K) (𝔤.blockData hys hyb honto ρ hρ h0) bu bv (ptOpr hF.2 (𝔤.point hys) hS) (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hSb bv)) (readOr hF.2 hys (o x T e hys) hS) (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)) (faceSign M d d' par)

section OnePair

variable {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G} {bv bu : 𝒥}

/-- **The equation at the face for one pair of related operators.** -/
theorem PartGerm.equation_of_inputs (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet}
    {honto : 𝔤.Onto} {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t} {h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0} {h : ↥(𝔤.point hys).T} (𝔉 : FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h) (hc : (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥)
    {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hS : S ∈ (𝔤.point hys).linSet R.F) {Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F) (hrel : (𝔤.blockData hys hyb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb))
    {ox : Orientation.Or (ptOpr hF.2 (𝔤.point hys) hS)} {ou : Orientation.Or (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu))} {ov : Orientation.Or (ptOpr hF.2 (𝔤.pointb hyb bv) (hSb bv))} {r : ℚ}
    (H : BlockInputs (XX := fun b => ↥(𝔤.pointb hyb b).T) (WW := fun b => ↥(𝔤.pointb hyb b).K) (𝔤.blockData hys hyb honto ρ hρ h0) bu bv (ptOpr hF.2 (𝔤.point hys) hS) (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hSb bv)) ox ou ov r) :
    ∃ j m : ℕ, (-1 : ℚ) ^ m = r ∧ Even (j + (1 + Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) + m)) ∧ Orientation.IsFaceEquation (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (𝔉.isIso_opC hc) ox ou ov j := by
  have nr := 𝔤.near_of_related hys hyb hF.2 𝔉 hc hne hall hS hSb hrel hS (hSb bu) (hSb bv) 0
  exact equation_of_block (XX := fun b => ↥(𝔤.pointb hyb b).T) (WW := fun b => ↥(𝔤.pointb hyb b).K) 𝔉 hne hall hc hrel nr H

end OnePair

/-- **The sign rule from the inputs.** -/
theorem isGluedFloors_of_inputs {Cls : Building H 3 (δ.δ 0).δ → Prop} {o : DecoOrientation hF bp} (H₀ : HasFloorInputs par Cls o) : IsGluedFloors par Cls o := by
  intro v u hv hu cv cu M d d' hfit x T 𝒥 _ xb Tb Y G 𝔤 bv bu hg
  refine (H₀ hv hu cv cu M d d' hfit T Tb 𝔤 hg).imp fun fv H => H.imp fun fu H => H.imp fun e H => ⟨H.1, H.2.1, fun hys hyb honto ρ hρ h0 h 𝔉 hc hout S hS Sb hSb hrel => ?_⟩
  have H₂ := H.2.2 hys hyb honto ρ hρ h0 h 𝔉 hc hout S hS Sb hSb hrel
  have K := PartGerm.equation_of_inputs (hF := hF) hg.ne hg.all 𝔉 hc hS hSb hrel H₂
  exact K

/-- **For floors without nodes.** -/
theorem isGluedFloors_smooth_of_inputs {o : DecoOrientation hF bp} (H₀ : HasFloorInputs par Building.IsSmoothFloor o) : IsGluedFloors par Building.IsSmoothFloor o := isGluedFloors_of_inputs H₀

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["BlockInputs", "mk", "rec", "recOn", "casesOn", "equation_of_inputs", "coordinates_of_inputs", "equation_of_block", "of_chart", "of_chart_ex", "HasFloorInputs", "isGluedFloors_of_inputs"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
