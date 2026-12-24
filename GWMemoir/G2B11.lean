import GWMemoir.G2D11
import GWMemoir.G2E4

/-!
# The zeros of the Cauchy–Riemann section over the charts of `Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
§4.5, for the null-homotopic stable maps of genus `1` with one marked point into `E / Λ`.

`GWMemoir.G2D11` defines the section `g2dFamCR` over the node chart and the torus charts of the
family `g1yfCharts`.  It is read as `∂̄_{J₀}` of the objects, off the nodal points (`G2dCR`).

* **`g2b_CR_iff`**: `G2bCR` of `GWMemoir.G2B9` asks for the values at the nodal points as well.  A
  section with `G2dCR` has `G2bCR` exactly when `∂̄_J u` has the value `0` at the nodal points of
  every object of the chart.  Over `a = 0` a vector of the node chart is read as a form with the
  value `0` at the two nodal points, and `∂̄_{J₀} u` may have another value there; so for the node
  chart the reading is stated as `G2dCR`.
* `g2bNode_val_ne`: over `a ≠ 0` there are no nodal points and the reading is `∂̄_{J₀} u` at
  every point.
* **`g2bFam_eq_zero_iff`**: over every chart the section vanishes exactly at the `J₀`-holomorphic
  objects; `g2bFam_hz`: the implication used for compactness (`GWMemoir.G2E4`).
* `g2bFam_eq_zero_iff_const`: the zeros are the objects whose map is constant.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

section Nodal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)} {Ψ : (gwSub Ob hfin).Uniformizer}
  {Φ : GwIsoFormFam} {C : G2dCh Ψ Φ} {Jt : AlmostComplexStructure E Q}
  {g : ∀ q, C.data.rep.L q}

/-- **The two readings**: for a section which is read as `∂̄_J u` off the nodal points, the
reading is `∂̄_J u` everywhere exactly when `∂̄_J u` has the value `0` at the nodal points of the
objects. -/
theorem g2b_CR_iff (h : G2dCR C Jt g) :
    G2bCR C Jt g ↔
      ∀ q, g2dOff (Ψ.obj q).1.dom ((Ψ.obj q).1.dbar Jt) = (Ψ.obj q).1.dbar Jt := by
  refine ⟨fun h' q => ?_, fun h' => ⟨fun q => (h.val q).trans ?_, h.zero⟩⟩
  · exact eq_of_heq (Sigma.mk.inj ((h.val q).symm.trans (h'.val q))).2
  · exact congrArg (Sigma.mk (Ψ.obj q).1.dom) (h' q)

end Nodal

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  (hJ : ∀ x, J.J x = J₀)

local notation "NP" => g1ydNP L S j hD hF hδ0 isCutoff_stdCutoff
local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff
local notation "CH" =>
  g1yfCharts L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "GF" => g2dFamCR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl

include hJ in
/-- **Over `a ≠ 0` the vector `T_a v` is read as `∂̄_{J₀} u` at every point** of `S_a`. -/
theorem g2bNode_val_ne (x : gwIsoLF_O S j hD hF hδ0 isCutoff_stdCutoff)
    (h : x.down.1.1 ≠ 0) :
    g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 isCutoff_stdCutoff ((NP) x)
        (g2aNVal J S j δ h0 hmono hD hS hF hδ0 hδ G L ((NP) x)) =
      g2bForm (torusJ L J₀ hsq) ((NOb) ((NP) x)) := by
  refine (g2dNode_val L J hsq hskew S j hD F hS hF hδ0 hδ G hJ ((NP) x)).trans
    (g2dForm_of_nodes (torusJ L J₀ hsq) ?_)
  rw [g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff x h]
  rfl

include hJ in
/-- **The zeros over all charts of the family**: the section vanishes at a point exactly when the
object over the point is `J₀`-holomorphic. -/
theorem g2bFam_eq_zero_iff : ∀ (i : Option ι) (q : ((CH) i).O),
    (GF) i q = 0 ↔ (((CH) i).obj q).1.IsHolomorphic (torusJ L J₀ hsq)
  | none => fun z => by
    refine Iff.trans ?_ (g2aNVal_eq_zero_iff J S j δ h0 hmono hD hS hF hδ0 hδ G L hsq hskew hJ z)
    exact ⟨fun h => congrArg (fun v => v.1.down) h, fun h => Subtype.ext (ULift.ext _ _ h)⟩
  | some i => fun z =>
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
      ⟨τ₀ i, (hsl i).mem⟩
    g2bTor_eq_zero_iff_isHolomorphic J hsq hskew S j F hS hF isCutoff_stdCutoff hc0 hc1
      (g1ye_torFam L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1) g1yfOb_finite (hsl i) _ z

include hJ in
/-- **The section vanishes only at `J₀`-holomorphic objects.** -/
theorem g2bFam_hz (i : Option ι) (q : ((CH) i).O) (h : (GF) i q = 0) :
    (((CH) i).obj q).1.IsHolomorphic (torusJ L J₀ hsq) :=
  (g2bFam_eq_zero_iff L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i q).1 h

include hJ in
/-- **The zeros are the constant maps.** -/
theorem g2bFam_eq_zero_iff_const (i : Option ι) (q : ((CH) i).O) :
    (GF) i q = 0 ↔ ∃ x, (((CH) i).obj q).1.u = fun _ => x :=
  (g2bFam_eq_zero_iff L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i q).trans
    (g2e_hol_iff hδ0.le (((CH) i).obj q).2)

end Fam

end GWMemoir
