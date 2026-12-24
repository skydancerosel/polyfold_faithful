import GWMemoir.G2D9
import GWMemoir.G1YF2

/-!
# The bundle over the charts of the space of null-homotopic stable maps of genus `1` into `E/Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 6–8), §3.6
(pp. 91–98, Proposition 3.39), Theorem 1.10 (p. 7), for the family `g1yfCharts` of
`GWMemoir.G1YF2`: the node chart over `|a| < a₁` and the torus charts over slices `D_i`.

* **`g2dFam`**: the bundle data over all charts of the family, with the action of the groups of the
  charts by the pull-back of forms.
* **`g2dFam_loc`**: the local condition between any two different charts, in one of the two orders.
* **`g2dFamCoc`**: the maps `T_h`, the pull-back of forms by `h⁻¹`, for all transitions `h`;
  `g2dFamCoc_rel`, `g2dFamCoc_eq`: `h^* σ(T_h v) = σ(v)`, and this determines `T_h v`.
* **`g2dFam_data`**: the input `G2cData` of the construction of the strong bundle.
* **`g2dFam_equiv`**, **`g2dFam_sec`**: values which are read as `∂̄_J` of the objects are carried
  to each other by all the maps `T_h`; they form a `G2cSec`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))

local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1
local notation "CH" => g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "IC" => g1yfInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl

/-- **The bundle data over the charts of the family.** -/
def g2dFam : ∀ i : Option ι, G2dCh ((CH) i) (FAM)
  | none => g2dNode L J hsq hskew S j hD F hS hF hδ0 hδ hβ g1yfOb_finite
      (g1yf_node_mem L hsq hskew S j hD hS hF hδ0 hδ hβ)
  | some i =>
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩
    g2dTor J hsq hskew S j F hS hF hβ hc0 hc1 (TF) g1yfOb_finite (hsl i)
      fun z _ => g1yf_tor_mem L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 z

local notation "CF" => g2dFam L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl

/-- **The local condition**: near every transition between two different charts, in one of the two
orders, the pull-back of forms is given by sc-smooth families of sc-operators. -/
theorem g2dFam_loc : ∀ i i' : Option ι, i ≠ i' →
    G2dLoc ((CF) i) ((CF) i') ∨ G2dLoc ((CF) i') ((CF) i)
  | none, none, h => absurd rfl h
  | none, some i, _ => Or.inl <|
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩
    g2dNode_tor_loc L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite (hsl i) _ _
  | some i, none, _ => Or.inr <|
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩
    g2dNode_tor_loc L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite (hsl i) _ _
  | some i, some i', _ => Or.inl <|
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i', (hsl i').mem⟩
    g2dTor_loc J hsq hskew S j F hS hF hβ hc0 hc1 (TF) g1yfOb_finite (hsl i) (hsl i') _ _
      (g2d_torSh_smooth L S j hD hS hF hδ0 hβ hc0 hc1)

/-- **The maps `T_h` of the family**: `h ↦ (h⁻¹)^*` on the forms. -/
def g2dFamCoc : G2cCocycle fun i => ((CF) i).data :=
  g2dCoc (CF) (g2dIso_all (CF) (g2dFam_loc L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl))

local notation "CC" => g2dFamCoc L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl

/-- **`h^* σ(T_h v) = σ(v)`**, `σ` the reading of vectors as forms on the domains. -/
theorem g2dFamCoc_rel (i i' : Option ι) (h : ((CH) i).Trans ((CH) i'))
    (v : ((CF) i).data.rep.L h.src) :
    G2dRel h.mor.1 (((CF) i).sg h.src v.1.down) (((CF) i').sg h.tgt ((CC).T i i' h v).1.down) :=
  g2dCoc_rel (CF) _ i i' h v

/-- **`T_h v` is the only vector of the fibre over the target with this property.** -/
theorem g2dFamCoc_eq {i i' : Option ι} {h : ((CH) i).Trans ((CH) i')}
    {v : ((CF) i).data.rep.L h.src} {w : (FAM).X 0}
    (hw : w ∈ gwIsoFB_L (FAM) (((CF) i').a h.tgt).down.1)
    (hr : G2dRel h.mor.1 (((CF) i).sg h.src v.1.down) (((CF) i').sg h.tgt w)) :
    ((CC).T i i' h v : gwIsoFB_F (FAM)) = ULift.up w :=
  g2dCoc_eq (CF) _ hw hr

/-- **The input of the construction of the strong bundle over `Z`** (`GWMemoir.G2C1`), for `E ≠ 0`
and finitely many slices `D_i` which, together with the `S_a`, `0 < |a| < a₁`, meet all isomorphism
classes of tori. -/
theorem g2dFam_data [Nontrivial E] [Finite ι]
    (hcov : ∀ τ : G1ybSh, (∃ i, ∃ τ' ∈ D i, Nonempty ((g1yb_surf τ).Iso (g1yb_surf τ'))) ∨
      ∃ (a : ℂ) (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2), ‖a‖ < gwIsoKP_a1 A hF ∧
        Nonempty ((g1yb_surf τ).Iso (gwIsoT_surf h0 h))) :
    G2cData (IC) (CC) :=
  g2d_g2cData (CF) (fun _ _ _ => rfl)
    (g1yf_data L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hcov)
    (g2dFam_loc L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl)

variable {Jt : AlmostComplexStructure E (TorusQ L)}
  {γ : ∀ i q, (g2dFam L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl i).data.rep.L q}

/-- **Naturality of `∂̄` in the bundle**: if the values `g_i(q)` are read as `∂̄_J` of the object of
`q` (off the nodal points), then `T_h g_i(s h) = g_{i'}(t h)` for every transition `h` of the
family, also between the node chart and the torus charts. -/
theorem g2dFam_equiv (h : ∀ i, G2dCR ((CF) i) Jt (γ i)) (i i' : Option ι)
    (a : ((CH) i).Trans ((CH) i')) : (CC).T i i' a (γ i a.src) = γ i' a.tgt :=
  G2dCR.equiv (CF) _ h i i' a

/-- **Such values are a Cauchy–Riemann section on the charts.** -/
theorem g2dFam_sec (h : ∀ i, G2dCR ((CF) i) Jt (γ i)) :
    G2cSec (subLabel (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite) Jt (CC) γ :=
  G2dCR.sec (CF) _ h

end GWMemoir
