import GWMemoir.Torus4ZB4
import GWMemoir.Torus4Final4

/-!
# Theorems 1.10, 1.11 and 1.12 on `Z_{0,4}(T^{2n})` with the strong bundle over all charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 and
Proposition 3.39 (pp. 91–98), Theorem 1.11 (p. 8), Theorem 4.6 (p. 101), Theorem 1.12 (p. 9), on
`Z_{0,4}(T^{2n})` with the smooth chart and the nodal charts of the three splittings.

Given the bundle transitions `T4zBTrans` (`GWMemoir.Torus4ZB4`), the strong bundle
`W → Z_{0,4}(T^{2n})` is `mbV` with the strong bundle uniformizers `Ψ̄_i` over all charts
(`t4zbV`, `t4zbFb`), Proposition 3.39 holds on every pair of charts (`t4zb_proposition_3_39`),
Theorem 1.10 gives the strong polyfold bundle (`memoir_theorem_1_10_torus4_zb`), the fibre
representation on the line through `∂̄_J` restricts on every chart to `Dξ` and `fGlue`
(`t4zbFibRep`), `CRProps`, Theorem 1.11 and the index `2n + 2` hold on `Z`, and Theorem 1.12 on `Z`
with `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b` holds with these discharged
(**`memoir_theorem_1_12_torus4_zb`**).

The hypotheses of `memoir_theorem_1_12_torus4_zb`: `T4gNodeSmSc` (the chart maps of `12 | 34`
over `a ≠ 0`), `T4zBTrans` (the bundle transitions), Gromov compactness, the orientation `o`
of the canonical representative, and the sheet formula `T4fSheet`; the smooth chart is built on
an atlas `As` of `S²` at a point of `T^{2n}`, with gluing data `Gs` and `0 < δ₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Bun

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos c hL h322)

local notation "SZ" => gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s
  hmonos c) (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed
  t4g_pointFinite h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)
local notation "HC" => t4zb_hcov L hsq hskew As δs h0s hmonos c hL h322
local notation "HG" => t4zb_hG L hsq hskew As δs h0s hmonos c hL h322
local notation "HS" => t4zb_memS L hsq hskew As δs h0s hmonos c hL h322
local notation "GZ" => t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322
local notation "LZ" => t4zbLabel L hsq hskew As δs h0s hmonos c

/-- **The vector bundle GCT `W → Z_{0,4}(T^{2n})`** (2021 Definition 17.7.1): the fibre over an
object is the fibre of the bundle data of one of its charts. -/
abbrev t4zbV := mbV (HC) hT.choose (HG) (SZ) (HS) hT.choose_spec.1

/-- **The strong bundle uniformizer construction over all charts** (2021 Definition 17.7.3):
`F̄(α) = {Ψ̄_i : Ψ_i ∈ F(α)}`, `Ψ̄_i` the strong bundle uniformizer over the chart `Ψ_i`. -/
abbrev t4zbFb := mbFb (HC) hT.choose (HG) (SZ) (HS) hT.choose_spec.1

local notation "FBZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos c hL h322 hT

/-- **Memoir Proposition 3.39 (1) on `Z_{0,4}(T^{2n})`** (p. 98), on every pair of charts: the
smooth chart and the nodal charts of the three splittings. -/
theorem t4zb_proposition_3_39 : Proposition_3_39 (FBZ) :=
  mb_proposition_3_39 (HC) hT.choose (HG) (SZ) (HS) hT.choose_spec.1

local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos c hL h322 hT

/-- **The covering family `{Ψ̄_i}` of all charts.** -/
abbrev t4zbCover := mbCover (HC) hT.choose (HG) (SZ) (HS) hT.choose_spec.1

local notation "CZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos c hL h322 hT

/-- **Every object carries a strong bundle uniformizer of `F̄`.** -/
theorem t4zb_hasBundleUniformizers : HasBundleUniformizers (FBZ) := fun α => by
  obtain ⟨i, x, hmem, -⟩ := t4f_exists_chart L hsq hskew As δs h0s hmonos c α
  exact ⟨_, i, rfl, hmem⟩

/-- **Memoir Theorem 1.10 on `Z_{0,4}(T^{2n})`** (§3.6, pp. 91–98): `|P| : |W| → Z` carries a
strong polyfold bundle structure over the polyfold structure of `Z`, the bundle of every
covering family. -/
theorem memoir_theorem_1_10_torus4_zb :
    ∃ (hZ : (SZ).IsZhou) (W : StrongPolyfoldBundle (t4zbV L hsq hskew As Gs δs h0s hmonos c hL h322
        hT).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ ∧
      ∀ cb : (ofProposition_3_39 (FBZ) (PZ)).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _
          (t4fLF L hsq hskew As δs h0s hmonos c)) _ cb :=
  memoir_theorem_1_10 (t4fTF L hsq hskew As δs h0s hmonos c) (t4fLF L hsq hskew As δs h0s hmonos c)
    (FBZ) (PZ)
    (HasBundleUniformizers.onClasses (t4zb_hasBundleUniformizers L hsq hskew As Gs δs h0s hmonos c
        hL h322 hT))

variable (k' : ℕ) (δ' : ℝ)

/-- **The fibre representation on `W → Z_{0,4}(T^{2n})`**: `dom α = ℝ ∂̄_J α`,
`ι(∂̄_J α) = g_i(x)` for `α = Ψ_i(x)`, i.e. `Dξ` on the smooth chart and `fGlue` on a nodal
chart. -/
abbrev t4zbFibRep := mbFibRep (HC) hT.choose (HG) (HS) hT.choose_spec.1
  (LZ) (GZ) hT.choose_spec.2 (t4zb_hz0 L hsq hskew As Gs δs h0s hmonos c hL h322)
  (t4zb_hz1 L hsq hskew As Gs δs h0s hmonos c hL h322) k' δ'

local notation "IZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'

theorem t4zbFibRep_dbarInDom : DbarInDom (IZ) :=
  mbFibRep_dbarInDom (HC) hT.choose (HG) (HS) hT.choose_spec.1
    (LZ) (GZ) hT.choose_spec.2 (t4zb_hz0 L hsq hskew As Gs δs h0s hmonos c hL h322)
    (t4zb_hz1 L hsq hskew As Gs δs h0s hmonos c hL h322) k' δ'

local notation "DZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'

variable (hδs : 0 < δs 0)

include hδs in
/-- **`CRProps` on `Z_{0,4}(T^{2n})`** (memoir Propositions 4.7, 4.23, 4.25, pp. 102–121), for
the fibre representation `t4zbFibRep`, from the per-chart statements (`torus4CR_prop_4_7`,
`torus4CR_chartProps` on the smooth chart, `t4nf_prop_4_7_section`, `t4nf_chartProps` on the
nodal charts). -/
theorem t4zb_crProps :
    CRProps (FBZ) (PZ) (IZ)
      (DZ) (CZ) :=
  mb_crProps (HC) hT.choose (HG) (HS) hT.choose_spec.1 (LZ)
    (GZ) hT.choose_spec.2 (t4zb_hz0 L hsq hskew As Gs δs h0s hmonos c hL h322) (t4zb_hz1 L hsq hskew
        As Gs δs h0s hmonos c hL h322) k' δ' (t4zb_h47 L hsq hskew As Gs δs h0s hmonos c hL h322
        hδs)
    (t4zb_hch L hsq hskew As Gs δs h0s hmonos c hL h322 hδs)

local notation "RZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos c
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos c

include hδs in
/-- **Memoir Theorem 1.11 on `Z_{0,4}(T^{2n})`** (p. 8, Fredholm part): `∂̄_J` is an
sc-Fredholm section with tame germs on the model `W_Ψ̄ → X_Ψ` of all charts. -/
theorem memoir_theorem_1_11_torus4_zb :
    ((ofProposition_3_39 (FBZ) (PZ)).modelSEP
      (CZ).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FBZ) (PZ) (IZ)
        (DZ) (CZ)) :=
  mb_theorem_1_11 (HC) hT.choose (HG) (HS) hT.choose_spec.1
    (LZ) (GZ) hT.choose_spec.2 (t4zb_hz0 L hsq hskew As Gs δs h0s hmonos c hL h322)
    (t4zb_hz1 L hsq hskew As Gs δs h0s hmonos c hL h322) k' δ' (TF) (LF) (t4zb_h47 L hsq hskew As Gs
        δs h0s hmonos c hL h322 hδs) (t4zb_hch L hsq hskew As Gs δs h0s hmonos c hL h322 hδs)

/-- **Memoir Theorem 4.6 on `Z_{0,4}(T^{2n})`** (p. 101; `g = 0`, `A = 0`, `k = 4`): the index is
`dim E + 2 = 2n + 2` at every smooth point. -/
theorem torus4_zb_index_4_6
    (o : OrientationRep (dbarSection (TF) (LF) (FBZ) (PZ)
      (IZ) (DZ) (CZ)
      (RZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (TF) (LF) (FBZ)
      (PZ) (CZ)) rfl _
      (dbarFunctor_mem_fredholm (RZ)).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  mb_index_4_6 (HC) hT.choose (HG) (HS) hT.choose_spec.1
    (LZ) (GZ) hT.choose_spec.2 (t4zb_hz0 L hsq hskew As Gs δs h0s hmonos c hL h322)
    (t4zb_hz1 L hsq hskew As Gs δs h0s hmonos c hL h322) k' δ' (TF) (LF) (t4zb_h47 L hsq hskew As Gs
        δs h0s hmonos c hL h322 hδs) (t4zb_hch L hsq hskew As Gs δs h0s hmonos c hL h322 hδs)
        (t4zb_hfi L hsq hskew As Gs δs h0s hmonos c hL h322 hδs) o ho

end Bun

/-! ### Theorem 1.12 on `Z_{0,4}(T^{2n})` -/

section Final

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j)
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL
    hskew H0)
  (t4fH322s hskew H0) hT
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL
    hskew H0)
  (t4fH322s hskew H0) hT k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew
    H0)
  (t4fH322s hskew H0) hT k' δ'
  hδs

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
the strong bundle `W → Z` over all charts (Theorem 1.10, Proposition 3.39), the fibre
representation `t4zbFibRep`, `CRProps` and the index `2n + 2` discharged.

The hypotheses: the chart maps of `12 | 34` over `a ≠ 0` (`T4gNodeSmSc`), the bundle transitions
(`T4zBTrans`), Gromov compactness, an orientation `o` of the canonical representative, an
sc-smooth `ev = (ev₁, γ)`, and the sheet formula at `τ = vol_Λ ⊗ b` (`T4fSheet`).  Then bump
functions and `∂Z = ∅` hold, and there is a control pair `(n, U')` such that every admissible
perturbation inherited from `o` gives `∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not
`0`. -/
theorem memoir_theorem_1_12_torus4_zb [Fact L.Cocompact]
    (hcs : GromovCompactness (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ))
    (o : OrientationRep (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (TF) (LF) (FbZ) (PZ) (cZ)) rfl _
      (dbarFunctor_mem_fredholm (hZ)).1)
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_gamma L hsq hskew As δs h0s hmonos c₀ qs H0 (hZ) hcs o ho
    (torus4_zb_index_4_6 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs o ho) ev hev hm₀ hsheet

end Final

end GWMemoir
