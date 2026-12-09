import GWMemoir.Torus4ZF2
import GWMemoir.Torus4GlobK6

/-!
# Theorem 1.12 on `Z_{0,4}(T^{2n})` with the fibres over `a = 0` from the common atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), with
§3.6 (Proposition 3.39, p. 98) for the strong bundle `W → Z`.

`memoir_theorem_1_12_torus4_zt` (`GWMemoir.Torus4ZT3`) takes the chart maps `H0` of `12 | 34`
over `a ≠ 0` and the fibre identification `T4zBCoords`.  Here, for the common-atlas family
`t4zFam c₀ qs`:

* `H0` is `t4kk_nodeSmSc` (`GWMemoir.Torus4GlobK6`), so it is no longer a hypothesis;
* `T4zBCoords` comes from `t4zf_coords` (`GWMemoir.Torus4ZF1`), with the fibres over `a = 0`
  identified by the identity of the blocks (`t4zfT`, `t4zf_zero`, `GWMemoir.Torus4ZF2`).

What stays open is the analytic part of the bundle charts:

* `T4zFibCharts … (t4zfT …)`: the fibre charts `Φ(x)` of the nodal charts over `a ≠ 0` into the
  fibre `F₀` of the smooth chart (memoir Lemma 3.17 with Theorem 2.55 for the fibres), a local
  strong bundle isomorphism near each point (`T4zfN`), agreeing with `T` (`T4zfU`);
* `T4zfSame … (t4zfT …)`: the transitions between the charts `(s, j)`, `(s, j')` of one splitting,
  which over `a = 0` are the translations of `t4z_sameZero`, as local strong bundle isomorphisms.

Both hold on the family without nodal charts (`t4zf_fibCharts_witness`, `t4zf_same_witness`).

* **`memoir_theorem_1_12_torus4_zf`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Witnesses -/

section Witness

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)
  (qs : Fin 0 → TorusQ L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) i)
    (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
    (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) hL)
      t4g_csClosed t4g_pointFinite))

/-- **`T4zFibCharts` is satisfiable**: it holds on the family without nodal charts (`N = 0`). -/
theorem t4zf_fibCharts_witness :
    T4zFibCharts L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zfT L hsq hskew As δs h0s hmonos c₀ qs hL h322) :=
  ⟨t4ztE0 L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322,
    t4ztR0 L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322, fun _ _ => rfl, fun _ _ => rfl,
    fun _ j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0,
    fun _ j => j.elim0⟩

/-- **`T4zfSame` is satisfiable**: it holds on the family without nodal charts (`N = 0`). -/
theorem t4zf_same_witness :
    T4zfSame L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zfT L hsq hskew As δs h0s hmonos c₀ qs hL h322) :=
  fun _ j => j.elim0

end Witness

/-! ## 2. Theorem 1.12 on `Z_{0,4}(T^{2n})` -/

section Final

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

include hskew in
/-- **The chart maps of `12 | 34` over `a ≠ 0`** on the family (`t4kk_nodeSmSc`). -/
theorem t4zf_H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j :=
  fun j => t4kk_nodeSmSc hskew (t4zFam L c₀ qs) j

local notation "H0" => t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs
local notation "hLK" => t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "hKK" => t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)

variable
  (HC : T4zFibCharts L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
    (t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
    (t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
    (t4zfT L hsq hskew As δs h0s hmonos c₀ qs
      (t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
      (t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))))
  (HS : T4zfSame L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
    (t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
    (t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
    (t4zfT L hsq hskew As δs h0s hmonos c₀ qs
      (t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
      (t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

include HC HS in
/-- **`T4zBCoords` for the family**, from the fibre charts `HC` and the transitions `HS`. -/
theorem t4zf_coordsK :
    T4zBCoords L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) :=
  t4zf_coords Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j)) HC
    (t4zf_zero L hsq hskew As Gs δs h0s hmonos c₀ qs (hLK) (hKK)) HS

set_option quotPrecheck false in
local notation "HT" => t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs HC HS)

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (HT)
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HT)
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT) k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HT) k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT)
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT) k' δ' hδs

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), as
`memoir_theorem_1_12_torus4_zt` without the chart maps `H0` (now `t4kk_nodeSmSc`) and without
`T4zBCoords` (now `t4zf_coordsK`, with the fibres over `a = 0` from `t4zf_zero`).

The hypotheses: the fibre charts over `a ≠ 0` (`HC`) and the transitions of one splitting (`HS`),
Gromov compactness, an orientation `o` of the canonical representative, an sc-smooth
`ev = (ev₁, γ)`, and the sheet formula at `τ = vol_Λ ⊗ b` (`T4fSheet`).  Then bump functions and
`∂Z = ∅` hold, and there is a control pair `(n, U')` such that every admissible perturbation
inherited from `o` gives `∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zf [Fact L.Cocompact]
    (hcs : GromovCompactness (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ))
    (o : OrientationRep (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (TF) (LF) (FbZ) (PZ) (cZ)) rfl _
      (dbarFunctor_mem_fredholm (hZ)).1)
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ)
      (PZ) (ιZ) (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ) (PZ) (ιZ)
      (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_zt L hsq hskew As Gs δs h0s hmonos c₀ qs (H0)
    (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs HC HS) k' δ' hδs hcs o ho ev hev hm₀
    hsheet

end Final

end GWMemoir
