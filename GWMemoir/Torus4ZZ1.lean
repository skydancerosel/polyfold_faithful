import GWMemoir.Torus4ZV4
import GWMemoir.Torus4ZP2
import GWMemoir.Torus4ZM4

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`: the branches combined

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`; read through the 2021 book,
Definition 16.6.5 and Theorem 16.6.6 (p. 739).

Every input of `memoir_theorem_1_12_torus4_zm` except the value of the integral is instantiated
with its proof:

* the chart maps `T4gNodeSmSc`: `t4zf_H0`;
* the bundle transitions `T4zBTrans`: `t4zt_trans` with the fibre charts `t4zr_fibCharts`, the
  hat gluing of forms `t4zg_hatC ∘ t4zw_fwdC`, the constant form transfer `t4zx_transOut` and
  the single-form statements `t4zv_pt` (`t4zv_R1`, `t4zv_null`), as in
  `memoir_theorem_1_12_torus4_zv`;
* the orientation `T4zcModelOrientable`: `t4zo_modelOrientable` from the extension condition
  `t4zo_ext`;
* the covering condition `T4zcCover` (Gromov compactness, `t4zc_gromovCompactness`): the family
  `t4zzQs` chosen by `t4zc_exists_cover`;
* `ev = (ev₁, γ)`, `hev`: `zsEvZ`, `zsEvZ_toFun` (built into `memoir_theorem_1_12_torus4_zs`);
* transversality and general position: `t4zm_isTransversal_zs`, `t4zm_isInGeneralPosition_zs`
  (built into `memoir_theorem_1_12_torus4_zm`).

**The orientation and the sign.** The orientation of the sheet and integral branch (`zsOr hor`,
which is `t4zcOrientationRep … hor`) and the orientation of `memoir_theorem_1_12_torus4_zp` are
the same term once `hor := t4zo_modelOrientable … (t4zo_ext …)` (`t4zzOr_eq_zp`, by `rfl`):
both are built from `hor.choose`, and by proof irrelevance `hor.choose` is the same orientation
for every proof of `T4zcModelOrientable`.  The `+` of `_zp` is the form of its sheet hypothesis,
not a property of that orientation.  `T4zcModelOrientable` asserts only that an invariant
orientation exists and does not single one out, so the sign `ε` of the local sheet frame
`(ξ_b, ∂κ)` against `hor.choose` cannot be computed; the value is stated as `ε · covol(Λ) · 1`
with `ε = ±1`, `ε` being the sign carried by the remaining input.

* `t4zzHor`: the orientation input `t4zo_modelOrientable … (t4zo_ext …)` on the bundle with the
  proved transitions `t4zz_trans`.
* `t4zzHyp (memoir_theorem_1_12_torus4_zm …)`: the one remaining input, the hypothesis `hint`
  of `memoir_theorem_1_12_torus4_zm` at the proved inputs: for some `ε = ±1` and every control
  pair, the ep-groupoid integral of `ev^*τ` over the unperturbed solution set `Λ₀ ∘ ∂̄_J` is
  `ε · covol(Λ) · 1`.
  `t4zi_integral` (`GWMemoir.Torus4ZI5`) derives it from the local sheet formula
  `T4ziSmLocal ε` at the smooth constant maps.
* `memoir_theorem_1_12_torus4_final_of_cover`: Theorem 1.12 for any family with the covering
  condition, from this input.
* **`memoir_theorem_1_12_torus4_final`**: Theorem 1.12 on the chosen family, from this input
  alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck
open Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass Polyfold.SBLocalization GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-! ## 1. The family of nodal charts with the covering condition -/

section Cover

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- The number of nodal centres of the family chosen by `t4zc_exists_cover`. -/
def t4zzN [Fact L.Cocompact] (c₀ : T4gNode L) : ℕ :=
  (t4zc_exists_cover hsq c₀).choose

/-- **The nodal centres chosen by `t4zc_exists_cover`**: the family `t4zFam L c₀ t4zzQs`
satisfies the closed covering condition `T4zcCover` (`t4zz_cover`). -/
def t4zzQs [Fact L.Cocompact] (c₀ : T4gNode L) : Fin (t4zzN L hsq c₀) → TorusQ L :=
  (t4zc_exists_cover hsq c₀).choose_spec.choose

/-- **The covering condition holds for the chosen family** (`t4zc_exists_cover`). -/
theorem t4zz_cover [Fact L.Cocompact] (c₀ : T4gNode L) :
    T4zcCover L J₀ hsq (t4zFam L c₀ (t4zzQs L hsq c₀)) :=
  (t4zc_exists_cover hsq c₀).choose_spec.choose_spec

end Cover

/-! ## 2. The remaining input -/

/-- **The hypothesis `α` of an implication `α → β`.**  The remaining input of
`memoir_theorem_1_12_torus4_final` is `t4zzHyp (memoir_theorem_1_12_torus4_zm …)`, the hypothesis
`hint` of `memoir_theorem_1_12_torus4_zm` at the proved inputs, read off its statement (so the
large integrand of the ep-groupoid integral is elaborated once, in `GWMemoir.Torus4ZM4`).  It
unfolds to

`∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ n U' (hcc : ControlsCompactness n U'),`
`  (trivialPerturbation … hcc (zsOr hor) …).integral (ev^*τ) = ε · covol(Λ) · 1`:

for every control pair `(n, U')`, the ep-groupoid integral of `ev^*τ` over the unperturbed
solution set `Λ₀ ∘ ∂̄_J` (the constant maps), with the orientation inherited from `zsOr hor`, is
`ε · covol(Λ) · 1`; it does not depend on the proof of the covering condition passed to
`memoir_theorem_1_12_torus4_zm`.  `t4zi_integral` (`GWMemoir.Torus4ZI5`) gives the inner clause
from the local sheet formula `T4ziSmLocal ε` at the smooth constant maps over `χ⁻¹(B̄(−1, ½))`
(sheet `(e, κ) ↦ (κ, [ξ_e])`, `ε` the sign of the frame `(ξ_b, ∂κ)` against the orientation of
`T̂`), and `t4zj_smLocal` (`GWMemoir.Torus4ZJ2`) gives `T4ziSmLocal ε` from `T4zjSmLocalPt`. -/
abbrev t4zzHyp {α β : Prop} (_ : α → β) : Prop := α


/-! ## 3. Theorem 1.12 for a family with the covering condition -/

section OfCover

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L) (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "H0" => t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs
local notation "hLK" => t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "hKK" => t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "HS" => t4zh_same L hsq hskew As δs h0s hmonos c₀ qs (hLK) (hKK)

set_option quotPrecheck false in
local notation "HT" => t4zx_transOut L hsq As δs h0s hmonos c₀

set_option quotPrecheck false in
local notation "HC" => t4zr_fibCharts (hskew := hskew) (hLK) (hKK)
  (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zg_hatC hδs (t4zw_fwdC (HT) hδs (t4zv_pt L hsq As Gs δs h0s hmonos c₀ qs)))

include hδs in
/-- **The bundle transitions `T4zBTrans` on `Z_{0,4}(T^{2n})`, proved** (`t4zt_trans` with the
fibre charts of the hat gluing of forms; the term used in `memoir_theorem_1_12_torus4_zv`). -/
theorem t4zz_trans :
    T4zBTrans L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) :=
  t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
    (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) (HS))

local notation "HTr" => t4zz_trans L hsq hskew As Gs δs h0s hmonos c₀ qs hδs

/-- **The orientation input on `Z_{0,4}(T^{2n})`, proved**: `t4zo_modelOrientable` from the
extension condition `t4zo_ext`, on the bundle with the proved transitions `t4zz_trans`. -/
theorem t4zzHor :
    T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (HTr) k' δ'
      hδs :=
  t4zo_modelOrientable L hsq hskew As Gs δs h0s hmonos c₀ qs (H0) (HTr) k' δ' hδs
    (t4zo_ext L hsq hskew As Gs δs h0s hmonos c₀ qs (H0) (HTr))

local notation "HOR" => t4zzHor L hsq hskew As Gs δs h0s hmonos c₀ qs k' δ' hδs
local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HTr)
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HTr)
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HTr) k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HTr) k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HTr)
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HTr) k' δ' hδs
local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ qs (H0) (HTr) k' δ' hδs (HOR)
local notation "EvZ" => zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ qs (H0) (HTr)

/-- **The orientation of the sheet and integral branch is the one of
`memoir_theorem_1_12_torus4_zp`**: at the proved inputs, `zsOr` is
`t4zcOrientationRep … (t4zo_modelOrientable … (t4zo_ext …))`. -/
theorem t4zzOr_eq_zp :
    OZ = t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (HTr) k'
      δ' hδs (t4zo_modelOrientable L hsq hskew As Gs δs h0s hmonos c₀ qs (H0) (HTr) k' δ' hδs
        (t4zo_ext L hsq hskew As Gs δs h0s hmonos c₀ qs (H0) (HTr))) :=
  rfl

/-- `hev`: the continuous map of `ev` is `(ev₁, γ)` (`zsEvZ_toFun`). -/
theorem t4zzEv_toFun [Fact L.Cocompact] (z) :
    ((EvZ).toFun z).down = t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z :=
  rfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` for a family with the covering condition**
(`memoir_theorem_1_12_torus4_zm` with `T4gNodeSmSc`, `T4zBTrans` and `T4zcModelOrientable`
proved: `t4zf_H0`, `t4zz_trans`, `t4zzHor`). -/
theorem memoir_theorem_1_12_torus4_final_of_cover [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hint : t4zzHyp (memoir_theorem_1_12_torus4_zm L hsq hskew As Gs δs h0s hmonos c₀ qs (H0)
      (HTr) k' δ' hδs hcov (HOR) hm₀)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ) (PZ)
        (ιZ) (hdZ) (cZ) (hZ) (OZ) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) ∧
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ≠ 0 :=
  memoir_theorem_1_12_torus4_zm L hsq hskew As Gs δs h0s hmonos c₀ qs (H0) (HTr) k' δ' hδs hcov
    (HOR) hm₀ hint

end OfCover

/-! ## 4. Theorem 1.12 on the chosen family -/

section Final

variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "QS" => t4zzQs L hsq c₀
local notation "H0" => t4zf_H0 L hsq hskew As δs h0s hmonos c₀ (t4zzQs L hsq c₀)
local notation "hLK" => t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ (t4zzQs L hsq c₀))
local notation "hKK" => t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ (t4zzQs L hsq c₀))
local notation "HTr" => t4zz_trans L hsq hskew As Gs δs h0s hmonos c₀ (t4zzQs L hsq c₀) hδs
local notation "HOR" => t4zzHor L hsq hskew As Gs δs h0s hmonos c₀ (t4zzQs L hsq c₀) k' δ' hδs
local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ (QS))
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ (QS))
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS)) (hLK) (hKK)
  (HTr)
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS))
  (hLK) (hKK) (HTr)
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS)) (hLK) (hKK)
  (HTr) k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS))
  (hLK) (hKK) (HTr) k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS)) (hLK) (hKK)
  (HTr)
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS)) (hLK)
  (hKK) (HTr) k' δ' hδs
local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ (QS) (H0) (HTr) k' δ' hδs (HOR)
local notation "EvZ" => zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ (QS) (H0) (HTr)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9).

`Z` is built over the nodal family `t4zFam L c₀ t4zzQs` of `t4zc_exists_cover`, with the strong
bundle `W → Z` over all charts and the proved transitions (`t4zz_trans`: `t4zf_H0`,
`t4zx_transOut`, `t4zv_pt`, `t4zw_fwdC`, `t4zg_hatC`, `t4zr_fibCharts`, `t4zf_coordsK`), the
orientation `zsOr … t4zzHor` (`t4zo_ext`, `t4zo_modelOrientable`), `ev = (ev₁, γ)` (`zsEvZ`,
`hev` by `rfl`), Gromov compactness (`t4zc_gromovCompactness` at `t4zz_cover`), and
transversality and general position of `(∂̄_J, Λ₀)` (`t4zm_isTransversal_zs`,
`t4zm_isInGeneralPosition_zs`).

**Remaining input (exactly one).** `hint`: for a sign `ε = ±1`, the integral of `ev^*τ` over the
unperturbed solution set `Λ₀ ∘ ∂̄_J` is `ε · covol(Λ) · 1` for every control pair
(`t4zzHyp (memoir_theorem_1_12_torus4_zm …)`, the hypothesis `hint` of
`memoir_theorem_1_12_torus4_zm` at the proved inputs).
`t4zi_integral` (`GWMemoir.Torus4ZI5`) produces its inner clause from the local sheet formula
`T4ziSmLocal ε` at the smooth constant maps; no witness for `T4ziSmLocal` is in the library
yet.  The sign `ε` stays: the orientation is `hor.choose` for `hor : T4zcModelOrientable`,
the same for every proof of `hor` (`t4zzOr_eq_zp`), and its sign against `vol_Λ ⊗ b` is not
determined by `T4zcModelOrientable`.

Then the polyfold of `W → Z` admits bump functions, `∂Z = ∅`, and there is a control pair
`(n, U')` such that every admissible perturbation inherited from the orientation gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = ε · covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_final {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hint : t4zzHyp (memoir_theorem_1_12_torus4_zm L hsq hskew As Gs δs h0s hmonos c₀ (QS) (H0)
      (HTr) k' δ' hδs (t4zz_cover L hsq c₀) (HOR) hm₀)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ (QS)) (hLK) (hKK) (TF) (LF) (FbZ)
        (PZ) (ιZ) (hdZ) (cZ) (hZ) (OZ) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) ∧
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ≠ 0 :=
  memoir_theorem_1_12_torus4_final_of_cover L hsq hskew As Gs δs h0s hmonos c₀ (QS) k' δ' hδs
    (t4zz_cover L hsq c₀) hm₀ hint

end Final

end GWMemoir
