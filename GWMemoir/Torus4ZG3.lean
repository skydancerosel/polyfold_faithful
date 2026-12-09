import GWMemoir.Torus4ZG2

/-!
# The hat gluing of forms on `12 | 34`, III: `T4zrHatC` from the forward family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), §3.3
(Lemma 3.17, pp. 72–74) with Theorem 2.55 (p. 56) for the fibres, §4.3 ((4.18), p. 116).

The inverse families `Ĝ'_j` of `GWMemoir.Torus4ZG2` are local (one map-level right inverse
`Γ(a)` near each parameter).  They agree where two of them are defined (`t4zg_inv_eq`), so one
global family `Ĝ'` restricts to each of them:

* `t4zg_local`: the map-level right inverse near every parameter `a ≠ 0` of a chart
  (`t4k_invFam`, `t4kk_in`);
* **`t4zgInv`**, `t4zgInv_eq`: the global inverse family and its local readings;
* **`t4zg_hatC`**: `T4zgFwdC` and `0 < δ₀` give `T4zrHatC` with `Ĝ' = t4zgInv`;
* `t4zg_fwdC_witness`: `T4zgFwdC` holds on the family without nodal charts (`N = 0`);
* **`memoir_theorem_1_12_torus4_zg`**: `memoir_theorem_1_12_torus4_zr` with `T4zrHatC` replaced
  by the forward family `T4zgFwdC` alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The global inverse family -/

section Glob

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

local notation "E₀" => secSc As δs h0s hmonos
local notation "F₀" => t4zkFS L hsq As δs h0s hmonos
local notation "c" => t4zFam L c₀ qs
set_option quotPrecheck false in
local notation "BL" j => blocks (t4zFam L c₀ qs j).A nodeWeights nodeWeights_spec.1.le
  nodeWeights_spec.2.1

/-- **The map-level right inverse near a parameter of the chart `j`** (`T4nInvFam`). -/
lemma t4zg_local (j : Fin N) (p : t4gOQ L hsq (c j)) (hp : p.1.1 ≠ 0) :
    ∃ BR : Set ℂ × (ℂ → ScOperator (E₀) (BL j)), IsOpen BR.1 ∧ p.1.1 ∈ BR.1 ∧
      (∀ a ∈ BR.1, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) ∧ (∀ n, IsScFam n ℂ (E₀) (BL j) BR.1 BR.2) ∧
      T4nInvRep As δs h0s hmonos c j BR.1 BR.2 := by
  obtain ⟨B, hBo, haB, hB, Γ, hΓ, hrep⟩ :=
    t4k_invFam (L := L) (t4kk_in (As := As) (δs := δs) (h0s := h0s) (hmonos := hmonos) c j)
      p.1.1 hp (t4zg_pt_lt p)
  exact ⟨(B, Γ), hBo, haB, hB, hΓ, hrep⟩

variable {L hsq As Gs δs h0s hmonos c₀ qs}

/-- The chosen chart, point and right inverse at a parameter of the charts. -/
lemma t4zg_pick {a : ℂ} (h : ∃ j, ∃ p : t4gOQ L hsq (c j), p.1.1 = a ∧ a ≠ 0) :
    h.choose_spec.choose.1.1 ≠ 0 := by
  rw [h.choose_spec.choose_spec.1]
  exact h.choose_spec.choose_spec.2

variable (L hsq As δs h0s hmonos c₀ qs) in
open scoped Classical in
/-- **The global inverse family**: at a parameter `a ≠ 0` of the charts, the inverse family
`Ĝ'_j(a)` of a chosen chart `j`; `0` elsewhere. -/
def t4zgInv (R : ScOperator (F₀) (E₀)) (a : ℂ) : ScOperator (F₀) (t4zfSF L hsq c₀) :=
  if h : ∃ j, ∃ p : t4gOQ L hsq (c j), p.1.1 = a ∧ a ≠ 0 then
    t4zgInvOp L hsq c₀ qs h.choose
      (t4zg_local L hsq As δs h0s hmonos c₀ qs h.choose h.choose_spec.choose
        (t4zg_pick h)).choose.2 R a
  else t4zkZero _ _

variable {Ĝ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos)}

/-- **The global inverse family restricts to the inverse family of every chart.** -/
theorem t4zgInv_eq (HF : T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs Ĝ)
    {R : ScOperator (F₀) (E₀)} (hR : ∀ m y, crSc (torusJ L J₀ hsq) Gs δs h0s hmonos m (R m y) = y)
    {j : Fin N} {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL j)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    (p : t4gOQ L hsq (c j)) (hp : p.1.1 ≠ 0) (hpB : p.1.1 ∈ B) :
    t4zgInv L hsq As δs h0s hmonos c₀ qs R p.1.1 = t4zgInvOp L hsq c₀ qs j Rf R p.1.1 := by
  have h : ∃ j, ∃ p' : t4gOQ L hsq (c j), p'.1.1 = p.1.1 ∧ p.1.1 ≠ 0 := ⟨j, p, rfl, hp⟩
  rw [t4zgInv, dif_pos h]
  set j₁ := h.choose
  set p₁ := h.choose_spec.choose
  have hp₁ : p₁.1.1 = p.1.1 := h.choose_spec.choose_spec.1
  obtain ⟨-, hB₁a, hB₁, -, hrep₁⟩ := (t4zg_local L hsq As δs h0s hmonos c₀ qs j₁ p₁
    (t4zg_pick h)).choose_spec
  have e := t4zg_inv_eq HF hR hB₁ hrep₁ hB hrep p₁ p hp₁ (t4zg_pick h) hB₁a hpB
  refine Eq.trans ?_ e
  congr 1
  exact hp₁.symm

/-- **`T4zrHatC` from the forward family**: with an sc-operator right inverse `R` of `D` on `S²`,
`Ĝ' = t4zgInv R` satisfies `T4zrHatC` together with `Ĝ`. -/
theorem t4zg_hatC_of (HF : T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs Ĝ)
    {R : ScOperator (F₀) (E₀)} (hR : ∀ m y, crSc (torusJ L J₀ hsq) Gs δs h0s hmonos m (R m y) = y) :
    T4zrHatC L hsq As Gs δs h0s hmonos c₀ qs Ĝ (t4zgInv L hsq As δs h0s hmonos c₀ qs R) := by
  refine ⟨fun j p hp ξ hξ => ?_, fun j p hp w => ?_, fun j p hp => ?_, fun j p hp => ?_⟩
  · obtain ⟨BR, -, hpB, hB, -, hrep⟩ := t4zg_local L hsq As δs h0s hmonos c₀ qs j p hp
    rw [t4zgInv_eq HF hR hB hrep p hp hpB]
    exact (t4zg_inv_ids HF hB hrep hR p hp hpB).1 ξ hξ
  · obtain ⟨BR, -, hpB, hB, -, hrep⟩ := t4zg_local L hsq As δs h0s hmonos c₀ qs j p hp
    rw [t4zgInv_eq HF hR hB hrep p hp hpB]
    exact (t4zg_inv_ids HF hB hrep hR p hp hpB).2 w
  · refine HF.1 j p hp p.1.2 (saQEta p) (nodeQ_c (c j).q) _ (saQEta_spec p).2.2.1
      (t4n_saQEta_continuous p) (saQEta_spec p).2.1 ?_
    rw [t4mXi_eta p hp]
    rfl
  · obtain ⟨B₁, hB₁o, haB₁, hB₁, hfam₁⟩ := HF.2.2.2 j p hp
    obtain ⟨BR, hB₂o, haB₂, hB₂, hΓ, hrep⟩ := t4zg_local L hsq As δs h0s hmonos c₀ qs j p hp
    have hBo : IsOpen (B₁ ∩ BR.1) := hB₁o.inter hB₂o
    refine ⟨B₁ ∩ BR.1, hBo, ⟨haB₁, haB₂⟩, fun a ha => hB₁ a ha.1, fun n => ⟨?_, ?_⟩⟩
    · exact (hfam₁ n).mono inter_subset_left
    · refine IsScFam.congr hBo (fun a ha => ?_)
        ((t4zgInvOp_isScFam hB₂o hB₂ hΓ hrep R n).mono inter_subset_right)
      obtain ⟨y, rfl, hy⟩ := hB₁ a ha.1
      exact (t4zgInv_eq HF hR hB₂ hrep y hy ha.2).symm

variable (Gs) in
/-- The right inverse of `D` on `S²` chosen for `t4zgInv` (`0 < δ₀`). -/
def t4zgR (hδ : 0 < δs 0) : ScOperator (F₀) (E₀) :=
  (t4zg_exists_rinvS (torusJ L J₀ hsq) Gs δs h0s hmonos hδ).choose

/-- **`T4zrHatC` from the forward family `T4zgFwdC`** (`0 < δ₀`). -/
theorem t4zg_hatC (hδ : 0 < δs 0) (HF : T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs Ĝ) :
    T4zrHatC L hsq As Gs δs h0s hmonos c₀ qs Ĝ
      (t4zgInv L hsq As δs h0s hmonos c₀ qs (t4zgR (L := L) (hsq := hsq) Gs hδ)) :=
  t4zg_hatC_of HF (t4zg_exists_rinvS (torusJ L J₀ hsq) Gs δs h0s hmonos hδ).choose_spec

end Glob

/-! ## 2. Witness -/

section Witness

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)
  (qs : Fin 0 → TorusQ L)

/-- **`T4zgFwdC` is satisfiable**: it holds on the family without nodal charts (`N = 0`). -/
theorem t4zg_fwdC_witness : ∃ Ĝ, T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs Ĝ :=
  ⟨fun _ => t4zkZero _ _, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩

end Witness

/-! ## 3. Theorem 1.12 on `Z_{0,4}(T^{2n})` from the forward hat gluing of forms -/

section Final

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

local notation "H0" => t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs
local notation "hLK" => t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "hKK" => t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "HS" => t4zh_same L hsq hskew As δs h0s hmonos c₀ qs (hLK) (hKK)

variable (Ĝ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0) (HF : T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs Ĝ)

set_option quotPrecheck false in
local notation "GI" => t4zgInv L hsq As δs h0s hmonos c₀ qs (t4zgR (L := L) (hsq := hsq) Gs hδs)

set_option quotPrecheck false in
local notation "HC" => t4zr_fibCharts (hskew := hskew) (hLK) (hKK)
  (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j)) (t4zg_hatC hδs HF)

set_option quotPrecheck false in
local notation "HT" => t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) (HS))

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
`memoir_theorem_1_12_torus4_zr` with the hat gluing of forms given by its forward direction alone
(`T4zgFwdC`, satisfiable by `t4zg_fwdC_witness`): the inverse direction is built from the
map-level right inverse of the gluing, the filled section and a right inverse of `D` on `S²`
(`t4zg_hatC`). -/
theorem memoir_theorem_1_12_torus4_zg [Fact L.Cocompact]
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
  memoir_theorem_1_12_torus4_zr L hsq hskew As Gs δs h0s hmonos c₀ qs Ĝ (GI)
    (t4zg_hatC hδs HF) k' δ' hδs hcs o ho ev hev hm₀ hsheet

end Final

end GWMemoir
