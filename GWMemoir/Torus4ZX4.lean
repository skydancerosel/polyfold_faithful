import GWMemoir.Torus4ZX3

/-!
# The transfer of forms from the two spheres to the sphere, IV: `T4zwTransOut` and Theorem 1.12

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56),
§3.1 (p. 66) and Theorem 1.12 (p. 9).

The operators of `GWMemoir.Torus4ZX3.zx_transOut_side` between the fibre blocks map the fibre
`H^{2,δ₀}` of the nodal chart into the fibre `H^{2,δ₀}` of the smooth chart: for `φ` vanishing
near `e₂` the form `φ ν_b` is anti-linear on `S²` when `ν` is anti-linear off the nodes
(`zx_isAntiOff_side`), and the fibres are the closures of the representatives of such forms
(`zx_mem_fibre`).

* **`t4zx_transOut`**: `T4zwTransOut` for every node datum `c₀` and every atlas of the sphere.
* **`memoir_theorem_1_12_torus4_zx`**: `memoir_theorem_1_12_torus4_zw` without
  `T4zwTransOut`; what remains of the hat gluing of forms is `T4zwPt`.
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

/-! ## 1. The side of an anti-linear form -/

section Anti

lemma zx_off_nodes {b : Bool} {y : S2} (hy : y ≠ pt 2) :
    ∀ p ∈ twoSpheres.nodes, t4kkι b y ∉ p := by
  intro p hp hx
  have hp' : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  subst hp'
  rcases Sym2.mem_iff.1 hx with h | h <;> cases b <;>
    first | exact hy (Sum.inl_injective h) | exact hy (Sum.inr_injective h) |
      exact Sum.inl_ne_inr h | exact Sum.inr_ne_inl h

lemma zx_j_side (b : Bool) (y : S2) : twoSpheres.j.J (t4kkι b y) = sphere3.j.J y := by
  cases b <;> rfl

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **`φ ν_b` is anti-linear on `S²`** for `ν` anti-linear off the nodes and `φ(e₂) = 0`. -/
lemma zx_isAntiOff_side {J : AlmostComplexStructure E E} {J' : AlmostComplexStructure E Q}
    {c0 : E} {q : Q} (hJ : J'.J q = J.J c0) {b : Bool} {φ : S2 → ℝ} (hφ : φ (pt 2) = 0)
    {ν : Form E twoSpheres} (hν : IsAntiOff J twoSpheres (fun _ => c0) ν) :
    IsAntiOff J' sphere3 (fun _ => q) (zwMul φ (zwSide (t4kkι b) ν)) := by
  intro x _
  by_cases hx : x = pt 2
  · subst hx
    convert Submodule.zero_mem _ using 1
    change φ (pt 2) • _ = 0
    rw [hφ, zero_smul]
  · have h := (NodalSurface.mem_antiLinearForms J twoSpheres).1 (hν (t4kkι b x) (zx_off_nodes hx))
    refine (NodalSurface.mem_antiLinearForms J' sphere3).2 fun v => ?_
    change J'.J q (φ x • ν (t4kkι b x) v) = -(φ x • ν (t4kkι b x) (sphere3.j.J x v))
    rw [map_smul, hJ, h v, smul_neg]
    cases b <;> rfl

end Anti

/-! ## 2. Into the fibre and `T4zwTransOut` -/

section Out

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)

local notation "F₀" => t4zkFS L hsq As δs h0s hmonos
local notation "SF" => t4zfSF L hsq c₀

variable {L hsq As δs h0s hmonos c₀} in
/-- An operator of the fibre blocks mapping the representatives of an anti-linear `ν` to those of
`φ ν_b` maps the fibre of the nodal chart into the fibre of the smooth chart. -/
lemma zx_mem_fibre {b : Bool} {φ : S2 → ℝ} (hφ : φ (pt 2) = 0)
    {G : ScOperator (fibreBlocks c₀.A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (fibreBlocks As δs h0s hmonos)}
    (hG : ∀ (ν : Form E twoSpheres) w, IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres
      (fun _ => nodeQ_c (E := E) c₀.q) ν → IsFormRep (A := c₀.A) ν w →
        IsFormRep (A := As) (zwMul φ (zwSide (t4kkι b) ν)) (G 0 w)) :
    ∀ v ∈ fibreSpace (torus4NodeJ J₀ hsq) c₀.A nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1, G 0 v ∈ fibreSpace (torusJ L J₀ hsq) As δs h0s hmonos := by
  have h0' : ∀ v ∈ formsSub (torus4NodeJ J₀ hsq) c₀.A nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1, G 0 v ∈ formsSub (torusJ L J₀ hsq) As δs h0s hmonos := by
    rintro v ⟨ν, ha, hr⟩
    exact ⟨zwMul φ (zwSide (t4kkι b) ν), zx_isAntiOff_side rfl hφ ha, hG ν v ha hr⟩
  intro v hv
  have hv' : v ∈ closure (formsSub (torus4NodeJ J₀ hsq) c₀.A nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal (s := G 0 '' (formsSub (torus4NodeJ J₀ hsq) c₀.A nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 : Set _))
    (t := (fibreSpace (torusJ L J₀ hsq) As δs h0s hmonos : Set _))
    (by rintro _ ⟨w, hw, rfl⟩; exact formsSub_le _ _ _ _ _ (h0' w hw))
    (isClosed_fibreSpace _ _ _ _ _)
    (image_closure_subset_closure_image (G 0).continuous ⟨v, hv', rfl⟩)

/-- **`T4zwTransOut`**: the constant transfer of forms from the nodal chart to the smooth chart,
for every node datum `c₀` (standard neck charts, glueing charts) and every atlas of `S²`. -/
theorem t4zx_transOut : T4zwTransOut L hsq As δs h0s hmonos c₀ := by
  intro φ hφ
  have hφ2 : φ (pt 2) = 0 := hφ.self_of_nhds
  obtain ⟨G₁, hG₁⟩ := zx_transOut_side As δs h0s hmonos c₀.A nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (torus4NodeJ J₀ hsq) c₀.hA c₀.hG true φ hφ
  obtain ⟨G₂, hG₂⟩ := zx_transOut_side As δs h0s hmonos c₀.A nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (torus4NodeJ J₀ hsq) c₀.hA c₀.hG false φ hφ
  set hd := formsDense_twoSpheres (torus4NodeJ J₀ hsq) c₀.hsm c₀.G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 c₀.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c₀.hG
  set hds := sphere3_formsDense (torusJ L J₀ hsq) q' As δs h0s hmonos
  have hm₁ : ∀ x, (G₁.comp hd.inclOp) 0 x ∈ fibreSpace (torusJ L J₀ hsq) As δs h0s hmonos :=
    fun x => zx_mem_fibre hφ2 hG₁ x.1 x.2
  have hm₂ : ∀ x, (G₂.comp hd.inclOp) 0 x ∈ fibreSpace (torusJ L J₀ hsq) As δs h0s hmonos :=
    fun x => zx_mem_fibre hφ2 hG₂ x.1 x.2
  refine ⟨scCodRestrict hds (G₁.comp hd.inclOp) hm₁, scCodRestrict hds (G₂.comp hd.inclOp) hm₂,
    fun ν w hν hr => ⟨?_, ?_⟩⟩
  · exact hG₁ ν w.1 hν hr
  · exact hG₂ ν w.1 hν hr

end Out

/-! ## 3. Theorem 1.12 -/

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

variable (HP : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

set_option quotPrecheck false in
local notation "HT" => t4zx_transOut L hsq As δs h0s hmonos c₀

set_option quotPrecheck false in
local notation "GW" => t4zwG L hsq As δs h0s hmonos c₀ (HT)

set_option quotPrecheck false in
local notation "GI" => t4zgInv L hsq As δs h0s hmonos c₀ qs (t4zgR (L := L) (hsq := hsq) Gs hδs)

set_option quotPrecheck false in
local notation "HC" => t4zr_fibCharts (hskew := hskew) (hLK) (hKK)
  (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zg_hatC hδs (t4zw_fwdC (HT) hδs HP))

set_option quotPrecheck false in
local notation "HTr" => t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) (HS))

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (HTr)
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

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), as
`memoir_theorem_1_12_torus4_zw` with the constant transfer of forms constructed
(`t4zx_transOut`) in place of `T4zwTransOut`: what remains of the hat gluing of forms is the
statement `T4zwPt` on single forms at the parameters of the charts (satisfiable by
`t4zwPt_witness`). -/
theorem memoir_theorem_1_12_torus4_zx [Fact L.Cocompact]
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
  memoir_theorem_1_12_torus4_zg L hsq hskew As Gs δs h0s hmonos c₀ qs (GW) k' δ' hδs
    (t4zw_fwdC (HT) hδs HP) hcs o ho ev hev hm₀ hsheet

end Final

end GWMemoir
