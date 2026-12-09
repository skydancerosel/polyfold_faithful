import GWMemoir.Torus4ZV3

/-!
# The hat gluing of single forms on `12 | 34`, VII: (R1) and Theorem 1.12

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (pp. 84, 116) and
Theorem 1.12 (p. 9).

For a matching continuous section `η` with representative `v` and the section `x` of the sphere
chart with `ξ_x = e + G ∘ M_{c(a)}⁻¹`, the form `ν = (π^{0,1} dη + κ) + (1 - π̂_a)(π^{0,1} dη + κ)`
is anti-linear, is represented by the filled section `T_a v = ρ_a (D v + K_a v)` on the nodal
atlas (`t4zf_isFormRep_D`, `zv_kap_rep`, `zyTheta_rep`), and its hat gluing equals
`π^{0,1} dξ_x` off the images under `M_{c(a)}` of the nodes and of the seams of the neck charts
(`zv_hat_pt`), a set null in the disc charts of the sphere atlas (`zvZ_null`).

* **`t4zv_R1`**: the clause `T4zyR1`;
* **`t4zv_pt`**: `T4zwPt`, from `t4zv_R1` and `t4zv_null`;
* **`memoir_theorem_1_12_torus4_zv`**: `memoir_theorem_1_12_torus4_zy` without its hypotheses
  `T4zyR1` and `T4zyNull`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

section R1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

local notation "c" => t4zFam L c₀ qs

/-- The bad points of the hat gluing on `S²`: the images under `M_{c(a)}` of the nodes and of
the seams of the two neck charts. -/
def zvZ (a : ℂ) : Set S2 :=
  ((fun w => t4kM a (zyPS w)) '' zvSeam ∪ (fun w => t4kM a (t4kI a (zyPS w))) '' zvSeam) ∪
    ((fun _ => t4kM a (pt 2)) '' zvSeam ∪ (fun _ => t4kM a (-pt 2)) '' zvSeam)

lemma zvZ_null (a : ℂ) (i : Fin As.nd) :
    volume {q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈ zvZ a} = 0 := by
  have hM : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) y := fun y =>
    (t4kM a).contMDiff.mdifferentiableAt (by simp)
  have hI : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) y := fun y =>
    (t4kI a).contMDiff.mdifferentiableAt (by simp)
  have h := fun (g : ℝ × ℝ → S2) (hg : ∀ w, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) g w) =>
    zv_push_null As g hg zvSeam_null i
  have e : {q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈ zvZ a} ⊆
      ({q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈
          (fun w => t4kM a (zyPS w)) '' zvSeam} ∪
        {q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈
          (fun w => t4kM a (t4kI a (zyPS w))) '' zvSeam}) ∪
      ({q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈
          (fun _ => t4kM a (pt 2)) '' zvSeam} ∪
        {q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈
          (fun _ => t4kM a (-pt 2)) '' zvSeam}) := by
    rintro q ⟨hq, (hz | hz) | (hz | hz)⟩
    · exact Or.inl (Or.inl ⟨hq, hz⟩)
    · exact Or.inl (Or.inr ⟨hq, hz⟩)
    · exact Or.inr (Or.inl ⟨hq, hz⟩)
    · exact Or.inr (Or.inr ⟨hq, hz⟩)
  refine measure_mono_null e ?_
  refine measure_union_null (measure_union_null ?_ ?_) (measure_union_null ?_ ?_)
  · exact h _ fun w => (hM _).comp w (zy_mdiff_PS w)
  · exact h _ fun w => (hM _).comp w ((hI _).comp w (zy_mdiff_PS w))
  · exact h _ fun w => mdifferentiableAt_const
  · exact h _ fun w => mdifferentiableAt_const

lemma zvZ_side {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (hy : y ∉ zvZ a) :
    ((t4kM a).symm y ≠ pt 2 ∧ (t4kM a).symm y ∉ zyPS '' zvSeam) ∧
      (t4kI a ((t4kM a).symm y) ≠ pt 2 ∧ t4kI a ((t4kM a).symm y) ∉ zyPS '' zvSeam) := by
  have hy' : t4kM a ((t4kM a).symm y) = y := (t4kM a).apply_symm_apply y
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ zvSeam := rfl
  refine ⟨⟨fun h => hy ?_, fun ⟨w, hw, hz⟩ => hy ?_⟩, fun h => hy ?_, fun ⟨w, hw, hz⟩ => hy ?_⟩
  · exact Or.inr (Or.inl ⟨_, h0, by rw [← h, hy']⟩)
  · exact Or.inl (Or.inl ⟨w, hw, by simp only; rw [hz, hy']⟩)
  · have hz : (t4kM a).symm y = -pt 2 := by
      rw [← t4kI_invol ha ((t4kM a).symm y), h, t4kI_pt2 ha]
    exact Or.inr (Or.inr ⟨_, h0, by rw [← hz, hy']⟩)
  · have hz' : (t4kM a).symm y = t4kI a (zyPS w) := by
      rw [hz, t4kI_invol ha]
    exact Or.inl (Or.inr ⟨w, hw, by simp only; rw [← hz', hy']⟩)

set_option quotPrecheck false in
local notation "TA" j => glueFam (torus4NodeJ J₀ hsq) (t4zFam L c₀ qs j).hsm
  (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (t4zFam L c₀ qs j).hG

/-- **(R1): the equation (4.18) for single forms.** -/
theorem t4zv_R1 : T4zyR1 L hsq As Gs δs h0s hmonos c₀ qs := by
  intro j p hp η ηf e x hr hc hm hx
  set a := p.1.1 with hadef
  have haΛ : a ∈ t4kΛ := zr_mem_t4kΛ p hp
  have hlt := t4zg_pt_lt p
  have hsmall : GlueSmall (c j).hG a := t4zg_glueSmall (c j).hG hp hlt
  have hR : saSig (c j).hG + 3 ≤ glLength a / 2 := zy_saSig_le (c j).hG hp hlt
  set D : Form E twoSpheres := projF J₀ (dForm ηf) with hD
  set κ : Form E twoSpheres := zvKap J₀ a ηf (ηf (Sum.inl (pt 2)))
    (zvC (c j).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 a η.1) with hκ
  refine ⟨(D + κ) + zyTheta a (D + κ), ?_, ?_, ?_⟩
  · have hDa : IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres (fun _ => nodeQ_c (E := E) c₀.q) D :=
      fun y _ => projF_mem (X := twoSpheres) (torus4NodeJ J₀ hsq) (nodeQ_c c₀.q) _ y
    have hKa : IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres (fun _ => nodeQ_c (E := E) c₀.q) κ :=
      zv_kap_isAntiOff (torus4NodeJ J₀ hsq) (nodeQ_c c₀.q) ηf _ _
    have hDK := hDa.add _ hKa
    exact hDK.add _ (zyTheta_isAntiOff _ _ haΛ hDK)
  · have hr0 : IsRep (A := c₀.A) ηf η.1 := (t4z_isRep_iff c₀.A (nodeQ_c (qs j))).1 hr
    have hDr : IsFormRep (A := (c j).A) D (t4zfD L hsq (c j) 0 η).1 := by
      have h := t4zf_isFormRep_D L hsq c₀ (qs j) η hc hr0
      rw [t4zfTo_val] at h
      exact (t4zf_isFormRep_iff c₀.A (nodeQ_c (qs j)) _ _ _).2 h
    have hKr := zv_kap_rep haΛ (c j).hA (c j).h1 (c j).hG hR hr hm J₀
    have hS := hDr.add hKr
    have hT := (zyTheta_rep haΛ (c j).hA (c j).h1 (c j).hG hR hS).smul 1
    rw [one_smul] at hT
    have hall := hS.add hT
    erw [t4zhTo_val]
    rw [glueFam_of _ _ _ _ _ _ _ _ _ _ hsmall, filledOp_val]
    exact (t4zf_isFormRep_iff c₀.A (nodeQ_c (qs j)) _ _ _).1 hall
  · have hz : zwHat a ((D + κ) + zyTheta a (D + κ)) = zwHat a (D + κ) := by
      have h := zwHat_sub a ((D + κ) + zyTheta a (D + κ)) (zyTheta a (D + κ))
      rw [add_sub_cancel_right, zwHat_zyTheta haΛ, sub_zero] at h
      exact h.symm
    rw [hz]
    have hbase := zr_isFormRep_crSc (J := torusJ L J₀ hsq) Gs x
    refine zv_isFormRep_congr As (zvZ a) (zvZ_null L As a) (fun y hy => ?_) hbase
    obtain ⟨⟨h1a, h1b⟩, h2a, h2b⟩ := zvZ_side haΛ hy
    have h1 := zv_mdiff_side (c j).hA (c j).h1 (c j).hG hc hr (Sum.inl _) h1a h1b
    have h2 := zv_mdiff_side (c j).hA (c j).h1 (c j).hG hc hr (Sum.inr _) h2a h2b
    have ht : torusEta x = fun y => e + nodeSec_G stdCutoff a ηf ((t4kM a).symm y) := by
      rw [hx]; funext y; rw [t4kM_symm_eq haΛ]
    rw [zv_hat_pt haΛ J₀ ηf _ _ e y h1 h2, ht]
    rfl

/-- **`T4zwPt` holds** on every common-atlas family of nodal charts. -/
theorem t4zv_pt : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs :=
  t4zy_pt L hsq As Gs δs h0s hmonos c₀ qs (t4zv_R1 L hsq As Gs δs h0s hmonos c₀ qs)
    (t4zv_null L hsq As δs h0s hmonos c₀ qs)

end R1

section Final

open Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

variable (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

set_option quotPrecheck false in
local notation "HT" => t4zx_transOut L hsq As δs h0s hmonos c₀

set_option quotPrecheck false in
local notation "GW" => t4zwG L hsq As δs h0s hmonos c₀ (HT)

set_option quotPrecheck false in
local notation "GI" => t4zgInv L hsq As δs h0s hmonos c₀ qs (t4zgR (L := L) (hsq := hsq) Gs hδs)

set_option quotPrecheck false in
local notation "HC" => t4zr_fibCharts (hskew := hskew) (hLK) (hKK)
  (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zg_hatC hδs (t4zw_fwdC (HT) hδs (t4zv_pt L hsq As Gs δs h0s hmonos c₀ qs)))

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
`memoir_theorem_1_12_torus4_zy` with its two hypotheses proved: the equation (4.18) for single
forms (`t4zv_R1`) and the transfer of null representatives (`t4zv_null`). -/
theorem memoir_theorem_1_12_torus4_zv [Fact L.Cocompact]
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
    (t4zw_fwdC (HT) hδs (t4zv_pt L hsq As Gs δs h0s hmonos c₀ qs)) hcs o ho ev hev hm₀ hsheet

end Final

end GWMemoir
