import GWMemoir.Torus4ZY2

/-!
# The hat gluing of single forms on `12 | 34`, III: `π̂_a`, the clauses (R2), (R3) and Theorem 1.12

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §4.3 (the equation (4.18), p. 84) and Theorem 1.12 (p. 9).

On forms `π̂_a` factors through the hat gluing: with `φ = ⊕̂_a ν` read on `S²` and `M = M_{c(a)}`,
`π̂_a ν = (F₃(b) M^* φ, I_a^*(F₄(b) M^* φ))` (`zyPi`, `zy_sub_theta`: `ν - (1 - π̂_a) ν = π̂_a ν`).
A `ρ_a`-invariant representative `ξ` of `ν` with `⊕̂_a ν` represented by `0` thus represents
`π̂_a ν` (`zyTheta_rep`), and `ξ = 0` once a form on `S²` represented by `0` on the sphere atlas
has `π̂_a`-image represented by `0` on the nodal atlas (`T4zyNull`).

* `T4zyR1`: the clause (R1) of `T4zwPt`, the equation (4.18) for single forms;
* `T4zyNull`: the transfer of null representatives through `M_{c(a)}` and `I_a`;
* **`t4zy_R2`**: the clause (R2) of `T4zwPt`; **`t4zy_R3`**: the clause (R3) from `T4zyNull`;
* **`t4zy_pt`**: `T4zyR1` and `T4zyNull` give `T4zwPt`;
* `t4zyR1_witness`, `t4zyNull_witness`: both hold on the family without nodal charts;
* **`memoir_theorem_1_12_torus4_zy`**: `memoir_theorem_1_12_torus4_zx` with `T4zyR1` and
  `T4zyNull` in place of `T4zwPt`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck
open Neck (isCutoff_stdCutoff hatG1 hatG2 hatG3 hatG4)

/-! ## 1. `π̂_a` on forms -/

section Pi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ}

/-- **`π̂_a` on forms**, through the glued form `φ` on `S²`:
`(F₃(b) M^* φ, I_a^*(F₄(b) M^* φ))`, `M = M_{c(a)}`. -/
def zyPi (a : ℂ) (φ : Form E sphere3) : Form E twoSpheres :=
  zyMk a (zwM (fun z => Neck.F3 (zyB a z)) (zwPull (t4kM a) φ))
    (zwM (fun z => Neck.F4 (zyB a z)) (zwPull (t4kM a) φ))

lemma zyMk_eta (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) : zyMk a (zyP ν) (zyQ a ν) = ν := by
  funext x
  rcases x with z | w
  · rfl
  · change zwPull (t4kI a) (zwPull (t4kI a) (zwSide Sum.inr ν)) w = ν (Sum.inr w)
    rw [zwPull_I_I ha]
    rfl

lemma zyMk_sub (ξ₁ ξ₂ η₁ η₂ : Form E sphere3) :
    zyMk a ξ₁ ξ₂ - zyMk a η₁ η₂ = zyMk a (ξ₁ - η₁) (ξ₂ - η₂) := by
  funext x
  rcases x with z | w
  · rfl
  · change zwPull (t4kI a) ξ₂ w - zwPull (t4kI a) η₂ w = zwPull (t4kI a) (ξ₂ - η₂) w
    rw [zwPull_sub']
    rfl

lemma zwPull_M_hat (ν : Form E twoSpheres) :
    zwPull (t4kM a) (zwHat a ν) =
      zwM (zyB a) (zyP ν) + zwM (fun z => 1 - zyB a z) (zyQ a ν) := by
  rw [zwHat, ← zwPull_trans, Diffeomorph.self_trans_symm, zwPull_refl]

lemma zy_coef (b : ℝ) :
    (1 - hatG1 b = Neck.F3 b * b ∧ -hatG2 b = Neck.F3 b * (1 - b)) ∧
      (-hatG3 b = Neck.F4 b * b ∧ 1 - hatG4 b = Neck.F4 b * (1 - b)) := by
  have hγ := (gam_pos' b).ne'
  simp only [hatG1, hatG2, hatG3, hatG4, Neck.F3, Neck.F4]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-- **`ν = (1 - π̂_a) ν + π̂_a ν`**, with `π̂_a ν` through the hat gluing of `ν`. -/
theorem zy_sub_theta (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) :
    ν - zyTheta a ν = zyPi a (zwHat a ν) := by
  have e0 : ν - zyTheta a ν = zyMk a (zyP ν) (zyQ a ν) - zyTheta a ν := by rw [zyMk_eta ha]
  rw [e0, zyTheta, zyMk_sub, zyPi, zwPull_M_hat]
  congr 1
  · funext y
    obtain ⟨⟨e1, e2⟩, -⟩ := zy_coef (zyB a y)
    change zyP ν y - (hatG1 (zyB a y) • zyP ν y + hatG2 (zyB a y) • zyQ a ν y) =
      Neck.F3 (zyB a y) • (zyB a y • zyP ν y + (1 - zyB a y) • zyQ a ν y)
    rw [smul_add, smul_smul, smul_smul, ← e1, ← e2, sub_smul, one_smul, neg_smul]
    abel
  · funext y
    obtain ⟨-, e1, e2⟩ := zy_coef (zyB a y)
    change zyQ a ν y - (hatG3 (zyB a y) • zyP ν y + hatG4 (zyB a y) • zyQ a ν y) =
      Neck.F4 (zyB a y) • (zyB a y • zyP ν y + (1 - zyB a y) • zyQ a ν y)
    rw [smul_add, smul_smul, smul_smul, ← e1, ← e2, sub_smul, one_smul, neg_smul]
    abel

end Pi

/-! ## 2. The clauses (R2), (R3) of `T4zwPt` -/

section Pt

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

local notation "SF" => t4zfSF L hsq c₀
local notation "c" => t4zFam L c₀ qs
set_option quotPrecheck false in
local notation "TA" j => glueFam (torus4NodeJ J₀ hsq) (t4zFam L c₀ qs j).hsm
  (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (t4zFam L c₀ qs j).hG
set_option quotPrecheck false in
local notation "AO" ν => IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres
  (fun _ => nodeQ_c (E := E) c₀.q) ν

/-- **The clause (R1) of `T4zwPt`**, the equation (4.18) for single forms. -/
def T4zyR1 : Prop :=
  ∀ j (p : t4gOQ L hsq (c j)), p.1.1 ≠ 0 →
    ∀ (η : (t4zSE L hsq (c j)) 0) (ηf : Section E twoSpheres) (e : E)
      (x : (secSc As δs h0s hmonos) 0), IsRep ηf η.1 → Continuous ηf →
      IsMatchingSection twoSpheres ηf →
      torusEta x = (fun y => e + nodeSec_G Neck.stdCutoff p.1.1 ηf
        (nodeSa_mobInv (nodeSa_c p.1.1) y)) →
      ∃ ν : Form E twoSpheres, (AO ν) ∧
        IsFormRep (A := c₀.A) ν (t4zhTo L hsq c₀ (qs j) 0 ((TA j) p.1.1 0 η)).1 ∧
        IsFormRep (A := As) (zwHat p.1.1 ν) (crSc (torusJ L J₀ hsq) Gs δs h0s hmonos 0 x).1

/-- **The transfer of null representatives from the sphere atlas to the nodal atlas**: a form
`φ` on `S²` represented by `0` on `As` gives `π̂_a`-images `zyPi a φ` represented by `0` on the
nodal atlas, at the parameters `a ≠ 0` of the charts. -/
def T4zyNull : Prop :=
  ∀ j (p : t4gOQ L hsq (c j)), p.1.1 ≠ 0 → ∀ φ : Form E sphere3,
    IsFormRep (A := As) φ (0 : (fibreBlocks As δs h0s hmonos) 0) →
      IsFormRep (A := c₀.A) (zyPi p.1.1 φ) (0 : (SF) 0).1

/-- **(R2)**: `⊕̂_a π̂_a = ⊕̂_a` on single forms, at the parameters `a ≠ 0` of the charts. -/
theorem t4zy_R2 : ∀ j (p : t4gOQ L hsq (c j)), p.1.1 ≠ 0 → ∀ (ν : Form E twoSpheres) (ξ : (SF) 0),
    (AO ν) → IsFormRep (A := c₀.A) ν ξ.1 →
    ∃ ν' : Form E twoSpheres, (AO ν') ∧
      IsFormRep (A := c₀.A) ν' (t4zhRho L hsq c₀ 0 p.1.1 ξ).1 ∧
      ∀ v : (fibreBlocks As δs h0s hmonos) 0, IsFormRep (A := As) (zwHat p.1.1 ν) v →
        IsFormRep (A := As) (zwHat p.1.1 ν') v := fun _ p hp ν ξ hν hr =>
  zy_R2 L hsq As δs h0s hmonos c₀ hp (t4zg_pt_lt p) (zr_mem_t4kΛ p hp) ν ξ hν hr

/-- **(R3)**: `ker ⊕̂_a ∩ im π̂_a = 0` on single forms, from the transfer of null
representatives. -/
theorem t4zy_R3 (HN : T4zyNull L hsq As δs h0s hmonos c₀ qs) :
    ∀ j (p : t4gOQ L hsq (c j)), p.1.1 ≠ 0 → ∀ (ν : Form E twoSpheres) (ξ : (SF) 0),
    (AO ν) → IsFormRep (A := c₀.A) ν ξ.1 → t4zhRho L hsq c₀ 0 p.1.1 ξ = ξ →
    IsFormRep (A := As) (zwHat p.1.1 ν) (0 : (fibreBlocks As δs h0s hmonos) 0) → ξ = 0 := by
  intro j p hp ν ξ _ hr hfix h0
  have ha := zr_mem_t4kΛ p hp
  have hlt : ‖p.1.1‖ < saA1 c₀.hG := t4zg_pt_lt p
  have hsmall : GlueSmall c₀.hG p.1.1 := t4zg_glueSmall c₀.hG hp hlt
  have hR := zy_saSig_le c₀.hG hp hlt
  have hv := congrArg Subtype.val hfix
  rw [saFLvl_val _ _ _ _ _ _ _ _ _ _ hsmall, sub_eq_self] at hv
  have hθ := zyTheta_rep ha c₀.hA c₀.h1 c₀.hG hR hr
  rw [hv] at hθ
  have hπ := HN j p hp _ h0
  rw [← zy_sub_theta ha] at hπ
  have h2 := hπ.add hθ
  rw [sub_add_cancel] at h2
  have h3 := hr.unique h2
  exact Subtype.ext (by rw [h3, add_zero])

/-- **`T4zwPt` from (R1) and the transfer of null representatives.** -/
theorem t4zy_pt (H1 : T4zyR1 L hsq As Gs δs h0s hmonos c₀ qs)
    (HN : T4zyNull L hsq As δs h0s hmonos c₀ qs) : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs :=
  ⟨H1, t4zy_R2 L hsq As δs h0s hmonos c₀ qs, t4zy_R3 L hsq As δs h0s hmonos c₀ qs HN⟩

end Pt

/-! ## 3. Witnesses -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)

/-- **`T4zyR1` is satisfiable**: it holds on the family without nodal charts. -/
theorem t4zyR1_witness (qs : Fin 0 → TorusQ L) : T4zyR1 L hsq As Gs δs h0s hmonos c₀ qs :=
  fun j => j.elim0

/-- **`T4zyNull` is satisfiable**: it holds on the family without nodal charts. -/
theorem t4zyNull_witness (qs : Fin 0 → TorusQ L) : T4zyNull L hsq As δs h0s hmonos c₀ qs :=
  fun j => j.elim0

end Witness

/-! ## 4. Theorem 1.12 -/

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

variable (H1 : T4zyR1 L hsq As Gs δs h0s hmonos c₀ qs) (HN : T4zyNull L hsq As δs h0s hmonos c₀ qs)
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
  (t4zg_hatC hδs (t4zw_fwdC (HT) hδs (t4zy_pt L hsq As Gs δs h0s hmonos c₀ qs H1 HN)))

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
`memoir_theorem_1_12_torus4_zx` with the clause (R2) of `T4zwPt` proved and (R3) reduced to the
transfer of null representatives: what remains of the hat gluing of forms is the equation (4.18)
for single forms, `T4zyR1`, and `T4zyNull` (both satisfiable, `t4zyR1_witness`,
`t4zyNull_witness`). -/
theorem memoir_theorem_1_12_torus4_zy [Fact L.Cocompact]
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
    (t4zw_fwdC (HT) hδs (t4zy_pt L hsq As Gs δs h0s hmonos c₀ qs H1 HN)) hcs o ho ev hev hm₀ hsheet

end Final

end GWMemoir
