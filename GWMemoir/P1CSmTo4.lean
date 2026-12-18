import GWMemoir.P1CSmTo3
import GWMemoir.P1TSmTo7

/-!
# The corner charts and the smooth chart: the domain map `Θ_C` and its families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

Over `a₁, a₂ ≠ 0` the domain map is `Θ_C = M_{W_C(a₁, a₂)}`, and `W_C` depends on `a₂` only
(`p1cstW_eq`): its points are `χ⁻¹(g(τ i))`, `g = (c, -i c, 1)`, `c = c(a₂)`.

* `p1csW τ a`: the triple `W_C` as a function of the second parameter alone (the standard triple
  off `0 < |a| < 1/2`); **`p1cstW_eq_csW`**; **`contMDiffAt_p1csW`**: `a ↦ W(a)` is `C^∞` into
  `Conf₃`; **`contMDiffAt_p1csMobW`**: `(a, y) ↦ M_{W(a)} y` is jointly `C^∞`;
  `contMDiffAt_p1csMW`: the same for `(a, y) ↦ M_{c(a)}(M_{W(a)} y)`.
* One-parameter families on the blocks of an atlas of `sphere3` (`t4r4_exists_blockFam`):
  `p1cs_exists_wFam` (`η ↦ η ∘ M_{W(a)}`), `p1cs_exists_mwFam` (`η ↦ η ∘ M_{c(a)} ∘ M_{W(a)}`).
* Two-parameter families in `(a₁, a₂)`, composed as in `p1ts_fam_pair`:
  **`p1cs_exists_thFam`** (`η ↦ η ∘ S_{a₁} ∘ M_{W(a₂)}`) and **`p1cs_exists_msFam`**
  (`η ↦ η ∘ M_{c(a₁)} ∘ S_{a₁} ∘ M_{W(a₂)}`).
* The families which consume sections of `twoSpheres` (standard necks, glueing charts), as
  `p1ts_exists_zFam`, `p1ts_exists_aFam`:
  **`p1cs_exists_z1Fam`**: `y ↦ nodeSec_G a₁ ζ (S_{a₁}(M_{W(a₂)} y))`, the first neck;
  **`p1cs_exists_z2Fam`**: `y ↦ nodeSec_G a₂ ζ (M_{W(a₂)} y)`, the second neck;
  **`p1cs_exists_aFam`**: `y ↦ φ(y') η(inl y') + (1 - φ(y')) η(inl e₂)`, `y' = S_{a₁}(M_{W(a₂)} y)`.
* `p1cs_fam_witness`: the parameter set `t4kΛ × t4kΛ` is nonempty.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The triple `W(a)` -/

section W

variable (τ : Equiv.Perm (Fin 3))

open Classical in
/-- **The triple `W_C` as a function of the second gluing parameter**: `χ⁻¹(g(τ i))`,
`g = (c(a), -i c(a), 1)`, for `0 < |a| < 1/2`; the standard triple otherwise. -/
def p1csW (a : ℂ) : p1Conf3 :=
  if h : a ∈ t4kΛ then p1cstWc τ (p1cdPar_c h.1 h.2) (p1cdPar_c h.1 h.2) else p1Std

lemma p1Pt_p1csW {a : ℂ} (h : a ∈ t4kΛ) (i : Fin 3) :
    p1Pt (p1csW τ a) i = nodeU_chart.symm (p1cstG (nodeSa_c a) (τ i)) := by
  rw [p1csW, dif_pos h, p1Pt_p1cstWc, p1cdW, p1cdLab_apply, p1cdV_lab]

/-- **`W_C(a₁, a₂) = W(a₂)`.** -/
theorem p1cstW_eq_csW {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) : p1cstW τ ha0₁ ha₁ ha0₂ ha₂ = p1csW τ a₂ := by
  have h := fun i => (p1cstW_eq τ ha0₁ ha₁ ha0₂ ha₂ i).trans
    (p1Pt_p1csW τ ⟨ha0₂, ha₂⟩ i).symm
  exact Subtype.ext (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))

lemma p1csW_val {a : ℂ} (h : a ∈ t4kΛ) :
    ((p1csW τ a : p1Conf3) : S2 × S2 × S2) =
      (nodeU_chart.symm (p1cstG (nodeSa_c a) (τ 0)),
        nodeU_chart.symm (p1cstG (nodeSa_c a) (τ 1)),
        nodeU_chart.symm (p1cstG (nodeSa_c a) (τ 2))) :=
  Prod.ext (p1Pt_p1csW τ h 0) (Prod.ext (p1Pt_p1csW τ h 1) (p1Pt_p1csW τ h 2))

lemma contDiff_p1cstG (m : Fin 3) : ContDiff ℝ ∞ fun c : ℂ => p1cstG c m := by
  fin_cases m
  · exact (contDiff_id : ContDiff ℝ ∞ fun c : ℂ => c)
  · exact (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun c : ℂ => -Complex.I * c)
  · exact (contDiff_const : ContDiff ℝ ∞ fun _ : ℂ => (1 : ℂ))

lemma p1cs_contDiffAt_c {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ nodeSa_c a :=
  t4kc_contDiff.contDiffAt.congr_of_eventuallyEq
    (by filter_upwards [isOpen_ne.mem_nhds ha] with a' ha' using (t4kc_eq ha').symm)

lemma p1cs_contMDiffAt_pt {a : ℂ} (h : a ∈ t4kΛ) (m : Fin 3) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun a : ℂ => nodeU_chart.symm (p1cstG (nodeSa_c a) m)) a :=
  (contMDiff_holChart_symm (-1) (by norm_num)).contMDiffAt.comp a
    ((contDiff_p1cstG m).contDiffAt.comp a (p1cs_contDiffAt_c h.1)).contMDiffAt

/-- **`a ↦ W(a)` is `C^∞`** into `Conf₃` on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1csW {a : ℂ} (h : a ∈ t4kΛ) :
    ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ (p1csW τ) a := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ (fun a : ℂ =>
      (nodeU_chart.symm (p1cstG (nodeSa_c a) (τ 0)),
        nodeU_chart.symm (p1cstG (nodeSa_c a) (τ 1)),
        nodeU_chart.symm (p1cstG (nodeSa_c a) (τ 2)))) a :=
    (p1cs_contMDiffAt_pt h _).prodMk ((p1cs_contMDiffAt_pt h _).prodMk
      (p1cs_contMDiffAt_pt h _))
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_t4kΛ.mem_nhds h] with a' ha'
  exact p1csW_val τ ha'

/-- **`(a, y) ↦ M_{W(a)} y` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1csMobW {a : ℂ} (h : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => p1Mob (p1csW τ q.1) q.2) (a, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × S2 => ((p1csW τ q.1, q.2) : p1Conf3 × S2)) (a, y) :=
    ((contMDiffAt_p1csW τ h).comp (a, y) contMDiffAt_fst).prodMk contMDiffAt_snd
  have hc : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun q : ℂ × S2 => ((p1csW τ q.1, q.2) : p1Conf3 × S2))) (a, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (a, y) (contMDiff_p1Mob _) hp
  exact hc

/-- The joint map `(a, y) ↦ M_{c(a)}(M_{W(a)} y)`. -/
def p1csMWf (q : ℂ × S2) : S2 := t4kMf (q.1, p1Mob (p1csW τ q.1) q.2)

lemma p1csMW_eq_f {a : ℂ} (h : a ∈ t4kΛ) (y : S2) :
    t4kM a (p1Mob (p1csW τ a) y) = p1csMWf τ (a, y) :=
  t4kM_apply_f h _

/-- **`(a, y) ↦ M_{c(a)}(M_{W(a)} y)` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1csMWf {a : ℂ} (h : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (p1csMWf τ) (a, y) :=
  t4k_comp_contMDiffAt (g := fun q : ℂ × S2 => p1Mob (p1csW τ q.1) q.2) (f := t4kMf)
    (contMDiffAt_p1csMobW τ h y) (t4kMf_contMDiffAt h _)

/-- **The domain map** `Θ_C(a₂) = M_{W(a₂)}`. -/
abbrev p1csTh (a : ℂ) (y : S2) : S2 := p1Mob (p1csW τ a) y

lemma continuous_p1csTh (a : ℂ) : Continuous (p1csTh τ a) :=
  (contMDiff_p1Mob_left (p1csW τ a)).continuous

end W

/-! ## 2. The families on the blocks of an atlas of `sphere3` -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) (τ : Equiv.Perm (Fin 3))

/-- **The family `η ↦ η ∘ M_{W(a)}`** near every `a₀` with `0 < |a₀| < 1/2`. -/
theorem p1cs_exists_wFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1csTh τ a y)) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := fun q : ℂ × S2 => p1Mob (p1csW τ q.1) q.2)
    (N := fun a => p1MAutDiffeo (p1MobAut (p1csW τ a)))
    (fun _ ha y => contMDiffAt_p1csMobW τ ha y) (fun _ _ _ => rfl) As δs h0s hmonos ha₀

/-- **The family `η ↦ η ∘ M_{c(a)} ∘ M_{W(a)}`** near every `a₀` with `0 < |a₀| < 1/2`. -/
theorem p1cs_exists_mwFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (t4kM a (p1csTh τ a y))) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1csMWf τ) (N := fun a => (p1MAutDiffeo (p1MobAut (p1csW τ a))).trans (t4kM a))
    (fun _ ha y => contMDiffAt_p1csMWf τ ha y) (fun _ ha y => p1csMW_eq_f τ ha y) As δs h0s
    hmonos ha₀

/-- **The family `η ↦ η ∘ S_{a₁} ∘ M_{W(a₂)}`** near every `(a₁⁰, a₂⁰)` in `t4kΛ × t4kΛ`. -/
theorem p1cs_exists_thFam {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ q ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1tsS q.1 (p1csTh τ q.2 y))) (U q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₁B₁, hB₁, S, hS, hSr⟩ := p1ts_exists_sFam As δs h0s hmonos ha₁
  obtain ⟨B₂, hB₂o, ha₂B₂, hB₂, V, hV, hVr⟩ := p1cs_exists_wFam As δs h0s hmonos τ ha₂
  refine ⟨B₁ ×ˢ B₂, hB₁o.prod hB₂o, ⟨ha₁B₁, ha₂B₂⟩, prod_mono hB₁ hB₂,
    fun q => (V q.2).comp (S q.1), p1ts_fam_pair hB₁o hB₂o hS hV, fun q hq η v hr => ?_⟩
  have h := hVr q.2 hq.2 _ _ (hSr q.1 hq.1 η v hr)
  rw [ScOperator.comp_apply]
  exact h

/-- **The family `η ↦ η ∘ M_{c(a₁)} ∘ S_{a₁} ∘ M_{W(a₂)}`** near every `(a₁⁰, a₂⁰)` in
`t4kΛ × t4kΛ`. -/
theorem p1cs_exists_msFam {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ q ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (t4kM q.1 (p1tsS q.1 (p1csTh τ q.2 y)))) (U q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₁B₁, hB₁, S, hS, hSr⟩ := p1ts_exists_msFam As δs h0s hmonos ha₁
  obtain ⟨B₂, hB₂o, ha₂B₂, hB₂, V, hV, hVr⟩ := p1cs_exists_wFam As δs h0s hmonos τ ha₂
  refine ⟨B₁ ×ˢ B₂, hB₁o.prod hB₂o, ⟨ha₁B₁, ha₂B₂⟩, prod_mono hB₁ hB₂,
    fun q => (V q.2).comp (S q.1), p1ts_fam_pair hB₁o hB₂o hS hV, fun q hq η v hr => ?_⟩
  have h := hVr q.2 hq.2 _ _ (hSr q.1 hq.1 η v hr)
  rw [ScOperator.comp_apply]
  exact h

end Fam

/-! ## 3. The families which consume sections of `twoSpheres` -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (τ : Equiv.Perm (Fin 3))

/-- **The glued section of the first neck read through `S_{a₁} ∘ M_{W(a₂)}`**: near every
`(a₁⁰, a₂⁰)` in `t4kΛ × t4kΛ`, a family `Z₁(a₁, a₂)` from the blocks of an atlas of `twoSpheres`
(standard necks, glueing charts) to the blocks of an atlas of `sphere3`, in the class
`IsScFam n` for every `n`, mapping the representatives of a continuous matching `ζ` to those of
`y ↦ nodeSec_G a₁ ζ (S_{a₁}(M_{W(a₂)} y))`. -/
theorem p1cs_exists_z1Fam (hA : IsStdNeck A) (hG : GlueCharts A) {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ)
    (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ Z : ℂ × ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Z) ∧
        ∀ q ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (ζ : Section E twoSpheres), IsRep ζ v →
          Continuous ζ → IsMatchingSection twoSpheres ζ →
            IsRep (A := As) (fun y => nodeSec_G stdCutoff q.1 ζ (p1tsS q.1 (p1csTh τ q.2 y)))
              (Z q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₁B₁, hB₁, F, hF, hFr⟩ :=
    t4k_fwdFam_core As δs h0s hmonos A δ h0 hmono (t4kk_transOut hA hG) ha₁.1 ha₁.2
      (le_refl (1 / 2 : ℝ))
  obtain ⟨B₂, hB₂o, ha₂B₂, hB₂Λ, U, hU, hUr⟩ := p1cs_exists_msFam As δs h0s hmonos τ ha₁ ha₂
  set hd := sphere3_sectionsDense q' As δs h0s hmonos
  have hB₁o' : IsOpen (B₁ ×ˢ (univ : Set ℂ)) := hB₁o.prod isOpen_univ
  refine ⟨(B₁ ×ˢ univ) ∩ B₂, hB₁o'.inter hB₂o, ⟨⟨ha₁B₁, mem_univ _⟩, ha₂B₂⟩,
    fun q hq => hB₂Λ hq.2, fun q => (U q).comp (hd.inclOp.comp ((F q.1).comp (ScOperator.id _))),
    fun n => ?_, fun q hq v ζ hr hc hm => ?_⟩
  · have hF' : IsScFam n (ℂ × ℂ) (blocks A δ h0 hmono) (blocks As δs h0s hmonos) (B₁ ×ˢ univ)
        fun q => hd.inclOp.comp ((F q.1).comp (ScOperator.id _)) :=
      ((hF n).sandwich hd.inclOp (ScOperator.id _)).comp_clm (ContinuousLinearMap.fst ℝ ℂ ℂ)
        fun _ hq => hq.1
    exact IsScFam.comp (hB₁o'.inter hB₂o) ((hU n).mono inter_subset_right)
      (hF'.mono inter_subset_left)
  · have hx := (torusEta_spec (F q.1 0 v)).2.1
    rw [hFr q.1 hq.1.1 v ζ hr hc hm] at hx
    have hy := hUr q hq.2 _ _ hx
    have hΛ : q.1 ∈ t4kΛ := (hB₂Λ hq.2).1
    have e : (fun y => nodeSec_G stdCutoff q.1 ζ (nodeSa_mobInv (nodeSa_c q.1)
        (t4kM q.1 (p1tsS q.1 (p1csTh τ q.2 y))))) =
          fun y => nodeSec_G stdCutoff q.1 ζ (p1tsS q.1 (p1csTh τ q.2 y)) := by
      funext y
      rw [t4kM_eq hΛ, nodeSa_mobInv_mob (nodeSa_c_ne_one hΛ.1 hΛ.2) (nodeSa_c_ne_I hΛ.1 hΛ.2)]
    exact p1ns_isRep_congr e hy

/-- **The glued section of the second neck read through `M_{W(a₂)}`**: near every
`(a₁⁰, a₂⁰)` in `t4kΛ × t4kΛ`, a family `Z₂(a₁, a₂)`, in the class `IsScFam n` for every `n`,
mapping the representatives of a continuous matching `ζ` to those of
`y ↦ nodeSec_G a₂ ζ (M_{W(a₂)} y)`. -/
theorem p1cs_exists_z2Fam (hA : IsStdNeck A) (hG : GlueCharts A) {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ)
    (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ Z : ℂ × ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Z) ∧
        ∀ q ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (ζ : Section E twoSpheres), IsRep ζ v →
          Continuous ζ → IsMatchingSection twoSpheres ζ →
            IsRep (A := As) (fun y => nodeSec_G stdCutoff q.2 ζ (p1csTh τ q.2 y))
              (Z q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₂B₁, hB₁, F, hF, hFr⟩ :=
    t4k_fwdFam_core As δs h0s hmonos A δ h0 hmono (t4kk_transOut hA hG) ha₂.1 ha₂.2
      (le_refl (1 / 2 : ℝ))
  obtain ⟨B₂, hB₂o, ha₂B₂, hB₂Λ, U, hU, hUr⟩ := p1cs_exists_mwFam As δs h0s hmonos τ ha₂
  set hd := sphere3_sectionsDense q' As δs h0s hmonos
  set B : Set ℂ := B₁ ∩ B₂ with hBdef
  have hBo : IsOpen B := hB₁o.inter hB₂o
  refine ⟨t4kΛ ×ˢ B, isOpen_t4kΛ.prod hBo, ⟨ha₁, ha₂B₁, ha₂B₂⟩,
    fun q hq => ⟨hq.1, hB₂Λ hq.2.2⟩,
    fun q => (U q.2).comp (hd.inclOp.comp ((F q.2).comp (ScOperator.id _))),
    fun n => ?_, fun q hq v ζ hr hc hm => ?_⟩
  · have h1 : IsScFam n ℂ (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B
        fun a => (U a).comp (hd.inclOp.comp ((F a).comp (ScOperator.id _))) :=
      IsScFam.comp hBo ((hU n).mono inter_subset_right)
        (((hF n).sandwich hd.inclOp (ScOperator.id _)).mono inter_subset_left)
    exact h1.comp_clm (ContinuousLinearMap.snd ℝ ℂ ℂ) fun _ hq => hq.2
  · have hx := (torusEta_spec (F q.2 0 v)).2.1
    rw [hFr q.2 hq.2.1 v ζ hr hc hm] at hx
    have hy := hUr q.2 hq.2.2 _ _ hx
    have hΛ : q.2 ∈ t4kΛ := hB₂Λ hq.2.2
    have e : (fun y => nodeSec_G stdCutoff q.2 ζ (nodeSa_mobInv (nodeSa_c q.2)
        (t4kM q.2 (p1csTh τ q.2 y)))) =
          fun y => nodeSec_G stdCutoff q.2 ζ (p1csTh τ q.2 y) := by
      funext y
      rw [t4kM_eq hΛ, nodeSa_mobInv_mob (nodeSa_c_ne_one hΛ.1 hΛ.2) (nodeSa_c_ne_I hΛ.1 hΛ.2)]
    exact p1ns_isRep_congr e hy

/-- **The section of the first sphere read through `S_{a₁} ∘ M_{W(a₂)}`**: for `φ` smooth on
`S²` and vanishing near `e₂`, near every `(a₁⁰, a₂⁰)` in `t4kΛ × t4kΛ`, a family `A(a₁, a₂)` in
the class `IsScFam n` for every `n`, mapping the representatives of `η` to those of
`y ↦ φ(y') η₁(y') + (1 - φ(y')) η₁(e₂)`, `y' = S_{a₁}(M_{W(a₂)} y)`, `η₁` the restriction of `η`
to the first sphere. -/
theorem p1cs_exists_aFam (hA : IsStdNeck A) (hG : GlueCharts A)
    (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {a₁ a₂ : ℂ}
    (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ Ac : ℂ × ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Ac) ∧
        ∀ q ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (η : Section E twoSpheres), IsRep η v →
          IsRep (A := As) (fun y => φ (p1tsS q.1 (p1csTh τ q.2 y)) •
              η (Sum.inl (p1tsS q.1 (p1csTh τ q.2 y))) +
            (1 - φ (p1tsS q.1 (p1csTh τ q.2 y))) • η (Sum.inl (pt 2))) (Ac q 0 v) := by
  obtain ⟨H, hH⟩ := t4kk_transOut_side As δs h0s hmonos A δ h0 hmono hA hG true φ hφ
  obtain ⟨B, hBo, ha₀B, hBΛ, U, hU, hUr⟩ := p1cs_exists_thFam As δs h0s hmonos τ ha₁ ha₂
  refine ⟨B, hBo, ha₀B, hBΛ, fun q => (U q).comp H, fun n => ?_, fun q hq v η hr => ?_⟩
  · exact IsScFam.comp hBo (hU n) (isScFam_const n B H)
  · have h1 := hUr q hq _ _ (hH η v hr)
    rw [ScOperator.comp_apply]
    exact h1

end Glue

/-- **The parameter set of the families is nonempty**: `(1/4, 1/4) ∈ t4kΛ × t4kΛ`. -/
theorem p1cs_fam_witness : ((1 / 4 : ℂ), (1 / 4 : ℂ)) ∈ t4kΛ ×ˢ t4kΛ :=
  ⟨p1ts_fam_witness.1, p1ts_fam_witness.1⟩

end GWMemoir
