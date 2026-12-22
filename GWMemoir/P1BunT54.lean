import GWMemoir.P1BunT53

/-!
# The operator families `P1BvgOps` of a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and Lemma 3.17 (pp. 72–74), for the chain `A ∪ B ∪ C` and the normalization
`Θ_C(a₁, a₂) = S_{a₁} ∘ M_{W(a₂)}`.

* `p1bvc_hat_eq`, `p1bvc_up_eq`: the gluing and the splitting read through `Θ_C` as sums of
  one-node gluings and splittings and pull-backs;
* **`p1bvC_exists_ops`**: the operator families `P1BvgOps` of a corner chart near every `(a₁, a₂)`
  with `0 < |a_i| < 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The identities of forms -/

section Id

variable (τ : Equiv.Perm (Fin 3)) {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)

include ha₁ in
lemma p1bvc_S_eq : p1tsS a₁ = p1byS2 a₁ :=
  Diffeomorph.ext fun y => (p1cgSc_eq_S ha₁ y).symm

lemma p1bvThC_pull {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ : Form E sphere3) :
    zwPull (p1bvThC τ a₁ a₂) ξ = zwPull (p1bvWC τ a₂) (zwPull (p1tsS a₁) ξ) := zwPull_trans _ _ ξ

lemma p1bvThC_pull_symm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ : Form E sphere3) :
    zwPull (p1bvThC τ a₁ a₂).symm ξ = zwPull (p1tsS a₁).symm (zwPull (p1bvWC τ a₂).symm ξ) :=
  zwPull_trans (p1tsS a₁).symm (p1bvWC τ a₂).symm ξ

include ha₁ ha₂ in
/-- **The gluing at both nodes read through `Θ_C`.** -/
theorem p1bvc_hat_eq (F : Form E2 chain3.X) :
    p1bvtHat a₁ (p1bvThC τ a₁ a₂) (p1bvQf (p1bvcDn a₂ F)) =
      zwPull (p1bvWC τ a₂) (zwPull (p1tsS a₁) (p1bu1Glu a₁ (p1bvR1 (p1bvcD F)))) +
        zwPull (p1bvWC τ a₂) (p1bu1Glu a₂ (p1bvR2 (p1bvcD F))) := by
  have e : zwPull (p1byS2 a₁) (zwPull (p1byS2 a₁).symm (p1bu1Glu a₂ (p1bvR2 (p1bvcD F)))) =
      p1bu1Glu a₂ (p1bvR2 (p1bvcD F)) := p1bu1_pull_pull_symm _ _
  rw [p1bvtHat, p1bvThC_pull, p1bvc_Qf_Dn, p1bv_glu_split ha₁ ha₂, zwPull_add, zwPull_add,
    p1bvc_S_eq ha₁, e]

include ha₁ ha₂ in
/-- **The splitting at both nodes read through `Θ_C`.** -/
theorem p1bvc_up_eq (φ : Form E2 sphere3) :
    p1bvcUp a₂ (p1bvUf (p1bvtSpl a₁ (p1bvThC τ a₁ a₂) φ)) =
      p1bvcU (p1bvS1 (p1bu1Cut a₁ (zwPull (p1tsS a₁).symm (zwPull (p1bvWC τ a₂).symm φ))) +
        p1bvS2 (p1bu1Cut a₂ (zwPull (p1bvWC τ a₂).symm φ))) := by
  have e : zwPull (p1byS2 a₁) (zwPull (p1byS2 a₁).symm (zwPull (p1bvWC τ a₂).symm φ)) =
      zwPull (p1bvWC τ a₂).symm φ := p1bu1_pull_pull_symm _ _
  rw [p1bvc_Up_Uf, p1bvtSpl, p1bvThC_pull_symm, p1bv_cut_split ha₁ ha₂, p1bvc_S_eq ha₁, e]

end Id

/-! ## 2. The families -/

section Ops

variable (C : NTChart chain3 ntCentre3) (As : SectionAtlas (E := E2) sphere3 ncMU)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (τ : Equiv.Perm (Fin 3))

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
local notation "F2" => fibreBlocks (p1nsCst E2 As) δs h0s hmonos
local notation "F3'" => fibreBlocks (p1nsCst E3 As) δs h0s hmonos

/-- The first and the second gluing parameter. -/
abbrev p1bvπ1 : ℂ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ
abbrev p1bvπ2 : ℂ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ

/-- The pull-back along `M_{W(a₂)}`. -/
lemma p1bvWC_fam {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {q : E} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
    {v₀ : ℂ × ℂ} (h₂ : v₀.2 ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ v₀ ∈ B ∧
      ∃ F : ℂ × ℂ → ScOperator (fibreBlocks A δs h0s hmonos) (fibreBlocks A δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) _ _ B F) ∧
        ∀ v ∈ B, ∀ (ξ : Form E sphere3) (x : (fibreBlocks A δs h0s hmonos) 0), IsFormRep ξ x →
          IsFormRep (A := A) (zwPull (p1bvWC τ v.2) ξ) (F v 0 x) :=
  p1bv_pullFam p1bvπ2 A δs h0s hmonos isOpen_t4kΛ (N := p1bvWC τ)
    (fun _ h y => contMDiffAt_p1csMobW τ h y) (fun _ _ _ => rfl) h₂

/-- The pull-back along `M_{W(a₂)}⁻¹`. -/
lemma p1bvWCi_fam {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {q : E} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
    {v₀ : ℂ × ℂ} (h₂ : v₀.2 ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ v₀ ∈ B ∧
      ∃ F : ℂ × ℂ → ScOperator (fibreBlocks A δs h0s hmonos) (fibreBlocks A δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) _ _ B F) ∧
        ∀ v ∈ B, ∀ (ξ : Form E sphere3) (x : (fibreBlocks A δs h0s hmonos) 0), IsFormRep ξ x →
          IsFormRep (A := A) (zwPull (p1bvWC τ v.2).symm ξ) (F v 0 x) :=
  p1bv_pullFam p1bvπ2 A δs h0s hmonos isOpen_t4kΛ (N := fun a => (p1bvWC τ a).symm)
    (Nf := fun q => p1MobInv (p1csW τ q.1) q.2)
    (fun a h y => p1bv_cmdAt_mobInv (ContMDiffAt.comp (g := p1csW τ) (f := fun q : ℂ × S2 => q.1)
      (a, y) (contMDiffAt_p1csW τ h) contMDiffAt_fst) contMDiffAt_snd) (fun _ _ _ => rfl) h₂

/-- **The gluing at both nodes, as a family.** -/
theorem p1bvC_hatFam {v₀ : ℂ × ℂ} (h₁ : v₀.1 ∈ t4kΛ) (h₂ : v₀.2 ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ v₀ ∈ B ∧ (∀ v ∈ B, v.1 ∈ t4kΛ ∧ v.2 ∈ t4kΛ) ∧
      ∃ H : ℂ × ℂ → ScOperator (ntFib C) (F2), (∀ n, IsScFam n (ℂ × ℂ) _ _ B H) ∧
        ∀ v ∈ B, ∀ (F : Form E2 chain3.X) (x : (ntFib C) 0),
          IsAntiOff jStd chain3.X ntCentre3.fold F → repC F x.1 →
          IsFormRep (A := p1nsCst E2 As)
            (p1bvtHat v.1 (p1bvThC τ v.1 v.2) (p1bvQf (p1bvcDn v.2 F))) (H v 0 x) := by
  obtain ⟨D, hD⟩ := p1bvc_exists_D C
  obtain ⟨R₁, hR₁⟩ := p1bv_exists_R1 C
  obtain ⟨R₂, hR₂⟩ := p1bv_exists_R2 C
  obtain ⟨b₁, o₁, m₁, S, fS, rS⟩ := p1bv_pullFam p1bvπ1 (p1nsCst E2 As) δs h0s hmonos isOpen_t4kΛ
    (N := p1tsS) (fun _ h y => contMDiffAt_p1tsSf h y) (fun _ h y => p1tsS_eq_f h y)
    (v₀ := v₀) h₁
  obtain ⟨b₂, o₂, m₂, W, fW, rW⟩ := p1bvWC_fam δs h0s hmonos τ (p1nsCst E2 As) h₂
  obtain ⟨b₃, o₃, m₃, l₃, G₁, fG₁, rG₁⟩ := p1bv_gluFam p1bvπ1 As δs h0s hmonos (p1csA1E C) C.δ C.h0
    C.hmono (p1bvA1_std C) (p1nsCst_glueCharts (p1csA1_glueCharts C)) (v₀ := v₀) h₁
  obtain ⟨b₄, o₄, m₄, l₄, G₂, fG₂, rG₂⟩ := p1bv_gluFam p1bvπ2 As δs h0s hmonos (p1csA2E C) C.δ C.h0
    C.hmono (p1bvA2_std C) (p1nsCst_glueCharts (p1csA2_glueCharts C)) (v₀ := v₀) h₂
  set B : Set (ℂ × ℂ) := (b₁ ∩ b₂) ∩ (b₃ ∩ b₄) with hB
  have hBo : IsOpen B := (o₁.inter o₂).inter (o₃.inter o₄)
  have s₁ : B ⊆ b₁ := fun _ h => h.1.1
  have s₂ : B ⊆ b₂ := fun _ h => h.1.2
  have s₃ : B ⊆ b₃ := fun _ h => h.2.1
  have s₄ : B ⊆ b₄ := fun _ h => h.2.2
  have f₁ : ∀ n, IsScFam n (ℂ × ℂ) (ntFib C) (F2) B
      fun v => (W v).comp ((S v).comp ((G₁ v).comp (R₁.comp D))) := fun n =>
    IsScFam.comp hBo ((fW n).mono s₂) (IsScFam.comp hBo ((fS n).mono s₁)
      (IsScFam.comp hBo ((fG₁ n).mono s₃) (isScFam_const n B (R₁.comp D))))
  have f₂ : ∀ n, IsScFam n (ℂ × ℂ) (ntFib C) (F2) B
      fun v => (W v).comp ((G₂ v).comp (R₂.comp D)) := fun n =>
    IsScFam.comp hBo ((fW n).mono s₂)
      (IsScFam.comp hBo ((fG₂ n).mono s₄) (isScFam_const n B (R₂.comp D)))
  refine ⟨B, hBo, ⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩⟩, fun v hv => ⟨l₃ v (s₃ hv), l₄ v (s₄ hv)⟩, _,
    fun n => (f₁ n).add (f₂ n), fun v hv F x hF hx => ?_⟩
  have hG := p1bvcD_anti C hF
  have e₀ := hD F x hx
  have e₁ := rW v (s₂ hv) _ _ (rS v (s₁ hv) _ _
    (rG₁ v (s₃ hv) _ _ (p1bvR1_anti hG) (hR₁ _ _ e₀)))
  have e₂ := rW v (s₂ hv) _ _ (rG₂ v (s₄ hv) _ _ (p1bvR2_anti hG) (hR₂ _ _ e₀))
  have e₃ := e₁.add e₂
  have e := p1bvc_hat_eq τ (l₃ v (s₃ hv)) (l₄ v (s₄ hv)) F
  exact (congrArg (fun r => IsFormRep (A := p1nsCst E2 As) (δ := δs) (h0 := h0s)
    (hmono := hmonos) r _) e).mpr e₃

/-- **The splitting at both nodes, as a family with values in the fibre of the chart.** -/
theorem p1bvC_splFam {v₀ : ℂ × ℂ} (h₁ : v₀.1 ∈ t4kΛ) (h₂ : v₀.2 ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ v₀ ∈ B ∧
      ∃ U : ℂ × ℂ → ScOperator (F2) (ntFib C), (∀ n, IsScFam n (ℂ × ℂ) _ _ B U) ∧
        ∀ v ∈ B, ∀ (φ : Form E2 sphere3) (x : (F2) 0),
          IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) φ → IsFormRep (A := p1nsCst E2 As) φ x →
          repC (p1bvcUp v.2 (p1bvUf (p1bvtSpl v.1 (p1bvThC τ v.1 v.2) φ))) (U v 0 x).1 := by
  obtain ⟨T, hT⟩ := p1bvc_exists_U C
  obtain ⟨S₁, hS₁⟩ := p1bv_exists_S1 C
  obtain ⟨S₂, hS₂⟩ := p1bv_exists_S2 C
  have hD0 : DiscsInCharts (p1nsCst E2 As) := fun _ _ _ => mem_extChartAt_source _
  have hFs0 : FormsDense p1bvJ0 (p1nsCst E2 As) δs h0s hmonos :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto contMDiff_const p1bvJ0 _ hD0 δs h0s hmonos
  obtain ⟨P₀, hP₀⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_const
    p1bvJ0 (p1nsCst E2 As) hD0 δs h0s hmonos hFs0
  obtain ⟨b₁, o₁, m₁, Si, fS, rS⟩ := p1bv_pullFam p1bvπ1 (p1nsCst E2 As) δs h0s hmonos isOpen_t4kΛ
    (N := fun a => (p1tsS a).symm) (fun _ h y => contMDiffAt_p1tsSif h y)
    (fun _ h y => p1tsS_symm_eq_f h y) (v₀ := v₀) h₁
  obtain ⟨b₂, o₂, m₂, Wi, fW, rW⟩ := p1bvWCi_fam δs h0s hmonos τ (p1nsCst E2 As) h₂
  obtain ⟨b₃, o₃, m₃, G₁, fG₁, rG₁⟩ := p1bv_cutFam p1bvπ1 As δs h0s hmonos (p1csA1E C) C.δ C.h0
    C.hmono (p1bvA1_std C) (v₀ := v₀) h₁
  obtain ⟨b₄, o₄, m₄, G₂, fG₂, rG₂⟩ := p1bv_cutFam p1bvπ2 As δs h0s hmonos (p1csA2E C) C.δ C.h0
    C.hmono (p1bvA2_std C) (v₀ := v₀) h₂
  have oΛ : IsOpen {v : ℂ × ℂ | v.1 ∈ t4kΛ ∧ v.2 ∈ t4kΛ} :=
    (isOpen_t4kΛ.preimage continuous_fst).inter (isOpen_t4kΛ.preimage continuous_snd)
  set B : Set (ℂ × ℂ) := ((b₁ ∩ b₂) ∩ (b₃ ∩ b₄)) ∩ {v | v.1 ∈ t4kΛ ∧ v.2 ∈ t4kΛ} with hB
  have hBo : IsOpen B := ((o₁.inter o₂).inter (o₃.inter o₄)).inter oΛ
  have s₁ : B ⊆ b₁ := fun _ h => h.1.1.1
  have s₂ : B ⊆ b₂ := fun _ h => h.1.1.2
  have s₃ : B ⊆ b₃ := fun _ h => h.1.2.1
  have s₄ : B ⊆ b₄ := fun _ h => h.1.2.2
  let I₀ : ScOperator (F2) (F2) := (p1ncbIncl hFs0).comp P₀
  let K : ℂ × ℂ → ScOperator (F2) (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) := fun v =>
    (T.comp S₁).comp ((G₁ v).comp ((Si v).comp ((Wi v).comp I₀))) +
      (T.comp S₂).comp ((G₂ v).comp ((Wi v).comp I₀))
  have fI : ∀ n, IsScFam n (ℂ × ℂ) (F2) (F2) B fun v => (Wi v).comp I₀ := fun n =>
    IsScFam.comp hBo ((fW n).mono s₂) (isScFam_const n B I₀)
  have fK : ∀ n, IsScFam n (ℂ × ℂ) (F2) (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) B K := fun n =>
    (IsScFam.comp hBo (isScFam_const n B (T.comp S₁)) (IsScFam.comp hBo ((fG₁ n).mono s₃)
      (IsScFam.comp hBo ((fS n).mono s₁) (fI n)))).add
    (IsScFam.comp hBo (isScFam_const n B (T.comp S₂)) (IsScFam.comp hBo ((fG₂ n).mono s₄) (fI n)))
  have hTadd : ∀ G G' : Form E2 chain3.X, p1bvcU (G + G') = p1bvcU G + p1bvcU G' :=
    fun G G' => funext fun y => ContinuousLinearMap.ext fun w => by
      change p1bvcCut _ _ y • ntGam ntCentre3 y (G y w + G' y w) =
        p1bvcCut _ _ y • ntGam ntCentre3 y (G y w) + p1bvcCut _ _ y • ntGam ntCentre3 y (G' y w)
      rw [map_add, smul_add]
  -- the representatives
  have hrep : ∀ v ∈ B, ∀ (φ : Form E2 sphere3) (x : (F2) 0),
      IsFormRep (A := p1nsCst E2 As) φ (I₀ 0 x) →
      repC (p1bvcUp v.2 (p1bvUf (p1bvtSpl v.1 (p1bvThC τ v.1 v.2) φ))) (K v 0 x) := by
    intro v hv φ x hx
    have e₀ := rW v (s₂ hv) φ _ hx
    have e₁ := hT _ _ (hS₁ _ _ (rG₁ v (s₃ hv) _ _ (rS v (s₁ hv) _ _ e₀)))
    have e₂ := hT _ _ (hS₂ _ _ (rG₂ v (s₄ hv) _ _ e₀))
    have e := (p1bvc_up_eq τ hv.2.1 hv.2.2 φ).trans (hTadd _ _)
    exact (congrArg (fun r => repC r _) e).mpr (e₁.add e₂)
  have hmem : ∀ v ∈ B, ∀ x, K v 0 x ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := by
    intro v hv x
    obtain ⟨φ, hφ, hr⟩ := (fibreSpace_eq_formsSub p1bvJ0 (p1nsCst E2 As) δs h0s hmonos).le
      (P₀ 0 x).2
    exact (fibreSpace_eq_formsSub jStd C.ntAtlas C.δ C.h0 C.hmono).ge
      ⟨_, p1bvcUp_anti hv.2.2 (p1bvUf_anti (p1bvtSpl_anti (p1bvThC_holo τ hv.2.1 v.2) hφ)),
        hrep v hv φ x hr⟩
  refine ⟨B, hBo, ⟨⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩⟩, h₁, h₂⟩, famCodRestrict (nt_formsDense C) K,
    fun n => IsScFam.codRestrict (nt_formsDense C) hBo hmem (fK n), fun v hv φ x hφ hx => ?_⟩
  have h := famCodRestrict_apply (nt_formsDense C) (T := K) (a := v) (hmem v hv) 0 x
  have hm := formsSub_le p1bvJ0 (p1nsCst E2 As) δs h0s hmonos ⟨φ, hφ, hx⟩
  have hp : I₀ 0 x = x := congrArg Subtype.val (hP₀ x hm)
  have hr := hrep v hv φ x (by rw [hp]; exact hx)
  exact (congrArg (fun r => repC (p1bvcUp v.2 (p1bvUf (p1bvtSpl v.1 (p1bvThC τ v.1 v.2) φ))) r)
    h).mpr hr

/-- **The operator families of a corner chart** near every `(a₁, a₂)` with `0 < |a_i| < 1/2`. -/
theorem p1bvC_exists_ops {v₀ : ℂ × ℂ} (h₁ : v₀.1 ∈ t4kΛ) (h₂ : v₀.2 ∈ t4kΛ) :
    ∃ O : P1BvgOps (As := As) δs h0s hmonos (ntFib C) (fun F w => repC F w.1)
      (IsAntiOff jStd chain3.X ntCentre3.fold) (fun v : ℂ × ℂ => v.1)
      (fun v => p1bvThC τ v.1 v.2) (fun v => p1bvcDn v.2) (fun v => p1bvcUp v.2) v₀,
      ∀ v ∈ O.B, v.1 ∈ t4kΛ ∧ v.2 ∈ t4kΛ := by
  obtain ⟨I, hI⟩ := p1bvc_exists_in C As δs h0s hmonos
  obtain ⟨X, hX⟩ := p1bvc_exists_ext C As δs h0s hmonos
  obtain ⟨b₁, o₁, m₁, l₁, H, fH, rH⟩ := p1bvC_hatFam C As δs h0s hmonos τ h₁ h₂
  obtain ⟨b₂, o₂, m₂, U, fU, rU⟩ := p1bvC_splFam C As δs h0s hmonos τ h₁ h₂
  obtain ⟨b₃, o₃, m₃, S, fS, rS⟩ := p1bv_pullFam p1bvπ1 (p1nsCst E3 As) δs h0s hmonos isOpen_t4kΛ
    (N := p1tsS) (fun _ h y => contMDiffAt_p1tsSf h y) (fun _ h y => p1tsS_eq_f h y)
    (v₀ := v₀) h₁
  obtain ⟨b₄, o₄, m₄, W, fW, rW⟩ := p1bvWC_fam δs h0s hmonos τ (p1nsCst E3 As) h₂
  obtain ⟨b₅, o₅, m₅, Si, fSi, rSi⟩ := p1bv_pullFam p1bvπ1 (p1nsCst E3 As) δs h0s hmonos
    isOpen_t4kΛ (N := fun a => (p1tsS a).symm) (fun _ h y => contMDiffAt_p1tsSif h y)
    (fun _ h y => p1tsS_symm_eq_f h y) (v₀ := v₀) h₁
  obtain ⟨b₆, o₆, m₆, Wi, fWi, rWi⟩ := p1bvWCi_fam δs h0s hmonos τ (p1nsCst E3 As) h₂
  set B : Set (ℂ × ℂ) := ((b₁ ∩ b₂) ∩ (b₃ ∩ b₄)) ∩ (b₅ ∩ b₆) with hB
  have hBo : IsOpen B := ((o₁.inter o₂).inter (o₃.inter o₄)).inter (o₅.inter o₆)
  have s₁ : B ⊆ b₁ := fun _ h => h.1.1.1
  have s₂ : B ⊆ b₂ := fun _ h => h.1.1.2
  have s₃ : B ⊆ b₃ := fun _ h => h.1.2.1
  have s₄ : B ⊆ b₄ := fun _ h => h.1.2.2
  have s₅ : B ⊆ b₅ := fun _ h => h.2.1
  have s₆ : B ⊆ b₆ := fun _ h => h.2.2
  exact ⟨{
    B := B
    open_B := hBo
    mem := ⟨⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩⟩, ⟨m₅, m₆⟩⟩
    In := fun v => (W v).comp ((S v).comp I)
    Hq := H
    Us := U
    Ex := fun v => X.comp ((Si v).comp (Wi v))
    hIn := fun n => IsScFam.comp hBo ((fW n).mono s₄)
      (IsScFam.comp hBo ((fS n).mono s₃) (isScFam_const n B I))
    hHq := fun n => (fH n).mono s₁
    hUs := fun n => (fU n).mono s₂
    hEx := fun n => IsScFam.comp hBo (isScFam_const n B X)
      (IsScFam.comp hBo ((fSi n).mono s₅) ((fWi n).mono s₆))
    rIn := fun v hv F x _ hx => by
      have h := rW v (s₄ hv) _ _ (rS v (s₃ hv) _ _ (hI F x hx v.2))
      have e := p1bvThC_pull τ (a₁ := v.1) (a₂ := v.2) (p1bvIf (p1bvcDn v.2 F))
      exact (congrArg (fun r => IsFormRep (A := p1nsCst E3 As) (δ := δs) (h0 := h0s)
        (hmono := hmonos) r _) e).mpr h
    rHq := fun v hv F x hF hx => rH v (s₁ hv) F x hF hx
    rUs := fun v hv φ x hφ hx => rU v (s₂ hv) φ x hφ hx
    rEx := fun v hv ζ x hζ hx => by
      have h := rSi v (s₅ hv) _ _ (rWi v (s₆ hv) _ _ hx)
      have e := p1bvThC_pull_symm τ (a₁ := v.1) (a₂ := v.2) ζ
      have h' := (congrArg (fun r => IsFormRep (A := p1nsCst E3 As) (δ := δs) (h0 := h0s)
        (hmono := hmonos) r _) e).mpr h
      exact hX _ _ hζ h' v.2 }, fun v hv => l₁ v (s₁ hv)⟩

end Ops

end GWMemoir
