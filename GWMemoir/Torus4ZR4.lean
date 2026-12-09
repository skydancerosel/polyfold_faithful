import GWMemoir.Torus4ZR3

/-!
# `T4zrHatC` from the hat gluing of forms on the glued sphere, before `M_{c(a)}⁻¹`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56),
§3.3 (Lemma 3.17, pp. 72–74) and §4.3 ((4.18), p. 116).

The glued map of a point `p = (a, η)` of `O_q` is read on `S²` as `φ_q(q) + nodeSec_G a η`, and
the chart map normalizes it by `M_{c(a)}⁻¹` (`nodeSec_u`, `t4mXi_eta`).  On the forms the
normalization is the pull-back by `M_{c(a)}⁻¹` (`zr_exists_mobM`, from `zr_exists_pull` with the
joint maps `t4kMf`, `t4kMif`), so `T4zrHatC` reduces to the hat gluing of forms read on `S²`
before the normalization:

* `zr_t4kN_holo`: the Möbius families `t4kN` are holomorphic;
* **`zr_exists_mobM`**: families `Q(a)`, `Q'(a)` on `F₀`, the operators of the pull-backs by
  `M_{c(a)}⁻¹` and `M_{c(a)}`, in the class `IsScFam n` for every `n` near every
  `0 < |a| < 1/2`;
* `T4zrGlueC`: the statement on `Ĝ₀`, `Ĝ₀'`, with `Ĝ₀(a) To_j fGlue_j(a, η_p) = D w` for every
  `w ∈ E₀` whose section is `φ_q(q) + nodeSec_G a η_p` (no Möbius map);
* **`t4zr_hatC_of_glue`**: `T4zrGlueC` gives `T4zrHatC` with `Ĝ = Q ∘ Ĝ₀`, `Ĝ' = Ĝ₀' ∘ Q'`;
* `t4zr_glueC_witness`; **`memoir_theorem_1_12_torus4_zr'`**: Theorem 1.12 with `T4zrGlueC`.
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

/-! ## 1. The normalization `M_{c(a)}` on the forms -/

section Mob

/-- **The Möbius families `t4kN` are holomorphic.** -/
lemma zr_t4kN_holo (P Q R T : ℂ → ℂ) (κ : ℂ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kN P Q R T κ) y).comp (sphere3.j.J y) =
      (sphere3.j.J (t4kN P Q R T κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kN P Q R T κ) y) := by
  by_cases h : T4kOk (P κ) (Q κ) (R κ) (T κ)
  · have e : t4kN P Q R T κ = nodeSaMfd_mobD h.1 h.2 := by rw [t4kN, dif_pos h]
    rw [e]
    exact (nodeSaMfd_mob_smooth h.1 h.2 y).2
  · have e : t4kN P Q R T κ = Diffeomorph.refl _ _ _ := by rw [t4kN, dif_neg h]
    rw [e]
    change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y).comp (jStdMap y) =
      (jStdMap y).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y)
    rw [mfderiv_id]
    rfl

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q) {q : Q} (As : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "F₀" => fibSc J As δ h0 hmono
local notation "hdF" => sphere3_formsDense J q As δ h0 hmono

/-- **The normalization on the forms**: families `Q(a)`, `Q'(a)` on `F₀`, the operators of the
pull-backs by `M_{c(a)}⁻¹` and by `M_{c(a)}` for every `0 < |a| < 1/2`, in the class
`IsScFam n` for every `n` near every such `a`. -/
theorem zr_exists_mobM :
    ∃ P P' : ℂ → ScOperator (F₀) (F₀),
      (∀ a ∈ t4kΛ, ZrPullRep J (hdF) (t4kM a).symm (P a)) ∧
      (∀ a ∈ t4kΛ, ZrPullRep J (hdF) (t4kM a) (P' a)) ∧
      ∀ a₀ ∈ t4kΛ, ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
        ∀ n, IsScFam n ℂ (F₀) (F₀) B P ∧ IsScFam n ℂ (F₀) (F₀) B P' := by
  obtain ⟨P, hP, hPf⟩ := zr_exists_pull J As δ h0 hmono isOpen_t4kΛ
    (Nf := t4kMif) (N := fun a => (t4kM a).symm) (fun a ha y => t4kMif_contMDiffAt ha y)
    (fun a ha y => t4kM_symm_apply ha y)
    (fun a _ y => zr_holo_symm (X := sphere3) (zr_t4kN_holo _ _ _ _ a) y)
  obtain ⟨P', hP', hPf'⟩ := zr_exists_pull J As δ h0 hmono isOpen_t4kΛ
    (Nf := t4kMf) (N := t4kM) (fun a ha y => t4kMf_contMDiffAt ha y)
    (fun a ha y => t4kM_apply_f ha y) (fun a _ y => zr_t4kN_holo _ _ _ _ a y)
  refine ⟨P, P', hP, hP', fun a₀ ha₀ => ?_⟩
  obtain ⟨B, hBo, haB, hBΛ, hB⟩ := hPf a₀ ha₀
  obtain ⟨B', hBo', haB', -, hB'⟩ := hPf' a₀ ha₀
  exact ⟨B ∩ B', hBo.inter hBo', ⟨haB, haB'⟩, fun a ha => hBΛ ha.1,
    fun n => ⟨(hB n).mono inter_subset_left, (hB' n).mono inter_subset_right⟩⟩

end Mob

/-! ## 2. The statement before the normalization -/

section Glue

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

variable (Ĝ₀ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos))
  (Ĝ₀' : ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos) (t4zfSF L hsq c₀))

/-- **The hat gluing of forms on `12 | 34`, read on `S²` before the normalization by
`M_{c(a)}⁻¹`**: as `T4zrHatC`, with the section condition
`Ĝ₀(a) To_j fGlue_j(a, η_p) = D w` for every `w ∈ E₀` whose section is
`φ_q(q) + nodeSec_G a η_p`, the glued map of `p` on the glued sphere (`nodeSec_G`). -/
def T4zrGlueC : Prop :=
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 → ∀ ξ,
    t4zhRho L hsq c₀ 0 p.1.1 ξ = ξ →
      t4zhRho L hsq c₀ 0 p.1.1 (Ĝ₀' p.1.1 0 (Ĝ₀ p.1.1 0 ξ)) = ξ) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 → ∀ w,
    Ĝ₀ p.1.1 0 (t4zhRho L hsq c₀ 0 p.1.1 (Ĝ₀' p.1.1 0 w)) = w) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 →
    ∀ w : (secSc As δs h0s hmonos) 0, torusEta w = (fun y => nodeQ_c (t4zFam L c₀ qs j).q +
        nodeSec_G Neck.stdCutoff p.1.1 (saQEta p) y) →
      Ĝ₀ p.1.1 0 (t4zhTo L hsq c₀ (qs j) 0 (fGlue (torus4NodeJ J₀ hsq)
        (t4zFam L c₀ qs j).hsm (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
        (t4zFam L c₀ qs j).hG p.1)) = crSc (torusJ L J₀ hsq) Gs δs h0s hmonos 0 w) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 →
    ∃ B : Set ℂ, IsOpen B ∧ p.1.1 ∈ B ∧
      (∀ a ∈ B, ∃ y : t4gOQ L hsq (t4zFam L c₀ qs j), y.1.1 = a ∧ a ≠ 0) ∧
      ∀ n, IsScFam n ℂ _ _ B Ĝ₀ ∧ IsScFam n ℂ _ _ B Ĝ₀')

variable {L hsq As Gs δs h0s hmonos c₀ qs Ĝ₀ Ĝ₀'}

local notation "E₀" => secSc As δs h0s hmonos

/-- `ξ ↦ ξ ∘ N⁻¹` undoes `ξ ↦ ξ ∘ N` on `E₀`. -/
lemma zr_t4rI_symm_t4rI (M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : (E₀) 0) :
    t4rI As δs h0s hmonos M.symm 0 (t4rI As δs h0s hmonos M 0 x) = x := by
  refine torusEta_injective ?_
  rw [t4rI_eta, t4rI_eta]
  funext y
  change torusEta x (M (M.symm y)) = torusEta x y
  rw [Diffeomorph.apply_symm_apply]

/-- **`T4zrHatC` from the hat gluing of forms before the normalization**: with the families `Q`,
`Q'` of `zr_exists_mobM`, `Ĝ = Q ∘ Ĝ₀` and `Ĝ' = Ĝ₀' ∘ Q'`. -/
theorem t4zr_hatC_of_glue (HG : T4zrGlueC L hsq As Gs δs h0s hmonos c₀ qs Ĝ₀ Ĝ₀') :
    ∃ Ĝ Ĝ', T4zrHatC L hsq As Gs δs h0s hmonos c₀ qs Ĝ Ĝ' := by
  obtain ⟨P, P', hP, hP', hPf⟩ := zr_exists_mobM (torusJ L J₀ hsq) As δs h0s hmonos
  obtain ⟨H1, H2, H3, H4⟩ := HG
  refine ⟨fun a => (P a).comp (Ĝ₀ a), fun a => (Ĝ₀' a).comp (P' a), ?_, ?_, ?_, ?_⟩
  · intro j p hp ξ hξ
    change t4zhRho L hsq c₀ 0 p.1.1 (Ĝ₀' p.1.1 0 (P' p.1.1 0 (P p.1.1 0 (Ĝ₀ p.1.1 0 ξ)))) = ξ
    rw [zr_pullRep_inv (hP' _ (zr_mem_t4kΛ p hp)) (hP _ (zr_mem_t4kΛ p hp))]
    exact H1 j p hp ξ hξ
  · intro j p hp w
    change P p.1.1 0 (Ĝ₀ p.1.1 0 (t4zhRho L hsq c₀ 0 p.1.1 (Ĝ₀' p.1.1 0 (P' p.1.1 0 w)))) = w
    rw [H2 j p hp]
    exact zr_pullRep_inv' (hP _ (zr_mem_t4kΛ p hp)) (hP' _ (zr_mem_t4kΛ p hp)) w
  · intro j p hp
    have hΛ := zr_mem_t4kΛ p hp
    set ξ := t4mXi L hsq As δs h0s hmonos (t4zFam L c₀ qs) j p
    set w := t4rI As δs h0s hmonos (t4kM p.1.1) 0 ξ
    have hw : torusEta w = fun y => nodeQ_c (t4zFam L c₀ qs j).q +
        nodeSec_G Neck.stdCutoff p.1.1 (saQEta p) y := by
      rw [t4rI_eta, t4mXi_eta p hp]
      funext y
      change nodeSec_u Neck.stdCutoff p.1.1 (nodeQ_c (t4zFam L c₀ qs j).q) (saQEta p)
        (t4kM p.1.1 y) = _
      rw [nodeSec_u, ← t4kM_symm_eq hΛ, Diffeomorph.symm_apply_apply]
    change P p.1.1 0 (Ĝ₀ p.1.1 0 _) = _
    rw [H3 j p hp w hw, zr_crSc_pull Gs (zr_holo_symm (X := sphere3) (zr_t4kN_holo _ _ _ _ _))
      (hP _ hΛ)]
    exact congrArg _ (zr_t4rI_symm_t4rI _ ξ)
  · intro j p hp
    obtain ⟨B₁, hB₁o, haB₁, hB₁, hfam₁⟩ := H4 j p hp
    obtain ⟨B₂, hB₂o, haB₂, -, hfam₂⟩ := hPf _ (zr_mem_t4kΛ p hp)
    have hBo : IsOpen (B₁ ∩ B₂) := hB₁o.inter hB₂o
    refine ⟨B₁ ∩ B₂, hBo, ⟨haB₁, haB₂⟩, fun a ha => hB₁ a ha.1, fun n => ⟨?_, ?_⟩⟩
    · exact IsScFam.comp hBo ((hfam₂ n).1.mono inter_subset_right)
        ((hfam₁ n).1.mono inter_subset_left)
    · exact IsScFam.comp hBo ((hfam₁ n).2.mono inter_subset_left)
        ((hfam₂ n).2.mono inter_subset_right)

/-- **`T4zFibCharts` for the common-atlas family from the hat gluing of forms on `12 | 34`
before the normalization.** -/
theorem t4zr_fibCharts_glue {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
    (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) i)
      (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) j))
    (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
      (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
        hL) t4g_csClosed t4g_pointFinite))
    (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) s j)
    (HG : T4zrGlueC L hsq As Gs δs h0s hmonos c₀ qs Ĝ₀ Ĝ₀') :
    T4zFibCharts L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zfT L hsq hskew As δs h0s hmonos c₀ qs hL h322) := by
  obtain ⟨Ĝ, Ĝ', H⟩ := t4zr_hatC_of_glue HG
  exact t4zr_fibCharts hL h322 HN H

end Glue

/-! ## 3. Witness -/

section Witness

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)
  (qs : Fin 0 → TorusQ L)

/-- **`T4zrGlueC` is satisfiable**: it holds on the family without nodal charts (`N = 0`). -/
theorem t4zr_glueC_witness :
    ∃ Ĝ₀ Ĝ₀', T4zrGlueC L hsq As Gs δs h0s hmonos c₀ qs Ĝ₀ Ĝ₀' :=
  ⟨fun _ => t4zkZero _ _, fun _ => t4zkZero _ _, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0⟩

end Witness

/-! ## 4. Theorem 1.12 on `Z_{0,4}(T^{2n})` from the hat gluing of forms before the normalization -/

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

variable (Ĝ₀ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos))
  (Ĝ₀' : ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos) (t4zfSF L hsq c₀))
  (HG : T4zrGlueC L hsq As Gs δs h0s hmonos c₀ qs Ĝ₀ Ĝ₀')
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

set_option quotPrecheck false in
local notation "HC" => t4zr_fibCharts_glue (hskew := hskew) (hLK) (hKK)
  (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j)) HG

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
`memoir_theorem_1_12_torus4_zr` with the hat gluing of forms read on the glued sphere before the
normalization by `M_{c(a)}⁻¹` (`T4zrGlueC`, satisfiable by `t4zr_glueC_witness`); the
normalization and the relabellings are proved on the forms (`zr_exists_mobM`,
`zr_exists_rel`). -/
theorem memoir_theorem_1_12_torus4_zr' [Fact L.Cocompact]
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
  memoir_theorem_1_12_torus4_zh L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) k' δ' hδs hcs o ho
    ev hev hm₀ hsheet

end Final

end GWMemoir
