import GWMemoir.S2QCRot
import GWMemoir.S2QPkProp

/-!
# The index at every constant centre of `S²`, and the product centres with constant factors

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
Proposition 4.25 (p. 121) and Proposition 4.8 (p. 104), for `f_u` (`GWMemoir.S2DegLin.s2F`,
(4.2), p. 102) with `Q = S²`, `jStd`, and a constant centre `u = c`, and then for
`Q = S² × S²` at `(P_k, c)` and `(c, c′)`.

For a constant `c` take a rotation `ρ` with `ρ(c) = c₀` (`GWMemoir.S2QC.exists_rot_to`).  Then
`ρ^* j = j` (`GWMemoir.S2QC.pullJ_rot`) and `P₂ ∘ ρ ∘ c = P₂(c₀) = P₀`, so the index theorem for
`J = Ψ^* j` (`GWMemoir.S2DegLin.S2J.s2_derivOpAt_etaP`, `Ψ = ρ`, `k = 0`) gives index `2` at `c`.

* `S2IdxCentre hu n`: at every atlas with discs in the charts, glue data and weights with
  `δ₀ > 0`, the linearization of `f_u` at every smooth point of the ball of radius `s2EtaRad` is
  sc-Fredholm of index `n`; `s2IdxCentre_projK` (`n = 2 + 2k` when `P_k = P₂ ∘ u`);
* **`s2IdxCentre_const`**, **`prop_4_23_s2F_const`**, `prop_4_25_s2F_const`,
  **`prop_4_8_s2F_const`**: index `2` and Propositions 4.23, 4.25 and 4.8 at every constant
  centre `c ∈ S²`;
* **`derivOpAt_pkF_indexC`**, `prop_4_23_pkFC`, `prop_4_8_pkFC`: on `S² × S²` at `(u₁, u₂)`
  the index is `n₁ + n₂` when the factors have index `n₁`, `n₂`;
* **`prop_4_8_pairC_memoir`**, **`prop_4_8_pkc_memoir`** (`(P_k, c)`, index `(2 + 4k) + 2`),
  **`prop_4_8_cc_memoir`** (`(c, c′)`, index `2 + 2`): the statements in memoir form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-! ## 1. The index of a centre of `S²` -/

/-- **The index of `f_u` at the centre `u` is `n`**: for every atlas with discs in the charts,
glue data and weights with `δ₀ > 0`, at every smooth point of the ball of radius `s2EtaRad` the
linearization is sc-Fredholm of index `n`. -/
def S2IdxCentre {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (n : ℤ) : Prop :=
  ∀ (A : SectionAtlas (E := E2) sphere3 u) (hA : DiscsInCharts A) (G : GlueData A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 →
    ∀ (x : (S2DegLin.s2SecSc hu hA δ h0 hmono) 1)
      (hx : x ∈ (S2DegLin.s2SecSc hu hA δ h0 hmono).lvlSet
        (ball 0 (S2DegLin.s2EtaRad jStd hu hA)) 1)
      (hs : x ∈ (S2DegLin.s2SecSc hu hA δ h0 hmono).smoothLvl 1),
      IsScFredholm (derivOpAt (S2DegLin.isScSmooth_s2F_eta hu hA G δ h0 hmono) hx hs) ∧
        scIndex (derivOpAt (S2DegLin.isScSmooth_s2F_eta hu hA G δ h0 hmono) hx hs) = n

/-- Index `2 + 2k` when `P_k = P₂ ∘ u`. -/
theorem s2IdxCentre_projK {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {k : ℕ}
    (hk : ∀ y : sphere3.S, projK k y = P2 (u y)) : S2IdxCentre hu (2 + 2 * k) :=
  fun _ hA G δ h0 hmono hδ _ hx hs => S2DegLin.s2_derivOpAt_eta hu hA G δ h0 hmono hk hδ hx hs

/-! ## 2. Constant centres -/

section Const

variable (c : S2) {A : SectionAtlas (E := E2) sphere3 (fun _ => c)} (hA : DiscsInCharts A)
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The data of the rotation: `ρ(c) = c₀`, the discs in the charts at `ρ ∘ c`, glue data for
the second atlas, and `P₀ = P₂ ∘ ρ ∘ c`. -/
lemma exists_constRot : ∃ R : E3 ≃ₗᵢ[ℝ] E3, IsRot R ∧
    ∃ hD : DiscsInChartsAt (S2DegLin.S2J.s2Pv (S2QC.rotDiffeo R) (fun _ => c)) A,
      Nonempty (GlueData (reAtlasD (S2DegLin.S2J.s2Pv (S2QC.rotDiffeo R) (fun _ => c)) A hD)) ∧
      ∀ y : sphere3.S, projK 0 y = P2 (S2DegLin.S2J.s2Pv (S2QC.rotDiffeo R) (fun _ => c) y) := by
  obtain ⟨R, hR, e⟩ := S2QC.exists_rot_to c c0
  have hD : DiscsInChartsAt (S2DegLin.S2J.s2Pv (S2QC.rotDiffeo R) (fun _ => c)) A :=
    fun _ _ _ => mem_extChartAt_source (I := 𝓘(ℝ, E2)) (S2QC.rotDiffeo R c)
  refine ⟨R, hR, hD, exists_glueData sphere3_chartsOnto _ rfl, fun y => ?_⟩
  exact (projK_zero_const y).trans (congrArg P2 e.symm)

/-- **Proposition 4.23 (1) at a constant centre `c`**: index `2`. -/
theorem s2IdxCentre_const : S2IdxCentre (contMDiff_const (c := c)) 2 := by
  intro A hA G δ h0 hmono hδ
  obtain ⟨R, hR, hD, ⟨G'⟩, hk⟩ := exists_constRot c (A := A)
  have H := fun x hx hs => S2DegLin.S2J.s2_derivOpAt_etaP (S2QC.rotDiffeo R) contMDiff_const hA
    G hD G' δ h0 hmono hk hδ (x := x) hx hs
  rw [S2QC.pullJ_rot hR] at H
  exact fun x hx hs => ⟨(H x hx hs).1, by rw [(H x hx hs).2]; norm_num⟩

/-- **Memoir Proposition 4.23, p. 118, at a constant centre `c`**, on the ball; index `2`. -/
theorem prop_4_23_s2F_const (hδ : 0 < δ 0) :
    Prop_4_23 (ball 0 (S2DegLin.s2EtaRad jStd contMDiff_const hA))
      (S2DegLin.s2F jStd contMDiff_const hA G δ h0 hmono) ⊥ ⊤
      (S2DegLin.isScSmooth_s2F_eta contMDiff_const hA G δ h0 hmono) := by
  obtain ⟨R, hR, hD, ⟨G'⟩, hk⟩ := exists_constRot c (A := A)
  have H := S2DegLin.S2J.prop_4_23_s2F_etaP (S2QC.rotDiffeo R) contMDiff_const hA G hD G' δ h0
    hmono hk hδ
  rw [S2QC.pullJ_rot hR] at H
  exact H

/-- **Memoir Proposition 4.25, p. 121, at a constant centre `c`**, on the ball. -/
theorem prop_4_25_s2F_const :
    Prop_4_25 (ball 0 (S2DegLin.s2EtaRad jStd contMDiff_const hA))
      (S2DegLin.s2F jStd contMDiff_const hA G δ h0 hmono) ⊥ ⊤ :=
  S2DegLin.prop_4_25_s2F_eta contMDiff_const hA G δ h0 hmono

/-- **Memoir Proposition 4.8, p. 104, at a constant centre `c`**, on the ball. -/
theorem prop_4_8_s2F_const (hδ : 0 < δ 0) :
    Prop_4_8 (ball 0 (S2DegLin.s2EtaRad jStd contMDiff_const hA))
      (S2DegLin.s2F jStd contMDiff_const hA G δ h0 hmono) := by
  obtain ⟨R, hR, hD, ⟨G'⟩, hk⟩ := exists_constRot c (A := A)
  have H := S2DegLin.S2J.prop_4_8_s2F_etaP (S2QC.rotDiffeo R) contMDiff_const hA G hD G' δ h0
    hmono hk hδ
  rw [S2QC.pullJ_rot hR] at H
  exact H

end Const

/-! ## 3. `S² × S²` with factors of known index -/

section Index

variable {u₁ u₂ : sphere3.S → S2} (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁)
  (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂) {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)}
  (hB : DiscsInCharts B) (G : GlueData B) (G₁ : GlueData (pkFst B)) (G₂ : GlueData (pkSnd B))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0) {n₁ n₂ : ℤ}
  (h₁ : S2IdxCentre hu₁ n₁) (h₂ : S2IdxCentre hu₂ n₂)

include hδ G₁ G₂ h₁ h₂ in
/-- **Proposition 4.23 (1) on `S² × S²` at `u = (u₁, u₂)`**: index `n₁ + n₂`. -/
theorem derivOpAt_pkF_indexC {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) hx hs) = n₁ + n₂ := by
  obtain ⟨e1, e2⟩ := h₁ (pkFst B) (pkFst_dic hB) G₁ δ h0 hmono hδ _ (pk_split_lvlSet hx).1
    (pk_split_smooth hs).1
  obtain ⟨e3, e4⟩ := h₂ (pkSnd B) (pkSnd_dic hB) G₂ δ h0 hmono hδ _ (pk_split_lvlSet hx).2
    (pk_split_smooth hs).2
  obtain ⟨h5, h6⟩ := ineg_prodMap_isScFredholm e1 e3
  obtain ⟨h7, h8⟩ := S2DegLin.S2J.isScFredholm_comp_scIso' h5 (pkSecIso hu₁ hu₂ hB δ h0 hmono)
  obtain ⟨h9, h10⟩ := isScFredholm_scIso_comp h7 (pkFibIso hu₁ hu₂ hB δ h0 hmono).symm
  rw [derivOpAt_pkF hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hx hs]
  exact ⟨h9, by rw [h10, h8, h6, e2, e4]⟩

include hδ G₁ G₂ h₁ h₂ in
theorem pkF_fderiv_isFredholmC (m : ℕ) (p₀ : (pkSec4 hu₁ hu₂ hB δ h0 hmono) m)
    (hp : (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase m p₀ ∈ ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono))
    (hsm : (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase m p₀ ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smooth) :
    (fderiv ℝ (levelMap (pkF hu₁ hu₂ hB G δ h0 hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := ((pkSec4 hu₁ hu₂ hB δ h0 hmono).mem_smooth_iff.1 hsm) 1
  have hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) 1 :=
    by rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1 := by
    change (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase 1 x ∈
      ((pkSec4 hu₁ hu₂ hB δ h0 hmono).smooth : Set ((pkSec4 hu₁ hu₂ hB δ h0 hmono) 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (mapsTo_level_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
    isOpen_ball (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) hx hs m hx1.symm]
  obtain ⟨s⟩ := (derivOpAt_pkF_indexC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs).1
  exact s.isFredholm m

include hδ G₁ G₂ h₁ h₂ in
/-- **Memoir Proposition 4.23 on `S² × S²` at `u = (u₁, u₂)`**, on the ball; index
`n₁ + n₂`. -/
theorem prop_4_23_pkFC :
    Prop_4_23 (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) (pkF hu₁ hu₂ hB G δ h0 hmono) ⊥ ⊤
      (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (derivOpAt_pkF_indexC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx
      hs).1, fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
      (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
      isOpen_ball (pkF_fderiv_isFredholmC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂)⟩
  rw [(derivOpAt_pkF_indexC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs).2,
    (derivOpAt_pkF_indexC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx' hs').2]

include hδ G₁ G₂ h₁ h₂ in
/-- **Memoir Proposition 4.8 on `S² × S²` at `u = (u₁, u₂)`**, on the ball. -/
theorem prop_4_8_pkFC :
    Prop_4_8 (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) (pkF hu₁ hu₂ hB G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (pkRad_pos hu₁ hu₂ hB δ h0 hmono))
    (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono)
    (prop_4_23_pkFC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂)
    (prop_4_25_pkF hu₁ hu₂ hB G δ h0 hmono)

end Index

/-! ## 4. The statements in memoir form -/

/-- **Propositions 4.23, 4.25 and 4.8 on `S² × S²` at `u = (u₁, u₂)`, in memoir form**, when
the factors have index `n₁` and `n₂`: an atlas of `u` with discs in the charts and glue data
exist, and for every weight sequence with `δ₀ > 0` there is a ball of positive radius on which
`f_u` represents the section, its linearization at every smooth point is sc-Fredholm of index
`n₁ + n₂`, and Propositions 4.23, 4.25 and 4.8 hold. -/
theorem prop_4_8_pairC_memoir {u₁ u₂ : sphere3.S → S2}
    (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
    {n₁ n₂ : ℤ} (h₁ : S2IdxCentre hu₁ n₁) (h₂ : S2IdxCentre hu₂ n₂) :
    ∃ (A : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)) (hA : DiscsInCharts A) (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        (∀ x ∈ ball (0 : (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono) 0) r,
          ∃ η : Section E4 sphere3, IsContSection (uPair u₁ u₂) η ∧ IsRep η x.1 ∧
            IsFormRep (qFu q4J q4LocalAddition (uPair u₁ u₂) η)
              (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono x).1) ∧
        ∃ hf : IsScSmooth (ball 0 r)
            (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = n₁ + n₂) ∧
          Prop_4_23 (ball 0 r)
            (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_25 (ball 0 r)
            (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) ⊥ ⊤ ∧
          Prop_4_8 (ball 0 r)
            (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) := by
  obtain ⟨B, hB, -⟩ :=
    exists_sectionAtlas_frameGood (E := E4) (J := q4J) (contMDiff_uPair hu₁ hu₂)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto B rfl
  obtain ⟨G₁⟩ := exists_glueData sphere3_chartsOnto (pkFst B) rfl
  obtain ⟨G₂⟩ := exists_glueData sphere3_chartsOnto (pkSnd B) rfl
  refine ⟨B, hB, G, fun δ h0 hmono hδ => ⟨pkRad hu₁ hu₂ hB δ h0 hmono,
      pkRad_pos hu₁ hu₂ hB δ h0 hmono,
      fun x hx => qF_exists_rep_ball q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0
        hmono (mem_ball_zero_iff.2 (pkRad_spec hu₁ hu₂ hB δ h0 hmono hx).1),
      isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono,
      fun x hx hs => derivOpAt_pkF_indexC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs,
      prop_4_23_pkFC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂,
      prop_4_25_pkF hu₁ hu₂ hB G δ h0 hmono,
      prop_4_8_pkFC hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂⟩⟩

/-- **At `u = (P_k, c)`, in memoir form**: for `k ≥ 1` the image of `u` lies in no chart of
`S² × S²`; the conclusions of `prop_4_8_pairC_memoir` hold with index `(2 + 4k) + 2`. -/
theorem prop_4_8_pkc_memoir (k : ℕ) (c : S2) :
    (k ≠ 0 → ∀ x : Q4, ¬ range (uPair (pkMap k) (fun _ => c)) ⊆ (chartAt E4 x).source) ∧
    ∃ (A : SectionAtlas (E := E4) sphere3 (uPair (pkMap k) (fun _ => c)))
      (hA : DiscsInCharts A) (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        ∃ hf : IsScSmooth (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA
              δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA
              δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA
              δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧
              scIndex (derivOpAt hf hx hs) = (2 + 4 * k) + 2) ∧
          Prop_4_23 (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_8 (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA G δ h0 hmono) := by
  refine ⟨fun h => pk_range_not_chart (Or.inl (surjective_pkMap h)), ?_⟩
  obtain ⟨A, hA, G, hP⟩ := prop_4_8_pairC_memoir (contMDiff_pkMap k) contMDiff_const
    (s2IdxCentre_projK (contMDiff_pkMap k) (projK_pkMap k)) (s2IdxCentre_const c)
  refine ⟨A, hA, G, fun δ h0 hmono hδ => ?_⟩
  obtain ⟨r, hr, -, hf, h2, h3, -, h4⟩ := hP δ h0 hmono hδ
  refine ⟨r, hr, hf, fun x hx hs => ⟨(h2 x hx hs).1, ?_⟩, h3, h4⟩
  rw [(h2 x hx hs).2]
  push_cast
  ring

/-- **At `u = (c, c′)`, in memoir form**: the conclusions of `prop_4_8_pairC_memoir` hold with
index `2 + 2`. -/
theorem prop_4_8_cc_memoir (c c' : S2) :
    ∃ (A : SectionAtlas (E := E4) sphere3 (uPair (fun _ => c) (fun _ => c')))
      (hA : DiscsInCharts A) (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        ∃ hf : IsScSmooth (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair contMDiff_const contMDiff_const) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_uPair contMDiff_const contMDiff_const) hA
              δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_uPair contMDiff_const contMDiff_const) hA
              δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_uPair contMDiff_const contMDiff_const) hA
              δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = 2 + 2) ∧
          Prop_4_23 (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair contMDiff_const contMDiff_const) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_8 (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair contMDiff_const contMDiff_const) hA G δ h0 hmono) := by
  obtain ⟨A, hA, G, hP⟩ := prop_4_8_pairC_memoir contMDiff_const contMDiff_const
    (s2IdxCentre_const c) (s2IdxCentre_const c')
  refine ⟨A, hA, G, fun δ h0 hmono hδ => ?_⟩
  obtain ⟨r, hr, -, hf, h2, h3, -, h4⟩ := hP δ h0 hmono hδ
  exact ⟨r, hr, hf, h2, h3, h4⟩

end S2Q

end GWMemoir
