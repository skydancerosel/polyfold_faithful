import GWMemoir.P1OrjL4

/-!
# The sections along the identity near the glued points of the nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15) and
Theorem 3.5, for the target `S²`.

* **`p1oll_sec_N`**, **`p1oll_sec_T`**, **`p1oll_sec_C`**: `P1ollSec` at the glued points of
  `N_{s,j}`, `T_j`, `C_{s,j}`: for a holomorphic `χ` and a triple `p` with
  `T = M_p⁻¹ ∘ α` in the hemispheres of `χ`, the sections `ex⁻¹(T_y ∘ χ⁻¹)` along the identity
  have blocks which are sc-smooth in the parameters `y` of the chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The common step -/

section Gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {d : ℝ} {ob : ULift.{1} O → StableMap omS2 3 3 d}

/-- **The blocks of the sections along `χ` give those along the identity.** -/
theorem p1oll_sec_of {χ : S2D} {p : p1Conf3} (A' : SectionAtlas (E := E2) sphere3 ncMU)
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt (χ : S2 → S2) As)
    {x : ULift.{1} O} {U : Set ((parDom V W) 0)} (hUo : IsOpen U) (hxU : x.down.1 ∈ U)
    {F : (parDom V W) 0 → (p1g14C χ.contMDiff As hDu δs h0s hmonos).W 0}
    (hF : IsScSmooth (E := parDom V W) (F := (p1g14C χ.contMDiff As hDu δs h0s hmonos).W) U F)
    {T : (parDom V W) 0 → S2 → S2}
    (hT : ∀ y : ULift.{1} O, y.down.1 ∈ U → ∀ φ : (ob y).dom.Iso sphere3,
      p1bvgT p φ = T y.down.1)
    (hh : ∀ u ∈ U, ∀ y, T u y ∈ ncM_hemi (χ y))
    (hr : ∀ u ∈ U, IsRep (A := reAtlasD (χ : S2 → S2) As hDu) (p1g6Eta χ (T u)) (F u).1) :
    P1ollSec ob χ p A' δs h0s hmonos x := by
  have hdU : IsScDomain (parDom V W) U := (relOpen_of_isOpen hUo).isScDomain
  have hF' := ((p1ncbIncl (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto χ.contMDiff
    (reAtlasD (χ : S2 → S2) As hDu) discsInCharts_reAtlasD δs h0s hmonos)).isScSmooth
    (isScDomain_univ _)).comp hdU (isScDomain_univ _) hF (mapsTo_univ _ _)
  obtain ⟨Sg, hSg⟩ := p1bvg_exists_secOp χ hDu A' δs h0s hmonos
  refine ⟨U, fun u => Sg 0 (F u).1, hUo, hxU, IsScSmooth.comp hdU (isScDomain_univ _)
    (Sg.isScSmooth (isScDomain_univ _)) hF' (mapsTo_univ _ _), fun y hy φ => ?_⟩
  rw [hT y hy φ]
  exact ⟨hh _ hy, hSg _ _ (hr _ hy)⟩

end Gen

/-! ## 2. The charts `N_{s,j}` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (s : Fin 3) (j : Fin nN)
  (hrN : D.rN s j ≤ p1bzRadF NF)

include NF hrN in
/-- **The sections along the identity near a glued point of `N_{s,j}`.** -/
theorem p1oll_sec_N {χ : S2D} (p : p1Conf3) (A' : SectionAtlas (E := E2) sphere3 ncMU)
    {x : (p1gbΨ D In h322 (.N s j)).O} (ha0 : x.down.1.1 ≠ 0)
    (hn : P1bvgNear χ p A' (p1bz7Ob D (.N s j) x)) :
    P1ollSec (fun y : (p1gbΨ D In h322 (.N s j)).O => p1bz7Ob D (.N s j) y) χ p A' D.δs D.h0s
      D.hmonos x := by
  have ha₀ := p1bvg_mem_N In h322 ha0
  obtain ⟨φ, hh₀, -⟩ := hn
  set T : (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0 → S2 → S2 := fun u =>
    p1g14Tx (p1bvgConf (D.cN s j) p) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s u with hTdef
  have hT : ∀ y : (p1gbΨ D In h322 (.N s j)).O, y.down.1.1 ≠ 0 →
      ∀ φ : (p1bz7Ob D (.N s j) y).dom.Iso sphere3, p1bvgT p φ = T y.down.1 := fun y hy φ => by
    obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_N NF In h322 s j hrN hy NF.hs0
      (p1bv_small_N (NF := NF) y.down.2)
    exact funext fun z => (K₀.T_eq φ z).trans (p1bvg_T_N In h322 s j (D.cN s j) p y hy z).symm
  rw [hT x ha0 φ] at hh₀
  obtain ⟨As, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g14_fwd_raw D.hA D.CT.δ D.CT.h0
    D.CT.hmono D.hDN D.hG s D.h1 χ.contMDiff hDu D.δs D.h0s D.hmonos
    (c := p1bvgConf (D.cN s j) p) ha₀ hh₀
  have hdU : IsScDomain (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) U :=
    (relOpen_of_isOpen hUo).isScDomain
  exact p1oll_sec_of A' D.δs D.h0s D.hmonos hDu hUo hxU (hF.of_subset hdU hUB) (T := T)
    (fun y hy φ => hT y (hBΛ (hUB hy)).1 φ) (fun u hu => (hUp u hu).1) fun u hu => (hUp u hu).2.2

end N

/-! ## 3. The charts `T_j` -/

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (j : Fin nT) (hrT : D.rT j ≤ p1bwTRad TF)

include TF hrT in
/-- **The sections along the identity near a glued point of `T_j`.** -/
theorem p1oll_sec_T {χ : S2D} (p : p1Conf3) (A' : SectionAtlas (E := E2) sphere3 ncMU)
    {x : (p1gbΨ D In h322 (.T j)).O} (ha0 : p1bvTa In h322 j x ≠ 0)
    (hn : P1bvgNear χ p A' (p1bz7Ob D (.T j) x)) :
    P1ollSec (fun y : (p1gbΨ D In h322 (.T j)).O => p1bz7Ob D (.T j) y) χ p A' D.δs D.h0s
      D.hmonos x := by
  have ha₀ := p1bvg_mem_T In h322 ha0
  have hsm : ∀ y : (p1gbΨ D In h322 (.T j)).O, ‖p1bvTa In h322 j y‖ < ntSpA1 D.CT := fun y =>
    (norm_le_pi_norm y.down.1.1.2 p1nbJ).trans_lt (p1bv_mem_T y).1
  obtain ⟨φ, hh₀, -⟩ := hn
  set T : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) 0 → S2 → S2 := fun u =>
    p1g36Tx D.CT D.hle (D.lT j) (D.κT j) (p1bvgConf (D.cT j) p) u with hTdef
  have hT : ∀ y : (p1gbΨ D In h322 (.T j)).O, p1bvTa In h322 j y ≠ 0 →
      ∀ φ : (p1bz7Ob D (.T j) y).dom.Iso sphere3, p1bvgT p φ = T y.down.1 := fun y hy φ => by
    obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_T TF In h322 j hrT hy D.hT1 (hsm y)
    exact funext fun z =>
      (K₀.T_eq φ z).trans (p1bvg_T_T In h322 j (p1bvgConf (D.cT j) p) y hy z).symm
  rw [hT x ha0 φ] at hh₀
  obtain ⟨As, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  have hU₀ : IsOpen (ppDom (Fin sphTree2.k → ℂ) (ntEuSc D.CT) (D.ρT j) {x | ‖x‖ < D.rT j}) :=
    isOpen_ppDom (isOpen_lt continuous_norm continuous_const)
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g37_fwd_raw D.CT D.hle D.hT1
    (D.lT j) (D.κT j) (p1bvgConf (D.cT j) p) (D.hΛo j) (D.hΛT j) hU₀ χ.contMDiff hDu D.δs D.h0s
    D.hmonos (p1t1O_sub_cr D.CT isCutoff_stdCutoff le_rfl le_rfl x.down.2) ha₀ hh₀
  have hdU : IsScDomain (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) U :=
    (relOpen_of_isOpen hUo).isScDomain
  exact p1oll_sec_of A' D.δs D.h0s D.hmonos hDu hUo hxU (hF.of_subset hdU hUB) (T := T)
    (fun y hy φ => hT y (hBΛ (hUB hy).2).1.1 φ) (fun u hu => (hUp u hu).1)
    fun u hu => (hUp u hu).2.2

end T

/-! ## 4. The corner charts -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  (s : Fin 3) (j : Fin nC)

include CF hrC in
/-- **The sections along the identity near a point of `C_{s,j}` with both gluing parameters
`≠ 0`.** -/
theorem p1oll_sec_C {χ : S2D} (p : p1Conf3) (A' : SectionAtlas (E := E2) sphere3 ncMU)
    {x : (p1gbΨ D In h322 (.C s j)).O} (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0)
    (hn : P1bvgNear χ p A' (p1bz7Ob D (.C s j) x)) :
    P1ollSec (fun y : (p1gbΨ D In h322 (.C s j)).O => p1bz7Ob D (.C s j) y) χ p A' D.δs D.h0s
      D.hmonos x := by
  have ha₁ : x.down.1.1.1 ∈ t4kΛ := ⟨h1, p1co_half₁ (p1cuPt x.down)⟩
  have ha₂ : x.down.1.1.2 ∈ t4kΛ := ⟨h2, p1co_half₂ (p1cuPt x.down)⟩
  obtain ⟨φ, hh₀, -⟩ := hn
  set T : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → S2 → S2 := fun u =>
    p1g49Tx D.CC (p1cdTau s) (p1bvgConf (D.κC s j) p) u with hTdef
  have hT : ∀ y : (p1gbΨ D In h322 (.C s j)).O, y.down.1.1 ∈ t4kΛ ×ˢ t4kΛ →
      ∀ φ : (p1bz7Ob D (.C s j) y).dom.Iso sphere3, p1bvgT p φ = T y.down.1 := fun y hy φ => by
    obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_C CF In h322 hrC s j hy.1.1 hy.2.1 (p1bvC_isUnit _)
      (p1bv_holo_aut _)
    exact funext fun z =>
      (K₀.T_eq φ z).trans (p1bvg_T_C (p1cdTau s) (p1bvgConf (D.κC s j) p) hy z).symm
  rw [hT x ⟨ha₁, ha₂⟩ φ] at hh₀
  obtain ⟨As, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g50_fwd_raw D.CC (p1cdTau s)
    (p1bvgConf (D.κC s j) p) χ.contMDiff hDu D.δs D.h0s D.hmonos (x₀ := x.down.1) ⟨ha₁, ha₂⟩ hh₀
  have hdU : IsScDomain (parDom (ℂ × ℂ) (ntEuSc D.CC)) U := (relOpen_of_isOpen hUo).isScDomain
  exact p1oll_sec_of A' D.δs D.h0s D.hmonos hDu hUo hxU (hF.of_subset hdU hUB) (T := T)
    (fun y hy φ => hT y (hBΛ (hUB hy)) φ) (fun u hu => (hUp u hu).1) fun u hu => (hUp u hu).2.2

end C

end GWMemoir
