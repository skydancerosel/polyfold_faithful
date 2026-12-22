import GWMemoir.P1BunT51

/-!
# Families of one-node gluings, splittings and pull-backs with parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52): the operator families of `GWMemoir.P1BunT14` and of the pull-backs by families of
diffeomorphisms, for a gluing parameter `π v` which is a linear function of the parameter `v` of a
chart.

* **`p1bv_gluFam`**: `ν ↦ ⊕̂_{π v} ν`; **`p1bv_cutFam`**: `ψ ↦ cut_{π v} ψ`;
* **`p1bv_pullFam`**: `ξ ↦ N_{π v}^* ξ`;
* `p1bvcCut`: the cut-offs `χ`, `χ₃` of the component `A` extended by `1` on `B` and `C`;
  **`p1bvcCut_for`**: they are adapted to all necks of a corner chart;
* **`p1bvc_Qf_Dn`**, **`p1bvc_Up_Uf`**: passing to the constant map `e₂` before the gluing at the
  second node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Families with parameters -/

section Fam

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (π : V →L[ℝ] ℂ) {v₀ : V}

section Pull

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : E} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The pull-back along a family of diffeomorphisms depending on `π v`.** -/
theorem p1bv_pullFam {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × S2 → S2} {N : ℂ → S2D}
    (hNf : ∀ a ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (a, y))
    (hN : ∀ a ∈ Λ, ∀ y, N a y = Nf (a, y)) (h₀ : π v₀ ∈ Λ) :
    ∃ B : Set V, IsOpen B ∧ v₀ ∈ B ∧
      ∃ F : V → ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono),
        (∀ n, IsScFam n V _ _ B F) ∧
        ∀ v ∈ B, ∀ (ξ : Form E sphere3) (x : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ x →
          IsFormRep (A := A) (zwPull (N (π v)) ξ) (F v 0 x) := by
  obtain ⟨B, hBo, hB, -, F, hF, hr⟩ := zq_exists_formFam (X := sphere3) rfl sphere3_chartsOnto
    (fun _ => rfl) hΛ hNf hN A δ h0 hmono h₀
  exact ⟨π ⁻¹' B, hBo.preimage π.continuous, hB, fun v => F (π v),
    fun n => (hF n).comp_clm π fun _ h => h, fun v hv ξ x hx => hr _ hv ξ x hx⟩

end Pull

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  (A : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2))) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The hat gluing in the coordinates of the first sphere, as a family.** -/
theorem p1bv_gluFam (hA : IsStdNeck A) (hG : GlueCharts A) (h₀ : π v₀ ∈ t4kΛ) :
    ∃ B : Set V, IsOpen B ∧ v₀ ∈ B ∧ (∀ v ∈ B, π v ∈ t4kΛ) ∧
      ∃ F : V → ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks (p1nsCst E2 As) δs h0s hmonos),
        (∀ n, IsScFam n V _ _ B F) ∧
        ∀ v ∈ B, ∀ (ν : Form E2 twoSpheres) (x : (fibreBlocks A δ h0 hmono) 0),
          IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν → IsFormRep (A := A) ν x →
          IsFormRep (A := p1nsCst E2 As) (p1bu1Glu (π v) ν) (F v 0 x) := by
  obtain ⟨b₀, o₀, m₀, Ti, fTi, rTi⟩ := p1bv_pullFam π (p1nsCst E2 As) δs h0s hmonos isOpen_t4kΛ
    (N := p1nseThi 0) (fun _ h y => contMDiffAt_p1nseThif 0 h y)
    (fun _ h y => p1nseThi_eq_f 0 h y) h₀
  obtain ⟨Bf, hBfo, hBf, hBfΛ, Fa, hFa, rFa⟩ := p1bu1_exists_hatFam (p1nsCst E2 As) δs h0s hmonos
    A δ h0 hmono p1bvJ0 0 hA hG h₀
  refine ⟨b₀ ∩ π ⁻¹' Bf, o₀.inter (hBfo.preimage π.continuous), ⟨m₀, hBf⟩,
    fun v hv => hBfΛ hv.2, fun v => (Ti v).comp (Fa (π v)), fun n => IsScFam.comp
      (o₀.inter (hBfo.preimage π.continuous)) ((fTi n).mono inter_subset_left)
      ((hFa n).comp_clm π fun _ h => h.2), fun v hv ν x hν hx => ?_⟩
  have h := rTi v hv.1 _ _ (rFa _ hv.2 ν x hν hx)
  have e : zwPull (p1nseThi 0 (π v)) (p1bu1Hat 0 (π v) ν) = p1bu1Glu (π v) ν := by
    rw [p1bu1Hat_eq_glu]
    exact p1bu1_pull_symm_pull (p1nsTh 0 (π v)) _
  rw [e] at h
  exact h

/-- **The splitting in the coordinates of the first sphere, as a family.** -/
theorem p1bv_cutFam (hA : IsStdNeck A) (h₀ : π v₀ ∈ t4kΛ) :
    ∃ B : Set V, IsOpen B ∧ v₀ ∈ B ∧
      ∃ F : V → ScOperator (fibreBlocks (p1nsCst E2 As) δs h0s hmonos) (fibreBlocks A δ h0 hmono),
        (∀ n, IsScFam n V _ _ B F) ∧
        ∀ v ∈ B, ∀ (φ : Form E2 sphere3) (x : (fibreBlocks (p1nsCst E2 As) δs h0s hmonos) 0),
          IsFormRep (A := p1nsCst E2 As) φ x →
          IsFormRep (A := A) (p1bu1Cut (π v) φ) (F v 0 x) := by
  obtain ⟨b₀, o₀, m₀, T, fT, rT⟩ := p1bv_pullFam π (p1nsCst E2 As) δs h0s hmonos isOpen_t4kΛ
    (N := p1nsTh 0) (fun _ h y => contMDiffAt_p1nsThf 0 h y) (fun _ h y => p1nsTh_eq_f 0 h y) h₀
  obtain ⟨Bf, hBfo, hBf, -, Ra, hRa, rRa⟩ := p1bu1_exists_splFam (p1nsCst E2 As) δs h0s hmonos
    A δ h0 hmono 0 hA h₀
  refine ⟨b₀ ∩ π ⁻¹' Bf, o₀.inter (hBfo.preimage π.continuous), ⟨m₀, hBf⟩,
    fun v => (Ra (π v)).comp (T v), fun n => IsScFam.comp
      (o₀.inter (hBfo.preimage π.continuous)) ((hRa n).comp_clm π fun _ h => h.2)
      ((fT n).mono inter_subset_left), fun v hv φ x hx => ?_⟩
  have h := rRa _ hv.2 _ _ (rT v hv.1 φ x hx)
  rw [p1bu1Spl_eq_cut] at h
  have e : zwPull (p1nseThi 0 (π v)) (zwPull (p1nsTh 0 (π v)) φ) = φ :=
    p1bu1_pull_symm_pull (p1nsTh 0 (π v)) _
  exact Eq.mp (congrArg (fun ψ : Form E2 twoSpheres => IsFormRep (A := A) ψ (Ra (π v) 0 (T v 0 x)))
    (congrArg (p1bu1Cut (π v)) e)) h

end Fam

/-! ## 2. The cut-offs of the component `A` -/

section Cut

/-- The cut-off of the height on `A`, `1` on `B` and `C`. -/
def p1bvcCut (lo hi : ℝ) : chain3.X.S → ℝ := fun x => match (show S2 ⊕ (S2 ⊕ S2) from x) with
  | Sum.inl z => p1nsCut lo hi z
  | Sum.inr _ => 1

lemma p1bvcCut_comp0 (lo hi : ℝ) (z : S2) :
    p1bvcCut lo hi (NTSph.comp chain3.k 0 z) = p1nsCut lo hi z := rfl

lemma p1bvcCut_comp {lo hi : ℝ} {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1bvcCut lo hi (NTSph.comp chain3.k v z) = 1 := by
  rcases p1cec_fin3 v with rfl | rfl | rfl
  exacts [absurd rfl hv, rfl, rfl]

lemma p1bvcCut_nodal {lo hi : ℝ} (h2 : lo < hi) (h3 : hi ≤ 1) {x : chain3.X.S}
    (hx : x ∈ chain3.X.nodalPts) : p1bvcCut lo hi x = 1 := by
  rcases p1cs_nodal_cases hx with rfl | rfl | rfl | rfl
  · rw [p1bvcCut_comp0]
    exact p1nsCut_eq_one h2 (by rw [p1nsHt_pt2]; exact h3)
  all_goals exact p1bvcCut_comp (by decide) _

theorem p1bvcCut_for (C : NTChart chain3 ntCentre3) {lo hi : ℝ} (h1 : 0 < lo) (h2 : lo < hi)
    (h3 : hi ≤ 9 / 10) : NTCutFor C (p1bvcCut lo hi) (fun _ => True) := by
  have hl : IsOpen (range (Sum.inl : S2 → S2 ⊕ (S2 ⊕ S2))) := isOpen_range_inl
  have hr : IsOpen (range (Sum.inr : S2 ⊕ S2 → S2 ⊕ (S2 ⊕ S2))) := isOpen_range_inr
  have hg : ∀ z : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1bvcCut lo hi)
      (Sum.inl z : S2 ⊕ (S2 ⊕ S2)) := fun z => by
    have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1nsCut lo hi ∘ ntCentre3.fold)
        (Sum.inl z : S2 ⊕ (S2 ⊕ S2)) :=
      ((contMDiff_p1nsCut lo hi).comp ntCentre3.contMDiff_fold).contMDiffAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hl.mem_nhds ⟨z, rfl⟩] with y hy
    obtain ⟨y, rfl⟩ := hy
    exact (congrArg (p1nsCut lo hi) (p1cs_fold_A y)).symm
  have er : ∀ z : S2 ⊕ S2, p1bvcCut lo hi =ᶠ[𝓝 (Sum.inr z : S2 ⊕ (S2 ⊕ S2))]
      fun _ => (1 : ℝ) := fun z => by
    filter_upwards [hr.mem_nhds ⟨z, rfl⟩] with y hy
    obtain ⟨y, rfl⟩ := hy
    rfl
  refine ⟨fun x => ?_, fun x hx => ?_, fun j => ?_, fun j p hp => ?_, fun x y h => ?_⟩
  · change S2 ⊕ (S2 ⊕ S2) at x
    rcases x with z | w
    · exact hg z
    · exact contMDiffAt_const.congr_of_eventuallyEq (er w)
  · obtain ⟨v, z, rfl⟩ := NTSph.exists_comp x
    by_cases hv : v = 0
    · subst hv
      rw [p1cs_fold_A]
      refine p1ns_mem_source_pt2 ?_
      by_contra hc
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
      have hop : IsOpen (NTSph.comp chain3.k 0 '' {y : S2 | p1nsHt y < lo}) :=
        (NTSph.isOpenEmbedding_comp chain3.k 0).isOpenMap _
          (isOpen_lt contMDiff_p1nsHt.continuous continuous_const)
      filter_upwards [hop.mem_nhds ⟨z, by simp only [mem_ofPred_eq]; linarith, rfl⟩] with y hy
      obtain ⟨y, hy, rfl⟩ := hy
      rw [p1bvcCut_comp0]
      exact p1nsCut_eq_zero h2 (le_of_lt hy)
    · rw [p1cec_fold_ghost hv]
      exact mem_extChartAt_source _
  · rw [if_pos trivial]
    exact p1bvcCut_nodal h2 (by linarith) (C.node_nodal j)
  · rw [if_pos trivial]
    obtain ⟨v, b, hn, hpol⟩ := p1cs_neck_polar C j
    rw [hpol]
    by_cases hv : v = 0
    · subst hv
      have hb := (p1cs_comp_nodal (hn ▸ C.node_nodal j)).1 (by decide)
      cases b
      · exact absurd hb.symm p1cs_pt2_ne
      rw [p1bvcCut_comp0]
      refine p1nsCut_eq_one h2 (h3.trans (p1ns_ht_neck ?_))
      rw [norm_expPolar]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, C.hs0 j])
    · exact p1bvcCut_comp hv _
  · rw [p1bvcCut_nodal h2 (by linarith) ⟨_, h, Sym2.mem_mk_left _ _⟩,
      p1bvcCut_nodal h2 (by linarith) ⟨_, h, Sym2.mem_mk_right _ _⟩]

/-- `χ Γ F`, a form along the constant map `e₂`. -/
def p1bvcD (F : Form E2 chain3.X) : Form E2 chain3.X :=
  ntDownF ntCentre3 (p1bvcCut (21 / 25) (43 / 50)) F

/-- `χ₃ Γ⁻¹ G`, a form along `ntCentre3.fold`. -/
def p1bvcU (G : Form E2 chain3.X) : Form E2 chain3.X :=
  ntUpF ntCentre3 (p1bvcCut (19 / 25) (39 / 50)) G

lemma p1bvcD_0 (F : Form E2 chain3.X) (z : S2) : p1byCmp 0 (p1bvcD F) z =
    p1bu1Chi z • (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (p1byCmp 0 F z) := by
  change p1nsCut _ _ z • (tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (NTSph.comp chain3.k 0 z))
    (pt 2 : S2) (ntCentre3.fold (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 F z) = _
  rw [p1cs_fold_A]

lemma p1bvcD_gh {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (F : Form E2 chain3.X) :
    p1byCmp v (p1bvcD F) = p1byCmp v F := by
  refine funext fun z : S2 => ?_
  change p1bvcCut _ _ (NTSph.comp chain3.k v z) • (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre3.fold (NTSph.comp chain3.k v z)) (pt 2 : S2)
      (ntCentre3.fold (NTSph.comp chain3.k v z))).comp (p1byCmp v F z) = _
  rw [p1bvcCut_comp hv, p1cec_fold_ghost hv, one_smul]
  exact ContinuousLinearMap.ext fun w => tangentCoordChange_self (I := 𝓘(ℝ, E2))
    (x := (pt 2 : S2)) (z := (pt 2 : S2)) (mem_extChartAt_source _)

lemma p1bvcU_0 (G : Form E2 chain3.X) (z : S2) : p1byCmp 0 (p1bvcU G) z =
    p1bu1Chi3 z • (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z).comp (p1byCmp 0 G z) := by
  change p1nsCut _ _ z • (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
    (ntCentre3.fold (NTSph.comp chain3.k 0 z))
    (ntCentre3.fold (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 G z) = _
  rw [p1cs_fold_A]

lemma p1bvcU_gh {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (G : Form E2 chain3.X) :
    p1byCmp v (p1bvcU G) = p1byCmp v G := by
  refine funext fun z : S2 => ?_
  change p1bvcCut _ _ (NTSph.comp chain3.k v z) • (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
    (ntCentre3.fold (NTSph.comp chain3.k v z))
      (ntCentre3.fold (NTSph.comp chain3.k v z))).comp (p1byCmp v G z) = _
  rw [p1bvcCut_comp hv, p1cec_fold_ghost hv, one_smul]
  exact ContinuousLinearMap.ext fun w => tangentCoordChange_self (I := 𝓘(ℝ, E2))
    (x := (pt 2 : S2)) (z := (pt 2 : S2)) (mem_extChartAt_source _)

/-- **`Q (Dn F)` is the gluing at the second node of `χ Γ F`.** -/
theorem p1bvc_Qf_Dn (a₂ : ℂ) (F : Form E2 chain3.X) : p1bvQf (p1bvcDn a₂ F) =
    p1byTwo (p1byCmp 0 (p1bvcD F)) (p1byRot (p1bu1Glu a₂ (p1byPull1 (p1bvcD F)))) := by
  funext x
  rcases x with z | w
  · exact (p1bvcD_0 F z).symm
  · change p1byRot (p1bu1Glu a₂ (p1byPull1 F)) w = p1byRot (p1bu1Glu a₂ (p1byPull1 (p1bvcD F))) w
    rw [p1byPull1, p1byPull1, p1bvcD_gh (v := 1) (by decide), p1bvcD_gh (v := 2) (by decide)]

/-- **`Up (U μ)` is `χ₃ Γ⁻¹` of the splitting at the second node.** -/
theorem p1bvc_Up_Uf (a₂ : ℂ) (μ : Form E2 twoSpheres) :
    p1bvcUp a₂ (p1bvUf μ) = p1bvcU (p1bvcUp a₂ μ) := by
  refine p1by_ext3 ?_ ?_ ?_
  · exact funext fun z : S2 => (p1bvcU_0 (p1bvcUp a₂ μ) z).symm
  · rw [p1bvcU_gh (by decide)]; rfl
  · rw [p1bvcU_gh (by decide)]; rfl

end Cut

end GWMemoir
