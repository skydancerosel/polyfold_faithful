import GWMemoir.SaQFredJVCSec

/-!
# Prop 4.12 (3) on the disk `{|a| < 1/2}`, the unglued case `a = 0` included

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (3) (p. 107)
and its proof (pp. 168–170).

**What (3) asserts near `a = 0`.**  Given a level `m`, a point `u₀ ∈ E_m` and `ε > 0`,
`‖[DL_a(u) û - DL_a(u₀) û] η‖_{F_m} ≤ ε ‖û‖_{E_m} ‖η‖_{F_m}` for all `a ∈ B_{1/2}`, all `u`
close to `u₀` on level `m`, all `û` and all `η`.  The set of parameters is the disk, `a = 0`
included, and the closeness of `u` to `u₀` does not depend on `a`.  At `a = 0`, `DL_0` is the
unglued map `[DA(u⁺) û⁺] η⁺` (p. 168), and the proof (pp. 168–170) gets the uniformity in `a`
from the sc⁰-continuity of `(a, u) ↦ DA(g(a, u))` on the closed disk.

**How it is proved here.**  `saQJV_prop412_three` (`SaQFredJVC1N.lean`) proves (3) for the
cut-off gluings at `(R, ϑ)` with `R ≥ 0`, uniformly in `R`, `ϑ` and the atlas; the uniformity
comes from the bound `‖β_a(· - 2) ⊕_a(r)‖ ≤ C ‖v‖` (`norm_glCutG_le`, `norm_glCutY_le`).  On
the disk the map of (2) uses the extended gluings `saQJVCZ_cutXF`, `saQJVCZ_cutYF` of
`SaQFredJVCZero.lean`: for `0 < |a| < 1/2` they are the cut-off gluings at `(R(a), ϑ(a))`, with
`R(a) > 4` (`saQJVD_cutXF_lvl_of_mem`), and otherwise, `a = 0` in particular, they are the neck
blocks `w_{jx,l}`, `w_{jy,l}` (`saQJVD_cutXE_of_not`), which are bounded by `‖v‖`.  So the
extended gluings are bounded uniformly in `a ∈ ℂ` (`saQJVD_norm_cut_unif`), and the argument of
`saQJV_prop412_three` goes through for every `a`, `a = 0` included.  No compactness in `a` is
needed.

## Main results

* `saQJVD_norm_cut_unif`, `saQJVD_norm_TD_unif`: the extended gluings and the maps `T_a`, `D_a`
  are bounded uniformly in `a ∈ ℂ` and in the atlas.
* `saQJVD_dL_lip`: `DL_a` is Lipschitz on bounded sets with a constant independent of `a ∈ ℂ`,
  `a = 0` included, and of the atlas, on both halves.
* **`saQJVD_prop412_three_disk`**: (3) in the memoir's form, for all `a ∈ ℂ` (so for all
  `a ∈ B_{1/2}`), with `ρ` depending only on `m`, `ε` and a bound for `‖u₀‖`.
* **`saQJVD_prop412_three_disk_lvl`**: the same estimate for the level-`m` maps of the
  sc-smooth maps of `saQJVCZ_prop412_two_disk`, i.e. for the map whose sc-smoothness is (2).
* **`saQJVD_prop412_three_disk_sec`**: the same on the section scale `H^{3,δ₀}_c`.
* `saQJVD_prop412_three_zero`: the case `a = 0` alone, with the neck blocks in place of the
  gluings.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (famDom isScDomain_famDom glLength glTwist)

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. An abstract `ε`-form of a Lipschitz bound -/

/-- If `F` is `C`-Lipschitz on the ball of radius `ρ₀ + 1`, then
`‖(F u û - F u₀ û) g‖ ≤ ε ‖û‖ ‖g‖` for `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < min 1 (ε / (C + 1))`. -/
lemma saQJVD_eps_of_lip {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {C ρ₀ ε : ℝ} (hC0 : 0 ≤ C) (hε : 0 < ε) (F : X → X →L[ℝ] Y →L[ℝ] Z)
    (hF : ∀ v v' : X, ‖v‖ ≤ ρ₀ + 1 → ‖v'‖ ≤ ρ₀ + 1 → ‖F v - F v'‖ ≤ C * ‖v - v'‖)
    {u₀ u : X} (hu₀ : ‖u₀‖ ≤ ρ₀) (hu : ‖u - u₀‖ < min 1 (ε / (C + 1))) (û : X) (g : Y) :
    ‖(F u û - F u₀ û) g‖ ≤ ε * ‖û‖ * ‖g‖ := by
  have hu1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
  have hu2 : ‖u - u₀‖ ≤ ε / (C + 1) := hu.le.trans (min_le_right _ _)
  have hun : ‖u‖ ≤ ρ₀ + 1 := by
    have := norm_le_insert' u u₀
    linarith
  have hεC : C * ‖u - u₀‖ ≤ ε := by
    calc C * ‖u - u₀‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hu2 hC0
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have h1 := hF u u₀ hun (by linarith)
  rw [← sub_apply]
  exact ((F u - F u₀).le_opNorm₂ û g).trans (by gcongr; exact h1.trans hεC)

/-! ## 2. The extended gluings are bounded uniformly in `a ∈ ℂ` -/

section Bound

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)

/-- **Outside `0 < |a| < 1/2` the extended `x` gluing is the neck block** `w_{jx,l}`; this
covers `a = 0` (`saQJVCZ_cutXE_zero`). -/
theorem saQJVD_cutXE_of_not {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (l : Fin (Module.finrank ℝ E)) {a : ℂ}
    (ha : a ∉ omgA) :
    saQJVCZ_cutXE δ h0 hmono hβ jx jy l a = saQJVB_neckWSc δ h0 hmono (jx, l) := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [saQJVCZ_cutXE, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_not _ ha]
  simp only [ScOperator.comp_apply]
  rw [saQJVCZ_N_of_not ha, map_zero, add_zero, add_zero]

/-- **Outside `0 < |a| < 1/2` the extended `y` gluing is the neck block** `w_{jy,l}`. -/
theorem saQJVD_cutYE_of_not {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (l : Fin (Module.finrank ℝ E)) {a : ℂ}
    (ha : a ∉ omgA) :
    saQJVCZ_cutYE δ h0 hmono hβ jx jy l a = saQJVB_neckWSc δ h0 hmono (jy, l) := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [saQJVCZ_cutYE, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_not _ ha]
  simp only [ScOperator.comp_apply]
  rw [saQJVCZ_N_of_not ha, map_zero, add_zero, add_zero]

variable (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

/-- For `0 < |a| < 1/2` the extended `x` gluing on level `m` is the cut-off gluing
`saQJV_cutX` at `(R(a), ϑ(a))`. -/
lemma saQJVD_cutXF_lvl_of_mem {a : ℂ} (ha : a ∈ omgA) (l : Fin (Module.finrank ℝ E)) :
    saQJVCZ_cutXF δ h0 hmono A a l m =
      saQJV_cutX δ h0 hmono m A (glLength a) (glTwist a) l := by
  change saQJVCZ_cutXE δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l a m = _
  rw [saQJVCZ_cutXE_of_mem ha]
  rfl

/-- For `0 < |a| < 1/2` the extended `y` gluing on level `m` is `saQJV_cutY` at
`(R(a), ϑ(a))`. -/
lemma saQJVD_cutYF_lvl_of_mem {a : ℂ} (ha : a ∈ omgA) (l : Fin (Module.finrank ℝ E)) :
    saQJVCZ_cutYF δ h0 hmono A a l m =
      saQJV_cutY δ h0 hmono m A (glLength a) (glTwist a) l := by
  change saQJVCZ_cutYE δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l a m = _
  rw [saQJVCZ_cutYE_of_mem ha]
  rfl

/-- Outside `0 < |a| < 1/2` (so at `a = 0`) the extended `x` gluing on level `m` is the neck
block `w_{jx,l}`. -/
lemma saQJVD_cutXF_lvl_of_not {a : ℂ} (ha : a ∉ omgA) (l : Fin (Module.finrank ℝ E)) :
    saQJVCZ_cutXF δ h0 hmono A a l m = neckWL δ h0 hmono m (glNodeX A, l) := by
  change saQJVCZ_cutXE δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l a m = _
  rw [saQJVD_cutXE_of_not δ h0 hmono _ _ _ _ ha]
  rfl

/-- Outside `0 < |a| < 1/2` (so at `a = 0`) the extended `y` gluing on level `m` is the neck
block `w_{jy,l}`. -/
lemma saQJVD_cutYF_lvl_of_not {a : ℂ} (ha : a ∉ omgA) (l : Fin (Module.finrank ℝ E)) :
    saQJVCZ_cutYF δ h0 hmono A a l m = neckWL δ h0 hmono m (glNodeY A, l) := by
  change saQJVCZ_cutYE δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l a m = _
  rw [saQJVD_cutYE_of_not δ h0 hmono _ _ _ _ ha]
  rfl

lemma saQJVD_zero_not_mem : (0 : ℂ) ∉ omgA := fun h => h.1 rfl

variable {A}

/-- **The extended gluings are bounded uniformly in `a ∈ ℂ` and in the atlas**, on level `m`:
for `0 < |a| < 1/2` by `norm_glCutG_le`, `norm_glCutY_le` (`R(a) > 4`), otherwise by
`‖w_{j,l} v‖ ≤ ‖v‖`. -/
theorem saQJVD_norm_cut_unif : ∃ C, 0 ≤ C ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ)
      (l : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) m),
      ‖saQJVCZ_cutXF δ h0 hmono A a l m v‖ ≤ C * ‖v‖ ∧
        ‖saQJVCZ_cutYF δ h0 hmono A a l m v‖ ≤ C * ‖v‖ := by
  obtain ⟨Cg, hCg0, hCg⟩ := norm_glCutG_le (E := E) (Q := E) (q := (0 : E)) δ h0 hmono
    isCutoff_stdCutoff m
  obtain ⟨Cy, hCy0, hCy⟩ := norm_glCutY_le (E := E) (Q := E) (q := (0 : E)) δ h0 hmono
    isCutoff_stdCutoff m
  refine ⟨max (max Cg Cy) 1, by positivity, fun A a l v => ?_⟩
  have hv := norm_nonneg v
  by_cases ha : a ∈ omgA
  · have hR : 0 ≤ glLength a := by
      have := four_lt_glLength (a := a) ha.1 ha.2
      linarith
    rw [saQJVD_cutXF_lvl_of_mem δ h0 hmono m A ha, saQJVD_cutYF_lvl_of_mem δ h0 hmono m A ha]
    refine ⟨(hCg (glNodeX A) (glNodeY A) l _ hR _ v).trans ?_,
      (hCy (glNodeX A) (glNodeY A) l _ hR _ v).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hv
    · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hv
  · rw [saQJVD_cutXF_lvl_of_not δ h0 hmono m A ha, saQJVD_cutYF_lvl_of_not δ h0 hmono m A ha]
    have h1 : ‖v‖ ≤ max (max Cg Cy) 1 * ‖v‖ :=
      le_mul_of_one_le_left hv (le_max_right _ _)
    exact ⟨(norm_neckWL_apply_le δ h0 hmono m _ v).trans h1,
      (norm_neckWL_apply_le δ h0 hmono m _ v).trans h1⟩

/-- `T_a` and `D_a` with the extended gluings are bounded uniformly in `a ∈ ℂ` and in the
atlas, on both halves. -/
lemma saQJVD_norm_TD_unif : ∃ K, 0 ≤ K ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ‖saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A a l m)‖ ≤ K ∧
      ‖saQJV_D δ h0 hmono m (fun l => saQJVCZ_cutXF δ h0 hmono A a l m)‖ ≤ K ∧
      ‖saQJV_T δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A a l m)‖ ≤ K ∧
      ‖saQJV_D δ h0 hmono m (fun l => saQJVCZ_cutYF δ h0 hmono A a l m)‖ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := saQJVD_norm_cut_unif (E := E) δ h0 hmono m
  refine ⟨saQJV_KTD δ h0 hmono m C, by unfold saQJV_KTD; positivity, fun A a => ?_⟩
  have hx := saQJV_norm_TD_le δ h0 hmono m hC0
    (cut := fun l => saQJVCZ_cutXF δ h0 hmono A a l m) fun l v => (hC A a l v).1
  have hy := saQJV_norm_TD_le δ h0 hmono m hC0
    (cut := fun l => saQJVCZ_cutYF δ h0 hmono A a l m) fun l v => (hC A a l v).2
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

end Bound

/-! ## 3. Prop 4.12 (3) for every `a ∈ ℂ` -/

section Three

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **`DL_a` is Lipschitz on bounded sets uniformly in `a ∈ ℂ`, `a = 0` included**, and in the
atlas, on both halves, with the extended gluings. -/
theorem saQJVD_dL_lip (ρ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ v v' : (blocks A δ h0 hmono) m, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
        ‖saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v'‖ ≤
          C * ‖v - v'‖ ∧
        ‖saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v'‖ ≤
          C * ‖v - v'‖ := by
  obtain ⟨K, -, hK⟩ := saQJVD_norm_TD_unif (E := E) δ h0 hmono m
  obtain ⟨C, hC0, hC⟩ := saQJV_comp_lip (saQJV_lipB_dM J q δ h0 hmono m k) K ρ
  exact ⟨C, hC0, fun A a v v' hv hv' =>
    ⟨hC _ (hK A a).1 v v' hv hv', hC _ (hK A a).2.2.1 v v' hv hv'⟩⟩

/-- **Prop 4.12 (3) on the disk, `a = 0` included, both halves**: given a level `m`, a bound
`ρ₀` and `ε > 0`, there is `ρ > 0` such that for every section atlas, every `a ∈ ℂ` (in
particular every `a ∈ B_{1/2}`), every `u₀` with `‖u₀‖ ≤ ρ₀`, every `u` with `‖u - u₀‖ < ρ` on
level `m`, every `û` and every `η = g`,
`‖[DL_a(u) û - DL_a(u₀) û] g‖ ≤ ε ‖û‖ ‖g‖`, where `DL_a` is built from the extended gluings
`saQJVCZ_cutXF` (`x` half) and `saQJVCZ_cutYF` (`y` half); at `a = 0` these are the neck
blocks. -/
theorem saQJVD_prop412_three_disk (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (blocks A δ h0 hmono) m)
        (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2),
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u û -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u₀ û) g‖ ≤
          ε * ‖û‖ * ‖g‖ ∧
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u û -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u₀ û) g‖ ≤
          ε * ‖û‖ * ‖g‖ := by
  obtain ⟨C, hC0, hC⟩ := saQJVD_dL_lip J q δ h0 hmono m k (ρ₀ + 1)
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity),
    fun A a u₀ u hu₀ hu û g => ⟨?_, ?_⟩⟩
  · exact saQJVD_eps_of_lip hC0 hε _ (fun v v' hv hv' => (hC A a v v' hv hv').1) hu₀ hu û g
  · exact saQJVD_eps_of_lip hC0 hε _ (fun v v' hv hv' => (hC A a v v' hv hv').2) hu₀ hu û g

/-- **Prop 4.12 (3) at `a = 0`, both halves**: the estimate of `saQJVD_prop412_three_disk` for
the unglued maps, built from the neck blocks `w_{jx,l}` and `w_{jy,l}`, with the same `ρ` as for
every `a ≠ 0`. -/
theorem saQJVD_prop412_three_zero (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (blocks A δ h0 hmono) m)
        (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2),
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) u û -
            saQJV_dL J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) u₀ û)
            g‖ ≤ ε * ‖û‖ * ‖g‖ ∧
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) u û -
            saQJV_dL J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) u₀ û)
            g‖ ≤ ε * ‖û‖ * ‖g‖ := by
  obtain ⟨ρ, hρ, h⟩ := saQJVD_prop412_three_disk J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A u₀ u hu₀ hu û g => ?_⟩
  have hX : (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) =
      fun l => neckWL δ h0 hmono m (glNodeX A, l) :=
    funext fun l => saQJVD_cutXF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l
  have hY : (fun l => saQJVCZ_cutYF δ h0 hmono A 0 l m) =
      fun l => neckWL δ h0 hmono m (glNodeY A, l) :=
    funext fun l => saQJVD_cutYF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l
  have := h A 0 u₀ u hu₀ hu û g
  rw [hX, hY] at this
  exact this

/-- **Prop 4.12 (3) for the level maps of (2), on the disk, both halves**: with `ρ` as in
`saQJVD_prop412_three_disk`, the level-`m` maps of the sc-smooth maps
`(a, u, û, η) ↦ DL_a(u) û · η` of `saQJVCZ_prop412_two_disk` satisfy
`‖DL_a(u) û · g - DL_a(u₀) û · g‖ ≤ ε ‖û‖ ‖g‖` for all `a ∈ ℂ`, `a = 0` included. -/
theorem saQJVD_prop412_three_disk_lvl (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (blocks A δ h0 hmono) m) (g : (saQJVB_GS δ h0 hmono E) m),
        ‖levelMap (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
              ((a, ((u, û), g)) : (saQJVB_DD δ h0 hmono (A := A) ℂ) m) -
            levelMap (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
              ((a, ((u₀, û), g)) : (saQJVB_DD δ h0 hmono (A := A) ℂ) m)‖ ≤
          ε * ‖û‖ * ‖g‖ ∧
        ‖levelMap (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
              ((a, ((u, û), g)) : (saQJVB_DD δ h0 hmono (A := A) ℂ) m) -
            levelMap (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
              ((a, ((u₀, û), g)) : (saQJVB_DD δ h0 hmono (A := A) ℂ) m)‖ ≤
          ε * ‖û‖ * ‖g‖ := by
  obtain ⟨ρ, hρ, h⟩ := saQJVD_prop412_three_disk J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A a u₀ u hu₀ hu û g => ?_⟩
  obtain ⟨⟨-, -, -, hXl⟩, ⟨-, -, -, hYl⟩⟩ := saQJVCZ_prop412_two_disk J q δ h0 hmono k A
  rw [hXl, hXl, hYl, hYl]
  exact h A a u₀ u hu₀ hu û g

/-- **Prop 4.12 (3) on the section scale, on the disk, both halves**: the estimate of
`saQJVD_prop412_three_disk` for `u₀, u, û ∈ H^{3+m,δ_m}_c`, read through the inclusion
`saQJVC_secIncl` of the section scale, for every density proof and every `a ∈ ℂ`. -/
theorem saQJVD_prop412_three_disk_sec (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)
      (a : ℂ), ∀ u₀ u : (sectionSc A δ h0 hmono hS) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (sectionSc A δ h0 hmono hS) m)
        (g : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 2),
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u) (saQJVC_secIncl δ h0 hmono hS m û) -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u₀) (saQJVC_secIncl δ h0 hmono hS m û)) g‖ ≤
          ε * ‖û‖ * ‖g‖ ∧
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u) (saQJVC_secIncl δ h0 hmono hS m û) -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m)
              (saQJVC_secIncl δ h0 hmono hS m u₀) (saQJVC_secIncl δ h0 hmono hS m û)) g‖ ≤
          ε * ‖û‖ * ‖g‖ := by
  obtain ⟨ρ, hρ, h⟩ := saQJVD_prop412_three_disk J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A hS a u₀ u hu₀ hu û g => ?_⟩
  have hn : ∀ x : (sectionSc A δ h0 hmono hS) m, ‖saQJVC_secIncl δ h0 hmono hS m x‖ = ‖x‖ :=
    fun _ => rfl
  have hd : ‖saQJVC_secIncl δ h0 hmono hS m u - saQJVC_secIncl δ h0 hmono hS m u₀‖ < ρ := by
    rw [← map_sub, hn]; exact hu
  have := h A a _ _ (by rw [hn]; exact hu₀) hd (saQJVC_secIncl δ h0 hmono hS m û) g
  rw [hn] at this
  exact this

end Three

end GWMemoir
