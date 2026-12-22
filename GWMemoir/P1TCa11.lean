import GWMemoir.P1TCa10
import GWMemoir.P1TTa7

/-!
# The lift near an object with one node, for two atlases and variable ghost marks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Lemma 3.15 and Proposition 3.39 (pp. 73, 94).

The source is a family `s ↦ (a(s), x(s))` of gluing parameters and sections over the two spheres,
`s` in an open set of an sc-Banach space, with the ghost marks `w(s)`; the target is a second atlas
`B` with the centre `c'` and the ghost marks `m(K)`.

* `P1tc1Rel0`: the relation at a point with `a = 0`, with a Möbius map `M_e` on the main sphere and
  a Möbius map `M_f` on the ghost sphere, both fixing the node;
* `P1tc1Lift`: the lift near `s₀` with all of its data: the parameters `P(s) = (a′, v)`, the
  parameter `K(s)` of the ghost marks, the domain maps `D` (`GWMemoir.p1tcD`) and
  `C` (`GWMemoir.p1tcC`), the target change `g = M_{c'}⁻¹ ∘ M_c`, the images of the marks, and the
  relations for `a = 0` and `a ≠ 0`;
* **`p1tc1_lift_full`**: the lift.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength)
open GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EA" => p1NEuSc hA δ h0 hmono hD
local notation "EB" => p1NEuSc hB δ h0 hmono hDB
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- **The relation over `a = 0`** of a section `x` for the centre `c` and a section `x'` for the
centre `c'`. -/
structure P1tc1Rel0 (c c' : p1Conf3) (x : EA 0) (x' : EB 0) (e f : p1Conf3) : Prop where
  main_node : p1Mob e (pt 2) = pt 2
  ghost_node : p1Mob f (pt 2) = pt 2
  main : ∀ y, p1nnU0 c' x' (Sum.inl y) = p1nnU0 c x (Sum.inl (p1Mob e y))
  ghost : ∀ y, p1nnU0 c' x' (Sum.inr y) = p1nnU0 c x (Sum.inr (p1Mob f y))

/-- **A lift near `s₀` with its data.** -/
structure P1tc1Lift (m : ℂ → Fin 3 → ℂ) (c c' : p1Conf3) (N₂ : Set (EB 0)) {S : ScBanach}
    (a : S 0 → ℂ) (x : S 0 → EA 0) (w : S 0 → Fin 3 → ℂ) (s₀ : S 0) (x₀' : EB 0) (e f : p1Conf3)
    (K₀ : ℂ) (V : Set (S 0)) (P : S 0 → ℂ × P1tcW) (K : S 0 → ℂ) (X : S 0 → EB 0) : Prop where
  isOpen : IsOpen V
  mem : s₀ ∈ V
  /-- The parameter map, the parameter of the marks and the section are sc-smooth. -/
  par_smooth : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V P
  K_smooth : IsScSmooth (F := ScBanach.const ℂ) V K
  smooth : IsScSmooth V X
  par_base : (P s₀).1 = 0
  K_base : K s₀ = K₀
  base : X s₀ = x₀'
  /-- The domain maps at `s₀`. -/
  D_base : ∀ y, p1tcD (P s₀) y = p1Mob e y
  C_base : ∀ y, p1tcC (P s₀) y = p1Mob f y
  /-- The parameters lie in the domain of the neck data. -/
  neck : ∃ (M : ℝ) (Vw : Set P1tcW), P1tc1Coef (P s₀).2 p1tcB p1tcK1 p1tcK2 p1tcDp p1tcDm M Vw ∧
    P1tc1NeckForm p1tcB p1tcK1 p1tcK2 p1tcDp p1tcDm M Vw P V
  la : ∀ s ∈ V, P s ∈ p1ttLa p1tcK1 p1tcK2
  fst_lt : ∀ s ∈ V, ‖(P s).1‖ < saA1 hGC
  K_ne : ∀ s ∈ V, K s ≠ 0
  snd_mem : ∀ s ∈ V, X s ∈ N₂
  proj : ∀ s ∈ V, p1NProj hB δ h0 hmono hDB hGC hσD hβ (P s).1 (X s) = X s
  zero_iff : ∀ s ∈ V, a s = 0 ↔ (P s).1 = 0
  /-- The two gluing parameters. -/
  par_eq : ∀ s ∈ V, sdnl_cZ (a s) =
    Complex.exp (2 * Real.pi * (p1tcDm (P s) - p1tcDp (P s))) * sdnl_cZ (P s).1
  /-- The sections vanish at `inl e₀`. -/
  eta_zero : ∀ s ∈ V, ηB (X s) (Sum.inl (pt 0)) = 0
  /-- The images of the marked points of the ghost sphere. -/
  marks : ∀ s ∈ V, ∀ i, p1tcC (P s) (p1ttU (m (K s) i)) = p1ttU (w s i)
  /-- The relations over `a = 0`. -/
  rel_zero_main : ∀ s ∈ V, a s = 0 → ∀ y, p1NPre p1NLoc (ηB (X s)) (Sum.inl y) =
    p1ng1Tg c c' (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1tcD (P s) y)))
  rel_zero_ghost : ∀ s ∈ V, a s = 0 → ∀ y, p1NPre p1NLoc (ηB (X s)) (Sum.inr y) =
    p1ng1Tg c c' (p1NPre p1NLoc (ηA (x s)) (Sum.inr (p1tcC (P s) y)))
  /-- The relation of the glued maps over `a ≠ 0`. -/
  rel_ne : ∀ s ∈ V, a s ≠ 0 → ∀ y, p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) y =
    p1ng1Tg c c' (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s))) (p1tcD (P s) y))
  /-- The two domain maps correspond through the gluing identifications. -/
  conj : ∀ s ∈ V, a s ≠ 0 → ∀ y, p1tcD (P s) (p1ng1Inv (nodeSa_c (P s).1) y) =
    p1ng1Inv (nodeSa_c (a s)) (p1tcC (P s) y)

include hGA hs1 hsB hδ0 hδ hW in
/-- **The lift near `s₀`, `a(s₀) = 0`**, for the target marks `m(K)`. -/
theorem p1tc1_lift_full {m : ℂ → Fin 3 → ℂ} (hm : P1tcMk m) {c c' : p1Conf3} {S : ScBanach}
    {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → EA 0} (hxs : IsScSmooth Us x)
    {w : S 0 → Fin 3 → ℂ} (hws : IsScSmooth (F := ScBanach.const (Fin 3 → ℂ)) Us w)
    {W₀ W₁ : S 0 → ℂ} (hW₀ : IsScSmooth (F := ScBanach.const ℂ) Us W₀)
    (hW₁ : IsScSmooth (F := ScBanach.const ℂ) Us W₁)
    (hv0 : ∀ s ∈ Us, p1nnU0 c (x s) (Sum.inl (p1ttU (W₀ s))) = p1Pt c' 0)
    (hv1 : ∀ s ∈ Us, p1nnU0 c (x s) (Sum.inl (p1ttU (W₁ s))) = p1Pt c' 1)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (ha₀ : a s₀ = 0) {x₀' : EB 0} {e f : p1Conf3}
    (hrel : P1tc1Rel0 hA hD hB hDB c c' (x s₀) x₀' e f)
    (he0 : p1ttU (W₀ s₀) = p1Mob e (pt 0)) (he1 : p1ttU (W₁ s₀) = p1Mob e (pt 1))
    {K₀ : ℂ} (hK₀ : K₀ ≠ 0) (hf : ∀ i, p1Mob f (p1ttU (m K₀ i)) = p1ttU (w s₀ i))
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set (EB 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hr₀' : x₀' ∈ N₂) :
    ∃ V P K X, V ⊆ Us ∧
      P1tc1Lift hA hD hB hDB hGC hσD hβ m c c' N₂ a x w s₀ x₀' e f K₀ V P K X := by
  have hUsd := p1nsi_isScDomain hUs
  -- the source data and the parameters
  obtain ⟨α, β', hα, hfa⟩ := p1tc1_affine hrel.ghost_node
  set z : S 0 → P1tcZ := fun s => (a s, (W₀ s, W₁ s), w s) with hz
  have hzs : IsScSmooth (F := ScBanach.const P1tcZ) Us z :=
    has.scPair hUsd ((hW₀.scPair hUsd hW₁).scPair hUsd hws)
  have hzc : ContinuousOn z Us := hzs.isSc1.isSc0.continuousOn_base
  have hWne : W₀ s₀ ≠ W₁ s₀ := fun h => by
    have h' : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [← he0, ← he1, h]
    exact absurd (pt_injective (p1Mob_injective e h')) (by decide)
  obtain ⟨N, F, κ, hN, hzN, hF, hκ, hF0, hκ0, hC0, H⟩ := hm (z s₀) K₀ α β' ha₀ hWne hK₀ hα
    fun i => p1ttU_injective ((hf i).symm.trans (hfa _))
  set U' : Set (S 0) := Us ∩ z ⁻¹' N with hU'
  have hU'o : IsOpen U' := hzc.isOpen_inter_preimage hUs hN
  have hU'd := p1nsi_isScDomain hU'o
  have hU'U : U' ⊆ Us := inter_subset_left
  have hs₀' : s₀ ∈ U' := ⟨hs₀, hzN⟩
  have hNd : IsScDomain (ScBanach.const P1tcZ) N := p1nsi_isScDomain hN
  have hPs : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) U' fun s => F (z s) :=
    (IsScSmooth.of_contDiffOn_finiteDimensional hNd hF).comp hU'd hNd
      (hzs.of_subset hU'd hU'U) fun s hs => hs.2
  have hKs : IsScSmooth (F := ScBanach.const ℂ) U' fun s => κ (z s) :=
    (IsScSmooth.of_contDiffOn_finiteDimensional hNd hκ).comp hU'd hNd
      (hzs.of_subset hU'd hU'U) fun s hs => hs.2
  set P : S 0 → ℂ × P1tcW := fun s => F (z s) with hP
  have hP1 : (P s₀).1 = 0 := congrArg Prod.fst hF0
  -- the domain maps at the base point
  have hDb : p1tcD (P s₀) = p1Mob e := by
    refine p1tt_mob_ext fun i => ?_
    obtain ⟨-, -, -, -, g5, g6, -⟩ := H (z s₀) hzN
    fin_cases i
    · exact g5.trans he0
    · exact g6.trans he1
    · exact (p1tt_cf_zero_at hP1).trans hrel.main_node.symm
  have hCb : p1tcC (P s₀) = p1Mob f := by
    refine p1tt_mob_ext fun i => ?_
    fin_cases i
    · change p1tcC (P s₀) (pt 0) = p1Mob f (pt 0)
      rw [← p1ttU_one]; exact (hC0 1).trans (hfa 1).symm
    · change p1tcC (P s₀) (pt 1) = p1Mob f (pt 1)
      rw [← p1ttU_negI]; exact (hC0 _).trans (hfa _).symm
    · change p1tcC (P s₀) (pt 2) = p1Mob f (pt 2)
      rw [hrel.ghost_node, p1tcC, p1tc1_cg_eq]
      exact p1tt_cf_zero_at hP1
  -- the change of target
  have hinv : ∀ y w, p1Mob c' y = p1Mob c w → y = p1ng1Tg c c' w := fun y w e => by
    rw [p1ng1Tg, ← e, p1MobInv_p1Mob]
  have hg := contMDiff_p1ng1Tg c c'
  have hgpt : ∀ w i, p1Mob c w = p1Pt c' i → p1ng1Tg c c' w = pt i := fun w i h => by
    rw [p1ng1Tg, h]; exact p1MobInv_eval c' i
  have hc0 : Continuous (p1NPre p1NLoc (ηA (x s₀))) :=
    p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD (x s₀)).1
  have hP0 : P s₀ = ((0 : ℂ), (P s₀).2) := hF0
  have hrel' : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inl y) = p1ng1Tg c c'
      (p1NPre p1NLoc (ηA (x s₀)) (Sum.inl (p1tcD ((0 : ℂ), (P s₀).2) y))) := fun y => by
    rw [← hP0, hDb]; exact hinv _ _ (hrel.main y)
  have hrelg' : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) = p1ng1Tg c c'
      (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (p1tcC ((0 : ℂ), (P s₀).2) y))) := fun y => by
    rw [← hP0, hCb]; exact hinv _ _ (hrel.ghost y)
  have hcφ : Continuous fun y : S2 => φp (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      (hc0.comp continuous_inr) fun y => p1ng1_inr_source _ y
  obtain ⟨O, Ge, hOo, hKO, hGe, hOs, hO⟩ := p1ng1_exists_ext hg
    (K := range fun y : S2 => φp (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr y)))
    (isCompact_range hcφ) (by
      rintro _ ⟨y, rfl⟩
      simp only
      rw [(φp).left_inv (p1ng1_inr_source _ y)]
      have h := hrelg' (p1MobInv (p1ttCg p1tcK1 p1tcK2 p1tcDm ((0 : ℂ), (P s₀).2)) y)
      rw [p1tcC, p1Mob_p1MobInv] at h
      rw [← h]
      exact p1ng1_inr_source _ _)
  obtain ⟨V, hVo, h0V, hVU, X, hX, hX0, hneck, hV⟩ := p1tc1_lift_core hA hD hGA hs1 hB hDB hGC hσD
    hsB hδ0 hδ hW hβ hg hOo hGe hOs hO (p1tc1_coef (P s₀).2) hU'o (has.of_subset hU'd hU'U)
    (hxs.of_subset hU'd hU'U) hPs (fun s hs => (H (z s) hs.2).1) (fun s hs => (H (z s) hs.2).2.1)
    hs₀' hP0
    (fun s hs => hgpt _ 1 (by
      rw [show p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (F (z s))) (pt 1) = p1ttU (W₁ s) from
        (H (z s) hs.2).2.2.2.2.2.1]
      exact hv1 s hs.1))
    (fun s hs => hadm₁ s hs.1) hN₂o hadm₂ hr₀' (fun y => hKO (mem_range_self y)) hrel' hrelg'
    (saA1_pos hGC)
  have hVd := p1nsi_isScDomain hVo
  have hVUs : V ⊆ Us := hVU.trans hU'U
  have hPV : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V P := hPs.of_subset hVd hVU
  have hP1s : IsScSmooth (F := ScBanach.const ℂ) V fun s => (P s).1 := by
    have h1 : IsScSmooth (E := ScBanach.const (ℂ × P1tcW)) (F := ScBanach.const ℂ) univ
        (fun κ : ℂ × P1tcW => κ.1) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_fst.contDiffOn
    exact h1.comp hVd (isScDomain_univ _) hPV (mapsTo_univ _ _)
  have hlt : ∀ s ∈ V, ‖(P s).1‖ < saA1 hGC := fun s hs => (hV s hs).2.1
  set X' : S 0 → EB 0 := fun s => p1NProj hB δ h0 hmono hDB hGC hσD hβ (P s).1 (X s) with hX'
  have hX's : IsScSmooth V X' := p1ng1_proj_comp hB hDB hGC hσD hδ0 hβ hVd hP1s hX hlt
  have hX'c : ContinuousOn X' V := hX's.isSc1.isSc0.continuousOn_base
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hB δ h0 hmono hDB hGC hσD hβ _
  -- heights
  obtain ⟨b, hb⟩ := p1ng1_exists_ht (p1ng1_ht_lt_one (p1ttU_ne (W₀ s₀)))
  obtain ⟨b', hb'⟩ := p1ng1_exists_ht (p1ng1_ht_lt_one (q := pt 0) (fun h =>
    absurd (pt_injective h) (by decide)))
  have hdc : ContinuousOn (fun s => p1nsHt (p1ttU (W₀ s))) V :=
    (contMDiff_p1nsHt.continuous.comp contMDiff_p1ttU.continuous).comp_continuousOn
      (hW₀.isSc1.isSc0.continuousOn_base.mono hVUs)
  have hac : ContinuousOn (fun s => ‖a s‖) V :=
    (has.isSc1.isSc0.continuousOn_base.mono hVUs).norm
  have hPc : ContinuousOn (fun s => ‖(P s).1‖) V := hP1s.isSc1.isSc0.continuousOn_base.norm
  set R : ℝ := glSmall (2 * (b + 1)) with hR
  set R' : ℝ := glSmall (2 * (b' + 1)) with hR'
  set V' : Set (S 0) := ((V ∩ X' ⁻¹' N₂) ∩
    (V ∩ (fun s => p1nsHt (p1ttU (W₀ s))) ⁻¹' Iio (p1nsHt (p1ng1Pt b 0)))) ∩
      ((V ∩ (fun s => ‖a s‖) ⁻¹' Iio R) ∩ (V ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio R')) with hV'
  have hV'o : IsOpen V' := ((hX'c.isOpen_inter_preimage hVo hN₂o).inter
    (hdc.isOpen_inter_preimage hVo isOpen_Iio)).inter
      ((hac.isOpen_inter_preimage hVo isOpen_Iio).inter (hPc.isOpen_inter_preimage hVo isOpen_Iio))
  have hX'0 : X' s₀ = x₀' := (hX'z s₀ hP1).trans hX0
  have h0V' : s₀ ∈ V' := by
    refine ⟨⟨⟨h0V, ?_⟩, h0V, hb⟩, ⟨h0V, ?_⟩, h0V, ?_⟩
    · change X' s₀ ∈ N₂; rw [hX'0]; exact hr₀'
    · change ‖a s₀‖ < R; rw [ha₀, norm_zero]; exact glSmall_pos _
    · change ‖(P s₀).1‖ < R'; rw [hP1, norm_zero]; exact glSmall_pos _
  have hsub : V' ⊆ V := fun s hs => hs.1.1.1
  have hV'd := p1nsi_isScDomain hV'o
  have hz' : ∀ s ∈ V', a s = 0 ↔ (P s).1 = 0 := fun s hs => (H (z s) (hVU (hsub hs)).2).2.1
  have hzero : ∀ s ∈ V', a s = 0 → ∀ y,
      p1NPre p1NLoc (ηB (X' s)) (Sum.inl y) =
        p1ng1Tg c c' (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1tcD (P s) y))) ∧
      p1NPre p1NLoc (ηB (X' s)) (Sum.inr y) =
        p1ng1Tg c c' (p1NPre p1NLoc (ηA (x s)) (Sum.inr (p1tcC (P s) y))) := fun s hs h y => by
    rw [hX'z s ((hz' s hs).1 h)]
    exact (hV s (hsub hs)).2.2.2.2.1 h y
  have hne : ∀ s ∈ V', a s ≠ 0 → ∀ y, p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X' s))) y =
      p1ng1Tg c c' (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s))) (p1tcD (P s) y)) :=
    fun s hs h y => by
      obtain ⟨ζ, hζ⟩ := hadm₂ _ (hV s (hsub hs)).1
      obtain ⟨ζ', hζ'⟩ := hadm₂ _ hs.1.1.2
      exact (p1inw_gl_proj hB δ h0 hmono hDB hGC hσD hβ hsB (fun e => h ((hz' s hs).2 e))
        (hlt s (hsub hs)) (X s) hζ hζ' y).trans (((hV s (hsub hs)).2.2.2.2.2 h).1 y)
  refine ⟨V', P, fun s => κ (z s), X', hsub.trans hVUs, ?_⟩
  exact
    { isOpen := hV'o
      mem := h0V'
      par_smooth := hPs.of_subset hV'd (hsub.trans hVU)
      K_smooth := hKs.of_subset hV'd (hsub.trans hVU)
      smooth := hX's.of_subset hV'd hsub
      par_base := hP1
      K_base := hκ0
      base := hX'0
      D_base := fun y => congrFun hDb y
      C_base := fun y => congrFun hCb y
      neck := ⟨_, _, p1tc1_coef (P s₀).2, by
        obtain ⟨ε, h₁, Hy, hd⟩ := hneck
        exact ⟨ε, h₁, Hy, fun s hs => hd s (hsub hs)⟩⟩
      la := fun s hs => (hV s (hsub hs)).2.2.1
      fst_lt := fun s hs => hlt s (hsub hs)
      K_ne := fun s hs => (H (z s) (hVU (hsub hs)).2).2.2.2.1
      snd_mem := fun s hs => hs.1.1.2
      proj := fun s hs => congrArg (fun L => L (X s))
        (p1NProj_idem hB δ h0 hmono hDB hGC hσD hβ (hlt s (hsub hs)))
      zero_iff := hz'
      par_eq := fun s hs => (hV s (hsub hs)).2.2.2.1
      eta_zero := fun s hs => by
        refine p1tt_eta_zero_of ?_
        have hD0 : p1tcD (P s) (pt 0) = p1ttU (W₀ s) :=
          (H (z s) (hVU (hsub hs)).2).2.2.2.2.1
        have hval : p1ng1Tg c c' (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1ttU (W₀ s)))) = pt 0 :=
          hgpt _ 0 (hv0 s (hVUs (hsub hs)))
        by_cases ha : a s = 0
        · have h := (hzero s hs ha (pt 0)).1
          rwa [hD0, hval] at h
        · have ha' : (P s).1 ≠ 0 := fun h => ha ((hz' s hs).2 h)
          have h := hne s hs ha (pt 0)
          have h1 : 2 * (b + 1) < glLength (a s) := lt_glLength ha hs.2.1.2
          have h2 : 2 * (b' + 1) < glLength (P s).1 := lt_glLength ha' hs.2.2.2
          rw [hD0, p1ng1_gl_low hβ _ (b := b) (by linarith) hs.1.2.2,
            p1ng1_gl_low hβ _ (b := b') (by linarith) hb', hval] at h
          exact h
      marks := fun s hs => (H (z s) (hVU (hsub hs)).2).2.2.2.2.2.2
      rel_zero_main := fun s hs h y => (hzero s hs h y).1
      rel_zero_ghost := fun s hs h y => (hzero s hs h y).2
      rel_ne := hne
      conj := fun s hs h => ((hV s (hsub hs)).2.2.2.2.2 h).2 }

end Lift

end GWMemoir
