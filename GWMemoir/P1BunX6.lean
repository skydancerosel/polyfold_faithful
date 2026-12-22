import GWMemoir.P1BunX5
import GWMemoir.P1BunT52

/-!
# The fibre maps to the sphere at a fixed gluing parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Lemma 3.17 (pp. 72–74) and §4 (pp. 101–121): the fibre maps `NA`, `NB` of
`GWMemoir.P1BunT37` between the forms along `(id, e₂)` on `S² ∪ S²` and the forms along the identity
of `S²`, at a fixed gluing parameter `a` and for the normalizations `Θ = id`, `N = id`.  With
`G = G_a(η_x)` and `ex(y, ξ_x(y)) = G(y)` they are `F ↦ Γ(ξ_x)⁻¹ · H_a F` and its inverse.  For
small `a` and `x` the section `ξ_x` is small, and the maps are sc-smooth in `x`.

They serve as inclusions and projections for the parts of a form away from the node: `H_a F` is
`M F₁` where `b_a = 1` and `K I_a^* F₂` where `b_a = 0`.

* `p1bxId`: the identity as a holomorphic automorphism;
* `p1bx6_exi_le`: `|ex_y⁻¹(W)|` in the chart is at most a constant times `d(W, y)`;
* **`p1bx6_exists_rad`**: a radius for `a` and `x`, uniform in `x`, for which the base data
  `P1BvtBase a id η_x id ξ_x` hold and `ξ_x` is small;
* `p1bx6Ops`: the operators of `GWMemoir.P1BvtOps` at a fixed `a`;
* **`p1bx6_local`**: `NA` and `NB` at a fixed `a` as families of fibre maps near every small `x₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The identity -/

/-- The identity as a holomorphic automorphism of `S²`. -/
def p1bxId : HolAutS2 where
  φ := id
  ψ := id
  smooth_φ := contMDiff_id
  smooth_ψ := contMDiff_id
  left _ := rfl
  right _ := rfl
  holo y v := by rw [mfderiv_id]; rfl

/-- The identity as a diffeomorphism of `S²`. -/
abbrev p1bxIdD : S2D := Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞

lemma p1bxIdD_holo (y : S2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) p1bxIdD y).comp (jStdMap y) =
    (jStdMap (p1bxIdD y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) p1bxIdD y) := by
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxIdD : S2 → S2) y = ContinuousLinearMap.id ℝ E2 :=
    mfderiv_id
  rw [e]
  rfl

lemma p1bx_pull_id {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ : Form E sphere3) : zwPull p1bxIdD ξ = ξ := by
  refine funext fun y : S2 => ?_
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxIdD : S2 → S2) y = ContinuousLinearMap.id ℝ E2 :=
    mfderiv_id
  change (ξ y).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxIdD : S2 → S2) y : E2 →L[ℝ] E2) = ξ y
  rw [e]
  exact ContinuousLinearMap.comp_id _

/-! ## 2. Small sections -/

section Small

/-- For unit vectors at distance `t ≤ 1`: `⟪y, W⟫ ≥ 1/2` and `|⟪y, W⟫⁻¹ W - y| ≤ 3 t`. -/
lemma p1bx6_inner {y W : S2} (h : dist W y ≤ 1) :
    1 / 2 ≤ inner ℝ (y : E3) (W : E3) ∧
      ‖(inner ℝ (y : E3) (W : E3))⁻¹ • (W : E3) - (y : E3)‖ ≤ 3 * dist W y := by
  have hy : ‖(y : E3)‖ = 1 := norm_eq_of_mem_sphere y
  have hW : ‖(W : E3)‖ = 1 := norm_eq_of_mem_sphere W
  set t := dist W y with ht
  have ht0 : 0 ≤ t := dist_nonneg
  have hd : ‖(W : E3) - (y : E3)‖ = t := by rw [ht, Subtype.dist_eq, dist_eq_norm]
  have hi : inner ℝ (y : E3) (W : E3) = 1 - t ^ 2 / 2 := by
    have := norm_sub_sq_real (W : E3) (y : E3)
    rw [hd, hW, hy, real_inner_comm] at this
    linarith
  have hge : 1 / 2 ≤ inner ℝ (y : E3) (W : E3) := by rw [hi]; nlinarith
  refine ⟨hge, ?_⟩
  set r := inner ℝ (y : E3) (W : E3) with hr
  have hr0 : 0 < r := by linarith
  have e : r⁻¹ • (W : E3) - (y : E3) = (r⁻¹ - 1) • (W : E3) + ((W : E3) - (y : E3)) := by
    rw [sub_smul, one_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hW, mul_one, hd]
  have h1 : r⁻¹ - 1 = (1 - r) / r := by field_simp
  have h2 : 0 ≤ (1 - r) / r := div_nonneg (by rw [hi]; nlinarith) hr0.le
  have h3 : (1 - r) / r ≤ 2 * t := by
    rw [div_le_iff₀ hr0, hi]; nlinarith
  rw [Real.norm_eq_abs, h1, abs_of_nonneg h2]
  linarith

/-- The reading of `ex_y⁻¹(W)` at the disc point `y`. -/
lemma p1bx6_read (z : S2) (ε : ℝ) (p : ℝ × ℝ) {W : S2} (hW : W ∈ ncM_hemi (p1nsDp z ε p)) :
    tangentCoordChange 𝓘(ℝ, E2) (p1nsDp z ε p) z (p1nsDp z ε p) (ncM_exInv (p1nsDp z ε p) W) =
      p1g6T z (p1nsPl z ε p, (W : E3)) := by
  have ht : (extChartAt 𝓘(ℝ, E2) z).target = univ := sphere3_chartsOnto z
  have hpl : extChartAt 𝓘(ℝ, E2) z (p1nsDp z ε p) = p1nsPl z ε p := by
    rw [p1nsDp_eq, (extChartAt 𝓘(ℝ, E2) z).right_inv (by rw [ht]; exact mem_univ _)]
  rw [p1g6T_eq (p1nsDp_mem_source z ε p) hW, hpl]

variable {As : SectionAtlas (E := E2) sphere3 ncMU}

/-- **The reading of `ex_y⁻¹(W)` is small for `W` near `y`**, uniformly on the discs of an atlas. -/
lemma p1bx6_exi_le {e : ℝ} (he : 0 < e) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (i : Fin As.nd), ∀ p ∈ KP,
    ∀ W : S2, dist W (p1nsDp (As.center i) (As.ε i) p) < ε →
      ‖p1g6T (As.center i) (p1nsPl (As.center i) (As.ε i) p, (W : E3))‖ ≤ e := by
  have h1 : ∀ i : Fin As.nd, ∃ C : ℝ, ∀ p ∈ KP,
      ‖lbM (As.center i) (p1nsPl (As.center i) (As.ε i) p)‖ ≤ C := fun i => by
    have hc : Continuous fun p => lbM (As.center i) (p1nsPl (As.center i) (As.ε i) p) :=
      ((contDiff_lbM (As.center i)).comp (contDiff_p1nsPl (As.center i) (As.ε i))).continuous
    obtain ⟨C, hC⟩ := isCompact_KP.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, hC⟩
  choose C hC using h1
  set M : ℝ := 1 + ∑ i, |C i| with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i, |C i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hCM : ∀ i, C i ≤ M := fun i => by
    have := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := le_abs_self (C i)
    linarith
  refine ⟨min 1 (e / (3 * M)), lt_min one_pos (by positivity), min_le_left _ _,
    fun i p hp W hW => ?_⟩
  obtain ⟨-, h2⟩ := p1bx6_inner (hW.le.trans (min_le_left _ _))
  have hinc : s2Inc (As.center i) (p1nsPl (As.center i) (As.ε i) p) =
      ((p1nsDp (As.center i) (As.ε i) p : S2) : E3) := rfl
  unfold p1g6T
  rw [hinc]
  refine ((lbM (As.center i) (p1nsPl (As.center i) (As.ε i) p)).le_opNorm _).trans ?_
  have h3 : dist W (p1nsDp (As.center i) (As.ε i) p) ≤ e / (3 * M) :=
    hW.le.trans (min_le_right _ _)
  calc ‖lbM (As.center i) (p1nsPl (As.center i) (As.ε i) p)‖ * _
      ≤ M * (3 * (e / (3 * M))) :=
        mul_le_mul ((hC i p hp).trans (hCM i)) (h2.trans (by linarith)) (norm_nonneg _)
          (by linarith)
    _ = e := by field_simp

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

variable (As) in
/-- The section `ξ_x`, `ex(y, ξ_x(y)) = G_a(η)(y)`. -/
abbrev p1bxXi (a : ℂ) (η : Section E2 twoSpheres) : Section E2 sphere3 :=
  p1g6Eta ncMU (p1bu1G a η)

variable (As) in
/-- **A radius for `a` and `x`**: for `0 < |a| < r` and `‖x‖ < r` the glued map is near the
identity, the base data hold with `Θ = id`, `N = id`, and `ξ_x` is small on the discs. -/
theorem p1bx6_exists_rad : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∀ a : ℂ, a ≠ 0 → ‖a‖ < r →
    ∀ x : EU 0, ‖x‖ < r →
      (∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηe x) y : S2) : E3)) ∧
      P1BvtBase a p1bxIdD (ηe x) p1bxId (p1bxXi a (ηe x)) ∧
      ∀ i, ∀ p ∈ closedDisc, (p1bvPl (As.center i) (As.ε i) p, p1bvRd As (p1bxXi a (ηe x)) i p) ∈
        s2Good jStd (As.center i) := by
  obtain ⟨ε, hε, hε1, H⟩ := p1bx6_exi_le (As := As) (s2BlkEps_pos jStd As)
  obtain ⟨r, hr, Hr⟩ := p1c8_eta_gl_close hA δ h0 hmono hD hε
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), min_le_right _ _, fun a ha0 ha x hx => ?_⟩
  have hcl := Hr isCutoff_stdCutoff a ha0 (ha.trans_le (min_le_left _ _)) x
    (hx.trans_le (min_le_left _ _))
  have hΛ : a ∈ t4kΛ := ⟨ha0, ha.trans_le (min_le_right _ _)⟩
  have hin : ∀ y : S2, 1 / 2 ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηe x) y : S2) : E3) :=
    fun y => (p1bx6_inner ((hcl y).le.trans hε1)).1
  have hhemi : ∀ y, p1bu1G a (ηe x) y ∈ ncM_hemi (ncMU y) := fun y =>
    lt_of_lt_of_le (by norm_num) (hin y)
  have hrd : ∀ i, ∀ p ∈ KP, ‖s2C (As.center i) (p1bxXi a (ηe x))
      (sphere3.place (As.center i) (As.ε i) p)‖ ≤ s2BlkEps jStd As := by
    intro i p hp
    have h := H i p hp _ (hcl (p1nsDp (As.center i) (As.ε i) p))
    rw [← p1bx6_read (As.center i) (As.ε i) p (hhemi (p1nsDp (As.center i) (As.ε i) p))] at h
    exact h
  refine ⟨fun y => by have := hin y; linarith, ⟨hΛ, p1bu1_hU _, fun y =>
    p1bta_isUnit_of_small _ hrd y, p1bxIdD_holo, fun y => (p1g6_ex_eta hhemi y).symm⟩,
    fun i p hp => s2BlkEps_spec jStd As i p (closedDisc_sub_KP hp) _
      (hrd i p (closedDisc_sub_KP hp))⟩

end Small

/-! ## 3. The operators at a fixed parameter -/

section Loc

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- **The operators `P1BvtOps` at a fixed `a`** with `0 < |a| < 1/2` and `Θ = id`. -/
theorem p1bx6_exists_ops {a : ℂ} (ha : a ∈ t4kΛ) (v₀ : ℂ) :
    Nonempty (P1BvtOps C (As := As) (V := ℂ) δs h0s hmonos (fun _ => a) (fun _ => p1bxIdD) v₀) := by
  obtain ⟨B₁, -, m₁, -, F, -, rF⟩ := p1bv_gluFam (ContinuousLinearMap.id ℝ ℂ) (v₀ := a) As δs h0s
    hmonos (p1bvA0 C) C.δ C.h0 C.hmono (p1bvA0_std C) (p1bvA0_glue C) ha
  obtain ⟨B₂, -, m₂, R, -, rR⟩ := p1bv_cutFam (ContinuousLinearMap.id ℝ ℂ) (v₀ := a) As δs h0s
    hmonos (p1bvA0 C) C.δ C.h0 C.hmono (p1bvA0_std C) ha
  have hc : ∀ {X Y : ScBanach} (T : ScOperator X Y) (n : ℕ),
      IsScFam n ℂ X Y univ (fun _ => T) := fun T n => isScFam_const n univ T
  refine ⟨{
    B := univ
    open_B := isOpen_univ
    mem := mem_univ _
    Fa := fun _ => F a
    Ra := fun _ => R a
    Th := fun _ => ScOperator.id _
    Ti := fun _ => ScOperator.id _
    hFa := hc _
    hRa := hc _
    hTh := hc _
    hTi := hc _
    rFa := fun v _ ν x hν hx => ?_
    rRa := fun v _ φ x hx => ?_
    mRa := fun v _ x hx => ?_
    rTh := fun v _ ξ x hx => ?_
    rTi := fun v _ ξ x hx => ?_ }⟩
  · have h := rF a m₁ ν x hν hx
    rw [p1bvtHat, p1bx_pull_id]
    exact h
  · have h := rR a m₂ φ x hx
    have e : zwPull p1bxIdD.symm φ = φ := p1bx_pull_id φ
    rw [p1bvtSpl, e]
    exact h
  · rw [fibreSpace_eq_formsSub] at hx ⊢
    obtain ⟨φ, hφ, hr⟩ := hx
    exact ⟨_, p1bx_cut_anti (a := a) hφ, rR a m₂ φ x hr⟩
  · rw [p1bx_pull_id]; exact hx
  · have e : zwPull p1bxIdD.symm ξ = ξ := p1bx_pull_id ξ
    rw [e]; exact hx

/-- The constant parameters `λ ↦ (a, id, id)`. -/
def p1bx6Par (a : ℂ) : P1BvtPar 1 := ⟨fun _ => a, fun _ => p1bxIdD, fun _ => p1bxId⟩

lemma p1bx6Par_smAt {a : ℂ} (ha : a ∈ t4kΛ) (l : Fin 1 → ℝ) : (p1bx6Par a).SmAt l :=
  ⟨ha, fun _ => contMDiffAt_snd, fun _ => contMDiffAt_snd, fun _ => contMDiffAt_snd⟩

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "FS" => s2FibSc jStd hAs δs h0s hmonos
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- The condition on the radius `r` of `p1bx6_exists_rad`. -/
def P1bx6Rad (As : SectionAtlas (E := E2) sphere3 ncMU) (r : ℝ) : Prop :=
  ∀ a : ℂ, a ≠ 0 → ‖a‖ < r → ∀ x : EU 0, ‖x‖ < r →
    (∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηe x) y : S2) : E3)) ∧
    P1BvtBase a p1bxIdD (ηe x) p1bxId (p1bxXi a (ηe x)) ∧
    ∀ i, ∀ p ∈ closedDisc, (p1bvPl (As.center i) (As.ε i) p, p1bvRd As (p1bxXi a (ηe x)) i p) ∈
      s2Good jStd (As.center i)

/-- `m : (t, x) ↦ (1, ξ_x)` as an sc-smooth map: the point of the coefficients, at a fixed `a`. -/
def P1bx6M (a : ℂ) (r : ℝ) (m : (parDom ℂ EU) 0 → (p1buCX As 1 δs h0s hmonos) 0) : Prop :=
  IsScSmooth (E := parDom ℂ EU) (F := p1buCX As 1 δs h0s hmonos) univ m ∧
    ∀ q : (parDom ℂ EU) 0, ((m q).1 : Fin 1 → ℝ) = (fun _ => 1) ∧
      (‖q.2‖ < r → IsContSection ncMU (p1bxXi a (ηe q.2)) ∧
        IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bxXi a (ηe q.2)) (m q).2)

include hG hs1 hAs in
theorem p1bx6_exists_m {r : ℝ} (hr : P1bx6Rad hA δ h0 hmono hD As r) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < r) (ha2 : a ∈ t4kΛ) :
    ∃ m, P1bx6M δs h0s hmonos hA δ h0 hmono hD (As := As) a r m := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨m, hm, hm'⟩ := p1bx5_exists_xi hA δ h0 hmono hD hG hs1 hAs δs h0s hmonos GB ha2
    (m₀ := 1 / 4) (by norm_num)
  have hd := isScDomain_univ (parDom ℂ EU)
  have hc : IsScSmooth (E := parDom ℂ EU) (F := ScBanach.const (Fin 1 → ℝ)) univ
      (fun _ => (fun _ => 1 : Fin 1 → ℝ)) := ncMap_isScSmooth_of
    (fun m _ => ⟨(fun _ => 1 : Fin 1 → ℝ), by rw [ScBanach.const_toBase]⟩)
    fun m => contDiff_const
  have h2 : IsScSmooth (E := parDom ℂ EU) (F := blocks As δs h0s hmonos) univ (fun q => m q.2) :=
    hm.comp hd (isScDomain_univ _) (((ScBanach.const ℂ).prodSndOp EU).isScSmooth hd)
      (mapsTo_univ _ _)
  refine ⟨_, hc.scPair hd h2, fun q => ⟨rfl, fun hq => ?_⟩⟩
  obtain ⟨k1, k2, -⟩ := hm' q.2 (hr a ha0 ha q.2 hq).1
  exact ⟨k1, k2⟩

/-- **`NA` and `NB` at a fixed `a` as families of fibre maps** near every `u₀ = (t₀, x₀)` with
`‖x₀‖ < r`. -/
theorem p1bx6_local (GS : GlueData As) (h1 : ∀ o, C.A.s0 o = 1) {r : ℝ}
    (hr : P1bx6Rad hA δ h0 hmono hD As r) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < r)
    (haC : ‖a‖ < ntSpA1 C) {m : (parDom ℂ EU) 0 → (p1buCX As 1 δs h0s hmonos) 0}
    (hm : P1bx6M δs h0s hmonos hA δ h0 hmono hD a r m) {u₀ : (parDom ℂ EU) 0} (hu₀ : ‖u₀.2‖ < r) :
    ∃ G' : Set ((parDom ℂ EU) 0), IsOpen G' ∧ u₀ ∈ G' ∧ (∀ u ∈ G', ‖u.2‖ < r) ∧
      ∃ (NA : (parDom ℂ EU) 0 → (ntFib C) 0 →L[ℝ] (FS) 0)
        (NB : (parDom ℂ EU) 0 → (FS) 0 →L[ℝ] (ntFib C) 0), P1BvFib G' NA ∧ P1BvFib G' NB ∧
      ∀ u ∈ G', ∀ H : P1BvtBase a p1bxIdD (ηe u.2) p1bxId (p1bxXi a (ηe u.2)),
        (∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
          IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
          repC (F : Form E2 sphTree2.X) w.1 →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bvtNA H F)
            (NA u w).1) ∧
        (∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
          repC (p1bvtNB H ϖ : Form E2 sphTree2.X) (NB u w).1) := by
  obtain ⟨O⟩ := p1bx6_exists_ops C (As := As) δs h0s hmonos (hr a ha0 ha u₀.2 hu₀).2.1.ha u₀.1
  set G : Set ((parDom ℂ EU) 0) := {u | ‖u.2‖ < r} with hGdef
  have hGo : IsOpen G := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  obtain ⟨k1, k2⟩ := hm.2 u₀
  obtain ⟨G', hG'o, hmem, hG'G, NA, NB, hNA, hNB, H⟩ := p1bvt_local C hAs δs h0s hmonos
    (p1bx6Par a) GS h1 hGo hu₀ (hm.1.of_subset (relOpen_of_isOpen hGo).isScDomain (subset_univ _))
    (k2 hu₀).1 (k2 hu₀).2 (fun e => by
      have h : ((m u₀).1 : Fin 1 → ℝ) 0 = 0 := congrFun e 0
      rw [k1] at h; exact one_ne_zero h)
    (Eventually.of_forall (p1bx6Par_smAt (hr a ha0 ha u₀.2 hu₀).2.1.ha)) O
    (hr a ha0 ha u₀.2 hu₀).2.1 (hr a ha0 ha u₀.2 hu₀).2.2
  refine ⟨G', hG'o, hmem, fun u hu => hG'G hu, NA, NB, hNA, hNB, fun u hu Hb => ?_⟩
  obtain ⟨l1, l2⟩ := (hm.2 u).2 (hG'G hu)
  obtain ⟨n1, n2, -⟩ := H u hu _ (ηe u.2) p1bxId rfl rfl rfl haC l1 l2 Hb
  exact ⟨n1, n2⟩

end Loc

end GWMemoir
