import GWMemoir.P1Hl1
import GWMemoir.P1Inp36
import GWMemoir.P1NP312Inj
import GWMemoir.P1Hf5

/-!
# The splicing projection keeps the glued maps on the two spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49,
pp. 49–50) and §3.1, for the charts at the ghost bubbles: an atlas `A` of the constant map `e₂` on
`S² ⊔ S²` with the standard neck charts, `s₀ = 1`, and the splicing `π_a = p1NProj … a` of
`E_{u₀}`.

The projection changes the node pairs `(c, u⁺, u⁻)` by pairs with glued part `0`, reinserted beyond
a cut `σ` with `σ + 3 ≤ R(a)/2`.

* `p1hl_ins_glue`: a section of the constant map represented by such reinsertions has the glued
  function `⊕_a = 0` on `Z_a`;
* `p1hl_eta_proj`: `η_{π_a v} = η_v + Γ ζ` for a section `ζ` of this kind, which vanishes on the
  discs of the atlas;
* **`p1hl_gl_proj`**: `⊕_a exp_{u₀}(η_{π_a v}) = ⊕_a exp_{u₀}(η_v)` for `0 < |a| < a₁`, if both
  sections have readings at the node (`P1NGluNeck`).

This is the statement of `GWMemoir.P1Inp36` (tree charts) for the splicing `p1NProj`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "st" => Real.smoothTransition

/-! ## 1. Sections of reinsertions -/

section Ins

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The glued function of a section represented by reinsertions of pairs with glued part `0`
vanishes.** -/
theorem p1hl_ins_glue (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {σ : ℝ} (hσ : 0 ≤ σ) (hlen : σ + 3 ≤ glLength a / 2)
    {z : Fin (Module.finrank ℝ E2) → (Neck.scPair δ h0 hmono) 0}
    (hz : ∀ k, (Phi δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0 (z k)).1 = 0)
    {ζ : Section E2 twoSpheres} (hc : Continuous ζ)
    (hr : IsRep (A := A) ζ (∑ k, saIns A δ h0 hmono hσ 0 k (z k))) :
    glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks ζ) = 0 := by
  set R := glLength a
  set ϑ := glTwist a
  have hR2 : 2 ≤ R := two_le_glLength ha0 ha
  set X := glNodeX A
  set Y := glNodeY A
  have hX : A.node X = Sum.inl (pt 2) := glNodeX_spec
  have hY : A.node Y = Sum.inr (pt 2) := glNodeY_spec
  have hholX : A.hol X = nodeChart (Sum.inl (pt 2)) := by rw [hA X, hX]
  have hholY : A.hol Y = nodeChart (Sum.inr (pt 2)) := by rw [hA Y, hY]
  set PX := twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
  set PY := twoSpheres.polar (nodeChart (Sum.inr (pt 2)))
  suffices H : ∀ (k : Fin (Module.finrank ℝ E2)), ∀ s ∈ Icc (0 : ℝ) R, ∀ t : ℝ,
      βa β R s * crd k (ζ (PX (s + 1, t))) +
        (1 - βa β R s) * crd k (ζ (PY (-(s - R) + 1, -(t - ϑ)))) = 0 by
    funext x
    obtain ⟨⟨s, hs⟩, τ⟩ := x
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    have e' : ∀ w, (Module.finBasis ℝ E2).repr w k = crd k w := fun w =>
      (Module.Basis.coord_apply _ _ _).symm
    rw [e', e', saU_glue_coord, H k s hs t]
    exact (map_zero (crd k)).symm
  intro k
  set f : ℝ × ℝ → ℝ := fun x => crd k (ζ (PX (x.1 + 1, x.2))) with hf
  set G : ℝ × ℝ → ℝ := fun x => crd k (ζ (PY (x.1 + 1, x.2))) with hGd
  have hcrd : Continuous (crd k : E2 → ℝ) := (crd k).continuous_of_finiteDimensional
  have hp : Continuous fun x : ℝ × ℝ => (x.1 + 1, x.2) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hfc : Continuous f := hcrd.comp (hc.comp (saU_cont_inl.comp hp))
  have hGc : Continuous G := hcrd.comp (hc.comp (saU_cont_inr.comp hp))
  have hfper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := by
    intro s t n
    simp only [hf, PX, polar_nodeChart_inl, expPolar_add_int]
  have hGper : ∀ s t (n : ℤ), G (s, t + n) = G (s, t) := by
    intro s t n
    simp only [hGd, PY, polar_nodeChart_inr, expPolar_add_int]
  -- the node pair
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = (z k).2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨w, hw⟩ : ∃ u, qN δ h0 hmono 0 u = (z k).2.2 := Submodule.mkQ_surjective _ _
  set e := (z k).1 with he
  have hze : z k = (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 w) :=
    Prod.ext rfl (Prod.ext hu.symm hw.symm)
  have hglue : (Phi δ h0 hmono hβ hR2 ϑ 0 (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 w)).1 = 0 := by
    rw [← hze]; exact hz k
  have hP := sdg_kerP hβ hR2 ϑ hglue (S := R / 2 - 1) le_rfl
  have hN := sdg_kerN hβ hR2 ϑ hglue (S := R / 2 - 1) le_rfl
  have hvan := sdg_ker_van hβ hR2 ϑ hglue
  -- the blocks
  set W := ∑ k, saIns A δ h0 hmono hσ 0 k (z k) with hW
  have hblk : ∀ j, (j = X ∨ j = Y) → W.2 (j, k) = (saIns A δ h0 hmono hσ 0 k (z k)).2 (j, k) := by
    intro j hj
    let π : (blocks A δ h0 hmono) 0 →L[ℝ] (Neck.scCylC δ h0 hmono) 0 :=
      (ContinuousLinearMap.proj (j, k)).comp (ContinuousLinearMap.snd ℝ _ _)
    have h2 : π W = ∑ k', π (saIns A δ h0 hmono hσ 0 k' (z k')) := by rw [hW, map_sum]
    refine h2.trans (Finset.sum_eq_single k (fun k' _ hk' => ?_) fun h =>
      absurd (Finset.mem_univ _) h)
    exact saIns_other δ h0 hmono hσ 0 k' (fun h => hk' h.1.symm) _
  have hbX : W.2 (X, k) = (e, mulHL _ (mult_reinsCut σ (3 + 0)) u - e • saEP δ h0 hmono hσ 0) := by
    rw [hblk X (Or.inl rfl), saIns_x, saLamX_apply, ← hu]; rfl
  have hbY : W.2 (Y, k) =
      (e, mulHL _ (mult_reinsCut σ (3 + 0)) (reflH 0 0 w) - e • saEP δ h0 hmono hσ 0) := by
    rw [hblk Y (Or.inr rfl), saIns_y, saLamY_apply, ← hw]; rfl
  -- the readings on one neck
  have key : ∀ (j : Fin A.nn) (U : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)),
      W.2 (j, k) = (e, mulHL _ (mult_reinsCut σ (3 + 0)) U - e • saEP δ h0 hmono hσ 0) →
      (∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (R / 2 - 1) →
        (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) U : ℝ × ℝ → ℝ) x = -e) →
      ∀ᵐ x ∂cyl, 0 < x.1 → crd k (ζ (twoSpheres.polar (A.hol j) (x.1 + 1, x.2))) =
          (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) U : ℝ × ℝ → ℝ) x + e := by
    intro j U hU hker
    have hcj : crd k (ζ (A.node j)) = e := by
      have e1 : (W.2 (j, k)).1 = crd k (ζ (A.node j)) := (hr.2 j k).1
      rw [← e1, hU]
    have hrep : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (neckWL δ h0 hmono 0 (j, k) W) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st x.1 *
          (crd k (ζ (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2))) - crd k (ζ (A.node j))) :=
      (hr.2 j k).2.trans (Eventually.of_forall fun x => p1np_neckRep_const j k ζ x)
    have hU2 : neckWL δ h0 hmono 0 (j, k) W =
        mulHL _ (mult_reinsCut σ (3 + 0)) U - e • saEP δ h0 hmono hσ 0 := congrArg Prod.snd hU
    rw [hU2] at hrep
    filter_upwards [hrep, p1ij_blk_val hσ (by linarith : σ + 1 ≤ R / 2 - 1) U hker] with x x1 x2 hx
    rw [x2, if_pos hx, hcj, h1 j] at x1
    have hst := Real.smoothTransition.pos_of_pos hx
    have hE : st x.1 * (crd k (ζ (twoSpheres.polar (A.hol j) (x.1 + 1, x.2))) -
        ((valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) U : ℝ × ℝ → ℝ) x + e)) = 0 := by
      linear_combination -x1
    exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hst.ne')
  have hfu : ∀ᵐ x ∂cyl, 0 < x.1 → f x =
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ) x + e := by
    have h := key X u hbX hP
    rw [hholX] at h
    exact h
  have hGw : ∀ᵐ x ∂cyl, 0 < x.1 → G x =
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (reflH 0 0 w) : ℝ × ℝ → ℝ) x + e := by
    have h := key Y (reflH 0 0 w) hbY (by
      filter_upwards [val_reflH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) 0 0 w,
        (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae hN] with x x1 x2 hx
      rw [x1]
      exact x2 ⟨by simp only [rfT]; linarith [hx.2], by simp only [rfT]; linarith [hx.1]⟩)
    rw [hholY] at h
    exact h
  -- the glued equation almost everywhere
  have hF : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 R →
      βa β R x.1 * f x + (1 - βa β R x.1) * G (-(x.1 - R), -(x.2 - ϑ)) = 0 := by
    have hq := (measurePreserving_shT R ϑ).quasiMeasurePreserving
    have hq2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving
    have hGw' : ∀ᵐ x ∂cyl, x.1 < 0 → G (-x.1, -x.2) =
        (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) w : ℝ × ℝ → ℝ) x + e := by
      filter_upwards [hq2.ae hGw, hq2.ae (val_reflH (m := 3 + 0)
        (hδ := Neck.δ_nonneg δ h0 hmono 0) 0 0 w), ae_snd_mem] with x x1 x2 x3 hx
      have e := x1 (by simp only [rfT]; linarith)
      rw [x2, rfT_rfT x3] at e
      rw [← e]
      obtain ⟨n, hn⟩ := rot_int x.2 0
      simp only [rfT, hn, zero_sub, hGper]
    filter_upwards [hvan, hfu, hq.ae hGw'] with x x1 x2 x3 hx
    have e1 := x1 hx
    have e3 := x3 (by simp only [Neck.shT]; linarith [hx.2])
    have e4 : G (-(x.1 - R), -(x.2 - ϑ)) = G (-(Neck.shT R ϑ x).1, -(Neck.shT R ϑ x).2) := by
      obtain ⟨n, hn⟩ := rot_int ϑ x.2
      simp only [Neck.shT, hn]
      have : -(x.2 - ϑ + (n : ℝ)) = -(x.2 - ϑ) + ((-n : ℤ) : ℝ) := by push_cast; ring
      rw [this, hGper]
    rw [e4, e3, x2 hx.1]
    rw [chiZ_one ⟨hx.1.le, hx.2.le⟩] at e1
    linear_combination e1
  have hb : Continuous fun x : ℝ × ℝ => βa β R x.1 := by
    have hs := hβ.smooth.continuous
    exact hs.comp ((continuous_fst.sub continuous_const))
  have hFc : Continuous fun x : ℝ × ℝ =>
      βa β R x.1 * f x + (1 - βa β R x.1) * G (-(x.1 - R), -(x.2 - ϑ)) :=
    (hb.mul hfc).add ((continuous_const.sub hb).mul (hGc.comp
      ((continuous_fst.sub continuous_const).neg.prodMk
        (continuous_snd.sub continuous_const).neg)))
  have hF' := saU_zero_of_ae hFc (fun s t n => by
    have : -(t + (n : ℝ) - ϑ) = -(t - ϑ) + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [this, hfper, hGper]) isOpen_Ioo hF
  intro s hs t
  have hcl : closure (Ioo (0 : ℝ) R) ⊆ {s | βa β R s * f (s, t) +
      (1 - βa β R s) * G (-(s - R), -(t - ϑ)) = 0} :=
    (isClosed_eq (hFc.comp (continuous_id.prodMk continuous_const))
      continuous_const).closure_subset_iff.2 fun s hs => hF' (s, t) hs
  rw [closure_Ioo (by linarith : (0 : ℝ) ≠ R)] at hcl
  exact hcl hs

end Ins

/-! ## 2. The section of `π_a v` -/

section Proj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {β : ℝ → ℝ} (hβ : IsCutoff β)

include hA in
/-- **Off the caps `|χ| ≤ e^{-2π}` of the node the points lie in discs of the atlas.** -/
theorem p1hl_core_disc (h1 : ∀ j, A.s0 j = 1) {x : S22}
    (hx : ¬ nodeSa_disc (Sum.elim id id x)) : ∃ i, x ∈ discSet (A.center i) (A.ε i) := by
  have h2 : nodeSa_disc (pt 2) := p1ij_pt2_disc
  rcases A.cover x with ⟨i, p, hp, e⟩ | ⟨j, e | ⟨p, hp, e⟩⟩
  · refine ⟨i, ?_⟩
    rw [e]
    refine ⟨discPt_mem_source twoSpheres_target _ _ p, ?_⟩
    change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
    rw [extChartAt_discPt twoSpheres_target, placeInv_place _ (A.ε_pos i).ne']
    exact mem_discD_of_core hp
  · exfalso
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [e, h] at hx; exact hx h2
    · rw [e, h] at hx; exact hx h2
  · exfalso
    rw [h1 j] at hp
    rw [hA j] at e
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h, polar_nodeChart_inl] at e
      rw [e] at hx; exact hx (p1ij_ep_disc (by linarith))
    · rw [h, polar_nodeChart_inr] at e
      rw [e] at hx; exact hx (p1ij_ep_disc (by linarith))

/-- **`η_{π_a v} = η_v + Γ ζ`**, where the glued function of `ζ` vanishes and `Γ ζ = 0` off the
caps of the node. -/
theorem p1hl_eta_proj (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < saA1 hG)
    (v : (p1NEuSc hA δ h0 hmono hD) 0) : ∃ ζ : Section E2 twoSpheres,
      glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks ζ) = 0 ∧
      (∀ x : S22, ¬ nodeSa_disc (Sum.elim id id x) → p1NLift ζ x = 0) ∧
      ∀ x, p1NEta hA δ h0 hmono hD (p1NProj hA δ h0 hmono hD hG hσ hβ a v) x =
        p1NEta hA δ h0 hmono hD v x + p1NLift ζ x := by
  have h2 := saA1_half hG h
  set z : Fin (Module.finrank ℝ E2) → (Neck.scPair δ h0 hmono) 0 := fun k =>
    Neck.spl249_proj δ h0 hmono hβ a (p1NPairOp hA δ h0 hmono hD k 0 v) -
      p1NPairOp hA δ h0 hmono hD k 0 v with hzdef
  have hz : ∀ k, (Phi δ h0 hmono hβ (two_le_glLength ha0 h2) (glTwist a) 0 (z k)).1 = 0 := by
    intro k
    rw [hzdef]
    dsimp only
    rw [Neck.spl249_proj_apply, piSc_of_mem hβ ⟨ha0, h2⟩, map_sub]
    exact (Prod.fst_sub _ _).trans (by rw [glue_piLvl, sub_self])
  set W := ∑ k, saIns A δ h0 hmono (saSig_nonneg hG) 0 k (z k) with hW
  have hWm : W ∈ sectionSpace A δ h0 hmono := Submodule.sum_mem _ fun k _ =>
    saIns_mem_sectionSpace (saSig_nonneg hG) k hG (glSigma_spec hG) (saSig_far hG) (saSig_one hG) _
  have hW0 : W.1 = 0 := by
    refine Finset.sum_induction _ (fun w : (blocks A δ h0 hmono) 0 => w.1 = 0) (fun w w' e e' => ?_)
      rfl fun k _ => rfl
    exact (congrArg₂ (· + ·) e e').trans (add_zero _)
  rw [sectionSpace_eq_sectionsSub continuous_const] at hWm
  obtain ⟨ζ, hc, hm, hr⟩ := hWm
  obtain ⟨g1, g2, g3, g4⟩ := p1n_transfer hA δ h0 hmono hc hm hr hW0
  refine ⟨ζ, p1hl_ins_glue hβ hA h1 ha0 h2 (saSig_nonneg hG) (saA1_len hG ha0 h) hz
    (p1n_cont_of_const hc) hr, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := p1hl_core_disc hA h1 hx
    exact g4 i x hi
  · obtain ⟨e1, -, e3, -⟩ := p1NEta_spec hA δ h0 hmono hD v
    have e := p1NEta_eq hA δ h0 hmono hD (x := p1NProj hA δ h0 hmono hD hG hσ hβ a v)
      (e1.add g1) (by rw [p1NProj_val]; exact e3.add g3)
    exact congrFun e x

/-! ## 3. The glued maps -/

omit hA in
include hβ in
/-- **Two sections which differ by a section with glued part `0`, supported in the caps of the
node, have the same glued map.** -/
theorem p1hl_gl_add {a : ℂ} (ha0 : a ≠ 0) (h2 : ‖a‖ < 1 / 2) {η η' : Section E2 twoSpheres}
    {ζ : Section E2 twoSpheres}
    (hζ : glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks ζ) = 0)
    (hoff : ∀ x : S22, ¬ nodeSa_disc (Sum.elim id id x) → p1NLift ζ x = 0)
    (he : ∀ x, η' x = η x + p1NLift ζ x) {d : ℝ} {ζ₁ ζ₂ : twoSpheres.S → E2}
    (hN : P1NGluNeck 1 d η ζ₁) (hN' : P1NGluNeck 1 d η' ζ₂) (y : S2) :
    p1NGl β a (p1NPre p1NLoc η') y = p1NGl β a (p1NPre p1NLoc η) y := by
  have hR4 := four_lt_glLength ha0 h2
  have hdisc : ∀ {y : S2}, nodeSa_disc y → ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < 1 := by
    intro y hd
    rw [p1ng_norm_phi hd.1]
    have h2 : Real.exp (-2 * Real.pi) = Real.exp (-(2 * Real.pi)) := by ring_nf
    linarith [p1np_exp_lt_half, hd.2]
  -- the readings at the node
  have hmain : ∀ y : S2, nodeSa_disc y → ζ₂ (Sum.inl y) = ζ₁ (Sum.inl y) + ζ (Sum.inl y) := by
    intro y hd
    rw [hN'.main y hd.1 (hdisc hd), hN.main y hd.1 (hdisc hd)]
    refine (congrArg _ (he (Sum.inl y : S22))).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) rfl ?_))
    have hs : p1NFold (Sum.inl y : S22) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      p1ng_mem_source hd.1
    exact (p1n_tcc_gam (x := pt 2) (y := (Sum.inl y : S22)) hs hs (ζ (Sum.inl y))).trans
      (tangentCoordChange_self hs)
  have hghost : ∀ y : S2, ζ₂ (Sum.inr y) = ζ₁ (Sum.inr y) + p1NLift ζ (Sum.inr y) := by
    intro y
    rw [hN'.ghost, hN.ghost]
    exact he (Sum.inr y : S22)
  have hlr : ∀ y : S2, p1NLift ζ (Sum.inr y : S22) = ζ (Sum.inr y) := fun y =>
    p1NGam_of_eq rfl _
  have hg : glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks ζ₂) =
      glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks ζ₁) := by
    funext x
    obtain ⟨⟨s, hs⟩, τ⟩ := x
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    have e' : ∀ w, (Module.finBasis ℝ E2).repr w k = crd k w := fun w =>
      (Module.Basis.coord_apply _ _ _).symm
    have e0 := congrArg (crd k) (congrFun hζ (⟨s, hs⟩, (t : S1)))
    have e00 : crd k ((0 : Zcyl (glLength a) → E2) (⟨s, hs⟩, (t : S1))) = 0 := map_zero _
    rw [e00, saU_glue_coord] at e0
    rw [e', e', saU_glue_coord, saU_glue_coord]
    simp only [polar_nodeChart_inl, polar_nodeChart_inr] at e0 ⊢
    rw [hmain _ (p1ij_ep_disc (by linarith [hs.1])), hghost, hlr, map_add, map_add]
    linear_combination e0
  by_cases hd : nodeSa_disc y
  · rw [p1NGl_eq_neck p1NLoc_affine hN' β a hd.1 (hdisc hd),
      p1NGl_eq_neck p1NLoc_affine hN β a hd.1 (hdisc hd)]
    congr 2
    refine p1ij_G_eq hβ ha0 h2 hg hd fun z hz _ => ?_
    rw [hghost, hoff (Sum.inr z) hz, add_zero]
  · have hfar : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) <
        ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ := by
      rcases (nodeSa_not_disc_iff y).1 hd with h' | ⟨hn, hlt⟩
      · exact Or.inl h'
      · refine Or.inr ?_
        rw [p1ng_norm_phi hn]
        have : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        linarith
    rw [p1NGl_of_far hβ a _ hfar, p1NGl_of_far hβ a _ hfar]
    change p1NLoc.ex ⟨_, _⟩ = p1NLoc.ex ⟨_, _⟩
    have e := he (Sum.inl y : S22)
    rw [hoff (Sum.inl y) hd, add_zero] at e
    exact congrArg (fun w => p1NLoc.ex ⟨_, w⟩) e

/-- **The splicing projection keeps the glued map**: `⊕_a exp_{u₀}(π_a v) = ⊕_a exp_{u₀}(v)` for
`0 < |a| < a₁`. -/
theorem p1hl_gl_proj (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < saA1 hG)
    (v : (p1NEuSc hA δ h0 hmono hD) 0) {d : ℝ} {ζ₁ ζ₂ : twoSpheres.S → E2}
    (hN : P1NGluNeck 1 d (p1NEta hA δ h0 hmono hD v) ζ₁)
    (hN' : P1NGluNeck 1 d
      (p1NEta hA δ h0 hmono hD (p1NProj hA δ h0 hmono hD hG hσ hβ a v)) ζ₂) (y : S2) :
    p1NGl β a (p1NPre p1NLoc
        (p1NEta hA δ h0 hmono hD (p1NProj hA δ h0 hmono hD hG hσ hβ a v))) y =
      p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD v)) y := by
  obtain ⟨ζ, hζ, hoff, he⟩ := p1hl_eta_proj (hσ := hσ) hA hβ h1 ha0 h v
  exact p1hl_gl_add hβ ha0 (saA1_half hG h) hζ hoff he hN hN' y

end Proj

end GWMemoir
