import GWMemoir.P1Kv1
import GWMemoir.P1Hk1
import GWMemoir.GwIsoAut
import GWMemoir.NTBundleG6Cut

/-!
# Local additions of the sphere with a smooth fibrewise inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.1.

* `P1kvInvd L`: the maps `exp_q` have an inverse which is smooth in both variables near the
  diagonal; `p1kvLoc_invd`: it holds for the local additions of `P1Kv1`;
* `p1kv_mob_pole`: a Möbius map which fixes `-e₂` is complex affine in the coordinate `χ`;
* `p1kv_psi_pole`: the affine structure of the chart `φ ∘ M_c` depends only on the pole
  `M_c⁻¹(-e₂)`;
* **`p1kv_exists_affMob`**, `p1kv_exists_affMob_one`: for two different points, or one point, there
  is a local addition with smooth inverse which is affine in `φ ∘ M_i - φ(M_i z)`, for arbitrary
  Möbius maps `M_i`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The inverse -/

/-- `L` is defined on all of `TS²` and its fibre maps have an inverse `J`, with values in `ℝ³`,
which is smooth in both variables on a neighbourhood of the diagonal. -/
def P1kvInvd (L : LocalAddition E2 S2) : Prop :=
  L.O = univ ∧ ∃ (J : S2 → S2 → E3) (Ω : Set (S2 × S2)), IsOpen Ω ∧ (∀ q, (q, q) ∈ Ω) ∧
    (∀ (q : S2) (V : E2), J q (L.ex ⟨q, V⟩) = incD q V) ∧
    (∀ q y, (q, y) ∈ Ω → incD q (retrD q (J q y)) = J q y ∧ L.ex ⟨q, retrD q (J q y)⟩ = y) ∧
    ∀ p ∈ Ω, ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => J p.1 p.2) p

section Loc

variable {c : S2 → E3} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ c) (h1 : ∀ x, ‖c x‖ = 1)
  (h2 : ∀ x : S2, 1 + inner ℝ (c x) (x : E3) ≠ 0)

/-- `dσ_c⁻¹(σ_c(w) - σ_c(q))` as a function of `(c, q, w)`. -/
def p1kvV (p : E3 × E3 × E3) : E3 :=
  fderiv ℝ (p1lSinv p.1) (p1lS p.1 p.2.1) (p1lS p.1 p.2.2 - p1lS p.1 p.2.1)

lemma p1kvV_smooth {p₀ : E3 × E3 × E3} (hq : 1 + inner ℝ p₀.1 p₀.2.1 ≠ 0)
    (hw : 1 + inner ℝ p₀.1 p₀.2.2 ≠ 0) : ContDiffAt ℝ ∞ p1kvV p₀ := by
  have hS1 : ContDiffAt ℝ ∞ (fun p : E3 × E3 × E3 => p1lS p.1 p.2.1) p₀ :=
    ContDiffAt.comp (g := fun r : E3 × E3 => p1lS r.1 r.2)
      (f := fun p : E3 × E3 × E3 => (p.1, p.2.1)) p₀ (contDiffAt_p1lS hq)
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))
  have hS2 : ContDiffAt ℝ ∞ (fun p : E3 × E3 × E3 => p1lS p.1 p.2.2) p₀ :=
    ContDiffAt.comp (g := fun r : E3 × E3 => p1lS r.1 r.2)
      (f := fun p : E3 × E3 × E3 => (p.1, p.2.2)) p₀ (contDiffAt_p1lS hw)
      (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd))
  have hD : ContDiffAt ℝ ∞ (fun p : E3 × E3 × E3 =>
      fderiv ℝ (p1lSinv p.1) (p1lS p.1 p.2.1)) p₀ := by
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (p : E3 × E3 × E3) (y : E3) =>
        p1lSinv p.1 y) (p₀, p1lS p₀.1 p₀.2.1) :=
      (contDiff_p1lSinv.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
    exact h1.fderiv hS1 (by simp)
  exact hD.clm_apply (hS2.sub hS1)

include h1 h2 in
lemma p1kvV_tan (q w : S2) :
    inner ℝ (q : E3) (p1kvV (c q, (q : E3), (w : E3))) = 0 ∧
      p1lT (c q) q (p1kvV (c q, (q : E3), (w : E3))) = p1lS (c q) w - p1lS (c q) q := by
  have hc := h1 q
  have hw : inner ℝ (c q) (p1lS (c q) (q : E3)) = 0 := inner_p1lS hc _
  have hu : inner ℝ (c q) (p1lS (c q) (w : E3) - p1lS (c q) (q : E3)) = 0 := by
    rw [inner_sub_right, inner_p1lS hc, inner_p1lS hc, sub_self]
  have hSw : p1lSinv (c q) (p1lS (c q) (q : E3)) = q :=
    p1lSinv_p1lS hc (norm_eq_of_mem_sphere q) (h2 q)
  have k1 := p1mm_inner_Sinv hc hw hu
  have k2 := p1mm_fderiv_S_Sinv hc hw hu
  rw [hSw] at k1 k2
  exact ⟨k1, k2⟩

include hs h1 h2 in
/-- **The local additions `p1kvLoc` have a smooth inverse.** -/
theorem p1kvLoc_invd : P1kvInvd (p1kvLoc hs h1 h2) := by
  have hcc : Continuous c := hs.continuous
  refine ⟨rfl, fun q w => p1kvV (c q, (q : E3), (w : E3)), {p | 1 + inner ℝ (c p.1) (p.2 : E3) ≠ 0},
    ?_, fun q => h2 q, fun q V => ?_, fun q y hy => ?_, fun p hp => ?_⟩
  · exact isOpen_ne_fun (continuous_const.add ((hcc.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))) continuous_const
  · change p1kvV (c q, (q : E3), ((p1kvEx c ⟨q, V⟩ : S2) : E3)) = _
    rw [p1kvEx_coe h1 h2]
    change fderiv ℝ (p1lSinv (c q)) (p1lS (c q) q)
      (p1lS (c q) (p1lG (c q) q (incD q V)) - p1lS (c q) q) = incD q V
    rw [p1lS_p1lG (h1 q) (h2 q), add_sub_cancel_left, fderiv_p1lSinv_p1lT (h1 q) q (h2 q)]
  · obtain ⟨k1, k2⟩ := p1kvV_tan h1 h2 q y
    have e := incD_retrD_of_perp q k1
    refine ⟨e, Subtype.ext ?_⟩
    change ((p1kvEx c ⟨q, _⟩ : S2) : E3) = y
    rw [p1kvEx_coe h1 h2]
    change p1lG (c q) q (incD q _) = y
    rw [e, p1lG, k2, add_sub_cancel]
    exact p1lSinv_p1lS (h1 q) (norm_eq_of_mem_sphere y) hy
  · have k1 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => (p.1 : E3)) p :=
      ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp contMDiff_fst) p
    have k2 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => (p.2 : E3)) p :=
      ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp contMDiff_snd) p
    exact ContMDiffAt.comp (g := p1kvV) (f := fun p : S2 × S2 => (c p.1, (p.1 : E3), (p.2 : E3))) p
      (p1kvV_smooth (p₀ := (c p.1, (p.1 : E3), (p.2 : E3))) (h2 p.1) hp).contMDiffAt
      (((hs.comp contMDiff_fst) p).prodMk_space (k1.prodMk_space k2))

end Loc

/-! ## 2. Möbius maps with the same pole -/

/-- **A Möbius map which fixes `-e₂` is affine in `χ`.** -/
theorem p1kv_mob_pole {c : p1Conf3} (h : p1Mob c (-pt 2) = -pt 2) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ y, y ≠ -pt 2 → nodeU_chart (p1Mob c y) = b + nodeU_chart y * a := by
  set M : S2 → S2 := fun y => gwIso_R (p1Mob c (gwIso_R y)) with hM
  have hMs : ∀ y, MDifferentiableAt 𝐈 𝐈 (p1Mob c) y := fun y =>
    (contMDiff_p1Mob_left c y).mdifferentiableAt (by simp)
  have hRs : ∀ y, MDifferentiableAt 𝐈 𝐈 gwIso_R y := fun y =>
    (gwIso_R.contMDiff y).mdifferentiableAt (by simp)
  have hinj : Injective M := gwIso_R.injective.comp ((p1Mob_injective c).comp gwIso_R.injective)
  have hsm : ContMDiff 𝐈 𝐈 ∞ M :=
    gwIso_R.contMDiff.comp ((contMDiff_p1Mob_left c).comp gwIso_R.contMDiff)
  have hsi : ContMDiff 𝐈 𝐈 ∞ fun y => gwIso_R (p1MobInv c (gwIso_R y)) :=
    gwIso_R.contMDiff.comp ((contMDiff_p1MobInv_left c).comp gwIso_R.contMDiff)
  let ψ : Diffeomorph 𝐈 𝐈 S2 S2 ∞ :=
    { toFun := M
      invFun := fun y => gwIso_R (p1MobInv c (gwIso_R y))
      left_inv := fun y => by simp only [hM, gwIso_R_R, p1MobInv_p1Mob]
      right_inv := fun y => by simp only [hM, gwIso_R_R, p1Mob_p1MobInv]
      contMDiff_toFun := hsm
      contMDiff_invFun := hsi }
  have h2 : ψ (pt 2) = pt 2 := by
    change gwIso_R (p1Mob c (gwIso_R (pt 2))) = pt 2
    rw [gwIso_R_pt2, h, gwIso_R_neg_pt2]
  have hholo : ∀ x, (mfderiv 𝐈 𝐈 ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝐈 𝐈 ψ x) := fun x => by
    have e : (mfderiv 𝐈 𝐈 ψ x : E2 →L[ℝ] E2) = (mfderiv 𝐈 𝐈 gwIso_R (p1Mob c (gwIso_R x))).comp
        ((mfderiv 𝐈 𝐈 (p1Mob c) (gwIso_R x)).comp (mfderiv 𝐈 𝐈 gwIso_R x)) :=
      (mfderiv_comp x (hRs _) ((hMs _).comp x (hRs x))).trans
        (congrArg _ (mfderiv_comp x (hMs _) (hRs x)))
    rw [e]
    refine ContinuousLinearMap.ext fun v => ?_
    have r1 := congrArg (fun T : E2 →L[ℝ] E2 => T v) (gwIso_R_holo x)
    have r2 := (p1MobAut c).holo (gwIso_R x) (mfderiv 𝐈 𝐈 gwIso_R x v)
    have r3 := congrArg (fun T : E2 →L[ℝ] E2 => T (mfderiv 𝐈 𝐈 (p1Mob c) (gwIso_R x)
      (mfderiv 𝐈 𝐈 gwIso_R x v))) (gwIso_R_holo (p1Mob c (gwIso_R x)))
    change (mfderiv 𝐈 𝐈 gwIso_R (p1Mob c (gwIso_R x)) (mfderiv 𝐈 𝐈 (p1Mob c) (gwIso_R x)
      (mfderiv 𝐈 𝐈 gwIso_R x (jStdMap x v))) : E2) = jStdMap (ψ x)
        (mfderiv 𝐈 𝐈 gwIso_R (p1Mob c (gwIso_R x)) (mfderiv 𝐈 𝐈 (p1Mob c) (gwIso_R x)
          (mfderiv 𝐈 𝐈 gwIso_R x v)))
    refine Eq.trans ?_ r3
    refine congrArg (fun w : E2 => (mfderiv 𝐈 𝐈 gwIso_R (p1Mob c (gwIso_R x)) w : E2)) ?_
    refine Eq.trans ?_ r2.symm
    exact congrArg (fun w : E2 => (mfderiv 𝐈 𝐈 (p1Mob c) (gwIso_R x) w : E2)) r1
  obtain ⟨a, b, hab⟩ := chartMap_affine h2 hholo
  have key : ∀ y, y ≠ -pt 2 → nodeU_chart (p1Mob c y) = b + nodeU_chart y * a := fun y hy => by
    have hR : gwIso_R y ≠ pt 2 := fun e => hy (by rw [← gwIso_R_R y, e, gwIso_R_pt2])
    have k := hab (sig (gwIso_R y))
    unfold chartMap at k
    rw [sig.left_inv ((mem_sig_source_iff _).2 hR)] at k
    have k2 : ψ (gwIso_R y) = gwIso_R (p1Mob c y) := by
      change gwIso_R (p1Mob c (gwIso_R (gwIso_R y))) = _
      rw [gwIso_R_R]
    have hR' : gwIso_R (p1Mob c y) ≠ pt 2 := fun e => hy (p1Mob_injective c (by
      rw [h, ← gwIso_R_R (p1Mob c y), e, gwIso_R_pt2]))
    rw [k2, ← gwIso_chi_R hR', ← gwIso_chi_R hR, gwIso_R_R, gwIso_R_R] at k
    exact k
  refine ⟨a, b, fun ha => ?_, key⟩
  have e0 := key (pt 0) (pt_ne_neg 0)
  have e1 := key (pt 2) (pt_ne_neg 2)
  rw [ha, mul_zero, add_zero] at e0 e1
  have hne : ∀ i, p1Mob c (pt i) ≠ -pt 2 := fun i e => pt_ne_neg i
      (p1Mob_injective c (e.trans h.symm))
  have k : p1Mob c (pt 0) = p1Mob c (pt 2) := by
    rw [← nodeSa_chi_symm_chi (hne 0), ← nodeSa_chi_symm_chi (hne 2), e0, e1]
  exact pt0_ne_pt2 (p1Mob_injective c k)

lemma p1kv_src {y : S2} : y ∈ (φ₂).source ↔ y ≠ -pt 2 :=
  ⟨fun h e => by
    rw [extChartAt_source, e] at h
    exact ncM_neg_not_mem_chart (pt 2) h, fun h => p1ng_mem_source h⟩

/-- **Möbius maps with the same pole have affinely equivalent charts.** -/
theorem p1kv_psi_pole {c c' : p1Conf3} (h : p1MobInv c (-pt 2) = p1MobInv c' (-pt 2)) :
    ∃ (R : E2 ≃L[ℝ] E2) (t : E2), ∀ y,
      (p1Mob c y ∈ (φ₂).source ↔ p1Mob c' y ∈ (φ₂).source) ∧
      (p1Mob c' y ∈ (φ₂).source → φ₂ (p1Mob c y) = R (φ₂ (p1Mob c' y)) + t) := by
  set d := p1hdMul c (p1hdInv c') with hd
  have hdy : ∀ y, p1Mob d (p1Mob c' y) = p1Mob c y := fun y => by
    rw [hd, p1Mob_p1hdMul, p1Mob_p1hdInv, p1MobInv_p1Mob]
  have hfix : p1Mob d (-pt 2) = -pt 2 := by
    rw [hd, p1Mob_p1hdMul, p1Mob_p1hdInv, ← h, p1Mob_p1MobInv]
  obtain ⟨a, b, ha, hab⟩ := p1kv_mob_pole hfix
  have hinj : Injective g6L := by
    refine (injective_iff_map_eq_zero g6L).2 fun w hw => ?_
    have h1 : ‖g6g w‖ = 0 := by
      rw [show g6g w = g6L w from rfl, hw, norm_zero]
    rw [norm_g6g] at h1
    exact norm_eq_zero.1 (by linarith)
  have hsurj : ∀ y, y ≠ -pt 2 → φ₂ y = g6L (nodeU_chart y) := fun y hy => by
    change _ = φ₂ (nodeU_chart.symm (nodeU_chart y))
    rw [nodeSa_chi_symm_chi hy]
  have hG : ∀ v : E2, g6L (nodeU_chart ((φ₂).symm v)) = v := fun v => by
    rw [← hsurj _ (p1kv_src.1 ((φ₂).map_target (by rw [S2_target]; trivial)))]
    exact (φ₂).right_inv (by rw [S2_target]; trivial)
  let e : ℂ ≃L[ℝ] E2 := (LinearEquiv.ofBijective (g6L : ℂ →ₗ[ℝ] E2)
    ⟨hinj, fun v => ⟨_, hG v⟩⟩).toContinuousLinearEquiv
  have hmul : Injective ((ContinuousLinearMap.mul ℝ ℂ).flip a) := fun z w hzw =>
    mul_right_cancel₀ ha hzw
  let m : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo
    (((ContinuousLinearMap.mul ℝ ℂ).flip a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) hmul).toContinuousLinearEquiv
  refine ⟨(e.symm.trans m).trans e, g6L b, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rw [p1kv_src, p1kv_src, ← hdy y, not_iff_not]
    exact ⟨fun k => p1Mob_injective d (k.trans hfix.symm), fun k => by rw [k, hfix]⟩
  · have hy' := p1kv_src.1 hy
    have hy2 : p1Mob c y ≠ -pt 2 := fun k => hy' (p1Mob_injective d (by rw [hdy, k, hfix]))
    rw [hsurj _ hy2, ← hdy y, hab _ hy', hsurj _ hy', map_add, add_comm]
    congr 1
    change _ = g6L (m (e.symm (e (nodeU_chart (p1Mob c' y)))))
    rw [e.symm_apply_apply]
    rfl

/-- `P1kjAff` depends only on the source of the chart and its values there. -/
lemma p1kv_aff_congr {L : LocalAddition E2 S2} {ψ ψ' : OpenPartialHomeomorph S2 E2}
    (hs : ψ.source = ψ'.source) (h : ∀ y ∈ ψ.source, ψ y = ψ' y) (ha : P1kjAff L ψ) :
    P1kjAff L ψ' := by
  obtain ⟨r, hr, H⟩ := ha
  refine ⟨r, hr, fun p hp hp' V hV => ?_⟩
  rw [← hs] at hp ⊢
  have e : mfderiv 𝐈 𝐈 ψ p = mfderiv 𝐈 𝐈 ψ' p := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [ψ.open_source.mem_nhds hp] with y hy using h y hy
  have e' : (mfderiv 𝐈 𝐈 ψ p V : E2) = (mfderiv 𝐈 𝐈 ψ' p V : E2) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T V) e
  obtain ⟨k1, k2⟩ := H p hp (by rwa [h p hp]) V (by
    rw [norm_tangentSpace_vectorSpace] at hV ⊢
    exact (congrArg (fun w : E2 => ‖w‖) e').trans_lt hV)
  refine ⟨k1, ?_⟩
  rw [← h _ k1, ← h p hp, k2]
  exact congrArg (fun w : E2 => ψ p + w) e'

/-- The transport of `P1kjAff` to a Möbius map with the same pole. -/
theorem p1kv_aff_pole {L : LocalAddition E2 S2} {c c' : p1Conf3}
    (h : p1MobInv c (-pt 2) = p1MobInv c' (-pt 2)) {z : S2} (hz : p1Mob c z ∈ (φ₂).source)
    (ha : P1kjAff L (p1kvPsi c' (φ₂ (p1Mob c' z)))) : P1kjAff L (p1kvPsi c (φ₂ (p1Mob c z))) := by
  obtain ⟨R, t, H⟩ := p1kv_psi_pole h
  refine p1kv_aff_congr ?_ ?_ (p1kjLin_aff R.symm (p1kvPsi_atlas _ _) ha)
  · rw [p1kjLin_source]
    ext y
    rw [p1kvPsi_mem, p1kvPsi_mem, (H y).1]
  · intro y hy
    rw [p1kjLin_source, p1kvPsi_mem] at hy
    rw [p1kjLin_apply, p1kvPsi_apply, p1kvPsi_apply, (H y).2 hy, (H z).2 ((H z).1.1 hz)]
    change R _ = _
    rw [map_sub]
    abel

/-! ## 3. The local additions -/

/-- For every Möbius map there is a rotation with the same pole. -/
lemma p1kv_exists_rot (c : p1Conf3) :
    ∃ c', P1hdIsRot c' ∧ p1MobInv c (-pt 2) = p1MobInv c' (-pt 2) := by
  obtain ⟨c', h, e⟩ := p1hd_exists_rot (p1MobInv c (-pt 2)) (-pt 2)
  exact ⟨c', h, by have k := p1MobInv_p1Mob c' (p1MobInv c (-pt 2)); rw [e] at k; exact k.symm⟩

/-- **One local addition with a smooth inverse for two points**, for arbitrary Möbius maps. -/
theorem p1kv_exists_affMob {z₁ z₂ : S2} (hz : z₁ ≠ z₂) {c₁ c₂ : p1Conf3}
    (h₁ : p1Mob c₁ z₁ ∈ (φ₂).source) (h₂ : p1Mob c₂ z₂ ∈ (φ₂).source) :
    ∃ L : LocalAddition E2 S2, P1kvInvd L ∧
      (∀ᶠ z in 𝓝 z₁, P1kjAff L (p1kvPsi c₁ (φ₂ (p1Mob c₁ z)))) ∧
      ∀ᶠ z in 𝓝 z₂, P1kjAff L (p1kvPsi c₂ (φ₂ (p1Mob c₂ z))) := by
  obtain ⟨d₁, r₁, e₁⟩ := p1kv_exists_rot c₁
  obtain ⟨d₂, r₂, e₂⟩ := p1kv_exists_rot c₂
  have hsrc : ∀ {c d : p1Conf3} {z : S2}, p1MobInv c (-pt 2) = p1MobInv d (-pt 2) →
      p1Mob c z ∈ (φ₂).source → p1Mob d z ∈ (φ₂).source := fun {c d z} e h => by
    obtain ⟨R, t, H⟩ := p1kv_psi_pole e
    exact (H z).1.1 h
  have hop : ∀ {c : p1Conf3} {z : S2}, p1Mob c z ∈ (φ₂).source →
      ∀ᶠ z' in 𝓝 z, p1Mob c z' ∈ (φ₂).source := fun {c z} h =>
    (contMDiff_p1Mob_left c).continuous.continuousAt.eventually
      ((isOpen_extChartAt_source (I := 𝐈) _).mem_nhds h)
  obtain ⟨L, hL, a1, a2⟩ := p1kv_exists_affRot' hz r₁ r₂ (hsrc e₁ h₁) (hsrc e₂ h₂)
  refine ⟨L, ?_, ?_, ?_⟩
  · obtain ⟨cen, hs, k1, k2, rfl⟩ := hL
    exact p1kvLoc_invd hs k1 k2
  · filter_upwards [a1, hop h₁] with z hz hz' using p1kv_aff_pole e₁ hz' hz
  · filter_upwards [a2, hop h₂] with z hz hz' using p1kv_aff_pole e₂ hz' hz

/-- **One local addition with a smooth inverse for one point.** -/
theorem p1kv_exists_affMob_one {z : S2} {c : p1Conf3} (h : p1Mob c z ∈ (φ₂).source) :
    ∃ L : LocalAddition E2 S2, P1kvInvd L ∧
      ∀ᶠ z' in 𝓝 z, P1kjAff L (p1kvPsi c (φ₂ (p1Mob c z'))) := by
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : S2, z ≠ z₂ := ⟨-z, (ne_neg_of_mem_unit_sphere ℝ z)⟩
  obtain ⟨c₂, -, e⟩ := p1hd_exists_rot z₂ (pt 2)
  obtain ⟨L, hO, hL, -⟩ := p1kv_exists_affMob hz₂ h (c₂ := c₂)
    (by rw [e]; exact mem_extChartAt_source _)
  exact ⟨L, hO, hL⟩

end GWMemoir
