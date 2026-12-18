import GWMemoir.P1Cls8
import GWMemoir.P1CSmTo1
import GWMemoir.P1CornerRegSph

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the holomorphic objects of the corner
charts over `a₁ ≠ 0` of small chart norm, and every chart object of small chart norm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
§2.1 (gluing at every nodal pair) and §3.1 (Definition 3.9, p. 70), for genus `0`, three marked
points, `Q = S² = ℙ¹`, `J = jStd`.  Over `a₁, a₂ ≠ 0` an object of a corner chart (on the chain
`A – B – C`) is a marked sphere with the map `M_κ ∘ G₁₁`,
  `G₁₁ = ⊕_{a₂}(W₂)`,  `W₂ = (⊕_{a₁}(u_A, u_B) ∘ S_{a₁}, u_C)`,
`u = exp_{c.fold}(η)`, `S_{a₁} : χ ↦ c(a₁) χ` the scaling (`p1cgSc`, a holomorphic automorphism
`p1c8ScAut`).  For small `|a₁|`, `|a₂|` and chart norm, `⊕_{a₁}(u_A, u_B)` is close to the
identity (`p1c8_gl_close`), and `G₁₁` is close to `S_{a₁}`: `S_{a₁}` contracts the neck of
the second gluing towards `e₂` (`|c(a₁)| < 1`), so `p1c8_gl_closeF` applies with `F = S_{a₁}`.
Then `G₁₁ ∘ S_{a₁}⁻¹` is a holomorphic map close to the identity, a Möbius map
(`p1cls_mob_near_id`), and the object is in the smooth normal form.

Over `a₁ ≠ 0 = a₂` the object lives on `S² ⊔ S²` with the map `M_κ ∘ (⊕_{a₁}(u_A, u_B) ∘ S_{a₁})`
on the first sphere and `M_κ ∘ u_C` on the second.  The first is Möbius as above, the second is
close to the constant `e₂`, so it misses `-e₂` and is constant (`p1cls_const_of_ne`); with the
domain isomorphism `p1CDom10F τ_m ≅ p1NDom0 (p1NMain m)` (`p1c8Iso10`) the object is in the
ghost-bubble normal form `P1ClsNNF`.

## Main results

* `p1c8ScAut a`: the scaling `S_a` as a holomorphic automorphism of `S²`;
* `p1c8_dbar_comp_aut`: `∂̄(u ∘ Φ) = 0` for `∂̄ u = 0`, `Φ` a holomorphic automorphism;
* **`p1c8_corner_gl_close`**: `d(G₁₁(y), S_{a₁}(y)) < ε` for `0 < |a₁|, |a₂| < r`, `‖x‖ < r`;
* **`p1c8_C11_nf`**: the holomorphic corner objects over `0 < |a₁|, |a₂| < r`, `‖x‖ < r` are in
  the smooth normal form `P1ClsSmNF`;
* `p1c8Iso10`: `p1CDom10F τ_m ≅ p1NDom0 (p1NMain m)`;
* **`p1c8_C10_nf`**: the holomorphic corner objects over `0 < |a₁| < r`, `a₂ = 0`, `‖x‖ < r` are
  in the ghost-bubble normal form `P1ClsNNF (p1NMain m)`;
* **`p1c8_C_nf_all`**: every holomorphic corner object of small chart norm satisfies
  `P1ClsNF ∨ P1ClsDNF`;
* **`p1c8_charts_nf`**: every holomorphic object of small chart norm of the smooth chart, the
  ghost-bubble charts, the charts at `D₁₂₃` and the corner charts satisfies
  `P1ClsNF ∨ P1ClsDNF`, the hypothesis `hnf` of `p1cls_families_nf` at chart level;
* witnesses: `p1c8ScAut_hyps`, `p1c8_corner_gl_close_hyps`, `p1c8_C_nf_all_hyps` (the centre
  `q = 0` of every corner chart), and for `p1c8_charts_nf` the centre witnesses
  `p1cls_sm_chart_hyps`, `p1c8_N_nf_all_hyps`, `p1c8_T_nf_all_hyps`, `p1c8_C_nf_all_hyps`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The scaling and precomposition -/

section Sc

/-- **The scaling `S_a : χ ↦ c(a) χ` as a holomorphic automorphism of `S²`.** -/
def p1c8ScAut (a : ℂ) : HolAutS2 where
  φ := sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)
  ψ := (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm
  smooth_φ := (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).contMDiff
  smooth_ψ := (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm.contMDiff
  left y := (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm_apply_apply y
  right y := (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).apply_symm_apply y
  holo y v := (congrArg (fun L => L v) (sdlJ_scale_holo (nodeSa_c_ne_zero a) y)).symm

lemma p1c8ScAut_φ (a : ℂ) (y : S2) : (p1c8ScAut a).φ y = p1cgSc a y := rfl

/-- **The hypotheses on `S_a` are met**: it keeps `e₂` and `-e₂`. -/
theorem p1c8ScAut_hyps (a : ℂ) : (p1c8ScAut a).φ (pt 2) = pt 2 ∧ (p1c8ScAut a).φ (-pt 2) = -pt 2 :=
  ⟨p1cgSc_pt2 a, p1cgSc_neg a⟩

/-- **Holomorphy is kept by a holomorphic automorphism of the domain**: for `u` differentiable
with `∂̄_{jStd} u = 0` and `Φ` a holomorphic automorphism, `∂̄_{jStd}(u ∘ Φ) = 0`. -/
lemma p1c8_dbar_comp_aut (Φ : HolAutS2) {u : S2 → S2}
    (hu : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y) (h : sphere3.dbar jStd u = 0) :
    sphere3.dbar jStd (u ∘ Φ.φ) = 0 := by
  funext y
  have hMd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y :=
    (Φ.smooth_φ y).mdifferentiableAt (by simp)
  set A : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Φ.φ) y with hA
  set B : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (Φ.φ y) with hB
  set D : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y with hD
  have hT : A = B.comp D := mfderiv_comp y (hu _) hMd
  refine ContinuousLinearMap.ext fun v => ?_
  have hj : D (jStdMap y v) = jStdMap (Φ.φ y) (D v) := (Φ.holo y v).symm
  have h3 : sphere3.dbar jStd u (Φ.φ y) (D v) = 0 := by rw [congrFun h (Φ.φ y)]; rfl
  change (1 / 2 : ℝ) • (A v + jStdMap (u (Φ.φ y)) (A (jStdMap y v))) = 0
  rw [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hj]
  exact h3

/-- **`S_a` contracts the neck towards `e₂`**: for `0 < |a| < 1/2`, a point `y ≠ -e₂` with
`‖φ_{e₂}(y)‖ < t` is sent into `B(e₂, t)`. -/
lemma p1c8_Sc_neck {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {t : ℝ} (y : S2) (hy : y ≠ -pt 2)
    (h : ‖φe y‖ < t) : dist (p1cgSc a y) (pt 2) < t := by
  have hS := p1cgSc_ne a hy
  rw [Subtype.dist_eq, dist_eq_norm]
  refine (nb_norm_sub_le_phi hS).trans_lt (lt_of_le_of_lt ?_ h)
  rw [p1ng_norm_phi hS, p1ng_norm_phi hy, p1cgSc_chi_apply a hy, norm_mul]
  have hc := nodeSa_norm_c_lt ha0 ha
  have hn := norm_nonneg (nodeU_chart y)
  nlinarith

end Sc

/-! ## 2. The glued map of type `11` is close to `S_{a₁}` -/

section Close

variable (C : NTChart chain3 ntCentre3)

/-- **The glued map of type `11` of a small section is close to `S_{a₁}`**: for every `ε > 0`
there is `r > 0` such that for every cut-off `β`, `0 < |a₁|, |a₂| < r` and `x ∈ E_c` with
`‖x‖ < r`, `d(⊕_{a₂}(⊕_{a₁}(exp(η_x))) (y), S_{a₁}(y)) < ε` for all `y`. -/
theorem p1c8_corner_gl_close {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < r → a₂ ≠ 0 →
      ‖a₂‖ < r → ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ y,
        dist (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C x)) β a₁ a₂ y) (p1cgSc a₁ y) < ε := by
  obtain ⟨ε', hε', a₀, ha₀, H⟩ := p1c8_gl_closeF hε
  obtain ⟨ε'', hε'', a₀', ha₀', H1⟩ := p1c8_gl_close hε'
  obtain ⟨r, hr, hcl⟩ := p1c7_corner_close C (lt_min hε' hε'')
  refine ⟨min (min r (1 / 2)) (min a₀ a₀'), lt_min (lt_min hr (by norm_num)) (lt_min ha₀ ha₀'),
    fun {β} hβ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ x hx y => ?_⟩
  have hr₁ : ‖x‖ < r := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hah : ‖a₁‖ < 1 / 2 := ha₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ha₁₀ : ‖a₁‖ < a₀' := ha₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha₂₀ : ‖a₂‖ < a₀ := ha₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set u := ntExp ntCentre3 C.L (ntocEta C x) with hu
  have hcl' : ∀ z, dist (u z) (ntCentre3.fold z) < min ε' ε'' := hcl x hr₁
  have hmain : ∀ z, dist (u (NTSph.comp chain3.k 0 z)) z < min ε' ε'' := fun z => by
    have h1 := hcl' (NTSph.comp chain3.k 0 z)
    rwa [p1c7_fold_main] at h1
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z,
      dist (u (NTSph.comp chain3.k v z)) (pt 2) < min ε' ε'' := fun v hv z => by
    have h1 := hcl' (NTSph.comp chain3.k v z)
    rwa [ntCentre3.fold_ghost (p1cls_notMem_main hv)] at h1
  have hG1 : ∀ z, dist (p1NGl β a₁ (p1cgW1 u) z) z < ε' :=
    H1 hβ a₁ ha0₁ ha₁₀ (p1cgW1 u) (fun z => (hmain z).trans_le (min_le_right _ _))
      (fun z => (hgh 1 (by decide) z).trans_le (min_le_right _ _))
  exact H hβ a₂ ha0₂ ha₂₀ (p1cgSc a₁) (p1cgGl10 u β a₁)
    (fun z hz h => p1c8_Sc_neck ha0₁ hah z hz h) (fun z => hG1 (p1cgSc a₁ z))
    (fun z => (hgh 2 (by decide) z).trans_le (min_le_left _ _)) y

/-- **The hypotheses of `p1c8_corner_gl_close` are met** at `x = 0`, for every `r > 0`. -/
theorem p1c8_corner_gl_close_hyps {r : ℝ} (hr : 0 < r) : ‖(0 : (ntEuSc C) 0)‖ < r := by
  rw [norm_zero]; exact hr

end Close

/-! ## 3. The objects of type `11` -/

section Obj

/-- **The holomorphic objects of a corner chart over `a₁, a₂ ≠ 0` of small chart norm are smooth
Möbius maps**: for every chart `C` on the chain there is `r > 0` such that for every Möbius map
`M_κ`, radius `hR`, cut-off `β`, label `τ` and `q = ((a₁, a₂), x) ∈ p1coO C r'` with
`0 < |a₁|, |a₂| < r` and `‖x‖ < r`, if `p1CObjF hR hβ q τ` is `jStd`-holomorphic then it is in
the smooth normal form `P1ClsSmNF`. -/
theorem p1c8_C11_nf (C : NTChart chain3 ntCentre3) : ∃ r > 0, ∀ {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc)
    (τ : Equiv.Perm (Fin 3)), q.1.1.1 ≠ 0 → q.1.1.2 ≠ 0 → ‖q.1.1.1‖ < r → ‖q.1.1.2‖ < r →
      ‖q.1.2‖ < r → (p1CObjF hR hβ q τ).IsHolomorphic jStd →
        ∃ p, P1ClsSmNF (p1CObjF hR hβ q τ) p := by
  obtain ⟨ε, hε, Hid⟩ := p1cls_mob_near_id
  obtain ⟨r, hr, Hcl⟩ := p1c8_corner_gl_close C hε
  refine ⟨r, hr, fun {κ rc} hR {β} hβ q τ h₁ h₂ ha₁ ha₂ hx hhol => ?_⟩
  have hd := p1cst_obj_ne hR hβ τ q h₁ h₂
  have hcr := p1c8_dbar_of_sph hd.1 hd.2 hhol
  have hη : P1crSmall C (ntocEta C q.1.2) := (hR.adm q.1.2 (p1co_lt q)).small
  set G := p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C q.1.2)) β q.1.1.1 q.1.1.2 with hG
  have hGh : sphere3.dbar jStd G = 0 := (p1nc_dbar_zero_iff sphere3 κ G).1 hcr
  have hGd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y := fun y =>
    (p1cr_loc11 hη hβ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) y).contMDiffAt.mdifferentiableAt
      (by simp)
  set S := p1c8ScAut q.1.1.1 with hS
  set h : S2 → S2 := G ∘ S.ψ with hh
  have hhd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y := fun y =>
    (hGd _).comp y ((S.smooth_ψ y).mdifferentiableAt (by simp))
  have hhh : sphere3.dbar jStd h = 0 := p1c8_dbar_comp_aut S.symm hGd hGh
  have hhc : ∀ y, dist (h y) y < ε := fun y => by
    have e := Hcl hβ q.1.1.1 q.1.1.2 h₁ ha₁ h₂ ha₂ q.1.2 hx (S.ψ y)
    have e2 : p1cgSc q.1.1.1 (S.ψ y) = y := S.right y
    rwa [e2] at e
  obtain ⟨hq, eq⟩ := Hid h hhd hhh hhc
  refine p1c8_smNF_of_aut hd.1 hd.2
    (p1MAutComp S (p1MAutComp (p1MobAut ⟨p1clsTrip h, hq⟩) (p1MobAut κ))) fun y => ?_
  change p1Mob κ (p1Mob ⟨p1clsTrip h, hq⟩ (S.φ y)) = p1Mob κ (G y)
  have e1 := congrFun eq (S.φ y)
  have e2 : h (S.φ y) = G y := by
    change G (S.ψ (S.φ y)) = G y
    rw [S.left]
  rw [← e1, e2]

end Obj

/-! ## 4. The domains of type `10` and the ghost-bubble domains -/

section Dom10

/-- The configuration `(e₁, e₀, e₂)`: its Möbius map swaps `e₀` and `e₁` and keeps `e₂`. -/
def p1c8Swap : p1Conf3 :=
  ⟨(pt 1, pt 0, pt 2), fun h => absurd (pt_injective h) (by decide),
    fun h => absurd (pt_injective h) (by decide), fun h => absurd (pt_injective h) (by decide)⟩

/-- The Möbius map on the second sphere relating the labels of `p1CDom10F τ_m` and
`p1NDom0 (p1NMain m)`: the swap of `e₀, e₁` for `m = 0`, the identity otherwise. -/
def p1c8P (m : Fin 3) : p1Conf3 := if m = 0 then p1c8Swap else p1Std

lemma p1c8P_pt2 (m : Fin 3) : p1Mob (p1c8P m) (pt 2) = pt 2 := by
  rw [p1Mob_eval]; unfold p1c8P; split_ifs <;> rfl

lemma p1c8_mark10 (m : Fin 3) (c : ℂ) (i : Fin 3) :
    Sum.map id (p1Mob (p1c8P m)) (p1cdZ10 c (chain3Lab (p1cdTau m i))) =
      markedTwo (p1NLab (p1NMain m) i) := by
  fin_cases m <;> fin_cases i <;>
    simp [p1cdTau, chain3Lab, p1cdZ10, markedTwo, p1NLab, p1NLabFun, p1NMain, Equiv.swap_apply_def,
      p1c8P, p1Mob_eval, p1c8Swap, p1Std]

/-- **The domain of type `10` with label `τ_m` is the ghost-bubble domain of the stratum
`p1NMain m`**: the identity on the first sphere (the main sphere `A ∪ B` glued at `a₁`), `M_{P_m}`
on the second (the ghost `C`). -/
def p1c8Iso10 (m : Fin 3) {a₁ : ℂ} (h0 : a₁ ≠ 0) (h : ‖a₁‖ < 1 / 2) :
    (p1CDom10F (p1cdTau m) a₁ h0 h).Iso (p1NDom0 (p1NMain m)) where
  φ := Diffeomorph.sumCongr (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) (p1MAutDiffeo (p1MobAut (p1c8P m)))
  holo := by
    rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
          (p1MAutDiffeo (p1MobAut (p1c8P m)))) (Sum.inl x)).comp (jStdMap x) =
        (jStdMap x).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr
          (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) (p1MAutDiffeo (p1MobAut (p1c8P m)))) (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl, p1nn_mfderiv_refl]
      rfl
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
          (p1MAutDiffeo (p1MobAut (p1c8P m)))) (Sum.inr x)).comp (jStdMap x) =
        (jStdMap (p1Mob (p1c8P m) x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr
          (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) (p1MAutDiffeo (p1MobAut (p1c8P m)))) (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr]
      exact ContinuousLinearMap.ext fun v => (p1Mob_holo (p1c8P m) x v).symm
  marked i := p1c8_mark10 m (nodeSa_c a₁) i
  nodes := by
    change Sym2.map (Diffeomorph.sumCongr (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
      (p1MAutDiffeo (p1MobAut (p1c8P m)))) '' {s(Sum.inl (pt 2), Sum.inr (pt 2))} =
        {s(Sum.inl (pt 2), Sum.inr (pt 2))}
    rw [image_singleton, Sym2.map_mk]
    change {s(Sum.inl (pt 2), Sum.inr (p1Mob (p1c8P m) (pt 2)))} = _
    rw [p1c8P_pt2]

@[simp] lemma p1c8Iso10_inl (m : Fin 3) {a₁ : ℂ} (h0 : a₁ ≠ 0) (h : ‖a₁‖ < 1 / 2) (y : S2) :
    (p1c8Iso10 m h0 h).φ (Sum.inl y) = Sum.inl y := rfl

@[simp] lemma p1c8Iso10_inr (m : Fin 3) {a₁ : ℂ} (h0 : a₁ ≠ 0) (h : ‖a₁‖ < 1 / 2) (y : S2) :
    (p1c8Iso10 m h0 h).φ (Sum.inr y) = Sum.inr (p1Mob (p1c8P m) y) := rfl

end Dom10

/-! ## 5. The objects of type `10` -/

section Obj10

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3}

/-- **Type `10`**: a holomorphic map `M_κ ∘ p1cgGl10 (exp_{c.fold}(η))` on `S² ⊔ S²`, `η` small
in the sense of `P1crSmall`, `0 < |a₁| < 1/2`, is differentiable on both spheres, after removing
`M_κ`. -/
theorem p1c8_corner_mdiff10 {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ : ℂ} (ha0 : a₁ ≠ 0)
    (ha : ‖a₁‖ < 1 / 2) {η : Section E2 chain3.X} (hη : P1crSmall C η)
    (hcr : ∀ z, twoSpheres.dbar jStd (p1CMap10 C.L κ β a₁ η) z = 0) :
    (sphere3.dbar jStd (p1cgGl10 (ntExp ntCentre3 C.L η) β a₁ ∘ Sum.inl) = 0 ∧
      ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1cgGl10 (ntExp ntCentre3 C.L η) β a₁ ∘ Sum.inl) y) ∧
      (sphere3.dbar jStd (p1cgGl10 (ntExp ntCentre3 C.L η) β a₁ ∘ Sum.inr) = 0 ∧
      ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1cgGl10 (ntExp ntCentre3 C.L η) β a₁ ∘ Sum.inr) y) := by
  set u := ntExp ntCentre3 C.L η with hu
  have hU : Continuous (p1cgGl10 u β a₁) :=
    p1cg10_continuous hη.continuous hβ hη.read.avoid (p1cg_exp_lt_half ha0 ha)
  have hcrl : sphere3.dbar jStd (p1Mob κ ∘ (p1cgGl10 u β a₁ ∘ Sum.inl)) = 0 := funext fun y =>
    (p1nc_dbar_inl (p1CMap10 C.L κ β a₁ η) y).symm.trans (hcr _)
  have hcrr : sphere3.dbar jStd (p1Mob κ ∘ (p1cgGl10 u β a₁ ∘ Sum.inr)) = 0 := funext fun y =>
    (p1nc_dbar_inr (p1CMap10 C.L κ β a₁ η) y).symm.trans (hcr _)
  have hl := (p1nc_dbar_zero_iff sphere3 κ _).1 hcrl
  have hr := (p1nc_dbar_zero_iff sphere3 κ _).1 hcrr
  refine ⟨⟨hl, p1c7_mdiff_all (hU.comp continuous_inl) hl fun z hz _ => ?_⟩,
    ⟨hr, p1c7_mdiff_all (hU.comp continuous_inr) hr fun z hz _ => ?_⟩⟩
  · exact p1c7_mdiff_of_sobInvHloc S2_target (hU.comp continuous_inl)
      (p1cr_loc_chart (p1cr_loc10 hη hβ ha0 ha hz) (mem_extChartAt_source _))
  · exact p1c7_mdiff_of_sobInvHloc S2_target (hU.comp continuous_inr)
      (p1cr_loc_chart (hη.loc' 2 (p1cr_nn2 hz)) (mem_extChartAt_source _))

/-- **The holomorphic objects of a corner chart over `a₁ ≠ 0`, `a₂ = 0` of small chart norm are
ghost-bubble normal forms**: for every chart `C` on the chain there is `r > 0` such that for every
Möbius map `M_κ`, radius `hR`, cut-off `β`, `m` and `q = ((a₁, 0), x) ∈ p1coO C r'` with
`0 < |a₁| < r` and `‖x‖ < r`, if `p1CObjF hR hβ q τ_m` is `jStd`-holomorphic then it is in the
normal form `P1ClsNNF` of the stratum `p1NMain m`: the main sphere `A ∪ B` carries a Möbius map,
the ghost `C` the constant at the node. -/
theorem p1c8_C10_nf (C : NTChart chain3 ntCentre3) : ∃ r > 0, ∀ {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc) (m : Fin 3),
      q.1.1.1 ≠ 0 → q.1.1.2 = 0 → ‖q.1.1.1‖ < r → ‖q.1.2‖ < r →
      (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
        ∃ c, P1ClsNNF (p1CObjF hR hβ q (p1cdTau m)) (p1NMain m) c := by
  obtain ⟨ε, hε, Hid⟩ := p1cls_mob_near_id
  obtain ⟨ε', hε', a₀, ha₀, H1⟩ := p1c8_gl_close hε
  obtain ⟨r, hr, hcl⟩ := p1c7_corner_close C (lt_min hε' one_pos)
  refine ⟨min (min r (1 / 2)) a₀, lt_min (lt_min hr (by norm_num)) ha₀,
    fun {κ rc} hR {β} hβ q m h₁ h₂ ha₁ hx hhol => ?_⟩
  have hxr : ‖q.1.2‖ < r := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha₀' : ‖q.1.1.1‖ < a₀ := ha₁.trans_le (min_le_right _ _)
  obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau m)) (p1CObj_of_10 hR hβ q h₁ h₂)
    (p1CObj_forget hR hβ q (p1cdTau m))
  have e' : p1CObjF hR hβ q (p1cdTau m) = _ := e
  rw [e'] at hhol ⊢
  have hη : P1crSmall C (ntocEta C q.1.2) := (hR.adm q.1.2 (p1co_lt q)).small
  set u := ntExp ntCentre3 C.L (ntocEta C q.1.2) with hudef
  set a₁ := q.1.1.1 with ha₁def
  obtain ⟨⟨hGh, hGd⟩, ⟨hCh, hCd⟩⟩ :=
    p1c8_corner_mdiff10 (κ := κ) hβ h₁ (p1co_half₁ q) hη (fun z => hhol z)
  -- closeness
  have hcl' : ∀ z, dist (u z) (ntCentre3.fold z) < min ε' 1 := hcl q.1.2 hxr
  have hmain : ∀ z, dist (u (NTSph.comp chain3.k 0 z)) z < min ε' 1 := fun z => by
    have h1 := hcl' (NTSph.comp chain3.k 0 z)
    rwa [p1c7_fold_main] at h1
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z,
      dist (u (NTSph.comp chain3.k v z)) (pt 2) < min ε' 1 := fun v hv z => by
    have h1 := hcl' (NTSph.comp chain3.k v z)
    rwa [ntCentre3.fold_ghost (p1cls_notMem_main hv)] at h1
  -- the main sphere
  set G := p1cgGl10 u β a₁ ∘ Sum.inl with hG
  set S := p1c8ScAut a₁ with hS
  set h : S2 → S2 := G ∘ S.ψ with hh
  have hhd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y := fun y =>
    (hGd _).comp y ((S.smooth_ψ y).mdifferentiableAt (by simp))
  have hhh : sphere3.dbar jStd h = 0 := p1c8_dbar_comp_aut S.symm hGd hGh
  have hhc : ∀ y, dist (h y) y < ε := fun y => by
    have e2 : p1cgSc a₁ (S.ψ y) = y := S.right y
    change dist (p1NGl β a₁ (p1cgW1 u) (p1cgSc a₁ (S.ψ y))) y < ε
    rw [e2]
    exact H1 hβ a₁ h₁ ha₀' (p1cgW1 u) (fun z => (hmain z).trans_le (min_le_left _ _))
      (fun z => (hgh 1 (by decide) z).trans_le (min_le_left _ _)) y
  obtain ⟨hq, eq⟩ := Hid h hhd hhh hhc
  set Ψ := p1MAutComp S (p1MAutComp (p1MobAut ⟨p1clsTrip h, hq⟩) (p1MobAut κ)) with hΨ
  have hΨG : ∀ y, Ψ.φ y = p1Mob κ (G y) := fun y => by
    change p1Mob κ (p1Mob ⟨p1clsTrip h, hq⟩ (S.φ y)) = p1Mob κ (G y)
    have e1 := congrFun eq (S.φ y)
    have e2 : h (S.φ y) = G y := by
      change G (S.ψ (S.φ y)) = G y
      rw [S.left]
    rw [← e1, e2]
  have hinj : Injective Ψ.φ := Function.LeftInverse.injective Ψ.left
  have hne : ∀ {i j : Fin 3}, i ≠ j → Ψ.φ (pt i) ≠ Ψ.φ (pt j) := fun hij e =>
    hij (pt_injective (hinj e))
  let c : p1Conf3 := ⟨(Ψ.φ (pt 0), Ψ.φ (pt 1), Ψ.φ (pt 2)), hne (by decide), hne (by decide),
    hne (by decide)⟩
  have hc : Ψ.φ = p1Mob c := p1Mob_unique c Ψ fun i => by fin_cases i <;> rfl
  -- the ghost sphere
  have hmiss : ∀ z, (p1cgGl10 u β a₁ ∘ Sum.inr) z ≠ -pt 2 := fun z e => by
    have h1 : dist (p1cgGl10 u β a₁ (Sum.inr z)) (pt 2) < 1 :=
      (hgh 2 (by decide) z).trans_le (min_le_right _ _)
    change p1cgGl10 u β a₁ (Sum.inr z) = -pt 2 at e
    rw [e, p1c7_dist_neg] at h1
    norm_num at h1
  have hconst := p1cls_const_of_ne hCd hCh hmiss
  -- the node
  have hm := (p1CObj10F (hR.adm _ (p1co_lt q)) hβ κ (p1cdTau m) h₁ (p1co_half₁ q)).matching
    (Sum.inl (pt 2)) (Sum.inr (pt 2)) (Set.mem_singleton _)
  change p1Mob κ (p1cgGl10 u β a₁ (Sum.inl (pt 2))) =
    p1Mob κ (p1cgGl10 u β a₁ (Sum.inr (pt 2))) at hm
  refine ⟨c, p1c8Iso10 m h₁ (p1co_half₁ q), fun x => ?_⟩
  rcases x with y | y
  · change p1Mob c y = p1Mob κ (G y)
    rw [← hc, hΨG]
  · change p1NCentreU c (Sum.inr (p1Mob (p1c8P m) y)) = p1Mob κ (p1cgGl10 u β a₁ (Sum.inr y))
    rw [p1NCentreU_inr]
    change Ψ.φ (pt 2) = _
    rw [hΨG]
    exact hm.trans (congrArg (p1Mob κ) (hconst (pt 2) y))

end Obj10

/-! ## 6. Every holomorphic chart object of small chart norm is in normal form -/

section All

/-- **Every holomorphic object of a corner chart of small chart norm is in normal form**: for
every chart `C` on the chain and Möbius map `M_κ` there is `r > 0` such that every
`jStd`-holomorphic object `p1CObjF hR hβ q τ_m`, `q = ((a₁, a₂), x)` with `|a₁|, |a₂|, ‖x‖ < r`,
satisfies `P1ClsNF ∨ P1ClsDNF`: over `a₁ = 0` the chain (`a₂ = 0`) or the normal form at `D₁₂₃`
(`a₂ ≠ 0`, through `p1cls_C01_T`), over `a₁ ≠ 0 = a₂` a ghost-bubble normal form
(`p1c8_C10_nf`), over `a₁, a₂ ≠ 0` the smooth one (`p1c8_C11_nf`). -/
theorem p1c8_C_nf_all (C : NTChart chain3 ntCentre3) (κ : p1Conf3) : ∃ r > 0, ∀ {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc) (m : Fin 3),
      ‖q.1.1.1‖ < r → ‖q.1.1.2‖ < r → ‖q.1.2‖ < r →
      (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
        P1ClsNF (p1CObjF hR hβ q (p1cdTau m)) ∨ P1ClsDNF (p1CObjF hR hβ q (p1cdTau m)) := by
  obtain ⟨r₀, hr₀, H0⟩ := p1c7_CObjF_nf C κ
  obtain ⟨r₁, hr₁, H10⟩ := p1c8_C10_nf C
  obtain ⟨r₂, hr₂, H11⟩ := p1c8_C11_nf C
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂),
    fun {rc} hR {β} hβ q m ha₁ ha₂ hx hhol => ?_⟩
  have hx₀ : ‖q.1.2‖ < r₀ := hx.trans_le (min_le_left _ _)
  have hx₁ : ‖q.1.2‖ < r₁ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx₂ : ‖q.1.2‖ < r₂ := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  by_cases h₁ : q.1.1.1 = 0
  · obtain ⟨c', hc'⟩ := H0 hR hβ q m h₁ hx₀ hhol
    rcases hc' with ⟨-, hC⟩ | ⟨h0, ha, hC⟩
    · exact Or.inr (Or.inr ⟨m, c', hC⟩)
    · obtain ⟨l, hl⟩ := p1cls_kap_lam m h0 ha
      exact Or.inr (Or.inl ⟨l, _, hl, c', p1cls_C01_T hl hC⟩)
  · by_cases h₂ : q.1.1.2 = 0
    · obtain ⟨c, hc⟩ := H10 hR hβ q m h₁ h₂
        (ha₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hx₁ hhol
      exact Or.inl (Or.inr ⟨_, c, hc⟩)
    · obtain ⟨p, hp⟩ := H11 hR hβ q (p1cdTau m) h₁ h₂
        (ha₁.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (ha₂.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hx₂ hhol
      exact Or.inl (Or.inl ⟨p, hp⟩)

/-- **The hypotheses of `p1c8_C_nf_all` are met** at the centre `q = 0` of every chart with a
radius, for every `r > 0`. -/
theorem p1c8_C_nf_all_hyps {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (m : Fin 3) {r : ℝ} (hr : 0 < r) :
    ‖(p1coO0 (C := C) hR.pos).1.1.1‖ < r ∧ ‖(p1coO0 (C := C) hR.pos).1.1.2‖ < r ∧
      ‖(p1coO0 (C := C) hR.pos).1.2‖ < r ∧
      (p1CObjF hR hβ (p1coO0 hR.pos) (p1cdTau m)).IsHolomorphic jStd := by
  obtain ⟨h1, h2, h3⟩ := p1c7_CObjF_nf_hyps hR hβ m hr
  refine ⟨by rw [h1, norm_zero]; exact hr, ?_, h2, h3⟩
  change ‖(0 : ℂ)‖ < r
  rw [norm_zero]; exact hr

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- **Every holomorphic chart object of small chart norm is in normal form**: for every centre
`c` of the ghost-bubble charts and of the charts at `D₁₂₃`, every chart `C` on the chain with
Möbius map `M_κ`, there is `r > 0` such that every `jStd`-holomorphic object of
* the smooth chart, `Ψ_sm(p, ξ)` with `‖ξ‖ < r`,
* the ghost-bubble chart of every stratum `s` at `c`, with `|a|, ‖η‖ < r`,
* the chart at `D₁₂₃` at `c` in every chart `λ`, with `|a|, ‖η‖ < r`,
* the corner chart `(C, κ)` with every label `τ_m`, with `|a₁|, |a₂|, ‖x‖ < r`,
satisfies `P1ClsNF ∨ P1ClsDNF`: the hypothesis `hnf` of `p1cls_families_nf` at chart level. -/
theorem p1c8_charts_nf (c : p1Conf3) (C : NTChart chain3 ntCentre3) (κ : p1Conf3) :
    ∃ r > 0,
      (∀ (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
        (d : ℝ), ‖ξ‖ < r → (p1SmStableMap hAs δs h0s hmonos p ξ hξ d).IsHolomorphic jStd →
          P1ClsNF (p1SmStableMap hAs δs h0s hmonos p ξ hξ d) ∨
            P1ClsDNF (p1SmStableMap hAs δs h0s hmonos p ξ hξ d)) ∧
      (∀ (s : Fin 3) {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ}
        {hβ : IsCutoff β} {rc : ℝ} (h : P1NFRad hA δ h0 hmono hD c rc)
        (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc), ‖x.1.1‖ < r → ‖x.1.2‖ < r →
          (p1nfObj s h x).IsHolomorphic jStd →
            P1ClsNF (p1nfObj s h x) ∨ P1ClsDNF (p1nfObj s h x)) ∧
      (∀ {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ}
        {hβ : IsCutoff β} {l κ' : ℂ} (h : P1TripLam l κ') {rc : ℝ}
        (hR : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
          ‖x.1.1‖ < r → ‖x.1.2‖ < r → (p1TripObjF h hR x).IsHolomorphic jStd →
            P1ClsNF (p1TripObjF h hR x) ∨ P1ClsDNF (p1TripObjF h hR x)) ∧
      (∀ {rc : ℝ} (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc)
        (m : Fin 3), ‖q.1.1.1‖ < r → ‖q.1.1.2‖ < r → ‖q.1.2‖ < r →
          (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
            P1ClsNF (p1CObjF hR hβ q (p1cdTau m)) ∨
              P1ClsDNF (p1CObjF hR hβ q (p1cdTau m))) := by
  obtain ⟨r0, hr0, HN0⟩ := p1c8_N_nf_all hA δ h0 hmono hD 0 c
  obtain ⟨r1, hr1, HN1⟩ := p1c8_N_nf_all hA δ h0 hmono hD 1 c
  obtain ⟨r2, hr2, HN2⟩ := p1c8_N_nf_all hA δ h0 hmono hD 2 c
  obtain ⟨rT, hrT, HT⟩ := p1c8_T_nf_all hA δ h0 hmono hD c
  obtain ⟨rC, hrC, HC⟩ := p1c8_C_nf_all C κ
  set rN := min r0 (min r1 r2) with hrN
  have hrN0 : 0 < rN := lt_min hr0 (lt_min hr1 hr2)
  set r := min (p1SecRad As) (min rN (min rT rC)) with hr
  have hr0' : 0 < r := lt_min (p1SecRad_pos As) (lt_min hrN0 (lt_min hrT hrC))
  have hrs : r ≤ p1SecRad As := min_le_left _ _
  have hrN : r ≤ rN := (min_le_right _ _).trans (min_le_left _ _)
  have hrT' : r ≤ rT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrC' : r ≤ rC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, hr0', fun p ξ hξ d hξr hhol => ?_, fun s {hG hσ hδ0 β hβ rc} h x ha hx hhol => ?_,
    fun {hG hσ hδ0 β hβ l κ'} h {rc} hR x ha hx hhol =>
      HT h hR x (ha.trans_le hrT') (hx.trans_le hrT') hhol,
    fun {rc} hR {β} hβ q m ha₁ ha₂ hx hhol =>
      HC hR hβ q m (ha₁.trans_le hrC') (ha₂.trans_le hrC') (hx.trans_le hrC') hhol⟩
  · exact Or.inl (Or.inl ⟨p, (p1cls_sm_chart hAs δs h0s hmonos p ξ hξ (hξr.trans_le hrs) d
      hhol).2⟩)
  · have ha' := ha.trans_le hrN
    have hx' := hx.trans_le hrN
    fin_cases s
    · exact HN0 h x (ha'.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_left _ _)) hhol
    · exact HN1 h x (ha'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        (hx'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hhol
    · exact HN2 h x (ha'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (hx'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hhol

end All

end GWMemoir
