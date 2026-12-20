import GWMemoir.P1Prop12
import GWMemoir.P1Prop6

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the field `nodal` at glued points for nodal targets

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points), for the family `P1GData2` (`GWMemoir.P1Glob2T3`): the part
`P1p12NodalGlZ` of the field `nodal` (`GWMemoir.P1Prop12`).

At a glued point `o ∉ V_i` the chart `Ψ_i` has a local chart into the model at a smooth centre
`C` (`P1g10CChartsOne`); near `o` its objects are represented at points `z` of that model with
`‖z − z_o‖ < ρ`, whose maps `v_z = ex(u_C, η_z)` on `sphere3` are uniformly within `K_C ρ` of the
continuous map `v_o` (`p1p12_dist_ex`).  As for the field `ends` (`p1prop_N_near_zero`,
`p1prop_T_near_zero`, `p1prop6_C_near_zero`), an object of a nodal chart near its nodal stratum
has two points of its sphere model, close together after the normalization `M_W⁻¹`, at which
its map takes two prescribed distinct values; the maps `v_z` are equicontinuous up to `2 K_C ρ`
(`p1p12_equi`), so no such object is represented at such a `z`.  For the ghost-bubble charts
the two values are `c₁` (at the image `-e₂` of the stabilization point) and the value at the main
marked point, near `c₀`; this uses `ε_N < d(c₁, c₀)`.

## Main results

* `p1p12_rep_nodes`, **`p1p12_rep_sph`**, `p1p12_rep_marked`: a stable map represented at a
  smooth centre has no nodal pairs; on a marked sphere its map is `v ∘ M_W⁻¹`; its values at
  the marked points;
* `p1p12_dist_ex`, **`p1p12_equi`**: the maps of the model near a point;
* `p1p12_N_read`: the prescribed value `c₁` of a represented object of `N_{s,j}`;
* `P1p12Bub`, **`p1p12_bub_N`**, **`p1p12_bub_T`**, **`p1p12_bub_C`**, `p1p12_bub_sm`: bubbling
  against a ball of the model at any centre;
* **`p1p12_glZ_of_bub`**, **`p1p12_nodalGlZ`**: `P1p12NodalGlZ D` for every family with the
  charts at glued points and `ε_N < d(c₁, c₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Stable maps represented at a smooth centre -/

section Model

variable {C : P1ggCentre} {d : ℝ}

/-- **A stable map represented at a smooth centre has no nodal pairs** (its domain is isomorphic
to `sphere3`). -/
lemma p1p12_rep_nodes {R : ℝ} {α : StableMap omS2 3 3 d} {z : p1ggcO C.W R}
    (hz : p1ggcRep C R α z) : α.dom.nodes = ∅ := by
  obtain ⟨-, φ, -⟩ := hz
  have hn := φ.nodes
  have h0 : sphere3.nodes = ∅ := rfl
  rw [h0] at hn
  exact image_eq_empty.1 hn

/-- **A stable map on a marked sphere represented at a smooth centre**: if `α` has domain the
marked sphere `(S², w)`, `W` the triple `w`, then its map is `v ∘ M_W⁻¹`,
`v = ex(u_C, η)` (the domain isomorphism with `sphere3` is `M_W⁻¹`). -/
theorem p1p12_rep_sph {R : ℝ} {α : StableMap omS2 3 3 d} {w : Fin 3 → S2} {hw : Injective w}
    (hd : α.dom = p1nmSph w hw) {U : S2 → S2} (hu : HEq α.u U) (W : p1Conf3)
    (hW : ∀ i, p1Pt W i = w i) {z : p1ggcO C.W R} (hz : p1ggcRep C R α z)
    {η : Section E2 sphere3} (hc : IsContSection C.u η) (hr : IsRep η (C.blk z)) (y : S2) :
    ncM_localAddition.ex ⟨C.u y, η y⟩ = U (p1Mob W y) := by
  obtain ⟨dom, u, _, _, _, _, _, _⟩ := α
  dsimp only at hd hu
  subst hd
  obtain rfl := eq_of_heq hu
  obtain ⟨-, φ, hφ⟩ := hz
  have e : φ.φ (p1Mob W y) = y :=
    (p1nst_domIso_apply (w := w) _ hW φ _).trans (p1MobInv_p1Mob _ _)
  have h := hφ η hc hr (p1Mob W y)
  rw [e] at h
  exact h

/-- **The values at the marked points** of a stable map represented at a smooth centre. -/
lemma p1p12_rep_marked {R : ℝ} {α : StableMap omS2 3 3 d} {z : p1ggcO C.W R}
    (hz : p1ggcRep C R α z) {η : Section E2 sphere3} (hc : IsContSection C.u η)
    (hr : IsRep η (C.blk z)) (i : Fin 3) :
    α.u (α.dom.marked i) = ncM_localAddition.ex ⟨C.u (pt i), η (pt i)⟩ := by
  obtain ⟨-, φ, hφ⟩ := hz
  have h := hφ η hc hr (α.dom.marked i)
  rw [φ.marked i] at h
  exact h.symm

/-- **The maps of the model near a point**: `d(ex(u_C, η_z)(y), ex(u_C, η₀)(y)) ≤ K_C ‖z − x₀‖`
for the continuous representatives. -/
lemma p1p12_dist_ex {R : ℝ} {x₀ : C.W 0} {η₀ : Section E2 sphere3}
    (hc₀ : IsContSection C.u η₀) (hr₀ : IsRep η₀ x₀.1) {z : p1ggcO C.W R}
    {η : Section E2 sphere3} (hc : IsContSection C.u η) (hr : IsRep η (C.blk z)) (y : S2) :
    dist (ncM_localAddition.ex ⟨C.u y, η y⟩) (ncM_localAddition.ex ⟨C.u y, η₀ y⟩) ≤
      p1g10KC C * ‖z.down.1 - x₀‖ := by
  refine (p1prop_ex_dist _ _ _).trans ?_
  have e1 : η - η₀ = η + (-1 : ℝ) • η₀ := by rw [neg_one_smul, sub_eq_add_neg]
  have e2 : (z.down.1 - x₀).1 = z.down.1.1 + (-1 : ℝ) • x₀.1 := by
    rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  have hrd : IsRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (η - η₀)
      (z.down.1 - x₀).1 := by
    rw [e1, e2]; exact hr.add (hr₀.smul (-1))
  have hcd : IsContSection (X := sphere3) C.u (η - η₀) := by
    rw [e1]; exact hc.add (hc₀.smul (-1))
  have hb := p1g10_incD_le C.hu C.hA hcd hrd y
  have hn : ‖(z.down.1 - x₀).1‖ = ‖z.down.1 - x₀‖ := rfl
  rw [hn] at hb
  have e3 : incD (C.u y) (η y) - incD (C.u y) (η₀ y) = incD (C.u y) ((η - η₀) y) := by
    rw [← map_sub]; rfl
  rw [e3]
  exact hb

/-- **Equicontinuity near a point of the model**: for `g > 0` there are `ρ, δ' > 0` such that
`d(v_z(y), v_z(y')) < g` whenever `‖z − x₀‖ < ρ` and `d(y, y') < δ'`. -/
theorem p1p12_equi (x₀ : C.W 0) {g : ℝ} (hg : 0 < g) :
    ∃ ρ > 0, ∃ δ' > 0, ∀ (R : ℝ) (z : p1ggcO C.W R), ‖z.down.1 - x₀‖ < ρ →
      ∀ η : Section E2 sphere3, IsContSection C.u η → IsRep η (C.blk z) →
        ∀ y y' : S2, dist y y' < δ' →
          dist (ncM_localAddition.ex ⟨C.u y, η y⟩) (ncM_localAddition.ex ⟨C.u y', η y'⟩) < g := by
  obtain ⟨η₀, hc₀, hr₀⟩ := S2Deg.deg_exists_rep C.hu C.hA C.δ C.h0 C.hmono x₀
  have hv₀ := p1g10_continuous_ex C.hu.continuous hc₀
  obtain ⟨δ', hδ', hU⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hv₀) (g / 3) (by positivity)
  have hK := p1g10K_nonneg C.hu C.A C.hA
  set K := p1g10KC C
  refine ⟨g / (3 * (K + 1)), by positivity, δ', hδ', fun R z hz η hc hr y y' hy => ?_⟩
  have hKρ : K * ‖z.down.1 - x₀‖ < g / 3 := by
    have h1 : K * ‖z.down.1 - x₀‖ ≤ K * (g / (3 * (K + 1))) :=
      mul_le_mul_of_nonneg_left hz.le hK
    have h2 : K * (g / (3 * (K + 1))) < g / 3 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have d1 := p1p12_dist_ex hc₀ hr₀ hc hr y
  have d2 := p1p12_dist_ex hc₀ hr₀ hc hr y'
  have d3 := hU hy
  calc _ ≤ dist (ncM_localAddition.ex ⟨C.u y, η y⟩) (ncM_localAddition.ex ⟨C.u y, η₀ y⟩) +
        dist (ncM_localAddition.ex ⟨C.u y, η₀ y⟩) (ncM_localAddition.ex ⟨C.u y', η₀ y'⟩) +
        dist (ncM_localAddition.ex ⟨C.u y', η₀ y'⟩) (ncM_localAddition.ex ⟨C.u y', η y'⟩) :=
        dist_triangle4 _ _ _ _
    _ < g / 3 + g / 3 + g / 3 := by
        rw [dist_comm (ncM_localAddition.ex ⟨C.u y', η₀ y'⟩)]
        have := d3
        linarith
    _ = g := by ring

end Model

/-! ## 2. The ghost-bubble charts -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) {C : P1ggCentre}

/-- **The prescribed value of a represented object of `N_{s,j}` over `a ≠ 0`**: the map `v` of the
model takes the value `c₁` at `M_{W(a)}⁻¹(-e₂)`. -/
theorem p1p12_N_read (s : Fin 3) (j : Fin nN) (x : (p1g2Psi D (.N s j)).O)
    (ha0 : x.down.1.1 ≠ 0) {R : ℝ} {z : p1ggcO C.W R}
    (hz : p1ggcRep C R ((p1g2Psi D (.N s j)).obj x).1 z) {η : Section E2 sphere3}
    (hc : IsContSection C.u η) (hr : IsRep η (C.blk z)) :
    ncM_localAddition.ex ⟨C.u (p1MobInv (p1nstWx s x.down ha0) (-pt 2)),
      η (p1MobInv (p1nstWx s x.down ha0) (-pt 2))⟩ = p1Pt (D.cN s j) 1 := by
  have hd := p1nst_obj_ne (β := stdCutoff) (hβ := isCutoff_stdCutoff) s (D.hRN s j) x.down ha0
  have h := p1p12_rep_sph hd.1 hd.2 (p1nstWx s x.down ha0)
    (p1Pt_p1nstW s ha0 (p1nst_half _ _ _ _ _ _ _ _ _ x.down)) hz hc hr
    (p1MobInv (p1nstWx s x.down ha0) (-pt 2))
  rw [h, p1Mob_p1MobInv]
  exact p1prop_nstU_sig x.down ha0

/-- **Bubbling against a ball of the model at a centre**, for the target chart `Ψ_{i'}`: there
is `ρ > 0` such that every point `q` of `Ψ_{i'}` over the nodal strata has a neighbourhood whose
objects are represented at no point `z` of the model at `C` with `‖z − x₀‖ < ρ`. -/
def P1p12Bub (i' : P1GIdx nN nT nC) (C : P1ggCentre) (x₀ : C.W 0) : Prop :=
  ∃ ρ > 0, ∀ q : (p1g2Psi D i').O, ¬ P1p12Gl D i' q → ∀ᶠ q' in 𝓝 q,
    ∀ (R : ℝ) (z : p1ggcO C.W R), ‖z.down.1 - x₀‖ < ρ →
      ¬ p1ggcRep C R ((p1g2Psi D i').obj q').1 z

/-- **Bubbling at the smooth chart**: vacuous (every point of `Ψ_sm` is glued). -/
theorem p1p12_bub_sm (C : P1ggCentre) (x₀ : C.W 0) : P1p12Bub D .sm C x₀ :=
  ⟨1, one_pos, fun _ hq => absurd trivial hq⟩

/-- **Bubbling at `N_{s,j}`** against a ball of the model at any centre, when
`ε_N < d(c₁, c₀)`: either `v_{x₀}(e_m) ≠ c₁`, and then `M_{W(a)}⁻¹(-e₂) → e_m` contradicts
`v(M_{W(a)}⁻¹(-e₂)) = c₁` for small `|a|`; or `v_{x₀}(e_m) = c₁`, and then the value at the main
marked point, within `ε_N` of `c₀`, is too far from `c₁`. -/
theorem p1p12_bub_N (s : Fin 3) (j : Fin nN)
    (hmid : D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) (C : P1ggCentre)
    (x₀ : C.W 0) : P1p12Bub D (.N s j) C x₀ := by
  obtain ⟨η₀, hc₀, hr₀⟩ := S2Deg.deg_exists_rep C.hu C.hA C.δ C.h0 C.hmono x₀
  have hv₀ := p1g10_continuous_ex C.hu.continuous hc₀
  have hK := p1g10K_nonneg C.hu C.A C.hA
  set K := p1g10KC C
  set m := p1NMain s
  set c₀ := p1Pt (D.cN s j) 0
  set c₁ := p1Pt (D.cN s j) 1
  set v₀ : S2 → S2 := fun y => ncM_localAddition.ex ⟨C.u y, η₀ y⟩ with hv₀def
  have hKb : ∀ {g : ℝ}, 0 < g → ∀ {t : ℝ}, 0 ≤ t → t < g / (K + 1) → K * t < g := by
    intro g hg t ht htg
    have h1 : K * t ≤ K * (g / (K + 1)) := mul_le_mul_of_nonneg_left htg.le hK
    have h2 : K * (g / (K + 1)) < g := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hNc : p1propNc D s j m = c₀ := if_pos rfl
  by_cases hcase : v₀ (pt m) = c₁
  · -- the value at the main marked point
    set gap := dist c₁ c₀ - D.εN
    have hgap : 0 < gap := by simp only [gap]; linarith
    refine ⟨gap / (K + 1), by positivity, fun q _ => Eventually.of_forall
      fun x R z hz hrep => ?_⟩
    obtain ⟨η, hc, hr⟩ := hrep.1
    have hev := p1prop_N_ev D s j x m
    rw [p1p12_rep_marked hrep hc hr m, hNc] at hev
    have hd := p1p12_dist_ex hc₀ hr₀ hc hr (pt m)
    have hKt := hKb hgap (norm_nonneg _) hz
    have hd' : dist (ncM_localAddition.ex ⟨C.u (pt m), η (pt m)⟩) c₁ ≤ K * ‖z.down.1 - x₀‖ := by
      rw [← hcase]; exact hd
    have htri := dist_triangle_left c₁ c₀ (ncM_localAddition.ex ⟨C.u (pt m), η (pt m)⟩)
    have hgd : gap = dist c₁ c₀ - D.εN := rfl
    linarith
  · set g := dist (v₀ (pt m)) c₁
    have hg : 0 < g := dist_pos.2 hcase
    obtain ⟨δ', hδ', hcont⟩ := Metric.continuous_iff.1 hv₀ (pt m) (g / 3) (by positivity)
    obtain ⟨a₀, ha₀, hW⟩ := p1prop_mobInv_W s hδ'
    refine ⟨g / 3 / (K + 1), by positivity, fun q hq => ?_⟩
    have hq0 : q.down.1.1 = 0 := by
      by_contra h
      exact hq h
    have hN : {x : (p1g2Psi D (.N s j)).O | ‖x.down.1.1‖ < a₀} ∈ 𝓝 q :=
      IsOpen.mem_nhds (isOpen_lt (p1prop_continuous_a D s j).norm continuous_const)
        (by change ‖q.down.1.1‖ < a₀; rw [hq0, norm_zero]; exact ha₀)
    filter_upwards [hN] with x hx R z hz hrep
    by_cases ha0 : x.down.1.1 = 0
    · exact (p1nst_isEmpty_zero (β := stdCutoff) (hβ := isCutoff_stdCutoff) s (D.hRN s j)
        x.down ha0 (p1p12_rep_nodes hrep)).false (StableMap.Iso.refl _)
    obtain ⟨η, hc, hr⟩ := hrep.1
    set y := p1MobInv (p1nstWx s x.down ha0) (-pt 2)
    have hy : dist y (pt m) < δ' := hW _ ha0 (p1nst_half _ _ _ _ _ _ _ _ _ x.down) hx
    have e := p1p12_N_read D s j x ha0 hrep hc hr
    have h1 : dist (v₀ y) (v₀ (pt m)) < g / 3 := hcont y hy
    have h2 := p1p12_dist_ex hc₀ hr₀ hc hr y
    rw [e] at h2
    have hKt := hKb (g := g / 3) (by positivity) (norm_nonneg _) hz
    have h3 := dist_triangle (v₀ (pt m)) (v₀ y) c₁
    have h4 : dist (v₀ y) c₁ ≤ K * ‖z.down.1 - x₀‖ := by rw [dist_comm]; exact h2
    have h5 : dist (v₀ (pt m)) (v₀ y) < g / 3 := by rw [dist_comm]; exact h1
    have hgd : g = dist (v₀ (pt m)) c₁ := rfl
    linarith

/-! ## 3. The charts at `D₁₂₃` and the corner charts -/

/-- **Bubbling at `T_j`** against a ball of the model at any centre: near a point over `a = 0`
the points `M_{W_T}⁻¹(e₀)` and `M_{W_T}⁻¹(-e₂)` are close (`p1prop_mobInv_T`), where the map
takes the distinct values `c₀`, `c₁`. -/
theorem p1p12_bub_T (j : Fin nT) (C : P1ggCentre) (x₀ : C.W 0) : P1p12Bub D (.T j) C x₀ := by
  set c := D.cT j
  have hg0 : 0 < dist (p1Pt c 0) (p1Pt c 1) :=
    dist_pos.2 fun e => absurd (p1Pt_injective c e) (by decide)
  obtain ⟨ρ, hρ, δ', hδ', hequi⟩ := p1p12_equi x₀ hg0
  refine ⟨ρ, hρ, fun q hq => ?_⟩
  have hq0 : p1propTa D j q = 0 := by
    by_contra h
    exact hq h
  have hs := p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
    (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
    (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
    (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q
  obtain ⟨η, hη, hW⟩ := p1prop_mobInv_T hs hδ'
  have hN : {q' : (p1g2Psi D (.T j)).O | ‖p1propTa D j q'‖ < η ∧
      ‖p1propTl D j q' - p1propTl D j q‖ < η} ∈ 𝓝 q := by
    refine IsOpen.mem_nhds ((isOpen_lt (p1prop_continuous_Ta D j).norm continuous_const).inter
      (isOpen_lt ((p1prop_continuous_Tl D j).sub continuous_const).norm continuous_const)) ⟨?_, ?_⟩
    · rw [hq0, norm_zero]; exact hη
    · rw [sub_self, norm_zero]; exact hη
  filter_upwards [hN] with q' ⟨hqa, hql⟩ R z hz hrep
  have hs' := p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
    (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
    (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
    (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q'
  by_cases ha0 : p1propTa D j q' = 0
  · exact (p1tst_isEmpty_zero hs' (D.hRT j) (p1tstX q') ha0
      (p1p12_rep_nodes hrep)).false (StableMap.Iso.refl _)
  obtain ⟨ηz, hc, hr⟩ := hrep.1
  have hu := p1p12_rep_sph
    ((p1TripObjF_dom_ne hs' (D.hRT j) (p1tstX q') ha0).trans (p1TripDomSaF_eq_sph _ _ hs'))
    (p1TripObj_ne_dom_u hs' (D.hRT j) (p1tstX q') ha0).2 (p1tstWx hs' (p1tstX q') ha0)
    (p1Pt_p1tstW ha0 (p1to_half (p1tstX q')) hs') hrep hc hr
  have e0 := hu (p1MobInv (p1tstWx hs' (p1tstX q') ha0) (pt 0))
  rw [p1Mob_p1MobInv] at e0
  replace e0 := e0.trans (p1prop_nstU_e0 (p1tstX q') ha0 (p1to_eta_zero D.CT D.hle D.hE _))
  have e1 := hu (p1MobInv (p1tstWx hs' (p1tstX q') ha0) (-pt 2))
  rw [p1Mob_p1MobInv] at e1
  replace e1 := e1.trans (p1prop_nstU_sig (p1tstX q') ha0)
  have hd := hW (p1propTa D j q') (D.κT j + p1propTl D j q') ha0 (p1to_half (p1tstX q')) hs'
    hqa (by simpa using hql)
  have h := hequi R z hz ηz hc hr _ _ hd
  exact lt_irrefl _ (lt_of_eq_of_lt (congrArg₂ dist e0.symm e1.symm) h)

/-- **Bubbling at `C_{s,j}`** against a ball of the model at any centre: near a point over
`a₁ = 0` or `a₂ = 0` the images `M_{W_C}⁻¹(σ₁)`, `M_{W_C}⁻¹(σ₂)` of the two stabilization points
are close (`p1prop6_mobInv_C`), where the map takes the distinct values `κ₀`, `κ₁`. -/
theorem p1p12_bub_C (s : Fin 3) (j : Fin nC) (C : P1ggCentre) (x₀ : C.W 0) :
    P1p12Bub D (.C s j) C x₀ := by
  set c := D.κC s j
  have hg0 : 0 < dist (p1Pt c 0) (p1Pt c 1) :=
    dist_pos.2 fun e => absurd (p1Pt_injective c e) (by decide)
  obtain ⟨ρ, hρ, δ', hδ', hequi⟩ := p1p12_equi x₀ hg0
  refine ⟨ρ, hρ, fun q hq => ?_⟩
  have hq0 : q.down.1.1.1 = 0 ∨ q.down.1.1.2 = 0 := by
    by_contra h
    push Not at h
    exact hq h
  obtain ⟨η, hη, hW⟩ := p1prop6_mobInv_C (p1cdTau s) (p1co_half₂ (p1cuPt q.down)) hq0 hδ'
  have hc' := p1prop6_continuous_Ca D s j
  have hN : {q' : (p1g2Psi D (.C s j)).O | ‖q'.down.1.1.1 - q.down.1.1.1‖ < η ∧
      ‖q'.down.1.1.2 - q.down.1.1.2‖ < η} ∈ 𝓝 q := by
    refine IsOpen.mem_nhds ((isOpen_lt ((continuous_fst.comp hc').sub continuous_const).norm
      continuous_const).inter (isOpen_lt ((continuous_snd.comp hc').sub continuous_const).norm
      continuous_const)) ⟨?_, ?_⟩
    · rw [sub_self, norm_zero]; exact hη
    · rw [sub_self, norm_zero]; exact hη
  filter_upwards [hN] with q' ⟨hq1, hq2⟩ R z hz hrep
  by_cases h0 : q'.down.1.1.1 = 0 ∨ q'.down.1.1.2 = 0
  · exact (p1cst_isEmpty_zero (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q'.down) h0
      (p1p12_rep_nodes hrep)).false (StableMap.Iso.refl _)
  push Not at h0
  obtain ⟨h₁, h₂⟩ := h0
  obtain ⟨ηz, hc, hr⟩ := hrep.1
  have hob := p1cst_obj_ne (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q'.down) h₁ h₂
  have hu := p1p12_rep_sph hob.1 hob.2 (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
    (p1Pt_p1cstWc (p1cdTau s) _ _) hrep hc hr
  have hx : ‖(p1cuPt q'.down).1.2‖ < D.rC s j := (p1cuPt q'.down).2.2.2
  have hIn := (D.hDC s j).2 _ hx
  have hcore := p1CMap11_core D.CC.L (D.κC s j) isCutoff_stdCutoff h₁
    (p1co_half₁ (p1cuPt q'.down)) h₂ (p1co_half₂ (p1cuPt q'.down))
    (ntocEta D.CC (p1cuPt q'.down).1.2)
  obtain ⟨e0', e1', -⟩ := p1cd11_nodeTwo q'.down.1.1.1 q'.down.1.1.2
  have e0 : ncM_localAddition.ex ⟨C.u (p1MobInv (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
      (p1cdW (nodeSa_c q'.down.1.1.1) (nodeSa_c q'.down.1.1.2) 0)), ηz (p1MobInv
      (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
      (p1cdW (nodeSa_c q'.down.1.1.1) (nodeSa_c q'.down.1.1.2) 0))⟩ = p1Pt c 0 := by
    rw [hu]; erw [p1Mob_p1MobInv]
    change p1CMap11 D.CC.L (D.κC s j) stdCutoff q'.down.1.1.1 q'.down.1.1.2
      (ntocEta D.CC (p1cuPt q'.down).1.2) _ = _
    rw [← e0', hcore.1 (pt 0) p1cd_not_disc_pt0]
    change p1Mob (D.κC s j) (p1cgCmp (ntExp ntCentre3 D.CC.L (ntocEta D.CC (p1cuPt q'.down).1.2))
      0 (pt 0)) = _
    rw [(hIn.main (pt 0) (Or.inl rfl) (pt 0)).2 rfl, p1Mob_eval]
  have e1 : ncM_localAddition.ex ⟨C.u (p1MobInv (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
      (p1cdW (nodeSa_c q'.down.1.1.1) (nodeSa_c q'.down.1.1.2) 1)), ηz (p1MobInv
      (p1cstWq (p1cdTau s) (p1cuPt q'.down) h₁ h₂)
      (p1cdW (nodeSa_c q'.down.1.1.1) (nodeSa_c q'.down.1.1.2) 1))⟩ = p1Pt c 1 := by
    rw [hu]; erw [p1Mob_p1MobInv]
    change p1CMap11 D.CC.L (D.κC s j) stdCutoff q'.down.1.1.1 q'.down.1.1.2
      (ntocEta D.CC (p1cuPt q'.down).1.2) _ = _
    rw [← e1', hcore.1 (pt 1) p1cd_not_disc_pt1]
    change p1Mob (D.κC s j) (p1cgCmp (ntExp ntCentre3 D.CC.L (ntocEta D.CC (p1cuPt q'.down).1.2))
      0 (pt 1)) = _
    rw [(hIn.main (pt 1) (Or.inr rfl) (pt 1)).2 rfl, p1Mob_eval]
  have hd := hW q'.down.1.1.1 q'.down.1.1.2 h₁ (p1co_half₁ (p1cuPt q'.down)) h₂
    (p1co_half₂ (p1cuPt q'.down)) hq1 hq2
  have h := hequi R z hz ηz hc hr _ _ hd
  exact lt_irrefl _ (lt_of_eq_of_lt (congrArg₂ dist e0.symm e1.symm) h)

/-! ## 4. The part `P1p12NodalGlZ` of the field `nodal` -/

/-- **The field `nodal` at a glued point for nodal targets, from bubbling**: a glued point
`o ∉ V_i` with a local chart into the model at a centre `C` has a neighbourhood `U` (the
preimage of a ball of radius `ρ` of `P1p12Bub`) with
`T4gClosedOff Ψ_i Ψ_{i'} (V_{i'} ∪ {q glued}) U`. -/
theorem p1p12_glZ_of_bub {i i' : P1GIdx nN nT nC} (H : P1g10CChartsOne D i)
    (hB : ∀ (C : P1ggCentre) (x₀ : C.W 0), P1p12Bub D i' C x₀)
    {o : (p1g2Psi D i).O} (hV : o ∉ p1g2V D i) (hg : P1p12Gl D i o) :
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i' ∪ {q | P1p12Gl D i' q}) U := by
  obtain ⟨C, R, hR, W, τ₀, g₀, hoW, hd, hr⟩ := p1p12_chartAt_of_gl D H hg hV
  obtain ⟨ρ, hρ, hB'⟩ := hB C (τ₀ o).down.1
  have hτc : ContinuousOn τ₀ W := hd.isScSmoothOn.continuousOn
  refine ⟨W ∩ τ₀ ⁻¹' {b | ‖b.down.1 - (τ₀ o).down.1‖ < ρ},
    hτc.isOpen_inter_preimage hd.isOpen_source
      (isOpen_lt (continuous_norm.comp (p1g10_continuous_down.sub continuous_const))
        continuous_const), ⟨hoW, by
          change ‖(τ₀ o).down.1 - (τ₀ o).down.1‖ < ρ
          rw [sub_self, norm_zero]; exact hρ⟩, fun q hq _ => ?_⟩
  have hqg : ¬ P1p12Gl D i' q := fun h => hq (Or.inr h)
  filter_upwards [hB' q hqg] with q' hq' p hp
  exact ⟨fun f => hq' R (τ₀ p) hp.2 (p1ggc_rep_of_iso f.symm (hr p hp.1))⟩

/-- **Bubbling at every chart** against a ball of the model at any centre, when
`ε_N < d(c₁, c₀)` for every ghost-bubble centre. -/
theorem p1p12_bub_all (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) :
    ∀ (i' : P1GIdx nN nT nC) (C : P1ggCentre) (x₀ : C.W 0), P1p12Bub D i' C x₀
  | .sm, C, x₀ => p1p12_bub_sm D C x₀
  | .N s j, C, x₀ => p1p12_bub_N D s j (hmid s j) C x₀
  | .T j, C, x₀ => p1p12_bub_T D j C x₀
  | .C s j, C, x₀ => p1p12_bub_C D s j C x₀

/-- **The part `P1p12NodalGlZ` of the field `nodal`** (glued points, nodal targets) for every
family with the charts at glued points (`P1g10CChartsOne`) and `ε_N < d(c₁, c₀)`. -/
theorem p1p12_nodalGlZ (H : ∀ i, P1g10CChartsOne D i)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) : P1p12NodalGlZ D :=
  fun i i' _ _ hV hg => p1p12_glZ_of_bub D (H i) (p1p12_bub_all D hmid i') hV hg

/-- **The field `nodal` of `P1G2Proper` from its part at the nodal points alone**, for every
family with the charts at glued points and `ε_N < d(c₁, c₀)`. -/
theorem p1p12_nodal_of_nod (H : ∀ i, P1g10CChartsOne D i)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (hN : P1p12NodalNod D) :
    ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
      ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
        T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U :=
  p1p12_nodal_of D H hN (p1p12_nodalGlZ D H hmid)

end Fam

end GWMemoir
