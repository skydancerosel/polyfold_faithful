import GWMemoir.P1NCa5

/-!
# The two spheres near one node, in the coordinate of the glued sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node.

A point near such a map is described by a map `V` on the first sphere, a map `u` on the second
sphere, the parameter `a` of the node and a number `c ≠ 0`: the node is glued in the coordinate
`y′ = y/c` of the first sphere.  For a chart with one node `V = exp(η)` and `c = 1`; for a corner
chart at `a₁ ≠ 0`, `V = ⊕_{a₁}(u_A, u_B)`, `c = c(a₁)` and `a = a₂`.

* `P1ncPair V u c`: the map `(V ∘ S_c) ⊔ u` on the two spheres;
* `P1ncRel`: the relation between two such maps, with the domain maps `D_A`, `D_B`, `D_C`;
* **`p1nc1_rel`**: it follows from the relation below the bands and the relation on the neck;
* `p1nc1_V_S`: `⊕_a(u_A, u_B) ∘ S_{c(a)} = u_B ∘ R` near the node of `B`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The scaling `y ↦ cy` in the coordinate `χ`, and the identity for `c = 0`. -/
def p1nc1Sc (c : ℂ) (y : S2) : S2 := if hc : c = 0 then y else sdlJ_scale c hc y

lemma p1nc1Sc_of {c : ℂ} (hc : c ≠ 0) (y : S2) : p1nc1Sc c y = sdlJ_scale c hc y := dif_neg hc

lemma p1nc1Sc_a (a : ℂ) (y : S2) : p1nc1Sc (nodeSa_c a) y = p1cgSc a y :=
  p1nc1Sc_of (nodeSa_c_ne_zero a) y

lemma p1nc1Sc_chi {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    p1nc1Sc c (nodeU_chart.symm w) = nodeU_chart.symm (c * w) := by
  rw [p1nc1Sc_of hc, sdlJ_scale_chi]

lemma p1nc1Sc_one (y : S2) : p1nc1Sc 1 y = y := by
  by_cases h : y = -pt 2
  · rw [h, p1nc1Sc_of one_ne_zero, nodeTwo_scale_neg]
  · conv_lhs => rw [← nodeSa_chi_symm_chi h]
    rw [p1nc1Sc_chi one_ne_zero, one_mul, nodeSa_chi_symm_chi h]

lemma p1nc1Sc_continuous (c : ℂ) : Continuous (p1nc1Sc c) := by
  by_cases hc : c = 0
  · have : p1nc1Sc c = id := funext fun y => dif_pos hc
    rw [this]; exact continuous_id
  · have : p1nc1Sc c = sdlJ_scale c hc := funext fun y => p1nc1Sc_of hc y
    rw [this]; exact (sdlJ_scale c hc).continuous

lemma p1nc1Sc_pt2 (c : ℂ) : p1nc1Sc c (pt 2) = pt 2 := by
  by_cases hc : c = 0
  · exact dif_pos hc
  · rw [← nodeSa_chi_symm_zero, p1nc1Sc_chi hc, mul_zero]

lemma p1nc1Sc_neg (c : ℂ) : p1nc1Sc c (-pt 2) = -pt 2 := by
  by_cases hc : c = 0
  · exact dif_pos hc
  · rw [p1nc1Sc_of hc, nodeTwo_scale_neg]

lemma p1nc1Sc_surj (c : ℂ) (y : S2) : ∃ y', p1nc1Sc c y' = y := by
  by_cases hc : c = 0
  · exact ⟨y, dif_pos hc⟩
  by_cases h : y = -pt 2
  · exact ⟨-pt 2, by rw [p1nc1Sc_neg, h]⟩
  · refine ⟨nodeU_chart.symm (nodeU_chart y / c), ?_⟩
    rw [p1nc1Sc_chi hc, mul_div_cancel₀ _ hc, nodeSa_chi_symm_chi h]

/-- **The map on the two spheres** in the coordinates of the node. -/
def P1ncPair (V u : S2 → S2) (c : ℂ) : twoSpheres.S → S2 :=
  Sum.elim (fun y => V (p1nc1Sc c y)) u

@[simp] lemma P1ncPair_inl (V u : S2 → S2) (c : ℂ) (y : S2) :
    P1ncPair V u c (Sum.inl y) = V (p1nc1Sc c y) := rfl

@[simp] lemma P1ncPair_inr (V u : S2 → S2) (c : ℂ) (y : S2) :
    P1ncPair V u c (Sum.inr y) = u y := rfl

/-- **The relation of two maps near one node and of their glued maps**, with the domain maps `D_A`,
`D_B` of the first sphere (in the coordinates `y` and `y/c`), `D_C` of the second sphere, and the
change of target `g`. -/
structure P1ncRel (β : ℝ → ℝ) (g DA DB DC : S2 → S2) (a a' c c' : ℂ) (V u V' u' : S2 → S2) :
    Prop where
  zero : a = 0 → (∀ y, V' y = g (V (DA y))) ∧ ∀ y, u' y = g (u (DC y))
  ne : a ≠ 0 → ∀ w, p1NGl β a' (P1ncPair V' u' c') w = g (p1NGl β a (P1ncPair V u c) (DB w))

section Rel

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB δ h0 hmono}

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- **The relation** from the one below the bands and the one on the neck. -/
theorem p1nc1_rel {β : ℝ → ℝ} (hβ : IsCutoff β) {g DA DB DC : S2 → S2} (hg : Continuous g)
    (hDA : Continuous DA) (hDC : Continuous DC) {a a' c c' : ℂ}
    {V u V' u' : S2 → S2} (hV : Continuous V) (hu : Continuous u) (hV' : Continuous V')
    (hu' : Continuous u') (hune : ∀ z, u z ≠ -pt 2) (hune' : ∀ z, u' z ≠ -pt 2)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {X : (p1NEuSc hB δ h0 hmono hDB) 0} {σ b : ℝ} (hσ : 1 ≤ σ)
    (hscale : ∀ y, DA (p1nc1Sc c' y) = p1nc1Sc c (DB y))
    (hxV : ∀ y, 399 / 400 ≤ p1nsHt y →
      p1NPre p1NLoc (ηA x) (Sum.inl y) = V (p1nc1Sc c y))
    (hxu : ∀ y, p1NPre p1NLoc (ηA x) (Sum.inr y) = u y)
    (hXV : ∀ y, 399 / 400 ≤ p1nsHt y →
      p1NPre p1NLoc (ηB X) (Sum.inl y) = V' (p1nc1Sc c' y))
    (hXu : ∀ y, p1NPre p1NLoc (ηB X) (Sum.inr y) = u' y)
    (hDBh : ∀ y, p1nsHt (p1ng1Pt σ 0) < p1nsHt y → 399 / 400 ≤ p1nsHt (DB y))
    (hlowA : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      V' (p1nc1Sc c' y) = g (V (DA (p1nc1Sc c' y))))
    (hlowC : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → u' y = g (u (DC y)))
    (hside : a = 0 → P1mxSidesC g DB DC (ηA x) (ηB X) σ)
    (hglue : a ≠ 0 → ∀ s ∈ Ioo σ (glLength a' - σ), ∀ t,
      p1NGl β a' (p1NPre p1NLoc (ηB X)) (p1ng1Pt s t) =
        g (p1NGl β a (p1NPre p1NLoc (ηA x)) (DB (p1ng1Pt s t))))
    (hbB : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (DB y) < p1nsHt (p1ng1Pt b 0))
    (hbC : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (DC y) < p1nsHt (p1ng1Pt b 0))
    (hlen : a ≠ 0 → a' ≠ 0 ∧ b + 1 ≤ glLength a / 2 ∧ σ + 2 ≤ glLength a' / 2)
    (hconj : a ≠ 0 → ∀ z, DB (p1ng1Inv (nodeSa_c a') z) = p1ng1Inv (nodeSa_c a) (DC z)) :
    P1ncRel β g DA DB DC a a' c c' V u V' u' := by
  have hhigh : ∀ {y : S2}, y ≠ pt 2 → y ≠ -pt 2 → ¬ p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      ∃ s t, σ < s ∧ y = p1ng1Pt s t := fun {y} h h' hy => by
    obtain ⟨s, t, rfl⟩ := p1cc_exists_pt h h'
    refine ⟨s, t, ?_, rfl⟩
    by_contra hs
    exact hy ((p1ng1_ht_pt_lt t 0).2 (by linarith [not_lt.1 hs] : s < σ + 1))
  have hpt : ∀ {s t : ℝ}, σ < s → 399 / 400 ≤ p1nsHt (p1ng1Pt s t) := fun h =>
    p1cc_ht_pt (by linarith) _
  have hptB : ∀ {s t : ℝ}, σ < s → 399 / 400 ≤ p1nsHt (DB (p1ng1Pt s t)) := fun h =>
    hDBh _ ((p1ng1_ht_pt_lt 0 _).2 h)
  refine ⟨fun ha => ⟨fun y => ?_, fun y => ?_⟩, fun ha w => ?_⟩
  · obtain ⟨y', rfl⟩ := p1nc1Sc_surj c' y
    refine p1cc_eq_of_pt (f := fun y => V' (p1nc1Sc c' y))
      (h := fun y => g (V (DA (p1nc1Sc c' y)))) (hV'.comp (p1nc1Sc_continuous _))
      (hg.comp (hV.comp (hDA.comp (p1nc1Sc_continuous _)))) (fun y h h' => ?_) y'
    by_cases hy : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
    · exact hlowA y hy
    · obtain ⟨s, t, hs, rfl⟩ := hhigh h h' hy
      rw [← hXV _ (hpt hs), (hside ha s hs t).1, hxV _ (hptB hs), hscale]
  · refine p1cc_eq_of_pt hu' (hg.comp (hu.comp hDC)) (fun y h h' => ?_) y
    by_cases hy : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
    · exact hlowC y hy
    · obtain ⟨s, t, hs, rfl⟩ := hhigh h h' hy
      rw [← hXu, (hside ha s hs t).2, hxu]
      rfl
  · obtain ⟨h0', hb, hb'⟩ := hlen ha
    have hlt : p1nsHt (p1ng1Pt (σ + 1 / 2) 0) < p1nsHt (p1ng1Pt (σ + 1) 0) :=
      (p1ng1_ht_pt_lt 0 0).2 (by linarith)
    refine p1cc_gl_rel hβ h0' (b := b) (b₁ := σ + 1 / 2) (σ := σ) hb (by linarith) (by linarith)
      (C := DC) (fun y hy => hbB y (hy.trans hlt)) (fun y hy => hbC y (hy.trans hlt)) (hconj ha)
      (G₁ := univ) (G := univ) (fun y _ hy => ?_) (fun z _ hz => hlowC z (hz.trans hlt)) hune
      hune' (fun s hs t => ?_) w (fun _ => mem_univ _) (fun _ _ _ => mem_univ _)
    · change V' (p1nc1Sc c' y) = g (V (p1nc1Sc c (DB y)))
      rw [hlowA y (hy.trans hlt), hscale]
    · have e1 : p1NGl β a' (P1ncPair V' u' c') (p1ng1Pt s t) =
          p1NGl β a' (p1NPre p1NLoc (ηB X)) (p1ng1Pt s t) :=
        p1cc_gl_congr β _ (hXV _ (hpt hs.1)).symm (hXu _).symm
      rw [e1, hglue ha s hs t]
      exact congrArg g (p1cc_gl_congr β _ (hxV _ (hptB hs.1)) (hxu _))

end Rel

/-! ## 2. The corner charts -/

section Corner

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- **The map on the glued sphere `A # B`** of a corner chart. -/
def p1nc1V (a₁ : ℂ) (ξ : (ntEuSc C) 0) : S2 → S2 := p1NGl stdCutoff a₁ (p1cgW1 (p1ccUx ξ))

/-- The map on the third sphere of a corner chart. -/
def p1nc1U (ξ : (ntEuSc C) 0) (y : S2) : S2 := p1ccUx ξ (NTSph.comp chain3.k 2 y)

/-- **Near the second node of `B`** the glued map is `u_B`. -/
theorem p1nc1_V_S {a : ℂ} (ha : a ∈ t4kΛ) (ξ : (ntEuSc C) 0) {y : S2}
    (hy : 399 / 400 ≤ p1nsHt y) :
    p1nc1V a ξ (p1nc1Sc (nodeSa_c a) y) = p1ccUx ξ (NTSph.comp chain3.k 1 (gwIso_R y)) := by
  have e : p1nc1Sc (nodeSa_c a) y = p1ng1Inv (nodeSa_c a) (gwIso_R y) := by
    rw [p1cc_inv_eq, gwIso_R_R, p1nc1Sc_a]
  rw [e]
  refine p1cc_gl_ghost isCutoff_stdCutoff _ (b := 0) ?_ ?_ (p1cc_Ux_ne ξ (by decide) _)
  · linarith [Neck.four_lt_glLength ha.1 ha.2]
  · rw [p1nsHt_R]
    have := p1cc_ht_pt le_rfl 0
    linarith

include hσ in
lemma p1nc1_U_continuous (ξ : (ntEuSc C) 0) : Continuous (p1nc1U ξ) := p1cc_Ux_cont hσ ξ 2

lemma p1nc1_U_ne (ξ : (ntEuSc C) 0) (y : S2) : p1nc1U ξ y ≠ -pt 2 := p1cc_Ux_ne ξ (by decide) y

/-- **The glued map of type `10`** of a corner chart is the map on the two spheres. -/
lemma p1nc1_pair_eq (ξ : (ntEuSc C) 0) (a₁ : ℂ) :
    P1ncPair (p1nc1V a₁ ξ) (p1nc1U ξ) (nodeSa_c a₁) = p1cgGl10 (p1ccUx ξ) stdCutoff a₁ := by
  have e1 : (fun y => p1nc1V a₁ ξ (p1nc1Sc (nodeSa_c a₁) y)) =
      fun y => p1NGl stdCutoff a₁ (p1cgW1 (p1ccUx ξ)) (p1cgSc a₁ y) :=
    funext fun y => congrArg (p1nc1V a₁ ξ) (p1nc1Sc_a a₁ y)
  have e2 : p1nc1U ξ = p1cgCmp (p1ccUx ξ) 2 := rfl
  rw [P1ncPair, p1cgGl10, e1, e2]

include hσ h1 in
/-- The glued map is continuous. -/
lemma p1nc1_V_continuous {a : ℂ} (ha : a ∈ t4kΛ) (ξ : (ntEuSc C) 0) :
    Continuous (p1nc1V a ξ) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = pt 2
  · subst hy
    have hS : ∀ y, p1nc1Sc (nodeSa_c a) y = p1tsS a y := fun y => by
      rw [p1nc1Sc_a]; exact p1cgSc_eq_S ha y
    have e : p1nc1V a ξ = (fun y => p1nc1V a ξ (p1nc1Sc (nodeSa_c a) y)) ∘ (p1tsS a).symm := by
      funext y
      change _ = p1nc1V a ξ (p1nc1Sc (nodeSa_c a) ((p1tsS a).symm y))
      rw [hS, (p1tsS a).apply_symm_apply]
    have h2 : (p1tsS a).symm (pt 2) = pt 2 := by
      have h := (p1tsS a).symm_apply_apply (pt 2)
      rwa [← hS, p1nc1Sc_pt2] at h
    rw [e]
    refine ContinuousAt.comp ?_ (p1tsS a).symm.continuous.continuousAt
    rw [h2]
    have hc : Continuous fun y => p1ccUx ξ (NTSph.comp chain3.k 1 (gwIso_R y)) :=
      (p1cc_Ux_cont hσ ξ 1).comp gwIso_R.continuous
    refine hc.continuousAt.congr ?_
    filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
      (lt_mem_nhds (a := 399 / 400) (by rw [p1nsHt_pt2]; norm_num))] with y hy
    exact (p1nc1_V_S ha ξ (le_of_lt hy)).symm
  · obtain ⟨H, hH, hH1⟩ := exists_between (p1ng1_ht_lt_one hy)
    obtain ⟨B, -, haB, -, G, -, hG⟩ := p1nc1_exists_glue C hσ h1 hH1 ha
    have hc : Continuous fun y : S2 => p1NPre p1NLoc (p1ccEt2 C (G (a, ξ))) (Sum.inl y) :=
      (p1ng1_continuous_pre (p1NEta_spec _ _ _ _ (p1ccD2 C) _).1).comp continuous_inl
    refine hc.continuousAt.congr ?_
    filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually (gt_mem_nhds hH)] with y hy
    exact (hG (a, ξ) haB).1 y (le_of_lt hy)

end Corner

end GWMemoir
