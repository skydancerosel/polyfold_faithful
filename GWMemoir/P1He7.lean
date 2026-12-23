import GWMemoir.P1He6
import GWMemoir.P1NCa11

/-!
# Maps near one node given below every height, for a target map depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node, one of the
charts having its centre at a map with two nodes.

The statements of `GWMemoir.P1NCa5`, `P1NCa6` with target maps depending on the parameter and on the
point:

* **`P1heNcRel`**: the relation of two maps near one node and of their glued maps; the change of the
  target is `G_A(y)` on the first and `G_C(y)` on the second sphere;
* **`p1he_ncrel`**: the relation from the one below the bands and the one on the neck;
* **`p1he_ncfar`**: the new section on the first sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist stdCutoff isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The relation -/

/-- **The relation of two maps near one node and of their glued maps**, with the domain maps `D_A`,
`D_B` of the first sphere (in the coordinates `y` and `y/c`), `D_C` of the second sphere, and the
changes of target `G_A(y)`, `G_C(y)` on the two spheres.  On the glued sphere the change of target
is the one of the first sphere where the weight of the first sphere is `1`, and the one of the
second sphere, at the partner point, elsewhere. -/
structure P1heNcRel (β : ℝ → ℝ) (GA GC : S2 → S2 → S2) (DA DB DC : S2 → S2) (a a' c c' : ℂ)
    (V u V' u' : S2 → S2) : Prop where
  zero : a = 0 → (∀ y, V' y = GA y (V (DA y))) ∧ ∀ y, u' y = GC y (u (DC y))
  ne_main : a ≠ 0 → ∀ w, (w = -pt 2 ∨ nodeSec_b β (glLength a') (nodeU_chart w) = 1) →
    p1NGl β a' (P1ncPair V' u' c') w = GA (p1nc1Sc c' w) (p1NGl β a (P1ncPair V u c) (DB w))
  ne_ghost : a ≠ 0 → ∀ w, ¬ (w = -pt 2 ∨ nodeSec_b β (glLength a') (nodeU_chart w) = 1) →
    p1NGl β a' (P1ncPair V' u' c') w =
      GC (p1ng1Inv (nodeSa_c a') w) (p1NGl β a (P1ncPair V u c) (DB w))

/-- For one map `g` the relation is `GWMemoir.P1ncRel`. -/
theorem p1he_ncRel_const {β : ℝ → ℝ} {g DA DB DC : S2 → S2} {a a' c c' : ℂ}
    {V u V' u' : S2 → S2} :
    P1heNcRel β (fun _ => g) (fun _ => g) DA DB DC a a' c c' V u V' u' ↔
      P1ncRel β g DA DB DC a a' c c' V u V' u' :=
  ⟨fun h => ⟨h.zero, fun ha w => by
    by_cases hw : w = -pt 2 ∨ nodeSec_b β (glLength a') (nodeU_chart w) = 1
    · exact h.ne_main ha w hw
    · exact h.ne_ghost ha w hw⟩,
    fun h => ⟨h.zero, fun ha w _ => h.ne ha w, fun ha w _ => h.ne ha w⟩⟩

section Rel

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB δ h0 hmono}

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- **The relation** from the one below the bands and the one on the neck, where the target maps are
one map `g`. -/
theorem p1he_ncrel {β : ℝ → ℝ} (hβ : IsCutoff β) {g DA DB DC : S2 → S2} {GA GC : S2 → S2 → S2}
    (hGA : Continuous fun q : S2 × S2 => GA q.1 q.2)
    (hGC : Continuous fun q : S2 × S2 => GC q.1 q.2)
    (hDA : Continuous DA) (hDC : Continuous DC) {a a' c c' : ℂ}
    {V u V' u' : S2 → S2} (hV : Continuous V) (hu : Continuous u) (hV' : Continuous V')
    (hu' : Continuous u') (hune : ∀ z, u z ≠ -pt 2) (hune' : ∀ z, u' z ≠ -pt 2)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {X : (p1NEuSc hB δ h0 hmono hDB) 0} {σ b : ℝ} (hσ : 1 ≤ σ)
    (hgA : ∀ s t, σ < s → ∀ v, GA (p1nc1Sc c' (p1ng1Pt s t)) v = g v)
    (hgC : ∀ s t, σ < s → ∀ v, GC (p1ng1Pt s t) v = g v)
    (hscale : ∀ y, DA (p1nc1Sc c' y) = p1nc1Sc c (DB y))
    (hxV : ∀ y, 399 / 400 ≤ p1nsHt y →
      p1NPre p1NLoc (ηA x) (Sum.inl y) = V (p1nc1Sc c y))
    (hxu : ∀ y, p1NPre p1NLoc (ηA x) (Sum.inr y) = u y)
    (hXV : ∀ y, 399 / 400 ≤ p1nsHt y →
      p1NPre p1NLoc (ηB X) (Sum.inl y) = V' (p1nc1Sc c' y))
    (hXu : ∀ y, p1NPre p1NLoc (ηB X) (Sum.inr y) = u' y)
    (hDBh : ∀ y, p1nsHt (p1ng1Pt σ 0) < p1nsHt y → 399 / 400 ≤ p1nsHt (DB y))
    (hlowA : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      V' (p1nc1Sc c' y) = GA (p1nc1Sc c' y) (V (DA (p1nc1Sc c' y))))
    (hlowC : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → u' y = GC y (u (DC y)))
    (hside : a = 0 → P1mxSidesC g DB DC (ηA x) (ηB X) σ)
    (hglue : a ≠ 0 → ∀ s ∈ Ioo σ (glLength a' - σ), ∀ t,
      p1NGl β a' (p1NPre p1NLoc (ηB X)) (p1ng1Pt s t) =
        g (p1NGl β a (p1NPre p1NLoc (ηA x)) (DB (p1ng1Pt s t))))
    (hbB : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (DB y) < p1nsHt (p1ng1Pt b 0))
    (hbC : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (DC y) < p1nsHt (p1ng1Pt b 0))
    (hlen : a ≠ 0 → a' ≠ 0 ∧ b + 1 ≤ glLength a / 2 ∧ σ + 2 ≤ glLength a' / 2)
    (hconj : a ≠ 0 → ∀ z, DB (p1ng1Inv (nodeSa_c a') z) = p1ng1Inv (nodeSa_c a) (DC z)) :
    P1heNcRel β GA GC DA DB DC a a' c c' V u V' u' := by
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
  -- the glued maps on the neck and at the two ends
  have hK : a ≠ 0 → ∀ s ∈ Ioo σ (glLength a' - σ), ∀ t, p1NGl β a' (P1ncPair V' u' c')
      (p1ng1Pt s t) = g (p1NGl β a (P1ncPair V u c) (DB (p1ng1Pt s t))) := fun ha s hs t => by
    have e1 : p1NGl β a' (P1ncPair V' u' c') (p1ng1Pt s t) =
        p1NGl β a' (p1NPre p1NLoc (ηB X)) (p1ng1Pt s t) :=
      p1cc_gl_congr β _ (hXV _ (hpt hs.1)).symm (hXu _).symm
    rw [e1, hglue ha s hs t]
    exact congrArg g (p1cc_gl_congr β _ (hxV _ (hptB hs.1)) (hxu _))
  have hL : a ≠ 0 → ∀ w, p1nsHt w < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NGl β a' (P1ncPair V' u' c') w =
        GA (p1nc1Sc c' w) (p1NGl β a (P1ncPair V u c) (DB w)) := fun ha w hw => by
    obtain ⟨h0', hb, hb'⟩ := hlen ha
    rw [p1ng1_gl_low hβ _ (b := σ + 1) (by linarith) hw, p1ng1_gl_low hβ _ hb (hbB _ hw)]
    change V' (p1nc1Sc c' w) = GA _ (V (p1nc1Sc c (DB w)))
    rw [hlowA w hw, hscale]
  have hR : a ≠ 0 → ∀ z, p1nsHt z < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NGl β a' (P1ncPair V' u' c') (p1ng1Inv (nodeSa_c a') z) =
        GC z (p1NGl β a (P1ncPair V u c) (DB (p1ng1Inv (nodeSa_c a') z))) := fun ha z hz => by
    obtain ⟨h0', hb, hb'⟩ := hlen ha
    rw [p1cc_gl_ghost hβ _ (b := σ + 1) (by linarith) hz (hune' z), hconj ha,
      p1cc_gl_ghost hβ _ hb (hbC z hz) (hune _)]
    exact hlowC z hz
  refine ⟨fun ha => ⟨fun y => ?_, fun y => ?_⟩, fun ha w hw => ?_, fun ha w hw => ?_⟩
  · obtain ⟨y', rfl⟩ := p1nc1Sc_surj c' y
    refine p1cc_eq_of_pt (f := fun y => V' (p1nc1Sc c' y))
      (h := fun y => GA (p1nc1Sc c' y) (V (DA (p1nc1Sc c' y)))) (hV'.comp (p1nc1Sc_continuous _))
      (hGA.comp ((p1nc1Sc_continuous _).prodMk (hV.comp (hDA.comp (p1nc1Sc_continuous _)))))
      (fun y h h' => ?_) y'
    by_cases hy : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
    · exact hlowA y hy
    · obtain ⟨s, t, hs, rfl⟩ := hhigh h h' hy
      rw [← hXV _ (hpt hs), (hside ha s hs t).1, hxV _ (hptB hs), hscale, hgA s t hs]
  · refine p1cc_eq_of_pt hu' (hGC.comp (continuous_id.prodMk (hu.comp hDC))) (fun y h h' => ?_) y
    by_cases hy : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
    · exact hlowC y hy
    · obtain ⟨s, t, hs, rfl⟩ := hhigh h h' hy
      rw [← hXu, (hside ha s hs t).2, hxu]
      exact (hgC s t hs _).symm
  · obtain ⟨h0', hb, hb'⟩ := hlen ha
    by_cases hwl : p1nsHt w < p1nsHt (p1ng1Pt (σ + 1) 0)
    · exact hL ha w hwl
    have hb1 := hw.resolve_left fun e => hwl (e ▸ p1ng1_ht_neg_lt _)
    rcases p1tc1_pt_of_ht hwl with rfl | ⟨s, t, hs, rfl⟩
    · rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, nodeSec_b, if_pos rfl] at hb1
      exact absurd hb1 zero_ne_one
    · have h1 := p1he_b_one hβ hb1
      exact (hK ha s ⟨by linarith, by linarith⟩ t).trans (hgA s t (by linarith) _).symm
  · obtain ⟨h0', hb, hb'⟩ := hlen ha
    obtain ⟨hw1, hw2⟩ := not_or.1 hw
    by_cases hwp : w = pt 2
    · subst hwp
      have h := hR ha (-pt 2) (p1ng1_ht_neg_lt _)
      rw [p1ng1_inv_neg] at h
      rw [p1he_inv_pt2]
      exact h
    · obtain ⟨s, t, rfl⟩ := p1cc_exists_pt hwp hw1
      have h1 := p1he_b_ne hβ hw2
      have e : p1ng1Pt s t = p1ng1Inv (nodeSa_c a')
          (p1ng1Pt (glLength a' - s) (glTwist a' - t)) := by
        rw [p1mx_inv_pt, sub_sub_cancel, sub_sub_cancel]
      rw [p1mx_inv_pt]
      by_cases h5 : s < glLength a' - σ
      · exact (hK ha s ⟨by linarith, h5⟩ t).trans (hgC _ _ (by linarith) _).symm
      · have h := hR ha (p1ng1Pt (glLength a' - s) (glTwist a' - t))
          ((p1ng1_ht_pt_lt _ _).2 (by linarith [not_lt.1 h5]))
        rwa [← e] at h

end Rel

/-! ## 2. The new section on the first sphere -/

section Far

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

variable {hA δ h0 hmono hD}
variable (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (h1B : ∀ j, B.s0 j = 1) (hDB : P1NDense hB δ h0 hmono)
  {Λ Λg : Set Pa} (hΛ : IsOpen Λ) (hΛg : IsOpen Λg) {cf cg : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
  (hcg : ∀ κ ∈ Λg, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ)
  {gf : Pa → S2 → S2 → S2} {Gf : Pa → S2 → E2 → E2}
  (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w))
  (hGf : ∀ κ ∈ Λg, ∀ y v, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Pa × S2 × E2 => Gf q.1 q.2.1 q.2.2) (κ, y, v))

include hG h1 h1B hΛ hΛg hcf hcg hg hGf in
/-- **The new section on the first sphere** for maps `V(s)` given below every height: an sc-smooth
`F(s)` with `exp(η_{F(s)}) = g_{κ(s),·} ∘ V(s) ∘ M_{cf(κ(s))}` at height `≤ τ`, value `0`
at the node, and the ghost part `G_{κ(s),·} ∘ θ(s) ∘ M_{cg(κ(s))}` with a cut-off. -/
theorem p1he_ncfar {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} (HV : P1ncFar hA δ h0 hmono hD U s₀ V θ)
    {κf : S 0 → Pa} (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) (hκ₀ : κf s₀ ∈ Λ)
    (hκg : κf s₀ ∈ Λg) (hf2 : ∀ y, p1Mob (cf (κf s₀)) y = pt 2 ↔ y = pt 2)
    (hg2 : ∀ y, p1Mob (cg (κf s₀)) y = pt 2 → y = pt 2)
    (himg : ∀ y, gf (κf s₀) y (V s₀ (p1Mob (cf (κf s₀)) y)) ∈ p1NLocImg y)
    (hz : ∀ s ∈ U, gf (κf s) (pt 1) (V s (p1Mob (cf (κf s)) (pt 1))) = pt 1) {τ : ℝ} (hτ : τ < 1)
    (hτ1 : 19 / 20 ≤ τ) :
    ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U ∧
      ∃ F : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V₁ F ∧ ∀ s ∈ V₁,
        p1NEta hB δ h0 hmono hDB (F s) (Sum.inl (pt 2)) = 0 ∧
        (∀ y, p1nsHt y ≤ τ → p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (F s)) (Sum.inl y) =
          gf (κf s) y (V s (p1Mob (cf (κf s)) y))) ∧
        ∀ y, p1NEta hB δ h0 hmono hDB (F s) (Sum.inr y) =
          p1ccHi τ ((1 + τ) / 2) y • Gf (κf s) y (θ s (p1Mob (cg (κf s)) y)) := by
  set τ₂ := (1 + τ) / 2 with hτ₂
  have h12 : τ < τ₂ := by rw [hτ₂]; linarith
  have hτ₂1 : τ₂ < 1 := by rw [hτ₂]; linarith
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (cf (κf s₀)))
    (p1nf4Mu cf (κf s₀)).continuous (fun y hy => (hf2 y).1 hy) hτ₂1
  obtain ⟨H₂, hH₂1, hH₂⟩ := p1ng1_exists_height (f := p1Mob (cg (κf s₀)))
    (p1nf4Mu cg (κf s₀)).continuous (fun y hy => hg2 y hy) hτ₂1
  have hfix : p1Mob (cf (κf s₀)) (pt 2) = pt 2 := (hf2 _).2 rfl
  have hV2 : V s₀ (pt 2) ≠ -pt 2 := by rw [HV.node]; exact p1ng_symm_ne _
  obtain ⟨m, hm, Hm, hHm1, hmar⟩ := p1he_margin hA δ h0 hmono hD (g := gf (κf s₀))
    (p1he_continuous_slice (hg _ hκ₀)) hfix HV.cont hV2 himg
  obtain ⟨Hh, hHh, hHh1⟩ := exists_between (show max (max H₁ H₂) (max (4 / 5) Hm) < 1 from
    max_lt (max_lt hH₁1 hH₂1) (max_lt (by norm_num) hHm1))
  have hHh2 : H₁ < Hh := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hHh
  have hHh3 : H₂ < Hh := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hHh
  have hHh4 : 4 / 5 < Hh := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hHh
  have hHh5 : Hm < Hh := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hHh
  obtain ⟨U₁, hU₁o, hs₀U₁, hU₁U, X, hXs₁, hX₁⟩ := HV.ex ((1 + Hh) / 2) (by linarith)
  have hκat : ContinuousAt κf s₀ :=
    (hκs.isSc1.isSc0.continuousOn_base : ContinuousOn κf U).continuousAt
      (HV.isOpen.mem_nhds HV.mem)
  obtain ⟨U₂, hU₂s, hU₂o, hs₀U₂⟩ := mem_nhds_iff.1 (hκat.eventually
    (p1ng1_ht_near hcf hκ₀ (H' := τ₂) (H := Hh) fun y hy => (hH₁ y hy).trans hHh2))
  set U' := U₁ ∩ U₂ with hU'
  have hU'o : IsOpen U' := hU₁o.inter hU₂o
  have hs₀U' : s₀ ∈ U' := ⟨hs₀U₁, hs₀U₂⟩
  have hU'U : U' ⊆ U := inter_subset_left.trans hU₁U
  have hX := fun s (hs : s ∈ U') => hX₁ s hs.1
  have hU'd := p1nsi_isScDomain hU'o
  have hXs : IsScSmooth U' X := hXs₁.of_subset hU'd inter_subset_left
  have hκs' : IsScSmooth (F := ScBanach.const Pa) U' κf := hκs.of_subset hU'd hU'U
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  have hnode : p1NPre p1NLoc (ηe (X s₀)) (Sum.inl (pt 2)) = V s₀ (pt 2) := by
    have hmt := (p1NEta_spec hA δ h0 hmono hD (X s₀)).2.1 (Sum.inl (pt 2)) (Sum.inr (pt 2))
      (mem_singleton _)
    have hmt' : ηe (X s₀) (Sum.inl (pt 2)) = ηe (X s₀) (Sum.inr (pt 2)) := hmt
    change p1NLoc.ex ⟨pt 2, ηe (X s₀) (Sum.inl (pt 2))⟩ = _
    rw [hmt', (hX s₀ hs₀U').2, p1cc_ex_pt2, HV.node]
  have hχH : ∀ y, p1ccHi τ τ₂ y ≠ 0 → p1nsHt y ≤ τ₂ := fun y hy => p1ccHi_ht h12 hy
  have hle : ∀ {y : S2}, p1nsHt y ≤ Hh → p1nsHt y ≤ (1 + Hh) / 2 := fun h => by linarith
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, F, hFs, hF⟩ := p1he_far (cf := cf) (cg := cg) (gf := gf)
    (Gf := Gf) hA δ h0 hmono hD hG h1 hB h1B hDB As δ h0 hmono
    hΛ hΛg hcf hcg hHh1 hHh4.le GB hg hGf hm hU'o hκs'.isSc1.isSc0.continuousOn_base hκs'
    hXs.isSc1.isSc0.continuousOn_base hXs hs₀U' hκ₀ hκg
    (hmar Hh hHh5.le hHh1 (X s₀) (fun y hy => (hX s₀ hs₀U').1 y hy) hnode) (H' := τ₂)
    (p1ccHi τ τ₂) (p1ccHi_near h12 hτ₂1)
    (fun y hy => p1ccHi_one h12 (hy.le.trans hτ1)) hχH
    (fun y hy => (hH₁ y hy).trans hHh2) (fun y hy => (hH₂ y hy).trans hHh3)
    (fun s _ => p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD (X s)).1)
    (fun s hs => by
      refine Eq.trans ?_ (hz s (hU'U hs))
      have h1' : p1nsHt (p1nf4Mu cf (κf s) (pt 1)) < Hh :=
        hU₂s hs.2 (pt 1) (by rw [p1nsHt_pt1]; linarith)
      exact congrArg (gf (κf s) (pt 1)) ((hX s hs).1 _ (by
        linarith)))
  refine ⟨V₁, hV₁o, hs₁, hV₁U.trans hU'U, F, hFs, fun s hs => ?_⟩
  obtain ⟨-, h2, h3⟩ := hF s hs
  have hs' := hV₁U hs
  refine ⟨?_, fun y hy => ?_, fun y => ?_⟩
  · refine (congrFun h3 _).trans ?_
    change p1ccHi τ τ₂ (pt 2) • _ = (0 : E2)
    rw [p1ccHi_zero h12 (by rw [p1nsHt_pt2]; exact hτ₂1.le), zero_smul]
  · have e : p1NEta hB δ h0 hmono hDB (F s) (Sum.inl y) =
        p1NLocInv y (p1heT hA δ h0 hmono hD cf gf (κf s) (X s) y) := by
      refine (congrFun h3 _).trans ?_
      change p1ccHi τ τ₂ y • _ = _
      rw [p1ccHi_one h12 hy, one_smul]
    obtain ⟨k1, -, k3⟩ := h2 y (hy.trans h12.le)
    refine ((congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) e).trans (p1NLoc_ex_inv k3)).trans ?_
    exact congrArg (gf (κf s) y) ((hX s hs').1 _ (hle k1.le))
  · refine (congrFun h3 _).trans ?_
    change p1ccHi τ τ₂ y • Gf (κf s) y (ηe (X s) (Sum.inr (p1nf4Mu cg (κf s) y))) = _
    rw [(hX s hs').2]
    rfl

end Far

/-! ## 3. Heights under the scalings -/

/-- **The scalings `S_c` with `0 < |c| ≤ m` keep the points near `e₂` near `e₂`.** -/
lemma p1he_Sc_ht_ge {m H : ℝ} (hm : 0 < m) (hH : H < 1) : ∃ h < 1, ∀ c : ℂ, c ≠ 0 → ‖c‖ ≤ m →
    ∀ y, h < p1nsHt y → H < p1nsHt (p1nc1Sc c y) := by
  obtain ⟨τ, hτ, h⟩ := p1nc1_Sc_ht (m := 1 / m) (by positivity) hH
  refine ⟨τ, hτ, fun c hc hcm y hy => not_le.1 fun hle => absurd hy (not_lt.2 ?_)⟩
  have h1 := h c⁻¹ (by
    rw [norm_inv, one_div]
    exact inv_anti₀ (norm_pos_iff.2 hc) hcm) _ hle
  have e : p1nc1Sc c⁻¹ (p1nc1Sc c y) = y := by
    by_cases hy2 : y = -pt 2
    · rw [hy2, p1nc1Sc_neg, p1nc1Sc_neg]
    · conv_lhs => rw [← nodeSa_chi_symm_chi hy2]
      rw [p1nc1Sc_chi hc, p1nc1Sc_chi (inv_ne_zero hc), inv_mul_cancel_left₀ hc,
        nodeSa_chi_symm_chi hy2]
  rwa [e] at h1

end GWMemoir
