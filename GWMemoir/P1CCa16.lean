import GWMemoir.P1CCa15

/-!
# The corner charts near two nodes: the relation of the maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a stable map on the chain `A – B – C`.

* **`P1ccRel`**: the relation of the maps of the chart at `(a, x)` and `(q, x')`, for each of the
  four types: they correspond under the domain maps `D_A`, `D_B`, `D_C` and `E = R D_B R` and the
  change of target `g`.  On a glued sphere which contains `B` the domain map is `E`, in the
  coordinate `χ` at the node of `C`;
* `P1ccPre`: the data of the new sections near the two nodes and away from them, at one point;
* **`P1ccPre.rel`**: these data give the relation for the inserted section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The relation of two maps of the chain and of their glued maps**, with the domain maps `D_A`,
`D_B`, `D_C`, `E` and the change of target `g`. -/
structure P1ccRel (β : ℝ → ℝ) (g DA DB DC E : S2 → S2) (a a' : ℂ × ℂ) (u u' : chain3.X.S → S2) :
    Prop where
  A : a.1 = 0 → ∀ y, u' (NTSph.comp chain3.k 0 y) = g (u (NTSph.comp chain3.k 0 (DA y)))
  B : a.1 = 0 → a.2 = 0 → ∀ y,
    u' (NTSph.comp chain3.k 1 y) = g (u (NTSph.comp chain3.k 1 (DB y)))
  C : a.2 = 0 → ∀ y, u' (NTSph.comp chain3.k 2 y) = g (u (NTSph.comp chain3.k 2 (DC y)))
  AB : a.1 ≠ 0 → a.2 = 0 → ∀ w, p1NGl β a'.1 (p1cgW1 u') (p1cgSc a'.1 w) =
    g (p1NGl β a.1 (p1cgW1 u) (p1cgSc a.1 (E w)))
  BC : a.1 = 0 → a.2 ≠ 0 → ∀ w, p1NGl β a'.2 (p1cgW2 u') w = g (p1NGl β a.2 (p1cgW2 u) (E w))
  ABC : a.1 ≠ 0 → a.2 ≠ 0 → ∀ w, p1cgGl11 u' β a'.1 a'.2 w = g (p1cgGl11 u β a.1 a.2 (E w))

section Pre

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

/-- **The data at one point**: the section `T` away from the nodes, the sections `P₁`, `P₂` near the
two nodes, the source sections `X₁` at the first and `p1ccPB x` at the second node. -/
structure P1ccPre (β : ℝ → ℝ) (g DA DB DC E : S2 → S2) (a a' : ℂ × ℂ) (σ σ' b τ : ℝ)
    (x T : (ntEuSc C) 0) (X₁ P₁ : (p1ccE1 C) 0) (P₂ : (p1ccE2 C) 0) : Prop where
  far : P1ccFar g DA DB DC τ x T
  sig₁ : 1 ≤ σ ∧ 1599 / 1600 ≤ p1nsHt (p1ng1Pt σ 0)
  sig₂ : 1 ≤ σ' ∧ 1599 / 1600 ≤ p1nsHt (p1ng1Pt σ' 0)
  tau₁ : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ
  tau₂ : p1nsHt (p1ng1Pt (σ' + 1) 0) ≤ τ
  compat : ∀ y, E (gwIso_R y) = gwIso_R (DB y)
  low₁ : P1mxLow (p1ccEt1 C (p1ccOA hσ 0 T)) (p1ccEt1 C P₁) (σ + 1)
  low₂ : P1mxLow (p1ccEt2 C (p1ccPB hs1 T)) (p1ccEt2 C P₂) (σ' + 1)
  srcA : ∀ y, p1NPre p1NLoc (p1ccEt1 C X₁) (Sum.inl y) = p1ccUx x (NTSph.comp chain3.k 0 y)
  srcB : ∀ y, -9 / 10 ≤ p1nsHt y →
    p1NPre p1NLoc (p1ccEt1 C X₁) (Sum.inr y) = p1ccUx x (NTSph.comp chain3.k 1 y)
  side₁ : a.1 = 0 → DA (pt 2) = pt 2 ∧ DB (pt 2) = pt 2 ∧
    P1mxSidesC g DA DB (p1ccEt1 C X₁) (p1ccEt1 C P₁) σ
  side₂ : a.2 = 0 → DB (-pt 2) = -pt 2 ∧ DC (pt 2) = pt 2 ∧
    P1mxSidesC g E DC (p1ccEt2 C (p1ccPB hs1 x)) (p1ccEt2 C P₂) σ'
  glue₁ : a.1 ≠ 0 → ∀ s ∈ Ioo σ (glLength a'.1 - σ), ∀ t,
    p1NGl β a'.1 (p1NPre p1NLoc (p1ccEt1 C P₁)) (p1ng1Pt s t) =
      g (p1NGl β a.1 (p1NPre p1NLoc (p1ccEt1 C X₁)) (DA (p1ng1Pt s t)))
  glue₂ : a.2 ≠ 0 → ∀ s ∈ Ioo σ' (glLength a'.2 - σ'), ∀ t,
    p1NGl β a'.2 (p1NPre p1NLoc (p1ccEt2 C P₂)) (p1ng1Pt s t) =
      g (p1NGl β a.2 (p1NPre p1NLoc (p1ccEt2 C (p1ccPB hs1 x))) (E (p1ng1Pt s t)))
  htB : ∀ y, |p1nsHt (DB y) - p1nsHt y| < 1 / 1600
  htE : ∀ y, |p1nsHt (E y) - p1nsHt y| < 1 / 1600
  bA : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (DA y) < p1nsHt (p1ng1Pt b 0)
  bB : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (DB y) < p1nsHt (p1ng1Pt b 0)
  bE : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ' + 1) 0) → p1nsHt (E y) < p1nsHt (p1ng1Pt b 0)
  bC : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ' + 1) 0) → p1nsHt (DC y) < p1nsHt (p1ng1Pt b 0)
  len₁ : a.1 ≠ 0 → a'.1 ≠ 0 ∧ b + 1 ≤ glLength a.1 / 2 ∧ σ + 2 ≤ glLength a'.1 / 2 ∧
    ‖a.1‖ < 1 / 2 ∧ ‖a'.1‖ < 1 / 2
  len₂ : a.2 ≠ 0 → a'.2 ≠ 0 ∧ b + 1 ≤ glLength a.2 / 2 ∧ σ' + 2 ≤ glLength a'.2 / 2 ∧
    ‖a.2‖ < 1 / 2 ∧ ‖a'.2‖ < 1 / 2
  conj₁ : a.1 ≠ 0 → ∀ z, DA (p1ng1Inv (nodeSa_c a'.1) z) = p1ng1Inv (nodeSa_c a.1) (DB z)
  conj₂ : a.2 ≠ 0 → ∀ z, E (p1ng1Inv (nodeSa_c a'.2) z) = p1ng1Inv (nodeSa_c a.2) (DC z)

include hσ in
/-- The maps of the chain are continuous on each component. -/
lemma p1cc_Ux_cont (x : (ntEuSc C) 0) (v : Fin (chain3.k + 1)) :
    Continuous fun y => p1ccUx x (NTSph.comp chain3.k v y) := by
  have hc := (ntocEta_spec C x).1
  by_cases hv : v = 0
  · subst hv
    have e : (fun y => p1ccUx x (NTSph.comp chain3.k 0 y)) = fun y =>
        p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inl y) :=
      funext fun y => (p1ccUx_OA_inl hσ x y).symm
    rw [e]
    exact (p1ng1_continuous_pre (p1NEta_spec _ _ _ _ (p1ccD1 C) _).1).comp continuous_inl
  · have e : (fun y => p1ccUx x (NTSph.comp chain3.k v y)) = fun y =>
        (φp).symm (ntocEta C x (NTSph.comp chain3.k v y)) := funext fun y => p1ccUx_gh x hv y
    have h := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) (pt 2 : S2)
    rw [S2_target] at h
    rw [e]
    exact (continuousOn_univ.1 h).comp (p1cs_continuous_ghost hc hv)

/-- The values at the nodes agree. -/
lemma p1cc_Ux_match (x : (ntEuSc C) 0) :
    p1ccUx x (NTSph.comp chain3.k 1 (pt 2)) = p1ccUx x (NTSph.comp chain3.k 0 (pt 2)) ∧
    p1ccUx x (NTSph.comp chain3.k 1 (-pt 2)) = p1ccUx x (NTSph.comp chain3.k 2 (pt 2)) := by
  have hm := (ntocEta_spec C x).2.1
  have e1 := hm (NTSph.comp chain3.k 0 (pt 2)) (NTSph.comp chain3.k 1 (pt 2)) (by
    rw [chain3_nodes]; exact Or.inl rfl)
  have e2 := hm (NTSph.comp chain3.k 1 (-pt 2)) (NTSph.comp chain3.k 2 (pt 2)) (by
    rw [chain3_nodes]; exact Or.inr rfl)
  refine ⟨?_, ?_⟩
  · rw [p1ccUx_gh x (by decide), p1ccUx_A, e1, p1cc_ex_pt2]
  · rw [p1ccUx_gh x (by decide), p1ccUx_gh x (by decide), e2]

lemma p1cc_Ux_ne (x : (ntEuSc C) 0) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (y : S2) :
    p1ccUx x (NTSph.comp chain3.k v y) ≠ -pt 2 := by
  rw [p1ccUx_gh x hv]
  have h : (φp).symm (ntocEta C x (NTSph.comp chain3.k v y)) ∈ (φp).source :=
    (φp).map_target (by rw [S2_target]; exact mem_univ _)
  intro e
  rw [e, extChartAt_source] at h
  change -pt 2 ∈ (stereographic' 2 (-(pt 2 : S2))).source at h
  rw [stereographic'_source] at h
  exact h rfl

/-- Continuous maps of the sphere which agree off `± e₂` are equal. -/
lemma p1cc_eq_of_pt {f h : S2 → S2} (hf : Continuous f) (hh : Continuous h)
    (H : ∀ y, y ≠ pt 2 → y ≠ -pt 2 → f y = h y) (y : S2) : f y = h y := by
  refine p1mx_eq_of_chi hf hh (F := {0}) (finite_singleton 0) (fun w hw => ?_) y
  refine H _ (fun e => hw ?_) (nodeSa_chi_symm_ne w)
  have := congrArg nodeU_chart e
  rwa [nodeSa_chi_chi_symm, p1ce_chi_pt2] at this

namespace P1ccPre

variable {hσ hs1} {β : ℝ → ℝ} {g DA DB DC E : S2 → S2} {a a' : ℂ × ℂ} {σ σ' b τ : ℝ}
  {x T : (ntEuSc C) 0} {X₁ P₁ : (p1ccE1 C) 0} {P₂ : (p1ccE2 C) 0}
  (H : P1ccPre hσ hs1 β g DA DB DC E a a' σ σ' b τ x T X₁ P₁ P₂) (hβ : IsCutoff β)
  (hg : Continuous g) (hA : Continuous DA) (hC : Continuous DC)

include H

local notation "U'" => p1ccUx (p1ccIns hσ hs1 T P₁ P₂)
local notation "h₁'" => p1nsHt (p1ng1Pt (σ + 1) 0)
local notation "h₂'" => p1nsHt (p1ng1Pt (σ' + 1) 0)

omit H in
lemma pt_high {σ : ℝ} {y : S2} (h : y ≠ pt 2) (h' : y ≠ -pt 2)
    (hy : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ p1nsHt y) : ∃ s t, σ < s ∧ y = p1ng1Pt s t := by
  obtain ⟨s, t, rfl⟩ := p1cc_exists_pt h h'
  refine ⟨s, t, ?_, rfl⟩
  by_contra hs
  exact absurd ((p1ng1_ht_pt_lt t 0).2 (by linarith [not_lt.1 hs] : s < σ + 1)) (not_lt.2 hy)

lemma s1 : 0 ≤ σ + 1 := by linarith [H.sig₁.1]

lemma s2 : 0 ≤ σ' + 1 := by linarith [H.sig₂.1]

lemma hh_gt : 1599 / 1600 < h₁' :=
  lt_of_le_of_lt H.sig₁.2 ((p1ng1_ht_pt_lt 0 0).2 (by linarith))

lemma hh_gt' : 1599 / 1600 < h₂' :=
  lt_of_le_of_lt H.sig₂.2 ((p1ng1_ht_pt_lt 0 0).2 (by linarith))

/-- The two bounds below the smaller height. -/
lemma lowm : ∃ m, 0 ≤ m ∧ 1599 / 1600 < p1nsHt (p1ng1Pt m 0) ∧
    P1mxLow (p1ccEt1 C (p1ccOA hσ 0 T)) (p1ccEt1 C P₁) m ∧
    P1mxLow (p1ccEt2 C (p1ccPB hs1 T)) (p1ccEt2 C P₂) m := by
  have key : ∀ {m m' : ℝ}, m ≤ m' → ∀ y, p1nsHt y < p1nsHt (p1ng1Pt m 0) →
      p1nsHt y < p1nsHt (p1ng1Pt m' 0) := fun {m m'} hm y hy => by
    rcases hm.eq_or_lt with rfl | hm
    · exact hy
    · exact hy.trans ((p1ng1_ht_pt_lt 0 0).2 hm)
  rcases le_total σ σ' with h | h
  · exact ⟨σ + 1, H.s1, H.hh_gt, H.low₁, fun y hy => H.low₂ y (key (by linarith) y hy)⟩
  · exact ⟨σ' + 1, H.s2, H.hh_gt', fun y hy => H.low₁ y (key (by linarith) y hy), H.low₂⟩

/-- The relation on `A`. -/
theorem relA (hg : Continuous g) (hA : Continuous DA) (y : S2) (hy : a.1 = 0 ∨ p1nsHt y < h₁') :
    U' (NTSph.comp chain3.k 0 y) = g (p1ccUx x (NTSph.comp chain3.k 0 (DA y))) := by
  have hlow : ∀ y, p1nsHt y < h₁' →
      U' (NTSph.comp chain3.k 0 y) = g (p1ccUx x (NTSph.comp chain3.k 0 (DA y))) := fun y hy => by
    rw [p1ccIns_A H.s1 H.low₁ y, ← H.far.A y (hy.le.trans H.tau₁), ← p1ccUx_OA_inl hσ T y]
    exact congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) (H.low₁ y hy).1
  rcases hy with h0 | hy
  · obtain ⟨-, -, hS⟩ := H.side₁ h0
    refine p1cc_eq_of_pt (p1cc_Ux_cont hσ _ 0) (hg.comp ((p1cc_Ux_cont hσ x 0).comp hA))
      (fun y h h' => ?_) y
    by_cases hy : p1nsHt y < h₁'
    · exact hlow y hy
    · obtain ⟨s, t, hs, rfl⟩ := pt_high h h' (not_lt.1 hy)
      rw [p1ccIns_A H.s1 H.low₁, (hS s hs t).1, H.srcA]
      rfl
  · exact hlow y hy

/-- The relation on `C`. -/
theorem relC (hg : Continuous g) (hC : Continuous DC) (y : S2) (hy : a.2 = 0 ∨ p1nsHt y < h₂') :
    U' (NTSph.comp chain3.k 2 y) = g (p1ccUx x (NTSph.comp chain3.k 2 (DC y))) := by
  have hlow : ∀ y, p1nsHt y < h₂' →
      U' (NTSph.comp chain3.k 2 y) = g (p1ccUx x (NTSph.comp chain3.k 2 (DC y))) := fun y hy => by
    rw [p1ccIns_C H.s2 H.low₂ y, ← H.far.C y (hy.le.trans H.tau₂), ← p1ccUx_PB_inr hs1 T y]
    exact congrArg (fun v : E2 => p1NLoc.ex ⟨pt 2, v⟩) (H.low₂ y hy).2
  rcases hy with h0 | hy
  · obtain ⟨-, -, hS⟩ := H.side₂ h0
    refine p1cc_eq_of_pt (p1cc_Ux_cont hσ _ 2) (hg.comp ((p1cc_Ux_cont hσ x 2).comp hC))
      (fun y h h' => ?_) y
    by_cases hy : p1nsHt y < h₂'
    · exact hlow y hy
    · obtain ⟨s, t, hs, rfl⟩ := pt_high h h' (not_lt.1 hy)
      rw [p1ccIns_C H.s2 H.low₂, (hS s hs t).2, p1ccUx_PB_inr]
      rfl
  · exact hlow y hy

/-- The relation on `B`. -/
theorem relB (hg : Continuous g) (hA : Continuous DA) (hC : Continuous DC) (z : S2)
    (hz : a.1 = 0 ∨ p1nsHt z < h₁') (hz' : a.2 = 0 ∨ -h₂' < p1nsHt z) :
    U' (NTSph.comp chain3.k 1 z) = g (p1ccUx x (NTSph.comp chain3.k 1 (DB z))) := by
  have h16 := H.hh_gt
  have h16' := H.hh_gt'
  obtain ⟨m, hm0, hm, hm1, hm2⟩ := H.lowm
  have hE : ∀ w, E w = gwIso_R (DB (gwIso_R w)) := fun w => by
    rw [← H.compat, gwIso_R_R]
  by_cases h2 : z = pt 2
  · have h0 : a.1 = 0 := hz.resolve_right fun h => by
      rw [h2, p1nsHt_pt2] at h
      exact absurd h (not_lt.2 (p1ng1_ht_lt_one (p1cc_pt_ne _ _)).le)
    obtain ⟨e1, e2, -⟩ := H.side₁ h0
    rw [h2, e2, (p1cc_Ux_match _).1, (p1cc_Ux_match _).1, H.relA hg hA _ (Or.inl h0), e1]
  by_cases h2' : z = -pt 2
  · have h0 : a.2 = 0 := hz'.resolve_right fun h => by
      rw [h2', p1nsHt_neg_two] at h
      have := p1ng1_ht_lt_one (p1cc_pt_ne (σ' + 1) 0)
      linarith
    obtain ⟨e1, e2, -⟩ := H.side₂ h0
    rw [h2', e1, (p1cc_Ux_match _).2, (p1cc_Ux_match _).2, H.relC hg hC _ (Or.inl h0), e2]
  by_cases h0 : 0 ≤ p1nsHt z
  · rw [p1ccIns_Bu hm0 hm1 hm2 h0]
    by_cases hlow : p1nsHt z < h₁'
    · rw [← H.far.B z (hlow.le.trans H.tau₁) (by linarith [H.tau₁]),
        ← p1ccUx_OA_inr hσ T (by linarith)]
      exact congrArg (fun v : E2 => p1NLoc.ex ⟨pt 2, v⟩) (H.low₁ z hlow).2
    · obtain ⟨s, t, hs, rfl⟩ := pt_high h2 h2' (not_lt.1 hlow)
      rw [((H.side₁ (hz.resolve_right hlow)).2.2 s hs t).2, H.srcB]
      have := abs_lt.1 (H.htB (p1ng1Pt s t))
      linarith
  · have h0' := not_le.1 h0
    by_cases hmid : p1nsHt (gwIso_R z) < 399 / 400
    · have h3 : -(399 / 400) < p1nsHt z := by rw [p1nsHt_R] at hmid; linarith
      rw [p1ccIns_Bm hm0 hm1 hm2 (by linarith) (by linarith)]
      exact H.far.B z (by linarith [H.tau₁]) (by linarith [H.tau₂])
    have hmid := not_lt.1 hmid
    have e' : z = gwIso_R (gwIso_R z) := (gwIso_R_R z).symm
    by_cases hlow : p1nsHt (gwIso_R z) < h₂'
    · have e1 := p1ccIns_Bl hm0 hm1 hm2 hmid
      rw [gwIso_R_R] at e1
      rw [e1]
      have e2 : p1NPre p1NLoc (p1ccEt2 C P₂) (Sum.inl (gwIso_R z)) =
          p1NPre p1NLoc (p1ccEt2 C (p1ccPB hs1 T)) (Sum.inl (gwIso_R z)) :=
        congrArg (fun v : E2 => p1NLoc.ex ⟨gwIso_R z, v⟩) (H.low₂ _ hlow).1
      rw [e2, p1ccUx_PB_inl hs1 T hmid, gwIso_R_R]
      rw [p1nsHt_R] at hlow
      exact H.far.B z (by linarith [H.tau₁]) (by linarith [H.tau₂])
    · have hR2 : gwIso_R z ≠ pt 2 := fun e => h2' (by rw [← gwIso_R_R z, e, gwIso_R_pt2])
      have hR2' : gwIso_R z ≠ -pt 2 := fun e => h2 (by rw [← gwIso_R_R z, e, gwIso_R_neg_pt2])
      obtain ⟨s, t, hs, e⟩ := pt_high hR2 hR2' (not_lt.1 hlow)
      have h5 : a.2 = 0 := hz'.resolve_right fun h => hlow (by rw [p1nsHt_R]; linarith)
      have e' : z = gwIso_R (p1ng1Pt s t) := by rw [← e, gwIso_R_R]
      have h6 := abs_lt.1 (H.htE (p1ng1Pt s t))
      have h7 : h₂' ≤ p1nsHt (p1ng1Pt s t) := by rw [← e]; exact not_lt.1 hlow
      rw [e', p1ccIns_Bl hm0 hm1 hm2 (by linarith), ((H.side₂ h5).2.2 s hs t).1,
        p1ccUx_PB_inl _ _ (by linarith), hE, gwIso_R_R]

/-- The relation of the maps glued at the node `A ∼ B`, on the part `ht ≤ 1/2` or, for `a₂ = 0`,
on the whole sphere. -/
theorem relAB (hβ : IsCutoff β) (hg : Continuous g) (hA : Continuous DA) (hC : Continuous DC)
    (h₁ : a.1 ≠ 0) (w : S2) (hw : a.2 = 0 ∨ p1nsHt w ≤ 1 / 2) :
    p1NGl β a'.1 (p1cgW1 U') (p1cgSc a'.1 w) =
      g (p1NGl β a.1 (p1cgW1 (p1ccUx x)) (p1cgSc a.1 (E w))) := by
  obtain ⟨h0', hb, hb', -, -⟩ := H.len₁ h₁
  have h16 := H.hh_gt'
  obtain ⟨m, hm0, -, hm1, hm2⟩ := H.lowm
  have hlt : p1nsHt (p1ng1Pt (σ + 1 / 2) 0) < h₁' := (p1ng1_ht_pt_lt 0 0).2 (by linarith)
  have hS : ∀ (c : ℂ) (w : S2), p1cgSc c w = p1ng1Inv (nodeSa_c c) (gwIso_R w) := fun c w => by
    rw [p1cc_inv_eq, gwIso_R_R]
  have hSE : p1cgSc a.1 (E w) = DA (p1cgSc a'.1 w) := by
    rw [hS a'.1, H.conj₁ h₁, p1cc_inv_eq, ← H.compat, gwIso_R_R]
  rw [hSE]
  refine p1cc_gl_rel hβ h0' (b := b) (b₁ := σ + 1 / 2) (σ := σ) hb (by linarith) (by linarith)
    (C := DB) (fun y hy => H.bA y (hy.trans hlt)) (fun y hy => H.bB y (hy.trans hlt)) (H.conj₁ h₁)
    (G₁ := univ) (G := {z | a.2 = 0 ∨ -h₂' < p1nsHt z})
    (fun y _ hy => H.relA hg hA y (Or.inr (hy.trans hlt)))
    (fun z hz hz' => H.relB hg hA hC z (Or.inr (hz'.trans hlt)) hz)
    (fun z => p1cc_Ux_ne _ (by decide) z) (fun z => p1cc_Ux_ne _ (by decide) z)
    (fun s hs t => ?_) _ (fun _ => mem_univ _) (fun z _ e => ?_)
  · have hs2 : s + 1 ≤ glLength a'.1 := by linarith [hs.2, H.sig₁.1]
    have hθ := p1cc_theta_pt hs2 t
    have e1 : p1NGl β a'.1 (p1cgW1 U') (p1ng1Pt s t) =
        p1NGl β a'.1 (p1NPre p1NLoc (p1ccEt1 C P₁)) (p1ng1Pt s t) :=
      p1cc_gl_congr β _ (p1ccIns_A H.s1 H.low₁ _) (p1ccIns_Bu hm0 hm1 hm2 hθ)
    rw [e1, H.glue₁ h₁ s hs t]
    refine congrArg g (p1cc_gl_congr β _ (H.srcA _) ?_)
    have e2 : p1ng1Pt s t = p1ng1Inv (nodeSa_c a'.1) (p1cgTheta a'.1 (p1ng1Pt s t)) := by
      have h0 : nodeU_chart (p1ng1Pt s t) ≠ 0 := by
        rw [p1ng1Pt, nodeSa_chi_chi_symm]; exact expPolar_ne_zero _
      have hc := nodeSa_c_ne_zero a'.1
      rw [p1cgTheta_of _ (p1ng1_pt_ne s t) h0, p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by
        rw [nodeSa_chi_chi_symm]; exact div_ne_zero hc h0), nodeSa_chi_chi_symm,
        div_div_cancel₀ hc, nodeSa_chi_symm_chi (p1ng1_pt_ne s t)]
    have e3 : p1cgTheta a.1 (DA (p1ng1Pt s t)) = DB (p1cgTheta a'.1 (p1ng1Pt s t)) := by
      conv_lhs => rw [e2, H.conj₁ h₁, p1cc_inv_eq, p1cgTheta_Sc, gwIso_R_R]
    rw [e3]
    refine H.srcB _ ?_
    have := abs_lt.1 (H.htB (p1cgTheta a'.1 (p1ng1Pt s t)))
    linarith
  · refine hw.imp_right fun hw => ?_
    have ez : z = gwIso_R w := by
      rw [p1cc_inv_eq] at e
      rw [← p1cgTheta_Sc a'.1 w, e, p1cgTheta_Sc, gwIso_R_R]
    rw [ez, p1nsHt_R]; linarith

/-- The relation of the maps glued at the node `B ∼ C`, on the part `ht ≥ -1/2` or, for `a₁ = 0`,
on the whole sphere. -/
theorem relBC (hβ : IsCutoff β) (hg : Continuous g) (hA : Continuous DA) (hC : Continuous DC)
    (h₂ : a.2 ≠ 0) (w : S2) (hw : a.1 = 0 ∨ -(1 / 2) ≤ p1nsHt w) :
    p1NGl β a'.2 (p1cgW2 U') w = g (p1NGl β a.2 (p1cgW2 (p1ccUx x)) (E w)) := by
  obtain ⟨h0', hb, hb', -, -⟩ := H.len₂ h₂
  have h16 := H.hh_gt
  obtain ⟨m, hm0, hm, hm1, hm2⟩ := H.lowm
  have hlt : p1nsHt (p1ng1Pt (σ' + 1 / 2) 0) < h₂' := (p1ng1_ht_pt_lt 0 0).2 (by linarith)
  have hE : ∀ w, gwIso_R (E w) = DB (gwIso_R w) := fun w => by
    rw [← gwIso_R_R (DB (gwIso_R w)), ← H.compat, gwIso_R_R]
  have hW : ∀ (u : chain3.X.S → S2) y,
      p1cgW2 u (Sum.inl y) = u (NTSph.comp chain3.k 1 (gwIso_R y)) := fun u y => by
    rw [p1cg_R_eq_flip]; rfl
  refine p1cc_gl_rel hβ h0' (b := b) (b₁ := σ' + 1 / 2) (σ := σ') hb (by linarith) (by linarith)
    (C := DC) (fun y hy => H.bE y (hy.trans hlt)) (fun y hy => H.bC y (hy.trans hlt)) (H.conj₂ h₂)
    (G₁ := {y | a.1 = 0 ∨ -h₁' < p1nsHt y}) (G := univ) (fun y hy hy' => ?_)
    (fun z _ hz' => H.relC hg hC z (Or.inr (hz'.trans hlt)))
    (fun z => p1cc_Ux_ne _ (by decide) z) (fun z => p1cc_Ux_ne _ (by decide) z)
    (fun s hs t => ?_) w (fun _ => hw.imp_right fun h => by linarith) (fun _ _ _ => mem_univ _)
  · rw [hW, hW, hE]
    refine H.relB hg hA hC _ (hy.imp_right fun h => ?_) (Or.inr ?_)
    · rw [p1nsHt_R]; linarith
    · rw [p1nsHt_R]; linarith [hy'.trans hlt]
  · have hs' : 1599 / 1600 < p1nsHt (p1ng1Pt s t) :=
      lt_of_le_of_lt H.sig₂.2 ((p1ng1_ht_pt_lt 0 t).2 hs.1)
    have h6 := abs_lt.1 (H.htE (p1ng1Pt s t))
    have e1 : p1NGl β a'.2 (p1cgW2 U') (p1ng1Pt s t) =
        p1NGl β a'.2 (p1NPre p1NLoc (p1ccEt2 C P₂)) (p1ng1Pt s t) :=
      p1cc_gl_congr β _ ((hW _ _).trans (p1ccIns_Bl hm0 hm1 hm2 (by linarith)))
        (p1ccIns_C H.s2 H.low₂ _)
    rw [e1, H.glue₂ h₂ s hs t]
    refine congrArg g (p1cc_gl_congr β _ ?_ (p1ccUx_PB_inr hs1 x _))
    exact (p1ccUx_PB_inl hs1 x (by linarith)).trans (hW _ _).symm

/-- **The relation of the maps** of `x` over `a` and of the inserted section over `a'`. -/
theorem rel (hβ : IsCutoff β) (hg : Continuous g) (hA : Continuous DA) (hC : Continuous DC) :
    P1ccRel β g DA DB DC E a a' (p1ccUx x) U' where
  A h y := H.relA hg hA y (Or.inl h)
  B h h' y := H.relB hg hA hC y (Or.inl h) (Or.inl h')
  C h y := H.relC hg hC y (Or.inl h)
  AB h h' w := H.relAB hβ hg hA hC h w (Or.inl h')
  BC h h' w := H.relBC hβ hg hA hC h' w (Or.inl h)
  ABC h₁ h₂ w := by
    obtain ⟨h1', -, -, ha1, ha1'⟩ := H.len₁ h₁
    obtain ⟨h2', -, -, ha2, ha2'⟩ := H.len₂ h₂
    have h6 := abs_lt.1 (H.htE w)
    have hgh : ∀ (x' : (ntEuSc C) 0) (w : S2), 0 < p1nsHt w → ∀ {c c' : ℂ}, c ≠ 0 → ‖c‖ < 1 / 2 →
        p1cgGl11 (p1ccUx x') β c c' w = p1NGl β c' (p1cgW2 (p1ccUx x')) w := by
      intro x' w hw c c' hc hc2
      obtain ⟨g1, g2⟩ := p1cs_ht_pos hw
      refine (p1cg11_eq_01 (p1ccUx x') hβ hc hc2 g1 g2 (p1cc_Ux_ne x' (by decide) _)).trans ?_
      rw [p1cgGl01_inr, gwIso_R_R]
    have hlo : ∀ (x' : (ntEuSc C) 0) (w : S2), p1nsHt w ≤ 1 / 2 → ∀ {c c' : ℂ}, c' ≠ 0 →
        ‖c'‖ < 1 / 2 → p1cgGl11 (p1ccUx x') β c c' w =
          p1NGl β c (p1cgW1 (p1ccUx x')) (p1cgSc c w) := by
      intro x' w hw c c' hc hc2
      refine (p1cg11_eq_10 _ hβ ?_).trans (p1cgGl10_inl _ _ _ _)
      by_cases hn : w = -pt 2
      · exact Or.inl hn
      · refine Or.inr ((p1cg_exp_le hc hc2).trans ?_)
        have h1 : p1nsHt w = (1 - ‖nodeU_chart w‖ ^ 2) / (1 + ‖nodeU_chart w‖ ^ 2) := by
          conv_lhs => rw [← nodeSa_chi_symm_chi hn]
          exact p1nsHt_symm _
        rw [h1, div_le_iff₀ (by positivity)] at hw
        have h3 : Real.exp (-2 * Real.pi) = Real.exp (-(2 * Real.pi)) := by ring_nf
        have h4 := p1np_exp_lt_half
        have h5 := norm_nonneg (nodeU_chart w)
        rw [h3]
        nlinarith
    by_cases hw : 1 / 4 ≤ p1nsHt w
    · rw [hgh _ w (by linarith) h1' ha1', hgh _ (E w) (by linarith) h₁ ha1]
      exact H.relBC hβ hg hA hC h₂ w (Or.inr (by linarith))
    · have hw := not_le.1 hw
      rw [hlo _ w (by linarith) h2' ha2', hlo _ (E w) (by linarith) h₂ ha2]
      exact H.relAB hβ hg hA hC h₁ w (Or.inr (by linarith))

end P1ccPre

end Pre

end GWMemoir
