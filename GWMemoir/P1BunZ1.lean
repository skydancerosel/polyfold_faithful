import GWMemoir.P1BunG14

/-!
# The zeros of the Cauchy–Riemann section on the ghost-bubble charts `N_{s,j}`: zeros are smooth
points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 and Theorem 1.12
(p. 9), read through the 2021 book, Definition 3.1.16 and the regularity of sc-Fredholm
sections (a zero of a regularizing section is a smooth point, `Polyfold.IsScFredholmSection.
mem_smoothSet_of_isZeroAt`), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

On a family fitting a tree chart (`P1GBNFit`), the section `p1gb10g` of `N_{s,j}` is
sc-Fredholm (`GWMemoir.p1gb10_fredholm`).  Here:

* `p1bz_isZeroAt`: a point where `p1gb10g` vanishes is a zero of the section of the strong
  bundle;
* **`p1bz_smooth_of_zero`**: at such a point `(a, η)`, `(a, η)` is a smooth point of
  `ℂ ⊕ E_{u₀}`, and `η` a smooth point of `E_{u₀}` (`p1bz_eta_smooth_of_zero`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. A radius on the tree chart -/

section Rad

variable (C : NTChart sphTree2 ntCentre2) (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)

include hL hs0 in
/-- **A radius for the zeros**: there is `r > 0` such that every `x` of `E_c` with `‖x‖ < r` has
`NTZeroHypO`, the smallness `P1nzSmall` of `η_x`, and `P1NGlRegO η_x` when `x` is smooth. -/
theorem p1bz_exists_rad : ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
    NTZeroHypO C ntNodeDiscs_centre2 x ∧ P1nzSmall C.L C.ntAtlas (ntKEta C x) ∧
      (x ∈ (ntEuSc C).smooth → P1NGlRegO (ntKEta C x)) := by
  obtain ⟨r₁, hr₁, hreg⟩ := ntg4_exists_p1NGlRegO C hL hs0
  obtain ⟨r₂, hr₂, hH⟩ := ntZeroHypO_exists C ntNodeDiscs_centre2 (ntCapBall_p1NLoc C hL _)
  obtain ⟨r₃, hr₃, hsm⟩ := ntoc_exists_small C C.L
  refine ⟨min (min r₁ r₂) (min r₃ (ntPtdRad C ntNodeDiscs_centre2)),
    lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (ntPtdRad_pos C ntNodeDiscs_centre2)), fun x hx => ?_⟩
  have h1 := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hc, -, hrep, -⟩ := ntKEta_spec C x
  exact ⟨hH x h2 h4, hsm (ntKEta C x) x.1 hc hrep h3, fun hx' => hreg x hx' h1⟩

/-- **The radius of the zeros** of a tree chart on `sphTree2` with `p1NLoc` and `s₀ = 1`. -/
def p1bzRad : ℝ := (p1bz_exists_rad C hL hs0).choose

lemma p1bzRad_pos : 0 < p1bzRad C hL hs0 := (p1bz_exists_rad C hL hs0).choose_spec.1

lemma p1bzRad_spec {x : (ntEuSc C) 0} (hx : ‖x‖ < p1bzRad C hL hs0) :
    NTZeroHypO C ntNodeDiscs_centre2 x ∧ P1nzSmall C.L C.ntAtlas (ntKEta C x) ∧
      (x ∈ (ntEuSc C).smooth → P1NGlRegO (ntKEta C x)) :=
  (p1bz_exists_rad C hL hs0).choose_spec.2 x hx

end Rad

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

set_option hygiene false in
local notation "EU" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

/-- **A zero of `p1gb10g` is a zero of the section of the strong bundle of `N_{s,j}`.** -/
theorem p1bz_isZeroAt (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (h : p1gb10g F In h322 s j x = 0) :
    IsZeroAt (p1gb10B F In h322 s j).p
      (fun z => (p1gb10B F In h322 s j).lift z (p1gb10g F In h322 s j z)) x := by
  have hsec := p1gbN_sec_eq D In h322 s j (DB := p1gb10DB F s j) (p1gb10_hgK F s j)
  unfold IsZeroAt
  rw [hsec]
  have h0 : p1gb10G F x.down.1 = 0 := (p1gb13_g_eq_zero_iff F In h322 s j x).1 h
  apply ULift.ext
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact h0

/-- **A zero of `p1gb10g` is a smooth point**: if the section vanishes at `(a, η)`, then
`(a, η)` is a smooth point of `ℂ ⊕ E_{u₀}` (the section is sc-Fredholm, hence regularizing). -/
theorem p1bz_smooth_of_zero (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (h : p1gb10g F In h322 s j x = 0) : x.down.1 ∈ (parDom ℂ (EU)).smooth := by
  have hx := (p1gb10_fredholm F In h322 s j).1.mem_smoothSet_of_isZeroAt
    (p1bz_isZeroAt F In h322 s j x h)
  have hc := (saUPolyR (p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.rN s j)) (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
      D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j).pos)).isChart_of_mem (mem_singleton _)
  exact (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx

/-- **At a zero of `p1gb10g` the section `η` is a smooth point of `E_{u₀}`.** -/
theorem p1bz_eta_smooth_of_zero (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (h : p1gb10g F In h322 s j x = 0) : x.down.1.2 ∈ (EU).smooth := by
  have hx : x.down.1 ∈ (parDom ℂ (EU)).smoothLvl 0 := p1bz_smooth_of_zero F In h322 s j x h
  rw [ScBanach.prod_smoothLvl] at hx
  exact hx.2

/-! ## 2. The points over `a = 0` -/

/-- The radius of the zeros on the fitting tree chart. -/
abbrev p1bzRadF : ℝ := p1bzRad F.C F.hL F.hs0

omit F in
/-- **The object over `a = 0`.** -/
lemma p1bz_obj_zero (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 = 0) :
    (p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x) =
      p1NZeroObjO s (D.hRN s j).zero le_rfl x.down.2 := by
  change p1nfObj s (D.hRN s j) x.down = _
  exact p1nfObj_of_zero s (D.hRN s j) x.down ha0

/-- Over `a = 0`, `L(0, η) = (0, ι η)`. -/
lemma p1bz_L_zero (y : (parDom ℂ (EU)) 0) (ha0 : y.1 = 0) :
    p1gb10L F y = ((0 : Fin sphTree2.k → ℂ), p1gb10ι F 0 y.2) := by
  rw [p1gb10L, p1gtPar_apply]
  refine Prod.ext ?_ rfl
  funext k
  change y.1 = 0
  exact ha0

/-- The section `η` of `N_{s,j}` and of the tree chart over `a = 0`. -/
lemma p1bz_kEta (x : (EU) 0) :
    p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x = ntKEta F.C (p1gb10ι F 0 x) :=
  (p1gb13_kEta F.C F.hE D.hA D.CT.h0 D.CT.hmono D.hDN F.hA F.hδ x).symm

lemma p1bz_norm (x : (EU) 0) : ‖p1gb10ι F 0 x‖ = ‖x‖ :=
  p1gb13_ι_norm F.C F.hE D.hA D.CT.h0 D.CT.hmono D.hDN F.hA F.hδ x

/-- **The first direction over `a = 0`**: on the points of `N_{s,j}` with `a = 0` and
`‖η‖ < p1bzRadF F` (no smoothness of `η`), a holomorphic object is a zero of `p1gb10g`. -/
theorem p1bz_hz0_zero (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bzRadF F)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0) :
    p1gb10g F In h322 s j x = 0 := by
  rw [p1bz_obj_zero In h322 s j x ha0] at h
  change (p1NDom0 s).dbar jStd (p1NMap0 p1NLoc (D.cN s j)
    (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2)) = 0 at h
  rw [p1bz_kEta F] at h
  set y := p1gb10ι F 0 x.down.1.2 with hy
  have hyr : ‖y‖ < p1bzRadF F := by rw [hy, p1bz_norm]; exact hr
  obtain ⟨H, -, -⟩ := p1bzRad_spec F.C F.hL F.hs0 hyr
  have h1 : sphTree2.X.dbar jStd (ntExp ntCentre2 F.C.L (ntKEta F.C y)) = 0 := by
    have h2 := (p1nc_dbar_zero_iff (p1NDom0 s) (D.cN s j) (p1NPre p1NLoc (ntKEta F.C y))).1 h
    have he : ntExp ntCentre2 F.C.L (ntKEta F.C y) = p1NPre p1NLoc (ntKEta F.C y) :=
      (ntbg_exp_two F.C (ntKEta F.C y)).trans (by rw [F.hL])
    exact (congrArg (fun w => sphTree2.X.dbar jStd w) he).trans h2
  have hsec : ntSecF ntCentre2 F.C.L (ntKEta F.C y) = 0 :=
    (ntbg_secF_zero_iff F.C.L _ H.unit).2 h1
  have hrep := H.rep
  rw [hsec] at hrep
  have hN : ntN F.C ntNodeDiscs_centre2 y = 0 := Subtype.ext (hrep.unique isFormRep_zero)
  rw [p1gb13_g_eq_zero_iff, p1gb10G_apply, p1bz_L_zero F _ ha0, ntFillG_zero]
  exact hN

/-- **The second direction over `a = 0`**: on the points of `N_{s,j}` with `a = 0` and
`‖η‖ < p1bzRadF F` (no smoothness of `η`), at a zero of `p1gb10g` whose object has a continuous
`∂̄`, the object is holomorphic.  Off the nodal points `exp_{u₀}(η)` is holomorphic
(`GWMemoir.g5_eq_zero_of_far` with `ntN = 0`); at the nodal points by continuity along the
necks. -/
theorem p1bz_hz1_zero (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bzRadF F) (h : p1gb10g F In h322 s j x = 0)
    (hc : IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd)) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 := by
  rw [p1bz_obj_zero In h322 s j x ha0] at hc ⊢
  change IsContForm (p1NMap0 p1NLoc (D.cN s j)
    (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2)) ((p1NDom0 s).dbar jStd
      (p1NMap0 p1NLoc (D.cN s j) (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2)))
    at hc
  change (p1NDom0 s).dbar jStd (p1NMap0 p1NLoc (D.cN s j)
    (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2)) = 0
  rw [p1bz_kEta F] at hc ⊢
  set y := p1gb10ι F 0 x.down.1.2 with hy
  have hyr : ‖y‖ < p1bzRadF F := by rw [hy, p1bz_norm]; exact hr
  obtain ⟨H, hsm, -⟩ := p1bzRad_spec F.C F.hL F.hs0 hyr
  have hN : ntN F.C ntNodeDiscs_centre2 y = 0 := by
    have h0 : p1gb10G F x.down.1 = 0 := (p1gb13_g_eq_zero_iff F In h322 s j x).1 h
    rw [p1gb10G_apply, p1bz_L_zero F _ ha0, ntFillG_zero] at h0
    exact h0
  have hrep := H.rep
  rw [hN] at hrep
  have hf : ∀ σ : ℝ, _ := fun σ => g5_eq_zero_of_far F.C H.unit H.c1 hrep (ntFi_isFar_zero σ)
  have he : ntExp ntCentre2 F.C.L (ntKEta F.C y) = p1NPre p1NLoc (ntKEta F.C y) :=
    (ntbg_exp_two F.C (ntKEta F.C y)).trans (by rw [F.hL])
  set u := p1NMap0 p1NLoc (D.cN s j) (ntKEta F.C y) with hu
  have hz : ∀ y' : sphTree2.X.S,
      sphTree2.X.dbar jStd (ntExp ntCentre2 F.C.L (ntKEta F.C y)) y' = 0 →
      (p1NDom0 s).dbar jStd u y' = 0 := fun y' h' => by
    rw [he] at h'
    exact (p1nc_dbar_aut_eq_zero_iff (p1NDom0 s) (p1MobAut (D.cN s j)) _ y').2 h'
  have hcont : Continuous u := by
    have h1 : Continuous fun y' => id (ntExp ntCentre2 F.C.L (ntKEta F.C y) y') :=
      ntoc_continuous F.C F.C.L (M := id) contMDiff_id (ntKEta_spec F.C y).1 hsm
    have h2 : Continuous (p1NPre p1NLoc (ntKEta F.C y)) := by
      rw [← he]; exact h1
    exact (p1MobAut (D.cN s j)).smooth_φ.continuous.comp h2
  have hZ := nodeFib_isClosed_zero hcont hc
  funext y'
  rcases F.C.A.cover y' with ⟨i, p, hp, rfl⟩ | ⟨o, rfl | ⟨p, hp, rfl⟩⟩
  · exact hz _ ((hf 0).1 i p hp)
  · have hU : closure (sphTree2.X.polar (F.C.A.hol o) '' Ici (F.C.A.s0 o + 1) ×ˢ {1 / 2}) ⊆
        {y' | (p1NDom0 s).dbar jStd u y' = 0} := closure_minimal (by
      rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      exact hz _ ((hf (q.1 + 1)).2 o q hq (by linarith))) hZ
    refine hU (mem_closure_of_tendsto (f := fun t : ℝ => sphTree2.X.polar (F.C.A.hol o) (t, 1 / 2))
      (b := atTop) ?_ ?_)
    · have ht : Tendsto (fun t : ℝ => (F.C.A.hol o).symm (expPolar (t, 1 / 2))) atTop
          (𝓝 ((F.C.A.hol o).symm 0)) :=
        ((F.C.hG.smooth_symm o).continuous.tendsto 0).comp nodeFib_tendsto_expPolar
      rw [nodeFib_polar_symm_zero (A := F.C.A) o] at ht
      exact ht
    · filter_upwards [eventually_ge_atTop (F.C.A.s0 o + 1)] with t ht
      exact ⟨(t, 1 / 2), ⟨ht, rfl⟩, rfl⟩
  · exact hz _ ((hf (p.1 + 1)).2 o p hp (by linarith))

end N

end GWMemoir
