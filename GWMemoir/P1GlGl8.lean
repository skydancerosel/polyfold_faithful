import GWMemoir.P1GlGl7
import GWMemoir.P1NSmTo1
import GWMemoir.P1TSmTo1
import GWMemoir.P1CornerRegSph

/-!
# The glued points of the gluing charts are represented at smooth centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for the family `P1GData2`
(`GWMemoir.P1Glob2Data`) and the reduction of `GWMemoir.P1GlGl5`.

## Maps of the local form `T ∘ g`

The regularity of the glued maps is proved in the local form `P1NGluLocal`
(`GWMemoir.P1NGluReg`): near each point `w = T ∘ g`, `g` of local class `H³`, `T` smooth.

* **`p1g8_sobInvHloc_of_local`**: the local form gives `ι ∘ w` of local class `H³` in `ℝ³`;
* **`p1g8_rep_of_local`**: a stable map with a domain isomorphism `φ : dom α ≅ sphere3` whose
  map read on `sphere3` has the local form at every point is represented at a smooth centre
  (`p1g7_rep_of_sobInv`), with any prescribed weights.

## The ghost-bubble charts

Over `a ≠ 0` the object of `N_s` at `x = (a, η)` is `(S², w(a))` with the glued map
`u_x = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` (`p1nstU`), and `M_{W(a)}⁻¹` is a domain isomorphism with
`sphere3` (`p1nstDomIso`).  The map read on `sphere3` is `u_x ∘ M_{W(a)}`; it has the local form
at every point (`p1NGlu_local`, moved by the diffeomorphism `M_{W(a)}`).

* **`p1g8_rep_sph`**: a stable map on a marked sphere `(S², w)` whose map has the local form at
  every point is represented at a smooth centre (domain isomorphism `M_W⁻¹`);
* **`p1g8_N_rep`**: every object of `N_s` over `a ≠ 0` is represented at a smooth centre;
* **`p1g8_T_rep`**: the same for the charts at `D₁₂₃` over `a ≠ 0` (domain the marked sphere of
  the three marked points of the ghost, map `u_x`, `GWMemoir.P1TSmTo1`);
* **`p1g8_C_rep`**: the same for the corner charts over `a₁, a₂ ≠ 0` (map
  `M_κ ∘ ⊕_{a₂}(⊕_{a₁}(…))`, local form by `p1cr_loc11`, `GWMemoir.P1CSmTo1`).

## The family `P1GData2`

* **`p1g8_cRepOn_N`**, **`p1g8_cRepOn_T`**, **`p1g8_cRepOn_C`**: `P1g2CRepOn` on `{a ≠ 0}` for
  `N_{s,j}` and `T_j`, on `{a₁ ≠ 0, a₂ ≠ 0}` for `C_{s,j}`;
* `p1g8_NNGl`, `p1g8_TTGl`, `p1g8_TCGl`: the glued parts of `offNN`, `offTT`, `offTC` from the
  per-chart conditions `P1g2CChartsOff` alone; **`p1g8_offNN`**, **`p1g8_offTT`**,
  **`p1g8_offTC`**: the fields from their parts over `a = 0` and the per-chart conditions
  (`GWMemoir.P1GlGl5`).

## Witness

`p1g8_local_id`: the identity of `S²` has the local form at every point; with it
`p1g8_rep_of_local` applies to `(sphere3, id)` (`p1g8_rep_id`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Maps of the local form -/

section Local

/-- **The local form gives local `H³` in `ℝ³`**: if `w = T ∘ g` near `x` with `g` of local class
`H³` and `T` smooth, then `ι ∘ w` is of local class `H³` at `x`. -/
theorem p1g8_sobInvHloc_of_local {w : S2 → S2} {x : S2} (h : P1NGluLocal w x) :
    SobInvHloc 3 (fun y => ((w y : S2) : E3)) x := by
  obtain ⟨g, T, U, O, hU, hgU, hT, hO, hxO, -, hs, he⟩ := h
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  have hκc : Continuous κ.symm := p1g7_continuous_symm x
  have hκx : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hgz : (g ∘ κ.symm) (κ x) ∈ U := by
    simp only [Function.comp_apply, hκx]; exact hgU
  have hT' : ∀ v ∈ U, ContDiffAt ℝ ∞ (fun v => ((T v : S2) : E3)) v := fun v hv => by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun v => ((T v : S2) : E3)) v :=
      (p1g6_contMDiff_coe (T v)).comp v ((hT v hv).contMDiffAt (hU.mem_nhds hv))
    exact h1.contDiffAt
  have hc := nodeQH_sobInvAt_comp (le_refl 3) hs hU hgz hT'
  refine hc.congr ?_
  have hev : ∀ᶠ v in 𝓝 (κ x), κ.symm v ∈ O :=
    hκc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [hκx]; exact hxO))
  filter_upwards [hev] with v hv
  simp only [Function.comp_apply]
  rw [he _ hv]

variable {d : ℝ}

/-- **A stable map on `sphere3` of the local form is represented at a smooth centre**, with any
prescribed weights. -/
theorem p1g8_rep_of_local {α : StableMap omS2 3 3 d} (φ : α.dom.Iso sphere3) {w : S2 → S2}
    (hw : ∀ x, w (φ.φ x) = α.u x) (hl : ∀ y, P1NGluLocal w y)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ (C : P1ggCentre) (R : ℝ) (z : p1ggcO C.W R), C.δ = δ ∧ p1ggcRep C R α z :=
  p1g7_rep_of_sobInv φ hw (fun y => p1g8_sobInvHloc_of_local (hl y)) δ h0 hmono

/-- **Witness**: the identity of `S²` has the local form at every point
(`g` = the chart at the point, `T` = its inverse). -/
theorem p1g8_local_id (x : S2) : P1NGluLocal (fun y : S2 => y) x := by
  refine ⟨extChartAt 𝓘(ℝ, E2) x, (extChartAt 𝓘(ℝ, E2) x).symm, univ,
    (extChartAt 𝓘(ℝ, E2) x).source, isOpen_univ, trivial, ?_, isOpen_extChartAt_source x,
    mem_extChartAt_source x, continuousOn_extChartAt x, ?_, fun y hy => ?_⟩
  · intro v _
    exact ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (by rw [S2_target]; trivial))).contMDiffWithinAt
  · exact p1ng_sobInvHloc_of_smooth (isOpen_extChartAt_source x)
      (by rw [extChartAt_source 𝓘(ℝ, E2)]; exact contMDiffOn_extChartAt (n := ∞))
      (mem_extChartAt_source x)
  · exact ((extChartAt 𝓘(ℝ, E2) x).left_inv hy).symm

/-- **Witness for `p1g8_rep_of_local`**: a stable map whose domain isomorphism with `sphere3`
carries its map to the identity (for instance `(sphere3, id)`) satisfies the hypotheses with
`w = id`. -/
theorem p1g8_rep_id {α : StableMap omS2 3 3 d} (φ : α.dom.Iso sphere3)
    (hφ : ∀ x, φ.φ x = α.u x) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ (C : P1ggCentre) (R : ℝ) (z : p1ggcO C.W R), C.δ = δ ∧ p1ggcRep C R α z :=
  p1g8_rep_of_local φ (w := fun y => y) hφ p1g8_local_id δ h0 hmono

/-- **A stable map on a marked sphere `(S², w)` whose map has the local form at every point is
represented at a smooth centre**: the domain isomorphism is `M_W⁻¹`, `W` the triple `w`, and the
map read on `sphere3` is `U ∘ M_W`. -/
theorem p1g8_rep_sph {α : StableMap omS2 3 3 d} {w : Fin 3 → S2} {hw : Injective w}
    (hd : α.dom = p1nmSph w hw) {U : S2 → S2} (hu : HEq α.u U) (W : p1Conf3)
    (hW : ∀ i, p1Pt W i = w i) (hl : ∀ y, P1NGluLocal U y) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ (C : P1ggCentre) (R : ℝ) (z : p1ggcO C.W R), C.δ = δ ∧ p1ggcRep C R α z := by
  have hl' : ∀ y, SobInvHloc 3 (fun y => ((U y : S2) : E3)) y := fun y =>
    p1g8_sobInvHloc_of_local (hl y)
  clear hl
  obtain ⟨dom, u, _, _, _, _, _, _⟩ := α
  dsimp only at hd hu
  subst hd
  have e := eq_of_heq hu
  subst e
  refine p1g7_rep_of_sobInv (p1nstDomIso (w := w) _ hW) (w := fun y : S2 => u (p1Mob W y))
    (fun x' => ?_) (fun y => ?_) δ h0 hmono
  · exact congrArg u (p1Mob_p1MobInv W x')
  · set Φ := p1MAutDiffeo (p1MobAut W) with hΦ
    have hs := hl' (Φ y)
    have e : (fun y : S2 => ((u (p1Mob W y) : S2) : E3)) =
        (fun y : S2 => ((u y : S2) : E3)) ∘ Φ := rfl
    rw [e]
    exact p1ng_sobInvHloc_comp_diffeo Φ hs

end Local

/-! ## 2. The ghost-bubble charts -/

section N

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The glued map of `N_s` has the local form at every point** of the sphere model. -/
theorem p1g8_N_local (h : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) (y : S2) :
    P1NGluLocal (p1nstU c β x) y := by
  have half := p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x
  have hadm := h.glu x.1.2 ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).2.2
  obtain ⟨ζ, hN⟩ := hadm.neck
  exact p1NGlu_local hβ p1NLoc_affine c ha0 half (p1ng_small_of p1nf_small ha0 half) hN
    hadm.main y

/-- **Every object of `N_s` over `a ≠ 0` is represented at a smooth centre**, with any prescribed
weights `δ'`. -/
theorem p1g8_N_rep (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0)
    (hmono' : StrictMono δ') :
    ∃ (C : P1ggCentre) (R : ℝ) (z : p1ggcO C.W R), C.δ = δ' ∧ p1ggcRep C R (p1nfObj s h x) z := by
  have hW := p1Pt_p1nstW s ha0 (p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x)
  rw [p1nfObj_of_ne s h x ha0]
  set W := p1nstWx s x ha0
  refine p1g7_rep_of_sobInv (p1nstDomIso (w := nodeSa_marked x.1.1 ∘ p1NLab s) _ hW)
    (w := fun y => p1nstU c β x (p1Mob W y)) (fun x' => ?_) (fun y => ?_) δ' h0' hmono'
  · exact congrArg (p1nstU c β x) (p1Mob_p1MobInv W x')
  · set Φ := p1MAutDiffeo (p1MobAut W) with hΦ
    have hs := p1g8_sobInvHloc_of_local (p1g8_N_local h x ha0 (Φ y))
    have e : (fun y : S2 => ((p1nstU c β x (p1Mob W y) : S2) : E3)) =
        (fun y : S2 => ((p1nstU c β x y : S2) : E3)) ∘ Φ := rfl
    rw [e]
    exact p1ng_sobInvHloc_comp_diffeo Φ hs

/-- **Every object of a chart at `D₁₂₃` over `a ≠ 0` is represented at a smooth centre**: its
domain is the marked sphere of the three marked points of the ghost, and its map is the glued
map `u_x` of the ghost-bubble chart. -/
theorem p1g8_T_rep {l κ : ℂ} (h : P1TripLam l κ) (hR : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0)
    (hmono' : StrictMono δ') :
    ∃ (C : P1ggCentre) (R : ℝ) (z : p1ggcO C.W R), C.δ = δ' ∧
      p1ggcRep C R (p1TripObjF h hR x) z :=
  p1g8_rep_sph ((p1TripObjF_dom_ne h hR x ha0).trans (p1TripDomSaF_eq_sph _ _ h))
    (p1TripObj_ne_dom_u h hR x ha0).2 _ (p1Pt_p1tstW ha0 (p1to_half x) h)
    (p1g8_N_local hR x ha0) δ' h0' hmono'

end N

/-! ## 3. The corner charts -/

section Corner

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} {β : ℝ → ℝ}

/-- **Every object of a corner chart over `a₁, a₂ ≠ 0` is represented at a smooth centre**: its
domain is the marked sphere of `W_C(a₁, a₂)` and its map is `M_κ ∘ ⊕_{a₂}(⊕_{a₁}(…))`, which has
the local form at every point (`p1cr_loc11`). -/
theorem p1g8_C_rep (hR : P1coRad C κ r) (hβ : IsCutoff β) (τ : Equiv.Perm (Fin 3))
    (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0)
    (hmono' : StrictMono δ') :
    ∃ (C' : P1ggCentre) (R : ℝ) (z : p1ggcO C'.W R), C'.δ = δ' ∧
      p1ggcRep C' R (p1CObjF hR hβ q τ) z := by
  have hη : P1crSmall C (ntocEta C q.1.2) := (hR.adm q.1.2 (p1co_lt q)).small
  have hl : ∀ y, P1NGluLocal (p1cstU C κ β q.1) y := fun y =>
    p1cr_loc_comp_left (f := p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C q.1.2)) β q.1.1.1 q.1.1.2)
      (contMDiff_p1Mob_left κ) (p1cr_loc11 hη hβ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) y)
  exact p1g8_rep_sph (p1cst_obj_ne hR hβ τ q h₁ h₂).1 (p1cst_obj_ne hR hβ τ q h₁ h₂).2
    (p1cstWq τ q h₁ h₂) (p1Pt_p1cstWc τ _ _) hl δ' h0' hmono'

end Corner

/-! ## 3. The family -/

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The glued points of `N_{s,j}` are represented at smooth centres**: `P1g2CRepOn` on
`{a ≠ 0}`. -/
theorem p1g8_cRepOn_N (s : Fin 3) (j : Fin nN) :
    P1g2CRepOn D (.N s j) {q | p1g2NA D s j q ≠ 0} := fun q hq _ => by
  obtain ⟨C, R, z, -, hz⟩ := p1g8_N_rep (hβ := Neck.isCutoff_stdCutoff) s (D.hRN s j) q.down hq
    D.δs D.h0s D.hmonos
  exact ⟨C, R, z, hz⟩

/-- **The glued part of `offNN` from the per-chart conditions alone.** -/
theorem p1g8_NNGl {s : Fin 3} {j j' : Fin nN} (H : P1g2CChartsOff D (.N s j))
    (H' : P1g2CChartsOff D (.N s j')) : P1g2NNGl D s j j' :=
  p1g2_NNGl_of_cCharts D (p1g8_cRepOn_N D s j) H H'

/-- **`offNN` from its part over `a = 0` and the per-chart conditions.** -/
theorem p1g8_offNN {s : Fin 3} {j j' : Fin nN} (H0 : P1g2NNZero D s j j')
    (H : P1g2CChartsOff D (.N s j)) (H' : P1g2CChartsOff D (.N s j')) :
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) :=
  p1g2_offNN_of_cCharts D H0 (p1g8_cRepOn_N D s j) H H'

/-- **The glued points of `T_j` are represented at smooth centres**: `P1g2CRepOn` on
`{a ≠ 0}`. -/
theorem p1g8_cRepOn_T (j : Fin nT) : P1g2CRepOn D (.T j) {q | p1g2A D j q ≠ 0} :=
  fun q hq _ => by
    obtain ⟨C, R, z, -, hz⟩ := p1g8_T_rep (p1tuLam (D.hΛT j) (p1t1In q.down)) (D.hRT j)
      (p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff q.down) hq D.δs D.h0s D.hmonos
    exact ⟨C, R, z, hz⟩

/-- **The glued part of `offTT` from the per-chart conditions alone.** -/
theorem p1g8_TTGl {j j' : Fin nT} (H : P1g2CChartsOff D (.T j))
    (H' : P1g2CChartsOff D (.T j')) : P1g2TTGl D j j' :=
  p1g2_TTGl_of_cCharts D (p1g8_cRepOn_T D j) H H'

/-- **The glued part of `offTC` from the per-chart conditions alone.** -/
theorem p1g8_TCGl {j : Fin nT} {s : Fin 3} {j' : Fin nC} (H : P1g2CChartsOff D (.T j))
    (H' : P1g2CChartsOff D (.C s j')) : P1g2TCGl D j s j' :=
  p1g2_TCGl_of_cCharts D (p1g8_cRepOn_T D j) H H'

/-- **`offTT` from its part over `a = 0` and the per-chart conditions.** -/
theorem p1g8_offTT {j j' : Fin nT} (H0 : P1g2TTZero D j j') (H : P1g2CChartsOff D (.T j))
    (H' : P1g2CChartsOff D (.T j')) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)) :=
  p1g2_offTT_of_cCharts D H0 (p1g8_cRepOn_T D j) H H'

/-- **`offTC` from its part over `a = 0` and the per-chart conditions.** -/
theorem p1g8_offTC {j : Fin nT} {s : Fin 3} {j' : Fin nC} (H0 : P1g2TCZero D j s j')
    (H : P1g2CChartsOff D (.T j)) (H' : P1g2CChartsOff D (.C s j')) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)) :=
  p1g2_offTC_of_cCharts D H0 (p1g8_cRepOn_T D j) H H'

/-- **The glued points of `C_{s,j}` are represented at smooth centres**: `P1g2CRepOn` on
`{a₁ ≠ 0, a₂ ≠ 0}`. -/
theorem p1g8_cRepOn_C (s : Fin 3) (j : Fin nC) :
    P1g2CRepOn D (.C s j) {q | (p1cuPt q.down).1.1.1 ≠ 0 ∧ (p1cuPt q.down).1.1.2 ≠ 0} :=
  fun q hq _ => by
    obtain ⟨C, R, z, -, hz⟩ := p1g8_C_rep (D.hRC s j) Neck.isCutoff_stdCutoff (p1cdTau s)
      (p1cuPt q.down) hq.1 hq.2 D.δs D.h0s D.hmonos
    exact ⟨C, R, z, hz⟩

end Glob

end GWMemoir
