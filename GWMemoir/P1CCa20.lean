import GWMemoir.P1CCa19
import GWMemoir.P1Inp36

/-!
# The corner charts near two nodes: the splicing projection

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.5 (the splicing
projections) and Section 3, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`p1cc_gl01_proj`**: the splicing projection keeps the glued map of type `01`;
* **`P1ccRel.proj`**: the relation `P1ccRel` holds for `x'` if and when it holds for `π_{a'} x'`:
  the relation passes from a section to its projection;
* `p1ccPrj`, `p1ccPrj_smooth`: the point `(a', π_{a'} X)` along sc-smooth `a'`, `X`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist glue)

section Proj

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β)

include h1 in
/-- **The splicing projection keeps the glued map of type `01`** (`a₁ = 0`, `a₂ ≠ 0`), on the
second sphere. -/
theorem p1cc_gl01_proj {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) (ha₁ : a.1 = 0) (ha₂ : a.2 ≠ 0)
    (v : (ntEuSc C) 0) (w : S2) :
    p1NGl β a.2 (p1cgW2 (p1ccUx (ntProj C hβ (p1ccrPar a) v))) w =
      p1NGl β a.2 (p1cgW2 (p1ccUx v)) w := by
  have ha₂h : ‖a.2‖ < 1 / 2 := p1ci_half₂ C ha
  by_cases hd : nodeSa_disc w
  · have e := fun x : (ntEuSc C) 0 => p1cg01_neck (p1cgRead_loc (ntocEta C x)) β a.2 (gwIso_R w)
    simp only [p1cgGl01_inr, gwIso_R_R] at e
    refine (e _).trans (Eq.trans ?_ (e _).symm)
    congr 1
    obtain ⟨hc, hm, hr, -⟩ := ntocEta_spec C v
    obtain ⟨hc', hm', hr', -⟩ := ntocEta_spec C (ntProj C hβ (p1ccrPar a) v)
    have hg := p1ij_glue_proj C hβ (p1ci_norm_par C ha) (j := p1ccrGG) ha₂ v hc hc' hm hm' hr hr'
    rw [p1ci_pair1 C h1, p1ci_pair1 C h1] at hg
    exact p1ij_G_eq hβ ha₂ ha₂h hg hd fun z hz _ => p1ij_offC C h1 hβ a v (Or.inr hz)
  · have hfar : w = -pt 2 ∨ Real.exp (-Real.pi * glLength a.2) ≤ ‖nodeU_chart w‖ := by
      by_cases hn : w = -pt 2
      · exact Or.inl hn
      · exact Or.inr ((p1cg_exp_le ha₂ ha₂h).trans (not_le.1 fun h => hd ⟨hn, h⟩).le)
    rw [p1cg_gl_far hβ a.2 _ hfar, p1cg_gl_far hβ a.2 _ hfar]
    change p1ccUx _ (NTSph.comp chain3.k 1 (rotS ntFlip w)) =
      p1ccUx _ (NTSph.comp chain3.k 1 (rotS ntFlip w))
    rw [p1ccUx_gh _ (by decide), p1ccUx_gh _ (by decide)]
    congr 1
    refine p1ij_off C h1 hβ a v fun j hj hy => ?_
    rcases p1ij_node_cases C h1 j with rfl | rfl
    · exact hj ha₁
    · rcases p1ij_mem_caps1 C h1 hy with h | h
      · rw [p1cg_flip_flip] at h; exact hd h.2
      · exact absurd h.1 (by decide)

include h1 in
/-- **The relation of the maps passes to the splicing projection.** -/
theorem P1ccRel.proj {g DA DB DC E : S2 → S2} {a a' : ℂ × ℂ} {u : chain3.X.S → S2}
    {x' : (ntEuSc C) 0} (H : P1ccRel β g DA DB DC E a a' u (p1ccUx x')) (ha' : ‖a'‖ < ntSpA1 C)
    (z1 : a'.1 = 0 ↔ a.1 = 0) (z2 : a'.2 = 0 ↔ a.2 = 0) :
    P1ccRel β g DA DB DC E a a' u (p1ccUx (ntProj C hβ (p1ccrPar a') x')) where
  A h y := by
    refine Eq.trans ?_ (H.A h y)
    rw [p1ccUx_A, p1ccUx_A]
    congr 2
    refine p1ij_off C h1 hβ a' x' fun j hj hy => ?_
    rcases p1ij_node_cases C h1 j with rfl | rfl
    · exact hj (z1.2 h)
    · rcases p1ij_mem_caps1 C h1 hy with h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
  B h h' y := by
    have e : a' = 0 := Prod.ext (z1.2 h) (z2.2 h')
    rw [e, map_zero, ntProj_zero]
    exact H.B h h' y
  C h y := by
    refine Eq.trans ?_ (H.C h y)
    rw [p1ccUx_gh _ (by decide), p1ccUx_gh _ (by decide), p1ij_offC C h1 hβ a' x' (Or.inl (z2.2 h))]
  AB h h' w := (p1ij_gl10_proj C h1 hβ ha' (fun e => h (z1.1 e)) x' (z2.2 h') (Sum.inl w)).trans
    (H.AB h h' w)
  BC h h' w := (p1cc_gl01_proj C h1 hβ ha' (z1.2 h) (fun e => h' (z2.1 e)) x' w).trans
    (H.BC h h' w)
  ABC h h' w := (p1ij_gl11_proj C h1 hβ ha' (fun e => h (z1.1 e)) x' (fun e => h' (z2.1 e)) w).trans
    (H.ABC h h' w)

/-- **The point `(a', π_{a'} X)`** of parameters `q = (a₁', a₂', A, B)` and a section `X`. -/
def p1ccPrj (q : ℂ × p1ccPar) (X : (ntEuSc C) 0) : (parDom (ℂ × ℂ) (ntEuSc C)) 0 :=
  ((q.1, q.2.1), ntProj C hβ (p1ccrPar (q.1, q.2.1)) X)

/-- The map `(a', X) ↦ (a', π_{a'} X)` is sc-smooth along sc-smooth data. -/
theorem p1ccPrj_smooth {S : ScBanach} {V : Set (S 0)} (hV : IsOpen V) {q : S 0 → ℂ × p1ccPar}
    (hq : IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) V q) {X : S 0 → (ntEuSc C) 0}
    (hX : IsScSmooth V X) (hb : ∀ s ∈ V, ‖((q s).1, (q s).2.1)‖ < ntSpA1 C) :
    IsScSmooth (F := parDom (ℂ × ℂ) (ntEuSc C)) V fun s => p1ccPrj C hβ (q s) (X s) := by
  have hVd := p1nsi_isScDomain hV
  have e1 : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) V fun s => ((q s).1, (q s).2.1) :=
    p1cc_sm_comp (f := fun q : ℂ × p1ccPar => (q.1, q.2.1)) (by fun_prop) hV hq
  have e2 : IsScSmooth (F := ScBanach.const (Fin chain3.k → ℂ)) V
      fun s => p1ccrPar ((q s).1, (q s).2.1) :=
    p1cc_sm_comp (f := fun a : ℂ × ℂ => p1ccrPar a)
      (p1ccrPar.toContinuousLinearEquiv.contDiff) hV e1
  have e3 : IsScSmooth (F := parDom (Fin chain3.k → ℂ) (ntEuSc C)) V
      fun s => (p1ccrPar ((q s).1, (q s).2.1), X s) := e2.scPair hVd hX
  have hU : IsScDomain (parDom (Fin chain3.k → ℂ) (ntEuSc C))
      (parU (Fin chain3.k → ℂ) (ntEuSc C) (ntSpA1 C)) := isScDomain_parU
  have e4 := (ntProj_isScSmooth C hβ).comp hVd hU e3 fun s hs => by
    change ‖p1ccrPar ((q s).1, (q s).2.1)‖ < ntSpA1 C
    rw [LinearIsometryEquiv.norm_map]; exact hb s hs
  exact e1.scPair hVd e4

end Proj

end GWMemoir
