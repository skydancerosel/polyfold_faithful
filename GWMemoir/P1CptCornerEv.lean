import GWMemoir.P1CptCover
import GWMemoir.P1NFamObj

/-!
# The inversion on `N_s` and the evaluation of the chart at `η = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
§3.1 (Definition 3.9, p. 70), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  The inversion on `N_s`
(`p1cpt_N_invert`) gives, for values `p1cptNP s p = (p_k, p_i, p_j)` in `P1cptNGood e_m`, the
gluing parameter `a` and the Möbius main map `G = M_c`, `c = (p_k, e_m, q)`.  The chart `N_s` at
the centre `c` evaluates a point `(a', η)` of its set `O` through `p1nfEv s c η`
(`p1nfObj_ev`: the values of `M_c ∘ exp_{u₀}(η)` at the marked points of the nodal domain, for
every `a'`).  At `η = 0` this is `p_k` at the label of the main sphere and `q` at the two ghost
labels (`p1nfEv_centre`).

* **`p1ccn_N_ev_zero`**: `p1nfEv s c 0` is the configuration `p` iff the inverted gluing
  parameter is `a = 0` (equivalently `p_i = p_j`, and then `q = p_i = p_j`).
* **`p1ccn_N_obj_ev_zero`**: the same for the marked values of the chart objects
  `p1nfObj s h x` at every point `x = (a', 0)` of `O`.

So at `η = 0` the configurations with `a ≠ 0` are not the marked values of a chart object at
the centre `c`: their ghost values `G(χ⁻¹ c(a)) ≠ G(χ⁻¹(-i c(a)))` are carried by the ghost part
of the section, the cut-off reading of `w ↦ G(c(a)/w)`, which is not constructed here.  The same
holds on `T_λ` and on the corner charts, where all three marked values, resp. the two ghost
values, are equal at `η = 0` while the inversion domains have `a ≠ 0`, resp. `a₁ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

lemma p1ccn_ghost_ne_main (s : Fin 3) (k : Fin 2) : p1NGhost s k ≠ p1NMain s := by
  fin_cases s <;> fin_cases k <;> decide

/-- **The inverted centre** `c = (p_k, e_m, q)` of `N_s`. -/
def p1ccnNCentre {s m : Fin 3} {p : S2 × S2 × S2} (hp : P1cptNGood (pt m) (p1cptNP s p)) :
    p1Conf3 :=
  ⟨((p1cptNP s p).1, pt m, p1cptNQ (pt m) (p1cptNP s p)), (p1cpt_N_invert hp).2.1⟩

/-- **`p1ccn_N_ev_zero`**: the evaluation `p1nfEv s c 0` of the chart `N_s` at the inverted
centre `c` and `η = 0` is the configuration `p` iff the inverted gluing parameter is `0`. -/
theorem p1ccn_N_ev_zero {s m : Fin 3} {p : S2 × S2 × S2} (hp : P1cptNGood (pt m) (p1cptNP s p)) :
    (∀ i, p1nfEv hA δ h0 hmono hD s (p1ccnNCentre hp) 0 i = p1cptV p i) ↔
      p1cptNA (pt m) (p1cptNP s p) = 0 := by
  obtain ⟨-, hQ, -, -, h1, -, h0', -⟩ := p1cpt_N_invert hp
  have hev := fun i => p1nfEv_centre (hA := hA) (δ := δ) (h0 := h0) (hmono := hmono) (hD := hD)
    s (p1ccnNCentre hp) i
  have g0 := hev (p1NGhost s 0)
  have g1 := hev (p1NGhost s 1)
  rw [if_neg (p1ccn_ghost_ne_main s 0)] at g0
  rw [if_neg (p1ccn_ghost_ne_main s 1)] at g1
  constructor
  · intro h
    rw [h0']
    have e0 := (h (p1NGhost s 0)).symm.trans g0
    have e1 := (h (p1NGhost s 1)).symm.trans g1
    exact e1.trans e0.symm
  · intro ha i
    have hq : p1cptNQ (pt m) (p1cptNP s p) = (p1cptNP s p).2.1 := by
      rw [ha, nodeDef212_cc_zero, nodeSa_chi_symm_zero, (p1cpt_mob_pt _ hQ).2.2] at h1
      exact h1
    have hji := h0'.1 ha
    rcases p1nf_label_cases s i with rfl | rfl | rfl
    · rw [hev, if_pos rfl]; rfl
    · rw [g0]; exact hq
    · rw [g1]; exact hq.trans hji.symm

variable {hA δ h0 hmono hD} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ}
  {hβ : Neck.IsCutoff β}

/-- **`p1ccn_N_obj_ev_zero`**: at every point `x = (a', 0)` of the set `O` of the chart `N_s` at
the inverted centre `c`, the marked values of the chart object are the configuration `p` iff the
inverted gluing parameter is `0`. -/
theorem p1ccn_N_obj_ev_zero {s m : Fin 3} {p : S2 × S2 × S2}
    (hp : P1cptNGood (pt m) (p1cptNP s p)) {r : ℝ}
    (h : P1NFRad hA δ h0 hmono hD (p1ccnNCentre hp) r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (hx : x.1.2 = 0) :
    (∀ i, (p1nfObj s h x).u ((p1nfObj s h x).dom.marked i) = p1cptV p i) ↔
      p1cptNA (pt m) (p1cptNP s p) = 0 := by
  rw [← p1ccn_N_ev_zero hA δ h0 hmono hD hp]
  refine forall_congr' fun i => ?_
  rw [p1nfObj_ev s h x i, hx]

end GWMemoir
