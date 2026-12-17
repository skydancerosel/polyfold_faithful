import GWMemoir.P1NMark
import GWMemoir.P1NodeGlue

/-!
# The objects over `a = 0` of the ghost-bubble charts, for any marking

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.4
(pp. 3–4), Definition 3.1 (p. 63) and Definition 3.9 (p. 70), on the nodal domain `twoSpheres`
(main sphere `inl`, ghost sphere `inr`, node `inl e₂ ∼ inr e₂`).  The regularity `P1NReg0` and
the area facts `P1NArea0` of `GWMemoir.P1NodeGlue` see only the surface and the node, so the
object `(twoSpheres, u)` exists for every marking `z` which is injective, misses the node, and
leaves the ghost sphere stable (the main sphere carries positive area).

## What is formalized

* `P1NMarkAdm z`: the conditions on `z : Fin n → twoSpheres.S`; `P1NMarkAdm.of_ghost_two`: two
  distinct new marked points on the ghost sphere, off the node, suffice.
* **`p1NObjM d u z hz hr har`**: the stable map `(twoSpheres, z, u)` with `n` marked points;
  `p1NObj4_eq_p1NObjM` (`p1NObj4` is the instance `z = markedTwo`) and `p1NObj0_eq_p1NObjM`
  (the object of the stratum `s` is the instance `z = markedTwo ∘ p1NLab s`), both `rfl`.
* `p1nmFive w`: the five-point marking `inl e₀, inl e₁` on the main sphere and
  `inr e₀, inr (-e₂), inr w` on the ghost sphere; `p1nmFive_adm` for `w ∉ {e₀, -e₂, e₂}`, and
  no component is then unstable (`p1nmFive_not_unstable`).  Witness `w = e₁`, and the object
  `p1nmFiveCentre c` at each centre `u_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Markings of the nodal domain -/

/-- A point of `twoSpheres` misses the nodal pair iff it is neither nodal point. -/
lemma p1nm_notMem_node_iff (x : S22) :
    (∀ p ∈ twoSpheres.nodes, x ∉ p) ↔ x ≠ Sum.inl (pt 2) ∧ x ≠ Sum.inr (pt 2) := by
  constructor
  · intro h
    exact ⟨fun e => h _ rfl (e ▸ Sym2.mem_mk_left _ _),
      fun e => h _ rfl (e ▸ Sym2.mem_mk_right _ _)⟩
  · rintro ⟨h1, h2⟩ p hp hx
    obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
    rcases Sym2.mem_iff.1 hx with e | e
    · exact h1 e
    · exact h2 e

/-- **The admissible markings of the nodal domain**: injective, off the node, and the ghost
sphere stable for the new marking. -/
structure P1NMarkAdm {n : ℕ} (z : Fin n → S22) : Prop where
  inj : Injective z
  not_nodal : ∀ i, ∀ p ∈ twoSpheres.nodes, z i ∉ p
  ghost : ∀ y : S2, ¬ (twoSpheres.setMarked z inj not_nodal).IsUnstableComponent (Sum.inr y)

variable {n : ℕ}

/-- **Two distinct new marked points on the ghost sphere, off the node, make it stable.** -/
theorem P1NMarkAdm.of_ghost_two {z : Fin n → S22} (hinj : Injective z)
    (hn : ∀ i, ∀ p ∈ twoSpheres.nodes, z i ∉ p) {i j : Fin n} {a b : S2}
    (hi : z i = Sum.inr a) (hj : z j = Sum.inr b) (hab : a ≠ b) (ha : a ≠ pt 2)
    (hb : b ≠ pt 2) : P1NMarkAdm z where
  inj := hinj
  not_nodal := hn
  ghost y := twoSpheres.setMarked_not_unstable_of_three z hinj hn (Sum.inr y) (Sum.inr a)
    (Sum.inr b) (Sum.inr (pt 2)) (fun e => hab (Sum.inr_injective e))
    (fun e => ha (Sum.inr_injective e)) (fun e => hb (Sum.inr_injective e))
    ⟨Or.inl ⟨i, hi⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inl ⟨j, hj⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩, inr_mem_connectedComponent y _⟩

/-- **The nodal domain with the marking `z`.** -/
def p1NDomM (z : Fin n → S22) (hz : P1NMarkAdm z) : NodalSurface n :=
  twoSpheres.setMarked z hz.inj hz.not_nodal

/-- The marking of `twoSpheres` is admissible. -/
theorem p1nmAdm4 : P1NMarkAdm markedTwo where
  inj := markedTwo_injective
  not_nodal := twoSpheres.marked_not_nodal
  ghost y := twoSpheres_not_unstable (Sum.inr y)

/-- The marking of the stratum `s` is admissible. -/
theorem p1nmAdmLab (s : Fin 3) : P1NMarkAdm (markedTwo ∘ p1NLab s) where
  inj := markedTwo_injective.comp (p1NLab s).injective
  not_nodal i := twoSpheres.marked_not_nodal (p1NLab s i)
  ghost y := p1NDom0_not_unstable_inr s y

theorem p1NDomM_markedTwo : p1NDomM markedTwo p1nmAdm4 = twoSpheres := rfl

theorem p1NDom0_eq_p1NDomM (s : Fin 3) :
    p1NDom0 s = p1NDomM (markedTwo ∘ p1NLab s) (p1nmAdmLab s) := rfl

/-! ## 2. The objects -/

/-- **The object `(twoSpheres, z, u)` over `a = 0`** for an admissible marking `z`: a stable
map of class `(3, d)` with `n` marked points. -/
def p1NObjM (d : ℝ) (u : twoSpheres.S → S2) (z : Fin n → S22) (hz : P1NMarkAdm z)
    (hr : P1NReg0 d u) (har : P1NArea0 u) : StableMap omS2 n 3 d :=
  (p1NObj4 d u hr har).setMarked z hz.inj hz.not_nodal fun x h => by
    rcases x with y | y
    · exact har.main y
    · exact absurd h (hz.ghost y)

variable (d : ℝ) (u : twoSpheres.S → S2) (hr : P1NReg0 d u) (har : P1NArea0 u)

@[simp] lemma p1NObjM_u (z : Fin n → S22) (hz : P1NMarkAdm z) :
    (p1NObjM d u z hz hr har).u = u := rfl

lemma p1NObjM_dom (z : Fin n → S22) (hz : P1NMarkAdm z) :
    (p1NObjM d u z hz hr har).dom = p1NDomM z hz := rfl

lemma p1NObjM_marked (z : Fin n → S22) (hz : P1NMarkAdm z) (i : Fin n) :
    (p1NObjM d u z hz hr har).dom.marked i = z i := rfl

/-- **`p1NObj4` is the instance `z = markedTwo`.** -/
theorem p1NObj4_eq_p1NObjM : p1NObj4 d u hr har = p1NObjM d u markedTwo p1nmAdm4 hr har := rfl

/-- **The object of the stratum `s` is the instance `z = markedTwo ∘ p1NLab s`.** -/
theorem p1NObj0_eq_p1NObjM (s : Fin 3) :
    p1NObj0 s d u hr har = p1NObjM d u (markedTwo ∘ p1NLab s) (p1nmAdmLab s) hr har := rfl

/-- Re-marking an object re-marks it. -/
theorem p1NObjM_setMarked (z : Fin n → S22) (hz : P1NMarkAdm z) {n' : ℕ}
    (w : Fin n' → S22) (hw : P1NMarkAdm w) :
    p1NObjM d u w hw hr har = (p1NObjM d u z hz hr har).setMarked w hw.inj hw.not_nodal
      (fun x h => by
        rcases x with y | y
        · exact har.main y
        · exact absurd h (hw.ghost y)) := rfl

/-! ## 3. The five-point marking -/

/-- **The five-point marking**: `e₀, e₁` on the main sphere, `e₀, -e₂, w` on the ghost
sphere. -/
def p1nmFive (w : S2) : Fin 5 → S22 :=
  ![Sum.inl (pt 0), Sum.inl (pt 1), Sum.inr (pt 0), Sum.inr (-pt 2), Sum.inr w]

lemma p1nm_neg_pt2_ne (i : Fin 3) : -pt 2 ≠ pt i := (pt_ne_neg i).symm

theorem p1nmFive_injective {w : S2} (h0 : w ≠ pt 0) (hn : w ≠ -pt 2) :
    Injective (p1nmFive w) := by
  have a01 : pt 0 ≠ pt 1 := fun e => absurd (pt_injective e) (by decide)
  have a0n := pt_ne_neg 0
  have a1n := pt_ne_neg 1
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [p1nmFive, eq_comm]

theorem p1nmFive_not_nodal {w : S2} (h2 : w ≠ pt 2) :
    ∀ i, ∀ p ∈ twoSpheres.nodes, p1nmFive w i ∉ p := by
  intro i
  rw [p1nm_notMem_node_iff]
  have a02 : pt 0 ≠ pt 2 := pt0_ne_pt2
  have a12 : pt 1 ≠ pt 2 := fun e => absurd (pt_injective e) (by decide)
  have an2 := p1nm_neg_pt2_ne 2
  fin_cases i <;> simp_all [p1nmFive]

/-- **The five-point marking is admissible** for `w ∉ {e₀, -e₂, e₂}`. -/
theorem p1nmFive_adm {w : S2} (h0 : w ≠ pt 0) (hn : w ≠ -pt 2) (h2 : w ≠ pt 2) :
    P1NMarkAdm (p1nmFive w) :=
  P1NMarkAdm.of_ghost_two (p1nmFive_injective h0 hn) (p1nmFive_not_nodal h2)
    (i := 2) (j := 3) rfl rfl (pt_ne_neg 0) pt0_ne_pt2 (p1nm_neg_pt2_ne 2)

/-- **No component is unstable for the five-point marking**: the main sphere carries
`e₀, e₁, e₂`, the ghost sphere `e₀, -e₂, e₂` (and `w`). -/
theorem p1nmFive_not_unstable {w : S2} (h0 : w ≠ pt 0) (hn : w ≠ -pt 2) (h2 : w ≠ pt 2)
    (x : S22) : ¬ (p1NDomM (p1nmFive w) (p1nmFive_adm h0 hn h2)).IsUnstableComponent x := by
  rcases x with y | y
  · exact twoSpheres.setMarked_not_unstable_of_three _ _ _ (Sum.inl y) (Sum.inl (pt 0))
      (Sum.inl (pt 1)) (Sum.inl (pt 2)) (inl_pt_ne (by decide)) (inl_pt_ne (by decide))
      (inl_pt_ne (by decide)) ⟨Or.inl ⟨0, rfl⟩, inl_mem_connectedComponent y _⟩
      ⟨Or.inl ⟨1, rfl⟩, inl_mem_connectedComponent y _⟩
      ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩, inl_mem_connectedComponent y _⟩
  · exact (p1nmFive_adm h0 hn h2).ghost y

/-- The witness `w = e₁`. -/
theorem p1nmFive_adm_pt1 : P1NMarkAdm (p1nmFive (pt 1)) :=
  p1nmFive_adm (fun e => absurd (pt_injective e) (by decide)) (pt_ne_neg 1)
    (fun e => absurd (pt_injective e) (by decide))

/-- **The object with the five-point marking at the centre `u_c`.** -/
def p1nmFiveCentre (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) : StableMap omS2 5 3 d :=
  p1NObjM d (p1NCentreU c) (p1nmFive (pt 1)) p1nmFive_adm_pt1 (p1NReg0_centre c hd)
    (p1NArea0_centre c)

lemma p1nmFiveCentre_dom (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    (p1nmFiveCentre c hd).dom = p1NDomM (p1nmFive (pt 1)) p1nmFive_adm_pt1 := rfl

lemma p1nmFiveCentre_u (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    (p1nmFiveCentre c hd).u = p1NCentreU c := rfl

end GWMemoir
