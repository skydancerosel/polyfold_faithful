import GWMemoir.NTDom
import GWMemoir.P1NodeDom

/-!
# Two trees of spheres: `twoSpheres` and the chain of three spheres

HWZ, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), Definition 1.2 (p. 3).

* `sphTree2 : SphTree 4`, one node (`k = 1`): `e₂` of the first sphere joined with `e₂` of the
  second, the marked points `markedTwo`.  **`sphTree2_X`**: `sphTree2.X = twoSpheres` (the
  surfaces, their instances, `j` and the marked points agree definitionally, the nodal pairs as
  sets).  `sphTree2_nodeChart`: the neck charts are those of `twoSpheres` (`nodeChart`).
  `sphTree2_p1NDom0`: the nodal domains `p1NDom0 s` are `sphTree2.X` with a marked point
  forgotten.
* `chain3 : SphTree 5`, two nodes (`k = 2`) on `S² ⊕ S² ⊕ S²` (components `A`, `B`, `C`):
  `e₂ ∈ A` with `e₂ ∈ B`, and `-e₂ ∈ B` with `e₂ ∈ C`, the convention of `NodeTwoSurf`; marked
  points `e₀, e₁ ∈ A`, `e₀ ∈ B`, `e₀, e₁ ∈ C`.  `chain3Lab : Fin 3 ↪ Fin 5` keeps the points
  `e₀, e₁ ∈ C` and `e₀ ∈ B`; `chain3Dom τ`, the domain with these three points relabelled by
  `τ` (`chain3Dom_eq_relabel`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-- A point with vanishing third coordinate is not `±e₂`. -/
theorem nt_comp_ne_signPt {k : ℕ} {v v' : Fin (k + 1)} {z : S2} (hz : (z : E3) 2 = 0)
    (b : Bool) : NTSph.comp k v z ≠ NTSph.comp k v' (ntSignPt b) := fun h => by
  have h2 := congrArg (fun y : S2 => (y : E3) 2) (NTSph.comp_inj.1 h).2
  simp only [hz, ntSignPt_coe2] at h2
  cases b <;> norm_num at h2

theorem nt_pt_coe2 {i : Fin 3} (hi : i ≠ 2) : ((pt i : S2) : E3) 2 = 0 := by
  simp [pt, Ne.symm hi]

/-! ## 1. `twoSpheres` -/

/-- **`twoSpheres` as a tree of spheres**: one node, `e₂` of the component `0` joined with `e₂`
of the component `1`, the marked points `e₀, e₁` on each sphere. -/
def sphTree2 : SphTree 4 where
  k := 1
  par _ := 0
  par_lt j := by fin_cases j; decide
  sgn _ := true
  par_inj j j' _ _ := Subsingleton.elim j j'
  par_child j j' h := by fin_cases j; fin_cases j'; exact absurd h (by decide)
  marked := ⟨markedTwo, markedTwo_injective⟩
  marked_not_nodal i j := by
    fin_cases j
    fin_cases i
    · exact ⟨nt_comp_ne_signPt (k := 1) (v := 0) (v' := 0) (z := pt 0) (nt_pt_coe2 (by decide)) _,
        nt_comp_ne_signPt (k := 1) (v := 0) (v' := 1) (z := pt 0) (nt_pt_coe2 (by decide)) true⟩
    · exact ⟨nt_comp_ne_signPt (k := 1) (v := 0) (v' := 0) (z := pt 1) (nt_pt_coe2 (by decide)) _,
        nt_comp_ne_signPt (k := 1) (v := 0) (v' := 1) (z := pt 1) (nt_pt_coe2 (by decide)) true⟩
    · exact ⟨nt_comp_ne_signPt (k := 1) (v := 1) (v' := 0) (z := pt 0) (nt_pt_coe2 (by decide)) _,
        nt_comp_ne_signPt (k := 1) (v := 1) (v' := 1) (z := pt 0) (nt_pt_coe2 (by decide)) true⟩
    · exact ⟨nt_comp_ne_signPt (k := 1) (v := 1) (v' := 0) (z := pt 1) (nt_pt_coe2 (by decide)) _,
        nt_comp_ne_signPt (k := 1) (v := 1) (v' := 1) (z := pt 1) (nt_pt_coe2 (by decide)) true⟩

theorem sphTree2_nodeSet :
    sphTree2.nodeSet = ({s(Sum.inl (pt 2), Sum.inr (pt 2))} : Set (Sym2 S22)) := by
  ext p
  simp only [SphTree.nodeSet, mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    rfl
  · rintro rfl
    exact ⟨(0 : Fin 1), rfl⟩

/-- **`sphTree2` is `twoSpheres`.** -/
theorem sphTree2_X : sphTree2.X = twoSpheres := by
  unfold SphTree.X twoSpheres
  congr 1
  exact sphTree2_nodeSet

/-- **The neck charts of `sphTree2` are those of `twoSpheres`**, `σ₋₁` on the sphere of the
nodal point. -/
theorem sphTree2_nodeChart (x : twoSpheres.S) (hx : x ∈ twoSpheres.nodalPts) :
    sphTree2.nodeChart x = nodeChart x := by
  rcases twoSpheres_nodal_cases hx with rfl | rfl
  · exact sphTree2.nodeChart_endPt (0, true)
  · exact sphTree2.nodeChart_endPt (1, true)

/-- The nodal domains `p1NDom0 s` of the strata of degree-one maps with three marked points are
`sphTree2` with the stabilization point forgotten. -/
theorem sphTree2_p1NDom0 (s : Fin 3) : p1NDom0 s = sphTree2.X.forgetMarked (p1NLab s) := by
  rw [sphTree2_X]; rfl

/-! ## 2. The chain of three spheres -/

/-- The components of the marked points of `chain3`. -/
def chain3V : Fin 5 → Fin 3 := ![0, 0, 1, 2, 2]

/-- The points of `S²` of the marked points of `chain3`. -/
def chain3Z : Fin 5 → Fin 3 := ![0, 1, 0, 0, 1]

/-- The marked points `e₀, e₁ ∈ A`, `e₀ ∈ B`, `e₀, e₁ ∈ C`. -/
def chain3Marked (i : Fin 5) : NTSph 2 := NTSph.comp 2 (chain3V i) (pt (chain3Z i))

theorem chain3Z_ne (i : Fin 5) : chain3Z i ≠ 2 := by fin_cases i <;> decide

theorem chain3Marked_injective : Injective chain3Marked := by
  intro i i' h
  obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 h
  have h2 := pt_injective h2
  fin_cases i <;> fin_cases i' <;> simp_all [chain3V, chain3Z]

/-- **The chain of three spheres** `A`, `B`, `C` (components `0`, `1`, `2`): the nodal pairs
`{e₂ ∈ A, e₂ ∈ B}` and `{-e₂ ∈ B, e₂ ∈ C}`, the marked points `e₀, e₁ ∈ A`, `e₀ ∈ B`,
`e₀, e₁ ∈ C`. -/
def chain3 : SphTree 5 where
  k := 2
  par := ![0, 1]
  par_lt j := by fin_cases j <;> decide
  sgn := ![true, false]
  par_inj j j' h _ := by fin_cases j <;> fin_cases j' <;> simp_all
  par_child j j' h := by fin_cases j <;> fin_cases j' <;> simp_all
  marked := ⟨chain3Marked, chain3Marked_injective⟩
  marked_not_nodal i j :=
    ⟨nt_comp_ne_signPt (nt_pt_coe2 (chain3Z_ne i)) _,
      nt_comp_ne_signPt (nt_pt_coe2 (chain3Z_ne i)) true⟩

/-- The nodal pairs of `chain3`. -/
theorem chain3_nodes : chain3.X.nodes =
    {s(NTSph.comp 2 0 (pt 2), NTSph.comp 2 1 (pt 2)),
      s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2))} := by
  change chain3.nodeSet = _
  ext p
  simp only [SphTree.nodeSet, mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩]

/-- The labels kept on the chain: `z₁ = e₀ ∈ C`, `z₂ = e₁ ∈ C`, `z₃ = e₀ ∈ B`; the points
`e₀, e₁ ∈ A` are forgotten. -/
def chain3Lab : Fin 3 ↪ Fin 5 := ⟨![3, 4, 2], by decide⟩

/-- The chain with three marked points, labelled by `τ`. -/
def chain3Dom (τ : Equiv.Perm (Fin 3)) : NodalSurface 3 :=
  chain3.X.forgetMarked (τ.toEmbedding.trans chain3Lab)

/-- The labellings of the chain are relabellings of one domain. -/
theorem chain3Dom_eq_relabel (τ : Equiv.Perm (Fin 3)) :
    chain3Dom τ = (chain3Dom 1).relabelMarked τ := rfl

end GWMemoir
