import GWMemoir.NTP312Coord

/-!
# The splicing inverse on a tree of spheres: all nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69)
and Theorem 2.49 (p. 50), on a chart `C : NTChart T c` of a tree of spheres with `T.k` nodes.

* `ntpcCores C`: the cores `r² ≤ 1/16` of the discs of the atlas.
* `ntpc_neck_cases`: every neck of the atlas is `ntNodeX C.A j` or `ntNodeY C.A j` for a node `j`;
  **`ntpc_cover`**: the cores and the caps of the nodes cover the surface.
* `ntpc_eq_of_caps`: sections agreeing on the cores and on the caps of every node are equal.
* **`ntpc_eq`**: if `v`, `v'` lie in the splicing core over `a` (`‖a‖ < a₁`) and represent
  continuous matching sections `η`, `η'`, the glued functions `⊕_{a_j}` of `η`, `η'` agree on
  `Z_{a_j}` at every node with `a_j ≠ 0`, `η = η'` on the caps of every node with `a_j = 0`, and
  on the cores, then `η = η'`.  `ntpc_eq_of_ne`: the case `a_j ≠ 0` at every node.
* `ntpc_hyp_zero`: the hypotheses of `ntpc_coord` hold at `v = v' = 0`, `η = η' = 0` for every
  `a` with `0 < ‖a_j‖ < a₁`, `‖a‖ < a₁`.
* `NTPCHolds C hβ`: the statements of `ntpc_coord` and `ntpc_eq` on the chart `C`;
  **`ntpc_sphTree2`**, **`ntpc_chain3`**: charts on `sphTree2` (one node) and `chain3` (two nodes)
  with the weights `nodeWeights` on which they hold for the standard cut-off.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The cores and the caps cover the surface -/

section Cover

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The cores of the discs**: the disc points `r² ≤ 1/16`. -/
def ntpcCores : Set T.X.S :=
  {y | ∃ i, ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
    y = T.X.discPt (C.A.center i) (C.A.ε i) p}

/-- **Every neck of the atlas is a neck of a node.** -/
theorem ntpc_neck_cases (j' : Fin C.A.nn) :
    ∃ j : Fin T.k, j' = ntNodeX C.A j ∨ j' = ntNodeY C.A j := by
  obtain ⟨j, a, hj⟩ := T.mem_nodalPts_iff.1 (C.node_nodal j')
  refine ⟨j, ?_⟩
  cases a
  · exact Or.inl (ntpc_node_inj C (hj.trans (ntNodeX_spec C.A j).symm))
  · exact Or.inr (ntpc_node_inj C (hj.trans (ntNodeY_spec C.A j).symm))

/-- **The cores and the caps of the nodes cover the surface.** -/
theorem ntpc_cover (y : T.X.S) : y ∈ ntpcCores C ∨ ∃ j, y ∈ ntpcCaps C j := by
  rcases C.A.cover y with h | ⟨j', rfl | ⟨p, hp, rfl⟩⟩
  · exact Or.inl h
  · obtain ⟨j, rfl | rfl⟩ := ntpc_neck_cases C j'
    · exact Or.inr ⟨j, Or.inl (Or.inl (Or.inl rfl))⟩
    · exact Or.inr ⟨j, Or.inl (Or.inl (Or.inr rfl))⟩
  · have hp' : C.A.s0 j' ≤ p.1 := by linarith
    obtain ⟨j, rfl | rfl⟩ := ntpc_neck_cases C j'
    · exact Or.inr ⟨j, Or.inl (Or.inr ⟨p, hp', rfl⟩)⟩
    · exact Or.inr ⟨j, Or.inr ⟨p, hp', rfl⟩⟩

/-- **Sections agreeing on the cores and on the caps of every node are equal.** -/
theorem ntpc_eq_of_caps {η η' : Section E2 T.X} (hcap : ∀ j, EqOn η η' (ntpcCaps C j))
    (hcore : EqOn η η' (ntpcCores C)) : η = η' :=
  funext fun y => (ntpc_cover C y).elim (fun h => hcore h) fun ⟨j, hj⟩ => hcap j hj

end Cover

/-! ## 2. The splicing inverse at all nodes -/

section All

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The splicing inverse on a tree of spheres**: if `v`, `v'` lie in the splicing core over
`a` (`π_a v = v`, `π_a v' = v'`, `‖a‖ < a₁`), `v`, `v'` represent continuous sections `η`, `η'`
along `c.fold` with matching values, the glued functions `⊕_{a_j}` of `η`, `η'` agree on
`Z_{a_j}` at every node `j` with `a_j ≠ 0`, `η = η'` on the caps of every node with `a_j = 0`,
and `η = η'` on the cores of the discs, then `η = η'`. -/
theorem ntpc_eq {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C)
    {v v' : (ntEuSc C) 0} (hv : ntProj C hβ a v = v) (hv' : ntProj C hβ a v' = v')
    {η η' : Section E2 T.X} (hc : IsContSection c.fold η) (hc' : IsContSection c.fold η')
    (hm : IsMatchingSection T.X η) (hm' : IsMatchingSection T.X η')
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v.1)
    (hr' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η' v'.1)
    (hg : ∀ j, a j ≠ 0 → glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η j) =
      glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η' j))
    (hz : ∀ j, a j = 0 → EqOn η η' (ntpcCaps C j))
    (hcore : EqOn η η' (ntpcCores C)) : η = η' := by
  refine ntpc_eq_of_caps C (fun j => ?_) hcore
  by_cases ha : a j = 0
  · exact hz j ha
  · exact ntpc_coord C hβ h ha hv hv' hc hc' hm hm' hr hr' (hg j ha)

include hβ in
/-- **The splicing inverse on a tree of spheres, all nodes glued**: the case `a_j ≠ 0` at every
node of `ntpc_eq`. -/
theorem ntpc_eq_of_ne {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C) (ha : ∀ j, a j ≠ 0)
    {v v' : (ntEuSc C) 0} (hv : ntProj C hβ a v = v) (hv' : ntProj C hβ a v' = v')
    {η η' : Section E2 T.X} (hc : IsContSection c.fold η) (hc' : IsContSection c.fold η')
    (hm : IsMatchingSection T.X η) (hm' : IsMatchingSection T.X η')
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v.1)
    (hr' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η' v'.1)
    (hg : ∀ j, glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η j) =
      glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η' j))
    (hcore : EqOn η η' (ntpcCores C)) : η = η' :=
  ntpc_eq C hβ h hv hv' hc hc' hm hm' hr hr' (fun j _ => hg j) (fun j h0 => absurd h0 (ha j))
    hcore

/-- **The hypotheses are satisfiable**: for every `a` with `‖a‖ < a₁` (for instance `a_j = a₁/2`
at every node), `v = v' = 0` lies in the splicing core and represents the continuous matching
section `0`. -/
theorem ntpc_hyp_zero {a : Fin T.k → ℂ} :
    ntProj C hβ a 0 = 0 ∧ IsContSection c.fold (0 : Section E2 T.X) ∧
      IsMatchingSection T.X (0 : Section E2 T.X) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (0 : Section E2 T.X)
        ((0 : (ntEuSc C) 0).1) := by
  refine ⟨map_zero _, fun x => ?_, fun _ _ _ => rfl, isRep_zero⟩
  simp only [Pi.zero_apply, map_zero]
  exact continuousAt_const

/-- A parameter with every coordinate `a₁/2`: `‖a‖ < a₁` and `a_j ≠ 0`. -/
theorem ntpc_par_half : ‖(fun _ => ((ntSpA1 C / 2 : ℝ) : ℂ) : Fin T.k → ℂ)‖ < ntSpA1 C ∧
    ∀ j : Fin T.k, ((fun _ => ((ntSpA1 C / 2 : ℝ) : ℂ) : Fin T.k → ℂ) j ≠ 0) := by
  have h1 := ntSpA1_pos C
  have hn : ‖((ntSpA1 C / 2 : ℝ) : ℂ)‖ = ntSpA1 C / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨?_, fun j => ?_⟩
  · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => hn.le) ?_
    linarith
  · intro h0
    have := congrArg norm h0
    rw [hn, norm_zero] at this
    linarith

end All

/-! ## 3. Instances -/

section Inst

variable {m : ℕ} {T : SphTree m} {c : NTCentre T}

/-- **The splicing inverse holds on the chart `C`**: the statements of `ntpc_coord` (one node)
and `ntpc_eq` (all nodes). -/
def NTPCHolds (C : NTChart T c) {β : ℝ → ℝ} (hβ : IsCutoff β) : Prop :=
  ∀ (a : Fin T.k → ℂ) (_ : ‖a‖ < ntSpA1 C) (v v' : (ntEuSc C) 0) (_ : ntProj C hβ a v = v)
    (_ : ntProj C hβ a v' = v') (η η' : Section E2 T.X) (_ : IsContSection c.fold η)
    (_ : IsContSection c.fold η') (_ : IsMatchingSection T.X η)
    (_ : IsMatchingSection T.X η')
    (_ : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v.1)
    (_ : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η' v'.1),
    (∀ j, a j ≠ 0 → glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η j) =
      glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η' j) → EqOn η η' (ntpcCaps C j)) ∧
    ((∀ j, a j ≠ 0 → glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η j) =
      glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η' j)) →
      (∀ j, a j = 0 → EqOn η η' (ntpcCaps C j)) → EqOn η η' (ntpcCores C) → η = η')

theorem ntpc_holds (C : NTChart T c) {β : ℝ → ℝ} (hβ : IsCutoff β) : NTPCHolds C hβ :=
  fun _ h _ _ hv hv' _ _ hc hc' hm hm' hr hr' =>
    ⟨fun _ ha hg => ntpc_coord C hβ h ha hv hv' hc hc' hm hm' hr hr' hg,
      fun hg hz hcore => ntpc_eq C hβ h hv hv' hc hc' hm hm' hr hr' hg hz hcore⟩

/-- **The splicing inverse on `sphTree2`** (one node): a chart with the weights `nodeWeights`
and the stabilization point `inl e₁` on which `ntpc_coord` and `ntpc_eq` hold for the standard
cut-off. -/
theorem ntpc_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.δ = nodeWeights ∧
      (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧ sphTree2.k = 1 ∧
      NTPCHolds C isCutoff_stdCutoff := by
  obtain ⟨C, -, -, -, hδ, hσ⟩ := nt_exists_chart_sphTree2
  exact ⟨C, hδ, hσ, rfl, ntpc_holds C isCutoff_stdCutoff⟩

/-- **The splicing inverse on `chain3`** (two nodes, two gluing parameters). -/
theorem ntpc_chain3 :
    ∃ C : NTChart chain3 ntCentre3, C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧ chain3.k = 2 ∧
      NTPCHolds C isCutoff_stdCutoff := by
  obtain ⟨C, -, -, -, hδ, hσ⟩ := nt_exists_chart_chain3
  exact ⟨C, hδ, hσ, rfl, ntpc_holds C isCutoff_stdCutoff⟩

end Inst

end GWMemoir
