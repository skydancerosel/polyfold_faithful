import GWMemoir.P1CornerGlueNeck

/-!
# The glued maps of the corner charts: matching, continuity and the centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3),
§2.1 (pp. 13–14) and §3.1 (Definition 3.9, p. 70), for the glued maps of the corner charts of
`M̄₀,₃(ℙ¹, 1)` (`GWMemoir.P1CornerGlueMap`, `GWMemoir.P1CornerGlueNeck`) on the four domain
types `00`, `10`, `01`, `11` of `GWMemoir.P1CornerDom`.

## The maps are well defined

`P1cgAvoid r u`: `u` avoids `-e₂` on the ghosts and on the disc `‖χ‖ < r` of the main sphere
(the chart at `e₂` is used near the nodes).  It holds for `p1NLoc` and every `η` with
`r = 1/2` (`p1cgAvoid_loc`), and follows from `P1cgRead` (`P1cgRead.avoid`).

* **`p1CMap00_matching`**: matching values at both nodes of `chain3`;
* **`p1CMap10_matching`**, **`p1CMap01_matching`**: matching values at the node left in types
  `10` (`B ∼ C`, `inl e₂ ∼ inr e₂`) and `01` (`A ∼ B`, `inl e₂ ∼ inr e₂`);
* **`p1CMap00_continuous`**, **`p1CMap10_continuous`**, **`p1CMap01_continuous`**,
  **`p1CMap11_continuous`**: continuity, for `u` continuous with `P1cgAvoid r u` and
  `e^{-πR₁} < r` (`0 < |a_i| < 1/2`).

## The centre

* **`p1CMap00_zero`**: `M_κ ∘ c.fold`;
* **`p1CMap10_zero`**: `M_κ ∘ ⊕_{a₁} u₀ ∘ M_{c₁}` on the first sphere, `M_κ(e₂)` on the second,
  `u₀ = p1NFold = (id, e₂)`, with `⊕_a u₀ = φ⁻¹(b φ)` (`p1cg_gl_fold`);
* **`p1CMap01_zero`**: `p1NCentreU κ = M_κ ∘ u₀`, the centre of the one-node charts;
* **`p1CMap11_zero`**: the first sphere of type `10`; the ghost–ghost gluing of two constant maps
  does not change it.

## The points of `E_c`

`p1CMapE00/10/01/11 C κ β … x` are the maps of `ntocEta C x`; `p1cg_ntocEta_zero` (`η_0 = 0`), so
at `x = 0` they are the centre maps (`p1CMapE10_zero`, …).  **`p1cg_exists_E`**: for a chart
`C` on `chain3` with `C.L = p1NLoc` there is `r > 0` such that for `‖x‖ < r` and
`0 < |a_i| < 1/2` all four maps are continuous with matching values at their nodes;
**`p1cg_witness`**: such a chart exists (`nt_exists_chart_chain3`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Values off `-e₂` near the nodes -/

/-- **`u` avoids `-e₂` near the nodes**: on the two ghosts, and on the disc `‖χ‖ < r` of the main
sphere. -/
structure P1cgAvoid (r : ℝ) (u : chain3.X.S → S2) : Prop where
  main : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ < r → p1cgCmp u 0 y ≠ -pt 2
  ghost : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z, p1cgCmp u v z ≠ -pt 2

theorem P1cgRead.avoid {L : LocalAddition E2 S2} {ρ : ℝ} {η : Section E2 chain3.X}
    (h : P1cgRead L ρ η) : P1cgAvoid (ρ / 2) (ntExp ntCentre3 L η) where
  main y hy hr := (h.main y hy (by rw [p1ng_norm_phi hy]; linarith)).1
  ghost v hv z := (h.ghost v hv z).1

/-- **`P1cgAvoid` for `p1NLoc`**, every `η`. -/
theorem p1cgAvoid_loc (η : Section E2 chain3.X) :
    P1cgAvoid (1 / 2) (ntExp ntCentre3 p1NLoc η) :=
  (p1cgRead_loc η).avoid

lemma p1cg_exp_lt_one {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Real.exp (-Real.pi * glLength a) < 1 :=
  (p1cg_exp_le ha0 ha).trans_lt (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))

lemma p1cg_exp_lt_half {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Real.exp (-Real.pi * glLength a) < 1 / 2 := by
  refine (p1cg_exp_le ha0 ha).trans_lt ?_
  have h := Real.add_one_lt_exp (x := 2 * Real.pi) (by positivity)
  rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _)
    (by norm_num)]
  nlinarith [Real.pi_gt_three]

/-! ## 2. Matching at the remaining node -/

section Matching

variable (u : chain3.X.S → S2) (β : ℝ → ℝ)

/-- **Type `10`**: the values at `inl e₂ ∼ inr e₂` match, given the matching of `u` at the node
`B ∼ C`. -/
theorem p1cg10_matching {β : ℝ → ℝ} (hβ : IsCutoff β) (a₁ : ℂ)
    (hB : p1cgCmp u 1 (-pt 2) ≠ -pt 2) (hm : p1cgCmp u 1 (-pt 2) = p1cgCmp u 2 (pt 2)) :
    p1cgGl10 u β a₁ (Sum.inl (pt 2)) = p1cgGl10 u β a₁ (Sum.inr (pt 2)) := by
  rw [p1cgGl10_inl, p1cgSc_pt2, p1cgGl10_inr, ← hm]
  have hθ := p1cgTheta_pt2 a₁
  rw [p1cg_gl_inner hβ a₁ _ (pt_ne_neg 2) ?_ (by rw [hθ]; exact hB), hθ]
  · rfl
  · rw [show nodeU_chart (pt 2 : S2) = 0 from holChart_neg_pt2, norm_zero]
    positivity

/-- **Type `01`**: the values at `inl e₂ ∼ inr e₂` match, given the matching of `u` at the node
`A ∼ B`. -/
theorem p1cg01_matching (a₂ : ℂ) (hm : p1cgCmp u 0 (pt 2) = p1cgCmp u 1 (pt 2)) :
    p1cgGl01 u β a₂ (Sum.inl (pt 2)) = p1cgGl01 u β a₂ (Sum.inr (pt 2)) := by
  rw [p1cgGl01_inl, p1cgGl01_inr, gwIso_R_pt2, p1NGl, if_pos (Or.inl rfl)]
  change _ = p1cgCmp u 1 (rotS ntFlip (-pt 2))
  rw [ntFlip_rotS_neg_pt2, hm]

/-- The matching of a map of the chain at its two nodes. -/
lemma p1cg_matching_nodes {u : chain3.X.S → S2}
    (hm : ∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y) :
    p1cgCmp u 0 (pt 2) = p1cgCmp u 1 (pt 2) ∧ p1cgCmp u 1 (-pt 2) = p1cgCmp u 2 (pt 2) :=
  ⟨hm _ _ p1cd00_node0, hm _ _ p1cd00_node1⟩

/-- Matching at the node of `S² ⊔ S²` is the equation at `inl e₂ ∼ inr e₂`. -/
lemma p1cg_twoSpheres_matching {f : twoSpheres.S → S2}
    (h : f (Sum.inl (pt 2)) = f (Sum.inr (pt 2))) :
    ∀ x y, s(x, y) ∈ twoSpheres.nodes → f x = f y := by
  intro x y hxy
  have h' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

variable (L : LocalAddition E2 S2) (κ : p1Conf3)

lemma p1cg_ntExp_matching {η : Section E2 chain3.X} (hm : IsMatchingSection chain3.X η) :
    ∀ x y, s(x, y) ∈ chain3.X.nodes → ntExp ntCentre3 L η x = ntExp ntCentre3 L η y :=
  fun _ _ h => ntoc_matching L id hm h

/-- **Type `00`: matching values at both nodes of the chain.** -/
theorem p1CMap00_matching {η : Section E2 chain3.X} (hm : IsMatchingSection chain3.X η) :
    ∀ x y, s(x, y) ∈ chain3.X.nodes → p1CMap00 L κ η x = p1CMap00 L κ η y :=
  fun _ _ h => ntoc_matching L (p1Mob κ) hm h

/-- **Type `10`: matching values at the node `B ∼ C`** (`inl e₂ ∼ inr e₂`, the nodes of
`p1CDom10`), for a matching `η` whose value at `-e₂ ∈ B` avoids `-e₂`. -/
theorem p1CMap10_matching {β : ℝ → ℝ} (hβ : IsCutoff β) (a₁ : ℂ) {η : Section E2 chain3.X}
    (hm : IsMatchingSection chain3.X η) (hB : p1cgCmp (ntExp ntCentre3 L η) 1 (-pt 2) ≠ -pt 2) :
    ∀ x y, s(x, y) ∈ twoSpheres.nodes → p1CMap10 L κ β a₁ η x = p1CMap10 L κ β a₁ η y :=
  p1cg_twoSpheres_matching (congrArg (p1Mob κ) (p1cg10_matching _ hβ a₁ hB
    (p1cg_matching_nodes (p1cg_ntExp_matching L hm)).2))

/-- **Type `01`: matching values at the node `A ∼ B`** (`inl e₂ ∼ inr e₂`, the nodes of
`p1CDom01`). -/
theorem p1CMap01_matching (a₂ : ℂ) {η : Section E2 chain3.X}
    (hm : IsMatchingSection chain3.X η) :
    ∀ x y, s(x, y) ∈ twoSpheres.nodes → p1CMap01 L κ β a₂ η x = p1CMap01 L κ β a₂ η y :=
  p1cg_twoSpheres_matching (congrArg (p1Mob κ) (p1cg01_matching _ β a₂
    (p1cg_matching_nodes (p1cg_ntExp_matching L hm)).1))

end Matching

/-! ## 3. Continuity -/

section Cont

variable {u : chain3.X.S → S2} (hu : Continuous u) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hu

lemma p1cg_continuous_cmp (v : Fin (chain3.k + 1)) : Continuous (p1cgCmp u v) :=
  hu.comp (NTSph.continuous_comp _ v)

lemma p1cg_continuous_W1 : Continuous (p1cgW1 u) :=
  (p1cg_continuous_cmp hu 0).sumElim (p1cg_continuous_cmp hu 1)

lemma p1cg_continuous_W2 : Continuous (p1cgW2 u) :=
  ((p1cg_continuous_cmp hu 1).comp p1cg_continuous_flip).sumElim (p1cg_continuous_cmp hu 2)

include hβ

/-- **The map of type `10` is continuous**, if `u` avoids `-e₂` near the nodes on a disc of
radius `r > e^{-πR₁}`. -/
theorem p1cg10_continuous {r : ℝ} {a₁ : ℂ} (hA : P1cgAvoid r u)
    (hr : Real.exp (-Real.pi * glLength a₁) < r) : Continuous (p1cgGl10 u β a₁) :=
  Continuous.sumElim ((p1cg_continuous_gl hβ a₁ (p1cg_continuous_W1 hu) hr
      (fun y hy h => hA.main y hy h) (fun z => hA.ghost 1 (by decide) z)).comp
    (p1cg_continuous_Sc a₁)) (p1cg_continuous_cmp hu 2)

/-- **The map of type `01` is continuous**, if `u` avoids `-e₂` on the ghosts. -/
theorem p1cg01_continuous {r : ℝ} (a₂ : ℂ) (hA : P1cgAvoid r u) :
    Continuous (p1cgGl01 u β a₂) :=
  Continuous.sumElim (p1cg_continuous_cmp hu 0)
    ((p1cg_continuous_gl hβ a₂ (p1cg_continuous_W2 hu)
      (r := Real.exp (-Real.pi * glLength a₂) + 1) (by linarith)
      (fun _ _ _ => hA.ghost 1 (by decide) _) (fun z => hA.ghost 2 (by decide) z)).comp
      gwIso_R.continuous)

/-- **The map of type `11` is continuous**, if `u` avoids `-e₂` near the nodes on a disc of
radius `r > e^{-πR₁}`. -/
theorem p1cg11_continuous {r : ℝ} {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
    (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (hA : P1cgAvoid r u)
    (hr : Real.exp (-Real.pi * glLength a₁) < r) : Continuous (p1cgGl11 u β a₁ a₂) := by
  refine p1cg_continuous_gl hβ a₂ (p1cg10_continuous hu hβ hA hr) (p1cg_exp_lt_one ha0₂ ha₂)
    (fun y hy h => ?_) (fun z => hA.ghost 2 (by decide) z)
  rw [p1cg10_inner u hβ ha0₁ ha₁ hy h.le (hA.ghost 1 (by decide) _)]
  exact hA.ghost 1 (by decide) _

variable (L : LocalAddition E2 S2) (κ : p1Conf3)

omit hu hβ in
/-- **Type `00` is continuous** if `exp_{c.fold}(η)` is. -/
theorem p1CMap00_continuous {η : Section E2 chain3.X} (hu : Continuous (ntExp ntCentre3 L η)) :
    Continuous (p1CMap00 L κ η) :=
  (contMDiff_p1Mob_left κ).continuous.comp hu

omit hu in
theorem p1CMap10_continuous {r : ℝ} {a₁ : ℂ} {η : Section E2 chain3.X}
    (hu : Continuous (ntExp ntCentre3 L η)) (hA : P1cgAvoid r (ntExp ntCentre3 L η))
    (hr : Real.exp (-Real.pi * glLength a₁) < r) : Continuous (p1CMap10 L κ β a₁ η) :=
  (contMDiff_p1Mob_left κ).continuous.comp (p1cg10_continuous hu hβ hA hr)

omit hu in
theorem p1CMap01_continuous {r : ℝ} (a₂ : ℂ) {η : Section E2 chain3.X}
    (hu : Continuous (ntExp ntCentre3 L η)) (hA : P1cgAvoid r (ntExp ntCentre3 L η)) :
    Continuous (p1CMap01 L κ β a₂ η) :=
  (contMDiff_p1Mob_left κ).continuous.comp (p1cg01_continuous hu hβ a₂ hA)

omit hu in
theorem p1CMap11_continuous {r : ℝ} {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
    (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) {η : Section E2 chain3.X}
    (hu : Continuous (ntExp ntCentre3 L η)) (hA : P1cgAvoid r (ntExp ntCentre3 L η))
    (hr : Real.exp (-Real.pi * glLength a₁) < r) : Continuous (p1CMap11 L κ β a₁ a₂ η) :=
  (contMDiff_p1Mob_left κ).continuous.comp (p1cg11_continuous hu hβ ha0₁ ha₁ ha0₂ ha₂ hA hr)

end Cont

/-! ## 4. The centre -/

section Centre

variable (L : LocalAddition E2 S2) (κ : p1Conf3) (β : ℝ → ℝ)

lemma p1cg_ntExp_zero : ntExp ntCentre3 L 0 = ntCentre3.fold :=
  funext fun y => L.ex_zero (ntCentre3.fold y)

lemma p1cg_cmp_fold (v : Fin (chain3.k + 1)) (z : S2) :
    p1cgCmp ntCentre3.fold v z = ntCentre3.u v z :=
  ntCentre3.fold_comp_apply v z

lemma p1cg_W1_fold : p1cgW1 ntCentre3.fold = p1NFold := by
  funext x
  rcases x with z | z
  · exact (p1cg_cmp_fold 0 z).trans (p1cg_u_main z)
  · exact (p1cg_cmp_fold 1 z).trans (p1cg_u_ghost (by decide) z)

lemma p1cg_W2_fold : p1cgW2 ntCentre3.fold = fun _ => pt 2 := by
  funext x
  rcases x with z | z
  · exact (p1cg_cmp_fold 1 (rotS ntFlip z)).trans (p1cg_u_ghost (by decide) (rotS ntFlip z))
  · exact (p1cg_cmp_fold 2 z).trans (p1cg_u_ghost (by decide) z)

/-- **Type `10` at the centre**: `⊕_{a₁} u₀ ∘ M_{c₁}` on the first sphere, `e₂` on the second. -/
theorem p1cg10_fold (a₁ : ℂ) :
    p1cgGl10 ntCentre3.fold β a₁ =
      Sum.elim (fun y => p1NGl β a₁ p1NFold (p1cgSc a₁ y)) (fun _ => pt 2) := by
  funext x
  rcases x with y | z
  · rw [p1cgGl10_inl, p1cg_W1_fold]; rfl
  · exact (p1cg_cmp_fold 2 z).trans (p1cg_u_ghost (by decide) z)

/-- **Type `01` at the centre is `u₀ = (id, e₂)`.** -/
theorem p1cg01_fold (a₂ : ℂ) : p1cgGl01 ntCentre3.fold β a₂ = p1NFold := by
  funext x
  rcases x with z | y
  · exact (p1cg_cmp_fold 0 z).trans (p1cg_u_main z)
  · rw [p1cgGl01_inr, p1cg_W2_fold, p1cg_gl_const]; rfl

/-- **Type `11` at the centre is the first sphere of type `10`**: the gluing of the two
constant ghosts does not change the map. -/
theorem p1cg11_fold {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0)
    (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) :
    p1cgGl11 ntCentre3.fold β a₁ a₂ = fun y => p1cgGl10 ntCentre3.fold β a₁ (Sum.inl y) := by
  funext y
  by_cases h : y = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖
  · exact p1cg11_eq_10 _ hβ h
  · simp only [not_or, not_le] at h
    obtain ⟨hy, hlt⟩ := h
    have h1 : ‖nodeU_chart y‖ ≤ 1 := (hlt.trans (p1cg_exp_lt_one ha0₂ ha₂)).le
    have hB : p1cgCmp ntCentre3.fold 1 (rotS ntFlip y) = pt 2 :=
      (p1cg_cmp_fold 1 _).trans (p1cg_u_ghost (by decide) _)
    have hin := p1cg10_inner ntCentre3.fold hβ ha0₁ ha₁ hy h1 (by rw [hB]; exact pt_ne_neg 2)
    rw [hin, hB]
    exact p1cg_gl_eq_pt2 β a₂ hy (hin.trans hB)
      ((p1cg_cmp_fold 2 (p1cgTheta a₂ y)).trans (p1cg_u_ghost (by decide) (p1cgTheta a₂ y)))

/-- **Type `00` at the centre**: `M_κ ∘ c.fold`. -/
theorem p1CMap00_zero : p1CMap00 L κ 0 = fun x => p1Mob κ (ntCentre3.fold x) := by
  unfold p1CMap00
  rw [p1cg_ntExp_zero]

/-- **Type `10` at the centre**: `M_κ ∘ ⊕_{a₁} u₀ ∘ M_{c₁}` on the first sphere, `M_κ(e₂)` on
the second. -/
theorem p1CMap10_zero (a₁ : ℂ) :
    p1CMap10 L κ β a₁ 0 = Sum.elim (fun y => p1Mob κ (p1NGl β a₁ p1NFold (p1cgSc a₁ y)))
      (fun _ => p1Mob κ (pt 2)) := by
  funext x
  rw [p1CMap10, p1cg_ntExp_zero, p1cg10_fold]
  rcases x with y | z <;> rfl

/-- **Type `01` at the centre is the centre `M_κ ∘ u₀` of the one-node charts.** -/
theorem p1CMap01_zero (a₂ : ℂ) : p1CMap01 L κ β a₂ 0 = p1NCentreU κ := by
  funext x
  rw [p1CMap01, p1cg_ntExp_zero, p1cg01_fold]
  rfl

/-- **Type `11` at the centre**: `M_κ ∘ ⊕_{a₁} u₀ ∘ M_{c₁}`, which is
`M_κ(φ⁻¹(b(χ y') φ(y')))` at `y' = M_{c₁} y ≠ -e₂`. -/
theorem p1CMap11_zero {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0)
    (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) :
    p1CMap11 L κ β a₁ a₂ 0 = fun y => p1Mob κ (p1NGl β a₁ p1NFold (p1cgSc a₁ y)) := by
  funext y
  rw [p1CMap11, p1cg_ntExp_zero, p1cg11_fold hβ ha0₁ ha₁ ha0₂ ha₂, p1cg10_fold]
  rfl

/-- The centre map of types `10` and `11` read in the chart at `e₂`. -/
theorem p1cg_centre_eq (a₁ : ℂ) {y : S2} (hy : y ≠ -pt 2) :
    p1NGl β a₁ p1NFold (p1cgSc a₁ y) = (φe).symm
      (nodeSec_b β (glLength a₁) (nodeU_chart (p1cgSc a₁ y)) • φe (p1cgSc a₁ y)) :=
  p1cg_gl_fold β a₁ (p1cgSc_ne a₁ hy)

end Centre

/-! ## 5. The points of `E_c` -/

section Eu

variable (C : NTChart chain3 ntCentre3) (κ : p1Conf3) (β : ℝ → ℝ)

/-- **`η_0 = 0`.** -/
theorem p1cg_ntocEta_zero : ntocEta C 0 = 0 := by
  have h := ntocEta_spec C 0
  let ι : (ntEuSc C) 0 →L[ℝ] (blocks C.A C.δ C.h0 C.hmono) 0 :=
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) 0).subtypeL
  have hz : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (0 : Section E2 chain3.X) (ι 0) := by
    rw [map_zero]; exact isRep_zero
  exact p1n_rep_unique C.δ C.h0 C.hmono ntCentre3.contMDiff_fold.continuous C.ntAtlas h.1
    h.2.2.1 (isContSection_zero (X := chain3.X) (u := ntCentre3.fold)) hz

/-- Type `00` at the point `x` of `E_c`. -/
def p1CMapE00 (x : (ntEuSc C) 0) : chain3.X.S → S2 := p1CMap00 C.L κ (ntocEta C x)

/-- Type `10` at the point `x` of `E_c`. -/
def p1CMapE10 (a₁ : ℂ) (x : (ntEuSc C) 0) : twoSpheres.S → S2 :=
  p1CMap10 C.L κ β a₁ (ntocEta C x)

/-- Type `01` at the point `x` of `E_c`. -/
def p1CMapE01 (a₂ : ℂ) (x : (ntEuSc C) 0) : twoSpheres.S → S2 :=
  p1CMap01 C.L κ β a₂ (ntocEta C x)

/-- Type `11` at the point `x` of `E_c`. -/
def p1CMapE11 (a₁ a₂ : ℂ) (x : (ntEuSc C) 0) : S2 → S2 :=
  p1CMap11 C.L κ β a₁ a₂ (ntocEta C x)

theorem p1CMapE00_zero : p1CMapE00 C κ 0 = fun x => p1Mob κ (ntCentre3.fold x) := by
  rw [p1CMapE00, p1cg_ntocEta_zero, p1CMap00_zero]

theorem p1CMapE10_zero (a₁ : ℂ) :
    p1CMapE10 C κ β a₁ 0 = Sum.elim (fun y => p1Mob κ (p1NGl β a₁ p1NFold (p1cgSc a₁ y)))
      (fun _ => p1Mob κ (pt 2)) := by
  rw [p1CMapE10, p1cg_ntocEta_zero, p1CMap10_zero]

theorem p1CMapE01_zero (a₂ : ℂ) : p1CMapE01 C κ β a₂ 0 = p1NCentreU κ := by
  rw [p1CMapE01, p1cg_ntocEta_zero, p1CMap01_zero]

theorem p1CMapE11_zero {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0)
    (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) :
    p1CMapE11 C κ β a₁ a₂ 0 = fun y => p1Mob κ (p1NGl β a₁ p1NFold (p1cgSc a₁ y)) := by
  rw [p1CMapE11, p1cg_ntocEta_zero, p1CMap11_zero C.L κ hβ ha0₁ ha₁ ha0₂ ha₂]

/-- **The glued maps of the points of `E_c` are well defined and continuous**: for a chart on
the chain with the local addition `p1NLoc` there is `r > 0` such that for `‖x‖ < r` the maps of
the four types are continuous, with matching values at the nodes of their domains, for all
`0 < |a₁|, |a₂| < 1/2`. -/
theorem p1cg_exists_E (hL : C.L = p1NLoc) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
      (Continuous (p1CMapE00 C κ x) ∧
        ∀ y y', s(y, y') ∈ chain3.X.nodes → p1CMapE00 C κ x y = p1CMapE00 C κ x y') ∧
      ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < 1 / 2 → a₂ ≠ 0 → ‖a₂‖ < 1 / 2 →
        (Continuous (p1CMapE10 C κ β a₁ x) ∧
          ∀ y y', s(y, y') ∈ twoSpheres.nodes → p1CMapE10 C κ β a₁ x y = p1CMapE10 C κ β a₁ x y') ∧
        (Continuous (p1CMapE01 C κ β a₂ x) ∧
          ∀ y y', s(y, y') ∈ twoSpheres.nodes → p1CMapE01 C κ β a₂ x y = p1CMapE01 C κ β a₂ x y') ∧
        Continuous (p1CMapE11 C κ β a₁ a₂ x) := by
  obtain ⟨r, hr, h⟩ := ntoc_exists_reg_eta C C.L ntocStd_ntCentre3 (C.hδ 0)
  refine ⟨r, hr, fun x hx => ?_⟩
  have hreg := h id contMDiff_id x hx
  have hu : Continuous (ntExp ntCentre3 C.L (ntocEta C x)) := hreg.continuous
  have hm := (ntocEta_spec C x).2.1
  have hA : P1cgAvoid (1 / 2) (ntExp ntCentre3 C.L (ntocEta C x)) := by
    rw [hL]; exact p1cgAvoid_loc _
  refine ⟨⟨p1CMap00_continuous C.L κ hu, p1CMap00_matching C.L κ hm⟩,
    fun a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · exact p1CMap10_continuous hβ C.L κ hu hA (p1cg_exp_lt_half ha0₁ ha₁)
  · exact p1CMap10_matching C.L κ hβ a₁ hm (hA.ghost 1 (by decide) _)
  · exact p1CMap01_continuous hβ C.L κ a₂ hu hA
  · exact p1CMap01_matching β C.L κ a₂ hm
  · exact p1CMap11_continuous hβ C.L κ ha0₁ ha₁ ha0₂ ha₂ hu hA (p1cg_exp_lt_half ha0₁ ha₁)

/-- **Witness**: a chart on the chain with `p1NLoc` exists, and with the standard cut-off the
conclusions of `p1cg_exists_E` hold on a ball of `E_c`. -/
theorem p1cg_witness (κ : p1Conf3) :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
      Continuous (p1CMapE00 C κ x) ∧ ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < 1 / 2 → a₂ ≠ 0 →
        ‖a₂‖ < 1 / 2 → Continuous (p1CMapE10 C κ Neck.stdCutoff a₁ x) ∧
          Continuous (p1CMapE01 C κ Neck.stdCutoff a₂ x) ∧
          Continuous (p1CMapE11 C κ Neck.stdCutoff a₁ a₂ x) := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_chain3
  obtain ⟨r, hr, h⟩ := p1cg_exists_E C κ hL Neck.isCutoff_stdCutoff
  refine ⟨C, hL, r, hr, fun x hx => ⟨(h x hx).1.1, fun a₁ a₂ h1 h2 h3 h4 => ?_⟩⟩
  obtain ⟨h10, h01, h11⟩ := (h x hx).2 a₁ a₂ h1 h2 h3 h4
  exact ⟨h10.1, h01.1, h11⟩

end Eu

end GWMemoir
