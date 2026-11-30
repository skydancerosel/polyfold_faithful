import GWMemoir.GwIsoScChart

/-!
# An `R`-symmetric atlas of semi-norms on `sphereNode`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66 (the norm of
`H^{3,δ₀}_c(S, u*TQ)` from disc charts and polar coordinates at the nodal points), for the sphere
with one nodal pair `{e₂, -e₂}` of `GWMemoir.GwIsoAut` and maps `u : S² → E` into a vector
space.

At the self-node both half-cylinders lie on the same sphere: the polar coordinates are
`σ⁺(s, t) = χ⁻¹(e^{-2π(s+it)})` at `e₂` and `σ⁻(s, t) = σ₁⁻¹(e^{-2π(s+it)})` at `-e₂`, with the
holomorphic charts `χ = σ₋₁` and `σ₁` of `S²` centred at the two nodal points.  The involution
`R : z ↦ 1/z` swaps them: `R ∘ σ⁻ = σ⁺` (`gwIso_R_polar_sig`).

* `gwIso_Sym A`: the data saying that the atlas `A` is preserved by `R`: an involution of the disc
  charts with `R(center i) = center (π i)` and the same scale, and an involution of the neck
  charts with `R ∘ σ_j = σ_{π j}` and the same `s₀`;
* **`gwIso_exists_atlas`**: for every `u : S² → E` there is an atlas of semi-norms on `sphereNode`
  with the neck charts `χ, σ₁` and `s₀ = 0` at the two nodal points, and an `R`-symmetry of it.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The two half-cylinders at the self-node -/

lemma gwIso_R_sig_symm (w : ℂ) : gwIso_R (sig.symm w) = nodeU_chart.symm w := by
  have hy : sig.symm w ≠ pt 2 := (mem_sig_source_iff _).1 (sig.map_target (mem_univ w))
  have hR : gwIso_R (sig.symm w) ≠ -pt 2 := fun h => hy (by
    rw [← gwIso_R_R (sig.symm w), h, gwIso_R_neg_pt2])
  have hs : gwIso_R (sig.symm w) ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff _).2 hR
  rw [← nodeU_chart.left_inv hs, gwIso_chi_R hy, sig.right_inv (mem_univ w)]

lemma gwIso_R_chi_symm (w : ℂ) : gwIso_R (nodeU_chart.symm w) = sig.symm w := by
  rw [← gwIso_R_sig_symm, gwIso_R_R]

/-- **`R` swaps the two half-cylinders**: `R ∘ σ⁻ = σ⁺`. -/
lemma gwIso_R_polar_sig (p : ℝ × ℝ) :
    gwIso_R (sphereNode.polar sig p) = sphereNode.polar nodeU_chart p :=
  gwIso_R_sig_symm _

lemma gwIso_R_polar_chi (p : ℝ × ℝ) :
    gwIso_R (sphereNode.polar nodeU_chart p) = sphereNode.polar sig p :=
  gwIso_R_chi_symm _

/-- The holomorphic charts at the nodal points: `χ` at `e₂`, `σ₁` at `-e₂`. -/
def gwIso_hol : Fin 2 → OpenPartialHomeomorph S2 ℂ := ![nodeU_chart, sig]

/-- The nodal points `e₂, -e₂`. -/
def gwIso_node : Fin 2 → S2 := ![pt 2, -pt 2]

lemma gwIso_isHol (j : Fin 2) : sphereNode.IsHolChart (gwIso_hol j) (gwIso_node j) := by
  fin_cases j
  · refine ⟨?_, ?_, fun y hy => holChart_holo (-1) (by norm_num) y hy⟩
    · change -1 * ((pt 2 : S2) : E3) 2 ≠ 1
      norm_num [pt]
    · change stereoC (-1) (pt 2 : S2) = 0
      simp [stereoC, pt]
  · refine ⟨?_, ?_, fun y hy => holChart_holo 1 (by norm_num) y hy⟩
    · change 1 * ((-pt 2 : S2) : E3) 2 ≠ 1
      norm_num [pt]
    · change stereoC 1 (-pt 2 : S2) = 0
      simp [stereoC, pt]

lemma gwIso_node_rev (j : Fin 2) : gwIso_node (Fin.rev j) = gwIso_R (gwIso_node j) := by
  fin_cases j
  · exact gwIso_R_pt2.symm
  · exact gwIso_R_neg_pt2.symm

lemma gwIso_polar_rev (j : Fin 2) (p : ℝ × ℝ) :
    gwIso_R (sphereNode.polar (gwIso_hol j) p) = sphereNode.polar (gwIso_hol (Fin.rev j)) p := by
  fin_cases j
  · exact gwIso_R_polar_chi p
  · exact gwIso_R_polar_sig p

/-- The nodal points of `sphereNode` are `e₂` and `-e₂`. -/
lemma gwIso_mem_nodalPts {x : S2} : x ∈ sphereNode.nodalPts ↔ x = pt 2 ∨ x = -pt 2 := by
  constructor
  · rintro ⟨q, hq, hx⟩
    rw [show q = s(pt 2, -pt 2) from hq] at hx
    exact Sym2.mem_iff.1 hx
  · intro h
    exact ⟨s(pt 2, -pt 2), rfl, Sym2.mem_iff.2 h⟩

lemma gwIso_R_nodalPts {x : S2} (h : gwIso_R x ∈ sphereNode.nodalPts) :
    x ∈ sphereNode.nodalPts := by
  rw [gwIso_mem_nodalPts] at h ⊢
  rcases h with h | h
  · right; rw [← gwIso_R_R x, h, gwIso_R_pt2]
  · left; rw [← gwIso_R_R x, h, gwIso_R_neg_pt2]

/-- `R⁻¹ = R` on the disc charts: `discPt (R c) ε p = R (discPt c ε (ψ_{R c} p))`. -/
lemma gwIso_discPt_R (c : S2) (ε : ℝ) (p : ℝ × ℝ) :
    sphereNode.discPt (gwIso_R c) ε p =
      gwIso_R (sphereNode.discPt c ε (gwIso_ψ (gwIso_R c) p)) := by
  have h := gwIso_R_discPt (gwIso_R c) ε p
  exact (gwIso_R_R _).symm.trans (congrArg gwIso_R (h.trans
    (congrArg (fun z => sphereNode.discPt z ε (gwIso_ψ (gwIso_R c) p)) (gwIso_R_R c))))

/-! ## 2. The symmetric atlas -/

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E}

/-- **An `R`-symmetry of an atlas of semi-norms on `sphereNode`**: involutions of the disc charts
and of the neck charts which `R` intertwines. -/
structure gwIso_Sym (A : SectionAtlas (E := E) sphereNode u) where
  πd : Fin A.nd → Fin A.nd
  πd_πd : ∀ i, πd (πd i) = i
  center_π : ∀ i, A.center (πd i) = gwIso_R (A.center i)
  ε_π : ∀ i, A.ε (πd i) = A.ε i
  πn : Fin A.nn → Fin A.nn
  πn_πn : ∀ j, πn (πn j) = j
  node_π : ∀ j, A.node (πn j) = gwIso_R (A.node j)
  s0_π : ∀ j, A.s0 (πn j) = A.s0 j
  polar_π : ∀ j (p : ℝ × ℝ), A.s0 j ≤ p.1 →
    gwIso_R (sphereNode.polar (A.hol j) p) = sphereNode.polar (A.hol (πn j)) p

lemma gwIso_place_ball (z : S2) (ε : ℝ) (p : ℝ × ℝ) (hε : 0 < ε)
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8) :
    sphereNode.place z ε p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε := by
  rw [gwIso_place, gwIso_extChartAt_self, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg hε.le]
  have hn : ‖sobInv_LE2 (p - (0, 1 / 2))‖ < 1 := by
    have := gwIso_rad_eq p
    nlinarith [norm_nonneg (sobInv_LE2 (p - (0, 1 / 2)))]
  nlinarith

lemma gwIso_src (y : E) (x : E) : y ∈ (extChartAt 𝓘(ℝ, E) x).source := by
  rw [extChartAt_model_space_eq_id]; trivial

/-- The small discs around the nodal points covered by the polar coordinates with `s ≥ 1`. -/
def gwIso_Ox (j : Fin 2) : Set S2 :=
  (gwIso_hol j).source ∩ gwIso_hol j ⁻¹' Metric.ball 0 (Real.exp (-2 * Real.pi * (0 + 1)))

/-- The points of `S²` in the ball of radius `r` about `z` in the chart at `z`. -/
def gwIso_ball (r : ℝ) (z : S2) : Set S2 :=
  (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) r

lemma gwIso_isOpen_ball (r : ℝ) (z : S2) : IsOpen (gwIso_ball r z) :=
  (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
    Metric.isOpen_ball

/-- Finitely many disc charts away from the nodal points covering the complement of the small
discs around them. -/
lemma gwIso_exists_discs : ∃ (n : ℕ) (c : Fin n → S2) (ε : Fin n → ℝ), (∀ i, 0 < ε i) ∧
    (∀ i (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
      sphereNode.discPt (c i) (ε i) p ∉ sphereNode.nodalPts) ∧
    ∀ y : S2, y ∉ ⋃ j, gwIso_Ox j → ∃ i, ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      y = sphereNode.discPt (c i) (ε i) p := by
  have hOo : ∀ j, IsOpen (gwIso_Ox j) := fun j =>
    (gwIso_hol j).isOpen_inter_preimage Metric.isOpen_ball
  have hxO : ∀ j, gwIso_node j ∈ gwIso_Ox j := fun j =>
    ⟨(gwIso_isHol j).1, by
      have h0 : gwIso_hol j (gwIso_node j) = 0 := (gwIso_isHol j).2.1
      rw [mem_preimage, h0]; exact Metric.mem_ball_self (Real.exp_pos _)⟩
  have hK : IsCompact (⋃ j, gwIso_Ox j)ᶜ := (isOpen_iUnion hOo).isClosed_compl.isCompact
  have hKN : ∀ z ∈ (⋃ j, gwIso_Ox j)ᶜ, z ∉ sphereNode.nodalPts := fun z hz hzN => by
    rcases gwIso_mem_nodalPts.1 hzN with h | h
    · exact hz (mem_iUnion.2 ⟨0, h ▸ hxO 0⟩)
    · exact hz (mem_iUnion.2 ⟨1, h ▸ hxO 1⟩)
  have hNc : IsClosed sphereNode.nodalPts := sphereNode.finite_nodalPts.isClosed
  have hW : ∀ z : S2, z ∉ sphereNode.nodalPts → ∃ ε > 0,
      ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
        (extChartAt 𝓘(ℝ, E2) z).symm w ∉ sphereNode.nodalPts := by
    intro z hz
    have hsc : ContinuousAt (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z) :=
      continuousAt_extChartAt_symm z
    have h3 : (extChartAt 𝓘(ℝ, E2) z).symm ⁻¹' sphereNode.nodalPtsᶜ ∈
        𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      refine hsc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact hNc.isOpen_compl.mem_nhds hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h3
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose! ε hε hball using hW
  have hUz : ∀ z ∈ (⋃ j, gwIso_Ox j)ᶜ, z ∈ gwIso_ball (ε z / 4) z := fun z hz => by
    have h1 : 0 < ε z / 4 := by have := hε z (hKN z hz); positivity
    rw [gwIso_ball]
    exact mem_inter (mem_extChartAt_source (I := 𝓘(ℝ, E2)) z)
      (mem_preimage.2 (Metric.mem_ball_self h1))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun z : ((⋃ j, gwIso_Ox j)ᶜ : Set S2) => gwIso_ball (ε z / 4) z)
    (fun z => gwIso_isOpen_ball _ z) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hUz y hy⟩)
  refine ⟨t.card, fun i => (t.equivFin.symm i).1.1, fun i => ε (t.equivFin.symm i).1.1,
    fun i => hε _ (hKN _ (t.equivFin.symm i).1.2), fun i p hp => hball _
      (hKN _ (t.equivFin.symm i).1.2) _
      (gwIso_place_ball _ _ p (hε _ (hKN _ (t.equivFin.symm i).1.2)) hp), fun y hyK => ?_⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht hyK)
  rw [gwIso_ball] at hyz
  obtain ⟨hys, hyb⟩ := hyz
  refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hεz := hε z.1 (hKN z.1 z.2)
  set w : E2 := (ε z.1)⁻¹ • (extChartAt 𝓘(ℝ, E2) z.1 y - extChartAt 𝓘(ℝ, E2) z.1 z.1) with hw
  have hwn : ‖w‖ < 1 / 4 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
    rw [mem_preimage, Metric.mem_ball] at hyb
    rw [inv_mul_lt_iff₀ hεz]; linarith
  refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
  · have h := norm_sq_single_add_single (w 0) (w 1)
    rw [single_add_single_eq] at h
    simp only [add_sub_cancel_right]
    nlinarith [norm_nonneg w]
  · have hpl : sphereNode.place z.1 (ε z.1) (w 0, w 1 + 1 / 2) =
        extChartAt 𝓘(ℝ, E2) z.1 y := by
      have e1 : sobInv_LE2 ((w 0, w 1 + 1 / 2) - (0, 1 / 2)) = w := by
        rw [sobInv_LE2_apply]; simp only [Prod.fst_sub, Prod.snd_sub, sub_zero,
          add_sub_cancel_right]; exact single_add_single_eq w
      rw [gwIso_place, e1, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
        gwIso_extChartAt_self, sub_zero]
    change y = (extChartAt 𝓘(ℝ, E2) z.1).symm (sphereNode.place z.1 (ε z.1) (w 0, w 1 + 1 / 2))
    rw [hpl, (extChartAt 𝓘(ℝ, E2) z.1).left_inv hys]

/-- The disc centres `c, R c` and the involution swapping them. -/
lemma gwIso_append_R {n : ℕ} (c : Fin n → S2) (i : Fin (n + n)) :
    Fin.append c (fun a => gwIso_R (c a)) (Fin.append (Fin.natAdd n) (Fin.castAdd n) i) =
      gwIso_R (Fin.append c (fun a => gwIso_R (c a)) i) := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left, Fin.append_right]
  · simp only [Fin.append_left, Fin.append_right, gwIso_R_R]

lemma gwIso_append_same {n : ℕ} (ε : Fin n → ℝ) (i : Fin (n + n)) :
    Fin.append ε ε (Fin.append (Fin.natAdd n) (Fin.castAdd n) i) = Fin.append ε ε i := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left, Fin.append_right]
  · simp only [Fin.append_left, Fin.append_right]

lemma gwIso_append_inv {n : ℕ} (i : Fin (n + n)) :
    Fin.append (Fin.natAdd n) (Fin.castAdd n) (Fin.append (Fin.natAdd n) (Fin.castAdd n) i) =
      i := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left, Fin.append_right]
  · simp only [Fin.append_left, Fin.append_right]

lemma gwIso_append_pos {n : ℕ} {ε : Fin n → ℝ} (h : ∀ i, 0 < ε i) (i : Fin (n + n)) :
    0 < Fin.append ε ε i := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left]; exact h a
  · simp only [Fin.append_right]; exact h a

lemma gwIso_append_avoid {n : ℕ} {c : Fin n → S2} {ε : Fin n → ℝ}
    (h : ∀ i (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
      sphereNode.discPt (c i) (ε i) p ∉ sphereNode.nodalPts) (i : Fin (n + n)) (p : ℝ × ℝ)
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8) :
    sphereNode.discPt (Fin.append c (fun a => gwIso_R (c a)) i) (Fin.append ε ε i) p ∉
      sphereNode.nodalPts := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left]
    have e : Fin.append c (fun a => gwIso_R (c a)) (Fin.castAdd n a) = c a := Fin.append_left _ _ _
    exact (congrArg (fun z : S2 => sphereNode.discPt z (ε a) p ∉ sphereNode.nodalPts) e).mpr
      (h a p hp)
  · simp only [Fin.append_right]
    have e : Fin.append c (fun a => gwIso_R (c a)) (Fin.natAdd n a) = gwIso_R (c a) :=
      Fin.append_right _ _ _
    refine (congrArg (fun z : S2 => sphereNode.discPt z (ε a) p ∉ sphereNode.nodalPts) e).mpr ?_
    refine (congrArg (fun y : S2 => y ∉ sphereNode.nodalPts) (gwIso_discPt_R (c a) (ε a) p)).mpr ?_
    intro hN
    exact h a _ (by rw [gwIso_ψ_rad]; exact hp) (gwIso_R_nodalPts hN)

variable (u) in
/-- **Witness**: `sphereNode` carries an atlas of semi-norms along any `u : S² → E`, with the
holomorphic charts `χ` at `e₂` and `σ₁` at `-e₂`, `s₀ = 0`, and an `R`-symmetry. -/
theorem gwIso_exists_atlas :
    ∃ A : SectionAtlas (E := E) sphereNode u, A.nn = 2 ∧ Nonempty (gwIso_Sym A) := by
  obtain ⟨n, c, ε, hε, hav, hcov⟩ := gwIso_exists_discs
  have hcover : ∀ y : S2, (∃ i, ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      y = sphereNode.discPt (Fin.append c (fun a => gwIso_R (c a)) i) (Fin.append ε ε i) p) ∨
      ∃ j : Fin 2, y = gwIso_node j ∨ ∃ p : ℝ × ℝ, (0 : ℝ) + 1 ≤ p.1 ∧
        y = sphereNode.polar (gwIso_hol j) p := by
    intro y
    by_cases hyK : y ∈ ⋃ j, gwIso_Ox j
    · right
      obtain ⟨j, hyO⟩ := mem_iUnion.1 hyK
      refine ⟨j, ?_⟩
      obtain ⟨hys, hyb⟩ := hyO
      have hyb' : ‖gwIso_hol j y‖ < Real.exp (-2 * Real.pi * (0 + 1)) := mem_ball_zero_iff.1 hyb
      rcases sphereNode.eq_or_polar_of_small (gwIso_isHol j) _ hys hyb' with h | ⟨p, hp, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, hp.le, h⟩
    · left
      obtain ⟨i, p, hp, h⟩ := hcov y hyK
      have e1 : Fin.append c (fun a => gwIso_R (c a)) (Fin.castAdd n i) = c i :=
        Fin.append_left _ _ _
      have e2 : Fin.append ε ε (Fin.castAdd n i) = ε i := Fin.append_left _ _ _
      exact ⟨Fin.castAdd n i, p, hp,
        h.trans (congrArg₂ (fun (z : S2) (r : ℝ) => sphereNode.discPt z r p) e1.symm e2.symm)⟩
  let A : SectionAtlas (E := E) sphereNode u := {
    nd := n + n
    center := Fin.append c (fun a => gwIso_R (c a))
    ε := Fin.append ε ε
    ε_pos := gwIso_append_pos hε
    disc_chart := fun i p _ => ⟨Set.eq_univ_iff_forall.1 (S2_target _) _, gwIso_src _ _⟩
    disc_avoid := fun i p hp q hq hmem => gwIso_append_avoid hav i p hp ⟨q, hq, hmem⟩
    nn := 2
    node := gwIso_node
    hol := gwIso_hol
    s0 := fun _ => 0
    isHol := gwIso_isHol
    neck_chart := fun j p _ => ⟨by fin_cases j <;> exact mem_univ _, gwIso_src _ _⟩
    node_nodal := fun j => ⟨s(pt 2, -pt 2), rfl, by
      fin_cases j
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _⟩
    nodal_node := fun q hq x hx => by
      rw [show q = s(pt 2, -pt 2) from hq] at hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    cover := hcover }
  exact ⟨A, rfl, ⟨{
    πd := Fin.append (Fin.natAdd n) (Fin.castAdd n)
    πd_πd := gwIso_append_inv
    center_π := gwIso_append_R c
    ε_π := gwIso_append_same ε
    πn := Fin.rev
    πn_πn := Fin.rev_rev
    node_π := gwIso_node_rev
    s0_π := fun _ => rfl
    polar_π := fun j p _ => gwIso_polar_rev j p }⟩⟩

end Atlas

end GWMemoir
