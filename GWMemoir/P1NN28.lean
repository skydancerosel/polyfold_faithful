import GWMemoir.P1NN27

/-!
# Two ghost-bubble charts of one stratum: the near rest on the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the neck
blocks `(c, β⁺(v⁺ − c))`), Prop 4.12 and Thm 5.7 (the composition with smooth functions) and
Lemmas 3.14–3.17 (the transitions between charts of the same type), for the ghost-bubble charts
of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the ghost sphere the new section of the transition over `a = 0` is `η' = G(w, η)`
(`GWMemoir.p1nn_ghost_read_small`).  The near rest `p1nnRestN p1nnChiN η'`
(`GWMemoir.P1NN27`) is `(1 − χ) G(w, η)` there, `χ = p1nnChiN`.  On the neck at `inr e₂`
(`s₀ = 1`) the polar point is `inr σ(s + 1, t)`, `χ(σ(s + 1, t)) = κ(s)` (`p1nnKapN`), and the
target composition of `GWMemoir.P1MobComp` with background `U = 0`,

  `(c, r) ↦ (G_w(c), G_w(c + r) − G_w(c))`,

followed by the neck operator `p1nnNPi` of `GWMemoir.P1NN25`,
`(c', r') ↦ (c', (1 − κ) r' − κ β⁺ c')`,
sends the old neck block of `η` at `inr e₂` to the neck block of the near rest there
(**`p1nn_ghostNeck_rep`**): `β⁺ = 1` on `s ≥ 1`, where `c + r = η`, and `κ = 1` on `s < 3/2`.
The disc blocks of the near rest on the ghost sphere are read off from this neck block by the
disc operator of `GWMemoir.P1NN26` (**`p1nn_ghostDisc_rep`**), since the near rest vanishes
there at height `≤ H(5/2)`.

* `p1nn_polar_ghost`, `p1nn_neckRep_ghost`: the polar points and the neck representative of
  `p1NAtlas` at `inr e₂`;
* `p1nn_chiN_expPolar`: `χ(σ(s + 1, t)) = κ(s)`;
* `p1nn_mc_val0`: the target composition with `U = 0` pointwise;
* `p1nn_oldB_isScSmooth`: the neck block at a node is sc-smooth in the blocks;
* **`p1nn_ghostNeck_isScSmooth`**: `v ↦ p1nnNPi(p1mcNeck(w, (v_j, 0)))` is sc-smooth.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The neck at `inr e₂` -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

include hA in
/-- The polar points of the neck at `inr e₂` (`s₀ = 1`). -/
lemma p1nn_polar_ghost (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn} (hj : A.node j = Sum.inr (pt 2))
    (p : ℝ × ℝ) : twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2) =
      Sum.inr (nodeU_chart.symm (expPolar (p.1 + 1, p.2))) := by
  have hhol : A.hol j = holChartInr := by rw [hA j, hj]; rfl
  rw [hhol, hs j]
  change holChartInr.symm (expPolar (p.1 + 1, p.2)) = _
  exact nodeSec_holChartInr_symm _

include hA in
/-- **The neck representative of `p1NAtlas` at `inr e₂`**: `β⁺(s)(e_k*(η(inr σ(s + 1, t))) −
e_k*(η(inr e₂)))`. -/
lemma p1nn_neckRep_ghost (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn} (hj : A.node j = Sum.inr (pt 2))
    (k : Fin p1mcN) (η : Section E2 twoSpheres) (p : ℝ × ℝ) :
    neckRep (p1NAtlas A hA) j k η p = Real.smoothTransition p.1 *
      (crd k (η (Sum.inr (nodeU_chart.symm (expPolar (p.1 + 1, p.2))))) -
        crd k (η (Sum.inr (pt 2)))) := by
  change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) (p1NFold (A.node j))
      (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))
      (η (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) - crd k (η (A.node j))) = _
  rw [p1nn_polar_ghost hA hs hj, hj]
  simp only [p1NFold_inr]
  rw [tangentCoordChange_self p1nn_pt2_src]

/-- **`χ(σ(s + 1, t)) = κ(s)`** for `χ = p1nnChiN`. -/
lemma p1nn_chiN_expPolar (p : ℝ × ℝ) :
    p1nnChiN (nodeU_chart.symm (expPolar (p.1 + 1, p.2))) = p1nnKapN p.1 := by
  change 1 - Real.smoothTransition ((p1nsHt (nodeU_chart.symm (expPolar (p.1 + 1, p.2))) -
    p1nnHs (5 / 2)) / (p1nnHs (21 / 8) - p1nnHs (5 / 2))) = _
  rw [p1nsHt_polar]
  rfl

/-- `χ(e₂) = 0` for `χ = p1nnChiN`. -/
lemma p1nnChiN_pt2 : p1nnChiN (pt 2) = 0 := by
  change 1 - p1nsCut _ _ (pt 2) = 0
  rw [p1nsCut_eq_one p1nnChiN_lohi (by rw [p1nsHt_pt2]; exact (p1nnHs_lt_one _).le), sub_self]

end Neck

/-! ## 2. The target composition with background `0` -/

section Comp

variable {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The target composition with background `0`**: the remainder of the new block is
`G_w(c + r) − G_w(c)` almost everywhere, coordinate `k`. -/
theorem p1nn_mc_val0 (w : Fin d → ℝ) (b : (p1mcNB δ h0 hmono) 0) (k : Fin p1mcN) :
    (H.val ((p1mcNeck hG δ h0 hmono (w, (b, 0)) k :
        ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).2) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      crd k (G (w, ncAny_vec fun l => (b l).1 + (H.val (b l).2 : ℝ × ℝ → ℝ) x)) -
        crd k (G (w, ncAny_vec fun l => (b l).1)) := by
  have hz : (H.val (0 : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 :=
    Lp.coeFn_zero ℝ 2 cyl
  filter_upwards [p1mc_val hG (w, (b, 0)) k, hz] with x e1 e2
  rw [e1]
  have e3 : ∀ l, (H.val (p1mcU δ h0 hmono 0 (0 : (p1mcNU δ h0 hmono) 0) l) : ℝ × ℝ → ℝ) x = 0 :=
    fun _ => e2
  simp only [e3, zero_add, sub_zero]
  rfl

/-- The constant of the new block with background `0`: `G_w(c)`. -/
theorem p1nn_mc_const0 (w : Fin d → ℝ) (b : (p1mcNB δ h0 hmono) 0) (k : Fin p1mcN) :
    (p1mcNeck hG δ h0 hmono (w, (b, 0)) k : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).1 =
      crd k (G (w, ncAny_vec fun l => (b l).1)) :=
  p1mc_const hG (w, (b, 0)) k

end Comp

/-! ## 3. The neck block of the near rest at `inr e₂` -/

section GhostNeck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)

include hA in
/-- **The neck block of the near rest at `inr e₂`**: for `η' = G(w, η)` on the ghost sphere and
a pair of neck blocks `b` of `η` at `inr e₂` (in `p1NAtlas`), `p1nnNPi(p1mcNeck(w, (b, 0)))` is
the neck block of `p1nnRestN p1nnChiN η'` at `inr e₂` in the constant atlas. -/
theorem p1nn_ghostNeck_rep (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn} (hj : A.node j = Sum.inr (pt 2))
    (w : Fin d → ℝ) {η η' : Section E2 twoSpheres}
    (hη' : ∀ y, η' (Sum.inr y) = G (w, η (Sum.inr y)))
    (b : (p1mcNB δ h0 hmono) 0)
    (hb : ∀ l, (b l).1 = neckConst (p1NAtlas A hA) j l η ∧
      (H.val (b l).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1NAtlas A hA) j l η) (k : Fin p1mcN) :
    (p1nnNPi δ h0 hmono 0 (p1mcNeck hG δ h0 hmono (w, (b, 0))) k).1 =
        neckConst (p1nsCst E2 A) j k (p1nnRestN p1nnChiN η') ∧
      (H.val (p1nnNPi δ h0 hmono 0 (p1mcNeck hG δ h0 hmono (w, (b, 0))) k).2 :
          ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1nsCst E2 A) j k (p1nnRestN p1nnChiN η') := by
  -- the old constant is `η(inr e₂)`
  have hc : (ncAny_vec fun l => (b l).1) = η (Sum.inr (pt 2)) := by
    have e : (fun l => (b l).1) = fun l => crd l (η (Sum.inr (pt 2))) := funext fun l => by
      rw [(hb l).1]
      change crd l (η (A.node j)) = _
      rw [hj]
    rw [e, ncAny_vec_crd]
  have hc' : crd k (G (w, ncAny_vec fun l => (b l).1)) = crd k (η' (Sum.inr (pt 2))) := by
    rw [hc, hη']
  have hnode : p1nnRestN p1nnChiN η' (A.node j) = η' (Sum.inr (pt 2)) := by
    rw [hj, p1nn_restN_inr, p1nnChiN_pt2, sub_zero, one_smul]
  have hconst : neckConst (p1nsCst E2 A) j k (p1nnRestN p1nnChiN η') =
      crd k (η' (Sum.inr (pt 2))) := by
    change crd k (p1nnRestN p1nnChiN η' (A.node j)) = _
    rw [hnode]
  refine ⟨?_, ?_⟩
  · rw [p1nnNPi_fst, p1nn_mc_const0, hc', hconst]
  · filter_upwards [p1nnNPi_snd δ h0 hmono (p1mcNeck hG δ h0 hmono (w, (b, 0))) k,
      p1nn_mc_val0 hG w b k, ae_all_iff.2 fun l => (hb l).2] with x e1 e2 e3
    rw [e1, e2, p1nn_mc_const0, hc', p1ns_neckRep_cst, hnode]
    set σ : S2 := nodeU_chart.symm (expPolar (x.1 + 1, x.2)) with hσ
    have hpol : twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2) = Sum.inr σ :=
      p1nn_polar_ghost hA hs hj x
    rw [hpol, p1nn_restN_inr, p1nn_chiN_expPolar, map_smul, smul_eq_mul]
    by_cases h32 : 3 / 2 ≤ x.1
    · have hβ : Real.smoothTransition x.1 = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have hv : (ncAny_vec fun l => (b l).1 + (H.val (b l).2 : ℝ × ℝ → ℝ) x) = η (Sum.inr σ) := by
        have e : (fun l => (b l).1 + (H.val (b l).2 : ℝ × ℝ → ℝ) x) =
            fun l => crd l (η (Sum.inr σ)) := funext fun l => by
          rw [e3 l, p1nn_neckRep_ghost hA hs hj l η x, hβ, (hb l).1]
          change crd l (η (A.node j)) + 1 * (crd l (η (Sum.inr σ)) -
            crd l (η (Sum.inr (pt 2)))) = _
          rw [hj]; ring
        rw [e, ncAny_vec_crd]
      rw [hv, ← hη', hβ]
      ring
    · rw [p1nnKapN_one (not_le.1 h32)]
      ring

include hA in
/-- **The near rest vanishes on the ghost sphere at height `≤ H(5/2)`**, whence its ghost disc
blocks from the neck block at `inr e₂`: for a disc `i` centred on the ghost sphere there is an
sc-operator `T` with `T(p1nnNPi(p1mcNeck(w, (b, 0)))_k)` the disc block of the near rest. -/
theorem p1nn_ghostDisc_rep (hGc : GlueCharts A) (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn}
    (hj : A.node j = Sum.inr (pt 2)) (i : Fin A.nd) {z : S2} (hz : A.center i = Sum.inr z) :
    ∃ T : ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono),
      ∀ (w : Fin d → ℝ) {η η' : Section E2 twoSpheres},
        (∀ y, η' (Sum.inr y) = G (w, η (Sum.inr y))) →
        ∀ (b : (p1mcNB δ h0 hmono) 0),
        (∀ l, (b l).1 = neckConst (p1NAtlas A hA) j l η ∧
          (H.val (b l).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1NAtlas A hA) j l η) →
        ∀ k : Fin p1mcN,
          (H.val (T 0 (p1nnNPi δ h0 hmono 0 (p1mcNeck hG δ h0 hmono (w, (b, 0))) k)) :
            ℝ × ℝ → ℝ) =ᵐ[cyl] discRep (p1nsCst E2 A) i k (p1nnRestN p1nnChiN η') := by
  obtain ⟨T, hT⟩ := p1nn_discOp_rep_side hA hGc δ h0 hmono false hs hj i hz
  refine ⟨T, fun w η η' hη' b hb k => ?_⟩
  obtain ⟨h1, h2⟩ := p1nn_ghostNeck_rep hA δ h0 hmono hG hs hj w hη' b hb k
  exact hT _ (fun y hy => p1nn_restN_low false η' hy) _ k h1 h2

end GhostNeck

/-! ## 4. The neck block at a node as an sc-operator, and sc-smoothness -/

section Op

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The pair of neck blocks at the node `j`**, `v ↦ (v_{j,l})_l`, is sc-smooth. -/
lemma p1nn_oldB_isScSmooth (j : Fin A.nn) :
    IsScSmooth (E := blocks A δ h0 hmono) (F := p1mcNB δ h0 hmono) univ
      (p1nnOldB δ h0 hmono j) := by
  have hU := isScDomain_univ (blocks A δ h0 hmono)
  refine p1nn_isScSmooth_finPi hU fun l => ?_
  have h1 := ((finPiSc fun _ : Fin A.nd × Fin p1mcN => Neck.scCyl δ h0 hmono).prodSndOp
    (finPiSc fun _ : Fin A.nn × Fin p1mcN => Neck.scCylC δ h0 hmono)).isScSmooth hU
  have h2 := (ntProjOp (fun _ : Fin A.nn × Fin p1mcN => Neck.scCylC δ h0 hmono) (j, l)).isScSmooth
    (isScDomain_univ _)
  exact IsScSmooth.comp hU (isScDomain_univ _) h2 h1 (mapsTo_univ _ _)

/-- **Old neck block in `p1NAtlas`**: the components of the neck block of a representative. -/
lemma p1nn_oldB_rep {hA : IsStdNeck A} {η : Section E2 twoSpheres}
    {v : (blocks (p1NAtlas A hA) δ h0 hmono) 0} (hv : IsRep (A := p1NAtlas A hA) η v)
    (j : Fin A.nn) (l : Fin p1mcN) :
    (p1nnOldB δ h0 hmono j v l).1 = neckConst (p1NAtlas A hA) j l η ∧
      (H.val (p1nnOldB δ h0 hmono j v l).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
        neckRep (p1NAtlas A hA) j l η :=
  hv.2 j l

variable {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)

/-- **The near ghost neck block is sc-smooth in the blocks**: for `w` fixed and every node `j`,
`v ↦ p1nnNPi(p1mcNeck(w, (v_j, 0)))` is sc-smooth on the blocks. -/
theorem p1nn_ghostNeck_isScSmooth (w : Fin d → ℝ) (j : Fin A.nn) :
    IsScSmooth (E := blocks A δ h0 hmono) (F := p1mcNB δ h0 hmono) univ fun v =>
      p1nnNPi δ h0 hmono 0 (p1mcNeck hG δ h0 hmono (w, (p1nnOldB δ h0 hmono j v, 0))) := by
  have hU := isScDomain_univ (blocks A δ h0 hmono)
  have hw : IsScSmooth (E := blocks A δ h0 hmono) (F := ScBanach.const (Fin d → ℝ)) univ
      fun _ => w :=
    isScSmooth_const_of_mem_smooth hU
      ((ScScale.mem_smooth_iff _).2 fun m => ⟨w, ScBanach.const_toBase _ m w⟩)
  have h0' : IsScSmooth (E := blocks A δ h0 hmono) (F := p1mcNU δ h0 hmono) univ fun _ => 0 :=
    isScSmooth_const_of_mem_smooth hU (Submodule.zero_mem _)
  have hb := p1nn_oldB_isScSmooth (A := A) δ h0 hmono j
  have hin : IsScSmooth (E := blocks A δ h0 hmono) (F := p1mcDom d δ h0 hmono) univ fun v =>
      (w, (p1nnOldB δ h0 hmono j v, 0)) :=
    hw.scPair hU (hb.scPair hU h0')
  have h1 := IsScSmooth.comp hU (isScDomain_univ _) (p1mc_isScSmooth hG δ h0 hmono) hin
    (mapsTo_univ _ _)
  exact IsScSmooth.comp hU (isScDomain_univ _)
    ((p1nnNPi δ h0 hmono).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)

end Op

end GWMemoir
