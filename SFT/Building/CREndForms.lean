import SFT.Building.CRCoreForms

/-!
# The Cauchy–Riemann operator at a point with a weight, with values in the space of forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 11.2, 11.3 and §18.3.

The operator `𝒟₀(p, h) = ½ [∂_s w + J(p, w̄) ∂_t w]` of a puncture (`SFT/Building/CRCoreNodes.lean`), `w = (T s + c, q̄(p, t)) + h - h(x)`, with the coordinates `(s, t)`, `s ≥ 0`, of the
disc for both signs of the puncture, with values in the fixed space of the `(0,1)`-forms.

* `matOp`: a matrix as an operator between tuples.
* **`exists_endForm`**: `(p, h) ↦` the anti-linear form with the value `κ L 𝒟₀(p, h)` on `∂_s`, and `0` off the disc, is `C^∞` on every level. Here `L` is a linear map into the
  space of values of the forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (S1)
open SFT.Orbit

noncomputable section

namespace SFT.EndSystem

/-- A matrix as a linear map between tuples. -/
def matL {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : (ι → V) →L[ℝ] (κ → V) :=
  ContinuousLinearMap.pi fun j => ∑ i, A j i • ContinuousLinearMap.proj i

lemma matL_apply {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : ι → V) (j : κ) :
    matL A V x j = ∑ i, A j i • x i := by
  change (∑ i, A j i • (ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V)) x = _
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply]

/-- The operator of a matrix between tuples. -/
def matOp {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) (X : ScBanach) : ScOperator (vecSc ι X) (vecSc κ X) where
  lvl m := matL A (X m)
  incl_comm m x := funext fun j => by
    refine (congrArg (X.incl m) (matL_apply (V := X (m + 1)) A x j)).trans (Eq.trans ?_ (matL_apply (V := X m) A (fun i => X.incl m (x i)) j).symm)
    simp only [map_sum, map_smul]

lemma matOp_apply {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) (X : ScBanach) (m : ℕ) (x : (vecSc ι X) m) (j : κ) :
    matOp A X m x j = ∑ i, A j i • x i := matL_apply (V := X m) A x j

variable {X : NodedSurface} {W : EndSystem X} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}
  {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The Cauchy–Riemann operator at a point `x` with a weight, with values in the forms**: `(p, h) ↦ η`, where `η` is anti-linear with
`η(∂_s) = κ(z) L 𝒟₀(p, h)(s, t)` at `z = e^{-2π(s+it)}`, and `η = 0` off the disc. It is `C^∞` on every level, jointly in the parameters and in `h`. -/
theorem exists_endForm (B : W.EndBundle G) (h : W.IsDisk φ x) (hx : x ∈ W.pts) {κ : ℂ → ℝ} (hκ : W.IsCut x κ) (D : CRData P ι) (L : SFT.Orbit.Tgt ι →L[ℝ] G) :
    ∃ N : ∀ m, P × (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) m → (B.sp 2 le_rfl) m,
      SmoothLevels (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) (B.sp 2 le_rfl) univ N ∧ ∀ m p u,
      (∀ q : ℝ × ℝ, 0 ≤ q.1 → B.ev le_rfl m (X.polar φ q) (N m (p, u)) =
        B.antiForm φ (X.polar φ q) (κ (expPolar q) • L (punctExpr W (Nat.le_succ 2) φ x 1 D p u q))) ∧
      ∀ y ∉ φ.symm '' closedBall 0 1, B.ev le_rfl m y (N m (p, u)) = 0 := by
  classical
  let δ : ℕ → ℝ := fun m => W.w m x
  have hδ0 : 0 ≤ δ 0 := W.w_nonneg 0 x
  have hδ : StrictMono δ := W.mono x
  let M₁ := SobModel.restr 3 δ hδ0 hδ (Ioi 0) measurableSet_Ioi
  let M₀ := SobModel.restr 2 δ hδ0 hδ (Ioi 0) measurableSet_Ioi
  have hk1 : ∀ m, 2 ≤ M₁.k m := fun m => show 2 ≤ 3 + m by omega
  have hk0 : ∀ m, 2 ≤ M₀.k m := fun m => show 2 ≤ 2 + m by omega
  have hD : DerivPair M₁ M₀ := derivPair_restr le_rfl δ hδ0 hδ isOpen_Ioi
  let e : SFT.Orbit.Tgt ι ≃L[ℝ] (Option ι → ℝ) := (vecE ι).symm
  let d := Module.finrank ℝ G
  let e' : G ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ G).equivFun.toContinuousLinearEquiv
  -- the linear map in coordinates
  let A : Fin d → Option ι → ℝ := fun j o => e' (L (e.symm (Pi.single o 1))) j
  have hA : ∀ (v : SFT.Orbit.Tgt ι) j, ∑ o, A j o * e v o = e' (L v) j := fun v j => by
    have h1 : v = ∑ o, e v o • e.symm (Pi.single o 1) := by
      apply e.injective
      rw [map_sum]
      simp only [map_smul, e.apply_symm_apply]
      funext o
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h1]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A]
    exact Finset.sum_congr rfl fun o _ => mul_comm _ _
  obtain ⟨ρ, h1⟩ := exists_resOp h isSide_pos hk1 e (Nat.le_succ 2) hx (fun m => le_rfl) fun m => le_rfl
  obtain ⟨O⟩ := exists_formOps B h hx hκ isSide_pos hk0 e' le_rfl (fun m => rfl) fun m => rfl
  let T : ScOperator (vecSc (Option ι) (Neck.scRestrOff 2 δ hδ0 hδ (Ioi 0) measurableSet_Ioi)) (B.sp 2 le_rfl) := O.η.comp (matOp A _)
  refine ⟨fun m z => T m (D.crLvl hD m (z.1, ρ m z.2)), ⟨fun m => ?_, fun m p _ u => ?_⟩, fun m p u => ⟨fun q hq => ?_, fun y hy => O.eta_off m _ hy⟩⟩
  · exact ((T m).contDiff.comp ((D.contDiff_crLvl hD m).comp (contDiff_fst.prodMk ((ρ m).contDiff.comp contDiff_snd)))).contDiffOn
  · have e1 : ((ScBanach.const P).prod (finPiSc fun _ : Option ι => Neck.scRestrOff 3 δ hδ0 hδ (Ioi 0) measurableSet_Ioi)).toBase m (p, ρ m u) =
        (p, ρ 0 ((W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)).toBase m u)) := by
      rw [ScBanach.prod_toBase, ScBanach.const_toBase]; exact Prod.ext rfl (ρ.toBase_comm m u)
    exact (T.toBase_comm m _).trans (congrArg (T 0) ((D.toBase_crLvl hD m (p, ρ m u)).trans (congrArg _ e1)))
  obtain ⟨w, hw, hw'⟩ := O.η_apply m (matOp A _ m (D.crLvl hD m (p, ρ m u))) q hq
  refine hw.trans (congrArg _ ?_)
  rcases hq.eq_or_lt with h0 | hq
  · have hz : κ (expPolar q) = 0 := hκ.zero _ (by rw [GWMemoir.norm_expPolar, ← h0]; simp)
    refine e'.injective (funext fun j => ?_)
    rw [hw' hq j, hz, zero_mul, mul_zero, zero_smul, map_zero]; rfl
  let s₀ : Ici (0 : ℝ) := ⟨q.1, hq.le⟩
  have hsI : s₀.1 ∈ Ioi (0 : ℝ) := hq
  let K : Option ι → Neck.scRestrOff 3 δ hδ0 hδ (Ioi 0) measurableSet_Ioi m := ρ m u
  let g : ℝ × ℝ → SFT.Orbit.Tgt ι := endRd W (Nat.le_succ 2) φ x 1 u
  have hG : ∀ o (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) M₁ (hk1 m) (K o) (s, (t : S1)) = e (g (s, t)) o := fun o s t => h1 m u o s t
  have hdG : DifferentiableAt ℝ g q := differentiableAt_endRd (Nat.le_succ 2) le_rfl h u (by rw [one_mul]; exact hq.le)
  have hdo' : ∀ o v, fderiv ℝ (fun y => e (g y) o) q v = e (fderiv ℝ g q v) o := fun o v => by
    have h4 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) o).comp e.toContinuousLinearMap).hasFDerivAt.comp q hdG.hasFDerivAt).fderiv
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h4
  have ha : vecE ι (fun o => fnC (Ici 0) M₀ (hk0 m) (hD.ds m (K o)) (s₀, (q.2 : S1))) = fderiv ℝ g q (1, 0) := by
    rw [← (vecE ι).apply_symm_apply (fderiv ℝ g q (1, 0))]
    refine congrArg (vecE ι) (funext fun o => ?_)
    exact (fnC_deriv hD isSide_pos.half (hk1 m) (K o) (G := fun y => e (g y) o) (fun s t _ => hG o s t) s₀ hsI q.2).1.trans (hdo' o _)
  have hb : vecE ι (fun o => fnC (Ici 0) M₀ (hk0 m) (hD.dt m (K o)) (s₀, (q.2 : S1))) = fderiv ℝ g q (0, 1) := by
    rw [← (vecE ι).apply_symm_apply (fderiv ℝ g q (0, 1))]
    refine congrArg (vecE ι) (funext fun o => ?_)
    exact (fnC_deriv hD isSide_pos.half (hk1 m) (K o) (G := fun y => e (g y) o) (fun s t _ => hG o s t) s₀ hsI q.2).2.trans (hdo' o _)
  have hz : vecE ι (fun o => fnC (Ici 0) M₁ (hk1 m) (K o) (s₀, (q.2 : S1))) = g q := by
    rw [← (vecE ι).apply_symm_apply (g q)]
    exact congrArg (vecE ι) (funext fun o => hG o s₀ q.2)
  have h6 := fnC_crLvl D hD isSide_pos.half (hk1 m) p K s₀ q.2
  rw [ha, hb, hz] at h6
  have h7 : ∀ o, fnC (Ici 0) M₀ (hk0 m) (D.crLvl hD m (p, K) o) (s₀, (q.2 : S1)) = e (punctExpr W (Nat.le_succ 2) φ x 1 D p u q) o := fun o =>
    congrFun ((ContinuousLinearEquiv.eq_symm_apply _).2 h6) o
  refine e'.injective (funext fun j => ?_)
  have h8 : fnC (Ici 0) M₀ (hk0 m) (matOp A _ m (D.crLvl hD m (p, ρ m u)) j) (s₀, (q.2 : S1)) = e' (L (punctExpr W (Nat.le_succ 2) φ x 1 D p u q)) j := by
    rw [← hA]
    let Λ : (Neck.scRestrOff 2 δ hδ0 hδ (Ioi 0) measurableSet_Ioi) m →ₗ[ℝ] ℝ :=
      { toFun := fun w => fnC (Ici 0) M₀ (hk0 m) w (s₀, (q.2 : S1))
        map_add' := fun v w => congrFun (congrArg Subtype.val (map_add (SFT.fnEquiv M₀ isSide_pos.half m (hk0 m)) v w)) _
        map_smul' := fun c w => congrFun (congrArg Subtype.val (map_smul (SFT.fnEquiv M₀ isSide_pos.half m (hk0 m)) c w)) _ }
    refine (congrArg Λ (matOp_apply A _ m (D.crLvl hD m (p, ρ m u)) j)).trans ?_
    refine (map_sum Λ _ _).trans (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_smul, smul_eq_mul]
    exact congrArg (A j o * ·) (h7 o)
  have h9 := hw' hq.le j
  simp only [one_mul] at h9
  rw [h9, map_smul, Pi.smul_apply, smul_eq_mul]
  exact congrArg (κ (expPolar q) * ·) h8

end SFT.EndSystem
