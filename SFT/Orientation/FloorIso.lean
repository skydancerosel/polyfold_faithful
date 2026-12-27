import SFT.Orientation.FloorPull

/-!
# The orientation of the operator of a floor and isomorphisms of surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4 and Lecture 11.1.

Let `e : X ≅ Y` be an isomorphism of surfaces and `(a, u) = (a' + c, u') ∘ e` with a locally constant `c`; `(a, u)` is written with an embedding `Φ` of the target, `(a', u')` with `Φ'`. The data on `Y` are composed with `e` (`DomainVar.pull`, `PunctChoice.pullL`, `FloorLevels.pull`,
`PointCon.pull`, `OrbitData.pull`).

* `hasLimits_tanG`: the vector field of the constants for `Φ`, taken to `Φ'`, has the limits of the field of the constants for `Φ'`.
* `exists_carrySec`: the isomorphism `(c, s) ↦ (c, S s + L c)` of the sections with constants, with the values `ξ'(e(y)) = g_y ξ(y)`, `g_y (r, TΦ v) = (r, TΦ' v)`.
* **`floorSecOr_iso`**, **`floorSurfOr_iso`**: the isomorphism of the variables given by the values takes the orientation of the operator of the floor on `X`, for the composed data, to the one on `Y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ} (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')

/-! ## 1. The fields of the constants for two embeddings -/

section Fields

variable {Y : NodedSurface} {W : EndSystem Y} {a : Y.S → ℝ} {u : Y.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D : PunctChoice W J a u)

/-- The fields of the constants at all punctures as a sum. -/
theorem PunctChoice.fields_sum (z : W.Γ → ℝ × ℝ) (y : Y.S) : (D.fields 𝒜 h).X z y = ∑ x, (D x).field 𝒜 (z x) y := by
  change ((∑ i, ((D i).fields 𝒜 h (Or.inl i.2)).X ∘ₗ LinearMap.proj i : (W.Γ → ℝ × ℝ) →ₗ[ℝ] Y.S → ℝ × (ι → ℝ)) z) y = _
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

/-- **The field of the constants for `Φ`, taken to `Φ'`, has the limits given by the same constants.** -/
theorem hasLimits_tanG (z : W.Γ → ℝ × ℝ) : HasLimits 𝒜' D z fun y => (tanBun 𝒜 𝒜' h).G y ((D.fields 𝒜 h).X z y) where
  smooth y hy := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, (ℝ × (ι → ℝ)) →L[ℝ] (ℝ × (ι' → ℝ))) ∞ (tanBun 𝒜 𝒜' h).G y := (contDiff_tanP 𝒜 𝒜').contMDiff.contMDiffAt.comp y (smooth_emb 𝒜 (h.smooth y hy).2)
    exact h1.clm_apply ((D.fields 𝒜 h).smooth z y hy)
  proj y _ := by
    obtain ⟨v, hv⟩ := exists_aP 𝒜 (u y) ((D.fields 𝒜 h).X z y)
    change 𝒜'.aP _ (tanChange 𝒜 𝒜' _ (𝒜.aP _ _)) = tanChange 𝒜 𝒜' _ (𝒜.aP _ _)
    rw [hv, tanChange_apply, aP_tan]
  punct x k m := by
    let Dx := D x
    -- `g` of the difference between the field and `b ∂_a + λ A R` decays
    have g1 : Asy (fun m => W.w m x) (fun p => (tanBun 𝒜 𝒜' h).G (Y.polar Dx.φ p)) fun p => tanChange 𝒜 𝒜' (Φ (Dx.q p.2)) ∘L 𝒜.aP (Φ (Dx.q p.2)) :=
      (Dx.end_.asy_emb 𝒜 (h.eventually x.1).2).comp_loop (w := fun t => Φ (Dx.q t)) (Dx.end_.smooth_loop 𝒜) Dx.end_.per_loop (contDiff_tanP 𝒜 𝒜')
    have e1 : ∀ y, (tanBun 𝒜 𝒜' h).G y (constSec H Φ u ((z x).1, (z x).2 * Dx.A) y) = constSec H Φ' u ((z x).1, (z x).2 * Dx.A) y := fun y => by
      have := tanBun_apply 𝒜 𝒜' h y (z x).1 (((z x).2 * Dx.A) • H.reeb (u y))
      rw [map_smul, map_smul] at this; exact this
    have h2 : P1WiEnd k (W.w m x) fun p => constSec H Φ' u ((z x).1, (z x).2 * Dx.A) (Y.polar Dx.φ p) - (tanBun 𝒜 𝒜' h).G (Y.polar Dx.φ p) (Dx.field 𝒜 (z x) (Y.polar Dx.φ p)) := by
      have h3 := (g1.bdd.clm (ContinuousLinearMap.id ℝ _)).mul_end (Dx.end_sub_constSec 𝒜 h (z x) k m)
      refine h3.congr (s₁ := 0) fun p _ => ?_
      change (tanBun 𝒜 𝒜' h).G _ (_ - _) = _
      rw [map_sub, e1]
    have h4 := Dx.end_sub_constSec 𝒜' h (z x) k m
    have h5 := (Dx.asy_field 𝒜' h (z x)).cls k m
    obtain ⟨s, hs⟩ := Dx.end_.hol.exists_polar_mem (nhdsWithin_le_nhds (D.fields_near 𝒜 h z x))
    refine ((h4.add (h2.clm (-ContinuousLinearMap.id ℝ (ℝ × (ι' → ℝ))))).add h5).congr (s₁ := s) fun p hp => ?_
    rw [show (D.fields 𝒜 h).X z (Y.polar (D x).φ p) = (D x).field 𝒜 (z x) (Y.polar (D x).φ p) from (hs p hp).2]
    simp only [_root_.neg_apply, ContinuousLinearMap.id_apply]
    abel
  node x hx hΓ := by
    obtain ⟨φ, hφ⟩ := Y.exists_isHolChart x
    have h0 := D.fields_off 𝒜 h z hx hΓ
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds h0)
    refine ⟨φ, hφ, fun k m => (end_zero (W.w_nonneg m x)).congr (s₁ := s) fun p hp => ?_⟩
    rw [show (D.fields 𝒜 h).X z (Y.polar φ p) = 0 from (hs p hp).2, h0.self_of_nhds, map_zero, map_zero, sub_zero]
  pair x y hxy := by
    rw [(D.fields_off 𝒜 h z (mem_pts_left W hxy) (W.disj _ hxy x (Sym2.mem_mk_left _ _))).self_of_nhds, (D.fields_off 𝒜 h z (mem_pts_right W hxy) (W.disj _ hxy y (Sym2.mem_mk_right _ _))).self_of_nhds, map_zero, map_zero]

end Fields

/-! ## 2. The sections with constants -/

variable {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ}
  (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W.Γ] [Fintype W'.Γ]
  (D₁ : PunctChoice W' J a' u') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-- **The composed field of the constants.** -/
theorem fields_pullL (z : W.Γ → ℝ × ℝ) {y : X.S} (hy : y ∉ W.pts) : ((D₁.pullL hc hl ha hu).fields 𝒜 h).X z y = (D₁.fields 𝒜 h').X (fun x => z ((punctE hc).symm x)) (e.φ y) := by
  rw [PunctChoice.fields_sum, PunctChoice.fields_sum, ← (punctE hc).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply, PunctData.field, PunctData.field, hu y hy]
  rfl

/-- The constants at the punctures of `X` and of `Y`. -/
def constE : (W.Γ → ℝ × ℝ) ≃L[ℝ] (W'.Γ → ℝ × ℝ) := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ × ℝ) (punctE hc)

theorem constE_apply (z : W.Γ → ℝ × ℝ) : constE hc z = fun x => z ((punctE hc).symm x) := funext fun x => by
  obtain ⟨x, rfl⟩ := (punctE hc).surjective x
  rw [Equiv.symm_apply_apply]
  exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ × ℝ) (punctE hc) z x

theorem constE_rot (z : W.Γ → ℝ × ℝ) : constE hc (constRot (D₁.pullL hc hl ha hu) z) = constRot D₁ (constE hc z) := funext fun x => by
  obtain ⟨x, rfl⟩ := (punctE hc).surjective x
  rw [constE_apply, constE_apply, constRot_apply]
  beta_reduce
  rw [Equiv.symm_apply_apply, constRot_apply]
  rfl

/-- The sections with constants have values in the fibres of the bundle. -/
theorem aP_fullEv (D₀ : PunctChoice W J a u) (q : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {y : X.S} (hy : y ∉ W.pts) : 𝒜.aP (Φ (u y)) (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y q) = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y q := by
  rw [fullEv_apply, map_add]
  exact congrArg₂ (· + ·) (((mem_secs _).1 (sev_mem (isMatched_mapBundle 𝒜 h) q.2)).2 y hy) ((D₀.fields 𝒜 h).proj q.1 y hy)

variable {𝒜 𝒜' h h'} in
/-- **The isomorphism of the sections with constants**, `(c, s) ↦ (c, S s + L c)`, with the values `ξ'(e(y)) = g_y ξ(y)`. -/
theorem exists_carrySec (ho' : HasOrbitEnds W' J a' u') {S : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜' h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m}
    (hS : ∀ v, ∀ y ∉ W.pts, sev (isMatched_mapBundle 𝒜' h') (hℓ.trans (Nat.le_succ ℓ)) m (e.φ y) (S v) = tanG e 𝒜 𝒜' u' y (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v)) :
    ∃ L : (W.Γ → ℝ × ℝ) →L[ℝ] (sec (isMatched_mapBundle 𝒜' h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m,
      ∀ (w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ), ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) (triE (constE hc) S L w) =
        tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ y w) := by
  choose q hq1 hq2 using fun z : W.Γ → ℝ × ℝ => exists_reps_map 𝒜' h' D₁ (hasLimits_tanG 𝒜 𝒜' h' D₁ (constE hc z)) hℓ m
  have uni : ∀ {p p' : Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ}, (∀ y ∉ W'.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ y p = fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ y p') → p = p' := fun {p p'} e =>
    sub_eq_zero.1 (fullEv_injective (D₀ := D₁) ho' fun y hy => by rw [map_sub, e y hy, sub_self])
  let L₀ : (W.Γ → ℝ × ℝ) →ₗ[ℝ] (sec (isMatched_mapBundle 𝒜' h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m :=
    { toFun := fun z => (q z).2
      map_add' := fun z z' => congrArg Prod.snd (uni (p := q (z + z')) (p' := q z + q z') fun y hy => by
        rw [map_add, hq2 _ y hy, hq2 _ y hy, hq2 _ y hy, map_add, map_add]; exact map_add _ _ _)
      map_smul' := fun r z => congrArg Prod.snd (uni (p := q (r • z)) (p' := r • q z) fun y hy => by
        rw [map_smul, hq2 _ y hy, hq2 _ y hy, map_smul, map_smul]; exact map_smul ((tanBun 𝒜 𝒜' h').G y) r _) }
  refine ⟨LinearMap.toContinuousLinearMap L₀, fun w y hy => ?_⟩
  have hy' : e.φ y ∉ W'.pts := fun h1 => hy ((hc.pts y).2 h1)
  have e1 := hq2 w.1 _ hy'
  rw [fullEv_apply, hq1] at e1
  rw [fullEv_apply, fullEv_apply, map_add, fields_pullL 𝒜 hc hl ha hu h h' D₁ w.1 hy, ← constE_apply]
  change sev (isMatched_mapBundle 𝒜' h') (hℓ.trans (Nat.le_succ ℓ)) m (e.φ y) (S w.2 + (q w.1).2) + (D₁.fields 𝒜' h').X (constE hc w.1) (e.φ y) = _
  rw [map_add, hS _ y hy, add_assoc, e1]
  rfl

/-! ## 3. The orientations -/

variable [Nonempty X.S] [Nonempty Y.S] {Z' : Set Y.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱' : DomainVar Y.j Z' V) {I : Type} [Fintype I] [DecidableEq I] {𝓁' : FloorLevels W' I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦' : PointCon 𝓁' ι' P N) (hW : W.pts ⊆ e.φ ⁻¹' Z') (hW' : W'.pts ⊆ Z') (ht : (𝒦'.pull hc 𝒜 𝒜' u').IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ' a' u')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (c₁ : ConstraintCut ((𝒦'.pull hc 𝒜 𝒜' u').conV 𝒜 h (D₁.pullL hc hl ha hu) hℓ m V) X₁) (c₂ : ConstraintCut (𝒦'.conV 𝒜' h' D₁ hℓ m V) X₂)

/-- **The orientation of the operator of a floor and isomorphisms of surfaces.** `S`, `T` are isomorphisms of the sections which vanish at the punctures and of the forms, `S` with the values `(S s)(e(y)) = g_y s(y)`. The isomorphism `Θ` does not change the variation of the complex structure `v`, and
the values correspond to each other by `ξ'(e(y)) = g_y ξ(y)`. -/
theorem floorSecOr_iso (ho : HasOrbitEnds W J a u) (ho' : HasOrbitEnds W' J a' u') {S : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜' h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m}
    {T : (mapBundle 𝒜 h).sp ℓ hℓ m ≃L[ℝ] (mapBundle 𝒜' h').sp ℓ hℓ m} (hN : Orientation.Near S T (floorSec 𝒜 h ho hℓ m) (floorSec 𝒜' h' ho' hℓ m))
    (hS : ∀ v, ∀ y ∉ W.pts, sev (isMatched_mapBundle 𝒜' h') (hℓ.trans (Nat.le_succ ℓ)) m (e.φ y) (S v) = tanG e 𝒜 𝒜' u' y (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v)) (τ : Or (Orientation.zK (I → ℝ))) :
    ∃ (Θ : LinearMap.ker (cutLevel c₁ ((𝓁'.pull hc).lev m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ T (floorSplit 𝒜 h ho (D₁.pullL hc hl ha hu) hℓ m (𝒱'.pull e) (𝒦'.pull hc 𝒜 𝒜' u') hW c₁).op (floorSplit 𝒜' h' ho' D₁ hℓ m 𝒱' 𝒦' hW' c₂).op),
      (∀ x, (c₂.incl ((floorSplit 𝒜' h' ho' D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (Θ x))).1 = (c₁.incl ((floorSplit 𝒜 h ho (D₁.pullL hc hl ha hu) hℓ m (𝒱'.pull e) (𝒦'.pull hc 𝒜 𝒜' u') hW c₁).incl x)).1 ∧
        ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) (c₂.incl ((floorSplit 𝒜' h' ho' D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (Θ x))).2 =
          tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ y (c₁.incl ((floorSplit 𝒜 h ho (D₁.pullL hc hl ha hu) hℓ m (𝒱'.pull e) (𝒦'.pull hc 𝒜 𝒜' u') hW c₁).incl x)).2)) ∧
      ∀ o : Or (floorSec 𝒜 h ho hℓ m), glue hΘ (floorSecOr 𝒜 h ho (D₁.pullL hc hl ha hu) hℓ m (𝒱'.pull e) (𝒦'.pull hc 𝒜 𝒜' u') hW ht c₁ τ o) = floorSecOr 𝒜' h' ho' D₁ hℓ m 𝒱' 𝒦' hW' ht' c₂ τ (glue hN o) := by
  obtain ⟨L, hL⟩ := exists_carrySec hc hl ha hu D₁ hℓ m ho' hS
  -- the representatives of the values
  have rep : ∀ w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, Reps m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (triE (constE hc) S L w)
      fun y => tanG e 𝒜 𝒜' u' (e.φ.symm y) (fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ (e.φ.symm y) w) := fun w y hy => by
    have h1 := hL w (e.φ.symm y) (symm_notMem hc hy)
    rwa [e.φ.apply_symm_apply] at h1
  have r0 : ∀ w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, Reps m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ w fun y => fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ y w := fun _ _ _ => rfl
  have lv : ∀ w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, ∀ i, 𝓁'.lvl (fun y => tanG e 𝒜 𝒜' u' (e.φ.symm y) (fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ (e.φ.symm y) w)) i =
      (𝓁'.pull hc).lvl (fun y => fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ y w) i := fun w i => 𝓁'.lvl_pull hc (fun y hy => by
    beta_reduce
    rw [e.φ.symm_apply_apply]
    exact tanG_fst 𝒜 𝒜' hu hy (aP_fullEv 𝒜 h hℓ m _ w hy)) i
  have H1 : ∀ w, 𝒦'.con m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (triE (constE hc) S L w) = (𝒦'.pull hc 𝒜 𝒜' u').con m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ w := fun w => by
    refine ((rep w).con 𝒦').trans (Eq.trans (funext fun p => ?_) ((r0 w).con (𝒦'.pull hc 𝒜 𝒜' u')).symm)
    have e1 : e.φ (e.φ.symm (𝒦'.pt p)) = 𝒦'.pt p := e.φ.apply_symm_apply _
    change 𝒦'.L p (_ - (_, 0)) = 𝒦'.L p (tanG e 𝒜 𝒜' u' (e.φ.symm (𝒦'.pt p)) (_ - ((𝓁'.pull hc).lvl _ (𝓁'.fl (e.φ (e.φ.symm (𝒦'.pt p)))), 0)))
    refine congrArg (𝒦'.L p) (Eq.symm ((map_sub _ _ _).trans (congrArg₂ (· - ·) rfl ((tanG_one 𝒜 𝒜' _ _).trans ?_))))
    rw [lv w, e1]
  have H2 : ∀ w, 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (triE (constE hc) S L w) = (𝓁'.pull hc).lev m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ w := fun w =>
    funext fun i => ((rep w).lev i).trans ((lv w i).trans ((r0 w).lev i).symm)
  have H3 : ∀ w, triE (constE hc) S L (floorShiftMap 𝒜 h (D₁.pullL hc hl ha hu) hℓ m (𝓁'.pull hc) w) = floorShiftMap 𝒜' h' D₁ hℓ m 𝓁' w := fun w => by
    refine sub_eq_zero.1 (fullEv_injective (hℓ := hℓ) (m := m) (D₀ := D₁) ho' fun y hy => ?_)
    rw [map_sub, reps_floorShift 𝒜' h' D₁ hℓ m 𝓁' w y hy, rep _ y hy]
    beta_reduce
    rw [reps_floorShift 𝒜 h (D₁.pullL hc hl ha hu) hℓ m (𝓁'.pull hc) w _ (symm_notMem hc hy)]
    change tanG e 𝒜 𝒜' u' _ (w (𝓁'.fl (e.φ (e.φ.symm y))), 0) - (w (𝓁'.fl y), 0) = 0
    rw [tanG_one, e.φ.apply_symm_apply, sub_self]
  obtain ⟨Θ, hΘ, h1, h2⟩ := floorSecOr_carry 𝒜 h ho (D₁.pullL hc hl ha hu) 𝒜' h' ho' D₁ hℓ m hN (constE hc) L (𝒱'.pull e) 𝒱' (𝒦'.pull hc 𝒜 𝒜' u') 𝒦' hW hW' ht ht' c₁ c₂ (constE_rot hc hl ha hu D₁) (ContinuousLinearEquiv.refl ℝ V) (𝒱'.rot_pull e)
    (𝒦'.conOr_pull hc 𝒜 𝒜' hl ha hu h' ht' ht) H1 H2 H3 τ
  exact ⟨Θ, hΘ, fun x => ⟨congrArg Prod.fst (h1 x), fun y hy => (congrArg (fun q => fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) q.2) (h1 x)).trans (hL _ y hy)⟩, h2⟩

/-- **The orientation from the trivializations of the orbits and isomorphisms of surfaces.** The orders of the punctures correspond to each other; `T` is `(T ξ)(e(y)) (Te v) = g_y (ξ(y) v)`. -/
theorem floorSurfOr_iso [DecidableEq W.Γ] [DecidableEq W'.Γ] {𝒪' : OrbitData W' J a' u'} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU' : 𝒪'.Uses 𝔉 m) {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List W'.Γ}
    (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') (τ : Or (Orientation.zK (I → ℝ))) :
    ∃ (T : (mapBundle 𝒜 h).sp ℓ hℓ m ≃L[ℝ] (mapBundle 𝒜' h').sp ℓ hℓ m)
      (Θ : LinearMap.ker (cutLevel c₁ ((𝓁'.pull hc).lev m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ T (floorSplit 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds (D₁.pullL hc hl ha hu) hℓ m (𝒱'.pull e) (𝒦'.pull hc 𝒜 𝒜' u') hW c₁).op (floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).op),
      (∀ ξ, ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜' h').ev hℓ m (e.φ y) (T ξ) (e.D y v) = tanG e 𝒜 𝒜' u' y ((mapBundle 𝒜 h).ev hℓ m y ξ v)) ∧
      (∀ x, (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (Θ x))).1 = (c₁.incl ((floorSplit 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds (D₁.pullL hc hl ha hu) hℓ m (𝒱'.pull e) (𝒦'.pull hc 𝒜 𝒜' u') hW c₁).incl x)).1 ∧
        ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (Θ x))).2 =
          tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hl ha hu).fields 𝒜 h) hℓ y (c₁.incl ((floorSplit 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds (D₁.pullL hc hl ha hu) hℓ m (𝒱'.pull e) (𝒦'.pull hc 𝒜 𝒜' u') hW c₁).incl x)).2)) ∧
      glue hΘ (floorSurfOr 𝒜 h (D₁.pullL hc hl ha hu) hℓ m (𝒱'.pull e) (𝒦'.pull hc 𝒜 𝒜' u') hW ht c₁ τ (hU'.pull hc 𝒜 hl ha hu h h') hn hn') = floorSurfOr 𝒜' h' D₁ hℓ m 𝒱' 𝒦' hW' ht' c₂ τ hU' hm hm' := by
  obtain ⟨g, S, T, hN, g0, g1, g2, g3⟩ := exists_mapOr_iso_embed 𝒜 𝒜' h hℓ hn hn' hc hl ha hu h' hU' e₁ hm hm'
  -- on the fibres `g` is `tanG`
  have gg : ∀ y ∉ W.pts, ∀ w, 𝒜.aP (Φ (u y)) w = w → g y w = tanG e 𝒜 𝒜' u' y w := fun y hy w hw => by
    obtain ⟨v, hv⟩ := exists_aP 𝒜 (u y) w
    rw [hw] at hv
    rw [hv, g0 y hy, tanG_apply 𝒜 𝒜' hu hy]
  obtain ⟨Θ, hΘ, h1, h2⟩ := floorSecOr_iso 𝒜 𝒜' hc hl ha hu h h' D₁ hℓ m 𝒱' 𝒦' hW hW' ht ht' c₁ c₂ (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds 𝒪'.hasOrbitEnds hN
    (fun v y hy => (g1 v y).trans (gg y hy _ (((mem_secs _).1 (sev_mem (isMatched_mapBundle 𝒜 h) v)).2 y hy))) τ
  refine ⟨T, Θ, hΘ, fun ξ y hy v => (g2 ξ y v).trans (gg y hy _ ?_), h1, (h2 _).trans (congrArg _ g3)⟩
  exact ((mapBundle 𝒜 h).ev_mem_forms ξ).1.proj hy v

end SFT
