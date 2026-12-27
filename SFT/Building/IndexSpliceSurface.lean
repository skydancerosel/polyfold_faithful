import SFT.Building.IndexSplice

/-!
# The change of the index when an end of a surface is exchanged

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.7.

`D = ∂̄ + A` and `D' = ∂̄ + A'` are operators on the sections of a bundle over a surface with cylindrical ends. In a frame `Φ` near the puncture `x` they have the asymptotic
forms `∂_s + J ∂_t + S(t)` and `∂_s + J ∂_t + S'(t)`; at the other points with weights `A' - A` decays. With the splices of `SFT.Building.IndexSplice` the four commutators are compact:

* **`Frame.raises_core`**: `D' c - c D`: the derivative of `c`, and `c (A' - A)`, which decays at all ends;
* **`Frame.raises_extend`**: `D' e - e D_{S'}`, where `D_{S'}` is the operator on the cylinder with the end `S'` for `s → ∞` and `0` for `s → -∞`;
* **`Frame.isCompactOperator_restrict`**: `D_S r - r D`;
* `Mdl.isCompactOperator_mulCut`: `D_S c - c D_{S'}`.

* **`Frame.index_exchange`**: `ind D' = ind D + μ(Φ_{S' - ε}) - μ(Φ_{S - ε})`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef Splice Raises raises_of_forall SmLoop)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {B : W.EndBundle F} {A A' : X.S → F →L[ℝ] E2 →L[ℝ] F} (Φ : B.Frame V A) {ℓ m : ℕ}

/-- The loop of the frame. -/
def loop : SmLoop V := ⟨Φ.S, Φ.symm, Φ.smooth_S⟩

/-- **The same frame for the term `A'`**, with the loop `S'`. -/
def withEnd (A' : X.S → F →L[ℝ] E2 →L[ℝ] F) (S' : SmLoop V) (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp Φ.J₀ S'.1), μ ∉ Ioo (-W.w m Φ.x) 0)
    (rest : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => zoOf B A' Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - S'.1 (p.2 : S¹)) : B.Frame V A' where
  φ := Φ.φ
  x := Φ.x
  hφ := Φ.hφ
  U := Φ.U
  isOpen := Φ.isOpen
  sub := Φ.sub
  pt := Φ.pt
  off := Φ.off
  J₀ := Φ.J₀
  S := S'.1
  symm := S'.2.1
  smooth_S := S'.2.2
  gap := gap
  Λ := Φ.Λ
  Λ' := Φ.Λ'
  smooth := Φ.smooth
  smooth' := Φ.smooth'
  bdd := Φ.bdd
  bdd' := Φ.bdd'
  inv := Φ.inv
  proj := Φ.proj
  cplx := Φ.cplx
  rest _ := rest

lemma isCompactOperator_of_raises {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ScBanach} {m : ℕ} {T : E →L[ℝ] G m} (h : Raises G m T) : IsCompactOperator T := by
  obtain ⟨K, hK⟩ := h
  have e : T = (G.incl m).comp K := ContinuousLinearMap.ext hK
  rw [e]; exact (G.incl_isCompactOperator m).comp_clm K

variable {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}

/-! ## 1. The core -/

variable {Φ} in
/-- **`D' c - c D` gains one level.** -/
theorem raises_core (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') (hAA : ∀ x ∈ W.pts, x ≠ Φ.x → DecaysAt W (A' - A) x) {C : Φ.EndCut}
    {D D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD' : ∀ m v y, B.ev hℓ m y (D' m v) = B.cr A' (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (M : Φ.EndMaps C hB hℓ m) :
    Raises (B.sp ℓ hℓ) m ((D' m).comp M.cS - M.cF.comp (D m)) := by
  have hd : Decays W ((fun y => C.c y • A' y) - fun y => C.c y • A y) := fun x hx => by
    have e : ((fun y => C.c y • A' y) - fun y => C.c y • A y) = fun y => C.c y • (A' - A) y := funext fun y => (smul_sub _ _ _).symm
    rw [e]
    by_cases hxx : x = Φ.x
    · refine decaysAt_of_zero ?_
      filter_upwards [C.near_c x hx] with y hy
      rw [hy, hxx, C.at_x, zero_smul]
    · exact (hAA x hx hxx).smul (C.near_c x hx)
  refine raises_of_forall fun v => ?_
  have hv := (sev_mem hB v).1
  obtain ⟨w₁, h1⟩ := exists_commForm (B := B) C.smooth_c C.near_c (hℓ := hℓ) hv
  obtain ⟨w₂, h2⟩ := exists_form_of_decays (hA'.smul C.smooth_c C.near_c) (hA.smul C.smooth_c C.near_c) hd (hℓ := hℓ) hv
  refine ⟨w₁ + w₂, B.ev_inj fun y => ?_⟩
  by_cases hy : y ∈ W.pts
  · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
  · rw [ev_incl_form, map_add, h1 y hy, h2 y hy, _root_.sub_apply, map_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, M.cF_apply, hD, hD']
    simp only [M.cS_apply]
    rw [cr_smul hy ((C.smooth_c y).mdifferentiableAt (by simp)) (mdiff_sev hB hℓ _ m v hy), cr_off _ _ hy, cr_off _ _ hy]
    simp only [_root_.smul_apply, smul_add]
    abel

/-! ## 2. The extension from the cylinder -/

/-- **`D e - e D_S` gains one level.** -/
theorem raises_extend (hA : B.IsZeroOrder A) (C : Φ.EndCut) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    {eS : Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {eF : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le →L[ℝ] (B.sp ℓ hℓ) m}
    (he : ∀ u y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (eS u) = Φ.push C.χ.χ (show 2 ≤ ℓ + m + 1 by omega) u y)
    (hf : ∀ u y, B.ev hℓ m y (eF u) = (1 / 2 : ℝ) • Φ.pushF C.χ.χ (show 2 ≤ ℓ + m by omega) u y) :
    Raises (B.sp ℓ hℓ) m ((D m).comp eS - eF.comp (Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le)) := by
  have hk0 : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  obtain ⟨χ₂, h2⟩ := W.exists_cut (isClosed_tsupport C.χ.χ) Φ.isOpen C.χ.supp
  obtain ⟨Qp, hQp⟩ := Φ.exists_kcOp hA C.χ (W.w (m + 2) Φ.x) 1 (k := ℓ + m + 1) (m := m) (by omega)
  obtain ⟨f, hf₂⟩ := Φ.exists_pushForm χ₂ hℓ (m + 1)
  refine raises_of_forall fun w => ⟨f (Qp w), B.ev_inj fun y => ?_⟩
  set g := Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le w with hg
  have hew : (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (eS w)) = Φ.push C.χ.χ hk1 w := funext fun z => he w z
  by_cases hy : y ∈ W.pts
  · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
  have v0 : B.ev hℓ m y (((D m).comp eS - eF.comp (Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le)) w) = B.ev hℓ m y (D m (eS w)) - B.ev hℓ m y (eF g) := map_sub _ _ _
  have v1 : B.ev hℓ m y (D m (eS w)) = B.cr A (Φ.push C.χ.χ hk1 w) y := by rw [hD, hew]
  have v3 : B.ev hℓ (m + 1) y (f (Qp w)) = (1 / 2 : ℝ) • Φ.pushF χ₂.χ hk1 (Qp w) y := hf₂ (Qp w) y
  rw [ev_incl_form, v0, eq_sub_iff_add_eq]
  by_cases hU : y ∈ Φ.U
  · obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl hU hy
    have f1 := (B.ev_mem_forms (D m (eS w))).1
    have f2 := (B.ev_mem_forms (f (Qp w))).1.add (B.ev_mem_forms (eF g)).1
    refine (Φ.form_ext f1 f2 hU hy ?_).symm
    have k0 := f1.proj hy (X.ds Φ.φ y)
    beta_reduce at k0 ⊢
    have k1 := Φ.model_right (A := A) (Δ := W.w (m + 2) Φ.x) C.χ (show 3 ≤ ℓ + m + 1 by omega) w hpU
    have k6 : C.χ.χ y • Mdl.mfn Φ.J₀ Φ.S (W.w (m + 2) Φ.x) (Mdl.val hk1 w) p = C.χ.χ y • Mdl.val hk0 g p := by
      by_cases hs : y ∈ tsupport C.χ.χ
      · have h1 : 1 < p.1 := by linarith [C.ge p ⟨hpU.1, hpy.symm ▸ hs⟩]
        rw [hg, Mdl.val_capOp hk0, Mdl.capFn_right (Δ := W.w (m + 2) Φ.x) _ _ h1]; rfl
      · rw [C.chi_zero hs, zero_smul, zero_smul]
    have k2 : χ₂.χ y • Mdl.val hk1 (Qp w) p = Mdl.val hk1 (Qp w) p := by
      by_cases hy1 : y ∈ tsupport C.χ.χ
      · rw [h2 y hy1, one_smul]
      · rw [hQp, Φ.kc_notMem fun h => hy1 (hpy ▸ h.2)]; simp
    rw [hpy, k6, ← hQp w p] at k1
    have k5 := congrArg (fun v => (1 / 2 : ℝ) • Φ.Λ y v) k1
    simp only [map_add, map_smul, Φ.proj y hU hy, smul_add, smul_smul] at k5
    rw [← v1, k0] at k5
    norm_num at k5
    have v4 : B.ev hℓ m y (eF g) = (1 / 2 : ℝ) • Φ.pushF C.χ.χ hk0 g y := hf g y
    rw [k5, Pi.add_apply, _root_.add_apply, v3, v4, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds χ₂ hk1 _ hU hy, Φ.pushF_ds C.χ hk0 _ hU hy, push, push, ← hp,
      Mdl.pval_expPolar, Mdl.pval_expPolar, ← map_smul (Φ.Λ y) (χ₂.χ y), k2, smul_smul, add_comm]
  · have hy1 : y ∉ tsupport C.χ.χ := fun h => hU (C.χ.supp h)
    have hy2 : y ∉ tsupport χ₂.χ := fun h => hU (χ₂.supp h)
    have k1 : Φ.push C.χ.χ hk1 w =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport C.χ.χ).isOpen_compl.mem_nhds hy1] with z hz using Φ.push_off C.χ hk1 w hz
    have k2 : X.d (Φ.push C.χ.χ hk1 w) y = 0 := by
      rw [NodedSurface.d, k1.mfderiv_eq]; exact mfderiv_const
    rw [v1, v3, hf, Φ.pushF_off χ₂ hk1 _ hy2, Φ.pushF_off C.χ hk0 _ hy1, cr_off A _ hy, k1.self_of_nhds, map_zero, dbar, if_neg hy, k2]
    simp

/-! ## 3. The restriction to the cylinder -/

variable {Φ} in
/-- **`D_S r - r D` is compact.** -/
theorem isCompactOperator_restrict (hA : B.IsZeroOrder A) (hΓ : Φ.x ∈ W.Γ) {C : Φ.EndCut} {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (M : Φ.EndMaps C hB hℓ m) :
    IsCompactOperator ((Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le).comp M.rS - M.rF.comp (D m)) := by
  have hk0 : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  obtain ⟨χ₂, h2⟩ := W.exists_cut (isClosed_tsupport C.χ.χ) Φ.isOpen C.χ.supp
  obtain ⟨Qm, hQm⟩ := Φ.exists_kcOp hA C.χ (W.w (m + 2) Φ.x) (-1) (k := ℓ + m + 1) (m := m) (by omega)
  obtain ⟨a, ha⟩ := Φ.exists_readEnd hB hΓ χ₂ hℓ m
  obtain ⟨I, hI, hI'⟩ := Mdl.exists_compactLow (V := V) (hd := (W.w_pos m Φ.x).le) (hd' := (W.w_pos (m + 1) Φ.x).le) hk0 (W.mono Φ.x (Nat.lt_succ_self m))
  have e : (Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le).comp M.rS - M.rF.comp (D m) = I.comp (Qm.comp a) := ContinuousLinearMap.ext fun h => Mdl.val_injective hk0 fun p => by
    refine (map_sub (Mdl.valL hk0 p) _ _).trans ?_
    change Mdl.val hk0 (Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le (M.rS h)) p - Mdl.val hk0 (M.rF (D m h)) p = Mdl.val hk0 (I (Qm (a h))) p
    have i1 := Φ.model_left (A := A) (Δ := W.w (m + 2) Φ.x) (h := fun y => sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h) (fun y hy => mdiff_sev hB hℓ _ m h hy) (fun y _ => sev_proj hB h y) C.χ
      (M.rS_apply h) p
    have i2 : Mdl.capFn Φ.J₀ Φ.loop (Mdl.val hk1 (M.rS h)) p = Mdl.mfn Φ.J₀ Φ.S (W.w (m + 2) Φ.x) (Mdl.val hk1 (M.rS h)) p := by
      by_cases hs : p ∈ cyl X Φ.φ (tsupport C.χ.χ)
      · exact Mdl.capFn_right _ _ (by linarith [C.ge p hs])
      · have h0 : Mdl.val hk1 (M.rS h) =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [C.isClosed_supp.isOpen_compl.mem_nhds hs] with q hq
          rw [M.rS_apply, Φ.rd_notMem (C := tsupport C.χ.χ) (fun y hy => by rw [C.chi_zero hy, zero_smul]) hq]
        rw [Mdl.capFn_zero _ h0, Mdl.mfn_zero h0]
    have i3 : Φ.kc (W.w (m + 2) Φ.x) (-1) C.χ.χ p (Φ.Λ' (X.polar Φ.φ p) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar Φ.φ p) h)) = Mdl.val hk1 (Qm (a h)) p := by
      rw [hQm, ha]
      by_cases hp : p ∈ cyl X Φ.φ (tsupport C.χ.χ)
      · rw [Φ.rd_mem hp, h2 _ hp.2, one_smul]
      · rw [Φ.kc_notMem hp]; rfl
    rw [hI', Mdl.val_capOp hk0, i2, i1, i3, M.rF_apply]
    simp only [hD]
    abel
  rw [e]
  exact hI.comp_clm _

/-! ## 4. The theorem -/

/-- **The change of the index when an end is exchanged.** `D = ∂̄ + A` and `D' = ∂̄ + A'` are Fredholm operators on the sections of a bundle over a noded surface with cylindrical ends;
at the puncture `x` they have in a frame `Φ` the asymptotic forms `∂_s + J ∂_t + S(t)` and `∂_s + J ∂_t + S'(t)`, and `A' - A` decays at the other points with weights. Then for
`0 < ε < w_{m+1}(x)` the difference of the indices is the difference of the Conley–Zehnder indices of `S' - ε` and `S - ε`, on every level `m`. -/
theorem index_exchange (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) (S' : SmLoop V)
    (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp Φ.J₀ S'.1), μ ∉ Ioo (-W.w m Φ.x) 0)
    (rest : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => zoOf B A' Φ.φ Φ.Λ Φ.Λ' (X.polar Φ.φ p) - S'.1 (p.2 : S¹))
    (hAA : ∀ x ∈ W.pts, x ≠ Φ.x → DecaysAt W (A' - A) x) {D D' : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD' : ∀ m v y, B.ev hℓ m y (D' m v) = B.cr A' (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (F₁ : (D m).IsFredholm) (F₃ : (D' m).IsFredholm) {ε : ℝ} (hε : 0 < ε) (hε' : ε < W.w (m + 1) Φ.x) :
    ∃ (a : (Φ.loop.shift (-ε)).Nd Φ.J₀) (a' : (S'.shift (-ε)).Nd Φ.J₀), fredholmIndex (D' m) = fredholmIndex (D m) + ((S'.shift (-ε)).cz a' - (Φ.loop.shift (-ε)).cz a) := by
  obtain ⟨C⟩ := Φ.exists_endCut hU
  obtain ⟨M⟩ := Φ.nonempty_endMaps C hB hℓ m hΓ hU
  let Φ' := Φ.withEnd A' S' gap rest
  let C' : Φ'.EndCut := ⟨C.χ, C.c, C.smooth_c, C.near_c, C.sq, C.off, C.at_x, C.ge⟩
  have w1 : W.w m Φ.x < W.w (m + 1) Φ.x := W.mono Φ.x (Nat.lt_succ_self m)
  have k₁₃ := isCompactOperator_of_raises (raises_core hA hA' hAA hD hD' M)
  have k₂₃ := isCompactOperator_of_raises (Φ'.raises_extend (m := m) hA' C' hD' (eS := M.eS) (eF := M.eF) M.eS_apply M.eF_apply)
  have k₁₀ := isCompactOperator_restrict hA hΓ hD M
  obtain ⟨hc, L, hL, hL'⟩ := C.isCoef_cc (Or.inl hΓ) hU
  have k₂₀ := Mdl.isCompactOperator_mulCut (J₀ := Φ.J₀) hc (show 2 ≤ ℓ + m by omega) hL hL' Φ.loop S' M.kS_apply M.kF_apply
  obtain ⟨F₂, _, a', e₂⟩ := Mdl.index_capOp (J₀ := Φ.J₀) (k := ℓ + m) S' (W.lt (m + 1) Φ.x).le (gap (m + 1)) (W.w_pos m Φ.x) w1 hε hε'
  obtain ⟨F₀, _, a, e₀⟩ := Mdl.index_capOp (J₀ := Φ.J₀) (k := ℓ + m) Φ.loop (W.lt (m + 1) Φ.x).le (Φ.gap (m + 1)) (W.w_pos m Φ.x) w1 hε hε'
  have key := M.spliceS.index_add M.spliceF F₁ F₂ F₃ F₀ k₁₃ k₂₃ k₁₀ k₂₀
  exact ⟨a, a', by rw [e₂, e₀] at key; linarith⟩

end SFT.EndSystem.EndBundle.Frame
