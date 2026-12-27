import SFT.Orientation.FloorEnds
import SFT.Orientation.NeckCutEnds

/-!
# The two ends of a neck on one surface

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, §11 and §18.3.

The domain of a building is one noded surface. Its necks are the pairs of punctures at the interfaces and the nodal pairs; both ends of a neck are ends of the same surface. For the operator `∂̄ + A` on the sections which vanish at the punctures the condition `SurfaceEnds` is proved for all pairs together, with the cylinders over
the periodic orbits as models and with the cut-off functions of the ends beyond the middle.

* `cutE_congr`: the cut-off functions `ψ^e_R` see only the values far out in the ends. `SeesEnds`: this property; `seesEnds_cutE`, `seesEnds_psiR`: it holds for `ψ^e_R` and for the cut-off functions of the middle of the neck.
* `EndTriple`: the extensions `e`, `e'` and the restriction `r` at one puncture, given by their values. **`exists_endTriple`**: they exist for given cut-off functions, `D e - e' (∂_s + J ∂_t + S)` is compact, and `r e = 1` for large `s`.
* `EndTriple.pairE`, `pairF`, `pairR`: the maps of a pair, `e(u₁, u₂) = e₁ u₁ + e₂ u₂~`, `e'(w₁, w₂) = e'₁ w₁ - e'₂ w₂~`, with `u~(s, t) = u(-s, -t)`.
* **`surfaceEnds_pairs`**: for finitely many pairs of punctures of one surface, all different, these maps satisfy `SurfaceEnds`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef IsCoefMat IsSymm IsLoopSmooth dOp matJ matS isCoef_matS kerLoops)
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff reflH)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. The cut-off functions see the ends -/

section Cut

variable {n k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {a : ℝ} {χ₁ χ₂ : ℝ → ℝ}

/-- **The cut-off functions of the ends beyond the middle see only the values for large `|s|`.** -/
theorem cutE_congr (hχ : IsEndCut a χ₁ χ₂) (hk : 2 ≤ k) {u v : P n k hδ} {L R : ℝ} (hR : L + a < R) (h₁ : ∀ i (p : ℝ × ℝ), L < p.1 → evC hk (u.1 i) p = evC hk (v.1 i) p) (h₂ : ∀ i (p : ℝ × ℝ), p.1 < -L → evC hk (u.2 i) p = evC hk (v.2 i) p) :
    cutE n k hδ hχ R u = cutE n k hδ hχ R v := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [cutE_fst hχ, cutE_fst hχ, ← mulF_eq_mulHL (mult_shift_all hχ.mult₁ R), ← mulF_eq_mulHL (mult_shift_all hχ.mult₁ R)]
    refine evC_injective hk (funext fun p => ?_)
    rw [Mdl.evC_mulF, Mdl.evC_mulF]
    by_cases hp : L < p.1
    · rw [h₁ i p hp]
    · rw [hχ.zero₁ (p.1 - R) (by linarith), zero_mul, zero_mul]
  · rw [cutE_snd hχ, cutE_snd hχ, ← mulF_eq_mulHL (mult_shift_all hχ.mult₂ (-R)), ← mulF_eq_mulHL (mult_shift_all hχ.mult₂ (-R))]
    refine evC_injective hk (funext fun p => ?_)
    rw [Mdl.evC_mulF, Mdl.evC_mulF]
    by_cases hp : p.1 < -L
    · rw [h₂ i p hp]
    · rw [hχ.zero₂ (p.1 - -R) (by linarith), zero_mul, zero_mul]

/-- **An operator which sees only the ends**: if two pairs agree for `s > L` and `s < -L`, the values are the same, for `R > L + a`. -/
def SeesEnds (ψ : ℝ → P n k hδ →L[ℝ] P n k hδ) : Prop :=
  ∃ a : ℝ, ∀ (hk : 2 ≤ k) (u v : P n k hδ) (L R : ℝ), L + a < R → (∀ i (p : ℝ × ℝ), L < p.1 → evC hk (u.1 i) p = evC hk (v.1 i) p) → (∀ i (p : ℝ × ℝ), p.1 < -L → evC hk (u.2 i) p = evC hk (v.2 i) p) → ψ R u = ψ R v

theorem seesEnds_cutE (hχ : IsEndCut a χ₁ χ₂) : SeesEnds (cutE n k hδ hχ) := ⟨a, fun hk _ _ _ _ hR h₁ h₂ => cutE_congr hχ hk hR h₁ h₂⟩

/-- The cut-off functions of the middle of the neck. -/
theorem seesEnds_psiR : SeesEnds (psiR n k hδ) := ⟨3, fun hk u v L R hR h₁ h₂ => by
  rw [psiR_eq, psiR_eq, psiP_congr hk hR h₁, psiM_congr hk hR h₂]⟩

end Cut

/-! ## 2. One puncture -/

section One

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ}

/-- **The maps of one puncture**, with the weight `δ`: `e u = χ Λ u`, `e' w = ½ χ Λ w` as a form of type `(0,1)`, `r h = χ Λ⁻¹ h`. They are determined by these values. -/
structure EndTriple (Φ : B.Frame V A) (C : Φ.EndCut) (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) where
  e : Mdl.Sp V (ℓ + m + 1) hδ →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m
  f : Mdl.Sp V (ℓ + m) hδ →L[ℝ] (B.sp ℓ hℓ) m
  r : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp V (ℓ + m + 1) hδ
  e_apply : ∀ u y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (e u) = Φ.push C.χ.χ (show 2 ≤ ℓ + m + 1 by omega) u y
  f_apply : ∀ u y, B.ev hℓ m y (f u) = (1 / 2 : ℝ) • Φ.pushF C.χ.χ (show 2 ≤ ℓ + m by omega) u y
  r_apply : ∀ h p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (r h) p = Frame.rd Φ.φ (fun y => C.χ.χ y • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h)) p

/-- `D e - e' (∂_s + J ∂_t + S)` is compact for the given cut-off functions. -/
theorem isCompact_end {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} (hA : B.IsZeroOrder A) {Φ : B.Frame V A} {C : Φ.EndCut} (M : Φ.EndMaps C hB hℓ m) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) : IsCompactOperator (D m ∘L M.eS - M.eF ∘L Φ.cylOp ℓ m) := by
  have h1 := isCompactOperator_of_raises (Φ.raises_extend (m := m) hA C hD (eS := M.eS) (eF := M.eF) M.eS_apply M.eF_apply)
  have h2 : M.eF ∘L Φ.cylOp ℓ m = M.eF ∘L Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le := ContinuousLinearMap.ext fun u => B.ev_inj fun y => by
    have hk : 2 ≤ ℓ + m := by omega
    change B.ev hℓ m y (M.eF _) = B.ev hℓ m y (M.eF _)
    rw [M.eF_apply, M.eF_apply]
    refine congrArg _ ?_
    by_cases hs : y ∈ tsupport C.χ.χ
    · by_cases hy : y ∈ W.pts
      · rw [pushF, pushF, Φ.push_pt C.χ hk _ hy, Φ.push_pt C.χ hk _ hy]
      · obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl (C.χ.supp hs) hy
        have h3 : Φ.push C.χ.χ hk (Φ.cylOp ℓ m u) y = Φ.push C.χ.χ hk (Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le u) y := by
          rw [push, push, ← hp, Mdl.pval_expPolar, Mdl.pval_expPolar]
          refine congrArg _ (congrArg _ (val_dOp_congr hk _ _ (fun i l => ?_) u))
          exact (SFT.Fredholm.SmLoop.canZ_right (Mdl.zeroLoop V) Φ.loop i l (by linarith [C.ge p ⟨hpU.1, hpy.symm ▸ hs⟩])).symm
        simp only [pushF, if_neg hy]
        exact congrArg _ h3
    · rw [Φ.pushF_off C.χ hk _ hs, Φ.pushF_off C.χ hk _ hs]
  rw [h2]; exact h1

/-- **The maps of one puncture exist** for given cut-off functions; `D e - e' (∂_s + J ∂_t + S)` is compact, and `r e u = u` for large `s`. -/
theorem exists_endTriple (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) (hA : B.IsZeroOrder A) {Φ : B.Frame V A} (C : Φ.EndCut) (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) {δ : ℝ} (hδ : 0 ≤ δ) (eδ : W.w m Φ.x = δ) {J : ComplexStr V} (eJ : Φ.J₀ = J) {S : C(S¹, V →L[ℝ] V)} (eS : Φ.S = S) (hs : IsLoopSmooth S) :
    ∃ T : EndTriple Φ C hB hℓ m hδ, IsCompactOperator (D m ∘L T.e - T.f ∘L dOp (ℓ + m) hδ (matJ (Mdl.bas V) J) (matS (Mdl.bas V) S) (isCoef_matS hs)) ∧
      ∃ L : ℝ, ∀ v (p : ℝ × ℝ), L < p.1 → Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (T.r (T.e v)) p = Mdl.val (show 2 ≤ ℓ + m + 1 by omega) v p := by
  subst eδ eJ eS
  obtain ⟨M⟩ := Φ.nonempty_endMaps C hB hℓ m hΓ hU
  refine ⟨⟨M.eS, M.eF, M.rS, M.eS_apply, M.eF_apply, M.rS_apply⟩, isCompact_end hA M hD, ?_⟩
  obtain ⟨-, L, -, hL⟩ := C.isCoef_cc (Or.inl hΓ) hU
  refine ⟨L, fun v p hp => ?_⟩
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have h1 := congrArg (fun w => Mdl.val hk w p) (M.secs_two v)
  have h2 : Mdl.val hk (M.rS (M.eS v) + M.kS (M.kS v)) p = Mdl.val hk (M.rS (M.eS v)) p + Mdl.val hk (M.kS (M.kS v)) p := map_add (Mdl.valL hk p) _ _
  beta_reduce at h1
  rwa [h2, M.kS_apply, hL p hp, zero_smul, add_zero] at h1

variable {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- At another puncture the extension vanishes for large `s`. -/
theorem EndTriple.r_e_ne {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {Φ : B.Frame V A} {Φ' : B.Frame V' A} (hx : Φ.x ≠ Φ'.x) (hΓ : Φ'.x ∈ W.Γ) {C : Φ.EndCut} {C' : Φ'.EndCut} {δ' : ℝ} {hδ' : 0 ≤ δ'}
    (T : EndTriple Φ C hB hℓ m hδ) (T' : EndTriple Φ' C' hB hℓ m hδ') :
    ∃ L : ℝ, ∀ v (p : ℝ × ℝ), L < p.1 → Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (T'.r (T.e v)) p = 0 := by
  have h1 : Φ'.x ∉ tsupport C.χ.χ := fun h => hx (Φ.pt _ (C.χ.supp h) (Or.inl hΓ)).symm
  obtain ⟨s, hs⟩ := Φ'.exists_ge ((isClosed_tsupport C.χ.χ).isOpen_compl.mem_nhds h1)
  refine ⟨s, fun v p hp => ?_⟩
  obtain ⟨h2, h3, -⟩ := hs p hp.le
  rw [T'.r_apply, Frame.rd, if_pos h2, T.e_apply, Φ.push_off C.χ _ _ h3, map_zero, smul_zero]

/-- The extension vanishes off the support of the cut-off function. -/
theorem EndTriple.e_off {Φ : B.Frame V A} {C : Φ.EndCut} (T : EndTriple Φ C hB hℓ m hδ) (u) {y : X.S} (hy : y ∉ tsupport C.χ.χ) : sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (T.e u) = 0 := by
  rw [T.e_apply, Φ.push_off C.χ _ _ hy]

/-! ## 3. A pair of punctures -/

variable {Φ₁ Φ₂ : B.Frame V A} {C₁ : Φ₁.EndCut} {C₂ : Φ₂.EndCut} (T₁ : EndTriple Φ₁ C₁ hB hℓ m hδ) (T₂ : EndTriple Φ₂ C₂ hB hℓ m hδ)

/-- `e(u₁, u₂) = e₁ u₁ + e₂ u₂~`, `u~(s, t) = u(-s, -t)`. -/
def EndTriple.pairE : P (finrank ℝ V) (ℓ + m + 1) hδ →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m := T₁.e.coprod (T₂.e ∘L reflN _ _ hδ)

/-- `e'(w₁, w₂) = e'₁ w₁ - e'₂ w₂~`. -/
def EndTriple.pairF : P (finrank ℝ V) (ℓ + m) hδ →L[ℝ] (B.sp ℓ hℓ) m := T₁.f.coprod (-(T₂.f ∘L reflN _ _ hδ))

/-- `r h = (r₁ h, (r₂ h)~)`. -/
def EndTriple.pairR : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] P (finrank ℝ V) (ℓ + m + 1) hδ := T₁.r.prod (reflN _ _ hδ ∘L T₂.r)

theorem EndTriple.pairE_apply (u) : T₁.pairE T₂ u = T₁.e u.1 + T₂.e (reflN _ _ hδ u.2) := rfl
theorem EndTriple.pairF_apply (u) : T₁.pairF T₂ u = T₁.f u.1 - T₂.f (reflN _ _ hδ u.2) := (sub_eq_add_neg _ _).symm
theorem EndTriple.pairR_apply (h) : T₁.pairR T₂ h = (T₁.r h, reflN _ _ hδ (T₂.r h)) := rfl

/-- The extension of a pair vanishes off the supports of the two cut-off functions. -/
theorem EndTriple.pairE_off (u) {y : X.S} (h₁ : y ∉ tsupport C₁.χ.χ) (h₂ : y ∉ tsupport C₂.χ.χ) : sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (T₁.pairE T₂ u) = 0 := by
  rw [T₁.pairE_apply, map_add, T₁.e_off _ h₁, T₂.e_off _ h₂, add_zero]

end One

/-! ## 4. All pairs -/

section Many

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}
variable {𝒩 : Type*} {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)]
variable {Φ₁ Φ₂ : ∀ n, B.Frame (V n) A} {J : ∀ n, ComplexStr (V n)} {S : ∀ n, C(S¹, V n →L[ℝ] V n)} {δ : 𝒩 → ℝ} [∀ n, FiniteDimensional ℝ (kerLoops (J n) (S n))]

/-- **The pairs of punctures of one surface.** The frames at the two punctures of the pair `n` have the loops `S_n` and `S~_n(t) = -S_n(-t)`; all punctures are different. For any cut-off functions `C₁ n`, `C₂ n` there are maps with the given values for which `∂̄ + A` satisfies `SurfaceEnds` with the cylinders as models. -/
theorem surfaceEnds_pairs (h : FramePairs Φ₁ Φ₂ m J S δ) (hx : ∀ n n', (Φ₁ n).x ≠ (Φ₂ n').x) (hA : B.IsZeroOrder A) (C₁ : ∀ n, (Φ₁ n).EndCut) (C₂ : ∀ n, (Φ₂ n).EndCut) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    ∃ (T₁ : ∀ n, EndTriple (Φ₁ n) (C₁ n) hB hℓ m (h.pos n).le) (T₂ : ∀ n, EndTriple (Φ₂ n) (C₂ n) hB hℓ m (h.pos n).le),
      ∀ {ψ : ∀ n, ℝ → P (finrank ℝ (V n)) (ℓ + m + 1) (h.pos n).le →L[ℝ] P (finrank ℝ (V n)) (ℓ + m + 1) (h.pos n).le}, (∀ n, SeesEnds (ψ n)) →
        SurfaceEnds (D m) (fun n => modL (J := J n) (Mdl.bas (V n)) (ℓ + m) (h.pos n).le (h.symm n) (h.smooth n)) ψ (fun n => (T₁ n).pairE (T₂ n)) (fun n => (T₁ n).pairF (T₂ n)) (fun n => (T₁ n).pairR (T₂ n)) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  choose T₁ c₁ L₁ hL₁ using fun n => exists_endTriple hB hℓ m hA (C₁ n) (h.mem₁ n) (h.nhd₁ n) hD (h.pos n).le (h.δ₁ n) (h.J₁ n) (h.S₁ n) (h.smooth n)
  choose T₂ c₂ L₂ hL₂ using fun n => exists_endTriple hB hℓ m hA (C₂ n) (h.mem₂ n) (h.nhd₂ n) hD (h.pos n).le (h.δ₂ n) (h.J₂ n) (h.S₂ n) (isLoopSmooth_negLoop (h.smooth n))
  have zr : ∀ {n : 𝒩} (p : ℝ × ℝ), Mdl.val hk (0 : Mdl.Sp (V n) (ℓ + m + 1) (h.pos n).le) p = 0 := fun p => map_zero (Mdl.valL hk p)
  have ad : ∀ {n : 𝒩} (u v : Mdl.Sp (V n) (ℓ + m + 1) (h.pos n).le) (p : ℝ × ℝ), Mdl.val hk (u + v) p = Mdl.val hk u p + Mdl.val hk v p := fun u v p => map_add (Mdl.valL hk p) u v
  have rf : ∀ {n : 𝒩} {u v : Mdl.Sp (V n) (ℓ + m + 1) (h.pos n).le} (i) (p : ℝ × ℝ), Mdl.val hk u (-p) = Mdl.val hk v (-p) → evC hk (reflN _ _ (h.pos n).le u i) p = evC hk (reflN _ _ (h.pos n).le v i) p := fun i p e => by
    rw [reflN_apply, reflN_apply, evC_reflH, evC_reflH]; exact val_congr_iff hk e i
  refine ⟨T₁, T₂, fun {ψ} hψ => ⟨fun n => ?_, fun n => ?_, fun n n' hn => ?_⟩⟩
  · have e1 : D m ∘L (T₁ n).pairE (T₂ n) - (T₁ n).pairF (T₂ n) ∘L modL (J := J n) (Mdl.bas (V n)) (ℓ + m) (h.pos n).le (h.symm n) (h.smooth n) ∘L ContinuousLinearMap.inl ℝ (P (finrank ℝ (V n)) (ℓ + m + 1) (h.pos n).le) (kerLoops (J n) (S n) × kerLoops (J n) (S n)) =
        (D m ∘L (T₁ n).e - (T₁ n).f ∘L dOp (ℓ + m) (h.pos n).le (matJ (Mdl.bas (V n)) (J n)) (matS (Mdl.bas (V n)) (S n)) (isCoef_matS (h.smooth n))) ∘L ContinuousLinearMap.fst ℝ _ _ +
        ((D m ∘L (T₂ n).e - (T₂ n).f ∘L dOp (ℓ + m) (h.pos n).le (matJ (Mdl.bas (V n)) (J n)) (matS (Mdl.bas (V n)) (negLoop (S n))) (isCoef_matS (isLoopSmooth_negLoop (h.smooth n)))) ∘L reflN _ _ (h.pos n).le) ∘L ContinuousLinearMap.snd ℝ _ _ := ContinuousLinearMap.ext fun u => by
      change D m ((T₁ n).pairE (T₂ n) u) - (T₁ n).pairF (T₂ n) (modL (J := J n) (Mdl.bas (V n)) (ℓ + m) (h.pos n).le (h.symm n) (h.smooth n) (u, 0)) = (D m ((T₁ n).e u.1) - (T₁ n).f (dOp _ _ _ _ _ u.1)) + (D m ((T₂ n).e (reflN _ _ _ u.2)) - (T₂ n).f (dOp _ _ _ _ _ (reflN _ _ _ u.2)))
      rw [modL_zero (h.smooth n) (h.symm n) u, EndTriple.pairE_apply, EndTriple.pairF_apply, map_add]
      change _ - ((T₁ n).f (dOp _ _ _ _ _ u.1) - (T₂ n).f (reflN _ _ (h.pos n).le (dOp _ _ _ _ _ u.2))) = _
      rw [reflN_dOp (by omega) (h.smooth n) (isLoopSmooth_negLoop (h.smooth n)), map_neg]; abel
    exact e1 ▸ ((c₁ n).comp_clm _).add (((c₂ n).comp_clm _).comp_clm _)
  · obtain ⟨a, ha⟩ := hψ n
    obtain ⟨M₁, hM₁⟩ := EndTriple.r_e_ne (hx n n).symm (h.mem₁ n) (T₂ n) (T₁ n)
    obtain ⟨M₂, hM₂⟩ := EndTriple.r_e_ne (hx n n) (h.mem₂ n) (T₁ n) (T₂ n)
    filter_upwards [eventually_gt_atTop (|L₁ n| + |L₂ n| + |M₁| + |M₂| + a)] with R hR u
    have q := fun x : ℝ => le_abs_self x
    have q' := fun x : ℝ => abs_nonneg x
    refine ha hk _ _ (|L₁ n| + |L₂ n| + |M₁| + |M₂|) R hR (fun i p hp => ?_) fun i p hp => ?_
    · refine val_congr_iff hk ?_ i
      rw [EndTriple.pairE_apply, EndTriple.pairR_apply, map_add, ad, hL₁ n _ p (by linarith [q (L₁ n), q' (L₂ n), q' M₁, q' M₂]), hM₁ _ p (by linarith [q M₁, q' (L₂ n), q' (L₁ n), q' M₂]), add_zero]
    · have h3 := rf (n := n) (u := (T₂ n).r ((T₁ n).pairE (T₂ n) u)) (v := reflN _ _ (h.pos n).le u.2) i p (by
        have hp' : |L₁ n| + |L₂ n| + |M₁| + |M₂| < (-p).1 := by change _ < -p.1; linarith
        rw [EndTriple.pairE_apply, map_add, ad, hL₂ n _ (-p) (by linarith [q (L₂ n), q' (L₁ n), q' M₁, q' M₂]), hM₂ _ (-p) (by linarith [q M₂, q' (L₂ n), q' (L₁ n), q' M₁]), zero_add])
      rw [reflN_reflN] at h3
      exact h3
  · obtain ⟨a, ha⟩ := hψ n
    obtain ⟨M₁, hM₁⟩ := EndTriple.r_e_ne (fun e => hn (h.inj₁ e).symm) (h.mem₁ n) (T₁ n') (T₁ n)
    obtain ⟨M₂, hM₂⟩ := EndTriple.r_e_ne (hx n n').symm (h.mem₁ n) (T₂ n') (T₁ n)
    obtain ⟨M₃, hM₃⟩ := EndTriple.r_e_ne (hx n' n) (h.mem₂ n) (T₁ n') (T₂ n)
    obtain ⟨M₄, hM₄⟩ := EndTriple.r_e_ne (fun e => hn (h.inj₂ e).symm) (h.mem₂ n) (T₂ n') (T₂ n)
    filter_upwards [eventually_gt_atTop (|M₁| + |M₂| + |M₃| + |M₄| + a)] with R hR u
    have q := fun x : ℝ => le_abs_self x
    have q' := fun x : ℝ => abs_nonneg x
    refine (ha hk _ 0 (|M₁| + |M₂| + |M₃| + |M₄|) R hR (fun i p hp => ?_) fun i p hp => ?_).trans (map_zero _)
    · refine val_congr_iff (v := (0 : Mdl.Sp (V n) (ℓ + m + 1) (h.pos n).le)) hk ?_ i
      rw [EndTriple.pairE_apply, EndTriple.pairR_apply, map_add, ad, hM₁ _ p (by linarith [q M₁, q' M₂, q' M₃, q' M₄]), hM₂ _ p (by linarith [q M₂, q' M₁, q' M₃, q' M₄]), add_zero, zr]
    · have h3 := rf (n := n) (u := (T₂ n).r ((T₁ n').pairE (T₂ n') u)) (v := 0) i p (by
        have hp' : |M₁| + |M₂| + |M₃| + |M₄| < (-p).1 := by change _ < -p.1; linarith
        rw [EndTriple.pairE_apply, map_add, ad, hM₃ _ (-p) (by linarith [q M₃, q' M₁, q' M₂, q' M₄]), hM₄ _ (-p) (by linarith [q M₄, q' M₁, q' M₂, q' M₃]), add_zero, zr])
      rw [map_zero] at h3
      exact h3

end Many

/-! ## 5. Cut-off functions near the punctures -/

section Sub

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-- The support of the cut-off functions can be taken in any neighbourhood of the puncture. -/
theorem exists_endCut_nhds (Φ : B.Frame V A) (hU : Φ.x ∈ Φ.U) (hx : Φ.x ∈ W.pts) {N : Set X.S} (hN : N ∈ 𝓝 Φ.x) : ∃ C : Φ.EndCut, tsupport C.χ.χ ⊆ N := by
  let Φ' : B.Frame V A := { Φ with
    U := Φ.U ∩ interior N
    isOpen := Φ.isOpen.inter isOpen_interior
    sub := inter_subset_left.trans Φ.sub
    pt := fun y hy => Φ.pt y hy.1
    off := Or.inl hx
    smooth := fun y hy => Φ.smooth y hy.1
    smooth' := fun y hy => Φ.smooth' y hy.1
    inv := fun y hy => Φ.inv y hy.1
    proj := fun y hy => Φ.proj y hy.1
    cplx := fun y hy => Φ.cplx y hy.1 }
  obtain ⟨C⟩ := Φ'.exists_endCut ⟨hU, mem_interior_iff_mem_nhds.2 hN⟩
  exact ⟨⟨⟨C.χ.χ, C.χ.smooth, C.χ.supp.trans inter_subset_left, C.χ.near⟩, C.c, C.smooth_c, C.near_c, C.sq, C.off, C.at_x, C.ge⟩, (C.χ.supp.trans inter_subset_right).trans interior_subset⟩

end Sub

end SFT.Orientation
