import SFT.Orientation.NeckGlueLocal
import SFT.Orientation.NeckCapMap
import SFT.Orientation.NeckOperator
import SFT.Orientation.NeckLaw

/-!
# The gluing maps of a surface with necks and the operators

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1, §15 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

`X'` is a surface with necks, obtained from `X` (`NeckSurf`), `D` and `D'` are the operators `∂̄ + A` on `X` and `X'`, and `N_S = ∂_s + J ∂_t + S(t)` on the cylinder. The gluing maps of the sections and of the forms take `D` to `D' ⊕ N_S` up to a compact operator.

* `cpt_readEnd`: reading at a puncture commutes with the operators up to a compact operator.
* `NeckSurf.pD`: the operators on the two half-cylinders of a neck; **`NeckSurf.cpt_ny`**: reading at both punctures of a pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-- The values of `∂_s + J ∂_t + Z`. -/
theorem val_dOpG {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (J : ComplexStr V) {Z : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z)
    {Y : ℝ × ℝ → V →L[ℝ] V} (hY : ∀ j l p, matG Y j l p = Z j l p) (u : Mdl.Sp V (k + 1) hd) (p : ℝ × ℝ) :
    Mdl.val hk (dOp k hd (matJ (Mdl.bas V) J) Z hZ u) p = fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p (1, 0) + J.J (fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p (0, 1)) + Y p (Mdl.val (show 2 ≤ k + 1 by omega) u p) := by
  refine Mdl.ext_inner fun i => ?_
  rw [Mdl.inner_val, dOp_apply, tOp_apply, Mdl.evC_add, Mdl.evC_sum, (SFT.evC_deriv hk (u i) p).1]
  simp only [Mdl.evC_add, Mdl.evC_smul, Mdl.evC_mulF, Mdl.evC_lowH, (SFT.evC_deriv hk _ p).2]
  rw [inner_add_right, inner_add_right, Mdl.inner_clm J.J, Mdl.inner_clm (Y p), Mdl.inner_fderiv_val (by omega), add_assoc, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [Mdl.inner_fderiv_val (by omega), Mdl.inner_val, matJ, ← hY]; rfl

/-- Every matrix belongs to a linear map. -/
theorem exists_matG {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Z : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ × ℝ → ℝ) : ∃ Y : ℝ × ℝ → V →L[ℝ] V, ∀ j l p, matG Y j l p = Z j l p := by
  refine ⟨fun p => ∑ j, ∑ l, Z j l p • (innerSL ℝ (Mdl.bas V l)).smulRight (Mdl.bas V j), fun j l p => ?_⟩
  have h := orthonormal_iff_ite.1 (Mdl.bas V).orthonormal
  simp only [matG, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, inner_sum, inner_smul_right]
  simp [h, innerSL_apply_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {i : 𝒩} {ℓ m : ℕ} {δ : 𝒩 → ℝ} (hδ : ∀ i, 0 ≤ δ i)
  (hB : B.IsMatched) (hB' : B'.IsMatched) (hℓ : 2 ≤ ℓ) (eδ : ∀ b i, W.w m (Φ b i).x = δ i) {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩]
  {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) (lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1) {μ : 𝒩 → (ℝ → ℝ) → ℝ}

/-! ## 1. Reading at a puncture -/

/-- **`D_S r - r D` is compact**, for the reading at a puncture with the weight as a parameter. -/
theorem cpt_readEnd {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (C : Φ.EndCut) (hA : B.IsZeroOrder A) (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U)
    {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) {δ : ℝ} (eδ : W.w m Φ.x = δ) (hδ : 0 ≤ δ)
    {r : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp V (ℓ + m + 1) hδ} (hr : ∀ h p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (r h) p = rd Φ.φ (fun y => C.χ.χ y • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h)) p)
    {r' : (B.sp ℓ hℓ) m →L[ℝ] Mdl.Sp V (ℓ + m) hδ} (hr' : ∀ ξ p, Mdl.val (show 2 ≤ ℓ + m by omega) (r' ξ) p = rd Φ.φ (fun y => (2 * C.χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y))) p) :
    IsCompactOperator ((Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) hδ) ∘L r - r' ∘L D m) := by
  subst eδ
  obtain ⟨M⟩ := Φ.nonempty_endMaps C hB hℓ m hΓ hU
  have e1 : r = M.rS := ContinuousLinearMap.ext fun h => Mdl.val_injective (show 2 ≤ ℓ + m + 1 by omega) fun p => (hr h p).trans (M.rS_apply h p).symm
  have e2 : r' = M.rF := ContinuousLinearMap.ext fun h => Mdl.val_injective (show 2 ≤ ℓ + m by omega) fun p => (hr' h p).trans (M.rF_apply h p).symm
  rw [e1, e2]
  exact isCompactOperator_restrict hA hΓ hD M

include N in
lemma x_mem_U (b : Bool) (i : 𝒩) : (Φ b i).x ∈ (Φ b i).U := N.sub b i ⟨(Φ b i).hφ.1, by rw [(Φ b i).hφ.2.1, norm_zero]; exact Real.exp_pos _⟩

variable (J S) in
/-- The operators `∂_s + J ∂_t + Z` on the two half-cylinders of the neck `i`, with `Z = S` at the end which belongs to the neck, and `Z = 0` at the other one. -/
def pD (k : ℕ) (i : 𝒩) : P (finrank ℝ (V i)) (k + 1) (hδ i) →L[ℝ] P (finrank ℝ (V i)) k (hδ i) := (Mdl.capOp (J i) (S i) k (hδ i)).prodMap (revOp (J i) (S i) k (hδ i))

/-- **Reading at both punctures of a pair commutes with the operators** up to a compact operator. -/
theorem cpt_ny (hA : B.IsZeroOrder A) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (h1 : (Φ true i).loop = S i) (h2 : (Φ false i).loop = (S i).neg) : IsCompactOperator (pD J hδ S (ℓ + m) i ∘L N.ny hδ hB hℓ eδ i - N.nz hδ hℓ eδ i ∘L D m) := by
  have hk : 2 ≤ ℓ + m := by omega
  have c := fun b => cpt_readEnd hB hℓ (Φ b i) (N.C b i) hA (N.x_mem b i) (N.x_mem_U b i) hD (eδ b i) (hδ i) (exists_readEnd' (Φ b i) hB (N.x_mem b i) (N.χ b i) hℓ m (eδ b i) (hδ i)).choose_spec (exists_readForm' (Φ b i) (N.χ b i) hℓ m (eδ b i) (hδ i)).choose_spec
  have c1 : IsCompactOperator (Mdl.capOp (J i) (S i) (ℓ + m) (hδ i) ∘L N.rdS hδ hB hℓ eδ true i - N.rdF hδ hℓ eδ true i ∘L D m) := by
    have := c true; rwa [N.J_eq true i, h1] at this
  have c2 : IsCompactOperator (Mdl.capOp (J i) (S i).neg (ℓ + m) (hδ i) ∘L N.rdS hδ hB hℓ eδ false i - N.rdF hδ hℓ eδ false i ∘L D m) := by
    have := c false; rwa [N.J_eq false i, h2] at this
  have c3 := c2.clm_comp (reflE' (finrank ℝ (V i)) (ℓ + m) (hδ i)).toContinuousLinearMap
  have key := (c1.clm_comp (ContinuousLinearMap.inl ℝ _ (Mdl.Sp (V i) (ℓ + m) (hδ i)))).add (c3.clm_comp (ContinuousLinearMap.inr ℝ (Mdl.Sp (V i) (ℓ + m) (hδ i)) _))
  refine cast (congrArg IsCompactOperator (funext fun h => ?_)) key
  refine Prod.ext ?_ ?_
  · change _ + 0 = _; rw [add_zero]; rfl
  · change 0 + reflE' _ _ _ (Mdl.capOp (J i) (S i).neg (ℓ + m) (hδ i) (N.rdS hδ hB hℓ eδ false i h) - N.rdF hδ hℓ eδ false i (D m h)) = revOp (J i) (S i) (ℓ + m) (hδ i) (reflE _ _ (hδ i) (N.rdS hδ hB hℓ eδ false i h)) - -(reflN _ _ (hδ i) (N.rdF hδ hℓ eδ false i (D m h)))
    rw [revOp_refl hk, map_sub, zero_add]; rfl

/-! ## 2. The glued pair on the cylinder -/

/-- The glued and the anti-glued part of the pair at the neck `i`. -/
def nsM (i : 𝒩) : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] P (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) :=
  ((SFT.Orientation.B (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) (R i)).trans (mulM (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) hM)).toContinuousLinearMap ∘L N.ny hδ hB hℓ eδ i

variable (J S R) in
/-- `∂_s + J ∂_t + Z` on the glued cylinder of the neck `i`. -/
def gS (k : ℕ) (i : 𝒩) : Mdl.Sp (V i) (k + 1) (hδ i) →L[ℝ] Mdl.Sp (V i) k (hδ i) :=
  dOp k (hδ i) (matJ (Mdl.bas (V i)) (J i)) (glZ (SmLoop.canZ (Mdl.bas (V i)) (Mdl.zeroLoop (V i)) (S i) 0) (SmLoop.canZ (Mdl.bas (V i)) (S i) (Mdl.zeroLoop (V i)) 0) (matS (Mdl.bas (V i)) (S i).1) (R i)) ((neckCoef_cap (S i)).isCoef_glZ (R i))

variable (J S) in
/-- `N_S = ∂_s + J ∂_t + S(t)`. -/
def nS (k : ℕ) (i : 𝒩) : Mdl.Sp (V i) (k + 1) (hδ i) →L[ℝ] Mdl.Sp (V i) k (hδ i) := dOp k (hδ i) (matJ (Mdl.bas (V i)) (J i)) (matS (Mdl.bas (V i)) (S i).1) (isCoef_matS (S i).2.2)

theorem cpt_low {n k : ℕ} {d : ℝ} (hd : 0 ≤ d) : IsCompactOperator fun y : P n (k + 1) hd =>
    ((cutN n k hd _ (mult_of_isTest1 (lims_c hM).test_deriv) (lowN n k hd y.1) + cutN n k hd _ (mult_of_isTest1 (lims_s hM).test_deriv) (lowN n k hd y.2),
      cutN n k hd _ (mult_of_isTest1 (lims_c hM).test_deriv) (lowN n k hd y.2) - cutN n k hd _ (mult_of_isTest1 (lims_s hM).test_deriv) (lowN n k hd y.1)) : P n k hd) := by
  have c1 := isCompact_cutN_low (n := n) (k := k) (hδ := hd) (mult_of_isTest1 (lims_c hM).test_deriv) (L := 1) fun s hs => dc_zero' hM hs
  have c2 := isCompact_cutN_low (n := n) (k := k) (hδ := hd) (mult_of_isTest1 (lims_s hM).test_deriv) (L := 1) fun s hs => ds_zero' hM hs
  let p1 := ContinuousLinearMap.fst ℝ (Fin n → H (k + 1) hd) (Fin n → H (k + 1) hd)
  let p2 := ContinuousLinearMap.snd ℝ (Fin n → H (k + 1) hd) (Fin n → H (k + 1) hd)
  have a1 := ((c1.comp_clm p1).add (c2.comp_clm p2)).clm_comp (ContinuousLinearMap.inl ℝ (Fin n → H k hd) (Fin n → H k hd))
  have a2 := ((c1.comp_clm p2).sub (c2.comp_clm p1)).clm_comp (ContinuousLinearMap.inr ℝ (Fin n → H k hd) (Fin n → H k hd))
  refine cast (congrArg IsCompactOperator (funext fun y => ?_)) (a1.add a2)
  exact Prod.ext (add_zero _) (zero_add _)

/-- **The glued pair**: `(D_Z, N_S)` of the glued and anti-glued sections is the glued and anti-glued pair of the forms, up to a compact operator. -/
theorem cpt_nsM (hR : ∀ i, 7 ≤ R i) (hA : B.IsZeroOrder A) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (h1 : (Φ true i).loop = S i) (h2 : (Φ false i).loop = (S i).neg) :
    IsCompactOperator (((gS J R hδ S (ℓ + m) i).prodMap (nS J hδ S (ℓ + m) i)) ∘L N.nsM hδ hB hℓ eδ hM i - N.ntF hδ hℓ eδ hM i ∘L D m) := by
  have c1 := (N.cpt_ny hδ hB hℓ eδ hA hD h1 h2).clm_comp ((SFT.Orientation.B (finrank ℝ (V i)) (ℓ + m) (hδ i) (R i)).trans (mulM (finrank ℝ (V i)) (ℓ + m) (hδ i) hM)).toContinuousLinearMap
  have c2 := (cpt_low hM (n := finrank ℝ (V i)) (k := ℓ + m) (hδ i)).comp_clm ((SFT.Orientation.B (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) (R i)).toContinuousLinearMap ∘L N.ny hδ hB hℓ eδ i)
  refine cast (congrArg IsCompactOperator (funext fun h => ?_)) (c1.add c2)
  have hR6 : 6 ≤ R i := by linarith [hR i]
  set y := N.ny hδ hB hℓ eδ i h with hy
  have g1 := glued_mulM (J := J i) hM (neckCoef_cap (S i)) (k := ℓ + m) (hδ := hδ i) hR6 (SFT.Orientation.B _ _ (hδ i) (R i) y)
  have g2 := anti_mulM (J := J i) (S i).2.2 hM (neckCoef_cap (S i)) (k := ℓ + m) (hδ := hδ i) hR6 (SFT.Orientation.B _ _ (hδ i) (R i) y)
  have g3 := pair_B (k := ℓ + m) (hδ := hδ i) (J' := matJ (Mdl.bas (V i)) (J i)) (R i) (neckCoef_cap (S i)).h₁ (neckCoef_cap (S i)).h₂ y
  have g4 : pairD (J i) (neckCoef_cap (S i)) (R i) (SFT.Orientation.B _ _ (hδ i) (R i) y) = SFT.Orientation.B _ _ (hδ i) (R i) (pD J hδ S (ℓ + m) i y) := g3.symm
  rw [g4] at g1 g2
  change mulM _ _ _ hM (SFT.Orientation.B _ _ (hδ i) (R i) (pD J hδ S (ℓ + m) i y - N.nz hδ hℓ eδ i (D m h))) + _ = _ - mulM _ _ _ hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (D m h)))
  rw [map_sub, map_sub, sub_add_eq_add_sub]
  congr 1
  exact Prod.ext g1.symm g2.symm

/-! ## 3. The two operators off the necks and on the necks -/

/-- The operators correspond to each other where `τ` is defined. -/
theorem cr_core {h : X.S → F} {g : X'.S → F} {y : X'.S} (hy : y ∈ a.τ.source) (hW : y ∉ W'.pts) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h (a.τ y)) (e : ∀ z ∈ a.τ.source, g z = h (a.τ z)) :
    B'.cr A' g y = B.cr A h (a.τ y) ∘L a.D y := by
  have hW1 := a.notMem hy hW
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => h (a.τ z)) y ((X.d h (a.τ y) : E2 →L[ℝ] F).comp (a.D y) : E2 →L[ℝ] F) := HasMFDerivAt.comp (g := h) y hh.hasMFDerivAt (a.hasD hy)
  have h2 : X'.d g y = (X.d h (a.τ y)) ∘L a.D y := by
    refine (h1.congr_of_eventuallyEq ?_).mfderiv
    filter_upwards [a.τ.open_source.mem_nhds hy] with z hz using e z hz
  refine ContinuousLinearMap.ext fun v => ?_
  have h3 : a.D y (X'.j.J y v) = X.j.J (a.τ y) (a.D y v) := a.hol y hy v
  have h4 : A' y (h (a.τ y)) v = A (a.τ y) (h (a.τ y)) (a.D y v) := a.A y hy hW _ v
  rw [cr_off A' g hW, _root_.add_apply, dbar_apply B' g hW, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h3, a.P y hy hW, a.K y hy hW, e y hy, h4, cr_off A h hW1, _root_.add_apply, dbar_apply B h hW1]

/-- A form on `X'` is determined by its values where `τ` is defined and by its values on `∂_s` on the necks. -/
theorem form_extG {η η' : (B'.sp ℓ hℓ) m} (h1 : ∀ y ∈ a.τ.source, y ∉ W'.pts → B'.ev hℓ m y η = B'.ev hℓ m y η') (h2 : ∀ i (q : ℝ × ℝ), |q.1| < 6 → B'.ev hℓ m (N.pt i q) η (N.vs i (N.pt i q)) = B'.ev hℓ m (N.pt i q) η' (N.vs i (N.pt i q))) : η = η' := B'.ev_inj fun y => by
  by_cases hW : y ∈ W'.pts
  · exact ((B'.ev_mem_forms η).1.zero _ hW).trans ((B'.ev_mem_forms η').1.zero _ hW).symm
  by_cases hy : y ∈ a.τ.source
  · exact h1 y hy hW
  · obtain ⟨i, hi⟩ := N.cover y hy
    refine ext_vs hi ((B'.ev_mem_forms _).1.anti y hW) ((B'.ev_mem_forms _).1.anti y hW) ?_
    obtain ⟨q, hq, rfl⟩ := exists_pt hi
    exact h2 i q hq

/-! ## 4. The rest has finite rank -/

theorem cpt_of_fin {K Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : K →L[ℝ] Y) : IsCompactOperator L := isCompactOperator_of_finiteDimensional_range L

theorem cpt_pi {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] {f : ∀ i, E → Y i} (h : ∀ i, IsCompactOperator (f i)) : IsCompactOperator fun x i => f i x := by
  choose K hK hK' using h
  exact ⟨Set.univ.pi K, isCompact_univ_pi hK, mem_of_superset ((iInter_mem).2 hK') fun u hu i _ => mem_iInter.1 hu i⟩

section Main

variable {hδ hB hℓ eδ hM lam}

/-- For the constants `0` the total gluing map is the glued pair up to maps which factor through the mean value. -/
theorem exists_nt_split (i : 𝒩) : ∃ (l : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] kerLoops (J i) (S i).1) (L₁ L₂ : kerLoops (J i) (S i).1 →L[ℝ] Mdl.Sp (V i) (ℓ + m + 1) (hδ i)),
    ∀ h, (N.nt hδ hB hℓ eδ hM lam i (0, h)).1.1 = (N.nsM hδ hB hℓ eδ hM i h).1 + L₁ (l h) ∧ (N.nt hδ hB hℓ eδ hM lam i (0, h)).2 = ((N.nsM hδ hB hℓ eδ hM i h).2 + L₂ (l h), l h) := by
  let p1 := ContinuousLinearMap.fst ℝ (Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) (Mdl.Sp (V i) (ℓ + m + 1) (hδ i))
  let p2 := ContinuousLinearMap.snd ℝ (Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) (Mdl.Sp (V i) (ℓ + m + 1) (hδ i))
  let l : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] kerLoops (J i) (S i).1 := ((1 / 2 : ℝ) • (lam i ∘L (p1 + p2))) ∘L (SFT.Orientation.B (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) (R i)).toContinuousLinearMap ∘L N.ny hδ hB hℓ eδ i
  refine ⟨l, LinearMap.toContinuousLinearMap (cutL (Mdl.bas (V i)) (J i) (ℓ + m + 1) (hδ i) (S i).2.2 (test_w₀ hM)), -LinearMap.toContinuousLinearMap (cutL (Mdl.bas (V i)) (J i) (ℓ + m + 1) (hδ i) (S i).2.2 (test_w₁ hM)), fun h => ?_⟩
  have e := totL_apply (U := PUnit.{1}) (b := Mdl.bas (V i)) (S i).2.2 hM (lam i) (R i) (N.nx hδ hB hℓ eδ i ((0, h) : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m))
  have e0 : (N.nx hδ hB hℓ eδ i ((0, h) : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)).2.1 = 0 := rfl
  constructor
  · refine (congrArg (fun z => z.1.1) e).trans ?_
    rw [e0]; simp only [map_zero, add_zero]; rfl
  · exact congrArg Prod.snd e

variable (hR : ∀ i, 7 ≤ R i) (hA : B.IsZeroOrder A) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (h1 : ∀ i, (Φ true i).loop = S i) (h2 : ∀ i, (Φ false i).loop = (S i).neg)

include hR hA hD h1 h2

/-- **The anti-glued parts**: `N_S`, extended to the constants in any way, takes the anti-glued sections to the anti-glued forms up to a compact operator. -/
theorem cpt_anti (i : 𝒩) (AT : (Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × kerLoops (J i) (S i).1) →L[ℝ] Mdl.Sp (V i) (ℓ + m) (hδ i)) (hAT : ∀ u, AT (u, 0) = nS J hδ S (ℓ + m) i u) :
    IsCompactOperator fun h => AT (N.nt hδ hB hℓ eδ hM lam i (0, h)).2 - (N.ntF hδ hℓ eδ hM i (D m h)).2 := by
  obtain ⟨l, L₁, L₂, hl⟩ := N.exists_nt_split (hδ := hδ) (hB := hB) (hℓ := hℓ) (eδ := eδ) (hM := hM) (lam := lam) i
  have c1 := (N.cpt_nsM hδ hB hℓ eδ hM hR hA hD (h1 i) (h2 i)).clm_comp (ContinuousLinearMap.snd ℝ _ _)
  have c2 := (cpt_of_fin (nS J hδ S (ℓ + m) i ∘L L₂ + AT ∘L ContinuousLinearMap.inr ℝ _ _)).comp_clm l
  refine cast (congrArg IsCompactOperator (funext fun h => ?_)) (c1.add c2)
  rw [(hl h).2]
  have e : AT ((N.nsM hδ hB hℓ eδ hM i h).2 + L₂ (l h), l h) = nS J hδ S (ℓ + m) i (N.nsM hδ hB hℓ eδ hM i h).2 + (nS J hδ S (ℓ + m) i (L₂ (l h)) + AT (0, l h)) := by
    rw [← hAT, ← hAT, ← map_add, ← map_add]; congr 1; exact Prod.ext (by simp) (by simp)
  rw [e]
  change (nS J hδ S (ℓ + m) i (N.nsM hδ hB hℓ eδ hM i h).2 - (N.ntF hδ hℓ eδ hM i (D m h)).2) + (nS J hδ S (ℓ + m) i (L₂ (l h)) + AT (0, l h)) = _
  abel

variable (hA' : B'.IsZeroOrder A') {D' : ScOperator (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B'.sp ℓ hℓ)} (hD' : ∀ m v y, B'.ev hℓ m y (D' m v) = B'.cr A' (fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
  {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ}
  {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ} (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T) (hT' : N.GlueF hδ hℓ eδ hM T')

include hA' hD' hT hT'

/-- **The glued parts**: the operator on `X'` takes the glued sections to the glued forms up to a compact operator. -/
theorem cpt_glued : IsCompactOperator fun h => D' m (T (0, h)).1 - (T' (D m h)).1 := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  choose l L₁ L₂ hl using fun i => N.exists_nt_split (hδ := hδ) (hB := hB) (hℓ := hℓ) (eδ := eδ) (hM := hM) (lam := lam) i
  choose Y hY using fun i => exists_matG (V := V i) (glZ (SmLoop.canZ (Mdl.bas (V i)) (Mdl.zeroLoop (V i)) (S i) 0) (SmLoop.canZ (Mdl.bas (V i)) (S i) (Mdl.zeroLoop (V i)) 0) (matS (Mdl.bas (V i)) (S i).1) (R i))
  choose Q cQ hQ using fun i => N.exists_zero (i := i) hA' ((neckCoef_cap (S i)).isCoef_glZ (R i)) hk (hδ i)
  let nu : ∀ i, (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp (V i) (ℓ + m + 1) (hδ i) := fun i => ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _ ∘L N.nt hδ hB hℓ eδ hM lam i ∘L ContinuousLinearMap.inr ℝ _ _
  let om : ∀ i, (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp (V i) (ℓ + m) (hδ i) := fun i => gS J R hδ S (ℓ + m) i ∘L nu i - ContinuousLinearMap.fst ℝ _ _ ∘L N.ntF hδ hℓ eδ hM i ∘L D m - Q i ∘L nu i
  have com : ∀ i, IsCompactOperator (om i) := fun i => by
    have c1 := (N.cpt_nsM hδ hB hℓ eδ hM hR hA hD (h1 i) (h2 i)).clm_comp (ContinuousLinearMap.fst ℝ _ _)
    have c2 := (cpt_of_fin (gS J R hδ S (ℓ + m) i ∘L L₁ i)).comp_clm (l i)
    refine cast (congrArg IsCompactOperator (funext fun h => ?_)) ((c1.add c2).sub ((cQ i).comp_clm (nu i)))
    have e : nu i h = (N.nsM hδ hB hℓ eδ hM i h).1 + L₁ i (l i h) := (hl i h).1
    change (gS J R hδ S (ℓ + m) i (N.nsM hδ hB hℓ eδ hM i h).1 - (N.ntF hδ hℓ eδ hM i (D m h)).1) + gS J R hδ S (ℓ + m) i (L₁ i (l i h)) - Q i (nu i h) = gS J R hδ S (ℓ + m) i (nu i h) - (N.ntF hδ hℓ eδ hM i (D m h)).1 - Q i (nu i h)
    rw [e, map_add (gS J R hδ S (ℓ + m) i)]; abel
  -- the values on the core and on the necks
  have core : ∀ h, ∀ y ∈ a.τ.source, y ∉ W'.pts → B'.ev hℓ m y (D' m (T (0, h)).1 - (T' (D m h)).1) = 0 := fun h y hy hW => by
    rw [map_sub, hT'.core _ y hy, hD', hD]
    refine sub_eq_zero.2 (cr_core hy hW (mdiff_sev hB hℓ _ m h (a.notMem hy hW)) fun z hz => ?_)
    rw [hT.core _ z hz]; simp only [map_zero, add_zero]
  have neck : ∀ h i (q : ℝ × ℝ), |q.1| ≤ 3 → (2 : ℝ) • B'.ev hℓ m (N.pt i q) (D' m (T (0, h)).1 - (T' (D m h)).1) (N.vs i (N.pt i q)) = N.Λ i (N.pt i q) (Mdl.val hk (om i h) q) := fun h i q hq3 => by
    have hq : |q.1| < 6 := by linarith
    have hy := pt_mem (N := N) (i := i) hq
    have hW := N.free i _ hy
    have g1 := cr_neck (N := N) (i := i) (A' := A') (h := fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z (T (0, h)).1) (v := Mdl.val hk1 (nu i h)) hq (mdiff_sev hB' hℓ _ m _ hW)
      ((Mdl.contDiff_val (by omega) (nu i h)).differentiable one_ne_zero q) fun p hp => hT.neck (0, h) i p hp
    have g2 : Mdl.val hk (om i h) q = Mdl.val hk (gS J R hδ S (ℓ + m) i (nu i h)) q - Mdl.val hk (N.ntF hδ hℓ eδ hM i (D m h)).1 q - Mdl.val hk (Q i (nu i h)) q := by
      change Mdl.valL hk q (_ - _ - _) = _; rw [map_sub, map_sub]; rfl
    have g3 := val_dOpG hk (J i) ((neckCoef_cap (S i)).isCoef_glZ (R i)) (hY i) (nu i h) q
    rw [show dOp (ℓ + m) (hδ i) _ _ _ (nu i h) = gS J R hδ S (ℓ + m) i (nu i h) from rfl] at g3
    have g4 := hQ i (Y i) (hY i) (nu i h) q hq3
    have g5 := hT'.neck (D m h) i q hq
    have g6 : N.Λ i (N.pt i q) (N.Λ' i (N.pt i q) (B'.ev hℓ m (N.pt i q) (D' m (T (0, h)).1) (N.vs i (N.pt i q)))) = B'.ev hℓ m (N.pt i q) (D' m (T (0, h)).1) (N.vs i (N.pt i q)) := by
      rw [N.proj i _ hy]; exact (B'.ev_mem_forms _).1.proj hW _
    rw [map_sub, _root_.sub_apply, smul_sub, g5, ← g6, hD', ← map_smul, g1, ← map_sub (N.Λ i (N.pt i q)), g2, g3, g4, _root_.sub_apply]
    congr 1; abel
  -- the pairs supported in the middle of the necks
  let Z : ∀ i, Submodule ℝ (Mdl.Sp (V i) (ℓ + m) (hδ i)) := fun i => ⨅ q : {q : ℝ × ℝ // 1 < |q.1|}, LinearMap.ker (Mdl.valL (V := V i) (hd := hδ i) hk q.1).toLinearMap
  have hZ : ∀ i u, u ∈ Z i ↔ ∀ q : ℝ × ℝ, 1 < |q.1| → Mdl.val hk u q = 0 := fun i u => by
    simp only [Z, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]; rfl
  have cZ : ∀ i, IsClosed (Z i : Set (Mdl.Sp (V i) (ℓ + m) (hδ i))) := fun i => by
    have : (Z i : Set (Mdl.Sp (V i) (ℓ + m) (hδ i))) = ⋂ q : {q : ℝ × ℝ // 1 < |q.1|}, {u | Mdl.valL hk q.1 u = 0} := by
      ext u; simp only [Z, SetLike.mem_coe, Submodule.mem_iInf, mem_iInter]; rfl
    rw [this]; exact isClosed_iInter fun q => isClosed_eq (Mdl.valL hk q.1).continuous continuous_const
  let om' : ∀ i, (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp (V i) (ℓ + m) (hδ i) := fun i => cutN (finrank ℝ (V i)) (ℓ + m) (hδ i) psi mult_psi ∘L om i
  have vom : ∀ i h q, Mdl.val hk (om' i h) q = psi q.1 • Mdl.val hk (om i h) q := fun i h q => val_cutN hk mult_psi _ q
  have om0 : ∀ h i (q : ℝ × ℝ), 1 < |q.1| → |q.1| ≤ 3 → Mdl.val hk (om i h) q = 0 := fun h i q h3 h4 => by
    have hq : |q.1| < 6 := by linarith
    have hs : N.pt i q ∈ a.τ.source := by
      rcases lt_abs.1 h3 with h | h
      · exact (N.core false i q (lt_pos hq false) ((pos_bd.2 rfl).2 (by linarith))).1
      · exact (N.core true i q (lt_pos hq true) ((pos_bd.1 rfl).2 (by linarith))).1
    have g := neck h i q h4
    rw [core h _ hs (N.free i _ (pt_mem hq)), _root_.zero_apply, smul_zero] at g
    have g' := congrArg (N.Λ' i (N.pt i q)) g.symm
    rwa [N.inv i _ (pt_mem hq), map_zero] at g'
  have mom : ∀ i h, om' i h ∈ Z i := fun i h => (hZ i _).2 fun q hq => by
    rw [vom]
    rcases le_or_gt |q.1| 3 with h' | h'
    · rw [om0 h i q hq h', smul_zero]
    · rw [psi_zero _ h', zero_smul]
  have com' : ∀ i, IsCompactOperator (om' i) := fun i => (com i).clm_comp (cutN (finrank ℝ (V i)) (ℓ + m) (hδ i) psi mult_psi)
  let r : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → ∀ i, Z i := fun h i => ⟨om' i h, mom i h⟩
  have cr : IsCompactOperator r := cpt_pi fun i => (com' i).codRestrict (mom i) (cZ i)
  obtain ⟨G, G1, G2⟩ := exists_glueF (N := N) (B' := B') hδ hℓ rfl hk eδ (E := ∀ i, Z i) 0 (fun i => (Z i).subtypeL ∘L ContinuousLinearMap.proj i) fun x b i q _ hq2 => by
    have h3 : 1 < |q.1| := by
      cases b
      · exact lt_abs.2 (Or.inl ((pos_bd.2 rfl).1 hq2))
      · exact lt_abs.2 (Or.inr (by linarith [(pos_bd.1 rfl).1 hq2]))
    change (Φ b i).Λ _ (Mdl.val hk (x i).1 q) = sg b • B.ev hℓ m _ (0 : (B.sp ℓ hℓ) m) _
    rw [(hZ i _).1 (x i).2 q h3, map_zero, map_zero, _root_.zero_apply, smul_zero]
  refine cast (congrArg IsCompactOperator (funext fun h => ?_)) (cr.clm_comp ((2⁻¹ : ℝ) • G))
  refine N.form_extG (hℓ := hℓ) (fun y hy hW => ?_) fun i q hq => ?_
  · refine Eq.trans ?_ (core h y hy hW).symm
    change B'.ev hℓ m y ((2⁻¹ : ℝ) • G (r h)) = 0
    rw [map_smul, G1 _ y hy]
    change (2⁻¹ : ℝ) • (B.ev hℓ m _ (0 : (B.sp ℓ hℓ) m) ∘L a.D y) = 0
    rw [map_zero, ContinuousLinearMap.zero_comp, smul_zero]
  · change B'.ev hℓ m (N.pt i q) ((2⁻¹ : ℝ) • G (r h)) (N.vs i (N.pt i q)) = _
    rw [map_smul, _root_.smul_apply, G2 _ i q hq]
    refine (inv_smul_eq_iff₀ two_ne_zero).2 ?_
    change N.Λ i (N.pt i q) (Mdl.val hk (om' i h) q) = _
    rcases le_or_gt |q.1| 1 with h' | h'
    · rw [vom, psi_one h', one_smul]; exact (neck h i q (by linarith)).symm
    · have hs : N.pt i q ∈ a.τ.source := by
        rcases lt_abs.1 h' with h | h
        · exact (N.core false i q (lt_pos hq false) ((pos_bd.2 rfl).2 (by linarith))).1
        · exact (N.core true i q (lt_pos hq true) ((pos_bd.1 rfl).2 (by linarith))).1
      rw [(hZ i _).1 (mom i h) q h', map_zero]
      refine Eq.symm ?_
      rw [core h _ hs (N.free i _ (pt_mem hq)), _root_.zero_apply, smul_zero]

/-- **The gluing maps take the operators to each other** up to a compact operator: `D' ⊕ N_S` on the glued surface and the anti-glued parts, and `(k, h) ↦ b k + D h` on `X`, for any columns `b` and any extension of `N_S` to the constants. -/
theorem cpt_full {AT : ∀ i, (Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × kerLoops (J i) (S i).1) →L[ℝ] Mdl.Sp (V i) (ℓ + m) (hδ i)} (hAT : ∀ i u, AT i (u, 0) = nS J hδ S (ℓ + m) i u) (c : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) :
    IsCompactOperator fun x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m => ((D' m (T x).1, fun i => AT i ((T x).2 i)) : ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ) - T' (c x.1 + D m x.2) := by
  let L : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ :=
    ((D' m ∘L ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i => AT i ∘L ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _)) ∘L T.toContinuousLinearMap - T'.toContinuousLinearMap ∘L c.coprod (D m)
  have k1 := (cpt_of_fin (L ∘L ContinuousLinearMap.inl ℝ _ _)).comp_clm (ContinuousLinearMap.fst ℝ (Csts J S) ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m))
  have k2 := (N.cpt_glued hB' hR hA hD h1 h2 hA' hD' hT hT').clm_comp (ContinuousLinearMap.inl ℝ ((B'.sp ℓ hℓ) m) (AntiF V (ℓ + m) hδ))
  have k3 := (cpt_pi fun i => N.cpt_anti (hδ := hδ) (eδ := eδ) (hM := hM) (lam := lam) hR hA hD h1 h2 i (AT i) (hAT i)).clm_comp (ContinuousLinearMap.inr ℝ ((B'.sp ℓ hℓ) m) (AntiF V (ℓ + m) hδ))
  refine cast (congrArg IsCompactOperator (funext fun x => ?_)) (k1.add ((k2.add k3).comp_clm (ContinuousLinearMap.snd ℝ (Csts J S) ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m))))
  have e1 : L x = L (x.1, 0) + L (0, x.2) := by rw [← map_add]; congr 1; exact Prod.ext (by simp) (by simp)
  refine Eq.trans (congrArg (L (x.1, 0) + ·) ?_) e1.symm
  have e2 : L (0, x.2) = ((D' m (T (0, x.2)).1, fun i => AT i ((T (0, x.2)).2 i)) : ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ) - T' (c 0 + D m x.2) := rfl
  rw [e2, map_zero, zero_add]
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact add_zero _
  · change 0 + (AT i (N.nt hδ hB hℓ eδ hM lam i (0, x.2)).2 - (N.ntF hδ hℓ eδ hM i (D m x.2)).2) = AT i ((T (0, x.2)).2 i) - (T' (D m x.2)).2 i
    rw [zero_add, hT.anti, hT'.anti]

omit hD hD' in
/-- **The gluing maps for the operators of the two surfaces**, with the operators `N_S`, extended to the constants in any way, for the anti-glued parts. -/
theorem near_crF (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U)
    {AT : ∀ i, (Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × kerLoops (J i) (S i).1) →L[ℝ] Mdl.Sp (V i) (ℓ + m) (hδ i)} (hAT : ∀ i u, AT i (u, 0) = nS J hδ S (ℓ + m) i u) {S₀ : FredholmOp (Anti J S (ℓ + m + 1) hδ) (AntiF V (ℓ + m) hδ)} (h₀ : ∀ y i, S₀.1 y i = AT i (y i))
    (c : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) : Near T T' (colsOp c (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') S₀) := by
  refine near_of_isCompact ?_
  have key := N.cpt_full hB' hR hA (exists_crOp hB hA hℓ).choose_spec h1 h2 hA' (exists_crOp hB' hA' hℓ).choose_spec hT hT' hAT c
  refine cast (congrArg IsCompactOperator (funext fun x => ?_)) key
  refine congrArg (· - T' (c x.1 + (exists_crOp hB hA hℓ).choose m x.2)) ?_
  exact Prod.ext rfl (funext fun i => (h₀ (T x).2 i).symm)

end Main

set_option maxHeartbeats 1000000 in
/-- **The gluing maps for the operators of the two surfaces**, for the necks with the numbers `0, …, n - 1` and the invertible operators `N_S` with the constants. -/
theorem near_piF {n : ℕ} {V : Fin n → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : Fin n → ℝ} (N : NeckSurf a Φ J R)
    {δ : Fin n → ℝ} {hδ : ∀ i, 0 ≤ δ i} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1}
    (hR : ∀ i, 7 ≤ R i) (hA : B.IsZeroOrder A) (h1 : ∀ i, (Φ true i).loop = S i) (h2 : ∀ i, (Φ false i).loop = (S i).neg) (hA' : B'.IsZeroOrder A')
    {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ}
    {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ} (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T) (hT' : N.GlueF hδ hℓ eδ hM T') (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U)
    (h0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0) (c : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) :
    Near T T' (colsOp c (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') (piF fun i => antiOp (Mdl.bas (V i)) (ℓ + m) (hδ i) (S i).2.2 (h0 i) (gap i) (S i).2.1)) :=
  N.near_crF hB' hR hA h1 h2 hA' hT hT' hE hE' (AT := fun i => dAnti (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.1 (S i).2.2 GWMemoir.Neck.isCutoff_stdCutoff) (fun i u => by
    rw [dAnti_apply, dConst_apply, dOpC_apply]; simp only [neg_zero, sub_zero, map_zero, add_zero]; rfl) (fun y i => piF_apply _ y i) c

end NeckSurf

end SFT.Orientation
