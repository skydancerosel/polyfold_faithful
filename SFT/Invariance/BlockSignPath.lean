import SFT.Invariance.FrameDegPath
import SFT.Invariance.BlockSignLaws
import SFT.Invariance.FaceAllFloors
import SFT.Invariance.FacePathTransport
import SFT.Orientation.PointOrientation
import Polyfold.Chapter6.ProperHomotopy

/-!
# The signs at the blocks along a path of operators

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6, Lemma 6.6.4 and Theorem 6.6.8.

Let `γ(q)`, `q ∈ [0, 1]`, be a path of smooth objects in the domain of a chart, `S_q` sc⁺-sections with `(∂̄_J̃ + S_q)(γ(q)) = 0`, and `L_q` the linearization of `∂̄_J̃ + S_q` at `γ(q)`. Let `L_0` be onto, and let the derivative of the value of the marked sphere map `ker L_0` isomorphically to `ℝᵐ`. No condition on the nodes of the buildings over `γ(q)` occurs, and `γ(q)` need not be a solution of a perturbed equation.

* `square`: the parameter `q ↦ q² / 4`, which maps a neighbourhood of `[0, 1]` to `[0, 1]`.
* **`blockSignOf_eventually_eq`**: for orientations which are parallel along paths in the charts, the sign at the block is constant for small `q`, and `L_q` has the properties of `L_0`.
* **`blockSignOf_limDeco_eventually_eq`**: this holds for the orientations `limDeco`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

/-! ## 1. The parameter -/

/-- The map `q ↦ q² / 4`. It maps a neighbourhood of `[0, 1]` to `[0, 1]`. -/
def square (q : Fin 1 → ℝ) : Fin 1 → ℝ := pt1 (q 0 ^ 2 / 4)

theorem contDiff_square : ContDiff ℝ ∞ square := contDiff_pi.2 fun _ => ((contDiff_apply ℝ ℝ (0 : Fin 1)).pow 2).div_const 4

theorem square_zero : square 0 = 0 := funext fun _ => by change (0 : ℝ) ^ 2 / 4 = 0; norm_num

theorem eventually_square_mem : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), square q ∈ Icc (0 : Fin 1 → ℝ) 1 := by
  have h1 : IsOpen {q : Fin 1 → ℝ | |q 0| < 2} := isOpen_lt (continuous_apply 0).abs continuous_const
  have h2 : Icc (0 : Fin 1 → ℝ) 1 ⊆ {q : Fin 1 → ℝ | |q 0| < 2} := fun q hq => by
    have a : 0 ≤ q 0 := hq.1 0
    have b : q 0 ≤ 1 := hq.2 0
    change |q 0| < 2
    rw [abs_of_nonneg a]; linarith
  filter_upwards [h1.mem_nhdsSet.2 h2] with q hq
  refine pt1_mem_Icc ⟨by positivity, ?_⟩
  have h3 : q 0 ^ 2 < 2 ^ 2 := sq_lt_sq' (abs_lt.1 hq).1 (abs_lt.1 hq).2
  linarith

/-- What holds at `q² / 4` for `q` near `0` in `[0, 1]` holds near `0` in `[0, 1]`. -/
theorem eventually_of_square {p : (Fin 1 → ℝ) → Prop} (h : ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0, p (square b)) : ∀ᶠ q in 𝓝[Icc (0 : Fin 1 → ℝ) 1] 0, p q := by
  let c : (Fin 1 → ℝ) → Icc (0 : Fin 1 → ℝ) 1 := fun q => ⟨pt1 (projIcc (0 : ℝ) 1 zero_le_one (2 * √(q 0)) : ℝ), pt1_mem_Icc (projIcc (0 : ℝ) 1 zero_le_one _).2⟩
  have hc : Continuous c := (continuous_pi fun _ => continuous_subtype_val.comp (continuous_projIcc.comp (continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply 0))))).subtype_mk _
  have h0 : c 0 = par0 := Subtype.ext (congrArg pt1 (by
    change (projIcc (0 : ℝ) 1 zero_le_one (2 * √0) : ℝ) = 0
    rw [Real.sqrt_zero, mul_zero, projIcc_left]))
  have h1 : ∀ᶠ q in 𝓝 (0 : Fin 1 → ℝ), p (square (c q)) := (hc.tendsto 0).eventually (h0.symm ▸ h)
  have h2 : ∀ᶠ q in 𝓝 (0 : Fin 1 → ℝ), q 0 < 1 / 4 := (continuous_apply (0 : Fin 1)).continuousAt.eventually_lt continuousAt_const (by change (0 : ℝ) < 1 / 4; norm_num)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h3 h4 h5
  have a : 0 ≤ q 0 := h5.1 0
  have h6 : √(q 0) ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have h7 : square (c q) = q := funext fun i => by
    rw [Subsingleton.elim i 0]
    change (projIcc (0 : ℝ) 1 zero_le_one (2 * √(q 0)) : ℝ) ^ 2 / 4 = q 0
    rw [projIcc_of_mem zero_le_one ⟨by positivity, by linarith⟩, mul_pow, Real.sq_sqrt a]
    ring
  rwa [h7] at h3

/-! ## 2. The sign along a path -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {m : ℕ} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

section Sign

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

/-- **The sign at a block is constant for small `q`** along a path `γ(q)` in the domain of a chart, for the linearizations `L_q` of `∂̄_J̃ + S_q` with `(∂̄_J̃ + S_q)(γ(q)) = 0`, if `L_0` is onto with a kernel of dimension `m` which the derivative of the value of the marked sphere maps onto `ℝᵐ`. The operators `L_q`, `q` small, have the same properties. The decorations over `γ(q)` belong together, and the orientations are parallel. -/
theorem blockSignOf_eventually_eq (hX : R.S.A.X.PObj.IsTame) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {o : DecoOrientation hF bp}
    (ho : IsParallel hX hbump hft hsec o) {x₀ : R.S.A.Obj} (T : ChartTriv R x₀) (γ : (Fin 1 → ℝ) → R.S.A.X.PObj.Level 1) (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun q => R.S.A.X.PObj.levelVal 1 (γ q)) (hγT : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ T.V)
    (hs : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ R.S.A.X.PObj.smoothSet) (S : (Fin 1 → ℝ) × R.S.A.Obj → pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj)) (hS : (R.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) R.S.A.X.PObj)).IsScPlusSection S)
    (hq : ∀ q, R.S.A.B.IsScPlusSection (Polyfold.pullbackSlice S q)) (h0 : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice S q)) (R.S.A.X.PObj.levelVal 1 (γ q)))
    (p : ∀ q, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (γ q))) (L : ∀ q, Op R (γ q)) (hL : ∀ q (h : q ∈ Icc (0 : Fin 1 → ℝ) 1), SBLocalization.Reads (p q) (L q) ((p q).stabT hft.toIsScFredholmSection (hq q) (h0 q h)))
    (d : ∀ q, Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 (γ q)))) (hd : ∀ q, T.Par (d 0) (d q)) (h1 : Surjective (L 0)) (h2 : Module.finrank ℝ (LinearMap.ker (L 0)) = m) (h3 : dMark R hΦ '' kerCarrier (L 0) = univ) :
    ∀ᶠ q in 𝓝[Icc (0 : Fin 1 → ℝ) 1] 0, Surjective (L q) ∧ Module.finrank ℝ (LinearMap.ker (L q)) = m ∧ dMark R hΦ '' kerCarrier (L q) = univ ∧ blockSignOf hΦ o (γ q) (T.move (hγT q)) (d q) (L q) = blockSignOf hΦ o (γ 0) (T.move (hγT 0)) (d 0) (L 0) := by
  have hc : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ T.chart.φ.source := fun q => T.chart_source.symm.subset (hγT q)
  have hσ : (rnPolyfold 1).IsScSmoothMap (rnPolyfold 1) square := isScSmoothMap_rn_rn_of_contDiff contDiff_square
  let y : (Fin 1 → ℝ) → R.S.A.X.PObj.Level 1 := fun q => γ (square q)
  have hy : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun q => R.S.A.X.PObj.levelVal 1 (y q) := MPolyfold.IsScSmoothMap.comp (g := fun q => R.S.A.X.PObj.levelVal 1 (γ q)) (f := square) hγ hσ
  have hS' := hS.reparamSmooth contDiff_square
  obtain ⟨D, hD⟩ := exists_pathData_of_section hX hbump hft T.isChart_chart hy (fun q => hc (square q)) hS' (by
    filter_upwards [eventually_square_mem] with q hq'
    exact h0 _ hq')
  have hm : ∀ b : Icc (0 : Fin 1 → ℝ) 1, square b ∈ Icc (0 : Fin 1 → ℝ) 1 := fun b => eventually_nhdsSet_iff_forall.1 eventually_square_mem _ b.2 |>.self_of_nhds
  have hread : ∀ b : Icc (0 : Fin 1 → ℝ) 1, SBLocalization.Reads (chartPtOf T.chart T.isChart_chart (hc (square b)) (hs (square b))) (L (square b)) (D.op (fun q => hs (square q)) b).1 := fun b => by
    have k := (hL _ (hm b)).stabT_change (p' := chartPtOf T.chart T.isChart_chart (hc (square b)) (hs (square b))) hft.toIsScFredholmSection (hq _) (h0 _ (hm b))
    have key : ∀ (S₁ S₂ : R.S.A.Obj → R.S.A.W) (_ : S₁ = S₂) (a₁ : R.S.A.B.IsScPlusSection S₁) (a₂ : R.S.A.B.IsScPlusSection S₂) (z₁ : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F S₁) (R.S.A.X.PObj.levelVal 1 (γ (square b)))) (z₂ : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F S₂) (R.S.A.X.PObj.levelVal 1 (γ (square b)))),
        (chartPtOf T.chart T.isChart_chart (hc (square b)) (hs (square b))).stabT hft.toIsScFredholmSection a₁ z₁ = (chartPtOf T.chart T.isChart_chart (hc (square b)) (hs (square b))).stabT hft.toIsScFredholmSection a₂ z₂ := by
      rintro _ _ rfl _ _ _ _; rfl
    have e := key _ _ (congrArg (fun S' => Polyfold.pullbackSlice S' (b : Fin 1 → ℝ)) hD).symm (hq (square b)) (IsStabKernels.isScPlusSection D.isStab b) (h0 _ (hm b)) (IsStabKernels.zero D.isStab b)
    exact Eq.mp (congrArg (fun M => SBLocalization.Reads (chartPtOf T.chart T.isChart_chart (hc (square b)) (hs (square b))) (L (square b)) M) e) k
  have e0 : square (par0 : Icc (0 : Fin 1 → ℝ) 1) = 0 := square_zero
  have e1 : ∀ q, q = 0 → Surjective (L q) ∧ Module.finrank ℝ (LinearMap.ker (L q)) = m ∧ dMark R hΦ '' kerCarrier (L q) = univ := by
    rintro _ rfl; exact ⟨h1, h2, h3⟩
  have e2 : ∀ q, q = 0 → blockSignOf hΦ o (γ q) (T.move (hγT q)) (d q) (L q) = blockSignOf hΦ o (γ 0) (T.move (hγT 0)) (d 0) (L 0) := by
    rintro _ rfl; rfl
  have e3 : ∀ q, q = 0 → ∀ q', T.Par (d q) (d q') := by
    rintro _ rfl; exact hd
  have main := eventually_frameDeg_eq hX hbump hft hsec D (fun q => hs (square q)) hy (isScSmoothMap_markVal (R := R) hΦ) (hread par0) (e1 _ e0).1 (e1 _ e0).2.1 (e1 _ e0).2.2
  refine eventually_of_square (main.mono fun b hb => ?_)
  obtain ⟨k1, k2, k3, k4⟩ := hb (L (square b)) (hread b)
  refine ⟨k1, k2, k3, ?_⟩
  have hbs : (rnPolyfold 1).IsScSmoothMap (rnPolyfold 1) fun q : Fin 1 → ℝ => q 0 • (b : Fin 1 → ℝ) := isScSmoothMap_rn_rn_of_contDiff ((contDiff_apply ℝ ℝ (0 : Fin 1)).smul contDiff_const)
  have hγg : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun q => R.S.A.X.PObj.levelVal 1 (y (q 0 • (b : Fin 1 → ℝ))) := MPolyfold.IsScSmoothMap.comp (g := fun q => R.S.A.X.PObj.levelVal 1 (y q)) (f := fun q : Fin 1 → ℝ => q 0 • (b : Fin 1 → ℝ)) hy hbs
  have g₀ : R.S.A.X.PObj.levelVal 1 (y (pt1 0 0 • (b : Fin 1 → ℝ))) = R.S.A.X.PObj.levelVal 1 (y (par0 : Icc (0 : Fin 1 → ℝ) 1)) := congrArg (fun q => R.S.A.X.PObj.levelVal 1 (y q)) (zero_smul ℝ (b : Fin 1 → ℝ))
  have g₁ : R.S.A.X.PObj.levelVal 1 (y (pt1 1 0 • (b : Fin 1 → ℝ))) = R.S.A.X.PObj.levelVal 1 (y b) := congrArg (fun q => R.S.A.X.PObj.levelVal 1 (y q)) (one_smul ℝ (b : Fin 1 → ℝ))
  have hd' : T.Par (d (square (par0 : Icc (0 : Fin 1 → ℝ) 1))) (d (square b)) := e3 _ e0 _
  have k := k4 hγg g₀ g₁ _ _ (ho T (y := y (par0 : Icc (0 : Fin 1 → ℝ) 1)) (y' := y b) (hγT _) (hγT _) (hs _) (hs _) hd' hγg (fun t _ => hγT _) g₀ g₁)
  have s0 := (MarkedPerturbation.blockSignOf_eq (T := T.move (hγT (square (par0 : Icc (0 : Fin 1 → ℝ) 1)))) (d := d (square (par0 : Icc (0 : Fin 1 → ℝ) 1))) hΦ o (hs _) (L (square (par0 : Icc (0 : Fin 1 → ℝ) 1)))).1 k.1
  have s1 := (MarkedPerturbation.blockSignOf_eq (T := T.move (hγT (square b))) (d := d (square b)) hΦ o (hs _) (L (square b))).1 k.2.1
  exact s1.trans (k.2.2.trans (s0.symm.trans (e2 _ e0)))


/-- **The sign at a block is constant for small `q`, for the orientations `limDeco`.** The conditions on paracompactness hold for each representative (`paracompactSpace_rn_prod`, `paracompactSpace_rn_pullback`, `paracompactSpace_rn_rn_prod`, `paracompactSpace_rn_rn_pullback`). -/
theorem blockSignOf_limDeco_eventually_eq (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ)
    {x₀ : R.S.A.Obj} (T : ChartTriv R x₀) (γ : (Fin 1 → ℝ) → R.S.A.X.PObj.Level 1) (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun q => R.S.A.X.PObj.levelVal 1 (γ q)) (hγT : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ T.V)
    (hs : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ R.S.A.X.PObj.smoothSet) (S : (Fin 1 → ℝ) × R.S.A.Obj → pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj)) (hS : (R.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) R.S.A.X.PObj)).IsScPlusSection S)
    (hq : ∀ q, R.S.A.B.IsScPlusSection (Polyfold.pullbackSlice S q)) (h0 : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice S q)) (R.S.A.X.PObj.levelVal 1 (γ q)))
    (p : ∀ q, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (γ q))) (L : ∀ q, Op R (γ q)) (hL : ∀ q (h : q ∈ Icc (0 : Fin 1 → ℝ) 1), SBLocalization.Reads (p q) (L q) ((p q).stabT hft.toIsScFredholmSection (hq q) (h0 q h)))
    (d : ∀ q, Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 (γ q)))) (hd : ∀ q, T.Par (d 0) (d q)) (h1 : Surjective (L 0)) (h2 : Module.finrank ℝ (LinearMap.ker (L 0)) = m) (h3 : dMark R hΦ '' kerCarrier (L 0) = univ) :
    ∀ᶠ q in 𝓝[Icc (0 : Fin 1 → ℝ) 1] 0, Surjective (L q) ∧ Module.finrank ℝ (LinearMap.ker (L q)) = m ∧ dMark R hΦ '' kerCarrier (L q) = univ ∧ blockSignOf hΦ (limDeco ha hX hF hft hsec hn hb) (γ q) (T.move (hγT q)) (d q) (L q) = blockSignOf hΦ (limDeco ha hX hF hft hsec hn hb) (γ 0) (T.move (hγT 0)) (d 0) (L 0) := by
  have hC := centreContinuous_all ha hX hF hft hsec hn hb
  exact blockSignOf_eventually_eq hX (admitsBumpFunctions_obj R) hft hsec hΦ (fun T _ _ hy hy' hs hs' _ _ h _ hγ hγT h₀ h₁ => transport_limDeco hC (admitsBumpFunctions_obj R) T hy hy' hs hs' h hγ hγT h₀ h₁) T γ hγ hγT hs S hS hq h0 p L hL d hd h1 h2 h3

end Sign

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["blockSignOf_eventually_eq", "blockSignOf_limDeco_eventually_eq"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
