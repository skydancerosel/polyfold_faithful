import SFT.MarkedInvariance.UnionFramesPath
import SFT.MarkedInvariance.UnionFrameStep
import SFT.Invariance.UnionNearCentre

/-!
# The sign of a frame near the start of a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), 1.8 and 1.9.

* `decoFrameSign_eventually_eq`: the operators `L_q` are the linearizations of `∂̄_J̃ + S_q` along a path `γ(q)`. If `L_0` is onto and the linear conditions `π_0` map its kernel isomorphically onto `K`, then `L_q` and `π_q` have the same properties for small `q`, and the frames with the same values of `π` have the same sign.
* **`decoFrameSign_limDeco_near`**: the same for the orientations `limDeco` and all decorations over `γ(q)` which belong to the given one over `γ(0)`.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

section Sign

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- **The sign of a frame is constant for small `q`** along a path `γ(q)` in the domain of a chart, for the linearizations `L_q` of `∂̄_J̃ + S_q`, and frames of the kernels with the same values of the linear conditions `π_q`. The decorations over `γ(q)` belong together, and the orientations are parallel. -/
theorem decoFrameSign_eventually_eq (hX : R.S.A.X.PObj.IsTame) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {o : DecoOrientation hF bp}
    (ho : IsParallel hX hbump hft hsec o) {x₀ : R.S.A.Obj} (T : ChartTriv R x₀) (γ : (Fin 1 → ℝ) → R.S.A.X.PObj.Level 1) (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun q => R.S.A.X.PObj.levelVal 1 (γ q)) (hγT : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ T.V)
    (hs : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ R.S.A.X.PObj.smoothSet) (S : (Fin 1 → ℝ) × R.S.A.Obj → pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj)) (hS : (R.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) R.S.A.X.PObj)).IsScPlusSection S)
    (hq : ∀ q, R.S.A.B.IsScPlusSection (Polyfold.pullbackSlice S q)) (h0 : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice S q)) (R.S.A.X.PObj.levelVal 1 (γ q)))
    (p : ∀ q, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (γ q))) (L : ∀ q, Op R (γ q)) (hL : ∀ q (h : q ∈ Icc (0 : Fin 1 → ℝ) 1), SBLocalization.Reads (p q) (L q) ((p q).stabT hft.toIsScFredholmSection (hq q) (h0 q h)))
    (d : ∀ q, Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 (γ q)))) (hd : ∀ q, T.Par (d 0) (d q)) {π : (Fin 1 → ℝ) → T.chart.φ.model.E 0 →L[ℝ] K} (hπ : ∀ v, Continuous fun q => π q v) (h1 : Surjective (L 0)) (h2 : Module.finrank ℝ (LinearMap.ker (L 0)) = Module.finrank ℝ K) (h3 : ∀ α, L 0 α = 0 → π 0 (chartVec T.chart.isChart α.1) = 0 → α = 0) :
    ∀ᶠ q in 𝓝[Icc (0 : Fin 1 → ℝ) 1] 0, Surjective (L q) ∧ Module.finrank ℝ (LinearMap.ker (L q)) = Module.finrank ℝ K ∧ (∀ α, L q α = 0 → π q (chartVec T.chart.isChart α.1) = 0 → α = 0) ∧
      ∀ {m : ℕ} (a₀ : Fin m → R.S.A.X.PObj.tangentFiber (γ 0)) (a : Fin m → R.S.A.X.PObj.tangentFiber (γ q)), m = Module.finrank ℝ K → (∀ i, L 0 (a₀ i) = 0) → (∀ i, L q (a i) = 0) → LinearIndependent ℝ a₀ → (∀ i, π q (chartVec T.chart.isChart (a i).1) = π 0 (chartVec T.chart.isChart (a₀ i).1)) →
        decoFrameSign o (γ q) (T.move (hγT q)) (d q) (L q) a = decoFrameSign o (γ 0) (T.move (hγT 0)) (d 0) (L 0) a₀ := by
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
  have e1 : ∀ q, q = 0 → Surjective (L q) ∧ Module.finrank ℝ (LinearMap.ker (L q)) = Module.finrank ℝ K ∧ ∀ α, L q α = 0 → π q (chartVec T.chart.isChart α.1) = 0 → α = 0 := by
    rintro _ rfl; exact ⟨h1, h2, h3⟩
  -- the statement for `q`, compared with a parameter `q₀ = 0`
  have e2 : ∀ q₀, q₀ = 0 → ∀ q, (∀ {m : ℕ} (a₀ : Fin m → R.S.A.X.PObj.tangentFiber (γ q₀)) (a : Fin m → R.S.A.X.PObj.tangentFiber (γ q)), m = Module.finrank ℝ K → (∀ i, L q₀ (a₀ i) = 0) → (∀ i, L q (a i) = 0) → LinearIndependent ℝ a₀ → (∀ i, π q (chartVec T.chart.isChart (a i).1) = π q₀ (chartVec T.chart.isChart (a₀ i).1)) →
      decoFrameSign o (γ q) (T.move (hγT q)) (d q) (L q) a = decoFrameSign o (γ q₀) (T.move (hγT q₀)) (d q₀) (L q₀) a₀) → ∀ {m : ℕ} (a₀ : Fin m → R.S.A.X.PObj.tangentFiber (γ 0)) (a : Fin m → R.S.A.X.PObj.tangentFiber (γ q)), m = Module.finrank ℝ K → (∀ i, L 0 (a₀ i) = 0) → (∀ i, L q (a i) = 0) → LinearIndependent ℝ a₀ → (∀ i, π q (chartVec T.chart.isChart (a i).1) = π 0 (chartVec T.chart.isChart (a₀ i).1)) → decoFrameSign o (γ q) (T.move (hγT q)) (d q) (L q) a = decoFrameSign o (γ 0) (T.move (hγT 0)) (d 0) (L 0) a₀ := by
    rintro _ rfl q h m a₀ a; exact h a₀ a
  have e3 : ∀ q, q = 0 → ∀ q', T.Par (d q) (d q') := by
    rintro _ rfl; exact hd
  have main := eventually_frameSign_eq hX hbump hft hsec D (fun q => hs (square q)) hy (π := fun q => π (square q)) (fun v => (hπ v).comp contDiff_square.continuous) (hread par0) (e1 _ e0).1 (e1 _ e0).2.1 (e1 _ e0).2.2
  refine eventually_of_square (main.mono fun b hb => ?_)
  obtain ⟨k1, k2, k3, k4⟩ := hb (L (square b)) (hread b)
  refine ⟨k1, k2, k3, e2 _ e0 _ fun {m} a₀ a z1 z2 z3 z4 z5 => ?_⟩
  have hbs : (rnPolyfold 1).IsScSmoothMap (rnPolyfold 1) fun q : Fin 1 → ℝ => q 0 • (b : Fin 1 → ℝ) := isScSmoothMap_rn_rn_of_contDiff ((contDiff_apply ℝ ℝ (0 : Fin 1)).smul contDiff_const)
  have hγg : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun q => R.S.A.X.PObj.levelVal 1 (y (q 0 • (b : Fin 1 → ℝ))) := MPolyfold.IsScSmoothMap.comp (g := fun q => R.S.A.X.PObj.levelVal 1 (y q)) (f := fun q : Fin 1 → ℝ => q 0 • (b : Fin 1 → ℝ)) hy hbs
  have g₀ : R.S.A.X.PObj.levelVal 1 (y (pt1 0 0 • (b : Fin 1 → ℝ))) = R.S.A.X.PObj.levelVal 1 (y (par0 : Icc (0 : Fin 1 → ℝ) 1)) := congrArg (fun q => R.S.A.X.PObj.levelVal 1 (y q)) (zero_smul ℝ (b : Fin 1 → ℝ))
  have g₁ : R.S.A.X.PObj.levelVal 1 (y (pt1 1 0 • (b : Fin 1 → ℝ))) = R.S.A.X.PObj.levelVal 1 (y b) := congrArg (fun q => R.S.A.X.PObj.levelVal 1 (y q)) (one_smul ℝ (b : Fin 1 → ℝ))
  have hd' : T.Par (d (square (par0 : Icc (0 : Fin 1 → ℝ) 1))) (d (square b)) := e3 _ e0 _
  have k := k4 hγg g₀ g₁ _ _ (ho T (y := y (par0 : Icc (0 : Fin 1 → ℝ) 1)) (y' := y b) (hγT _) (hγT _) (hs _) (hs _) hd' hγg (fun t _ => hγT _) g₀ g₁) a₀ a z1 z2 z3 z4 z5
  have e4 := decoFrameSign_eq (o := o) (T := T.move (hγT (square b))) (d := d (square b)) (L := L (square b)) (a := a) (hs (square b))
  have e5 := decoFrameSign_eq (o := o) (T := T.move (hγT (square (par0 : Icc (0 : Fin 1 → ℝ) 1)))) (d := d (square (par0 : Icc (0 : Fin 1 → ℝ) 1))) (L := L (square (par0 : Icc (0 : Fin 1 → ℝ) 1))) (a := a₀) (hs (square (par0 : Icc (0 : Fin 1 → ℝ) 1)))
  exact e4.trans (k.trans e5.symm)

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- **The sign of a frame near the start of a path**, for all decorations over `γ(q)` which belong to the given one over `γ(0) = x`. -/
theorem decoFrameSign_limDeco_near (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    {x₀ : R.S.A.Obj} (T : ChartTriv R x₀) (γ : (Fin 1 → ℝ) → R.S.A.X.PObj.Level 1) (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun q => R.S.A.X.PObj.levelVal 1 (γ q)) (hγT : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ T.V)
    (hs : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ R.S.A.X.PObj.smoothSet) (S : (Fin 1 → ℝ) × R.S.A.Obj → pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj)) (hS : (R.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) R.S.A.X.PObj)).IsScPlusSection S)
    (hq : ∀ q, R.S.A.B.IsScPlusSection (Polyfold.pullbackSlice S q)) (h0 : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice S q)) (R.S.A.X.PObj.levelVal 1 (γ q)))
    (p : ∀ q, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (γ q))) (L : ∀ q, Op R (γ q)) (hL : ∀ q (h : q ∈ Icc (0 : Fin 1 → ℝ) 1), Polyfold.SBLocalization.Reads (p q) (L q) ((p q).stabT hft.toIsScFredholmSection (hq q) (h0 q h)))
    {x : R.S.A.X.PObj.Level 1} (hx : γ 0 = x) (hT : R.S.A.X.PObj.levelVal 1 x ∈ T.V) {p₀ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {L₀ : Op R x} {S₀ : ↥p₀.T →L[ℝ] ↥p₀.K} (hL₀ : Polyfold.SBLocalization.Reads p₀ L₀ S₀)
    (hz : ∀ hz : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice S 0)) (R.S.A.X.PObj.levelVal 1 x), p₀.stabT hft.toIsScFredholmSection (hq 0) hz = S₀) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)))
    {π : (Fin 1 → ℝ) → T.chart.φ.model.E 0 →L[ℝ] K} (hπ : ∀ v, Continuous fun q => π q v) (h1 : Surjective L₀) (h2 : Module.finrank ℝ (LinearMap.ker L₀) = Module.finrank ℝ K) (h3 : ∀ α, L₀ α = 0 → π 0 (chartVec T.chart.isChart α.1) = 0 → α = 0) :
    ∀ᶠ q in 𝓝[Icc (0 : Fin 1 → ℝ) 1] 0, Surjective (L q) ∧ Module.finrank ℝ (LinearMap.ker (L q)) = Module.finrank ℝ K ∧ (∀ α, L q α = 0 → π q (chartVec T.chart.isChart α.1) = 0 → α = 0) ∧
      ∀ d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 (γ q))), T.Par d d' → ∀ {m : ℕ} (a₀ : Fin m → R.S.A.X.PObj.tangentFiber x) (a : Fin m → R.S.A.X.PObj.tangentFiber (γ q)), m = Module.finrank ℝ K → (∀ i, L₀ (a₀ i) = 0) → (∀ i, L q (a i) = 0) → LinearIndependent ℝ a₀ → (∀ i, π q (chartVec T.chart.isChart (a i).1) = π 0 (chartVec T.chart.isChart (a₀ i).1)) →
        decoFrameSign (limDeco ha hX hF hft hsec hn hb) (γ q) (T.move (hγT q)) d' (L q) a = decoFrameSign (limDeco ha hX hF hft hsec hn hb) x (T.move hT) d L₀ a₀ := by
  subst hx
  have hlaw := isLawful_limDeco (centreContinuous_all ha hX hF hft hsec hn hb)
  have hm : (0 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz' := hz (h0 0 hm)
  subst hz'
  have e0 : L 0 = L₀ := ((hL 0 hm).stabT_change (p' := p₀) hft.toIsScFredholmSection (hq 0) (h0 0 hm)).op_unique hL₀
  subst e0
  obtain ⟨d₁, k1, k2⟩ := T.exists_par_family d fun q => R.S.A.X.PObj.levelVal 1 (γ q)
  have hC := centreContinuous_all ha hX hF hft hsec hn hb
  have main := decoFrameSign_eventually_eq hX (admitsBumpFunctions_obj R) hft hsec (fun T _ _ hy hy' hs hs' _ _ h _ hγ hγT h₀ h₁ => transport_limDeco hC (admitsBumpFunctions_obj R) T hy hy' hs hs' h hγ hγT h₀ h₁) T γ hγ hγT hs S hS hq h0 p L hL d₁ (k2 0) hπ h1 h2 h3
  refine main.mono fun q h => ⟨h.1, h.2.1, h.2.2.1, fun d' hd' m a₀ a z1 z2 z3 z4 z5 => ?_⟩
  have a1 := hlaw.decoFrameSign_eqv (hs q) (T := T.move (hγT q)) (ChartTriv.par_congr hd' (k1 q) (Deco.Eqv.refl d)) (L q) a
  have a2 := hlaw.decoFrameSign_eqv (hs 0) (T := T.move (hγT 0)) (ChartTriv.par_congr (ChartTriv.par_refl d) (k1 0) (Deco.Eqv.refl d)) (L 0) a₀
  exact a1.symm.trans ((h.2.2.2 a₀ a z1 z2 z3 z4 z5).trans a2)

end Sign

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["decoFrameSign_eventually_eq", "decoFrameSign_limDeco_near"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
