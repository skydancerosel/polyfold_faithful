import SFT.Invariance.UnionSignStep
import SFT.Invariance.UnionKernel
import SFT.Invariance.BlockSignPath
import SFT.Invariance.DecoOrientationLaws

/-!
# Operators, decorations and signs near an object with nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Sections 1.8 and 1.9.

A path in the germ of the variations at `x` opens the nodes of the building over `x`. This file contains what is used to carry the sign formula from the objects `g(u(t))`, `t > 0`, to `x`.

* `exists_op_reads`: every operator in a chart is the expression of an operator `T_xX → W_x`.
* **`ChartTriv.exists_frequent`**: a building has finitely many decorations up to positive factors, so that decorations and automorphisms over a family of objects which approach the centre are the same for infinitely many objects, in the chart.
* `ChartData.OpenPath.exists_stop`: a path of variations with values in a smaller neighbourhood of `0`, which is the same for small `t`.
* **`blockSignOf_limDeco_near`**: the sign near the start of a path.
* `UnionSetup.OpsAt`: operators over the objects of the path with the signs of given operators at the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

universe u

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

/-! ## 1. Operators and their expressions in the charts -/

section Op

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} (p : ChartPoint A.B (A.X.PObj.levelVal 1 x))

variable {p} in
/-- An operator is determined by its expression in a chart. -/
theorem _root_.Polyfold.SBLocalization.Reads.op_unique {S : ↥p.T →L[ℝ] ↥p.K} {L L' : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (h : Polyfold.SBLocalization.Reads p L S) (h' : Polyfold.SBLocalization.Reads p L' S) : L = L' :=
  LinearMap.ext fun α => p.c.fiberLin_injective p.mem_source ((h α ⟨_, chartVec_mem_T p (congrArg (A.X.PObj.levelVal 1) α.2)⟩ rfl).symm.trans (h' α ⟨_, chartVec_mem_T p (congrArg (A.X.PObj.levelVal 1) α.2)⟩ rfl))

/-- Every operator in a chart is the expression of an operator. -/
theorem _root_.Polyfold.SBLocalization.exists_op_reads (S : ↥p.T →L[ℝ] ↥p.K) : ∃ L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}, Polyfold.SBLocalization.Reads p L S := by
  choose f hf using fun k => exists_fiberLin_of_mem p k
  have hi := p.c.fiberLin_injective p.mem_source
  let g : ↥p.K →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x} :=
    { toFun := f
      map_add' := fun a b => hi (by rw [map_add, hf, hf, hf]; rfl)
      map_smul' := fun c a => hi (by rw [map_smul, hf, hf]; rfl) }
  let t : A.X.PObj.tangentFiber x →ₗ[ℝ] ↥p.T := LinearMap.codRestrict p.T ((tangentFiberModel p.c.isChart p.mem_source).subtype ∘ₗ (tangentFiberLinearEquiv p.c.isChart p.mem_source).toLinearMap) fun α => chartVec_mem_T p (congrArg (A.X.PObj.levelVal 1) α.2)
  refine ⟨g ∘ₗ (S : ↥p.T →ₗ[ℝ] ↥p.K) ∘ₗ t, fun α v hv => ?_⟩
  have h1 : t α = v := Subtype.ext hv.symm
  have h2 := hf (S v)
  subst h1
  exact h2.symm

end Op

/-! ## 2. Decorations -/

section Deco

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

/-- **Decorations and automorphisms which occur again and again near the centre.** For a family of objects `z_t`, `z_{k,t}` in the charts `T`, `T_k` with decorations `e_t` over `z_t` and automorphisms `θ_{k,t}` over `z_{k,t}`, and decorations `D'_{k,t}` which belong to given decorations `D_k` over the centres `y_k`, there are a decoration `e₀` over `y` and automorphisms `θ_k` over `y_k` such that for a set of `t` which is not small `e_t` belongs to `e₀` and `D'_{k,t} ∘ θ_{k,t}` to `D_k ∘ θ_k`. A building has only finitely many decorations up to positive factors. -/
theorem ChartTriv.exists_frequent {ι : Type*} {l : Filter ι} [l.NeBot] {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) (y : a.S.A.Obj) {x₁ : Fin 3 → a.S.A.Obj} (Tb : ∀ k, ChartTriv a (x₁ k)) {yb : Fin 3 → a.S.A.Obj} (hyb : ∀ k, ((Tb k).pt (yb k)).1 = (Tb k).i.X.center)
    {z : ι → a.S.A.Obj} {zb : ∀ (_ : ι) (_ : Fin 3), a.S.A.Obj} (e : ∀ t, Deco bp (T.bld (z t))) (θ : ∀ t k, Building.Iso ((Tb k).bld (zb t k)) ((Tb k).bld (zb t k))) (D : ∀ k, Deco bp ((Tb k).bld (yb k))) (D' : ∀ t k, Deco bp ((Tb k).bld (zb t k))) (hD : ∀ t k, (Tb k).Par (D k) (D' t k)) :
    ∃ (e₀ : Deco bp (T.bld y)) (θ₀ : ∀ k, Building.Iso ((Tb k).bld (yb k)) ((Tb k).bld (yb k))), (∃ t, T.Par e₀ (e t)) ∧
      ∃ᶠ t in l, (∀ e' : Deco bp (T.bld (z t)), T.Par e₀ e' → e'.Eqv (e t)) ∧ ∀ k (d' : Deco bp ((Tb k).bld (zb t k))), (Tb k).Par ((D k).map (θ₀ k)) d' → d'.Eqv ((D' t k).map (θ t k)) := by
  choose e₀ he₀ using fun t => T.exists_par y (e t)
  choose θ₀ hθ₀ using fun t k => ChartTriv.exists_aut_par (T := Tb k) (bp := bp) (hyb k) (θ t k)
  have hf := DecoClass.finite (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (T.bld y)
  have hf' := fun k => DecoClass.finite (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt ((Tb k).bld (yb k))
  let c : ι → DecoClass bp (T.bld y) × ∀ k, DecoClass bp ((Tb k).bld (yb k)) := fun t => ((e₀ t).num.cls, fun k => ((D k).map (θ₀ t k)).num.cls)
  obtain ⟨v, hv⟩ : ∃ v, ∃ᶠ t in l, c t = v := by
    by_contra h
    have h1 : ∀ᶠ t in l, ∀ v, c t ≠ v := eventually_all.2 fun v => not_frequently.1 fun h2 => h ⟨v, h2⟩
    exact h1.exists.elim fun t h2 => h2 _ rfl
  obtain ⟨s, hs⟩ := hv.exists
  refine ⟨e₀ s, θ₀ s, ⟨s, (he₀ s).symm⟩, hv.mono fun t ht => ⟨fun e' he' => ?_, fun k d' hd' => ?_⟩⟩
  · have h1 : (e₀ s).num.cls = (e₀ t).num.cls := (congrArg Prod.fst hs).trans (congrArg Prod.fst ht).symm
    exact ChartTriv.par_congr he' (he₀ t).symm (NumDeco.cls_eq_iff.1 h1).eqv
  · have h1 : ((D k).map (θ₀ s k)).num.cls = ((D k).map (θ₀ t k)).num.cls := (congrFun (congrArg Prod.snd hs) k).trans (congrFun (congrArg Prod.snd ht) k).symm
    exact ChartTriv.par_congr hd' (hθ₀ t k _ _ (hD t k)) (NumDeco.cls_eq_iff.1 h1).eqv

end Deco

/-! ## 3. Paths -/

section Path

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ}

/-- A smooth function `β` with `β(t) = t` for `t ≤ 0` and for small `t`, `β(t) > 0` for `t > 0` and `β < ε`. -/
theorem exists_smooth_stop {ε : ℝ} (hε : 0 < ε) : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ᶠ t in 𝓝 (0 : ℝ), β t = t) ∧ (∀ t ≤ 0, β t ≤ 0) ∧ (∀ t, 0 < t → 0 < β t) ∧ ∀ t, β t < ε := by
  let s : ℝ → ℝ := fun t => Real.smoothTransition (2 - 4 * t / ε)
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const ε))
  have h1 : ∀ t, t ≤ ε / 4 → s t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    have : 4 * t / ε ≤ 1 := (div_le_one hε).2 (by linarith)
    linarith)
  have h2 : ∀ t, ε / 2 ≤ t → s t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ 4 * t / ε := (le_div_iff₀ hε).2 (by linarith)
    linarith)
  have h3 : ∀ t, 0 ≤ s t := fun t => Real.smoothTransition.nonneg _
  have h4 : ∀ t, s t ≤ 1 := fun t => Real.smoothTransition.le_one _
  refine ⟨fun t => t * s t + ε / 2 * (1 - s t), (contDiff_id.mul hs).add (contDiff_const.mul (contDiff_const.sub hs)), ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · filter_upwards [eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)] with t ht
    change t * s t + ε / 2 * (1 - s t) = t
    rw [h1 t ht]; ring
  · change t * s t + ε / 2 * (1 - s t) ≤ 0
    rw [h1 t (by linarith)]; linarith
  · change 0 < t * s t + ε / 2 * (1 - s t)
    rcases (h3 t).eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos ht h
      have := mul_nonneg (half_pos hε).le (sub_nonneg.2 (h4 t))
      linarith
  · change t * s t + ε / 2 * (1 - s t) < ε
    rcases le_total t (ε / 2) with h | h
    · nlinarith [h3 t, h4 t]
    · rw [h2 t h]; linarith

/-- The path `t ↦ u(β(t))`. -/
def ChartData.OpenPath.reparam {U U' : Set (X.Var 0)} (γ : X.OpenPath U) {β : ℝ → ℝ} (h1 : ContDiff ℝ ∞ β) (h2 : ∀ t ≤ 0, β t ≤ 0) (h3 : ∀ t, 0 < t → 0 < β t) (h4 : ∀ t, γ.u (β t) ∈ U') : X.OpenPath U' :=
  ⟨fun t => γ.χ (β t), γ.smooth.comp h1, fun t ht => γ.zero _ (h2 t ht), fun t ht => γ.pos _ (h3 t ht), fun _ => γ.dom _, h4⟩

/-- **A path of variations can be stopped**, such that its values lie in a smaller neighbourhood of `0`. For small `t` it is not changed. -/
theorem ChartData.OpenPath.exists_stop {U U' : Set (X.Var 0)} (γ : X.OpenPath U) (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (hU : IsOpen U') (h0 : (0 : X.Var 0) ∈ U') :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ≤ 0, β t ≤ 0) ∧ (∀ t, 0 < t → 0 < β t) ∧ (∀ t, γ.u (β t) ∈ U') ∧ ∀ᶠ t in 𝓝 (0 : ℝ), β t = t := by
  have h1 : ContinuousAt γ.u 0 := by
    have h2 := (γ.isScSmooth_u hs).isSc1.isSc0.continuousOn_base
    have h3 : Continuous fun q : Fin 1 → ℝ => γ.u (q 0) := continuousOn_univ.1 h2
    exact (h3.comp (continuous_pi fun _ : Fin 1 => continuous_id)).continuousAt
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ.u t ∈ U' := h1.eventually_mem (hU.mem_nhds ((γ.u_zero le_rfl).symm ▸ h0))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := exists_smooth_stop hε
  exact ⟨β, b1, b3, b4, fun t => (le_or_gt (β t) 0).elim (fun h => (γ.u_zero h).symm ▸ h0) fun h => h3 (by rw [Real.dist_eq, sub_zero, abs_of_pos h]; exact b5 t), b2⟩

end Path

/-! ## 4. The sign along a path -/

section Sign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {m : ℕ}
variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **The sign near the start of a path**, for all decorations over `γ(q)` which belong to the given one over `γ(0) = x`. -/
theorem blockSignOf_limDeco_near (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ)
    {x₀ : R.S.A.Obj} (T : ChartTriv R x₀) (γ : (Fin 1 → ℝ) → R.S.A.X.PObj.Level 1) (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun q => R.S.A.X.PObj.levelVal 1 (γ q)) (hγT : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ T.V)
    (hs : ∀ q, R.S.A.X.PObj.levelVal 1 (γ q) ∈ R.S.A.X.PObj.smoothSet) (S : (Fin 1 → ℝ) × R.S.A.Obj → pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj)) (hS : (R.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) R.S.A.X.PObj)).IsScPlusSection S)
    (hq : ∀ q, R.S.A.B.IsScPlusSection (Polyfold.pullbackSlice S q)) (h0 : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice S q)) (R.S.A.X.PObj.levelVal 1 (γ q)))
    (p : ∀ q, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (γ q))) (L : ∀ q, Op R (γ q)) (hL : ∀ q (h : q ∈ Icc (0 : Fin 1 → ℝ) 1), Polyfold.SBLocalization.Reads (p q) (L q) ((p q).stabT hft.toIsScFredholmSection (hq q) (h0 q h)))
    {x : R.S.A.X.PObj.Level 1} (hx : γ 0 = x) (hT : R.S.A.X.PObj.levelVal 1 x ∈ T.V) {p₀ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {L₀ : Op R x} {S₀ : ↥p₀.T →L[ℝ] ↥p₀.K} (hL₀ : Polyfold.SBLocalization.Reads p₀ L₀ S₀)
    (hz : ∀ hz : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice S 0)) (R.S.A.X.PObj.levelVal 1 x), p₀.stabT hft.toIsScFredholmSection (hq 0) hz = S₀) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)))
    (h1 : Surjective L₀) (h2 : Module.finrank ℝ (LinearMap.ker L₀) = m) (h3 : dMark R hΦ '' kerCarrier L₀ = univ) :
    ∀ᶠ q in 𝓝[Icc (0 : Fin 1 → ℝ) 1] 0, Surjective (L q) ∧ Module.finrank ℝ (LinearMap.ker (L q)) = m ∧ dMark R hΦ '' kerCarrier (L q) = univ ∧
      ∀ d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 (γ q))), T.Par d d' → blockSignOf hΦ (limDeco ha hX hF hft hsec hn hb) (γ q) (T.move (hγT q)) d' (L q) = blockSignOf hΦ (limDeco ha hX hF hft hsec hn hb) x (T.move hT) d L₀ := by
  subst hx
  have hlaw := isLawful_limDeco (centreContinuous_all ha hX hF hft hsec hn hb)
  have hm : (0 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz' := hz (h0 0 hm)
  subst hz'
  have e0 : L 0 = L₀ := ((hL 0 hm).stabT_change (p' := p₀) hft.toIsScFredholmSection (hq 0) (h0 0 hm)).op_unique hL₀
  subst e0
  obtain ⟨d₁, k1, k2⟩ := T.exists_par_family d fun q => R.S.A.X.PObj.levelVal 1 (γ q)
  have main := blockSignOf_limDeco_eventually_eq ha hX hF hft hsec hn hb hΦ T γ hγ hγT hs S hS hq h0 p L hL d₁ (k2 0) h1 h2 h3
  refine main.mono fun q h => ⟨h.1, h.2.1, h.2.2.1, fun d' hd' => ?_⟩
  have a1 := hlaw.blockSignOf_eqv hΦ (hs q) (T := T.move (hγT q)) (ChartTriv.par_congr hd' (k1 q) (Deco.Eqv.refl d)) (L q)
  have a2 := hlaw.blockSignOf_eqv hΦ (hs 0) (T := T.move (hγT 0)) (ChartTriv.par_congr (ChartTriv.par_refl d) (k1 0) (Deco.Eqv.refl d)) (L 0)
  exact a1.symm.trans (h.2.2.2.trans a2)

end Sign

/-! ## 5. The operators near the centre -/

/-- The derivative at `0` does not depend on the open set. -/
theorem scDeriv_of_subset {V W : ScBanach} {U U' : Set (V 0)} (hU' : IsOpen U') (h : U' ⊆ U) (h0 : (0 : V 0) ∈ U') {g : V 0 → W 0} (hg : IsScSmooth U g) : scDeriv U' g 0 = scDeriv U g 0 :=
  scDeriv_eq_of_eqOn_relOpen (relOpen_univ' hU') (IsScSmooth.of_subset (relOpen_univ' hU').isScDomain h hg).isSc1 hg.isSc1 Subset.rfl h (fun _ _ => rfl) (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0)

section Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {m : ℕ} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-- The point `t` of the line. -/
abbrev ptL (t : ℝ) : Fin 1 → ℝ := fun _ => t

theorem tendsto_ptL : Tendsto ptL (𝓝[>] (0 : ℝ)) (𝓝[Icc (0 : Fin 1 → ℝ) 1] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuous_pi fun _ : Fin 1 => continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h1 h2
  exact ⟨fun _ => le_of_lt h1, fun _ => h2⟩

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **Operators at the object `g(u(t))` and at its parts near given operators `L`, `L_k`**: they are related, they have the properties which are used for the sign, and their signs are those of `L` and of `L_k`, for decorations which belong to `e₀` and `d_k`. -/
def UnionSetup.OpsAt (o : DecoOrientation hF bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U)
    (L : Op R x) (Lb : ∀ k, Op R (F.xb k)) (e₀ : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (d₀ : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) (t : ℝ) : Prop :=
  ∃ (L' : Op R (UnionSetup.pathLvl G γ (ptL t))) (Lb' : ∀ k, Op R (UnionSetup.pathLvlb G γ k (ptL t))),
    (UnionSetup.partShift G (γ.u_mem t) (x' := UnionSetup.pathLvl G γ (ptL t)) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL t)) (fun _ => rfl) ha hF.2.isScSmooth.1 (γ.u_smooth F.smooth_center t)).toVarGerm.Related L' Lb' ∧
    (∃ S ∈ ((UnionSetup.partShift G (γ.u_mem t) (x' := UnionSetup.pathLvl G γ (ptL t)) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL t)) (fun _ => rfl) ha hF.2.isScSmooth.1 (γ.u_smooth F.smooth_center t)).point (UnionSetup.pathPt_mem_smooth G γ (ptL t))).linSet R.F,
      Polyfold.SBLocalization.Reads ((UnionSetup.partShift G (γ.u_mem t) (x' := UnionSetup.pathLvl G γ (ptL t)) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL t)) (fun _ => rfl) ha hF.2.isScSmooth.1 (γ.u_smooth F.smooth_center t)).point (UnionSetup.pathPt_mem_smooth G γ (ptL t))) L' S) ∧
    (∀ k, ∃ S ∈ ((UnionSetup.partShift G (γ.u_mem t) (x' := UnionSetup.pathLvl G γ (ptL t)) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL t)) (fun _ => rfl) ha hF.2.isScSmooth.1 (γ.u_smooth F.smooth_center t)).pointb (fun k => UnionSetup.pathPtb_mem_smooth G γ k (ptL t)) k).linSet R.F,
      Polyfold.SBLocalization.Reads ((UnionSetup.partShift G (γ.u_mem t) (x' := UnionSetup.pathLvl G γ (ptL t)) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL t)) (fun _ => rfl) ha hF.2.isScSmooth.1 (γ.u_smooth F.smooth_center t)).pointb (fun k => UnionSetup.pathPtb_mem_smooth G γ k (ptL t)) k) (Lb' k) S) ∧
    (∀ k, Surjective (Lb' k)) ∧ (∀ k, Module.finrank ℝ (LinearMap.ker (Lb' k)) = m) ∧ (∀ k, dMark R hΦ '' kerCarrier (Lb' k) = univ) ∧
    (∀ e', F.T.Par e₀ e' → blockSignOf hΦ o (UnionSetup.pathLvl G γ (ptL t)) (F.T.move (UnionSetup.pathPt_mem G γ (ptL t))) e' L' = blockSignOf hΦ o x (F.T.move F.T.mem) e₀ L) ∧
    ∀ k d', (F.Tb k).Par (d₀ k) d' → blockSignOf hΦ o (UnionSetup.pathLvlb G γ k (ptL t)) ((F.Tb k).move (UnionSetup.pathPtb_mem G γ k (ptL t))) d' (Lb' k) = blockSignOf hΦ o (F.xb k) ((F.Tb k).move (F.Tb k).mem) (d₀ k) (Lb k)

end Near

end SFT
