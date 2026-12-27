import SFT.Orientation.NormFamily
import SFT.Orientation.PointChoice
import SFT.Building.FilledCoreValue
import SFT.Building.FilledCollarPoint
import SFT.Orientation.CentreRelated

/-!
# The maps along a segment of a chart, as families of coefficients

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

The operators at the points of a segment `z_t` of a chart are compared by multiplications with smooth functions of the maps `ũ_{z_t}`. By `StrongCoeff.continuous_mul` these are continuous in the norm, if the family `Φ(u_{z_t}(y))` and its derivative in `t` are families of coefficients.

* `DiffCoeff`: a family of coefficients which has a derivative in `t` that is one too; `DiffCoeff.comp`, `clm`, `prodMk`, `add`, `of_isCoeff`, `smul_const`.
* `isCoeff_sev`: a section which is in all levels is a coefficient.
* `IsStdFam.diffCoeff`: the families with asymptotic loops, along a smooth path of the parameters.
* **`CentreSetup.diffCoeff_seg`**: the maps `Φ(u_{z_t}(y))` along a segment of smooth points.
* **`CentreSetup.eventually_uAt`**: near the centre these are the maps of the buildings of the points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open NodedSurface EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-! ## 1. Families with a derivative in the parameter -/

variable (W φ) in
/-- **A family of coefficients with a derivative in `t`** that is a family of coefficients. -/
def DiffCoeff (c : ℝ → X.S → V) : Prop :=
  StrongCoeff W φ c ∧ ∃ c' : ℝ → X.S → V, StrongCoeff W φ c' ∧ ∀ t, ∀ y ∉ W.pts, HasDerivAt (fun t => c t y) (c' t y) t

namespace DiffCoeff

variable {c d : ℝ → X.S → V} (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x)
include hφ

/-- Smooth functions of such families. -/
theorem comp [ProperSpace V] [ProperSpace V'] [FiniteDimensional ℝ V] (h : DiffCoeff W φ c) {g : V → V'} (hg : ContDiff ℝ ∞ g) : DiffCoeff W φ fun t y => g (c t y) := by
  obtain ⟨h1, c', h2, h3⟩ := h
  refine ⟨h1.comp hφ hg, fun t y => fderiv ℝ g (c t y) (c' t y), ?_, fun t y hy => ?_⟩
  · exact (h1.prodMk hφ h2).comp hφ (g := fun q : V × V => fderiv ℝ g q.1 q.2) (((hg.fderiv_right (m := ∞) le_rfl).comp contDiff_fst).clm_apply contDiff_snd)
  · exact ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (h3 t y hy)

theorem clm (h : DiffCoeff W φ c) (L : V →L[ℝ] V') : DiffCoeff W φ fun t y => L (c t y) := by
  obtain ⟨h1, c', h2, h3⟩ := h
  exact ⟨h1.clm hφ L, fun t y => L (c' t y), h2.clm hφ L, fun t y hy => L.hasFDerivAt.comp_hasDerivAt t (h3 t y hy)⟩

theorem prodMk {d : ℝ → X.S → V'} (h : DiffCoeff W φ c) (h' : DiffCoeff W φ d) : DiffCoeff W φ fun t y => (c t y, d t y) := by
  obtain ⟨h1, c', h2, h3⟩ := h
  obtain ⟨k1, d', k2, k3⟩ := h'
  exact ⟨h1.prodMk hφ k1, fun t y => (c' t y, d' t y), h2.prodMk hφ k2, fun t y hy => (h3 t y hy).prodMk (k3 t y hy)⟩

theorem add (h : DiffCoeff W φ c) (h' : DiffCoeff W φ d) : DiffCoeff W φ fun t y => c t y + d t y := by
  obtain ⟨h1, c', h2, h3⟩ := h
  obtain ⟨k1, d', k2, k3⟩ := h'
  exact ⟨h1.add hφ k1, fun t y => c' t y + d' t y, h2.add hφ k2, fun t y hy => (h3 t y hy).add (k3 t y hy)⟩

/-- Coefficients which do not depend on `t`. -/
theorem of_isCoeff {a : X.S → V} (h : W.IsCoeff a) : DiffCoeff W φ fun _ => a :=
  ⟨.of_isCoeff hφ h, fun _ _ => 0, .zero, fun _ _ _ => hasDerivAt_const _ _⟩

/-- Functions of `t` alone. -/
theorem of_param {f : ℝ → V} (hf : ContDiff ℝ ∞ f) : DiffCoeff W φ fun t _ => f t := by
  have key : ∀ {f : ℝ → V}, ContDiff ℝ ∞ f → StrongCoeff W φ fun t _ => f t := fun {f} hf =>
    .of_endBdd (fun t y _ => hf.contMDiff.contMDiffAt.comp (t, y) contMDiffAt_fst) fun t₀ _ _ => .of_param hf.continuous.continuousAt
  exact ⟨key hf, fun t _ => deriv f t, key ((contDiff_infty_iff_deriv.1 hf).2), fun t _ _ => (hf.differentiable (by simp) t).hasDerivAt⟩

/-- `f(t) a(y)`. -/
theorem smul_const [FiniteDimensional ℝ V] {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : X.S → V} (h : W.IsCoeff a) : DiffCoeff W φ fun t y => f t • a y :=
  ((of_param hφ hf).prodMk hφ (of_isCoeff hφ h)).comp hφ (g := fun q : ℝ × V => q.1 • q.2) (contDiff_fst.smul contDiff_snd)

end DiffCoeff

/-! ## 2. The derivative in the parameter -/

/-- The derivative in `t` of a map which is smooth in `(t, y)` is smooth in `(t, y)`. -/
theorem contMDiffAt_deriv_param {c : ℝ → X.S → V} {t : ℝ} {y : X.S} (h : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ (fun q : ℝ × X.S => c q.1 q.2) (t, y)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ (fun q : ℝ × X.S => deriv (fun s => c s q.2) q.1) (t, y) := by
  have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ (uncurry fun (q : ℝ × X.S) (s : ℝ) => c s q.2) ((t, y), t) :=
    ContMDiffAt.comp (g := fun q : ℝ × X.S => c q.1 q.2) (f := fun z : (ℝ × X.S) × ℝ => (z.2, z.1.2)) ((t, y), t) h (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have h2 := ContMDiffAt.mfderiv (f := fun (q : ℝ × X.S) (s : ℝ) => c s q.2) (g := fun q : ℝ × X.S => q.1) (x₀ := (t, y)) (m := ∞) h1 contMDiffAt_fst le_rfl
  simp only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] at h2
  exact ((ContinuousLinearMap.apply ℝ V (1 : ℝ)).contDiff.contMDiff.contMDiffAt.comp (t, y) h2).congr_of_eventuallyEq (Eventually.of_forall fun q => rfl)

/-- **The criterion**: `c` is smooth off the points, and near every point it and its derivative in `t` have bounded derivatives. -/
theorem DiffCoeff.of_endBdd {c : ℝ → X.S → V} (h : ∀ t, ∀ y ∉ W.pts, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ (fun q : ℝ × X.S => c q.1 q.2) (t, y))
    (h' : ∀ t₀, ∀ x ∈ W.pts, EndBdd t₀ (fun t p => c t (X.polar (φ x) p)) ∧ EndBdd t₀ fun t p => deriv (fun s => c s (X.polar (φ x) p)) t) : DiffCoeff W φ c := by
  refine ⟨.of_endBdd h fun t₀ x hx => (h' t₀ x hx).1, fun t y => deriv (fun s => c s y) t, .of_endBdd (fun t y hy => contMDiffAt_deriv_param (h t y hy)) fun t₀ x hx => (h' t₀ x hx).2, fun t y hy => ?_⟩
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun s => c s y) t := ContMDiffAt.comp (g := fun q : ℝ × X.S => c q.1 q.2) (f := fun s : ℝ => (s, y)) t (h t y hy) (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)).hasDerivAt

/-! ## 3. Smooth sections -/

/-- **A section which is in all levels is a coefficient**, if every point of `W` is a puncture. -/
theorem isCoeff_sev [FiniteDimensional ℝ V] {B : W.EndBundle V} (hB : B.IsMatched) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {v : (EndBundle.sec hB ℓ hℓ) 0} (hv : v ∈ (EndBundle.sec hB ℓ hℓ).smooth) (hD : W.pts ⊆ W.Γ) : W.IsCoeff fun y => EndBundle.sev hB hℓ 0 y v := by
  choose x hx using fun m => (EndBundle.sec hB ℓ hℓ).mem_smooth_iff.1 hv m
  have hx0 : x 0 = v := (EndBundle.sec hB ℓ hℓ).toBase_injective 0 (by rw [hx 0]; rfl)
  have hx' : ∀ m, (EndBundle.sec hB ℓ hℓ).toBase m (x m) = x 0 := fun m => (hx m).trans hx0.symm
  have e : ∀ m, (fun z => EndBundle.sev hB hℓ m z (x m)) = fun z => EndBundle.sev hB hℓ 0 z v := fun m => funext fun z => by rw [← hx m]; exact (EndBundle.sev_base (hB := hB) (hℓ := hℓ) _ z).symm
  have hs : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (fun z => EndBundle.sev hB hℓ 0 z v) y := fun y hy => by
    have := contMDiffAt_sev_all hx' 0 hy
    rwa [e] at this
  refine EndSystem.isCoeff_iff_exists.2 ⟨hs, fun z hz => ?_⟩
  have hm : ∀ m, (fun z => EndBundle.sev hB hℓ 0 z v) ∈ W.maps V ℓ hℓ m := fun m => by rw [← e m]; exact (EndBundle.sev_mem hB (x m)).1
  obtain ⟨φ, h1, -⟩ := (EndSystem.mem_maps.1 (hm 0)).2.2.2.1 z hz
  have h0 : EndBundle.sev hB hℓ 0 z v = 0 := (hm 0).2.1 z (hD hz)
  obtain ⟨s₁, h2⟩ := h1.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) z)
  refine ⟨φ, h1, bddEnd_of_classes (s₁ := s₁) (d := W.w 0 z) (fun p hp => ?_) (fun s t _ => by simp only [X.polar_add_one]) fun k => ?_⟩
  · obtain ⟨h3, h4⟩ := h2 p hp
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun z => EndBundle.sev hB hℓ 0 z v) (f := fun p => X.polar φ p) p (hs _ h4) (ContMDiffAt.comp (g := φ.symm) (f := fun q : ℝ × ℝ => expPolar q) p (h1.smooth_symm _ h3) GWMemoir.contDiff_expPolar.contMDiff.contMDiffAt))
  · obtain ⟨φ', h5, h6⟩ := (EndSystem.mem_maps.1 (hm k)).2.2.2.1 z hz
    have h7 := NodedSurface.endClass_change (f := fun z => EndBundle.sev hB hℓ 0 z v) h5 h1 h6
    rw [h0] at h7
    have h8 : P1WiEnd (ℓ + k) (W.w k z) fun p => EndBundle.sev hB hℓ 0 (X.polar φ p) v := by simpa only [EndClass, sub_zero] using h7
    exact (endClass_weight (W.w_nonneg 0 z) ((W.mono z).monotone (Nat.zero_le k)) h8).mono (Nat.le_add_left k ℓ)

end SFT.Orientation

/-! ## 4. The families with asymptotic loops -/

namespace SFT

open EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building Polyfold.SBLocalization

section Std

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} (hB : B.IsBuilding 3 (δ.δ 0).δ)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype (FreePunct B)]

include hB in
/-- **The families with asymptotic loops, along a smooth path of the parameters.** -/
theorem _root_.SFT.Filler.IsStdFam.diffCoeff {A : NPar B → (NodedSurface.sigma Y).S → V} {r : PEnd B → NPar B × ℝ → V} (hA : IsStdFam 𝔅 A r) (hn : (NodedSurface.sigma Y).nodalPts = ∅) {m : ℝ → NPar B} (hm : ContDiff ℝ ∞ m) :
    DiffCoeff (endSystem δ hB) 𝔅.chart fun t y => A (m t) y := by
  have hpt : ∀ x ∈ (endSystem δ hB).pts, x ∈ B.punct := fun x hx => ((mem_pts_iff hB).1 hx).resolve_right (by rw [hn]; exact notMem_empty _)
  refine .of_endBdd (fun t y hy => ?_) fun t₀ x hx => ?_
  · exact ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => A q.1 q.2) (f := fun q : ℝ × (NodedSurface.sigma Y).S => (m q.1, q.2)) (t, y) (hA.smooth _ fun h => hy ((mem_pts_iff hB).2 (Or.inl h)))
      ((hm.contMDiff.contMDiffAt.comp (t, y) contMDiffAt_fst).prodMk contMDiffAt_snd)
  · obtain ⟨e, rfl⟩ := PEnd.exists_pt (hpt x hx)
    have h1 : ∀ t (p : ℝ × ℝ), 1 ≤ p.1 → A (m t) ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) = r e (m t, p.2) := fun t p hp => by
      rw [hA.polar _ e p (zero_le_one.trans hp), Real.smoothTransition.one_of_one_le hp, one_smul]
    -- paths of parameters have values in a compact set
    have hK : ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {f : ℝ → U}, Continuous f → ∃ K : Set U, IsCompact K ∧ ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, 0 ≤ p.1 → f t ∈ K := fun {U} _ _ _ {f} hf =>
      ⟨closedBall (f t₀) 1, isCompact_closedBall _ _, (hf.continuousAt.eventually (closedBall_mem_nhds _ one_pos)).mono fun t ht _ _ => ht⟩
    obtain ⟨K, k1, k2⟩ := hK hm.continuous
    refine ⟨(EndBdd.map_per (hA.loop e) (hA.per e) (EndBdd.of_param hm.continuous.continuousAt) k1 k2).congr (s₁ := 1) (Eventually.of_forall fun t p hp => (h1 t p hp).symm), ?_⟩
    have hm' : ContDiff ℝ ∞ (deriv m) := (contDiff_infty_iff_deriv.1 hm).2
    obtain ⟨K', k1', k2'⟩ := hK (hm.continuous.prodMk hm'.continuous)
    let G : (NPar B × NPar B) × ℝ → V := fun q => fderiv ℝ (r e) (q.1.1, q.2) (q.1.2, 0)
    have hG : ContDiff ℝ ∞ G := (((hA.loop e).fderiv_right (m := ∞) le_rfl).comp (contDiff_fst.fst.prodMk contDiff_snd)).clm_apply (contDiff_fst.snd.prodMk contDiff_const)
    have hd : ∀ (q q' : NPar B) (τ : ℝ), HasFDerivAt (fun q => r e (q, τ)) ((fderiv ℝ (r e) (q, τ)).comp (ContinuousLinearMap.inl ℝ (NPar B) ℝ)) q := fun q _ τ =>
      (((hA.loop e).differentiable (by simp)) (q, τ)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q τ)
    have hGp : ∀ q τ, G (q, τ + 1) = G (q, τ) := fun q τ => by
      have h2 := (hd q.1 q.1 (τ + 1)).fderiv
      rw [show (fun z => r e (z, τ + 1)) = fun z => r e (z, τ) from funext fun z => hA.per e z τ, (hd q.1 q.1 τ).fderiv] at h2
      exact (congrArg (fun L : NPar B →L[ℝ] V => L q.2) h2).symm
    refine (EndBdd.map_per hG hGp (EndBdd.of_param (hm.continuous.prodMk hm'.continuous).continuousAt) k1' k2').congr (s₁ := 1) (Eventually.of_forall fun t p hp => ?_)
    have h3 : (fun s => A (m s) ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p)) = fun s => r e (m s, p.2) := funext fun s => h1 s p hp
    rw [h3]
    exact ((hd (m t) (m t) p.2).comp_hasDerivAt t ((hm.differentiable (by simp)) t).hasDerivAt).deriv.symm

end Std

/-! ## 5. The maps along a segment -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- **The segment** from `z₀` to `z₁`, run through by all `t ∈ ℝ`. -/
def seg (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) (t : ℝ) : (KSrc S.T.i.X S.𝒜 S.h) 0 := z₀ + Real.smoothTransition t • (z₁ - z₀)

theorem kfix_eq (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : kfix S.C p = p := by
  have := isEmpty_pr S.top_eq
  have h1 : (fun j => pjE S.C p.1.1 p.1.2.1 j (S.C.T.rd j (kerIncl S.T.i.X S.𝒜 S.h 0 p.1.2.2))) = fun j => S.C.T.rd j (kerIncl S.T.i.X S.𝒜 S.h 0 p.1.2.2) := funext fun j => isEmptyElim j
  rw [kfix, h1, S.C.T.md_self]
  exact projK_inclK p

/-- The section of a point of the chart: `(n, h)` with `h` in the kernel of the conditions. -/
def ξL : (KSrc S.T.i.X S.𝒜 S.h) 0 →ₗ[ℝ] (SecSp S.𝒜 S.h) 0 where
  toFun p := kerIncl S.T.i.X S.𝒜 S.h 0 p.1.2.2
  map_add' p q := map_add (kerIncl S.T.i.X S.𝒜 S.h 0) p.1.2.2 q.1.2.2
  map_smul' r p := map_smul (kerIncl S.T.i.X S.𝒜 S.h 0) r p.1.2.2

theorem ξL_seg (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) (t : ℝ) : S.ξL (S.seg z₀ z₁ t) = S.ξL z₀ + Real.smoothTransition t • S.ξL (z₁ - z₀) := by
  rw [seg, map_add, map_smul]

theorem sect_smooth {p : (KSrc S.T.i.X S.𝒜 S.h) 0} (hp : p ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) : SecSp.sect (S.ξL p) ∈ (sec (isMatched_mapBundle S.𝒜 S.h) 3 (Nat.le_succ 2)).smooth := by
  refine (sec (isMatched_mapBundle S.𝒜 S.h) 3 (Nat.le_succ 2)).mem_smooth_iff.2 fun m => ?_
  obtain ⟨q, rfl⟩ := (KSrc S.T.i.X S.𝒜 S.h).mem_smooth_iff.1 hp m
  have e0 : ((KSrc S.T.i.X S.𝒜 S.h).toBase m q).1.2.2 = (kerSp S.T.i.X S.𝒜 S.h).toBase m q.1.2.2 := by
    rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase]
  have e1 : S.ξL ((KSrc S.T.i.X S.𝒜 S.h).toBase m q) = (SecSp S.𝒜 S.h).toBase m (kerIncl S.T.i.X S.𝒜 S.h m q.1.2.2) := by
    rw [ScOperator.toBase_comm, ← e0]; rfl
  refine ⟨(kerIncl S.T.i.X S.𝒜 S.h m q.1.2.2 : NPar S.T.i.X.B × secM S.𝒜 S.h m).2, ?_⟩
  rw [e1]
  exact (congrArg Prod.snd (ScBanach.prod_toBase (ScBanach.const (NPar S.T.i.X.B)) (sec (isMatched_mapBundle S.𝒜 S.h) 3 (Nat.le_succ 2)) m _)).symm

theorem pts_sub : (endSystem δ S.T.i.X.hB).pts ⊆ (endSystem δ S.T.i.X.hB).Γ := fun x hx => by
  have := S.node; have := S.iface
  exact ((mem_pts_iff S.T.i.X.hB).1 hx).resolve_right (by rw [S.T.i.X.nodalPts_eq_empty]; exact notMem_empty _)

/-- The values of the section of a smooth point are coefficients. -/
theorem isCoeff_val {p : (KSrc S.T.i.X S.𝒜 S.h) 0} (hp : p ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) : (endSystem δ S.T.i.X.hB).IsCoeff fun y => SecSp.val (S.ξL p) y :=
  isCoeff_sev (isMatched_mapBundle S.𝒜 S.h) (Nat.le_succ 2) (S.sect_smooth hp) S.pts_sub

/-- The map of a point of the chart, by the field, the section and the smooth map `F`. -/
theorem coreW_snd (p : (KSrc S.T.i.X S.𝒜 S.h) 0) (y : S.T.i.X.Srf.S) : (coreW S.C p y).2 =
    S.C.S.F.e (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), S.C.D.lam S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y)) (S.C.D.D (SecSp.par (S.ξL p)) y) + (SecSp.val (S.ξL p) y).2) := by
  rw [coreW, S.kfix_eq]; rfl

/-- **The maps along a segment of smooth points**, as a family of coefficients with a derivative in `t`. -/
theorem diffCoeff_seg {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0} (h₀ : z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) (h₁ : z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) :
    DiffCoeff (endSystem δ S.T.i.X.hB) S.T.i.X.𝓕.𝔅.chart fun t y => (coreW S.C (S.seg z₀ z₁ t) y).2 := by
  classical
  have := S.node; have := S.iface
  have hφ : ∀ x ∈ (endSystem δ S.T.i.X.hB).pts, S.T.i.X.Srf.IsHolChart (S.T.i.X.𝓕.𝔅.chart x) x := fun x hx => (S.T.i.X.𝓕.𝔅.isDisk S.T.i.X.hB hx).hol
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have c₁ := DiffCoeff.of_isCoeff hφ (S.h.coeff S.𝒜 contDiff_id)
  have c₂ : DiffCoeff (endSystem δ S.T.i.X.hB) S.T.i.X.𝓕.𝔅.chart fun _ => S.C.S.χ := .of_isCoeff hφ (.of_smooth S.C.S.smooth_χ)
  have c₃ := S.C.D.std_D.diffCoeff S.T.i.X.hB S.T.i.X.nodalPts_eq_empty (m := fun t => SecSp.par (S.ξL z₀) + Real.smoothTransition t • SecSp.par (S.ξL (z₁ - z₀))) (contDiff_const.add (hτ.smul contDiff_const))
  have c₄ := (DiffCoeff.of_isCoeff hφ (S.isCoeff_val h₀)).add hφ (DiffCoeff.smul_const hφ hτ (S.isCoeff_val (Submodule.sub_mem _ h₁ h₀)))
  have hg : ContDiff ℝ ∞ fun q : ((_ → ℝ) × (Fin S.T.i.X.N → ℝ)) × ((PEnd S.T.i.X.B → _) × (ℝ × (Fin S.T.i.X.N → ℝ))) => S.C.S.F.e (q.1.1, q.1.2, S.C.D.lam S.𝒜 q.1.2 q.2.1 + q.2.2.2) :=
    S.C.S.F.smooth.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk (((S.C.D.contDiff_lam S.𝒜).comp (contDiff_fst.snd.prodMk contDiff_snd.fst)).add contDiff_snd.snd.snd)))
  have c := ((c₂.prodMk hφ c₁).prodMk hφ (c₃.prodMk hφ c₄)).comp hφ hg
  have e : (fun t y => (coreW S.C (S.seg z₀ z₁ t) y).2) = fun (t : ℝ) (y : S.T.i.X.Srf.S) => S.C.S.F.e (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), S.C.D.lam S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y)) (S.C.D.D (SecSp.par (S.ξL z₀) + Real.smoothTransition t • SecSp.par (S.ξL (z₁ - z₀))) y) + (SecSp.val (S.ξL z₀) y + Real.smoothTransition t • SecSp.val (S.ξL (z₁ - z₀)) y).2) := by
    funext t y
    have e1 : SecSp.par (S.ξL (S.seg z₀ z₁ t)) = SecSp.par (S.ξL z₀) + Real.smoothTransition t • SecSp.par (S.ξL (z₁ - z₀)) := by rw [S.ξL_seg]; rfl
    have e2 : SecSp.val (S.ξL (S.seg z₀ z₁ t)) y = SecSp.val (S.ξL z₀) y + Real.smoothTransition t • SecSp.val (S.ξL (z₁ - z₀)) y := by
      rw [S.ξL_seg]; exact (map_add (SecSp.valL S.𝒜 S.h y) _ _).trans (congrArg _ (map_smul (SecSp.valL S.𝒜 S.h y) _ _))
    rw [S.coreW_snd, e1, e2]
  rw [e]
  exact c

/-! ## 6. The map of a point near the centre -/

/-- **Near the centre the map of the building of `p` is `coreW`**, up to a constant in `ℝ` on every floor. -/
theorem eventually_uAt : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ hp : S.pt p ∈ S.T.i.X.O, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, emC S.T.i.X.L (uAt hp y) = (coreW S.C p y).2 := by
  have := S.node; have := S.iface; have := S.top
  have hN : S.T.i.X.Srf.nodalPts = ∅ := S.T.i.X.nodalPts_eq_empty
  have hq : kquad S.T.i.X S.𝒜 S.h = univ := eq_univ_of_forall fun p m => isEmptyElim m
  have h1 := eventually_kfix S.Fc one_pos one_pos (N := univ) univ_mem
  rw [hq, nhdsWithin_univ] at h1
  filter_upwards [h1] with p ⟨a1, a2, _, a3⟩ hp y hy
  rw [S.kfix_eq] at a1 a2 a3
  have hl : IsLow S.T.i.X (S.C.fwd (inclK p)) y := fun i => absurd i.2 fun h => by
    obtain ⟨z, hz⟩ : ∃ z, z ∈ i.1 := ⟨i.1.out.1, Sym2.out_fst_mem i.1⟩
    exact notMem_empty z (hN ▸ ⟨i.1, h, hz⟩)
  have h2 := glW_core (C := S.C) a1.1 a3 hy hl
  have h3 : emC S.T.i.X.L (uAt hp y) = wC S.T.i.X (S.pt p) y := congrArg (crdN S.T.i.X.N) (emb_glueQ (S.T.i.X.𝓕.agrees_parO (S.pt p)) (wAt_mem hp y hy (mid_subset_kept S.T.i.X.𝓕.𝔅 S.T.i.X.hB (mem_hatDom hp) (hl.mid hy))))
  rw [h3, coreW, S.kfix_eq]
  exact congrArg Prod.snd h2

end CentreSetup

end SFT
