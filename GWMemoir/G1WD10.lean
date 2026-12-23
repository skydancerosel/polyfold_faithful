import GWMemoir.G1WD9
import GWMemoir.G1WF3
import GWMemoir.G1WF4

/-!
# `P(4,6)` with a parameter: the complex orientation for `M = T²`

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 15.4.1
(pp. 701–702) and Theorem 16.6.6 (p. 739).

`T² = ℝ²/ℤ²` has the orientation of a basis `b` of `ℝ²` (`g1wOrT2 b`), and `o` is the complex
orientation of `f = (0, w)` over `G1wObj × T²`.

## What is formalized (namespace `GWMemoir`)

* `kerPos_iff_ray`: the positive frames of `G1WF4` read through one operator in one chart.
* `chartVec_g1wSheet`: the tangent vectors `(0, v)` of the sheet `{(1, z = 1, w = 0)} × T²` in the
  charts of `G1WD3`.
* **`g1wFrPos_iff_det`**: the orientation of the sheet for an arbitrary oriented `M`.
* **`g1wFrPos_iff`**: for a smooth `σ` with `σ(1) = 0` and `A = D((z, w) ↦ (-σ(z), w))`,
  `det A ≠ 0`, a frame `(u₁, u₂)` of `T_m T²` is positive for the orientation of
  `ker (f - (σ, 0))' = 0 × T_m T²` induced by `o` iff `det A · det_b(u₁, u₂) > 0`.  At the branches
  `det A < 0`: **the sheet has minus the orientation of `T²`** (`not_g1wFrPos_of_neg`).
* `g1wStdON`: the orthonormal basis `(∂_x, ∂_y)`.
* `g1wOrRep_exists_zero`, `g1wOrRep_exists`, `g1wOrRepPt_exists`, `g1wOrRepT2_exists`:
  admissible canonically oriented perturbations exist.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient
  Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
  Polyfold.Examples.Classical Polyfold.EpGroupoid

local notation "Λ₁" => stdLattice 1

/-! ### Frames and the standard ray -/

section Ray

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] {n : ℕ}

/-- The ray of the wedge of the frame `Φ(u₁), …, Φ(uₙ)` is the image of the standard orientation
of `ℝⁿ` iff `det(u₁, …, uₙ) > 0`, and the opposite ray iff `det(u₁, …, uₙ) < 0`. -/
theorem g1wd_ray_frame (Φ : (Fin n → ℝ) ≃ₗ[ℝ] N) (u : Fin n → (Fin n → ℝ)) {v : Fin n → N}
    (hv : v = Φ ∘ u) (hk : n = finrank ℝ N) :
    ((∃ hne : wedge v hk ≠ 0,
        Module.Ray.map (maxPowEquiv Φ) (g1wdStd n) = rayOfNeZero ℝ _ hne) ↔
      0 < (Pi.basisFun ℝ (Fin n)).det u) ∧
    ((∃ hne : wedge v hk ≠ 0,
        -Module.Ray.map (maxPowEquiv Φ) (g1wdStd n) = rayOfNeZero ℝ _ hne) ↔
      (Pi.basisFun ℝ (Fin n)).det u < 0) := by
  subst hv
  have hk' : n = finrank ℝ (Fin n → ℝ) := by simp
  set d := (Pi.basisFun ℝ (Fin n)).det u with hd
  set w := maxPowEquiv Φ (wedge (Pi.basisFun ℝ (Fin n)) hk') with hw
  have hw0 : w ≠ 0 := fun h => wedge_basis_ne_zero' (Pi.basisFun ℝ (Fin n)) hk'
    ((maxPowEquiv Φ).map_eq_zero_iff.1 h)
  have e : wedge (Φ ∘ u) hk = d • w := by
    rw [hw, ← map_smul, ← wedge_eq_det_smul' (Pi.basisFun ℝ (Fin n)) u hk', maxPowEquiv_wedge]
  have hθ : Module.Ray.map (maxPowEquiv Φ) (g1wdStd n) = rayOfNeZero ℝ w hw0 := by
    unfold g1wdStd
    rw [Module.Ray.map_apply]
  rw [hθ]
  constructor
  · constructor
    · rintro ⟨hne, h⟩
      have h1 := (ray_eq_iff hw0 hne).1 h
      rw [e] at h1
      have hd0 : d ≠ 0 := fun h0 => hne (by rw [e, h0, zero_smul])
      exact (sameRay_smul_right_iff_of_ne hw0 hd0).1 h1
    · intro h
      have hne : wedge (Φ ∘ u) hk ≠ 0 := by rw [e]; exact smul_ne_zero h.ne' hw0
      refine ⟨hne, (ray_eq_iff hw0 hne).2 ?_⟩
      rw [e]
      exact (sameRay_smul_right_iff_of_ne hw0 h.ne').2 h
  · rw [neg_rayOfNeZero]
    constructor
    · rintro ⟨hne, h⟩
      have h1 := (ray_eq_iff (neg_ne_zero.2 hw0) hne).1 h
      rw [e] at h1
      have hd0 : d ≠ 0 := fun h0 => hne (by rw [e, h0, zero_smul])
      exact (sameRay_neg_smul_right_iff_of_ne hw0 hd0).1 h1
    · intro h
      have hne : wedge (Φ ∘ u) hk ≠ 0 := by rw [e]; exact smul_ne_zero h.ne hw0
      refine ⟨hne, (ray_eq_iff (neg_ne_zero.2 hw0) hne).2 ?_⟩
      rw [e]
      exact (sameRay_neg_smul_right_iff_of_ne hw0 h.ne).2 h

end Ray

/-! ### Positive frames read through one operator -/

section Gen

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {y : A.Obj}

/-- **`KerPos` read in a chart `c`**: with the operator `L₀ = (f + S)'(y)`, `f + S = f - s`, onto
with kernel `N`, `dim N = n`, and `N` the chart image of `L ⊆ T_yX`, the frame `v` of `L` is
positive iff its wedge in the chart spans the orientation of `N` induced by `o`. -/
theorem kerPos_iff_ray (hf : A.B.IsScFredholmSection f) (hys : y ∈ A.X.PObj.smoothSet)
    (o : Orx f hf y hys) (hsec : A.B.HasScPlusSectionsThrough) {s : A.Obj → A.W}
    (hs : IsScPlusSectionOn A s univ) (hfs : f y = s y) {S : A.Obj → A.W}
    (hS : A.B.IsScPlusSection S) (hx : IsZeroAt A.P (sectionAdd A.P f S) y)
    (hSs : ∀ x', sectionAdd A.P f S x' = subSec f s univ x') {L : Set A.X.PObj.TangentSpace}
    (hL : ∀ α ∈ L, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y) {n : ℕ}
    (v : Fin n → A.X.PObj.TangentSpace) (hvL : ∀ i, v i ∈ L)
    (c : StrongBundleChart A.X.PObj A.P) (hc : A.B.IsChart c) (hyc : y ∈ c.φ.source)
    {N : Submodule ℝ (c.φ.model.E 0)} (hker : chartVec c.isChart '' L = (N : Set (c.φ.model.E 0)))
    (hLm : (chartPtOf c hc hyc hys).stabT hf hS hx ∈ (chartPtOf c hc hyc hys).linSet f)
    (hLs : Surjective ((chartPtOf c hc hyc hys).stabT hf hS hx))
    (hN : (LinearMap.ker ((chartPtOf c hc hyc hys).stabT hf hS hx :
      ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] ↥(chartPtOf c hc hyc hys).K)).map
        ((chartPtOf c hc hyc hys).T.subtypeL :
          ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] (chartPtOf c hc hyc hys).c.φ.model.E 0) = N)
    (hn : n = finrank ℝ ↥N) (hmem : ∀ i, chartVec c.isChart (v i) ∈ N) :
    KerPos hf hys o hsec hs hfs L v ↔
      ∃ hne : wedge (fun i => (⟨chartVec c.isChart (v i), hmem i⟩ : N)) hn ≠ 0,
        (chartPtOf c hc hyc hys).orKer (toChartOr hf hys c hc hyc o) hLm hLs hN =
          rayOfNeZero ℝ _ hne := by
  let p := chartPtOf c hc hyc hys
  have hop : subOp hf.isScSmooth hs p (subset_univ _) hfs = p.stabT hf hS hx :=
    subOp_eq_stabT hf hs p (subset_univ _) hfs hS hx fun x' _ => hSs x'
  have hsurj : Surjective (subOp hf.isScSmooth hs p (subset_univ _) hfs) := by
    rw [hop]; exact hLs
  have hN' := hN
  rw [← hop] at hN'
  have hn' := (congrArg (fun N : Submodule ℝ (p.c.φ.model.E 0) => finrank ℝ ↥N) hN').trans hn.symm
  have hker' : chartVec c.isChart '' L = kerSet c f s p.z :=
    hker.trans ((kerSet_eq_coe_map_ker hf.isScSmooth hs p (subset_univ _) hfs).trans
      (congrArg (fun N : Submodule ℝ (p.c.φ.model.E 0) => (N : Set (p.c.φ.model.E 0))) hN')).symm
  refine (kerPos_iff_chart hf hys o hsec hs hfs hL v c hc hyc hker' hsurj hn').trans
    ((mem_kerFrames_iff hf isOpen_univ hs p (subset_univ _) hfs hys hsec hsurj
      (toChartOr hf hys c hc hyc o) L hn' hop hLm hLs hN hn.symm v).trans ?_)
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hvL, hmem, h⟩⟩

end Gen

/-! ### The orientation of the sheet for an oriented `M` -/

theorem g1w_exists_congr {R : Type*} {p : Prop} {F : p → R} {o θ : R} (e : o = θ) :
    (∃ h, o = F h) ↔ ∃ h, θ = F h := by rw [e]

section Sheet

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

theorem finrank_kerOp_g1wdT : n = finrank ℝ ↥(kerOp (g1wdT n)) :=
  Eq.trans (by simp) (g1wdKer n).finrank_eq

theorem finiteDimensional_kerOp_g1wdT : FiniteDimensional ℝ ↥(kerOp (g1wdT n)) :=
  Module.Finite.equiv (g1wdKer n)

theorem coe_kerOp_g1wdT : ((kerOp (g1wdT n) : Submodule ℝ _) : Set _) =
    {w : (Fin 4 → ℝ) × (Fin n → ℝ) | w.1 = 0} :=
  Set.ext fun _ => mem_kerOp_g1wdT

/-- `g1wd_ray_frame` for the kernel `0 × ℝⁿ`. -/
theorem g1wd_ray_kerOp (u : Fin n → (Fin n → ℝ)) {v : Fin n → ↥(kerOp (g1wdT n))}
    (hv : v = g1wdKer n ∘ u) (hk : n = finrank ℝ ↥(kerOp (g1wdT n))) :
    ((∃ hne : wedge v hk ≠ 0, g1wdθ n = rayOfNeZero ℝ _ hne) ↔
      0 < (Pi.basisFun ℝ (Fin n)).det u) ∧
    ((∃ hne : wedge v hk ≠ 0, -g1wdθ n = rayOfNeZero ℝ _ hne) ↔
      (Pi.basisFun ℝ (Fin n)).det u < 0) :=
  haveI := finiteDimensional_kerOp_g1wdT (n := n)
  g1wd_ray_frame (g1wdKer n) u hv hk

variable {𝒪 : G1wOrAtlas PM n} {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}

/-- The reading of `G1wFrPos` in a chart of the oriented atlas. -/
theorem g1wFrPos_iff_ray (hM : IsLocallyRn PM n) (hsec : (g1wAM PM).B.HasScPlusSectionsThrough)
    (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy) (m : M)
    {a : 𝒪.ι} (ha : m ∈ (𝒪.ch a).U) {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0)
    (hs : ((g1wOne, m) : G1wObj × M) ∈ (g1wAM PM).X.PObj.smoothSet)
    (hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM σ)) (g1wOne, m))
    (hL : (g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT hf
        (isScPlusSection_g1wNeg hσ) hx ∈
          (g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).linSet (g1wFM PM))
    (hLs : Surjective ((g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT hf
        (isScPlusSection_g1wNeg hσ) hx))
    (hN : (LinearMap.ker ((g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT hf
        (isScPlusSection_g1wNeg hσ) hx :
      ↥(g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T →ₗ[ℝ]
        ↥(g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).K)).map
        ((g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T.subtypeL :
          ↥(g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T →ₗ[ℝ]
            (g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).c.φ.model.E 0) =
      kerOp (g1wdT n))
    (hker : chartVec (g1wdCh (PM := PM) g1wOne.1 (𝒪.ch a)).isChart ''
      (g1wAM PM).X.PObj.submanifoldTangent
        ((fun m : M => ((g1wOne, m) : G1wObj × M)) '' univ) (g1wOne, m) =
          {w | (w : (Fin 4 → ℝ) × (Fin n → ℝ)).1 = 0})
    (v : Fin n → (g1wAM PM).X.PObj.TangentSpace)
    (hvL : ∀ j, v j ∈ (g1wAM PM).X.PObj.submanifoldTangent
      ((fun m : M => ((g1wOne, m) : G1wObj × M)) '' univ) (g1wOne, m))
    (hmem : ∀ j, chartVec (g1wdCh (PM := PM) g1wOne.1 (𝒪.ch a)).isChart (v j) ∈ kerOp (g1wdT n)) :
    G1wFrPos hM hsec oo m hσ h v ↔
      ∃ hne : wedge (fun j => (⟨chartVec (g1wdCh (PM := PM) g1wOne.1 (𝒪.ch a)).isChart (v j),
          hmem j⟩ : kerOp (g1wdT n))) finrank_kerOp_g1wdT ≠ 0,
        (g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).orKer
          (g1wdRead 𝒪 hf (oo (g1wOne, m) hs) a ha) hL hLs hN = rayOfNeZero ℝ _ hne :=
  kerPos_iff_ray hf hs (oo _ hs) hsec
    (IsScPlusSectionOn.of_isScPlusSection (isScPlusSection_g1wBrM hσ) isOpen_univ)
    (g1wFM_one_eq h m) (isScPlusSection_g1wNeg hσ) hx
    (fun x' => sectionAdd_g1wNeg σ hσ (mem_univ x')) (fun _ hα => hα.1) v hvL
    (g1wdCh (PM := PM) g1wOne.1 (𝒪.ch a)) (isChart_g1wdCh _ _) (mem_g1wdCh.2 ⟨rfl, ha⟩)
    (hker.trans coe_kerOp_g1wdT.symm) hL hLs hN finrank_kerOp_g1wdT hmem

/-- **The orientation of the sheet `{(1, z = 1, w = 0)} × M`**: let `o` be the complex orientation
for the orientation `𝒪` of `M`, and `σ` smooth with `σ(1) = 0` and
`A = D((z, w) ↦ (-σ(z), w))(1, 0)`, `det A ≠ 0`.  A frame `v` of `T_m M` with the coordinates
`w₁, …, wₙ ∈ ℝⁿ` in a chart of `𝒪` is positive for the orientation of
`ker (f - (σ, 0))'(1, 1, 0, m) = 0 × T_m M` induced by `o` iff `det A · det(w₁, …, wₙ) > 0`. -/
theorem g1wFrPos_iff_det (hM : IsLocallyRn PM n) (hsec : (g1wAM PM).B.HasScPlusSectionsThrough)
    {oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy}
    (ho : IsG1wComplex 𝒪 hf oo) (m : M) {a : 𝒪.ι} (ha : m ∈ (𝒪.ch a).U)
    {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0)
    (hdet : LinearMap.det (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ≠ 0)
    (hker : chartVec (g1wdCh (PM := PM) g1wOne.1 (𝒪.ch a)).isChart ''
      (g1wAM PM).X.PObj.submanifoldTangent
        ((fun m : M => ((g1wOne, m) : G1wObj × M)) '' univ) (g1wOne, m) =
          {w | (w : (Fin 4 → ℝ) × (Fin n → ℝ)).1 = 0})
    (v : Fin n → (g1wAM PM).X.PObj.TangentSpace)
    (hvL : ∀ j, v j ∈ (g1wAM PM).X.PObj.submanifoldTangent
      ((fun m : M => ((g1wOne, m) : G1wObj × M)) '' univ) (g1wOne, m))
    (w : Fin n → (Fin n → ℝ))
    (hvw : ∀ j, (chartVec (g1wdCh (PM := PM) g1wOne.1 (𝒪.ch a)).isChart (v j) :
      (Fin 4 → ℝ) × (Fin n → ℝ)) = (0, w j)) :
    G1wFrPos hM hsec oo m hσ h v ↔
      0 < LinearMap.det (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
        (Pi.basisFun ℝ (Fin n)).det w := by
  have hs := mem_smoothSet_g1wAM hM (g1wOne, m)
  have hS := isScPlusSection_g1wNeg (PM := PM) hσ
  have hx := isZeroAt_g1wNeg_one hM hσ h m
  have hr : G1wReads (i := g1wOne.1) (α := 𝒪.ch a) (hy := mem_g1wdCh.2 ⟨rfl, ha⟩) (hs := hs)
      ((g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT hf hS hx)
      (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :=
    reads_stabT hS hx (hasFDerivAt_g1wdGr (sectionAdd_g1wNeg_eq σ) g1wOne.1 (𝒪.ch a)
      (hasFDerivAt_g1wSub hσ g1wOne.2)) (fun _ => rfl)
  have hL := (g1wdPt g1wOne.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT_mem_linSet hf hS hx hs
  have hmem : ∀ j, chartVec (g1wdCh (PM := PM) g1wOne.1 (𝒪.ch a)).isChart (v j) ∈
      kerOp (g1wdT n) := fun j => mem_kerOp_g1wdT.2 (congrArg Prod.fst (hvw j))
  refine (g1wFrPos_iff_ray hM hsec oo m ha hσ h hs hx hL (hr.surjective hdet)
    (hr.map_ker hdet) hker v hvL hmem).trans ?_
  have hv : (fun j => (⟨chartVec (g1wdCh (PM := PM) g1wOne.1 (𝒪.ch a)).isChart (v j), hmem j⟩ :
      kerOp (g1wdT n))) = g1wdKer n ∘ w := funext fun j => Subtype.ext (hvw j)
  obtain ⟨hpos, hneg⟩ := g1wd_ray_kerOp _ hv finrank_kerOp_g1wdT
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · have e := (ho _ hs).orKer_neg (ha := ha) hL hr hlt
    refine (g1w_exists_congr e).trans (hneg.trans ?_)
    exact ⟨fun h' => mul_pos_of_neg_of_neg hlt h', fun h' => (neg_iff_neg_of_mul_pos h').1 hlt⟩
  · have e := (ho _ hs).orKer_eq (ha := ha) hL hr hgt
    refine (g1w_exists_congr e).trans (hpos.trans ?_)
    exact ⟨fun h' => mul_pos hgt h', fun h' => (pos_iff_pos_of_mul_pos h').1 hgt⟩

/-! ### Existence -/

/-- **Admissible perturbations with the canonical orientation of the complex orientation exist**
(`dim M = 0`), for every pair that controls compactness. -/
theorem g1wOrRep_exists_zero (𝒪 : G1wOrAtlas PM 0) [CompactSpace M]
    {ν : (g1wAM PM).E.toEpGroupoid.OrbitSpace → ℝ} {U : Set (g1wAM PM).X.OrbitSpace}
    (hcc : (g1wFredholmSection 𝒪.isLocallyRn).1.ControlsCompactness ν U) :
    ∃ Q : PointOrientedPerturbation (g1wFredholmSection 𝒪.isLocallyRn).1,
      Q.IsAdmissible ν U ∧ IsCanonicalPointSolutionSet (g1wOrRep 𝒪) Q :=
  have H := canonicalGermInput_g1wOrRep 𝒪
  let ⟨Q, a, i⟩ := theorem_16_6_6_index_zero_exists_all
    (admitsBumpFunctions_g1wBundle 𝒪.isLocallyRn) (g1wBundle_boundary_eq_empty 𝒪.isLocallyRn)
    (hasCompactSolutionSet_g1wFredholmSection 𝒪.isLocallyRn) hcc.1 hcc.2.1 hcc
    (o := g1wOrRep 𝒪) ⟨H.tame, H.index⟩
  ⟨Q, a, i.isCanonicalPointSolutionSet⟩

/-- **Admissible perturbations with the canonical orientation of the complex orientation exist**
(`dim M = k + 1`), for every pair that controls compactness. -/
theorem g1wOrRep_exists {k : ℕ} (𝒪 : G1wOrAtlas PM (k + 1)) [CompactSpace M]
    {ν : (g1wAM PM).E.toEpGroupoid.OrbitSpace → ℝ} {U : Set (g1wAM PM).X.OrbitSpace}
    (hcc : (g1wFredholmSection 𝒪.isLocallyRn).1.ControlsCompactness ν U) :
    ∃ Q : OrientedPerturbation (g1wFredholmSection 𝒪.isLocallyRn).1 k,
      Q.IsAdmissible ν U ∧ IsCanonicalSolutionSet (g1wOrRep 𝒪) Q :=
  have H := canonicalGermInput_g1wOrRep 𝒪
  let ⟨Q, a, i⟩ := theorem_16_6_6_canonical_exists_all
    (admitsBumpFunctions_g1wBundle 𝒪.isLocallyRn) (g1wBundle_boundary_eq_empty 𝒪.isLocallyRn)
    (hasCompactSolutionSet_g1wFredholmSection 𝒪.isLocallyRn) hcc.1 hcc.2.1 hcc
    (m := k) (o := g1wOrRep 𝒪) ⟨H.tame, H.index⟩
  ⟨Q, a, i.isCanonicalSolutionSet⟩

end Sheet

/-! ### The tangent space of the sheet -/

variable (b : Basis (Fin 2) ℝ (StdE 1))

/-- The tangent vector `(0, v)` of the sheet at `((1, z = 1, w = 0), m)`. -/
def g1wShVec (m : G1wT2) (v : StdE 1) : (g1wAM g1wPT2).X.PObj.TangentSpace :=
  tangentMap (isScSmoothMap_g1wIn g1wPT2) (g1wTVec Λ₁ m v)

theorem mem_g1wdCh_T2 (m : G1wT2) :
    ((g1wOne, m) : G1wObj × G1wT2) ∈ (g1wdCh g1wOne.1 (g1wTorCh b m)).φ.source :=
  mem_g1wdCh.2 ⟨rfl, torus_mem_chart_source Λ₁ m⟩

/-- **The chart reads the tangent vector `(0, v)` as `(0, v)`**, `v` in the coordinates of `b`. -/
theorem chartVec_g1wSheet (m : G1wT2) (v : StdE 1) :
    (chartVec (g1wdCh (PM := g1wPT2) g1wOne.1 (g1wTorCh b m)).isChart (g1wShVec m v) :
      (Fin 4 → ℝ) × (Fin 2 → ℝ)) = (0, g1wTorL b v) := by
  let x₀ : StdE 1 := g1wTCo Λ₁ m m
  have hD : HasFDerivAt (fun w : StdE 1 =>
      ((g1wOne.2, g1wTorL b (torusChart Λ₁ m (torusPi Λ₁ w))) : (Fin 4 → ℝ) × (Fin 2 → ℝ)))
      ((0 : StdE 1 →L[ℝ] (Fin 4 → ℝ)).prod (g1wTorL b : StdE 1 →L[ℝ] (Fin 2 → ℝ))) x₀ := by
    refine (hasFDerivAt_const _ _).prodMk ?_
    exact (g1wTorL b).hasFDerivAt.comp x₀ (hasFDerivAt_g1wTCh Λ₁ (mem_g1wTCh Λ₁ m)
      (mem_g1wTCh Λ₁ m))
  let D₁ : (g1wTCh Λ₁ m).model.E 0 →L[ℝ]
      (g1wdCh (PM := g1wPT2) g1wOne.1 (g1wTorCh b m)).φ.model.E 0 :=
    (0 : StdE 1 →L[ℝ] (Fin 4 → ℝ)).prod (g1wTorL b : StdE 1 →L[ℝ] (Fin 2 → ℝ))
  have hD' : HasFDerivAt ((g1wdCh (PM := g1wPT2) g1wOne.1 (g1wTorCh b m)).φ ∘
      (fun m : G1wT2 => (g1wOne, m)) ∘ (g1wTCh Λ₁ m).symm) D₁ (g1wTCh Λ₁ m m) :=
    hD.congr_of_eventuallyEq
      (Eventually.of_forall fun w => g1wdCh_φ g1wOne.2 (torusPi Λ₁ w))
  have key := t4zl_tangentChartMap_of_hasFDerivAt (P := g1wPT2) (Q := g1wPObj.prod g1wPT2)
    (isScSmoothMap_g1wIn g1wPT2) (isChart_g1wTCh Λ₁ m) (isOpen_g1wTCh_O Λ₁ m)
    (isRelOpen_g1wTCh Λ₁ m) (g1wdCh (PM := g1wPT2) g1wOne.1 (g1wTorCh b m)).isChart
    (levelVal_g1wTVec Λ₁ m v) (mem_g1wTCh Λ₁ m) (mem_g1wdCh_T2 b m) hD'
  refine key.trans ?_
  rw [chartVec_g1wTVec Λ₁ (mem_g1wTCh Λ₁ m) v]
  rfl

/-- **The tangent space of the sheet** consists of the vectors `(0, v)`. -/
theorem submanifoldTangent_g1wSheet (m : G1wT2) :
    (g1wAM g1wPT2).X.PObj.submanifoldTangent
      ((fun m : G1wT2 => ((g1wOne, m) : G1wObj × G1wT2)) '' univ) (g1wOne, m) =
        range (g1wShVec m) := by
  have hs := isSmoothSubmanifold_g1wTP Λ₁ isOpen_univ
  refine (submanifoldTangent_image_prodMk (isScSmoothMap_g1wIn g1wPT2) hs (mem_univ m)).trans ?_
  have hT := chartTangent_g1wTP Λ₁ isOpen_univ (mem_univ m) (mem_g1wTCh Λ₁ m)
  ext α
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨chartVec (isChart_g1wTCh Λ₁ m) β, ?_⟩
    have e : g1wTVec Λ₁ m (chartVec (isChart_g1wTCh Λ₁ m) β) = β :=
      chartVec_injOn (isChart_g1wTCh Λ₁ m) (mem_g1wTCh Λ₁ m) (levelVal_g1wTVec Λ₁ m _)
        (levelVal_tangentProj_of_mem hβ) (chartVec_g1wTVec Λ₁ (mem_g1wTCh Λ₁ m) _)
    exact congrArg (tangentMap (isScSmoothMap_g1wIn g1wPT2)) e
  · rintro ⟨v, rfl⟩
    refine mem_image_of_mem _ ?_
    obtain ⟨β, hβ, hβv⟩ := hT.symm ▸ mem_univ v
    have : β = g1wTVec Λ₁ m v :=
      chartVec_injOn (isChart_g1wTCh Λ₁ m) (mem_g1wTCh Λ₁ m) (levelVal_tangentProj_of_mem hβ)
        (levelVal_g1wTVec Λ₁ m v) (hβv.trans (chartVec_g1wTVec Λ₁ (mem_g1wTCh Λ₁ m) v).symm)
    exact this ▸ hβ

/-- In the chart the tangent space of the sheet is `0 × ℝ²`. -/
theorem chartVec_image_g1wSheet (m : G1wT2) :
    chartVec (g1wdCh (PM := g1wPT2) g1wOne.1 (g1wTorCh b m)).isChart ''
      (g1wAM g1wPT2).X.PObj.submanifoldTangent
        ((fun m : G1wT2 => ((g1wOne, m) : G1wObj × G1wT2)) '' univ) (g1wOne, m) =
      {w | (w : (Fin 4 → ℝ) × (Fin 2 → ℝ)).1 = 0} := by
  rw [submanifoldTangent_g1wSheet]
  ext w
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact congrArg Prod.fst (chartVec_g1wSheet b m v)
  · intro hw
    refine ⟨_, ⟨(g1wTorL b).symm (w : (Fin 4 → ℝ) × (Fin 2 → ℝ)).2, rfl⟩, ?_⟩
    exact (chartVec_g1wSheet b m _).trans
      (Prod.ext (Eq.symm hw) ((g1wTorL b).apply_symm_apply _))

/-! ### The orientation of the sheet for `M = T²` -/

variable {b}

/-- **The orientation of the sheet for `M = T²`**: let `o` be the complex orientation for `T²` with
the orientation of `b`, and `σ` smooth with `σ(1) = 0` and `A = D((z, w) ↦ (-σ(z), w))(1, 0)`,
`det A ≠ 0`.  The frame `(u₁, u₂)` of `T_m T²` is positive for the orientation of
`ker (f - (σ, 0))'(1, 1, 0, m) = 0 × T_m T²` induced by `o` iff `det A · det_b(u₁, u₂) > 0`. -/
theorem g1wFrPos_iff {hf : (g1wAM g1wPT2).B.IsScFredholmSection (g1wFM g1wPT2)}
    (hsec : (g1wAM g1wPT2).B.HasScPlusSectionsThrough)
    {oo : ∀ y (hy : y ∈ (g1wAM g1wPT2).X.PObj.smoothSet), Orx (g1wFM g1wPT2) hf y hy}
    (ho : IsG1wComplex (g1wOrT2 b) hf oo) (m : G1wT2) {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (h : σ 1 = 0)
    (hdet : LinearMap.det (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ≠ 0)
    (u : Fin 2 → StdE 1) :
    G1wFrPos isLocallyRn_g1wPT2 hsec oo m hσ h (fun j => g1wShVec m (u j)) ↔
      0 < LinearMap.det (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
        b.det u := by
  have hd : (Pi.basisFun ℝ (Fin 2)).det (fun j => g1wTorL b (u j)) = b.det u := by
    rw [Basis.det_apply, Basis.det_apply]
    congr 1
  rw [← hd]
  refine g1wFrPos_iff_det (𝒪 := g1wOrT2 b) isLocallyRn_g1wPT2 hsec ho m (a := m)
    (torus_mem_chart_source Λ₁ m) hσ h hdet (chartVec_image_g1wSheet b m) _ (fun j => ?_)
    (fun j => g1wTorL b (u j)) (fun j => chartVec_g1wSheet b m (u j))
  rw [submanifoldTangent_g1wSheet]
  exact mem_range_self _

/-- **At the branches the sheet has minus the orientation of `T²`**: a positive frame of `T²` is
not positive for the orientation of the sheet, if `det A < 0`. -/
theorem not_g1wFrPos_of_neg {hf : (g1wAM g1wPT2).B.IsScFredholmSection (g1wFM g1wPT2)}
    (hsec : (g1wAM g1wPT2).B.HasScPlusSectionsThrough)
    {oo : ∀ y (hy : y ∈ (g1wAM g1wPT2).X.PObj.smoothSet), Orx (g1wFM g1wPT2) hf y hy}
    (ho : IsG1wComplex (g1wOrT2 b) hf oo) (m : G1wT2) {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (h : σ 1 = 0)
    (hdet : LinearMap.det (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) < 0)
    {u : Fin 2 → StdE 1} (hu : 0 < b.det u) :
    ¬ G1wFrPos isLocallyRn_g1wPT2 hsec oo m hσ h (fun j => g1wShVec m (u j)) := fun h' =>
  absurd ((g1wFrPos_iff hsec ho m hσ h hdet.ne u).1 h')
    (not_lt.2 (mul_neg_of_neg_of_pos hdet hu).le)

/-! ### The standard basis -/

/-- The orthonormal basis `(∂_x, ∂_y)` of `ℝ²`. -/
def g1wStdON : OrthonormalBasis (Fin 2) ℝ (StdE 1) :=
  (EuclideanSpace.basisFun (Fin 1 × Fin 2) ℝ).reindex (stdIdx 1)

theorem g1wStdON_toBasis : g1wStdON.toBasis = stdCBasis 1 :=
  (EuclideanSpace.basisFun (Fin 1 × Fin 2) ℝ).reindex_toBasis (stdIdx 1)

/-! ### Existence for `M` a point and `M = T²` -/

/-- **`M` a point: admissible perturbations with the canonical orientation of the complex
orientation exist**, for every pair that controls compactness. -/
theorem g1wOrRepPt_exists {n : (g1wAM (rnPolyfold 0)).E.toEpGroupoid.OrbitSpace → ℝ}
    {U : Set (g1wAM (rnPolyfold 0)).X.OrbitSpace}
    (hcc : (g1wFredholmSection (isLocallyRn_rn 0)).1.ControlsCompactness n U) :
    ∃ Q : PointOrientedPerturbation (g1wFredholmSection (isLocallyRn_rn 0)).1,
      Q.IsAdmissible n U ∧ IsCanonicalPointSolutionSet g1wOrRepPt Q :=
  g1wOrRep_exists_zero (g1wOrRn 0) hcc

/-- **`M = T²`: admissible perturbations with the canonical orientation of the complex orientation
exist**, for every pair that controls compactness. -/
theorem g1wOrRepT2_exists {n : (g1wAM g1wPT2).E.toEpGroupoid.OrbitSpace → ℝ}
    {U : Set (g1wAM g1wPT2).X.OrbitSpace}
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U) :
    ∃ Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1,
      Q.IsAdmissible n U ∧ IsCanonicalSolutionSet g1wOrRepT2 Q :=
  g1wOrRep_exists (g1wOrT2 (stdCBasis 1)) hcc

end GWMemoir
