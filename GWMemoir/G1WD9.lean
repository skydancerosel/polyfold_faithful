import GWMemoir.G1WD8
import GWMemoir.G1WE3

/-!
# `P(4,6)` with a parameter: the signs of the complex orientation

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 15.4.1
(pp. 701–702) and Theorem 16.6.6.

Let `o` be the complex orientation of `f = (0, w)` (`IsG1wComplex`, `G1WD5`).  Its definition only
uses complex linear isomorphisms `(z, w) ↦ (v₁, v₂)` and the orientation of `M`.

## What is formalized (namespace `GWMemoir`)

* `sectionAdd_g1wNeg_eq`: `f - (σ, 0)` is the section `(z, w) ↦ (-σ(z), w)`.
* **`isPosOr_iff_det`**: for `dim M = 0` and an sc⁺-section `S` with `(f + S)(y) = 0` and
  derivative `A` in the coordinates `(z, w)`, `(v₁, v₂)`, `det A ≠ 0`: `o` is positive at
  `(f + S)'(y)` iff `det A > 0`; `isPosOr_of_complex`: it is positive if `A` is complex linear.
* **`isG1wComplex_iff_isPosOr`**: for `dim M = 0` the complex orientation is characterized by being
  positive at all complex linear isomorphisms `(f + S)'(y)`.
* **`orKer_branch`**: in every dimension, at a perturbed zero the orientation of
  `ker (f - s_l)'(y) = T_m M` induced by `o` is the opposite of the orientation of `M`.
* **`not_isPosOr_branch`**, **`signedWeight_g1w`**: for `dim M = 0` the signed weight of the
  canonical orientation at every perturbed solution `y` is `-Λ(f(y))`.
* `g1wPosIdRep_g1wOrRep`, **`g1wOrRepPt_count_one`**: for `M` a point every admissible canonically
  oriented perturbation has count `-1/24`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient
  Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
  Polyfold.Examples.Classical Polyfold.EpGroupoid

/-! ### The orientation of a kernel of dimension `0` -/

theorem g1wdStd_zero : g1wdStd 0 = emptyRay (Fin 0 → ℝ) (by simp) := by
  unfold g1wdStd emptyRay
  congr 1

/-- The orientation `g1wdθ 0` is the ray of the empty wedge. -/
theorem g1wdθ_zero (h : finrank ℝ ↥(kerOp (g1wdT 0)) = 0) : g1wdθ 0 = emptyRay _ h := by
  unfold g1wdθ
  rw [g1wdStd_zero]
  exact ray_map_maxPowEquiv_emptyRay (g1wdKer 0) _ h

theorem finiteDimensional_kerOp_g1wdT_zero : FiniteDimensional ℝ ↥(kerOp (g1wdT 0)) :=
  Module.Finite.equiv (g1wdKer 0)

theorem kerOp_g1wdT_zero : kerOp (g1wdT 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
  exact Prod.ext (mem_kerOp_g1wdT.1 hu) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)

section Gen

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- `ChartPoint.isPos_iff` with the kernel given by a subspace `N` equal to `0`. -/
theorem isPos_iff_of_eq_bot {x : X} (p : ChartPoint B x) {f : X → Y}
    {hf : B.IsScFredholmSection f} {o : p.Or f hf} {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f)
    (hLs : Surjective L) {N : Submodule ℝ (p.c.φ.model.E 0)}
    (hN : (LinearMap.ker (L : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N) (e : N = ⊥)
    (hfd : FiniteDimensional ℝ N)
    (h0 : finrank ℝ N = 0) : p.IsPos o L ↔ p.orKer o hL hLs hN = emptyRay N h0 := by
  subst e
  exact ChartPoint.isPos_iff hL hLs hN

end Gen

section Main

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-! ### The sections `f - (σ, 0)` -/

/-- `-(σ, 0)` is the section `(z, w) ↦ (-σ(z), 0)`. -/
theorem g1wNeg_eq (σ : ℂ → ℂ) :
    g1wNeg PM σ = g1wdGr PM fun x => -g1wMk (σ (g1wFst x)) 0 := by
  funext y
  have h : IsSection (g1wAM PM).P (g1wBrM PM σ) := fun _ => rfl
  refine (sectionSmul_apply (f := fun _ => (-1 : ℝ)) h y).trans ?_
  refine Prod.ext ?_ rfl
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine Prod.ext rfl ?_
  exact neg_one_smul ℝ (g1wMk (σ (g1wFst y.1.2)) 0)

/-- **`f - (σ, 0)` is the section `(z, w) ↦ (-σ(z), w)`.** -/
theorem sectionAdd_g1wNeg_eq (σ : ℂ → ℂ) :
    sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM σ) = g1wdGr PM (g1wSub σ) := by
  rw [g1wNeg_eq, g1wFM_eq_g1wdGr, sectionAdd_g1wdGr]
  exact congrArg (g1wdGr PM) (funext fun x => (sub_eq_add_neg _ _).symm)

/-- The derivative of the local expression of a section `f + S = g1wdGr h`. -/
theorem hasFDerivAt_g1wdGr {S : (g1wAM PM).Obj → (g1wAM PM).W}
    {h : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (e : sectionAdd (g1wAM PM).P (g1wFM PM) S = g1wdGr PM h) (i : Fin 2)
    (α : G1wMChart PM n) {x : Fin 4 → ℝ} {v : Fin n → ℝ} {A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)}
    (hA : HasFDerivAt h A x) :
    HasFDerivAt (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) =>
      g1wV (sectionAdd (g1wAM PM).P (g1wFM PM) S ((⟨i, u.1⟩ : G1wObj), α.ψ u.2)).1)
      (A.comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin n → ℝ))) (x, v) := by
  rw [e]
  have h1 : HasFDerivAt (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => u.1)
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin n → ℝ)) (x, v) := hasFDerivAt_fst
  exact HasFDerivAt.comp (g := h) (x, v) hA h1

variable {𝒪 : G1wOrAtlas PM n} {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}

/-! ### The orientation of the kernel -/

/-- **At a perturbed zero the induced orientation of `T_m M` is the opposite one**: at a point
`y = (i, z, w, m)` with `w = 0` and `σ_l(z) = 0`, `σ_l` a branch of `λ`, the operator
`(f - (σ_l, 0))'(y)` is `(ζ, v) ↦ (A ζ, 0)` with `det A < 0`, so the complex orientation induces
minus the orientation of `M` on its kernel `0 × T_m M`. -/
theorem orKer_branch {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {a : 𝒪.ι}
    (ha : y.2 ∈ (𝒪.ch a).U) {i : Fin 2} {V : Set ℂ} {σ : Fin 24 → ℂ → ℂ} (h : G1wbRep i V σ)
    (hz : g1wZ y.1 ∈ V) {l : Fin 24} (h0 : σ l (g1wZ y.1) = 0)
    (hx : IsZeroAt (g1wAM PM).P
      (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM (σ l))) y) :
    ∃ (hL : (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT hf
        (isScPlusSection_g1wNeg (h.smooth l)) hx ∈
          (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).linSet (g1wFM PM))
      (hLs : Surjective ((g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT hf
        (isScPlusSection_g1wNeg (h.smooth l)) hx)) (hN : _ = kerOp (g1wdT n)),
      (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).orKer (g1wdRead 𝒪 hf o a ha) hL hLs hN =
        -g1wdθ n := by
  obtain ⟨-, hdet⟩ := g1wSub_deriv h (x := y.1.2) hz h0
  have hr := reads_stabT (Γ := (fderiv ℝ (g1wSub (σ l)) y.1.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)))
    (hy := mem_g1wdCh.2 ⟨rfl, ha⟩) (hs := hs) (hf := hf)
    (isScPlusSection_g1wNeg (h.smooth l)) hx
    (hasFDerivAt_g1wdGr (sectionAdd_g1wNeg_eq (σ l)) y.1.1 (𝒪.ch a)
      (hasFDerivAt_g1wSub (h.smooth l) y.1.2)) (fun _ => rfl)
  have hL := (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT_mem_linSet hf
    (isScPlusSection_g1wNeg (h.smooth l)) hx hs
  exact ⟨hL, hr.surjective hdet.ne, hr.map_ker hdet.ne, ho.orKer_neg hL hr hdet⟩

end Main

/-! ### `dim M = 0`: positivity -/

section Zero

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {𝒪 : G1wOrAtlas PM 0}
  {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}

/-- An operator `(x, v) ↦ (Γ x, 0)` with `det Γ ≠ 0` is an isomorphism if `dim M = 0`. -/
theorem G1wReads.bijective {i : Fin 2} {α : G1wMChart PM 0} {y : G1wObj × M}
    {hy : y ∈ (g1wdCh i α).φ.source} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {L : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K}
    {Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (h : G1wReads L Γ) (hΓ : LinearMap.det Γ ≠ 0) :
    Bijective L :=
  ⟨(g1wdPt i α hy hs).injective_of_map_ker_eq_bot ((h.map_ker hΓ).trans kerOp_g1wdT_zero),
    h.surjective hΓ⟩

/-- The complex orientation is positive at `Γ` iff `det Γ > 0`. -/
theorem isPos_iff_det_of_reads {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {a : 𝒪.ι}
    {ha : y.2 ∈ (𝒪.ch a).U}
    {L : ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T →L[ℝ]
      ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).K}
    (hL : L ∈ (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).linSet (g1wFM PM))
    {Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (h : G1wReads L Γ) (hΓ : LinearMap.det Γ ≠ 0) :
    (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).IsPos (g1wdRead 𝒪 hf o a ha) L ↔
      0 < LinearMap.det Γ := by
  have hfr : finrank ℝ ↥(kerOp (g1wdT 0)) = 0 := (g1wdKer 0).finrank_eq.symm.trans (by simp)
  have hi := isPos_iff_of_eq_bot (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs)
    (o := g1wdRead 𝒪 hf o a ha) hL (h.surjective hΓ) (h.map_ker hΓ) kerOp_g1wdT_zero
    finiteDimensional_kerOp_g1wdT_zero hfr
  refine hi.trans ⟨fun he => ?_, fun hp => ?_⟩
  · by_contra hn
    have hneg := lt_of_le_of_ne (not_lt.1 hn) hΓ
    have h1 := (ho.orKer_neg hL h hneg).symm.trans (he.trans (g1wdθ_zero hfr).symm)
    exact Module.Ray.ne_neg_self (g1wdθ 0) h1.symm
  · exact (ho.orKer_eq hL h hp).trans (g1wdθ_zero hfr)

/-- **The sign of the complex orientation at `(f + S)'(y)`** (dimension `0`): for an sc⁺-section `S`
with `(f + S)(y) = 0` whose local expression has the derivative `D` at `y`, with
`Γ = D(·, 0) : ℝ⁴ → ℝ⁴`, `det Γ ≠ 0`, the orientation is positive at `(f + S)'(y)` iff
`det Γ > 0`. -/
theorem isPosOr_iff_det {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {a : 𝒪.ι}
    (ha : y.2 ∈ (𝒪.ch a).U) {S : (g1wAM PM).Obj → (g1wAM PM).W}
    (hS : (g1wAM PM).B.IsScPlusSection S)
    (hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) S) y)
    {D : (Fin 4 → ℝ) × (Fin 0 → ℝ) →L[ℝ] (Fin 4 → ℝ)}
    (hD : HasFDerivAt (fun u : (Fin 4 → ℝ) × (Fin 0 → ℝ) =>
      g1wV (sectionAdd (g1wAM PM).P (g1wFM PM) S
        ((⟨y.1.1, u.1⟩ : G1wObj), (𝒪.ch a).ψ u.2)).1) D (y.1.2, (𝒪.ch a).φ y.2))
    {Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (hΓ : ∀ u, D (u, 0) = Γ u)
    (h0 : LinearMap.det Γ ≠ 0) :
    (∃ q : ChartPoint (g1wAM PM).B y, Bijective (q.stabT hf hS hx)) ∧
    (IsPosOr hf hs o S hS hx ↔ 0 < LinearMap.det Γ) := by
  have hr := reads_stabT (hy := mem_g1wdCh.2 ⟨rfl, ha⟩) (hs := hs) (hf := hf) hS hx hD
    (Γ := Γ) (fun u => (congrArg D (Prod.ext rfl (Subsingleton.elim _ _) :
      u = (u.1, (0 : Fin 0 → ℝ)))).trans (hΓ u.1))
  refine ⟨⟨_, hr.bijective h0⟩, ?_⟩
  refine (isPosOr_iff_chart hf hs o hS hx (g1wdCh y.1.1 (𝒪.ch a)) (isChart_g1wdCh _ _)
    (mem_g1wdCh.2 ⟨rfl, ha⟩)).trans ?_
  exact isPos_iff_det_of_reads (ha := ha) ho ((g1wdPt y.1.1 (𝒪.ch a)
    (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).stabT_mem_linSet hf hS hx hs) hr h0

/-- **The complex orientation is positive at complex linear isomorphisms** (dimension `0`). -/
theorem isPosOr_of_complex {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {a : 𝒪.ι}
    (ha : y.2 ∈ (𝒪.ch a).U) {S : (g1wAM PM).Obj → (g1wAM PM).W}
    (hS : (g1wAM PM).B.IsScPlusSection S)
    (hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) S) y)
    {D : (Fin 4 → ℝ) × (Fin 0 → ℝ) →L[ℝ] (Fin 4 → ℝ)}
    (hD : HasFDerivAt (fun u : (Fin 4 → ℝ) × (Fin 0 → ℝ) =>
      g1wV (sectionAdd (g1wAM PM).P (g1wFM PM) S
        ((⟨y.1.1, u.1⟩ : G1wObj), (𝒪.ch a).ψ u.2)).1) D (y.1.2, (𝒪.ch a).φ y.2))
    {C : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ} (hC : Bijective C) (hΓ : ∀ u, D (u, 0) = g1wCx C u) :
    IsPosOr hf hs o S hS hx :=
  (isPosOr_iff_det ho ha hS hx hD hΓ (det_g1wCx_pos hC).ne').2.2 (det_g1wCx_pos hC)

/-- **Characterization of the complex orientation by positivity** (dimension `0`): `o` is the
complex orientation iff for every `y`, every chart of `M` at `y` and every sc⁺-section `S` with
`(f + S)(y) = 0` for which the linearization `(f + S)'(y) : (z, w) ↦ (v₁, v₂)` is a complex linear
isomorphism, `o_y` is positive at `(f + S)'(y)`. -/
theorem isG1wComplex_iff_isPosOr
    {o : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy} :
    IsG1wComplex 𝒪 hf o ↔
      ∀ y hy (a : 𝒪.ι) (_ : y.2 ∈ (𝒪.ch a).U) (S : (g1wAM PM).Obj → (g1wAM PM).W)
        (hS : (g1wAM PM).B.IsScPlusSection S)
        (hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) S) y)
        (D : (Fin 4 → ℝ) × (Fin 0 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (C : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ),
        HasFDerivAt (fun u : (Fin 4 → ℝ) × (Fin 0 → ℝ) =>
          g1wV (sectionAdd (g1wAM PM).P (g1wFM PM) S
            ((⟨y.1.1, u.1⟩ : G1wObj), (𝒪.ch a).ψ u.2)).1) D (y.1.2, (𝒪.ch a).φ y.2) →
        Bijective C → (∀ u, D (u, 0) = g1wCx C u) → IsPosOr hf hy (o y hy) S hS hx := by
  constructor
  · exact fun ho y hy a ha S hS hx D C hD hC hΓ => isPosOr_of_complex (ho y hy) ha hS hx hD hC hΓ
  · intro h
    obtain ⟨o', ho', -⟩ := existsUnique_isG1wComplex 𝒪 hf
    suffices e : o = o' by rw [e]; exact ho'
    funext y hy
    have ha := 𝒪.mem_ix y.2
    -- the section `f + S = ((z, w) ↦ (z, w) - (z_y, w_y))`
    let g : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => x - y.1.2 - g1wPhi x
    have hg : ContDiff ℝ ∞ g := (contDiff_id.sub contDiff_const).sub contDiff_g1wPhi
    have hS := isScPlusSection_g1wdGr (PM := PM) hg
    have e : sectionAdd (g1wAM PM).P (g1wFM PM) (g1wdGr PM g) = g1wdGr PM fun x => x - y.1.2 := by
      rw [g1wFM_eq_g1wdGr, sectionAdd_g1wdGr]
      congr 1
      funext x
      change g1wPhi x + (x - y.1.2 - g1wPhi x) = _
      abel
    have hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wdGr PM g)) y := by
      have h0 : g1wdGr PM (fun x => x - y.1.2) y = fiberZero (g1wAM PM).P y := by
        have e1 : g1wdGr PM (fun x => x - y.1.2) y = g1wdGr PM (fun _ => 0) y :=
          Prod.ext (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (sub_self y.1.2)))) rfl
        exact e1.trans rfl
      unfold IsZeroAt
      rw [e]
      exact h0
    have hD := hasFDerivAt_g1wdGr (S := g1wdGr PM g) e y.1.1 (𝒪.ch (𝒪.ix y.2)) (x := y.1.2)
      (v := (𝒪.ch (𝒪.ix y.2)).φ y.2) ((hasFDerivAt_id y.1.2).sub_const y.1.2)
    have hC : ∀ u : Fin 4 → ℝ, ((ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 0 → ℝ))) (u, 0) =
          g1wCx LinearMap.id u := fun u => by
      rw [g1wCx_id]; rfl
    have p1 := h y hy _ ha _ hS hx _ LinearMap.id hD bijective_id hC
    have p2 := isPosOr_of_complex (ho' y hy) ha hS hx hD bijective_id hC
    obtain ⟨hL, hLs, hN, h1⟩ := p1
    obtain ⟨_, _, _, h2⟩ := p2
    exact ((chartPtOf (orChart (g1wAM PM).B y) (isChart_orChart y) (mem_orChart y) hy).orKerEquiv
      hf hL hLs hN).injective (h1.trans h2.symm)

/-- **The complex orientation is not positive at the branches** (dimension `0`): at every
`y = (i, z, w, m)` with `w = 0`, `σ_l(z) = 0`, the operator `(f - (σ_l, 0))'(y)` is an isomorphism
at which the complex orientation is negative. -/
theorem not_isPosOr_branch {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {i : Fin 2} {V : Set ℂ}
    {σ : Fin 24 → ℂ → ℂ} (h : G1wbRep i V σ) (hz : g1wZ y.1 ∈ V) {l : Fin 24}
    (h0 : σ l (g1wZ y.1) = 0)
    (hx : IsZeroAt (g1wAM PM).P
      (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM (σ l))) y) :
    (∃ q : ChartPoint (g1wAM PM).B y,
      Bijective (q.stabT hf (isScPlusSection_g1wNeg (h.smooth l)) hx)) ∧
    ¬ IsPosOr hf hs o (g1wNeg PM (σ l)) (isScPlusSection_g1wNeg (h.smooth l)) hx := by
  obtain ⟨-, hdet⟩ := g1wSub_deriv h (x := y.1.2) hz h0
  obtain ⟨hb, hi⟩ := isPosOr_iff_det ho (𝒪.mem_ix y.2) (isScPlusSection_g1wNeg (h.smooth l)) hx
    (hasFDerivAt_g1wdGr (sectionAdd_g1wNeg_eq (σ l)) y.1.1 (𝒪.ch (𝒪.ix y.2))
      (hasFDerivAt_g1wSub (h.smooth l) y.1.2))
    (Γ := (fderiv ℝ (g1wSub (σ l)) y.1.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))) (fun _ => rfl) hdet.ne
  exact ⟨hb, fun hp => absurd (hi.1 hp) (not_lt.2 hdet.le)⟩

/-- **All signs are negative** (Theorem 15.4.1, dimension `0`): for the complex orientation the
signed weight of the canonical orientation `T̂` at every perturbed solution `y` is `-Λ(f(y))`. -/
theorem signedWeight_g1w {hsec : (g1wAM PM).B.HasScPlusSectionsThrough}
    {oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy}
    (ho : IsG1wComplex 𝒪 hf oo) {T : (g1wAM PM).Obj → (g1wAM PM).X.PObj.OrTangent →₀ ℚ}
    (hT : IsCanonicalFor (g1wLamW PM) hf hsec oo 0 T) {y : G1wObj × M}
    (hy : 0 < g1wLamW PM (g1wFM PM y)) :
    signedWeight (X := (g1wAM PM).X) (T y) = -((g1wLamW PM (g1wFM PM y) : ℚ) : ℝ) := by
  obtain ⟨p, m⟩ := y
  have hM := 𝒪.isLocallyRn
  obtain ⟨V, σ, h, hzV, hyO, hO, hrep⟩ := exists_isLocalRepOn_g1wLamW (PM := PM) p m
  have hy' : ((p, m) : (g1wAM PM).Obj) ∈
      EpGroupoid.supp (fun z : (g1wAM PM).Obj => ((g1wLamW PM (g1wFM PM z) : ℚ≥0) : ℚ)) := by
    change (0 : ℚ) < ((g1wLamW PM (g1wFM PM (p, m)) : ℚ≥0) : ℚ)
    exact_mod_cast hy
  refine IsCanonicalFor.signedWeight_eq_neg hT hy' (mem_smoothSet_g1wAM hM (p, m))
    hO hyO hrep (fun l => g1wNeg PM (σ l)) (fun l => isScPlusSection_g1wNeg (h.smooth l))
    (fun l x' hx' => sectionAdd_g1wNeg (σ l) (h.smooth l) hx') (fun l hl => ?_)
  have h0 : σ l (g1wZ p) = 0 := ((g1wFM_eq_g1wBrM_iff (PM := PM) (σ l) p m).1 hl.symm).2
  have hx := (isZeroAt_g1wNeg_iff hM (h.smooth l) (p, m)).2 hl.symm
  exact ⟨hx, not_isPosOr_branch (ho _ _) h hzV h0 hx⟩

/-- **The complex orientation is positive at the identity**: at the operator of
`(z, w) ↦ (z - 1, w)` at `((1, z = 1, w = 0), m)`. -/
theorem g1wPosId_of_isG1wComplex (hM : IsLocallyRn PM 0)
    {oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy}
    (ho : IsG1wComplex 𝒪 hf oo) (m : M) : G1wPosId hM oo m := by
  refine isPosOr_of_complex (ho _ _) (𝒪.mem_ix m) (isScPlusSection_g1wNeg contDiff_g1wSg0)
    (isZeroAt_g1wNeg_one hM contDiff_g1wSg0 g1wSg0_one m)
    (hasFDerivAt_g1wdGr (sectionAdd_g1wNeg_eq g1wSg0) g1wOne.1 (𝒪.ch (𝒪.ix m))
      (hasFDerivAt_g1wSub contDiff_g1wSg0 g1wOne.2)) (C := LinearMap.id) bijective_id fun u => ?_
  rw [g1wCx_id, fderiv_g1wSub_g1wSg0]
  rfl

theorem g1wPosIdRep_g1wOrRep (𝒪 : G1wOrAtlas PM 0) (m : M) :
    G1wPosIdRep 𝒪.isLocallyRn (g1wOrRep 𝒪) m :=
  ⟨(isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2, g1wOrC 𝒪, HEq.rfl,
    g1wPosId_of_isG1wComplex 𝒪.isLocallyRn (isG1wComplex_g1wOrC 𝒪) m⟩

/-! ### The count over a point -/

/-- **The count of `1` for the complex orientation is `-1/24`** (`M` a point): for every pair
`(n, U)` that controls compactness and every admissible perturbation with the canonical orientation
of `(f, o)`, `o` the complex orientation. -/
theorem g1wOrRepPt_count_one {n : (g1wAM (rnPolyfold 0)).E.toEpGroupoid.OrbitSpace → ℝ}
    {U : Set (g1wAM (rnPolyfold 0)).X.OrbitSpace}
    (hcc : (g1wFredholmSection (isLocallyRn_rn 0)).1.ControlsCompactness n U)
    {Q : PointOrientedPerturbation (g1wFredholmSection (isLocallyRn_rn 0)).1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalPointSolutionSet g1wOrRepPt Q) :
    Q.count (g1wOneForm (rnPolyfold 0)) = -(1 / 24) ∧
      Q.countEff (g1wOneForm (rnPolyfold 0)) = -(1 / 24) :=
  g1wPt_count_one_of_pos (g1wOrRep_a (g1wOrRn 0)) (g1wPosIdRep_g1wOrRep (g1wOrRn 0) 0) hcc hQ hcan

end Zero

end GWMemoir
