import GWMemoir.G1WD1
import GWMemoir.G1WD3

/-!
# `P(4,6)` with a parameter: orientations at linearizations of the form `Γ ⊕ 0`

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 6.2.1 and
pp. 701–702.

At a point `y = ((i, x), m)`, read in a chart `(x, v)` of `G1wObj × M` (`G1WD3`), consider the
members `L` of `Lin(f, y)` of the form `(x, v) ↦ (Γ x, 0)` with `Γ` an automorphism of
`ℝ⁴ = ℂ²`.  They are onto with kernel `0 × ℝⁿ = T_m M`.  An orientation of `DET(f, y)` induces an
orientation of `T_m M` through each of them.

## What is formalized (namespace `GWMemoir`)

* `g1wdPt`: the chart point; `g1wdPtK`: `K_z ≅ ℝ⁴`; `G1wReads L Γ`: `L` is `(x, v) ↦ (Γ x, 0)`.
* **`orKer_eq_iff_reads`**, **`orKer_eq_neg_reads`**: the orientations of `T_m M` induced through
  `Γ₀` and `Γ₁` agree iff `det Γ₀ · det Γ₁ > 0`, and are opposite if `det Γ₀ · det Γ₁ < 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

section Point

variable (i : Fin 2) (α : G1wMChart PM n) {y : G1wObj × M} (hy : y ∈ (g1wdCh i α).φ.source)
  (hs : y ∈ (g1wAM PM).X.PObj.smoothSet)

/-- The chart point at `y` of the chart `((i, x), m) ↦ (x, φ_α m)`. -/
abbrev g1wdPt : ChartPoint (g1wAM PM).B y := chartPtOf (g1wdCh i α) (isChart_g1wdCh i α) hy hs

/-- All of `ℝ⁴ × ℝⁿ` is tangent. -/
theorem mem_g1wdPt_T (v : (g1wdPt i α hy hs).c.φ.model.E 0) : v ∈ (g1wdPt i α hy hs).T :=
  (isAffChart_g1wdGr i α).mem_T hy _ (g1wdPt i α hy hs).toBase_z v

/-- All of `ℝ⁴ × ℝ⁰` is the fibre. -/
theorem mem_g1wdPt_K (k : (g1wdPt i α hy hs).c.F 0) : k ∈ (g1wdPt i α hy hs).K :=
  (mem_rangeS_ρCLM_iff (g1wdPt i α hy hs).c.isRetraction (g1wdPt i α hy hs).mem_O
    (g1wdPt i α hy hs).mem_U).2
    ⟨((g1wdPt i α hy hs).c.φ.model.E.toBase 1 (g1wdPt i α hy hs).z, k),
      ⟨(g1wdPt i α hy hs).mem_U, mem_univ _⟩, g1wdCh_R i α _⟩

instance : FiniteDimensional ℝ ((g1wdPt i α hy hs).c.φ.model.E 0) :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin 4 → ℝ) × (Fin n → ℝ)))

instance : FiniteDimensional ℝ ((g1wdPt i α hy hs).c.F 0) :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin 4 → ℝ) × (Fin 0 → ℝ)))

/-- **`K_z ≅ ℝ⁴`.** -/
def g1wdPtK : ↥(g1wdPt i α hy hs).K ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofBijective
    ((LinearMap.fst ℝ (Fin 4 → ℝ) (Fin 0 → ℝ)).comp (g1wdPt i α hy hs).K.subtype)
    ⟨fun _ _ h => Subtype.ext (Prod.ext h (Subsingleton.elim (α := Fin 0 → ℝ) _ _)),
      fun u => ⟨⟨((u, 0) : (Fin 4 → ℝ) × (Fin 0 → ℝ)), mem_g1wdPt_K i α hy hs _⟩, rfl⟩⟩

theorem g1wdPtK_apply (k : ↥(g1wdPt i α hy hs).K) :
    g1wdPtK i α hy hs k = (k.1 : (Fin 4 → ℝ) × (Fin 0 → ℝ)).1 := rfl

variable {i α hy hs}

/-- **`L : T_yX → Y_y` is `(x, v) ↦ (Γ x, 0)`** in the chart. -/
def G1wReads (L : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K)
    (Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) : Prop :=
  ∀ v, g1wdPtK i α hy hs (L v) = Γ (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1

variable {L L₀ L₁ : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K}
  {Γ Γ₀ Γ₁ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}

theorem G1wReads.surjective (h : G1wReads L Γ) (hΓ : LinearMap.det Γ ≠ 0) : Surjective L := by
  intro k
  let e := LinearMap.equivOfDetNeZero Γ hΓ
  refine ⟨⟨((e.symm (g1wdPtK i α hy hs k), 0) : (Fin 4 → ℝ) × (Fin n → ℝ)),
    mem_g1wdPt_T i α hy hs _⟩, (g1wdPtK i α hy hs).injective ((h _).trans ?_)⟩
  exact e.apply_symm_apply _

/-- **The kernel of `Γ ⊕ 0` is `0 × ℝⁿ`.** -/
theorem G1wReads.map_ker (h : G1wReads L Γ) (hΓ : LinearMap.det Γ ≠ 0) :
    (LinearMap.ker (L : ↥(g1wdPt i α hy hs).T →ₗ[ℝ] ↥(g1wdPt i α hy hs).K)).map
      ((g1wdPt i α hy hs).T.subtypeL : ↥(g1wdPt i α hy hs).T →ₗ[ℝ]
        (g1wdPt i α hy hs).c.φ.model.E 0) = kerOp (g1wdT n) := by
  let e := LinearMap.equivOfDetNeZero Γ hΓ
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine mem_kerOp_g1wdT.2 (e.injective ?_)
    rw [map_zero]
    refine (h w).symm.trans ?_
    have hw' : L w = 0 := hw
    rw [hw', map_zero]
  · intro hv
    refine ⟨⟨v, mem_g1wdPt_T i α hy hs v⟩, ?_, rfl⟩
    refine (g1wdPtK i α hy hs).injective ((h _).trans ?_)
    have h1 : (v : (Fin 4 → ℝ) × (Fin n → ℝ)).1 = 0 := mem_kerOp_g1wdT.1 hv
    exact ((congrArg Γ h1).trans Γ.map_zero).trans (map_zero (g1wdPtK i α hy hs)).symm

/-- The comparison of two members of `Lin(f, y)` which read `Γ₀` and `Γ₁`. -/
theorem G1wReads.exists_comp (h₀ : G1wReads L₀ Γ₀) (h₁ : G1wReads L₁ Γ₁)
    (hΓ₀ : LinearMap.det Γ₀ ≠ 0) :
    ∃ A : ↥(g1wdPt i α hy hs).K →ₗ[ℝ] ↥(g1wdPt i α hy hs).K, (∀ v, L₁ v = A (L₀ v)) ∧
      LinearMap.det A * LinearMap.det Γ₀ = LinearMap.det Γ₁ := by
  let e := LinearMap.equivOfDetNeZero Γ₀ hΓ₀
  let k := g1wdPtK i α hy hs
  let G : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Γ₁ ∘ₗ (e.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
  have hG : G ∘ₗ Γ₀ = Γ₁ := LinearMap.ext fun x => congrArg Γ₁ (e.symm_apply_apply x)
  refine ⟨(k.symm : (Fin 4 → ℝ) →ₗ[ℝ] _) ∘ₗ G ∘ₗ (k : _ →ₗ[ℝ] (Fin 4 → ℝ)), fun v => ?_, ?_⟩
  · refine k.injective ((h₁ v).trans ?_)
    have h2 : k (k.symm (G (k (L₀ v)))) = G (k (L₀ v)) := k.apply_symm_apply _
    refine Eq.trans ?_ h2.symm
    have h3 : k (L₀ v) = Γ₀ (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1 := h₀ v
    rw [h3, ← hG]
    rfl
  · have h1 := LinearMap.det_conj G k.symm
    rw [← hG, LinearMap.det_comp]
    congr 1

variable {f : (g1wAM PM).Obj → (g1wAM PM).W} {hf : (g1wAM PM).B.IsScFredholmSection f}

/-- **The orientations of `T_m M` induced through `Γ₀ ⊕ 0` and `Γ₁ ⊕ 0` agree iff
`det Γ₀ · det Γ₁ > 0`.** -/
theorem orKer_eq_iff_reads (o : (g1wdPt i α hy hs).Or f hf)
    (hL₀ : L₀ ∈ (g1wdPt i α hy hs).linSet f) (hL₁ : L₁ ∈ (g1wdPt i α hy hs).linSet f)
    (h₀ : G1wReads L₀ Γ₀) (h₁ : G1wReads L₁ Γ₁)
    (hΓ₀ : LinearMap.det Γ₀ ≠ 0) (hΓ₁ : LinearMap.det Γ₁ ≠ 0) :
    (g1wdPt i α hy hs).orKer o hL₁ (h₁.surjective hΓ₁) (h₁.map_ker hΓ₁) =
        (g1wdPt i α hy hs).orKer o hL₀ (h₀.surjective hΓ₀) (h₀.map_ker hΓ₀) ↔
      0 < LinearMap.det Γ₀ * LinearMap.det Γ₁ := by
  obtain ⟨A, hA, hd⟩ := h₀.exists_comp h₁ hΓ₀
  refine (g1w_surjRay_eq_iff ((g1wdPt i α hy hs).convex_linSet hf) _ o hL₀ hL₁
    (h₀.surjective hΓ₀) (h₁.surjective hΓ₁) A hA (g1wdPt i α hy hs).T.subtypeL
    Subtype.val_injective (h₀.map_ker hΓ₀) (h₁.map_ker hΓ₁)).trans ?_
  have e : LinearMap.det Γ₀ * LinearMap.det Γ₁ = LinearMap.det A * LinearMap.det Γ₀ ^ 2 := by
    rw [← hd]; ring
  rw [e, mul_pos_iff_of_pos_right (by positivity)]

/-- **They are opposite if `det Γ₀ · det Γ₁ < 0`.** -/
theorem orKer_eq_neg_reads (o : (g1wdPt i α hy hs).Or f hf)
    (hL₀ : L₀ ∈ (g1wdPt i α hy hs).linSet f) (hL₁ : L₁ ∈ (g1wdPt i α hy hs).linSet f)
    (h₀ : G1wReads L₀ Γ₀) (h₁ : G1wReads L₁ Γ₁)
    (hΓ₀ : LinearMap.det Γ₀ ≠ 0) (hΓ₁ : LinearMap.det Γ₁ ≠ 0)
    (hneg : LinearMap.det Γ₀ * LinearMap.det Γ₁ < 0) :
    (g1wdPt i α hy hs).orKer o hL₁ (h₁.surjective hΓ₁) (h₁.map_ker hΓ₁) =
      -(g1wdPt i α hy hs).orKer o hL₀ (h₀.surjective hΓ₀) (h₀.map_ker hΓ₀) := by
  obtain ⟨A, hA, hd⟩ := h₀.exists_comp h₁ hΓ₀
  refine g1w_surjRay_eq_neg ((g1wdPt i α hy hs).convex_linSet hf) _ o hL₀ hL₁
    (h₀.surjective hΓ₀) (h₁.surjective hΓ₁) A hA (g1wdPt i α hy hs).T.subtypeL
    Subtype.val_injective (h₀.map_ker hΓ₀) (h₁.map_ker hΓ₁) ?_
  rw [← hd] at hneg
  by_contra hA'
  have h2 : 0 ≤ LinearMap.det A * (LinearMap.det Γ₀ * LinearMap.det Γ₀) :=
    mul_nonneg (not_lt.1 hA') (mul_self_nonneg _)
  linarith [h2, hneg, mul_comm (LinearMap.det A) (LinearMap.det Γ₀),
    mul_left_comm (LinearMap.det Γ₀) (LinearMap.det A) (LinearMap.det Γ₀)]

/-! ### The linearizations of sections -/

/-- **The principal part of a section in the chart.** -/
theorem principal_g1wdCh {g : (g1wAM PM).Obj → (g1wAM PM).W} (hg : IsSection (g1wAM PM).P g)
    (u : (Fin 4 → ℝ) × (Fin n → ℝ)) :
    ((g1wdCh i α).principal g u : (Fin 4 → ℝ) × (Fin 0 → ℝ)) =
      (g1wV (g ((⟨i, u.1⟩ : G1wObj), α.ψ u.2)).1, 0) := by
  refine Prod.ext ?_ (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  have h1 : ((g1wdCh i α).principal g u : (Fin 4 → ℝ) × (Fin 0 → ℝ)).1 =
      ((g1wdSlCh i) (g ((g1wdCh i α).φ.symm (u.1, u.2))).1).2 := rfl
  rw [h1, g1wdCh_symm]
  have h2 : g1wP (g ((⟨i, u.1⟩ : G1wObj), α.ψ u.2)).1 = ⟨i, u.1⟩ := congrArg Prod.fst (hg _)
  generalize (g ((⟨i, u.1⟩ : G1wObj), α.ψ u.2)).1 = e at h2 ⊢
  obtain ⟨j, a, b⟩ := e
  have hj : j = i := congrArg Sigma.fst h2
  subst hj
  have h3 := StrongBundleChart.sigmaPush_apply (i := j) (PX := fun _ : Fin 2 => rnPolyfold 4)
    (p := fun _ : Fin 2 => proj 4 4) (c := chart (n := 4) (k := 4) 0) (bundle 4 4).continuous (a, b)
  exact congrArg Prod.snd h3

/-- **The linearization of `f + S` in the chart**: if `(x, v) ↦ (f + S)((i, x), ψ_α v)` has the
derivative `(x, v) ↦ Γ x` at the point, then `(f + S)'(y)` is `Γ ⊕ 0`. -/
theorem reads_stabT {S : (g1wAM PM).Obj → (g1wAM PM).W} (hS : (g1wAM PM).B.IsScPlusSection S)
    (hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P f S) y)
    {D : (Fin 4 → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin 4 → ℝ)}
    (hD : HasFDerivAt (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) =>
      g1wV (sectionAdd (g1wAM PM).P f S ((⟨i, u.1⟩ : G1wObj), α.ψ u.2)).1) D (y.1.2, α.φ y.2))
    (hΓ : ∀ u, D u = Γ u.1) :
    G1wReads (i := i) (α := α) (hy := hy) (hs := hs) ((g1wdPt i α hy hs).stabT hf hS hx) Γ := by
  intro v
  have hsec : IsSection (g1wAM PM).P (sectionAdd (g1wAM PM).P f S) :=
    hf.isScSmooth.1.sectionAdd hS.1
  have hsm := (hf.isScSmooth.sectionAdd hS).isSc1_principal_comp_r (isChart_g1wdCh i α)
  have hr : r (g1wdCh i α).R = id := funext (isAffChart_g1wdGr i α).r_eq
  have h0 : ((g1wdCh i α).principal (sectionAdd (g1wAM PM).P f S) ∘ r (g1wdCh i α).R) =
      fun u : (Fin 4 → ℝ) × (Fin n → ℝ) =>
        ((g1wV (sectionAdd (g1wAM PM).P f S ((⟨i, u.1⟩ : G1wObj), α.ψ u.2)).1, 0) :
          (Fin 4 → ℝ) × (Fin 0 → ℝ)) := by
    rw [hr]
    exact funext fun u => principal_g1wdCh hsec u
  have h1 := hD.prodMk (hasFDerivAt_const (0 : Fin 0 → ℝ) ((y.1.2, α.φ y.2) :
    (Fin 4 → ℝ) × (Fin n → ℝ)))
  have hz : (g1wdCh i α).φ.model.E.toBase 1 (g1wdPt i α hy hs).z = (g1wdCh i α).φ y :=
    (g1wdPt i α hy hs).toBase_z
  rw [← h0, ← g1wdCh_φ_of_mem hy, ← hz] at h1
  have h2 := scDeriv_eq_of_hasFDerivAt (z := (g1wdPt i α hy hs).z) (g1wdCh i α).relOpen hsm
    (g1wdPt i α hy hs).mem_U h1
  have h3 : ((g1wdPt i α hy hs).stabT hf hS hx v).1 =
      scDeriv (g1wdCh i α).U ((g1wdCh i α).principal (sectionAdd (g1wAM PM).P f S) ∘
        r (g1wdCh i α).R) (g1wdPt i α hy hs).z v.1 := by
    rfl
  rw [h2] at h3
  exact (congrArg (fun k : (Fin 4 → ℝ) × (Fin 0 → ℝ) => k.1) h3).trans (hΓ _)

end Point

end GWMemoir
