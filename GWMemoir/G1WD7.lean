import GWMemoir.G1WD6

/-!
# `P(4,6)` with a parameter: the complex orientation is invariant under the morphisms

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 12.5.4.

The tangent map of a morphism `(q, m)`, `q = (p, j, λ)`, is in the charts
`(dz, dw, v) ↦ (a dz, conj λ dw + N(dz), v)` (`G1WD6`), and its fibre map is `conj λ` on `ℂ²`.
It is the identity on `T_m M`, and the real determinants of its two parts are positive.  So it
carries the complex orientation at `p` to the complex orientation at `λ p`.

## What is formalized (namespace `GWMemoir`)

* `g1wdRes`: the chart at the source restricted to the sheet; `g1wdMov`: the same chart carried to
  the target; `baseDeriv_g1wdMov`, `fiberMap_g1wdMov`: the tangent and fibre maps of a morphism.
* **`isOrInvariant_of_isG1wComplex`**: the complex orientation is invariant.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-! ### The charts on the total space -/

/-- The fibre coordinate of the chart is that of `G1wTot`. -/
theorem g1wdCh_snd (i : Fin 2) (α : G1wMChart PM n) {e : G1wTot} (m : M) (h : e.1 = i) :
    ((g1wdCh i α (e, m)).2 : (Fin 4 → ℝ) × (Fin 0 → ℝ)) = (g1wV e, 0) := by
  refine Prod.ext ?_ (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  obtain ⟨j, a, b⟩ := e
  have hj : j = i := h
  subst hj
  have h1 : ((g1wdCh j α ((⟨j, (a, b)⟩ : G1wTot), m)).2 : (Fin 4 → ℝ) × (Fin 0 → ℝ)).1 =
      (g1wdSlCh j (⟨j, (a, b)⟩ : G1wTot)).2 := rfl
  rw [h1]
  have h3 := StrongBundleChart.sigmaPush_apply (i := j) (PX := fun _ : Fin 2 => rnPolyfold 4)
    (p := fun _ : Fin 2 => proj 4 4) (c := chart (n := 4) (k := 4) 0) (bundle 4 4).continuous (a, b)
  exact congrArg Prod.snd h3

/-- The point of `G1wTot` over the coordinates `(x, v)`, `(k, 0)`. -/
theorem g1wdCh_bsymm_fst (i : Fin 2) (α : G1wMChart PM n) (u : (Fin 4 → ℝ) × (Fin n → ℝ))
    (k : (Fin 4 → ℝ) × (Fin 0 → ℝ)) :
    ((g1wdCh i α).toPartialEquiv.symm (u, k)).1 = (⟨i, (u.1, k.1)⟩ : G1wTot) := by
  have h : ((g1wdCh i α).toPartialEquiv.symm (u, k)).1 = (⟨i, (u.1 + 0, k.1)⟩ : G1wTot) := rfl
  rw [h, add_zero]

/-- The base point of the point with the coordinates `(z, k)` over `y`. -/
theorem P_g1wdCh_bsymm {i : Fin 2} {α : G1wMChart PM n} {y : G1wObj × M}
    (hy : y ∈ (g1wdCh i α).φ.source) (k : (Fin 4 → ℝ) × (Fin 0 → ℝ)) :
    (g1wAM PM).P ((g1wdCh i α).toPartialEquiv.symm ((g1wdCh i α).φ y, k)) = y := by
  have hU : (g1wdCh i α).φ y ∈ (g1wdCh i α).U := by
    have h : ((y.1.2, α.φ y.2) : (Fin 4 → ℝ) × (Fin n → ℝ)) ∈
        (univ ×ˢ α.V : Set ((Fin 4 → ℝ) × (Fin n → ℝ))) :=
      ⟨mem_univ _, α.hd.mapsTo (mem_g1wdCh.1 hy).2⟩
    have h' := (congrArg (fun S : Set ((Fin 4 → ℝ) × (Fin n → ℝ)) =>
      ((y.1.2, α.φ y.2) : (Fin 4 → ℝ) × (Fin n → ℝ)) ∈ S) (g1wdCh_U i α)).mpr h
    exact (congrArg (fun v => v ∈ ((g1wdCh i α).U : Set ((Fin 4 → ℝ) × (Fin n → ℝ))))
      (g1wdCh_φ_of_mem hy)).mpr h'
  have ht : (((g1wdCh i α).φ y, k) : (g1wdCh i α).φ.model.E 0 × (g1wdCh i α).F 0) ∈
      (g1wdCh i α).toPartialEquiv.target := by
    rw [(g1wdCh i α).target_eq]
    exact ⟨_, ⟨hU, mem_univ _⟩, g1wdCh_R i α _⟩
  have hsrc := (g1wdCh i α).toPartialEquiv.map_target ht
  have h1 := (g1wdCh i α).covers _ hsrc
  rw [(g1wdCh i α).toPartialEquiv.right_inv ht] at h1
  rw [(g1wdCh i α).source_eq] at hsrc
  exact ((g1wdCh i α).φ.toPartialEquiv.injOn hy hsrc h1).symm

/-! ### The restricted chart -/

section Res

variable (i : Fin 2) (α : G1wMChart PM n) {y : G1wObj × M} (hy : y ∈ (g1wdCh i α).φ.source)
  (hs : y ∈ (g1wAM PM).X.PObj.smoothSet) {N : Set (G1wObj × M)} (hN : IsOpen N) (hyN : y ∈ N)

/-- The chart at `y` restricted to `N`. -/
abbrev g1wdRes : ChartPoint (g1wAM PM).B y :=
  chartPtOf ((g1wdCh i α).restrict (s := (g1wdCh i α).φ.source ∩ N) inter_subset_left
    ((g1wdCh i α).φ.isOpen_source.inter hN)) ((isChart_g1wdCh i α).restrict _ _) ⟨hy, hyN⟩ hs

theorem g1wdRes_sub : (g1wdRes i α hy hs hN hyN).c.φ.source ⊆ N := fun _ h => h.2

/-- Near the coordinate `φ_α m` the chart of `M` and its inverse are inverse to each other. -/
theorem hasFDerivAt_g1wdM {α : G1wMChart PM n} {m : M} (hm : m ∈ α.U) :
    HasFDerivAt (fun v => α.φ (α.ψ v)) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) (α.φ m) := by
  refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
  filter_upwards [α.isOpen_V.mem_nhds (α.hd.mapsTo hm)] with v hv
  exact α.hd.right_inv v hv

/-- A map `(x, v) ↦ (F x, φ_α (ψ_α v))` has the derivative `(x, v) ↦ (D x, v)`. -/
theorem hasFDerivAt_g1wdProd {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)}
    {x : Fin 4 → ℝ} (hF : HasFDerivAt F D x) {α : G1wMChart PM n} {m : M} (hm : m ∈ α.U) :
    HasFDerivAt (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => (F u.1, α.φ (α.ψ u.2)))
      (D.prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))) (x, α.φ m) :=
  HasFDerivAt.prodMap (p := ((x, α.φ m) : (Fin 4 → ℝ) × (Fin n → ℝ))) hF (hasFDerivAt_g1wdM hm)

/-- From the chart to its restriction the tangent map is the identity. -/
theorem baseDeriv_g1wdRes (u : (Fin 4 → ℝ) × (Fin n → ℝ)) :
    ((g1wdPt i α hy hs).baseDeriv (g1wdRes i α hy hs hN hyN) u :
      (Fin 4 → ℝ) × (Fin n → ℝ)) = u := by
  have h0 := hasFDerivAt_g1wdProd (hasFDerivAt_id y.1.2) (mem_g1wdCh.1 hy).2
  have h1 : ((g1wdPt i α hy hs).c.φ.transition (g1wdRes i α hy hs hN hyN).c.φ ∘
      (g1wdPt i α hy hs).baseRet (g1wdRes i α hy hs hN hyN)) =
      fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => (id u.1, α.φ (α.ψ u.2)) := by
    funext u
    refine (congrArg ((g1wdCh i α).φ.transition (g1wdCh i α).φ) ?_).trans
      (g1wdCh_transition i α α u)
    exact congrArg Prod.fst (g1wdCh_R i α (u, 0))
  rw [← h1, ← g1wdCh_φ_of_mem hy] at h0
  exact congrArg (fun A : (Fin 4 → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin 4 → ℝ) × (Fin n → ℝ) => A u)
    ((g1wdPt i α hy hs).baseDeriv_eq_of_hasFDerivAt (g1wdRes i α hy hs hN hyN) h0)

/-- From the chart to its restriction the fibre map is the identity. -/
theorem fiberMap_g1wdRes (k : (Fin 4 → ℝ) × (Fin 0 → ℝ)) :
    ((g1wdPt i α hy hs).fiberMap (g1wdRes i α hy hs hN hyN) k : (Fin 4 → ℝ) × (Fin 0 → ℝ)) = k := by
  have h1 : ρ (g1wdPt i α hy hs).c.R ((g1wdPt i α hy hs).c.φ.model.E.toBase 1
      (g1wdPt i α hy hs).z) k = k := congrArg Prod.snd (g1wdCh_R i α _)
  have h2 := g1wdCh_bsymm_fst i α ((g1wdCh i α).φ.model.E.toBase 1 (g1wdPt i α hy hs).z) k
  refine (congrArg (fun k' : (g1wdCh i α).F 0 => (g1wdCh i α ((g1wdCh i α).toPartialEquiv.symm
    ((g1wdCh i α).φ.model.E.toBase 1 (g1wdPt i α hy hs).z, k'))).2) h1).trans ?_
  refine (g1wdCh_snd i α (e := ((g1wdCh i α).toPartialEquiv.symm
    ((g1wdCh i α).φ.model.E.toBase 1 (g1wdPt i α hy hs).z, k)).1) _
    (congrArg Sigma.fst h2)).trans ?_
  exact Prod.ext (congrArg g1wV h2) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)

end Res

/-! ### The tangent and fibre maps of a morphism -/

section Mov

variable {q₀ : G1wMor} {m₀ : M} (α : G1wMChart PM n) (hm : m₀ ∈ α.U)
  (hs : (g1wSrc q₀, m₀) ∈ (g1wAM PM).X.PObj.smoothSet)
  (hs' : (g1wTgt q₀, m₀) ∈ (g1wAM PM).X.PObj.smoothSet)
  {N : Set (G1wObj × M)} (hN : IsOpen N) (hyN : (g1wSrc q₀, m₀) ∈ N)
  (hNs : N ⊆ ((g1wXM PM).sheetAt (q₀, m₀)).srcSet)

/-- The restricted chart at the source carried to the target of the morphism. -/
abbrev g1wdMov : ChartPoint (g1wAM PM).B (g1wTgt q₀, m₀) :=
  ((g1wAM PM).E.morIso (q₀, m₀)).pullPt
    (g1wdRes (g1wSrc q₀).1 α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs hN hyN)
    ((g1wdRes_sub _ α _ hs hN hyN).trans hNs)
    (EpStrongBundle.mem_tgtSet (X := (g1wAM PM).X) (σ := (q₀, m₀)) rfl)
    ((g1wAM PM).E.morIso_ϕ_eq (σ := (q₀, m₀)) rfl rfl)

variable {r : G1wObj → ℂ}
  (hr : ∀ y ∈ N, ∃ h : G1wRel y.1 (g1wJ q₀) (r y.1),
    ((g1wXM PM).sheetAt (q₀, m₀)).srcInv y = (⟨(y.1, g1wJ q₀, r y.1), h⟩, y.2))

include hr in
/-- **The tangent map of a morphism** is `(x, v) ↦ (D x, v)`, `D` the derivative of `g1wdFlow`. -/
theorem baseDeriv_g1wdMov {D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)}
    (hD : HasFDerivAt (g1wdFlow (g1wSrc q₀).1 (g1wJ q₀) r) D (g1wSrc q₀).2)
    (u : (Fin 4 → ℝ) × (Fin n → ℝ)) :
    ((g1wdMov α hm hs hN hyN hNs).baseDeriv
      (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs') u : (Fin 4 → ℝ) × (Fin n → ℝ)) =
        (D u.1, u.2) := by
  have hy : (g1wSrc q₀, m₀) ∈ (g1wdCh (g1wSrc q₀).1 α).φ.source := mem_g1wdCh.2 ⟨rfl, hm⟩
  have h0 := hasFDerivAt_g1wdProd hD hm
  have hc : Continuous fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => u := continuous_id
  have hV : ∀ᶠ u : (Fin 4 → ℝ) × (Fin n → ℝ) in 𝓝 ((g1wSrc q₀).2, α.φ m₀),
      (((⟨(g1wSrc q₀).1, u.1⟩ : G1wObj), α.ψ u.2) : G1wObj × M) ∈ N := by
    have hψ : ContinuousAt α.ψ (α.φ m₀) :=
      α.hd.isScSmoothOn_inv.continuousOn.continuousAt (α.isOpen_V.mem_nhds (α.hd.mapsTo hm))
    have h1 : ContinuousAt (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) =>
        (((⟨(g1wSrc q₀).1, u.1⟩ : G1wObj), α.ψ u.2) : G1wObj × M)) ((g1wSrc q₀).2, α.φ m₀) :=
      (continuous_sigmaMk.comp continuous_fst).continuousAt.prodMk
        (ContinuousAt.comp (x := (((g1wSrc q₀).2, α.φ m₀) : (Fin 4 → ℝ) × (Fin n → ℝ)))
          (f := Prod.snd) hψ continuousAt_snd)
    refine h1.eventually (hN.mem_nhds ?_)
    change ((g1wSrc q₀, α.ψ (α.φ m₀)) : G1wObj × M) ∈ N
    rw [α.hd.left_inv m₀ hm]
    exact hyN
  have h1 : ((g1wdMov α hm hs hN hyN hNs).c.φ.transition
      (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs').c.φ ∘
      (g1wdMov α hm hs hN hyN hNs).baseRet (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs'))
      =ᶠ[𝓝 (((g1wSrc q₀).2, α.φ m₀) : (Fin 4 → ℝ) × (Fin n → ℝ))]
      fun u : (Fin 4 → ℝ) × (Fin n → ℝ) =>
        (g1wdFlow (g1wSrc q₀).1 (g1wJ q₀) r u.1, α.φ (α.ψ u.2)) := by
    filter_upwards [hV] with u hu
    obtain ⟨h, hh⟩ := hr _ hu
    have k1 : (g1wdMov α hm hs hN hyN hNs).baseRet
        (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs') u = u :=
      congrArg Prod.fst (g1wdCh_R (g1wSrc q₀).1 α (u, 0))
    refine (congrArg ((g1wdMov α hm hs hN hyN hNs).c.φ.transition
      (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs').c.φ) k1).trans ?_
    have k2 : (g1wdMov α hm hs hN hyN hNs).c.φ.transition
        (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs').c.φ u =
        (g1wdCh (g1wJ q₀) α).φ ((g1wXM PM).tgt (((g1wXM PM).sheetAt (q₀, m₀)).srcInv
          ((g1wdCh (g1wSrc q₀).1 α).φ.symm (u.1, u.2)))) := rfl
    rw [k2, g1wdCh_symm, hh]
    exact g1wdCh_φ _ _
  have h2 := h0.congr_of_eventuallyEq h1
  have hz : (g1wdMov α hm hs hN hyN hNs).c.φ (g1wTgt q₀, m₀) =
      (((g1wSrc q₀).2, α.φ m₀) : (Fin 4 → ℝ) × (Fin n → ℝ)) := by
    refine (congrArg (g1wdCh (g1wSrc q₀).1 α).φ
      ((g1wAM PM).E.morIso_ϕ_eq (σ := (q₀, m₀)) rfl rfl)).trans ?_
    exact g1wdCh_φ_of_mem hy
  rw [← hz] at h2
  exact congrArg (fun A : (Fin 4 → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin 4 → ℝ) × (Fin n → ℝ) => A u)
    ((g1wdMov α hm hs hN hyN hNs).baseDeriv_eq_of_hasFDerivAt
      (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs') h2)

include hr in
/-- **The fibre map of a morphism** is the multiplication by `conj λ`. -/
theorem fiberMap_g1wdMov (k : (Fin 4 → ℝ) × (Fin 0 → ℝ)) :
    ((g1wdMov α hm hs hN hyN hNs).fiberMap
      (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs') k : (Fin 4 → ℝ) × (Fin 0 → ℝ)) =
        (g1wDg (conj (r (g1wSrc q₀))) (conj (r (g1wSrc q₀))) k.1, 0) := by
  have hy : (g1wSrc q₀, m₀) ∈ (g1wdCh (g1wSrc q₀).1 α).φ.source := mem_g1wdCh.2 ⟨rfl, hm⟩
  obtain ⟨h, hh⟩ := hr _ hyN
  have h0 : (g1wdCh (g1wSrc q₀).1 α).φ.model.E.toBase 1 (g1wdMov α hm hs hN hyN hNs).z =
      (g1wdCh (g1wSrc q₀).1 α).φ (g1wSrc q₀, m₀) :=
    (g1wdPt (g1wSrc q₀).1 α hy hs).toBase_z
  have h1 : ρ (g1wdMov α hm hs hN hyN hNs).c.R ((g1wdMov α hm hs hN hyN hNs).c.φ.model.E.toBase 1
      (g1wdMov α hm hs hN hyN hNs).z) k = k := congrArg Prod.snd (g1wdCh_R (g1wSrc q₀).1 α _)
  obtain ⟨e, he⟩ : ∃ e, e = (g1wdCh (g1wSrc q₀).1 α).toPartialEquiv.symm
    ((g1wdCh (g1wSrc q₀).1 α).φ (g1wSrc q₀, m₀), k) := ⟨_, rfl⟩
  have hP : (g1wAM PM).P e = (g1wSrc q₀, m₀) := by rw [he]; exact P_g1wdCh_bsymm hy k
  have he1 : e.1 = (⟨(g1wSrc q₀).1, ((g1wSrc q₀).2, k.1)⟩ : G1wTot) := by
    rw [he]
    refine (g1wdCh_bsymm_fst _ α _ k).trans ?_
    exact congrArg (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) =>
      (⟨(g1wSrc q₀).1, (u.1, k.1)⟩ : G1wTot)) (g1wdCh_φ_of_mem hy)
  have hsrc : (g1wAM PM).P e = (g1wAM PM).X.src
      (((g1wAM PM).X.sheetAt (q₀, m₀)).srcInv ((g1wAM PM).P e)) := by
    rw [hP]
    exact (congrArg (g1wXM PM).src hh).symm
  have h3 : ((g1wAM PM).E.μ ⟨(((g1wAM PM).X.sheetAt (q₀, m₀)).srcInv ((g1wAM PM).P e), e),
      hsrc⟩).1 = g1wBAct e.1 (g1wJ q₀) (r (g1wSrc q₀)) := by
    have h4 : ((g1wAM PM).X.sheetAt (q₀, m₀)).srcInv ((g1wAM PM).P e) =
        (⟨(g1wSrc q₀, g1wJ q₀, r (g1wSrc q₀)), h⟩, m₀) := by rw [hP]; exact hh
    exact congrArg (fun p : G1wMor × M => g1wBAct e.1 (g1wJ p.1) (g1wL p.1)) h4
  have h2 : (g1wdMov α hm hs hN hyN hNs).fiberMap
      (g1wdPt (g1wJ q₀) α (mem_g1wdCh.2 ⟨rfl, hm⟩) hs') k =
      (g1wdCh (g1wJ q₀) α ((g1wAM PM).E.μ
        ⟨(((g1wAM PM).X.sheetAt (q₀, m₀)).srcInv ((g1wAM PM).P e), e), hsrc⟩)).2 := by
    rw [← (g1wAM PM).E.sectionAct_of_eq _ hsrc, he]
    exact congrArg₂ (fun (z' : (g1wdCh (g1wSrc q₀).1 α).φ.model.E 0)
      (k' : (g1wdCh (g1wSrc q₀).1 α).F 0) =>
      (g1wdCh (g1wJ q₀) α ((g1wAM PM).E.sectionAct ((g1wAM PM).X.sheetAt (q₀, m₀)).srcInv
        ((g1wdCh (g1wSrc q₀).1 α).toPartialEquiv.symm (z', k')))).2) h0 h1
  refine h2.trans ((g1wdCh_snd (g1wJ q₀) α _ (congrArg Sigma.fst h3)).trans ?_)
  rw [h3, g1wV_BAct, he1]

end Mov

/-! ### The invariance -/

section Inv

variable {𝒪 : G1wOrAtlas PM n}
  (hF : (g1wAM PM).E.IsScFredholmSectionFunctor (g1wFM PM))
  (hsec : (g1wAM PM).B.HasScPlusSectionsThrough)

/-- The map `(l⁻¹, l⁻¹) ∘ D`. -/
def g1wdGam (l : ℂ) (D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  ((g1wDg l⁻¹ l⁻¹ : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ∘ₗ
    (D : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))

theorem g1wdGam_apply (l : ℂ) (D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (v : Fin 4 → ℝ) :
    g1wdGam l D v = g1wDg l⁻¹ l⁻¹ (D v) := rfl

/-- For an injective triangular `D = (dz, dw) ↦ (a dz, l dw + N(dz))` the determinant of
`l⁻¹ D` is positive. -/
theorem det_g1wdGam_pos {l a : ℂ} (hl0 : l ≠ 0) {D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)}
    (ha : ∀ v, g1wFst (D v) = a * g1wFst v) (hw : ∀ w, g1wSnd (D (g1wMk 0 w)) = l * w)
    (hDinj : ∀ u, D u = 0 → u = 0) : 0 < LinearMap.det (g1wdGam l D) := by
  have k0 : ∀ u, g1wFst (g1wDg l⁻¹ l⁻¹ u) = l⁻¹ * g1wFst u := fun u => by rw [g1wDg_apply]; rfl
  have k1 : ∀ u, g1wSnd (g1wDg l⁻¹ l⁻¹ u) = l⁻¹ * g1wSnd u := fun u => by rw [g1wDg_apply]; rfl
  have hΓ0 : 0 ≤ LinearMap.det (g1wdGam l D) := by
    rw [g1w_det_tri (g1wdGam l D) (l⁻¹ * a) 1 (fun v => ?_) fun w => ?_]
    · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · rw [g1wdGam_apply, k0, ha v, mul_assoc]
    · rw [g1wdGam_apply, k1, hw w, ← mul_assoc, inv_mul_cancel₀ hl0]
  have hΓinj : Injective (g1wdGam l D) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => hDinj u ?_
    have k1 := congrArg (g1wDg l l) (show g1wDg l⁻¹ l⁻¹ (D u) = 0 from hu)
    rwa [← g1wDg_mul, mul_inv_cancel₀ hl0, g1wDg_one, map_zero] at k1
  exact lt_of_le_of_ne hΓ0
    (LinearEquiv.ofInjectiveEndo (g1wdGam l D) hΓinj).isUnit_det'.ne_zero.symm

/-- `conjKerEquivOfMap` on the points of `N`. -/
theorem g1wd_conjKer_exists {E F E' F' V V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (A : E ≃L[ℝ] E') (Γ : F ≃L[ℝ] F')
    {S : E →L[ℝ] F} {S' : E' →L[ℝ] F'} (h : ∀ v, S' (A v) = Γ (S v)) (j : E →L[ℝ] V)
    (hj : Injective j) {N : Submodule ℝ V}
    (hN : (LinearMap.ker (S : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N) (j' : E' →L[ℝ] V')
    (hj' : Injective j') {N' : Submodule ℝ V'}
    (hN' : (LinearMap.ker (S' : E' →ₗ[ℝ] F')).map (j' : E' →ₗ[ℝ] V') = N') (x : N) :
    ∃ w : LinearMap.ker (S : E →ₗ[ℝ] F), (x : V) = j w ∧
      (conjKerEquivOfMap A Γ h j hj hN j' hj' hN' x : V') = j' (A w) := by
  obtain ⟨w, rfl⟩ := (kerEquivOfMap S j hj hN).surjective x
  exact ⟨w, coe_kerEquivOfMap _ _ _ _ w, coe_conjKerEquivOfMap A Γ h j hj hN j' hj' hN' w⟩

section Kernel

variable {i j : Fin 2} {α : G1wMChart PM n} {y y' : G1wObj × M}
  {hy : y ∈ (g1wdCh i α).φ.source} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
  {hy' : y' ∈ (g1wdCh j α).φ.source} {hs' : y' ∈ (g1wAM PM).X.PObj.smoothSet}
  {A : ↥(g1wdPt i α hy hs).T ≃L[ℝ] ↥(g1wdPt j α hy' hs').T}
  {G : ↥(g1wdPt i α hy hs).K ≃L[ℝ] ↥(g1wdPt j α hy' hs').K}
  {D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)}

/-- The map of the orientations of the kernels `T_m M` induced by a tangent map `A`. -/
def g1wdKerMap
    {L₀ : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K}
    {L₁ : ↥(g1wdPt j α hy' hs').T →L[ℝ] ↥(g1wdPt j α hy' hs').K}
    (hconj : ∀ v, L₁ (A v) = G (L₀ v))
    (hN₀ : (LinearMap.ker (L₀ : ↥(g1wdPt i α hy hs).T →ₗ[ℝ] ↥(g1wdPt i α hy hs).K)).map
      ((g1wdPt i α hy hs).T.subtypeL : ↥(g1wdPt i α hy hs).T →ₗ[ℝ]
        (g1wdPt i α hy hs).c.φ.model.E 0) = kerOp (g1wdT n))
    (hN₁ : (LinearMap.ker (L₁ : ↥(g1wdPt j α hy' hs').T →ₗ[ℝ] ↥(g1wdPt j α hy' hs').K)).map
      ((g1wdPt j α hy' hs').T.subtypeL : ↥(g1wdPt j α hy' hs').T →ₗ[ℝ]
        (g1wdPt j α hy' hs').c.φ.model.E 0) = kerOp (g1wdT n))
    (θ : Module.Ray ℝ (maxPow (kerOp (g1wdT n)))) : Module.Ray ℝ (maxPow (kerOp (g1wdT n))) :=
  Module.Ray.map (maxPowEquiv (conjKerEquivOfMap A G hconj (g1wdPt i α hy hs).T.subtypeL
      Subtype.val_injective hN₀ (g1wdPt j α hy' hs').T.subtypeL Subtype.val_injective hN₁)) θ

/-- A tangent map `(x, v) ↦ (D x, v)` preserves the orientation of the kernels `T_m M`. -/
theorem g1wdθ_conjKer
    (hAv : ∀ v, ((A v).1 : (Fin 4 → ℝ) × (Fin n → ℝ)) =
      (D (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1, (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).2))
    {L₀ : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K}
    {L₁ : ↥(g1wdPt j α hy' hs').T →L[ℝ] ↥(g1wdPt j α hy' hs').K}
    (hconj : ∀ v, L₁ (A v) = G (L₀ v))
    (hN₀ : (LinearMap.ker (L₀ : ↥(g1wdPt i α hy hs).T →ₗ[ℝ] ↥(g1wdPt i α hy hs).K)).map
      ((g1wdPt i α hy hs).T.subtypeL : ↥(g1wdPt i α hy hs).T →ₗ[ℝ]
        (g1wdPt i α hy hs).c.φ.model.E 0) = kerOp (g1wdT n))
    (hN₁ : (LinearMap.ker (L₁ : ↥(g1wdPt j α hy' hs').T →ₗ[ℝ] ↥(g1wdPt j α hy' hs').K)).map
      ((g1wdPt j α hy' hs').T.subtypeL : ↥(g1wdPt j α hy' hs').T →ₗ[ℝ]
        (g1wdPt j α hy' hs').c.φ.model.E 0) = kerOp (g1wdT n)) :
    Module.Ray.map (maxPowEquiv (conjKerEquivOfMap A G hconj (g1wdPt i α hy hs).T.subtypeL
      Subtype.val_injective hN₀ (g1wdPt j α hy' hs').T.subtypeL Subtype.val_injective hN₁))
      (g1wdθ n) = g1wdθ n := by
  refine g1wdθ_map _ (LinearEquiv.refl ℝ _) (fun v => ?_)
    (by rw [LinearEquiv.refl_toLinearMap, LinearMap.det_id]; exact one_pos)
  obtain ⟨w, k1, k3⟩ := g1wd_conjKer_exists A G hconj (g1wdPt i α hy hs).T.subtypeL
    Subtype.val_injective hN₀ (g1wdPt j α hy' hs').T.subtypeL Subtype.val_injective hN₁
    (g1wdKer n v)
  replace k1 : ((g1wdKer n v).1 : (Fin 4 → ℝ) × (Fin n → ℝ)) =
      (w.1.1 : (Fin 4 → ℝ) × (Fin n → ℝ)) := k1
  have k2 : (w.1.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1 = 0 :=
    (congrArg Prod.fst k1).symm.trans (mem_kerOp_g1wdT.1 (g1wdKer n v).2)
  refine Subtype.ext (k3.trans ((hAv w.1).trans (Eq.trans ?_ k1.symm)))
  exact Prod.ext ((congrArg D k2).trans ((map_zero D).trans k2.symm)) rfl

/-- **The conjugate linearization.**  For the tangent map `A = D ⊕ 1` and the fibre map `l` the
operator `L₀ = G⁻¹ L₁ A` reads `l⁻¹ D` if `L₁` reads the identity. -/
theorem reads_conj {l : ℂ} (hl0 : l ≠ 0)
    (hAv : ∀ v, ((A v).1 : (Fin 4 → ℝ) × (Fin n → ℝ)) =
      (D (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1, (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).2))
    (hGk : ∀ k, g1wdPtK j α hy' hs' (G k) = g1wDg l l (g1wdPtK i α hy hs k))
    {L₀ : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K}
    {L₁ : ↥(g1wdPt j α hy' hs').T →L[ℝ] ↥(g1wdPt j α hy' hs').K}
    (hconj : ∀ v, L₁ (A v) = G (L₀ v)) (h₁ : G1wReads L₁ LinearMap.id) :
    G1wReads L₀ (g1wdGam l D) := by
  intro v
  have k1 := (hGk (L₀ v)).symm.trans
    ((congrArg (g1wdPtK j α hy' hs') (hconj v).symm).trans (h₁ (A v)))
  have k2 : ((A v).1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1 =
      D (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1 := congrArg Prod.fst (hAv v)
  have k3 := congrArg (g1wDg l⁻¹ l⁻¹) (k1.trans k2)
  rw [← g1wDg_mul, inv_mul_cancel₀ hl0, g1wDg_one] at k3
  exact k3

/-- The part `D` of a tangent map `D ⊕ 1` is injective. -/
theorem injective_of_hAv
    (hAv : ∀ v, ((A v).1 : (Fin 4 → ℝ) × (Fin n → ℝ)) =
      (D (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1, (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).2))
    (u : Fin 4 → ℝ) (hu : D u = 0) : u = 0 := by
  let v : ↥(g1wdPt i α hy hs).T :=
    ⟨((u, 0) : (Fin 4 → ℝ) × (Fin n → ℝ)), mem_g1wdPt_T _ _ hy hs _⟩
  have k1 : A v = 0 := Subtype.ext ((hAv v).trans (Prod.ext hu rfl))
  have k2 : v = 0 := A.injective (k1.trans (map_zero A).symm)
  exact congrArg (fun w : ↥(g1wdPt i α hy hs).T => (w.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1) k2

/-- **The orientation of the kernel at the target.**  Let `o` induce the orientation of `M` through
all `Γ ⊕ 0`, `det Γ > 0`, and let `o₁` be the orientation carried by the tangent map `D ⊕ 1` and the
fibre map `l`.  Then `o₁` induces the orientation of `M` through the identity. -/
theorem orKer_carried (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) {l a : ℂ} (hl0 : l ≠ 0)
    (ha : ∀ v, g1wFst (D v) = a * g1wFst v) (hw : ∀ w, g1wSnd (D (g1wMk 0 w)) = l * w)
    (hAv : ∀ v, ((A v).1 : (Fin 4 → ℝ) × (Fin n → ℝ)) =
      (D (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1, (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).2))
    (hGk : ∀ k, g1wdPtK j α hy' hs' (G k) = g1wDg l l (g1wdPtK i α hy hs k))
    (o : (g1wdPt i α hy hs).Or (g1wFM PM) hf) (o₁ : (g1wdPt j α hy' hs').Or (g1wFM PM) hf)
    {L₁ : ↥(g1wdPt j α hy' hs').T →L[ℝ] ↥(g1wdPt j α hy' hs').K}
    (hL₁ : L₁ ∈ (g1wdPt j α hy' hs').linSet (g1wFM PM)) (h₁ : G1wReads L₁ LinearMap.id)
    (hL₀ : (G.symm : ↥(g1wdPt j α hy' hs').K →L[ℝ] ↥(g1wdPt i α hy hs).K) ∘L L₁ ∘L
      (A : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt j α hy' hs').T) ∈
        (g1wdPt i α hy hs).linSet (g1wFM PM))
    (hθ : ∀ (L : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K)
      (hL : L ∈ (g1wdPt i α hy hs).linSet (g1wFM PM)) (Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      (h : G1wReads L Γ) (hΓ : 0 < LinearMap.det Γ),
      (g1wdPt i α hy hs).orKer o hL (h.surjective hΓ.ne') (h.map_ker hΓ.ne') = g1wdθ n)
    (hor : ∀ (S : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K)
      (hS : S ∈ (g1wdPt i α hy hs).linSet (g1wFM PM)) (hSs : Surjective S)
      (hN : (LinearMap.ker (S : ↥(g1wdPt i α hy hs).T →ₗ[ℝ] ↥(g1wdPt i α hy hs).K)).map
        ((g1wdPt i α hy hs).T.subtypeL : ↥(g1wdPt i α hy hs).T →ₗ[ℝ]
          (g1wdPt i α hy hs).c.φ.model.E 0) = kerOp (g1wdT n))
      (hconj : ∀ v, L₁ (A v) = G (S v)),
      (g1wdPt j α hy' hs').orKer o₁ hL₁ (h₁.surjective g1wd_det_id_ne)
          (h₁.map_ker g1wd_det_id_ne) =
        g1wdKerMap hconj hN (h₁.map_ker g1wd_det_id_ne)
          ((g1wdPt i α hy hs).orKer o hS hSs hN)) :
    (g1wdPt j α hy' hs').orKer o₁ hL₁ (h₁.surjective g1wd_det_id_ne)
      (h₁.map_ker g1wd_det_id_ne) = g1wdθ n := by
  obtain ⟨L₀, hL₀'⟩ : ∃ L₀, L₀ = (G.symm : ↥(g1wdPt j α hy' hs').K →L[ℝ] ↥(g1wdPt i α hy hs).K) ∘L
      L₁ ∘L (A : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt j α hy' hs').T) := ⟨_, rfl⟩
  rw [← hL₀'] at hL₀
  have hconj : ∀ v, L₁ (A v) = G (L₀ v) := fun v => by
    rw [hL₀']; exact (G.apply_symm_apply _).symm
  have h₀ := reads_conj hl0 hAv hGk hconj h₁
  have hΓ := det_g1wdGam_pos hl0 ha hw (injective_of_hAv hAv)
  refine (hor L₀ hL₀ (h₀.surjective hΓ.ne') (h₀.map_ker hΓ.ne') hconj).trans ?_
  exact (congrArg (g1wdKerMap hconj _ _) (hθ L₀ hL₀ _ h₀ hΓ)).trans (g1wdθ_conjKer hAv hconj _ _)

end Kernel

/-- **The tangent and fibre maps of a morphism in the charts at its source and target**:
`(x, v) ↦ (D x, v)` with `D = (dz, dw) ↦ (a dz, conj λ dw + N(dz))`, and `conj λ`. -/
theorem exists_mor_data (α : G1wMChart PM n) (q₀ : G1wMor) (m₀ : M) (hm : m₀ ∈ α.U)
    (hs : (g1wSrc q₀, m₀) ∈ (g1wAM PM).X.PObj.smoothSet)
    (hs' : (g1wTgt q₀, m₀) ∈ (g1wAM PM).X.PObj.smoothSet)
    (hy : (g1wSrc q₀, m₀) ∈ (g1wdCh (g1wSrc q₀).1 α).φ.source)
    (hy' : (g1wTgt q₀, m₀) ∈ (g1wdCh (g1wJ q₀) α).φ.source) :
    ∃ (c : ChartPoint (g1wAM PM).B (g1wSrc q₀, m₀))
      (hc : c.c.φ.source ⊆ ((g1wAM PM).X.sheetAt (q₀, m₀)).srcSet)
      (D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (a : ℂ), (∀ v, g1wFst (D v) = a * g1wFst v) ∧
      (∀ w, g1wSnd (D (g1wMk 0 w)) = conj (g1wL q₀) * w) ∧
      (∀ v, ((((g1wAM PM).E.morIso (q₀, m₀)).morT
        (g1wdPt (g1wSrc q₀).1 α hy hs) (g1wdPt (g1wJ q₀) α hy' hs') c hc
        (EpStrongBundle.mem_tgtSet (X := (g1wAM PM).X) (σ := (q₀, m₀)) rfl)
        ((g1wAM PM).E.morIso_ϕ_eq (σ := (q₀, m₀)) rfl rfl) v).1 : (Fin 4 → ℝ) × (Fin n → ℝ)) =
        (D (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1, (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).2)) ∧
      ∀ k, g1wdPtK (g1wJ q₀) α hy' hs' (((g1wAM PM).E.morIso (q₀, m₀)).morK
        (g1wdPt (g1wSrc q₀).1 α hy hs) (g1wdPt (g1wJ q₀) α hy' hs') c hc
        (EpStrongBundle.mem_tgtSet (X := (g1wAM PM).X) (σ := (q₀, m₀)) rfl)
        ((g1wAM PM).E.morIso_ϕ_eq (σ := (q₀, m₀)) rfl rfl) k) =
        g1wDg (conj (g1wL q₀)) (conj (g1wL q₀)) (g1wdPtK (g1wSrc q₀).1 α hy hs k) := by
  obtain ⟨N, r, hN, hyN, hNs, hrs, hr0, hr⟩ := g1wd_exists_srcInv (PM := PM) q₀ m₀
  have hrel : ∀ᶠ x in 𝓝 (g1wSrc q₀).2,
      G1wRel ⟨(g1wSrc q₀).1, x⟩ (g1wJ q₀) (r ⟨(g1wSrc q₀).1, x⟩) := by
    have h1 : Continuous fun x : Fin 4 → ℝ => (((⟨(g1wSrc q₀).1, x⟩ : G1wObj), m₀) : G1wObj × M) :=
      (continuous_sigmaMk (σ := fun _ : Fin 2 => Fin 4 → ℝ)).prodMk continuous_const
    filter_upwards [(hN.preimage h1).mem_nhds hyN] with x hx
    exact (hr _ hx).choose
  obtain ⟨D, hD, ⟨a, ha⟩, hw⟩ := hasFDerivAt_g1wdFlow (hrs (g1wSrc q₀).1) hrel
  rw [← hr0]
  refine ⟨g1wdRes (g1wSrc q₀).1 α hy hs hN hyN,
    (g1wdRes_sub (g1wSrc q₀).1 α hy hs hN hyN).trans hNs, D, a, ha, hw, fun v => ?_, fun k => ?_⟩
  · refine (baseDeriv_g1wdMov α hm hs hs' hN hyN hNs hr hD _).trans ?_
    exact congrArg (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => (D u.1, u.2))
      (baseDeriv_g1wdRes (g1wSrc q₀).1 α hy hs hN hyN v.1)
  · refine (congrArg (fun u : (Fin 4 → ℝ) × (Fin 0 → ℝ) => u.1)
      (fiberMap_g1wdMov α hm hs hs' hN hyN hNs hr _)).trans ?_
    exact congrArg (fun u : (Fin 4 → ℝ) × (Fin 0 → ℝ) =>
      g1wDg (conj (r (g1wSrc q₀))) (conj (r (g1wSrc q₀))) u.1)
      (fiberMap_g1wdRes (g1wSrc q₀).1 α hy hs hN hyN k.1)

set_option maxHeartbeats 800000 in
-- the chart points at the source and at the target of the morphism are compared by unfolding
/-- **A morphism carries the complex orientation at its source to the complex orientation at its
target.** -/
theorem orMor_eq_of_isG1wComplexAt (q₀ : G1wMor) (m₀ : M)
    (hs : (g1wSrc q₀, m₀) ∈ (g1wAM PM).X.PObj.smoothSet)
    (hs' : (g1wTgt q₀, m₀) ∈ (g1wAM PM).X.PObj.smoothSet)
    {o : Orx (g1wFM PM) hF.2 (g1wSrc q₀, m₀) hs} {o' : Orx (g1wFM PM) hF.2 (g1wTgt q₀, m₀) hs'}
    (ho : IsG1wComplexAt 𝒪 hF.2 o) (ho' : IsG1wComplexAt 𝒪 hF.2 o') :
    (g1wAM PM).E.orMor hF hsec (q₀, m₀) rfl rfl hs hs' o = o' := by
  have hm := 𝒪.mem_ix m₀
  have hy : (g1wSrc q₀, m₀) ∈ (g1wdCh (g1wSrc q₀).1 (𝒪.ch (𝒪.ix m₀))).φ.source :=
    mem_g1wdCh.2 ⟨rfl, hm⟩
  have hy' : (g1wTgt q₀, m₀) ∈ (g1wdCh (g1wJ q₀) (𝒪.ch (𝒪.ix m₀))).φ.source :=
    mem_g1wdCh.2 ⟨rfl, hm⟩
  obtain ⟨c, hc, D, a, ha, hw, hAv, hGk⟩ :=
    exists_mor_data (𝒪.ch (𝒪.ix m₀)) q₀ m₀ hm hs hs' hy hy'
  have hlin := (g1wAM PM).E.linSet_pullPt_mor hF hsec (q₀, m₀) rfl rfl c hc hs hs'
  have hl0 : conj (g1wL q₀) ≠ 0 := (map_ne_zero _).2 (g1wL_ne_zero q₀)
  have e1 := g1wd_toChartOr_orMor (g1wAM PM).E hF hsec (q₀, m₀) rfl rfl hs hs' o _ _
    (isChart_g1wdCh (g1wSrc q₀).1 (𝒪.ch (𝒪.ix m₀))) (isChart_g1wdCh (g1wJ q₀) (𝒪.ch (𝒪.ix m₀)))
    hy hy' c hc
  -- a linearization at the target which is the identity of `ℂ²`, and its conjugate
  obtain ⟨L₁, hL₁, h₁⟩ := exists_reads_id hy' hs' hF.2
  have hL₀ := StrongBundle.LocalIso.morT_mem hF.2 (q := g1wdPt (g1wSrc q₀).1 _ hy hs) hlin hs hs'
    L₁ hL₁
  have h3 := orKer_carried hF.2 hl0 ha hw hAv hGk
    (toChartOr hF.2 hs _ (isChart_g1wdCh (g1wSrc q₀).1 (𝒪.ch (𝒪.ix m₀))) hy o) _ hL₁ h₁ hL₀
    (fun L hL Γ h hΓ => ho.orKer_eq (a := 𝒪.ix m₀) (ha := hm) hL h hΓ)
    (fun S hS hSs hN hconj => g1wd_orKer_orVia ((g1wAM PM).E.morIso (q₀, m₀)) hF.2
      (g1wdPt (g1wSrc q₀).1 _ hy hs) (g1wdPt (g1wJ q₀) _ hy' hs') c hc
      (EpStrongBundle.mem_tgtSet (X := (g1wAM PM).X) (σ := (q₀, m₀)) rfl)
      ((g1wAM PM).E.morIso_ϕ_eq (σ := (q₀, m₀)) rfl rfl) hlin hs hs' _ hS hSs
      hL₁ (h₁.surjective g1wd_det_id_ne) hconj hN (h₁.map_ker g1wd_det_id_ne))
  have hd1 : 0 < LinearMap.det (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    rw [LinearMap.det_id]; exact one_pos
  exact ho'.eq_of_orKer (a := 𝒪.ix m₀) (ha := hm) hL₁ h₁ hd1
    ((congrArg (fun t => (g1wdPt (g1wJ q₀) (𝒪.ch (𝒪.ix m₀)) hy' hs').orKer t hL₁
      (h₁.surjective hd1.ne') (h₁.map_ker hd1.ne')) e1).trans h3)

/-- **The complex orientation is invariant under the morphisms** (the invariance clause of
Definition 12.5.4). -/
theorem isOrInvariant_of_isG1wComplex
    {o : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hF.2 y hy}
    (ho : IsG1wComplex 𝒪 hF.2 o) : (g1wAM PM).E.IsOrInvariant hF hsec o := by
  refine ((g1wAM PM).E.isOrInvariant_iff_forall_isOrInvariantAt hF hsec).2 ?_
  rintro ⟨q₀, m₀⟩ hs hs'
  exact orMor_eq_of_isG1wComplexAt hF hsec q₀ m₀ hs hs' (ho _ hs) (ho _ hs')

end Inv

end GWMemoir
