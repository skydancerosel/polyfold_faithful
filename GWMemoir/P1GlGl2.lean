import GWMemoir.P1GlGl1
import GWMemoir.P1SmSm

/-!
# The large smooth models of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: smooth parametrizations of any radius

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and
`Q = ℙ¹ = S²`.

The smooth chart `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))` lives on `O_r = Conf₃ × (H₀ ∩ B_r)`
with `r ≤ p1SmRad`: below that radius `M_p ∘ ex_id(ξ)` has area `≥ 0` pointwise, so it is a
stable map (`GWMemoir.P1SmArea`).  The glued maps of the nodal charts at `a ≠ 0` need not be
close to a Möbius map in the norm of `H₀` (a constant ghost part read on `S²`), so they are not
objects of `Ψ_sm`.  They can still be read on `S²`: the domain `S_a` with its three marked points
is isomorphic to `sphere3`, and the glued map becomes `M_p ∘ ex_id(ξ)` with `ξ ∈ H₀` of some
norm.

The **large smooth model of radius `R`** is the M-polyfold `O_R = Conf₃ × (H₀ ∩ B_R)`
(`p1SmPoly`, any `R > 0`) with the representation `p1ggSmRep R α z`: there is an isomorphism of
the domain of `α` with `sphere3` carrying `α.u` to `M_p ∘ ex_id(ξ)`, `z = (p, ξ)`.  No stable map
is attached to `z`, so no condition on the area and no bound on `R` is needed.

* **`p1gg_smRep_uniq`**: isomorphic stable maps are represented at the same point
  (`p1Sm_iso_eq`: `M_p ∘ ex_id(ξ)` determines `(p, ξ)` with no smallness);
* **`p1gg_smRep_iso`**: two stable maps represented at the same point are isomorphic;
* `p1gg_smRep_tau`: the representation is compatible with the change of radius `p1ssTau`;
* **`p1gg_smLocChart_radius`**: a local chart into `O_R` at `q` is one into `O_{R'}` when the
  image of `q` has `‖ξ‖ < R'`;
* `P1ggSmChartAt Ψ q`: `Ψ` has a local chart at `q` into the large smooth model of some radius;
* **`p1gg_locAt_of_smCharts`**: if `Ψ₂` has a trivial group, `q` is in the overlap of `Ψ₁` with
  `Ψ₂`, and `P1ggSmChartAt Ψ₁ q`, `P1ggSmChartAt Ψ₂ (τ q)`, then `τ = p1nstTau Ψ₁ Ψ₂` is an
  sc-diffeomorphism of a neighbourhood of `q` onto its image.
* **`p1gg_smRep_smStableMap`**: the object `Ψ_sm(p, ξ)` of the smooth chart is represented at
  `(p, ξ)` in every large model of radius `R > ‖ξ‖`; **`p1gg_smLocChart_of_chartTo`**: a chart
  map `Ψ → Ψ₀` into a uniformizer `Ψ₀` whose objects are represented at its points gives
  `P1ggSmChartAt Ψ q` on its domain.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

section Model

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {d : ℝ}

/-- **The representation in the large smooth model of radius `R`**: `α` is represented at
`z = (p, ξ) ∈ O_R` if a domain isomorphism `φ : dom α ≅ sphere3` carries `α.u` to
`M_p ∘ ex_id(ξ)`. -/
def p1ggSmRep (R : ℝ) (α : StableMap omS2 3 3 d) (z : p1SmO hAs δs h0s hmonos R) : Prop :=
  ∃ φ : α.dom.Iso sphere3, ∀ x,
    p1SmU hAs δs h0s hmonos z.1 (p1ssXi hAs δs h0s hmonos z) (φ.φ x) = α.u x

variable {hAs δs h0s hmonos}

/-- **Isomorphic stable maps are represented at the same point** of `O_R`. -/
theorem p1gg_smRep_uniq (R : ℝ) :
    P1ggRepUniq (p1ggSmRep (d := d) hAs δs h0s hmonos R) := by
  rintro α β z z' ⟨F⟩ ⟨φ, hφ⟩ ⟨φ', hφ'⟩
  let f : sphere3.Iso sphere3 := φ.symm.trans (F.φ.trans φ')
  have hf : ∀ y, p1SmU hAs δs h0s hmonos z'.1 (p1ssXi hAs δs h0s hmonos z') (f.φ y) =
      p1SmU hAs δs h0s hmonos z.1 (p1ssXi hAs δs h0s hmonos z) y := fun y => by
    change p1SmU hAs δs h0s hmonos z'.1 (p1ssXi hAs δs h0s hmonos z')
      (φ'.φ (F.φ.φ (φ.symm.φ y))) = _
    rw [hφ', F.comm, ← hφ, NodalSurface.Iso.apply_symm_apply]
  obtain ⟨-, hp, hξ⟩ := p1Sm_iso_eq hAs δs h0s hmonos f hf
  exact Prod.ext hp (ULift.ext _ _ (Subtype.ext hξ))

/-- **Two stable maps represented at the same point are isomorphic.** -/
theorem p1gg_smRep_iso (R : ℝ) :
    P1ggRepIso (p1ggSmRep (d := d) hAs δs h0s hmonos R) := by
  rintro α β z ⟨φ, hφ⟩ ⟨φ', hφ'⟩
  refine ⟨⟨φ.trans φ'.symm, fun x => ?_⟩⟩
  change β.u (φ'.symm.φ (φ.φ x)) = α.u x
  rw [← hφ', NodalSurface.Iso.apply_symm_apply, hφ]

/-- **The representation and the change of radius**: if `α` is represented at `z ∈ O_R` and
`‖ξ_z‖ < R'`, it is represented at `p1ssTau R' z ∈ O_{R'}`. -/
theorem p1gg_smRep_tau {R R' : ℝ} (hR' : 0 < R') {α : StableMap omS2 3 3 d}
    {z : p1SmO hAs δs h0s hmonos R} (hz : z ∈ p1ssV hAs δs h0s hmonos R R')
    (h : p1ggSmRep hAs δs h0s hmonos R α z) :
    p1ggSmRep hAs δs h0s hmonos R' α (p1ssTau hAs δs h0s hmonos R' hR' z) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun x => ?_⟩
  rw [p1ssTau_fst, p1ssTau_xi hz]
  exact hφ x

/-- **A local chart of `Ψ` into the large smooth model of radius `R`** at `q`. -/
def P1ggSmLocChart {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (Φ : (t4gCat Ob haut).Uniformizer) {R : ℝ} (hR : 0 < R) (q : Φ.O) : Prop :=
  haveI := p1SmO_paracompact hAs δs h0s hmonos hR
  P1ggLocChart Φ (p1SmPoly hAs δs h0s hmonos hR) (p1ggSmRep hAs δs h0s hmonos R) q

/-- **`Ψ` has a local chart at `q` into the large smooth model of some radius.** -/
def P1ggSmChartAt {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (Φ : (t4gCat Ob haut).Uniformizer) (q : Φ.O) : Prop :=
  ∃ (R : ℝ) (hR : 0 < R), P1ggSmLocChart (hAs := hAs) (δs := δs) (h0s := h0s)
    (hmonos := hmonos) Φ hR q

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The change of radius of a local chart**: a local chart into `O_R` at `q` whose value at
`q` has `‖ξ‖ < R'` gives a local chart into `O_{R'}` at `q` (composition with `p1ssTau`). -/
theorem p1gg_smLocChart_radius {Φ : (t4gCat Ob haut).Uniformizer} {R R' : ℝ} (hR : 0 < R)
    (hR' : 0 < R') {q : Φ.O} {W : Set Φ.O} {τ₀ : Φ.O → p1SmO hAs δs h0s hmonos R}
    {g₀ : p1SmO hAs δs h0s hmonos R → Φ.O} (hqW : q ∈ W)
    (hd : haveI := p1SmO_paracompact hAs δs h0s hmonos hR
      Φ.P.IsScDiffeoOn (p1SmPoly hAs δs h0s hmonos hR) τ₀ g₀ W (τ₀ '' W))
    (hr : ∀ q' ∈ W, p1ggSmRep hAs δs h0s hmonos R (Φ.obj q').1 (τ₀ q'))
    (hq : τ₀ q ∈ p1ssV hAs δs h0s hmonos R R') :
    P1ggSmLocChart (hAs := hAs) (δs := δs) (h0s := h0s) (hmonos := hmonos) Φ hR' q := by
  have := p1SmO_paracompact hAs δs h0s hmonos hR
  have := p1SmO_paracompact hAs δs h0s hmonos hR'
  set W' := W ∩ τ₀ ⁻¹' p1ssV hAs δs h0s hmonos R R' with hW'
  have hW'o : IsOpen W' := hd.isScSmoothOn.continuousOn.isOpen_inter_preimage
    hd.isOpen_source (isOpen_p1ssV R R')
  have hd₁ := hd.restrict hW'o inter_subset_left
  set Y := τ₀ '' W ∩ g₀ ⁻¹' W' with hY
  have hYo : IsOpen Y :=
    hd.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hd.isOpen_target hW'o
  have hYsub : Y ⊆ p1ssV hAs δs h0s hmonos R R' := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hy.1
    have h1 := hy.2
    rw [mem_preimage, hd.left_inv p hp] at h1
    exact h1.2
  have hd₂ := (p1ssTau_isScDiffeoOn (hA := hAs) (δ := δs) (h0 := h0s) (hmono := hmonos)
    hR hR').restrict hYo hYsub
  have hc := hd₂.comp hd₁
  refine ⟨W', p1ssTau hAs δs h0s hmonos R' hR' ∘ τ₀, g₀ ∘ p1ssTau hAs δs h0s hmonos R hR,
    ⟨hqW, hq⟩, ?_, fun q' hq' => p1gg_smRep_tau hR' hq'.2 (hr q' hq'.1)⟩
  rw [hc.image_eq]
  exact hc

/-- **Two local charts into the large smooth models give the local form of `τ`**: the radius is
raised to the larger one (`p1gg_smLocChart_radius`) and `p1gg_locAt_of_charts` applies. -/
theorem p1gg_locAt_of_smCharts {Φ₁ Φ₂ : (t4gCat Ob haut).Uniformizer} [Nonempty Φ₂.O]
    [Subsingleton Φ₂.G] {q : Φ₁.O} (hq : q ∈ p1nstV Φ₁ Φ₂)
    (H₁ : P1ggSmChartAt (hAs := hAs) (δs := δs) (h0s := h0s) (hmonos := hmonos) Φ₁ q)
    (H₂ : P1ggSmChartAt (hAs := hAs) (δs := δs) (h0s := h0s) (hmonos := hmonos) Φ₂
      (p1nstTau Φ₁ Φ₂ q)) :
    ∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧ W ⊆ p1nstV Φ₁ Φ₂ ∧
      Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W) := by
  obtain ⟨R₁, hR₁, W₁, τ₁, g₁, hq₁, hd₁, hr₁⟩ := H₁
  obtain ⟨R₂, hR₂, W₂, τ₂, g₂, hq₂, hd₂, hr₂⟩ := H₂
  set R := max R₁ R₂
  have hR : 0 < R := lt_max_of_lt_left hR₁
  have := p1SmO_paracompact hAs δs h0s hmonos hR
  have c₁ := p1gg_smLocChart_radius hR₁ hR hq₁ hd₁ hr₁
    (lt_of_lt_of_le (p1ss_xi_lt _) (le_max_left _ _))
  have c₂ := p1gg_smLocChart_radius hR₂ hR hq₂ hd₂ hr₂
    (lt_of_lt_of_le (p1ss_xi_lt _) (le_max_right _ _))
  exact p1gg_locAt_of_charts (p1gg_smRep_uniq R) (p1gg_smRep_iso R) hq c₁ c₂

/-- **`P1gScLocOff Ψ₁ Ψ₂ V₁` through the large smooth models**: the local form at the overlap
points of a set `N` (off `V₁`), and local charts into large smooth models at the other overlap
points off `V₁` and at their partners. -/
theorem p1gg_scLocOff_of_smCharts {Φ₁ Φ₂ : (t4gCat Ob haut).Uniformizer} [Nonempty Φ₂.O]
    [Subsingleton Φ₂.G] {V₁ N : Set Φ₁.O}
    (hN : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → q ∈ N → ∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧
      W ⊆ p1nstV Φ₁ Φ₂ ∧ Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W))
    (H₁ : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → q ∉ N →
      P1ggSmChartAt (hAs := hAs) (δs := δs) (h0s := h0s) (hmonos := hmonos) Φ₁ q)
    (H₂ : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → q ∉ N →
      P1ggSmChartAt (hAs := hAs) (δs := δs) (h0s := h0s) (hmonos := hmonos) Φ₂
        (p1nstTau Φ₁ Φ₂ q)) :
    P1gScLocOff Φ₁ Φ₂ V₁ := fun q hq hV => by
  by_cases hqN : q ∈ N
  · exact hN q hq hV hqN
  · exact p1gg_locAt_of_smCharts hq (H₁ q hq hV hqN) (H₂ q hq hV hqN)

/-! ## The smooth chart in the large models -/

/-- **The object `Ψ_sm(p, ξ)` is represented at `(p, ξ)`** in the large model of radius `R > ‖ξ‖`
(through `p1ssTau`), with the identity of `sphere3`. -/
theorem p1gg_smRep_smStableMap {r R : ℝ} (hrR : r ≤ p1SmRad hAs δs h0s hmonos) (hR : 0 < R)
    (z : p1SmO hAs δs h0s hmonos r) (hz : z ∈ p1ssV hAs δs h0s hmonos r R) :
    p1ggSmRep hAs δs h0s hmonos R
      (p1SmStableMap hAs δs h0s hmonos z.1 z.2.down.1 (p1SmB_lt hAs δs h0s hmonos hrR z.2.down) d)
      (p1ssTau hAs δs h0s hmonos R hR z) :=
  p1gg_smRep_tau hR hz ⟨NodalSurface.Iso.refl _, fun _ => rfl⟩

end Model

end GWMemoir
