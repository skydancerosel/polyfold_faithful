import GWMemoir.General.ExponentialSection
import GWMemoir.General.ExponentialNeighbourhoods
import GWMemoir.General.SectionConstraints

/-!
# The section between two nearby maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 67: if `u'` is a smooth map
close to `u`, then `u = exp_{u'}(η)` for a small section `η` of `(u')^*TQ`.

`L` is a local addition on `Q` (the exponential map) and `ρ` a uniform radius for it, so that
`ρ.log (q, q')` is the short vector at `q` with the end point `q'`.

* `HolAtlas.IsTight A w`: `w` maps the closures of the discs of the atlas `A` into the charts of `Q`
  chosen for them; `HolAtlas.along`: `A` is then an atlas along `w`, with the same discs and charts;
  **`exists_tight`**: every map has a separated atlas which is tight for it.
* `logSec ρ w w'`: the section `z ↦ ρ.log (w(z), w'(z))` along `w`; `expMap_logSec`:
  `exp_w(logSec ρ w w') = w'`; `secClass_logSec`: it is of class `(k, δ)` if `w` and `w'` are.
* `nearMap ρ ψ`, `(a, b, c) ↦ Φ(a, b, c)`: in the chart `ψ`, the vector from `exp(a, b)` to
  `exp(a, c)`; `contDiffOn_nearMap`, `nearMap_diag`: `Φ` is smooth, `Φ(a, b, b) = 0`;
  **`rd_logSec`**: the reading of the section between `exp_u(η)` and `exp_u(ζ)`.
* `contMDiff_expMap`: `exp_u(η)` is smooth if `u` and `η` are.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u w w' : X.S → Q}

/-! ## 1. One atlas for nearby maps -/

namespace HolAtlas

/-- The map `w` sends the closures of the discs into the charts of `Q` chosen for them. -/
structure IsTight (A : HolAtlas (E := E) X u) (w : X.S → Q) : Prop where
  disc : ∀ i, ∀ y ∈ closure (A.disc i).source, w y ∈ (A.discQ i).source
  neck : ∀ x, ∀ y ∈ closure (A.neck x).source, w y ∈ (A.neckQ x).source

/-- **The atlas `A` as an atlas along another map**, with the same discs and charts. -/
def along (A : HolAtlas (E := E) X u) (h : A.IsTight w) : HolAtlas (E := E) X w where
  ι := A.ι
  disc := A.disc
  disc_hol := A.disc_hol
  disc_target := A.disc_target
  disc_avoid := A.disc_avoid
  discQ := A.discQ
  discQ_mem := A.discQ_mem
  disc_image := fun i y hy => h.disc i y (subset_closure hy)
  neck := A.neck
  neck_hol := A.neck_hol
  neck_mem := A.neck_mem
  neck_zero := A.neck_zero
  neck_target := A.neck_target
  neckQ := A.neckQ
  neckQ_mem := A.neckQ_mem
  neck_image := fun x y hy => h.neck x y (subset_closure hy)
  neckQ_pair := A.neckQ_pair
  cover := A.cover

lemma IsSeparated.along {A : HolAtlas (E := E) X u} (hA : A.IsSeparated) (h : A.IsTight w) :
    (A.along h).IsSeparated := hA

/-- **Every continuous map has a separated atlas which is tight for it.** -/
theorem exists_tight [T2Space Q] [LocallyCompactSpace Q] (hu : Continuous u)
    (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    ∃ A : HolAtlas (E := E) X u, A.IsSeparated ∧ A.IsTight u := by
  choose W hW1 hW2 hW3 using fun y : X.S => exists_mem_nhds_isClosed_subset
    (((chartAt E (u y)).open_source.preimage hu).mem_nhds (mem_chart_source E (u y)))
  obtain ⟨A, hA, h1, h2⟩ := exists_separated (E := E) hu hn W hW1
  refine ⟨A, hA, fun i y hy => ?_, fun x y hy => ?_⟩
  · obtain ⟨z, -, hz, hzW⟩ := h2 i
    rw [hz]
    exact hW3 z (closure_minimal hzW (hW2 z) hy)
  · rw [(h1 x).1]
    exact hW3 x.1 (closure_minimal (h1 x).2 (hW2 x.1) hy)

end HolAtlas

/-! ## 2. The section between two maps -/

variable {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)

/-- **The section `η` along `w` with `exp_w(η) = w'`**, for `w'` close to `w`. -/
def logSec (w w' : X.S → Q) : Section E X := fun z => ((ρ.log (w z, w' z)).2 : E)

variable {ρ}

lemma vecAt_logSec {z : X.S} (hz : (w z, w' z) ∈ ρ.pair.target) :
    vecAt w (logSec ρ w w') z = ρ.log (w z, w' z) :=
  Bundle.TotalSpace.ext (ρ.log_proj hz).symm HEq.rfl

lemma inDomain_logSec (h : ∀ z, (w z, w' z) ∈ ρ.pair.target) :
    InDomain L w (logSec ρ w w') := fun z => by
  rw [vecAt_logSec (h z)]
  exact ρ.subset _ (ρ.metricNorm_log (h z))

/-- `exp_w(η) = w'`. -/
theorem expMap_logSec (h : ∀ z, (w z, w' z) ∈ ρ.pair.target) :
    expMap L w (logSec ρ w w') = w' := funext fun z => by
  rw [expMap, vecAt_logSec (h z)]
  exact ρ.ex_log (h z)

lemma isMatching_logSec (h : ∀ x y, s(x, y) ∈ X.nodes → w x = w y)
    (h' : ∀ x y, s(x, y) ∈ X.nodes → w' x = w' y) : IsMatchingSection X (logSec ρ w w') :=
  fun x y hxy => by
    have h1 : (w x, w' x) = (w y, w' y) := by rw [h x y hxy, h' x y hxy]
    exact congrArg (fun q : Q × Q => ((ρ.log q).2 : E)) h1

/-- **The section between two maps of class `(k, δ)` is of class `(k, δ)`.** -/
theorem secClass_logSec {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) (hw : MapClass (E := E) k δ w)
    (hw' : MapClass (E := E) k δ w') (h : ∀ z, (w z, w' z) ∈ ρ.pair.target) :
    SecClass k δ w (logSec ρ w w') := fun y => by
  set e := chartAt E (w y)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem (w y)
  have hy : w y ∈ e.source := mem_chart_source E (w y)
  set e' := chartAt E (w' y)
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem (w' y)
  have hy' : w' y ∈ e'.source := mem_chart_source E (w' y)
  refine ⟨e, he, hy, ?_⟩
  have h1 : PtClass k δ (fun z => (e (w z), e' (w' z))) y :=
    (hw.read hk he hy).pair (hw'.read hk he' hy')
  have h2 : ∀ᶠ x in 𝓝 (e (w y), e' (w' y)),
      ContDiffAt ℝ ∞ (fun x : E × E => vecCoord e (ρ.log (e.symm x.1, e'.symm x.2))) x := by
    have ht1 : e (w y) ∈ e.target := e.map_source hy
    have ht2 : e' (w' y) ∈ e'.target := e'.map_source hy'
    have hc : ContinuousAt (fun x : E × E => (e.symm x.1, e'.symm x.2)) (e (w y), e' (w' y)) :=
      (ContinuousAt.comp (f := fun x : E × E => x.1) (g := e.symm)
        (e.continuousAt_symm ht1) continuousAt_fst).prodMk
        (ContinuousAt.comp (f := fun x : E × E => x.2) (g := e'.symm)
          (e'.continuousAt_symm ht2) continuousAt_snd)
    have h3 : (e.symm (e (w y)), e'.symm (e' (w' y))) = (w y, w' y) := by
      rw [e.left_inv hy, e'.left_inv hy']
    filter_upwards [(e.open_target.prod e'.open_target).mem_nhds ⟨ht1, ht2⟩,
      hc.preimage_mem_nhds (ρ.pair.open_target.mem_nhds (by rw [h3]; exact h y))] with x hx hx'
    have h4 : ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun x : E × E => (e.symm x.1, e'.symm x.2)) x :=
      (ContMDiffAt.comp (g := e.symm) (f := fun x : E × E => x.1) x
        (contMDiffAt_symm_of_mem_maximalAtlas he hx.1) contDiff_fst.contMDiff.contMDiffAt).prodMk
        (ContMDiffAt.comp (g := e'.symm) (f := fun x : E × E => x.2) x
          (contMDiffAt_symm_of_mem_maximalAtlas he' hx.2) contDiff_snd.contMDiff.contMDiffAt)
    have h5 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (vecCoord e)
        (ρ.log (e.symm x.1, e'.symm x.2)) :=
      (contMDiffOn_vecCoord he).contMDiffAt ((isOpen_over e).mem_nhds (by
        change (ρ.log _).proj ∈ e.source
        rw [ρ.log_proj hx']; exact e.map_target hx.1))
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := vecCoord e) x h5
      (ContMDiffAt.comp (g := ρ.log) x (ρ.contMDiffAt_log hx') h4))
  refine (h1.comp hk h2).congr ?_
  filter_upwards [hw.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy),
    hw'.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz hz'
  rw [e.left_inv hz, e'.left_inv hz', ← vecAt_logSec (h z)]
  rfl

/-! ## 3. The reading of the section between two exponentials -/

section Near

variable (ρ) (ψ : OpenPartialHomeomorph Q E)

/-- The vector of `TQ` with the coordinates `(a, b)` in the chart `ψ`. -/
def vecOf (z : E × E) : TangentBundle 𝓘(ℝ, E) Q := ⟨ψ.symm z.1, dchartSymm ψ z.1 z.2⟩

/-- **The vector from `exp(a, b)` to `exp(a, c)`**, in the chart `ψ`. -/
def nearMap (x : E × E × E) : E :=
  vecCoord ψ (ρ.log (L.ex (vecOf ψ (x.1, x.2.1)), L.ex (vecOf ψ (x.1, x.2.2))))

/-- The set on which `nearMap` is defined. -/
def nearDom : Set (E × E × E) :=
  {x | x.1 ∈ ψ.target ∧ vecOf ψ (x.1, x.2.1) ∈ L.O ∧ vecOf ψ (x.1, x.2.2) ∈ L.O ∧
    (L.ex (vecOf ψ (x.1, x.2.1)), L.ex (vecOf ψ (x.1, x.2.2))) ∈ ρ.pair.target ∧
      L.ex (vecOf ψ (x.1, x.2.1)) ∈ ψ.source}

variable {ψ}

lemma contMDiffOn_vecOf (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ (vecOf ψ) (ψ.target ×ˢ univ) :=
  contMDiffOn_tangentSymm hψ

/-- The two end points `exp(a, b)`, `exp(a, c)`. -/
lemma contMDiffAt_ends (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {x : E × E × E}
    (h1 : x.1 ∈ ψ.target) (h2 : vecOf ψ (x.1, x.2.1) ∈ L.O) (h3 : vecOf ψ (x.1, x.2.2) ∈ L.O) :
    ContMDiffAt 𝓘(ℝ, E × E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun x : E × E × E =>
      (L.ex (vecOf ψ (x.1, x.2.1)), L.ex (vecOf ψ (x.1, x.2.2)))) x := by
  have hv : ∀ {f : E × E × E → E × E}, ContDiff ℝ ∞ f → (f x).1 ∈ ψ.target → vecOf ψ (f x) ∈ L.O →
      ContMDiffAt 𝓘(ℝ, E × E × E) 𝓘(ℝ, E) ∞ (fun x => L.ex (vecOf ψ (f x))) x := by
    intro f hf ht hO
    exact ContMDiffAt.comp (g := L.ex) x (L.smooth.contMDiffAt (L.isOpen.mem_nhds hO))
      (ContMDiffAt.comp (g := vecOf ψ) x ((contMDiffOn_vecOf hψ).contMDiffAt
        ((ψ.open_target.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)) hf.contMDiff.contMDiffAt)
  exact (hv (f := fun x => (x.1, x.2.1)) (by fun_prop) h1 h2).prodMk
    (hv (f := fun x => (x.1, x.2.2)) (by fun_prop) h1 h3)

lemma isOpen_nearDom (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) : IsOpen (nearDom ρ ψ) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h1, h2, h3, h4, h5⟩
  have hv : ∀ {f : E × E × E → E × E}, Continuous f → (f x).1 ∈ ψ.target →
      ContinuousAt (fun x => vecOf ψ (f x)) x := fun {f} hf ht =>
    ContinuousAt.comp (g := vecOf ψ) (((contMDiffOn_vecOf hψ).continuousOn).continuousAt
      ((ψ.open_target.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)) hf.continuousAt
  have hc := (contMDiffAt_ends hψ h1 h2 h3).continuousAt
  filter_upwards [continuousAt_fst.preimage_mem_nhds (ψ.open_target.mem_nhds h1),
    (hv (f := fun x => (x.1, x.2.1)) (by fun_prop) h1).preimage_mem_nhds (L.isOpen.mem_nhds h2),
    (hv (f := fun x => (x.1, x.2.2)) (by fun_prop) h1).preimage_mem_nhds (L.isOpen.mem_nhds h3),
    hc.preimage_mem_nhds (ρ.pair.open_target.mem_nhds h4),
    hc.fst.preimage_mem_nhds (ψ.open_source.mem_nhds h5)] with y h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **`Φ` is smooth.** -/
theorem contDiffOn_nearMap (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    ContDiffOn ℝ ∞ (nearMap ρ ψ) (nearDom ρ ψ) := by
  rintro x ⟨h1, h2, h3, h4, h5⟩
  have h6 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (vecCoord ψ)
      (ρ.log (L.ex (vecOf ψ (x.1, x.2.1)), L.ex (vecOf ψ (x.1, x.2.2)))) :=
    (contMDiffOn_vecCoord hψ).contMDiffAt ((isOpen_over ψ).mem_nhds (by
      change (ρ.log _).proj ∈ ψ.source
      rw [ρ.log_proj h4]; exact h5))
  exact (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := vecCoord ψ) x h6
    (ContMDiffAt.comp (g := ρ.log) x (ρ.contMDiffAt_log h4)
      (contMDiffAt_ends hψ h1 h2 h3)))).contDiffWithinAt

/-- `Φ(a, b, b) = 0`. -/
lemma nearMap_diag (a b : E) : nearMap ρ ψ (a, b, b) = 0 := by
  simp only [nearMap, ρ.log_self]
  exact map_zero (dchart ψ _)

variable {ρ}

lemma vecOf_read (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {η : Section E X} {y : X.S}
    (hy : u y ∈ ψ.source) : vecOf ψ (ψ (u y), rd ψ (u y) (η y)) = vecAt u η y :=
  (tangentChart ψ hψ).left_inv (x := vecAt u η y) hy

/-- **The section between `exp_u(η)` and `exp_u(ζ)`, read in the chart `ψ`.** -/
theorem rd_logSec (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {η ζ : Section E X} {y : X.S}
    (hy : u y ∈ ψ.source) (h : (expMap L u η y, expMap L u ζ y) ∈ ρ.pair.target) :
    rd ψ (expMap L u η y) (logSec ρ (expMap L u η) (expMap L u ζ) y) =
      nearMap ρ ψ (ψ (u y), rd ψ (u y) (η y), rd ψ (u y) (ζ y)) := by
  simp only [nearMap, vecOf_read hψ hy]
  change _ = vecCoord ψ (ρ.log (expMap L u η y, expMap L u ζ y))
  rw [← vecAt_logSec h]
  rfl

lemma mem_nearDom (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {η ζ : Section E X} {y : X.S}
    (hy : u y ∈ ψ.source) (hη : vecAt u η y ∈ L.O) (hζ : vecAt u ζ y ∈ L.O)
    (h : (expMap L u η y, expMap L u ζ y) ∈ ρ.pair.target) (h' : expMap L u η y ∈ ψ.source) :
    (ψ (u y), rd ψ (u y) (η y), rd ψ (u y) (ζ y)) ∈ nearDom ρ ψ := by
  refine ⟨ψ.map_source hy, ?_, ?_, ?_, ?_⟩ <;> simp only [vecOf_read hψ hy]
  exacts [hη, hζ, h, h']

end Near

/-! ## 4. Smoothness of `exp_u(η)` -/

/-- **`exp_u(η)` is smooth** if `u` and `η` are. -/
theorem contMDiff_expMap (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {η : Section E X}
    (hη : IsSmoothSection u η) (hO : InDomain L u η) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap L u η) := fun y => by
  set ψ := chartAt E (u y)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem (u y)
  have hy : u y ∈ ψ.source := mem_chart_source E (u y)
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E × E) ∞ (fun z => (ψ (u z), rd ψ (u z) (η z))) y :=
    (ContMDiffAt.comp (g := ψ) y (contMDiffAt_of_mem_maximalAtlas hψ hy)
      hu.contMDiffAt).prodMk_space (hη.read hu hψ hy)
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞
      (fun z => L.ex (vecOf ψ (ψ (u z), rd ψ (u z) (η z)))) y :=
    ContMDiffAt.comp (g := L.ex) y (L.smooth.contMDiffAt (L.isOpen.mem_nhds (by
      rw [vecOf_read hψ hy]; exact hO y)))
      (ContMDiffAt.comp (g := vecOf ψ) y ((contMDiffOn_vecOf hψ).contMDiffAt
        ((ψ.open_target.prod isOpen_univ).mem_nhds ⟨ψ.map_source hy, mem_univ _⟩)) h1)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hy)]
    with z hz
  rw [vecOf_read hψ hz]; rfl

end GWMemoir.General
