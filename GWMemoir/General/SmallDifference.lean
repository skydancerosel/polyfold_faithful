import GWMemoir.General.NearbySections
import GWMemoir.General.SectionComposition

/-!
# The section between two nearby exponentials is small

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 67, the paragraph before
Theorem 3.8: if `u'` is `H^{3,δ₀}`-close to `u`, then `u = exp_{u'}(η)` with a small section `η` of
`(u')^*TQ`.

Let `u₀` be a map of class `(3, δ₀)`, `A` a separated atlas along `u₀` and `ζ₀` an element of
`H^{3,δ₀}_c(S, u₀^*TQ)` with values in the domain of the exponential map, such that `A` is tight for
`exp_{u₀}(ζ₀)`.  For `ζ` near `ζ₀` the atlas `A` is an atlas along `exp_{u₀}(ζ)` as well, and in the
charts of `A` the section between `exp_{u₀}(ζ)` and `exp_{u₀}(ζ₀)` is
`Φ(ψ(u₀), Tψ(u₀) ζ, Tψ(u₀) ζ₀)`, with a smooth `Φ` which vanishes for equal arguments (`nearMap`).
So its norm tends to `0` for `ζ → ζ₀`, by the continuity of the composition with `Φ`.

* `HolAtlas.eventually_nearby`: for `ζ` near `ζ₀` the maps and sections are defined.
* `HolAtlas.exists_reading`: the smooth function `Φ` on a disc or neck.
* `HolAtlas.eventually_disc_small`, `HolAtlas.eventually_neck_small`: the blocks are small.
* **`HolAtlas.eventually_small_logSec`**: the norm of the section between `exp_{u₀}(ζ)` and
  `exp_{u₀}(ζ₀)`, in `H^{3,δ₀}_c(S, exp_{u₀}(ζ)^*TQ)`, tends to `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)

/-! ## 1. The maps `exp_u(ζ)` for `ζ` near `ζ₀` -/

section Nearby

variable (hu : Continuous u) (v₀ : A.sectionSpace δ h0 hmono)

/-- `(ζ, y) ↦ ζ(y) ∈ TQ` is continuous. -/
theorem continuousAt_vecAt (y : X.S) : ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S =>
    vecAt u (toSec hu p.1) p.2) (v₀, y) := by
  set ψ := chartAt E (u y)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem (u y)
  have hy : u y ∈ ψ.source := mem_chart_source E (u y)
  have h1 : ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S =>
      (ψ (u p.2), rd ψ (u p.2) (toSec hu p.1 p.2))) (v₀, y) :=
    (ContinuousAt.comp (f := fun p : A.sectionSpace δ h0 hmono × X.S => u p.2) (g := ψ)
      (ψ.continuousAt hy) (hu.continuousAt.comp continuousAt_snd)).prodMk
        (continuousAt_readSec hu hψ v₀ hy)
  have h2 := ContinuousAt.comp (g := vecOf ψ) (x := (v₀, y))
    ((contMDiffOn_vecOf hψ).continuousOn.continuousAt
      ((ψ.open_target.prod isOpen_univ).mem_nhds ⟨ψ.map_source hy, mem_univ _⟩)) h1
  refine h2.congr ?_
  filter_upwards [(hu.continuousAt.comp continuousAt_snd).preimage_mem_nhds
    (ψ.open_source.mem_nhds hy)] with p hp
  exact vecOf_read hψ hp

variable {v₀} (hO : InDomain L u (toSec hu v₀))

include hO in
/-- `(ζ, y) ↦ exp_{u(y)}(ζ(y))` is continuous. -/
theorem continuousAt_expMap (y : X.S) : ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S =>
    expMap L u (toSec hu p.1) p.2) (v₀, y) :=
  ContinuousAt.comp (g := L.ex) (L.smooth.continuousOn.continuousAt (L.isOpen.mem_nhds (hO y)))
    (continuousAt_vecAt hu v₀ y)

include hO in
/-- **For `ζ` near `ζ₀`** the map `exp_u(ζ)` is defined, the atlas is tight for it, and it is joined
to `exp_u(ζ₀)` by short vectors. -/
theorem eventually_nearby (hT : A.IsTight (expMap L u (toSec hu v₀))) :
    ∀ᶠ v in 𝓝 v₀, InDomain L u (toSec hu v) ∧ A.IsTight (expMap L u (toSec hu v)) ∧
      ∀ z, (expMap L u (toSec hu v) z, expMap L u (toSec hu v₀) z) ∈ ρ.pair.target := by
  have key : ∀ {Y : Set X.S} {P : A.sectionSpace δ h0 hmono → X.S → Prop}, IsClosed Y →
      (∀ y ∈ Y, ∀ᶠ p : A.sectionSpace δ h0 hmono × X.S in 𝓝 (v₀, y), P p.1 p.2) →
        ∀ᶠ v in 𝓝 v₀, ∀ y ∈ Y, P v y := fun hY h =>
    hY.isCompact.eventually_forall_of_forall_eventually h
  have hchart : ∀ {Y : Set X.S} {ψ : OpenPartialHomeomorph Q E}, IsClosed Y →
      (∀ y ∈ Y, expMap L u (toSec hu v₀) y ∈ ψ.source) →
        ∀ᶠ v in 𝓝 v₀, ∀ y ∈ Y, expMap L u (toSec hu v) y ∈ ψ.source := fun {Y ψ} hY h =>
    key hY fun y hy => (continuousAt_expMap hu hO y).preimage_mem_nhds
      (ψ.open_source.mem_nhds (h y hy))
  have h1 : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ (univ : Set X.S), vecAt u (toSec hu v) y ∈ L.O :=
    key isClosed_univ fun y _ => (continuousAt_vecAt hu v₀ y).preimage_mem_nhds
      (L.isOpen.mem_nhds (hO y))
  have h2 : ∀ᶠ v in 𝓝 v₀, ∀ i, ∀ y ∈ closure (A.disc i).source,
      expMap L u (toSec hu v) y ∈ (A.discQ i).source :=
    eventually_all.2 fun i => hchart isClosed_closure (hT.disc i)
  have h3 : ∀ᶠ v in 𝓝 v₀, ∀ x, ∀ y ∈ closure (A.neck x).source,
      expMap L u (toSec hu v) y ∈ (A.neckQ x).source :=
    eventually_all.2 fun x => hchart isClosed_closure (hT.neck x)
  have h4 : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ (univ : Set X.S),
      (expMap L u (toSec hu v) y, expMap L u (toSec hu v₀) y) ∈ ρ.pair.target :=
    key isClosed_univ fun y _ => by
      have h5 : ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S =>
          (expMap L u (toSec hu p.1) p.2, expMap L u (toSec hu v₀) p.2)) (v₀, y) :=
        (continuousAt_expMap hu hO y).prodMk
          (((continuous_expMap hu (isContSection_toSec hu v₀) hO).continuousAt).comp
            continuousAt_snd)
      exact h5.preimage_mem_nhds (ρ.pair.open_target.mem_nhds (ρ.diag_mem _))
  filter_upwards [h1, h2, h3, h4] with v k1 k2 k3 k4
  exact ⟨fun y => k1 y (mem_univ y), ⟨k2, k3⟩, fun y => k4 y (mem_univ y)⟩

/-! ## 2. The reading in one chart -/

/-- The coordinates `(ψ(u), Tψ(u) ζ, Tψ(u) ζ₀)`. -/
def tripleRead (ψ : OpenPartialHomeomorph Q E) (v₀ v : A.sectionSpace δ h0 hmono) (y : X.S) :
    E × E × E :=
  (ψ (u y), rd ψ (u y) (toSec hu v y), rd ψ (u y) (toSec hu v₀ y))

lemma continuousAt_tripleRead {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source) :
    ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S => tripleRead hu ψ v₀ p.1 p.2)
      (v₀, y) := by
  have h1 : ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S => ψ (u p.2)) (v₀, y) :=
    ContinuousAt.comp (f := fun p : A.sectionSpace δ h0 hmono × X.S => u p.2) (g := ψ)
      (ψ.continuousAt hy) (hu.continuousAt.comp continuousAt_snd)
  have h2 : ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S =>
      rd ψ (u p.2) (toSec hu v₀ p.2)) (v₀, y) :=
    ContinuousAt.comp (f := fun p : A.sectionSpace δ h0 hmono × X.S => p.2) (x := (v₀, y))
      (g := fun y => rd ψ (u y) (toSec hu v₀ y))
      ((isContSection_toSec hu v₀).continuousAt_rd hu hψ hy) continuousAt_snd
  exact h1.prodMk ((continuousAt_readSec hu hψ v₀ hy).prodMk h2)

/-- The section between `exp_u(ζ)` and `exp_u(ζ₀)`, read in the chart `ψ`, coordinate `k`. -/
def nearRead (ψ : OpenPartialHomeomorph Q E) (k : Fin (finrank ℝ E))
    (v₀ v : A.sectionSpace δ h0 hmono) (y : X.S) : ℝ :=
  crd k (rd ψ (expMap L u (toSec hu v) y)
    (logSec ρ (expMap L u (toSec hu v)) (expMap L u (toSec hu v₀)) y))

include hO in
/-- **The smooth function which gives the section between `exp_u(ζ)` and `exp_u(ζ₀)`** over a
compact set `Y` with image in the chart `ψ`. -/
theorem exists_reading (hT : A.IsTight (expMap L u (toSec hu v₀)))
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (k : Fin (finrank ℝ E)) {Y : Set X.S} (hY : IsCompact Y) (hYu : ∀ y ∈ Y, u y ∈ ψ.source)
    (hYv : ∀ y ∈ Y, expMap L u (toSec hu v₀) y ∈ ψ.source) :
    ∃ Φ : E × E × E → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ y ∈ Y, Φ (tripleRead hu ψ v₀ v₀ y) = 0) ∧
      ∀ᶠ v in 𝓝 v₀, ∀ y ∈ Y, nearRead ρ hu ψ k v₀ v y = Φ (tripleRead hu ψ v₀ v y) := by
  have hc : ∀ y ∈ Y, ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S =>
      tripleRead hu ψ v₀ p.1 p.2) (v₀, y) := fun y hy => continuousAt_tripleRead hu hψ (hYu y hy)
  have hc' : ContinuousOn (tripleRead hu ψ v₀ v₀) Y := fun y hy =>
    (ContinuousAt.comp (f := fun y : X.S => (v₀, y)) (hc y hy)
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hD : tripleRead hu ψ v₀ v₀ '' Y ⊆ nearDom ρ ψ := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_nearDom hψ (hYu y hy) (hO y) (hO y) (ρ.diag_mem _) (hYv y hy)
  have hS : ContDiffOn ℝ ∞ (fun x => crd k (nearMap ρ ψ x)) (nearDom ρ ψ) :=
    (crdL k).contDiff.comp_contDiffOn (contDiffOn_nearMap ρ hψ)
  obtain ⟨Φ, hΦ, N, hN, hKN, -, hΦN⟩ := exists_smooth_eqOn_nhds (isOpen_nearDom ρ hψ)
    (hY.image_of_continuousOn hc') hD hS
  refine ⟨Φ, hΦ, fun y hy => ?_, ?_⟩
  · rw [hΦN (hKN ⟨y, hy, rfl⟩)]
    simp only [tripleRead, nearMap_diag, map_zero]
  · have h1 : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ Y, tripleRead hu ψ v₀ v y ∈ N :=
      hY.eventually_forall_of_forall_eventually fun y hy =>
        (hc y hy).preimage_mem_nhds (hN.mem_nhds (hKN ⟨y, hy, rfl⟩))
    filter_upwards [h1, eventually_nearby ρ hu hO hT] with v hv1 hv2 y hy
    rw [hΦN (hv1 y hy), nearRead, rd_logSec hψ (hYu y hy) (hv2.2.2 y)]
    rfl

/-! ## 3. The blocks are small -/

/-- The part of `tripleRead` which does not depend on `ζ`. -/
def tripleConst (ψ : OpenPartialHomeomorph Q E) (v₀ : A.sectionSpace δ h0 hmono) (y : X.S) :
    E × E × E := (ψ (u y), 0, rd ψ (u y) (toSec hu v₀ y))

/-- The part of `tripleRead` which is linear in `ζ`. -/
def tripleLin (A : HolAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (ψ : OpenPartialHomeomorph Q E) :
    A.sectionSpace δ h0 hmono →ₗ[ℝ] (X.S → E × E × E) where
  toFun v := fun y => (0, rd ψ (u y) (toSec hu v y), 0)
  map_add' v w := funext fun y => by
    refine Prod.ext (add_zero _).symm (Prod.ext ?_ (add_zero _).symm)
    exact (congrArg (rd ψ (u y)) (congrFun (map_add (toSec hu) v w) y)).trans
      (map_add (rd ψ (u y)) _ _)
  map_smul' c v := funext fun y => by
    refine Prod.ext (smul_zero _).symm (Prod.ext ?_ (smul_zero _).symm)
    exact (congrArg (rd ψ (u y)) (congrFun (map_smul (toSec hu) c v) y)).trans
      (map_smul (rd ψ (u y)) _ _)

lemma tripleRead_eq (ψ : OpenPartialHomeomorph Q E) (v : A.sectionSpace δ h0 hmono) :
    tripleRead hu ψ v₀ v = fun y => tripleConst hu ψ v₀ y + tripleLin hu A δ h0 hmono ψ v y :=
  funext fun _ => Prod.ext (add_zero _).symm (Prod.ext (zero_add _).symm (add_zero _).symm)

lemma continuous_tripleLin (ψ : OpenPartialHomeomorph Q E) (y : X.S) :
    Continuous fun v => tripleLin hu A δ h0 hmono ψ v y :=
  continuous_const.prodMk (((rd ψ (u y)).continuous.comp (continuous_toSec hu y)).prodMk
    continuous_const)

lemma secClass_toSec (v : A.sectionSpace δ h0 hmono) : SecClass 3 (δ 0) u (toSec hu v) :=
  secClass_of_rep (n := 0) hu (isContSection_toSec hu v) (isRep_toSec hu v)

lemma ptClass_tripleConst (hcl : MapClass (E := E) 3 (δ 0) u) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source) :
    PtClass 3 (δ 0) (tripleConst hu ψ v₀) y :=
  (hcl.read le_rfl hψ hy).pair ((PtClass.const h0 (0 : E)).pair
    ((secClass_toSec hu v₀).read le_rfl hcl hψ hy))

lemma ptClass_tripleLin (hcl : MapClass (E := E) 3 (δ 0) u) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source)
    (v : A.sectionSpace δ h0 hmono) : PtClass 3 (δ 0) (tripleLin hu A δ h0 hmono ψ v) y :=
  (PtClass.const h0 (0 : E)).pair (((secClass_toSec hu v).read le_rfl hcl hψ hy).pair
    (PtClass.const h0 (0 : E)))

/-- An element of `H^{k,δ}` with almost everywhere equal values. -/
lemma H_eq_of_ae {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {a b : H k hd}
    (h : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val b) : a = b := valCLM_injective (Lp.ext h)

/-- Coordinates of `E × E × E`. -/
def tripleEquiv (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (E × E × E) ≃L[ℝ] (Fin (finrank ℝ (E × E × E)) → ℝ) :=
  (Module.finBasis ℝ (E × E × E)).equivFun.toContinuousLinearEquiv

/-- The coordinate `j` of `E × E × E`. -/
def tripleCoord (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (j : Fin (finrank ℝ (E × E × E))) : (E × E × E) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ (E × E × E)) => ℝ) j).comp
    (tripleEquiv E).toContinuousLinearMap

include hO in
/-- **The disc blocks of the section between `exp_u(ζ)` and `exp_u(ζ₀)` are small** for `ζ` near
`ζ₀`. -/
theorem eventually_disc_small (hcl : MapClass (E := E) 3 (δ 0) u)
    (hT : A.IsTight (expMap L u (toSec hu v₀))) (i : A.ι) (k : Fin (finrank ℝ E)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 v₀, ∀ a : H 3 (Neck.δ_nonneg δ h0 hmono 0), (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
      (fun p => discCut p * nearRead ρ hu (A.discQ i) k v₀ v (A.discPt i p)) → ‖a‖ < ε := by
  set ψ := A.discQ i
  have hψ := A.discQ_mem i
  have hd := Neck.δ_nonneg δ h0 hmono 0
  set K := tripleEquiv E
  set Y : Set X.S := (A.disc i).symm '' Metric.closedBall 0 2
  have hYs : Y ⊆ (A.disc i).source := by
    rintro _ ⟨z, hz, rfl⟩; exact (A.disc i).map_target (A.disc_target i hz)
  have hY : IsCompact Y := (isCompact_closedBall _ _).image_of_continuousOn
    ((A.disc i).continuousOn_symm.mono (A.disc_target i))
  obtain ⟨Φ, hΦ, hΦ0, hΦv⟩ := exists_reading ρ hu hO hT hψ k hY
    (fun y hy => A.disc_image i y (hYs hy)) (fun y hy => hT.disc i y (subset_closure (hYs hy)))
  have hread : ∀ {f : X.S → E × E × E}, (∀ y ∈ (A.disc i).source, PtClass 3 (δ 0) f y) → ∀ j,
      ∃ a : H 3 hd, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
        cutRead chiP (A.discPt i) 0 (A.discPt i 0) (fun y => K (f y) j) := fun {f} hf j => by
    obtain ⟨a, ha⟩ := exists_disc_good (d := δ 0) i (fun y hy => (hf y hy).off
      fun hyn => Set.disjoint_left.1 (A.disc_avoid i) hy hyn)
      (tripleCoord E j) contDiff_chiP
      (fun p hp => chiP_eq_zero hp) hd
    refine ⟨a, ha.trans (Eventually.of_forall fun p => ?_)⟩
    simp only [cutRead, smul_eq_mul, zero_mul, sub_zero]; rfl
  obtain ⟨r, hr, hrv⟩ := exists_input (hd := hd) chiP (A.discPt i) 0 (A.discPt i 0) K
    (tripleConst hu ψ v₀) (tripleLin hu A δ h0 hmono ψ) (continuous_tripleLin hu ψ)
    (hread fun y hy => ptClass_tripleConst hu hcl hψ (A.disc_image i y hy))
    fun v => hread fun y hy => ptClass_tripleLin hu hcl hψ (A.disc_image i y hy) v
  -- the cut-off as an element of `H`
  obtain ⟨q, hq⟩ := exists_disc_good (k := 3) (d := δ 0) (F := ℝ) (f := fun _ : X.S => (1 : ℝ)) i
    (fun y hy => (PtClass.const (k := 3) (y := y) h0 (1 : ℝ)).off
      fun hyn => Set.disjoint_left.1 (A.disc_avoid i) hy hyn)
    (ContinuousLinearMap.id ℝ ℝ) contDiff_discCut
    (fun p hp => discCut_eq_zero fun h => hp (by
      simp only [closedDisc, mem_ofPred_eq] at h; simp only [KP, mem_ofPred_eq]; linarith)) hd
  obtain ⟨P, hP, hPv⟩ := exists_comp_family (hd := hd) le_rfl K hΦ (v₀ := v₀)
    (c := fun _ => (0 : E × E × E)) continuousAt_const hr
    (R := fun v p => cutRead chiP (A.discPt i) 0 (A.discPt i 0)
      (fun y => tripleConst hu ψ v₀ y + tripleLin hu A δ h0 hmono ψ v y) p) hrv 0 q
  have hval : ∀ v, (H.val (P v + Φ 0 • q) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => discCut p * Φ (tripleRead hu ψ v₀ v (A.discPt i p)) := fun v => by
    filter_upwards [val_add_ae (P v) (Φ 0 • q), val_smul_ae (Φ 0) q, hPv v, hq] with p h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp only [cutRead, zero_smul, sub_zero, zero_add, ContinuousLinearMap.id_apply, mul_one,
      smul_eq_mul, tripleRead_eq hu ψ v]
    by_cases hp : discCut p = 0
    · rw [hp]; ring
    · have h5 : p ∈ closedDisc := by
        by_contra h; exact hp (discCut_eq_zero h)
      rw [chiP_eq_one h5, one_smul]; ring
  have hYp : ∀ p, discCut p ≠ 0 → A.discPt i p ∈ Y := fun p hp => by
    have h5 : p ∈ closedDisc := by
      by_contra h; exact hp (discCut_eq_zero h)
    simp only [closedDisc, mem_ofPred_eq] at h5
    exact ⟨stripDisc p, mem_closedBall_zero_iff.2 (norm_stripDisc_le_two (by linarith)), rfl⟩
  have h0' : P v₀ + Φ 0 • q = 0 := H_eq_of_ae (by
    filter_upwards [hval v₀, val_zero_ae (k := 3) (hd := hd)] with p h1 h2
    rw [h1, h2, Pi.zero_apply]
    by_cases hp : discCut p = 0
    · rw [hp, zero_mul]
    · rw [hΦ0 _ (hYp p hp), mul_zero])
  have hlim : Tendsto (fun v => ‖P v + Φ 0 • q‖) (𝓝 v₀) (𝓝 0) := by
    have h1 : ContinuousAt (fun v => ‖P v + Φ 0 • q‖) v₀ := (hP.add continuousAt_const).norm
    have h2 := h1.tendsto
    rwa [h0', norm_zero] at h2
  filter_upwards [hlim.eventually (gt_mem_nhds hε), hΦv] with v h1 h2 a ha
  have h3 : a = P v + Φ 0 • q := H_eq_of_ae (ha.trans ((hval v).trans
    (Eventually.of_forall fun p => ?_)).symm)
  · rw [h3]; exact h1
  · change discCut p * Φ _ = discCut p * nearRead ρ hu ψ k v₀ v (A.discPt i p)
    by_cases hp : discCut p = 0
    · rw [hp, zero_mul, zero_mul]
    · rw [h2 _ (hYp p hp)]

/-- The coordinate disc at a nodal point is a little larger than the closed unit disc. -/
lemma exists_neck_margin (x : nodalPts X) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ p : ℝ × ℝ, -ε ≤ p.1 → expPolar p ∈ (A.neck x).target := by
  obtain ⟨c, hc, hct⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (A.neck x).open_target (A.neck_target x)
  rw [cthickening_closedBall hc.le zero_le_one] at hct
  have h1 : 0 < Real.log (c + 1) := Real.log_pos (by linarith)
  refine ⟨min 1 (Real.log (c + 1) / (2 * Real.pi)), lt_min one_pos (by positivity),
    min_le_left _ _, fun p hp => hct (mem_closedBall_zero_iff.2 ?_)⟩
  rw [norm_expPolar, ← Real.exp_log (show 0 < c + 1 by linarith), Real.exp_le_exp]
  have h2 : -(Real.log (c + 1) / (2 * Real.pi)) ≤ p.1 :=
    (neg_le_neg (min_le_right _ _)).trans hp
  have h3 : -Real.log (c + 1) ≤ p.1 * (2 * Real.pi) := by
    rwa [← neg_div, div_le_iff₀ (by positivity)] at h2
  linarith

/-- `(β(s) - 1) β(s + 2)`: a smooth function with compact support, equal to `β - 1` for
`s ≥ -1`. -/
lemma isTest_betaCorrection : IsTest fun p : ℝ × ℝ =>
    (Real.smoothTransition p.1 - 1) * Real.smoothTransition (p.1 + 2) where
  smooth := ((Real.smoothTransition.contDiff.comp contDiff_fst).sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_fst.add contDiff_const))
  periodic _ _ := rfl
  bddSupp := ⟨2, fun s t hs => by
    rcases lt_abs.1 hs with h | h
    · simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ s by linarith), sub_self, zero_mul]
    · simp only [Real.smoothTransition.zero_of_nonpos (show s + 2 ≤ 0 by linarith), mul_zero]⟩

include hO in
/-- **The neck blocks of the section between `exp_u(ζ)` and `exp_u(ζ₀)` are small** for `ζ` near
`ζ₀`. -/
theorem eventually_neck_small (hA : A.IsSeparated) (hcl : MapClass (E := E) 3 (δ 0) u)
    (hT : A.IsTight (expMap L u (toSec hu v₀))) (x : nodalPts X) (k : Fin (finrank ℝ E)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 v₀, |nearRead ρ hu (A.neckQ x) k v₀ v x.1| < ε ∧
      ∀ a : H 3 (Neck.δ_nonneg δ h0 hmono 0), (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
        (fun p => Real.smoothTransition p.1 * (nearRead ρ hu (A.neckQ x) k v₀ v (A.neckPt x p) -
          nearRead ρ hu (A.neckQ x) k v₀ v x.1)) → ‖a‖ < ε := by
  set ψ := A.neckQ x
  have hψ := A.neckQ_mem x
  have hd := Neck.δ_nonneg δ h0 hmono 0
  set K := tripleEquiv E
  set Y : Set X.S := (A.neck x).symm '' Metric.closedBall 0 1
  have hYs : Y ⊆ (A.neck x).source := by
    rintro _ ⟨z, hz, rfl⟩; exact (A.neck x).map_target (A.neck_target x hz)
  have hY : IsCompact Y := (isCompact_closedBall _ _).image_of_continuousOn
    ((A.neck x).continuousOn_symm.mono (A.neck_target x))
  have hxY : x.1 ∈ Y := ⟨0, Metric.mem_closedBall_self zero_le_one, by
    rw [← A.neck_zero x, (A.neck x).left_inv (A.neck_mem x)]⟩
  have hYp : ∀ p : ℝ × ℝ, 0 ≤ p.1 → A.neckPt x p ∈ Y := fun p hp =>
    ⟨expPolar p, mem_closedBall_zero_iff.2 (by
      rw [norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])), rfl⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦv⟩ := exists_reading ρ hu hO hT hψ k hY
    (fun y hy => A.neck_image x y (hYs hy)) (fun y hy => hT.neck x y (subset_closure (hYs hy)))
  -- the larger cut-off
  obtain ⟨η, hη, hη1, hηt⟩ := A.exists_neck_margin x
  set b : ℝ → ℝ := fun s => Real.smoothTransition ((s + η) / η)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)
  have hb0 : ∀ s ≤ -η, b s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  have hb1 : ∀ s, 0 ≤ s → b s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith)
  set χ : ℝ × ℝ → ℝ := fun p => b p.1
  have hread : ∀ {f : X.S → E × E × E}, (∀ y ∈ (A.neck x).source, PtClass 3 (δ 0) f y) → ∀ j,
      ∃ a : H 3 hd, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
        cutRead χ (A.neckPt x) 1 x.1 (fun y => K (f y) j) := fun {f} hf j => by
    obtain ⟨a, ha⟩ := exists_neck_good (d := δ 0) hA x hf
      (tripleCoord E j) hb hb0
      (fun s hs => hb1 s (by linarith)) hηt hd
    refine ⟨a, ha.trans (Eventually.of_forall fun p => ?_)⟩
    simp only [cutRead, smul_eq_mul, one_mul]; rfl
  obtain ⟨r, hr, hrv⟩ := exists_input (hd := hd) χ (A.neckPt x) 1 x.1 K
    (tripleConst hu ψ v₀) (tripleLin hu A δ h0 hmono ψ) (continuous_tripleLin hu ψ)
    (hread fun y hy => ptClass_tripleConst hu hcl hψ (A.neck_image x y hy))
    fun v => hread fun y hy => ptClass_tripleLin hu hcl hψ (A.neck_image x y hy) v
  have hcx : ContinuousAt (fun v => tripleRead hu ψ v₀ v x.1) v₀ :=
    ContinuousAt.comp (f := fun v => (v, x.1))
      (continuousAt_tripleRead hu hψ (A.neck_image x _ (A.neck_mem x)))
      (continuousAt_id.prodMk continuousAt_const)
  set q : H 3 hd := toH 3 hd isTest_betaCorrection
  obtain ⟨P, hP, hPv⟩ := exists_comp_family (hd := hd) le_rfl K hΦ (v₀ := v₀)
    (c := fun v => tripleRead hu ψ v₀ v x.1) hcx hr
    (R := fun v p => cutRead χ (A.neckPt x) 1 x.1
      (fun y => tripleConst hu ψ v₀ y + tripleLin hu A δ h0 hmono ψ v y) p) hrv 1 q
  have hval : ∀ v, (H.val (P v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => Real.smoothTransition p.1 *
      (Φ (tripleRead hu ψ v₀ v (A.neckPt x p)) - Φ (tripleRead hu ψ v₀ v x.1)) := fun v => by
    filter_upwards [hPv v, val_toH (m := 3) (hδ := hd) isTest_betaCorrection] with p h1 h2
    rw [h1, h2]
    simp only [cutRead, one_smul, ← congrFun (tripleRead_eq hu ψ v)]
    rcases le_or_gt 0 p.1 with hp | hp
    · simp only [χ, hb1 _ hp, Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 + 2 by linarith),
        one_smul, add_sub_cancel]
      ring
    · rw [Real.smoothTransition.zero_of_nonpos hp.le]
      rcases le_or_gt (-1) p.1 with hp1 | hp1
      · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 + 2 by linarith)]; ring
      · simp only [χ, hb0 _ (show p.1 ≤ -η by linarith), zero_smul, add_zero, sub_self, mul_zero,
          zero_mul]
  have h0' : P v₀ = 0 := H_eq_of_ae (by
    filter_upwards [hval v₀, val_zero_ae (k := 3) (hd := hd)] with p h1 h2
    rw [h1, h2, hΦ0 _ hxY, Pi.zero_apply]
    rcases le_or_gt 0 p.1 with hp | hp
    · rw [hΦ0 _ (hYp p hp), sub_self, mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos hp.le, zero_mul])
  have hlim : Tendsto (fun v => ‖P v‖) (𝓝 v₀) (𝓝 0) := by
    have h2 := hP.norm.tendsto
    rwa [h0', norm_zero] at h2
  have hlim' : Tendsto (fun v => |Φ (tripleRead hu ψ v₀ v x.1)|) (𝓝 v₀) (𝓝 0) := by
    have h1 : ContinuousAt (fun v => |Φ (tripleRead hu ψ v₀ v x.1)|) v₀ :=
      (ContinuousAt.comp (g := Φ) hΦ.continuous.continuousAt hcx).abs
    have h2 := h1.tendsto
    rwa [hΦ0 _ hxY, abs_zero] at h2
  filter_upwards [hlim.eventually (gt_mem_nhds hε), hlim'.eventually (gt_mem_nhds hε), hΦv]
    with v h1 h1' h2
  refine ⟨by rw [h2 _ hxY]; exact h1', fun a ha => ?_⟩
  have h3 : a = P v := H_eq_of_ae (ha.trans ((hval v).trans
    (Eventually.of_forall fun p => ?_)).symm)
  · rw [h3]; exact h1
  · change Real.smoothTransition p.1 * (Φ _ - Φ _) = Real.smoothTransition p.1 *
      (nearRead ρ hu ψ k v₀ v (A.neckPt x p) - nearRead ρ hu ψ k v₀ v x.1)
    rcases le_or_gt 0 p.1 with hp | hp
    · rw [h2 _ hxY, h2 _ (hYp p hp)]
    · rw [Real.smoothTransition.zero_of_nonpos hp.le, zero_mul, zero_mul]

/-! ## 4. The norm of the section -/

/-- The norm of a tuple of representatives is small if all its blocks are. -/
lemma norm_blocks_lt {t : (A.blocks δ h0 hmono) 0} {ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ i k, ‖discBlock t i k‖ < ε)
    (h2 : ∀ x k, |(neckBlock t x k).1| < ε ∧ ‖(neckBlock t x k).2‖ < ε) : ‖t‖ < ε :=
  max_lt ((pi_norm_lt_iff hε).2 fun q => h1 q.1 q.2)
    ((pi_norm_lt_iff hε).2 fun q => max_lt (h2 q.1 q.2).1 (h2 q.1 q.2).2)

include hO in
/-- **The section between `exp_u(ζ)` and `exp_u(ζ₀)` is small** (memoir p. 67).  Let `u` be of class
`(3, δ₀)`, `A` a separated atlas along `u` and `ζ₀ ∈ H^{3,δ₀}_c(S, u^*TQ)` with values in the domain
of the exponential map, `A` tight for `w₀ = exp_u(ζ₀)`.  For `ζ` near `ζ₀` the atlas `A` is tight
for `w = exp_u(ζ)`, `w₀ = exp_w(η)` with `η = logSec ρ w w₀`, and the norm of `η` in
`H^{3,δ₀}_c(S, w^*TQ)`, defined by the atlas `A`, tends to `0` for `ζ → ζ₀`. -/
theorem eventually_small_logSec (hA : A.IsSeparated) (hcl : MapClass (E := E) 3 (δ 0) u)
    (hT : A.IsTight (expMap L u (toSec hu v₀))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 v₀, InDomain L u (toSec hu v) ∧
      (∀ z, (expMap L u (toSec hu v) z, expMap L u (toSec hu v₀) z) ∈ ρ.pair.target) ∧
        ∃ h : A.IsTight (expMap L u (toSec hu v)), ∀ t : ((A.along h).blocks δ h0 hmono) 0,
          IsRep (logSec ρ (expMap L u (toSec hu v)) (expMap L u (toSec hu v₀))) t → ‖t‖ < ε := by
  have h1 : ∀ᶠ v in 𝓝 v₀, ∀ i k, ∀ a : H 3 (Neck.δ_nonneg δ h0 hmono 0),
      (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
        (fun p => discCut p * nearRead ρ hu (A.discQ i) k v₀ v (A.discPt i p)) → ‖a‖ < ε :=
    eventually_all.2 fun i => eventually_all.2 fun k =>
      eventually_disc_small ρ hu hO hcl hT i k hε
  have h2 := eventually_all.2 fun x => eventually_all.2 fun k =>
    eventually_neck_small ρ hu hO hA hcl hT x k hε
  filter_upwards [eventually_nearby ρ hu hO hT, h1, h2] with v hv hv1 hv2
  refine ⟨hv.1, hv.2.2, hv.2.1, fun t ht => norm_blocks_lt hε (fun i k => ?_) fun x k => ⟨?_, ?_⟩⟩
  · exact hv1 i k _ (ht.1 i k)
  · rw [(ht.2 x k).1]; exact (hv2 x k).1
  · exact (hv2 x k).2 _ (ht.2 x k).2

end Nearby

end HolAtlas

end GWMemoir.General
