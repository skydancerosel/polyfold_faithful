import Polyfold.Chapter6.OrientationBundle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The orientation bundle is a covering map; extension of an orientation along a deformation

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), §6.6, the remarks after Theorem 6.6.17
(p. 275): `π_f : O_f → X_∞` with the topology of Theorem 6.6.17 (`orTopology L`), for local
transport data `L` whose fibres have two elements (`IsTwoPointed`).  Used for the orientation of
the Cauchy–Riemann section on a chart which is not simply connected (option (B), B1, for
Theorem 1.12 of the memoir).

* `OrCov.orTriv`, `OrCov.isEvenlyCovered_bool`: over the domain `V` of a continuous orientation
  `o`, `π_f⁻¹(V_∞) ≅ V_∞ × Bool`, `(y, a) ↦ (y, [a = o_y])`.
* **`OrCov.isCoveringMap_orProj`**: `π_f` is a covering map.
* **`OrCov.exists_isContOrOn_univ_of_homotopy`**: if `H : [0, 1] × X_∞ → X_∞` is a homotopy
  with `H₁ = id` and `o₀` is an orientation with `x ↦ (H₀ x, o₀(H₀ x))` continuous, there is a
  continuous orientation `o` over `X` (`IsContOrOn L univ o`) with `o = o₀` at every point `x`
  with `H(t, x) = x` for all `t` (homotopy lifting, `IsCoveringMap.liftHomotopy`).
* **`OrCov.exists_isContOrOn_univ_iff`**: for a deformation `H` of `X_∞` onto the image `Z` of
  `H₀` (the identity on `Z`), an orientation `o₀` extends to a continuous orientation over `X`
  agreeing with it on `Z` iff `x ↦ (H₀ x, o₀(H₀ x))` is continuous.
* `OrCov.isContOrOn_univ_eq_of_eq`: on a preconnected `X_∞`, two continuous orientations over
  `X` which agree at one point agree everywhere.
-/

set_option linter.unusedSectionVars false

open Set Function Topology

noncomputable section

namespace GWMemoir

open Polyfold

namespace OrCov

/-- A predicate which is locally constant at every point of a preconnected set `D` and holds at
one point of `D` holds on `D` (as `OrExt.prop_of_preconnected`). -/
theorem prop_of_preconnected' {α : Type*} [TopologicalSpace α] {D : Set α} (hD : IsPreconnected D)
    (p : α → Prop) (hloc : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, (p z ↔ p y)) {y₀ y₁ : α} (h₀ : y₀ ∈ D)
    (h₁ : y₁ ∈ D) (hp : p y₀) : p y₁ := by
  classical
  have hc : ContinuousOn (fun z => decide (p z)) D := fun y hy => by
    have he : (fun _ : α => decide (p y)) =ᶠ[𝓝 y] fun z => decide (p z) := by
      filter_upwards [hloc y hy] with z hz
      exact (decide_eq_decide.2 hz).symm
    exact ((continuousAt_const (y := decide (p y))).congr he).continuousWithinAt
  have h := hD.constant hc h₀ h₁
  simp only [decide_eq_decide] at h
  exact h.1 hp

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {hf : B.IsScFredholmSection f}
  (L : LocalTransport PX fun x hs => Orx f hf x hs)

/-! ### The local trivializations -/

open Classical in
/-- `(y, a) ↦ (y, [a = o_y])` on `π_f⁻¹(V_∞)`. -/
def orTrivFun {V : Set X} (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy)
    (e : orProj f hf ⁻¹' (PX.smoothVal ⁻¹' V)) : (PX.smoothVal ⁻¹' V : Set PX.SmoothLevel) × Bool :=
  (⟨e.1.1, e.2⟩, decide (e.1.2 = o (PX.smoothVal e.1.1) (PX.smoothVal_mem e.1.1)))

/-- `(y, b) ↦ (y, o_y)` for `b = true`, `(y, −o_y)` for `b = false`. -/
def orTrivInv {V : Set X} (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy)
    (q : (PX.smoothVal ⁻¹' V : Set PX.SmoothLevel) × Bool) : orProj f hf ⁻¹' (PX.smoothVal ⁻¹' V) :=
  ⟨if q.2 then orSec o q.1.1 else orNeg (orSec o q.1.1), by
    by_cases h : q.2 <;> simp only [h] <;> exact q.1.2⟩

variable {L}

open Classical in
/-- **The trivialization of `π_f` over a continuous orientation**: `π_f⁻¹(V_∞) ≃ₜ V_∞ × Bool`. -/
def orTriv (h2 : IsTwoPointed f hf) {V : Set X} {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy}
    (ho : IsContOrOn L V o) :
    @Homeomorph (orProj f hf ⁻¹' (PX.smoothVal ⁻¹' V))
      ((PX.smoothVal ⁻¹' V : Set PX.SmoothLevel) × Bool)
      (@instTopologicalSpaceSubtype _ _ (orTopology L)) _ :=
  letI := orTopology L
  { toFun := orTrivFun o
    invFun := orTrivInv o
    left_inv := fun e => by
      obtain ⟨⟨y, a⟩, hy⟩ := e
      apply Subtype.ext
      by_cases h : a = o (PX.smoothVal y) (PX.smoothVal_mem y)
      · simp only [orTrivFun, orTrivInv, h, decide_true, if_true]
        rfl
      · have h' : decide (a = o (PX.smoothVal y) (PX.smoothVal_mem y)) = false :=
          decide_eq_false h
        simp only [orTrivFun, orTrivInv, h']
        change (⟨y, orOther (o (PX.smoothVal y) (PX.smoothVal_mem y))⟩ : OrSpace f hf) = ⟨y, a⟩
        rw [(eq_orOther_iff h2 _ a).2 h]
    right_inv := fun q => by
      obtain ⟨y, b⟩ := q
      cases b
      · simp only [orTrivFun, orTrivInv, Bool.false_eq_true, if_false]
        refine Prod.ext rfl ?_
        exact decide_eq_false (orOther_ne h2 _)
      · simp only [orTrivFun, orTrivInv, if_true]
        refine Prod.ext rfl ?_
        exact decide_eq_true rfl
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · exact ((continuous_orProj L).comp continuous_subtype_val).subtype_mk _
      · refine continuous_discrete_rng.2 fun b => ?_
        cases b
        · have hU := isOpen_orBasic (ho.other L h2)
          convert hU.preimage continuous_subtype_val using 1
          ext e
          obtain ⟨⟨y, a⟩, hy⟩ := e
          simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not]
          change _ ↔ (PX.smoothVal y ∈ V ∧ a = orOther (o (PX.smoothVal y) (PX.smoothVal_mem y)))
          rw [eq_orOther_iff h2]
          exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
        · have hU := isOpen_orBasic ho
          convert hU.preimage continuous_subtype_val using 1
          ext e
          obtain ⟨⟨y, a⟩, hy⟩ := e
          simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq]
          change _ ↔ (PX.smoothVal y ∈ V ∧ a = o (PX.smoothVal y) (PX.smoothVal_mem y))
          exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    continuous_invFun := by
      refine Continuous.subtype_mk (continuous_prod_of_discrete_right.2 fun b => ?_) _
      have hs : Continuous fun y : (PX.smoothVal ⁻¹' V : Set PX.SmoothLevel) => orSec o y.1 :=
        (continuousOn_orSec ho).comp_continuous continuous_subtype_val fun y => y.2
      cases b
      · exact (continuous_orNeg L h2).comp hs
      · exact hs }

/-- **`x` is evenly covered by `π_f`, with fibre `Bool`**, for `x` in the domain of a
continuous orientation. -/
theorem isEvenlyCovered_bool (h2 : IsTwoPointed f hf) {V : Set X}
    {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy} (ho : IsContOrOn L V o)
    {x : PX.SmoothLevel} (hx : PX.smoothVal x ∈ V) :
    @IsEvenlyCovered _ _ (orTopology L) _ (orProj f hf) x Bool _ :=
  letI := orTopology L
  ⟨inferInstance, PX.smoothVal ⁻¹' V, hx, ho.1.preimage PX.continuous_smoothVal,
    (ho.1.preimage PX.continuous_smoothVal).preimage (continuous_orProj L), orTriv h2 ho,
    fun _ => rfl⟩

variable (L) in
/-- **`π_f : O_f → X_∞` is a covering map** for `orTopology L` (every point lies in the domain
of a continuous orientation, `exists_isContOrOn`). -/
theorem isCoveringMap_orProj (h2 : IsTwoPointed f hf) :
    @IsCoveringMap _ _ (orTopology L) _ (orProj f hf) := by
  let := orTopology L
  intro x
  obtain ⟨a, -, -, -⟩ := h2 _ (PX.smoothVal_mem x)
  obtain ⟨V, o, ho, -, hp⟩ := exists_isContOrOn L (⟨x, a⟩ : OrSpace f hf)
  exact (isEvenlyCovered_bool h2 ho hp.1).to_isEvenlyCovered_preimage

/-! ### Extension along a homotopy -/

variable (L) in
/-- **A continuous orientation from a homotopy** (homotopy lifting for the covering `π_f`): let
`H : [0, 1] × X_∞ → X_∞` be continuous with `H(1, x) = x`, and `o₀` an orientation such that
`x ↦ (H(0, x), o₀(H(0, x)))` is continuous.  Then there is a continuous orientation `o` over `X`
with `o = o₀` at every point `x` with `H(t, x) = x` for all `t`. -/
theorem exists_isContOrOn_univ_of_homotopy (h2 : IsTwoPointed f hf)
    (H : C(unitInterval × PX.SmoothLevel, PX.SmoothLevel)) (hH1 : ∀ x, H (1, x) = x)
    (o₀ : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy)
    (hc : @Continuous _ _ _ (orTopology L) fun x => orSec o₀ (H (0, x))) :
    ∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy, IsContOrOn L univ o ∧
      ∀ x : PX.SmoothLevel, (∀ t, H (t, x) = x) →
        o (PX.smoothVal x) (PX.smoothVal_mem x) = o₀ (PX.smoothVal x) (PX.smoothVal_mem x) := by
  let := orTopology L
  have cov := isCoveringMap_orProj L h2
  let σ₀ : C(PX.SmoothLevel, OrSpace f hf) := ⟨_, hc⟩
  have H0 : ∀ a, H (0, a) = orProj f hf (σ₀ a) := fun _ => rfl
  set G := cov.liftHomotopy H σ₀ H0 with hG
  have hGl := cov.liftHomotopy_lifts H σ₀ H0
  let s : PX.SmoothLevel → OrSpace f hf := fun x => G (1, x)
  have hs1 : ∀ y, (s y).1 = y := fun y => by
    have := congrFun hGl (1, y)
    change orProj f hf (G (1, y)) = y
    rw [show orProj f hf (G (1, y)) = H (1, y) from this, hH1]
  obtain ⟨o, hso⟩ := exists_eq_orSec s hs1
  have hsc : Continuous s := G.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨o, (continuous_orSec_iff L h2 o).1 (hso ▸ hsc), fun x hx => ?_⟩
  -- the lift of the constant path at a stationary point is constant
  have hpath : (fun t : unitInterval => G (t, x)) = fun _ => σ₀ x := by
    refine cov.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const ?_ 0 (cov.liftHomotopy_zero H σ₀ H0 x)
    funext t
    change orProj f hf (G (t, x)) = orProj f hf (σ₀ x)
    rw [show orProj f hf (G (t, x)) = H (t, x) from congrFun hGl (t, x), ← H0, hx, hx]
  have h1 : orSec o x = orSec o₀ x := by
    have e1 := congrFun hpath 1
    change s x = σ₀ x at e1
    rw [← congrFun hso x, e1]
    change orSec o₀ (H (0, x)) = orSec o₀ x
    rw [hx]
  exact (orSec_eq_orSec_iff x).1 h1

variable (L) in
/-- **Extension along a deformation, as an equivalence**: let `H` be a homotopy of `X_∞` with
`H(1, ·) = id` which is the identity on the image of `H(0, ·)`.  An orientation `o₀` agrees on
that image with a continuous orientation over `X` iff `x ↦ (H(0, x), o₀(H(0, x)))` is
continuous. -/
theorem exists_isContOrOn_univ_iff (h2 : IsTwoPointed f hf)
    (H : C(unitInterval × PX.SmoothLevel, PX.SmoothLevel)) (hH1 : ∀ x, H (1, x) = x)
    (hstat : ∀ x t, H (t, H (0, x)) = H (0, x))
    (o₀ : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy) :
    (∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy, IsContOrOn L univ o ∧
      ∀ x : PX.SmoothLevel, o (PX.smoothVal (H (0, x))) (PX.smoothVal_mem _) =
        o₀ (PX.smoothVal (H (0, x))) (PX.smoothVal_mem _)) ↔
      @Continuous _ _ _ (orTopology L) fun x => orSec o₀ (H (0, x)) := by
  let := orTopology L
  constructor
  · rintro ⟨o, ho, heq⟩
    have hc : Continuous (orSec o) := (continuous_orSec_iff L h2 o).2 ho
    have : (fun x => orSec o₀ (H (0, x))) = fun x => orSec o (H (0, x)) :=
      funext fun x => ((orSec_eq_orSec_iff _).2 (heq x)).symm
    rw [this]
    exact hc.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  · intro hc
    obtain ⟨o, ho, hagr⟩ := exists_isContOrOn_univ_of_homotopy L h2 H hH1 o₀ hc
    exact ⟨o, ho, fun x => hagr _ fun t => hstat x t⟩

variable (L) in
/-- **Uniqueness**: on a preconnected `X_∞`, two continuous orientations over `X` which agree at
one smooth point agree at every smooth point. -/
theorem isContOrOn_univ_eq_of_eq [PreconnectedSpace PX.SmoothLevel]
    {o o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy} (ho : IsContOrOn L univ o)
    (ho' : IsContOrOn L univ o') {x₀ : PX.SmoothLevel}
    (h₀ : o (PX.smoothVal x₀) (PX.smoothVal_mem x₀) = o' (PX.smoothVal x₀) (PX.smoothVal_mem x₀))
    (x : PX.SmoothLevel) :
    o (PX.smoothVal x) (PX.smoothVal_mem x) = o' (PX.smoothVal x) (PX.smoothVal_mem x) :=
  GWMemoir.OrCov.prop_of_preconnected' isPreconnected_univ
    (fun z : PX.SmoothLevel => o (PX.smoothVal z) (PX.smoothVal_mem z) =
      o' (PX.smoothVal z) (PX.smoothVal_mem z))
    (fun _ _ => (ho.eventually_iff ho' (mem_univ _) (mem_univ _)).mono fun _ h => h.2.2)
    (mem_univ x₀) (mem_univ x) h₀

end OrCov

end GWMemoir
