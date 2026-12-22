import GWMemoir.P1BunY8
import GWMemoir.P1BunT28

/-!
# Local pull-backs of forms from one direction at a time

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (Proposition 3.39,
p. 98, with Lemma 3.17 and Theorem 2.55 for the fibres), for the bundle transitions between the
nodal charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1Bz8Loc` asks, near every point of the overlap of two nodal charts which is isomorphic
to no object of `Ψ_sm`, for ambient fibre maps in both directions.  Here the two directions are
separated, and one direction is composed of steps through intermediate parameters.

## Main results

* `P1byHalf`: ambient fibre maps near `x` in one direction; **`p1by_amb_of_halves`**: `P1Bz8Amb`
  from the two directions;
* **`p1by_half_of_fib`**: `P1byHalf` from a family `P1BvFib` which maps the fibres into the fibres
  and is geometric;
* `P1byStep`: a family of fibre maps over an sc-smooth map of the parameters;
  **`P1byStep.comp`**: steps compose; `P1byStep.fib`: a step is a family `P1BvFib`;
* `P1byHalves R`: the one-sided statement for the nodal pairs in both orders;
  **`p1by_loc_of_halves`**: `P1Bz8Loc R` from it; `p1byHalf_id` (witness).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. One direction -/

section Half

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (Φ : P1FibFam V)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)} (Φ' : P1FibFam V')

/-- **Ambient fibre maps near `x` in one direction**: an open `G₀ ∋ x` and a map `A` sc-smooth on
`G₀ × X` with sc-smooth restriction to the `[1]`-part, such that at the points `y ∈ S` near `x` the
map `A(y, ·)` is on the fibres a continuous linear map of the class `Ge y (τ y)`. -/
def P1byHalf (τ : ULift.{1} O → ULift.{1} O') (S : Set (ULift.{1} O))
    (Ge : ∀ (y : ULift.{1} O) (y' : ULift.{1} O'),
      (p1fLU Φ y.down.1.1 → p1fLU Φ' y'.down.1.1) → Prop) (x : ULift.{1} O) : Prop :=
  ∃ (G₀ : Set ((parDom V W) 0)) (A : (parDom V W) 0 × Φ.X 0 → Φ'.X 0)
    (A₁ : (parDom V W) 0 × Φ.X 1 → Φ'.X 1),
    IsOpen G₀ ∧ x.down.1 ∈ G₀ ∧
    IsScSmooth (E := (parDom V W).prod Φ.X) (F := Φ'.X) (G₀ ×ˢ univ) A ∧
    IsScSmooth (E := (parDom V W).prod Φ.X.shift) (F := Φ'.X.shift) (G₀ ×ˢ univ) A₁ ∧
    (∀ u ∈ G₀, ∀ ζ, Φ'.X.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ)) ∧
    ∀ y ∈ S, y.down.1 ∈ G₀ → ∀ y', τ y = y' →
      ∃ t : p1fLU Φ y.down.1.1 →L[ℝ] p1fLU Φ' y'.down.1.1,
        Ge y y' t ∧ ∀ v, (t v).1.down = A (y.down.1, v.1.down)

variable {Φ Φ'} {τ : ULift.{1} O → ULift.{1} O'} {S : Set (ULift.{1} O)}
  {τ' : ULift.{1} O' → ULift.{1} O} {S' : Set (ULift.{1} O')}
  {Ge : ∀ (y : ULift.{1} O) (y' : ULift.{1} O'),
    (p1fLU Φ y.down.1.1 → p1fLU Φ' y'.down.1.1) → Prop}
  {Ge' : ∀ (y' : ULift.{1} O') (y : ULift.{1} O),
    (p1fLU Φ' y'.down.1.1 → p1fLU Φ y.down.1.1) → Prop} {x : ULift.{1} O}

/-- **`P1Bz8Amb` from the two directions.** -/
theorem p1by_amb_of_halves (H : P1byHalf Φ Φ' τ S Ge x) (H' : P1byHalf Φ' Φ τ' S' Ge' (τ x))
    (hS : ∀ y ∈ S, τ y ∈ S' ∧ τ' (τ y) = y) :
    P1Bz8Amb Φ Φ' τ S (fun y t => Ge y (τ y) t) (fun y t => Ge' (τ y) y t) x := by
  obtain ⟨G₀, A, A₁, h1, h2, h3, h4, h5, h6⟩ := H
  obtain ⟨G₀', B, B₁, k1, k2, k3, k4, k5, k6⟩ := H'
  exact ⟨G₀, G₀', A, A₁, B, B₁, h1, h2, k1, k2, h3, h4, h5, k3, k4, k5,
    fun y hy hyG => h6 y hy hyG _ rfl,
    fun y hy _ hyG' => k6 (τ y) (hS y hy).1 hyG' y (hS y hy).2⟩

/-- **One direction from a family of fibre maps** which preserves the fibres and is geometric. -/
theorem p1by_half_of_fib {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hx : x.down.1 ∈ G)
    {A : (parDom V W) 0 → Φ.X 0 →L[ℝ] Φ'.X 0} (hA : P1BvFib G A)
    (hS : ∀ y ∈ S, y.down.1 ∈ G → ∀ y', τ y = y' →
      (∀ ζ, Φ.P y.down.1.1 0 ζ = ζ → Φ'.P y'.down.1.1 0 (A y.down.1 ζ) = A y.down.1 ζ) ∧
      ∀ t : p1fLU Φ y.down.1.1 →L[ℝ] p1fLU Φ' y'.down.1.1,
        (∀ v, (t v).1.down = A y.down.1 v.1.down) → Ge y y' t) :
    P1byHalf Φ Φ' τ S Ge x := by
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  refine ⟨G, fun p => A p.1 p.2, A₁, hG, hx, hA.sm, hA₁, hAA, fun y hy hyG y' hyy => ?_⟩
  obtain ⟨h1, h2⟩ := hS y hy hyG y' hyy
  let L : ULift.{1} (Φ.X 0) →L[ℝ] ULift.{1} (Φ'.X 0) :=
    ((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := Φ'.X 0)).symm : Φ'.X 0 →L[ℝ] _).comp
      ((A y.down.1).comp ((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := Φ.X 0)) :
        ULift.{1} (Φ.X 0) →L[ℝ] _))
  let t : p1fLU Φ y.down.1.1 →L[ℝ] p1fLU Φ' y'.down.1.1 :=
    (L.comp (p1fLU Φ y.down.1.1).subtypeL).codRestrict (p1fLU Φ' y'.down.1.1) fun v =>
      (p1f_mem_LU Φ').2 (h1 _ ((p1f_mem_LU Φ).1 v.2))
  exact ⟨t, h2 t fun v => rfl, fun v => rfl⟩

/-- **Witness**: the identity. -/
theorem p1byHalf_id (S : Set (ULift.{1} O)) (x : ULift.{1} O) :
    P1byHalf Φ Φ (id : ULift.{1} O → ULift.{1} O) S
      (fun y y' t => ∀ v, (t v).1.down = v.1.down) x :=
  ⟨univ, fun p => p.2, fun p => p.2, isOpen_univ, mem_univ _, p1bt6_snd_smooth, p1bt6_snd_smooth,
    fun _ _ _ => rfl, fun y _ _ y' h => by
      obtain rfl : y = y' := h
      exact ⟨ContinuousLinearMap.id ℝ _, fun _ => rfl, fun _ => rfl⟩⟩

end Half

/-! ## 2. Steps over a map of the parameters -/

section Step

variable {V₁ V₂ V₃ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [FiniteDimensional ℝ V₃]
  {W₁ W₂ W₃ X₁ X₂ X₃ : ScBanach}

/-- **A step**: a family `A` of fibre maps over an sc-smooth map `f` of the parameters, near a
point, with the relation `Rl` between `(q, w)` and `(f q, A(q) w)`. -/
structure P1byStep (Rl : (parDom V₁ W₁) 0 → X₁ 0 → (parDom V₂ W₂) 0 → X₂ 0 → Prop)
    (G : Set ((parDom V₁ W₁) 0)) (f : (parDom V₁ W₁) 0 → (parDom V₂ W₂) 0)
    (A : (parDom V₁ W₁) 0 → X₁ 0 →L[ℝ] X₂ 0) : Prop where
  isOpen : IsOpen G
  smooth : IsScSmooth G f
  fib : P1BvFib G A
  rel : ∀ q ∈ G, ∀ w, Rl q w (f q) (A q w)

/-- A family of fibre maps along an sc-smooth map of the parameters. -/
theorem p1by_fib_pre {G : Set ((parDom V₁ W₁) 0)} {G' : Set ((parDom V₂ W₂) 0)} (hG : IsOpen G)
    (hG' : IsOpen G') {f : (parDom V₁ W₁) 0 → (parDom V₂ W₂) 0} (hf : IsScSmooth G f)
    (hm : MapsTo f G G') {B : (parDom V₂ W₂) 0 → X₂ 0 →L[ℝ] X₃ 0} (hB : P1BvFib G' B) :
    P1BvFib G fun q => B (f q) := by
  obtain ⟨B₁, hB₁, hBB⟩ := hB.ex
  have hGd : IsScDomain (parDom V₁ W₁) G := (relOpen_of_isOpen hG).isScDomain
  have key : ∀ {X : ScBanach}, IsScSmooth (E := (parDom V₁ W₁).prod X)
      (F := (parDom V₂ W₂).prod X) (G ×ˢ univ) fun p => (f p.1, p.2) := fun {X} =>
    (IsScSmooth.comp (P1BvFib.dom hG) hGd hf
      (((parDom V₁ W₁).prodFstOp X).isScSmooth (P1BvFib.dom hG)) fun p hp => hp.1).scPair
        (P1BvFib.dom hG) (((parDom V₁ W₁).prodSndOp X).isScSmooth (P1BvFib.dom hG))
  exact ⟨IsScSmooth.comp (P1BvFib.dom hG) (P1BvFib.dom hG') hB.sm key
      fun p hp => ⟨hm hp.1, mem_univ _⟩, fun p => B₁ (f p.1, p.2),
    IsScSmooth.comp (P1BvFib.dom hG) (P1BvFib.dom hG') hB₁ key
      fun p hp => ⟨hm hp.1, mem_univ _⟩, fun u hu ζ => hBB (f u) (hm hu) ζ⟩

/-- **Steps compose**, on the set where the first step lands in the domain of the second. -/
theorem P1byStep.comp {R₁ : (parDom V₁ W₁) 0 → X₁ 0 → (parDom V₂ W₂) 0 → X₂ 0 → Prop}
    {R₂ : (parDom V₂ W₂) 0 → X₂ 0 → (parDom V₃ W₃) 0 → X₃ 0 → Prop}
    {R₃ : (parDom V₁ W₁) 0 → X₁ 0 → (parDom V₃ W₃) 0 → X₃ 0 → Prop}
    (hR : ∀ q w q' w' q'' w'', R₁ q w q' w' → R₂ q' w' q'' w'' → R₃ q w q'' w'')
    {G : Set ((parDom V₁ W₁) 0)} {f : (parDom V₁ W₁) 0 → (parDom V₂ W₂) 0}
    {A : (parDom V₁ W₁) 0 → X₁ 0 →L[ℝ] X₂ 0} {G' : Set ((parDom V₂ W₂) 0)}
    {f' : (parDom V₂ W₂) 0 → (parDom V₃ W₃) 0} {A' : (parDom V₂ W₂) 0 → X₂ 0 →L[ℝ] X₃ 0}
    (H : P1byStep R₁ G f A) (H' : P1byStep R₂ G' f' A') :
    P1byStep R₃ (G ∩ f ⁻¹' G') (fun q => f' (f q)) (fun q => (A' (f q)).comp (A q)) := by
  have ho : IsOpen (G ∩ f ⁻¹' G') :=
    (H.smooth.isSc1.isSc0.continuousOn_base).isOpen_inter_preimage H.isOpen H'.isOpen
  have hd : IsScDomain (parDom V₁ W₁) (G ∩ f ⁻¹' G') := (relOpen_of_isOpen ho).isScDomain
  have hd' : IsScDomain (parDom V₂ W₂) G' := (relOpen_of_isOpen H'.isOpen).isScDomain
  have hf : IsScSmooth (G ∩ f ⁻¹' G') f := H.smooth.of_subset hd inter_subset_left
  exact ⟨ho, IsScSmooth.comp hd hd' H'.smooth hf fun q hq => hq.2,
    (p1by_fib_pre ho H'.isOpen hf (fun q hq => hq.2) H'.fib).comp ho
      (H.fib.mono ho inter_subset_left),
    fun q hq w => hR _ _ _ _ _ _ (H.rel q hq.1 w) (H'.rel (f q) hq.2 _)⟩

end Step

/-! ## 3. The nodal pairs -/

section Pairs

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} {In : P1G2TransIn D} {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {hzN : P1GBNZeros NF In h322} {hzT : P1GBTZeros TF In h322} {hzC : P1GBCZeros CF In h322}

set_option hygiene false in
local notation "NB" => p1bcNodal TF CF In h322 NF hzN hzT hzC
set_option hygiene false in
local notation "BB" => p1gbAllB NB
set_option hygiene false in
local notation "GB" => p1gbAllG NB
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "ΦT" => p1bcTFam D.CT
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
set_option hygiene false in
local notation "ZB" => p1btZ D In h322
set_option hygiene false in
local notation "ΨB" => p1gbΨ D In h322

/-- **The one-sided local pull-backs of forms between nodal charts**, for the pairs of
`GWMemoir.P1Bz8Loc` in both orders: near every point of the overlap which is isomorphic to no
object of `Ψ_sm` there are ambient fibre maps which are the pull-back of forms. -/
structure P1byHalves (R : P1Bz7Real D In h322 BB GB) : Prop where
  NN : ∀ s j j', j ≠ j' → ∀ x, ZB (.N s j) x → x ∈ p1bz8V D (.N s j) (.N s j') →
    P1byHalf ΦN ΦN (p1bz8Tau D (.N s j) (.N s j')) (p1bz8V D (.N s j) (.N s j'))
      (fun y y' t => R.Geo (i := .N s j) (j := .N s j') y y' t) x
  NC : ∀ s j s' j', ∀ x, ZB (.N s j) x → x ∈ p1bz8V D (.N s j) (.C s' j') →
    P1byHalf ΦN ΦC (p1bz8Tau D (.N s j) (.C s' j')) (p1bz8V D (.N s j) (.C s' j'))
      (fun y y' t => R.Geo (i := .N s j) (j := .C s' j') y y' t) x
  CN : ∀ s j s' j', ∀ x, ZB (.C s' j') x → x ∈ p1bz8V D (.C s' j') (.N s j) →
    P1byHalf ΦC ΦN (p1bz8Tau D (.C s' j') (.N s j)) (p1bz8V D (.C s' j') (.N s j))
      (fun y y' t => R.Geo (i := .C s' j') (j := .N s j) y y' t) x
  TT : ∀ j j', j ≠ j' → ∀ x, ZB (.T j) x → x ∈ p1bz8V D (.T j) (.T j') →
    P1byHalf ΦT ΦT (p1bz8Tau D (.T j) (.T j')) (p1bz8V D (.T j) (.T j'))
      (fun y y' t => R.Geo (i := .T j) (j := .T j') y y' t) x
  TC : ∀ j s j', ∀ x, ZB (.T j) x → x ∈ p1bz8V D (.T j) (.C s j') →
    P1byHalf ΦT ΦC (p1bz8Tau D (.T j) (.C s j')) (p1bz8V D (.T j) (.C s j'))
      (fun y y' t => R.Geo (i := .T j) (j := .C s j') y y' t) x
  CT : ∀ j s j', ∀ x, ZB (.C s j') x → x ∈ p1bz8V D (.C s j') (.T j) →
    P1byHalf ΦC ΦT (p1bz8Tau D (.C s j') (.T j)) (p1bz8V D (.C s j') (.T j))
      (fun y y' t => R.Geo (i := .C s j') (j := .T j) y y' t) x
  CC : ∀ s j s' j', P1g2CLt s j s' j' ∨ P1g2CLt s' j' s j → ∀ x, ZB (.C s j) x →
    x ∈ p1bz8V D (.C s j) (.C s' j') →
    P1byHalf ΦC ΦC (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y y' t => R.Geo (i := .C s j) (j := .C s' j') y y' t) x

variable {R : P1Bz7Real D In h322 BB GB}

/-- The chart maps of `(i, i')` and `(i', i)` are inverse on the overlap. -/
theorem p1by_tau_inv {i i' : P1GIdx nN nT nC} {y : (ΨB i).O} (hy : y ∈ p1bz8V D i i') :
    p1bz8Tau D i i' y ∈ p1bz8V D i' i ∧ p1bz8Tau D i' i (p1bz8Tau D i i' y) = y := by
  have hr := (p1bz8_rel (In := In) (h322 := h322) hy).symm
  exact ⟨⟨y, (p1bt_rel_iff _ _).1 hr⟩, p1bz8_tau_eq hr⟩

/-- **`P1Bz8Loc` from the one-sided statements.** -/
theorem p1by_loc_of_halves (H : P1byHalves R) : P1Bz8Loc R := by
  have hV : ∀ {i i'} {x : (ΨB i).O} {y : (ΨB i').O}, MBRel (ΨB) i x i' y → x ∈ p1bz8V D i i' :=
    fun {i i' x y} h => ⟨y, (p1bt_rel_iff x y).1 h⟩
  have hZ : ∀ {i i'} {x : (ΨB i).O}, ZB i x → x ∈ p1bz8V D i i' → ZB i' (p1bz8Tau D i i' x) :=
    fun {i i' x} hx h => (p1btZ_iff (p1bz8_rel h)).1 hx
  constructor
  · intro s j j' hjj x y hx hxy
    exact p1by_amb_of_halves (H.NN s j j' hjj.ne x hx (hV hxy))
      (H.NN s j' j hjj.ne' _ (hZ hx (hV hxy))
        (p1by_tau_inv (In := In) (h322 := h322) (hV hxy)).1)
      fun y hy => p1by_tau_inv (In := In) (h322 := h322) hy
  · intro s j s' j' x y hx hxy
    exact p1by_amb_of_halves (H.NC s j s' j' x hx (hV hxy))
      (H.CN s j s' j' _ (hZ hx (hV hxy)) (p1by_tau_inv (In := In) (h322 := h322) (hV hxy)).1)
      fun y hy => p1by_tau_inv (In := In) (h322 := h322) hy
  · intro j j' hjj x y hx hxy
    exact p1by_amb_of_halves (H.TT j j' hjj.ne x hx (hV hxy))
      (H.TT j' j hjj.ne' _ (hZ hx (hV hxy)) (p1by_tau_inv (In := In) (h322 := h322) (hV hxy)).1)
      fun y hy => p1by_tau_inv (In := In) (h322 := h322) hy
  · intro j s j' x y hx hxy
    exact p1by_amb_of_halves (H.TC j s j' x hx (hV hxy))
      (H.CT j s j' _ (hZ hx (hV hxy)) (p1by_tau_inv (In := In) (h322 := h322) (hV hxy)).1)
      fun y hy => p1by_tau_inv (In := In) (h322 := h322) hy
  · intro s j s' j' hlt x y hx hxy
    exact p1by_amb_of_halves (H.CC s j s' j' (Or.inl hlt) x hx (hV hxy))
      (H.CC s' j' s j (Or.inr hlt) _ (hZ hx (hV hxy))
        (p1by_tau_inv (In := In) (h322 := h322) (hV hxy)).1)
      fun y hy => p1by_tau_inv (In := In) (h322 := h322) hy

end Pairs

end GWMemoir
