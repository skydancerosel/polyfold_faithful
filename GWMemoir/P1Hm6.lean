import GWMemoir.P1Hm4
import GWMemoir.P1Zb11
import Polyfold.Chapter12.RestrictionLocalIso
import Polyfold.Chapter15.CylinderOrientationLocalIso

/-!
# The restriction of the bundle data of a chart to an open subset

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 and Proposition 3.39
(p. 98), for a family of charts whose domains are made smaller (`GWMemoir.P1Hm3`).

* **`p1hmDat D V`**: the bundle data `D` over a chart `Ψ : O → 𝒞` with trivial group, restricted to
  a nonempty open `V ⊆ O`: the strong bundle `K|V → V` with the same fibres `L(q)`, `q ∈ V`;
  `p1hmDat_lift`: the lift of a vector;
* `p1hmCoB`: bundle data over a chart as bundle data over the same chart on another full
  subcategory;
* `p1hmBR A V`: the restriction of a bundle chart with forms; **`p1hmBR_good`**,
  `p1hmBR_locAt`, **`p1hmBR_loc`**: the conditions `P1zbB.Good` and the local comparison `P1zbLoc`
  pass to restrictions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff
open Set Function Topology
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

universe u

/-! ## 1. The bundle data -/

section Dat

variable {C : GroupoidalCategory.{u}} {Ψ : C.Uniformizer} {F : Type u} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (D : GwIsoBunData Ψ F) (V : Set Ψ.O) [Nonempty V] (hV : IsOpen V)
  (hs : Subsingleton Ψ.G)

/-- **The restriction of the bundle data** to a nonempty open set `V ⊆ O`. -/
def p1hmDat : GwIsoBunData (p1hmRestr Ψ V hV hs) F :=
  have hp : ParacompactSpace V := Ψ.P.paracompactSpace_subtype V
  have hK : ParacompactSpace (pullbackSpace D.p (Subtype.val : V → Ψ.O)) :=
    paracompactSpace_pullbackSpace (Ψ.P.restrictOpen hV) D.B
  let act : MulAction Ψ.G (pullbackSpace D.p (Subtype.val : V → Ψ.O)) :=
    { smul := fun _ k => k
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have h1 : ∀ (g : Ψ.G) (v : V), (p1hmRestr Ψ V hV hs).act.smul g v = v := fun g v =>
    Subtype.ext (by
      change g • v.1 = v.1
      rw [Subsingleton.elim g 1, one_smul])
  have h2 : ∀ (g : Ψ.G) w, D.rep.act g w = w := fun g w => by
    rw [Subsingleton.elim g 1, D.rep.act_one]
  { rep :=
      { L := fun v => D.rep.L v.1
        isClosed_L := fun v => D.rep.isClosed_L v.1
        act := D.rep.act
        act_one := D.rep.act_one
        act_mul := D.rep.act_mul
        act_mem := fun g v w hw => D.rep.act_mem g v.1 w hw }
    K := pullbackSpace D.p (Subtype.val : V → Ψ.O)
    paraK := hK
    p := pullbackProj D.p (Subtype.val : V → Ψ.O)
    addK := fun v : V =>
      (inferInstance : AddCommGroup (pullbackProj D.p (Subtype.val : V → Ψ.O) ⁻¹' {v}))
    modK := fun v : V =>
      (inferInstance : Module ℝ (pullbackProj D.p (Subtype.val : V → Ψ.O) ⁻¹' {v}))
    B := D.B.restrictOpen hV
    actK := act
    p_smul := fun g k => (h1 g _).symm
    isStrongBundleMap_smul := fun g => by
      have e : (fun v : V => (p1hmRestr Ψ V hV hs).act.smul g v) = _root_.id := funext (h1 g)
      have h := StrongBundle.IsStrongBundleMap.id (D.B.restrictOpen hV)
      rw [← e] at h
      exact h
    fiber := fun v : V => (pullbackFiberCLE (P := D.p) (f := (Subtype.val : V → Ψ.O)) v).trans
      (D.fiber v.1)
    fiber_smul := fun g k => (h2 g _).symm }

/-- The lift of a vector over `v ∈ V`. -/
theorem p1hmDat_lift (v : V) (w : D.rep.L v.1) :
    (((p1hmDat D V hV hs).lift v w : pullbackSpace D.p (Subtype.val : V → Ψ.O))).1.2 =
      D.lift v.1 w := rfl

/-- **The restricted section**: `v ↦ lift_v(g(v))` is the restriction of `x ↦ lift_x(g(x))`. -/
theorem p1hmDat_sec (g : ∀ x, D.rep.L x)
    (hg : IsSection D.p fun x => D.lift x (g x)) :
    (fun v : V => ((p1hmDat D V hV hs).lift v (g v.1) :
      pullbackSpace D.p (Subtype.val : V → Ψ.O))) =
      restrictSection D.p V (fun x => D.lift x (g x)) hg := rfl

end Dat

/-! ## 2. Bundle data on another full subcategory -/

section CoB

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ} {S S' : Set (StableMap om m k d)}
  {hf : ∀ α ∈ S, ∀ β ∈ S, Finite (StableMap.Iso α β)}
  {hf' : ∀ α ∈ S', ∀ β ∈ S', Finite (StableMap.Iso α β)} {Ψ : (gwSub S hf).Uniformizer}
  {F : Type 1} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Bundle data over a chart** as bundle data over the same chart on another full
subcategory. -/
def p1hmCoB (B : GwIsoBunData Ψ F) (h : ∀ x, (Ψ.obj x).1 ∈ S') :
    GwIsoBunData (p1hmCo (hf' := hf') Ψ h) F where
  rep :=
    { L := B.rep.L
      isClosed_L := B.rep.isClosed_L
      act := B.rep.act
      act_one := B.rep.act_one
      act_mul := B.rep.act_mul
      act_mem := B.rep.act_mem }
  K := B.K
  topK := B.topK
  t2K := B.t2K
  paraK := B.paraK
  p := B.p
  addK := B.addK
  modK := B.modK
  B := B.B
  actK := B.actK
  p_smul := B.p_smul
  isStrongBundleMap_smul := B.isStrongBundleMap_smul
  fiber := B.fiber
  fiber_smul := B.fiber_smul

end CoB

/-! ## 3. Bundle charts with forms -/

section Forms

variable {d : ℝ} (A : P1zbB d) (V : Set A.O) [Nonempty V] (hV : IsOpen V)

/-- **The restriction of a bundle chart with forms** to a nonempty open set `V ⊆ O`: the vector
`(v, k)` over `v = p(k)` represents `ξ` if `k` does. -/
def p1hmBR : P1zbB d :=
  have hp : ParacompactSpace V := A.P.paracompactSpace_subtype V
  have hK : ParacompactSpace (pullbackSpace A.p (Subtype.val : V → A.O)) :=
    paracompactSpace_pullbackSpace (A.P.restrictOpen hV) A.B
  { O := V
    paraO := hp
    P := A.P.restrictOpen hV
    ob := fun v => A.ob v.1
    K := pullbackSpace A.p (Subtype.val : V → A.O)
    paraK := hK
    p := pullbackProj A.p (Subtype.val : V → A.O)
    B := A.B.restrictOpen hV
    Rep := fun k ξ => A.Rep k.1.2
      (cast (congrArg (fun q => Form E2 (A.ob q).dom)
        (show k.1.1.1 = A.p k.1.2 from k.2.symm)) ξ) }

variable {A}

/-- **The conditions pass to the restriction.** -/
theorem p1hmBR_good (h : A.Good) : (p1hmBR A V hV).Good where
  ex := by
    rintro ⟨⟨⟨v, hv⟩, k⟩, hk⟩
    change A.p k = v at hk
    subst hk
    exact h.ex k
  uniq := by
    rintro ⟨⟨⟨v, hv⟩, k⟩, hk⟩ ⟨⟨⟨v', hv'⟩, k'⟩, hk'⟩ e f ξ h1 h2
    change A.p k = v at hk
    change A.p k' = v' at hk'
    subst hk
    subst hk'
    have e' : A.p k = A.p k' := congrArg Subtype.val e
    have e2 : k = k' := h.uniq k k' e' f ξ h1 h2
    subst e2
    rfl
  rigid := fun v f => h.rigid v.1 f
  inj := fun v v' f => Subtype.ext (h.inj v.1 v'.1 f)

/-- **The inclusion of the restriction** is a local comparison at every point. -/
theorem p1hmBR_locAt (h : A.Good) (v : V) : P1zbLocAt (p1hmBR A V hV) A v v.1 := by
  have hp : ParacompactSpace V := A.P.paracompactSpace_subtype V
  have hK : ParacompactSpace (pullbackSpace A.p (Subtype.val : V → A.O)) :=
    paracompactSpace_pullbackSpace (A.P.restrictOpen hV) A.B
  let L := A.B.restrictIso hV
  have hl : MBLocIso (A.B.restrictOpen hV) A.B (Subtype.val : V → A.O)
      (fun q : pullbackSpace A.p (Subtype.val : V → A.O) => q.1.2) univ V :=
    ⟨L.covers, ⟨_, L.base⟩, ⟨_, L.zero⟩, ⟨_, _, L.oneVal_Φ₁, L.one⟩⟩
  refine ⟨univ, V, Subtype.val, fun q => q.1.2, mem_univ _, rfl, hl,
    fun x _ => ⟨StableMap.Iso.refl _⟩,
    fun (x : V) _ => ⟨(pullbackFiberCLE (P := A.p) (f := (Subtype.val : V → A.O)) x :
      (pullbackProj A.p (Subtype.val : V → A.O) ⁻¹' {x}) →L[ℝ] A.p ⁻¹' {x.1}), fun k => ?_⟩, ?_⟩
  · rfl
  rintro ⟨⟨⟨v, hv⟩, k⟩, hk⟩ -
  change A.p k = v at hk
  subst hk
  intro f
  obtain rfl := h.rigid _ f
  have e1 : ∀ ξ : Form E2 (A.ob (A.p k)).dom,
      (StableMap.Iso.refl (A.ob (A.p k))).symm.φ.pullbackForm ξ = ξ :=
    fun ξ => NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
  have e2 : ∀ ξ : Form E2 (A.ob (A.p k)).dom,
      (StableMap.Iso.refl (A.ob (A.p k))).φ.pullbackForm ξ = ξ :=
    fun ξ => NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
  exact ⟨fun ξ h => (e1 ξ).symm ▸ h, fun ξ h => (e2 ξ).symm ▸ h⟩

variable {B : P1zbB d} (W : Set B.O) [Nonempty W] (hW : IsOpen W)

/-- **The local comparison passes to the restrictions** of both charts. -/
theorem p1hmBR_loc (hA : A.Good) (hB : B.Good) (h : P1zbLoc A B) :
    P1zbLoc (p1hmBR A V hV) (p1hmBR B W hW) := fun v w e =>
  ((p1hmBR_locAt V hV hA v).trans (h v.1 w.1 e)).trans (p1hmBR_locAt W hW hB w).symm

end Forms

end GWMemoir
