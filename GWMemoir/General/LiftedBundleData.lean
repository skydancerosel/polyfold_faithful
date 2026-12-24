import GWMemoir.General.LiftedUniformizer
import GWMemoir.P1Ka1
import GWMemoir.G2C3

/-!
# The strong bundle over a good uniformizing family, with the action of the automorphism group

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 91–94; J. Fish,
H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definitions 2.6.1–2.6.8 and 17.7.2.

Let `V` be the parameter set `O` of a good uniformizing family `q = (a, v, η) ↦ α_q` centred at `α`, with
the automorphism group `G`.  The restriction to `O` of the strong bundle `K̂`, with the action of `G`,
is written in the form used by the strong bundle uniformizers.

* `P1BgBase.interOpen`: the base retraction over an open subset of the base.
* **`isStrongBundleMap_of_fibreMaps`**: a map of bundles `{(u, ξ) | u ∈ O, P_{u₁} ξ = ξ}`, over an
  sc-smooth map of the bases, which is given on the fibres by an sc-smooth family of linear maps on
  the levels `(n, n)` and `(n, n + 1)`, is a strong bundle map.
* `UniformizingDomain.formFam`, `UniformizingDomain.bundleBase`: the projections `ρ_a` of `F` and the
  retraction onto `O`; `UniformizingDomain.mem_total_iff`: the total space consists of the points
  `(q, ξ)` of `K̂` with `q ∈ O`.
* **`UniformizingDomain.bundleData`**: the strong bundle `K̂ → O`, on which `G` acts by strong bundle
  maps, with the fibres `L(q) = {ξ ∈ F | ρ_a ξ = ξ}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Bundles over retracts -/

section Abstract

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}

/-- **The base retraction over an open subset of the base.** -/
def _root_.GWMemoir.P1BgBase.interOpen (DB : P1BgBase O Φ) {N : Set ((parDom V W) 0)}
    (hN : IsOpen N) : P1BgBase (O ∩ N) Φ where
  r := DB.r.restrictIn hN
  retract_eq := by rw [ScRetraction.restrictIn_retract, DB.retract_eq]
  isOpen := (DB.r.isScSmooth.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage DB.isOpen hN).inter hN
  fst u hu := DB.fst u hu.1.1
  rad u hu := DB.rad u hu.1.1

variable (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (DB : P1BgBase O Φ)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)}
  (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀' : O') {Φ' : P1FibFam V'}
  (DB' : P1BgBase O' Φ')

/-- **Strong bundle maps from families of fibre maps**: a map `M` over an sc-smooth `τ : O → O'` which
reads `(u, ξ) ↦ (τ u, A(u) ξ)`, for a family `A` of bounded linear maps which is sc-smooth together
with its part of level `1`, is a strong bundle map. -/
theorem isStrongBundleMap_of_fibreMaps {τ : ULift.{1} O → ULift.{1} O'}
    (hτ : (saUPolyR hO o₀).IsScSmoothMap (saUPolyR hO' o₀') τ)
    {A : (parDom V W) 0 → Φ.X 0 →L[ℝ] Φ'.X 0} (hA : P1BvFib univ A)
    {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, ((M k).down : (parDom V' W') 0 × Φ'.X 0) =
      ((τ (p1bgP Φ k)).down.1, A k.down.1.1 k.down.1.2)) :
    (p1bgBundle hO o₀ DB).IsStrongBundleMap (p1bgBundle hO' o₀' DB') τ M := by
  have hcov : ∀ k, p1bgP Φ' (M k) = τ (p1bgP Φ k) := fun k =>
    ULift.ext _ _ (Subtype.ext (congrArg Prod.fst (hM k)))
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  have hU : ∀ x ∈ (univ : Set (ULift.{1} O)), x.down.1 ∈ (univ : Set ((parDom V W) 0)) :=
    fun _ _ => mem_univ _
  have h0 := p1bt6_map0 hO o₀ DB hO' o₀' DB' (U := univ) hτ isOpen_univ hU
    (A := fun p => A p.1 p.2) hA.sm (M := M) fun k _ => hM k
  have h1 := p1bt6_map1 hO o₀ DB hO' o₀' DB' (U := univ) hτ isOpen_univ hU
    (A := fun p => A p.1 p.2) hA₁ hAA (M := M) fun k _ => hM k
  have hone : MapsTo M (p1bgBundle hO o₀ DB).oneSet (p1bgBundle hO' o₀' DB').oneSet := fun k hk =>
    (p1bt6_mem hO o₀ DB hO' o₀' DB' (U := univ) (A := fun p => A p.1 p.2) hAA (M := M)
      (τ := τ) (fun k _ => hM k) (mem_univ _) (mem_univ _) hk).1
  refine ⟨hcov, fun x => ?_, h0, hone, ?_⟩
  · have hext : ∀ a b : p1bgP (O := O') Φ' ⁻¹' {τ x}, (a.1.down.1).2 = (b.1.down.1).2 → a = b :=
      fun a b h => (p1bgFibEquiv Φ' (τ x)).injective (Subtype.ext h)
    have L := isLinearMap_p1bgFib (O := O) Φ x
    have L' := isLinearMap_p1bgFib (O := O') Φ' (τ x)
    have hsnd : ∀ k : p1bgP (O := O) Φ ⁻¹' {x},
        ((fiberRestrict (p1bgP Φ) (p1bgP Φ') τ M hcov x k).1.down.1).2 =
          A x.down.1 (k.1.down.1).2 := fun k => by
      have e : (k.1.down.1).1 = x.down.1 :=
        congrArg (fun z : ULift.{1} O => z.down.1) (show p1bgP Φ k.1 = x from k.2)
      refine (congrArg Prod.snd (hM k.1)).trans ?_
      change A (k.1.down.1).1 (k.1.down.1).2 = _
      rw [e]
    refine ⟨fun a b => hext _ _ ?_, fun c a => hext _ _ ?_⟩
    · refine (hsnd (a + b)).trans (Eq.trans ?_ (L'.map_add _ _).symm)
      refine (congrArg (A x.down.1) (L.map_add a b)).trans ((map_add _ _ _).trans ?_)
      exact (congrArg₂ (· + ·) (hsnd a) (hsnd b)).symm
    · refine (hsnd (c • a)).trans (Eq.trans ?_ (L'.map_smul _ _).symm)
      refine (congrArg (A x.down.1) (L.map_smul c a)).trans ((map_smul _ _ _).trans ?_)
      exact (congrArg (c • ·) (hsnd a)).symm
  · have e : oneRestrict (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') M hone =
        p1bt6Map1 hO o₀ DB hO' o₀' DB' M := by
      funext y
      refine (p1bgBundle hO' o₀' DB').oneVal_injective ?_
      exact (p1bt6_oneVal_map1 hO o₀ DB hO' o₀' DB' (U := univ) (A := fun p => A p.1 p.2) hAA
        (M := M) (τ := τ) (fun k _ => hM k) (mem_univ _) (mem_univ _)).symm
    rw [e]
    exact h1

/-- A family which is constant in the parameter. -/
lemma p1BvFib_const {X Y : ScBanach} (S : ScOperator X Y) :
    P1BvFib (V := V) (W := W) univ fun _ => S 0 where
  sm := (S.comp ((parDom V W).prodSndOp X)).isScSmooth (by
    rw [univ_prod_univ]; exact isScDomain_univ _)
  ex := by
    let S₁ : ScOperator X.shift Y.shift :=
      ⟨fun n => S (n + 1), fun n w => S.incl_comm (n + 1) w⟩
    refine ⟨fun p => S 1 p.2, (S₁.comp ((parDom V W).prodSndOp X.shift)).isScSmooth (by
      rw [univ_prod_univ]; exact isScDomain_univ _), fun _ _ ζ => S.toBase_comm 1 ζ⟩

end Abstract

/-! ## 2. The bundle over a good uniformizing family -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom}

namespace UniformizingDomain

/-- **The projections `ρ_a` of the space `F`** as a family of sc-operators. -/
def formFam (_ : D.UniformizingDomain o hβ hT) (J : AlmostComplexStructure E Q) :
    P1FibFam (α.dom.nodes → ℂ) :=
  p1btFam (HolAtlas.formSplicing (δ := δ) (h0 := D.centre.pos.le) (hmono := D.centre.mono) (D.JJ J) o hβ
      D.centre.smooth
      (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep D.deep le_rfl)
    (HolAtlas.mem_formSplicing_V D.deep D.centre.smooth _ D.centre.sep) (HolAtlas.neckRadius_pos D.σ)
    (HolAtlas.formSplicing_proj_zero D.deep D.centre.smooth _ D.centre.sep)

variable (V : D.UniformizingDomain o hβ hT) (J : AlmostComplexStructure E Q)

lemma formFam_X : (V.formFam J).X = D.Fu J := rfl

/-- **The retraction onto `O`.** -/
def bundleBase : P1BgBase V.dom (V.formFam J) :=
  P1BgBase.interOpen (coreBase _ D.isOpen_parOpen (V.formFam J) fun a ha =>
    (HolAtlas.mem_coreSplicing_V α.continuous α.matching D.constr_dense D.deep D.constr_pt_mem a).1
      ha) V.isOpen

variable {V J} in
/-- **The points of the total space** are the points `(q, ξ)` of `K̂` with `q ∈ O`. -/
theorem mem_total_iff {x : D.ParSp 0 × D.Fu J 0} :
    x ∈ p1bgK (O := V.dom) (Φ := V.formFam J) ↔ x ∈ D.hatTotal J o hβ ∧ x.1 ∈ V.W :=
  ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

variable {V J} in
/-- **The fibres**: `ρ_a ξ = ξ` for `ξ` in the fibre of `K̂` over `q`. -/
theorem formFam_apply_iff (q : V.Space) (w : D.Fu J 0) :
    (V.formFam J).P q.down.1.1 0 w = w ↔ w ∈ hatFibre J (par q) 0 := by
  rw [mem_hatFibre_zero]
  exact ⟨fun h => ⟨q.down.2.1, h⟩, fun h => h.2⟩

/-- The total space of the bundle over `O`. -/
abbrev Total : Type 1 := P1bgY (O := V.dom) (V.formFam J)

/-- The projection of the bundle over `O`. -/
abbrev proj : V.Total J → V.Space := p1bgP (O := V.dom) (V.formFam J)

instance (q : V.Space) : AddCommGroup (V.proj J ⁻¹' {q}) :=
  p1bgFibAddCommGroup (O := V.dom) (V.formFam J) q

instance (q : V.Space) : Module ℝ (V.proj J ⁻¹' {q}) :=
  p1bgFibModule (O := V.dom) (V.formFam J) q

/-- **The strong bundle `K̂ → O`** (Definition 2.6.5 of the book). -/
def bundle : StrongBundle V.polyfold (V.proj J) :=
  p1bgBundle V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J)

/-- A bounded operator in the universe of the category. -/
def _root_.GWMemoir.General.upMap {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : X →L[ℝ] Y) : ULift.{1} X →L[ℝ] ULift.{1} Y :=
  ((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := Y)).symm : Y →L[ℝ] _).comp
    (S.comp ((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := X)) : ULift.{1} X →L[ℝ] _))

@[simp] lemma _root_.GWMemoir.General.upMap_down {X Y : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : X →L[ℝ] Y) (v : ULift.{1} X) :
    (upMap S v).down = S v.down := rfl

lemma formFam_act (g : StableMap.Iso α α) (q : V.Space) (w : D.Fu J 0)
    (h : (V.formFam J).P q.down.1.1 0 w = w) :
    (V.formFam J).P (D.act g q.down.1).1 0 (D.actF J g 0 w) = D.actF J g 0 w :=
  (act_mem_hatTotal (x := (q.down.1, w)) g (⟨q.down.2.1, h⟩ : (q.down.1, w) ∈ D.hatTotal J o hβ)).2

/-- **The fibres `L(q) = {ξ ∈ F | ρ_a ξ = ξ}`** with the action `ξ ↦ ξ ∘ Tg⁻¹` of `G`. -/
def bundleRep : GwIsoBunRep (uniformizer V) (ULift.{1} (D.Fu J 0)) where
  L q := p1fLU (V.formFam J) (show V.Space from q).down.1.1
  isClosed_L _ := (p1f_isClosed_L (V.formFam J) _).preimage ContinuousLinearEquiv.ulift.continuous
  act g := upMap (D.actF J (show V.Grp from g).down 0)
  act_one v := ULift.ext _ _ (actF_one (J := J) v.down)
  act_mul g h v := ULift.ext _ _ (actF_mul (J := J) (show V.Grp from g).down
    (show V.Grp from h).down v.down)
  act_mem g q v hv := (p1f_mem_LU (V.formFam J)).2
    (V.formFam_act J (show V.Grp from g).down q v.down ((p1f_mem_LU (V.formFam J)).1 hv))

/-- **The action `g ∗ (q, ξ) = (g ∗ q, ξ ∘ Tg⁻¹)`** on the total space over `O`. -/
@[instance_reducible] def bundleAct : MulAction V.Grp (V.Total J) where
  smul g k := ULift.up ⟨(D.act g.down k.down.1.1, D.actF J g.down 0 k.down.1.2),
    mem_total_iff.2 ⟨act_mem_hatTotal g.down (mem_total_iff.1 k.down.2).1,
      V.invariant g.down _ k.down.2.1.1 k.down.2.1.2⟩⟩
  one_smul k := ULift.ext _ _ (Subtype.ext (Prod.ext (D.act_one k.down.1.1)
    (actF_one (J := J) k.down.1.2)))
  mul_smul f g k := ULift.ext _ _ (Subtype.ext (Prod.ext (D.act_mul f.down g.down k.down.1.1)
    (actF_mul (J := J) f.down g.down k.down.1.2)))

/-- **`G` acts on `K̂ → O` by strong bundle maps.** -/
theorem isStrongBundleMap_bundleAct (g : V.Grp) :
    (V.bundle J).IsStrongBundleMap (V.bundle J) (fun q => g • q)
      (fun k => (V.bundleAct J).toSMul.smul g k) :=
  isStrongBundleMap_of_fibreMaps V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J)
    V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J) (smooth_smul g)
    (p1BvFib_const (D.actF J g.down)) fun _ => rfl

/-- The fibre of the total space over a point. -/
def bundleFib (q : V.Space) :
    (V.proj J ⁻¹' {q}) ≃L[ℝ] p1bgFib (V.formFam J) q where
  toLinearEquiv := (p1bgFibEquiv (V.formFam J) q).linearEquiv ℝ
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp
    continuous_uliftDown).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

/-- **The strong bundle over a good uniformizing family**, as the data of a strong bundle uniformizer
(§3.6, pp. 91–94): the restriction of `K̂` to `O`, the action of `G` on it by strong bundle maps, and
the fibres `L(q) = {ξ ∈ F | ρ_a ξ = ξ}`. -/
def bundleData : GwIsoBunData (uniformizer V) (ULift.{1} (D.Fu J 0)) where
  rep := V.bundleRep J
  K := V.Total J
  p := V.proj J
  addK q := p1bgFibAddCommGroup (O := V.dom) (V.formFam J) q
  modK q := p1bgFibModule (O := V.dom) (V.formFam J) q
  B := V.bundle J
  actK := V.bundleAct J
  p_smul _ _ := rfl
  isStrongBundleMap_smul g := V.isStrongBundleMap_bundleAct J g
  fiber q := (V.bundleFib J (show V.Space from q)).trans (p1fUpCLE (V.formFam J) _)
  fiber_smul _ _ := rfl

variable {V J} in
/-- **The fibre `L(q)` is the fibre of `K̂` over `q`.** -/
theorem mem_bundleData_L (q : V.Space) (w : ULift.{1} (D.Fu J 0)) :
    w ∈ (V.bundleData J).rep.L q ↔ w.down ∈ hatFibre J (par q) 0 :=
  (p1f_mem_LU _).trans (formFam_apply_iff q w.down)

end UniformizingDomain

end GoodData

end GWMemoir.General
