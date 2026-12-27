import SFT.Lift.FiberFunctor
import Polyfold.Chapter17.PolyfoldConstructionExamples

/-!
# The topology of the category of elements and the proper covering functor

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 17.1.1, 17.1.8 and 17.8.1. Let `C` be a groupoidal category with a metrizable topology on `|C|` and with a polyfold structure `S`,
and let `D` be a functor from `C` to finite sets (`FiberFunctor`).

* **`LocalSystem S D`**: for every uniformizer `Ψ : G ⋉ O → C` of `S` a finite `G`-set `Sh Ψ` and bijections `T_x : Sh Ψ → D(Ψ(x))`, `x ∈ O`, which are equivariant, `D(Ψ(g, x)) (T_x d) = T_{gx}(g d)`,
  and compatible with the transitions: for the elements `a = (x, φ, x')` of `M(Ψ, Ψ')` the statement `D(φ)(T_x d) = T'_{x'} d'` stays true near an `a` at which it is true. The action of `G` on `Sh Ψ`
  need not be trivial.
* `LocalSystem.tr a : Sh Ψ → Sh Ψ'`: the map `T'_{x'}⁻¹ ∘ D(φ) ∘ T_x`; `isLocallyConstant_tr`, `tr_unit`, `tr_inv`, `tr_mul`.
* **`LocalSystem.hat Ψ : G ⋉ (Sh Ψ × O) → ∫D`**, `(d, x) ↦ (Ψ(x), T_x d)`: a fully faithful functor, injective on objects.
* `LocalSystem.topE`: the finest topology on `|∫D|` for which the maps `x ↦ |(Ψ(x), T_x d)|` are continuous. These maps are open (`isOpenMap_q`), `|∫D| → |C|` is continuous, `hat Ψ` induces an open embedding of
  `G \ (Sh Ψ × O)` onto the preimage of the footprint of `Ψ` (`isOpenEmbedding_hat`, `range_hat`), and the topology is metrizable (`metrizable_topE`).
* **`LocalSystem.total`**: `∫D` as a groupoidal category with topology (Definition 17.1.1). **`LocalSystem.isProperCoveringGCT`**: if every class has a uniformizer which is centred at it and no `D(α)` is empty, then
  `∫D → C` is a proper covering functor (Definition 17.8.1).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open Polyfold Polyfold.EpGroupoid.Examples

noncomputable section

universe u

namespace SFT

variable {C : GCT.{u}}

/-- **Local triviality of a functor `D` along the uniformizers of a polyfold structure**: for every uniformizer `Ψ : G ⋉ O → C` a finite `G`-set `Sh Ψ` and equivariant bijections `T_x : Sh Ψ → D(Ψ(x))`
which are locally constant along the transitions. -/
structure LocalSystem (S : C.PolyfoldConstruction) (D : FiberFunctor C.toGroupoidalCategory) : Type (u + 1) where
  /-- The model of the fibres over `Ψ`. -/
  Sh : S.Unif → Type u
  /-- The action of the group of `Ψ` on the model of the fibres. -/
  [act : ∀ Ψ : S.Unif, MulAction Ψ.1.G (Sh Ψ)]
  [fin : ∀ Ψ : S.Unif, Finite (Sh Ψ)]
  /-- The bijection `T_x : Sh Ψ → D(Ψ(x))`. -/
  T : ∀ (Ψ : S.Unif) (x : Ψ.1.O), Sh Ψ ≃ D.V (Ψ.1.obj x)
  /-- `D(Ψ(g, x)) (T_x d) = T_{g x} (g d)`. -/
  equivariant : ∀ (Ψ : S.Unif) (g : Ψ.1.G) (x : Ψ.1.O) (d : Sh Ψ),
    D.act (Ψ.1.functor.mor (g, x)) (D.objMk _ (T Ψ x d)) (Ψ.1.functor.src_mor (g, x)).symm = D.objMk _ (T Ψ (g • x) (g • d))
  /-- If `D(φ)(T_x d) = T'_{x'} d'` at the element `(x, φ, x')` of `M(Ψ, Ψ')`, then this holds near it. -/
  locallyConstant : ∀ (Ψ Ψ' : S.Unif) (a₀ : S.Tr Ψ Ψ') (d : Sh Ψ) (d' : Sh Ψ'),
    D.act a₀.mor (D.objMk _ (T Ψ a₀.src d)) a₀.src_mor.symm = D.objMk _ (T Ψ' a₀.tgt d') →
      ∀ᶠ a : S.Tr Ψ Ψ' in 𝓝 a₀, D.act a.mor (D.objMk _ (T Ψ a.src d)) a.src_mor.symm = D.objMk _ (T Ψ' a.tgt d')

attribute [instance] LocalSystem.act LocalSystem.fin

namespace LocalSystem

variable {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} (L : LocalSystem S D)

/-- `Sh Ψ` carries the discrete topology. -/
instance (Ψ : S.Unif) : TopologicalSpace (L.Sh Ψ) := ⊥

instance (Ψ : S.Unif) : DiscreteTopology (L.Sh Ψ) := ⟨rfl⟩

instance (Ψ : S.Unif) : ParacompactSpace (L.Sh Ψ × Ψ.1.O) := MPolyfold.paracompactSpace_prod (discretePolyfold (L.Sh Ψ)) Ψ.1.P

/-- The object `(Ψ(x), T_x d)` of `∫D`. -/
def pt (Ψ : S.Unif) (d : L.Sh Ψ) (x : Ψ.1.O) : D.EObj := D.objMk _ (L.T Ψ x d)

variable {L}

theorem base_pt (Ψ : S.Unif) (d : L.Sh Ψ) (x : Ψ.1.O) : D.base (L.pt Ψ d x) = Ψ.1.obj x := rfl

theorem exists_pt {Ψ : S.Unif} {x : Ψ.1.O} {e : D.EObj} (h : D.base e = Ψ.1.obj x) : ∃ d, L.pt Ψ d x = e := by
  obtain ⟨v, rfl⟩ := FiberFunctor.exists_mk h
  exact ⟨(L.T Ψ x).symm v, by rw [pt, Equiv.apply_symm_apply]⟩

theorem pt_injective {Ψ : S.Unif} {d d' : L.Sh Ψ} {x x' : Ψ.1.O} (h : L.pt Ψ d x = L.pt Ψ d' x') : d = d' ∧ x = x' := by
  have hx : x = x' := Ψ.1.injective_obj (congrArg D.base h)
  subst hx
  exact ⟨(L.T Ψ x).injective (FiberFunctor.mk_injective h), rfl⟩

variable (L)

/-! ## 1. The maps of the fibres along the transitions -/

variable {Ψ Ψ' Ψ'' : S.Unif}

theorem exists_tr (a : S.Tr Ψ Ψ') (d : L.Sh Ψ) : ∃ d', L.pt Ψ' d' a.tgt = D.act a.mor (L.pt Ψ d a.src) a.src_mor.symm := exists_pt a.tgt_mor

/-- **The map `T'_{x'}⁻¹ ∘ D(φ) ∘ T_x : Sh Ψ → Sh Ψ'`** at `a = (x, φ, x') ∈ M(Ψ, Ψ')`. -/
def tr (a : S.Tr Ψ Ψ') (d : L.Sh Ψ) : L.Sh Ψ' := (L.exists_tr a d).choose

theorem tr_spec (a : S.Tr Ψ Ψ') (d : L.Sh Ψ) : D.act a.mor (L.pt Ψ d a.src) a.src_mor.symm = L.pt Ψ' (L.tr a d) a.tgt := (L.exists_tr a d).choose_spec.symm

theorem tr_eq_iff {a : S.Tr Ψ Ψ'} {d : L.Sh Ψ} {d' : L.Sh Ψ'} : L.tr a d = d' ↔ D.act a.mor (L.pt Ψ d a.src) a.src_mor.symm = L.pt Ψ' d' a.tgt := by
  rw [L.tr_spec]
  exact ⟨fun h => by rw [h], fun h => (pt_injective h).1⟩

theorem eventually_tr (a₀ : S.Tr Ψ Ψ') (d : L.Sh Ψ) : ∀ᶠ a in 𝓝 a₀, L.tr a d = L.tr a₀ d :=
  (L.locallyConstant Ψ Ψ' a₀ d _ (L.tr_spec a₀ d)).mono fun _ h => L.tr_eq_iff.2 h

/-- **`tr a d` is locally constant in `a`.** -/
theorem isLocallyConstant_tr (d : L.Sh Ψ) : IsLocallyConstant fun a : S.Tr Ψ Ψ' => L.tr a d := (IsLocallyConstant.iff_eventually_eq _).2 fun a => L.eventually_tr a d

theorem continuous_tr (d : L.Sh Ψ) : Continuous fun a : S.Tr Ψ Ψ' => L.tr a d := (L.isLocallyConstant_tr d).continuous

theorem tr_unit (x : Ψ.1.O) (d : L.Sh Ψ) : L.tr (S.toTr (GroupoidStr.TransitionSet.unit x)) d = d := L.tr_eq_iff.2 (FiberFunctor.act_unit' _ _)

theorem tr_inv (a : S.Tr Ψ Ψ') (d : L.Sh Ψ) : L.tr (S.toTr (GroupoidStr.TransitionSet.inv a)) (L.tr a d) = d := by
  refine L.tr_eq_iff.2 ?_
  refine Eq.trans ?_ (FiberFunctor.act_inv_act a.mor (L.pt Ψ d a.src) a.src_mor.symm)
  exact FiberFunctor.act_congr rfl (L.tr_spec a d).symm _ _

theorem tr_comp (a : S.Tr Ψ' Ψ'') (b : S.Tr Ψ Ψ') (h : a.src = b.tgt) (d : L.Sh Ψ) :
    L.tr (S.toTr (GroupoidStr.TransitionSet.comp a b (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt h))) d = L.tr a (L.tr b d) := by
  have hc := GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt h
  refine L.tr_eq_iff.2 ((FiberFunctor.act_comp' a.mor b.mor hc _ _).trans ?_)
  refine Eq.trans (FiberFunctor.act_congr rfl ?_ _ a.src_mor.symm) (L.tr_spec a _)
  exact (L.tr_spec b d).trans (by rw [h])

theorem tr_mul (p : MPolyfold.fibredProduct (fun a : S.Tr Ψ' Ψ'' => a.src) (fun a : S.Tr Ψ Ψ' => a.tgt)) (d : L.Sh Ψ) :
    L.tr (S.toTr (GroupoidStr.TransitionSet.mul p)) d = L.tr p.1.1 (L.tr p.1.2 d) := L.tr_comp p.1.1 p.1.2 p.2 d

theorem tr_injective (a : S.Tr Ψ Ψ') : Injective (L.tr a) := fun d d' h => by rw [← L.tr_inv a d, h, L.tr_inv]

theorem tr_surjective (a : S.Tr Ψ Ψ') : Surjective (L.tr a) := fun d => ⟨L.tr (S.toTr (GroupoidStr.TransitionSet.inv a)) d, by
  have h := L.tr_inv (S.toTr (GroupoidStr.TransitionSet.inv a)) d
  rwa [show S.toTr (GroupoidStr.TransitionSet.inv (S.toTr (GroupoidStr.TransitionSet.inv a))) = a from GroupoidStr.TransitionSet.inv_inv a] at h⟩

/-- On `M(Ψ, Ψ)` the map at `(x, Ψ(g, x), g x)` is the action of `g`. -/
theorem tr_hat (g : Ψ.1.G) (x : Ψ.1.O) (d : L.Sh Ψ) : L.tr (S.hat Ψ (g, x)) d = g • d := L.tr_eq_iff.2 (L.equivariant Ψ g x d)

/-! ## 2. The functor `G ⋉ (Sh Ψ × O) → ∫D` -/

/-- **The functor `Ψ̂ : G ⋉ (Sh Ψ × O) → ∫D`**, `(d, x) ↦ (Ψ(x), T_x d)`, `(g, (d, x)) ↦ (Ψ(g, x), T_x d)`. -/
def hat (Ψ : S.Unif) : GroupoidFunctor (GroupoidStr.translation Ψ.1.G (L.Sh Ψ × Ψ.1.O)) D.groupoid where
  obj p := L.pt Ψ p.1 p.2
  mor q := ⟨(Ψ.1.functor.mor (q.1, q.2.2), L.pt Ψ q.2.1 q.2.2), (Ψ.1.functor.src_mor (q.1, q.2.2)).symm⟩
  src_mor _ := rfl
  tgt_mor q := L.equivariant Ψ q.1 q.2.2 q.2.1
  mor_comp q r h := by
    have h1 : q.2 = r.1 • r.2 := h
    have h2 : D.groupoid.src ⟨(Ψ.1.functor.mor (q.1, q.2.2), L.pt Ψ q.2.1 q.2.2), (Ψ.1.functor.src_mor (q.1, q.2.2)).symm⟩ =
        D.groupoid.tgt ⟨(Ψ.1.functor.mor (r.1, r.2.2), L.pt Ψ r.2.1 r.2.2), (Ψ.1.functor.src_mor (r.1, r.2.2)).symm⟩ := by
      refine Eq.trans ?_ (L.equivariant Ψ r.1 r.2.2 r.2.1).symm
      change L.pt Ψ q.2.1 q.2.2 = _
      rw [h1]; rfl
    refine FiberFunctor.EMor.ext ?_ (FiberFunctor.groupoid_comp_of h2).2.symm
    refine Eq.trans ?_ (FiberFunctor.groupoid_comp_of h2).1.symm
    exact Ψ.1.functor.mor_comp (q.1, q.2.2) (r.1, r.2.2) (congrArg Prod.snd h1)
  mor_unit p := FiberFunctor.EMor.ext (Ψ.1.functor.mor_unit p.2) rfl

@[simp] theorem hat_obj (p : L.Sh Ψ × Ψ.1.O) : (L.hat Ψ).obj p = L.pt Ψ p.1 p.2 := rfl

theorem injective_hat (Ψ : S.Unif) : Injective (L.hat Ψ).obj := fun _ _ h => Prod.ext (pt_injective h).1 (pt_injective h).2

theorem exists_hat_mor {p p' : L.Sh Ψ × Ψ.1.O} {b : D.EMor} (hs : D.groupoid.src b = L.pt Ψ p.1 p.2) (ht : D.groupoid.tgt b = L.pt Ψ p'.1 p'.2) :
    ∃ g : Ψ.1.G, g • p = p' ∧ (L.hat Ψ).mor (g, p) = b := by
  obtain ⟨g, hg, hm⟩ := Ψ.1.toUniformizer.exists_smul_eq_mor (q := p.2) (q' := p'.2) (φ := b.φ) (b.2.symm.trans (congrArg D.base hs)) (congrArg D.base ht)
  have h : (L.hat Ψ).mor (g, p) = b := FiberFunctor.EMor.ext hm hs.symm
  refine ⟨g, L.injective_hat Ψ ?_, h⟩
  exact ((L.hat Ψ).tgt_mor (g, p)).symm.trans ((congrArg D.groupoid.tgt h).trans ht)

theorem full_hat (Ψ : S.Unif) : (L.hat Ψ).toFunctor.Full := (GroupoidFunctor.full_iff _).2 fun p p' b hs ht => by
  obtain ⟨g, hg, h⟩ := L.exists_hat_mor hs ht
  exact ⟨(g, p), rfl, hg, h⟩

theorem faithful_hat (Ψ : S.Unif) : (L.hat Ψ).toFunctor.Faithful := (GroupoidFunctor.faithful_iff _).2 fun q r hs ht h => by
  have h1 : q.2 = r.2 := hs
  have h2 : (q.1, q.2.2) = (r.1, r.2.2) := Ψ.1.toUniformizer.mor_injective (congrArg (fun b : D.EMor => b.φ) h)
  exact Prod.ext (congrArg (fun r : Ψ.1.G × Ψ.1.O => r.1) h2) h1

/-! ## 3. The topology of `|∫D|` -/

/-- `x ↦ |(Ψ(x), T_x d)|`. -/
def q (Ψ : S.Unif) (d : L.Sh Ψ) (x : Ψ.1.O) : D.groupoid.OrbitSpace := D.groupoid.π (L.pt Ψ d x)

theorem q_eq_iff {d : L.Sh Ψ} {x : Ψ.1.O} {d' : L.Sh Ψ'} {x' : Ψ'.1.O} : L.q Ψ d x = L.q Ψ' d' x' ↔ ∃ a : S.Tr Ψ Ψ', a.src = x ∧ a.tgt = x' ∧ L.tr a d = d' := by
  refine (D.groupoid.π_eq_π_iff).trans (FiberFunctor.isomorphic_iff.trans ?_)
  constructor
  · rintro ⟨φ, h, he⟩
    exact ⟨S.toTr ⟨x, φ, x', h.symm, congrArg D.base he⟩, rfl, rfl, L.tr_eq_iff.2 he⟩
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact ⟨a.mor, a.src_mor.symm, L.tr_spec a d⟩

/-- **The topology of `|∫D|`**: the finest one for which all maps `x ↦ |(Ψ(x), T_x d)|` are continuous. -/
@[instance_reducible]
def topE : TopologicalSpace D.groupoid.OrbitSpace := ⨆ i : Σ Ψ : S.Unif, L.Sh Ψ, coinduced (L.q i.1 i.2) inferInstance

theorem isOpen_topE_iff {W : Set D.groupoid.OrbitSpace} : IsOpen[L.topE] W ↔ ∀ (Ψ : S.Unif) (d : L.Sh Ψ), IsOpen (L.q Ψ d ⁻¹' W) := by
  rw [topE, isOpen_iSup_iff]
  exact ⟨fun h Ψ d => h ⟨Ψ, d⟩, fun h i => h i.1 i.2⟩

theorem continuous_q (Ψ : S.Unif) (d : L.Sh Ψ) : @Continuous _ _ _ L.topE (L.q Ψ d) := by
  let _ := L.topE
  exact ⟨fun W hW => (L.isOpen_topE_iff.1 hW) Ψ d⟩

/-- **The maps `x ↦ |(Ψ(x), T_x d)|` are open.** -/
theorem isOpenMap_q (Ψ : S.Unif) (d : L.Sh Ψ) : @IsOpenMap _ _ _ L.topE (L.q Ψ d) := by
  let _ := L.topE
  intro W hW
  refine L.isOpen_topE_iff.2 fun Ψ' d' => ?_
  have h : L.q Ψ' d' ⁻¹' (L.q Ψ d '' W) = (fun a : S.Tr Ψ Ψ' => a.tgt) '' ((fun a : S.Tr Ψ Ψ' => a.src) ⁻¹' W ∩ (fun a : S.Tr Ψ Ψ' => L.tr a d) ⁻¹' {d'}) := by
    ext x'
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨a, rfl, rfl, h1⟩ := L.q_eq_iff.1 h
      exact ⟨a, ⟨hx, h1⟩, rfl⟩
    · rintro ⟨a, ⟨hx, h1⟩, rfl⟩
      exact ⟨a.src, hx, L.q_eq_iff.2 ⟨a, rfl, rfl, h1⟩⟩
  rw [h]
  exact (S.isLocalScDiffeo_trTgt Ψ Ψ').isOpenMap _ ((hW.preimage (S.continuous_trSrc Ψ Ψ')).inter ((L.isLocallyConstant_tr d).isOpen_fiber d'))

theorem proj_q (d : L.Sh Ψ) (x : Ψ.1.O) : D.proj.orbitMap (L.q Ψ d x) = C.toGroupoidStr.π (Ψ.1.obj x) := rfl

/-- **`|∫D| → |C|` is continuous.** -/
theorem continuous_proj : @Continuous _ _ L.topE _ D.proj.orbitMap := by
  let _ := L.topE
  exact ⟨fun W hW => L.isOpen_topE_iff.2 fun Ψ _ => hW.preimage Ψ.1.continuous_π_obj⟩

theorem orbitMap_hat (p : L.Sh Ψ × Ψ.1.O) : (L.hat Ψ).orbitMap ((GroupoidStr.translation Ψ.1.G (L.Sh Ψ × Ψ.1.O)).π p) = L.q Ψ p.1 p.2 := rfl

theorem injective_orbitMap_hat (Ψ : S.Unif) : Injective (L.hat Ψ).orbitMap := fun z z' h => by
  induction z using Quotient.inductionOn with | h p => ?_
  induction z' using Quotient.inductionOn with | h p' => ?_
  obtain ⟨b, hs, ht⟩ := D.groupoid.π_eq_π_iff.1 h
  obtain ⟨g, hg, -⟩ := L.exists_hat_mor hs ht
  exact (GroupoidStr.π_eq_π_iff _).2 ⟨(g, p), rfl, hg⟩

/-- **`Ψ̂` induces an open embedding `G \ (Sh Ψ × O) → |∫D|`.** -/
theorem isOpenEmbedding_hat (Ψ : S.Unif) : @IsOpenEmbedding _ _ _ L.topE (L.hat Ψ).orbitMap := by
  let _ := L.topE
  have hq : Continuous fun p : L.Sh Ψ × Ψ.1.O => L.q Ψ p.1 p.2 := continuous_prod_of_discrete_left.2 fun d => L.continuous_q Ψ d
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hq.quotient_lift _) (L.injective_orbitMap_hat Ψ) fun W hW => ?_
  have h : (L.hat Ψ).orbitMap '' W = ⋃ d : L.Sh Ψ, L.q Ψ d '' {x | (GroupoidStr.translation Ψ.1.G (L.Sh Ψ × Ψ.1.O)).π (d, x) ∈ W} := by
    ext y
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Quotient.inductionOn with | h p => exact ⟨p.1, p.2, hz, rfl⟩
    · rintro ⟨d, x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  rw [h]
  exact isOpen_iUnion fun d => L.isOpenMap_q Ψ d _ (hW.preimage ((continuous_quot_mk (r := _)).comp (continuous_const.prodMk continuous_id)))

/-- **The image of `|Ψ̂|` is the preimage of the footprint of `Ψ`.** -/
theorem range_hat (Ψ : S.Unif) : range (L.hat Ψ).orbitMap = D.proj.orbitMap ⁻¹' Ψ.1.footprint := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    induction z using Quotient.inductionOn with | h p => exact Ψ.1.π_obj_mem_footprint p.2
  · intro hy
    induction y using Quotient.inductionOn with | h e => ?_
    obtain ⟨x, hx⟩ := Ψ.1.mem_footprint_iff.1 hy
    obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 hx.symm
    obtain ⟨d, hd⟩ := exists_pt (L := L) (Ψ := Ψ) (x := x) (e := D.act φ e h1.symm) h2
    refine ⟨(GroupoidStr.translation Ψ.1.G (L.Sh Ψ × Ψ.1.O)).π (d, x), ?_⟩
    exact (D.groupoid.π_eq_π_iff.2 (FiberFunctor.isomorphic_iff.2 ⟨φ, h1.symm, hd.symm⟩)).symm

theorem metrizable_translation (Ψ : S.Unif) : MetrizableSpace (GroupoidStr.translation Ψ.1.G (L.Sh Ψ × Ψ.1.O)).OrbitSpace :=
  metrizableSpace_translation_orbitSpace (isScSmoothMap_sheet_smul' Ψ.1.smooth_smul (L.Sh Ψ))

/-- **The topology of `|∫D|` is metrizable** if the footprints of the uniformizers cover `|C|`. -/
theorem metrizable_topE (hcov : S.HasCoveringUniformizers) : @MetrizableSpace _ L.topE := by
  let _ := L.topE
  let _ := metrizableSpaceMetric C.toGroupoidStr.OrbitSpace
  refine metrizableSpace_of_pullback D.proj.orbitMap L.continuous_proj fun z => ?_
  obtain ⟨Ψ, hΨ⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ z)
  refine ⟨Ψ.1.footprint, Ψ.1.isOpen_footprint, hΨ, ?_⟩
  rw [← L.range_hat Ψ]
  have := L.metrizable_translation Ψ
  exact (L.isOpenEmbedding_hat Ψ).isEmbedding.toHomeomorph.symm.isEmbedding.metrizableSpace

/-- **`∫D` as a groupoidal category with topology** (Definition 17.1.1). -/
def total (hcov : S.HasCoveringUniformizers) : GCT.{u} where
  toGroupoidalCategory := D.elements
  top := L.topE
  metrizable := L.metrizable_topE hcov

/-- The projection `∫D → C` as a functor of groupoidal categories with topology. -/
def totalProj (hcov : S.HasCoveringUniformizers) : GroupoidFunctor (L.total hcov).toGroupoidStr C.toGroupoidStr := D.proj

/-! ## 4. The proper covering functor -/

include L in
/-- The sets `D(α)` are finite. -/
theorem finite_V (hcov : S.HasCoveringUniformizers) (α : C.Obj) : Finite (D.V α) := by
  obtain ⟨Ψ, hΨ⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (C.toGroupoidStr.π α))
  obtain ⟨x, hx⟩ := Ψ.1.mem_footprint_iff.1 hΨ
  obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 hx
  have : Finite (D.V (Ψ.1.obj x)) := Finite.of_equiv _ (L.T Ψ x)
  subst h2
  rw [← h1] at this
  exact Finite.of_equiv _ (D.map φ)

/-- Every class of `C` has a uniformizer which is centred at an object of the class. -/
def HasCentredUniformizers (S : C.PolyfoldConstruction) : Prop := ∀ z : C.OrbitSpace, ∃ (Ψ : S.Unif) (o : Ψ.1.O), Ψ.1.toUniformizer.FixesPoint o ∧ C.toGroupoidStr.π (Ψ.1.obj o) = z

/-- **Definition 17.8.1 (3) for `∫D → C`**: over the footprint of a uniformizer `Ψ` which is centred at `o` the space `|∫D|` is the disjoint union of the open sets `(Y × O)/G`, `Y` an orbit of `G` on `Sh Ψ`. -/
theorem evenlyCovered (Ψ : S.Unif) {o : Ψ.1.O} (ho : Ψ.1.toUniformizer.FixesPoint o) : letI := L.topE
    (D.proj.orbitMap ⁻¹' {C.toGroupoidStr.π (Ψ.1.obj o)}).Finite ∧
      ∃ (Uz : Set C.OrbitSpace) (V : D.groupoid.OrbitSpace → Set D.groupoid.OrbitSpace), IsOpen Uz ∧ C.toGroupoidStr.π (Ψ.1.obj o) ∈ Uz ∧
        (∀ y ∈ D.proj.orbitMap ⁻¹' {C.toGroupoidStr.π (Ψ.1.obj o)}, IsOpen (V y) ∧ y ∈ V y) ∧
        (D.proj.orbitMap ⁻¹' {C.toGroupoidStr.π (Ψ.1.obj o)}).PairwiseDisjoint V ∧ D.proj.orbitMap ⁻¹' Uz = ⋃ y ∈ D.proj.orbitMap ⁻¹' {C.toGroupoidStr.π (Ψ.1.obj o)}, V y := by
  let _ := L.topE
  have hfib : ∀ y ∈ D.proj.orbitMap ⁻¹' {C.toGroupoidStr.π (Ψ.1.obj o)}, ∃ d, L.q Ψ d o = y := by
    intro y hy
    obtain ⟨z, rfl⟩ : y ∈ range (L.hat Ψ).orbitMap := by
      rw [L.range_hat]
      have : D.proj.orbitMap y = _ := hy
      rw [mem_preimage, this]
      exact Ψ.1.π_obj_mem_footprint o
    induction z using Quotient.inductionOn with | h p => ?_
    obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 hy
    obtain ⟨g, hg, -⟩ := Ψ.1.toUniformizer.exists_smul_eq_mor (q := p.2) (q' := o) h1 h2
    have : p.2 = o := by rw [← ho g⁻¹, ← hg, inv_smul_smul]
    exact ⟨p.1, by rw [← this]; rfl⟩
  -- the class of `(d, x)` determines the class of `(d, o)`
  have key : ∀ {d d' : L.Sh Ψ} {x x' : Ψ.1.O}, L.q Ψ d x = L.q Ψ d' x' → L.q Ψ d o = L.q Ψ d' o := by
    intro d d' x x' h
    obtain ⟨b, hs, ht⟩ := D.groupoid.π_eq_π_iff.1 h
    obtain ⟨g, hg, -⟩ := L.exists_hat_mor (p := (d, x)) (p' := (d', x')) hs ht
    refine D.groupoid.π_eq_π_iff.2 ⟨(L.hat Ψ).mor (g, (d, o)), rfl, ((L.hat Ψ).tgt_mor _).trans ?_⟩
    change L.pt Ψ (g • d) (g • o) = _
    rw [ho g, show g • d = d' from congrArg Prod.fst hg]
  refine ⟨(finite_range fun d => L.q Ψ d o).subset hfib, Ψ.1.footprint, fun y => ⋃ d ∈ {d | L.q Ψ d o = y}, range (L.q Ψ d), Ψ.1.isOpen_footprint, Ψ.1.π_obj_mem_footprint o, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨isOpen_biUnion fun d _ => (L.isOpenMap_q Ψ d).isOpen_range, ?_⟩
    obtain ⟨d, hd⟩ := hfib y hy
    exact mem_biUnion (show d ∈ {d | L.q Ψ d o = y} from hd) ⟨o, hd⟩
  · intro y _ y' _ hne
    refine Set.disjoint_left.2 fun w hw hw' => hne ?_
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at hw hw'
    obtain ⟨d, hd, x, hx⟩ := hw
    obtain ⟨d', hd', x', hx'⟩ := hw'
    rw [← hd, ← hd']
    exact key (hx.trans hx'.symm)
  · ext w
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · intro hw
      rw [← L.range_hat] at hw
      obtain ⟨z, rfl⟩ := hw
      induction z using Quotient.inductionOn with | h p => exact ⟨L.q Ψ p.1 o, rfl, p.1, rfl, p.2, rfl⟩
    · rintro ⟨y, -, d, -, x, rfl⟩
      exact Ψ.1.π_obj_mem_footprint x

/-- **`∫D → C` is a proper covering functor** (Definition 17.8.1), if every class has a centred uniformizer and no `D(α)` is empty. -/
theorem isProperCoveringGCT [∀ α, Nonempty (D.V α)] (hcov : S.HasCoveringUniformizers) (hcent : HasCentredUniformizers S) : (L.totalProj hcov).IsProperCoveringGCT where
  continuous_orbitMap := L.continuous_proj
  surjective_orbitMap := D.surjective_orbitMap
  finite_fiber := by
    have := L.finite_V hcov
    exact D.finite_fiber
  surjective_obj := D.surjective_obj
  evenlyCovered z := by
    obtain ⟨Ψ, o, ho, rfl⟩ := hcent z
    exact L.evenlyCovered Ψ ho
  bijective_fibredMor := D.bijective_fibredMor

end LocalSystem

end SFT
