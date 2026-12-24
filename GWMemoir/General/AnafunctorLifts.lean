import GWMemoir.General.ProductPolyfolds
import Polyfold.Chapter17.ModelEquivalence

/-!
# Maps of polyfolds which depend on choices

A construction `α ↦ α'` which depends on the choice of an additional structure `s` on `α`, and which assigns to a
morphism `α → β` and to choices `s` on `α`, `t` on `β` a morphism `α'_s → β'_t`, compatible with the composition, gives a
map of the orbit spaces.  The example is the stabilization of the domain of a stable map, HWZ, *Applications of Polyfold
Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Lemma 2.17 and Proposition 2.18: the choice is a contraction of the
unstable components.

* `Anafunctor`: the choices and the values on the morphisms.
* `LocalLift`: near a point of a uniformizer, an sc-smooth family of choices with values in a uniformizer of the target.
* `LocalLift.isContinuous_of_germs`: the values on the morphisms are continuous, if they are along germs of transitions.
* **`Anafunctor.localLifts`**: local lifts near every point define `LocalLifts` of the models, and so
  **`Anafunctor.scMap`**, an sc-smooth map of the polyfolds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter
open Polyfold Polyfold.EPLocalization GCT GroupoidStr

noncomputable section

namespace GWMemoir.General

universe u v

private lemma isScSmoothOn_sigmaMk_comp {Y ι : Type u} {X : ι → Type u} [TopologicalSpace Y] [T2Space Y]
    [ParacompactSpace Y] [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, ParacompactSpace (X i)]
    {Q : MPolyfold Y} (P : ∀ i, MPolyfold (X i)) (i : ι) {f : Y → X i} {U : Set Y} (h : Q.IsScSmoothOn (P i) f U) :
    Q.IsScSmoothOn (MPolyfold.sigma P) (Sigma.mk i ∘ f) U :=
  MPolyfold.IsScSmoothOn.comp (MPolyfold.isLocalScDiffeo_sigmaMk P i).isScSmoothMap h (mapsTo_univ _ _)

/-- **A functor which depends on choices.** -/
structure Anafunctor {Obj Mor Obj' Mor' : Type u} (G : GroupoidStr Obj Mor) (G' : GroupoidStr Obj' Mor') where
  /-- The choices. -/
  St : Type v
  /-- The object to which a choice belongs. -/
  base : St → Obj
  /-- The value. -/
  obj : St → Obj'
  /-- The value on a morphism, for choices on the source and on the target. -/
  mor : Mor → St → St → Mor'
  src_mor : ∀ φ s t, base s = G.src φ → base t = G.tgt φ → G'.src (mor φ s t) = obj s
  tgt_mor : ∀ φ s t, base s = G.src φ → base t = G.tgt φ → G'.tgt (mor φ s t) = obj t
  mor_comp : ∀ φ ψ s t r, G.src φ = G.tgt ψ → base s = G.src ψ → base t = G.tgt ψ → base r = G.tgt φ →
    mor (G.comp φ ψ) s r = G'.comp (mor φ t r) (mor ψ s t)
  mor_unit : ∀ s, mor (G.unit (base s)) s s = G'.unit (obj s)

variable {C C' : GCT.{u}} (A : Anafunctor.{u, v} C.toGroupoidStr C'.toGroupoidStr) {S : C.PolyfoldConstruction}
  (S' : C'.PolyfoldConstruction)

/-- **A local lift**: over an open subset `V` of a uniformizer an sc-smooth map `f` into a uniformizer of the target and
choices `s_q` on `Ψ(q)` with the values `Ψ'(f(q))`. -/
structure LocalLift (Ψ : S.Unif) where
  /-- The uniformizer of the target. -/
  target : S'.Unif
  /-- The open set. -/
  V : Set Ψ.1.O
  isOpen : IsOpen V
  /-- The map of the parameters. -/
  f : Ψ.1.O → target.1.O
  smooth : Ψ.1.P.IsScSmoothOn target.1.P f V
  /-- The choices. -/
  s : Ψ.1.O → A.St
  base_s : ∀ q ∈ V, A.base (s q) = Ψ.1.obj q
  obj_s : ∀ q ∈ V, A.obj (s q) = target.1.obj (f q)

namespace LocalLift

variable {A S'} {Ψ Ψ₁ Ψ₂ Ψ₃ : S.Unif} (l₁ : LocalLift A S' Ψ₁) (l₂ : LocalLift A S' Ψ₂) (l₃ : LocalLift A S' Ψ₃)

/-- The transition of the target over a morphism `Ψ₁(q₁) → Ψ₂(q₂)`. -/
def trans (φ : C.Mor) (q₁ : Ψ₁.1.O) (q₂ : Ψ₂.1.O) (h₁ : q₁ ∈ l₁.V) (h₂ : q₂ ∈ l₂.V)
    (hs : C.toGroupoidStr.src φ = Ψ₁.1.obj q₁) (ht : C.toGroupoidStr.tgt φ = Ψ₂.1.obj q₂) :
    S'.Tr l₁.target l₂.target :=
  ⟨l₁.f q₁, A.mor φ (l₁.s q₁) (l₂.s q₂), l₂.f q₂,
    (A.src_mor _ _ _ ((l₁.base_s _ h₁).trans hs.symm) ((l₂.base_s _ h₂).trans ht.symm)).trans (l₁.obj_s _ h₁),
    (A.tgt_mor _ _ _ ((l₁.base_s _ h₁).trans hs.symm) ((l₂.base_s _ h₂).trans ht.symm)).trans (l₂.obj_s _ h₂)⟩

lemma trans_congr {φ φ' : C.Mor} {q₁ q₁' : Ψ₁.1.O} {q₂ q₂' : Ψ₂.1.O} {h₁ : q₁ ∈ l₁.V} {h₂ : q₂ ∈ l₂.V}
    {hs : C.toGroupoidStr.src φ = Ψ₁.1.obj q₁} {ht : C.toGroupoidStr.tgt φ = Ψ₂.1.obj q₂} {h₁' : q₁' ∈ l₁.V}
    {h₂' : q₂' ∈ l₂.V} {hs' : C.toGroupoidStr.src φ' = Ψ₁.1.obj q₁'} {ht' : C.toGroupoidStr.tgt φ' = Ψ₂.1.obj q₂'}
    (e : φ = φ') (e₁ : q₁ = q₁') (e₂ : q₂ = q₂') :
    l₁.trans l₂ φ q₁ q₂ h₁ h₂ hs ht = l₁.trans l₂ φ' q₁' q₂' h₁' h₂' hs' ht' := by
  subst e e₁ e₂; rfl

/-- The value on a transition. -/
def lift (a : {a : S.Tr Ψ₁ Ψ₂ // a.src ∈ l₁.V ∧ a.tgt ∈ l₂.V}) : S'.Tr l₁.target l₂.target :=
  l₁.trans l₂ a.1.mor a.1.src a.1.tgt a.2.1 a.2.2 a.1.src_mor a.1.tgt_mor

/-- The values on the transitions between two local lifts are continuous. -/
def IsContinuous : Prop := Continuous (l₁.lift l₂)

/-- **Continuity along germs of transitions**: it suffices that through every transition `a₀` there is a continuous germ
`Φ` of transitions with values `Φ'(f(q))`, `Φ'` a continuous germ of transitions of the target. -/
theorem isContinuous_of_germs (h : ∀ a₀ : S.Tr Ψ₁ Ψ₂, a₀.src ∈ l₁.V → a₀.tgt ∈ l₂.V →
    ∃ (Φ : Ψ₁.1.O → S.Tr Ψ₁ Ψ₂) (Φ' : l₁.target.1.O → S'.Tr l₁.target l₂.target), Φ a₀.src = a₀ ∧
      ContinuousAt Φ a₀.src ∧ (∀ᶠ q in 𝓝 a₀.src, (Φ q).src = q) ∧ ContinuousAt Φ' (l₁.f a₀.src) ∧
      ∀ᶠ q in 𝓝 a₀.src, ∀ hq, l₁.lift l₂ ⟨Φ q, hq⟩ = Φ' (l₁.f q)) : l₁.IsContinuous l₂ := by
  refine continuous_iff_continuousAt.2 fun ⟨a₀, ha₀⟩ => ?_
  obtain ⟨Φ, Φ', h0, hΦ, hs, hΦ', he⟩ := h a₀ ha₀.1 ha₀.2
  have hsrc : Tendsto (fun a : S.Tr Ψ₁ Ψ₂ => a.src) (𝓝 a₀) (𝓝 a₀.src) := (S.continuous_trSrc Ψ₁ Ψ₂).tendsto a₀
  -- near `a₀` the transitions are determined by their source
  have hinj : ∀ᶠ a in 𝓝 a₀, Φ a.src = a := by
    obtain ⟨W, haW, hW⟩ := (S.isLocalScDiffeo_trSrc Ψ₁ Ψ₂).isDLocalHomeo a₀
    have h1 : Tendsto (fun a : S.Tr Ψ₁ Ψ₂ => Φ a.src) (𝓝 a₀) (𝓝 a₀) := by
      have := hΦ.tendsto.comp hsrc
      rwa [h0] at this
    have hWn := hW.isOpen.mem_nhds haW
    filter_upwards [h1.eventually hWn, hWn, hsrc.eventually hs] with a h2 h3 h4
    exact hW.injOn h2 h3 h4
  have hv : Tendsto (Subtype.val : {a : S.Tr Ψ₁ Ψ₂ // a.src ∈ l₁.V ∧ a.tgt ∈ l₂.V} → S.Tr Ψ₁ Ψ₂)
      (𝓝 ⟨a₀, ha₀⟩) (𝓝 a₀) := continuousAt_subtype_val
  have hf : ContinuousAt l₁.f a₀.src := l₁.smooth.continuousOn.continuousAt (l₁.isOpen.mem_nhds ha₀.1)
  have h3 : ContinuousAt (fun a : {a : S.Tr Ψ₁ Ψ₂ // a.src ∈ l₁.V ∧ a.tgt ∈ l₂.V} => Φ' (l₁.f a.1.src)) ⟨a₀, ha₀⟩ :=
    (hΦ'.tendsto.comp hf.tendsto).comp (hsrc.comp hv)
  refine h3.congr ?_
  filter_upwards [hv.eventually hinj, (hsrc.comp hv).eventually he] with a h4 h5
  have h6 : (Φ a.1.src).src ∈ l₁.V ∧ (Φ a.1.src).tgt ∈ l₂.V := by rw [h4]; exact a.2
  refine (h5 h6).symm.trans (congrArg (l₁.lift l₂) (Subtype.ext h4))

end LocalLift

namespace Anafunctor

open LocalLift

variable {A S'} (c : S.CoveringFamily) (c' : S'.CoveringFamily) (l : ∀ x : S.ModelObj c.Ψ, LocalLift A S' (c.Ψ x.1))

/-- The uniformizers of a covering family together with the targets of the local lifts. -/
def enlarge : S'.CoveringFamily where
  ι := c'.ι ⊕ S.ModelObj c.Ψ
  Ψ := Sum.elim c'.Ψ fun x => (l x).target
  cover := eq_univ_of_univ_subset (c'.cover ▸ iUnion_subset fun i =>
    subset_iUnion (fun j => (Sum.elim c'.Ψ (fun x => (l x).target) j).1.footprint) (Sum.inl i))

/-- The domain of the local lift at `x`, as a set of objects of the model. -/
def dom (x : S.ModelObj c.Ψ) : Set (S.ModelObj c.Ψ) := Sigma.mk x.1 '' (l x).V

/-- The point of the uniformizer. -/
def pt (x y : S.ModelObj c.Ψ) : (c.Ψ x.1).1.O := sigmaProj x.1 x.2 y

variable {c}

lemma pt_mk (x : S.ModelObj c.Ψ) (q : (c.Ψ x.1).1.O) : pt c x ⟨x.1, q⟩ = q := by
  exact sigmaProj_mk _ _ _

variable {l}

lemma pt_mem {x y : S.ModelObj c.Ψ} (h : y ∈ dom c l x) : pt c x y ∈ (l x).V := by
  obtain ⟨q, hq, rfl⟩ := h; rw [pt_mk]; exact hq

lemma obj_pt {x y : S.ModelObj c.Ψ} (h : y ∈ dom c l x) : S.modelObjMap c.Ψ y = (c.Ψ x.1).1.obj (pt c x y) := by
  obtain ⟨q, hq, rfl⟩ := h; rw [pt_mk]; rfl

variable (l)

/-- The value of the lift at `x` on the objects. -/
def liftObj (x y : S.ModelObj c.Ψ) : S'.ModelObj (enlarge c c' l).Ψ := ⟨Sum.inr x, (l x).f (pt c x y)⟩

/-- The value on a morphism. -/
def liftMor (x x' : S.ModelObj c.Ψ) (φ : S.ModelMor c.Ψ)
    (h : (S.modelGroupoid c.Ψ).src φ ∈ dom c l x ∧ (S.modelGroupoid c.Ψ).tgt φ ∈ dom c l x') :
    S'.ModelMor (enlarge c c' l).Ψ :=
  ⟨(Sum.inr x, Sum.inr x'), (l x).trans (l x') φ.2.mor _ _ (pt_mem h.1) (pt_mem h.2)
    (φ.2.src_mor.trans (obj_pt h.1)) (φ.2.tgt_mor.trans (obj_pt h.2))⟩

lemma liftMor_congr {x x' : S.ModelObj c.Ψ} {φ φ' : S.ModelMor c.Ψ} (e : φ = φ')
    (h : (S.modelGroupoid c.Ψ).src φ ∈ dom c l x ∧ (S.modelGroupoid c.Ψ).tgt φ ∈ dom c l x') :
    liftMor c' l x x' φ h = liftMor c' l x x' φ' (e ▸ h) := by
  subst e; rfl

lemma liftMor_comp {x x' x'' : S.ModelObj c.Ψ} {φ ψ : S.ModelMor c.Ψ}
    (hc : (S.modelGroupoid c.Ψ).src φ = (S.modelGroupoid c.Ψ).tgt ψ)
    (h₁ : (S.modelGroupoid c.Ψ).src φ ∈ dom c l x' ∧ (S.modelGroupoid c.Ψ).tgt φ ∈ dom c l x'')
    (h₂ : (S.modelGroupoid c.Ψ).src ψ ∈ dom c l x ∧ (S.modelGroupoid c.Ψ).tgt ψ ∈ dom c l x')
    (h₃ : (S.modelGroupoid c.Ψ).src ((S.modelGroupoid c.Ψ).comp φ ψ) ∈ dom c l x ∧
      (S.modelGroupoid c.Ψ).tgt ((S.modelGroupoid c.Ψ).comp φ ψ) ∈ dom c l x'') :
    liftMor c' l x x'' ((S.modelGroupoid c.Ψ).comp φ ψ) h₃ =
      (S'.modelGroupoid (enlarge c c' l).Ψ).comp (liftMor c' l x' x'' φ h₁) (liftMor c' l x x' ψ h₂) := by
  have hc' : C.toGroupoidStr.src φ.2.mor = C.toGroupoidStr.tgt ψ.2.mor :=
    φ.2.src_mor.trans ((congrArg (S.modelObjMap c.Ψ) hc).trans ψ.2.tgt_mor.symm)
  have e₁ := (S.modelGroupoid c.Ψ).src_comp φ ψ hc
  have e₂ := (S.modelGroupoid c.Ψ).tgt_comp φ ψ hc
  have hm := PolyfoldConstruction.modelGroupoid_comp_mor hc
  have b₁ : A.base ((l x).s (pt c x ((S.modelGroupoid c.Ψ).src ψ))) = C.toGroupoidStr.src ψ.2.mor :=
    ((l x).base_s _ (pt_mem h₂.1)).trans ((obj_pt h₂.1).symm.trans ψ.2.src_mor.symm)
  have b₂ : A.base ((l x').s (pt c x' ((S.modelGroupoid c.Ψ).tgt ψ))) = C.toGroupoidStr.tgt ψ.2.mor :=
    ((l x').base_s _ (pt_mem h₂.2)).trans ((obj_pt h₂.2).symm.trans ψ.2.tgt_mor.symm)
  have b₃ : A.base ((l x'').s (pt c x'' ((S.modelGroupoid c.Ψ).tgt φ))) = C.toGroupoidStr.tgt φ.2.mor :=
    ((l x'').base_s _ (pt_mem h₁.2)).trans ((obj_pt h₁.2).symm.trans φ.2.tgt_mor.symm)
  have hsrc : (l x').s (pt c x' ((S.modelGroupoid c.Ψ).src φ)) = (l x').s (pt c x' ((S.modelGroupoid c.Ψ).tgt ψ)) := by
    rw [hc]
  have hd : C'.toGroupoidStr.src (liftMor c' l x' x'' φ h₁).2.mor =
      C'.toGroupoidStr.tgt (liftMor c' l x x' ψ h₂).2.mor := by
    refine (liftMor c' l x' x'' φ h₁).2.src_mor.trans (Eq.trans ?_ (liftMor c' l x x' ψ h₂).2.tgt_mor.symm)
    change (l x').target.1.obj ((l x').f (pt c x' ((S.modelGroupoid c.Ψ).src φ))) =
      (l x').target.1.obj ((l x').f (pt c x' ((S.modelGroupoid c.Ψ).tgt ψ)))
    rw [hc]
  refine Eq.trans ?_ (PolyfoldConstruction.modelGroupoid_comp_of _ _ hd).symm
  refine congrArg (Sigma.mk (Sum.inr x, Sum.inr x'')) (TransitionSet.ext ?_ ?_ ?_)
  · change (l x).f (pt c x ((S.modelGroupoid c.Ψ).src ((S.modelGroupoid c.Ψ).comp φ ψ))) =
      (l x).f (pt c x ((S.modelGroupoid c.Ψ).src ψ))
    rw [e₁]
  · change A.mor ((S.modelGroupoid c.Ψ).comp φ ψ).2.mor
      ((l x).s (pt c x ((S.modelGroupoid c.Ψ).src ((S.modelGroupoid c.Ψ).comp φ ψ))))
      ((l x'').s (pt c x'' ((S.modelGroupoid c.Ψ).tgt ((S.modelGroupoid c.Ψ).comp φ ψ)))) =
      C'.toGroupoidStr.comp (A.mor φ.2.mor ((l x').s (pt c x' ((S.modelGroupoid c.Ψ).src φ)))
        ((l x'').s (pt c x'' ((S.modelGroupoid c.Ψ).tgt φ))))
        (A.mor ψ.2.mor ((l x).s (pt c x ((S.modelGroupoid c.Ψ).src ψ)))
          ((l x').s (pt c x' ((S.modelGroupoid c.Ψ).tgt ψ))))
    rw [e₁, e₂, hm, hsrc]
    exact A.mor_comp _ _ _ _ _ hc' b₁ b₂ b₃
  · change (l x'').f (pt c x'' ((S.modelGroupoid c.Ψ).tgt ((S.modelGroupoid c.Ψ).comp φ ψ))) =
      (l x'').f (pt c x'' ((S.modelGroupoid c.Ψ).tgt φ))
    rw [e₂]

lemma liftMor_comp_of_eq {x x' x'' : S.ModelObj c.Ψ} {φ ψ : S.ModelMor c.Ψ}
    (hc : (S.modelGroupoid c.Ψ).src φ = (S.modelGroupoid c.Ψ).tgt ψ)
    (h₁ : (S.modelGroupoid c.Ψ).src φ ∈ dom c l x' ∧ (S.modelGroupoid c.Ψ).tgt φ ∈ dom c l x'')
    (h₂ : (S.modelGroupoid c.Ψ).src ψ ∈ dom c l x ∧ (S.modelGroupoid c.Ψ).tgt ψ ∈ dom c l x')
    {r : (S.ModelObj c.Ψ × S.ModelObj c.Ψ) × S.ModelMor c.Ψ} (hr : r = ((x, x''), (S.modelGroupoid c.Ψ).comp φ ψ))
    (h₃ : (S.modelGroupoid c.Ψ).src r.2 ∈ dom c l r.1.1 ∧ (S.modelGroupoid c.Ψ).tgt r.2 ∈ dom c l r.1.2) :
    liftMor c' l r.1.1 r.1.2 r.2 h₃ =
      (S'.modelGroupoid (enlarge c c' l).Ψ).comp (liftMor c' l x' x'' φ h₁) (liftMor c' l x x' ψ h₂) := by
  subst hr
  exact liftMor_comp c' l hc h₁ h₂ h₃

lemma liftMor_unit {x y : S.ModelObj c.Ψ} (hy : y ∈ dom c l x)
    (h : (S.modelGroupoid c.Ψ).src ((S.modelGroupoid c.Ψ).unit y) ∈ dom c l x ∧
      (S.modelGroupoid c.Ψ).tgt ((S.modelGroupoid c.Ψ).unit y) ∈ dom c l x) :
    liftMor c' l x x ((S.modelGroupoid c.Ψ).unit y) h =
      (S'.modelGroupoid (enlarge c c' l).Ψ).unit (liftObj c' l x y) := by
  refine congrArg (Sigma.mk (Sum.inr x, Sum.inr x)) (TransitionSet.ext rfl ?_ rfl)
  change A.mor (C.toGroupoidStr.unit (S.modelObjMap c.Ψ y)) ((l x).s (pt c x y)) ((l x).s (pt c x y)) =
    C'.toGroupoidStr.unit ((l x).target.1.obj ((l x).f (pt c x y)))
  rw [obj_pt hy, ← (l x).base_s _ (pt_mem hy), ← (l x).obj_s _ (pt_mem hy)]
  exact A.mor_unit _

/-- The values on the morphisms are continuous. -/
theorem continuous_liftMor (hl : ∀ x x', (l x).IsContinuous (l x')) (x x' : S.ModelObj c.Ψ) :
    Continuous fun φ : {φ : S.ModelMor c.Ψ // (S.modelGroupoid c.Ψ).src φ ∈ dom c l x ∧
      (S.modelGroupoid c.Ψ).tgt φ ∈ dom c l x'} => liftMor c' l x x' φ.1 φ.2 := by
  let e : {a : S.Tr (c.Ψ x.1) (c.Ψ x'.1) // a.src ∈ (l x).V ∧ a.tgt ∈ (l x').V} →
      {φ : S.ModelMor c.Ψ // (S.modelGroupoid c.Ψ).src φ ∈ dom c l x ∧ (S.modelGroupoid c.Ψ).tgt φ ∈ dom c l x'} :=
    fun a => ⟨S.morMk c.Ψ (x.1, x'.1) a.1, ⟨_, a.2.1, rfl⟩, ⟨_, a.2.2, rfl⟩⟩
  have hi : IsInducing e := by
    have h1 : IsInducing (S.morMk c.Ψ (x.1, x'.1) ∘ (Subtype.val :
        {a : S.Tr (c.Ψ x.1) (c.Ψ x'.1) // a.src ∈ (l x).V ∧ a.tgt ∈ (l x').V} → _)) :=
      IsOpenEmbedding.sigmaMk.isInducing.comp IsInducing.subtypeVal
    exact IsInducing.of_comp (h1.continuous.subtype_mk _) continuous_subtype_val h1
  have hb : Bijective e := by
    constructor
    · intro a b h
      exact Subtype.ext (sigma_mk_injective (β := fun p : c.ι × c.ι => S.Tr (c.Ψ p.1) (c.Ψ p.2))
        (i := (x.1, x'.1)) (congrArg Subtype.val h))
    · rintro ⟨⟨⟨i, j⟩, a⟩, ⟨q, hq, h⟩, ⟨q', hq', h'⟩⟩
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
      obtain ⟨h1', h2'⟩ := Sigma.mk.inj_iff.1 h'
      dsimp only at h1 h1'
      subst h1 h1'
      exact ⟨⟨a, by rw [← eq_of_heq h2]; exact hq, by rw [← eq_of_heq h2']; exact hq'⟩, rfl⟩
  let E := (Equiv.ofBijective e hb).toHomeomorphOfIsInducing hi
  refine E.comp_continuous_iff'.1 ?_
  refine (((continuous_sigmaMk (σ := fun p : (enlarge c c' l).ι × (enlarge c c' l).ι =>
    S'.Tr ((enlarge c c' l).Ψ p.1) ((enlarge c c' l).Ψ p.2)) (i := (Sum.inr x, Sum.inr x'))).comp (hl x x')).congr ?_)
  intro a
  refine congrArg (Sigma.mk (Sum.inr x, Sum.inr x')) ?_
  exact LocalLift.trans_congr _ _ rfl (pt_mk x a.1.src).symm (pt_mk x' a.1.tgt).symm

variable (hx : ∀ x : S.ModelObj c.Ψ, x.2 ∈ (l x).V) (hl : ∀ x x', (l x).IsContinuous (l x'))

/-- **The local lifts of the models** given by local lifts near every point. -/
def localLifts : LocalLifts (S.modelEP c.Ψ) (S'.modelEP (enlarge c c' l).Ψ) (S.ModelObj c.Ψ) where
  cover :=
    { set := dom c l
      isOpen := fun x => IsOpenEmbedding.sigmaMk.isOpenMap _ (l x).isOpen
      exists_mem := fun x => ⟨x, x.2, hx x, rfl⟩ }
  obj := liftObj c' l
  smooth x := by
    have h1 : (S.modelObjPolyfold c.Ψ).IsScSmoothOn (c.Ψ x.1).1.P (pt c x) (dom c l x) :=
      (MPolyfold.isScSmoothOn_sigmaProj (fun i => (c.Ψ i).1.P) x.1 x.2).mono
        (IsOpenEmbedding.sigmaMk.isOpenMap _ (l x).isOpen) (image_subset_range _ _)
    have h2 := (l x).smooth.comp h1 fun y hy => pt_mem hy
    exact isScSmoothOn_sigmaMk_comp (fun i => ((enlarge c c' l).Ψ i).1.P) (Sum.inr x) h2
  mor q := liftMor c' l q.1.1.1 q.1.1.2 q.1.2 q.2
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp := by
    rintro ⟨⟨⟨x', x''⟩, φ⟩, hφ⟩ ⟨⟨⟨x, y'⟩, ψ⟩, hψ⟩ h
    obtain ⟨rfl, hc⟩ := EpGroupoid.OpenCover.src_eq_tgt h
    exact liftMor_comp_of_eq c' l hc hφ hψ (EpGroupoid.OpenCover.comp_val hc) _
  mor_unit p := liftMor_unit c' l p.2 _
  continuous_mor := continuous_liftMor c' l hl

variable (hZ : S.IsZhou) (hZ' : S'.IsZhou) {f : C.toGroupoidStr.OrbitSpace → C'.toGroupoidStr.OrbitSpace}
  (hf : ∀ s, f (C.toGroupoidStr.π (A.base s)) = C'.toGroupoidStr.π (A.obj s))

include hf in
theorem orbit_localLifts (x y : S.ModelObj c.Ψ) (hy : y ∈ dom c l x) :
    f ((S.modelPolyfoldStructure c (hZ.model c)).β ((S.modelEP c.Ψ).X.π y)) =
      (S'.modelPolyfoldStructure (enlarge c c' l) (hZ'.model _)).β
        ((S'.modelEP (enlarge c c' l).Ψ).X.π (liftObj c' l x y)) := by
  change f (C.toGroupoidStr.π (S.modelObjMap c.Ψ y)) =
    C'.toGroupoidStr.π ((l x).target.1.obj ((l x).f (pt c x y)))
  rw [obj_pt hy, ← (l x).base_s _ (pt_mem hy), ← (l x).obj_s _ (pt_mem hy)]
  exact hf _

/-- **The sc-smooth map of polyfolds** given by local lifts near every point. -/
def scMap : PolyfoldClass.ScMap (S.polyfoldClass hZ) (S'.polyfoldClass hZ') :=
  (localLifts c' l hx hl).scMap (p := S.modelPolyfoldStructure c (hZ.model c))
    (q := S'.modelPolyfoldStructure (enlarge c c' l) (hZ'.model _)) (f := f) (S.polyfoldClass_eq hZ c)
    (S'.polyfoldClass_eq hZ' _) (orbit_localLifts c' l hZ hZ' hf)

theorem toFun_scMap : (scMap c' l hx hl hZ hZ' hf).toFun = f := rfl

section Prod

variable {B : Type u} [TopologicalSpace B] [T2Space B] [ParacompactSpace B] [CompactSpace B] (P : MPolyfold B)
  {ev : C.Obj → B} (hev : ∀ φ : C.Mor, ev (C.toGroupoidStr.src φ) = ev (C.toGroupoidStr.tgt φ))
  (hsm : ∀ Ψ : S.Unif, Ψ.1.P.IsScSmoothMap P fun q => ev (Ψ.1.obj q))
  {e : C.toGroupoidStr.OrbitSpace → B} (he : ∀ a, e (C.toGroupoidStr.π a) = ev a)

/-- **The sc-smooth map `(e, f) : |C| → B × |C'|`**, for an sc-smooth map `e` into an M-polyfold `B`. -/
def scMapProd : PolyfoldClass.ScMap (S.polyfoldClass hZ) (prodClass P (S'.polyfoldClass hZ')) :=
  ((localLifts c' l hx hl).prod P (f := fun x => ev (S.modelObjMap c.Ψ x))
    ((MPolyfold.isScSmoothMap_sigma_iff _).2 fun _ => hsm _)
    (fun φ => (congrArg ev ((S.modelFunctor c.Ψ).src_mor φ).symm).trans
      ((hev _).trans (congrArg ev ((S.modelFunctor c.Ψ).tgt_mor φ))))).scMap
    (p := S.modelPolyfoldStructure c (hZ.model c))
    (q := prodPolyfoldStructure P (S'.modelPolyfoldStructure (enlarge c c' l) (hZ'.model _))) (f := fun z => (e z, f z))
    (S.polyfoldClass_eq hZ c)
    ((prodClass_mk P _).symm.trans (congrArg (prodClass P) (S'.polyfoldClass_eq hZ' _)))
    (fun x y hy => (Prod.ext (he (S.modelObjMap c.Ψ y)) (orbit_localLifts c' l hZ hZ' hf x y hy) :
      (e (C.toGroupoidStr.π (S.modelObjMap c.Ψ y)), f (C.toGroupoidStr.π (S.modelObjMap c.Ψ y))) =
        (ev (S.modelObjMap c.Ψ y), (S'.modelPolyfoldStructure (enlarge c c' l) (hZ'.model _)).β
        ((S'.modelEP (enlarge c c' l).Ψ).X.π (liftObj c' l x y)))).trans (prodPolyfoldStructure_β_π P _ _ _).symm)

theorem toFun_scMapProd : (scMapProd c' l hx hl hZ hZ' hf P hev hsm he).toFun = fun z => (e z, f z) := rfl

end Prod

end Anafunctor

end GWMemoir.General
