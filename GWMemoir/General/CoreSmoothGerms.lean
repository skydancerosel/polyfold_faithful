import GWMemoir.General.TransitionSmoothIso
import GWMemoir.General.LiftedCocycle
import GWMemoir.Reductions

/-!
# Core-smooth germs of transitions between good uniformizing families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Lemmas 3.14–3.17; J. Fish,
H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §17.1.

A germ of transitions between two good uniformizing families is a family `q ↦ (q, Φ_q, f(q))` of isomorphisms
`Φ_q : α_q → α'_{f(q)}`.  Theorem 3.13 produces such germs for which `f` is sc-smooth and `Φ` is core-smooth.

* `GoodData.IsSmoothGermOn`: the regularity of a germ: `f` is the restriction of sc-smooth maps, and the maps `Φ_q`,
  `Φ_q⁻¹` are smooth families of isomorphisms (`SmoothIsoAt`) in finitely many sc-smooth parameters `θ(q)`;
* `GoodData.IsSmoothGerm`: the same for a family of transitions between the uniformizers of two good families;
* **`GoodData.repGerm_iff`**: it depends only on the two uniformizers, and not on the good data by which they are
  represented;
* **`goodCS`**: the core-smoothness for the uniformizer construction of the good uniformizing families, and `goodCS_iff`;
* `IsTransitionGerm`: the germs of Theorem 3.13 on the whole parameter set, and
  **`GoodData.IsSmoothGerm.exists_isTransitionGerm`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

/-! ## 1. The regularity of a germ -/

namespace GoodData

/-- **The regularity of a germ** `t ↦ (r(t), r'(t), φ_t, ψ_t)` on a set `S`, where `r(t)`, `r'(t)` are points of the
spaces of `(a, v, η)`, `(a', v', η')` and `φ_t : S_{a(t)} → S'_{a'(t)}` has the inverse `ψ_t`: near every point of `S`
the point `r'(t)` is an sc-smooth function of `r(t)`, and `φ_t`, `ψ_t` are smooth families of isomorphisms in finitely
many parameters `θ(r(t))`, where `θ` is sc-smooth. -/
def IsSmoothGermOn (D : GoodData α) (D' : GoodData α') {T : Type*} [TopologicalSpace T] (r : T → D.ParSp 0)
    (r' : T → D'.ParSp 0) (a : T → GluingPar α.dom) (a' : T → GluingPar α'.dom)
    (φ : ∀ t, D.𝒟.Glued (a t).toPlumbing → D'.𝒟.Glued (a' t).toPlumbing)
    (ψ : ∀ t, D'.𝒟.Glued (a' t).toPlumbing → D.𝒟.Glued (a t).toPlumbing) (S : Set T) : Prop :=
  ∀ t₀ ∈ S, ∃ N : Set (D.ParSp 0), IsOpen N ∧ r t₀ ∈ N ∧
    (∃ f : D.ParSp 0 → D'.ParSp 0, IsScSmooth N f ∧ ∀ t ∈ S, r t ∈ N → r' t = f (r t)) ∧
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
      (θ : D.ParSp 0 → P), IsScSmooth (F := ScBanach.const P) N θ ∧ ∀ t ∈ S, r t ∈ N →
        SmoothIsoAt D.𝒟 D'.𝒟 (fun t => θ (r t)) a a' φ ψ t

/-- The same germ, given by functions which are equal. -/
lemma IsSmoothGermOn.congr {D : GoodData α} {D' : GoodData α'} {T : Type*} [TopologicalSpace T] {r₁ r₂ : T → D.ParSp 0}
    {r₁' r₂' : T → D'.ParSp 0} {a₁ a₂ : T → GluingPar α.dom} {a₁' a₂' : T → GluingPar α'.dom}
    {φ₁ : ∀ t, D.𝒟.Glued (a₁ t).toPlumbing → D'.𝒟.Glued (a₁' t).toPlumbing}
    {ψ₁ : ∀ t, D'.𝒟.Glued (a₁' t).toPlumbing → D.𝒟.Glued (a₁ t).toPlumbing}
    {φ₂ : ∀ t, D.𝒟.Glued (a₂ t).toPlumbing → D'.𝒟.Glued (a₂' t).toPlumbing}
    {ψ₂ : ∀ t, D'.𝒟.Glued (a₂' t).toPlumbing → D.𝒟.Glued (a₂ t).toPlumbing} {S : Set T}
    (h : IsSmoothGermOn D D' r₁ r₁' a₁ a₁' φ₁ ψ₁ S) (h1 : ∀ t, r₁ t = r₂ t) (h2 : ∀ t, r₁' t = r₂' t)
    (h3 : ∀ t, a₁ t = a₂ t) (h4 : ∀ t, a₁' t = a₂' t) (h5 : ∀ t, HEq (φ₁ t) (φ₂ t)) (h6 : ∀ t, HEq (ψ₁ t) (ψ₂ t)) :
    IsSmoothGermOn D D' r₂ r₂' a₂ a₂' φ₂ ψ₂ S := by
  obtain rfl := funext h1
  obtain rfl := funext h2
  obtain rfl := funext h3
  obtain rfl := funext h4
  obtain rfl : φ₁ = φ₂ := funext fun t => eq_of_heq (h5 t)
  obtain rfl : ψ₁ = ψ₂ := funext fun t => eq_of_heq (h6 t)
  exact h

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ}
  {hβ : IsCutoff β} {hβ' : IsCutoff β'} {hT : TorusConstituents α.dom} {hT' : TorusConstituents α'.dom}
  {V : D.UniformizingDomain o hβ hT} {V' : D'.UniformizingDomain o' hβ' hT'}

open UniformizingDomain

/-! ## 2. Families of transitions -/

/-- The parameter `q` of the source of a transition `(q, Φ, q')`. -/
abbrev trSrc (b : (uniformizer V).Trans (uniformizer V')) : D.params o hβ := UniformizingDomain.par (show V.Space from b.src)

/-- The parameter `q'` of the target. -/
abbrev trTgt (b : (uniformizer V).Trans (uniformizer V')) : D'.params o' hβ' := UniformizingDomain.par (show V'.Space from b.tgt)

/-- The isomorphism `Φ : α_q → α'_{q'}` of a transition. -/
def trIso (b : (uniformizer V).Trans (uniformizer V')) : StableMap.Iso (fam hT (trSrc b)) (fam hT' (trTgt b)) :=
  morIso b.mor b.src_mor b.tgt_mor

/-- The map `Φ : S_a → S'_{a'}`. -/
def trMap (b : (uniformizer V).Trans (uniformizer V')) :
    D.𝒟.Glued (gl (trSrc b)).toPlumbing → D'.𝒟.Glued (gl (trTgt b)).toPlumbing := (trIso b).φ.φ

/-- The map `Φ⁻¹ : S'_{a'} → S_a`. -/
def trInv (b : (uniformizer V).Trans (uniformizer V')) :
    D'.𝒟.Glued (gl (trTgt b)).toPlumbing → D.𝒟.Glued (gl (trSrc b)).toPlumbing := (trIso b).φ.symm.φ

lemma trInv_trMap (b : (uniformizer V).Trans (uniformizer V')) (ζ) : trInv b (trMap b ζ) = ζ :=
  (trIso b).φ.symm_apply_apply ζ

lemma trMap_trInv (b : (uniformizer V).Trans (uniformizer V')) (ζ) : trMap b (trInv b ζ) = ζ :=
  (trIso b).φ.apply_symm_apply ζ

variable (V V') in
/-- **The regularity of a family of transitions** `q ↦ Φ(q)` on a set `S` of parameters. -/
def IsSmoothGerm (Φ : V.Space → (uniformizer V).Trans (uniformizer V')) (S : Set V.Space) : Prop :=
  IsSmoothGermOn D D' (fun x => x.down.1) (fun x => (trTgt (Φ x)).1) (fun x => gl (trSrc (Φ x)))
    (fun x => gl (trTgt (Φ x))) (fun x => trMap (Φ x)) (fun x => trInv (Φ x)) S

/-! ## 3. Independence of the representation -/

section Rep

/-- The elements of `O` in a representation of the uniformizer by good data. -/
def pullO : ∀ {Ψ : (stableMaps om m δ).Uniformizer}, Ψ = uniformizer V → Ψ.O → V.Space
  | _, rfl => id

/-- The transitions in representations of the uniformizers by good data. -/
def pullTr : ∀ {Ψ Ψ' : (stableMaps om m δ).Uniformizer}, Ψ = uniformizer V → Ψ' = uniformizer V' → Ψ.Trans Ψ' →
    (uniformizer V).Trans (uniformizer V')
  | _, _, rfl, rfl => id

variable {Ψ Ψ' : (stableMaps om m δ).Uniformizer}

/-- The regularity of a family of transitions, for representations of the uniformizers by good data. -/
def repGerm (e : Ψ = uniformizer V) (e' : Ψ' = uniformizer V') (Φ : Ψ.O → Ψ.Trans Ψ') (S : Set Ψ.O) : Prop :=
  IsSmoothGermOn D D' (fun x => (pullO e x).down.1) (fun x => (trTgt (pullTr e e' (Φ x))).1)
    (fun x => gl (trSrc (pullTr e e' (Φ x)))) (fun x => gl (trTgt (pullTr e e' (Φ x))))
    (fun x => trMap (pullTr e e' (Φ x))) (fun x => trInv (pullTr e e' (Φ x))) S

lemma repGerm_rfl {Φ : (uniformizer V).O → (uniformizer V).Trans (uniformizer V')} {S : Set (uniformizer V).O} :
    repGerm (V := V) (V' := V') rfl rfl Φ S ↔ IsSmoothGerm V V' Φ S := Iff.rfl

lemma obj_snd (e : Ψ = uniformizer V) (x : Ψ.O) : (Ψ.obj x).2 = some ⟨α, D, (pullO e x).down.1⟩ := by subst e; rfl

lemma trSrc_pullTr (e : Ψ = uniformizer V) (e' : Ψ' = uniformizer V') (b : Ψ.Trans Ψ') :
    (trSrc (pullTr e e' b)).1 = (pullO e b.src).down.1 := by subst e; subst e'; rfl

lemma trTgt_pullTr (e : Ψ = uniformizer V) (e' : Ψ' = uniformizer V') (b : Ψ.Trans Ψ') :
    (trTgt (pullTr e e' b)).1 = (pullO e' b.tgt).down.1 := by subst e; subst e'; rfl

lemma heq_trMap (e : Ψ = uniformizer V) (e' : Ψ' = uniformizer V') (b : Ψ.Trans Ψ') :
    HEq (trMap (pullTr e e' b)) (fun ζ => (morIso b.mor b.src_mor b.tgt_mor).φ.φ ζ) := by subst e; subst e'; rfl

lemma heq_trInv (e : Ψ = uniformizer V) (e' : Ψ' = uniformizer V') (b : Ψ.Trans Ψ') :
    HEq (trInv (pullTr e e' b)) (fun ζ => (morIso b.mor b.src_mor b.tgt_mor).φ.symm.φ ζ) := by subst e; subst e'; rfl

/-- The good data are determined by the uniformizer, through the names of the objects. -/
lemma eq_of_uniformizer_eq {α₂ : StableMap om m 3 (δ 0)} {D₂ : GoodData α₂} {o₂ : NodeOrder α₂.dom} {β₂ : ℝ → ℝ}
    {hβ₂ : IsCutoff β₂} {hT₂ : TorusConstituents α₂.dom} {V₂ : D₂.UniformizingDomain o₂ hβ₂ hT₂}
    (e : Ψ = uniformizer V) (e₂ : Ψ = uniformizer V₂) :
    (⟨α, D⟩ : Σ α : StableMap om m 3 (δ 0), GoodData α) = ⟨α₂, D₂⟩ := by
  subst e
  have h := (obj_snd (V := V) rfl (centrePt V)).symm.trans (obj_snd e₂ (centrePt V))
  have h1 := Option.some.inj h
  rw [Sigma.mk.injEq] at h1
  obtain ⟨rfl, h2⟩ := h1
  have h3 := (Sigma.mk.inj_iff.1 (eq_of_heq h2)).1
  subst h3; rfl

/-- The points of `O` are determined by the names of the objects. -/
lemma pullO_eq {o₂ : NodeOrder α.dom} {β₂ : ℝ → ℝ} {hβ₂ : IsCutoff β₂} {hT₂ : TorusConstituents α.dom}
    {V₂ : D.UniformizingDomain o₂ hβ₂ hT₂} (e : Ψ = uniformizer V) (e₂ : Ψ = uniformizer V₂) (x : Ψ.O) :
    (pullO e x).down.1 = (pullO e₂ x).down.1 := by
  have h1 := Option.some.inj ((obj_snd e x).symm.trans (obj_snd e₂ x))
  rw [Sigma.mk.injEq] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h1.2)).2

/-- **The regularity does not depend on the representations** of the uniformizers by good data. -/
theorem repGerm.of_rep {α₂ α₂' : StableMap om m 3 (δ 0)} {D₂ : GoodData α₂} {D₂' : GoodData α₂'}
    {o₂ : NodeOrder α₂.dom} {o₂' : NodeOrder α₂'.dom} {β₂ β₂' : ℝ → ℝ} {hβ₂ : IsCutoff β₂} {hβ₂' : IsCutoff β₂'}
    {hT₂ : TorusConstituents α₂.dom} {hT₂' : TorusConstituents α₂'.dom} {V₂ : D₂.UniformizingDomain o₂ hβ₂ hT₂}
    {V₂' : D₂'.UniformizingDomain o₂' hβ₂' hT₂'} {e : Ψ = uniformizer V} {e' : Ψ' = uniformizer V'}
    {Φ : Ψ.O → Ψ.Trans Ψ'} {S : Set Ψ.O} (h : repGerm e e' Φ S) (e₂ : Ψ = uniformizer V₂) (e₂' : Ψ' = uniformizer V₂') :
    repGerm e₂ e₂' Φ S := by
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 (eq_of_uniformizer_eq e e₂)
  obtain rfl := eq_of_heq h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_uniformizer_eq e' e₂')
  obtain rfl := eq_of_heq h2
  have hs : ∀ b : Ψ.Trans Ψ', (trSrc (pullTr e e' b)).1 = (trSrc (pullTr e₂ e₂' b)).1 := fun b => by
    rw [trSrc_pullTr, trSrc_pullTr, pullO_eq e e₂]
  have ht : ∀ b : Ψ.Trans Ψ', (trTgt (pullTr e e' b)).1 = (trTgt (pullTr e₂ e₂' b)).1 := fun b => by
    rw [trTgt_pullTr, trTgt_pullTr, pullO_eq e' e₂']
  refine IsSmoothGermOn.congr h (pullO_eq e e₂) (fun x => ht _)
    (fun x => Subtype.ext (congrArg Prod.fst (hs _))) (fun x => Subtype.ext (congrArg Prod.fst (ht _)))
    (fun x => (heq_trMap e e' _).trans (heq_trMap e₂ e₂' _).symm)
    fun x => (heq_trInv e e' _).trans (heq_trInv e₂ e₂' _).symm

end Rep

end GoodData

/-! ## 4. Core-smoothness for the uniformizer construction -/

open GoodData GoodData.UniformizingDomain

variable (om m δ) in
/-- **The core-smoothness of families of transitions** between good uniformizing families: the regularity
`GoodData.IsSmoothGerm`, for all representations of the two uniformizers by good data. -/
def goodCS : CSPred (goodUniformizers om m δ) := fun Ψ Ψ' Φ S =>
  ∀ ⦃α : StableMap om m 3 (δ 0)⦄ ⦃D : GoodData α⦄ ⦃o : NodeOrder α.dom⦄ ⦃β : ℝ → ℝ⦄ ⦃hβ : IsCutoff β⦄
    ⦃hT : TorusConstituents α.dom⦄ ⦃V : D.UniformizingDomain o hβ hT⦄ (e : Ψ.1 = uniformizer V)
    ⦃α' : StableMap om m 3 (δ 0)⦄ ⦃D' : GoodData α'⦄ ⦃o' : NodeOrder α'.dom⦄ ⦃β' : ℝ → ℝ⦄ ⦃hβ' : IsCutoff β'⦄
    ⦃hT' : TorusConstituents α'.dom⦄ ⦃V' : D'.UniformizingDomain o' hβ' hT'⦄ (e' : Ψ'.1 = uniformizer V'),
      repGerm e e' Φ S

/-- **It is enough to have the regularity in one representation.** -/
theorem goodCS_iff {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ}
    {hβ : IsCutoff β} {hβ' : IsCutoff β'} {hT : TorusConstituents α.dom} {hT' : TorusConstituents α'.dom}
    {V : D.UniformizingDomain o hβ hT} {V' : D'.UniformizingDomain o' hβ' hT'}
    (h : ∃ a, uniformizer V ∈ (goodUniformizers om m δ).F a) (h' : ∃ a, uniformizer V' ∈ (goodUniformizers om m δ).F a)
    {Φ : (uniformizer V).O → (uniformizer V).Trans (uniformizer V')} {S : Set (uniformizer V).O} :
    goodCS om m δ ⟨uniformizer V, h⟩ ⟨uniformizer V', h'⟩ Φ S ↔ IsSmoothGerm V V' Φ S :=
  ⟨fun H => repGerm_rfl.1 (H rfl rfl), fun H _ _ _ _ _ _ _ e _ _ _ _ _ _ _ e' => (repGerm_rfl.2 H).of_rep e e'⟩

/-! ## 5. Germs on the whole parameter set -/

/-- **A germ `q ↦ (f(q), φ_q)` of isomorphisms between the members of two good uniformizing families** (Theorem 3.13):
near `q₀` the maps `φ_q` are isomorphisms `α_q → α'_{f(q)}`, the map `f` is the restriction of an sc-smooth map, and `φ_q`
is core-smooth in finitely many sc-smooth parameters `θ(q)`. -/
structure IsTransitionGerm {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
    {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} (hT : TorusConstituents α.dom)
    (hT' : TorusConstituents α'.dom) (f : D.params o hβ → D'.params o' hβ')
    (φ : ∀ q, D.𝒟.Glued (gl q).toPlumbing → D'.𝒟.Glued (gl (f q)).toPlumbing) (q₀ : D.params o hβ) : Prop where
  iso : ∀ᶠ q in 𝓝 q₀, ∃ Φ : StableMap.Iso (fam hT q) (fam hT' (f q)), ∀ ζ, Φ.φ.φ ζ = φ q ζ
  smooth : ∃ W : Set (D.ParSp 0), IsOpen W ∧ q₀.1 ∈ W ∧ ∃ F : D.ParSp 0 → D'.ParSp 0, IsScSmooth W F ∧
    ∀ q : D.params o hβ, q.1 ∈ W → (f q).1 = F q.1
  core : ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : FiniteDimensional ℝ B)
    (θ : D.ParSp 0 → B) (W : Set (D.ParSp 0)), IsOpen W ∧ q₀.1 ∈ W ∧ IsScSmooth (F := ScBanach.const B) W θ ∧
      ∀ q : D.params o hβ, q.1 ∈ W → SmoothPar (fun q : D.params o hβ => θ q.1) (fun q => (gl q).toPlumbing) q ∧
        SmoothPar (fun q : D.params o hβ => θ q.1) (fun q => (gl (f q)).toPlumbing) q ∧
        CoreSmoothAt D.𝒟 D'.𝒟 (fun q : D.params o hβ => θ q.1) (fun q => (gl q).toPlumbing)
          (fun q => (gl (f q)).toPlumbing) φ q

/-- Lifts which are smooth in a neighbourhood are core-smooth. -/
lemma SmoothLiftsAt.coreSmoothAt {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n} {𝒟 : SmallDiskStructure X}
    {𝒟' : SmallDiskStructure Y} {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {θ : T → W} {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : T}
    (h : SmoothLiftsAt 𝒟 𝒟' θ c c' f t₀) : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀ := fun p₀ hp hn =>
  let ⟨F, h1, h2, h3⟩ := h p₀ hp hn; ⟨F, h1.self_of_nhds, h2, h3⟩

namespace GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} {hT : TorusConstituents α.dom} {hT' : TorusConstituents α'.dom}
  {V : D.UniformizingDomain o hβ hT} {V' : D'.UniformizingDomain o' hβ' hT'}

lemma trSrc_eq {b : (uniformizer V).Trans (uniformizer V')} {x : V.Space} (h : b.src = x) :
    trSrc b = UniformizingDomain.par x := by subst h; rfl

lemma gl_trTgt_val {b : (uniformizer V).Trans (uniformizer V')} : (gl (trTgt b)).1 = (trTgt b).1.1 := rfl

/-- **A smooth family of transitions is a germ in the sense of Theorem 3.13** at every point of the open set `S`. -/
theorem IsSmoothGerm.exists_isTransitionGerm {Φ : V.Space → (uniformizer V).Trans (uniformizer V')} {S : Set V.Space}
    (h : IsSmoothGerm V V' Φ S) (hS : IsOpen S) (hsrc : ∀ x ∈ S, (Φ x).src = x) :
    ∃ (f : D.params o hβ → D'.params o' hβ') (φ : ∀ q, D.𝒟.Glued (gl q).toPlumbing → D'.𝒟.Glued (gl (f q)).toPlumbing),
      (∀ x ∈ S, IsTransitionGerm hT hT' f φ (UniformizingDomain.par x)) ∧
      ∀ x ∈ S, f (UniformizingDomain.par x) = trTgt (Φ x) ∧ ∀ p p', trMap (Φ x) (D.𝒟.proj _ p) = D'.𝒟.proj _ p' →
        φ (UniformizingDomain.par x) (D.𝒟.proj _ p) = D'.𝒟.proj _ p' := by
  classical
  have key : ∀ q : D.params o hβ, ∃ (q' : D'.params o' hβ')
      (φ : D.𝒟.Glued (gl q).toPlumbing → D'.𝒟.Glued (gl q').toPlumbing), ∀ x ∈ S, UniformizingDomain.par x = q →
        q' = trTgt (Φ x) ∧ (∃ Ψ : StableMap.Iso (fam hT q) (fam hT' q'), ∀ ζ, Ψ.φ.φ ζ = φ ζ) ∧
          ∀ p p', trMap (Φ x) (D.𝒟.proj _ p) = D'.𝒟.proj _ p' → φ (D.𝒟.proj _ p) = D'.𝒟.proj _ p' := fun q => by
    by_cases hq : ∃ x ∈ S, UniformizingDomain.par x = q
    · obtain ⟨x, hx, rfl⟩ := hq
      obtain ⟨φ, hφ1, hφ2⟩ : ∃ φ : D.𝒟.Glued (gl (UniformizingDomain.par x)).toPlumbing →
          D'.𝒟.Glued (gl (trTgt (Φ x))).toPlumbing,
          (∃ Ψ : StableMap.Iso (fam hT (UniformizingDomain.par x)) (fam hT' (trTgt (Φ x))), ∀ ζ, Ψ.φ.φ ζ = φ ζ) ∧
          ∀ p p', trMap (Φ x) (D.𝒟.proj _ p) = D'.𝒟.proj _ p' → φ (D.𝒟.proj _ p) = D'.𝒟.proj _ p' := by
        rw [← trSrc_eq (hsrc x hx)]
        exact ⟨trMap (Φ x), ⟨trIso (Φ x), fun _ => rfl⟩, fun _ _ h => h⟩
      refine ⟨trTgt (Φ x), φ, fun y _ hy => ?_⟩
      obtain rfl := UniformizingDomain.par_injective hy
      exact ⟨rfl, hφ1, hφ2⟩
    · exact ⟨zeroPar D' o' hβ', fun _ => D'.𝒟.proj _ (dom_nonempty (𝒟 := D'.𝒟)
        (c := (gl (zeroPar D' o' hβ')).toPlumbing)).some, fun x hx h => absurd ⟨x, hx, h⟩ hq⟩
  choose f φ hfφ using key
  have hval : Topology.IsInducing fun x : V.Space => x.down.1 :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  -- the points of `O` near a point of `S`
  let ρ : D.params o hβ → V.Space := fun q => if hq : q.1 ∈ V.W then ULift.up ⟨q.1, q.2, hq⟩ else centrePt V
  have hρ : ∀ q : D.params o hβ, q.1 ∈ V.W → (ρ q).down.1 = q.1 := fun q hq => by simp only [ρ, dif_pos hq]
  have hρp : ∀ q : D.params o hβ, q.1 ∈ V.W → UniformizingDomain.par (ρ q) = q := fun q hq => Subtype.ext (hρ q hq)
  have hρc : ∀ q : D.params o hβ, q.1 ∈ V.W → ContinuousAt ρ q := fun q hq => hval.continuousAt_iff.2 <|
    continuous_subtype_val.continuousAt.congr <| Filter.eventually_of_mem
      ((V.isOpen.preimage continuous_subtype_val).mem_nhds hq) fun q' hq' => (hρ q' hq').symm
  refine ⟨f, φ, fun x hx => ?_, fun x hx => ⟨(hfφ _ x hx rfl).1, (hfφ _ x hx rfl).2.2⟩⟩
  obtain ⟨N, hN, hxN, ⟨F, hF, hFe⟩, P, i1, i2, i3, θ, hθ, hiso⟩ := h x hx
  obtain ⟨N₁, hN₁, hN₁S⟩ := hval.isOpen_iff.1 hS
  let W := N ∩ (N₁ ∩ V.W)
  have hW : IsOpen W := hN.inter (hN₁.inter V.isOpen)
  have hxW : x.down.1 ∈ W := ⟨hxN, by rw [← hN₁S] at hx; exact hx, x.down.2.2⟩
  have hWS : ∀ q : D.params o hβ, q.1 ∈ W → ρ q ∈ S := fun q hq => by
    rw [← hN₁S]; change (ρ q).down.1 ∈ N₁; rw [hρ q hq.2.2]; exact hq.2.1
  have hWe : ∀ q : D.params o hβ, q.1 ∈ W → ∀ᶠ q' : D.params o hβ in 𝓝 q, q'.1 ∈ W := fun q hq =>
    (hW.preimage continuous_subtype_val).mem_nhds hq
  refine ⟨?_, ⟨W, hW, hxW, F, IsScSmooth.of_subset (isScDomain_open hW) inter_subset_left hF, fun q hq => ?_⟩,
    P, i1, i2, i3, θ, W, hW, hxW, IsScSmooth.of_subset (isScDomain_open hW) inter_subset_left hθ, fun q hq => ?_⟩
  · filter_upwards [hWe _ hxW] with q hq
    exact (hfφ q (ρ q) (hWS q hq) (hρp q hq.2.2)).2.1
  · have e1 := hFe _ (hWS q hq) (show (ρ q).down.1 ∈ N by rw [hρ q hq.2.2]; exact hq.1)
    rw [(hfφ q (ρ q) (hWS q hq) (hρp q hq.2.2)).1]
    exact e1.trans (congrArg F (hρ q hq.2.2))
  · have hq1 := hq.2.2
    have H := (hiso (ρ q) (hWS q hq) (show (ρ q).down.1 ∈ N by rw [hρ q hq1]; exact hq.1)).comp_map (r := ρ) (hρc q hq1)
    have hsm : ContinuousAt (fun q : D.params o hβ => θ (ρ q).down.1) q := by
      have e1 : ContinuousAt θ (ρ q).down.1 := by
        rw [hρ q hq1]; exact (continuousOn_of_isScSmooth hθ).continuousAt (hN.mem_nhds hq.1)
      exact ContinuousAt.comp (g := θ) (f := fun q : D.params o hβ => (ρ q).down.1) e1
        (hval.continuous.continuousAt.comp (hρc q hq1))
    have k1 : ∀ᶠ q' : D.params o hβ in 𝓝 q, gl q' = gl (trSrc (Φ (ρ q'))) := by
      filter_upwards [hWe q hq] with q' hq'
      rw [trSrc_eq (hsrc _ (hWS q' hq')), hρp q' hq'.2.2]
    have k2 : ∀ᶠ q' : D.params o hβ in 𝓝 q, gl (f q') = gl (trTgt (Φ (ρ q'))) := by
      filter_upwards [hWe q hq] with q' hq'
      rw [(hfφ q' (ρ q') (hWS q' hq') (hρp q' hq'.2.2)).1]
    have k3 : ∀ᶠ q' : D.params o hβ in 𝓝 q, θ (ρ q').down.1 = θ q'.1 := by
      filter_upwards [hWe q hq] with q' hq'
      rw [hρ q' hq'.2.2]
    have H1 : SmoothLiftsAt D.𝒟 D'.𝒟 (fun q => θ (ρ q).down.1) (fun q : D.params o hβ => (gl q).toPlumbing)
        (fun q => (gl (f q)).toPlumbing) φ q := by
      refine H.lifts.congr (k1.mono fun q' h => by rw [h]) (k2.mono fun q' h => by rw [h]) ?_
      filter_upwards [hWe q hq] with q' hq' p p' hp
      exact (hfφ q' (ρ q') (hWS q' hq') (hρp q' hq'.2.2)).2.2 p p' hp
    refine ⟨?_, ?_, fun p₀ hp hn => ?_⟩
    · obtain ⟨C, c1, c2⟩ := H.par
      have := SmoothGluingPar.toPlumbing (θ := fun q : D.params o hβ => θ q.1) (a := fun q => gl q) (t₀ := q)
        ⟨C, by
          have e1 : ContDiffAt ℝ ∞ C (θ (ρ q).down.1) := c1.self_of_nhds
          rw [k3.self_of_nhds] at e1; exact e1, by
          filter_upwards [c2, k1, k3] with q' b1 b2 b3; rw [b2, ← b3]; exact b1⟩
      exact this
    · obtain ⟨C, c1, c2⟩ := H.par'
      have := SmoothGluingPar.toPlumbing (θ := fun q : D.params o hβ => θ q.1) (a := fun q => gl (f q)) (t₀ := q)
        ⟨C, by
          have e1 : ContDiffAt ℝ ∞ C (θ (ρ q).down.1) := c1.self_of_nhds
          rw [k3.self_of_nhds] at e1; exact e1, by
          filter_upwards [c2, k2, k3] with q' b1 b2 b3; rw [b2, ← b3]; exact b1⟩
      exact this
    · obtain ⟨G, g1, g2, g3⟩ := H1 p₀ hp hn
      have g1' : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G (θ (ρ q).down.1, p₀) := g1.self_of_nhds
      have g2' : G (θ (ρ q).down.1, p₀) ∉ nodalPts α'.dom := g2
      rw [k3.self_of_nhds] at g1' g2'
      refine ⟨G, g1', g2', ?_⟩
      have t5 : Tendsto (Prod.fst : D.params o hβ × α.dom.S → D.params o hβ) (𝓝 (q, p₀)) (𝓝 q) := continuousAt_fst
      filter_upwards [g3, t5.eventually k3] with z b1 b2
      have b3 : G (θ (ρ z.1).down.1, z.2) ∈ D'.𝒟.dom (gl (f z.1)).toPlumbing ∧
        D'.𝒟.proj (gl (f z.1)).toPlumbing (G (θ (ρ z.1).down.1, z.2)) = φ z.1 (D.𝒟.proj (gl z.1).toPlumbing z.2) := b1
      rw [b2] at b3; exact b3

end GoodData

end GWMemoir.General
