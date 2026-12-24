import GWMemoir.General.RenumberingCharts
import GWMemoir.General.LiftedGermTheorem
import GWMemoir.General.LiftedProposition339
import GWMemoir.General.CoreSmoothUniqueness

/-!
# The numbering of the marked points: the category of stable maps

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.5–3.6, Theorem 3.13.

A permutation `σ` of `{1, …, m}` defines the functor `R_σ : α ↦ α^σ`, `f ↦ f^σ` of the category of stable maps.  It carries the
good uniformizing families of the data `D` to those of `D^σ`, and the transitions `(q, Φ, q')` to `(q, Φ^σ, q')`.

## Main definitions and results

* `permutedName`, `permutedObj`, `permutedMor`: the functor;
* `domainPoint`, `domainTrans`: the maps `O → O^σ` and `M(V, V') → M(V^σ, V'^σ)`, `(q, Φ, q') ↦ (q, Φ^σ, q')`, for good uniformizing
  families; sources, targets, units, compositions; `trIso_domainTrans`;
* **`isSmoothGerm_permuted`**: the smooth germs of transitions correspond;
* `isScSmoothMap_transitions`: a criterion for the maps of transitions of a polyfold construction;
* **`isScSmoothMap_domainTrans`**: the maps of the transitions are sc-smooth;
* `permutedTrans`, `isScSmoothMap_permutedTrans`: the same for lifted charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)
open GroupoidStr (TransitionSet)

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m)) {J : AlmostComplexStructure E Q}

/-! ## 1. The functor -/

/-- The names of the objects: the parameter `p` of `D` is a parameter of `D^σ`. -/
def permutedName : StableMapName om m δ → StableMapName om m δ :=
  Option.map fun x => ⟨permutedMap σ x.1, permutedData σ x.2.1, x.2.2⟩

/-- **The functor `R_σ`** on the objects. -/
def permutedObj (a : (stableMaps om m δ).Obj) : (stableMaps om m δ).Obj := (permutedMap σ a.1, permutedName σ a.2)

/-- **The functor `R_σ`** on the morphisms. -/
def permutedMor (φ : (stableMaps om m δ).Mor) : (stableMaps om m δ).Mor :=
  namedMor le_rfl (permutedIso σ φ.1.2.2) (permutedName σ φ.2.1) (permutedName σ φ.2.2)

theorem src_permutedMor (φ : (stableMaps om m δ).Mor) :
    (stableMaps om m δ).toGroupoidStr.src (permutedMor σ φ) = permutedObj σ ((stableMaps om m δ).toGroupoidStr.src φ) := rfl

theorem tgt_permutedMor (φ : (stableMaps om m δ).Mor) :
    (stableMaps om m δ).toGroupoidStr.tgt (permutedMor σ φ) = permutedObj σ ((stableMaps om m δ).toGroupoidStr.tgt φ) := rfl

theorem unit_permutedMor (a : (stableMaps om m δ).Obj) :
    permutedMor σ ((stableMaps om m δ).toGroupoidStr.unit a) = (stableMaps om m δ).toGroupoidStr.unit (permutedObj σ a) := rfl

/-- The functor on compositions of isomorphisms. -/
theorem comp_namedMor {α β γ : StableMap om m 3 (δ 0)} (f : StableMap.Iso α β) (h : StableMap.Iso β γ) (n₁ n₂ n₂' n₃ : StableMapName om m δ) :
    (stableMaps om m δ).toGroupoidStr.comp (namedMor le_rfl h n₂' n₃) (namedMor le_rfl f n₁ n₂) = namedMor le_rfl (f.trans h) n₁ n₃ :=
  Prod.ext (GWMor.comp_mk h f) rfl

theorem comp_permutedMor (φ ψ : (stableMaps om m δ).Mor)
    (h : (stableMaps om m δ).toGroupoidStr.src φ = (stableMaps om m δ).toGroupoidStr.tgt ψ) :
    permutedMor σ ((stableMaps om m δ).toGroupoidStr.comp φ ψ) =
      (stableMaps om m δ).toGroupoidStr.comp (permutedMor σ φ) (permutedMor σ ψ) := by
  obtain ⟨⟨γ, γ', f⟩, n, n'⟩ := ψ
  obtain ⟨⟨γ₁, γ₂, g⟩, n₁, n₂⟩ := φ
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  exact (congrArg (permutedMor σ) (comp_namedMor f g n n₁ n₁ n₂)).trans
    (comp_namedMor (permutedIso σ f) (permutedIso σ g) _ _ _ _).symm

theorem permutedMor_injective {φ ψ : (stableMaps om m δ).Mor}
    (h1 : (stableMaps om m δ).toGroupoidStr.src φ = (stableMaps om m δ).toGroupoidStr.src ψ)
    (h2 : (stableMaps om m δ).toGroupoidStr.tgt φ = (stableMaps om m δ).toGroupoidStr.tgt ψ)
    (h : permutedMor σ φ = permutedMor σ ψ) : φ = ψ := by
  obtain ⟨⟨γ, γ', f⟩, n, n'⟩ := ψ
  obtain ⟨⟨γ₁, γ₂, g⟩, n₁, n₂⟩ := φ
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
  have h3 := (Prod.ext_iff.1 h).1
  have h4 := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h3).2)).2
  have h5 : g = f := (unpermutedIso_permutedIso σ g).symm.trans ((congrArg (unpermutedIso σ) h4).trans (unpermutedIso_permutedIso σ f))
  rw [h5]; rfl

/-- The functor is full. -/
theorem exists_permutedMor (a b : (stableMaps om m δ).Obj) (ψ : (stableMaps om m δ).Mor)
    (h1 : (stableMaps om m δ).toGroupoidStr.src ψ = permutedObj σ a) (h2 : (stableMaps om m δ).toGroupoidStr.tgt ψ = permutedObj σ b) :
    ∃ φ : (stableMaps om m δ).Mor, (stableMaps om m δ).toGroupoidStr.src φ = a ∧ (stableMaps om m δ).toGroupoidStr.tgt φ = b ∧
      permutedMor σ φ = ψ := by
  obtain ⟨⟨γ, γ', f⟩, n, n'⟩ := ψ
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
  exact ⟨namedMor le_rfl (unpermutedIso σ f) a.2 b.2, rfl, rfl, rfl⟩

/-! ## 2. The parameters of the families -/

section Cast

variable {P : ScBanach} {C O O' : Set (P 0)} (e : O = O')

/-- The identity between equal sets of parameters. -/
private def castPoint (x : ULift.{1} O) : ULift.{1} O' := ⟨⟨x.down.1, e ▸ x.down.2⟩⟩

private theorem bijective_castPoint : Bijective (castPoint e) := by subst e; exact bijective_id

private theorem isLocalScDiffeo_castPoint (h : IsScRetract P C O) (h' : IsScRetract P C O') (x₀ : O) (x₀' : O') (hx : x₀.1 = x₀'.1) :
    (saUPolyR h x₀).IsLocalScDiffeo (saUPolyR h' x₀') (castPoint e) := by
  subst e
  obtain rfl := Subtype.ext hx
  exact MPolyfold.isLocalScDiffeo_id (P := saUPolyR h x₀)

end Cast

variable {α α' α'' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {D'' : GoodData α''}
  {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {o'' : NodeOrder α''.dom} {β β' β'' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}
  {hβ'' : IsCutoff β''} {hT : SmallDiskStructure.TorusConstituents α.dom} {hT' : SmallDiskStructure.TorusConstituents α'.dom}
  {hT'' : SmallDiskStructure.TorusConstituents α''.dom} (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
  (hTσ' : SmallDiskStructure.TorusConstituents (permutedMap σ α').dom)
  (hTσ'' : SmallDiskStructure.TorusConstituents (permutedMap σ α'').dom)

variable (V : D.UniformizingDomain o hβ hT) (V' : D'.UniformizingDomain o' hβ' hT') (V'' : D''.UniformizingDomain o'' hβ'' hT'')

/-- **The map `O → O^σ`** of the sets of parameters: `q ↦ q`. -/
def domainPoint (x : V.Space) : (permutedDomain σ hTσ V).Space := castPoint (dom_permutedDomain σ hTσ V).symm x

theorem fam_domainPoint (x : V.Space) :
    fam hTσ (UniformizingDomain.par (domainPoint σ hTσ V x)) = permutedMap σ (fam hT (UniformizingDomain.par x)) :=
  fam_permutedPar σ hT hTσ (UniformizingDomain.par x)

theorem bijective_domainPoint : Bijective (domainPoint σ hTσ V) := bijective_castPoint (dom_permutedDomain σ hTσ V).symm

set_option maxHeartbeats 2000000 in
/-- **It is an sc-diffeomorphism.** -/
theorem isLocalScDiffeo_domainPoint :
    V.polyfold.IsLocalScDiffeo (permutedDomain σ hTσ V).polyfold (domainPoint σ hTσ V) :=
  isLocalScDiffeo_castPoint (P := D.ParSp) (dom_permutedDomain σ hTσ V).symm V.isScRetract (permutedDomain σ hTσ V).isScRetract _ _ rfl

/-- The homeomorphism `O → O^σ`. -/
def domainHomeo : V.Space ≃ₜ (permutedDomain σ hTσ V).Space :=
  (Equiv.ofBijective (domainPoint σ hTσ V) (bijective_domainPoint σ hTσ V)).toHomeomorphOfContinuousOpen
    (isLocalScDiffeo_domainPoint σ hTσ V).continuous (isLocalScDiffeo_domainPoint σ hTσ V).isOpenMap

/-- **The family of `D^σ`** is the image of that of `D`. -/
theorem obj_domainPoint (x : V.Space) :
    (uniformizer (permutedDomain σ hTσ V)).obj (domainPoint σ hTσ V x) = permutedObj σ ((uniformizer V).obj x) :=
  Prod.ext (fam_domainPoint σ hTσ V x) rfl

/-! ## 3. The transitions -/

/-- **The map of the transitions** `(q, Φ, q') ↦ (q, Φ^σ, q')`. -/
def domainTrans (a : (uniformizer V).Trans (uniformizer V')) :
    (uniformizer (permutedDomain σ hTσ V)).Trans (uniformizer (permutedDomain σ hTσ' V')) where
  src := domainPoint σ hTσ V a.src
  mor := permutedMor σ a.mor
  tgt := domainPoint σ hTσ' V' a.tgt
  src_mor := (congrArg (permutedObj σ) a.src_mor).trans (obj_domainPoint σ hTσ V a.src).symm
  tgt_mor := (congrArg (permutedObj σ) a.tgt_mor).trans (obj_domainPoint σ hTσ' V' a.tgt).symm

theorem domainTrans_unit (x : V.Space) :
    domainTrans σ hTσ hTσ V V (TransitionSet.unit x) = TransitionSet.unit (domainPoint σ hTσ V x) := by
  refine TransitionSet.ext rfl ?_ rfl
  exact congrArg (stableMaps om m δ).toGroupoidStr.unit (obj_domainPoint σ hTσ V x).symm

theorem domainTrans_comp (a : (uniformizer V').Trans (uniformizer V'')) (a' : (uniformizer V).Trans (uniformizer V'))
    (h : (stableMaps om m δ).toGroupoidStr.src a.mor = (stableMaps om m δ).toGroupoidStr.tgt a'.mor)
    (h' : (stableMaps om m δ).toGroupoidStr.src (domainTrans σ hTσ' hTσ'' V' V'' a).mor =
      (stableMaps om m δ).toGroupoidStr.tgt (domainTrans σ hTσ hTσ' V V' a').mor) :
    domainTrans σ hTσ hTσ'' V V'' (TransitionSet.comp a a' h) =
      TransitionSet.comp (domainTrans σ hTσ' hTσ'' V' V'' a) (domainTrans σ hTσ hTσ' V V' a') h' :=
  TransitionSet.ext rfl (comp_permutedMor σ a.mor a'.mor h) rfl

theorem injective_domainTrans : Injective (domainTrans σ hTσ hTσ' V V') := by
  intro a a' h
  have h1' : domainPoint σ hTσ V a.src = domainPoint σ hTσ V a'.src := congrArg (fun c => c.src) h
  have h2' : domainPoint σ hTσ' V' a.tgt = domainPoint σ hTσ' V' a'.tgt := congrArg (fun c => c.tgt) h
  have h3 : permutedMor σ a.mor = permutedMor σ a'.mor := congrArg (fun c => c.mor) h
  have h1 : a.src = a'.src := (bijective_domainPoint σ hTσ V).1 h1'
  have h2 : a.tgt = a'.tgt := (bijective_domainPoint σ hTσ' V').1 h2'
  refine TransitionSet.ext h1 (permutedMor_injective σ ?_ ?_ h3) h2
  · exact a.src_mor.trans ((congrArg (uniformizer V).obj h1).trans a'.src_mor.symm)
  · exact a.tgt_mor.trans ((congrArg (uniformizer V').obj h2).trans a'.tgt_mor.symm)

theorem exists_domainTrans (x : V.Space) (y : V'.Space)
    (c : (uniformizer (permutedDomain σ hTσ V)).Trans (uniformizer (permutedDomain σ hTσ' V')))
    (hs : c.src = domainPoint σ hTσ V x) (ht : c.tgt = domainPoint σ hTσ' V' y) :
    ∃ a : (uniformizer V).Trans (uniformizer V'), a.src = x ∧ a.tgt = y ∧ domainTrans σ hTσ hTσ' V V' a = c := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_permutedMor σ ((uniformizer V).obj x) ((uniformizer V').obj y) c.mor
    ((c.src_mor.trans (congrArg _ hs)).trans (obj_domainPoint σ hTσ V x))
    ((c.tgt_mor.trans (congrArg _ ht)).trans (obj_domainPoint σ hTσ' V' y))
  exact ⟨⟨x, φ, y, h1, h2⟩, rfl, rfl, TransitionSet.ext hs.symm h3 ht.symm⟩

/-! ## 4. The isomorphisms and the germs -/

theorem heq_morIso (φ : (stableMaps om m δ).Mor) {x y : (stableMaps om m δ).Obj}
    (hs : (stableMaps om m δ).toGroupoidStr.src φ = x) (ht : (stableMaps om m δ).toGroupoidStr.tgt φ = y) :
    HEq (morIso φ hs ht) φ.1.2.2 := by
  subst hs; subst ht; rfl

private lemma heq_permutedIso {α α' β β' : StableMap om m 3 (δ 0)} (e : α = α') (e' : β = β') {f : StableMap.Iso α β}
    {f' : StableMap.Iso α' β'} (h : HEq f f') : HEq (permutedIso σ f) (permutedIso σ f') := by
  subst e e'; rw [eq_of_heq h]

variable {V V'} in
/-- **The isomorphism of `(q, Φ^σ, q')` is `Φ^σ`.** -/
theorem trIso_domainTrans (a : (uniformizer V).Trans (uniformizer V')) :
    trIso (domainTrans σ hTσ hTσ' V V' a) = permutedFamIso σ hT hT' hTσ hTσ' (trIso a) := by
  refine eq_of_heq ((heq_morIso _ _ _).trans (HEq.symm ((heq_permutedFamIso σ hT hT' _ _ _).trans ?_)))
  exact heq_permutedIso σ (congrArg Prod.fst a.src_mor).symm (congrArg Prod.fst a.tgt_mor).symm (heq_morIso _ _ _)

private lemma phi_symm {X Y : StableMap om m 3 (δ 0)} (f : StableMap.Iso X Y) (x : X.dom.S) (y : Y.dom.S) (h : f.φ.φ x = y) :
    f.φ.symm.φ y = x := by subst h; exact f.φ.symm_apply_apply x

section Germ

variable {α α' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

/-- The regularity of a germ after a map into the parameters. -/
private theorem IsSmoothGermOn.comp_map {r : T → D.ParSp 0} {r' : T → D'.ParSp 0} {a : T → GluingPar α.dom}
    {a' : T → GluingPar α'.dom} {φ : ∀ t, D.𝒟.Glued (a t).toPlumbing → D'.𝒟.Glued (a' t).toPlumbing}
    {ψ : ∀ t, D'.𝒟.Glued (a' t).toPlumbing → D.𝒟.Glued (a t).toPlumbing} {S : Set T} (h : IsSmoothGermOn D D' r r' a a' φ ψ S)
    {k : T' → T} (hk : Continuous k) :
    IsSmoothGermOn D D' (fun t => r (k t)) (fun t => r' (k t)) (fun t => a (k t)) (fun t => a' (k t)) (fun t => φ (k t))
      (fun t => ψ (k t)) (k ⁻¹' S) := by
  intro t₀ ht₀
  obtain ⟨N, h1, h2, ⟨f, hf, hf'⟩, P, i1, i2, i3, θ, hθ, h3⟩ := h (k t₀) ht₀
  exact ⟨N, h1, h2, ⟨f, hf, fun t ht => hf' (k t) ht⟩, P, i1, i2, i3, θ, hθ, fun t ht htN => (h3 (k t) ht htN).comp_map hk.continuousAt⟩

set_option maxHeartbeats 4000000 in
/-- **The regularity of a germ does not depend on the numbering.** -/
private theorem IsSmoothGermOn.permuted {r : T → D.ParSp 0} {r' : T → D'.ParSp 0} {a : T → GluingPar α.dom}
    {a' : T → GluingPar α'.dom} {φ : ∀ t, D.𝒟.Glued (a t).toPlumbing → D'.𝒟.Glued (a' t).toPlumbing}
    {ψ : ∀ t, D'.𝒟.Glued (a' t).toPlumbing → D.𝒟.Glued (a t).toPlumbing} {S : Set T} (h : IsSmoothGermOn D D' r r' a a' φ ψ S) :
    IsSmoothGermOn (permutedData σ D) (permutedData σ D') r r' a a' φ ψ S := by
  intro t₀ ht₀
  obtain ⟨N, h1, h2, h3, P, i1, i2, i3, θ, hθ, h4⟩ := h t₀ ht₀
  exact ⟨N, h1, h2, h3, P, i1, i2, i3, θ, hθ, fun t ht htN =>
    smoothIsoAt_renumbered (range_permutedMarked σ α.dom) (range_permutedMarked σ α'.dom) (h4 t ht htN)⟩

/-- Equal maps between the glued surfaces. -/
private theorem heq_glued {X Y : NodalSurface m} {e : Fin m ↪ X.S} (h : range e = range X.marked) {e' : Fin m ↪ Y.S}
    (h' : range e' = range Y.marked) {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {c cσ : PlumbingPar X}
    {c' cσ' : PlumbingPar Y} {𝒟σ : SmallDiskStructure (renumberedSurface X e h)} {𝒟σ' : SmallDiskStructure (renumberedSurface Y e' h')}
    (e1 : 𝒟σ = renumberedDisks e h 𝒟) (e2 : 𝒟σ' = renumberedDisks e' h' 𝒟') (e3 : cσ = c) (e4 : cσ' = c')
    {f : 𝒟.Glued c → 𝒟'.Glued c'} {F : 𝒟σ.Glued cσ → 𝒟σ'.Glued cσ'}
    (H : ∀ p p', f (𝒟.proj c p) = 𝒟'.proj c' p' → F (𝒟σ.proj cσ p) = 𝒟σ'.proj cσ' p') : HEq f F := by
  subst e1 e2 e3 e4
  exact heq_of_eq (glued_ext H)

end Germ

section FamMaps

variable {α α' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} (hT : SmallDiskStructure.TorusConstituents α.dom)
  (hT' : SmallDiskStructure.TorusConstituents α'.dom) (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
  (hTσ' : SmallDiskStructure.TorusConstituents (permutedMap σ α').dom) {q : D.params o hβ} {q' : D'.params o' hβ'}

/-- The map of an isomorphism of members of two families. -/
private def famMap (f : StableMap.Iso (fam hT q) (fam hT' q')) :
    D.𝒟.Glued (gl q).toPlumbing → D'.𝒟.Glued (gl q').toPlumbing := f.φ.φ

/-- The inverse map. -/
private def famInv (f : StableMap.Iso (fam hT q) (fam hT' q')) :
    D'.𝒟.Glued (gl q').toPlumbing → D.𝒟.Glued (gl q).toPlumbing := f.φ.symm.φ

private theorem famMap_iff (f : StableMap.Iso (fam hT q) (fam hT' q')) (p : α.dom.S) (p' : α'.dom.S) :
    famMap hT hT' f (D.𝒟.proj (gl q).toPlumbing p) = D'.𝒟.proj (gl q').toPlumbing p' ↔ f.φ.φ (pr hT q p) = pr hT' q' p' := Iff.rfl

private theorem famInv_iff (f : StableMap.Iso (fam hT q) (fam hT' q')) (p : α.dom.S) (p' : α'.dom.S) :
    famInv hT hT' f (D'.𝒟.proj (gl q').toPlumbing p') = D.𝒟.proj (gl q).toPlumbing p ↔ f.φ.φ (pr hT q p) = pr hT' q' p' :=
  ⟨fun h => (congrArg f.φ.φ (show pr hT q p = f.φ.symm.φ (pr hT' q' p') from h.symm)).trans (f.φ.apply_symm_apply _), fun h => phi_symm _ _ _ h⟩

private theorem heq_famMap (f : StableMap.Iso (fam hT q) (fam hT' q')) :
    HEq (famMap hT hT' f) (famMap hTσ hTσ' (permutedFamIso σ hT hT' hTσ hTσ' f)) :=
  heq_glued (𝒟 := D.𝒟) (𝒟' := D'.𝒟) (𝒟σ := (permutedData σ D).𝒟) (𝒟σ' := (permutedData σ D').𝒟) (c := (gl q).toPlumbing)
    (c' := (gl q').toPlumbing) (cσ := (gl (permutedPar σ q)).toPlumbing) (cσ' := (gl (permutedPar σ q')).toPlumbing)
    (range_permutedMarked σ α.dom) (range_permutedMarked σ α'.dom) (disks_permutedData σ) (disks_permutedData σ)
    (toPlumbing_permutedPar σ q) (toPlumbing_permutedPar σ q') fun p p' h =>
      (famMap_iff hTσ hTσ' _ p p').2 (permutedFamIso_proj σ hT hT' hTσ hTσ' f ((famMap_iff hT hT' f p p').1 h))

private theorem heq_famInv (f : StableMap.Iso (fam hT q) (fam hT' q')) :
    HEq (famInv hT hT' f) (famInv hTσ hTσ' (permutedFamIso σ hT hT' hTσ hTσ' f)) :=
  heq_glued (𝒟' := D.𝒟) (𝒟 := D'.𝒟) (𝒟σ' := (permutedData σ D).𝒟) (𝒟σ := (permutedData σ D').𝒟) (c' := (gl q).toPlumbing)
    (c := (gl q').toPlumbing) (cσ' := (gl (permutedPar σ q)).toPlumbing) (cσ := (gl (permutedPar σ q')).toPlumbing)
    (range_permutedMarked σ α'.dom) (range_permutedMarked σ α.dom) (disks_permutedData σ) (disks_permutedData σ)
    (toPlumbing_permutedPar σ q') (toPlumbing_permutedPar σ q) fun p' p h =>
      (famInv_iff hTσ hTσ' _ p p').2 (permutedFamIso_proj σ hT hT' hTσ hTσ' f ((famInv_iff hT hT' f p p').1 h))

end FamMaps

variable {V V'}

theorem trMap_domainTrans (a : (uniformizer V).Trans (uniformizer V')) : HEq (trMap a) (trMap (domainTrans σ hTσ hTσ' V V' a)) :=
  (heq_famMap σ hT hT' hTσ hTσ' (trIso a)).trans (heq_of_eq (congrArg (famMap hTσ hTσ') (trIso_domainTrans σ hTσ hTσ' a).symm))

theorem trInv_domainTrans (a : (uniformizer V).Trans (uniformizer V')) : HEq (trInv a) (trInv (domainTrans σ hTσ hTσ' V V' a)) :=
  (heq_famInv σ hT hT' hTσ hTσ' (trIso a)).trans (heq_of_eq (congrArg (famInv hTσ hTσ') (trIso_domainTrans σ hTσ hTσ' a).symm))

variable {hTσ} in
private theorem down_of_domainPoint {x : V.Space} {y : (permutedDomain σ hTσ V).Space} (h : domainPoint σ hTσ V x = y) :
    x.down.1 = (show D.ParSp 0 from y.down.1) := by subst h; rfl

private theorem down_tgt (a : (uniformizer V).Trans (uniformizer V')) : (trTgt a).1 = a.tgt.down.1 := rfl

private theorem tgt_domainTrans (a : (uniformizer V).Trans (uniformizer V')) :
    (trTgt a).1 = (show D'.ParSp 0 from (trTgt (domainTrans σ hTσ hTσ' V V' a)).1) := by
  have h : a.tgt.down.1 = (show D'.ParSp 0 from (domainPoint σ hTσ' V' a.tgt).down.1) := down_of_domainPoint σ (V := V') rfl
  exact (down_tgt a).trans (h.trans (down_tgt (domainTrans σ hTσ hTσ' V V' a)).symm)

private theorem glSrc_domainTrans (a : (uniformizer V).Trans (uniformizer V')) :
    gl (trSrc a) = gl (trSrc (domainTrans σ hTσ hTσ' V V' a)) := (gl_permutedPar σ (trSrc a)).symm

private theorem glTgt_domainTrans (a : (uniformizer V).Trans (uniformizer V')) :
    gl (trTgt a) = gl (trTgt (domainTrans σ hTσ hTσ' V V' a)) := (gl_permutedPar σ (trTgt a)).symm

/-- **The smooth germs of transitions correspond** (Theorem 3.13). -/
theorem isSmoothGerm_permuted {Φ : V.Space → (uniformizer V).Trans (uniformizer V')} {S : Set V.Space} (h : IsSmoothGerm V V' Φ S)
    {k : (permutedDomain σ hTσ V).Space → V.Space} (hk : Continuous k) (hk' : ∀ y, domainPoint σ hTσ V (k y) = y) :
    IsSmoothGerm (permutedDomain σ hTσ V) (permutedDomain σ hTσ' V') (fun y => domainTrans σ hTσ hTσ' V V' (Φ (k y))) (k ⁻¹' S) := by
  have h1 := IsSmoothGermOn.comp_map h hk
  have h2 := IsSmoothGermOn.permuted σ h1
  exact IsSmoothGermOn.congr (D := permutedData σ D) (D' := permutedData σ D') h2 (fun y => down_of_domainPoint σ (hk' y))
    (fun y => tgt_domainTrans σ hTσ hTσ' (Φ (k y))) (fun y => glSrc_domainTrans σ hTσ hTσ' (Φ (k y)))
    (fun y => glTgt_domainTrans σ hTσ hTσ' (Φ (k y)))
    (fun y => trMap_domainTrans σ hTσ hTσ' (Φ (k y))) fun y => trInv_domainTrans σ hTσ hTσ' (Φ (k y))

/-! ## 5. The maps of the transitions are sc-smooth -/

section Smooth

universe u

variable {C : GroupoidalCategory.{u}} {U : C.UniformizerConstruction} (F : U.TransitionData) {Ψ Ψ' Ξ Ξ' : U.Unif}

/-- A map of transitions over an sc-smooth map `b` of the sources which respects the germs `F_h` is sc-smooth. -/
theorem isScSmoothMap_transitions (t : F.Tr Ψ Ψ' → F.Tr Ξ Ξ') {b : Ψ.1.O → Ξ.1.O} (hb : Ψ.1.P.IsScSmoothMap Ξ.1.P b)
    (hs : ∀ a : Ψ.1.Trans Ψ'.1, (show Ξ.1.Trans Ξ'.1 from t (F.toTr a)).src = b a.src)
    (hF : ∀ h : Ψ.1.Trans Ψ'.1, ∀ᶠ q in 𝓝 h.src, t (F.toTr (F.map Ψ Ψ' h q)) = F.toTr (F.map Ξ Ξ' (t (F.toTr h)) (b q))) :
    (F.transPolyfold Ψ Ψ').IsScSmoothMap (F.transPolyfold Ξ Ξ') t := by
  have hsrc := F.continuous_src Ψ Ψ'
  have hc : Continuous t := continuous_iff_continuousAt.2 fun h => by
    have h1 : ∀ᶠ a in 𝓝 h, a ∈ (F.sheet Ψ Ψ' h).target := (F.sheet Ψ Ψ' h).open_target.mem_nhds (F.mem_sheet_target _ _ h)
    have h2 := hsrc.continuousAt (x := h) |>.eventually (hF h)
    have h3 : ContinuousAt (fun a : F.Tr Ψ Ψ' => F.toTr (F.map Ξ Ξ' (t h) (b (show Ψ.1.Trans Ψ'.1 from a).src))) h := by
      refine ContinuousAt.comp (g := fun p => F.toTr (F.map Ξ Ξ' (t h) p)) ?_ ((continuousOn_univ.1 hb.continuousOn).continuousAt.comp hsrc.continuousAt)
      exact F.continuousAt_map Ξ Ξ' (t h) (by rw [← hs h]; exact F.mem_dom Ξ Ξ' (t h))
    refine h3.congr ?_
    filter_upwards [h1, h2] with a ha ha'
    obtain ⟨q, hq, rfl⟩ := ha
    have e : (show Ψ.1.Trans Ψ'.1 from F.toTr (F.map Ψ Ψ' h q)).src = q := F.src_map Ψ Ψ' h q hq
    rw [e] at ha' ⊢
    exact ha'.symm
  refine MPolyfold.isScSmoothMap_of_isLocalScDiffeo_comp (F.isLocalScDiffeo_src Ξ Ξ') hc ?_
  exact (hb.comp (F.isLocalScDiffeo_src Ψ Ψ').isScSmoothMap).congr fun a _ => (hs a).symm

end Smooth

/-- A good uniformizing family as a uniformizer. -/
abbrev familyUnif (hD : D.IsWithinExpRadius) (V : D.UniformizingDomain o hβ hT) : (goodUniformizers om m δ).Unif :=
  ⟨uniformizer V, (uniformizer V).obj (centrePt V), ⟨centrePt V, rfl⟩, α, D, hD, o, β, hβ, hT, V, rfl⟩

variable (V V') (hD : D.IsWithinExpRadius) (hD' : D'.IsWithinExpRadius) (hDσ : (permutedData σ D).IsWithinExpRadius)
  (hDσ' : (permutedData σ D').IsWithinExpRadius) {T : (goodUniformizers om m δ).TransitionData}
  (hG : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ S, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h S (T.map Ψ Ψ' h))

include hG in
/-- **The maps of the transitions respect the germs of Theorem 3.13.** -/
theorem domainTrans_map (h : (uniformizer V).Trans (uniformizer V')) :
    ∀ᶠ q in 𝓝 h.src, domainTrans σ hTσ hTσ' V V' (T.map (familyUnif hD V) (familyUnif hD' V') h q) =
      T.map (familyUnif hDσ (permutedDomain σ hTσ V)) (familyUnif hDσ' (permutedDomain σ hTσ' V')) (domainTrans σ hTσ hTσ' V V' h)
        (domainPoint σ hTσ V q) := by
  obtain ⟨S, h1, h2, h3, h4, -, h5⟩ := hG (familyUnif hD V) (familyUnif hD' V') h
  obtain ⟨S', h1', h2', h3', h4', -, h5'⟩ := hG (familyUnif hDσ (permutedDomain σ hTσ V)) (familyUnif hDσ' (permutedDomain σ hTσ' V'))
    (domainTrans σ hTσ hTσ' V V' h)
  have k1 := isSmoothGerm_permuted σ hTσ hTσ' ((goodCS_iff (V := V) (V' := V') _ _).1 h5) (k := (domainHomeo σ hTσ V).symm)
    (domainHomeo σ hTσ V).symm.continuous (domainHomeo σ hTσ V).apply_symm_apply
  have k2 := (goodCS_iff (V := permutedDomain σ hTσ V) (V' := permutedDomain σ hTσ' V') _ _).1 h5'
  have e0 : (domainHomeo σ hTσ V).symm (domainPoint σ hTσ V h.src) = h.src := (domainHomeo σ hTσ V).symm_apply_apply _
  have key := k1.eventually_eq k2 (h1.preimage (domainHomeo σ hTσ V).symm.continuous) h1'
    (fun y hy => (congrArg (domainPoint σ hTσ V) (h4 _ hy)).trans ((domainHomeo σ hTσ V).apply_symm_apply y)) h4'
    (x₀ := domainPoint σ hTσ V h.src) (show (domainHomeo σ hTσ V).symm (domainPoint σ hTσ V h.src) ∈ S from e0.symm ▸ h2) h2'
    ((congrArg (domainTrans σ hTσ hTσ' V V') ((congrArg _ e0).trans h3)).trans h3'.symm)
  filter_upwards [(domainHomeo σ hTσ V).continuous.continuousAt.eventually key] with q hq
  refine Eq.trans ?_ hq
  exact congrArg (fun x => domainTrans σ hTσ hTσ' V V' (T.map (familyUnif hD V) (familyUnif hD' V') h x))
    ((domainHomeo σ hTσ V).symm_apply_apply q).symm

include hG in
/-- **The maps `(q, Φ, q') ↦ (q, Φ^σ, q')` are sc-smooth**, in particular continuous. -/
theorem isScSmoothMap_domainTrans :
    (T.transPolyfold (familyUnif hD V) (familyUnif hD' V')).IsScSmoothMap
      (T.transPolyfold (familyUnif hDσ (permutedDomain σ hTσ V)) (familyUnif hDσ' (permutedDomain σ hTσ' V')))
      (domainTrans σ hTσ hTσ' V V') :=
  isScSmoothMap_transitions T (Ψ := familyUnif hD V) (Ψ' := familyUnif hD' V') (Ξ := familyUnif hDσ (permutedDomain σ hTσ V))
    (Ξ' := familyUnif hDσ' (permutedDomain σ hTσ' V')) (domainTrans σ hTσ hTσ' V V') (b := domainPoint σ hTσ V)
    (isLocalScDiffeo_domainPoint σ hTσ V).isScSmoothMap (fun _ => rfl) (domainTrans_map σ hTσ hTσ' V V' hD hD' hDσ hDσ' hG)

/-! ## 6. The lifted charts -/

variable (A B : LiftedChart om m δ J)

theorem permutedPoint_eq (x : A.V.Space) : permutedPoint σ A x = domainPoint σ (permutedChart σ A).hT A.V x := rfl

/-- **The map of the transitions** `(q, Φ, q') ↦ (q, Φ^σ, q')` for lifted charts. -/
abbrev permutedTrans : A.unif.Trans B.unif → (permutedChart σ A).unif.Trans (permutedChart σ B).unif :=
  domainTrans σ (permutedChart σ A).hT (permutedChart σ B).hT A.V B.V

/-- The uniformizer of a lifted chart. -/
abbrev chartUnif : (goodUniformizers om m δ).Unif := familyUnif A.within A.V

include hG in
theorem isScSmoothMap_permutedTrans :
    (T.transPolyfold (chartUnif A) (chartUnif B)).IsScSmoothMap
      (T.transPolyfold (chartUnif (permutedChart σ A)) (chartUnif (permutedChart σ B))) (permutedTrans σ A B) :=
  isScSmoothMap_domainTrans σ (permutedChart σ A).hT (permutedChart σ B).hT A.V B.V A.within B.within (permutedChart σ A).within
    (permutedChart σ B).within hG

end GWMemoir.General
