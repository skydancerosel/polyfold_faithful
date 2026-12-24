import GWMemoir.General.JFamilyCoverModels

/-!
# Isomorphisms between the models of the bundle `W` over two families of uniformizers

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98),
Theorems 1.10 and 1.12; *Polyfold and Fredholm Theory*, §17.1.

Let `(Ψ_i)`, `(Ψ'_i)` be two families of uniformizers of one category, with bundle data and cocycles.  Local
sc-diffeomorphisms `b_i : O_i → O'_i`, sc-smooth bijections `t_{ij} : M(Ψ_i, Ψ_j) → M(Ψ'_i, Ψ'_j)` which respect sources,
targets, units and compositions, and strong bundle isomorphisms `K_i → K'_i` over `b_i`, compatible with the cocycles, define
a strong bundle equivalence between the models of the two bundles.

## Main definitions and results

* `FamilyIso`: the data `(b, t, k)`;
* `FamilyIso.modelMap`: the functor between the models;
* **`FamilyIso.equivalences_modelMap`**: it is a strong bundle equivalence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BanachFunctor Polyfold.EpStrongBundle
open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction Polyfold.GCT.PolyfoldConstruction
open GroupoidStr (TransitionSet)

variable {C : GCT.{1}} {κ κ' : Type} {Ψ : κ → C.LocalUniformizer} {Ψ' : κ' → C.LocalUniformizer}
  {F : κ → Type 1} {F' : κ' → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)] [∀ i, CompleteSpace (F' i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} {D' : ∀ i, GwIsoBunData (Ψ' i).toUniformizer (F' i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D) (T' : G2cCocycle (Φ := fun i => (Ψ' i).toUniformizer) D')
  (S : C.PolyfoldConstruction) (hmem : ∀ i, ∃ α, Ψ i ∈ S.F α) (hmem' : ∀ i, ∃ α, Ψ' i ∈ S.F α)

/-- **An isomorphism between two families of uniformizers with bundle data and cocycles.** -/
structure FamilyIso where
  /-- the map of the indices -/
  e : κ → κ'
  bijective_e : Bijective e
  /-- the maps `O_i → O'_i` -/
  b : ∀ i, (Ψ i).O → (Ψ' (e i)).O
  surjective_b : ∀ i, Surjective (b i)
  isLocalScDiffeo_b : ∀ i, (Ψ i).P.IsLocalScDiffeo (Ψ' (e i)).P (b i)
  /-- the maps `M(Ψ_i, Ψ_j) → M(Ψ'_i, Ψ'_j)` -/
  t : ∀ i j, (Ψ i).toUniformizer.Trans (Ψ j).toUniformizer → (Ψ' (e i)).toUniformizer.Trans (Ψ' (e j)).toUniformizer
  src_t : ∀ i j a, (t i j a).src = b i a.src
  tgt_t : ∀ i j a, (t i j a).tgt = b j a.tgt
  unit_t : ∀ i x, t i i (TransitionSet.unit x) = TransitionSet.unit (b i x)
  comp_t : ∀ i j k (a : (Ψ j).toUniformizer.Trans (Ψ k).toUniformizer) (a' : (Ψ i).toUniformizer.Trans (Ψ j).toUniformizer)
    (h : C.toGroupoidStr.src a.mor = C.toGroupoidStr.tgt a'.mor)
    (h' : C.toGroupoidStr.src (t j k a).mor = C.toGroupoidStr.tgt (t i j a').mor),
      t i k (TransitionSet.comp a a' h) = TransitionSet.comp (t j k a) (t i j a') h'
  injective_t : ∀ i j, Injective (t i j)
  exists_t : ∀ i j x y c, c.src = b i x → c.tgt = b j y → ∃ a, a.src = x ∧ a.tgt = y ∧ t i j a = c
  isScSmoothMap_t : ∀ i j, (S.transPolyfold (mbU S hmem i) (mbU S hmem j)).IsScSmoothMap
    (S.transPolyfold (mbU S hmem' (e i)) (mbU S hmem' (e j))) (t i j)
  /-- the maps `K_i → K'_i` -/
  k : ∀ i, (D i).K → (D' (e i)).K
  isStrongBundleMap_k : ∀ i, (D i).B.IsStrongBundleMap (D' (e i)).B (b i) (k i)
  injective_k : ∀ i, Injective (k i)
  isoOn_k : ∀ i x, ∃ U U', x ∈ U ∧ (D i).B.IsStrongBundleIsoOn (D' (e i)).B (isStrongBundleMap_k i) U U'
  oneSet_k : ∀ i w, k i w ∈ (D' (e i)).B.oneSet → w ∈ (D i).B.oneSet
  T_k : ∀ i j (a : (Ψ i).toUniformizer.Trans (Ψ j).toUniformizer) (w : (D i).K) (hw : (D i).p w = a.src) (hw' : (D' (e i)).p (k i w) = (t i j a).src),
    k j ((D j).lift a.tgt (T.T i j a ((D i).fiber _ ⟨w, hw⟩))) =
      (D' (e j)).lift (t i j a).tgt (T'.T (e i) (e j) (t i j a) ((D' (e i)).fiber _ ⟨k i w, hw'⟩))

namespace FamilyIso

variable {T T' S hmem hmem'} (H : FamilyIso T T' S hmem hmem')
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer) (hcov' : G1ycCov fun i => (Ψ' i).toUniformizer)
  (hB : G2cTrans T S hmem) (hB' : G2cTrans T' S hmem')

/-- The map of the indices. -/
def idx (i : ULift.{1} κ) : ULift.{1} κ' := ⟨H.e i.down⟩

theorem injective_idx : Injective H.idx := fun _ _ h => ULift.down_injective (H.bijective_e.1 (congrArg ULift.down h))

/-- **The functor `X_Ψ → X_{Ψ'}`** of the base ep-groupoids. -/
def baseMap : EpFunctor (coverModel hcov T S hmem hB).X (coverModel hcov' T' S hmem' hB').X where
  obj := Sigma.map (β₁ := fun i : ULift.{1} κ => (Ψ i.down).O) (β₂ := fun i : ULift.{1} κ' => (Ψ' i.down).O) (H.idx) fun i => H.b i.down
  mor := Sigma.map (β₁ := fun p : ULift.{1} κ × ULift.{1} κ => S.Tr (mbU S hmem p.1.down) (mbU S hmem p.2.down))
    (β₂ := fun p : ULift.{1} κ' × ULift.{1} κ' => S.Tr (mbU S hmem' p.1.down) (mbU S hmem' p.2.down))
      (fun p => (H.idx p.1, H.idx p.2)) fun p => H.t p.1.down p.2.down
  src_mor := fun ⟨p, a⟩ => congrArg (Sigma.mk (β := fun i : ULift.{1} κ' => (Ψ' i.down).O) (H.idx p.1)) (H.src_t _ _ a)
  tgt_mor := fun ⟨p, a⟩ => congrArg (Sigma.mk (β := fun i : ULift.{1} κ' => (Ψ' i.down).O) (H.idx p.2)) (H.tgt_t _ _ a)
  mor_comp φ ψ h := by
    obtain ⟨⟨j', k⟩, a⟩ := φ
    obtain ⟨⟨i, j⟩, a'⟩ := ψ
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    have h3 : TransitionSet.src a = TransitionSet.tgt a' := eq_of_heq h2
    have hc := TransitionSet.mor_composable_of_src_eq_tgt h3
    have h3' : (H.t j'.down k.down a).src = (H.t i.down j'.down a').tgt :=
      (H.src_t _ _ a).trans ((congrArg (H.b j'.down) h3).trans (H.tgt_t _ _ a').symm)
    have hc' := TransitionSet.mor_composable_of_src_eq_tgt h3'
    have e₁ := modelGroupoid_comp_of (S := S) (Ψ := coverBase S hmem) (i := i) (j := j') (j' := j') (k := k) a a' hc
    have e₂ := modelGroupoid_comp_of (S := S) (Ψ := coverBase S hmem') (i := H.idx i) (j := H.idx j') (j' := H.idx j') (k := H.idx k)
      (H.t j'.down k.down a) (H.t i.down j'.down a') hc'
    refine (congrArg (Sigma.map (β₁ := fun p : ULift.{1} κ × ULift.{1} κ => S.Tr (mbU S hmem p.1.down) (mbU S hmem p.2.down))
      (β₂ := fun p : ULift.{1} κ' × ULift.{1} κ' => S.Tr (mbU S hmem' p.1.down) (mbU S hmem' p.2.down))
      (fun p => (H.idx p.1, H.idx p.2)) fun p => H.t p.1.down p.2.down) e₁).trans (Eq.trans ?_ e₂.symm)
    exact congrArg (Sigma.mk (β := fun p : ULift.{1} κ' × ULift.{1} κ' => S.Tr (mbU S hmem' p.1.down) (mbU S hmem' p.2.down)) (H.idx i, H.idx k))
      (H.comp_t _ _ _ a a' hc hc')
  mor_unit := fun ⟨i, x⟩ => congrArg (Sigma.mk (β := fun p : ULift.{1} κ' × ULift.{1} κ' =>
    S.Tr (mbU S hmem' p.1.down) (mbU S hmem' p.2.down)) (H.idx i, H.idx i)) (H.unit_t _ x)
  isScSmoothMap_obj := MPolyfold.isScSmoothMap_sigmaMap _ fun i => (H.isLocalScDiffeo_b i.down).isScSmoothMap
  isScSmoothMap_mor := MPolyfold.isScSmoothMap_sigmaMap _ fun p => H.isScSmoothMap_t p.1.down p.2.down

theorem isEquivalence_baseMap : (H.baseMap hcov hcov' hB hB').IsEquivalence := by
  refine EpFunctor.lemma_10_1_2 _ ?_ ?_
  · have h1 : (H.baseMap hcov hcov' hB hB').toFunctor.Full := (GroupoidFunctor.full_iff _).2 fun x x' ψ hs ht => by
      obtain ⟨i, x⟩ := x
      obtain ⟨j, y⟩ := x'
      obtain ⟨⟨i', j'⟩, c⟩ := ψ
      obtain ⟨rfl, hs'⟩ := Sigma.mk.inj_iff.1 hs
      obtain ⟨rfl, ht'⟩ := Sigma.mk.inj_iff.1 ht
      obtain ⟨a, h1, h2, h3⟩ := H.exists_t _ _ x y c (eq_of_heq hs') (eq_of_heq ht')
      exact ⟨⟨(i, j), a⟩, congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (Ψ i.down).O) i) h1,
        congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (Ψ i.down).O) j) h2,
        congrArg (Sigma.mk (β := fun p : ULift.{1} κ' × ULift.{1} κ' => S.Tr (mbU S hmem' p.1.down) (mbU S hmem' p.2.down)) (H.idx i, H.idx j)) h3⟩
    have h2 : (H.baseMap hcov hcov' hB hB').toFunctor.Faithful := (GroupoidFunctor.faithful_iff _).2 fun φ φ' hs ht he => by
      obtain ⟨⟨i, j⟩, a⟩ := φ
      obtain ⟨⟨i', j'⟩, a'⟩ := φ'
      obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.1 he
      obtain rfl : i = i' := H.injective_idx (congrArg Prod.fst h3)
      obtain rfl : j = j' := H.injective_idx (congrArg Prod.snd h3)
      exact congrArg (Sigma.mk (β := fun p : ULift.{1} κ × ULift.{1} κ => S.Tr (mbU S hmem p.1.down) (mbU S hmem p.2.down)) (i, j))
        (H.injective_t _ _ (eq_of_heq h4))
    have h3 : (H.baseMap hcov hcov' hB hB').toFunctor.EssSurj := (GroupoidFunctor.essSurj_iff _).2 fun y => by
      obtain ⟨⟨j⟩, y⟩ := y
      obtain ⟨i, rfl⟩ := H.bijective_e.2 j
      obtain ⟨x, rfl⟩ := H.surjective_b i y
      exact ⟨⟨ULift.up i, x⟩, (coverModel hcov' T' S hmem' hB').X.unit ⟨ULift.up (H.e i), H.b i x⟩, rfl, rfl⟩
    exact { faithful := h2, full := h1, essSurj := h3 }
  · exact MPolyfold.isLocalScDiffeo_sigmaMap (R := fun i : ULift.{1} κ' => (Ψ' i.down).P) (σ := H.idx)
      (g := fun i : ULift.{1} κ => H.b i.down) (fun i : ULift.{1} κ => (Ψ i.down).P) fun i => H.isLocalScDiffeo_b i.down

/-- The map `(i, v) ↦ (i, k_i(v))` of the total spaces. -/
def totalMap : (coverModel hcov T S hmem hB).W → (coverModel hcov' T' S hmem' hB').W :=
  Sigma.map (β₁ := fun i : ULift.{1} κ => (D i.down).K) (β₂ := fun i : ULift.{1} κ' => (D' i.down).K) H.idx fun i => H.k i.down

theorem isStrongBundleMap_totalMap : (coverModel hcov T S hmem hB).B.IsStrongBundleMap (coverModel hcov' T' S hmem' hB').B
    (H.baseMap hcov hcov' hB hB').obj (H.totalMap hcov hcov' hB hB') :=
  StrongBundle.isStrongBundleMap_sigmaMap (fun i : ULift.{1} κ => (D i.down).B) (fun i : ULift.{1} κ' => (D' i.down).B)
    fun i => H.isStrongBundleMap_k i.down

theorem isMap_totalMap : (coverModel hcov T S hmem hB).E.IsMap (coverModel hcov' T' S hmem' hB').E
    (H.baseMap hcov hcov' hB hB') (H.totalMap hcov hcov' hB hB') where
  isStrongBundleMap := H.isStrongBundleMap_totalMap hcov hcov' hB hB'
  map_μ γ w h := by
    obtain ⟨⟨i, j⟩, a⟩ := γ
    obtain ⟨i', v⟩ := w
    change (⟨i', (D i'.down).p v⟩ : S.ModelObj (coverBase S hmem)) = ⟨i, a.src⟩ at h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    have h'' : (D i'.down).p v = a.src := eq_of_heq h'
    have h3 : (D' (H.e i'.down)).p (H.k i'.down v) = (H.t i'.down j.down a).src :=
      ((H.isStrongBundleMap_k i'.down).covers v).trans ((congrArg (H.b i'.down) h'').trans (H.src_t _ _ a).symm)
    have e1 := congrFun (g2c_transT_eq hcov T S hmem hB i'.down j.down
      (g2cΨb hcov T S hmem hB i'.down).2 (g2cΨb hcov T S hmem hB j.down).2) ⟨(a, v), h''⟩
    have e2 := congrFun (g2c_transT_eq hcov' T' S hmem' hB' (H.e i'.down) (H.e j.down)
      (g2cΨb hcov' T' S hmem' hB' (H.e i'.down)).2 (g2cΨb hcov' T' S hmem' hB' (H.e j.down)).2) ⟨(H.t i'.down j.down a, H.k i'.down v), h3⟩
    refine (congrArg (Sigma.mk (β := fun i : ULift.{1} κ' => (D' i.down).K) (H.idx j)) ((congrArg (H.k j.down) e1).trans ?_)).trans
      (congrArg (Sigma.mk (β := fun i : ULift.{1} κ' => (D' i.down).K) (H.idx j)) e2.symm)
    exact H.T_k i'.down j.down a v h'' h3

/-- **The functor between the models of the two bundles.** -/
def modelMap : coverModel hcov T S hmem hB ⟶ coverModel hcov' T' S hmem' hB' :=
  ⟨H.baseMap hcov hcov' hB hB', (H.isMap_totalMap hcov hcov' hB hB').liftFunctor,
    (H.isMap_totalMap hcov hcov' hB hB').isStrongBundleFunctor_liftFunctor⟩

/-- **It is a strong bundle equivalence.** -/
theorem equivalences_modelMap : SEP.equivalences (H.modelMap hcov hcov' hB hB') := by
  refine SEP.equivalences_of_isStrongBundleIsoOn _ (H.isEquivalence_baseMap hcov hcov' hB hB') ?_ ?_ ?_
  · rintro ⟨i, v⟩ ⟨i', v'⟩ hP he
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hP
    exact Sigma.ext rfl (heq_of_eq (H.injective_k _ (eq_of_heq (Sigma.mk.inj_iff.1 he).2)))
  · intro x
    exact StrongBundle.isStrongBundleIsoOn_sigmaMap (fun i : ULift.{1} κ => (D i.down).B) (fun i : ULift.{1} κ' => (D' i.down).B)
      (fun i => H.isStrongBundleMap_k i.down) (fun i y => H.isoOn_k i.down y) x
  · rintro ⟨i, v⟩ hw
    exact (StrongBundle.mem_oneSet_sigma_iff (B := fun i : ULift.{1} κ => (D i.down).B) v).2
      (H.oneSet_k _ _ ((StrongBundle.mem_oneSet_sigma_iff (B := fun i : ULift.{1} κ' => (D' i.down).B) (i := H.idx i) _).1 hw))

end FamilyIso

end GWMemoir.General
