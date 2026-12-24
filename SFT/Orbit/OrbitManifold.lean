import SFT.Orbit.OrbitInterface
import SFT.Orbit.OrbitExample

/-!
# The set `Y(ℝ × Q, γ̄)` for a manifold `Q`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definition 3.27, Definition D.4 and the first part of Theorem 3.28 (= 3.67);
blueprint 13.4.

`Q` is a manifold without boundary with a proper embedding into some `ℝᴺ` (`HasProperEmbedding`; it exists for compact `Q`), and `γ̄` is a
weighted periodic orbit in `Q`.

* `WeightedOrbit.emb o hφ`: the orbit `([φ ∘ γ], T, k, δ)` in `ℝᴺ`.
* **`PwMap o o'`**: the morphisms of the category `Pw`; `PwMap.ext hφ hφ'`: an extension to a map of the ambient spaces.
* **`ZQ D o`**, **`XQ D o`**, **`YQ D o = Z_D(ℝ × Q) ⊔ (0,1) × Ẋ(ℝ × Q)`**: triples of maps into `ℝ × Q`, resp. pairs `(a, w)` with
  `w : Z_a → ℝ × Q`, for which the composition with `Id × φ` has the class of the definitions for `ℝᴺ`, for *some* proper embedding `φ`.
  `classZ_iff`, `classX_iff`: then this holds for *every* proper embedding ("well-defined independent of the choice").
  Neither the set nor the class mentions a cut-off function.
* **`embQ hφ hβ : YQ D o → Y(ℝ × ℝᴺ, φ_*γ̄)`**, `(r, u) ↦ (r, (Id × φ) ∘ u)`; `embQ_injective`; **`range_embQ`**: the image is the set
  `Σ_φ` of the elements with values in `ℝ × φ(Q)`.
* `PwMap.mapQ`: `h̃_*`; `embQ_mapQ`; `mapQ_id`, `mapQ_comp`; `rQ`, `aQ`, `aDecQ`; the actions of `ℝ` and of the automorphisms of the disk pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace E' Q']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {Q'' : Type*} [TopologicalSpace Q''] [ChartedSpace E'' Q'']
  {N M : ℕ}

/-! ## 1. Weighted periodic orbits in a manifold -/

variable (E Q) in
/-- **The assumption on `Q` of Definition 3.27**: there is a proper embedding into some `ℝᴺ`. -/
class HasProperEmbedding : Prop where
  exists_emb : ∃ (N : ℕ) (φ : Q → RN N), IsProperEmbedding E φ

/-- A compact manifold has a proper embedding into some `ℝᴺ`. -/
instance hasProperEmbedding_of_compactSpace [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] :
    HasProperEmbedding E Q := by
  obtain ⟨N, φ, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  exact ⟨N, φ, .of_compactSpace h1 h2.injective h3⟩

/-- It is sufficient to have a proper embedding into some finite-dimensional vector space. -/
theorem HasProperEmbedding.of_vectorSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {φ : Q → V}
    (hφ : IsProperEmbedding E φ) : HasProperEmbedding E Q := ⟨_, _, hφ.linearEquiv_comp (toEuclidean (E := V))⟩

/-- `ℝᴺ` itself. -/
instance hasProperEmbedding_RN (N : ℕ) : HasProperEmbedding (RN N) (RN N) :=
  ⟨N, id, isProperEmbedding_iff.2 ⟨contMDiff_id, .id, fun x => by rw [mfderiv_id]; exact injective_id⟩⟩

/-- **The weighted orbit `([φ ∘ γ], T, k, δ)` in `ℝᴺ`**, for a proper embedding `φ : Q → ℝᴺ`. -/
def WeightedOrbit.emb (o : WeightedOrbit 𝓘(ℝ, E) Q) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) : WOrbitRN N where
  toEmbeddedOrbit := o.toEmbeddedOrbit.mapEmb hφ
  δ := o.δ
  δ_pos := o.δ_pos
  δ_mono := o.δ_mono

lemma WeightedOrbit.mem_emb (o : WeightedOrbit 𝓘(ℝ, E) Q) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {γ : S1 → Q}
    (h : γ ∈ o.cls) : φ ∘ γ ∈ (o.emb hφ).cls := ⟨γ, h, rfl⟩

/-- **The morphisms of the category `Pw`** (Definition 3.27): smooth maps `h : Q → Q'` with `h ∘ γ ∈ [γ']`, where `T`, `k` and `δ` agree. -/
structure PwMap (o : WeightedOrbit 𝓘(ℝ, E) Q) (o' : WeightedOrbit 𝓘(ℝ, E') Q') where
  /-- The map `Q → Q'`. -/
  h : Q → Q'
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ h
  T_eq : o'.T = o.T
  k_eq : o'.k = o.k
  δ_eq : o'.δ = o.δ
  maps : ∀ γ ∈ o.cls, h ∘ γ ∈ o'.cls

variable {o : WeightedOrbit 𝓘(ℝ, E) Q} {o' : WeightedOrbit 𝓘(ℝ, E') Q'} {o'' : WeightedOrbit 𝓘(ℝ, E'') Q''}

/-- The identity. -/
def PwMap.id (o : WeightedOrbit 𝓘(ℝ, E) Q) : PwMap o o := ⟨_root_.id, contMDiff_id, rfl, rfl, rfl, fun _ h => h⟩

/-- The composition. -/
def PwMap.comp (F' : PwMap o' o'') (F : PwMap o o') : PwMap o o'' :=
  ⟨F'.h ∘ F.h, F'.smooth.comp F.smooth, F'.T_eq.trans F.T_eq, F'.k_eq.trans F.k_eq, F'.δ_eq.trans F.δ_eq,
    fun γ h => F'.maps _ (F.maps γ h)⟩

section Ext

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] (F : PwMap o o') {φ : Q → RN N} (hφ : IsProperEmbedding E φ)
  {φ' : Q' → RN M} (hφ' : IsProperEmbedding E' φ')

/-- **An extension of `h : Q → Q'` to the ambient spaces**, for proper embeddings of `Q` and `Q'`. -/
def PwMap.ext : OrbitMap (o.emb hφ) (o'.emb hφ') where
  f := (exists_contDiff_extension_map hφ hφ' F.smooth).choose
  smooth := (exists_contDiff_extension_map hφ hφ' F.smooth).choose_spec.1
  T_eq := F.T_eq
  k_eq := F.k_eq
  δ_eq := F.δ_eq
  maps := by
    obtain ⟨γ, h⟩ := o.nonempty_cls
    refine ⟨φ ∘ γ, o.mem_emb hφ h, ?_⟩
    have e : (exists_contDiff_extension_map hφ hφ' F.smooth).choose ∘ φ ∘ γ = φ' ∘ F.h ∘ γ :=
      funext fun t => (exists_contDiff_extension_map hφ hφ' F.smooth).choose_spec.2 (γ t)
    rw [e]; exact o'.mem_emb hφ' (F.maps γ h)

lemma PwMap.ext_apply (x : Q) : (F.ext hφ hφ').f (φ x) = φ' (F.h x) :=
  (exists_contDiff_extension_map hφ hφ' F.smooth).choose_spec.2 x

lemma PwMap.tmap_ext (v : ℝ × Q) : tmap (F.ext hφ hφ').f (tmap φ v) = tmap φ' (tmap F.h v) :=
  Prod.ext rfl (F.ext_apply hφ hφ' v.2)

end Ext

/-! ## 2. The sets `Z_D(ℝ × Q)`, `Ẋ(ℝ × Q)` and `Y(ℝ × Q)` -/

section Sets

variable {D : DiskPair}

/-- `(Id × φ) ∘ w` on `Z_a`, extended by `0`. -/
def embMap {A : Type*} (φ : A → RN N) (a : D.GluePar) (w : Z a → ℝ × A) (p : D.X.Pt × D.Y.Pt) : Tgt N :=
  open Classical in if h : p ∈ Z a then tmap φ (w ⟨p, h⟩) else 0

lemma embMap_of_mem {A : Type*} (φ : A → RN N) {a : D.GluePar} (w : Z a → ℝ × A) (p : Z a) : embMap φ a w p = tmap φ (w p) :=
  dif_pos p.2

lemma embMap_of_notMem {A : Type*} (φ : A → RN N) {a : D.GluePar} (w : Z a → ℝ × A) {p : D.X.Pt × D.Y.Pt} (h : p ∉ Z a) :
    embMap φ a w p = 0 := dif_neg h

/-- The class of `Z_D(ℝ × Q, γ̄)`, tested with the proper embedding `φ` (Definition D.4). -/
def ClassZ (o : WeightedOrbit 𝓘(ℝ, E) Q) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) (u : Triple D Q) : Prop :=
  IsZD (o.emb hφ).toEmbeddedOrbit (o.emb hφ).δ_pos.le (by norm_num : 2 ≤ 3) (mapTriple φ u)

/-- The class of `Ẋ(ℝ × Q)`, tested with the proper embedding `φ`. -/
def ClassX (o : WeightedOrbit 𝓘(ℝ, E) Q) {φ : Q → RN N} (_ : IsProperEmbedding E φ) (a : D.GluePar) (w : Z a → ℝ × Q) : Prop :=
  MemH3 o.δ_pos.le a (embMap φ a w)

section Class

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] (F : PwMap o o') {φ : Q → RN N} (hφ : IsProperEmbedding E φ)
  {φ' : Q' → RN M} (hφ' : IsProperEmbedding E' φ')

lemma PwMap.mapTriple_ext (u : Triple D Q) : mapTriple (F.ext hφ hφ').f (mapTriple φ u) = mapTriple φ' (mapTriple F.h u) :=
  Prod.ext (funext fun _ => F.tmap_ext hφ hφ' _) (Prod.ext rfl (funext fun _ => F.tmap_ext hφ hφ' _))

lemma PwMap.compMap_ext (a : D.GluePar) (w : Z a → ℝ × Q) :
    OrbitMap.compMap (F.ext hφ hφ').f a (embMap φ a w) = embMap φ' a (tmap F.h ∘ w) := by
  funext p
  by_cases h : p ∈ Z a
  · rw [OrbitMap.compMap_of_mem _ _ h, embMap_of_mem φ w ⟨p, h⟩, embMap_of_mem φ' _ ⟨p, h⟩]; exact F.tmap_ext hφ hφ' _
  · rw [OrbitMap.compMap_of_notMem _ _ h, embMap_of_notMem _ _ h]

/-- `h̃` preserves the class. -/
theorem PwMap.classZ {u : Triple D Q} (hu : ClassZ o hφ u) : ClassZ o' hφ' (mapTriple F.h u) := by
  have h := ((F.ext hφ hφ').mapZD D ⟨_, hu⟩).2
  have e : ((F.ext hφ hφ').mapZD D ⟨_, hu⟩).1 = mapTriple φ' (mapTriple F.h u) := F.mapTriple_ext hφ hφ' u
  rw [e] at h
  exact h

theorem PwMap.classX {a : D.GluePar} (ha : a.abs ≠ 0) {w : Z a → ℝ × Q} (hw : ClassX o hφ a w) :
    ClassX o' hφ' a (tmap F.h ∘ w) := by
  have h := (F.ext hφ hφ').memH3_compMap isCutoff_stdCutoff
    (XDot.mk' (D := D) (o := o.emb hφ) isCutoff_stdCutoff a (embMap φ a w) ha (fun _ h => embMap_of_notMem _ _ h) hw)
  have e := F.compMap_ext hφ hφ' a w
  change MemH3 _ a (OrbitMap.compMap (F.ext hφ hφ').f a (embMap φ a w)) at h
  rw [e] at h; exact h

/-- **The class of `Z_D(ℝ × Q)` does not depend on the proper embedding** (Definition D.4). -/
theorem classZ_iff {φ' : Q → RN M} (hφ' : IsProperEmbedding E φ') (u : Triple D Q) : ClassZ o hφ u ↔ ClassZ o hφ' u :=
  ⟨fun h => (PwMap.id o).classZ hφ hφ' h, fun h => (PwMap.id o).classZ hφ' hφ h⟩

/-- **The class of `Ẋ(ℝ × Q)` does not depend on the proper embedding.** -/
theorem classX_iff {φ' : Q → RN M} (hφ' : IsProperEmbedding E φ') {a : D.GluePar} (ha : a.abs ≠ 0) (w : Z a → ℝ × Q) :
    ClassX o hφ a w ↔ ClassX o hφ' a w :=
  ⟨fun h => (PwMap.id o).classX hφ hφ' ha h, fun h => (PwMap.id o).classX hφ' hφ ha h⟩

end Class

/-- **The set `Z_D^{3,δ₀}(ℝ × Q, γ̄)`**: the triples `(ũ^x, [x̂, ŷ], ũ^y)` of maps into `ℝ × Q` of the class of Definition D.4 with matching
asymptotic values. -/
def ZQ (D : DiskPair) (o : WeightedOrbit 𝓘(ℝ, E) Q) : Type _ := {u : Triple D Q // ∃ (N : ℕ) (φ : Q → RN N) (hφ : IsProperEmbedding E φ), ClassZ o hφ u}

/-- **The set `Ẋ_D³(ℝ × Q)`** of the pairs `(a, w)`, `a ≠ 0`, `w ∈ H³(Z_a, ℝ × Q)`. -/
def XQ (D : DiskPair) (o : WeightedOrbit 𝓘(ℝ, E) Q) : Type _ := {z : Σ a : D.GluePar, (Z a → ℝ × Q) // z.1.abs ≠ 0 ∧
  ∃ (N : ℕ) (φ : Q → RN N) (hφ : IsProperEmbedding E φ), ClassX o hφ z.1 z.2}

/-- **The set `Y_D(ℝ × Q, γ̄) = ({0} × Z_D(ℝ × Q)) ⊔ (0,1) × Ẋ_D(ℝ × Q)`** (Theorem 3.28). -/
def YQ (D : DiskPair) (o : WeightedOrbit 𝓘(ℝ, E) Q) : Type _ := ZQ D o ⊕ (Ioo (0 : ℝ) 1 × XQ D o)

/-- The point `(0, u)`. -/
def YQ.node (u : ZQ D o) : YQ D o := Sum.inl u

/-- The point `(r, (a, w))`, `r > 0`. -/
def YQ.glued (z : Ioo (0 : ℝ) 1 × XQ D o) : YQ D o := Sum.inr z

@[elab_as_elim]
lemma YQ.ind {p : YQ D o → Prop} (h0 : ∀ u, p (YQ.node u)) (h1 : ∀ z, p (YQ.glued z)) (y : YQ D o) : p y := by
  cases y with
  | inl u => exact h0 u
  | inr z => exact h1 z

/-- `r̄ : Y → [0,1)`. -/
def rQ (y : YQ D o) : Ico (0 : ℝ) 1 := Sum.elim (fun _ => ⟨0, le_rfl, one_pos⟩) (fun z => ⟨z.1, z.1.2.1.le, z.1.2.2⟩) y

/-- `ā : Y → 𝔹_D`. -/
def aQ (y : YQ D o) : D.GluePar := Sum.elim (fun u => GluePar.mk ⟨0, by norm_num⟩ u.1.2.1) (fun z => z.2.1.1) y

/-- `ā_d : Y → [0,1/4) × 𝕊_{x,y}`. -/
def aDecQ (y : YQ D o) : Ico (0 : ℝ) (1 / 4) × D.Angle :=
  Sum.elim (fun u => (⟨0, by norm_num⟩, u.1.2.1)) (fun z => (exists_decorated z.2.1.1).choose) y

/-! ## 3. The embedding into `Y(ℝ × ℝᴺ, φ_*γ̄)` -/

section Emb

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma ZQ.classZ (u : ZQ D o) : ClassZ o hφ u.1 := by
  obtain ⟨u, M, φ', hφ', h⟩ := u
  exact (classZ_iff hφ' hφ u).1 h

lemma XQ.classX (z : XQ D o) : ClassX o hφ z.1.1 z.1.2 := by
  obtain ⟨z, h0, M, φ', hφ', h⟩ := z
  exact (classX_iff hφ' hφ h0 z.2).1 h

/-- `(ũ^x, [x̂, ŷ], ũ^y) ↦ ((Id × φ) ∘ ũ^x, [x̂, ŷ], (Id × φ) ∘ ũ^y)`. -/
def embZ (u : ZQ D o) : ZD D (o.emb hφ) := ⟨mapTriple φ u.1, u.classZ hφ⟩

/-- `(a, w) ↦ (a, (Id × φ) ∘ w)`. -/
def embX (z : XQ D o) : XDot D (o.emb hφ) hβ :=
  XDot.mk' hβ z.1.1 (embMap φ z.1.1 z.1.2) z.2.1 (fun _ h => embMap_of_notMem _ _ h) (z.classX hφ)

/-- **The embedding `Id × φ` on `Y`**: `(r, u) ↦ (r, (Id × φ) ∘ u)`. -/
def embQ (y : YQ D o) : YD D (o.emb hφ) hβ :=
  Sum.elim (fun u => YD.node hβ (embZ hφ u)) (fun z => YD.glued hβ (z.1, embX hφ hβ z.2)) y

@[simp] lemma embQ_node (u : ZQ D o) : embQ hφ hβ (YQ.node u) = YD.node hβ (embZ hφ u) := rfl

@[simp] lemma embQ_glued (z : Ioo (0 : ℝ) 1 × XQ D o) : embQ hφ hβ (YQ.glued z) = YD.glued hβ (z.1, embX hφ hβ z.2) := rfl

lemma par_embX (z : XQ D o) : XDot.par hβ (embX hφ hβ z) = z.1.1 := rfl

lemma map_embX (z : XQ D o) (p : Z z.1.1) : XDot.map hβ (embX hφ hβ z) p = tmap φ (z.1.2 p) := embMap_of_mem _ _ p

lemma rBarY_embQ (y : YQ D o) : rBarY hβ (embQ hφ hβ y) = rQ y := by
  induction y using YQ.ind with
  | h0 u => rfl
  | h1 z => rfl

lemma aBarY_embQ (y : YQ D o) : aBarY hβ (embQ hφ hβ y) = aQ y := by
  induction y using YQ.ind with
  | h0 u => rfl
  | h1 z => rfl

lemma aDecY_embQ (y : YQ D o) : aDecY hβ (embQ hφ hβ y) = aDecQ y := by
  induction y using YQ.ind with
  | h0 u => rfl
  | h1 z => rfl

include hφ in
lemma tmap_injective : Injective (tmap φ) := fun _ _ h =>
  Prod.ext (congrArg (fun t : Tgt N => t.1) h :) (hφ.injective (congrArg (fun t : Tgt N => t.2) h :))

lemma embZ_injective : Injective (embZ (D := D) (o := o) hφ) := fun u u' h => by
  have h1 := congrArg Subtype.val h
  refine Subtype.ext (Prod.ext (funext fun p => tmap_injective hφ (congrFun (congrArg Prod.fst h1) p))
    (Prod.ext ?_ (funext fun p => tmap_injective hφ (congrFun (congrArg (fun t : Triple D (RN N) => t.2.2) h1) p))))
  exact congrArg (fun t : Triple D (RN N) => t.2.1) h1

lemma embX_injective : Injective (embX (D := D) (o := o) hφ hβ) := by
  rintro ⟨⟨a, w⟩, h⟩ ⟨⟨a', w'⟩, h'⟩ e
  have h1 : a = a' := congrArg (XDot.par hβ) e
  subst h1
  have h2 : w = w' := funext fun p => tmap_injective hφ
    (((embMap_of_mem φ w p).symm.trans (congrFun (congrArg (XDot.map hβ) e) p)).trans (embMap_of_mem φ w' p))
  subst h2; rfl

/-- **`embQ` is injective.** -/
theorem embQ_injective : Injective (embQ (D := D) (o := o) hφ hβ) := by
  rintro (u | z) (u' | z') h
  · exact congrArg Sum.inl (embZ_injective hφ (YD.node_injective hβ h))
  · exact absurd h (YD.node_ne_glued hβ _ _)
  · exact absurd h.symm (YD.node_ne_glued hβ _ _)
  · have h1 := YD.glued_injective hβ h
    exact congrArg Sum.inr (Prod.ext (congrArg (fun t : XD D (o.emb hφ) hβ => t.1) h1 :) (embX_injective hφ hβ (congrArg Prod.snd h1)))

/-- **The image of `embQ` is `Σ_φ`**, the set of the elements with values in `ℝ × φ(Q)`. -/
theorem range_embQ : range (embQ (D := D) (o := o) hφ hβ) = valSet hβ (range φ) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, rfl⟩
    induction y using YQ.ind with
    | h0 u => exact ⟨fun p => ⟨_, rfl⟩, fun p => ⟨_, rfl⟩⟩
    | h1 z => exact fun p hp => ⟨(z.2.1.2 ⟨p, hp⟩).2, congrArg Prod.snd (map_embX hφ hβ z.2 ⟨p, hp⟩).symm⟩
  · induction y using YD.ind with
    | h0 u =>
      choose f hf using hy.1
      choose g hg using hy.2
      let v : Triple D Q := (fun p => ((u.1.1 p).1, f p), u.1.2.1, fun p => ((u.1.2.2 p).1, g p))
      have e : mapTriple φ v = u.1 := Prod.ext (funext fun p => Prod.ext rfl (hf p)) (Prod.ext rfl (funext fun p => Prod.ext rfl (hg p)))
      exact ⟨YQ.node ⟨v, N, φ, hφ, by rw [ClassZ, e]; exact u.2⟩, congrArg (YD.node hβ) (Subtype.ext e)⟩
    | h1 z =>
      choose f hf using hy
      let w : Z (XDot.par hβ z.2) → ℝ × Q := fun p => ((XDot.map hβ z.2 p).1, f p p.2)
      have e : embMap φ (XDot.par hβ z.2) w = XDot.map hβ z.2 := funext fun p => by
        by_cases h : p ∈ Z (XDot.par hβ z.2)
        · rw [embMap_of_mem φ w ⟨p, h⟩]; exact Prod.ext rfl (hf p h)
        · rw [embMap_of_notMem _ _ h, XDot.map_zero hβ z.2 p h]
      exact ⟨YQ.glued (z.1, ⟨⟨_, w⟩, XDot.abs_ne hβ z.2, N, φ, hφ, by rw [ClassX, e]; exact XDot.memH3 hβ z.2⟩),
        congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext' hβ rfl e))⟩

lemma embQ_mem (y : YQ D o) : embQ hφ hβ y ∈ valSet hβ (range φ) := by rw [← range_embQ hφ hβ]; exact ⟨y, rfl⟩

/-- `embQ` for two cut-off functions: the change of the cut-off function is the identity on the values. -/
lemma cutoffChange_embQ {β' : ℝ → ℝ} (hβ' : IsCutoff β') (y : YQ D o) : cutoffChange hβ hβ' (embQ hφ hβ y) = embQ hφ hβ' y := by
  induction y using YQ.ind with
  | h0 u => rfl
  | h1 z => rfl

end Emb

/-! ## 4. The induced maps -/

section Induced

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [HasProperEmbedding E' Q'] (F : PwMap o o')

/-- `h̃_*` on `Z_D(ℝ × Q)`. -/
def PwMap.mapZQ (u : ZQ D o) : ZQ D o' := ⟨mapTriple F.h u.1, by
  obtain ⟨u, N, φ, hφ, h⟩ := u
  obtain ⟨M, φ', hφ'⟩ := HasProperEmbedding.exists_emb (E := E') (Q := Q')
  exact ⟨M, φ', hφ', F.classZ hφ hφ' h⟩⟩

/-- `h̃_*` on `Ẋ(ℝ × Q)`. -/
def PwMap.mapXQ (z : XQ D o) : XQ D o' := ⟨⟨z.1.1, tmap F.h ∘ z.1.2⟩, z.2.1, by
  obtain ⟨z, h0, N, φ, hφ, h⟩ := z
  obtain ⟨M, φ', hφ'⟩ := HasProperEmbedding.exists_emb (E := E') (Q := Q')
  exact ⟨M, φ', hφ', F.classX hφ hφ' h0 h⟩⟩

/-- **The induced map `h̃_* : Y(ℝ × Q, γ̄) → Y(ℝ × Q', γ̄')`**, `(r, u) ↦ (r, (Id × h) ∘ u)`. -/
def PwMap.mapQ (y : YQ D o) : YQ D o' :=
  Sum.elim (fun u => YQ.node (F.mapZQ u)) (fun z => YQ.glued (z.1, F.mapXQ z.2)) y

variable {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {φ' : Q' → RN M} (hφ' : IsProperEmbedding E' φ') {β : ℝ → ℝ} (hβ : IsCutoff β)
  [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ Q']

/-- **`h̃_*` is the restriction of the map induced by an extension of `h`.** -/
theorem PwMap.embQ_mapQ (y : YQ D o) : embQ hφ' hβ (F.mapQ y) = (F.ext hφ hφ').mapYD D hβ (embQ hφ hβ y) := by
  induction y using YQ.ind with
  | h0 u => exact congrArg (YD.node hβ) (Subtype.ext (F.mapTriple_ext hφ hφ' u.1).symm)
  | h1 z => exact congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext' hβ rfl (F.compMap_ext hφ hφ' z.2.1.1 z.2.1.2).symm))

end Induced

@[simp] theorem PwMap.mapQ_id [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [HasProperEmbedding E Q] (y : YQ D o) :
    (PwMap.id o).mapQ y = y := by
  induction y using YQ.ind with
  | h0 u => rfl
  | h1 z => rfl

theorem PwMap.mapQ_comp [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ Q']
    [HasProperEmbedding E' Q'] [HasProperEmbedding E'' Q''] (F' : PwMap o' o'') (F : PwMap o o') (y : YQ D o) :
    (F'.comp F).mapQ y = F'.mapQ (F.mapQ y) := by
  induction y using YQ.ind with
  | h0 u => rfl
  | h1 z => rfl

/-- The embedding with another proper embedding of `Q`. -/
lemma embQ_change [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {φ' : Q → RN M}
    (hφ' : IsProperEmbedding E φ') {β : ℝ → ℝ} (hβ : IsCutoff β) (y : YQ D o) :
    ((PwMap.id o).ext hφ hφ').mapYD D hβ (embQ hφ hβ y) = embQ hφ' hβ y := by
  have : HasProperEmbedding E Q := ⟨_, φ, hφ⟩
  rw [← PwMap.embQ_mapQ, PwMap.mapQ_id]

/-! ## 5. The actions of `ℝ` and of the automorphisms of the disk pair -/

section Actions

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The point of `Ẋ(ℝ × ℝᴺ)` defined by `(a, w)`. -/
private def auxX {φ : Q → RN N} (hφ : IsProperEmbedding E φ) (z : XQ D o) : XDot D (o.emb hφ) isCutoff_stdCutoff :=
  embX hφ isCutoff_stdCutoff z

/-- `c ∗ (ũ^x, [x̂, ŷ], ũ^y)`: addition of `c` in the first component. -/
def shiftZQ (c : ℝ) (u : ZQ D o) : ZQ D o := ⟨translateTriple c u.1, by
  obtain ⟨u, N, φ, hφ, h⟩ := u
  let v : ZD D (o.emb hφ) := ⟨_, h⟩
  exact ⟨N, φ, hφ, (c +ᵥ v).2⟩⟩

/-- `c ∗ (a, w) = (a, w + (c, 0))`. -/
def shiftXQ (c : ℝ) (z : XQ D o) : XQ D o := ⟨⟨z.1.1, fun p => ((z.1.2 p).1 + c, (z.1.2 p).2)⟩, z.2.1, by
  obtain ⟨N, φ, hφ, -⟩ := z.2.2
  refine ⟨N, φ, hφ, ?_⟩
  have h := XDot.memH3 isCutoff_stdCutoff (c +ᵥ auxX hφ z)
  have e : XDot.map isCutoff_stdCutoff (c +ᵥ auxX hφ z) = embMap φ z.1.1 fun p => ((z.1.2 p).1 + c, (z.1.2 p).2) := by
    funext p
    by_cases hp : p ∈ Z z.1.1
    · rw [map_vadd isCutoff_stdCutoff c (auxX hφ z) hp, embMap_of_mem φ _ ⟨p, hp⟩]
      exact congrArg (tShift c) (embMap_of_mem φ z.1.2 ⟨p, hp⟩)
    · rw [embMap_of_notMem _ _ hp]; exact XDot.map_zero isCutoff_stdCutoff (c +ᵥ auxX hφ z) p hp
  rw [e] at h; exact h⟩

lemma symm_mem_Z (g : D.Aut) {a : D.GluePar} (p : Z (g • a)) : (g.1.1.symm p.1.1, g.2.1.symm p.1.2) ∈ Z a :=
  (map_mem_Z_iff g).1 (by rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]; exact p.2)

/-- `g · (ũ^x, [x̂, ŷ], ũ^y) = (ũ^x ∘ g⁻¹, g · [x̂, ŷ], ũ^y ∘ g⁻¹)`. -/
def pushZQ (g : D.Aut) (u : ZQ D o) : ZQ D o := ⟨pushTriple g u.1, by
  obtain ⟨u, N, φ, hφ, h⟩ := u
  let v : ZD D (o.emb hφ) := ⟨_, h⟩
  exact ⟨N, φ, hφ, (g • v).2⟩⟩

/-- `g · (a, w) = (g · a, w ∘ g⁻¹)`. -/
def pushXQ (g : D.Aut) (z : XQ D o) : XQ D o :=
  ⟨⟨g • z.1.1, fun p => z.1.2 ⟨_, symm_mem_Z g p⟩⟩, by change (g • z.1.1).abs ≠ 0; rw [abs_smul_par]; exact z.2.1, by
  obtain ⟨N, φ, hφ, -⟩ := z.2.2
  refine ⟨N, φ, hφ, ?_⟩
  have h := XDot.memH3 isCutoff_stdCutoff (g • auxX hφ z)
  have e : XDot.map isCutoff_stdCutoff (g • auxX hφ z) = embMap φ (g • z.1.1) fun p => z.1.2 ⟨_, symm_mem_Z g p⟩ := by
    funext p
    by_cases hp : p ∈ Z (g • z.1.1)
    · rw [map_smul_xdot, embMap_of_mem φ _ ⟨p, hp⟩]
      exact embMap_of_mem φ z.1.2 ⟨_, symm_mem_Z g ⟨p, hp⟩⟩
    · rw [embMap_of_notMem _ _ hp]; exact XDot.map_zero isCutoff_stdCutoff (g • auxX hφ z) p hp
  rw [e] at h; exact h⟩

instance yqVAdd : VAdd ℝ (YQ D o) := ⟨fun c => Sum.map (shiftZQ c) fun z => (z.1, shiftXQ c z.2)⟩

instance yqSMul : SMul D.Aut (YQ D o) := ⟨fun g => Sum.map (pushZQ g) fun z => (z.1, pushXQ g z.2)⟩

variable {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `embQ` is equivariant for `ℝ`. -/
theorem embQ_vadd (c : ℝ) (y : YQ D o) : embQ hφ hβ (c +ᵥ y) = c +ᵥ embQ hφ hβ y := by
  induction y using YQ.ind with
  | h0 u => rfl
  | h1 z =>
    refine congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext_on hβ rfl fun p hp => ?_))
    refine (embMap_of_mem φ _ ⟨p, hp⟩).trans ((map_vadd hβ c (embX hφ hβ z.2) hp).trans ?_).symm
    exact congrArg (tShift c) (embMap_of_mem φ z.2.1.2 ⟨p, hp⟩)

/-- `embQ` is equivariant for the automorphisms of the disk pair. -/
theorem embQ_smul (g : D.Aut) (y : YQ D o) : embQ hφ hβ (g • y) = g • embQ hφ hβ y := by
  induction y using YQ.ind with
  | h0 u => rfl
  | h1 z =>
    refine congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext_on hβ rfl fun p hp => ?_))
    refine (embMap_of_mem φ _ ⟨p, hp⟩).trans ((map_smul_xdot hβ g (embX hφ hβ z.2) p).trans ?_).symm
    exact embMap_of_mem φ z.2.1.2 ⟨_, symm_mem_Z g ⟨p, hp⟩⟩

variable [HasProperEmbedding E Q]

/-- **The action of `ℝ` on `Y(ℝ × Q)`** by addition in the first component. -/
instance yqAddAction : AddAction ℝ (YQ D o) where
  zero_vadd y := by
    obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
    exact embQ_injective hφ isCutoff_stdCutoff (by rw [embQ_vadd, zero_vadd])
  add_vadd c c' y := by
    obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
    exact embQ_injective hφ isCutoff_stdCutoff (by rw [embQ_vadd, embQ_vadd, embQ_vadd, add_vadd])

/-- **The action of the automorphism group of the disk pair on `Y(ℝ × Q)`.** -/
instance yqMulAction : MulAction D.Aut (YQ D o) where
  one_smul y := by
    obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
    exact embQ_injective hφ isCutoff_stdCutoff (by rw [embQ_smul, one_smul])
  mul_smul g g' y := by
    obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
    exact embQ_injective hφ isCutoff_stdCutoff (by rw [embQ_smul, embQ_smul, embQ_smul, mul_smul])

end Actions

end Sets

end SFT
