import GWMemoir.AreaHSecFamily

/-!
# The uniformizer of the slice of vector-valued sections of class `H^{k,δ}`, any symplectic form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
3.11, Propositions 3.10, 3.12, Theorem 3.13, pp. 65–70), Theorems 3.22, 1.6 and 1.10, read
against the 2021 book, Definitions 19.1.2–19.1.3, the Properties (19.3), Definition 19.4.1 and
Theorems 19.2.2, 19.5.3; at the constant map `u ≡ q` from two spheres joined at a node, with
target `E` and an arbitrary symplectic form `ω`.

The base is `B_{1/2} × E × ℝ^N`: the gluing parameter `a` and the sections
`η_{(c,θ)} = c + ∑ θ_i g_i` of `GWMemoir.AreaHSecFamily`, with `g_i : S → E` vanishing on the
discs, linearly independent, `C¹` at the nodal points, and `∑ θ_i g_i` of class `H^{k,δ}`,
`k ≥ 3`.  The objects are the glued maps `⊕_a exp_u(η_{(c,θ)})` (`areaHSecObj`), stable maps of
the class `(k, δ)`; their area vanishes by `NodalSurface.area_eq_zero_of_C1`.  This extends
`GWMemoir.AreaSecUnif` (smooth sections, `ω` with constant coefficients); the proofs are the
same.

## What is formalized

* `areaHSecCat`, `areaHSecUnif`, `areaHSecU`: the full subcategory of the glued maps of the
  slice, the uniformizer `{1} ⋉ (B_{1/2} × E × ℝ^N) → C` and the construction `F(α) = {Ψ}`.
* `areaHSecCS`: core-smoothness; `areaHSecCS_iff`: it holds exactly on the open sets.
* Proved, with no named proposition: Proposition 3.10, Theorem 3.13 for `areaHSecCS`,
  `CSClosed`, `PointFinite`, Theorems 3.22 and 1.6 (second countability), faithfulness of the
  actions; **`memoir_polyfold_structure_areaHSec`** and **`memoir_theorem_1_10_areaHSec`**.

## Readings

* The slice is finite-dimensional, as in `GWMemoir.AreaSecUnif`; the sc-smoothness of the
  transition germs between two general good families (Lemma 3.17, smoothness part) is not
  covered.
* The class `H^{k,δ}` is asked of the linear combinations `∑ θ_i g_i`; smooth sections satisfy it
  for `δ < 2π` (`AreaSecData.toH`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The objects and the category -/

section Cat

variable (om : SymplecticForm E E) (k : ℕ) {δ : ℝ} (hk : 3 ≤ k) (d : AreaHSecData E k δ)

/-- The objects: the glued maps of the slice on `S_a`, `a ∈ B_{1/2}`. -/
def areaHSecOb : Set (StableMap om 4 k δ) :=
  range fun x : nodeGoodBall × d.Par => areaHSecObj om k hk d x.1 x.2

variable {om k hk d}

instance areaHSec_subsingleton_iso {a a' : nodeGoodBall} {x x' : d.Par} :
    Subsingleton ((areaHSecObj om k hk d a x).Iso (areaHSecObj om k hk d a' x')) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨rfl, rfl⟩ := areaHSec_iso f
  exact (areaHSec_aut_eq_refl f).trans (areaHSec_aut_eq_refl g).symm

lemma areaHSecOb_finite :
    ∀ α ∈ areaHSecOb om k hk d, ∀ β ∈ areaHSecOb om k hk d, Finite (StableMap.Iso α β) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact Finite.of_subsingleton

variable (om k hk d) in
/-- **The full subcategory of the glued maps of the slice.** -/
abbrev areaHSecCat : GroupoidalCategory.{1} := gwSub (areaHSecOb om k hk d) areaHSecOb_finite

/-- The object `areaHSecObj a x` of the category. -/
def areaHSecObjC (a : nodeGoodBall) (x : d.Par) : (areaHSecCat om k hk d).Obj :=
  ⟨areaHSecObj om k hk d a x, (a, x), rfl⟩

theorem areaHSecObjC_injective {x y : nodeGoodBall × d.Par}
    (h : areaHSecObjC (om := om) (k := k) (hk := hk) x.1 x.2 = areaHSecObjC y.1 y.2) : x = y := by
  obtain ⟨h1, h2⟩ := areaHSecObj_injective (congrArg Subtype.val h)
  exact Prod.ext h1 h2

theorem exists_areaHSecObjC (α : (areaHSecCat om k hk d).Obj) :
    ∃ x : nodeGoodBall × d.Par, areaHSecObjC x.1 x.2 = α := by
  obtain ⟨_, x, rfl⟩ := α
  exact ⟨x, rfl⟩

/-- **Every morphism of `areaHSecCat` is a unit** (Proposition 3.12 with `G = {1}`). -/
theorem areaHSecCat_mor_eq_unit (φ : (areaHSecCat om k hk d).Mor) :
    φ = (areaHSecCat om k hk d).toGroupoidStr.unit
      ((areaHSecCat om k hk d).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hβ
  change areaHSecObj om k hk d x.1 x.2 = α at hx
  change areaHSecObj om k hk d y.1 y.2 = β at hy
  subst hx hy
  obtain ⟨h1, h2⟩ := areaHSec_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := areaHSec_aut_eq_refl f
  subst hf
  rfl

theorem areaHSecCat_src_eq_tgt (φ : (areaHSecCat om k hk d).Mor) :
    (areaHSecCat om k hk d).toGroupoidStr.src φ = (areaHSecCat om k hk d).toGroupoidStr.tgt φ := by
  conv_rhs => rw [areaHSecCat_mor_eq_unit φ]
  exact ((areaHSecCat om k hk d).toGroupoidStr.tgt_unit _).symm

/-- Transitions are determined by their source. -/
theorem areaHSec_trans_eq_of_src {Ψ Ψ' : (areaHSecCat om k hk d).Uniformizer} {a b : Ψ.Trans Ψ'}
    (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ',
      c.mor = (areaHSecCat om k hk d).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (areaHSecCat_mor_eq_unit c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((areaHSecCat_src_eq_tgt c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

end Cat

/-! ## 2. The uniformizer -/

section Unif

variable (E) in
/-- The model of the base: `ℂ × (E × ℝ^N)`. -/
abbrev areaHSecModel (N : ℕ) := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E × EuclideanSpace ℝ (Fin N))

/-- `B_{1/2} × E × ℝ^N` as an M-polyfold of the constant scale, on `ULift`. -/
abbrev areaHSecPoly {k : ℕ} {δ : ℝ} (d : AreaHSecData E k δ) :
    MPolyfold (ULift.{1} (nodeGoodBall × d.Par)) :=
  manifoldMPolyfold (areaHSecModel E d.N) (nodeGoodBall × d.Par) Homeomorph.ulift

variable (om : SymplecticForm E E) (k : ℕ) {δ : ℝ} (hk : 3 ≤ k) (d : AreaHSecData E k δ)

/-- The functor `{1} ⋉ (B_{1/2} × E × ℝ^N) → C`, `(a, x) ↦ areaHSecObj a x`. -/
def areaHSecFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} (nodeGoodBall × d.Par)) _ trivAct)
    (areaHSecCat om k hk d).toGroupoidStr :=
  letI := trivAct (Q := nodeGoodBall × d.Par)
  { obj := fun x => areaHSecObjC x.down.1 x.down.2
    mor := fun p => (areaHSecCat om k hk d).toGroupoidStr.unit
      (areaHSecObjC p.2.down.1 p.2.down.2)
    src_mor := fun _ => (areaHSecCat om k hk d).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (areaHSecCat om k hk d).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (areaHSecCat om k hk d).toGroupoidStr.unit (areaHSecObjC y.2.down.1 y.2.down.2) =
        (areaHSecCat om k hk d).toGroupoidStr.comp ((areaHSecCat om k hk d).toGroupoidStr.unit
          (areaHSecObjC x.2.down.1 x.2.down.2))
          ((areaHSecCat om k hk d).toGroupoidStr.unit (areaHSecObjC y.2.down.1 y.2.down.2))
      rw [h']
      exact ((areaHSecCat om k hk d).toGroupoidStr.unit_comp_of_eq
        ((areaHSecCat om k hk d).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the slice** (2021 Definition 19.1.2): `O = B_{1/2} × E × ℝ^N`
(constant scale), `G = {1}`, `Ψ(a, c, θ) = ⊕_a exp_u(η_{(c,θ)})`; fully faithful and injective
on objects (Proposition 3.12 on the slice). -/
def areaHSecUnif : (areaHSecCat om k hk d).Uniformizer where
  O := ULift.{1} (nodeGoodBall × d.Par)
  P := areaHSecPoly d
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (areaHSecPoly d).isScSmoothMap_id
  functor := areaHSecFunctor om k hk d
  injective_obj x x' h := ULift.ext _ _ (areaHSecObjC_injective h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := ULift.ext _ _ (areaHSecObjC_injective
      (hs.symm.trans ((areaHSecCat_src_eq_tgt φ).trans ht)))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (areaHSecCat om k hk d).toGroupoidStr.unit (areaHSecObjC x.down.1 x.down.2) = φ
    rw [areaHSecCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem areaHSecUnif_obj (x : (areaHSecUnif om k hk d).O) :
    (areaHSecUnif om k hk d).obj x = areaHSecObjC x.down.1 x.down.2 := rfl

/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def areaHSecU : (areaHSecCat om k hk d).UniformizerConstruction where
  F _ := {areaHSecUnif om k hk d}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨x, rfl⟩ := exists_areaHSecObjC α
    exact ⟨ULift.up x, rfl⟩

variable {om k hk d}

theorem areaHSecU_unif_eq (Ψ : (areaHSecU om k hk d).Unif) : Ψ.1 = areaHSecUnif om k hk d :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

variable (om k hk d) in
/-- **Memoir Proposition 3.10 on the slice**: every class meets the uniformizer. -/
theorem areaHSecU_hasClassUniformizers : (areaHSecU om k hk d).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem areaHSecUnif_surjective (α : (areaHSecCat om k hk d).Obj) :
    ∃ x : (areaHSecUnif om k hk d).O, (areaHSecUnif om k hk d).obj x = α := by
  obtain ⟨x, rfl⟩ := exists_areaHSecObjC α
  exact ⟨ULift.up x, rfl⟩

end Unif

/-! ## 3. Core-smoothness -/

section Core

variable {om : SymplecticForm E E} {k : ℕ} {δ : ℝ} {hk : 3 ≤ k} {d : AreaHSecData E k δ}

theorem areaHSecIsCorePt_obj (a : nodeGoodBall) (x : d.Par) {z : S22} (hz : z ∈ nodeGoodCore) :
    NodeGoodIsCorePt (α := areaHSecObj om k hk d a x)
      (cast (congrArg NodalSurface.S (areaHSecObj_dom a x).symm) (nodeGoodCoreIn a z)) z :=
  ⟨hz, a, areaHSecObj_dom a x, by rw [cast_cast, cast_eq]⟩

/-- **The domain isomorphism of a morphism, read on the core** (memoir pp. 27–28). -/
def areaHSecCoreMap (φ : (areaHSecCat om k hk d).Mor) (z : S22) : S22 := by
  classical
  exact if z ∈ nodeGoodCore then Classical.epsilon fun z' =>
      ∃ x, NodeGoodIsCorePt (α := φ.1.1) x z ∧ NodeGoodIsCorePt (α := φ.1.2.1) (φ.1.2.2.φ.φ x) z'
    else z

/-- Every domain isomorphism of `areaHSecCat` is the identity on the core. -/
theorem areaHSecCoreMap_eq (φ : (areaHSecCat om k hk d).Mor) : areaHSecCoreMap φ = id := by
  funext z
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hβ
  change areaHSecObj om k hk d x.1 x.2 = α at hx
  change areaHSecObj om k hk d y.1 y.2 = β at hy
  subst hx hy
  obtain ⟨h1, h2⟩ := areaHSec_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := areaHSec_aut_eq_refl f
  subst hf
  unfold areaHSecCoreMap
  split_ifs with hz
  · have hex : ∃ z', ∃ x, NodeGoodIsCorePt (α := areaHSecObj om k hk d a p) x z ∧
        NodeGoodIsCorePt (α := areaHSecObj om k hk d a p) x z' :=
      ⟨z, _, areaHSecIsCorePt_obj a p hz, areaHSecIsCorePt_obj a p hz⟩
    obtain ⟨x, h, h'⟩ := Classical.epsilon_spec hex
    exact (nodeGoodIsCorePt_unique h h').symm
  · rfl

variable (om k hk d) in
/-- **Core-smoothness** (memoir pp. 27–28): the domain isomorphisms of a germ, read on the core,
form an sc-smooth family on `V × (S \ (D_x ∪ D_y))`. -/
def areaHSecCS : CSPred (areaHSecU om k hk d) := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
    (fun x => areaHSecCoreMap (Φ x.1).mor x.2) (V ×ˢ nodeGoodCore)

/-- Core-smoothness holds exactly on the open sets. -/
theorem areaHSecCS_iff {Ψ Ψ' : (areaHSecU om k hk d).Unif} {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1}
    {V : Set Ψ.1.O} : areaHSecCS om k hk d Ψ Ψ' Φ V ↔ IsOpen V := by
  let _ := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  constructor
  · intro h
    have ho : IsOpen (V ×ˢ nodeGoodCore) := h.isOpen
    have hc : Continuous fun q : Ψ.1.O => (q, (Sum.inl (-pt 2) : S22)) :=
      continuous_id.prodMk continuous_const
    have := ho.preimage hc
    rwa [show (fun q : Ψ.1.O => (q, (Sum.inl (-pt 2) : S22))) ⁻¹' (V ×ˢ nodeGoodCore) = V by
      ext q; simp [nodeGood_mem_core]] at this
  · intro hV
    have he : (fun x : Ψ.1.O × S22 => areaHSecCoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => congrFun (areaHSecCoreMap_eq _) x.2
    change (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
      (fun x => areaHSecCoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P nodeGoodS22Poly).mono
      (hV.prod nodeGood_isOpen_core) (subset_univ _)

theorem areaHSecU_csClosed : CSClosed (areaHSecU om k hk d) (areaHSecCS om k hk d) where
  hat _ _ := areaHSecCS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := areaHSecCS_iff.2 (areaHSecCS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := areaHSecCS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := areaHSecCS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-- **Memoir Theorem 3.13 on the slice** (p. 70): every `h ∈ M(Ψ, Ψ')` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem areaHSecU_theorem_3_13 : Theorem_3_13 (areaHSecU om k hk d) (areaHSecCS om k hk d) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((areaHSecU_unif_eq Ψ').trans (areaHSecU_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun q => Ψ'.1.hat (1, q), ?_⟩, fun V₁ Φ₁ V₂ Φ₂ g₁ g₂ => ?_⟩
  · have hh : Ψ'.1.hat (1, h.src) = h := areaHSec_trans_eq_of_src rfl
    have := hatGerm areaHSecU_csClosed Ψ' 1 h.src
    rw [hh] at this
    exact this
  · exact ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun q hq =>
      areaHSec_trans_eq_of_src ((g₁.2.2.2.1 q hq.1).trans (g₂.2.2.2.1 q hq.2).symm)⟩

theorem areaHSecU_pointFinite : PointFinite (areaHSecU om k hk d) := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((areaHSecU_unif_eq Ψ').trans (areaHSecU_unif_eq Ψ).symm))

end Core

/-! ## 4. Theorems 3.22, 1.6 and the polyfold structure -/

section Structure

variable {om : SymplecticForm E E} {k : ℕ} {δ : ℝ} {hk : 3 ≤ k} {d : AreaHSecData E k δ}
variable (T : (areaHSecU om k hk d).TransitionData)

abbrev areaHSecTop : TopologicalSpace (areaHSecCat om k hk d).OrbitSpace :=
  (basicOf (areaHSecU om k hk d) T).natTop (areaHSecU_hasClassUniformizers om k hk d)

theorem continuous_areaHSecπ :
    Continuous[_, areaHSecTop T] fun x : (areaHSecUnif om k hk d).O =>
      (areaHSecCat om k hk d).π ((areaHSecUnif om k hk d).obj x) :=
  (basicOf (areaHSecU om k hk d) T).continuous_π_obj (areaHSecU_hasClassUniformizers om k hk d)
    (α := areaHSecObjC nodeGoodBall0 0) (mem_singleton _)

theorem surjective_areaHSecπ :
    Surjective fun x : (areaHSecUnif om k hk d).O =>
      (areaHSecCat om k hk d).π ((areaHSecUnif om k hk d).obj x) := by
  intro z
  obtain ⟨a, rfl⟩ := (areaHSecCat om k hk d).toGroupoidStr.surjective_π z
  obtain ⟨x, hx⟩ := areaHSecUnif_surjective a
  exact ⟨x, congrArg (areaHSecCat om k hk d).π hx⟩

theorem injective_areaHSecπ :
    Injective fun x : (areaHSecUnif om k hk d).O =>
      (areaHSecCat om k hk d).π ((areaHSecUnif om k hk d).obj x) := by
  intro o o' h
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  have h1 := areaHSecCat_src_eq_tgt φ
  rw [hs, ht] at h1
  exact ULift.ext _ _ (areaHSecObjC_injective h1)

/-- **With the natural topology, `Z ≃ₜ B_{1/2} × E × ℝ^N`** (Theorem 19.2.2 (2)). -/
def areaHSecOrbitHomeomorph :
    @Homeomorph (nodeGoodBall × d.Par) (areaHSecCat om k hk d).OrbitSpace _ (areaHSecTop T) :=
  let _ := areaHSecTop T
  Homeomorph.ulift.symm.trans
    ((Equiv.ofBijective _ ⟨injective_areaHSecπ, surjective_areaHSecπ⟩).toHomeomorphOfContinuousOpen
      (continuous_areaHSecπ T) fun _ hV =>
        (basicOf (areaHSecU om k hk d) T).theorem_19_2_2_two
          (areaHSecU_hasClassUniformizers om k hk d)
          (α := areaHSecObjC nodeGoodBall0 0) (mem_singleton _) hV)

theorem areaHSecOrbitHomeomorph_apply (x : nodeGoodBall × d.Par) :
    areaHSecOrbitHomeomorph T x = (areaHSecCat om k hk d).π (areaHSecObjC x.1 x.2) := rfl

theorem areaHSecU_metrizable : @TopologicalSpace.MetrizableSpace _ (areaHSecTop T) :=
  (basicOf (areaHSecU om k hk d) T).metrizableSpace_natTop_of_surjective
    (areaHSecU_hasClassUniformizers om k hk d)
    (α := areaHSecObjC nodeGoodBall0 0)
    (Ψ := areaHSecUnif om k hk d) (mem_singleton _) surjective_areaHSecπ

/-- **Memoir Theorem 3.22 on the slice** (properness (v1) of Definition 19.4.1), for every
transition data. -/
theorem areaHSecU_theorem_3_22 : Theorem_3_22 (areaHSecU om k hk d) T :=
  ((basicOf (areaHSecU om k hk d) T).proposition_19_4_2_one_iff_two
      (areaHSecU_hasClassUniformizers om k hk d)).2
    (((basicOf (areaHSecU om k hk d) T).proposition_19_4_7
      (areaHSecU_hasClassUniformizers om k hk d)).1 (areaHSecU_metrizable T)).1

/-- **Memoir Theorem 1.6, second countability, on the slice**, for every transition data. -/
theorem areaHSecU_theorem_1_6_sc :
    Theorem_1_6_sc (areaHSecU om k hk d) T (areaHSecU_hasClassUniformizers om k hk d) := by
  let _ := areaHSecTop T
  have := areaHSecU_metrizable T
  have : TopologicalSpace.SeparableSpace (areaHSecUnif om k hk d).O :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (ULift.{1} (nodeGoodBall × d.Par)))
  have : TopologicalSpace.SeparableSpace (areaHSecCat om k hk d).OrbitSpace :=
    surjective_areaHSecπ.denseRange.separableSpace (continuous_areaHSecπ T)
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (areaHSecCat om k hk d).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated
    (areaHSecCat om k hk d).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

theorem areaHSecU_tangentFaithful : ∀ (α : (areaHSecCat om k hk d).Obj),
    ∀ Ψ ∈ (areaHSecU om k hk d).F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem areaHSecU_locallyFaithful : ∀ (α : (areaHSecCat om k hk d).Obj),
    ∀ Ψ ∈ (areaHSecU om k hk d).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om k hk d) in
/-- The transition data of Theorem 3.13 on the slice. -/
abbrev areaHSecT : (areaHSecU om k hk d).TransitionData :=
  gwTransitionData areaHSecU_theorem_3_13 areaHSecU_csClosed areaHSecU_pointFinite

variable (om k hk d) in
/-- **The polyfold structure of `Z` on the glued maps of the slice of non-constant sections**,
with no named proposition (memoir Theorem 1.6 through `memoir_polyfold_structure`):
Proposition 3.10, Theorem 3.13 for `areaHSecCS`, `CSClosed`, `PointFinite`, Theorems 3.22 and
1.6 (second countability) and the faithfulness of the actions hold; `Z` is metrizable, with
(ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_areaHSec :
    ∃ (hm : @TopologicalSpace.MetrizableSpace (areaHSecCat om k hk d).OrbitSpace
        ((basicOf (areaHSecU om k hk d) (areaHSecT om k hk d)).natTop
          (areaHSecU_hasClassUniformizers om k hk d))),
      (basicOf (areaHSecU om k hk d) (areaHSecT om k hk d)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (areaHSecU om k hk d)
          (areaHSecT om k hk d)).toGCTOfMetrizable
            (areaHSecU_hasClassUniformizers om k hk d) hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (areaHSecU_hasClassUniformizers om k hk d) areaHSecU_theorem_3_13
    areaHSecU_csClosed areaHSecU_pointFinite (areaHSecU_theorem_3_22 _)
    (areaHSecU_theorem_1_6_sc _) areaHSecU_tangentFaithful areaHSecU_locallyFaithful

end Structure

/-! ## 5. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (om : SymplecticForm E E) (k : ℕ) {δ : ℝ} (hk : 3 ≤ k) (d : AreaHSecData E k δ)

/-- The GCT `Z` of the slice (Theorem 19.5.3 (1)). -/
abbrev areaHSecGCT : GCT.{1} :=
  gwGCT (areaHSecU_hasClassUniformizers om k hk d) areaHSecU_theorem_3_13 areaHSecU_csClosed
    areaHSecU_pointFinite (areaHSecU_theorem_3_22 _) (areaHSecU_theorem_1_6_sc _)

/-- The polyfold construction of `Z` on the slice (Theorem 19.5.3 (2)). -/
abbrev areaHSecPC : (areaHSecGCT om k hk d).PolyfoldConstruction :=
  gwPolyfoldConstruction (areaHSecU_hasClassUniformizers om k hk d) areaHSecU_theorem_3_13
    areaHSecU_csClosed areaHSecU_pointFinite (areaHSecU_theorem_3_22 _)
    (areaHSecU_theorem_1_6_sc _)

variable {om k hk d}

/-- **Memoir Theorem 1.10 on the glued maps of the slice** (p. 7): for every vector bundle GCT
`V` over `Z` with strong bundle uniformizers satisfying Proposition 3.39 and
`HasBundleUniformizers`, there is the strong polyfold bundle `W → Z` of the book, the same for
every covering family. -/
theorem memoir_theorem_1_10_areaHSec {V : (areaHSecGCT om k hk d).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction (areaHSecPC om k hk d))
    (h339 : Proposition_3_39 Fb) (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (areaHSecPC om k hk d).IsZhou) (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (areaHSecPC om k hk d).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _ areaHSecU_locallyFaithful) _ c :=
  memoir_theorem_1_10 areaHSecU_tangentFaithful areaHSecU_locallyFaithful Fb h339 hF.onClasses

end Bundle

end GWMemoir
