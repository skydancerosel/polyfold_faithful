import GWMemoir.G1YD1
import GWMemoir.G1YD4
import GWMemoir.FibreInstance

/-!
# The uniformizer of a family of maps into `E`, divided by the lattice

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, Proposition
3.12, for the target `E/Λ`.

Let `O` be an sc-smooth retract on which a discrete group `Γ` acts by translations
(`G1ydLat`), and let `Ψ` be a family of stable maps `Ψ(x)`, `x ∈ O`, into `E` with a group `G`
acting on `O` and morphisms `Ψ(g, x) : Ψ(x) → Ψ(g x)`, such that the translations by `Γ` are
the translations `Ψ(x) ↦ Ψ(x) + l`, `l ∈ Λ`, of the maps (`G1ydFam`).  If `Ψ` is injective, full and
faithful, then

`Ψ_Λ([x]) = π ∘ Ψ(x)`, `Ψ_Λ(g, [x]) = π ∘ Ψ(g, x)`, `[x] ∈ O/Γ`

has the same three properties (`g1ydFam_objQ_injective`, `g1ydFam_full`, `g1ydFam_morQ_inj`), and

**`g1ydUnif`**: `(O/Γ, G, Ψ_Λ)` is a uniformizer for the full subcategory of stable maps on every
set of objects `Ob` which contains the maps `π ∘ Ψ(x)`; the finiteness of the isomorphism sets of
`Ob` enters as a hypothesis.

`g1ydUnif_faithfulAt`: tangent-faithfulness at `[x]` follows from tangent-faithfulness at `x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)} {m k : ℕ} {d : ℝ}

/-! ## 1. Families of maps into `E` with translations -/

variable (L hsq hskew m k d) in
/-- **A family of stable maps into `E` over `O`**, injective, full and faithful for the group `G`,
on which the translations by `Γ` are the translations of the maps by `Λ`. -/
structure G1ydFam {W : ScBanach} {O : Set (W 0)} (Λ : G1ydLat W O) (G : Type 1) [Group G]
    [MulAction G (ULift.{1} O)] where
  /-- the stable map `Ψ(x)` -/
  obj : ULift.{1} O → StableMap (flatOmega L hsq hskew) m k d
  /-- the morphism `Ψ(g, x)` -/
  mor : G → ULift.{1} O → GWMor (flatOmega L hsq hskew) m k d
  mor_src : ∀ g x, (mor g x).1 = obj x
  mor_tgt : ∀ g x, (mor g x).2.1 = obj (g • x)
  mor_mul : ∀ g h x, mor (g * h) x = GWMor.comp (mor g (h • x)) (mor h x)
  mor_one : ∀ x, mor 1 x = ⟨obj x, obj x, StableMap.Iso.refl (obj x)⟩
  injective : Injective obj
  faithful : ∀ g g' x, mor g x = mor g' x → g = g'
  full : ∀ x x' (φ : GWMor (flatOmega L hsq hskew) m k d), φ.1 = obj x → φ.2.1 = obj x' →
    ∃ g, g • x = x' ∧ mor g x = φ
  /-- a translation by `Γ` is a translation of the map by `Λ` -/
  transl : ∀ x (γ : Λ.Γ), ∃ l ∈ L.Λ, obj (g1ydAdd Λ x γ) = g1ydTr (obj x) l ∧
    ∀ g, mor g (g1ydAdd Λ x γ) = g1ydTrMor l (mor g x)
  /-- every translation of the map by `Λ` occurs -/
  transl_surj : ∀ x, ∀ l ∈ L.Λ, ∃ γ : Λ.Γ, obj (g1ydAdd Λ x γ) = g1ydTr (obj x) l

variable {W : ScBanach} {O : Set (W 0)} {Λ : G1ydLat W O} {G : Type 1} [Group G]
  [MulAction G (ULift.{1} O)] (F : G1ydFam L hsq hskew m k d Λ G) (hd : 0 ≤ d)

/-! ## 2. The descended family -/

section Desc

lemma g1ydFam_push_eq {x y : ULift.{1} O} (h : g1ydP Λ x = g1ydP Λ y) :
    g1ydPush hd (F.obj x) = g1ydPush hd (F.obj y) := by
  obtain ⟨γ, rfl⟩ := (g1ydP_eq_iff_exists Λ x y).1 h
  obtain ⟨l, hl, e, -⟩ := F.transl x γ
  rw [e, g1ydPush_tr hd hl]

lemma g1ydFam_pushMor_eq (g : G) {x y : ULift.{1} O} (h : g1ydP Λ x = g1ydP Λ y) :
    g1ydPushMor hd (F.mor g x) = g1ydPushMor hd (F.mor g y) := by
  obtain ⟨γ, rfl⟩ := (g1ydP_eq_iff_exists Λ x y).1 h
  obtain ⟨l, hl, -, e⟩ := F.transl x γ
  rw [e, g1ydPushMor_tr hd hl]

/-- **`Ψ_Λ([x]) = π ∘ Ψ(x)`.** -/
def g1ydObjQ (z : G1ydQ Λ) : StableMap (torusOmega L J₀ hsq hskew) m k d :=
  g1ydPush hd (F.obj (g1ydP_surjective Λ z).choose)

@[simp] theorem g1ydObjQ_mk (x : ULift.{1} O) :
    g1ydObjQ F hd (g1ydP Λ x) = g1ydPush hd (F.obj x) :=
  g1ydFam_push_eq F hd (g1ydP_surjective Λ (g1ydP Λ x)).choose_spec

/-- **`Ψ_Λ(g, [x]) = π ∘ Ψ(g, x)`.** -/
def g1ydMorQ (g : G) (z : G1ydQ Λ) : GWMor (torusOmega L J₀ hsq hskew) m k d :=
  g1ydPushMor hd (F.mor g (g1ydP_surjective Λ z).choose)

@[simp] theorem g1ydMorQ_mk (g : G) (x : ULift.{1} O) :
    g1ydMorQ F hd g (g1ydP Λ x) = g1ydPushMor hd (F.mor g x) :=
  g1ydFam_pushMor_eq F hd g (g1ydP_surjective Λ (g1ydP Λ x)).choose_spec

/-- **The objects `Ψ_Λ([x])` are null-homotopic stable maps.** -/
theorem g1ydObjQ_null (z : G1ydQ Λ) : G1ydNull L (g1ydObjQ F hd z).dom (g1ydObjQ F hd z).u :=
  g1ydNull_push hd _

/-- **`Ψ_Λ` is injective on objects.** -/
theorem g1ydFam_objQ_injective : Injective (g1ydObjQ F hd) := by
  intro z z' h
  obtain ⟨x, rfl⟩ := g1ydP_surjective Λ z
  obtain ⟨y, rfl⟩ := g1ydP_surjective Λ z'
  rw [g1ydObjQ_mk, g1ydObjQ_mk, g1ydPush_eq_iff] at h
  obtain ⟨l, hl, e⟩ := h
  obtain ⟨γ, hγ⟩ := F.transl_surj x l hl
  exact (g1ydP_eq_iff_exists Λ x y).2 ⟨γ, F.injective (e.trans hγ.symm)⟩

variable (hR : G1ydResp Λ G)

include hR in
lemma g1ydMorQ_src (g : G) (z : G1ydQ Λ) : (g1ydMorQ F hd g z).1 = g1ydObjQ F hd z := by
  obtain ⟨x, rfl⟩ := g1ydP_surjective Λ z
  rw [g1ydMorQ_mk, g1ydObjQ_mk]
  exact congrArg (g1ydPush hd) (F.mor_src g x)

include hR in
lemma g1ydMorQ_tgt (g : G) (z : G1ydQ Λ) :
    (g1ydMorQ F hd g z).2.1 = g1ydObjQ F hd (g1ydSmul Λ g z) := by
  obtain ⟨x, rfl⟩ := g1ydP_surjective Λ z
  rw [g1ydMorQ_mk, g1ydSmul_mk hR, g1ydObjQ_mk]
  exact congrArg (g1ydPush hd) (F.mor_tgt g x)

include hR in
theorem g1ydMorQ_mul (g h : G) (z : G1ydQ Λ) :
    g1ydMorQ F hd (g * h) z =
      GWMor.comp (g1ydMorQ F hd g (g1ydSmul Λ h z)) (g1ydMorQ F hd h z) := by
  obtain ⟨x, rfl⟩ := g1ydP_surjective Λ z
  rw [g1ydSmul_mk hR, g1ydMorQ_mk, g1ydMorQ_mk, g1ydMorQ_mk, F.mor_mul,
    g1ydPushMor_comp hd _ _ ((F.mor_src _ _).trans (F.mor_tgt _ _).symm)]

theorem g1ydMorQ_one (z : G1ydQ Λ) : g1ydMorQ F hd 1 z =
    ⟨g1ydObjQ F hd z, g1ydObjQ F hd z, StableMap.Iso.refl _⟩ := by
  obtain ⟨x, rfl⟩ := g1ydP_surjective Λ z
  rw [g1ydMorQ_mk, g1ydObjQ_mk, F.mor_one, g1ydPushMor_one]

/-- **`Ψ_Λ` is faithful.** -/
theorem g1ydFam_morQ_inj {g g' : G} {z : G1ydQ Λ} (h : g1ydMorQ F hd g z = g1ydMorQ F hd g' z) :
    g = g' := by
  obtain ⟨x, rfl⟩ := g1ydP_surjective Λ z
  rw [g1ydMorQ_mk, g1ydMorQ_mk] at h
  exact F.faithful g g' x (g1ydPushMor_inj hd ((F.mor_src g x).trans (F.mor_src g' x).symm) h)

include hR in
/-- **`Ψ_Λ` is full**: every isomorphism `Ψ_Λ(z) → Ψ_Λ(z')` is `Ψ_Λ(g, z)` with `z' = g z`. -/
theorem g1ydFam_full (z z' : G1ydQ Λ) (ψ : GWMor (torusOmega L J₀ hsq hskew) m k d)
    (hs : ψ.1 = g1ydObjQ F hd z) (ht : ψ.2.1 = g1ydObjQ F hd z') :
    ∃ g : G, g1ydSmul Λ g z = z' ∧ g1ydMorQ F hd g z = ψ := by
  obtain ⟨x, rfl⟩ := g1ydP_surjective Λ z
  obtain ⟨y, rfl⟩ := g1ydP_surjective Λ z'
  rw [g1ydObjQ_mk] at hs ht
  obtain ⟨l, hl, f, hf⟩ := g1yd_exists_morLift hd ψ hs ht
  obtain ⟨γ, hγ⟩ := F.transl_surj y l hl
  obtain ⟨g, hg, hφ⟩ := F.full x (g1ydAdd Λ y γ) ⟨_, _, f⟩ rfl hγ.symm
  refine ⟨g, ?_, ?_⟩
  · rw [g1ydSmul_mk hR, hg, g1ydP_add]
  · rw [g1ydMorQ_mk, hφ, hf]

end Desc

/-! ## 3. The uniformizer -/

section Unif

/-- The composition of a full subcategory of stable maps on composable morphisms, for every
target. -/
lemma g1yd_fullSub_comp {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] {om : SymplecticForm E Q} {Ob : Set (StableMap om m k d)}
    (φ ψ : (gwGroupoid om m k d).morOn Ob) (h : φ.1.1 = ψ.1.2.1) :
    (((gwGroupoid om m k d).fullSub Ob).comp φ ψ).1 = GWMor.comp φ.1 ψ.1 := by
  simp only [GroupoidStr.fullSub]
  rw [dif_pos (show (gwGroupoid om m k d).src φ.1 = (gwGroupoid om m k d).tgt ψ.1 from h)]
  rfl

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : Set (W 0)} (hO : IsScRetract W C O) (o₀ : O) (hR : G1ydResp Λ G)
  (hs : ∀ g : G, (saUPolyR hO o₀).IsScSmoothMap (saUPolyR hO o₀) fun a => g • a)
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) m k d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  (hOb : ∀ x, g1ydPush hd (F.obj x) ∈ Ob)

include hOb in
lemma g1ydObjQ_mem (z : G1ydQ Λ) : g1ydObjQ F hd z ∈ Ob := by
  obtain ⟨x, rfl⟩ := g1ydP_surjective Λ z
  rw [g1ydObjQ_mk]; exact hOb x

/-- The functor `Ψ_Λ : G ⋉ (O/Γ) → 𝒞`. -/
def g1ydFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation G (G1ydQ Λ) _ (g1ydMulAction hR))
    (gwSub Ob hfin).toGroupoidStr :=
  letI := g1ydMulAction hR
  { obj z := ⟨g1ydObjQ F hd z, g1ydObjQ_mem F hd hOb z⟩
    mor p := ⟨g1ydMorQ F hd p.1 p.2, by
        change (g1ydMorQ F hd p.1 p.2).1 ∈ Ob
        rw [g1ydMorQ_src F hd hR]; exact g1ydObjQ_mem F hd hOb _, by
        change (g1ydMorQ F hd p.1 p.2).2.1 ∈ Ob
        rw [g1ydMorQ_tgt F hd hR]; exact g1ydObjQ_mem F hd hOb _⟩
    src_mor p := Subtype.ext (g1ydMorQ_src F hd hR p.1 p.2)
    tgt_mor p := Subtype.ext (g1ydMorQ_tgt F hd hR p.1 p.2)
    mor_comp := by
      rintro ⟨g, x⟩ ⟨h, y⟩ (e : x = g1ydSmul Λ h y)
      subst e
      refine Subtype.ext (((g1yd_fullSub_comp (Ob := Ob) _ _
        ((g1ydMorQ_src F hd hR _ _).trans (g1ydMorQ_tgt F hd hR _ _).symm)).trans ?_).symm)
      exact (g1ydMorQ_mul F hd hR g h y).symm
    mor_unit z := Subtype.ext (g1ydMorQ_one F hd z) }

/-- **The uniformizer `(O/Γ, G, Ψ_Λ)`** (Definition 3.9, Proposition 3.12) for the full subcategory
of stable maps into `E/Λ` on any set of objects `Ob ⊇ {π ∘ Ψ(x)}` with finite isomorphism sets. -/
def g1ydUnif : (gwSub Ob hfin).Uniformizer where
  O := G1ydQ Λ
  P := g1ydPoly Λ hO o₀
  G := G
  act := g1ydMulAction hR
  smooth_smul := g1ydMulAction_smooth hO o₀ hR hs
  functor := g1ydFunctor F hd hR hfin hOb
  injective_obj z z' h := g1ydFam_objQ_injective F hd (congrArg Subtype.val h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    obtain ⟨g, hz, hφ⟩ := g1ydFam_full F hd hR z z' φ.1 (congrArg Subtype.val hs)
      (congrArg Subtype.val ht)
    exact ⟨(g, z), rfl, hz, Subtype.ext hφ⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ he => ?_
    obtain ⟨g, z⟩ := p
    obtain ⟨g', z'⟩ := p'
    change z = z' at hs
    subst hs
    exact Prod.ext (g1ydFam_morQ_inj F hd (congrArg Subtype.val he)) rfl

theorem g1ydUnif_obj (z : (g1ydUnif F hd hO o₀ hR hs hfin hOb).O) :
    ((g1ydUnif F hd hO o₀ hR hs hfin hOb).obj z).1 = g1ydObjQ F hd z := rfl

theorem g1ydUnif_obj_mk (x : ULift.{1} O) :
    ((g1ydUnif F hd hO o₀ hR hs hfin hOb).obj (g1ydP Λ x)).1 = g1ydPush hd (F.obj x) :=
  g1ydObjQ_mk F hd x

/-- **Tangent-faithfulness at the smooth points of `O/Γ`** follows from tangent-faithfulness at
the smooth points of `O`, for actions which commute with the translations. -/
theorem g1ydUnif_faithfulAt (h : ∀ (g : G) (a : ULift.{1} O) (γ : Λ.Γ),
      g • g1ydAdd Λ a γ = g1ydAdd Λ (g • a) γ)
    (hx : ∀ (x : (saUPolyR hO o₀).SmoothLevel) (g : G),
      g • (saUPolyR hO o₀).smoothVal x = (saUPolyR hO o₀).smoothVal x →
      (∀ v ∈ (saUPolyR hO o₀).tangentFiber ((saUPolyR hO o₀).smoothIncl x 1),
        MPolyfold.tangentMap (hs g) v = v) → g = 1)
    (y : (g1ydUnif F hd hO o₀ hR hs hfin hOb).P.SmoothLevel) :
    IsTangentFaithfulAt (g1ydUnif F hd hO o₀ hR hs hfin hOb) y := by
  intro g hg hT
  have hy : (y : (g1ydPoly Λ hO o₀).smoothSet).1 ∈ (g1ydPoly Λ hO o₀).smoothSet := y.2
  obtain ⟨x, hxy⟩ := g1ydP_surjective Λ (y : (g1ydPoly Λ hO o₀).smoothSet).1
  rw [← hxy] at hy
  let x' : (saUPolyR hO o₀).SmoothLevel :=
    ⟨x, ((g1ydP_isLocalScDiffeo Λ hO o₀).mem_smoothSet_iff x).1 hy⟩
  exact g1yd_tangent_transfer hO o₀ h hs (g1ydMulAction_smooth hO o₀ hR hs)
    ((saUPolyR hO o₀).smoothIncl x' 1) ((g1ydPoly Λ hO o₀).smoothIncl y 1) hxy (hx x') g
    (isOfFinOrder_of_finite g) hg hT

end Unif

end GWMemoir
