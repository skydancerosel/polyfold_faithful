import GWMemoir.G1YD2
import GWMemoir.G1YD5
import GWMemoir.GwIsoLenFaith

/-!
# The uniformizer at the self-node for the target `E/Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, Proposition
3.12, at the nodal sphere with one self-node, for maps into `Q = E/Λ`, group `ℤ/2`.

* `g1ydN_Psi_add`, `g1ydN_mor_add`: `Ψ(a, v + c) = Ψ(a, v) + c` for constants `c ∈ E`, on objects
  and on the morphisms `Ψ(g, (a, v))` of `gwIsoLF_unif`.
* **`g1ydNFam`**: the maps `Ψ(a, v) = ⊕_a η_v` as a family with translations (`G1ydFam`).
* **`g1ydNObj`**: the stable maps `π ∘ η_v` on the nodal sphere (`a = 0`) and `π ∘ (⊕_a η_v)` on
  `S_a` (`a ≠ 0`), of class `(3, δ₀)`, for the points `(a, [v])` of `g1ydNPoly`; `g1ydNObj_null`,
  `g1ydNObj_area`: they are null-homotopic, of area `0`.
* **`g1ydN_unif`**: the uniformizer `({(a, [v])}, ℤ/2, Ψ_Λ)` for the full subcategory on every
  set of objects containing the `g1ydNObj`; `g1ydN_full`: the isomorphisms between two objects of
  the chart over `a`, `a'` are given by `ℤ/2`, and `a = a'`.
* **`g1ydN_isTangentFaithfulAt`**: for `E ≠ 0`, no `g ≠ 1` in the isotropy group of a smooth point
  has `Tg = id`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "OM" => flatOmega L hsq hskew
local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "ON" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "ΛN" => g1ydNLat L S j hD hF hδ0 hβ
local notation "PF" => gwIsoLF_Psi OM S j hD hS hF hδ0 hδ hβ
local notation "MG" => gwIsoLF_morG OM S j hD hS hF hδ0 hδ hβ

/-! ## 1. Translations -/

/-- The point `(a, v + c)` of the core. -/
def g1ydNShift (q : KK) (c : E) : KK :=
  ⟨(q.1.1, q.1.2 + g1yd_cst hD c), g1yd_node_add S j hD hF hδ0 hβ _ _ c q.2⟩

lemma g1ydN_objU_add (v : SE 0) (c : E) :
    gwIsoU_obj OM hD hS hF hδ0 hδ (v + g1yd_cst hD c) =
      g1ydTr (gwIsoU_obj OM hD hS hF hδ0 hδ v) c :=
  t4g_stableMap_eq rfl (heq_of_eq (g1yd_eta_add_cst hD v c))

lemma g1ydN_objG_add {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (v : SE 0) (c : E) :
    gwIsoG_obj OM hD hS hβ ha0 ha (v + g1yd_cst hD c) =
      g1ydTr (gwIsoG_obj OM hD hS hβ ha0 ha v) c :=
  t4g_stableMap_eq rfl (heq_of_eq (funext fun y => g1yd_u_add_cst hD β a v c y))

/-- **`Ψ(a, v + c) = Ψ(a, v) + c`** for constants `c ∈ E`. -/
theorem g1ydN_Psi_add (q : KK) (c : E) :
    PF (g1ydNShift S j hD hF hδ0 hβ q c) = g1ydTr (PF q) c := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoLF_Psi_zero OM S j hD hS hF hδ0 hδ hβ h,
      gwIsoLF_Psi_zero OM S j hD hS hF hδ0 hδ hβ (q := g1ydNShift S j hD hF hδ0 hβ q c) h]
    exact g1ydN_objU_add L hsq hskew hD hS hF hδ0 hδ q.1.2 c
  · rw [gwIsoLF_Psi_ne OM S j hD hS hF hδ0 hδ hβ h,
      gwIsoLF_Psi_ne OM S j hD hS hF hδ0 hδ hβ (q := g1ydNShift S j hD hF hδ0 hβ q c) h]
    exact g1ydN_objG_add L hsq hskew hD hS hβ h _ q.1.2 c

/-- **`Ψ(g, (a, v + c)) = Ψ(g, (a, v)) + c`** for constants `c ∈ E`. -/
theorem g1ydN_mor_add (g : Multiplicative (ZMod 2)) (q : KK) (c : E) :
    MG g (g1ydNShift S j hD hF hδ0 hβ q c) = g1ydTrMor c (MG g q) := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoLF_morG_zero OM S j hD hS hF hδ0 hδ hβ g h,
      gwIsoLF_morG_zero OM S j hD hS hF hδ0 hδ hβ g (q := g1ydNShift S j hD hF hδ0 hβ q c) h]
    refine g1yd_mor_eq _ _ (g1ydN_objU_add L hsq hskew hD hS hF hδ0 hδ q.1.2 c) ?_ HEq.rfl
    refine Eq.trans ?_ (g1ydN_objU_add L hsq hskew hD hS hF hδ0 hδ _ c)
    exact congrArg (gwIsoU_obj OM hD hS hF hδ0 hδ) (g1yd_actG_add_cst S hD g q.1.2 c)
  · rw [gwIsoLF_morG_ne OM S j hD hS hF hδ0 hδ hβ g h,
      gwIsoLF_morG_ne OM S j hD hS hF hδ0 hδ hβ g (q := g1ydNShift S j hD hF hδ0 hβ q c) h]
    refine g1yd_mor_eq _ _ (g1ydN_objG_add L hsq hskew hD hS hβ h _ q.1.2 c) ?_ HEq.rfl
    refine Eq.trans ?_ (g1ydN_objG_add L hsq hskew hD hS hβ h _ _ c)
    exact congrArg (gwIsoG_obj OM hD hS hβ h _) (g1yd_actG_add_cst S hD g q.1.2 c)

lemma g1ydN_add_down (x : ON) (γ : (ΛN).Γ) {l : E} (hγ : γ.1 = ((0 : ℂ), g1yd_cst hD l)) :
    (g1ydAdd ΛN x γ).down = g1ydNShift S j hD hF hδ0 hβ x.down l := by
  refine Subtype.ext ?_
  change x.down.1 + γ.1 = (x.down.1.1, x.down.1.2 + g1yd_cst hD l)
  rw [hγ]
  exact Prod.ext (add_zero _) rfl

/-! ## 2. The family -/

/-- **The maps `Ψ(a, v)` of the node chart as a family with translations.** -/
def g1ydNFam : letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
    G1ydFam L hsq hskew 1 3 (δ 0) ΛN GwIsoUG :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  { obj := fun x => PF x.down
    mor := fun g x => MG g.down x.down
    mor_src := fun g x => gwIsoLF_morG_src OM S j hD hS hF hδ0 hδ hβ g.down x.down
    mor_tgt := fun g x => gwIsoLF_morG_tgt OM S j hD hS hF hδ0 hδ hβ g.down x.down
    mor_mul := fun g h x => gwIsoLF_morG_mul OM S j hD hS hF hδ0 hδ hβ g.down h.down x.down
    mor_one := fun x => gwIsoLF_morG_one OM S j hD hS hF hδ0 hδ hβ x.down
    injective := fun x x' h => ULift.ext _ _ (gwIsoLF_Psi_injective OM S j hD hS hF hδ0 hδ hβ h)
    faithful := fun g g' x h => ULift.ext _ _ (gwIsoLF_morG_inj OM S j hD hS hF hδ0 hδ hβ h)
    full := fun x x' φ hs ht => by
      obtain ⟨α, α', f⟩ := φ
      obtain ⟨g, hx, hf⟩ := gwIsoLF_full_aux OM S j hD hS hF hδ0 hδ hβ x.down x'.down f hs ht
      exact ⟨ULift.up g, ULift.ext _ _ hx, hf⟩
    transl := fun x γ => by
      obtain ⟨l, hl, hγ⟩ := g1ydCst_exists L hD (g1yd_node_add S j hD hF hδ0 hβ) γ
      have e := g1ydN_add_down L S j hD hF hδ0 hβ x γ hγ
      refine ⟨l, hl, ?_, fun g => ?_⟩
      · rw [e]; exact g1ydN_Psi_add L hsq hskew S j hD hS hF hδ0 hδ hβ x.down l
      · rw [e]; exact g1ydN_mor_add L hsq hskew S j hD hS hF hδ0 hδ hβ g.down x.down l
    transl_surj := fun x l hl => by
      obtain ⟨γ, hγ⟩ := (g1ydP_eq_iff_exists ΛN x
        (ULift.up (g1ydNShift S j hD hF hδ0 hβ x.down l))).1
        ((g1ydNP_eq_iff L S j hD hF hδ0 hβ _ _).2 ⟨rfl, l, hl, rfl⟩)
      refine ⟨γ, ?_⟩
      rw [← hγ]
      exact g1ydN_Psi_add L hsq hskew S j hD hS hF hδ0 hδ hβ x.down l }

/-! ## 3. The objects -/

/-- **The stable map `π ∘ (⊕_a η_v)`** of the point `(a, [v])`: on the nodal sphere for `a = 0`, on
`S_a` for `a ≠ 0`. -/
def g1ydNObj (z : G1ydNO L S j hD hF hδ0 hβ) : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0) :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydObjQ (g1ydNFam L hsq hskew S j hD hS hF hδ0 hδ hβ) hδ0.le z

theorem g1ydNObj_mk (x : ON) :
    g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ (g1ydNP L S j hD hF hδ0 hβ x) =
      g1ydPush hδ0.le (PF x.down) :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydObjQ_mk (g1ydNFam L hsq hskew S j hD hS hF hδ0 hδ hβ) hδ0.le x

/-- **Over `a = 0`**: `π ∘ η_v` on the nodal sphere. -/
theorem g1ydNObj_zero (x : ON) (h : x.down.1.1 = 0) :
    g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ (g1ydNP L S j hD hF hδ0 hβ x) =
      g1ydPush hδ0.le (gwIsoU_obj OM hD hS hF hδ0 hδ x.down.1.2) := by
  rw [g1ydNObj_mk, gwIsoLF_Psi_zero OM S j hD hS hF hδ0 hδ hβ h]

/-- **Over `a ≠ 0`**: `π ∘ (⊕_a η_v)` on `S_a`. -/
theorem g1ydNObj_ne (x : ON) (h : x.down.1.1 ≠ 0) :
    g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ (g1ydNP L S j hD hF hδ0 hβ x) =
      g1ydPush hδ0.le (gwIsoG_obj OM hD hS hβ h
        (gwIsoLG_core_lt S j hD hF hδ0 hβ x.down.2) x.down.1.2) := by
  rw [g1ydNObj_mk, gwIsoLF_Psi_ne OM S j hD hS hF hδ0 hδ hβ h]

/-- The objects of the chart are null-homotopic. -/
theorem g1ydNObj_null (z : G1ydNO L S j hD hF hδ0 hβ) :
    G1ydNull L (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z).dom
      (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z).u :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydObjQ_null (g1ydNFam L hsq hskew S j hD hS hF hδ0 hδ hβ) hδ0.le z

/-- **The area of the objects of the chart vanishes** on every component. -/
theorem g1ydNObj_area (z : G1ydNO L S j hD hF hδ0 hβ) :
    ∀ x, (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z).dom.area (torusOmega L J₀ hsq hskew)
      (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z).u x = 0 := by
  obtain ⟨q, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  by_cases h : q.down.1.1 = 0
  · rw [g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 hδ hβ q h]
    intro x
    refine (g1yd_area_push hδ0.le x).trans ?_
    exact gwIsoU_area A OM hS hF (continuous_of_isContSection (fun _ => rfl)
      (gwIsoU_eta_spec hD q.down.1.2).1) (gwIsoU_eta_spec hD q.down.1.2).2.2 hδ0 hδ.le x
  · rw [g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 hδ hβ q h]
    intro x
    exact (g1yd_area_push hδ0.le x).trans
      (gwIsoG_area h _ OM hβ (gwIsoG_sec_eta hD hS q.down.1.2) x)

/-- **The objects of the chart are injective in `(a, [v])`.** -/
theorem g1ydNObj_injective : Injective (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ) :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydFam_objQ_injective (g1ydNFam L hsq hskew S j hD hS hF hδ0 hδ hβ) hδ0.le

/-- The isomorphism sets between two objects of the chart are finite. -/
theorem g1ydNObj_iso_finite (z z' : G1ydNO L S j hD hF hδ0 hβ) :
    Finite ((g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z).Iso
      (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z')) := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  obtain ⟨y, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z'
  rw [g1ydNObj_mk, g1ydNObj_mk]
  exact g1yd_iso_finite _ (gwIsoLF_finite_dom OM S j hD hS hF hδ0 hδ hβ x.down y.down)

/-- **The morphism `Ψ_Λ(g, (a, [v]))`**: the class of `Ψ(g, (a, v))`. -/
def g1ydNMor (g : GwIsoUG) (z : G1ydNO L S j hD hF hδ0 hβ) :
    GWMor (torusOmega L J₀ hsq hskew) 1 3 (δ 0) :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydMorQ (g1ydNFam L hsq hskew S j hD hS hF hδ0 hδ hβ) hδ0.le g z

theorem g1ydNMor_mk (g : GwIsoUG) (x : ON) :
    g1ydNMor L hsq hskew S j hD hS hF hδ0 hδ hβ g (g1ydNP L S j hD hF hδ0 hβ x) =
      g1ydPushMor hδ0.le (MG g.down x.down) :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydMorQ_mk (g1ydNFam L hsq hskew S j hD hS hF hδ0 hδ hβ) hδ0.le g x

/-- **Every isomorphism between objects of the chart is given by `ℤ/2`**: for
`Ψ_Λ(z) → Ψ_Λ(z')` there is `g ∈ ℤ/2` with `z' = g z` whose morphism `Ψ_Λ(g, z)` is the given one;
in particular the gluing parameters agree. -/
theorem g1ydN_full (z z' : G1ydNO L S j hD hF hδ0 hβ)
    (f : (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z).Iso
      (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z')) :
    letI := g1ydNAct L S j hD hF hδ0 hβ
    ∃ g : GwIsoUG, g • z = z' ∧ g1ydNa L S j hD hF hδ0 hβ z = g1ydNa L S j hD hF hδ0 hβ z' ∧
      g1ydNMor L hsq hskew S j hD hS hF hδ0 hδ hβ g z = ⟨_, _, f⟩ := by
  let := gwIsoLF_mulAction S j hD hF hδ0 hβ
  let := g1ydNAct L S j hD hF hδ0 hβ
  obtain ⟨g, hg, hf⟩ := g1ydFam_full (g1ydNFam L hsq hskew S j hD hS hF hδ0 hδ hβ) hδ0.le
    (g1ydN_resp L S j hD hF hδ0 hβ) z z' ⟨_, _, f⟩ rfl rfl
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  refine ⟨g, hg, ?_, hf⟩
  have h1 := g1ydNAct_mk L S j hD hF hδ0 hβ g x
  rw [← hg]
  exact (g1ydNa_mk L S j hD hF hδ0 hβ x).trans
    ((congrArg (g1ydNa L S j hD hF hδ0 hβ) h1).trans (g1ydNa_mk L S j hD hF hδ0 hβ _)).symm

/-! ## 4. The uniformizer -/

section Unif

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  (hOb : range (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ) ⊆ Ob)

/-- **The uniformizer at the self-node for the target `E/Λ`**: `O = {(a, [v]) : |a| < a₁, v ∈ K_a}`,
`G = ℤ/2`, `Ψ_Λ(a, [v]) = π ∘ (⊕_a η_v)`, for the full subcategory on every set of objects `Ob`
which contains these maps and has finite isomorphism sets. -/
def g1ydN_unif : (gwSub Ob hfin).Uniformizer :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydUnif (g1ydNFam L hsq hskew S j hD hS hF hδ0 hδ hβ) hδ0.le
    (gwIsoLS_isScRetract_core S j hβ hF hD hδ0) (gwIsoLF_o0 S j hD hF hδ0 hβ)
    (g1ydN_resp L S j hD hF hδ0 hβ) (gwIsoLF_smooth_smul S j hD hF hδ0 hβ) hfin
    fun x => hOb ⟨g1ydNP L S j hD hF hδ0 hβ x, g1ydNObj_mk L hsq hskew S j hD hS hF hδ0 hδ hβ x⟩

theorem g1ydN_unif_obj (z : G1ydNO L S j hD hF hδ0 hβ) :
    ((g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb).obj z).1 =
      g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z := rfl

theorem g1ydN_unif_P : (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb).P =
    g1ydNPoly L S j hD hF hδ0 hβ := rfl

theorem g1ydN_unif_smul (g : GwIsoUG) (z : G1ydNO L S j hD hF hδ0 hβ) :
    (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb).act.smul g z =
      (g1ydNAct L S j hD hF hδ0 hβ).smul g z := rfl

/-- **Tangent-faithfulness at the self-node** for `E ≠ 0`: `g [x] = [x]` and `Tg = id` on
`T_{[x]} O` give `g = 1`, at every smooth point. -/
theorem g1ydN_isTangentFaithfulAt [Nontrivial E]
    (y : (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb).P.SmoothLevel) :
    IsTangentFaithfulAt (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb) y :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydUnif_faithfulAt _ _ _ _ _ _ _ _ (g1ydN_act_add L S j hD hF hδ0 hβ)
    (fun x g hg hT => gwIsoLF_isTangentFaithfulAt OM S j hD hS hF hδ0 hδ hβ x g hg hT) y

end Unif

end Node

end GWMemoir
