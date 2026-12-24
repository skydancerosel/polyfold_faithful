import GWMemoir.G3E2
import GWMemoir.G3A0
import GWMemoir.G2G2

/-!
# The sheet of the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 and Theorem 1.12, for
`g = 1`, `m = 1`, `A = 0` and the target `E / Λ`.

On the model `g2fMX hH` of the family of charts of the space of null-homotopic stable maps of
genus `1` and for a shape `τ`:

* `g3eObj hH x`: the object of the groupoidal category given by a point of the model;
  `g3e_card_isotropy`, `g3e_orbit_iff`: isotropy groups and classes are those of the category.
* `g3eRet hH`: the value at the marked point as a map from the model to `E / Λ`.
* **`g3e_exists_chart`**: there are a chart `i` of the model and a flat map `s₀ : E / Λ → O_i` such
  that the object of `s₀(x)` is the constant map `x` on a surface isomorphic to `T_τ`.
* **`g3eSheet`**: the map `E / Λ → X` into the objects of the model so given; **`g3eSheet_sec`**:
  it is a section with isotropy groups of order `2` if the stabilizer of `τ` is `{±1}`.
* `g3e_mem_sheet_iff`: the points of the model with constant map and domain isomorphic to `T_τ` are
  those isomorphic to a point of the sheet.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.PolyfoldClass
  Polyfold.StrongPolyfoldBundle Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Isotropy and classes in the model -/

section Fam

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T)

local notation "MM" => g2fMX hH

/-- The object of the category given by a point of the model. -/
def g3eObj (x : (MM).Obj) : C.Obj := (Φ x.1.down.1).obj x.2

/-- The functor from the model to the category. -/
def g3eFun : GroupoidFunctor (MM).X.toGroupoidStr C.toGroupoidStr :=
  (g2cS hH.base).modelFunctor
    ((ofProposition_3_39 (g2cBdlF hH) (g2c_339 hH)).modelBase (g2cBdlC hH).Ψ)

theorem g3eFun_obj (x : (MM).Obj) : (g3eFun hH).obj x = g3eObj hH x := rfl

theorem g3e_mor_ext {φ ψ : (MM).Mor} (hs : (MM).X.src φ = (MM).X.src ψ)
    (ht : (MM).X.tgt φ = (MM).X.tgt ψ) (h : (g3eFun hH).mor φ = (g3eFun hH).mor ψ) : φ = ψ :=
  ((g2cS hH.base).modelMorEquiv
    ((ofProposition_3_39 (g2cBdlF hH) (g2c_339 hH)).modelBase (g2cBdlC hH).Ψ)).injective
    (GroupoidStr.TransitionSet.ext hs h ht)

theorem g3e_mor_lift (x x' : (MM).Obj) (ψ : C.Mor) (hs : C.toGroupoidStr.src ψ = g3eObj hH x)
    (ht : C.toGroupoidStr.tgt ψ = g3eObj hH x') :
    ∃ φ : (MM).Mor, (MM).X.src φ = x ∧ (MM).X.tgt φ = x' ∧ (g3eFun hH).mor φ = ψ :=
  ⟨⟨(x.1, x'.1), ⟨x.2, ψ, x'.2, hs, ht⟩⟩, rfl, rfl, rfl⟩

/-- **The isotropy group of a point of the model** has the order of the automorphism group of its
object. -/
theorem g3e_card_isotropy (x : (MM).Obj) :
    Nat.card ((MM).X.Isotropy x) = Nat.card (C.toGroupoidStr.Isotropy (g3eObj hH x)) := by
  let f : (MM).X.Isotropy x → C.toGroupoidStr.Isotropy (g3eObj hH x) := fun g =>
    ⟨(g3eFun hH).mor g.val, by rw [(g3eFun hH).src_mor, g.src_val]; rfl,
      by rw [(g3eFun hH).tgt_mor, g.tgt_val]; rfl⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun g h e => ?_, fun k => ?_⟩)
  · exact GroupoidStr.Isotropy.ext (g3e_mor_ext hH (g.src_val.trans h.src_val.symm)
      (g.tgt_val.trans h.tgt_val.symm) (congrArg GroupoidStr.Isotropy.val e))
  · obtain ⟨φ, h1, h2, h3⟩ := g3e_mor_lift hH x x k.val k.src_val k.tgt_val
    exact ⟨⟨φ, h1, h2⟩, GroupoidStr.Isotropy.ext h3⟩

/-- **Two points of the model are isomorphic exactly when their objects are.** -/
theorem g3e_orbit_iff (x y : (MM).Obj) : (MM).X.π x = (MM).X.π y ↔
    C.toGroupoidStr.π (g3eObj hH x) = C.toGroupoidStr.π (g3eObj hH y) := by
  rw [GroupoidStr.π_eq_π_iff, GroupoidStr.π_eq_π_iff]
  constructor
  · rintro ⟨φ, h1, h2⟩
    exact ⟨(g3eFun hH).mor φ, by rw [(g3eFun hH).src_mor, h1]; rfl,
      by rw [(g3eFun hH).tgt_mor, h2]; rfl⟩
  · rintro ⟨ψ, h1, h2⟩
    obtain ⟨φ, h3, h4, -⟩ := g3e_mor_lift hH x y ψ h1 h2
    exact ⟨φ, h3, h4⟩

end Fam

/-! ## 2. The constant maps in the charts -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) [Fact L.Cocompact]

local notation "CH" => g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
  X.hc0 X.hc1 X.hsl
local notation "TF" => g1ye_torFam L X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff X.hc0 X.hc1
local notation "HH" => G2gAux.data L hsq hskew hδ0 hδ X
local notation "MM" => g2fMX (G2gAux.data L hsq hskew hδ0 hδ X)
local notation "NPt" => g2eNodePt L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff
local notation "TPt" => g2eTorPt L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff X.hc1

/-- **The constant maps `x ∈ E / Λ` on the surface `S_a`** form a flat map into the node chart. -/
theorem g3e_node_flat (a : {a : ℂ // ‖a‖ < gwIsoKP_a1 X.A X.hF}) :
    G3eFlat (g1ydNPoly L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff)
      fun x => NPt (a, torusLift L x) := by
  refine g3e_quot_flat (g1yd_node_add X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff)
    (gwIsoLS_isScRetract_core X.S X.j isCutoff_stdCutoff X.hF X.hD hδ0)
    (gwIsoLF_o0 X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff) (p := a.1)
    (fun e => ⟨a.2, g1yd_proj_cst X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff a.2 e⟩) fun e => ?_
  refine (g1ydNP_eq_iff L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff _ _).2
    ⟨rfl, e - torusLift L (torusPi L e), ?_, ?_⟩
  · have h := torus_lift_sub_mem L e
    have h' := neg_mem h
    rwa [neg_sub] at h'
  · change g1yd_cst X.hD e = g1yd_cst X.hD (torusLift L (torusPi L e)) + _
    rw [← map_add, add_sub_cancel]

/-- **The constant maps `x ∈ E / Λ` on `T_τ`** form a flat map into the torus chart. -/
theorem g3e_tor_flat (τ : G1ybSh) :
    G3eFlat (g1ydTPoly L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff X.hc1)
      fun x => TPt (τ, torusLift L x) := by
  refine g3e_quot_flat (g1yd_tor_add X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff X.hc1)
    (g1ya_tor_isScRetract X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff X.hc1)
    (g1ya_tor_o0 X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff X.hc1) (p := τ.1)
    (fun e => (g1ya_tor_mem_iff X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff X.hc1 _ _).2
      ⟨τ.2, g1yd_proj_cst X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff X.hc1 e⟩) fun e => ?_
  refine (g1ydTP_eq_iff L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff X.hc1 _ _).2
    ⟨rfl, e - torusLift L (torusPi L e), ?_, ?_⟩
  · have h := torus_lift_sub_mem L e
    have h' := neg_mem h
    rwa [neg_sub] at h'
  · change g1yd_cst X.hD e = g1yd_cst X.hD (torusLift L (torusPi L e)) + _
    rw [← map_add, add_sub_cancel]

/-- **The constant maps with domain `T_τ` in a chart of the family.** -/
theorem g3e_exists_chart' (τ : G1ybSh) : ∃ (i : Option X.ι) (s₀ : TorusQ L → ((CH) i).O),
    G3eFlat ((CH) i).P s₀ ∧ ∀ x, (((CH) i).obj (s₀ x)).1.u = (fun _ => x) ∧
      Nonempty ((g1yb_surf τ).Iso (((CH) i).obj (s₀ x)).1.dom) := by
  rcases X.hcov τ with ⟨i, τ', hτ', ⟨g⟩⟩ | ⟨a, ha0, h, ha, ⟨g⟩⟩
  · have hsh : ∀ e : E, (TF).sh (TPt (τ', e)) = τ' := fun e =>
      g2eTorPt_sh L X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff X.hc0 X.hc1 _
    have hmem : ∀ e : E, TPt (τ', e) ∈ (TF).OD (X.D i) := fun e => by
      change (TF).sh _ ∈ X.D i
      rw [hsh]; exact X.hD'D i (subset_closure hτ')
    have hf := g3e_tor_flat L hδ0 X τ'
    have : Nonempty ((TF).OD (X.D i)) := ⟨⟨_, hmem 0⟩⟩
    refine ⟨some i, fun x => ⟨TPt (τ', torusLift L x), hmem _⟩,
      G3eFlat.of_comp (hf.1.subtype_mk _)
        (MPolyfold.isLocalScDiffeo_subtypeVal (P := (TF).P) ((TF).isOpen_OD (X.hsl i))) hf,
      fun x => ⟨?_, ?_⟩⟩
    · refine (g2eTorPt_const L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff X.hc0 X.hc1
        (τ', torusLift L x)).trans ?_
      exact funext fun _ => torus_pi_lift L x
    · have g' : Nonempty ((g1yb_surf τ).Iso (g1yb_surf ((TF).sh (TPt (τ', torusLift L x))))) := by
        rw [hsh]; exact ⟨g⟩
      exact g'
  · have hf := g3e_node_flat L hδ0 X ⟨a, ha.trans X.hrr⟩
    refine ⟨none, fun x => NPt (⟨a, ha.trans X.hrr⟩, torusLift L x), hf, fun x => ⟨?_, ?_⟩⟩
    · refine (g2eNodePt_const L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
        (⟨a, ha.trans X.hrr⟩, torusLift L x)).trans ?_
      exact funext fun _ => torus_pi_lift L x
    · obtain ⟨f⟩ := g1yf_node_dom L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
        (NPt (⟨a, ha.trans X.hrr⟩, torusLift L x))
      have ea := g2eNodePt_a L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff
        (⟨a, ha.trans X.hrr⟩, torusLift L x)
      have gen : ∀ {Y : NodalSurface 1} (b : ℂ) (hb : ‖b‖ < 1 / 2) (_ : b = a)
          (_ : (g1yf_nd b hb).Iso Y), Nonempty ((g1yb_surf τ).Iso Y) := by
        rintro Y b hb rfl f
        rw [g1yf_nd_ne _ ha0] at f
        exact ⟨g.trans f⟩
      exact gen _ _ ea f

/-- **The constant maps with domain `T_τ` in a chart of the model.** -/
theorem g3e_exists_chart (τ : G1ybSh) : ∃ (i : G2cIx (CH)) (s₀ : TorusQ L → ((CH) i.1).O),
    G3eFlat ((CH) i.1).P s₀ ∧ ∀ x, (((CH) i.1).obj (s₀ x)).1.u = (fun _ => x) ∧
      Nonempty ((g1yb_surf τ).Iso (((CH) i.1).obj (s₀ x)).1.dom) := by
  obtain ⟨i, h⟩ := g3e_exists_chart' L hsq hskew hδ0 hδ X τ
  obtain ⟨i', e⟩ := g2cIx_exists (Φ := CH) i
  exact ⟨i', by rw [e]; exact h⟩

/-! ## 3. The sheet -/

/-- **The value at the marked point** on the points of the model. -/
def g3eRet (x : (MM).Obj) : TorusQ L := g2eVal (g3eObj HH x).1

theorem g3eRet_smooth : (MM).X.PObj.IsScSmoothMap (g1wTP L) (g3eRet L hsq hskew hδ0 hδ X) := by
  have h1 : (MM).X.PObj.IsScSmoothMap (g2eTPoly L) fun x => g2eEvObj (g3eObj HH x) :=
    (MPolyfold.isScSmoothMap_sigma_iff
      (P := fun i : ULift.{1} (G2cIx (CH)) => ((CH) i.down.1).P)).2 fun i =>
        g1yfCharts_ev L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff X.hc0 X.hc1
          X.hsl i.down.1
  have h2 : (g2eTPoly L).IsScSmoothMap (g1wTP L) (ULift.down : ULift.{1} (TorusQ L) → TorusQ L) :=
    p1ev_isScSmoothMap_of_contMDiff Homeomorph.ulift (Homeomorph.refl _) contMDiff_id
  exact h2.comp h1

theorem g3eRet_inv (φ : (MM).Mor) : g3eRet L hsq hskew hδ0 hδ X ((MM).X.src φ) =
    g3eRet L hsq hskew hδ0 hδ X ((MM).X.tgt φ) := by
  have h := g2eEvObj_mor ((g3eFun HH).mor φ)
  have h1 := (g3eFun HH).src_mor φ
  have h2 := (g3eFun HH).tgt_mor φ
  rw [h1, h2] at h
  exact congrArg ULift.down h

/-- **The sheet of the constant maps with domain `T_τ`**, as a map from `E / Λ` to the points of
the model. -/
def g3eSheet (τ : G1ybSh) (x : TorusQ L) : (MM).Obj :=
  ⟨ULift.up (g3e_exists_chart L hsq hskew hδ0 hδ X τ).choose,
    (g3e_exists_chart L hsq hskew hδ0 hδ X τ).choose_spec.choose x⟩

/-- **The object of the point `x` of the sheet is the constant map `x`.** -/
theorem g3eSheet_u (τ : G1ybSh) (x : TorusQ L) :
    (g3eObj HH (g3eSheet L hsq hskew hδ0 hδ X τ x)).1.u = fun _ => x :=
  ((g3e_exists_chart L hsq hskew hδ0 hδ X τ).choose_spec.choose_spec.2 x).1

/-- Its domain is isomorphic to `T_τ`. -/
theorem g3eSheet_dom (τ : G1ybSh) (x : TorusQ L) : Nonempty ((g1yb_surf τ).Iso
    (g3eObj HH (g3eSheet L hsq hskew hδ0 hδ X τ x)).1.dom) :=
  ((g3e_exists_chart L hsq hskew hδ0 hδ X τ).choose_spec.choose_spec.2 x).2

theorem g3eSheet_flat (τ : G1ybSh) :
    G3eFlat (MM).X.PObj (g3eSheet L hsq hskew hδ0 hδ X τ) :=
  (g3e_exists_chart L hsq hskew hδ0 hδ X τ).choose_spec.choose_spec.1.comp
    (MPolyfold.isLocalScDiffeo_sigmaMk
      (P := fun i : ULift.{1} (G2cIx (CH)) => ((CH) i.down.1).P)
      (ULift.up (g3e_exists_chart L hsq hskew hδ0 hδ X τ).choose))

/-- **The points of the model isomorphic to a point of the sheet** are those with constant map and
domain isomorphic to `T_τ`. -/
theorem g3e_mem_sheet_iff (τ : G1ybSh) (y : (MM).Obj) :
    (∃ x, (MM).X.π (g3eSheet L hsq hskew hδ0 hδ X τ x) = (MM).X.π y) ↔
      (∃ x, (g3eObj HH y).1.u = fun _ => x) ∧
        Nonempty ((g1yb_surf τ).Iso (g3eObj HH y).1.dom) := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨f⟩ := (g1yf_orbit_iff _ _ _).1 ((g3e_orbit_iff HH _ _).1 h)
    obtain ⟨g⟩ := g3eSheet_dom L hsq hskew hδ0 hδ X τ x
    refine ⟨⟨x, funext fun z => ?_⟩, ⟨g.trans f.φ⟩⟩
    obtain ⟨z', rfl⟩ := f.φ.φ.toEquiv.surjective z
    exact (f.comm z').trans (congrFun (g3eSheet_u L hsq hskew hδ0 hδ X τ x) z')
  · rintro ⟨⟨x, hx⟩, ⟨g⟩⟩
    obtain ⟨f⟩ := g3eSheet_dom L hsq hskew hδ0 hδ X τ x
    exact ⟨x, (g3e_orbit_iff HH _ _).2 ((g1yf_orbit_iff _ _ _).2
      (g2e_iso_of_const (g3eSheet_u L hsq hskew hδ0 hδ X τ x) hx (f.symm.trans g)))⟩

/-- The stabilizer of `τ` has two elements if it consists of `±1`. -/
theorem g3e_card_aut {τ : G1ybSh} (h : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    A • τ = τ → A = 1 ∨ A = -1) : Nat.card ((g1yb_surf τ).Iso (g1yb_surf τ)) = 2 := by
  rw [← Nat.card_congr (g1yb_autEquiv τ), Nat.card_eq_two_iff]
  have hne : (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ≠ -1 := fun e => by
    have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 0) e
    norm_num at this
  refine ⟨1, ⟨-1, g1yb_neg_one_mem_stab τ⟩, fun e => hne (congrArg Subtype.val e),
    eq_univ_of_forall fun A => ?_⟩
  rcases h A.1 (MulAction.mem_stabilizer_iff.1 A.2) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- **The sheet is a section with isotropy groups of order `2`** if the stabilizer of `τ` is
`{±1}`. -/
theorem g3eSheet_sec {τ : G1ybSh} (h : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    A • τ = τ → A = 1 ∨ A = -1) :
    G3eSec (MM).X L 2 (g3eSheet L hsq hskew hδ0 hδ X τ) (g3eRet L hsq hskew hδ0 hδ X) where
  smooth := (g3eSheet_flat L hsq hskew hδ0 hδ X τ).smooth
  ret := g3eRet_smooth L hsq hskew hδ0 hδ X
  left x := by
    change (g3eObj HH (g3eSheet L hsq hskew hδ0 hδ X τ x)).1.u _ = x
    rw [g3eSheet_u]
  inv := g3eRet_inv L hsq hskew hδ0 hδ X
  card x := by
    obtain ⟨f⟩ := g3eSheet_dom L hsq hskew hδ0 hδ X τ x
    rw [g3e_card_isotropy]
    refine (g1yf_card_of_const _ _ f fun y z => ?_).trans (g3e_card_aut h)
    rw [g3eSheet_u]
  flat e₀ := by
    obtain ⟨φ, hφ, A, c₀, l, ρ, hρ, hl, -, -, hA⟩ :=
      (g3eSheet_flat L hsq hskew hδ0 hδ X τ).2 e₀
    exact ⟨φ, hφ, A, c₀, l, ρ, hρ, hl, hA⟩

end Chart

end GWMemoir
