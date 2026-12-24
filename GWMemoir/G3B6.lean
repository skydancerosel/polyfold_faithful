import GWMemoir.G3B5

/-!
# The multisection over the charts of `Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (p. 96), at the self-node
of `sphereNode`; 2021 book, Definitions 13.1.1 and 17.7.1.  Data: auxiliary data `X`
(`GWMemoir.G2G1`), the scalar data `N` (`GWMemoir.G3A0`) and `e₀ ∈ E`.

* **`g3Br`**: the family of 24 branches over the charts of `X`, for every `N` and every `e₀`.  The
  only condition on the radius of the bump function is `rad < 1/4`, which is part of `N`.
* **`g3Br_read`**: for an object with domain `C` and any isomorphism `u : C ≅ T_τ` the 24 values
  are, up to the order, the forms `u^* (g3Form N J₀ e₀ τ l)`.
* **`g3Br_eq_zero_iff`**: a value is `0` exactly when the form it represents is `0`;
  **`g3Br_read_zero`**: with `u` as above, exactly when `br τ l = 0`, for `e₀ ≠ 0`.
* **`g3Br_node_ne_zero`**: for `e₀ ≠ 0` no value is `0` over an object whose domain has a node.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

section Form

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (N : G3Num) {e₀ : E}

include hsq in
/-- **`g3Form N J₀ e₀ τ l = 0` exactly when `br τ l = 0`**, for `e₀ ≠ 0`. -/
theorem g3Form_eq_zero_iff (he : e₀ ≠ 0) (τ : G1ybSh) (l : Fin 24) :
    g3Form N J₀ e₀ τ l = 0 ↔ N.br τ l = 0 := by
  have hz : g2d_ofVal J₀ (g1yb_surf τ) (fun _ => (0 : E)) = 0 := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    rw [g2d_ofVal_apply, map_zero]
    rfl
  constructor
  · intro h
    have h1 := congrFun (g2d_ofVal_injective (J₀ := J₀) (g1yb_surf τ) (h.trans hz.symm))
      (0 : UnitAddCircle × UnitAddCircle)
    exact (g3b_mul_eq_zero_iff hsq he _).1 ((smul_eq_zero.1 h1).resolve_left (N.kap_pos τ).ne')
  · intro h
    refine Eq.trans (congrArg (g2d_ofVal J₀ (g1yb_surf τ)) (funext fun x => ?_)) hz
    rw [h, map_zero, g2d_mul_apply, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul,
      add_zero, smul_zero]

lemma g3b_pull_eq_zero_iff {X Y : NodalSurface 1} (u : X.Iso Y) (θ : Form E Y) :
    u.pullbackForm θ = 0 ↔ θ = 0 := by
  have h : u.pullbackForm (0 : Form E Y) = 0 :=
    funext fun x => ContinuousLinearMap.zero_comp _
  exact ⟨fun h1 => NodalSurface.Iso.pullbackForm_injective u (h1.trans h.symm), fun h1 => h1 ▸ h⟩

end Form

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  (N : G3Num) (e₀ : E)

local notation "CH" => g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "CF" => g2dFam L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "VF" => g3bVal L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀

/-- **On the node chart `a = 0` exactly over the objects whose domain has a node.** -/
theorem g3b_na_eq_zero_iff (z : G1ydNO L S j hD hF hδ0 hβ) :
    NA z = 0 ↔ (((CH) none).obj z).1.dom.nodes ≠ ∅ := by
  obtain ⟨f⟩ := g1yf_node_dom L hsq hskew S j hD hS hF hδ0 hδ hβ z
  have hf : Sym2.map f.φ '' _ = (((CH) none).obj z).1.dom.nodes := f.nodes
  rw [← hf]
  refine Iff.trans ?_ (not_congr (image_eq_empty (f := Sym2.map f.φ))).symm
  constructor
  · intro h
    rw [g1yf_nd_zero _ h]
    exact singleton_ne_empty _
  · intro h
    by_contra hne
    rw [g1yf_nd_ne _ hne] at h
    exact h rfl

/-- **Over an object whose domain has no node the 24 values are the forms on a torus**, read on the
domain. -/
theorem g3bVal_rd : ∀ (i : Option ι) (q : ((CH) i).O), (((CH) i).obj q).1.dom.nodes = ∅ →
    G3bRd N e₀ J₀ fun l => ((CF) i).sg q ((VF) i q l).1.down
  | none => fun z h => g3bVal_node_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ z
      fun h' => (g3b_na_eq_zero_iff L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl z).1 h' h
  | some i => fun z _ => g3bVal_tor_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ i z

/-- **For every isomorphism `u : C ≅ T_τ` of the domain with a torus the values are the forms
`u^* (g3Form N J₀ e₀ τ l)`**, up to the order. -/
theorem g3bVal_read (i : Option ι) (q : ((CH) i).O) {τ : G1ybSh}
    (u : (((CH) i).obj q).1.dom.Iso (g1yb_surf τ)) : ∃ π : Equiv.Perm (Fin 24), ∀ l,
      ((CF) i).sg q ((VF) i q l).1.down =
        ⟨(((CH) i).obj q).1.dom, u.pullbackForm (g3Form N J₀ e₀ τ (π l))⟩ := by
  have hn : (((CH) i).obj q).1.dom.nodes = ∅ := by
    have h : Sym2.map u.φ '' (((CH) i).obj q).1.dom.nodes = ∅ := u.nodes
    exact image_eq_empty.1 h
  obtain ⟨X, τ', u', h⟩ := g3bVal_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ i q hn
  obtain rfl : X = (((CH) i).obj q).1.dom :=
    (congrArg Sigma.fst (h 0)).symm.trans (g3b_sg_dom ((CF) i) q ((VF) i q 0).2)
  obtain ⟨π, hπ⟩ := g3b_form_iso N hsq e₀ (u'.symm.trans u)
  refine ⟨π, fun l => (h l).trans (congrArg (Sigma.mk _) ?_)⟩
  rw [← hπ l, NodalSurface.Iso.pullbackForm_trans, g3b_pull_symm]

variable {e₀}

/-- **A value is `0` exactly when `br` is**, over an object with `u : C ≅ T_τ`, in the order of
`g3bVal_read`. -/
theorem g3bVal_eq_zero_iff (he : e₀ ≠ 0) (i : Option ι) (q : ((CH) i).O) {τ : G1ybSh}
    (u : (((CH) i).obj q).1.dom.Iso (g1yb_surf τ)) {l l' : Fin 24}
    (h : ((CF) i).sg q ((VF) i q l).1.down =
      ⟨(((CH) i).obj q).1.dom, u.pullbackForm (g3Form N J₀ e₀ τ l')⟩) :
    (VF) i q l = 0 ↔ N.br τ l' = 0 := by
  -- the statement for one reading
  have key : ∀ (X : NodalSurface 1) (τ' : G1ybSh) (u' : X.Iso (g1yb_surf τ')) (k : Fin 24),
      ((CF) i).sg q ((VF) i q l).1.down = ⟨X, u'.pullbackForm (g3Form N J₀ e₀ τ' k)⟩ →
        (N.br τ' k = 0 ↔ N.br τ l' = 0) := by
    intro X τ' u' k h'
    obtain rfl : X = (((CH) i).obj q).1.dom := congrArg Sigma.fst (h'.symm.trans h)
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 (h'.symm.trans h)).2
    rw [← g3Form_eq_zero_iff hsq N he, ← g3Form_eq_zero_iff hsq N he,
      ← g3b_pull_eq_zero_iff u', h2, g3b_pull_eq_zero_iff]
  match i, q with
  | none, z =>
    have hn : (((CH) none).obj z).1.dom.nodes = ∅ := by
      have h : Sym2.map u.φ '' (((CH) none).obj z).1.dom.nodes = ∅ := u.nodes
      exact image_eq_empty.1 h
    have hne : NA z ≠ 0 := fun h' =>
      (g3b_na_eq_zero_iff L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl z).1 h' hn
    exact (g3bVal_node_eq_zero_iff L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N he z hne
      l).trans (key _ _ _ _
        (g3bVal_node_sg L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ z hne l))
  | some i, z =>
    exact (g3bVal_tor_eq_zero_iff L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N he i z
      l).trans (key _ _ (NodalSurface.Iso.refl _) _
        ((g3bVal_tor_sg L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ i z l).trans
          (congrArg (Sigma.mk _) (g2d_pull_refl _).symm)))

/-- **Over an object whose domain has a node no value is `0`**, for `e₀ ≠ 0`. -/
theorem g3bVal_ne_zero (he : e₀ ≠ 0) : ∀ (i : Option ι) (q : ((CH) i).O),
    (((CH) i).obj q).1.dom.nodes ≠ ∅ → ∀ l, (VF) i q l ≠ 0
  | none => fun z h l =>
      g3bVal_node_ne_zero L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N he z
        ((g3b_na_eq_zero_iff L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl z).2 h) l
  | some _ => fun _ h => absurd rfl h

end Read

/-! ## The branches for the auxiliary data -/

section Aux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (N : G3Num) (e₀ : E)

local notation "CH" => g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
local notation "CF" => g2dFam L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
local notation "CC" => g2dFamCoc L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl

/-- **The multisection over the charts of `X`**: 24 branches with the values
`\bar{br(τ, l)} · kap_τ · e₀` on `∂_s`. -/
def g3Br : G3Br (CC) 24 :=
  g3bFam L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
    X.hc0 X.hc1 X.hsl N e₀

local notation "BR" => g3Br L hsq hskew hδ0 hδ X N e₀

/-- **The values over an object with domain `C ≅ T_τ`.** -/
theorem g3Br_read (i : Option X.ι) (q : ((CH) i).O) {τ : G1ybSh}
    (u : (((CH) i).obj q).1.dom.Iso (g1yb_surf τ)) : ∃ π : Equiv.Perm (Fin 24), ∀ l,
      ((CF) i).sg q ((BR).val i q l).1.down =
        ⟨(((CH) i).obj q).1.dom, u.pullbackForm (g3Form N J₀ e₀ τ (π l))⟩ :=
  g3bVal_read L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
    X.hc0 X.hc1 X.hsl N e₀ i q u

variable {e₀}

/-- **A value is `0` exactly when the scalar of its reading is**, for `e₀ ≠ 0`. -/
theorem g3Br_eq_zero_iff (he : e₀ ≠ 0) (i : Option X.ι) (q : ((CH) i).O) {τ : G1ybSh}
    (u : (((CH) i).obj q).1.dom.Iso (g1yb_surf τ)) {l l' : Fin 24}
    (h : ((CF) i).sg q ((BR).val i q l).1.down =
      ⟨(((CH) i).obj q).1.dom, u.pullbackForm (g3Form N J₀ e₀ τ l')⟩) :
    (BR).val i q l = 0 ↔ N.br τ l' = 0 :=
  g3bVal_eq_zero_iff L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
    isCutoff_stdCutoff X.hc0 X.hc1 X.hsl N he i q u h

/-- **The values over an object with `C ≅ T_τ`, with their zeros**, for `e₀ ≠ 0`. -/
theorem g3Br_read_zero (he : e₀ ≠ 0) (i : Option X.ι) (q : ((CH) i).O) {τ : G1ybSh}
    (u : (((CH) i).obj q).1.dom.Iso (g1yb_surf τ)) : ∃ π : Equiv.Perm (Fin 24), ∀ l,
      ((CF) i).sg q ((BR).val i q l).1.down =
          ⟨(((CH) i).obj q).1.dom, u.pullbackForm (g3Form N J₀ e₀ τ (π l))⟩ ∧
        ((BR).val i q l = 0 ↔ N.br τ (π l) = 0) := by
  obtain ⟨π, hπ⟩ := g3Br_read L hsq hskew hδ0 hδ X N e₀ i q u
  exact ⟨π, fun l => ⟨hπ l, g3Br_eq_zero_iff L hsq hskew hδ0 hδ X N he i q u (hπ l)⟩⟩

/-- **No value is `0` over an object whose domain has a node**, for `e₀ ≠ 0`. -/
theorem g3Br_node_ne_zero (he : e₀ ≠ 0) (i : Option X.ι) (q : ((CH) i).O)
    (h : (((CH) i).obj q).1.dom.nodes ≠ ∅) (l : Fin 24) : (BR).val i q l ≠ 0 :=
  g3bVal_ne_zero L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
    isCutoff_stdCutoff X.hc0 X.hc1 X.hsl N he i q h l

variable (e₀)

/-- **Over the shape `τ` in a torus chart**, in the order of `N`: the `l`-th value is
`g3Form N J₀ e₀ τ l` on `T_τ`. -/
theorem g3Br_tor_sg (i : X.ι) (z : (g1ye_torFam L X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff
    X.hc0 X.hc1).OD (X.D i)) (l : Fin 24) :
    ((CF) (some i)).sg z ((BR).val (some i) z l).1.down =
      ⟨g1yb_surf ((g1ye_torFam L X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff X.hc0 X.hc1).sh z.1),
        g3Form N J₀ e₀ ((g1ye_torFam L X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff
          X.hc0 X.hc1).sh z.1) l⟩ :=
  g3bVal_tor_sg L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
    isCutoff_stdCutoff X.hc0 X.hc1 X.hsl N e₀ i z l

end Aux

end GWMemoir
