import GWMemoir.G1YD6
import GWMemoir.G1YD7
import GWMemoir.GwIsoIsoCore
import GWMemoir.G1YC4
import GWMemoir.P1Hc2

/-!
# The node chart for the target `E/Λ` contains all null-homotopic maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, Propositions
3.10, 3.12, at the nodal sphere with one self-node, for maps into `Q = E/Λ`.

* `g1yd_isClassNear_comp`, `g1yd_sobInvHloc_comp`: the class `(k, δ)` at a point and the local class
  `H^k` of maps into `E` are invariant under isomorphisms of noded surfaces.
* **`g1ydN_cover_sphere`**, **`g1ydN_cover_torus`**: a null-homotopic stable map of class `(3, δ₀)`
  into `E/Λ` whose domain is isomorphic to the nodal sphere, or to `S_a` with `0 < |a| < a₁`, is
  isomorphic to an object `(0, [v])`, resp. `(a, [v])`, of the chart; `g1ydN_eq_sphere`,
  `g1ydN_eq_torus`: it is equal to one if the domain is equal to the nodal sphere, resp. `S_a`.
* `g1ydN_iso_iff`: a stable map with such a domain is isomorphic to an object of the chart iff it is
  null-homotopic.
* **`g1ydN_unifR`**: the uniformizer over `|a| < r`, with group `ℤ/2`: it contains the points with
  `|a| < r`, is second countable and tangent-faithful at the smooth points for `E ≠ 0`.
* **`g1ydN_witness`**: all hypotheses hold together, for every `E`, `Λ`, `J₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Isomorphisms of the domains -/

section Comp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) {v : Y.S → E} {k : ℕ}

/-- **The class `(k, δ)` at a point is invariant under isomorphisms**, for maps into `E`. -/
theorem g1yd_isClassNear_comp {δ : ℝ} {x : X.S} (h : Y.IsClassNear (E := E) k δ v (f.φ x)) :
    X.IsClassNear (E := E) k δ (fun y => v (f.φ y)) x := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := h
  have hp : ∀ z, f.φ (f.φ.symm (φ.symm z)) = φ.symm z := fun z => f.φ.apply_symm_apply _
  refine ⟨f.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ, ⟨?_, hφ.2.1, fun y hy => ?_⟩, s₀,
    fun p hp' => ⟨?_, ?_⟩, fun ℓ => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hφ.1⟩
  · have hy' : f.φ y ∈ φ.source := by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.2
    obtain ⟨h1, h2⟩ := hφ.2.2 (f.φ y) hy'
    have h3 := f.φ.mdifferentiable (by simp) y
    refine ⟨h1.comp y h3, fun w => ?_⟩
    have h4 : ∀ w : E2, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => φ (f.φ y)) y w) =
        (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (f.φ y) (p1hcDf f y w)) := fun w =>
      congrArg (fun T : E2 →L[ℝ] ℂ => T w) (mfderiv_comp y h1 h3)
    refine (h4 _).trans ?_
    rw [p1hc_Df_J, h2]
    exact congrArg (Complex.I * ·) (h4 w).symm
  · rw [OpenPartialHomeomorph.trans_target]
    exact ⟨(hs p hp').1, mem_univ _⟩
  · change v (f.φ (f.φ.symm (φ.symm _))) ∈ _
    rw [hp]; exact (hs p hp').2
  · have e : ∀ p, v (f.φ (X.polar (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ) p)) =
        v (Y.polar φ p) := fun p => congrArg v (hp _)
    simp only [e]
    exact hH ℓ

/-- **The local class `H^k` is invariant under isomorphisms**, for maps into `E`. -/
theorem g1yd_sobInvHloc_comp {x : X.S} (h : SobInvHloc k v (f.φ x)) :
    SobInvHloc k (fun y => v (f.φ y)) x := by
  set φc := f.φ.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt E2 (f.φ x)) with hφc
  have hsrc : ∀ y ∈ φc.source, f.φ y ∈ (chartAt E2 (f.φ x)).source := fun y hy => by
    rw [hφc, OpenPartialHomeomorph.trans_source] at hy
    exact hy.2
  have htgt : ∀ w ∈ φc.target, w ∈ (chartAt E2 (f.φ x)).target := fun w hw => by
    rw [hφc, OpenPartialHomeomorph.trans_target] at hw
    exact hw.1
  refine (sobInvHloc_iff_chart (k := k) sobInv_LE2 φc (fun y hy => ?_) (fun w hw => ?_)
    (y := x) ?_ _).2 ?_
  · exact ContMDiffAt.comp (g := chartAt E2 (f.φ x)) y
      ((contMDiffOn_chart.contMDiffAt ((chartAt E2 (f.φ x)).open_source.mem_nhds (hsrc y hy))))
      (f.φ.contMDiff y)
  · exact ContMDiffAt.comp (g := f.φ.symm) w (f.φ.symm.contMDiff _)
      (contMDiffOn_chart_symm.contMDiffAt ((chartAt E2 (f.φ x)).open_target.mem_nhds (htgt w hw)))
  · rw [hφc, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, mem_chart_source E2 (f.φ x)⟩
  · refine SobInvAt.congr h (Eventually.of_forall fun w => ?_)
    have e : f.φ (φc.symm w) = (extChartAt 𝓘(ℝ, E2) (f.φ x)).symm w := f.φ.apply_symm_apply _
    simp only [Function.comp]
    rw [e]

lemma g1yd_not_node_comp {x : X.S} (hx : ∀ p ∈ X.nodes, x ∉ p) : ∀ p ∈ Y.nodes, f.φ x ∉ p := by
  intro p hp hxp
  rw [← f.nodes] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨y, hy, he⟩ := Sym2.mem_map.1 hxp
  rw [f.φ.injective he] at hy
  exact hx p' hp' hy

lemma g1yd_node_comp {x : X.S} {p : Sym2 X.S} (hp : p ∈ X.nodes) (hx : x ∈ p) :
    ∃ q ∈ Y.nodes, f.φ x ∈ q :=
  ⟨Sym2.map f.φ p, by rw [← f.nodes]; exact mem_image_of_mem _ hp, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

end Comp

/-! ## 2. The chart contains all null-homotopic maps -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "OM" => flatOmega L hsq hskew
local notation "TOM" => torusOmega L J₀ hsq hskew
local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "ON" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "NP" => g1ydNP L S j hD hF hδ0 hβ
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "OBJ" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ

/-- The point `(0, v)` of the core. -/
def g1ydN_pt0 (v : SE 0) : ON := ULift.up ⟨(0, v), by
  change ‖(0 : ℂ)‖ < gwIsoKP_a1 A hF ∧ gwIsoLS_proj S j hβ hF hD 0 v = v
  exact ⟨by rw [norm_zero]; exact gwIsoKP_a1_pos hF, gwIsoLS_proj_zero S j hβ hF hD v⟩⟩

include hS hF in
/-- **A stable map into `E` whose domain is isomorphic to the nodal sphere is `η_v`** in the
coordinates of the nodal sphere. -/
theorem g1ydN_sphere_core {om : SymplecticForm E E} (α : StableMap om 1 3 (δ 0))
    (f : sphereNode.Iso α.dom) : ∃ v : SE 0, ∀ y, gwIsoU_eta hD v y = α.u (f.φ y) := by
  obtain ⟨v, hv⟩ := g1ydS_exists_eta (η := fun y => α.u (f.φ y)) hD hS hF
    (α.continuous.comp f.φ.continuous)
    (fun y hy => g1yd_sobInvHloc_comp f ((g1yd_flat_isHlocNear_iff α.dom α.continuous _).1
      (α.regular _ (g1yd_not_node_comp f hy))))
    (fun p hp x hx => by
      obtain ⟨q, hq, hxq⟩ := g1yd_node_comp f hp hx
      exact g1yd_isClassNear_comp f (α.nodal q hq _ hxq))
    (fun x y hxy => α.matching _ _ (g1yd_iso_nodes f hxy))
  exact ⟨v, fun y => congrFun hv y⟩

include S j hS hδ0 in
/-- **A stable map into `E` whose domain is isomorphic to `S_a` is `⊕_a η_v`** with
`(a, v)` in the core, in the coordinates of `S_a`. -/
theorem g1ydN_torus_core {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)
    {om : SymplecticForm E E} (α : StableMap om 1 3 (δ 0))
    (f : (gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1)).Iso α.dom) :
    ∃ v : SE 0, (a, v) ∈ KK ∧ ∀ y, gwIsoG_u β a (gwIsoU_eta hD v) y = α.u (f.φ y) := by
  refine gwIsoIC_exists S j hD hS hF hδ0 hβ ha0 ha1 (fun y => α.u (f.φ y)) fun x =>
    g1yd_sobInvHloc_comp f ((g1yd_flat_isHlocNear_iff α.dom α.continuous _).1
      (α.regular _ (g1yd_not_node_comp f fun p hp => absurd hp (Set.notMem_empty p))))

/-- **Every null-homotopic stable map on the nodal sphere is isomorphic to `π ∘ η_v`** for a point
`(0, [v])` of the chart. -/
theorem g1ydN_cover_sphere (α : StableMap TOM 1 3 (δ 0)) (f : sphereNode.Iso α.dom)
    (hα : G1ydNull L α.dom α.u) : ∃ z, NA z = 0 ∧ Nonempty ((OBJ z).Iso α) := by
  obtain ⟨α', rfl⟩ := g1yd_exists_pull hδ0.le α hα
  obtain ⟨v, hv⟩ := g1ydN_sphere_core hD hS hF α' f
  refine ⟨NP (g1ydN_pt0 S j hD hF hδ0 hβ v), g1ydNa_mk L S j hD hF hδ0 hβ _, ?_⟩
  rw [g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 hδ hβ _ rfl]
  exact ⟨g1ydPushIso hδ0.le (⟨f, fun y => (hv y).symm⟩ :
    (gwIsoU_obj OM hD hS hF hδ0 hδ v).Iso α')⟩

/-- **Every null-homotopic stable map on `S_a`, `0 < |a| < a₁`, is isomorphic to `π ∘ (⊕_a η_v)`**
for a point `(a, [v])` of the chart. -/
theorem g1ydN_cover_torus {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)
    (α : StableMap TOM 1 3 (δ 0))
    (f : (gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1)).Iso α.dom)
    (hα : G1ydNull L α.dom α.u) : ∃ z, NA z = a ∧ Nonempty ((OBJ z).Iso α) := by
  obtain ⟨α', rfl⟩ := g1yd_exists_pull hδ0.le α hα
  obtain ⟨v, hvK, hv⟩ := g1ydN_torus_core S j hD hS hF hδ0 hβ ha0 ha1 α' f
  refine ⟨NP (ULift.up ⟨(a, v), hvK⟩), g1ydNa_mk L S j hD hF hδ0 hβ _, ?_⟩
  rw [g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 hδ hβ (ULift.up ⟨(a, v), hvK⟩) ha0]
  exact ⟨g1ydPushIso hδ0.le (⟨f, fun y => (hv y).symm⟩ :
    (gwIsoG_obj OM hD hS hβ ha0 (gwIsoKP_a1_half hF ha1) v).Iso α')⟩

/-- **A null-homotopic stable map on the nodal sphere itself is an object `(0, [v])` of the
chart.** -/
theorem g1ydN_eq_sphere (α : StableMap TOM 1 3 (δ 0)) (hd : α.dom = sphereNode)
    (hα : G1ydNull L α.dom α.u) : ∃ z, NA z = 0 ∧ OBJ z = α := by
  obtain ⟨α', rfl⟩ := g1yd_exists_pull hδ0.le α hα
  obtain ⟨dom, u, h1, h2, h3, h4, h5, h6⟩ := α'
  obtain rfl : dom = sphereNode := hd
  obtain ⟨v, hv⟩ := g1ydN_sphere_core hD hS hF ⟨sphereNode, u, h1, h2, h3, h4, h5, h6⟩
    (NodalSurface.Iso.refl _)
  refine ⟨NP (g1ydN_pt0 S j hD hF hδ0 hβ v), g1ydNa_mk L S j hD hF hδ0 hβ _, ?_⟩
  rw [g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 hδ hβ _ rfl]
  exact congrArg (g1ydPush hδ0.le) (t4g_stableMap_eq rfl (heq_of_eq (funext hv)))

/-- **A null-homotopic stable map on `S_a` itself, `0 < |a| < a₁`, is an object `(a, [v])` of the
chart.** -/
theorem g1ydN_eq_torus {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)
    (α : StableMap TOM 1 3 (δ 0))
    (hd : α.dom = gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1))
    (hα : G1ydNull L α.dom α.u) : ∃ z, NA z = a ∧ OBJ z = α := by
  obtain ⟨α', rfl⟩ := g1yd_exists_pull hδ0.le α hα
  obtain ⟨dom, u, h1, h2, h3, h4, h5, h6⟩ := α'
  obtain rfl : dom = gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1) := hd
  obtain ⟨v, hvK, hv⟩ := g1ydN_torus_core S j hD hS hF hδ0 hβ ha0 ha1
    ⟨_, u, h1, h2, h3, h4, h5, h6⟩ (NodalSurface.Iso.refl _)
  refine ⟨NP (ULift.up ⟨(a, v), hvK⟩), g1ydNa_mk L S j hD hF hδ0 hβ _, ?_⟩
  rw [g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 hδ hβ (ULift.up ⟨(a, v), hvK⟩) ha0]
  exact congrArg (g1ydPush hδ0.le) (t4g_stableMap_eq rfl (heq_of_eq (funext hv)))

/-- **On the domains of the chart, the objects of the chart are the null-homotopic maps** up to
isomorphism. -/
theorem g1ydN_iso_iff (α : StableMap TOM 1 3 (δ 0))
    (hd : Nonempty (sphereNode.Iso α.dom) ∨ ∃ (a : ℂ) (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF),
      Nonempty ((gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1)).Iso α.dom)) :
    (∃ z, Nonempty ((OBJ z).Iso α)) ↔ G1ydNull L α.dom α.u := by
  constructor
  · rintro ⟨z, ⟨f⟩⟩
    exact g1ydNull_iso f (g1ydNObj_null L hsq hskew S j hD hS hF hδ0 hδ hβ z)
  · intro h
    rcases hd with ⟨⟨f⟩⟩ | ⟨a, ha0, ha1, ⟨f⟩⟩
    · obtain ⟨z, -, hz⟩ := g1ydN_cover_sphere L hsq hskew S j hD hS hF hδ0 hδ hβ α f h
      exact ⟨z, hz⟩
    · obtain ⟨z, -, hz⟩ := g1ydN_cover_torus L hsq hskew S j hD hS hF hδ0 hδ hβ ha0 ha1 α f h
      exact ⟨z, hz⟩

/-! ## 3. The uniformizer over `|a| < r` -/

section Radius

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  (hOb : range (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ) ⊆ Ob)

local notation "UN" => g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb

/-- `ℤ/2` keeps the gluing parameter. -/
theorem g1ydNa_smul (g : (UN).G) (z : (UN).O) : NA (g • z) = NA z := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  have h1 := g1ydNAct_mk L S j hD hF hδ0 hβ g x
  exact ((congrArg NA h1).trans (g1ydNa_mk L S j hD hF hδ0 hβ _)).trans
    (g1ydNa_mk L S j hD hF hδ0 hβ x).symm

variable {r : ℝ} (hr : 0 < r)

/-- The slice `|a| < r` of the node chart. -/
def g1ydN_slice : G1ycSl (UN) :=
  G1ycSl.tube (sh := g1ydNa L S j hD hF hδ0 hβ) (g1ydNa_continuous L S j hD hF hδ0 hβ)
    (g1ydNa_smul L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb) (Metric.ball (0 : ℂ) r)
    Metric.isOpen_ball
    ⟨NP (g1ydN_pt0 S j hD hF hδ0 hβ 0), by
      rw [g1ydNa_mk]; exact Metric.mem_ball_self hr⟩

/-- **The uniformizer of the node chart over `|a| < r`** with group `ℤ/2`. -/
def g1ydN_unifR : (gwSub Ob hfin).Uniformizer :=
  (g1ydN_slice L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb hr).unif

theorem g1ydN_slice_V : (g1ydN_slice L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb hr).V =
    {z | ‖NA z‖ < r} := by
  ext z; exact mem_ball_zero_iff

/-- The group of the slice is all of `ℤ/2`. -/
theorem g1ydN_slice_H : (g1ydN_slice L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb hr).H = ⊤ := rfl

theorem g1ydN_unifR_obj
    (z : (g1ydN_slice L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb hr).V) :
    ((g1ydN_unifR L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb hr).obj z).1 = OBJ z.1 := rfl

theorem g1ydN_unifR_secondCountable :
    SecondCountableTopology (g1ydN_unifR L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb hr).O :=
  G1ycSl.unif_secondCountable _ (g1ydN_secondCountable L S j hD hF hδ0 hβ)

/-- **Tangent-faithfulness over `|a| < r`**, for `E ≠ 0`. -/
theorem g1ydN_unifR_faithful [Nontrivial E]
    (y : (g1ydN_unifR L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb hr).P.SmoothLevel) :
    IsTangentFaithfulAt (g1ydN_unifR L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb hr) y :=
  g1ycSl_tf _ (g1ydN_isTangentFaithfulAt L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb) y

end Radius

end Node

/-! ## 4. A witness -/

/-- **The hypotheses hold together**: for every finite-dimensional `E`, lattice `Λ` and compatible
constant structure `J₀` there are an atlas, weights, a neck and a cut-off function with all the
hypotheses; the objects of the node chart then form a set with finite isomorphism sets, so that the
uniformizer exists. -/
theorem g1ydN_witness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
    (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A),
      ∀ α ∈ range (g1ydNObj L hsq hskew S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) isCutoff_stdCutoff),
        ∀ β ∈ range (g1ydNObj L hsq hskew S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) isCutoff_stdCutoff), Finite (StableMap.Iso α β) := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  refine ⟨A, S, j, gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hF hS, hS, hF, ?_⟩
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  exact g1ydNObj_iso_finite L hsq hskew S j _ hS hF _ _ _ z z'

end GWMemoir
