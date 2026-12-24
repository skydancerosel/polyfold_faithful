import GWMemoir.G2D8
import GWMemoir.G2A10
import GWMemoir.G2C6

/-!
# The Cauchy–Riemann section read as forms, and the section of the node chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 4: the section
`∂̄_J`), §4.1 (p. 99) and Theorem 1.11 (p. 8).

A vector over an object with nodes is read as a `(0,1)`-form which is `0` at the nodal points
(`gwIsoCmp_form`), whereas `∂̄_J u` may have another value there.  So the forms are compared off
the nodal points.

* `g2dNd X x`: `x` is a nodal point; `g2dOff`: a form set to `0` at the nodal points;
  **`g2dForm J α`**: the form `∂̄_J(α)` off the nodal points, `0` at them.
* **`g2dForm_rel`**: `f^* ∂̄_J(α') = ∂̄_J(α)` for these forms and an isomorphism `f : α → α'`.
* **`G2dCR C J g`**: the values `g(q)` are read as `∂̄_J` of the object of `q`.
* **`G2dCR.equiv`**: such values over a family of charts are carried to each other by the cocycle of
  the pull-back of forms, for every transition; **`G2dCR.sec`**: they form a `G2cSec`.
* `g2dNodeA_eq`: at the cut-off `stdCutoff` the parameter map of `g2dNode` is `g2aNa`.
* `g2dNodeCR`: the values `T_a v` of `GWMemoir.G2A9` as a section of `g2dNode`;
  **`g2dNodeCR_stmt`**: Propositions 4.7, 4.23, 4.25 and the index `2` for it;
  **`g2dNode_CR`**: it is read as `∂̄_{J₀}` of the stable maps of the node chart.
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

/-! ## 1. Forms off the nodal points -/

section Off

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ}

/-- `x` is a nodal point. -/
def g2dNd (X : NodalSurface m) (x : X.S) : Prop := ∃ p ∈ X.nodes, x ∈ p

/-- The form `ξ` off the nodal points, `0` at them. -/
def g2dOff (X : NodalSurface m) (ξ : Form E X) : Form E X := fun x =>
  haveI := Classical.dec (g2dNd X x)
  if g2dNd X x then 0 else ξ x

lemma g2dOff_nd {X : NodalSurface m} (ξ : Form E X) {x : X.S} (h : g2dNd X x) :
    g2dOff X ξ x = 0 := if_pos h

lemma g2dOff_of {X : NodalSurface m} (ξ : Form E X) {x : X.S} (h : ¬ g2dNd X x) :
    g2dOff X ξ x = ξ x := if_neg h

lemma g2dOff_zero (X : NodalSurface m) : g2dOff X (0 : Form E X) = 0 := funext fun x => by
  by_cases h : g2dNd X x
  · exact g2dOff_nd _ h
  · exact g2dOff_of _ h

lemma g2dOff_eq_self {X : NodalSurface m} (hX : X.nodes = ∅) (ξ : Form E X) : g2dOff X ξ = ξ :=
  funext fun x => g2dOff_of ξ fun ⟨p, hp, _⟩ => by rw [hX] at hp; exact hp

/-- **Isomorphisms preserve the nodal points.** -/
theorem g2dNd_iso {X Y : NodalSurface m} (f : X.Iso Y) (x : X.S) :
    g2dNd Y (f.φ x) ↔ g2dNd X x := by
  constructor
  · rintro ⟨p, hp, hx⟩
    rw [← f.nodes] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨y, hy, e⟩ := Sym2.mem_map.1 hx
    exact ⟨q, hq, f.φ.injective e ▸ hy⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨Sym2.map f.φ p, f.nodes ▸ ⟨p, hp, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

theorem g2dOff_pull {X Y : NodalSurface m} (f : X.Iso Y) (ξ : Form E Y) :
    f.pullbackForm (g2dOff Y ξ) = g2dOff X (f.pullbackForm ξ) := by
  funext x
  by_cases h : g2dNd X x
  · rw [g2dOff_nd _ h]
    change (g2dOff Y ξ (f.φ x)).comp (f.T x) = 0
    rw [g2dOff_nd _ ((g2dNd_iso f x).2 h)]
    exact ContinuousLinearMap.zero_comp _
  · rw [g2dOff_of _ h]
    change (g2dOff Y ξ (f.φ x)).comp (f.T x) = (ξ (f.φ x)).comp (f.T x)
    rw [g2dOff_of _ fun h' => h ((g2dNd_iso f x).1 h')]

/-- A surface has no isolated points. -/
theorem g2d_punctured_neBot (X : NodalSurface m) (x : X.S) : (𝓝[≠] x).NeBot := by
  rw [neBot_iff]
  intro h
  have h1 : IsOpen ({x} : Set X.S) := (isOpen_singleton_iff_punctured_nhds x).2 h
  have h2 := (chartAt E2 x).isOpen_image_of_subset_source h1
    (singleton_subset_iff.2 (mem_chart_source E2 x))
  rw [image_singleton] at h2
  exact not_isOpen_singleton (chartAt E2 x x) h2

/-- **A continuous form which is `0` off the nodal points is `0`.** -/
theorem g2d_eq_zero_of_off {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodalSurface m} {u : X.S → Q} (hu : Continuous u) {ξ : Form E X}
    (hc : IsContForm u ξ) (h : g2dOff X ξ = 0) : ξ = 0 := by
  have hoff : ∀ y, ¬ g2dNd X y → ξ y = 0 := fun y hy =>
    (g2dOff_of ξ hy).symm.trans (congrFun h y)
  funext z
  refine eq_zero_of_formAt (u := u) (z := z) (mem_extChartAt_source z) (mem_extChartAt_source _) ?_
  have hfin : {y | g2dNd X y}.Finite := by
    refine (X.finite_nodes.biUnion (t := fun p => {y | y ∈ p}) fun p _ => ?_).subset
      fun y ⟨p, hp, hy⟩ => mem_biUnion hp hy
    induction p with
    | _ a b => exact ((finite_singleton b).insert a).subset fun y hy => Sym2.mem_iff.1 hy
  have hU : (extChartAt 𝓘(ℝ, E2) z).source ∩ u ⁻¹' (extChartAt 𝓘(ℝ, E) (u z)).source ∈ 𝓝 z :=
    inter_mem (extChartAt_source_mem_nhds z)
      (hu.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (u z)))
  have hct : Tendsto (formAt u z ξ) (𝓝[≠] z) (𝓝 (formAt u z ξ z)) :=
    ((hc z).continuousAt hU).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ y in 𝓝[≠] z, formAt u z ξ y = 0 := by
    have h1 : ∀ᶠ y in 𝓝[≠] z, y ∉ {y | g2dNd X y} \ {z} :=
      nhdsWithin_le_nhds
        ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyz
    have h2 : ξ y = 0 := hoff y fun h => hy ⟨h, hyz⟩
    ext v
    simp [formAt, h2]
  have := g2d_punctured_neBot X z
  exact tendsto_nhds_unique hct (tendsto_const_nhds.congr' (hev.mono fun y hy => hy.symm))

end Off

/-! ## 2. Values read as `∂̄_J` -/

section CR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}

/-- **The form `∂̄_J(α)` off the nodal points**, `0` at them, with its surface. -/
def g2dForm (J : AlmostComplexStructure E Q) (α : StableMap om 1 k d) : G2dSig E :=
  ⟨α.dom, g2dOff α.dom (α.dbar J)⟩

/-- On a surface without nodes this is `∂̄_J(α)`. -/
theorem g2dForm_of_nodes (J : AlmostComplexStructure E Q) {α : StableMap om 1 k d}
    (h : α.dom.nodes = ∅) : g2dForm J α = ⟨α.dom, α.dbar J⟩ :=
  congrArg (Sigma.mk _) (g2dOff_eq_self h _)

/-- **`∂̄_J` is natural**: `f^* ∂̄_J(α') = ∂̄_J(α)` for an isomorphism `f : α → α'`. -/
theorem g2dForm_rel (J : AlmostComplexStructure E Q) (m : GWMor om 1 k d)
    {α α' : StableMap om 1 k d} (h1 : m.1 = α) (h2 : m.2.1 = α') :
    G2dRel m (g2dForm J α) (g2dForm J α') := by
  subst h1 h2
  exact ⟨_, _, rfl, rfl, (g2dOff_pull m.2.2.φ _).trans
    (congrArg _ (StableMap.Iso.pullbackForm_dbar J m.2.2))⟩

variable {Ψ₁ Ψ₂ : (gwSub Ob hfin).Uniformizer} {Φ : GwIsoFormFam}

/-- **The values of the Cauchy–Riemann section over a chart of forms**: `g(q) ∈ L(q)` is read as
`∂̄_J` of the object of `q` (off the nodal points), and `0` as the form `0`. -/
structure G2dCR (C : G2dCh Ψ₁ Φ) (J : AlmostComplexStructure E Q)
    (g : ∀ q, C.data.rep.L q) : Prop where
  val : ∀ q, C.sg q (g q).1.down = g2dForm J (Ψ₁.obj q).1
  zero : ∀ q, C.sg q 0 = ⟨(Ψ₁.obj q).1.dom, 0⟩

namespace G2dCR

variable {C₁ : G2dCh Ψ₁ Φ} {C₂ : G2dCh Ψ₂ Φ} {J : AlmostComplexStructure E Q}
  {g : ∀ q, C₁.data.rep.L q} {g' : ∀ q, C₂.data.rep.L q}

/-- **`g(q) = 0` exactly when `∂̄_J` of the object is `0` off the nodal points.** -/
theorem zero_iff (h : G2dCR C₁ J g) (q : Ψ₁.O) :
    g q = 0 ↔ g2dOff _ ((Ψ₁.obj q).1.dbar J) = 0 := by
  constructor
  · intro h1
    have h2 := h.val q
    rw [h1] at h2
    exact (eq_of_heq (Sigma.mk.inj_iff.1 ((h.zero q).symm.trans h2)).2).symm
  · intro h1
    refine Subtype.ext (ULift.ext _ _ (C₁.sg_inj q _ (g q).2 _ (Submodule.zero_mem _) ?_))
    refine (h.val q).trans (Eq.trans ?_ (h.zero q).symm)
    exact congrArg (Sigma.mk _) h1

/-- The values over the two ends of a transition correspond under the pull-back of forms. -/
theorem rel (h : G2dCR C₁ J g) (h' : G2dCR C₂ J g') (a : Ψ₁.Trans Ψ₂) :
    G2dRel a.mor.1 (C₁.sg a.src (g a.src).1.down) (C₂.sg a.tgt (g' a.tgt).1.down) := by
  rw [h.val, h'.val]
  exact g2dForm_rel J a.mor.1 (congrArg Subtype.val a.src_mor) (congrArg Subtype.val a.tgt_mor)

/-- **The restriction to a slice.** -/
theorem slice (h : G2dCR C₁ J g) (s : G1ycSl Ψ₁) :
    G2dCR (C₁.slice s) J fun v => g (show s.V from v).1 :=
  ⟨fun v => h.val (show s.V from v).1, fun v => h.zero (show s.V from v).1⟩

variable {κ : Type*} {Ψ : κ → (gwSub Ob hfin).Uniformizer} (C : ∀ i, G2dCh (Ψ i) Φ)
  (HI : ∀ i j (h : (Ψ i).Trans (Ψ j)), G2dIso (C i) (C j) h)
  {γ : ∀ i q, (C i).data.rep.L q}

/-- **Values read as `∂̄_J` are carried to each other by the cocycle**: `T_h g_i(s h) = g_j(t h)`
for every transition `h`. -/
theorem equiv (h : ∀ i, G2dCR (C i) J (γ i)) (i j : κ) (a : (Ψ i).Trans (Ψ j)) :
    (g2dCoc C HI).T i j a (γ i a.src) = γ j a.tgt :=
  Subtype.ext (g2dCoc_eq C HI (γ j a.tgt).2 ((h i).rel (h j) a))

/-- **The Cauchy–Riemann section on the charts.** -/
theorem sec (h : ∀ i, G2dCR (C i) J (γ i)) :
    G2cSec (subLabel Ob hfin) J (g2dCoc C HI) γ where
  equiv := G2dCR.equiv C HI h
  zero0 i q h1 := ((h i).zero_iff q).2 ((congrArg _ h1).trans (g2dOff_zero _))
  zero1 i q h1 hc := g2d_eq_zero_of_off ((Ψ i).obj q).1.continuous hc (((h i).zero_iff q).1 h1)

end G2dCR

end CR

/-! ## 3. The form represented by a vector of the fibre -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma g2dNd_sphere (y : S2) : g2dNd sphereNode y ↔ gwIsoCmp_nd y := by
  constructor
  · intro ⟨p, hp, hy⟩
    by_contra h
    exact gwIsoCmp_offNode' h p hp hy
  · intro h
    by_contra h'
    exact gwIsoCmp_offNode (fun p hp hy => h' ⟨p, hp, hy⟩) h

lemma g2dOff_sphere (ξ : Form E sphereNode) : g2dOff sphereNode ξ = gwIsoCmpA_reset ξ := by
  funext y
  by_cases h : g2dNd sphereNode y
  · exact (g2dOff_nd ξ h).trans (if_pos ((g2dNd_sphere y).1 h)).symm
  · exact (g2dOff_of ξ h).trans
      (gwIsoCmpA_reset_of fun h' => h ((g2dNd_sphere y).2 h')).symm

/-- **A form with continuous reading represented by the zero tuple is zero**: the neck blocks at
`e₂` and at `-e₂` see the reading on `s > 0` and on `s < 0`. -/
theorem g2d_eq_zero_of_rep (hS : gwIso2_IsStd A) {ξ : Form E sphereNode}
    (hξ : ξ ∈ gwIsoCmp_forms J) (hcG : Continuous (gwIsoCmp_Fp (gwIsoCmp_read ξ)))
    (hr : IsFormRep ξ (0 : (fibreBlocks A δ h0 hmono) 0)) : ξ = 0 := by
  set G := gwIsoCmp_read ξ
  have hm : s(pt 2, -pt 2) ∈ sphereNode.nodes := rfl
  have hae : ∀ j k, (fun p : ℝ × ℝ => Real.smoothTransition p.1 *
      crd k (gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) G) p)) =ᵐ[cyl] 0 := fun j k => by
    have h1 := hr.2 j k
    have h2 : fNeckBlock (0 : (fibreBlocks A δ h0 hmono) 0) j k = 0 := rfl
    rw [h2] at h1
    exact (EventuallyEq.of_eq (funext fun p => (gwIsoCmp_neckRep hS j k ξ p).symm)).trans
      (h1.symm.trans val_zero_ae)
  obtain ⟨j₁, hj₁⟩ := A.nodal_node _ hm (pt 2) (Sym2.mem_mk_left _ _)
  have hpos : ∀ s t, 0 < s → 0 < t → t < 1 → gwIsoCmp_Fp G (s, t) = 0 := by
    intro s t hs h1 h2
    refine gwIsoCmpB_zero_of_ae hcG (fun k => ?_) hs h1 h2
    have := hae j₁ k
    rwa [hj₁, gwIsoCmp_Gn_pt2] at this
  obtain ⟨j₂, hj₂⟩ := A.nodal_node _ hm (-pt 2) (Sym2.mem_mk_right _ _)
  have hcA : Continuous (gwIsoCmp_Fp (gwIsoFHG_act G)) := by
    have e : gwIsoCmp_Fp (gwIsoFHG_act G) = fun x => -gwIsoCmp_Fp G (-x) :=
      funext (gwIsoCmp_Fp_act G)
    rw [e]; exact (hcG.comp continuous_neg).neg
  have hneg : ∀ s t, s < 0 → 0 < t → t < 1 → gwIsoCmp_Fp G (s, t) = 0 := by
    intro s t hs h1 h2
    have h := gwIsoCmpB_zero_of_ae hcA (fun k => ?_) (s := -s) (t := 1 - t) (by linarith)
      (by linarith) (by linarith)
    · rw [gwIsoCmp_Fp_act, neg_eq_zero] at h
      have e := gwIsoCmp_Fp_int G s t (-1)
      have e' : (-((-s, 1 - t) : ℝ × ℝ)) = (s, t + ((-1 : ℤ) : ℝ)) := by
        ext <;> simp; ring
      rw [e', e] at h
      exact h
    · have := hae j₂ k
      rwa [hj₂, gwIsoCmp_Gn_neg2] at this
  -- the points with `s ≠ 0`, `t ∉ ℤ` are dense
  have hall : ∀ x : ℝ × ℝ, gwIsoCmp_Fp G x = 0 := by
    have hD : Dense (({0}ᶜ : Set ℝ) ×ˢ (range ((↑) : ℤ → ℝ))ᶜ) :=
      (dense_compl_singleton 0).prod
        ((countable_range ((↑) : ℤ → ℝ)).dense_compl ℝ)
    have hcl : IsClosed {x : ℝ × ℝ | gwIsoCmp_Fp G x = 0} := isClosed_eq hcG continuous_const
    refine fun x => (hcl.closure_subset_iff.2 ?_) (hD x)
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have h1 : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) fun h =>
      ht ⟨⌊t⌋, by have := Int.fract_add_floor t; rw [← h, zero_add] at this; exact this⟩
    have e := gwIsoCmp_Fp_int G s (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at e
    change gwIsoCmp_Fp G (s, t) = 0
    rw [e]
    rcases lt_or_gt_of_ne (show s ≠ 0 from hs) with h | h
    · exact hneg _ _ h h1 (Int.fract_lt_one t)
    · exact hpos _ _ h h1 (Int.fract_lt_one t)
  refine gwIsoCmpB_eq_zero_of_read J hξ (funext fun y => ?_)
  by_cases hy : gwIsoCmp_nd y
  · rcases hy with rfl | rfl
    · exact gwIsoCmp_read_pt2 ξ
    · exact gwIsoCmp_read_neg2 ξ
  · have hy' := gwIsoCmp_not_nd.1 hy
    have := hall (gwIsoCmp_lg y)
    rwa [gwIsoCmp_Fp, gwIsoCmp_P_lg hy'.1 hy'.2] at this

variable (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)

local notation "XX" => G1zaX J δ h0 hmono hS hF

/-- **The form of a vector is the form it represents**: if `ζ` is anti-linear off `±e₂`, has a
continuous reading and is represented by `x`, then the form of `x` is `ζ` off `±e₂`. -/
theorem g2d_form_eq {x : (XX) 0} {ζ : Form E sphereNode}
    (hζ : IsAntiOff J sphereNode (fun _ => (0 : E)) ζ)
    (hc : Continuous (gwIsoCmp_Fp (gwIsoCmp_read ζ))) (hr : IsFormRep ζ x.1) :
    gwIsoCmp_form J (g1za_f J F hS hF x) = g2dOff sphereNode ζ := by
  have hv := g1za_mem_space J hS hF x
  have h1 := gwIsoCmpA_glue_mem_reg J hS hF F hv
  have h2 := gwIsoCmpA_isFormRep_glue J (gwIsoKD_charts_of_std hF hS) F hF hv
  have h3 := gwIsoCmpA_isFormRep_reset hF hr
  have h4 : gwIsoCmpA_glue J F x.1 = gwIsoCmpA_reset ζ := by
    refine sub_eq_zero.1 (g2d_eq_zero_of_rep (δ := δ) (h0 := h0) (hmono := hmono) J hS
      (Submodule.sub_mem _ h1.1 (gwIsoCmpA_reset_mem J hζ)) ?_ ?_)
    · have e : gwIsoCmp_Fp (gwIsoCmp_read (gwIsoCmpA_glue J F x.1 - gwIsoCmpA_reset ζ)) =
          fun p => gwIsoCmp_Fp (gwIsoCmp_read (gwIsoCmpA_glue J F x.1)) p -
            gwIsoCmp_Fp (gwIsoCmp_read ζ) p := by
        funext p
        rw [gwIsoCmp_Fp, g2a_read_sub, gwIsoCmpA_read_reset]
        rfl
      rw [e]
      exact (gwIsoCmp_continuous_Fp h1.2.1).sub hc
    · have h5 := h2.sub h3
      rwa [sub_self] at h5
  rw [g2dOff_sphere, ← h4]
  exact gwIsoCmp_form_read J h1.1

end Rep

/-! ## 4. The section of the node chart -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  (hN : range (g1ydNObj L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff) ⊆ Ob)
  (hJ : ∀ x, J.J x = J₀)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF isCutoff_stdCutoff
local notation "ON" => gwIsoLF_O S j hD hF hδ0 isCutoff_stdCutoff
local notation "NP" => g1ydNP L S j hD hF hδ0 isCutoff_stdCutoff
local notation "TT" => g2aFam J S j δ h0 hmono hD hS hF hδ0 hδ G
local notation "NV" => g2aNVal J S j δ h0 hmono hD hS hF hδ0 hδ G L
local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff
local notation "CN" => g2dNode L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hfin hN

/-- **At the cut-off `stdCutoff` the parameter map of the bundle is the one of
`GWMemoir.G2A10`.** -/
theorem g2dNodeA_eq : g2dNodeA (h0 := h0) (hmono := hmono) L J S j hD hS hF hδ0 isCutoff_stdCutoff =
    g2aNa J S j δ h0 hmono hD hS hF hδ0 L := rfl

/-- **The Cauchy–Riemann section over the node chart**: the values `T_a v`. -/
def g2dNodeCR (z : G1ydNO L S j hD hF hδ0 isCutoff_stdCutoff) : (CN).data.rep.L z :=
  ⟨ULift.up ((NV) z), g2aNVal_mem J S j δ h0 hmono hD hS hF hδ0 hδ G L z⟩

include hJ in
/-- **Propositions 4.7, 4.23, 4.25 and the index `2` for the section of `g2dNode`.** -/
theorem g2dNodeCR_stmt : G2cChartStmt (CN).data.B
    (fun z => (CN).data.lift z (g2dNodeCR L J hsq hskew S j hD F hS hF hδ0 hδ G hfin hN z)) 2 :=
  g2aNCR_stmt J S j δ h0 hmono hD hS hF hδ0 hδ G (fun x => (hJ x).trans (hJ 0).symm) L

include hJ in
/-- `gwIsoFHS_ofVal` and `g2d_ofVal` are the same forms on `S_a`. -/
lemma g2d_ofVal_eq {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (w : (gwIsoT_surf ha0 ha).S → E) :
    gwIsoFHS_ofVal J ha0 ha w = g2d_ofVal J₀ (gwIsoT_surf ha0 ha) w := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  rw [gwIsoFHS_ofVal, hJ]
  rfl

include hJ in
/-- **Over `a = 0` the form of `T_0 v` is `∂̄η_v`** off the nodal points. -/
theorem g2d_node_form_zero (v : sectionSc A δ h0 hmono hD 0) :
    gwIsoCmp_form J (g1za_f J F hS hF ((TT) 0 0 v)) =
      g2dOff sphereNode (sphereNode.dbar J (gwIsoU_eta hD v)) := by
  have hJc : ∀ x, J.J x = J.J 0 := fun x => (hJ x).trans (hJ 0).symm
  refine g2d_form_eq J F hS hF (fun y _ => ?_) ?_
    (g2a_isFormRep_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc v)
  · have h := sphereNode.dbar_mem_antiLinearForms J (gwIsoU_eta hD v) y
    simp only [NodalSurface.mem_antiLinearForms] at h ⊢
    rwa [hJc] at h
  · have hη := gwIsoG_sec_eta hD hS v
    refine (g2aDb_continuous J (g2a_Fp_contDiff hη)).congr fun x =>
      (g2a_Fp_read_dbar J hη x).symm.trans ?_
    exact congrArg (fun ζ : Form E sphereNode => gwIsoCmp_Fp (gwIsoCmp_read ζ) x)
      (g2a_projF_eq J hJc (gwIsoU_eta hD v))

include hJ in
/-- **Over `a ≠ 0` the form of `T_a v` is `∂̄(⊕_a η_v)`.** -/
theorem g2d_node_form_ne {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < gwIsoKP_a1 A hF)
    {v : sectionSc A δ h0 hmono hD 0}
    (hv : gwIsoLS_proj S j isCutoff_stdCutoff hF hD a v = v) :
    g2d_ofVal J₀ (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h))
        (gwIsoG_u stdCutoff a (g1za_f J F hS hF ((TT) a 0 v))) =
      (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).dbar J
        (gwIsoG_u stdCutoff a (gwIsoU_eta hD v)) := by
  have hJc : ∀ x, J.J x = J.J 0 := fun x => (hJ x).trans (hJ 0).symm
  obtain ⟨ξ, hξ, hr⟩ := g2a_exists_rep J S j δ h0 hmono hD hS hF hδ0 hδ G ha0 h hv
  have e1 : g1za_f J F hS hF ((TT) a 0 v) = gwIsoCmp_read ξ := g1za_rd_eq F hS hF hξ.1 hr
  rw [e1]
  refine (g2d_ofVal_eq J hJ ha0 (gwIsoKP_a1_half hF h) _).symm.trans ?_
  exact g2a_toSa_eq_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc ha0 h v hξ hr

include hJ in
/-- **`T_a v` is read as `∂̄_{J₀}` of the stable map `Ψ(a, [v])`** into `E/Λ`. -/
theorem g2dNode_val (z : G1ydNO L S j hD hF hδ0 isCutoff_stdCutoff) :
    g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 isCutoff_stdCutoff z ((NV) z) =
      g2dForm (torusJ L J₀ hsq) ((NOb) z) := by
  have hJc : ∀ x, J.J x = J.J 0 := fun x => (hJ x).trans (hJ 0).symm
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff z
  have hlt : ‖x.down.1.1‖ < 1 / 2 := gwIsoKP_a1_half hF x.down.2.1
  have e0 : (NV) ((NP) x) = (TT) x.down.1.1 0 x.down.1.2 :=
    g2aNVal_mk J S j δ h0 hmono hD hS hF hδ0 hδ G hJc L x
  rw [e0]
  refine (g2dNodeSg_mk L J S j hD F hS hF hδ0 isCutoff_stdCutoff x hlt _).trans ?_
  by_cases h : x.down.1.1 = 0
  · rw [g2dNs_zero J J₀ stdCutoff hlt h, g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 (hδ 0)
      isCutoff_stdCutoff x h, h, g2d_node_form_zero J S j hD F hS hF hδ0 hδ G hJ]
    refine congrArg (fun ξ : Form E sphereNode => (⟨sphereNode, g2dOff sphereNode ξ⟩ : G2dSig E))
      (funext fun y => ?_)
    exact (g2a_dbar_push J L hsq sphereNode hJ (gwIsoG_sec_eta hD hS x.down.1.2).1 y).symm
  · rw [g2dNs_ne J J₀ stdCutoff hlt h, g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 (hδ 0)
      isCutoff_stdCutoff x h]
    refine Eq.trans ?_ (g2dForm_of_nodes (torusJ L J₀ hsq) ?_).symm
    · refine congrArg (Sigma.mk (gwIsoT_surf h hlt))
        ((g2d_node_form_ne J S j hD F hS hF hδ0 hδ G hJ h x.down.2.1 x.down.2.2).trans
          (funext fun y => ?_))
      exact (g2a_dbar_push J L hsq (gwIsoT_surf h hlt) hJ
        (gwIsoG_obj (flatOmega L hsq hskew) hD hS isCutoff_stdCutoff h hlt
          x.down.1.2).continuous y).symm
    · rfl

/-- The zero vector is read as the form `0`. -/
theorem g2dNodeSg_zero (z : G1ydNO L S j hD hF hδ0 isCutoff_stdCutoff) :
    g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 isCutoff_stdCutoff z 0 =
      ⟨((NOb) z).dom, 0⟩ := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff z
  have hlt : ‖x.down.1.1‖ < 1 / 2 := gwIsoKP_a1_half hF x.down.2.1
  have e0 : g1za_f J F hS hF (0 : (XX) 0) = 0 := map_zero (g1za_fL J F hS hF)
  refine (g2dNodeSg_mk L J S j hD F hS hF hδ0 isCutoff_stdCutoff x hlt _).trans ?_
  rw [e0]
  by_cases h : x.down.1.1 = 0
  · rw [g2dNs_zero J J₀ stdCutoff hlt h, g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 (hδ 0)
      isCutoff_stdCutoff x h]
    have e1 : gwIsoCmp_read (0 : Form E sphereNode) = 0 := by
      simpa using gwIsoCmp_read_smul (0 : ℝ) (0 : Form E sphereNode)
    refine congrArg (Sigma.mk sphereNode) ?_
    rw [← e1]
    exact gwIsoCmp_form_read J (gwIsoCmp_forms J).zero_mem
  · rw [g2dNs_ne J J₀ stdCutoff hlt h, g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 (hδ 0)
      isCutoff_stdCutoff x h]
    refine congrArg (Sigma.mk (gwIsoT_surf h hlt)) (funext fun y => ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    have e2 : gwIsoG_u stdCutoff x.down.1.1 (0 : S2 → E) = fun _ => 0 :=
      gwIsoG_u_const stdCutoff x.down.1.1 0
    rw [e2]
    exact (g2d_ofVal_apply (gwIsoT_surf h hlt) (fun _ => (0 : E)) y v).trans (map_zero _)

include hJ in
/-- **The section of the node chart is read as `∂̄_{J₀}`.** -/
theorem g2dNode_CR : G2dCR (CN) (torusJ L J₀ hsq)
    (g2dNodeCR L J hsq hskew S j hD F hS hF hδ0 hδ G hfin hN) :=
  ⟨g2dNode_val L J hsq hskew S j hD F hS hF hδ0 hδ G hJ,
    g2dNodeSg_zero L J hsq hskew S j hD F hS hF hδ0 hδ⟩

end Node

end GWMemoir
