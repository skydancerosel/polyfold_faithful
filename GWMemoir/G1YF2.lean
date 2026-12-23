import GWMemoir.G1YF1
import GWMemoir.G1YE8
import GWMemoir.G1YD8

/-!
# The null-homotopic stable maps on the nodal sphere and the tori: covering and closure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.5 (p. 5),
Theorem 3.13 (p. 71), Theorem 3.22 (p. 75), for stable maps of class `(3, δ₀)` with one marked
point into `Q = E / Λ`.

* **`g1yfOb`**: the stable maps of class `(3, d)` with one marked point into `E / Λ` which are
  null-homotopic (`G1ydNull`) and whose domain is isomorphic to the nodal sphere or to a torus
  `T_τ`, `Re τ > 0`.  `g1yfOb_iso`: closed under isomorphisms; `g1yfOb_glued`: the domains `S_a` are
  included; **`g1yfOb_finite`**: finite sets of isomorphisms.
* `g1yfShape`: shapes for a family of uniformizers from the isomorphism classes of the domains.
* **`g1yfCharts_cov`**: the node chart and the torus charts over slices which meet all tori not
  isomorphic to an `S_a`, `0 < |a| < a₁`, contain all objects up to isomorphism.
* **`g1yfCharts_closed`**: the closure condition for the family.
* **`g1yf_data`**: the conditions `G1ycData`; `g1yf_exists_slices`: finitely many slices as needed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. Isomorphic objects of a full subcategory; shapes from the domains -/

section Sub

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ} {Ob : Set (StableMap om m k d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))

/-- Isomorphic objects of the full subcategory are isomorphic stable maps. -/
theorem g1yf_isomorphic_iff (α β : (gwSub Ob hfin).Obj) :
    (gwSub Ob hfin).toGroupoidStr.Isomorphic α β ↔ Nonempty (StableMap.Iso α.1 β.1) := by
  constructor
  · rintro ⟨⟨⟨α', β', f⟩, hm⟩, h1, h2⟩
    have e1 : α' = α.1 := congrArg Subtype.val h1
    have e2 : β' = β.1 := congrArg Subtype.val h2
    subst e1 e2
    exact ⟨f⟩
  · rintro ⟨f⟩
    exact ⟨⟨⟨α.1, β.1, f⟩, α.2, β.2⟩, rfl, rfl⟩

/-- **The orbit space is the set of isomorphism classes of the stable maps in `Ob`.** -/
theorem g1yf_orbit_iff (α β : (gwSub Ob hfin).Obj) :
    (gwSub Ob hfin).toGroupoidStr.π α = (gwSub Ob hfin).toGroupoidStr.π β ↔
      Nonempty (StableMap.Iso α.1 β.1) :=
  (GroupoidStr.π_eq_π_iff _).trans (g1yf_isomorphic_iff hfin α β)

/-- The automorphism group in the full subcategory is the set of automorphisms of the stable map. -/
def g1yf_isotropyEquiv (α : (gwSub Ob hfin).Obj) :
    (gwSub Ob hfin).toGroupoidStr.Isotropy α ≃ StableMap.Iso α.1 α.1 :=
  (Equiv.ofBijective (fun f : StableMap.Iso α.1 α.1 =>
    (⟨⟨⟨α.1, α.1, f⟩, α.2, α.2⟩, rfl, rfl⟩ : (gwSub Ob hfin).toGroupoidStr.Isotropy α))
    ⟨fun f g h => by
      have h1 := congrArg (fun i : (gwSub Ob hfin).toGroupoidStr.Isotropy α => i.val.1) h
      exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)).2,
    fun i => by
      obtain ⟨⟨⟨α', β', f⟩, hm⟩, h1, h2⟩ := i
      have e1 : α' = α.1 := congrArg Subtype.val h1
      have e2 : β' = α.1 := congrArg Subtype.val h2
      subst e1 e2
      exact ⟨f, rfl⟩⟩).symm

variable {κ : Type*} {Φ : κ → (gwSub Ob hfin).Uniformizer}

/-- **Shapes from the domains**: spaces `B_i` of surfaces such that the chart `i` contains every
object of `Ob` whose domain is isomorphic to a member of `B_i`; the relation is the isomorphism of
the surfaces. -/
def g1yfShape (B : κ → Type) [∀ i, TopologicalSpace (B i)] (sh : ∀ i, (Φ i).O → B i)
    (hc : ∀ i, Continuous (sh i)) (surf : ∀ i, B i → NodalSurface m)
    (hdom : ∀ i q, Nonempty ((surf i (sh i q)).Iso ((Φ i).obj q).1.dom))
    (hover : ∀ i b (α : (gwSub Ob hfin).Obj), Nonempty ((surf i b).Iso α.1.dom) →
      ∃ q, sh i q = b ∧ Nonempty (StableMap.Iso ((Φ i).obj q).1 α.1)) : G1ycShape Φ where
  B := B
  sh := sh
  sh_cont := hc
  R i j b b' := Nonempty ((surf i b).Iso (surf j b'))
  R_of_iso i j q q' h := by
    obtain ⟨f⟩ := (g1yf_isomorphic_iff hfin _ _).1 h
    exact ⟨((hdom i q).some.trans f.φ).trans (hdom j q').some.symm⟩
  exists_over i j b q' h := by
    obtain ⟨q, hq, hf⟩ := hover i b ((Φ j).obj q') ⟨h.some.trans (hdom j q').some⟩
    exact ⟨q, hq, (g1yf_isomorphic_iff hfin _ _).2 hf⟩

end Sub

/-! ## 2. The set of objects -/

section Ob

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ)

/-- **The objects**: the stable maps of class `(3, d)` with one marked point into `E / Λ` which are
null-homotopic and whose domain is isomorphic to the sphere with one self-node or to a torus
`T_τ`, `Re τ > 0`. -/
def g1yfOb : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d) :=
  {α | G1ydNull L α.dom α.u ∧
    (Nonempty (sphereNode.Iso α.dom) ∨ ∃ τ : G1ybSh, Nonempty ((g1yb_surf τ).Iso α.dom))}

variable {L hsq hskew d}

/-- **`Ob` is closed under isomorphisms.** -/
theorem g1yfOb_iso {α β : StableMap (torusOmega L J₀ hsq hskew) 1 3 d}
    (hα : α ∈ g1yfOb L hsq hskew d) (f : StableMap.Iso α β) : β ∈ g1yfOb L hsq hskew d :=
  ⟨g1ydNull_iso f hα.1, hα.2.imp (fun ⟨g⟩ => ⟨g.trans f.φ⟩) fun ⟨τ, ⟨g⟩⟩ => ⟨τ, ⟨g.trans f.φ⟩⟩⟩

/-- **The null-homotopic maps on the glued tori `S_a`, `0 < |a| < 1/2`, are in `Ob`.** -/
theorem g1yfOb_glued {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d}
    (hα : G1ydNull L α.dom α.u) {a : ℂ} (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2)
    (f : (gwIsoT_surf h0 h).Iso α.dom) : α ∈ g1yfOb L hsq hskew d :=
  ⟨hα, Or.inr ⟨g1yb_sa a, ⟨(g1yb_isoSa h0 h).symm.trans f⟩⟩⟩

lemma g1yf_finite_dom {X Y : NodalSurface 1} (f : X.Iso Y) (h : Finite (X.Iso X)) :
    Finite (Y.Iso Y) := by
  refine Finite.of_injective (fun g : Y.Iso Y => (f.trans g).trans f.symm) fun g g' hg => ?_
  refine NodalSurface.Iso.ext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, f.φ x = y := ⟨f.φ.symm y, f.φ.apply_symm_apply y⟩
  have h1 := congrArg (fun i : X.Iso X => f.φ (i.φ x)) hg
  exact ((f.φ.apply_symm_apply _).symm.trans h1).trans (f.φ.apply_symm_apply _)

/-- **The sets of isomorphisms between the objects are finite.** -/
theorem g1yfOb_finite : ∀ α ∈ g1yfOb L hsq hskew d, ∀ β ∈ g1yfOb L hsq hskew d,
    Finite (StableMap.Iso α β) := by
  intro α hα β _
  refine g1ye_finite_iso_of_aut ?_
  have : Finite (α.dom.Iso α.dom) := by
    rcases hα.2 with ⟨⟨f⟩⟩ | ⟨τ, ⟨f⟩⟩
    · exact g1yf_finite_dom f g1yf_sphere_finite
    · exact g1yf_finite_dom f (g1yb_finite_iso τ τ)
  exact Finite.of_injective (fun f : StableMap.Iso α α => f.φ) fun f g h =>
    StableMap.Iso.ext fun y => congrArg (fun φ : α.dom.Iso α.dom => φ.φ y) h

end Ob

/-! ## 3. The family -/

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1

theorem g1yf_na_lt (z : G1ydNO L S j hD hF hδ0 hβ) : ‖NA z‖ < gwIsoKP_a1 A hF := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  rw [g1ydNa_mk]
  exact x.down.2.1

/-- **The domain of the object `(a, [v])`** of the node chart is `S_a`, the nodal sphere for
`a = 0`. -/
theorem g1yf_node_dom (z : G1ydNO L S j hD hF hδ0 hβ) :
    Nonempty ((g1yf_nd (NA z) (gwIsoKP_a1_half hF
      (g1yf_na_lt L S j hD hF hδ0 hβ z))).Iso (NOb z).dom) := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  have key : ∀ (a : ℂ) (h : ‖a‖ < 1 / 2), a = x.down.1.1 →
      Nonempty ((g1yf_nd a h).Iso (NOb (g1ydNP L S j hD hF hδ0 hβ x)).dom) := by
    rintro a h rfl
    by_cases hz : x.down.1.1 = 0
    · rw [g1yf_nd_zero h hz, g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 hδ hβ x hz]
      exact ⟨NodalSurface.Iso.refl _⟩
    · rw [g1yf_nd_ne h hz, g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 hδ hβ x hz]
      exact ⟨NodalSurface.Iso.refl _⟩
  exact key _ _ (g1ydNa_mk L S j hD hF hδ0 hβ x)

/-- **The node chart contains every null-homotopic stable map on `S_a`, `|a| < a₁`**, the nodal
sphere included. -/
theorem g1yf_node_over {a : ℂ} (ha : ‖a‖ < gwIsoKP_a1 A hF)
    (α : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0)) (hα : G1ydNull L α.dom α.u)
    (f : Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF ha)).Iso α.dom)) :
    ∃ z, NA z = a ∧ Nonempty (StableMap.Iso (NOb z) α) := by
  obtain ⟨f⟩ := f
  by_cases hz : a = 0
  · subst hz
    rw [g1yf_nd_zero _ rfl] at f
    exact g1ydN_cover_sphere L hsq hskew S j hD hS hF hδ0 hδ hβ α f hα
  · rw [g1yf_nd_ne _ hz] at f
    exact g1ydN_cover_torus L hsq hskew S j hD hS hF hδ0 hδ hβ hz ha α f hα

/-- The objects of the node chart are in `Ob`. -/
theorem g1yf_node_mem : range NOb ⊆ g1yfOb L hsq hskew (δ 0) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨g1ydNObj_null L hsq hskew S j hD hS hF hδ0 hδ hβ z, ?_⟩
  obtain ⟨f⟩ := g1yf_node_dom L hsq hskew S j hD hS hF hδ0 hδ hβ z
  by_cases hz : NA z = 0
  · rw [g1yf_nd_zero _ hz] at f
    exact Or.inl ⟨f⟩
  · rw [g1yf_nd_ne _ hz] at f
    exact Or.inr ⟨_, ⟨(g1yb_isoSa hz _).symm.trans f⟩⟩

/-- The objects of the torus charts are in `Ob`. -/
theorem g1yf_tor_mem (z : (TF).Z) : (TF).Psi hsq hskew (δ 0) z ∈ g1yfOb L hsq hskew (δ 0) :=
  ⟨⟨(TF).F z, g1ya_Hk_continuous ((TF).F_mem z), rfl, fun _ _ h => absurd h (notMem_empty _)⟩,
    Or.inr ⟨(TF).sh z, ⟨NodalSurface.Iso.refl _⟩⟩⟩

/-- **The torus family contains every null-homotopic stable map on `T_τ`.** -/
theorem g1yf_tor_over {τ : G1ybSh} (α : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))
    (hα : G1ydNull L α.dom α.u) (f : Nonempty ((g1yb_surf τ).Iso α.dom)) :
    ∃ z : (TF).Z, (TF).sh z = τ ∧ Nonempty (StableMap.Iso ((TF).Psi hsq hskew (δ 0) z) α) := by
  obtain ⟨f⟩ := f
  have hn : α.dom.nodes = ∅ := g1yf_nodes_eq_empty f.symm rfl
  obtain ⟨z, hz, ⟨g⟩⟩ := g1ye_torFam_iso L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 f.symm
    ((g1ydNull_iff_nullhomotopic hn α.continuous).1 hα)
  exact ⟨z, hz, ⟨g.symm⟩⟩

variable {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))

/-- **The family**: the node chart over `|a| < a₁` and the torus charts over the slices `D_i`, for
the full subcategory on `Ob`. -/
def g1yfCharts : Option ι → (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).Uniformizer :=
  g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite hsl
    (g1yf_node_mem L hsq hskew S j hD hS hF hδ0 hδ hβ)
    fun _ z _ => g1yf_tor_mem L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 z

/-- The multiplier at the marked point as an invariant of the family. -/
def g1yfInv : G1ycInv (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) ℂˣ :=
  g1yeChartsInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite hsl
    (g1yf_node_mem L hsq hskew S j hD hS hF hδ0 hδ hβ)
    fun _ z _ => g1yf_tor_mem L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 z

/-- The spaces of shapes: `{|a| < a₁}` for the node chart, `D_i` for the torus charts. -/
def G1yfB (hF : gwIsoKI_Far A) (D : ι → Set G1ybSh) : Option ι → Type
  | none => {a : ℂ // ‖a‖ < gwIsoKP_a1 A hF}
  | some i => D i

instance g1yfB_top (i : Option ι) : TopologicalSpace (G1yfB hF D i) :=
  match i with
  | none => inferInstanceAs (TopologicalSpace {a : ℂ // ‖a‖ < gwIsoKP_a1 A hF})
  | some i => inferInstanceAs (TopologicalSpace (D i))

/-- The surface of a shape. -/
def g1yfSurf : ∀ i : Option ι, G1yfB hF D i → NodalSurface 1
  | none, a => g1yf_nd a.1 (gwIsoKP_a1_half hF a.2)
  | some _, τ => g1yb_surf τ.1

/-- The shape of a point of a chart. -/
def g1yfSh : ∀ i : Option ι,
    (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl i).O → G1yfB hF D i
  | none, z => ⟨NA z, g1yf_na_lt L S j hD hF hδ0 hβ z⟩
  | some _, z => ⟨(TF).sh z.1, z.2⟩

theorem g1yfSh_cont : ∀ i : Option ι,
    Continuous (g1yfSh L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl i)
  | none => (g1ydNa_continuous L S j hD hF hδ0 hβ).subtype_mk _
  | some _ => ((TF).sh_cont.comp continuous_subtype_val).subtype_mk _

/-- **The shapes of the family.** -/
def g1yfChartsShape : G1ycShape (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) :=
  g1yfShape g1yfOb_finite (G1yfB hF D)
    (g1yfSh L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)
    (g1yfSh_cont L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) (g1yfSurf hF)
    (fun i => match i with
      | none => fun z => g1yf_node_dom L hsq hskew S j hD hS hF hδ0 hδ hβ z
      | some _ => fun _ => ⟨NodalSurface.Iso.refl _⟩)
    (fun i => match i with
      | none => fun a α h => by
          obtain ⟨z, hz, hf⟩ :=
            g1yf_node_over L hsq hskew S j hD hS hF hδ0 hδ hβ a.2 α.1 α.2.1 h
          exact ⟨z, Subtype.ext hz, hf⟩
      | some i => fun τ α h => by
          obtain ⟨z, hz, hf⟩ :=
            g1yf_tor_over L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 α.1 α.2.1 h
          exact ⟨⟨z, by change (TF).sh z ∈ D i; rw [hz]; exact τ.2⟩, Subtype.ext hz, hf⟩)

include hsl in
theorem g1yfB_locallyCompact : ∀ i : Option ι, LocallyCompactSpace (G1yfB hF D i)
  | none => (isOpen_lt continuous_norm continuous_const :
      IsOpen {a : ℂ | ‖a‖ < gwIsoKP_a1 A hF}).locallyCompactSpace
  | some i => (hsl i).isOpen.locallyCompactSpace

theorem g1yfB_firstCountable : ∀ i : Option ι, FirstCountableTopology (G1yfB hF D i)
  | none => inferInstanceAs (FirstCountableTopology {a : ℂ // ‖a‖ < gwIsoKP_a1 A hF})
  | some i => inferInstanceAs (FirstCountableTopology (D i))

/-- **Isomorphism of the domains is a closed relation between the shapes** of two charts, across
the nodal sphere. -/
theorem g1yf_rel_isClosed (i i' : Option ι) :
    IsClosed {p : G1yfB hF D i × G1yfB hF D i' |
      Nonempty ((g1yfSurf hF i p.1).Iso (g1yfSurf hF i' p.2))} := by
  have := g1yfB_firstCountable (D := D) hF i
  have := g1yfB_firstCountable (D := D) hF i'
  refine IsSeqClosed.isClosed fun x p hx hp => ?_
  have h1 := (continuous_fst.tendsto p).comp hp
  have h2 := (continuous_snd.tendsto p).comp hp
  rcases i with _ | i <;> rcases i' with _ | i'
  · exact g1yf_nd_nd_lim _ _ _ _ ((continuous_subtype_val.tendsto _).comp h1)
      ((continuous_subtype_val.tendsto _).comp h2) hx
  · exact g1yf_nd_tor_lim _ _ ((continuous_subtype_val.tendsto _).comp h1)
      ((continuous_subtype_val.tendsto _).comp h2) hx
  · obtain ⟨f⟩ := g1yf_nd_tor_lim _ (gwIsoKP_a1_half hF p.2.2)
      ((continuous_subtype_val.tendsto _).comp h2)
      ((continuous_subtype_val.tendsto _).comp h1) fun k => let ⟨f⟩ := hx k; ⟨f.symm⟩
    exact ⟨f.symm⟩
  · exact g1yf_tor_tor_lim ((continuous_subtype_val.tendsto _).comp h1)
      ((continuous_subtype_val.tendsto _).comp h2) hx

/-- **The closure condition for the family**: a neighbourhood with compact closure in the space of
shapes of the chart serves for all targets. -/
theorem g1yfCharts_closed :
    G1ycClosed (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) := by
  let SS := g1yfChartsShape L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl
  have : ∀ i, WeaklyLocallyCompactSpace (SS.B i) := fun i =>
    haveI : LocallyCompactSpace (SS.B i) := g1yfB_locallyCompact hF hsl i
    inferInstance
  exact SS.closed fun i i' => g1yf_rel_isClosed hF i i'

/-- **The covering**: if every torus `T_τ` is isomorphic to a torus with shape in one of the slices
or to an `S_a`, `0 < |a| < a₁`, then every object is isomorphic to an object of a chart. -/
theorem g1yfCharts_cov
    (hcov : ∀ τ : G1ybSh, (∃ i, ∃ τ' ∈ D i, Nonempty ((g1yb_surf τ).Iso (g1yb_surf τ'))) ∨
      ∃ (a : ℂ) (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2), ‖a‖ < gwIsoKP_a1 A hF ∧
        Nonempty ((g1yb_surf τ).Iso (gwIsoT_surf h0 h))) :
    G1ycCov (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) := by
  have node : ∀ (α : (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).Obj) {a : ℂ}
      (ha : ‖a‖ < gwIsoKP_a1 A hF),
      Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF ha)).Iso α.1.dom) → ∃ i q,
        (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).toGroupoidStr.Isomorphic α
          ((g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl i).obj q) := by
    intro α a ha h
    obtain ⟨z, -, ⟨f⟩⟩ := g1yf_node_over L hsq hskew S j hD hS hF hδ0 hδ hβ ha α.1 α.2.1 h
    exact ⟨none, z, (g1yf_isomorphic_iff _ _ _).2 ⟨f.symm⟩⟩
  intro α
  rcases α.2.2 with ⟨⟨f⟩⟩ | ⟨τ, ⟨f⟩⟩
  · refine node α (a := 0) (by rw [norm_zero]; exact gwIsoKP_a1_pos hF) ?_
    rw [g1yf_nd_zero _ rfl]
    exact ⟨f⟩
  · rcases hcov τ with ⟨i, τ', hτ', ⟨g⟩⟩ | ⟨a, ha0, h, ha, ⟨g⟩⟩
    · obtain ⟨z, hz, ⟨e⟩⟩ := g1yf_tor_over L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 α.1 α.2.1
        ⟨g.symm.trans f⟩
      exact ⟨some i, ⟨z, by change (TF).sh z ∈ D i; rw [hz]; exact hτ'⟩,
        (g1yf_isomorphic_iff _ _ _).2 ⟨e.symm⟩⟩
    · refine node α ha ?_
      rw [g1yf_nd_ne _ ha0]
      exact ⟨g.symm.trans f⟩

/-- **The conditions `G1ycData` for the family**, for `E ≠ 0` and finitely many slices which meet
all tori not isomorphic to an `S_a`, `0 < |a| < a₁`. -/
theorem g1yf_data [Nontrivial E] [Finite ι]
    (hcov : ∀ τ : G1ybSh, (∃ i, ∃ τ' ∈ D i, Nonempty ((g1yb_surf τ).Iso (g1yb_surf τ'))) ∨
      ∃ (a : ℂ) (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2), ‖a‖ < gwIsoKP_a1 A hF ∧
        Nonempty ((g1yb_surf τ).Iso (gwIsoT_surf h0 h))) :
    G1ycData (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)
      (g1yfInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) :=
  g1yeCharts_data L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite hsl _ _
    (g1yfCharts_cov L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hcov)
    (g1yfCharts_closed L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)

end Family

/-- **Finitely many slices** as needed for the covering, for every `r > 0`. -/
theorem g1yf_exists_slices {r : ℝ} (hr : 0 < r) :
    ∃ (ι : Type) (_ : Finite ι) (τ₀ : ι → G1ybSh) (D : ι → Set G1ybSh),
      (∀ i, G1ybIsSlice (τ₀ i) (D i)) ∧
      ∀ τ : G1ybSh, (∃ i, ∃ τ' ∈ D i, Nonempty ((g1yb_surf τ).Iso (g1yb_surf τ'))) ∨
        ∃ (a : ℂ) (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2), ‖a‖ < r ∧
          Nonempty ((g1yb_surf τ).Iso (gwIsoT_surf h0 h)) := by
  obtain ⟨s, D, D', hD, hs⟩ := g1yb_finite_cover hr
  refine ⟨s, inferInstance, fun i => i.1, fun i => D i.1, fun i => (hD i.1).1, fun τ => ?_⟩
  rcases hs τ with ⟨τ₀, h0, τ', hτ', hf⟩ | h
  · exact Or.inl ⟨⟨τ₀, h0⟩, τ', (hD τ₀).2.2.2.2 (subset_closure hτ'), hf⟩
  · exact Or.inr h

end GWMemoir
