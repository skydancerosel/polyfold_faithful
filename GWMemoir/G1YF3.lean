import GWMemoir.G1YF2

/-!
# The space `Z` of null-homotopic stable maps of genus `1` with one marked point into `E / Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6 and Theorem 1.7
(p. 8), for the stable maps of class `(3, δ₀)` with one marked point into the flat torus `E / Λ`,
which are null-homotopic, on the sphere with one self-node and on the tori `T_τ`, `Re τ > 0`.

* `G1yfPolyfold D`: the conclusions for a family `D : G1ycData Φ I`: the natural topology of the
  orbit space is second countable and metrizable, (ZHOU), effectiveness, a polyfold class, and the
  isotropy groups of the models and the stabilizers in the charts are the automorphism groups.
* **`g1yf_polyfold`**: the conclusions for the node chart over `|a| < a₁` and torus charts over
  finitely many slices; **`g1yf_exists`**: for every `E ≠ 0`, every lattice `Λ`, every compatible
  constant `J₀` and all weights `0 < δ₀ < δ₁ < …`, `δ₀ < 2π`, there are such a family and the
  auxiliary data; `g1yf_exists_std`: the same for `ℝ² / ℤ²`.
* **`g1yf_isotropy_tor`**: the automorphism group of a stable map on `T_τ` is the group of the
  `A ∈ SL₂(ℤ)` with `A τ = τ` and `u ∘ A = u`; `g1yf_isotropy_node`: the automorphisms on the nodal
  sphere are the identity, and the reflection `R` if `u ∘ R = u`.
* `g1yf_isotropy_even`: for `Re τ > 1` there are two automorphisms if `u(-x) = u(x)` and one if not;
  **`g1yf_card_const`**: the constant maps have automorphism groups of order `2` at the node and
  for `Re τ > 1`, `4` at `τ = 1` and `6` at `τ = √3/2 + i/2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff
open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The conclusions -/

section Concl

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer} {Λ : Type*} [Group Λ]
  [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ] {I : G1ycInv Φ Λ}

/-- **The polyfold structure on the orbit space `|C|`** given by a family of uniformizers: the
natural topology is second countable and metrizable, the construction has (ZHOU) and is effective,
there is a polyfold class, the isotropy group of a model at a point is the automorphism group of
the object, and every automorphism group is the stabilizer of a point of a chart. -/
def G1yfPolyfold (D : G1ycData Φ I) : Prop :=
  @SecondCountableTopology C.OrbitSpace ((basicOf (g1ycUC Φ) D.T).natTop D.hB) ∧
    ∃ (hm : @MetrizableSpace C.OrbitSpace ((basicOf (g1ycUC Φ) D.T).natTop D.hB)),
      (basicOf (g1ycUC Φ) D.T).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (g1ycUC Φ) D.T).toGCTOfMetrizable D.hB
        hm).toGroupoidStr.OrbitSpace) ∧
      (∀ (ι : Type 1) (Ψ : ι → (BasicConstruction.toPolyfoldConstruction hm).Unif)
        (x : (BasicConstruction.toPolyfoldConstruction hm).ModelObj Ψ),
        Nonempty (((BasicConstruction.toPolyfoldConstruction hm).modelEpGroupoid Ψ).Isotropy x ≃*
          C.toGroupoidStr.Isotropy (show C.Obj from (Ψ x.1).1.obj x.2))) ∧
      ∀ α : C.Obj, ∃ i q, C.toGroupoidStr.Isomorphic α ((Φ i).obj q) ∧
        Nonempty (MulAction.stabilizer (Φ i).G q ≃* C.toGroupoidStr.Isotropy α)

theorem g1yf_polyfold_of [Countable κ] (D : G1ycData Φ I) : G1yfPolyfold D :=
  ⟨D.h16 D.T, D.polyfold⟩

end Concl

/-! ## 2. The space `Z` -/

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
variable {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))

/-- **The polyfold structure on `Z`**: the orbit space of the null-homotopic stable maps of class
`(3, δ₀)` with one marked point into `E / Λ`, `E ≠ 0`, on the nodal sphere and the tori, with the
node chart over `|a| < a₁` and the torus charts over finitely many slices `D_i` which, together
with the `S_a`, `0 < |a| < a₁`, meet all isomorphism classes of tori. -/
theorem g1yf_polyfold [Nontrivial E] [Finite ι]
    (hcov : ∀ τ : G1ybSh, (∃ i, ∃ τ' ∈ D i, Nonempty ((g1yb_surf τ).Iso (g1yb_surf τ'))) ∨
      ∃ (a : ℂ) (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2), ‖a‖ < gwIsoKP_a1 A hF ∧
        Nonempty ((g1yb_surf τ).Iso (gwIsoT_surf h0 h))) :
    G1yfPolyfold (g1yf_data L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hcov) :=
  g1yf_polyfold_of _

end Family

/-- **The space `Z` has a polyfold structure**, and all hypotheses hold together: for every `E ≠ 0`,
every lattice `Λ` (cocompact or not), every constant compatible `J₀` and all weights
`0 < δ₀ < δ₁ < …` with `δ₀ < 2π` there are an atlas with symmetry, a neck, a cut-off function, a
reference value `c` and finitely many slices for which `g1yf_polyfold` applies. -/
theorem g1yf_exists {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
    (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
    {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : δ 0 < 2 * Real.pi) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A δ hδ0.le hmono) (hS : gwIso2_IsStd A)
      (hF : gwIsoKI_Far A) (β : ℝ → ℝ) (hβ : IsCutoff β) (c : ℂ) (hc0 : c ≠ 0)
      (hc1 : ‖c‖ < gwIsoKP_a1 A hF) (ι : Type) (_ : Finite ι) (τ₀ : ι → G1ybSh)
      (D : ι → Set G1ybSh) (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
      (hdata : G1ycData (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)
        (g1yfInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)), G1yfPolyfold hdata := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  obtain ⟨ι, hι, τ₀, D, hsl, hcov⟩ := g1yf_exists_slices (gwIsoKP_a1_pos hF)
  exact ⟨A, S, j, gwIsoKD_sectionsDense A δ hδ0.le hmono hF hS, hS, hF, _, isCutoff_stdCutoff, _,
    g1ya_ast_ne hF, g1ya_ast_lt hF, ι, hι, τ₀, D, hsl, _, g1yf_polyfold L hsq hskew S j _ hS hF hδ0
      hδ isCutoff_stdCutoff (g1ya_ast_ne hF) (g1ya_ast_lt hF) hsl hcov⟩

/-- **The case `ℝ² / ℤ²`** with `J₀(x, y) = (-y, x)` and the weights `nodeWeights`. -/
theorem g1yf_exists_std :
    ∃ (A : SectionAtlas (E := StdE 1) sphereNode (fun _ => (0 : StdE 1))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (β : ℝ → ℝ) (hβ : IsCutoff β) (c : ℂ)
      (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF) (ι : Type) (_ : Finite ι) (τ₀ : ι → G1ybSh)
      (D : ι → Set G1ybSh) (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
      (hdata : G1ycData (g1yfCharts (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) S j hD hS hF
          nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ hc0 hc1 hsl)
        (g1yfInv (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) S j hD hS hF
          nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ hc0 hc1 hsl)), G1yfPolyfold hdata :=
  g1yf_exists (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1 nodeWeights_spec.2.1
    (nodeWeights_spec.2.2 0)

/-! ## 3. The automorphism groups -/

section Aut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))

/-- The automorphisms of a stable map are the automorphisms `g` of a surface `X ≅ S` with
`u ∘ g = u`. -/
def g1yf_autEquiv {α : StableMap om 1 k d} {X : NodalSurface 1} (f : X.Iso α.dom) :
    StableMap.Iso α α ≃ {g : X.Iso X // ∀ x, α.u (f.φ (g.φ x)) = α.u (f.φ x)} where
  toFun h := ⟨(f.trans h.φ).trans f.symm, fun x =>
    (congrArg α.u (f.apply_symm_apply (h.φ.φ (f.φ x)))).trans (h.comm (f.φ x))⟩
  invFun g := ⟨(f.symm.trans g.1).trans f, fun y =>
    (g.2 (f.symm.φ y)).trans (congrArg α.u (f.apply_symm_apply y))⟩
  left_inv h := StableMap.Iso.ext fun y =>
    (f.apply_symm_apply _).trans (congrArg h.φ.φ (f.apply_symm_apply y))
  right_inv g := Subtype.ext (NodalSurface.Iso.ext fun x =>
    (f.symm_apply_apply _).trans (congrArg g.1.φ (f.symm_apply_apply x)))

/-- **The symmetries of a map on `T_τ`**: the `A ∈ SL₂(ℤ)` with `A τ = τ` and `u ∘ A = u`. -/
def g1yf_sym {α : StableMap om 1 k d} {τ : G1ybSh} (f : (g1yb_surf τ).Iso α.dom) :
    Subgroup (MulAction.stabilizer SL2 τ) where
  carrier := {A | ∀ x : G1ybTor τ, α.u (f.φ (g1yb_sl A.1 x : G1ybTor τ)) = α.u (f.φ x)}
  one_mem' x := congrArg (fun y : G1ybTor τ => α.u (f.φ y)) (g1yb_sl_one x)
  mul_mem' {A B} hA hB x :=
    (congrArg (fun y : G1ybTor τ => α.u (f.φ y)) (g1yb_sl_mul A.1 B.1 x)).trans
      ((hA _).trans (hB x))
  inv_mem' {A} hA x :=
    (hA (g1yb_sl (A.1⁻¹) x)).symm.trans (congrArg (fun y : G1ybTor τ => α.u (f.φ y))
      ((g1yb_sl_mul A.1 A.1⁻¹ x).symm.trans
        ((congrArg (fun M => g1yb_sl M x) (mul_inv_cancel A.1)).trans (g1yb_sl_one x))))

/-- **The automorphism group of a stable map on a torus `T_τ`** is the group of the `A ∈ SL₂(ℤ)`
with `A τ = τ` and `u ∘ A = u`. -/
theorem g1yf_isotropy_tor (α : (gwSub Ob hfin).Obj) {τ : G1ybSh}
    (f : (g1yb_surf τ).Iso α.1.dom) :
    Nonempty (g1yf_sym f ≃* (gwSub Ob hfin).toGroupoidStr.Isotropy α) := by
  let F : g1yf_sym f → StableMap.Iso α.1 α.1 := fun A =>
    (g1yf_autEquiv f).symm ⟨g1yb_autEquiv τ A.1, A.2⟩
  have hF : Bijective F := by
    refine (g1yf_autEquiv f).symm.bijective.comp ⟨fun A B h => ?_, fun g => ?_⟩
    · exact Subtype.ext ((g1yb_autEquiv τ).injective (congrArg Subtype.val h))
    · obtain ⟨A, hA⟩ := (g1yb_autEquiv τ).surjective g.1
      refine ⟨⟨A, fun x => ?_⟩, Subtype.ext hA⟩
      have := g.2 x
      rw [← hA] at this
      exact this
  let G : g1yf_sym f → (gwSub Ob hfin).toGroupoidStr.Isotropy α := fun A =>
    ⟨⟨⟨α.1, α.1, F A⟩, α.2, α.2⟩, rfl, rfl⟩
  have hG : Bijective G := by
    have e : G = (g1yf_isotropyEquiv hfin α).symm ∘ F := rfl
    rw [e]
    exact (g1yf_isotropyEquiv hfin α).symm.bijective.comp hF
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' G fun A B => ?_) hG⟩
  refine GroupoidStr.Isotropy.ext (Subtype.ext ?_)
  refine Eq.trans ?_ (g1ye_fullSub_comp (Ob := Ob) (G A).val (G B).val rfl).symm
  change (⟨α.1, α.1, F (A * B)⟩ : GWMor om 1 k d) = GWMor.comp ⟨α.1, α.1, F A⟩ ⟨α.1, α.1, F B⟩
  rw [GWMor.comp_mk]
  refine congrArg (fun i => (⟨α.1, α.1, i⟩ : GWMor om 1 k d)) (StableMap.Iso.ext fun y => ?_)
  change f.φ (g1yb_sl (A.1.1 * B.1.1) (f.symm.φ y) : G1ybTor τ) =
    f.φ (g1yb_sl A.1.1 (f.symm.φ (f.φ (g1yb_sl B.1.1 (f.symm.φ y) : G1ybTor τ))) : G1ybTor τ)
  exact congrArg (fun z : G1ybTor τ => f.φ z) ((g1yb_sl_mul A.1.1 B.1.1 (f.symm.φ y)).trans
    (congrArg (fun z : G1ybTor τ => (g1yb_sl A.1.1 z : G1ybTor τ))
      (f.symm_apply_apply (g1yb_sl B.1.1 (f.symm.φ y) : G1ybTor τ)).symm))

/-- The order of the isotropy group is the number of automorphisms of the stable map. -/
theorem g1yf_card_isotropy (α : (gwSub Ob hfin).Obj) :
    Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = Nat.card (StableMap.Iso α.1 α.1) :=
  Nat.card_congr (g1yf_isotropyEquiv hfin α)

/-- **A map on a torus with `Re τ > 1`** has two automorphisms if `u(-x) = u(x)`, and one if not. -/
theorem g1yf_isotropy_even (α : (gwSub Ob hfin).Obj) {τ : G1ybSh} (hτ : 1 < τ.1.re)
    (f : (g1yb_surf τ).Iso α.1.dom) :
    ((∀ x : G1ybTor τ, α.1.u (f.φ (-x : G1ybTor τ)) = α.1.u (f.φ x)) →
        Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = 2) ∧
      ((¬ ∀ x : G1ybTor τ, α.1.u (f.φ (-x : G1ybTor τ)) = α.1.u (f.φ x)) →
        Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = 1) := by
  obtain ⟨e⟩ := g1yf_isotropy_tor hfin α f
  rw [← Nat.card_congr e.toEquiv]
  let m : MulAction.stabilizer SL2 τ := ⟨-1, g1yb_neg_one_mem_stab τ⟩
  have hm : m ∈ g1yf_sym f ↔ ∀ x : G1ybTor τ, α.1.u (f.φ (-x : G1ybTor τ)) = α.1.u (f.φ x) :=
    forall_congr' fun x => by
      rw [show (g1yb_sl m.1 x : G1ybTor τ) = -x from g1yb_sl_neg_one x]
  have hc : ∀ B : MulAction.stabilizer SL2 τ, B = 1 ∨ B = m := fun B =>
    (g1yb_large_stab hτ (MulAction.mem_stabilizer_iff.1 B.2)).imp (fun h => Subtype.ext h)
      fun h => Subtype.ext h
  constructor
  · intro h
    have ht : g1yf_sym f = ⊤ := eq_top_iff.2 fun B _ => by
      rcases hc B with rfl | rfl
      exacts [one_mem _, hm.2 h]
    rw [ht, Subgroup.card_top, Nat.card_congr (g1yb_autEquiv τ), g1yf_neg_card hτ]
  · intro h
    have ht : g1yf_sym f = ⊥ := eq_bot_iff.2 fun B hB => by
      rcases hc B with rfl | rfl
      exacts [one_mem _, (h (hm.1 hB)).elim]
    rw [ht, Subgroup.card_bot]

/-- **The automorphisms of a stable map on the nodal sphere**: two if `u ∘ R = u` for the reflection
`R` which exchanges the nodal points and fixes the marked point, and one if not. -/
theorem g1yf_isotropy_node (α : (gwSub Ob hfin).Obj) (f : sphereNode.Iso α.1.dom) :
    ((∀ x : S2, α.1.u (f.φ (gwIso_R x)) = α.1.u (f.φ x)) →
        Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = 2) ∧
      ((¬ ∀ x : S2, α.1.u (f.φ (gwIso_R x)) = α.1.u (f.φ x)) →
        Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = 1) := by
  rw [g1yf_card_isotropy, Nat.card_congr (g1yf_autEquiv f)]
  constructor
  · intro h
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun g => ?_)).trans gwIso_sphereNode_card
    rcases gwIso_iso_cases g with rfl | rfl
    exacts [fun _ => rfl, h]
  · intro h
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun g g' => ?_⟩, ⟨⟨NodalSurface.Iso.refl _, fun _ => rfl⟩⟩⟩
    have key : ∀ g : {g : sphereNode.Iso sphereNode //
        ∀ x, α.1.u (f.φ (g.φ x)) = α.1.u (f.φ x)}, g.1 = NodalSurface.Iso.refl _ := fun g =>
      (gwIso_iso_cases g.1).resolve_right fun e => h fun x => by
        have := g.2 x
        rw [e] at this
        exact this
    exact Subtype.ext ((key g).trans (key g').symm)

/-- For a constant map the automorphisms are those of the domain. -/
theorem g1yf_card_of_const (α : (gwSub Ob hfin).Obj) {X : NodalSurface 1} (f : X.Iso α.1.dom)
    (h : ∀ x y, α.1.u x = α.1.u y) :
    Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = Nat.card (X.Iso X) := by
  rw [g1yf_card_isotropy, Nat.card_congr (g1yf_autEquiv f)]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun g x => h _ _)

/-- **The automorphism groups of the constant maps** have order `2` on the nodal sphere and on
`T_τ` for `Re τ > 1`, order `4` on `T_1` and order `6` on `T_τ`, `τ = √3/2 + i/2`. -/
theorem g1yf_card_const (α : (gwSub Ob hfin).Obj) (h : ∀ x y, α.1.u x = α.1.u y) :
    (Nonempty (sphereNode.Iso α.1.dom) →
        Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = 2) ∧
      (∀ τ : G1ybSh, 1 < τ.1.re → Nonempty ((g1yb_surf τ).Iso α.1.dom) →
        Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = 2) ∧
      (Nonempty ((g1yb_surf ⟨1, by simp⟩).Iso α.1.dom) →
        Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = 4) ∧
      (Nonempty ((g1yb_surf g1yb_rho).Iso α.1.dom) →
        Nat.card ((gwSub Ob hfin).toGroupoidStr.Isotropy α) = 6) :=
  ⟨fun ⟨f⟩ => (g1yf_card_of_const hfin α f h).trans gwIso_sphereNode_card,
    fun _ hτ ⟨f⟩ => (g1yf_card_of_const hfin α f h).trans (g1yf_neg_card hτ),
    fun ⟨f⟩ => (g1yf_card_of_const hfin α f h).trans g1yb_card_aut_one,
    fun ⟨f⟩ => (g1yf_card_of_const hfin α f h).trans g1yb_card_aut_rho⟩

end Aut

/-- **The constant maps on the nodal sphere and on every `T_τ` are objects.** -/
theorem g1yf_const_mem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
    (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ) :
    (∃ α ∈ g1yfOb L hsq hskew d, (∀ x y, α.u x = α.u y) ∧ Nonempty (sphereNode.Iso α.dom)) ∧
      ∀ τ : G1ybSh, ∃ α ∈ g1yfOb L hsq hskew d, (∀ x y, α.u x = α.u y) ∧
        Nonempty ((g1yb_surf τ).Iso α.dom) := by
  refine ⟨⟨nodalStableMap (torusOmega L J₀ hsq hskew) (torusPi L 0) 3 d,
    ⟨⟨fun _ => 0, continuous_const, rfl, fun _ _ _ => rfl⟩, Or.inl ⟨NodalSurface.Iso.refl _⟩⟩,
    fun _ _ => rfl, ⟨NodalSurface.Iso.refl _⟩⟩, fun τ => ?_⟩
  exact ⟨g1ye_map L hsq hskew d τ (fun _ => 0) (g1ye_const_mem 3 0),
    ⟨⟨fun _ => 0, continuous_const, rfl, fun _ _ _ => rfl⟩, Or.inr ⟨τ, ⟨NodalSurface.Iso.refl _⟩⟩⟩,
    fun _ _ => rfl, ⟨NodalSurface.Iso.refl _⟩⟩

end GWMemoir
