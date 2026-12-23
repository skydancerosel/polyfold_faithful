import GWMemoir.G1YE2
import GWMemoir.GwIsoLenUnif

/-!
# Families of maps of tori into `E / Λ`, and the uniformizers over the slices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9 and 3.11
(pp. 67–68) and Proposition 3.12, for the smooth tori with one marked point `T_τ`, `Re τ > 0`, and
maps into `Q = E / Λ` which lift to `E`.

* **`G1yeFam L`**: an M-polyfold `Z` with an action of `SL₂(ℤ)` by sc-smooth maps, an equivariant
  continuous map `sh : Z → {Re τ > 0}` and maps `F_z ∈ H³(S¹ × S¹, E)` with
  `F_{A z} ∘ A = F_z` modulo `Λ`, such that `z` is determined by `sh z` and `π_Λ ∘ F_z`.  The
  torus chart `{(τ, [w])}` is of this kind (`GWMemoir.G1YE5`).
* `G1yeFam.Psi`: `Ψ(z) = (T_{sh z}, 0, π_Λ ∘ F_z)`; **`G1yeFam.Psi_injective`**.
* `G1yeFam.mor`: `Ψ(A, z) : Ψ(z) → Ψ(A z)`, with `mor_mul`, `mor_one`, `mor_inj`.
* **`G1yeFam.full_aux`**: every isomorphism `Ψ(z) → Ψ(z')` is `Ψ(A, z)` for some `A ∈ SL₂(ℤ)`,
  with `z' = A z`.
* **`G1yeFam.unif`**: for a slice `D` at `τ₀` (`G1ybIsSlice`) with the finite stabilizer
  `G ⊂ SL₂(ℤ)`, the uniformizer `Ψ : G ⋉ {z : sh z ∈ D} → C`, `C` the full subcategory of the
  stable maps on any set `Ob` which contains the image.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. Morphisms of stable maps with a common source -/

section Sigma

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

/-- Two morphisms out of `α` are equal when their targets agree and their domain maps agree. -/
lemma g1ye_sigma_eq {α β β' : StableMap om m k d} (f : StableMap.Iso α β)
    (f' : StableMap.Iso α β') (h : β = β') (hφ : ∀ y, HEq (f.φ.φ y) (f'.φ.φ y)) :
    (⟨α, β, f⟩ : GWMor om m k d) = ⟨α, β', f'⟩ := by
  subst h
  obtain rfl : f = f' := StableMap.Iso.ext fun y => eq_of_heq (hφ y)
  rfl

/-- Equal morphisms out of `α` have equal domain maps. -/
lemma g1ye_sigma_heq {α β β' : StableMap om m k d} {f : StableMap.Iso α β}
    {f' : StableMap.Iso α β'} (h : (⟨α, β, f⟩ : GWMor om m k d) = ⟨α, β', f'⟩) (y : α.dom.S) :
    HEq (f.φ.φ y) (f'.φ.φ y) := by
  have hb : β = β' := congrArg (fun φ : GWMor om m k d => φ.2.1) h
  subst hb
  have h1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  rw [h2]

/-- The composition of a full subcategory of stable maps on composable morphisms. -/
lemma g1ye_fullSub_comp {Ob : Set (StableMap om m k d)}
    (φ ψ : (gwGroupoid om m k d).morOn Ob) (h : φ.1.1 = ψ.1.2.1) :
    (((gwGroupoid om m k d).fullSub Ob).comp φ ψ).1 = GWMor.comp φ.1 ψ.1 := by
  simp only [GroupoidStr.fullSub]
  rw [dif_pos (show (gwGroupoid om m k d).src φ.1 = (gwGroupoid om m k d).tgt ψ.1 from h)]
  rfl

end Sigma

section SigmaMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E}
  {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)} {d : ℝ}
variable {τ τ₁ τ₂ : G1ybSh} {f f₁ f₂ : G1yaT → E} {hf : f ∈ g1ya_Hk E 3}
  {hf₁ : f₁ ∈ g1ya_Hk E 3} {hf₂ : f₂ ∈ g1ya_Hk E 3}

/-- The isomorphisms of the same matrix, with equal targets, are equal as morphisms. -/
lemma g1ye_isoA_sigma {A B : SL2} (hA : A • τ = τ₁) (hB : B • τ = τ₂)
    (h₁ : ∀ x, torusPi L (f₁ (g1yb_sl A x)) = torusPi L (f x))
    (h₂ : ∀ x, torusPi L (f₂ (g1yb_sl B x)) = torusPi L (f x)) (hAB : A = B)
    (h : g1ye_map L hsq hskew d τ₁ f₁ hf₁ = g1ye_map L hsq hskew d τ₂ f₂ hf₂) :
    (⟨_, _, g1ye_isoA L hsq hskew d hf hf₁ A hA h₁⟩ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d) =
      ⟨_, _, g1ye_isoA L hsq hskew d hf hf₂ B hB h₂⟩ := by
  subst hAB
  obtain rfl : τ₁ = τ₂ := hA.symm.trans hB
  exact g1ye_sigma_eq _ _ h fun x => HEq.rfl

/-- The matrix of an isomorphism is determined by the morphism. -/
lemma g1ye_isoA_sigma_inj {A B : SL2} (hA : A • τ = τ₁) (hB : B • τ = τ₂)
    (h₁ : ∀ x, torusPi L (f₁ (g1yb_sl A x)) = torusPi L (f x))
    (h₂ : ∀ x, torusPi L (f₂ (g1yb_sl B x)) = torusPi L (f x))
    (h : (⟨_, _, g1ye_isoA L hsq hskew d hf hf₁ A hA h₁⟩ :
        GWMor (torusOmega L J₀ hsq hskew) 1 3 d) =
      ⟨_, _, g1ye_isoA L hsq hskew d hf hf₂ B hB h₂⟩) : A = B := by
  obtain rfl : τ₁ = τ₂ := g1ye_surf_injective
    (congrArg (fun φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d => φ.2.1.dom) h)
  exact g1yb_iso_injective hA hB (NodalSurface.Iso.ext fun x => eq_of_heq (g1ye_sigma_heq h x))

lemma g1ye_isoA_trans {A B : SL2} (hA : A • τ = τ₁) (hB : B • τ₁ = τ₂)
    (h₁ : ∀ x, torusPi L (f₁ (g1yb_sl A x)) = torusPi L (f x))
    (h₂ : ∀ x, torusPi L (f₂ (g1yb_sl B x)) = torusPi L (f₁ x)) :
    (g1ye_isoA L hsq hskew d hf hf₁ A hA h₁).trans (g1ye_isoA L hsq hskew d hf₁ hf₂ B hB h₂) =
      g1ye_isoA L hsq hskew d hf hf₂ (B * A) (by rw [mul_smul, hA, hB])
        (fun x => by rw [g1yb_sl_mul, h₂, h₁]) :=
  StableMap.Iso.ext fun x => (g1yb_sl_mul B A x).symm

lemma g1ye_isoA_refl : StableMap.Iso.refl (g1ye_map L hsq hskew d τ f hf) =
    g1ye_isoA L hsq hskew d hf hf 1 (one_smul SL2 τ) (fun x => by rw [g1yb_sl_one]) :=
  StableMap.Iso.ext fun x => (g1yb_sl_one x).symm

end SigmaMap


/-! ## 2. Families over the shapes -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A family of maps of tori into `E / Λ`** with an action of `SL₂(ℤ)`. -/
structure G1yeFam (L : TorusLattice E) where
  /-- The parameter space. -/
  Z : Type 1
  [topZ : TopologicalSpace Z]
  [t2Z : T2Space Z]
  [paraZ : ParacompactSpace Z]
  /-- Its M-polyfold structure. -/
  P : MPolyfold Z
  [act : MulAction SL2 Z]
  smooth : ∀ M : SL2, P.IsScSmoothMap P fun z => M • z
  /-- The shape of the torus. -/
  sh : Z → G1ybSh
  sh_cont : Continuous sh
  sh_smul : ∀ (M : SL2) (z : Z), sh (M • z) = M • sh z
  /-- The lift of the map. -/
  F : Z → G1yaT → E
  F_mem : ∀ z, F z ∈ g1ya_Hk E 3
  F_smul : ∀ (M : SL2) (z : Z) (x : G1yaT),
    torusPi L (F (M • z) (g1yb_sl M x)) = torusPi L (F z x)
  sep : ∀ z z' : Z, sh z = sh z' → (∀ x, torusPi L (F z' x) = torusPi L (F z x)) → z = z'

attribute [instance] G1yeFam.topZ G1yeFam.t2Z G1yeFam.paraZ G1yeFam.act

namespace G1yeFam

variable {L : TorusLattice E} (T : G1yeFam L)
variable {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ)

/-- **`Ψ(z) = (T_{sh z}, 0, π_Λ ∘ F_z)`.** -/
def Psi (z : T.Z) : StableMap (torusOmega L J₀ hsq hskew) 1 3 d :=
  g1ye_map L hsq hskew d (T.sh z) (T.F z) (T.F_mem z)

/-- **`Ψ` is injective.** -/
theorem Psi_injective : Injective (T.Psi hsq hskew d) := fun z z' h => by
  obtain ⟨h1, l, hl, h2⟩ := (g1ye_map_eq_iff (T.F_mem z) (T.F_mem z')).1 h
  exact T.sep z z' h1 fun x => by rw [h2, g1ye_pi_add L hl]

/-- **The isomorphism `Ψ(M, z) : Ψ(z) → Ψ(M z)`**, the linear map `M` of `S¹ × S¹`. -/
def iso (M : SL2) (z : T.Z) :
    StableMap.Iso (T.Psi hsq hskew d z) (T.Psi hsq hskew d (M • z)) :=
  g1ye_isoA L hsq hskew d (T.F_mem z) (T.F_mem (M • z)) M (T.sh_smul M z).symm (T.F_smul M z)

theorem iso_φ (M : SL2) (z : T.Z) :
    (T.iso hsq hskew d M z).φ = g1yb_iso M (T.sh_smul M z).symm := rfl

theorem iso_apply (M : SL2) (z : T.Z) (x : G1yaT) :
    (T.iso hsq hskew d M z).φ.φ (show (g1yb_surf (T.sh z)).S from x) = g1yb_sl M x := rfl

/-- The morphism `Ψ(M, z)`. -/
def mor (M : SL2) (z : T.Z) : GWMor (torusOmega L J₀ hsq hskew) 1 3 d :=
  ⟨T.Psi hsq hskew d z, T.Psi hsq hskew d (M • z), T.iso hsq hskew d M z⟩

/-- **`Ψ(M N, z) = Ψ(M, N z) ∘ Ψ(N, z)`.** -/
theorem mor_mul (M N : SL2) (z : T.Z) : T.mor hsq hskew d (M * N) z =
    GWMor.comp (T.mor hsq hskew d M (N • z)) (T.mor hsq hskew d N z) := by
  refine Eq.trans ?_ (GWMor.comp_mk _ _).symm
  have e := g1ye_isoA_trans (hsq := hsq) (hskew := hskew) (d := d) (hf := T.F_mem z)
    (hf₁ := T.F_mem (N • z)) (hf₂ := T.F_mem (M • N • z)) (T.sh_smul N z).symm
    (T.sh_smul M (N • z)).symm (T.F_smul N z) (T.F_smul M (N • z))
  refine Eq.trans ?_ (congrArg (fun i : StableMap.Iso (T.Psi hsq hskew d z)
    (T.Psi hsq hskew d (M • N • z)) => (⟨_, _, i⟩ : GWMor _ 1 3 d)) e.symm)
  exact g1ye_isoA_sigma _ _ _ _ rfl (congrArg (T.Psi hsq hskew d) (mul_smul M N z))

/-- **`Ψ(1, z)` is the identity.** -/
theorem mor_one (z : T.Z) : T.mor hsq hskew d 1 z =
    ⟨T.Psi hsq hskew d z, T.Psi hsq hskew d z, StableMap.Iso.refl (T.Psi hsq hskew d z)⟩ := by
  rw [Psi, g1ye_isoA_refl]
  exact g1ye_isoA_sigma _ _ _ _ rfl (congrArg (T.Psi hsq hskew d) (one_smul SL2 z))

/-- **The isomorphisms are determined by their matrices.** -/
theorem mor_inj {M N : SL2} {z : T.Z} (h : T.mor hsq hskew d M z = T.mor hsq hskew d N z) :
    M = N := g1ye_isoA_sigma_inj _ _ _ _ h

/-- **Every isomorphism `Ψ(z) → Ψ(z')` is `Ψ(M, z)` for some `M ∈ SL₂(ℤ)`, and `z' = M z`.** -/
theorem full_aux (z z' : T.Z) {α α' : StableMap (torusOmega L J₀ hsq hskew) 1 3 d}
    (f : StableMap.Iso α α') (hα : α = T.Psi hsq hskew d z) (hα' : α' = T.Psi hsq hskew d z') :
    ∃ M : SL2, M • z = z' ∧ T.mor hsq hskew d M z = ⟨α, α', f⟩ := by
  subst hα hα'
  obtain ⟨M, hM, h, hf⟩ := g1ye_iso_classify (hf := T.F_mem z) (hf' := T.F_mem z') f
  have hz : M • z = z' := T.sep _ _ ((T.sh_smul M z).trans hM) fun x => by
    have h1 := h (g1yb_sl M⁻¹ x)
    have h2 := T.F_smul M z (g1yb_sl M⁻¹ x)
    rw [← g1yb_sl_mul, mul_inv_cancel, g1yb_sl_one] at h1 h2
    exact h1.trans h2.symm
  refine ⟨M, hz, ?_⟩
  rw [hf]
  exact g1ye_isoA_sigma _ _ _ _ rfl (congrArg (T.Psi hsq hskew d) hz)

/-- **The stable maps `Ψ(z)` over `τ`**: a stable map whose domain is isomorphic to `T_τ` and which
has a continuous lift `f` to `E` is isomorphic to `Ψ(z)` if `z` lies over `τ` and `F_z` is the
lift. -/
theorem nonempty_iso {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d} {τ : G1ybSh}
    (φ : α.dom.Iso (g1yb_surf τ)) {f : α.dom.S → E} (hf : Continuous f)
    (h : ∀ x, α.u x = torusPi L (f x))
    (hT : ∀ f' ∈ g1ya_Hk E 3, ∃ z : T.Z, T.sh z = τ ∧ T.F z = f') :
    ∃ z : T.Z, T.sh z = τ ∧ Nonempty (StableMap.Iso α (T.Psi hsq hskew d z)) := by
  obtain ⟨f', hf', g, -, -⟩ := g1ye_exists_iso φ hf h
  obtain ⟨z, rfl, rfl⟩ := hT f' hf'
  exact ⟨z, rfl, ⟨g⟩⟩

theorem finite_iso (z z' : T.Z) :
    Finite (StableMap.Iso (T.Psi hsq hskew d z) (T.Psi hsq hskew d z')) := g1ye_finite_iso

/-! ## 3. The uniformizers over the slices -/

section Slice

variable {τ₀ : G1ybSh} {D : Set G1ybSh} (hD : G1ybIsSlice τ₀ D)

/-- The points over `D`. -/
def OD (D : Set G1ybSh) : Set T.Z := T.sh ⁻¹' D

include hD in
theorem isOpen_OD : IsOpen (T.OD D) := hD.isOpen.preimage T.sh_cont

instance : ParacompactSpace (T.OD D) := T.P.paracompactSpace_subtype _

/-- The stabilizer of `τ₀`, in `Type 1`. -/
abbrev GD (τ₀ : G1ybSh) : Type 1 := ULift.{1} (MulAction.stabilizer SL2 τ₀)

/-- The action of the stabilizer on the points over the slice. -/
@[reducible] def actD : MulAction (GD τ₀) (T.OD D) where
  smul g z := ⟨g.down.1 • z.1, by
    change T.sh (g.down.1 • z.1) ∈ D
    rw [T.sh_smul]
    exact hD.inv _ g.down.2 _ z.2⟩
  one_smul z := Subtype.ext (one_smul SL2 z.1)
  mul_smul g h z := Subtype.ext (mul_smul g.down.1 h.down.1 z.1)

theorem actD_smooth [Nonempty (T.OD D)] (g : GD τ₀) :
    letI := T.actD hD
    (T.P.restrictOpen (T.isOpen_OD hD)).IsScSmoothMap (T.P.restrictOpen (T.isOpen_OD hD))
      fun z : T.OD D => g • z := by
  let _ := T.actD hD
  have h1 : (T.P.restrictOpen (T.isOpen_OD hD)).IsScSmoothMap T.P
      fun z : T.OD D => g.down.1 • z.1 :=
    (T.smooth g.down.1).comp (MPolyfold.isScSmoothMap_subtypeVal (T.isOpen_OD hD))
  have h2 := MPolyfold.IsScSmoothOn.comp
    (MPolyfold.isScSmoothOn_openRetraction (P := T.P) (T.isOpen_OD hD)) h1
    fun z _ => (g • z).2
  have e : (fun z : T.OD D => g • z) =
      MPolyfold.openRetraction (T.OD D) ∘ fun z : T.OD D => g.down.1 • z.1 := funext fun z =>
    (MPolyfold.openRetraction_of_mem (g • z).2).symm
  rw [e]
  exact h2

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  (hOb : ∀ z, T.sh z ∈ D → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D)]

/-- The functor of the uniformizer. -/
def functorD : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation (GD τ₀) (T.OD D) _ (T.actD hD)) (gwSub Ob hfin).toGroupoidStr :=
  letI := T.actD hD
  { obj z := ⟨T.Psi hsq hskew d z.1, hOb z.1 z.2⟩
    mor p := ⟨T.mor hsq hskew d p.1.down.1 p.2.1, hOb p.2.1 p.2.2, hOb _ (p.1 • p.2).2⟩
    src_mor _ := rfl
    tgt_mor _ := rfl
    mor_comp := by
      rintro ⟨g, z⟩ ⟨h, z'⟩ (e : z = h • z')
      subst e
      refine Subtype.ext ((g1ye_fullSub_comp (Ob := Ob) _ _ rfl).trans ?_).symm
      exact (T.mor_mul hsq hskew d g.down.1 h.down.1 z'.1).symm
    mor_unit z := Subtype.ext (T.mor_one hsq hskew d z.1) }

/-- **The uniformizer over a slice** (Definition 3.9, Proposition 3.12): `O = {z : sh z ∈ D}`,
`G ⊂ SL₂(ℤ)` the stabilizer of `τ₀`, `Ψ(z) = (T_{sh z}, 0, π_Λ ∘ F_z)`; injective on objects, full
and faithful, into the full subcategory on every set `Ob` of stable maps containing the image. -/
def unif : (gwSub Ob hfin).Uniformizer where
  O := T.OD D
  P := T.P.restrictOpen (T.isOpen_OD hD)
  G := GD τ₀
  topG := ⊥
  discG := @DiscreteTopology.mk _ ⊥ rfl
  act := T.actD hD
  smooth_smul := T.actD_smooth hD
  functor := T.functorD hsq hskew d hD hfin hOb
  injective_obj z z' h := Subtype.ext (T.Psi_injective hsq hskew d (congrArg Subtype.val h))
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    obtain ⟨⟨α, α', f⟩, hm⟩ := φ
    obtain ⟨M, hz, hf⟩ := T.full_aux hsq hskew d z.1 z'.1 f
      (congrArg Subtype.val hs) (congrArg Subtype.val ht)
    have hM : M ∈ MulAction.stabilizer SL2 τ₀ := hD.sep M _ z.2 (by
      rw [← T.sh_smul, hz]
      exact z'.2)
    exact ⟨(ULift.up ⟨M, hM⟩, z), rfl, Subtype.ext hz, Subtype.ext hf⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 ?_
    rintro ⟨g, z⟩ ⟨g', z'⟩ hs - he
    obtain rfl : z = z' := hs
    have h := T.mor_inj hsq hskew d (congrArg Subtype.val he)
    exact Prod.ext (ULift.ext _ _ (Subtype.ext h)) rfl

local notation "UD" => T.unif hsq hskew d hD hfin hOb

theorem unif_obj (z : T.OD D) : ((UD).obj z).1 = T.Psi hsq hskew d z.1 := rfl

theorem unif_mor (g : GD τ₀) (z : T.OD D) :
    ((UD).mor (g, z)).1 = T.mor hsq hskew d g.down.1 z.1 := rfl

theorem unif_smul (g : (UD).G) (z : (UD).O) : (show T.OD D from g • z).1 =
    (show GD τ₀ from g).down.1 • (show T.OD D from z).1 := rfl

theorem unif_secondCountable (h : SecondCountableTopology T.Z) :
    SecondCountableTopology (UD).O := inferInstanceAs (SecondCountableTopology (T.OD D))

end Slice

end G1yeFam

end Fam

end GWMemoir
