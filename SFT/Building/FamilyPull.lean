import SFT.Building.MultiIso
import GWMemoir.General.StabilizationMapFamily
import GWMemoir.General.DomainFamilyUniformizing
import GWMemoir.General.DomainFamilyPksUnique
import GWMemoir.General.DeformationStable
import GWMemoir.General.StableCurvesRestriction
import GWMemoir.General.StableCurvesTopology

/-!
# Families of noded Riemann surfaces, equal for isomorphic surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §2.4 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248,
no. 1179, §2.1. The domain of a building is a finite disjoint union of noded surfaces `α c` which are connected after the identification of the
nodal pairs. An automorphism may interchange isomorphic `α c`. So the good deformations and the discs have to be chosen equal for isomorphic
`α c`; here this is expressed by an action of all isomorphisms `α c → α c'`.

* `pullDeformation`, `pullGluingData`: the good deformation, and the discs, transported along an isomorphism `g : β → α`.
* **`GluingSystem α`**: good deformations and discs of the `α c` with linear maps `τ g : E c → E c'` for all isomorphisms `g : α c → α c'`, so that
  `g` maps the discs to the discs and is holomorphic from `j_c(v)` to `j_{c'}(τ(g) v)`; `GluingSystem.act g (a, v) = (g ∗ a, τ(g) v)`.
* **`exists_gluingSystem`**: every finite family of stable `α c` has such data, with discs in given neighbourhoods of the nodal points.
* **`FamilySystem S`**: sets `O c` of parameters over which the families are uniformizing, compatible with the maps `act g`; `FamilySystem.F c` is the
  family of `α c`, and `FamilySystem.universal` its universal property.
* **`GluingSystem.exists_familySystem`**: they exist, in given neighbourhoods of `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {L : Type}

/-! ## 1. Transport along an isomorphism -/

section Pull

variable {α β γ : MarkedSurface L}

/-- The automorphism `g h g⁻¹` of `α`, for `g : β → α` and an automorphism `h` of `β`. -/
def conjAut (g : MarkedSurface.Iso β α) (h : MarkedSurface.Iso β β) : α.Aut := ((g.symm.trans h).trans g).aut

theorem conjAut_apply (g : MarkedSurface.Iso β α) (h : MarkedSurface.Iso β β) (x : β.X.S) :
    (MarkedSurface.autIso (conjAut g h)).φ (g.φ x) = g.φ (h.φ x) :=
  congrArg (fun y => g.φ (h.φ y)) (g.symm_apply_apply x)

theorem aut_ext {f h : α.Aut} (H : ∀ x, (MarkedSurface.autIso f).φ x = (MarkedSurface.autIso h).φ x) : f = h :=
  Subtype.ext (NodalSurface.Iso.ext H)

/-- Conjugation is a homomorphism of groups. -/
def conjHom (g : MarkedSurface.Iso β α) : β.Aut →* α.Aut where
  toFun h := conjAut g (MarkedSurface.autIso h)
  map_one' := aut_ext fun x => g.apply_symm_apply x
  map_mul' f h := aut_ext fun x => by
    change g.φ ((MarkedSurface.autIso f).φ ((MarkedSurface.autIso h).φ (g.symm.φ x))) =
      g.φ ((MarkedSurface.autIso f).φ (g.symm.φ (g.φ ((MarkedSurface.autIso h).φ (g.symm.φ x)))))
    rw [g.symm_apply_apply]

/-- `g : (S', g^*k) → (S, k)` is holomorphic. -/
theorem holo_pushJ_symm (g : MarkedSurface.Iso β α) (k : AlmostComplexStructure E2 α.X.S) : IsHolDiffeo g.φ (pushJ g.φ.symm k) k :=
  isHolDiffeo_pushJ_symm g.φ k

/-- The transported family of structures is smooth. -/
theorem smoothJ_pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : E → AlmostComplexStructure E2 α.X.S} {v : E} (h : SmoothJ j v)
    (g : MarkedSurface.Iso β α) : SmoothJ (fun v => pushJ g.φ.symm (j v)) v :=
  smoothJ_of_intertwines h fun _ => ⟨fun z => g.φ z.2, g.φ.contMDiffAt.comp _ contMDiffAt_snd, immersive_diffeo _,
    Eventually.of_forall fun _ => intertwines_pull _ _ _⟩

/-- **The good deformation of `β` transported from `α` by `g : β → α`**: the same parameters, with the structures `g^*j(v)`. -/
def pullDeformation (g : MarkedSurface.Iso β α) (𝔡 : GoodDeformation α) : GoodDeformation β where
  E := 𝔡.E
  ρ := 𝔡.ρ.comp (conjHom g)
  natural := by
    obtain ⟨e, he⟩ := 𝔡.natural
    refine ⟨e.trans (H1.equiv g.symm.holo g.symm.mapsTo_Z g.mapsTo_Z), fun h v => ?_⟩
    change H1.map g.symm.holo g.mapsTo_Z (e (𝔡.ρ (conjHom g h) v)) =
      H1.map (MarkedSurface.autIso h).holo (MarkedSurface.autIso h).symm.mapsTo_Z (H1.map g.symm.holo g.mapsTo_Z (e v))
    rw [he]
    have h1 := H1.map_trans (MarkedSurface.autIso (conjHom g h)).holo g.symm.holo (MarkedSurface.autIso (conjHom g h)).symm.mapsTo_Z
      g.mapsTo_Z ((MarkedSurface.autIso (conjHom g h)).trans g.symm).holo ((MarkedSurface.autIso (conjHom g h)).trans g.symm).symm.mapsTo_Z (e v)
    have h2 := H1.map_trans g.symm.holo (MarkedSurface.autIso h).holo g.mapsTo_Z (MarkedSurface.autIso h).symm.mapsTo_Z
      (g.symm.trans (MarkedSurface.autIso h)).holo (g.symm.trans (MarkedSurface.autIso h)).symm.mapsTo_Z (e v)
    have h3 : (MarkedSurface.autIso (conjHom g h)).trans g.symm = g.symm.trans (MarkedSurface.autIso h) :=
      MarkedSurface.Iso.ext fun x => g.symm_apply_apply _
    refine h1.symm.trans (Eq.trans ?_ h2)
    have h4 : ∀ (f f' : MarkedSurface.Iso α β) (_ : f = f') (a : α.H1),
        H1.map f.holo f.symm.mapsTo_Z a = H1.map f'.holo f'.symm.mapsTo_Z a := by rintro f _ rfl a; rfl
    exact h4 _ _ h3 _
  V := 𝔡.V
  isOpen_V := 𝔡.isOpen_V
  zero_mem := 𝔡.zero_mem
  invariant h v hv := 𝔡.invariant _ v hv
  j v := pushJ g.φ.symm (𝔡.j v)
  j_zero := acs_ext fun q => pushJ_symm_eq g.1 (congrArg (fun k => k.J (g.φ q)) 𝔡.j_zero)
  smooth v hv := smoothJ_pull (𝔡.smooth v hv) g
  symmetric h v hv := by
    have h1 := ((holo_pushJ_symm g (𝔡.j v)).trans (𝔡.symmetric (conjHom g h) v hv)).trans (holo_pushJ_symm g (𝔡.j (𝔡.ρ (conjHom g h) v))).symm
    have h2 : (g.φ.trans (MarkedSurface.autIso (conjHom g h)).φ).trans g.φ.symm = (MarkedSurface.autIso h).φ := Diffeomorph.ext fun x => by
      change g.symm.φ ((MarkedSurface.autIso (conjAut g (MarkedSurface.autIso h))).φ (g.φ x)) = _
      rw [conjAut_apply]; exact g.symm_apply_apply _
    rwa [h2] at h1
  constant := by
    obtain ⟨U, h1, h2, h3⟩ := 𝔡.constant
    exact ⟨g.φ ⁻¹' U, h1.preimage g.φ.continuous, fun x hx => h2 (g.mapsTo_Z hx), fun v hv x hx => pushJ_symm_eq g.1 (h3 v hv _ hx)⟩
  effective v hv := by
    have h1 : ⇑(ks (fun v => pushJ g.φ.symm (𝔡.j v)) β.Z (smoothJ_pull (𝔡.smooth v hv) g)) =
        H1.equiv (holo_pushJ_symm g (𝔡.j v)).symm g.symm.mapsTo_Z g.mapsTo_Z ∘ ks 𝔡.j α.Z (𝔡.smooth v hv) := funext fun δ =>
      congrArg (H1.mk _ _) (KSfield_push (ContinuousLinearMap.id ℝ 𝔡.E) (𝔡.smooth v hv) (smoothJ_pull (𝔡.smooth v hv) g) g.φ.symm
        (Eventually.of_forall fun w => (holo_pushJ_symm g (𝔡.j w)).symm) δ)
    rw [h1]
    exact (LinearEquiv.bijective _).comp (𝔡.effective v hv)

/-- **The good deformation and the discs transported by `g : β → α`.** -/
def pullGluingData (g : MarkedSurface.Iso β α) (G : GluingData α) : GluingData β where
  𝔡 := pullDeformation g G.𝔡
  𝒟 := G.𝒟.pull g.1
  mapsDisks h := by
    have h1 := ((mapsDisks_pull (g := g.1) (𝒟 := G.𝒟)).trans (G.mapsDisks (conjHom g h))).trans (mapsDisks_pull (g := g.1) (𝒟 := G.𝒟)).symm
    have h2 : (g.1.trans (conjHom g h).1).trans g.1.symm = h.1 := NodalSurface.Iso.ext fun x => by
      change g.symm.φ ((MarkedSurface.autIso (conjAut g (MarkedSurface.autIso h))).φ (g.φ x)) = _
      rw [conjAut_apply]; exact g.symm_apply_apply _
    rwa [h2] at h1
  off_marks := by
    refine disjoint_left.2 fun x hx hm => disjoint_left.1 G.off_marks (?_ : g.φ x ∈ G.𝒟.union) ?_
    · rw [← mapsDisks_pull (g := g.1) (𝒟 := G.𝒟)]; exact ⟨x, hx, rfl⟩
    · rw [← g.image_marks]; exact ⟨x, hm, rfl⟩
  agrees v hv x q hq := pushJ_symm_eq g.1 (G.agrees v hv _ _ (mem_cdisk_pull.1 hq))

theorem union_pull (g : MarkedSurface.Iso β α) (𝒟 : SmallDiskStructure α.X) : (𝒟.pull g.1).union = g.φ ⁻¹' 𝒟.union := by
  ext x
  rw [← mapsDisks_pull (g := g.1) (𝒟 := 𝒟)]
  exact (g.φ.injective.mem_set_image).symm

theorem isStronglyComplex_pull (g : MarkedSurface.Iso β α) {𝔡 : GoodDeformation α} (h : 𝔡.IsStronglyComplex) :
    (pullDeformation g 𝔡).IsStronglyComplex := fun v hv δ => by
  have key : ∀ δ : 𝔡.E, KSfield (fun v => pushJ g.φ.symm (𝔡.j v)) (smoothJ_pull (𝔡.smooth v hv) g) δ =
      Omega01.push (holo_pushJ_symm g (𝔡.j v)).symm (KSfield 𝔡.j (𝔡.smooth v hv) δ) := fun δ =>
    KSfield_push (ContinuousLinearMap.id ℝ 𝔡.E) (𝔡.smooth v hv) (smoothJ_pull (𝔡.smooth v hv) g) g.φ.symm
        (Eventually.of_forall fun w => (holo_pushJ_symm g (𝔡.j w)).symm) δ
  refine (key (Complex.I • δ)).trans ((congrArg _ (h v hv δ)).trans ?_)
  exact (map_smul (Omega01.push (holo_pushJ_symm g (𝔡.j v)).symm) Complex.I _).trans (congrArg (Complex.I • ·) (key δ).symm)

end Pull

/-! ## 2. Compatible gluing data -/

variable {I : Type}

/-- **Good deformations and discs on all `α c`, equal for isomorphic `α c`**: every isomorphism `g : α c → α c'` acts by a linear map `τ g` on the
parameters of the deformations, maps the discs to the discs, and is holomorphic from `j_c(v)` to `j_{c'}(τ(g) v)`. -/
structure GluingSystem (α : I → MarkedSurface L) where
  G : ∀ c, GluingData (α c)
  τ : ∀ {c c' : I}, MarkedSurface.Iso (α c) (α c') → (G c).𝔡.E →L[ℂ] (G c').𝔡.E
  τ_aut : ∀ c (g : (α c).Aut), τ (MarkedSurface.autIso g) = (G c).𝔡.ρ g
  τ_trans : ∀ {c c' c'' : I} (g : MarkedSurface.Iso (α c) (α c')) (h : MarkedSurface.Iso (α c') (α c'')), τ (g.trans h) = (τ h).comp (τ g)
  mapsDisks : ∀ {c c' : I} (g : MarkedSurface.Iso (α c) (α c')), MapsDisks g.1 (G c).𝒟 (G c').𝒟
  mem_V : ∀ {c c' : I} (g : MarkedSurface.Iso (α c) (α c')), ∀ v ∈ (G c).𝔡.V, τ g v ∈ (G c').𝔡.V
  symmetric : ∀ {c c' : I} (g : MarkedSurface.Iso (α c) (α c')), ∀ v ∈ (G c).𝔡.V, IsHolDiffeo g.φ ((G c).𝔡.j v) ((G c').𝔡.j (τ g v))

namespace GluingSystem

variable {α : I → MarkedSurface L} (S : GluingSystem α) {c c' c'' : I}

/-- **The action `(a, v) ↦ (g ∗ a, τ(g) v)`** of an isomorphism `g : α c → α c'` on the parameters. -/
def act (g : MarkedSurface.Iso (α c) (α c')) (o : (S.G c).Param) : (S.G c').Param := (mapN g.1 (S.G c).𝒟 (S.G c').𝒟 o.1, S.τ g o.2)

theorem act_trans (g : MarkedSurface.Iso (α c) (α c')) (h : MarkedSurface.Iso (α c') (α c'')) (o : (S.G c).Param) :
    S.act (g.trans h) o = S.act h (S.act g o) :=
  Prod.ext (mapN_trans (S.mapsDisks g) (S.mapsDisks h) o.1) (by rw [act, S.τ_trans]; rfl)

theorem act_aut (g : (α c).Aut) (o : (S.G c).Param) : S.act (MarkedSurface.autIso g) o = (S.G c).act g o :=
  Prod.ext rfl (by rw [act, S.τ_aut]; rfl)

theorem act_refl (o : (S.G c).Param) : S.act (MarkedSurface.Iso.refl (α c)) o = o :=
  (S.act_aut (1 : (α c).Aut) o).trans ((S.G c).act_one o)

theorem act_zero (g : MarkedSurface.Iso (α c) (α c')) : S.act g 0 = 0 := Prod.ext (map_zero _) (map_zero (S.τ g))

theorem contDiff_act (g : MarkedSurface.Iso (α c) (α c')) : ContDiff ℝ ∞ (S.act g) := by
  have h1 : ContDiff ℝ ∞ fun a : (α c).X.nodes → ℂ => mapN g.1 (S.G c).𝒟 (S.G c').𝒟 a :=
    contDiff_pi.2 fun e => contDiff_const.mul (contDiff_apply ℝ ℂ _)
  exact (h1.comp contDiff_fst).prodMk (((S.τ g).restrictScalars ℝ).contDiff.comp contDiff_snd)

theorem act_mem_maxO (g : MarkedSurface.Iso (α c) (α c')) {o : (S.G c).Param} (ho : o ∈ (S.G c).maxO) : S.act g o ∈ (S.G c').maxO :=
  ⟨(S.mapsDisks g).norm_mapN_lt ho.1, S.mem_V g _ ho.2⟩

end GluingSystem

/-! ## 3. Existence of compatible gluing data -/

section Link

variable {J : Type} {β : J → MarkedSurface L} (G₀ : ∀ i, GluingData (β i)) {α α' α'' : MarkedSurface L}

/-- For `g : α → α'` and isomorphisms `θ : α → β i`, `θ' : α' → β i`, the action of the automorphism `θ' g θ⁻¹` of `β i`. -/
def link {i i' : J} (hi : i = i') (θ : MarkedSurface.Iso α (β i)) (θ' : MarkedSurface.Iso α' (β i')) (g : MarkedSurface.Iso α α') :
    (pullGluingData θ (G₀ i)).𝔡.E →L[ℂ] (pullGluingData θ' (G₀ i')).𝔡.E := by
  subst hi
  exact (G₀ i).𝔡.ρ ((θ.symm.trans g).trans θ').aut

variable {G₀}

theorem link_aut {i : J} (hi : i = i) (θ : MarkedSurface.Iso α (β i)) (g : α.Aut) :
    link G₀ hi θ θ (MarkedSurface.autIso g) = (pullGluingData θ (G₀ i)).𝔡.ρ g := rfl

theorem link_trans {i i' i'' : J} (hi : i = i') (hi' : i' = i'') (θ : MarkedSurface.Iso α (β i)) (θ' : MarkedSurface.Iso α' (β i'))
    (θ'' : MarkedSurface.Iso α'' (β i'')) (g : MarkedSurface.Iso α α') (h : MarkedSurface.Iso α' α'') :
    link G₀ (hi.trans hi') θ θ'' (g.trans h) = (link G₀ hi' θ' θ'' h).comp (link G₀ hi θ θ' g) := by
  subst hi; subst hi'
  have h1 : ((θ.symm.trans (g.trans h)).trans θ'').aut = ((θ'.symm.trans h).trans θ'').aut * ((θ.symm.trans g).trans θ').aut :=
    aut_ext fun x => by
      change θ''.φ (h.φ (g.φ (θ.symm.φ x))) = θ''.φ (h.φ (θ'.symm.φ (θ'.φ (g.φ (θ.symm.φ x)))))
      rw [θ'.symm_apply_apply]
  exact (congrArg (G₀ i).𝔡.ρ h1).trans (map_mul _ _ _)

theorem link_mapsDisks {i i' : J} (hi : i = i') (θ : MarkedSurface.Iso α (β i)) (θ' : MarkedSurface.Iso α' (β i')) (g : MarkedSurface.Iso α α') :
    MapsDisks g.1 (pullGluingData θ (G₀ i)).𝒟 (pullGluingData θ' (G₀ i')).𝒟 := by
  subst hi
  have h1 := ((mapsDisks_pull (g := θ.1) (𝒟 := (G₀ i).𝒟)).trans ((G₀ i).mapsDisks ((θ.symm.trans g).trans θ').aut)).trans
    (mapsDisks_pull (g := θ'.1) (𝒟 := (G₀ i).𝒟)).symm
  have h2 : (θ.1.trans ((θ.symm.trans g).trans θ').aut.1).trans θ'.1.symm = g.1 := NodalSurface.Iso.ext fun x => by
    change θ'.symm.φ (θ'.φ (g.φ (θ.symm.φ (θ.φ x)))) = g.φ x
    rw [θ'.symm_apply_apply, θ.symm_apply_apply]
  rwa [h2] at h1

theorem link_symmetric {i i' : J} (hi : i = i') (θ : MarkedSurface.Iso α (β i)) (θ' : MarkedSurface.Iso α' (β i')) (g : MarkedSurface.Iso α α')
    (v : (pullGluingData θ (G₀ i)).𝔡.E) (hv : v ∈ (pullGluingData θ (G₀ i)).𝔡.V) : link G₀ hi θ θ' g v ∈ (pullGluingData θ' (G₀ i')).𝔡.V ∧
      IsHolDiffeo g.φ ((pullGluingData θ (G₀ i)).𝔡.j v) ((pullGluingData θ' (G₀ i')).𝔡.j (link G₀ hi θ θ' g v)) := by
  subst hi
  set f := ((θ.symm.trans g).trans θ').aut
  refine ⟨(G₀ i).𝔡.invariant f v hv, ?_⟩
  have h1 := ((holo_pushJ_symm θ ((G₀ i).𝔡.j v)).trans ((G₀ i).𝔡.symmetric f v hv)).trans (holo_pushJ_symm θ' ((G₀ i).𝔡.j ((G₀ i).𝔡.ρ f v))).symm
  have h2 : (θ.φ.trans (MarkedSurface.autIso f).φ).trans θ'.φ.symm = g.φ := Diffeomorph.ext fun x => by
    change θ'.symm.φ (θ'.φ (g.φ (θ.symm.φ (θ.φ x)))) = g.φ x
    rw [θ'.symm_apply_apply, θ.symm_apply_apply]
  rwa [h2] at h1

end Link

/-- **Compatible good deformations and discs exist**, with discs in given neighbourhoods of the nodal points, for every finite family of stable
surfaces. -/
theorem exists_gluingSystem [Finite I] {α : I → MarkedSurface L} (hα : ∀ c, (α c).Admissible) (hst : ∀ c, (α c).IsStable)
    {N : ∀ c, Set (α c).X.S} (hN : ∀ c, IsOpen (N c)) (hDN : ∀ c, nodalPts (α c).X ⊆ N c) :
    ∃ S : GluingSystem α, (∀ c, (S.G c).𝔡.IsStronglyComplex) ∧ ∀ c, (S.G c).𝒟.union ⊆ N c := by
  classical
  -- one representative in each class of isomorphic surfaces
  let s : Setoid I := ⟨fun c c' => Nonempty (MarkedSurface.Iso (α c) (α c')), fun _ => ⟨MarkedSurface.Iso.refl _⟩, fun ⟨g⟩ => ⟨g.symm⟩,
    fun ⟨g⟩ ⟨h⟩ => ⟨g.trans h⟩⟩
  let q : I → Quotient s := Quotient.mk s
  let β : Quotient s → MarkedSurface L := fun i => α i.out
  have hθ : ∀ c, Nonempty (MarkedSurface.Iso (α c) (β (q c))) := fun c => (Quotient.exact (Quotient.out_eq (q c)) : s.r _ _).elim fun g => ⟨g.symm⟩
  let θ : ∀ c, MarkedSurface.Iso (α c) (β (q c)) := fun c => (hθ c).some
  have hq : ∀ {c c'}, MarkedSurface.Iso (α c) (α c') → q c = q c' := fun g => Quotient.sound (s := s) ⟨g⟩
  -- the neighbourhoods on the representatives
  have h1 : ∀ i, ∃ G : GluingData (β i), G.𝔡.IsStronglyComplex ∧ ∀ c, ∀ h : q c = i, G.𝒟.union ⊆ (fun x => (h ▸ θ c : MarkedSurface.Iso (α c) (β i)).symm.φ x) ⁻¹' N c := by
    intro i
    obtain ⟨𝔡, h𝔡⟩ := prop_2_7 L (β i) (hα _) (hst _)
    obtain ⟨G, rfl, hG⟩ := exists_gluingData (hα i.out) (hst i.out) 𝔡
      (N := ⋂ c, ⋂ h : q c = i, (fun x => (h ▸ θ c : MarkedSurface.Iso (α c) (β i)).symm.φ x) ⁻¹' N c)
      (isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun h => (hN c).preimage (h ▸ θ c : MarkedSurface.Iso (α c) (β i)).symm.φ.continuous)
      (subset_iInter fun c => subset_iInter fun h x hx => hDN c (nodalMap (h ▸ θ c : MarkedSurface.Iso (α c) (β i)).symm.1 ⟨x, hx⟩).2)
    exact ⟨G, h𝔡, fun c h => hG.trans ((iInter_subset _ c).trans (iInter_subset _ h))⟩
  choose G₀ h2 h3 using h1
  refine ⟨{ G := fun c => pullGluingData (θ c) (G₀ (q c))
            τ := fun {c c'} g => link G₀ (hq g) (θ c) (θ c') g
            τ_aut := fun c g => link_aut _ (θ c) g
            τ_trans := fun {c c' c''} g h => link_trans (hq g) (hq h) (θ c) (θ c') (θ c'') g h
            mapsDisks := fun {c c'} g => link_mapsDisks (hq g) (θ c) (θ c') g
            mem_V := fun {c c'} g v hv => (link_symmetric (hq g) (θ c) (θ c') g v hv).1
            symmetric := fun {c c'} g v hv => (link_symmetric (hq g) (θ c) (θ c') g v hv).2 }, fun c => isStronglyComplex_pull (θ c) (h2 _), fun c x hx => ?_⟩
  have h4 : (θ c).φ x ∈ (G₀ (q c)).𝒟.union := by
    have h5 : x ∈ ((G₀ (q c)).𝒟.pull (θ c).1).union := hx
    rwa [union_pull] at h5
  have h6 := h3 (q c) c rfl h4
  change (θ c).symm.φ ((θ c).φ x) ∈ N c at h6
  rwa [(θ c).symm_apply_apply] at h6

/-! ## 4. Compatible uniformizing families -/

/-- **Sets of parameters `O c`** for compatible gluing data, such that `(a, v) ↦ (g ∗ a, τ(g) v)` maps `O c` to `O c'` for every isomorphism `g : α c → α c'`. -/
structure ParamSystem {α : I → MarkedSurface L} (S : GluingSystem α) where
  O : ∀ c, Set (S.G c).Param
  isOpen_O : ∀ c, IsOpen (O c)
  zero_mem : ∀ c, (0 : (S.G c).Param) ∈ O c
  subset : ∀ c, O c ⊆ (S.G c).maxO
  mem_O : ∀ {c c' : I} (g : MarkedSurface.Iso (α c) (α c')), ∀ o ∈ O c, S.act g o ∈ O c'

/-- The family of `α c`. -/
def ParamSystem.F {α : I → MarkedSurface L} {S : GluingSystem α} (T : ParamSystem S) (c : I) : LocalFamily (α c) where
  toGluingData := S.G c
  O := T.O c
  isOpen_O := T.isOpen_O c
  zero_mem := T.zero_mem c
  subset := T.subset c
  invariant := fun g o ho => S.act_aut g o ▸ T.mem_O (MarkedSurface.autIso g) o ho

/-- **Uniformizing families of all `α c`, equal for isomorphic `α c`.** The families of `α c` and `α c'` have isomorphic members only if `α c` and `α c'` are
isomorphic. -/
structure FamilySystem {α : I → MarkedSurface L} (S : GluingSystem α) extends ParamSystem S where
  isUniformizing : ∀ c, IsUniformizing .exponential (toParamSystem.F c)
  separated : ∀ {c c' : I} (o : (toParamSystem.F c).O) (o' : (toParamSystem.F c').O),
    Nonempty (MarkedSurface.Iso ((toParamSystem.F c).surf .exponential o) ((toParamSystem.F c').surf .exponential o')) → Nonempty (MarkedSurface.Iso (α c) (α c'))

namespace FamilySystem

variable {α : I → MarkedSurface L} {S : GluingSystem α} (T : FamilySystem S)

/-- **The families have the universal property** (Theorem 2.19 of the memoir). -/
theorem universal (c : I) : UniversalProperty .exponential (T.F c) := theorem_2_19 L _ _ (T.isUniformizing c)

end FamilySystem

/-- **Near the centres, members of two uniformizing families are isomorphic only if the centres are isomorphic.** -/
theorem exists_separated {κ : GluingProfile} {α β : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily β} (h : IsUniformizing κ F) (h' : IsUniformizing κ F') :
    ∃ V ∈ 𝓝 (0 : F.Param), ∃ V' ∈ 𝓝 (0 : F'.Param), ∀ (o : F.O) (o' : F'.O), o.1 ∈ V → o'.1 ∈ V' →
      Nonempty (MarkedSurface.Iso (F.surf κ o) (F'.surf κ o')) → Nonempty (MarkedSurface.Iso α β) := by
  by_cases hn : Nonempty (MarkedSurface.Iso α β)
  · exact ⟨univ, univ_mem, univ, univ_mem, fun _ _ _ _ _ => hn⟩
  · have := t2Space_moduli L
    have h2 : IsEmpty (MarkedSurface.Iso (F.surf κ 0) (F'.surf κ 0)) := ⟨fun g => hn ⟨((F.isoZero _).trans g).trans (F'.isoZero _).symm⟩⟩
    obtain ⟨V, hV, V', hV', h3⟩ := mem_nhds_prod_iff.1 (no_iso_near h h' h2)
    obtain ⟨V₁, hV₁, e1⟩ := (mem_nhds_subtype _ _ _).1 hV
    obtain ⟨V₁', hV₁', e2⟩ := (mem_nhds_subtype _ _ _).1 hV'
    exact ⟨V₁, hV₁, V₁', hV₁', fun o o' ho ho' g => ((h3 (⟨e1 ho, e2 ho'⟩ : (o, o') ∈ V ×ˢ V') : IsEmpty _).false g.some).elim⟩

/-- **Compatible uniformizing families for given compatible gluing data**, with parameters in given neighbourhoods of `0`. -/
theorem GluingSystem.exists_familySystem [Finite I] {α : I → MarkedSurface L} (hα : ∀ c, (α c).Admissible) (hst : ∀ c, (α c).IsStable) (S : GluingSystem α)
    {W : ∀ c, Set (S.G c).Param} (hW : ∀ c, W c ∈ 𝓝 0) : ∃ T : FamilySystem S, ∀ c, T.O c ⊆ W c := by
  have hf : ∀ c c', Finite (MarkedSurface.Iso (α c) (α c')) := fun c _ => finite_iso (hst c)
  -- uniformizing families with these gluing data
  have hF : ∀ c, ∃ F : LocalFamily (α c), F.toGluingData = S.G c ∧ IsUniformizing .exponential F := fun c => theorem_2_13 (L := L) (α c) (hα c) (hst c) (S.G c)
  have h0 : ∀ c, ∃ (O : Set (S.G c).Param) (h1 : IsOpen O) (h2 : (0 : (S.G c).Param) ∈ O) (h3 : O ⊆ (S.G c).maxO) (h4 : ∀ g, ∀ o ∈ O, (S.G c).act g o ∈ O),
      IsUniformizing .exponential (⟨S.G c, O, h1, h2, h3, h4⟩ : LocalFamily (α c)) := fun c => by
    obtain ⟨F, h1, h2⟩ := hF c
    rw [← h1]
    exact ⟨F.O, F.isOpen_O, F.zero_mem, F.subset, F.invariant, h2⟩
  choose O₁ a1 a2 a3 a4 a5 using h0
  let F₁ : ∀ c, LocalFamily (α c) := fun c => ⟨S.G c, O₁ c, a1 c, a2 c, a3 c, a4 c⟩
  -- the classes of surfaces which are not isomorphic are separated
  have h1 : ∀ c c', ∃ V ∈ 𝓝 (0 : (S.G c).Param), ∃ V' ∈ 𝓝 (0 : (S.G c').Param), ∀ (o : (F₁ c).O) (o' : (F₁ c').O), o.1 ∈ V → o'.1 ∈ V' →
      Nonempty (MarkedSurface.Iso ((F₁ c).surf .exponential o) ((F₁ c').surf .exponential o')) → Nonempty (MarkedSurface.Iso (α c) (α c')) :=
    fun c c' => exists_separated (a5 c) (a5 c')
  choose V hV V' hV' h2 using h1
  let O₀ : ∀ c, Set (S.G c).Param := fun c => O₁ c ∩ interior (W c ∩ ((⋂ c', V c c') ∩ ⋂ c', V' c' c))
  have b1 : ∀ c, IsOpen (O₀ c) := fun c => (a1 c).inter isOpen_interior
  have b2 : ∀ c, (0 : (S.G c).Param) ∈ O₀ c := fun c => ⟨a2 c, mem_interior_iff_mem_nhds.2 (inter_mem (hW c)
    (inter_mem (iInter_mem.2 fun c' => hV c c') (iInter_mem.2 fun c' => hV' c' c)))⟩
  let O : ∀ c, Set (S.G c).Param := fun c => ⋂ c', ⋂ g : MarkedSurface.Iso (α c) (α c'), S.act g ⁻¹' O₀ c'
  have hO : ∀ {c o}, o ∈ O c ↔ ∀ c' (g : MarkedSurface.Iso (α c) (α c')), S.act g o ∈ O₀ c' := by
    intro c o; simp only [O, mem_iInter, mem_preimage]
  have hsub : ∀ c, O c ⊆ O₀ c := fun c o ho => by
    have h1 := hO.1 ho c (MarkedSurface.Iso.refl _)
    rwa [S.act_refl] at h1
  have c1 : ∀ c, IsOpen (O c) := fun c => isOpen_iInter_of_finite fun c' => isOpen_iInter_of_finite fun g => (b1 c').preimage (S.contDiff_act g).continuous
  have c2 : ∀ c, (0 : (S.G c).Param) ∈ O c := fun c => hO.2 fun c' g => by rw [S.act_zero]; exact b2 c'
  have c3 : ∀ {c c'} (g : MarkedSurface.Iso (α c) (α c')), ∀ o ∈ O c, S.act g o ∈ O c' := fun {c c'} g o ho => hO.2 fun c'' h => by
    rw [← S.act_trans]; exact hO.1 ho c'' _
  have hsub₁ : ∀ c, O c ⊆ O₁ c := fun c => (hsub c).trans inter_subset_left
  let T : ParamSystem S := ⟨O, c1, c2, fun c => (hsub₁ c).trans (a3 c), c3⟩
  refine ⟨⟨T, fun c => IsUniformizing.restrict (F := F₁ c) (V := O c) (c1 c) (c2 c) (hsub₁ c) (T.F c).invariant (a5 c), fun {c c'} o o' g => ?_⟩,
    fun c => (hsub c).trans (inter_subset_right.trans (interior_subset.trans inter_subset_left))⟩
  exact h2 c c' ⟨o.1, hsub₁ c o.2⟩ ⟨o'.1, hsub₁ c' o'.2⟩ (mem_iInter.1 (interior_subset (hsub c o.2).2).2.1 c')
    (mem_iInter.1 (interior_subset (hsub c' o'.2).2).2.2 c) g

end SFT
