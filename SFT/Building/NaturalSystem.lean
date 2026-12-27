import SFT.Building.NaturalSection
import SFT.Building.FamilyPull

/-!
# Natural deformations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definition 2.6, Propositions 2.7 and 2.8.

* `natT e`: for a linear isomorphism `e : E → H¹(β)` the map `v ↦ ½ i s_β(e v)`, `s_β` the natural section. `famJ (natT e)` is the family `v ↦ j(v)`.
* `resE e e' f`: the map `e'⁻¹ f^* e` of the parameters, for an embedding `f : β' → β`. **`famJ_pull`**: `f` is holomorphic from `j'(P v)` to `j(v)`, `P = resE e e' f`.
* **`IsNatural 𝔡`**: a good deformation of this form; `IsNatural.exists_restrict`.
* **`exists_natural_system`**: every finite family of surfaces with stable components has a `GluingSystem` with natural split deformations, for all given discs which are invariant and small.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Complex
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface

noncomputable section

namespace SFT

variable {L L' L'' : Type}

/-! ## 1. The families of complex structures -/

section Family

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
  {β : MarkedSurface L} {β' : MarkedSurface L'} {β'' : MarkedSurface L''} (e : E ≃ₗ[ℂ] β.H1) (e' : E' ≃ₗ[ℂ] β'.H1) (e'' : E'' ≃ₗ[ℂ] β''.H1)

/-- The section `v ↦ s_β(e v)`. -/
def natσ : E →ₗ[ℂ] Omega01 β.X.j := (natS β).comp e.toLinearMap

/-- The map `v ↦ ½ i s_β(e v)`. -/
def natT : E →ₗ[ℂ] Omega01 β.X.j := halfI (natσ e)

theorem natT_apply (v : E) : natT e v = (I / 2 : ℂ) • natS β (e v) := rfl

/-- **The map `e'⁻¹ f^* e` of the parameters.** -/
def resE (f : HolEmb β'.X.j β.X.j) (hZ : MapsTo f.f β'.Z β.Z) : E →L[ℂ] E' := LinearMap.toContinuousLinearMap (e'.symm.toLinearMap.comp ((f.pullH hZ).comp e.toLinearMap))

theorem resE_spec (f : HolEmb β'.X.j β.X.j) (hZ : MapsTo f.f β'.Z β.Z) (v : E) : e' (resE e e' f hZ v) = f.pullH hZ (e v) := e'.apply_symm_apply _

theorem resE_congr {f f' : HolEmb β'.X.j β.X.j} (h : ∀ y, f.f y = f'.f y) (hZ : MapsTo f.f β'.Z β.Z) (hZ' : MapsTo f'.f β'.Z β.Z) : resE e e' f hZ = resE e e' f' hZ' :=
  ContinuousLinearMap.ext fun v => e'.injective (by rw [resE_spec, resE_spec]; exact HolEmb.pullH_congr h _ _ _)

theorem resE_comp (f : HolEmb β'.X.j β.X.j) (hZ : MapsTo f.f β'.Z β.Z) (f' : HolEmb β''.X.j β'.X.j) (hZ' : MapsTo f'.f β''.Z β'.Z) (h : MapsTo (f.comp f').f β''.Z β.Z) :
    resE e e'' (f.comp f') h = (resE e' e'' f' hZ').comp (resE e e' f hZ) :=
  ContinuousLinearMap.ext fun v => e''.injective (by
    rw [resE_spec, ContinuousLinearMap.comp_apply, resE_spec, resE_spec]; exact HolEmb.pullH_comp _ _ _ _ _ _)

variable {e e'} in
theorem natT_pull {f : HolEmb β'.X.j β.X.j} (hZ : f.f ⁻¹' β.Z = β'.Z) (hZ' : MapsTo f.f β'.Z β.Z) (v : E) : natT e' (resE e e' f hZ' v) = f.pullΩ (natT e v) := by
  rw [natT_apply, natT_apply, map_smul, natS_pull f hZ hZ', resE_spec]

end Family

section Pull

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
  {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'} (f : HolEmb k' k)
  {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {t : E →ₗ[ℂ] Omega01 k} {t' : E' →ₗ[ℂ] Omega01 k'} {v : E} {v' : E'}

theorem tf_one_add (h : t' v' = f.pullΩ (t v)) (y : M') (w : E2) : tf f.f y ((1 + (t' v').val y) w) = (1 + (t v).val (f.f y)) (tf f.f y w) := by
  change tf f.f y (w + (t' v').val y w) = tf f.f y w + (t v).val (f.f y) (tf f.f y w)
  rw [map_add, h, f.tf_pullΩ]

/-- The condition `Good` on the source of `f`. -/
theorem good_pull (h : t' v' = f.pullΩ (t v)) (hv : Good t v) : Good t' v' := fun y => by
  have h1 := ContinuousLinearMap.isUnit_iff_bijective.1 (hv (f.f y))
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨fun a b hab => ?_, fun b => ?_⟩
  · refine f.tf_inj y (h1.1 ?_)
    rw [← tf_one_add f h, ← tf_one_add f h, hab]
  · obtain ⟨a, ha⟩ := h1.2 (tf f.f y b)
    refine ⟨tf f.g (f.f y) a, f.tf_inj y ?_⟩
    rw [tf_one_add f h, f.tf_tg, ha]

/-- **The structures `j(v)` agree under embeddings.** -/
theorem famJ_pull (h : t' v' = f.pullΩ (t v)) (hv : Good t v) (y : M') (w : E2) : tf f.f y ((famJ t' v').J y w) = (famJ t v).J (f.f y) (tf f.f y w) := by
  have hv' := good_pull f h hv
  have key : ∀ {A J : E2 →L[ℝ] E2}, IsUnit (1 + A) → ∀ w, cay J A ((1 + A) w) = (1 + A) (J w) := fun {A J} hA w => by
    have e1 : cay J A * (1 + A) = (1 + A) * J := by rw [cay, mul_assoc, Ring.inverse_mul_cancel _ hA, mul_one]
    exact congrArg (fun T : E2 →L[ℝ] E2 => T w) e1
  obtain ⟨u, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 (hv' y)).2 w
  rw [famJ_J hv, famJ_J hv', key (hv' y), tf_one_add f h, tf_one_add f h, key (hv (f.f y)), f.holo]

end Pull

/-! ## 2. Natural deformations -/

/-- **A natural deformation**: `j(v) = famJ (½ i s_β(e v))` for a linear isomorphism `e` of the parameters to `H¹(β)`. -/
def IsNatural {β : MarkedSurface L} (𝔡 : GoodDeformation β) : Prop := ∃ e : 𝔡.E ≃ₗ[ℂ] β.H1, ∀ v ∈ 𝔡.V, Good (natT e) v ∧ 𝔡.j v = famJ (natT e) v

/-- **The deformations agree under holomorphic open embeddings** `f` with `f⁻¹(Z_β) = Z_{β'}`: there is a complex linear map `P` of the parameters such that `f` is holomorphic from `j'(P v)` to `j(v)`. In
the coordinates of `H¹` it is `f^*`. -/
theorem IsNatural.exists_restrict {β : MarkedSurface L} {β' : MarkedSurface L'} {𝔡 : GoodDeformation β} {𝔡' : GoodDeformation β'} (h : IsNatural 𝔡) (h' : IsNatural 𝔡') (f : HolEmb β'.X.j β.X.j)
    (hZ : f.f ⁻¹' β.Z = β'.Z) (hZ' : MapsTo f.f β'.Z β.Z) :
    ∃ P : 𝔡.E →L[ℂ] 𝔡'.E, (∃ (e : 𝔡.E ≃ₗ[ℂ] β.H1) (e' : 𝔡'.E ≃ₗ[ℂ] β'.H1), ∀ v, e' (P v) = f.pullH hZ' (e v)) ∧
      ∀ v ∈ 𝔡.V, P v ∈ 𝔡'.V → ∀ y w, tf f.f y ((𝔡'.j (P v)).J y w) = (𝔡.j v).J (f.f y) (tf f.f y w) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨resE e e' f hZ', ⟨e, e', resE_spec e e' f hZ'⟩, fun v hv hv' y w => ?_⟩
  rw [(he v hv).2, (he' _ hv').2]
  exact famJ_pull f (natT_pull hZ hZ' v) (he v hv).1 y w

section Split

variable {β : MarkedSurface L}

open Classical in
theorem pullH_cutH (C C' : ConnectedComponents β.X.S) (a : β.H1) :
    (compι β.X C').pullH (mapsTo_piece β C') (cutH β.Z C a) = if C' = C then (compι β.X C').pullH (mapsTo_piece β C') a else 0 := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  have h1 : (compι β.X C').pullH (mapsTo_piece β C') (cutH β.Z C (H1.mk _ _ A)) = H1.mk _ _ ((compι β.X C').pullΩ (cutΩ C A)) := rfl
  refine h1.trans ?_
  split_ifs with h
  · refine congrArg (H1.mk _ (piece β C').Z) (Omega01.ext fun y v => (compι β.X C').tf_inj y ?_)
    rw [HolEmb.tf_pullΩ, HolEmb.tf_pullΩ, cutΩ_of_eq _ ((mk_compι y).trans h)]
  · have h2 : (compι β.X C').pullΩ (cutΩ C A) = 0 := Omega01.ext fun y v => (compι β.X C').tf_inj y (by
      rw [HolEmb.tf_pullΩ, cutΩ_of_ne _ (by rw [mk_compι y]; exact h)]
      exact (map_zero _).symm)
    rw [h2]; exact map_zero _

/-- The natural section respects the components. -/
theorem natS_cutH (C : ConnectedComponents β.X.S) (a : β.H1) (x : β.X.S) :
    (ConnectedComponents.mk x = C → (natS β (cutH β.Z C a)).val x = (natS β a).val x) ∧ (ConnectedComponents.mk x ≠ C → (natS β (cutH β.Z C a)).val x = 0) := by
  classical
  obtain ⟨y, hy⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk x = ConnectedComponents.mk x)
  have h1 := compι_natS β (ConnectedComponents.mk x) (cutH β.Z C a)
  rw [pullH_cutH] at h1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos h, ← compι_natS] at h1
    rw [← hy]; exact (compι β.X _).val_eq_of_pull h1 y
  · rw [if_neg h, map_zero, ← map_zero (compι β.X (ConnectedComponents.mk x)).pullΩ] at h1
    rw [← hy]; exact (compι β.X _).val_eq_of_pull h1 y

/-- **Natural deformations respect the components.** -/
theorem isSplit_of_natural {𝔡 : GoodDeformation β} (e : 𝔡.E ≃ₗ[ℂ] β.H1) (h : ∀ v, 𝔡.j v = famJ (natT e) v) (hg : ∀ v ∈ 𝔡.V, Good (natT e) v) : IsSplit 𝔡 := fun x => by
  let P : 𝔡.E →L[ℂ] 𝔡.E := LinearMap.toContinuousLinearMap (e.symm.toLinearMap.comp ((cutH β.Z (x : ConnectedComponents β.X.S)).comp e.toLinearMap))
  have hP : ∀ v, e (P v) = cutH β.Z (x : ConnectedComponents β.X.S) (e v) := fun v => e.apply_symm_apply _
  have h1 : ∀ v, ∀ y ∈ connectedComponent x, (natT e (P v)).val y = (natT e v).val y := fun v y hy => by
    ext1 w
    rw [natT_apply, natT_apply, Omega01.smul_apply, Omega01.smul_apply, hP, (natS_cutH _ _ y).1 (ConnectedComponents.coe_eq_coe'.2 hy)]
  have h2 : ∀ v, ∀ y ∉ connectedComponent x, (natT e (P v)).val y = 0 := fun v y hy => by
    ext1 w
    rw [natT_apply, Omega01.smul_apply, hP, (natS_cutH _ _ y).2 fun h => hy (ConnectedComponents.coe_eq_coe'.1 h)]; simp
  refine ⟨P, fun v hv => ⟨fun y hy => ?_, fun y hy => by rw [h]; exact famJ_eq_of_zero _ (h2 v y hy)⟩⟩
  have hv' : Good (natT e) (P v) := fun y => by
    by_cases hy : y ∈ connectedComponent x
    · rw [h1 v y hy]; exact hg v hv y
    · rw [h2 v y hy]; exact (add_zero (1 : E2 →L[ℝ] E2)).symm ▸ isUnit_one
  rw [h, h, famJ_J (hg v hv), famJ_J hv', h1 v y hy]

end Split

/-! ## 3. Compatible natural deformations -/

section System

/-- The parameters `v` for which `j` is defined near `v` and effective at `v`. -/
def effSet {β : MarkedSurface L} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (e : E ≃ₗ[ℂ] β.H1) : Set E :=
  {v | ∃ hv : ∀ᶠ v' in 𝓝 v, Good (natT e) v', Bijective (ks (famJ (natT e)) β.Z (smoothJ_famJ hv))}

theorem effSet_mem {β : MarkedSurface L} (h : β.Admissible) (hst : β.IsStable) (hc : ∀ C, (piece β C).IsStable) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : E ≃ₗ[ℂ] β.H1) : effSet e ∈ 𝓝 (0 : E) := by
  have hker : ∀ V ∈ Gamma0 β.Z, IsDbar β.X.j V (0 : Omega01 β.X.j).val → V = 0 := fun V hV hd => dbar_injective_of_stable hst hV hd
  exact eventually_bijective_ks (natσ e) (finite_Z h) hker
    (fun v hv => e.map_eq_zero_iff.1 ((mk_natS h hc (e v)).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hv)))
    fun A => ⟨e.symm (H1.mk _ _ A), (Submodule.Quotient.mk_eq_zero _).1 (by
      refine (map_sub (imDbar β.X.j β.Z).mkQ _ _).trans (sub_eq_zero.2 ?_)
      change _ = H1.mk _ _ (natS β (e (e.symm (H1.mk _ _ A))))
      rw [e.apply_symm_apply]; exact (mk_natS h hc _).symm)⟩

theorem act_eq_pull {β : MarkedSurface L} (g : β.Aut) (a : β.H1) : β.act g a = (isoEmb (autIso g).symm).pullH (autIso g).symm.mapsTo_Z a :=
  (HolEmb.map_eq_pull (autIso g).holo (autIso g).symm.mapsTo_Z a).trans (HolEmb.pullH_congr (fun _ => rfl) _ _ a)

variable {I : Type}

/-- **Compatible natural deformations exist**, for every finite family of surfaces with stable components. The discs `𝒟 c` are given; they are mapped onto each other by the isomorphisms, contain no
marked points, and the natural sections vanish on them. -/
theorem exists_natural_system [Finite I] {α : I → MarkedSurface L} (hα : ∀ c, (α c).Admissible) (hst : ∀ c, (α c).IsStable) (hc : ∀ c C, (piece (α c) C).IsStable)
    (𝒟 : ∀ c, SmallDiskStructure (α c).X) (hD : ∀ {c c'} (g : MarkedSurface.Iso (α c) (α c')), MapsDisks g.1 (𝒟 c) (𝒟 c')) (hm : ∀ c, Disjoint (𝒟 c).union (α c).marks)
    (h0 : ∀ c a, ∀ x ∈ (𝒟 c).union, (natS (α c) a).val x = 0) :
    ∃ S : GluingSystem α, ∀ c, (S.G c).𝒟 = 𝒟 c ∧ (S.G c).𝔡.IsStronglyComplex ∧ IsSplit (S.G c).𝔡 ∧ IsNatural (S.G c).𝔡 ∧ ∀ v ∈ (S.G c).𝔡.V, ∀ x, (∀ a, (natS (α c) a).val x = 0) →
      ((S.G c).𝔡.j v).J x = (α c).X.j.J x := by
  have hfin : ∀ c, FiniteDimensional ℂ (α c).H1 := fun c => finiteDimensional_H1_of_stable (hα c) (hst c)
  have hiso : ∀ c c', Finite (MarkedSurface.Iso (α c) (α c')) := fun c _ => finite_iso (hst c)
  let E : I → Type := fun c => Fin (Module.finrank ℂ (α c).H1) → ℂ
  let e : ∀ c, E c ≃ₗ[ℂ] (α c).H1 := fun c => (Module.finBasis ℂ (α c).H1).equivFun.symm
  let τ : ∀ {c c'}, MarkedSurface.Iso (α c) (α c') → E c →L[ℂ] E c' := fun {c c'} g => resE (e c) (e c') (isoEmb g.symm) g.symm.mapsTo_Z
  have hτ1 : ∀ c, τ (MarkedSurface.Iso.refl (α c)) = 1 := fun c => ContinuousLinearMap.ext fun v => (e c).injective (by
    refine (resE_spec _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun T : Module.End ℂ (α c).H1 => T (e c v)) (map_one (α c).act))
    exact (HolEmb.pullH_congr (fun _ => rfl) _ _ _).trans (act_eq_pull 1 _).symm)
  have hτ2 : ∀ {c c' c''} (g : MarkedSurface.Iso (α c) (α c')) (h : MarkedSurface.Iso (α c') (α c'')), τ (g.trans h) = (τ h).comp (τ g) := fun {c c' c''} g h => by
    refine Eq.trans ?_ (resE_comp (e c) (e c') (e c'') (isoEmb g.symm) g.symm.mapsTo_Z (isoEmb h.symm) h.symm.mapsTo_Z (h.symm.trans g.symm).mapsTo_Z)
    exact resE_congr _ _ (fun _ => rfl) _ _
  let W : ∀ c, Set (E c) := fun c => interior (effSet (e c))
  have hW : ∀ c, (0 : E c) ∈ W c := fun c => mem_interior_iff_mem_nhds.2 (effSet_mem (hα c) (hst c) (hc c) (e c))
  let V : ∀ c, Set (E c) := fun c => ⋂ c', ⋂ g : MarkedSurface.Iso (α c) (α c'), τ g ⁻¹' W c'
  have hV : ∀ {c v}, v ∈ V c ↔ ∀ c' (g : MarkedSurface.Iso (α c) (α c')), τ g v ∈ W c' := by
    intro c v; simp only [V, mem_iInter, mem_preimage]
  have hVo : ∀ c, IsOpen (V c) := fun c => isOpen_iInter_of_finite fun c' => isOpen_iInter_of_finite fun g => isOpen_interior.preimage (τ g).continuous
  have hV0 : ∀ c, (0 : E c) ∈ V c := fun c => hV.2 fun c' g => by rw [map_zero]; exact hW c'
  have hVτ : ∀ {c c'} (g : MarkedSurface.Iso (α c) (α c')), ∀ v ∈ V c, τ g v ∈ V c' := fun {c c'} g v hv => hV.2 fun c'' h => by
    have h1 := hV.1 hv c'' (g.trans h)
    rwa [hτ2] at h1
  have hVe : ∀ c, V c ⊆ effSet (e c) := fun c v hv => by
    have h1 := hV.1 hv c (MarkedSurface.Iso.refl _)
    rw [hτ1] at h1
    exact interior_subset h1
  have hgood : ∀ c, ∀ v ∈ V c, ∀ᶠ v' in 𝓝 v, Good (natT (e c)) v' := fun c v hv => (hVe c hv).choose
  have hsym : ∀ {c c'} (g : MarkedSurface.Iso (α c) (α c')), ∀ v ∈ V c, IsHolDiffeo g.φ (famJ (natT (e c)) v) (famJ (natT (e c')) (τ g v)) := fun {c c'} g v hv => by
    have hZ : (isoEmb g).f ⁻¹' (α c').Z = (α c).Z := by
      ext x
      refine ⟨fun hx => ?_, fun hx => g.mapsTo_Z hx⟩
      have h1 := g.symm.mapsTo_Z hx
      rwa [show g.symm.φ ((isoEmb g).f x) = x from g.symm_apply_apply x] at h1
    have h2 : resE (e c') (e c) (isoEmb g) g.mapsTo_Z (τ g v) = v := by
      have h3 := resE_comp (e c) (e c') (e c) (isoEmb g.symm) g.symm.mapsTo_Z (isoEmb g) g.mapsTo_Z (g.trans g.symm).mapsTo_Z
      have h4 : resE (e c) (e c) ((isoEmb g.symm).comp (isoEmb g)) (g.trans g.symm).mapsTo_Z = 1 :=
        (resE_congr _ _ (fun y => g.symm_apply_apply y) _ (MarkedSurface.Iso.refl (α c)).symm.mapsTo_Z).trans (hτ1 c)
      exact (congrArg (fun T : E c →L[ℂ] E c => T v) (h3.symm.trans h4))
    have h5 := natT_pull (e := e c') (e' := e c) hZ g.mapsTo_Z (τ g v)
    rw [h2] at h5
    exact fun p => ContinuousLinearMap.ext fun w => famJ_pull (isoEmb g) h5 (hgood c' _ (hVτ g v hv)).self_of_nhds p w
  have hz : ∀ c v x, (∀ a, (natS (α c) a).val x = 0) → (famJ (natT (e c)) v).J x = (α c).X.j.J x := fun c v x h => famJ_eq_of_zero _ (by
    ext1 w
    rw [natT_apply, Omega01.smul_apply, h]; simp)
  let 𝔡 : ∀ c, GoodDeformation (α c) := fun c =>
    { E := E c
      ρ :=
        { toFun := fun g => τ (autIso g)
          map_one' := hτ1 c
          map_mul' := fun f g => hτ2 (autIso g) (autIso f) }
      natural := ⟨e c, fun g v => (resE_spec _ _ _ _ _).trans (act_eq_pull g _).symm⟩
      V := V c
      isOpen_V := hVo c
      zero_mem := hV0 c
      invariant := fun g => hVτ (autIso g)
      j := famJ (natT (e c))
      j_zero := famJ_zero _
      smooth := fun v hv => smoothJ_famJ (hgood c v hv)
      symmetric := fun g => hsym (autIso g)
      constant := by
        obtain ⟨U, h1, h2, h3⟩ := exists_nhds_natS (hα c) (hc c)
        exact ⟨U, h1, h2, fun v _ x hx => hz c v x fun a => h3 a x hx⟩
      effective := fun v hv => (hVe c hv).choose_spec }
  exact ⟨{ G := fun c => ⟨𝔡 c, 𝒟 c, fun g => hD (autIso g), hm c, fun v _ x p hp => hz c v p fun a => h0 c a p (SmallDiskStructure.mem_union.2 ⟨x, hp⟩)⟩
           τ := τ
           τ_aut := fun _ _ => rfl
           τ_trans := hτ2
           mapsDisks := hD
           mem_V := hVτ
           symmetric := hsym }, fun c => ⟨rfl, fun v hv δ => KSfield_famJ_I (hgood c v hv) δ, isSplit_of_natural (𝔡 := 𝔡 c) (e c) (fun _ => rfl) fun v hv => (hgood c v hv).self_of_nhds,
             ⟨e c, fun v hv => ⟨(hgood c v hv).self_of_nhds, rfl⟩⟩, fun v _ x hx => hz c v x hx⟩⟩

end System

end SFT
