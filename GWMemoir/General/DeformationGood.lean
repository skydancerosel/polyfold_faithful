import GWMemoir.General.DeformationOpenness

/-!
# Existence of good complex deformations

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Propositions 2.5, 2.7 and 2.8, pp. 15–16.

Let `α = (S, j, M, D)` have the finite automorphism group `G`, and let `∂̄` be injective on `Γ₀(α)`; both hold if
the components are stable.  Then `H¹(α)` is finite-dimensional.  Every class has a representative which
vanishes near `Z = M ∪ |D|`, on a `G`-invariant neighbourhood `U`; averaging a linear section over `G` gives an
equivariant complex linear map `s : H¹(α) → Ω^{0,1}(α)`, `[s(e)] = e`, whose values vanish on `U`.  The family

  `j(v) = (1 + a) j (1 + a)⁻¹`,  `a = ½ j s(v)`,

for `v` in a small invariant neighbourhood of `0` in `E = H¹(α)`, is a good complex deformation, with
`Dj(v)(iδ) = j(v) Dj(v)δ`.

## Main results

* **`dbar_injective`**, **`finiteDimensional_H1_of_components`**: Proposition 2.5 without the value of the
  dimension.
* `exists_equivariant_section`: the section `s`.
* **`exists_goodDeformation_of_injective`**, **`exists_goodDeformation`**: Proposition 2.7.
* **`exists_goodDeformation_smallDisk`**: Proposition 2.8: with an invariant small disk structure on whose
  discs the deformation is constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

namespace MarkedSurface

variable {L : Type} {α : MarkedSurface L}

lemma finite_Z (h : α.Admissible) : α.Z.Finite := h.finite.union (finite_nodalPts α.X)

/-- **`∂̄` is injective on `Γ₀(α)`** (Proposition 2.5). -/
theorem dbar_injective (h : α.Admissible) (hst : HasStableComponents α.X α.marks)
    (k : AlmostComplexStructure E2 α.X.S) {V : α.X.S → E2} (hV : V ∈ Gamma0 α.Z)
    (hd : IsDbar k V (0 : Omega01 k).val) : V = 0 :=
  gamma0_isDbar_injective h.finite hst k hV hd

/-- **`H¹(α)` is finite-dimensional** (Proposition 2.5). -/
theorem finiteDimensional_H1_of_components (h : α.Admissible)
    (hst : HasStableComponents α.X α.marks) : FiniteDimensional ℂ α.H1 :=
  finiteDimensional_H1 h.finite hst α.X.j

/-! ## 1. The equivariant section -/

/-- The action of `G` on the forms. -/
def pushAut (g : α.Aut) : Omega01 α.X.j →ₗ[ℂ] Omega01 α.X.j := Omega01.push (autIso g).holo

lemma pushAut_mul (f g : α.Aut) (A : Omega01 α.X.j) :
    pushAut (f * g) A = pushAut f (pushAut g A) := by
  refine Omega01.ext fun y v => ?_
  change dg ((autIso g).φ.trans (autIso f).φ) _
    (A.val _ (dg ((autIso g).φ.trans (autIso f).φ).symm y v)) = _
  have e : ((autIso g).φ.trans (autIso f).φ).symm = (autIso f).φ.symm.trans (autIso g).φ.symm := rfl
  rw [dg_trans, e, dg_trans]
  change dg (autIso f).φ ((autIso g).φ ((autIso g).φ.symm ((autIso f).φ.symm y))) _ = _
  rw [(autIso g).φ.apply_symm_apply]
  rfl

lemma act_mk (g : α.Aut) (A : Omega01 α.X.j) :
    α.act g (H1.mk _ _ A) = H1.mk _ _ (pushAut g A) := rfl

/-- **Representatives off the special points**: there is an open neighbourhood `U₀` of `Z` such that every
class has a representative which vanishes on `U₀`. -/
theorem exists_open_representative (h : α.Admissible) : ∃ U₀ : Set α.X.S, IsOpen U₀ ∧ α.Z ⊆ U₀ ∧
    ∀ A : Omega01 α.X.j, ∃ B : Omega01 α.X.j, H1.mk _ α.Z B = H1.mk _ α.Z A ∧
      ∀ x ∈ U₀, B.val x = 0 := by
  have hZ := finite_Z h
  have := hZ.to_subtype
  obtain ⟨W, hW, hWd⟩ := hZ.t2_separation
  choose φ hφ hm h0 ht hsub using fun z : α.Z => exists_centredDisc α.X.j z.1
    ((hW z.1).2.mem_nhds (hW z.1).1)
  refine ⟨⋃ z, (φ z).source ∩ φ z ⁻¹' ball 0 (3 / 2),
    isOpen_iUnion fun z => (φ z).isOpen_inter_preimage isOpen_ball, fun x hx => ?_, fun A => ?_⟩
  · refine mem_iUnion.2 ⟨⟨x, hx⟩, hm ⟨x, hx⟩, ?_⟩
    rw [mem_preimage, h0 ⟨x, hx⟩]; exact mem_ball_self (by norm_num)
  · obtain ⟨B, hB, hB0⟩ := exists_representative φ hφ ht h0 hm (fun z z' hzz' =>
      (hWd z.2 z'.2 fun e => hzz' (Subtype.ext e)).mono (hsub z) (hsub z')) A
    refine ⟨B, hB, fun x hx => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := mem_iUnion.1 hx
    exact hB0 z x hz1 (mem_ball_zero_iff.1 hz2).le

/-- **An equivariant complex linear section of `Ω^{0,1}(α) → H¹(α)`** whose values vanish on an open
neighbourhood `U` of the special points. -/
theorem exists_equivariant_section (h : α.Admissible) [Finite α.Aut] :
    ∃ (s : α.H1 →ₗ[ℂ] Omega01 α.X.j) (U : Set α.X.S), IsOpen U ∧ α.Z ⊆ U ∧
      (∀ e, H1.mk _ _ (s e) = e) ∧ (∀ e, ∀ x ∈ U, (s e).val x = 0) ∧
        ∀ g e, s (α.act g e) = pushAut g (s e) := by
  have := Fintype.ofFinite α.Aut
  obtain ⟨U₀, hU₀, hZU, hrep⟩ := exists_open_representative h
  set U : Set α.X.S := ⋂ g : α.Aut, (autIso g).φ ⁻¹' U₀ with hU
  have hUo : IsOpen U := isOpen_iInter_of_finite fun g => hU₀.preimage (autIso g).φ.continuous
  have hU0 : U ⊆ U₀ := fun x hx => mem_iInter.1 hx 1
  have hUinv : ∀ g : α.Aut, ∀ x ∈ U, (autIso g).φ.symm x ∈ U := fun g x hx => by
    refine mem_iInter.2 fun f => ?_
    exact mem_iInter.1 hx (f * g⁻¹)
  -- a linear section
  let Ω : Submodule ℂ (Omega01 α.X.j) :=
    { carrier := {A | ∀ x ∈ U, A.val x = 0}
      zero_mem' := fun x _ => rfl
      add_mem' := fun {A B} hA hB x hx => by
        ext1 v; rw [Omega01.add_apply, hA x hx, hB x hx]; exact add_zero _
      smul_mem' := fun c A hA x hx => by
        ext1 v; rw [Omega01.smul_apply, hA x hx]; simp }
  have hsurj : Surjective ((imDbar α.X.j α.Z).mkQ.comp Ω.subtype) := fun y => by
    obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨B, hB, hB0⟩ := hrep A
    exact ⟨⟨B, fun x hx => hB0 x (hU0 hx)⟩, hB⟩
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 hsurj)
  set s₀ : α.H1 →ₗ[ℂ] Omega01 α.X.j := Ω.subtype.comp σ with hs₀
  have hs₀1 : ∀ e, H1.mk _ _ (s₀ e) = e := fun e =>
    congrArg (fun T : α.H1 →ₗ[ℂ] α.H1 => T e) hσ
  have hs₀2 : ∀ e, ∀ x ∈ U, (s₀ e).val x = 0 := fun e => (σ e).2
  -- the average
  let c : ℂ := (Fintype.card α.Aut : ℂ)⁻¹
  have hc : c * (Fintype.card α.Aut : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  let s : α.H1 →ₗ[ℂ] Omega01 α.X.j := c • ∑ g : α.Aut, (pushAut g).comp (s₀.comp (α.act g⁻¹))
  have hsa : ∀ e, s e = c • ∑ g : α.Aut, pushAut g (s₀ (α.act g⁻¹ e)) := fun e => by
    simp only [s, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  refine ⟨s, U, hUo, fun x hx => mem_iInter.2 fun g => hZU ((autIso g).mapsTo_Z hx), fun e => ?_,
    fun e x hx => ?_, fun g e => ?_⟩
  · rw [hsa]
    have h1 : H1.mk α.X.j α.Z (c • ∑ g : α.Aut, pushAut g (s₀ (α.act g⁻¹ e))) =
        c • ∑ g : α.Aut, H1.mk α.X.j α.Z (pushAut g (s₀ (α.act g⁻¹ e))) := by
      simp only [H1.mk, map_smul, map_sum]
    have h2 : ∀ g : α.Aut, H1.mk α.X.j α.Z (pushAut g (s₀ (α.act g⁻¹ e))) = e := fun g => by
      rw [← act_mk, hs₀1, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [h1, Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, one_smul]
  · rw [hsa]
    have h1 : (∑ g : α.Aut, pushAut g (s₀ (α.act g⁻¹ e))).val x = 0 := by
      rw [DiscAtlas.sum_val]
      refine Finset.sum_eq_zero fun g _ => ?_
      ext1 v
      change dg _ _ ((s₀ _).val ((autIso g).φ.symm x) _) = 0
      rw [hs₀2 _ _ (hUinv g x hx)]
      exact map_zero (dg _ _)
    ext1 v
    rw [Omega01.smul_apply, h1]; simp
  · rw [hsa, hsa, map_smul, map_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun f => ?_).symm
    rw [Equiv.coe_mulLeft, pushAut_mul]
    congr 2
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    group

end MarkedSurface

open MarkedSurface

/-! ## 2. The deformation -/

/-- **Existence of a good complex deformation** (Proposition 2.7), for a finite automorphism group and `∂̄`
injective on `Γ₀(α)`. -/
theorem exists_goodDeformation_of_injective {L : Type} {α : MarkedSurface L} (h : α.Admissible)
    [Finite α.Aut] (hker : ∀ V ∈ Gamma0 α.Z, IsDbar α.X.j V (0 : Omega01 α.X.j).val → V = 0) :
    ∃ 𝔡 : GoodDeformation α, 𝔡.IsStronglyComplex := by
  have hZ := finite_Z h
  obtain ⟨𝒜⟩ := exists_discAtlas α.X.j hZ
  have hfin : FiniteDimensional ℂ α.H1 := 𝒜.finiteDimensional_H1 hker
  obtain ⟨s₁, U, hUo, hZU, hs1, hs2, hs3⟩ := exists_equivariant_section h
  let E : Type := Fin (Module.finrank ℂ α.H1) → ℂ
  let ε : E ≃ₗ[ℂ] α.H1 := (Module.finBasis ℂ α.H1).equivFun.symm
  let s : E →ₗ[ℂ] Omega01 α.X.j := s₁.comp ε.toLinearMap
  have hsε : ∀ v, s v = s₁ (ε v) := fun v => rfl
  let ρL : α.Aut →* (E →ₗ[ℂ] E) :=
    { toFun := fun g => ε.symm.toLinearMap.comp ((α.act g).comp ε.toLinearMap)
      map_one' := by
        refine LinearMap.ext fun v => ?_
        simp
      map_mul' := fun f g => by
        refine LinearMap.ext fun v => ?_
        simp [map_mul] }
  let ρ : α.Aut →* (E →L[ℂ] E) :=
    { toFun := fun g => LinearMap.toContinuousLinearMap (ρL g)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun f g => by rw [map_mul]; rfl }
  have hρ : ∀ g v, ε (ρ g v) = α.act g (ε v) := fun g v => ε.apply_symm_apply _
  have hsρ : ∀ g v, s (ρ g v) = pushAut g (s v) := fun g v => by rw [hsε, hρ, hs3, hsε]
  have key := eventually_bijective_ks s hZ hker
    (fun v hv => ε.map_eq_zero_iff.1 ((hs1 (ε v)).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).2 hv)))
    (fun A => ⟨ε.symm (H1.mk _ _ A), (Submodule.Quotient.mk_eq_zero _).1 (by
      refine (map_sub (imDbar α.X.j α.Z).mkQ _ _).trans ?_
      refine sub_eq_zero.2 ?_
      rw [hsε, ε.apply_symm_apply]
      exact (hs1 _).symm)⟩)
  obtain ⟨W, hW, hWo, hW0⟩ := _root_.eventually_nhds_iff.1 key
  let V : Set E := ⋂ g : α.Aut, ρ g ⁻¹' W
  have hVW : V ⊆ W := fun v hv => by
    have := mem_iInter.1 hv 1
    rwa [map_one] at this
  have hVinv : ∀ g, ∀ v ∈ V, ρ g v ∈ V := fun g v hv => mem_iInter.2 fun f => by
    have := mem_iInter.1 hv (f * g)
    rw [map_mul] at this
    exact this
  have hgood : ∀ v ∈ V, ∀ᶠ v' in 𝓝 v, Good (halfI s) v' := fun v hv => (hW v (hVW hv)).choose
  refine ⟨{
    E := E
    ρ := ρ
    natural := ⟨ε, hρ⟩
    V := V
    isOpen_V := isOpen_iInter_of_finite fun g => hWo.preimage (ρ g).continuous
    zero_mem := mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact hW0
    invariant := hVinv
    j := famJ (halfI s)
    j_zero := famJ_zero _
    smooth := fun v hv => smoothJ_famJ (hgood v hv)
    symmetric := fun g v hv => isHolDiffeo_famJ (halfI s) (autIso g).holo (by
        change (I / 2) • s (ρ g v) = pushAut g ((I / 2) • s v)
        rw [hsρ, map_smul]) (hgood v hv).self_of_nhds (hgood _ (hVinv g v hv)).self_of_nhds
    constant := ⟨U, hUo, hZU, fun v _ x hx => famJ_eq_of_zero _ (by
        ext1 w
        change ((I / 2 : ℂ) • s v).val x w = 0
        rw [Omega01.smul_apply, hsε, hs2 _ x hx]; simp)⟩
    effective := fun v hv => (hW v (hVW hv)).choose_spec }, fun v hv δ => ?_⟩
  exact KSfield_famJ_I (hgood v hv) δ

/-- **Proposition 2.7**: every noded Riemann surface with stable components, with ordered, unordered or
partially ordered marked points, has a good complex deformation `v ↦ j(v)`, and `Dj(v)(iδ) = j(v) Dj(v)δ`. -/
theorem exists_goodDeformation {L : Type} (α : MarkedSurface L) (h : α.Admissible)
    (hst : HasStableComponents α.X α.marks) : ∃ 𝔡 : GoodDeformation α, 𝔡.IsStronglyComplex := by
  have : Finite α.Aut := isStable_of_components h hst
  exact exists_goodDeformation_of_injective h fun V hV hd => dbar_injective h hst _ hV hd

/-- **Proposition 2.8**: for a good deformation there is a small disk structure, invariant under `G`, such that
`j(v) = j` on its discs. -/
theorem exists_smallDisk_of_goodDeformation {L : Type} {α : MarkedSurface L} [Finite α.Aut]
    (𝔡 : GoodDeformation α) : ∃ 𝒟 : SmallDiskStructure α.X, 𝒟.IsInvariant (α.Aut : Set (α.X.Iso α.X)) ∧
      ∀ v ∈ 𝔡.V, ∀ x ∈ 𝒟.union, (𝔡.j v).J x = α.X.j.J x := by
  obtain ⟨U, hUo, hZU, hU⟩ := 𝔡.constant
  obtain ⟨𝒟, h1, h2⟩ := exists_smallDiskStructure_invariant α.X (α.Aut : Set (α.X.Iso α.X))
    (Set.toFinite _) α.Aut.one_mem (fun g hg f hf => α.Aut.mul_mem hf hg)
    (fun g hg => α.Aut.inv_mem hg) (N := fun _ => U) fun x => hUo.mem_nhds (hZU (Or.inr x.2))
  exact ⟨𝒟, h2, fun v hv x hx => hU v hv x (SmallDiskStructure.union_subset h1 hx)⟩

/-- **Propositions 2.7 and 2.8 together.** -/
theorem exists_goodDeformation_smallDisk {L : Type} (α : MarkedSurface L) (h : α.Admissible)
    (hst : HasStableComponents α.X α.marks) :
    ∃ 𝔡 : GoodDeformation α, 𝔡.IsStronglyComplex ∧ ∃ 𝒟 : SmallDiskStructure α.X,
      𝒟.IsInvariant (α.Aut : Set (α.X.Iso α.X)) ∧
        ∀ v ∈ 𝔡.V, ∀ x ∈ 𝒟.union, (𝔡.j v).J x = α.X.j.J x := by
  have : Finite α.Aut := isStable_of_components h hst
  obtain ⟨𝔡, h𝔡⟩ := exists_goodDeformation α h hst
  exact ⟨𝔡, h𝔡, exists_smallDisk_of_goodDeformation 𝔡⟩

end GWMemoir.General
