import SFT.Building.NaturalCyl

/-!
# Natural discs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definition 2.3 and Proposition 2.8: small disk structures which are invariant under the automorphisms; Fish–Hofer, *Lectures on
Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.1: trivial cylinders.

The coordinates of a surface `β` depend on a set `S` of points, for a building the special points; the other points of `Z_β` are additional.

* `exists_invChart`: at a point `z` of a surface `R` with a finite automorphism group there is a holomorphic coordinate `ζ`, `ζ(z) = 0`, with `|ζ ∘ g| = |ζ|` near `z` for all automorphisms `g` with `g(z) = z`. The
  coordinate is the mean value `∑ λ_g⁻¹ φ ∘ g`, `λ_g` the derivative of `g` at `z`. On a sphere with exactly two points `z, z'` of `S` it is a coordinate with the image `ℂ`, defined off `z'`.
* `natChart α z`: such coordinates for all surfaces, chosen such that `|natChart β (g z) (g p)| = |natChart α z p|` for `p` near `z` and every isomorphism `g` (`natChart_iso`).
* **`discChart β S z`**: the coordinate of the component of `z`; **`norm_discChart`**: its absolute value is preserved by the holomorphic open embeddings `f` with `f⁻¹(Z_β) = Z_{β'}`, `f⁻¹(S) = S'`.
* **`eventually_image_disc`**: these embeddings map the disc `{|ζ| ≤ ρ}` at `z` onto the disc at `f(z)`, for all small `ρ`.
* **`exists_cyl_discChart`**: on a sphere with exactly two points `z, z₁` of `S` the coordinates at `z` and `z₁` are `φ` and `μ/φ`, `μ` a constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface

noncomputable section

namespace SFT

/-! ## 1. A coordinate at one point -/

section Point

variable {L : Type} {R : MarkedSurface L} (z : R.X.S)

/-- The automorphisms which preserve the point `z`. -/
def stab : Subgroup R.Aut where
  carrier := {g | (autIso g).φ z = z}
  one_mem' := rfl
  mul_mem' {f g} hf hg := by
    change (autIso f).φ ((autIso g).φ z) = z
    rw [show (autIso g).φ z = z from hg]; exact hf
  inv_mem' {f} hf := by
    change (autIso f).symm.φ z = z
    conv_lhs => rw [← show (autIso f).φ z = z from hf]
    exact (autIso f).symm_apply_apply z

variable {z} {φ : OpenPartialHomeomorph R.X.S ℂ} (hφ : P1soHolChart R.X φ) (hm : z ∈ φ.source) (h0 : φ z = 0)

/-- The automorphism `g` in the coordinate `φ`. -/
def rdAt (φ : OpenPartialHomeomorph R.X.S ℂ) (g : stab z) (w : ℂ) : ℂ := φ ((autIso g.1).φ (φ.symm w))

include hm h0

theorem symm_zero_eq : φ.symm 0 = z := by rw [← h0]; exact φ.left_inv hm

theorem zero_mem_tgt : (0 : ℂ) ∈ φ.target := by rw [← h0]; exact φ.map_source hm

theorem rdAt_zero (g : stab z) : rdAt φ g 0 = 0 := by
  rw [rdAt, symm_zero_eq hm h0, show (autIso g.1).φ z = z from g.2, h0]

include hφ

theorem differentiableAt_rdAt (g : stab z) : DifferentiableAt ℂ (rdAt φ g) 0 :=
  transition_differentiableAt hφ hφ (autIso g.1).1 (zero_mem_tgt hm h0) (by
    change (autIso g.1).φ (φ.symm 0) ∈ φ.source
    rw [symm_zero_eq hm h0, show (autIso g.1).φ z = z from g.2]; exact hm)

/-- The derivatives at `z` are a homomorphism to `ℂ`. -/
def lamHom : stab z →* ℂ where
  toFun g := deriv (rdAt φ g) 0
  map_one' := by
    have h4 : rdAt φ (1 : stab z) =ᶠ[𝓝 0] id := by
      filter_upwards [φ.open_target.mem_nhds (zero_mem_tgt hm h0)] with w hw
      exact φ.right_inv hw
    rw [h4.deriv_eq, deriv_id]
  map_mul' f g := by
    have h1 := (differentiableAt_rdAt hφ hm h0 g).hasDerivAt
    have h2 := (differentiableAt_rdAt hφ hm h0 f).hasDerivAt
    rw [← rdAt_zero hm h0 g] at h2
    have h3 := h2.comp 0 h1
    have hcont : ContinuousAt (fun w => (autIso g.1).φ (φ.symm w)) 0 := (autIso g.1).φ.continuous.continuousAt.comp (φ.continuousAt_symm (zero_mem_tgt hm h0))
    have h4 : rdAt φ (f * g) =ᶠ[𝓝 0] rdAt φ f ∘ rdAt φ g := by
      filter_upwards [hcont.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [symm_zero_eq hm h0, show (autIso g.1).φ z = z from g.2]; exact hm))] with w hw
      simp only [comp_apply, rdAt]
      rw [φ.left_inv hw]; rfl
    rw [h4.deriv_eq, h3.deriv, rdAt_zero hm h0]

/-- The derivatives have absolute value `1`. -/
theorem norm_lamHom (hfin : Finite R.Aut) (g : stab z) : ‖lamHom hφ hm h0 g‖ = 1 := (MonoidHom.isOfFinOrder (lamHom hφ hm h0) (isOfFinOrder_of_finite g)).norm_eq_one

end Point

/-- The component is a sphere with exactly two points `z`, `z'` with the label `true`. -/
def HasCyl (R : MarkedSurface Bool) (z : R.X.S) : Prop := ∃ (z' : R.X.S) (φ φ' : OpenPartialHomeomorph R.X.S ℂ), R.P true = {z, z'} ∧ CylChart z z' φ φ'

section Point

variable {R : MarkedSurface Bool}

theorem iso_snd {R' : MarkedSurface Bool} (g : MarkedSurface.Iso R R') {z z' : R.X.S} {w w' : R'.X.S} (h : R.P true = {z, z'}) (h' : R'.P true = {w, w'}) (hne : z ≠ z') (hg : g.φ z = w) : g.φ z' = w' := by
  have h1 : g.φ z' ∈ R'.P true := by rw [← g.2 true]; exact mem_image_of_mem _ (by rw [h]; exact Or.inr rfl)
  rw [h'] at h1
  exact h1.resolve_left fun e => hne (g.φ.injective (hg.trans e.symm))

variable (z : R.X.S) in
/-- **A coordinate at `z` whose absolute value is invariant** under the automorphisms which preserve `z`. -/
theorem exists_invChart : ∃ ζ : OpenPartialHomeomorph R.X.S ℂ, P1soHolChart R.X ζ ∧ z ∈ ζ.source ∧ ζ z = 0 ∧
    (Finite R.Aut → ∀ g : MarkedSurface.Iso R R, g.φ z = z → ∀ᶠ p in 𝓝 z, ‖ζ (g.φ p)‖ = ‖ζ p‖) ∧ (HasCyl R z → ∃ z' ζ', R.P true = {z, z'} ∧ CylChart z z' ζ ζ') := by
  classical
  by_cases hcyl : HasCyl R z
  · obtain ⟨z', φ, φ', hS, hc⟩ := hcyl
    refine ⟨φ, hc.hol, hc.mem, hc.zero, fun hfin g hg => ?_, fun _ => ⟨z', φ', hS, hc⟩⟩
    obtain ⟨μ, -, h1⟩ := hc.exists_mul hc g.1 hg (iso_snd g hS hS hc.ne hg)
    let h : stab z := ⟨g.aut, hg⟩
    have h2 : rdAt φ h = fun w => μ * w := funext fun w => by
      refine (h1 (φ.symm w) (φ.map_target (hc.mem_target w))).trans ?_
      rw [φ.right_inv (hc.mem_target w)]
    have h3 : ‖μ‖ = 1 := by
      rw [← norm_lamHom hc.hol hc.mem hc.zero hfin h]
      change _ = ‖deriv (rdAt φ h) 0‖
      rw [h2, deriv_const_mul_id']
    filter_upwards [φ.open_source.mem_nhds hc.mem] with p hp
    refine (congrArg norm (h1 p hp)).trans ?_
    rw [norm_mul, h3, one_mul]
  obtain ⟨φ, hφ, hm, h0⟩ := p1so_exists_holChart R.X z
  by_cases hfin : Finite R.Aut
  swap
  · exact ⟨φ, hφ, hm, h0, fun h => (hfin h).elim, fun h => (hcyl h).elim⟩
  have := Fintype.ofFinite (stab z)
  let l := lamHom hφ hm h0
  have hl : ∀ g, l g ≠ 0 := fun g h => by
    have h1 := map_mul l g g⁻¹
    rw [mul_inv_cancel, map_one, h, zero_mul] at h1
    exact one_ne_zero h1
  have hl1 : ∀ g, ‖l g‖ = 1 := norm_lamHom hφ hm h0 hfin
  let f : ℂ → ℂ := fun w => ∑ g : stab z, (l g)⁻¹ * rdAt φ g w
  let Ω : Set ℂ := ⋂ g : stab z, φ.target ∩ φ.symm ⁻¹' ((autIso g.1).φ ⁻¹' φ.source)
  have hΩ : IsOpen Ω := isOpen_iInter_of_finite fun g => φ.symm.isOpen_inter_preimage (φ.open_source.preimage (autIso g.1).φ.continuous)
  have hΩ0 : (0 : ℂ) ∈ Ω := mem_iInter.2 fun g => ⟨zero_mem_tgt hm h0, by
    rw [mem_preimage, symm_zero_eq hm h0, mem_preimage, show (autIso g.1).φ z = z from g.2]; exact hm⟩
  have hf : DifferentiableOn ℂ f Ω := fun w hw => by
    refine (DifferentiableAt.fun_sum fun g _ => ?_).differentiableWithinAt
    have := mem_iInter.1 hw g
    exact (transition_differentiableAt hφ hφ (autIso g.1).1 this.1 this.2).const_mul _
  have hf' : deriv f 0 ≠ 0 := by
    have : HasDerivAt f (∑ g : stab z, (l g)⁻¹ * l g) 0 := HasDerivAt.fun_sum fun g _ => ((differentiableAt_rdAt hφ hm h0 g).hasDerivAt).const_mul _
    rw [this.deriv, Finset.sum_congr rfl fun g _ => inv_mul_cancel₀ (hl g), Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨e, he, he0, heΩ, hed⟩ := exists_coordinate hΩ hΩ0 hf hf'
  have hs : ∀ p, p ∈ (φ ≫ₕ e).source ↔ p ∈ φ.source ∧ φ p ∈ e.source := fun p => by rw [OpenPartialHomeomorph.trans_source]; rfl
  have hv : ∀ p ∈ φ.source, (φ ≫ₕ e) p = ∑ g : stab z, (l g)⁻¹ * φ ((autIso g.1).φ p) := fun p hp => by
    change e (φ p) = _
    rw [he]
    exact Finset.sum_congr rfl fun g _ => by rw [rdAt, φ.left_inv hp]
  refine ⟨φ ≫ₕ e, holChart_comp hφ (by rw [he]; exact hf.mono heΩ) hed, (hs z).2 ⟨hm, by rw [h0]; exact he0⟩, ?_, fun _ g hg => ?_, fun h => (hcyl h).elim⟩
  · rw [hv z hm]
    exact Finset.sum_eq_zero fun g _ => by rw [show (autIso g.1).φ z = z from g.2, h0, mul_zero]
  · let h : stab z := ⟨g.aut, hg⟩
    have a1 : ∀ᶠ p in 𝓝 z, g.φ p ∈ φ.source := g.φ.continuous.continuousAt.eventually (φ.open_source.mem_nhds (by rw [hg]; exact hm))
    filter_upwards [a1, φ.open_source.mem_nhds hm] with p hp hp'
    have key : (φ ≫ₕ e) (g.φ p) = l h * (φ ≫ₕ e) p := by
      rw [hv _ hp, hv _ hp', Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun g' _ => ?_) (Equiv.sum_comp (Equiv.mulRight h) _)
      change _ = l h * ((l (g' * h))⁻¹ * φ ((autIso g'.1).φ (g.φ p)))
      rw [map_mul, mul_inv]
      have := hl h
      field_simp
    rw [key, norm_mul, hl1, one_mul]

end Point

/-! ## 2. The coordinates of all surfaces -/

/-- A surface with a point. -/
structure Pointed where
  α : MarkedSurface Bool
  z : α.X.S

/-- Isomorphic surfaces with a point. -/
def pointedSetoid : Setoid Pointed :=
  ⟨fun a b => ∃ g : MarkedSurface.Iso a.α b.α, g.φ a.z = b.z, fun _ => ⟨MarkedSurface.Iso.refl _, rfl⟩, fun ⟨g, h⟩ => ⟨g.symm, by rw [← h]; exact g.symm_apply_apply _⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g.trans g', by rw [← h', ← h]; rfl⟩⟩

/-- The surface with a point which is chosen in a class. -/
def pointedRep (q : Quotient pointedSetoid) : Pointed := q.out

theorem exists_iso_pointedRep (a : Pointed) : ∃ g : MarkedSurface.Iso a.α (pointedRep (Quotient.mk pointedSetoid a)).α, g.φ a.z = (pointedRep (Quotient.mk pointedSetoid a)).z :=
  pointedSetoid.symm (Quotient.exact (Quotient.out_eq (Quotient.mk pointedSetoid a)))

/-- The coordinate of a chosen surface. -/
def repChart (a : Pointed) : OpenPartialHomeomorph a.α.X.S ℂ := (exists_invChart a.z).choose

theorem repChart_spec (a : Pointed) : P1soHolChart a.α.X (repChart a) ∧ a.z ∈ (repChart a).source ∧ repChart a a.z = 0 ∧
    (Finite a.α.Aut → ∀ g : MarkedSurface.Iso a.α a.α, g.φ a.z = a.z → ∀ᶠ p in 𝓝 a.z, ‖repChart a (g.φ p)‖ = ‖repChart a p‖) ∧
    (HasCyl a.α a.z → ∃ z' ζ', a.α.P true = {a.z, z'} ∧ CylChart a.z z' (repChart a) ζ') := (exists_invChart a.z).choose_spec

/-- The coordinates on spheres with two points are preserved by isomorphisms. -/
theorem exists_pull_cyl {R R' : MarkedSurface Bool} (u : MarkedSurface.Iso R R') {z : R.X.S} {w' : R'.X.S} {ψ ψ' : OpenPartialHomeomorph R'.X.S ℂ} (hS : R'.P true = {u.φ z, w'}) (h : CylChart (u.φ z) w' ψ ψ') :
    ∃ z', R.P true = {z, z'} ∧ ∀ φ : OpenPartialHomeomorph R.X.S ℂ, HolChart R.X.j φ → (∀ p, φ p = ψ (u.φ p)) → (∀ p, p ∈ φ.source ↔ u.φ p ∈ ψ.source) → ∃ φ', CylChart z z' φ φ' := by
  obtain ⟨z', rfl⟩ := u.φ.surjective w'
  refine ⟨z', ?_, fun φ h1 h2 h3 => ?_⟩
  · refine u.φ.injective.image_injective ?_
    exact (u.2 true).trans (hS.trans (image_pair _ _ _).symm)
  · obtain ⟨φ', b1, -, b3, b4⟩ := (isoEmb u).holChart_comp (ψ := ψ') ⟨h.hol'.smooth, h.hol'.smooth_symm, h.hol'.holo⟩ (y := z') h.symm.mem
    exact ⟨φ', h.of_iso u.1 rfl rfl ⟨h1.smooth, h1.smooth_symm, h1.holo⟩ ⟨b1.smooth, b1.smooth_symm, b1.holo⟩ h2 h3 b3 b4⟩

theorem HasCyl.of_iso {R R' : MarkedSurface Bool} (u : MarkedSurface.Iso R R') {z : R.X.S} (h : HasCyl R' (u.φ z)) : HasCyl R z := by
  obtain ⟨w', ψ, ψ', hS, hc⟩ := h
  obtain ⟨z', h1, h2⟩ := exists_pull_cyl u hS hc
  obtain ⟨φ, b1, -, b3, b4⟩ := (isoEmb u).holChart_comp (ψ := ψ) ⟨hc.hol.smooth, hc.hol.smooth_symm, hc.hol.holo⟩ (y := z) hc.mem
  obtain ⟨φ', h3⟩ := h2 φ b1 b3 b4
  exact ⟨z', φ, φ', h1, h3⟩

theorem exists_natChart (a : Pointed) : ∃ ζ : OpenPartialHomeomorph a.α.X.S ℂ, HolChart a.α.X.j ζ ∧ a.z ∈ ζ.source ∧
    (∀ p, ζ p = repChart (pointedRep (Quotient.mk pointedSetoid a)) ((exists_iso_pointedRep a).choose.φ p)) ∧ (HasCyl a.α a.z → ∃ z' ζ', a.α.P true = {a.z, z'} ∧ CylChart a.z z' ζ ζ') := by
  have h := repChart_spec (pointedRep (Quotient.mk pointedSetoid a))
  obtain ⟨ζ, h1, h2, h3, h4⟩ := (isoEmb (exists_iso_pointedRep a).choose).holChart_comp (ψ := repChart (pointedRep (Quotient.mk pointedSetoid a))) ⟨h.1.smooth, h.1.smooth_symm, h.1.holo⟩ (y := a.z)
    (by
      change (exists_iso_pointedRep a).choose.φ a.z ∈ _
      rw [(exists_iso_pointedRep a).choose_spec]; exact h.2.1)
  refine ⟨ζ, h1, h2, h3, fun hcyl => ?_⟩
  have hu : (exists_iso_pointedRep a).choose.φ a.z = _ := (exists_iso_pointedRep a).choose_spec
  have h5 : HasCyl (pointedRep (Quotient.mk pointedSetoid a)).α (pointedRep (Quotient.mk pointedSetoid a)).z := by
    refine HasCyl.of_iso (exists_iso_pointedRep a).choose.symm ?_
    have e : (exists_iso_pointedRep a).choose.symm.φ (pointedRep (Quotient.mk pointedSetoid a)).z = a.z :=
      (congrArg (exists_iso_pointedRep a).choose.symm.φ hu).symm.trans (MarkedSurface.Iso.symm_apply_apply _ _)
    rw [e]; exact hcyl
  obtain ⟨w', ζ', c1, c2⟩ := h.2.2.2.2 h5
  rw [← hu] at c1 c2
  obtain ⟨z', d1, d2⟩ := exists_pull_cyl (exists_iso_pointedRep a).choose c1 c2
  obtain ⟨φ', d3⟩ := d2 ζ h1 h3 h4
  exact ⟨z', φ', d1, d3⟩

/-- **The natural coordinate at a point**, for surfaces with marked points without order. -/
def natChart (α : MarkedSurface Bool) (z : α.X.S) : OpenPartialHomeomorph α.X.S ℂ := (exists_natChart ⟨α, z⟩).choose

section Nat

variable {α β : MarkedSurface Bool}

theorem natChart_hol (z : α.X.S) : HolChart α.X.j (natChart α z) := (exists_natChart ⟨α, z⟩).choose_spec.1

theorem mem_natChart (z : α.X.S) : z ∈ (natChart α z).source := (exists_natChart ⟨α, z⟩).choose_spec.2.1

theorem natChart_zero (z : α.X.S) : natChart α z z = 0 := by
  rw [natChart, (exists_natChart ⟨α, z⟩).choose_spec.2.2.1, (exists_iso_pointedRep ⟨α, z⟩).choose_spec]
  exact (repChart_spec _).2.2.1

theorem natChart_cyl {z : α.X.S} (h : HasCyl α z) : ∃ z' ζ', α.P true = {z, z'} ∧ CylChart z z' (natChart α z) ζ' := (exists_natChart ⟨α, z⟩).choose_spec.2.2.2 h

theorem norm_natChart_eq (hst : β.IsStable) {w : β.X.S} {q : Quotient pointedSetoid} (hq : q = Quotient.mk pointedSetoid ⟨β, w⟩) (v : MarkedSurface.Iso β (pointedRep q).α) (hv : v.φ w = (pointedRep q).z) :
    ∀ᶠ p in 𝓝 w, ‖natChart β w p‖ = ‖repChart (pointedRep q) (v.φ p)‖ := by
  subst hq
  let u := (exists_iso_pointedRep ⟨β, w⟩).choose
  have hu : u.φ w = _ := (exists_iso_pointedRep ⟨β, w⟩).choose_spec
  have h1 : (v.symm.trans u).φ (pointedRep (Quotient.mk pointedSetoid ⟨β, w⟩)).z = (pointedRep (Quotient.mk pointedSetoid ⟨β, w⟩)).z := by
    rw [← hv, MarkedSurface.Iso.trans_apply, v.symm_apply_apply, hu, hv]
  have h2 := (repChart_spec (pointedRep (Quotient.mk pointedSetoid ⟨β, w⟩))).2.2.2.1 (hst.of_iso v) _ h1
  rw [← hv] at h2
  filter_upwards [v.φ.continuous.continuousAt.eventually h2] with p hp
  rw [← hp, MarkedSurface.Iso.trans_apply, v.symm_apply_apply]
  exact congrArg norm ((exists_natChart ⟨β, w⟩).choose_spec.2.2.1 p)

/-- **The absolute values of the natural coordinates agree under isomorphisms.** -/
theorem natChart_iso (hst : α.IsStable) (g : MarkedSurface.Iso α β) (z : α.X.S) : ∀ᶠ p in 𝓝 z, ‖natChart β (g.φ z) (g.φ p)‖ = ‖natChart α z p‖ := by
  obtain ⟨u, hu⟩ := exists_iso_pointedRep ⟨α, z⟩
  have hq : Quotient.mk pointedSetoid ⟨α, z⟩ = Quotient.mk pointedSetoid ⟨β, g.φ z⟩ := Quotient.sound (s := pointedSetoid) ⟨g, rfl⟩
  have h1 := norm_natChart_eq (hst.of_iso g) hq (g.symm.trans u) (by rw [MarkedSurface.Iso.trans_apply, g.symm_apply_apply]; exact hu)
  filter_upwards [g.φ.continuous.continuousAt.eventually h1, norm_natChart_eq hst rfl u hu] with p hp hp'
  rw [hp, hp', MarkedSurface.Iso.trans_apply, g.symm_apply_apply]

end Nat

/-! ## 3. The coordinates of noded surfaces -/

section Emb

variable {X X' : NodalSurface 0} {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 X'.S} (e : HolEmb k' k)

/-- A holomorphic coordinate of the image of an embedding. -/
theorem HolEmb.exists_pushChart {φ : OpenPartialHomeomorph X'.S ℂ} (hφ : HolChart k' φ) {y : X'.S} (hy : y ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph X.S ℂ, HolChart k ψ ∧ e.f y ∈ ψ.source ∧ (∀ p, ψ (e.f p) = φ p) ∧ ψ.source = e.f '' φ.source ∧ ψ.target = φ.target ∧ ∀ w ∈ φ.target, ψ.symm w = e.f (φ.symm w) := by
  have : Nonempty X'.S := ⟨y⟩
  set c := e.emb.toOpenPartialHomeomorph with hc
  have ht : ∀ p, e.f p ∈ c.target := fun p => by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨p, rfl⟩
  have hsym : ∀ p, c.symm (e.f p) = p := fun p => e.inj (c.right_inv (ht p))
  have hv : ∀ p, (c.symm ≫ₕ φ) (e.f p) = φ p := fun p => congrArg φ (hsym p)
  have hsrc : ∀ x ∈ (c.symm ≫ₕ φ).source, ∃ p ∈ φ.source, e.f p = x := fun x hx => by
    rw [OpenPartialHomeomorph.trans_source] at hx
    have h1 : x ∈ c.target := hx.1
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at h1
    obtain ⟨p, rfl⟩ := h1
    have h2 : c.symm (e.f p) ∈ φ.source := hx.2
    exact ⟨p, by rwa [hsym] at h2, rfl⟩
  have hg : ∀ p, (c.symm ≫ₕ φ) =ᶠ[𝓝 (e.f p)] fun x => φ (e.g x) := fun p => by
    filter_upwards [e.emb.isOpen_range.mem_nhds ⟨p, rfl⟩] with x hx
    obtain ⟨p', rfl⟩ := hx
    rw [hv, e.left]
  have hsm : ∀ p ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ (e.g (e.f p)) := fun p hp => by rw [e.left]; exact hφ.smooth p hp
  have hmem : ∀ p ∈ φ.source, e.f p ∈ (c.symm ≫ₕ φ).source := fun p hp => by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨ht p, ?_⟩
    change c.symm (e.f p) ∈ φ.source
    rwa [hsym]
  have hT : (c.symm ≫ₕ φ).target = φ.target := by
    refine Subset.antisymm (fun w hw => ?_) fun w hw => ?_
    · rw [OpenPartialHomeomorph.trans_target] at hw; exact hw.1
    · have h1 := (c.symm ≫ₕ φ).map_source (hmem _ (φ.map_target hw))
      rwa [hv, φ.right_inv hw] at h1
  refine ⟨c.symm ≫ₕ φ, ⟨fun x hx => ?_, fun w hw => ?_, fun x hx v => ?_⟩, hmem y hy, hv, Subset.antisymm (fun x hx => hsrc x hx) (by rintro _ ⟨p, hp, rfl⟩; exact hmem p hp), hT, fun w hw => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hsrc x hx
    exact ((hsm p hp).comp _ (e.smooth_g p)).congr_of_eventuallyEq (hg p)
  · rw [OpenPartialHomeomorph.trans_target] at hw
    exact (e.smooth _).comp w (hφ.smooth_symm w hw.1)
  · obtain ⟨p, hp, rfl⟩ := hsrc x hx
    have h1 : ∀ w, dC (c.symm ≫ₕ φ) (e.f p) w = dC φ p (tf e.g (e.f p) w) := fun w => by
      rw [dC_congr (hg p)]
      have h2 := congrArg (fun L : E2 →L[ℝ] ℂ => L w) (mfderiv_comp (e.f p) ((hsm p hp).mdifferentiableAt (by simp)) ((e.smooth_g p).mdifferentiableAt (by simp)))
      refine Eq.trans h2 ?_
      change dC φ (e.g (e.f p)) _ = _
      rw [e.left]; rfl
    rw [h1, h1, e.holo_g, hφ.holo p hp]
  · have h1 := (c.symm ≫ₕ φ).left_inv (hmem _ (φ.map_target hw))
    rwa [hv, φ.right_inv hw] at h1

end Emb

section Disc

variable {L L' : Type} (β : MarkedSurface L) (S : Set β.X.S)

/-- The component `C` with the points of `S` and of `Z` on it. -/
abbrev pieceS (C : ConnectedComponents β.X.S) : MarkedSurface Bool := ⟨compX β.X C, fun b => (compι β.X C).f ⁻¹' (if b then S else β.Z)⟩

variable {β S}

theorem isStable_pieceS {C : ConnectedComponents β.X.S} (h : (piece β C).IsStable) : (pieceS β S C).IsStable := by
  have : Finite (piece β C).Aut := h
  exact Finite.of_injective (β := (piece β C).Aut) (fun g => ⟨g.1, fun _ => g.2 false⟩) fun g g' h => Subtype.ext (congrArg (fun a : (piece β C).Aut => a.1) h)

theorem exists_pieceS_iso {β' : MarkedSurface L'} {S' : Set β'.X.S} (f : HolEmb β'.X.j β.X.j) (hZ : f.f ⁻¹' β.Z = β'.Z) (hS : f.f ⁻¹' S = S') (C' : ConnectedComponents β'.X.S) :
    ∃ (C : ConnectedComponents β.X.S) (g : MarkedSurface.Iso (pieceS β' S' C') (pieceS β S C)), ∀ y, (compι β.X C).f (g.φ y) = f.f ((compι β'.X C').f y) := by
  obtain ⟨C, g, hg⟩ := exists_piece_iso f hZ C'
  refine ⟨C, ⟨g.1, fun b => ?_⟩, hg⟩
  cases b with
  | false => exact g.2 ()
  | true =>
    have h1 : (compι β'.X C').f ⁻¹' S' = g.φ ⁻¹' ((compι β.X C).f ⁻¹' S) := by
      ext y
      change _ ↔ (compι β.X C).f (g.φ y) ∈ S
      rw [hg, ← hS]; rfl
    change g.φ '' ((compι β'.X C').f ⁻¹' S') = (compι β.X C).f ⁻¹' S
    rw [h1]; exact image_preimage_eq _ g.φ.surjective

variable (β S)

theorem exists_discChart (z : β.X.S) : ∃ ψ : OpenPartialHomeomorph β.X.S ℂ, HolChart β.X.j ψ ∧ z ∈ ψ.source ∧ ψ z = 0 ∧
    ∃ y : (pieceS β S (ConnectedComponents.mk z)).X.S, (compι β.X _).f y = z ∧ (∀ p, ψ ((compι β.X _).f p) = natChart (pieceS β S (ConnectedComponents.mk z)) y p) ∧
      ψ.source = (compι β.X _).f '' (natChart (pieceS β S (ConnectedComponents.mk z)) y).source ∧ ψ.target = (natChart (pieceS β S (ConnectedComponents.mk z)) y).target ∧
      ∀ w ∈ (natChart (pieceS β S (ConnectedComponents.mk z)) y).target, ψ.symm w = (compι β.X _).f ((natChart (pieceS β S (ConnectedComponents.mk z)) y).symm w) := by
  obtain ⟨y, hy⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk z = ConnectedComponents.mk z)
  obtain ⟨ψ, h1, h2, h3, h4⟩ := (compι β.X _).exists_pushChart (natChart_hol (α := pieceS β S (ConnectedComponents.mk z)) y) (mem_natChart (α := pieceS β S (ConnectedComponents.mk z)) y)
  rw [hy] at h2
  exact ⟨ψ, h1, h2, by conv_lhs => rw [← hy]
                       rw [h3]; exact natChart_zero (α := pieceS β S (ConnectedComponents.mk z)) y, y, hy, h3, h4⟩

/-- **The natural coordinate at `z`.** -/
def discChart (z : β.X.S) : OpenPartialHomeomorph β.X.S ℂ := (exists_discChart β S z).choose

variable {β S}

theorem discChart_hol (z : β.X.S) : HolChart β.X.j (discChart β S z) := (exists_discChart β S z).choose_spec.1

theorem mem_discChart (z : β.X.S) : z ∈ (discChart β S z).source := (exists_discChart β S z).choose_spec.2.1

theorem discChart_zero (z : β.X.S) : discChart β S z z = 0 := (exists_discChart β S z).choose_spec.2.2.1

theorem discChart_spec {z : β.X.S} {C : ConnectedComponents β.X.S} (hC : C = ConnectedComponents.mk z) (y : (pieceS β S C).X.S) (hy : (compι β.X C).f y = z) :
    (∀ p, discChart β S z ((compι β.X C).f p) = natChart (pieceS β S C) y p) ∧ (discChart β S z).source = (compι β.X C).f '' (natChart (pieceS β S C) y).source ∧
      (discChart β S z).target = (natChart (pieceS β S C) y).target ∧ ∀ w ∈ (natChart (pieceS β S C) y).target, (discChart β S z).symm w = (compι β.X C).f ((natChart (pieceS β S C) y).symm w) := by
  subst hC
  obtain ⟨y', h1, h2⟩ := (exists_discChart β S z).choose_spec.2.2.2
  obtain rfl : y' = y := (compι β.X _).inj (h1.trans hy.symm)
  exact h2

theorem discChart_compι {C : ConnectedComponents β.X.S} (y : (pieceS β S C).X.S) (p : (pieceS β S C).X.S) : discChart β S ((compι β.X C).f y) ((compι β.X C).f p) = natChart (pieceS β S C) y p :=
  (discChart_spec (mk_compι y).symm y rfl).1 p

/-- **The absolute value of the natural coordinates is preserved by holomorphic open embeddings.** -/
theorem norm_discChart {β' : MarkedSurface L'} {S' : Set β'.X.S} (f : HolEmb β'.X.j β.X.j) (hZ : f.f ⁻¹' β.Z = β'.Z) (hS : f.f ⁻¹' S = S') (hst : ∀ C, (piece β' C).IsStable) (z : β'.X.S) :
    ∀ᶠ p in 𝓝 z, ‖discChart β S (f.f z) (f.f p)‖ = ‖discChart β' S' z p‖ := by
  obtain ⟨y, hy⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk z = ConnectedComponents.mk z)
  obtain ⟨C, g, hg⟩ := exists_pieceS_iso f hZ hS (ConnectedComponents.mk z)
  have h1 := natChart_iso (isStable_pieceS (hst _)) g y
  rw [← hy, ← (compι β'.X _).emb.map_nhds_eq, eventually_map]
  filter_upwards [h1] with p hp
  rw [← hg, ← hg, discChart_compι, discChart_compι, hp]

variable (β S) in
/-- The disc `{|ζ| ≤ ρ}` at `z`. -/
def natDisc (z : β.X.S) (ρ : ℝ) : Set β.X.S := (discChart β S z).symm '' closedBall 0 ρ

/-- The discs are small. -/
theorem eventually_natDisc (z : β.X.S) {N : Set β.X.S} (hN : N ∈ 𝓝 z) : ∀ᶠ ρ in 𝓝 (0 : ℝ), closedBall 0 ρ ⊆ (discChart β S z).target ∧ natDisc β S z ρ ⊆ N := by
  have h0 : (discChart β S z).symm 0 = z := by rw [← discChart_zero (S := S) z]; exact (discChart β S z).left_inv (mem_discChart z)
  have h1 : (0 : ℂ) ∈ (discChart β S z).target := by rw [← discChart_zero (S := S) z]; exact (discChart β S z).map_source (mem_discChart z)
  have h2 : (discChart β S z).target ∩ (discChart β S z).symm ⁻¹' N ∈ 𝓝 (0 : ℂ) :=
    inter_mem ((discChart β S z).open_target.mem_nhds h1) (((discChart β S z).continuousAt_symm h1).preimage_mem_nhds (by rwa [h0]))
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
  filter_upwards [Iio_mem_nhds hr] with ρ hρ
  have h3 := (closedBall_subset_closedBall (le_of_lt hρ)).trans hr'
  exact ⟨fun w hw => (h3 hw).1, by rintro _ ⟨w, hw, rfl⟩; exact (h3 hw).2⟩

/-- **The discs are mapped onto the discs**, for all small radii. -/
theorem eventually_image_disc {β' : MarkedSurface L'} {S' : Set β'.X.S} (f : HolEmb β'.X.j β.X.j) (hZ : f.f ⁻¹' β.Z = β'.Z) (hS : f.f ⁻¹' S = S') (hst : ∀ C, (piece β' C).IsStable) (z : β'.X.S) :
    ∀ᶠ ρ in 𝓝 (0 : ℝ), f.f '' natDisc β' S' z ρ = natDisc β S (f.f z) ρ := by
  have h1 := (norm_discChart f hZ hS hst z).and ((eventually_mem_set.2 ((discChart β' S' z).open_source.mem_nhds (mem_discChart z))).and
    (f.smooth.continuous.continuousAt.eventually ((discChart β S (f.f z)).open_source.mem_nhds (mem_discChart (f.f z)))))
  obtain ⟨W, hW, hW'⟩ := eventually_iff_exists_mem.1 h1
  filter_upwards [eventually_natDisc z hW, eventually_natDisc (f.f z) (f.emb.isOpenMap.image_mem_nhds hW)] with ρ a1 a2
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have b1 := hW' _ (a1.2 ⟨w, hw, rfl⟩)
    refine ⟨discChart β S (f.f z) (f.f ((discChart β' S' z).symm w)), ?_, (discChart β S (f.f z)).left_inv b1.2.2⟩
    rw [mem_closedBall_zero_iff, b1.1, (discChart β' S' z).right_inv (a1.1 hw)]
    exact mem_closedBall_zero_iff.1 hw
  · obtain ⟨p, hp, rfl⟩ := a2.2 hx
    obtain ⟨w, hw, hwp⟩ := hx
    have b1 := hW' p hp
    refine ⟨p, ⟨discChart β' S' z p, ?_, (discChart β' S' z).left_inv b1.2.1⟩, rfl⟩
    rw [mem_closedBall_zero_iff, ← b1.1, ← hwp, (discChart β S (f.f z)).right_inv (a2.1 hw)]
    exact mem_closedBall_zero_iff.1 hw

/-! ## 4. Spheres with two punctures -/

/-- **The coordinates on a sphere with exactly two points `z`, `z₁` of `S`** are `φ` and `μ φ'` with `φ' = 1/φ`, for a constant `μ`. The other points of `Z` play no role. -/
theorem exists_cyl_discChart {z z₁ : β.X.S} (hs : SimplyConnectedSpace (connectedComponent z)) (hne : z ≠ z₁) (hS : S ∩ connectedComponent z = {z, z₁}) :
    ∃ (φ' : OpenPartialHomeomorph β.X.S ℂ) (μ : ℂ), μ ≠ 0 ∧ (NodedSurface.ofNodal β.X).IsCylCoord z z₁ (discChart β S z) φ' ∧ (discChart β S z₁).target = univ ∧ ∀ w, (discChart β S z₁).symm w = φ'.symm (μ⁻¹ * w) := by
  set C := ConnectedComponents.mk z with hC
  have hz1 : z₁ ∈ connectedComponent z := (hS.symm ▸ Or.inr rfl : z₁ ∈ S ∩ connectedComponent z).2
  have hC1 : ConnectedComponents.mk z₁ = C := ConnectedComponents.coe_eq_coe'.2 hz1
  obtain ⟨y, hy⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk z = C)
  obtain ⟨y₁, hy₁⟩ := mem_range_compι.2 hC1
  have hr : range (compι β.X C).f = connectedComponent z := by
    ext p; rw [mem_range_compι]; exact ConnectedComponents.coe_eq_coe'
  have hsc : SimplyConnectedSpace (compX β.X C).S :=
    ((compι β.X C).emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).toHomotopyEquiv.simplyConnectedSpace
  have hyne : y ≠ y₁ := fun h => hne (by rw [← hy, ← hy₁, h])
  have hP : (pieceS β S C).P true = {y, y₁} := by
    ext p
    change (compι β.X C).f p ∈ S ↔ _
    have h1 : (compι β.X C).f p ∈ S ↔ (compι β.X C).f p ∈ S ∩ connectedComponent z := ⟨fun h => ⟨h, hr ▸ mem_range_self p⟩, fun h => h.1⟩
    rw [h1, hS, mem_insert_iff, mem_singleton_iff, mem_insert_iff, mem_singleton_iff, ← hy, ← hy₁, (compι β.X C).inj.eq_iff, (compι β.X C).inj.eq_iff]
  obtain ⟨φ₀, φ₀', h0⟩ := exists_cylChart hsc hyne
  obtain ⟨y₂, ζ', h2, h3⟩ := natChart_cyl (α := pieceS β S C) (z := y) ⟨y₁, φ₀, φ₀', hP, h0⟩
  obtain ⟨y₃, ζ₁', h4, h5⟩ := natChart_cyl (α := pieceS β S C) (z := y₁) ⟨y, φ₀', φ₀, hP.trans (pair_comm _ _), h0.symm⟩
  have e2 : y₂ = y₁ := ((h2.symm.trans hP) ▸ Or.inr rfl : y₂ ∈ ({y, y₁} : Set (compX β.X C).S)).resolve_left h3.ne.symm
  have e3 : y₃ = y := ((h4.symm.trans hP) ▸ Or.inr rfl : y₃ ∈ ({y, y₁} : Set (compX β.X C).S)).resolve_right h5.ne.symm
  subst e2 e3
  obtain ⟨μ, hμ, hm⟩ := h3.symm.exists_mul h5 (NodalSurface.Iso.refl _) rfl rfl
  obtain ⟨a1, a2, a3, a4⟩ := discChart_spec (S := S) hC y₃ hy
  obtain ⟨-, -, b3, b4⟩ := discChart_spec (S := S) hC1.symm y₂ hy₁
  obtain ⟨φ', c1, c2, c3, c4, c5, c6⟩ := (compι β.X C).exists_pushChart (φ := ζ') (y := y₂) ⟨h3.hol'.smooth, h3.hol'.smooth_symm, h3.hol'.holo⟩ h3.symm.mem
  have hφ' : P1soHolChart β.X φ' := ⟨c1.smooth, c1.smooth_symm, c1.holo⟩
  have hφ : P1soHolChart β.X (discChart β S z) := ⟨(discChart_hol z).smooth, (discChart_hol z).smooth_symm, (discChart_hol z).holo⟩
  have hsymm : ∀ w, (natChart (pieceS β S C) y₂).symm w = ζ'.symm (μ⁻¹ * w) := fun w => by
    have d1 : ζ'.symm (μ⁻¹ * w) ∈ ζ'.source := ζ'.map_target (h3.symm.mem_target _)
    have d2 : natChart (pieceS β S C) y₂ (ζ'.symm (μ⁻¹ * w)) = w := (hm _ d1).trans (by rw [ζ'.right_inv (h3.symm.mem_target _), mul_inv_cancel_left₀ hμ])
    have d3 : ζ'.symm (μ⁻¹ * w) ∈ (natChart (pieceS β S C) y₂).source := by rw [h5.source, ← h3.source']; exact d1
    conv_lhs => rw [← d2]
    exact (natChart (pieceS β S C) y₂).left_inv d3
  refine ⟨φ', μ, hμ, ⟨hφ.isHolChart (mem_discChart z) (discChart_zero z), hφ'.isHolChart (hy₁ ▸ c2) (by rw [← hy₁, c3]; exact h3.zero'), a3.trans h3.target, c5.trans h3.target', ?_, fun w hw => ?_⟩,
    b3.trans h5.target, fun w => ?_⟩
  · refine a2.trans ?_
    rw [h3.source, image_compl_eq_range_sdiff_image (compι β.X C).inj, hr, image_singleton, hy₁]; rfl
  · exact ((c6 w (h3.symm.mem_target w)).trans (congrArg _ (h3.inv w hw))).trans (a4 _ (h3.mem_target _)).symm
  · rw [b4 w (h5.mem_target w), c6 _ (h3.symm.mem_target _), hsymm]

end Disc

end SFT
