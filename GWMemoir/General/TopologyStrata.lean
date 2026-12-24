import GWMemoir.General.DeformationStable

/-!
# Countably many deformations contain all stable surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4, Lemmas 3.32–3.34 (the countable set of
types of noded surfaces with their complex structures), with Theorems 2.2 and 2.13.

The members `α_{(0,v)}` of a uniformizing family are the surfaces `(S, j(v), M, D)`; they are the members with
as many nodal pairs as `α`.  By the second countability of the space `N` of stable noded surfaces, countably many
deformations `v ↦ (S, j(v), M, D)` contain every stable noded surface up to isomorphism.

* `LocalFamily.isoStratum`: `(S, j(v), M, D) ≅ α_{(0,v)}`; `LocalFamily.eq_zero_of_ncard`: `a = 0` if the numbers
  of nodal pairs agree.
* `GoodDeformation.recentre`: the deformation `w ↦ j(v₀ + w)` of `(S, j(v₀), M, D)`.
* **`exists_countable_strata`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {L : Type} {α : MarkedSurface L}

namespace LocalFamily

variable (F : LocalFamily α)

/-! ## 1. The members with `a = 0` -/

/-- **`(S, j(v), M, D) ≅ α_{(0,v)}`**, by the projection. -/
def isoStratum (κ : GluingProfile) (o : F.O) (ho : o.1.1 = 0) :
    MarkedSurface.Iso (α.withJ (F.𝔡.j o.1.2)) (F.surf κ o) :=
  have hc : F.c κ o = 0 := by
    have : F.a o = 0 := Subtype.ext ho
    rw [LocalFamily.c, this, GluingProfile.par_zero]
  ⟨⟨(F.𝒟.plumb (F.c κ o)).projDiffeo
      (eq_univ_of_forall fun _ x h => absurd (by rw [hc]; rfl) h)
      (fun _ _ ⟨_, h⟩ => h.1 (by rw [hc]; rfl)), fun p => by
        have h := SmallDiskStructure.proj_holo (𝒟 := F.𝒟) (c := F.c κ o) (F.agreesOn o) (p := p)
          (fun x h => absurd (by rw [hc]; rfl) h)
        exact ContinuousLinearMap.ext fun v => h v,
      fun i => i.elim0, by
        ext e
        constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨x, hx⟩ := exists_nodeOf ⟨q, hq⟩
          refine ⟨x, by rw [hc]; rfl, ?_⟩
          have : q = s(x.1, (partner x).1) := by rw [← nodeOf_eq, hx]
          rw [this]; rfl
        · rintro ⟨x, -, rfl⟩
          exact ⟨s(x.1, (partner x).1), pair_mem x, rfl⟩⟩, fun _ => rfl⟩

lemma isoStratum_apply (κ : GluingProfile) (o : F.O) (ho : o.1.1 = 0) (p : α.X.S) :
    (F.isoStratum κ o ho).φ p = F.𝒟.proj (F.c κ o) p := rfl

/-- If `α_{(a,v)}` has as many nodal pairs as `α`, then `a = 0`. -/
lemma eq_zero_of_ncard (κ : GluingProfile) (o : F.O)
    (h : (F.surf κ o).X.nodes.ncard = α.X.nodes.ncard) : o.1.1 = 0 := by
  by_contra hne
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hne
  have hc₀ : (F.c κ o).1 p₀ ≠ 0 := by
    rw [LocalFamily.c, GluingProfile.par_val]
    intro h0
    refine hp₀ ?_
    revert h0
    cases κ
    · exact fun h0 => gluingConst_eq_zero_iff.1 h0
    · exact id
  -- the nodal pairs of the glued surface come from the pairs with parameter `0`
  let f : Sym2 α.X.S → Sym2 (F.surf κ o).X.S := Sym2.map (F.𝒟.proj (F.c κ o))
  have h1 : (F.surf κ o).X.nodes ⊆ f '' (α.X.nodes \ {p₀.1}) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨s(x.1, (partner x).1), ⟨pair_mem x, fun he => hc₀ ?_⟩, rfl⟩
    have : nodeOf x = p₀ := Subtype.ext ((nodeOf_eq x).trans he)
    rw [← this]; exact hx
  have hfin : (α.X.nodes \ {p₀.1}).Finite := α.X.finite_nodes.subset sdiff_subset
  have h2 := (ncard_le_ncard h1 (hfin.image f)).trans (ncard_image_le hfin)
  have h3 := ncard_sdiff_singleton_lt_of_mem p₀.2 α.X.finite_nodes
  omega

end LocalFamily

/-- Isomorphic surfaces have equally many nodal pairs. -/
lemma MarkedSurface.Iso.ncard_nodes {α β : MarkedSurface L} (g : MarkedSurface.Iso α β) :
    β.X.nodes.ncard = α.X.nodes.ncard := by
  rw [← g.1.nodes]
  exact ncard_image_of_injective _ (Sym2.map.injective g.φ.injective)

/-! ## 2. The deformation with another centre -/

/-- The Kodaira differentials of the shifted family. -/
lemma ks_shift {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {j : W → AlmostComplexStructure E2 M} {Z : Set M}
    {v₀ w : W} (h : SmoothJ j (v₀ + w)) (h' : SmoothJ (fun w => j (v₀ + w)) w) (δ : W) :
    ks (fun w => j (v₀ + w)) Z h' δ = ks j Z h δ := by
  refine congrArg (H1.mk _ _) (Omega01.ext fun x u => ?_)
  rw [KSfield_apply, KSfield_apply]
  exact congrArg (fun T : W →L[ℝ] (E2 →L[ℝ] E2) => T δ u)
    (fderiv_comp_add_left (f := fun v => (j v).J x) v₀)

namespace GoodDeformation

variable (𝔡 : GoodDeformation α)

lemma smoothJ_shift {v₀ w : 𝔡.E} (h : v₀ + w ∈ 𝔡.V) : SmoothJ (fun w => 𝔡.j (v₀ + w)) w :=
  SmoothFamilyAt.comp (τ := fun w : 𝔡.E => v₀ + w) (𝔡.smooth _ h)
    (contDiff_const.add contDiff_id).contDiffAt

/-- **The automorphisms of `(S, j(v₀), M, D)` are automorphisms of `α` which fix `v₀`.** -/
def AutExtends (v₀ : 𝔡.E) : Prop :=
  ∀ g : (α.withJ (𝔡.j v₀)).Aut, ∃ g' : α.Aut, 𝔡.ρ g' v₀ = v₀ ∧ g'.1.φ = g.1.φ

variable {𝔡} {v₀ : 𝔡.E}

/-- The automorphism of `α` given by an automorphism of `(S, j(v₀), M, D)`. -/
def AutExtends.toAut (h : 𝔡.AutExtends v₀) (g : (α.withJ (𝔡.j v₀)).Aut) : α.Aut := (h g).choose

lemma AutExtends.toAut_fix (h : 𝔡.AutExtends v₀) (g : (α.withJ (𝔡.j v₀)).Aut) :
    𝔡.ρ (h.toAut g) v₀ = v₀ := (h g).choose_spec.1

lemma AutExtends.toAut_φ (h : 𝔡.AutExtends v₀) (g : (α.withJ (𝔡.j v₀)).Aut) :
    (h.toAut g).1.φ = g.1.φ := (h g).choose_spec.2

lemma AutExtends.toAut_apply (h : 𝔡.AutExtends v₀) (g : (α.withJ (𝔡.j v₀)).Aut) (x : α.X.S) :
    (h.toAut g).1.φ x = g.1.φ x := congrArg (fun f : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.X.S α.X.S ∞ => f x) (h.toAut_φ g)

/-- The homomorphism `g ↦ g` of the automorphism group of `(S, j(v₀), M, D)` into that of `α`. -/
def AutExtends.lift (h : 𝔡.AutExtends v₀) : (α.withJ (𝔡.j v₀)).Aut →* α.Aut where
  toFun := h.toAut
  map_one' := Subtype.ext (NodalSurface.Iso.ext fun x => h.toAut_apply 1 x)
  map_mul' g g' := Subtype.ext (NodalSurface.Iso.ext fun x => by
    refine (h.toAut_apply (g * g') x).trans ?_
    change g.1.φ (g'.1.φ x) = (h.toAut g).1.φ ((h.toAut g').1.φ x)
    exact ((h.toAut_apply g _).trans (congrArg _ (h.toAut_apply g' x))).symm)

lemma AutExtends.lift_fix (h : 𝔡.AutExtends v₀) (g : (α.withJ (𝔡.j v₀)).Aut) :
    𝔡.ρ (h.lift g) v₀ = v₀ := h.toAut_fix g

lemma AutExtends.lift_φ (h : 𝔡.AutExtends v₀) (g : (α.withJ (𝔡.j v₀)).Aut) :
    (h.lift g).1.φ = g.1.φ := h.toAut_φ g

/-- The equivariance of the Kodaira differential at a fixed point of an automorphism. -/
lemma ks_act_fixed (g : α.Aut) {v v' : 𝔡.E} (hv : v ∈ 𝔡.V) (hv' : v' ∈ 𝔡.V) (e : 𝔡.ρ g v = v')
    (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.X.S α.X.S ∞) (hφ : g.1.φ = φ) (h1 : IsHolDiffeo φ (𝔡.j v) (𝔡.j v'))
    (h2 : MapsTo φ.symm α.Z α.Z) (δ : 𝔡.E) :
    ks 𝔡.j α.Z (𝔡.smooth v' hv') (𝔡.ρ g δ) = H1.map h1 h2 (ks 𝔡.j α.Z (𝔡.smooth v hv) δ) := by
  subst e
  subst hφ
  exact 𝔡.ks_act g hv δ

/-- **The deformation `w ↦ j(v₀ + w)` of `(S, j(v₀), M, D)`**, for `v₀ ∈ V`. -/
def recentre (hs : 𝔡.IsStronglyComplex) (hv₀ : v₀ ∈ 𝔡.V) (h : 𝔡.AutExtends v₀) :
    GoodDeformation (α.withJ (𝔡.j v₀)) where
  E := 𝔡.E
  ρ := 𝔡.ρ.comp h.lift
  natural := by
    let f : 𝔡.E →ₗ[ℂ] H1 (𝔡.j v₀) α.Z :=
      { toFun := ks 𝔡.j α.Z (𝔡.smooth v₀ hv₀)
        map_add' := map_add _
        map_smul' := fun c δ => by
          have hI := hs.isComplex v₀ hv₀ δ
          have hr : ∀ (r : ℝ) (δ : 𝔡.E), ks 𝔡.j α.Z (𝔡.smooth v₀ hv₀) ((r : ℂ) • δ) =
              (r : ℂ) • ks 𝔡.j α.Z (𝔡.smooth v₀ hv₀) δ := fun r δ => by
            have e1 : ((r : ℂ) • δ : 𝔡.E) = r • δ := (RCLike.real_smul_eq_coe_smul (K := ℂ) r δ).symm
            rw [e1, map_smul]
            exact RCLike.real_smul_eq_coe_smul (K := ℂ) r _
          have hc : c • δ = (c.re : ℂ) • δ + (c.im : ℂ) • (Complex.I • δ) := by
            rw [smul_smul, ← add_smul, Complex.re_add_im]
          have hc' : ∀ y : H1 (𝔡.j v₀) α.Z,
              c • y = (c.re : ℂ) • y + (c.im : ℂ) • (Complex.I • y) := fun y => by
            rw [smul_smul, ← add_smul, Complex.re_add_im]
          rw [hc, map_add, hr, hr, hI, RingHom.id_apply]
          exact (hc' _).symm }
    refine ⟨LinearEquiv.ofBijective f (𝔡.effective v₀ hv₀), fun g δ => ?_⟩
    exact ks_act_fixed (h.lift g) hv₀ hv₀ (h.lift_fix g) g.1.φ (h.lift_φ g)
      (MarkedSurface.autIso g).holo (MarkedSurface.autIso g).symm.mapsTo_Z δ
  V := {w | v₀ + w ∈ 𝔡.V}
  isOpen_V := 𝔡.isOpen_V.preimage (continuous_const.add continuous_id)
  zero_mem := by change v₀ + 0 ∈ 𝔡.V; rwa [add_zero]
  invariant g w hw := by
    change v₀ + 𝔡.ρ (h.lift g) w ∈ 𝔡.V
    have := 𝔡.invariant (h.lift g) _ hw
    rwa [map_add, h.lift_fix] at this
  j w := 𝔡.j (v₀ + w)
  j_zero := by rw [add_zero]; rfl
  smooth _ hw := 𝔡.smoothJ_shift hw
  symmetric g w hw := by
    have h1 := 𝔡.symmetric (h.lift g) _ hw
    rw [map_add, h.lift_fix] at h1
    have h2 : (MarkedSurface.autIso (h.lift g)).φ = (MarkedSurface.autIso g).φ := h.lift_φ g
    rw [h2] at h1
    exact h1
  constant := by
    obtain ⟨U, h1, h2, h3⟩ := 𝔡.constant
    exact ⟨U, h1, h2, fun w hw x hx => (h3 _ hw x hx).trans (h3 _ hv₀ x hx).symm⟩
  effective w hw := by
    have h1 := 𝔡.effective _ hw
    have h2 : (ks (fun w => 𝔡.j (v₀ + w)) α.Z (𝔡.smoothJ_shift hw) : 𝔡.E → _) =
        ks 𝔡.j α.Z (𝔡.smooth _ hw) := funext fun δ => ks_shift _ _ δ
    change Bijective (ks (fun w => 𝔡.j (v₀ + w)) α.Z (𝔡.smoothJ_shift hw))
    rw [h2]; exact h1

end GoodDeformation

/-- In a uniformizing family the automorphisms of `(S, j(v₀), M, D)` are automorphisms of `α` which
fix `v₀`. -/
theorem IsUniformizing.autExtends {κ : GluingProfile} {F : LocalFamily α} (h : IsUniformizing κ F) (o : F.O)
    (ho : o.1.1 = 0) : F.𝔡.AutExtends o.1.2 := fun g => by
  let i := F.isoStratum κ o ho
  obtain ⟨g', h1, h2⟩ := h.iso o o ((i.symm.trans (MarkedSurface.autIso g)).trans i)
  have hc : ∀ p, p ∈ F.𝒟.dom (F.c κ o) := fun p => by
    have : F.c κ o = 0 := by
      have : F.a o = 0 := Subtype.ext ho
      rw [LocalFamily.c, this, GluingProfile.par_zero]
    exact (eq_univ_of_forall fun _ => fun x h => absurd (by rw [this]; rfl) h :
      F.𝒟.dom (F.c κ o) = univ) ▸ mem_univ p
  refine ⟨g', (congrArg (fun o : F.O => o.1.2) h1).symm, Diffeomorph.ext fun p => ?_⟩
  have h3 := h2 p (hc p)
  have h4 : i.φ (g.1.φ (i.symm.φ (i.φ p))) = i.φ (g'.1.φ p) := h3
  have h5 : i.φ (g.1.φ p) = i.φ (g'.1.φ p) :=
    (congrArg (fun x => i.φ (g.1.φ x)) (i.symm_apply_apply p).symm).trans h4
  exact (i.φ.injective h5).symm

/-! ## 3. Countably many strata -/

/-- **Countably many deformations `v ↦ (S, j(v), M, D)`**, the strata `a = 0` of uniformizing families, contain
every stable noded surface up to isomorphism. -/
theorem exists_countable_strata (h22 : Theorem_2_2 L) (h213 : Theorem_2_13 L .exponential) :
    ∃ 𝒮 : Set (Σ α : MarkedSurface L, LocalFamily α), 𝒮.Countable ∧
      (∀ s ∈ 𝒮, s.1.Admissible ∧ s.1.IsStable ∧ IsUniformizing .exponential s.2 ∧ s.2.𝔡.IsStronglyComplex) ∧
      ∀ β : MarkedSurface L, β.Admissible → β.IsStable → ∃ s ∈ 𝒮, ∃ o : s.2.O, o.1.1 = 0 ∧
        Nonempty (MarkedSurface.Iso β (s.1.withJ (s.2.𝔡.j o.1.2))) := by
  have := h22.secondCountable
  -- a family about every class
  have h1 : ∀ q : Moduli L, ∃ s : Σ α : MarkedSurface L, LocalFamily α, ∃ (ha : s.1.Admissible)
      (hs : s.1.IsStable), q = Moduli.mk s.1 ha hs ∧ IsUniformizing .exponential s.2 ∧
        s.2.𝔡.IsStronglyComplex := fun q => by
    obtain ⟨γ, ha, hs, rfl⟩ := q.exists_rep
    obtain ⟨𝔡, hd⟩ := prop_2_7 L γ ha hs
    obtain ⟨G, hG, -⟩ := exists_gluingData ha hs 𝔡 isOpen_univ (subset_univ _)
    obtain ⟨F, hF, hun⟩ := h213 γ ha hs G
    exact ⟨⟨γ, F⟩, ha, hs, rfl, hun, by
      change F.toGluingData.𝔡.IsStronglyComplex; rw [hF, hG]; exact hd⟩
  choose s ha hs hq hun hsc using h1
  let U : Moduli L → Set (Moduli L) := fun q => range ((s q).2.cls .exponential (hun q).adm (hun q).stable)
  have hU : ∀ q, U q ∈ 𝓝 q := fun q => by
    refine (hun q).isOpenMap.isOpen_range.mem_nhds ⟨0, ?_⟩
    exact (Moduli.mk_eq_iff.2 ⟨((s q).2.isoZero .exponential).symm⟩).trans (hq q).symm
  -- the classes with `n` nodal pairs
  let N : ℕ → Set (Moduli L) := fun n => {q | (s q).1.X.nodes.ncard = n}
  have h2 : ∀ n, ∃ t ⊆ N n, t.Countable ∧ N n ⊆ ⋃ q ∈ t, U q := fun n =>
    TopologicalSpace.countable_cover_nhdsWithin fun q _ => mem_nhdsWithin_of_mem_nhds (hU q)
  choose t htN htc htU using h2
  refine ⟨s '' ⋃ n, t n, (countable_iUnion htc).image s, ?_, fun β hβ hβ' => ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨ha q, hs q, hun q, hsc q⟩
  · obtain ⟨g⟩ := Moduli.mk_eq_iff.1 (hq (Moduli.mk β hβ hβ'))
    obtain ⟨q, hqt, o, ho⟩ := mem_iUnion₂.1 (htU β.X.nodes.ncard
      (show Moduli.mk β hβ hβ' ∈ N β.X.nodes.ncard from g.ncard_nodes))
    obtain ⟨f⟩ := Moduli.mk_eq_iff.1 ho
    have h0 : o.1.1 = 0 := (s q).2.eq_zero_of_ncard .exponential o
      (f.ncard_nodes.symm.trans (htN _ hqt).symm)
    exact ⟨s q, mem_image_of_mem s (mem_iUnion.2 ⟨_, hqt⟩), o, h0,
      ⟨f.symm.trans ((s q).2.isoStratum .exponential o h0).symm⟩⟩

end GWMemoir.General
