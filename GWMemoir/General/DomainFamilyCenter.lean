import GWMemoir.General.DomainFamilyKodaira
import GWMemoir.General.DomainFamilyIsoClause

/-!
# The germ at the centre, and good uniformizing families

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.12 and Theorem 2.13, pp. 20–24.

For every good deformation and every small disk structure there is an invariant open neighbourhood `O` of `0` such that
the isomorphisms between members are canonical, and such that the germ of isomorphisms at the centre is defined
near all members and takes the members to members.  It follows that the surfaces `α_{(a, v)}` are stable, that the partial
Kodaira differentials are bijective and that the family has the local universal property at every point of `O`.

## Main results

* **`GluingData.exists_centerGerm`**: the neighbourhood `O`.
* `LocalFamily.IsGood`: the properties of the family; **`GluingData.exists_isGood`**, `IsGood.stable`,
  **`IsGood.bijective_pks`**, **`IsGood.localUniversal`**.
* **`LocalFamily.IsGood.isUniformizing`**: the family is a good uniformizing family if `p` is continuous and open.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure FrozenBase NodalSurface LocalFamily

variable {L : Type} {α : MarkedSurface L}

namespace LocalFamily

variable {F : LocalFamily α} {κ : GluingProfile}

lemma continuous_gpar (hs : F.Short κ) : Continuous (F.gpar κ) := by
  refine Continuous.prodMk ?_ (continuous_gpar_snd hs)
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun o => ?_)
  exact ContinuousAt.comp (g := F.𝔡.j) (f := fun o : F.O => o.1.2) (F.smoothJ o).continuousAt
    (continuous_snd.comp continuous_subtype_val).continuousAt

/-- The value of the germ at a member is a member, isomorphic to the given one. -/
theorem exists_iso_centerPar (hs : F.Short κ) {ν : GluePar (inner F.𝒟 twoScale) → F.𝔡.E}
    {lam : GluePar (inner F.𝒟 twoScale) → α.X.nodes → ℂ} {c' : GluePar (inner F.𝒟 twoScale) → PlumbingPar α.X}
    {f : ∀ t : GluePar (inner F.𝒟 twoScale), (inner F.𝒟 twoScale).Glued t.2 → F.𝒟.Glued (c' t)} (o : F.O)
    (h : IsGluedGermAt (inner F.𝒟 twoScale) F.𝒟 α.Z F.𝔡.j ν lam c' f (F.gpar κ o))
    (hO : centerPar κ ν lam o.1.1 (F.gpar κ o) ∈ F.O) :
    Nonempty (MarkedSurface.Iso (F.surf κ o) (F.surf κ ⟨_, hO⟩)) := by
  have hl : (twoScale.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 twoScale.ne_zero
  have hc : c' (F.gpar κ o) = F.c κ ⟨_, hO⟩ := Subtype.ext (funext fun e => by
    have h1 : (c' (F.gpar κ o)).1 e = κ.const (o.1.1 e) * ((twoScale.1 : ℂ) ^ 2 * lam (F.gpar κ o) e) := by
      rw [h.par e]
      have h2 : (F.gpar κ o).2.1 e = (twoScale.1 : ℂ) ^ 2 * κ.const (o.1.1 e) := by
        refine (innerPar_val (hs o) e).trans ?_
        rw [c, κ.par_val]; rfl
      rw [h2]; ring
    refine h1.trans (Eq.trans ?_ (κ.par_val _ e).symm)
    exact (GluingProfile.const_mul (mul_ne_zero hl (h.ne e)) (by rw [← h1]; exact (c' (F.gpar κ o)).2 e)).symm)
  obtain ⟨φ₁, h1⟩ := exists_innerIso_symm (l := twoScale) (hs o) (F.agreesOn o)
  obtain ⟨h2, φ₂, h3⟩ := h.iso
  obtain ⟨φ₃, h4⟩ := exists_iso_relabel hc rfl h2 (F.agreesOn ⟨_, hO⟩)
  refine ⟨⟨(φ₁.trans φ₂).trans φ₃, fun l => ?_⟩⟩
  change ((φ₁.trans φ₂).trans φ₃).φ '' (F.𝒟.proj _ '' α.P l) = F.𝒟.proj _ '' α.P l
  refine (image_image _ _ _).trans (image_congr fun p hp => ?_)
  have a1 : ∀ x, p ∉ F.𝒟.cdisk x 1 := fun x hx =>
    disjoint_left.1 F.off_marks (mem_union.2 ⟨x, hx⟩) (mem_iUnion_of_mem l hp)
  have a2 : ∀ x, p ∉ (inner F.𝒟 twoScale).cdisk x 1 := fun x hx =>
    a1 x (disk_subset_cdisk _ _ (inner_cdisk_subset x hx))
  have a3 : p ∈ (inner F.𝒟 twoScale).dom (innerPar twoScale (F.c κ o)) := fun x _ hx =>
    a2 x (cdisk_mono ((innerPar twoScale (F.c κ o)).norm_lt x).le hx)
  change φ₃.φ (φ₂.φ (φ₁.φ (F.𝒟.proj (F.c κ o) p))) = _
  rw [h1, innerInv_proj (hs o) a3]
  refine (h4 _).trans ((congrArg (relabel F.𝒟 _ _) ((h3 _).trans
    (h.fix p (Or.inl (mem_iUnion_of_mem l hp)) a2))).trans (relabel_proj hc p))

variable (F κ) in
/-- **The properties of the family on a small neighbourhood `O`.** -/
structure IsGood : Prop where
  adm : α.Admissible
  stable_center : α.IsStable
  short : F.Short κ
  iso : F.CanonicalIsos κ
  germ : ∃ ν lam c', ∃ f : ∀ t : GluePar (inner F.𝒟 twoScale), (inner F.𝒟 twoScale).Glued t.2 → F.𝒟.Glued (c' t),
    F.CenterGerm κ ν lam c' f

namespace IsGood

variable (h : F.IsGood κ)
include h

/-- The members of the family are stable. -/
theorem stable (o : F.O) : (F.surf κ o).IsStable := stable_of_iso F h.stable_center (h.iso o o)

/-- **The partial Kodaira differentials are bijective.** -/
theorem bijective_pks (o₀ : F.O) : Bijective (frozenFamily h.short o₀).pks := by
  obtain ⟨ν, lam, c', f, hG⟩ := h.germ
  exact LocalFamily.bijective_pks h.short o₀ h.adm h.stable_center (h.stable o₀) hG h.iso

/-- **The local universal property at every point.** -/
theorem localUniversal (o₀ : F.O) : LocalUniversal κ F o₀ :=
  localUniversal_of_bijective h.short o₀ h.adm (h.stable o₀) (h.bijective_pks o₀)

/-- **The family is a good uniformizing family** if the map `p(a, v) = [α_{(a, v)}]` is continuous and open, and the
partial Kodaira differentials are complex linear in the case of the logarithmic profile. -/
theorem isUniformizing (hc : Continuous (F.cls κ h.adm h.stable)) (ho : IsOpenMap (F.cls κ h.adm h.stable))
    (hlin : κ = .logarithmic → F.𝔡.IsComplex → ∀ o₀ w,
      (frozenFamily h.short o₀).pks (Complex.I • w) = Complex.I • (frozenFamily h.short o₀).pks w) :
    IsUniformizing κ F where
  adm := h.adm
  stable := h.stable
  isOpenMap := ho
  continuous := hc
  iso := h.iso
  kodaira o₀ := ⟨frozenFamily h.short o₀, h.bijective_pks o₀, fun h1 h2 => hlin h1 h2 o₀⟩

end IsGood

end LocalFamily

/-- **The neighbourhood `O`.** -/
theorem GluingData.exists_isGood (hα : α.Admissible) (hst : α.IsStable) (G : GluingData α) (κ : GluingProfile) :
    ∃ F : LocalFamily α, F.toGluingData = G ∧ F.IsGood κ := by
  classical
  obtain ⟨N, hN, hN0, hNi⟩ := G.exists_nhds_isoCanonical hα hst κ
  -- short parameters
  let Ns : Set G.Param := {o | ∀ e, (twoScale.1 : ℝ) ^ 2 * ‖κ.const (o.1 e)‖ < 1}
  have hNs : IsOpen Ns := by
    simp only [Ns, ofPred_forall]
    exact isOpen_iInter_of_finite fun e => isOpen_lt (continuous_const.mul
      ((κ.contDiff_const.continuous.comp ((continuous_apply e).comp continuous_fst)).norm)) continuous_const
  have hNs0 : (0 : G.Param) ∈ Ns := fun e => by
    have : κ.const ((0 : G.Param).1 e) = 0 := GluingProfile.const_eq_zero_iff.2 rfl
    rw [this]; simp
  obtain ⟨O₁, h1, h2, h3, h4, h5⟩ := G.exists_invariant_subset hst (hN.inter hNs) ⟨hN0, hNs0⟩
  let F₁ : LocalFamily α := ⟨G, O₁, h1, h2, h3, h4⟩
  have hsF : ∀ F : LocalFamily α, F.toGluingData = G → (∀ o : F.O, ∀ e, (twoScale.1 : ℝ) ^ 2 * ‖κ.const (o.1.1 e)‖ < 1) →
      F.Short κ := fun F _ h o x => by
    have h1 := h o (nodeOf x)
    have h2 : (F.c κ o).at' x = κ.const (o.1.1 (nodeOf x)) := κ.par_val (F.a o) (nodeOf x)
    rw [h2]; exact h1
  have hs₁ : F₁.Short κ := hsF F₁ rfl fun o => (h5 o.2).2
  have hi₁ : F₁.CanonicalIsos κ := F₁.iso_of_subset hNi fun o ho => (h5 ho).1
  -- the germ
  have hZ : α.Z.Finite := hα.finite.union (finite_nodalPts _)
  have hne : Nonempty α.X.S := GluingRel.nonempty_carrier (G.𝒟.plumb 0)
  let z : F₁.O := ⟨0, h2⟩
  have hV : ∀ᶠ v in 𝓝 (0 : G.𝔡.E), v ∈ G.𝔡.V := G.𝔡.isOpen_V.mem_nhds G.𝔡.zero_mem
  have hJ : ∀ᶠ v in 𝓝 (0 : G.𝔡.E), SmoothJ G.𝔡.j v := hV.mono fun v hv => G.𝔡.smooth v hv
  have hrep : Represents α.Z (ksHalf G.𝔡.j hJ.self_of_nhds) := by
    refine represents_ksHalf ?_ _ (G.𝔡.effective 0 G.𝔡.zero_mem)
    rw [G.𝔡.j_zero]; exact ((prop_2_5 L) α hα hst).1
  have hc0 : (F₁.gpar κ z).2.1 = 0 := funext fun e => by
    refine (innerPar_val (hs₁ z) e).trans ?_
    have : (F₁.c κ z).1 e = 0 := (κ.par_val (F₁.a z) e).trans (GluingProfile.const_eq_zero_iff.2 rfl)
    rw [this, mul_zero]; rfl
  obtain ⟨ν, lam, c', f, hν0, -, hgerm⟩ := exists_isomorphisms_glued (𝒟 := inner G.𝒟 twoScale) (𝒟₁ := G.𝒟) hZ
    subset_union_right (fun i => i.elim0) G.𝔡.j_zero hJ hrep (hV.mono fun v hv => G.agrees v hv)
    (t₀ := F₁.gpar κ z) G.𝔡.j_zero hc0
  have hgc : ContinuousAt (F₁.gpar κ) z := (continuous_gpar hs₁).continuousAt
  have hP : ContinuousAt (fun o : F₁.O => centerPar (F := F₁) κ ν lam o.1.1 (F₁.gpar κ o)) z := by
    have a1 := ContinuousAt.comp (g := ν) hgerm.self_of_nhds.continuousAt hgc
    have a2 := ContinuousAt.comp (g := lam) hgerm.self_of_nhds.continuousAt_lam hgc
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun e => ?_) a1
    have a3 : (twoScale.1 : ℂ) ^ 2 * lam (F₁.gpar κ z) e ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 twoScale.ne_zero) (hgerm.self_of_nhds.ne e)
    refine ContinuousAt.comp (g := κ.mul)
      (f := fun o : F₁.O => (o.1.1 e, (twoScale.1 : ℂ) ^ 2 * lam (F₁.gpar κ o) e))
      (GluingProfile.contDiffAt_mul a3 ?_).continuousAt (ContinuousAt.prodMk ?_ ?_)
    · have : κ.const (z.1.1 e) = 0 := GluingProfile.const_eq_zero_iff.2 rfl
      rw [this, zero_mul, norm_zero]; exact one_pos
    · exact ((continuous_apply e).comp (continuous_fst.comp continuous_subtype_val)).continuousAt
    · exact continuousAt_const.mul (continuousAt_pi.1 a2 e)
  have hP0 : centerPar (F := F₁) κ ν lam z.1.1 (F₁.gpar κ z) = 0 :=
    Prod.ext (funext fun e => GluingProfile.mul_zero_left _) hν0
  -- the smaller neighbourhood
  have hgood : ∀ᶠ o : F₁.O in 𝓝 z, (∀ᶠ t in 𝓝 (F₁.gpar κ o),
      IsGluedGermAt (inner G.𝒟 twoScale) G.𝒟 α.Z G.𝔡.j ν lam c' f t) ∧
        centerPar (F := F₁) κ ν lam o.1.1 (F₁.gpar κ o) ∈ O₁ :=
    (hgc.eventually hgerm.eventually_nhds).and (hP.eventually (by beta_reduce; rw [hP0]; exact h1.mem_nhds h2))
  rw [nhds_subtype, eventually_comap] at hgood
  obtain ⟨N₂, hN₂, hN₂o, hN₂0⟩ := _root_.mem_nhds_iff.1 hgood
  obtain ⟨O₂, k1, k2, k3, k4, k5⟩ := G.exists_invariant_subset hst (hN₂o.inter h1) ⟨hN₂0, h2⟩
  let F₂ : LocalFamily α := ⟨G, O₂, k1, k2, k3, k4⟩
  have hO : ∀ o ∈ O₂, o ∈ O₁ := fun o ho => (k5 ho).2
  refine ⟨F₂, rfl, hα, hst, hsF F₂ rfl fun o => (h5 (hO _ o.2)).2,
    F₂.iso_of_subset hNi fun o ho => (h5 (hO o ho)).1, ν, lam, c', f, ?_, ?_⟩
  · intro o
    exact (hN₂ (k5 o.2).1 ⟨o.1, hO _ o.2⟩ rfl).1
  · intro o
    let o' : F₁.O := ⟨o.1, hO _ o.2⟩
    obtain ⟨a1, a2⟩ := hN₂ (k5 o.2).1 o' rfl
    obtain ⟨φ⟩ := exists_iso_centerPar (F := F₁) hs₁ o' a1.self_of_nhds a2
    obtain ⟨g, hg, -⟩ := hi₁ o' ⟨_, a2⟩ φ
    have h6 : centerPar (F := F₁) κ ν lam o'.1.1 (F₁.gpar κ o') = G.act g o.1 := congrArg Subtype.val hg
    change centerPar (F := F₁) κ ν lam o'.1.1 (F₁.gpar κ o') ∈ O₂
    rw [h6]; exact k4 g _ o.2

end GWMemoir.General
