import GWMemoir.General.DomainFamilyFrozenFamily
import GWMemoir.General.DomainFamilyUnfreeze
import GWMemoir.General.DomainFamilyLiftedStructures
import GWMemoir.General.DomainFamilyGluedIsomorphisms

/-!
# Deformations of a member of the family

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–24: the partial Kodaira differentials and Theorem 2.13.

Let `Y = α_{o₀}` be a member of the family of a good deformation, and let `J(w)` be a smooth family of structures on `Y`
with `J(0) = j`, which is constant on neighbourhoods of the frozen necks and on the discs.  Then `(Y, J(w))` is
isomorphic to a member `α_{o(w)}` with `o(w)` smooth and `o(0) = o₀`, by isomorphisms which are core-smooth and equal
to the identity at `w = 0`.  This follows from the germ of isomorphisms at the centre `α` and the property
that isomorphisms between members are canonical.

## Main definitions and results

* `LocalFamily.CanonicalIsos`: every isomorphism between members of the family is a canonical one.
* `LocalFamily.centerPar`, **`LocalFamily.CenterGerm`**: the germ at the centre, for the parameters in `O`.
* **`LocalFamily.exists_members`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure FrozenBase

namespace LocalFamily

variable {L : Type} {α : MarkedSurface L} (F : LocalFamily α) (κ : GluingProfile)

/-- **Every isomorphism between members of the family is a canonical isomorphism `g_a`.** -/
def CanonicalIsos : Prop := ∀ (o o' : F.O) (φ : MarkedSurface.Iso (F.surf κ o) (F.surf κ o')), ∃ g : α.Aut,
  o' = g • o ∧ ∀ p ∈ F.𝒟.dom (F.c κ o), φ.φ (F.𝒟.proj (F.c κ o) p) = F.𝒟.proj (F.c κ o') (g.1.φ p)

variable {F} in
/-- The parameter of the family for the values `ν`, `λ` of a germ, where the gluing parameter of the source is `a`. -/
def centerPar (ν : GluePar (inner F.𝒟 twoScale) → F.𝔡.E) (lam : GluePar (inner F.𝒟 twoScale) → α.X.nodes → ℂ)
    (a : α.X.nodes → ℂ) (t : GluePar (inner F.𝒟 twoScale)) : F.Param :=
  (fun e => κ.mul (a e, (twoScale.1 : ℂ) ^ 2 * lam t e), ν t)

/-- **The germ at the centre**: near the parameters of the members of the family, for the smaller discs, there are
isomorphisms to surfaces of the family, and the resulting parameters lie in `O`. -/
structure CenterGerm (ν : GluePar (inner F.𝒟 twoScale) → F.𝔡.E) (lam : GluePar (inner F.𝒟 twoScale) → α.X.nodes → ℂ)
    (c' : GluePar (inner F.𝒟 twoScale) → PlumbingPar α.X)
    (f : ∀ t : GluePar (inner F.𝒟 twoScale), (inner F.𝒟 twoScale).Glued t.2 → F.𝒟.Glued (c' t)) : Prop where
  germ : ∀ o : F.O, ∀ᶠ t in 𝓝 (F.gpar κ o), IsGluedGermAt (inner F.𝒟 twoScale) F.𝒟 α.Z F.𝔡.j ν lam c' f t
  mem : ∀ o : F.O, centerPar κ ν lam o.1.1 (F.gpar κ o) ∈ F.O

variable {F κ}

/-- The parameters which vanish: `(g ∗ o)_{g x} = 0` iff `o_x = 0`. -/
lemma smul_eq_zero_iff (κ : GluingProfile) (g : α.Aut) (o : F.O) (x : nodalPts α.X) :
    (g • o).1.1 (nodeOf (nodalMap g.1 x)) = 0 ↔ o.1.1 (nodeOf x) = 0 := by
  have h := (F.transports κ g o).at_eq_zero (F.mapsDisks g) x
  have e : ∀ (o : F.O) (x : nodalPts α.X), (F.c κ o).at' x = 0 ↔ o.1.1 (nodeOf x) = 0 := fun o x => by
    rw [← GluingProfile.const_eq_zero_iff (κ := κ) (a := o.1.1 (nodeOf x))]
    exact iff_of_eq (congrArg (· = 0) (κ.par_val (F.a o) (nodeOf x)))
  rwa [e, e] at h

variable (hs : F.Short κ) (o₀ : F.O)

/-- The isomorphism of `Y` with the glued surface is `innerInv`. -/
lemma frozenBase_symm (ζ : F.𝒟.Glued (F.c κ o₀)) :
    (frozenBase hs o₀).ψ.φ.symm ζ = innerInv F.𝒟 twoScale (F.c κ o₀) ζ := by
  have h1 : ∀ ξ, (frozenBase hs o₀).ψ.φ ξ = innerMap F.𝒟 twoScale (F.c κ o₀) ξ :=
    (exists_innerIso (hs o₀) (F.agreesOn o₀)).choose_spec
  have h2 : (frozenBase hs o₀).ψ.φ (innerInv F.𝒟 twoScale (F.c κ o₀) ζ) = ζ :=
    (h1 _).trans (innerMap_inv (hs o₀) ζ)
  have h3 := congrArg (frozenBase hs o₀).ψ.φ.symm h2
  exact h3.symm.trans ((frozenBase hs o₀).ψ.φ.symm_apply_apply _)

/-- **Deformations of the structure of a member are members.** -/
theorem exists_members {ν : GluePar (inner F.𝒟 twoScale) → F.𝔡.E}
    {lam : GluePar (inner F.𝒟 twoScale) → α.X.nodes → ℂ} {c' : GluePar (inner F.𝒟 twoScale) → PlumbingPar α.X}
    {f : ∀ t : GluePar (inner F.𝒟 twoScale), (inner F.𝒟 twoScale).Glued t.2 → F.𝒟.Glued (c' t)}
    (hG : F.CenterGerm κ ν lam c' f) (hiso : F.CanonicalIsos κ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {J : W → AlmostComplexStructure E2 (F.surf κ o₀).X.S} (hJ : SmoothJ J 0)
    (hJ0 : J 0 = (F.surf κ o₀).X.j) {O : Set (F.surf κ o₀).X.S} (hO : (frozenBase hs o₀).NeckSet O)
    (hJO : ∀ w, ∀ y ∈ O, (J w).J y = (F.surf κ o₀).X.j.J y)
    (hJD : ∀ w, (frozenBase hs o₀).discs.AgreesOn (J w)) :
    ∃ (o : W → F.O) (h : ∀ w, F.𝒟.Glued (F.c κ o₀) → F.𝒟.Glued (F.c κ (o w))),
      o 0 = o₀ ∧ ContDiffAt ℝ ∞ (fun w => (o w).1) 0 ∧
      (∀ᶠ w in 𝓝 0, ∀ e, o₀.1.1 e = 0 → (o w).1.1 e = 0) ∧
      (∀ᶠ w in 𝓝 0, ∃ φ : ((F.surf κ o₀).withJ (J w)).X.Iso (F.surf κ (o w)).X, ∀ ζ, φ.φ ζ = h w ζ) ∧
      (∀ p ∈ F.𝒟.dom (F.c κ o₀), h 0 (F.𝒟.proj (F.c κ o₀) p) = F.𝒟.proj (F.c κ (o 0)) p) ∧
      (∀ᶠ w in 𝓝 0, ∀ p ∈ α.marks, h w (F.𝒟.proj (F.c κ o₀) p) = F.𝒟.proj (F.c κ (o w)) p) ∧
      CoreSmoothAt F.𝒟 F.𝒟 (id : W → W) (fun _ => F.c κ o₀) (fun w => F.c κ (o w)) h 0 := by
  classical
  set B := frozenBase hs o₀ with hB
  have hl : (twoScale.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 twoScale.ne_zero
  -- the lifted structures
  let τ : W → GluePar (inner F.𝒟 twoScale) := fun w =>
    (⟨B.liftStr (J w), liftStr_agreesOn hO (hJO w) (hJD w)⟩, innerPar twoScale (F.c κ o₀))
  have hτ0 : τ 0 = F.gpar κ o₀ := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change B.liftStr (J 0) = _
    rw [hJ0]; exact liftStr_base hO
  have hτs : SmoothJ (fun w => (τ w).1.1) 0 := smoothJ_liftStr hO hJ hJO
  have hτc : ContinuousAt τ 0 := by
    refine ContinuousAt.prodMk ?_ continuousAt_const
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 hτs.continuousAt
  have hgerm : ∀ᶠ w in 𝓝 0, IsGluedGermAt (inner F.𝒟 twoScale) F.𝒟 α.Z F.𝔡.j ν lam c' f (τ w) :=
    hτc.eventually (by rw [hτ0]; exact hG.germ o₀)
  obtain ⟨s1, s2, s3⟩ := hgerm.self_of_nhds.smooth W τ 0 rfl hτs
    (contDiffAt_const (c := (innerPar twoScale (F.c κ o₀)).1))
  -- the parameters of the germ
  have hval : ∀ {w}, IsGluedGermAt (inner F.𝒟 twoScale) F.𝒟 α.Z F.𝔡.j ν lam c' f (τ w) → ∀ e,
      (twoScale.1 : ℂ) ^ 2 * lam (τ w) e ≠ 0 ∧ ‖κ.const (o₀.1.1 e) * ((twoScale.1 : ℂ) ^ 2 * lam (τ w) e)‖ < 1 ∧
        κ.const (o₀.1.1 e) * ((twoScale.1 : ℂ) ^ 2 * lam (τ w) e) = (c' (τ w)).1 e := fun {w} ht e => by
    have h1 : (c' (τ w)).1 e = κ.const (o₀.1.1 e) * ((twoScale.1 : ℂ) ^ 2 * lam (τ w) e) := by
      rw [ht.par e]
      have h2 : (τ w).2.1 e = (twoScale.1 : ℂ) ^ 2 * κ.const (o₀.1.1 e) := by
        refine (innerPar_val (hs o₀) e).trans ?_
        rw [c, κ.par_val]; rfl
      rw [h2]; ring
    exact ⟨mul_ne_zero hl (ht.ne e), by rw [← h1]; exact (c' (τ w)).2 e, h1.symm⟩
  let P : W → F.Param := fun w => centerPar κ ν lam o₀.1.1 (τ w)
  have hPs : ContDiffAt ℝ ∞ P 0 := by
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun e => ?_) s1
    obtain ⟨a1, a2, -⟩ := hval hgerm.self_of_nhds e
    exact ContDiffAt.comp (0 : W) (g := κ.mul) (f := fun w => (o₀.1.1 e, (twoScale.1 : ℂ) ^ 2 * lam (τ w) e))
      (GluingProfile.contDiffAt_mul a1 a2)
      (contDiffAt_const.prodMk (contDiffAt_const.mul (contDiffAt_pi.1 s2 e)))
  have hP0 : P 0 ∈ F.O := by
    change centerPar κ ν lam o₀.1.1 (τ 0) ∈ F.O
    rw [hτ0]; exact hG.mem o₀
  have hPO : ∀ᶠ w in 𝓝 0, P w ∈ F.O := hPs.continuousAt.eventually (F.isOpen_O.mem_nhds hP0)
  let q : W → F.O := fun w => if h : P w ∈ F.O then ⟨P w, h⟩ else o₀
  have hq : ∀ {w}, P w ∈ F.O → (q w).1 = P w := fun {w} h => congrArg Subtype.val (dif_pos h)
  have hqs : ContDiffAt ℝ ∞ (fun w => (q w).1) 0 := hPs.congr_of_eventuallyEq (hPO.mono fun w h => hq h)
  have hqc : ContinuousAt q 0 := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hqs.continuousAt
  have hcq : ∀ {w}, P w ∈ F.O → IsGluedGermAt (inner F.𝒟 twoScale) F.𝒟 α.Z F.𝔡.j ν lam c' f (τ w) →
      c' (τ w) = F.c κ (q w) := fun {w} h ht => Subtype.ext (funext fun e => by
    obtain ⟨a1, a2, a3⟩ := hval ht e
    refine a3.symm.trans (Eq.trans ?_ (κ.par_val (F.a (q w)) e).symm)
    change _ = κ.const ((q w).1.1 e)
    rw [hq h]
    exact (GluingProfile.const_mul a1 a2).symm)
  have hjq : ∀ {w}, P w ∈ F.O → F.𝔡.j (ν (τ w)) = F.𝔡.j (q w).1.2 := fun {w} h => by rw [hq h]; rfl
  -- the isomorphisms
  let u : ∀ w, F.𝒟.Glued (F.c κ o₀) → F.𝒟.Glued (F.c κ (q w)) := fun w ζ =>
    relabel F.𝒟 (c' (τ w)) (F.c κ (q w)) (f (τ w) (innerInv F.𝒟 twoScale (F.c κ o₀) ζ))
  have hum : ∀ {w}, P w ∈ F.O → IsGluedGermAt (inner F.𝒟 twoScale) F.𝒟 α.Z F.𝔡.j ν lam c' f (τ w) →
      ∀ p ∈ α.marks, u w (F.𝒟.proj (F.c κ o₀) p) = F.𝒟.proj (F.c κ (q w)) p := fun {w} h ht p hp => by
    have h1 : ∀ x, p ∉ F.𝒟.cdisk x 1 := fun x hx => disjoint_left.1 F.off_marks (mem_union.2 ⟨x, hx⟩) hp
    have h2 : ∀ x, p ∉ (inner F.𝒟 twoScale).cdisk x 1 := fun x hx =>
      h1 x (disk_subset_cdisk _ _ (inner_cdisk_subset x hx))
    have h3 : p ∈ (inner F.𝒟 twoScale).dom (innerPar twoScale (F.c κ o₀)) := fun x _ hx =>
      h2 x (cdisk_mono ((innerPar twoScale (F.c κ o₀)).norm_lt x).le hx)
    change relabel F.𝒟 _ _ (f (τ w) (innerInv F.𝒟 twoScale (F.c κ o₀) _)) = _
    rw [innerInv_proj (hs o₀) h3]
    exact (congrArg (relabel F.𝒟 _ _) (ht.fix p (Or.inl hp) h2)).trans (relabel_proj (hcq h ht) p)
  have hui : ∀ {w}, P w ∈ F.O → IsGluedGermAt (inner F.𝒟 twoScale) F.𝒟 α.Z F.𝔡.j ν lam c' f (τ w) →
      ∃ φ : MarkedSurface.Iso ((F.surf κ o₀).withJ (J w)) (F.surf κ (q w)), ∀ ζ, φ.φ ζ = u w ζ := fun {w} h ht => by
    obtain ⟨φ₁, h1⟩ := exists_iso_liftStr hO (hJO w) (τ w).1.2
    obtain ⟨h2, φ₂, h3⟩ := ht.iso
    obtain ⟨φ₃, h4⟩ := exists_iso_relabel (hcq h ht) (hjq h) h2 (F.agreesOn (q w))
    have h5 : ∀ ζ, ((φ₁.trans φ₂).trans φ₃).φ ζ = u w ζ := fun ζ =>
      (h4 _).trans (congrArg _ ((h3 _).trans (congrArg _ ((h1 ζ).trans (frozenBase_symm hs o₀ ζ)))))
    refine ⟨⟨(φ₁.trans φ₂).trans φ₃, fun l => ?_⟩, h5⟩
    change ((φ₁.trans φ₂).trans φ₃).φ '' (F.𝒟.proj _ '' α.P l) = F.𝒟.proj _ '' α.P l
    exact (image_image _ _ _).trans (image_congr fun p hp => (h5 _).trans (hum h ht p (mem_iUnion_of_mem l hp)))
  -- the automorphism at `w = 0`
  obtain ⟨g, hg, hgu⟩ : ∃ g : α.Aut, q 0 = g • o₀ ∧ ∀ p ∈ F.𝒟.dom (F.c κ o₀),
      u 0 (F.𝒟.proj (F.c κ o₀) p) = F.𝒟.proj (F.c κ (q 0)) (g.1.φ p) := by
    obtain ⟨φ, hφ⟩ := hui hP0 hgerm.self_of_nhds
    have e : (F.surf κ o₀).withJ (J 0) = F.surf κ o₀ := by rw [hJ0]; rfl
    have key : ∀ (β : MarkedSurface L) (_ : β = F.surf κ o₀) (φ : MarkedSurface.Iso β (F.surf κ (q 0))),
        ∃ φ' : MarkedSurface.Iso (F.surf κ o₀) (F.surf κ (q 0)), ∀ (ζ : β.X.S) (ζ' : (F.surf κ o₀).X.S),
          HEq ζ ζ' → φ'.φ ζ' = φ.φ ζ := by
      rintro β rfl φ; exact ⟨φ, fun ζ ζ' h => by rw [eq_of_heq h]⟩
    obtain ⟨φ', hφ'⟩ := key _ e φ
    obtain ⟨g, h1, h2⟩ := hiso o₀ (q 0) φ'
    exact ⟨g, h1, fun p hp => ((hφ _).symm.trans (hφ' _ _ HEq.rfl).symm).trans (h2 p hp)⟩
  have hqd : ∀ {p}, p ∈ F.𝒟.dom (F.c κ o₀) → g.1.φ p ∈ F.𝒟.dom (F.c κ (q 0)) := fun {p} hp => by
    rw [hg]; exact ((F.transports κ g o₀).mem_dom_iff (F.mapsDisks g) p).2 hp
  have hgp : ∀ p, (g⁻¹).1.φ (g.1.φ p) = p := fun p => g.1.φ.symm_apply_apply p
  -- the marked points are fixed by the automorphism
  have hgm : ∀ p ∈ α.marks, g.1.φ p = p := fun p hp => by
    have h1 := hgu p (F.marks_dom κ o₀ hp)
    rw [hum hP0 hgerm.self_of_nhds p hp] at h1
    have h2 : g.1.φ p ∈ α.marks := by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hp
      exact mem_iUnion_of_mem l (by rw [← g.2 l]; exact mem_image_of_mem _ hl)
    exact (MarkedSurface.injOn_marks F.off_marks hp h2 h1).symm
  have hcs : ContinuousAt (fun w => F.c κ (q w)) 0 :=
    ContinuousAt.comp (g := F.c κ) (F.continuous_c κ).continuousAt hqc
  refine ⟨fun w => g⁻¹ • q w, fun w ζ => (F.canon κ g⁻¹ (q w)).φ (u w ζ), by beta_reduce; rw [hg, inv_smul_smul],
    ?_, ?_, ?_, fun p hp => ?_, ?_, ?_⟩
  · exact ContDiffAt.comp (0 : W) (g := F.act g⁻¹) (F.contDiff_act g⁻¹).contDiffAt hqs
  · filter_upwards [hPO, hgerm] with w h1 h2 e he
    obtain ⟨x, rfl⟩ := exists_nodeOf e
    have hz : ∀ {w}, P w ∈ F.O → IsGluedGermAt (inner F.𝒟 twoScale) F.𝒟 α.Z F.𝔡.j ν lam c' f (τ w) →
        ∀ e, (q w).1.1 e = 0 ↔ o₀.1.1 e = 0 := fun {w} h ht e => by
      obtain ⟨a1, a2, -⟩ := hval ht e
      rw [hq h]
      change κ.mul _ = 0 ↔ _
      rw [← GluingProfile.const_eq_zero_iff (κ := κ), GluingProfile.const_mul a1 a2, mul_eq_zero, or_iff_left a1,
        GluingProfile.const_eq_zero_iff]
    have h3 : (q 0).1.1 (nodeOf (nodalMap g.1 x)) = 0 := by
      rw [hg]; exact (smul_eq_zero_iff κ g o₀ x).2 he
    have h4 := (hz h1 h2 _).2 ((hz hP0 hgerm.self_of_nhds _).1 h3)
    exact (smul_eq_zero_iff κ g (g⁻¹ • q w) x).1 (by rw [smul_inv_smul]; exact h4)
  · filter_upwards [hPO, hgerm] with w h1 h2
    obtain ⟨φ, hφ⟩ := hui h1 h2
    exact ⟨φ.1.trans (F.canon κ g⁻¹ (q w)).1, fun ζ => congrArg (F.canon κ g⁻¹ (q w)).φ (hφ ζ)⟩
  · beta_reduce
    rw [hgu p hp, F.canon_proj κ g⁻¹ (q 0) (hqd hp), hgp]
  · filter_upwards [hPO, hgerm] with w h1 h2 p hp
    rw [hum h1 h2 p hp, F.canon_proj κ g⁻¹ (q w) (F.marks_dom κ _ hp)]
    have h3 := hgp p
    rw [hgm p hp] at h3
    rw [h3]
  · have k1 : CoreSmoothAt F.𝒟 (inner F.𝒟 twoScale) (id : W → W) (fun _ => F.c κ o₀)
        (fun _ => innerPar twoScale (F.c κ o₀)) (fun _ => innerInv F.𝒟 twoScale (F.c κ o₀)) 0 :=
      coreSmoothAt_innerInv (𝒟 := F.𝒟) (c := fun _ : W => F.c κ o₀) continuousAt_id
        ⟨fun _ => (F.c κ o₀).1, contDiffAt_const, Eventually.of_forall fun _ => rfl⟩ continuousAt_const (hs o₀)
    have k3 : CoreSmoothAt F.𝒟 F.𝒟 (id : W → W) (fun w => c' (τ w)) (fun w => F.c κ (q w))
        (fun w => relabel F.𝒟 (c' (τ w)) (F.c κ (q w))) 0 := by
      have he : ∀ᶠ w in 𝓝 (0 : W), c' (τ w) = F.c κ (q w) := by
        filter_upwards [hPO, hgerm] with w h1 h2 using hcq h1 h2
      exact coreSmoothAt_relabel id (hcs.congr (he.mono fun _ h => h.symm)) he
    have k4 : CoreSmoothAt F.𝒟 F.𝒟 (id : W → W) (fun w => F.c κ (q w)) (fun w => F.c κ (g⁻¹ • q w))
        (fun w => (F.canon κ g⁻¹ (q w)).φ) 0 :=
      ((F.coreSmoothAt_canon κ g⁻¹ (q 0)).pullback (s := q) hqc).mono (θ' := id) (τ := fun w => (q w).1) hqs
        (Eventually.of_forall fun _ => rfl)
    exact k4.comp' (k3.comp' (s3.comp' k1 continuousAt_id) continuousAt_id) continuousAt_id

end LocalFamily

end GWMemoir.General
