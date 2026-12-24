import GWMemoir.General.DomainFamilyMembers
import GWMemoir.General.DomainFamilyNeckRegions
import GWMemoir.General.DomainFamilyPksUnique
import GWMemoir.General.GenusInvariance

/-!
# The partial Kodaira differentials are bijective

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–24, Theorem 2.13.

Let `Y = α_{o₀}` be a member of the family.  There is an effective family `J(w)` of structures on `Y` which is constant
near the frozen necks and on the discs.  The surfaces `(Y, J(w))` are members `α_{o(w)}` with `o(0) = o₀`, so they
are isomorphic to `(Y, j*(o(w) - o₀))`.  Hence the Kodaira differential of `J` is the composition of the partial Kodaira
differential with the derivative of `o`, and the partial Kodaira differential is surjective.  The two spaces have the same
dimension by the formula `dim H¹(α) = 3 g_a + #M - #D - 3` and the invariance of `g_a` under gluing.

## Main results

* `ks_comp`: the Kodaira differential after a change of the parameters.
* **`LocalFamily.surjective_pks`**.
* **`LocalFamily.finrank_frozenParameters`**, **`LocalFamily.bijective_pks`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure FrozenBase NodalSurface

/-! ### Change of the parameters -/

section Change

variable {m : ℕ} {Y : NodalSurface m} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {K : V → AlmostComplexStructure E2 Y.S} {t : W → V} {Z : Set Y.S} {w₀ : W}

/-- **The chain rule for Kodaira differentials.** -/
theorem ks_comp (ht : ContDiffAt ℝ ∞ t w₀) (h : SmoothJ K (t w₀)) (h' : SmoothJ (fun w => K (t w)) w₀) (δ : W) :
    ks (fun w => K (t w)) Z h' δ = ks K Z h (fderiv ℝ t w₀ δ) := by
  refine congrArg (H1.mk (K (t w₀)) Z) (Omega01.ext fun x w => ?_)
  have a1 : HasFDerivAt (fun v => (K v).J x) (fderiv ℝ (fun v => (K v).J x) (t w₀)) (t w₀) :=
    ((SmoothFamilyAt.contDiffAt h x).differentiableAt (by simp)).hasFDerivAt
  have a2 := (a1.comp w₀ (ht.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [KSfield_apply, KSfield_apply]
  exact congrArg (fun L => L δ w) a2

lemma surjective_ks_of_eq {v : V} (hv : v = 0) (h : SmoothJ K v) (h0 : SmoothJ K 0) (hs : Surjective (ks K Z h)) :
    Surjective (ks K Z h0) := by
  subst hv; exact hs

end Change

namespace LocalFamily

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {κ : GluingProfile} (hs : F.Short κ) (o₀ : F.O)

/-- The projection of the parameters to `N(a₀)`. -/
def toNpar (a : α.X.nodes → ℂ) : F.Npar o₀ := by
  classical
  exact ⟨fun e => if o₀.1.1 e = 0 then 0 else a e, fun _ h => if_pos h⟩

lemma toNpar_eq {a : α.X.nodes → ℂ} (h : ∀ e, o₀.1.1 e = 0 → a e = 0) : (toNpar o₀ a).1 = a := by
  classical
  funext e
  change (if o₀.1.1 e = 0 then 0 else a e) = a e
  split_ifs with h1
  · exact (h e h1).symm
  · rfl

lemma contDiff_toNpar : ContDiff ℝ ∞ (toNpar o₀) := by
  classical
  let T : (α.X.nodes → ℂ) →ₗ[ℝ] F.Npar o₀ :=
    { toFun := toNpar o₀
      map_add' := fun a b => Subtype.ext (funext fun e => by
        change (if o₀.1.1 e = 0 then 0 else a e + b e) = (if _ then _ else _) + (if _ then _ else _)
        split_ifs <;> simp)
      map_smul' := fun r a => Subtype.ext (funext fun e => by
        change (if o₀.1.1 e = 0 then 0 else r • a e) = r • (if _ then _ else _)
        split_ifs <;> simp) }
  exact T.toContinuousLinearMap.contDiff

/-- **The partial Kodaira differentials are surjective.** -/
theorem surjective_pks (hα : α.Admissible) (hst : (F.surf κ o₀).IsStable) {ν : GluePar (inner F.𝒟 twoScale) → F.𝔡.E}
    {lam : GluePar (inner F.𝒟 twoScale) → α.X.nodes → ℂ} {c' : GluePar (inner F.𝒟 twoScale) → PlumbingPar α.X}
    {f : ∀ t : GluePar (inner F.𝒟 twoScale), (inner F.𝒟 twoScale).Glued t.2 → F.𝒟.Glued (c' t)}
    (hG : F.CenterGerm κ ν lam c' f) (hiso : F.CanonicalIsos κ) : Surjective (frozenFamily hs o₀).pks := by
  classical
  have hadm := F.admissible hα κ o₀
  have hZ : (F.surf κ o₀).Z.Finite := hadm.finite.union (finite_nodalPts _)
  set S := frozenFamily hs o₀ with hS
  have hne : ∀ c, Nonempty (F.𝒟.Glued c) := glued_nonempty F.𝒟
  obtain ⟨d, J, hJ, hJ0, hJb, hJO, hJD⟩ := exists_effectiveFamily_neck (Y := (F.surf κ o₀).X) (hk₀ := F.agreesOn o₀)
    (NodalSurface.Iso.refl _) (hs o₀) hZ (((prop_2_5 L) (F.surf κ o₀) hadm hst).1)
  obtain ⟨o, h, ho0, hos, hoz, hoi, hh0, hhm, hhs⟩ := exists_members hs o₀ hG hiso hJ.self_of_nhds hJ0
    (neckSet_iUnion (NodalSurface.Iso.refl _) (hs o₀)) hJO hJD
  -- the parameters of the frozen family
  let t : (Fin d → ℝ) → F.Npar o₀ × F.𝔡.E := fun w => (toNpar o₀ ((o w).1.1 - o₀.1.1), (o w).1.2 - o₀.1.2)
  have hts : ContDiffAt ℝ ∞ t 0 :=
    ((contDiff_toNpar o₀).contDiffAt.comp (0 : Fin d → ℝ) ((contDiffAt_fst.comp _ hos).sub contDiffAt_const)).prodMk
      ((contDiffAt_snd.comp _ hos).sub contDiffAt_const)
  have ht0 : t 0 = 0 := by
    change (toNpar o₀ ((o 0).1.1 - o₀.1.1), (o 0).1.2 - o₀.1.2) = 0
    rw [ho0, sub_self, sub_self]
    exact Prod.ext (Subtype.ext (toNpar_eq o₀ fun _ _ => rfl)) rfl
  have hto : ∀ᶠ w in 𝓝 0, addPar o₀ (t w) = (o w).1 := by
    filter_upwards [hoz] with w hw
    refine Prod.ext ?_ (add_sub_cancel _ _)
    change o₀.1.1 + (toNpar o₀ ((o w).1.1 - o₀.1.1)).1 = (o w).1.1
    rw [toNpar_eq o₀ fun e he => ?_, add_sub_cancel]
    rw [Pi.sub_apply, hw e he, he, sub_zero]
  let s : (Fin d → ℝ) → F.FrozenPar o₀ := fun w => if hw : addPar o₀ (t w) ∈ F.O then ⟨t w, hw⟩ else F.frozenZero o₀
  have hsv : ∀ᶠ w in 𝓝 0, (s w).1 = t w ∧ shift (s w) = o w := by
    filter_upwards [hto] with w hw
    have h1 : addPar o₀ (t w) ∈ F.O := by rw [hw]; exact (o w).2
    have e : s w = ⟨t w, h1⟩ := dif_pos h1
    exact ⟨by rw [e], by rw [e]; exact Subtype.ext hw⟩
  have hs0 : s 0 = F.frozenZero o₀ := Subtype.ext (hsv.self_of_nhds.1.trans ht0)
  have hss : ContDiffAt ℝ ∞ (fun w => (s w).1) 0 := hts.congr_of_eventuallyEq (hsv.mono fun _ h => h.1)
  have hsc : ContinuousAt s 0 := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hss.continuousAt
  -- the inverse maps of the frozen family
  let r : ∀ a : F.FrozenPar o₀, F.𝒟.Glued (F.c κ (shift a)) → F.𝒟.Glued (F.c κ o₀) := fun a => invFun (S.f a)
  have hrf : ∀ᶠ a in 𝓝 (F.frozenZero o₀), ∀ ζ, r a (S.f a ζ) = ζ := by
    filter_upwards [S.iso] with a ⟨φ, hφ⟩ ζ
    exact leftInverse_invFun (fun x y hxy => φ.φ.injective ((hφ x).trans (hxy.trans (hφ y).symm))) ζ
  have hθ : ContinuousAt (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (F.frozenZero o₀) :=
    continuous_subtype_val.continuousAt
  have hsp : SmoothPar (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun a => F.c κ (shift a)) (F.frozenZero o₀) :=
    ⟨fun w e => κ.const ((addPar o₀ w).1 e), contDiffAt_pi.2 fun e => (κ.contDiff_const.comp
      ((contDiff_apply ℝ ℂ e).comp (contDiff_fst.comp (contDiff_addPar o₀)))).contDiffAt,
      Eventually.of_forall fun a => funext fun e => κ.par_val _ e⟩
  have hrs : CoreSmoothAt F.𝒟 F.𝒟 (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun a => F.c κ (shift a))
      (fun _ => F.c κ o₀) r (F.frozenZero o₀) := by
    obtain ⟨φ, hφ⟩ := S.iso.self_of_nhds
    refine CoreSmoothAt.inv S.coreSmooth hθ continuousAt_const hsp φ.φ (fun ζ => (hφ ζ).symm)
      (fun p hp hn => ⟨p, ?_, hn, (S.f_zero p hp).symm⟩) hrf
    beta_reduce; rw [shift_zero]; exact hp
  -- the isomorphisms of `Y`
  let g : (Fin d → ℝ) → F.𝒟.Glued (F.c κ o₀) → F.𝒟.Glued (F.c κ o₀) := fun w ζ =>
    r (s w) (relabel F.𝒟 (F.c κ (o w)) (F.c κ (shift (s w))) (h w ζ))
  have hk' : SmoothJ (fun w => S.k (t w)) 0 :=
    SmoothFamilyAt.comp (A := fun v => (S.k v).J) (by rw [ht0]; exact S.smooth) hts
  have hrs' : ∀ᶠ w in 𝓝 (0 : Fin d → ℝ), ∀ ζ, r (s w) (S.f (s w) ζ) = ζ := hsc.eventually (by rw [hs0]; exact hrf)
  have hgi : ∀ᶠ w in 𝓝 (0 : Fin d → ℝ), ∃ Φ : (withJ (F.surf κ o₀).X (J w)).Iso (withJ (F.surf κ o₀).X (S.k (t w))),
      ∀ p, Φ.φ p = g w p := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Fin d → ℝ), ∃ φ : MarkedSurface.Iso ((F.surf κ o₀).withJ (S.k (s w).1))
        (F.surf κ (shift (s w))), ∀ ζ, φ.φ ζ = S.f (s w) ζ := hsc.eventually (by rw [hs0]; exact S.iso)
    filter_upwards [hoi, h1, hsv, hrs'] with w ⟨φ₁, a1⟩ ⟨φ₂, a2⟩ ⟨a3, a4⟩ a5
    obtain ⟨φ₃, a6⟩ := exists_iso_relabel (𝒟 := F.𝒟) (congrArg (F.c κ) a4.symm)
      (congrArg (fun o : F.O => F.𝔡.j o.1.2) a4.symm) (F.agreesOn (o w)) (F.agreesOn (shift (s w)))
    rw [← a3]
    refine ⟨(φ₁.trans φ₃).trans φ₂.1.symm, fun p => ?_⟩
    change φ₂.1.symm.φ (φ₃.φ (φ₁.φ p)) = r (s w) _
    have a7 := a5 (φ₂.1.symm.φ (φ₃.φ (φ₁.φ p)))
    refine a7.symm.trans (congrArg (r (s w)) (((a2 _).symm.trans (φ₂.1.φ.apply_symm_apply _)).trans
      ((a6 _).trans (congrArg _ (a1 p)))))
  have hcs : ∀ᶠ w in 𝓝 (0 : Fin d → ℝ), F.c κ (o w) = F.c κ (shift (s w)) := hsv.mono fun w h => by rw [h.2]
  have hg0 : ∀ ζ, g 0 ζ = ζ := fun ζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c κ o₀)) ζ
    have h1 : S.f (s 0) (F.𝒟.proj (F.c κ o₀) p) = F.𝒟.proj (F.c κ (shift (s 0))) p := by
      rw [hs0]; exact S.f_zero p hp
    refine (congrArg (r (s 0)) ((congrArg (relabel F.𝒟 _ _) (hh0 p hp)).trans
      ((relabel_proj hcs.self_of_nhds p).trans h1.symm))).trans (hrs'.self_of_nhds _)
  have hgf : ∀ᶠ w in 𝓝 (0 : Fin d → ℝ), ∀ z ∈ (F.surf κ o₀).Z, z ∉ nodalPts (F.surf κ o₀).X → g w z = z := by
    filter_upwards [hhm, hcs, hrs'] with w a1 a2 a3 z hz hzn
    obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 (hz.resolve_right hzn)
    have hp' : p ∈ α.marks := mem_iUnion_of_mem l hp
    have h1 : S.f (s w) (F.𝒟.proj (F.c κ o₀) p) = F.𝒟.proj (F.c κ (shift (s w))) p :=
      S.core _ _ fun x hx => disjoint_left.1 F.off_marks (mem_union.2 ⟨x, hx⟩) hp'
    exact (congrArg (r (s w)) ((congrArg (relabel F.𝒟 _ _) (a1 p hp')).trans
      ((relabel_proj a2 p).trans h1.symm))).trans (a3 _)
  have hshc : ContinuousAt (fun w => F.c κ (shift (s w))) 0 :=
    ContinuousAt.comp (g := fun a : F.FrozenPar o₀ => F.c κ (shift a))
      ((F.continuous_c κ).comp (continuous_shift o₀)).continuousAt hsc
  have hgs : CoreSmoothAt F.𝒟 F.𝒟 (id : (Fin d → ℝ) → _) (fun _ => F.c κ o₀) (fun _ => F.c κ o₀) g 0 := by
    have k2 : CoreSmoothAt F.𝒟 F.𝒟 (id : (Fin d → ℝ) → _) (fun w => F.c κ (o w)) (fun w => F.c κ (shift (s w)))
        (fun w => relabel F.𝒟 (F.c κ (o w)) (F.c κ (shift (s w)))) 0 :=
      coreSmoothAt_relabel id (hshc.congr (hcs.mono fun _ h => h.symm)) hcs
    have k3 : CoreSmoothAt F.𝒟 F.𝒟 (id : (Fin d → ℝ) → _) (fun w => F.c κ (shift (s w))) (fun _ => F.c κ o₀)
        (fun w => r (s w)) 0 := by
      have k4 := CoreSmoothAt.pullback (s := s) (t₀ := (0 : Fin d → ℝ)) (by rw [hs0]; exact hrs) hsc
      exact k4.mono (θ' := id) (τ := fun w => (s w).1) hss (Eventually.of_forall fun _ => rfl)
    exact k3.comp' (k2.comp' hhs continuousAt_id) continuousAt_id
  have hgo : ∀ p ∉ nodalPts (F.surf κ o₀).X, ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun z : (Fin d → ℝ) × (F.surf κ o₀).X.S => g z.1 z.2) (0, p) := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c κ o₀)) ζ
    refine contMDiffAt_of_coreSmoothAt_const (θ := id) (t₀ := (0 : Fin d → ℝ)) hgs
      (fun s hs => by rw [image_id]; exact hs) (fun _ _ => rfl) hp fun hn => hζ ?_
    exact (frozenBase hs o₀ |> fun _ => ⟨_, ⟨⟨p, hn⟩, (nodal_mem_dom_iff ⟨p, hn⟩).1 hp, rfl⟩, Sym2.mem_mk_left _ _⟩)
  have key := (ks_eq_of_isomorphisms hZ hJ.self_of_nhds hk' (by rw [hJ0, ht0]; exact (frozenJ_zero hs o₀).symm)
    hgi hg0 hgf hgo).1 hJb
  have hK : SmoothJ S.k (t 0) := by rw [ht0]; exact S.smooth
  refine surjective_ks_of_eq ht0 hK S.smooth fun a => ?_
  obtain ⟨δ, hδ⟩ := key.2 a
  exact ⟨_, (ks_comp hts hK hk' δ).symm.trans hδ⟩

/-! ### The dimensions -/

/-- `N(a₀)` has the dimension of the number of the glued pairs. -/
lemma finrank_Npar : finrank ℂ (F.Npar o₀) = Nat.card {e : α.X.nodes // o₀.1.1 e ≠ 0} := by
  classical
  let e : F.Npar o₀ ≃ₗ[ℂ] ({e : α.X.nodes // o₀.1.1 e ≠ 0} → ℂ) :=
    { toFun := fun b i => b.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun b => ⟨fun e => if h : o₀.1.1 e ≠ 0 then b ⟨e, h⟩ else 0, fun e h => dif_neg (not_not.2 h)⟩
      left_inv := fun b => Subtype.ext (funext fun e => by
        by_cases h : o₀.1.1 e = 0
        · exact (dif_neg (not_not.2 h)).trans (b.2 e h).symm
        · exact dif_pos h)
      right_inv := fun b => funext fun i => dif_pos i.2 }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **The dimension of the space of the parameters** of the frozen family is that of `H¹(α_{o₀})`. -/
theorem finrank_frozenParameters (hα : α.Admissible) (hstα : α.IsStable) (hst : (F.surf κ o₀).IsStable) :
    finrank ℝ (F.Npar o₀ × F.𝔡.E) = finrank ℝ (F.surf κ o₀).H1 := by
  obtain ⟨-, hf1, h1⟩ := (prop_2_5 L) α hα hstα
  obtain ⟨-, hf2, h2⟩ := (prop_2_5 L) (F.surf κ o₀) (F.admissible hα κ o₀) hst
  rw [show (F.surf κ o₀).X.arithGenus = α.X.arithGenus from arithGenus_gluedC F.𝒟 (F.c κ o₀) _ (F.agreesOn o₀)] at h2
  have h3 : (F.surf κ o₀).marks.ncard = α.marks.ncard := by
    change (α.glue _ _ _ _).marks.ncard = _
    rw [MarkedSurface.marks_glue]; exact ncard_image_of_injOn (MarkedSurface.injOn_marks F.off_marks)
  have h4 : (F.surf κ o₀).X.nodes.ncard + Nat.card (GluedPair (F.c κ o₀)) = α.X.nodes.ncard :=
    ncard_gluedNodes (𝒟 := F.𝒟) (c := F.c κ o₀)
  have h5 : Nat.card (GluedPair (F.c κ o₀)) = finrank ℂ (F.Npar o₀) := by
    rw [finrank_Npar]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun e => not_congr ?_)
    rw [c, κ.par_val, GluingProfile.const_eq_zero_iff]; rfl
  obtain ⟨e, -⟩ := F.𝔡.natural
  have h6 : finrank ℂ F.𝔡.E = finrank ℂ α.H1 := e.finrank_eq
  rw [finrank_prod, finrank_real_of_complex, finrank_real_of_complex, finrank_real_of_complex]
  rw [h3] at h2
  omega

/-- **The partial Kodaira differentials are bijective.** -/
theorem bijective_pks (hα : α.Admissible) (hstα : α.IsStable) (hst : (F.surf κ o₀).IsStable)
    {ν : GluePar (inner F.𝒟 twoScale) → F.𝔡.E}
    {lam : GluePar (inner F.𝒟 twoScale) → α.X.nodes → ℂ} {c' : GluePar (inner F.𝒟 twoScale) → PlumbingPar α.X}
    {f : ∀ t : GluePar (inner F.𝒟 twoScale), (inner F.𝒟 twoScale).Glued t.2 → F.𝒟.Glued (c' t)}
    (hG : F.CenterGerm κ ν lam c' f) (hiso : F.CanonicalIsos κ) : Bijective (frozenFamily hs o₀).pks := by
  have h1 := surjective_pks hs o₀ hα hst hG hiso
  have hf : FiniteDimensional ℂ (F.surf κ o₀).H1 := ((prop_2_5 L) (F.surf κ o₀) (F.admissible hα κ o₀) hst).2.1
  have key : ∀ j : AlmostComplexStructure E2 (F.surf κ o₀).X.S, j = (F.surf κ o₀).X.j →
      FiniteDimensional ℝ (H1 j (F.surf κ o₀).Z) ∧ finrank ℝ (H1 j (F.surf κ o₀).Z) = finrank ℝ (F.surf κ o₀).H1 := by
    rintro _ rfl
    exact ⟨FiniteDimensional.complexToReal _, rfl⟩
  obtain ⟨h2, h3⟩ := key ((frozenFamily hs o₀).k 0) (frozenFamily hs o₀).k_zero
  have h4 := (finrank_frozenParameters (κ := κ) o₀ hα hstα hst).trans h3.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h4).2 h1, h1⟩

end LocalFamily

end GWMemoir.General
