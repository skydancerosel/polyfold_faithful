import GWMemoir.General.DomainFamilyPksUnique
import GWMemoir.General.StabilizationMap

/-!
# The parameters of isomorphic families are complex linear functions of each other

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1, pp. 19-20 and 24-25 (Proposition 2.18).

Let `F` and `F'` be two families `(a, v) ↦ α_{(a, v)}`, `(a', v') ↦ α'_{(a', v')}` with complex linear partial Kodaira
differentials, and let `o ↦ μ(o)` be a smooth map between the parameters with a smooth family of isomorphisms
`f_o : α_o → α'_{μ(o)}`, where some of the marked points of `α_o` are forgotten.  With frozen gluing parameters this is a family of
isomorphisms `(Y, k(w)) → (Y', k'(t(w)))` between fixed surfaces.  Differentiation gives
`[Dk'(0) (Dt(0)δ)] = φ_* [Dk(0)δ]` in `H¹(Y')`, where `φ` is the isomorphism for `w = 0`.  So the derivative of `μ` is complex
linear at the parameters for which all the nodes are glued.

## Main results

* **`ks_eq_map_of_isomorphisms`**: the Kodaira classes of two families of structures which are related by a family of
  isomorphisms.
* `eventually_marked_const`: a core-continuous family of isomorphisms maps a marked point to a fixed marked point.
* **`fderiv_smul_I_of_isomorphisms`**: the derivative of the map between the parameters is complex linear.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
open scoped Manifold ContDiff Topology
open Set Function Filter Metric Complex
noncomputable section
namespace GWMemoir.General
open SmallDiskStructure LocalFamily MarkedSurface

/-! ## 1. Families of structures on fixed surfaces -/

section Surface

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {Y Y' : NodalSurface 0} {k : W → AlmostComplexStructure E2 Y.S}
  {k' : W' → AlmostComplexStructure E2 Y'.S} {t : W → W'} {h : W → Y.S → Y'.S} {Z : Set Y.S} {Z' : Set Y'.S}

private lemma imDbar_cast {j j' : AlmostComplexStructure E2 Y'.S} (e : j = j') {A : Omega01 j} (hA : A ∈ imDbar j Z') :
    ∃ A' ∈ imDbar j' Z', A'.val = A.val := by
  subst e; exact ⟨A, hA, rfl⟩

/-- **The Kodaira classes of families of structures related by isomorphisms.**  Let `k(w)` on `Y` and `k'(w')` on `Y'` be smooth
at `0`, let `t(w)` be smooth with `t(0) = 0`, and `h_w : (Y, k(w)) → (Y', k'(t(w)))` isomorphisms with `h_0 = φ`, which map the points
`φ⁻¹(z)`, `z ∈ Z'`, to `z`.  Then `[Dk'(0)(Dt(0)δ)] = φ_*[Dk(0)δ]`. -/
theorem ks_eq_map_of_isomorphisms (hZf : Z'.Finite) (hk : SmoothJ k 0) (hk' : SmoothJ k' 0)
    (ht : ContDiffAt ℝ ∞ t 0) (ht0 : t 0 = 0) (φ : (withJ Y (k 0)).Iso (withJ Y' (k' 0)))
    (hiso : ∀ᶠ w in 𝓝 (0 : W), ∃ Φ : (withJ Y (k w)).Iso (withJ Y' (k' (t w))), ∀ p, Φ.φ p = h w p)
    (h0 : ∀ p, h 0 p = φ.φ p) (hZ : MapsTo φ.φ.symm Z' Z)
    (hfix : ∀ᶠ w in 𝓝 (0 : W), ∀ z ∈ Z', z ∉ nodalPts Y' → h w (φ.φ.symm z) = z)
    (hoff : ∀ p ∉ nodalPts Y, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × Y.S => h z.1 z.2) (0, p))
    (δ : W) : ks k' Z' hk' (fderiv ℝ t 0 δ) = H1.map φ.holo hZ (ks k Z hk δ) := by
  let ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y'.S Y.S ∞ := φ.φ.symm
  let K : W → AlmostComplexStructure E2 Y'.S := fun w => pushJ ψ.symm (k w)
  have hKs : SmoothJ K 0 := smoothJ_of_intertwines hk fun y₀ =>
    ⟨fun z => ψ z.2, ψ.contMDiffAt.comp _ contMDiffAt_snd, immersive_diffeo _,
      Eventually.of_forall fun z => intertwines_pull _ _ _⟩
  have hKh : ∀ w, IsHolDiffeo ψ (K w) (k w) := fun w => isHolDiffeo_pushJ_symm ψ (k w)
  have hK0 : K 0 = k' (t 0) := by
    rw [ht0]
    have h1 : IsHolDiffeo (φ.φ) (k 0) (k' 0) := φ.holo
    exact acs_ext fun x => ((hKh 0).trans h1).eq_of_id (Eventually.of_forall fun x => φ.φ.apply_symm_apply x)
  have hks : SmoothJ (fun w => k' (t w)) 0 :=
    SmoothFamilyAt.comp (A := fun v => (k' v).J) (by rw [ht0]; exact hk') ht
  have hψn : Sym2.map ψ '' Y'.nodes = Y.nodes := φ.symm.nodes
  let Ψ : ∀ w, (withJ Y' (K w)).Iso (withJ Y (k w)) := fun w => ⟨ψ, hKh w, fun i => i.elim0, hψn⟩
  have hnod : ∀ p ∉ nodalPts Y', ψ p ∉ nodalPts Y := fun p hp hq => hp ((mem_nodalPts_iso (Ψ 0)).1 hq)
  obtain ⟨A, hA, hAv⟩ := comparison_of_isomorphisms (Y := Y') (g := fun w y => h w (ψ y)) hZf hKs hks hK0 (by
      filter_upwards [hiso] with w ⟨Φ, hΦ⟩
      exact ⟨(Ψ w).trans Φ, fun p => hΦ _⟩)
    (fun p => (h0 _).trans (φ.φ.apply_symm_apply p)) hfix
    (fun p hp => ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ((0 : W), p) (g := fun z : W × Y.S => h z.1 z.2)
      (f := fun z : W × Y'.S => (z.1, ψ z.2)) (hoff _ (hnod p hp))
      (contMDiffAt_fst.prodMk (ψ.contMDiffAt.comp _ contMDiffAt_snd))) δ
  obtain ⟨A', hA', hAA⟩ := imDbar_cast (congrArg k' ht0) hA
  have hφk : ∀ w, IsHolDiffeo φ.φ (k w) (K w) := fun w => (hKh w).symm
  have e1 : ∀ p, (KSfield K hKs δ).val p = (Omega01.push φ.holo (KSfield k hk δ)).val p := fun p => by
    have := KSfield_push (ContinuousLinearMap.id ℝ W) hk (by exact hKs) φ.φ (Eventually.of_forall hφk) δ
    exact congrArg (fun B : Omega01 _ => B.val p) this
  have e2 : ∀ p, (KSfield (fun w => k' (t w)) hks δ).val p = (KSfield k' hk' (fderiv ℝ t 0 δ)).val p := fun p => by
    have a0 : ContDiffAt ℝ ∞ (fun v => (k' v).J p) (t 0) := by rw [ht0]; exact SmoothFamilyAt.contDiffAt hk' p
    have a1 : HasFDerivAt (fun v => (k' v).J p) (fderiv ℝ (fun v => (k' v).J p) (t 0)) (t 0) :=
      (a0.differentiableAt (by simp)).hasFDerivAt
    have a2 := (a1.comp (0 : W) (ht.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [KSfield_apply, KSfield_apply]
    refine (congrArg (fun L => L δ) a2).trans ?_
    rw [ht0]; rfl
  refine Eq.symm ((Submodule.Quotient.eq _).2 ?_)
  have e3 : Omega01.push φ.holo (KSfield k hk δ) - KSfield k' hk' (fderiv ℝ t 0 δ) = A' := Omega01.ext fun x v => by
    refine Eq.symm (congrArg (fun T : E2 →L[ℝ] E2 => T v) ?_)
    exact ((congrFun hAA x).trans (hAv x)).trans (congrArg₂ (· - ·) (e1 x) (e2 x))
  rw [e3]; exact hA'

end Surface

/-! ## 2. The parameters of two families -/

section Family

variable {L : Type} {κ : GluingProfile} {α β : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily β}

/-- **A core-continuous family of isomorphisms maps a marked point to a fixed marked point.** -/
lemma eventually_marked_const {E : Set L} {T : Type*} [TopologicalSpace T] {c : T → PlumbingPar α.X} {ν : T → F'.O}
    {f : ∀ t, F.𝒟.Glued (c t) → F'.𝒟.Glued (F'.c κ (ν t))} {t₀ : T} (hβ : β.Admissible)
    (hc : ∀ t, α.marks ⊆ F.𝒟.dom (c t)) (hαn : Disjoint α.marks (nodalPts α.X))
    (hf : CoreContinuousAt F.𝒟 F'.𝒟 c (fun t => F'.c κ (ν t)) f t₀) (hν : ContinuousAt ν t₀)
    (hm : ∀ᶠ t in 𝓝 t₀, ∀ l ∉ E, ∀ p ∈ α.P l, f t (F.𝒟.proj (c t) p) ∈ F'.𝒟.proj (F'.c κ (ν t)) '' β.P l)
    {l : L} (hl : l ∉ E) {p : α.X.S} (hp : p ∈ α.P l) {q : β.X.S} (hq : q ∈ β.P l)
    (hpq : F'.𝒟.proj (F'.c κ (ν t₀)) q = f t₀ (F.𝒟.proj (c t₀) p)) :
    ∀ᶠ t in 𝓝 t₀, f t (F.𝒟.proj (c t) p) = F'.𝒟.proj (F'.c κ (ν t)) q := by
  have hpm : p ∈ α.marks := mem_iUnion_of_mem l hp
  have hqm : q ∈ β.marks := mem_iUnion_of_mem l hq
  obtain ⟨G, h1, h2, h3⟩ := hf.exists_lift (ContinuousAt.comp (g := F'.c κ) (F'.continuous_c κ).continuousAt hν) (hc _ hpm)
    (disjoint_left.1 hαn hpm) (F'.marks_dom κ _ hqm) hpq
  have h4 : ContinuousAt (fun t => ((t, p) : T × α.X.S)) t₀ := continuousAt_id.prodMk continuousAt_const
  have h5 : (β.marks \ {q})ᶜ ∈ 𝓝 (G (t₀, p)) := by
    rw [h2]
    exact (hβ.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [h4.eventually h3, (ContinuousAt.comp (g := G) (f := fun t => ((t, p) : T × α.X.S)) h1 h4).eventually h5, hm] with t a1 a2 a3
  obtain ⟨q', hq', b1⟩ := a3 l hl p hp
  have hqm' : q' ∈ β.marks := mem_iUnion_of_mem l hq'
  have b2 : G (t, p) = q' := by
    rcases (proj_eq_iff a1.1 (F'.marks_dom κ _ hqm')).1 (a1.2.trans b1.symm) with b3 | ⟨x, b3⟩
    · exact b3
    · exact absurd hqm' (disjoint_left.1 F'.off_marks (mem_union.2 ⟨_, disk_subset_cdisk _ _ b3.2.2.1⟩))
  have b4 : q' = q := by
    by_contra hne
    exact a2 (show G (t, p) ∈ _ by rw [b2]; exact ⟨hqm', hne⟩)
  rw [← b4]; exact b1.symm

set_option maxHeartbeats 1600000 in
/-- **The derivative of the map between the parameters is complex linear.**  Let `o ↦ μ(o)` be a map between the parameters of
two families, smooth at `o₀`, with a core-smooth family of isomorphisms from the surfaces `α_o` without the marked points with labels in
`E` to the surfaces `α'_{μ(o)}`.  Let all gluing parameters of `o₀` and `μ(o₀)` be different from `0`, and let the partial Kodaira
differentials at these points be complex linear, the second one injective.  Then the derivative of `μ` at `o₀` is complex linear. -/
theorem fderiv_smul_I_of_isomorphisms {E : Set L} (hα : α.Admissible) (hβ : β.Admissible) {o₀ : F.O} {μ : F.O → F'.O}
    {f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))} (S : F.FrozenFamily κ o₀) (S' : F'.FrozenFamily κ (μ o₀))
    (hS : ∀ w, S.pks (I • w) = I • S.pks w) (hS' : ∀ w, S'.pks (I • w) = I • S'.pks w) (hinj : Injective S'.pks)
    (hμ : ContinuousAt μ o₀) {m : F.Param → F'.Param} (hm : ContDiffAt ℝ ∞ m o₀.1) (he : ∀ᶠ o in 𝓝 o₀, (μ o).1 = m o.1)
    (hiso : ∀ᶠ o in 𝓝 o₀, ∃ φ : MarkedSurface.Iso ((F.surf κ o).eraseSet E) (F'.surf κ (μ o)), ∀ ζ, φ.φ ζ = f o ζ)
    (hf : CoreSmoothAt F.𝒟 F'.𝒟 (Subtype.val : F.O → F.Param) (F.c κ) (fun o => F'.c κ (μ o)) f o₀)
    (h0 : ∀ e, o₀.1.1 e ≠ 0) (h0' : ∀ e, (μ o₀).1.1 e ≠ 0) (v : F.Param) :
    fderiv ℝ m o₀.1 (I • v) = I • fderiv ℝ m o₀.1 v := by
  classical
  have hadm' := F'.admissible hβ κ (μ o₀)
  have hZ : (F'.surf κ (μ o₀)).Z.Finite := hadm'.finite.union (finite_nodalPts _)
  have hne : ∀ c, Nonempty (F'.𝒟.Glued c) := glued_nonempty F'.𝒟
  -- the parameters of the second frozen family
  let R : F'.Param →ₗ[ℂ] F'.Npar (μ o₀) × F'.𝔡.E :=
    { toFun := fun x => (⟨x.1, fun p hp => absurd hp (h0' p)⟩, x.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hRc : ContDiff ℝ ∞ R := (R.restrictScalars ℝ).toContinuousLinearMap.contDiff
  let s : F.FrozenPar o₀ → F'.FrozenPar (μ o₀) := fun a => ⟨R ((μ (shift a)).1 - (μ o₀).1), by
    have : (((μ o₀).1.1 + ((μ (shift a)).1 - (μ o₀).1).1, (μ o₀).1.2 + ((μ (shift a)).1 - (μ o₀).1).2) : F'.Param) =
      (μ (shift a)).1 := add_sub_cancel (μ o₀).1 (μ (shift a)).1
    change (((μ o₀).1.1 + ((μ (shift a)).1 - (μ o₀).1).1, (μ o₀).1.2 + ((μ (shift a)).1 - (μ o₀).1).2) : F'.Param) ∈ F'.O
    rw [this]; exact (μ (shift a)).2⟩
  have hss : ∀ a, shift (s a) = μ (shift a) := fun a => Subtype.ext (add_sub_cancel (μ o₀).1 (μ (shift a)).1)
  -- the base point, and the map between the parameters of the frozen families
  let z₀ := F.frozenZero o₀
  have hsz : shift z₀ = o₀ := shift_zero o₀
  have hs0 : s z₀ = F'.frozenZero (μ o₀) := Subtype.ext (by
    change R ((μ (shift z₀)).1 - (μ o₀).1) = 0
    rw [hsz, sub_self, map_zero])
  let t : F.Npar o₀ × F.𝔡.E → F'.Npar (μ o₀) × F'.𝔡.E := fun w => R (m (addPar o₀ w) - (μ o₀).1)
  have hts : ContDiffAt ℝ ∞ t 0 := by
    refine hRc.contDiffAt.comp (0 : F.Npar o₀ × F.𝔡.E) (ContDiffAt.sub ?_ contDiffAt_const)
    exact ContDiffAt.comp (0 : F.Npar o₀ × F.𝔡.E) (g := m) (by rw [addPar_zero]; exact hm) (contDiff_addPar o₀).contDiffAt
  have ht0 : t 0 = 0 := by
    change R (m (addPar o₀ 0) - (μ o₀).1) = 0
    rw [addPar_zero, ← he.self_of_nhds, sub_self, map_zero]
  have hshc : ContinuousAt (shift : F.FrozenPar o₀ → F.O) z₀ := (continuous_shift o₀).continuousAt
  have hsh : Tendsto (shift : F.FrozenPar o₀ → F.O) (𝓝 z₀) (𝓝 o₀) := by
    have := hshc.tendsto; rwa [hsz] at this
  have hst : ∀ᶠ a in 𝓝 z₀, (s a).1 = t a.1 := (hsh.eventually he).mono fun a h => by
    change R ((μ (shift a)).1 - _) = R (m (shift a).1 - _); rw [h]
  have hθ : ContinuousAt (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) z₀ := continuous_subtype_val.continuousAt
  have hsc : ContinuousAt s z₀ := Topology.IsInducing.subtypeVal.continuousAt_iff.2
    ((ContinuousAt.comp (g := t) (f := (Subtype.val : F.FrozenPar o₀ → _)) hts.continuousAt hθ).congr (hst.mono fun _ h => h.symm))
  -- the inverse maps of the second frozen family
  let r : ∀ a : F'.FrozenPar (μ o₀), F'.𝒟.Glued (F'.c κ (shift a)) → F'.𝒟.Glued (F'.c κ (μ o₀)) := fun a => invFun (S'.f a)
  have hrf : ∀ᶠ a in 𝓝 (F'.frozenZero (μ o₀)), ∀ ζ, r a (S'.f a ζ) = ζ := by
    filter_upwards [S'.iso] with a ⟨φ, hφ⟩ ζ
    exact leftInverse_invFun (fun x y hxy => φ.φ.injective ((hφ x).trans (hxy.trans (hφ y).symm))) ζ
  have hsp : SmoothPar (Subtype.val : F'.FrozenPar (μ o₀) → F'.Npar (μ o₀) × F'.𝔡.E) (fun a => F'.c κ (shift a))
      (F'.frozenZero (μ o₀)) := by
    have h1 : SmoothGluingPar (Subtype.val : F'.FrozenPar (μ o₀) → F'.Npar (μ o₀) × F'.𝔡.E) (fun a => F'.a (shift a))
      (F'.frozenZero (μ o₀)) := ⟨fun w => (addPar (μ o₀) w).1, (contDiff_fst.comp (contDiff_addPar (μ o₀))).contDiffAt, Eventually.of_forall fun _ => rfl⟩
    exact h1.par κ
  have hrs : CoreSmoothAt F'.𝒟 F'.𝒟 (Subtype.val : F'.FrozenPar (μ o₀) → F'.Npar (μ o₀) × F'.𝔡.E) (fun a => F'.c κ (shift a))
      (fun _ => F'.c κ (μ o₀)) r (F'.frozenZero (μ o₀)) := by
    obtain ⟨φ, hφ⟩ := S'.iso.self_of_nhds
    refine CoreSmoothAt.inv S'.coreSmooth continuous_subtype_val.continuousAt continuousAt_const hsp φ.φ (fun ζ => (hφ ζ).symm)
      (fun p hp hn => ⟨p, ?_, hn, (S'.f_zero p hp).symm⟩) hrf
    rw [shift_zero]; exact hp
  -- the maps `Y → Y'`
  let H : F.FrozenPar o₀ → F.𝒟.Glued (F.c κ o₀) → F'.𝒟.Glued (F'.c κ (μ o₀)) := fun a ζ =>
    r (s a) (relabel F'.𝒟 (F'.c κ (μ (shift a))) (F'.c κ (shift (s a))) (f (shift a) (S.f a ζ)))
  have hrs' : ∀ᶠ a in 𝓝 z₀, ∀ ζ, r (s a) (S'.f (s a) ζ) = ζ := hsc.eventually (by rw [hs0]; exact hrf)
  have hcs : ∀ a, F'.c κ (μ (shift a)) = F'.c κ (shift (s a)) := fun a => by rw [hss]
  obtain ⟨φ₀, hφ₀⟩ := hiso.self_of_nhds
  have hH0 : ∀ ζ, H z₀ ζ = φ₀.φ ζ := fun ζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c κ o₀)) ζ
    obtain ⟨q, hq, hpq⟩ := GluingRel.exists_rep (G := F'.𝒟.plumb (F'.c κ (μ o₀))) (f o₀ (F.𝒟.proj (F.c κ o₀) p))
    have key : ∀ o, o = o₀ → f o (F.𝒟.proj (F.c κ o) p) = F'.𝒟.proj (F'.c κ (μ o)) q := by
      rintro _ rfl; exact hpq.symm
    have key' : ∀ b, b = F'.frozenZero (μ o₀) → S'.f b (F'.𝒟.proj (F'.c κ (μ o₀)) q) = F'.𝒟.proj (F'.c κ (shift b)) q := by
      rintro _ rfl; exact S'.f_zero q hq
    have a1 : f (shift z₀) (S.f z₀ (F.𝒟.proj (F.c κ o₀) p)) = F'.𝒟.proj (F'.c κ (μ (shift z₀))) q :=
      (congrArg (f (shift z₀)) (S.f_zero p hp)).trans (key _ hsz)
    refine Eq.trans ?_ (hpq.trans (hφ₀ _).symm)
    exact (congrArg (r (s z₀)) ((congrArg (relabel F'.𝒟 _ _) a1).trans ((relabel_proj (hcs z₀) q).trans
      (key' _ hs0).symm))).trans (hrs'.self_of_nhds _)
  have hHs : CoreSmoothAt F.𝒟 F'.𝒟 (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun _ => F.c κ o₀)
      (fun _ => F'.c κ (μ o₀)) H z₀ := by
    have hμc : ContinuousAt (fun a : F.FrozenPar o₀ => F'.c κ (μ (shift a))) z₀ :=
      ((F'.continuous_c κ).tendsto _).comp ((hμ.tendsto.comp hsh).trans (by rw [hsz]))
    have k1 : CoreSmoothAt F.𝒟 F'.𝒟 (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun a => F.c κ (shift a))
        (fun a => F'.c κ (μ (shift a))) (fun a => f (shift a)) z₀ :=
      (CoreSmoothAt.pullback (s := (shift : F.FrozenPar o₀ → F.O)) (t₀ := z₀) (by rw [hsz]; exact hf) hshc).mono
        (τ := addPar o₀) (contDiff_addPar o₀).contDiffAt (Eventually.of_forall fun _ => rfl)
    have k2 : CoreSmoothAt F'.𝒟 F'.𝒟 (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun a => F'.c κ (μ (shift a)))
        (fun a => F'.c κ (shift (s a))) (fun a => relabel F'.𝒟 (F'.c κ (μ (shift a))) (F'.c κ (shift (s a)))) z₀ :=
      coreSmoothAt_relabel _ hμc (Eventually.of_forall hcs)
    have k3 : CoreSmoothAt F'.𝒟 F'.𝒟 (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun a => F'.c κ (shift (s a)))
        (fun _ => F'.c κ (μ o₀)) (fun a => r (s a)) z₀ :=
      (CoreSmoothAt.pullback (s := s) (t₀ := z₀) (by rw [hs0]; exact hrs) hsc).mono (τ := t) hts hst
    exact k3.comp' (k2.comp' (k1.comp' S.coreSmooth hθ) hθ) hθ
  -- the maps for all parameters
  let h : F.Npar o₀ × F.𝔡.E → (F.surf κ o₀).X.S → (F'.surf κ (μ o₀)).X.S := fun w ζ =>
    if hw : ((o₀.1.1 + w.1.1, o₀.1.2 + w.2) : F.Param) ∈ F.O then H ⟨w, hw⟩ ζ else φ₀.φ ζ
  have hhH : ∀ (a : F.FrozenPar o₀) ζ, h a.1 ζ = H a ζ := fun a ζ => dif_pos a.2
  have hval : ∀ {P : F.FrozenPar o₀ → Prop}, (∀ᶠ a in 𝓝 z₀, P a) →
      ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∃ a : F.FrozenPar o₀, a.1 = w ∧ P a := fun hP => by
    filter_upwards [image_val_mem_nhds _ hP] with w ⟨a, h1, h2⟩
    exact ⟨a, h2, h1⟩
  have hisoh : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∃ Φ : (withJ (F.surf κ o₀).X (S.k w)).Iso
      (withJ (F'.surf κ (μ o₀)).X (S'.k (t w))), ∀ p, Φ.φ p = h w p := by
    have h1 : ∀ᶠ a in 𝓝 z₀, ∃ φ : MarkedSurface.Iso ((F'.surf κ (μ o₀)).withJ (S'.k (s a).1))
        (F'.surf κ (shift (s a))), ∀ ζ, φ.φ ζ = S'.f (s a) ζ := hsc.eventually (by rw [hs0]; exact S'.iso)
    filter_upwards [hval (S.iso.and (h1.and (hrs'.and (hst.and (hsh.eventually hiso)))))] with w hw
    obtain ⟨a, rfl, ⟨φ₁, a1⟩, ⟨φ₂, a2⟩, a3, a4, ⟨φ₄, a5⟩⟩ := hw
    obtain ⟨φ₃, a6⟩ := exists_iso_relabel (𝒟 := F'.𝒟) (hcs a)
      (congrArg (fun o : F'.O => F'.𝔡.j o.1.2) (hss a).symm) (F'.agreesOn (μ (shift a))) (F'.agreesOn (shift (s a)))
    rw [← a4]
    let φ₄' : (F.surf κ (shift a)).X.Iso (F'.surf κ (μ (shift a))).X := φ₄.1
    refine ⟨((φ₁.1.trans φ₄').trans φ₃).trans φ₂.1.symm, fun p => ?_⟩
    refine Eq.trans ?_ (hhH a p).symm
    change φ₂.1.symm.φ (φ₃.φ (φ₄.φ (φ₁.φ p))) = r (s a) _
    refine (a3 _).symm.trans (congrArg (r (s a)) (((a2 _).symm.trans (φ₂.1.φ.apply_symm_apply _)).trans
      ((a6 _).trans (congrArg _ ((a5 _).trans (congrArg _ (a1 p)))))))
  have hh0 : ∀ p, h 0 p = φ₀.φ p := fun p => (hhH z₀ p).trans (hH0 p)
  have hZm : MapsTo φ₀.φ.symm (F'.surf κ (μ o₀)).Z (F.surf κ o₀).Z := fun z hz => by
    rcases φ₀.symm.mapsTo_Z hz with h1 | h1
    · exact Or.inl (marks_eraseSet_subset h1)
    · exact Or.inr h1
  have hfix : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∀ z ∈ (F'.surf κ (μ o₀)).Z, z ∉ nodalPts (F'.surf κ (μ o₀)).X →
      h w (φ₀.φ.symm z) = z := by
    have hm' : ∀ᶠ o in 𝓝 o₀, ∀ l ∉ E, ∀ p ∈ α.P l, f o (F.𝒟.proj (F.c κ o) p) ∈ F'.𝒟.proj (F'.c κ (μ o)) '' β.P l := by
      filter_upwards [hiso] with o ⟨φ, hφ⟩ l hl p hp
      have b1 : F.𝒟.proj (F.c κ o) p ∈ ((F.surf κ o).eraseSet E).P l := mem_eraseSet.2 ⟨hl, mem_image_of_mem _ hp⟩
      have b2 : φ.φ (F.𝒟.proj (F.c κ o) p) ∈ (F'.surf κ (μ o)).P l := by rw [← φ.2 l]; exact mem_image_of_mem _ b1
      exact mem_of_eq_of_mem (hφ _).symm b2
    refine (eventually_all_finite hadm'.finite (p := fun (z : (F'.surf κ (μ o₀)).X.S) (w : F.Npar o₀ × F.𝔡.E) =>
      h w (φ₀.φ.symm z) = z)).2 ?_ |>.mono fun w hw z hz hzn => hw z (hz.resolve_right hzn)
    intro z hz
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz
    have b1 : φ₀.φ.symm z ∈ ((F.surf κ o₀).eraseSet E).P l := by
      rw [← φ₀.symm.2 l]; exact mem_image_of_mem _ hl
    obtain ⟨hlE, p, hp, hpz⟩ := mem_eraseSet.1 b1
    obtain ⟨q, hq, rfl⟩ := hl
    have hpm : p ∈ α.marks := mem_iUnion_of_mem l hp
    have hqm : q ∈ β.marks := mem_iUnion_of_mem l hq
    have b2 : F'.𝒟.proj (F'.c κ (μ o₀)) q = f o₀ (F.𝒟.proj (F.c κ o₀) p) := by
      refine Eq.trans ?_ (hφ₀ _)
      exact (φ₀.φ.apply_symm_apply _).symm.trans (congrArg φ₀.φ hpz.symm)
    have b3 := eventually_marked_const (E := E) hβ (F.marks_dom κ) hα.off_nodes (hf.coreContinuousAt continuousAt_subtype_val)
      hμ hm' hlE hp hq b2
    filter_upwards [hval ((hsh.eventually b3).and hrs')] with w ⟨a, hw, c1, c2⟩
    subst hw
    refine (hhH a _).trans ?_
    have c3 : S.f a (φ₀.φ.symm (F'.𝒟.proj (F'.c κ (μ o₀)) q)) = F.𝒟.proj (F.c κ (shift a)) p :=
      (congrArg (S.f a) hpz.symm).trans (S.core a p fun x hx => disjoint_left.1 F.off_marks (mem_union.2 ⟨x, hx⟩) hpm)
    have c4 : S'.f (s a) (F'.𝒟.proj (F'.c κ (μ o₀)) q) = F'.𝒟.proj (F'.c κ (shift (s a))) q :=
      S'.core _ _ fun x hx => disjoint_left.1 F'.off_marks (mem_union.2 ⟨x, hx⟩) hqm
    exact (congrArg (r (s a)) ((congrArg (relabel F'.𝒟 _ _) ((congrArg (f (shift a)) c3).trans c1)).trans
      ((relabel_proj (hcs a) q).trans c4.symm))).trans (c2 _)
  have hoff : ∀ p ∉ nodalPts (F.surf κ o₀).X, ContMDiffAt (𝓘(ℝ, F.Npar o₀ × F.𝔡.E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun z : (F.Npar o₀ × F.𝔡.E) × (F.surf κ o₀).X.S => h z.1 z.2) (0, p) := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c κ o₀)) ζ
    refine contMDiffAt_of_coreSmoothAt_const (t₀ := z₀) (g := h) hHs (fun s hs => image_val_mem_nhds s hs) hhH hp fun hn => hζ ?_
    exact (mem_nodalPts_glueC (F.agreesOn o₀)).2 ⟨⟨p, hn⟩, (nodal_mem_dom_iff (𝒟 := F.𝒟) ⟨p, hn⟩).1 hp, rfl⟩
  have hholo : IsHolDiffeo φ₀.φ (S.k 0) (S'.k 0) := by rw [S.k_zero, S'.k_zero]; exact φ₀.1.holo
  let Φ₀ : (withJ (F.surf κ o₀).X (S.k 0)).Iso (withJ (F'.surf κ (μ o₀)).X (S'.k 0)) :=
    ⟨φ₀.φ, hholo, fun i => i.elim0, φ₀.1.nodes⟩
  obtain ⟨T, key⟩ : ∃ T : General.H1 (S.k 0) (F.surf κ o₀).Z →ₗ[ℂ] General.H1 (S'.k 0) (F'.surf κ (μ o₀)).Z,
      ∀ δ, S'.pks (fderiv ℝ t 0 δ) = T (S.pks δ) := ⟨H1.map Φ₀.holo hZm, fun δ =>
    ks_eq_map_of_isomorphisms hZ S.smooth S'.smooth hts ht0 Φ₀ hisoh hh0 hZm hfix hoff δ⟩
  have hlin : ∀ δ, fderiv ℝ t 0 (I • δ) = I • fderiv ℝ t 0 δ := fun δ => hinj
    ((key _).trans ((congrArg T (hS δ)).trans ((T.map_smul I _).trans ((congrArg (I • ·) (key δ).symm).trans (hS' _).symm))))
  -- the derivative of `m`
  have hmd : HasFDerivAt m (fderiv ℝ m o₀.1) (addPar o₀ 0) := by
    rw [addPar_zero]; exact (hm.differentiableAt (by simp)).hasFDerivAt
  let A : F.Npar o₀ × F.𝔡.E →L[ℝ] F.Param :=
    (((F.Npar o₀).subtypeL.restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have hAd : HasFDerivAt (addPar o₀) A 0 := by
    have : addPar o₀ = fun w => o₀.1 + A w := rfl
    rw [this]; exact A.hasFDerivAt.const_add _
  have htd : ∀ δ, fderiv ℝ t 0 δ = R (fderiv ℝ m o₀.1 (A δ)) := fun δ => by
    have a1 := ((R.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp (0 : F.Npar o₀ × F.𝔡.E)
      ((hmd.comp (0 : F.Npar o₀ × F.𝔡.E) hAd).sub_const (μ o₀).1))
    exact congrArg (fun T : _ →L[ℝ] _ => T δ) a1.fderiv
  have hRi : Injective R := fun x y hxy => Prod.ext
    (congrArg (fun w : F'.Npar (μ o₀) × F'.𝔡.E => w.1.1) hxy) (congrArg (fun w : F'.Npar (μ o₀) × F'.𝔡.E => w.2) hxy)
  let δ : F.Npar o₀ × F.𝔡.E := (⟨v.1, fun p hp => absurd hp (h0 p)⟩, v.2)
  have e1 := hlin δ
  rw [htd, htd, ← map_smul] at e1
  exact hRi e1

end Family
end GWMemoir.General
