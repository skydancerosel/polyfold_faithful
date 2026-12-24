import GWMemoir.General.StabilizationMapGlued

/-!
# Germs of stabilizations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 2.17 and Proposition 2.18.
If the surfaces of a family, without some of their marked points, have as stabilizations the surfaces which are glued from a
fixed stable surface, with smooth parameters `(b, k, σ)`, then by the universal property (Theorem 2.19) they have as
stabilizations the members of a uniformizing family, with a smooth map between the parameters.

## Main results

* `PartContinuousAt.comp_coreContinuousAt`, `PartContinuousAt.pullback`: continuity of families of inclusions.
* `StabilizesTo.map_nodalPts`: the inclusion maps nodal points to nodal points.
* **`hasStabilizationGerm_of_family`**: the germ of the stabilization from a smooth family of parameters.
* `hasStabilizationGerm_of_isStable`: the case that the surface without the marked points is stable.
* **`HasStabilizationGerm.comp`**: the composition of two germs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily MarkedSurface

/-! ## 1. Continuity of families of inclusions -/

section Continuity

variable {m n l : ℕ} {X : NodalSurface m} {Y : NodalSurface n} {Z : NodalSurface l} {𝒟 : SmallDiskStructure X}
  {𝒟' : SmallDiskStructure Y} {𝒟'' : SmallDiskStructure Z} {T : Type*} [TopologicalSpace T] {c : T → PlumbingPar X}
  {c' : T → PlumbingPar Y} {c'' : T → PlumbingPar Z} {t₀ : T}

/-- The composition of a family of inclusions with a core-continuous family. -/
theorem PartContinuousAt.comp_coreContinuousAt {E : ∀ t, 𝒟'.Glued (c' t) → 𝒟''.Glued (c'' t)}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} (hE : PartContinuousAt 𝒟' 𝒟'' c' c'' E t₀)
    (hf : CoreContinuousAt 𝒟 𝒟' c c' f t₀) : PartContinuousAt 𝒟 𝒟'' c c'' (fun t ζ => E t (f t ζ)) t₀ := by
  intro q hq hqn hnode
  obtain ⟨F, hF, hn, h3⟩ := hf q hq hqn
  have h30 := h3.self_of_nhds
  obtain ⟨F', hF', hn', h3'⟩ := hE _ h30.1 hn (by rw [h30.2]; exact hnode)
  have b1 : ContinuousAt (fun z : T × X.S => (z.1, F z)) (t₀, q) := continuousAt_fst.prodMk hF
  refine ⟨fun z => F' (z.1, F z), ContinuousAt.comp (f := fun z : T × X.S => (z.1, F z)) hF' b1, hn', ?_⟩
  filter_upwards [h3, b1.eventually h3'] with z c1 c2
  exact ⟨c2.1, c2.2.trans (congrArg _ c1.2)⟩

/-- The composition of two families of inclusions, if the second maps nodal points to nodal points. -/
theorem PartContinuousAt.comp {E : ∀ t, 𝒟'.Glued (c' t) → 𝒟''.Glued (c'' t)}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} (hE : PartContinuousAt 𝒟' 𝒟'' c' c'' E t₀)
    (hf : PartContinuousAt 𝒟 𝒟' c c' f t₀) (hN : ∀ ζ, IsNode 𝒟' (c' t₀) ζ → IsNode 𝒟'' (c'' t₀) (E t₀ ζ)) :
    PartContinuousAt 𝒟 𝒟'' c c'' (fun t ζ => E t (f t ζ)) t₀ := by
  intro q hq hqn hnode
  obtain ⟨F, hF, hn, h3⟩ := hf q hq hqn fun h => hnode (hN _ h)
  have h30 := h3.self_of_nhds
  obtain ⟨F', hF', hn', h3'⟩ := hE _ h30.1 hn (by rw [h30.2]; exact hnode)
  have b1 : ContinuousAt (fun z : T × X.S => (z.1, F z)) (t₀, q) := continuousAt_fst.prodMk hF
  refine ⟨fun z => F' (z.1, F z), ContinuousAt.comp (f := fun z : T × X.S => (z.1, F z)) hF' b1, hn', ?_⟩
  filter_upwards [h3, b1.eventually h3'] with z c1 c2
  exact ⟨c2.1, c2.2.trans (congrArg _ c1.2)⟩

/-- A core-continuous family composed with a family of inclusions, if it maps nodal points to nodal points. -/
theorem PartContinuousAt.coreContinuousAt_comp {E : ∀ t, 𝒟'.Glued (c' t) → 𝒟''.Glued (c'' t)}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} (hE : CoreContinuousAt 𝒟' 𝒟'' c' c'' E t₀)
    (hf : PartContinuousAt 𝒟 𝒟' c c' f t₀) (hN : ∀ ζ, IsNode 𝒟' (c' t₀) ζ → IsNode 𝒟'' (c'' t₀) (E t₀ ζ)) :
    PartContinuousAt 𝒟 𝒟'' c c'' (fun t ζ => E t (f t ζ)) t₀ :=
  PartContinuousAt.comp (fun q h1 h2 _ => hE q h1 h2) hf hN

/-- The pullback under a map between the parameters. -/
theorem PartContinuousAt.pullback {T' : Type*} [TopologicalSpace T'] {s : T' → T} {t₁ : T'}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} (hf : PartContinuousAt 𝒟 𝒟' c c' f (s t₁)) (hs : ContinuousAt s t₁) :
    PartContinuousAt 𝒟 𝒟' (fun t => c (s t)) (fun t => c' (s t)) (fun t => f (s t)) t₁ := by
  intro q h1 h2 h
  obtain ⟨F, hF, hn, h3⟩ := hf q h1 h2 h
  have h4 : ContinuousAt (fun z : T' × X.S => (s z.1, z.2)) (t₁, q) :=
    (hs.comp (x := (t₁, q)) continuousAt_fst).prodMk continuousAt_snd
  exact ⟨fun z => F (s z.1, z.2), ContinuousAt.comp (f := fun z : T' × X.S => (s z.1, z.2)) hF h4, hn, h4.eventually h3⟩

theorem PartContinuousAt.congr {f f' : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} (hf : PartContinuousAt 𝒟 𝒟' c c' f t₀)
    (he : ∀ᶠ t in 𝓝 t₀, ∀ ζ, f' t ζ = f t ζ) : PartContinuousAt 𝒟 𝒟' c c' f' t₀ := by
  intro q h1 h2 h
  obtain ⟨F, hF, hn, h3⟩ := hf q h1 h2 (by rwa [← he.self_of_nhds])
  refine ⟨F, hF, hn, ?_⟩
  filter_upwards [h3, continuousAt_fst.eventually he] with z a1 a2
  exact ⟨a1.1, a1.2.trans (a2 _).symm⟩

lemma isNode_iff {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) {d : PlumbingPar X} {ζ : 𝒟.Glued d} :
    IsNode 𝒟 d ζ ↔ ζ ∈ nodalPts (𝒟.glueC d k hk) := (mem_nodalPts_glueC hk).symm

end Continuity

variable {L : Type}

/-! ## 2. Nodal points -/

/-- **The inclusion maps nodal points to nodal points.** -/
theorem MarkedSurface.StabilizesTo.map_nodalPts {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    {ζ : γ.X.S} (hζ : ζ ∈ nodalPts γ.X) : E ζ ∈ nodalPts α.X := by
  induction h with
  | iso g => exact (mem_nodalPts_iso g.1).2 hζ
  | @step α β γ C E₁ E₂ h _ ih =>
    obtain ⟨e, he, hm⟩ := ih hζ
    have h1 : Sym2.map E₁ e ∈ Sym2.map E₁ '' β.X.nodes := ⟨e, he, rfl⟩
    have h2 : E₁ (E₂ ζ) ∈ Sym2.map E₁ e := Sym2.mem_map.2 ⟨_, hm, rfl⟩
    rw [h.nodes] at h1
    rcases h1 with h1 | ⟨x₁, -, x₂, -, -, y₁, -, y₂, -, h3, h4, h5⟩
    · exact ⟨_, h1.1, h2⟩
    · rw [h5] at h2
      rcases Sym2.mem_iff.1 h2 with h2 | h2
      · exact ⟨_, h3, by change E₁ (E₂ ζ) ∈ _; rw [h2]; exact Sym2.mem_mk_right _ _⟩
      · exact ⟨_, h4, by change E₁ (E₂ ζ) ∈ _; rw [h2]; exact Sym2.mem_mk_right _ _⟩

private lemma stabilizesTo_of_eraseSet {α γ : MarkedSurface L} {S₁ S₂ : Set L} {E : γ.X.S → α.X.S}
    (h : StabilizesTo ((α.eraseSet S₁).eraseSet S₂) γ E) : StabilizesTo (α.eraseSet (S₁ ∪ S₂)) γ E := by
  have key : ∀ {X : NodalSurface 0} {P P' : L → Set X.S} (_ : P = P') {E : γ.X.S → X.S},
      StabilizesTo ⟨X, P⟩ γ E → StabilizesTo ⟨X, P'⟩ γ E := by
    rintro X P _ rfl E h; exact h
  refine key (P := ((α.eraseSet S₁).eraseSet S₂).P) (P' := (α.eraseSet (S₁ ∪ S₂)).P) (funext fun l => ?_) h
  ext x
  exact ((mem_eraseSet (α := α.eraseSet S₁)).trans ((and_congr_right fun _ => mem_eraseSet (α := α)).trans
    ⟨fun h => ⟨fun hl => hl.elim h.2.1 h.1, h.2.2⟩, fun h => ⟨fun hl => h.1 (Or.inr hl), fun hl => h.1 (Or.inl hl), h.2⟩⟩)).trans
      (mem_eraseSet (α := α)).symm

/-! ## 3. The germ from a family of parameters -/

section Family

variable {κ : GluingProfile} {α β : MarkedSurface L} {F : LocalFamily α}

/-- The surface of the parameter `(0, j, M)` is `β`. -/
theorem exists_domSurfZero (hβ : β.Admissible) (𝒟 : SmallDiskStructure β.X) :
    Nonempty (MarkedSurface.Iso (domSurf κ (markLabel β) ((0, ⟨β.X.j, fun _ _ _ => rfl⟩, Subtype.val) : DomainPar 𝒟 β.marks)) β) := by
  have h0 : ∀ x, (κ.par (0 : GluingPar β.X)).at' x = 0 := fun x => by rw [κ.par_zero]; rfl
  have hd : ∀ p, p ∈ 𝒟.dom (κ.par (0 : GluingPar β.X)) := fun p x h => absurd (h0 x) h
  obtain ⟨Φ, hΦ⟩ := exists_gluedIso (𝒟 := 𝒟) (c := κ.par (0 : GluingPar β.X)) (k := β.X.j) (Y := β.X) (P := fun p => p)
    (fun _ _ _ => rfl) (fun p _ => (isHolEmb_iso (NodalSurface.Iso.refl β.X)).hol p) (fun p => ⟨p, hd p, rfl⟩)
    (fun p _ q _ => ⟨Or.inl, fun h => h.resolve_right fun ⟨x, hx⟩ => hx.1 (h0 x)⟩) (fun i => i.elim0) (fun e => by
      constructor
      · intro he
        induction e with
        | h a b =>
          exact ⟨⟨a, _, he, Sym2.mem_mk_left _ _⟩, h0 _, (eq_nodeOf (x := ⟨a, _, he, Sym2.mem_mk_left _ _⟩) he
            (Sym2.mem_mk_left _ _)).trans (nodeOf_eq _)⟩
      · rintro ⟨x, -, rfl⟩; exact pair_mem x)
  refine ⟨⟨Φ, fun l => ?_⟩⟩
  change Φ.φ '' (𝒟.proj _ '' (Subtype.val '' {i | markLabel β i = l})) = _
  rw [image_markLabel hβ, image_image]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change Φ.φ (𝒟.proj _ q) ∈ _
    rw [hΦ q (hd q)]; exact hq
  · intro hp; exact ⟨p, hp, hΦ p (hd p)⟩

/-- **The germ of the stabilization from a family of parameters.**  Let `β` be a surface with a uniformizing family `F'` with
the universal property.  If near the centre of `F` the surfaces of `F` without the marked points with labels in `S` have as
stabilizations the surfaces `β_{T(o)}`, where the parameters `T(o) = (b, k, σ)` depend smoothly on `o` and `T(0) = (0, j, M)`,
with inclusions which depend continuously on `o`, then they have as stabilizations the members of `F'`. -/
theorem hasStabilizationGerm_of_family {S : Set L} (hβ : β.Admissible) {𝒟 : SmallDiskStructure β.X} {F' : LocalFamily β}
    (hF' : ShortUniversalProperty κ F') {T : F.O → DomainPar 𝒟 β.marks}
    (hT0 : T 0 = (0, ⟨β.X.j, fun _ _ _ => rfl⟩, Subtype.val))
    (hT : ∀ᶠ o in 𝓝 (0 : F.O), SmoothVia (Subtype.val : F.O → F.Param) T o)
    (E : ∀ o, 𝒟.Glued (κ.par (T o).1) → F.𝒟.Glued (F.c κ o))
    (hE : ∀ᶠ o in 𝓝 (0 : F.O), StabilizesTo ((F.surf κ o).eraseSet S) (domSurf κ (markLabel β) (T o)) (E o) ∧
      PartContinuousAt 𝒟 F.𝒟 (fun o => κ.par (T o).1) (F.c κ) E o) : HasStabilizationGerm κ F F' S := by
  have : Finite β.marks := hβ.finite
  have h0 : ∀ x, (κ.par (0 : GluingPar β.X)).at' x = 0 := fun x => by rw [κ.par_zero]; rfl
  have hd : ∀ p, p ∈ 𝒟.dom (κ.par (0 : GluingPar β.X)) := fun p x h => absurd (h0 x) h
  have hg : GoodPoints κ (T 0) := by
    rw [hT0]
    exact ⟨fun i => hd _, fun i => disjoint_left.1 hβ.off_nodes i.2, fun i i' h => Subtype.ext
      (((SmallDiskStructure.proj_eq_iff (hd _) (hd _)).1 h).resolve_right fun ⟨x, hx⟩ => hx.1 (h0 x))⟩
  have hsh : IsShort twoScale (κ.par (T 0).1) := by
    rw [hT0]
    intro x
    have : (κ.par (0 : GluingPar β.X)).at' x = 0 := h0 x
    change twoScale.1 ^ 2 * ‖(κ.par (0 : GluingPar β.X)).at' x‖ < 1
    rw [this, norm_zero, mul_zero]; exact zero_lt_one
  have hψ : Nonempty (MarkedSurface.Iso (domSurf κ (markLabel β) (T 0)) (F'.surf κ 0)) := by
    rw [hT0]
    exact ⟨(exists_domSurfZero hβ 𝒟).some.trans (F'.isoZero κ)⟩
  obtain ⟨μ, f, h1, -, h3⟩ := hF' β.X 𝒟 β.marks (markLabel β) (T 0) hg hsh 0 hψ.some
  have hne : ∀ o, Nonempty (𝒟.Glued (κ.par (T o).1)) := fun o => glued_nonempty 𝒟 _
  let g : ∀ o, F'.𝒟.Glued (F'.c κ (μ (T o))) → 𝒟.Glued (κ.par (T o).1) := fun o =>
    @invFun _ _ (hne o) (f (T o))
  have hgφ : ∀ o (φ : MarkedSurface.Iso (domSurf κ (markLabel β) (T o)) (F'.surf κ (μ (T o)))), (∀ ζ, φ.φ ζ = f (T o) ζ) →
      ∀ ζ, g o ζ = φ.symm.φ ζ := fun o φ hφ ζ => by
    have hinj : Injective (f (T o)) := fun a b hab => φ.φ.injective ((hφ a).trans (hab.trans (hφ b).symm))
    have e : f (T o) (φ.symm.φ ζ) = ζ := (hφ _).symm.trans (φ.apply_symm_apply ζ)
    have := @leftInverse_invFun _ _ (hne o) _ hinj (φ.symm.φ ζ)
    rw [e] at this; exact this
  have hc0 : ContinuousAt T 0 := hT.self_of_nhds.continuousAt continuousAt_subtype_val
  refine ⟨fun o => μ (T o), fun o ζ => E o (g o ζ), h1, ?_⟩
  filter_upwards [hT, hE, (hc0.eventually h3).eventually_nhds] with o hTo ⟨hE1, hE2⟩ hev
  have ho : IsSmoothGermAt κ (markLabel β) F' μ f (T o) := hev.self_of_nhds
  have hco : ContinuousAt T o := hTo.continuousAt continuousAt_subtype_val
  obtain ⟨a1, a2⟩ := ho.coreSmoothAt hTo continuousAt_subtype_val
  obtain ⟨φ, hφ⟩ := ho.iso
  have hμ : ContinuousAt (fun o => μ (T o)) o := ContinuousAt.comp (g := μ) ho.continuousAt hco
  refine ⟨hμ, a1, ?_, ?_⟩
  · have e : (fun ζ => E o (g o ζ)) = E o ∘ φ.symm.φ := funext fun ζ => congrArg (E o) (hgφ o φ hφ ζ)
    rw [e]; exact hE1.iso_right φ.symm
  · have hsp : SmoothPar (Subtype.val : F.O → F.Param) (fun o => F'.c κ (μ (T o))) o := by
      obtain ⟨m, h4, h5⟩ := a1
      refine ⟨fun w e => κ.const ((m w).1 e), contDiffAt_pi.2 fun e => κ.contDiff_const.contDiffAt.comp _
        ((contDiff_apply ℝ ℂ e).contDiffAt.comp _ (contDiffAt_fst.comp _ h4)), ?_⟩
      filter_upwards [h5] with o' ho'
      exact funext fun e => (κ.par_val _ e).trans (by rw [← ho']; rfl)
    have hcc : ContinuousAt (fun o => κ.par (T o).1) o :=
      ContinuousAt.comp (g := κ.par) κ.continuous_par.continuousAt (continuousAt_fst.comp hco)
    have hgs : CoreSmoothAt F'.𝒟 𝒟 (Subtype.val : F.O → F.Param) (fun o => F'.c κ (μ (T o))) (fun o => κ.par (T o).1) g o := by
      refine CoreSmoothAt.inv a2 continuousAt_subtype_val hcc hsp φ.φ (fun ζ => (hφ ζ).symm) (fun p hp hn => ?_) ?_
      · have h6 : (𝒟.proj _ p : 𝒟.Glued (κ.par (T o).1)) ∈ nodalPts (domSurf κ (markLabel β) (T o)).X :=
          (mem_nodalPts_glueC (T o).2.1.2).2 ⟨⟨p, hn⟩, (nodal_mem_dom_iff ⟨p, hn⟩).1 hp, rfl⟩
        obtain ⟨y, h7, h8⟩ := (mem_nodalPts_glueC (F'.agreesOn (μ (T o)))).1 ((mem_nodalPts_iso φ.1).2 h6)
        exact ⟨y.1, (nodal_mem_dom_iff y).2 h7, y.2, h8.trans (hφ _)⟩
      · filter_upwards [hev] with o' ho' ζ
        obtain ⟨φ', hφ'⟩ := ho'.iso
        exact (hgφ o' φ' hφ' _).trans ((congrArg φ'.symm.φ (hφ' ζ).symm).trans (φ'.symm_apply_apply ζ))
    exact hE2.comp_coreContinuousAt (hgs.coreContinuousAt continuousAt_subtype_val)

/-- **The stable case**: `α` without the marked points with labels in `S` is stable. -/
theorem hasStabilizationGerm_of_isStable (hα : α.Admissible) {S : Set L} {F' : LocalFamily (α.eraseSet S)}
    (hF' : ShortUniversalProperty κ F') : HasStabilizationGerm κ F F' S := by
  have hβ := hα.eraseSet S
  let r : (α.eraseSet S).marks → α.marks := fun i => ⟨i.1, marks_eraseSet_subset i.2⟩
  let T : F.O → DomainPar (X' := (α.eraseSet S).X) F.𝒟 (α.eraseSet S).marks :=
    fun o => (F.a o, ⟨F.𝔡.j o.1.2, F.agreesOn o⟩, Subtype.val)
  have hT : ∀ o, SmoothVia (Subtype.val : F.O → F.Param) T o := fun o => by
    obtain ⟨τ, h1, h2⟩ := F.smoothVia o
    exact ⟨fun w => ((τ w).1, (τ w).2.1, fun i => (τ w).2.2 (r i)), ⟨h1.par, h1.cpx, fun i => h1.points (r i)⟩,
      h2.mono fun t ht => congrArg (fun s : DomainPar F.𝒟 α.marks =>
        ((s.1, s.2.1, fun i => s.2.2 (r i)) : DomainPar (X' := (α.eraseSet S).X) F.𝒟 (α.eraseSet S).marks)) ht⟩
  refine hasStabilizationGerm_of_family (T := T) hβ hF' ?_ (Eventually.of_forall hT) (fun o ζ => ζ)
    (Eventually.of_forall fun o => ⟨?_, fun q h1 h2 _ => ⟨Prod.snd, continuousAt_snd, h2, ?_⟩⟩)
  · refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    exact F.𝔡.j_zero
  · refine StabilizesTo.iso (⟨NodalSurface.Iso.refl _, fun l => ?_⟩ :
      MarkedSurface.Iso (domSurf κ (markLabel (α.eraseSet S)) (T o)) ((F.surf κ o).eraseSet S))
    change (fun ζ => ζ) '' (F.𝒟.proj (F.c κ o) '' (Subtype.val '' {i | markLabel (α.eraseSet S) i = l})) = _
    refine (image_id' _).trans ((congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c κ o) '' A) (image_markLabel hβ l)).trans ?_)
    by_cases hl : l ∈ S
    · exact ((congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c κ o) '' A) (eraseSet_P_of_mem hl)).trans (image_empty _)).trans
        (eraseSet_P_of_mem (α := F.surf κ o) hl).symm
    · exact (congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c κ o) '' A) (eraseSet_P_of_notMem hl)).trans
        (eraseSet_P_of_notMem (α := F.surf κ o) hl).symm
  · have h3 : ContinuousAt (fun z : F.O × α.X.S => (F.c κ z.1, z.2)) (o, q) :=
      ((F.continuous_c κ).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [h3.eventually (SmallDiskStructure.eventually_mem_dom h1 h2)] with z hz
    exact ⟨hz, rfl⟩

/-- **The composition of the germs of two stabilizations.** -/
theorem HasStabilizationGerm.comp {γ : MarkedSurface L} {F₁ : LocalFamily β} {F₂ : LocalFamily γ} {S₁ S₂ : Set L}
    (hα : α.Admissible) (h₁ : HasStabilizationGerm κ F F₁ S₁) (h₂ : HasStabilizationGerm κ F₁ F₂ S₂) :
    HasStabilizationGerm κ F F₂ (S₁ ∪ S₂) := by
  obtain ⟨μ₁, E₁, a1, a2⟩ := h₁
  obtain ⟨μ₂, E₂, b1, b2⟩ := h₂
  have hc : ContinuousAt μ₁ 0 := a2.self_of_nhds.1
  rw [← a1] at b2
  refine ⟨fun o => μ₂ (μ₁ o), fun o ζ => E₁ o (E₂ (μ₁ o) ζ), (congrArg μ₂ a1).trans b1, ?_⟩
  filter_upwards [a2, hc.eventually b2] with o ⟨c1, ⟨m₁, c2, c3⟩, c4, c5⟩ ⟨d1, ⟨m₂, d2, d3⟩, d4, d5⟩
  refine ⟨ContinuousAt.comp (g := μ₂) d1 c1, ⟨m₂ ∘ m₁, ?_, ?_⟩, ?_, ?_⟩
  · refine ContDiffAt.comp _ ?_ c2
    rw [← c3.self_of_nhds]; exact d2
  · filter_upwards [c3, c1.eventually d3] with o' h1 h2
    rw [h2, h1]; rfl
  · have e1 := c4.eraseSet ((F.admissible hα κ o).eraseSet S₁).finite S₂
    exact stabilizesTo_of_eraseSet (e1.trans d4)
  · refine PartContinuousAt.comp (𝒟 := F₂.𝒟) (𝒟' := F₁.𝒟) (𝒟'' := F.𝒟) (c := fun o => F₂.c κ (μ₂ (μ₁ o)))
      (c' := fun o => F₁.c κ (μ₁ o)) (c'' := F.c κ) (E := E₁) (f := fun o => E₂ (μ₁ o)) c5
      (PartContinuousAt.pullback (𝒟 := F₂.𝒟) (𝒟' := F₁.𝒟) (c := fun o => F₂.c κ (μ₂ o)) (c' := F₁.c κ) (f := E₂) d5 c1) ?_
    intro ζ hζ
    exact (isNode_iff (F.agreesOn o)).2 (c4.map_nodalPts ((isNode_iff (F₁.agreesOn (μ₁ o))).1 hζ))

end Family

end GWMemoir.General
