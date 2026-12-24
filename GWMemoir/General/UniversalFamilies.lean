import GWMemoir.General.DeligneMumford
import GWMemoir.General.FiniteAutHolomorphic

/-!
# Consequences of the universal property of good uniformizing families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorems 2.14, 2.16 and
2.19 (pp. 21–28).

Everything here is derived from Definition 2.12 and the existence statement in Theorem 2.19.

## Main results

* `aut_eq_one`: an automorphism of `α` which is the identity outside the discs is the identity.
* **`IsUniformizing.germ_unique`**: the uniqueness in Theorem 2.19: two core-continuous germs
  `(μ, f)`, `(μ', f')` of isomorphisms with `μ(t₀) = μ'(t₀)`, `f_{t₀} = f'_{t₀}` agree near `t₀`.
* `SmoothVia θ s t₀`: a family `s(t)` of parameters `(b, k, σ)` which is a smooth function of
  `θ(t)`;
  **`IsSmoothGermAt.coreSmoothAt`**: along it the germ is core-smooth in the coordinates `θ`.  With
  `θ(q) = (a, v, Θ(q))` this is the form of core-smoothness for the germs in Theorem 3.13.
* **`exists_transition`**: for uniformizing families `F`, `F'` and an isomorphism
  `ψ : α_{o₀} → α'_{o₀'}` there is a smooth germ `μ : O → O'` with a core-smooth family of
  isomorphisms `α_o → α'_{μ(o)}` extending `ψ`, and every isomorphism `α_o → α'_{o'}`, `(o, o')`
  near
  `(o₀, o₀')`, is a member of one of the finitely many families `g_a ∘ f_o`, `g ∗ o₀' = o₀'`.  These
  are the local bisections of the étale groupoid of Theorems 2.14 and 2.16, and the last statement
  is
  the properness of `s × t` near an isomorphism.
* **`transition_symm`**: the germs for `ψ` and `ψ⁻¹` are inverse to each other, so `μ` is a local
  diffeomorphism.
* `no_iso_near`: if `α_{o₀}` and `α'_{o₀'}` are not isomorphic, there are no isomorphisms near
  `(o₀, o₀')`, as `N` is a Hausdorff space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily

variable {L : Type}

/-! ## 1. Automorphisms which are the identity outside the discs -/

/-- The boundary point `h̄_x(1)` of the disc `D_x` is a limit of points outside the discs. -/
lemma pt_one_mem_closure {m : ℕ} {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (x : nodalPts X) :
    𝒟.pt x 1 ∈ closure 𝒟.unionᶜ := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  by_contra hcl
  have hc : ContinuousAt (𝒟.pt x) 1 := (contMDiffAt_pt (𝒟 := 𝒟) (x := x) h1).continuousAt
  have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), 𝒟.pt x z ∉ closure 𝒟.unionᶜ :=
    hc.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl)
  have h3 : ∀ᶠ z in 𝓝 (1 : ℂ), ∀ y : nodalPts X, y ≠ x → 𝒟.pt x z ∉ 𝒟.cdisk y 1 :=
    eventually_all.2 fun y => eventually_imp_distrib_left.2 fun hy =>
      hc.preimage_mem_nhds ((isClosed_cdisk y le_rfl).isOpen_compl.mem_nhds fun h =>
        hy (eq_of_mem h (pt_mem_cdisk h1 h1)))
  have h4 : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ (𝒟.chart x).target :=
    (𝒟.chart x).open_target.mem_nhds (SmallDiskStructure.mem_target (𝒟 := 𝒟) (x := x) h1)
  have h5 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖z‖ ≤ 1 := by
    filter_upwards [h2, h3, h4] with z a1 a2 a3
    have a4 : 𝒟.pt x z ∈ 𝒟.union := by
      by_contra h; exact a1 (subset_closure h)
    obtain ⟨y, hy⟩ := mem_union.1 a4
    by_cases hyx : y = x
    · subst hyx
      have := hy.2
      rwa [show 𝒟.chart y (𝒟.pt y z) = z from (𝒟.chart y).right_inv a3] at this
    · exact absurd hy (a2 y hyx)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h5
  have h6 : ‖(1 + (ε / 2 : ℝ) : ℂ)‖ ≤ 1 := hb (by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith)
  have h7 : (1 + (ε / 2 : ℝ) : ℂ) = ((1 + ε / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h7, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h6
  linarith

/-- **An automorphism which is the identity outside the discs is the identity.** -/
theorem aut_eq_one {m : ℕ} {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (g : X.Iso X)
    (hg : MapsDisks g 𝒟 𝒟) (h : ∀ p, p ∉ 𝒟.union → g.φ p = p) : ∀ p, g.φ p = p := by
  have hcl : ∀ p ∈ closure 𝒟.unionᶜ, g.φ p = p := fun p hp =>
    closure_minimal (fun q hq => h q hq) (isClosed_eq g.φ.continuous continuous_id) hp
  -- on the discs
  have hd : ∀ x : nodalPts X, ∀ p ∈ 𝒟.cdisk x 1, g.φ p = p := by
    intro x
    have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
    have hp := hcl _ (pt_one_mem_closure 𝒟 x)
    have hx : nodalMap g x = x := by
      have a1 := hg.apply_pt_mem x h1
      rw [hp] at a1
      exact eq_of_mem a1 (pt_mem_cdisk h1 h1)
    have hrot : rot g 𝒟 𝒟 x = 1 := by
      rw [rot, discMap, hp, hx]; exact chart_pt h1
    intro p hpx
    have a2 := hg.apply_pt x (z := 𝒟.chart x p) hpx.2
    rw [pt_chart hpx.1, hrot, one_mul, hx, pt_chart hpx.1] at a2
    exact a2
  intro p
  by_cases hC : ∃ x : nodalPts X, x.1 ∈ connectedComponent p
  · obtain ⟨x, hx⟩ := hC
    refine holSelfMap_eqOn (isHolSelfMap_iso g) isHolSelfMap_id hx ?_ p mem_connectedComponent
    filter_upwards [(isOpen_disk (𝒟 := 𝒟) x 1).mem_nhds (self_mem_disk x one_pos)] with q hq
    exact hd x q (disk_subset_cdisk _ _ hq)
  · refine h p fun hp => hC ?_
    obtain ⟨x, hx⟩ := mem_union.1 hp
    exact ⟨x, (isPreconnected_cdisk x).subset_connectedComponent hx (self_mem_cdisk x zero_le_one)⟩

/-! ## 2. The uniqueness of the germs -/

private lemma eventually_ne_of_continuousAt {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {f g : A → B} {a : A} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : f a ≠ g a) : ∀ᶠ z in 𝓝 a, f z ≠ g z :=
  (hf.prodMk hg).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
    (show (f a, g a) ∈ (diagonal B)ᶜ from h))

section Unique

variable {κ : GluingProfile} {α : MarkedSurface L} {F : LocalFamily α}
  {T : Type*} [TopologicalSpace T] {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'}
  {c' : T → PlumbingPar X'} {t₀ : T}

/-- **The uniqueness in Theorem 2.19.**  Two core-continuous germs `f_t : S'_{c'(t)} → α_{μ(t)}`,
`f'_t : S'_{c'(t)} → α_{μ'(t)}` of isomorphisms (so that `f'_t ∘ f_t⁻¹` is an isomorphism) with
`f_{t₀} = f'_{t₀}` agree near `t₀`.  It suffices to know `f_{t₀} = f'_{t₀}` on the core. -/
theorem IsUniformizing.germ_unique (h : IsUniformizing κ F) {μ μ' : T → F.O}
    {f : ∀ t, 𝒟'.Glued (c' t) → F.𝒟.Glued (F.c κ (μ t))}
    {f' : ∀ t, 𝒟'.Glued (c' t) → F.𝒟.Glued (F.c κ (μ' t))}
    (hμ : ContinuousAt μ t₀) (hμ' : ContinuousAt μ' t₀)
    (hf : CoreContinuousAt 𝒟' F.𝒟 c' (fun t => F.c κ (μ t)) f t₀)
    (hf' : CoreContinuousAt 𝒟' F.𝒟 c' (fun t => F.c κ (μ' t)) f' t₀)
    (hχ : ∀ᶠ t in 𝓝 t₀, ∃ χ : MarkedSurface.Iso (F.surf κ (μ t)) (F.surf κ (μ' t)),
      ∀ ζ, χ.φ (f t ζ) = f' t ζ)
    (hs : ∀ p, p ∉ F.𝒟.union → ∃ p' ∈ 𝒟'.dom (c' t₀), p' ∉ nodalPts X' ∧
      f t₀ (𝒟'.proj (c' t₀) p') = F.𝒟.proj (F.c κ (μ t₀)) p ∧
      f' t₀ (𝒟'.proj (c' t₀) p') = F.𝒟.proj (F.c κ (μ' t₀)) p) :
    ∀ᶠ t in 𝓝 t₀, μ' t = μ t ∧ ∀ ζ, ∀ q ∈ F.𝒟.dom (F.c κ (μ t)),
      f t ζ = F.𝒟.proj (F.c κ (μ t)) q → f' t ζ = F.𝒟.proj (F.c κ (μ' t)) q := by
  have hfin : Finite α.Aut := h.stable_center
  -- `f'_t ∘ f_t⁻¹ = g_a` for some `g`
  let R : α.Aut → T → Prop := fun g t => μ' t = g • μ t ∧ ∀ ζ, ∀ q ∈ F.𝒟.dom (F.c κ (μ t)),
    f t ζ = F.𝒟.proj (F.c κ (μ t)) q → f' t ζ = F.𝒟.proj (F.c κ (μ' t)) (g.1.φ q)
  have hR : ∀ᶠ t in 𝓝 t₀, ∃ g, R g t := by
    filter_upwards [hχ] with t ⟨χ, h1⟩
    obtain ⟨g, h2, h3⟩ := h.iso _ _ χ
    refine ⟨g, h2, fun ζ q hq e => ?_⟩
    rw [← h1, e]; exact h3 q hq
  suffices hone : ∀ g, (∃ᶠ t in 𝓝 t₀, R g t) → g = 1 by
    have h4 : ∀ᶠ t in 𝓝 t₀, ∀ g, R g t → g = 1 := by
      refine eventually_all.2 fun g => ?_
      by_cases hg : g = 1
      · exact Eventually.of_forall fun _ _ => hg
      · have := mt (hone g) hg
        rw [not_frequently] at this
        exact this.mono fun t ht h' => absurd h' ht
    filter_upwards [hR, h4] with t ⟨g, hg⟩ h5
    obtain rfl := h5 g hg
    exact ⟨hg.1.trans (one_smul _ _), hg.2⟩
  intro g hfr
  refine Subtype.ext (NodalSurface.Iso.ext (aut_eq_one F.𝒟 g.1 (F.mapsDisks g) fun p hp => ?_))
  have hgp : g.1.φ p ∉ F.𝒟.union := fun h' => hp (by
    rw [← F.mapsDisks g] at h'
    exact (g.1.φ.injective.mem_set_image).1 h')
  obtain ⟨p', hp', hn', e1, e2⟩ := hs p hp
  have hdom : ∀ c : PlumbingPar α.X, ∀ q, q ∉ F.𝒟.union → q ∈ F.𝒟.dom c := fun c q hq =>
    mem_dom_of_not_mem fun x hx => hq (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  obtain ⟨Φ, hΦ, hΦ0, hΦe⟩ := hf.exists_lift ((F.continuous_c κ).continuousAt.comp hμ) hp' hn'
    (hdom _ p hp) e1.symm
  obtain ⟨Φ', hΦ', hΦ0', hΦe'⟩ := hf'.exists_lift ((F.continuous_c κ).continuousAt.comp hμ') hp' hn'
    (hdom _ p hp) e2.symm
  have hι : ContinuousAt (fun t => (t, p')) t₀ := continuousAt_id.prodMk continuousAt_const
  have c1 : ContinuousAt (fun t => Φ (t, p')) t₀ := ContinuousAt.comp (f := fun t => (t, p')) hΦ hι
  have c2 : ContinuousAt (fun t => Φ' (t, p')) t₀ :=
    ContinuousAt.comp (f := fun t => (t, p')) hΦ' hι
  have c3 : ContinuousAt (fun t => g.1.φ (Φ (t, p'))) t₀ :=
    ContinuousAt.comp (g := g.1.φ) g.1.φ.continuous.continuousAt c1
  have hO : IsOpen (F.𝒟.unionᶜ) := isClosed_union.isOpen_compl
  have n1 : ∀ᶠ t in 𝓝 t₀, g.1.φ (Φ (t, p')) ∈ F.𝒟.unionᶜ :=
    c3.preimage_mem_nhds (hO.mem_nhds (by change g.1.φ (Φ (t₀, p')) ∉ _; rw [hΦ0]; exact hgp))
  have key : ∃ᶠ t in 𝓝 t₀, g.1.φ (Φ (t, p')) = Φ' (t, p') := by
    refine (hfr.and_eventually (n1.and ((hι.eventually hΦe).and (hι.eventually hΦe')))).mono ?_
    rintro t ⟨⟨-, r2⟩, a1, a2, a3⟩
    have b1 := r2 _ _ a2.1 a2.2.symm
    rcases (proj_eq_iff (hdom _ _ a1) a3.1).1 (b1.symm.trans a3.2.symm) with b2 | ⟨x, b2⟩
    · exact b2
    · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ b2.2.1⟩) a1
  have hlim := tendsto_nhds_unique_of_frequently_eq c3 c2 key
  change g.1.φ (Φ (t₀, p')) = Φ' (t₀, p') at hlim
  rwa [hΦ0, hΦ0'] at hlim

end Unique

/-! ## 3. Core-smoothness along a smooth family of parameters -/

section SmoothVia

variable {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type}
  {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The parameters `s(t) = (b, k, σ)(t)` are a smooth function of `θ(t)`** near `t₀`. -/
def SmoothVia (θ : T → W) (s : T → DomainPar 𝒟' I) (t₀ : T) : Prop :=
  ∃ τ : W → DomainPar 𝒟' I, SmoothInto τ (θ t₀) ∧ ∀ᶠ t in 𝓝 t₀, s t = τ (θ t)

lemma SmoothVia.continuousAt {θ : T → W} {s : T → DomainPar 𝒟' I} {t₀ : T} (h : SmoothVia θ s t₀)
    (hθ : ContinuousAt θ t₀) : ContinuousAt s t₀ := by
  obtain ⟨τ, h1, h2⟩ := h
  exact (ContinuousAt.comp (g := τ) h1.continuousAt hθ).congr (h2.mono fun t ht => ht.symm)

/-- **Along a smooth family of parameters the germ of Theorem 2.19 is smooth and core-smooth**, in
the coordinates `θ`. -/
theorem IsSmoothGermAt.coreSmoothAt [FiniteDimensional ℝ W] {κ : GluingProfile} {ℓ : I → L}
    {α : MarkedSurface L} {F : LocalFamily α} {μ : DomainPar 𝒟' I → F.O}
    {f : ∀ t : DomainPar 𝒟' I, 𝒟'.Glued (κ.par t.1) → F.𝒟.Glued (F.c κ (μ t))}
    {θ : T → W} {s : T → DomainPar 𝒟' I} {t₀ : T} (h : IsSmoothGermAt κ ℓ F μ f (s t₀))
    (hs : SmoothVia θ s t₀) (hθ : ContinuousAt θ t₀) :
    (∃ m : W → F.Param, ContDiffAt ℝ ∞ m (θ t₀) ∧ ∀ᶠ t in 𝓝 t₀, (μ (s t)).1 = m (θ t)) ∧
      CoreSmoothAt 𝒟' F.𝒟 θ (fun t => κ.par (s t).1) (fun t => F.c κ (μ (s t)))
        (fun t => f (s t)) t₀ := by
  obtain ⟨τ, h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := h.smooth W τ (θ t₀) h2.self_of_nhds.symm h1
  refine ⟨⟨_, h3, h2.mono fun t ht => by rw [ht]⟩, fun p hp hn => ?_⟩
  have hp' : p ∈ 𝒟'.dom (κ.par (τ (θ t₀)).1) := by rw [← h2.self_of_nhds]; exact hp
  obtain ⟨Φ, a1, a2, a3⟩ := h4 p hp' hn
  refine ⟨Φ, a1, a2, ?_⟩
  filter_upwards [(continuousAt_family hθ p).eventually a3, continuousAt_fst.eventually h2]
    with z b1 b2
  let Q : DomainPar 𝒟' I → Prop := fun t => Φ (θ z.1, z.2) ∈ F.𝒟.dom (F.c κ (μ t)) ∧
    F.𝒟.proj (F.c κ (μ t)) (Φ (θ z.1, z.2)) = f t (𝒟'.proj (κ.par t.1) z.2)
  have b3 : Q (τ (θ z.1)) := b1
  rw [← b2] at b3
  exact b3

end SmoothVia

/-! ## 4. Transition germs between uniformizing families -/

section Transition

variable {κ : GluingProfile} {α β : MarkedSurface L}

/-- A label of a marked point. -/
def markLabel (α : MarkedSurface L) (i : α.marks) : L := (mem_iUnion.1 i.2).choose

lemma mem_markLabel (α : MarkedSurface L) (i : α.marks) : i.1 ∈ α.P (markLabel α i) :=
  (mem_iUnion.1 i.2).choose_spec

lemma image_markLabel (hα : α.Admissible) (l : L) :
    Subtype.val '' {i : α.marks | markLabel α i = l} = α.P l := by
  ext p
  constructor
  · rintro ⟨i, rfl, rfl⟩; exact mem_markLabel α i
  · intro hp
    refine ⟨⟨p, mem_iUnion_of_mem l hp⟩, ?_, rfl⟩
    by_contra hne
    exact disjoint_left.1 (hα.disjoint _ _ hne) (mem_markLabel α ⟨p, _⟩) hp

/-- A uniformizing family as a family of parameters `(a, j(v), M)`. -/
def LocalFamily.toDomainPar (F : LocalFamily α) (o : F.O) : DomainPar F.𝒟 α.marks :=
  (F.a o, ⟨F.𝔡.j o.1.2, F.agreesOn o⟩, Subtype.val)

/-- The surface of the parameter `(a, j(v), M)` is `α_{(a, v)}`. -/
def LocalFamily.toDomIso (hα : α.Admissible) (F : LocalFamily α) (o : F.O) :
    MarkedSurface.Iso (domSurf κ (markLabel α) (F.toDomainPar o)) (F.surf κ o) :=
  ⟨NodalSurface.Iso.refl _, fun l => by
    change (fun ζ => ζ) '' (F.𝒟.proj (F.c κ o) '' (Subtype.val '' {i | markLabel α i = l})) =
      F.𝒟.proj (F.c κ o) '' α.P l
    rw [image_markLabel hα, image_id']⟩

lemma LocalFamily.toDomIso_apply (hα : α.Admissible) (F : LocalFamily α) (o : F.O)
    (ζ : F.𝒟.Glued (F.c κ o)) : (F.toDomIso (κ := κ) hα o).φ ζ = ζ := rfl

lemma LocalFamily.goodPoints (hα : α.Admissible) (F : LocalFamily α) (o : F.O) :
    GoodPoints κ (F.toDomainPar o) where
  mem_dom i := F.marks_dom κ o i.2
  not_nodal i := disjoint_left.1 hα.off_nodes i.2
  injective := fun i i' h => Subtype.ext (MarkedSurface.injOn_marks F.off_marks i.2 i'.2 h)

/-- The parameters `(a, j(v), M)` depend smoothly on `(a, v)`. -/
lemma LocalFamily.smoothVia (F : LocalFamily α) (o₀ : F.O) :
    SmoothVia (Subtype.val : F.O → F.Param) F.toDomainPar o₀ := by
  classical
  let τ : F.Param → DomainPar F.𝒟 α.marks := fun w =>
    if h : w ∈ F.O then F.toDomainPar ⟨w, h⟩ else F.toDomainPar o₀
  have hτ : ∀ w (h : w ∈ F.O), τ w = F.toDomainPar ⟨w, h⟩ := fun w h => dif_pos h
  have hev : ∀ᶠ w in 𝓝 o₀.1, w ∈ F.O := F.isOpen_O.mem_nhds o₀.2
  refine ⟨τ, ⟨?_, ?_, fun i => ?_⟩, Eventually.of_forall fun o => (hτ o.1 o.2).symm⟩
  · refine (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := o₀.1)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    rw [hτ w hw]; rfl
  · have h1 : SmoothFamilyAt (fun w : F.Param => (F.𝔡.j w.2).J) o₀.1 :=
      SmoothFamilyAt.comp (τ := Prod.snd) (F.smoothJ o₀) contDiffAt_snd
    intro x₀
    refine (h1 x₀).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually hev] with z hz
    have e : (τ z.1).2.1.1 = F.𝔡.j z.1.2 := by rw [hτ z.1 hz]; rfl
    simp only [e]
  · have : (fun w => (τ w).2.2 i) = fun _ => i.1 := by
      funext w
      by_cases hw : w ∈ F.O
      · rw [hτ w hw]; rfl
      · have : τ w = F.toDomainPar o₀ := dif_neg hw
        rw [this]; rfl
    rw [this]; exact contMDiffAt_const

/-- **A transition germ** at `o₀`: a smooth germ `μ : O → O'` with isomorphisms
`f_o : α_o → α'_{μ(o)}`, smooth in `o`. -/
structure IsTransition (κ : GluingProfile) (F : LocalFamily α) (F' : LocalFamily β) (μ : F.O → F'.O)
    (f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))) (o₀ : F.O) : Prop where
  iso : ∃ φ : MarkedSurface.Iso (F.surf κ o₀) (F'.surf κ (μ o₀)), ∀ ζ, φ.φ ζ = f o₀ ζ
  continuousAt : ContinuousAt μ o₀
  smooth : ∃ m : F.Param → F'.Param, ContDiffAt ℝ ∞ m o₀.1 ∧ ∀ᶠ o in 𝓝 o₀, (μ o).1 = m o.1
  coreSmooth : CoreSmoothAt F.𝒟 F'.𝒟 (Subtype.val : F.O → F.Param) (F.c κ)
    (fun o => F'.c κ (μ o)) f o₀

lemma IsTransition.coreContinuousAt {F : LocalFamily α} {F' : LocalFamily β} {μ : F.O → F'.O}
    {f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))} {o₀ : F.O}
    (h : IsTransition κ F F' μ f o₀) :
    CoreContinuousAt F.𝒟 F'.𝒟 (F.c κ) (fun o => F'.c κ (μ o)) f o₀ :=
  h.coreSmooth.coreContinuousAt continuousAt_subtype_val

/-- A lift of a point of `α_o` under an isomorphism of glued surfaces: a point off the discs is the
image of a non-nodal point. -/
lemma exists_lift_of_iso {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {c' : PlumbingPar X'}
    {F' : LocalFamily β} {o' : F'.O} {k : AlmostComplexStructure E2 X'.S} {hk : 𝒟'.AgreesOn k}
    (φ : (𝒟'.glueC c' k hk).Iso (F'.surf κ o').X) {p : β.X.S} (hp : p ∉ nodalPts β.X)
    (hpd : p ∈ F'.𝒟.dom (F'.c κ o')) :
    ∃ p' ∈ 𝒟'.dom c', p' ∉ nodalPts X' ∧ φ.φ (𝒟'.proj c' p') = F'.𝒟.proj (F'.c κ o') p := by
  obtain ⟨p', h1, h2⟩ := GluingRel.exists_rep (G := 𝒟'.plumb c')
    (φ.symm.φ (F'.𝒟.proj (F'.c κ o') p))
  have h3 : φ.φ (𝒟'.proj c' p') = F'.𝒟.proj (F'.c κ o') p := by
    refine (congrArg φ.φ h2).trans (φ.apply_symm_apply _)
  refine ⟨p', h1, fun hn => ?_, h3⟩
  have h4 : 𝒟'.proj c' p' ∈ nodalPts (𝒟'.glueC c' k hk) :=
    (mem_nodalPts_glueC hk).2 ⟨⟨p', hn⟩, (nodal_mem_dom_iff ⟨p', hn⟩).1 h1, rfl⟩
  have h5 := (nodalMap φ ⟨_, h4⟩).2
  rw [nodalMap_coe, h3] at h5
  obtain ⟨y, h0, hy⟩ := (mem_nodalPts_glueC (F'.agreesOn o')).1 h5
  exact hp ((proj_nodal_eq_iff h0 hpd).1 hy ▸ y.2)

/-- **Transition germs** (Theorems 2.14 and 2.16).  Every isomorphism `ψ : α_{o₀} → α'_{o₀'}`
between
members of uniformizing families extends to a smooth germ of isomorphisms `f_o : α_o → α'_{μ(o)}`,
and
every isomorphism `α_o → α'_{o'}` with `(o, o')` near `(o₀, o₀')` is `g_a ∘ f_o` for an
automorphism `g`
of `α'` with `g ∗ o₀' = o₀'`. -/
theorem exists_transition {F : LocalFamily α} {F' : LocalFamily β} (h : IsUniformizing κ F)
    (h' : IsUniformizing κ F') (hu : UniversalProperty κ F') {o₀ : F.O} {o₀' : F'.O}
    (ψ : MarkedSurface.Iso (F.surf κ o₀) (F'.surf κ o₀')) :
    ∃ (μ : F.O → F'.O) (f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))),
      μ o₀ = o₀' ∧
      (∀ ζ, ∀ q ∈ F'.𝒟.dom (F'.c κ o₀'), ψ.φ ζ = F'.𝒟.proj (F'.c κ o₀') q →
        f o₀ ζ = F'.𝒟.proj (F'.c κ (μ o₀)) q) ∧
      (∀ᶠ o in 𝓝 o₀, IsTransition κ F F' μ f o) ∧
      ∀ᶠ z : F.O × F'.O in 𝓝 (o₀, o₀'), ∀ χ : MarkedSurface.Iso (F.surf κ z.1) (F'.surf κ z.2),
        ∃ g : β.Aut, g • o₀' = o₀' ∧ z.2 = g • μ z.1 ∧
          ∀ ζ, ∀ q ∈ F'.𝒟.dom (F'.c κ (μ z.1)), f z.1 ζ = F'.𝒟.proj (F'.c κ (μ z.1)) q →
            χ.φ ζ = F'.𝒟.proj (F'.c κ z.2) (g.1.φ q) := by
  have hfin : Finite β.Aut := h'.stable_center
  have : Finite α.marks := h.adm.finite
  obtain ⟨μ, f, h1, h2, h3⟩ := hu α.X F.𝒟 α.marks (markLabel α) (F.toDomainPar o₀)
    (F.goodPoints h.adm o₀) o₀' ((F.toDomIso h.adm o₀).trans ψ)
  have hsc : ∀ o, ContinuousAt F.toDomainPar o := fun o =>
    (F.smoothVia o).continuousAt continuousAt_subtype_val
  have h4 : ∀ᶠ o in 𝓝 o₀, IsTransition κ F F' (fun o => μ (F.toDomainPar o))
      (fun o => f (F.toDomainPar o)) o := by
    filter_upwards [(hsc o₀).eventually h3] with o ho
    obtain ⟨a1, a2⟩ := ho.coreSmoothAt (F.smoothVia o) continuousAt_subtype_val
    obtain ⟨φ, hφ⟩ := ho.iso
    exact ⟨⟨(F.toDomIso h.adm o).symm.trans φ, hφ⟩,
      ContinuousAt.comp (g := μ) ho.continuousAt (hsc o), a1, a2⟩
  refine ⟨fun o => μ (F.toDomainPar o), fun o => f (F.toDomainPar o), h1, h2, h4, ?_⟩
  -- the isomorphisms near `(o₀, o₀')`
  have h5 : ∀ g : β.Aut, g • o₀' ≠ o₀' → ∀ᶠ z : F.O × F'.O in 𝓝 (o₀, o₀'),
      z.2 ≠ g • μ (F.toDomainPar z.1) := by
    intro g hg
    have c1 : ContinuousAt (fun z : F.O × F'.O => g • μ (F.toDomainPar z.1)) (o₀, o₀') :=
      ContinuousAt.comp (g := fun o => g • μ (F.toDomainPar o)) (f := Prod.fst)
        (ContinuousAt.comp (g := fun o' : F'.O => g • o') (F'.continuous_smul g).continuousAt
          h4.self_of_nhds.continuousAt) continuousAt_fst
    refine eventually_ne_of_continuousAt (f := fun z : F.O × F'.O => z.2) continuousAt_snd c1 ?_
    change o₀' ≠ g • μ (F.toDomainPar o₀)
    rw [h1]; exact fun h => hg h.symm
  filter_upwards [continuousAt_fst.eventually h4, eventually_all.2 fun g : β.Aut =>
    eventually_imp_distrib_left.2 (h5 g)] with z a1 a2 χ
  obtain ⟨φ, hφ⟩ := a1.iso
  obtain ⟨g, b1, b2⟩ := h'.iso _ _ (φ.symm.trans χ)
  refine ⟨g, ?_, b1, fun ζ q hq e => ?_⟩
  · by_contra hne; exact a2 g hne b1
  · have b3 := b2 q hq
    rw [← e] at b3
    exact (congrArg χ.φ (φ.symm_apply_apply ζ)).symm.trans
      ((congrArg (φ.symm.trans χ).φ (hφ ζ)).trans b3)

/-- **The transition germs of `ψ` and `ψ⁻¹` are inverse to each other.** -/
theorem transition_symm {F : LocalFamily α} {F' : LocalFamily β} (h : IsUniformizing κ F)
    {μ : F.O → F'.O} {f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))}
    {ν : F'.O → F.O} {f' : ∀ o, F'.𝒟.Glued (F'.c κ o) → F.𝒟.Glued (F.c κ (ν o))} {o₀ : F.O}
    (hμ : ∀ᶠ o in 𝓝 o₀, IsTransition κ F F' μ f o)
    (hν : ∀ᶠ o in 𝓝 (μ o₀), IsTransition κ F' F ν f' o)
    (h0 : ∀ p ∈ F.𝒟.dom (F.c κ o₀),
      f' (μ o₀) (f o₀ (F.𝒟.proj (F.c κ o₀) p)) = F.𝒟.proj (F.c κ (ν (μ o₀))) p) :
    ∀ᶠ o in 𝓝 o₀, ν (μ o) = o ∧ ∀ p ∈ F.𝒟.dom (F.c κ o),
      f' (μ o) (f o (F.𝒟.proj (F.c κ o) p)) = F.𝒟.proj (F.c κ (ν (μ o))) p := by
  have a1 := hμ.self_of_nhds
  have a2 := hν.self_of_nhds
  have hcomp : CoreContinuousAt F.𝒟 F.𝒟 (F.c κ) (fun o => F.c κ (ν (μ o)))
      (fun o ζ => f' (μ o) (f o ζ)) o₀ :=
    (a2.coreContinuousAt.pullback (s := μ) a1.continuousAt).comp a1.coreContinuousAt
  have hid : CoreContinuousAt F.𝒟 F.𝒟 (F.c κ) (F.c κ) (fun _ ζ => ζ) o₀ :=
    (coreSmoothAt_id F.𝒟 (Subtype.val : F.O → F.Param)
      (F.continuous_c κ).continuousAt).coreContinuousAt continuousAt_subtype_val
  have hdom : ∀ c : PlumbingPar α.X, ∀ q, q ∉ F.𝒟.union → q ∈ F.𝒟.dom c := fun c q hq =>
    mem_dom_of_not_mem fun x hx => hq (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have key := h.germ_unique (μ := fun o => o) (μ' := fun o => ν (μ o)) (f := fun _ ζ => ζ)
    (f' := fun o ζ => f' (μ o) (f o ζ)) continuousAt_id
    (ContinuousAt.comp (g := ν) a2.continuousAt a1.continuousAt) hid hcomp (by
      filter_upwards [hμ, a1.continuousAt.eventually hν] with o b1 b2
      obtain ⟨φ, hφ⟩ := b1.iso
      obtain ⟨φ', hφ'⟩ := b2.iso
      exact ⟨φ.trans φ', fun ζ => (hφ' _).trans (congrArg _ (hφ ζ))⟩) (fun p hp =>
      ⟨p, hdom _ p hp, fun hn => hp (mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩),
        rfl, h0 p (hdom _ p hp)⟩)
  filter_upwards [key] with o ho
  exact ⟨ho.1, fun p hp => ho.2 _ p hp rfl⟩

/-- **Isomorphism classes are separated**: if `α_{o₀}` and `α'_{o₀'}` are not isomorphic, there
are no
isomorphisms `α_o → α'_{o'}` for `(o, o')` near `(o₀, o₀')`. -/
theorem no_iso_near [T2Space (Moduli L)] {F : LocalFamily α} {F' : LocalFamily β}
    (h : IsUniformizing κ F) (h' : IsUniformizing κ F') {o₀ : F.O} {o₀' : F'.O}
    (hn : IsEmpty (MarkedSurface.Iso (F.surf κ o₀) (F'.surf κ o₀'))) :
    ∀ᶠ z : F.O × F'.O in 𝓝 (o₀, o₀'),
      IsEmpty (MarkedSurface.Iso (F.surf κ z.1) (F'.surf κ z.2)) := by
  have h1 : F.cls κ h.adm h.stable o₀ ≠ F'.cls κ h'.adm h'.stable o₀' := fun he => by
    obtain ⟨φ⟩ := Moduli.mk_eq_iff.1 he
    exact hn.false φ
  have h2 : ∀ᶠ z : F.O × F'.O in 𝓝 (o₀, o₀'),
      F.cls κ h.adm h.stable z.1 ≠ F'.cls κ h'.adm h'.stable z.2 :=
    eventually_ne_of_continuousAt (h.continuous.comp continuous_fst).continuousAt
      (h'.continuous.comp continuous_snd).continuousAt h1
  exact h2.mono fun z hz => ⟨fun φ => hz (Moduli.mk_eq_iff.2 ⟨φ⟩)⟩

end Transition

end GWMemoir.General
