import GWMemoir.General.DomainFamilyUniversalGerms
import GWMemoir.General.DomainFamilyMovingPoints

/-!
# Families of glued surfaces with moving points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 26–28: tools for Theorem 2.19.

Let `Y` be a noded surface with a small disk structure `𝒟`, and `s_i` points of `Y` outside of the discs.  For points
`σ_i` near `s_i` there is a diffeomorphism `Φ` of `Y`, the identity on the discs, with `Φ(s_i) = σ_i`.  So
`(Y_c, k, [σ])` is isomorphic to `(Y_c, Φ^* k, [s])`: the points may be kept fixed, if the structure is changed.

## Main results

* `exists_movedIso`: the isomorphism of the glued surfaces induced by `Φ⁻¹`.
* **`exists_isFamilyGermAt_marked`**: the germ of isomorphisms from the surfaces `(Y_{C(b)}, k, [σ])` to surfaces
  with fixed marked points, where moreover the plumbing constants `C(b)` are those of a gluing parameter of `Y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

section Moved

variable {Y : NodalSurface 0} {𝒟 : SmallDiskStructure Y} {c c' : PlumbingPar Y}
  {k k' : AlmostComplexStructure E2 Y.S} {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y.S Y.S ∞} {p : Y.S}

/-- The map `Y_c → Y_{c'}`, `[p] ↦ [g⁻¹(p)]`, for `c' = c`. -/
def movedMap (𝒟 : SmallDiskStructure Y) (c c' : PlumbingPar Y) (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y.S Y.S ∞) :
    𝒟.Glued c → 𝒟.Glued c' := (𝒟.plumb c).lift fun p => 𝒟.proj c' (g.symm p)

lemma symm_eq_of_mem_union (hg : ∀ p ∈ 𝒟.union, g p = p) (hp : p ∈ 𝒟.union) : g.symm p = p := by
  conv_lhs => rw [← hg p hp]
  exact g.symm_apply_apply p

lemma symm_mem_union_iff (hg : ∀ p ∈ 𝒟.union, g p = p) : g.symm p ∈ 𝒟.union ↔ p ∈ 𝒟.union := by
  constructor
  · intro h
    have h1 := hg _ h
    rw [g.apply_symm_apply] at h1
    rwa [h1]
  · intro h; rwa [symm_eq_of_mem_union hg h]

lemma cdisk_subset_union (x : nodalPts Y) {r : ℝ} (hr : r ≤ 1) : 𝒟.cdisk x r ⊆ 𝒟.union := fun _ h =>
  mem_union.2 ⟨x, cdisk_mono hr h⟩

lemma symm_mem_cdisk_iff (hg : ∀ p ∈ 𝒟.union, g p = p) (x : nodalPts Y) {r : ℝ} (hr : r ≤ 1) :
    g.symm p ∈ 𝒟.cdisk x r ↔ p ∈ 𝒟.cdisk x r := by
  constructor
  · intro h
    have h1 := (symm_mem_union_iff hg).1 (cdisk_subset_union x hr h)
    rwa [symm_eq_of_mem_union hg h1] at h
  · intro h; rwa [symm_eq_of_mem_union hg (cdisk_subset_union x hr h)]

lemma symm_mem_dom_iff (hg : ∀ p ∈ 𝒟.union, g p = p) : g.symm p ∈ 𝒟.dom c ↔ p ∈ 𝒟.dom c :=
  forall_congr' fun x => imp_congr_right fun _ => not_congr (symm_mem_cdisk_iff hg x (c.norm_lt x).le)

lemma symm_relAt_iff (hg : ∀ p ∈ 𝒟.union, g p = p) {q : Y.S} (x : nodalPts Y) :
    𝒟.RelAt c x (g.symm p) (g.symm q) ↔ 𝒟.RelAt c x p q := by
  have key : ∀ {p q : Y.S}, 𝒟.RelAt c x p q → p ∈ 𝒟.union ∧ q ∈ 𝒟.union := fun h =>
    ⟨cdisk_subset_union x le_rfl (disk_subset_cdisk _ _ h.2.1),
      cdisk_subset_union (partner x) le_rfl (disk_subset_cdisk _ _ h.2.2.1)⟩
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := key h
    rwa [symm_eq_of_mem_union hg ((symm_mem_union_iff hg).1 h1),
      symm_eq_of_mem_union hg ((symm_mem_union_iff hg).1 h2)] at h
  · intro h
    obtain ⟨h1, h2⟩ := key h
    rwa [symm_eq_of_mem_union hg h1, symm_eq_of_mem_union hg h2]

lemma movedMap_proj (hg : ∀ p ∈ 𝒟.union, g p = p) (hc : c = c') (hp : p ∈ 𝒟.dom c) :
    movedMap 𝒟 c c' g (𝒟.proj c p) = 𝒟.proj c' (g.symm p) := by
  subst hc
  refine GluingRel.lift_proj (G := 𝒟.plumb c) (fun a b hab => ?_) hp
  obtain ⟨x, hx⟩ := hab
  exact ((symm_relAt_iff hg x).2 hx).proj_eq

/-- **The isomorphism induced by `g⁻¹`**, if `g : (Y, k') → (Y, k)` is holomorphic, and the identity on the
discs. -/
theorem exists_movedIso (hg : ∀ p ∈ 𝒟.union, g p = p) (hc : c = c') (hk : 𝒟.AgreesOn k) (hk' : 𝒟.AgreesOn k')
    (hi : ∀ p, Intertwines k' k g p) :
    ∃ φ : (𝒟.glueC c k hk).Iso (𝒟.glueC c' k' hk'), ∀ ζ, φ.φ ζ = movedMap 𝒟 c c' g ζ := by
  subst hc
  have hi' : ∀ p, Intertwines k k' g.symm p := fun p => by
    refine Intertwines.cancel (χ := g) ?_ (hi _) (immersive_diffeo _)
      (g.symm.contMDiffAt.mdifferentiableAt (by simp))
    exact intertwines_id.congr (Eventually.of_forall fun q => g.apply_symm_apply q)
  have hdom : ∀ {p}, p ∈ 𝒟.dom c → g.symm p ∈ 𝒟.dom c := fun h => (symm_mem_dom_iff hg).2 h
  obtain ⟨φ, hφ⟩ := exists_gluedIso (𝒟 := 𝒟) (c := c) (Y := 𝒟.glueC c k' hk') hk
    (P := fun p => 𝒟.proj c (g.symm p)) (fun p hp => by
      refine holMapAt_of_hasMFDerivAt ?_ ?_
      · exact ContinuousAt.comp (g := 𝒟.proj c) (GluingRel.continuousAt_proj (G := 𝒟.plumb c) (hdom hp))
          g.symm.continuous.continuousAt
      · filter_upwards [(SmallDiskStructure.isOpen_dom (𝒟 := 𝒟) (c := c)).mem_nhds hp] with s hs
        exact Intertwines.comp (χ := 𝒟.proj c) (θ := g.symm) (intertwines_proj hk' (hdom hs)) (hi' s))
    (fun ζ => by
      obtain ⟨p, hp, h1⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
      refine ⟨g p, (symm_mem_dom_iff hg).1 (by rwa [g.symm_apply_apply]), ?_⟩
      dsimp only
      rw [g.symm_apply_apply]; exact h1)
    (fun p hp q hq => by
      refine (proj_eq_iff (hdom hp) (hdom hq)).trans (or_congr g.symm.injective.eq_iff ?_)
      exact exists_congr fun x => symm_relAt_iff hg x)
    (fun i => i.elim0) (fun e => by
      have h1 : ∀ x : nodalPts Y, g.symm x.1 = x.1 := fun x =>
        symm_eq_of_mem_union hg (cdisk_subset_union x le_rfl (self_mem_cdisk x zero_le_one))
      simp only [h1]
      rfl)
  refine ⟨φ, fun ζ => ?_⟩
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  exact (hφ p hp).trans (movedMap_proj hg rfl hp).symm

/-- The pulled back structure is unchanged where the diffeomorphism is the identity. -/
lemma pull_eq_of_eventually (h : ∀ᶠ q in 𝓝 p, g q = q) : (pushJ g.symm k).J p = k.J p :=
  ((intertwines_pull g k p).congr (h.mono fun q hq => hq.symm)).unique intertwines_id immersive_id

end Moved

section Germ

variable {L : Type} {κ : GluingProfile} {Y X₀ : NodalSurface 0} {𝒟 : SmallDiskStructure Y}
  {C : GluingPar X₀ → PlumbingPar Y} {I : Type}

open Classical in
/-- The parameters of the surface with fixed marked points: the structure is `Φ_{a(σ)}^* k`, where `a(σ)` are the
coordinates of the points. -/
def heldPar (φ : I → OpenPartialHomeomorph Y.S ℂ) (Φ : (I → ℂ) → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y.S Y.S ∞)
    (β : GluingPar X₀ → GluingPar Y) (t : RawPar 𝒟 X₀ I) : LocalPar 𝒟 :=
  (if h : 𝒟.AgreesOn (pushJ (Φ fun i => φ i (t.2 i)).symm t.1.1.1) then ⟨_, h⟩ else ⟨Y.j, fun _ _ _ => rfl⟩,
    β t.1.2)

/-- **Fixed marked points.**  Let `P_l = {s_i | ℓ(i) = l}`, the points `s_i` outside of the discs.  Let `C(b)` be
the plumbing constants of gluing parameters `β(b)` of `Y`, which depend smoothly on `b`.  Then there is a
germ of isomorphisms from the surfaces `(Y_{C(b)}, k, [σ])` near `(Y_{C(b₀)}, j, [s])` to the surfaces glued from
`(Y, P)` with gluing parameters `β(b)`, the identity for `b = b₀`, `k = j`, `σ = s`. -/
theorem exists_isFamilyGermAt_marked [Finite I] (ℓ : I → L) {P : L → Set Y.S} {s : I → Y.S} (hs : Injective s)
    (hsD : ∀ i, s i ∉ 𝒟.union) (hP : ∀ l, P l = s '' {i | ℓ i = l}) {b₀ : GluingPar X₀}
    {β : GluingPar X₀ → GluingPar Y} (hβ : ∀ᶠ b in 𝓝 b₀, κ.par (β b) = C b)
    (hβs : ∀ᶠ b in 𝓝 b₀, SmoothGluingPar (Subtype.val : GluingPar X₀ → X₀.nodes → ℂ) β b) :
    ∃ (T : RawPar 𝒟 X₀ I → LocalPar 𝒟) (f : ∀ t : RawPar 𝒟 X₀ I, 𝒟.Glued (C t.1.2) → 𝒟.Glued (κ.par (T t).2)),
      T ((⟨Y.j, fun _ _ _ => rfl⟩, b₀), s) = (⟨Y.j, fun _ _ _ => rfl⟩, β b₀) ∧
      (∀ p ∈ 𝒟.dom (C b₀), f ((⟨Y.j, fun _ _ _ => rfl⟩, b₀), s) (𝒟.proj (C b₀) p) =
        𝒟.proj (κ.par (T ((⟨Y.j, fun _ _ _ => rfl⟩, b₀), s)).2) p) ∧
      ∀ᶠ t in 𝓝 (((⟨Y.j, fun _ _ _ => rfl⟩, b₀), s) : RawPar 𝒟 X₀ I),
        IsFamilyGermAt (rawFamily 𝒟 C ℓ) (markedFamily κ ⟨Y, P⟩ 𝒟) T f t := by
  have := Fintype.ofFinite I
  obtain ⟨φ, Φ, hφ, hΦA, hΦ0, hΦs⟩ := exists_moving_points Y s hs 𝒟.union 𝒟.isClosed_union hsD
  set t₀ : RawPar 𝒟 X₀ I := ((⟨Y.j, fun _ _ _ => rfl⟩, b₀), s) with ht₀
  let a : RawPar 𝒟 X₀ I → I → ℂ := fun t i => φ i (t.2 i)
  have ha0 : a t₀ = 0 := funext fun i => (hφ i).2.2
  have hoff : ∀ a, ∀ p ∈ 𝒟.union, Φ a p = p := fun a p hp => (hΦA a p hp).self_of_nhds
  have hag : ∀ t : RawPar 𝒟 X₀ I, 𝒟.AgreesOn (pushJ (Φ (a t)).symm t.1.1.1) := fun t x p hp => by
    rw [pull_eq_of_eventually (hΦA (a t) p (mem_union.2 ⟨x, hp⟩))]; exact t.1.1.2 x p hp
  have hTk : ∀ t : RawPar 𝒟 X₀ I, (heldPar φ Φ β t).1 = ⟨pushJ (Φ (a t)).symm t.1.1.1, hag t⟩ := fun t =>
    dif_pos (hag t)
  have hpull0 : pushJ (Φ (a t₀)).symm t₀.1.1.1 = Y.j := acs_ext fun p => by
    rw [ha0]; exact pull_eq_of_eventually (Eventually.of_forall hΦ0)
  -- continuity of the coordinates of the points
  have hsrc : ∀ᶠ t in 𝓝 t₀, ∀ i, t.2 i ∈ (φ i).source := eventually_all.2 fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually
      ((φ i).open_source.mem_nhds (x := s i) (hφ i).2.1)
  have hac : ∀ t : RawPar 𝒟 X₀ I, (∀ i, t.2 i ∈ (φ i).source) → ContinuousAt a t := fun t ht =>
    continuousAt_pi.2 fun i => ContinuousAt.comp (g := φ i) (f := fun t : RawPar 𝒟 X₀ I => t.2 i)
      ((φ i).continuousAt (ht i)) ((continuous_apply i).comp continuous_snd).continuousAt
  have hΦt : ∀ᶠ t in 𝓝 t₀, ∀ᶠ b in 𝓝 (a t), (∀ i, Φ b (s i) = (φ i).symm (b i)) ∧
      ∀ p, ContMDiffAt (𝓘(ℝ, I → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : (I → ℂ) × Y.S => Φ z.1 z.2) (b, p) := by
    have h1 := hac t₀ hsrc.self_of_nhds
    rw [ContinuousAt, ha0] at h1
    exact h1.eventually hΦs.eventually_nhds
  have hoffD : ∀ᶠ t in 𝓝 t₀, ∀ i, t.2 i ∉ 𝒟.union := eventually_all.2 fun i => by
    have h1 : ContinuousAt (fun t : RawPar 𝒟 X₀ I => t.2 i) t₀ :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    exact h1.eventually ((𝒟.isClosed_union).isOpen_compl.mem_nhds (hsD i))
  have hbc : ∀ t : RawPar 𝒟 X₀ I, ContinuousAt (fun t : RawPar 𝒟 X₀ I => t.1.2) t := fun t =>
    (continuous_snd.comp continuous_fst).continuousAt
  refine ⟨heldPar φ Φ β, fun t => movedMap 𝒟 (C t.1.2) (κ.par (β t.1.2)) (Φ (a t)),
    Prod.ext ((hTk t₀).trans (Subtype.ext hpull0)) rfl, fun p hp => ?_, ?_⟩
  · refine (movedMap_proj (hoff _) hβ.self_of_nhds.symm hp).trans (congrArg _ ?_)
    rw [ha0]
    conv_lhs => rw [← hΦ0 p]
    exact (Φ 0).symm_apply_apply p
  filter_upwards [hsrc, hΦt, hoffD, (hbc t₀).eventually hβ.eventually_nhds, (hbc t₀).eventually hβs]
    with t h1 h2' h3 h4 h5
  have h2 := h2'.self_of_nhds
  have hβc : ContinuousAt β t.1.2 := by
    obtain ⟨A, hA, he⟩ := h5
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    exact (ContinuousAt.comp (g := A) (f := fun b : GluingPar X₀ => b.1) hA.continuousAt
      continuous_subtype_val.continuousAt).congr (he.mono fun b hb => hb.symm)
  have hTc : ContinuousAt (fun t : RawPar 𝒟 X₀ I => κ.par (β t.1.2)) t :=
    ContinuousAt.comp (g := κ.par) κ.continuous_par.continuousAt
      (ContinuousAt.comp (g := β) (f := fun t : RawPar 𝒟 X₀ I => t.1.2) hβc (hbc t))
  -- the family is core-smooth in the coordinates of the points
  have hcs : CoreSmoothAt 𝒟 𝒟 a (fun t : RawPar 𝒟 X₀ I => C t.1.2) (fun t => κ.par (β t.1.2))
      (fun t => movedMap 𝒟 (C t.1.2) (κ.par (β t.1.2)) (Φ (a t))) t := by
    intro p₀ hp hn
    refine ⟨fun z => (Φ z.1).symm z.2, contMDiffAt_symm_family h2.2 p₀, fun h => hn ?_, ?_⟩
    · have h6 : (Φ (a t)).symm p₀ ∈ 𝒟.union :=
        cdisk_subset_union ⟨_, h⟩ le_rfl (self_mem_cdisk ⟨_, h⟩ zero_le_one)
      have h7 := symm_eq_of_mem_union (hoff (a t)) ((symm_mem_union_iff (hoff (a t))).1 h6)
      rwa [← h7]
    · have h6 : ContinuousAt (fun t : RawPar 𝒟 X₀ I => C t.1.2) t := hTc.congr ((hbc t).eventually h4)
      have h7 : ContinuousAt (fun z : RawPar 𝒟 X₀ I × Y.S => (C z.1.1.2, z.2)) (t, p₀) :=
        (ContinuousAt.comp (x := (t, p₀)) (g := fun t : RawPar 𝒟 X₀ I => C t.1.2) (f := Prod.fst) h6
          continuousAt_fst).prodMk continuousAt_snd
      filter_upwards [h7.eventually (SmallDiskStructure.eventually_mem_dom hp hn),
        continuousAt_fst.eventually ((hbc t).eventually h4)] with z a1 a2
      refine ⟨?_, (movedMap_proj (hoff _) a2.symm a1).symm⟩
      have a3 := (symm_mem_dom_iff (hoff (a z.1))).2 a1
      have a2' : κ.par (β z.1.1.2) = C z.1.1.2 := a2
      rw [a2']; exact a3
  refine ⟨?_, ?_, hcs.coreContinuousAt (hac t h1), ?_⟩
  · have key : ∀ (k : {k : AlmostComplexStructure E2 Y.S // 𝒟.AgreesOn k}),
        k = ⟨pushJ (Φ (a t)).symm t.1.1.1, hag t⟩ →
        ∃ ψ : (𝒟.glueC (C t.1.2) t.1.1.1 t.1.1.2).Iso (𝒟.glueC (κ.par (β t.1.2)) k.1 k.2),
          ∀ ζ, ψ.φ ζ = movedMap 𝒟 (C t.1.2) (κ.par (β t.1.2)) (Φ (a t)) ζ := by
      rintro _ rfl
      exact exists_movedIso (hoff (a t)) h4.self_of_nhds.symm t.1.1.2 (hag t) (intertwines_pull _ _)
    obtain ⟨ψ, hψ⟩ := key _ (hTk t)
    refine ⟨⟨ψ, fun l => ?_⟩, hψ⟩
    change ψ.φ '' (𝒟.proj (C t.1.2) '' (t.2 '' {i | ℓ i = l})) = 𝒟.proj (κ.par (β t.1.2)) '' P l
    rw [hP, image_image, image_image, image_image]
    refine image_congr fun i _ => (hψ _).trans ?_
    have h6 : t.2 i ∈ 𝒟.dom (C t.1.2) := fun x _ h => h3 i (cdisk_subset_union x (PlumbingPar.norm_lt _ x).le h)
    refine (movedMap_proj (hoff _) h4.self_of_nhds.symm h6).trans (congrArg _ ?_)
    have h7 : Φ (a t) (s i) = t.2 i := (h2.1 i).trans ((φ i).left_inv (h1 i))
    rw [← h7]; exact (Φ (a t)).symm_apply_apply _
  · refine ContinuousAt.prodMk ?_ (ContinuousAt.comp (g := β) (f := fun t : RawPar 𝒟 X₀ I => t.1.2) hβc (hbc t))
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have h6 : ContinuousAt (fun t : RawPar 𝒟 X₀ I => pushJ (Φ (a t)).symm t.1.1.1) t := by
      refine continuousAt_of_intertwines (κ := fun t : RawPar 𝒟 X₀ I => t.1.1.1) (a := a) (P := I → ℂ)
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).continuousAt (hac t h1) fun y₀ => ?_
      refine ⟨fun z => Φ z.1 z.2, ?_, immersive_diffeo _, Eventually.of_forall fun z => intertwines_pull _ _ _⟩
      filter_upwards [continuousAt_fst.eventually h2'] with z hz using hz.2 z.2
    refine h6.congr (Eventually.of_forall fun t => ?_)
    exact (congrArg Subtype.val (hTk t)).symm
  · intro W _ _ _ τ w₀ hτ0 hτ
    obtain ⟨s1, s2, s3⟩ := hτ
    subst hτ0
    have has : ContDiffAt ℝ ∞ (fun w => a (τ w)) w₀ := contDiffAt_pi.2 fun i =>
      (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) w₀ (g := φ i) (f := fun w => (τ w).2 i)
        ((hφ i).1.smooth _ (h1 i)) (s3 i)).contDiffAt
    have hbw : ContinuousAt (fun w => (τ w).1.2) w₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2 s2.continuousAt
    have hτc : ContinuousAt τ w₀ :=
      ((Topology.IsInducing.subtypeVal.continuousAt_iff.2 s1.continuousAt).prodMk hbw).prodMk
        (continuousAt_pi.2 fun i => (s3 i).continuousAt)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h6 : SmoothJ (fun w => pushJ (Φ (a (τ w))).symm (τ w).1.1.1) w₀ := by
        refine smoothJ_of_intertwines s1 fun y₀ => ⟨fun z => Φ (a (τ z.1)) z.2, ?_, immersive_diffeo _,
          Eventually.of_forall fun z => intertwines_pull _ _ _⟩
        exact ContMDiffAt.comp (I' := 𝓘(ℝ, I → ℂ).prod 𝓘(ℝ, E2)) (w₀, y₀)
          (g := fun z : (I → ℂ) × Y.S => Φ z.1 z.2) (f := fun z : W × Y.S => (a (τ z.1), z.2)) (h2.2 y₀)
          ((ContMDiffAt.comp (I' := 𝓘(ℝ, W)) (w₀, y₀) has.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd)
      exact smoothJ_congr_germ h6 (Eventually.of_forall fun w => congrArg Subtype.val (hTk (τ w)))
    · obtain ⟨A, hA, he⟩ := h5
      refine (ContDiffAt.comp (g := A) (f := fun w => (τ w).1.2.1) w₀ hA s2).congr_of_eventuallyEq ?_
      filter_upwards [hbw.eventually he] with w hw using hw
    · exact CoreSmoothAt.mono (hcs.pullback (s := τ) hτc) (θ' := id) (τ := fun w => a (τ w)) has
        (Eventually.of_forall fun _ => rfl)

end Germ

end GWMemoir.General
