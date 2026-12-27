import SFT.Building.StraightenDomainDiscs
import SFT.Building.MovingPoints

/-!
# The germ of isomorphisms for varying coordinates at the nodal points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.19.

Let `(a, v) ↦ α_{(a, v)}` be a uniformizing family, glued with coordinates `z_x` at the nodal points, and let `h_x = G_x((τ, v), z_x)` be other coordinates, which depend on finitely many
parameters `τ` and on `v`.  For `y = (τ, (b, v))` let `β_y` be the surface `(S, j(v))` glued with the coordinates `h_x` and the gluing parameter `b`; it is the member with the parameter
`discPar y = (b, (ψ_{(τ, v)})_* j(v), M)` of a family with fixed coordinates.  By the universal property `β_y` is isomorphic to `α_{μ(y)}`.

* `discPar`; `eventually_discPar`, `eventually_smoothInto_discPar`: the parameters, and their smoothness.
* `exists_unglued_iso`: for `b = 0` the map `ψ_{(τ, v)}⁻¹` is an isomorphism `β_{(τ, (0, v))} → α_{(0, v)}`.
* **`exists_discGerm`**: there is a germ of isomorphisms `f_y : β_y → α_{μ(y)}`, smooth in the sense of the universal property, with `μ(τ, (0, v)) = (0, v)` and `f_y = ψ_{(τ, v)}⁻¹` for `b = 0`.
* **`exists_neck_holo`**: the normal form in the necks for a germ along a smooth family of parameters, with holomorphic remainder at the parameter `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

/-! ## 1. The parameters -/

section Cut

variable {L : Type} {α : MarkedSurface L} (F : LocalFamily α) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} (hO : IsOpen O) (B : NodalDiscs α.X (P × F.𝔡.E) O) (l : SphereScale)

/-- The parameter `(τ, v)` of the coordinates. -/
def discW (y : P × F.Param) : P × F.𝔡.E := (y.1, y.2.2)

/-- The structure `(ψ_{(τ, v)})_* j(v)`. -/
def discStr (y : P × F.Param) : AlmostComplexStructure E2 α.X.S := B.str F.𝒟 hO (discW F y) (F.𝔡.j y.2.2)

/-- The parameters `y = (τ, (b, v))` at which the surface is defined. -/
structure DiscGood (y : P × F.Param) : Prop where
  mem : y.2 ∈ F.O
  memW : discW F y ∈ O
  agrees : (inner F.𝒟 l).AgreesOn (discStr F hO B y)

/-- The parameter `(b, (ψ_{(τ, v)})_* j(v), M)`. -/
def discParOf {y : P × F.Param} (h : DiscGood F hO B l y) : DomainPar (inner F.𝒟 l) α.marks := (F.a ⟨y.2, h.mem⟩, ⟨discStr F hO B y, h.agrees⟩, Subtype.val)

open Classical in
/-- **The parameter `(b, (ψ_{(τ, v)})_* j(v), M)`** of the surface `(S, j(v))` glued with the coordinates `h_x`. -/
def discPar (y : P × F.Param) : DomainPar (inner F.𝒟 l) α.marks := if h : DiscGood F hO B l y then discParOf F hO B l h else (0, ⟨α.X.j, fun _ _ _ => rfl⟩, Subtype.val)

variable {F hO B l}

theorem discPar_eq {y : P × F.Param} (h : DiscGood F hO B l y) : discPar F hO B l y = discParOf F hO B l h := dif_pos h

variable (F hO B) in
/-- Near `(τ₀, 0)` the parameters are defined, for all sufficiently small disks. -/
theorem eventually_discGood {τ₀ : P} (h₀ : (τ₀, (0 : F.𝔡.E)) ∈ O) : ∃ l₀ : ℝ, ∀ l : SphereScale, l₀ ≤ l.1 → ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), DiscGood F hO B l y := by
  obtain ⟨l₀, h1⟩ := B.exists_agreesOn (𝒟 := F.𝒟) (hO := hO) h₀
  refine ⟨l₀, fun l hl => ?_⟩
  have h2 : ContinuousAt (discW F) (τ₀, (0 : F.Param)) := (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have h3 : ContinuousAt (fun y : P × F.Param => y.2) (τ₀, (0 : F.Param)) := continuousAt_snd
  filter_upwards [h2.eventually (h1 l hl), h2.eventually (hO.mem_nhds h₀), h3.eventually (F.isOpen_O.mem_nhds F.zero_mem)] with y a1 a2 a3
  exact ⟨a3, a2, a1 _ (F.agreesOn ⟨y.2, a3⟩)⟩

/-- **The parameters are smooth.** -/
theorem smoothInto_discPar {y₀ : P × F.Param} (h : ∀ᶠ y in 𝓝 y₀, DiscGood F hO B l y) : SmoothInto (discPar F hO B l) y₀ := by
  have h0 := h.self_of_nhds
  refine ⟨?_, ?_, fun i => ?_⟩
  · refine (contDiffAt_fst.comp y₀ contDiffAt_snd : ContDiffAt ℝ ∞ (fun y : P × F.Param => y.2.1) y₀).congr_of_eventuallyEq (h.mono fun y hy => ?_)
    exact congrArg (fun t : DomainPar (inner F.𝒟 l) α.marks => t.1.1) (discPar_eq hy)
  · have h1 : SmoothJ (discStr F hO B) y₀ := B.smoothJ_str (𝒟 := F.𝒟) (hO := hO) (j := fun y : P × F.Param => F.𝔡.j y.2.2) (π := discW F)
      (SmoothFamilyAt.comp (τ := fun y : P × F.Param => y.2.2) (F.smoothJ ⟨y₀.2, h0.mem⟩) (contDiffAt_snd.comp y₀ contDiffAt_snd))
      (contDiffAt_fst.prodMk (contDiffAt_snd.comp y₀ contDiffAt_snd)) h0.memW
    intro x₀
    refine (h1 x₀).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually h] with z hz
    have e : (discPar F hO B l z.1).2.1.1 = discStr F hO B z.1 := by rw [discPar_eq hz]; rfl
    simp only [e]
  · have : (fun y => (discPar F hO B l y).2.2 i) = fun _ => i.1 := by
      funext y
      by_cases hy : DiscGood F hO B l y
      · rw [discPar_eq hy]; rfl
      · rw [discPar, dif_neg hy]
    rw [this]; exact contMDiffAt_const

/-! ## 2. The unglued surfaces -/

/-- The gluing parameters vanish. -/
theorem at_eq_zero {o : F.O} (h : o.1.1 = 0) (x : nodalPts α.X) : (F.c .exponential o).at' x = 0 := by
  have h1 : F.a o = 0 := Subtype.ext h
  rw [LocalFamily.c, h1, GluingProfile.par_zero]; rfl

theorem mem_dom_zero {𝒟 : SmallDiskStructure α.X} {c : PlumbingPar α.X} (h : ∀ x, c.at' x = 0) (p : α.X.S) : p ∈ 𝒟.dom c := fun x hx => absurd (h x) hx

theorem proj_inj_zero {𝒟 : SmallDiskStructure α.X} {c : PlumbingPar α.X} (h : ∀ x, c.at' x = 0) {p q : α.X.S} : 𝒟.proj c p = 𝒟.proj c q ↔ p = q := by
  rw [proj_eq_iff (mem_dom_zero h p) (mem_dom_zero h q)]
  exact or_iff_left fun ⟨x, hx⟩ => hx.1 (h x)

theorem diffeo_symm_mark {w : P × F.𝔡.E} (hw : w ∈ O) {p : α.X.S} (hp : p ∈ α.marks) : (B.diffeo F.𝒟 hO w).symm p = p := by
  rw [B.diffeo_symm_apply hw]; exact B.symm.move_of_notMem fun h => disjoint_left.1 F.off_marks h hp

/-- **For the gluing parameter `0` the map `ψ_{(τ, v)}⁻¹` is an isomorphism `β_{(τ, (0, v))} → α_{(0, v)}`.** -/
theorem exists_unglued_iso (hα : α.Admissible) {y : P × F.Param} (h : DiscGood F hO B l y) (h0 : y.2.1 = 0) :
    ∃ φ : MarkedSurface.Iso (domSurf .exponential (markLabel α) (discParOf F hO B l h)) (F.surf .exponential ⟨y.2, h.mem⟩),
      ∀ p, φ.φ ((inner F.𝒟 l).proj (GluingProfile.exponential.par (discParOf F hO B l h).1) p) =
        F.𝒟.proj (F.c .exponential ⟨y.2, h.mem⟩) ((B.diffeo F.𝒟 hO (discW F y)).symm p) := by
  set o : F.O := ⟨y.2, h.mem⟩ with ho
  set Ψ := B.diffeo F.𝒟 hO (discW F y) with hΨ
  have hc : ∀ x, (F.c .exponential o).at' x = 0 := at_eq_zero h0
  obtain ⟨φ, hφ⟩ := exists_gluedIso (𝒟 := inner F.𝒟 l) (c := F.c .exponential o) (k := discStr F hO B y) (Y := (F.surf .exponential o).X) h.agrees
    (P := fun p => F.𝒟.proj (F.c .exponential o) (Ψ.symm p)) (fun p _ => by
      have h1 : ∀ s, Intertwines (discStr F hO B y) (F.surf .exponential o).X.j (fun p => F.𝒟.proj (F.c .exponential o) (Ψ.symm p)) s := fun s =>
        (intertwines_proj (F.agreesOn o) (mem_dom_zero hc _)).comp (B.intertwines_symm (F.𝔡.j y.2.2) s)
      exact holMapAt_of_hasMFDerivAt (h1 p).mdifferentiableAt.continuousAt (Eventually.of_forall h1))
    (fun ζ => by
      obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential o)) ζ
      exact ⟨Ψ p, mem_dom_zero hc _, congrArg (F.𝒟.proj (F.c .exponential o)) (Ψ.symm_apply_apply p)⟩)
    (fun p _ q _ => by
      exact ((proj_inj_zero hc).trans Ψ.symm.injective.eq_iff).trans (or_iff_left fun ⟨x, hx⟩ => hx.1 (hc x)).symm)
    (fun i => i.elim0)
    (fun e => by
      have h2 : ∀ x : nodalPts α.X, Ψ.symm x.1 = x.1 := fun x => (B.diffeo_symm_apply h.memW _).trans (B.symm.move_node h.memW x)
      simp only [h2]
      exact Iff.rfl)
  refine ⟨⟨φ, fun lab => ?_⟩, fun p => hφ p (mem_dom_zero hc p)⟩
  change φ.φ '' ((inner F.𝒟 l).proj (F.c .exponential o) '' (Subtype.val '' {i | markLabel α i = lab})) = F.𝒟.proj (F.c .exponential o) '' α.P lab
  rw [image_markLabel hα, image_image]
  refine image_congr fun p hp => ?_
  rw [hφ p (mem_dom_zero hc p)]
  exact congrArg _ (diffeo_symm_mark h.memW (mem_iUnion_of_mem lab hp))

theorem discPar_goodPoints (hα : α.Admissible) {y : P × F.Param} (h : DiscGood F hO B l y) : GoodPoints .exponential (discPar F hO B l y) := by
  have hd : Disjoint (inner F.𝒟 l).union α.marks := F.off_marks.mono_left fun p hp => by
    obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 hp
    exact SmallDiskStructure.mem_union.2 ⟨x, disk_subset_cdisk _ _ (inner_cdisk_subset x hx)⟩
  rw [discPar_eq h]
  exact ⟨fun i => MarkedSurface.marks_subset_dom hd i.2, fun i => disjoint_left.1 hα.off_nodes i.2, fun i i' h => Subtype.ext (MarkedSurface.injOn_marks hd i.2 i'.2 h)⟩

/-- The same statement for the parameter `discPar y`. -/
theorem exists_unglued_iso' (hα : α.Admissible) {y : P × F.Param} (h : DiscGood F hO B l y) (h0 : y.2.1 = 0) {o : F.O} (ho : o.1 = y.2) :
    ∃ φ : MarkedSurface.Iso (domSurf .exponential (markLabel α) (discPar F hO B l y)) (F.surf .exponential o),
      ∀ p, φ.φ ((inner F.𝒟 l).proj (GluingProfile.exponential.par (discPar F hO B l y).1) p) = F.𝒟.proj (F.c .exponential o) ((B.diffeo F.𝒟 hO (discW F y)).symm p) := by
  obtain rfl : o = ⟨y.2, h.mem⟩ := Subtype.ext ho
  have key : ∀ t, t = discParOf F hO B l h → ∃ φ : MarkedSurface.Iso (domSurf .exponential (markLabel α) t) (F.surf .exponential ⟨y.2, h.mem⟩),
      ∀ p, φ.φ ((inner F.𝒟 l).proj (GluingProfile.exponential.par t.1) p) = F.𝒟.proj (F.c .exponential ⟨y.2, h.mem⟩) ((B.diffeo F.𝒟 hO (discW F y)).symm p) := by
    rintro _ rfl; exact exists_unglued_iso hα h h0
  exact key _ (discPar_eq h)

/-- The gluing parameters of `discPar y`. -/
theorem discPar_at {y : P × F.Param} (h : DiscGood F hO B l y) (x : nodalPts α.X) :
    (GluingProfile.exponential.par (discPar F hO B l y).1).at' x = gluingConst (y.2.1 (nodeOf x)) := by
  rw [discPar_eq h]; rfl

/-! ## 3. The germ -/

variable (F) in
/-- The parameter `(τ, (0, v))`. -/
def lowY (s : P × F.𝔡.E) : P × F.Param := (s.1, (0, s.2))

open Classical in
variable (F) in
/-- The parameter `(0, v)`. -/
def lowO (s : P × F.𝔡.E) : F.O := if h : ((0, s.2) : F.Param) ∈ F.O then ⟨(0, s.2), h⟩ else 0

variable (F hO B l) in
/-- The class of `ψ_{(τ, v)}⁻¹(p)`, `p` a representative. -/
def lowMap (s : P × F.𝔡.E) (ζ : (inner F.𝒟 l).Glued (GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1)) : F.𝒟.Glued (F.c .exponential (lowO F s)) :=
  F.𝒟.proj (F.c .exponential (lowO F s)) ((B.diffeo F.𝒟 hO s).symm (GluingRel.exists_rep (G := (inner F.𝒟 l).plumb (GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1)) ζ).choose)

theorem lowMap_proj {s : P × F.𝔡.E} (h : DiscGood F hO B l (lowY F s)) (p : α.X.S) :
    lowMap F hO B l s ((inner F.𝒟 l).proj (GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1) p) = F.𝒟.proj (F.c .exponential (lowO F s)) ((B.diffeo F.𝒟 hO s).symm p) := by
  have hc : ∀ x, (GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1).at' x = 0 := fun x => by rw [discPar_at h]; exact gluingConst_zero
  have h1 := (GluingRel.exists_rep (G := (inner F.𝒟 l).plumb (GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1))
    ((inner F.𝒟 l).proj (GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1) p)).choose_spec.2
  exact congrArg (fun q => F.𝒟.proj (F.c .exponential (lowO F s)) ((B.diffeo F.𝒟 hO s).symm q)) ((proj_inj_zero hc).1 h1)

/-- **The germ of isomorphisms** `f_y : β_y → α_{μ(y)}`, `y = (τ, (b, v))` near `(τ₀, 0)`, with `μ(τ, (0, v)) = (0, v)` and `f_y[p] = [ψ_{(τ, v)}⁻¹(p)]` for `b = 0`. -/
theorem exists_discGerm (hF : IsUniformizing .exponential F) {τ₀ : P} (hl : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), DiscGood F hO B l y) :
    ∃ (μ : DomainPar (inner F.𝒟 l) α.marks → F.O) (f : ∀ t : DomainPar (inner F.𝒟 l) α.marks, (inner F.𝒟 l).Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ t))),
      (∀ᶠ t in 𝓝 (discPar F hO B l (τ₀, 0)), IsSmoothGermAt .exponential (markLabel α) F μ f t) ∧
      ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → (μ (discPar F hO B l y)).1 = y.2 ∧
        ∀ p, f (discPar F hO B l y) ((inner F.𝒟 l).proj (GluingProfile.exponential.par (discPar F hO B l y).1) p) =
          F.𝒟.proj (F.c .exponential (μ (discPar F hO B l y))) ((B.diffeo F.𝒟 hO (discW F y)).symm p) := by
  have : Finite α.marks := hF.adm.finite
  have h0 := hl.self_of_nhds
  obtain ⟨φ₀, hφ₀⟩ := exists_unglued_iso' (o := 0) hF.adm h0 rfl rfl
  obtain ⟨μ, f, h1, h2, h3⟩ := theorem_2_19 L _ _ hF α.X (inner F.𝒟 l) α.marks (markLabel α) (discPar F hO B l (τ₀, 0)) (discPar_goodPoints hF.adm h0) 0 φ₀
  refine ⟨μ, f, h3, ?_⟩
  let s₀ : P × F.𝔡.E := (τ₀, 0)
  have hY : Continuous (lowY F (P := P)) := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hg : ∀ᶠ s in 𝓝 s₀, DiscGood F hO B l (lowY F s) := hY.continuousAt.eventually hl
  have hOe : ∀ {s : P × F.𝔡.E}, DiscGood F hO B l (lowY F s) → (lowO F s).1 = (lowY F s).2 := fun {s} h => by
    have h' : ((0, s.2) : F.Param) ∈ F.O := h.mem
    rw [lowO, dif_pos h']; rfl
  have hs : ContinuousAt (fun s => discPar F hO B l (lowY F s)) s₀ := ContinuousAt.comp (g := discPar F hO B l) (f := lowY F) (smoothInto_discPar (y₀ := (τ₀, 0)) hl).continuousAt hY.continuousAt
  have hOc : ContinuousAt (lowO F (P := P)) s₀ := by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    exact (continuous_snd.comp hY).continuousAt.congr (hg.mono fun s h => (hOe h).symm)
  have hcore : CoreContinuousAt (inner F.𝒟 l) F.𝒟 (fun s => GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1) (fun s => F.c .exponential (lowO F s)) (lowMap F hO B l) s₀ := by
    intro p₀ _ hn
    refine ⟨fun z => (B.diffeo F.𝒟 hO z.1).symm z.2, (B.contMDiffAt_diffeo_symm h0.memW p₀).continuousAt, fun h => hn ?_, ?_⟩
    · have a1 : B.diffeo F.𝒟 hO s₀ ((B.diffeo F.𝒟 hO s₀).symm p₀) = p₀ := Diffeomorph.apply_symm_apply _ _
      have a2 := (B.diffeo_apply (𝒟 := F.𝒟) (hO := hO) h0.memW _).trans (B.move_node h0.memW ⟨_, h⟩)
      have a3 : p₀ = (B.diffeo F.𝒟 hO s₀).symm p₀ := a1.symm.trans a2
      rw [a3]; exact h
    · filter_upwards [continuousAt_fst.eventually hg] with z hz
      exact ⟨mem_dom_zero (at_eq_zero (congrArg Prod.fst (hOe hz))) _, (lowMap_proj hz z.2).symm⟩
  have key := hF.germ_unique (T := P × F.𝔡.E) (t₀ := s₀) (𝒟' := inner F.𝒟 l) (c' := fun s => GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1) (μ := lowO F)
    (μ' := fun s => μ (discPar F hO B l (lowY F s))) (f := lowMap F hO B l) (f' := fun s => f (discPar F hO B l (lowY F s))) hOc
    (ContinuousAt.comp (g := μ) h3.self_of_nhds.continuousAt hs) hcore (h3.self_of_nhds.coreContinuousAt.pullback (s := fun s => discPar F hO B l (lowY F s)) hs) (by
      filter_upwards [hs.eventually h3, hg] with s a1 a2
      obtain ⟨χ, hχ⟩ := a1.iso
      obtain ⟨φ, hφ⟩ := exists_unglued_iso' hF.adm a2 rfl (hOe a2)
      refine ⟨φ.symm.trans χ, fun ζ => ?_⟩
      obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := (inner F.𝒟 l).plumb (GluingProfile.exponential.par (discPar F hO B l (lowY F s)).1)) ζ
      have b1 := (lowMap_proj a2 p).trans (hφ p).symm
      refine (congrArg (φ.symm.trans χ).φ b1).trans ?_
      exact (congrArg χ.φ (φ.φ.symm_apply_apply _)).trans (hχ _)) (fun p hp => by
      have b0 : p ∉ F.𝒟.union := hp
      have b1 : (B.diffeo F.𝒟 hO s₀).symm p = p := (B.diffeo_symm_apply h0.memW p).trans (B.symm.move_of_notMem b0)
      have b2 := (lowMap_proj hg.self_of_nhds p).trans (congrArg (F.𝒟.proj (F.c .exponential (lowO F s₀))) b1)
      refine ⟨p, mem_dom_zero (fun x => (discPar_at h0 x).trans gluingConst_zero) p, fun hn => b0 (SmallDiskStructure.mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩), b2, ?_⟩
      exact h2 _ p (mem_dom_zero (at_eq_zero rfl) p) ((hφ₀ p).trans (congrArg (F.𝒟.proj (F.c .exponential 0)) b1)))
  have hπ : ContinuousAt (discW F (P := P)) (τ₀, 0) := (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  filter_upwards [hπ.eventually key, hπ.eventually hg] with y a1 a2 hy
  obtain ⟨τ, b, v⟩ := y
  obtain rfl : b = 0 := hy
  refine ⟨(congrArg Subtype.val a1.1).trans (hOe a2), fun p => ?_⟩
  exact a1.2 _ _ (mem_dom_zero (at_eq_zero (congrArg Prod.fst (hOe a2))) _) (lowMap_proj a2 p)

end Cut

/-! ## 4. The necks -/

section Neck

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {J : Type} {ℓ : J → L}

/-- **A germ of the universal property along a smooth family of parameters**, in the necks at the nodal points `x` and `y`: it is `z ↦ z exp(A(w) + U(w, z, c_x(w)/z))`, with
smooth `A`, `U`, and `U(w, z, 0)` is holomorphic in `z`. -/
theorem exists_neck_holo {μ : DomainPar 𝒟' J → F.O} {f : ∀ t : DomainPar 𝒟' J, 𝒟'.Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ t))}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {τ : W → DomainPar 𝒟' J} {w₀ : W}
    (h : ∀ᶠ t in 𝓝 (τ w₀), IsSmoothGermAt .exponential ℓ F μ f t) (hτ : ∀ᶠ w in 𝓝 w₀, SmoothInto τ w) {x : nodalPts X'} {y : nodalPts α.X}
    (hx : (GluingProfile.exponential.par (τ w₀).1).at' x = 0) (hy : (F.c .exponential (μ (τ w₀))).at' y = 0)
    (hxy : f (τ w₀) (𝒟'.proj (GluingProfile.exponential.par (τ w₀).1) x.1) = F.𝒟.proj (F.c .exponential (μ (τ w₀))) y.1)
    (hxy' : f (τ w₀) (𝒟'.proj (GluingProfile.exponential.par (τ w₀).1) (partner x).1) = F.𝒟.proj (F.c .exponential (μ (τ w₀))) (partner y).1) :
    ∃ (A Bf : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ A w) ∧ (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ Bf w) ∧
      (∀ᶠ z in 𝓝 (w₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧ (∀ w, U (w, 0) = 0) ∧ (∀ᶠ w in 𝓝 w₀, ∀ z : ℂ, ‖z‖ < ρ → DifferentiableAt ℂ (fun z => U (w, (z, 0))) z) ∧
      ∀ᶠ w in 𝓝 w₀, (F.c .exponential (μ (τ w))).at' y = (GluingProfile.exponential.par (τ w).1).at' x * Complex.exp (Bf w) ∧
        ∀ z : ℂ, ‖z‖ < ρ → ((GluingProfile.exponential.par (τ w).1).at' x ≠ 0 → ‖(GluingProfile.exponential.par (τ w).1).at' x‖ / ρ < ‖z‖) →
          𝒟'.pt x z ∈ 𝒟'.dom (GluingProfile.exponential.par (τ w).1) ∧ ‖neckFactor A U w ((GluingProfile.exponential.par (τ w).1).at' x) z‖ < 1 ∧
          F.𝒟.pt y (neckFactor A U w ((GluingProfile.exponential.par (τ w).1).at' x) z) ∈ F.𝒟.dom (F.c .exponential (μ (τ w))) ∧
          f (τ w) (𝒟'.proj (GluingProfile.exponential.par (τ w).1) (𝒟'.pt x z)) =
            F.𝒟.proj (F.c .exponential (μ (τ w))) (F.𝒟.pt y (neckFactor A U w ((GluingProfile.exponential.par (τ w).1).at' x) z)) := by
  have h1 : ∀ᶠ w in 𝓝 w₀, IsSmoothGermAt .exponential ℓ F μ f (τ w) := hτ.self_of_nhds.continuousAt.eventually h
  have h2 : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ (fun w => (μ (τ w)).1) w ∧ CoreSmoothAt 𝒟' F.𝒟 id (fun w => GluingProfile.exponential.par (τ w).1)
      (fun w => F.c .exponential (μ (τ w))) (fun w => f (τ w)) w := by
    filter_upwards [h1, hτ] with w a1 a2 using a1.smooth W τ w rfl a2
  have hs : ∀ᶠ w in 𝓝 w₀, SmoothPar id (fun w => GluingProfile.exponential.par (τ w).1) w := hτ.mono fun w a =>
    SmoothGluingPar.par (a := fun w => (τ w).1) (κ := .exponential) ⟨fun w => (τ w).1.1, a.par, Eventually.of_forall fun _ => rfl⟩
  have hs' : ∀ᶠ w in 𝓝 w₀, SmoothPar id (fun w => F.c .exponential (μ (τ w))) w := h2.mono fun w a =>
    SmoothGluingPar.par (θ := id) (t₀ := w) (a := fun w => F.a (μ (τ w))) (κ := .exponential) ⟨fun w => (μ (τ w)).1.1, contDiffAt_fst.comp w a.1, Eventually.of_forall fun _ => rfl⟩
  have hiso : ∀ᶠ w in 𝓝 w₀, ∃ (k : AlmostComplexStructure E2 X'.S) (hk : 𝒟'.AgreesOn k) (k' : AlmostComplexStructure E2 α.X.S) (hk' : F.𝒟.AgreesOn k')
      (φ : (𝒟'.glueC (GluingProfile.exponential.par (τ w).1) k hk).Iso (F.𝒟.glueC (F.c .exponential (μ (τ w))) k' hk')), ∀ ζ, φ.φ ζ = f (τ w) ζ := by
    filter_upwards [h1] with w a
    obtain ⟨φ, hφ⟩ := a.iso
    exact ⟨_, _, _, _, φ.1, hφ⟩
  have hinv : ∀ᶠ w in 𝓝 w₀, ∀ ζ, invFam (fun w => f (τ w)) w (f (τ w) ζ) = ζ := by
    filter_upwards [h1] with w a ζ
    obtain ⟨φ, hφ⟩ := a.iso
    exact leftInverse_invFun (f := f (τ w)) (fun x y hxy => φ.φ.injective ((hφ x).trans (hxy.trans (hφ y).symm))) ζ
  have hc := hs.self_of_nhds.continuousAt continuousAt_id
  have hc' := hs'.self_of_nhds.continuousAt continuousAt_id
  have H : IsoFamilyAt 𝒟' F.𝒟 (fun w => GluingProfile.exponential.par (τ w).1) (fun w => F.c .exponential (μ (τ w))) (fun w => f (τ w)) (invFam fun w => f (τ w)) w₀ :=
    ⟨hc, hc', h2.self_of_nhds.2.coreContinuousAt continuousAt_id,
      (coreSmoothAt_symm h2.self_of_nhds.2 hc hs'.self_of_nhds hiso.self_of_nhds hinv).coreContinuousAt continuousAt_id, hiso, hinv⟩
  obtain ⟨A, Bf, U, ρ, hρ, hρ1, hA, hB, hU, hU0, hh, hF⟩ := H.exists_neck_factor_holo ((h2.mono fun w a => a.2).and hs') hx hy hxy hxy'
  refine ⟨A, Bf, U, ρ, hρ, hρ1, hA, hB, hU, hU0, hh, hF.mono fun w ⟨_, a2, a3⟩ => ⟨a2, fun z hz hz' => ?_⟩⟩
  obtain ⟨c1, c2, c3⟩ := a3 z hz hz'
  obtain ⟨q, q1, q2, q3⟩ := SmallDiskStructure.mem_annulusChart_iff.1 c2
  have c4 : F.𝒟.chart y q = neckFactor A U w ((GluingProfile.exponential.par (τ w).1).at' x) z := by
    rw [neckFactor, ← c3, neckRead, ← annulusChart_proj q1 q2]; exact congrArg _ q3
  have c5 : F.𝒟.pt y (neckFactor A U w ((GluingProfile.exponential.par (τ w).1).at' x) z) = q := by rw [← c4, pt_chart q2.1]
  refine ⟨c1, ?_, by rw [c5]; exact q1, by rw [c5]; exact q3.symm⟩
  rw [← c4]; exact q2.2

end Neck

end SFT
