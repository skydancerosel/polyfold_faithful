import SFT.Building.MultiUniversal
import SFT.Building.MovingPoints
import SFT.Building.GluedMember

/-!
# Germs of isomorphisms between members of two families, with moved marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19 and Theorem 3.13; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10.

`F`, `F'` are families of surfaces of `α`, `α'`, and `χ : S_{o₀} → S'_{o₀'}` is an isomorphism of members, which is not assumed to preserve marked points. For every marked point `i` of `α'` let
`y_i ∈ S` be a point with `χ[y_i] = [i]`. It may lie in a disc of `F`.

* `ptPar`, `ptTau`: the surface `S_o` with the marked points `x`, also in the coordinates `(o, ξ)`.
* `PtGerm`, **`exists_ptGerm`**: the isomorphisms `φ_{o,x} : (S_o, x) → S'_{μ(o,x)}` near `(o₀, y)` with `φ_{o₀,y} = χ`.
* `PtGerm.apply_point`: `φ_{o,x}[x_i] = [i]`. `PtGerm.smoothIsoAt`, `PtGerm.contDiffAt_μ`: smooth dependence on `(o, ξ)`.
* `PtGerm.exists_startLift`: lifts of `χ`. `PtGerm.exists_inv_lift`: `φ_{o,x}⁻¹[q₀]` is smooth in `(o, ξ)`.
* **`PtGerm.eventually_compare`**: `φ_{o₀,x} = φ'_{o₀', Λ(x)} ∘ χ`, where `φ'` is the germ of `F'` for moved points and `Λ` a lift of `χ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

variable {L : Type} {α α' : MarkedSurface L}

/-! ## 1. Parameters -/

section Par

variable (F : LocalFamily α) {J : Type}

/-- **The surface `S_o` with the points `x`.** -/
def ptPar (o : F.O) (x : J → α.X.S) : DomainPar F.𝒟 J := (F.a o, ⟨F.𝔡.j o.1.2, F.agreesOn o⟩, x)

theorem smoothInto_ptPar {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {o : W → F.O} {x : W → J → α.X.S} {w₀ : W}
    (ho : ContDiffAt ℝ ∞ (fun w => (o w).1) w₀) (hx : ∀ i, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => x w i) w₀) :
    SmoothInto (fun w => ptPar F (o w) (x w)) w₀ :=
  ⟨contDiffAt_fst.comp w₀ ho, SmoothFamilyAt.comp (τ := fun w => (o w).1.2) (F.smoothJ (o w₀)) (contDiffAt_snd.comp w₀ ho), hx⟩

/-- The points with the coordinates `ξ_i` in the charts at `y_i`. -/
def ptOf (y : J → α.X.S) (ξ : J → E2) (i : J) : α.X.S := (chartAt E2 (y i)).symm (ξ i)

/-- The coordinates of `y`. -/
def ptZero (y : J → α.X.S) (i : J) : E2 := chartAt E2 (y i) (y i)

theorem ptOf_zero (y : J → α.X.S) : ptOf y (ptZero y) = y := funext fun i => (chartAt E2 (y i)).left_inv (mem_chart_source E2 _)

/-- The parameter `(o, x)` in the coordinates `(o, ξ)`. -/
def ptTau (y : J → α.X.S) (w : F.Param × (J → E2)) : DomainPar F.𝒟 J := ptPar F (optO F w.1) (ptOf y w.2)

theorem ptTau_zero (y : J → α.X.S) (o : F.O) : ptTau F y (o.1, ptZero y) = ptPar F o y :=
  congrArg₂ (ptPar F) (optO_eq F o.2) (ptOf_zero y)

theorem eventually_smoothInto_ptTau [Fintype J] (y : J → α.X.S) {w₀ : F.Param × (J → E2)} (h1 : w₀.1 ∈ F.O) (h2 : ∀ i, w₀.2 i ∈ (chartAt E2 (y i)).target) :
    ∀ᶠ w in 𝓝 w₀, SmoothInto (ptTau F y) w := by
  have a1 : ∀ᶠ w : F.Param × (J → E2) in 𝓝 w₀, w.1 ∈ F.O := continuousAt_fst.eventually (F.isOpen_O.mem_nhds h1)
  have a2 : ∀ᶠ w : F.Param × (J → E2) in 𝓝 w₀, ∀ i, w.2 i ∈ (chartAt E2 (y i)).target := eventually_all.2 fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually ((chartAt E2 (y i)).open_target.mem_nhds (h2 i))
  filter_upwards [a1.eventually_nhds, a2] with w b1 b2
  refine smoothInto_ptPar F ((contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := w)).congr_of_eventuallyEq (b1.mono fun w' h => optO_val F h)) fun i => ?_
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 (y i)).symm (w.2 i) := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞) (x := y i)).contMDiffAt
    ((chartAt E2 (y i)).open_target.mem_nhds (b2 i))
  have h4 : ContDiff ℝ ∞ fun w : F.Param × (J → E2) => w.2 i := (contDiff_pi.1 contDiff_id i).comp contDiff_snd
  exact ContMDiffAt.comp w h3 h4.contMDiff.contMDiffAt

theorem continuous_ptPar (o : F.O) : Continuous fun x : J → α.X.S => ptPar F o x := continuous_const.prodMk (continuous_const.prodMk continuous_id)

end Par

/-! ## 2. The germ -/

theorem image_three {A B C D B' : Type*} {f : C → D} {h : B → C} {k : A → B} {u : A → B'} {v : B' → D} {s : Set A} (e : ∀ i ∈ s, f (h (k i)) = v (u i)) :
    f '' (h '' (k '' s)) = v '' (u '' s) := by
  rw [image_image, image_image, image_image]
  exact image_congr e

variable {F : LocalFamily α} {F' : LocalFamily α'} {o₀ : F.O} {o₀' : F'.O}

/-- The points `y_i` are points of `S` over `χ⁻¹[i]`, not nodal. -/
structure IsStartPt (χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X) (y : α'.marks → α.X.S) : Prop where
  mem_dom : ∀ i, y i ∈ F.𝒟.dom (F.c .exponential o₀)
  not_nodal : ∀ i, y i ∉ nodalPts α.X
  apply : ∀ i, χ.φ (F.𝒟.proj (F.c .exponential o₀) (y i)) = F'.𝒟.proj (F'.c .exponential o₀') i.1

/-- Such points exist. -/
theorem exists_isStartPt (hα : α'.Admissible) (χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X) : ∃ y, IsStartPt χ y := by
  choose y h1 h2 h3 using fun i : α'.marks => exists_lift_of_iso (F' := F') χ (disjoint_left.1 hα.off_nodes i.2) (F'.marks_dom .exponential o₀' i.2)
  exact ⟨y, h1, h2, h3⟩

/-- **A germ of isomorphisms `φ_{o,x} : (S_o, x) → S'_{μ(o,x)}`** near `(o₀, y)` which is `χ` at `(o₀, y)`. -/
structure PtGerm (χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X) (y : α'.marks → α.X.S) where
  /-- the parameter of the target -/
  μ : DomainPar F.𝒟 α'.marks → F'.O
  /-- the isomorphisms -/
  φ : ∀ t : DomainPar F.𝒟 α'.marks, F.𝒟.Glued (GluingProfile.exponential.par t.1) → F'.𝒟.Glued (F'.c .exponential (μ t))
  smooth : ∀ᶠ t in 𝓝 (ptPar F o₀ y), IsSmoothGermAt .exponential (markLabel α') F' μ φ t
  start : μ (ptPar F o₀ y) = o₀'
  start_φ : ∀ ζ, ∀ q ∈ F'.𝒟.dom (F'.c .exponential o₀'), χ.φ ζ = F'.𝒟.proj (F'.c .exponential o₀') q →
    φ (ptPar F o₀ y) ζ = F'.𝒟.proj (F'.c .exponential (μ (ptPar F o₀ y))) q

/-- **The germ exists**, if `F'` is uniformizing. -/
theorem exists_ptGerm (h' : IsUniformizing .exponential F') {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S} (hy : IsStartPt χ y) :
    Nonempty (PtGerm χ y) := by
  have : Finite α'.marks := h'.adm.finite
  have hg : GoodPoints .exponential (ptPar F o₀ y) := ⟨hy.mem_dom, hy.not_nodal, fun i j hij => Subtype.ext (MarkedSurface.injOn_marks (c := F'.c .exponential o₀') F'.off_marks i.2 j.2
    ((hy.apply i).symm.trans ((congrArg χ.φ hij).trans (hy.apply j))))⟩
  have hm : ∀ l, χ.φ '' (F.𝒟.proj (F.c .exponential o₀) '' (y '' {i | markLabel α' i = l})) = F'.𝒟.proj (F'.c .exponential o₀') '' α'.P l := fun l => by
    rw [← image_markLabel h'.adm l]
    exact image_three fun i _ => hy.apply i
  obtain ⟨μ, φ, h1, h2, h3⟩ := theorem_2_19 L _ _ h' α.X F.𝒟 α'.marks (markLabel α') (ptPar F o₀ y) hg o₀' ⟨χ, hm⟩
  exact ⟨⟨μ, φ, h3, h1, h2⟩⟩

namespace PtGerm

variable {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S} (g : PtGerm χ y)

/-- The inverse isomorphisms. -/
def inv (t : DomainPar F.𝒟 α'.marks) : F'.𝒟.Glued (F'.c .exponential (g.μ t)) → F.𝒟.Glued (GluingProfile.exponential.par t.1) := invFam g.φ t

theorem _root_.SFT.leftInverse_invFam_of_iso {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {J : Type} {ℓ : J → L} {μ : DomainPar 𝒟' J → F'.O}
    {f : ∀ t : DomainPar 𝒟' J, 𝒟'.Glued (GluingProfile.exponential.par t.1) → F'.𝒟.Glued (F'.c .exponential (μ t))} {t : DomainPar 𝒟' J}
    (h : IsSmoothGermAt .exponential ℓ F' μ f t) : (∀ ζ, invFam f t (f t ζ) = ζ) ∧ ∀ ζ, f t (invFam f t ζ) = ζ := by
  obtain ⟨χ, hχ⟩ := h.iso
  have h1 : Injective (f t) := fun x y hxy => χ.φ.injective ((hχ x).trans (hxy.trans (hχ y).symm))
  have h2 : Surjective (f t) := fun y => by obtain ⟨x, hx⟩ := χ.φ.surjective y; exact ⟨x, (hχ x).symm.trans hx⟩
  exact ⟨leftInverse_invFun h1, rightInverse_invFun h2⟩

theorem inv_apply {t : DomainPar F.𝒟 α'.marks} (h : IsSmoothGermAt .exponential (markLabel α') F' g.μ g.φ t) : (∀ ζ, g.inv t (g.φ t ζ) = ζ) ∧ ∀ ζ, g.φ t (g.inv t ζ) = ζ :=
  leftInverse_invFam_of_iso h

/-- The values of `χ` from the values of the germ at `(o₀, y)`. -/
theorem start_φ' {ζ : F.𝒟.Glued (F.c .exponential o₀)} {q : α'.X.S} (hq : q ∈ F'.𝒟.dom (F'.c .exponential (g.μ (ptPar F o₀ y))))
    (h : g.φ (ptPar F o₀ y) ζ = F'.𝒟.proj (F'.c .exponential (g.μ (ptPar F o₀ y))) q) : q ∈ F'.𝒟.dom (F'.c .exponential o₀') ∧ χ.φ ζ = F'.𝒟.proj (F'.c .exponential o₀') q := by
  obtain ⟨q', a1, a2⟩ := GluingRel.exists_rep (G := F'.𝒟.plumb (F'.c .exponential o₀')) (χ.φ ζ)
  have a3 := (g.start_φ ζ q' a1 a2.symm).symm.trans h
  have key : ∀ o : F'.O, o = o₀' → q ∈ F'.𝒟.dom (F'.c .exponential o) → F'.𝒟.proj (F'.c .exponential o) q' = F'.𝒟.proj (F'.c .exponential o) q →
      q ∈ F'.𝒟.dom (F'.c .exponential o₀') ∧ F'.𝒟.proj (F'.c .exponential o₀') q' = F'.𝒟.proj (F'.c .exponential o₀') q := by
    rintro _ rfl b1 b2; exact ⟨b1, b2⟩
  obtain ⟨b1, b2⟩ := key _ g.start hq a3
  exact ⟨b1, a2.symm.trans b2⟩

/-- **The germ is a smooth family of isomorphisms** in every smooth family of parameters. -/
theorem smoothIsoAt_of {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {τ : W → DomainPar F.𝒟 α'.marks} {w₀ : W}
    (h0 : ∀ᶠ t in 𝓝 (τ w₀), IsSmoothGermAt .exponential (markLabel α') F' g.μ g.φ t) (hτ : ∀ᶠ w in 𝓝 w₀, SmoothInto τ w) :
    SmoothIsoAt F.𝒟 F'.𝒟 id (fun w => (τ w).1) (fun w => F'.a (g.μ (τ w))) (fun w => g.φ (τ w)) (fun w => g.inv (τ w)) w₀ :=
  IsSmoothGermAt.smoothIsoAt h0 rfl hτ

section Coord

variable [Fintype α'.marks]

theorem eventually_smoothInto (y : α'.marks → α.X.S) (o₀ : F.O) : ∀ᶠ w in 𝓝 (o₀.1, ptZero y), SmoothInto (ptTau F y) w :=
  eventually_smoothInto_ptTau F y o₀.2 fun i => mem_chart_target E2 (y i)

theorem tendsto_ptTau (y : α'.marks → α.X.S) (o₀ : F.O) : Tendsto (ptTau F y) (𝓝 (o₀.1, ptZero y)) (𝓝 (ptPar F o₀ y)) :=
  ptTau_zero F y o₀ ▸ (eventually_smoothInto y o₀).self_of_nhds.continuousAt

/-- The parameters of the necks. -/
theorem tendsto_par (y : α'.marks → α.X.S) (o₀ : F.O) :
    Tendsto (fun w => GluingProfile.exponential.par (ptTau F y w).1) (𝓝 (o₀.1, ptZero y)) (𝓝 (F.c .exponential o₀)) := by
  have h3 : Tendsto (fun t : DomainPar F.𝒟 α'.marks => GluingProfile.exponential.par t.1) (𝓝 (ptPar F o₀ y)) (𝓝 (F.c .exponential o₀)) :=
    (GluingProfile.exponential.continuous_par.comp continuous_fst).continuousAt
  exact h3.comp (tendsto_ptTau y o₀)

/-- The germ in the coordinates `(o, ξ)`. -/
theorem eventually_smooth : ∀ᶠ w in 𝓝 (o₀.1, ptZero y), IsSmoothGermAt .exponential (markLabel α') F' g.μ g.φ (ptTau F y w) := (tendsto_ptTau y o₀).eventually g.smooth

/-- **`φ_{o,x}` and the inverses are smooth in `(o, ξ)`.** -/
theorem smoothIsoAt : ∀ᶠ w in 𝓝 (o₀.1, ptZero y), SmoothIsoAt F.𝒟 F'.𝒟 id (fun w => (ptTau F y w).1) (fun w => F'.a (g.μ (ptTau F y w))) (fun w => g.φ (ptTau F y w))
    (fun w => g.inv (ptTau F y w)) w := by
  filter_upwards [(eventually_smoothInto y o₀).eventually_nhds, (tendsto_ptTau y o₀).eventually g.smooth.eventually_nhds] with w a1 a2 using g.smoothIsoAt_of a2 a1

/-- **`μ(o, x)` is smooth in `(o, ξ)`.** -/
theorem contDiffAt_μ : ∀ᶠ w in 𝓝 (o₀.1, ptZero y), ContDiffAt ℝ ∞ (fun w => (g.μ (ptTau F y w)).1) w := by
  filter_upwards [eventually_smoothInto y o₀, g.eventually_smooth] with w a1 a2 using (a2.smooth _ _ w rfl a1).1

include g in
/-- **Lifts of `χ`** near a point `p₀` which is not nodal, with a given value. -/
theorem exists_startLift {p₀ : α.X.S} (hp : p₀ ∈ F.𝒟.dom (F.c .exponential o₀)) (hn : p₀ ∉ nodalPts α.X) {q₀ : α'.X.S} (hq : q₀ ∈ F'.𝒟.dom (F'.c .exponential o₀'))
    (h : χ.φ (F.𝒟.proj (F.c .exponential o₀) p₀) = F'.𝒟.proj (F'.c .exponential o₀') q₀) :
    ∃ Λ : α.X.S → α'.X.S, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Λ p₀ ∧ Λ p₀ = q₀ ∧
      ∀ᶠ p in 𝓝 p₀, Λ p ∈ F'.𝒟.dom (F'.c .exponential o₀') ∧ F'.𝒟.proj (F'.c .exponential o₀') (Λ p) = χ.φ (F.𝒟.proj (F.c .exponential o₀) p) := by
  have h1 := eventually_smoothInto (α' := α') y o₀
  have h2 := g.eventually_smooth.self_of_nhds.smooth _ _ (o₀.1, ptZero y) rfl h1.self_of_nhds
  have e0 := ptTau_zero F y o₀
  -- everything at the parameter `(o₀, y)`
  have key : ∀ t : DomainPar F.𝒟 α'.marks, t = ptPar F o₀ y → p₀ ∈ F.𝒟.dom (GluingProfile.exponential.par t.1) ∧ q₀ ∈ F'.𝒟.dom (F'.c .exponential (g.μ t)) ∧
      F'.𝒟.proj (F'.c .exponential (g.μ t)) q₀ = g.φ t (F.𝒟.proj (GluingProfile.exponential.par t.1) p₀) := by
    rintro _ rfl
    refine ⟨hp, ?_, (g.start_φ _ q₀ hq h).symm⟩
    rw [g.start]; exact hq
  have key' : ∀ t : DomainPar F.𝒟 α'.marks, t = ptPar F o₀ y → ∀ p q, (q ∈ F'.𝒟.dom (F'.c .exponential (g.μ t)) ∧
      F'.𝒟.proj (F'.c .exponential (g.μ t)) q = g.φ t (F.𝒟.proj (GluingProfile.exponential.par t.1) p)) →
      q ∈ F'.𝒟.dom (F'.c .exponential o₀') ∧ F'.𝒟.proj (F'.c .exponential o₀') q = χ.φ (F.𝒟.proj (F.c .exponential o₀) p) := by
    rintro _ rfl p q ⟨b1, b2⟩
    obtain ⟨c1, c2⟩ := g.start_φ' b1 b2.symm
    exact ⟨c1, c2.symm⟩
  obtain ⟨b1, b2, b3⟩ := key _ e0
  have hpar : SmoothPar id (fun w => F'.c .exponential (g.μ (ptTau F y w))) (o₀.1, ptZero y) := by
    refine SmoothGluingPar.par (κ := .exponential) (a := fun w => F'.a (g.μ (ptTau F y w))) ?_
    exact ⟨fun w => (g.μ (ptTau F y w)).1.1, contDiffAt_fst.comp _ h2.1, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨Φ, c1, c2, c3⟩ := h2.2.exists_lift continuousAt_id hpar b1 hn b2 b3
  have hι : ContMDiffAt 𝓘(ℝ, E2) (𝓘(ℝ, F.Param × (α'.marks → E2)).prod 𝓘(ℝ, E2)) ∞ (fun p : α.X.S => ((o₀.1, ptZero y), p)) p₀ := contMDiffAt_const.prodMk contMDiffAt_id
  refine ⟨fun p => Φ ((o₀.1, ptZero y), p), ContMDiffAt.comp p₀ c1 hι, c2, ?_⟩
  exact (hι.continuousAt.eventually c3).mono fun p hp => key' _ e0 p _ hp

/-- The derivative of a lift of `χ` is injective. -/
theorem injective_mfderiv_startLift {p₀ : α.X.S} (hp : p₀ ∈ F.𝒟.dom (F.c .exponential o₀)) {Λ : α.X.S → α'.X.S} (h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Λ p₀)
    (h2 : ∀ᶠ p in 𝓝 p₀, Λ p ∈ F'.𝒟.dom (F'.c .exponential o₀') ∧ F'.𝒟.proj (F'.c .exponential o₀') (Λ p) = χ.φ (F.𝒟.proj (F.c .exponential o₀) p)) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Λ p₀) :=
  SmallDiskStructure.injective_mfderiv_lift (g := χ.φ) hp (χ.φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (χ.φ.mfderivToContinuousLinearEquiv (by simp) _).injective (h1.mdifferentiableAt (by simp))
    h2.self_of_nhds.1 (h2.mono fun _ h => h.2)

/-- **`φ_{o,x}⁻¹[q₀]` is smooth in `(o, ξ)`**, for `q₀` off the discs of `F'`: it is the class of `Φ(o, ξ) ∈ S`. -/
theorem exists_inv_lift {q₀ : α'.X.S} (hq : q₀ ∉ F'.𝒟.union) : ∃ Φ : F.Param × (α'.marks → E2) → α.X.S,
    (∀ᶠ w in 𝓝 (o₀.1, ptZero y), ContMDiffAt 𝓘(ℝ, F.Param × (α'.marks → E2)) 𝓘(ℝ, E2) ∞ Φ w) ∧ Φ (o₀.1, ptZero y) ∉ nodalPts α.X ∧
    ∀ᶠ w in 𝓝 (o₀.1, ptZero y), Φ w ∈ F.𝒟.dom (GluingProfile.exponential.par (ptTau F y w).1) ∧
      F.𝒟.proj (GluingProfile.exponential.par (ptTau F y w).1) (Φ w) = g.inv (ptTau F y w) (F'.𝒟.proj (F'.c .exponential (g.μ (ptTau F y w))) q₀) := by
  obtain ⟨Φ, a1, a2, a3⟩ := g.smoothIsoAt.self_of_nhds.lifts' q₀ (mem_dom_of_not_mem fun x hx => hq (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩))
    fun hn => hq (mem_union.2 ⟨⟨q₀, hn⟩, self_mem_cdisk ⟨q₀, hn⟩ zero_le_one⟩)
  have hι : ContMDiff 𝓘(ℝ, F.Param × (α'.marks → E2)) (𝓘(ℝ, F.Param × (α'.marks → E2)).prod 𝓘(ℝ, E2)) ∞ fun w : F.Param × (α'.marks → E2) => (w, q₀) :=
    contMDiff_id.prodMk contMDiff_const
  have hc := hι.continuous.continuousAt (x := (o₀.1, ptZero y))
  exact ⟨fun w => Φ (w, q₀), (hc.eventually a1).mono fun w h => ContMDiffAt.comp w h hι.contMDiffAt, a2, hc.eventually a3⟩

end Coord

/-- **`φ_{o,x}[x_i] = [i]`** for `(o, x)` near `(o₀, y)`. -/
theorem apply_point [Finite α'.marks] (hy : IsStartPt χ y) : ∀ᶠ t in 𝓝 (ptPar F o₀ y), ∀ i,
    g.φ t (F.𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i)) = F'.𝒟.proj (F'.c .exponential (g.μ t)) i.1 := by
  refine eventually_all.2 fun i => ?_
  have hiu : i.1 ∉ F'.𝒟.union := fun h => disjoint_left.1 F'.off_marks h i.2
  obtain ⟨Φ, a1, a2, a3⟩ := g.smooth.self_of_nhds.coreContinuousAt (y i) (hy.mem_dom i) (hy.not_nodal i)
  have key : ∀ {c : PlumbingPar α'.X} {p q : α'.X.S}, p ∉ F'.𝒟.union → p ∈ F'.𝒟.dom c → q ∈ F'.𝒟.dom c → F'.𝒟.proj c p = F'.𝒟.proj c q → p = q := fun hp hpd hqd h => by
    rcases (proj_eq_iff hpd hqd).1 h with h | ⟨x, h⟩
    · exact h
    · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) hp
  have b0 : Φ (ptPar F o₀ y, y i) = i.1 := by
    obtain ⟨b1, b2⟩ := a3.self_of_nhds
    refine (key hiu (F'.marks_dom .exponential _ i.2) b1 ?_).symm
    exact (b2.trans (g.start_φ _ i.1 (F'.marks_dom .exponential _ i.2) (hy.apply i))).symm
  have hι : ContinuousAt (fun t : DomainPar F.𝒟 α'.marks => (t, t.2.2 i)) (ptPar F o₀ y) :=
    continuousAt_id.prodMk ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt
  have hΦ : ContinuousAt (fun t : DomainPar F.𝒟 α'.marks => Φ (t, t.2.2 i)) (ptPar F o₀ y) := ContinuousAt.comp (f := fun t : DomainPar F.𝒟 α'.marks => (t, t.2.2 i)) a1 hι
  have hN : F'.𝒟.unionᶜ ∩ (α'.marks \ {i.1})ᶜ ∈ 𝓝 (Φ (ptPar F o₀ y, (ptPar F o₀ y).2.2 i)) := by
    change _ ∈ 𝓝 (Φ (ptPar F o₀ y, y i))
    rw [b0]
    exact inter_mem (isClosed_union.isOpen_compl.mem_nhds hiu) ((((toFinite α'.marks).subset sdiff_subset).isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [hΦ.eventually hN, hι.eventually a3, g.smooth] with t c1 c2 c3
  obtain ⟨χ', hχ⟩ := c3.iso
  have c4 : g.φ t (F.𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i)) ∈ (F'.surf .exponential (g.μ t)).P (markLabel α' i) := by
    have d1 : F.𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i) ∈ (domSurf .exponential (markLabel α') t).P (markLabel α' i) :=
      mem_image_of_mem _ (mem_image_of_mem _ rfl)
    have d2 := (χ'.2 (markLabel α' i)).subset (mem_image_of_mem _ d1)
    exact (hχ _) ▸ d2
  obtain ⟨m, hm, c5⟩ := c4
  have hm' : m ∈ α'.marks := mem_iUnion_of_mem _ hm
  have c6 : Φ (t, t.2.2 i) = m := key c1.1 c2.1 (F'.marks_dom .exponential _ hm') (c2.2.trans c5.symm)
  have c7 : m = i.1 := by
    by_contra hne
    exact c1.2 (c6 ▸ ⟨hm', hne⟩)
  exact c5.symm.trans (congrArg _ c7)

/-! ## 3. Comparison with the germ of `F'` -/

/-- **`φ_{o₀,x} = φ'_{o₀',x'} ∘ χ`** for `x` near `y`, where `x'_i = Λ_i(x_i)` and `Λ_i` is a lift of `χ` near `y_i`. -/
theorem eventually_compare [Fintype α'.marks] (h' : IsUniformizing .exponential F') (g' : MovingGerm F')
    (hg : ∀ᶠ t in 𝓝 (F'.toDomainPar o₀'), IsSmoothGermAt .exponential (markLabel α') F' g'.μ g'.φ t)
    (hid : g'.μ (F'.toDomainPar o₀') = o₀' ∧ ∀ p ∈ F'.𝒟.dom (F'.c .exponential o₀'),
      g'.φ (F'.toDomainPar o₀') (F'.𝒟.proj (F'.c .exponential o₀') p) = F'.𝒟.proj (F'.c .exponential (g'.μ (F'.toDomainPar o₀'))) p)
    {Λ : α'.marks → α.X.S → α'.X.S} (h1 : ∀ i, ContinuousAt (Λ i) (y i)) (h2 : ∀ i, Λ i (y i) = i.1)
    (h3 : ∀ i, ∀ᶠ p in 𝓝 (y i), Λ i p ∈ F'.𝒟.dom (F'.c .exponential o₀') ∧ F'.𝒟.proj (F'.c .exponential o₀') (Λ i p) = χ.φ (F.𝒟.proj (F.c .exponential o₀) p)) :
    ∀ᶠ x in 𝓝 y, g'.μ (movePar F' o₀' fun i => Λ i (x i)) = g.μ (ptPar F o₀ x) ∧ ∀ q ∈ F'.𝒟.dom (F'.c .exponential (g.μ (ptPar F o₀ x))),
      χ.φ (g.inv (ptPar F o₀ x) (F'.𝒟.proj (F'.c .exponential (g.μ (ptPar F o₀ x))) q)) =
        g'.inv (movePar F' o₀' fun i => Λ i (x i)) (F'.𝒟.proj (F'.c .exponential (g'.μ (movePar F' o₀' fun i => Λ i (x i)))) q) := by
  have hs1 : ContinuousAt (fun x : α'.marks → α.X.S => ptPar F o₀ x) y := (continuous_ptPar F o₀).continuousAt
  have hs2 : ContinuousAt (fun x : α'.marks → α.X.S => movePar F' o₀' fun i => Λ i (x i)) y :=
    continuousAt_const.prodMk (continuousAt_const.prodMk (continuousAt_pi.2 fun i => ContinuousAt.comp (f := fun x : α'.marks → α.X.S => x i) (h1 i) (continuous_apply i).continuousAt))
  have e2 : (movePar F' o₀' fun i => Λ i (y i)) = F'.toDomainPar o₀' := (congrArg (movePar F' o₀') (funext h2)).trans (movePar_val F' o₀')
  have hg' : ∀ᶠ t in 𝓝 (movePar F' o₀' fun i => Λ i (y i)), IsSmoothGermAt .exponential (markLabel α') F' g'.μ g'.φ t := e2 ▸ hg
  have hχ : CoreContinuousAt F.𝒟 F'.𝒟 (fun _ : α'.marks → α.X.S => F.c .exponential o₀) (fun _ => F'.c .exponential o₀') (fun _ => χ.φ) y := fun p₀ hp hn => by
    obtain ⟨q₀, a1, a2⟩ := GluingRel.exists_rep (G := F'.𝒟.plumb (F'.c .exponential o₀')) (χ.φ (F.𝒟.proj (F.c .exponential o₀) p₀))
    obtain ⟨Λ', b1, b2, b3⟩ := g.exists_startLift hp hn a1 a2.symm
    have ht : Tendsto (fun z : (α'.marks → α.X.S) × α.X.S => z.2) (𝓝 (y, p₀)) (𝓝 p₀) := continuousAt_snd
    refine ⟨fun z => Λ' z.2, ContinuousAt.comp (f := fun z : (α'.marks → α.X.S) × α.X.S => z.2) b1.continuousAt continuousAt_snd, ?_, ht.eventually b3⟩
    intro h
    change Λ' p₀ ∈ _ at h
    have c1 : F'.𝒟.proj (F'.c .exponential o₀') (Λ' p₀) ∈ nodalPts (F'.surf .exponential o₀').X :=
      (mem_nodalPts_glueC (F'.agreesOn o₀')).2 ⟨⟨_, h⟩, (nodal_mem_dom_iff ⟨_, h⟩).1 b3.self_of_nhds.1, rfl⟩
    have c2 := (nodalMap χ.symm ⟨_, c1⟩).2
    rw [nodalMap_coe] at c2
    have c3 : χ.symm.φ (F'.𝒟.proj (F'.c .exponential o₀') (Λ' p₀)) = F.𝒟.proj (F.c .exponential o₀) p₀ := (congrArg χ.symm.φ b3.self_of_nhds.2).trans (χ.symm_apply_apply _)
    rw [c3] at c2
    obtain ⟨z, h0, hz⟩ := (mem_nodalPts_glueC (F.agreesOn o₀)).1 c2
    exact hn ((proj_nodal_eq_iff h0 hp).1 hz ▸ z.2)
  have hrel : ∀ᶠ x : α'.marks → α.X.S in 𝓝 y, ∀ i, F'.𝒟.proj (F'.c .exponential o₀') (Λ i (x i)) = χ.φ (F.𝒟.proj (F.c .exponential o₀) (x i)) :=
    eventually_all.2 fun i => ((continuous_apply i).continuousAt.eventually (h3 i)).mono fun x h => h.2
  have key := h'.germ_unique (T := α'.marks → α.X.S) (t₀ := y) (𝒟' := F.𝒟) (c' := fun _ => F.c .exponential o₀) (μ := fun x => g.μ (ptPar F o₀ x))
    (μ' := fun x : α'.marks → α.X.S => g'.μ (movePar F' o₀' fun i => Λ i (x i))) (f := fun x => g.φ (ptPar F o₀ x)) (f' := fun (x : α'.marks → α.X.S) ζ => g'.φ (movePar F' o₀' fun i => Λ i (x i)) (χ.φ ζ))
    (ContinuousAt.comp (g := g.μ) g.smooth.self_of_nhds.continuousAt hs1) (ContinuousAt.comp (g := g'.μ) hg'.self_of_nhds.continuousAt hs2)
    (g.smooth.self_of_nhds.coreContinuousAt.pullback (s := fun x => ptPar F o₀ x) hs1)
    ((hg'.self_of_nhds.coreContinuousAt.pullback (s := fun x : α'.marks → α.X.S => movePar F' o₀' fun i => Λ i (x i)) hs2).comp hχ) (by
      filter_upwards [hs1.eventually g.smooth, hs2.eventually hg', hrel] with x a1 a2 a3
      obtain ⟨ψ₁, b1⟩ := a1.iso
      obtain ⟨ψ₂, b2⟩ := a2.iso
      have hm : ∀ l, χ.φ '' (F.𝒟.proj (F.c .exponential o₀) '' (x '' {i | markLabel α' i = l})) =
          F'.𝒟.proj (F'.c .exponential o₀') '' ((fun i => Λ i (x i)) '' {i | markLabel α' i = l}) := fun l => image_three fun i _ => (a3 i).symm
      let ψ₃ : MarkedSurface.Iso (domSurf .exponential (markLabel α') (ptPar F o₀ x)) (domSurf .exponential (markLabel α') (movePar F' o₀' fun i => Λ i (x i))) := ⟨χ, hm⟩
      refine ⟨ψ₁.symm.trans (ψ₃.trans ψ₂), fun ζ => ?_⟩
      refine (congrArg (fun z => ψ₂.φ (χ.φ z)) ?_).trans (b2 _)
      exact (congrArg ψ₁.symm.φ (b1 ζ).symm).trans (ψ₁.symm_apply_apply ζ)) fun p hp => by
      have hpd : ∀ c, p ∈ F'.𝒟.dom c := fun c => mem_dom_of_not_mem fun x hx => hp (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
      obtain ⟨p', a1, a2, a3⟩ := exists_lift_of_iso (F' := F') χ (fun hn => hp (mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩)) (hpd _)
      refine ⟨p', a1, a2, g.start_φ _ p (hpd _) a3, ?_⟩
      have a4 : ∀ t : DomainPar F'.𝒟 α'.marks, t = F'.toDomainPar o₀' → ∀ ht : t.1 = F'.a o₀', ∀ ζ : F'.𝒟.Glued (GluingProfile.exponential.par t.1), HEq ζ (F'.𝒟.proj (F'.c .exponential o₀') p) →
          g'.φ t ζ = F'.𝒟.proj (F'.c .exponential (g'.μ t)) p := by
        rintro _ rfl _ ζ h
        rw [eq_of_heq h]
        exact hid.2 p (hpd _)
      exact a4 _ e2 rfl _ (heq_of_eq a3)
  filter_upwards [key, hs1.eventually g.smooth, hs2.eventually hg'] with x a1 a2 a3
  refine ⟨a1.1, fun q hq => ?_⟩
  have b1 := a1.2 (g.inv (ptPar F o₀ x) (F'.𝒟.proj (F'.c .exponential (g.μ (ptPar F o₀ x))) q)) q hq ((g.inv_apply a2).2 _)
  exact ((leftInverse_invFam_of_iso a3).1 _).symm.trans (congrArg (g'.inv _) b1)

end PtGerm

end SFT
