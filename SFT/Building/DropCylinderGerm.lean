import SFT.Building.DropCylinderFamily

/-!
# Removing trivial cylinders, 3: arbitrary families of surfaces

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6.

`SFT/Building/DropCylinderFamily.lean` treats the surfaces of a uniformizing family. A piece of a building near `p` lies on a part of the domain only: the domain is cut at the interface pairs which are not glued, and the restriction of the deformations
of the whole domain to a part is in general not a uniformizing family of the part. So the statement is needed for all parameters `t = (b, k, σ)`: gluing parameters `b`, almost complex structures `k` which agree with the given one on the
discs, and positions `σ` of the marked points.

* `centrePar 𝒟`: the parameter `(0, j, M)` of the surface `α` itself.
* `DropGerm κ 𝒟 A`: a universal family `F'` for the logarithmic profile, whose centre is the stabilization of `α` without the points of `A`, a map `μ` from the parameters `t` near `(0, j, M)` to the parameters of `F'`, and maps `E_t`, such that
  `F'_{μ(t)}` is the stabilization of the surface with the parameter `t` without the points of `A`. The map `μ` is continuous, and along every smooth finite-dimensional family of parameters it is `C^∞` and the maps `E_t` depend continuously on the
  parameter off the nodal points.
* **`exists_dropGerm`**, **`exists_dropGerm_exponential`**: the germ exists if `2 g + m ≥ 3` for the points which are left.
* **`DropGerm.tendsto`**: if parameters `t_n` converge to `(0, j, M)`, then the parameters of the stabilizations converge to `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace SFT

open GWMemoir GWMemoir.General GWMemoir.General.MarkedSurface GWMemoir.General.SmallDiskStructure

variable {L : Type}

/-! ## 1. Inverse germs -/

section Inverse

variable {κ : GluingProfile} {β : MarkedSurface L} {F : LocalFamily β} {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type} {ℓ : I → L} {μ : DomainPar 𝒟' I → F.O}
  {f : ∀ t : DomainPar 𝒟' I, 𝒟'.Glued (κ.par t.1) → F.𝒟.Glued (F.c κ (μ t))} {g : ∀ t : DomainPar 𝒟' I, F.𝒟.Glued (F.c κ (μ t)) → 𝒟'.Glued (κ.par t.1)}

/-- **The inverse isomorphisms depend continuously on the parameter** along a smooth family. -/
theorem coreContinuousAt_inv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {τ : W → DomainPar 𝒟' I} {w₀ : W}
    (h : IsSmoothGermAt κ ℓ F μ f (τ w₀)) (hτ : SmoothInto τ w₀) (hg : ∀ᶠ t in 𝓝 (τ w₀), ∀ ζ, g t (f t ζ) = ζ) :
    CoreContinuousAt F.𝒟 𝒟' (fun w => F.c κ (μ (τ w))) (fun w => κ.par (τ w).1) (fun w => g (τ w)) w₀ := by
  obtain ⟨φ, hφ⟩ := h.iso
  obtain ⟨h1, h2⟩ := h.smooth W τ w₀ rfl hτ
  have hcτ : ContinuousAt τ w₀ := hτ.continuousAt
  have hc : SmoothPar (id : W → W) (fun w => F.c κ (μ (τ w))) w₀ := by
    obtain ⟨C, hC, hCe⟩ := F.smoothPar κ (μ (τ w₀))
    refine ⟨fun w => C (μ (τ w)).1, ContDiffAt.comp w₀ (g := C) hC h1, ?_⟩
    exact (ContinuousAt.comp (g := μ) h.continuousAt hcτ).eventually hCe
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc1 : ContinuousAt (fun w => κ.par (τ w).1) w₀ :=
    ContinuousAt.comp (g := fun t : DomainPar 𝒟' I => κ.par t.1) (κ.continuous_par.comp continuous_fst).continuousAt hcτ
  refine (h2.inv continuousAt_id hc1 hc φ.φ (fun ζ => (hφ ζ).symm) (fun p hp hn => ?_) (hcτ.eventually hg)).coreContinuousAt continuousAt_id
  have h4 : 𝒟'.proj (κ.par (τ w₀).1) p ∈ nodalPts (domSurf κ ℓ (τ w₀)).X :=
    (mem_nodalPts_glueC (τ w₀).2.1.2).2 ⟨⟨p, hn⟩, (nodal_mem_dom_iff ⟨p, hn⟩).1 hp, rfl⟩
  have h5 := (nodalMap φ.1 ⟨_, h4⟩).2
  obtain ⟨y, h0, hy⟩ := (mem_nodalPts_glueC (F.agreesOn (μ (τ w₀)))).1 h5
  exact ⟨y.1, (nodal_mem_dom_iff y).2 h0, y.2, hy.trans (hφ _)⟩

/-- The inverses map nodal points to nodal points. -/
theorem isNode_inv {t : DomainPar 𝒟' I} (h : IsSmoothGermAt κ ℓ F μ f t) (hg : ∀ ζ, g t (f t ζ) = ζ) {ζ : F.𝒟.Glued (F.c κ (μ t))}
    (hζ : IsNode F.𝒟 (F.c κ (μ t)) ζ) : IsNode 𝒟' (κ.par t.1) (g t ζ) := by
  obtain ⟨φ, hφ⟩ := h.iso
  have h4 : ζ ∈ nodalPts (F.surf κ (μ t)).X := (mem_nodalPts_glueC (F.agreesOn (μ t))).2 hζ
  have h5 := (nodalMap φ.symm.1 ⟨_, h4⟩).2
  have h6 : g t ζ = φ.symm.φ ζ := by
    have h7 : f t (φ.symm.φ ζ) = ζ := (hφ _).symm.trans (φ.apply_symm_apply ζ)
    exact (congrArg (g t) h7.symm).trans (hg _)
  rw [h6]
  exact (mem_nodalPts_glueC t.2.1.2).1 h5

end Inverse

/-! ## 2. The parameter of the centre -/

variable {α : MarkedSurface L}

/-- **The parameter `(0, j, M)`** of the surface `α`. -/
def centrePar (𝒟 : SmallDiskStructure α.X) : DomainPar 𝒟 α.marks := (0, ⟨α.X.j, fun _ _ _ => rfl⟩, Subtype.val)

/-- **The surface with the parameter `t`**, with every marked point as its own label. -/
abbrev parSurf (κ : GluingProfile) {𝒟 : SmallDiskStructure α.X} (t : DomainPar 𝒟 α.marks) : MarkedSurface α.marks := domSurf κ id t

private theorem par_centre (κ : GluingProfile) (x : nodalPts α.X) : (κ.par (0 : GluingPar α.X)).at' x = 0 := by rw [κ.par_zero]; rfl

private theorem mem_dom_centre (κ : GluingProfile) (𝒟 : SmallDiskStructure α.X) (p : α.X.S) : p ∈ 𝒟.dom (κ.par (0 : GluingPar α.X)) := fun x h => absurd (par_centre κ x) h

theorem goodPoints_centrePar (κ : GluingProfile) (hα : α.Admissible) (𝒟 : SmallDiskStructure α.X) : GoodPoints κ (centrePar 𝒟) :=
  ⟨fun _ => mem_dom_centre κ 𝒟 _, fun i => disjoint_left.1 hα.off_nodes i.2, fun _ _ h => Subtype.ext
    (((SmallDiskStructure.proj_eq_iff (mem_dom_centre κ 𝒟 _) (mem_dom_centre κ 𝒟 _)).1 h).resolve_right fun ⟨x, hx⟩ => hx.1 (par_centre κ x))⟩

/-- The surface of the parameter `(0, j, M)` is `α`. -/
theorem nonempty_iso_centrePar (κ : GluingProfile) (𝒟 : SmallDiskStructure α.X) : Nonempty (MarkedSurface.Iso (parSurf κ (centrePar 𝒟)) (pointed α)) := by
  have h0 := par_centre (α := α) κ
  have hd := mem_dom_centre κ 𝒟
  obtain ⟨Φ, hΦ⟩ := exists_gluedIso (𝒟 := 𝒟) (c := κ.par (0 : GluingPar α.X)) (k := α.X.j) (Y := α.X) (P := fun p => p)
    (fun _ _ _ => rfl) (fun p _ => (isHolEmb_iso (NodalSurface.Iso.refl α.X)).hol p) (fun p => ⟨p, hd p, rfl⟩)
    (fun p _ q _ => ⟨Or.inl, fun h => h.resolve_right fun ⟨x, hx⟩ => hx.1 (h0 x)⟩) (fun i => i.elim0) (fun e => by
      constructor
      · intro he
        induction e with
        | h a b =>
          exact ⟨⟨a, _, he, Sym2.mem_mk_left _ _⟩, h0 _, (eq_nodeOf (x := ⟨a, _, he, Sym2.mem_mk_left _ _⟩) he
            (Sym2.mem_mk_left _ _)).trans (nodeOf_eq _)⟩
      · rintro ⟨x, -, rfl⟩; exact pair_mem x)
  refine ⟨⟨Φ, fun z => ?_⟩⟩
  change Φ.φ '' (𝒟.proj _ '' (Subtype.val '' {i : α.marks | i = z})) = {z.1}
  rw [image_image, ofPred_eq_eq_singleton, image_singleton, image_singleton]
  exact congrArg singleton (hΦ z.1 (hd z.1))

/-! ## 3. The germ -/

/-- **The stabilizations of all surfaces near `α` without the points of `A`.** `F'` is a universal family for the logarithmic profile, `μ` maps the parameters `t = (b, k, σ)` near `(0, j, M)` to its parameters, and `F'_{μ(t)}` is, with the
inclusion `E_t`, the stabilization of the surface with the parameter `t` without the points of `A`. The surfaces are glued with the profile `κ`. -/
structure DropGerm (κ : GluingProfile) (𝒟 : SmallDiskStructure α.X) (A : Set α.X.S) where
  γ : MarkedSurface α.marks
  F' : LocalFamily γ
  universal : IsUniversalFamily .logarithmic F'
  μ : DomainPar 𝒟 α.marks → F'.O
  E : ∀ t : DomainPar 𝒟 α.marks, F'.𝒟.Glued (F'.c .logarithmic (μ t)) → 𝒟.Glued (κ.par t.1)
  centre : μ (centrePar 𝒟) = 0
  stab : ∀ᶠ t in 𝓝 (centrePar 𝒟), StabilizesTo ((parSurf κ t).eraseSet (dropLabels α A)) (F'.surf .logarithmic (μ t)) (E t)
  continuousAt : ∀ᶠ t in 𝓝 (centrePar 𝒟), ContinuousAt μ t
  smooth : ∀ᶠ t in 𝓝 (centrePar 𝒟), ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (τ : W → DomainPar 𝒟 α.marks) (w₀ : W), τ w₀ = t → SmoothInto τ w₀ →
    ContDiffAt ℝ ∞ (fun w => (μ (τ w)).1) w₀ ∧ StabContinuousAt 𝒟 (fun w => κ.par (τ w).1) F' (fun w => μ (τ w)) (fun w => E (τ w)) w₀

/-- **Existence of the germ** for the logarithmic profile. -/
theorem exists_dropGerm (hα : α.Admissible) (hst : α.IsStable) (𝒟 : SmallDiskStructure α.X) (A : Set α.X.S)
    (h3 : 3 ≤ 2 * α.X.arithGenus + (α.marks \ A).ncard) : Nonempty (DropGerm .logarithmic 𝒟 A) := by
  have : Finite α.marks := hα.finite
  have hα₁ := admissible_pointed hα
  obtain ⟨F₁, hF₁⟩ := hasUniversalFamilies α.marks .logarithmic (pointed α) hα₁ (isStable_pointed hst)
  have hsh : IsShort twoScale (GluingProfile.logarithmic.par (centrePar 𝒟).1) := fun x => by
    have h0 : (GluingProfile.logarithmic.par (0 : GluingPar α.X)).at' x = 0 := par_centre _ x
    change twoScale.1 ^ 2 * ‖(GluingProfile.logarithmic.par (0 : GluingPar α.X)).at' x‖ < 1
    rw [h0, norm_zero, mul_zero]; exact zero_lt_one
  obtain ⟨μ₀, f₀, r1, -, r2⟩ := hF₁.universal α.X 𝒟 α.marks id (centrePar 𝒟) (goodPoints_centrePar _ hα 𝒟) hsh 0
    ((nonempty_iso_centrePar .logarithmic 𝒟).some.trans (F₁.isoZero .logarithmic))
  obtain ⟨γ, F', hF', μ, E, hμ0, hμ⟩ := stabilizationInFamilies (hasUniversalFamilies α.marks .logarithmic) (pointed α) (dropLabels α A) hα₁ (isStable_pointed hst)
    (fun z _ => ⟨z.1, rfl⟩) (by rw [marks_eraseSet_pointed]; exact h3) F₁ hF₁
  have hne₀ : ∀ t : DomainPar 𝒟 α.marks, Nonempty (𝒟.Glued (GluingProfile.logarithmic.par t.1)) := fun t => glued_nonempty 𝒟 _
  let g₀ : ∀ t : DomainPar 𝒟 α.marks, F₁.𝒟.Glued (F₁.c .logarithmic (μ₀ t)) → 𝒟.Glued (GluingProfile.logarithmic.par t.1) := fun t => @invFun _ _ (hne₀ t) (f₀ t)
  have hg₀ : ∀ t, IsSmoothGermAt .logarithmic id F₁ μ₀ f₀ t → ∀ ζ, g₀ t (f₀ t ζ) = ζ := fun t h => by
    obtain ⟨φ, hφ⟩ := h.iso
    exact @leftInverse_invFun _ _ (hne₀ t) _ fun ζ ζ' e => φ.φ.injective ((hφ ζ).trans (e.trans (hφ ζ').symm))
  have c0 : ContinuousAt μ₀ (centrePar 𝒟) := r2.self_of_nhds.continuousAt
  have c0' : Tendsto μ₀ (𝓝 (centrePar 𝒟)) (𝓝 0) := by rw [ContinuousAt, r1] at c0; exact c0
  have key := r2.and ((c0'.eventually hμ).and (_root_.eventually_eventually_nhds.2 r2))
  refine ⟨⟨γ, F', hF', fun t => μ (μ₀ t), fun t ζ => g₀ t (E (μ₀ t) ζ), (congrArg μ r1).trans hμ0, ?_, ?_, ?_⟩⟩
  · filter_upwards [key] with t ⟨a0, a1, _⟩
    obtain ⟨φ, hφ⟩ := a0.iso
    have h1 := a1.2.2.1.iso_left (φ.symm.eraseSet (dropLabels α A))
    have b0 : ∀ ξ, g₀ t ξ = φ.symm.φ ξ := fun ξ => by
      have h7 : f₀ t (φ.symm.φ ξ) = ξ := (hφ _).symm.trans (φ.apply_symm_apply ξ)
      exact (congrArg (g₀ _) h7.symm).trans (hg₀ _ a0 _)
    have e1 : (φ.symm.eraseSet (dropLabels α A)).φ ∘ E (μ₀ t) = fun ζ => g₀ t (E (μ₀ t) ζ) := funext fun ζ => (b0 _).symm
    exact e1 ▸ h1
  · filter_upwards [key] with t ⟨a0, a1, _⟩
    exact ContinuousAt.comp (g := μ) a1.1 a0.continuousAt
  · filter_upwards [key] with t ⟨a0, a1, a3⟩
    rintro W _ _ _ τ w₀ rfl hτ
    have hc : ContinuousAt (fun w => μ₀ (τ w)) w₀ := ContinuousAt.comp (g := μ₀) a0.continuousAt hτ.continuousAt
    constructor
    · obtain ⟨m, x1, y1⟩ := a1.2.1
      exact (ContDiffAt.comp w₀ (g := m) x1 (a0.smooth W τ w₀ rfl hτ).1).congr_of_eventuallyEq (hc.eventually y1)
    · have b1 := a1.2.2.2.pullback (lam := fun w => μ₀ (τ w)) hc
      exact b1.comp_left (coreContinuousAt_inv (g := g₀) a0 hτ (a3.mono hg₀)) fun ζ hζ => isNode_inv a0 (hg₀ _ a0) hζ

/-- **The germ for the exponential profile**: the gluing constants are smooth functions of the gluing parameters. -/
def DropGerm.exponential {𝒟 : SmallDiskStructure α.X} {A : Set α.X.S} (C : DropGerm .logarithmic 𝒟 A) : DropGerm .exponential 𝒟 A :=
  have hz : toLogPar (centrePar 𝒟) = centrePar 𝒟 := Prod.ext (Subtype.ext (funext fun _ => gluingConst_zero)) rfl
  have hc : Continuous (toLogPar : DomainPar 𝒟 α.marks → DomainPar 𝒟 α.marks) :=
    (Continuous.subtype_mk (continuous_pi fun p => contDiff_gluingConst.continuous.comp ((continuous_apply p).comp (continuous_subtype_val.comp continuous_fst))) _).prodMk continuous_snd
  have h0 : Tendsto (toLogPar : DomainPar 𝒟 α.marks → DomainPar 𝒟 α.marks) (𝓝 (centrePar 𝒟)) (𝓝 (centrePar 𝒟)) := by
    have h := hc.tendsto (centrePar 𝒟)
    rwa [hz] at h
  { γ := C.γ
    F' := C.F'
    universal := C.universal
    μ := fun t => C.μ (toLogPar t)
    E := fun t => C.E (toLogPar t)
    centre := (congrArg C.μ hz).trans C.centre
    stab := (h0.eventually C.stab).mono fun _ h => h
    continuousAt := (h0.eventually C.continuousAt).mono fun _ h => ContinuousAt.comp (g := C.μ) h hc.continuousAt
    smooth := (h0.eventually C.smooth).mono fun t h W _ _ _ τ w₀ hw hτ => h W (fun w => toLogPar (τ w)) w₀ (congrArg toLogPar hw) hτ.toLogPar }

theorem exists_dropGerm_exponential (hα : α.Admissible) (hst : α.IsStable) (𝒟 : SmallDiskStructure α.X) (A : Set α.X.S)
    (h3 : 3 ≤ 2 * α.X.arithGenus + (α.marks \ A).ncard) : Nonempty (DropGerm .exponential 𝒟 A) :=
  (exists_dropGerm hα hst 𝒟 A h3).map DropGerm.exponential

/-- **Convergence.** If the parameters `t_n` converge to those of `α`, then the parameters of the stabilizations converge to `0`; so the gluing constants of the surfaces without the trivial cylinders converge to `0`. -/
theorem DropGerm.tendsto {κ : GluingProfile} {𝒟 : SmallDiskStructure α.X} {A : Set α.X.S} (C : DropGerm κ 𝒟 A) {N : Type} {l : Filter N} {t : N → DomainPar 𝒟 α.marks}
    (ht : Tendsto t l (𝓝 (centrePar 𝒟))) : Tendsto (fun n => C.μ (t n)) l (𝓝 0) := by
  have h := C.continuousAt.self_of_nhds.tendsto.comp ht
  rwa [C.centre] at h

end SFT
