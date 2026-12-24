import GWMemoir.General.DomainFamilyFreezing
import GWMemoir.General.DeligneMumford

/-!
# Germs of isomorphisms between families of glued surfaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 26–28: tools for Theorem 2.19.

A family of glued surfaces consists of a noded surface with a small disk structure, a space `T` of parameters,
the gluing constants, the complex structures and the marked points as functions on `T`, and the class of the
smooth finite-dimensional families in `T`.  A germ between two such families is a map of the parameters
together with isomorphisms of the surfaces, continuous and core-continuous, and smooth and core-smooth
along smooth families.  Theorem 2.19 constructs such a germ as a composition.

## Main definitions and results

* `LocalPar`, `localBase`, `IsLocalGermAt`, **`LocalUniversal`**: the universal property for the surfaces glued
  from `α_{o₀}`.
* `SurfaceFamily`, `IsFamilyGermAt`, **`IsFamilyGermAt.comp`**.
* `rawFamily`, `domFamily`, `markedFamily`, `memberFamily`: the families which occur in Theorem 2.19.
* `eventually_eq_of_proj_eq`: lifts of a family of points are unique.
* `GluingStep`, **`exists_isFamilyGermAt_of_step`**: a core-smooth family of isomorphisms carries moving points
  to moving points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

/-! ## 1. The local universal property -/

/-- The parameters `(k, b)`: a structure `k` and a gluing parameter `b`. -/
abbrev LocalPar {m : ℕ} {X : NodalSurface m} (𝒟 : SmallDiskStructure X) : Type :=
  {k : AlmostComplexStructure E2 X.S // 𝒟.AgreesOn k} × GluingPar X

section Local

variable {L : Type} {κ : GluingProfile} {α : MarkedSurface L} {F : LocalFamily α} {o₀ : F.O}
  {𝒟' : SmallDiskStructure (F.surf κ o₀).X}

/-- The base point `(j, 0)`. -/
def localBase (𝒟' : SmallDiskStructure (F.surf κ o₀).X) : LocalPar 𝒟' :=
  (⟨(F.surf κ o₀).X.j, fun _ _ _ => rfl⟩, 0)

/-- A germ of isomorphisms from the surfaces glued from `Y = α_{o₀}`, with structures `k`, to members of the
family. -/
structure IsLocalGermAt (μ : LocalPar 𝒟' → F.O)
    (f : ∀ t : LocalPar 𝒟', 𝒟'.Glued (κ.par t.2) → F.𝒟.Glued (F.c κ (μ t))) (t : LocalPar 𝒟') : Prop where
  iso : ∃ φ : MarkedSurface.Iso ((F.surf κ o₀).glue 𝒟' (κ.par t.2) t.1.1 t.1.2) (F.surf κ (μ t)),
    ∀ ζ, φ.φ ζ = f t ζ
  continuousAt : ContinuousAt μ t
  coreContinuousAt : CoreContinuousAt 𝒟' F.𝒟 (fun t => κ.par t.2) (fun t => F.c κ (μ t)) f t
  smooth : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (τ : W → LocalPar 𝒟') (w₀ : W), τ w₀ = t → SmoothJ (fun w => (τ w).1.1) w₀ →
      ContDiffAt ℝ ∞ (fun w => (τ w).2.1) w₀ →
      ContDiffAt ℝ ∞ (fun w => (μ (τ w)).1) w₀ ∧
        CoreSmoothAt 𝒟' F.𝒟 id (fun w => κ.par (τ w).2) (fun w => F.c κ (μ (τ w))) (fun w => f (τ w)) w₀

/-- **The local universal property at `o₀`**: for every small disk structure `𝒟'` on `Y = α_{o₀}` whose discs
do not meet the marked points there is a germ at `(j, 0)` of isomorphisms from the surfaces `(Y_b, k)` to
members of the family, which is the identity at `(j, 0)`. -/
def LocalUniversal (κ : GluingProfile) (F : LocalFamily α) (o₀ : F.O) : Prop :=
  ∀ 𝒟' : SmallDiskStructure (F.surf κ o₀).X, Disjoint 𝒟'.union (F.surf κ o₀).marks →
    ∃ (μ : LocalPar 𝒟' → F.O) (f : ∀ t : LocalPar 𝒟', 𝒟'.Glued (κ.par t.2) → F.𝒟.Glued (F.c κ (μ t))),
      μ (localBase 𝒟') = o₀ ∧
      (∀ p ∈ F.𝒟.dom (F.c κ o₀), f (localBase 𝒟') (𝒟'.proj (κ.par (localBase 𝒟').2) (F.𝒟.proj (F.c κ o₀) p)) =
        F.𝒟.proj (F.c κ (μ (localBase 𝒟'))) p) ∧
      ∀ᶠ t in 𝓝 (localBase 𝒟'), IsLocalGermAt μ f t

end Local

/-! ## 2. Families of glued surfaces and their germs -/

/-- **A family of glued surfaces** with labelled marked points, over a space `T` of parameters, with the class
`Sm` of the smooth families in `T`. -/
structure SurfaceFamily (L : Type) where
  X : NodalSurface 0
  𝒟 : SmallDiskStructure X
  T : Type
  [top : TopologicalSpace T]
  c : T → PlumbingPar X
  k : T → {k : AlmostComplexStructure E2 X.S // 𝒟.AgreesOn k}
  P : T → L → Set X.S
  Sm : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W], (W → T) → W → Prop

attribute [instance] SurfaceFamily.top

/-- The surface with the parameter `t`. -/
def SurfaceFamily.surf {L : Type} (A : SurfaceFamily L) (t : A.T) : MarkedSurface L :=
  ⟨A.𝒟.glueC (A.c t) (A.k t).1 (A.k t).2, fun l => A.𝒟.proj (A.c t) '' A.P t l⟩

/-- **A germ of isomorphisms** between two families of glued surfaces, at `t`. -/
structure IsFamilyGermAt {L : Type} (A B : SurfaceFamily L) (T : A.T → B.T)
    (f : ∀ t : A.T, A.𝒟.Glued (A.c t) → B.𝒟.Glued (B.c (T t))) (t : A.T) : Prop where
  iso : ∃ φ : MarkedSurface.Iso (A.surf t) (B.surf (T t)), ∀ ζ, φ.φ ζ = f t ζ
  continuousAt : ContinuousAt T t
  coreContinuousAt : CoreContinuousAt A.𝒟 B.𝒟 A.c (fun t => B.c (T t)) f t
  smooth : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (τ : W → A.T) (w₀ : W), τ w₀ = t → A.Sm W τ w₀ → B.Sm W (fun w => T (τ w)) w₀ ∧
      CoreSmoothAt A.𝒟 B.𝒟 id (fun w => A.c (τ w)) (fun w => B.c (T (τ w))) (fun w => f (τ w)) w₀

/-- **Composition of germs.** -/
theorem IsFamilyGermAt.comp {L : Type} {A B C : SurfaceFamily L} {T : A.T → B.T} {T' : B.T → C.T}
    {f : ∀ t : A.T, A.𝒟.Glued (A.c t) → B.𝒟.Glued (B.c (T t))}
    {f' : ∀ t : B.T, B.𝒟.Glued (B.c t) → C.𝒟.Glued (C.c (T' t))} {t : A.T}
    (h' : IsFamilyGermAt B C T' f' (T t)) (h : IsFamilyGermAt A B T f t) :
    IsFamilyGermAt A C (fun t => T' (T t)) (fun t ζ => f' (T t) (f t ζ)) t where
  iso := by
    obtain ⟨φ, h1⟩ := h.iso
    obtain ⟨φ', h2⟩ := h'.iso
    exact ⟨φ.trans φ', fun ζ => (congrArg φ'.φ (h1 ζ)).trans (h2 _)⟩
  continuousAt := ContinuousAt.comp (g := T') h'.continuousAt h.continuousAt
  coreContinuousAt := (h'.coreContinuousAt.pullback h.continuousAt).comp h.coreContinuousAt
  smooth W _ _ _ τ w₀ h0 hτ := by
    obtain ⟨h1, h2⟩ := h.smooth W τ w₀ h0 hτ
    obtain ⟨h3, h4⟩ := h'.smooth W (fun w => T (τ w)) w₀ (congrArg T h0) h1
    exact ⟨h3, h4.comp' h2 continuousAt_id⟩

/-- Composition of germs which are defined near a point. -/
theorem eventually_isFamilyGermAt_comp {L : Type} {A B C : SurfaceFamily L} {T : A.T → B.T} {T' : B.T → C.T}
    {f : ∀ t : A.T, A.𝒟.Glued (A.c t) → B.𝒟.Glued (B.c (T t))}
    {f' : ∀ t : B.T, B.𝒟.Glued (B.c t) → C.𝒟.Glued (C.c (T' t))} {t₀ : A.T}
    (h' : ∀ᶠ t in 𝓝 (T t₀), IsFamilyGermAt B C T' f' t) (h : ∀ᶠ t in 𝓝 t₀, IsFamilyGermAt A B T f t) :
    ∀ᶠ t in 𝓝 t₀, IsFamilyGermAt A C (fun t => T' (T t)) (fun t ζ => f' (T t) (f t ζ)) t := by
  filter_upwards [h, h.self_of_nhds.continuousAt.eventually h'] with t h1 h2 using h2.comp h1

/-! ## 3. The families -/

section Families

variable {L : Type}

/-- The parameters `(k, b, σ)`: a structure on `X`, a gluing parameter on `X₀`, and points of `X`. -/
abbrev RawPar {X : NodalSurface 0} (𝒟 : SmallDiskStructure X) (X₀ : NodalSurface 0) (I : Type) : Type :=
  ({k : AlmostComplexStructure E2 X.S // 𝒟.AgreesOn k} × GluingPar X₀) × (I → X.S)

/-- The family of the surfaces `(X_{C(b)}, k, [σ])`, where the plumbing constants are a function `C` of a gluing
parameter `b` of a surface `X₀`; the point `σ_i` has the label `ℓ(i)`. -/
abbrev rawFamily {X X₀ : NodalSurface 0} (𝒟 : SmallDiskStructure X) (C : GluingPar X₀ → PlumbingPar X) {I : Type}
    (ℓ : I → L) : SurfaceFamily L where
  X := X
  𝒟 := 𝒟
  T := RawPar 𝒟 X₀ I
  c t := C t.1.2
  k t := t.1.1
  P t l := t.2 '' {i | ℓ i = l}
  Sm W _ _ τ w₀ := SmoothJ (fun w => (τ w).1.1.1) w₀ ∧ ContDiffAt ℝ ∞ (fun w => (τ w).1.2.1) w₀ ∧
    ∀ i, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => (τ w).2 i) w₀

/-- The family `β_{(b, k, σ)}` of p. 26. -/
abbrev domFamily (κ : GluingProfile) {X' : NodalSurface 0} (𝒟' : SmallDiskStructure X') {I : Type} (ℓ : I → L) :
    SurfaceFamily L where
  X := X'
  𝒟 := 𝒟'
  T := DomainPar 𝒟' I
  c t := κ.par t.1
  k t := t.2.1
  P t l := t.2.2 '' {i | ℓ i = l}
  Sm W _ _ τ w₀ := SmoothInto τ w₀

/-- The family of the surfaces glued from a marked surface, with fixed marked points. -/
abbrev markedFamily (κ : GluingProfile) (β : MarkedSurface L) (𝒟 : SmallDiskStructure β.X) : SurfaceFamily L where
  X := β.X
  𝒟 := 𝒟
  T := LocalPar 𝒟
  c t := κ.par t.2
  k t := t.1
  P _ l := β.P l
  Sm W _ _ τ w₀ := SmoothJ (fun w => (τ w).1.1) w₀ ∧ ContDiffAt ℝ ∞ (fun w => (τ w).2.1) w₀

/-- The family `(a, v) ↦ α_{(a, v)}`. -/
abbrev memberFamily (κ : GluingProfile) {α : MarkedSurface L} (F : LocalFamily α) : SurfaceFamily L where
  X := α.X
  𝒟 := F.𝒟
  T := F.O
  c o := F.c κ o
  k o := ⟨F.𝔡.j o.1.2, F.agreesOn o⟩
  P _ l := α.P l
  Sm W _ _ τ w₀ := ContDiffAt ℝ ∞ (fun w => (τ w).1) w₀

lemma IsLocalGermAt.isFamilyGermAt {κ : GluingProfile} {α : MarkedSurface L} {F : LocalFamily α} {o₀ : F.O}
    {𝒟' : SmallDiskStructure (F.surf κ o₀).X} {μ : LocalPar 𝒟' → F.O}
    {f : ∀ t : LocalPar 𝒟', 𝒟'.Glued (κ.par t.2) → F.𝒟.Glued (F.c κ (μ t))} {t : LocalPar 𝒟'}
    (h : IsLocalGermAt μ f t) :
    IsFamilyGermAt (markedFamily κ (F.surf κ o₀) 𝒟') (memberFamily κ F) μ f t where
  iso := h.iso
  continuousAt := h.continuousAt
  coreContinuousAt := h.coreContinuousAt
  smooth W _ _ _ τ w₀ h0 hτ := h.smooth W τ w₀ h0 hτ.1 hτ.2

lemma IsFamilyGermAt.isSmoothGermAt {κ : GluingProfile} {α : MarkedSurface L} {F : LocalFamily α}
    {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type} {ℓ : I → L} {μ : DomainPar 𝒟' I → F.O}
    {f : ∀ t : DomainPar 𝒟' I, 𝒟'.Glued (κ.par t.1) → F.𝒟.Glued (F.c κ (μ t))} {t : DomainPar 𝒟' I}
    (h : IsFamilyGermAt (domFamily κ 𝒟' ℓ) (memberFamily κ F) μ f t) : IsSmoothGermAt κ ℓ F μ f t where
  iso := h.iso
  continuousAt := h.continuousAt
  coreContinuousAt := h.coreContinuousAt
  smooth W _ _ _ τ w₀ h0 hτ := h.smooth W τ w₀ h0 hτ

variable {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type}

/-- The parameters in the order `(k, b, σ)`. -/
def toRaw (t : DomainPar 𝒟' I) : RawPar 𝒟' X' I := ((t.2.1, t.1), t.2.2)

lemma continuous_toRaw : Continuous (toRaw : DomainPar 𝒟' I → RawPar 𝒟' X' I) :=
  ((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk (continuous_snd.comp continuous_snd)

theorem isFamilyGermAt_toRaw (κ : GluingProfile) (ℓ : I → L) (t : DomainPar 𝒟' I) :
    IsFamilyGermAt (domFamily κ 𝒟' ℓ) (rawFamily 𝒟' κ.par ℓ) toRaw (fun _ ζ => ζ) t where
  iso := ⟨MarkedSurface.Iso.refl _, fun _ => rfl⟩
  continuousAt := continuous_toRaw.continuousAt
  coreContinuousAt := by
    have h : ContinuousAt (fun t : DomainPar 𝒟' I => κ.par t.1) t :=
      (κ.continuous_par.comp continuous_fst).continuousAt
    exact (coreSmoothAt_id 𝒟' (fun _ => (0 : ℝ)) h).coreContinuousAt continuousAt_const
  smooth W _ _ _ τ w₀ h0 hτ :=
    ⟨⟨hτ.cpx, hτ.par, hτ.points⟩, coreSmoothAt_id 𝒟' id
      (ContinuousAt.comp (g := fun t : DomainPar 𝒟' I => κ.par t.1)
        (κ.continuous_par.comp continuous_fst).continuousAt hτ.continuousAt)⟩

end Families

/-! ## 4. Lifts of moving points -/

/-- **Lifts of a family of points of the glued surfaces are unique**: two continuous lifts with the same
value at `t₀` agree near `t₀`. -/
theorem eventually_eq_of_proj_eq {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {T : Type*}
    [TopologicalSpace T] {c : T → PlumbingPar X} {q q' : T → X.S} {t₀ : T} (hq : ContinuousAt q t₀)
    (hq' : ContinuousAt q' t₀) (h0 : q t₀ = q' t₀)
    (h : ∀ᶠ t in 𝓝 t₀, q t ∈ 𝒟.dom (c t) ∧ q' t ∈ 𝒟.dom (c t) ∧ 𝒟.proj (c t) (q t) = 𝒟.proj (c t) (q' t)) :
    ∀ᶠ t in 𝓝 t₀, q t = q' t := by
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x : nodalPts X, ¬(q t ∈ 𝒟.cdisk x 1 ∧ q' t ∈ 𝒟.cdisk (partner x) 1) := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : q t₀ ∈ 𝒟.cdisk x 1
    · have h2 : q' t₀ ∉ 𝒟.cdisk (partner x) 1 := fun h2 => by
        rw [← h0] at h2; exact partner_ne x (eq_of_mem h2 hx)
      filter_upwards [hq'.eventually ((isClosed_cdisk (partner x) le_rfl).isOpen_compl.mem_nhds h2)]
        with t ht h3 using ht h3.2
    · filter_upwards [hq.eventually ((isClosed_cdisk x le_rfl).isOpen_compl.mem_nhds hx)] with t ht h3
        using ht h3.1
  filter_upwards [h, h1] with t ⟨a1, a2, a3⟩ a4
  rcases (proj_eq_iff a1 a2).1 a3 with h2 | ⟨x, h2⟩
  · exact h2
  · exact absurd ⟨disk_subset_cdisk _ _ h2.2.1, disk_subset_cdisk _ _ h2.2.2.1⟩ (a4 x)

/-- Smoothness of a family of structures depends only on its germ. -/
lemma smoothJ_congr_germ {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {j j' : W → AlmostComplexStructure E2 M} {w₀ : W}
    (h : SmoothJ j w₀) (e : ∀ᶠ w in 𝓝 w₀, j' w = j w) : SmoothJ j' w₀ := fun x₀ => by
  refine (h x₀).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := (w₀, x₀))).eventually e] with z hz
  simp only [hz]

/-! ## 5. Steps -/

section Step

variable {L : Type} {X Y X₀ : NodalSurface 0} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}
  {c' : PlumbingPar X → PlumbingPar Y} {K : GluePar 𝒟 → AlmostComplexStructure E2 Y.S}
  {f : ∀ c : PlumbingPar X, 𝒟.Glued c → 𝒟'.Glued (c' c)} {C : GluingPar X₀ → PlumbingPar X}

/-- **A step at `t = (k, c)`**: isomorphisms `f_c : (X_c, k) → (Y_{c'(c)}, K(k, c))` which depend on `c` only,
core-smooth in `c`, with structures `K(k, c)` which depend continuously and smoothly on `(k, c)`. -/
structure GluingStep (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y) (c' : PlumbingPar X → PlumbingPar Y)
    (K : GluePar 𝒟 → AlmostComplexStructure E2 Y.S) (f : ∀ c : PlumbingPar X, 𝒟.Glued c → 𝒟'.Glued (c' c))
    (t : GluePar 𝒟) : Prop where
  agrees : 𝒟'.AgreesOn (K t)
  iso : ∃ φ : (𝒟.glueC t.2 t.1.1 t.1.2).Iso (𝒟'.glueC (c' t.2) (K t) agrees), ∀ ζ, φ.φ ζ = f t.2 ζ
  continuousAt : ContinuousAt K t
  smoothJ : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (τ : W → GluePar 𝒟) (w₀ : W), τ w₀ = t →
    SmoothJ (fun w => (τ w).1.1) w₀ → ContDiffAt ℝ ∞ (fun w => (τ w).2.1) w₀ → SmoothJ (fun w => K (τ w)) w₀
  smoothPar : SmoothPar (Subtype.val : PlumbingPar X → X.nodes → ℂ) c' t.2
  coreSmooth : CoreSmoothAt 𝒟 𝒟' (Subtype.val : PlumbingPar X → X.nodes → ℂ) id c' f t.2

open Classical in
/-- The map of the parameters; the functions `G_i` give the points. -/
def stepPar (𝒟' : SmallDiskStructure Y) (K : GluePar 𝒟 → AlmostComplexStructure E2 Y.S)
    (C : GluingPar X₀ → PlumbingPar X) {I : Type} (G : I → (X.nodes → ℂ) × X.S → Y.S)
    (t : RawPar 𝒟 X₀ I) : RawPar 𝒟' X₀ I :=
  ((if h : 𝒟'.AgreesOn (K (t.1.1, C t.1.2)) then ⟨K (t.1.1, C t.1.2), h⟩ else ⟨Y.j, fun _ _ _ => rfl⟩, t.1.2),
    fun i => G i ((C t.1.2).1, t.2 i))

lemma stepPar_k {I : Type} (G : I → (X.nodes → ℂ) × X.S → Y.S) {t : RawPar 𝒟 X₀ I}
    (h : 𝒟'.AgreesOn (K (t.1.1, C t.1.2))) :
    (stepPar 𝒟' K C G t).1.1 = ⟨K (t.1.1, C t.1.2), h⟩ := dif_pos h

lemma continuousAt_val {m : ℕ} {X : NodalSurface m} (c : PlumbingPar X) :
    ContinuousAt (Subtype.val : PlumbingPar X → X.nodes → ℂ) c := continuous_subtype_val.continuousAt

/-- The function `C(b)` of the plumbing constants is smooth in the gluing parameter. -/
abbrev SmoothConst (C : GluingPar X₀ → PlumbingPar X) (b : GluingPar X₀) : Prop :=
  SmoothPar (Subtype.val : GluingPar X₀ → X₀.nodes → ℂ) C b

lemma SmoothConst.continuousAt {b : GluingPar X₀} (h : SmoothConst C b) : ContinuousAt C b :=
  SmoothPar.continuousAt h continuous_subtype_val.continuousAt

lemma SmoothConst.contDiffAt {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {b : W → GluingPar X₀} {w₀ : W}
    (h : SmoothConst C (b w₀)) (hb : ContDiffAt ℝ ∞ (fun w => (b w).1) w₀) :
    ContDiffAt ℝ ∞ (fun w => (C (b w)).1) w₀ := by
  obtain ⟨A, hA, he⟩ := h
  refine (ContDiffAt.comp (g := A) (f := fun w => (b w).1) w₀ hA hb).congr_of_eventuallyEq ?_
  have h1 : ContinuousAt b w₀ := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hb.continuousAt
  filter_upwards [h1.eventually he] with w hw using hw

lemma SmoothConst.comp {b : GluingPar X₀} (h : SmoothConst C b)
    (h' : SmoothPar (Subtype.val : PlumbingPar X → X.nodes → ℂ) c' (C b)) : SmoothConst (fun b => c' (C b)) b := by
  obtain ⟨A', hA', he'⟩ := h'
  have hc := h.continuousAt
  obtain ⟨A, hA, he⟩ := h
  refine ⟨fun w => A' (A w), ContDiffAt.comp (g := A') _ (by rw [← he.self_of_nhds]; exact hA') hA, ?_⟩
  filter_upwards [he, hc.eventually he'] with b h1 h2
  rw [h2, h1]

/-- **A step with moving points.**  The points `σ_i` near `σ₀_i` are carried to points near `q₀_i`, where
`[q₀_i] = f([σ₀_i])`. -/
theorem exists_isFamilyGermAt_of_step {I : Type} [Finite I] (ℓ : I → L) {t₀ : RawPar 𝒟 X₀ I}
    (hC : ∀ᶠ b in 𝓝 t₀.1.2, SmoothConst C b)
    (h : ∀ᶠ t in 𝓝 ((t₀.1.1, C t₀.1.2) : GluePar 𝒟), GluingStep 𝒟 𝒟' c' K f t)
    (hd : ∀ i, t₀.2 i ∈ 𝒟.dom (C t₀.1.2))
    (hn : ∀ i, t₀.2 i ∉ nodalPts X) {q₀ : I → Y.S} (hq : ∀ i, q₀ i ∈ 𝒟'.dom (c' (C t₀.1.2)))
    (hpq : ∀ i, 𝒟'.proj (c' (C t₀.1.2)) (q₀ i) = f (C t₀.1.2) (𝒟.proj (C t₀.1.2) (t₀.2 i))) :
    ∃ G : I → (X.nodes → ℂ) × X.S → Y.S, (∀ i, G i ((C t₀.1.2).1, t₀.2 i) = q₀ i) ∧
      ∀ᶠ t in 𝓝 t₀, IsFamilyGermAt (rawFamily 𝒟 C ℓ) (rawFamily 𝒟' (fun b => c' (C b)) ℓ) (stepPar 𝒟' K C G)
        (fun t => f (C t.1.2)) t := by
  have h0 := h.self_of_nhds
  choose G hG hG0 hGe using fun i => h0.coreSmooth.exists_lift (continuousAt_val _) h0.smoothPar (hd i) (hn i)
    (hq i) (hpq i)
  refine ⟨G, hG0, ?_⟩
  -- the pairs `(c, σ_i)`
  have e3 : ∀ t : RawPar 𝒟 X₀ I, ContinuousAt (fun t : RawPar 𝒟 X₀ I => t.1.2) t := fun t =>
    (continuous_snd.comp continuous_fst).continuousAt
  have hCt : ∀ᶠ t in 𝓝 t₀, SmoothConst C t.1.2 := (e3 t₀).eventually hC
  have e0 : ∀ t : RawPar 𝒟 X₀ I, SmoothConst C t.1.2 → ContinuousAt (fun t : RawPar 𝒟 X₀ I => C t.1.2) t :=
    fun t ht => ContinuousAt.comp (g := C) (f := fun t : RawPar 𝒟 X₀ I => t.1.2) ht.continuousAt (e3 t)
  have e1 : ∀ t : RawPar 𝒟 X₀ I, SmoothConst C t.1.2 → ∀ i,
      ContinuousAt (fun t : RawPar 𝒟 X₀ I => (C t.1.2, t.2 i)) t := fun t ht i =>
    (e0 t ht).prodMk ((continuous_apply i).comp continuous_snd).continuousAt
  have e2 : ∀ t : RawPar 𝒟 X₀ I, SmoothConst C t.1.2 → ∀ i,
      ContinuousAt (fun t : RawPar 𝒟 X₀ I => ((C t.1.2).1, t.2 i)) t := fun t ht i =>
    (ContinuousAt.comp (g := Subtype.val) (continuousAt_val _) (e0 t ht)).prodMk
      ((continuous_apply i).comp continuous_snd).continuousAt
  have e4 : ∀ t : RawPar 𝒟 X₀ I, SmoothConst C t.1.2 →
      ContinuousAt (fun t : RawPar 𝒟 X₀ I => ((t.1.1, C t.1.2) : GluePar 𝒟)) t := fun t ht =>
    (continuous_fst.comp continuous_fst).continuousAt.prodMk (e0 t ht)
  have hC0 := hCt.self_of_nhds
  have g1 : ∀ᶠ t in 𝓝 t₀, ∀ i, ContinuousAt (G i) ((C t.1.2).1, t.2 i) := eventually_all.2 fun i => by
    have h1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hG i).of_le (m := 1) (by exact_mod_cast le_top))
    filter_upwards [(e2 t₀ hC0 i).eventually h1] with t ht using ht.continuousAt
  have g2 : ∀ᶠ t in 𝓝 t₀, ∀ i, ∀ᶠ z in 𝓝 (C t.1.2, t.2 i), G i (z.1.1, z.2) ∈ 𝒟'.dom (c' z.1) ∧
      𝒟'.proj (c' z.1) (G i (z.1.1, z.2)) = f z.1 (𝒟.proj z.1 z.2) := eventually_all.2 fun i =>
    (e1 t₀ hC0 i).eventually (hGe i).eventually_nhds
  have g3 : ∀ᶠ t in 𝓝 t₀, ∀ i, t.2 i ∈ 𝒟.dom (C t.1.2) ∧ t.2 i ∉ nodalPts X := eventually_all.2 fun i => by
    have h1 : ∀ᶠ z : PlumbingPar X × X.S in 𝓝 (C t₀.1.2, t₀.2 i), z.2 ∉ nodalPts X :=
      (continuousAt_snd (p := (C t₀.1.2, t₀.2 i))).eventually
        ((finite_nodalPts X).isClosed.isOpen_compl.mem_nhds (hn i))
    exact ((e1 t₀ hC0 i).eventually ((SmallDiskStructure.eventually_mem_dom (hd i) (hn i)).and h1))
  filter_upwards [(e4 t₀ hC0).eventually h, (e4 t₀ hC0).eventually h.eventually_nhds, g1, g2, g3, hCt]
    with t h1 h1' h2 h3 h4 h5
  have hc' : ContinuousAt c' (C t.1.2) := h1.smoothPar.continuousAt (continuousAt_val _)
  have hk := stepPar_k (C := C) G (t := t) h1.agrees
  have hpt : ∀ i, G i ((C t.1.2).1, t.2 i) ∈ 𝒟'.dom (c' (C t.1.2)) ∧
      𝒟'.proj (c' (C t.1.2)) (G i ((C t.1.2).1, t.2 i)) = f (C t.1.2) (𝒟.proj (C t.1.2) (t.2 i)) :=
    fun i => (h3 i).self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := h1.iso
    have key : ∀ (k : {k : AlmostComplexStructure E2 Y.S // 𝒟'.AgreesOn k}),
        k = ⟨K (t.1.1, C t.1.2), h1.agrees⟩ →
        ∃ ψ : (𝒟.glueC (C t.1.2) t.1.1.1 t.1.1.2).Iso (𝒟'.glueC (c' (C t.1.2)) k.1 k.2),
          ∀ ζ, ψ.φ ζ = f (C t.1.2) ζ := by
      rintro _ rfl; exact ⟨φ, hφ⟩
    obtain ⟨ψ, hψ⟩ := key _ hk
    refine ⟨⟨ψ, fun l => ?_⟩, hψ⟩
    change ψ.φ '' (𝒟.proj (C t.1.2) '' (t.2 '' {i | ℓ i = l})) =
      𝒟'.proj (c' (C t.1.2)) '' ((fun i => G i ((C t.1.2).1, t.2 i)) '' {i | ℓ i = l})
    rw [image_image, image_image, image_image]
    exact image_congr fun i _ => (hψ _).trans (hpt i).2.symm
  · refine ContinuousAt.prodMk (ContinuousAt.prodMk ?_ (e3 t)) (continuousAt_pi.2 fun i => ?_)
    · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
      have h6 : ContinuousAt (fun t : RawPar 𝒟 X₀ I => K (t.1.1, C t.1.2)) t :=
        ContinuousAt.comp (g := K) (f := fun t : RawPar 𝒟 X₀ I => ((t.1.1, C t.1.2) : GluePar 𝒟))
          h1.continuousAt (e4 t h5)
      refine h6.congr ?_
      filter_upwards [(e4 t h5).eventually h1'] with s hs
      exact (congrArg Subtype.val (stepPar_k (C := C) G (t := s) hs.agrees)).symm
    · exact ContinuousAt.comp (g := G i) (f := fun t : RawPar 𝒟 X₀ I => ((C t.1.2).1, t.2 i)) (h2 i) (e2 t h5 i)
  · exact (h1.coreSmooth.coreContinuousAt (continuousAt_val _)).pullback
      (s := fun t : RawPar 𝒟 X₀ I => C t.1.2) (e0 t h5)
  · intro W _ _ _ τ w₀ hτ0 hτ
    obtain ⟨s1, s2, s3⟩ := hτ
    subst hτ0
    have s2' := h5.contDiffAt (b := fun w => (τ w).1.2) s2
    have hcw : ContinuousAt (fun w => C (τ w).1.2) w₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2 s2'.continuousAt
    have hkw : ContinuousAt (fun w => (τ w).1.1) w₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2 s1.continuousAt
    have h1w : ContinuousAt (fun w => (((τ w).1.1, C (τ w).1.2) : GluePar 𝒟)) w₀ := hkw.prodMk hcw
    refine ⟨⟨?_, s2, fun i => ?_⟩, ?_⟩
    · have h6 := h1.smoothJ W (fun w => ((τ w).1.1, C (τ w).1.2)) w₀ rfl s1 s2'
      refine smoothJ_congr_germ h6 ?_
      filter_upwards [h1w.eventually h1'] with w hw
      exact congrArg Subtype.val (stepPar_k (C := C) G (t := τ w) hw.agrees)
    · obtain ⟨G', hG', hG0', hGe'⟩ := h1.coreSmooth.exists_lift (continuousAt_val _) h1.smoothPar (h4 i).1 (h4 i).2
        (hpt i).1 (hpt i).2
      have h6 : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => G' ((C (τ w).1.2).1, (τ w).2 i)) w₀ :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, X.nodes → ℂ).prod 𝓘(ℝ, E2)) w₀ (g := G')
          (f := fun w => ((C (τ w).1.2).1, (τ w).2 i)) hG' (s2'.contMDiffAt.prodMk (s3 i))
      refine h6.congr_of_eventuallyEq ?_
      have h7 : ContinuousAt (fun w => (C (τ w).1.2, (τ w).2 i)) w₀ := hcw.prodMk (s3 i).continuousAt
      refine eventually_eq_of_proj_eq (𝒟 := 𝒟') (c := fun w => c' (C (τ w).1.2)) ?_ h6.continuousAt hG0'.symm ?_
      · exact ContinuousAt.comp (g := G i) (f := fun w => ((C (τ w).1.2).1, (τ w).2 i)) (h2 i)
          (s2'.continuousAt.prodMk (s3 i).continuousAt)
      · filter_upwards [h7.eventually (h3 i), h7.eventually hGe'] with w a1 a2
        exact ⟨a1.1, a2.1, a1.2.trans a2.2.symm⟩
    · exact CoreSmoothAt.mono (θ := fun w => (C (τ w).1.2).1)
        (h1.coreSmooth.pullback (s := fun w => C (τ w).1.2) hcw) (θ' := id) (τ := fun w => (C (τ w).1.2).1) s2'
        (Eventually.of_forall fun _ => rfl)

end Step

end GWMemoir.General
