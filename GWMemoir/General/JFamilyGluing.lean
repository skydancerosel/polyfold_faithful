import GWMemoir.General.JFamilyGluingLocal
import GWMemoir.General.JFamilyCylinderExtension

/-!
# Sc-Fredholm sections in families, II: the section over `[0, 1] × X`

Memoir, Theorem 1.12 (the independence of the almost complex structure); 2021 Corollary 15.3.10.  A family `f_t`, `t ∈ ℝ`,
of section functors of a strong bundle over an ep-groupoid `X` gives the section functor `F(t, x) = (t, f_t(x))` over
`[0, 1] × X`.  If the family is constant near the two ends and `F` is a tame sc-Fredholm section near the interior points,
then `F` is an arc of sc-Fredholm sections (`SectionHomotopy`).

## Main results

* `arcSection f hf`: the section `F(t, x) = (t, f_t(x))`; `isFunctorialSection_arcSection`, `arcSection_eq_cubeLiftEp`,
  `mem_solutionSet_arcSection`; `hasCompactSolutionSetEp_arcSection`: the solution set is compact if it corresponds to a
  compact subset of `[0, 1] × Z`.
* `isScFredholmSectionTame_arcSection`, `isScFredholmSectionFunctor_arcSection`: the sc-Fredholm property.
* `arcHomotopy`: the resulting `SectionHomotopy`.
* `IsTameFredholmArc B s`: the tame sc-Fredholm property of a family `s_t` of sections of a strong bundle `Y → X` as one section
  over `ℝ × X`; `isTameFredholmAt_arc_sigma`: the property over the pieces of a disjoint union gives the property over
  `[0, 1] × (⨆ X_i)` at the points with `0 < t < 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.SEP
  Polyfold.UnitCube

universe u

/-! ### The section over `[0, 1] × X` -/

section Arc

variable {A : SEP.{u}} (f : ℝ → A.Obj → A.W) (hf : ∀ t, IsSection A.P (f t))

/-- **The section `F(t, x) = (t, f_t(x))`** over `[0, 1] × X`. -/
def arcSection : (A.cubeSEP 1).Obj → (A.cubeSEP 1).W :=
  pullbackLift (Prod.snd : (Fin 1 → unitInterval) × A.Obj → A.Obj) (fun z => f (z.1 0 : ℝ) z.2) fun z => hf _ z.2

lemma arcSection_val (z : (A.cubeSEP 1).Obj) : cubeVal (arcSection f hf z) = (z, f (cubeT z) z.2) := rfl

lemma isSection_arcSection : IsSection (A.cubeSEP 1).P (arcSection f hf) := isSection_pullbackLift _

/-- `F` is functorial if all `f_t` are. -/
theorem isFunctorialSection_arcSection (hfun : ∀ t, A.E.IsFunctorialSection (hf t)) :
    (A.cubeSEP 1).E.IsFunctorialSection (isSection_arcSection f hf) := by
  intro φ
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact hfun (φ.1 0 : ℝ) φ.2

/-- Where `f_t = f₀`, the section `F` is the constant family `(t, x) ↦ (t, f₀(x))`. -/
theorem arcSection_eq_cubeLiftEp {f₀ : A.Obj → A.W} (h₀ : IsSection A.P f₀) {z : (A.cubeSEP 1).Obj}
    (h : f (cubeT z) = f₀) : arcSection f hf z = cubeLiftEp (n := 1) f₀ h₀ z :=
  Subtype.ext (Prod.ext rfl (congrFun h z.2))

/-- **The solution set of `F`**: the points `(t, x)` with `f_t(x) = 0`. -/
theorem mem_solutionSet_arcSection (z : (A.cubeSEP 1).Obj) :
    z ∈ solutionSet (A.cubeSEP 1).P (arcSection f hf) ↔ z.2 ∈ solutionSet A.P (f (cubeT z)) :=
  ⟨fun h => congrArg (fun q : (A.cubeSEP 1).W => (cubeVal q).2) h, fun h => Subtype.ext (Prod.ext rfl h)⟩

/-- **The solution set of `F` is compact** if it corresponds to a compact subset of `[0, 1] × Z` for an open embedding of the
orbit space `|X|` into a space `Z`. -/
theorem hasCompactSolutionSetEp_arcSection {Z : Type*} [TopologicalSpace Z] {γ : A.X.OrbitSpace → Z} (hγ : IsOpenEmbedding γ)
    {K : Set (unitInterval × Z)} (hK : IsCompact K) (hr : ∀ p ∈ K, p.2 ∈ range γ)
    (h : ∀ (t : unitInterval) (x : A.Obj), x ∈ solutionSet A.P (f t) ↔ (t, γ (A.X.π x)) ∈ K) :
    (A.cubeSEP 1).E.HasCompactSolutionSetEp (arcSection f hf) := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PMor
  have h1 : IsCompact (Prod.map (id : unitInterval → unitInterval) γ ⁻¹' K) := by
    refine (IsInducing.isCompact_preimage_iff (IsInducing.id.prodMap hγ.isInducing) ?_).2 hK
    rintro ⟨t, z⟩ hp
    obtain ⟨ξ, hξ⟩ := hr _ hp
    exact ⟨(t, ξ), Prod.ext rfl hξ⟩
  have h2 : Continuous fun p : unitInterval × A.X.OrbitSpace => A.X.cubeOrbitMap 1 (fun _ => p.1, p.2) :=
    (A.X.continuous_cubeOrbitMap 1).comp ((continuous_pi fun _ => continuous_fst).prodMk continuous_snd)
  have h3 := h1.image h2
  have e : (fun p : unitInterval × A.X.OrbitSpace => A.X.cubeOrbitMap 1 (fun _ => p.1, p.2)) ''
      (Prod.map (id : unitInterval → unitInterval) γ ⁻¹' K) =
      (A.cubeSEP 1).X.π '' solutionSet (X := (A.cubeSEP 1).Obj) (A.cubeSEP 1).P (arcSection f hf) := by
    ext w
    constructor
    · rintro ⟨⟨t, ξ⟩, hp, rfl⟩
      obtain ⟨x, rfl⟩ := A.X.surjective_π ξ
      exact ⟨(fun _ => t, x), (mem_solutionSet_arcSection f hf (show (A.cubeSEP 1).Obj from (fun _ => t, x))).2 ((h t x).2 hp), rfl⟩
    · rintro ⟨⟨q, x⟩, hz, rfl⟩
      refine ⟨(q 0, A.X.π x), (h (q 0) x).1 ((mem_solutionSet_arcSection f hf (show (A.cubeSEP 1).Obj from (q, x))).1 hz), ?_⟩
      refine congrArg (fun q : Fin 1 → unitInterval => (A.X.cubeProd 1).π (q, x)) (funext fun j => ?_)
      exact congrArg q (Subsingleton.elim 0 j)
  unfold EpStrongBundle.HasCompactSolutionSetEp
  exact e ▸ h3

variable {f hf} {f₀ f₁ : A.Obj → A.W}

/-- **`F` is a tame sc-Fredholm section** if the family is constant near the ends, the sections at the ends are tame
sc-Fredholm sections, and `F` has the property near the points with `0 < t < 1`. -/
theorem isScFredholmSectionTame_arcSection (h₀ : A.B.IsScFredholmSectionTame f₀) (h₁ : A.B.IsScFredholmSectionTame f₁)
    (e₀ : ∀ t < 1 / 3, f t = f₀) (e₁ : ∀ t, 2 / 3 < t → f t = f₁)
    (hloc : ∀ z : (A.cubeSEP 1).Obj, 0 < cubeT z → cubeT z < 1 → IsTameFredholmAt (A.cubeSEP 1).B (arcSection f hf) z) :
    (A.cubeSEP 1).B.IsScFredholmSectionTame (arcSection f hf) := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := A.B.paracompactSpace_pullback ((cubePolyfold 1).prod A.X.PObj)
    (Prod.snd : (Fin 1 → unitInterval) × A.Obj → A.Obj)
  refine isScFredholmSectionTame_of_forall_at (isSection_arcSection f hf) fun z => ?_
  have ht0 : 0 ≤ cubeT z := (z.1 0).2.1
  have ht1 : cubeT z ≤ 1 := (z.1 0).2.2
  rcases lt_or_ge (cubeT z) (1 / 3) with hz | hz
  · have h2 : (A.cubeSEP 1).B.IsScFredholmSectionTame (cubeLiftEp (n := 1) f₀ h₀.isScSmooth.1) :=
      IsScFredholmSectionTame.paramCube (n := 1) h₀
    exact (isTameFredholmAt_of_tame h2 z).congr (isOpen_cubeT_lt (A := A) (1 / 3))
      (fun y hy => arcSection_eq_cubeLiftEp f hf _ (e₀ _ hy)) (isSection_arcSection f hf) h2.isScSmooth.1 hz
  rcases lt_or_ge (2 / 3) (cubeT z) with hz' | hz'
  · have h2 : (A.cubeSEP 1).B.IsScFredholmSectionTame (cubeLiftEp (n := 1) f₁ h₁.isScSmooth.1) :=
      IsScFredholmSectionTame.paramCube (n := 1) h₁
    exact (isTameFredholmAt_of_tame h2 z).congr (isOpen_lt_cubeT (A := A) (2 / 3))
      (fun y hy => arcSection_eq_cubeLiftEp f hf _ (e₁ _ hy)) (isSection_arcSection f hf) h2.isScSmooth.1 hz'
  · exact hloc z (by linarith) (by linarith)

/-- **`F` is an sc-Fredholm section functor.** -/
theorem isScFredholmSectionFunctor_arcSection (hfun : ∀ t, A.E.IsFunctorialSection (hf t))
    (h : (A.cubeSEP 1).B.IsScFredholmSectionTame (arcSection f hf)) :
    (A.cubeSEP 1).E.IsScFredholmSectionFunctor (arcSection f hf) :=
  ⟨⟨h.isScSmooth, isFunctorialSection_arcSection f hf hfun⟩, h.toIsScFredholmSection⟩

/-- **The arc of sc-Fredholm sections from `f₀` to `f₁`.** -/
def arcHomotopy (h₀ : A.B.IsScFredholmSectionTame f₀) (h₁ : A.B.IsScFredholmSectionTame f₁)
    (hfun : ∀ t, A.E.IsFunctorialSection (hf t)) (e₀ : ∀ t < 1 / 3, f t = f₀) (e₁ : ∀ t, 2 / 3 < t → f t = f₁)
    (hloc : ∀ z : (A.cubeSEP 1).Obj, 0 < cubeT z → cubeT z < 1 → IsTameFredholmAt (A.cubeSEP 1).B (arcSection f hf) z)
    (hc : (A.cubeSEP 1).E.HasCompactSolutionSetEp (arcSection f hf)) :
    SectionHomotopy h₀.isScSmooth.1 h₁.isScSmooth.1 where
  F := arcSection f hf
  isTame := isScFredholmSectionTame_arcSection h₀ h₁ e₀ e₁ hloc
  isFredholm := isScFredholmSectionFunctor_arcSection hfun (isScFredholmSectionTame_arcSection h₀ h₁ e₀ e₁ hloc)
  eq_zero _ hz := arcSection_eq_cubeLiftEp f hf _ (e₀ _ hz)
  eq_one _ hz := arcSection_eq_cubeLiftEp f hf _ (e₁ _ hz)
  isCompact := hc

end Arc

/-! ### The local property from the pieces -/

section Pieces

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

/-- **A family `s_t`, `t ∈ ℝ`, of sections of `Y → X` is a tame sc-Fredholm section over `ℝ × X`**: the section
`(t, x) ↦ ((t, x), s_t(x))` of the pull-back of `Y` along the projection `ℝ × X → X` is a tame sc-Fredholm section. -/
def IsTameFredholmArc (B : StrongBundle PX P) (s : ℝ → X → Y) (hs : ∀ t, IsSection P (s t)) : Prop :=
  haveI := MPolyfold.paracompactSpace_prod (rnPolyfold 1) PX
  haveI := B.paracompactSpace_pullback ((rnPolyfold 1).prod PX) (Prod.snd : (Fin 1 → ℝ) × X → X)
  (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScFredholmSectionTame
    (pullbackLift (Prod.snd : (Fin 1 → ℝ) × X → X) (fun z => s (z.1 0) z.2) fun z => hs _ z.2)

end Pieces

section Sigma

variable {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}
  [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})] (B : ∀ i, StrongBundle (PX i) (p i))
  [ParacompactSpace ((Fin 1 → unitInterval) × Σ i, X i)]
  [ParacompactSpace (pullbackSpace (sigmaBundleProj p) (Prod.snd : (Fin 1 → unitInterval) × (Σ i, X i) → Σ i, X i))]

/-- **The pieces determine the local property**: for a family of sections `s_{t, i}` of the pieces `Y_i → X_i` which are tame
sc-Fredholm sections over `ℝ × X_i`, the section `(t, (i, x)) ↦ ((t, (i, x)), (i, s_{t, i}(x)))` over `[0, 1] × (⨆ X_i)` is
one near the points with `0 < t < 1`. -/
theorem isTameFredholmAt_arc_sigma (s : ℝ → ∀ i, X i → Y i) (hs : ∀ t i, IsSection (p i) (s t i))
    (h : ∀ i, IsTameFredholmArc (B i) (fun t => s t i) fun t => hs t i)
    (z : (Fin 1 → unitInterval) × Σ i, X i) (h0 : 0 < (z.1 0 : ℝ)) (h1 : (z.1 0 : ℝ) < 1) :
    IsTameFredholmAt ((StrongBundle.sigma B).pullback (MPolyfold.isScSmoothMap_snd (cubePolyfold 1) (MPolyfold.sigma PX)))
      (pullbackLift (Prod.snd : (Fin 1 → unitInterval) × (Σ i, X i) → Σ i, X i)
        (fun z => sigmaSection (s (z.1 0 : ℝ)) z.2) fun z => isSection_sigmaSection (hs _) z.2) z := by
  obtain ⟨q, ⟨i, x⟩⟩ := z
  have := MPolyfold.paracompactSpace_prod (rnPolyfold 1) (PX i)
  have := (B i).paracompactSpace_pullback ((rnPolyfold 1).prod (PX i)) (Prod.snd : (Fin 1 → ℝ) × X i → X i)
  have hd := isScDiffeoOn_cubeInterior 1
  let L := (sigmaMkLocalIso B i x).symm.prodParam hd
  have hg : ∀ y, (sigmaMkLocalIso B i x).g ⟨i, y⟩ = y := sigmaMkLocalIso_g_mk B i x
  have hz : L.ϕ (q, ⟨i, x⟩) = (fun j => (q j : ℝ), x) := Prod.ext rfl (hg x)
  refine IsTameFredholmAt.of_localIso L (f' := pullbackLift (Prod.snd : (Fin 1 → ℝ) × X i → X i)
    (fun z => s (z.1 0) i z.2) fun z => hs _ i z.2) ?_ (isSection_pullbackLift _) (isSection_pullbackLift _)
    (x := (q, ⟨i, x⟩)) ⟨fun j => ?_, x, rfl⟩ (isTameFredholmAt_of_tame (h i) _)
  · rintro ⟨r, _⟩ ⟨hr, y, rfl⟩
    have e : L.ϕ (r, ⟨i, y⟩) = (fun j => (r j : ℝ), y) := Prod.ext rfl (hg y)
    show _ = L.Ψ (pullbackLift _ _ _ (L.ϕ (r, ⟨i, y⟩)))
    rw [e]
    refine Subtype.ext (Prod.ext (Prod.ext (hd.left_inv r hr).symm ?_) rfl)
    exact congrArg (Sigma.mk i) (hs (r 0 : ℝ) i y).symm
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨h0, h1⟩

end Sigma

end GWMemoir.General
