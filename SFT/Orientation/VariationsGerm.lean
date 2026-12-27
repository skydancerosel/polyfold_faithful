import SFT.Orientation.VariationsOr
import SFT.Building.MovedGerm

/-!
# Variations of the domain at a glued surface: the transition to another family

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 (Theorems 2.13 and 2.19); J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 10 and Section 18.3.

Let `F`, `F'` be two families of surfaces, `χ : α_{o₀} → α'_{o₀'}` an isomorphism of members, and `φ_o : α_o → α'_{μ(o)}` the germ of isomorphisms with `φ_{o₀} = χ` which takes the points `y_i` to the marked points `i` of `α'`. The parameters near `o₀` are `neckPar o₀ w`, `w = (z, e)`: the changes of the
lengths and twists of the necks, and the change of the deformation.

* `frM`: the isomorphisms `(α_{o₀}, j*(w)) → α_o` for `o = neckPar o₀ w`; `NeckAlong`: a smooth family of parameters of this form; `NeckAlong.coreSmoothAt`, `NeckAlong.exists_iso`.
* `mk_transition`: the derivative of a family of parameters `ν`, such that `(Y, k(w)) ≅ (Y', k'(ν(w)))`, on the classes. The points of `Y` which are kept may be fewer than those which define the variations at `Y`.
* **`germ_mk_variation`**: the derivative of `μ` takes the variation `δ` at `α_{o₀}` to the variation at `α'_{o₀'}` whose class is the image under `χ` of the class of `δ`, for the marked points of `α'`. Points of `α` which are no longer marked in `α'` are allowed.
* `neckAlong_of_isEmpty`: the form of `ν` if `α'` has no nodes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily

noncomputable section

namespace SFT.Orientation

/-! ## 1. The derivative of a transition on the classes -/

section Transition

variable {m : ℕ} {Y Y' : NodalSurface m} {Z : Set Y.S} {Z' : Set Y'.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- **The derivative of the transition to another family, on the classes.** The forms `A_v`, `A'_v` are the derivatives of families `k(w)`, `k'(v)` of complex structures, and `g_w : (Y, k(w)) → (Y', k'(ν(w)))` are isomorphisms, smooth off the nodal points, which are equal to `ψ = g_0` at the points of `Z`.
Nothing is assumed on the classes of the `A_v`: `Z` may be smaller than the set of all marked points. -/
theorem mk_transition {A : V → Omega01 Y.j} {A' : V' → Omega01 Y'.j} (hZf : Z.Finite) {k : V → AlmostComplexStructure E2 Y.S} {k' : V' → AlmostComplexStructure E2 Y'.S} (hk : SmoothJ k 0) (hk' : SmoothJ k' 0) (hk0 : k 0 = Y.j) (hk0' : k' 0 = Y'.j)
    (hA : ∀ v x, (A v).val x = fderiv ℝ (fun w => (k w).J x) 0 v) (hA' : ∀ v x, (A' v).val x = fderiv ℝ (fun w => (k' w).J x) 0 v) {ν : V → V'} (hν : ContDiffAt ℝ ∞ ν 0) (hν0 : ν 0 = 0)
    (ψ : Y.Iso Y') (hZ : MapsTo ψ.φ.symm Z' Z) {g : V → Y.S → Y'.S} (hiso : ∀ᶠ w in 𝓝 (0 : V), ∃ Φ : (withJ Y (k w)).Iso (withJ Y' (k' (ν w))), ∀ p, Φ.φ p = g w p) (h0 : ∀ p, g 0 p = ψ.φ p)
    (hfix : ∀ᶠ w in 𝓝 (0 : V), ∀ z ∈ Z, z ∉ nodalPts Y → g w z = ψ.φ z) (hoff : ∀ p ∉ nodalPts Y, ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : V × Y.S => g z.1 z.2) (0, p)) (δ : V) :
    General.H1.mk Y'.j Z' (A' (fderiv ℝ ν 0 δ)) = General.H1.map ψ.holo hZ (General.H1.mk Y.j Z (A δ)) := by
  have hkν : SmoothJ (fun w => k' (ν w)) 0 := SmoothFamilyAt.comp (A := fun v => (k' v).J) (by rw [hν0]; exact hk') hν
  let k'' : V → AlmostComplexStructure E2 Y.S := fun w => pushJ ψ.φ.symm (k' (ν w))
  have hk'' : SmoothJ k'' 0 := smoothJ_pushJ ψ hkν
  have hk0'' : k'' 0 = Y.j := by
    refine acs_ext fun q => pushJ_symm_eq ψ ?_
    rw [hν0, hk0']
  have hiso' : ∀ᶠ w in 𝓝 (0 : V), ∃ Φ : (withJ Y (k w)).Iso (withJ Y (k'' w)), ∀ p, Φ.φ p = ψ.φ.symm (g w p) := by
    filter_upwards [hiso] with w ⟨Φ, hΦ⟩
    let ψ' : (withJ Y (k'' w)).Iso (withJ Y' (k' (ν w))) := { ψ with holo := isHolDiffeo_pushJ_symm ψ.φ (k' (ν w)) }
    exact ⟨Φ.trans ψ'.symm, fun p => congrArg ψ.φ.symm (hΦ p)⟩
  obtain ⟨C, hC, hC'⟩ : ∃ C ∈ imDbar Y.j Z, ∀ p, C.val p = (KSfield k hk δ).val p - (KSfield k'' hk'' δ).val p := by
    obtain ⟨C, hC, hC'⟩ := comparison_of_isomorphisms (g := fun w p => ψ.φ.symm (g w p)) hZf hk hk'' (hk0.trans hk0''.symm) hiso' (fun p => by rw [h0]; exact ψ.φ.symm_apply_apply p) (hfix.mono fun w hw z hz hn => by rw [hw z hz hn]; exact ψ.φ.symm_apply_apply z)
      (fun p hp => ψ.φ.symm.contMDiffAt.comp ((0 : V), p) (hoff p hp)) δ
    obtain ⟨B, hB, hB'⟩ := imDbar_cast hk0'' hC
    exact ⟨B, hB, fun p => (hB' p).trans (hC' p)⟩
  have key : Omega01.push ψ.holo (A δ - C) = A' (fderiv ℝ ν 0 δ) := by
    have h2 := KSfield_push (ContinuousLinearMap.id ℝ V) hk'' hkν ψ.φ (Eventually.of_forall fun w => isHolDiffeo_pushJ_symm ψ.φ (k' (ν w))) δ
    refine Omega01.ext fun y u => ?_
    have h3 := congrArg (fun B : Omega01 (k' (ν 0)) => B.val y u) h2
    replace h3 := h3.trans (Omega01.push_apply _ (KSfield k'' hk'' δ) y u)
    refine (Omega01.push_apply ψ.holo (A δ - C) y u).trans ?_
    have h4 : (A δ - C).val (ψ.φ.symm y) = (KSfield k'' hk'' δ).val (ψ.φ.symm y) := by
      change (A δ).val _ - C.val _ = _
      rw [hC', hA]; exact sub_sub_cancel _ _
    rw [h4, hA']
    refine h3.symm.trans ?_
    have h5 : HasFDerivAt (fun v => (k' v).J y) (fderiv ℝ (fun v => (k' v).J y) 0) (ν 0) := by rw [hν0]; exact ((SmoothFamilyAt.contDiffAt hk' y).differentiableAt (by simp)).hasFDerivAt
    have h6 := (h5.comp (0 : V) (hν.differentiableAt (by simp)).hasFDerivAt).fderiv
    exact congrArg (fun T : V →L[ℝ] E2 →L[ℝ] E2 => T δ u) h6
  have h7 : General.H1.mk Y.j Z (A δ - C) = General.H1.mk Y.j Z (A δ) :=
    (map_sub (imDbar Y.j Z).mkQ _ _).trans (by rw [show (imDbar Y.j Z).mkQ C = 0 from (Submodule.Quotient.mk_eq_zero _).2 hC, sub_zero]; rfl)
  rw [← key, ← h7]; rfl

end Transition

/-! ## 2. The members near `o₀` on the fixed surface `α_{o₀}` -/

section Frozen

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (o₀ : F.O)

/-- **The isomorphism `(α_{o₀}, j*(w)) → α_o`** for `o = neckPar o₀ w`. -/
def frM (o : F.O) (ζ : F.𝒟.Glued (F.c .exponential o₀)) : F.𝒟.Glued (F.c .exponential o) :=
  innerMap F.𝒟 twoScale (F.c .exponential o) (thaw (frozenTwist (short_exponential F) o₀) (F.gpar .exponential o).2 ζ)

lemma frM_shift (t : F.FrozenPar o₀) : frM o₀ (shift t) = frozenMap (short_exponential F) o₀ t := rfl

open Classical in
/-- The parameter of the frozen family of the memoir. -/
def frozenS (w : F.Npar o₀ × F.𝔡.E) : F.FrozenPar o₀ := if h : addPar o₀ (neckShift o₀ w) ∈ F.O then ⟨neckShift o₀ w, h⟩ else F.frozenZero o₀

lemma eventually_frozenS : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), (frozenS o₀ w).1 = neckShift o₀ w ∧ (shift (frozenS o₀ w)).1 = neckPar o₀ w := by
  filter_upwards [eventually_neckO o₀] with w hw
  have h1 : addPar o₀ (neckShift o₀ w) ∈ F.O := by rw [addPar_neckShift, ← hw]; exact (neckO o₀ w).2
  have h2 : (frozenS o₀ w).1 = neckShift o₀ w := congrArg Subtype.val (dif_pos h1)
  exact ⟨h2, (congrArg (addPar o₀) h2).trans (addPar_neckShift o₀ w)⟩

lemma frozenS_zero : frozenS o₀ 0 = F.frozenZero o₀ := Subtype.ext ((eventually_frozenS o₀).self_of_nhds.1.trans (neckShift_zero o₀))

lemma continuousAt_frozenS : ContinuousAt (frozenS o₀) 0 := by
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  exact ((contDiffAt_neckShift o₀).continuousAt).congr ((eventually_frozenS o₀).mono fun w h => h.1.symm)

lemma frozenJ_frozenS : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), frozenJ (short_exponential F) o₀ (frozenS o₀ w).1 = neckJ o₀ w := by
  filter_upwards [eventually_frozenS o₀, eventually_frozenJ o₀] with w h h'
  rw [h.1, h']

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A smooth family of parameters `O(w) = neckPar o₀ (ν(w))`** with `O(0) = o₀`. -/
structure NeckAlong (O : W → F.O) (ν : W → F.Npar o₀ × F.𝔡.E) : Prop where
  smooth : ContDiffAt ℝ ∞ ν 0
  zero : ν 0 = 0
  eq : ∀ᶠ w in 𝓝 0, (O w).1 = neckPar o₀ (ν w)

theorem neckAlong_neckO : NeckAlong o₀ (neckO o₀) id := ⟨contDiffAt_id, rfl, eventually_neckO o₀⟩

namespace NeckAlong

variable {o₀} {O : W → F.O} {ν : W → F.Npar o₀ × F.𝔡.E} (h : NeckAlong o₀ O ν)
include h

lemma tendsto : Tendsto ν (𝓝 0) (𝓝 0) := by simpa only [h.zero] using h.smooth.continuousAt.tendsto

lemma eventually_shift : ∀ᶠ w in 𝓝 0, O w = shift (frozenS o₀ (ν w)) := by
  filter_upwards [h.eq, h.tendsto.eventually (eventually_frozenS o₀)] with w a b using Subtype.ext (a.trans b.2.symm)

lemma base : O 0 = o₀ := Subtype.ext (by rw [h.eq.self_of_nhds, h.zero, neckPar_zero])

/-- The isomorphisms form a core-smooth family. -/
theorem coreSmoothAt : CoreSmoothAt F.𝒟 F.𝒟 id (fun _ : W => F.c .exponential o₀) (fun w => F.c .exponential (O w)) (fun w => frM o₀ (O w)) 0 := by
  have hs : ContinuousAt (fun w => frozenS o₀ (ν w)) 0 := ContinuousAt.comp (g := frozenS o₀) (by rw [h.zero]; exact continuousAt_frozenS o₀) h.smooth.continuousAt
  have h1 : CoreSmoothAt F.𝒟 F.𝒟 (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E) (fun _ => F.c .exponential o₀) (fun t => F.c .exponential (shift t)) (frozenMap (short_exponential F) o₀) (frozenS o₀ (ν 0)) := by
    rw [h.zero, frozenS_zero]; exact coreSmoothAt_frozenMap _ o₀
  have h2 : ContDiffAt ℝ ∞ (fun w => neckShift o₀ (ν w)) (id (0 : W)) := ContDiffAt.comp (0 : W) (g := neckShift o₀) (by rw [h.zero]; exact contDiffAt_neckShift o₀) h.smooth
  have h3 := (CoreSmoothAt.pullback (s := fun w => frozenS o₀ (ν w)) (t₀ := (0 : W)) h1 hs).mono (θ' := id) h2 (h.tendsto.eventually ((eventually_frozenS o₀).mono fun w a => a.1))
  intro p₀ hp hn
  obtain ⟨G, g1, g2, g3⟩ := h3 p₀ hp hn
  refine ⟨G, g1, g2, ?_⟩
  filter_upwards [g3, continuousAt_fst.eventually h.eventually_shift] with z a b
  have key : ∀ o : F.O, o = shift (frozenS o₀ (ν z.1)) → G (id z.1, z.2) ∈ F.𝒟.dom (F.c .exponential o) ∧ F.𝒟.proj (F.c .exponential o) (G (id z.1, z.2)) = frM o₀ o (F.𝒟.proj (F.c .exponential o₀) z.2) := by
    rintro _ rfl; exact a
  exact key _ b

/-- **The isomorphisms `(α_{o₀}, j*(ν(w))) → α_{O(w)}`.** They are the identity off the discs. -/
theorem exists_iso : ∀ᶠ w in 𝓝 0, (∃ Φ : (withJ (F.surf .exponential o₀).X (neckJ o₀ (ν w))).Iso (F.surf .exponential (O w)).X, ∀ ζ, Φ.φ ζ = frM o₀ (O w) ζ) ∧
    ∀ p, (∀ x, p ∉ F.𝒟.cdisk x 1) → frM o₀ (O w) (F.𝒟.proj (F.c .exponential o₀) p) = F.𝒟.proj (F.c .exponential (O w)) p := by
  have h1 : ∀ᶠ w in 𝓝 0, (F.gpar .exponential (shift (frozenS o₀ (ν w)))).2.1 ∈ (frozenTwist (short_exponential F) o₀).V := by
    have h2 := (continuousAt_frozenS o₀).eventually (by rw [frozenS_zero]; exact eventually_shift_mem (short_exponential F) o₀)
    exact h.tendsto.eventually h2
  filter_upwards [h1, h.eventually_shift, h.tendsto.eventually (frozenJ_frozenS o₀)] with w a b c
  obtain ⟨φ, hφ⟩ := exists_iso_frozenMap (short_exponential F) o₀ a
  have key : ∀ (o : F.O) (k : AlmostComplexStructure E2 (F.surf .exponential o₀).X.S), o = shift (frozenS o₀ (ν w)) → k = frozenJ (short_exponential F) o₀ (frozenS o₀ (ν w)).1 →
      (∃ Φ : (withJ (F.surf .exponential o₀).X k).Iso (F.surf .exponential o).X, ∀ ζ, Φ.φ ζ = frM o₀ o ζ) ∧ ∀ p, (∀ x, p ∉ F.𝒟.cdisk x 1) → frM o₀ o (F.𝒟.proj (F.c .exponential o₀) p) = F.𝒟.proj (F.c .exponential o) p := by
    rintro _ _ rfl rfl
    exact ⟨⟨φ.1, hφ⟩, fun p hp => frozenMap_core (short_exponential F) o₀ (frozenS o₀ (ν w)) hp⟩
  exact key _ _ b c.symm

/-- At `w = 0` they are the identity. -/
theorem apply_zero {p : α.X.S} (hp : p ∈ F.𝒟.dom (F.c .exponential o₀)) : frM o₀ (O 0) (F.𝒟.proj (F.c .exponential o₀) p) = F.𝒟.proj (F.c .exponential (O 0)) p := by
  have key : ∀ o : F.O, o = shift (F.frozenZero o₀) → frM o₀ o (F.𝒟.proj (F.c .exponential o₀) p) = F.𝒟.proj (F.c .exponential o) p := by
    rintro _ rfl; exact frozenMap_zero (short_exponential F) o₀ hp
  exact key _ (h.base.trans (LocalFamily.shift_zero o₀).symm)

end NeckAlong

end Frozen

/-! ## 3. The germ between two families -/

section Germ

variable {L : Type} {α : MarkedSurface L} {α' : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily α'} {o₀ : F.O} {o₀' : F'.O} {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S}

/-- The parameters `(neckPar o₀ w, y)`. -/
def neckT (o₀ : F.O) (y : α'.marks → α.X.S) (w : F.Npar o₀ × F.𝔡.E) : DomainPar F.𝒟 α'.marks := ptPar F (neckO o₀ w) y

lemma neckT_zero : neckT o₀ y 0 = ptPar F o₀ y := by rw [neckT, neckO_zero]

lemma smoothInto_neckT : SmoothInto (neckT o₀ y) 0 := smoothInto_ptPar F (contDiffAt_neckO o₀) fun _ => contMDiffAt_const

/-- The points of a glued surface which are nodal. -/
lemma nodal_proj {o : F.O} {p : α.X.S} (hp : p ∈ F.𝒟.dom (F.c .exponential o)) (hn : p ∈ nodalPts α.X) : F.𝒟.proj (F.c .exponential o) p ∈ nodalPts (F.surf .exponential o).X :=
  (proj_mem_nodalPts_iff (𝒟 := F.𝒟) (c := F.c .exponential o) hp).2 hn

variable (g : PtGerm χ y)

/-- The maps `(α_{o₀}, j*(w)) → (α'_{o₀'}, j*(ν(w)))` given by the germ. -/
def germMap (w : F.Npar o₀ × F.𝔡.E) (ζ : F.𝒟.Glued (F.c .exponential o₀)) : F'.𝒟.Glued (F'.c .exponential o₀') :=
  invFam (fun w => frM o₀' (g.μ (neckT o₀ y w))) w (g.φ (neckT o₀ y w) (frM o₀ (neckO o₀ w) ζ))

/-- **The maps `germMap`** are isomorphisms `(α_{o₀}, j*(w)) → (α'_{o₀'}, j*(ν(w)))`; `germMap 0 = χ`; the points which go to the marked points of `α'` do not move; the maps are smooth off the nodal points. -/
theorem germMap_spec [Finite α'.marks] (hy : IsStartPt χ y) (hyd : ∀ i x, y i ∉ F.𝒟.cdisk x 1) {ν : F.Npar o₀ × F.𝔡.E → F'.Npar o₀' × F'.𝔡.E} (h' : NeckAlong o₀' (fun w => g.μ (neckT o₀ y w)) ν)
    {Z : Set (F.surf .exponential o₀).X.S} (hZ : Z = χ.φ ⁻¹' (F'.surf .exponential o₀').Z) :
    (∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∃ Φ : (withJ (F.surf .exponential o₀).X (neckJ o₀ w)).Iso (withJ (F'.surf .exponential o₀').X (neckJ o₀' (ν w))), ∀ p, Φ.φ p = germMap g w p) ∧
    (∀ p, germMap g 0 p = χ.φ p) ∧
    (∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∀ z ∈ Z, z ∉ nodalPts (F.surf .exponential o₀).X → germMap g w z = χ.φ z) ∧
    ∀ p ∉ nodalPts (F.surf .exponential o₀).X, ContMDiffAt (𝓘(ℝ, F.Npar o₀ × F.𝔡.E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : (F.Npar o₀ × F.𝔡.E) × (F.surf .exponential o₀).X.S => germMap g z.1 z.2) (0, p) := by
  have h := neckAlong_neckO o₀
  have hT0 : Tendsto (neckT o₀ y) (𝓝 0) (𝓝 (ptPar F o₀ y)) := by
    have := (smoothInto_neckT (o₀ := o₀) (y := y)).continuousAt
    rwa [ContinuousAt, neckT_zero] at this
  have ev := hT0.eventually g.smooth
  -- the isomorphisms
  have hinv : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∀ ζ, invFam (fun w => frM o₀' (g.μ (neckT o₀ y w))) w (frM o₀' (g.μ (neckT o₀ y w)) ζ) = ζ := by
    filter_upwards [h'.exists_iso] with w ⟨⟨Φ, hΦ⟩, _⟩
    exact leftInverse_invFun (f := frM o₀' (g.μ (neckT o₀ y w))) fun a b hab => Φ.φ.injective ((hΦ a).trans (hab.trans (hΦ b).symm))
  have hiso : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∃ Φ : (withJ (F.surf .exponential o₀).X (neckJ o₀ w)).Iso (withJ (F'.surf .exponential o₀').X (neckJ o₀' (ν w))), ∀ p, Φ.φ p = germMap g w p := by
    filter_upwards [h.exists_iso, ev, h'.exists_iso, hinv] with w ⟨⟨Φ₁, h1⟩, _⟩ h2 ⟨⟨Φ₃, h3⟩, _⟩ h4
    obtain ⟨Φ₂, h2⟩ := h2.iso
    let Φ₂' : (F.surf .exponential (neckO o₀ w)).X.Iso (F'.surf .exponential (g.μ (neckT o₀ y w))).X := Φ₂.1
    refine ⟨(Φ₁.trans Φ₂').trans Φ₃.symm, fun p => ?_⟩
    have e1 : Φ₂'.φ (Φ₁.φ p) = g.φ (neckT o₀ y w) (frM o₀ (neckO o₀ w) p) := (h2 _).trans (congrArg _ (h1 p))
    have e2 : ∀ ζ, Φ₃.φ.symm ζ = invFam (fun w => frM o₀' (g.μ (neckT o₀ y w))) w ζ := fun ζ => (h4 _).symm.trans (congrArg _ ((h3 _).symm.trans (Φ₃.φ.apply_symm_apply ζ)))
    exact (congrArg Φ₃.φ.symm e1).trans (e2 _)
  -- the value at the centre
  have h0 : ∀ p, germMap g 0 p = χ.φ p := fun p => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential o₀)) p
    obtain ⟨q, hq, hpq⟩ := GluingRel.exists_rep (G := F'.𝒟.plumb (F'.c .exponential o₀')) (χ.φ (F.𝒟.proj (F.c .exponential o₀) p))
    have key : ∀ o : F.O, o = o₀ → g.φ (ptPar F o y) (F.𝒟.proj (F.c .exponential o) p) = F'.𝒟.proj (F'.c .exponential (g.μ (ptPar F o y))) q := by
      rintro _ rfl; exact g.start_φ _ q hq hpq.symm
    have e1 : g.φ (neckT o₀ y 0) (frM o₀ (neckO o₀ 0) (F.𝒟.proj (F.c .exponential o₀) p)) = frM o₀' (g.μ (neckT o₀ y 0)) (F'.𝒟.proj (F'.c .exponential o₀') q) :=
      ((congrArg _ (h.apply_zero hp)).trans (key _ (neckO_zero o₀))).trans (h'.apply_zero hq).symm
    exact (congrArg _ e1).trans ((hinv.self_of_nhds _).trans hpq)
  -- the marked points
  have hfix : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∀ z ∈ Z, z ∉ nodalPts (F.surf .exponential o₀).X → germMap g w z = χ.φ z := by
    filter_upwards [h.exists_iso, hT0.eventually (g.apply_point hy), h'.exists_iso, hinv] with w ⟨_, h1⟩ h2 ⟨_, h3⟩ h4 z hz hn
    rw [hZ] at hz
    rcases hz with hz | hz
    · obtain ⟨l, i, hi, hiz⟩ := mem_iUnion.1 hz
      let i' : α'.marks := ⟨i, mem_iUnion_of_mem l hi⟩
      have e0 : z = F.𝒟.proj (F.c .exponential o₀) (y i') := χ.φ.injective (hiz.symm.trans (hy.apply i').symm)
      have hid : ∀ x, i ∉ F'.𝒟.cdisk x 1 := fun x hx => disjoint_left.1 F'.off_marks (mem_union.2 ⟨x, hx⟩) i'.2
      have e1 : g.φ (neckT o₀ y w) (frM o₀ (neckO o₀ w) z) = frM o₀' (g.μ (neckT o₀ y w)) (F'.𝒟.proj (F'.c .exponential o₀') i) := by
        rw [e0, h1 _ (hyd i'), h3 _ hid]; exact h2 i'
      exact (congrArg _ e1).trans ((h4 _).trans hiz)
    · refine absurd ?_ hn
      have := (nodalMap χ.symm ⟨_, hz⟩).2
      rwa [nodalMap_coe, show χ.symm.φ (χ.φ z) = z from χ.φ.symm_apply_apply z] at this
  -- smoothness
  have hoff : ∀ p ∉ nodalPts (F.surf .exponential o₀).X, ContMDiffAt (𝓘(ℝ, F.Npar o₀ × F.𝔡.E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : (F.Npar o₀ × F.𝔡.E) × (F.surf .exponential o₀).X.S => germMap g z.1 z.2) (0, p) := fun p hp => by
    obtain ⟨p, hpd, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential o₀)) p
    have s1 := h.coreSmoothAt
    have s2 := (ev.self_of_nhds.smooth _ (neckT o₀ y) 0 rfl smoothInto_neckT).2
    have s3 := h'.coreSmoothAt
    have hpar : SmoothPar id (fun w => F'.c .exponential (g.μ (neckT o₀ y w))) 0 := by
      refine SmoothGluingPar.par (κ := .exponential) (a := fun w => F'.a (g.μ (neckT o₀ y w))) ?_
      exact ⟨fun w => (g.μ (neckT o₀ y w)).1.1, contDiffAt_fst.comp _ (ev.self_of_nhds.smooth _ (neckT o₀ y) 0 rfl smoothInto_neckT).1, Eventually.of_forall fun _ => rfl⟩
    have s4 := coreSmoothAt_symm s3 continuousAt_const hpar (by
      obtain ⟨⟨Φ, hΦ⟩, _⟩ := h'.exists_iso.self_of_nhds
      have e : neckJ o₀' (ν 0) = (F'.surf .exponential o₀').X.j := by rw [h'.zero, neckJ_zero]
      refine ⟨_, F'.agreesOn o₀', _, F'.agreesOn _, { φ := Φ.φ, holo := ?_, nodes := Φ.nodes, marked := Φ.marked }, hΦ⟩
      have key : ∀ k, k = neckJ o₀' (ν 0) → IsHolDiffeo (Φ.φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F'.surf .exponential o₀').X.S (F'.surf .exponential (g.μ (neckT o₀ y 0))).X.S ∞) k (F'.surf .exponential (g.μ (neckT o₀ y 0))).X.j := by
        rintro _ rfl; exact Φ.holo
      exact key _ e.symm) hinv
    have s5 := s4.comp' (s2.comp' s1 continuousAt_id) continuousAt_id
    exact contMDiffAt_of_coreSmoothAt_const (T := F.Npar o₀ × F.𝔡.E) (θ := id) s5 (g := germMap g) (fun s hs => by simpa using hs) (fun _ _ => rfl) hpd fun hn => hp (nodal_proj hpd hn)
  exact ⟨hiso, h0, hfix, hoff⟩

/-- **The derivative of the transition on the classes.** The germ `φ_o : α_o → α'_{μ(o)}` takes the points `y_i`, which lie off the discs of `F`, to the marked points `i` of `α'`; `μ(neckPar o₀ w) = neckPar o₀' (ν(w))`. Then the variation `Dν(0) δ` at `α'_{o₀'}` has the class `χ_*[δ]` in `H¹` of
`α'_{o₀'}` with the marked points of `α'`. -/
theorem germ_mk_variation (hF : IsUniformizing .exponential F) (hF' : IsUniformizing .exponential F') (hy : IsStartPt χ y) (hyd : ∀ i x, y i ∉ F.𝒟.cdisk x 1) {ν : F.Npar o₀ × F.𝔡.E → F'.Npar o₀' × F'.𝔡.E} (h' : NeckAlong o₀' (fun w => g.μ (neckT o₀ y w)) ν)
    {Z : Set (F.surf .exponential o₀).X.S} (hZ : Z = χ.φ ⁻¹' (F'.surf .exponential o₀').Z) (hZ' : MapsTo χ.φ.symm (F'.surf .exponential o₀').Z Z) (δ : F.Npar o₀ × F.𝔡.E) :
    General.H1.mk _ (F'.surf .exponential o₀').Z ((neckVar o₀' hF').A (fderiv ℝ ν 0 δ)) = General.H1.map χ.holo hZ' (General.H1.mk _ Z ((neckVar o₀ hF).A δ)) := by
  have : Finite α'.marks := hF'.adm.finite
  obtain ⟨hiso, h0, hfix, hoff⟩ := germMap_spec g hy hyd h' hZ
  have hZf : Z.Finite := by
    rw [hZ]; exact (MarkedSurface.finite_Z (F'.admissible hF'.adm .exponential o₀')).preimage χ.φ.injective.injOn
  exact mk_transition hZf (smoothJ_neckJ o₀) (smoothJ_neckJ o₀') (neckJ_zero o₀) (neckJ_zero o₀') (fun v x => neckVar_val o₀ hF v x) (fun v x => neckVar_val o₀' hF' v x) h'.smooth h'.zero χ hZ' hiso h0 hfix hoff δ

/-- **The transition to a chart without nodes at its centre.** If `α'` has no nodes, the only parameters at `α'_{o₀'}` are those of the deformation, and `ν(w) = (0, v'(w) - v'(0))`, `v'` the second component of `μ`. -/
theorem neckAlong_of_isEmpty [IsEmpty α'.X.nodes] : NeckAlong o₀' (fun w => g.μ (neckT o₀ y w)) fun w => ((0 : F'.Npar o₀'), (g.μ (neckT o₀ y w)).1.2 - o₀'.1.2) := by
  have e0 : g.μ (neckT o₀ y 0) = o₀' := by rw [neckT_zero]; exact g.start
  have h1 : ContDiffAt ℝ ∞ (fun w => (g.μ (neckT o₀ y w)).1) 0 := by
    have ev : IsSmoothGermAt .exponential (markLabel α') F' g.μ g.φ (neckT o₀ y 0) := by rw [neckT_zero]; exact g.smooth.self_of_nhds
    exact (ev.smooth _ (neckT o₀ y) 0 rfl smoothInto_neckT).1
  refine ⟨contDiffAt_const.prodMk ((contDiffAt_snd.comp _ h1).sub contDiffAt_const), ?_, Eventually.of_forall fun w => ?_⟩
  · rw [e0, sub_self]; rfl
  · refine Prod.ext (funext fun e => isEmptyElim e) ?_
    change _ = o₀'.1.2 + ((g.μ (neckT o₀ y w)).1.2 - o₀'.1.2)
    rw [add_sub_cancel]

end Germ

end SFT.Orientation
