import GWMemoir.P1Sol5
import GWMemoir.NTDom

/-!
# The component of degree one, and components parametrized by the standard sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2, 1.4, 1.5 and
§1.3 (pp. 3–8).

* `p1so_inv_smooth`, `p1so_diffeo`: the inverse function theorem on surfaces; a smooth bijection
  with injective differentials is a diffeomorphism.
* `P1soPar X x g`: `g : S² → S` is a biholomorphic parametrization of the component of `x` by the
  standard sphere; `P1soPar.comp`: composition with automorphisms of `S²`;
  `p1so_par_of_injOn`: the inverse of an injective non-constant holomorphic map is one.
* `P1soClass`: a map of the class `[ℙ¹]`; **`p1so_degree_one`**: a holomorphic map of this class is
  constant on all components but one, and that one is parametrized by the inverse of the map.  No
  uniformization is used for this component.
* **`p1so_union`**: a surface whose components are parametrized by standard spheres is, as a surface
  with almost complex structure, the disjoint union `NTSph k` of standard spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Smoothness of an inverse -/

section Inv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N]

/-- **The inverse function theorem on surfaces**: a right inverse `g` of `f` near `f(y)`, continuous
at `f(y)` with `g(f(y)) = y`, is smooth at `f(y)` if `f` is smooth at `y` with injective
differential. -/
theorem p1so_inv_smooth {f : M → N} {g : N → M} {y : M} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f y)
    (hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y : E2 →L[ℝ] E2))
    (hg : ContinuousAt g (f y)) (hgy : g (f y) = y) (hfg : ∀ᶠ q in 𝓝 (f y), f (g q) = q) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (f y) := by
  set ψ := extChartAt 𝓘(ℝ, E2) y with hψ
  set θ := extChartAt 𝓘(ℝ, E2) (f y) with hθ
  set F : E2 → E2 := fun v => θ (f (ψ.symm v)) with hF
  set G : E2 → E2 := fun w => ψ (g (θ.symm w)) with hG
  have hFs : ContDiffAt ℝ ∞ F (ψ y) := by
    have := (contMDiffAt_iff.1 hf).2
    rwa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at this
  have hFd : fderiv ℝ F (ψ y) = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y : E2 →L[ℝ] E2) := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    rfl
  set A : E2 ≃L[ℝ] E2 := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F (ψ y) : E2 →ₗ[ℝ] E2)
    (by rw [hFd]; exact hi)).toContinuousLinearEquiv with hA
  have hAd : HasFDerivAt F (A : E2 →L[ℝ] E2) (ψ y) :=
    (hFs.differentiableAt (by simp)).hasFDerivAt
  set e := hFs.toOpenPartialHomeomorph F hAd (by simp) with he
  have hes : ψ y ∈ e.source := hFs.mem_toOpenPartialHomeomorph_source hAd (by simp)
  have hFy : F (ψ y) = θ (f y) := by
    simp only [hF, hψ]; rw [extChartAt_to_inv]
  have hes' : ContDiffAt ℝ ∞ e.symm (θ (f y)) := by
    rw [← hFy]
    exact e.contDiffAt_symm (f₀' := A) (e.map_source hes)
      (by rw [show e.symm (F (ψ y)) = ψ y from e.left_inv hes]; exact hAd)
      (by rw [show e.symm (F (ψ y)) = ψ y from e.left_inv hes]; exact hFs)
  have hθc : ContinuousAt θ.symm (θ (f y)) := continuousAt_extChartAt_symm (f y)
  have hθy : θ.symm (θ (f y)) = f y := extChartAt_to_inv (f y)
  have hgc : ContinuousAt (fun w => g (θ.symm w)) (θ (f y)) :=
    ContinuousAt.comp (g := g) (by rw [hθy]; exact hg) hθc
  have hGc : ContinuousAt G (θ (f y)) := by
    refine ContinuousAt.comp (g := ψ) ?_ hgc
    rw [hθy, hgy]; exact continuousAt_extChartAt y
  have hGy : G (θ (f y)) = ψ y := by simp only [hG]; rw [hθy, hgy]
  have hev : G =ᶠ[𝓝 (θ (f y))] e.symm := by
    have h1 : ∀ᶠ w in 𝓝 (θ (f y)), G w ∈ e.source :=
      hGc.preimage_mem_nhds (by rw [hGy]; exact e.open_source.mem_nhds hes)
    have h2 : ∀ᶠ w in 𝓝 (θ (f y)), f (g (θ.symm w)) = θ.symm w := by
      have h4 : {q | f (g q) = q} ∈ 𝓝 (θ.symm (θ (f y))) := by rw [hθy]; exact hfg
      exact hθc.preimage_mem_nhds h4
    have h3 : ∀ᶠ w in 𝓝 (θ (f y)), g (θ.symm w) ∈ ψ.source := by
      refine hgc.preimage_mem_nhds ?_
      rw [hθy, hgy]; exact extChartAt_source_mem_nhds y
    filter_upwards [h1, h2, h3, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) (f y)]
      with w hw1 hw2 hw3 hw4
    have h4 : e (G w) = w := by
      change θ (f (ψ.symm (ψ (g (θ.symm w))))) = w
      rw [ψ.left_inv hw3, hw2, θ.right_inv hw4]
    rw [← h4, e.left_inv hw1, h4]
  rw [contMDiffAt_iff]
  refine ⟨hg, ?_⟩
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, hgy]
  exact hes'.congr_of_eventuallyEq hev

/-- **A smooth bijection with injective differentials is a diffeomorphism.** -/
theorem p1so_diffeo [CompactSpace M] [T2Space N] {Φ : M → N}
    (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Φ) (hb : Bijective Φ)
    (hd : ∀ y, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y : E2 →L[ℝ] E2)) :
    ∃ ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) N M ∞, ∀ y, ψ (Φ y) = y := by
  let e : M ≃ N := Equiv.ofBijective Φ hb
  let h : M ≃ₜ N := Continuous.homeoOfEquivCompactToT2 (f := e) hs.continuous
  have hsy : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ h.symm := by
    intro q
    obtain ⟨y, rfl⟩ := hb.2 q
    exact p1so_inv_smooth (hs y) (hd y) h.symm.continuous.continuousAt (h.symm_apply_apply y)
      (Eventually.of_forall fun q => h.apply_symm_apply q)
  exact ⟨{ toEquiv := e.symm, contMDiff_toFun := hsy, contMDiff_invFun := hs },
    fun y => e.symm_apply_apply y⟩

end Inv

/-! ## 2. Sphere parametrizations of a component -/

section Par

variable {m : ℕ}

/-- The differential of a map `S² → S`, in the standard coordinates of the tangent spaces. -/
def p1soDg (X : NodalSurface m) (g : S2 → X.S) (y : S2) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y

/-- **A biholomorphic parametrization of the component of `x` by the standard sphere
`(S², jStd)`.** -/
structure P1soPar (X : NodalSurface m) (x : X.S) (g : S2 → X.S) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g
  inj : Injective g
  range_eq : range g = connectedComponent x
  dinj : ∀ y, Injective (p1soDg X g y)
  holo : ∀ y v, p1soDg X g y (jStdMap y v) = X.j.J (g y) (p1soDg X g y v)

variable {X : NodalSurface m} {u : X.S → S2}

/-- **A component on which a holomorphic map is injective and not constant is a standard sphere**,
parametrized by the inverse of the map. -/
theorem p1so_par_of_injOn (hu : P1soHol X u) (x : X.S)
    (hN : ∀ y ∈ connectedComponent x, P1soNC X u y) (hi : InjOn u (connectedComponent x)) :
    ∃ g : S2 → X.S, P1soPar X x g ∧ ∀ q, u (g q) = q := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hsurj := p1so_surj hu x hN
  have : Nonempty X.S := ⟨x⟩
  set g : S2 → X.S := invFunOn u C with hg
  have hgC : ∀ q, g q ∈ C := fun q => by
    have : q ∈ u '' C := by rw [hsurj]; trivial
    exact invFunOn_mem this
  have hug : ∀ q, u (g q) = q := fun q => by
    have : q ∈ u '' C := by rw [hsurj]; trivial
    exact invFunOn_eq this
  have hgu : ∀ y ∈ C, g (u y) = y := fun y hy => hi (hgC _) hy (hug _)
  have hd : ∀ y ∈ C, Injective (p1soDu X u y) := fun y hy => p1so_inj_Du hu hCo hi hy
  have hgcont : ∀ y ∈ C, ContinuousAt g (u y) := fun y hy => by
    rw [ContinuousAt, hgu y hy]
    refine tendsto_iff_forall_eventually_mem.2 fun V hV => ?_
    filter_upwards [(hN y hy).opn (image_mem_map (inter_mem hV (hCo.mem_nhds hy)))] with q hq
    obtain ⟨y', hy', rfl⟩ := hq
    rw [hgu y' hy'.2]; exact hy'.1
  have hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g := fun q => by
    have := p1so_inv_smooth (hu.smooth (g q)) (hd _ (hgC q)) (hgcont _ (hgC q)) (hgu _ (hgC q))
      (Eventually.of_forall hug)
    rwa [hug] at this
  have hchain : ∀ q v, p1soDu X u (g q) (p1soDg X g q v) = v := fun q v => by
    have h1 := mfderiv_comp q ((hu.smooth (g q)).mdifferentiableAt (by simp))
      ((hgs q).mdifferentiableAt (by simp))
    have h2 : u ∘ g = id := funext hug
    rw [h2, mfderiv_id] at h1
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm
  refine ⟨g, ⟨hgs, fun a b h => by rw [← hug a, h, hug], ?_, fun q v w h => ?_, fun q v => ?_⟩, hug⟩
  · exact Subset.antisymm (range_subset_iff.2 hgC) fun y hy => ⟨u y, hgu y hy⟩
  · rw [← hchain q v, h, hchain]
  · apply hd _ (hgC q)
    rw [hchain, hu.holo, hchain, hug]

/-! ### Maps of the class `[ℙ¹]` -/

/-- **The class `[ℙ¹]`** (Memoir Definition 1.5): the total area `∫_S u*ω`, the sum over the
components, is the area of `S²`.  For the target `S²` a class `d [ℙ¹]` is determined by its
`ω`-area `d · area(S²)`, and the library lets a class enter through its area. -/
def P1soClass (X : NodalSurface m) (u : X.S → S2) : Prop :=
  ∑ᶠ C : ConnectedComponents X.S, X.area omS2 u C.out = p1soA

lemma p1so_area_congr_comp {x y : X.S} (h : connectedComponent x = connectedComponent y) :
    X.area omS2 u x = X.area omS2 u y := by
  rw [NodalSurface.area, NodalSurface.area, h]

lemma p1so_out_comp (x : X.S) :
    connectedComponent (Quotient.out (ConnectedComponents.mk x)) = connectedComponent x :=
  ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq (ConnectedComponents.mk x))

/-- **The component of degree one.**  A holomorphic map `S → S²` of the class `[ℙ¹]` is constant on
all components but one; that one is parametrized by the standard sphere through a biholomorphic
inverse of the map. -/
theorem p1so_degree_one (hu : P1soHol X u) (hcl : P1soClass X u) :
    ∃ (x₀ : X.S) (g : S2 → X.S), P1soPar X x₀ g ∧ (∀ q, u (g q) = q) ∧
      ∀ x, connectedComponent x ≠ connectedComponent x₀ →
        ∀ y ∈ connectedComponent x, u y = u x := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have hcl' : ∑ C : ConnectedComponents X.S, X.area omS2 u C.out = p1soA := by
    rw [← finsum_eq_sum_of_fintype]; exact hcl
  have hnn : ∀ x, 0 ≤ X.area omS2 u x := fun x =>
    p1na_area_nonneg_of_holo_on X u x fun y _ v => hu.holo y v
  have hex : ∃ x₀, ∀ y ∈ connectedComponent x₀, P1soNC X u y := by
    by_contra h
    push Not at h
    have h0 : ∀ C : ConnectedComponents X.S, X.area omS2 u C.out = 0 := fun C => by
      rcases p1so_component hu C.out with h1 | h1
      · exact p1so_area_const _ h1
      · obtain ⟨y, hy, hy'⟩ := h C.out; exact absurd (h1 y hy) hy'
    simp only [h0, Finset.sum_const_zero] at hcl'
    exact p1soA_pos.ne hcl'
  obtain ⟨x₀, hx₀⟩ := hex
  set C₀ := ConnectedComponents.mk x₀
  have ha₀ : X.area omS2 u C₀.out = X.area omS2 u x₀ := p1so_area_congr_comp (p1so_out_comp x₀)
  have hge := p1so_area_ge hu x₀ hx₀
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun C : ConnectedComponents X.S => X.area omS2 u C.out) (Finset.mem_univ C₀)
  rw [hcl'] at hsplit
  simp only [ha₀] at hsplit
  have hrest : 0 ≤ ∑ C ∈ Finset.univ.erase C₀, X.area omS2 u C.out :=
    Finset.sum_nonneg fun C _ => hnn _
  obtain ⟨g, hg, hug⟩ := p1so_par_of_injOn hu x₀ hx₀ (p1so_injOn hu x₀ hx₀ (by linarith))
  refine ⟨x₀, g, hg, hug, fun x hx => ?_⟩
  rcases p1so_component hu x with h1 | h1
  · exact h1
  · exfalso
    have hC : ConnectedComponents.mk x ≠ C₀ := fun h => hx (ConnectedComponents.coe_eq_coe.1 h)
    have h2 : X.area omS2 u x ≤ ∑ C ∈ Finset.univ.erase C₀, X.area omS2 u C.out := by
      rw [← p1so_area_congr_comp (u := u) (p1so_out_comp x)]
      exact Finset.single_le_sum (f := fun C : ConnectedComponents X.S => X.area omS2 u C.out)
        (fun C _ => hnn _) (Finset.mem_erase.2 ⟨hC, Finset.mem_univ _⟩)
    have h3 := p1so_area_ge hu x h1
    have := p1soA_pos
    linarith

variable {x : X.S} {g : S2 → X.S}

lemma P1soPar.mem (h : P1soPar X x g) (y : S2) : g y ∈ connectedComponent x := by
  rw [← h.range_eq]; exact mem_range_self y

/-- The differential of a map `S² → S²`, in the standard coordinates. -/
def p1soDs (f : S2 → S2) (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y

/-- Parametrizations composed with holomorphic automorphisms of `S²`. -/
theorem P1soPar.comp (h : P1soPar X x g) (A : HolAutS2) : P1soPar X x (g ∘ A.φ) := by
  have hc : ∀ y v, p1soDg X (g ∘ A.φ) y v =
      p1soDg X g (A.φ y) (p1soDs A.φ y v) := fun y v => by
    have h1 := mfderiv_comp y ((h.smooth (A.φ y)).mdifferentiableAt (by simp))
      ((A.smooth_φ y).mdifferentiableAt (by simp))
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
  have hA : ∀ y v, p1soDs A.ψ (A.φ y) (p1soDs A.φ y v) = v := fun y v => by
    have h1 := mfderiv_comp y ((A.smooth_ψ (A.φ y)).mdifferentiableAt (by simp))
      ((A.smooth_φ y).mdifferentiableAt (by simp))
    have h2 : A.ψ ∘ A.φ = id := funext A.left
    rw [h2, mfderiv_id] at h1
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm
  refine ⟨h.smooth.comp A.smooth_φ, h.inj.comp (LeftInverse.injective A.left), ?_,
    fun y v w hvw => ?_, fun y v => ?_⟩
  · rw [range_comp, (RightInverse.surjective A.right).range_eq, image_univ, h.range_eq]
  · rw [hc, hc] at hvw
    rw [← hA y v, h.dinj _ hvw, hA]
  · rw [hc, hc]
    have h1 : p1soDs A.φ y (jStdMap y v) = jStdMap (A.φ y) (p1soDs A.φ y v) := (A.holo y v).symm
    rw [h1, h.holo]; rfl

/-! ## 3. A surface all of whose components are parametrized -/

/-- **A surface with components parametrized by standard spheres is a disjoint union of standard
spheres.** -/
theorem p1so_union {k : ℕ} (x : Fin (k + 1) → X.S) (G : Fin (k + 1) → S2 → X.S)
    (hG : ∀ v, P1soPar X (x v) (G v))
    (hdis : ∀ v w, connectedComponent (x v) = connectedComponent (x w) → v = w)
    (hcov : ∀ y, ∃ v, y ∈ connectedComponent (x v)) :
    ∃ ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S (NTSph k) ∞,
      (∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y : E2 →L[ℝ] E2).comp (X.j.J y) =
        ((NTSph.ntJ k).J (ψ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y)) ∧
      ∀ v z, ψ (G v z) = NTSph.comp k v z := by
  set Φ : NTSph k → X.S := fun y => G (NTSph.proj k y).1 (NTSph.proj k y).2 with hΦ
  have hΦc : ∀ v z, Φ (NTSph.comp k v z) = G v z := fun v z => by
    simp only [hΦ, NTSph.proj_comp]
  have hΦv : ∀ v, Φ ∘ NTSph.comp k v = G v := fun v => funext (hΦc v)
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Φ := fun y => by
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    rw [NTSph.contMDiffAt_comp_iff, hΦv]
    exact (hG v).smooth z
  have hD : ∀ v z, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ (NTSph.comp k v z) : E2 →L[ℝ] E2) =
      p1soDg X (G v) z := fun v z => by
    rw [NTSph.mfderiv_comp_eq, hΦv]; rfl
  have hb : Bijective Φ := by
    constructor
    · intro y y' h
      obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
      obtain ⟨v', z', rfl⟩ := NTSph.exists_comp y'
      rw [hΦc, hΦc] at h
      have h1 := (hG v).mem z
      have h2 := (hG v').mem z'
      rw [← h] at h2
      obtain rfl := hdis v v' ((connectedComponent_eq h1).trans (connectedComponent_eq h2).symm)
      rw [(hG v).inj h]
    · intro y
      obtain ⟨v, hv⟩ := hcov y
      rw [← (hG v).range_eq] at hv
      obtain ⟨z, rfl⟩ := hv
      exact ⟨NTSph.comp k v z, hΦc v z⟩
  obtain ⟨ψ, hψ⟩ := p1so_diffeo hs hb fun y => by
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    rw [hD]; exact (hG v).dinj z
  refine ⟨ψ, fun q => ?_, fun v z => by rw [← hΦc, hψ]⟩
  obtain ⟨y, rfl⟩ := hb.2 q
  set S : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y with hS
  set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ (Φ y) with hT
  have hTS : ∀ v, T (S v) = v := fun v => by
    have h1 := mfderiv_comp y ((ψ.contMDiff (Φ y)).mdifferentiableAt (by simp))
      ((hs y).mdifferentiableAt (by simp))
    have h2 : ψ ∘ Φ = id := funext hψ
    rw [h2, mfderiv_id] at h1
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm
  have hSs : Surjective S := (LinearMap.injective_iff_surjective (f := (S : E2 →ₗ[ℝ] E2))).1
    fun a b h => by rw [← hTS a, ← hTS b]; exact congrArg T h
  have hSJ : ∀ v, S ((NTSph.ntJ k).J y v) = X.j.J (Φ y) (S v) := fun v => by
    obtain ⟨w, z, rfl⟩ := NTSph.exists_comp y
    rw [hS, hD, NTSph.ntJ_comp, hΦc]
    exact (hG w).holo z v
  ext1 w
  obtain ⟨v, rfl⟩ := hSs w
  change T (X.j.J (Φ y) (S v)) = (NTSph.ntJ k).J (ψ (Φ y)) (T (S v))
  rw [← hSJ, hTS, hTS, hψ]

end Par

end GWMemoir
