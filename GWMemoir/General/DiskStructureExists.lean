import GWMemoir.General.DiskSymmetry
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Existence of small disk structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definition 2.3 and the
sentence after it (p. 13): there is a small disk structure in any open neighbourhood of the nodal
points; also the last assertion of Proposition 2.8 (p. 16).

The proof uses isothermal coordinates (`GWMemoir.p1so_exists_holChart`) and an averaging over the
group.  Let `G` be a finite group of automorphisms of `X = (S, j, M, D)`, and let `φ_x` be a
holomorphic coordinate at each nodal point `x`, `φ_x(x) = 0`.  For `g ∈ G` let `λ_{g,x} ≠ 0` be the
derivative at `0` of `φ_{g(x)} ∘ g ∘ φ_x⁻¹`.  By the chain rule `λ_{hg,x} = λ_{h,g(x)} λ_{g,x}`, so

  `ψ_x = ∑_{g ∈ G} λ_{g,x}⁻¹ φ_{g(x)} ∘ g`  and  `r_x = ∑_{g ∈ G} |λ_{g,x}|⁻¹`

satisfy `ψ_{h(x)} ∘ h = λ_{h,x} ψ_x` and `r_{h(x)} = |λ_{h,x}| r_x`, and `ψ_x` has derivative
`|G| ≠ 0` at `x` in the coordinate `φ_x`.  Hence the discs `{|ψ_x| ≤ ε r_x}`, `ε` small, with the
coordinates `ψ_x / (ε r_x)`, are permuted by `G`.

## Main results

* `transition_differentiableAt`: an isomorphism read in holomorphic charts is holomorphic.
* `holChart_comp`: a holomorphic chart followed by a holomorphic local coordinate of `ℂ`.
* **`exists_smallDiskStructure_invariant`**: for a finite group `G` of automorphisms and
  neighbourhoods `N x` of the nodal points there is a small disk structure, invariant under `G`,
  whose coordinate at `x` is defined inside `N x`.
* **`exists_smallDiskStructure`**: without a group; **`exists_smallDiskStructure_of_isStable`**:
  Definition 2.3 for a stable `X`, with `G` the full automorphism group.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X Y Z : NodalSurface m}

/-! ## 1. Holomorphic charts -/

/-- **An isomorphism read in holomorphic charts is holomorphic.** -/
lemma transition_differentiableAt {φ : OpenPartialHomeomorph X.S ℂ}
    {ψ : OpenPartialHomeomorph Y.S ℂ} (hφ : P1soHolChart X φ) (hψ : P1soHolChart Y ψ)
    (g : X.Iso Y) {z : ℂ} (hz : z ∈ φ.target) (hg : g.φ (φ.symm z) ∈ ψ.source) :
    DifferentiableAt ℂ (fun z => ψ (g.φ (φ.symm z))) z := by
  have hs := φ.map_target hz
  have h1 := (hφ.smooth_symm z hz).mdifferentiableAt (by simp)
  have h1' := (hφ.smooth _ hs).mdifferentiableAt (by simp)
  have h2 := g.mdifferentiableAt (φ.symm z)
  have h3 := (hψ.smooth _ hg).mdifferentiableAt (by simp)
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => ψ (g.φ (φ.symm z))) z _ :=
    h3.hasMFDerivAt.comp z (h2.hasMFDerivAt.comp z h1.hasMFDerivAt)
  let ds : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z
  let dg : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ (φ.symm z)
  let L : ℂ →L[ℝ] ℂ := (Y.areaMD ψ (g.φ (φ.symm z))).comp (dg.comp ds)
  have hd' : HasFDerivAt (fun z => ψ (g.φ (φ.symm z))) L z := hasMFDerivAt_iff_hasFDerivAt.1 hd
  have hinv : ∀ v, X.areaMD φ (φ.symm z) (ds v) = v := fun v => by
    have a := mfderiv_comp z h1' h1
    have b : (φ ∘ φ.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [φ.open_target.mem_nhds hz] with w hw using φ.right_inv hw
    rw [b.mfderiv_eq, mfderiv_id] at a
    exact (congrArg (fun T => T v) a).symm
  have hI : ds Complex.I = X.j.J (φ.symm z) (ds 1) := by
    refine areaMD_injective hφ hs ?_
    rw [hφ.holo _ hs, hinv, hinv, mul_one]
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hd'.differentiableAt, ?_⟩
  rw [hd'.fderiv, smul_eq_mul]
  change Y.areaMD ψ _ (dg (ds Complex.I)) = Complex.I * Y.areaMD ψ _ (dg (ds 1))
  rw [← hψ.holo _ hg, hI]
  congr 1
  exact g.holo_apply rfl _

/-- **A holomorphic chart followed by a holomorphic coordinate change of `ℂ`** is a holomorphic
chart. -/
lemma holChart_comp {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    {e : OpenPartialHomeomorph ℂ ℂ} (he : DifferentiableOn ℂ e e.source)
    (hd : ∀ z ∈ e.source, deriv e z ≠ 0) : P1soHolChart X (φ ≫ₕ e) := by
  have hc : ∀ z ∈ e.source, ContDiffAt ℂ ∞ e z := fun z hz =>
    (he.contDiffOn e.open_source).contDiffAt (e.open_source.mem_nhds hz)
  have hda : ∀ z ∈ e.source, HasDerivAt e (deriv e z) z := fun z hz =>
    ((he z hz).differentiableAt (e.open_source.mem_nhds hz)).hasDerivAt
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun y hy v => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source] at hy
    exact ((hc _ hy.2).restrict_scalars ℝ).contMDiffAt.comp y (hφ.smooth y hy.1)
  · rw [OpenPartialHomeomorph.trans_target] at hz
    have h1 := e.map_target hz.1
    have h2 : ContDiffAt ℂ ∞ e.symm z :=
      e.contDiffAt_symm_deriv (hd _ h1) hz.1 (hda _ h1) (hc _ h1)
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm (e.symm z) := hφ.smooth_symm _ hz.2
    exact h3.comp z (h2.restrict_scalars ℝ).contMDiffAt
  · rw [OpenPartialHomeomorph.trans_source] at hy
    have key : ∀ w, X.areaMD (φ ≫ₕ e) y w = X.areaMD φ y w * deriv e (φ y) := fun w => by
      have d1 := ((hda _ hy.2).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp y
        ((hφ.smooth y hy.1).mdifferentiableAt (by simp)).hasMFDerivAt
      exact congrArg (fun T : E2 →L[ℝ] ℂ => T w) d1.mfderiv
    rw [key, key, hφ.holo y hy.1, mul_assoc]

/-- A holomorphic function with non-zero derivative at `0` is a coordinate near `0`. -/
lemma exists_coordinate {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hd : deriv f 0 ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ⇑e = f ∧ (0 : ℂ) ∈ e.source ∧ e.source ⊆ Ω ∧
      ∀ z ∈ e.source, deriv e z ≠ 0 := by
  have hcd : ContDiffOn ℂ 1 f Ω := hf.contDiffOn hΩ
  have hc : ContDiffAt ℂ 1 f 0 := hcd.contDiffAt (hΩ.mem_nhds h0)
  have hs : HasStrictDerivAt f (deriv f 0) 0 := hc.hasStrictDerivAt one_ne_zero
  have hdc : ContinuousOn (deriv f) Ω := hcd.continuousOn_deriv_of_isOpen hΩ le_rfl
  have hΩ' : IsOpen (Ω ∩ deriv f ⁻¹' {0}ᶜ) := hdc.isOpen_inter_preimage hΩ isOpen_compl_singleton
  let e₀ := (hs.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f
  have he₀ : (0 : ℂ) ∈ e₀.source :=
    (hs.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  refine ⟨e₀.restrOpen _ hΩ', rfl, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨he₀, h0, hd⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]; exact fun z hz => hz.2.1
  · rw [OpenPartialHomeomorph.restrOpen_source]; exact fun z hz => hz.2.2

/-! ## 2. The averaged coordinates -/

section Average

variable (φ : nodalPts X → OpenPartialHomeomorph X.S ℂ)

/-- The isomorphism `g` read in the coordinates at `x` and `g(x)`. -/
def readIso (g : X.Iso X) (x : nodalPts X) (z : ℂ) : ℂ :=
  φ (nodalMap g x) (g.φ ((φ x).symm z))

/-- The derivative `λ_{g,x}` of `g` at `x` in the coordinates. -/
def lam (g : X.Iso X) (x : nodalPts X) : ℂ := deriv (readIso φ g x) 0

variable {φ} (hφ : ∀ x, P1soHolChart X (φ x)) (hm : ∀ x : nodalPts X, x.1 ∈ (φ x).source)
  (h0 : ∀ x : nodalPts X, φ x x.1 = 0)

include hm h0 in
lemma symm_zero (x : nodalPts X) : (φ x).symm 0 = x.1 := by
  rw [← h0 x]; exact (φ x).left_inv (hm x)

include hm h0 in
lemma zero_mem_target (x : nodalPts X) : (0 : ℂ) ∈ (φ x).target := by
  rw [← h0 x]; exact (φ x).map_source (hm x)

include hφ hm h0

lemma readIso_differentiableAt (g : X.Iso X) (x : nodalPts X) :
    DifferentiableAt ℂ (readIso φ g x) 0 :=
  transition_differentiableAt (hφ x) (hφ (nodalMap g x)) g (zero_mem_target hm h0 x)
    (by rw [symm_zero hm h0]; exact hm (nodalMap g x))

omit hφ in
lemma readIso_zero (g : X.Iso X) (x : nodalPts X) : readIso φ g x 0 = 0 := by
  rw [readIso, symm_zero hm h0]; exact h0 (nodalMap g x)

/-- The chain rule `λ_{hg,x} = λ_{h,g(x)} λ_{g,x}`. -/
lemma lam_trans (g h : X.Iso X) (x : nodalPts X) :
    lam φ (g.trans h) x = lam φ h (nodalMap g x) * lam φ g x := by
  have h1 := (readIso_differentiableAt hφ hm h0 g x).hasDerivAt
  have h2 := (readIso_differentiableAt hφ hm h0 h (nodalMap g x)).hasDerivAt
  rw [← readIso_zero hm h0 g x] at h2
  have h3 := h2.comp 0 h1
  have hcont : ContinuousAt (fun z => g.φ ((φ x).symm z)) 0 :=
    g.φ.continuous.continuousAt.comp ((φ x).continuousAt_symm (zero_mem_target hm h0 x))
  have h4 : readIso φ (g.trans h) x =ᶠ[𝓝 0] readIso φ h (nodalMap g x) ∘ readIso φ g x := by
    filter_upwards [hcont.preimage_mem_nhds ((φ (nodalMap g x)).open_source.mem_nhds
      (by rw [symm_zero hm h0]; exact hm (nodalMap g x)))] with z hz
    simp only [comp_apply, readIso]
    rw [(φ (nodalMap g x)).left_inv hz]; rfl
  rw [lam, h4.deriv_eq, h3.deriv, readIso_zero hm h0]; rfl

lemma lam_refl (x : nodalPts X) : lam φ (NodalSurface.Iso.refl X) x = 1 := by
  have h4 : readIso φ (NodalSurface.Iso.refl X) x =ᶠ[𝓝 0] id := by
    filter_upwards [(φ x).open_target.mem_nhds (zero_mem_target hm h0 x)] with z hz
    exact (φ x).right_inv hz
  rw [lam, h4.deriv_eq, deriv_id]

lemma lam_ne_zero (g : X.Iso X) (x : nodalPts X) : lam φ g x ≠ 0 := fun h => by
  have h1 := lam_trans hφ hm h0 g g.symm x
  have h2 : g.trans g.symm = NodalSurface.Iso.refl X :=
    NodalSurface.Iso.ext fun p => g.symm_apply_apply p
  rw [h2, lam_refl hφ hm h0, h, mul_zero] at h1
  exact one_ne_zero h1

end Average

/-! ## 3. Existence -/

/-- Small discs in given neighbourhoods `N x` of the nodal points `x`, invariant under a finite
group of automorphisms. -/
theorem exists_smallDiskStructure_cdisk_subset (X : NodalSurface m) (G : Set (X.Iso X))
    (hfin : G.Finite) (h1 : NodalSurface.Iso.refl X ∈ G)
    (hmul : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G) (hinv : ∀ g ∈ G, g.symm ∈ G)
    {N : nodalPts X → Set X.S} (hN : ∀ x, N x ∈ 𝓝 x.1) :
    ∃ 𝒟 : SmallDiskStructure X, (∀ x, 𝒟.cdisk x 1 ⊆ N x) ∧ 𝒟.IsInvariant G := by
  classical
  have : Fintype G := hfin.fintype
  have : Nonempty G := ⟨⟨_, h1⟩⟩
  -- holomorphic coordinates at the nodal points
  choose φ hφ hm h0 using fun x : nodalPts X => p1so_exists_holChart X x.1
  -- the averaged functions in the coordinate `φ x`
  let f : nodalPts X → ℂ → ℂ := fun x z => ∑ g : G, (lam φ g.1 x)⁻¹ * readIso φ g.1 x z
  let Ω : nodalPts X → Set ℂ := fun x =>
    ⋂ g : G, (φ x).target ∩ (φ x).symm ⁻¹' (g.1.φ ⁻¹' (φ (nodalMap g.1 x)).source)
  have hΩ : ∀ x, IsOpen (Ω x) := fun x => isOpen_iInter_of_finite fun g =>
    (φ x).symm.isOpen_inter_preimage
      ((φ (nodalMap g.1 x)).open_source.preimage g.1.φ.continuous)
  have hΩ0 : ∀ x, (0 : ℂ) ∈ Ω x := fun x => mem_iInter.2 fun g =>
    ⟨zero_mem_target hm h0 x, by
      rw [mem_preimage, symm_zero hm h0]; exact hm (nodalMap g.1 x)⟩
  have hf : ∀ x, DifferentiableOn ℂ (f x) (Ω x) := fun x z hz => by
    refine (DifferentiableAt.fun_sum fun g _ => ?_).differentiableWithinAt
    have := mem_iInter.1 hz g
    exact (transition_differentiableAt (hφ x) (hφ _) g.1 this.1 this.2).const_mul _
  have hf' : ∀ x, deriv (f x) 0 ≠ 0 := fun x => by
    have : HasDerivAt (f x) (∑ g : G, (lam φ g.1 x)⁻¹ * lam φ g.1 x) 0 :=
      HasDerivAt.fun_sum fun g _ =>
        ((readIso_differentiableAt hφ hm h0 g.1 x).hasDerivAt).const_mul _
    rw [this.deriv, Finset.sum_congr rfl fun g _ => inv_mul_cancel₀ (lam_ne_zero hφ hm h0 g.1 x)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact_mod_cast Fintype.card_ne_zero
  -- the averaged coordinates
  choose e he he0 heΩ hed using fun x => exists_coordinate (hΩ x) (hΩ0 x) (hf x) (hf' x)
  let ψ : nodalPts X → OpenPartialHomeomorph X.S ℂ := fun x => φ x ≫ₕ e x
  have hψ : ∀ x, P1soHolChart X (ψ x) := fun x =>
    holChart_comp (hφ x) (by rw [he]; exact (hf x).mono (heΩ x)) (hed x)
  have hψs : ∀ x p, p ∈ (ψ x).source ↔ p ∈ (φ x).source ∧ φ x p ∈ (e x).source := fun x p => by
    rw [OpenPartialHomeomorph.trans_source]; rfl
  have hψm : ∀ x : nodalPts X, x.1 ∈ (ψ x).source := fun x =>
    (hψs x _).2 ⟨hm x, by rw [h0]; exact he0 x⟩
  have hψv : ∀ x, ∀ p ∈ (ψ x).source,
      ψ x p = ∑ g : G, (lam φ g.1 x)⁻¹ * φ (nodalMap g.1 x) (g.1.φ p) := fun x p hp => by
    change (e x) (φ x p) = _
    rw [he]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [readIso, (φ x).left_inv ((hψs x p).1 hp).1]
  have hψ0 : ∀ x : nodalPts X, ψ x x.1 = 0 := fun x => by
    rw [hψv x _ (hψm x)]
    exact Finset.sum_eq_zero fun g _ => by
      rw [show g.1.φ x.1 = (nodalMap g.1 x).1 from rfl, h0, mul_zero]
  -- right translations of the group
  let tr : G → G ≃ G := fun h =>
    { toFun := fun g => ⟨h.1.trans g.1, hmul _ h.2 _ g.2⟩
      invFun := fun g => ⟨h.1.symm.trans g.1, hmul _ (hinv _ h.2) _ g.2⟩
      left_inv := fun g => Subtype.ext (NodalSurface.Iso.ext fun p => by
        change g.1.φ (h.1.φ (h.1.symm.φ p)) = g.1.φ p
        rw [NodalSurface.Iso.apply_symm_apply])
      right_inv := fun g => Subtype.ext (NodalSurface.Iso.ext fun p => by
        change g.1.φ (h.1.symm.φ (h.1.φ p)) = g.1.φ p
        rw [NodalSurface.Iso.symm_apply_apply]) }
  -- equivariance of the coordinates
  have hψeq : ∀ (h : G) (x) (p), p ∈ (ψ x).source → h.1.φ p ∈ (ψ (nodalMap h.1 x)).source →
      ψ (nodalMap h.1 x) (h.1.φ p) = lam φ h.1 x * ψ x p := by
    intro h x p hp hp'
    rw [hψv _ _ hp', hψv _ _ hp, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (Equiv.sum_comp (tr h) _)
    change _ = lam φ h.1 x * ((lam φ (h.1.trans g.1) x)⁻¹ *
      φ (nodalMap g.1 (nodalMap h.1 x)) (g.1.φ (h.1.φ p)))
    rw [lam_trans hφ hm h0, mul_inv]
    have := lam_ne_zero hφ hm h0 h.1 x
    field_simp
  -- the radii
  let r : nodalPts X → ℝ := fun x => ∑ g : G, ‖lam φ g.1 x‖⁻¹
  have hr : ∀ x, 0 < r x := fun x => Finset.sum_pos
    (fun g _ => inv_pos.2 (norm_pos_iff.2 (lam_ne_zero hφ hm h0 g.1 x))) Finset.univ_nonempty
  have hreq : ∀ (h : G) (x), r (nodalMap h.1 x) = ‖lam φ h.1 x‖ * r x := by
    intro h x
    change ∑ g : G, _ = _ * ∑ g : G, _
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (Equiv.sum_comp (tr h) _)
    change _ = ‖lam φ h.1 x‖ * ‖lam φ (h.1.trans g.1) x‖⁻¹
    rw [lam_trans hφ hm h0, norm_mul, mul_inv]
    have := norm_ne_zero_iff.2 (lam_ne_zero hφ hm h0 h.1 x)
    field_simp
  -- small neighbourhoods of the nodal points
  obtain ⟨V, hV, hVd⟩ := (finite_nodalPts X).t2_separation
  let W : nodalPts X → Set X.S := fun x => (N x ∩ V x.1 ∩ (range X.marked)ᶜ) ∩
    ⋂ g : G, g.1.φ ⁻¹' (ψ (nodalMap g.1 x)).source
  have hW : ∀ x, W x ∈ 𝓝 x.1 := fun x => by
    refine inter_mem (inter_mem (inter_mem (hN x)
      ((hV x.1).2.mem_nhds (hV x.1).1)) ?_) (iInter_mem.2 fun g => ?_)
    · refine (finite_range X.marked).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨i, hi⟩; exact marked_not_mem_nodalPts i (hi ▸ x.2)
    · exact ((ψ (nodalMap g.1 x)).open_source.preimage g.1.φ.continuous).mem_nhds
        (hψm (nodalMap g.1 x))
  have hψs0 : ∀ x : nodalPts X, (ψ x).symm 0 = x.1 := fun x => by
    rw [← hψ0 x]; exact (ψ x).left_inv (hψm x)
  have hψt : ∀ x, (0 : ℂ) ∈ (ψ x).target := fun x => by
    rw [← hψ0 x]; exact (ψ x).map_source (hψm x)
  have hT : ∀ x, (ψ x).target ∩ (ψ x).symm ⁻¹' W x ∈ 𝓝 (0 : ℂ) := fun x =>
    inter_mem ((ψ x).open_target.mem_nhds (hψt x))
      (((ψ x).continuousAt_symm (hψt x)).preimage_mem_nhds (by rw [hψs0]; exact hW x))
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x, closedBall (0 : ℂ) (ε * r x) ⊆
      (ψ x).target ∩ (ψ x).symm ⁻¹' W x := by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, closedBall (0 : ℂ) (ε * r x) ⊆
        (ψ x).target ∩ (ψ x).symm ⁻¹' W x := by
      refine eventually_all.2 fun x => ?_
      obtain ⟨δ, hδ, hδT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hT x)
      filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (hr x))] with ε hε
      refine (closedBall_subset_closedBall ?_).trans hδT
      exact ((lt_div_iff₀ (hr x)).1 hε.2).le
    obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  -- the scaled coordinates
  have hs0 : ∀ x, (((ε * r x)⁻¹ : ℝ) : ℂ) ≠ 0 := fun x => by
    exact_mod_cast (inv_pos.2 (mul_pos hε (hr x))).ne'
  let ζ : nodalPts X → OpenPartialHomeomorph X.S ℂ := fun x =>
    ψ x ≫ₕ (Homeomorph.mulLeft₀ _ (hs0 x)).toOpenPartialHomeomorph
  have hζv : ∀ x p, ζ x p = (((ε * r x)⁻¹ : ℝ) : ℂ) * ψ x p := fun x p => rfl
  have hζs : ∀ x, (ζ x).source = (ψ x).source := fun x => by
    rw [OpenPartialHomeomorph.trans_source]; simp
  have hζsymm : ∀ x z, (ζ x).symm z = (ψ x).symm ((((ε * r x)⁻¹ : ℝ) : ℂ)⁻¹ * z) := fun x z => rfl
  have hscale : ∀ x z, ‖z‖ ≤ 1 → (((ε * r x)⁻¹ : ℝ) : ℂ)⁻¹ * z ∈ closedBall (0 : ℂ) (ε * r x) := by
    intro x z hz
    have h2 := mul_pos hε (hr x)
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 h2), inv_inv]
    nlinarith
  have hζW : ∀ x z, z ∈ closedBall (0 : ℂ) 1 → (ζ x).symm z ∈ W x := fun x z hz => by
    rw [hζsymm]; exact (hεT x (hscale x z (by simpa using hz))).2
  let 𝒟 : SmallDiskStructure X :=
    { chart := ζ
      hol := fun x => holChart_comp (hψ x)
        (fun z _ => (differentiableAt_id.const_mul _).differentiableWithinAt)
        (fun z _ => by
          have : HasDerivAt (fun z : ℂ => (((ε * r x)⁻¹ : ℝ) : ℂ) * z)
            ((((ε * r x)⁻¹ : ℝ) : ℂ) * 1) z := (hasDerivAt_id z).const_mul _
          change deriv (fun z : ℂ => (((ε * r x)⁻¹ : ℝ) : ℂ) * z) z ≠ 0
          rw [this.deriv, mul_one]; exact hs0 x)
      mem := fun x => by rw [hζs]; exact hψm x
      zero := fun x => by rw [hζv, hψ0, mul_zero]
      target := fun x z hz => by
        rw [OpenPartialHomeomorph.trans_target]
        exact ⟨trivial, (hεT x (hscale x z (by simpa using hz))).1⟩
      disjoint := by
        intro x y hxy
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
        refine Set.disjoint_left.1 (hVd x.2 y.2 fun h => hxy (Subtype.ext h))
          (hζW x z hz).1.1.2 ?_
        rw [← hzw]; exact (hζW y w hw).1.1.2
      marked := by
        rintro x i ⟨z, hz, hzi⟩
        exact (hζW x z hz).1.2 (hzi ▸ ⟨i, rfl⟩) }
  have hDW : ∀ x, 𝒟.cdisk x 1 ⊆ W x := fun x p hp => by
    rw [SmallDiskStructure.cdisk_eq_image le_rfl] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact hζW x z hz
  refine ⟨𝒟, fun x p hp => (hDW x hp).1.1.1, ?_⟩
  -- the group permutes the discs
  have hsub : ∀ g ∈ G, g.φ '' 𝒟.union ⊆ 𝒟.union := by
    rintro g hg _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 hp
    refine SmallDiskStructure.mem_union.2 ⟨nodalMap g x, ?_⟩
    have hgs : g.φ p ∈ (ψ (nodalMap g x)).source := mem_iInter.1 (hDW x hx).2 ⟨g, hg⟩
    have hps : p ∈ (ψ x).source := by rw [← hζs]; exact hx.1
    refine ⟨show _ ∈ (ζ _).source by rw [hζs]; exact hgs, ?_⟩
    have h2 : ‖ζ x p‖ ≤ 1 := hx.2
    change ‖ζ (nodalMap g x) (g.φ p)‖ ≤ 1
    refine le_of_eq_of_le ?_ h2
    have hl := norm_pos_iff.2 (lam_ne_zero hφ hm h0 g x)
    have hrx := hr x
    rw [hζv, hζv, hψeq ⟨g, hg⟩ x p hps hgs, hreq ⟨g, hg⟩ x, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
  intro g hg
  refine Subset.antisymm (hsub g hg) fun p hp => ?_
  exact ⟨g.symm.φ p, hsub _ (hinv g hg) ⟨p, hp, rfl⟩, g.apply_symm_apply p⟩

/-- **There is a small disk structure in every neighbourhood of the nodal points, invariant under a
given finite group of automorphisms** (Definition 2.3, p. 13).  The neighbourhoods `N x` may be
prescribed at each nodal point `x`, and they contain the domain of the coordinate at `x`. -/
theorem exists_smallDiskStructure_invariant (X : NodalSurface m) (G : Set (X.Iso X))
    (hfin : G.Finite) (h1 : NodalSurface.Iso.refl X ∈ G)
    (hmul : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G) (hinv : ∀ g ∈ G, g.symm ∈ G)
    {N : nodalPts X → Set X.S} (hN : ∀ x, N x ∈ 𝓝 x.1) :
    ∃ 𝒟 : SmallDiskStructure X, (∀ x, (𝒟.chart x).source ⊆ N x) ∧ 𝒟.IsInvariant G := by
  obtain ⟨𝒟, h, h'⟩ := exists_smallDiskStructure_cdisk_subset X G hfin h1 hmul hinv
    (N := fun x => interior (N x)) fun x => interior_mem_nhds.2 (hN x)
  refine ⟨𝒟.restrict _ (fun x => isOpen_interior) h, fun x => ?_, fun g hg => ?_⟩
  · rw [SmallDiskStructure.restrict_source]
    exact inter_subset_right.trans interior_subset
  · rw [MapsDisks, SmallDiskStructure.restrict_union]; exact h' g hg

lemma SmallDiskStructure.union_subset {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {U : Set X.S}
    (h : ∀ x, (𝒟.chart x).source ⊆ U) : 𝒟.union ⊆ U :=
  iUnion_subset fun x _ hp => h x hp.1

/-- **There is a small disk structure in every neighbourhood of the nodal points.** -/
theorem exists_smallDiskStructure (X : NodalSurface m) {N : nodalPts X → Set X.S}
    (hN : ∀ x, N x ∈ 𝓝 x.1) :
    ∃ 𝒟 : SmallDiskStructure X, ∀ x, (𝒟.chart x).source ⊆ N x := by
  obtain ⟨𝒟, h, -⟩ := exists_smallDiskStructure_invariant X {NodalSurface.Iso.refl X}
    (finite_singleton _) rfl (by rintro g rfl h rfl; rfl) (by rintro g rfl; rfl) hN
  exact ⟨𝒟, h⟩

instance (X : NodalSurface m) : Nonempty (SmallDiskStructure X) :=
  ⟨(exists_smallDiskStructure X (N := fun _ => univ) fun _ => univ_mem).choose⟩

/-- **Definition 2.3 for a stable noded Riemann surface**: there is a small disk structure in every
open neighbourhood `U` of the nodal points whose union `|D|` is invariant under the automorphism
group. -/
theorem exists_smallDiskStructure_of_isStable (X : NodalSurface m) (hX : X.IsStable) {U : Set X.S}
    (hU : IsOpen U) (hDU : nodalPts X ⊆ U) :
    ∃ 𝒟 : SmallDiskStructure X, 𝒟.union ⊆ U ∧ ∀ g : X.Iso X, MapsDisks g 𝒟 𝒟 := by
  have : Finite (X.Iso X) := hX
  obtain ⟨𝒟, h, h'⟩ := exists_smallDiskStructure_invariant X univ finite_univ trivial
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (N := fun _ => U)
    fun x => hU.mem_nhds (hDU x.2)
  exact ⟨𝒟, SmallDiskStructure.union_subset h, fun g => h' g trivial⟩

end GWMemoir.General
