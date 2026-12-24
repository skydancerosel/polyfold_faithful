import GWMemoir.General.DiskStructureExists

/-!
# Discs about a finite invariant set of points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, p. 63 and Definition 3.6
(1), (6): discs about the points of the stabilization whose union is invariant under a finite group
of automorphisms, together with the concentric subdiscs.

Let `P` be a finite set of points of a closed surface `(S, j)` and `G` a finite group of automorphisms
which map `P` onto itself.  The averaging of `DiskStructureExists` over `G` gives holomorphic
coordinates `κ_x` at the points `x ∈ P` with `|κ_{g(x)} ∘ g| = |κ_x|`, so that `G` permutes the discs
`{|κ_x| ≤ r}` for every `r ≤ 1`.

* `PermIso P`: the automorphisms which map `P` onto itself; `PermIso.map`: their action on `P`.
* **`exists_invariant_charts`**: the coordinates `κ_x`, with discs in prescribed neighbourhoods.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-- The automorphisms of `X` which map the set `P` onto itself. -/
def PermIso (P : Set X.S) : Type := {g : X.Iso X // g.φ '' P = P}

namespace PermIso

variable {P : Set X.S}

/-- The underlying diffeomorphism. -/
def φ (g : PermIso P) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞ := g.1.φ

lemma apply_mem (g : PermIso P) {x : X.S} (hx : x ∈ P) : g.1.φ x ∈ P :=
  g.2.subset (mem_image_of_mem _ hx)

/-- The action on `P`. -/
def map (g : PermIso P) (x : P) : P := ⟨g.1.φ x.1, g.apply_mem x.2⟩

variable (P) in
/-- The identity. -/
def refl : PermIso P := ⟨NodalSurface.Iso.refl X, image_id' P⟩

/-- The composition `h ∘ g`. -/
def trans (g h : PermIso P) : PermIso P := ⟨g.1.trans h.1, by
  change (fun x => h.1.φ (g.1.φ x)) '' P = P
  rw [← image_image h.1.φ g.1.φ, g.2, h.2]⟩

/-- The inverse. -/
def symm (g : PermIso P) : PermIso P := ⟨g.1.symm, by
  have h : g.1.symm.φ '' (g.1.φ '' P) = P := by
    rw [image_image]; simp only [NodalSurface.Iso.symm_apply_apply, image_id']
  rwa [g.2] at h⟩

lemma ext {g h : PermIso P} (H : ∀ x, g.1.φ x = h.1.φ x) : g = h :=
  Subtype.ext (NodalSurface.Iso.ext H)

lemma symm_apply_apply (g : PermIso P) (x : X.S) : g.symm.φ (g.φ x) = x := g.1.symm_apply_apply x

lemma apply_symm_apply (g : PermIso P) (x : X.S) : g.φ (g.symm.φ x) = x := g.1.apply_symm_apply x

end PermIso

/-! ## 1. The averaged coordinates -/

section Average

variable {P : Set X.S} (φ : P → OpenPartialHomeomorph X.S ℂ)

/-- The isomorphism `g` read in the coordinates at `x` and `g(x)`. -/
def readPerm (g : PermIso P) (x : P) (z : ℂ) : ℂ :=
  φ (PermIso.map g x) (g.φ ((φ x).symm z))

/-- The derivative `λ_{g,x}` of `g` at `x` in the coordinates. -/
def permDeriv (g : PermIso P) (x : P) : ℂ := deriv (readPerm φ g x) 0

variable {φ} (hφ : ∀ x, P1soHolChart X (φ x)) (hm : ∀ x : P, x.1 ∈ (φ x).source)
  (h0 : ∀ x : P, φ x x.1 = 0)

include hm h0 in
lemma symm_zero_perm (x : P) : (φ x).symm 0 = x.1 := by
  rw [← h0 x]; exact (φ x).left_inv (hm x)

include hm h0 in
lemma zero_mem_target_perm (x : P) : (0 : ℂ) ∈ (φ x).target := by
  rw [← h0 x]; exact (φ x).map_source (hm x)

include hφ hm h0

lemma readPerm_differentiableAt (g : PermIso P) (x : P) :
    DifferentiableAt ℂ (readPerm φ g x) 0 :=
  transition_differentiableAt (hφ x) (hφ (PermIso.map g x)) g.1 (zero_mem_target_perm hm h0 x)
    (by rw [symm_zero_perm hm h0]; exact hm (PermIso.map g x))

omit hφ in
lemma readPerm_zero (g : PermIso P) (x : P) : readPerm φ g x 0 = 0 := by
  rw [readPerm, symm_zero_perm hm h0]; exact h0 (PermIso.map g x)

/-- The chain rule `λ_{hg,x} = λ_{h,g(x)} λ_{g,x}`. -/
lemma permDeriv_trans (g h : PermIso P) (x : P) :
    permDeriv φ (g.trans h) x = permDeriv φ h (PermIso.map g x) * permDeriv φ g x := by
  have h1 := (readPerm_differentiableAt hφ hm h0 g x).hasDerivAt
  have h2 := (readPerm_differentiableAt hφ hm h0 h (PermIso.map g x)).hasDerivAt
  rw [← readPerm_zero hm h0 g x] at h2
  have h3 := h2.comp 0 h1
  have hcont : ContinuousAt (fun z => g.φ ((φ x).symm z)) 0 :=
    g.φ.continuous.continuousAt.comp ((φ x).continuousAt_symm (zero_mem_target_perm hm h0 x))
  have h4 : readPerm φ (g.trans h) x =ᶠ[𝓝 0] readPerm φ h (PermIso.map g x) ∘ readPerm φ g x := by
    filter_upwards [hcont.preimage_mem_nhds ((φ (PermIso.map g x)).open_source.mem_nhds
      (by rw [symm_zero_perm hm h0]; exact hm (PermIso.map g x)))] with z hz
    simp only [comp_apply, readPerm]
    rw [(φ (PermIso.map g x)).left_inv hz]; rfl
  rw [permDeriv, h4.deriv_eq, h3.deriv, readPerm_zero hm h0]; rfl

lemma permDeriv_refl (x : P) : permDeriv φ (PermIso.refl P) x = 1 := by
  have h4 : readPerm φ (PermIso.refl P) x =ᶠ[𝓝 0] id := by
    filter_upwards [(φ x).open_target.mem_nhds (zero_mem_target_perm hm h0 x)] with z hz
    exact (φ x).right_inv hz
  rw [permDeriv, h4.deriv_eq, deriv_id]

lemma permDeriv_ne_zero (g : PermIso P) (x : P) : permDeriv φ g x ≠ 0 := fun h => by
  have h1 := permDeriv_trans hφ hm h0 g g.symm x
  have h2 : g.trans g.symm = PermIso.refl P :=
    PermIso.ext fun p => g.symm_apply_apply p
  rw [h2, permDeriv_refl hφ hm h0, h, mul_zero] at h1
  exact one_ne_zero h1

end Average

/-! ## 2. Existence -/

/-- **Invariant discs about the points of a finite set `P`** (p. 63): holomorphic coordinates `κ_x` at
the points of `P`, defined on `{|z| ≤ 1}`, with pairwise disjoint discs in prescribed neighbourhoods,
such that `|κ_{g(x)}(g(p))| = |κ_x(p)|` on the discs for the elements `g` of a finite group. -/
theorem exists_invariant_charts {P : Set X.S} (hPf : P.Finite) (G : Set (PermIso P))
    (hfin : G.Finite) (h1 : PermIso.refl P ∈ G)
    (hmul : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G) (hinv : ∀ g ∈ G, g.symm ∈ G)
    {N : P → Set X.S} (hN : ∀ x, N x ∈ 𝓝 x.1) :
    ∃ κ : P → OpenPartialHomeomorph X.S ℂ, (∀ x, P1soHolChart X (κ x) ∧ x.1 ∈ (κ x).source ∧
        κ x x.1 = 0 ∧ closedBall 0 1 ⊆ (κ x).target ∧ (κ x).symm '' closedBall 0 1 ⊆ N x) ∧
      (∀ x y, x ≠ y → Disjoint ((κ x).symm '' closedBall 0 1) ((κ y).symm '' closedBall 0 1)) ∧
      ∀ g ∈ G, ∀ x, ∀ p ∈ (κ x).symm '' closedBall 0 1,
        g.φ p ∈ (κ (g.map x)).source ∧ ‖κ (g.map x) (g.φ p)‖ = ‖κ x p‖ := by
  classical
  have : Finite P := hPf.to_subtype
  have : Fintype G := hfin.fintype
  have : Nonempty G := ⟨⟨_, h1⟩⟩
  -- holomorphic coordinates at the nodal points
  choose φ hφ hm h0 using fun x : P => p1so_exists_holChart X x.1
  -- the averaged functions in the coordinate `φ x`
  let f : P → ℂ → ℂ := fun x z => ∑ g : G, (permDeriv φ g.1 x)⁻¹ * readPerm φ g.1 x z
  let Ω : P → Set ℂ := fun x =>
    ⋂ g : G, (φ x).target ∩ (φ x).symm ⁻¹' (g.1.φ ⁻¹' (φ (PermIso.map g.1 x)).source)
  have hΩ : ∀ x, IsOpen (Ω x) := fun x => isOpen_iInter_of_finite fun g =>
    (φ x).symm.isOpen_inter_preimage
      ((φ (PermIso.map g.1 x)).open_source.preimage g.1.φ.continuous)
  have hΩ0 : ∀ x, (0 : ℂ) ∈ Ω x := fun x => mem_iInter.2 fun g =>
    ⟨zero_mem_target_perm hm h0 x, by
      rw [mem_preimage, symm_zero_perm hm h0]; exact hm (PermIso.map g.1 x)⟩
  have hf : ∀ x, DifferentiableOn ℂ (f x) (Ω x) := fun x z hz => by
    refine (DifferentiableAt.fun_sum fun g _ => ?_).differentiableWithinAt
    have := mem_iInter.1 hz g
    exact (transition_differentiableAt (hφ x) (hφ _) g.1.1 this.1 this.2).const_mul _
  have hf' : ∀ x, deriv (f x) 0 ≠ 0 := fun x => by
    have : HasDerivAt (f x) (∑ g : G, (permDeriv φ g.1 x)⁻¹ * permDeriv φ g.1 x) 0 :=
      HasDerivAt.fun_sum fun g _ =>
        ((readPerm_differentiableAt hφ hm h0 g.1 x).hasDerivAt).const_mul _
    rw [this.deriv, Finset.sum_congr rfl fun g _ => inv_mul_cancel₀ (permDeriv_ne_zero hφ hm h0 g.1 x)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact_mod_cast Fintype.card_ne_zero
  -- the averaged coordinates
  choose e he he0 heΩ hed using fun x => exists_coordinate (hΩ x) (hΩ0 x) (hf x) (hf' x)
  let ψ : P → OpenPartialHomeomorph X.S ℂ := fun x => φ x ≫ₕ e x
  have hψ : ∀ x, P1soHolChart X (ψ x) := fun x =>
    holChart_comp (hφ x) (by rw [he]; exact (hf x).mono (heΩ x)) (hed x)
  have hψs : ∀ x p, p ∈ (ψ x).source ↔ p ∈ (φ x).source ∧ φ x p ∈ (e x).source := fun x p => by
    rw [OpenPartialHomeomorph.trans_source]; rfl
  have hψm : ∀ x : P, x.1 ∈ (ψ x).source := fun x =>
    (hψs x _).2 ⟨hm x, by rw [h0]; exact he0 x⟩
  have hψv : ∀ x, ∀ p ∈ (ψ x).source,
      ψ x p = ∑ g : G, (permDeriv φ g.1 x)⁻¹ * φ (PermIso.map g.1 x) (g.1.φ p) := fun x p hp => by
    change (e x) (φ x p) = _
    rw [he]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [readPerm, (φ x).left_inv ((hψs x p).1 hp).1]
  have hψ0 : ∀ x : P, ψ x x.1 = 0 := fun x => by
    rw [hψv x _ (hψm x)]
    exact Finset.sum_eq_zero fun g _ => by
      rw [show g.1.φ x.1 = (PermIso.map g.1 x).1 from rfl, h0, mul_zero]
  -- right translations of the group
  let tr : G → G ≃ G := fun h =>
    { toFun := fun g => ⟨h.1.trans g.1, hmul _ h.2 _ g.2⟩
      invFun := fun g => ⟨h.1.symm.trans g.1, hmul _ (hinv _ h.2) _ g.2⟩
      left_inv := fun g => Subtype.ext (PermIso.ext fun p => by
        change g.1.φ (h.1.φ (h.1.symm.φ p)) = g.1.φ p
        rw [PermIso.apply_symm_apply])
      right_inv := fun g => Subtype.ext (PermIso.ext fun p => by
        change g.1.φ (h.1.symm.φ (h.1.φ p)) = g.1.φ p
        rw [PermIso.symm_apply_apply]) }
  -- equivariance of the coordinates
  have hψeq : ∀ (h : G) (x) (p), p ∈ (ψ x).source → h.1.φ p ∈ (ψ (PermIso.map h.1 x)).source →
      ψ (PermIso.map h.1 x) (h.1.φ p) = permDeriv φ h.1 x * ψ x p := by
    intro h x p hp hp'
    rw [hψv _ _ hp', hψv _ _ hp, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (Equiv.sum_comp (tr h) _)
    change _ = permDeriv φ h.1 x * ((permDeriv φ (h.1.trans g.1) x)⁻¹ *
      φ (PermIso.map g.1 (PermIso.map h.1 x)) (g.1.φ (h.1.φ p)))
    rw [permDeriv_trans hφ hm h0, mul_inv]
    have := permDeriv_ne_zero hφ hm h0 h.1 x
    field_simp
  -- the radii
  let r : P → ℝ := fun x => ∑ g : G, ‖permDeriv φ g.1 x‖⁻¹
  have hr : ∀ x, 0 < r x := fun x => Finset.sum_pos
    (fun g _ => inv_pos.2 (norm_pos_iff.2 (permDeriv_ne_zero hφ hm h0 g.1 x))) Finset.univ_nonempty
  have hreq : ∀ (h : G) (x), r (PermIso.map h.1 x) = ‖permDeriv φ h.1 x‖ * r x := by
    intro h x
    change ∑ g : G, _ = _ * ∑ g : G, _
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (Equiv.sum_comp (tr h) _)
    change _ = ‖permDeriv φ h.1 x‖ * ‖permDeriv φ (h.1.trans g.1) x‖⁻¹
    rw [permDeriv_trans hφ hm h0, norm_mul, mul_inv]
    have := norm_ne_zero_iff.2 (permDeriv_ne_zero hφ hm h0 h.1 x)
    field_simp
  -- small neighbourhoods of the nodal points
  obtain ⟨V, hV, hVd⟩ := hPf.t2_separation
  let W : P → Set X.S := fun x => (N x ∩ V x.1) ∩
    ⋂ g : G, g.1.φ ⁻¹' (ψ (PermIso.map g.1 x)).source
  have hW : ∀ x, W x ∈ 𝓝 x.1 := fun x => by
    refine inter_mem (inter_mem (hN x)
      ((hV x.1).2.mem_nhds (hV x.1).1)) (iInter_mem.2 fun g => ?_)
    exact ((ψ (PermIso.map g.1 x)).open_source.preimage g.1.φ.continuous).mem_nhds
        (hψm (PermIso.map g.1 x))
  have hψs0 : ∀ x : P, (ψ x).symm 0 = x.1 := fun x => by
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
  let ζ : P → OpenPartialHomeomorph X.S ℂ := fun x =>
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
  refine ⟨ζ, fun x => ⟨?_, ?_, ?_, ?_, ?_⟩, fun x y hxy => ?_, fun g hg x p hp => ?_⟩
  · exact holChart_comp (hψ x)
      (fun z _ => (differentiableAt_id.const_mul _).differentiableWithinAt)
      (fun z _ => by
        have : HasDerivAt (fun z : ℂ => (((ε * r x)⁻¹ : ℝ) : ℂ) * z)
          ((((ε * r x)⁻¹ : ℝ) : ℂ) * 1) z := (hasDerivAt_id z).const_mul _
        change deriv (fun z : ℂ => (((ε * r x)⁻¹ : ℝ) : ℂ) * z) z ≠ 0
        rw [this.deriv, mul_one]; exact hs0 x)
  · rw [hζs]; exact hψm x
  · rw [hζv, hψ0, mul_zero]
  · intro z hz
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨trivial, (hεT x (hscale x z (by simpa using hz))).1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hζW x z hz).1.1
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    refine Set.disjoint_left.1 (hVd x.2 y.2 fun h => hxy (Subtype.ext h))
      (hζW x z hz).1.2 ?_
    rw [← hzw]; exact (hζW y w hw).1.2
  · have hpW : p ∈ W x := by obtain ⟨z, hz, rfl⟩ := hp; exact hζW x z hz
    have hps : p ∈ (ψ x).source := by
      obtain ⟨z, hz, rfl⟩ := hp
      rw [hζsymm]; exact (ψ x).map_target (hεT x (hscale x z (by simpa using hz))).1
    have hgs : g.φ p ∈ (ψ (PermIso.map g x)).source := mem_iInter.1 hpW.2 ⟨g, hg⟩
    refine ⟨by rw [hζs]; exact hgs, ?_⟩
    have hl := norm_pos_iff.2 (permDeriv_ne_zero hφ hm h0 g x)
    have hrx := hr x
    rw [hζv, hζv, hψeq ⟨g, hg⟩ x p hps hgs, hreq ⟨g, hg⟩ x, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp

end GWMemoir.General
