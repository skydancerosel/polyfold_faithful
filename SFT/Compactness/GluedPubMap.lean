import SFT.Compactness.DiscStretch
import SFT.Building.PubLimAngles

/-!
# The conditions P1 and P2 for a glued surface

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.5 (CRS1).  `Z` is isomorphic to the glued surface `S_c` of a noded surface `S = X` with `z_x z_y = c_x`.  The map `φ : S → Z` is `discMap` with
the radii `√|c_x|`, followed by the projection and the isomorphism.

* `GlueOne`: the data `(𝒟, c, k)`, the surface `Z` with the isomorphism, the angles `τ` and the numbers `r` with `c_x = |c_x| e^{2iτ_x} r_x`.
* `GlueOne.φ`, `GlueOne.circ`: the map and the middle circles; `GlueOne.nodeChart`: the coordinates of `Z` at the nodal points which are not resolved.
* **`GlueOne.pubMap`**: the conditions `PubMap` for `φ`, if the special points and the angles of the two buildings correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure

noncomputable section

namespace SFT.Compactness

variable {m : ℕ} {X Z : NodalSurface m}

/-- **The data for one glued surface.**  `τ x` is the angle by which the map turns near `x`, and `r x` is the number of the matching of the circles at `x` and at its partner. -/
structure GlueOne (X Z : NodalSurface m) where
  𝒟 : SmallDiskStructure X
  c : PlumbingPar X
  k : AlmostComplexStructure E2 X.S
  agrees : 𝒟.AgreesOn k
  iso : (𝒟.glueC c k agrees).Iso Z
  τ : nodalPts X → ℝ
  ζ : ℝ
  r : nodalPts X → Circle
  τ_symm : ∀ x, τ (partner x) = τ x
  phase : ∀ x, c.at' x ≠ 0 → c.at' x = (‖c.at' x‖ : ℂ) * (Circle.exp (2 * τ x) * r x : Circle)

namespace GlueOne

variable (G : GlueOne X Z) {x y : nodalPts X} {p q : X.S} {z w : ℂ}

/-- The radii of the middle circles. -/
def α (x : nodalPts X) : ℝ := √‖G.c.at' x‖

/-- The map from the points which survive the gluing. -/
def toZ (p : X.S) : Z.S := G.iso.φ (G.𝒟.proj G.c p)

/-- **The map** `φ : S → Z`. -/
def φ (p : X.S) : Z.S := G.toZ (discMap G.𝒟 G.α G.τ G.ζ p)

/-- The points of the middle circle at `x`, in the coordinate of `x`. -/
def rim (x : nodalPts X) (θ : Circle) : ℂ := (G.α x : ℂ) * (Circle.exp (G.τ x) * θ : Circle)

/-- **The middle circle**. -/
def circ (x : nodalPts X) (θ : Circle) : Z.S := G.toZ (G.𝒟.pt x (G.rim x θ))

/-- The coordinate of `Z` given by the coordinate at `x`. -/
def nodeChart (x : nodalPts X) : OpenPartialHomeomorph Z.S ℂ := G.iso.symm.φ.toHomeomorph.toOpenPartialHomeomorph.trans (G.𝒟.annulusChart G.c x)

theorem α_partner (x : nodalPts X) : G.α (partner x) = G.α x := by rw [α, α, G.c.at_partner]

theorem α_nonneg (x : nodalPts X) : 0 ≤ G.α x := Real.sqrt_nonneg _

theorem α_lt_one (x : nodalPts X) : G.α x < 1 := by
  rw [α, Real.sqrt_lt' one_pos, one_pow]; exact G.c.norm_lt x

theorem norm_rim (x : nodalPts X) (θ : Circle) : ‖G.rim x θ‖ = G.α x := by
  rw [rim, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (G.α_nonneg x)]

theorem rim_mem_dom (x : nodalPts X) (θ : Circle) : G.𝒟.pt x (G.rim x θ) ∈ G.𝒟.dom G.c := mem_dom_half fun y hy => by
  have h1 : ‖G.rim x θ‖ ≤ 1 := (G.norm_rim x θ).le.trans (G.α_lt_one x).le
  rw [← eq_of_mem (pt_mem_cdisk h1 h1) hy, chart_pt h1, norm_rim]; rfl

theorem toZ_eq_iff (hp : p ∈ G.𝒟.dom G.c) (hq : q ∈ G.𝒟.dom G.c) : G.toZ p = G.toZ q ↔ p = q ∨ ∃ x, G.𝒟.RelAt G.c x p q := by
  rw [← proj_eq_iff hp hq]; exact G.iso.φ.injective.eq_iff

theorem contMDiffAt_toZ (hp : p ∈ G.𝒟.dom G.c) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ G.toZ p :=
  (G.iso.φ.contMDiff _).comp p (GluingRel.contMDiffAt_proj (G := G.𝒟.plumb G.c) hp)

theorem injective_mfderiv_toZ (hp : p ∈ G.𝒟.dom G.c) : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.toZ p) := by
  have h1 : Injective ((G.𝒟.plumb G.c).dproj p) := (GluingRel.mfderiv_proj_bijective (G := G.𝒟.plumb G.c) hp).1
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.iso.φ (G.𝒟.proj G.c p) := (G.iso.φ.contMDiff _).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.toZ p = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.iso.φ (G.𝒟.proj G.c p)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (G.𝒟.proj G.c) p) :=
    mfderiv_comp p h2 (GluingRel.mdifferentiableAt_proj (G := G.𝒟.plumb G.c) hp)
  rw [h3]
  exact Injective.comp (g := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.iso.φ (G.𝒟.proj G.c p)) (G.iso.φ.mfderivToContinuousLinearEquiv (by simp) _).injective h1

theorem mem_nodalPts_iff (hp : p ∈ G.𝒟.dom G.c) : G.toZ p ∈ nodalPts Z ↔ p ∈ nodalPts X := by
  have h1 : G.toZ p ∈ nodalPts Z ↔ G.𝒟.proj G.c p ∈ nodalPts (G.𝒟.glueC G.c G.k G.agrees) := by
    constructor
    · rintro ⟨e, he, hpe⟩
      rw [← G.iso.nodes] at he
      obtain ⟨e', he', rfl⟩ := he
      obtain ⟨a, ha, hab⟩ := Sym2.mem_map.1 hpe
      exact ⟨e', he', G.iso.φ.injective hab ▸ ha⟩
    · rintro ⟨e, he, hpe⟩
      exact ⟨Sym2.map G.iso.φ e, G.iso.nodes ▸ mem_image_of_mem _ he, Sym2.mem_map.2 ⟨_, hpe, rfl⟩⟩
  rw [h1, mem_nodalPts_glueC G.agrees]
  constructor
  · rintro ⟨y, hy, h2⟩
    exact (proj_nodal_eq_iff hy hp).1 h2 ▸ y.2
  · intro h
    exact ⟨⟨p, h⟩, (nodal_mem_dom_iff ⟨p, h⟩).1 hp, rfl⟩

/-! ## 1. The image of the map -/

variable {G} (hs : SmallRadii G.α G.ζ)
include hs

theorem discMap_half (hp : p ∉ nodalPts X) : ∀ x, discMap G.𝒟 G.α G.τ G.ζ p ∈ G.𝒟.cdisk x 1 → √‖G.c.at' x‖ < ‖G.𝒟.chart x (discMap G.𝒟 G.α G.τ G.ζ p)‖ := fun _ hx => lt_chart_discMap hs hp hx

theorem discMap_mem_dom (hp : p ∉ nodalPts X) : discMap G.𝒟 G.α G.τ G.ζ p ∈ G.𝒟.dom G.c := mem_dom_half fun x hx => (discMap_half hs hp x hx).le

theorem φ_pt (hz : ‖z‖ ≤ 1) : G.φ (G.𝒟.pt x z) = G.toZ (G.𝒟.pt x (stretch (G.α x) (G.τ x) G.ζ z)) := congrArg G.toZ (discMap_pt hz)

theorem φ_injOn : InjOn G.φ (nodalPts X)ᶜ := fun _ hp _ hq h =>
  discMap_injOn hs hp hq (injOn_half (discMap_half hs hp) (discMap_half hs hq) (G.iso.φ.injective h))

theorem φ_notMem (hp : p ∉ nodalPts X) : G.φ p ∉ nodalPts Z := fun h => discMap_notMem_nodalPts hs hp ((G.mem_nodalPts_iff (discMap_mem_dom hs hp)).1 h)

theorem contMDiffAt_φ (hp : p ∉ nodalPts X) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ G.φ p :=
  (G.contMDiffAt_toZ (discMap_mem_dom hs hp)).comp p (contMDiffAt_discMap hs hp)

theorem injective_mfderiv_φ (hp : p ∉ nodalPts X) : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.φ p) := by
  have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.φ p = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.toZ (discMap G.𝒟 G.α G.τ G.ζ p)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (discMap G.𝒟 G.α G.τ G.ζ) p) :=
    mfderiv_comp p ((G.contMDiffAt_toZ (discMap_mem_dom hs hp)).mdifferentiableAt (by simp)) ((contMDiffAt_discMap hs hp).mdifferentiableAt (by simp))
  rw [h]
  exact Injective.comp (g := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.toZ _) (G.injective_mfderiv_toZ (discMap_mem_dom hs hp)) (injective_mfderiv_discMap hs hp)

theorem φ_marked (i : Fin m) : G.φ (X.marked i) = G.toZ (X.marked i) := congrArg G.toZ (discMap_of_notMem fun x => marked_not_mem x i)

theorem φ_ne_circ (hp : p ∉ nodalPts X) (x : nodalPts X) (θ : Circle) : G.φ p ≠ G.circ x θ := fun h =>
  proj_circle_ne (discMap_half hs hp) (G.norm_rim x θ) ((G.norm_rim x θ).le.trans (G.α_lt_one x).le) (G.iso.φ.injective h)

/-- **The image, the middle circles and the nodal points cover `Z`.** -/
theorem cover (ζ' : Z.S) : ζ' ∈ nodalPts Z ∨ (∃ q ∉ nodalPts X, G.φ q = ζ') ∨ ∃ x θ, G.c.at' x ≠ 0 ∧ G.circ x θ = ζ' := by
  obtain ⟨η, rfl⟩ := G.iso.φ.surjective ζ'
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := G.𝒟.plumb G.c) η
  change G.toZ p ∈ _ ∨ (∃ q ∉ nodalPts X, G.φ q = G.toZ p) ∨ ∃ x θ, G.c.at' x ≠ 0 ∧ G.circ x θ = G.toZ p
  by_cases hn : p ∈ nodalPts X
  · exact Or.inl ((G.mem_nodalPts_iff hp).2 hn)
  -- the points in the image
  have key : ∀ p : X.S, (∀ x, p ∈ G.𝒟.cdisk x 1 → G.α x < ‖G.𝒟.chart x p‖) → ∃ q ∉ nodalPts X, G.φ q = G.toZ p := fun p h => by
    obtain ⟨q, hq, h1⟩ := exists_discMap_eq (τ := G.τ) hs h
    exact ⟨q, hq, congrArg G.toZ h1⟩
  by_cases h : ∀ x, p ∈ G.𝒟.cdisk x 1 → G.α x < ‖G.𝒟.chart x p‖
  · exact Or.inr (Or.inl (key p h))
  push Not at h
  obtain ⟨x, hx, h1⟩ := h
  have h0 : G.c.at' x ≠ 0 := fun h2 => by
    rw [α, h2, norm_zero, Real.sqrt_zero] at h1
    exact chart_ne_zero hx hn (norm_le_zero_iff.1 h1)
  have hα : 0 < G.α x := Real.sqrt_pos.2 (norm_pos_iff.2 h0)
  rcases h1.eq_or_lt with h1 | h1
  · -- the middle circle
    refine Or.inr (Or.inr ⟨x, (Circle.exp (G.τ x))⁻¹ * RawSides.cdir (G.𝒟.chart x p), h0, ?_⟩)
    have h2 : G.rim x ((Circle.exp (G.τ x))⁻¹ * RawSides.cdir (G.𝒟.chart x p)) = G.𝒟.chart x p := by
      rw [rim, mul_inv_cancel_left, ← h1]; exact RawSides.cdir_mul (chart_ne_zero hx hn)
    rw [circ, h2, pt_chart hx.1]
  · -- the other half
    have h2 := (mem_dom_iff hx).1 hp h0
    have hx' : p ∈ G.𝒟.disk x 1 := ⟨hx.1, h1.trans (G.α_lt_one x)⟩
    have h3 := relAt_trans h0 hx' h2
    obtain ⟨q, hq, h4⟩ := key (G.𝒟.trans G.c x p) fun y hy => by
      obtain rfl := eq_of_mem (disk_subset_cdisk _ _ h3.2.2.1) hy
      rw [G.α_partner]
      have h5 := congrArg norm h3.2.2.2
      rw [norm_mul] at h5
      have h6 : G.α x * G.α x = ‖G.c.at' x‖ := Real.mul_self_sqrt (norm_nonneg _)
      by_contra h7
      have h7 := not_lt.1 h7
      have h8 : 0 < ‖G.𝒟.chart x p‖ := (norm_nonneg _).trans_lt h2
      have h9 : ‖G.𝒟.chart x p‖ * ‖G.𝒟.chart (partner x) (G.𝒟.trans G.c x p)‖ < G.α x * G.α x := mul_lt_mul h1 h7 (norm_pos_iff.2 h3.symm.chart_ne_zero) hα.le
      linarith
    exact Or.inr (Or.inl ⟨q, hq, h4.trans (congrArg G.iso.φ h3.proj_eq.symm)⟩)

omit hs

/-! ## 2. The middle circles -/

theorem circ_partner (h0 : G.c.at' x ≠ 0) (θ : Circle) : G.circ (partner x) θ = G.circ x (G.r x * θ⁻¹) := by
  refine (G.toZ_eq_iff (G.rim_mem_dom _ _) (G.rim_mem_dom _ _)).2 (Or.inr ⟨partner x, ?_⟩)
  have h1 : ‖G.rim (partner x) θ‖ < 1 := (G.norm_rim _ θ).trans_lt (G.α_lt_one _)
  have h2 : ‖G.rim x (G.r x * θ⁻¹)‖ < 1 := (G.norm_rim _ _).trans_lt (G.α_lt_one _)
  refine ⟨by rw [G.c.at_partner]; exact h0, pt_mem_disk h1.le h1, by rw [partner_partner]; exact pt_mem_disk h2.le h2, ?_⟩
  rw [partner_partner, chart_pt h1.le, chart_pt h2.le, G.c.at_partner, rim, rim, G.α_partner, G.τ_symm, G.phase x h0]
  have h3 : ((G.α x : ℝ) : ℂ) * (G.α x : ℂ) = (‖G.c.at' x‖ : ℂ) := by rw [← Complex.ofReal_mul]; exact congrArg _ (Real.mul_self_sqrt (norm_nonneg _))
  have h4 : ((Circle.exp (G.τ x) * θ : Circle) : ℂ) * ((Circle.exp (G.τ x) * (G.r x * θ⁻¹) : Circle) : ℂ) = ((Circle.exp (2 * G.τ x) * G.r x : Circle) : ℂ) := by
    rw [← Circle.coe_mul]; congr 1
    rw [two_mul, Circle.exp_add, show Circle.exp (G.τ x) * θ * (Circle.exp (G.τ x) * (G.r x * θ⁻¹)) = Circle.exp (G.τ x) * Circle.exp (G.τ x) * G.r x * (θ * θ⁻¹) by simp only [mul_assoc, mul_comm, mul_left_comm], mul_inv_cancel, mul_one]
  rw [mul_mul_mul_comm, h3, h4]

theorem continuousAt_toZ_pt (hz : ‖z‖ ≤ 1) (hd : G.𝒟.pt x z ∈ G.𝒟.dom G.c) : ContinuousAt (fun z => G.toZ (G.𝒟.pt x z)) z :=
  ContinuousAt.comp (g := G.toZ) (G.contMDiffAt_toZ hd).continuousAt (contMDiffAt_pt hz).continuousAt

theorem continuous_circ (x : nodalPts X) : Continuous (G.circ x) := continuous_iff_continuousAt.2 fun θ => by
  have h1 : Continuous (G.rim x) := continuous_const.mul (continuous_subtype_val.comp (continuous_const.mul continuous_id))
  exact ContinuousAt.comp (g := fun z => G.toZ (G.𝒟.pt x z)) (G.continuousAt_toZ_pt ((G.norm_rim x θ).le.trans (G.α_lt_one x).le) (G.rim_mem_dom x θ)) h1.continuousAt

theorem circ_eq_circ {θ θ' : Circle} (h0 : G.c.at' x ≠ 0) (h : G.circ x θ = G.circ y θ') : (x = y ∧ θ = θ') ∨ y = partner x := by
  have h1 : ∀ x θ, ‖G.rim x θ‖ ≤ 1 := fun x θ => (G.norm_rim x θ).le.trans (G.α_lt_one x).le
  rcases (G.toZ_eq_iff (G.rim_mem_dom _ _) (G.rim_mem_dom _ _)).1 h with h2 | ⟨x', h2⟩
  · have h3 : x = y := eq_of_mem (pt_mem_cdisk (𝒟 := G.𝒟) (h1 x θ) (h1 x θ)) (h2 ▸ pt_mem_cdisk (h1 y θ') (h1 y θ'))
    subst h3
    have h4 := congrArg (G.𝒟.chart x) h2
    rw [chart_pt (h1 _ _), chart_pt (h1 _ _), rim, rim] at h4
    have h5 : ((G.α x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (norm_pos_iff.2 h0)).ne'
    exact Or.inl ⟨rfl, mul_left_cancel (Circle.ext (mul_left_cancel₀ h5 h4))⟩
  · have h3 := eq_of_mem (pt_mem_cdisk (𝒟 := G.𝒟) (h1 x θ) (h1 x θ)) (disk_subset_cdisk _ _ h2.2.1)
    have h4 := eq_of_mem (pt_mem_cdisk (𝒟 := G.𝒟) (h1 y θ') (h1 y θ')) (disk_subset_cdisk _ _ h2.2.2.1)
    exact Or.inr (by rw [h4, h3])

theorem circ_notMem (h0 : G.c.at' x ≠ 0) (θ : Circle) : G.circ x θ ∉ nodalPts Z := fun h => by
  have h1 : ‖G.rim x θ‖ ≤ 1 := (G.norm_rim x θ).le.trans (G.α_lt_one x).le
  refine pt_notMem_nodalPts h1 (norm_pos_iff.1 ?_) ((G.mem_nodalPts_iff (G.rim_mem_dom x θ)).1 h)
  rw [norm_rim]; exact Real.sqrt_pos.2 (norm_pos_iff.2 h0)

theorem eventually_ray (θ : Circle) : ∀ᶠ p : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 θ, 0 < p.1 ∧ ‖(p.1 : ℂ) * p.2‖ < 1 := by
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ρ < 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [tendsto_fst.eventually h1] with p hp
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hp.1.le]; exact hp

/-- **One side of the cut.** -/
theorem rayLim_circ (x : nodalPts X) : RayLim (fun z => G.φ (G.𝒟.pt x z)) (G.circ x) := fun θ => by
  have h1 := rayLim_stretch (a := G.α x) (τ := G.τ x) (ζ := G.ζ) θ
  have h2 := (G.continuousAt_toZ_pt ((G.norm_rim x θ).le.trans (G.α_lt_one x).le) (G.rim_mem_dom x θ)).tendsto.comp h1
  refine h2.congr' ((eventually_ray θ).mono fun p hp => ?_)
  exact (congrArg G.toZ (discMap_pt hp.2.le)).symm

/-! ## 3. The nodal points which are not resolved -/

theorem mem_nodes_toZ (hx : G.c.at' x = 0) : s(G.toZ x.1, G.toZ (partner x).1) ∈ Z.nodes := by
  rw [← G.iso.nodes]
  exact ⟨s(G.𝒟.proj G.c x.1, G.𝒟.proj G.c (partner x).1), ⟨x, hx, rfl⟩, rfl⟩

theorem nodeChart_toZ (hz : ‖z‖ < 1) (h0 : G.c.at' x = 0) : G.toZ (G.𝒟.pt x z) ∈ (G.nodeChart x).source ∧ G.nodeChart x (G.toZ (G.𝒟.pt x z)) = z := by
  have hd : G.𝒟.pt x z ∈ G.𝒟.dom G.c := (mem_dom_iff (pt_mem_cdisk hz.le hz.le)).2 fun h => absurd h0 h
  have h1 : G.iso.symm.φ (G.toZ (G.𝒟.pt x z)) = G.𝒟.proj G.c (G.𝒟.pt x z) := G.iso.φ.symm_apply_apply _
  constructor
  · rw [nodeChart, OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _, ?_⟩
    have h2 : G.𝒟.proj G.c (G.𝒟.pt x z) ∈ (G.𝒟.annulusChart G.c x).source := by
      rw [annulusChart_source]; exact ⟨_, ⟨hd, pt_mem_disk hz.le hz⟩, rfl⟩
    rw [← h1] at h2; exact h2
  · change G.𝒟.annulusChart G.c x (G.iso.symm.φ (G.toZ (G.𝒟.pt x z))) = z
    rw [h1, annulusChart_proj hd (pt_mem_disk hz.le hz), chart_pt hz.le]

theorem nodeChart_hol (h0 : G.c.at' x = 0) : (NodedSurface.ofNodal Z).IsHolChart (G.nodeChart x) (G.toZ x.1) := by
  have h1 := iso_holChart₂ G.iso.symm (annulusChart_hol (𝒟 := G.𝒟) (c := G.c) (x := x) G.agrees)
  have h2 := nodeChart_toZ (G := G) (x := x) (z := 0) (by simp) h0
  have h3 : G.𝒟.pt x 0 = x.1 := GWMemoir.General.SmallDiskStructure.pt_zero x
  rw [h3] at h2
  exact h1.isHolChart h2.1 h2.2

/-- **The side of a nodal point which is not resolved.** -/
theorem sideAt (h0 : G.c.at' x = 0) : SideAt (X := NodedSurface.ofNodal X) (Z := NodedSurface.ofNodal Z) (G.𝒟.chart x) G.φ (G.toZ x.1) (G.nodeChart x) (Homeomorph.mulLeft (Circle.exp (G.τ x))) := by
  have hα : G.α x = 0 := by rw [α, h0, norm_zero, Real.sqrt_zero]
  refine ⟨nodeChart_hol h0, fun θ => ?_, fun θ => ?_⟩
  · have h1 := G.rayLim_circ x θ
    have h2 : G.circ x θ = G.toZ x.1 := by rw [circ, rim, hα, Complex.ofReal_zero, zero_mul]; exact congrArg G.toZ (GWMemoir.General.SmallDiskStructure.pt_zero x)
    rw [h2] at h1; exact h1
  · refine (rayLim_dirOf_stretch (a := G.α x) (τ := G.τ x) (ζ := G.ζ) (G.α_nonneg x) θ).congr' ((eventually_ray θ).mono fun p hp => ?_)
    have h3 : ((p.1 : ℝ) : ℂ) * p.2 ≠ 0 := mul_ne_zero (by exact_mod_cast hp.1.ne') (Circle.coe_ne_zero _)
    have h4 : ‖stretch (G.α x) (G.τ x) G.ζ ((p.1 : ℂ) * p.2)‖ < 1 := by
      rw [hα, norm_stretch le_rfl h3, radR_zero_left]; exact hp.2
    have h5 : G.φ ((G.𝒟.chart x).symm ((p.1 : ℂ) * p.2)) = _ := congrArg G.toZ (discMap_pt hp.2.le)
    exact congrArg dirOf ((congrArg (G.nodeChart x) h5).trans (nodeChart_toZ h4 h0).2).symm

end GlueOne

/-! ## 4. The data on the points of the surface -/

section Ext

variable (𝒟 : SmallDiskStructure X)

open Classical in
/-- The coordinates of the discs at the nodal points; other points get some coordinate. -/
def chartAtNode (x : X.S) : OpenPartialHomeomorph X.S ℂ := if h : x ∈ nodalPts X then 𝒟.chart ⟨x, h⟩ else ((NodedSurface.ofNodal X).exists_isHolChart x).choose

theorem chartAtNode_eq (x : nodalPts X) : chartAtNode 𝒟 x.1 = 𝒟.chart x := dif_pos x.2

theorem chartAtNode_hol (x : X.S) (hx : x ∈ nodalPts X) : (NodedSurface.ofNodal X).IsHolChart (chartAtNode 𝒟 x) x := by
  rw [chartAtNode_eq 𝒟 ⟨x, hx⟩]; exact SmallDiskStructure.isHolChart (𝒟 := 𝒟) ⟨x, hx⟩

theorem exists_pair {x y : X.S} (h : s(x, y) ∈ X.nodes) : ∃ ξ : nodalPts X, x = ξ.1 ∧ y = (partner ξ).1 := by
  have hx : x ∈ nodalPts X := ⟨_, h, Sym2.mem_mk_left _ _⟩
  have hy : y ∈ nodalPts X := ⟨_, h, Sym2.mem_mk_right _ _⟩
  exact ⟨⟨x, hx⟩, rfl, congrArg Subtype.val (mem_nodes_iff (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) |>.1 h)⟩

open Classical in
/-- The number of the matching at a nodal pair, and `1` for other pairs. -/
def matchAt (r : nodalPts X → Circle) (x y : X.S) : Circle := if h : s(x, y) ∈ X.nodes then r (exists_pair h).choose else 1

theorem matchAt_eq (r : nodalPts X → Circle) (x : nodalPts X) : matchAt r x.1 (partner x).1 = r x := by
  have h := exists_pair (pair_mem x)
  rw [matchAt, dif_pos (pair_mem x), ← Subtype.ext h.choose_spec.1]

theorem matchAt_symm {r : nodalPts X → Circle} (hr : ∀ x, r (partner x) = r x) (x y : X.S) : matchAt r x y = matchAt r y x := by
  by_cases h : s(x, y) ∈ X.nodes
  · obtain ⟨ξ, rfl, rfl⟩ := exists_pair h
    have h1 := matchAt_eq r (partner ξ)
    rw [partner_partner] at h1
    rw [matchAt_eq, h1, hr]
  · rw [matchAt, dif_neg h, matchAt, dif_neg (by rwa [Sym2.eq_swap])]

end Ext

namespace GlueOne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

variable (G : GlueOne X Z)

/-- The pair is resolved. -/
def gl (x y : X.S) : Prop := ∃ ξ : nodalPts X, x = ξ.1 ∧ y = (partner ξ).1 ∧ G.c.at' ξ ≠ 0

open Classical in
/-- The middle circles, for all pairs of points. -/
def circAt (x _y : X.S) (θ : Circle) : Z.S := if h : x ∈ nodalPts X then G.circ ⟨x, h⟩ θ else G.toZ x

theorem circAt_eq (x : nodalPts X) (y : X.S) : G.circAt x.1 y = G.circ x := funext fun _ => dif_pos x.2

theorem gl_iff (x : nodalPts X) : G.gl x.1 (partner x).1 ↔ G.c.at' x ≠ 0 :=
  ⟨fun ⟨_, h1, _, h2⟩ => by rwa [Subtype.ext h1], fun h => ⟨x, rfl, rfl, h⟩⟩

/-- **The conditions P1 and P2** for the map `φ`.  The hypotheses: the free points of `B'` are the images of those of `B`, which are marked points, and at a pair of `B'` between two floors the number of the angle is `e^{2iτ_x} r_x`. -/
theorem pubMap (hs : SmallRadii G.α G.ζ) {B : BuildingData H (NodedSurface.ofNodal X)} {B' : BuildingData H (NodedSurface.ofNodal Z)} (hneg : B'.neg = G.toZ '' B.neg) (hmark : B'.mark = G.toZ '' B.mark) (hpos : B'.pos = G.toZ '' B.pos)
    (hm : B.neg ∪ B.mark ∪ B.pos ⊆ range X.marked)
    (hang : ∀ x, G.c.at' x = 0 → B'.IsIface (G.toZ x.1) (G.toZ (partner x).1) →
      AngleNum (NodedSurface.ofNodal Z) (B'.angle (G.toZ x.1) (G.toZ (partner x).1)) (G.nodeChart x) (G.nodeChart (partner x)) (G.toZ x.1) (G.toZ (partner x).1) (Circle.exp (2 * G.τ x) * G.r x)) :
    PubMap B B' (chartAtNode G.𝒟) (matchAt G.r) G.φ G.gl G.circAt G.toZ := by
  have hmk : ∀ A : Set X.S, A ⊆ range X.marked → G.toZ '' A = G.φ '' A := fun A hA => image_congr fun p hp => by
    obtain ⟨i, rfl⟩ := hA hp; exact (φ_marked hs i).symm
  have hd : ∀ x, G.c.at' x = 0 → x.1 ∈ G.𝒟.dom G.c := fun x h => (nodal_mem_dom_iff x).2 h
  exact
  { smooth := fun q hq => contMDiffAt_φ hs hq
    immersive := fun q hq => injective_mfderiv_φ hs hq
    injOn := φ_injOn hs
    neg_eq := hneg.trans (hmk _ fun p hp => hm (Or.inl (Or.inl hp)))
    mark_eq := hmark.trans (hmk _ fun p hp => hm (Or.inl (Or.inr hp)))
    pos_eq := hpos.trans (hmk _ fun p hp => hm (Or.inr hp))
    gl_symm := by
      rintro x y ⟨ξ, rfl, rfl, h⟩
      exact ⟨partner ξ, rfl, by rw [partner_partner], by rwa [G.c.at_partner]⟩
    curve := by
      rintro x y hn hg
      obtain ⟨ξ, rfl, rfl⟩ := exists_pair hn
      have h0 := (G.gl_iff ξ).1 hg
      rw [circAt_eq, chartAtNode_eq, chartAtNode_eq, matchAt_eq]
      refine ⟨G.continuous_circ ξ, fun θ θ' h => ?_, circ_notMem h0, G.rayLim_circ ξ, ?_⟩
      · exact (circ_eq_circ h0 h).elim (fun h => h.2) fun h => absurd h.symm (partner_ne ξ)
      · have h1 := G.rayLim_circ (partner ξ)
        rw [show G.circ (partner ξ) = fun θ => G.circ ξ (G.r ξ * θ⁻¹) from funext (circ_partner h0)] at h1
        exact h1
    node := by
      rintro x y hn hg
      obtain ⟨ξ, rfl, rfl⟩ := exists_pair hn
      have h0 : G.c.at' ξ = 0 := by_contra fun h => hg ((G.gl_iff ξ).2 h)
      rw [chartAtNode_eq, chartAtNode_eq, matchAt_eq]
      refine ⟨G.nodeChart ξ, G.nodeChart (partner ξ), _, _, sideAt h0, sideAt (by rwa [G.c.at_partner]), fun hi θ v w ⟨ρ, hρ, h1⟩ ⟨ρ', hρ', h2⟩ => (hang ξ h0 hi v w).2 ⟨ρ * ρ', mul_pos hρ hρ', ?_⟩⟩
      rw [h1, h2]
      have h3 : (Homeomorph.mulLeft (Circle.exp (G.τ ξ)) θ) * (Homeomorph.mulLeft (Circle.exp (G.τ (partner ξ))) (G.r ξ * θ⁻¹)) = Circle.exp (2 * G.τ ξ) * G.r ξ := by
        change Circle.exp (G.τ ξ) * θ * (Circle.exp (G.τ (partner ξ)) * (G.r ξ * θ⁻¹)) = _
        rw [G.τ_symm, two_mul, Circle.exp_add, show Circle.exp (G.τ ξ) * θ * (Circle.exp (G.τ ξ) * (G.r ξ * θ⁻¹)) = Circle.exp (G.τ ξ) * Circle.exp (G.τ ξ) * G.r ξ * (θ * θ⁻¹) by simp only [mul_assoc, mul_comm, mul_left_comm], mul_inv_cancel, mul_one]
      rw [← h3, Circle.coe_mul]; push_cast; ring
    nodes_iff := fun p => by
      constructor
      · intro hp
        have hp' : p ∈ Z.nodes := hp
        rw [← G.iso.nodes] at hp'
        obtain ⟨_, ⟨ξ, h0, rfl⟩, rfl⟩ := hp'
        exact ⟨ξ.1, (partner ξ).1, pair_mem ξ, fun h => (G.gl_iff ξ).1 h h0, rfl⟩
      · rintro ⟨x, y, hn, hg, rfl⟩
        obtain ⟨ξ, rfl, rfl⟩ := exists_pair hn
        exact mem_nodes_toZ (by_contra fun h => hg ((G.gl_iff ξ).2 h))
    pt_inj := fun x y x' y' hn hg hn' hg' h => by
      obtain ⟨ξ, rfl, rfl⟩ := exists_pair hn
      obtain ⟨ξ', rfl, rfl⟩ := exists_pair hn'
      have h0 : G.c.at' ξ = 0 := by_contra fun h => hg ((G.gl_iff ξ).2 h)
      have h0' : G.c.at' ξ' = 0 := by_contra fun h => hg' ((G.gl_iff ξ').2 h)
      exact (proj_nodal_eq_iff h0 (hd ξ' h0')).1 (G.iso.φ.injective h)
    image_notMem := fun q hq => φ_notMem hs hq
    image_curve := fun q hq x y hn _ θ => by
      obtain ⟨ξ, rfl, rfl⟩ := exists_pair hn
      rw [circAt_eq]; exact φ_ne_circ hs hq ξ θ
    curve_curve := fun x y x' y' hn hg hn' _ θ θ' h => by
      obtain ⟨ξ, rfl, rfl⟩ := exists_pair hn
      obtain ⟨ξ', rfl, rfl⟩ := exists_pair hn'
      rw [circAt_eq, circAt_eq] at h
      rcases circ_eq_circ ((G.gl_iff ξ).1 hg) h with ⟨rfl, -⟩ | rfl
      · rfl
      · rw [partner_partner]; exact Sym2.eq_swap
    cover := fun p => by
      rcases cover hs p with h | h | ⟨x, θ, h0, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨x.1, (partner x).1, pair_mem x, (G.gl_iff x).2 h0, θ, by rw [circAt_eq]; exact h⟩) }

end GlueOne

end SFT.Compactness
