import SFT.Building.NeckCut
import SFT.Building.PubLim

/-!
# The closed neck is a sphere

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Sections 4.4 and 4.5.

* `simplyConnected_of_plane`: a component of a surface which is the image of an injective continuous map of `ℂ ∪ ∞` is simply connected.
* `RawSides Z f g η`: the maps `f_e` of the punctured discs `{0 < |z| < 16}` into `Z`, with the corrections `g_e`, such that `F_e = f_e ∘ g_e⁻¹` are holomorphic annuli (`CutSides`).
* `RawSides.sph`: the map `f_e` with values in the cut surface, extended to `ℂ ∖ 0`.
* **`RawSides.curve_sphere`**: if both sides converge to the same closed curve, the two sides, the curve and the two discs are a sphere.
* **`RawSides.node_sphere`**: if one side converges to a point, the side, the point and the disc are a sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.General.NeckSystem

noncomputable section

namespace SFT

variable {m N : ℕ}

/-! ## 1. Spheres -/

open Classical in
/-- **A component which is the image of `ℂ ∪ ∞`** under an injective continuous map is simply connected. -/
theorem simplyConnected_of_plane {Y : NodalSurface m} {G : ℂ → Y.S} (hc : Continuous G) (hi : Injective G) {q : Y.S} (hq : ∀ ξ, G ξ ≠ q) (hlim : Tendsto G (comap norm atTop) (𝓝 q)) (ho : IsOpen (insert q (range G))) :
    connectedComponent q = insert q (range G) ∧ SimplyConnectedSpace (connectedComponent q) := by
  let T : S2 → Y.S := fun p => if p = inftyS then q else G (zetaS p)
  have hT : Continuous T := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p = inftyS
    · subst hp
      have h0 : T inftyS = q := if_pos rfl
      rw [ContinuousAt, h0, ← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨?_, by rw [tendsto_pure_left]; intro s hs; rw [h0]; exact mem_of_mem_nhds hs⟩
      have h1 : Tendsto (fun p => ‖etaS p‖⁻¹) (𝓝[≠] inftyS) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have h2 := (etaS.continuousAt inftyS_mem_etaS).norm.tendsto
          rw [etaS_inftyS, norm_zero] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (etaS.open_source.mem_nhds inftyS_mem_etaS)] with p hp hp'
          refine norm_pos_iff.2 fun h => hp (etaS.injOn hp' inftyS_mem_etaS (h.trans etaS_inftyS.symm))
      refine (hlim.comp (tendsto_comap_iff.2 (h1.congr' ?_ : Tendsto (norm ∘ fun p => zetaS p) (𝓝[≠] inftyS) atTop))).congr' ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (etaS.open_source.mem_nhds inftyS_mem_etaS)] with p hp hp'
        rw [etaS_eq_inv (mem_zetaS_source.2 hp) (mem_etaS_source.1 hp'), norm_inv, inv_inv]; rfl
      · filter_upwards [self_mem_nhdsWithin] with p hp using (if_neg hp).symm
    · have h1 : p ∈ zetaS.source := mem_zetaS_source.2 hp
      refine (hc.continuousAt.comp (zetaS.continuousAt h1)).congr ?_
      filter_upwards [zetaS.open_source.mem_nhds h1] with p' hp' using (if_neg (mem_zetaS_source.1 hp')).symm
  have hTi : Injective T := fun p p' h => by
    by_cases hp : p = inftyS <;> by_cases hp' : p' = inftyS
    · rw [hp, hp']
    · rw [show T p = q from if_pos hp, show T p' = _ from if_neg hp'] at h; exact absurd h.symm (hq _)
    · rw [show T p' = q from if_pos hp', show T p = _ from if_neg hp] at h; exact absurd h (hq _)
    · rw [show T p = _ from if_neg hp, show T p' = _ from if_neg hp'] at h
      exact zetaS.injOn (mem_zetaS_source.2 hp) (mem_zetaS_source.2 hp') (hi h)
  have hr : range T = insert q (range G) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p = inftyS
      · exact Or.inl (if_pos hp)
      · exact Or.inr ⟨zetaS p, (if_neg hp).symm⟩
    · rintro (rfl | ⟨ξ, rfl⟩)
      · exact ⟨inftyS, if_pos rfl⟩
      · refine ⟨zetaS.symm ξ, (if_neg (mem_zetaS_source.1 (zetaS.map_target (mem_univ _)))).trans ?_⟩
        rw [zetaS_symm_apply]
  have hsc : SimplyConnectedSpace S2 := p1so_simplyConnected
  have hcomp : connectedComponent q = insert q (range G) := by
    rw [← hr]
    refine Subset.antisymm ?_ ((isPreconnected_range hT).subset_connectedComponent ⟨inftyS, if_pos rfl⟩)
    exact IsClopen.connectedComponent_subset ⟨(isCompact_range hT).isClosed, hr ▸ ho⟩ ⟨inftyS, if_pos rfl⟩
  refine ⟨hcomp, ?_⟩
  let T' : S2 → connectedComponent q := fun p => ⟨T p, by rw [hcomp, ← hr]; exact mem_range_self p⟩
  have hT' : Continuous T' := hT.subtype_mk _
  have hb : Bijective T' := ⟨fun p p' h => hTi (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
    rw [hcomp, ← hr] at hx
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, Subtype.ext hp⟩⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective T' hb) hT').symm.toHomotopyEquiv.simplyConnectedSpace

/-! ## 2. The two sides in the cut surface -/

variable {Z : NodalSurface m}

/-- **The maps `f_e : {0 < |z| < 16} → Z`** with corrections `g_e` near the identity, such that `f_e ∘ g_e⁻¹` is holomorphic on `{η < |ζ| < 31/2}`. -/
structure RawSides (Z : NodalSurface m) (f : Fin N → ℂ → Z.S) (g : Fin N → ℂ ≃ₜ ℂ) (η : ℝ) : Prop where
  sides : CutSides Z (fun e ζ => f e ((g e).symm ζ)) η
  cont : ∀ e z, 0 < ‖z‖ → ‖z‖ < 16 → ContinuousAt (f e) z
  inj : ∀ e e' z z', 0 < ‖z‖ → ‖z‖ < 16 → 0 < ‖z'‖ → ‖z'‖ < 16 → f e z = f e' z' → e = e' ∧ z = z'
  near : ∀ e z, ‖g e z - z‖ ≤ η / 4

namespace RawSides

variable {f : Fin N → ℂ → Z.S} {g : Fin N → ℂ ≃ₜ ℂ} {η : ℝ} (D : RawSides Z f g η)

include D in
theorem lt_g {e : Fin N} {z : ℂ} : ‖z‖ - η / 4 ≤ ‖g e z‖ := by
  have h1 := D.near e z
  have h2 := norm_sub_norm_le z (g e z)
  rw [norm_sub_rev] at h2
  linarith

include D in
theorem g_lt {e : Fin N} {z : ℂ} : ‖g e z‖ ≤ ‖z‖ + η / 4 := by
  have h1 := D.near e z
  have h2 := norm_sub_norm_le (g e z) z
  linarith

theorem ext_g (e : Fin N) {z : ℂ} (h : ‖g e z‖ < 13 / 2) : D.sides.ext e (g e z) = D.sides.sys.outer (f e z) := by
  rw [D.sides.ext_outer h, (g e).symm_apply_apply]

theorem mem_core {e : Fin N} {z : ℂ} (h0 : 0 < ‖z‖) (h : ‖z‖ < 6) : f e z ∈ D.sides.sys.core := by
  have hη := D.sides.le
  have hη0 := D.sides.pos
  by_cases h1 : 1 < ‖z‖
  · have := D.sides.mem_core (e := e) (ζ := g e z) (by linarith [D.lt_g (e := e) (z := z)]) (by linarith [D.g_lt (e := e) (z := z)])
    rwa [(g e).symm_apply_apply] at this
  · refine D.sides.mem_core_of_notMem fun e' ζ' a1 a2 h3 => ?_
    have b1 := D.lt_g (e := e') (z := (g e').symm ζ')
    have b2 := D.g_lt (e := e') (z := (g e').symm ζ')
    rw [(g e').apply_symm_apply] at b1 b2
    obtain ⟨-, h4⟩ := D.inj _ _ _ _ (by linarith) (by linarith) h0 (by linarith) h3
    rw [h4] at b2
    linarith

/-- **The map `f_e` with values in the cut surface**, extended to large `z`. -/
def sph (e : Fin N) (z : ℂ) : D.sides.sys.cut.S := if ‖z‖ < 4 then D.sides.sys.outer (f e z) else D.sides.ext e (g e z)

theorem sph_outer {e : Fin N} {z : ℂ} (h : ‖z‖ < 6) : D.sph e z = D.sides.sys.outer (f e z) := by
  have hη := D.sides.le
  by_cases h1 : ‖z‖ < 4
  · exact if_pos h1
  · exact (if_neg h1).trans (D.ext_g e (by linarith [D.g_lt (e := e) (z := z)]))

theorem sph_ext {e : Fin N} {z : ℂ} (h : 2 * η ≤ ‖z‖) : η < ‖g e z‖ ∧ D.sph e z = D.sides.ext e (g e z) := by
  have hη := D.sides.le
  have hη0 := D.sides.pos
  refine ⟨by linarith [D.lt_g (e := e) (z := z)], ?_⟩
  by_cases h1 : ‖z‖ < 4
  · exact (if_pos h1).trans (D.ext_g e (by linarith [D.g_lt (e := e) (z := z)])).symm
  · exact if_neg h1

theorem continuousAt_sph {e : Fin N} {z : ℂ} (h0 : z ≠ 0) : ContinuousAt (D.sph e) z := by
  have hη := D.sides.le
  by_cases h : ‖z‖ < 6
  · have h1 : ContinuousAt (fun z => D.sides.sys.outer (f e z)) z := ContinuousAt.comp (g := D.sides.sys.outer) (continuousAt_outer (D.mem_core (norm_pos_iff.2 h0) h)) (D.cont e z (norm_pos_iff.2 h0) (by linarith))
    refine h1.congr ?_
    filter_upwards [(continuous_norm.tendsto z).eventually_lt_const h] with w hw using (D.sph_outer hw).symm
  · have h2 : 1 < ‖z‖ := by linarith
    have h1 : ContinuousAt (fun z => D.sides.ext e (g e z)) z := ContinuousAt.comp (g := D.sides.ext e) (D.sides.holInto_ext (D.sph_ext (by linarith)).1).1 (g e).continuous.continuousAt
    refine h1.congr ?_
    filter_upwards [(continuous_norm.tendsto z).eventually_const_lt h2] with w hw using (D.sph_ext (by linarith)).2.symm

/-- A point of `Z` which is a value of the extended map. -/
theorem of_outer_eq_sph {p : Z.S} (hp : p ∈ D.sides.sys.core) {e : Fin N} {z : ℂ} (h0 : z ≠ 0) (h : D.sides.sys.outer p = D.sph e z) : ‖z‖ < 8 ∧ p = f e z := by
  have hη := D.sides.le
  by_cases h1 : ‖z‖ < 6
  · rw [D.sph_outer h1] at h
    exact ⟨by linarith, outer_inj hp (D.mem_core (norm_pos_iff.2 h0) h1) h⟩
  · obtain ⟨h2, h3⟩ := D.sph_ext (e := e) (z := z) (by linarith)
    rw [h3] at h
    obtain ⟨h4, h5⟩ := D.sides.of_outer_eq_ext hp h2 h
    rw [(g e).symm_apply_apply] at h5
    exact ⟨by linarith [D.lt_g (e := e) (z := z)], h5⟩

theorem sph_inj {e e' : Fin N} {z z' : ℂ} (h0 : z ≠ 0) (h0' : z' ≠ 0) (h : D.sph e z = D.sph e' z') : e = e' ∧ z = z' := by
  have hη := D.sides.le
  by_cases h1 : ‖z‖ < 6
  · rw [D.sph_outer h1] at h
    obtain ⟨h2, h3⟩ := D.of_outer_eq_sph (D.mem_core (norm_pos_iff.2 h0) h1) h0' h
    exact D.inj _ _ _ _ (norm_pos_iff.2 h0) (by linarith) (norm_pos_iff.2 h0') (by linarith) h3
  by_cases h1' : ‖z'‖ < 6
  · rw [D.sph_outer h1'] at h
    obtain ⟨h2, h3⟩ := D.of_outer_eq_sph (D.mem_core (norm_pos_iff.2 h0') h1') h0 h.symm
    have h4 := D.inj _ _ _ _ (norm_pos_iff.2 h0') (by linarith) (norm_pos_iff.2 h0) (by linarith) h3
    exact ⟨h4.1.symm, h4.2.symm⟩
  obtain ⟨a1, a2⟩ := D.sph_ext (e := e) (z := z) (by linarith)
  obtain ⟨b1, b2⟩ := D.sph_ext (e := e') (z := z') (by linarith)
  rw [a2, b2] at h
  obtain ⟨rfl, h3⟩ := D.sides.ext_inj a1 b1 h
  exact ⟨rfl, (g e).injective h3⟩

theorem sph_ne_ctr {e e' : Fin N} {z : ℂ} (h0 : z ≠ 0) : D.sph e z ≠ D.sides.ctr e' := by
  have hη := D.sides.le
  by_cases h1 : ‖z‖ < 6
  · rw [D.sph_outer h1]; exact outer_ne_center (D.mem_core (norm_pos_iff.2 h0) h1)
  · obtain ⟨a1, a2⟩ := D.sph_ext (e := e) (z := z) (by linarith)
    rw [a2]; exact D.sides.ext_ne_ctr a1

theorem tendsto_sph (e : Fin N) : Tendsto (D.sph e) (comap norm atTop) (𝓝 (D.sides.ctr e)) := by
  have hη := D.sides.le
  have h1 : Tendsto (g e) (comap norm atTop) (comap norm atTop) := by
    refine tendsto_comap_iff.2 (tendsto_atTop_mono (f := fun z : ℂ => ‖z‖ - η / 4) (fun z => D.lt_g) ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_comap
  refine ((D.sides.tendsto_ext e).comp h1).congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (1 : ℝ))] with z hz
  have hz : 1 < ‖z‖ := hz
  exact (D.sph_ext (by linarith)).2.symm

/-- Every point on a side has a neighbourhood which consists of points of the side and the centre. -/
theorem sph_nhds {e : Fin N} {z : ℂ} (h : 1 ≤ ‖z‖) : D.sph e '' {z | z ≠ 0} ∈ 𝓝 (D.sph e z) := by
  have hη := D.sides.le
  have hη0 := D.sides.pos
  obtain ⟨a1, a2⟩ := D.sph_ext (e := e) (z := z) (by linarith)
  have hO : IsOpen {ζ : ℂ | 3 / 4 * 1 < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  refine mem_of_superset ((D.sides.isOpen_ext_image e hO fun ζ (hζ : 3 / 4 * 1 < ‖ζ‖) => by linarith).mem_nhds (a2 ▸ mem_image_of_mem _ ?_)) ?_
  · change (3 / 4 * 1 : ℝ) < ‖g e z‖
    linarith [D.lt_g (e := e) (z := z)]
  · rintro _ ⟨ζ, hζ, rfl⟩
    have hζ : 3 / 4 * 1 < ‖ζ‖ := hζ
    have b1 := D.g_lt (e := e) (z := (g e).symm ζ)
    rw [(g e).apply_symm_apply] at b1
    have b3 : 5 / 8 ≤ ‖(g e).symm ζ‖ := by linarith
    refine ⟨(g e).symm ζ, norm_pos_iff.1 (by linarith), ?_⟩
    by_cases h5 : ‖(g e).symm ζ‖ < 6
    · rw [D.sph_outer h5, D.sides.ext_outer]
      have b2 := D.g_lt (e := e) (z := (g e).symm ζ)
      rw [(g e).apply_symm_apply] at b2
      linarith
    · rw [(D.sph_ext (by linarith)).2, (g e).apply_symm_apply]

theorem ctr_nhds (e : Fin N) : insert (D.sides.ctr e) (D.sph e '' {z | z ≠ 0}) ∈ 𝓝 (D.sides.ctr e) := by
  have hη := D.sides.le
  refine mem_of_superset (D.sides.ctr_nhds e) (insert_subset_insert ?_)
  rintro _ ⟨ζ, hζ, rfl⟩
  have hζ : 3 < ‖ζ‖ := hζ
  have b1 := D.g_lt (e := e) (z := (g e).symm ζ)
  rw [(g e).apply_symm_apply] at b1
  exact ⟨(g e).symm ζ, norm_pos_iff.1 (by linarith), by rw [(D.sph_ext (by linarith)).2, (g e).apply_symm_apply]⟩

/-! ## 3. The two cases -/

/-- The direction of a number, as a point of the circle. -/
def cdir (ξ : ℂ) : Circle := if h : ξ = 0 then 1 else (⟨ξ / (‖ξ‖ : ℂ), by
  refine mem_sphere_zero_iff_norm.2 ?_
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]⟩ : Circle)

theorem coe_cdir {ξ : ℂ} (h : ξ ≠ 0) : (cdir ξ : ℂ) = ξ / (‖ξ‖ : ℂ) := congrArg Subtype.val (dif_neg h : cdir ξ = _)

theorem cdir_mul {ξ : ℂ} (h : ξ ≠ 0) : (‖ξ‖ : ℂ) * cdir ξ = ξ := by
  rw [coe_cdir h, mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 h)]

theorem cdir_eq {ρ : ℝ} (hρ : 0 < ρ) (θ : Circle) : cdir ((ρ : ℂ) * θ) = θ := by
  have h : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h1 : (ρ : ℂ) * θ ≠ 0 := mul_ne_zero h (Circle.coe_ne_zero θ)
  refine Circle.ext ?_
  rw [coe_cdir h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  field_simp

theorem norm_real_mul {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : Circle) : ‖(ρ : ℂ) * θ‖ = ρ := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

theorem continuousAt_cdir {ξ : ℂ} (h : ξ ≠ 0) : ContinuousAt cdir ξ := by
  refine Topology.IsEmbedding.subtypeVal.continuousAt_iff.2 ?_
  have h1 : ContinuousAt (fun ξ : ℂ => ξ / (‖ξ‖ : ℂ)) ξ := continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt (by exact_mod_cast norm_ne_zero_iff.2 h)
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds h] with w hw using (coe_cdir hw).symm

section Curve

variable {f : Fin 2 → ℂ → Z.S} {g : Fin 2 → ℂ ≃ₜ ℂ} (D : RawSides Z f g η) {Γ : Circle → Z.S} {r : Circle}

/-- The parameter of the second side. -/
def par2 (r : Circle) (ξ : ℂ) : ℂ := ((‖ξ‖⁻¹ - 1 : ℝ) : ℂ) * (r * (cdir ξ)⁻¹ : Circle)

/-- The parameter of the first side. -/
def par1 (ξ : ℂ) : ℂ := ((‖ξ‖ - 1 : ℝ) : ℂ) * (cdir ξ : ℂ)

theorem par1_inj {ξ ξ' : ℂ} (h : 1 < ‖ξ‖) (h' : 1 < ‖ξ'‖) (he : par1 ξ = par1 ξ') : ξ = ξ' := by
  have h1 := congrArg norm he
  rw [par1, par1, norm_real_mul (by linarith), norm_real_mul (by linarith)] at h1
  have h2 := congrArg cdir he
  rw [par1, par1, cdir_eq (by linarith), cdir_eq (by linarith)] at h2
  rw [← cdir_mul (ξ := ξ) (norm_pos_iff.1 (by linarith)), ← cdir_mul (ξ := ξ') (norm_pos_iff.1 (by linarith)), h2, show ‖ξ‖ = ‖ξ'‖ by linarith]

theorem inv_sub_pos {ξ : ℂ} (h0 : ξ ≠ 0) (h : ‖ξ‖ < 1) : 0 < ‖ξ‖⁻¹ - 1 := by
  have := (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h; linarith

theorem par2_inj {ξ ξ' : ℂ} (h0 : ξ ≠ 0) (h : ‖ξ‖ < 1) (h0' : ξ' ≠ 0) (h' : ‖ξ'‖ < 1) (he : par2 r ξ = par2 r ξ') : ξ = ξ' := by
  have a := inv_sub_pos h0 h
  have a' := inv_sub_pos h0' h'
  have h1 := congrArg norm he
  rw [par2, par2, norm_real_mul a.le, norm_real_mul a'.le] at h1
  have h2 := congrArg cdir he
  rw [par2, par2, cdir_eq a, cdir_eq a'] at h2
  have h3 : ‖ξ‖ = ‖ξ'‖ := inv_injective (by linarith)
  rw [← cdir_mul h0, ← cdir_mul h0', inv_injective (mul_left_cancel h2), h3]

open Classical in
/-- **The parametrization of the closed neck**: the first side for `|ξ| > 1`, the curve for `|ξ| = 1`, and the second side for `|ξ| < 1`. -/
def joinC (Γ : Circle → Z.S) (r : Circle) (ξ : ℂ) : D.sides.sys.cut.S :=
  if ξ = 0 then D.sides.ctr 1 else if 1 < ‖ξ‖ then D.sph 0 (par1 ξ) else if ‖ξ‖ < 1 then D.sph 1 (par2 r ξ) else D.sides.sys.outer (Γ (cdir ξ))

/-- **The two sides, the curve and the two discs are a sphere.** -/
theorem curve_sphere (hΓc : Continuous Γ) (hΓi : Injective Γ) (h0 : RayLim (f 0) Γ) (h1 : RayLim (f 1) fun θ => Γ (r * θ⁻¹)) (hne : ∀ e z θ, 0 < ‖z‖ → ‖z‖ < 16 → f e z ≠ Γ θ)
    (hop : IsOpen (range Γ ∪ ⋃ e, f e '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1})) :
    connectedComponent (D.sides.ctr 0) = {D.sides.ctr 0, D.sides.ctr 1} ∪ D.sides.sys.outer '' range Γ ∪ ⋃ e, D.sph e '' {z | z ≠ 0} ∧ SimplyConnectedSpace (connectedComponent (D.sides.ctr 0)) := by
  have hη := D.sides.le
  have hΓm : ∀ θ, Γ θ ∈ D.sides.sys.core := fun θ => D.sides.mem_core_of_notMem fun e ζ a1 a2 h => by
    have b1 := D.lt_g (e := e) (z := (g e).symm ζ)
    have b2 := D.g_lt (e := e) (z := (g e).symm ζ)
    rw [(g e).apply_symm_apply] at b1 b2
    exact hne e _ θ (by linarith) (by linarith) h
  have hΓs : ∀ e z θ, z ≠ 0 → D.sides.sys.outer (Γ θ) ≠ D.sph e z := fun e z θ hz h => by
    obtain ⟨b1, b2⟩ := D.of_outer_eq_sph (hΓm θ) hz h
    exact hne e z θ (norm_pos_iff.2 hz) (by linarith) b2.symm
  let G := D.joinC Γ r
  have G0 : G 0 = D.sides.ctr 1 := if_pos rfl
  have G1 : ∀ ξ, 1 < ‖ξ‖ → G ξ = D.sph 0 (par1 ξ) ∧ par1 ξ ≠ 0 := fun ξ h =>
    ⟨(if_neg (norm_pos_iff.1 (by linarith))).trans (if_pos h), norm_pos_iff.1 (by rw [par1, norm_real_mul (by linarith)]; linarith)⟩
  have G2 : ∀ ξ, ξ ≠ 0 → ‖ξ‖ < 1 → G ξ = D.sph 1 (par2 r ξ) ∧ par2 r ξ ≠ 0 := fun ξ h h' =>
    ⟨(if_neg h).trans ((if_neg h'.not_gt).trans (if_pos h')), norm_pos_iff.1 (by rw [par2, norm_real_mul (inv_sub_pos h h').le]; exact inv_sub_pos h h')⟩
  have G3 : ∀ ξ, ‖ξ‖ = 1 → G ξ = D.sides.sys.outer (Γ (cdir ξ)) := fun ξ h =>
    (if_neg (norm_pos_iff.1 (by linarith))).trans ((if_neg h.le.not_gt).trans (if_neg h.ge.not_gt))
  -- the image
  have hr : insert (D.sides.ctr 0) (range G) = {D.sides.ctr 0, D.sides.ctr 1} ∪ D.sides.sys.outer '' range Γ ∪ ⋃ e, D.sph e '' {z | z ≠ 0} := by
    ext x
    constructor
    · rintro (rfl | ⟨ξ, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · by_cases a : ξ = 0
        · rw [a, G0]; exact Or.inl (Or.inl (Or.inr rfl))
        rcases lt_trichotomy ‖ξ‖ 1 with b | b | b
        · exact Or.inr (mem_iUnion.2 ⟨1, _, (G2 ξ a b).2, (G2 ξ a b).1.symm⟩)
        · exact Or.inl (Or.inr ⟨_, mem_range_self _, (G3 ξ b).symm⟩)
        · exact Or.inr (mem_iUnion.2 ⟨0, _, (G1 ξ b).2, (G1 ξ b).1.symm⟩)
    · rintro (((rfl | rfl) | ⟨_, ⟨θ, rfl⟩, rfl⟩) | hx)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, G0⟩
      · refine Or.inr ⟨θ, ?_⟩
        rw [G3 _ (Circle.norm_coe θ)]
        congr 2
        simpa using cdir_eq one_pos θ
      · obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hx
        have hz : z ≠ 0 := hz
        have hz' := norm_pos_iff.2 hz
        fin_cases e
        · refine Or.inr ⟨((1 + ‖z‖ : ℝ) : ℂ) * cdir z, ?_⟩
          have a : ‖((1 + ‖z‖ : ℝ) : ℂ) * cdir z‖ = 1 + ‖z‖ := norm_real_mul (by linarith) _
          rw [(G1 _ (by rw [a]; linarith)).1, par1, a, cdir_eq (by linarith), add_sub_cancel_left, cdir_mul hz]; rfl
        · have hp : 0 < (1 + ‖z‖)⁻¹ := by positivity
          refine Or.inr ⟨(((1 + ‖z‖)⁻¹ : ℝ) : ℂ) * (r * (cdir z)⁻¹ : Circle), ?_⟩
          have a : ‖(((1 + ‖z‖)⁻¹ : ℝ) : ℂ) * (r * (cdir z)⁻¹ : Circle)‖ = (1 + ‖z‖)⁻¹ := norm_real_mul hp.le _
          have b : (1 + ‖z‖)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          rw [(G2 _ (norm_pos_iff.1 (by rw [a]; exact hp)) (by rw [a]; exact b)).1, par2, a, cdir_eq hp, inv_inv, add_sub_cancel_left, mul_inv_rev, inv_inv, mul_comm (cdir z), mul_inv_cancel_left, cdir_mul hz]; rfl
  -- continuity
  have c1 : ContinuousOn (par2 r) {ξ | ξ ≠ 0} := fun ξ (hξ : ξ ≠ 0) => ContinuousAt.continuousWithinAt <| by
    have a : ContinuousAt (fun ξ : ℂ => ((‖ξ‖⁻¹ - 1 : ℝ) : ℂ)) ξ := Complex.continuous_ofReal.continuousAt.comp ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hξ)).sub continuousAt_const)
    exact a.mul (continuous_subtype_val.continuousAt.comp (continuousAt_const.mul (continuousAt_cdir hξ).inv))
  have hG : Continuous G := continuous_iff_continuousAt.2 fun ξ => by
    by_cases a : ξ = 0
    · subst a
      rw [ContinuousAt, G0, ← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨?_, by rw [tendsto_pure_left]; intro s hs; rw [G0]; exact mem_of_mem_nhds hs⟩
      have b : Tendsto (par2 r) (𝓝[≠] 0) (comap norm atTop) := by
        refine tendsto_comap_iff.2 ?_
        have b1 : Tendsto (fun ξ : ℂ => ‖ξ‖⁻¹ - 1) (𝓝[≠] 0) atTop := tendsto_atTop_add_const_right _ _ (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero))
        refine b1.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with ξ h h'
        exact (norm_real_mul (inv_sub_pos h (mem_ball_zero_iff.1 h')).le _).symm
      refine ((D.tendsto_sph 1).comp b).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with ξ h h' using (G2 ξ h (mem_ball_zero_iff.1 h')).1.symm
    have cd := continuousAt_cdir a
    rcases lt_trichotomy ‖ξ‖ 1 with b | b | b
    · refine (ContinuousAt.comp (g := D.sph 1) (D.continuousAt_sph (G2 ξ a b).2) (c1.continuousAt (isOpen_ne.mem_nhds a))).congr ?_
      filter_upwards [isOpen_ne.mem_nhds a, (continuous_norm.tendsto ξ).eventually_lt_const b] with w h h' using (G2 w h h').1.symm
    · have ho : ContinuousAt D.sides.sys.outer (Γ (cdir ξ)) := continuousAt_outer (hΓm _)
      have hn : Tendsto (fun w : ℂ => ‖w‖) (𝓝 ξ) (𝓝 1) := by have := continuous_norm.tendsto ξ; rwa [b] at this
      have e1 : 𝓝 ξ = 𝓝[{w | 1 < ‖w‖}] ξ ⊔ (𝓝[{w | ‖w‖ < 1}] ξ ⊔ 𝓝[{w | ‖w‖ = 1}] ξ) := by
        rw [← nhdsWithin_union, ← nhdsWithin_union, ← nhdsWithin_univ]
        congr 1
        ext w
        simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
        rcases lt_trichotomy ‖w‖ 1 with h | h | h <;> tauto
      rw [ContinuousAt, G3 ξ b, e1, tendsto_sup, tendsto_sup]
      refine ⟨?_, ?_, ?_⟩
      · have t1 : Tendsto (fun w : ℂ => ((‖w‖ - 1 : ℝ), cdir w)) (𝓝[{w | 1 < ‖w‖}] ξ) (𝓝[>] 0 ×ˢ 𝓝 (cdir ξ)) := by
          refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) (cd.tendsto.mono_left nhdsWithin_le_nhds)
          · have := (hn.sub_const 1).mono_left (nhdsWithin_le_nhds (s := {w | 1 < ‖w‖})); rwa [sub_self] at this
          · filter_upwards [self_mem_nhdsWithin] with w hw using sub_pos.2 hw
        refine (ho.tendsto.comp ((h0 (cdir ξ)).comp t1)).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hn.eventually_lt_const (show (1 : ℝ) < 2 by norm_num))] with w (h : 1 < ‖w‖) h'
        rw [(G1 w h).1, D.sph_outer (by rw [par1, norm_real_mul (by linarith)]; linarith)]; rfl
      · have t1 : Tendsto (fun w : ℂ => ((‖w‖⁻¹ - 1 : ℝ), r * (cdir w)⁻¹)) (𝓝[{w | ‖w‖ < 1}] ξ) (𝓝[>] 0 ×ˢ 𝓝 (r * (cdir ξ)⁻¹)) := by
          refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) ((tendsto_const_nhds.mul cd.tendsto.inv).mono_left nhdsWithin_le_nhds)
          · have := ((hn.inv₀ one_ne_zero).sub_const 1).mono_left (nhdsWithin_le_nhds (s := {w | ‖w‖ < 1})); rwa [inv_one, sub_self] at this
          · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds a)] with w hw hw' using inv_sub_pos hw' hw
        have t2 := (h1 (r * (cdir ξ)⁻¹)).comp t1
        have t3 : r * (r * (cdir ξ)⁻¹)⁻¹ = cdir ξ := by rw [mul_inv_rev, inv_inv, mul_comm (cdir ξ), mul_inv_cancel_left]
        beta_reduce at t2
        rw [t3] at t2
        refine (ho.tendsto.comp t2).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds a), nhdsWithin_le_nhds ((hn.inv₀ one_ne_zero).eventually_lt_const (show (1 : ℝ)⁻¹ < 2 by norm_num))] with w (h : ‖w‖ < 1) h' h''
        rw [(G2 w h' h).1, D.sph_outer (by rw [par2, norm_real_mul (inv_sub_pos h' h).le]; linarith)]; rfl
      · refine ((ho.tendsto.comp (hΓc.continuousAt.tendsto.comp cd.tendsto)).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w (h : ‖w‖ = 1) using (G3 w h).symm
    · have c0 : ContinuousAt par1 ξ := (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.sub continuousAt_const)).mul (continuous_subtype_val.continuousAt.comp cd)
      refine (ContinuousAt.comp (g := D.sph 0) (D.continuousAt_sph (G1 ξ b).2) c0).congr ?_
      filter_upwards [(continuous_norm.tendsto ξ).eventually_const_lt b] with w h using (G1 w h).1.symm
  -- injectivity
  have hq : ∀ ξ, G ξ ≠ D.sides.ctr 0 := fun ξ => by
    by_cases a : ξ = 0
    · rw [a, G0]; exact fun h => absurd (D.sides.ctr_inj h) (by decide)
    rcases lt_trichotomy ‖ξ‖ 1 with b | b | b
    · rw [(G2 ξ a b).1]; exact D.sph_ne_ctr (G2 ξ a b).2
    · rw [G3 ξ b]; exact outer_ne_center (hΓm _)
    · rw [(G1 ξ b).1]; exact D.sph_ne_ctr (G1 ξ b).2
  have hq1 : ∀ ξ, ξ ≠ 0 → G ξ ≠ D.sides.ctr 1 := fun ξ a => by
    rcases lt_trichotomy ‖ξ‖ 1 with b | b | b
    · rw [(G2 ξ a b).1]; exact D.sph_ne_ctr (G2 ξ a b).2
    · rw [G3 ξ b]; exact outer_ne_center (hΓm _)
    · rw [(G1 ξ b).1]; exact D.sph_ne_ctr (G1 ξ b).2
  have hi : Injective G := fun ξ ξ' h => by
    by_cases a : ξ = 0 <;> by_cases a' : ξ' = 0
    · rw [a, a']
    · rw [a, G0] at h; exact absurd h.symm (hq1 ξ' a')
    · rw [a', G0] at h; exact absurd h (hq1 ξ a)
    rcases lt_trichotomy ‖ξ‖ 1 with b | b | b <;> rcases lt_trichotomy ‖ξ'‖ 1 with b' | b' | b'
    · rw [(G2 ξ a b).1, (G2 ξ' a' b').1] at h
      exact par2_inj a b a' b' (D.sph_inj (G2 ξ a b).2 (G2 ξ' a' b').2 h).2
    · rw [(G2 ξ a b).1, G3 ξ' b'] at h; exact absurd h.symm (hΓs _ _ _ (G2 ξ a b).2)
    · rw [(G2 ξ a b).1, (G1 ξ' b').1] at h
      exact absurd (D.sph_inj (G2 ξ a b).2 (G1 ξ' b').2 h).1 (by decide)
    · rw [(G2 ξ' a' b').1, G3 ξ b] at h; exact absurd h (hΓs _ _ _ (G2 ξ' a' b').2)
    · rw [G3 ξ b, G3 ξ' b'] at h
      have h3 := hΓi (outer_inj (hΓm _) (hΓm _) h)
      rw [← cdir_mul a, ← cdir_mul a', h3, b, b']
    · rw [(G1 ξ' b').1, G3 ξ b] at h; exact absurd h (hΓs _ _ _ (G1 ξ' b').2)
    · rw [(G1 ξ b).1, (G2 ξ' a' b').1] at h
      exact absurd (D.sph_inj (G1 ξ b).2 (G2 ξ' a' b').2 h).1 (by decide)
    · rw [(G1 ξ b).1, G3 ξ' b'] at h; exact absurd h.symm (hΓs _ _ _ (G1 ξ b).2)
    · rw [(G1 ξ b).1, (G1 ξ' b').1] at h
      exact par1_inj b b' (D.sph_inj (G1 ξ b).2 (G1 ξ' b').2 h).2
  -- the limit
  have hl : Tendsto G (comap norm atTop) (𝓝 (D.sides.ctr 0)) := by
    have b : Tendsto par1 (comap norm atTop) (comap norm atTop) := by
      refine tendsto_comap_iff.2 ((tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_comap).congr' ?_)
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (1 : ℝ))] with ξ h
      have h : 1 < ‖ξ‖ := h
      exact (norm_real_mul (by linarith) _).symm
    refine ((D.tendsto_sph 0).comp b).congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (1 : ℝ))] with ξ h using (G1 ξ h).1.symm
  -- openness
  have hU : IsOpen (insert (D.sides.ctr 0) (range G)) := by
    rw [hr]
    have hop' := CutSides.isOpen_outer_image (𝔑 := D.sides.sys) hop (by
      rintro p (⟨θ, rfl⟩ | hp)
      · exact hΓm θ
      · obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hp
        exact D.mem_core hz.1 (by linarith [hz.2]))
    have hsub : D.sides.sys.outer '' (range Γ ∪ ⋃ e, f e '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1}) ⊆ {D.sides.ctr 0, D.sides.ctr 1} ∪ D.sides.sys.outer '' range Γ ∪ ⋃ e, D.sph e '' {z | z ≠ 0} := by
      rintro _ ⟨p, hp | hp, rfl⟩
      · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
      · obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hp
        exact Or.inr (mem_iUnion.2 ⟨e, z, norm_pos_iff.1 hz.1, D.sph_outer (by linarith [hz.2])⟩)
    have hct : ∀ e, D.sides.ctr e ∈ ({D.sides.ctr 0, D.sides.ctr 1} : Set D.sides.sys.cut.S) := fun e => by fin_cases e; exacts [Or.inl rfl, Or.inr rfl]
    have hctn : ∀ e, {D.sides.ctr 0, D.sides.ctr 1} ∪ D.sides.sys.outer '' range Γ ∪ ⋃ e, D.sph e '' {z | z ≠ 0} ∈ 𝓝 (D.sides.ctr e) := fun e =>
      mem_of_superset (D.ctr_nhds e) (insert_subset (Or.inl (Or.inl (hct e))) (subset_union_of_subset_right (subset_iUnion (fun e => D.sph e '' {z | z ≠ 0}) e) _))
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ((hx | hx) | hx)
    · rcases hx with rfl | rfl
      exacts [hctn 0, hctn 1]
    · exact mem_of_superset (hop'.mem_nhds (image_mono subset_union_left hx)) hsub
    · obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hx
      by_cases a : ‖z‖ < 1
      · rw [D.sph_outer (by linarith)]
        exact mem_of_superset (hop'.mem_nhds ⟨_, Or.inr (mem_iUnion.2 ⟨e, z, ⟨norm_pos_iff.2 hz, a⟩, rfl⟩), rfl⟩) hsub
      · exact mem_of_superset (D.sph_nhds (not_lt.1 a)) (subset_union_of_subset_right (subset_iUnion (fun e => D.sph e '' {z | z ≠ 0}) e) _)
  obtain ⟨k1, k2⟩ := simplyConnected_of_plane hG hi hq hl hU
  exact ⟨k1.trans hr, k2⟩

end Curve

section Node

variable {f : Fin 1 → ℂ → Z.S} {g : Fin 1 → ℂ ≃ₜ ℂ} (D : RawSides Z f g η) {y : Z.S}

/-- **One side, the point and the disc are a sphere.** -/
theorem node_sphere (h0 : Tendsto (f 0) (𝓝[≠] 0) (𝓝 y)) (hne : ∀ z, 0 < ‖z‖ → ‖z‖ < 16 → f 0 z ≠ y) (hop : IsOpen (insert y (f 0 '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1}))) :
    connectedComponent (D.sides.ctr 0) = insert (D.sides.ctr 0) (insert (D.sides.sys.outer y) (D.sph 0 '' {z | z ≠ 0})) ∧ SimplyConnectedSpace (connectedComponent (D.sides.ctr 0)) := by
  classical
  have hη := D.sides.le
  have hy : y ∈ D.sides.sys.core := D.sides.mem_core_of_notMem fun e ζ a1 a2 h => by
    obtain rfl := Subsingleton.elim e 0
    have b1 := D.lt_g (e := 0) (z := (g 0).symm ζ)
    have b2 := D.g_lt (e := 0) (z := (g 0).symm ζ)
    rw [(g 0).apply_symm_apply] at b1 b2
    exact hne _ (by linarith) (by linarith) h
  have hys : ∀ z, z ≠ 0 → D.sph 0 z ≠ D.sides.sys.outer y := fun z hz h => by
    obtain ⟨b1, b2⟩ := D.of_outer_eq_sph hy hz h.symm
    exact hne z (norm_pos_iff.2 hz) (by linarith) b2.symm
  let G : ℂ → D.sides.sys.cut.S := update (D.sph 0) 0 (D.sides.sys.outer y)
  have G0 : G 0 = D.sides.sys.outer y := update_self _ _ _
  have G1 : ∀ ξ, ξ ≠ 0 → G ξ = D.sph 0 ξ := fun ξ h => update_of_ne h _ _
  have hr : range G = insert (D.sides.sys.outer y) (D.sph 0 '' {z | z ≠ 0}) := by
    ext x
    constructor
    · rintro ⟨ξ, rfl⟩
      by_cases a : ξ = 0
      · rw [a]; exact Or.inl G0
      · exact Or.inr ⟨ξ, a, (G1 ξ a).symm⟩
    · rintro (rfl | ⟨ξ, a, rfl⟩)
      exacts [⟨0, G0⟩, ⟨ξ, G1 ξ a⟩]
  have hG : Continuous G := continuous_iff_continuousAt.2 fun ξ => by
    by_cases a : ξ = 0
    · subst a
      refine continuousAt_update_same.2 (((continuousAt_outer hy).tendsto.comp h0).congr' ?_)
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with ξ h'
      exact (D.sph_outer (by linarith [mem_ball_zero_iff.1 h'])).symm
    · refine (D.continuousAt_sph (e := 0) a).congr ?_
      filter_upwards [isOpen_ne.mem_nhds a] with w h using (G1 w h).symm
  have hi : Injective G := fun ξ ξ' h => by
    by_cases a : ξ = 0 <;> by_cases a' : ξ' = 0
    · rw [a, a']
    · rw [a, G0, G1 ξ' a'] at h; exact absurd h.symm (hys ξ' a')
    · rw [a', G0, G1 ξ a] at h; exact absurd h (hys ξ a)
    · rw [G1 ξ a, G1 ξ' a'] at h; exact (D.sph_inj a a' h).2
  have hq : ∀ ξ, G ξ ≠ D.sides.ctr 0 := fun ξ => by
    by_cases a : ξ = 0
    · rw [a, G0]; exact outer_ne_center hy
    · rw [G1 ξ a]; exact D.sph_ne_ctr a
  have hl : Tendsto G (comap norm atTop) (𝓝 (D.sides.ctr 0)) := by
    refine (D.tendsto_sph 0).congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (1 : ℝ))] with ξ h
    have h : 1 < ‖ξ‖ := h
    exact (G1 ξ (norm_pos_iff.1 (by linarith))).symm
  have hU : IsOpen (insert (D.sides.ctr 0) (range G)) := by
    rw [hr]
    have hop' := CutSides.isOpen_outer_image (𝔑 := D.sides.sys) hop (by
      rintro p (rfl | ⟨z, hz, rfl⟩)
      · exact hy
      · exact D.mem_core hz.1 (by linarith [hz.2]))
    have hsub : D.sides.sys.outer '' (insert y (f 0 '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1})) ⊆ insert (D.sides.ctr 0) (insert (D.sides.sys.outer y) (D.sph 0 '' {z | z ≠ 0})) := by
      rintro _ ⟨p, rfl | ⟨z, hz, rfl⟩, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨z, norm_pos_iff.1 hz.1, D.sph_outer (by linarith [hz.2])⟩)
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x (rfl | rfl | ⟨z, hz, rfl⟩)
    · exact mem_of_superset (D.ctr_nhds 0) (insert_subset_insert (subset_insert _ _))
    · exact mem_of_superset (hop'.mem_nhds ⟨y, Or.inl rfl, rfl⟩) hsub
    · by_cases a : ‖z‖ < 1
      · rw [D.sph_outer (by linarith)]
        exact mem_of_superset (hop'.mem_nhds ⟨_, Or.inr ⟨z, ⟨norm_pos_iff.2 hz, a⟩, rfl⟩, rfl⟩) hsub
      · exact mem_of_superset (D.sph_nhds (not_lt.1 a)) ((subset_insert _ _).trans (subset_insert _ _))
  obtain ⟨k1, k2⟩ := simplyConnected_of_plane hG hi hq hl hU
  exact ⟨k1.trans (by rw [hr]), k2⟩

end Node

end RawSides

end SFT
