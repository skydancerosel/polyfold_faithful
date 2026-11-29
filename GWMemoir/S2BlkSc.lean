import GWMemoir.S2BlkSup
import GWMemoir.S2BlkProj
import GWMemoir.NcAnyLocProps
import GWMemoir.AtlasIndSphere

/-!
# The section at `u = id` on `S²` as an sc-smooth map: Propositions 4.25 and 4.23 (2)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), Propositions
4.23 (2) (p. 118) and 4.25 (p. 121), on `sphere3`, `Q = S²` with the radial local addition and an
almost complex structure `J`, at the centre `u = id`, for an atlas whose discs lie in the charts
of `S²`:

  `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`

from `H^{3,δ₀}_c(S², u*TS²)` (`sectionSc`) to the fibre of `W` over `u` (`fibreSc`).

## The map

The block map `s2BlkL` (`GWMemoir.S2BlkMap`) is defined on all blocks and has `C^∞` level maps;
for small sections it is the tuple of representatives of `f_u(η)` (`GWMemoir.S2BlkRep`).  Off the
small sections the cut-off coefficients need not give an anti-linear form, so the map is
composed with a projection `Φ` of the fibre blocks onto the fibre which is the identity on the
fibre (`GWMemoir.exists_fibreProj`):

  `s2F x = Φ (s2BlkL x)`.

On the ball `‖x‖ < s2Rad J A` every section has `‖c̃_i‖ ≤ ε₀/2` on the discs
(`GWMemoir.s2_small_of_norm_lt`), so `s2BlkL x` lies in the fibre, `Φ` fixes it, and `s2F x` is
the representative of the memoir's `f_u(η)`.

## Main results

* **`s2F_rep_ball`**, **`s2F_exists_rep_ball`**: on the ball, `s2F` represents `f_u`;
* **`isScSmooth_s2F`**, **`isScSmooth_s2F_ball`**: `s2F` is sc-smooth;
* **`prop_4_25_s2F_ball`**: Proposition 4.25 on the ball (`A = 0`, `H` the section space);
* **`prop_4_23_2_s2F_ball`**: bullet (2) of Proposition 4.23 on the ball;
* `s2F_zero`: for the standard structure `jStd`, `s2F 0 = 0` (`u = id` is holomorphic);
* **`s2_section_memoir`**: the statement in memoir form, for an atlas and glue data that exist.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable (J : AlmostComplexStructure E2 S2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The spaces and the projection -/

/-- `H^{3,δ₀}_c(S², u*TS²)` at `u = id`. -/
abbrev s2SecSc : ScBanach := sectionSc A δ h0 hmono (ncM_sectionsDense δ h0 hmono A hA)

/-- The fibre of `W` over `u = id`. -/
abbrev s2FibSc : ScBanach := fibreSc J A δ h0 hmono (ncM_formsDense δ h0 hmono J A hA)

lemma s2Sec_coe_toBase (m : ℕ) (x : (s2SecSc hA δ h0 hmono) m) :
    ((s2SecSc hA δ h0 hmono).toBase m x).1 = (blocks A δ h0 hmono).toBase m x.1 :=
  ScBanach.ofSubspace_toBase_coe _ m x

lemma s2Fib_coe_toBase (m : ℕ) (x : (s2FibSc J hA δ h0 hmono) m) :
    ((s2FibSc J hA δ h0 hmono).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  ScBanach.ofSubspace_toBase_coe _ m x

variable (A) in
/-- Without nodes every element of the section space represents a continuous section. -/
lemma s2_sectionSpace_eq : sectionSpace A δ h0 hmono = sectionsSub A δ h0 hmono :=
  sectionSpace_eq_of_nodes_empty contMDiff_ncMU.continuous rfl A δ h0 hmono

lemma s2_exists_rep (x : (s2SecSc hA δ h0 hmono) 0) :
    ∃ η : Section E2 sphere3, IsContSection ncMU η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub A δ h0 hmono := by
    rw [← s2_sectionSpace_eq A δ h0 hmono]; exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

/-- The projection of the fibre blocks onto the fibre (`GWMemoir.exists_fibreProj`). -/
def s2Phi (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (exists_fibreProj rfl sphere3_chartsOnto contMDiff_ncMU J A hA δ h0 hmono).choose n

lemma toBase_s2Phi (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (s2Phi J hA δ h0 hmono n v) =
      s2Phi J hA δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n v) :=
  (exists_fibreProj rfl sphere3_chartsOnto contMDiff_ncMU J A hA δ h0 hmono).choose_spec.1 n v

lemma s2Phi_mem (w : (fibreBlocks A δ h0 hmono) 0) :
    s2Phi J hA δ h0 hmono 0 w ∈ fibreSpace J A δ h0 hmono :=
  (exists_fibreProj rfl sphere3_chartsOnto contMDiff_ncMU J A hA δ h0 hmono).choose_spec.2.1 w

lemma s2Phi_fix {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace J A δ h0 hmono) :
    s2Phi J hA δ h0 hmono 0 v = v :=
  (exists_fibreProj rfl sphere3_chartsOnto contMDiff_ncMU J A hA δ h0 hmono).choose_spec.2.2 v hv

/-! ## 2. The map -/

/-- Level `n` of the map on the blocks: `Φ ∘ s2BlkL`. -/
def s2FL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  s2Phi J hA δ h0 hmono n (s2BlkL J hA G δ h0 hmono n v)

lemma toBase_s2FL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (s2FL J hA G δ h0 hmono n v) =
      s2FL J hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [s2FL, toBase_s2Phi, toBase_s2BlkL]; rfl

lemma s2FL_mem_level (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    s2FL J hA G δ h0 hmono n v ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_s2FL]
  exact s2Phi_mem J hA δ h0 hmono _

/-- `f_u` on level `n`. -/
def s2Fn (n : ℕ) (x : (s2SecSc hA δ h0 hmono) n) : (s2FibSc J hA δ h0 hmono) n :=
  ⟨s2FL J hA G δ h0 hmono n x.1, s2FL_mem_level J hA G δ h0 hmono n x.1⟩

/-- **The section `f_u` at `u = id`**, from `H^{3,δ₀}_c(S², u*TS²)` to the fibre over `u`. -/
def s2F : (s2SecSc hA δ h0 hmono) 0 → (s2FibSc J hA δ h0 hmono) 0 :=
  s2Fn J hA G δ h0 hmono 0

lemma toBase_s2Fn (n : ℕ) (x : (s2SecSc hA δ h0 hmono) n) :
    (s2FibSc J hA δ h0 hmono).toBase n (s2Fn J hA G δ h0 hmono n x) =
      s2F J hA G δ h0 hmono ((s2SecSc hA δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [s2Fib_coe_toBase]
  change (fibreBlocks A δ h0 hmono).toBase n (s2FL J hA G δ h0 hmono n x.1) =
    s2FL J hA G δ h0 hmono 0 ((s2SecSc hA δ h0 hmono).toBase n x).1
  rw [toBase_s2FL, s2Sec_coe_toBase]

lemma levelMap_eq_s2F (n : ℕ) (x : (s2SecSc hA δ h0 hmono) n) :
    levelMap (s2F J hA G δ h0 hmono) n x = s2Fn J hA G δ h0 hmono n x :=
  levelMap_eq_of_toBase_eq (toBase_s2Fn J hA G δ h0 hmono n x)

/-- **`f_u` maps level `m` to level `m`**: sections of class `(3+m, δ_m)` to forms of class
`(2+m, δ_m)`. -/
theorem mapsTo_level_s2F (m : ℕ) (x : (s2SecSc hA δ h0 hmono) m) :
    s2F J hA G δ h0 hmono ((s2SecSc hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc J hA δ h0 hmono).toBase m) :=
  ⟨s2Fn J hA G δ h0 hmono m x, toBase_s2Fn J hA G δ h0 hmono m x⟩

theorem contDiff_s2Fn (n : ℕ) : ContDiff ℝ ∞ (s2Fn J hA G δ h0 hmono n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace J A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n).subtypeₗᵢ ?_
  exact ((s2Phi J hA δ h0 hmono n).contDiff.comp (contDiff_s2BlkL J hA G δ h0 hmono n)).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem contDiff_levelMap_s2F (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (s2F J hA G δ h0 hmono) m) := by
  rw [funext (levelMap_eq_s2F J hA G δ h0 hmono m)]
  exact contDiff_s2Fn J hA G δ h0 hmono m

/-- **`s2F` is sc-smooth** on the whole section space. -/
theorem isScSmooth_s2F : IsScSmooth univ (s2F J hA G δ h0 hmono) :=
  ncMap_isScSmooth_of (mapsTo_level_s2F J hA G δ h0 hmono) (contDiff_levelMap_s2F J hA G δ h0 hmono)

/-- Proposition 4.25 for `s2F` on the whole section space. -/
theorem prop_4_25_s2F : Prop_4_25 univ (s2F J hA G δ h0 hmono) ⊥ ⊤ := by
  have h := ncMap_prop_4_25_shift (s2SecSc hA δ h0 hmono).smooth.zero_mem
    (mapsTo_level_s2F J hA G δ h0 hmono) (contDiff_levelMap_s2F J hA G δ h0 hmono)
  have e : ncMap_shift (s2F J hA G δ h0 hmono) 0 = s2F J hA G δ h0 hmono :=
    funext fun x => by simp only [ncMap_shift, add_zero]
  rwa [e] at h

/-! ## 3. On the ball `s2F` is the memoir's section -/

/-- On the ball, `s2F x` is the block map itself. -/
theorem s2F_eq_ball {x : (s2SecSc hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad J A)) :
    (s2F J hA G δ h0 hmono x).1 = s2BlkL J hA G δ h0 hmono 0 x.1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono x
  rw [mem_ball, dist_zero_right] at hx
  have hsm := s2_small_of_norm_lt J hc hr hx
  exact s2Phi_fix J hA δ h0 hmono
    (formsSub_le J A δ h0 hmono (s2BlkL_mem_formsSub (hA := hA) (G := G) hc hr hsm))

/-- **On the ball `s2F` represents the memoir's section**: if `‖x‖ < s2Rad J A` and `x`
represents a continuous section `η`, then `s2F x` is the representative of
`f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`. -/
theorem s2F_rep_ball {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {x : (s2SecSc hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad J A)) (hr : IsRep η x.1) :
    IsFormRep (s2Fu J ncMU η) (s2F J hA G δ h0 hmono x).1 := by
  rw [s2F_eq_ball J hA G δ h0 hmono hx]
  have hx' := hx
  rw [mem_ball, dist_zero_right] at hx'
  have hsm := s2_small_of_norm_lt J hc hr hx'
  exact isFormRep_s2BlkL hc hr fun i p hp => hsm i p (closedDisc_sub_KP hp)

/-- **Every point of the ball represents a section, and `s2F` represents `f_u` of it.** -/
theorem s2F_exists_rep_ball {x : (s2SecSc hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad J A)) :
    ∃ η : Section E2 sphere3, IsContSection ncMU η ∧ IsRep η x.1 ∧
      IsFormRep (s2Fu J ncMU η) (s2F J hA G δ h0 hmono x).1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono x
  exact ⟨η, hc, hr, s2F_rep_ball J hA G δ h0 hmono hc hx hr⟩

/-- **`f_u` is sc-smooth on the ball.** -/
theorem isScSmooth_s2F_ball : IsScSmooth (ball 0 (s2Rad J A)) (s2F J hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_s2F J hA G δ h0 hmono) (contDiff_levelMap_s2F J hA G δ h0 hmono)
    isOpen_ball

/-- **Memoir Proposition 4.25, p. 121, on the ball** (`A = 0`, `H` the section space). -/
theorem prop_4_25_s2F_ball : Prop_4_25 (ball 0 (s2Rad J A)) (s2F J hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_s2F J hA G δ h0 hmono) (contDiff_levelMap_s2F J hA G δ h0 hmono)
    isOpen_ball (prop_4_25_s2F J hA G δ h0 hmono)

/-- **Bullet (2) of Proposition 4.23, p. 118, on the ball**: `η ↦ f_u(a + η)` is `C¹` on every
level (indeed `C^∞`). -/
theorem prop_4_23_2_s2F_ball : ∀ m : ℕ, ∃ r > 0, ∀ a : (s2SecSc hA δ h0 hmono) m,
    (s2SecSc hA δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((s2SecSc hA δ h0 hmono) 0)) →
    ‖(s2SecSc hA δ h0 hmono).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (s2SecSc hA δ h0 hmono).levelSub ⊤ m =>
      levelMap (s2F J hA G δ h0 hmono) m (a + η))
      {η | a + (η : (s2SecSc hA δ h0 hmono) m) ∈
        (s2SecSc hA δ h0 hmono).lvlSet (ball 0 (s2Rad J A)) m} :=
  ncLoc_prop_4_23_2 (contDiff_levelMap_s2F J hA G δ h0 hmono)

/-- **`u = id` is a zero for the standard structure**: `s2F 0 = 0` for `J = jStd`. -/
theorem s2F_zero : s2F jStd hA G δ h0 hmono 0 = 0 := by
  have h0b : (0 : (s2SecSc hA δ h0 hmono) 0) ∈ ball 0 (s2Rad jStd A) :=
    mem_ball_self (s2Rad_pos jStd A)
  have h := s2F_rep_ball jStd hA G δ h0 hmono (η := 0) isContSection_zero h0b isRep_zero
  rw [s2Fu_id_zero] at h
  apply Subtype.ext
  exact h.unique (isFormRep_zero (A := A))

/-! ## 4. The statement in memoir form -/

/-- **The section at `u = id` on `S²`, memoir (4.2) with Propositions 4.25 and 4.23 (2)**: for
every almost complex structure `J` of `S²` there are an atlas at `u = id` with discs in the charts
and glue data such that, for every weight sequence, on a ball of `H^{3,δ₀}_c(S², u*TS²)`:
every point represents a continuous section `η` and the map takes it to the representative of
`f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))` in the fibre over `u`; the map is sc-smooth and satisfies
Proposition 4.25 and bullet (2) of Proposition 4.23 there. -/
theorem s2_section_memoir (J : AlmostComplexStructure E2 S2) :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (_ : GlueData A),
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (s2SecSc hA δ h0 hmono) 0 → (s2FibSc J hA δ h0 hmono) 0,
          (∀ x ∈ ball (0 : (s2SecSc hA δ h0 hmono) 0) r, ∃ η : Section E2 sphere3,
            IsContSection ncMU η ∧ IsRep η x.1 ∧ IsFormRep (s2Fu J ncMU η) (F x).1) ∧
          IsScSmooth (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ ∧
          ∀ m : ℕ, ∃ r' > 0, ∀ a : (s2SecSc hA δ h0 hmono) m,
            (s2SecSc hA δ h0 hmono).toBase m a ∈
              (⊥ : Submodule ℝ ((s2SecSc hA δ h0 hmono) 0)) →
            ‖(s2SecSc hA δ h0 hmono).toBase m a‖ < r' →
            ContDiffOn ℝ 1 (fun η : (s2SecSc hA δ h0 hmono).levelSub ⊤ m =>
              levelMap F m (a + η))
              {η | a + (η : (s2SecSc hA δ h0 hmono) m) ∈
                (s2SecSc hA δ h0 hmono).lvlSet (ball 0 r) m} := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, hA, G, s2Rad J A, s2Rad_pos J A, fun δ h0 hmono =>
    ⟨s2F J hA G δ h0 hmono, fun x hx => s2F_exists_rep_ball J hA G δ h0 hmono hx,
      isScSmooth_s2F_ball J hA G δ h0 hmono, prop_4_25_s2F_ball J hA G δ h0 hmono,
      prop_4_23_2_s2F_ball J hA G δ h0 hmono⟩⟩

end GWMemoir
