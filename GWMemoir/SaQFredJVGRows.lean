import GWMemoir.SaQFredJVGEnd

/-!
# Prop 4.12 for all rows at once: `Â` with values in `F^{(M)} ⊕ F^{(M)}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map
`Â : B_{1/2} ⊕ E^{(N)} ⊕ F^{(K)} → F^{(M)}` (p. 106) and Prop 4.12 (1) (p. 107), with its proof
(pp. 165–168).

The pair maps of `SaQFredJVFPair.lean` are maps for one row `k` of the matrix
`A(u) = (ã_{k i}(u))_{k, i}`: `(a, u, η) ↦ (Σ_i ã_{k i}(u_a) η⁺_i, Σ_i ã_{k i}(u_a) η⁻_i)`.  The
memoir's `Â` takes values in `F^{(M)}`, all rows at once (here `N = M = n = dim E` and
`K = 2n`, `η = (∂_t, ∂_s)`).  Here the rows are put together:

* `saQJVG_levelMap_pi`: the level maps of a map into `finPiSc` are taken row by row.
* `saQJVG_rowsL`, `saQJVG_rowsL1`, `saQJVG_rowsP`: `k ↦` the pair map for the row `k`, as one
  map into `(F ⊕ F)ⁿ` (resp. `(F¹ ⊕ F¹)ⁿ`); each is sc-smooth on the disk `{|a| < 1/2}`, with
  the level maps of the rows, and at `a = 0` built from the neck blocks
  (`saQJVG_rowsL_disk`, `saQJVG_rowsL1_disk`, `saQJVG_rowsP_disk`).
* **`saQJVG_prop412_one_rows`**: Prop 4.12 (1) for `Â` with values in `(F ⊕ F)ⁿ`, `i = 0, 1`,
  one `ρ` for all rows and all `|a| < 1/2`, with the max norm over rows and halves.
* **`saQJVG_rowsP_read_end`**: for every `|a| < 1/2`, a.e. on `{s ≤ 1}` the rows of `P_a(v)`
  are the coordinates of `(P(Ĝ⁺), P(Ĝ⁻))`; a nonzero section meets the hypotheses on every
  level (`saQJVG_rowsP_read_end_witness`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs)

noncomputable section

namespace GWMemoir

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-! ## 1. Level maps into a finite product -/

/-- The level maps of `x ↦ (f_i x)_i` are `x ↦ (levelMap f_i x)_i`. -/
theorem saQJVG_levelMap_pi {ι : Type} [Fintype ι] {X : ScBanach} {F : ι → ScBanach}
    {U : Set (X 0)} {f : ∀ i, X 0 → F i 0} (hf : ∀ i, IsScSmooth U (f i)) {m : ℕ} {x : X m}
    (hx : x ∈ X.lvlSet U m) :
    levelMap (F := finPiSc F) (fun y => (fun i => f i y : (finPiSc F) 0)) m x =
      ((fun i => levelMap (f i) m x) : (finPiSc F) m) := by
  apply levelMap_eq_of_toBase_eq
  exact (finPiScale_toBase (fun i => (F i).toScScale) m _).trans
    (funext fun i => (hf i 0).isSc0.toBase_levelMap hx)

/-! ## 2. The rows put together -/

section Rows

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "Bk" => blocks A δ h0 hmono
local notation "Z2" => Zs δ h0 hmono 2
local notation "n" => Module.finrank ℝ E

/-- The target `(F ⊕ F)ⁿ` of `Â` with all rows, `F = H^{2+m,δ_m}`. -/
abbrev saQJVG_RS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ScBanach :=
  finPiSc fun _ : Fin (Module.finrank ℝ E) => (Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)

/-- The target `(F¹ ⊕ F¹)ⁿ` of `Â` with all rows, for `i = 1`. -/
abbrev saQJVG_RS1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ScBanach :=
  finPiSc fun _ : Fin (Module.finrank ℝ E) =>
    (Zs δ h0 hmono 2).shift.prod (Zs δ h0 hmono 2).shift

/-- **`Â` with all rows, `i = 0`**: `(a, u, (η⁺, η⁻)) ↦ (L^x_a(u)_k η⁺, L^y_a(u)_k η⁻)_k`. -/
def saQJVG_rowsL (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) 0) :
    (saQJVG_RS δ h0 hmono E) 0 :=
  fun k => saQJVF_pairL J q δ h0 hmono k A x

/-- **`Â` with all rows, `i = 1`**, `η^± ∈ F¹`. -/
def saQJVG_rowsL1 (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) 0) :
    (saQJVG_RS1 δ h0 hmono E) 0 :=
  fun k => saQJVF_pairL1 J q δ h0 hmono k A x

/-- **The correction term with all rows**: `(a, u) ↦ (P^x_a(u)_k, P^y_a(u)_k)_k`. -/
def saQJVG_rowsP (x : ((ScBanach.const ℂ).prod Bk) 0) : (saQJVG_RS δ h0 hmono E) 0 :=
  fun k => saQJVF_pairP J q δ h0 hmono k A x

/-- **`Â` with all rows on the disk, `i = 0`**: sc-smooth on `{|a| < 1/2} ⊕ (blocks ⊕ (F ⊕ F))`,
with the level maps of the rows inside the disk, and the neck blocks at `a = 0`. -/
theorem saQJVG_rowsL_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_rowsL J q δ h0 hmono A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_rowsL J q δ h0 hmono A) m x =
        ((fun k => ((saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.1,
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.2) : ((Z2).prod Z2) m)) : (saQJVG_RS δ h0 hmono E) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), x.1 = 0 →
      levelMap (saQJVG_rowsL J q δ h0 hmono A) m x =
        ((fun k => ((saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1 x.2.2.1,
          saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2.2) : ((Z2).prod Z2) m)) : (saQJVG_RS δ h0 hmono E) m) := by
  have hU := saQJVC_isScDomain_disk (saQJVF_LB δ h0 hmono A)
  have hf := fun k => (saQJVF_pairL_disk J q δ h0 hmono k A).1
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_rowsL J q δ h0 hmono A) m x =
        ((fun k => levelMap (saQJVF_pairL J q δ h0 hmono k A) m x) :
          (saQJVG_RS δ h0 hmono E) m) := fun m x hx =>
    saQJVG_levelMap_pi (F := fun _ : Fin n => (Z2).prod Z2) hf (saQJVD_mem_lvlSet_disk hx)
  refine ⟨saQJVB_isScSmooth_pi hU hf, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [hlev m x hx]
    funext k
    exact (saQJVF_pairL_disk J q δ h0 hmono k A).2.1 m x hx
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [hlev m x hx']
    funext k
    exact (saQJVF_pairL_disk J q δ h0 hmono k A).2.2 m x hx

/-- **`Â` with all rows on the disk, `i = 1`**: sc-smooth on
`{|a| < 1/2} ⊕ (blocks ⊕ (F¹ ⊕ F¹))`, with the level maps of the rows inside the disk, and the
neck blocks at `a = 0`. -/
theorem saQJVG_rowsL1_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_rowsL1 J q δ h0 hmono A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_rowsL1 J q δ h0 hmono A) m x =
        ((fun k => ((saQJVE_L1 J q δ h0 hmono m k
            (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1 x.2.2.1,
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.2) : ((Z2).shift.prod (Z2).shift) m)) :
          (saQJVG_RS1 δ h0 hmono E) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), x.1 = 0 →
      levelMap (saQJVG_rowsL1 J q δ h0 hmono A) m x =
        ((fun k => ((saQJVE_L1 J q δ h0 hmono m k
            (fun l => neckWL δ h0 hmono m (glNodeX A, l)) x.2.1 x.2.2.1,
          saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2.2) : ((Z2).shift.prod (Z2).shift) m)) :
          (saQJVG_RS1 δ h0 hmono E) m) := by
  have hU := saQJVC_isScDomain_disk (saQJVF_LB1 δ h0 hmono A)
  have hf := fun k => (saQJVF_pairL1_disk J q δ h0 hmono k A).1
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_rowsL1 J q δ h0 hmono A) m x =
        ((fun k => levelMap (saQJVF_pairL1 J q δ h0 hmono k A) m x) :
          (saQJVG_RS1 δ h0 hmono E) m) := fun m x hx =>
    saQJVG_levelMap_pi (F := fun _ : Fin n => (Z2).shift.prod (Z2).shift) hf
      (saQJVD_mem_lvlSet_disk hx)
  refine ⟨saQJVB_isScSmooth_pi hU hf, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [hlev m x hx]
    funext k
    exact (saQJVF_pairL1_disk J q δ h0 hmono k A).2.1 m x hx
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [hlev m x hx']
    funext k
    exact (saQJVF_pairL1_disk J q δ h0 hmono k A).2.2 m x hx

/-- **The correction term with all rows on the disk**: sc-smooth on `{|a| < 1/2} ⊕ blocks`, with
the level maps of the rows inside the disk, and the neck blocks at `a = 0`. -/
theorem saQJVG_rowsP_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod Bk) 0 | ‖x.1‖ < 1 / 2}
      (saQJVG_rowsP J q δ h0 hmono A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod Bk) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_rowsP J q δ h0 hmono A) m x =
        ((fun k => ((saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2,
          saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2) :
          ((Z2).prod Z2) m)) : (saQJVG_RS δ h0 hmono E) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod Bk) m), x.1 = 0 →
      levelMap (saQJVG_rowsP J q δ h0 hmono A) m x =
        ((fun k => ((saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2,
          saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) x.2) :
          ((Z2).prod Z2) m)) : (saQJVG_RS δ h0 hmono E) m) := by
  have hU := saQJVC_isScDomain_disk Bk
  have hf := fun k => (saQJVF_pairP_disk J q δ h0 hmono k A).1
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod Bk) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVG_rowsP J q δ h0 hmono A) m x =
        ((fun k => levelMap (saQJVF_pairP J q δ h0 hmono k A) m x) :
          (saQJVG_RS δ h0 hmono E) m) := fun m x hx =>
    saQJVG_levelMap_pi (F := fun _ : Fin n => (Z2).prod Z2) hf (saQJVD_mem_lvlSet_disk hx)
  refine ⟨saQJVB_isScSmooth_pi hU hf, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [hlev m x hx]
    funext k
    exact (saQJVF_pairP_disk J q δ h0 hmono k A).2.1 m x hx
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [hlev m x hx']
    funext k
    exact (saQJVF_pairP_disk J q δ h0 hmono k A).2.2 m x hx

end Rows

/-! ## 3. Prop 4.12 (1) with all rows -/

section One

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ)

/-- **Prop 4.12 (1) for `Â` with all rows, `i = 0, 1`**: given a level `m`, a bound `ρ₀` and
`ε > 0`, there is `ρ > 0` such that for every section atlas, every `a` with `|a| < 1/2`
(`a = 0` included) and all level-`m` blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`, the
level maps of `saQJVG_rowsL` and `saQJVG_rowsL1` satisfy `‖Â(a, u, η) - Â(a, u₀, η)‖ ≤ ε ‖η‖`,
with the max norm over the rows and the two halves. -/
theorem saQJVG_prop412_one_rows (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m,
        ‖levelMap (saQJVG_rowsL J q δ h0 hmono A) m
              ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m) -
            levelMap (saQJVG_rowsL J q δ h0 hmono A) m
              ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m)‖ ≤
          ε * ‖g‖) ∧
      (∀ g : ((saQJVF_GS1 δ h0 hmono E).prod (saQJVF_GS1 δ h0 hmono E)) m,
        ‖levelMap (saQJVG_rowsL1 J q δ h0 hmono A) m
              ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m) -
            levelMap (saQJVG_rowsL1 J q δ h0 hmono A) m
              ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m)‖ ≤
          ε * ‖g‖) := by
  have hk : ∀ k : Fin (Module.finrank ℝ E), ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m,
        ‖levelMap (saQJVF_pairL J q δ h0 hmono k A) m
              ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m) -
            levelMap (saQJVF_pairL J q δ h0 hmono k A) m
              ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m)‖ ≤
          ε * ‖g‖) ∧
      (∀ g : ((saQJVF_GS1 δ h0 hmono E).prod (saQJVF_GS1 δ h0 hmono E)) m,
        ‖levelMap (saQJVF_pairL1 J q δ h0 hmono k A) m
              ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m) -
            levelMap (saQJVF_pairL1 J q δ h0 hmono k A) m
              ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m)‖ ≤
          ε * ‖g‖) := fun k => by
    obtain ⟨ρ, hρ, h⟩ := saQJVF_prop412_one_pair J q δ h0 hmono m k ρ₀ ε hε
    filter_upwards [Ioo_mem_nhdsGT hρ] with ρ' hρ' A a ha u₀ u hu₀ hu
    exact h A a ha u₀ u hu₀ (hu.trans hρ'.2)
  obtain ⟨ρ, hall, hρ⟩ := ((Filter.eventually_all.2 hk).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, fun A a ha u₀ u hu₀ hu => ⟨fun g => ?_, fun g => ?_⟩⟩
  · obtain ⟨-, hl, -⟩ := saQJVG_rowsL_disk J q δ h0 hmono A
    rw [hl m _ ha, hl m _ ha]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have e := ((saQJVF_pairL_disk J q δ h0 hmono k A).2.1 m
      ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m) ha)
    have e₀ := ((saQJVF_pairL_disk J q δ h0 hmono k A).2.1 m
      ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m) ha)
    have := (hall k A a ha u₀ u hu₀ hu).1 g
    rw [e, e₀] at this
    exact this
  · obtain ⟨-, hl, -⟩ := saQJVG_rowsL1_disk J q δ h0 hmono A
    rw [hl m _ ha, hl m _ ha]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have e := ((saQJVF_pairL1_disk J q δ h0 hmono k A).2.1 m
      ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m) ha)
    have e₀ := ((saQJVF_pairL1_disk J q δ h0 hmono k A).2.1 m
      ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m) ha)
    have := (hall k A a ha u₀ u hu₀ hu).2 g
    rw [e, e₀] at this
    exact this

/-- **The correction term with all rows near the end of the neck, for every `|a| < 1/2`**:
under the hypotheses of `saQJVE_P_read_zero`, for every `a` with `|a| < 1/2` (`a = 0`
included), a.e. on `{s ≤ 1}` the row `k` of the level-`m` map of `saQJVG_rowsP` at `(a, v)` is
the coordinate `k` of `(P(Ĝ⁺), P(Ĝ⁻))`, for every `k`. -/
theorem saQJVG_rowsP_read_end : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ a : ℂ, ‖a‖ < 1 / 2 →
      ∀ᵐ x ∂cyl, x.1 ≤ 1 → ∀ k : Fin (Module.finrank ℝ E),
        H.val (levelMap (saQJVG_rowsP J q δ h0 hmono A) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m) k).1 x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x) ∧
        H.val (levelMap (saQJVG_rowsP J q δ h0 hmono A) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m) k).2 x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x) := by
  intro A η v hA h1 hc hrep hm hX hY hv a ha
  have hU := saQJVC_isScDomain_disk (blocks A δ h0 hmono)
  have hf := fun k => (saQJVF_pairP_disk J q δ h0 hmono k A).1
  have e : levelMap (saQJVG_rowsP J q δ h0 hmono A) m
      ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m) =
      ((fun k => levelMap (saQJVF_pairP J q δ h0 hmono k A) m
        ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) :
        (saQJVG_RS δ h0 hmono E) m) :=
    saQJVG_levelMap_pi (F := fun _ : Fin (Module.finrank ℝ E) =>
      (Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) hf (saQJVD_mem_lvlSet_disk ha)
  rw [e]
  have hk := fun k => saQJVG_pairP_read_end J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv a ha
  filter_upwards [ae_all_iff.2 hk] with x hx hx1 k
  exact hx k hx1

end One

/-! ## 4. The hypotheses of the end reading are met -/

section Witness

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace NcJR2 Q] [IsManifold 𝓘(ℝ, NcJR2) ∞ Q]

/-- **Witness**: for every almost complex structure `J` on a manifold modelled on `ℝ²`, every
point `q` and level `m`, there are a section atlas, a nonzero section `η` and level-`m` blocks
`v` (those of `saQJVE_read_witness`) for which, for every `|a| < 1/2`, `a = 0` included, a.e.
on `{s ≤ 1}` all rows of `P_a(v)` read as in `saQJVG_rowsP_read_end`. -/
theorem saQJVG_rowsP_read_end_witness (J : AlmostComplexStructure NcJR2 Q) (q : Q) (m : ℕ) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) m) (η : Section NcJR2 twoSpheres), η ≠ 0 ∧
      ∀ a : ℂ, ‖a‖ < 1 / 2 →
      ∀ᵐ x ∂cyl, x.1 ≤ 1 → ∀ k : Fin (Module.finrank ℝ NcJR2),
        H.val (levelMap (saQJVG_rowsP J q nodeWeights saQX_wd saQX_wm A) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A nodeWeights saQX_wd saQX_wm)) m) k).1 x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x) ∧
        H.val (levelMap (saQJVG_rowsP J q nodeWeights saQX_wd saQX_wm A) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A nodeWeights saQX_wd saQX_wm)) m) k).2 x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x) := by
  obtain ⟨A, v, η, hA, h1, hc, hrep, hm, hX, hY, hη, hv⟩ := saQJVE_read_witness J q m
  exact ⟨A, v, η, hη, saQJVG_rowsP_read_end J q nodeWeights saQX_wd saQX_wm m hA h1 hc hrep hm
    hX hY hv⟩

end Witness

end GWMemoir
