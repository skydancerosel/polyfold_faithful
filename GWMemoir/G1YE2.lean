import GWMemoir.G1YE1
import GWMemoir.G1YD3

/-!
# The stable maps `(T_τ, 0, π_Λ ∘ f)` and their isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4 and 1.5
(pp. 3–5) and Proposition 3.12, for the smooth tori with one marked point `T_τ`, `Re τ > 0`, and
the maps into the flat torus `Q = E / Λ` which lift to `E`.

* **`g1ye_map`**: `(T_τ, 0, π_Λ ∘ f)`, `f ∈ H³(S¹ × S¹, E)`, as a stable map of class `(3, d)`, for
  every `d`; `g1ye_map_area`: its area vanishes.
* `g1ye_lift_eq`: two continuous lifts of one map on `S¹ × S¹` differ by an element of `Λ`;
  **`g1ye_map_eq_iff`**: `(τ, f)` and `(τ', f')` give the same stable map exactly when `τ = τ'` and
  `f' = f + λ`, `λ ∈ Λ`.
* **`g1ye_exists_lift`**: a stable map with domain `T_τ` and a continuous lift to `E` is
  `(T_τ, 0, π_Λ ∘ f)` for some `f ∈ H³`; `g1ye_exists_iso`: the same up to isomorphism for a
  domain isomorphic to `T_τ`; **`g1ye_exists_iso_of_nullhomotopic`**: the same for the
  null-homotopic stable maps, and `g1ye_map_nullhomotopic`: all `π_Λ ∘ f` are such.
* **`g1ye_isoA`**, **`g1ye_iso_classify`**, `g1ye_iso_iff`: the isomorphisms
  `(T_τ, 0, π_Λ ∘ f) → (T_τ', 0, π_Λ ∘ f')` are the matrices `A ∈ SL₂(ℤ)` with `A τ = τ'` and
  `f' ∘ A = f + λ` for some `λ ∈ Λ`.
* `g1ye_G_hloc`, **`g1ye_K_existsUnique`**: `⊕_c η_w` is locally `H³` on every `T_τ`, and every
  `f ∈ H³(S¹ × S¹, E)` is `⊕_c η_w` for a unique `w ∈ K_c`; so `w` is determined by the stable map
  up to the constants in `Λ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

section Maps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ)

/-! ## 1. The stable maps -/

lemma g1ye_area (τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) (x : (g1yb_surf τ).S) :
    (g1yb_surf τ).area (torusOmega L J₀ hsq hskew)
      (fun y : (g1yb_surf τ).S => torusPi L (f (y : G1yaT))) x = 0 := by
  have hc : Continuous fun y : (g1yb_surf τ).S => f (y : G1yaT) := g1ya_Hk_continuous hf
  exact torus_area_eq_zero L hsq hskew (g1yb_surf τ) (f := fun y => f (y : G1yaT))
    (fun y => gwIsoG_contMDiffAt hc ((g1ye_Hk_iff τ f).1 hf y)) x

/-- **The stable map `(T_τ, 0, π_Λ ∘ f)`** of class `(3, d)`. -/
def g1ye_map (τ : G1ybSh) (f : G1yaT → E) (hf : f ∈ g1ya_Hk E 3) :
    StableMap (torusOmega L J₀ hsq hskew) 1 3 d where
  dom := g1yb_surf τ
  u := fun y => torusPi L (f (y : G1yaT))
  continuous := (torus_continuous_pi L).comp (g1ya_Hk_continuous hf)
  nodal p hp := absurd hp (notMem_empty p)
  regular x _ := g1yd_isHlocNear L (g1yb_surf τ) ((g1ye_Hk_iff τ f).1 hf x)
  matching _ _ h := absurd h (notMem_empty _)
  area_nonneg x := (g1ye_area L hsq hskew τ hf x).ge
  stable x h := absurd h (g1yb_surf_not_unstable τ x)

/-- **The area of `(T_τ, 0, π_Λ ∘ f)` vanishes.** -/
theorem g1ye_map_area (τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) (x) :
    (g1ye_map L hsq hskew d τ f hf).dom.area (torusOmega L J₀ hsq hskew)
      (g1ye_map L hsq hskew d τ f hf).u x = 0 := g1ye_area L hsq hskew τ hf x

/-! ## 2. Lifts -/

/-- **Two continuous lifts of one map differ by an element of `Λ`.** -/
theorem g1ye_lift_eq {f f' : G1yaT → E} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ x, torusPi L (f' x) = torusPi L (f x)) : ∃ l ∈ L.Λ, ∀ x, f' x = f x + l := by
  have hm : ∀ x, f' x - f x ∈ L.Λ := fun x => by
    rw [← torus_pi_eq_zero_iff, map_sub, h, sub_self]
  have hc := torus_const_of_lattice L (X := G1yaT) (f := fun x => f' x - f x) (hf'.sub hf)
    (fun x y => sub_mem (hm x) (hm y))
  refine ⟨_, hm 0, fun x => ?_⟩
  rw [← hc x 0]
  abel

lemma g1ye_pi_add {l : E} (hl : l ∈ L.Λ) (v : E) : torusPi L (v + l) = torusPi L v := by
  rw [map_add, (torus_pi_eq_zero_iff L l).2 hl, add_zero]

/-- The constants are of class `H^k`. -/
lemma g1ye_const_mem (k : ℕ) (l : E) : (fun _ => l) ∈ g1ya_Hk E k :=
  fun p => sobInvAt_const saGL l p

/-- A real number all of whose multiples are integers vanishes. -/
lemma g1ye_zero_of_int {c : ℝ} (h : ∀ t : ℝ, ((t * c : ℝ) : UnitAddCircle) = 0) : c = 0 := by
  by_contra hc
  have h1 := h (1 / (2 * c))
  rw [show 1 / (2 * c) * c = 1 / 2 by field_simp] at h1
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

/-- The surfaces `T_τ` determine `τ`: from `T_τ = T_τ'` follows `τ = τ'`. -/
lemma g1ye_surf_injective : Injective g1yb_surf := by
  intro τ τ' h
  have hc : (g1yb_surf τ).cs = (g1yb_surf τ').cs := eq_of_heq (congr_arg_heq NodalSurface.cs h)
  have hchart : g1yb_chart τ (0 : G1ybTor τ) = g1yb_chart τ' (0 : G1ybTor τ') :=
    congrArg (fun c : ChartedSpace E2 G1yaT => c.chartAt (0 : G1yaT)) hc
  have hpi : ∀ ζ : ℂ, (g1yb_pi τ ζ : G1yaT) = g1yb_pi τ' ζ := fun ζ => by
    have h1 := congrArg (fun φ : OpenPartialHomeomorph G1yaT E2 => φ.symm (gwIsoT_E ζ)) hchart
    change (g1yb_pi τ (gwIsoT_E.symm (gwIsoT_E ζ)) : G1yaT) =
      g1yb_pi τ' (gwIsoT_E.symm (gwIsoT_E ζ)) at h1
    rwa [gwIsoT_E.symm_apply_apply] at h1
  have h1 : ∀ ζ : ℂ, (((g1yb_uv τ ζ).1 - (g1yb_uv τ' ζ).1 : ℝ) : UnitAddCircle) = 0 := fun ζ => by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrArg Prod.fst (hpi ζ)
  have h2 : ∀ ζ : ℂ, (((g1yb_uv τ ζ).2 - (g1yb_uv τ' ζ).2 : ℝ) : UnitAddCircle) = 0 := fun ζ => by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrArg Prod.snd (hpi ζ)
  have hr := g1yb_re_ne τ
  have hr' := g1yb_re_ne τ'
  have e1 : 1 / τ.1.re - 1 / τ'.1.re = 0 := g1ye_zero_of_int fun t => by
    have := h1 (t : ℂ)
    simp only [g1yb_uv, Complex.ofReal_re] at this
    rwa [show t * (1 / τ.1.re - 1 / τ'.1.re) = t / τ.1.re - t / τ'.1.re by ring]
  have e2 : τ.1.re = τ'.1.re := by
    rw [sub_eq_zero] at e1
    exact inv_injective (by rw [← one_div, ← one_div, e1])
  have e3 : τ'.1.im / τ'.1.re - τ.1.im / τ.1.re = 0 := g1ye_zero_of_int fun t => by
    have := h2 (t : ℂ)
    simp only [g1yb_uv, Complex.ofReal_re, Complex.ofReal_im] at this
    rw [← this]
    congr 1
    ring
  refine G1ybSh.ext (Complex.ext e2 ?_)
  rw [e2, sub_eq_zero, div_left_inj' hr'] at e3
  exact e3.symm

variable {L hsq hskew d}

/-- **`(τ, f)` and `(τ', f')` give the same stable map exactly when `τ = τ'` and
`f' = f + λ`, `λ ∈ Λ`.** -/
theorem g1ye_map_eq_iff {τ τ' : G1ybSh} {f f' : G1yaT → E} (hf : f ∈ g1ya_Hk E 3)
    (hf' : f' ∈ g1ya_Hk E 3) :
    g1ye_map L hsq hskew d τ f hf = g1ye_map L hsq hskew d τ' f' hf' ↔
      τ = τ' ∧ ∃ l ∈ L.Λ, ∀ x, f' x = f x + l := by
  constructor
  · intro h
    obtain rfl : τ = τ' := g1ye_surf_injective (congrArg StableMap.dom h)
    refine ⟨rfl, g1ye_lift_eq L (g1ya_Hk_continuous hf) (g1ya_Hk_continuous hf') fun x => ?_⟩
    have hu : (g1ye_map L hsq hskew d τ f hf).u = (g1ye_map L hsq hskew d τ f' hf').u :=
      eq_of_heq (congr_arg_heq StableMap.u h)
    exact (congrFun hu x).symm
  · rintro ⟨rfl, l, hl, h⟩
    have hu : (fun y : (g1yb_surf τ).S => torusPi L (f (y : G1yaT))) =
        fun y : (g1yb_surf τ).S => torusPi L (f' (y : G1yaT)) := funext fun y =>
      ((congrArg (torusPi L) (h y)).trans (g1ye_pi_add L hl _)).symm
    unfold g1ye_map
    congr 1

/-! ## 3. Every stable map on `T_τ` with a lift -/

/-- A continuous lift of a stable map without nodes is locally `H³`. -/
theorem g1ye_lift_hloc {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d} (hn : α.dom.nodes = ∅)
    {f : α.dom.S → E} (hf : Continuous f) (h : ∀ x, α.u x = torusPi L (f x)) (x : α.dom.S) :
    SobInvHloc 3 f x := by
  refine g1yd_sobInvHloc L α.dom hf ?_
  have hu : α.u = torusPi L ∘ f := funext h
  rw [← hu]
  exact α.regular x fun p hp => absurd (hn ▸ hp) (notMem_empty p)

/-- **A stable map with domain isomorphic to `T_τ` and a continuous lift `f` to `E` is isomorphic
to `(T_τ, 0, π_Λ ∘ f')`**, `f' = f ∘ φ⁻¹` for the given isomorphism `φ` of the domains. -/
theorem g1ye_exists_iso {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d} {τ : G1ybSh}
    (φ : α.dom.Iso (g1yb_surf τ)) {f : α.dom.S → E} (hf : Continuous f)
    (h : ∀ x, α.u x = torusPi L (f x)) :
    ∃ (f' : G1yaT → E) (hf' : f' ∈ g1ya_Hk E 3) (g : StableMap.Iso α
      (g1ye_map L hsq hskew d τ f' hf')), g.φ = φ ∧ ∀ x, f' (φ.φ x) = f x := by
  have hn : α.dom.nodes = ∅ := by
    have := φ.nodes
    exact image_eq_empty.1 this
  have hf' : (fun y : G1yaT => f (φ.φ.symm (show (g1yb_surf τ).S from y))) ∈ g1ya_Hk E 3 :=
    (g1ye_Hk_iff τ _).2 fun x => g1ye_hloc_diffeo φ.φ.symm (g1ye_lift_hloc hn hf h _)
  have e : ∀ x, f (φ.φ.symm (φ.φ x)) = f x := fun x => congrArg f (φ.φ.symm_apply_apply x)
  exact ⟨_, hf', ⟨φ, fun x => (congrArg (torusPi L) (e x)).trans (h x).symm⟩, rfl, e⟩

/-- **A stable map with domain `T_τ` and a continuous lift `f` to `E` is `(T_τ, 0, π_Λ ∘ f)`**,
and `f` is of class `H³`. -/
theorem g1ye_exists_lift {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d} {τ : G1ybSh}
    (hα : α.dom = g1yb_surf τ) {f : α.dom.S → E} (hf : Continuous f)
    (h : ∀ x, α.u x = torusPi L (f x)) :
    ∃ (f' : G1yaT → E) (hf' : f' ∈ g1ya_Hk E 3), HEq f f' ∧
      α = g1ye_map L hsq hskew d τ f' hf' := by
  obtain ⟨dom, u, hc, h1, h2, h3, h4, h5⟩ := α
  change dom = _ at hα
  subst hα
  have hf' : f ∈ g1ya_Hk E 3 := (g1ye_Hk_iff τ _).2 fun x =>
    g1ye_lift_hloc (α := ⟨g1yb_surf τ, u, hc, h1, h2, h3, h4, h5⟩) rfl hf h x
  have hu : u = fun y => torusPi L (f y) := funext h
  refine ⟨f, hf', HEq.rfl, ?_⟩
  unfold g1ye_map
  congr 1

/-- **The null-homotopic stable maps on the tori**: a stable map of class `(3, d)` whose domain is
isomorphic to `T_τ` and whose map is null-homotopic is isomorphic to `(T_τ, 0, π_Λ ∘ f')` for some
`f' ∈ H³(S¹ × S¹, E)`. -/
theorem g1ye_exists_iso_of_nullhomotopic {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d}
    {τ : G1ybSh} (φ : α.dom.Iso (g1yb_surf τ))
    (h : (⟨α.u, α.continuous⟩ : C(α.dom.S, TorusQ L)).Nullhomotopic) :
    ∃ (f' : G1yaT → E) (hf' : f' ∈ g1ya_Hk E 3),
      Nonempty (StableMap.Iso α (g1ye_map L hsq hskew d τ f' hf')) := by
  have hn : α.dom.nodes = ∅ := image_eq_empty.1 φ.nodes
  obtain ⟨f, hf, hu, -⟩ := (g1ydNull_iff_nullhomotopic hn α.continuous).2 h
  obtain ⟨f', hf', g, -, -⟩ := g1ye_exists_iso φ hf fun x => (congrFun hu x).symm
  exact ⟨f', hf', ⟨g⟩⟩

/-- The maps `π_Λ ∘ f` are null-homotopic. -/
theorem g1ye_map_nullhomotopic (τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) :
    (⟨(g1ye_map L hsq hskew d τ f hf).u, (g1ye_map L hsq hskew d τ f hf).continuous⟩ :
      C((g1ye_map L hsq hskew d τ f hf).dom.S, TorusQ L)).Nullhomotopic :=
  (g1ydNull_iff_nullhomotopic (X := g1yb_surf τ) rfl _).1
    ⟨f, g1ya_Hk_continuous hf, rfl, fun _ _ h => absurd h (notMem_empty _)⟩

/-! ## 4. The isomorphisms -/

section Iso

variable {τ τ' : G1ybSh} {f f' : G1yaT → E} {hf : f ∈ g1ya_Hk E 3} {hf' : f' ∈ g1ya_Hk E 3}

variable (L hsq hskew d hf hf') in
/-- **`A ∈ SL₂(ℤ)` with `A τ = τ'` and `f' ∘ A = f` modulo `Λ` as an isomorphism
`(T_τ, 0, π_Λ ∘ f) → (T_τ', 0, π_Λ ∘ f')`.** -/
def g1ye_isoA (A : SL2) (hA : A • τ = τ')
    (h : ∀ x, torusPi L (f' (g1yb_sl A x)) = torusPi L (f x)) :
    StableMap.Iso (g1ye_map L hsq hskew d τ f hf) (g1ye_map L hsq hskew d τ' f' hf') :=
  ⟨g1yb_iso A hA, h⟩

/-- **Every isomorphism `(T_τ, 0, π_Λ ∘ f) → (T_τ', 0, π_Λ ∘ f')` is given by a unique
`A ∈ SL₂(ℤ)`**, with `A τ = τ'` and `f' ∘ A = f + λ`, `λ ∈ Λ`. -/
theorem g1ye_iso_classify
    (g : StableMap.Iso (g1ye_map L hsq hskew d τ f hf) (g1ye_map L hsq hskew d τ' f' hf')) :
    ∃ (A : SL2) (hA : A • τ = τ') (h : ∀ x, torusPi L (f' (g1yb_sl A x)) = torusPi L (f x)),
      g = g1ye_isoA L hsq hskew d hf hf' A hA h := by
  obtain ⟨φ, hφ⟩ := g
  change (g1yb_surf τ).Iso (g1yb_surf τ') at φ
  obtain ⟨A, hA, rfl⟩ := g1yb_classify φ
  exact ⟨A, hA, hφ, rfl⟩

theorem g1ye_isoA_injective {A B : SL2} {hA : A • τ = τ'} {hB : B • τ = τ'}
    {h : ∀ x, torusPi L (f' (g1yb_sl A x)) = torusPi L (f x)}
    {h' : ∀ x, torusPi L (f' (g1yb_sl B x)) = torusPi L (f x)}
    (e : g1ye_isoA L hsq hskew d hf hf' A hA h = g1ye_isoA L hsq hskew d hf hf' B hB h') :
    A = B :=
  g1yb_iso_injective hA hB (congrArg StableMap.Iso.φ e)

/-- `f' ∘ A = f` modulo `Λ` in terms of the lifts. -/
theorem g1ye_mod_iff (hf : f ∈ g1ya_Hk E 3) (hf' : f' ∈ g1ya_Hk E 3) (A : SL2) :
    (∀ x, torusPi L (f' (g1yb_sl A x)) = torusPi L (f x)) ↔
      ∃ l ∈ L.Λ, ∀ x, f' (g1yb_sl A x) = f x + l := by
  constructor
  · intro h
    have hc : Continuous fun x : G1yaT => f' (g1yb_sl A x) :=
      g1ya_Hk_continuous (g1ya_Hk_comp (g1ya_sl_loc A) hf')
    exact g1ye_lift_eq L (g1ya_Hk_continuous hf) hc h
  · rintro ⟨l, hl, h⟩ x
    rw [h, g1ye_pi_add L hl]

/-- **The existence of isomorphisms** `(T_τ, 0, π_Λ ∘ f) → (T_τ', 0, π_Λ ∘ f')`. -/
theorem g1ye_iso_iff (hf : f ∈ g1ya_Hk E 3) (hf' : f' ∈ g1ya_Hk E 3) :
    Nonempty (StableMap.Iso (g1ye_map L hsq hskew d τ f hf) (g1ye_map L hsq hskew d τ' f' hf')) ↔
      ∃ A : SL2, A • τ = τ' ∧ ∃ l ∈ L.Λ, ∀ x, f' (g1yb_sl A x) = f x + l := by
  constructor
  · rintro ⟨g⟩
    obtain ⟨A, hA, h, -⟩ := g1ye_iso_classify g
    exact ⟨A, hA, (g1ye_mod_iff hf hf' A).1 h⟩
  · rintro ⟨A, hA, h⟩
    exact ⟨g1ye_isoA L hsq hskew d hf hf' A hA ((g1ye_mod_iff hf hf' A).2 h)⟩

/-- **The isomorphisms between two such maps are finite in number.** -/
instance g1ye_finite_iso : Finite (StableMap.Iso (g1ye_map L hsq hskew d τ f hf)
    (g1ye_map L hsq hskew d τ' f' hf')) :=
  Finite.of_injective (β := (g1yb_surf τ).Iso (g1yb_surf τ')) (fun g => g.φ)
    fun _ _ h => StableMap.Iso.ext fun y =>
      congrArg (fun φ : (g1yb_surf τ).Iso (g1yb_surf τ') => φ.φ y) h

end Iso

end Maps

/-! ## 5. The maps `⊕_a η_w` -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E)
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "GG" => g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1)

include hS hβ in
/-- **`⊕_c η_w` is locally `H³` on every torus `T_τ`**, `Re τ > 0`. -/
theorem g1ye_G_hloc (τ : G1ybSh) (w : SE 0) (x : (g1yb_surf τ).S) :
    SobInvHloc 3 (fun y : (g1yb_surf τ).S => GG w (y : G1yaT)) x :=
  (g1ye_Hk_iff τ _).1 (g1ya_G_mem hD hS hF hβ hc0 hc1 w) x

include S hD hS hδ0 hβ in
/-- **Every `f ∈ H³(S¹ × S¹, E)` is `⊕_c η_w` for a unique `w ∈ K_c`.** -/
theorem g1ye_K_existsUnique {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) :
    ∃! w : SE 0, gwIsoLS_proj S j hβ hF hD c w = w ∧ GG w = f := by
  obtain ⟨w, hw, h⟩ := g1ya_G_exists S j hD hS hF hδ0 hβ hc0 hc1 hf
  exact ⟨w, ⟨hw, h⟩, fun w' h' =>
    g1ya_G_inj S j hD hS hF hδ0 hβ hc0 hc1 h'.1 hw (h'.2.trans h.symm)⟩

end Glued

end GWMemoir
