import GWMemoir.GwIsoMixLW

/-!
# Glued maps at the self-node as maps on `S¹ × S¹`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47) and §3.1 (the scale `H^{3+m,δ_m}_c`, p. 66), at the self-node of
`sphereNode`, for the constant map into `Q = E`.

For `0 < |a| < a₁` the torus `S_a` is `ℂ / (iℤ + τ(a)ℤ)`, as a space `S¹ × S¹`
(`gwIsoT_e`).  Read in these coordinates the glued maps of all the tori `S_a` are maps on one
space `T = S¹ × S¹`, and one Sobolev class serves for all of them.

* `g1ya_mk : ℝ² → T` the covering; `g1ya_Hk E k`: the maps `T → E` whose lift to `ℝ²` is locally
  `H^k` at every point, a subspace; `g1ya_Hk_continuous`: they are continuous for every `k`.
* **`g1ya_Hk_iff`**: for every `0 < |a| < 1/2`, `f ∈ H^k` exactly when `f`, read on `S_a`, is
  locally `H^k` at every point of the surface.
* **`G1yaLoc`**, **`g1ya_Hk_comp`**: maps `T → T` with smooth local lifts that have
  differentiable left inverses; composition with such a map preserves `H^k`.
* `g1ya_G`: the linear map `v ↦ ⊕_a η_v`, `H^{3,δ₀}_c → (T → E)`; on the core fibre
  `K_a = {v | π_a v = v}` it is injective (**`g1ya_G_inj`**), its image is `H³`
  (**`g1ya_G_mem`**, **`g1ya_G_exists`**), it is pointwise continuous
  (**`g1ya_G_continuous`**), and `v ∈ K_a` lies on level `m` exactly when
  `⊕_a η_v ∈ H^{3+m}` (**`g1ya_G_lvl_iff`**).
* **`g1ya_equiv`**: the linear isomorphism `K_a ≃ H³(S¹ × S¹, E)`.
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

/-! ## 1. The class `H^k` on `S¹ × S¹` -/

section Class

/-- **The space `S¹ × S¹`** on which the maps of all the tori are read. -/
abbrev G1yaT : Type := UnitAddCircle × UnitAddCircle

/-- The covering `ℝ² → S¹ × S¹`. -/
def g1ya_mk (p : ℝ × ℝ) : G1yaT := ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))

lemma g1ya_mk_surjective : Surjective g1ya_mk := fun x => by
  obtain ⟨x, y⟩ := x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(u, v), rfl⟩

lemma g1ya_mk_continuous : Continuous g1ya_mk :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_snd)

lemma g1ya_mk_isOpenMap : IsOpenMap g1ya_mk :=
  (QuotientAddGroup.isOpenMap_coe).prodMap QuotientAddGroup.isOpenMap_coe

lemma g1ya_mk_add (p q : ℝ × ℝ) : g1ya_mk (p + q) = g1ya_mk p + g1ya_mk q :=
  Prod.ext (AddCircle.coe_add _ _ _) (AddCircle.coe_add _ _ _)

/-- **The coordinates of `S_a` on `S¹ × S¹`**: `Φ_a : S_a ≃ ℂ / (iℤ + τ(a)ℤ) = S¹ × S¹`. -/
def g1ya_e {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : gwIsoT_Sa a ≃ G1yaT := gwIsoT_e ha0 ha

/-- The point of `ℂ` with real coordinates `p` in the basis `L + iϑ`, `i`. -/
def g1ya_uvi (P : GwIsoTP) (p : ℝ × ℝ) : ℂ := ⟨p.1 * P.L, p.2 + P.ϑ * p.1⟩

lemma g1ya_uv_uvi (P : GwIsoTP) (p : ℝ × ℝ) : gwIsoT_uv P (g1ya_uvi P p) = p :=
  (gwIsoT_uvEquiv P).right_inv p

lemma g1ya_uvi_uv (P : GwIsoTP) (ζ : ℂ) : g1ya_uvi P (gwIsoT_uv P ζ) = ζ :=
  (gwIsoT_uvEquiv P).left_inv ζ

lemma g1ya_contDiff_uv (P : GwIsoTP) : ContDiff ℝ ∞ (gwIsoT_uv P) := by
  have h1 : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun ζ : ℂ => ζ.im := Complex.imCLM.contDiff
  exact (h1.div_const _).prodMk (h2.sub (contDiff_const.mul (h1.div_const _)))

lemma g1ya_contDiff_uvi (P : GwIsoTP) : ContDiff ℝ ∞ (g1ya_uvi P) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 * P.L, p.2 + P.ϑ * p.1) := by fun_prop
  exact Complex.equivRealProdCLM.symm.contDiff.comp h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ}

variable (E k) in
/-- **`H^k(S¹ × S¹, E)`**: the maps whose lift to `ℝ²` is locally `H^k` at every point. -/
def g1ya_Hk : Submodule ℝ (G1yaT → E) where
  carrier := {f | ∀ p, SobInvAt saGL k (fun q => f (g1ya_mk q)) p}
  zero_mem' p := sobInvAt_const saGL (0 : E) p
  add_mem' h h' p := (h p).add (h' p)
  smul_mem' c _ h p := (h p).smul (h := fun _ => c) (Eventually.of_forall fun _ => contDiffAt_const)

lemma g1ya_mem_Hk {f : G1yaT → E} :
    f ∈ g1ya_Hk E k ↔ ∀ p, SobInvAt saGL k (fun q => f (g1ya_mk q)) p := Iff.rfl

/-- The maps in the class are continuous. -/
theorem g1ya_Hk_continuous {f : G1yaT → E} (hf : f ∈ g1ya_Hk E k) : Continuous f :=
  (g1ya_mk_isOpenMap.isQuotientMap g1ya_mk_continuous g1ya_mk_surjective).continuous_iff.2
    (continuous_iff_continuousAt.2 fun p => (hf p).1)

/-- The class read on `ℂ` in the real coordinates of `P`. -/
theorem g1ya_Hk_iff_pi (P : GwIsoTP) (f : G1yaT → E) :
    f ∈ g1ya_Hk E k ↔ ∀ ζ, SobInvAt sobInv_Lℂ k (fun ζ => f (g1ya_mk (gwIsoT_uv P ζ))) ζ := by
  constructor
  · intro h ζ
    exact (h (gwIsoT_uv P ζ)).comp (L₁ := sobInv_Lℂ) (ψ := gwIsoT_uv P) (φ := g1ya_uvi P) rfl
      (Eventually.of_forall fun ξ => ⟨(g1ya_contDiff_uv P).contDiffAt, g1ya_uvi_uv P ξ,
        (g1ya_contDiff_uvi P).differentiable (by simp) _⟩)
  · intro h p
    have := (h (g1ya_uvi P p)).comp (L₁ := saGL) (ψ := g1ya_uvi P) (φ := gwIsoT_uv P) rfl
      (Eventually.of_forall fun ξ => ⟨(g1ya_contDiff_uvi P).contDiffAt, g1ya_uv_uvi P ξ,
        (g1ya_contDiff_uv P).differentiable (by simp) _⟩)
    refine this.congr (Eventually.of_forall fun q => ?_)
    change f (g1ya_mk (gwIsoT_uv P (g1ya_uvi P q))) = f (g1ya_mk q)
    rw [g1ya_uv_uvi]

/-- **The class on `S¹ × S¹` is the class on the surface `S_a`**, for every `0 < |a| < 1/2`. -/
theorem g1ya_Hk_iff {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (f : G1yaT → E) :
    f ∈ g1ya_Hk E k ↔ ∀ x : (gwIsoT_surf ha0 ha).S,
      SobInvHloc k (fun y : (gwIsoT_surf ha0 ha).S => f (g1ya_e ha0 ha y)) x := by
  have e : ∀ ζ, f (g1ya_e ha0 ha ((g1ya_e ha0 ha).symm (g1ya_mk (gwIsoT_uv (gwIsoT_P a) ζ)))) =
      f (g1ya_mk (gwIsoT_uv (gwIsoT_P a) ζ)) := fun ζ =>
    congrArg f ((g1ya_e ha0 ha).apply_symm_apply _)
  rw [g1ya_Hk_iff_pi (gwIsoT_P a)]
  constructor
  · intro h
    exact gwIsoMixL_sobInvHloc_of_lift ha0 ha fun ζ =>
      (h ζ).congr (Eventually.of_forall fun ξ => (e ξ).symm)
  · intro h ζ
    exact (gwIsoMixL_sobInvAt_W h ζ).congr (Eventually.of_forall e)

end Class

/-! ## 2. Maps `S¹ × S¹ → S¹ × S¹` with smooth local lifts -/

section Loc

/-- **`Φ : S¹ × S¹ → S¹ × S¹` is a smooth local diffeomorphism**, read on the lifts: near every
`p ∈ ℝ²` there is a smooth `ψ` over `Φ` with a left inverse `φ`, differentiable at the values. -/
def G1yaLoc (Φ : G1yaT → G1yaT) : Prop :=
  ∀ p : ℝ × ℝ, ∃ ψ φ : ℝ × ℝ → ℝ × ℝ, ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ ∞ ψ q ∧ φ (ψ q) = q ∧ DifferentiableAt ℝ φ (ψ q) ∧
      Φ (g1ya_mk q) = g1ya_mk (ψ q)

/-- A map covered by a smooth map of `ℝ²` with a smooth left inverse. -/
lemma g1ya_loc_of_lift {Φ : G1yaT → G1yaT} {ψ φ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hφ : ContDiff ℝ ∞ φ) (h : ∀ q, φ (ψ q) = q) (hΦ : ∀ q, Φ (g1ya_mk q) = g1ya_mk (ψ q)) :
    G1yaLoc Φ := fun _ => ⟨ψ, φ, Eventually.of_forall fun q =>
  ⟨hψ.contDiffAt, h q, hφ.differentiable (by simp) _, hΦ q⟩⟩

lemma g1ya_loc_id : G1yaLoc id :=
  g1ya_loc_of_lift (ψ := id) (φ := id) contDiff_id contDiff_id (fun _ => rfl) fun _ => rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ}

/-- **Composition with a smooth local diffeomorphism preserves `H^k`.** -/
theorem g1ya_Hk_comp {Φ : G1yaT → G1yaT} (hΦ : G1yaLoc Φ) {f : G1yaT → E}
    (hf : f ∈ g1ya_Hk E k) : f ∘ Φ ∈ g1ya_Hk E k := fun p => by
  obtain ⟨ψ, φ, h⟩ := hΦ p
  have := (hf (ψ p)).comp (L₁ := saGL) (ψ := ψ) (φ := φ) rfl
    (h.mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩)
  exact this.congr (h.mono fun q hq => (congrArg f hq.2.2.2).symm)

end Loc

/-! ## 3. The glued maps on `S¹ × S¹` -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
  (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "PI" => gwIsoLS_proj S j hβ hF hD a

variable (β) in
/-- **`v ↦ ⊕_a η_v` as a map on `S¹ × S¹`**, linear in `v ∈ H^{3,δ₀}_c`. -/
def g1ya_G (hlt : ‖a‖ < 1 / 2) : SE 0 →ₗ[ℝ] (G1yaT → E) where
  toFun v t := gwIsoG_u β a (gwIsoU_eta hD v) ((g1ya_e ha0 hlt).symm t)
  map_add' x y := funext fun _ =>
    congrFun ((congrArg (gwIsoG_u β a) (gwIsoIC_eta_add hD x y)).trans
      (gwIsoIC_u_add (gwIsoU_eta hD x) (gwIsoU_eta hD y))) _
  map_smul' c x := funext fun _ =>
    congrFun ((congrArg (gwIsoG_u β a) (gwIsoIC_eta_smul hD c x)).trans
      (gwIsoIC_u_smul c (gwIsoU_eta hD x))) _

local notation "GG" => g1ya_G hD β ha0 (ha)

lemma g1ya_G_apply (hlt : ‖a‖ < 1 / 2) (v : SE 0) (t : G1yaT) :
    g1ya_G hD β ha0 hlt v t = gwIsoG_u β a (gwIsoU_eta hD v) ((g1ya_e ha0 hlt).symm t) := rfl

/-- At the point of `S_a` with coordinate `Φ_a(x)` it is `(⊕_a η_v)(x)`. -/
lemma g1ya_G_e (hlt : ‖a‖ < 1 / 2) (v : SE 0) (x : gwIsoT_Sa a) :
    g1ya_G hD β ha0 hlt v (g1ya_e ha0 hlt x) = gwIsoG_u β a (gwIsoU_eta hD v) x :=
  congrArg (gwIsoG_u β a (gwIsoU_eta hD v)) ((g1ya_e ha0 hlt).symm_apply_apply x)

lemma g1ya_G_eq_iff (hlt : ‖a‖ < 1 / 2) (v : SE 0) (f : G1yaT → E) :
    g1ya_G hD β ha0 hlt v = f ↔
      ∀ x : gwIsoT_Sa a, gwIsoG_u β a (gwIsoU_eta hD v) x = f (g1ya_e ha0 hlt x) := by
  constructor
  · rintro rfl x
    exact (g1ya_G_e hD ha0 hlt v x).symm
  · intro h
    funext t
    refine (h _).trans (congrArg f ((g1ya_e ha0 hlt).apply_symm_apply t))

/-- **The glued maps depend continuously on `v`, pointwise.** -/
theorem g1ya_G_continuous (hlt : ‖a‖ < 1 / 2) (t : G1yaT) :
    Continuous fun v : SE 0 => g1ya_G hD β ha0 hlt v t :=
  gwIsoMix_continuous_glued hD β a _

include hS hβ in
/-- **On level `m` the glued maps are in `H^{3+m}`**, for every `v`. -/
theorem g1ya_G_mem_lvl {m : ℕ} {v : SE 0} (hv : gwIsoMixL_OnLvl hD m v) :
    GG v ∈ g1ya_Hk E (3 + m) := by
  refine (g1ya_Hk_iff ha0 (ha) _).2 fun x => ?_
  have h := gwIsoMixL_glued ha0 (ha) hβ (gwIsoMixL_eta_lvl hD hS hv) x
  have e : (fun y : (gwIsoT_surf ha0 (ha)).S => GG v (g1ya_e ha0 (ha) y)) =
      fun y : (gwIsoT_surf ha0 (ha)).S => gwIsoG_u β a (gwIsoU_eta hD v) y :=
    funext fun y => g1ya_G_e hD ha0 (ha) v y
  rw [e]
  exact h

/-- Every point lies on level `0`. -/
lemma g1ya_onLvl_zero (v : SE 0) : gwIsoMixL_OnLvl hD 0 v := ⟨v, rfl⟩

include hS hβ in
/-- **The glued maps are in `H³`.** -/
theorem g1ya_G_mem (v : SE 0) : GG v ∈ g1ya_Hk E 3 :=
  g1ya_G_mem_lvl hD hS hF hβ ha0 ha1 (g1ya_onLvl_zero hD v)

include hS hδ0 in
/-- **`v ↦ ⊕_a η_v` is injective on the core fibre `K_a`.** -/
theorem g1ya_G_inj {v w : SE 0} (hv : PI v = v) (hw : PI w = w) (h : GG v = GG w) : v = w := by
  refine gwIsoLI_eta_inj S hβ hD hS hF hδ0 ha0 (j := j) ⟨ha1, hv⟩ ⟨ha1, hw⟩ (funext fun x => ?_)
  rw [← g1ya_G_e hD ha0 (ha) v x, h, g1ya_G_e]

include hS hδ0 in
/-- **Every map in `H³(S¹ × S¹, E)` is `⊕_a η_v` for some `v` in the core fibre `K_a`.** -/
theorem g1ya_G_exists {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) :
    ∃ v : SE 0, PI v = v ∧ GG v = f := by
  obtain ⟨v, hv, he⟩ := gwIsoIC_exists S j hD hS hF hδ0 hβ ha0 ha1
    (fun x : (gwIsoT_surf ha0 (ha)).S => f (g1ya_e ha0 (ha) x))
    ((g1ya_Hk_iff ha0 (ha) f).1 hf)
  exact ⟨v, hv.2, (g1ya_G_eq_iff hD ha0 (ha) v f).2 he⟩

include hS hδ0 in
/-- **The levels**: `v ∈ K_a` lies on level `m` exactly when `⊕_a η_v ∈ H^{3+m}`. -/
theorem g1ya_G_lvl_iff (m : ℕ) {v : SE 0} (hv : PI v = v) :
    gwIsoMixL_OnLvl hD m v ↔ GG v ∈ g1ya_Hk E (3 + m) := by
  rw [gwIsoMixL_reg_iff S j hD hS hF hδ0 hβ ha0 ha1 m v hv, g1ya_Hk_iff ha0 (ha)]
  have e : (fun y : (gwIsoT_surf ha0 (ha)).S => GG v (g1ya_e ha0 (ha) y)) =
      fun y : (gwIsoT_surf ha0 (ha)).S => gwIsoG_u β a (gwIsoU_eta hD v) y :=
    funext fun y => g1ya_G_e hD ha0 (ha) v y
  rw [e]

/-- **The linear isomorphism `K_a ≃ H³(S¹ × S¹, E)`**, `v ↦ ⊕_a η_v`. -/
def g1ya_equiv : gwIsoIC_fib S j hD hF hβ (a := a) ≃ₗ[ℝ] g1ya_Hk E 3 :=
  LinearEquiv.ofBijective
    (((GG).comp (gwIsoIC_fib S j hD hF hβ (a := a)).subtype).codRestrict (g1ya_Hk E 3)
      fun v => g1ya_G_mem hD hS hF hβ ha0 ha1 v.1)
    ⟨fun v w h => Subtype.ext (g1ya_G_inj S j hD hS hF hδ0 hβ ha0 ha1
        ((gwIsoIC_mem_fib S j hD hF hβ _).1 v.2) ((gwIsoIC_mem_fib S j hD hF hβ _).1 w.2)
        (congrArg Subtype.val h)),
      fun f => by
        obtain ⟨v, hv, he⟩ := g1ya_G_exists S j hD hS hF hδ0 hβ ha0 ha1 f.2
        exact ⟨⟨v, (gwIsoIC_mem_fib S j hD hF hβ _).2 hv⟩, Subtype.ext he⟩⟩

lemma g1ya_equiv_apply (v : gwIsoIC_fib S j hD hF hβ (a := a)) :
    (g1ya_equiv S j hD hS hF hδ0 hβ ha0 ha1 v : G1yaT → E) = GG v.1 := rfl

end Glue

end GWMemoir
