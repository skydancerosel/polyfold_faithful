import GWMemoir.G1YE3
import GWMemoir.G1YC1

/-!
# The multiplier of an isomorphism at the marked point, and the transitions between slices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 71), for
surfaces with one marked point.

An isomorphism `φ : (S, j, m) → (S', j', m')` of noded Riemann surfaces has a complex linear
derivative `T_m S → T_{m'} S'`; both tangent spaces are `ℝ²` through the charts at the marked
points, and `κ = (1, 0)` is a common frame.  The number `λ(φ) ∈ ℂˣ` with `Tφ κ = λ(φ) κ` is the
multiplier.

* `g1ye_lam`, **`g1ye_lam_trans`**: `λ(ψ ∘ φ) = λ(ψ) λ(φ)`; `g1ye_lam_refl`, `g1ye_lam_ne`.
* **`g1ye_lam_tor`**: for the tori `T_τ` it is the number `c` with `φ(ζ) = c ζ`, `c(A, τ)` for the
  isomorphism of `A ∈ SL₂(ℤ)`; `g1ye_lam_isoSa`: for `S_a ≅ T_{τ(a)}` it is `1`.
* `g1ye_lamT`, `g1ye_lamT_comp`: the multiplier on the transitions between uniformizers for a full
  subcategory of stable maps.
* **`g1yeInv`**: the invariant `G1ycInv` of a family of uniformizers with values in `ℂˣ`, from two
  conditions on each member: `G1yeLamCont` (`q ↦ λ(Φ̂(g, q))` is continuous) and `G1yeLamSep`
  (isotropy with multiplier `1` is the identity).
* `G1yeLoc A B`: the local transition property, `G1ycLoc` for the invariant `g1yeInv`
  (`g1yeInv_loc`).
* **`G1yeFam.lamCont`**, **`G1yeFam.lamSep`**, **`G1yeFam.loc`**: the three conditions for the
  uniformizers over slices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. Complex coordinates of a plane with a complex structure -/

section Plane

/-- The frame `κ = (1, 0)`. -/
def g1ye_kap : E2 := gwIsoT_E 1

lemma g1ye_kap_ne : g1ye_kap ≠ 0 := by
  rw [g1ye_kap, Ne, map_eq_zero_iff _ gwIsoT_E.injective]
  exact one_ne_zero

variable {J J' : E2 →L[ℝ] E2} (hJ : J.comp J = -ContinuousLinearMap.id ℝ E2)
  (hJ' : J'.comp J' = -ContinuousLinearMap.id ℝ E2)

variable (J) in
/-- The vector `z κ = Re z κ + Im z J κ`. -/
def g1ye_vec : ℂ →ₗ[ℝ] E2 where
  toFun z := z.re • g1ye_kap + z.im • J g1ye_kap
  map_add' z w := by rw [Complex.add_re, Complex.add_im, add_smul, add_smul]; abel
  map_smul' r z := by
    rw [RingHom.id_apply, Complex.smul_re, Complex.smul_im, smul_add, smul_eq_mul, smul_eq_mul,
      mul_smul, mul_smul]

lemma g1ye_vec_apply (z : ℂ) : g1ye_vec J z = z.re • g1ye_kap + z.im • J g1ye_kap := rfl

lemma g1ye_vec_one : g1ye_vec J 1 = g1ye_kap := by
  rw [g1ye_vec_apply, Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero]

include hJ in
lemma g1ye_JJ (v : E2) : J (J v) = -v := congrArg (fun f : E2 →L[ℝ] E2 => f v) hJ

include hJ in
lemma g1ye_J_vec (z : ℂ) : J (g1ye_vec J z) = g1ye_vec J (Complex.I * z) := by
  rw [g1ye_vec_apply, g1ye_vec_apply, map_add, map_smul, map_smul, g1ye_JJ hJ]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add, neg_smul, smul_neg]
  abel

include hJ in
lemma g1ye_vec_injective : Injective (g1ye_vec J) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h1 : g1ye_vec J (Complex.I * z) = 0 := by rw [← g1ye_J_vec hJ, hz, map_zero]
  have h2 : (z.re ^ 2 + z.im ^ 2) • g1ye_kap = 0 := by
    have e1 := congrArg (fun v => z.re • v) hz
    have e2 := congrArg (fun v => z.im • v) h1
    simp only [g1ye_vec_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add, smul_zero, smul_add, smul_smul] at e1 e2
    have e3 := congrArg₂ (· - ·) e1 e2
    simp only [sub_zero] at e3
    rw [← e3]
    module
  have h3 : z.re ^ 2 + z.im ^ 2 = 0 := (smul_eq_zero.1 h2).resolve_right g1ye_kap_ne
  apply Complex.ext
  · change z.re = 0
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · change z.im = 0
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]

include hJ in
lemma g1ye_vec_surjective : Surjective (g1ye_vec J) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).1 (g1ye_vec_injective hJ)

/-- A linear map with `D J = J' D` is complex linear in the frames. -/
lemma g1ye_vec_map {D : E2 →L[ℝ] E2} (hD : D.comp J = J'.comp D) {w : ℂ}
    (hw : D g1ye_kap = g1ye_vec J' w) (hJ' : J'.comp J' = -ContinuousLinearMap.id ℝ E2) (z : ℂ) :
    D (g1ye_vec J z) = g1ye_vec J' (z * w) := by
  have h1 : D (J g1ye_kap) = g1ye_vec J' (Complex.I * w) := by
    rw [← g1ye_J_vec hJ', ← hw]
    exact congrArg (fun f : E2 →L[ℝ] E2 => f g1ye_kap) hD
  rw [g1ye_vec_apply, map_add, map_smul, map_smul, hw, h1, ← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext
  · simp
    ring
  · simp

/-- For the constant structure of the tori the vector `z κ` is `E(z)`. -/
lemma g1ye_vec_Jc (z : ℂ) : g1ye_vec gwIsoT_Jc z = gwIsoT_E z := by
  rw [g1ye_vec_apply, g1ye_kap, gwIsoT_Jc_apply, LinearIsometryEquiv.symm_apply_apply, mul_one,
    ← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

end Plane

/-! ## 2. The multiplier -/

section Lam

variable {X Y Z : NodalSurface 1}

/-- The derivative at the marked point, in the charts at the marked points. -/
def g1ye_D (φ : X.Iso Y) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.φ (X.marked 0)

lemma g1ye_D_holo (φ : X.Iso Y) : (g1ye_D φ).comp (X.j.J (X.marked 0)) =
    (Y.j.J (Y.marked 0)).comp (g1ye_D φ) := by
  rw [← φ.marked 0]
  exact φ.holo (X.marked 0)

lemma g1ye_D_trans (φ : X.Iso Y) (ψ : Y.Iso Z) : g1ye_D (φ.trans ψ) =
    (g1ye_D ψ).comp (g1ye_D φ) := by
  have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ.trans ψ).φ (X.marked 0) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.φ (φ.φ (X.marked 0))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.φ (X.marked 0)) :=
    mfderiv_comp (X.marked 0) (ψ.mdifferentiableAt _) (φ.mdifferentiableAt _)
  rw [φ.marked 0] at h
  exact h

lemma g1ye_lam_exists (φ : X.Iso Y) :
    ∃ z : ℂ, g1ye_vec (Y.j.J (Y.marked 0)) z = g1ye_D φ g1ye_kap :=
  g1ye_vec_surjective (Y.j.sq _) _

/-- **The multiplier** `λ(φ)`, `Tφ κ = λ(φ) κ` at the marked point. -/
def g1ye_lam (φ : X.Iso Y) : ℂ := (g1ye_lam_exists φ).choose

lemma g1ye_lam_spec (φ : X.Iso Y) :
    g1ye_D φ g1ye_kap = g1ye_vec (Y.j.J (Y.marked 0)) (g1ye_lam φ) :=
  (g1ye_lam_exists φ).choose_spec.symm

lemma g1ye_lam_eq (φ : X.Iso Y) {z : ℂ}
    (h : g1ye_D φ g1ye_kap = g1ye_vec (Y.j.J (Y.marked 0)) z) : g1ye_lam φ = z :=
  g1ye_vec_injective (Y.j.sq _) ((g1ye_lam_spec φ).symm.trans h)

/-- **`λ(ψ ∘ φ) = λ(ψ) λ(φ)`.** -/
theorem g1ye_lam_trans (φ : X.Iso Y) (ψ : Y.Iso Z) :
    g1ye_lam (φ.trans ψ) = g1ye_lam ψ * g1ye_lam φ := by
  refine g1ye_lam_eq _ ?_
  rw [g1ye_D_trans, ContinuousLinearMap.comp_apply, g1ye_lam_spec φ,
    g1ye_vec_map (g1ye_D_holo ψ) (g1ye_lam_spec ψ) (Z.j.sq _), mul_comm]

theorem g1ye_lam_refl : g1ye_lam (NodalSurface.Iso.refl X) = 1 := by
  refine g1ye_lam_eq _ ?_
  rw [g1ye_vec_one]
  have h : g1ye_D (NodalSurface.Iso.refl X) = ContinuousLinearMap.id ℝ E2 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) X.S ∞) (X.marked 0) = _
    rw [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  rw [h]
  rfl

theorem g1ye_lam_symm_mul (φ : X.Iso Y) : g1ye_lam φ.symm * g1ye_lam φ = 1 := by
  rw [← g1ye_lam_trans, ← g1ye_lam_refl (X := X)]
  exact congrArg g1ye_lam (NodalSurface.Iso.ext fun x => φ.φ.symm_apply_apply x)

theorem g1ye_lam_ne (φ : X.Iso Y) : g1ye_lam φ ≠ 0 :=
  right_ne_zero_of_mul_eq_one (g1ye_lam_symm_mul φ)

/-- A multiplier `1` means that the derivative at the marked point fixes the frame. -/
theorem g1ye_lam_eq_one_iff (φ : X.Iso Y) : g1ye_lam φ = 1 ↔ g1ye_D φ g1ye_kap = g1ye_kap := by
  constructor
  · intro h
    rw [g1ye_lam_spec, h, g1ye_vec_one]
  · intro h
    exact g1ye_lam_eq φ (h.trans g1ye_vec_one.symm)

/-- **On the tori `T_τ` the multiplier is the number `c` with `φ(ζ) = c ζ`.** -/
theorem g1ye_lam_tor {τ τ' : G1ybSh} (φ : (g1yb_surf τ).Iso (g1yb_surf τ')) :
    g1ye_lam φ = g1yb_mult φ := by
  refine g1ye_lam_eq _ ?_
  have h : g1ye_D φ = gwIsoT_mulL (g1yb_mult φ) := g1yb_mult_mfderiv φ _
  have h2 : (g1yb_surf τ').j.J ((g1yb_surf τ').marked 0) = gwIsoT_Jc := rfl
  rw [h, h2, g1ye_vec_Jc, g1ye_kap, gwIsoT_mulL_apply, LinearIsometryEquiv.symm_apply_apply,
    mul_one]

theorem g1ye_lam_iso (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') :
    g1ye_lam (g1yb_iso A h) = g1yb_c A τ := by
  rw [g1ye_lam_tor, g1yb_mult_iso]

/-- **The multiplier of `S_a ≅ T_{τ(a)}` is `1`.** -/
theorem g1ye_lam_isoSa {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    g1ye_lam (g1yb_isoSa ha0 ha) = 1 := by
  rw [g1ye_lam_eq_one_iff]
  have h : g1ye_D (g1yb_isoSa ha0 ha) = ContinuousLinearMap.id ℝ E2 :=
    g1yb_ttDiffeo_mfderiv (gwIsoO_e ha0 ha (gwIsoT_P a)) _
  rw [h]
  rfl

end Lam

/-! ## 3. The multiplier on transitions -/

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ}
  {Ob : Set (StableMap om 1 k d)} {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}

/-- The multiplier of a morphism of stable maps, as an element of `ℂˣ`. -/
def g1ye_lamM (φ : GWMor om 1 k d) : ℂˣ := Units.mk0 (g1ye_lam φ.2.2.φ) (g1ye_lam_ne _)

lemma g1ye_lamM_val (φ : GWMor om 1 k d) : (g1ye_lamM φ : ℂ) = g1ye_lam φ.2.2.φ := rfl

lemma g1ye_lamM_comp (φ ψ : GWMor om 1 k d) (h : φ.1 = ψ.2.1) :
    g1ye_lamM (GWMor.comp φ ψ) = g1ye_lamM φ * g1ye_lamM ψ := by
  obtain ⟨β, γ, f⟩ := φ
  obtain ⟨α, β', g⟩ := ψ
  change β = β' at h
  subst h
  rw [GWMor.comp_mk]
  exact Units.ext (g1ye_lam_trans g.φ f.φ)

/-- **The multiplier of a transition** between two uniformizers. -/
def g1ye_lamT {Φ Φ' : (gwSub Ob hfin).Uniformizer} (a : Φ.Trans Φ') : ℂˣ := g1ye_lamM a.mor.1

theorem g1ye_lamT_comp {A B D : (gwSub Ob hfin).Uniformizer} (a : B.Trans D) (b : A.Trans B)
    (h : a.src = b.tgt) :
    g1ye_lamT (GroupoidStr.TransitionSet.comp a b
      (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt h)) =
        g1ye_lamT a * g1ye_lamT b := by
  have hc : a.mor.1.1 = b.mor.1.2.1 := congrArg Subtype.val
    (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt h)
  exact (congrArg g1ye_lamM (g1ye_fullSub_comp a.mor b.mor hc)).trans (g1ye_lamM_comp _ _ hc)

/-- `q ↦ λ(Φ̂(g, q))` is continuous for every `g`. -/
def G1yeLamCont (Φ : (gwSub Ob hfin).Uniformizer) : Prop :=
  ∀ g : Φ.G, Continuous fun q => g1ye_lamT (Φ.hat (g, q))

/-- Isotropy with multiplier `1` is the identity. -/
def G1yeLamSep (Φ : (gwSub Ob hfin).Uniformizer) : Prop :=
  ∀ (g : Φ.G) (q : Φ.O), g • q = q → g1ye_lamT (Φ.hat (g, q)) = 1 → g = 1

/-- **The multiplier as an invariant of a family of uniformizers**, with values in `ℂˣ`. -/
def g1yeInv {κ : Type*} (Φ : κ → (gwSub Ob hfin).Uniformizer) (hc : ∀ i, G1yeLamCont (Φ i))
    (hs : ∀ i, G1yeLamSep (Φ i)) : G1ycInv Φ ℂˣ where
  lam _ _ a := g1ye_lamT a
  lam_comp _ _ _ a b h := g1ye_lamT_comp a b h
  hat_cont i := hc i
  hat_sep i := hs i

/-- **The local transition property** for the multiplier: through the source of every transition
there are an sc-diffeomorphism `τ` between open sets and isomorphisms `A(q) → B(τ q)` with
multiplier continuous in `q`. -/
def G1yeLoc (A B : (gwSub Ob hfin).Uniformizer) : Prop :=
  ∀ h : A.Trans B, ∃ (V : Set A.O) (τ : A.O → B.O) (g : B.O → A.O) (c : A.O → ℂˣ),
    IsOpen V ∧ h.src ∈ V ∧ A.P.IsScDiffeoOn B.P τ g V (τ '' V) ∧ ContinuousOn c V ∧
      ∀ q ∈ V, ∃ a : A.Trans B, a.src = q ∧ a.tgt = τ q ∧ g1ye_lamT a = c q

theorem g1yeInv_loc {κ : Type*} {Φ : κ → (gwSub Ob hfin).Uniformizer}
    {hc : ∀ i, G1yeLamCont (Φ i)} {hs : ∀ i, G1yeLamSep (Φ i)} {i j : κ}
    (h : G1yeLoc (Φ i) (Φ j)) : G1ycLoc (g1yeInv Φ hc hs) i j := h

end Trans

/-! ## 4. The uniformizers over the slices -/

section Slice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace G1yeFam

variable {L : TorusLattice E} (T : G1yeFam L)
variable {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ)
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))

/-- The multiplier of `Ψ(M, z)` is `c(M, sh z)`. -/
theorem lamM_mor (M : SL2) (z : T.Z) :
    (g1ye_lamM (T.mor hsq hskew d M z) : ℂ) = g1yb_c M (T.sh z) :=
  g1ye_lam_iso M (T.sh_smul M z).symm

lemma continuous_lamM (M : SL2) : Continuous fun z => g1ye_lamM (T.mor hsq hskew d M z) := by
  have hc : Continuous fun z => g1yb_c M (T.sh z) := (g1yb_c_continuous M).comp T.sh_cont
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact hc.congr fun z => (T.lamM_mor hsq hskew d M z).symm
  · refine (hc.inv₀ fun z => g1yb_c_ne M _).congr fun z => ?_
    rw [Units.val_inv_eq_inv_val, T.lamM_mor hsq hskew d M z]
    rfl

section One

variable {τ₀ : G1ybSh} {D : Set G1ybSh} (hD : G1ybIsSlice τ₀ D)
  (hOb : ∀ z, T.sh z ∈ D → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D)]

/-- **The multiplier is continuous along the action.** -/
theorem lamCont : G1yeLamCont (T.unif hsq hskew d hD hfin hOb) := fun g =>
  (T.continuous_lamM hsq hskew d (show GD τ₀ from g).down.1).comp continuous_subtype_val

/-- **Isotropy with multiplier `1` is the identity.** -/
theorem lamSep : G1yeLamSep (T.unif hsq hskew d hD hfin hOb) := fun g q hq h => by
  have h1 : (g1ye_lamM (T.mor hsq hskew d (show GD τ₀ from g).down.1
      (show T.OD D from q).1) : ℂ) = 1 := congrArg Units.val h
  rw [T.lamM_mor hsq hskew d] at h1
  have h2 : (show GD τ₀ from g).down.1 • T.sh (show T.OD D from q).1 =
      T.sh (show T.OD D from q).1 := by
    rw [← T.sh_smul]
    exact congrArg (fun z : T.OD D => T.sh z.1) hq
  have h3 := g1yb_c_injective h2 (one_smul SL2 _) (h1.trans (g1yb_c_one _).symm)
  exact ULift.ext _ _ (Subtype.ext h3)

end One

section Two

variable {τ₁ τ₂ : G1ybSh} {D₁ D₂ : Set G1ybSh} (hD₁ : G1ybIsSlice τ₁ D₁)
  (hD₂ : G1ybIsSlice τ₂ D₂) (hOb₁ : ∀ z, T.sh z ∈ D₁ → T.Psi hsq hskew d z ∈ Ob)
  (hOb₂ : ∀ z, T.sh z ∈ D₂ → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D₁)] [Nonempty (T.OD D₂)]

local notation "U1" => T.unif hsq hskew d hD₁ hfin hOb₁
local notation "U2" => T.unif hsq hskew d hD₂ hfin hOb₂

/-- **Every transition between two slices is given by a matrix.** -/
theorem exists_mat (h : (U1).Trans U2) : ∃ M : SL2,
    M • (show T.OD D₁ from h.src).1 = (show T.OD D₂ from h.tgt).1 ∧
      T.mor hsq hskew d M (show T.OD D₁ from h.src).1 = h.mor.1 :=
  T.full_aux hsq hskew d _ _ h.mor.1.2.2 (congrArg Subtype.val h.src_mor)
    (congrArg Subtype.val h.tgt_mor)

/-- The transition `z → M z`. -/
def trMat (M : SL2) (z : T.OD D₁) (hz : M • z.1 ∈ T.OD D₂) : (U1).Trans U2 where
  src := z
  mor := ⟨T.mor hsq hskew d M z.1, hOb₁ _ z.2, hOb₂ _ hz⟩
  tgt := (⟨M • z.1, hz⟩ : T.OD D₂)
  src_mor := rfl
  tgt_mor := rfl

/-- **The local transition property for two slices**: near a transition with matrix `M` it is
`z ↦ M z`, that is `(τ, [w]) ↦ (M τ, [w ∘ M⁻¹])`, with multiplier `c(M, sh z)`. -/
theorem loc : G1yeLoc U1 U2 := by
  intro h
  obtain ⟨M, hM, -⟩ := T.exists_mat hsq hskew d hfin hD₁ hD₂ hOb₁ hOb₂ h
  have d1 := MPolyfold.isScDiffeoOn_subtypeVal (P := T.P) (T.isOpen_OD hD₁)
  have d2 := MPolyfold.isScDiffeoOn_subtypeVal (P := T.P) (T.isOpen_OD hD₂)
  have dM : T.P.IsScDiffeoOn T.P (fun z => M • z) (fun z => M⁻¹ • z) univ univ :=
    ⟨T.smooth M, T.smooth M⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
      fun z _ => inv_smul_smul M z, fun z _ => smul_inv_smul M z⟩
  have dd := (d1.comp_inter dM).comp_inter d2.symm
  have hmem : ∀ z : T.OD D₁, z ∈ (univ ∩ Subtype.val ⁻¹' univ) ∩
      ((fun z => M • z) ∘ Subtype.val) ⁻¹' (T.OD D₂) ↔ M • z.1 ∈ T.OD D₂ := fun z =>
    ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, mem_univ _⟩, h⟩⟩
  refine ⟨_, _, _, fun z => g1ye_lamM (T.mor hsq hskew d M (show T.OD D₁ from z).1),
    dd.isScSmoothOn.isOpen, (hmem _).2 ?_, dd.image_eq.symm ▸ dd,
    ((T.continuous_lamM hsq hskew d M).comp continuous_subtype_val).continuousOn, fun z hz => ?_⟩
  · rw [hM]
    exact (show T.OD D₂ from h.tgt).2
  · have hz' := (hmem z).1 hz
    refine ⟨T.trMat hsq hskew d hfin hD₁ hD₂ hOb₁ hOb₂ M z hz', rfl, ?_, rfl⟩
    exact (MPolyfold.openRetraction_of_mem hz').symm

end Two

end G1yeFam

end Slice

end GWMemoir
