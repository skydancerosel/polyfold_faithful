import GWMemoir.G2B8
import GWMemoir.G2D5
import GWMemoir.G2D6

/-!
# The Cauchy–Riemann section over the charts of tori: values, equivariance, zeros

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 4: the section
`∂̄_J`), §4.1 (p. 99) and Theorem 1.11 (p. 8), for the null-homotopic stable maps of genus `1` into
`Q = E / Λ` with a constant complex structure `J₀`.

In the bundle `g2dTor` over the torus chart at `τ₀` a vector `ξ ∈ X_c` over an object `z` of shape
`τ` is read as the `(0,1)`-form on `T_τ` with value `ν̄⁻¹ H(ξ)` on `∂_s`, `ν = τ + \bar τ₀`
(`g2dTs`).  The `(0,1)`-form `∂̄_{J₀}(π_Λ ∘ f)` on `T_τ` has the value `∂̄_τ f` on `∂_s`
(`g2b_dbar`).  So the value of the section at `z` is the vector `g ∈ X_c` with
`H(g) = ν̄ · ∂̄_τ f`, the scalar `ν̄` acting through `J₀`.

* `g2bVec`: the vector with `H(ξ) = ν̄ · ∂̄_τ f`; `g2bVec_unique`; **`g2bVec_sg`**: its reading as a
  form is `∂̄_{J₀}` of the stable map `(T_τ, 0, π_Λ ∘ f)`; **`g2bVec_eq_zero_iff`**: it is `0`
  exactly when `f` is constant.
* **`G2bCR C J g`**: for a chart `C` of forms: the vector `g(q)` is read as `∂̄_J` of the stable map
  `Ψ(q)`, and `0` as `0`.
* **`G2bCR.equiv`**, **`G2bCR.zero_iff`**, **`G2bCR.sec`**: such values over a family of charts are
  carried to each other by the cocycle of the pull-back of forms, since `∂̄_J` is natural under
  isomorphisms of stable maps, and vanish exactly at the `J`-holomorphic objects: `G2cSec`.
  `G2bCR.eqSec`: the same for the group of one uniformizer; `G2bCR.slice`: for a slice.
* `g2bTor`, **`g2bTor_CR`**: the values over the torus charts;
  **`g2bTor_eq_zero_iff`**: `g(z) = 0` exactly when the stable map of `z` is `J₀`-holomorphic,
  exactly when it is constant; `g2bTor_act`: equivariance under the stabilizer of `τ₀`;
  **`g2bTor_sec`**: `G2cSec` for a family of torus charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The vector of a map -/

section Vec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "HH" => g1za_H J F hS hF β hc0 hc
local notation "SS" => g2d_sop J J₀ F hS hF hβ hc0 hc

lemma g2b_nu_ne (τ₀ τ : G1ybSh) : conj (g2d_nu τ₀ τ) ≠ 0 :=
  (map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne τ₀ τ)

variable (J₀) in
include hβ in
/-- The vector of `X_c` with `H(ξ) = ν̄ · ∂̄_τ f`, `ν = τ + \bar τ₀`. -/
theorem g2bVec_exists (τ₀ τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) :
    ∃ ξ : (XX) 0, G1zaCore J F hS hF β c ξ ∧
      ∀ t, HH ξ t = g2d_mul J₀ (conj (g2d_nu τ₀ τ)) (g2b_dbar τ.1 J₀ f t) := by
  obtain ⟨x, -, hx⟩ := g2d_H_exists (m := 0) J F hS hF hβ hc0 hc (δ := δ) (h0 := h0)
    (hmono := hmono) (g2b_dbar_mem (τ := τ.1) J₀ le_rfl hf)
  refine ⟨SS 1 (conj (g2d_nu τ₀ τ)) 0 ((XX).toBase 0 x), g2d_sop_core J J₀ F hS hF hβ hc0 hc _ _ _,
    fun t => ?_⟩
  rw [g2d_sop_H, inv_one, g1yb_sl_one, hx]

variable (J₀) in
/-- **The vector of a map `f`** over the shape `τ`, in the chart at `τ₀`. -/
def g2bVec (τ₀ τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) : (XX) 0 :=
  (g2bVec_exists J J₀ F hS hF hβ hc0 hc (δ := δ) (h0 := h0) (hmono := hmono) τ₀ τ hf).choose

local notation "VV" => g2bVec J J₀ F hS hF hβ hc0 hc (δ := δ) (h0 := h0) (hmono := hmono)

theorem g2bVec_core (τ₀ τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) :
    G1zaCore J F hS hF β c (VV τ₀ τ hf) :=
  (g2bVec_exists J J₀ F hS hF hβ hc0 hc (δ := δ) (h0 := h0) (hmono := hmono) τ₀ τ hf).choose_spec.1

/-- **`H(g) = ν̄ · ∂̄_τ f`.** -/
theorem g2bVec_H (τ₀ τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) (t : G1yaT) :
    HH (VV τ₀ τ hf) t = g2d_mul J₀ (conj (g2d_nu τ₀ τ)) (g2b_dbar τ.1 J₀ f t) :=
  (g2bVec_exists J J₀ F hS hF hβ hc0 hc (δ := δ) (h0 := h0) (hmono := hmono) τ₀ τ
    hf).choose_spec.2 t

theorem g2bVec_unique (τ₀ τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) {ξ : (XX) 0}
    (hξ : G1zaCore J F hS hF β c ξ)
    (h : ∀ t, HH ξ t = g2d_mul J₀ (conj (g2d_nu τ₀ τ)) (g2b_dbar τ.1 J₀ f t)) : ξ = VV τ₀ τ hf :=
  g2d_H_ext J F hS hF hβ hc0 hc hξ (g2bVec_core J F hS hF hβ hc0 hc τ₀ τ hf)
    (funext fun t => (h t).trans (g2bVec_H J F hS hF hβ hc0 hc τ₀ τ hf t).symm)

variable (J₀) in
/-- The form with value `0` is `0`. -/
lemma g2b_ofVal_zero {m : ℕ} (X : NodalSurface m) :
    g2d_ofVal J₀ X (fun _ => (0 : E)) = 0 := by
  funext y
  ext v
  rw [g2d_ofVal_apply, map_zero]
  rfl

include hsq in
/-- **The reading of the vector is `∂̄_{J₀}` of the stable map** `(T_τ, 0, π_Λ ∘ f)`. -/
theorem g2bVec_sg (L : TorusLattice E) (d : ℝ) (τ₀ τ : G1ybSh) {f : G1yaT → E}
    (hf : f ∈ g1ya_Hk E 3) :
    g2dTs J₀ τ (conj (g2d_nu τ₀ τ)) (HH (VV τ₀ τ hf)) =
      ⟨(g1ye_map L hsq hskew d τ f hf).dom,
        (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq)⟩ := by
  have e : (fun x => g2d_mul J₀ (conj (g2d_nu τ₀ τ))⁻¹ (HH (VV τ₀ τ hf) x)) =
      g2b_dbar τ.1 J₀ f := funext fun x => by
    rw [g2bVec_H, g2d_mul_inv hsq (g2b_nu_ne τ₀ τ)]
  have e' : g2d_ofVal J₀ (g1yb_surf τ) (fun x =>
      g2d_mul J₀ (conj (g2d_nu τ₀ τ))⁻¹ (HH (VV τ₀ τ hf) x)) =
        (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq) := by
    funext x
    ext v
    obtain ⟨z, rfl⟩ := gwIsoT_E.surjective v
    refine (g2d_ofVal_apply _ _ _ _).trans ?_
    refine Eq.trans ?_ (g2b_dbar_map L hsq hskew d τ hf x z).symm
    rw [LinearIsometryEquiv.symm_apply_apply]
    refine (congrArg (g2d_mul J₀ (conj z)) (congrFun e x)).trans ?_
    exact g2d_mul_apply _ _ _
  exact congrArg (Sigma.mk (g1yb_surf τ)) e'

variable (J₀) in
/-- The vector `0` is read as the form `0`. -/
theorem g2bVec_sg_zero (τ : G1ybSh) (v : ℂ) :
    g2dTs J₀ τ v (HH (0 : (XX) 0)) = ⟨g1yb_surf τ, 0⟩ := by
  have h : (fun x => g2d_mul J₀ v⁻¹ (HH (0 : (XX) 0) x)) = fun _ => (0 : E) := funext fun x => by
    have h1 : HH (0 : (XX) 0) x = 0 := by
      have := congrFun (g2d_H_smul J F hS hF (β := β) hc0 hc (0 : ℝ) (0 : (XX) 0)) x
      rwa [zero_smul, zero_smul] at this
    rw [h1, map_zero]
  exact congrArg (Sigma.mk (g1yb_surf τ)) ((congrArg _ h).trans (g2b_ofVal_zero J₀ _))

include hsq in
/-- **The vector is `0` exactly when `f` is constant.** -/
theorem g2bVec_eq_zero_iff (τ₀ τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) :
    VV τ₀ τ hf = 0 ↔ ∀ s t, f s = f t := by
  have hJ : ∀ x, J₀ (J₀ x) = -x := g2d_sq hsq
  rw [← g2b_dbar_eq_zero_iff (τ := τ.1) τ.2 J₀ hJ (g2b_lift_contDiff_one le_rfl hf)]
  have hz : ∀ t, HH (0 : (XX) 0) t = 0 := fun t => by
    have := congrFun (g2d_H_smul J F hS hF (β := β) hc0 hc (0 : ℝ) (0 : (XX) 0)) t
    rwa [zero_smul, zero_smul] at this
  constructor
  · intro h t
    have h1 := g2bVec_H J F hS hF hβ hc0 hc (δ := δ) (h0 := h0) (hmono := hmono) (J₀ := J₀) τ₀ τ
      hf t
    rw [h, hz] at h1
    rw [← g2d_mul_inv hsq (g2b_nu_ne τ₀ τ) (g2b_dbar τ.1 J₀ f t), ← h1, map_zero]
  · intro h
    have hcz : G1zaCore J F hS hF β c (0 : (XX) 0) := by
      have := g2d_core_smul J F hS hF (0 : ℝ) (g2bVec_core J F hS hF hβ hc0 hc (δ := δ) (h0 := h0)
        (hmono := hmono) (J₀ := J₀) τ₀ τ hf)
      rwa [zero_smul] at this
    exact (g2bVec_unique J F hS hF hβ hc0 hc τ₀ τ hf hcz fun t => by
      rw [hz, h t, map_zero]).symm

end Vec

/-! ## 2. Values read as `∂̄_J` -/

section CR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Ψ₁ Ψ₂ : (gwSub Ob hfin).Uniformizer} {Φ : GwIsoFormFam}

/-- The form `∂̄_J(α)` with its surface. -/
def g2bForm (J : AlmostComplexStructure E Q) (α : StableMap om 1 k d) : G2dSig E :=
  ⟨α.dom, α.dbar J⟩

/-- **`∂̄_J` is natural**: `f^* ∂̄_J(α') = ∂̄_J(α)` for an isomorphism `f : α → α'`. -/
theorem g2bForm_rel (J : AlmostComplexStructure E Q) (m : GWMor om 1 k d)
    {α α' : StableMap om 1 k d} (h1 : m.1 = α) (h2 : m.2.1 = α') :
    G2dRel m (g2bForm J α) (g2bForm J α') := by
  subst h1 h2
  exact ⟨m.1.dbar J, m.2.1.dbar J, rfl, rfl, StableMap.Iso.pullbackForm_dbar J m.2.2⟩

/-- **The values of the Cauchy–Riemann section over a chart of forms**: `g(q) ∈ L(q)` is read as the
form `∂̄_J(Ψ(q))`, and `0` as the form `0`. -/
structure G2bCR (C : G2dCh Ψ₁ Φ) (J : AlmostComplexStructure E Q)
    (g : ∀ q, C.data.rep.L q) : Prop where
  val : ∀ q, C.sg q (g q).1.down = g2bForm J (Ψ₁.obj q).1
  zero : ∀ q, C.sg q 0 = ⟨(Ψ₁.obj q).1.dom, 0⟩

namespace G2bCR

variable {C₁ : G2dCh Ψ₁ Φ} {C₂ : G2dCh Ψ₂ Φ} {J : AlmostComplexStructure E Q}
  {g : ∀ q, C₁.data.rep.L q} {g' : ∀ q, C₂.data.rep.L q}

/-- **`g(q) = 0` exactly when `∂̄_J(Ψ(q)) = 0`.** -/
theorem zero_iff (h : G2bCR C₁ J g) (q : Ψ₁.O) : g q = 0 ↔ (Ψ₁.obj q).1.dbar J = 0 := by
  constructor
  · intro h1
    have h2 := h.val q
    rw [h1] at h2
    exact (eq_of_heq (Sigma.mk.inj_iff.1 ((h.zero q).symm.trans h2)).2).symm
  · intro h1
    refine Subtype.ext (ULift.ext _ _ (C₁.sg_inj q _ (g q).2 _ (Submodule.zero_mem _) ?_))
    refine (h.val q).trans (Eq.trans ?_ (h.zero q).symm)
    exact congrArg (Sigma.mk _) h1

/-- **`g(q) = 0` exactly when `Ψ(q)` is `J`-holomorphic.** -/
theorem zero_iff_isHolomorphic (h : G2bCR C₁ J g) (q : Ψ₁.O) :
    g q = 0 ↔ (Ψ₁.obj q).1.IsHolomorphic J := (h.zero_iff q).trans funext_iff

/-- The values over the two ends of a transition correspond. -/
theorem rel (h : G2bCR C₁ J g) (h' : G2bCR C₂ J g') (a : Ψ₁.Trans Ψ₂) :
    G2dRel a.mor.1 (C₁.sg a.src (g a.src).1.down) (C₂.sg a.tgt (g' a.tgt).1.down) := by
  rw [h.val, h'.val]
  exact g2bForm_rel J a.mor.1 (congrArg Subtype.val a.src_mor) (congrArg Subtype.val a.tgt_mor)

/-- **Equivariance under the group of the uniformizer.** -/
theorem act (h : G2bCR C₁ J g) (γ : Ψ₁.G) (q : Ψ₁.O) :
    C₁.data.rep.act γ (g q) = g (γ • q) := by
  have h1 := C₁.sg_rel γ q _ (g q).2
  have h2 := h.rel h (Ψ₁.hat (γ, q))
  have h3 : C₁.act γ 0 (g q).1.down ∈ gwIsoFB_L Φ (C₁.a (γ • q)).down.1 := by
    rw [C₁.a_smul]
    exact C₁.act_mem γ q _ (g q).2
  exact ULift.ext _ _ (C₁.sg_inj (γ • q) _ h3 _ (g (γ • q)).2 (h1.unique h2))

/-- **The conditions on an equivariant section over one uniformizer.** -/
theorem eqSec (h : G2bCR C₁ J g) : G2cEqSec C₁.data g J (subLabel Ob hfin) where
  equiv := h.act
  zero0 q := (h.zero_iff q).2
  zero1 q h1 _ := (h.zero_iff q).1 h1

/-- **The values over a slice.** -/
theorem slice (h : G2bCR C₁ J g) (s : G1ycSl Ψ₁) :
    G2bCR (C₁.slice s) J fun v => g (show s.V from v).1 :=
  ⟨fun v => h.val (show s.V from v).1, fun v => h.zero (show s.V from v).1⟩

section Fam

variable {κ : Type*} {Ψ : κ → (gwSub Ob hfin).Uniformizer} (C : ∀ i, G2dCh (Ψ i) Φ)
  (HI : ∀ i j (h : (Ψ i).Trans (Ψ j)), G2dIso (C i) (C j) h)
  {γ : ∀ i q, (C i).data.rep.L q}

/-- **`T_h g_i(s h) = g_j(t h)`** for the cocycle `T_h` of the pull-back of forms. -/
theorem equiv (h : ∀ i, G2bCR (C i) J (γ i)) (i j : κ) (a : (Ψ i).Trans (Ψ j)) :
    (g2dCoc C HI).T i j a (γ i a.src) = γ j a.tgt :=
  Subtype.ext (g2dCoc_eq C HI (γ j a.tgt).2 ((h i).rel (h j) a))

/-- **The Cauchy–Riemann section over a family of charts of forms.** -/
theorem sec (h : ∀ i, G2bCR (C i) J (γ i)) :
    G2cSec (subLabel Ob hfin) J (g2dCoc C HI) γ where
  equiv := G2bCR.equiv C HI h
  zero0 i q := ((h i).zero_iff q).2
  zero1 i q h1 _ := ((h i).zero_iff q).1 h1

end Fam

end G2bCR

end CR

/-! ## 3. The values over the torus charts -/

section Tor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "HC" => gwIsoKP_a1_half hF hc1
local notation "HH" => g1za_H J F hS hF β hc0 (HC)

variable {L : TorusLattice E} (T : G1yeFam L) {d : ℝ}
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  {τ₀ : G1ybSh} {D : Set G1ybSh} (hD : G1ybIsSlice τ₀ D)
  (hOb : ∀ z, T.sh z ∈ D → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D)]

local notation "CT" => g2dTor J hsq hskew S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1 T hfin
  hD hOb

variable (J₀) in
/-- **The value of the Cauchy–Riemann section at `z`**: the vector of `X_c` with
`H(g(z)) = ν̄ · ∂̄_τ F_z`, `τ = sh z`, `ν = τ + \bar τ₀`. -/
def g2bTorV (τ₀ : G1ybSh) (z : T.Z) : (XX) 0 :=
  g2bVec J J₀ F hS hF hβ hc0 (HC) τ₀ (T.sh z) (T.F_mem z)

/-- **The section over the torus chart at `τ₀`.** -/
def g2bTor (z : T.OD D) : (CT).data.rep.L z :=
  ⟨ULift.up (g2bTorV J J₀ F hS hF hβ hc0 hc1 T τ₀ z.1),
    (g2d_mem_L J S j F hS hF hβ hc0 hc1 _).2
      (g2bVec_core J F hS hF hβ hc0 (HC) τ₀ (T.sh z.1) (T.F_mem z.1))⟩

local notation "GT" => g2bTor J hsq hskew S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1 T hfin
  hD hOb

/-- **`g(z)` is read as `∂̄_{J₀}` of the stable map of `z`.** -/
theorem g2bTor_CR : G2bCR (CT) (torusJ L J₀ hsq) (GT) where
  val := fun (z : T.OD D) => g2bVec_sg J hsq hskew F hS hF hβ hc0 (HC) L d τ₀ (T.sh z.1)
    (T.F_mem z.1)
  zero := fun (z : T.OD D) => g2bVec_sg_zero J J₀ F hS hF hc0 (HC) (T.sh z.1)
    (conj (g2d_nu τ₀ (T.sh z.1)))

/-- **The zeros**: `g(z) = 0` exactly when the stable map of `z` is `J₀`-holomorphic. -/
theorem g2bTor_eq_zero_iff_isHolomorphic (z : T.OD D) :
    (GT) z = 0 ↔ (T.Psi hsq hskew d z.1).IsHolomorphic (torusJ L J₀ hsq) :=
  (g2bTor_CR J hsq hskew S j F hS hF hβ hc0 hc1 T hfin hD hOb).zero_iff_isHolomorphic z

/-- **The zeros**: `g(z) = 0` exactly when the map of `z` is constant. -/
theorem g2bTor_eq_zero_iff (z : T.OD D) :
    (GT) z = 0 ↔ ∀ s t, T.F z.1 s = T.F z.1 t := by
  refine Iff.trans ?_ (g2bVec_eq_zero_iff J hsq F hS hF hβ hc0 (HC) (δ := δ) (h0 := h0)
    (hmono := hmono) τ₀ (T.sh z.1) (T.F_mem z.1))
  exact ⟨fun h => congrArg (fun v : (CT).data.rep.L z => v.1.down) h,
    fun h => Subtype.ext (ULift.ext _ _ h)⟩

/-- **Equivariance under the stabilizer of `τ₀`**: `A ∗ g(z) = g(A z)`. -/
theorem g2bTor_act (γ : (T.unif hsq hskew d hD hfin hOb).G)
    (z : T.OD D) :
    (CT).data.rep.act γ ((GT) z) =
      (GT) (γ • (show (T.unif hsq hskew d hD hfin hOb).O from z)) :=
  (g2bTor_CR J hsq hskew S j F hS hF hβ hc0 hc1 T hfin hD hOb).act γ z

/-- **The Cauchy–Riemann section over a family of torus charts**: the values over slices `D_i` at
`τ_i` are carried to each other by all isomorphisms between objects of the charts, and vanish
exactly at the holomorphic objects. -/
theorem g2bTor_sec {κ : Type*} {τ : κ → G1ybSh} {D : κ → Set G1ybSh}
    (hD : ∀ i, G1ybIsSlice (τ i) (D i))
    (hOb : ∀ i z, T.sh z ∈ D i → T.Psi hsq hskew d z ∈ Ob) [∀ i, Nonempty (T.OD (D i))]
    (HI : ∀ i i' (h : (T.unif hsq hskew d (hD i) hfin (hOb i)).Trans
      (T.unif hsq hskew d (hD i') hfin (hOb i'))),
      G2dIso (g2dTor J hsq hskew S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1 T hfin (hD i)
          (hOb i))
        (g2dTor J hsq hskew S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1 T hfin (hD i')
          (hOb i')) h) :
    G2cSec (subLabel Ob hfin) (torusJ L J₀ hsq) (g2dCoc (fun i => g2dTor J hsq hskew S j
        (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1 T hfin (hD i) (hOb i)) HI)
      fun i => g2bTor J hsq hskew S j F hS hF hβ hc0 hc1 T hfin (hD i) (hOb i) :=
  G2bCR.sec _ HI fun i => g2bTor_CR J hsq hskew S j F hS hF hβ hc0 hc1 T hfin (hD i) (hOb i)

end Tor

end GWMemoir
