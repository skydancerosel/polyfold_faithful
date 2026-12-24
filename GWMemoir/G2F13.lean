import GWMemoir.G2F11
import GWMemoir.G2F12

/-!
# The natural orientation of the charts at the constant stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101: the
natural orientation), for the null-homotopic stable maps of genus `1` into `E / Λ`.

* `g2fRd_const`: a reading takes the zeros of the Cauchy–Riemann section to points `(τ, e)`, `e` a
  constant map.
* **`G2fComplexAt`**: an orientation is, in every reading at a constant map, the complex orientation
  of `det(D) = λ(ker D) ⊗ λ*(coker D)` for the linearization `D(δτ, δw) = D_τ δw`, whose kernel is
  `ℂ ⊕ E` and whose cokernel is `E`.
* **`g2fNat_iff_complex`**: at the constant maps this is the same as being read as the natural
  orientation of `(τ, w) ↦ D_τ w`.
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

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF hβ hc1
local notation "RK" => g2b_rdK S j hD hS hF hδ0 hβ hc0 hc1
local notation "RX" => g2b_rdX J S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1
local notation "GK" => g2b_GK S j hD hS hF hδ0 hβ hc0 hc1
local notation "UU" => g2b_dom (KK)
local notation "hU" => relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))
local notation "u0" => g2b_o0 S j hD hS hF hδ0 hβ hc0 hc1
local notation "BB" => LocalBundle.bundle (XK) hU u0
local notation "SEC" => LocalBundle.sec (U := UU) (g2b_sec (RK) (RX) J₀)
local notation "BM" => g2f_std_bump S j hD hS hF hδ0 hβ hc0 hc1
local notation "O0" => g2fO0 J hsq S j hD F hS hF hδ0 hβ hc0 hc1
local notation "F0" => g2f_std_fred J hsq S j hD F hS hF hδ0 hβ hc0 hc1

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Ψ : (gwSub Ob hfin).Uniformizer} {C : G2dCh Ψ (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)}
  {g : ∀ q, C.data.rep.L q}

local notation "RD" => G2fRd L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1

/-- **A reading takes the zeros to the points `(τ, e)`**, `e` a constant map. -/
theorem g2fRd_const (hg : G2dCR C (torusJ L J₀ hsq) g) {U : Set Ψ.O} {U' : Set UU}
    {R : LocalIso C.data.B (BB) U U'} (hR : (RD) C R) {q : Ψ.O} (hq : q ∈ U) (h : g q = 0) :
    ∃ e : E, (GK) (R.ϕ q).1.2 = fun _ => e := by
  have h1 : C.data.lift q (g q) = ((0 : C.data.p ⁻¹' {q}) : C.data.K) := by
    rw [h]
    exact congrArg Subtype.val (map_zero (C.data.fiber q).symm)
  have h2 : SEC (R.ϕ q) = R.Φ ((0 : C.data.p ⁻¹' {q}) : C.data.K) := by
    have h3 := congrArg R.Φ (G2fRd.sec hR hg hq)
    rw [show (fun q => C.data.lift q (g q)) q = _ from h1] at h3
    exact ((R.zero.right_inv _ (R.base.mapsTo hq)).symm.trans h3.symm)
  have h4 : (R.Φ ((0 : C.data.p ⁻¹' {q}) : C.data.K)).2 = 0 := by
    have h5 := congrArg (LocalBundle.fibEquiv (U := UU) (F := XK) (R.ϕ q))
      ((R.fiber_linear q (R.ϕ q) hq rfl).map_zero)
    exact h5.trans (LocalBundle.isLinearMap_fibEquiv (F := XK) (R.ϕ q)).map_zero
  have h6 : g2b_op (RK) (RX) J₀ (R.ϕ q).1.1 0 (R.ϕ q).1.2 = 0 := (congrArg Prod.snd h2).trans h4
  obtain ⟨e, he⟩ := (g2b_op_eq_zero_iff (R.ϕ q).2 (RK) (RX) J₀ (g2d_sq hsq) 0 _).1 h6
  exact ⟨e, he⟩

variable (hb : Ψ.P.AdmitsBumpFunctions)
  (hft : C.data.B.IsScFredholmSectionTame fun q => C.data.lift q (g q))

/-- **An orientation is the complex one at a constant map `q`**: for every reading `R` at `q`,
`o(q) = R^* o'`, `o'` the complex orientation at the point `R(q) = (τ, e)` (`G2fCxAt`): in the chart
`y ↦ y - (τ, e)` it is at the linearization `D(δτ, δw) = D_τ δw` the complex orientation of
`det(D) = λ(ker D) ⊗ λ*(coker D)`, for the complex structures `i ⊕ J₀` and `J₀`. -/
def G2fComplexAt (o : ∀ x (hx : x ∈ Ψ.P.smoothSet),
      Orx (fun q => C.data.lift q (g q)) hft.toIsScFredholmSection x hx) (q : Ψ.O) : Prop :=
  ∀ (hs : q ∈ Ψ.P.smoothSet) (U : Set Ψ.O) (U' : Set UU) (R : LocalIso C.data.B (BB) U U')
    (_ : (RD) C R) (h : EqOn (fun q => C.data.lift q (g q)) (R.Ψ ∘ SEC ∘ R.ϕ) U) (hq : q ∈ U),
    ∃ o', G2fCxAt (RK) (RX) (g2d_sq hsq) u0 (F0).toIsScFredholmSection
        (BM).hasScPlusSectionsThrough ((R.mem_smoothSet_iff hq).1 hs) o' ∧
      o q hs = R.orxVia hft.toIsScFredholmSection (F0).toIsScFredholmSection h
        hb.hasScPlusSectionsThrough (BM).hasScPlusSectionsThrough hq hs o'

/-- **At the constant maps "natural" and "complex" are the same.** -/
theorem g2fNat_iff_complex (hg : G2dCR C (torusJ L J₀ hsq) g)
    {o : ∀ x (hx : x ∈ Ψ.P.smoothSet),
      Orx (fun q => C.data.lift q (g q)) hft.toIsScFredholmSection x hx} {q : Ψ.O}
    (h : g q = 0) :
    G2fNatAt L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 hb hft o q ↔
      G2fComplexAt L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 hb hft o q := by
  have key : ∀ (hs : q ∈ Ψ.P.smoothSet) (U : Set Ψ.O) (U' : Set UU)
      (R : LocalIso C.data.B (BB) U U') (_ : (RD) C R) (hq : q ∈ U),
      G2fCxAt (RK) (RX) (g2d_sq hsq) u0 (F0).toIsScFredholmSection
        (BM).hasScPlusSectionsThrough ((R.mem_smoothSet_iff hq).1 hs)
        ((O0) (R.ϕ q) ((R.mem_smoothSet_iff hq).1 hs)) := fun hs U U' R hR hq =>
    g2fCxAt_of (RK) (RX) (g2d_sq hsq) u0 (F0).toIsScFredholmSection
      (BM).hasScPlusSectionsThrough _ (g2fO0_cx J hsq S j hD F hS hF hδ0 hβ hc0 hc1 _ _)
      (g2fRd_const L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 hg hR hq h)
  constructor
  · intro ho hs U U' R hR hE hq
    exact ⟨_, key hs U U' R hR hq, ho hs U U' R hR hE hq⟩
  · intro ho hs U U' R hR hE hq
    obtain ⟨o', h1, h2⟩ := ho hs U U' R hR hE hq
    obtain rfl := h1.unique (RK) (RX) (g2d_sq hsq) u0 (key hs U U' R hR hq)
    exact h2

end Const

end GWMemoir
