import GWMemoir.P1Hn4

/-!
# Multiplication of a hat glued form by a smooth function of glued sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing),
formula (3.9) and §4.4 (pp. 114–116).

On the neck of a glued domain the forms are read on `∂_s`.  Let `h` be a family of `N` pairs of
functions on the two half cylinders with common constants, `f : ℝᴺ → ℝⁿˣⁿ` a smooth function and `w` a
pair of forms.  The form with the reading `f(⊕_b h) · (⊕̂_b w)` is given, near the node and up to the
cut-off of the neck, by a fibre map `T(b, h)` applied to `w`, for `b = 0` and for `b ≠ 0`, which is
sc-smooth in all variables with both levels `(m, m)` and `(m, m + 1)` (`P1BvFib`).  Here the function
`f(⊕_b h)` is of class `(3, δ)` in the gluing coordinates; it need not be constant near the node and
the matrices `f` need not commute with a complex structure.

* `p1kw4_exists_zs`: a compactly supported smooth function as a smooth point of the scales;
* `p1kwNP`, `p1kwNM`: the pieces on the two sides; **`p1kwNP_fib`**, **`p1kwNM_fib`**,
  **`p1kwNP_val`**, **`p1kwNM_val`**;
* **`p1kw_exists_neck`**: the neck lemma.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. Compactly supported functions as smooth points -/

/-- A test function as a smooth point of the scale `(H^{ℓ+m, δ_m})_m`. -/
theorem p1kw4_exists_zs (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsTest φ) : ∃ u ∈ (Zs δ h0 hmono ℓ).smooth,
      (valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ) =ᵐ[cyl] φ :=
  ⟨toH (ℓ + 0) (δ_nonneg δ h0 hmono 0) hφ, (ScScale.mem_smooth_iff _).2 fun m =>
    ⟨toH (ℓ + m) (δ_nonneg δ h0 hmono m) hφ, toBase_toH_off ℓ δ h0 hmono hφ m⟩,
    (hφ.memLp 2).coeFn_toLp⟩

/-! ## 2. The two pieces -/

section Piece

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {G : Set ((parDom V W) 0)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {N n : ℕ} {f : Fin n → Fin n → (Fin N → ℝ) → ℝ} (hf : ∀ i j, ContDiff ℝ ∞ (f i j))

local notation "Z2" => Zs δ h0 hmono 2
local notation "Z22" => ScBanach.prod (Zs δ h0 hmono 2) (Zs δ h0 hmono 2)
local notation "NK" => p1bxNk δ h0 hmono n
local notation "v2" => valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
local notation "v3" => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)

/-- **The `+` piece** `ω⁺_i = Σ_j f_{ij}(c + h⁺) g⁺_j` with the windows `h⁺`, `g⁺` of the glued
functions and of the hat glued form. -/
def p1kwNP (b : ℂ) (ξ : (p1bxPr δ h0 hmono N) 0) : (NK) 0 →L[ℝ] (p1bxN1 δ h0 hmono n) 0 :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin n,
    (p1bxMu δ h0 hmono (hf i j) (p1bxCP 1 isCutoff_stdCutoff δ h0 hmono b ξ)).comp
      ((p1byWP 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 : (Z22) 0 →L[ℝ] (Z2) 0).comp
        (gwIsoFib_projOp (fun _ : Fin n => Z22) j 0))

/-- **The `-` piece** `ω⁻_i = Σ_j f_{ij}(c + h⁻) g⁻_j`. -/
def p1kwNM (b : ℂ) (ξ : (p1bxPr δ h0 hmono N) 0) : (NK) 0 →L[ℝ] (p1bxN1 δ h0 hmono n) 0 :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin n,
    (p1bxMu δ h0 hmono (hf i j) (p1bxCM 1 isCutoff_stdCutoff δ h0 hmono b ξ)).comp
      ((p1byWM 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 : (Z22) 0 →L[ℝ] (Z2) 0).comp
        (gwIsoFib_projOp (fun _ : Fin n => Z22) j 0))

/-- **The `+` piece is sc-smooth in all variables with its `[1]`-part**, across `b = 0`. -/
theorem p1kwNP_fib (hG : IsOpen G) {b : (parDom V W) 0 → ℂ}
    (hb : IsScSmooth (F := ScBanach.const ℂ) G b) (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2)
    {ξ : (parDom V W) 0 → (p1bxPr δ h0 hmono N) 0} (hξ : IsScSmooth G ξ) :
    P1BvFib (X := NK) (Y := p1bxN1 δ h0 hmono n) G fun q =>
      p1kwNP δ h0 hmono hf (b q) (ξ q) := by
  refine P1BvFib.pi hG fun i => P1BvFib.sum hG _ fun j => ?_
  refine P1BvFib.comp hG ?_ (P1BvFib.comp hG ?_ (P1BvFib.op hG _))
  · exact p1bxMu_fib δ h0 hmono (hf i j) hG
      (p1bxCP_smooth 1 isCutoff_stdCutoff δ h0 hmono hG hb hb2 hξ)
  · exact p1by_fib_par hG (isOpen_ballπ _) (p1byWP_isScFam 1 isCutoff_stdCutoff 2 δ h0 hmono) hb hb2

/-- **The `-` piece is sc-smooth in all variables with its `[1]`-part**, across `b = 0`. -/
theorem p1kwNM_fib (hG : IsOpen G) {b : (parDom V W) 0 → ℂ}
    (hb : IsScSmooth (F := ScBanach.const ℂ) G b) (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2)
    {ξ : (parDom V W) 0 → (p1bxPr δ h0 hmono N) 0} (hξ : IsScSmooth G ξ) :
    P1BvFib (X := NK) (Y := p1bxN1 δ h0 hmono n) G fun q =>
      p1kwNM δ h0 hmono hf (b q) (ξ q) := by
  refine P1BvFib.pi hG fun i => P1BvFib.sum hG _ fun j => ?_
  refine P1BvFib.comp hG ?_ (P1BvFib.comp hG ?_ (P1BvFib.op hG _))
  · exact p1bxMu_fib δ h0 hmono (hf i j) hG
      (p1bxCM_smooth 1 isCutoff_stdCutoff δ h0 hmono hG hb hb2 hξ)
  · exact p1by_fib_par hG (isOpen_ballπ _) (p1byWM_isScFam 1 isCutoff_stdCutoff 2 δ h0 hmono) hb hb2

/-- **The values of the `+` piece**, for `s ≤ R(b)/2 + 1`. -/
theorem p1kwNP_val {b : ℂ} (hb : ‖b‖ < 1 / 2) (ξ : (p1bxPr δ h0 hmono N) 0) (w : (NK) 0) (i : Fin n) :
    ∀ᵐ x ∂cyl, (b = 0 ∨ x.1 ≤ glLength b / 2 + 1) →
      (v2 (p1kwNP δ h0 hmono hf b ξ w i) : ℝ × ℝ → ℝ) x =
        ∑ j : Fin n, f i j ((ξ.1 : Fin N → ℝ) + fun k =>
              p1bxGp stdCutoff b (v3 (ξ.2 k).1) (v3 (ξ.2 k).2) x) *
            p1bxGp stdCutoff b (v2 (w j).1) (v2 (w j).2) x := by
  have e : p1kwNP δ h0 hmono hf b ξ w i = ∑ j : Fin n,
      (p1bxMu δ h0 hmono (hf i j) (p1bxCP 1 isCutoff_stdCutoff δ h0 hmono b ξ)
        (p1byWP 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 (w j)) : (Z2) 0) := by
    change (∑ j : Fin n, (p1bxMu δ h0 hmono (hf i j)
      (p1bxCP 1 isCutoff_stdCutoff δ h0 hmono b ξ)).comp
      ((p1byWP 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 : (Z22) 0 →L[ℝ] (Z2) 0).comp
        (gwIsoFib_projOp (fun _ : Fin n => Z22) j 0))) w = _
    rw [_root_.sum_apply]
    rfl
  rw [e]
  filter_upwards [p1bx_val_sum δ h0 hmono Finset.univ fun j : Fin n =>
      (p1bxMu δ h0 hmono (hf i j) (p1bxCP 1 isCutoff_stdCutoff δ h0 hmono b ξ)
        (p1byWP 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 (w j)) : (Z2) 0),
    ae_all_iff.2 fun j : Fin n => p1bxMu_val δ h0 hmono (hf i j)
        (p1bxCP 1 isCutoff_stdCutoff δ h0 hmono b ξ)
        (p1byWP 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 (w j)),
    ae_all_iff.2 fun j : Fin n => p1bxWP_ae 1 isCutoff_stdCutoff 2 δ h0 hmono hb (w j).1 (w j).2,
    ae_all_iff.2 fun k : Fin N =>
      p1bxWP_ae 1 isCutoff_stdCutoff 3 δ h0 hmono hb (ξ.2 k).1 (ξ.2 k).2]
    with x h1 h3 h4 h5 hx
  have hx' : b = 0 ∨ x.1 ≤ glLength b / 2 + (1 : ℕ) := by rwa [Nat.cast_one]
  refine h1.trans (Finset.sum_congr rfl fun j _ => (h3 j).trans ?_)
  exact congrArg₂ (· * ·) (congrArg (f i j) (congrArg ((ξ.1 : Fin N → ℝ) + ·)
    (funext fun k => h5 k hx'))) (h4 j hx')

/-- **The values of the `-` piece**, for `s ≥ -(R(b)/2 + 1)`. -/
theorem p1kwNM_val {b : ℂ} (hb : ‖b‖ < 1 / 2) (ξ : (p1bxPr δ h0 hmono N) 0) (w : (NK) 0) (i : Fin n) :
    ∀ᵐ x ∂cyl, (b = 0 ∨ -(glLength b / 2 + 1) ≤ x.1) →
      (v2 (p1kwNM δ h0 hmono hf b ξ w i) : ℝ × ℝ → ℝ) x =
        ∑ j : Fin n, f i j ((ξ.1 : Fin N → ℝ) + fun k =>
              p1bxGm stdCutoff b (v3 (ξ.2 k).1) (v3 (ξ.2 k).2) x) *
            p1bxGm stdCutoff b (v2 (w j).1) (v2 (w j).2) x := by
  have e : p1kwNM δ h0 hmono hf b ξ w i = ∑ j : Fin n,
      (p1bxMu δ h0 hmono (hf i j) (p1bxCM 1 isCutoff_stdCutoff δ h0 hmono b ξ)
        (p1byWM 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 (w j)) : (Z2) 0) := by
    change (∑ j : Fin n, (p1bxMu δ h0 hmono (hf i j)
      (p1bxCM 1 isCutoff_stdCutoff δ h0 hmono b ξ)).comp
      ((p1byWM 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 : (Z22) 0 →L[ℝ] (Z2) 0).comp
        (gwIsoFib_projOp (fun _ : Fin n => Z22) j 0))) w = _
    rw [_root_.sum_apply]
    rfl
  rw [e]
  filter_upwards [p1bx_val_sum δ h0 hmono Finset.univ fun j : Fin n =>
      (p1bxMu δ h0 hmono (hf i j) (p1bxCM 1 isCutoff_stdCutoff δ h0 hmono b ξ)
        (p1byWM 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 (w j)) : (Z2) 0),
    ae_all_iff.2 fun j : Fin n => p1bxMu_val δ h0 hmono (hf i j)
        (p1bxCM 1 isCutoff_stdCutoff δ h0 hmono b ξ)
        (p1byWM 1 isCutoff_stdCutoff 2 δ h0 hmono b 0 (w j)),
    ae_all_iff.2 fun j : Fin n => p1bxWM_ae 1 isCutoff_stdCutoff 2 δ h0 hmono hb (w j).1 (w j).2,
    ae_all_iff.2 fun k : Fin N =>
      p1bxWM_ae 1 isCutoff_stdCutoff 3 δ h0 hmono hb (ξ.2 k).1 (ξ.2 k).2]
    with x h1 h3 h4 h5 hx
  have hx' : b = 0 ∨ -(glLength b / 2 + (1 : ℕ)) ≤ x.1 := by rwa [Nat.cast_one]
  refine h1.trans (Finset.sum_congr rfl fun j _ => (h3 j).trans ?_)
  exact congrArg₂ (· * ·) (congrArg (f i j) (congrArg ((ξ.1 : Fin N → ℝ) + ·)
    (funext fun k => h5 k hx'))) (h4 j hx')

end Piece

/-! ## 3. The neck lemma -/

section Neck

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {N : ℕ}

set_option hygiene false in
local notation "NN" => Fin (Module.finrank ℝ E2)
set_option hygiene false in
local notation "QQ" => (parDom V W) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "v2" => valCLM (2 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
set_option hygiene false in
local notation "v3" => valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
set_option hygiene false in
local notation "Us" => p1bxUo C.δ C.h0 C.hmono (p1bvA0 C) 0
set_option hygiene false in
local notation "N1" => p1bxN1 C.δ C.h0 C.hmono (Module.finrank ℝ E2)

/-- **The reading of `γ⁺` on the neck is `f(⊕_b h) · ⊕̂_b(Q F)`**, in the coordinates of the first
sphere, on the part of the neck above the height `S` which the first sphere uses. -/
def P1kwRdP (S : ℝ) (f : NN → NN → (Fin N → ℝ) → ℝ) (b : ℂ) (ξ : (p1bxPr C.δ C.h0 C.hmono N) 0)
    (F : Form E2 twoSpheres) (γ : Form E2 sphere3) : Prop :=
  ∀ᵐ y ∂cyl, zyPS (y.1 + 1, y.2) ∈ p1bxWp b → S < y.1 + 1 → ∀ i : NN,
    crd i (γ (zyPS (y.1 + 1, y.2)) (zyDS (y.1 + 1, y.2))) =
      ∑ j : NN, f i j ((ξ.1 : Fin N → ℝ) + fun k =>
          p1bxGp stdCutoff b (v3 (ξ.2 k).1) (v3 (ξ.2 k).2) y) *
        crd j (p1bxLP b (p1bvQf F) (zyPS (y.1 + 1, y.2)) (zyDS (y.1 + 1, y.2)))

/-- The same in the coordinates of the second sphere. -/
def P1kwRdM (S : ℝ) (f : NN → NN → (Fin N → ℝ) → ℝ) (b : ℂ) (ξ : (p1bxPr C.δ C.h0 C.hmono N) 0)
    (F : Form E2 twoSpheres) (γ : Form E2 sphere3) : Prop :=
  ∀ᵐ y ∂cyl, zyPS (1 - y.1, -y.2) ∈ p1bxWm b → S < 1 - y.1 → ∀ i : NN,
    crd i (γ (zyPS (1 - y.1, -y.2)) (zyDS (1 - y.1, -y.2))) =
      ∑ j : NN, f i j ((ξ.1 : Fin N → ℝ) + fun k =>
          p1bxGm stdCutoff b (v3 (ξ.2 k).1) (v3 (ξ.2 k).2) y) *
        crd j (p1bxLM b (p1bvQf F) (zyPS (1 - y.1, -y.2)) (zyDS (1 - y.1, -y.2)))

variable {f : NN → NN → (Fin N → ℝ) → ℝ} (hf : ∀ i j, ContDiff ℝ ∞ (f i j))

include hC1 hf in
/-- **The neck lemma.**  Multiplication of the hat glued form by a smooth function `f(⊕_b h)` of the
glued sections, near the node, as a family of fibre maps over `(b, h)`, across `b = 0`.  The result is prescribed on the
two sides of the neck, multiplied by the cut-off `p1bxTh S`. -/
theorem p1kw_exists_neck {S : ℝ} (hS : 2 ≤ S) (hdisc : P1bx9Disc (p1bvA0 C) S) {G : Set QQ}
    (hG : IsOpen G) {b : QQ → ℂ} (hb : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G b)
    (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2) {ξ : QQ → (p1bxPr C.δ C.h0 C.hmono N) 0}
    (hξ : IsScSmooth (E := parDom V W) (F := p1bxPr C.δ C.h0 C.hmono N) G ξ)
    (hbig : ∀ q ∈ G, b q ≠ 0 → 4 ≤ glLength (b q)) :
    ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0,
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ q ∈ G, ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0), repC (F : Form E2 sphTree2.X) w.1 →
        ∀ γp γm : Form E2 sphere3, (∀ z, P1bxAt γp z) → (∀ z, P1bxAt γm z) →
          P1kwRdP C S f (b q) (ξ q) F γp → P1kwRdM C S f (b q) (ξ q) F γm →
          ∃ ν : Form E2 twoSpheres, IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν ∧
            repC (p1bvUf ν : Form E2 sphTree2.X) (T q w).1 ∧
            (∀ z ∈ p1bxWp (b q), ν (Sum.inl z) = p1bxTh S z • γp z) ∧
            ∀ z ∈ p1bxWm (b q), ν (Sum.inr z) = p1bxTh S z • γm z := by
  classical
  obtain ⟨Dn, hDn⟩ := p1bv_exists_dn C
  obtain ⟨Up, hUp⟩ := p1bv_exists_up C
  let Em := scCodRestrict (p1bv_cst_dense C) (p1bxEm C.δ C.h0 C.hmono S 0 (p1bvA0 C))
    (p1bx15_Em_mem C hdisc hS hC1 0)
  let NP : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] (N1) 0 := fun q =>
    p1kwNP C.δ C.h0 C.hmono hf (b q) (ξ q)
  let NM : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] (N1) 0 := fun q =>
    p1kwNM C.δ C.h0 C.hmono hf (b q) (ξ q)
  have hNP : P1BvFib (V := V) (W := W) G NP := p1kwNP_fib C.δ C.h0 C.hmono hf hG hb hb2 hξ
  have hNM : P1BvFib (V := V) (W := W) G NM := p1kwNM_fib C.δ C.h0 C.hmono hf hG hb hb2 hξ
  let Pm : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] ((N1).prod (N1)) 0 :=
    fun q => ((inlSc (N1) (N1)) 0).comp (NP q) + ((inrSc (N1) (N1)) 0).comp (NM q)
  have hPm : P1BvFib (V := V) (W := W) G Pm :=
    ((P1BvFib.op hG (inlSc (N1) (N1))).comp hG hNP).add hG
      ((P1BvFib.op hG (inrSc (N1) (N1))).comp hG hNM)
  let Ed := (p1bxUo C.δ C.h0 C.hmono (p1bvA0 C)).comp Dn
  refine ⟨fun q => ((Up.comp Em) 0).comp ((Pm q).comp (Ed 0)),
    (P1BvFib.op hG (Up.comp Em)).comp hG (hPm.comp hG (P1BvFib.op hG Ed)), ?_⟩
  intro q hq F w hr γp γm hγp hγm hrp hrm
  have hw := hDn F w hr
  have hbq := hb2 q hq
  set u := Us (Dn 0 w) with hu
  set om : ((N1).prod (N1)) 0 := (NP q u, NM q u) with hom
  have hPu : Pm q u = om := by
    refine Prod.ext ?_ ?_
    · exact add_zero (NP q u)
    · exact zero_add (NM q u)
  have a1 : ∀ᵐ y ∂cyl, zyPS (y.1 + 1, y.2) ∈ p1bxWp (b q) → S < y.1 + 1 → ∀ i : NN,
      crd i (γp (zyPS (y.1 + 1, y.2)) (zyDS (y.1 + 1, y.2))) = (v2 (NP q u i) : ℝ × ℝ → ℝ) y := by
    filter_upwards [hrp, p1bx11_formP C.δ C.h0 C.hmono (p1bvA0_std C) hC1 hw hbq,
      ae_all_iff.2 fun i : NN => p1kwNP_val C.δ C.h0 C.hmono hf hbq (ξ q) u i]
      with y h1 h2 h3 hW hy i
    have hlt : b q = 0 ∨ y.1 ≤ glLength (b q) / 2 + 1 := by
      refine hW.imp_right fun h => ?_
      by_contra hc
      refine h ?_
      rw [zyB_PS]
      exact isCutoff_stdCutoff.zero_of_ge (by linarith [not_le.1 hc])
    have hR : b q = 0 ∨ y.1 ≤ glLength (b q) - 1 := by
      by_cases h : b q = 0
      · exact Or.inl h
      · right; linarith [hlt.resolve_left h, hbig q hq h]
    have hy1 : (1 : ℝ) ≤ y.1 := by linarith
    refine (h1 hW hy i).trans (Eq.trans ?_ (h3 i hlt).symm)
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (h2 hy1 hR j).symm
  have a2 : ∀ᵐ y ∂cyl, zyPS (1 - y.1, -y.2) ∈ p1bxWm (b q) → S < 1 - y.1 → ∀ i : NN,
      crd i (γm (zyPS (1 - y.1, -y.2)) (zyDS (1 - y.1, -y.2))) =
        -(v2 (NM q u i) : ℝ × ℝ → ℝ) y := by
    filter_upwards [hrm, p1bx11_formM C.δ C.h0 C.hmono (p1bvA0_std C) hC1 hw hbq,
      ae_all_iff.2 fun i : NN => p1kwNM_val C.δ C.h0 C.hmono hf hbq (ξ q) u i]
      with y h1 h2 h3 hW hy i
    have hlt : b q = 0 ∨ -(glLength (b q) / 2 + 1) ≤ y.1 := by
      by_cases h : b q = 0
      · exact Or.inl h
      · right
        have h2 := hW.resolve_left h
        by_contra hc
        refine h2 ?_
        rw [zyI_PS (p1bx11_mem hbq h),
          show glLength (b q) + 2 - (1 - y.1, -y.2).1 = (glLength (b q) + y.1) + 1 by
            change glLength (b q) + 2 - (1 - y.1) = _; ring, zyB_PS]
        exact isCutoff_stdCutoff.one_of_le _ (by linarith [not_le.1 hc])
    have hR : b q = 0 ∨ 1 - glLength (b q) ≤ y.1 := by
      by_cases h : b q = 0
      · exact Or.inl h
      · right; linarith [hlt.resolve_left h, hbig q hq h]
    have hy1 : y.1 ≤ -1 := by linarith
    refine (h1 hW hy i).trans (Eq.trans ?_ (congrArg Neg.neg (h3 i hlt)).symm)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_eq_iff_eq_neg.1 (h2 hy1 hR j).symm, mul_neg]
  obtain ⟨ν, n1, n2, n3, n4⟩ := p1bxEm_exists C.δ C.h0 C.hmono 0 (p1bvA0_std C) hC1 hdisc hS om
    (p1bxWp (b q)) (p1bxWm (b q)) γp γm (fun z _ _ => hγp z) (fun z _ _ => hγm z)
    (by
      filter_upwards [(Neck.measurePreserving_shT (1 + 0) 0).quasiMeasurePreserving.ae a1]
        with p h1 hW hp k
      have e : ((Neck.shT (1 + 0) 0 p).1 + 1, (Neck.shT (1 + 0) 0 p).2) =
          (p.1, Neck.rot 0 p.2) :=
        Prod.ext (by change p.1 - (1 + 0) + 1 = p.1; ring) rfl
      rw [e, p1bx11_PS_rot, p1bx11_DS_rot, sub_zero] at h1
      exact h1 hW (by change S < p.1 - (1 + 0) + 1; linarith) k)
    (by
      filter_upwards [(measurePreserving_rfT (1 + 0) 0).quasiMeasurePreserving.ae a2]
        with p h1 hW hp k
      obtain ⟨m, hm⟩ := Neck.rot_int p.2 0
      have e : (1 - (rfT (1 + 0) 0 p).1, -(rfT (1 + 0) 0 p).2) =
          (p.1, p.2 + ((-m : ℤ) : ℝ)) :=
        Prod.ext (by change 1 - (1 + 0 - p.1) = p.1; ring)
          (by change -(Neck.rot p.2 0) = _; rw [hm]; push_cast; ring)
      rw [e, zyPS_add_int, zyDS_add_int] at h1
      exact h1 hW (by change S < 1 - (1 + 0 - p.1); linarith) k)
  refine ⟨ν, n1, hUp ν _ ?_, n3, n4⟩
  have e : (Em 0 (Pm q (Ed 0 w))).1 = p1bxEm C.δ C.h0 C.hmono S 0 (p1bvA0 C) 0 om :=
    congrArg (p1bxEm C.δ C.h0 C.hmono S 0 (p1bvA0 C) 0) hPu
  exact e ▸ n2

end Neck

end GWMemoir
