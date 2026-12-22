import GWMemoir.P1BunX1
import GWMemoir.NTPtdMod
import GWMemoir.GwIsoFibBun

/-!
# The neck pieces of a change of the domain and of the target

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).

On a neck of gluing parameter `b` let a pair of forms with values in `ℝⁿ` be read by its values
`(u_j, v_j)` on `∂_s`, `j < n`, and a pair of sections with values in `ℝᴺ` by a node pair
`(c, p, q)`.  Let `ψ_κ` be a family of maps of the neck and `F_{d,i,j} : ℝᴺ → ℝ` smooth functions.
This file gives the one-sided pieces

  `ω⁺_i = Σ_{d,j} ∂_sψ_d · ((F_{d,i,j}(c + η⁺) · g⁺_j) ∘ ψ̄_κ)`,

`η⁺`, `g⁺` the windows of the glued section and of the hat glued form for `s ≤ R(b)/2 + N'`, and the
same for the windows for `s ≥ R(b)/2 - N'`, as families in all variables, across `b = 0`.  With
`F_{0} = A`, `F_1 = A ∘ (-J₀)` this is the pull-back by `ψ_κ` of the glued form, transported by `A`
along the glued section.

## Main results

* `P1BvFib.zero`, `P1BvFib.sum`, `P1BvFib.pi`: closure properties of families of fibre maps;
* `p1bxGp`, `p1bxGm`: the glued functions in the two coordinates; `p1bxWP_ae`, `p1bxWM_ae`;
* `p1bxCP`, `p1bxCM`: the windows of a section with constants; **`p1bxCP_smooth`**,
  **`p1bxCM_smooth`**;
* **`p1bxNP`**, **`p1bxNM`**: the pieces; **`p1bxNP_fib`**, **`p1bxNM_fib`**; **`p1bxNP_val`**,
  **`p1bxNM_val`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Neck.Trans257 GWMemoir.Comp51

noncomputable section

namespace GWMemoir

/-! ## 1. Closure properties -/

section Closure

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W X Y : ScBanach} {G : Set ((parDom V W) 0)}

/-- The zero family. -/
theorem P1BvFib.zero (hG : IsOpen G) : P1BvFib (X := X) (Y := Y) G fun _ => 0 := by
  have h : P1BvFib (X := X) (Y := Y) G _ :=
    P1BvFib.op hG { lvl := fun _ => 0, incl_comm := fun m x => by simp }
  exact h

/-- **Finite sums.** -/
theorem P1BvFib.sum (hG : IsOpen G) {ι : Type} (s : Finset ι)
    {A : ι → (parDom V W) 0 → X 0 →L[ℝ] Y 0} (hA : ∀ i, P1BvFib G (A i)) :
    P1BvFib G fun u => ∑ i ∈ s, A i u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (P1BvFib.zero hG).congr hG fun u _ => (Finset.sum_empty).symm
  | insert i s hi ih =>
    exact ((hA i).add hG ih).congr hG fun u _ =>
      (Finset.sum_insert (f := fun i => A i u) hi).symm

/-- **Finite products of targets.** -/
theorem P1BvFib.pi (hG : IsOpen G) {ι : Type} [Fintype ι] {Y : ι → ScBanach}
    {A : ∀ i, (parDom V W) 0 → X 0 →L[ℝ] (Y i) 0} (hA : ∀ i, P1BvFib G (A i)) :
    P1BvFib (Y := finPiSc Y) G fun u =>
      (ContinuousLinearMap.pi fun i => A i u : X 0 →L[ℝ] (finPiSc Y) 0) := by
  choose A₁ hA₁ hAA using fun i => (hA i).ex
  refine ⟨gwIsoFib_isScSmooth_pi (P1BvFib.dom hG) fun i => (hA i).sm,
    fun p => fun i => A₁ i p, ?_, fun u hu ζ => ?_⟩
  · have h := gwIsoFib_isScSmooth_pi (F := fun i => (Y i).shift) (P1BvFib.dom hG) hA₁
    exact h
  · refine (finPiScale_toBase (fun i => (Y i).toScScale) 1 fun i => A₁ i (u, ζ)).trans ?_
    exact funext fun i => hAA i u hu ζ

end Closure

/-! ## 2. The windows as glued functions -/

section Glued

variable (β : ℝ → ℝ)

/-- **The glued function in the coordinates of the `+` side**: `β(s - R/2) f + (1 - β) τ_b g`,
`f` for `b = 0`. -/
def p1bxGp (b : ℂ) (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  if b = 0 then f x else β (x.1 - glLength b / 2) * f x +
    (1 - β (x.1 - glLength b / 2)) * g (Neck.shT (glLength b) (glTwist b) x)

/-- **The glued function in the coordinates of the `-` side**, `g` for `b = 0`. -/
def p1bxGm (b : ℂ) (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  if b = 0 then g x else β (x.1 + glLength b / 2) * f (Neck.shT (-glLength b) (-glTwist b) x) +
    (1 - β (x.1 + glLength b / 2)) * g x

variable {β} (N : ℕ) (hβ : IsCutoff β) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "ZZ" => Zs δ h0 hmono ℓ
local notation "vl0" => valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0)

/-- **The `+` window is the glued function where `s ≤ R/2 + N`.** -/
theorem p1bxWP_ae {b : ℂ} (hb : ‖b‖ < 1 / 2) (u v : (ZZ) 0) :
    ∀ᵐ x ∂cyl, (b = 0 ∨ x.1 ≤ glLength b / 2 + N) →
      (vl0 (p1byWP N hβ ℓ δ h0 hmono b 0 (u, v)) : ℝ × ℝ → ℝ) x =
        p1bxGp β b (vl0 u) (vl0 v) x := by
  by_cases h : b = 0
  · subst h
    refine Eventually.of_forall fun x _ => ?_
    rw [p1byWP_zero, p1bxGp, if_pos rfl]
  · filter_upwards [p1byWP_val N hβ ℓ δ h0 hmono (a := b) ⟨h, hb⟩ 0 u v] with x hx h1
    rw [hx (h1.resolve_left h), p1bxGp, if_neg h]

/-- **The `-` window is the glued function where `s ≥ -(R/2 + N)`.** -/
theorem p1bxWM_ae {b : ℂ} (hb : ‖b‖ < 1 / 2) (u v : (ZZ) 0) :
    ∀ᵐ x ∂cyl, (b = 0 ∨ -(glLength b / 2 + N) ≤ x.1) →
      (vl0 (p1byWM N hβ ℓ δ h0 hmono b 0 (u, v)) : ℝ × ℝ → ℝ) x =
        p1bxGm β b (vl0 u) (vl0 v) x := by
  by_cases h : b = 0
  · subst h
    refine Eventually.of_forall fun x _ => ?_
    rw [p1byWM_zero, p1bxGm, if_pos rfl]
  · filter_upwards [p1byWM_val N hβ ℓ δ h0 hmono (a := b) ⟨h, hb⟩ 0 u v] with x hx h1
    rw [hx (h1.resolve_left h), p1bxGm, if_neg h]

end Glued

/-! ## 3. The windows of a section with constants -/

section Sec

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {G : Set ((parDom V W) 0)}
  {β : ℝ → ℝ} (N' : ℕ) (hβ : IsCutoff β) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {N : ℕ}

/-- **Node pairs with values in `ℝᴺ`**: `(c, p, q)`. -/
abbrev p1bxPr (N : ℕ) : ScBanach := (ScBanach.const (Fin N → ℝ)).prod
  (finPiSc fun _ : Fin N => (Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3))

/-- **The `+` window of a node pair.** -/
def p1bxCP (b : ℂ) (ξ : (p1bxPr δ h0 hmono N) 0) : (p1bxCW δ h0 hmono N) 0 :=
  (ξ.1, fun k => p1byWP N' hβ 3 δ h0 hmono b 0 (ξ.2 k))

/-- **The `-` window of a node pair.** -/
def p1bxCM (b : ℂ) (ξ : (p1bxPr δ h0 hmono N) 0) : (p1bxCW δ h0 hmono N) 0 :=
  (ξ.1, fun k => p1byWM N' hβ 3 δ h0 hmono b 0 (ξ.2 k))

/-- A family in the class `IsScFam n` for all `n`, at sc-smooth arguments. -/
theorem p1bx_fam_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {X Y : ScBanach} (hG : IsOpen G) {B : Set P} (hB : IsOpen B)
    {T : P → ScOperator X Y} (hT : ∀ n, IsScFam n P X Y B T) {κ : (parDom V W) 0 → P}
    (hκ : IsScSmooth (F := ScBanach.const P) G κ) (hm : MapsTo κ G B)
    {f : (parDom V W) 0 → X 0} (hf : IsScSmooth G f) :
    IsScSmooth G fun q => T (κ q) 0 (f q) := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have h1 : IsScSmooth (famDom X B) (famMap T) := fun n => (hT n).isSck hB
  have hd : IsScDomain ((ScBanach.const P).prod X) (famDom X B) :=
    (relOpen_of_isOpen (hB.preimage continuous_fst)).isScDomain
  exact IsScSmooth.comp hGd hd h1 (hκ.scPair hGd hf) fun q hq => hm hq

theorem p1bxCP_smooth (hG : IsOpen G) {b : (parDom V W) 0 → ℂ}
    (hb : IsScSmooth (F := ScBanach.const ℂ) G b) (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2)
    {ξ : (parDom V W) 0 → (p1bxPr δ h0 hmono N) 0} (hξ : IsScSmooth G ξ) :
    IsScSmooth G fun q => p1bxCP N' hβ δ h0 hmono (b q) (ξ q) := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  refine (hξ.fst hGd).scPair hGd (gwIsoFib_isScSmooth_pi hGd fun k => ?_)
  refine p1bx_fam_smooth hG (isOpen_ballπ _) (p1byWP_isScFam N' hβ 3 δ h0 hmono) hb hb2 ?_
  exact IsScSmooth.comp hGd (isScDomain_univ _) ((gwIsoFib_projOp
    (fun _ : Fin N => (Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3)) k).isScSmooth (isScDomain_univ _))
    (hξ.snd hGd) (mapsTo_univ _ _)

theorem p1bxCM_smooth (hG : IsOpen G) {b : (parDom V W) 0 → ℂ}
    (hb : IsScSmooth (F := ScBanach.const ℂ) G b) (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2)
    {ξ : (parDom V W) 0 → (p1bxPr δ h0 hmono N) 0} (hξ : IsScSmooth G ξ) :
    IsScSmooth G fun q => p1bxCM N' hβ δ h0 hmono (b q) (ξ q) := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  refine (hξ.fst hGd).scPair hGd (gwIsoFib_isScSmooth_pi hGd fun k => ?_)
  refine p1bx_fam_smooth hG (isOpen_ballπ _) (p1byWM_isScFam N' hβ 3 δ h0 hmono) hb hb2 ?_
  exact IsScSmooth.comp hGd (isScDomain_univ _) ((gwIsoFib_projOp
    (fun _ : Fin N => (Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3)) k).isScSmooth (isScDomain_univ _))
    (hξ.snd hGd) (mapsTo_univ _ _)

end Sec

/-! ## 4. The pieces -/

section Piece

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {G : Set ((parDom V W) 0)}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}
  {β : ℝ → ℝ} (N' : ℕ) (hβ : IsCutoff β) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {N n : ℕ} {F : Fin 2 → Fin n → Fin n → (Fin N → ℝ) → ℝ} (hF : ∀ d i j, ContDiff ℝ ∞ (F d i j))

/-- **Pairs of forms on a neck** with values in `ℝⁿ`, read on `∂_s`. -/
abbrev p1bxNk (n : ℕ) : ScBanach :=
  finPiSc fun _ : Fin n => (Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)

/-- Forms on one side of a neck with values in `ℝⁿ`, read on `∂_s`. -/
abbrev p1bxN1 (n : ℕ) : ScBanach := finPiSc fun _ : Fin n => Zs δ h0 hmono 2

local notation "Z2" => Zs δ h0 hmono 2
local notation "Z22" => ScBanach.prod (Zs δ h0 hmono 2) (Zs δ h0 hmono 2)
local notation "NK" => p1bxNk δ h0 hmono n
local notation "v2" => valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
local notation "v3" => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)

/-- **The `+` piece** `ω⁺_i = Σ_{d,j} ∂_sψ_d · ((F_{d,i,j}(c + η⁺) g⁺_j) ∘ ψ̄_κ)`. -/
def p1bxNP (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (b : ℂ) (κ : P) (ξ : (p1bxPr δ h0 hmono N) 0) :
    (NK) 0 →L[ℝ] (p1bxN1 δ h0 hmono n) 0 :=
  ContinuousLinearMap.pi fun i => ∑ dj : Fin 2 × Fin n,
    ((p1byPl 2 δ h0 hmono Ψ dj.1 κ 0 : (Z2) 0 →L[ℝ] (Z2) 0).comp
      (p1bxMu δ h0 hmono (hF dj.1 i dj.2) (p1bxCP N' hβ δ h0 hmono b ξ))).comp
      ((p1byWP N' hβ 2 δ h0 hmono b 0 : (Z22) 0 →L[ℝ] (Z2) 0).comp
        (gwIsoFib_projOp (fun _ : Fin n => Z22) dj.2 0))

/-- **The `-` piece** `ω⁻_i = Σ_{d,j} ∂_sψ_d · ((F_{d,i,j}(c + η⁻) g⁻_j) ∘ ψ̄_κ)`. -/
def p1bxNM (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (b : ℂ) (κ : P) (ξ : (p1bxPr δ h0 hmono N) 0) :
    (NK) 0 →L[ℝ] (p1bxN1 δ h0 hmono n) 0 :=
  ContinuousLinearMap.pi fun i => ∑ dj : Fin 2 × Fin n,
    ((p1byPl 2 δ h0 hmono Ψ dj.1 κ 0 : (Z2) 0 →L[ℝ] (Z2) 0).comp
      (p1bxMu δ h0 hmono (hF dj.1 i dj.2) (p1bxCM N' hβ δ h0 hmono b ξ))).comp
      ((p1byWM N' hβ 2 δ h0 hmono b 0 : (Z22) 0 →L[ℝ] (Z2) 0).comp
        (gwIsoFib_projOp (fun _ : Fin n => Z22) dj.2 0))

/-- **The `+` piece is sc-smooth in all variables with its `[1]`-part**, across `b = 0`. -/
theorem p1bxNP_fib (hG : IsOpen G) (h : c51_MapHyp B Ψ) {b : (parDom V W) 0 → ℂ}
    (hb : IsScSmooth (F := ScBanach.const ℂ) G b) (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2)
    {κ : (parDom V W) 0 → P} (hκ : IsScSmooth (F := ScBanach.const P) G κ) (hm : MapsTo κ G B)
    {ξ : (parDom V W) 0 → (p1bxPr δ h0 hmono N) 0} (hξ : IsScSmooth G ξ) :
    P1BvFib (X := NK) (Y := p1bxN1 δ h0 hmono n) G fun q =>
      p1bxNP N' hβ δ h0 hmono hF Ψ (b q) (κ q) (ξ q) := by
  refine P1BvFib.pi hG fun i => P1BvFib.sum hG _ fun dj => ?_
  refine P1BvFib.comp hG (P1BvFib.comp hG ?_ ?_) (P1BvFib.comp hG ?_ (P1BvFib.op hG _))
  · exact p1by_fib_par hG h.isOpen (p1byPl_isScFam 2 δ h0 hmono h dj.1) hκ hm
  · exact p1bxMu_fib δ h0 hmono (hF dj.1 i dj.2) hG (p1bxCP_smooth N' hβ δ h0 hmono hG hb hb2 hξ)
  · exact p1by_fib_par hG (isOpen_ballπ _) (p1byWP_isScFam N' hβ 2 δ h0 hmono) hb hb2

/-- **The `-` piece is sc-smooth in all variables with its `[1]`-part**, across `b = 0`. -/
theorem p1bxNM_fib (hG : IsOpen G) (h : c51_MapHyp B Ψ) {b : (parDom V W) 0 → ℂ}
    (hb : IsScSmooth (F := ScBanach.const ℂ) G b) (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2)
    {κ : (parDom V W) 0 → P} (hκ : IsScSmooth (F := ScBanach.const P) G κ) (hm : MapsTo κ G B)
    {ξ : (parDom V W) 0 → (p1bxPr δ h0 hmono N) 0} (hξ : IsScSmooth G ξ) :
    P1BvFib (X := NK) (Y := p1bxN1 δ h0 hmono n) G fun q =>
      p1bxNM N' hβ δ h0 hmono hF Ψ (b q) (κ q) (ξ q) := by
  refine P1BvFib.pi hG fun i => P1BvFib.sum hG _ fun dj => ?_
  refine P1BvFib.comp hG (P1BvFib.comp hG ?_ ?_) (P1BvFib.comp hG ?_ (P1BvFib.op hG _))
  · exact p1by_fib_par hG h.isOpen (p1byPl_isScFam 2 δ h0 hmono h dj.1) hκ hm
  · exact p1bxMu_fib δ h0 hmono (hF dj.1 i dj.2) hG (p1bxCM_smooth N' hβ δ h0 hmono hG hb hb2 hξ)
  · exact p1by_fib_par hG (isOpen_ballπ _) (p1byWM_isScFam N' hβ 2 δ h0 hmono) hb hb2

/-- The value of a finite sum. -/
lemma p1bx_val_sum {ι : Type} (s : Finset ι) (f : ι → (Z2) 0) :
    (v2 (∑ i ∈ s, f i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ i ∈ s, (v2 (f i) : ℝ × ℝ → ℝ) x := by
  have e : v2 (∑ i ∈ s, f i) = ∑ i ∈ s, v2 (f i) := map_sum v2 f s
  rw [e]
  refine (Lp.coeFn_finsetSum s fun i => v2 (f i)).trans (Eventually.of_forall fun x => ?_)
  simp

/-- **The values of the `+` piece**, where `ψ_κ(x)` lies in `s ≤ R(b)/2 + N'`. -/
theorem p1bxNP_val (h : c51_MapHyp B Ψ) {b : ℂ} (hb : ‖b‖ < 1 / 2) {κ : P} (hκ : κ ∈ B)
    (ξ : (p1bxPr δ h0 hmono N) 0) (w : (NK) 0) (i : Fin n) :
    ∀ᵐ x ∂cyl, (b = 0 ∨ (c51_bar (fun y => Ψ (κ, y)) x).1 ≤ glLength b / 2 + N') →
      (v2 (p1bxNP N' hβ δ h0 hmono hF Ψ b κ ξ w i) : ℝ × ℝ → ℝ) x =
        ∑ dj : Fin 2 × Fin n, p1byDs Ψ dj.1 (κ, x) *
          (F dj.1 i dj.2 ((ξ.1 : Fin N → ℝ) + fun k =>
              p1bxGp β b (v3 (ξ.2 k).1) (v3 (ξ.2 k).2) (c51_bar (fun y => Ψ (κ, y)) x)) *
            p1bxGp β b (v2 (w dj.2).1) (v2 (w dj.2).2) (c51_bar (fun y => Ψ (κ, y)) x)) := by
  have hq := p1by_quasi h hκ
  have e : p1bxNP N' hβ δ h0 hmono hF Ψ b κ ξ w i = ∑ dj : Fin 2 × Fin n,
      (p1byPl 2 δ h0 hmono Ψ dj.1 κ 0 (p1bxMu δ h0 hmono (hF dj.1 i dj.2)
        (p1bxCP N' hβ δ h0 hmono b ξ) (p1byWP N' hβ 2 δ h0 hmono b 0 (w dj.2))) : (Z2) 0) := by
    change (∑ dj : Fin 2 × Fin n, ((p1byPl 2 δ h0 hmono Ψ dj.1 κ 0 : (Z2) 0 →L[ℝ] (Z2) 0).comp
      (p1bxMu δ h0 hmono (hF dj.1 i dj.2) (p1bxCP N' hβ δ h0 hmono b ξ))).comp
      ((p1byWP N' hβ 2 δ h0 hmono b 0 : (Z22) 0 →L[ℝ] (Z2) 0).comp
        (gwIsoFib_projOp (fun _ : Fin n => Z22) dj.2 0))) w = _
    rw [_root_.sum_apply]
    rfl
  rw [e]
  filter_upwards [p1bx_val_sum δ h0 hmono Finset.univ fun dj : Fin 2 × Fin n =>
      (p1byPl 2 δ h0 hmono Ψ dj.1 κ 0 (p1bxMu δ h0 hmono (hF dj.1 i dj.2)
        (p1bxCP N' hβ δ h0 hmono b ξ) (p1byWP N' hβ 2 δ h0 hmono b 0 (w dj.2))) : (Z2) 0),
    ae_all_iff.2 fun dj : Fin 2 × Fin n => p1byPl_val 2 δ h0 hmono h dj.1 hκ 0
      (p1bxMu δ h0 hmono (hF dj.1 i dj.2)
        (p1bxCP N' hβ δ h0 hmono b ξ) (p1byWP N' hβ 2 δ h0 hmono b 0 (w dj.2))),
    ae_all_iff.2 fun dj : Fin 2 × Fin n => hq.ae (p1bxMu_val δ h0 hmono (hF dj.1 i dj.2)
        (p1bxCP N' hβ δ h0 hmono b ξ) (p1byWP N' hβ 2 δ h0 hmono b 0 (w dj.2))),
    ae_all_iff.2 fun j : Fin n => hq.ae (p1bxWP_ae N' hβ 2 δ h0 hmono hb (w j).1 (w j).2),
    ae_all_iff.2 fun k : Fin N => hq.ae (p1bxWP_ae N' hβ 3 δ h0 hmono hb (ξ.2 k).1 (ξ.2 k).2)]
    with x h1 h2 h3 h4 h5 hx
  refine h1.trans (Finset.sum_congr rfl fun dj _ => ?_)
  refine (h2 dj).trans (congrArg (p1byDs Ψ dj.1 (κ, x) * ·) ((h3 dj).trans ?_))
  refine congrArg₂ (· * ·) (congrArg (F dj.1 i dj.2) (congrArg ((ξ.1 : Fin N → ℝ) + ·)
    (funext fun k => h5 k hx))) (h4 dj.2 hx)

/-- **The values of the `-` piece**, where `ψ_κ(x)` lies in `s ≥ -(R(b)/2 + N')`. -/
theorem p1bxNM_val (h : c51_MapHyp B Ψ) {b : ℂ} (hb : ‖b‖ < 1 / 2) {κ : P} (hκ : κ ∈ B)
    (ξ : (p1bxPr δ h0 hmono N) 0) (w : (NK) 0) (i : Fin n) :
    ∀ᵐ x ∂cyl, (b = 0 ∨ -(glLength b / 2 + N') ≤ (c51_bar (fun y => Ψ (κ, y)) x).1) →
      (v2 (p1bxNM N' hβ δ h0 hmono hF Ψ b κ ξ w i) : ℝ × ℝ → ℝ) x =
        ∑ dj : Fin 2 × Fin n, p1byDs Ψ dj.1 (κ, x) *
          (F dj.1 i dj.2 ((ξ.1 : Fin N → ℝ) + fun k =>
              p1bxGm β b (v3 (ξ.2 k).1) (v3 (ξ.2 k).2) (c51_bar (fun y => Ψ (κ, y)) x)) *
            p1bxGm β b (v2 (w dj.2).1) (v2 (w dj.2).2) (c51_bar (fun y => Ψ (κ, y)) x)) := by
  have hq := p1by_quasi h hκ
  have e : p1bxNM N' hβ δ h0 hmono hF Ψ b κ ξ w i = ∑ dj : Fin 2 × Fin n,
      (p1byPl 2 δ h0 hmono Ψ dj.1 κ 0 (p1bxMu δ h0 hmono (hF dj.1 i dj.2)
        (p1bxCM N' hβ δ h0 hmono b ξ) (p1byWM N' hβ 2 δ h0 hmono b 0 (w dj.2))) : (Z2) 0) := by
    change (∑ dj : Fin 2 × Fin n, ((p1byPl 2 δ h0 hmono Ψ dj.1 κ 0 : (Z2) 0 →L[ℝ] (Z2) 0).comp
      (p1bxMu δ h0 hmono (hF dj.1 i dj.2) (p1bxCM N' hβ δ h0 hmono b ξ))).comp
      ((p1byWM N' hβ 2 δ h0 hmono b 0 : (Z22) 0 →L[ℝ] (Z2) 0).comp
        (gwIsoFib_projOp (fun _ : Fin n => Z22) dj.2 0))) w = _
    rw [_root_.sum_apply]
    rfl
  rw [e]
  filter_upwards [p1bx_val_sum δ h0 hmono Finset.univ fun dj : Fin 2 × Fin n =>
      (p1byPl 2 δ h0 hmono Ψ dj.1 κ 0 (p1bxMu δ h0 hmono (hF dj.1 i dj.2)
        (p1bxCM N' hβ δ h0 hmono b ξ) (p1byWM N' hβ 2 δ h0 hmono b 0 (w dj.2))) : (Z2) 0),
    ae_all_iff.2 fun dj : Fin 2 × Fin n => p1byPl_val 2 δ h0 hmono h dj.1 hκ 0
      (p1bxMu δ h0 hmono (hF dj.1 i dj.2)
        (p1bxCM N' hβ δ h0 hmono b ξ) (p1byWM N' hβ 2 δ h0 hmono b 0 (w dj.2))),
    ae_all_iff.2 fun dj : Fin 2 × Fin n => hq.ae (p1bxMu_val δ h0 hmono (hF dj.1 i dj.2)
        (p1bxCM N' hβ δ h0 hmono b ξ) (p1byWM N' hβ 2 δ h0 hmono b 0 (w dj.2))),
    ae_all_iff.2 fun j : Fin n => hq.ae (p1bxWM_ae N' hβ 2 δ h0 hmono hb (w j).1 (w j).2),
    ae_all_iff.2 fun k : Fin N => hq.ae (p1bxWM_ae N' hβ 3 δ h0 hmono hb (ξ.2 k).1 (ξ.2 k).2)]
    with x h1 h2 h3 h4 h5 hx
  refine h1.trans (Finset.sum_congr rfl fun dj _ => ?_)
  refine (h2 dj).trans (congrArg (p1byDs Ψ dj.1 (κ, x) * ·) ((h3 dj).trans ?_))
  refine congrArg₂ (· * ·) (congrArg (F dj.1 i dj.2) (congrArg ((ξ.1 : Fin N → ℝ) + ·)
    (funext fun k => h5 k hx))) (h4 dj.2 hx)

end Piece

end GWMemoir
