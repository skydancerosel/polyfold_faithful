import SFT.Orbit.ParamCompositionOpen

/-!
# Composition with parameters: the statements used, and the special cases

Fish–Hofer, Notes II, Lemma C.1, Lemma 3.50, Lemma 3.51, (3.41); blueprint 3.11, and the products of
14.6 and 15.4.

`P` is a finite-dimensional normed space, `ι`, `κ` finite sets (`N = |ι|`, `M = |κ|`), `I ⊆ ℝ`
measurable, `δ` strictly increasing with `δ₀ ≥ 0`, `ℓ ≥ 2`; `E = scRestrOff ℓ δ I` is the scale
`E_m = H^{ℓ+m,δ_m}(I × S¹)`, with `scHalfPosOff`, `scHalfNegOff` for `I = (0,∞)`, `(-∞,0)`.
A single space `H^{m,τ}(I × S¹)`, `m ≥ 2`, `τ ≥ 0`, is the level `0` for `ℓ = m`, `δ₀ = τ`.
For the full cylinder `ℝ × S¹` use `SobModel.full` in `SobModel.isScSmooth_compSc`,
`SobModel.isScSmooth_compOnSc`, `SobModel.isScSmooth_mulSc`, which hold for every `SobModel`.

* **`composition_restr`**: `(p, h) ↦ Ψ(p, t, h(s, t))`, `P ⊕ E^ι → E^κ`, is `C^∞` on every level and
  sc-smooth, for `Ψ` smooth with `Ψ(p, t, 0) = 0`.
* **`composition_restr_open`**: the same for `p` in an open set `O ⊆ P`, `Ψ` defined for `p ∈ O`.
* **`product_restr_zero`, `product_restr_one`**: `(p, h, ξ) ↦ A(p, t, h) ξ` for `h ∈ H^{3,δ}`,
  `ξ ∈ F_m = H^{2+m+i,δ_{m+i}}`, `i = 0, 1`.
* The special cases of blueprint 3.11:
  `nem_mul` (i) `B(p, t) z`; `nem_path` (ii), (iv) `φ(γ(kt+m) + z) - φ(γ(kt+m))`, for `φ`
  the components of a map or of an almost complex structure `J`; `nem_strip` (iii) `L(kt+d, z) z`.
  The phases `m`, `d` are real numbers; the functions are `1`-periodic in them (`path_phase`), so
  they are functions of the class in `S¹`.
  `J_mul_zero`, `J_mul_one`: `(m, h, ξ) ↦ J(γ(kt+m) + h) ξ` on both bundle filtrations.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

/-! ## 1. The statements on `I × S¹` -/

section Restr

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (I : Set ℝ)
  (hI : MeasurableSet I)

/-- **Blueprint 3.11** (Notes II, Lemma C.1, (3.41)): for `ℓ ≥ 2` and `Ψ` smooth with `Ψ(p, t, 0) = 0`,
the map `N(p, h) = Ψ(p, t, h(s, t))` is sc-smooth from `P ⊕ E^ι` to `E^κ`, `E_m = H^{ℓ+m,δ_m}(I × S¹)`,
and it is `C^∞` on every level. -/
theorem composition_restr (hℓ : 2 ≤ ℓ) {Ψ : κ → P × ℝ × (ι → ℝ) → ℝ} (hΨ : ∀ j, Nem (Ψ j)) :
    ∃ N : ((ScBanach.const P).prod (finPiSc fun _ : ι => Neck.scRestrOff ℓ δ h0 hmono I hI)) 0 →
        (finPiSc fun _ : κ => Neck.scRestrOff ℓ δ h0 hmono I hI) 0,
      IsScSmooth univ N ∧ (∀ m, ContDiff ℝ ∞ (levelMap N m)) ∧
      ∀ (p : P) (h : ι → Neck.scRestrOff ℓ δ h0 hmono I hI 0) (j : κ), ∀ᵐ y ∂cyl, y.1 ∈ I →
        (SobModel.restr ℓ δ h0 hmono I hI).fn (m := 0) (N (p, h) j) y =
          Ψ j (p, y.2, fun i => (SobModel.restr ℓ δ h0 hmono I hI).fn (m := 0) (h i) y) := by
  have hk : ∀ m, 2 ≤ (SobModel.restr ℓ δ h0 hmono I hI).k m := fun m =>
    show 2 ≤ ℓ + m by omega
  exact ⟨_, SobModel.isScSmooth_compSc _ hΨ hk, SobModel.contDiff_levelMap_compSc _ hΨ hk,
    SobModel.fn_compSc _ hΨ hk⟩

/-- **Blueprint 3.11 with an open parameter set** `O ⊆ P`. -/
theorem composition_restr_open (hℓ : 2 ≤ ℓ) {O : Set P} (hO : IsOpen O)
    {Ψ : κ → P × ℝ × (ι → ℝ) → ℝ} (hs : ∀ j, ContDiffOn ℝ ∞ (Ψ j) (O ×ˢ univ))
    (hp : ∀ j, ∀ p ∈ O, ∀ t z, Ψ j (p, t + 1, z) = Ψ j (p, t, z))
    (hz : ∀ j, ∀ p ∈ O, ∀ t, Ψ j (p, t, 0) = 0) :
    ∃ N : ((ScBanach.const P).prod (finPiSc fun _ : ι => Neck.scRestrOff ℓ δ h0 hmono I hI)) 0 →
        (finPiSc fun _ : κ => Neck.scRestrOff ℓ δ h0 hmono I hI) 0,
      IsScSmooth (O ×ˢ univ) N ∧
      (∀ m, ContDiffOn ℝ ∞ (levelMap N m) (O ×ˢ univ)) ∧
      ∀ p ∈ O, ∀ (h : ι → Neck.scRestrOff ℓ δ h0 hmono I hI 0) (j : κ), ∀ᵐ y ∂cyl, y.1 ∈ I →
        (SobModel.restr ℓ δ h0 hmono I hI).fn (m := 0) (N (p, h) j) y =
          Ψ j (p, y.2, fun i => (SobModel.restr ℓ δ h0 hmono I hI).fn (m := 0) (h i) y) := by
  -- one more component keeps the domain equal to `O × E^ι` also for `κ = ∅`
  set M := SobModel.restr ℓ δ h0 hmono I hI
  have hk : ∀ m, 2 ≤ M.k m := fun m => show 2 ≤ ℓ + m by omega
  set Ψ' : Option κ → P × ℝ × (ι → ℝ) → ℝ := fun o => o.elim (fun _ => 0) Ψ
  have hΨ : ∀ o, NemOn (O ×ˢ univ) (Ψ' o) := by
    intro o
    refine ⟨hO.prod isOpen_univ, fun p t z => by simp only [mem_prod, mem_univ, and_true], ?_, ?_, ?_⟩
    · cases o with
      | none => exact contDiffOn_const
      | some j => exact hs j
    · intro p t z h
      cases o with
      | none => rfl
      | some j => exact hp j p h.1 t z
    · intro p t h
      cases o with
      | none => rfl
      | some j => exact hz j p h.1 t
  have hadm : M.admSc (ι := ι) (fun _ : Option κ => O ×ˢ univ) = O ×ˢ univ := by
    ext x
    refine ⟨fun h => ?_, fun h o => ?_⟩
    · exact (M.adm_prod (ι := ι) hO 0).subset (h none)
    · exact (M.adm_prod (ι := ι) hO 0).superset h
  have hlvl : ∀ m, ((ScBanach.const P).prod
      (finPiSc fun _ : ι => Neck.scRestrOff ℓ δ h0 hmono I hI)).lvlSet (O ×ˢ univ) m =
        O ×ˢ univ := by
    intro m
    ext x
    change ((ScBanach.const P).prod _).toBase m x ∈ O ×ˢ univ ↔ _
    rw [SobModel.prod_pi_toBase]
    exact Iff.rfl
  have h1 := M.contDiffOn_levelMap_compOnSc hΨ hk
  rw [hadm] at h1
  simp only [hlvl] at h1
  have e : ∀ (m : ℕ) (x : P × (ι → Neck.scRestrOff ℓ δ h0 hmono I hI m)), x.1 ∈ O →
      (finPiSc fun _ : κ => Neck.scRestrOff ℓ δ h0 hmono I hI).toBase m
        (fun j => M.compOn (Ψ j) m x) = fun j => M.compOnSc Ψ' (((ScBanach.const P).prod
          (finPiSc fun _ : ι => Neck.scRestrOff ℓ δ h0 hmono I hI)).toBase m x) (some j) := by
    intro m x hx
    have hx' : x ∈ ((ScBanach.const P).prod (finPiSc fun _ : ι =>
        Neck.scRestrOff ℓ δ h0 hmono I hI)).lvlSet
          (M.admSc (ι := ι) (fun _ : Option κ => O ×ˢ univ)) m := by
      rw [hadm, hlvl]; exact ⟨hx, mem_univ _⟩
    have h2 := M.toBase_compOn hΨ hk m x hx'
    have h3 := (finPiScale_toBase (fun _ : Option κ =>
      (Neck.scRestrOff ℓ δ h0 hmono I hI).toScScale) m (fun o => M.compOn (Ψ' o) m x)).symm.trans h2
    refine (finPiScale_toBase (fun _ : κ =>
      (Neck.scRestrOff ℓ δ h0 hmono I hI).toScScale) m _).trans (funext fun j => ?_)
    exact congrFun h3 (some j)
  have h4 : ∀ m, ContDiffOn ℝ ∞ (levelMap (E := (ScBanach.const P).prod
      (finPiSc fun _ : ι => Neck.scRestrOff ℓ δ h0 hmono I hI))
      (F := finPiSc fun _ : κ => Neck.scRestrOff ℓ δ h0 hmono I hI)
      (fun x => fun j => M.compOnSc Ψ' x (some j)) m) (O ×ˢ univ) := by
    intro m
    have h5 : ContDiffOn ℝ ∞ (fun x : P × (ι → Neck.scRestrOff ℓ δ h0 hmono I hI m) =>
        fun j => M.compOn (Ψ j) m x) (O ×ˢ univ) :=
      contDiffOn_pi.2 fun j => by
        have h6 := M.contDiffOn_compOn (hΨ (some j)) (hk m)
        rwa [M.adm_prod hO] at h6
    exact h5.congr fun x hx => levelMap_eq_of_toBase_eq (e m x hx.1)
  have hdom : IsScDomain ((ScBanach.const P).prod
      (finPiSc fun _ : ι => Neck.scRestrOff ℓ δ h0 hmono I hI)) (O ×ˢ univ) :=
    isScDomain_of_isOpen (hO.prod isOpen_univ)
  refine ⟨fun x => fun j => M.compOnSc Ψ' x (some j), ?_, h4, fun p hpO h j => ?_⟩
  · refine IsScSmooth.of_contDiffOn_levels hdom (fun m x hx => ⟨_, e m x ?_⟩) fun m => ?_
    · rw [hlvl] at hx; exact hx.1
    · rw [hlvl]; exact h4 m
  · refine M.fn_compOn (hΨ (some j)) (hk 0) (x := (p, h)) ?_
    rw [M.adm_prod hO]
    exact ⟨hpO, mem_univ _⟩

end Restr

/-! ## 2. The products for the two bundle filtrations -/

section Products

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (I : Set ℝ) (hI : MeasurableSet I)
  {A : κ' → κ → P × ℝ × (ι → ℝ) → ℝ}

/-- **The filtration `i = 0`** (blueprint 14.6, 15.4): for smooth matrix-valued `A(p, t, z)`, `1`-periodic
in `t`, the map `(p, h, ξ) ↦ A(p, t, h) ξ` is sc-smooth from `P ⊕ E^ι ⊕ F^κ` to `F^κ'`, where
`E_m = H^{3+m,δ_m}(I × S¹)`, `F_m = H^{2+m,δ_m}(I × S¹)`, and `C^∞` on every level. -/
theorem product_restr_zero (hA : ∀ i j, SmT (A i j)) :
    ∃ N : (SobModel.mulDom P ι κ (Neck.scRestrOff 3 δ h0 hmono I hI)
        (Neck.scRestrOff 2 δ h0 hmono I hI)) 0 →
        (finPiSc fun _ : κ' => Neck.scRestrOff 2 δ h0 hmono I hI) 0,
      IsScSmooth univ N ∧ (∀ m, ContDiff ℝ ∞ (levelMap N m)) ∧
      ∀ (p : P) (h : ι → Neck.scRestrOff 3 δ h0 hmono I hI 0)
        (ξ : κ → Neck.scRestrOff 2 δ h0 hmono I hI 0) (i : κ'), ∀ᵐ y ∂cyl, y.1 ∈ I →
        (SobModel.restr 2 δ h0 hmono I hI).fn (m := 0) (N (p, h, ξ) i) y =
          ∑ j, A i j (p, y.2, fun l => (SobModel.restr 3 δ h0 hmono I hI).fn (m := 0) (h l) y) *
            (SobModel.restr 2 δ h0 hmono I hI).fn (m := 0) (ξ j) y := by
  set M := SobModel.restr 3 δ h0 hmono I hI
  set N := SobModel.restr 2 δ h0 hmono I hI
  have h1 : ∀ m, 3 ≤ M.k m := fun m => show 3 ≤ 3 + m by omega
  have h2 : ∀ m, 2 ≤ N.k m := fun m => show 2 ≤ 2 + m by omega
  have h3 : ∀ m, N.k m ≤ M.k m := fun m => show 2 + m ≤ 3 + m by omega
  exact ⟨_, M.isScSmooth_mulSc N hA h1 h2 h3, M.contDiff_levelMap_mulSc N hA h1 h2 h3,
    M.fn_mulSc N hA h1 h2 h3⟩

/-- **The filtration `i = 1`**: the same with `F¹`, `(F¹)_m = H^{2+m+1,δ_{m+1}}(I × S¹)`. -/
theorem product_restr_one (hA : ∀ i j, SmT (A i j)) :
    ∃ N : (SobModel.mulDom P ι κ (Neck.scRestrOff 3 δ h0 hmono I hI)
        (Neck.scRestrOff 2 δ h0 hmono I hI).shift) 0 →
        (finPiSc fun _ : κ' => (Neck.scRestrOff 2 δ h0 hmono I hI).shift) 0,
      IsScSmooth univ N ∧ (∀ m, ContDiff ℝ ∞ (levelMap N m)) ∧
      ∀ (p : P) (h : ι → Neck.scRestrOff 3 δ h0 hmono I hI 0)
        (ξ : κ → (Neck.scRestrOff 2 δ h0 hmono I hI).shift 0) (i : κ'), ∀ᵐ y ∂cyl, y.1 ∈ I →
        (SobModel.restr 2 δ h0 hmono I hI).shift.fn (m := 0) (N (p, h, ξ) i) y =
          ∑ j, A i j (p, y.2, fun l => (SobModel.restr 3 δ h0 hmono I hI).fn (m := 0) (h l) y) *
            (SobModel.restr 2 δ h0 hmono I hI).shift.fn (m := 0) (ξ j) y := by
  set M := SobModel.restr 3 δ h0 hmono I hI
  set N := (SobModel.restr 2 δ h0 hmono I hI).shift
  have h1 : ∀ m, 3 ≤ M.k m := fun m => show 3 ≤ 3 + m by omega
  have h2 : ∀ m, 2 ≤ N.k m := fun m => show 2 ≤ 2 + (m + 1) by omega
  have h3 : ∀ m, N.k m ≤ M.k m := fun m => show 2 + (m + 1) ≤ 3 + m by omega
  exact ⟨_, M.isScSmooth_mulSc N hA h1 h2 h3, M.contDiff_levelMap_mulSc N hA h1 h2 h3,
    M.fn_mulSc N hA h1 h2 h3⟩

end Products

/-! ## 3. The special cases -/

/-- **(i)** `Ψ(p, t, z) = B(p, t) z`, a row of a matrix-valued `B` (Notes II, Lemma 3.50). -/
theorem nem_mul {B : ι → P × ℝ → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hp : ∀ i p t, B i (p, t + 1) = B i (p, t)) :
    Nem fun x : P × ℝ × (ι → ℝ) => ∑ i, B i (x.1, x.2.1) * x.2.2 i where
  smooth := ContDiff.sum fun i _ => ((hB i).comp (by fun_prop)).mul (by fun_prop)
  periodic p t z := by simp only [hp]
  zero p t := by simp

/-- `Ψ(p, t, z) = φ(p, w(p, t) + z) - φ(p, w(p, t))` for a smooth family of loops `w(p, ·)`. -/
theorem nem_diff {φ : P × (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {w : P × ℝ → ι → ℝ}
    (hw : ContDiff ℝ ∞ w) (hp : ∀ p t, w (p, t + 1) = w (p, t)) :
    Nem fun x : P × ℝ × (ι → ℝ) =>
      φ (x.1, w (x.1, x.2.1) + x.2.2) - φ (x.1, w (x.1, x.2.1)) where
  smooth := by
    have h1 : ContDiff ℝ ∞ fun x : P × ℝ × (ι → ℝ) => w (x.1, x.2.1) := hw.comp (by fun_prop)
    exact (hφ.comp (contDiff_fst.prodMk (h1.add (by fun_prop)))).sub
      (hφ.comp (contDiff_fst.prodMk h1))
  periodic p t z := by simp only [hp]
  zero p t := by simp

lemma periodic_path {X : Type} {γ : ℝ → X} (hγ : Function.Periodic γ 1) (k : ℤ) (t m : ℝ) :
    γ (k * (t + 1) + m) = γ (k * t + m) := by
  have h := hγ.int_mul k (k * t + m)
  rw [mul_one] at h
  rw [← h]; congr 1; ring

/-- The path `t ↦ γ(kt + m)` depends on `m` modulo `1` only. -/
lemma path_phase {X : Type} {γ : ℝ → X} (hγ : Function.Periodic γ 1) (k : ℤ) (t m : ℝ) :
    γ (k * t + (m + 1)) = γ (k * t + m) := by
  rw [← add_assoc]; exact hγ _

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- **(ii), (iv)** `Ψ((c, m), t, z) = φ(c, γ(kt + m) + z) - φ(c, γ(kt + m))`, `γ : S¹ → ℝ^ι` smooth,
`k ∈ ℤ`.  For `φ` the components of a smooth map this is the case (ii) (functoriality), for the
components of an almost complex structure `J` the case (iv). -/
theorem nem_path {φ : C × (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {γ : ℝ → ι → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hp : Function.Periodic γ 1) (k : ℤ) :
    Nem fun x : (C × ℝ) × ℝ × (ι → ℝ) =>
      φ (x.1.1, γ (k * x.2.1 + x.1.2) + x.2.2) - φ (x.1.1, γ (k * x.2.1 + x.1.2)) :=
  nem_diff (P := C × ℝ) (φ := fun y => φ (y.1.1, y.2)) (w := fun y => γ (k * y.2 + y.1.2))
    (hφ.comp (by fun_prop)) (hγ.comp (by fun_prop)) fun p t => periodic_path hp k t p.2

/-- **(iii)** `Ψ(d, t, z) = L(kt + d, z) z`, a row of a matrix-valued `L : S¹ × ℝ^ι → L(ℝ^ι, ℝ^κ)`
(Notes II, Lemma 3.51). -/
theorem nem_strip {L : ι → ℝ × (ι → ℝ) → ℝ} (hL : ∀ i, ContDiff ℝ ∞ (L i))
    (hp : ∀ i τ z, L i (τ + 1, z) = L i (τ, z)) (k : ℤ) :
    Nem fun x : ℝ × ℝ × (ι → ℝ) => ∑ i, L i (k * x.2.1 + x.1, x.2.2) * x.2.2 i where
  smooth := ContDiff.sum fun i _ => ((hL i).comp (by fun_prop)).mul (by fun_prop)
  periodic p t z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : Function.Periodic (fun τ => L i (τ, z)) 1 := fun τ => hp i τ z
    exact congrArg (· * z i) (periodic_path h k t p)
  zero p t := by simp

/-- `(m, t, z) ↦ J(γ(kt + m) + z)` is smooth and `1`-periodic in `t`. -/
theorem smT_path {J : (ι → ℝ) → ℝ} (hJ : ContDiff ℝ ∞ J) {γ : ℝ → ι → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hp : Function.Periodic γ 1) (k : ℤ) :
    SmT fun x : ℝ × ℝ × (ι → ℝ) => J (γ (k * x.2.1 + x.1) + x.2.2) where
  smooth := hJ.comp ((hγ.comp (by fun_prop)).add (by fun_prop))
  periodic p t z := by simp only [periodic_path hp k t p]

section J

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (I : Set ℝ) (hI : MeasurableSet I)
  {J : ι → ι → (ι → ℝ) → ℝ} (hJ : ∀ i j, ContDiff ℝ ∞ (J i j)) {γ : ℝ → ι → ℝ}
  (hγ : ContDiff ℝ ∞ γ) (hp : Function.Periodic γ 1) (k : ℤ)

include hJ hγ hp

/-- `(m, h, ξ) ↦ J(γ(kt + m) + h) ξ` for `h ∈ H^{3+m,δ_m}`, `ξ ∈ H^{2+m,δ_m}` on `I × S¹`. -/
theorem J_mul_zero :
    ∃ N : (SobModel.mulDom ℝ ι ι (Neck.scRestrOff 3 δ h0 hmono I hI)
        (Neck.scRestrOff 2 δ h0 hmono I hI)) 0 →
        (finPiSc fun _ : ι => Neck.scRestrOff 2 δ h0 hmono I hI) 0,
      IsScSmooth univ N ∧ (∀ m, ContDiff ℝ ∞ (levelMap N m)) ∧
      ∀ (m : ℝ) (h : ι → Neck.scRestrOff 3 δ h0 hmono I hI 0)
        (ξ : ι → Neck.scRestrOff 2 δ h0 hmono I hI 0) (i : ι), ∀ᵐ y ∂cyl, y.1 ∈ I →
        (SobModel.restr 2 δ h0 hmono I hI).fn (m := 0) (N (m, h, ξ) i) y =
          ∑ j, J i j (γ (k * y.2 + m) +
            fun l => (SobModel.restr 3 δ h0 hmono I hI).fn (m := 0) (h l) y) *
              (SobModel.restr 2 δ h0 hmono I hI).fn (m := 0) (ξ j) y :=
  product_restr_zero δ h0 hmono I hI fun i j => smT_path (hJ i j) hγ hp k

/-- The same for `ξ ∈ H^{2+m+1,δ_{m+1}}`. -/
theorem J_mul_one :
    ∃ N : (SobModel.mulDom ℝ ι ι (Neck.scRestrOff 3 δ h0 hmono I hI)
        (Neck.scRestrOff 2 δ h0 hmono I hI).shift) 0 →
        (finPiSc fun _ : ι => (Neck.scRestrOff 2 δ h0 hmono I hI).shift) 0,
      IsScSmooth univ N ∧ (∀ m, ContDiff ℝ ∞ (levelMap N m)) ∧
      ∀ (m : ℝ) (h : ι → Neck.scRestrOff 3 δ h0 hmono I hI 0)
        (ξ : ι → (Neck.scRestrOff 2 δ h0 hmono I hI).shift 0) (i : ι), ∀ᵐ y ∂cyl, y.1 ∈ I →
        (SobModel.restr 2 δ h0 hmono I hI).shift.fn (m := 0) (N (m, h, ξ) i) y =
          ∑ j, J i j (γ (k * y.2 + m) +
            fun l => (SobModel.restr 3 δ h0 hmono I hI).fn (m := 0) (h l) y) *
              (SobModel.restr 2 δ h0 hmono I hI).shift.fn (m := 0) (ξ j) y :=
  product_restr_one δ h0 hmono I hI fun i j => smT_path (hJ i j) hγ hp k

end J

/-! ## 4. Witnesses -/

/-- The class `Nem` contains a function depending on `p`, `t` and nonlinearly on `z`. -/
example : Nem fun x : ℝ × ℝ × (Fin 1 → ℝ) =>
    Real.cos (2 * Real.pi * x.2.1) * Real.sin (x.1 * x.2.2 0) where
  smooth := by fun_prop
  periodic p t z := by
    simp only
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  zero p t := by simp

/-- The class `NemOn` contains a function which is not defined for `p ≤ 0`. -/
example : NemOn {x : ℝ × ℝ × (Fin 1 → ℝ) | 0 < x.1} fun x => Real.log x.1 * x.2.2 0 where
  isOpen := isOpen_lt continuous_const continuous_fst
  periodic_dom _ _ _ := Iff.rfl
  smooth := (contDiffOn_fst.log fun x hx => (show (0 : ℝ) < x.1 from hx).ne').mul (by fun_prop)
  periodic _ _ _ _ := rfl
  zero _ _ _ := by simp

end SFT.Orbit
