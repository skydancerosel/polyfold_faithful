import SFT.Orbit.ParamCompositionLevel
import GWMemoir.Scales
import Polyfold.Chapter2.StrongBundle

/-!
# Composition with parameters on half-cylinders and on sc-scales

Fish–Hofer, Notes II, Lemma C.1, Lemma 3.50, (3.41), and 3.7–3.8 for the products; blueprint 3.11,
14.6 and 15.4.

The spaces of maps on `ℝ^± × S¹` (and on `[0,R] × S¹`) are quotients of the spaces on `ℝ × S¹` by the
maps vanishing on `I × S¹` (`Neck.scRestrOff`).  To treat all scales at once, `SobModel I E` records
that the levels of the sc-Banach space `E` are such restrictions, `E_m = H^{k_m,δ_m}(I × S¹)`:

* `SobModel.full ℓ δ`: `H^{ℓ+m,δ_m}(ℝ × S¹)`; `SobModel.restr ℓ δ I`: `H^{ℓ+m,δ_m}(I × S¹)`, in
  particular `I = (0,∞)`, `(-∞,0)`;
* `SobModel.shift`: the shifted scale `E¹`, i.e. the filtration `i = 1` of the strong bundles.

`M.fn w : ℝ × ℝ → ℝ` is a representative of `w ∈ E_m`; it is determined almost everywhere on
`I × S¹` (`SobModel.ext_iff`).

## Main results

* **`SobModel.contDiff_comp`**: for `Ψ` with `Ψ(p, t, 0) = 0` (`Nem Ψ`) the map
  `(p, h) ↦ Ψ(p, t, h(s, t))` is `C^∞`, jointly, from `P × (E_m)^ι` to `E_m`, for every level `m`
  (`SobModel.fn_comp` for its values).
* **`SobModel.isScSmooth_compSc`**: hence it is sc-smooth from `P ⊕ E^ι` to `E^κ`, for `ℝ^κ`-valued
  `Ψ`; the level maps are `C^∞` (`SobModel.contDiff_levelMap_compSc`), which is the notion
  "ssc-smooth" of the source.
* **`SobModel.contDiff_mulComp`**, **`SobModel.isScSmooth_mulSc`**: for arbitrary smooth `A(p, t, z)`,
  `(p, h, ξ) ↦ ∑ⱼ Aⱼ(p, t, h(s, t)) ξⱼ(s, t)` is `C^∞` on every level and sc-smooth, for
  `h ∈ E^ι`, `ξ ∈ F^κ`, when `E_m = H^{k_m,·}`, `F_m = H^{k'_m,·}` with `2 ≤ k'_m ≤ k_m`, `3 ≤ k_m`.
  With `E = H^{3,δ}` this contains both bundle filtrations `F_m = H^{2+m+i,δ_{m+i}}`, `i = 0, 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

/-! ## 1. Scales of restricted Sobolev spaces -/

/-- The levels of `E` are the spaces `H^{k_m,δ_m}(I × S¹)`: quotients of `H^{k_m,δ_m}(ℝ × S¹)`, where
two classes on the levels `m`, `m'` agree in `E₀` if and only if they agree almost everywhere on
`I × S¹`. -/
structure SobModel (I : Set ℝ) (E : ScBanach) where
  /-- The order of differentiability on level `m`. -/
  k : ℕ → ℕ
  /-- The weight on level `m`. -/
  δ : ℕ → ℝ
  δ_nonneg : ∀ m, 0 ≤ δ m
  /-- The restriction to `I × S¹`. -/
  π : ∀ m, H (k m) (δ_nonneg m) →L[ℝ] E m
  surj : ∀ m, Function.Surjective (π m)
  eq_iff : ∀ m m' (u : H (k m) (δ_nonneg m)) (v : H (k m') (δ_nonneg m')),
    E.toBase m (π m u) = E.toBase m' (π m' v) ↔
      ∀ᵐ y ∂cyl, y.1 ∈ I → H.val u y = H.val v y

section Models

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The full cylinder, `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
def SobModel.full : SobModel univ (Neck.scCylOff ℓ δ h0 hmono) where
  k m := ℓ + m
  δ := δ
  δ_nonneg := Neck.δ_nonneg δ h0 hmono
  π m := ContinuousLinearMap.id ℝ _
  surj m := Function.surjective_id
  eq_iff m m' u v := by
    have h1 := Neck.val_toBaseOff ℓ δ h0 hmono m u
    have h2 := Neck.val_toBaseOff ℓ δ h0 hmono m' v
    constructor
    · intro h
      have h3 : H.val u = H.val v := h1.symm.trans ((congrArg H.val h).trans h2)
      rw [h3]
      exact ae_of_all _ fun _ _ => rfl
    · intro h
      have h3 : H.val u = H.val v := Lp.ext (h.mono fun y hy => hy (mem_univ _))
      exact valCLM_injective (h1.trans (h3.trans h2.symm))

/-- The restriction to `I × S¹`, `E_m = H^{ℓ+m,δ_m}(I × S¹)`. -/
def SobModel.restr (I : Set ℝ) (hI : MeasurableSet I) :
    SobModel I (Neck.scRestrOff ℓ δ h0 hmono I hI) where
  k m := ℓ + m
  δ := δ
  δ_nonneg := Neck.δ_nonneg δ h0 hmono
  π m := ((Neck.scCylOff ℓ δ h0 hmono).levelSub (Neck.vanishHOff ℓ δ h0 hmono I hI) m).mkQL
  surj m := Submodule.mkQ_surjective _
  eq_iff m m' u v := by
    have h1 := Neck.val_toBaseOff ℓ δ h0 hmono m u
    have h2 := Neck.val_toBaseOff ℓ δ h0 hmono m' v
    have e1 := ScBanach.quotientScale_toBase_mk (E := Neck.scCylOff ℓ δ h0 hmono)
      (Neck.isClosed_vanishHOff ℓ δ h0 hmono I hI) m u
    have e2 := ScBanach.quotientScale_toBase_mk (E := Neck.scCylOff ℓ δ h0 hmono)
      (Neck.isClosed_vanishHOff ℓ δ h0 hmono I hI) m' v
    refine (Iff.of_eq (congrArg₂ (· = ·) e1 e2)).trans ?_
    refine (Submodule.Quotient.eq _).trans ?_
    refine Neck.mem_vanishLp.trans ?_
    set a := (Neck.scCylOff ℓ δ h0 hmono).toBase m u
    set b := (Neck.scCylOff ℓ δ h0 hmono).toBase m' v
    have h3 : (H.val (a - b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => H.val u y - H.val v y := by
      have h4 := val_sub_ae a b
      rw [show H.val a = H.val u from h1, show H.val b = H.val v from h2] at h4
      exact h4
    constructor
    · intro h
      filter_upwards [h, h3] with y e3 e4 hy
      exact sub_eq_zero.1 (e4.symm.trans (e3 hy))
    · intro h
      filter_upwards [h, h3] with y e3 e4 hy
      exact e4.trans (sub_eq_zero.2 (e3 hy))

end Models

namespace SobModel

variable {I : Set ℝ} {E F : ScBanach} (M : SobModel I E) (N : SobModel I F)

/-- The shifted scale `E¹`, `(E¹)_m = E_{m+1}`. -/
def shift : SobModel I E.shift where
  k m := M.k (m + 1)
  δ m := M.δ (m + 1)
  δ_nonneg m := M.δ_nonneg (m + 1)
  π m := M.π (m + 1)
  surj m := M.surj (m + 1)
  eq_iff m m' u v := by
    rw [← M.eq_iff (m + 1) (m' + 1) u v]
    have h1 := ScBanach.shift_toBase (E := E) m (M.π (m + 1) u)
    have h2 := ScBanach.shift_toBase (E := E) m' (M.π (m' + 1) v)
    exact ((E.toBase_injective 1).eq_iff.symm).trans (Iff.of_eq (congrArg₂ (· = ·) h1.symm h2.symm))

/-- A representative of `w ∈ E_m` on `ℝ × S¹`, determined almost everywhere on `I × S¹`. -/
def lift {m : ℕ} (w : E m) : H (M.k m) (M.δ_nonneg m) := Function.surjInv (M.surj m) w

/-- The values of `w ∈ E_m`. -/
def fn {m : ℕ} (w : E m) : ℝ × ℝ → ℝ := H.val (M.lift w)

@[simp] lemma π_lift {m : ℕ} (w : E m) : M.π m (M.lift w) = w := Function.surjInv_eq _ w

lemma π_eq_iff {m : ℕ} (u v : H (M.k m) (M.δ_nonneg m)) :
    M.π m u = M.π m v ↔ ∀ᵐ y ∂cyl, y.1 ∈ I → H.val u y = H.val v y := by
  rw [← M.eq_iff m m u v]
  exact (E.toBase_injective m).eq_iff.symm

/-- The values of a restriction. -/
lemma fn_π {m : ℕ} (u : H (M.k m) (M.δ_nonneg m)) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (M.π m u) y = H.val u y :=
  (M.π_eq_iff _ _).1 (M.π_lift _)

/-- Elements of `E_m` are determined by their values on `I × S¹`. -/
lemma ext_iff {m : ℕ} (w w' : E m) :
    w = w' ↔ ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn w y = M.fn w' y := by
  conv_lhs => rw [← M.π_lift w, ← M.π_lift w']
  exact M.π_eq_iff _ _

/-- The inclusions `E_m → E₀` do not change the values. -/
lemma fn_toBase {m : ℕ} (w : E m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (m := 0) (E.toBase m w) y = M.fn w y := by
  have h : E.toBase 0 (M.π 0 (M.lift (m := 0) (E.toBase m w))) = E.toBase m (M.π m (M.lift w)) := by
    rw [π_lift, π_lift]; rfl
  exact (M.eq_iff 0 m _ _).1 h

/-- The same for tuples. -/
lemma fn_pi_toBase (ι : Type) [Fintype ι] {m : ℕ} (x : (finPiSc fun _ : ι => E) m) :
    ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I →
      M.fn (m := 0) ((finPiSc fun _ : ι => E).toBase m x i) y = M.fn (x i) y := by
  refine ae_all_iff.2 fun i => ?_
  have h : (finPiSc fun _ : ι => E).toBase m x i = E.toBase m (x i) :=
    congrFun (finPiScale_toBase (fun _ : ι => E.toScScale) m x) i
  rw [h]
  exact M.fn_toBase (x i)

/-! ## 2. The composition on the levels -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The restriction on tuples. -/
def πι (ι : Type) [Fintype ι] (m : ℕ) : (ι → H (M.k m) (M.δ_nonneg m)) →L[ℝ] (ι → E m) :=
  ContinuousLinearMap.pi fun i => (M.π m).comp (ContinuousLinearMap.proj i)

lemma πι_surj (m : ℕ) : Function.Surjective (M.πι ι m) := fun w =>
  ⟨fun i => M.lift (w i), funext fun i => M.π_lift (w i)⟩

section Comp

variable {Ψ : P × ℝ × (ι → ℝ) → ℝ} (hΨ : Nem Ψ) {m : ℕ} (hk : 2 ≤ M.k m)

/-- **`(p, h) ↦ Ψ(p, t, h(s, t))`** on `P × H^{k_m,δ_m}(I × S¹)^ι`. -/
def comp (x : P × (ι → E m)) : E m :=
  M.π m (nem hk (M.δ_nonneg m) hΨ (x.1, fun i => M.lift (x.2 i)))

/-- The composition is local, so it commutes with the restriction to `I × S¹`. -/
lemma comp_π (p : P) (u : ι → H (M.k m) (M.δ_nonneg m)) :
    M.comp hΨ hk (p, M.πι ι m u) = M.π m (nem hk (M.δ_nonneg m) hΨ (p, u)) := by
  refine (M.π_eq_iff _ _).2 ?_
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → H.val (M.lift (M.π m (u i))) y = H.val (u i) y :=
    ae_all_iff.2 fun i => M.fn_π (u i)
  filter_upwards [val_nem hk (M.δ_nonneg m) hΨ (p, fun i => M.lift (M.πι ι m u i)),
    val_nem hk (M.δ_nonneg m) hΨ (p, u), h1] with y e1 e2 e3 hy
  rw [e1, e2]
  have : (fun i => H.val (M.lift (M.πι ι m u i)) y) = fun i => H.val (u i) y :=
    funext fun i => e3 i hy
  simp only [this]

/-- The values of the composition. -/
theorem fn_comp (x : P × (ι → E m)) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    M.fn (M.comp hΨ hk x) y = Ψ (x.1, y.2, fun i => M.fn (x.2 i) y) := by
  filter_upwards [M.fn_π (nem hk (M.δ_nonneg m) hΨ (x.1, fun i => M.lift (x.2 i))),
    val_nem hk (M.δ_nonneg m) hΨ (x.1, fun i => M.lift (x.2 i))] with y e1 e2 hy
  exact (e1 hy).trans e2

theorem tower_comp (n : ℕ) : Tower n (M.comp (m := m) hΨ hk) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  refine Tower.descend ((ContinuousLinearMap.id ℝ P).prodMap (M.πι ι m))
    (Function.surjective_id.prodMap (M.πι_surj m)) ?_
  have h := (tower_nem hk (M.δ_nonneg m) n hΨ).clm_comp (M.π m)
  refine (funext fun x => ?_ : (fun x => M.comp hΨ hk
    ((ContinuousLinearMap.id ℝ P).prodMap (M.πι ι m) x)) = _) ▸ h
  exact M.comp_π hΨ hk x.1 x.2

/-- **Blueprint 3.11 on `I × S¹`**, one level: `(p, h) ↦ Ψ(p, t, h(s, t))` is `C^∞`, jointly, from
`P × H^{k_m,δ_m}(I × S¹)^ι` to `H^{k_m,δ_m}(I × S¹)`, for `k_m ≥ 2` and `δ_m ≥ 0`. -/
theorem contDiff_comp : ContDiff ℝ ∞ (M.comp (m := m) hΨ hk) :=
  contDiff_of_tower fun n => M.tower_comp hΨ hk n

end Comp

/-! ## 3. Sc-smoothness of the composition -/

lemma isScSmooth_of_levels {E F : ScBanach} (f : ∀ m, E m → F m)
    (h : ∀ m x, F.toBase m (f m x) = f 0 (E.toBase m x)) (hf : ∀ m, ContDiff ℝ ∞ (f m)) :
    IsScSmooth univ (f 0) ∧ ∀ m, ContDiff ℝ ∞ (levelMap (E := E) (F := F) (f 0) m) := by
  have e : ∀ m, levelMap (E := E) (F := F) (f 0) m = f m := fun m =>
    funext fun x => levelMap_eq_of_toBase_eq (h m x)
  refine ⟨IsScSmooth.of_contDiffOn_levels (isScDomain_univ E) (fun m x _ => ⟨f m x, h m x⟩)
    fun m => ?_, fun m => ?_⟩
  · rw [e]; exact (hf m).contDiffOn
  · rw [e]; exact hf m

section Sc

variable {Ψ : κ → P × ℝ × (ι → ℝ) → ℝ} (hΨ : ∀ j, Nem (Ψ j)) (hk : ∀ m, 2 ≤ M.k m)

/-- The level maps of the `ℝ^κ`-valued composition. -/
def compLvl (m : ℕ) (x : ((ScBanach.const P).prod (finPiSc fun _ : ι => E)) m) :
    (finPiSc fun _ : κ => E) m := fun j => M.comp (hΨ j) (hk m) x

lemma toBase_compLvl (m : ℕ) (x : ((ScBanach.const P).prod (finPiSc fun _ : ι => E)) m) :
    (finPiSc fun _ : κ => E).toBase m (M.compLvl hΨ hk m x) =
      M.compLvl hΨ hk 0 (((ScBanach.const P).prod (finPiSc fun _ : ι => E)).toBase m x) := by
  refine (finPiScale_toBase (fun _ : κ => E.toScScale) m _).trans (funext fun j => ?_)
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  refine (M.ext_iff _ _).2 ?_
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I →
      M.fn (m := 0) ((finPiSc fun _ : ι => E).toBase m x.2 i) y = M.fn (x.2 i) y :=
    M.fn_pi_toBase ι x.2
  filter_upwards [M.fn_toBase (M.comp (hΨ j) (hk m) x), M.fn_comp (hΨ j) (hk m) x,
    M.fn_comp (m := 0) (hΨ j) (hk 0) (x.1, (finPiSc fun _ : ι => E).toBase m x.2), h1]
    with y e1 e2 e3 e4 hy
  refine (e1 hy).trans ((e2 hy).trans (Eq.trans ?_ (e3 hy).symm))
  have : (fun i => M.fn (m := 0) ((finPiSc fun _ : ι => E).toBase m x.2 i) y) =
      fun i => M.fn (x.2 i) y := funext fun i => e4 i hy
  simp only [this]

/-- **`(p, h) ↦ Ψ(p, t, h(s, t))`** as a map `P ⊕ E^ι → E^κ` of sc-Banach spaces. -/
def compSc : ((ScBanach.const P).prod (finPiSc fun _ : ι => E)) 0 → (finPiSc fun _ : κ => E) 0 :=
  M.compLvl hΨ hk 0

/-- The values of `compSc`. -/
theorem fn_compSc (p : P) (h : ι → E 0) (j : κ) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    M.fn (m := 0) (M.compSc hΨ hk (p, h) j) y =
      Ψ j (p, y.2, fun i => M.fn (m := 0) (h i) y) :=
  M.fn_comp (hΨ j) (hk 0) (p, h)

lemma contDiff_compLvl (m : ℕ) : ContDiff ℝ ∞ (M.compLvl hΨ hk m) :=
  contDiff_pi.2 fun j => M.contDiff_comp (hΨ j) (hk m)

/-- **Blueprint 3.11, sc-smoothness**: `(p, h) ↦ Ψ(p, t, h(s, t))` is sc-smooth from `P ⊕ E^ι` to
`E^κ`. -/
theorem isScSmooth_compSc : IsScSmooth univ (M.compSc hΨ hk) :=
  (isScSmooth_of_levels _ (M.toBase_compLvl hΨ hk) (M.contDiff_compLvl hΨ hk)).1

/-- It is `C^∞` on every level ("ssc-smooth" in the source). -/
theorem contDiff_levelMap_compSc (m : ℕ) : ContDiff ℝ ∞ (levelMap (M.compSc hΨ hk) m) :=
  (isScSmooth_of_levels _ (M.toBase_compLvl hΨ hk) (M.contDiff_compLvl hΨ hk)).2 m

end Sc

end SobModel

/-! ## 4. Products with a second space -/

/-- The product `H^{m,δ} × H^{k,σ} → H^{k,σ}`, `m ≥ 3`, `2 ≤ k ≤ m`, `δ, σ ≥ 0`, as a bounded bilinear
map. -/
def mulPC {m k : ℕ} {δ σ : ℝ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) :
    H m hδ →L[ℝ] H k hσ →L[ℝ] H k hσ :=
  (ContinuousLinearMap.compL ℝ (H k hσ) (H k (add_nonneg hδ hσ)) (H k hσ)
    (inclH hσ (add_nonneg hδ hσ) le_rfl (le_add_of_nonneg_left hδ))).comp (mulL hm hk hkm hδ hσ)

lemma val_mulPC {m k : ℕ} {δ σ : ℝ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) (u : H m hδ) (v : H k hσ) :
    (H.val (mulPC hm hk hkm hδ hσ u v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => H.val u y * H.val v y :=
  val_mulH hm hk hkm hδ hσ u v

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

/-- The part of `A` vanishing at `z = 0`. -/
def shiftZ (A : P × ℝ × (ι → ℝ) → ℝ) (w : P × ℝ × (ι → ℝ)) : ℝ := A w - A (w.1, w.2.1, 0)

lemma SmT.shiftZ {A : P × ℝ × (ι → ℝ) → ℝ} (hA : SmT A) : Nem (shiftZ A) where
  smooth := hA.smooth.sub (hA.smooth.comp (by fun_prop))
  periodic p t z := by simp only [SFT.Orbit.shiftZ, hA.periodic]
  zero p t := sub_self _

/-- Multiplication by the values at `z = 0`: `∑ⱼ Aⱼ(p, t, 0) ζⱼ`. -/
def mulZ (A : κ → P × ℝ × (ι → ℝ) → ℝ) (w : P × ℝ × (κ → ℝ)) : ℝ :=
  ∑ j, A j (w.1, w.2.1, 0) * w.2.2 j

lemma nem_mulZ {A : κ → P × ℝ × (ι → ℝ) → ℝ} (hA : ∀ j, SmT (A j)) : Nem (mulZ A) where
  smooth := ContDiff.sum fun j _ => ((hA j).smooth.comp (by fun_prop)).mul (by fun_prop)
  periodic p t z := by simp only [mulZ, (hA _).periodic]
  zero p t := by simp [mulZ]

section MulLevel

variable {m k : ℕ} {δ σ : ℝ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)
  {A : κ → P × ℝ × (ι → ℝ) → ℝ} (hA : ∀ j, SmT (A j))

/-- `(p, u, ξ) ↦ ∑ⱼ Aⱼ(p, t, u) ξⱼ` on the full cylinder. -/
def mulNem (x : P × (ι → H m hδ) × (κ → H k hσ)) : H k hσ :=
  nem hk hσ (nem_mulZ hA) (x.1, x.2.2) +
    ∑ j, mulPC hm hk hkm hδ hσ (nem (by omega) hδ (hA j).shiftZ (x.1, x.2.1)) (x.2.2 j)

lemma val_finsum {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (s : Finset κ) (f : κ → H k hδ) :
    (H.val (∑ j ∈ s, f j) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => ∑ j ∈ s, H.val (f j) y := by
  classical
  refine Finset.induction_on s (by simp only [Finset.sum_empty]; exact val_zero_ae) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha]
  filter_upwards [val_add_ae (f a) (∑ j ∈ s, f j), ih] with y h1 h2
  rw [h1, h2, Finset.sum_insert ha]

lemma val_mulNem (x : P × (ι → H m hδ) × (κ → H k hσ)) :
    (H.val (mulNem hm hk hkm hδ hσ hA x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => ∑ j, A j (x.1, y.2, fun i => H.val (x.2.1 i) y) * H.val (x.2.2 j) y := by
  have h1 : ∀ᵐ y ∂cyl, ∀ j, H.val (mulPC hm hk hkm hδ hσ
      (nem (by omega) hδ (hA j).shiftZ (x.1, x.2.1)) (x.2.2 j)) y =
        shiftZ (A j) (x.1, y.2, fun i => H.val (x.2.1 i) y) * H.val (x.2.2 j) y :=
    ae_all_iff.2 fun j => by
      filter_upwards [val_mulPC hm hk hkm hδ hσ (nem (by omega) hδ (hA j).shiftZ (x.1, x.2.1))
        (x.2.2 j), val_nem (by omega) hδ (hA j).shiftZ (x.1, x.2.1)] with y e1 e2
      rw [e1, e2]
  filter_upwards [val_add_ae (nem hk hσ (nem_mulZ hA) (x.1, x.2.2)) (∑ j, mulPC hm hk hkm hδ hσ
      (nem (by omega) hδ (hA j).shiftZ (x.1, x.2.1)) (x.2.2 j)),
    val_nem hk hσ (nem_mulZ hA) (x.1, x.2.2), val_finsum Finset.univ (fun j => mulPC hm hk hkm hδ hσ
      (nem (by omega) hδ (hA j).shiftZ (x.1, x.2.1)) (x.2.2 j)), h1] with y e1 e2 e3 e4
  refine e1.trans ?_
  rw [e2, e3]
  simp only [e4, mulZ, shiftZ]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem tower_mulNem (n : ℕ) : Tower n (mulNem hm hk hkm hδ hσ hA) := by
  set X := P × (ι → H m hδ) × (κ → H k hσ)
  set p1 : X →L[ℝ] P := ContinuousLinearMap.fst ℝ _ _
  set p2 : X →L[ℝ] (ι → H m hδ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ P _)
  set p3 : X →L[ℝ] (κ → H k hσ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ P _)
  refine Tower.add ((tower_nem hk hσ n (nem_mulZ hA)).comp_clm (p1.prod p3)) ?_
  refine Tower.sum _ fun j => Tower.bilin (mulPC hm hk hkm hδ hσ)
    ((tower_nem (by omega) hδ n (hA j).shiftZ).comp_clm (p1.prod p2)) ?_
  exact tower_clm n ((ContinuousLinearMap.proj j).comp p3)

end MulLevel

namespace SobModel

variable {I : Set ℝ} {E F : ScBanach} (M : SobModel I E) (N : SobModel I F)

section Mul

variable {A : κ → P × ℝ × (ι → ℝ) → ℝ} (hA : ∀ j, SmT (A j)) {m : ℕ} (hm : 3 ≤ M.k m)
  (hk : 2 ≤ N.k m) (hkm : N.k m ≤ M.k m)

/-- **`(p, h, ξ) ↦ ∑ⱼ Aⱼ(p, t, h(s, t)) ξⱼ(s, t)`** on `P × (E_m)^ι × (F_m)^κ`. -/
def mulComp (x : P × (ι → E m) × (κ → F m)) : F m :=
  N.π m (mulNem hm hk hkm (M.δ_nonneg m) (N.δ_nonneg m) hA
    (x.1, (fun i => M.lift (x.2.1 i)), fun j => N.lift (x.2.2 j)))

lemma mulComp_π (p : P) (u : ι → H (M.k m) (M.δ_nonneg m)) (v : κ → H (N.k m) (N.δ_nonneg m)) :
    M.mulComp N hA hm hk hkm (p, M.πι ι m u, N.πι κ m v) =
      N.π m (mulNem hm hk hkm (M.δ_nonneg m) (N.δ_nonneg m) hA (p, u, v)) := by
  refine (N.π_eq_iff _ _).2 ?_
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → H.val (M.lift (M.π m (u i))) y = H.val (u i) y :=
    ae_all_iff.2 fun i => M.fn_π (u i)
  have h2 : ∀ᵐ y ∂cyl, ∀ j, y.1 ∈ I → H.val (N.lift (N.π m (v j))) y = H.val (v j) y :=
    ae_all_iff.2 fun j => N.fn_π (v j)
  filter_upwards [val_mulNem hm hk hkm (M.δ_nonneg m) (N.δ_nonneg m) hA
      (p, (fun i => M.lift (M.πι ι m u i)), fun j => N.lift (N.πι κ m v j)),
    val_mulNem hm hk hkm (M.δ_nonneg m) (N.δ_nonneg m) hA (p, u, v), h1, h2] with y e1 e2 e3 e4 hy
  refine e1.trans (Eq.trans ?_ e2.symm)
  have e5 : (fun i => H.val (M.lift (M.πι ι m u i)) y) = fun i => H.val (u i) y :=
    funext fun i => e3 i hy
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [e5]
  rw [show H.val (N.lift (N.πι κ m v j)) y = H.val (v j) y from e4 j hy]

/-- The values of the product. -/
theorem fn_mulComp (x : P × (ι → E m) × (κ → F m)) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    N.fn (M.mulComp N hA hm hk hkm x) y =
      ∑ j, A j (x.1, y.2, fun i => M.fn (x.2.1 i) y) * N.fn (x.2.2 j) y := by
  filter_upwards [N.fn_π (mulNem hm hk hkm (M.δ_nonneg m) (N.δ_nonneg m) hA
      (x.1, (fun i => M.lift (x.2.1 i)), fun j => N.lift (x.2.2 j))),
    val_mulNem hm hk hkm (M.δ_nonneg m) (N.δ_nonneg m) hA
      (x.1, (fun i => M.lift (x.2.1 i)), fun j => N.lift (x.2.2 j))] with y e1 e2 hy
  exact (e1 hy).trans e2

theorem tower_mulComp (n : ℕ) : Tower n (M.mulComp N hA hm hk hkm) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  refine Tower.descend ((ContinuousLinearMap.id ℝ P).prodMap ((M.πι ι m).prodMap (N.πι κ m)))
    (Function.surjective_id.prodMap ((M.πι_surj m).prodMap (N.πι_surj m))) ?_
  have h := (tower_mulNem hm hk hkm (M.δ_nonneg m) (N.δ_nonneg m) hA n).clm_comp (N.π m)
  refine (funext fun x => ?_ : (fun x => M.mulComp N hA hm hk hkm
    ((ContinuousLinearMap.id ℝ P).prodMap ((M.πι ι m).prodMap (N.πι κ m)) x)) = _) ▸ h
  exact M.mulComp_π N hA hm hk hkm x.1 x.2.1 x.2.2

/-- **The products `H^{k_m,δ_m} · H^{k'_m,δ'_m} → H^{k'_m,δ'_m}` with composition**: for smooth
`Aⱼ(p, t, z)` the map `(p, h, ξ) ↦ ∑ⱼ Aⱼ(p, t, h) ξⱼ` is `C^∞` from `P × (E_m)^ι × (F_m)^κ` to `F_m`,
if `k_m ≥ 3` and `2 ≤ k'_m ≤ k_m`. -/
theorem contDiff_mulComp : ContDiff ℝ ∞ (M.mulComp N hA hm hk hkm) :=
  contDiff_of_tower fun n => M.tower_mulComp N hA hm hk hkm n

end Mul

section MulSc

variable {A : κ' → κ → P × ℝ × (ι → ℝ) → ℝ} (hA : ∀ i j, SmT (A i j)) (hm : ∀ m, 3 ≤ M.k m)
  (hk : ∀ m, 2 ≤ N.k m) (hkm : ∀ m, N.k m ≤ M.k m)

/-- The sc-Banach space `P ⊕ E^ι ⊕ F^κ`. -/
abbrev mulDom (P ι κ : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Fintype ι] [Fintype κ] (E F : ScBanach) : ScBanach :=
  (ScBanach.const P).prod ((finPiSc fun _ : ι => E).prod (finPiSc fun _ : κ => F))

/-- The level maps of `(p, h, ξ) ↦ A(p, t, h) ξ` for a matrix `A`. -/
def mulLvl (m : ℕ) (x : (mulDom P ι κ E F) m) : (finPiSc fun _ : κ' => F) m := fun i =>
  M.mulComp N (hA i) (hm m) (hk m) (hkm m) x

lemma toBase_mulLvl (m : ℕ) (x : (mulDom P ι κ E F) m) :
    (finPiSc fun _ : κ' => F).toBase m (M.mulLvl N hA hm hk hkm m x) =
      M.mulLvl N hA hm hk hkm 0 ((mulDom P ι κ E F).toBase m x) := by
  refine (finPiScale_toBase (fun _ : κ' => F.toScScale) m _).trans (funext fun i => ?_)
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]
  refine (N.ext_iff _ _).2 ?_
  filter_upwards [N.fn_toBase (M.mulComp N (hA i) (hm m) (hk m) (hkm m) x),
    M.fn_mulComp N (hA i) (hm m) (hk m) (hkm m) x,
    M.fn_mulComp N (m := 0) (hA i) (hm 0) (hk 0) (hkm 0)
      (x.1, (finPiSc fun _ : ι => E).toBase m x.2.1, (finPiSc fun _ : κ => F).toBase m x.2.2),
    M.fn_pi_toBase ι x.2.1, N.fn_pi_toBase κ x.2.2] with y e1 e2 e3 e4 e5 hy
  refine (e1 hy).trans ((e2 hy).trans (Eq.trans ?_ (e3 hy).symm))
  have h1 : (fun i => M.fn (m := 0) ((finPiSc fun _ : ι => E).toBase m x.2.1 i) y) =
      fun i => M.fn (x.2.1 i) y := funext fun i => e4 i hy
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h1, e5 j hy]

/-- **`(p, h, ξ) ↦ A(p, t, h(s, t)) ξ(s, t)`** as a map `P ⊕ E^ι ⊕ F^κ → F^κ'`. -/
def mulSc : (mulDom P ι κ E F) 0 → (finPiSc fun _ : κ' => F) 0 := M.mulLvl N hA hm hk hkm 0

/-- The values of `mulSc`. -/
theorem fn_mulSc (p : P) (h : ι → E 0) (ξ : κ → F 0) (i : κ') : ∀ᵐ y ∂cyl, y.1 ∈ I →
    N.fn (m := 0) (M.mulSc N hA hm hk hkm (p, h, ξ) i) y =
      ∑ j, A i j (p, y.2, fun l => M.fn (m := 0) (h l) y) * N.fn (m := 0) (ξ j) y :=
  M.fn_mulComp N (hA i) (hm 0) (hk 0) (hkm 0) (p, h, ξ)

lemma contDiff_mulLvl (m : ℕ) : ContDiff ℝ ∞ (M.mulLvl N hA hm hk hkm m) :=
  contDiff_pi.2 fun i => M.contDiff_mulComp N (hA i) (hm m) (hk m) (hkm m)

/-- **`(p, h, ξ) ↦ A(p, t, h) ξ` is sc-smooth** from `P ⊕ E^ι ⊕ F^κ` to `F^κ'`. -/
theorem isScSmooth_mulSc : IsScSmooth univ (M.mulSc N hA hm hk hkm) :=
  (isScSmooth_of_levels _ (M.toBase_mulLvl N hA hm hk hkm) (M.contDiff_mulLvl N hA hm hk hkm)).1

/-- It is `C^∞` on every level. -/
theorem contDiff_levelMap_mulSc (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (M.mulSc N hA hm hk hkm) m) :=
  (isScSmooth_of_levels _ (M.toBase_mulLvl N hA hm hk hkm) (M.contDiff_mulLvl N hA hm hk hkm)).2 m

end MulSc

end SobModel

end SFT.Orbit
