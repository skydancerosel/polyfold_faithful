import GWMemoir.S2EtaProps

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 under a nonlinear change of coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), in memoir form (`GWMemoir.FilledSection`, `A = 0`,
`H` the whole space).

Two local additions give two sections `f^{ex}` and `f^{ex'}` of (4.2) at the same centre.  They
are related by a change of coordinates `η ↦ Φ(η) = τ ∘ η` of the base and an `η`-dependent
isomorphism `N(η)` of the fibre (`GWMemoir.LocAddCmpPt`):

  `g(η) = N(η) f(Φ η)`.

Here this is treated for maps whose level maps are `C^∞` (`LacLvl`: `f` maps `E_m` to `F_m` and
`f_m : E_m → F_m` is `C^∞`, as for the sections of `GWMemoir.NcAnyLocMap`, `GWMemoir.S2BlkSc`).
A **change of coordinates** (`LacChange`) consists of

* `Φ`, `Ψ` with `C^∞` level maps, inverse to each other between open sets `W ∋ 0` and `W'`,
  `Φ(0) = 0`;
* a multiplier `N` with inverse `N'`, given on every level by `C^∞` families of operators
  `N_m(x) : F_m → F_m`, and also `N_m(x) : F_{m+1} → F_{m+1}` for `x ∈ E_m` (`LacMul`).  The
  second family is what makes the term `h ↦ (DN(x)h) f(Φ x)` of the linearization an
  sc⁺-operator: in the applications `N` is a pointwise multiplication by a smooth function of
  `η(y)`, and sections of level `m` have the regularity of forms of level `m + 1`.

## Main results

For `f` with `C^∞` level maps on an open `U` and `g = N(·) f(Φ ·)` on `U' = W ∩ Φ⁻¹(U)`:

* `LacLvl.prop_4_25`: Proposition 4.25 (`A = 0`) holds for every map with `C^∞` level maps;
* **`LacChange.prop_4_7`**: Proposition 4.7 for `f` on `U` gives it for `g` on `U'`;
* **`LacChange.derivOpAt_fredholm`**: at every smooth point `x` of `U'`,
  `Dg(x) = N(x) ∘ Df(Φ x) ∘ DΦ(x) + (sc⁺)`, so `Dg(x)` is sc-Fredholm with the index of
  `Df(Φ x)`;
* **`LacChange.prop_4_23`**, **`LacChange.prop_4_8`**: Propositions 4.23 and 4.8 for `g` on `U'`;
* **`LacChange.props`**: all four together, with the index of `Dg(x)` equal to that of `Df(Φ x)`;
* **`lac_witness`**: a change of coordinates with `Φ = sinh` (not linear) and `N(x) = eˣ` on
  `ℝ`, and the four propositions for `g(x) = eˣ sinh x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. Maps with `C^∞` level maps -/

section Lvl

variable {E F G : ScBanach}

/-- **A map with `C^∞` level maps**: `f(E_m) ⊆ F_m` and `f_m : E_m → F_m` is `C^∞`. -/
structure LacLvl (f : E 0 → F 0) : Prop where
  mem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m)
  cd : ∀ m, ContDiff ℝ ∞ (levelMap f m)

namespace LacLvl

variable {f : E 0 → F 0} (hf : LacLvl f)
include hf

lemma toBase (m : ℕ) (x : E m) : F.toBase m (levelMap f m x) = f (E.toBase m x) :=
  toBase_levelMap (hf.mem m x)

lemma continuous : Continuous f := by
  have := (hf.cd 0).continuous
  rwa [funext (levelMap_zero f)] at this

lemma contDiff : ContDiff ℝ ∞ f := by
  have := hf.cd 0
  rwa [funext (levelMap_zero f)] at this

lemma isScSmooth {U : Set (E 0)} (hU : IsOpen U) : IsScSmooth U f :=
  ncLoc_isScSmooth hf.mem hf.cd hU

lemma levelDeriv_eq {U : Set (E 0)} (hU : IsOpen U) (m : ℕ) {x : E (m + 1)}
    (hx : x ∈ E.lvlSet U (m + 1)) :
    levelDeriv (scDeriv U f) m x = fderiv ℝ (levelMap f m) (E.incl m x) := by
  rw [ncLoc_levelDeriv_eq hf.mem hf.cd hU m hx, ncMap_levelDeriv_of hf.mem hf.cd]

/-- The derivative of a level map at a lift of a smooth point is the linearization. -/
lemma fderiv_levelMap {U : Set (E 0)} (hU : IsOpen U) (hfs : IsScSmooth U f) {x : E 1}
    (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1) (m : ℕ) {p₀ : E m}
    (hp : E.toBase m p₀ = E.toBase 1 x) :
    fderiv ℝ (levelMap f m) p₀ = derivOpAt hfs hx hs m :=
  ncLoc_fderiv_levelMap hf.mem hf.cd hU hfs hx hs m hp

/-- The level maps of a composite. -/
lemma levelMap_comp {g : F 0 → G 0} (hg : LacLvl g) (m : ℕ) (x : E m) :
    levelMap (g ∘ f) m x = levelMap g m (levelMap f m x) :=
  levelMap_eq_of_toBase_eq (by rw [hg.toBase, hf.toBase]; rfl)

/-- A map with `C^∞` level maps sends smooth points to smooth points. -/
lemma map_smooth {x : E 0} (hx : x ∈ E.smooth) : f x ∈ F.smooth := by
  refine F.mem_smooth_iff.2 fun m => ?_
  obtain ⟨y, hy⟩ := E.mem_smooth_iff.1 hx m
  exact ⟨levelMap f m y, by rw [hf.toBase, hy]⟩

/-- **Proposition 4.25 (`A = 0`) for a map with `C^∞` level maps**, on any open `U`: the level
derivatives are continuous. -/
theorem prop_4_25 {U : Set (E 0)} (hU : IsOpen U) : Prop_4_25 U f ⊥ ⊤ := by
  intro m lam hlam
  have hc : Continuous (fderiv ℝ (levelMap f m)) := (hf.cd m).continuous_fderiv (by simp)
  obtain ⟨r, hr, H⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) lam hlam
  refine ⟨r, hr, fun a ha _ haU η _ hηr haηU h _ => ?_⟩
  have ha0 : a = 0 := E.toBase_injective (m + 1) (by
    rw [map_zero]; exact (Submodule.mem_bot ℝ).1 ha)
  subst ha0
  rw [hf.levelDeriv_eq hU m haU, hf.levelDeriv_eq hU m haηU, zero_add, map_zero,
    ← _root_.sub_apply]
  have hd := H (x := E.incl m η) (by rwa [dist_zero_right])
  rw [dist_eq_norm, norm_sub_rev] at hd
  exact ((fderiv ℝ (levelMap f m) 0 - fderiv ℝ (levelMap f m) (E.incl m η)).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))

end LacLvl

/-- A lift `x_m ∈ E_m` of a smooth point `x`. -/
def lacLift {x : E 0} (hx : x ∈ E.smooth) (m : ℕ) : E m := ((E.mem_smooth_iff).1 hx m).choose

lemma toBase_lacLift {x : E 0} (hx : x ∈ E.smooth) (m : ℕ) : E.toBase m (lacLift hx m) = x :=
  ((E.mem_smooth_iff).1 hx m).choose_spec

lemma incl_lacLift {x : E 0} (hx : x ∈ E.smooth) (m : ℕ) :
    E.incl m (lacLift hx (m + 1)) = lacLift hx m :=
  E.toBase_injective m (by rw [← E.toBase_succ, toBase_lacLift, toBase_lacLift])

end Lvl

/-! ## 2. A compatibility of derivatives -/

/-- If `j (A x y) = k (B (i x) y')` for all `x`, then `j (DA(x) v y) = k (DB(i x)(i v) y')`. -/
lemma lac_fderiv_compat {X X' Y Y' Z Z' V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : X → Y →L[ℝ] Z} {B : X' → Y' →L[ℝ] Z'} (i : X →L[ℝ] X') (j : Z →L[ℝ] V)
    (k : Z' →L[ℝ] V) (y : Y) (y' : Y') {x : X} (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B (i x)) (h : ∀ x, j (A x y) = k (B (i x) y')) (v : X) :
    j (fderiv ℝ A x v y) = k (fderiv ℝ B (i x) (i v) y') := by
  have h1 := j.hasFDerivAt.comp x (hA.hasFDerivAt.clm_apply (hasFDerivAt_const y x))
  have h2 := k.hasFDerivAt.comp x ((hB.hasFDerivAt.comp x i.hasFDerivAt).clm_apply
    (hasFDerivAt_const y' x))
  have e : (j ∘ fun x => A x y) = k ∘ fun x => (B ∘ i) x y' := funext fun x => h x
  rw [e] at h1
  have h3 := congrArg (fun T : X →L[ℝ] V => T v) (h1.unique h2)
  simpa using h3

/-! ## 3. Changes of coordinates -/

section Change

variable {E F : ScBanach}

/-- **A multiplier**: families `N_m(x) : F_m → F_m` and `N_m(x) : F_{m+1} → F_{m+1}`
(`x ∈ E_m`), `C^∞` in `x` and compatible with the inclusions. -/
structure LacMul (E F : ScBanach) where
  NL : ∀ m, E m → F m →L[ℝ] F m
  NS : ∀ m, E m → F (m + 1) →L[ℝ] F (m + 1)
  cdL : ∀ m, ContDiff ℝ ∞ (NL m)
  cdS : ∀ m, ContDiff ℝ ∞ (NS m)
  compL : ∀ m (x : E m) (ξ : F m), F.toBase m (NL m x ξ) = NL 0 (E.toBase m x) (F.toBase m ξ)
  compS : ∀ m (x : E m) (ξ : F (m + 1)),
    F.toBase (m + 1) (NS m x ξ) = NL 0 (E.toBase m x) (F.toBase (m + 1) ξ)

/-- **A change of coordinates**: `Φ`, `Ψ` with `C^∞` level maps, inverse to each other between
the open sets `W ∋ 0` and `W'`, `Φ(0) = 0`, and a multiplier `N` with inverse `N'`. -/
structure LacChange (E F : ScBanach) where
  Φ : E 0 → E 0
  Ψ : E 0 → E 0
  lvlΦ : LacLvl (F := E) Φ
  lvlΨ : LacLvl (F := E) Ψ
  W : Set (E 0)
  W' : Set (E 0)
  isOpen_W : IsOpen W
  isOpen_W' : IsOpen W'
  zero_mem : (0 : E 0) ∈ W
  Φ_zero : Φ 0 = 0
  mapsTo_Φ : MapsTo Φ W W'
  mapsTo_Ψ : MapsTo Ψ W' W
  left : ∀ x ∈ W, Ψ (Φ x) = x
  right : ∀ y ∈ W', Φ (Ψ y) = y
  M : LacMul E F
  M' : LacMul E F
  inv : ∀ x ξ, M'.NL 0 x (M.NL 0 x ξ) = ξ
  inv' : ∀ x ξ, M.NL 0 x (M'.NL 0 x ξ) = ξ

namespace LacChange

variable (C : LacChange E F)

/-- **The changed map** `g(x) = N(x) f(Φ x)`. -/
def g (f : E 0 → F 0) (x : E 0) : F 0 := C.M.NL 0 x (f (C.Φ x))

/-- **The domain** `U' = W ∩ Φ⁻¹(U)`. -/
def dom (U : Set (E 0)) : Set (E 0) := C.W ∩ C.Φ ⁻¹' U

lemma isOpen_dom {U : Set (E 0)} (hU : IsOpen U) : IsOpen (C.dom U) :=
  C.isOpen_W.inter (hU.preimage C.lvlΦ.continuous)

lemma zero_mem_dom {U : Set (E 0)} (h0 : (0 : E 0) ∈ U) : (0 : E 0) ∈ C.dom U :=
  ⟨C.zero_mem, by change C.Φ 0 ∈ U; rw [C.Φ_zero]; exact h0⟩

variable {f : E 0 → F 0} (hf : LacLvl f)
include hf

/-- The level maps of `g`: `g_m(x) = N_m(x) f_m(Φ_m x)`. -/
lemma levelMap_g (m : ℕ) (x : E m) :
    levelMap (C.g f) m x = C.M.NL m x (levelMap f m (levelMap C.Φ m x)) := by
  apply levelMap_eq_of_toBase_eq
  rw [C.M.compL, hf.toBase, C.lvlΦ.toBase]
  rfl

/-- **`g` has `C^∞` level maps.** -/
theorem lvl_g : LacLvl (C.g f) where
  mem m x := ⟨C.M.NL m x (levelMap f m (levelMap C.Φ m x)), by
    rw [C.M.compL, hf.toBase, C.lvlΦ.toBase]; rfl⟩
  cd m := by
    rw [funext (C.levelMap_g hf m)]
    exact (C.M.cdL m).clm_apply ((hf.cd m).comp (C.lvlΦ.cd m))

/-! ### Proposition 4.7 -/

/-- **Proposition 4.7 for the changed map**: sc-smooth and regularizing on `U'`. -/
theorem prop_4_7 {U : Set (E 0)} (hU : IsOpen U) (h : Prop_4_7 U f) :
    Prop_4_7 (C.dom U) (C.g f) := by
  refine ⟨(C.lvl_g hf).isScSmooth (C.isOpen_dom hU), fun m x hx hr => ?_⟩
  obtain ⟨w, hw⟩ := hr
  have hxW : E.toBase m x ∈ C.W := hx.1
  have hxU : C.Φ (E.toBase m x) ∈ U := hx.2
  have h1 : f (E.toBase m (levelMap C.Φ m x)) ∈ range (F.toBase (m + 1)) := by
    refine ⟨C.M'.NS m x w, ?_⟩
    rw [C.M'.compS, hw, C.lvlΦ.toBase]
    exact C.inv _ _
  have h2 : levelMap C.Φ m x ∈ E.lvlSet U m := by
    rw [ScBanach.mem_lvlSet, C.lvlΦ.toBase]; exact hxU
  obtain ⟨y, hy⟩ := h.2 m _ h2 h1
  refine ⟨levelMap C.Ψ (m + 1) y, ?_⟩
  rw [C.lvlΨ.toBase, hy, C.lvlΦ.toBase, C.left _ hxW]

/-! ### The linearizations -/

/-- The inverse operators `N'_m(x)` on every level. -/
lemma NL_inv (m : ℕ) (x : E m) (ξ : F m) : C.M'.NL m x (C.M.NL m x ξ) = ξ :=
  F.toBase_injective m (by rw [C.M'.compL, C.M.compL, C.inv])

lemma NL_inv' (m : ℕ) (x : E m) (ξ : F m) : C.M.NL m x (C.M'.NL m x ξ) = ξ :=
  F.toBase_injective m (by rw [C.M.compL, C.M'.compL, C.inv'])

/-- `N(x)` at a smooth point, as an sc-isomorphism of `F`. -/
def mulIso {x : E 0} (hx : x ∈ E.smooth) : ScIso F F where
  lvl m := ContinuousLinearEquiv.equivOfInverse (C.M.NL m (lacLift hx m))
    (C.M'.NL m (lacLift hx m)) (C.NL_inv hf m _) (C.NL_inv' hf m _)
  incl_comm m ξ := by
    change F.incl m (C.M.NL (m + 1) (lacLift hx (m + 1)) ξ) =
      C.M.NL m (lacLift hx m) (F.incl m ξ)
    apply F.toBase_injective m
    rw [← F.toBase_succ, C.M.compL, C.M.compL, toBase_lacLift, toBase_lacLift, F.toBase_succ]

omit hf in
/-- The inverse level maps: `Ψ_m ∘ Φ_m = id` near a point of `W_m`. -/
lemma levelMap_left (m : ℕ) {z : E m} (hz : E.toBase m z ∈ C.W) :
    levelMap C.Ψ m (levelMap C.Φ m z) = z :=
  E.toBase_injective m (by rw [C.lvlΨ.toBase, C.lvlΦ.toBase, C.left _ hz])

omit hf in
lemma levelMap_right (m : ℕ) {z : E m} (hz : E.toBase m z ∈ C.W') :
    levelMap C.Φ m (levelMap C.Ψ m z) = z :=
  E.toBase_injective m (by rw [C.lvlΦ.toBase, C.lvlΨ.toBase, C.right _ hz])

omit hf in
/-- `DΨ_m(Φ_m z) ∘ DΦ_m(z) = id` for `z ∈ W_m`. -/
lemma fderiv_left (m : ℕ) {z : E m} (hz : E.toBase m z ∈ C.W) (v : E m) :
    fderiv ℝ (levelMap C.Ψ m) (levelMap C.Φ m z) (fderiv ℝ (levelMap C.Φ m) z v) = v := by
  have hev : levelMap C.Ψ m ∘ levelMap C.Φ m =ᶠ[𝓝 z] id := by
    filter_upwards [(C.isOpen_W.preimage (E.toBase m).continuous).mem_nhds hz] with w hw
    exact C.levelMap_left m hw
  have h := fderiv_comp z (((C.lvlΨ.cd m).differentiable (by simp)) _)
    (((C.lvlΦ.cd m).differentiable (by simp)) z)
  rw [hev.fderiv_eq, fderiv_id] at h
  exact (congrArg (fun T : E m →L[ℝ] E m => T v) h).symm

omit hf in
lemma fderiv_right (m : ℕ) {z : E m} (hz : E.toBase m z ∈ C.W') (v : E m) :
    fderiv ℝ (levelMap C.Φ m) (levelMap C.Ψ m z) (fderiv ℝ (levelMap C.Ψ m) z v) = v := by
  have hev : levelMap C.Φ m ∘ levelMap C.Ψ m =ᶠ[𝓝 z] id := by
    filter_upwards [(C.isOpen_W'.preimage (E.toBase m).continuous).mem_nhds hz] with w hw
    exact C.levelMap_right m hw
  have h := fderiv_comp z (((C.lvlΦ.cd m).differentiable (by simp)) _)
    (((C.lvlΨ.cd m).differentiable (by simp)) z)
  rw [hev.fderiv_eq, fderiv_id] at h
  exact (congrArg (fun T : E m →L[ℝ] E m => T v) h).symm

omit hf in
/-- `DΦ(x)` at a smooth point of `W`, as an sc-isomorphism of `E`. -/
def derivIso {x : E 0} (hx : x ∈ E.smooth) (hxW : x ∈ C.W) : ScIso E E where
  lvl m := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (levelMap C.Φ m) (lacLift hx m))
    (fderiv ℝ (levelMap C.Ψ m) (levelMap C.Φ m (lacLift hx m)))
    (C.fderiv_left m (by rw [toBase_lacLift]; exact hxW))
    (by
      intro v
      have hz : E.toBase m (levelMap C.Φ m (lacLift hx m)) ∈ C.W' := by
        rw [C.lvlΦ.toBase, toBase_lacLift]; exact C.mapsTo_Φ hxW
      have h := C.fderiv_right m hz v
      rwa [C.levelMap_left m (by rw [toBase_lacLift]; exact hxW)] at h)
  incl_comm m v := by
    change E.incl m (fderiv ℝ (levelMap C.Φ (m + 1)) (lacLift hx (m + 1)) v) =
      fderiv ℝ (levelMap C.Φ m) (lacLift hx m) (E.incl m v)
    have hc : ∀ z : E (m + 1), E.incl m (levelMap C.Φ (m + 1) z) =
        levelMap C.Φ m (E.incl m z) := fun z =>
      E.toBase_injective m (by rw [← E.toBase_succ, C.lvlΦ.toBase, C.lvlΦ.toBase]; rfl)
    have h1 := (E.incl m).hasFDerivAt.comp (lacLift hx (m + 1))
      (((C.lvlΦ.cd (m + 1)).differentiable (by simp)) (lacLift hx (m + 1))).hasFDerivAt
    have h2 := (((C.lvlΦ.cd m).differentiable (by simp)) (E.incl m (lacLift hx (m + 1)))
      ).hasFDerivAt.comp (lacLift hx (m + 1)) (E.incl m).hasFDerivAt
    have e : (E.incl m ∘ levelMap C.Φ (m + 1)) = levelMap C.Φ m ∘ E.incl m := funext hc
    rw [e] at h1
    have h3 := congrArg (fun T => T v) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply] at h3
    rw [h3, incl_lacLift]

/-- The sc⁺ part `h ↦ (DN(x) h) f(Φ x)` of the linearization at a smooth point. -/
def plusOp {x : E 0} (hx : x ∈ E.smooth) : ScPlus E F where
  lvl m := (fderiv ℝ (C.M.NS m) (lacLift hx m)).flip
    (lacLift (hf.map_smooth (C.lvlΦ.map_smooth hx)) (m + 1))
  incl_comm m v := by
    set ξ := lacLift (hf.map_smooth (C.lvlΦ.map_smooth hx))
    change F.incl (m + 1) (fderiv ℝ (C.M.NS (m + 1)) (lacLift hx (m + 1)) v (ξ (m + 1 + 1))) =
      fderiv ℝ (C.M.NS m) (lacLift hx m) (E.incl m v) (ξ (m + 1))
    rw [← incl_lacLift hx m]
    refine lac_fderiv_compat (E.incl m) (F.incl (m + 1)) (ContinuousLinearMap.id ℝ _)
      (ξ (m + 1 + 1)) (ξ (m + 1)) (((C.M.cdS (m + 1)).differentiable (by simp)) _)
      (((C.M.cdS m).differentiable (by simp)) _) (fun z => ?_) v
    apply F.toBase_injective (m + 1)
    rw [ContinuousLinearMap.id_apply, ← F.toBase_succ, C.M.compS, C.M.compS, E.toBase_succ,
      toBase_lacLift, toBase_lacLift]

/-- The base map of `plusOp`, read in `F`: `(DN(x) h) f(Φ x)`. -/
lemma plusOp_zero {x : E 0} (hx : x ∈ E.smooth) (v : E 0) :
    F.incl 0 (C.plusOp hf hx 0 v) =
      fderiv ℝ (C.M.NL 0) (lacLift hx 0) v (f (C.Φ x)) := by
  set ξ := lacLift (hf.map_smooth (C.lvlΦ.map_smooth hx))
  change F.incl 0 (fderiv ℝ (C.M.NS 0) (lacLift hx 0) v (ξ 1)) = _
  have hξ : F.incl 0 (ξ 1) = f (C.Φ x) := by
    have := toBase_lacLift (hf.map_smooth (C.lvlΦ.map_smooth hx)) 1
    rw [F.toBase_succ] at this
    exact this
  rw [← hξ]
  refine lac_fderiv_compat (ContinuousLinearMap.id ℝ (E 0)) (F.incl 0)
    (ContinuousLinearMap.id ℝ (F 0)) (ξ 1) (F.incl 0 (ξ 1))
    (((C.M.cdS 0).differentiable (by simp)) (lacLift hx 0))
    (((C.M.cdL 0).differentiable (by simp)) (lacLift hx 0)) (fun z => ?_) v
  have e := C.M.compS 0 z (ξ 1)
  rw [F.toBase_succ, F.toBase_succ, ScScale.toBase_zero, ScScale.toBase_zero,
    ScScale.toBase_zero] at e
  rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, e]

omit hf in
lemma lacLift_zero {x : E 0} (hx : x ∈ E.smooth) : lacLift hx 0 = x := toBase_lacLift hx 0

omit hf in
/-- A point of `U'_1` goes to a point of `U_1`. -/
lemma mem_lvl_Φ {U : Set (E 0)} {x : E 1} (hx : x ∈ E.lvlSet (C.dom U) 1) :
    levelMap C.Φ 1 x ∈ E.lvlSet U 1 := by
  rw [ScBanach.mem_lvlSet, C.lvlΦ.toBase]; exact hx.2

omit hf in
lemma smooth_Φ {x : E 1} (hs : x ∈ E.smoothLvl 1) : levelMap C.Φ 1 x ∈ E.smoothLvl 1 := by
  change E.toBase 1 (levelMap C.Φ 1 x) ∈ E.smooth
  rw [C.lvlΦ.toBase]; exact C.lvlΦ.map_smooth hs

/-- **The linearizations of the changed map**: at a smooth point `x` of `U'`,
`Dg(x) = N(x) ∘ Df(Φ x) ∘ DΦ(x) + (h ↦ (DN(x) h) f(Φ x))`, the last term an sc⁺-operator; so
`Dg(x)` is sc-Fredholm with the index of `Df(Φ x)` when `Df(Φ x)` is sc-Fredholm. -/
theorem derivOpAt_fredholm {U : Set (E 0)} (hU : IsOpen U) (hfs : IsScSmooth U f)
    (hgs : IsScSmooth (C.dom U) (C.g f)) {x : E 1} (hx : x ∈ E.lvlSet (C.dom U) 1)
    (hs : x ∈ E.smoothLvl 1) (hF : IsScFredholm (derivOpAt hfs (C.mem_lvl_Φ hx) (C.smooth_Φ hs))) :
    IsScFredholm (derivOpAt hgs hx hs) ∧
      scIndex (derivOpAt hgs hx hs) = scIndex (derivOpAt hfs (C.mem_lvl_Φ hx) (C.smooth_Φ hs)) := by
  set x0 := E.toBase 1 x with hx0
  have hs0 : x0 ∈ E.smooth := hs
  have hxW : x0 ∈ C.W := hx.1
  set Lf := derivOpAt hfs (C.mem_lvl_Φ hx) (C.smooth_Φ hs)
  set SI := C.derivIso hs0 hxW
  set TI := C.mulIso hf hs0
  set P := C.plusOp hf hs0
  set Lc : ScOperator E F := TI.toScOperator.comp (Lf.comp SI.toScOperator)
  have hconj : ∀ v, Lc 0 v = TI 0 (Lf 0 ((SI.symm 0).symm v)) := fun v => by
    change _ = TI 0 (Lf 0 (((SI 0).symm).symm v))
    rw [ContinuousLinearEquiv.symm_symm]
    rfl
  have hLc := isScFredholm_of_conj SI.symm TI hconj hF
  have hΦd : DifferentiableAt ℝ C.Φ x0 := (C.lvlΦ.contDiff.differentiable (by simp)) x0
  have hfd : DifferentiableAt ℝ f (C.Φ x0) := (hf.contDiff.differentiable (by simp)) _
  have hNd : DifferentiableAt ℝ (C.M.NL 0) x0 := ((C.M.cdL 0).differentiable (by simp)) x0
  have hgd : HasFDerivAt (C.g f) ((C.M.NL 0 x0).comp ((fderiv ℝ f (C.Φ x0)).comp
      (fderiv ℝ C.Φ x0)) + (fderiv ℝ (C.M.NL 0) x0).flip (f (C.Φ x0))) x0 :=
    hNd.hasFDerivAt.clm_apply (hfd.hasFDerivAt.comp x0 hΦd.hasFDerivAt)
  have heq : derivOpAt hgs hx hs = Lc + P.toScOperator := by
    refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
    rw [← (C.lvl_g hf).fderiv_levelMap (C.isOpen_dom hU) hgs hx hs 0 (p₀ := x0) rfl,
      funext (levelMap_zero (C.g f)), hgd.fderiv]
    have hLf : Lf 0 = fderiv ℝ f (C.Φ x0) := by
      rw [← hf.fderiv_levelMap hU hfs (C.mem_lvl_Φ hx) (C.smooth_Φ hs) 0 (p₀ := C.Φ x0)
        (C.lvlΦ.toBase 1 x).symm, funext (levelMap_zero f)]
    have hSI : SI 0 v = fderiv ℝ C.Φ x0 v := by
      change fderiv ℝ (levelMap C.Φ 0) (lacLift hs0 0) v = _
      rw [lacLift_zero, funext (levelMap_zero C.Φ)]
    have hP := C.plusOp_zero hf hs0 v
    rw [lacLift_zero] at hP
    rw [ScOperator.add_apply]
    change _ = C.M.NL 0 (lacLift hs0 0) (Lf 0 (SI 0 v)) + F.incl 0 (P 0 v)
    rw [hP, hSI, hLf, lacLift_zero]
    rfl
  refine ⟨heq ▸ proposition_1_1_11_preprint hLc.1 P, ?_⟩
  rw [heq, proposition_1_1_11_index hLc.1 P, hLc.2]

/-! ### Propositions 4.23, 4.25 and 4.8 -/

/-- **Proposition 4.23 for the changed map** on `U'` (`A = 0`, `H` the whole space). -/
theorem prop_4_23 {U : Set (E 0)} (hU : IsOpen U) (hfs : IsScSmooth U f)
    (h : Prop_4_23 U f ⊥ ⊤ hfs) (hgs : IsScSmooth (C.dom U) (C.g f)) :
    Prop_4_23 (C.dom U) (C.g f) ⊥ ⊤ hgs := by
  have hF := fun (x : E 1) (hx : x ∈ E.lvlSet (C.dom U) 1) (hs : x ∈ E.smoothLvl 1) =>
    C.derivOpAt_fredholm hf hU hfs hgs hx hs (h.1.1 _ _ _)
  have hg := C.lvl_g hf
  refine ⟨⟨fun x hx hs => (hF x hx hs).1, fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 hg.cd,
    ncLoc_prop_4_23_3_of hg.mem hg.cd (C.isOpen_dom hU) fun m p₀ hp hsm => ?_⟩
  · rw [(hF x hx hs).2, (hF x' hx' hs').2]
    exact h.1.2 _ _ _ _ _ _
  · obtain ⟨x, hx1⟩ := (E.mem_smooth_iff.1 hsm) 1
    have hx : x ∈ E.lvlSet (C.dom U) 1 := by rw [ScBanach.mem_lvlSet, hx1]; exact hp
    have hs : x ∈ E.smoothLvl 1 := by
      change E.toBase 1 x ∈ (E.smooth : Set (E 0)); rw [hx1]; exact hsm
    rw [hg.fderiv_levelMap (C.isOpen_dom hU) hgs hx hs m hx1.symm]
    obtain ⟨s⟩ := (hF x hx hs).1
    exact s.isFredholm m

/-- **Proposition 4.25 for the changed map** on `U'`. -/
theorem prop_4_25 {U : Set (E 0)} (hU : IsOpen U) : Prop_4_25 (C.dom U) (C.g f) ⊥ ⊤ :=
  (C.lvl_g hf).prop_4_25 (C.isOpen_dom hU)

/-- **Proposition 4.8 for the changed map** on `U'`. -/
theorem prop_4_8 {U : Set (E 0)} (hU : IsOpen U) (h0 : (0 : E 0) ∈ U) (hfs : IsScSmooth U f)
    (h : Prop_4_23 U f ⊥ ⊤ hfs) (hgs : IsScSmooth (C.dom U) (C.g f)) :
    Prop_4_8 (C.dom U) (C.g f) :=
  ncLoc_prop_4_8 (C.isOpen_dom hU) (C.zero_mem_dom h0) hgs (C.prop_4_23 hf hU hfs h hgs)
    (C.prop_4_25 hf hU)

/-- **The four propositions for the changed map**, from Propositions 4.7 and 4.23 for `f`: on
`U' = W ∩ Φ⁻¹(U)`, Propositions 4.7, 4.23, 4.25 and 4.8 hold for `g = N(·) f(Φ ·)`, and the
index of `Dg(x)` is the index of `Df(Φ x)`. -/
theorem props {U : Set (E 0)} (hU : IsOpen U) (h0 : (0 : E 0) ∈ U) (hfs : IsScSmooth U f)
    (h47 : Prop_4_7 U f) (h423 : Prop_4_23 U f ⊥ ⊤ hfs) :
    ∃ hgs : IsScSmooth (C.dom U) (C.g f),
      IsOpen (C.dom U) ∧ (0 : E 0) ∈ C.dom U ∧
      Prop_4_7 (C.dom U) (C.g f) ∧ Prop_4_23 (C.dom U) (C.g f) ⊥ ⊤ hgs ∧
      Prop_4_25 (C.dom U) (C.g f) ⊥ ⊤ ∧ Prop_4_8 (C.dom U) (C.g f) ∧
      ∀ (x : E 1) (hx : x ∈ E.lvlSet (C.dom U) 1) (hs : x ∈ E.smoothLvl 1),
        scIndex (derivOpAt hgs hx hs) =
          scIndex (derivOpAt hfs (C.mem_lvl_Φ hx) (C.smooth_Φ hs)) := by
  have hgs := (C.lvl_g hf).isScSmooth (C.isOpen_dom hU)
  exact ⟨hgs, C.isOpen_dom hU, C.zero_mem_dom h0, C.prop_4_7 hf hU h47,
    C.prop_4_23 hf hU hfs h423 hgs, C.prop_4_25 hf hU, C.prop_4_8 hf hU h0 hfs h423 hgs,
    fun x hx hs => (C.derivOpAt_fredholm hf hU hfs hgs hx hs (h423.1.1 _ _ _)).2⟩

end LacChange

end Change

/-! ## 4. A witness on `ℝ` -/

section Witness

/-- A smooth function of `ℝ` has `C^∞` level maps for the constant sc-structure. -/
lemma lacLvl_Er {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : LacLvl (E := Er) (F := Er) φ where
  mem m x := ⟨φ x, by rw [ScBanach.const_toBase, ScBanach.const_toBase]⟩
  cd m := by
    have e : levelMap (E := Er) (F := Er) φ m = φ := funext fun x =>
      levelMap_eq_of_toBase_eq (by rw [ScBanach.const_toBase, ScBanach.const_toBase])
    rw [e]; exact hφ

/-- The multiplier `ξ ↦ e^{c x} ξ` on `ℝ`. -/
def lacExpMul (c : ℝ) : LacMul Er Er where
  NL _ x := Real.exp (c * x) • ContinuousLinearMap.id ℝ ℝ
  NS _ x := Real.exp (c * x) • ContinuousLinearMap.id ℝ ℝ
  cdL _ := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul contDiff_const
  cdS _ := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul contDiff_const
  compL m x ξ := by rw [ScBanach.const_toBase, ScBanach.const_toBase, ScBanach.const_toBase]
  compS m x ξ := by rw [ScBanach.const_toBase, ScBanach.const_toBase, ScBanach.const_toBase]

/-- **A change of coordinates on `ℝ`**: `Φ = sinh` (inverse `arsinh`), `N(x) = eˣ`. -/
def lacSinh : LacChange Er Er where
  Φ := Real.sinh
  Ψ := Real.arsinh
  lvlΦ := lacLvl_Er Real.contDiff_sinh
  lvlΨ := lacLvl_Er Real.contDiff_arsinh
  W := univ
  W' := univ
  isOpen_W := isOpen_univ
  isOpen_W' := isOpen_univ
  zero_mem := mem_univ _
  Φ_zero := Real.sinh_zero
  mapsTo_Φ := mapsTo_univ _ _
  mapsTo_Ψ := mapsTo_univ _ _
  left x _ := Real.arsinh_sinh x
  right y _ := Real.sinh_arsinh y
  M := lacExpMul 1
  M' := lacExpMul (-1)
  inv x ξ := by
    change Real.exp (-1 * x) * (Real.exp (1 * x) * ξ) = ξ
    rw [← mul_assoc, ← Real.exp_add]; simp
  inv' x ξ := by
    change Real.exp (1 * x) * (Real.exp (-1 * x) * ξ) = ξ
    rw [← mul_assoc, ← Real.exp_add]; simp

/-- `sinh` is not linear: `sinh 2 ≠ 2 sinh 1`. -/
lemma sinh_two_ne : Real.sinh 2 ≠ 2 * Real.sinh 1 := by
  have h := Real.sinh_two_mul 1
  rw [mul_one] at h
  rw [h]
  have hc : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  intro e
  nlinarith

/-- **The hypotheses are not vacuous**: for the change `Φ = sinh`, `N(x) = eˣ` of `ℝ` (with `Φ`
not linear) and `f = id`, the four propositions hold for `g(x) = eˣ sinh x` on `ℝ`. -/
theorem lac_witness :
    Real.sinh 2 ≠ 2 * Real.sinh 1 ∧
    ∃ hgs : IsScSmooth (lacSinh.dom univ) (lacSinh.g (E := Er) (F := Er) id),
      Prop_4_7 (lacSinh.dom univ) (lacSinh.g id) ∧
      Prop_4_23 (lacSinh.dom univ) (lacSinh.g id) ⊥ ⊤ hgs ∧
      Prop_4_25 (lacSinh.dom univ) (lacSinh.g id) ⊥ ⊤ ∧
      Prop_4_8 (lacSinh.dom univ) (lacSinh.g id) := by
  obtain ⟨hgs, -, -, h47, h423, h425, h48, -⟩ := lacSinh.props (lacLvl_Er contDiff_id)
    isOpen_univ (mem_univ _) isScSmooth_id_Er prop_4_7_id prop_4_23_id
  exact ⟨sinh_two_ne, hgs, h47, h423, h425, h48⟩

end Witness

end GWMemoir
