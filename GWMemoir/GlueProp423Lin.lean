import GWMemoir.LinearModel

/-!
# Families of sc-operators over a gluing parameter: Propositions 4.7, 4.23, 4.25, 4.8

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§4.2–4.6
(pp. 101–134), for a filled section of the form `f(a, η) = T_a η` on
`O = {|a| < r} ⊂ ℂ ⊕ E`, where `a ↦ T_a` is a family of sc-operators `E → F`.  This is the
shape of the filled section near a nodal constant map (`GWMemoir.GlueProp423`): the section
vanishes at `η = 0` and is linear in `η`.

## What is formalized

* `linFamDom E = ℂ ⊕ E`, `linFamU E r = {|a| < r}`, `linFamMap T (a, η) = T_a η`.
* `scDeriv_linFam_snd`, `levelDeriv_linFam_snd`: for `f` sc-smooth, the derivative of `f`
  along `0 ⊕ E` at `(a, η)` is `T_a`, on every level; `scDeriv_linFam_fst_zero`: along `ℂ ⊕ 0`
  at `(a, 0)` it is `0`.
* `isScFredholm_derivOpAt_linFam`: at a smooth point the linearization is sc-Fredholm of index
  `ind T_a + 2` (the `a`-column has finite rank and smooth values).
* `LinFamCompact`: the compactness property of the family along convergent parameters.
* **`prop_4_7_linFam`, `prop_4_23_linFam`, `prop_4_25_linFam`, `prop_4_8_linFam`**: Propositions
  4.7, 4.23 (`A = ℂ ⊕ 0`, `H = 0 ⊕ E`), 4.25 and 4.8 for `f`, given that `f` is sc-smooth, that
  each `T_a` is sc-Fredholm of a fixed index, and (for bullet (3) of 4.23) `LinFamCompact`.
* `linFamCompactAt_of_bounds`: the compactness at a limit parameter, for `T_a = S_a ∘ (D + K_a)`
  with `D` sc-Fredholm, `S_a` sc-isomorphisms, `K_a` sc⁺, and bounds on `S_a⁻¹` (levels `m`,
  `m+1`) and on `K_a : E_m → F_{m+1}` along the sequence.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace GWMemoir

open Polyfold

variable {E F : ScBanach}

/-! ## 1. The domain `ℂ ⊕ E` -/

/-- `ℂ ⊕ E`, the gluing parameter and the section. -/
abbrev linFamDom (E : ScBanach) : ScBanach := (ScBanach.const ℂ).prod E

/-- `{|a| < r} ⊂ ℂ ⊕ E`. -/
def linFamU (E : ScBanach) (r : ℝ) : Set ((linFamDom E) 0) := {p | ‖p.1‖ < r}

/-- The filled section `(a, η) ↦ T_a η`. -/
def linFamMap (T : ℂ → ScOperator E F) (p : (linFamDom E) 0) : F 0 := T p.1 0 p.2

variable {r : ℝ}

lemma isOpen_linFamU : IsOpen (linFamU E r) :=
  isOpen_lt (continuous_norm.comp continuous_fst) continuous_const

lemma linFamDom_toBase (m : ℕ) (p : (linFamDom E) m) :
    (linFamDom E).toBase m p = ((p.1, E.toBase m p.2) : (linFamDom E) 0) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

lemma mem_lvlSet_linFamU {m : ℕ} {p : (linFamDom E) m} :
    p ∈ (linFamDom E).lvlSet (linFamU E r) m ↔ ‖p.1‖ < r := by
  rw [ScBanach.mem_lvlSet, linFamDom_toBase]; rfl

lemma shift_toBase_fst (m : ℕ) (p : (linFamDom E) (m + 1)) :
    ((linFamDom E).shift.toBase m p).1 = p.1 := by
  have h := (linFamDom E).shift_toBase m p
  rw [linFamDom_toBase, linFamDom_toBase] at h
  exact (congrArg Prod.fst h).symm

variable (T : ℂ → ScOperator E F)

lemma levelMap_linFamMap (m : ℕ) (p : (linFamDom E) m) :
    levelMap (linFamMap T) m p = T p.1 m p.2 :=
  levelMap_eq_of_toBase_eq (by rw [linFamDom_toBase, (T p.1).toBase_comm]; rfl)

/-! ## 2. The derivative along `0 ⊕ E` and along `ℂ ⊕ 0` -/

/-- The derivative along a line. -/
lemma hasDerivAt_line {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : X → Y} {L : X →L[ℝ] Y} {x : X}
    (h : HasFDerivAt φ L x) (v : X) :
    HasDerivAt (fun t : ℝ => φ (x + t • v)) (L v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt φ L (x + (0 : ℝ) • v) := by simpa using h
  exact h2.comp_hasDerivAt (0 : ℝ) h1

variable {T}

lemma hasFDerivAt_linFam (hf : IsScSmooth (linFamU E r) (linFamMap T)) {x : (linFamDom E) 1}
    (hx : x ∈ (linFamDom E).lvlSet (linFamU E r) 1) :
    HasFDerivAt (linFamMap T ∘ (linFamDom E).toBase 1)
      ((scDeriv (linFamU E r) (linFamMap T) x).comp ((linFamDom E).toBase 1)) x :=
  (hf.isSc1.isSc1With_scDeriv.hasFDerivWithinAt x hx).hasFDerivAt
    ((ScBanach.isOpen_lvlSet _ isOpen_linFamU 1).mem_nhds hx)

/-- **The derivative along `0 ⊕ E` is `T_a`**: `Df(a, η)(0, h) = T_a h`. -/
theorem scDeriv_linFam_snd (hf : IsScSmooth (linFamU E r) (linFamMap T)) {x : (linFamDom E) 1}
    (hx : x ∈ (linFamDom E).lvlSet (linFamU E r) 1) (h : E 0) :
    scDeriv (linFamU E r) (linFamMap T) x ((0 : ℂ), h) = T x.1 0 h := by
  set D := scDeriv (linFamU E r) (linFamMap T) x
  have hk : ∀ k : E 1, D ((0 : ℂ), E.toBase 1 k) = T x.1 0 (E.toBase 1 k) := fun k => by
    have h1 := hasDerivAt_line (hasFDerivAt_linFam hf hx) (((0 : ℂ), k) : (linFamDom E) 1)
    have e : (fun t : ℝ => (linFamMap T ∘ (linFamDom E).toBase 1) (x + t • ((0 : ℂ), k))) =
        fun t : ℝ => T x.1 0 (E.toBase 1 x.2) + t • T x.1 0 (E.toBase 1 k) := by
      funext t
      rw [Function.comp_apply, map_add, map_smul, linFamDom_toBase, linFamDom_toBase]
      simp [linFamMap]
    rw [e] at h1
    have h2 : HasDerivAt (fun t : ℝ => T x.1 0 (E.toBase 1 x.2) + t • T x.1 0 (E.toBase 1 k))
        (T x.1 0 (E.toBase 1 k)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T x.1 0 (E.toBase 1 k))).const_add
        (T x.1 0 (E.toBase 1 x.2))
    have := h1.unique h2
    rw [ContinuousLinearMap.comp_apply, linFamDom_toBase] at this
    exact this
  have hd : DenseRange (E.toBase 1) := E.denseRange_inclK 0 1
  have := hd.equalizer (g := fun h => D ((0 : ℂ), h)) (h := fun h => T x.1 0 h)
    (D.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    (T x.1 0).continuous (funext hk)
  exact congrFun this h

/-- **The derivative along `ℂ ⊕ 0` at `(a, 0)` vanishes**: `f(a, 0) = 0`. -/
theorem scDeriv_linFam_fst_zero (hf : IsScSmooth (linFamU E r) (linFamMap T))
    {x : (linFamDom E) 1} (hx : x ∈ (linFamDom E).lvlSet (linFamU E r) 1) (hx2 : x.2 = 0)
    (b : ℂ) : scDeriv (linFamU E r) (linFamMap T) x (b, 0) = 0 := by
  have h1 := hasDerivAt_line (hasFDerivAt_linFam hf hx) ((b, 0) : (linFamDom E) 1)
  have e : (fun t : ℝ => (linFamMap T ∘ (linFamDom E).toBase 1) (x + t • (b, 0))) =
      fun _ : ℝ => (0 : F 0) := by
    funext t
    rw [Function.comp_apply, map_add, map_smul, linFamDom_toBase, linFamDom_toBase]
    simp [linFamMap, hx2]
  rw [e] at h1
  have := h1.unique (hasDerivAt_const (0 : ℝ) (0 : F 0))
  rw [ContinuousLinearMap.comp_apply, linFamDom_toBase] at this
  simpa using this

/-- **The level operators along `0 ⊕ E`**: `Df(a, η)(0, h) = T_a h` on level `m`. -/
theorem levelDeriv_linFam_snd (hf : IsScSmooth (linFamU E r) (linFamMap T)) {m : ℕ}
    {x : (linFamDom E) (m + 1)} (hx : x ∈ (linFamDom E).lvlSet (linFamU E r) (m + 1))
    (h : E m) :
    levelDeriv (scDeriv (linFamU E r) (linFamMap T)) m x ((0 : ℂ), h) = T x.1 m h := by
  apply F.toBase_injective m
  rw [hf.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx, linFamDom_toBase]
  have hx' : (linFamDom E).shift.toBase m x ∈ (linFamDom E).lvlSet (linFamU E r) 1 :=
    (linFamDom E).mem_lvlSet_shift_toBase.2 hx
  change scDeriv (linFamU E r) (linFamMap T) ((linFamDom E).shift.toBase m x)
    ((0 : ℂ), E.toBase m h) = _
  rw [scDeriv_linFam_snd hf hx', shift_toBase_fst, (T x.1).toBase_comm]

/-! ## 3. Fredholm operators with a finite-dimensional parameter -/

section CompSnd

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : X →L[ℝ] Y)

/-- The kernel of `(b, x) ↦ u x` is `ℂ × ker u`. -/
def kerCompSndEquiv :
    LinearMap.ker ((u.comp (ContinuousLinearMap.snd ℝ ℂ X) : ℂ × X →L[ℝ] Y) : ℂ × X →ₗ[ℝ] Y)
      ≃ₗ[ℝ] ℂ × LinearMap.ker (u : X →ₗ[ℝ] Y) where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma range_comp_snd :
    LinearMap.range ((u.comp (ContinuousLinearMap.snd ℝ ℂ X) : ℂ × X →L[ℝ] Y) : ℂ × X →ₗ[ℝ] Y) =
      LinearMap.range (u : X →ₗ[ℝ] Y) := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', Prod.exists, exists_const]

/-- `(b, x) ↦ u x` is Fredholm when `u` is. -/
theorem isFredholm_comp_snd (hu : u.IsFredholm) :
    (u.comp (ContinuousLinearMap.snd ℝ ℂ X)).IsFredholm := by
  have := hu.finite_ker
  refine isFredholm_of_banach _ ?_ ?_ ?_
  · exact LinearEquiv.finiteDimensional (kerCompSndEquiv u).symm
  · change IsClosed (LinearMap.range ((u.comp (ContinuousLinearMap.snd ℝ ℂ X) : ℂ × X →L[ℝ] Y) :
      ℂ × X →ₗ[ℝ] Y) : Set Y)
    rw [range_comp_snd]; exact hu.isClosed_range
  · change (LinearMap.range ((u.comp (ContinuousLinearMap.snd ℝ ℂ X) : ℂ × X →L[ℝ] Y) :
      ℂ × X →ₗ[ℝ] Y)).CoFG
    rw [range_comp_snd]; exact hu.finite_coker

/-- `ind((b, x) ↦ u x) = 2 + ind u`. -/
theorem fredholmIndex_comp_snd (hu : u.IsFredholm) :
    fredholmIndex (u.comp (ContinuousLinearMap.snd ℝ ℂ X)) = 2 + fredholmIndex u := by
  have := hu.finite_ker
  unfold fredholmIndex linIndex
  rw [(kerCompSndEquiv u).finrank_eq, range_comp_snd, Module.finrank_prod,
    Complex.finrank_real_complex]
  push_cast
  ring

end CompSnd

/-! ## 4. The linearization at a smooth point -/

lemma mem_smooth_fst (b : ℂ) : ((b, 0) : (linFamDom E) 0) ∈ (linFamDom E).smooth := by
  rw [ScScale.mem_smooth_iff]
  intro m
  exact ⟨((b, 0) : (linFamDom E) m), by rw [linFamDom_toBase, map_zero]⟩

lemma scDeriv_linFam_apply (hf : IsScSmooth (linFamU E r) (linFamMap T)) {x : (linFamDom E) 1}
    (hx : x ∈ (linFamDom E).lvlSet (linFamU E r) 1) (p : (linFamDom E) 0) :
    scDeriv (linFamU E r) (linFamMap T) x p =
      T x.1 0 p.2 + scDeriv (linFamU E r) (linFamMap T) x (p.1, 0) := by
  have e : p = ((0 : ℂ), p.2) + (p.1, 0) := by ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, scDeriv_linFam_snd hf hx]

/-- **Bullet (1) of Proposition 4.23 for the family**: at a smooth point `(a, η)` the
linearization is sc-Fredholm, of index `ind T_a + 2`. -/
theorem isScFredholm_derivOpAt_linFam (hf : IsScSmooth (linFamU E r) (linFamMap T))
    {x : (linFamDom E) 1} (hx : x ∈ (linFamDom E).lvlSet (linFamU E r) 1)
    (hs : x ∈ (linFamDom E).smoothLvl 1) (hT : IsScFredholm (T x.1)) :
    IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = scIndex (T x.1) + 2 := by
  set L := derivOpAt hf hx hs with hL
  set c : ℂ →L[ℝ] F 0 := (L 0).comp (ContinuousLinearMap.inl ℝ ℂ (E 0)) with hc
  have hL0 : L 0 = (T x.1 0).comp (ContinuousLinearMap.snd ℝ ℂ (E 0)) +
      c.comp (ContinuousLinearMap.fst ℝ ℂ (E 0)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    rw [hL, derivOpAt_zero, scDeriv_linFam_apply hf hx]
    simp [hc, hL, derivOpAt_zero]
  have hcomp : IsCompactOperator (c.comp (ContinuousLinearMap.fst ℝ ℂ (E 0))) :=
    (isCompactOperator_of_finiteDimensional_range c).comp_clm _
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hF0 : (L 0).IsFredholm := by
    rw [hL0]; exact isFredholm_add_isCompactOperator (isFredholm_comp_snd _ hF) hcomp
  have hsm : ∀ b, c b ∈ F.smooth := fun b => L.map_smooth (mem_smooth_fst b)
  refine ⟨isScFredholm_of_isRegularizing hF0 fun m e he => ?_, ?_⟩
  · have hc' : c e.1 ∈ range (F.toBase m) := (ScScale.mem_smooth_iff _).1 (hsm e.1) m
    have hT' : T x.1 0 e.2 ∈ range (F.toBase m) := by
      obtain ⟨y₁, hy₁⟩ := he
      obtain ⟨y₂, hy₂⟩ := hc'
      refine ⟨y₁ - y₂, ?_⟩
      rw [map_sub, hy₁, hy₂, hL0]
      simp
    obtain ⟨y, hy⟩ := hreg m e.2 hT'
    exact ⟨((e.1, y) : (linFamDom E) m), by rw [linFamDom_toBase, hy]⟩
  · rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, hL0,
      fredholmIndex_add_isCompactOperator (isFredholm_comp_snd _ hF) hcomp,
      fredholmIndex_comp_snd _ hF]
    ring

/-! ## 5. Propositions 4.7, 4.23, 4.25, 4.8 for the family -/

/-- `A = ℂ ⊕ 0`, the parameter directions. -/
def linFamA (E : ScBanach) : Submodule ℝ ((linFamDom E) 0) := (⊤ : Submodule ℝ ℂ).prod ⊥

/-- `H = 0 ⊕ E`, the section directions. -/
def linFamH (E : ScBanach) : Submodule ℝ ((linFamDom E) 0) := (⊥ : Submodule ℝ ℂ).prod ⊤

lemma fst_eq_zero_of_mem_H {m : ℕ} {h : (linFamDom E) m} (hh : h ∈ (linFamDom E).levelSub (linFamH E) m) :
    h.1 = 0 := by
  rw [ScBanach.mem_levelSub, linFamDom_toBase] at hh
  exact (Submodule.mem_bot ℝ).1 hh.1

lemma snd_eq_zero_of_mem_A {m : ℕ} {a : (linFamDom E) m}
    (ha : (linFamDom E).toBase m a ∈ linFamA E) : a.2 = 0 := by
  rw [linFamDom_toBase] at ha
  exact E.toBase_injective m (by rw [map_zero]; exact (Submodule.mem_bot ℝ).1 ha.2)

lemma eq_of_mem_H {m : ℕ} {h : (linFamDom E) m} (hh : h ∈ (linFamDom E).levelSub (linFamH E) m) :
    h = ((0 : ℂ), h.2) := Prod.ext (fst_eq_zero_of_mem_H hh) rfl

lemma isScSplitting_linFam : (linFamDom E).IsScSplitting (linFamA E) (linFamH E) :=
  IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm E.isScSplitting_bot_top

instance : FiniteDimensional ℝ (linFamA E) := by
  refine FiniteDimensional.of_injective
    ({ toFun := fun p => p.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      linFamA E →ₗ[ℝ] ℂ) fun p q h => Subtype.ext (Prod.ext h ?_)
  rw [(Submodule.mem_bot ℝ).1 p.2.2, (Submodule.mem_bot ℝ).1 q.2.2]

/-- **The compactness of the family** (the analytic input of bullet (3) of Proposition 4.23):
along parameters `a_j → a₀` in `{|a| < r}`, a bounded sequence `h_j` in `E_m` with
`T_{a_j} h_j = y_j + z_j`, `y_j → 0` in `F_m`, `z_j` bounded in `F_{m+1}`, has a convergent
subsequence in `E_m`. -/
def LinFamCompactAt (T : ℂ → ScOperator E F) (r : ℝ) (a₀ : ℂ) : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℂ) (h : ℕ → E m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
    (∀ j, ‖a j‖ < r) → Tendsto a atTop (𝓝 a₀) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
    (∀ j, T (a j) m (h j) = y j + F.incl m (z j)) → Tendsto y atTop (𝓝 0) →
    (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
    ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀)

/-- `LinFamCompactAt` at every parameter of the disc. -/
def LinFamCompact (T : ℂ → ScOperator E F) (r : ℝ) : Prop := ∀ a₀ : ℂ, ‖a₀‖ < r → LinFamCompactAt T r a₀

/-- **Proposition 4.23 for the family** `(a, η) ↦ T_a η`, `A = ℂ ⊕ 0`, `H = 0 ⊕ E`: each `T_a` is
sc-Fredholm of index `d`, and the family has the compactness property. -/
theorem prop_4_23_linFam (hf : IsScSmooth (linFamU E r) (linFamMap T))
    (hT : ∀ a : ℂ, ‖a‖ < r → IsScFredholm (T a)) {d : ℤ}
    (hind : ∀ a : ℂ, ‖a‖ < r → scIndex (T a) = d) (hc : LinFamCompact T r) :
    Prop_4_23 (linFamU E r) (linFamMap T) (linFamA E) (linFamH E) hf := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩, fun m => ⟨1, one_pos, fun a ha _ => ?_⟩, ?_⟩
  · exact (isScFredholm_derivOpAt_linFam hf hx hs (hT _ (mem_lvlSet_linFamU.1 hx))).1
  · rw [(isScFredholm_derivOpAt_linFam hf hx hs (hT _ (mem_lvlSet_linFamU.1 hx))).2,
      (isScFredholm_derivOpAt_linFam hf hx' hs' (hT _ (mem_lvlSet_linFamU.1 hx'))).2,
      hind _ (mem_lvlSet_linFamU.1 hx), hind _ (mem_lvlSet_linFamU.1 hx')]
  · have e : (fun η : (linFamDom E).levelSub (linFamH E) m => levelMap (linFamMap T) m (a + η)) =
        fun η : (linFamDom E).levelSub (linFamH E) m => T a.1 m (a.2 + (η : (linFamDom E) m).2) :=
      funext fun η => by
      rw [levelMap_linFamMap, Prod.fst_add, fst_eq_zero_of_mem_H η.2, add_zero, Prod.snd_add]
    rw [e]
    exact ((T a.1 m).contDiff.comp (contDiff_const.add
      ((ContinuousLinearMap.snd ℝ ℂ (E m)).contDiff.comp
        ((linFamDom E).levelSub (linFamH E) m).subtypeL.contDiff))).contDiffOn
  · intro K _ _ _ m p p₀ h y z hp hp₀ hpt hh hhb hD hy hz
    have hp₀' : ‖p₀.1‖ < r := by
      have := hp₀; rw [linFamDom_toBase] at this; exact this
    have hat : Tendsto (fun j => (p j).1) atTop (𝓝 p₀.1) :=
      (continuous_fst.tendsto p₀).comp hpt
    have hD' : ∀ j, T (p j).1 m (h j).2 = y j + F.incl m (z j) := fun j => by
      rw [← levelDeriv_linFam_snd hf (hp j).2, ← eq_of_mem_H (hh j)]; exact hD j
    obtain ⟨M, hM⟩ := hhb
    obtain ⟨h₀, φ, hφ, hlim⟩ := hc p₀.1 hp₀' m (fun j => (p j).1) (fun j => (h j).2) y z
      (fun j => mem_lvlSet_linFamU.1 (hp j).2) hat
      ⟨M, fun j => (norm_snd_le (h j)).trans (hM j)⟩ hD' hy hz
    refine ⟨((0 : ℂ), h₀), φ, hφ, ?_⟩
    have e : h ∘ φ = fun j => (((0 : ℂ), (h (φ j)).2) : (linFamDom E) m) :=
      funext fun j => eq_of_mem_H (hh (φ j))
    rw [e]
    exact (tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds hlim

/-- **Proposition 4.25 for the family**: `D₃f(a, η) = T_a` does not depend on `η`. -/
theorem prop_4_25_linFam (hf : IsScSmooth (linFamU E r) (linFamMap T)) :
    Prop_4_25 (linFamU E r) (linFamMap T) (linFamA E) (linFamH E) := by
  intro m lam hlam
  refine ⟨1, one_pos, fun a _ _ ha η hη _ haη h hh => ?_⟩
  rw [eq_of_mem_H hh, levelDeriv_linFam_snd hf ha, levelDeriv_linFam_snd hf haη, Prod.fst_add,
    fst_eq_zero_of_mem_H hη, add_zero, sub_self, norm_zero]
  positivity

/-- **Proposition 4.7 for the family**: `f` is sc-smooth (given) and regularizing, since every `T_a`
is. -/
theorem prop_4_7_linFam (hf : IsScSmooth (linFamU E r) (linFamMap T))
    (hT : ∀ a : ℂ, ‖a‖ < r → IsScFredholm (T a)) : Prop_4_7 (linFamU E r) (linFamMap T) := by
  refine ⟨hf, fun m x hx hfx => ?_⟩
  rw [linFamDom_toBase] at hfx ⊢
  obtain ⟨y, hy⟩ := (hT x.1 (mem_lvlSet_linFamU.1 hx)).isRegularizing (m + 1) (E.toBase m x.2) hfx
  exact ⟨((x.1, y) : (linFamDom E) (m + 1)), by rw [linFamDom_toBase, hy]⟩

/-- **Proposition 4.8 for the family**, from Propositions 4.7, 4.23, 4.25 through
`memoir_proposition_4_8_of_4_23`, with `B = ℂ ⊕ ker T_0` and `X = 0 ⊕ X₀` (`X₀` the
sc-complement of `ker T_0`): `ker Df(0) = ℂ ⊕ ker T_0`, since `f(a, 0) = 0`. -/
theorem prop_4_8_linFam (hr : 0 < r) (hf : IsScSmooth (linFamU E r) (linFamMap T))
    (hT : ∀ a : ℂ, ‖a‖ < r → IsScFredholm (T a)) {d : ℤ}
    (hind : ∀ a : ℂ, ‖a‖ < r → scIndex (T a) = d) (hc : LinFamCompact T r) :
    Prop_4_8 (linFamU E r) (linFamMap T) := by
  obtain ⟨s⟩ := hT 0 (by simpa using hr)
  have := s.finite_K
  have h0 : (0 : (linFamDom E) 0) ∈ linFamU E r := by simpa [linFamU] using hr
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ ℂ).prod s.K) := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : s.K)), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ ℂ).prod s.K →ₗ[ℝ] ℂ × s.K)
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : E 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have h01 : (0 : (linFamDom E) 1) ∈ (linFamDom E).lvlSet (linFamU E r) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  refine memoir_proposition_4_8_of_4_23 isOpen_linFamU h0 (prop_4_7_linFam hf hT)
    (prop_4_23_linFam hf hT hind hc) (prop_4_25_linFam hf) isScSplitting_linFam
    (B := (⊤ : Submodule ℝ ℂ).prod s.K) (X := (⊥ : Submodule ℝ ℂ).prod s.X)
    (IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm s.splitE)
    (Submodule.prod_mono le_rfl bot_le) (Submodule.prod_mono le_rfl le_top) ?_
  intro p hp
  have hp' : scDeriv (linFamU E r) (linFamMap T) 0 p = 0 := hp
  rw [scDeriv_linFam_apply hf h01, scDeriv_linFam_fst_zero hf h01 rfl, add_zero] at hp'
  refine ⟨Submodule.mem_top, ?_⟩
  rw [s.ker_eq]
  exact hp'

end GWMemoir
