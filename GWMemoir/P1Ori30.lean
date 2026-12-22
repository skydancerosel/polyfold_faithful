import GWMemoir.P1Ori28
import GWMemoir.P1Ori29

/-!
# Orientations read as a constant frame of kernels, along a path

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); 2021 book,
Definition 6.6.12 and Theorem 6.6.13 (transport of orientations along sc-smooth paths).

Let `c` be a strong bundle chart with trivial retraction over an open set, `f` a section and
`o` an orientation of `DET(f, x)`.  For an operator `T ∈ Lin(f, x)` which is onto and whose kernel
is `N ⊆ E₀`, the value `o(T)` is a ray of `λ(N)`.

* **`P1okRd p hf w hn hw o T`**: `T ∈ Lin(f, x)` is onto with kernel `N`, and `o(T)` is the ray
  of the wedge of the basis `w` of `N`;
* **`p1okRd_seg`**: this property passes along segments of such operators with one kernel `N`;
* `p1ok_exists_section`: for an sc-smooth path `ψ` and an sc⁺-operator `A`, an sc⁺-section `S` of
  the pulled back bundle with `(f + S_t)(y) = f(y) - f(ψ_t) + A(y - ψ_t)` in the chart, near the
  path;
* **`p1okRd_path`**: if the operators `f'(ψ_t) + A` are onto with the same kernel `N`, a continuous
  orientation which is the ray of `w` at `f'(ψ_0) + A` is the ray of `w` at `f'(ψ_1) + A`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v

/-! ## 1. Rays of a constant frame -/

/-- **`o(T)` is the ray of the frame `w` of `N = i(ker T)`**, for an operator `T ∈ C` which is
onto and an orientation `o` of `DET` over `C`. -/
def P1okRdG {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}
    (o : LineOrientation (DetOn C hC)) (i : E →L[ℝ] V) (hi : Injective i) {N : Submodule ℝ V}
    [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N} (hn : n = finrank ℝ N)
    (hw : LinearIndependent ℝ w) (T : E →L[ℝ] F) : Prop :=
  ∃ (hTm : T ∈ C) (hTs : Surjective T) (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map
    (i : E →ₗ[ℝ] V) = N), surjRay hTs i hi hN (o ⟨T, hTm⟩) =
      rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw)

theorem p1okRdG_iff {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}
    (o : LineOrientation (DetOn C hC)) (i : E →L[ℝ] V) (hi : Injective i) {N : Submodule ℝ V}
    [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N} (hn : n = finrank ℝ N)
    (hw : LinearIndependent ℝ w) {T : E →L[ℝ] F} (hTm : T ∈ C) (hTs : Surjective T)
    (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V) = N) :
    P1okRdG o i hi hn hw T ↔ surjRay hTs i hi hN (o ⟨T, hTm⟩) =
      rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) :=
  ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hTm, hTs, hN, h⟩⟩

section Rd

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p : ChartPoint B x)

/-- **`o(T)` is the ray of the frame `w` of `N = ker T`**, for `T ∈ Lin(f, x)` onto. -/
def P1okRd (hf : B.IsScFredholmSection f) {N : Submodule ℝ (p.c.φ.model.E 0)}
    [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N} (hn : n = finrank ℝ N)
    (hw : LinearIndependent ℝ w) (o : p.Or f hf) (T : ↥p.T →L[ℝ] ↥p.K) : Prop :=
  P1okRdG o p.T.subtypeL Subtype.val_injective hn hw T

theorem p1okRd_iff (hf : B.IsScFredholmSection f) {N : Submodule ℝ (p.c.φ.model.E 0)}
    [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N} (hn : n = finrank ℝ N)
    (hw : LinearIndependent ℝ w) (o : p.Or f hf) {T : ↥p.T →L[ℝ] ↥p.K} (hTm : T ∈ p.linSet f)
    (hTs : Surjective T) (hN : (LinearMap.ker (T : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N) :
    P1okRd p hf hn hw o T ↔ surjRay hTs p.T.subtypeL Subtype.val_injective hN (o ⟨T, hTm⟩) =
      rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) :=
  p1okRdG_iff _ _ _ hn hw hTm hTs hN

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The embedding `v ↦ (v, 0)` of `N` onto `N × 0`. -/
def p1okEm (N : Submodule ℝ W) : N ≃ₗ[ℝ] N.map (ContinuousLinearMap.inl ℝ W (Fin 0 → ℝ) :
    W →ₗ[ℝ] W × (Fin 0 → ℝ)) :=
  Submodule.equivMapOfInjective _ (fun _ _ h => congrArg Prod.fst h) N

theorem p1okEm_coe (N : Submodule ℝ W) (v : N) : (p1okEm N v : W × (Fin 0 → ℝ)) = ((v : W), 0) :=
  rfl

instance p1okEm_fd (N : Submodule ℝ W) [FiniteDimensional ℝ N] : FiniteDimensional ℝ
    (N.map (ContinuousLinearMap.inl ℝ W (Fin 0 → ℝ) : W →ₗ[ℝ] W × (Fin 0 → ℝ))) :=
  Module.Finite.equiv (p1okEm N)

variable {Q : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]

/-- The constant family `N × 0`. -/
def p1okLam (Q : Type*) [TopologicalSpace Q] (N : Submodule ℝ W) [FiniteDimensional ℝ N] :
    SubspaceFamily Q (W × (Fin 0 → ℝ)) :=
  p1o3Const Q (N.map (ContinuousLinearMap.inl ℝ W (Fin 0 → ℝ) : W →ₗ[ℝ] W × (Fin 0 → ℝ)))
    (p1okEm N).finrank_eq.symm

/-- **Continuation in the constant family fixes the ray of a frame**, in both directions. -/
theorem p1ok_cont_iff {N : Submodule ℝ W} [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N}
    (hn : n = finrank ℝ N) (hw : LinearIndependent ℝ w) (q₀ q₁ : Q)
    {r₀ r₁ : Module.Ray ℝ (maxPow N)}
    (h : (p1okLam Q N).cont q₀ q₁ (Module.Ray.map (maxPowEquiv (p1okEm N)) r₀) =
      Module.Ray.map (maxPowEquiv (p1okEm N)) r₁) :
    r₀ = rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) ↔
      r₁ = rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) := by
  subst hn
  set r := rayOfNeZero ℝ (wedge w rfl) ((wedge_ne_zero_iff _).2 hw) with hr
  have hli : LinearIndependent ℝ (fun j => (p1okEm N (w j) : W × (Fin 0 → ℝ))) :=
    (hw.map' (p1okEm N).toLinearMap (p1okEm N).ker).map' (Submodule.subtype _)
      (Submodule.ker_subtype _)
  have hc := p1g_cont_const (p1okLam Q N) (fun j => (p1okEm N (w j) : W × (Fin 0 → ℝ)))
    (fun _ j => (p1okEm N (w j)).2) hli q₀ q₁
  have e : ∀ q, rayOfNeZero ℝ _ (p1g_wedge_ne_zero (p1okLam Q N)
      (fun j => (p1okEm N (w j) : W × (Fin 0 → ℝ))) q (fun j => (p1okEm N (w j)).2) hli) =
        Module.Ray.map (maxPowEquiv (p1okEm N)) r := fun q => by
    rw [hr, Module.Ray.map_apply]
    refine p1o3_ray_congr ?_ _ _
    exact (maxPowEquiv_wedge (p1okEm N) w rfl).symm
  replace hc : (p1okLam Q N).cont q₀ q₁ (Module.Ray.map (maxPowEquiv (p1okEm N)) r) =
      Module.Ray.map (maxPowEquiv (p1okEm N)) r :=
    (congrArg ((p1okLam Q N).cont q₀ q₁) (e q₀).symm).trans (hc.trans (e q₁))
  have hinj : Injective (Module.Ray.map (maxPowEquiv (p1okEm N))) :=
    (Module.Ray.map (maxPowEquiv (p1okEm N))).injective
  constructor
  · rintro rfl
    exact hinj (h.symm.trans hc)
  · rintro rfl
    exact hinj (((p1okLam Q N).contEquiv q₀ q₁).injective (h.trans hc.symm))

section Seg

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem p1ok_id_inj : Injective (ContinuousLinearMap.id ℝ E) := fun _ _ h => h

/-- `surjRay` with values in `λ(N)`, `N = i(ker T)`, is `surjRay` with values in `λ(ker T)`
followed by `λ(i)`. -/
theorem p1ok_surjRay_id {T : E →L[ℝ] F} (hTs : Surjective T) (i : E →L[ℝ] V) (hi : Injective i)
    {N : Submodule ℝ V} (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V) = N)
    {N₀ : Submodule ℝ E} (hN₀ : (LinearMap.ker (T : E →ₗ[ℝ] F)).map
      (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) = N₀) (e : N₀ ≃ₗ[ℝ] N)
    (he : ∀ v, (e v : V) = i v) (r : Module.Ray ℝ (fredholmDet T)) :
    surjRay hTs i hi hN r = Module.Ray.map (maxPowEquiv e)
      (surjRay hTs (ContinuousLinearMap.id ℝ E) p1ok_id_inj hN₀ r) := by
  have h1 : kerEquivOfMap T i hi hN =
      (kerEquivOfMap T (ContinuousLinearMap.id ℝ E) p1ok_id_inj hN₀).trans e :=
    LinearEquiv.ext fun v => Subtype.ext (by
      rw [LinearEquiv.trans_apply, he, coe_kerEquivOfMap, coe_kerEquivOfMap]; rfl)
  change Module.Ray.map (maxPowEquiv (kerEquivOfMap T i hi hN)) (Module.Ray.map _ r) =
    Module.Ray.map (maxPowEquiv e) (Module.Ray.map (maxPowEquiv (kerEquivOfMap T
      (ContinuousLinearMap.id ℝ E) p1ok_id_inj hN₀)) (Module.Ray.map _ r))
  rw [h1, ray_map_map (maxPowEquiv _) (maxPowEquiv e), ← maxPowEquiv_trans]

/-- `Φ_E` for the stabilization by `ℝ⁰`, for an operator which is onto with kernel `N₀`. -/
theorem p1ok_stab_zero {T : E →L[ℝ] F} (hT : T.IsFredholm) (hTs : Surjective T)
    {φ : (Fin 0 → ℝ) →L[ℝ] F} (hφ : Surjective (T.coprod φ)) {N₀ : Submodule ℝ E}
    [FiniteDimensional ℝ N₀] (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map
      (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) = N₀)
    {L : Submodule ℝ (E × (Fin 0 → ℝ))} [FiniteDimensional ℝ L] (e : N₀ ≃ₗ[ℝ] L)
    (he : ∀ v, (e v : E × (Fin 0 → ℝ)) = ((v : E), 0))
    (hL : L = LinearMap.ker ((T.coprod φ : E × (Fin 0 → ℝ) →L[ℝ] F) :
      E × (Fin 0 → ℝ) →ₗ[ℝ] F)) (r : Module.Ray ℝ (fredholmDet T)) :
    stabSign T • stabRayEquiv hT hφ (LinearEquiv.ofEq _ _ hL.symm) r =
      Module.Ray.map (maxPowEquiv e)
        (surjRay hTs (ContinuousLinearMap.id ℝ E) p1ok_id_inj hN r) := by
  rw [← stabRayEquiv_units_smul, stabRayEquiv_zero hT hTs hφ (LinearEquiv.ofEq _ _ hL.symm)
    ((kerEquivOfMap T (ContinuousLinearMap.id ℝ E) p1ok_id_inj hN).trans e) (fun v => ?_)]
  · change _ = Module.Ray.map (maxPowEquiv e) (Module.Ray.map (maxPowEquiv (kerEquivOfMap T
      (ContinuousLinearMap.id ℝ E) p1ok_id_inj hN)) (Module.Ray.map _ r))
    rw [ray_map_map (maxPowEquiv _) (maxPowEquiv e), ← maxPowEquiv_trans]
  · apply Subtype.ext
    rw [LinearEquiv.trans_apply, he, coe_kerEquivOfMap]
    exact coe_stabJ (φ := φ) v

/-- **A line orientation of `DET` over a set `C` of Fredholm operators, along a segment of
operators in `C` which are onto with one kernel `N₀`.** -/
theorem p1ok_seg_iff {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}
    (o : LineOrientation (DetOn C hC)) {N₀ : Submodule ℝ E} [FiniteDimensional ℝ N₀] {n : ℕ}
    {w : Fin n → N₀} (hn : n = finrank ℝ N₀) (hw : LinearIndependent ℝ w) (T : ℝ → E →L[ℝ] F)
    (hTc : Continuous T) (hTC : ∀ s ∈ Icc (0 : ℝ) 1, T s ∈ C)
    (hTs : ∀ s ∈ Icc (0 : ℝ) 1, Surjective (T s))
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, (LinearMap.ker (T s : E →ₗ[ℝ] F)).map
      (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) = N₀) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (h₁ : s₁ ∈ Icc (0 : ℝ) 1) :
    surjRay (hTs s₀ h₀) (ContinuousLinearMap.id ℝ E) p1ok_id_inj (hN s₀ h₀) (o ⟨T s₀, hTC s₀ h₀⟩) =
        rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) ↔
      surjRay (hTs s₁ h₁) (ContinuousLinearMap.id ℝ E) p1ok_id_inj (hN s₁ h₁)
          (o ⟨T s₁, hTC s₁ h₁⟩) =
        rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let φ : (Fin 0 → ℝ) →L[ℝ] F := 0
  have hφ : ∀ q : Icc (0 : ℝ) 1, Surjective ((T q).coprod φ) := fun q y => by
    obtain ⟨v, hv⟩ := hTs q q.2 y
    exact ⟨(v, 0), by rw [ContinuousLinearMap.coprod_apply, hv, map_zero, add_zero]⟩
  have hL : ∀ q : Icc (0 : ℝ) 1, (p1okLam (Icc (0 : ℝ) 1) N₀).L q = LinearMap.ker
      (((T q).coprod φ : E × (Fin 0 → ℝ) →L[ℝ] F) : E × (Fin 0 → ℝ) →ₗ[ℝ] F) := fun q => by
    ext ⟨v, μ⟩
    have hv : v ∈ N₀ ↔ T q v = 0 := by
      rw [← hN q q.2]
      exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun h => ⟨v, h, rfl⟩⟩
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 e
      change T q u + φ μ = 0
      rw [show φ μ = 0 from rfl, add_zero]
      exact (show u ∈ N₀ ↔ T q u = 0 from by
        rw [← hN q q.2]
        exact ⟨fun ⟨u', hu', e'⟩ => e' ▸ hu', fun h => ⟨u, h, rfl⟩⟩).1 hu
    · intro h
      have h' : T q v + φ μ = 0 := h
      rw [show φ μ = 0 from rfl, add_zero] at h'
      exact ⟨v, hv.2 h', Prod.ext rfl (Subsingleton.elim _ _)⟩
  have key := isLineOrientation_stabRay o (fun q : Icc (0 : ℝ) 1 => T q)
    (hTc.comp continuous_subtype_val) (fun q => hTC q q.2) (fun _ => φ) continuous_const hφ
    (p1okLam (Icc (0 : ℝ) 1) N₀) hL
  let O : LineOrientation (p1okLam (Icc (0 : ℝ) 1) N₀).det := ⟨_, key⟩
  have hc := (p1okLam (Icc (0 : ℝ) 1) N₀).cont_eq O ⟨s₀, h₀⟩ ⟨s₁, h₁⟩
  have hv : ∀ q : Icc (0 : ℝ) 1, O q = Module.Ray.map (maxPowEquiv (p1okEm N₀))
      (surjRay (hTs q q.2) (ContinuousLinearMap.id ℝ E) p1ok_id_inj (hN q q.2)
        (o ⟨T q, hTC q q.2⟩)) := fun q =>
    p1ok_stab_zero (hC _ (hTC q q.2)) (hTs q q.2) (hφ q) (hN q q.2)
      (L := (p1okLam (Icc (0 : ℝ) 1) N₀).L q) (p1okEm N₀) (fun _ => rfl) (hL q)
      (o ⟨T q, hTC q q.2⟩)
  exact p1ok_cont_iff (N := N₀) hn hw (⟨s₀, h₀⟩ : Icc (0 : ℝ) 1) ⟨s₁, h₁⟩
    ((congrArg _ (hv ⟨s₀, h₀⟩)).symm.trans (hc.trans (hv ⟨s₁, h₁⟩)))

/-- The kernel of `T`, embedded by the identity. -/
theorem p1ok_map_id (T : E →L[ℝ] F) : (LinearMap.ker (T : E →ₗ[ℝ] F)).map
    (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) = LinearMap.ker (T : E →ₗ[ℝ] F) :=
  Submodule.map_id _

/-- **`p1ok_seg_iff` with the kernels read in a larger space `V`.** -/
theorem p1ok_seg_iff_map {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}
    (o : LineOrientation (DetOn C hC)) (i : E →L[ℝ] V) (hi : Injective i) {N : Submodule ℝ V}
    [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N} (hn : n = finrank ℝ N)
    (hw : LinearIndependent ℝ w) (L : ℝ → E →L[ℝ] F)
    (hLc : Continuous L) (hLm : ∀ s ∈ Icc (0 : ℝ) 1, L s ∈ C)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, Surjective (L s))
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, (LinearMap.ker (L s : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V) = N)
    {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (0 : ℝ) 1) (h₁ : s₁ ∈ Icc (0 : ℝ) 1) :
    surjRay (hs s₀ h₀) i hi (hN s₀ h₀) (o ⟨L s₀, hLm s₀ h₀⟩) =
        rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) ↔
      surjRay (hs s₁ h₁) i hi (hN s₁ h₁) (o ⟨L s₁, hLm s₁ h₁⟩) =
        rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) := by
  set N₀ : Submodule ℝ E := LinearMap.ker (L s₀ : E →ₗ[ℝ] F) with hN₀
  have hNs : ∀ s ∈ Icc (0 : ℝ) 1, (LinearMap.ker (L s : E →ₗ[ℝ] F)).map
      (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) = N₀ := fun s hs' =>
    (p1ok_map_id _).trans (Submodule.map_injective_of_injective (f := (i : E →ₗ[ℝ] V)) hi
      ((hN s hs').trans (hN s₀ h₀).symm))
  let e : N₀ ≃ₗ[ℝ] N := (Submodule.equivMapOfInjective (i : E →ₗ[ℝ] V) hi N₀).trans
      (LinearEquiv.ofEq _ _ (hN s₀ h₀))
  have he : ∀ v, (e v : V) = i v := fun _ => rfl
  have : FiniteDimensional ℝ N₀ := Module.Finite.equiv e.symm
  have hn₀ : n = finrank ℝ N₀ := hn.trans e.finrank_eq.symm
  have hw₀ : LinearIndependent ℝ (fun j => e.symm (w j)) :=
    hw.map' e.symm.toLinearMap e.symm.ker
  have hr : Module.Ray.map (maxPowEquiv e) (rayOfNeZero ℝ (wedge (fun j => e.symm (w j)) hn₀)
      ((wedge_ne_zero_iff _).2 hw₀)) = rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) := by
    rw [Module.Ray.map_apply]
    refine p1o3_ray_congr ((maxPowEquiv_wedge e _ hn₀).trans ?_) _ _
    exact p1o3_wedge_congr (funext fun j => e.apply_symm_apply (w j)) _ _
  have key : ∀ s (hs' : s ∈ Icc (0 : ℝ) 1), (surjRay (hs s hs') i hi (hN s hs')
      (o ⟨L s, hLm s hs'⟩) = rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) ↔
        surjRay (hs s hs') (ContinuousLinearMap.id ℝ E) p1ok_id_inj
        (hNs s hs') (o ⟨L s, hLm s hs'⟩) = rayOfNeZero ℝ (wedge (fun j => e.symm (w j)) hn₀)
          ((wedge_ne_zero_iff _).2 hw₀)) := by
    intro s hs'
    have h1 := p1ok_surjRay_id (hs s hs') i hi (hN s hs') (hNs s hs') e he (o ⟨L s, hLm s hs'⟩)
    constructor
    · intro h
      exact (Module.Ray.map (maxPowEquiv e)).injective (h1.symm.trans (h.trans hr.symm))
    · intro h
      exact h1.trans ((congrArg _ h).trans hr)
  exact (key s₀ h₀).trans ((p1ok_seg_iff o hn₀ hw₀ L hLc hLm hs hNs h₀ h₁).trans (key s₁ h₁).symm)

/-- **The ray of the frame passes along a segment** of operators of a convex set `C` which are
onto with one kernel. -/
theorem p1okRdG_seg {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} (hCc : Convex ℝ C)
    (o : LineOrientation (DetOn C hC)) (i : E →L[ℝ] V) (hi : Injective i) {N : Submodule ℝ V}
    [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N} (hn : n = finrank ℝ N)
    (hw : LinearIndependent ℝ w) {T D : E →L[ℝ] F} (hT : T ∈ C) (hD : D ∈ C)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, Surjective (T + s • (D - T)) ∧
      (LinearMap.ker ((T + s • (D - T) : E →L[ℝ] F) : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V) = N) :
    P1okRdG o i hi hn hw T ↔ P1okRdG o i hi hn hw D := by
  set L : ℝ → E →L[ℝ] F := fun s => T + s • (D - T) with hL
  have L0 : L 0 = T := by simp [hL]
  have L1 : L 1 = D := by simp [hL]
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hLc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hLm : ∀ s ∈ Icc (0 : ℝ) 1, L s ∈ C := fun s hs' => hCc.add_smul_sub_mem hT hD hs'
  have key := p1ok_seg_iff_map o i hi hn hw L hLc hLm
    (fun s hs' => (hs s hs').1) (fun s hs' => (hs s hs').2) i0 i1
  have h : ∀ s (hs' : s ∈ Icc (0 : ℝ) 1) (S : E →L[ℝ] F), L s = S →
      (P1okRdG o i hi hn hw S ↔ surjRay (hs s hs').1 i hi (hs s hs').2 (o ⟨L s, hLm s hs'⟩) =
          rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw)) := by
    rintro s hs' _ rfl
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hLm s hs', (hs s hs').1, (hs s hs').2, h⟩⟩
  exact (h 0 i0 T L0).trans (key.trans (h 1 i1 D L1).symm)

end Seg

/-- **The ray of the frame passes along a segment** of operators in `Lin(f, x)` which are onto
with the kernel `N`. -/
theorem p1okRd_seg (hf : B.IsScFredholmSection f) {N : Submodule ℝ (p.c.φ.model.E 0)}
    [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N} (hn : n = finrank ℝ N)
    (hw : LinearIndependent ℝ w) (o : p.Or f hf) {T D : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet f)
    (hD : D ∈ p.linSet f)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, Surjective (T + s • (D - T)) ∧
      (LinearMap.ker ((T + s • (D - T) : ↥p.T →L[ℝ] ↥p.K) : ↥p.T →ₗ[ℝ] ↥p.K)).map
        (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N) :
    P1okRd p hf hn hw o T ↔ P1okRd p hf hn hw o D :=
  p1okRdG_seg (p.convex_linSet hf) o p.T.subtypeL Subtype.val_injective hn hw hT hD hs

end Rd

/-! ## 2. The sc⁺-section along a path -/

section Sect

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {n : ℕ} [ParacompactSpace ((Fin n → ℝ) × X)]
  [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- **An sc⁺-section of the pulled back bundle which moves `f(ψ_t)` to zero and adds a given
sc⁺-operator `A` to the linearization**: in a chart `c` with full fibres,
`(f + S_t)^(z) = f^(z) - f^(φ(ψ_t)) + A(z - φ(ψ_t))` where the bump function `β₂` is `1`. -/
theorem p1ok_exists_section (hf : B.IsScSmoothSection f) {ψ : (Fin n → ℝ) → X}
    (hψ : (rnPolyfold n).IsScSmoothMap PX ψ) {c : StrongBundleChart PX P}
    (hc : B.IsChart c) (hK : ∀ z ∈ c.φ.model.O, ∀ k : c.F 0, (z, k) ∈ c.K)
    (hψc : ∀ t, ψ t ∈ c.φ.source) (A : ScOperator c.φ.model.E c.F.shift) {β₂ : X → ℝ}
    (hβ₂ : PX.IsScSmoothMap realPolyfold β₂) (hβ₂s : tsupport β₂ ⊆ c.φ.source) :
    ∃ S : (Fin n → ℝ) × X → pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X),
      (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsScPlusSection S ∧
      ∀ t, ∀ y ∈ c.φ.source, β₂ y = 1 →
        c.principal (sectionAdd P f (Polyfold.pullbackSlice S t)) (c.φ y) =
          c.principal f (c.φ y) - c.principal f (c.φ (ψ t)) +
            c.F.toBase 1 (A 0 (c.φ y - c.φ (ψ t))) := by
  classical
  have hfs : IsSection P f := hf.1
  have hfψ : (rnPolyfold n).IsScSmoothMap B.toMPolyfold0 (f ∘ ψ) := hf.2.comp hψ
  have h1 := hfψ.smooth (rnChart n 0) (c.toMChart B.continuous) (isChart_rnChart 0)
    (StrongBundle.IsChart.toMChart (B := B) hc) univ isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun t _ => c.mem_source_of_proj (by rw [Function.comp_apply, hfs]; exact hψc t))
  rw [← rnChart_source 0, (rnChart n 0).image_source, rnChart_model_O] at h1
  set g : (Fin n → ℝ) → (c.φ.model.E.prod c.F) 0 := fun a => c (f (ψ (a + 0))) with hgdef
  have hg : IsScSmooth (E := rnSc n) (F := c.φ.model.E.prod c.F) univ g :=
    h1.comp_isScSmooth (ScRetraction.id (rn_relOpen_univ n)) (image_id _)
  have hlv : (rnSc n).lvlSet (univ : Set ((rnSc n) 0)) 1 = univ := by
    ext a; exact ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩
  have hg1 := hg.shift (isScDomain_univ _)
  rw [hlv] at hg1
  have hg1' : IsScSmooth (E := rnSc n) (F := c.φ.model.E.shift.prod c.F.shift) univ
      (fun a => levelMap (E := rnSc n) (F := c.φ.model.E.prod c.F) g 1 a) := hg1
  set ê : (Fin n → ℝ) → c.F 1 :=
    fun a => (levelMap (E := rnSc n) (F := c.φ.model.E.prod c.F) g 1 a).2 with hêdef
  have hê : IsScSmooth (E := rnSc n) (F := c.F.shift) univ ê := hg1'.snd (isScDomain_univ _)
  have hêb : ∀ a, c.F.toBase 1 (ê a) = (c (f (ψ a))).2 := fun a => by
    have h := IsSc0.toBase_levelMap (hg 0) (m := 1) (x := a)
      (by rw [ScBanach.mem_lvlSet]; exact mem_univ _)
    rw [ScBanach.prod_toBase, ScBanach.const_toBase] at h
    exact (congrArg Prod.snd h).trans (by simp only [hgdef, add_zero])
  have hφψ : IsScSmooth (E := rnSc n) (F := c.φ.model.E) univ fun a => c.φ (ψ a) :=
    isScSmooth_chart_comp hψ c.isChart hψc
  set d := PullbackChartData.ofProd c (0 : Fin n → ℝ) with hd
  set q₀ : pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X) := paramLift f hfs (0, ψ 0) with hq₀
  set pc := d.toChart q₀ with hpc
  have hpcC : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsChart pc :=
    d.isChart_toChart B _ hc q₀
  set τ : ((rnSc n).prod c.φ.model.E) 0 → c.F 1 :=
    fun z => -(ê (z.1 + 0)) + A 0 (z.2 - c.φ (ψ (z.1 + 0))) with hτdef
  have hτK : ∀ z : ((rnSc n).prod c.φ.model.E) 0, z ∈ univ ×ˢ c.φ.model.O →
      (z, c.F.toBase 1 (τ z)) ∈ pc.K := fun z hz => by
    have hz2 : z.2 ∈ c.φ.model.O := hz.2
    change _ ∈ pullbackRetraction d.c.R d.RZ d.g '' (d.RZ.U ×ˢ univ)
    rw [d.image_eq_Kg]
    refine ⟨by rw [d.RZ_retract]; exact hz, ?_⟩
    have hgz : d.g z = z.2 := by
      change c.φ (c.φ.symm z.2) = z.2
      exact c.φ.apply_symm_apply hz2
    rw [hgz]
    exact hK _ hz2 _
  have hτ : IsScSmoothRetractMap pc.φ.model.E pc.φ.model.C pc.φ.model.O
      (pc.φ.model.E.prod pc.F.shift) (pc.φ.model.C ×ˢ univ) (strongShiftOne pc.K)
      (fun z => (z, τ z)) := by
    refine ⟨fun z hz => hτK z hz, fun R hR => ?_⟩
    have hU := R.isScDomain
    set R' : pc.φ.model.E 0 → ((rnSc n).prod c.φ.model.E) 0 := fun w => R w with hR'def
    have hRsm : IsScSmooth (E := pc.φ.model.E) (F := (rnSc n).prod c.φ.model.E) R.U R' :=
      R.isScSmooth
    have hadd : IsScSmooth (E := pc.φ.model.E) (F := rnSc n) R.U (fun w => (R' w).1 + 0) :=
      (hRsm.fst hU).add hU (isScSmooth_const_of_mem_smooth hU
        ((rnSc n).mem_smooth_iff.2 fun m => ⟨0, ScBanach.const_toBase _ m _⟩))
    have h2 : IsScSmooth (E := pc.φ.model.E) (F := c.F.shift) R.U
        (fun w => ê ((R' w).1 + 0)) :=
      IsScSmooth.comp hU (isScDomain_univ _) hê hadd (mapsTo_univ _ _)
    have h3 : IsScSmooth (E := pc.φ.model.E) (F := c.φ.model.E) R.U
        (fun w => (R' w).2 - c.φ (ψ ((R' w).1 + 0))) :=
      ((hRsm.snd hU).add hU ((IsScSmooth.comp hU (isScDomain_univ _) hφψ hadd
        (mapsTo_univ _ _)).neg hU)).congr hU fun _ _ => (sub_eq_add_neg _ _).symm
    have h4 : IsScSmooth (E := pc.φ.model.E) (F := c.F.shift) R.U
        (fun w => A 0 ((R' w).2 - c.φ (ψ ((R' w).1 + 0)))) :=
      IsScSmooth.comp hU (isScDomain_univ _) (A.isScSmooth (isScDomain_univ _)) h3 (mapsTo_univ _ _)
    have hτR : IsScSmooth (E := pc.φ.model.E) (F := c.F.shift) R.U (τ ∘ R) :=
      ((h2.neg hU).add hU h4).congr hU fun _ _ => rfl
    exact (R.isScSmooth.scPair hU hτR).congr hU fun _ _ => rfl
  set β : (Fin n → ℝ) × X → ℝ := fun p => β₂ p.2 with hβdef
  have hβ : ((rnPolyfold n).prod PX).IsScSmoothMap realPolyfold β :=
    hβ₂.comp (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)
  have hβs : tsupport β ⊆ pc.φ.source := by
    have : tsupport β ⊆ Prod.snd ⁻¹' tsupport β₂ :=
      closure_minimal (fun p hp => subset_closure (show β₂ p.2 ≠ 0 from hp))
        (isClosed_closure.preimage continuous_snd)
    exact fun p hp => ⟨mem_univ _, hβ₂s (this hp)⟩
  set S := StrongBundle.cutoffSection pc β τ with hSdef
  have hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsScPlusSection S :=
    StrongBundle.isScPlusSection_cutoffSection_of_isChart hpcC hβ hβs hτ
  refine ⟨S, hS, fun t y hy hβy => ?_⟩
  have hsl : IsSection P (Polyfold.pullbackSlice S t) := hS.1.pullbackSlice t
  change (c (sectionAdd P f (Polyfold.pullbackSlice S t) (c.φ.symm (c.φ y)))).2 =
    (c (f (c.φ.symm (c.φ y)))).2 - (c (f (c.φ.symm (c.φ (ψ t))))).2 + _
  rw [c.φ.symm_apply_apply hy, c.φ.symm_apply_apply (hψc t), sectionAdd_apply hfs hsl, c.snd_add hy]
  have hty : (t, y) ∈ pc.φ.source := ⟨mem_univ _, hy⟩
  have hSval : (c (Polyfold.pullbackSlice S t y)).2 =
      c.F.toBase 1 (β (t, y) • τ (pc.φ (t, y))) :=
    congrArg Prod.snd (StrongBundle.apply_cutoffSection hτ.mapsTo hty)
  change (c (f y)).2 + (c (Polyfold.pullbackSlice S t y)).2 = _
  rw [hSval, show β (t, y) = 1 from hβy, one_smul]
  have hpcφ : pc.φ (t, y) = (t - 0, c.φ y) := rfl
  rw [hpcφ]
  change (c (f y)).2 + c.F.toBase 1 (-(ê (t - 0 + 0)) + A 0 (c.φ y - c.φ (ψ (t - 0 + 0)))) = _
  rw [map_add, map_neg, sub_add_cancel, hêb t]
  abel

end Sect

/-! ## 3. Transport along a path -/

section Path

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- `T` is onto, with kernel `N ⊆ E₀`. -/
def P1okOn {x : X} (p : ChartPoint B x) (N : Submodule ℝ (p.c.φ.model.E 0))
    (T : ↥p.T →L[ℝ] ↥p.K) : Prop :=
  Surjective T ∧ (LinearMap.ker (T : ↥p.T →ₗ[ℝ] ↥p.K)).map
    (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N

/-- `T` is the linearization of the section `g` at the chart point. -/
def P1okLin {x : X} (p : ChartPoint B x) (g : X → Y) (T : ↥p.T →L[ℝ] ↥p.K) : Prop :=
  ∀ v, (T v : p.c.F 0) = linAt p.c.U p.c.R (p.c.principal g) p.z v

/-- The point of `E₁` over a smooth point in a chart. -/
abbrev p1okZ (c : StrongBundleChart PX P) {x : X} (hx : x ∈ c.φ.source) (hs : x ∈ PX.smoothSet) :
    c.φ.model.E 1 := (exists_lift_of_smooth c hx hs).choose

theorem p1okZ_spec (c : StrongBundleChart PX P) {x : X} (hx : x ∈ c.φ.source)
    (hs : x ∈ PX.smoothSet) : c.φ.model.E.toBase 1 (p1okZ c hx hs) = c.φ x :=
  (exists_lift_of_smooth c hx hs).choose_spec

/-- The kernels of a family of operators which are onto with one kernel `N` are stabilized kernels
with no stabilization. -/
theorem p1ok_isStabKernels {c : StrongBundleChart PX P} {hc : B.IsChart c} {Q : Type*}
    [TopologicalSpace Q] {y : Q → X} (hy : ∀ q, y q ∈ c.φ.source)
    {z : Q → c.φ.model.E 1} (hz : ∀ q, c.φ.model.E.toBase 1 (z q) = c.φ (y q))
    {S : Q → X → Y} (hS : ∀ q, B.IsScPlusSection (S q))
    (h0 : ∀ q, IsZeroAt P (sectionAdd P f (S q)) (y q)) (s : Fin 0 → Q → X → Y)
    {N : Submodule ℝ (c.φ.model.E 0)} [FiniteDimensional ℝ N]
    (hT : ∀ q T, P1okLin (chartPt c hc (hy q) (z q) (hz q)) (sectionAdd P f (S q)) T →
      P1okOn (chartPt c hc (hy q) (z q) (hz q)) N T) :
    IsStabKernels f c hc y hy S s (p1okLam Q N) where
  isScPlusSection := hS
  zero := h0
  isSection i _ := i.elim0
  exists_lift q := ⟨z q, hz q⟩
  spec q x hq hxc z' hz' T hTv φ hφ := by
    subst hq
    obtain rfl : z' = z q := c.φ.model.E.toBase_injective 1 (hz'.trans (hz q).symm)
    obtain ⟨hTs, hTN⟩ := hT q T hTv
    have hφ0 : ∀ μ, φ μ = 0 := fun μ => by rw [Subsingleton.elim μ 0, map_zero]
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hTs k
      exact ⟨(v, 0), by rw [ContinuousLinearMap.coprod_apply, map_zero, add_zero, hv]⟩
    · change N.map _ = _
      rw [← hTN]
      ext ⟨e, μ⟩
      constructor
      · rintro ⟨v, ⟨u, hu, rfl⟩, hvw⟩
        refine ⟨(u, 0), ?_, ?_⟩
        · change T u + φ 0 = 0
          rw [map_zero, add_zero]
          exact hu
        · rw [← hvw]
          rfl
      · rintro ⟨⟨u, μ'⟩, hker, hw⟩
        refine ⟨(u : c.φ.model.E 0), ⟨u, ?_, rfl⟩, ?_⟩
        · change T u + φ μ' = 0 at hker
          rw [hφ0, add_zero] at hker
          exact hker
        · rw [← hw]
          exact Prod.ext rfl (Subsingleton.elim _ _)

/-- `Φ_E` at a chart point, for the stabilization by `ℝ⁰` of an operator with kernel `N`. -/
theorem p1ok_stab_iff {x : X} (p : ChartPoint B x) (hf : B.IsScFredholmSection f)
    {N : Submodule ℝ (p.c.φ.model.E 0)} [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N}
    (hn : n = finrank ℝ N) (hw : LinearIndependent ℝ w) (o : p.Or f hf) {T : ↥p.T →L[ℝ] ↥p.K}
    (hTm : T ∈ p.linSet f) (hT : P1okOn p N T) {φ : (Fin 0 → ℝ) →L[ℝ] ↥p.K}
    (hφ : Surjective (T.coprod φ)) {L : Submodule ℝ (p.c.φ.model.E 0 × (Fin 0 → ℝ))}
    [FiniteDimensional ℝ L] (hL : L = (LinearMap.ker ((T.coprod φ : _ →L[ℝ] ↥p.K) :
        ↥p.T × (Fin 0 → ℝ) →ₗ[ℝ] ↥p.K)).map
      (((p.T.subtypeL.prodMap (ContinuousLinearMap.id ℝ (Fin 0 → ℝ))) :
        ↥p.T × (Fin 0 → ℝ) →L[ℝ] p.c.φ.model.E 0 × (Fin 0 → ℝ)) :
          ↥p.T × (Fin 0 → ℝ) →ₗ[ℝ] p.c.φ.model.E 0 × (Fin 0 → ℝ))) (e : N ≃ₗ[ℝ] L)
    (he : ∀ v, (e v : p.c.φ.model.E 0 × (Fin 0 → ℝ)) = ((v : p.c.φ.model.E 0), 0)) :
    ∃ r, stabRayEquiv (p.isFredholm_of_mem_linSet hf _ hTm) hφ
        (kerEquivMap p.T.subtypeL Subtype.val_injective hL) (stabSign T • p.orEquivRay hf hTm o) =
          Module.Ray.map (maxPowEquiv e) r ∧
      (P1okRd p hf hn hw o T ↔ r = rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw)) :=
  ⟨surjRay hT.1 p.T.subtypeL Subtype.val_injective hT.2 (o ⟨T, hTm⟩),
    stabRayEquiv_eq_surjRay _ hT.1 hφ p.T.subtypeL Subtype.val_injective hL hT.2 e he
      (p.orEquivRay hf hTm o), p1okRd_iff p hf hn hw o hTm hT.1 hT.2⟩

variable {Q : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]

set_option maxHeartbeats 1600000 in -- the chart point is unfolded several times
/-- **`orRay` of such a family** is the ray of the frame exactly when `o(T)` is. -/
theorem p1ok_orRay_iff (hf : B.IsScFredholmSection f) {c : StrongBundleChart PX P}
    {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y}
    {s : Fin 0 → Q → X → Y} {N : Submodule ℝ (c.φ.model.E 0)} [FiniteDimensional ℝ N]
    (hΛ : IsStabKernels f c hc y hy S s (p1okLam Q N)) (q : Q) {x : X} (hq : y q = x)
    (hx : x ∈ PX.smoothSet) (z : c.φ.model.E 1) (hz : c.φ.model.E.toBase 1 z = c.φ x)
    {n : ℕ} {w : Fin n → N} (hn : n = finrank ℝ N) (hw : LinearIndependent ℝ w)
    (o : (chartPt c hc (hq ▸ hy q) z hz).Or f hf)
    {T : ↥(chartPt c hc (hq ▸ hy q) z hz).T →L[ℝ] ↥(chartPt c hc (hq ▸ hy q) z hz).K}
    (hT : P1okLin (chartPt c hc (hq ▸ hy q) z hz) (sectionAdd P f (S q)) T)
    (hTs : P1okOn (chartPt c hc (hq ▸ hy q) z hz) N T) :
    ∃ r, hΛ.orRay hf q hq hx z hz o = Module.Ray.map (maxPowEquiv (p1okEm N)) r ∧
      (P1okRd (chartPt c hc (hq ▸ hy q) z hz) hf hn hw o T ↔
        r = rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw)) := by
  have h0' : IsZeroAt P (sectionAdd P f (S q)) x := hq ▸ hΛ.zero q
  obtain rfl : T = (chartPt c hc (hq ▸ hy q) z hz).stabT hf (hΛ.isScPlusSection q) h0' :=
    ContinuousLinearMap.ext fun v => Subtype.ext (hT v)
  have hTm := (chartPt c hc (hq ▸ hy q) z hz).stabT_mem_linSet hf (hΛ.isScPlusSection q) h0' hx
  have hsq := hΛ.spec q hq (hq ▸ hy q) z hz
    ((chartPt c hc (hq ▸ hy q) z hz).stabT hf (hΛ.isScPlusSection q) h0') (fun _ => rfl)
    ((chartPt c hc (hq ▸ hy q) z hz).stabPhi (fun i => s i q) (fun i => hΛ.isSection i q))
    (fun μ => ChartPoint.coe_stabPhi _ _ _ μ)
  have h1 : hΛ.orRay hf q hq hx z hz =
      ((ChartPoint.orEquivRay _ hf hTm).trans (MulAction.toPerm (stabSign
        ((chartPt c hc (hq ▸ hy q) z hz).stabT hf (hΛ.isScPlusSection q) h0')))).trans
      (stabRayEquiv (ChartPoint.isFredholm_of_mem_linSet _ hf _ hTm) hsq.1
        (kerEquivMap (chartPt c hc (hq ▸ hy q) z hz).T.subtypeL Subtype.val_injective
          hsq.2)) := rfl
  obtain ⟨r, h2, h3⟩ := p1ok_stab_iff _ hf hn hw o hTm hTs hsq.1 hsq.2 (p1okEm N) (fun _ => rfl)
  refine ⟨r, ?_, h3⟩
  refine (DFunLike.congr_fun h1 o).trans ?_
  refine (Equiv.trans_apply _ _ o).trans ?_
  refine (congrArg _ (Equiv.trans_apply _ _ o)).trans ?_
  exact (congrArg _ (MulAction.toPerm_apply _ _)).trans h2

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- **A continuous orientation keeps the ray of a constant frame along a path** `ψ`, when the
section `f + S_t` vanishes at `ψ_t` and its linearizations there are onto with one kernel `N`. -/
theorem p1okRd_path (hf : B.IsScFredholmSection f) {c : StrongBundleChart PX P}
    {hc : B.IsChart c} {U V : Set X} {hUc : U ⊆ c.φ.source} {hVU : V ⊆ U}
    {o : ∀ y (hy : y ∈ V) (hys : y ∈ PX.smoothSet), (chartPtOf c hc (hUc (hVU hy)) hys).Or f hf}
    (ho : IsContinuousOrientation f hf c hc hUc hVU o) {ψ : (Fin 1 → ℝ) → X}
    (hψ : (rnPolyfold 1).IsScSmoothMap PX ψ) (hψV : ∀ q, ψ q ∈ V)
    (hψs : ∀ q, ψ q ∈ PX.smoothSet)
    {S : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)}
    (hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection S)
    (hS0 : ∀ q, IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (ψ q))
    {N : Submodule ℝ (c.φ.model.E 0)} [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N}
    (hn : n = finrank ℝ N) (hw : LinearIndependent ℝ w)
    (hT : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ T, P1okLin (chartPt c hc (hUc (hVU (hψV q)))
      (p1okZ c (hUc (hVU (hψV q))) (hψs q)) (p1okZ_spec c _ _))
        (sectionAdd P f (Polyfold.pullbackSlice S q)) T →
      P1okOn (chartPt c hc (hUc (hVU (hψV q))) (p1okZ c (hUc (hVU (hψV q))) (hψs q))
        (p1okZ_spec c _ _)) N T) {T₀ T₁}
    (hT₀ : P1okLin (chartPt c hc (hUc (hVU (hψV (pt1 0))))
      (p1okZ c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))) (p1okZ_spec c _ _))
        (sectionAdd P f (Polyfold.pullbackSlice S (pt1 0))) T₀)
    (hT₁ : P1okLin (chartPt c hc (hUc (hVU (hψV (pt1 1))))
      (p1okZ c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))) (p1okZ_spec c _ _))
        (sectionAdd P f (Polyfold.pullbackSlice S (pt1 1))) T₁) :
    P1okRd (chartPt c hc (hUc (hVU (hψV (pt1 0)))) (p1okZ c (hUc (hVU (hψV (pt1 0))))
        (hψs (pt1 0))) (p1okZ_spec c _ _)) hf hn hw (o (ψ (pt1 0)) (hψV _) (hψs _)) T₀ ↔
      P1okRd (chartPt c hc (hUc (hVU (hψV (pt1 1)))) (p1okZ c (hUc (hVU (hψV (pt1 1))))
        (hψs (pt1 1))) (p1okZ_spec c _ _)) hf hn hw (o (ψ (pt1 1)) (hψV _) (hψs _)) T₁ := by
  have hΛ := p1ok_isStabKernels (f := f) (hc := hc) (Q := Icc (0 : Fin 1 → ℝ) 1)
    (y := fun q => ψ q) (fun q => hUc (hVU (hψV q)))
    (z := fun q => p1okZ c (hUc (hVU (hψV q))) (hψs q)) (fun q => p1okZ_spec c _ _)
    (S := fun q => Polyfold.pullbackSlice S q) (fun q => hS.pullbackSlice q) (fun q => hS0 q)
    (fun (i : Fin 0) q => Polyfold.pullbackSlice
      (Fin.elim0 i : (Fin 1 → ℝ) × X → pullbackSpace P Prod.snd) q) (fun q => hT q q.2)
  have hpush : IsPush f hf c hc ψ (fun q _ => hUc (hVU (hψV q))) rfl rfl
      (hUc (hVU (hψV (pt1 0)))) (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 0)) (hψs (pt1 1))
      (hΛ.push hf iccZero iccOne rfl rfl (hψs (pt1 0)) (hψs (pt1 1))
        (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose
        (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose_spec
        (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose
        (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose_spec) := by
    refine ⟨S, hS, Filter.Eventually.of_forall fun q => ?_, 0, Fin.elim0, fun i => i.elim0, _, hΛ,
      rfl⟩
    have hG : IsSection (pullbackProj P Prod.snd) (sectionAdd (pullbackProj P Prod.snd)
        (paramLift (n := 1) f hf.isScSmooth.1) S) := (isSection_pullbackLift _).sectionAdd hS.1
    rw [isZeroAt_pullback_iff_pullbackSlice hG q (ψ q),
      pullbackSlice_sectionAdd_paramLift hf.isScSmooth.1 hS.1 q]
    exact hS0 q
  have hoe := ho ψ hψ (fun q _ => hVU (hψV q)) (hψV (pt1 0)) (hψV (pt1 1)) (hψs (pt1 0))
    (hψs (pt1 1)) rfl rfl _ hpush
  rw [hΛ.push_eq_orRay] at hoe
  have h2 := equiv_trans_trans_symm_apply hoe
  rw [SubspaceFamily.contEquiv_apply] at h2
  obtain ⟨r₀, e₀, i₀⟩ := p1ok_orRay_iff hf hΛ iccZero rfl (hψs (pt1 0))
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose_spec hn hw
    (o (ψ (pt1 0)) (hψV _) (hψs _)) hT₀ (hT _ iccZero.2 T₀ hT₀)
  obtain ⟨r₁, e₁, i₁⟩ := p1ok_orRay_iff hf hΛ iccOne rfl (hψs (pt1 1))
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose_spec hn hw
    (o (ψ (pt1 1)) (hψV _) (hψs _)) hT₁ (hT _ iccOne.2 T₁ hT₁)
  have h3 := (congrArg ((p1okLam (Icc (0 : Fin 1 → ℝ) 1) N).cont iccZero iccOne) e₀).symm.trans
    (h2.trans e₁)
  exact i₀.trans ((p1ok_cont_iff (N := N) hn hw iccZero iccOne h3).trans i₁.symm)

end Path

end GWMemoir
