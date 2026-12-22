import GWMemoir.P1Ori34
import GWMemoir.P1Ori35

/-!
# Transport of the ray of a moving frame along a path; charts with full fibres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); 2021 book,
Definition 6.6.12, Theorem 6.6.13 and Definition 6.6.16 (transport of orientations along sc-smooth
paths).

* `P1olRdP p hf v o T`: `o(T)` is the ray of the frame `v` of `ker T`, at a chart point `p`;
* **`p1olRd_path`**: the ray of a moving frame of kernels is kept along an sc-smooth path;
* `P1olFull c`: the strong bundle retraction of the chart `c` is the identity; then `T_xX = E₀`,
  `Y_x = F₀`, and `p1ol_full_lin_iff` gives the linearization from the classical derivative.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v

/-! ## 1. Transport along a path -/

section Path

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **`o(T)` is the ray of the frame `v` of `ker T ⊆ E₀`**, for `T ∈ Lin(f, x)` onto. -/
def P1olRdP {x : X} (p : ChartPoint B x) (hf : B.IsScFredholmSection f) {n : ℕ}
    (v : Fin n → p.c.φ.model.E 0) (o : p.Or f hf) (T : ↥p.T →L[ℝ] ↥p.K) : Prop :=
  P1olRd o p.T.subtypeL Subtype.val_injective v T

theorem p1olRdP_iff {x : X} (p : ChartPoint B x) (hf : B.IsScFredholmSection f) {n : ℕ}
    {v : Fin n → p.c.φ.model.E 0} {N : Submodule ℝ (p.c.φ.model.E 0)} [FiniteDimensional ℝ N]
    {w : Fin n → N} (hn : n = finrank ℝ N) (hw : LinearIndependent ℝ w)
    (hwv : ∀ j, (w j : p.c.φ.model.E 0) = v j) (o : p.Or f hf) {T : ↥p.T →L[ℝ] ↥p.K}
    (hT : P1okOn p N T) : P1olRdP p hf v o T ↔ P1okRd p hf hn hw o T :=
  p1olRd_iff o _ _ hn hw hwv hT.2

/-- `Φ_E` at a chart point, for the stabilization by `ℝ⁰` of an operator with kernel `N`. -/
theorem p1ol_stab_iff {x : X} (p : ChartPoint B x) (hf : B.IsScFredholmSection f)
    {N : Submodule ℝ (p.c.φ.model.E 0)} [FiniteDimensional ℝ N] {n : ℕ} {w : Fin n → N}
    (hn : n = finrank ℝ N) (hw : LinearIndependent ℝ w) {v : Fin n → p.c.φ.model.E 0}
    (hwv : ∀ j, (w j : p.c.φ.model.E 0) = v j) (o : p.Or f hf) {T : ↥p.T →L[ℝ] ↥p.K}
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
      (P1olRdP p hf v o T ↔ r = rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw)) :=
  ⟨surjRay hT.1 p.T.subtypeL Subtype.val_injective hT.2 (o ⟨T, hTm⟩),
    stabRayEquiv_eq_surjRay _ hT.1 hφ p.T.subtypeL Subtype.val_injective hL hT.2 e he
      (p.orEquivRay hf hTm o), (p1olRdP_iff p hf hn hw hwv o hT).trans
      (p1okRd_iff p hf hn hw o hTm hT.1 hT.2)⟩

variable {Q : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]

/-- The kernels of a family of operators which are onto with kernels `N_q` are stabilized kernels
with no stabilization. -/
theorem p1ol_isStabKernels {c : StrongBundleChart PX P} {hc : B.IsChart c} {Q : Type*}
    [TopologicalSpace Q] {y : Q → X} (hy : ∀ q, y q ∈ c.φ.source)
    {z : Q → c.φ.model.E 1} (hz : ∀ q, c.φ.model.E.toBase 1 (z q) = c.φ (y q))
    {S : Q → X → Y} (hS : ∀ q, B.IsScPlusSection (S q))
    (h0 : ∀ q, IsZeroAt P (sectionAdd P f (S q)) (y q)) (s : Fin 0 → Q → X → Y)
    (N : Q → Submodule ℝ (c.φ.model.E 0)) {n : ℕ} (v : Fin n → Q → c.φ.model.E 0)
    (hvc : ∀ j, Continuous (v j)) (hvN : ∀ q j, v j q ∈ N q)
    (hli : ∀ q, LinearIndependent ℝ fun j => v j q) (hn : ∀ q, n = finrank ℝ (N q))
    (hfd : ∀ q, FiniteDimensional ℝ (N q))
    (hT : ∀ q T, P1okLin (chartPt c hc (hy q) (z q) (hz q)) (sectionAdd P f (S q)) T →
      P1okOn (chartPt c hc (hy q) (z q) (hz q)) (N q) T) :
    IsStabKernels f c hc y hy S s (p1olLam N v hvc hvN hli hn hfd) where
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
    · change (N q).map _ = _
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

set_option maxHeartbeats 1600000 in -- the chart point is unfolded several times
/-- **`orRay` of such a family** is the ray of the frame exactly when `o(T)` is. -/
theorem p1ol_orRay_iff (hf : B.IsScFredholmSection f) {c : StrongBundleChart PX P}
    {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y}
    {s : Fin 0 → Q → X → Y} {N : Q → Submodule ℝ (c.φ.model.E 0)} {n : ℕ}
    {v : Fin n → Q → c.φ.model.E 0} {hvc : ∀ j, Continuous (v j)} {hvN : ∀ q j, v j q ∈ N q}
    {hli : ∀ q, LinearIndependent ℝ fun j => v j q} {hn : ∀ q, n = finrank ℝ (N q)}
    {hfd : ∀ q, FiniteDimensional ℝ (N q)}
    (hΛ : IsStabKernels f c hc y hy S s (p1olLam N v hvc hvN hli hn hfd)) (q : Q) {x : X} (hq : y q = x)
    (hx : x ∈ PX.smoothSet) (z : c.φ.model.E 1) (hz : c.φ.model.E.toBase 1 z = c.φ x)
    (o : (chartPt c hc (hq ▸ hy q) z hz).Or f hf)
    {T : ↥(chartPt c hc (hq ▸ hy q) z hz).T →L[ℝ] ↥(chartPt c hc (hq ▸ hy q) z hz).K}
    (hT : P1okLin (chartPt c hc (hq ▸ hy q) z hz) (sectionAdd P f (S q)) T)
    (hTs : P1okOn (chartPt c hc (hq ▸ hy q) z hz) (N q) T) [FiniteDimensional ℝ (N q)] :
    ∃ r, hΛ.orRay hf q hq hx z hz o = Module.Ray.map (maxPowEquiv (p1okEm (N q))) r ∧
      (P1olRdP (chartPt c hc (hq ▸ hy q) z hz) hf (fun j => v j q) o T ↔
        r = rayOfNeZero ℝ (wedge (p1olV N v hvN q) (hn q))
          ((wedge_ne_zero_iff _).2 (p1olV_li N v hvN hli q))) := by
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
  obtain ⟨r, h2, h3⟩ := p1ol_stab_iff _ hf (hn q) (p1olV_li N v hvN hli q)
    (v := fun j => v j q) (fun _ => rfl) o hTm hTs hsq.1 hsq.2 (p1okEm (N q)) (fun _ => rfl)
  refine ⟨r, ?_, h3⟩
  refine (DFunLike.congr_fun h1 o).trans ?_
  refine (Equiv.trans_apply _ _ o).trans ?_
  refine (congrArg _ (Equiv.trans_apply _ _ o)).trans ?_
  exact (congrArg _ (MulAction.toPerm_apply _ _)).trans h2

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- **A continuous orientation keeps the ray of a moving frame along a path** `ψ`, when the
section `f + S_t` vanishes at `ψ_t` and its linearizations there are onto with kernels `N_q`. -/
theorem p1olRd_path (hf : B.IsScFredholmSection f) {c : StrongBundleChart PX P}
    {hc : B.IsChart c} {U V : Set X} {hUc : U ⊆ c.φ.source} {hVU : V ⊆ U}
    {o : ∀ y (hy : y ∈ V) (hys : y ∈ PX.smoothSet), (chartPtOf c hc (hUc (hVU hy)) hys).Or f hf}
    (ho : IsContinuousOrientation f hf c hc hUc hVU o) {ψ : (Fin 1 → ℝ) → X}
    (hψ : (rnPolyfold 1).IsScSmoothMap PX ψ) (hψV : ∀ q, ψ q ∈ V)
    (hψs : ∀ q, ψ q ∈ PX.smoothSet)
    {S : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)}
    (hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection S)
    (hS0 : ∀ q, IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (ψ q))
    {N : (Fin 1 → ℝ) → Submodule ℝ (c.φ.model.E 0)} {n : ℕ}
    {v : Fin n → (Fin 1 → ℝ) → c.φ.model.E 0} (hvc : ∀ j, Continuous (v j))
    (hvN : ∀ q j, v j q ∈ N q) (hli : ∀ q, LinearIndependent ℝ fun j => v j q)
    (hn : ∀ q, n = finrank ℝ (N q)) (hfd : ∀ q, FiniteDimensional ℝ (N q))
    (hT : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ T, P1okLin (chartPt c hc (hUc (hVU (hψV q)))
      (p1okZ c (hUc (hVU (hψV q))) (hψs q)) (p1okZ_spec c _ _))
        (sectionAdd P f (Polyfold.pullbackSlice S q)) T →
      P1okOn (chartPt c hc (hUc (hVU (hψV q))) (p1okZ c (hUc (hVU (hψV q))) (hψs q))
        (p1okZ_spec c _ _)) (N q) T) {T₀ T₁}
    (hT₀ : P1okLin (chartPt c hc (hUc (hVU (hψV (pt1 0))))
      (p1okZ c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))) (p1okZ_spec c _ _))
        (sectionAdd P f (Polyfold.pullbackSlice S (pt1 0))) T₀)
    (hT₁ : P1okLin (chartPt c hc (hUc (hVU (hψV (pt1 1))))
      (p1okZ c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))) (p1okZ_spec c _ _))
        (sectionAdd P f (Polyfold.pullbackSlice S (pt1 1))) T₁) :
    P1olRdP (chartPt c hc (hUc (hVU (hψV (pt1 0)))) (p1okZ c (hUc (hVU (hψV (pt1 0))))
        (hψs (pt1 0))) (p1okZ_spec c _ _)) hf (fun j => v j (pt1 0))
        (o (ψ (pt1 0)) (hψV _) (hψs _)) T₀ ↔
      P1olRdP (chartPt c hc (hUc (hVU (hψV (pt1 1)))) (p1okZ c (hUc (hVU (hψV (pt1 1))))
        (hψs (pt1 1))) (p1okZ_spec c _ _)) hf (fun j => v j (pt1 1))
        (o (ψ (pt1 1)) (hψV _) (hψs _)) T₁ := by
  let N' : Icc (0 : Fin 1 → ℝ) 1 → Submodule ℝ (c.φ.model.E 0) := fun q => N q
  let v' : Fin n → Icc (0 : Fin 1 → ℝ) 1 → c.φ.model.E 0 := fun j q => v j q
  have hvc' : ∀ j, Continuous (v' j) := fun j => (hvc j).comp continuous_subtype_val
  have hfd' : ∀ q : Icc (0 : Fin 1 → ℝ) 1, FiniteDimensional ℝ (N' q) := fun q => hfd q
  have hΛ := p1ol_isStabKernels (f := f) (hc := hc) (Q := Icc (0 : Fin 1 → ℝ) 1)
    (y := fun q => ψ q) (fun q => hUc (hVU (hψV q)))
    (z := fun q => p1okZ c (hUc (hVU (hψV q))) (hψs q)) (fun q => p1okZ_spec c _ _)
    (S := fun q => Polyfold.pullbackSlice S q) (fun q => hS.pullbackSlice q) (fun q => hS0 q)
    (fun (i : Fin 0) q => Polyfold.pullbackSlice
      (Fin.elim0 i : (Fin 1 → ℝ) × X → pullbackSpace P Prod.snd) q) N' v' hvc'
    (fun q => hvN q) (fun q => hli q) (fun q => hn q) hfd' (fun q => hT q q.2)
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
  obtain ⟨r₀, e₀, i₀⟩ := p1ol_orRay_iff hf hΛ iccZero rfl (hψs (pt1 0))
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose_spec
    (o (ψ (pt1 0)) (hψV _) (hψs _)) hT₀ (hT _ iccZero.2 T₀ hT₀)
  obtain ⟨r₁, e₁, i₁⟩ := p1ol_orRay_iff hf hΛ iccOne rfl (hψs (pt1 1))
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose_spec
    (o (ψ (pt1 1)) (hψV _) (hψs _)) hT₁ (hT _ iccOne.2 T₁ hT₁)
  have h3 := (congrArg ((p1olLam N' v' hvc' (fun q => hvN q) (fun q => hli q) (fun q => hn q)
    hfd').cont iccZero iccOne) e₀).symm.trans
    (h2.trans e₁)
  exact i₀.trans ((p1olLam_cont_iff N' v' hvc' (fun q => hvN q)
    (fun q => hli q) (fun q => hn q) hfd' iccZero iccOne h3).trans i₁.symm)

end Path

/-! ## 2. Charts with full fibres -/

section Full

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **The strong bundle retraction of the chart is the identity.** -/
def P1olFull (c : StrongBundleChart PX P) : Prop := ∀ z ∈ c.U, ∀ k : c.F 0, c.R (z, k) = (z, k)

variable {c : StrongBundleChart PX P} (hc : P1olFull c)
include hc

theorem p1ol_full_r {z : c.φ.model.E 0} (hz : z ∈ c.U) : r c.R z = z :=
  congrArg Prod.fst (hc z hz 0)

theorem p1ol_full_O : c.φ.model.O = c.U := by
  rw [← c.r_image]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [p1ol_full_r hc hw]
  · exact fun hz => ⟨z, hz, p1ol_full_r hc hz⟩

theorem p1ol_full_K (z : c.φ.model.E 0) (hz : z ∈ c.φ.model.O) (k : c.F 0) : (z, k) ∈ c.K := by
  rw [p1ol_full_O hc] at hz
  exact ⟨(z, k), ⟨hz, mem_univ _⟩, hc z hz k⟩

omit hc in
theorem p1ol_full_pK {x : X} (p : ChartPoint B x) (hc : P1olFull p.c) (k : p.c.F 0) : k ∈ p.K :=
  ⟨k, congrArg Prod.snd (hc _ p.mem_U k)⟩

omit hc in
theorem p1ol_full_pT {x : X} (p : ChartPoint B x) (hc : P1olFull p.c) (v : p.c.φ.model.E 0) :
    v ∈ p.T := by
  have hdom := p.c.relOpen.isScDomain
  have h1 : scDeriv p.c.U (r p.c.R) p.z = ContinuousLinearMap.id ℝ _ :=
    p1ok_scDeriv_of_ev p.c.relOpen
      ((p.c.isRetraction.baseRetraction p.c.relOpen).isScSmooth.isSc1) p.mem_U
      (hasFDerivAt_id _) (eventually_nhdsWithin_of_forall fun u hu => p1ol_full_r hc hu)
  exact ⟨v, by rw [h1]; rfl⟩

omit hc in
/-- The derivative of the principal part, when it is known near the point. -/
theorem p1ol_full_scDeriv {x : X} (p : ChartPoint B x) (hc : P1olFull p.c) {σ : X → Y}
    (hσ : B.IsScSmoothSection σ) {G₁ : p.c.φ.model.E 0 → p.c.F 0}
    {D : p.c.φ.model.E 0 →L[ℝ] p.c.F 0} (hD : HasFDerivAt G₁ D (p.c.φ x))
    (hev : ∀ᶠ u in 𝓝[p.c.U] (p.c.φ x), p.c.principal σ u = G₁ u) :
    scDeriv p.c.U (p.c.principal σ ∘ r p.c.R) p.z = D := by
  refine p1ok_scDeriv_of_ev p.c.relOpen (hσ.isSc1_principal_comp_r p.isChart) p.mem_U
    (g := G₁) (p.toBase_z ▸ hD) ?_
  rw [p.toBase_z]
  filter_upwards [hev, self_mem_nhdsWithin] with u hu huU
  rw [comp_apply, p1ol_full_r hc huU, hu]

omit hc in
theorem p1ol_full_lin_iff {x : X} (p : ChartPoint B x) (hc : P1olFull p.c) {σ : X → Y}
    (hσ : B.IsScSmoothSection σ) {G₁ : p.c.φ.model.E 0 → p.c.F 0}
    {D : p.c.φ.model.E 0 →L[ℝ] p.c.F 0} (hD : HasFDerivAt G₁ D (p.c.φ x))
    (hev : ∀ᶠ u in 𝓝[p.c.U] (p.c.φ x), p.c.principal σ u = G₁ u) (T : ↥p.T →L[ℝ] ↥p.K) :
    P1okLin p σ T ↔ ∀ v, (T v : p.c.F 0) = D v := by
  have key := p1ol_full_scDeriv p hc hσ hD hev
  refine forall_congr' fun v => ?_
  change (T v : p.c.F 0) = scDeriv _ _ _ (v : p.c.φ.model.E 0) ↔ _
  rw [key]

end Full

end GWMemoir
