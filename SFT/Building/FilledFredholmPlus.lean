import SFT.Building.FilledFredholmTerm
import SFT.Building.FilledCoreLevel

/-!
# The term of order zero at the centre is an sc⁺-operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 1.1.5.

* `exists_mulPlus`: the product of a scalar function of class `H^{3+m, δ_m}` with a fixed smooth form is in the level `m + 1` of the forms.
* `rest_smooth`: the map at the centre is smooth, if the building is one of every class of the weight sequence.
* **`exists_cenPlus`**: for a smooth form `b` the term `η ↦ cenS(u, χ)(η) b` is an sc⁺-operator on the sections; its values are known where `χ = 0`, and on `∂_s` on the discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-! ## 1. The product with a fixed form -/

theorem _root_.SFT.EndSystem.exists_mulPlus {Y : NodedSurface} {W : EndSystem Y} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {b : ((EndBundle.const W (mulI F) mulI_mulI).sp 2 le_rfl) 0}
    (hb : b ∈ ((EndBundle.const W (mulI F) mulI_mulI).sp 2 le_rfl).smooth) :
    ∃ Z : ScPlus (W.sp ℝ 3 (Nat.le_succ 2)) ((EndBundle.const W (mulI F) mulI_mulI).sp 2 le_rfl), ∀ a y, (EndBundle.const W (mulI F) mulI_mulI).ev le_rfl 1 y (Z 0 a) =
      W.ev ℝ (Nat.le_succ 2) 0 y a • (EndBundle.const W (mulI F) mulI_mulI).ev le_rfl 0 y b := by
  let B := EndBundle.const W (mulI F) mulI_mulI
  choose T hT using fun m => W.exists_bilin (mulI_mulI (V := F)) (m := m) (m' := m + 1) (by omega)
  obtain ⟨I, hI⟩ := W.exists_clmOp (Nat.le_succ 2) (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ (Cx F)))
  choose β hβ using fun m => (B.sp 2 le_rfl).mem_smooth_iff.1 hb (m + 1)
  have key : ∀ m (a : (W.sp ℝ 3 (Nat.le_succ 2)) m) y, B.ev le_rfl (m + 1) y (T m (I m a) (β m)) = W.ev ℝ (Nat.le_succ 2) m y a • B.ev le_rfl 0 y b := fun m a y => by
    have h1 : linPart (mulI F) (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ (Cx F)) (W.ev ℝ (Nat.le_succ 2) m y a)) = ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ (Cx F)) (W.ev ℝ (Nat.le_succ 2) m y a) :=
      linPart_eq mulI_mulI fun v => (map_smul (mulI F) _ v).symm
    have h2 : B.ev le_rfl 0 y b = B.ev le_rfl (m + 1) y (β m) := (congrArg (B.ev le_rfl 0 y) (hβ m)).symm.trans (B.ev_base (β m) y)
    refine (hT m _ _ y).trans ?_
    rw [hI, h1, h2]
    rfl
  refine ⟨⟨fun m => ((T m).flip (β m)).comp (I m), fun m a => B.ev_inj fun y => ?_⟩, fun a y => key 0 a y⟩
  have e1 : ∀ z : (B.sp 2 le_rfl) (m + 1 + 1), B.ev le_rfl (m + 1) y ((B.sp 2 le_rfl).incl (m + 1) z) = B.ev le_rfl (m + 1 + 1) y z := fun z =>
    (B.ev_base (m := m + 1) _ y).symm.trans (B.ev_base (m := m + 1 + 1) z y)
  have e2 : W.ev ℝ (Nat.le_succ 2) m y ((W.sp ℝ 3 (Nat.le_succ 2)).incl m a) = W.ev ℝ (Nat.le_succ 2) (m + 1) y a :=
    (ev_toBase (m := m) _ y).symm.trans (ev_toBase (m := m + 1) a y)
  refine (e1 _).trans ((key (m + 1) a y).trans ?_)
  refine Eq.trans ?_ (key m _ y).symm
  rw [e2]

/-! ## 2. The centre -/

theorem rest_smooth (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth := by
  let _ := X.hB.fintypeFree
  refine ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).mem_smooth_iff.2 fun l => ?_
  obtain ⟨k, hk⟩ := (SFT.Filler.isMapWith_center X.h₀ (hB l)).exists_rest X.hB
  refine ⟨k, (EndSystem.ev_injective fun y => ?_ : ZSp.rest X.v₀ = ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (by norm_num)).toBase l k).symm⟩
  by_cases hy : y ∈ X.B.punct
  · exact ((EndSystem.ev_mem _).2.1 _ hy).trans ((EndSystem.ev_mem _).2.1 _ hy).symm
  · have h1 := hk y hy
    rw [mapOf_eq, mapOf_eq, ZSp.par_mk, ZSp.rest_mk] at h1
    exact (add_right_cancel h1).symm

/-! ## 3. The operator -/

/-- `cenS`, on `(ℝ × ℝᴺ) ⊗ ℂ`: it acts on the real part. -/
def cenC (C : SecCoord X 𝒜 h) (η : Fin X.N → ℝ) (q : (Fin X.N → ℝ) × (Pr X.B → ℝ)) : Cx (Fin X.N → ℝ) →L[ℝ] Cx (Fin X.N → ℝ) :=
  ((ContinuousLinearMap.inl ℝ (ℝ × (Fin X.N → ℝ)) (ℝ × (Fin X.N → ℝ))).comp ((2 : ℝ) • cenS C q.1 q.2 η)).comp (ContinuousLinearMap.fst ℝ (ℝ × (Fin X.N → ℝ)) (ℝ × (Fin X.N → ℝ)))

theorem contDiff_cenC (C : SecCoord X 𝒜 h) (η : Fin X.N → ℝ) : ContDiff ℝ ∞ (cenC C η) :=
  (contDiff_const.clm_comp (contDiff_const.smul (f := fun _ => (2 : ℝ)) ((contDiff_cenS C).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))))).clm_comp contDiff_const

theorem mem_smooth_cons {A B : ScBanach} {a : A 0} {b : B 0} (ha : a ∈ A.smooth) (hb : b ∈ B.smooth) : ((a, b) : (A.prod B) 0) ∈ (A.prod B).smooth := (A.prod B).mem_smooth_iff.2 fun m => by
  obtain ⟨x, hx⟩ := A.mem_smooth_iff.1 ha m
  obtain ⟨y, hy⟩ := B.mem_smooth_iff.1 hb m
  exact ⟨(x, y), (ScBanach.prod_toBase _ _ _ _).trans (Prod.ext hx hy)⟩

set_option maxHeartbeats 1000000 in
/-- **The term of order zero from a smooth form `b` is an sc⁺-operator** on the sections. The values are given where `χ = 0`, and on `∂_s` on the discs. -/
theorem exists_cenPlus {C : SecCoord X 𝒜 h} (Fc : FibreChange C) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) {b : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hb : b ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth) :
    ∃ Z : ScPlus (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) ((mapBundle 𝒜 h).sp 2 le_rfl), ∀ k, ∀ y ∉ (endSystem δ X.hB).pts, ∀ v,
      (Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = X.Srf.polar (X.𝓕.𝔅.chart x) z ∧ v = X.Srf.ds (X.𝓕.𝔅.chart x) y) →
      (mapBundle 𝒜 h).ev le_rfl 1 y (Z 0 k) v = cenS C (emC X.L (X.B.u y)) (Fc.χ y) (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y k).2 (evM 𝒜 h y b v) := by
  classical
  obtain ⟨P, i1, i2, i3, 𝓖, f1, f2, f3⟩ := X.exists_family
  have hD := (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).relOpen
  have hp₀ : X.center.1 ∈ (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U := tgtDom_of_mem X.center_mem
  have hsm := center_smooth (X := X) hs
  have hχ : IsStepCut (endSystem δ X.hB) 𝓖.φ Fc.s₀ (pairInd X) Fc.χ := by rw [f1]; exact Fc.cut
  let 𝓕 := 𝓖.withBase hD.isScDomain hp₀ hsm Fc.one_le hχ
  let L : (RN X.N × RN X.N × (Pr X.B → ℝ)) →L[ℝ] (Fin X.N → ℝ) × (Pr X.B → ℝ) :=
    ((crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ)).prodMap (ContinuousLinearMap.id ℝ _)).comp (ContinuousLinearMap.snd ℝ _ _)
  have hL : ∀ y ∉ (endSystem δ X.hB).pts, L (𝓕.w X.center.1 y) = (emC X.L (X.B.u y), Fc.χ y) := fun y hy =>
    Prod.ext (by change crdN X.N (𝓖.w X.center.1 y) = _; rw [f3 y hy]; rfl) rfl
  obtain ⟨I, D, hI, hDv⟩ := exists_upOp 𝒜 h
  let e : Fin X.N → Fin X.N → ℝ := fun i => Pi.single i 1
  choose A a1 a2 using fun i => 𝓕.exists_realMul hD (S := fun q => cenC C (e i) (L q)) ((contDiff_cenC C (e i)).comp L.contDiff)
  let B := (endSystem δ X.hB).cxBundle (Fin X.N → ℝ)
  have hc : ∀ i, A i X.center.1 (I 0 b) ∈ (B.sp 2 le_rfl).smooth := fun i =>
    MapFamily.smooth_value (Z := (GSp δ X.hB X.N).prod (B.sp 2 le_rfl)) (F := B.sp 2 le_rfl) (f := fun q => A i q.1 q.2) (p₀ := (X.center.1, I 0 b)) (hD.prod_univ (B.sp 2 le_rfl)).isScDomain ⟨hp₀, mem_univ _⟩
      (mem_smooth_cons hsm (op_mem_smooth I hb)) (a1 i).1
  choose Z hZ using fun i => (endSystem δ X.hB).exists_mulPlus (hc i)
  obtain ⟨J, hJ⟩ := exists_secIncl (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)
  choose p hp using fun i : Fin X.N => (endSystem δ X.hB).exists_clmOp (Nat.le_succ 2) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin X.N => ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ)))
  let D' : ScOperator (B.sp 2 le_rfl).shift ((mapBundle 𝒜 h).sp 2 le_rfl).shift := ⟨fun m => D (m + 1), fun m x => D.incl_comm (m + 1) x⟩
  let Z' : Fin X.N → ScPlus (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) ((mapBundle 𝒜 h).sp 2 le_rfl) := fun i => D'.comp ((Z i).comp ((p i).comp J))
  have hev : ∀ i k, ∀ y ∉ (endSystem δ X.hB).pts, ∀ v,
      (Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = X.Srf.polar (X.𝓕.𝔅.chart x) z ∧ v = X.Srf.ds (X.𝓕.𝔅.chart x) y) →
      (mapBundle 𝒜 h).ev le_rfl 1 y (Z' i 0 k) v = (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y k).2 i • cenS C (emC X.L (X.B.u y)) (Fc.χ y) (e i) (evM 𝒜 h y b v) := fun i k y hy v hv => by
    have h1 : B.ev le_rfl 0 y (A i X.center.1 (I 0 b)) v = cenC C (e i) (emC X.L (X.B.u y), Fc.χ y) (B.ev le_rfl 0 y (I 0 b) v) := by
      rcases hv with h0 | ⟨x, hx, z, hz, rfl, rfl⟩
      · have h2 : cenC C (e i) (L (𝓕.w X.center.1 y)) = 0 := by
          rw [hL y hy, h0, cenC, cenS_zero, smul_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
        have h3 := (a2 i X.center.1 hp₀ (I 0 b)).1 y hy (fun v => by
          change cenC C (e i) (L (𝓕.w X.center.1 y)) _ = mulI _ (cenC C (e i) (L (𝓕.w X.center.1 y)) _)
          rw [h2, _root_.zero_apply, _root_.zero_apply, map_zero]) v
        rw [hL y hy] at h3; exact h3
      · have h3 := (a2 i X.center.1 hp₀ (I 0 b)).2 x hx z hz
        rw [show 𝓕.φ = X.𝓕.𝔅.chart from f1] at h3
        rw [hL _ hy] at h3; exact h3
    have h4 : (mapBundle 𝒜 h).ev le_rfl 1 y (Z' i 0 k) v = evM 𝒜 h y (D 0 ((B.sp 2 le_rfl).toBase 1 (Z i 0 (p i 0 (J 0 k))))) v := by
      rw [← D.toBase_comm, (mapBundle 𝒜 h).ev_base]; rfl
    have h5 : B.ev le_rfl 0 y ((B.sp 2 le_rfl).toBase 1 (Z i 0 (p i 0 (J 0 k)))) v = (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y k).2 i • cenC C (e i) (emC X.L (X.B.u y), Fc.χ y) (B.ev le_rfl 0 y (I 0 b) v) := by
      rw [B.ev_base]
      refine (congrArg (fun l => l v) (hZ i _ y)).trans ?_
      rw [hp, hJ]
      exact congrArg (fun w => (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y k).2 i • w) h1
    rw [h4, hDv, h5, hI]
    set c := cenS C (emC X.L (X.B.u y)) (Fc.χ y) (e i) (evM 𝒜 h y b v) with hc
    have hPb : 𝒜.aP (emC X.L (X.B.u y)) (evM 𝒜 h y b v) = evM 𝒜 h y b v := ((mapBundle 𝒜 h).ev_mem_forms b).1.proj hy v
    have hPc : 𝒜.aP (emC X.L (X.B.u y)) c = c := 𝒜.aP_aP _
    have h6 : cenC C (e i) (emC X.L (X.B.u y), Fc.χ y) (upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u y)) (evM 𝒜 h y b v)) = ((2 : ℝ) • c, 0) := by
      change ((2 : ℝ) • cenS C (emC X.L (X.B.u y)) (Fc.χ y) (e i) (𝒜.aP (emC X.L (X.B.u y)) (evM 𝒜 h y b v)), (0 : ℝ × (Fin X.N → ℝ))) = _
      rw [hPb]
    rw [h6]
    change (1 / 2 : ℝ) • (𝒜.aP _ ((sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y k).2 i • (2 : ℝ) • c) + 𝒜.aK _ ((sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y k).2 i • (0 : ℝ × (Fin X.N → ℝ)))) = _
    rw [smul_zero, map_zero, add_zero, map_smul, map_smul, hPc]
    module
  refine ⟨⟨fun m => ∑ i, Z' i m, fun m x => ?_⟩, fun k y hy v hv => ?_⟩
  · rw [sum_apply, sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (Z' i).incl_comm m x
  · change (mapBundle 𝒜 h).ev le_rfl 1 y ((∑ i, Z' i 0) k) v = _
    rw [sum_apply, map_sum, sum_apply, Finset.sum_congr rfl fun i _ => hev i k y hy v hv]
    set η := (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y k).2
    have h1 : η = ∑ i, η i • e i := by
      conv_lhs => rw [← Finset.univ_sum_single η]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    let Λ : (Fin X.N → ℝ) →L[ℝ] ℝ × (Fin X.N → ℝ) := (𝒜.aP (emC X.L (X.B.u y))).comp ((ContinuousLinearMap.apply ℝ (ℝ × (Fin X.N → ℝ)) (evM 𝒜 h y b v)).comp
      (dG C (emC X.L (X.B.u y)) 0 - dG C (emC X.L (X.B.u y)) (Fc.χ y)))
    change ∑ i, η i • Λ (e i) = Λ η
    conv_rhs => rw [h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul Λ _ _).symm

end SFT.Filler
