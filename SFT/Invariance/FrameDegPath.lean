import SFT.Invariance.BlockGluing
import SFT.Invariance.PathSameRead
import SFT.Invariance.ReadOrChart
import SFT.Invariance.SheetOperator

/-!
# The sign of a map on the oriented kernels along a path

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6, Lemma 6.6.4 and Theorem 6.6.8, and pp. 701–702; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.

Let `L_q` be the linearizations of `f + S_q` along a path `γ(q)`, and `F` an sc-smooth map to `ℝᵐ`. If `L_0` is onto and `TF` maps `ker L_0` isomorphically to `ℝᵐ`, the pair (no columns, `TF`) stabilizes `L_q` for small `q`. The kernels are identified with `ℝᵐ`, and the transport of the orientations does not change the sign of `TF`.

* `Stab.even_iff_of_read_eq`: for operators which are onto, equal readings by conditions without columns have equal signs in frames with equal values of the conditions.
* `Reads.stabT_change`: the linearization of `f + S`, read in two chart points.
* `Reads.exists_kerEquiv`, `Reads.surjective_iff`: the kernel and the image of an operator, read in a chart point.
* `good_iff_value`: when the value stabilizes an operator without columns.
* `frameDeg_linOr`: the sign of a map from a frame of the kernel which is mapped to the standard basis.
* `exists_strong_value`: `TF` along a path in a chart, as a family of continuous linear maps which is continuous for each vector.
* **`eventually_frameDeg_eq`**: the sign is constant for small `q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.General

noncomputable section

universe u

/-! ## 1. Readings by conditions without columns -/

namespace SFT.Orientation

section Even

variable {E F E' F' K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- The parity of the exponent is determined by the orientation. -/
theorem even_iff_of_sgn_eq {T : FredholmOp E F} {r : Or T} {j j' : ℕ} (h : sgn j r = sgn j' r) : Even j ↔ Even j' := by
  have e : ∀ {i : ℕ}, ¬ Even i → sgn i r = sgn 1 r := fun {i} hi => by
    unfold sgn; rw [(Nat.not_even_iff_odd.1 hi).neg_one_pow, pow_one]
  by_cases h1 : Even j <;> by_cases h2 : Even j'
  · exact iff_of_true h1 h2
  · rw [sgn_of_even h1, e h2] at h; exact absurd h.symm (sgn_one_ne r)
  · rw [sgn_of_even h2, e h1] at h; exact absurd h (sgn_one_ne r)
  · exact iff_of_false h1 h2

/-- An operator which is stabilized without columns is onto, and the conditions map its kernel isomorphically. -/
theorem Stab.good_iff {𝒮 : Stab E F (Fin 0 → ℝ) K} {T : FredholmOp E F} : 𝒮.Good T ↔ Surjective T.1 ∧ (∀ v, T.1 v = 0 → 𝒮.π v = 0 → v = 0) ∧ ∀ w, ∃ v, T.1 v = 0 ∧ 𝒮.π v = w := by
  have hc : ∀ x, 𝒮.c x = 0 := fun x => by rw [Subsingleton.elim x 0, map_zero]
  constructor
  · intro h
    refine ⟨fun y => ?_, fun v h1 h2 => ?_, fun w => ?_⟩
    · obtain ⟨v, hv⟩ := h.2 (y, 0)
      exact ⟨v.1, by have := congrArg Prod.fst hv; rwa [Stab.op_apply, hc, add_zero] at this⟩
    · have h3 : (𝒮.op T).1 (v, 0) = (𝒮.op T).1 0 := by
        rw [map_zero, Stab.op_apply, hc, add_zero, h1, h2]; rfl
      exact congrArg Prod.fst (h.1 h3)
    · obtain ⟨v, hv⟩ := h.2 (0, w)
      exact ⟨v.1, by have := congrArg Prod.fst hv; rwa [Stab.op_apply, hc, add_zero] at this, congrArg Prod.snd hv⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun ⟨y, w⟩ => ?_⟩
    · rw [Stab.op_apply, hc, add_zero] at hv
      exact Prod.ext (h2 _ (congrArg Prod.fst hv) (congrArg Prod.snd hv)) (Subsingleton.elim _ _)
    · obtain ⟨v, rfl⟩ := h1 y
      obtain ⟨z, hz, hz'⟩ := h3 (w - 𝒮.π v)
      exact ⟨(v + z, 0), by rw [Stab.op_apply, hc, add_zero, map_add, hz, add_zero, map_add, hz', add_sub_cancel]⟩

/-- **The signs in frames with equal values of the conditions agree**, if the readings agree and there are no columns. -/
theorem Stab.even_iff_of_read_eq {𝒮 : Stab E F (Fin 0 → ℝ) K} {𝒮' : Stab E' F' (Fin 0 → ℝ) K} {T : FredholmOp E F} {T' : FredholmOp E' F'} (h : 𝒮.Good T) (h' : 𝒮'.Good T') (hs : Surjective T.1) (hs' : Surjective T'.1) {m : ℕ}
    {a : Fin m → Ker T} (ha : LinearIndependent ℝ a) (hn : m = finrank ℝ (Ker T)) {a' : Fin m → Ker T'} (ha' : LinearIndependent ℝ a') (hn' : m = finrank ℝ (Ker T')) (e : ∀ i, 𝒮'.π (a' i).1 = 𝒮.π (a i).1) {j j' : ℕ}
    (hr : Stab.read h (sgn j (kerOr hs ha hn)) = Stab.read h' (sgn j' (kerOr hs' ha' hn'))) : Even j ↔ Even j' := by
  have hc : ∀ x, 𝒮.c x = 0 := fun x => by rw [Subsingleton.elim x 0, map_zero]
  have hc' : ∀ x, 𝒮'.c x = 0 := fun x => by rw [Subsingleton.elim x 0, map_zero]
  obtain ⟨-, i1, i2⟩ := Stab.good_iff.1 h'
  -- the vectors of `ker T'` with given conditions
  let ι₀ : K →ₗ[ℝ] E' := LinearMap.fst ℝ E' (Fin 0 → ℝ) ∘ₗ Submodule.subtype _ ∘ₗ (Stab.kerE h').symm.toLinearMap ∘ₗ (LinearMap.id.codRestrict ⊤ fun _ => trivial)
  have k1 : ∀ w, T'.1 (ι₀ w) = 0 := fun w => by
    have := ((Stab.kerE h').symm ⟨w, trivial⟩).2
    have h1 : T'.1 (ι₀ w) + 𝒮'.c ((Stab.kerE h').symm ⟨w, trivial⟩).1.2 = 0 := this
    rwa [hc', add_zero] at h1
  have k2 : ∀ w, 𝒮'.π (ι₀ w) = w := fun w => by
    have h1 := Stab.kerE_apply h' ((Stab.kerE h').symm ⟨w, trivial⟩)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  let i : E →L[ℝ] E' := (LinearMap.toContinuousLinearMap ι₀).comp 𝒮.π
  have : FiniteDimensional ℝ (Ker T) := T.2.finite_ker
  let b : Basis (Fin m) ℝ (Ker T) := Basis.mk ha (ha.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])).ge
  have hb : ⇑b = a := Basis.coe_mk _ _
  have haa : ∀ l, (a' l : E') = i (b l) := fun l => by
    rw [hb]
    refine sub_eq_zero.1 (i1 _ ?_ ?_)
    · rw [map_sub, (show T'.1 (a' l : E') = 0 from (a' l).2)]
      exact (congrArg (0 - ·) (k1 _)).trans (sub_zero 0)
    · rw [map_sub, e]
      exact (congrArg (𝒮.π (a l).1 - ·) (k2 _)).trans (sub_self _)
  have e0 : stabClass T.1 𝒮.c ∘ (Fin.elim0 : Fin 0 → Fin 0 → ℝ) = Fin.elim0 := funext fun l => l.elim0
  have e0' : stabClass T'.1 𝒮'.c ∘ (Fin.elim0 : Fin 0 → Fin 0 → ℝ) = Fin.elim0 := funext fun l => l.elim0
  have v0 := vec_ne_zero_of (T := T) ha hn (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker T))) (coker_of_surjective hs)
  have v0' := vec_ne_zero_of (T := T') ha' hn' (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker T'))) (coker_of_surjective hs')
  have w0 : vec T b hn (stabClass T.1 𝒮.c ∘ (Fin.elim0 : Fin 0 → Fin 0 → ℝ)) (coker_of_surjective hs) ≠ 0 := by rw [vec_congr hb e0 hn hn (coker_of_surjective hs) (coker_of_surjective hs)]; exact v0
  have w0' : vec T' a' hn' (stabClass T'.1 𝒮'.c ∘ (Fin.elim0 : Fin 0 → Fin 0 → ℝ)) (coker_of_surjective hs') ≠ 0 := by rw [vec_congr rfl e0' hn' hn' (coker_of_surjective hs') (coker_of_surjective hs')]; exact v0'
  have key := Stab.kRead_pair h h' i (fun v x _ => by rw [hc', add_zero]; exact k1 _) (fun v => k2 _) b hn (c := (Fin.elim0 : Fin 0 → Fin 0 → ℝ)) (linearIndependent_empty_type (R := ℝ)) (coker_of_surjective hs) ha' haa hn' (linearIndependent_empty_type (R := ℝ)) (coker_of_surjective hs') w0 w0'
  have r1 : rayOfNeZero ℝ _ w0 = kerOr hs ha hn := ray_congr (vec_congr hb e0 _ _ _ _) _ _
  have r1' : rayOfNeZero ℝ _ w0' = kerOr hs' ha' hn' := ray_congr (vec_congr rfl e0' _ _ _ _) _ _
  have key' : Stab.read h (kerOr hs ha hn) = Stab.read h' (kerOr hs' ha' hn') := (Stab.read_eq_iff_kRead_eq h h' _ _).2 (by rw [← r1, ← r1']; exact key)
  rw [Stab.read_sgn, Stab.read_sgn, key'] at hr
  exact even_iff_of_sgn_eq hr

end Even

end SFT.Orientation

/-! ## 2. Operators read in a chart point -/

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr Linearization15 EpGroupoid SFT.Orientation

section Change

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {p p' : ChartPoint A.B (A.X.PObj.levelVal 1 x)}

/-- **The linearization of `f + S`, read in two chart points.** -/
theorem Reads.stabT_change (hf : A.B.IsScFredholmSection f) {S : A.Obj → A.W} (hS : A.B.IsScPlusSection S) (hz : IsZeroAt A.P (sectionAdd A.P f S) (A.X.PObj.levelVal 1 x)) (h : Reads p L (p.stabT hf hS hz)) : Reads p' L (p'.stabT hf hS hz) := by
  have h1 := h.transfer (p' := p') rfl
  have h2 : ((p.transferK p' : ↥p.K →L[ℝ] ↥p'.K) ∘L p.stabT hf hS hz ∘L (p'.transferT p : ↥p'.T →L[ℝ] ↥p.T)) = p'.stabT hf hS hz := by
    refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    change p.fiberMap p' (p.stabT hf hS hz (p'.transferT p w) : p.c.F 0) = _
    rw [ChartPoint.coe_stabT, ChartPoint.coe_stabT, linAt_apply, linAt_apply, ← p.scDeriv_principal_baseDeriv p' (hf.isScSmooth.sectionAdd hS) hz, ChartPoint.coe_transferT_apply, p'.baseDeriv_baseDeriv p w.2]
  exact h2 ▸ h1

/-- An operator is onto if and only if it is onto in a chart point. -/
theorem Reads.surjective_iff {S : ↥p.T →L[ℝ] ↥p.K} (h : Reads p L S) : Surjective L ↔ Surjective S := by
  refine ⟨h.surjective, fun hS w => ?_⟩
  have hP : A.P (w : A.W) = A.X.PObj.levelVal 1 x := w.2
  have h1 : (w : A.W) ∈ p.c.toPartialEquiv.source := p.c.mem_source_of_proj (by rw [hP]; exact p.mem_source)
  have h2 : p.c (w : A.W) = (p.c.φ.model.E.toBase 1 p.z, (p.c (w : A.W)).2) := Prod.ext ((p.c.covers _ h1).trans ((congrArg p.c.φ hP).trans p.toBase_z.symm)) rfl
  have h3 : (p.c.φ.model.E.toBase 1 p.z, (p.c (w : A.W)).2) ∈ p.c.K := by
    have h4 := p.c.toPartialEquiv.map_source h1
    rw [p.c.target_eq] at h4
    rw [← h2, StrongBundleChart.K]
    exact h4
  obtain ⟨v, hv⟩ := hS ⟨(p.c (w : A.W)).2, ⟨(p.c (w : A.W)).2, ρ_eq_self_of_mem_K p.c.isRetraction p.mem_U h3⟩⟩
  obtain ⟨α, hα⟩ := exists_chartVec_eq p rfl v
  refine ⟨α, (p.c.fiberLin_injective p.mem_source) ?_⟩
  exact (h α v hα.symm).symm.trans (congrArg Subtype.val hv)

/-- **The kernel read in a chart point.** -/
theorem Reads.exists_kerEquiv {S : ↥p.T →L[ℝ] ↥p.K} (h : Reads p L S) : ∃ κ : LinearMap.ker L ≃ₗ[ℝ] LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K), ∀ α, ((κ α).1 : p.c.φ.model.E 0) = chartVec p.c.isChart α.1.1 := by
  have hT : tangentFiberModel p.c.isChart (x := x) p.mem_source = p.T := SetLike.coe_injective (coe_T_eq p rfl).symm
  let e : A.X.PObj.tangentFiber x ≃ₗ[ℝ] ↥p.T := (tangentFiberLinearEquiv p.c.isChart p.mem_source).trans (LinearEquiv.ofEq _ _ hT)
  have he : ∀ α, (e α : p.c.φ.model.E 0) = chartVec p.c.isChart α.1 := fun α => rfl
  have h1 : ∀ α, L α = 0 ↔ S (e α) = 0 := fun α => by
    rw [← (p.c.fiberLin_injective p.mem_source).eq_iff, map_zero, ← (Subtype.val_injective (p := (· ∈ p.K))).eq_iff]
    exact ⟨fun h2 => (h α _ (he α)).trans h2, fun h2 => (h α _ (he α)).symm.trans h2⟩
  refine ⟨e.ofSubmodules _ _ (Submodule.ext fun v => ?_), fun α => he α.1⟩
  constructor
  · rintro ⟨α, hα, rfl⟩; exact (h1 α).1 hα
  · intro hv
    exact ⟨e.symm v, (h1 _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hv), e.apply_symm_apply v⟩

end Change

end SBLocalization

end Polyfold

/-! ## 3. The sign from a frame which is mapped to the standard basis -/

namespace SFT

open SFT.Orientation Polyfold.SBLocalization Linearization15 StrongBundle

section Frame

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
  {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hr : SBLocalization.Reads p L S) (hs : Surjective S)

include hr in
/-- **The sign of `T` on the oriented kernel** from a frame of the kernel which `T` maps to the standard basis of `ℝᵐ`. -/
theorem frameDeg_linOr (hsec : A.B.HasScPlusSectionsThrough) {m : ℕ} {T : A.X.PObj.TangentSpace → EuclideanSpace ℝ (Fin m)} {Λ : p.c.φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)} (hΛ : ∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x → Λ (chartVec p.c.isChart α) = T α)
    {a : Fin m → Ker (ptOpr hf p hS)} (ha : LinearIndependent ℝ a) (hn : m = finrank ℝ (Ker (ptOpr hf p hS))) (hΛa : ∀ i, Λ ((a i).1 : p.c.φ.model.E 0) = EuclideanSpace.basisFun (Fin m) ℝ i) {j : ℕ} (hj : readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha hn)) :
    (linOr hf hys o L).dim = m ∧ (frameDeg T (linOr hf hys o L) : ℝ) = (-1) ^ j := by
  classical
  choose α hα using fun i => exists_chartVec_eq p rfl (a i).1
  have hv : ∀ i, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj (α i).1) = A.X.PObj.levelVal 1 x := fun i => congrArg _ (α i).2
  have hT : ∀ i, T (α i).1 = EuclideanSpace.basisFun (Fin m) ℝ i := fun i => by rw [← hΛ _ (hv i), hα, hΛa]
  have h1 : (stdVol m fun k => T (α k).1) = 1 := by
    rw [funext hT]
    exact (congrArg (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det (funext fun i => ((EuclideanSpace.basisFun (Fin m) ℝ).coe_toBasis ▸ rfl))).trans (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det_self
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨O, h2, h3, h4⟩ := exists_frames_linOr hf hys o hS hr hs ha hn hj hv fun i => (hα i).symm
    rw [h2, frameDeg_mk, degSign]
    refine ⟨rfl, ?_⟩
    have h5 : (∃ v ∈ O, 0 < stdVol 0 fun k => T (v k)) ↔ Even j := by
      rw [← h4]
      constructor
      · rintro ⟨v, hv, -⟩
        rwa [Subsingleton.elim (fun i => (α i).1) v]
      · intro h; exact ⟨_, h, by rw [h1]; exact one_pos⟩
    by_cases h6 : Even j
    · rw [if_pos (h5.2 h6), h6.neg_one_pow, Rat.cast_one]
    · rw [if_neg (mt h5.1 h6), (Nat.not_even_iff_odd.1 h6).neg_one_pow, Rat.cast_neg, Rat.cast_one]
  · obtain ⟨O, h2, h3⟩ := degSign_linOr hf hys o hS hr hs hsec hm hΛ hv (by rw [h1]; exact one_ne_zero) ha hn hj fun i => (hα i).symm
    rw [h2, frameDeg_mk, h3, h1, sign_one]
    exact ⟨rfl, by simp⟩

end Frame

/-! ## 4. The tangent map along a path -/

section Value

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {F : X → ULift.{u} W} (hF : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, W) W Homeomorph.ulift.{u}) F)

include hF in
/-- **`TF` along a path in a chart**: a family of continuous linear maps `π_q` on the model space, continuous in `q` for each vector. -/
theorem exists_strong_value {φ : MChart X} (hφ : P.IsChart φ) {k : ℕ} {γ : (Fin k → ℝ) → X} (hγ : (rnPolyfold k).IsScSmoothMap P γ) (hγφ : ∀ q, γ q ∈ φ.source) (h1 : ∀ q, γ q ∈ P.levelSet 1) :
    ∃ π : (Fin k → ℝ) → φ.model.E 0 →L[ℝ] W, (∀ v, Continuous fun q => π q v) ∧ ∀ q (α : P.TangentSpace), P.levelVal 1 (P.tangentProj α) = γ q → π q (chartVec hφ α) = imageVec Homeomorph.ulift.{u} hF α := by
  obtain ⟨R, hR⟩ := φ.model.isScRetract
  have hs := isScSmooth_value hF hφ hR
  have hg := isScSmooth_chart_comp hγ hφ hγφ
  let l : (Fin k → ℝ) → φ.model.E 1 := fun q => levelMap (E := rnSc k) (F := φ.model.E) (fun a => φ (γ a)) 1 q
  have hl : Continuous l := continuousOn_univ.1 ((hg.isSc1.isSc0.continuousOn 1).mono fun _ _ => mem_univ _)
  have e : ∀ q, l q = levelLift φ 1 (γ q) := fun q => φ.model.E.toBase_injective 1 ((hg.isSc1.isSc0.toBase_levelMap (m := 1) (x := q) (mem_univ _)).trans (P.toBase_levelLift hφ (hγφ q) (h1 q)).symm)
  refine ⟨fun q => scDeriv (F := ScBanach.const W) R.U (fun e => (F (φ.symm (R e))).down) (l q), fun v => ?_, fun q α hα => ?_⟩
  · refine continuousOn_univ.1 ((continuousOn_scDeriv_apply hs.isSc1 v).comp hl.continuousOn fun q _ => ?_)
    rw [ScBanach.mem_lvlSet, e, P.toBase_levelLift hφ (hγφ q) (h1 q)]
    exact R.retract_subset (hR ▸ φ.mapsTo_model _ (hγφ q))
  · exact (congrArg (fun z => scDeriv (F := ScBanach.const W) R.U (fun e => (F (φ.symm (R e))).down) z (chartVec hφ α)) (e q)).trans (imageVec_eq_retraction hF hφ hR (hγφ q) hα).symm

end Value

/-! ## 5. The sign along a path -/

section Good

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f)
  {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hr : SBLocalization.Reads p L S) {m : ℕ} {T : A.X.PObj.TangentSpace → EuclideanSpace ℝ (Fin m)} {Λ : p.c.φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)}
  (hΛ : ∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x → Λ (chartVec p.c.isChart α) = T α) {𝒮 : Stab ↥p.T ↥p.K (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin m))} (hπ : ∀ v : ↥p.T, 𝒮.π v = Λ v)

include hr hΛ hπ in
/-- **The value of `T` stabilizes `L` without columns** if and only if `L` is onto and `T` maps `ker L` isomorphically to `ℝᵐ`. -/
theorem good_iff_value : 𝒮.Good (ptOpr hf p hS) ↔ Surjective L ∧ finrank ℝ (LinearMap.ker L) = m ∧ T '' kerCarrier L = univ := by
  obtain ⟨κ, hκ⟩ := hr.exists_kerEquiv
  have hfin : FiniteDimensional ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) := (ptOpr hf p hS).2.finite_ker
  let φ : LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (𝒮.π : ↥p.T →ₗ[ℝ] _) ∘ₗ Submodule.subtype _
  have hφ : ∀ α, φ (κ α) = T α.1.1 := fun α => (hπ _).trans ((congrArg Λ (hκ α)).trans (hΛ _ (congrArg _ α.1.2)))
  have himg : T '' kerCarrier L = univ ↔ Surjective φ := by
    rw [eq_univ_iff_forall]
    refine forall_congr' fun w => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩; exact ⟨κ ⟨α, hα⟩, hφ _⟩
    · rintro ⟨v, rfl⟩; exact ⟨_, ⟨(κ.symm v).1, (κ.symm v).2, rfl⟩, by rw [← hφ, κ.apply_symm_apply]⟩
  rw [himg, hr.surjective_iff, κ.finrank_eq, Stab.good_iff]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨fun v hv hv' => ?_, fun w => ?_⟩⟩
  · have i : Injective φ := (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (h1 v.1 v.2 hv)
    have s : Surjective φ := fun w => by obtain ⟨v, hv, hw⟩ := h2 w; exact ⟨⟨v, hv⟩, hw⟩
    exact ⟨(LinearEquiv.ofBijective φ ⟨i, s⟩).finrank_eq.trans finrank_euclideanSpace_fin, s⟩
  · have i : Injective φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans finrank_euclideanSpace_fin.symm)).2 h2
    exact congrArg Subtype.val ((injective_iff_map_eq_zero _).1 i ⟨v, hv⟩ hv')
  · obtain ⟨v, hv⟩ := h2 w
    exact ⟨v.1, v.2, hv⟩

/-- If conditions without columns stabilize an operator, there is a frame of the kernel on which they are the standard basis. -/
theorem exists_frame_of_good {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {𝒮 : Stab E F (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin m))} {T : FredholmOp E F} (h : 𝒮.Good T) :
    ∃ a : Fin m → Ker T, LinearIndependent ℝ a ∧ m = finrank ℝ (Ker T) ∧ ∀ i, 𝒮.π (a i).1 = EuclideanSpace.basisFun (Fin m) ℝ i := by
  obtain ⟨-, h1, h2⟩ := Stab.good_iff.1 h
  choose a ha hb using fun i => h2 (EuclideanSpace.basisFun (Fin m) ℝ i)
  let φ : Ker T →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (𝒮.π : E →ₗ[ℝ] _) ∘ₗ Submodule.subtype _
  have i : Injective φ := (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (h1 v.1 v.2 hv)
  have s : Surjective φ := fun w => by obtain ⟨v, hv, hw⟩ := h2 w; exact ⟨⟨v, hv⟩, hw⟩
  refine ⟨fun i => ⟨a i, ha i⟩, LinearIndependent.of_comp φ ?_, ((LinearEquiv.ofBijective φ ⟨i, s⟩).finrank_eq.trans finrank_euclideanSpace_fin).symm, hb⟩
  have e : (φ ∘ fun i => (⟨a i, ha i⟩ : Ker T)) = (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := funext fun i => (hb i).trans (by rw [OrthonormalBasis.coe_toBasis])
  rw [e]
  exact (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.linearIndependent

include hr hΛ hπ in
/-- **The sign from the reading.** For each orientation `o` there are a frame of the kernel with the values of the standard basis and an exponent `j`, such that `o` is `(-1)^j` times the frame and the sign of `T` is `(-1)^j`. -/
theorem exists_frame_frameDeg (hsec : A.B.HasScPlusSectionsThrough) (hg : 𝒮.Good (ptOpr hf p hS)) (hs : Surjective S) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys) :
    ∃ (a : Fin m → Ker (ptOpr hf p hS)) (ha : LinearIndependent ℝ a) (hn : m = finrank ℝ (Ker (ptOpr hf p hS))) (j : ℕ), (∀ i, 𝒮.π (a i).1 = EuclideanSpace.basisFun (Fin m) ℝ i) ∧ readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha hn) ∧
      (linOr hf hys o L).dim = m ∧ (frameDeg T (linOr hf hys o L) : ℝ) = (-1) ^ j := by
  obtain ⟨a, ha, hn, hb⟩ := exists_frame_of_good hg
  obtain ⟨j, hj⟩ : ∃ j, readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha hn) := (eq_or_eq_sgn (kerOr (T := ptOpr hf p hS) hs ha hn) (readOr hf hys o hS)).elim (fun e => ⟨0, by rw [e, sgn_of_even Even.zero]⟩) fun e => ⟨1, e⟩
  exact ⟨a, ha, hn, j, hb, hj, frameDeg_linOr hf hys o hS hr hs hsec hΛ ha hn (fun i => (hπ _).symm.trans (hb i)) hj⟩

end Good

section Path

variable {A : SEP.{u}} {f : A.Obj → A.W} [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace A.P (Prod.snd : (Fin n → ℝ) × A.Obj → A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj A.P (Prod.snd : (Fin n → ℝ) × A.Obj → A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × A.Obj) → (Fin n → ℝ) × A.Obj))]

/-- **The sign of `TF` on the oriented kernels is constant for small `q`.** Let `T_q` be the linearization of `f + S_q` at `γ(q)`, and let `L_0`, read as `T_0`, be onto with `TF : ker L_0 ≅ ℝᵐ`. For `q` near `0` each `L` which is read as `T_q` has the same properties, and the sign of `TF` on `ker L`, for the orientation at `γ(q)` transported from `γ(0)`, is the one at `γ(0)`. -/
theorem eventually_frameDeg_eq (hX : A.X.PObj.IsTame) (hbump : A.X.PObj.AdmitsBumpFunctions) (hft : A.B.IsScFredholmSectionTame f) (hsec : A.B.HasScPlusSectionsThrough) {c : StrongBundleChart A.X.PObj A.P} {hc : A.B.IsChart c} {y : (Fin 1 → ℝ) → A.X.PObj.Level 1}
    {hy : ∀ q, A.X.PObj.levelVal 1 (y q) ∈ c.φ.source} (D : PathData hft.toIsScFredholmSection c hc (fun q => A.X.PObj.levelVal 1 (y q)) hy) (hs : ∀ q, A.X.PObj.levelVal 1 (y q) ∈ A.X.PObj.smoothSet) (hγ : (rnPolyfold 1).IsScSmoothMap A.X.PObj fun q => A.X.PObj.levelVal 1 (y q))
    {m : ℕ} {F : A.Obj → ULift.{u} (EuclideanSpace ℝ (Fin m))} (hF : A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) Homeomorph.ulift.{u}) F)
    {L₀ : A.X.PObj.tangentFiber (y (par0 : Icc (0 : Fin 1 → ℝ) 1)) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (y (par0 : Icc (0 : Fin 1 → ℝ) 1))}} (hr₀ : SBLocalization.Reads (chartPtOf c hc (hy (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))) L₀ (D.op hs par0).1)
    (h1 : Surjective L₀) (h2 : finrank ℝ (LinearMap.ker L₀) = m) (h3 : imageVec Homeomorph.ulift.{u} hF '' kerCarrier L₀ = univ) :
    ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0, ∀ L : A.X.PObj.tangentFiber (y b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (y b)}, SBLocalization.Reads (chartPtOf c hc (hy b) (hs b)) L (D.op hs b).1 →
      Surjective L ∧ finrank ℝ (LinearMap.ker L) = m ∧ imageVec Homeomorph.ulift.{u} hF '' kerCarrier L = univ ∧
        ∀ (hγg : (rnPolyfold 1).IsScSmoothMap A.X.PObj fun q => A.X.PObj.levelVal 1 (y (q 0 • (b : Fin 1 → ℝ)))) (h₀ : A.X.PObj.levelVal 1 (y (pt1 0 0 • (b : Fin 1 → ℝ))) = A.X.PObj.levelVal 1 (y (par0 : Icc (0 : Fin 1 → ℝ) 1))) (h₁ : A.X.PObj.levelVal 1 (y (pt1 1 0 • (b : Fin 1 → ℝ))) = A.X.PObj.levelVal 1 (y b))
          (o : Orx f hft.toIsScFredholmSection (A.X.PObj.levelVal 1 (y (par0 : Icc (0 : Fin 1 → ℝ) 1))) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))) (o' : Orx f hft.toIsScFredholmSection (A.X.PObj.levelVal 1 (y b)) (hs b)),
          (orLocalTransport hX hbump hft hsec).transport (fun q => A.X.PObj.levelVal 1 (y (q 0 • (b : Fin 1 → ℝ)))) hγg h₀ h₁ (hs (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs b) o = o' →
            (linOr hft.toIsScFredholmSection (hs (par0 : Icc (0 : Fin 1 → ℝ) 1)) o L₀).dim = m ∧ (linOr hft.toIsScFredholmSection (hs b) o' L).dim = m ∧
              frameDeg (imageVec Homeomorph.ulift.{u} hF) (linOr hft.toIsScFredholmSection (hs b) o' L) = frameDeg (imageVec Homeomorph.ulift.{u} hF) (linOr hft.toIsScFredholmSection (hs (par0 : Icc (0 : Fin 1 → ℝ) 1)) o L₀) := by
  have hγc : Continuous fun q => A.X.PObj.levelVal 1 (y q) := continuousOn_univ.1 hγ.continuousOn
  obtain ⟨π, hπ, hπv⟩ := exists_strong_value hF c.isChart hγ hy fun q => levelVal_mem (y q)
  let j : Fin 0 → Fin D.k := Fin.elim0
  have hS : ∀ b : Icc (0 : Fin 1 → ℝ) 1, (D.op hs b).1 ∈ (chartPtOf c hc (hy b) (hs b)).linSet f := fun b => IsStabKernels.mem_linSet D.isStab hft.toIsScFredholmSection (fun q => hs q) b
  have hg : (D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) par0).Good (D.op hs par0) := (good_iff_value hft.toIsScFredholmSection (hS par0) hr₀ (hπv _) (𝒮 := D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) par0) fun _ => rfl).2 ⟨h1, h2, h3⟩
  have hs₀ := (Stab.good_iff.1 hg).1
  filter_upwards [D.eventually_sameRead_strong hX hbump hft hsec hs hγc j (injective_of_subsingleton _) (fun w => by obtain ⟨v, hv⟩ := hs₀ w; exact ⟨(v, 0), by rw [ContinuousLinearMap.coprod_apply, map_zero, add_zero, hv]⟩) hπ hg] with b ⟨hb, hread⟩ L hr
  have hsb := (Stab.good_iff.1 hb).1
  obtain ⟨k1, k2, k3⟩ := (good_iff_value hft.toIsScFredholmSection (hS b) hr (hπv _) (𝒮 := D.stabSub hs j (π b) b) fun _ => rfl).1 hb
  refine ⟨k1, k2, k3, ?_⟩
  rintro hγg h₀ h₁ o _ rfl
  obtain ⟨a, ha, hn, i, e1, e2, e3, e4⟩ := exists_frame_frameDeg hft.toIsScFredholmSection (hS par0) hr₀ (hπv _) (𝒮 := D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) par0) (fun _ => rfl) hsec hg hs₀ (hs _) o
  obtain ⟨a', ha', hn', i', e1', e2', e3', e4'⟩ := exists_frame_frameDeg hft.toIsScFredholmSection (hS b) hr (hπv _) (𝒮 := D.stabSub hs j (π b) b) (fun _ => rfl) hsec hb hsb (hs b) ((orLocalTransport hX hbump hft hsec).transport (fun q => A.X.PObj.levelVal 1 (y (q 0 • (b : Fin 1 → ℝ)))) hγg h₀ h₁ (hs (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs b) o)
  refine ⟨e3, e3', ?_⟩
  have k := hread hγg h₀ h₁ o
  have k' : Stab.read hb (sgn i' (kerOr hsb ha' hn')) = Stab.read hg (sgn i (kerOr hs₀ ha hn)) := (congrArg (Stab.read hb) e2'.symm).trans (k.trans (congrArg (Stab.read hg) e2))
  have hev := Stab.even_iff_of_read_eq hb hg hsb hs₀ ha' hn' ha hn (fun l => (e1 l).trans (e1' l).symm) k'
  have e5 : ((-1 : ℝ)) ^ i' = (-1) ^ i := by
    by_cases h : Even i
    · rw [h.neg_one_pow, (hev.2 h).neg_one_pow]
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, (Nat.not_even_iff_odd.1 (mt hev.1 h)).neg_one_pow]
  exact Rat.cast_injective (α := ℝ) (e4'.trans (e5.trans e4.symm))

end Path

end SFT
