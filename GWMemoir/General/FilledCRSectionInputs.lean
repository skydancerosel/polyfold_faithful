import GWMemoir.General.FilledCRSectionCalculus
import GWMemoir.General.CRSectionLocalCharts
import GWMemoir.General.SectionComposition
import GWMemoir.General.SmallDifference
import GWMemoir.General.FormSectionScales

/-!
# The readings of a section on the discs and necks as sc-smooth families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proofs of Propositions 4.20
and 4.21.  `u` is a smooth map from a nodal surface, `η` a point of the sc-Banach space
`H^{3+m, δ_m}_c(S, u^*TQ)`, and `A` a holomorphic atlas along `u`.

* `exists_scOp_of_ae`: a linear family of functions on the cylinder which is of class
  `H^{k+m, δ_m}` on level `m` is given by a sc-operator; `exists_scOp_const`: bounded functionals;
* `HolAtlas.edgeCut`: a cut-off `b(s)`, equal to `1` for `s ≥ 0`, with support in the domain of the
  polar coordinates;
* `HolAtlas.neckPair`, `neckPairConst`, `neckPairRem`: the pair `(ψ ∘ u, Tψ η)` on a neck, its
  asymptotic constant, the remainder `b (· - constant)`; **`isScCyl_neckPairRem`**: it is a
  sc-smooth family of class `3`;
* `HolAtlas.discSec`: the reading of `η` on a disc with a cut-off; **`isScCyl_discSec`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs δ_nonneg val_toBaseOff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Sc-operators from linear families -/

section Ops

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {G : ScBanach} {k : ℕ}

/-- **A linear family of functions on the cylinder**, continuous at every point and of class
`H^{k+n, δ_n}` on level `n`, is given by a sc-operator. -/
theorem exists_scOp_of_ae (s : G 0 →ₗ[ℝ] (ℝ × ℝ → ℝ)) (hs : ∀ p, Continuous fun v => s v p)
    (h : ∀ (n : ℕ) (v : G n), ∃ a : H (k + n) (δ_nonneg δ h0 hmono n),
      (valCLM _ _ a : ℝ × ℝ → ℝ) =ᵐ[cyl] s (G.toBase n v)) :
    ∃ T : ScOperator G (Zs δ h0 hmono k), ∀ v, HasVal δ h0 hmono (T 0 v) (s v) := by
  obtain ⟨T₀, hT₀⟩ := exists_clm_of_ae (hd := δ_nonneg δ h0 hmono 0) s hs fun v => h 0 v
  have h2 : IsScOperator (E := G) (F := Zs δ h0 hmono k) T₀ := isScOperator_of_mapsTo fun n v => by
    obtain ⟨a, ha⟩ := h n v
    refine ⟨a, valCLM_injective ?_⟩
    exact (val_toBaseOff k δ h0 hmono n a).trans (Lp.ext (ha.trans (hT₀ _).symm))
  refine ⟨h2.toScOperator, fun v => ?_⟩
  have : h2.toScOperator 0 v = T₀ v := by rw [h2.toScOperator_zero]; rfl
  rw [this]; exact hT₀ v

/-- A bounded functional on level `0` as a sc-operator. -/
theorem exists_scOp_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : G 0 →L[ℝ] V) :
    ∃ T : ScOperator G (ScBanach.const V), ∀ v, T 0 v = f v := by
  have h2 : IsScOperator (E := G) (F := ScBanach.const V) f := isScOperator_of_mapsTo fun n v =>
    ⟨f (G.toBase n v), ScBanach.const_toBase V n _⟩
  exact ⟨h2.toScOperator, fun v => by rw [h2.toScOperator_zero]⟩

/-- Constant maps into a finite-dimensional space are sc-smooth. -/
lemma isScSmooth_const_val {U : Set (G 0)} (hU : IsScDomain G U) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (c : V) :
    IsScSmooth (F := ScBanach.const V) U fun _ => c := by
  have hb : ∀ m, (ScBanach.const V).toBase m c = c := fun m => ScBanach.const_toBase V m c
  refine IsScSmooth.of_contDiffOn_levels hU (fun m x _ => ⟨c, hb m⟩) fun m => ?_
  have e : levelMap (E := G) (F := ScBanach.const V) (fun _ => c) m = fun _ => c :=
    funext fun x => levelMap_eq_of_toBase_eq (hb m)
  rw [e]; exact contDiffOn_const

end Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable (A : HolAtlas (E := E) X u)

/-! ## 2. The necks -/

/-- The width of the collar on which the polar coordinates at `x` are defined. -/
def margin (x : nodalPts X) : ℝ := (A.exists_neck_margin x).choose

lemma margin_pos (x : nodalPts X) : 0 < A.margin x := (A.exists_neck_margin x).choose_spec.1

lemma margin_spec (x : nodalPts X) {p : ℝ × ℝ} (hp : -A.margin x ≤ p.1) :
    expPolar p ∈ (A.neck x).target := (A.exists_neck_margin x).choose_spec.2.2 p hp

/-- **The cut-off `b(s)`**: `1` for `s ≥ 0` and `0` for `s ≤ -ε/2`, `ε` the width of the collar. -/
def edgeCut (x : nodalPts X) (s : ℝ) : ℝ := Real.smoothTransition (1 + 2 * s / A.margin x)

lemma edgeCut_one (x : nodalPts X) {s : ℝ} (hs : 0 ≤ s) : A.edgeCut x s = 1 := by
  have := A.margin_pos x
  exact Real.smoothTransition.one_of_one_le (le_add_of_nonneg_right (by positivity))

lemma edgeCut_zero (x : nodalPts X) {s : ℝ} (hs : s ≤ -A.margin x / 2) : A.edgeCut x s = 0 := by
  have h := A.margin_pos x
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 * s / A.margin x ≤ -1 := by rw [div_le_iff₀ h]; linarith
  linarith

lemma contDiff_edgeCut (x : nodalPts X) : ContDiff ℝ ∞ (A.edgeCut x) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.add ((contDiff_const.mul contDiff_id).div_const _))

/-- The pair `(ψ ∘ u, Tψ η)` on the neck at `x`. -/
def neckPair (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : E × E := (A.neckU x p, A.nv η x p)

/-- The value of `(ψ ∘ u, Tψ η)` at the nodal point. -/
def neckPairConst (η : Section E X) (x : nodalPts X) : E × E :=
  (A.neckQ x (u x.1), rd (A.neckQ x) (u x.1) (η x.1))

/-- **The remainder** `b ((ψ ∘ u, Tψ η) - constant)`. -/
def neckPairRem (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : E × E :=
  A.edgeCut x p.1 • (A.neckPair η x p - A.neckPairConst η x)

variable {A} {η : Section E X}

lemma neckPairRem_periodic (x : nodalPts X) (s t : ℝ) :
    A.neckPairRem η x (s, t + 1) = A.neckPairRem η x (s, t) := by
  simp only [neckPairRem, neckPair, neckU_periodic, nv_periodic]

lemma neckPair_eq (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.neckPair η x p = A.neckPairConst η x + A.neckPairRem η x p := by
  rw [neckPairRem, A.edgeCut_one x hp, one_smul, add_sub_cancel]

section Reg

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi)
  (hη : SecClass 3 d u η) (hS : A.IsSeparated)

include hu hd hd' hη hS in
/-- The pair is `C¹` on the collar. -/
lemma contDiffAt_neckPair (x : nodalPts X) {p : ℝ × ℝ} (hp : -A.margin x ≤ p.1) :
    ContDiffAt ℝ 1 (A.neckPair η x) p := by
  have ht := A.margin_spec x hp
  have hy : A.neckPt x p ∈ (A.neck x).source := (A.neck x).map_target ht
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv ht
  have hn : A.neckPt x p ∉ nodalPts X := fun hn => by
    have h1 := congrArg Subtype.val (hS x ⟨_, hn⟩ hy)
    change A.neckPt x p = x.1 at h1
    rw [h1, A.neck_zero] at h
    exact expPolar_ne_zero p h.symm
  have h1 := contDiffAt_mapRead (A.neck_hol x) (A.neckQ_mem x) hy hu (A.neck_image x _ hy)
  have h2 := contDiffAt_secRead (A.neck_hol x) (A.neckQ_mem x) hy hu hd hd' hη hn
    (A.neck_image x _ hy)
  rw [h] at h1 h2
  have h3 : ContDiffAt ℝ 1 expPolar p := (contDiff_expPolar.of_le (by exact_mod_cast le_top)).contDiffAt
  exact ((h1.of_le (by simp)).comp p h3).prodMk (h2.comp p h3)

include hu hd hd' hη hS in
/-- **The remainder is `C¹`.** -/
lemma contDiff_neckPairRem (x : nodalPts X) : ContDiff ℝ 1 (A.neckPairRem η x) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hm := A.margin_pos x
  rcases le_or_gt (-A.margin x) p.1 with hp | hp
  · have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => A.edgeCut x p.1) p :=
      (((A.contDiff_edgeCut x).comp contDiff_fst).of_le (by exact_mod_cast le_top)).contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun p => A.neckPair η x p - A.neckPairConst η x) p :=
      (contDiffAt_neckPair hu hd hd' hη hS x hp).sub contDiffAt_const
    exact h1.smul h2
  · refine (contDiffAt_const (c := (0 : E × E))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually_lt continuousAt_const hp] with q hq
    rw [neckPairRem, A.edgeCut_zero x (by linarith), zero_smul]

end Reg

section Input

variable {δ : ℕ → ℝ} (h : IsCentre A δ) {Y : ScBanach} {U : Set (Y 0)} (hU : IsScDomain Y U)

include h in
private lemma exists_neck_val {n : ℕ} {f : X.S → E} (x : nodalPts X)
    (hf : ∀ y ∈ (A.neck x).source, PtClass (3 + n) (δ n) f y) (ℓ : E →L[ℝ] ℝ) :
    ∃ v : H (3 + n) (δ_nonneg δ h.pos.le h.mono n), (valCLM _ _ v : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => A.edgeCut x p.1 * (ℓ (f (A.neckPt x p)) - ℓ (f x.1)) :=
  exists_neck_good h.sep x hf ℓ (A.contDiff_edgeCut x)
    (fun s hs => A.edgeCut_zero x (by linarith [A.margin_pos x]))
    (fun s hs => A.edgeCut_one x (by linarith)) (fun p hp => A.margin_spec x hp) _

include hU in
/-- **The remainder on a neck is a sc-smooth family of class `3`.** -/
theorem isScCyl_neckPairRem {q : Y 0 → h.sections 0} (hq : IsScSmooth U q) (x : nodalPts X) :
    IsScCyl δ h.pos.le h.mono 3 U fun y => A.neckPairRem (h.sec (q y)) x := by
  have h1 : IsScCyl δ h.pos.le h.mono 3 U fun _ : Y 0 => fun p : ℝ × ℝ =>
      A.edgeCut x p.1 • (A.neckU x p - A.neckQ x (u x.1)) := by
    refine isScCyl_const hU fun ℓ n => ?_
    obtain ⟨v, hv⟩ := exists_neck_val h (n := n) (f := fun y => A.neckQ x (u y)) x
      (fun y hy => (MapClass.of_contMDiff h.smooth (by omega) (h.nonneg n) (h.lt n)).read (by omega)
        (A.neckQ_mem x) (A.neck_image x y hy)) ℓ
    refine ⟨v, hv.trans (Eventually.of_forall fun p => ?_)⟩
    simp only [map_smul, map_sub, smul_eq_mul]; rfl
  have h2 : IsScCyl δ h.pos.le h.mono 3 U fun y => fun p : ℝ × ℝ =>
      A.edgeCut x p.1 • (A.nv (h.sec (q y)) x p - rd (A.neckQ x) (u x.1) (h.sec (q y) x.1)) := by
    refine isScCyl_of_op hU hq (F := fun v p => A.edgeCut x p.1 •
      (A.nv (h.sec v) x p - rd (A.neckQ x) (u x.1) (h.sec v x.1))) fun ℓ => ?_
    let s : h.sections 0 →ₗ[ℝ] (ℝ × ℝ → ℝ) :=
      { toFun := fun v p => ℓ (A.edgeCut x p.1 •
          (A.nv (h.sec v) x p - rd (A.neckQ x) (u x.1) (h.sec v x.1)))
        map_add' := fun v w => funext fun p => by
          have e : ∀ z, h.sec (v + w) z = h.sec v z + h.sec w z := fun z => by rw [map_add]; rfl
          simp only [nv, e, Pi.add_apply, map_add, map_smul, map_sub, smul_eq_mul]; ring
        map_smul' := fun c v => funext fun p => by
          have e : ∀ z, h.sec (c • v) z = c • h.sec v z := fun z => by rw [map_smul]; rfl
          simp only [nv, e, Pi.smul_apply, map_smul, map_sub, smul_eq_mul, RingHom.id_apply]; ring }
    refine exists_scOp_of_ae s (fun p => ?_) fun n v => ?_
    · exact ℓ.continuous.comp ((((rd (A.neckQ x) _).continuous.comp (h.continuous_sec _)).sub
        ((rd (A.neckQ x) _).continuous.comp (h.continuous_sec _))).const_smul _)
    · obtain ⟨a, ha⟩ := exists_neck_val h (n := n)
        (f := fun y => rd (A.neckQ x) (u y) (h.sec (h.sections.toBase n v) y)) x
        (fun y hy => (h.secClass_toBase v).read (by omega)
          (MapClass.of_contMDiff h.smooth (by omega) (h.nonneg n) (h.lt n)) (A.neckQ_mem x)
          (A.neck_image x y hy)) ℓ
      refine ⟨a, ha.trans (Eventually.of_forall fun p => ?_)⟩
      change _ = ℓ (A.edgeCut x p.1 • (A.nv _ x p - _))
      rw [map_smul, map_sub, smul_eq_mul]; rfl
  refine (h1.prodMk hU h2).congr fun y _ => funext fun p => ?_
  rw [neckPairRem, neckPair, neckPairConst, Prod.mk_sub_mk, Prod.smul_mk]

include hU in
/-- The asymptotic constant depends sc-smoothly on `η`. -/
theorem isScSmooth_neckPairConst {q : Y 0 → h.sections 0} (hq : IsScSmooth U q) (x : nodalPts X)
    (ℓ : E × E →L[ℝ] ℝ) : IsScSmooth (F := ScBanach.const ℝ) U
      fun y => ℓ (A.neckPairConst (h.sec (q y)) x) := by
  let f : h.sections 0 →L[ℝ] ℝ := ⟨{
      toFun := fun v => ℓ (0, rd (A.neckQ x) (u x.1) (h.sec v x.1))
      map_add' := fun v w => by
        have e : h.sec (v + w) x.1 = h.sec v x.1 + h.sec w x.1 := by rw [map_add]; rfl
        rw [e, map_add, ← map_add ℓ, Prod.mk_add_mk, add_zero]
      map_smul' := fun c v => by
        have e : h.sec (c • v) x.1 = c • h.sec v x.1 := by rw [map_smul]; rfl
        rw [e, map_smul, RingHom.id_apply, ← map_smul ℓ, Prod.smul_mk, smul_zero] },
    ℓ.continuous.comp (continuous_const.prodMk ((rd (A.neckQ x) _).continuous.comp
      (h.continuous_sec _)))⟩
  obtain ⟨T, hT⟩ := exists_scOp_const f
  have h1 : IsScSmooth (F := ScBanach.const ℝ) U fun y => T 0 (q y) :=
    IsScSmooth.comp hU (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hq (mapsTo_univ _ _)
  have h2 := isScSmooth_const_val hU (ℓ (A.neckQ x (u x.1), 0))
  refine IsScSmooth.congr hU (fun y _ => ?_) fun k => IsSck.add hU (h2 k) (h1 k)
  have e : A.neckPairConst (h.sec (q y)) x = (A.neckQ x (u x.1), 0) +
      (0, rd (A.neckQ x) (u x.1) (h.sec (q y) x.1)) := by
    rw [neckPairConst, Prod.mk_add_mk, add_zero, zero_add]
  first
    | exact (congrArg ℓ e).trans ((map_add ℓ _ _).trans (congrArg (_ + ·) (hT _).symm))
    | exact ((congrArg ℓ e).trans ((map_add ℓ _ _).trans (congrArg (_ + ·) (hT _).symm))).symm

/-! ## 3. The discs -/

variable (A) in
/-- **The reading of `η` on the disc `i`**, with a cut-off. -/
def discSec (η : Section E X) (i : A.ι) (p : ℝ × ℝ) : E :=
  chiP p • secRead u (A.discQ i) η (A.discPt i p)

include hU in
/-- **The reading on a disc is a sc-smooth family of class `3`.** -/
theorem isScCyl_discSec {q : Y 0 → h.sections 0} (hq : IsScSmooth U q) (i : A.ι) :
    IsScCyl δ h.pos.le h.mono 3 U fun y => A.discSec (h.sec (q y)) i := by
  refine isScCyl_of_op hU hq (F := fun v => A.discSec (h.sec v) i) fun ℓ => ?_
  let s : h.sections 0 →ₗ[ℝ] (ℝ × ℝ → ℝ) :=
    { toFun := fun v p => ℓ (A.discSec (h.sec v) i p)
      map_add' := fun v w => funext fun p => by
        have e : ∀ z, h.sec (v + w) z = h.sec v z + h.sec w z := fun z => by rw [map_add]; rfl
        simp only [discSec, secRead, e, Pi.add_apply, map_add, map_smul, smul_eq_mul]; ring
      map_smul' := fun c v => funext fun p => by
        have e : ∀ z, h.sec (c • v) z = c • h.sec v z := fun z => by rw [map_smul]; rfl
        simp only [discSec, secRead, e, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  refine exists_scOp_of_ae s (fun p => ?_) fun n v => ?_
  · exact ℓ.continuous.comp (((rd (A.discQ i) _).continuous.comp (h.continuous_sec _)).const_smul _)
  · obtain ⟨a, ha⟩ := exists_disc_good (d := δ n) (k := 3 + n)
      (f := fun y => rd (A.discQ i) (u y) (h.sec (h.sections.toBase n v) y)) i
      (fun y hy => ((h.secClass_toBase v).read (by omega)
          (MapClass.of_contMDiff h.smooth (by omega) (h.nonneg n) (h.lt n)) (A.discQ_mem i)
          (A.disc_image i y hy)).off fun hn => disjoint_left.1 (A.disc_avoid i) hy hn) ℓ
      contDiff_chiP (fun p hp => by
        by_contra hne
        exact hp (tsupport_chiP (subset_tsupport _ hne))) (h.nonneg n)
    refine ⟨a, ha.trans (Eventually.of_forall fun p => ?_)⟩
    change _ = ℓ (chiP p • _)
    rw [map_smul, smul_eq_mul]; rfl

end Input

end HolAtlas

end GWMemoir.General
