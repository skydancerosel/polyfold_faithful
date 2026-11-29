import GWMemoir.ScSmoothGlue249
import Polyfold.Chapter2.TangentLift
import Polyfold.Chapter2.TangentBundle
import Polyfold.Chapter2.StrongBundle

/-!
# Theorem 2.57: shift-rotations with smooth parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(p. 58), proved in Appendix 5.1 (pp. 135–146).

For a family of translation-rotations `φ(s,t) = (s + c, t + θ)` of the cylinder, the map
`u ↦ u ∘ φ` is the shift-rotation `τ_{(-c,-θ)}`.  This file shows that a shift-rotation
depending smoothly on a finite-dimensional parameter is a family in the class `IsScFam n` for
every `n` (the class of `GWMemoir.ScSmoothHatAllFam`), on the scales `H^{k+m,δ_m}(ℝ × S¹)` and,
after descent, on the space `E = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)`.  This is
the case `r = 0` of Theorem 5.1 of the appendix (the composition with `(s,t) + d(a,v)`).

* `tr257_shSc k e`: `u ↦ u(s - e₁, t - e₂)` on `Zs k`.
* `tr257_term g d k L R`: the family `p ↦ g(p) · L ∘ τ_{d(p)} ∘ R`, with `g`, `d` smooth on an open
  set `B` and fixed sc-operators `L`, `R`.
* `tr257_isScFam_term`: these families are in the class `IsScFam n` for every `n`; the derivative
  of a term is a sum of three terms (`tr257_termD`), by `hasFDerivAt_shH`.
* `tr257_qOp`: an sc-operator of `scCyl` preserving the vanishing on `I × S¹` descends to the
  restriction spaces.
* `tr257_TOp c θp θm p`: on `E`, `(c₀, r⁺, r⁻) ↦ (c₀, r⁺ ∘ φ⁺, r⁻ ∘ φ⁻)` with
  `φ⁺(s,t) = (s + c, t + θ⁺)`, `φ⁻(s',t') = (s' - c, t' + θ⁻)`, for `c ≥ 0`.
* `tr257_isScFam_TOp`: this family is in the class `IsScFam n` on any open set where `c ≥ 0`.
* `tr257_isScSmooth_G`: `(a, v, ξ) ↦ (a, T(a,v) ξ)` is sc-smooth.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

/-! ## 1. Shift-rotation terms with smooth parameters -/

section Term

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The shift-rotation `u ↦ u(s - e₁, t - e₂)` on the scale `Zs k`, `(Zs k)_m = H^{k+m,δ_m}`. -/
def tr257_shSc (k : ℕ) (e : ℝ × ℝ) : ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k) :=
  ofValSc (fun _ => shH e.1 e.2) fun _ x y h => val_shH_eq _ _ x y h

variable {δ h0 hmono}

lemma tr257_shSc_apply (k : ℕ) (e : ℝ × ℝ) (m : ℕ) (x : (Zs δ h0 hmono k) m) :
    tr257_shSc δ h0 hmono k e m x = shH e.1 e.2 x := rfl

/-- The term `p ↦ g(p) · L ∘ τ_{d(p)} ∘ R`. -/
def tr257_term {P : Type} (g : P → ℝ) (d : P → ℝ × ℝ) {X Y : ScBanach} (k : ℕ)
    (L : ScOperator (Zs δ h0 hmono k) Y) (R : ScOperator X (Zs δ h0 hmono k)) (p : P) :
    ScOperator X Y :=
  smulSc (g p) (L.comp ((tr257_shSc δ h0 hmono k (d p)).comp R))

lemma tr257_term_apply {P : Type} (g : P → ℝ) (d : P → ℝ × ℝ) {X Y : ScBanach} (k : ℕ)
    (L : ScOperator (Zs δ h0 hmono k) Y) (R : ScOperator X (Zs δ h0 hmono k)) (p : P) (m : ℕ)
    (x : X m) :
    tr257_term g d k L R p m x = g p • L m (shH (d p).1 (d p).2 (R m x)) := rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Level-wise continuity of a term. -/
lemma tr257_famC_term {B : Set P} {g : P → ℝ} {d : P → ℝ × ℝ} (hg : ContinuousOn g B)
    (hd : ContinuousOn d B) {X Y : ScBanach} (k : ℕ) (L : ScOperator (Zs δ h0 hmono k) Y)
    (R : ScOperator X (Zs δ h0 hmono k)) : FamC B (tr257_term g d k L R) := by
  intro m
  have h1 : ContinuousOn (fun p : P × X m =>
      ((d p.1, R m p.2) : (ℝ × ℝ) × H (k + m) (hdm m))) (B ×ˢ univ) :=
    (hd.comp continuousOn_fst fun p hp => hp.1).prodMk
      ((R m).continuous.comp continuous_snd).continuousOn
  have h2 := (continuous_shH_joint (k := k + m) (hd := hdm m)).comp_continuousOn h1
  have h3 := (L m).continuous.comp_continuousOn h2
  exact (hg.comp continuousOn_fst fun p hp => hp.1).smul h3

/-- The derivative family of a term: three terms of the same kind, one level down. -/
def tr257_termD (g : P → ℝ) (d : P → ℝ × ℝ) {X Y : ScBanach} (k : ℕ)
    (L : ScOperator (Zs δ h0 hmono k) Y) (R : ScOperator X (Zs δ h0 hmono k)) (q : P × P) :
    ScOperator X.shift Y :=
  tr257_term (fun q : P × P => fderiv ℝ g q.1 q.2) (fun q => d q.1) k L (R.comp (inclSc X)) q +
    tr257_term (fun q : P × P => -(g q.1 * (fderiv ℝ d q.1 q.2).1)) (fun q => d q.1) k L
      ((jSc δ h0 hmono k).comp ((dsW δ h0 hmono k).comp R.shift)) q +
    tr257_term (fun q : P × P => -(g q.1 * (fderiv ℝ d q.1 q.2).2)) (fun q => d q.1) k L
      ((jSc δ h0 hmono k).comp ((dtW δ h0 hmono k).comp R.shift)) q

lemma tr257_infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

/-- The derivative of a term. -/
lemma tr257_famD_term {B : Set P} (hB : IsOpen B) {g : P → ℝ} {d : P → ℝ × ℝ}
    (hg : ContDiffOn ℝ ∞ g B) (hd : ContDiffOn ℝ ∞ d B) {X Y : ScBanach} (k : ℕ)
    (L : ScOperator (Zs δ h0 hmono k) Y) (R : ScOperator X (Zs δ h0 hmono k)) :
    FamD B (tr257_term g d k L R) (tr257_termD g d k L R) := by
  intro m ξ a ha
  set y : H (k + m + 1) (hdm (m + 1)) := R (m + 1) ξ with hy
  set y' : H (k + m + 1) (hdm m) :=
    inclH (hdm m) (hdm (m + 1)) le_rfl (hmono.monotone (Nat.le_succ m)) y with hy'
  have key : R m (X.incl m ξ) = inclH (hdm m) (hdm m) (Nat.le_succ (k + m)) le_rfl y' := by
    rw [← R.incl_comm]; exact valCLM_injective rfl
  have hgD : HasFDerivAt g (fderiv ℝ g a) a :=
    ((hg.differentiableOn tr257_infty_ne_zero) a ha).differentiableAt (hB.mem_nhds ha)
      |>.hasFDerivAt
  have hdD : HasFDerivAt d (fderiv ℝ d a) a :=
    ((hd.differentiableOn tr257_infty_ne_zero) a ha).differentiableAt (hB.mem_nhds ha)
      |>.hasFDerivAt
  have hsh := hasFDerivAt_shH (k := k + m) (hd := hdm m) y' (d a)
  have hcomp := (L m).hasFDerivAt.comp a (hsh.comp a hdD)
  have hall := hgD.smul hcomp
  have e : (fun a' => tr257_term g d k L R a' m (X.incl m ξ)) = fun a' =>
      g a' • ((L m) ∘ (fun c : ℝ × ℝ =>
        shH c.1 c.2 (inclH (hdm m) (hdm m) (Nat.le_succ (k + m)) le_rfl y')) ∘ d) a' := by
    funext a'
    rw [tr257_term_apply, key]; rfl
  refine ⟨_, (by rw [e]; exact hall), fun b => ?_⟩
  · have e1 : (R.comp (inclSc X)) m ξ =
        inclH (hdm m) (hdm m) (Nat.le_succ (k + m)) le_rfl y' := key
    have e2 : (jSc δ h0 hmono k).comp ((dsW δ h0 hmono k).comp R.shift) m ξ =
        dsH (k + m) (hdm m) y' := by
      apply valCLM_injective
      exact val_dsH_eq (k := k + m) (k' := k + m) (hd := hdm (m + 1)) (hd' := hdm m) y y' rfl
    have e3 : (jSc δ h0 hmono k).comp ((dtW δ h0 hmono k).comp R.shift) m ξ =
        dtH (k + m) (hdm m) y' := by
      apply valCLM_injective
      exact val_dtH_eq (k := k + m) (k' := k + m) (hd := hdm (m + 1)) (hd' := hdm m) y y' rfl
    change _ = tr257_term _ _ k L (R.comp (inclSc X)) (a, b) m ξ +
      tr257_term _ _ k L ((jSc δ h0 hmono k).comp ((dsW δ h0 hmono k).comp R.shift)) (a, b) m ξ +
      tr257_term _ _ k L ((jSc δ h0 hmono k).comp ((dtW δ h0 hmono k).comp R.shift)) (a, b) m ξ
    rw [tr257_term_apply, tr257_term_apply, tr257_term_apply, e1, e2, e3]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, Function.comp]
    have hX : ∀ (A B : H (k + m) (hdm m)) (e : P →L[ℝ] ℝ × ℝ),
        ((-dirCLM A B).comp e) b = -((e b).1 • A + (e b).2 • B) := fun A B e => by
      simp [dirCLM]
    erw [ContinuousLinearMap.comp_apply, hX]
    erw [map_neg, map_add, map_smul, map_smul]
    module

/-- Smoothness of the coefficients of the derivative family. -/
lemma tr257_contDiffOn_fderiv_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set P} (hB : IsOpen B) {f : P → F} (hf : ContDiffOn ℝ ∞ f B) :
    ContDiffOn ℝ ∞ (fun q : P × P => fderiv ℝ f q.1 q.2) (B ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) B :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hB).1 hf).2
  have h2 : ContDiffOn ℝ ∞ (fun q : P × P => fderiv ℝ f q.1) (B ×ˢ univ) :=
    h1.comp contDiff_fst.contDiffOn fun q hq => hq.1
  exact h2.clm_apply contDiff_snd.contDiffOn

lemma tr257_contDiffOn_fst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set P} {f : P → F} (hf : ContDiffOn ℝ ∞ f B) :
    ContDiffOn ℝ ∞ (fun q : P × P => f q.1) (B ×ˢ univ) :=
  hf.comp contDiff_fst.contDiffOn fun _ hq => hq.1

/-- **Shift-rotation terms with smooth parameters are in the class `IsScFam n`**, for every
`n`. -/
theorem tr257_isScFam_term (n : ℕ) {Y : ScBanach} (k : ℕ) (L : ScOperator (Zs δ h0 hmono k) Y) :
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : ScBanach} {B : Set P},
      IsOpen B → ∀ {g : P → ℝ} {d : P → ℝ × ℝ}, ContDiffOn ℝ ∞ g B → ContDiffOn ℝ ∞ d B →
      ∀ R : ScOperator X (Zs δ h0 hmono k), IsScFam n P X Y B (tr257_term g d k L R) := by
  induction n with
  | zero =>
    intro P _ _ X B _ g d hg hd R
    exact tr257_famC_term hg.continuousOn hd.continuousOn k L R
  | succ n ih =>
    intro P _ _ X B hB g d hg hd R
    refine ⟨tr257_famC_term hg.continuousOn hd.continuousOn k L R, tr257_termD g d k L R,
      tr257_famD_term hB hg hd k L R, ?_⟩
    have hB2 : IsOpen (B ×ˢ (univ : Set P)) := hB.prod isOpen_univ
    have hd1 := tr257_contDiffOn_fst hd
    have hg1 := tr257_contDiffOn_fst hg
    have hdd := tr257_contDiffOn_fderiv_apply hB hd
    have c1 := tr257_contDiffOn_fderiv_apply hB hg
    have c2 : ContDiffOn ℝ ∞ (fun q : P × P => -(g q.1 * (fderiv ℝ d q.1 q.2).1)) (B ×ˢ univ) :=
      (hg1.mul (contDiff_fst.comp_contDiffOn hdd)).neg
    have c3 : ContDiffOn ℝ ∞ (fun q : P × P => -(g q.1 * (fderiv ℝ d q.1 q.2).2)) (B ×ˢ univ) :=
      (hg1.mul (contDiff_snd.comp_contDiffOn hdd)).neg
    exact ((ih hB2 c1 hd1 _).add (ih hB2 c2 hd1 _)).add (ih hB2 c3 hd1 _)

end Term

/-! ## 2. Descent to the restriction spaces and the family `T` on `E` -/

section Pair

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "Ep" => scPair δ h0 hmono

/-- An sc-operator of `scCyl` taking the maps vanishing on `I × S¹` to maps vanishing on `J × S¹`
descends to the restriction spaces. -/
def tr257_qOp (I J : Set ℝ) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (S : ScOperator (scCyl δ h0 hmono) (scCyl δ h0 hmono))
    (hS : ∀ m (u : (scCyl δ h0 hmono) m), Van I (valCLM (3 + m) (hdm m) u) →
      Van J (valCLM (3 + m) (hdm m) (S m u))) :
    ScOperator (scRestr δ h0 hmono I hI) (scRestr δ h0 hmono J hJ) where
  lvl m := ((scCyl δ h0 hmono).levelSub (vanishH δ h0 hmono I hI) m).liftQL
      (((scCyl δ h0 hmono).levelSub (vanishH δ h0 hmono J hJ) m).mkQL.comp (S m))
      fun u hu => (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (hS m u (memL.1 hu)))
  incl_comm m x := by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.Quotient.mk ((scCyl δ h0 hmono).incl m (S (m + 1) u)) =
      Submodule.Quotient.mk (S m ((scCyl δ h0 hmono).incl m u))
    rw [S.incl_comm]

lemma tr257_qOp_mk (I J : Set ℝ) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (S : ScOperator (scCyl δ h0 hmono) (scCyl δ h0 hmono)) (hS) (m : ℕ)
    (u : (scCyl δ h0 hmono) m) :
    tr257_qOp δ h0 hmono I J hI hJ S hS m (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (S m u) := rfl

/-- `r⁺ ↦ r⁺ ∘ φ⁺`, `φ⁺(s,t) = (s + c, t + θ)`, on `H^{3+m,δ_m}(ℝ⁺ × S¹)`, for `c ≥ 0`. -/
def tr257_TP (c θ : ℝ) (hc : 0 ≤ c) : ScOperator (scHalfPos δ h0 hmono) (scHalfPos δ h0 hmono) :=
  tr257_qOp δ h0 hmono (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    (tr257_shSc δ h0 hmono 3 (-c, -θ)) fun _ _ hu =>
      van_shH hu (-c) (-θ) fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith

/-- `r⁻ ↦ r⁻ ∘ φ⁻`, `φ⁻(s',t') = (s' - c, t' + θ)`, on `H^{3+m,δ_m}(ℝ⁻ × S¹)`, for `c ≥ 0`. -/
def tr257_TN (c θ : ℝ) (hc : 0 ≤ c) : ScOperator (scHalfNeg δ h0 hmono) (scHalfNeg δ h0 hmono) :=
  tr257_qOp δ h0 hmono (Iio 0) (Iio 0) measurableSet_Iio measurableSet_Iio
    (tr257_shSc δ h0 hmono 3 (c, -θ)) fun _ _ hu =>
      van_shH hu c (-θ) fun s hs => by simp only [mem_Iio] at hs ⊢; linarith

/-- The operator `(c₀, r⁺, r⁻) ↦ (c₀, S⁺ r⁺, S⁻ r⁻)` on `E`. -/
def tr257_pairOp (Sp : ScOperator (scHalfPos δ h0 hmono) (scHalfPos δ h0 hmono))
    (Sn : ScOperator (scHalfNeg δ h0 hmono) (scHalfNeg δ h0 hmono)) : ScOperator Ep Ep where
  lvl m := (ContinuousLinearMap.id ℝ ℝ).prodMap ((Sp m).prodMap (Sn m))
  incl_comm m x := Prod.ext rfl (Prod.ext (Sp.incl_comm m x.2.1) (Sn.incl_comm m x.2.2))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open scoped Classical in
/-- **The family `T`**: `T(p) (c₀, r⁺, r⁻) = (c₀, r⁺ ∘ φ⁺_p, r⁻ ∘ φ⁻_p)` with
`φ⁺_p(s,t) = (s + c(p), t + θ⁺(p))` and `φ⁻_p(s',t') = (s' - c(p), t' + θ⁻(p))`, for `c(p) ≥ 0`
(and `0` otherwise). -/
def tr257_TOp (c θp θm : P → ℝ) (p : P) : ScOperator Ep Ep :=
  if hc : 0 ≤ c p then
    tr257_pairOp δ h0 hmono (tr257_TP δ h0 hmono (c p) (θp p) hc)
      (tr257_TN δ h0 hmono (c p) (θm p) hc)
  else ScOperator.zeroOp Ep Ep

lemma tr257_TOp_apply (c θp θm : P → ℝ) {p : P} (hc : 0 ≤ c p) (m : ℕ) (c₀ : ℝ)
    (u v : (scCyl δ h0 hmono) m) :
    tr257_TOp δ h0 hmono c θp θm p m (c₀, Submodule.Quotient.mk u, Submodule.Quotient.mk v) =
      (c₀, Submodule.Quotient.mk (shH (-c p) (-θp p) u),
        Submodule.Quotient.mk (shH (c p) (-θm p) v)) := by
  simp only [tr257_TOp, dif_pos hc]
  rfl

open Glue249 in
/-- The family on the representatives `ℝ ⊕ H ⊕ H`, followed by the quotient map. -/
def tr257_TRep (c θp θm : P → ℝ) (p : P) : ScOperator (Erep δ h0 hmono) Ep :=
  (Qrep δ h0 hmono).comp ((inlSc (ScBanach.const ℝ) (Xr 3 δ h0 hmono)).comp
      (fstSc (ScBanach.const ℝ) (Xr 3 δ h0 hmono))) +
    tr257_term (fun _ => (1 : ℝ)) (fun p => (-c p, -θp p)) 3
      ((Qrep δ h0 hmono).comp ((inrSc (ScBanach.const ℝ) (Xr 3 δ h0 hmono)).comp
        (inlSc (scCylOff 3 δ h0 hmono) (scCylOff 3 δ h0 hmono))))
      ((fstSc (scCylOff 3 δ h0 hmono) (scCylOff 3 δ h0 hmono)).comp
        (sndSc (ScBanach.const ℝ) (Xr 3 δ h0 hmono))) p +
    tr257_term (fun _ => (1 : ℝ)) (fun p => (c p, -θm p)) 3
      ((Qrep δ h0 hmono).comp ((inrSc (ScBanach.const ℝ) (Xr 3 δ h0 hmono)).comp
        (inrSc (scCylOff 3 δ h0 hmono) (scCylOff 3 δ h0 hmono))))
      ((sndSc (scCylOff 3 δ h0 hmono) (scCylOff 3 δ h0 hmono)).comp
        (sndSc (ScBanach.const ℝ) (Xr 3 δ h0 hmono))) p

open Glue249 in
lemma tr257_TOp_Qrep (c θp θm : P → ℝ) {p : P} (hc : 0 ≤ c p) (m : ℕ)
    (x : (Erep δ h0 hmono) m) :
    tr257_TOp δ h0 hmono c θp θm p m (Qrep δ h0 hmono m x) = tr257_TRep δ h0 hmono c θp θm p m x := by
  obtain ⟨c₀, u, v⟩ := x
  have e1 : tr257_TRep δ h0 hmono c θp θm p m (c₀, u, v) =
      Qrep δ h0 hmono m (c₀, shH (-c p) (-θp p) u, shH (c p) (-θm p) v) := by
    change Qrep δ h0 hmono m (c₀, 0) + (1 : ℝ) • Qrep δ h0 hmono m (0, shH (-c p) (-θp p) u, 0) +
      (1 : ℝ) • Qrep δ h0 hmono m (0, 0, shH (c p) (-θm p) v) = _
    rw [one_smul, one_smul, ← map_add, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero,
      Prod.snd_zero]
    · exact (add_zero (c₀ + 0)).trans (add_zero c₀)
    · exact (add_zero (0 + shH (-c p) (-θp p) u)).trans (zero_add (shH (-c p) (-θp p) u))
    · exact (congrArg (fun z => z + shH (c p) (-θm p) v)
        (add_zero (0 : (scCylOff 3 δ h0 hmono) m))).trans (zero_add (shH (c p) (-θm p) v))
  rw [e1, Qrep_apply, Qrep_apply]
  simp only [tr257_TOp, dif_pos hc]
  rfl

/-- **The family `T` is in the class `IsScFam n`** on every open set where `c ≥ 0`, for smooth
`c`, `θ⁺`, `θ⁻`. -/
theorem tr257_isScFam_TOp (n : ℕ) {B : Set P} (hB : IsOpen B) {c θp θm : P → ℝ}
    (hc : ContDiffOn ℝ ∞ c B) (hθp : ContDiffOn ℝ ∞ θp B) (hθm : ContDiffOn ℝ ∞ θm B)
    (hc0 : ∀ p ∈ B, 0 ≤ c p) : IsScFam n P Ep Ep B (tr257_TOp δ h0 hmono c θp θm) := by
  have h1 : ContDiffOn ℝ ∞ (fun _ : P => (1 : ℝ)) B := contDiffOn_const
  have hdp : ContDiffOn ℝ ∞ (fun p => (-c p, -θp p)) B := hc.neg.prodMk hθp.neg
  have hdm' : ContDiffOn ℝ ∞ (fun p => (c p, -θm p)) B := hc.prodMk hθm.neg
  have hS : IsScFam n P (Glue249.Erep δ h0 hmono) Ep B (tr257_TRep δ h0 hmono c θp θm) :=
    ((isScFam_const n B _).add (tr257_isScFam_term n 3 _ hB h1 hdp _)).add
      (tr257_isScFam_term n 3 _ hB h1 hdm' _)
  exact IsScFam.descend hB (Glue249.Qrep δ h0 hmono) (Glue249.Qrep_surjective δ h0 hmono)
    (fun a ha m x => tr257_TOp_Qrep δ h0 hmono c θp θm (hc0 a ha) m x) hS

end Pair

/-! ## 3. The map `(a, v, ξ) ↦ (a, T(a,v) ξ)` -/

section G

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- `(a, v, ξ) ↦ a` as an sc-operator. -/
def tr257_fstA : ScOperator ((ScBanach.const (ℂ × W)).prod Ep) (ScBanach.const ℂ) :=
  (ScOperator.ofConst (ContinuousLinearMap.fst ℝ ℂ W)).comp
    (ScBanach.prodFstOp (ScBanach.const (ℂ × W)) Ep)

/-- The map `G(a, v, ξ) = (a, T(a,v) ξ)`. -/
def tr257_G (c θp θm : ℂ × W → ℝ) :
    ((ScBanach.const (ℂ × W)).prod Ep) 0 → ((ScBanach.const ℂ).prod Ep) 0 :=
  Polyfold.scPair (tr257_fstA δ h0 hmono 0) (famMap (tr257_TOp δ h0 hmono c θp θm))

lemma tr257_G_apply (c θp θm : ℂ × W → ℝ) (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) :
    tr257_G δ h0 hmono c θp θm q = (q.1.1, tr257_TOp δ h0 hmono c θp θm q.1 0 q.2) := rfl

/-- **`G` is sc-smooth** on `B ⊕ E`, for `B` open with `c ≥ 0` on `B`. -/
theorem tr257_isScSmooth_G {B : Set (ℂ × W)} (hB : IsOpen B) {c θp θm : ℂ × W → ℝ}
    (hc : ContDiffOn ℝ ∞ c B) (hθp : ContDiffOn ℝ ∞ θp B) (hθm : ContDiffOn ℝ ∞ θm B)
    (hc0 : ∀ p ∈ B, 0 ≤ c p) :
    IsScSmooth (famDom Ep B) (tr257_G δ h0 hmono c θp θm) := by
  intro k
  have hU := isScDomain_famDom (X := Ep) hB
  exact IsSck.scPair hU ((tr257_fstA δ h0 hmono).isScSmooth hU k)
    ((tr257_isScFam_TOp δ h0 hmono k hB hc hθp hθm hc0).isSck hB)

end G

end Trans257

end GWMemoir.Neck
