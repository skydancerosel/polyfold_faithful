import SFT.Building.HatProjection

/-!
# The glued maps as a family on the surface before gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 11.1.

Let `w⁰_p` be an sc-smooth family of maps on the surface with the ends (`EndSystem.MapFamily`), and let `N` be necks with sc-smooth parameters `a_i(p)`. The glued map is
`β(s - R/2) w⁰_p(s, t) + β(-(s - R/2)) w⁰_p(R - s, ϑ - t)` on the necks with `a_i(p) ≠ 0`. In this file a family `ŵ_p` on the surface before gluing is constructed which has these values
for `s ≤ R/2 + 3` on both sides.

* `wideCut a`: `(h^x, h^y) ↦ β(s - R/2 - 4) ⊕_a(h^x, h^y)` in both coordinates of the neck; at `a = 0` it is the identity. `fnC_wideCut_fst`, `fnC_wideCut_snd`: the values for
  `s ≤ R/2 + 3`; `fnC_wideCut_fst_near`, `fnC_wideCut_snd_near`: for `s ≤ 2` nothing changes. **`isScSmooth_wideCut_comp`**.
* **`EndSystem.NeckRead`**: the two ends of a neck in coordinates; for `a_i ≠ 0` the loops at the two ends agree after the identification.
* **`EndSystem.MapFamily.exists_glued`**: the family `ŵ_p`.
* `EndSystem.MapFamily.exists_pullData`: the data `(O, a, ŵ_p)` of `HatProjection.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

/-! ## 1. The cut-off gluing with a wider cut-off -/

section Wide

open Orbit

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {ι : Type} [Fintype ι]

include hβ in
lemma isStep_wide : IsStep (fun s => β (s - 4) * (1 - β s)) 0 5 where
  smooth := (hβ.smooth.comp (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub hβ.smooth)
  left s hs := by rw [hβ.one_of_le s (by linarith), sub_self, mul_zero]
  right s hs := by rw [hβ.zero_of_ge (by linarith : 1 ≤ s - 4), zero_mul]

variable (ℓ δ h0 hmono ι) in
/-- **`(h^x, h^y) ↦ β(· - 4) ⊕_a(h^x, h^y)`** in the coordinates `(s, t)` and `(s', t')`; the identity for `a = 0`. -/
def wideCut (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  blockOp (vecOp (cutPP ℓ δ h0 hmono (isStep_β3 hβ) a)) (vecOp (cutPN ℓ δ h0 hmono (isStep_wide hβ) a))
    (vecOp (cutNN ℓ δ h0 hmono (isStep_β3 hβ) a)) (vecOp (cutNP ℓ δ h0 hmono (isStep_wide hβ) a))

lemma wideCut_fst (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι) : (wideCut ℓ δ h0 hmono hβ ι a m x).1 i =
    cutPP ℓ δ h0 hmono (isStep_β3 hβ) a m (x.1 i) + cutPN ℓ δ h0 hmono (isStep_wide hβ) a m (x.2 i) := rfl

lemma wideCut_snd (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι) : (wideCut ℓ δ h0 hmono hβ ι a m x).2 i =
    cutNN ℓ δ h0 hmono (isStep_β3 hβ) a m (x.2 i) + cutNP ℓ δ h0 hmono (isStep_wide hβ) a m (x.1 i) := rfl

theorem wideCut_zero (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) : wideCut ℓ δ h0 hmono hβ ι 0 m x = x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [wideCut_fst, cutPP_zero, cutPN_zero, one_smul, add_zero]
  · rw [wideCut_snd, cutNN_zero, cutNP_zero, one_smul, add_zero]

theorem isScFam_wideCut (n : ℕ) : IsScFam n ℂ (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) (Metric.ball 0 (stepRad 5)) (wideCut ℓ δ h0 hmono hβ ι) := by
  have hs : Metric.ball (0 : ℂ) (stepRad 5) ⊆ Metric.ball 0 (1 / 2) := Metric.ball_subset_ball (stepRad_le 5)
  exact isScFam_block (isScFam_vec ((isScFam_cutPP (isStep_β3 hβ) n).mono hs)) (isScFam_vec (isScFam_cutPN (isStep_wide hβ) n))
    (isScFam_vec ((isScFam_cutNN (isStep_β3 hβ) n).mono hs)) (isScFam_vec (isScFam_cutNP (isStep_wide hβ) n))

/-- **It is sc-smooth in `(a, h)`**, `a = 0` included. -/
theorem isScSmooth_wideCut_comp {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {α : E 0 → ℂ} {h : E 0 → (pairSc ℓ δ h0 hmono ι) 0}
    (hα : IsScSmooth (E := E) (F := ScBanach.const ℂ) U α) (hh : IsScSmooth (E := E) (F := pairSc ℓ δ h0 hmono ι) U h) (hαB : ∀ x ∈ U, ‖α x‖ < 1 / 4) :
    IsScSmooth (E := E) (F := pairSc ℓ δ h0 hmono ι) U fun x => wideCut ℓ δ h0 hmono hβ ι (α x) 0 (h x) :=
  isScSmooth_family_comp hU Metric.isOpen_ball (fun n => isScFam_wideCut hβ n) hα hh fun x hx => ball_quarter_subset (by norm_num) (by simpa using hαB x hx)

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) {m : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι)
include ha0 ha

omit [Fintype ι] in
lemma five_lt_glLength : 5 < glLength a / 2 := lt_half_glLength ha0 (ha.trans_le (quarter_le_stepRad (by norm_num)))

/-- **The values for `s ≤ R/2 + 3`**: `β(s - R/2) h^x(s, t) + β(-(s - R/2)) h^y(s - R, t - ϑ)`. -/
theorem fnC_wideCut_fst (p : Ici (0 : ℝ) × S1) (hp : p.1.1 ≤ glLength a / 2 + 3) (hp' : p.1.1 ≤ glLength a) :
    fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk ((wideCut ℓ δ h0 hmono hβ ι a m x).1 i) p =
      β (p.1.1 - glLength a / 2) * fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (x.1 i) p + β (-(p.1.1 - glLength a / 2)) *
        fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (x.2 i) (⟨p.1.1 - glLength a, sub_nonpos.2 hp'⟩, p.2 - ((glTwist a : ℝ) : S1)) := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  rw [wideCut_fst]
  change fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (cutPP ℓ δ h0 hmono (isStep_β3 hβ) a m (qPo ℓ δ h0 hmono m _) + cutPN ℓ δ h0 hmono (isStep_wide hβ) a m (qNo ℓ δ h0 hmono m _)) p =
    _ * fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) p + _ * fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) _
  rw [cutPP_mk _ ha0, cutPN_mk _ ha0 (ha.trans_le (quarter_le_stepRad (by norm_num))), ← map_add, fnC_modP_mk, fnC_modP_mk, fnC_modN_mk]
  simp only [repC_add, Pi.add_apply, repC_mulHL, repC_shH']
  rw [hβ.one_of_le (p.1.1 - glLength a / 2 - 4) (by linarith), one_mul, one_sub_β hβ]

/-- The values on the second half-cylinder, for `s = -s' ≤ R/2 + 3`: `β(s - R/2) h^y(s', t') + β(-(s - R/2)) h^x(s' + R, t' + ϑ)`. -/
theorem fnC_wideCut_snd (p : Iic (0 : ℝ) × S1) (hp : -p.1.1 ≤ glLength a / 2 + 3) (hp' : 0 ≤ p.1.1 + glLength a) :
    fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk ((wideCut ℓ δ h0 hmono hβ ι a m x).2 i) p =
      β (-p.1.1 - glLength a / 2) * fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (x.2 i) p + β (-(-p.1.1 - glLength a / 2)) *
        fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (x.1 i) (⟨p.1.1 + glLength a, hp'⟩, p.2 + ((glTwist a : ℝ) : S1)) := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  rw [wideCut_snd]
  change fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (cutNN ℓ δ h0 hmono (isStep_β3 hβ) a m (qNo ℓ δ h0 hmono m _) + cutNP ℓ δ h0 hmono (isStep_wide hβ) a m (qPo ℓ δ h0 hmono m _)) p =
    _ * fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) p + _ * fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) _
  rw [cutNN_mk _ ha0, cutNP_mk _ ha0 (ha.trans_le (quarter_le_stepRad (by norm_num))), ← map_add, fnC_modN_mk, fnC_modN_mk, fnC_modP_mk]
  simp only [repC_add, Pi.add_apply, repC_mulHL, repC_shH']
  have e1 : (p.1 : ℝ) - -glLength a = p.1 + glLength a := sub_neg_eq_add _ _
  have e2 : p.2 - ((-glTwist a : ℝ) : S1) = p.2 + ((glTwist a : ℝ) : S1) := by rw [AddCircle.coe_neg]; exact sub_neg_eq_add _ _
  rw [e1, e2, hβ.one_of_le (-p.1.1 - glLength a / 2 - 4) (by linarith), one_mul, one_sub_β hβ]

/-- For `s ≤ 2` nothing changes. -/
theorem fnC_wideCut_fst_near (p : Ici (0 : ℝ) × S1) (hp : p.1.1 ≤ 2) :
    fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk ((wideCut ℓ δ h0 hmono hβ ι a m x).1 i) p = fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (x.1 i) p := by
  have h5 := five_lt_glLength ha0 ha
  rw [fnC_wideCut_fst hβ ha0 ha hk x i p (by linarith) (by linarith), hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_mul, zero_mul, add_zero]

theorem fnC_wideCut_snd_near (p : Iic (0 : ℝ) × S1) (hp : -p.1.1 ≤ 2) :
    fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk ((wideCut ℓ δ h0 hmono hβ ι a m x).2 i) p = fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (x.2 i) p := by
  have h5 := five_lt_glLength ha0 ha
  rw [fnC_wideCut_snd hβ ha0 ha hk x i p (by linarith) (by linarith), hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_mul, zero_mul, add_zero]

end Wide

/-! ## 2. The glued family -/

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {I : Type} {Z : ScBanach} {U D : Set (Z 0)}
  {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The coordinates of a family of maps on the neck `i`**: `w_p = q^x(par p, t) + h^x_p(s, t)` and `w_p = q^y(par p, t) + h^y_p(-s, -t)`, `s ≥ 0`, with smooth families `q^x`, `q^y` of loops,
which agree after the identification `t ↦ ϑ - t` if `a_i(p) ≠ 0`. -/
def Necks.NeckRead (N : W.Necks I) (U : Set (Z 0)) (w : Z 0 → X.S → V) (par : Z 0 → P) (a : Z 0 → I → ℂ) (i : I) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (crd : V ≃L[ℝ] (ι → ℝ)) (qx qy : P × ℝ → V) (h : Z 0 → (pairSc 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i) ι) 0),
    ContDiff ℝ ∞ qx ∧ ContDiff ℝ ∞ qy ∧ (∀ p t, qx (p, t + 1) = qx (p, t)) ∧ (∀ p t, qy (p, t + 1) = qy (p, t)) ∧
    IsScSmooth (E := Z) (F := pairSc 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i) ι) U h ∧
    (∀ p ∈ U, ∀ (s : Ici (0 : ℝ)) (t : ℝ), w p (X.polar (N.φ (i, true)) (s, t)) = qx (par p, t) + crd.symm fun j =>
      fnC (Ici 0) (Orbit.modP 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) (m := 0) (Nat.le_succ 2) ((h p).1 j) (s, (t : S1))) ∧
    (∀ p ∈ U, ∀ (s : Iic (0 : ℝ)) (t : ℝ), w p (X.polar (N.φ (i, false)) (-s, -t)) = qy (par p, -t) + crd.symm fun j =>
      fnC (Iic 0) (Orbit.modN 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) (m := 0) (Nat.le_succ 2) ((h p).2 j) (s, (t : S1))) ∧
    ∀ p ∈ U, a p i ≠ 0 → ∀ t, qx (par p, t) = qy (par p, glTwist (a p i) - t)

/-- **The change of the maps on the neck `i`**: `C_p` is the glued map minus `w_p` on the two discs, for `s ≤ R/2 + 3`; it vanishes off the discs, for `s ≤ 2`, and for `a_i(p) = 0`; and
`w_p + C_p` is asymptotic to loops at both ends. -/
theorem Necks.NeckRead.exists_change (N : W.Necks I) {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : IsScDomain Z U) {w : Z 0 → X.S → V} {par : Z 0 → P} {a : Z 0 → I → ℂ} {i : I}
    (hr : N.NeckRead U w par a i) (ha : IsScSmooth (E := Z) (F := ScBanach.const ℂ) U fun p => a p i) (haD : ∀ p ∈ U, ‖a p i‖ < 1 / 4) :
    ∃ C : Z 0 → (W.sp V 3 (Nat.le_succ 2)) 0, IsScSmooth (E := Z) (F := W.sp V 3 (Nat.le_succ 2)) U C ∧
      (∀ p ∈ U, ∀ y, y ∉ N.disc (i, true) → y ∉ N.disc (i, false) → W.ev V (Nat.le_succ 2) 0 y (C p) = 0) ∧
      (∀ p ∈ U, a p i = 0 → C p = 0) ∧
      (∀ p ∈ U, ∀ b, ∀ s t : ℝ, 0 ≤ s → s ≤ 2 → W.ev V (Nat.le_succ 2) 0 (X.polar (N.φ (i, b)) (s, t)) (C p) = 0) ∧
      (∀ p ∈ U, a p i ≠ 0 → ∀ b, ∀ s t : ℝ, 0 ≤ s → s ≤ glLength (a p i) / 2 + 3 →
        w p (X.polar (N.φ (i, b)) (s, t)) + W.ev V (Nat.le_succ 2) 0 (X.polar (N.φ (i, b)) (s, t)) (C p) =
          β (s - glLength (a p i) / 2) • w p (X.polar (N.φ (i, b)) (s, t)) +
            β (-(s - glLength (a p i) / 2)) • w p (X.polar (N.φ (i, !b)) (glLength (a p i) - s, glTwist (a p i) - t))) ∧
      ∀ b, IsEndRead U (N.φ (i, b)) (fun p y => w p y + W.ev V (Nat.le_succ 2) 0 y (C p)) par := by
  obtain ⟨ι, _, crd, qx, qy, h, hqx, hqy, px, py, hh, hx, hy, hq⟩ := hr
  set MP := Orbit.modP 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i) with hMP
  set MN := Orbit.modN 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i) with hMN
  have hk3 : ∀ m, 2 ≤ 3 + m := fun m => by omega
  obtain ⟨AP⟩ := exists_endOps (N.disk (i, true)) (N.mem _) (isCut_neckCut (N.mem _)) isSide_pos (M := MP) hk3 crd (Nat.le_succ 2) (fun _ => rfl) fun _ => rfl
  obtain ⟨AN⟩ := exists_endOps (N.disk (i, false)) (N.mem _) (isCut_neckCut (N.mem _)) isSide_neg (M := MN) hk3 crd (Nat.le_succ 2) (fun _ => rfl)
    fun m => (N.weight i m).symm
  let G := pairSc 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i) ι
  let H : Z 0 → G 0 := fun p => wideCut 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i) hβ ι (a p i) 0 (h p)
  have hH : IsScSmooth (E := Z) (F := G) U H := isScSmooth_wideCut_comp hβ hU ha hh haD
  have H0 : ∀ p, a p i = 0 → H p = h p := fun p h0 => by
    change wideCut 3 (N.wt i) (N.wt_nonneg i) (N.wt_mono i) hβ ι (a p i) 0 (h p) = h p
    rw [h0]; exact wideCut_zero hβ 0 _
  let T : ScOperator G (W.sp V 3 (Nat.le_succ 2)) := AP.η.comp (fstSc _ _) + AN.η.comp (sndSc _ _)
  have hT : ∀ g : G 0, T 0 g = AP.η 0 g.1 + AN.η 0 g.2 := fun _ => rfl
  let C : Z 0 → (W.sp V 3 (Nat.le_succ 2)) 0 := fun p => T 0 (H p) - T 0 (h p)
  have hC : ∀ p, C p = T 0 (H p - h p) := fun p => (map_sub (T 0) _ _).symm
  have hd : Disjoint (N.disc (i, true)) (N.disc (i, false)) := N.disj _ _ (by simp)
  have offP : ∀ v y, y ∉ N.disc (i, true) → W.ev V (Nat.le_succ 2) 0 y (AP.η 0 v) = 0 := fun v y hy => AP.η_zero 0 v y fun hs => Or.inl (by
    by_contra hcon
    exact hy ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, (N.φ (i, true)).left_inv hs⟩)
  have offN : ∀ v y, y ∉ N.disc (i, false) → W.ev V (Nat.le_succ 2) 0 y (AN.η 0 v) = 0 := fun v y hy => AN.η_zero 0 v y fun hs => Or.inl (by
    by_contra hcon
    exact hy ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, (N.φ (i, false)).left_inv hs⟩)
  have ball : ∀ b (s t : ℝ), 0 ≤ s → X.polar (N.φ (i, b)) (s, t) ∈ N.disc (i, b) := fun b s t hs => ⟨expPolar (s, t), mem_closedBall_zero_iff.2 (by
    rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]), rfl⟩
  -- the values on the two half-cylinders
  let fP : G 0 → Ici (0 : ℝ) × S1 → ι → ℝ := fun g z j => fnC (Ici 0) MP (m := 0) (Nat.le_succ 2) (g.1 j) z
  let fN : G 0 → Iic (0 : ℝ) × S1 → ι → ℝ := fun g z j => fnC (Iic 0) MN (m := 0) (Nat.le_succ 2) (g.2 j) z
  have fP_sub : ∀ g g' z, fP (g - g') z = fP g z - fP g' z := fun g g' z => funext fun j => map_sub (fnL (M := MP) hk3 halfPos z) _ _
  have fN_sub : ∀ g g' z, fN (g - g') z = fN g z - fN g' z := fun g g' z => funext fun j => map_sub (fnL (M := MN) hk3 halfNeg z) _ _
  -- for `s ≤ 2` nothing changes
  have nearP : ∀ p ∈ U, ∀ z : Ici (0 : ℝ) × S1, z.1.1 ≤ 2 → fP (H p) z = fP (h p) z := fun p hp z hz => funext fun j => by
    by_cases h0 : a p i = 0
    · rw [H0 p h0]
    · exact fnC_wideCut_fst_near hβ h0 (haD p hp) (Nat.le_succ 2) (h p) j z hz
  have nearN : ∀ p ∈ U, ∀ z : Iic (0 : ℝ) × S1, -z.1.1 ≤ 2 → fN (H p) z = fN (h p) z := fun p hp z hz => funext fun j => by
    by_cases h0 : a p i = 0
    · rw [H0 p h0]
    · exact fnC_wideCut_snd_near hβ h0 (haD p hp) (Nat.le_succ 2) (h p) j z hz
  -- the values of `C`
  have evP : ∀ p ∈ U, ∀ (s : Ici (0 : ℝ)) (t : ℝ), W.ev V (Nat.le_succ 2) 0 (X.polar (N.φ (i, true)) (s, t)) (C p) =
      crd.symm (fP (H p) (s, (t : S1)) - fP (h p) (s, (t : S1))) := fun p hp s t => by
    rw [hC, hT, map_add, offN _ _ (Set.disjoint_left.1 hd (ball true s t s.2)), add_zero, crd.eq_symm_apply, ← fP_sub]
    funext j
    refine (AP.η_apply 0 _ (s, t) s.2 j).trans ?_
    have e1 : fnC (Ici 0) MP (hk3 0) ((H p - h p).1 j) (⟨1 * s, by rw [one_mul]; exact s.2⟩, ((1 * t : ℝ) : S1)) = fP (H p - h p) (s, (t : S1)) j := by
      simp only [one_mul]; rfl
    refine (congrArg (_ * ·) e1).trans ?_
    rw [neckCut_expPolar]
    by_cases hs : (s : ℝ) ≤ 2
    · rw [fP_sub, nearP p hp _ hs, sub_self, Pi.zero_apply, mul_zero]
    · rw [Real.smoothTransition.one_of_one_le (by linarith [not_le.1 hs]), one_mul]
  have evN : ∀ p ∈ U, ∀ (s : Iic (0 : ℝ)) (t : ℝ), W.ev V (Nat.le_succ 2) 0 (X.polar (N.φ (i, false)) (-s, -t)) (C p) =
      crd.symm (fN (H p) (s, (t : S1)) - fN (h p) (s, (t : S1))) := fun p hp s t => by
    have hs0 : 0 ≤ -(s : ℝ) := neg_nonneg.2 s.2
    rw [hC, hT, map_add, offP _ _ (Set.disjoint_right.1 hd (ball false (-s) (-t) hs0)), zero_add, crd.eq_symm_apply, ← fN_sub]
    funext j
    refine (AN.η_apply 0 _ (-s, -t) hs0 j).trans ?_
    have e1 : fnC (Iic 0) MN (hk3 0) ((H p - h p).2 j) (⟨-1 * -s, by rw [neg_one_mul, neg_neg]; exact s.2⟩, ((-1 * -t : ℝ) : S1)) = fN (H p - h p) (s, (t : S1)) j := by
      simp only [neg_one_mul, neg_neg]; rfl
    refine (congrArg (_ * ·) e1).trans ?_
    rw [neckCut_expPolar]
    by_cases hs : -(s : ℝ) ≤ 2
    · rw [fN_sub, nearN p hp _ hs, sub_self, Pi.zero_apply, mul_zero]
    · rw [Real.smoothTransition.one_of_one_le (by simp only; linarith [not_le.1 hs]), one_mul]
  refine ⟨C, ?_, fun p _ y h1 h2 => ?_, fun p _ h0 => ?_, fun p hp b s t h0 h2 => ?_, fun p hp h0 b s t hs hs' => ?_, fun b => ?_⟩
  · have h1 := IsScSmooth.comp hU (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hH (mapsTo_univ _ _)
    have h2 := IsScSmooth.comp hU (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hh (mapsTo_univ _ _)
    have h3 := h1.add hU (IsScSmooth.comp hU (isScDomain_univ _) ((smulSc (-1) (ScOperator.id (W.sp V 3 (Nat.le_succ 2)))).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _))
    refine h3.congr hU fun p _ => ?_
    change T 0 (H p) + (-1 : ℝ) • T 0 (h p) = C p
    rw [neg_one_smul, ← sub_eq_add_neg]
  · rw [hC, hT, map_add, offP _ _ h1, offN _ _ h2, add_zero]
  · simp only [C, H0 p h0, sub_self]
  · cases b
    · have h1 := evN p hp ⟨-s, neg_nonpos.2 h0⟩ (-t)
      rw [nearN p hp _ (by change - -s ≤ 2; rwa [neg_neg]), sub_self, map_zero] at h1
      simpa only [neg_neg] using h1
    · have h1 := evP p hp ⟨s, h0⟩ t
      rw [nearP p hp _ h2, sub_self, map_zero] at h1
      exact h1
  · have h5 := five_lt_glLength h0 (haD p hp)
    have hb := hβ.symm (s - glLength (a p i) / 2)
    set R := glLength (a p i) with hR
    set θ := glTwist (a p i) with hθ
    have hsR : s ≤ R := by linarith
    have fin : ∀ (q A B : V) (b b' : ℝ), b' + b = 1 → q + A + (b • A + b' • B - A) = b • (q + A) + b' • (q + B) := fun q A B b b' h => by
      have e1 : q = b • q + b' • q := by rw [← add_smul, add_comm b, h, one_smul]
      calc q + A + (b • A + b' • B - A) = q + (b • A + b' • B) := by abel
        _ = (b • q + b' • q) + (b • A + b' • B) := by rw [← e1]
        _ = _ := by rw [smul_add, smul_add]; abel
    cases b
    · have e1 := hy p hp ⟨-s, neg_nonpos.2 hs⟩ (-t)
      have e2 := evN p hp ⟨-s, neg_nonpos.2 hs⟩ (-t)
      have hRs : 0 ≤ -s + R := by linarith
      have e3 := hx p hp ⟨-s + R, hRs⟩ (-t + θ)
      have e4 : fN (H p) (⟨-s, neg_nonpos.2 hs⟩, ((-t : ℝ) : S1)) = β (s - R / 2) • fN (h p) (⟨-s, neg_nonpos.2 hs⟩, ((-t : ℝ) : S1)) +
          β (-(s - R / 2)) • fP (h p) (⟨-s + R, hRs⟩, ((-t + θ : ℝ) : S1)) := funext fun j => by
        have h1 := fnC_wideCut_snd hβ h0 (haD p hp) (Nat.le_succ 2) (h p) j (⟨-s, neg_nonpos.2 hs⟩, ((-t : ℝ) : S1)) (by change - -s ≤ _; rwa [neg_neg]) hRs
        refine h1.trans ?_
        simp only [neg_neg, ← hR, ← hθ]
        rw [AddCircle.coe_add]; rfl
      have e5 := hq p hp h0 (-t + θ)
      rw [← hθ, show θ - (-t + θ) = t by ring] at e5
      simp only [neg_neg] at e1 e2
      rw [show (X.polar (N.φ (i, !false)) (R - s, θ - t)) = X.polar (N.φ (i, true)) (-s + R, -t + θ) from by rw [neg_add_eq_sub, neg_add_eq_sub]; rfl]
      rw [e1, e2, e4, e3, e5, map_sub, map_add, map_smul, map_smul]
      exact fin _ _ _ _ _ hb
    · have e1 := hx p hp ⟨s, hs⟩ t
      have e2 := evP p hp ⟨s, hs⟩ t
      have hRs : s - R ≤ 0 := by linarith
      have e3 := hy p hp ⟨s - R, hRs⟩ (t - θ)
      have e4 : fP (H p) (⟨s, hs⟩, (t : S1)) = β (s - R / 2) • fP (h p) (⟨s, hs⟩, (t : S1)) +
          β (-(s - R / 2)) • fN (h p) (⟨s - R, hRs⟩, ((t - θ : ℝ) : S1)) := funext fun j => by
        have h1 := fnC_wideCut_fst hβ h0 (haD p hp) (Nat.le_succ 2) (h p) j (⟨s, hs⟩, (t : S1)) hs' hsR
        refine h1.trans ?_
        rw [AddCircle.coe_sub]; rfl
      have e5 := hq p hp h0 t
      simp only [neg_sub] at e3
      rw [show (X.polar (N.φ (i, !true)) (R - s, θ - t)) = X.polar (N.φ (i, false)) (R - s, θ - t) from rfl]
      rw [e1, e2, e4, e3, ← e5, map_sub, map_add, map_smul, map_smul]
      exact fin _ _ _ _ _ hb
  · have hc : ∀ q A B : V, q + A + (B - A) = q + B := fun q A B => by abel
    cases b
    · refine ⟨ι, inferInstance, crd, -1, Iio 0, Iic 0, isSide_neg, measurableSet_Iio, _, MN, fun m => le_rfl, fun z => qy (z.1, -z.2), fun p => (H p).2,
        hqy.comp (contDiff_fst.prodMk contDiff_snd.neg), fun p t => ?_, ?_, fun p hp s t => ?_⟩
      · have := py p (-(t + 1))
        rw [show -(t + 1) + 1 = -t by ring] at this
        exact this.symm
      · exact IsScSmooth.comp hU (isScDomain_univ _) ((sndSc _ _).isScSmooth (isScDomain_univ _)) hH (mapsTo_univ _ _)
      · simp only [neg_one_mul]
        rw [hy p hp s t, evN p hp s t, map_sub]
        exact hc _ _ _
    · refine ⟨ι, inferInstance, crd, 1, Ioi 0, Ici 0, isSide_pos, measurableSet_Ioi, _, MP, fun m => le_rfl, qx, fun p => (H p).1,
        hqx, px, ?_, fun p hp s t => ?_⟩
      · exact IsScSmooth.comp hU (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ _)) hH (mapsTo_univ _ _)
      · simp only [one_mul]
        rw [hx p hp s t, evP p hp s t, map_sub]
        exact hc _ _ _

theorem IsEndRead.congr {φ : OpenPartialHomeomorph X.S ℂ} {w w' : Z 0 → X.S → V} {par : Z 0 → P} (h : IsEndRead U φ w par)
    (hw : ∀ p ∈ U, ∀ z : ℝ × ℝ, 0 ≤ z.1 → w' p (X.polar φ z) = w p (X.polar φ z)) : IsEndRead U φ w' par := by
  obtain ⟨ι, h1, crd, ε, I, J, hs, hI, E, M, hk, q, g, h2, h3, h4, h5⟩ := h
  exact ⟨ι, h1, crd, ε, I, J, hs, hI, E, M, hk, q, g, h2, h3, h4, fun p hp s t => (hw p hp _ (hs.nonneg s.2)).trans (h5 p hp s t)⟩

lemma polar_mem_disc (φ : OpenPartialHomeomorph X.S ℂ) {z : ℝ × ℝ} (hz : 0 ≤ z.1) : X.polar φ z ∈ φ.symm '' closedBall 0 1 :=
  ⟨expPolar z, mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]), rfl⟩

/-- **The glued family**: a family `ŵ_p` of maps on the surface before gluing, which is `w_p` off the discs of the necks with `a_i(p) ≠ 0`, and is the glued map
`β(s - R/2) w_p(s, t) + β(-(s - R/2)) w_p(R - s, ϑ - t)` for `s ≤ R/2 + 3` on both sides of these necks. -/
theorem MapFamily.exists_glued [Fintype I] (𝓕 : W.MapFamily Z U V P) (N : W.Necks I) (hφ : ∀ q, 𝓕.φ (N.pt q) = N.φ q) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (hU : IsScDomain Z U) {a : Z 0 → I → ℂ} (ha : IsScSmooth (E := Z) (F := ScBanach.const (I → ℂ)) U a) (haD : MapsTo a U (polydisc I))
    (hr : ∀ i, N.NeckRead U 𝓕.w 𝓕.par a i) :
    ∃ 𝓖 : W.MapFamily Z U V P, (∀ p ∈ U, ∀ y ∉ N.active (a p), 𝓖.w p y = 𝓕.w p y) ∧
      ∀ p ∈ U, ∀ i, a p i ≠ 0 → ∀ b, ∀ s t : ℝ, 0 ≤ s → s ≤ glLength (a p i) / 2 + 3 → 𝓖.w p (X.polar (N.φ (i, b)) (s, t)) =
        β (s - glLength (a p i) / 2) • 𝓕.w p (X.polar (N.φ (i, b)) (s, t)) +
          β (-(s - glLength (a p i) / 2)) • 𝓕.w p (X.polar (N.φ (i, !b)) (glLength (a p i) - s, glTwist (a p i) - t)) := by
  classical
  have hai : ∀ i, IsScSmooth (E := Z) (F := ScBanach.const ℂ) U fun p => a p i := fun i =>
    isScSmooth_contDiffOn_comp hU ha isOpen_univ (contDiff_apply ℝ ℂ i).contDiffOn fun _ _ => mem_univ _
  choose C hC c1 c2 c3 c4 c5 using fun i => (hr i).exists_change N hβ hU (hai i) fun p hp => haD hp i
  -- on the discs of the neck `i` only the term `i` is present
  have one : ∀ p ∈ U, ∀ i b y, y ∈ N.disc (i, b) → ∑ j, W.ev V (Nat.le_succ 2) 0 y (C j p) = W.ev V (Nat.le_succ 2) 0 y (C i p) := fun p hp i b y hy =>
    Finset.sum_eq_single i (fun j _ hj => c1 j p hp y (fun h => Set.disjoint_left.1 (N.disj (i, b) (j, true) fun h => hj (congrArg Prod.fst h).symm) hy h)
      fun h => Set.disjoint_left.1 (N.disj (i, b) (j, false) fun h => hj (congrArg Prod.fst h).symm) hy h) fun h => absurd (Finset.mem_univ i) h
  refine ⟨{ 𝓕 with
    w := fun p y => 𝓕.w p y + ∑ i, W.ev V (Nat.le_succ 2) 0 y (C i p)
    core := fun p => 𝓕.core p + ∑ i, C i p
    core_smooth := 𝓕.core_smooth.add hU (IsScSmooth.finsetSum hU _ fun i _ => hC i)
    core_eq := fun p hp y hy h => by rw [map_add, map_sum, 𝓕.core_eq p hp y hy h]
    ends := fun x hx => ?_ }, fun p hp y hy => ?_, fun p hp i h0 b s t hs hs' => ?_⟩
  · by_cases h : ∃ q, N.pt q = x
    · obtain ⟨⟨i, b⟩, rfl⟩ := h
      have h1 := c5 i b
      rw [← hφ] at h1
      refine h1.congr fun p hp z hz => ?_
      rw [one p hp i b _ (by rw [hφ]; exact polar_mem_disc _ hz)]
    · refine (𝓕.ends x hx).congr fun p hp z hz => ?_
      have h1 : ∀ q, X.polar (𝓕.φ x) z ∉ N.disc q := fun q hq => by
        have h2 := 𝓕.disj x hx (N.pt q) (N.mem q) fun h' => h ⟨q, h'.symm⟩
        rw [hφ] at h2
        exact Set.disjoint_left.1 h2 (polar_mem_disc _ hz) hq
      rw [Finset.sum_eq_zero fun i _ => c1 i p hp _ (h1 _) (h1 _), add_zero]
  · change 𝓕.w p y + _ = _
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    by_cases h0 : a p i = 0
    · rw [c2 i p hp h0, map_zero]
    · exact c1 i p hp y (fun h => hy (mem_iUnion₂.2 ⟨i, h0, Or.inl h⟩)) fun h => hy (mem_iUnion₂.2 ⟨i, h0, Or.inr h⟩)
  · change 𝓕.w p _ + _ = _
    rw [one p hp i b _ (polar_mem_disc _ hs)]
    exact c4 i p hp h0 b s t hs hs'

/-- **The data `(O, a, ŵ_p)`** from a family of maps, necks and gluing parameters: if the values of the glued maps `w_p`, `p ∈ O`, lie in `A`, both on the necks with `a_i(p) ≠ 0`, for
`s < R/2 + 3`, and off these necks. -/
theorem MapFamily.exists_pullData [Fintype I] {C : Set (Z 0)} {r : ScRetraction Z C} (𝓕 : W.MapFamily Z r.U V P) (N : W.Necks I) (hφ : ∀ q, 𝓕.φ (N.pt q) = N.φ q)
    {β : ℝ → ℝ} (hβ : IsCutoff β) {a : Z 0 → I → ℂ} (ha : IsScSmooth (E := Z) (F := ScBanach.const (I → ℂ)) r.U a) (haD : MapsTo a r.U (polydisc I))
    (hr : ∀ i, N.NeckRead r.U 𝓕.w 𝓕.par a i) {A : Set V} (hA : ∀ p ∈ r.U, r p = p → ∀ y ∉ W.pts, y ∉ N.active (a p) → 𝓕.w p y ∈ A)
    (hA' : ∀ p ∈ r.U, r p = p → ∀ i, a p i ≠ 0 → ∀ b, ∀ s t : ℝ, 0 ≤ s → s < glLength (a p i) / 2 + 3 →
      β (s - glLength (a p i) / 2) • 𝓕.w p (X.polar (N.φ (i, b)) (s, t)) +
        β (-(s - glLength (a p i) / 2)) • 𝓕.w p (X.polar (N.φ (i, !b)) (glLength (a p i) - s, glTwist (a p i) - t)) ∈ A) :
    ∃ 𝒟 : PullData N r V P, 𝒟.a = a ∧ 𝒟.A = A ∧ (∀ p ∈ r.U, ∀ y ∉ N.active (a p), 𝒟.w p y = 𝓕.w p y) ∧
      ∀ p ∈ r.U, ∀ i, a p i ≠ 0 → ∀ b, ∀ s t : ℝ, 0 ≤ s → s ≤ glLength (a p i) / 2 + 3 → 𝒟.w p (X.polar (N.φ (i, b)) (s, t)) =
        β (s - glLength (a p i) / 2) • 𝓕.w p (X.polar (N.φ (i, b)) (s, t)) +
          β (-(s - glLength (a p i) / 2)) • 𝓕.w p (X.polar (N.φ (i, !b)) (glLength (a p i) - s, glTwist (a p i) - t)) := by
  obtain ⟨𝓖, h1, h2⟩ := 𝓕.exists_glued N hφ hβ r.isScDomain ha haD hr
  refine ⟨{ 𝓖 with
    a := a
    a_smooth := ha
    a_mem := haD
    matched := fun p hp hpr i h0 s t hs => ?_
    A := A
    w_mem := fun p hp hpr y hy hk => ?_ }, rfl, rfl, h1, h2⟩
  · have h5 := five_lt_glLength h0 (haD hp i)
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    change 𝓖.w p _ = 𝓖.w p _
    rw [h2 p hp i h0 true s t (by linarith) (by linarith), h2 p hp i h0 false _ _ (by linarith) (by linarith), sub_sub_cancel, sub_sub_cancel, add_comm]
    refine congrArg₂ (· + ·) (congrArg₂ (· • ·) (congrArg β (by ring)) rfl) (congrArg₂ (· • ·) (congrArg β (by ring)) rfl)
  · by_cases h : y ∈ N.active (a p)
    · obtain ⟨i, h0, h⟩ := mem_iUnion₂.1 h
      obtain ⟨b, hb⟩ : ∃ b, y ∈ N.disc (i, b) := h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      obtain ⟨z, hz, rfl⟩ := hb
      have hz0 : z ≠ 0 := by
        rintro rfl
        have h3 := (N.φ (i, b)).left_inv (N.disk (i, b)).hol.1
        rw [(N.disk (i, b)).hol.2.1] at h3
        exact hy (h3 ▸ N.mem _)
      obtain ⟨q, rfl, -⟩ := exists_expPolar_eq hz0
      have hq : 0 ≤ q.1 := by
        rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff] at hz
        nlinarith [Real.pi_pos]
      have h3 := hk i h0 b q hq rfl
      change 𝓖.w p (X.polar (N.φ (i, b)) (q.1, q.2)) ∈ A
      rw [h2 p hp i h0 b q.1 q.2 hq h3.le]
      exact hA' p hp hpr i h0 b q.1 q.2 hq h3
    · rw [h1 p hp y h]
      exact hA p hp hpr y hy h

end EndSystem

end SFT
