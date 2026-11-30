import GWMemoir.S2QIdxSec

/-!
# `f_u` on `S² × S²` at `u = (id, c)`, factor by factor

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 93 and Proposition 4.23
(p. 118), for `Q = S² × S²` with the product structure `j ⊕ j` and the product of the radial local
additions.  Everything in the product is block diagonal: the derivative of the local addition, the
transport `Γ`, and `∂̄` of a pair of maps.  So `f_u(η)` is the pair of the sections of the factors,
`f_{id}(l₁ η)` and `f_c(l₂ η)`, at the points where `y ↦ ex(u(y), η(y))` is differentiable and `Γ`
is invertible; on the discs of a ball both hold.

* `blk a b`: the block diagonal map `hE ∘ (a × b) ∘ hE⁻¹` of `E4`; `complexPart_blk`,
  `inverse_blk`, `isUnit_blk_fst`, `isUnit_blk_snd`;
* `dex_q4`, **`transport_q4`**: `dex` and `Γ` of `S² × S²` are block diagonal;
* **`dbar_q4_split`**: `∂̄` of a pair of maps is the pair of the `∂̄`s;
* **`qFu_q4_split`**: `f_u(η) = (f_{id}(l₁ η), f_c(l₂ η))` pointwise, under the two conditions;
* `q_disc_good`: on the discs of a small section both conditions hold (any `Q`);
* **`q4_isFormRep_split`**: on the ball, `f_u` at `u = (id, c)` represents the joined form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-! ## 1. Block diagonal maps -/

section Blk

/-- The block diagonal map `hE ∘ (a × b) ∘ hE⁻¹` of `E4`. -/
def blk (a b : E2 →L[ℝ] E2) : E4 →L[ℝ] E4 :=
  (hE : E2 × E2 →L[ℝ] E4).comp ((a.prodMap b).comp (hE.symm : E4 →L[ℝ] E2 × E2))

lemma blk_apply (a b : E2 →L[ℝ] E2) (v : E4) : blk a b v = hE (a (l1 v), b (l2 v)) := rfl

lemma blk_hE (a b : E2 →L[ℝ] E2) (p q : E2) : blk a b (hE (p, q)) = hE (a p, b q) := by
  rw [blk_apply, l1_hE, l2_hE]

lemma l1_blk (a b : E2 →L[ℝ] E2) (v : E4) : l1 (blk a b v) = a (l1 v) := by
  rw [blk_apply, l1_hE]

lemma l2_blk (a b : E2 →L[ℝ] E2) (v : E4) : l2 (blk a b v) = b (l2 v) := by
  rw [blk_apply, l2_hE]

lemma blk_comp (a b c d : E2 →L[ℝ] E2) :
    (blk a b).comp (blk c d) = blk (a.comp c) (b.comp d) := by
  ext1 v
  rw [ContinuousLinearMap.comp_apply, blk_apply (a.comp c), blk_apply, l1_blk, l2_blk]
  rfl

lemma blk_sub (a b c d : E2 →L[ℝ] E2) : blk a b - blk c d = blk (a - c) (b - d) := by
  ext1 v
  rw [_root_.sub_apply, blk_apply, blk_apply, blk_apply, ← map_sub, Prod.mk_sub_mk]
  rfl

lemma blk_smul (t : ℝ) (a b : E2 →L[ℝ] E2) : t • blk a b = blk (t • a) (t • b) := by
  ext1 v
  rw [_root_.smul_apply, blk_apply, blk_apply, ← map_smul, Prod.smul_mk]
  rfl

lemma blk_one : blk 1 1 = 1 := by
  ext1 v
  exact hE_l12 v

/-- `complexPart` of block diagonal maps is block diagonal. -/
lemma complexPart_blk (a b c d s t : E2 →L[ℝ] E2) :
    complexPart (blk a b) (blk c d) (blk s t) = blk (complexPart a c s) (complexPart b d t) := by
  rw [complexPart, complexPart, complexPart, blk_comp, blk_comp, blk_sub, blk_smul]

/-- The inverse of a block diagonal map with invertible blocks. -/
lemma inverse_blk {a b : E2 →L[ℝ] E2} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (blk a b) = blk (Ring.inverse a) (Ring.inverse b) := by
  have h1 : blk a b * blk (Ring.inverse a) (Ring.inverse b) = 1 := by
    change (blk a b).comp _ = 1
    rw [blk_comp]
    change blk (a * Ring.inverse a) (b * Ring.inverse b) = 1
    rw [Ring.mul_inverse_cancel a ha, Ring.mul_inverse_cancel b hb, blk_one]
  have h2 : blk (Ring.inverse a) (Ring.inverse b) * blk a b = 1 := by
    change (blk _ _).comp (blk a b) = 1
    rw [blk_comp]
    change blk (Ring.inverse a * a) (Ring.inverse b * b) = 1
    rw [Ring.inverse_mul_cancel a ha, Ring.inverse_mul_cancel b hb, blk_one]
  exact Ring.inverse_unit ⟨blk a b, _, h1, h2⟩

lemma isUnit_blk_fst {a b : E2 →L[ℝ] E2} (h : IsUnit (blk a b)) : IsUnit a := by
  obtain ⟨U, hU⟩ := h
  set S : E4 →L[ℝ] E4 := ((U⁻¹ : (E4 →L[ℝ] E4)ˣ) : E4 →L[ℝ] E4)
  have e1 : ∀ v, blk a b (S v) = v := fun v => by
    rw [← hU]; exact congrArg (fun T : E4 →L[ℝ] E4 => T v) U.mul_inv
  have e2 : ∀ v, S (blk a b v) = v := fun v => by
    rw [← hU]; exact congrArg (fun T : E4 →L[ℝ] E4 => T v) U.inv_mul
  set R : E2 →L[ℝ] E2 := l1.comp (S.comp i1)
  refine ⟨⟨a, R, ContinuousLinearMap.ext fun w => ?_, ContinuousLinearMap.ext fun w => ?_⟩, rfl⟩
  · have h := congrArg l1 (e1 (i1 w))
    rw [l1_blk] at h
    exact h.trans (l1_hE (w, 0))
  · change l1 (S (i1 (a w))) = w
    have hi : i1 (a w) = blk a b (hE (w, 0)) := by
      rw [blk_hE, map_zero]; rfl
    rw [hi, e2]
    exact l1_hE (w, 0)

lemma isUnit_blk_snd {a b : E2 →L[ℝ] E2} (h : IsUnit (blk a b)) : IsUnit b := by
  obtain ⟨U, hU⟩ := h
  set S : E4 →L[ℝ] E4 := ((U⁻¹ : (E4 →L[ℝ] E4)ˣ) : E4 →L[ℝ] E4)
  have e1 : ∀ v, blk a b (S v) = v := fun v => by
    rw [← hU]; exact congrArg (fun T : E4 →L[ℝ] E4 => T v) U.mul_inv
  have e2 : ∀ v, S (blk a b v) = v := fun v => by
    rw [← hU]; exact congrArg (fun T : E4 →L[ℝ] E4 => T v) U.inv_mul
  set R : E2 →L[ℝ] E2 := l2.comp (S.comp i2)
  refine ⟨⟨b, R, ContinuousLinearMap.ext fun w => ?_, ContinuousLinearMap.ext fun w => ?_⟩, rfl⟩
  · have h := congrArg l2 (e1 (i2 w))
    rw [l2_blk] at h
    exact h.trans (l2_hE (0, w))
  · change l2 (S (i2 (b w))) = w
    have hi : i2 (b w) = blk a b (hE (0, w)) := by
      rw [blk_hE, map_zero]; rfl
    rw [hi, e2]
    exact l2_hE (0, w)

end Blk

/-! ## 2. The local addition and the transport -/

section Transport

lemma contMDiff_fibre (q : S2) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
    (fun w : E2 => (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E2) S2)) := fun w => by
  rw [ModelWithCorners.tangent, Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  simp only [TangentBundle.trivializationAt_apply]
  exact (ContinuousLinearMap.contMDiff _).contMDiffAt

lemma mdifferentiableAt_ncM_fibre (q : S2) (w : E2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => ncM_ex ⟨q, v⟩) w :=
  ((contMDiff_ncM_ex.comp (contMDiff_fibre q)) w).mdifferentiableAt (by simp)

/-- **The derivative of the local addition of `S² × S²` is block diagonal.** -/
theorem dex_q4 (p : Q4) (v : E4) :
    q4LocalAddition.dex p v =
      blk (ncM_localAddition.dex (p1 p) (l1 v)) (ncM_localAddition.dex (p2 p) (l2 v)) := by
  have hg : ∀ (r : S2) (l : E4 →L[ℝ] E2),
      MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E2) (fun w : E4 => ncM_ex ⟨r, l w⟩) v ∧
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) (fun w : E4 => ncM_ex ⟨r, l w⟩) v =
        (ncM_localAddition.dex r (l v)).comp l := by
    intro r l
    have h0 := mdifferentiableAt_ncM_fibre r (l v)
    refine ⟨h0.comp (I' := 𝓘(ℝ, E2)) v l.mdifferentiableAt, ?_⟩
    change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) ((fun w : E2 => ncM_ex ⟨r, w⟩) ∘ l) v = _
    rw [mfderiv_comp v h0 l.mdifferentiableAt, l.mfderiv_eq]
    rfl
  have hpair : MDifferentiableAt 𝓘(ℝ, E4) IP
      (fun w : E4 => (ncM_ex ⟨p1 p, l1 w⟩, ncM_ex ⟨p2 p, l2 w⟩)) v :=
    (hg _ l1).1.prodMk (hg _ l2).1
  change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4)
    (toQ4 ∘ fun w : E4 => (ncM_ex ⟨p1 p, l1 w⟩, ncM_ex ⟨p2 p, l2 w⟩)) v = _
  rw [mfderiv_comp v ((contMDiff_toQ4 _).mdifferentiableAt (by simp)) hpair, mfderiv_toQ4,
    mfderiv_prodMk (hg _ l1).1 (hg _ l2).1, (hg _ l1).2, (hg _ l2).2]
  rfl

lemma q4J_blk (x : Q4) : q4J.J x = blk (jStd.J (p1 x)) (jStd.J (p2 x)) := rfl

/-- **The transport of `S² × S²` is block diagonal** (Memoir p. 93). -/
theorem transport_q4 (p : Q4) (v : E4) :
    q4LocalAddition.transport q4J p v =
      blk (ncM_localAddition.transport jStd (p1 p) (l1 v))
        (ncM_localAddition.transport jStd (p2 p) (l2 v)) := by
  unfold LocalAddition.transport
  rw [dex_q4, q4J_blk, q4J_blk, complexPart_blk]
  rfl

end Transport

/-! ## 3. `∂̄` of a pair of maps -/

section Dbar

/-- **`∂̄` of a pair of maps is the pair of the `∂̄`s.** -/
theorem dbar_q4_split (g₁ g₂ : sphere3.S → S2) (y : sphere3.S)
    (h₁ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₁ y)
    (h₂ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₂ y) :
    sphere3.dbar q4J (fun x => toQ4 (g₁ x, g₂ x)) y =
      (hE : E2 × E2 →L[ℝ] E4).comp ((sphere3.dbar jStd g₁ y).prod (sphere3.dbar jStd g₂ y)) := by
  have hT : sphere3.Tu (fun x => toQ4 (g₁ x, g₂ x)) y =
      (hE : E2 × E2 →L[ℝ] E4).comp ((sphere3.Tu g₁ y).prod (sphere3.Tu g₂ y)) := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) (toQ4 ∘ fun x => (g₁ x, g₂ x)) y = _
    rw [mfderiv_comp y ((contMDiff_toQ4 _).mdifferentiableAt (by simp)) (h₁.prodMk h₂),
      mfderiv_toQ4, mfderiv_prodMk h₁ h₂]
    rfl
  unfold NodalSurface.dbar
  rw [hT]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe]
  rw [q4J_blk, blk_hE, ← map_add, ← map_smul, Prod.mk_add_mk, Prod.smul_mk]
  rfl

end Dbar

/-! ## 4. The section, factor by factor -/

section Fu

variable {c : S2}

/-- **`f_u(η) = (f_{id}(l₁ η), f_c(l₂ η))`** at a point `y` where `x ↦ ex(u(x), η(x))` is
differentiable and `Γ(u(y), η(y))` is invertible. -/
theorem qFu_q4_split (η : Section E4 sphere3) (y : sphere3.S)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E4)
      (fun x => q4LocalAddition.ex ⟨u4 c x, η x⟩) y)
    (hU : IsUnit (q4LocalAddition.transport q4J (u4 c y) (η y))) :
    qFu q4J q4LocalAddition (u4 c) η y =
      fsecJ (s2Fu jStd ncMU (sec1 η)) (s2Fu jStd (fun _ => c) (sec2 η)) y := by
  set g₁ : sphere3.S → S2 := fun x => ncM_localAddition.ex ⟨ncMU x, sec1 η x⟩
  set g₂ : sphere3.S → S2 := fun x => ncM_localAddition.ex ⟨c, sec2 η x⟩
  have h₁ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₁ y :=
    ((contMDiff_p1 _).mdifferentiableAt (by simp)).comp (I' := 𝓘(ℝ, E4)) y hd
  have h₂ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₂ y :=
    ((contMDiff_p2 _).mdifferentiableAt (by simp)).comp (I' := 𝓘(ℝ, E4)) y hd
  rw [transport_q4] at hU
  have e : (fun x => q4LocalAddition.ex ⟨u4 c x, η x⟩) = fun x => toQ4 (g₁ x, g₂ x) := rfl
  unfold qFu
  rw [e, transport_q4, inverse_blk (isUnit_blk_fst hU) (isUnit_blk_snd hU),
    dbar_q4_split g₁ g₂ y h₁ h₂]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, blk_hE]
  rfl

end Fu

/-! ## 5. The two conditions on the discs -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) sphere3 u}
  (hA : DiscsInCharts A)

/-- On the disc of a section small in the chart, `y ↦ ex(u(y), η(y))` is differentiable and the
transport is invertible, where the coordinates of `η` are differentiable. -/
theorem q_disc_good (η : Section E sphere3) (i : Fin A.nd) {x : ℝ × ℝ} (hx : x ∈ discD)
    (hsm : ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)‖ ≤ qBlkEps J L hu hA)
    (hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => L.ex ⟨u y, η y⟩)
        (sphere3.discPt (A.center i) (A.ε i) x) ∧
      IsUnit (L.transport J (u (sphere3.discPt (A.center i) (A.ε i) x))
        (η (sphere3.discPt (A.center i) (A.ε i) x))) := by
  have hpK : x ∈ KP := discD_sub_KP hx
  have hg := qBlkEps_spec J L hu hA i x hpK _ hsm
  have hU := qGoodU_fst hg
  have hY := qGoodU_Y hg
  refine ⟨?_, ?_⟩
  · have hdU := differentiableAt_qU hu hU
    have hd' := (qC_hasFDerivAt A i η (A.ε_pos i).ne' hd).1
    exact (q_mfderiv_of_chart2 (A.center i) (u (A.center i))
      (f := fun y => L.ex ⟨u y, η y⟩) (fderiv_qW L η hY.1 hdU hd').1 (qE_mem_target L _ hY.1)
      (qW_eventually L hu.continuous η hU hY.1 hdU.continuousAt hd'.continuousAt)).1
  · have h1 := isUnit_transport_of_qGam J L (u (A.center i)) hY.1 hY.2
    have h2 := q_isUnit_transport_base L J (u (A.center i)) (qU_symm hU) _ h1
    rw [qC_tcc η hU] at h2
    exact h2

end Disc

/-! ## 6. The representative on the ball -/

section Rep

variable (c : S2) {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (G : GlueData (q4Atlas c A)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **On the ball, `f_u` at `u = (id, c)` represents the joined form**
`(f_{id}(l₁ η), f_c(l₂ η))`. -/
theorem q4_isFormRep_split {η : Section E4 sphere3} (hc : IsContSection (u4 c) η)
    {x : (sec4Sc c hA δ h0 hmono) 0}
    (hx : x ∈ ball 0 (qRad (contMDiff_u4 c) (discsInCharts_q4 c hA) q4J q4LocalAddition))
    (hr : IsRep η x.1) :
    IsFormRep (fsecJ (s2Fu jStd ncMU (sec1 η)) (s2Fu jStd (fun _ => c) (sec2 η)))
      (qF q4J q4LocalAddition (contMDiff_u4 c) (discsInCharts_q4 c hA) G δ h0 hmono x).1 := by
  have hu := contMDiff_u4 c
  have hA4 := discsInCharts_q4 c hA
  have h1 := qF_rep_ball q4J q4LocalAddition hu hA4 G δ h0 hmono hc hx hr
  have hx' := hx
  rw [mem_ball, dist_zero_right] at hx'
  have hsm := q_small_of_norm_lt hu hA4 q4J q4LocalAddition hc hr hx'
  have hε := qBlkEps_pos q4J q4LocalAddition hu hA4
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [h1.1 i d k, ae_disc_or_ext] with p hp1 hp2
  rw [hp1]
  rcases hp2 with ⟨-, hpD | hpE⟩
  · have D := fun l => (exists_discC1U sphere3_chartsOnto hu hA4 δ h0 hmono hc hr i l).some
    obtain ⟨hmd, hun⟩ := q_disc_good q4J q4LocalAddition hu hA4 η i hpD
      ((hsm i p (discD_sub_KP hpD)).trans (by linarith)) fun l => ((D l).cU_deriv hpD).1
    simp only [formDiscRep, formAt]
    rw [qFu_q4_split η _ hmd hun]
  · have hcl := not_mem_closedDisc_of_extD hpE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul]

end Rep

end S2Q

end GWMemoir
