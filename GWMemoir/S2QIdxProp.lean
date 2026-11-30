import GWMemoir.S2QIdxFu
import GWMemoir.S2DegEtaProps
import GWMemoir.S2JPullIdx
import GWMemoir.GlueFilledFibre

/-!
# Propositions 4.23 and 4.8 on `S² × S²` at `u = (id, c₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Proposition 4.8 (p. 104), for `Q = S² × S²` with `j ⊕ j`, the product of the radial local
additions and the centre `u = (id, c₀)`, whose image lies in no chart of `S² × S²`.

On a ball the section `f_u` is the direct sum of the sections at `id` and at the constant map `c`,
conjugated by the sc-isomorphisms of the section spaces and of the fibres
(`GWMemoir.S2Q.q4SecIso`, `GWMemoir.S2Q.q4FibIso`).  So the linearization at a smooth point of the
ball is the conjugate of the direct sum of the linearizations of the factors, which have index
`6` (`u = id`) and `2` (`u = c₀`).

* `q4Rad`: a radius on which the conjugation holds;
* **`q4F_split`**: `f_u = Ψ⁻¹ ∘ (f_{id} × f_c) ∘ Φ` on the ball;
* **`derivOpAt_q4F`**: the linearizations are conjugate;
* **`derivOpAt_q4F_index`**: index `8` at every smooth point of the ball, at `c = c₀`;
* **`prop_4_23_q4F`**, **`prop_4_8_q4F`**: Propositions 4.23 and 4.8 on the ball;
* **`prop_4_8_q4_memoir`**: the statements in memoir form, with an atlas and glue data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

section Ball

variable (c : S2) {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (G : GlueData (q4Atlas c A)) (G₁ : GlueData A) (G₂ : GlueData (cstAtlas c A))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `f_u` at `u = (id, c)`. -/
abbrev q4F : (sec4Sc c hA δ h0 hmono) 0 → (fib4Sc c hA δ h0 hmono) 0 :=
  qF q4J q4LocalAddition (contMDiff_u4 c) (discsInCharts_q4 c hA) G δ h0 hmono

/-- `f_u` at `u = id`. -/
abbrev idF : (secIdSc hA δ h0 hmono) 0 → (fibIdSc hA δ h0 hmono) 0 :=
  S2DegLin.s2F jStd contMDiff_ncMU hA G₁ δ h0 hmono

/-- `f_u` at the constant map `c`. -/
abbrev cF : (secCSc c A δ h0 hmono) 0 → (fibCSc c A δ h0 hmono) 0 :=
  S2DegLin.s2F jStd (u := fun _ => c) contMDiff_const (discsInCharts_cst c) G₂ δ h0 hmono

/-- The radius of `GWMemoir.S2DegLin.isScSmooth_s2F_eta` at `id`. -/
abbrev radId : ℝ := S2DegLin.s2EtaRad jStd contMDiff_ncMU hA

variable (A) in
/-- The radius of `GWMemoir.S2DegLin.isScSmooth_s2F_eta` at the constant map `c`. -/
abbrev radC : ℝ :=
  S2DegLin.s2EtaRad jStd (u := fun _ => c) contMDiff_const (discsInCharts_cst c (A := A))

/-- The radius of `GWMemoir.S2Q.qF_rep_ball` at `u = (id, c)`. -/
abbrev rad4 : ℝ := qRad (contMDiff_u4 c) (discsInCharts_q4 c hA) q4J q4LocalAddition

lemma exists_q4Rad : ∃ r > 0, ∀ x : (sec4Sc c hA δ h0 hmono) 0, ‖x‖ < r →
    ‖x‖ < rad4 c hA ∧ ‖(q4SecIso c hA δ h0 hmono 0 x).1‖ < radId hA ∧
      ‖(q4SecIso c hA δ h0 hmono 0 x).2‖ < radC c A := by
  set Φ := (q4SecIso c hA δ h0 hmono 0).toContinuousLinearMap
  have hS : IsOpen {x : (sec4Sc c hA δ h0 hmono) 0 |
      ‖x‖ < rad4 c hA ∧ ‖(Φ x).1‖ < radId hA ∧ ‖(Φ x).2‖ < radC c A} :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp Φ.continuous)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp Φ.continuous)) continuous_const))
  have hz : (0 : (sec4Sc c hA δ h0 hmono) 0) ∈ {x : (sec4Sc c hA δ h0 hmono) 0 |
      ‖x‖ < rad4 c hA ∧ ‖(Φ x).1‖ < radId hA ∧ ‖(Φ x).2‖ < radC c A} := by
    simp only [mem_ofPred_eq, map_zero, Prod.fst_zero, Prod.snd_zero, norm_zero]
    exact ⟨qRad_pos _ _ _ _, S2DegLin.s2EtaRad_pos _ _ _, S2DegLin.s2EtaRad_pos _ _ _⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hS 0 hz
  exact ⟨r, hr, fun x hx => hb (mem_ball_zero_iff.2 hx)⟩

/-- **A radius of the conjugation.** -/
def q4Rad : ℝ := (exists_q4Rad c hA δ h0 hmono).choose

lemma q4Rad_pos : 0 < q4Rad c hA δ h0 hmono := (exists_q4Rad c hA δ h0 hmono).choose_spec.1

lemma q4Rad_spec {x : (sec4Sc c hA δ h0 hmono) 0} (hx : x ∈ ball 0 (q4Rad c hA δ h0 hmono)) :
    ‖x‖ < rad4 c hA ∧ ‖(q4SecIso c hA δ h0 hmono 0 x).1‖ < radId hA ∧
      ‖(q4SecIso c hA δ h0 hmono 0 x).2‖ < radC c A :=
  (exists_q4Rad c hA δ h0 hmono).choose_spec.2 x (mem_ball_zero_iff.1 hx)

/-- **On the ball, `f_u = Ψ⁻¹ ∘ (f_{id} × f_c) ∘ Φ`**, in the form
`Ψ (f_u x) = (f_{id} (Φ x)₁, f_c (Φ x)₂)`. -/
theorem q4F_split {x : (sec4Sc c hA δ h0 hmono) 0} (hx : x ∈ ball 0 (q4Rad c hA δ h0 hmono)) :
    q4FibIso c hA δ h0 hmono 0 (q4F c hA G δ h0 hmono x) =
      (idF hA G₁ δ h0 hmono (q4SecIso c hA δ h0 hmono 0 x).1,
        cF c G₂ δ h0 hmono (q4SecIso c hA δ h0 hmono 0 x).2) := by
  obtain ⟨h4, h1, h2⟩ := q4Rad_spec c hA δ h0 hmono hx
  obtain ⟨η, hc, hr⟩ := sec4_exists_rep c hA δ h0 hmono x
  have hf := q4FibIso_isFormRep c hA δ h0 hmono
    (q4_isFormRep_split c hA G δ h0 hmono hc (mem_ball_zero_iff.2 h4) hr)
  rw [fsec1_fsecJ, fsec2_fsecJ] at hf
  have hs := q4SecIso_isRep c hA δ h0 hmono hr
  have k1 := S2DegLin.s2F_rep_ball jStd contMDiff_ncMU hA G₁ δ h0 hmono (isCont_sec1 hc)
    (mem_ball_zero_iff.2 (h1.trans_le (S2DegLin.s2EtaRad_le _ _ _))) hs.1
  have k2 := S2DegLin.s2F_rep_ball jStd (u := fun _ => c) contMDiff_const (discsInCharts_cst c)
    G₂ δ h0 hmono (isCont_sec2 hc)
    (mem_ball_zero_iff.2 (h2.trans_le (S2DegLin.s2EtaRad_le _ _ _))) hs.2
  exact Prod.ext (Subtype.ext (hf.1.unique k1)) (Subtype.ext (hf.2.unique k2))

theorem q4F_eq {x : (sec4Sc c hA δ h0 hmono) 0} (hx : x ∈ ball 0 (q4Rad c hA δ h0 hmono)) :
    q4F c hA G δ h0 hmono x = (q4FibIso c hA δ h0 hmono 0).symm
      (idF hA G₁ δ h0 hmono (q4SecIso c hA δ h0 hmono 0 x).1,
        cF c G₂ δ h0 hmono (q4SecIso c hA δ h0 hmono 0 x).2) := by
  rw [← q4F_split c hA G G₁ G₂ δ h0 hmono hx, ContinuousLinearEquiv.symm_apply_apply]

/-- **`f_u` is sc-smooth on the ball.** -/
theorem isScSmooth_q4F :
    IsScSmooth (ball 0 (q4Rad c hA δ h0 hmono)) (q4F c hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_qF q4J q4LocalAddition (contMDiff_u4 c) (discsInCharts_q4 c hA)
      G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_u4 c) (discsInCharts_q4 c hA)
      G δ h0 hmono) isOpen_ball

/-! ### Level-one points -/

variable {c hA δ h0 hmono}

lemma toBase_q4SecIso (m : ℕ) (x : (sec4Sc c hA δ h0 hmono) m) :
    (secIdSc hA δ h0 hmono).toBase m (q4SecIso c hA δ h0 hmono m x).1 =
        (q4SecIso c hA δ h0 hmono 0 ((sec4Sc c hA δ h0 hmono).toBase m x)).1 ∧
      (secCSc c A δ h0 hmono).toBase m (q4SecIso c hA δ h0 hmono m x).2 =
        (q4SecIso c hA δ h0 hmono 0 ((sec4Sc c hA δ h0 hmono).toBase m x)).2 := by
  have e := (q4SecIso c hA δ h0 hmono).toBase_comm m x
  rw [ScBanach.prod_toBase] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

lemma q4_split_lvlSet {x : (sec4Sc c hA δ h0 hmono) 1}
    (hx : x ∈ (sec4Sc c hA δ h0 hmono).lvlSet (ball 0 (q4Rad c hA δ h0 hmono)) 1) :
    (q4SecIso c hA δ h0 hmono 1 x).1 ∈ (secIdSc hA δ h0 hmono).lvlSet (ball 0 (radId hA)) 1 ∧
      (q4SecIso c hA δ h0 hmono 1 x).2 ∈ (secCSc c A δ h0 hmono).lvlSet (ball 0 (radC c A)) 1 := by
  obtain ⟨-, h1, h2⟩ := q4Rad_spec c hA δ h0 hmono hx
  obtain ⟨e1, e2⟩ := toBase_q4SecIso 1 x
  rw [ScBanach.mem_lvlSet, ScBanach.mem_lvlSet, e1, e2]
  exact ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩

lemma q4_split_smooth {x : (sec4Sc c hA δ h0 hmono) 1}
    (hs : x ∈ (sec4Sc c hA δ h0 hmono).smoothLvl 1) :
    (q4SecIso c hA δ h0 hmono 1 x).1 ∈ (secIdSc hA δ h0 hmono).smoothLvl 1 ∧
      (q4SecIso c hA δ h0 hmono 1 x).2 ∈ (secCSc c A δ h0 hmono).smoothLvl 1 := by
  have hs' : (sec4Sc c hA δ h0 hmono).toBase 1 x ∈ (sec4Sc c hA δ h0 hmono).smooth := hs
  obtain ⟨e1, e2⟩ := toBase_q4SecIso 1 x
  refine ⟨?_, ?_⟩
  · change (secIdSc hA δ h0 hmono).toBase 1 (q4SecIso c hA δ h0 hmono 1 x).1 ∈
      (secIdSc hA δ h0 hmono).smooth
    rw [e1]
    refine (secIdSc hA δ h0 hmono).mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := (sec4Sc c hA δ h0 hmono).mem_smooth_iff.1 hs' m
    exact ⟨(q4SecIso c hA δ h0 hmono m y).1, by rw [(toBase_q4SecIso m y).1, hy]⟩
  · change (secCSc c A δ h0 hmono).toBase 1 (q4SecIso c hA δ h0 hmono 1 x).2 ∈
      (secCSc c A δ h0 hmono).smooth
    rw [e2]
    refine (secCSc c A δ h0 hmono).mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := (sec4Sc c hA δ h0 hmono).mem_smooth_iff.1 hs' m
    exact ⟨(q4SecIso c hA δ h0 hmono m y).2, by rw [(toBase_q4SecIso m y).2, hy]⟩

/-! ### The linearization -/

variable (c hA δ h0 hmono)

/-- The linearization of `f_{id}` at the first component of `x`. -/
abbrev dId {x : (sec4Sc c hA δ h0 hmono) 1}
    (hx : x ∈ (sec4Sc c hA δ h0 hmono).lvlSet (ball 0 (q4Rad c hA δ h0 hmono)) 1)
    (hs : x ∈ (sec4Sc c hA δ h0 hmono).smoothLvl 1) :=
  derivOpAt (S2DegLin.isScSmooth_s2F_eta contMDiff_ncMU hA G₁ δ h0 hmono)
    (q4_split_lvlSet hx).1 (q4_split_smooth hs).1

/-- The linearization of `f_c` at the second component of `x`. -/
abbrev dC {x : (sec4Sc c hA δ h0 hmono) 1}
    (hx : x ∈ (sec4Sc c hA δ h0 hmono).lvlSet (ball 0 (q4Rad c hA δ h0 hmono)) 1)
    (hs : x ∈ (sec4Sc c hA δ h0 hmono).smoothLvl 1) :=
  derivOpAt (S2DegLin.isScSmooth_s2F_eta (u := fun _ => c) contMDiff_const
    (discsInCharts_cst c) G₂ δ h0 hmono) (q4_split_lvlSet hx).2 (q4_split_smooth hs).2

lemma hasFDerivAt_s2F {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {B : SectionAtlas (E := E2) sphere3 u} (hB : DiscsInCharts B) (G' : GlueData B)
    (p : (S2DegLin.s2SecSc hu hB δ h0 hmono) 0) :
    HasFDerivAt (S2DegLin.s2F jStd hu hB G' δ h0 hmono)
      (fderiv ℝ (S2DegLin.s2F jStd hu hB G' δ h0 hmono) p) p := by
  have h := ((S2DegLin.contDiff_levelMap_s2F jStd hu hB G' δ h0 hmono 0).differentiable
    (by simp)) p
  rw [funext (levelMap_zero _)] at h
  exact h.hasFDerivAt

/-- **The linearization of `f_u` is the conjugate of the direct sum of the linearizations of
the factors.** -/
theorem derivOpAt_q4F {x : (sec4Sc c hA δ h0 hmono) 1}
    (hx : x ∈ (sec4Sc c hA δ h0 hmono).lvlSet (ball 0 (q4Rad c hA δ h0 hmono)) 1)
    (hs : x ∈ (sec4Sc c hA δ h0 hmono).smoothLvl 1) :
    derivOpAt (isScSmooth_q4F c hA G δ h0 hmono) hx hs =
      (q4FibIso c hA δ h0 hmono).symm.toScOperator.comp
        (((dId c hA G₁ δ h0 hmono hx hs).prodMap (dC c hA G₂ δ h0 hmono hx hs)).comp
          (q4SecIso c hA δ h0 hmono).toScOperator) := by
  set p := (sec4Sc c hA δ h0 hmono).toBase 1 x
  set Φ := (q4SecIso c hA δ h0 hmono 0).toContinuousLinearMap
  set Ψi := (q4FibIso c hA δ h0 hmono 0).symm.toContinuousLinearMap
  obtain ⟨e1, e2⟩ := toBase_q4SecIso 1 x
  have hp : p ∈ ball 0 (q4Rad c hA δ h0 hmono) := hx
  have E4 := ncLoc_fderiv_levelMap (mapsTo_level_qF q4J q4LocalAddition (contMDiff_u4 c)
      (discsInCharts_q4 c hA) G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_u4 c) (discsInCharts_q4 c hA)
      G δ h0 hmono) isOpen_ball (isScSmooth_q4F c hA G δ h0 hmono) hx hs 0 (p₀ := p) rfl
  have E1 := ncLoc_fderiv_levelMap (S2DegLin.mapsTo_level_s2F jStd contMDiff_ncMU hA G₁ δ h0 hmono)
    (S2DegLin.contDiff_levelMap_s2F jStd contMDiff_ncMU hA G₁ δ h0 hmono) isOpen_ball
    (S2DegLin.isScSmooth_s2F_eta contMDiff_ncMU hA G₁ δ h0 hmono) (q4_split_lvlSet hx).1
    (q4_split_smooth hs).1 0 (p₀ := (Φ p).1) e1.symm
  have E2 := ncLoc_fderiv_levelMap (S2DegLin.mapsTo_level_s2F jStd (u := fun _ => c)
      contMDiff_const (discsInCharts_cst c) G₂ δ h0 hmono)
    (S2DegLin.contDiff_levelMap_s2F jStd (u := fun _ => c) contMDiff_const (discsInCharts_cst c)
      G₂ δ h0 hmono) isOpen_ball
    (S2DegLin.isScSmooth_s2F_eta (u := fun _ => c) contMDiff_const (discsInCharts_cst c) G₂ δ h0
      hmono) (q4_split_lvlSet hx).2 (q4_split_smooth hs).2 0 (p₀ := (Φ p).2) e2.symm
  rw [funext (levelMap_zero _)] at E4 E1 E2
  have hF1 := hasFDerivAt_s2F δ h0 hmono contMDiff_ncMU hA G₁ (Φ p).1
  have hF2 := hasFDerivAt_s2F δ h0 hmono (u := fun _ => c) contMDiff_const (discsInCharts_cst c)
    G₂ (Φ p).2
  have hg := Ψi.hasFDerivAt.comp p
    ((hF1.comp p (hasFDerivAt_fst.comp p Φ.hasFDerivAt)).prodMk
      (hF2.comp p (hasFDerivAt_snd.comp p Φ.hasFDerivAt)))
  have heq : q4F c hA G δ h0 hmono =ᶠ[𝓝 p] fun y =>
      Ψi (idF hA G₁ δ h0 hmono (Φ y).1, cF c G₂ δ h0 hmono (Φ y).2) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy
    exact q4F_eq c hA G G₁ G₂ δ h0 hmono hy
  refine ScOperator.ext_base ?_
  rw [← E4, (hg.congr_of_eventuallyEq heq).fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change Ψi ((fderiv ℝ (idF hA G₁ δ h0 hmono) (Φ p).1) (Φ v).1,
      (fderiv ℝ (cF c G₂ δ h0 hmono) (Φ p).2) (Φ v).2) =
    Ψi ((dId c hA G₁ δ h0 hmono hx hs 0) (Φ v).1, (dC c hA G₂ δ h0 hmono hx hs 0) (Φ v).2)
  rw [E1, E2]

end Ball

/-! ## The index at `c₀` -/

section Index

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (G : GlueData (q4Atlas c0 A)) (G₁ : GlueData A) (G₂ : GlueData (cstAtlas c0 A))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0)

include hδ G₁ G₂ in
/-- **Proposition 4.23 (1) on `S² × S²` at `u = (id, c₀)`**: at every smooth point of the
ball the linearization of `f_u` is sc-Fredholm of index `8 = 6 + 2`. -/
theorem derivOpAt_q4F_index {x : (sec4Sc c0 hA δ h0 hmono) 1}
    (hx : x ∈ (sec4Sc c0 hA δ h0 hmono).lvlSet (ball 0 (q4Rad c0 hA δ h0 hmono)) 1)
    (hs : x ∈ (sec4Sc c0 hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_q4F c0 hA G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (isScSmooth_q4F c0 hA G δ h0 hmono) hx hs) = 8 := by
  obtain ⟨h1, h2⟩ := S2DegLin.s2_derivOpAt_eta contMDiff_ncMU hA G₁ δ h0 hmono
    (k := 2) (fun _ => rfl) hδ (q4_split_lvlSet hx).1 (q4_split_smooth hs).1
  obtain ⟨h3, h4⟩ := S2DegLin.s2_derivOpAt_eta (u := fun _ => c0) contMDiff_const
    (discsInCharts_cst c0) G₂ δ h0 hmono (k := 0) (fun y => projK_zero_const y) hδ
    (q4_split_lvlSet hx).2 (q4_split_smooth hs).2
  obtain ⟨h5, h6⟩ := ineg_prodMap_isScFredholm h1 h3
  obtain ⟨h7, h8⟩ := S2DegLin.S2J.isScFredholm_comp_scIso' h5 (q4SecIso c0 hA δ h0 hmono)
  obtain ⟨h9, h10⟩ := isScFredholm_scIso_comp h7 (q4FibIso c0 hA δ h0 hmono).symm
  rw [derivOpAt_q4F c0 hA G G₁ G₂ δ h0 hmono hx hs]
  exact ⟨h9, by rw [h10, h8, h6, h2, h4]; norm_num⟩

include hδ G₁ G₂ in
/-- The level derivatives of `f_u` are Fredholm at the smooth points of the ball. -/
theorem q4F_fderiv_isFredholm (m : ℕ) (p₀ : (sec4Sc c0 hA δ h0 hmono) m)
    (hp : (sec4Sc c0 hA δ h0 hmono).toBase m p₀ ∈ ball 0 (q4Rad c0 hA δ h0 hmono))
    (hsm : (sec4Sc c0 hA δ h0 hmono).toBase m p₀ ∈ (sec4Sc c0 hA δ h0 hmono).smooth) :
    (fderiv ℝ (levelMap (q4F c0 hA G δ h0 hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := ((sec4Sc c0 hA δ h0 hmono).mem_smooth_iff.1 hsm) 1
  have hx : x ∈ (sec4Sc c0 hA δ h0 hmono).lvlSet (ball 0 (q4Rad c0 hA δ h0 hmono)) 1 := by
    rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ (sec4Sc c0 hA δ h0 hmono).smoothLvl 1 := by
    change (sec4Sc c0 hA δ h0 hmono).toBase 1 x ∈
      ((sec4Sc c0 hA δ h0 hmono).smooth : Set ((sec4Sc c0 hA δ h0 hmono) 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (mapsTo_level_qF q4J q4LocalAddition (contMDiff_u4 c0)
      (discsInCharts_q4 c0 hA) G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_u4 c0) (discsInCharts_q4 c0 hA)
      G δ h0 hmono) isOpen_ball (isScSmooth_q4F c0 hA G δ h0 hmono) hx hs m hx1.symm]
  obtain ⟨s⟩ := (derivOpAt_q4F_index hA G G₁ G₂ δ h0 hmono hδ hx hs).1
  exact s.isFredholm m

include hδ G₁ G₂ in
/-- **Memoir Proposition 4.23, p. 118, on `S² × S²` at `u = (id, c₀)`**, on the ball
(`A = 0`, `H` the section space); the index in bullet (1) is `8`. -/
theorem prop_4_23_q4F :
    Prop_4_23 (ball 0 (q4Rad c0 hA δ h0 hmono)) (q4F c0 hA G δ h0 hmono) ⊥ ⊤
      (isScSmooth_q4F c0 hA G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (derivOpAt_q4F_index hA G G₁ G₂ δ h0 hmono hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_u4 c0)
      (discsInCharts_q4 c0 hA) G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_qF q4J q4LocalAddition (contMDiff_u4 c0)
      (discsInCharts_q4 c0 hA) G δ h0 hmono)
      (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_u4 c0) (discsInCharts_q4 c0 hA)
        G δ h0 hmono) isOpen_ball (q4F_fderiv_isFredholm hA G G₁ G₂ δ h0 hmono hδ)⟩
  rw [(derivOpAt_q4F_index hA G G₁ G₂ δ h0 hmono hδ hx hs).2,
    (derivOpAt_q4F_index hA G G₁ G₂ δ h0 hmono hδ hx' hs').2]

/-- **Memoir Proposition 4.25, p. 121, on the ball.** -/
theorem prop_4_25_q4F :
    Prop_4_25 (ball 0 (q4Rad c0 hA δ h0 hmono)) (q4F c0 hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_qF q4J q4LocalAddition (contMDiff_u4 c0)
      (discsInCharts_q4 c0 hA) G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_u4 c0) (discsInCharts_q4 c0 hA)
      G δ h0 hmono) isOpen_ball
    (prop_4_25_qF q4J q4LocalAddition (contMDiff_u4 c0) (discsInCharts_q4 c0 hA) G δ h0 hmono)

include hδ G₁ G₂ in
/-- **Memoir Proposition 4.8, p. 104, on `S² × S²` at `u = (id, c₀)`**, on the ball, through
memoir Proposition 4.26. -/
theorem prop_4_8_q4F :
    Prop_4_8 (ball 0 (q4Rad c0 hA δ h0 hmono)) (q4F c0 hA G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (q4Rad_pos c0 hA δ h0 hmono))
    (isScSmooth_q4F c0 hA G δ h0 hmono) (prop_4_23_q4F hA G G₁ G₂ δ h0 hmono hδ)
    (prop_4_25_q4F hA G δ h0 hmono)

end Index

/-! ## The statements in memoir form -/

/-- **Propositions 4.23 and 4.8 on `S² × S²` at `u = (id, c₀)`, in memoir form.**  The image of
`u` lies in no chart of `S² × S²`; an atlas of `u` with discs in the charts and glue data exist,
and for every weight sequence with `δ₀ > 0` there is a ball of positive radius on which `f_u`
represents the section, its linearization at every smooth point is sc-Fredholm of index `8`,
and Propositions 4.23 and 4.8 hold. -/
theorem prop_4_8_q4_memoir :
    (∀ x : Q4, ¬ range (u4 c0) ⊆ (chartAt E4 x).source) ∧
    ∃ (A : SectionAtlas (E := E4) sphere3 (u4 c0)) (hA : DiscsInCharts A) (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        (∀ x ∈ ball (0 : (qSecSc (contMDiff_u4 c0) hA δ h0 hmono) 0) r,
          ∃ η : Section E4 sphere3, IsContSection (u4 c0) η ∧ IsRep η x.1 ∧
            IsFormRep (qFu q4J q4LocalAddition (u4 c0) η)
              (qF q4J q4LocalAddition (contMDiff_u4 c0) hA G δ h0 hmono x).1) ∧
        ∃ hf : IsScSmooth (ball 0 r) (qF q4J q4LocalAddition (contMDiff_u4 c0) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_u4 c0) hA δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_u4 c0) hA δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_u4 c0) hA δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = 8) ∧
          Prop_4_23 (ball 0 r) (qF q4J q4LocalAddition (contMDiff_u4 c0) hA G δ h0 hmono) ⊥ ⊤
            hf ∧
          Prop_4_8 (ball 0 r) (qF q4J q4LocalAddition (contMDiff_u4 c0) hA G δ h0 hmono) := by
  obtain ⟨A, hA, -⟩ := exists_sectionAtlas_frameGood (E := E2) (J := jStd) contMDiff_ncMU
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto (q4Atlas c0 A) rfl
  obtain ⟨G₁⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨G₂⟩ := exists_glueData sphere3_chartsOnto (cstAtlas c0 A) rfl
  refine ⟨u4_range_not_chart c0, q4Atlas c0 A, discsInCharts_q4 c0 hA, G,
    fun δ h0 hmono hδ => ⟨q4Rad c0 hA δ h0 hmono, q4Rad_pos c0 hA δ h0 hmono,
      fun x hx => qF_exists_rep_ball q4J q4LocalAddition (contMDiff_u4 c0)
        (discsInCharts_q4 c0 hA) G δ h0 hmono
        (mem_ball_zero_iff.2 (q4Rad_spec c0 hA δ h0 hmono hx).1),
      isScSmooth_q4F c0 hA G δ h0 hmono,
      fun x hx hs => derivOpAt_q4F_index hA G G₁ G₂ δ h0 hmono hδ hx hs,
      prop_4_23_q4F hA G G₁ G₂ δ h0 hmono hδ, prop_4_8_q4F hA G G₁ G₂ δ h0 hmono hδ⟩⟩

end S2Q

end GWMemoir
