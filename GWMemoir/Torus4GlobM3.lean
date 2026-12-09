import GWMemoir.Torus4GlobM2

/-!
# The splicing isomorphism at the node of `twoSpheres`, `a ≠ 0`: the spliced section is in the core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49 and the
total gluing `(⊕_a, ⊖_a)`, pp. 45–50) and §3.1 (`H^{3,δ₀}_c(S, u*TQ)`, p. 66), at the constant
map from two spheres joined at a node, on an atlas with the standard neck charts and the shifts
`s₀ⱼ = 1` (as in `GWMemoir.SaUnifInj`).

For a map `G : S² → E` which is locally `H³` at every point, the section `η` of
`GWMemoir.Torus4GlobM2` (`t4mEta`) has its blocks in `H^{3,δ₀}_c` and lies in the splicing core
over `a`:

* `t4m_neck_gen`: a map of the sphere which is locally `H³` in the chart `χ` and constant in the
  far part of the neck has its neck representative in `H^{3,δ}`;
* **`t4mBlk`**, `t4mBlk_isRep`, **`t4mBlk_mem`**: the blocks of `η` (disc blocks by
  `t4m_disc_gen`) represent `η` and lie in `H^{3,δ₀}_c`;
* `t4m_c_div`: `c(a) / e^{-2π(s+it)} = e^{-2π(R + 2 - s + i(ϑ - t))}`, the gluing relation in the
  coordinates of the two necks;
* **`t4mBlk_saK`**: the node pairs of the blocks satisfy `π_a = id` (`SaK`): the anti-gluing part
  `(β_a - 1) r⁺ + β_a τ r⁻` vanishes identically (`t4m_anti_weight`), and the average part
  `½([r⁺]_{R/2} + [r⁻]_{-R/2})` vanishes by the choice of the constant `c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "st" => Real.smoothTransition

/-! ## 1. The neck representative of a map constant in the far part of the neck -/

section NeckGen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The neck representative of a map of the sphere** which is locally `H³` in the chart `χ`
and equal to its value at `e₂` for `s ≥ S₀` lies in `H^{3,δ}`. -/
theorem t4m_neck_gen {Gs : S2 → E}
    (hG : ∀ w, SobInvAt sobInv_Lℂ 3 (fun w => Gs (nodeU_chart.symm w)) w) {S₀ : ℝ}
    (hc : ∀ s, S₀ ≤ s → ∀ t : ℝ, Gs (nodeU_chart.symm (expPolar (s + 1, t))) = Gs (pt 2))
    (k : Fin (Module.finrank ℝ E)) {d : ℝ} (hd : 0 ≤ d) :
    ∃ u : H 3 hd, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => st p.1 *
      (crd k (Gs (nodeU_chart.symm (expPolar (p.1 + 1, p.2)))) - crd k (Gs (pt 2))) := by
  set F : ℝ × ℝ → ℝ := fun p => st p.1 *
    (crdL k (Gs (nodeU_chart.symm (expPolar (p.1 + 1, p.2)))) - crd k (Gs (pt 2))) with hFdef
  have hP : ∀ p : ℝ × ℝ, SobInvAt saGL 3 (fun p => Gs (nodeU_chart.symm (expPolar p))) p :=
    fun p => gwIsoIR_sobInvAt_expPolar (hG (expPolar p))
  have hT : ∀ p : ℝ × ℝ, SobInvAt saGL 3
      (fun p : ℝ × ℝ => Gs (nodeU_chart.symm (expPolar (p.1 + 1, p.2)))) p := fun p =>
    (hP (p.1 + 1, p.2)).comp (L₁ := saGL) (ψ := fun p : ℝ × ℝ => (p.1 + 1, p.2))
      (φ := fun p : ℝ × ℝ => (p.1 - 1, p.2)) rfl
      (Eventually.of_forall fun y => ⟨by fun_prop, by simp, by fun_prop⟩)
  have hF : ∀ p, SobInvAt saGL 3 F p := fun p =>
    (((gwIsoIR_sobInvAt_clm (hT p) (crdL k)).add
      (sobInvAt_const saGL (-crd k (Gs (pt 2))) p)).congr
      (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])).smul
      (h := fun p : ℝ × ℝ => st p.1)
      (Eventually.of_forall fun _ => (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt)
  have hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc 0 (max S₀ 0) → F x = 0 := by
    intro x hx
    rcases lt_or_ge x.1 0 with h | h
    · simp only [hFdef, Real.smoothTransition.zero_of_nonpos h.le, zero_mul]
    · have hx1 : max S₀ 0 < x.1 := by
        by_contra hcon; exact hx ⟨h, not_lt.1 hcon⟩
      simp only [hFdef, crdL_apply, hc x.1 (le_trans (le_max_left _ _) hx1.le), sub_self,
        mul_zero]
  have hper : ∀ s t (n : ℤ), F (s, t + n) = F (s, t) := fun s t n => by
    simp only [hFdef, expPolar_add_int]
  obtain ⟨u, hu⟩ := gwIsoIL_good_per hper hF0 hF hd
  exact ⟨u, hu.trans (Eventually.of_forall fun _ => rfl)⟩

end NeckGen

/-! ## 2. The blocks of the spliced section -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
  {Gm : S2 → E} (hGm : ∀ y, SobInvHloc 3 Gm y) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)

local notation "c₀" => t4mC a Gm

/-- `c(a) = e^{-2π(R + 2 + iϑ)}`. -/
lemma t4m_c_eq : nodeSa_c a = expPolar (glLength a + 2, glTwist a) := by
  rw [nodeSa_c, saU_ep]; congr 1; ext <;> simp; ring

/-- **The gluing relation in the coordinates of the necks**:
`c(a) / e^{-2π(s+it)} = e^{-2π(R + 2 - s + i(ϑ - t))}`. -/
lemma t4m_c_div (p : ℝ × ℝ) :
    nodeSa_c a / expPolar p = expPolar (glLength a + 2 - p.1, glTwist a - p.2) := by
  rw [t4m_c_eq, expPolar, expPolar, expPolar, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

include hβ in
/-- The cut-off at `e^{-2π(s + 1 + it)}` is `β_a(s)`. -/
lemma t4m_b_exp (s t : ℝ) : nodeSec_b β (glLength a) (expPolar (s + 1, t)) = βa β (glLength a) s := by
  rw [← saU_ep, nodeSec_b_ep]

include hβ in
/-- The first sphere is `c` in the far part `s ≥ R/2 + 1` of its neck. -/
lemma t4mG1_far {s : ℝ} (hs : glLength a / 2 + 1 ≤ s) (t : ℝ) :
    t4mG1 β a Gm (nodeU_chart.symm (expPolar (s + 1, t))) = t4mG1 β a Gm (pt 2) := by
  rw [t4mG1_chi, t4mG1_pt2, t4m_b_exp hβ, βa_zero hβ hs, F3_zero, zero_smul, add_zero]

include hβ in
/-- The second sphere is `c` in the far part `s ≥ R/2 + 1` of its neck. -/
lemma t4mG2_far {s : ℝ} (hs : glLength a / 2 + 1 ≤ s) (t : ℝ) :
    t4mG2 β a Gm (nodeU_chart.symm (expPolar (s + 1, t))) = t4mG2 β a Gm (pt 2) := by
  rw [t4mG2_chi (expPolar_ne_zero _), t4mG2_pt2, t4m_c_div]
  have e : (glLength a + 2 - (s + 1, t).1, glTwist a - (s + 1, t).2) =
      ((glLength a - s) + 1, glTwist a - t) := by ext <;> simp; ring
  rw [e, t4m_b_exp hβ, βa_one hβ (by linarith), F4_one, zero_smul, add_zero]

include hβ ha0 ha hGm hA h1 in
/-- **The neck representatives of the spliced section lie in `H^{3,δ}`.** -/
theorem t4m_neck (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) {d : ℝ} (hd : 0 ≤ d) :
    ∃ u : H 3 hd, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep A j k (t4mEta β a Gm) := by
  rcases A.node_cases j with hj | hj
  · obtain ⟨u, hu⟩ := t4m_neck_gen (Gs := t4mG1 β a Gm) (t4mG1_sobInvAt_chi hβ hGm)
      (S₀ := glLength a / 2 + 1) (fun s hs t => t4mG1_far hβ hs t) k hd
    refine ⟨u, hu.trans (Eventually.of_forall fun x => ?_)⟩
    rw [neckRep_const]
    simp only [vPolar, hA j, hj, h1 j, polar_nodeChart_inl]
    rfl
  · obtain ⟨u, hu⟩ := t4m_neck_gen (Gs := t4mG2 β a Gm) (t4mG2_sobInvAt_chi hβ ha0 ha hGm)
      (S₀ := glLength a / 2 + 1) (fun s hs t => t4mG2_far hβ hs t) k hd
    refine ⟨u, hu.trans (Eventually.of_forall fun x => ?_)⟩
    rw [neckRep_const]
    simp only [vPolar, hA j, hj, h1 j, polar_nodeChart_inr]
    rfl

variable (δ h0 hmono)

/-- **The blocks of the spliced section.** -/
def t4mBlk : (blocks A δ h0 hmono) 0 :=
  (fun ik => (t4m_disc_gen (X := twoSpheres) twoSpheres_target
      (t4mEta_hloc hβ ha0 ha hGm) ik.1 ik.2 (Neck.δ_nonneg δ h0 hmono 0)).choose,
    fun jk => (crd jk.2 c₀,
      (t4m_neck hβ ha0 ha hGm hA h1 jk.1 jk.2 (Neck.δ_nonneg δ h0 hmono 0)).choose))

variable {δ h0 hmono}

lemma t4mEta_node (j : Fin A.nn) : t4mEta β a Gm (A.node j) = c₀ := by
  rcases A.node_cases j with hj | hj <;> rw [hj]
  · exact t4mG1_pt2
  · exact t4mG2_pt2

/-- **The blocks represent the spliced section.** -/
theorem t4mBlk_isRep :
    IsRep (A := A) (t4mEta β a Gm) (t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1) := by
  refine ⟨fun i k => (t4m_disc_gen (X := twoSpheres) twoSpheres_target
      (t4mEta_hloc hβ ha0 ha hGm) i k (Neck.δ_nonneg δ h0 hmono 0)).choose_spec,
    fun j k => ⟨?_, (t4m_neck hβ ha0 ha hGm hA h1 j k (Neck.δ_nonneg δ h0 hmono 0)).choose_spec⟩⟩
  change crd k c₀ = crd k (t4mEta β a Gm (A.node j))
  rw [t4mEta_node]

include hβ ha0 ha hGm in
lemma t4mEta_isContSection : IsContSection (fun _ : twoSpheres.S => q) (t4mEta β a Gm) :=
  fun x => by
    simp only [t4m_tcc]
    exact (t4mEta_hloc hβ ha0 ha hGm x).continuousAt

include hβ ha0 ha hGm in
lemma t4mEta_continuous : Continuous (t4mEta β a Gm) :=
  continuous_iff_continuousAt.2 fun x => (t4mEta_hloc hβ ha0 ha hGm x).continuousAt

lemma t4mEta_isMatching : IsMatchingSection twoSpheres (t4mEta β a Gm) := by
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  have e1 : t4mEta β a Gm (Sum.inl (pt 2)) = c₀ := t4mG1_pt2
  have e2 : t4mEta β a Gm (Sum.inr (pt 2)) = c₀ := t4mG2_pt2
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e1, e2]
  · rw [e1, e2]

/-- **The blocks lie in `H^{3,δ₀}_c`.** -/
theorem t4mBlk_mem :
    t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1 ∈ sectionSpace A δ h0 hmono :=
  Submodule.le_topologicalClosure _ ⟨t4mEta β a Gm, t4mEta_isContSection hβ ha0 ha hGm,
    t4mEta_isMatching, t4mBlk_isRep hβ ha0 ha hGm hA h1⟩

/-! ## 3. The node pairs of the blocks lie in the core -/

/-- **The spliced section lies in the splicing core over `a`**: `π_a` is the identity on every
node pair of its blocks. -/
theorem t4mBlk_saK : SaK A δ h0 hmono hβ a (t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1) := by
  intro k
  have hR2 : 2 ≤ glLength a := two_le_glLength ha0 ha
  have hR4 : 4 ≤ glLength a := (four_lt_glLength ha0 ha).le
  rw [piSc_of_mem hβ ⟨ha0, ha⟩]
  refine (piLvl_eq_self_iff δ h0 hmono hβ hR2 (glTwist a) 0 _).2 ?_
  set v := t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1 with hv
  have hr := t4mBlk_isRep (δ := δ) (h0 := h0) (hmono := hmono) hβ ha0 ha hGm hA h1
  set X := glNodeX A
  set Y := glNodeY A
  have hX : A.node X = Sum.inl (pt 2) := saU_node_x
  have hY : A.node Y = Sum.inr (pt 2) := saU_node_y
  have hholX : A.hol X = nodeChart (Sum.inl (pt 2)) := by rw [hA X, hX]
  have hholY : A.hol Y = nodeChart (Sum.inr (pt 2)) := by rw [hA Y, hY]
  have hcrd : Continuous (crd k : E → ℝ) := (crd k).continuous_of_finiteDimensional
  have hηc := t4mEta_continuous hβ ha0 ha hGm
  set f : ℝ × ℝ → ℝ := fun x => crd k (t4mG1 β a Gm (nodeU_chart.symm (expPolar (x.1 + 1, x.2))))
    with hf
  set g : ℝ × ℝ → ℝ := fun x =>
    crd k (t4mG2 β a Gm (nodeU_chart.symm (expPolar (-x.1 + 1, -x.2)))) with hg
  have hfc : Continuous f := by
    have hp : Continuous fun x : ℝ × ℝ => nodeU_chart.symm (expPolar (x.1 + 1, x.2)) :=
      nodeU_continuous_chart_symm.comp
        (continuous_expPolar.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
    exact hcrd.comp ((hηc.comp continuous_inl).comp hp)
  have hgc : Continuous g := by
    have hp : Continuous fun x : ℝ × ℝ => nodeU_chart.symm (expPolar (-x.1 + 1, -x.2)) :=
      nodeU_continuous_chart_symm.comp
        (continuous_expPolar.comp ((continuous_fst.neg.add continuous_const).prodMk
          continuous_snd.neg))
    exact hcrd.comp ((hηc.comp continuous_inr).comp hp)
  have hgper : ∀ s t (n : ℤ), g (s, t + n) = g (s, t) := by
    intro s t n
    have e : -(t + n) = -t + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [hg, e, expPolar_add_int]
  -- the readings of the two neck remainders
  have hrep : ∀ j, (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (neckWL δ h0 hmono 0 (j, k) v) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st x.1 *
        (crd k (t4mEta β a Gm (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2))) -
          crd k (t4mEta β a Gm (A.node j))) :=
    fun j => (hr.2 j k).2.trans (Eventually.of_forall fun x => neckRep_const j k _ x)
  set uH := neckWL δ h0 hmono 0 (X, k) v with huH
  set wH := reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) v) with hwH
  have hae : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) uH : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (f x - crd k c₀) := by
    filter_upwards [hrep X] with x hx
    rw [hx, hholX, h1 X, t4mEta_node]
    rfl
  have hbe : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) wH : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st (-x.1) * (g x - crd k c₀) := by
    have h2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp (hrep Y)
    filter_upwards [val_reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) v), h2] with x e1 e2
    rw [e1]
    simp only [Function.comp_apply] at e2
    rw [e2]
    obtain ⟨n, hn⟩ := rot_int x.2 0
    simp only [rfT, hn, hholY, h1 Y, t4mEta_node, zero_sub]
    simp only [polar_nodeChart_inr, expPolar_add_int, hg]
    rfl
  -- the readings of the spliced section
  have hW : ∀ s t : ℝ, f (s, t) - crd k c₀ = F3 (βa β (glLength a) s) *
      (crd k (Gm (nodeU_chart.symm (expPolar (s + 1, t)))) - crd k c₀) := fun s t => by
    simp only [hf, t4mG1_chi, t4m_b_exp hβ, map_add, map_smul, map_sub, smul_eq_mul]
    ring
  have hV : ∀ s t : ℝ, g (s - glLength a, t - glTwist a) - crd k c₀ =
      F4 (βa β (glLength a) s) *
        (crd k (Gm (nodeU_chart.symm (expPolar (s + 1, t)))) - crd k c₀) := fun s t => by
    have e : nodeSa_c a / expPolar (-(s - glLength a) + 1, -(t - glTwist a)) =
        expPolar (s + 1, t) := by
      rw [t4m_c_div]; congr 1; ext <;> simp; ring
    simp only [hg, t4mG2_chi (expPolar_ne_zero _), e, t4m_b_exp hβ, map_add, map_smul,
      map_sub, smul_eq_mul]
    ring
  refine Prod.ext ?_ ?_
  · -- the average part
    change (1 / 2 : ℝ) • Neck.trH (hm3 0) (glLength a / 2) uH +
      (1 / 2 : ℝ) • Neck.trH (hm3 0) (-(glLength a / 2)) wH = 0
    have hfP : Continuous fun x : ℝ × ℝ => st x.1 * (f x - crd k c₀) :=
      (Real.smoothTransition.continuous.comp continuous_fst).mul (hfc.sub continuous_const)
    have hfN : Continuous fun x : ℝ × ℝ => st (-x.1) * (g x - crd k c₀) :=
      (Real.smoothTransition.continuous.comp continuous_fst.neg).mul (hgc.sub continuous_const)
    rw [gwIsoIL_trH_eval (hm3 0) (glLength a / 2) uH hae hfP.continuousOn,
      gwIsoIL_trH_eval (hm3 0) (-(glLength a / 2)) wH hbe hfN.continuousOn]
    set G0 : ℝ → E := fun t => Gm (nodeU_chart.symm (expPolar (glLength a / 2 + 1, t)))
      with hG0
    have hG0c : Continuous G0 := by
      have hGc : Continuous Gm :=
        continuous_iff_continuousAt.2 fun y => (hGm y).continuousAt
      exact hGc.comp (nodeU_continuous_chart_symm.comp
        (continuous_expPolar.comp (continuous_const.prodMk continuous_id)))
    have hc0 : c₀ = ∫ t in Ioc (0 : ℝ) 1, G0 t := rfl
    set m₁ := st (glLength a / 2) * F3 (βa β (glLength a) (glLength a / 2))
    set m₂ := st (glLength a / 2) * F4 (βa β (glLength a) (glLength a / 2))
    have i1 : ∀ t : ℝ, st (glLength a / 2) * (f (glLength a / 2, t) - crd k c₀) =
        m₁ * (crdL k (G0 t) - crdL k (∫ t in Ioc (0 : ℝ) 1, G0 t)) := fun t => by
      rw [hW, crdL_apply, crdL_apply, ← hc0]
      ring
    have i2 : ∀ t : ℝ, st (-(-(glLength a / 2))) * (g (-(glLength a / 2), t) - crd k c₀) =
        m₂ * (crdL k (G0 (t + glTwist a)) - crdL k (∫ t in Ioc (0 : ℝ) 1, G0 t)) := fun t => by
      have e := hV (glLength a / 2) (t + glTwist a)
      have e' : (glLength a / 2 - glLength a, t + glTwist a - glTwist a) =
          (-(glLength a / 2), t) := by ext <;> simp; ring
      rw [e'] at e
      rw [neg_neg, e, crdL_apply, crdL_apply, ← hc0]
      ring
    have hper : ∀ t, crdL k (G0 (t + 1)) = crdL k (G0 t) := fun t => by
      simp only [hG0]
      rw [show t + 1 = t + ((1 : ℤ) : ℝ) by norm_num, expPolar_add_int]
    have j1 := integral_congr_ae (μ := volume.restrict (Ioc (0 : ℝ) 1)) (Eventually.of_forall i1)
    have j2 := integral_congr_ae (μ := volume.restrict (Ioc (0 : ℝ) 1)) (Eventually.of_forall i2)
    erw [j1, j2]
    have hsh := gwIsoIC_int_shift
      (G := fun t => m₂ * (crdL k (G0 t) - crdL k (∫ t in Ioc (0 : ℝ) 1, G0 t)))
      (fun t => by simp only [hper]) (glTwist a)
    rw [hsh, gwIsoIC_int_avg hG0c (crdL k), gwIsoIC_int_avg hG0c (crdL k)]
    simp
  · -- the anti-gluing part
    show (Phi δ h0 hmono hβ hR2 (glTwist a) 0 (saPair δ h0 hmono k v)).2.2 = 0
    have e2 : (Phi δ h0 hmono hβ hR2 (glTwist a) 0 (saPair δ h0 hmono k v)).2.2 =
        mulHL _ (m5 hβ (glLength a) (3 + 0)) uH +
          mulHL _ (m1 hβ (glLength a) (3 + 0)) (shH (glLength a) (glTwist a) wH) := rfl
    set F : ℝ × ℝ → ℝ := fun x => (βa β (glLength a) x.1 - 1) * (st x.1 * (f x - crd k c₀)) +
      βa β (glLength a) x.1 * (st (-(x.1 - glLength a)) *
        (g (x.1 - glLength a, x.2 - glTwist a) - crd k c₀)) with hFdef
    have hval : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (mulHL _ (m5 hβ (glLength a) (3 + 0)) uH +
          mulHL _ (m1 hβ (glLength a) (3 + 0)) (shH (glLength a) (glTwist a) wH)) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] F := by
      have hbs := (measurePreserving_shT (glLength a) (glTwist a)).quasiMeasurePreserving.ae_eq_comp
        hbe
      filter_upwards [val_mulHL_add (m5 hβ (glLength a) (3 + 0)) (m1 hβ (glLength a) (3 + 0)) uH
        (shH (glLength a) (glTwist a) wH), hae, val_shH (glLength a) (glTwist a) wH, hbs]
        with x x1 x2 x3 x4
      rw [x1, x2, x3]
      simp only [Function.comp_apply] at x4
      rw [x4]
      obtain ⟨n, hn⟩ := rot_int (glTwist a) x.2
      simp only [Neck.shT, hn, hgper, hFdef]
    have hF0 : ∀ x, F x = 0 := fun x => by
      simp only [hFdef]
      rw [hW, hV, show -(x.1 - glLength a) = glLength a - x.1 by ring]
      linear_combination (crd k (Gm (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))) - crd k c₀) *
        t4m_anti_weight hβ hR4 x.1
    rw [e2]
    apply valCLM_injective (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0)
    erw [map_zero]
    refine Lp.ext (hval.trans ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x x2
    rw [hF0 x, x2]
    rfl

end Blocks

end GWMemoir
