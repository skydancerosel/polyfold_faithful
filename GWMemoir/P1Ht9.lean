import GWMemoir.P1Ht8

/-!
# Forms represented by zero, and the zeros of `∂̄` on the charts at twisted nodal centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: `∂̄_J`
vanishes exactly at the holomorphic objects), for the fibre coordinates of `GWMemoir.P1Ht8`.

* **`p1ht_dense_zero`**: a form represented by the zero blocks vanishes on a nonzero vector at a
  point of every nonempty open set;
* **`p1ht_B_zero`**: if `B G` is represented by zero, `G` is anti-linear and its zero set is
  closed, then `G = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (stdCutoff isCutoff_stdCutoff)

/-! ## 1. Density of the zeros -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- An almost everywhere property holds at a point of a set which is a neighbourhood of a point of
`ℝ × (0, 1)`. -/
lemma p1ht_exists_of_ae {P : ℝ × ℝ → Prop} (h : ∀ᵐ x ∂cyl, P x) {W : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    (hW : W ∈ 𝓝 p₀) (h1 : 0 < p₀.2) (h2 : p₀.2 < 1) : ∃ p ∈ W, P p := by
  by_contra hn
  push Not at hn
  have h0 : cyl W = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with x hx hmem
    exact hn x hmem hx
  exact (cyl_pos_of_mem_nhds h1 h2 hW).ne' h0

variable {C} {F : Form E2 T.X}
  (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F 0)
include h

/-- The disc blocks: `F = 0` almost everywhere on the discs. -/
lemma p1ht_ae_disc (i : Fin C.A.nd) : ∀ᵐ p ∂cyl, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
    F (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0 := by
  have hall : ∀ᵐ p ∂cyl, ∀ d k, formDiscRep C.ntAtlas i d k F p = 0 := by
    rw [ae_all_iff]; intro d
    rw [ae_all_iff]; intro k
    have h0 : (H.val (fDiscBlock (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        0 i d k) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 :=
      val_zero_ae (k := 2) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)
    filter_upwards [h.1 i d k, h0] with p h1 h2
    rw [← h1, h2]; rfl
  filter_upwards [hall] with p hp hpU
  have hcut : discCut p ≠ 0 := (Real.smoothTransition.pos_of_pos (by linarith)).ne'
  have hdc := C.ntAtlas.disc_chart i p hpU
  have hF : formAt c.fold (C.A.center i) F (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0 := by
    refine E2_ext fun d => ?_
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    have h1 := hp d k
    change discCut p * crd k (formAt c.fold (C.A.center i) F
      (T.X.discPt (C.A.center i) (C.A.ε i) p) (EuclideanSpace.single d 1)) = 0 at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left hcut
    simpa using h2
  exact eq_zero_of_formAt ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).map_target hdc.1) hdc.2 hF

/-- The neck blocks: `F(∂_s) = 0` almost everywhere on the necks. -/
lemma p1ht_ae_neck (j : Fin C.A.nn) : ∀ᵐ p ∂cyl, C.A.s0 j + 1 < p.1 →
    F (T.X.polar (C.A.hol j) p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0)) = 0 := by
  have hall : ∀ᵐ p ∂cyl, ∀ k, formNeckRep C.ntAtlas j k F p = 0 := by
    rw [ae_all_iff]; intro k
    have h0 : (H.val (fNeckBlock (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        0 j k) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 :=
      val_zero_ae (k := 2) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)
    filter_upwards [h.2 j k, h0] with p h1 h2
    rw [← h1, h2]; rfl
  filter_upwards [hall] with p hp hp1
  have hk : ∀ k, crd k (T.X.formInPolar c.fold F (C.A.hol j) (C.A.node j) p) = 0 := fun k => by
    have h1 := hp k
    change Real.smoothTransition (p.1 - C.A.s0 j) *
      crd k (T.X.formInPolar c.fold F (C.A.hol j) (C.A.node j) p) = 0 at h1
    rwa [Real.smoothTransition.one_of_one_le (by linarith), one_mul] at h1
  have h0 : T.X.formInPolar c.fold F (C.A.hol j) (C.A.node j) p = 0 :=
    (Module.finBasis ℝ E2).ext_elem fun k => by simpa using hk k
  unfold NodalSurface.formInPolar at h0
  have hsrc : c.fold (T.X.polar (C.A.hol j) p) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    C.fold_polar j p (by linarith)
  have hn : c.fold (C.A.node j) = pt 2 := C.fold_node j
  rw [hn] at h0
  have h3 := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold (T.X.polar (C.A.hol j) p))
    (c.fold (T.X.polar (C.A.hol j) p))) h0
  rwa [map_zero, S2Q.q_tcc_inv (pt 2 : S2) _ hsrc] at h3

/-- On the necks: a point of an open set meeting the neck. -/
lemma p1ht_dense_neck (j : Fin C.A.nn) {U : Set T.X.S} (hU : IsOpen U) {p₀ : ℝ × ℝ}
    (hs : C.A.s0 j + 1 ≤ p₀.1) (hp₀ : T.X.polar (C.A.hol j) p₀ ∈ U) :
    ∃ y ∈ U, ∃ v : E2, v ≠ 0 ∧ F y v = 0 := by
  have hW : IsOpen (T.X.polar (C.A.hol j) ⁻¹' U) := hU.preimage (ntbg_continuous_polar C j)
  have he : T.X.polar (C.A.hol j) p₀ = T.X.polar (C.A.hol j) (p₀.1, Int.fract p₀.2) := by
    rw [← polar_add_int (C.A.hol j) p₀.1 (Int.fract p₀.2) ⌊p₀.2⌋, Int.fract_add_floor]
  have hcl : ((p₀.1, Int.fract p₀.2) : ℝ × ℝ) ∈ closure (Ioi (C.A.s0 j + 1) ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioi, closure_Ioo (by norm_num)]
    exact ⟨hs, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨p₁, hp1, ⟨hs1, ht0, ht1⟩⟩ := mem_closure_iff.1 hcl _ hW (by
    change T.X.polar (C.A.hol j) (p₀.1, Int.fract p₀.2) ∈ U
    rw [← he]; exact hp₀)
  have hN : T.X.polar (C.A.hol j) ⁻¹' U ∩ {p | C.A.s0 j + 1 < p.1} ∈ 𝓝 p₁ :=
    inter_mem (hW.mem_nhds hp1) ((isOpen_lt continuous_const continuous_fst).mem_nhds hs1)
  obtain ⟨p, hp, hz⟩ := p1ht_exists_of_ae (p1ht_ae_neck h j) hN ht0 ht1
  exact ⟨_, hp.1, _, ntbg_mfderiv_polar_ne_zero C j p, hz hp.2⟩

/-- **A form represented by zero vanishes on a nonzero vector at a point of every nonempty open
set.** -/
theorem p1ht_dense_zero {U : Set T.X.S} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∃ v : E2, v ≠ 0 ∧ F y v = 0 := by
  obtain ⟨y₀, hy₀⟩ := hne
  rcases C.A.cover y₀ with ⟨i, p, hp, rfl⟩ | ⟨o, rfl | ⟨p, hp, rfl⟩⟩
  · have hψ : Continuous (T.X.discPt (C.A.center i) (C.A.ε i)) :=
      continuous_discPt T.chartsOnto _ _
    have hW : T.X.discPt (C.A.center i) (C.A.ε i) ⁻¹' U ∩
        {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8} ∈ 𝓝 p :=
      inter_mem ((hU.preimage hψ).mem_nhds hy₀)
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
          change p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8
          linarith))
    have hp2 : 1 / 4 ≤ p.2 ∧ p.2 ≤ 3 / 4 := by
      constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 4), sq_nonneg (p.2 - 3 / 4)]
    obtain ⟨q, hq, hz⟩ := p1ht_exists_of_ae (p1ht_ae_disc h i) hW (by linarith) (by linarith)
    refine ⟨_, hq.1, EuclideanSpace.single 0 1, fun h' => ?_, by rw [hz hq.2]; rfl⟩
    have := congrArg (fun v : E2 => v 0) h'
    simp at this
  · have ht : Tendsto (fun t : ℝ => (C.A.hol o).symm (expPolar (t, 1 / 2))) atTop
        (𝓝 ((C.A.hol o).symm 0)) :=
      ((C.hG.smooth_symm o).continuous.tendsto 0).comp nodeFib_tendsto_expPolar
    rw [nodeFib_polar_symm_zero (A := C.A) o] at ht
    obtain ⟨t, ht1, ht2⟩ := ((ht.eventually (hU.mem_nhds hy₀)).and
      (eventually_ge_atTop (C.A.s0 o + 1))).exists
    exact p1ht_dense_neck h o hU (p₀ := (t, 1 / 2)) ht2 ht1
  · exact p1ht_dense_neck h o hU hp hy₀

/-- **An anti-linear form `ζ` with closed zero set vanishes if `R ζ` is represented by zero** for
injective linear maps `R(y)`. -/
theorem p1ht_zero_of_rep {u : T.X.S → S2} {ζ : Form E2 T.X}
    (ha : ∀ y, ζ y ∈ T.X.antiLinearForms jStd (u y) y) (hc : IsClosed {y | ζ y = 0})
    {R : T.X.S → E2 →L[ℝ] E2} (hR : ∀ y v, R y v = 0 → v = 0)
    (hF : ∀ y, F y = (R y).comp (ζ y)) : ζ = 0 := by
  by_contra hne
  have hU : ({y | ζ y = 0}ᶜ : Set T.X.S).Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hE
    exact hne (funext fun y => (eq_univ_iff_forall.1 hE) y)
  obtain ⟨y, hy, v, hv, hz⟩ := p1ht_dense_zero h hc.isOpen_compl hU
  rw [hF] at hz
  exact hy (nodeFib_form_eq_zero jStd (ha y) hv (hR y _ hz))

end Tree

/-! ## 2. The splitting `B` -/

section Split

variable (C : NTChart sphTree2 ntCentre2) {a : ℂ} (ha : a ∈ t4kΛ) (T : P1Bu1Tr E2 a)

lemma p1ht_F3_ne {b : ℝ} (hb : b ≠ 0) : Neck.F3 b ≠ 0 := by
  have h : b ^ 2 + (1 - b) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (1 - b), sq_pos_of_ne_zero hb]
  exact div_ne_zero hb h

/-- Where `b_a ≠ 0` the first component of `B G` vanishes only where `G` does. -/
lemma p1ht_B_inl_zero {G : Form E2 sphere3} {z : S2} (hb : zyB a z ≠ 0) {v : E2}
    (h : T.B G (Sum.inl z) v = 0) : G z v = 0 := by
  by_cases hχ : T.χ z = 1
  · have h1 : T.χ z ≠ 0 := by rw [hχ]; exact one_ne_zero
    rw [T.B_inl_of_eq hχ] at h
    have h2 := congrArg (T.Γ z) h
    have e1 := congrArg (fun K : E2 →L[ℝ] E2 => K (Neck.F3 (zyB a z) • (T.Ki z) (G z v))) (T.hΓ z h1)
    have e2 := congrArg (fun K : E2 →L[ℝ] E2 => K (G z v)) (T.hK z h1)
    rw [map_zero] at h2
    have h3 : Neck.F3 (zyB a z) • (T.Ki z) (G z v) = 0 := e1.symm.trans h2
    have h4 := (smul_eq_zero.1 h3).resolve_left (p1ht_F3_ne hb)
    exact e2.symm.trans ((congrArg (T.K z) h4).trans (map_zero _))
  · rw [T.B_inl_of_ne hχ] at h
    have e2 := congrArg (fun K : E2 →L[ℝ] E2 => K (G z v)) (T.hM z hχ)
    exact e2.symm.trans ((congrArg (T.M z) h).trans (map_zero _))

/-- Where `b_a ∘ I_a = 0` the second component of `B G` is `I_a^* K⁻¹ G`. -/
lemma p1ht_B_inr_zero {G : Form E2 sphere3} {w : S2} (hb : zyB a (t4kI a w) = 0) {v : E2}
    (h : T.B G (Sum.inr w) v = 0) :
    G (t4kI a w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) = 0 := by
  have hχ : T.χ (t4kI a w) = 1 := T.hχ _ (by rw [hb]; exact zero_ne_one)
  have h1 : T.χ (t4kI a w) ≠ 0 := by rw [hχ]; exact one_ne_zero
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v
  have h2 : Neck.F4 (zyB a (t4kI a w)) • (T.Ki (t4kI a w)) (G (t4kI a w) v') = 0 := by
    have e := T.B_inr G w
    rw [p1bu1Cut_inr] at e
    rw [e] at h
    exact h
  rw [hb, show Neck.F4 0 = 1 by simp [Neck.F4], one_smul] at h2
  have e2 := congrArg (fun K : E2 →L[ℝ] E2 => K (G (t4kI a w) v')) (T.hK _ h1)
  exact e2.symm.trans ((congrArg (T.K (t4kI a w)) h2).trans (map_zero _))

/-- The derivative of a diffeomorphism of the sphere is injective. -/
lemma p1ht_diffeo_inj (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (w : S2) {v : E2}
    (hv : v ≠ 0) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N w v : E2) ≠ 0 := fun h => by
  have h1 := mfderiv_comp w (N.symm.mdifferentiable (by simp) (N w)) (N.mdifferentiable (by simp) w)
  have e : (N.symm ∘ N : S2 → S2) = id := funext N.left_inv
  rw [e, mfderiv_id] at h1
  have h2 := congrArg (fun K : E2 →L[ℝ] E2 => K v) h1
  refine hv (h2.trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm (N w)) h).trans ?_))
  exact map_zero _

include ha in
/-- **If `B G` is represented by zero then `G = 0`**, for an anti-linear form `G` with closed zero
set. -/
theorem p1ht_B_zero {G : Form E2 sphere3} {u : S2 → S2}
    (hG : ∀ z : S2, G z ∈ sphere3.antiLinearForms jStd (u z) z) (hc : IsClosed {z : S2 | G z = 0})
    (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (T.B G : Form E2 sphTree2.X) 0) : G = 0 := by
  by_contra hne
  have hU : ({z : S2 | G z = 0}ᶜ).Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hE
    exact hne (funext fun z : S2 => (eq_univ_iff_forall.1 hE) z)
  have hb : Continuous (zyB a : S2 → ℝ) := (t4kG_contMDiff _).continuous
  by_cases hB : ∃ z : S2, G z ≠ 0 ∧ zyB a z ≠ 0
  · obtain ⟨z₀, h1, h2⟩ := hB
    have hV : IsOpen ({z : S2 | G z = 0}ᶜ ∩ {z | zyB a z ≠ 0}) :=
      hc.isOpen_compl.inter (isOpen_ne_fun hb continuous_const)
    obtain ⟨y, ⟨z, hz, rfl⟩, v, hv, h0⟩ := p1ht_dense_zero (T := sphTree2) h
      (Topology.IsOpenEmbedding.inl.isOpenMap _ hV) ⟨Sum.inl z₀, z₀, ⟨h1, h2⟩, rfl⟩
    exact hz.1 (nodeFib_form_eq_zero jStd (hG z) hv (p1ht_B_inl_zero T hz.2 h0))
  · push Not at hB
    obtain ⟨z₀, h1⟩ := hU
    have hV : IsOpen (t4kI a ⁻¹' {z : S2 | G z = 0}ᶜ) :=
      hc.isOpen_compl.preimage (t4kI a).continuous
    obtain ⟨y, ⟨w, hw, rfl⟩, v, hv, h0⟩ := p1ht_dense_zero (T := sphTree2) h
      (Topology.IsOpenEmbedding.inr.isOpenMap _ hV) ⟨Sum.inr (t4kI a z₀), t4kI a z₀, (by
        change t4kI a (t4kI a z₀) ∈ ({z : S2 | G z = 0}ᶜ : Set S2)
        rw [t4kI_invol ha]; exact h1), rfl⟩
    exact hw (nodeFib_form_eq_zero jStd (hG (t4kI a w)) (p1ht_diffeo_inj (t4kI a) w hv)
      (p1ht_B_inr_zero T (hB _ hw) h0))

end Split

end GWMemoir
