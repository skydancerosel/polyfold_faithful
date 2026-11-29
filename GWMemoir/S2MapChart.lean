import GWMemoir.S2SecDeriv
import GWMemoir.S2SecForm

/-!
# The radial local addition of `S²` read in a chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1 (pp. 92–93): the
section `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))` is read in the charts of `Q = S²` at the
centres of the discs.  Here `Q = S²` with the radial local addition `ex(q, v) = (q + v)/‖q + v‖`
(`GWMemoir.ncM_localAddition`) and an almost complex structure `J` of `S²`.  Take `z ∈ S²` and
write `ψ` for the chart of `S²` at `z` (onto `ℝ²`), `q = ψ⁻¹ x` and `T(x) = Γ_{z → q}` for the
change of trivialization.

* `s2Inc z x = ψ⁻¹ x ∈ ℝ³`, smooth, with `D s2Inc(x) = T ι(q) ∘ T(x)` (`fderiv_s2Inc`);
* `s2E z (x, c) = ψ(ex(q, T(x) c))`: the local addition in the chart, read in Euclidean terms
  as `ψ(retr(ι(x) + Dι(x) c))`; it is smooth on the open set `s2Dom z` where the value lies in
  the chart (`contDiffOn_s2E`);
* `s2J z x = J(q)` in the chart at `z`, smooth on `ℝ²`;
* `s2Gam z (x, c)`: the transport `Γ(ex(q, T c), q)` in the chart at `z`, namely
  `complexPart (s2J x) (s2J (s2E (x, c))) (D₂ s2E (x, c))`; **`s2Gam_eq`** identifies it with
  `Γ_{e → z} ∘ Γ(ex(q, T c), q) ∘ T(x)`, `e = ex(q, T c)`, and `s2Gam_zero` gives
  `s2Gam z (x, 0) = id`;
* **`exists_s2Gam_isUnit`**: over a compact set of `x` there is `ε₀ > 0` with `(x, c) ∈ s2Dom z`
  and `s2Gam z (x, c)` invertible for `‖c‖ ≤ ε₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Derivatives read in charts -/

section Charts

lemma s2_mem_target (z : S2) (x : E2) : x ∈ (extChartAt 𝓘(ℝ, E2) z).target := by
  rw [S2_target]; exact mem_univ x

lemma s2_symm_mem_source (z : S2) (x : E2) :
    (extChartAt 𝓘(ℝ, E2) z).symm x ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
  (extChartAt 𝓘(ℝ, E2) z).map_target (s2_mem_target z x)

lemma s2_mdifferentiableAt_symm (z : S2) (x : E2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm x := by
  have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E2)) (s2_mem_target z x)
  rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h

/-- The derivative of the inverse chart is the change of trivialization `Γ_{z → q}` at
`q = ψ⁻¹ x`. -/
lemma s2_mfderiv_symm (z : S2) (x : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm x =
      tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x) := by
  rw [(s2_mdifferentiableAt_symm z x).mfderiv, tangentCoordChange_def,
    (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z x)]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe]
  rfl

/-- The derivative of the chart at `z`, at a point `e` of its source, is `Γ_{e → z}`. -/
lemma s2_mfderiv_chart (z e : S2) (he : e ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) e =
      tangentCoordChange 𝓘(ℝ, E2) e z e := by
  rw [extChartAt_source] at he
  have h := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E2)) he
  rw [← h]
  rfl

lemma s2_mdifferentiableAt_chart (z e : S2) (he : e ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) e :=
  mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at he)

end Charts

/-! ## 2. The inclusion and the local addition in a chart -/

section Inc

/-- The inclusion `S² → ℝ³` read in the chart at `z`. -/
def s2Inc (z : S2) (x : E2) : E3 := ((extChartAt 𝓘(ℝ, E2) z).symm x : E3)

lemma contMDiff_s2_symm (z : S2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm := by
  intro x
  have h := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E2)) (n := ∞) z
  rw [S2_target] at h
  exact (h x (mem_univ x)).contMDiffAt univ_mem

theorem contDiff_s2Inc (z : S2) : ContDiff ℝ ∞ (s2Inc z) := by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (s2Inc z) :=
    (contMDiff_coe_sphere (n := 2)).comp (contMDiff_s2_symm z)
  exact contMDiff_iff_contDiff.1 h

/-- `D s2Inc(x) = T ι(q) ∘ Γ_{z → q}`, `q = ψ⁻¹ x`. -/
theorem fderiv_s2Inc (z : S2) (x : E2) :
    fderiv ℝ (s2Inc z) x = (incD ((extChartAt 𝓘(ℝ, E2) z).symm x)).comp
      (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  have hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)
      ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((Subtype.val : S2 → E3) ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x = _
  rw [mfderiv_comp x hv (s2_mdifferentiableAt_symm z x), s2_mfderiv_symm]
  rfl

/-- The Euclidean lift `ι(x) + Dι(x) c = q + T ι(q)(T(x) c)`. -/
def s2Lift (z : S2) (xc : E2 × E2) : E3 := s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2

lemma s2Lift_eq (z : S2) (xc : E2 × E2) :
    s2Lift z xc = ncM_lift ⟨(extChartAt 𝓘(ℝ, E2) z).symm xc.1,
      tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm xc.1)
        ((extChartAt 𝓘(ℝ, E2) z).symm xc.1) xc.2⟩ := by
  rw [s2Lift, fderiv_s2Inc]
  rfl

lemma s2Lift_ne_zero (z : S2) (xc : E2 × E2) : s2Lift z xc ≠ 0 := by
  rw [s2Lift_eq]; exact ncM_lift_ne_zero _ _

theorem contDiff_s2Lift (z : S2) : ContDiff ℝ ∞ (s2Lift z) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (s2Inc z)) :=
    (contDiff_s2Inc z).fderiv_right (m := ∞) (by simp)
  exact ((contDiff_s2Inc z).comp contDiff_fst).add
    ((hD.comp contDiff_fst).clm_apply contDiff_snd)

/-- The radial local addition at `q = ψ⁻¹ x`, `v = T(x) c`, as a point of `S²`. -/
def s2Ex (z : S2) (xc : E2 × E2) : S2 := retr (s2Lift z xc)

lemma s2Ex_eq (z : S2) (xc : E2 × E2) :
    s2Ex z xc = ncM_ex ⟨(extChartAt 𝓘(ℝ, E2) z).symm xc.1,
      tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm xc.1)
        ((extChartAt 𝓘(ℝ, E2) z).symm xc.1) xc.2⟩ := by
  rw [s2Ex, s2Lift_eq]; rfl

theorem contMDiff_s2Ex (z : S2) : ContMDiff 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (s2Ex z) := fun xc =>
  (ncM_contMDiffAt_retr (s2Lift_ne_zero z xc)).comp xc
    ((contDiff_s2Lift z).contMDiff xc)

lemma s2Ex_zero (z : S2) (x : E2) : s2Ex z (x, 0) = (extChartAt 𝓘(ℝ, E2) z).symm x := by
  rw [s2Ex_eq, map_zero]; exact ncM_ex_zero _

/-- **The local addition in the chart at `z`**: `s2E z (x, c) = ψ(ex(ψ⁻¹ x, T(x) c))`. -/
def s2E (z : S2) (xc : E2 × E2) : E2 := extChartAt 𝓘(ℝ, E2) z (s2Ex z xc)

/-- The open set where the local addition stays in the chart at `z`. -/
def s2Dom (z : S2) : Set (E2 × E2) := s2Ex z ⁻¹' (extChartAt 𝓘(ℝ, E2) z).source

lemma isOpen_s2Dom (z : S2) : IsOpen (s2Dom z) :=
  (isOpen_extChartAt_source z).preimage (contMDiff_s2Ex z).continuous

lemma zero_mem_s2Dom (z : S2) (x : E2) : (x, (0 : E2)) ∈ s2Dom z := by
  change s2Ex z (x, 0) ∈ (extChartAt 𝓘(ℝ, E2) z).source
  rw [s2Ex_zero]; exact s2_symm_mem_source z x

theorem contDiffOn_s2E (z : S2) : ContDiffOn ℝ ∞ (s2E z) (s2Dom z) := by
  have h := (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := z)).comp
    (contMDiff_s2Ex z).contMDiffOn (s := s2Dom z) fun xc hxc => by
      rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hxc
  exact contMDiffOn_iff_contDiffOn.1 h

lemma s2E_zero (z : S2) (x : E2) : s2E z (x, 0) = x := by
  rw [s2E, s2Ex_zero, (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z x)]

lemma s2E_symm (z : S2) {xc : E2 × E2} (h : xc ∈ s2Dom z) :
    (extChartAt 𝓘(ℝ, E2) z).symm (s2E z xc) = s2Ex z xc :=
  (extChartAt 𝓘(ℝ, E2) z).left_inv h

end Inc

/-! ## 3. The fibre derivative of the local addition in a chart -/

section D2

/-- The fibre derivative `D₂ s2E (x, c)`. -/
def s2D2 (z : S2) (xc : E2 × E2) : E2 →L[ℝ] E2 :=
  (fderiv ℝ (s2E z) xc).comp (ContinuousLinearMap.inr ℝ E2 E2)

/-- The base derivative `D₁ s2E (x, c)`. -/
def s2D1 (z : S2) (xc : E2 × E2) : E2 →L[ℝ] E2 :=
  (fderiv ℝ (s2E z) xc).comp (ContinuousLinearMap.inl ℝ E2 E2)

theorem contDiffOn_fderiv_s2E (z : S2) :
    ContDiffOn ℝ ∞ (fun xc => fderiv ℝ (s2E z) xc) (s2Dom z) :=
  (contDiffOn_s2E z).fderiv_of_isOpen (isOpen_s2Dom z) (by simp)

theorem contDiffOn_s2D2 (z : S2) : ContDiffOn ℝ ∞ (s2D2 z) (s2Dom z) :=
  (contDiffOn_fderiv_s2E z).clm_comp contDiffOn_const

theorem contDiffOn_s2D1 (z : S2) : ContDiffOn ℝ ∞ (s2D1 z) (s2Dom z) :=
  (contDiffOn_fderiv_s2E z).clm_comp contDiffOn_const

lemma differentiableAt_s2E (z : S2) {xc : E2 × E2} (h : xc ∈ s2Dom z) :
    DifferentiableAt ℝ (s2E z) xc :=
  ((contDiffOn_s2E z).contDiffAt ((isOpen_s2Dom z).mem_nhds h)).differentiableAt (by simp)

/-- `D₂ s2E (x, c)` is the derivative of `c ↦ s2E (x, c)`. -/
lemma s2D2_eq_fderiv (z : S2) {xc : E2 × E2} (h : xc ∈ s2Dom z) :
    s2D2 z xc = fderiv ℝ (fun c => s2E z (xc.1, c)) xc.2 := by
  have h1 := hasFDerivAt_prodMk_right (𝕜 := ℝ) xc.1 xc.2
  have h2 : HasFDerivAt (s2E z) (fderiv ℝ (s2E z) xc) (xc.1, xc.2) :=
    (differentiableAt_s2E z h).hasFDerivAt
  exact ((h2.comp xc.2 h1).fderiv).symm

/-- **The fibre derivative in the chart**: for `(x, c) ∈ s2Dom z`, with `q = ψ⁻¹ x`,
`T = Γ_{z → q}` and `e = ex(q, T c)`, `D₂ s2E (x, c) = Γ_{e → z} ∘ d(ex_q)(T c) ∘ T`. -/
theorem s2D2_eq (z : S2) {xc : E2 × E2} (h : xc ∈ s2Dom z) :
    s2D2 z xc = (tangentCoordChange 𝓘(ℝ, E2) (s2Ex z xc) z (s2Ex z xc)).comp
      ((ncM_localAddition.dex ((extChartAt 𝓘(ℝ, E2) z).symm xc.1)
        (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm xc.1)
          ((extChartAt 𝓘(ℝ, E2) z).symm xc.1) xc.2)).comp
        (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm xc.1)
          ((extChartAt 𝓘(ℝ, E2) z).symm xc.1))) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm xc.1
  set T := tangentCoordChange 𝓘(ℝ, E2) z q q
  have hg : ∀ c : E2, s2Lift z (xc.1, c) = (q : E3) + incD q (T c) := fun c => by
    rw [s2Lift_eq]; rfl
  have hD : HasFDerivAt (fun c : E2 => s2Lift z (xc.1, c)) ((incD q).comp T) xc.2 := by
    have e : (fun c : E2 => s2Lift z (xc.1, c)) = fun c => (q : E3) + ((incD q).comp T) c :=
      funext hg
    rw [e]
    exact ((incD q).comp T).hasFDerivAt.const_add _
  have hne : s2Lift z (xc.1, xc.2) ≠ 0 := s2Lift_ne_zero z _
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (s2Lift z (xc.1, xc.2)) :=
    (ncM_contMDiffAt_retr hne).mdifferentiableAt (by simp)
  have he : s2Ex z xc ∈ (extChartAt 𝓘(ℝ, E2) z).source := h
  have hc := s2_mdifferentiableAt_chart z _ he
  have hxc : (xc.1, xc.2) = xc := Prod.mk.eta
  -- the derivative of `c ↦ s2E (x, c)`
  have hs : fderiv ℝ (fun c => s2E z (xc.1, c)) xc.2 =
      (tangentCoordChange 𝓘(ℝ, E2) (s2Ex z xc) z (s2Ex z xc)).comp
        ((mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (s2Lift z xc)).comp ((incD q).comp T)) := by
    rw [← mfderiv_eq_fderiv]
    have hrc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun c => s2Ex z (xc.1, c)) xc.2 :=
      hr.comp xc.2 hD.differentiableAt.mdifferentiableAt
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (extChartAt 𝓘(ℝ, E2) z ∘ fun c => s2Ex z (xc.1, c)) xc.2 = _
    rw [mfderiv_comp xc.2 (by rw [hxc]; exact hc) hrc, hxc, s2_mfderiv_chart z _ he]
    congr 1
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (retr ∘ fun c => s2Lift z (xc.1, c)) xc.2 = _
    rw [mfderiv_comp xc.2 hr hD.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hD.fderiv, hxc]
    ext v; rfl
  -- the derivative of `ex_q` at `T c`
  have hq : ncM_localAddition.dex q (T xc.2) =
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (s2Lift z xc)).comp (incD q) := by
    have hl : HasFDerivAt (fun w : E2 => (q : E3) + incD q w) (incD q) (T xc.2) :=
      (incD q).hasFDerivAt.const_add _
    have e1 : (q : E3) + incD q (T xc.2) = s2Lift z xc := by rw [← hg, hxc]
    have hr' : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr ((q : E3) + incD q (T xc.2)) := by
      rw [e1, ← hxc]; exact hr
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (retr ∘ fun w : E2 => (q : E3) + incD q w) (T xc.2) = _
    rw [mfderiv_comp (T xc.2) hr' hl.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hl.fderiv, e1]
    ext v; rfl
  rw [s2D2_eq_fderiv z h, hs, hq]
  rfl

end D2

/-! ## 4. The almost complex structure and the transport in a chart -/

section Gam

variable (J : AlmostComplexStructure E2 S2)

/-- `J(ψ⁻¹ x)` read in the chart at `z`. -/
def s2J (z : S2) (x : E2) : E2 →L[ℝ] E2 := qJMat J z ((extChartAt 𝓘(ℝ, E2) z).symm x)

theorem contDiff_s2J (z : S2) : ContDiff ℝ ∞ (s2J J z) := by
  rw [← contMDiff_iff_contDiff]
  intro x
  exact (contMDiffAt_qJMat J (s2_symm_mem_source z x)).comp x (contMDiff_s2_symm z x)

/-- **The transport in the chart at `z`**:
`complexPart (J̃(x)) (J̃(s2E (x, c))) (D₂ s2E (x, c))`. -/
def s2Gam (z : S2) (xc : E2 × E2) : E2 →L[ℝ] E2 :=
  complexPart (s2J J z xc.1) (s2J J z (s2E z xc)) (s2D2 z xc)

theorem contDiffOn_s2Gam (z : S2) : ContDiffOn ℝ ∞ (s2Gam J z) (s2Dom z) := by
  have h0 : ContDiffOn ℝ ∞ (fun xc : E2 × E2 => s2J J z xc.1) (s2Dom z) :=
    ((contDiff_s2J J z).comp contDiff_fst).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun xc => s2J J z (s2E z xc)) (s2Dom z) :=
    (contDiff_s2J J z).comp_contDiffOn (contDiffOn_s2E z)
  exact ((contDiffOn_s2D2 z).sub ((h1.clm_comp (contDiffOn_s2D2 z)).clm_comp h0)).const_smul _

/-- `complexPart` commutes with conjugation. -/
lemma complexPart_conj {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A A' B B' J₀ J₁ L : F →L[ℝ] F} (hA : ∀ w, A' (A w) = w) (hB : ∀ w, B' (B w) = w) :
    complexPart (A ∘L J₀ ∘L A') (B ∘L J₁ ∘L B') (B ∘L L ∘L A') =
      B ∘L complexPart J₀ J₁ L ∘L A' := by
  ext v
  simp only [complexPart, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    _root_.sub_apply, hA, hB, map_smul, map_sub]

lemma s2_tcc_inv (z y : S2) (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) z y y (tangentCoordChange 𝓘(ℝ, E2) y z y w) = w := by
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
    tangentCoordChange_self (mem_extChartAt_source y)]

lemma s2_tcc_inv' (z y : S2) (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) y z y (tangentCoordChange 𝓘(ℝ, E2) z y y w) = w := by
  rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩,
    tangentCoordChange_self hy]

/-- **The transport read in the chart**: for `(x, c) ∈ s2Dom z`, with `q = ψ⁻¹ x`,
`T = Γ_{z → q}` and `e = ex(q, T c)`, `s2Gam z (x, c) = Γ_{e → z} ∘ Γ(ex(q, T c), q) ∘ T`. -/
theorem s2Gam_eq (z : S2) {xc : E2 × E2} (h : xc ∈ s2Dom z) :
    s2Gam J z xc = (tangentCoordChange 𝓘(ℝ, E2) (s2Ex z xc) z (s2Ex z xc)).comp
      ((ncM_localAddition.transport J ((extChartAt 𝓘(ℝ, E2) z).symm xc.1)
        (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm xc.1)
          ((extChartAt 𝓘(ℝ, E2) z).symm xc.1) xc.2)).comp
        (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm xc.1)
          ((extChartAt 𝓘(ℝ, E2) z).symm xc.1))) := by
  have he : s2Ex z xc ∈ (extChartAt 𝓘(ℝ, E2) z).source := h
  rw [s2Gam, s2D2_eq z h, s2J, s2J, s2E_symm z h, qJMat, qJMat]
  rw [complexPart_conj (s2_tcc_inv z _ (s2_symm_mem_source z xc.1)) (s2_tcc_inv z _ he)]
  congr 2
  rw [s2Ex_eq]
  rfl

/-- **`s2Gam z (x, 0) = id`.** -/
theorem s2Gam_zero (z : S2) (x : E2) :
    s2Gam J z (x, 0) = ContinuousLinearMap.id ℝ E2 := by
  rw [s2Gam_eq J z (zero_mem_s2Dom z x)]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, map_zero]
  have h0 : ncM_localAddition.transport J ((extChartAt 𝓘(ℝ, E2) z).symm x) (0 : E2) =
      ContinuousLinearMap.id ℝ E2 := ncM_localAddition.transport_zero J _
  rw [h0, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, s2Ex_zero]
  exact s2_tcc_inv' z _ (s2_symm_mem_source z x) w

/-- **Uniform invertibility near the zero section**: over a compact set `K` of the chart there is
`ε₀ > 0` such that `(x, c) ∈ s2Dom z` and `s2Gam z (x, c)` is invertible for `x ∈ K`,
`‖c‖ ≤ ε₀`. -/
theorem exists_s2Gam_isUnit (z : S2) {K : Set E2} (hK : IsCompact K) :
    ∃ ε₀ > 0, ∀ x ∈ K, ∀ c : E2, ‖c‖ ≤ ε₀ → (x, c) ∈ s2Dom z ∧ IsUnit (s2Gam J z (x, c)) := by
  set W := s2Dom z ∩ s2Gam J z ⁻¹' {L | IsUnit L}
  have hW : IsOpen W :=
    (contDiffOn_s2Gam J z).continuousOn.isOpen_inter_preimage (isOpen_s2Dom z) Units.isOpen
  have hKW : K ×ˢ ({0} : Set E2) ⊆ W := by
    rintro ⟨x, c⟩ ⟨-, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    refine ⟨zero_mem_s2Dom z x, ?_⟩
    change IsUnit (s2Gam J z (x, 0))
    rw [s2Gam_zero]; exact isUnit_one
  obtain ⟨δ, hδ, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hW hKW
  refine ⟨δ, hδ, fun x hx c hc => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, c) (x, 0) δ _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le hδ.le hc

end Gam

end GWMemoir
