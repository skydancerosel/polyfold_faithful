import GWMemoir.P1BunY14
import GWMemoir.P1BunT39

/-!
# The fibre map along a lift: the condition for anti-linear forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.57 (p. 58), Proposition 3.39 (p. 94) and §4 (pp. 101–121), for two
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The representative of a form on a neck sees the value on `∂_s` only.  The domain maps of the lifts
of `GWMemoir.P1ng1Lift` mix `∂_s` and `∂_t`, so a condition as in `GWMemoir.P1byLiftPre`, for all
forms with a given representative, does not hold as we read it: over the necks the value on `∂_t` is
free.  For anti-linear forms it is `-J` times the value on `∂_s`.  The condition is stated here for
anti-linear forms, and the reduction of `GWMemoir.P1BunY14` is proved for it.

* **`p1bx_B_anti`**: the splitting `B` of a form anti-linear along the glued map is anti-linear along
  `(id, e₂)`;
* `P1bxPreN`, `P1bxPreZ`: the conditions over `a ≠ 0` and over `a = 0` for anti-linear forms;
* `P1bxLiftPre NF rb`: near `(0, x₀)` there is a family of fibre maps with these conditions;
* **`p1bx_liftFib_of_pre`**: `P1bxLiftPre NF rb → P1byLiftFib NF rb` for `rb ≤ p1bzRadF NF`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The splitting of an anti-linear form -/

section Anti

variable {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres) (hU : ∀ z : S2, IsUnit (p1bu1M η z))

include ha hU in
/-- `M⁻¹ j = j M⁻¹` where `χ ≠ 1`. -/
lemma p1bx_Mi_J {z : S2} (h : p1bu1Chi z ≠ 1) (v : E2) :
    Ring.inverse (p1bu1M η z) (jStd.J (p1bu1G a η z) v) =
      jStd.J z (Ring.inverse (p1bu1M η z) v) := by
  have hG : p1bu1G a η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
    p1bu1_gl_far isCutoff_stdCutoff ha _ (p1bu1Chi_ht' h).le
  have h1 : ∀ w, p1bu1M η z (Ring.inverse (p1bu1M η z) w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.mul_inverse_cancel _ (hU z))
  have h2 : ∀ w, Ring.inverse (p1bu1M η z) (p1bu1M η z w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.inverse_mul_cancel _ (hU z))
  have h3 : p1bu1M η z (jStd.J z (Ring.inverse (p1bu1M η z) v)) =
      jStd.J (p1NLoc.ex ⟨z, η (Sum.inl z)⟩) (p1bu1M η z (Ring.inverse (p1bu1M η z) v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (Ring.inverse (p1bu1M η z) v))
      (p1NLoc.transport_comp_J jStd z (η (Sum.inl z)))
  rw [h1] at h3
  rw [hG, ← h3, h2]

/-- The splitting of a form anti-linear for `J₀`. -/
lemma p1bx_cut_anti {φ : Form E2 sphere3}
    (hφ : IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) φ) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) (p1bu1Cut a φ) := by
  have h2 := p1bvt_pull_anti (N := p1nsTh 0 a) (p1bu1_holo_Th 0 a) hφ
  have h3 := p1bu1Spl_isAntiOff (s := 0) (a := a) (c0 := (0 : E2)) _ h2
  rw [p1bu1Spl_eq_cut] at h3
  have e : zwPull (p1nseThi 0 a) (zwPull (p1nsTh 0 a) φ) = φ :=
    p1bu1_pull_symm_pull (p1nsTh 0 a) _
  rwa [e] at h3

/-- Anti-linearity for `J₀`, written out. -/
lemma p1bx_anti0 {φ : Form E2 sphere3}
    (h : ∀ (z : S2) (v : E2), p1ncJ0 (φ z v) = -(φ z (jStdMap z v))) :
    IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) φ :=
  fun z _ => (NodalSurface.mem_antiLinearForms _ _).2 (h z)

/-- A form on the first sphere, anti-linear along the identity, extended by `0`. -/
lemma p1bx_antiE {φ : Form E2 sphere3}
    (h : ∀ (z : S2) (v : E2), jStd.J z (φ z v) = -(φ z (jStdMap z v))) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bu1Ext true φ : Form E2 sphTree2.X) := by
  intro x _
  change S2 ⊕ S2 at x
  rcases x with z | w
  · have h1 : φ z ∈ sphere3.antiLinearForms jStd z z := (NodalSurface.mem_antiLinearForms _ _).2 (h z)
    have e : ntCentre2.fold (Sum.inl z : S2 ⊕ S2) = z := ntg4_fold_inl z
    exact (congrArg (fun q : S2 => φ z ∈ sphere3.antiLinearForms jStd q z) e).mpr h1
  · exact Submodule.zero_mem _

/-- **`B g` is anti-linear** along `(id, e₂)` for `g` anti-linear along the glued map. -/
theorem p1bx_B_anti {g : Form E2 sphere3}
    (hg : ∀ z : S2, g z ∈ sphere3.antiLinearForms jStd (p1bu1G a η z) z) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold
      ((p1bu1TrN ha η hU).B g : Form E2 sphTree2.X) := by
  set T := p1bu1TrN ha η hU with hT
  have hg' : ∀ (z : S2) (v : E2), jStd.J (p1bu1G a η z) (g z v) = -(g z (jStdMap z v)) :=
    fun z => (NodalSurface.mem_antiLinearForms _ _).1 (hg z)
  have hR : IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) (T.R₂ g) := by
    refine p1bx_anti0 fun z v => ?_
    have hv : ∀ v : E2, T.R₂ g z v = (1 - (1 - p1bu1Chi z ^ 2) ^ 2) • tangentCoordChange 𝓘(ℝ, E2)
        (p1bu1G a η z) (pt 2 : S2) (p1bu1G a η z) (g z v) := fun v => rfl
    rw [hv, hv]
    by_cases h : p1bu1Chi z = 0
    · rw [h]; norm_num
    · have h1 := p1nc_tcc_j (p1bu1G_source η (a := a) (z := z) (by linarith [p1bu1Chi_ht h])) (g z v)
      have h2 : jStdMap (p1bu1G a η z) (g z v) = -(g z (jStdMap z v)) := hg' z v
      rw [h2, map_neg] at h1
      rw [map_smul, ← h1, smul_neg]
  have hE : IsAntiOff jStd sphTree2.X ntCentre2.fold
      (p1bu1Ext true (zwM (fun z => 1 - T.χ z ^ 2) (T.R₁ g)) : Form E2 sphTree2.X) := by
    refine p1bx_antiE fun z v => ?_
    have hv : ∀ v : E2, zwM (fun z => 1 - T.χ z ^ 2) (T.R₁ g) z v = (1 - p1bu1Chi z ^ 2) •
        (1 - p1bu1Chi z ^ 2) • Ring.inverse (p1bu1M η z) (g z v) := fun v => rfl
    rw [hv, hv]
    by_cases h : p1bu1Chi z = 1
    · rw [h]; norm_num
    · rw [map_smul, map_smul, ← p1bx_Mi_J ha η hU h, hg', map_neg, smul_neg, smul_neg]
  have h1 := p1bvUf_anti (p1bx_cut_anti (a := a) hR)
  rw [← p1bvUf_eq ha η hU] at h1
  exact IsAntiOff.add (X := sphTree2.X) (u := ntCentre2.fold) jStd h1 hE

/-- **`ζ ↦ Pl ζ`** takes forms anti-linear along `u` to forms anti-linear along the glued map. -/
theorem p1bx_Pl_anti (N : HolAutS2) {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η N y) y) (z : S2) :
    p1bz12Pl η N a ζ z ∈ sphere3.antiLinearForms jStd (p1bu1G a η z) z := by
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  set y : S2 := t4kM a z with hy
  have hyz : (t4kM a).symm y = z := (t4kM a).symm_apply_apply z
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) z v with hv'
  have hj : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) z (jStdMap z v) = jStdMap y v' :=
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bu1_holo_M a z)
  have h1 := (NodalSurface.mem_antiLinearForms _ _).1 (hz y) v'
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T (ζ y v')) (p1bz12_Di_J η N (a := a) y)
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [hyz] at h2
  change jStd.J (p1bu1G a η z) (p1bz12Di η N a y (ζ y v')) =
    -(p1bz12Di η N a y (ζ y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) z (jStdMap z v))))
  rw [← h2, hj, ← map_neg]
  exact congrArg _ h1

end Anti

/-! ## 2. The reduction -/

section Red

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

set_option hygiene false in
local notation "EUD" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "QD" => (((ScBanach.const ℂ).prod EUD) 0)
set_option hygiene false in
local notation "ηD" => p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "repN" => IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0)
  (hmono := NF.C.hmono)

/-- **The condition over `a ≠ 0`**: an anti-linear pair `F` represented by `w` goes to a pair `F'` represented by
`w'` with `H_{q'} F' = dg ∘ D^*(H_q F)`, `D = M_f`. -/
def P1bxPreN (c c' f : p1Conf3) (q q' : QD) (w w' : (ntFib NF.C) 0) : Prop :=
  ∀ (ha : q.1 ∈ t4kΛ) (ha' : q'.1 ∈ t4kΛ) (F : Form E2 twoSpheres),
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
    repN (F : Form E2 sphTree2.X) w.1 → ∃ F' : Form E2 twoSpheres,
      repN (F' : Form E2 sphTree2.X) w'.1 ∧
      (p1bu1TrN ha' (ηD q'.2) (p1bu1_hU _)).H F' =
        p1byFwd c c' f q.1 (ηD q.2) ((p1bu1TrN ha (ηD q.2) (p1bu1_hU _)).H F)

/-- **The condition over `a = 0`**: an anti-linear form `F` represented by `w` goes to a form `F'` represented by
`w'` with `𝓛' F' = (μ_Q ⊔ id)^*(𝓛 F)`. -/
def P1bxPreZ (c c' : p1Conf3) (x x' : (EUD) 0) (w w' : (ntFib NF.C) 0) : Prop :=
  ∃ (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2), P1ng1Rel0 D.hA D.hDN c c' x x' Q hQ0 hQ2 ∧
    ∀ F : Form E2 sphTree2.X, IsAntiOff jStd sphTree2.X ntCentre2.fold F → repN F w.1 →
      ∃ F' : Form E2 sphTree2.X, repN F' w'.1 ∧
      ∀ z, (p1byLZ NF c' x' z).comp (F' z) =
        (p1nnDom 0 Q hQ0 hQ2).pullbackForm (fun y => (p1byLZ NF c x y).comp (F y)) z

/-- **The operators along the lifts**: near `(0, x₀)` a family of fibre maps, sc-smooth with its
`[1]`-part, with the conditions `P1bxPreZ` over `a = 0` and `P1bxPreN` over `a ≠ 0`. -/
def P1bxLiftPre (rb : ℝ) : Prop :=
  ∀ (c c' : p1Conf3) (N₂ : Set (EUD 0)) (x₀ x₀' : EUD 0) (h : ℂ × ℂ → ℂ) (z₀ : ℂ) (ρ : ℝ)
    (Z : E2 → ℂ) (v : EUD 0 → E2) (V : Set QD) (F : QD → QD),
    P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff c c' N₂ x₀ x₀' h z₀ ρ Z v V F →
    ‖x₀‖ < rb → ‖x₀'‖ < rb →
    ∃ (G : Set QD) (T : QD → (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0),
      IsOpen G ∧ ((0 : ℂ), x₀) ∈ G ∧ G ⊆ V ∧
      P1BvFib (V := ℂ) (W := EUD) (X := ntFib NF.C) (Y := ntFib NF.C) G T ∧
      ∀ q ∈ G, ∀ w, P1byFix NF q.1 w →
        (q.1 = 0 → P1bxPreZ NF c c' q.2 (F q).2 w (T q w)) ∧
        (q.1 ≠ 0 → P1bxPreN NF c c' (p1nf4Cf h Z (p1nexPar Z v q)) q (F q) w (T q w))

variable {NF}

/-- `𝓛⁻¹ ζ` is anti-linear along `(id, e₂)` for `ζ` anti-linear along the nodal map. -/
lemma p1bx_Ki_anti (c : p1Conf3) {x : (EUD) 0} {ζ : Form E2 sphTree2.X}
    (hz : ∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd (p1nnU0 (hA := D.hA) (hD := D.hDN) c x z) z)
    {Ki : sphTree2.X.S → E2 →L[ℝ] E2}
    (h1 : ∀ z, (p1byLZ NF c x z).comp (Ki z) = ContinuousLinearMap.id ℝ E2)
    (h2 : ∀ z, (Ki z).comp (p1byLZ NF c x z) = ContinuousLinearMap.id ℝ E2) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (fun z => (Ki z).comp (ζ z) : Form E2 sphTree2.X) := by
  intro z _
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have hu : p1nnU0 (hA := D.hA) (hD := D.hDN) c x z =
      (p1MobAut c).φ (NF.C.L.ex ⟨ntCentre2.fold z, ntKEta NF.C (p1gb10ι NF 0 x) z⟩) := by
    have e1 : ntExp ntCentre2 NF.C.L (ntKEta NF.C (p1gb10ι NF 0 x)) =
        p1NPre p1NLoc (ntKEta NF.C (p1gb10ι NF 0 x)) :=
      (ntbg_exp_two NF.C (ntKEta NF.C (p1gb10ι NF 0 x))).trans (by rw [NF.hL])
    have e2 := congrArg (p1MobAut c).φ (congrFun e1 z)
    rw [← p1bz_kEta NF] at e2
    rw [← p1bz_kEta NF]
    exact e2.symm
  have k1 := (NodalSurface.mem_antiLinearForms _ _).1 (hz z) v
  rw [hu] at k1
  have k2 := congrArg (fun T : E2 →L[ℝ] E2 => T (Ki z (ζ z v)))
    (p1bz10_tr_J (p1MobAut c) NF.C.L (ntCentre2.fold z) (ntKEta NF.C (p1gb10ι NF 0 x) z))
  have k3 : ∀ w, p1byLZ NF c x z (Ki z w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (h1 z)
  have k4 : ∀ w, Ki z (p1byLZ NF c x z w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (h2 z)
  have k5 : p1byLZ NF c x z (jStd.J (ntCentre2.fold z) (Ki z (ζ z v))) =
      jStd.J ((p1MobAut c).φ (NF.C.L.ex ⟨ntCentre2.fold z, ntKEta NF.C (p1gb10ι NF 0 x) z⟩))
        (p1byLZ NF c x z (Ki z (ζ z v))) := k2
  rw [k3] at k5
  have k6 := congrArg (Ki z) (k5.trans k1)
  rw [k4, map_neg] at k6
  exact k6

/-- **The relation over `a = 0`.** -/
theorem p1bx_relZ_of_pre {c c' : p1Conf3} {q q' : QD} {w w' : (ntFib NF.C) 0} (ha : q.1 = 0)
    (ha' : q'.1 = 0) (hx : ‖q.2‖ < p1bzRadF NF) (H : P1bxPreZ NF c c' q.2 q'.2 w w') :
    P1byRel NF c c' q w q' w' := by
  refine ⟨fun _ => ⟨ha', ?_⟩, fun h => absurd ha h⟩
  obtain ⟨Q, hQ0, hQ2, hrel, H⟩ := H
  refine ⟨Q, hQ0, hQ2, hrel, fun ζ hζ => ⟨fun z => ?_, fun Ki' h1 h2 => ?_⟩⟩
  · have e : p1nnU0 (hA := D.hA) (hD := D.hDN) c' q'.2 z =
        p1nnU0 (hA := D.hA) (hD := D.hDN) c q.2 ((p1nnDom 0 Q hQ0 hQ2).φ z) := by
      rcases z with z | z
      · exact hrel.1 z
      · exact hrel.2 z
    rw [e]
    exact (p1nnDom 0 Q hQ0 hQ2).pullbackForm_mem jStd (hζ.1 _)
  · have hyr : ‖p1gb10ι NF 0 q.2‖ < p1bzRadF NF := by rw [p1bz_norm]; exact hx
    have Hu := (p1bzRad_spec NF.C NF.hL NF.hs0 hyr).1.unit
    choose Ki hK hK' using fun z => p1bz10_tr (p1MobAut c) NF.C.L (ntCentre2.fold z)
      (ntKEta NF.C (p1gb10ι NF 0 q.2) z) (Hu z)
    obtain ⟨F', hF', e⟩ := H _ (p1bx_Ki_anti c hζ.1 hK hK') (hζ.2 Ki hK hK')
    refine p1bz10_congr (fun z _ => ?_) hF'
    have e1 : (fun y => (p1byLZ NF c q.2 y).comp ((Ki y).comp (ζ y))) = ζ := funext fun y => by
      rw [← ContinuousLinearMap.comp_assoc]
      exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (ζ y)) (hK y)).trans
        (ContinuousLinearMap.id_comp _)
    have e2 := (e z).trans (congrArg
      (fun k : Form E2 sphTree2.X => (p1nnDom 0 Q hQ0 hQ2).pullbackForm k z) e1)
    rw [← e2, ← ContinuousLinearMap.comp_assoc, h2 z, ContinuousLinearMap.id_comp]

/-- **The relation over `a ≠ 0`.** -/
theorem p1bx_relN_of_pre {c c' f : p1Conf3} {q q' : QD} {w w' : (ntFib NF.C) 0} (ha : q.1 ≠ 0)
    (ha0 : q'.1 ≠ 0) (ha2 : ‖q'.1‖ < ntSpA1 NF.C) {p : S2} (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2)
    (hk : p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.1))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c q'.1)))
    (hu : ∀ y, p1nnUSa (hA := D.hA) (hD := D.hDN) c' stdCutoff q'.1 q'.2 (p1nnMu p hp0 hp2 y) =
      p1nnUSa (hA := D.hA) (hD := D.hDN) c stdCutoff q.1 q.2 y)
    (hD : q.1 ∈ t4kΛ → ∀ z, p1nnMu p hp0 hp2 (t4kM q.1 (p1Mob f z)) = t4kM q'.1 z)
    (H : P1bxPreN NF c c' f q q' w w') :
    P1byRel NF c c' q w q' (p1b3Rho NF.C (fun _ => q'.1) 0 w') := by
  refine ⟨fun h => absurd h ha, fun _ => ⟨ha0, p, hp0, hp2, hk, hu, fun ζ hζ => ?_⟩⟩
  obtain ⟨hΛ, hanti, hrep⟩ := hζ
  have hΛ' : q'.1 ∈ t4kΛ := ⟨ha0, ntSpA1_half NF.C ha2⟩
  have hU : ∀ (c : p1Conf3) (q : QD), q.1 ∈ t4kΛ → ∀ y,
      p1bz12U q.1 (ηD q.2) (p1MobAut c) y =
        p1nnUSa (hA := D.hA) (hD := D.hDN) c stdCutoff q.1 q.2 y := fun c q hq y => by
    change p1Mob c (p1NGl stdCutoff q.1 (p1NPre p1NLoc (ηD q.2)) ((t4kM q.1).symm y)) = _
    rw [t4kM_symm_eq hq]
    rfl
  have hu' : ∀ y, p1bz12U q'.1 (ηD q'.2) (p1MobAut c') (p1nnMuD p hp0 hp2 y) =
      p1bz12U q.1 (ηD q.2) (p1MobAut c) y := fun y => by
    rw [hU c' q' hΛ', hU c q hΛ]; exact hu y
  refine ⟨hΛ', fun y => ?_, ?_⟩
  · exact p1by_push_anti (p1nnMuD p hp0 hp2) p1nnMuD_holo hu' hanti y
  · obtain ⟨F', hF', e⟩ := H hΛ hΛ' _ (p1bx_B_anti hΛ _ _ (p1bx_Pl_anti (ηD q.2) (p1MobAut c) hanti)) hrep
    rw [P1Bu1Tr.HB _ hΛ] at e
    have e2 := p1by_fwd_Pl (p1nnMuD p hp0 hp2) (hD hΛ) hu' ζ
    rw [e2, ← e]
    exact p1bz11_BH_rep hΛ' (ηD q'.2) (p1bu1_hU _) NF.C NF.hs0 ha2 hF'

/-- **The fibre statement for the lifts from the operators.** -/
theorem p1bx_liftFib_of_pre {rb : ℝ} (hrb : rb ≤ p1bzRadF NF) (H : P1bxLiftPre NF rb) :
    P1byLiftFib NF rb := by
  intro c c' N₂ x₀ x₀' h z₀ ρ Z v V F L hx hx'
  obtain ⟨G₀, T, hG₀, hm₀, hs₀, hT, HT⟩ := H c c' N₂ x₀ x₀' h z₀ ρ Z v V F L hx hx'
  have hFc := p1by_continuousOn L.smooth
  -- the shrunk neighbourhood
  set r := min (ntA0 NF.C) (ntSpA1 NF.C) with hr
  have hr0 : 0 < r := lt_min (ntA0_pos NF.C) (ntSpA1_pos NF.C)
  set S : Set QD := {q | ‖q.1‖ < r} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  set G : Set QD := (G₀ ∩ (V ∩ F ⁻¹' S)) ∩ {q | ‖q.2‖ < rb} with hG
  have hGo : IsOpen G := (hG₀.inter (hFc.isOpen_inter_preimage L.isOpen hSo)).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hGd : IsScDomain ((ScBanach.const ℂ).prod EUD) G := (relOpen_of_isOpen hGo).isScDomain
  have hGV : G ⊆ V := fun q hq => hq.1.2.1
  have hFG : IsScSmooth G F := IsScSmooth.of_subset hGd hGV L.smooth
  have hF1 : IsScSmooth (F := ScBanach.const ℂ) G fun q => (F q).1 := hFG.fst hGd
  have hlt : ∀ q ∈ G, ‖(F q).1‖ < r := fun q hq => hq.1.2.2
  have hP := p1by_fib_P (W := EUD) (ΦN) hGo hF1 fun q hq =>
    (hlt q hq).trans_le (min_le_left _ _)
  have hTG := hT.mono hGo fun q hq => hq.1.1
  refine ⟨G, fun q => ((ΦN).P (F q).1 0 : (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0).comp (T q),
    ⟨⟨hm₀, L.mem, ?_⟩, hx⟩, hGV, ⟨hGo, hFG, P1BvFib.comp hGo hP hTG, fun q hq w hw => ⟨?_, ?_⟩⟩⟩
  · change ‖(F ((0 : ℂ), x₀)).1‖ < r
    rw [L.base]
    change ‖(0 : ℂ)‖ < r
    rw [norm_zero]; exact hr0
  · exact (ΦN).idem _ ((hlt q hq).trans_le (min_le_left _ _)) _
  · by_cases ha : q.1 = 0
    · have ha' := (L.zero_iff q (hGV hq)).1 ha
      have e : ((ΦN).P (F q).1 0 : (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0) (T q w) = T q w := by
        rw [ha']; exact (ΦN).zero _
      change P1byRel NF c c' q w (F q) (((ΦN).P (F q).1 0 : (ntFib NF.C) 0 →L[ℝ] _) (T q w))
      rw [e]
      exact p1bx_relZ_of_pre ha ha' (hq.2.trans_le hrb) ((HT q hq.1.1 w hw).1 ha)
    · obtain ⟨p, hp0, hp2, hk, hu, hD⟩ := p1by_lift_ne L (hGV hq) ha
      exact p1bx_relN_of_pre ha (fun e => ha ((L.zero_iff q (hGV hq)).2 e))
        ((hlt q hq).trans_le (min_le_right _ _)) hp0 hp2 hk hu hD ((HT q hq.1.1 w hw).2 ha)

end Red

end GWMemoir
