import GWMemoir.P1Kt2
import GWMemoir.P1Hs1
import GWMemoir.P1Hf3

/-!
# Smooth centres, twists, and the levels of the block space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3),
Theorem 1.7 and §3.1 (p. 66), for `Q = S²`.

* **`p1kt_reg_of_smooth`**: a smooth map of a noded surface to `S²` is of class `(k, δ)` for every
  `k ≥ 3` and `0 ≤ δ < 2π`;
* **`p1kt_act_iff`**: a twist by a smooth family of Möbius maps which is constant near the nodal
  points preserves and reflects the class `(k, δ)`;
* **`p1kt_lvl_iff`**: a tuple of blocks representing `ξ` lies in level `m` of the block space if and
  only if all representatives of `ξ` lie in `H^{3+m,δ_m}(ℝ × S¹)`;
* **`p1kt_sm_iff`**: for the local addition `ncM_localAddition` of the smooth stratum and a smooth
  centre `u` on `S²`, the map `ex(u, η)` is of class `H^k_loc` if and only if the representatives of
  `η` lie in `H^{k,δ}(ℝ × S¹)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "β" => Real.smoothTransition

variable {K : ℕ} (hK : 3 ≤ K)

/-! ## 1. Smooth maps -/

section Smooth

variable {m : ℕ} {X : NodalSurface m}

/-- A smooth function near `0 ∈ ℂ` agrees near `0` with a smooth function on `ℂ`. -/
lemma p1kt_ext_zero {f : ℂ → E2} {O : Set ℂ} (hO : IsOpen O) (h0 : (0 : ℂ) ∈ O)
    (hf : ∀ z ∈ O, ContDiffAt ℝ ∞ f z) :
    ∃ F : ℂ → E2, ContDiff ℝ ∞ F ∧ ∀ᶠ z in 𝓝 (0 : ℂ), F z = f z := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO 0 h0
  let χ : ContDiffBump (0 : ℂ) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  refine ⟨fun z => χ z • f z, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · by_cases hz : z ∈ Metric.ball (0 : ℂ) ε
    · exact χ.contDiffAt.smul (hf z (hb hz))
    · refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
      have hz' : z ∈ (Metric.closedBall (0 : ℂ) (ε / 2))ᶜ := fun h => hz
        (Metric.closedBall_subset_ball (by linarith) h)
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz'] with y hy
      rw [χ.zero_of_le_dist (not_le.1 fun h => hy (Metric.mem_closedBall.2 h)).le, zero_smul]
  · filter_upwards [χ.eventuallyEq_one] with z hz
    rw [hz]; exact one_smul ℝ _

include hK in
/-- **Smooth maps are of class `(k, δ)`** for `k ≥ 3` and `0 ≤ δ < 2π`, on a noded surface with a
holomorphic chart at each nodal point (such charts are part of every `SectionAtlas`, see
`GWMemoir.p1kt_atlas_chart`). -/
theorem p1kt_reg_of_smooth (hhol : ∀ x ∈ X.nodalPts, ∃ φ, X.IsHolChart φ x) {u : X.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {δ : ℝ}
    (h0 : 0 ≤ δ) (hδ : δ < 2 * Real.pi) : P1jcReg X K δ u := by
  have hco : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere (n := 2)
  refine ⟨hu.continuous, fun p hp x hx => ?_, fun x _ => p1kt_isHlocNear_of_coe hK
    hu.continuous.continuousAt (p1kt_sobInvHloc_of_smooth hK isOpen_univ (mem_univ _)
      fun y _ => (hco (u y)).comp y (hu y))⟩
  obtain ⟨φ, hφ⟩ := hhol x ⟨p, hp, hx⟩
  have hφs := p1jc_holChart hφ
  set ψ := extChartAt 𝓘(ℝ, E2) (u x) with hψ
  have ht0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have h00 : φ.symm 0 = x := by rw [← hφ.2.1, φ.left_inv hφ.1]
  set f : ℂ → E2 := fun z => ψ (u (φ.symm z)) with hf
  set O : Set ℂ := φ.target ∩ (fun z => u (φ.symm z)) ⁻¹' ψ.source with hO
  have hOo : IsOpen O := (hu.continuous.comp_continuousOn φ.continuousOn_symm).isOpen_inter_preimage
    φ.open_target (isOpen_extChartAt_source _)
  have h0O : (0 : ℂ) ∈ O := ⟨ht0, by rw [mem_preimage, h00]; exact mem_extChartAt_source _⟩
  obtain ⟨F, hF, hFe⟩ := p1kt_ext_zero hOo h0O (f := f) fun z hz =>
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := ψ) z
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hz.2))
      ((hu _).comp z (hφs.smooth_symm z hz.1)))
  have hF0 : F 0 = f 0 := hFe.self_of_nhds
  obtain ⟨s₁, hs₁⟩ := AreaR.areaR_exists_s_mem hFe
  have h1 : P1WiEnd K δ fun p => F (expPolar p) - F 0 := by
    refine p1wi_end_of h0 (s₀ := 0) (fun p _ => ?_) (fun s t _ => by rw [expPolar_add_one])
      fun ℓ => ?_
    · exact ((hF.continuous.comp continuous_expPolar).sub continuous_const).continuousAt
    · simpa using nodeSec_memH_neck hF ℓ K hδ
  refine p1kt_isClassNear_of_end hK hu.continuous hφ (mem_extChartAt_source _)
    (h1.congr (s₁ := s₁) fun p hp => ?_)
  have h2 : F (expPolar p) = f (expPolar p) := hs₁ p hp
  rw [h2, hF0]
  change ψ (u (φ.symm (expPolar p))) - ψ (u (φ.symm 0)) = _
  rw [h00]; rfl

/-- An atlas has a holomorphic chart at every nodal point. -/
lemma p1kt_atlas_chart {u₀ : X.S → S2} (A : SectionAtlas (E := E2) X u₀) :
    ∀ x ∈ X.nodalPts, ∃ φ, X.IsHolChart φ x := by
  rintro x ⟨p, hp, hx⟩
  obtain ⟨j, rfl⟩ := A.nodal_node p hp x hx
  exact ⟨_, A.isHol j⟩

end Smooth

/-! ## 2. Twists -/

section Twist

variable {m : ℕ} {X : NodalSurface m}

include hK in
/-- **The class `H^k_loc` is preserved by a smooth family of Möbius maps.** -/
theorem p1kt_mob_hloc {c : X.S → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) {w : X.S → S2}
    (hw : Continuous w) {x : X.S} (h : X.IsHlocNear (E := E2) K w x) :
    X.IsHlocNear (E := E2) K (fun y => p1Mob (c y) (w y)) x := by
  have hcw : Continuous fun y => p1Mob (c y) (w y) := by
    have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun y => ((c y, w y) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp (hc.continuous.prodMk hw)
    exact h1
  refine p1jc_isHlocNear_of hcw.continuousAt ?_
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  set ψ := extChartAt 𝓘(ℝ, E2) (w x) with hψ
  set ψ' := extChartAt 𝓘(ℝ, E2) (p1Mob (c x) (w x)) with hψ'
  have hs := p1jc_sobInvHloc hw h
  have hk : SobInvHloc K (fun y => κ y) x :=
    p1kt_sobInvHloc_of_smooth hK (isOpen_extChartAt_source x) (mem_extChartAt_source x) fun y hy =>
      contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hy)
  have hp := p1kt_sobInvHloc_pair hk hs
  -- the smooth map of the pair
  set Q : E2 × E2 → S2 := fun z => p1Mob (c (κ.symm z.1)) (ψ.symm z.2) with hQ
  have hQs : ∀ z : E2 × E2, z.1 ∈ κ.target → ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ Q z := by
    intro z hz
    have hf : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (Prod.fst : E2 × E2 → E2) z :=
      contMDiffAt_iff_contDiffAt.2 contDiffAt_fst
    have hg : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (Prod.snd : E2 × E2 → E2) z :=
      contMDiffAt_iff_contDiffAt.2 contDiffAt_snd
    have h1 : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (fun z : E2 × E2 => κ.symm z.1) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz)) hf
    have h2 : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (fun z : E2 × E2 => ψ.symm z.2) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z ((contMDiffOn_extChartAt_symm (w x)).contMDiffAt
        (by rw [S2_target]; exact univ_mem)) hg
    exact p1hd_mob_smoothAt (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z (hc _) h1) h2
  have hTo : IsOpen (κ.target ×ˢ (univ : Set E2)) :=
    (isOpen_extChartAt_target x).prod isOpen_univ
  have hUo : IsOpen ((κ.target ×ˢ (univ : Set E2)) ∩ Q ⁻¹' ψ'.source) :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (hQs z hz.1).continuousAt.continuousWithinAt)
      hTo (isOpen_extChartAt_source _)
  have e0 : ∀ y ∈ κ.source, w y ∈ ψ.source → Q (κ y, ψ (w y)) = p1Mob (c y) (w y) :=
    fun y hy hy' => by
      simp only [hQ]
      rw [κ.left_inv hy, ψ.left_inv hy']
  have hx0 : Q (κ x, ψ (w x)) = p1Mob (c x) (w x) :=
    e0 x (mem_extChartAt_source x) (mem_extChartAt_source _)
  have h1 := p1kt_sobInvHloc_smooth_comp hK hp hUo (T := fun z => ψ' (Q z))
    ⟨⟨mem_extChartAt_target x, mem_univ _⟩, by
      rw [mem_preimage]; rw [hx0]; exact mem_extChartAt_source _⟩
    fun z hz => contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hz.2))
      (hQs z hz.1.1))
  refine p1kt_sobInvHloc_congr h1 ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x,
    hw.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (w x))]
    with y hy hy'
  exact congrArg ψ' (e0 y hy hy')

include hK in
/-- **The class `(k, δ)` at a nodal point is preserved by a family of Möbius maps which is constant
near the point.** -/
theorem p1kt_mob_class {δ : ℝ} (hδ : 0 ≤ δ) {c : X.S → p1Conf3} {w : X.S → S2}
    (hw : Continuous w) {x : X.S} (h : X.IsClassNear (E := E2) K δ w x) {c₀ : p1Conf3}
    (hc : ∀ᶠ y in 𝓝 x, c y = c₀) :
    X.IsClassNear (E := E2) K δ (fun y => p1Mob (c y) (w y)) x := by
  have hs := contMDiff_p1Mob_left c₀
  refine p1hf_isClassNear_congr hδ (hs.continuous.comp hw)
    (p1jc_isClassNear_comp hK hδ hs hw h) ?_
  filter_upwards [hc] with y hy
  rw [hy]; rfl

include hK in
/-- A twist preserves the class `(k, δ)`. -/
theorem p1kt_act_reg {δ : ℝ} (hδ : 0 ≤ δ) (A : P1hdTw X) {w : X.S → S2} (h : P1jcReg X K δ w) :
    P1jcReg X K δ (A.act w) :=
  ⟨A.act_continuous h.continuous, fun p hp x hx => by
      obtain ⟨c₀, h0⟩ := A.const p hp
      exact p1kt_mob_class hK hδ h.continuous (h.nodal p hp x hx) (h0 x hx),
    fun x hx => p1kt_mob_hloc hK A.smooth h.continuous (h.regular x hx)⟩

include hK in
/-- **A twist preserves and reflects the class `(k, δ)`.** -/
theorem p1kt_act_iff {δ : ℝ} (hδ : 0 ≤ δ) (A : P1hdTw X) {w : X.S → S2} :
    P1jcReg X K δ (A.act w) ↔ P1jcReg X K δ w := by
  refine ⟨fun h => ?_, p1kt_act_reg hK hδ A⟩
  have h1 := p1kt_act_reg hK hδ A.inv h
  rwa [A.inv_act_act] at h1

end Twist

/-! ## 3. The levels of the block space -/

section Levels

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma p1kt_disc_toBase (n : ℕ) (w : (blocks A δ h0 hmono) n)
    (ik : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    ((blocks A δ h0 hmono).toBase n w).1 ik = (Neck.scCyl δ h0 hmono).toBase n (w.1 ik) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => Neck.scCyl δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylC δ h0 hmono) n w
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => (Neck.scCyl δ h0 hmono).toScScale) n w.1
  change (((finPiSc _).prod (finPiSc _)).toBase n w).1 ik = _
  rw [e1]
  exact congrFun e2 ik

lemma p1kt_neck_toBase (n : ℕ) (w : (blocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E2)) :
    ((blocks A δ h0 hmono).toBase n w).2 jk =
      ((w.2 jk).1, (Neck.scCyl δ h0 hmono).toBase n (w.2 jk).2) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => Neck.scCyl δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylC δ h0 hmono) n w
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => (Neck.scCylC δ h0 hmono).toScScale) n w.2
  have e3 : ((blocks A δ h0 hmono).toBase n w).2 jk =
      (Neck.scCylC δ h0 hmono).toBase n (w.2 jk) := by
    change (((finPiSc _).prod (finPiSc _)).toBase n w).2 jk = _
    rw [e1]
    exact congrFun e2 jk
  rw [e3]
  refine (ScBanach.prod_toBase (ScBanach.const ℝ) (Neck.scCyl δ h0 hmono) n (w.2 jk)).trans ?_
  rw [ScBanach.const_toBase]

/-- An element of `H^{3,δ₀}` whose function lies in `H^{3+n,δ_n}` comes from level `n`. -/
lemma p1kt_cyl_lift (n : ℕ) {a : (Neck.scCyl δ h0 hmono) 0} {f : ℝ × ℝ → ℝ}
    (ha : (H.val (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0) a : ℝ × ℝ → ℝ) =ᵐ[cyl] f) (h : P1WiH (3 + n) (δ n) f) :
    ∃ b : (Neck.scCyl δ h0 hmono) n, (Neck.scCyl δ h0 hmono).toBase n b = a := by
  obtain ⟨hδ, b, hb⟩ := h
  have h1 : H.val (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0) ((Neck.scCyl δ h0 hmono).toBase n b) =
      H.val (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0) a :=
    (Neck.val_toBase δ h0 hmono n b).trans (Lp.ext (hb.trans ha.symm))
  exact ⟨b, Subtype.ext h1⟩

/-- **The levels of the block space**: a tuple of blocks `v` which represents `ξ` comes from level
`n` if and only if all representatives of `ξ` lie in `H^{3+n,δ_n}(ℝ × S¹)`. -/
theorem p1kt_lvl_iff (n : ℕ) {ξ : Section E2 X} {v : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v) :
    v ∈ range ((blocks A δ h0 hmono).toBase n) ↔ P1ktBlk A (3 + n) (δ n) ξ := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun i k => ⟨Neck.δ_nonneg δ h0 hmono n, w.1 (i, k), ?_⟩,
      fun j k => ⟨Neck.δ_nonneg δ h0 hmono n, (w.2 (j, k)).2, ?_⟩⟩
    · have h1 := hr.1 i k
      rw [discBlock, p1kt_disc_toBase] at h1
      rwa [← Neck.val_toBase δ h0 hmono n (w.1 (i, k))]
    · have h1 := (hr.2 j k).2
      rw [neckBlock, p1kt_neck_toBase] at h1
      rwa [← Neck.val_toBase δ h0 hmono n (w.2 (j, k)).2]
  · intro h
    choose f hf using fun ik : Fin A.nd × Fin (Module.finrank ℝ E2) =>
      p1kt_cyl_lift n (a := v.1 ik) (hr.1 ik.1 ik.2) (h.1 ik.1 ik.2)
    choose g hg using fun jk : Fin A.nn × Fin (Module.finrank ℝ E2) =>
      p1kt_cyl_lift n (a := (v.2 jk).2) (hr.2 jk.1 jk.2).2 (h.2 jk.1 jk.2)
    refine ⟨(f, fun jk => ((v.2 jk).1, g jk)), Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)⟩
    · exact (p1kt_disc_toBase n _ ik).trans (hf ik)
    · exact (p1kt_neck_toBase n _ jk).trans (Prod.ext rfl (hg jk))

end Levels

end GWMemoir
