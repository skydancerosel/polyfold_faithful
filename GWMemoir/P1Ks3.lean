import GWMemoir.P1Ks2
import GWMemoir.P1Kh4
import GWMemoir.P1Hq11

/-!
# The complex orientation, read for `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (pp. 8–9), for genus `0`,
three marked points, the target `(S², J)` and the class `[ℙ¹]`.  Let `ψ : (S², jStd) → (S², J)` be
biholomorphic.  The complex structure on the tangent space of the smooth maps `S² → S²` at `v` is
characterized by the evaluations: `(dT_z)(𝒥 η) = J (dT_z η)` for `T_z(v) = v(z)`.

* `p1ksJE J`: the structure `J` of `S²` as a map `ℝ³ × ℝ³ → ℝ³`: `(w, a) ↦ J_w a` for `w ∈ S²` and
  `a` tangent to `S²` at `w`; `p1ksJE_std`: for `jStd` it is `(w, a) ↦ w × a`;
* **`p1ks_ev_comp`**: the chain rule for the evaluations;
* **`p1ks_evJ_iff`**, **`p1ks_cx_iff`**: a structure on `T_xX` is that of the evaluations `T_z` for
  one structure of the target if and only if it is that of the evaluations `F ∘ T_z` for another, if
  `dF` carries the first structure to the second.

The statement on the model of `W → Z` is in `GWMemoir.P1Ks4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.StrongRetr
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

universe u v

/-! ## 1. The structure of the target in `ℝ³` -/

/-- **`J` on `ℝ³`**: `(w, a) ↦ J_w a` for `w ∈ S²` and `a ∈ T_wS²`; in general `w` is replaced by
`w/|w|` and `a` by its tangential part. -/
def p1ksJE (J : AlmostComplexStructure E2 S2) (w a : E3) : E3 :=
  incD (retr w) (J.J (retr w) (retrD (retr w) a))

theorem p1ksJE_incD (J : AlmostComplexStructure E2 S2) (q : S2) (v : E2) :
    p1ksJE J q (incD q v) = incD q (J.J q v) := by
  rw [p1ksJE, retr_coe, retrD_incD]

/-- `g ∘ (·/|·|)` is constant in the radial direction. -/
theorem p1ks_ext_rad {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (q : S2) :
    fderiv ℝ (p1jcExt g) (q : E3) (q : E3) = 0 := by
  have h1 : HasFDerivAt (p1jcExt g) (fderiv ℝ (p1jcExt g) (q : E3)) ((1 : ℝ) • (q : E3)) := by
    rw [one_smul]
    exact ((p1jc_ext_smooth hg q).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t • (q : E3)) ((1 : ℝ) • (q : E3)) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const _
  have h3 := h1.comp_hasDerivAt (1 : ℝ) h2
  rw [one_smul] at h3
  have h4 : p1jcExt g ∘ (fun t : ℝ => t • (q : E3)) =ᶠ[𝓝 1] fun _ => (g q : E3) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    have hq : ‖(q : E3)‖ = 1 := norm_eq_of_mem_sphere q
    have hne : t • (q : E3) ≠ 0 := smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere q)
    have e : retr (t • (q : E3)) = q := by
      rw [retr, dif_pos hne]
      apply Subtype.ext
      change ‖t • (q : E3)‖⁻¹ • t • (q : E3) = q
      rw [norm_smul, hq, mul_one, Real.norm_of_nonneg ht.le, smul_smul, inv_mul_cancel₀ ht.ne',
        one_smul]
    change (g (retr (t • (q : E3))) : E3) = g q
    rw [e]
  exact h3.unique ((hasDerivAt_const (1 : ℝ) (g q : E3)).congr_of_eventuallyEq h4)

/-- `a = a^{tan} + ⟨q, a⟩ q`. -/
theorem p1ks_split (q : S2) (a : E3) :
    incD q (retrD q a) + (inner ℝ (q : E3) a) • (q : E3) = a := by
  have hq : inner ℝ (q : E3) (q : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow]
  have h0 : incD q (retrD q (q : E3)) = 0 := by
    have h1 := p1ks_ext_rad (g := id) contMDiff_id q
    have h2 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (p1jcExt id) (q : E3) ((incD (retr (q : E3))).comp
        (retrD q)) := HasMFDerivAt.comp (q : E3)
      ((contMDiff_coe_sphere (m := ∞) (n := 2) _).mdifferentiableAt (by simp)).hasMFDerivAt
      ((contMDiffAt_retr q).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (p1jcExt id) (q : E3)
        (fderiv ℝ (p1jcExt id) (q : E3)) :=
      ((p1jc_ext_smooth (g := id) contMDiff_id q).differentiableAt
        (by simp)).hasFDerivAt.hasMFDerivAt
    have h4 := congrArg (fun L : E3 →L[ℝ] E3 => L (q : E3)) (hasMFDerivAt_unique h3 h2)
    have h5 : incD (retr (q : E3)) (retrD q (q : E3)) = 0 := h4.symm.trans h1
    rwa [retr_coe] at h5
  have h2 : inner ℝ (q : E3) (a - (inner ℝ (q : E3) a) • (q : E3)) = 0 := by
    rw [inner_sub_right, inner_smul_right, hq, mul_one, sub_self]
  have h3 := incD_retrD_of_perp q h2
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, h0, smul_zero, sub_zero] at h3
  rw [h3, sub_add_cancel]

/-- For `jStd` it is the cross product. -/
theorem p1ksJE_std (q : S2) (a : E3) : p1ksJE jStd q a = crossL (q : E3) a := by
  have h0 : crossL (q : E3) (q : E3) = 0 := by
    rw [crossL_apply, cross_self]; rfl
  conv_rhs => rw [← p1ks_split q a, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, h0,
    smul_zero, add_zero]
  rw [p1ksJE, retr_coe]
  exact p1jc_incD_j q (retrD q a)

theorem p1ks_ext_fderiv {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (q : S2) (a : E3) :
    fderiv ℝ (p1jcExt g) (q : E3) a = incD (g q) (p1jcD g q (retrD q a)) := by
  conv_lhs => rw [← p1ks_split q a, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    p1ks_ext_rad hg, smul_zero, add_zero]
  exact p1jc_ext_fderiv hg q _

/-- **`d(ψ)` carries `J` to `J'` in `ℝ³`**, if `dg ∘ J = J' ∘ dg`. -/
theorem p1ks_ext_J {J J' : AlmostComplexStructure E2 S2} {g : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    (h : ∀ q v, p1jcD g q (J.J q v) = J'.J (g q) (p1jcD g q v)) (q : S2) (a : E3) :
    fderiv ℝ (p1jcExt g) (q : E3) (p1ksJE J q a) =
      p1ksJE J' (g q) (fderiv ℝ (p1jcExt g) (q : E3) a) := by
  rw [p1ks_ext_fderiv hg, p1ks_ext_fderiv hg, p1ksJE_incD, p1ksJE, retr_coe, retrD_incD, h]

/-! ## 2. Evaluations and their structures -/

section Ev

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The sc-derivative of a `C¹` map of finite-dimensional spaces is its derivative. -/
theorem p1ks_sc_fderiv {O : Set V} (hO : IsOpen O) {F : V → V} (hF : ContDiffOn ℝ 1 F O) :
    IsSc1 (E := ScBanach.const V) (F := ScBanach.const V) O F ∧
      ∀ z : (ScBanach.const V) 1, (ScBanach.const V).toBase 1 z ∈ O →
        scDeriv (E := ScBanach.const V) (F := ScBanach.const V) O F z =
          fderiv ℝ F ((ScBanach.const V).toBase 1 z) := by
  have hD : IsScDomain (ScBanach.const V) O :=
    (⟨isPartialQuadrant_univ _, O, hO, (inter_univ O).symm⟩ :
      IsRelOpenInQuadrant (ScBanach.const V) univ O).isScDomain
  have hs : IsSc1 (E := ScBanach.const V) (F := ScBanach.const V) O F :=
    (isSc1_iff_contDiffOn_const hD F).2 hF
  refine ⟨hs, fun z hz => ?_⟩
  have h1 := hs.isSc1With_scDeriv.hasFDerivWithinAt z hz
  have h2 : HasFDerivAt F (fderiv ℝ F ((ScBanach.const V).toBase 1 z))
      ((ScBanach.const V).toBase 1 z) :=
    ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h2.comp z ((ScBanach.const V).toBase 1).hasFDerivAt).hasFDerivWithinAt
    (s := (ScBanach.const V).lvlSet O 1)
  have h4 := (hD.uniqueDiffWithinAt 1 z hz).eq h1 h3
  refine ContinuousLinearMap.ext fun w => ?_
  exact congrArg (fun T : V →L[ℝ] V => T w) h4

/-- **The chain rule**: `d(F ∘ g)(x) = dF(g(x)) ∘ dg(x)`. -/
theorem p1ks_ev_comp {x : X} {p : ChartPoint B x} {g : X → V} {L : ↥p.T → V} (h : P1olEv p g L)
    {F : V → V} (hF : ContDiffAt ℝ 1 F (g x)) :
    P1olEv p (fun y => F (g y)) fun v => fderiv ℝ F (g x) (L v) := by
  obtain ⟨W, hW, hWU, hz, hs, hL⟩ := h
  obtain ⟨O, hO, hxO, hFO⟩ : ∃ O : Set V, IsOpen O ∧ g x ∈ O ∧ ContDiffOn ℝ 1 F O := by
    obtain ⟨N, hN, hFN⟩ := hF.contDiffOn le_rfl (by simp)
    obtain ⟨O, hON, hO, hx⟩ := mem_nhds_iff.1 hN
    exact ⟨O, hO, hx, hFN.mono hON⟩
  obtain ⟨hF1, hFd⟩ := p1ks_sc_fderiv hO hFO
  have hgz : g (p.c.φ.symm (r p.c.R (p.c.φ.model.E.toBase 1 p.z))) = g x := by rw [p1ol_pt_z]
  set G : p.c.φ.model.E 0 → V := fun u => g (p.c.φ.symm (r p.c.R u)) with hG
  have hW' : IsRelOpenInQuadrant p.c.φ.model.E p.c.φ.model.C (W ∩ G ⁻¹' O) :=
    p1ol_relOpen_preimage hW (p1ol_sc1_cont hs) hO
  have hz' : p.z ∈ p.c.φ.model.E.lvlSet (W ∩ G ⁻¹' O) 1 :=
    ⟨hz, by change G (p.c.φ.model.E.toBase 1 p.z) ∈ O; rw [hG]; simp only [hgz]; exact hxO⟩
  have hs' := hs.of_subset (inter_subset_left (s := W) (t := G ⁻¹' O))
  have hm : MapsTo G (W ∩ G ⁻¹' O) O := fun u hu => hu.2
  have hOq : IsRelOpenInQuadrant (ScBanach.const V) univ O :=
    ⟨isPartialQuadrant_univ _, O, hO, (inter_univ O).symm⟩
  have hc := (theorem_1_3_1' hW'.isScDomain hOq.isScDomain hs' hF1 hm).1
  refine ⟨_, hW', inter_subset_left.trans hWU, hz', hc, fun v => ?_⟩
  have h1 := scDeriv_comp_apply' hW' hOq hs' hF1 hm hz' v.1
  have h2 := scDeriv_eq_of_eqOn_relOpen hW' hs' hs subset_rfl inter_subset_left (fun _ _ => rfl) hz'
  have h3 : (ScBanach.const V).toBase 1 (levelMap (F := ScBanach.const V) G 1 p.z) = g x :=
    (hs'.isSc1With_scDeriv.isSc0.toBase_levelMap hz').trans hgz
  have h4 := hFd (levelMap (F := ScBanach.const V) G 1 p.z) (by rw [h3]; exact hxO)
  rw [h3] at h4
  rw [h4, h2] at h1
  change fderiv ℝ F (g x) (L v) = _
  rw [hL v]
  exact h1

variable {S : Type} {j j' : V → V → V} {T T' : S → X → V}

/-- **The structure of the evaluations passes to the evaluations `F ∘ T_z`.** -/
theorem p1ks_evJ {x : X} {p : ChartPoint B x} {JT : ↥p.T →L[ℝ] ↥p.T} {F G : V → V}
    {N : Set X} (hN : IsOpen N) (hx : x ∈ N) (e : ∀ z, ∀ y ∈ N, T' z y = F (T z y))
    (e' : ∀ z, ∀ y ∈ N, T z y = G (T' z y)) (hF : ∀ z, ContDiffAt ℝ 1 F (T z x))
    (hG : ∀ z, ContDiffAt ℝ 1 G (T' z x))
    (hj : ∀ z a, fderiv ℝ F (T z x) (j (T z x) a) = j' (T' z x) (fderiv ℝ F (T z x) a))
    (h : P1zbEvJ j T p JT) : P1zbEvJ j' T' p JT := by
  have key : ∀ z L, P1olEv p (T z) L → P1olEv p (T' z) fun v => fderiv ℝ F (T z x) (L v) :=
    fun z L hL => (p1ks_ev_comp hL (hF z)).congr_of hN hx (e z)
  refine ⟨fun z => ?_, fun w w' hw => h.sep _ _ fun z L hL => ?_, fun z L hL v => ?_⟩
  · obtain ⟨L, hL⟩ := h.ex z
    exact ⟨_, key z L hL⟩
  · have h1 := (p1ks_ev_comp (key z L hL) (hG z)).congr_of hN hx (e' z)
    have h2 := hw z _ (key z L hL)
    have h3 := hL.unique h1
    rw [h3]
    exact congrArg (fderiv ℝ G (T' z x)) h2
  · obtain ⟨L₀, hL₀⟩ := h.ex z
    rw [hL.unique (key z L₀ hL₀)]
    change fderiv ℝ F (T z x) (L₀ (JT v)) = _
    rw [h.isJ z L₀ hL₀, hj]

end Ev

/-! ## 3. Complex orientations for `J` -/

section Cx

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} (hf : B.IsScFredholmSection f)
  (JF : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x}))
  {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)

/-- **The structure of the maps `u` for `jStd` is that of the maps `ψ ∘ u` for `J`**: let
`T_z(y) = o_y(z) ∈ S²` and `T'_z(y) = ψ(o_y(z))` for `y` in an open set around `x`. -/
theorem p1ks_evJ_iff {T T' : S2 → X → E3} {x : X} {p : ChartPoint B x} {JT : ↥p.T →L[ℝ] ↥p.T}
    {N : Set X} (hN : IsOpen N) (hx : x ∈ N)
    (e : ∀ z, ∀ y ∈ N, ∃ q : S2, T z y = q ∧ T' z y = U.ψ q) :
    P1zbEvJ (fun w a => crossL w a) T p JT ↔ P1zbEvJ (p1ksJE J) T' p JT := by
  have hψ : ∀ z, ∀ y ∈ N, T' z y = p1jcExt U.ψ (T z y) := fun z y hy => by
    obtain ⟨q, h1, h2⟩ := e z y hy
    rw [h1, h2, p1jcExt, retr_coe]
  have hψ' : ∀ z, ∀ y ∈ N, T z y = p1jcExt U.ψ.symm (T' z y) := fun z y hy => by
    obtain ⟨q, h1, h2⟩ := e z y hy
    rw [h1, h2, p1jcExt, retr_coe, U.ψ.symm_apply_apply]
  have hF : ∀ z, ContDiffAt ℝ 1 (p1jcExt U.ψ) (T z x) := fun z => by
    obtain ⟨q, h1, h2⟩ := e z x hx
    rw [h1]; exact (p1jc_ext_smooth U.smooth q).of_le (by simp)
  have hG : ∀ z, ContDiffAt ℝ 1 (p1jcExt U.ψ.symm) (T' z x) := fun z => by
    obtain ⟨q, h1, h2⟩ := e z x hx
    rw [h2]; exact (p1jc_ext_smooth U.smooth_symm _).of_le (by simp)
  have hs : ∀ q v, p1jcD U.ψ.symm q (J.J q v) = jStd.J (U.ψ.symm q) (p1jcD U.ψ.symm q v) :=
    fun q v => by
      refine U.D_inj (U.ψ.symm q) ?_
      have h1 := U.holo (U.ψ.symm q) (p1jcD U.ψ.symm q v)
      rw [U.D_symm', U.ψ.apply_symm_apply] at h1
      exact (U.D_symm' q _).trans h1.symm
  constructor
  · refine p1ks_evJ hN hx hψ hψ' hF hG fun z a => ?_
    obtain ⟨q, h1, h2⟩ := e z x hx
    rw [h1, h2, ← p1ksJE_std]
    exact p1ks_ext_J U.smooth (fun q v => U.holo q v) q a
  · refine p1ks_evJ hN hx hψ' hψ hG hF fun z a => ?_
    obtain ⟨q, h1, h2⟩ := e z x hx
    rw [h1, h2, ← p1ksJE_std, p1ks_ext_J U.smooth_symm hs, U.ψ.symm_apply_apply]

/-- **An orientation is the complex one for the evaluations `T_z` and `jStd` if and only if it is
the complex one for the evaluations `ψ ∘ T_z` and `J`**, with the same structure on the fibre. -/
theorem p1ks_cx_iff {T T' : S2 → X → E3} {x : X} {N : Set X} (hN : IsOpen N) (hx : x ∈ N)
    (e : ∀ z, ∀ y ∈ N, ∃ q : S2, T z y = q ∧ T' z y = U.ψ q) (hs : x ∈ PX.smoothSet)
    (o : Orx f hf x hs) : P1zbCx hf (fun w a => crossL w a) T JF x hs o ↔
      P1zbCx hf (p1ksJE J) T' JF x hs o := by
  constructor
  · rintro ⟨JT, hE, h⟩
    exact ⟨JT, (p1ks_evJ_iff U hN hx e).1 hE, h⟩
  · rintro ⟨JT, hE, h⟩
    exact ⟨JT, (p1ks_evJ_iff U hN hx e).2 hE, h⟩

end Cx

end GWMemoir
