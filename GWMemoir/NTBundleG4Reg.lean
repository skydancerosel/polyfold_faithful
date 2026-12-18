import GWMemoir.NTBundleG3Tree
import GWMemoir.NTObjCoreArea
import GWMemoir.NcSmoothPtsChart
import GWMemoir.SaGoodLoc
import GWMemoir.CompletenessNodes

/-!
# The section of a smooth point of `E_c` is smooth off the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68, the
scale `H^{3+m,δ_m}_c` and `E_c`) and Proposition 4.23 (p. 118), for the charts
`C : NTChart T c` on a tree of spheres.

Let `x` be a smooth point of `E_c` (`x ∈ (ntEuSc C).smooth`: `x` lies on every level) and
`η = η_x` its section.  Every disc block and every neck block of `x` lies in
`⋂_m H^{3+m,δ_m}(ℝ × S¹)`, so it has a continuous representative which is `C^∞` on the open
strip (`ncSP_exists_smooth_rep`); for the neck blocks the same holds after the rotation
`t ↦ t - ϑ` of the cylinder (`Neck.shH`), which covers the line `t ∈ ℤ` of the strip.

* **`ntg4_contDiffAt_cU`**: the disc coordinates `c_{i,k}` of `η` are `C^∞` on `r² < 1/8`;
  `ntg4_contDiffAt_rd`: the reading of `η` in the chart at a disc centre is `C^∞` there;
* **`ntg4_contDiffAt_neckRep`**: the neck representatives of `η` are `C^∞` on `s > 0`;
  **`ntg4_contDiffAt_nkRd`**: the reading `q ↦ Γ_{c(σ(q)) → e₂} η(σ(q))` of `η` along the polar
  coordinates `σ` of a neck is `C^∞` on `s > s₀`.

On `sphTree2` (with necks `s₀ = 1`):

* `ntg4_zeta_contDiffAt`: `ζ = Γ η` read in the chart `χ` at the node of the main sphere is
  `C^∞` on `0 < |w| < e^{-2π}`;
* `ntg4_ghost_contMDiffAt`: `η` is `C^∞` on the ghost sphere off its nodal point;
* `ntg4_exists_main`: for `‖x‖` small, `exp_{u₀}(η)` is differentiable on the main sphere off its
  nodal point (`GWMemoir.ntoc_contMDiffAt`);
* **`ntg4_exists_p1NGlRegO`**: hence `P1NGlRegO η_x` (the off-node form of `P1NGlReg`) holds at
  every smooth point `x` with `‖x‖ < r`, for some `r > 0`.

These are statements off the nodal points.  At a nodal point a smooth point need not be
differentiable: the weights satisfy `δ_m < 2π`, and a section which reads `|w|` near the node
(`w` the holomorphic coordinate, `|w| = e^{-2πs}` on the neck) has all its neck derivatives of
size `e^{-2πs}`, so it lies on every level, while it is not differentiable at `w = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The levels of the blocks -/

section Levels

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The neck blocks of the inclusion of a level into level `0`. -/
lemma ntg4_val_neck_toBase (n : ℕ) (w : (blocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    H.val (((blocks A δ h0 hmono).toBase n w).2 jk).2 = H.val (w.2 jk).2 := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Neck.scCyl δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylC δ h0 hmono) n w
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => (Neck.scCylC δ h0 hmono).toScScale) n w.2
  have e3 : ((blocks A δ h0 hmono).toBase n w).2 jk =
      (Neck.scCylC δ h0 hmono).toBase n (w.2 jk) := by
    change (((finPiSc _).prod (finPiSc _)).toBase n w).2 jk = _
    rw [e1]
    exact congrFun e2 jk
  have e4 := ScBanach.prod_toBase (ScBanach.const ℝ) (Neck.scCyl δ h0 hmono) n (w.2 jk)
  rw [e3]
  change H.val (((ScBanach.const ℝ).prod (Neck.scCyl δ h0 hmono)).toBase n (w.2 jk)).2 = _
  rw [e4]
  exact Neck.val_toBase δ h0 hmono n (w.2 jk).2

end Levels

/-! ## 2. Continuous representatives and `C^∞` on the strip -/

/-- Two functions equal almost everywhere on the cylinder and continuous at a point of the open
strip agree there. -/
lemma ntg4_eq_of_ae {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h1 : 0 < p.2) (h2 : p.2 < 1)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (h : f =ᵐ[cyl] g) : f p = g p := by
  have := eq_zero_of_ae_of_continuousAt (g := fun q => f q - g q) h1 h2 (hf.sub hg)
    (by filter_upwards [h] with q hq; simp [hq])
  simpa [sub_eq_zero] using this

/-- `N(s, t + k) = N(s, t)` for `k ∈ ℤ` when `N` is `1`-periodic in `t`. -/
lemma ntg4_periodic {N : ℝ × ℝ → ℝ} (hN : ∀ s t, N (s, t + 1) = N (s, t)) (s : ℝ) (k : ℤ) :
    ∀ t, N (s, t + k) = N (s, t) := by
  induction k using Int.induction_on with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    have e : t + ((k : ℤ) + 1 : ℤ) = (t + (k : ℤ)) + 1 := by push_cast; ring
    rw [e, hN, ih]
  | pred k ih =>
    intro t
    have e : t + (-(k : ℤ) : ℤ) = (t + (-(k : ℤ) - 1 : ℤ)) + 1 := by push_cast; ring
    rw [← ih t, e, hN]

/-- **A periodic function which is `C^∞` on the strip after every rotation is `C^∞`**: if `N`
is `1`-periodic in `t`, continuous on `s > 0`, and for every `ϑ` the rotated function
`N(s, t - ϑ)` agrees almost everywhere with a continuous function `C^∞` on the open strip, then
`N` is `C^∞` at every point with `s > 0`. -/
theorem ntg4_contDiffAt_of_rot {N : ℝ × ℝ → ℝ} (hN : ∀ s t, N (s, t + 1) = N (s, t))
    (hc : ContinuousOn N (Ioi 0 ×ˢ univ))
    (hφ : ∀ ϑ : ℝ, ∃ φ : ℝ × ℝ → ℝ, Continuous φ ∧ ContDiffOn ℝ ∞ φ openStrip ∧
      (fun x : ℝ × ℝ => N (x.1, x.2 - ϑ)) =ᵐ[cyl] φ)
    {p : ℝ × ℝ} (hp : 0 < p.1) : ContDiffAt ℝ ∞ N p := by
  set ϑ : ℝ := if Int.fract p.2 = 0 then 1 / 2 else 0 with hϑ
  have hfr : 0 < Int.fract (p.2 + ϑ) := by
    by_cases h : Int.fract p.2 = 0
    · rw [hϑ, if_pos h]
      obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h
      rw [← hn, Int.fract_intCast_add]
      norm_num [Int.fract_eq_self.2 (show 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 by norm_num)]
    · rw [hϑ, if_neg h, add_zero]
      exact lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h)
  set n : ℤ := ⌊p.2 + ϑ⌋
  obtain ⟨φ, hφc, hφs, hφae⟩ := hφ ϑ
  set M : ℝ × ℝ → ℝ := fun x => N (x.1, x.2 - ϑ)
  set Tr : ℝ × ℝ → ℝ × ℝ := fun y => (y.1, y.2 + ϑ - n)
  have hTr : ContDiff ℝ ∞ Tr := contDiff_fst.prodMk (contDiff_snd.add contDiff_const |>.sub
    contDiff_const)
  have hq : Tr p = (p.1, Int.fract (p.2 + ϑ)) := rfl
  have hq2 : Int.fract (p.2 + ϑ) < 1 := Int.fract_lt_one _
  -- the open set where `Tr y` has `s > 0` and `0 < t < 1`
  set U : Set (ℝ × ℝ) := Tr ⁻¹' (Ioi 0 ×ˢ Ioo 0 1)
  have hUo : IsOpen U := (isOpen_Ioi.prod isOpen_Ioo).preimage hTr.continuous
  have hpU : p ∈ U := by
    simp only [U, mem_preimage]
    rw [hq]
    exact ⟨hp, hfr, hq2⟩
  -- `M = φ` on `s > 0`, `0 < t < 1`
  have hMφ : ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → x.2 < 1 → M x = φ x := by
    intro x hx1 hx2 hx3
    have hMc : ContinuousAt M x := by
      have hsh : Continuous fun x : ℝ × ℝ => (x.1, x.2 - ϑ) := by fun_prop
      have hm : (x.1, x.2 - ϑ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hx1, trivial⟩
      exact (hc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hm)).comp
        (f := fun x : ℝ × ℝ => (x.1, x.2 - ϑ)) hsh.continuousAt
    exact ntg4_eq_of_ae hx2 hx3 hMc hφc.continuousAt hφae
  have hev : N =ᶠ[𝓝 p] φ ∘ Tr := by
    filter_upwards [hUo.mem_nhds hpU] with y hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    rw [Function.comp_apply, ← hMφ (Tr y) hy1 hy2 hy3]
    simp only [M, Tr]
    have e : y.2 + ϑ - (n : ℝ) - ϑ = y.2 + ((-n : ℤ) : ℝ) := by push_cast; ring
    rw [e, ntg4_periodic hN y.1 (-n) y.2]
  have hφq : ContDiffAt ℝ ∞ φ (Tr p) := by
    rw [hq]
    exact hφs.contDiffAt (isOpen_openStrip.mem_nhds ⟨trivial, hfr, hq2⟩)
  exact (hφq.comp p hTr.contDiffAt).congr_of_eventuallyEq hev

/-! ## 3. The disc and neck readings of a smooth point -/

section Chart

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **A smooth point lifts to every level of the blocks.** -/
lemma ntg4_lift {x : (ntEuSc C) 0} (hx : x ∈ (ntEuSc C).smooth) (n : ℕ) :
    ∃ w : (blocks C.A C.δ C.h0 C.hmono) n, (blocks C.A C.δ C.h0 C.hmono).toBase n w = x.1 := by
  obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hx n
  refine ⟨y.1, ?_⟩
  rw [← hy]
  exact (ScBanach.ofSubspaceScale_coe_toBase _ (nt_isScSubspace_Eu C).isClosed n y).symm

/-- The disc blocks of a smooth point have continuous representatives, `C^∞` on the strip. -/
lemma ntg4_disc_rep {x : (ntEuSc C) 0} (hx : x ∈ (ntEuSc C).smooth)
    (ik : Fin C.A.nd × Fin (Module.finrank ℝ E2)) :
    ∃ φ : ℝ × ℝ → ℝ, Continuous φ ∧ ContDiffOn ℝ ∞ φ openStrip ∧
      (H.val (x.1.1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ :=
  ncSP_exists_smooth_rep (Neck.δ_nonneg C.δ C.h0 C.hmono) (x.1.1 ik) fun n => by
    obtain ⟨w, hw⟩ := ntg4_lift C hx n
    exact ⟨w.1 ik, by rw [← hw, val_blocks_toBase]⟩

/-- The rotated neck blocks of a smooth point have continuous representatives, `C^∞` on the
strip. -/
lemma ntg4_neck_rep {x : (ntEuSc C) 0} (hx : x ∈ (ntEuSc C).smooth)
    (jk : Fin C.A.nn × Fin (Module.finrank ℝ E2)) (ϑ : ℝ) :
    ∃ φ : ℝ × ℝ → ℝ, Continuous φ ∧ ContDiffOn ℝ ∞ φ openStrip ∧
      (H.val (Neck.shH 0 ϑ (x.1.2 jk).2) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ :=
  ncSP_exists_smooth_rep (Neck.δ_nonneg C.δ C.h0 C.hmono) _ fun n => by
    obtain ⟨w, hw⟩ := ntg4_lift C hx n
    refine ⟨Neck.shH 0 ϑ (w.2 jk).2, ?_⟩
    have h1 : H.val (w.2 jk).2 = H.val (x.1.2 jk).2 := by
      rw [← hw, ntg4_val_neck_toBase]
    change Neck.shLp 0 ϑ (H.val (w.2 jk).2) = Neck.shLp 0 ϑ (H.val (x.1.2 jk).2)
    rw [h1]

variable {x : (ntEuSc C) 0} (hx : x ∈ (ntEuSc C).smooth)

include hx in
/-- **The disc coordinates of the section of a smooth point are `C^∞` on `r² < 1/8`.** -/
theorem ntg4_contDiffAt_cU (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ}
    (hp : p ∈ discD) : ContDiffAt ℝ ∞ (cU C.ntAtlas i k (ntKEta C x)) p := by
  obtain ⟨hc, -, hr, -⟩ := ntKEta_spec C x
  obtain ⟨φ, hφc, hφs, hφae⟩ := ntg4_disc_rep C hx (i, k)
  have hae : discRep C.ntAtlas i k (ntKEta C x) =ᵐ[cyl] φ := (hr.1 i k).symm.trans hφae
  have hcU : ∀ p ∈ discD, ContinuousAt (cU C.ntAtlas i k (ntKEta C x)) p := fun p hp =>
    continuousAt_cU T.chartsOnto c.contMDiff_fold (nt_discsInCharts C) hc i k (discD_sub_KP hp)
  have heq : ∀ p ∈ discD, discRep C.ntAtlas i k (ntKEta C x) p = φ p := by
    intro p hp
    have hs := discD_sub hp
    refine ntg4_eq_of_ae hs.2.1 hs.2.2 ?_ hφc.continuousAt hae
    change ContinuousAt (fun p => discCut p * cU C.ntAtlas i k (ntKEta C x) p) p
    exact continuous_discCut.continuousAt.mul (hcU p hp)
  have hev : (fun p => φ p / discCut p) =ᶠ[𝓝 p] cU C.ntAtlas i k (ntKEta C x) := by
    filter_upwards [isOpen_discD.mem_nhds hp] with p' hp'
    rw [← heq p' hp']
    change discCut p' * cU C.ntAtlas i k (ntKEta C x) p' / discCut p' = _
    field_simp [(discCut_pos hp').ne']
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
  exact (hφs.contDiffAt (isOpen_openStrip.mem_nhds (discD_sub hp))).div
    contDiff_discCut.contDiffAt (discCut_pos hp).ne'

include hx in
/-- **The reading of the section of a smooth point in the chart at a disc centre is `C^∞`** at
the points `place_i(p)`, `r²(p) < 1/8`. -/
theorem ntg4_contDiffAt_rd (i : Fin C.A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ContDiffAt ℝ ∞ (ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) (ntKEta C x))
      (T.X.place (C.A.center i) (C.A.ε i) p) := by
  have hε : C.A.ε i ≠ 0 := (C.A.ε_pos i).ne'
  have he := funext (nt_rd_eq_sum C i (ntKEta C x))
  rw [he]
  have hpx : placeInv (X := T.X) (C.A.center i) (C.A.ε i)
      (T.X.place (C.A.center i) (C.A.ε i) p) = p := placeInv_place _ hε p
  have hpi : ContDiffAt ℝ ∞ (placeInv (X := T.X) (C.A.center i) (C.A.ε i))
      (T.X.place (C.A.center i) (C.A.ε i) p) :=
    (contDiff_placeInv (X := T.X) _ _).contDiffAt
  refine ContDiffAt.sum fun k _ => ?_
  exact ((hpx ▸ ntg4_contDiffAt_cU C hx i k hp).comp _ hpi).smul contDiffAt_const

include hx in
/-- **The neck representatives of the section of a smooth point are `C^∞` on `s > 0`.** -/
theorem ntg4_contDiffAt_neckRep (j : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ}
    (hp : 0 < p.1) : ContDiffAt ℝ ∞ (neckRep C.ntAtlas j k (ntKEta C x)) p := by
  obtain ⟨hc, -, hr, -⟩ := ntKEta_spec C x
  set N := neckRep C.ntAtlas j k (ntKEta C x)
  have hN : ∀ s t, N (s, t + 1) = N (s, t) := neckRep_add_one C.ntAtlas j k _
  refine ntg4_contDiffAt_of_rot hN
    (continuousOn_neckRep C.ntAtlas c.contMDiff_fold.continuous hc j k) (fun ϑ => ?_) hp
  obtain ⟨φ, hφc, hφs, hφae⟩ := ntg4_neck_rep C hx (j, k) ϑ
  refine ⟨φ, hφc, hφs, ?_⟩
  have h1 : (H.val (Neck.shH 0 ϑ (x.1.2 (j, k)).2) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => N (Neck.shT 0 ϑ y) := by
    have h := (hr.2 j k).2
    exact (Neck.val_shH 0 ϑ _).trans
      ((Neck.measurePreserving_shT 0 ϑ).quasiMeasurePreserving.ae_eq_comp h)
  refine EventuallyEq.trans ?_ (h1.symm.trans hφae)
  refine Eventually.of_forall fun y => ?_
  obtain ⟨kk, hk⟩ := Neck.rot_int ϑ y.2
  change N (y.1, y.2 - ϑ) = N (y.1 - 0, Neck.rot ϑ y.2)
  rw [hk, sub_zero, ntg4_periodic hN y.1 kk]

/-- **The reading of `η` along the polar coordinates of the neck `j`**:
`q ↦ Γ_{c(σ(q)) → e₂} η(σ(q))`. -/
def ntg4NkRd (j : Fin C.A.nn) (η : Section E2 T.X) (q : ℝ × ℝ) : E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.polar (C.A.hol j) q)) (pt 2 : S2)
    (c.fold (T.X.polar (C.A.hol j) q)) (η (T.X.polar (C.A.hol j) q))

include hx in
/-- **The reading of the section of a smooth point along a neck is `C^∞` on `s > s₀`.** -/
theorem ntg4_contDiffAt_nkRd (j : Fin C.A.nn) {q : ℝ × ℝ} (hq : C.A.s0 j < q.1) :
    ContDiffAt ℝ ∞ (ntg4NkRd C j (ntKEta C x)) q := by
  have hb : ∀ k, ∀ y : ℝ × ℝ, C.A.s0 j < y.1 → crd k (ntg4NkRd C j (ntKEta C x) y) =
      neckRep C.ntAtlas j k (ntKEta C x) (y.1 - C.A.s0 j, y.2) /
        Real.smoothTransition (y.1 - C.A.s0 j) + neckConst C.ntAtlas j k (ntKEta C x) := by
    intro k y hy
    have hpos : 0 < Real.smoothTransition (y.1 - C.A.s0 j) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have hnode : c.fold (C.A.node j) = pt 2 := C.fold_node j
    have hy' : ((y.1 - C.A.s0 j + C.ntAtlas.s0 j, y.2) : ℝ × ℝ) = y :=
      Prod.ext (sub_add_cancel _ _) rfl
    have e1 : neckRep C.ntAtlas j k (ntKEta C x) (y.1 - C.A.s0 j, y.2) =
        Real.smoothTransition (y.1 - C.A.s0 j) *
          (crd k (ntg4NkRd C j (ntKEta C x) y) - neckConst C.ntAtlas j k (ntKEta C x)) := by
      simp only [neckRep, hy']
      change _ * (crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.polar (C.A.hol j) y))
        (c.fold (C.A.node j)) (c.fold (T.X.polar (C.A.hol j) y))
        (ntKEta C x (T.X.polar (C.A.hol j) y))) - _) = _
      rw [hnode]
      rfl
    rw [e1, mul_div_cancel_left₀ _ hpos.ne', sub_add_cancel]
  have hk : ∀ k, ContDiffAt ℝ ∞ (fun y => crd k (ntg4NkRd C j (ntKEta C x) y)) q := by
    intro k
    have hsh : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.1 - C.A.s0 j, y.2) := by fun_prop
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ =>
        neckRep C.ntAtlas j k (ntKEta C x) (y.1 - C.A.s0 j, y.2)) q :=
      (ntg4_contDiffAt_neckRep C hx j k (by simp only; linarith)).comp q hsh.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => Real.smoothTransition (y.1 - C.A.s0 j)) q :=
      (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffAt
    have h3 := (h1.div h2 (Real.smoothTransition.pos_of_pos (by linarith)).ne').add
      (contDiffAt_const (c := neckConst C.ntAtlas j k (ntKEta C x)))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with y hy
    exact hb k y hy
  have he : ntg4NkRd C j (ntKEta C x) =
      fun y => ∑ k, crd k (ntg4NkRd C j (ntKEta C x) y) • Module.finBasis ℝ E2 k :=
    funext fun y => (crd_basis_sum _).symm
  rw [he]
  exact ContDiffAt.sum fun k _ => (hk k).smul contDiffAt_const

end Chart

/-! ## 4. On `sphTree2` -/

section Two

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The regularity of `η` used for the glued map, off the nodal points**: `exp_{u₀}(η)` is
differentiable on the main sphere off `e₂`, the reading `ζ = Γ η` read in the chart `χ` is
`C^∞` on `0 < |w| < e^{-2π}`, and `η` is `C^∞` on the ghost sphere off `e₂`.  It follows from
`P1NGlReg` (`p1NGlRegO_of_reg`) and holds at the smooth points of small norm of a chart
(`ntg4_exists_p1NGlRegO`). -/
structure P1NGlRegO (η : Section E2 twoSpheres) : Prop where
  main : ∀ y : S2, y ≠ pt 2 →
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => p1NPre p1NLoc η (Sum.inl y)) y
  zeta : ∀ w : ℂ, w ≠ 0 → ‖w‖ < Real.exp (-2 * Real.pi) →
    ContDiffAt ℝ ∞ (fun u => p1ncZeta η (nodeU_chart.symm u)) w
  ghost : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => η (Sum.inr y)) y

lemma ntg4_exp_lt_half : Real.exp (-2 * Real.pi) < 1 / 2 := by
  have h2 : Real.exp (-2 * Real.pi) < Real.exp (-1) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
  linarith [Real.exp_neg_one_lt_half]

/-- **`P1NGlReg` gives `P1NGlRegO`.** -/
theorem p1NGlRegO_of_reg {η : Section E2 twoSpheres} (h : P1NGlReg η) : P1NGlRegO η where
  main y _ := h.main y
  zeta w _ hw := by
    have hy := nodeSa_chi_symm_ne w
    have h1 : ‖φp (nodeU_chart.symm w)‖ < 1 := by
      rw [g3_norm_phi_symm]; linarith [ntg4_exp_lt_half]
    have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
      contMDiff_holChart_symm (-1) (by norm_num)
    exact contMDiffAt_iff_contDiffAt.1 ((h.zeta _ hy h1).comp w (hτ w))
  ghost y _ := h.ghost y

/-- **`P1NGlRegO` holds at `η = 0`.** -/
theorem p1NGlRegO_zero : P1NGlRegO 0 := p1NGlRegO_of_reg p1NGlReg_zero

variable (C : NTChart sphTree2 ntCentre2)

lemma ntg4_fold_inl (z : S2) : ntCentre2.fold (Sum.inl z : sphTree2.X.S) = z := by
  rw [ntCentre2_fold]; rfl

lemma ntg4_fold_inr (z : S2) : ntCentre2.fold (Sum.inr z : sphTree2.X.S) = pt 2 := by
  rw [ntCentre2_fold]; rfl

/-- Along the neck of the main sphere the reading is `ζ`. -/
lemma ntg4_nkRd_inl (η : Section E2 sphTree2.X) {o : Fin C.A.nn}
    (ho : C.A.node o = Sum.inl (pt 2)) (q : ℝ × ℝ) :
    ntg4NkRd C o η q = p1ncZeta η (nodeU_chart.symm (expPolar q)) := by
  unfold ntg4NkRd
  rw [g3t_polar_inl C ho, ntg4_fold_inl]
  rfl

/-- Along the neck of the ghost sphere the reading is `η`. -/
lemma ntg4_nkRd_inr (η : Section E2 sphTree2.X) {o : Fin C.A.nn}
    (ho : C.A.node o = Sum.inr (pt 2)) (q : ℝ × ℝ) :
    ntg4NkRd C o η q = η (Sum.inr (nodeU_chart.symm (expPolar q))) := by
  unfold ntg4NkRd
  rw [g3t_polar_inr C ho, ntCentre2_fold]
  exact tangentCoordChange_self (mem_extChartAt_source _)

/-- **From the neck coordinates to the chart `χ`**: if `q ↦ G(χ⁻¹(e^{-2π(s+it)}))` is `C^∞` at
`q`, then `w ↦ G(χ⁻¹(w))` is `C^∞` at `e^{-2π(s+it)}`. -/
lemma ntg4_chi_of_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : S2 → E}
    {q : ℝ × ℝ} (h : ContDiffAt ℝ ∞ (fun q => G (nodeU_chart.symm (expPolar q))) q) :
    ContDiffAt ℝ ∞ (fun w => G (nodeU_chart.symm w)) (expPolar q) := by
  have hl := contDiffAt_saGLog q (w := expPolar q)
    (by rw [div_self (expPolar_ne_zero q)]; exact Complex.one_mem_slitPlane)
  have h' : ContDiffAt ℝ ∞ (fun q => G (nodeU_chart.symm (expPolar q)))
      (saGLog q (expPolar q)) := by
    rw [saGLog_expPolar]; exact h
  refine (h'.comp _ hl).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds (expPolar_ne_zero q)] with w hw
  simp only [Function.comp_apply, expPolar_saGLog q hw]

/-- **From the chart `χ` to the sphere.** -/
lemma ntg4_contMDiffAt_of_chi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : S2 → E}
    {w : ℂ} (h : ContDiffAt ℝ ∞ (fun w => G (nodeU_chart.symm w)) w) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ G (nodeU_chart.symm w) := by
  have hy := nodeSa_chi_symm_ne w
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart (nodeU_chart.symm w) :=
    contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff _).2 hy)
  have h' : ContDiffAt ℝ ∞ (fun w => G (nodeU_chart.symm w))
      (nodeU_chart (nodeU_chart.symm w)) := by
    rw [nodeSa_chi_chi_symm]; exact h
  refine (h'.contMDiffAt.comp _ hχ).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne : IsOpen {z : S2 | z ≠ -pt 2}).mem_nhds hy] with z hz
  simp only [Function.comp_apply, nodeSa_chi_symm_chi hz]

variable {x : (ntEuSc C) 0} (hx : x ∈ (ntEuSc C).smooth)

include hx in
/-- **`ζ` read in the chart `χ` is `C^∞` on `0 < |w| < e^{-2π s₀}`**, `s₀ = 1`. -/
theorem ntg4_zeta_contDiffAt (hs0 : ∀ o, C.A.s0 o = 1) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ < Real.exp (-2 * Real.pi)) :
    ContDiffAt ℝ ∞ (fun u => p1ncZeta (ntKEta C x) (nodeU_chart.symm u)) w := by
  obtain ⟨q, rfl, -⟩ := exists_expPolar_eq hw0
  have hq : 1 < q.1 := by
    rw [norm_expPolar] at hw
    have := Real.exp_lt_exp.1 hw
    nlinarith [Real.pi_pos]
  refine ntg4_chi_of_polar (G := fun z => p1ncZeta (ntKEta C x) z) ?_
  have h := ntg4_contDiffAt_nkRd C hx (ntNodeX C.A p1nbJ) (q := q) (by rw [hs0]; exact hq)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun q' =>
    (ntg4_nkRd_inl C _ (g3t_nodeX C) q').symm)

lemma ntg4_cases (w : sphTree2.X.S) : (∃ z : S2, w = Sum.inl z) ∨ ∃ z : S2, w = Sum.inr z := by
  change S2 ⊕ S2 at w
  rcases w with z | z
  · exact Or.inl ⟨z, rfl⟩
  · exact Or.inr ⟨z, rfl⟩

include hx in
/-- **`η` is `C^∞` on the ghost sphere off its nodal point.** -/
theorem ntg4_ghost_contMDiffAt {y : S2} (hy : y ≠ pt 2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun z => ntKEta C x (Sum.inr z)) y := by
  set η := ntKEta C x
  rcases C.A.cover (Sum.inr y) with ⟨i, p, hp, hyp⟩ | ⟨o, hyo | ⟨q, hq, hyq⟩⟩
  · -- a disc core
    set P := sphTree2.X.place (C.A.center i) (C.A.ε i) p
    have hrd := ntg4_contDiffAt_rd C hx i (mem_discD_of_core hp)
    rcases ntg4_cases (C.A.center i) with ⟨z', hz'⟩ | ⟨z', hz'⟩
    · exfalso
      have e : sphTree2.X.discPt (C.A.center i) (C.A.ε i) p =
          Sum.inl ((extChartAt 𝓘(ℝ, E2) z').symm P) := by
        change (extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm P = _
        rw [hz']
        exact congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := NTSph 0) z') P
      rw [e] at hyp
      exact Sum.inr_ne_inl hyp
    · have hsymm : ∀ P' : E2, (extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm P' =
          Sum.inr ((extChartAt 𝓘(ℝ, E2) z').symm P') := by
        intro P'
        rw [hz']
        exact congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := NTSph 0) z') P'
      have hyP : y = (extChartAt 𝓘(ℝ, E2) z').symm P := by
        have e : sphTree2.X.discPt (C.A.center i) (C.A.ε i) p =
            Sum.inr ((extChartAt 𝓘(ℝ, E2) z').symm P) := hsymm P
        rw [e] at hyp
        exact Sum.inr.inj hyp
      have hfz : ntCentre2.fold (C.A.center i) = pt 2 := by rw [hz']; exact ntg4_fold_inr z'
      have hG : ∀ P' : E2, ntRd ntCentre2.fold (ntCentre2.fold (C.A.center i)) (C.A.center i) η
          P' = η (Sum.inr ((extChartAt 𝓘(ℝ, E2) z').symm P')) := by
        intro P'
        unfold ntRd
        rw [hsymm P', hfz, ntCentre2_fold]
        exact tangentCoordChange_self (mem_extChartAt_source _)
      have hG' : ContDiffAt ℝ ∞ (fun P' : E2 => η (Sum.inr ((extChartAt 𝓘(ℝ, E2) z').symm P')))
          P := hrd.congr_of_eventuallyEq (Eventually.of_forall fun P' => (hG P').symm)
      have hPt : P ∈ (extChartAt 𝓘(ℝ, E2) z').target := by rw [S2_target z']; trivial
      have hys : y ∈ (extChartAt 𝓘(ℝ, E2) z').source := by
        rw [hyP]; exact (extChartAt 𝓘(ℝ, E2) z').map_target hPt
      have hcy : extChartAt 𝓘(ℝ, E2) z' y = P := by
        rw [hyP]; exact (extChartAt 𝓘(ℝ, E2) z').right_inv hPt
      have hch : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z') y :=
        contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hys)
      have hG'' : ContDiffAt ℝ ∞ (fun P' : E2 => η (Sum.inr ((extChartAt 𝓘(ℝ, E2) z').symm P')))
          (extChartAt 𝓘(ℝ, E2) z' y) := by rw [hcy]; exact hG'
      refine (hG''.contMDiffAt.comp y hch).congr_of_eventuallyEq ?_
      filter_upwards [extChartAt_source_mem_nhds' hys] with y' hy'
      simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E2) z').left_inv hy']
  · -- a nodal point
    exfalso
    have hn := g3t_node_nodal C o
    rw [← hyo] at hn
    rcases twoSpheres_nodal_cases hn with h | h
    · exact Sum.inr_ne_inl h
    · exact hy (Sum.inr.inj h)
  · -- a neck
    rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
    · rw [g3t_polar_inl C ho] at hyq
      exact absurd hyq Sum.inr_ne_inl
    · rw [g3t_polar_inr C ho] at hyq
      rw [Sum.inr.inj hyq]
      refine ntg4_contMDiffAt_of_chi (G := fun z => η (Sum.inr z))
        (ntg4_chi_of_polar (G := fun z => η (Sum.inr z)) ?_)
      have h := ntg4_contDiffAt_nkRd C hx o (q := q) (by linarith)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun q' =>
        (ntg4_nkRd_inr C _ ho q').symm)

/-- `inl y`, `y ≠ e₂`, is not a nodal point. -/
lemma ntg4_inl_not_nodal {y : S2} (hy : y ≠ pt 2) :
    (Sum.inl y : sphTree2.X.S) ∉ sphTree2.X.nodalPts := fun h => by
  rw [p1nb_nodalPts] at h
  rcases twoSpheres_nodal_cases h with h' | h'
  · exact hy (Sum.inl.inj h')
  · exact Sum.inl_ne_inr h'

/-- **On the ball of `P1nzSmall`, `exp_{u₀}(η_x)` is differentiable on the main sphere off its
nodal point** (`GWMemoir.ntoc_contMDiffAt`, `H³_loc ⊂ C¹`). -/
theorem ntg4_exists_main (hL : C.L = p1NLoc) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ y : S2, y ≠ pt 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (fun z => p1NPre p1NLoc (ntKEta C x) (Sum.inl z)) y := by
  obtain ⟨r, hr, hsm⟩ := ntoc_exists_small C C.L
  refine ⟨r, hr, fun x hxr y hy => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := ntKEta_spec C x
  have hs := hsm (ntKEta C x) x.1 hc hrep hxr
  have h := ntoc_contMDiffAt C C.L contMDiff_id hc hrep hs (ntg4_inl_not_nodal hy)
  have h' := (contMDiffAt_inl_iff (M := S2) (M' := NTSph 0)
    (f := fun y => id (ntExp ntCentre2 C.L (ntKEta C x) y))).1 h
  have e2 : ∀ w, ntExp ntCentre2 C.L (ntKEta C x) w = p1NPre p1NLoc (ntKEta C x) w :=
    fun w => congrFun ((ntbg_exp_two C (ntKEta C x)).trans (by rw [hL])) w
  exact (h'.congr_of_eventuallyEq (Eventually.of_forall fun z => (e2 _).symm)).mdifferentiableAt
    (by norm_num)

/-- **`P1NGlRegO` at the smooth points of small norm**: on a chart with local addition
`p1NLoc` and necks `s₀ = 1` there is `r > 0` such that `P1NGlRegO η_x` holds for every smooth
point `x` of `E_c` with `‖x‖ < r`. -/
theorem ntg4_exists_p1NGlRegO (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, x ∈ (ntEuSc C).smooth → ‖x‖ < r →
      P1NGlRegO (ntKEta C x) := by
  obtain ⟨r, hr, hmain⟩ := ntg4_exists_main C hL
  exact ⟨r, hr, fun x hx hxr =>
    { main := hmain x hxr
      zeta := fun w hw0 hw => ntg4_zeta_contDiffAt C hx hs0 hw0 hw
      ghost := fun y hy => ntg4_ghost_contMDiffAt C hx hy }⟩

end Two

end GWMemoir
