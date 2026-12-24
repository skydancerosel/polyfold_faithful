import GWMemoir.General.DomainFamilyNeckEstimates
import GWMemoir.General.DomainFamilyNeckGluing

/-!
# All necks of a noded surface at the same time

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

Two small disk structures `𝒟` (of the source) and `𝒟₁` (of the target) on the same noded surface are given.

## Main results

* `NeckFrame`, `exists_neckFrame`, `NeckFrame.neck`: the necks at all nodal points, with one radius `R`.
* **`NeckFrame.exists_perturbation`**: the perturbation `N(c, u)` for all necks.
* **`NeckFrame.holoAt_off`**, `NeckFrame.commute_neck`: the meaning of the perturbed equation outside of the
  necks and in the necks.
* `Neck.gx`, **`Neck.differentiableAt_gx`**: the holomorphic function in a neck.
* **`Neck.gx_mul`**: `g_x(w) g_y(w') = c Q_x(0) Q_y(0)` for `w w' = c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → AlmostComplexStructure E2 X.S}

/-! ## 1. The necks -/

/-- **A common radius, cut-off function and kernel** for all necks. -/
structure NeckFrame (𝒟 𝒟₁ : SmallDiskStructure X) where
  R : ℝ
  pos : 0 < R
  lt : 4 * R < 1
  maps : ∀ x, ∀ w ∈ closedBall (0 : ℂ) (4 * R), 𝒟.pt x w ∈ 𝒟₁.disk x 1
  β : ℂ → ℝ
  smooth_β : ContDiff ℝ ∞ β
  β_one : ∀ w, ‖w‖ ≤ 2 * R → β w = 1
  β_supp : ∀ w ∈ tsupport β, ‖w‖ ≤ 3 * R
  β_mem : ∀ w, β w ∈ Icc (0 : ℝ) 1
  F : ℂ × ℂ → C(Ang, ℂ)
  smooth_F : ContDiff ℝ ∞ F
  F_zero : ∀ w, F (0, w) = 0
  F_supp : ∀ c w, F (c, w) ≠ 0 → R ≤ ‖w‖ ∧ ‖w‖ ≤ 4 * R
  F_eq : ∀ c w, ‖c‖ ≤ R ^ 2 / 4 → 2 * R ≤ ‖w‖ → ‖w‖ ≤ 3 * R → F (c, w) = circK R (c / w) - circK R 0

theorem exists_neckFrame (𝒟 𝒟₁ : SmallDiskStructure X) : Nonempty (NeckFrame 𝒟 𝒟₁) := by
  have h1 : ∀ x : nodalPts X, ∀ᶠ w in 𝓝 (0 : ℂ), 𝒟.pt x w ∈ 𝒟₁.disk x 1 := fun x => by
    have h2 : ContinuousAt (𝒟.pt x) 0 := (contMDiffAt_pt (𝒟 := 𝒟) (x := x) (z := 0) (by simp)).continuousAt
    refine h2.preimage_mem_nhds ((isOpen_disk x 1).mem_nhds ?_)
    rw [pt_zero]; exact self_mem_disk x one_pos
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h1)
  obtain ⟨R, hR, hRε, hR1⟩ : ∃ R > 0, 4 * R < ε ∧ 4 * R < 1 :=
    ⟨min ε 1 / 8, by positivity, by have := min_le_left ε 1; linarith, by have := min_le_right ε 1; linarith⟩
  obtain ⟨β', c1, c2, c3⟩ : ∃ β' : ℂ → ℝ, ContDiff ℝ ∞ β' ∧ (∀ w, ‖w‖ ≤ 2 * R → β' w = 1) ∧
      (∀ w ∈ tsupport β', ‖w‖ ≤ 3 * R) ∧ ∀ w, β' w ∈ Icc (0 : ℝ) 1 := by
    let f : ContDiffBump (0 : ℂ) := ⟨2 * R, 3 * R, by linarith, by linarith⟩
    refine ⟨f, f.contDiff, fun w hw => f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw), fun w hw => ?_,
      fun w => ⟨f.nonneg, f.le_one⟩⟩
    rw [f.tsupport_eq] at hw
    exact mem_closedBall_zero_iff.1 hw
  obtain ⟨F, f1, f2, f3, f4⟩ := exists_neckKernel hR
  exact ⟨⟨R, hR, hR1, fun x w hw => h3 w (closedBall_subset_ball hRε hw) x, β', c1, c2, c3.1, c3.2,
    F, f1, f2, f3, f4⟩⟩

lemma holChart_of_eq {k : AlmostComplexStructure E2 X.S} (hk : k = X.j) {φ : OpenPartialHomeomorph X.S ℂ}
    (h : P1soHolChart X φ) : HolChart k φ := by
  subst hk; exact ⟨h.smooth, h.smooth_symm, h.holo⟩

namespace NeckFrame

variable {𝒟 𝒟₁ : SmallDiskStructure X} (Q : NeckFrame 𝒟 𝒟₁) {k : AlmostComplexStructure E2 X.S} (hk : k = X.j)

/-- The neck at `x`. -/
def neck (x : nodalPts X) : Neck k where
  R := Q.R
  pos := Q.pos
  φ := 𝒟.chart x
  φ₁ := 𝒟₁.chart x
  φ' := 𝒟.chart (partner x)
  φ₁' := 𝒟₁.chart (partner x)
  hol := holChart_of_eq hk (𝒟.hol x)
  hol₁ := holChart_of_eq hk (𝒟₁.hol x)
  hol' := holChart_of_eq hk (𝒟.hol _)
  hol₁' := holChart_of_eq hk (𝒟₁.hol _)
  target := (closedBall_subset_closedBall Q.lt.le).trans (𝒟.target x)
  target' := (closedBall_subset_closedBall Q.lt.le).trans (𝒟.target _)
  maps w hw := (Q.maps x w hw).1
  maps' w hw := (Q.maps _ w hw).1
  zero' := by
    change 𝒟₁.chart (partner x) (𝒟.pt (partner x) 0) = 0
    rw [pt_zero, 𝒟₁.zero]
  β := Q.β
  smooth_β := Q.smooth_β
  β_one := Q.β_one
  β_supp := Q.β_supp
  β_mem := Q.β_mem
  F := Q.F
  smooth_F := Q.smooth_F
  F_zero := Q.F_zero
  F_supp := Q.F_supp
  F_eq := Q.F_eq

lemma reg_eq (x : nodalPts X) : (Q.neck hk x).reg = 𝒟.cdisk x (3 * Q.R) := by
  rw [cdisk_eq_image (by linarith [Q.lt, Q.pos])]; rfl

lemma mem_reg_unique {x y : nodalPts X} {p : X.S} (hx : p ∈ 𝒟.cdisk x 1) (hy : p ∈ (Q.neck hk y).reg) :
    x = y := by
  rw [Q.reg_eq] at hy
  exact eq_of_mem hx (cdisk_mono (by linarith [Q.lt, Q.pos]) hy)

/-! ## 2. The perturbation -/

variable (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S)

/-- **The perturbation for all necks.** -/
theorem exists_perturbation : ∃ N : (X.nodes → ℂ) × 𝒜.FieldSpace → 𝒜.EndSpace,
    (∀ᶠ a in 𝓝 ((0, 0) : (X.nodes → ℂ) × 𝒜.FieldSpace), ContDiffAt ℝ ∞ N a) ∧
    (∀ᶠ u in 𝓝 (0 : 𝒜.FieldSpace), N (0, u) = 0) ∧
    ∀ᶠ a in 𝓝 ((0, 0) : (X.nodes → ℂ) × 𝒜.FieldSpace), ∀ i, ∀ z ∈ Disc,
      (∀ x, (Q.neck hk x).dataF 𝒜 L i (a.1 (nodeOf x), a.2) z ∈ (Q.neck hk x).dom 𝒜 L i) ∧
      ((N a).1 i).fn z = ∑ᶠ x, (Q.neck hk x).nf 𝒜 L i ((Q.neck hk x).dataF 𝒜 L i (a.1 (nodeOf x), a.2) z) := by
  classical
  have : Fintype (nodalPts X) := Fintype.ofFinite _
  choose N h1 h2 h3 using fun x : nodalPts X => (Q.neck hk x).exists_neckMap 𝒜 L
  let e : nodalPts X → (X.nodes → ℂ) × 𝒜.FieldSpace →L[ℝ] ℂ × 𝒜.FieldSpace := fun x =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.nodes => ℂ) (nodeOf x)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have he : ∀ x, Tendsto (e x) (𝓝 (0, 0)) (𝓝 (0, 0)) := fun x => by
    have := (e x).continuous.tendsto 0
    rwa [map_zero] at this
  refine ⟨fun a => ∑ x, N x (e x a), ?_, ?_, ?_⟩
  · filter_upwards [eventually_all.2 fun x => (he x).eventually (h1 x)] with a ha
    exact ContDiffAt.sum fun x _ => (ha x).comp a (e x).contDiff.contDiffAt
  · filter_upwards [eventually_all.2 h2] with u hu
    exact Finset.sum_eq_zero fun x _ => hu x
  · filter_upwards [eventually_all.2 fun x => (he x).eventually (h3 x)] with a ha i z hz
    refine ⟨fun x => (ha x i z hz).1, ?_⟩
    rw [finsum_eq_sum_of_fintype]
    let ev : 𝒜.EndSpace →+ (ℂ →L[ℝ] ℂ) :=
      { toFun := fun A => (A.1 i).fn z
        map_zero' := HolderSpace.fn_zero z
        map_add' := fun A B => HolderSpace.fn_add _ _ _ }
    change ev (∑ x, N x (e x a)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (ha x i z hz).2

end NeckFrame

/-! ## 3. The meaning of the equation -/

lemma Neck.srcS_zero_off {k : AlmostComplexStructure E2 X.S} (n : Neck k) {𝒜 : DiscAtlas k Z}
    {L : LocalAddition E2 X.S} {i : 𝒜.ι} {a : Neck.NData} (hp : (𝒜.ψ i).symm a.1 ∉ n.reg) :
    n.srcS 𝒜 L i a = 0 := by
  rw [Neck.srcS, n.cof_zero_off hp, show conjL 0 = 0 from by ext1 w; simp]
  simp

/-- The reading of an endomorphism field at a point depends on its value there. -/
lemma readE_congr_point {φ : OpenPartialHomeomorph X.S ℂ} {A B : X.S → E2 →L[ℝ] E2} {z : ℂ}
    (hz : z ∈ φ.target) (h : A (φ.symm z) = B (φ.symm z)) : readE φ A z = readE φ B z := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hs := φ.map_target hz
  conv_lhs => rw [← φ.right_inv hz]
  conv_rhs => rw [← φ.right_inv hz]
  rw [readE_apply hs, readE_apply hs, h]

section Equation

variable {𝒟 𝒟₁ : SmallDiskStructure X} (Q : NeckFrame 𝒟 𝒟₁) (hJ0 : J 0 = X.j) {𝒜 : DiscAtlas (J 0) Z}
  {L : LocalAddition E2 X.S}

/-- The data at the neck `x`. -/
abbrev NeckFrame.dat (c : X.nodes → ℂ) (u : 𝒜.FieldSpace) (L : LocalAddition E2 X.S) (i : 𝒜.ι) (z : ℂ)
    (x : nodalPts X) : Neck.NData := (Q.neck hJ0 x).dataF 𝒜 L i (c (nodeOf x), u) z

/-- **The conditions on a solution** `(u, v)` for the structure `k` and the parameters `c`. -/
structure NeckFrame.IsSolution (N : (X.nodes → ℂ) × 𝒜.FieldSpace → 𝒜.EndSpace) (L : LocalAddition E2 X.S)
    (k : AlmostComplexStructure E2 X.S) (c : X.nodes → ℂ) (u : 𝒜.FieldSpace) (v : E) : Prop where
  good : 𝒜.GoodData L u
  eq : ∀ i, ∀ z ∈ Disc, ∀ S : ℂ →L[ℝ] ℂ,
    tanF 𝒜 L u i z * ((N (c, u)).1 i).fn z = S * readE (𝒜.ψ i) k.J z - tarJ (J := J) 𝒜 L v u i z * S →
      (tanF 𝒜 L u i z - S) * readE (𝒜.ψ i) k.J z = tarJ (J := J) 𝒜 L v u i z * (tanF 𝒜 L u i z - S)
  formula : ∀ i, ∀ z ∈ Disc, (∀ x, Q.dat hJ0 c u L i z x ∈ (Q.neck hJ0 x).dom 𝒜 L i) ∧
    ((N (c, u)).1 i).fn z = ∑ᶠ x, (Q.neck hJ0 x).nf 𝒜 L i (Q.dat hJ0 c u L i z x)
  maps : ∀ x w, ‖w‖ ≤ 4 * Q.R → 𝒜.psi L u (𝒟.pt x w) ∈ 𝒟₁.disk x 1
  agrees : 𝒟.AgreesOn k
  agrees' : 𝒟₁.AgreesOn (J v)

namespace NeckFrame.IsSolution

variable {Q hJ0} {N : (X.nodes → ℂ) × 𝒜.FieldSpace → 𝒜.EndSpace} {k : AlmostComplexStructure E2 X.S}
  {c : X.nodes → ℂ} {u : 𝒜.FieldSpace} {v : E} (h : Q.IsSolution hJ0 N L k c u v)
include h

/-- In the discs the structure of the source is `i`. -/
lemma readE_source {i : 𝒜.ι} {x : nodalPts X} {z : ℂ} (hz : z ∈ Disc) (hx : (𝒜.ψ i).symm z ∈ 𝒟.cdisk x 1) :
    readE (𝒜.ψ i) k.J z = mulI := by
  have ht := 𝒜.closedBall_subset_target i hz
  rw [readE_congr_point ht (h.agrees x _ hx), ← hJ0]
  exact readE_j (𝒜.hol i) ht

/-- In the discs the structure of the target is `i`. -/
lemma tarJ_eq {i : 𝒜.ι} {x : nodalPts X} {z : ℂ} (hz : z ∈ Disc)
    (hx : (𝒜.ψ i).symm z ∈ 𝒟.cdisk x (4 * Q.R)) : tarJ (J := J) 𝒜 L v u i z = mulI := by
  have ht := 𝒜.closedBall_subset_target i hz
  have hs := (𝒜.ψ i).map_target ht
  have hd : (𝒜.ψ i) ((𝒜.ψ i).symm z) ∈ Disc := by rwa [(𝒜.ψ i).right_inv ht]
  obtain ⟨h1, h2⟩ := h.good.read hs hd
  rw [(𝒜.ψ i).right_inv ht] at h2
  have h3 := h.maps x _ hx.2
  rw [pt_chart hx.1] at h3
  have ht' := (𝒜.ψ i).map_source h1
  rw [tarJ, ← h2, readE_congr_point ht' (A := (J v).J) (B := X.j.J)
    (by rw [(𝒜.ψ i).left_inv h1]; exact h.agrees' x _ (disk_subset_cdisk _ _ h3)), ← hJ0]
  exact readE_j (𝒜.hol i) ht'

/-- **The equation with `S = ∑ S_x`.** -/
lemma commute_sum {i : 𝒜.ι} {z : ℂ} (hz : z ∈ Disc) :
    (tanF 𝒜 L u i z - ∑ᶠ x, (Q.neck hJ0 x).srcS 𝒜 L i (Q.dat hJ0 c u L i z x)) * readE (𝒜.ψ i) k.J z =
      tarJ (J := J) 𝒜 L v u i z *
        (tanF 𝒜 L u i z - ∑ᶠ x, (Q.neck hJ0 x).srcS 𝒜 L i (Q.dat hJ0 c u L i z x)) := by
  classical
  have : Fintype (nodalPts X) := Fintype.ofFinite _
  refine h.eq i z hz _ ?_
  obtain ⟨h1, h2⟩ := h.formula i z hz
  rw [h2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h3 : tanF 𝒜 L u i z * (Q.neck hJ0 x).nf 𝒜 L i (Q.dat hJ0 c u L i z x) = _ :=
    (Q.neck hJ0 x).tanN_mul_nf (h1 x)
  rw [h3]
  by_cases hp : (𝒜.ψ i).symm z ∈ (Q.neck hJ0 x).reg
  · have hp' := hp
    rw [Q.reg_eq] at hp'
    rw [h.readE_source hz (cdisk_mono (by linarith [Q.lt, Q.pos]) hp'),
      h.tarJ_eq hz (cdisk_mono (by linarith [Q.pos]) hp')]
  · rw [(Q.neck hJ0 x).srcS_zero_off hp]
    simp

/-- **Outside of the necks** the map `ψ_u` is holomorphic. -/
theorem holoAt_off {p : X.S} (hp : ∀ x, p ∉ 𝒟.cdisk x (3 * Q.R)) {i : 𝒜.ι} (hi : p ∈ (𝒜.ψ i).source)
    (hd : ‖𝒜.ψ i p‖ < 1) : 𝒜.HoloAt L (J := J) k v u i (𝒜.ψ i p) := by
  have hz : 𝒜.ψ i p ∈ Disc := mem_closedBall_zero_iff.2 hd.le
  have h1 := h.commute_sum (i := i) hz
  have h2 : ∑ᶠ x, (Q.neck hJ0 x).srcS 𝒜 L i (Q.dat hJ0 c u L i (𝒜.ψ i p) x) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun x => (Q.neck hJ0 x).srcS_zero_off ?_
    change (𝒜.ψ i).symm (𝒜.ψ i p) ∉ _
    rw [(𝒜.ψ i).left_inv hi, Q.reg_eq]; exact hp x
  rw [h2, sub_zero] at h1
  exact h1

/-- **In a neck** the derivative of `ψ_x` is complex linear up to the term with `∂̄β`. -/
theorem commute_neck {x : nodalPts X} {w : ℂ} (hw : ‖w‖ < 4 * Q.R) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt ((Q.neck hJ0 x).fx 𝒜 L u) D w ∧
      (D + conjL ((Q.neck hJ0 x).coefN ((Q.neck hJ0 x).fx 𝒜 L u w) ((Q.neck hJ0 x).q0 ((Q.neck hJ0 x).outer 𝒜 L u))
        ((Q.neck hJ0 x).del (c (nodeOf x)) ((Q.neck hJ0 x).outer 𝒜 L u) (𝒟.pt x w)) (𝒟.pt x w))) * mulI =
      mulI * (D + conjL ((Q.neck hJ0 x).coefN ((Q.neck hJ0 x).fx 𝒜 L u w)
        ((Q.neck hJ0 x).q0 ((Q.neck hJ0 x).outer 𝒜 L u))
        ((Q.neck hJ0 x).del (c (nodeOf x)) ((Q.neck hJ0 x).outer 𝒜 L u) (𝒟.pt x w)) (𝒟.pt x w))) := by
  have hw1 : ‖w‖ ≤ 1 := (hw.trans Q.lt).le
  set p := 𝒟.pt x w with hp
  have hps : p ∈ (𝒟.chart x).source := pt_mem_source hw1
  have hpw : 𝒟.chart x p = w := chart_pt hw1
  have hpd : p ∈ 𝒟.cdisk x (4 * Q.R) := pt_mem_cdisk hw1 hw.le
  obtain ⟨i, hi, hd⟩ := 𝒜.cover p
  have hz : 𝒜.ψ i p ∈ Disc := mem_closedBall_zero_iff.2 hd.le
  have hzp : (𝒜.ψ i).symm (𝒜.ψ i p) = p := (𝒜.ψ i).left_inv hi
  have h1 := h.commute_sum (i := i) hz
  have h2 : ∑ᶠ y, (Q.neck hJ0 y).srcS 𝒜 L i (Q.dat hJ0 c u L i (𝒜.ψ i p) y) =
      (Q.neck hJ0 x).srcS 𝒜 L i (Q.dat hJ0 c u L i (𝒜.ψ i p) x) := by
    refine finsum_eq_single _ x fun y hy => (Q.neck hJ0 y).srcS_zero_off ?_
    change (𝒜.ψ i).symm (𝒜.ψ i p) ∉ _
    rw [hzp]
    exact fun h3 => hy (Q.mem_reg_unique hJ0 (cdisk_mono Q.lt.le hpd) h3).symm
  rw [h2, h.readE_source hz (x := x) (by rw [hzp]; exact cdisk_mono Q.lt.le hpd),
    h.tarJ_eq hz (x := x) (by rw [hzp]; exact hpd)] at h1
  have h3 := (Q.neck hJ0 x).hasFDerivAt_neck h.good hi hd hps (h.maps x w hw.le).1 h1
  change ∃ D, HasFDerivAt _ D (𝒟.chart x p) ∧ _ at h3
  rw [hpw, hzp] at h3
  exact h3

end NeckFrame.IsSolution

end Equation

/-! ## 4. The holomorphic function in a neck -/

namespace Neck

variable {k : AlmostComplexStructure E2 X.S} (n : Neck k) (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S)

/-- **The function `g_x(w) = f(w) (1 + β(w) μ(c / w))`** in the neck. -/
def gx (c : ℂ) (u : 𝒜.FieldSpace) (w : ℂ) : ℂ := n.fx 𝒜 L u w * (1 + n.β w * n.muX 𝒜 L u (c / w))

variable {𝒜 L}

/-- In the support of `∂̄β` the number `μ` is `Q(0) / Q(c / w) - 1`. -/
lemma coefN_eq {c : ℂ} (hc : ‖c‖ ≤ n.R ^ 2 / 4) {u : 𝒜.FieldSpace} {w : ℂ} (hw : ‖w‖ ≤ 4 * n.R) (ζ : ℂ)
    (hQ : circQ n.R (c / w) (n.outer 𝒜 L u) ≠ 0) :
    n.coefN ζ (n.q0 (n.outer 𝒜 L u)) (n.del c (n.outer 𝒜 L u) (n.φ.symm w)) (n.φ.symm w) =
      ζ * n.muX 𝒜 L u (c / w) * dbarCut n.β w / (1 + n.β w * n.muX 𝒜 L u (c / w)) := by
  have ht := n.target (mem_closedBall_zero_iff.2 hw)
  have e : ∀ {V : Type} [Zero V] (f : ℂ → V), n.ext0 f (n.φ.symm w) = f w := fun f => by
    rw [ext0, if_pos (n.φ.map_target ht), n.φ.right_inv ht]
  rw [coefN, e, e]
  by_cases hd : dbarCut n.β w = 0
  · rw [hd, mul_zero, mul_zero, zero_div, zero_div]
  obtain ⟨h1, h2⟩ := n.dbarCut_ne hd
  have h3 : muN (n.q0 (n.outer 𝒜 L u)) (n.del c (n.outer 𝒜 L u) (n.φ.symm w)) = n.muX 𝒜 L u (c / w) := by
    have h4 : n.del c (n.outer 𝒜 L u) (n.φ.symm w) =
        circQ n.R (c / w) (n.outer 𝒜 L u) - circQ n.R 0 (n.outer 𝒜 L u) := by
      rw [del, e, n.F_eq c w hc h1 h2, map_sub, sub_apply]; rfl
    rw [muN, h4, muX]
    change _ / (circQ n.R 0 (n.outer 𝒜 L u) + _) = _
    rw [add_sub_cancel, neg_sub, sub_div, div_self hQ]
  rw [h3]

/-- **The function `g_x` is holomorphic.** -/
theorem differentiableAt_gx {c : ℂ} (hc : ‖c‖ ≤ n.R ^ 2 / 4) {u : 𝒜.FieldSpace} {w : ℂ} (hw : ‖w‖ < 4 * n.R)
    (hcw : ‖c / w‖ < n.R) (h0 : w ≠ 0 ∨ c = 0) (hQ : circQ n.R (c / w) (n.outer 𝒜 L u) ≠ 0)
    (h1 : 1 + n.β w * n.muX 𝒜 L u (c / w) ≠ 0)
    (hD : ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (n.fx 𝒜 L u) D w ∧
      (D + conjL (n.coefN (n.fx 𝒜 L u w) (n.q0 (n.outer 𝒜 L u))
        (n.del c (n.outer 𝒜 L u) (n.φ.symm w)) (n.φ.symm w))) * mulI =
      mulI * (D + conjL (n.coefN (n.fx 𝒜 L u w) (n.q0 (n.outer 𝒜 L u))
        (n.del c (n.outer 𝒜 L u) (n.φ.symm w)) (n.φ.symm w)))) :
    DifferentiableAt ℂ (n.gx 𝒜 L c u) w := by
  obtain ⟨D, hD1, hD2⟩ := hD
  rw [n.coefN_eq hc hw.le _ hQ] at hD2
  have h2 : DifferentiableAt ℂ (fun w => c / w) w := by
    rcases h0 with h0 | rfl
    · exact (differentiableAt_const c).div differentiableAt_id h0
    · simp only [zero_div]; exact differentiableAt_const _
  have h3 : DifferentiableAt ℂ (fun w => n.muX 𝒜 L u (c / w)) w := by
    have h4 : DifferentiableAt ℂ (fun ξ => n.muX 𝒜 L u ξ) (c / w) :=
      ((differentiableAt_const _).div (hasDerivAt_circQ hcw _) hQ).sub_const 1
    exact DifferentiableAt.comp w (g := fun ξ => n.muX 𝒜 L u ξ) h4 h2
  exact hasDerivAt_cutoff hD1 h3 (n.smooth_β.differentiable (by simp) w) h1 hD2

/-- Near the boundary of the disc `g_x = f`. -/
lemma gx_eq {c : ℂ} {u : 𝒜.FieldSpace} {w : ℂ} (hw : 3 * n.R < ‖w‖) : n.gx 𝒜 L c u w = n.fx 𝒜 L u w := by
  have h1 : n.β w = 0 := by
    by_contra h
    exact absurd (n.β_supp w (subset_tsupport _ h)) (not_le.2 hw)
  rw [gx, h1]; simp

end Neck

/-! ## 5. The product formula -/

section Product

variable {𝒟 𝒟₁ : SmallDiskStructure X} {Q : NeckFrame 𝒟 𝒟₁} {hJ0 : J 0 = X.j} {𝒜 : DiscAtlas (J 0) Z}
  {L : LocalAddition E2 X.S} {N : (X.nodes → ℂ) × 𝒜.FieldSpace → 𝒜.EndSpace}
  {k : AlmostComplexStructure E2 X.S} {c : X.nodes → ℂ} {u : 𝒜.FieldSpace} {v : E}

namespace NeckFrame.IsSolution

variable (h : Q.IsSolution hJ0 N L k c u v)
include h

/-- The conditions for the values on the circles. -/
lemma readOK (x : nodalPts X) : 𝒜.ReadOK L (Q.neck hJ0 x).φ₁' (Q.neck hJ0 x).circγ u :=
  ⟨h.good, fun θ => (h.maps (partner x) _ (mem_closedBall_zero_iff.1 ((Q.neck hJ0 x).circle_mem θ))).1⟩

/-- In the smaller disc the function `f` is holomorphic. -/
lemma differentiableOn_fx (x : nodalPts X) :
    DifferentiableOn ℂ ((Q.neck hJ0 x).fx 𝒜 L u) (ball 0 (2 * Q.R)) := fun w hw => by
  have hw' := mem_ball_zero_iff.1 hw
  have hR := Q.pos
  obtain ⟨D, h1, h2⟩ := h.commute_neck (x := x) (w := w) (by linarith)
  have h3 : (Q.neck hJ0 x).ext0 (dbarCut (Q.neck hJ0 x).β) (𝒟.pt x w) = 0 := by
    have hw1 : ‖w‖ ≤ 1 := by linarith [Q.lt]
    have h4 : (Q.neck hJ0 x).ext0 (dbarCut (Q.neck hJ0 x).β) (𝒟.pt x w) = dbarCut (Q.neck hJ0 x).β w := by
      rw [Neck.ext0]
      refine (if_pos (pt_mem_source hw1)).trans ?_
      exact congrArg _ (chart_pt hw1)
    rw [h4]
    by_contra h5
    exact absurd ((Q.neck hJ0 x).dbarCut_ne h5).1 (not_le.2 hw')
  rw [Neck.coefN, h3, mul_zero, zero_div, show conjL 0 = 0 from by ext1 w; simp, add_zero] at h2
  exact (hasDerivAt_of_comm h1 h2).differentiableAt.differentiableWithinAt

/-- **`ξ Q_x(ξ) = f_y(ξ)`** for the partner `y` of `x`. -/
theorem mul_circQ (hZ : nodalPts X ⊆ Z) (x : nodalPts X) {ξ : ℂ} (hξ : ‖ξ‖ < Q.R) :
    ξ * circQ Q.R ξ ((Q.neck hJ0 x).outer 𝒜 L u) = (Q.neck hJ0 (partner x)).fx 𝒜 L u ξ := by
  refine (circQ_mul Q.pos hξ (R' := 2 * Q.R) (by linarith [Q.pos]) (h.differentiableOn_fx (partner x)) ?_
    fun θ => ?_).1
  · refine Neck.fx_zero _ _ _ _ (hZ ?_) (Q.neck hJ0 x).zero'
    change 𝒟.pt (partner x) 0 ∈ _
    rw [pt_zero]; exact (partner x).2
  · rw [Neck.outer, (h.readOK x).apply]; rfl

lemma mul_circQ' (hZ : nodalPts X ⊆ Z) (x : nodalPts X) {ξ : ℂ} (hξ : ‖ξ‖ < Q.R) :
    ξ * circQ Q.R ξ ((Q.neck hJ0 (partner x)).outer 𝒜 L u) = (Q.neck hJ0 x).fx 𝒜 L u ξ := by
  have h1 := h.mul_circQ hZ (partner x) hξ
  rwa [partner_partner] at h1

/-- **The product formula**: `g_x(w) g_y(w') = c Q_x(0) Q_y(0)` for `w w' = c`. -/
theorem gx_mul (hZ : nodalPts X ⊆ Z) (x : nodalPts X) {w w' : ℂ} (hc : w * w' ≠ 0) (hw : ‖w‖ < Q.R)
    (hw' : ‖w'‖ < Q.R) (h1 : circQ Q.R w' ((Q.neck hJ0 x).outer 𝒜 L u) ≠ 0)
    (h2 : circQ Q.R w ((Q.neck hJ0 (partner x)).outer 𝒜 L u) ≠ 0) :
    (Q.neck hJ0 x).gx 𝒜 L (w * w') u w * (Q.neck hJ0 (partner x)).gx 𝒜 L (w * w') u w' =
      w * w' * (circQ Q.R 0 ((Q.neck hJ0 x).outer 𝒜 L u) *
        circQ Q.R 0 ((Q.neck hJ0 (partner x)).outer 𝒜 L u)) := by
  have hw0 : w ≠ 0 := left_ne_zero_of_mul hc
  have hw0' : w' ≠ 0 := right_ne_zero_of_mul hc
  have hR := Q.pos
  have b1 : (Q.neck hJ0 x).β w = 1 := (Q.neck hJ0 x).β_one w (hw.le.trans (by
    change Q.R ≤ 2 * Q.R; linarith))
  have b2 : (Q.neck hJ0 (partner x)).β w' = 1 := (Q.neck hJ0 (partner x)).β_one w' (hw'.le.trans (by
    change Q.R ≤ 2 * Q.R; linarith))
  rw [Neck.gx, Neck.gx, b1, b2, mul_div_cancel_left₀ _ hw0, mul_div_cancel_right₀ _ hw0', ← h.mul_circQ hZ x hw',
    ← h.mul_circQ' hZ x hw, Neck.muX, Neck.muX]
  change w * circQ Q.R w _ * (1 + ((1 : ℝ) : ℂ) * (circQ Q.R 0 _ / circQ Q.R w' _ - 1)) *
    (w' * circQ Q.R w' _ * (1 + ((1 : ℝ) : ℂ) * (circQ Q.R 0 _ / circQ Q.R w _ - 1))) = _
  rw [Complex.ofReal_one]
  field_simp
  ring

end NeckFrame.IsSolution

end Product

end GWMemoir.General
