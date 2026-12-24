import GWMemoir.General.DomainFamilyNeck

/-!
# The perturbation in a neck as a map between Banach spaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19: the change of the plumbing coordinates.

## Main results

* `HolChart.hasDerivAt_change`: changes of holomorphic charts are holomorphic with nonzero derivative.
* `Neck.outer`, `Neck.q0`, `Neck.del`: the values of `ψ_y` on the circle, `Q(0)` and `Q(c / w) - Q(0)`.
* `Neck.surf`, `Neck.smoothField_surf`: `N` for smooth fields, as a smooth field of endomorphisms.
* `Neck.exists_holderF`: the kernel in the Hölder spaces.
* **`Neck.exists_neckMap`**: `N(c, u)` as a smooth map near `(0, 0)` into the space of fields of
  endomorphisms, with `N(0, u) = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S} {k : AlmostComplexStructure E2 X.S}

/-! ## 1. Complex derivatives -/

/-- A real derivative which commutes with `i` is a complex derivative. -/
lemma hasDerivAt_of_comm {f : ℂ → ℂ} {T : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f T z)
    (hT : T * mulI = mulI * T) : HasDerivAt f (T 1) z := by
  have h1 : ∀ w, T w = w * T 1 := fun w => by
    have h2 : T Complex.I = Complex.I * T 1 := by
      have := congrArg (fun S : ℂ →L[ℝ] ℂ => S 1) hT
      simpa [mulI_apply] using this
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, h2, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im w]
    ring
  refine hasDerivAt_iff_hasFDerivAt.2 ?_
  refine hasFDerivAt_of_restrictScalars ℝ h (ContinuousLinearMap.ext fun w => ?_)
  change w • T 1 = T w
  rw [h1 w, smul_eq_mul]

/-- The differentials of holomorphic charts are complex linear. -/
lemma HolChart.dc_comp_dci_comm {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart k φ) (hψ : HolChart k ψ)
    {x : X.S} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    ((dc ψ x).comp (dci φ x)) * mulI = mulI * ((dc ψ x).comp (dci φ x)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  change dc ψ x (dci φ x (Complex.I * w)) = Complex.I * dc ψ x (dci φ x w)
  rw [hφ.dci_I hx]
  exact hψ.holo x hx' _

/-- **The change of holomorphic charts** is holomorphic, with nonzero derivative. -/
theorem HolChart.hasDerivAt_change {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart k φ)
    (hψ : HolChart k ψ) {x : X.S} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt (fun z => ψ (φ.symm z)) a (φ x) := by
  refine ⟨_, fun h => ?_, hasDerivAt_of_comm (hφ.smoothChart.hasFDerivAt_change hψ.smoothChart hx hx')
    (hφ.dc_comp_dci_comm hψ hx hx')⟩
  have h1 := congrArg (fun v => dc φ x (dci ψ x v)) h
  change dc φ x (dci ψ x (dc ψ x (dci φ x 1))) = dc φ x (dci ψ x 0) at h1
  rw [hψ.smoothChart.dci_dc hx', hφ.smoothChart.dc_dci hx, map_zero, map_zero] at h1
  exact one_ne_zero h1

namespace Neck

variable (n : Neck k) (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S)

/-! ## 2. The values on the circle -/

lemma circle_mem (θ : ℝ) : circleMap 0 n.R θ ∈ closedBall (0 : ℂ) (4 * n.R) := by
  rw [mem_closedBall_zero_iff]
  simp only [norm_circleMap_zero, abs_of_pos n.pos]; linarith [n.pos]

/-- The circle `|w'| = R` at the partner. -/
def circγ : C(Ang, X.S) := ⟨fun θ => n.φ'.symm (circleMap 0 n.R θ),
  n.φ'.continuousOn_symm.comp_continuous ((continuous_circleMap 0 n.R).comp continuous_subtype_val)
    fun θ => n.target' (n.circle_mem θ)⟩

lemma circγ_mem (θ : Ang) : n.circγ θ ∈ n.φ₁'.source := n.maps' _ (n.circle_mem θ)

/-- **The values of `ψ_y` on the circle.** -/
def outer (u : 𝒜.FieldSpace) : C(Ang, ℂ) := 𝒜.readC L n.φ₁' n.circγ u

/-- `Q(0)`. -/
def q0 (g : C(Ang, ℂ)) : ℂ := circInt (circK n.R 0) g

/-- `Q(c / w) - Q(0)`, multiplied by a cut-off function. -/
def del (c : ℂ) (g : C(Ang, ℂ)) (p : X.S) : ℂ := circInt (n.ext0 (fun w => n.F (c, w)) p) g

lemma eventually_outer : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, 𝒜.ReadOK L n.φ₁' n.circγ u :=
  𝒜.eventually_readOK L n.circγ_mem

lemma contDiffAt_outer {u : 𝒜.FieldSpace} (hu : ∀ᶠ v in 𝓝 u, 𝒜.ReadOK L n.φ₁' n.circγ v) :
    ContDiffAt ℝ ∞ (n.outer 𝒜 L) u := 𝒜.contDiffAt_readC n.hol₁'.smoothChart hu

/-- The transition `z' ∘ w'⁻¹`. -/
def trans' (w : ℂ) : ℂ := n.φ₁' (n.φ'.symm w)

lemma hasDerivAt_trans' {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (4 * n.R)) :
    ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt n.trans' a w := by
  have h1 := n.hol'.hasDerivAt_change n.hol₁' (n.φ'.map_target (n.target' hw)) (n.maps' w hw)
  rwa [n.φ'.right_inv (n.target' hw)] at h1

/-- For the identity `Q(0)` is the derivative of the change of coordinates. -/
theorem q0_zero_ne : n.q0 (n.outer 𝒜 L 0) ≠ 0 := by
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) (4 * n.R) := mem_closedBall_self (by linarith [n.pos])
  have hOK := (n.eventually_outer 𝒜 L).self_of_nhds
  have hg : ∀ θ, n.outer 𝒜 L 0 θ = n.trans' (circleMap 0 n.R θ) := fun θ => by
    rw [outer, hOK.apply]
    have : 𝒜.psi L 0 (n.circγ θ) = n.circγ θ := by
      change L.ex ⟨_, 𝒜.vecAt _ 0⟩ = _
      rw [map_zero]; exact L.ex_zero _
    rw [this]; rfl
  have h1 := (circQ_mul n.pos (ξ := 0) (by rw [norm_zero]; exact n.pos) (h := n.trans') (R' := 4 * n.R)
    (by linarith [n.pos]) (fun w hw => by
      obtain ⟨a, -, ha⟩ := n.hasDerivAt_trans' (ball_subset_closedBall hw)
      exact ha.differentiableAt.differentiableWithinAt) n.zero' hg).2
  change circQ n.R 0 _ ≠ 0
  rw [h1]
  obtain ⟨a, ha0, ha⟩ := n.hasDerivAt_trans' hz
  rw [ha.deriv]; exact ha0

/-! ## 3. The field on the surface -/

/-- **The field `N`** for a map `ψ_V` with the values `g` on the circle. -/
def surf (V : X.S → E2) (c : ℂ) (g : C(Ang, ℂ)) (p : X.S) : E2 →L[ℝ] E2 :=
  Ring.inverse (expTan L V p) * (dci n.φ₁ (expId L V p)).comp ((rhoMap
    (n.coefN (n.φ₁ (expId L V p)) (n.q0 g) (n.del c g p) p)).comp (dc n.φ p))

/-- The data of a smooth field at the point `z` of the disc `i`. -/
def dataN (i : 𝒜.ι) (V : X.S → E2) (c : ℂ) (g : C(Ang, ℂ)) (z : ℂ) : NData :=
  (z, readV (𝒜.ψ i) V z, fderiv ℝ (readV (𝒜.ψ i) V) z, n.q0 g, n.del c g ((𝒜.ψ i).symm z))

variable {𝒜 L}

/-- **The reading of the field** is the formula. -/
theorem readE_surf {i : 𝒜.ι} {V : X.S → E2} {c : ℂ} {g : C(Ang, ℂ)} {p : X.S} (hp : p ∈ (𝒜.ψ i).source)
    (hV : DifferentiableAt ℝ (readV (𝒜.ψ i) V) (𝒜.ψ i p))
    (hd : n.dataN 𝒜 i V c g (𝒜.ψ i p) ∈ n.dom 𝒜 L i) :
    readE (𝒜.ψ i) (n.surf L V c g) (𝒜.ψ i p) = n.nf 𝒜 L i (n.dataN 𝒜 i V c g (𝒜.ψ i p)) := by
  set z := 𝒜.ψ i p with hz
  set a := n.dataN 𝒜 i V c g z with ha
  have hs := 𝒜.smooth i
  have hzp : (𝒜.ψ i).symm z = p := (𝒜.ψ i).left_inv hp
  have hadd : (z, readV (𝒜.ψ i) V z) ∈ addDom L (𝒜.ψ i) := hd.1
  have he := expId_mem_source (V := V) hs hp hadd
  have hT : expTan L V p = (dci (𝒜.ψ i) (expId L V p)).comp ((tanN 𝒜 L i a).comp (dc (𝒜.ψ i) p)) :=
    (hasMFDerivAt_expId (E := ℝ) (K := fun _ => 0) (v := 0) hs hp hV hadd).mfderiv
  have himg : imgPt 𝒜 L i a = expId L V p := by
    change (𝒜.ψ i).symm (exR L (𝒜.ψ i) (z, readV (𝒜.ψ i) V z)) = _
    rw [hz, ← expId_read hs _ hp, (𝒜.ψ i).left_inv he]
  have hy : (𝒜.ψ i).symm (exR L (𝒜.ψ i) (a.1, a.2.1)) = expId L V p := himg
  obtain ⟨U, hU⟩ := hd.2.1
  have hinv : Ring.inverse (expTan L V p) =
      (dci (𝒜.ψ i) p).comp ((Ring.inverse (tanN 𝒜 L i a)).comp (dc (𝒜.ψ i) (expId L V p))) := by
    have e1 : ∀ w, dc (𝒜.ψ i) p (dci (𝒜.ψ i) p w) = w := hs.dc_dci hp
    have e2 : ∀ w, dci (𝒜.ψ i) p (dc (𝒜.ψ i) p w) = w := hs.dci_dc hp
    have e3 : ∀ w, dc (𝒜.ψ i) (expId L V p) (dci (𝒜.ψ i) (expId L V p) w) = w := hs.dc_dci he
    have e4 : ∀ w, dci (𝒜.ψ i) (expId L V p) (dc (𝒜.ψ i) (expId L V p) w) = w := hs.dci_dc he
    have e5 : ∀ w, (U : ℂ →L[ℝ] ℂ) ((↑U⁻¹ : ℂ →L[ℝ] ℂ) w) = w := fun w =>
      congrArg (fun S : ℂ →L[ℝ] ℂ => S w) U.mul_inv
    have e6 : ∀ w, (↑U⁻¹ : ℂ →L[ℝ] ℂ) ((U : ℂ →L[ℝ] ℂ) w) = w := fun w =>
      congrArg (fun S : ℂ →L[ℝ] ℂ => S w) U.inv_mul
    let W : (E2 →L[ℝ] E2)ˣ :=
      ⟨(dci (𝒜.ψ i) (expId L V p)).comp ((U : ℂ →L[ℝ] ℂ).comp (dc (𝒜.ψ i) p)),
        (dci (𝒜.ψ i) p).comp ((↑U⁻¹ : ℂ →L[ℝ] ℂ).comp (dc (𝒜.ψ i) (expId L V p))),
        ContinuousLinearMap.ext fun w => by
          change dci (𝒜.ψ i) (expId L V p) ((U : ℂ →L[ℝ] ℂ) (dc (𝒜.ψ i) p (dci (𝒜.ψ i) p
            ((↑U⁻¹ : ℂ →L[ℝ] ℂ) (dc (𝒜.ψ i) (expId L V p) w))))) = w
          rw [e1, e5, e4],
        ContinuousLinearMap.ext fun w => by
          change dci (𝒜.ψ i) p ((↑U⁻¹ : ℂ →L[ℝ] ℂ) (dc (𝒜.ψ i) (expId L V p) (dci (𝒜.ψ i) (expId L V p)
            ((U : ℂ →L[ℝ] ℂ) (dc (𝒜.ψ i) p w))))) = w
          rw [e3, e6, e2]⟩
    rw [hT, ← hU, Ring.inverse_unit]
    exact Ring.inverse_unit W
  refine ContinuousLinearMap.ext fun w => ?_
  rw [hz, readE_apply hp]
  change dc (𝒜.ψ i) p (Ring.inverse (expTan L V p) (dci n.φ₁ (expId L V p) (rhoMap
    (n.coefN (n.φ₁ (expId L V p)) (n.q0 g) (n.del c g p) p) (dc n.φ p (dci (𝒜.ψ i) p w))))) = _
  rw [hinv]
  change dc (𝒜.ψ i) p (dci (𝒜.ψ i) p (Ring.inverse (tanN 𝒜 L i a) _)) = _
  rw [hs.dc_dci hp]
  change _ = Ring.inverse (tanN 𝒜 L i a) (dc (𝒜.ψ i) ((𝒜.ψ i).symm (exR L (𝒜.ψ i) (a.1, a.2.1)))
    (dci n.φ₁ ((𝒜.ψ i).symm (exR L (𝒜.ψ i) (a.1, a.2.1))) (rhoMap (n.coefN (n.φ₁ (imgPt 𝒜 L i a)) (n.q0 g)
      (n.del c g ((𝒜.ψ i).symm z)) ((𝒜.ψ i).symm z)) (dc n.φ ((𝒜.ψ i).symm z)
        (dci (𝒜.ψ i) ((𝒜.ψ i).symm z) w)))))
  rw [hy, himg, hzp]
  rfl

lemma F_ne {c w : ℂ} (h : n.F (c, w) ≠ 0) : ‖w‖ ≤ 4 * n.R := (n.F_supp c w h).2

/-- `del` is smooth in the parameter and the point. -/
lemma contDiffAt_extF {i : 𝒜.ι} (c : ℂ) {z : ℂ} (hz : z ∈ (𝒜.ψ i).target) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => n.ext0 (fun w => n.F (q.1, w)) ((𝒜.ψ i).symm q.2)) (c, z) :=
  n.ext0_smooth n.smooth_F (fun _ _ h => n.F_ne h) (𝒜.smooth i) hz

/-- **`N` is a smooth field** for smooth `V` with small data. -/
theorem smoothField_surf {V : X.S → E2} (hV : SmoothVectorField V) {c : ℂ} {g : C(Ang, ℂ)}
    (h : ∀ i, ∀ z ∈ Disc, n.dataN 𝒜 i V c g z ∈ n.dom 𝒜 L i) : SmoothField (n.surf L V c g) := by
  refine smoothField_of_read (F := ℂ) fun x => ?_
  obtain ⟨i, hx, hd⟩ := 𝒜.cover x
  have hd' : 𝒜.ψ i x ∈ Disc := mem_closedBall_zero_iff.2 hd.le
  have hs := 𝒜.smooth i
  refine ⟨𝒜.ψ i, hs, hx, ?_⟩
  have h1 : ContDiffAt ℝ ∞ (readV (𝒜.ψ i) V) (𝒜.ψ i x) := hV.read hs hx
  have h2 : ContDiffAt ℝ ∞ (fun z => n.del c g ((𝒜.ψ i).symm z)) (𝒜.ψ i x) := by
    have h3 := ContDiffAt.comp (𝒜.ψ i x) (f := fun z : ℂ => (c, z)) (n.contDiffAt_extF (i := i) c
      (𝒜.closedBall_subset_target i hd')) (contDiffAt_const.prodMk contDiffAt_id)
    exact (circInt.flip g).contDiff.contDiffAt.comp (𝒜.ψ i x) h3
  have h4 : ContDiffAt ℝ ∞ (n.dataN 𝒜 i V c g) (𝒜.ψ i x) :=
    contDiffAt_id.prodMk (h1.prodMk ((h1.fderiv_right (m := ∞) (by simp)).prodMk
      (contDiffAt_const.prodMk h2)))
  refine ((n.contDiffAt_nf (h i _ hd')).comp (𝒜.ψ i x) h4).congr_of_eventuallyEq ?_
  filter_upwards [(𝒜.ψ i).open_target.mem_nhds ((𝒜.ψ i).map_source hx),
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hd)] with z hz hzd
  have h5 := (𝒜.ψ i).map_target hz
  have h6 := n.readE_surf (L := L) (V := V) (c := c) (g := g) h5
    ((hV.read hs h5).differentiableAt (by simp))
    (by rw [(𝒜.ψ i).right_inv hz]; exact h i z (ball_subset_closedBall hzd))
  rw [(𝒜.ψ i).right_inv hz] at h6
  exact h6

/-! ## 4. The map between the Banach spaces -/

variable (𝒜)

/-- The kernel read in the disc `i`, a smooth function of `c` with values in a Hölder space. -/
theorem exists_holderF (i : 𝒜.ι) : ∃ H : ℂ → HolderSpace C(Ang, ℂ), ContDiff ℝ ∞ H ∧
    ∀ c, ∀ z ∈ Disc, (H c).fn z = n.ext0 (fun w => n.F (c, w)) ((𝒜.ψ i).symm z) := by
  obtain ⟨κ, h1, h2, h3⟩ := exists_annulus_cutoff (show (-1 : ℝ) < 0 by norm_num)
    (show (1 : ℝ) < 3 / 2 by norm_num)
  let Φ : ℂ × ℂ → C(Ang, ℂ) := fun q => κ q.2 • n.ext0 (fun w => n.F (q.1, w)) ((𝒜.ψ i).symm q.2)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_infty.2 fun N => by
    refine contDiff_cutMul (((h1.comp contDiff_snd)).of_le (WithTop.coe_le_coe.2 le_top)) fun q hq => ?_
    have h4 : q.2 ∈ tsupport κ := by
      have h5 : closure (support fun q : ℂ × ℂ => κ q.2) ⊆ Prod.snd ⁻¹' tsupport κ :=
        closure_minimal (fun q hq => subset_tsupport _ hq) ((isClosed_tsupport κ).preimage continuous_snd)
      exact h5 hq
    refine (n.contDiffAt_extF (i := i) q.1 (𝒜.target i ?_)).of_le (WithTop.coe_le_coe.2 le_top)
    exact mem_closedBall_zero_iff.2 ((h3 _ h4).2.trans (by norm_num))
  have hR : ∀ a z, (2 : ℝ) < ‖z‖ → Φ (a, z) = 0 := fun a z hz => by
    have : κ z = 0 := by
      by_contra h
      linarith [(h3 z (subset_tsupport _ h)).2]
    change κ z • _ = _
    rw [this, zero_smul]
  obtain ⟨h, -⟩ := contDiff_holderSlice (n := 0) (hΦ.of_le (WithTop.coe_le_coe.2 le_top)) hR
  refine ⟨fun c => HolderSpace.mk (fun z => Φ (c, z)) (h c), contDiff_infty.2 fun N => ?_, fun c z hz => ?_⟩
  · obtain ⟨h', h5⟩ := contDiff_holderSlice (n := N) (hΦ.of_le (WithTop.coe_le_coe.2 le_top)) hR
    exact h5
  · rw [HolderSpace.fn_mk _ hz]
    change κ z • _ = _
    rw [h2 z (norm_nonneg z) (mem_closedBall_zero_iff.1 hz), one_smul]

variable (L)

/-- The data `(z, u(z), Du(z), Q(0), Q - Q(0))` for an element of the space of fields. -/
def dataF (i : 𝒜.ι) (a : ℂ × 𝒜.FieldSpace) (z : ℂ) : NData :=
  (z, (a.2.1 i).1.fn z, (a.2.1 i).2.fn z, n.q0 (n.outer 𝒜 L a.2),
    n.del a.1 (n.outer 𝒜 L a.2) ((𝒜.ψ i).symm z))

/-- **The perturbation as a smooth map.**  Near `(0, 0)` there is a smooth map `N(c, u)` with values in the
fields of endomorphisms, with the given formula in the discs and `N(0, u) = 0`. -/
theorem exists_neckMap : ∃ N : ℂ × 𝒜.FieldSpace → 𝒜.EndSpace,
    (∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), ContDiffAt ℝ ∞ N a) ∧
    (∀ᶠ u in 𝓝 (0 : 𝒜.FieldSpace), N (0, u) = 0) ∧
    ∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), ∀ i, ∀ z ∈ Disc, n.dataF 𝒜 L i a z ∈ n.dom 𝒜 L i ∧
      ((N a).1 i).fn z = n.nf 𝒜 L i (n.dataF 𝒜 L i a z) := by
  set q := n.q0 (n.outer 𝒜 L 0) with hq
  have hq0 : q ≠ 0 := n.q0_zero_ne 𝒜 L
  have hK : IsCompact (baseN q '' Disc) := (isCompact_closedBall (0 : ℂ) 1).image (by unfold baseN; fun_prop)
  choose M hM ε hε hMε using fun i => exists_contDiff_extension hK (n.isOpen_dom (𝒜 := 𝒜) (L := L) i)
    (by rintro - ⟨z, hz, rfl⟩; exact n.baseN_mem hq0 (𝒜.closedBall_subset_target i hz))
    (fun a ha => n.contDiffAt_nf ha)
  choose H hH hHf using n.exists_holderF 𝒜
  have hsnd : Tendsto (fun a : ℂ × 𝒜.FieldSpace => a.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto _
  -- smoothness of the values on the circle
  have ho : ∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), ContDiffAt ℝ ∞ (fun a : ℂ × 𝒜.FieldSpace => n.outer 𝒜 L a.2) a := by
    filter_upwards [hsnd.eventually (n.eventually_outer 𝒜 L).eventually_nhds] with a ha
    exact ContDiffAt.comp a (g := n.outer 𝒜 L) (n.contDiffAt_outer 𝒜 L ha) contDiffAt_snd
  -- the tuples as Hölder functions
  let tupN : ∀ i, ℂ × 𝒜.FieldSpace → HolderSpace NData := fun i a =>
    HolderSpace.pair (idHolder, HolderSpace.pair ((a.2.1 i).1, HolderSpace.pair ((a.2.1 i).2,
      HolderSpace.pair (HolderSpace.const (n.q0 (n.outer 𝒜 L a.2)),
        HolderSpace.bilin circInt (H i a.1) (HolderSpace.const (n.outer 𝒜 L a.2))))))
  have htup : ∀ i a, ∀ z ∈ Disc, (tupN i a).fn z = n.dataF 𝒜 L i a z := fun i a z hz => by
    change (HolderSpace.pair _).fn z = _
    rw [HolderSpace.pair_fn _ _ hz, HolderSpace.pair_fn _ _ hz, HolderSpace.pair_fn _ _ hz,
      HolderSpace.pair_fn _ _ hz, idHolder_fn hz, HolderSpace.const_fn _ hz, HolderSpace.bilin_fn _ _ _ hz,
      HolderSpace.const_fn _ hz, hHf i a.1 z hz]
    rfl
  have hts : ∀ i, ∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), ContDiffAt ℝ ∞ (tupN i) a := fun i => by
    filter_upwards [ho] with a ha
    let P : ℂ × 𝒜.FieldSpace →L[ℝ] HolderSpace ℂ × HolderSpace (ℂ →L[ℝ] ℂ) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : 𝒜.ι => HolderSpace ℂ × HolderSpace (ℂ →L[ℝ] ℂ))
        i).comp 𝒜.FieldSpace.subtypeL).comp (ContinuousLinearMap.snd ℝ _ _)
    have h1 : ContDiffAt ℝ ∞ (fun a : ℂ × 𝒜.FieldSpace => (a.2.1 i).1) a :=
      (contDiff_fst.comp P.contDiff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun a : ℂ × 𝒜.FieldSpace => (a.2.1 i).2) a :=
      (contDiff_snd.comp P.contDiff).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun a : ℂ × 𝒜.FieldSpace =>
        (HolderSpace.const (n.q0 (n.outer 𝒜 L a.2)) : HolderSpace ℂ)) a :=
      (HolderSpace.const.comp (circInt (circK n.R 0))).contDiff.contDiffAt.comp a ha
    have h4 : ContDiffAt ℝ ∞ (fun a : ℂ × 𝒜.FieldSpace =>
        HolderSpace.bilin circInt (H i a.1) (HolderSpace.const (n.outer 𝒜 L a.2))) a := by
      have h5 : ContDiffAt ℝ ∞ (fun a : ℂ × 𝒜.FieldSpace => HolderSpace.bilin circInt (H i a.1)) a :=
        ((HolderSpace.bilin circInt).contDiff.comp ((hH i).comp contDiff_fst)).contDiffAt
      exact h5.clm_apply (HolderSpace.const.contDiff.contDiffAt.comp a ha)
    exact HolderSpace.pair.contDiff.contDiffAt.comp a (contDiffAt_const.prodMk
      (HolderSpace.pair.contDiff.contDiffAt.comp a (h1.prodMk
        (HolderSpace.pair.contDiff.contDiffAt.comp a (h2.prodMk
          (HolderSpace.pair.contDiff.contDiffAt.comp a (h3.prodMk h4)))))))
  -- the tuples are near those of the identity
  have hnear : ∀ i, ∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), ∀ z ∈ Disc,
      dist (n.dataF 𝒜 L i a z) (baseN q z) < ε i := fun i => by
    have h1 := (hts i).self_of_nhds.continuousAt
    have h2 : ∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), ‖tupN i a - tupN i (0, 0)‖ < ε i := by
      have h3 := (h1.sub continuousAt_const).norm (f := fun a => tupN i a - tupN i (0, 0))
      exact h3.eventually_lt continuousAt_const (by rw [sub_self, norm_zero]; exact hε i)
    filter_upwards [h2] with a ha z hz
    have h4 : (tupN i (0, 0)).fn z = baseN q z := by
      rw [htup i _ z hz]
      refine Prod.ext rfl (Prod.ext (HolderSpace.fn_zero z) (Prod.ext (HolderSpace.fn_zero z) (Prod.ext rfl ?_)))
      change circInt (n.ext0 (fun w => n.F (0, w)) _) _ = 0
      have h5 : n.ext0 (fun w => n.F (0, w)) ((𝒜.ψ i).symm z) = 0 := by
        rw [ext0]; split_ifs
        · exact n.F_zero _
        · rfl
      rw [h5, map_zero]; rfl
    have h6 := HolderSpace.norm_fn_le (tupN i a - tupN i (0, 0)) z
    rw [HolderSpace.fn_sub, h4, htup i a z hz] at h6
    rw [dist_eq_norm]
    exact h6.trans_lt ha
  -- the map into the ambient space
  let NA : ℂ × 𝒜.FieldSpace → 𝒜.FormAmb := fun a i =>
    HolderSpace.superpose (M i) ((hM i).of_le (by simp)) (tupN i a)
  have hNA : ∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), ContDiffAt ℝ ∞ NA a := by
    filter_upwards [eventually_all.2 hts] with a ha
    exact contDiffAt_pi.2 fun i => (HolderSpace.contDiff_superpose (hM i)).contDiffAt.comp a (ha i)
  have hNAf : ∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), ∀ i, ∀ z ∈ Disc, n.dataF 𝒜 L i a z ∈ n.dom 𝒜 L i ∧
      (NA a i).fn z = n.nf 𝒜 L i (n.dataF 𝒜 L i a z) := by
    filter_upwards [eventually_all.2 hnear] with a ha i z hz
    obtain ⟨h1, h2⟩ := hMε i _ (mem_image_of_mem _ hz) _ (ha i z hz)
    refine ⟨h1, ?_⟩
    change (HolderSpace.superpose _ _ _).fn z = _
    rw [HolderSpace.superpose_fn _ _ _ hz, htup i a z hz, h2]
  -- the values lie in the space of fields
  have hall := (hNA.and hNAf).and (hsnd.eventually (n.eventually_outer 𝒜 L))
  obtain ⟨O, hO, hOo, hO0⟩ := _root_.eventually_nhds_iff.1 hall
  have hmem : ∀ a ∈ O, NA a ∈ 𝒜.EndSpace := fun a ha => by
    have hι : Continuous fun u : 𝒜.FieldSpace => (a.1, u) := by fun_prop
    -- a continuous map which agrees with `NA` on `O`
    have hcl : a ∈ closure {b | b ∈ O ∧ ∃ V : gammaSub Z, b = (a.1, 𝒜.toField V)} := by
      refine mem_closure_iff_nhds.2 fun t ht => ?_
      have h1 : {u : 𝒜.FieldSpace | (a.1, u) ∈ t ∩ O} ∈ 𝓝 a.2 :=
        hι.continuousAt.preimage_mem_nhds (inter_mem ht (hOo.mem_nhds ha))
      obtain ⟨_, h2, V, rfl⟩ := mem_closure_iff_nhds.1 (𝒜.denseRange_toField a.2) _ h1
      exact ⟨_, h2.1, h2.2, V, rfl⟩
    have hc : ContinuousAt NA a := (hO a ha).1.1.continuousAt
    refine (Submodule.isClosed_topologicalClosure _).closure_subset_iff.2 ?_
      (hc.continuousWithinAt.mem_closure_image hcl)
    rintro - ⟨b, ⟨hb, V, rfl⟩, rfl⟩
    obtain ⟨⟨-, h1⟩, h2⟩ := hO _ hb
    set g := n.outer 𝒜 L (𝒜.toField V) with hg
    have hdata : ∀ i, ∀ z ∈ Disc, n.dataN 𝒜 i V.1 a.1 g z = n.dataF 𝒜 L i (a.1, 𝒜.toField V) z :=
      fun i z hz => Prod.ext rfl (Prod.ext (𝒜.jet_fst V i hz).symm (Prod.ext (𝒜.jet_snd V i hz).symm rfl))
    have hdom : ∀ i, ∀ z ∈ Disc, n.dataN 𝒜 i V.1 a.1 g z ∈ n.dom 𝒜 L i := fun i z hz => by
      rw [hdata i z hz]; exact (h1 i z hz).1
    have hA := n.smoothField_surf (𝒜 := 𝒜) (L := L) V.2.1 hdom
    refine Submodule.le_topologicalClosure _ ⟨⟨_, hA⟩, funext fun i => HolderSpace.ext fun z hz => ?_⟩
    have ht := 𝒜.closedBall_subset_target i hz
    have h5 := (𝒜.ψ i).map_target ht
    have h6 := n.readE_surf (𝒜 := 𝒜) (L := L) (V := V.1) (c := a.1) (g := g) h5
      ((V.2.1.read (𝒜.smooth i) h5).differentiableAt (by simp))
      (by rw [(𝒜.ψ i).right_inv ht]; exact hdom i z hz)
    rw [(𝒜.ψ i).right_inv ht, hdata i z hz] at h6
    exact (𝒜.fieldRead_fn hA i hz).trans (h6.trans (h1 i z hz).2.symm)
  classical
  let N : ℂ × 𝒜.FieldSpace → 𝒜.EndSpace := fun a => if h : NA a ∈ 𝒜.EndSpace then ⟨NA a, h⟩ else 0
  have hNv : ∀ a ∈ O, (N a).1 = NA a := fun a ha => by
    change (dite _ _ _ : 𝒜.EndSpace).1 = _
    rw [dif_pos (hmem a ha)]
  have hOn : ∀ᶠ a in 𝓝 ((0, 0) : ℂ × 𝒜.FieldSpace), a ∈ O := hOo.mem_nhds hO0
  have hform : ∀ a ∈ O, ∀ i, ∀ z ∈ Disc, n.dataF 𝒜 L i a z ∈ n.dom 𝒜 L i ∧
      ((N a).1 i).fn z = n.nf 𝒜 L i (n.dataF 𝒜 L i a z) := fun a ha i z hz => by
    rw [hNv a ha]; exact (hO a ha).1.2 i z hz
  refine ⟨N, ?_, ?_, hOn.mono hform⟩
  · filter_upwards [hOn] with a ha
    refine contDiffAt_infty.2 fun l => contDiffAt_of_isometry l 𝒜.EndSpace.subtypeL (fun _ => rfl) _ a ?_
    refine ((hO a ha).1.1.of_le (WithTop.coe_le_coe.2 le_top)).congr_of_eventuallyEq ?_
    filter_upwards [hOo.mem_nhds ha] with b hb using hNv b hb
  · have hι : ContinuousAt (fun u : 𝒜.FieldSpace => ((0 : ℂ), u)) 0 := by fun_prop
    filter_upwards [hι.eventually hOn] with u hu
    refine Subtype.ext (funext fun i => HolderSpace.ext fun z hz => ?_)
    rw [(hform _ hu i z hz).2]
    refine (n.nf_zero i ?_).trans (HolderSpace.fn_zero z).symm
    change circInt (n.ext0 (fun w => n.F (0, w)) _) _ = 0
    have h5 : n.ext0 (fun w => n.F (0, w)) ((𝒜.ψ i).symm z) = 0 := by
      rw [ext0]; split_ifs
      · exact n.F_zero _
      · rfl
    rw [h5, map_zero]; rfl

end Neck

end GWMemoir.General
