import SFT.Building.BreakingMaps
import SFT.Building.BuildingWitness

/-!
# A sequence of holomorphic planes which breaks

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Sections 4.5 and 7.3.

An example for `PubLim` in which the number of floors grows.  The target is `ℝ × S³` for the ellipsoid with weights `1` and `b`, `1 < b < 2`, identified with `ℂ² ∖ 0`.  The curves `B_n` are the planes `(w, 1 + ε_n^{2(2-b)} w²)`, `ε_n = e^{-n/2}`, with one floor.
The limit `B` has two floors, the plane `(w, 1)` and the cylinder `(w, w²)`, which meet at the orbit `{z₂ = 0}`; the shifts of the floors are `0` and `n`.

* `brkX`, `brkZ`: the surfaces, two spheres with one nodal pair and one sphere; `brkB`, `brkBn`: the maps.
* `brkPhi`: the maps `φ_n` of the surfaces, a compression to a disk on each of the two spheres.
* `pubMap_brk`: P1 and P2 for `φ_n`.
* **`brkLim`**: the sequence `B_n` converges to `B`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. Holomorphic charts and smooth maps of the plane -/

section Charts

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {φ ψ : OpenPartialHomeomorph M ℂ}

/-- The change of two holomorphic charts, as a real map. -/
theorem holChart_change (hφ : HolChart k φ) (hψ : HolChart k ψ) {z : ℂ} (hz : z ∈ ψ.target) (hz' : ψ.symm z ∈ φ.source) :
    ContDiffAt ℝ ∞ (fun z => φ (ψ.symm z)) z ∧ (∀ v, fderiv ℝ (fun z => φ (ψ.symm z)) z (Complex.I * v) = Complex.I * fderiv ℝ (fun z => φ (ψ.symm z)) z v) ∧
      (fderiv ℝ (fun z => φ (ψ.symm z)) z).IsInvertible := by
  have a1 := hψ.smooth_symm z hz
  have a2 := hφ.smooth _ hz'
  have hy := ψ.map_target hz
  have e : ψ (ψ.symm z) = z := ψ.right_inv hz
  have h1 : ∀ v, fderiv ℝ (fun z => φ (ψ.symm z)) z v = dC φ (ψ.symm z) (dCsymm ψ (ψ.symm z) v) := fun v => by
    have h2 := mfderiv_comp z (a2.mdifferentiableAt (by simp)) (a1.mdifferentiableAt (by simp))
    have h3 : dCsymm ψ (ψ.symm z) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ψ.symm z := by rw [dCsymm, e]
    rw [h3, ← mfderiv_eq_fderiv]
    exact congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h2
  have h2 : ∀ v, dCsymm ψ (ψ.symm z) (Complex.I * v) = k.J (ψ.symm z) (dCsymm ψ (ψ.symm z) v) := fun v => hψ.dci_I hy v
  refine ⟨contMDiffAt_iff_contDiffAt.1 (a2.comp z a1), fun v => by rw [h1, h1, h2]; exact hφ.holo _ hz' _, ?_⟩
  have hi : Injective (fderiv ℝ (fun z => φ (ψ.symm z)) z : ℂ →ₗ[ℝ] ℂ) := fun v w h => by
    have h3 : dC φ (ψ.symm z) (dCsymm ψ (ψ.symm z) v) = dC φ (ψ.symm z) (dCsymm ψ (ψ.symm z) w) := (h1 v).symm.trans (h.trans (h1 w))
    exact (LeftInverse.injective (hψ.dC_dCsymm hy)) (hφ.dC_injective hz' h3)
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩

/-- A smooth map of the plane, followed by the inverse of a holomorphic chart. -/
theorem holChart_symm_comp (hφ : HolChart k φ) {T : ℂ → ℂ} {z : ℂ} (hT : ContDiffAt ℝ ∞ T z) (hz : T z ∈ φ.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun z => φ.symm (T z)) z ∧
      ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => φ.symm (T z)) z : ℂ →L[ℝ] E2) v = dCsymm φ (φ.symm (T z)) (fderiv ℝ T z v) := by
  have a2 := hφ.smooth_symm _ hz
  refine ⟨ContMDiffAt.comp (g := φ.symm) z a2 hT.contMDiffAt, fun v => ?_⟩
  have a3 := mfderiv_comp (g := φ.symm) z (a2.mdifferentiableAt (by simp)) (hT.contMDiffAt.mdifferentiableAt (by simp))
  refine (congrArg (fun T : ℂ →L[ℝ] E2 => T v) a3).trans ?_
  rw [mfderiv_eq_fderiv, dCsymm, φ.right_inv hz]; rfl

end Charts

namespace Ellipsoid

variable {b : ℝ}

/-! ## 2. The surfaces -/

/-- The nodal pair: `∞` of the lower sphere and `0` of the upper sphere. -/
def brkN : Sym2 (spheres Bool).S := s(sp false inftyS, sp true zeroS)

/-- **The domain of the limit**: two spheres with one nodal pair. -/
def brkX : NodedSurface := nodedSpheres Bool {brkN} (finite_singleton _) (fun p hp => by
    rw [mem_singleton_iff.1 hp, brkN, Sym2.mk_isDiag_iff, sp_inj]; exact fun h => Bool.false_ne_true h.1)
  fun p hp q hq _ _ _ => (mem_singleton_iff.1 hp).trans (mem_singleton_iff.1 hq).symm

/-- **The domain of the sequence**: a sphere. -/
def brkZ : NodedSurface := spheres Unit

/-- The point `p` of the sphere `i`. -/
def bp (i : Bool) (p : S2) : brkX.S := sp i p

/-- The point `p`. -/
def zp (p : S2) : brkZ.S := sp () p

/-- The coordinate in which the nodal point is `∞`. -/
def kp : Bool → OpenPartialHomeomorph S2 ℂ
  | false => zetaS
  | true => etaS

/-- The nodal point on the sphere `i`. -/
def ex : Bool → S2
  | false => inftyS
  | true => zeroS

/-- The other centre. -/
def ce : Bool → S2
  | false => zeroS
  | true => inftyS

theorem kp_target (i : Bool) : (kp i).target = univ := by cases i <;> rfl
theorem mem_kp {i : Bool} {p : S2} : p ∈ (kp i).source ↔ p ≠ ex i := by
  cases i
  exacts [mem_zetaS_source, mem_etaS_source]
theorem kp_symm (i : Bool) (z : ℂ) : kp i ((kp i).symm z) = z := (kp i).right_inv (kp_target i ▸ mem_univ z)
theorem holChart_kp (i : Bool) : HolChart jStd (kp i) := by
  cases i
  exacts [holChart_zetaS, holChart_etaS]
theorem ce_mem (i : Bool) : ce i ∈ (kp i).source ∧ kp i (ce i) = 0 := by
  cases i
  exacts [⟨zeroS_mem_zetaS, zetaS_zeroS⟩, ⟨inftyS_mem_etaS, etaS_inftyS⟩]
theorem kp_symm_mem (i : Bool) (z : ℂ) : (kp i).symm z ∈ (kp i).source := (kp i).map_target (kp_target i ▸ mem_univ z)

theorem bp_surj (x : brkX.S) : ∃ i p, x = bp i p := sp_surj x
theorem zp_surj (x : brkZ.S) : ∃ p, x = zp p := ⟨x.2, rfl⟩
theorem bp_inj {i j : Bool} {p q : S2} : bp i p = bp j q ↔ i = j ∧ p = q := sp_inj
theorem zp_inj {p q : S2} : zp p = zp q ↔ p = q := sp_inj.trans (and_iff_right rfl)

theorem mem_nodes {p : Sym2 brkX.S} : p ∈ brkX.nodes ↔ p = s(bp false inftyS, bp true zeroS) := Iff.rfl

theorem nodalPts_brkZ : brkZ.nodalPts = ∅ := nodalPts_spheres

theorem mem_nodalPts_brkX {i : Bool} {p : S2} : bp i p ∈ brkX.nodalPts ↔ p = ex i := by
  constructor
  · rintro ⟨q, hq, hx⟩
    rw [mem_nodes.1 hq] at hx
    rcases Sym2.mem_iff.1 hx with h | h <;> obtain ⟨rfl, rfl⟩ := bp_inj.1 h <;> rfl
  · rintro rfl
    refine ⟨_, mem_nodes.2 rfl, Sym2.mem_iff.2 ?_⟩
    cases i
    exacts [Or.inl rfl, Or.inr rfl]

theorem notMem_nodalPts {i : Bool} {p : S2} : bp i p ∉ brkX.nodalPts ↔ p ∈ (kp i).source := by rw [mem_nodalPts_brkX, mem_kp]

/-- The pairs `(x, y)` over the node. -/
theorem node_cases {x y : brkX.S} (h : s(x, y) ∈ brkX.nodes) : x = bp false inftyS ∧ y = bp true zeroS ∨ x = bp true zeroS ∧ y = bp false inftyS := by
  have := mem_nodes.1 h
  rwa [Sym2.eq_iff] at this

/-- The coordinate of the sphere `i` on `X`. -/
def kX (i : Bool) (φ : OpenPartialHomeomorph S2 ℂ) : OpenPartialHomeomorph brkX.S ℂ := liftChart i φ

/-- The coordinate on `Z`. -/
def kZ (i : Bool) : OpenPartialHomeomorph brkZ.S ℂ := liftChart () (kp i)

theorem holChart_of {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (h : X.IsHolChart φ x) : HolChart X.j φ := by
  have : Nonempty X.S := ⟨x⟩
  exact ⟨h.holChart.smooth, h.holChart.smooth_symm, h.holChart.holo⟩

theorem isHolChart_kX (i : Bool) {φ : OpenPartialHomeomorph S2 ℂ} (h : HolChart jStd φ) {p : S2} (hp : p ∈ φ.source) (h0 : φ p = 0) : brkX.IsHolChart (kX i φ) (bp i p) := liftChart_isHolChart i h hp h0

theorem holChart_kX (i : Bool) : HolChart brkX.j (kX i (kp i)) := holChart_of (isHolChart_kX i (holChart_kp i) (ce_mem i).1 (ce_mem i).2)

theorem holChart_kZ (i : Bool) : HolChart brkZ.j (kZ i) := holChart_of (liftChart_isHolChart () (holChart_kp i) (ce_mem i).1 (ce_mem i).2)

theorem kZ_symm (i : Bool) (z : ℂ) : (kZ i).symm z = zp ((kp i).symm z) := liftChart_symm _ _ _
theorem kZ_target (i : Bool) (z : ℂ) : z ∈ (kZ i).target := by rw [kZ, liftChart_target, kp_target]; exact mem_univ z
theorem kX_bp (i : Bool) (φ : OpenPartialHomeomorph S2 ℂ) (p : S2) : kX i φ (bp i p) = φ p := liftChart_sp _ _ _
theorem kX_symm (i : Bool) (φ : OpenPartialHomeomorph S2 ℂ) (z : ℂ) : (kX i φ).symm z = bp i (φ.symm z) := liftChart_symm _ _ _
theorem mem_kX {i : Bool} {φ : OpenPartialHomeomorph S2 ℂ} {x : brkX.S} : x ∈ (kX i φ).source ↔ ∃ p ∈ φ.source, x = bp i p := by
  change x ∈ (liftChart i φ).source ↔ _
  rw [liftChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨fun ⟨p, h, h'⟩ => ⟨p, h, h'.symm⟩, fun ⟨p, h, h'⟩ => ⟨p, h, h'.symm⟩⟩

/-! ## 3. The maps of the surfaces -/

/-- The scale of the coordinate: `1` on the lower sphere, `ε²` on the upper sphere. -/
def tau (ε : ℝ) : Bool → ℝ
  | false => 1
  | true => ε ^ 2

theorem tau_pos {ε : ℝ} (hε : 0 < ε) (i : Bool) : 0 < tau ε i := by
  cases i
  exacts [one_pos, pow_pos hε 2]

/-- **The map `φ_ε`.** -/
def brkPhi (ε : ℝ) (x : brkX.S) : brkZ.S := zp ((kp x.1).symm ((tau ε x.1 : ℂ) * cmpr ε (kp x.1 x.2)))

theorem brkPhi_bp (ε : ℝ) (i : Bool) (p : S2) : brkPhi ε (bp i p) = zp ((kp i).symm ((tau ε i : ℂ) * cmpr ε (kp i p))) := rfl

section Local

variable {ε : ℝ} (hε : 0 < ε) {i : Bool} {ψ : OpenPartialHomeomorph brkX.S ℂ} (hψ : HolChart brkX.j ψ) {z : ℂ} (hz : z ∈ ψ.target) (hz' : ψ.symm z ∈ (kX i (kp i)).source)

/-- `φ_ε` in a coordinate. -/
theorem brkPhi_symm (hz' : ψ.symm z ∈ (kX i (kp i)).source) : brkPhi ε (ψ.symm z) = (kZ i).symm ((tau ε i : ℂ) * cmpr ε (kX i (kp i) (ψ.symm z))) := by
  obtain ⟨p, -, h⟩ := mem_kX.1 hz'
  rw [h, kX_bp, brkPhi_bp, kZ_symm]

theorem brkPhi_eventually (hz : z ∈ ψ.target) (hz' : ψ.symm z ∈ (kX i (kp i)).source) :
    (fun z => brkPhi ε (ψ.symm z)) =ᶠ[𝓝 z] fun z => (kZ i).symm ((tau ε i : ℂ) * cmpr ε (kX i (kp i) (ψ.symm z))) := by
  filter_upwards [(ψ.continuousAt_symm hz).preimage_mem_nhds ((kX i (kp i)).open_source.mem_nhds hz')] with w hw using brkPhi_symm hw

include hψ hz hz'

/-- The map in a coordinate is smooth, with the differential `Dκ⁻¹ ∘ τ D(c_ε ∘ h)`. -/
theorem brkPhi_local : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun z => brkPhi ε (ψ.symm z)) z ∧
    ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => brkPhi ε (ψ.symm z)) z : ℂ →L[ℝ] E2) v =
      dCsymm (kZ i) (brkPhi ε (ψ.symm z)) ((tau ε i : ℂ) * fderiv ℝ (fun z => cmpr ε (kX i (kp i) (ψ.symm z))) z v) := by
  have hh := (holChart_change (holChart_kX i) hψ hz hz').1
  have h1 : ContDiffAt ℝ ∞ (fun z => cmpr ε (kX i (kp i) (ψ.symm z))) z := (contDiff_cmpr' ε).contDiffAt.comp z hh
  have h2 := holChart_symm_comp (holChart_kZ i) ((contDiffAt_const (c := (tau ε i : ℂ))).mul h1) (kZ_target i _)
  have h3 := brkPhi_eventually (ε := ε) hz hz'
  refine ⟨h2.1.congr_of_eventuallyEq h3, fun v => ?_⟩
  refine (congrArg (fun T : ℂ →L[ℝ] E2 => T v) h3.mfderiv_eq).trans ((h2.2 v).trans ?_)
  rw [brkPhi_symm hz']
  rw [((h1.differentiableAt (by simp)).hasFDerivAt.const_mul (tau ε i : ℂ)).fderiv]; rfl

include hε

theorem brkPhi_local_injective : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => brkPhi ε (ψ.symm z)) z) := fun v w h => by
  have a1 := (brkPhi_local (ε := ε) hψ hz hz').2
  have hh := holChart_change (holChart_kX i) hψ hz hz'
  have hy : brkPhi ε (ψ.symm z) ∈ (kZ i).source := by rw [brkPhi_symm hz']; exact (kZ i).map_target (kZ_target i _)
  have a2 := LeftInverse.injective ((holChart_kZ i).dC_dCsymm hy) ((a1 v).symm.trans (h.trans (a1 w)))
  obtain ⟨e, he⟩ := isInvertible_cmpr_comp ε hh.1 hh.2.2
  rw [← he] at a2
  exact e.injective (mul_left_cancel₀ (by exact_mod_cast (tau_pos hε i).ne') a2)

theorem brkPhi_str (w : ℂ) : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => brkPhi ε (ψ.symm z)) z : ℂ →L[ℝ] E2) (cmprStr (fun z => kX i (kp i) (ψ.symm z)) ε z w) =
    brkZ.j.J (brkPhi ε (ψ.symm z)) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => brkPhi ε (ψ.symm z)) z : ℂ →L[ℝ] E2) w) := by
  have a1 := (brkPhi_local (ε := ε) hψ hz hz').2
  have hh := holChart_change (holChart_kX i) hψ hz hz'
  have hy : brkPhi ε (ψ.symm z) ∈ (kZ i).source := by rw [brkPhi_symm hz']; exact (kZ i).map_target (kZ_target i _)
  refine (a1 _).trans (Eq.trans ?_ (congrArg (brkZ.j.J (brkPhi ε (ψ.symm z))) (a1 w)).symm)
  rw [fderiv_cmprStr ε hh.1 hh.2.2, mul_left_comm]
  exact (holChart_kZ i).dci_I hy _

end Local

/-- The points off the nodal points lie in the coordinate of their sphere. -/
theorem mem_kX_of_notMem {x : brkX.S} (hx : x ∉ brkX.nodalPts) : ∃ i, x ∈ (kX i (kp i)).source := by
  obtain ⟨i, p, rfl⟩ := bp_surj x
  exact ⟨i, mem_kX.2 ⟨p, notMem_nodalPts.1 hx, rfl⟩⟩

theorem brkPhi_smooth {ε : ℝ} (hε : 0 < ε) {x : brkX.S} (hx : x ∉ brkX.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (brkPhi ε) x ∧ Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (brkPhi ε) x) := by
  obtain ⟨i, hi⟩ := mem_kX_of_notMem hx
  set ψ := kX i (kp i) with hψ'
  have hψ : HolChart brkX.j ψ := holChart_kX i
  have hz : ψ x ∈ ψ.target := ψ.map_source hi
  have e : ψ.symm (ψ x) = x := ψ.left_inv hi
  have hz' : ψ.symm (ψ x) ∈ ψ.source := by rw [e]; exact hi
  have h1 := (brkPhi_local (ε := ε) hψ hz hz').1
  have h2 : brkPhi ε =ᶠ[𝓝 x] (fun z => brkPhi ε (ψ.symm z)) ∘ ψ := by
    filter_upwards [ψ.open_source.mem_nhds hi] with y hy
    change _ = brkPhi ε (ψ.symm (ψ y)); rw [ψ.left_inv hy]
  refine ⟨(h1.comp x (hψ.smooth x hi)).congr_of_eventuallyEq h2, ?_⟩
  rw [h2.mfderiv_eq, mfderiv_comp x (h1.mdifferentiableAt (by simp)) ((hψ.smooth x hi).mdifferentiableAt (by simp))]
  exact (brkPhi_local_injective hε hψ hz hz').comp (hψ.dC_injective hi)

/-- **P3**: the structures converge. -/
theorem brkPhi_strConv {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) {x : brkX.S} (hx : x ∉ brkX.nodalPts) : StrConvAt (Zn := fun _ => brkZ) (fun n => brkPhi (ε n)) x := fun ψ hψ => by
  obtain ⟨i, hi⟩ := mem_kX_of_notMem hx
  have hψ' := holChart_of hψ
  have h0 : (0 : ℂ) ∈ ψ.target := hψ.2.1 ▸ ψ.map_source hψ.1
  have e : ψ.symm 0 = x := by rw [← hψ.2.1, ψ.left_inv hψ.1]
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ψ.target ∧ ψ.symm z ∈ (kX i (kp i)).source :=
    (ψ.open_target.eventually_mem h0).and ((ψ.continuousAt_symm h0).preimage_mem_nhds ((kX i (kp i)).open_source.mem_nhds (by rw [e]; exact hi)))
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), _ := hn.mono fun z hz => holChart_change (holChart_kX i) hψ' hz.1 hz.2
  refine ⟨fun n => cmprStr (fun z => kX i (kp i) (ψ.symm z)) (ε n), ?_, pointJetConv_cmprStr hε0 (hc.mono fun z h => h.1) hc.self_of_nhds.2.2 (hc.mono fun z h => h.2.1)⟩
  filter_upwards [tendsto_snd.eventually hn] with p hp w
  exact brkPhi_str (hε p.1) hψ' hp.1 hp.2 w

/-! ## 4. The buildings -/

/-- `ε_n = e^{-n/2}`. -/
def eps (n : ℕ) : ℝ := Real.exp (-(n : ℝ) / 2)

theorem eps_pos (n : ℕ) : 0 < eps n := Real.exp_pos _

theorem tendsto_eps : Tendsto eps atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall eps_pos⟩
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun n => by simp [eps, neg_div]

theorem log_eps (n : ℕ) : -2 * Real.log (eps n) = n := by rw [eps, Real.log_exp]; ring

/-- The two limit maps into `ℂ²`. -/
def limF : Bool → ℂ → ℂ × ℂ
  | false => fun w => (w, 1)
  | true => fun w => (w, w ^ 2)

/-- The orbit `{z₂ = 0}`. -/
def orb1 (hb : 1 ≤ b) : orbits (ellSH hb) := ⟨circOrb hb 1 le_rfl, isReebOrbit_circle hb 1 le_rfl⟩

/-- The orbit `{z₁ = 0}`, covered twice. -/
def orb2 (hb : 1 ≤ b) : orbits (ellSH hb) := ⟨circOrb2 hb 2 one_le_two, isReebOrbit_circle2 hb 2 one_le_two⟩

/-- The coordinates at the nodal points. -/
def nodeC (x : brkX.S) : OpenPartialHomeomorph brkX.S ℂ := kX x.1 (kp (!x.1))

open Classical in
/-- **The limit building.** -/
def brkB (hb : 1 ≤ b) : BuildingData (ellSH hb) brkX where
  neg := ∅
  mark := ∅
  pos := {bp true inftyS}
  top := 1
  floor x := if x.1 then 1 else 0
  orbit x := if x = bp true inftyS then some (orb2 hb) else if x ∈ brkX.nodalPts then some (orb1 hb) else none
  a x := lev b (limF x.1 (zetaS x.2))
  u x := sph b (limF x.1 (zetaS x.2))
  angle x y := {p | (x = bp false inftyS ∧ y = bp true zeroS) ∧ ∃ ρ : ℝ, 0 < ρ ∧ brkX.dφ (nodeC x) x p.1 * brkX.dφ (nodeC y) y p.2 = (ρ : ℂ)}

open Classical in
/-- **The curves of the sequence**, for the parameter `ε`. -/
def brkBn (hb : 1 ≤ b) (ε : ℝ) : BuildingData (ellSH hb) brkZ where
  neg := ∅
  mark := ∅
  pos := {zp inftyS}
  top := 0
  floor _ := 0
  orbit x := if x = zp inftyS then some (orb2 hb) else none
  a x := lev b (brkF b ε (zetaS x.2))
  u x := sph b (brkF b ε (zetaS x.2))
  angle _ _ := ∅

theorem iface_brkB (hb : 1 ≤ b) {x y : brkX.S} : (brkB hb).IsIface x y ↔ x = bp false inftyS ∧ y = bp true zeroS := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases node_cases h1 with h | ⟨rfl, rfl⟩
    · exact h
    · exact absurd h2 (by change ¬ (0 = 1 + 1); omega)
  · rintro ⟨rfl, rfl⟩
    exact ⟨mem_nodes.2 rfl, rfl⟩

theorem mem_punct_brkB (hb : 1 ≤ b) {x : brkX.S} : x ∈ (brkB hb).punct ↔ x = bp true inftyS ∨ x ∈ brkX.nodalPts := by
  constructor
  · rintro ((h | ⟨y, hy⟩) | (h | ⟨y, hy⟩))
    · exact Or.inl h
    · obtain ⟨rfl, -⟩ := (iface_brkB hb).1 hy; exact Or.inr (mem_nodalPts_brkX.2 rfl)
    · exact h.elim
    · obtain ⟨-, rfl⟩ := (iface_brkB hb).1 hy; exact Or.inr (mem_nodalPts_brkX.2 rfl)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · obtain ⟨i, p, rfl⟩ := bp_surj x
      rw [mem_nodalPts_brkX.1 h]
      cases i
      · exact Or.inl (Or.inr ⟨_, (iface_brkB hb).2 ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨_, (iface_brkB hb).2 ⟨rfl, rfl⟩⟩)

/-! ## 5. P1 and P2 -/

section Image

variable {ε : ℝ} (hε : 0 < ε)

include hε

/-- The image of the lower sphere is a disk. -/
theorem brkPhi_false (p : S2) : ∃ p' : S2, brkPhi ε (bp false p) = zp p' ∧ p' ≠ inftyS ∧ zetaS p' = cmpr ε (zetaS p) ∧ ε ^ 2 * ‖zetaS p'‖ ^ 2 < 1 := by
  have h1 : zetaS (zetaS.symm (((1 : ℝ) : ℂ) * cmpr ε (zetaS p))) = cmpr ε (zetaS p) := by rw [zetaS_symm_apply, Complex.ofReal_one, one_mul]
  refine ⟨zetaS.symm (((1 : ℝ) : ℂ) * cmpr ε (zetaS p)), rfl, mem_zetaS_source.1 (kp_symm_mem false _), h1, ?_⟩
  rw [h1]; exact norm_cmpr_lt _ _

/-- The image of the upper sphere is a disk around `∞`. -/
theorem brkPhi_true (p : S2) : ∃ p' : S2, brkPhi ε (bp true p) = zp p' ∧ p' ≠ zeroS ∧ etaS p' = ((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS p) ∧ ‖etaS p'‖ ^ 2 < ε ^ 2 := by
  have h1 : etaS (etaS.symm (((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS p))) = ((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS p) := etaS_symm_apply _
  refine ⟨etaS.symm (((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS p)), rfl, mem_etaS_source.1 (kp_symm_mem true _), h1, ?_⟩
  have h2 := norm_cmpr_lt ε (etaS p)
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  nlinarith [pow_pos hε 2]

theorem norm_mul_coords {p : S2} (h1 : p ≠ inftyS) (h2 : p ≠ zeroS) : ε ^ 2 * ‖zetaS p‖ ^ 2 * ‖etaS p‖ ^ 2 = ε ^ 2 := by
  have h3 := congrArg norm (stereo_mul (mem_zetaS_source.2 h1) (mem_etaS_source.2 h2))
  rw [norm_mul, norm_one] at h3
  rw [mul_assoc, ← mul_pow, h3, one_pow, mul_one]

theorem brkPhi_ne (p q : S2) : brkPhi ε (bp false p) ≠ brkPhi ε (bp true q) := fun h => by
  obtain ⟨p', e1, a1, -, a3⟩ := brkPhi_false hε p
  obtain ⟨q', e2, b1, -, b3⟩ := brkPhi_true hε q
  rw [e1, e2, zp_inj] at h
  subst h
  have h1 := norm_mul_coords hε a1 b1
  have h2 : 0 < ε ^ 2 := pow_pos hε 2
  have h3 : 0 ≤ ‖etaS p'‖ ^ 2 := by positivity
  nlinarith

theorem brkPhi_injOn : InjOn (brkPhi ε) brkX.nodalPtsᶜ := fun x hx y hy h => by
  obtain ⟨i, p, rfl⟩ := bp_surj x
  obtain ⟨j, q, rfl⟩ := bp_surj y
  have hp : p ≠ ex i := mem_kp.1 (notMem_nodalPts.1 hx)
  have hq : q ≠ ex j := mem_kp.1 (notMem_nodalPts.1 hy)
  have hs : ∀ i, brkPhi ε (bp i p) = brkPhi ε (bp i q) → p ≠ ex i → q ≠ ex i → p = q := fun i h hp hq => by
    rw [brkPhi_bp, brkPhi_bp, zp_inj] at h
    have h1 := congrArg (kp i) h
    rw [kp_symm, kp_symm] at h1
    exact (kp i).injOn (mem_kp.2 hp) (mem_kp.2 hq) (cmpr_injective ε (mul_left_cancel₀ (by exact_mod_cast (tau_pos hε i).ne') h1))
  cases i <;> cases j
  · rw [hs _ h hp hq]
  · exact absurd h (brkPhi_ne hε p q)
  · exact absurd h.symm (brkPhi_ne hε q p)
  · rw [hs _ h hp hq]

end Image

/-- **The curves over the node**: the circle `|w| = 1/ε`, with the direction which belongs to the side `x`. -/
def brkG (ε : ℝ) (x : brkX.S) (_ : brkX.S) (θ : Circle) : brkZ.S := zp (zetaS.symm (((ε⁻¹ : ℝ) : ℂ) * (if x.1 then θ else θ⁻¹ : Circle)))

theorem norm_brkG {ε : ℝ} (hε : 0 < ε) (θ : Circle) : ε ^ 2 * ‖((ε⁻¹ : ℝ) : ℂ) * (θ : ℂ)‖ ^ 2 = 1 := by
  rw [RawSides.norm_real_mul (inv_pos.2 hε).le]; field_simp

theorem brkPhi_ne_brkG {ε : ℝ} (hε : 0 < ε) {x : brkX.S} (hx : x ∉ brkX.nodalPts) (y z : brkX.S) (θ : Circle) : brkPhi ε x ≠ brkG ε y z θ := fun h => by
  obtain ⟨i, p, rfl⟩ := bp_surj x
  have hp : p ≠ ex i := mem_kp.1 (notMem_nodalPts.1 hx)
  have h1 := norm_brkG hε (if y.1 then θ else θ⁻¹)
  cases i
  · obtain ⟨p', e1, a1, -, a3⟩ := brkPhi_false hε p
    rw [e1, brkG, zp_inj] at h
    rw [h, zetaS_symm_apply, h1] at a3
    exact lt_irrefl _ a3
  · obtain ⟨p', e1, a1, -, a3⟩ := brkPhi_true hε p
    rw [e1, brkG, zp_inj] at h
    have h2 := norm_mul_coords hε (p := p') (by rw [h]; exact mem_zetaS_source.1 (kp_symm_mem false _)) a1
    nth_rewrite 1 [h] at h2
    rw [zetaS_symm_apply, h1, one_mul] at h2
    exact a3.ne h2

theorem continuous_zp : Continuous zp := (isOpenEmbedding_sp (I := Unit) ()).continuous

theorem continuous_symmZ : Continuous zetaS.symm := continuous_iff_continuousAt.2 fun _ => zetaS.continuousAt_symm (mem_univ _)

/-- Limits along rays. -/
theorem rayLim_of {f : ℂ → brkZ.S} {c : ℝ → ℝ} {c₀ : ℝ} {σ : Circle → Circle} (hσ : Continuous σ) (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀)) (hf : ∀ ρ : ℝ, 0 < ρ → ∀ θ : Circle, f ((ρ : ℂ) * θ) = zp (zetaS.symm ((c ρ : ℂ) * σ θ))) :
    RayLim f fun θ => zp (zetaS.symm ((c₀ : ℂ) * σ θ)) := fun θ => by
  have h1 : Tendsto (fun p : ℝ × Circle => (c p.1 : ℂ) * (σ p.2 : ℂ)) (𝓝[>] 0 ×ˢ 𝓝 θ) (𝓝 ((c₀ : ℂ) * σ θ)) :=
    (tendsto_ofReal (hc.comp tendsto_fst)).mul (((continuous_subtype_val.comp hσ).tendsto θ).comp tendsto_snd)
  refine (((continuous_zp.comp continuous_symmZ).tendsto _).comp h1).congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
  exact (hf p.1 hp p.2).symm

theorem cmpr_inv {ε : ℝ} (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ) (θ : Circle) : cmpr ε ((ρ : ℂ) * θ)⁻¹ = (((rt ε ρ)⁻¹ : ℝ) : ℂ) * ((θ⁻¹ : Circle) : ℂ) := by
  have h1 : ((ρ : ℂ) * θ)⁻¹ = ((ρ⁻¹ : ℝ) : ℂ) * ((θ⁻¹ : Circle) : ℂ) := by rw [mul_inv, Circle.coe_inv]; push_cast; rfl
  rw [h1, cmpr_mul ε (inv_pos.2 hρ).le]
  congr 2
  have h2 : √(1 + ε ^ 2 * ρ⁻¹ ^ 2) = ρ⁻¹ * rt ε ρ := by
    rw [rt, ← Real.sqrt_sq (inv_pos.2 hρ).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hρ).le]; congr 1; field_simp
  have := rt_pos hε ρ
  rw [h2]; field_simp

theorem tendsto_rt {ε : ℝ} (hε : 0 < ε) : Tendsto (rt ε) (𝓝[>] 0) (𝓝 ε) := by
  have h1 : Continuous (rt ε) := continuous_rt.comp (continuous_const.prodMk continuous_id)
  have h2 := h1.tendsto 0
  rw [show rt ε 0 = ε by rw [rt]; simp [Real.sqrt_sq hε.le]] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- The side of the lower sphere. -/
theorem ray_false {ε : ℝ} (hε : 0 < ε) : RayLim (fun z => brkPhi ε ((nodeC (bp false inftyS)).symm z)) (brkG ε (bp false inftyS) (bp true zeroS)) := by
  refine rayLim_of (c := fun ρ => (rt ε ρ)⁻¹) (σ := fun θ => θ⁻¹) continuous_inv ((tendsto_rt hε).inv₀ hε.ne') fun ρ hρ θ => ?_
  have h0 : (ρ : ℂ) * θ ≠ 0 := mul_ne_zero (by exact_mod_cast hρ.ne') (circle_ne θ)
  change brkPhi ε ((kX false etaS).symm _) = _
  rw [kX_symm, eta_symm h0, brkPhi_bp]
  change zp (zetaS.symm (((1 : ℝ) : ℂ) * cmpr ε (zetaS (zetaS.symm _)))) = _
  rw [zetaS_symm_apply, Complex.ofReal_one, one_mul, cmpr_inv hε hρ]

/-- The side of the upper sphere. -/
theorem ray_true {ε : ℝ} (hε : 0 < ε) : RayLim (fun z => brkPhi ε ((nodeC (bp true zeroS)).symm z)) (brkG ε (bp true zeroS) (bp false inftyS)) := by
  have h1 : Tendsto (fun ρ => (ε ^ 2)⁻¹ * rt ε ρ) (𝓝[>] 0) (𝓝 ε⁻¹) := by
    have h2 := (tendsto_rt hε).const_mul (ε ^ 2)⁻¹
    rwa [show (ε ^ 2)⁻¹ * ε = ε⁻¹ by field_simp] at h2
  refine rayLim_of (σ := fun θ => θ) continuous_id h1 fun ρ hρ θ => ?_
  have h0 : (ρ : ℂ) * θ ≠ 0 := mul_ne_zero (by exact_mod_cast hρ.ne') (circle_ne θ)
  have h3 : zetaS.symm ((ρ : ℂ) * θ) = etaS.symm ((ρ : ℂ) * θ)⁻¹ := by rw [eta_symm (inv_ne_zero h0), inv_inv]
  have m0 := rt_pos hε ρ
  change brkPhi ε ((kX true zetaS).symm _) = _
  rw [kX_symm, h3, brkPhi_bp]
  change zp (etaS.symm (((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS (etaS.symm _)))) = _
  rw [etaS_symm_apply, cmpr_inv hε hρ, eta_symm]
  · congr 2
    have a1 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have a2 : (rt ε ρ : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
    have a3 := circle_ne θ
    rw [Circle.coe_inv]; push_cast; field_simp
  · exact mul_ne_zero (by exact_mod_cast (pow_pos hε 2).ne') (mul_ne_zero (by exact_mod_cast (inv_pos.2 m0).ne') (circle_ne _))

/-- **P1 and P2 for `φ_ε`.** -/
theorem pubMap_brk (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) : PubMap (brkB hb) (brkBn hb ε) nodeC (fun _ _ => 1) (brkPhi ε) (fun _ _ => True) (brkG ε) fun _ => zp zeroS where
  smooth q hq := (brkPhi_smooth hε hq).1
  immersive q hq := (brkPhi_smooth hε hq).2
  injOn := brkPhi_injOn hε
  neg_eq := (image_empty _).symm
  mark_eq := (image_empty _).symm
  pos_eq := by
    change {zp inftyS} = brkPhi ε '' {bp true inftyS}
    rw [image_singleton, brkPhi_bp]
    change _ = {zp (etaS.symm (((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS inftyS)))}
    rw [etaS_inftyS, cmpr_eq_zero.2 rfl, mul_zero, ← etaS_inftyS, etaS.left_inv inftyS_mem_etaS]
  gl_symm _ _ h := h
  curve x y h _ := by
    have hc : ∀ x y, Continuous (brkG ε x y) := fun x y => by
      refine continuous_zp.comp (continuous_symmZ.comp (continuous_const.mul (continuous_subtype_val.comp ?_)))
      by_cases h : x.1 = true
      · simp only [h]; exact continuous_id
      · simp only [h]; exact continuous_inv
    have hi : ∀ x y, Injective (brkG ε x y) := fun x y θ θ' h => by
      have h1 := congrArg zetaS (zp_inj.1 h)
      rw [zetaS_symm_apply, zetaS_symm_apply] at h1
      have h2 := Circle.ext (mul_left_cancel₀ (by exact_mod_cast (inv_pos.2 hε).ne') h1)
      by_cases h : x.1 = true
      · rw [if_pos h, if_pos h] at h2; exact h2
      · rw [if_neg h, if_neg h] at h2; exact inv_injective h2
    have hn : ∀ x y θ, brkG ε x y θ ∉ brkZ.nodalPts := fun x y θ => by rw [nodalPts_brkZ]; exact notMem_empty _
    rcases node_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hc _ _, hi _ _, hn _ _, ray_false hε, ?_⟩
      convert ray_true hε using 2 with θ
      rw [one_mul]
      change zp (zetaS.symm (_ * ((θ⁻¹⁻¹ : Circle) : ℂ))) = _
      rw [inv_inv]; rfl
    · refine ⟨hc _ _, hi _ _, hn _ _, ray_true hε, ?_⟩
      convert ray_false hε using 2 with θ
      rw [one_mul]; rfl
  node _ _ _ h := absurd trivial h
  nodes_iff p := by
    constructor
    · intro h; rw [show brkZ.nodes = ∅ from nodes_spheres] at h; exact h.elim
    · rintro ⟨_, _, _, h, _⟩; exact absurd trivial h
  pt_inj _ _ _ _ _ h := absurd trivial h
  image_notMem _ _ := by rw [nodalPts_brkZ]; exact notMem_empty _
  image_curve q hq x y _ _ θ := brkPhi_ne_brkG hε hq x y θ
  curve_curve x y x' y' h _ h' _ _ _ _ := (mem_nodes.1 h).trans (mem_nodes.1 h').symm
  cover x := by
    obtain ⟨p, rfl⟩ := zp_surj x
    refine Or.inr ?_
    by_cases hp : p = inftyS
    · refine Or.inl ⟨bp true inftyS, fun h => zeroS_ne_inftyS (mem_nodalPts_brkX.1 h).symm, ?_⟩
      rw [brkPhi_bp, zp_inj, hp]
      change etaS.symm (((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS inftyS)) = _
      rw [etaS_inftyS, cmpr_eq_zero.2 rfl, mul_zero, ← etaS_inftyS, etaS.left_inv inftyS_mem_etaS]
    have hw : zetaS.symm (zetaS p) = p := zetaS.left_inv (mem_zetaS_source.2 hp)
    have hε2 : 0 < ε ^ 2 := pow_pos hε 2
    rcases lt_trichotomy (ε ^ 2 * ‖zetaS p‖ ^ 2) 1 with h | h | h
    · refine Or.inl ⟨bp false (zetaS.symm (xpd ε (zetaS p))), notMem_nodalPts.2 (kp_symm_mem false _), ?_⟩
      rw [brkPhi_bp, zp_inj]
      change zetaS.symm (((1 : ℝ) : ℂ) * cmpr ε (zetaS (zetaS.symm _))) = _
      rw [zetaS_symm_apply, cmpr_xpd h, Complex.ofReal_one, one_mul, hw]
    · have h0 : zetaS p ≠ 0 := fun h0 => by rw [h0] at h; simp at h
      refine Or.inr ⟨bp true zeroS, bp false inftyS, mem_nodes.2 Sym2.eq_swap, trivial, RawSides.cdir (zetaS p), ?_⟩
      have h1 : ε⁻¹ = ‖zetaS p‖ := by
        have h2 : (ε * ‖zetaS p‖) ^ 2 = 1 ^ 2 := by rw [mul_pow, h, one_pow]
        have h3 := (pow_left_inj₀ (by positivity) zero_le_one two_ne_zero).1 h2
        exact inv_eq_of_mul_eq_one_right h3
      change zp (zetaS.symm (((ε⁻¹ : ℝ) : ℂ) * (RawSides.cdir (zetaS p) : ℂ))) = _
      rw [h1, RawSides.cdir_mul h0, hw]
    · have h0 : zetaS p ≠ 0 := fun h0 => by rw [h0] at h; simp at h; linarith
      have hn := norm_pos_iff.2 h0
      have hεc : ((ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hε2.ne'
      set y : ℂ := (((ε ^ 2 : ℝ) : ℂ))⁻¹ * (zetaS p)⁻¹ with hy
      have h1 : ε ^ 2 * ‖y‖ ^ 2 < 1 := by
        have h2 : ε ^ 2 * ‖y‖ ^ 2 = (ε ^ 2 * ‖zetaS p‖ ^ 2)⁻¹ := by
          rw [hy, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε2.le]; field_simp
        rw [h2]; exact inv_lt_one_of_one_lt₀ h
      refine Or.inl ⟨bp true (etaS.symm (xpd ε y)), notMem_nodalPts.2 (kp_symm_mem true _), ?_⟩
      rw [brkPhi_bp, zp_inj]
      change etaS.symm (((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS (etaS.symm _))) = _
      rw [etaS_symm_apply, cmpr_xpd h1, hy, mul_inv_cancel_left₀ hεc, eta_symm (inv_ne_zero h0), inv_inv, hw]

/-! ## 6. The limits of the maps -/

theorem brkBn_false (ε : ℝ) (p : S2) : zetaS (brkPhi ε (bp false p)).2 = cmpr ε (zetaS p) := by
  change zetaS (zetaS.symm (((1 : ℝ) : ℂ) * cmpr ε (zetaS p))) = _
  rw [zetaS_symm_apply, Complex.ofReal_one, one_mul]

theorem brkBn_true {ε : ℝ} (hε : 0 < ε) {p : S2} (hv : etaS p ≠ 0) : zetaS (brkPhi ε (bp true p)).2 = ((ε ^ (-2 : ℝ) : ℝ) : ℂ) * (cmpr ε (etaS p))⁻¹ := by
  change zetaS (etaS.symm (((ε ^ 2 : ℝ) : ℂ) * cmpr ε (etaS p))) = _
  have h1 : ((ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hε 2).ne'
  rw [eta_symm (mul_ne_zero h1 (mt cmpr_eq_zero.1 hv)), zetaS_symm_apply, mul_inv, ← Complex.ofReal_inv, Real.rpow_neg hε.le, Real.rpow_two]

theorem etaS_ne {p : S2} (h : p ≠ inftyS) (h' : p ≠ zeroS) : etaS p ≠ 0 ∧ zetaS p = (etaS p)⁻¹ := by
  have h1 := stereo_mul (mem_zetaS_source.2 h) (mem_etaS_source.2 h')
  exact ⟨fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1, eq_inv_of_mul_eq_one_left h1⟩

/-- **The sequence `B_n` of planes converges to the building `B` with two floors.** -/
def brkLim (hb : 1 ≤ b) (hb2 : b < 2) : PubLim (Zn := fun _ => brkZ) (brkB hb) fun n => brkBn hb (eps n) where
  χ := nodeC
  hol x hx := by
    obtain ⟨i, p, rfl⟩ := bp_surj x
    rw [mem_nodalPts_brkX.1 hx]
    cases i
    · exact isHolChart_kX false holChart_etaS inftyS_mem_etaS etaS_inftyS
    · exact isHolChart_kX true holChart_zetaS zeroS_mem_zetaS zetaS_zeroS
  r _ _ := 1
  r_symm _ _ := rfl
  angle x y h v w := by
    rw [Circle.coe_one]
    simp only [mul_one]
    exact and_iff_right ((iface_brkB hb).1 h)
  φ n := brkPhi (eps n)
  gl _ _ _ := True
  Γ n := brkG (eps n)
  pt _ _ := zp zeroS
  map := Eventually.of_forall fun n => pubMap_brk hb (eps_pos n)
  E := ∅
  finite_E := finite_empty
  disjoint_E := disjoint_bot_left
  str q hq _ := brkPhi_strConv eps_pos (tendsto_eps.mono_right nhdsWithin_le_nhds) hq
  u_lim f hf η hη := by
    filter_upwards [tendsto_eps.eventually (brk_lower hb hb2 hf hη), tendsto_eps.eventually (brk_upper hb hb2 hf hη)] with n h1 h2 q hq hq'
    have hε := eps_pos n
    obtain ⟨i, p, rfl⟩ := bp_surj q
    have hp : p ≠ ex i := mem_kp.1 (notMem_nodalPts.1 hq)
    cases i
    · change |f (sph b (brkF b (eps n) (zetaS (brkPhi (eps n) (bp false p)).2))) - f (sph b (zetaS p, 1))| ≤ η
      rw [brkBn_false]; exact h1 _
    · have hp' : p ≠ inftyS := fun h => hq' ((mem_punct_brkB hb).2 (Or.inl (by rw [h])))
      obtain ⟨hv, e⟩ := etaS_ne hp' hp
      change |f (sph b (brkF b (eps n) (zetaS (brkPhi (eps n) (bp true p)).2))) - f (sph b (zetaS p, zetaS p ^ 2))| ≤ η
      rw [brkBn_true hε hv, sph_brkF_upper hb hε (inv_ne_zero (mt cmpr_eq_zero.1 hv)), e]; exact h2 _ hv
  g _ := 0
  g_zero := rfl
  g_succ _ _ := Or.inl rfl
  g_top := Eventually.of_forall fun _ => rfl
  floor_eq := Eventually.of_forall fun _ _ _ => rfl
  s j n := if j = 0 then 0 else n
  a_lim q hq hq' := by
    have h0 := tendsto_eps.mono_right (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨i, p, rfl⟩ := bp_surj q
    have hs := notMem_nodalPts.1 hq
    have hp : p ≠ ex i := mem_kp.1 hs
    have hs' : bp i p ∈ (kX i (kp i)).source := mem_kX.2 ⟨p, hs, rfl⟩
    have hκ := (kX i (kp i)).continuousAt hs'
    rw [ContinuousAt, kX_bp] at hκ
    have hκ' : Tendsto (fun z : ℕ × brkX.S => (z.1, kX i (kp i) z.2)) (atTop ×ˢ 𝓝 (bp i p)) (atTop ×ˢ 𝓝 (kp i p)) := tendsto_id.prodMap hκ
    have hsn : ∀ᶠ x in 𝓝 (bp i p), x ∈ (kX i (kp i)).source := (kX i (kp i)).open_source.mem_nhds hs'
    cases i
    · refine ((brk_lower_lev hb hb2 h0 (zetaS p)).comp hκ').congr' ?_
      filter_upwards [tendsto_snd.eventually hsn] with z hz
      obtain ⟨p', -, h⟩ := mem_kX.1 hz
      change _ = lev b (brkF b (eps z.1) (zetaS (brkPhi (eps z.1) z.2).2)) - 0
      rw [sub_zero, Function.comp_apply, h, kX_bp, brkBn_false]; rfl
    · have hp' : p ≠ inftyS := fun h => hq' ((mem_punct_brkB hb).2 (Or.inl (by rw [h])))
      obtain ⟨hv, e⟩ := etaS_ne hp' hp
      have h1 := (brk_upper_lev hb h0 hv).comp hκ'
      change Tendsto _ _ (𝓝 (lev b (zetaS p, zetaS p ^ 2)))
      rw [e]
      refine h1.congr' ?_
      have hne : ∀ᶠ x in 𝓝 (bp true p), kX true (kp true) x ≠ 0 := hκ.eventually (isOpen_ne.mem_nhds hv)
      filter_upwards [tendsto_snd.eventually hsn, tendsto_snd.eventually hne] with z hz hz'
      obtain ⟨p', -, h⟩ := mem_kX.1 hz
      rw [h, kX_bp] at hz'
      have hε := eps_pos z.1
      change _ = lev b (brkF b (eps z.1) (zetaS (brkPhi (eps z.1) z.2).2)) - (z.1 : ℝ)
      have h2 := lev_brkF_upper hb hε (inv_ne_zero (mt (cmpr_eq_zero (ε := eps z.1)).1 hz'))
      rw [Function.comp_apply, h, kX_bp, brkBn_true hε hz']
      refine Eq.trans ?_ (congrArg (fun t : ℝ => t - (z.1 : ℝ)) h2).symm
      rw [log_eps]; exact (add_sub_cancel_right _ _).symm

end Ellipsoid

end SFT
