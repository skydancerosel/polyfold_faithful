import SFT.Building.CylRegularRep
import SFT.Building.IndexAddFloor
import SFT.Building.PlaneExample
import SFT.Building.AreaInvariance
import SFT.Building.CRSection

/-!
# The trivial cylinders of a building are regular

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1, 3.2 and §18.3.

* `om_nonneg_of_hol`: `u^*ω ≥ 0` on complex lines where `(a, u)` is `J̃`-holomorphic; **`om_eq_zero_of_integral`**: if the integral over an open and closed set is `0`, then `u^*ω = 0` on complex lines
  at every point of it off the punctures and the nodal points.
* **`Building.cyl_regular_component`**: for a building of all classes over a compact target and a component `C` which is a trivial cylinder in the sense of `BuildingData.IsTrivialCyl` and on which `(a, u)`
  is `J̃`-holomorphic, the linearized operator over `C`, with all asymptotic constants at both ends, is onto on every level; its kernel has dimension `2` and consists of the fields `b ∂_a + λ R(u)`. The
  map need not be holomorphic on the other components, and the parametrization of `C` is arbitrary.
* `Building.IsHolomorphic.cyl_regular_component`: in particular this holds for all trivial cylinders of a `J̃`-holomorphic building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Integral zero -/

section Integral

/-- `ω(v, r R + J v) ≥ 0` for all tangent vectors `v`. -/
theorem om_nonneg_J (J : H.CompatibleJ) (q : Q) (v : E) (r : ℝ) : 0 ≤ H.om q ![v, r • H.reeb q + J.J q v] := by
  have h1 : v - H.lam q ![v] • H.reeb q ∈ H.xi q := H.sub_mem_xi q v
  have h2 : J.J q v = J.J q (v - H.lam q ![v] • H.reeb q) := by rw [map_sub, map_smul, J.reeb, smul_zero, sub_zero]
  have h3 : ∀ x y : E, H.om q ![x, y] = twoL E (H.om q) x y := fun x y => (twoL_apply _ _ _).symm
  have h4 : ∀ y, twoL E (H.om q) (H.reeb q) y = 0 := fun y => (twoL_apply _ _ _).trans (H.om_reeb q y)
  have h5 : ∀ x, twoL E (H.om q) x (H.reeb q) = 0 := fun x => (twoL_apply _ _ _).trans (H.om_reeb' q x)
  rw [h3, map_add, map_smul, h5, smul_zero, zero_add, h2]
  set w := v - H.lam q ![v] • H.reeb q with hw
  have h6 : v = w + H.lam q ![v] • H.reeb q := by rw [hw]; abel
  rw [h6, map_add, map_smul, _root_.add_apply, _root_.smul_apply, h4, smul_zero, add_zero, ← h3]
  rcases eq_or_ne w 0 with h7 | h7
  · rw [h7, h3, map_zero]; rfl
  · exact (J.pos q _ h1 h7).le

/-- **`u^*ω` is not negative on complex lines** where `(a, u)` is `J̃`-holomorphic. -/
theorem om_nonneg_of_hol {X : NodedSurface} {J : H.CompatibleJ} {a : X.S → ℝ} {u : X.S → Q} {y : X.S} {v : E2} (h : X.tmap a u y (X.j.J y v) = J.Jtilde (u y) (X.tmap a u y v)) :
    0 ≤ pullOm H.om u y v (X.j.J y v) := by
  rw [J.Jtilde_apply] at h
  have h5 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) (X.j.J y v) = X.d a y v • H.reeb (u y) + J.J (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v) := congrArg Prod.snd h
  have h7 : pullOm H.om u y v (X.j.J y v) = H.om (u y) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) (X.j.J y v)] :=
    (pullOm_apply _ _).trans (twoL_apply _ _ _)
  rw [h7, h5]
  exact om_nonneg_J J _ _ _

/-- The density of a form which is not negative on complex lines is not negative. -/
theorem dens_nonneg {m : ℕ} {X : NodalSurface m} {om : Form E Q 2} {u : X.S → Q} {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (h : ∀ v, 0 ≤ pullOm om u (X.areaPt i y) v (X.j.J (X.areaPt i y) v)) : 0 ≤ X.areaDens i (pullOm om u) y := by
  set B := pullOm om u (X.areaPt i y) with hB
  have h1 : B (X.areaT i y (areaE 0)) (X.j.J (X.areaPt i y) (X.areaT i y (areaE 0))) = X.areaJ i y (areaE 0) 1 * B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1)) := by
    rw [p1na_J_frame X hy, map_add, map_smul, map_smul, show B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 0)) = 0 from pullOm_self _, smul_zero, zero_add, smul_eq_mul]
  have h2 := h (X.areaT i y (areaE 0))
  rw [h1] at h2
  change 0 ≤ (SignType.sign (X.areaJ i y (areaE 0) 1) : ℝ) * B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1))
  rcases lt_trichotomy (X.areaJ i y (areaE 0) 1) 0 with hc | hc | hc
  · rw [sign_neg hc]; simp only [SignType.coe_neg, SignType.coe_one]; nlinarith
  · rw [hc, sign_zero]; simp
  · rw [sign_pos hc]; simp only [SignType.coe_one, one_mul]; exact nonneg_of_mul_nonneg_right h2 hc

/-- **Integral `0` implies `u^*ω = 0`**: `V` is open and closed, `N` is finite, and on `V ∖ N` the map `u` is `C¹` and `u^*ω` is not negative on complex lines. -/
theorem om_eq_zero_of_integral {m : ℕ} {X : NodalSurface m} {om : Form E Q 2} (hom : IsSmoothForm om) {u : X.S → Q} {N V : Set X.S} (hN : N.Finite) (hV : IsClopen V)
    (hint : SurfIntegrable X (pullOm om u)) (hu : ∀ z ∈ V, z ∉ N → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z) (h : ∀ z ∈ V, z ∉ N → ∀ v, 0 ≤ pullOm om u z v (X.j.J z v))
    (h0 : X.surfaceIntegral (V.indicator (pullOm om u)) = 0) : ∀ z ∈ V, z ∉ N → ∀ v, pullOm om u z v (X.j.J z v) = 0 := by
  classical
  intro z hzV hzN v
  by_contra hne
  have hpos : IsPosAt X.j om u z := isPosAt_of_one ((h z hzV hzN v).lt_of_ne' hne)
  refine h0.not_gt ?_
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have hint' := hint.indicator hV
  set σ := V.indicator (pullOm om u) with hσ
  have hd : ∀ i y, X.areaDens i (fun z => ρ i z • σ z) y = ρ i (X.areaPt i y) * X.areaDens i σ y := fun i y => by
    simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring
  have hσ1 : ∀ i y, X.areaPt i y ∈ V → X.areaDens i σ y = X.areaDens i (pullOm om u) y := fun i y hy => by
    rw [NodalSurface.areaDens, NodalSurface.areaDens, hσ, indicator_of_mem hy]
  have hσ0 : ∀ i y, X.areaPt i y ∉ V → X.areaDens i σ y = 0 := fun i y hy => by
    rw [NodalSurface.areaDens, hσ, indicator_of_notMem hy]; simp
  have hfin : ∀ i : X.S, ((extChartAt 𝓘(ℝ, E2) i) '' N).Finite := fun i => hN.image _
  have hnn : ∀ i, 0 ≤ᵐ[volume.restrict (extChartAt 𝓘(ℝ, E2) i).target] X.areaDens i fun z => ρ i z • σ z := fun i => by
    have h2 : ∀ᵐ y ∂(volume.restrict (extChartAt 𝓘(ℝ, E2) i).target), y ∉ (extChartAt 𝓘(ℝ, E2) i) '' N :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((hfin i).measure_zero _))
    filter_upwards [h2, ae_restrict_mem (isOpen_extChartAt_target i).measurableSet] with y hy hyt
    rw [hd]
    refine mul_nonneg (ρ.nonneg i _) ?_
    by_cases hyV : X.areaPt i y ∈ V
    · rw [hσ1 i y hyV]
      exact dens_nonneg hyt (h _ hyV fun h3 => hy ⟨_, h3, (extChartAt 𝓘(ℝ, E2) i).right_inv hyt⟩)
    · rw [hσ0 i y hyV]
  have h0' : ∀ i ∈ s, 0 ≤ X.chartIntegral i fun z => ρ i z • σ z := fun i _ => by
    rw [NodalSurface.chartIntegral_eq_areaDens]; exact integral_nonneg_of_ae (hnn i)
  obtain ⟨i, hi, hiz⟩ : ∃ i ∈ s, 0 < ρ i z := by
    by_contra hcon
    push Not at hcon
    have := h1 z ▸ Finset.sum_nonpos hcon
    linarith
  rw [hsum]
  refine Finset.sum_pos' h0' ⟨i, hi, ?_⟩
  rw [NodalSurface.chartIntegral_eq_areaDens, setIntegral_pos_iff_support_of_nonneg_ae (hnn i) (hint' i _ (ρ i).contMDiff (hsupp i))]
  set κ := extChartAt 𝓘(ℝ, E2) i with hκ
  have hzs : z ∈ κ.source := hsupp i (subset_tsupport _ hiz.ne')
  obtain ⟨O, hO1, hO2, hO3⟩ := mem_nhds_iff.1 (hpos.eventually hom (hu z hzV hzN))
  let W : Set X.S := ({y | 0 < ρ i y} ∩ V) ∩ O
  have hW : IsOpen W := ((isOpen_lt continuous_const (ρ i).contMDiff.continuous).inter hV.2).inter hO2
  have hO : IsOpen (κ.target ∩ κ.symm ⁻¹' W) := (continuousOn_extChartAt_symm i).isOpen_inter_preimage (isOpen_extChartAt_target i) hW
  refine (hO.measure_pos volume ⟨κ z, κ.map_source hzs, ?_⟩).trans_le (measure_mono ?_)
  · change κ.symm (κ z) ∈ W
    rw [κ.left_inv hzs]; exact ⟨⟨hiz, hzV⟩, hO3⟩
  · rintro y ⟨hy, ⟨hy1, hy3⟩, hy2⟩
    refine ⟨?_, hy⟩
    rw [mem_support, hd, hσ1 i y hy3]
    exact (mul_pos hy1 ((isPosAt_iff_dens hy).1 (hO1 hy2))).ne'

end Integral

/-! ## 2. Components of buildings -/

section Component

open NodedSurface

/-- A component as a surface of its own. -/
theorem simplyConnected_part {X : NodedSurface} {x : X.S} {U : Opens X.S} {hU : IsClosed (U : Set X.S)} (hx : (U : Set X.S) = connectedComponent x) (hs : SimplyConnectedSpace (connectedComponent x))
    (y : (X.part U hU).S) : connectedComponent y = univ ∧ SimplyConnectedSpace (connectedComponent y) := by
  have e0 : SimplyConnectedSpace (U : Set X.S) := by rw [hx]; exact hs
  have e1 : SimplyConnectedSpace (X.part U hU).S := e0
  have h1 : connectedComponent y = univ := PreconnectedSpace.connectedComponent_eq_univ y
  refine ⟨h1, ?_⟩
  rw [h1]
  exact (Homeomorph.Set.univ (X.part U hU).S).toHomotopyEquiv.simplyConnectedSpace

end Component

namespace Building

variable {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {d : WeightSequence J} {α : Building H 3 (d.δ 0).δ}

open NodedSurface

/-- **The trivial cylinders of a building are regular**: `U` is a component of the domain which is a trivial cylinder, and `(a, u)` is `J̃`-holomorphic on `U`; no condition on the other components and
none on the parametrization. The operator over `U` with all asymptotic constants at both ends is onto on every level, and its kernel consists of the fields `b ∂_a + λ R(u)`. -/
theorem cyl_regular_component [CompactSpace Q] (hl : ∀ m, α.IsLevel d m) {x : α.dom.S} (ht : α.data.IsTrivialCyl x) {U : Opens α.dom.S} (hU : IsClosed (U : Set α.dom.S))
    (hx : (U : Set α.dom.S) = connectedComponent x) (hol : ∀ y ∈ U, y ∉ α.data.punct → y ∉ α.dom.nodalPts → ∀ v, α.dom.tmap α.data.a α.data.u y (α.dom.j.J y v) =
      J.Jtilde (α.data.u y) (α.dom.tmap α.data.a α.data.u y v))
    [Fintype ((α.ends d).restr U hU).Γ] (D : PunctChoice ((α.ends d).restr U hU) J (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y))) :
    ∃ h : ((α.ends d).restr U hU).IsSmoothCylMap J.Jtilde (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y)), ∀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ),
      Surjective ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) ∧
      finrank ℝ (LinearMap.ker ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) = 2 ∧
      ∀ x : ((ScBanach.const (((α.ends d).restr U hU).Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m,
        (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m x = 0 ↔ ∃ c : ℝ × ℝ, ∀ y ∉ ((α.ends d).restr U hU).pts,
          EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + (D.fields 𝒜 h).X x.1 y = constSec H Φ (fun y => α.data.u (pval hU y)) c y := by
  have hB := α.isBuilding
  obtain ⟨hs, z, hz, z', hz', hne, hsp, hoo, P, hP, -⟩ := id ht
  have hzx : z ∈ connectedComponent x := (hsp ▸ (Or.inl rfl : z ∈ ({z, z'} : Set _)) : z ∈ α.data.special ∩ connectedComponent x).2
  have hzx' : z' ∈ connectedComponent x := (hsp ▸ (Or.inr rfl : z' ∈ ({z, z'} : Set _)) : z' ∈ α.data.special ∩ connectedComponent x).2
  have hnod : ∀ y ∈ U, y ∈ α.dom.nodalPts → y = z ∨ y = z' := fun y hy hy' => by
    have h1 : y ∈ α.data.special ∩ connectedComponent x := ⟨Or.inr hy', hx ▸ hy⟩
    rw [hsp] at h1; exact h1
  have hpn : ∀ y ∈ U, y ∈ (α.ends d).pts → y = z ∨ y = z' := fun y hy hy' => by
    rcases hy' with h1 | ⟨p, hp, h2⟩
    · have h3 : y ∈ α.data.special ∩ connectedComponent x := ⟨BuildingData.punct_subset_special h1, hx ▸ hy⟩
      rw [hsp] at h3; exact h3
    · exact hnod y hy ⟨p, hp.1, h2⟩
  have hzp : z ∈ α.data.punct := Or.inl hz
  have hzp' : z' ∈ α.data.punct := Or.inr hz'
  have hDU : ∀ y ∈ U, ∀ p ∈ (α.ends d).D, y ∉ p := fun y hy p hp hyp => by
    rcases hnod y hy ⟨p, hp.1, hyp⟩ with rfl | rfl
    · exact hp.2 _ hyp hzp
    · exact hp.2 _ hyp hzp'
  have hsat : (α.ends d).IsSaturated U := fun y y' hyy hy => (hDU y hy _ hyy (Sym2.mem_mk_left _ _)).elim
  refine ⟨(isSmoothCylMap hl).restr hsat, fun hℓ m => ?_⟩
  -- no nodes in the component
  have hfl : α.data.floor z = α.data.floor z' := hB.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hzx hzx'
  have hzz : s(z, z') ∉ α.dom.nodes := fun h1 => by
    rcases hz with h2 | ⟨w, h2, h3⟩
    · exact disjoint_left.1 hB.free_nodal (Or.inr h2) ⟨_, h1, Sym2.mem_mk_left _ _⟩
    · have h4 := α.dom.disjoint _ h1 _ h2 z (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      have h5 : z' = w := Sym2.congr_right.1 h4
      rw [← h5, ← hfl] at h3; omega
  have hN : (α.dom.part U hU).nodes = ∅ := eq_empty_of_forall_notMem fun p => by
    induction p using Sym2.ind with
    | _ y y' =>
      intro hp
      have hp' : s(pval hU y, pval hU y') ∈ α.dom.nodes := hp
      have h1 := hnod _ (pval_mem y) ⟨_, hp', Sym2.mem_mk_left _ _⟩
      have h2 := hnod _ (pval_mem y') ⟨_, hp', Sym2.mem_mk_right _ _⟩
      have h3 : pval hU y ≠ pval hU y' := fun h => α.dom.not_diag _ hp' (Sym2.mk_isDiag_iff.2 h)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact h3 (h1.trans h2.symm)
      · rw [h1, h2] at hp'; exact hzz hp'
      · rw [h1, h2, Sym2.eq_swap] at hp'; exact hzz hp'
      · exact h3 (h1.trans h2.symm)
  obtain ⟨y, hy⟩ := exists_pval (hU := hU) (show z ∈ U from (hx ▸ hzx : z ∈ (U : Set _)))
  obtain ⟨y', hy'⟩ := exists_pval (hU := hU) (show z' ∈ U from (hx ▸ hzx' : z' ∈ (U : Set _)))
  have hΓ : ((α.ends d).restr U hU).pts = {y, y'} := by
    ext w
    rw [EndSystem.pts_restr hsat]
    constructor
    · intro h1
      exact (hpn _ (pval_mem w) h1).imp (fun h => pval_injective (h.trans hy.symm)) fun h => pval_injective (h.trans hy'.symm)
    · rintro (rfl | rfl)
      · rw [hy]; exact Or.inl hzp
      · rw [hy']; exact Or.inl hzp'
  -- the ends
  obtain ⟨𝒪⟩ := nonempty_orbitData hl
  have o1 := 𝒪.end_ ⟨z, hzp⟩
  have o2 := 𝒪.end_ ⟨z', hzp'⟩
  rw [eps_pos 𝒪 ⟨z, hzp⟩ hz, orbit_eq 𝒪 ⟨z, hzp⟩ hP] at o1
  rw [eps_neg 𝒪 ⟨z', hzp'⟩ hz', orbit_eq 𝒪 ⟨z', hzp'⟩ (hoo ▸ hP)] at o2
  have key : ∀ {w : α.dom.S} {φ : OpenPartialHomeomorph α.dom.S ℂ} {ε c : ℝ} {γ : EmbeddedLoop E Q} {w' : (α.dom.part U hU).S}, pval hU w' = w → OrbitEndAt (α.ends d) J α.data.a α.data.u w φ ε c P.1 γ →
      OrbitEndAt ((α.ends d).restr U hU) J (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y)) w' (down hU φ w') ε c P.1 γ := by
    rintro _ φ ε c γ w' rfl h1
    exact ⟨h1.sign, h1.reeb, h1.mem, h1.adm, h1.end_.restr⟩
  -- the area
  have hne' : Nonempty α.dom.S := ⟨x⟩
  have hreg : ∀ w ∉ α.data.punct ∪ α.dom.nodalPts, w ∉ (α.ends d).pts := fun w hw h1 => hw (h1.imp id fun ⟨p, hp, h2⟩ => ⟨p, hp.1, h2⟩)
  have hclo : IsClopen (connectedComponent x) := hx ▸ ⟨hU, U.isOpen⟩
  have hxU : ∀ w, w ∈ connectedComponent x → w ∈ U := fun w hw => (hx ▸ hw : w ∈ (U : Set α.dom.S))
  have harea := om_eq_zero_of_integral (X := α.dom.conn) (om := H.om) H.smooth_om (N := α.data.punct ∪ α.dom.nodalPts) (V := connectedComponent x)
    (hB.finite_punct.union α.dom.finite_nodalPts) hclo (hB.integrable le_rfl (d.δ 0).pos hne')
    (fun w _ hw => ((isSmoothCylMap hl).smooth w (hreg w hw)).2.of_le (by simp)) (fun w hwx hw v => om_nonneg_of_hol (hol w (hxU w hwx) (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h)) v))
    (hB.area_eq_zero_of_isTrivialCyl le_rfl (d.δ 0).pos ht)
  have hoff : ∀ w ∉ ((α.ends d).restr U hU).pts, pval hU w ∉ (α.ends d).pts ∧ pval hU w ∉ α.data.punct ∪ α.dom.nodalPts := fun w hw => by
    have h1 : pval hU w ∉ (α.ends d).pts := fun h => hw ((EndSystem.pts_restr hsat).2 h)
    refine ⟨h1, ?_⟩
    rintro (h2 | h2)
    · exact h1 (Or.inl h2)
    · rcases hnod _ (pval_mem w) h2 with h3 | h3
      · rw [h3] at h1; exact h1 (Or.inl hzp)
      · rw [h3] at h1; exact h1 (Or.inl hzp')
  have hdu : ∀ w ∉ ((α.ends d).restr U hU).pts, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => α.data.u (pval hU y)) w = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u (pval hU w) : E2 →L[ℝ] E) := fun w hw =>
    ((((isSmoothCylMap hl).smooth _ (hoff w hw).1).2.mdifferentiableAt (by simp)).hasMFDerivAt.comp w (hasMFDerivAt_pval w)).mfderiv
  have hda : ∀ w ∉ ((α.ends d).restr U hU).pts, (α.dom.part U hU).d (fun y => α.data.a (pval hU y)) w = α.dom.d α.data.a (pval hU w) := fun w hw =>
    d_part (((isSmoothCylMap hl).smooth _ (hoff w hw).1).1.mdifferentiableAt (by simp))
  obtain ⟨c1, c2⟩ := simplyConnected_part (hU := hU) hx hs y
  exact cyl_regular_rep 𝒜 c2 c1 hN (fun h => hne (hy.symm.trans ((congrArg (pval hU) h).trans hy'))) hΓ _ (fun w hw v => by
      have h1 := hol _ (pval_mem w) (fun h => (hoff w hw).2 (Or.inl h)) (fun h => (hoff w hw).2 (Or.inr h)) v
      have h2 : ∀ v, (α.dom.part U hU).tmap (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y)) w v = α.dom.tmap α.data.a α.data.u (pval hU w) v := fun v =>
        Prod.ext (congrArg (fun L : E2 →L[ℝ] ℝ => L v) (hda w hw)) (congrArg (fun L : E2 →L[ℝ] E => L v) (hdu w hw))
      rw [h2, h2]; exact h1) (fun w hw v => by
      have h1 := harea (pval hU w) (hx ▸ pval_mem w) (hoff w hw).2 v
      have h2 : pullOm H.om (fun y => α.data.u (pval hU y)) w = pullOm H.om α.data.u (pval hU w) := by
        rw [pullOm, pullOm, hdu w hw]
      rw [h2]; exact h1) (key hy o1) (key hy' o2) D hℓ m

/-- **In a `J̃`-holomorphic building all trivial cylinders are regular.** -/
theorem IsHolomorphic.cyl_regular_component [CompactSpace Q] (hh : α.IsHolomorphic) (hl : ∀ m, α.IsLevel d m) {x : α.dom.S} (ht : α.data.IsTrivialCyl x) {U : Opens α.dom.S}
    (hU : IsClosed (U : Set α.dom.S)) (hx : (U : Set α.dom.S) = connectedComponent x) [Fintype ((α.ends d).restr U hU).Γ]
    (D : PunctChoice ((α.ends d).restr U hU) J (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y))) :
    ∃ h : ((α.ends d).restr U hU).IsSmoothCylMap J.Jtilde (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y)), ∀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ),
      Surjective ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) ∧
      finrank ℝ (LinearMap.ker ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) = 2 := by
  obtain ⟨h, h1⟩ := Building.cyl_regular_component 𝒜 hl ht hU hx (fun y _ h1 h2 v => hh y h1 h2 v) D
  exact ⟨h, fun hℓ m => ⟨(h1 hℓ m).1, (h1 hℓ m).2.1⟩⟩

end Building

end SFT
