import SFT.Building.PubBuilding
import SFT.Building.NodeSmooth
import SFT.Building.EndRegularityOrbit

/-!
# The two definitions of a holomorphic building agree

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Proposition 5.6 and Section 7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
arXiv 1808.07147, Definitions 3.1 and 3.2.  `IsPubBuilding.isBuilding` is one direction.  Here is the other one: a holomorphic building of class `(3, δ₀)` is smooth off the punctures, also at the nodes, and its maps converge at
the punctures in `C^∞(S¹)`.

* `exists_iteratedDeriv_le`: a function which is of class `(k, δ)` at the end for all `k` tends to `0` with all derivatives in `t`.
* `hasEnd_all`: at a puncture, holomorphic maps of class `(3, d)` are of class `(k, d)` for all `k`.
* **`isPubBuilding_iff`**: for holomorphic buildings the two sets of conditions are equivalent.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. All derivatives in `t` -/

/-- **Functions which are of class `(k, δ)` at the end for all `k`** tend to `0` with all derivatives in `t`. -/
theorem exists_iteratedDeriv_le {δ : ℝ} (j : ℕ) : ∀ {F : ℝ × ℝ → ℝ} {S : ℝ}, ContDiffOn ℝ ∞ F {p | S < p.1} → (∀ k, 3 ≤ k → P1WiEnd k δ F) → ∀ ε, 0 < ε →
    ∃ S' : ℝ, ∀ s, S' ≤ s → ∀ t, |iteratedDeriv j (fun t => F (s, t)) t| ≤ ε := by
  induction j with
  | zero =>
    intro F S _ h ε hε
    obtain ⟨s, hs⟩ := eventually_lt_of_end le_rfl (h 3 le_rfl) hε
    exact ⟨s, fun s' hs' t => by rw [iteratedDeriv_zero]; exact (hs (s', t) hs').le⟩
  | succ j ih =>
    intro F S hF h ε hε
    have hop : IsOpen {p : ℝ × ℝ | S < p.1} := isOpen_lt continuous_const continuous_fst
    obtain ⟨S', h1⟩ := ih (F := fun p => fderiv ℝ F p (0, 1)) (S := S) ((hF.fderiv_of_isOpen hop (m := ∞) (by simp)).clm_apply contDiffOn_const) (fun k hk => (end_fderiv (by omega) (h (k + 1) (by omega))).2) ε hε
    refine ⟨max S' (S + 1), fun s hs t => ?_⟩
    have hsS : S < s := by have := (le_max_right _ _).trans hs; linarith
    have e : deriv (fun t => F (s, t)) = fun t => fderiv ℝ F (s, t) (0, 1) := funext fun t =>
      (((hF.contDiffAt (hop.mem_nhds (show (s, t) ∈ {p : ℝ × ℝ | S < p.1} from hsS))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
    rw [iteratedDeriv_succ', e]
    exact h1 s ((le_max_left _ _).trans hs) t

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 2. The punctures -/

section End

variable {X : NodedSurface} {z : X.S} {a : X.S → ℝ} {u : X.S → Q} {P : PeriodicOrbit E Q} {b : Bool} {d : ℝ}

theorem eventually_crForm_zero (hh : ∀ᶠ y in 𝓝[≠] z, CylHol J.Jtilde X.j a u y) : ∀ᶠ y in 𝓝[≠] z, crForm {z} J.Jtilde a u y = 0 := by
  filter_upwards [hh] with y hy
  by_cases h : y ∈ ({z} : Set X.S)
  · exact crForm_of_mem h
  · rw [crForm, if_neg h]
    ext1 v
    have h1 := hy.holo v
    have h3 : J.Jtilde (u y) (J.Jtilde (u y) (tmapM (E := E) a u y v)) = -tmapM (E := E) a u y v := J.toCylJ.sq (u y) (tmapM (E := E) a u y v)
    change (1 / 2 : ℝ) • (tmapM (E := E) a u y v + J.Jtilde (u y) (tmapM (E := E) a u y (X.j.J y v))) = 0
    rw [h1, h3, add_neg_cancel, smul_zero]

/-- **All classes at a puncture.** -/
theorem hasEnd_all [T2Space Q] [CompactSpace Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) (hh : ∀ᶠ y in 𝓝[≠] z, CylHol J.Jtilde X.j a u y) (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi)
    (h : X.HasEnd 3 d (sgn b) P a u z) (k : ℕ) (hk : 3 ≤ k) : X.HasEnd k d (sgn b) P a u z := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have hsm : ∀ᶠ y in 𝓝[≠] z, ∀ᶠ w in 𝓝 y, CylHol J.Jtilde X.j a u w := by
      filter_upwards [eventually_eventually_nhdsWithin.2 hh, self_mem_nhdsWithin] with y hy hy'
      rwa [(isOpen_compl_singleton (x := z)).nhdsWithin_eq hy'] at hy
    refine hasOrbitRegularity hn J X z {z} a u k d d (sgn b) P hk hd.1 le_rfl h2 hP hd (isEndSign_sgn b) rfl self_mem_nhdsWithin (hh.mono fun y hy => ⟨hy.smooth_a.continuousAt, hy.smooth_u.continuousAt⟩)
      (hsm.mono fun y hy => ⟨isHlocNear_of_contMDiffAt hk (hy.mono fun z hz => hz.smooth_a), isHlocNear_of_contMDiffAt hk (hy.mono fun z hz => hz.smooth_u)⟩) (fun φ hφ c f _ => ?_) ih
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (eventually_crForm_zero hh)
    refine (EndSystem.EndBundle.end_zero (E := ℝ) hd.1.le).congr (s₁ := s) fun p hp => ?_
    rw [show crForm {z} J.Jtilde a u (X.polar φ p) = 0 from (hs p hp).2]
    exact (map_zero _).symm

/-- **The asymptotics of Proposition 5.6 from the class `(3, d)`.** -/
theorem exists_endLimit [T2Space Q] [CompactSpace Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) (hh : ∀ᶠ y in 𝓝[≠] z, CylHol J.Jtilde X.j a u y) (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi)
    (h : X.HasEnd 3 d (sgn b) P a u z) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) :
    ∃ γ ∈ P.reps, EndLimit b P γ.1 (fun p => a (X.polar φ p)) (fun p => u (X.polar φ p)) := by
  have ha : ∀ᶠ y in 𝓝[≠] z, ContinuousAt a y := hh.mono fun y hy => hy.smooth_a.continuousAt
  have hu : ∀ᶠ y in 𝓝[≠] z, ContinuousAt u y := hh.mono fun y hy => hy.smooth_u.continuousAt
  have hε := isEndSign_sgn b
  obtain ⟨c, γ, hγ, h3⟩ := h.read hε (by norm_num) hd.1.le h2 ha hu hφ
  have hall : ∀ k, 3 ≤ k → X.EndRep k d (sgn b) P a u φ c γ := fun k hk => by
    obtain ⟨c', γ', hγ', h4⟩ := (hasEnd_all hn hP hh hd h2 h k hk).read hε (by omega) hd.1.le h2 ha hu hφ
    obtain ⟨-, -, rfl, rfl⟩ := h3.unique le_rfl hk hε hε hγ hγ' h4
    exact h4
  obtain ⟨s₀, h5⟩ := hφ.exists_polar_mem hh
  have hcur : ∀ p : ℝ × ℝ, s₀ < p.1 → CurveHol J (fun p => a (X.polar φ p)) (fun p => u (X.polar φ p)) p := fun p hp => (h5 p hp.le).2.strip (holStrip_polar hφ (h5 p hp.le).1)
  refine ⟨γ, hγ, fun f hf j ε hε' => ?_, fun j ε hε' => ?_⟩
  · refine exists_iteratedDeriv_le (δ := d) (S := s₀) j (fun p hp => ?_) (fun k hk => (hall k hk).u_cls f hf) ε hε'
    exact ((contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp p (hcur p hp).2.1)).sub ((NodedSurface.contDiff_loop γ (sgn b * P.k) hf).comp contDiff_snd).contDiffAt).contDiffWithinAt
  · set F : ℝ × ℝ → ℝ := fun p => a (X.polar φ p) - (sgn b * P.T * p.1 + c) with hF
    have hFs : ContDiffOn ℝ ∞ F {p | s₀ < p.1} := fun p hp => ((hcur p hp).1.sub (by fun_prop)).contDiffWithinAt
    obtain ⟨S, hS⟩ := exists_iteratedDeriv_le (δ := d) j hFs (fun k hk => (hall k hk).a_cls) (ε / 2) (half_pos hε')
    refine ⟨max (max S 1) (2 * |c| / ε), fun s hs t => ?_⟩
    have hs1 : 1 ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
    have hsS : S ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
    have hsc : |c| ≤ ε / 2 * s := by
      have := (le_max_right _ _).trans hs
      rw [div_le_iff₀ hε'] at this; linarith
    have hs0 : 0 < s := by linarith
    have e : (fun t : ℝ => a (X.polar φ (s, t)) / s - sgn b * P.T) = fun t => s⁻¹ * (c + F (s, t)) := funext fun t => by
      rw [hF]; simp only; field_simp; ring
    have h6 := hS s hsS t
    rw [e, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [iteratedDeriv_zero] at h6 ⊢
      refine (abs_add_le _ _).trans ?_
      nlinarith
    · rw [iteratedDeriv_const_add hj]
      nlinarith

end End

/-! ## 3. Buildings -/

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {δ₀ : OrbitsStar H → ℝ}

/-- The area of a part of an end is at most the area of the building. -/
theorem IsBuilding.exists_area_le [T2Space Q] (hB : B.IsBuilding 3 δ₀) (hδ : ∀ o, 0 < δ₀ o) (hh : ∀ x ∉ B.punct, x ∉ X.nodalPts → ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)) {z : X.S}
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) :
    ∃ A S : ℝ, ∀ s₁ s₂ τ, S ≤ s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (fun p => B.u (X.polar φ p)) q ≤ A := by
  obtain ⟨s₀, h0⟩ := hφ.exists_polar_mem (hB.eventually_punct z)
  refine ⟨X.surfaceIntegral (pullOm H.om B.u), s₀, fun s₁ s₂ τ hs => ?_⟩
  have e : (Icc s₁ s₂ ×ˢ Icc τ (τ + 1) : Set (ℝ × ℝ)) =ᵐ[volume] Ioo s₁ s₂ ×ˢ Ioo τ (τ + 1) := Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
  rw [setIntegral_congr_set e]
  have hn : ∀ p ∈ Ioo s₁ s₂ ×ˢ Ioo τ (τ + 1), s₀ ≤ p.1 := fun p hp => hs.trans hp.1.1.le
  have hhol : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → HolStrip X.j (X.polar φ) p := fun p hp => holStrip_polar hφ (h0 p hp).1
  have hJ : IsJCyl J (Ici s₀) (fun p => B.a (X.polar φ p)) fun p => B.u (X.polar φ p) :=
    isJCyl_of_curveHol (fun p hp => (hB.cylHol J hh (h0 p hp).2.1 (h0 p hp).2.2.1).strip (hhol p hp)) (fun s t => by rw [NodedSurface.polar_add_one]) fun s t => by rw [NodedSurface.polar_add_one]
  refine hB.setIntegral_cylOm_le hδ J hh (κ := X.polar φ) (isOpen_Ioo.prod isOpen_Ioo) (fun p hp => (hhol p (hn p hp)).1.mdifferentiableAt (by simp)) (fun p hp q hq hpq => ?_) (fun p hp => ⟨(h0 p (hn p hp)).2.1, (h0 p (hn p hp)).2.2.1⟩) fun p hp => ?_
  · obtain ⟨e1, k, e2⟩ := expPolar_injOn (φ.symm.injOn (h0 p (hn p hp)).1 (h0 q (hn q hq)).1 hpq)
    have b1 := hp.2; have b2 := hq.2
    have b3 : (-1 : ℝ) < k := by have := b1.1; have := b2.2; linarith
    have b4 : (k : ℝ) < 1 := by have := b1.2; have := b2.1; linarith
    have b5 : k = 0 := by
      have c1 : (-1 : ℤ) < k := by exact_mod_cast b3
      have c2 : k < 1 := by exact_mod_cast b4
      omega
    exact Prod.ext e1 (by rw [e2, b5]; simp)
  · obtain ⟨D, hD, -, -, h4⟩ := hJ.jeq (p := p) (hn p hp)
    have h5 := om_nonneg_J J (B.u (X.polar φ p)) (D (0, 1)) (fderiv ℝ (fun p => B.a (X.polar φ p)) p (0, 1))
    change 0 ≤ H.om (B.u (X.polar φ p)) ![(dPl (fun p => B.u (X.polar φ p)) p (1, 0) : E), (dPl (fun p => B.u (X.polar φ p)) p (0, 1) : E)]
    rw [← hD, h4]
    have h6 : ∀ x y : E, H.om (B.u (X.polar φ p)) ![x, y] = -H.om (B.u (X.polar φ p)) ![y, x] := fun x y => two_swap _ _ _
    rw [h6, ← twoL_apply, ← map_neg, twoL_apply]
    refine h5.trans_eq (congrArg (fun x : E => H.om (B.u (X.polar φ p)) ![D (0, 1), x]) ?_)
    rw [neg_sub, neg_smul, sub_neg_eq_add, add_comm]

/-- **A holomorphic building of class `(3, δ₀)`** is a holomorphic building in the sense of the compactness theorem. -/
theorem IsBuilding.isPubBuilding [T2Space Q] [CompactSpace Q] (hn : 2 ≤ n) (δ : WeightSequence J) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    (hh : ∀ x ∉ B.punct, x ∉ X.nodalPts → ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)) : B.IsPubBuilding J := by
  have hev : ∀ x, ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j B.a B.u y := fun x => (hB.eventually_punct x).mono fun y hy => hB.cylHol J hh hy.1 hy.2.1
  have hop : IsOpen B.punctᶜ := hB.finite_punct.isClosed.isOpen_compl
  -- smoothness, also at the nodes
  have hsm : ∀ x ∉ B.punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ B.a x ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ B.u x := fun x hx => by
    by_cases hx' : x ∈ X.nodalPts
    · obtain ⟨y, hxy⟩ : ∃ y, B.IsNode x y := by
        obtain ⟨e, he, hxe⟩ := hx'
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
        refine ⟨y, he, ?_⟩
        rcases hB.floor_node x y he with h | h | h
        · exact h
        · exact absurd (Or.inl (Or.inr ⟨y, h⟩)) hx
        · exact absurd (Or.inr (Or.inr ⟨y, h⟩)) hx
      obtain ⟨h1, h2, -⟩ := hB.nodal x y hxy
      exact contMDiffAt_of_classNear ((δ.δ 0).pos _) ((δ.δ 0).lt _) (hev x) (hB.continuousOn_a.continuousAt (hop.mem_nhds hx)) (hB.continuousOn_u.continuousAt (hop.mem_nhds hx)) h1 h2
    · exact ⟨(hB.cylHol J hh hx hx').smooth_a, (hB.cylHol J hh hx hx').smooth_u⟩
  have hend : ∀ z (b : Bool) (P : orbits H), X.HasEnd 3 ((δ.δ 0).δ (some P)) (sgn b) P.1 B.a B.u z → PubEnd X H b P.1 B.a B.u z := fun z b P h => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart z
    obtain ⟨γ, hγ, h1⟩ := exists_endLimit hn P.2 (hev z) ((δ.δ 0).admissible P) ((δ.δ 0).lt _) h hφ
    exact ⟨φ, hφ, γ, hγ, h1, hB.exists_area_le (δ.δ 0).pos hh hφ⟩
  exact
  { finite_neg := hB.finite_neg
    finite_mark := hB.finite_mark
    finite_pos := hB.finite_pos
    neg_mark := hB.neg_mark
    neg_pos := hB.neg_pos
    mark_pos := hB.mark_pos
    free_nodal := hB.free_nodal
    floor_const := hB.floor_const
    floor_le := hB.floor_le
    floor_node := hB.floor_node
    floor_neg := hB.floor_neg
    floor_pos := hB.floor_pos
    orbit_none := hB.orbit_none
    orbit_iface := hB.orbit_iface
    smooth_a := fun x hx => (hsm x hx).1
    smooth_u := fun x hx => (hsm x hx).2
    hol := fun x hx v => by
      by_cases hx' : x ∈ X.nodalPts
      · exact (cylHol_of_punctured (hev x) (hsm x hx).1 (hsm x hx).2).holo v
      · exact hh x hx hx' v
    nodal := fun x y hxy => (hB.nodal x y hxy).2.2
    end_pos := fun z hz P hP => hend z true P (by rw [sgn_true]; exact hB.end_pos z hz P hP)
    end_neg := fun z hz P hP => hend z false P (by rw [sgn_false]; exact hB.end_neg z hz P hP)
    angle_iface := hB.angle_iface
    angle_empty := hB.angle_empty
    angle_match := hB.angle_match
    stable := hB.stable
    nontrivial := hB.nontrivial }

/-- **The two definitions of a holomorphic building agree.** -/
theorem isPubBuilding_iff [T2Space Q] [CompactSpace Q] (hn : 2 ≤ n) (δ : WeightSequence J) :
    B.IsPubBuilding J ↔ B.IsBuilding 3 (δ.δ 0).δ ∧ ∀ x ∉ B.punct, x ∉ X.nodalPts → ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v) :=
  ⟨fun h => ⟨h.isBuilding hn δ, fun x hx _ => h.hol x hx⟩, fun h => h.1.isPubBuilding hn δ h.2⟩

end BuildingData

end SFT
