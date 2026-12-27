import SFT.Building.FiltrationContact
import SFT.Building.CylRegularRepBuilding

/-!
# The bound of the periods by the area

The setting is that of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1 and Lecture 3.4. The bound is used for the finiteness of the sums in Eliashberg–Givental–Hofer,
*Introduction to Symplectic Field Theory* (arXiv math/0010059), Section 2.2, for stable Hamiltonian structures which do not come from a contact form.

Let `(λ, ω)` be a stable Hamiltonian structure on a closed manifold and `J` a compatible complex structure on `ker λ`. From `i_R dλ = 0` and the compactness of `Q` one gets `|dλ(v, r R + J v)| ≤ C ω(v, r R + J v)` for all
tangent vectors `v`, so `|u*dλ| ≤ C u*ω` on the complex lines for a `J̃`-holomorphic map `(a, u)`. The integral of `u*dλ` is the sum of the periods at the positive ends minus the sum at the negative ends.

* `CompatibleJ.exists_dlam_le`: the constant `C`.
* `IsEndMap.integral_dlam_eq`: `∫_S u*dλ = ∑ ε_x T_x` for a map with periodic ends, for every stable Hamiltonian structure. For `ω = dλ` this is `IsEndMap.integral_eq_periods`.
* `IsBuilding.integral_dlam_eq`: the same for an open and closed part of a building.
* `IsBuilding.totalPeriod_posAll_sub`: the contributions of the interfaces cancel.
* **`exists_period_bound`**: there is `C ≥ 0`, which depends on `(λ, ω)` and `J` only, with `|T(P) - T(N)| ≤ C · A` for every `J̃`-holomorphic stable building with positive ends `P`, negative ends `N` and area `A`.
* `Building.totalPeriod_sub_eq_area`: for `ω = dλ` one has `T(P) - T(N) = A`, for all stable buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The pointwise bound -/

namespace StableHamiltonian

/-- For a `2`-form `w` with `i_R w = 0`: `w(v, r R + J v) = w(v', J v')` with the component `v'` of `v` in `ker λ`. -/
theorem CompatibleJ.two_apply_xi (J : H.CompatibleJ) {q : Q} {w : E [⋀^Fin 2]→L[ℝ] ℝ} (hw : ∀ v, w ![H.reeb q, v] = 0) (v : E) (r : ℝ) :
    w ![v, r • H.reeb q + J.J q v] = w ![v - H.lam q ![v] • H.reeb q, J.J q (v - H.lam q ![v] • H.reeb q)] := by
  have h1 : ∀ v, w ![v, H.reeb q] = 0 := fun v => by rw [two_swap, hw, neg_zero]
  have h2 : J.J q (v - H.lam q ![v] • H.reeb q) = J.J q v := by rw [map_sub, map_smul, J.reeb, smul_zero, sub_zero]
  rw [h2]
  simp only [← twoL_apply] at hw h1 ⊢
  simp only [map_add, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, hw, h1, smul_zero, zero_add, sub_zero]

/-- **`|dλ(v, r R + J v)| ≤ C ω(v, r R + J v)`** for all tangent vectors `v`, on a closed manifold. -/
theorem CompatibleJ.exists_dlam_le [CompactSpace Q] (J : H.CompatibleJ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Q) (v : E) (r : ℝ), |dForm H.lam q ![v, r • H.reeb q + J.J q v]| ≤ C * H.om q ![v, r • H.reeb q + J.J q v] := by
  obtain ⟨ε, h0, hε⟩ := J.exists_isAdmissibleFor
  refine ⟨ε⁻¹, (inv_pos.2 h0).le, fun q v r => ?_⟩
  rw [J.two_apply_xi (H.dlam_reeb q), J.two_apply_xi (H.om_reeb q)]
  set w := v - H.lam q ![v] • H.reeb q with hw
  rcases eq_or_ne w 0 with h | h
  · simp only [← twoL_apply, h, map_zero, abs_zero, mul_zero, le_refl]
  · have h1 := hε ε (abs_of_pos h0).le q w (H.sub_mem_xi q v) h
    have h2 := hε (-ε) (by rw [abs_neg, abs_of_pos h0]) q w (H.sub_mem_xi q v) h
    rw [inv_mul_eq_div, le_div_iff₀ h0, show |dForm H.lam q ![w, J.J q w]| * ε = |ε * dForm H.lam q ![w, J.J q w]| from by rw [abs_mul, abs_of_pos h0, mul_comm], abs_le]
    constructor <;> linarith

end StableHamiltonian

/-! ## 2. Integrals of forms which are not negative on complex lines -/

/-- The density of a field of alternating forms which is not negative on complex lines is not negative. -/
theorem areaDens_nonneg {m : ℕ} {X : NodalSurface m} {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0) {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (h : ∀ v, 0 ≤ σ (X.areaPt i y) v (X.j.J (X.areaPt i y) v)) : 0 ≤ X.areaDens i σ y := by
  set B := σ (X.areaPt i y) with hB
  have h1 : B (X.areaT i y (areaE 0)) (X.j.J (X.areaPt i y) (X.areaT i y (areaE 0))) = X.areaJ i y (areaE 0) 1 * B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1)) := by
    rw [p1na_J_frame X hy, map_add, map_smul, map_smul, show B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 0)) = 0 from halt _ _, smul_zero, zero_add, smul_eq_mul]
  have h2 := h (X.areaT i y (areaE 0))
  rw [h1] at h2
  change 0 ≤ (SignType.sign (X.areaJ i y (areaE 0) 1) : ℝ) * B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1))
  rcases lt_trichotomy (X.areaJ i y (areaE 0) 1) 0 with hc | hc | hc
  · rw [sign_neg hc]; simp only [SignType.coe_neg, SignType.coe_one]; nlinarith
  · rw [hc, sign_zero]; simp
  · rw [sign_pos hc]; simp only [SignType.coe_one, one_mul]; exact nonneg_of_mul_nonneg_right h2 hc

/-- **The integral of a field of alternating forms which is not negative on complex lines**, off a finite set, is not negative. -/
theorem surfaceIntegral_nonneg {m : ℕ} {X : NodalSurface m} {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0) {N : Set X.S} (hN : N.Finite)
    (h : ∀ z ∉ N, ∀ v, 0 ≤ σ z v (X.j.J z v)) : 0 ≤ X.surfaceIntegral σ := by
  classical
  obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [hsum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [NodalSurface.chartIntegral_eq_areaDens]
  refine integral_nonneg_of_ae ?_
  have h2 : ∀ᵐ y ∂(volume.restrict (extChartAt 𝓘(ℝ, E2) i).target), y ∉ (extChartAt 𝓘(ℝ, E2) i) '' N :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((hN.image _).measure_zero _))
  filter_upwards [h2, ae_restrict_mem (isOpen_extChartAt_target i).measurableSet] with y hy hyt
  refine areaDens_nonneg (fun x a => by simp [halt]) hyt fun v => ?_
  exact mul_nonneg (ρ.nonneg i _) (h _ (fun h3 => hy ⟨_, h3, (extChartAt 𝓘(ℝ, E2) i).right_inv hyt⟩) v)

/-- **A bound on complex lines gives a bound of the integrals**: if `|τ(v, j v)| ≤ C σ(v, j v)` off a finite set, then `|∫ τ| ≤ C ∫ σ`. -/
theorem abs_surfaceIntegral_le_of_lines {m : ℕ} {X : NodalSurface m} {σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (hσ : ∀ x a, σ x a a = 0) (hτ : ∀ x a, τ x a a = 0) (iσ : SurfIntegrable X σ)
    (iτ : SurfIntegrable X τ) {C : ℝ} {N : Set X.S} (hN : N.Finite) (h : ∀ z ∉ N, ∀ v, |τ z v (X.j.J z v)| ≤ C * σ z v (X.j.J z v)) :
    |X.surfaceIntegral τ| ≤ C * X.surfaceIntegral σ := by
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ C * X.surfaceIntegral σ + s * X.surfaceIntegral τ := fun s hs => by
    rw [← surfaceIntegral_smul, ← surfaceIntegral_smul, ← surfaceIntegral_add (iσ.const_smul C) (iτ.const_smul s)]
    refine surfaceIntegral_nonneg (fun x a => ?_) hN fun z hz v => ?_
    · simp only [_root_.add_apply, _root_.smul_apply, hσ, hτ, smul_zero, add_zero]
    · change 0 ≤ C * σ z v (X.j.J z v) + s * τ z v (X.j.J z v)
      have h5 := neg_abs_le (s * τ z v (X.j.J z v))
      rw [abs_mul, hs, one_mul] at h5
      linarith [h z hz v]
  have h1 := key 1 abs_one
  have h2 := key (-1) (by rw [abs_neg, abs_one])
  rw [abs_le]
  constructor <;> linarith

/-! ## 3. The integral of `u*dλ` -/

section Periods

variable {X : NodedSurface} {k : ℕ} [T2Space Q] {P N : Set X.S} {u : X.S → Q}

/-- The integrals of `u*η` converge, for every smooth `2`-form `η`. -/
theorem IsEndMap.integrable_form {η : Form E Q 2} (hη : IsSmoothForm η) (h : IsEndMap H X k P N u) (hk : 3 ≤ k) : X.Integrable (pullOm η u) := by
  refine integrable_of_densBd fun x => ?_
  by_cases hx : x ∈ P
  · obtain ⟨ε, d, R, a, hε, hd, -, ha, h2⟩ := h.ends x hx
    exact NodedSurface.densBd_end hη hε hk hd ha (h.eventually_smooth x) h2
  · by_cases hn : x ∈ N
    · obtain ⟨h1, d, hd, h2⟩ := h.node x hx hn
      exact NodedSurface.densBd_class hη hk hd h1 (h.eventually_smooth x) h2
    · exact NodedSurface.densBd_smooth hη (h.smooth x hx hn)

theorem pullOm_form_cutMap {η : Form E Q 2} {C : Set X.S} {q₀ : Q} (hC : IsClopen C) : pullOm η (cutMap C q₀ u) = C.indicator (pullOm η u) := by
  funext y
  by_cases hy : y ∈ C
  · rw [indicator_of_mem hy, pullOm_congr (cutMap_eventuallyEq hC hy)]
  · rw [indicator_of_notMem hy, pullOm_congr (cutMap_eventuallyEq_const hC hy)]
    exact pullOm_eq_zero mfderiv_const

/-- **`∫_S u*dλ = ∑ ε_x T_x`**, the sum over the punctures, for every stable Hamiltonian structure `(λ, ω)`. -/
theorem IsEndMap.integral_dlam_eq [CompactSpace Q] (hk : 3 ≤ k) (h : IsEndMap H X k P N u) {ε T : X.S → ℝ}
    (hT : ∀ x ∈ P, ∃ (d : ℝ) (R : PeriodicOrbit E Q) (a : X.S → ℝ), IsEndSign (ε x) ∧ 0 < d ∧ IsReebOrbit H R ∧ (∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) ∧ X.HasEnd k d (ε x) R a u x ∧ R.T = T x) :
    X.surfaceIntegral (pullOm (dForm H.lam) u) = ∑ x ∈ h.finite_P.toFinset, ε x * T x := by
  classical
  rcases isEmpty_or_nonempty X.S with hX | ⟨⟨x₀⟩⟩
  · rw [NodedSurface.surfaceIntegral_of_isEmpty hX, Finset.sum_eq_zero fun x _ => hX.elim x]
  have : Nonempty X.S := ⟨x₀⟩
  have : Nonempty Q := ⟨u x₀⟩
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hE : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  obtain ⟨A, hA1, hA2⟩ := exists_global_prim H.smooth_lam hE
  set F : Finset X.S := h.finite_P.toFinset ∪ h.finite_N.toFinset with hF
  have hmem : ∀ x, x ∈ F ↔ x ∈ P ∨ x ∈ N := fun x => by simp [hF]
  have hsm : ∀ z ∉ F, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z := fun z hz => h.smooth z (fun a => hz ((hmem z).2 (Or.inl a))) fun a => hz ((hmem z).2 (Or.inr a))
  have e1 : ∀ z ∉ (F : Set X.S), pullOm (dForm H.lam) u z = X.conn.areaHPull A (fun y => e (u y)) z := fun z hz =>
    hA2 (X := X.conn) ((hsm z hz).mdifferentiableAt one_ne_zero)
  have hi : SurfIntegrable X.conn (pullOm (dForm H.lam) u) := h.integrable_form H.smooth_lam.dForm hk ‹_›
  have key := integral_eq_sum_of_ends (X := X.conn) A (f := fun y => e (u y)) F (fun x => if x ∈ P then -(ε x * T x / (2 * Real.pi)) else 0) (fun x hx => ?_)
    (fun z hz => ((he.of_le (by simp)) _).comp z (hsm z hz)) (hi.congr_finite F.finite_toSet e1)
  · have hsum : -(2 * Real.pi) * ∑ x ∈ F, (if x ∈ P then -(ε x * T x / (2 * Real.pi)) else 0) = ∑ x ∈ h.finite_P.toFinset, ε x * T x := by
      rw [← Finset.sum_filter, show F.filter (fun x => x ∈ P) = h.finite_P.toFinset from by ext x; simp only [Finset.mem_filter, hmem, Set.Finite.mem_toFinset]; tauto, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := Real.pi_pos
      field_simp
    exact (surfaceIntegral_congr_finite (X := X.conn) F.finite_toSet e1).trans (key.trans hsum)
  · by_cases hxP : x ∈ P
    · obtain ⟨d, R, a, b1, b2, b3, b4, b5, b6⟩ := hT x hxP
      simp only [if_pos hxP, ← b6]
      exact angEnd_of_hasEnd b1 hk b2 b3 b4 (h.eventually_smooth x) b5 he hA1
    · obtain ⟨b1, d, b2, b3⟩ := h.node x hxP (((hmem x).1 hx).resolve_left hxP)
      simp only [if_neg hxP]
      exact angEnd_of_class he hk b2 b1 (h.eventually_smooth x) b3 A

end Periods

/-! ## 4. Buildings -/

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **`∫_W u*dλ` is the sum of the periods at the positive punctures minus the sum at the negative punctures**, for `W` open and closed and for every stable Hamiltonian structure. -/
theorem IsBuilding.integral_dlam_eq [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {W : Set X.S} (hW : IsClopen W) :
    X.surfaceIntegral (W.indicator (pullOm (dForm H.lam) B.u)) = totalPeriod (labels (B.posAll ∩ W) B.orbit) - totalPeriod (labels (B.negAll ∩ W) B.orbit) := by
  classical
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have h1 := (hB.isEndMap hk hδ).cutMap (q₀ := B.u x₀) hW
  have hf1 : (B.posAll ∩ W).Finite := hB.finite_punct.subset fun x hx => Or.inl hx.1
  have hf2 : (B.negAll ∩ W).Finite := hB.finite_punct.subset fun x hx => Or.inr hx.1
  have h2 := h1.integral_dlam_eq hk (ε := fun x => if x ∈ B.posAll then 1 else -1) (T := fun x => period (B.orbit x)) fun x hx => ?_
  · rw [pullOm_form_cutMap hW] at h2
    refine h2.trans ?_
    have hd : Disjoint hf1.toFinset hf2.toFinset := Finite.disjoint_toFinset.2 (hB.disjoint_punct.mono inter_subset_left inter_subset_left)
    have e : h1.finite_P.toFinset = hf1.toFinset.disjUnion hf2.toFinset hd := by
      ext x; simp only [Finite.mem_toFinset, Finset.mem_disjUnion, punct, mem_inter_iff, mem_union]; tauto
    rw [e, Finset.sum_disjUnion, totalPeriod_labels hf1, totalPeriod_labels hf2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_pos ((Finite.mem_toFinset _).1 hx).1, one_mul]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg fun h => disjoint_left.1 hB.disjoint_punct h ((Finite.mem_toFinset _).1 hx).1, neg_one_mul]
  · have ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y := (hB.eventually_punct x).mono fun y hy => (hB.continuousAt hy.1).1
    obtain ⟨R, hR⟩ := hB.exists_orbit hx.1
    have hc : ∀ᶠ y in 𝓝[≠] x, cutMap W (B.u x₀) B.u y = B.u y := nhdsWithin_le_nhds (cutMap_eventuallyEq hW hx.2)
    by_cases hp : x ∈ B.posAll
    · refine ⟨_, R.1, B.a, ?_, hδ (some R), R.2, ha, ?_, by rw [hR]; rfl⟩
      · rw [if_pos hp]; exact Or.inl rfl
      · rw [if_pos hp]; exact (hB.end_pos x hp R hR).congr (hδ _).le (Eventually.of_forall fun _ => rfl) hc
    · refine ⟨_, R.1, B.a, ?_, hδ (some R), R.2, ha, ?_, by rw [hR]; rfl⟩
      · rw [if_neg hp]; exact Or.inr rfl
      · rw [if_neg hp]; exact (hB.end_neg x (hx.1.resolve_left hp) R hR).congr (hδ _).le (Eventually.of_forall fun _ => rfl) hc

/-- The periodic orbits at all interfaces, read from below and from above. -/
theorem IsBuilding.labels_iface (hB : B.IsBuilding k δ) : labels {z' | ∃ z, B.IsIface z z'} B.orbit = labels {z | ∃ z', B.IsIface z z'} B.orbit := by
  classical
  have h1 : ∀ z ∈ {z | ∃ z', B.IsIface z z'}, ∃ z', B.IsIface z z' := fun z hz => hz
  choose! g hg using h1
  have huniq : ∀ {z z' w w' : X.S}, B.IsIface z z' → B.IsIface w w' → z' = w' → z = w := fun {z z' w w'} h h' e => by
    subst e
    have h2 := X.disjoint _ h.1 _ h'.1 z' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    have h3 := h.2
    have h4 := h'.2
    rcases Sym2.eq_iff.1 h2 with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact e1
    · rw [e1] at h3; omega
  have huniq' : ∀ {z z' w' : X.S}, B.IsIface z z' → B.IsIface z w' → z' = w' := fun {z z' w'} h h' => by
    have h2 := X.disjoint _ h.1 _ h'.1 z (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    exact Sym2.congr_right.1 h2
  have himg : g '' {z | ∃ z', B.IsIface z z'} = {z' | ∃ z, B.IsIface z z'} := by
    ext z'
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hg z hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, ⟨z', hz⟩, huniq' (hg z ⟨z', hz⟩) hz⟩
  rw [← himg]
  exact labels_image (fun z hz w hw e => huniq (hg z hz) (hg w hw) e) fun z hz => (hB.orbit_iface _ _ (hg z hz)).symm

/-- **The contributions of the interfaces cancel.** -/
theorem IsBuilding.totalPeriod_posAll_sub (hB : B.IsBuilding k δ) :
    totalPeriod (labels B.posAll B.orbit) - totalPeriod (labels B.negAll B.orbit) = totalPeriod (labels B.pos B.orbit) - totalPeriod (labels B.neg B.orbit) := by
  have h1 : Disjoint B.pos {z | ∃ z', B.IsIface z z'} := disjoint_left.2 fun z hz ⟨z', h⟩ => by
    have h2 := hB.floor_pos z hz
    have h3 := hB.floor_le z'
    have h4 := h.2
    omega
  have h2 : Disjoint B.neg {z' | ∃ z, B.IsIface z z'} := disjoint_left.2 fun z' hz ⟨z, h⟩ => by
    have h2 := hB.floor_neg z' hz
    have h4 := h.2
    omega
  have f1 : {z | ∃ z', B.IsIface z z'}.Finite := hB.finite_punct.subset fun x hx => Or.inl (Or.inr hx)
  have f2 : {z' | ∃ z, B.IsIface z z'}.Finite := hB.finite_punct.subset fun x hx => Or.inr (Or.inr hx)
  rw [posAll, negAll, labels_union hB.finite_pos f1 h1, labels_union hB.finite_neg f2 h2, totalPeriod_add, totalPeriod_add, hB.labels_iface]
  ring

/-- **The bound for an open and closed part of a building**: if `(a, u)` is `J̃`-holomorphic on `W`, then the sum of the periods at the positive punctures in `W` minus the sum at the negative punctures in `W` is at most
`C ∫_W u*ω`, in absolute value. -/
theorem IsBuilding.abs_totalPeriod_sub_le [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {C : ℝ}
    (hC : ∀ (q : Q) (v : E) (r : ℝ), |dForm H.lam q ![v, r • H.reeb q + J.J q v]| ≤ C * H.om q ![v, r • H.reeb q + J.J q v]) (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {W : Set X.S} (hW : IsClopen W)
    (hol : ∀ x ∈ W, x ∉ B.punct → x ∉ X.nodalPts → ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)) :
    |totalPeriod (labels (B.posAll ∩ W) B.orbit) - totalPeriod (labels (B.negAll ∩ W) B.orbit)| ≤ C * B.partArea W := by
  classical
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty X.S := ⟨x₀⟩
  rw [← hB.integral_dlam_eq hk hδ hW, partArea]
  have i1 : SurfIntegrable X.conn (W.indicator (pullOm H.om B.u)) := ((hB.isEndMap hk hδ).integrable_form H.smooth_om hk hne).indicator hW
  have i2 : SurfIntegrable X.conn (W.indicator (pullOm (dForm H.lam) B.u)) := ((hB.isEndMap hk hδ).integrable_form H.smooth_lam.dForm hk hne).indicator hW
  have halt : ∀ (η : Form E Q 2) (x : X.S) (a : E2), W.indicator (pullOm η B.u) x a a = 0 := fun η x a => by
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]; exact pullOm_self _
    · rw [indicator_of_notMem hx]; rfl
  refine abs_surfaceIntegral_le_of_lines (X := X.conn) (halt _) (halt _) i1 i2 (N := B.punct ∪ X.nodalPts) (hB.finite_punct.union X.finite_nodalPts) fun (z : X.S) hz (v : E2) => ?_
  by_cases hzW : z ∈ W
  · have h1 := hol z hzW (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h)) v
    rw [J.Jtilde_apply] at h1
    have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) (X.j.J z v) = X.d B.a z v • H.reeb (B.u z) + J.J (B.u z) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v) := congrArg Prod.snd h1
    have h3 : ∀ η : Form E Q 2, W.indicator (pullOm η B.u) z v (X.j.J z v) =
        η (B.u z) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v, X.d B.a z v • H.reeb (B.u z) + J.J (B.u z) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v)] := fun η => by
      rw [indicator_of_mem hzW, ← h2]
      exact (pullOm_apply _ _).trans (twoL_apply _ _ _)
    have h4 := hC (B.u z) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v) (X.d B.a z v)
    rw [← h3, ← h3] at h4
    exact h4
  · have h0 : ∀ η : Form E Q 2, W.indicator (pullOm η B.u) z v (X.j.J z v) = 0 := fun η => by rw [indicator_of_notMem hzW]; rfl
    exact (abs_eq_zero.2 (h0 _)).le.trans (by rw [show W.indicator (pullOm H.om B.u) z v (X.conn.j.J z v) = 0 from h0 _, mul_zero])

end BuildingData

/-- **The periods are bounded by the area**: on a closed manifold with a stable Hamiltonian structure `(λ, ω)` and a compatible `J` there is a constant `C ≥ 0` such that `|T(P) - T(N)| ≤ C · A` for all
`J̃`-holomorphic stable buildings with positive ends `P`, negative ends `N` and area `A = ∫ u*ω`; here `T` is the sum of the periods. The constant is the same for all sequences of weights. -/
theorem exists_period_bound [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ), α.IsHolomorphic → |totalPeriod α.inv.2.2 - totalPeriod α.inv.2.1| ≤ C * α.inv.1.1 := by
  obtain ⟨C, h0, hC⟩ := J.exists_dlam_le
  refine ⟨C, h0, fun δ α hα => ?_⟩
  have h1 := α.isBuilding.abs_totalPeriod_sub_le hC le_rfl (δ.δ 0).pos isClopen_univ fun x _ h2 h3 v => hα x h2 h3 v
  rw [inter_univ, inter_univ, α.isBuilding.totalPeriod_posAll_sub] at h1
  exact h1

/-- **For `ω = dλ` the area is the difference of the periods**, `T(P) - T(N) = A`, for all stable buildings, holomorphic or not. -/
theorem Building.totalPeriod_sub_eq_area [T2Space Q] [CompactSpace Q] {k : ℕ} {δ : OrbitsStar H → ℝ} (hom : H.om = dForm H.lam) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (α : Building H k δ) :
    totalPeriod α.inv.2.2 - totalPeriod α.inv.2.1 = α.inv.1.1 := by
  have h1 := α.isBuilding.partArea_eq_periods hom hk hδ isClopen_univ
  rw [inter_univ, inter_univ, α.isBuilding.totalPeriod_posAll_sub] at h1
  exact h1.symm

end SFT
