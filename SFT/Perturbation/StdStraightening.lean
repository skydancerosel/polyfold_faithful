import SFT.Orbit.StraightenDepth
import SFT.Orbit.OrbitManifold
import SFT.Building.Building

/-!
# The straightening of a half-cylinder in `ℝ × Q`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3; *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 13; blueprint for the consistent perturbations, 4.2 and B1.

A map `w(s, t) = (a, u) ∈ ℝ × Q` on a half-cylinder near an orbit cylinder over `P = ([γ], T, k)`, at a positive (`ε = 1`) or a negative (`ε = -1`) puncture, is replaced for `s ≥ L + 3` by the orbit
cylinder `Q_L(s, t) = (ε T s + c, γ(ε k t + m))`, whose constants are averages of `w` over the circle `s = L`.  Between `L + 1` and `L + 3` the two maps are joined in a space `ℝ × ℝᴺ ⊇ ℝ × Q`, and the result is
moved to `ℝ × Q` by a smooth retraction of a tube.

* `StdChoice E Q`: an embedding of `Q`, a retraction of a tube, a cut-off function; `StdLoop`: a loop in the class `[γ]` with an averaging coordinate.  They are chosen once for all.
* `strDom`: the condition on `w` that the loop `w(L, ·)` lies in the tube of the orbit and has the degree `ε k`.
* **`stdRho o ε L w`**: the straightening.  If the condition does not hold, or `o` is no orbit, the value is `w(min(s, L + 1), t)`; this value has no meaning, and is chosen such that the first four of the following properties hold for all `w`.
* **`stdRho_of_le`**: `ρ_L(w) = w` for `s ≤ L + 1`.
* **`stdRho_congr`**: `ρ_L(w)` depends on `w` for `s ≤ L + 3` only.
* **`stdRho_stdRho`**: `ρ_L ∘ ρ_{L'} = ρ_L` for `L' ≥ L + 2`.
* **`stdRho_shift`**, **`stdRho_rotate`**: `ρ_L` commutes with the shifts `a ↦ a + c` and with the rotations `t ↦ t - τ`.
* **`stdRho_of_ge`**: `ρ_L(w)` is an orbit cylinder for `s ≥ L + 3`, if the condition holds.
* **`stdRho_cylinder`**: `ρ_L` is the identity on orbit cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open Polyfold GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

/-! ## 1. Choices -/

section Choices

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : Type) [TopologicalSpace Q] [ChartedSpace E Q]

/-- An embedding of `Q`, a smooth retraction of a tube, and a cut-off function. -/
structure StdChoice where
  N : ℕ
  emb : Q → RN N
  isEmb : IsProperEmbedding E emb
  tube : Set (RN N)
  isOpen_tube : IsOpen tube
  mem_tube : ∀ q, emb q ∈ tube
  ret : RN N → Q
  ret_emb : ∀ q, ret (emb q) = q
  contMDiffOn_ret : ContMDiffOn 𝓘(ℝ, RN N) 𝓘(ℝ, E) ∞ ret tube
  β : ℝ → ℝ
  isCutoff : IsCutoff β

variable {E Q}

/-- A loop of the class of `P` with an averaging coordinate near its image. -/
structure StdLoop (C : StdChoice E Q) (P : PeriodicOrbit E Q) where
  γ : EmbeddedLoop E Q
  mem : γ ∈ P.reps
  avg : AveragingCoordinate fun t => C.emb (γ.1 t)

theorem StdChoice.nonempty [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [HasProperEmbedding E Q] [Nonempty Q] : Nonempty (StdChoice E Q) := by
  obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨O, π, h1, h2, h3, h4⟩ := exists_open_retraction hφ
  exact ⟨⟨N, φ, hφ, O, h1, h2, π, h3, h4, stdCutoff, isCutoff_stdCutoff⟩⟩

theorem StdLoop.nonempty (C : StdChoice E Q) (P : PeriodicOrbit E Q) : Nonempty (StdLoop C P) := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  obtain ⟨A⟩ := exists_averagingCoordinate (IsCircleEmbedding.comp_isProperEmbedding (γ := γ.1) (isCircleEmbedding_iff_isLoopEmbedding.2 ⟨γ.2.smooth, γ.2.inj, γ.2.immersion⟩) C.isEmb)
  exact ⟨⟨γ, hγ, A⟩⟩

end Choices

/-! ## 2. The averages over the circle `s = L` -/

section Slice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {C : StdChoice E Q} {P : PeriodicOrbit E Q}

/-- The loop `t ↦ u(L, t)` in `ℝᴺ`. -/
def sliceFn (C : StdChoice E Q) (L : ℝ) (w : ℝ × ℝ → ℝ × Q) (x : AddCircle (1 : ℝ)) : RN C.N := C.emb (w (L, (surjective_coeCircle x).choose)).2

/-- **The condition on `w`**: over the circle `s = L`, `a` is a continuous function of period `1`, and `u` is a loop in the tube of the orbit of degree `ε k`. -/
structure StrDom (G : StdLoop C P) (ε : ℤ) (L : ℝ) (w : ℝ × ℝ → ℝ × Q) : Prop where
  cont : Continuous fun t : ℝ => (w (L, t)).1
  per : ∀ t : ℝ, (w (L, t + 1)).1 = (w (L, t)).1
  loop : ∃ g ∈ degreeLoops G.avg.toFun G.avg.domain (ε * P.k), ∀ t : ℝ, g (t : AddCircle (1 : ℝ)) = C.emb (w (L, t)).2

/-- The mean of `a(L, ·)`. -/
def sliceMean (L : ℝ) (w : ℝ × ℝ → ℝ × Q) : ℝ := ∫ t in (0 : ℝ)..1, (w (L, t)).1

/-- The averaged phase of `u(L, ·)`. -/
def slicePhase (G : StdLoop C P) (ε : ℤ) (L : ℝ) (w : ℝ × ℝ → ℝ × Q) : AddCircle (1 : ℝ) := circleMean (ε * P.k) fun x => G.avg.toFun (sliceFn C L w x)

/-- The orbit cylinder `(ε T s + c, γ(ε k t + m))`. -/
def strCyl (G : StdLoop C P) (ε : ℤ) (c : ℝ) (m : AddCircle (1 : ℝ)) (p : ℝ × ℝ) : ℝ × Q := (ε * P.T * p.1 + c, G.γ.1 ((ε * P.k : ℤ) • (p.2 : AddCircle (1 : ℝ)) + m))

variable {G : StdLoop C P} {ε : ℤ} {L : ℝ} {w w' : ℝ × ℝ → ℝ × Q}

theorem slicePhase_eq {g : C(AddCircle (1 : ℝ), RN C.N)} (hg : ∀ t : ℝ, g (t : AddCircle (1 : ℝ)) = C.emb (w (L, t)).2) : slicePhase G ε L w = loopAverage G.avg.toFun (ε * P.k) g := by
  have h : sliceFn C L w = g := funext fun x => by rw [sliceFn, ← hg, (surjective_coeCircle x).choose_spec]
  rw [slicePhase, h]; rfl

theorem slice_congr (h : ∀ t : ℝ, w (L, t) = w' (L, t)) : sliceMean L w = sliceMean L w' ∧ slicePhase G ε L w = slicePhase G ε L w' ∧ (StrDom G ε L w → StrDom G ε L w') := by
  refine ⟨by simp only [sliceMean, h], by unfold slicePhase sliceFn; simp only [h], fun ⟨h1, h2, h3⟩ => ?_⟩
  simp only [h] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem StrDom.shift (h : StrDom G ε L w) (c : ℝ) : StrDom G ε L fun p => ((w p).1 + c, (w p).2) := ⟨h.cont.add continuous_const, fun t => congrArg (· + c) (h.per t), h.loop⟩

theorem StrDom.rotate (h : StrDom G ε L w) (τ : ℝ) : StrDom G ε L fun p => w (p.1, p.2 - τ) := by
  obtain ⟨g, h1, h2⟩ := h.loop
  refine ⟨h.cont.comp (continuous_id.sub continuous_const), fun t => ?_, rotateLoop τ g, rotateLoop_mem h1 _, fun t => ?_⟩
  · change (w (L, t + 1 - τ)).1 = _
    rw [add_sub_right_comm, h.per]
  · rw [rotateLoop_apply, ← AddCircle.coe_sub, h2]

theorem strDom_shift_iff (c : ℝ) : (StrDom G ε L fun p => ((w p).1 + c, (w p).2)) ↔ StrDom G ε L w :=
  ⟨fun h => by simpa only [add_neg_cancel_right] using h.shift (-c), fun h => h.shift c⟩

theorem strDom_rotate_iff (τ : ℝ) : (StrDom G ε L fun p => w (p.1, p.2 - τ)) ↔ StrDom G ε L w :=
  ⟨fun h => by simpa only [sub_neg_eq_add, add_sub_cancel_right] using h.rotate (-τ), fun h => h.rotate τ⟩

theorem sliceMean_shift (h : StrDom G ε L w) (c : ℝ) : sliceMean L (fun p => ((w p).1 + c, (w p).2)) = sliceMean L w + c := by
  rw [sliceMean, intervalIntegral.integral_add (h.cont.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]; rfl

theorem sliceMean_rotate (h : StrDom G ε L w) (τ : ℝ) : sliceMean L (fun p => w (p.1, p.2 - τ)) = sliceMean L w := by
  have h1 : Periodic (fun t : ℝ => (w (L, t)).1) 1 := h.per
  have h2 := h1.intervalIntegral_add_eq (0 - τ) 0
  rw [zero_add] at h2
  rw [sliceMean, sliceMean, ← h2, intervalIntegral.integral_comp_sub_right (fun t : ℝ => (w (L, t)).1)]
  congr 1; ring

theorem slicePhase_rotate (h : StrDom G ε L w) (τ : ℝ) : slicePhase G ε L (fun p => w (p.1, p.2 - τ)) = slicePhase G ε L w - (ε * P.k : ℤ) • (τ : AddCircle (1 : ℝ)) := by
  obtain ⟨g, h1, h2⟩ := h.loop
  rw [slicePhase_eq h2, slicePhase_eq (g := rotateLoop τ g) fun t => by rw [rotateLoop_apply, ← AddCircle.coe_sub, h2], loopAverage_rotate h1]

theorem strDom_strCyl (G : StdLoop C P) (ε : ℤ) (L c : ℝ) (m : AddCircle (1 : ℝ)) : StrDom G ε L (strCyl G ε c m) ∧ sliceMean L (strCyl G ε c m) = ε * P.T * L + c ∧ slicePhase G ε L (strCyl G ε c m) = m := by
  have hc : Continuous fun x : AddCircle (1 : ℝ) => C.emb (G.γ.1 ((ε * P.k : ℤ) • x + m)) := C.isEmb.contMDiff.continuous.comp (G.γ.2.continuous.comp ((continuous_zsmul _).add continuous_const))
  have h1 : ∀ t : ℝ, (⟨_, hc⟩ : C(AddCircle (1 : ℝ), RN C.N)) (t : AddCircle (1 : ℝ)) = C.emb (strCyl G ε c m (L, t)).2 := fun _ => rfl
  have h2 : (fun x : AddCircle (1 : ℝ) => G.avg.toFun (C.emb (G.γ.1 ((ε * P.k : ℤ) • x + m)))) = fun x => (ε * P.k : ℤ) • x + m := funext fun x => G.avg.apply_loop _
  refine ⟨⟨(continuous_const : Continuous fun _ : ℝ => (ε * P.T * L + c : ℝ)), fun _ => rfl, _, ⟨fun x => G.avg.mem_domain _, ?_⟩, h1⟩, ?_, ?_⟩
  · change HasDegree (fun x : AddCircle (1 : ℝ) => G.avg.toFun (C.emb (G.γ.1 ((ε * P.k : ℤ) • x + m)))) _
    rw [h2]; exact hasDegree_zsmul_add _ _
  · simp [sliceMean, strCyl]
  · rw [slicePhase_eq h1]
    change circleMean _ (fun x : AddCircle (1 : ℝ) => G.avg.toFun (C.emb (G.γ.1 ((ε * P.k : ℤ) • x + m)))) = m
    rw [h2]; exact circleMean_zsmul_add _ _

/-! ## 3. The straightening for one orbit -/

/-- The orbit cylinder `Q_L` of `w`. -/
def endCyl (G : StdLoop C P) (ε : ℤ) (L : ℝ) (w : ℝ × ℝ → ℝ × Q) : ℝ × ℝ → ℝ × Q := strCyl G ε (sliceMean L w - ε * P.T * L) (slicePhase G ε L w)

/-- The map which is `w` for `s ≤ L + 1` and `Q_L` for `s ≥ L + 3`. -/
def joinCyl (G : StdLoop C P) (ε : ℤ) (L : ℝ) (w : ℝ × ℝ → ℝ × Q) (p : ℝ × ℝ) : ℝ × Q :=
  ((endCyl G ε L w p).1 + C.β (p.1 - L - 2) * ((w p).1 - (endCyl G ε L w p).1), C.ret (C.emb (endCyl G ε L w p).2 + C.β (p.1 - L - 2) • (C.emb (w p).2 - C.emb (endCyl G ε L w p).2)))

open Classical in
/-- The straightening for one orbit. -/
def orbRho (G : StdLoop C P) (ε : ℤ) (L : ℝ) (w : ℝ × ℝ → ℝ × Q) (p : ℝ × ℝ) : ℝ × Q := if StrDom G ε L w then joinCyl G ε L w p else w (min p.1 (L + 1), p.2)

theorem orbRho_of_dom (h : StrDom G ε L w) : orbRho G ε L w = joinCyl G ε L w := funext fun _ => if_pos h

theorem orbRho_of_le {p : ℝ × ℝ} (hp : p.1 ≤ L + 1) : orbRho G ε L w p = w p := by
  rw [orbRho]
  split_ifs
  · rw [joinCyl, C.isCutoff.one_of_le _ (by linarith), one_mul, one_smul, add_sub_cancel, add_sub_cancel, C.ret_emb]
  · rw [min_eq_left hp]

theorem orbRho_of_ge (h : StrDom G ε L w) {p : ℝ × ℝ} (hp : L + 3 ≤ p.1) : orbRho G ε L w p = endCyl G ε L w p := by
  rw [orbRho_of_dom h, joinCyl, C.isCutoff.zero_of_ge (by linarith), zero_mul, zero_smul, add_zero, add_zero, C.ret_emb]

theorem orbRho_congr (h : ∀ p : ℝ × ℝ, p.1 ≤ L + 3 → w p = w' p) : orbRho G ε L w = orbRho G ε L w' := by
  have h0 : ∀ t : ℝ, w (L, t) = w' (L, t) := fun t => h _ (by change L ≤ L + 3; linarith)
  obtain ⟨h1, h2, h3⟩ := slice_congr (G := G) (ε := ε) h0
  have h4 := (slice_congr (G := G) (ε := ε) fun t => (h0 t).symm).2.2
  funext p
  by_cases hd : StrDom G ε L w
  · rw [orbRho_of_dom hd, orbRho_of_dom (h3 hd), joinCyl, joinCyl, endCyl, endCyl, h1, h2]
    rcases le_total p.1 (L + 3) with hp | hp
    · rw [h p hp]
    · simp only [C.isCutoff.zero_of_ge (show 1 ≤ p.1 - L - 2 by linarith), zero_mul, zero_smul]
  · rw [orbRho, orbRho, if_neg hd, if_neg fun h => hd (h4 h)]
    exact h _ ((min_le_right _ _).trans (by linarith))

theorem orbRho_shift (c : ℝ) (p : ℝ × ℝ) : orbRho G ε L (fun p => ((w p).1 + c, (w p).2)) p = ((orbRho G ε L w p).1 + c, (orbRho G ε L w p).2) := by
  by_cases hd : StrDom G ε L w
  · have h1 : endCyl G ε L (fun p => ((w p).1 + c, (w p).2)) p = ((endCyl G ε L w p).1 + c, (endCyl G ε L w p).2) := by
      refine Prod.ext ?_ rfl
      change ε * P.T * p.1 + (sliceMean L (fun p => ((w p).1 + c, (w p).2)) - ε * P.T * L) = ε * P.T * p.1 + (sliceMean L w - ε * P.T * L) + c
      rw [sliceMean_shift hd]; ring
    rw [orbRho_of_dom (hd.shift c), orbRho_of_dom hd, joinCyl, h1, joinCyl]
    refine Prod.ext ?_ rfl
    change _ + c + _ * (_ + c - (_ + c)) = _ + _ * _ + c
    ring
  · rw [orbRho, orbRho, if_neg hd, if_neg fun h => hd ((strDom_shift_iff c).1 h)]

theorem orbRho_rotate (τ : ℝ) (p : ℝ × ℝ) : orbRho G ε L (fun p => w (p.1, p.2 - τ)) p = orbRho G ε L w (p.1, p.2 - τ) := by
  by_cases hd : StrDom G ε L w
  · have h1 : endCyl G ε L (fun p => w (p.1, p.2 - τ)) p = endCyl G ε L w (p.1, p.2 - τ) := by
      rw [endCyl, sliceMean_rotate hd, slicePhase_rotate hd, endCyl, strCyl, strCyl]
      congr 3
      rw [AddCircle.coe_sub, smul_sub]; abel_nf
    rw [orbRho_of_dom (hd.rotate τ), orbRho_of_dom hd, joinCyl, h1, joinCyl]
  · rw [orbRho, orbRho, if_neg hd, if_neg fun h => hd ((strDom_rotate_iff τ).1 h)]

theorem orbRho_cylinder (c : ℝ) (m : AddCircle (1 : ℝ)) : orbRho G ε L (strCyl G ε c m) = strCyl G ε c m := by
  obtain ⟨h1, h2, h3⟩ := strDom_strCyl G ε L c m
  have h4 : endCyl G ε L (strCyl G ε c m) = strCyl G ε c m := by rw [endCyl, h2, h3, add_sub_cancel_left]
  funext p
  rw [orbRho_of_dom h1, joinCyl, h4, sub_self, sub_self, mul_zero, smul_zero, add_zero, add_zero, C.ret_emb]

end Slice

/-! ## 4. The straightening -/

section Std

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  [HasProperEmbedding E Q]

variable (E Q) in
/-- The choice of the embedding, the tube and the cut-off function. -/
def stdChoice [Nonempty Q] : StdChoice E Q := (StdChoice.nonempty (E := E) (Q := Q)).some

/-- The choice of a loop and of an averaging coordinate for every orbit. -/
def stdLoop [Nonempty Q] (P : PeriodicOrbit E Q) : StdLoop (stdChoice E Q) P := (StdLoop.nonempty _ P).some

variable {H : StableHamiltonian E Q n}

/-- `Q` is not empty if there is a map into it. -/
theorem nonempty_of_map (w : ℝ × ℝ → ℝ × Q) : Nonempty Q := ⟨(w (0, 0)).2⟩

/-- **The straightening `ρ_L`** at a puncture with the orbit `o` and the sign `ε`. -/
def stdRho (o : OrbitsStar H) (ε : ℤ) (L : ℝ) (w : ℝ × ℝ → ℝ × Q) (p : ℝ × ℝ) : ℝ × Q :=
  haveI := nonempty_of_map w
  match o with
  | none => w (min p.1 (L + 1), p.2)
  | some P => orbRho (stdLoop P.1) ε L w p

variable (o : OrbitsStar H) (ε : ℤ) (L : ℝ) (w w' : ℝ × ℝ → ℝ × Q)

theorem stdRho_some [Nonempty Q] (P : orbits H) : stdRho (some P : OrbitsStar H) ε L w = orbRho (stdLoop P.1) ε L w := rfl

/-- **`ρ_L(w) = w` for `s ≤ L + 1`.** -/
theorem stdRho_of_le {p : ℝ × ℝ} (hp : p.1 ≤ L + 1) : stdRho o ε L w p = w p := by
  have := nonempty_of_map w
  rcases o with _ | P
  · change w (min p.1 (L + 1), p.2) = _
    rw [min_eq_left hp]
  · exact orbRho_of_le hp

variable {w w'} in
/-- **`ρ_L(w)` depends on `w` for `s ≤ L + 3` only.** -/
theorem stdRho_congr (h : ∀ p : ℝ × ℝ, p.1 ≤ L + 3 → w p = w' p) : stdRho o ε L w = stdRho o ε L w' := by
  have := nonempty_of_map w
  rcases o with _ | P
  · exact funext fun p => h _ ((min_le_right _ _).trans (by linarith))
  · exact orbRho_congr h

/-- **Nested straightenings**: `ρ_L ∘ ρ_{L'} = ρ_L` for `L' ≥ L + 2`. -/
theorem stdRho_stdRho {L' : ℝ} (hL : L + 2 ≤ L') : stdRho o ε L (stdRho o ε L' w) = stdRho o ε L w :=
  stdRho_congr o ε L fun _ hp => stdRho_of_le o ε L' w (by linarith)

/-- **`ρ_L` commutes with the shifts.** -/
theorem stdRho_shift (c : ℝ) (p : ℝ × ℝ) : stdRho o ε L (fun p => ((w p).1 + c, (w p).2)) p = ((stdRho o ε L w p).1 + c, (stdRho o ε L w p).2) := by
  have := nonempty_of_map w
  rcases o with _ | P
  · rfl
  · exact orbRho_shift c p

/-- **`ρ_L` commutes with the rotations.** -/
theorem stdRho_rotate (τ : ℝ) (p : ℝ × ℝ) : stdRho o ε L (fun p => w (p.1, p.2 - τ)) p = stdRho o ε L w (p.1, p.2 - τ) := by
  have := nonempty_of_map w
  rcases o with _ | P
  · rfl
  · exact orbRho_rotate τ p

/-- **`ρ_L(w)` is an orbit cylinder for `s ≥ L + 3`**, if `w(L, ·)` is near the orbit. -/
theorem stdRho_of_ge [Nonempty Q] (P : orbits H) (h : StrDom (stdLoop P.1) ε L w) {p : ℝ × ℝ} (hp : L + 3 ≤ p.1) :
    stdRho (some P : OrbitsStar H) ε L w p = strCyl (stdLoop P.1) ε (sliceMean L w - ε * P.1.T * L) (slicePhase (stdLoop P.1) ε L w) p := orbRho_of_ge h hp

/-- **`ρ_L` is the identity on the orbit cylinders.** -/
theorem stdRho_cylinder [Nonempty Q] (P : orbits H) (c : ℝ) (m : AddCircle (1 : ℝ)) : stdRho (some P : OrbitsStar H) ε L (strCyl (stdLoop P.1) ε c m) = strCyl (stdLoop P.1) ε c m := orbRho_cylinder c m

end Std

end SFT
