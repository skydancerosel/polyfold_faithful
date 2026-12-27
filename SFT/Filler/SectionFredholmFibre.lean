import SFT.Filler.SectionFredholm
import SFT.Filler.SectionFibreNeck
import SFT.Building.CRNodes

/-!
# The filled section takes values in the fibre only on the model

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7 (2).

At a pair with `a ≠ 0` the filled section is read as `x = 𝑓̂_a(…) + G_v h`, and the fibre consists of the forms whose reading is fixed by `𝑓̂_a ⊕̂_a`. Since `𝑓̂_a ⊕̂_a G_v = 0`, the filler `G_v h` is zero if `x` is in the fibre; by the
isomorphism of the frozen operator on the infinite cylinder then `π_v h = h`.

* `fillOp_eq_zero_of_fixed`: `𝑓̂_a ⊕̂_a x = x` implies `G_v h = 0`.
* **`gluCut_eq_self_of_hatEq`**: if the two sides of `η` on a neck satisfy `HatEq`, then the reading of `η` is fixed by `𝑓̂_a ⊕̂_a`.
* `crE_iface_iff`: `π_v h = h` in the terms of a chart along the orbit; `isoAt_iface`, `isoAt_nodeVar`: the isomorphism at the orbits and at the nodes; `nodeW_kcen`: the value at the node.
* **`IsFilledSection.exists_mem_kcore`**: near the centre, if `f(p)` satisfies `HatEq` at all necks with `a ≠ 0`, then `p` is in the model.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-! ## 1. One neck -/

section Two

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {N : NeckData P (Option ι) κ} {Dx Dy : SFT.Orbit.CRData P ι}
  {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} {hβ : IsCutoff β} {m : ℕ} {v : P}

/-- **The filler is zero** if the value of the filled operator is fixed by `𝑓̂_a ⊕̂_a`. -/
theorem fillOp_eq_zero_of_fixed (hv : v ∈ N.D ∩ N.C) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
    (hx : SFT.gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a v) m (fillLvlH N Dx Dy hℓ δ h0 hmono hβ m v h) = fillLvlH N Dx Dy hℓ δ h0 hmono hβ m v h) : N.fillOp hℓ δ h0.le hmono hβ v m h = 0 := by
  have ha := N.small v hv.1
  have h1 := N.rhoOp_fillOp hℓ (h0 := h0.le) (hmono := hmono) hβ hv m h
  have h2 : SFT.gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a v) m (N.fillOp hℓ δ h0.le hmono hβ v m h) = 0 := by rw [← gluCut_rhoOp hβ ha, h1, map_zero]
  have h3 : SFT.gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a v) m (crPartH N Dx Dy hℓ δ h0 hmono hβ m v h) = crPartH N Dx Dy hℓ δ h0 hmono hβ m v h := by
    rw [crPartH, ← gluCut_rhoOp hβ ha, rhoOp_gluCut hβ ha, gluCut_rhoOp hβ ha]
  rw [fillLvlH, map_add, h2, h3, add_zero] at hx
  exact (add_eq_left.1 hx.symm)

/-- The functions of `𝑓̂_a ⊕̂_a x`, in one formula for both sides. -/
lemma gluCut_values' (hβ : IsCutoff β) {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {h0 : 0 ≤ δ 0} (hk : 2 ≤ ℓ + m) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f)
    (hg : IsRep hk (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x) g) {s : ℝ} (t : ℝ) (hs : 0 < s) (hs' : s < glLength a) (b : Bool) :
    g b (s, t) = β (s - glLength a / 2 - 2) • (β (s - glLength a / 2) • f b (s, t) + (1 - β (s - glLength a / 2)) • f (!b) (glLength a - s, glTwist a - t)) := by
  obtain ⟨h1, h2⟩ := gluCut_values hβ ha ha' hk hf hg t hs hs'
  cases b
  · have e := hβ.symm (s - glLength a / 2)
    rw [neg_sub] at e
    rw [h2, show 1 - β (glLength a / 2 - s) = β (s - glLength a / 2) by linarith, show β (glLength a / 2 - s) = 1 - β (s - glLength a / 2) by linarith, add_comm]; rfl
  · exact h1

end Two

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 2. The fibre in terms of the readings -/

/-- `HatEq` for the two half-cylinders of a pair, in one formula. -/
lemma pairSide_hat {j : Pr X.B} {i : (NodedSurface.sigma X.Y).nodes} {σ : Bool} (h1 : ∀ b, (X.𝓕.𝔅.necks X.hB).pt (i, xor σ b) = pairPt (j, b)) (h2 : pairOf X i = j) {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {a : ℂ}
    (hH : HatEq X.β a (side C i true η) (side C i false η)) (b : Bool) {s : ℝ} (t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ glLength a) :
    pairSide C j b η (s, t) = X.β (s - glLength a / 2 - 2) • (X.β (s - glLength a / 2) • pairSide C j b η (s, t) + (1 - X.β (s - glLength a / 2)) • pairSide C j (!b) η (glLength a - s, glTwist a - t)) := by
  have h0 : sideSgn σ ≠ 0 := by cases σ <;> simp [sideSgn]
  have h3 : ∀ b', side C i b' η (s, t) = X.β (s - glLength a / 2 - 2) • (X.β (s - glLength a / 2) • side C i b' η (s, t) + (1 - X.β (s - glLength a / 2)) • side C i (!b') η (glLength a - s, glTwist a - t)) := fun b' => by
    obtain ⟨h3, h4⟩ := hH.2 s t hs hs'
    cases b'
    · have e := X.hβ.symm (s - glLength a / 2)
      rw [neg_sub] at e
      rw [show 1 - X.β (glLength a / 2 - s) = X.β (s - glLength a / 2) by linarith, show X.β (glLength a / 2 - s) = 1 - X.β (s - glLength a / 2) by linarith, add_comm] at h4
      exact h4
    · exact h3
  have h4 := h3 (xor σ b)
  rw [show (!(xor σ b)) = xor σ (!b) by cases σ <;> cases b <;> rfl, side_eq_pairSide h1 h2, side_eq_pairSide h1 h2, smul_comm _ (sideSgn σ), smul_comm _ (sideSgn σ), ← smul_add, smul_comm _ (sideSgn σ)] at h4
  exact smul_right_injective _ h0 h4

/-- **A form of the fibre is read as an element fixed by `𝑓̂_a ⊕̂_a`.** -/
theorem gluCut_eq_self_of_hatEq {j : Pr X.B} {i : (NodedSurface.sigma X.Y).nodes} {σ : Bool} (h1 : ∀ b, (X.𝓕.𝔅.necks X.hB).pt (i, xor σ b) = pairPt (j, b)) (h2 : pairOf X i = j) {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {a : ℂ}
    (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hH : HatEq X.β a (side C i true η) (side C i false η)) {s₂ : ℝ} (hs₂ : s₂ ≤ glLength a / 2 - 3) {δ' : ℕ → ℝ} {h0 : 0 ≤ δ' 0} {hmono : StrictMono δ'}
    {x : (pairSc 2 δ' h0 hmono (Option (Fin (finrank ℝ E)))) 0} (hr : ReadsPair C j s₂ η x) : SFT.gluCut 2 δ' h0 hmono X.hβ (Option (Fin (finrank ℝ E))) a 0 x = x := by
  have hk : 2 ≤ 2 + 0 := le_rfl
  have hR := SFT.Orbit.three_lt_glLength ha ha'
  obtain ⟨f, hf⟩ := exists_isRep_one hk x
  obtain ⟨g, hg⟩ := exists_isRep_one hk (SFT.gluCut 2 δ' h0 hmono X.hβ (Option (Fin (finrank ℝ E))) a 0 x)
  have hrd : ∀ b (s t : ℝ), s₂ ≤ s → f b (s, t) = pairSide C j (!b) η (s, t) := fun b s t hs => by rw [hr hk f hf (!b) s t hs, Bool.not_not]
  refine hg.unique hf fun b y hy => ?_
  obtain ⟨s, t⟩ := y
  rcases le_or_gt (glLength a / 2 + 3) s with h3 | h3
  · rw [gluCut_zero_values X.hβ ha ha' hk hg b h3, hrd b s t (by linarith), (pairSide_far h1 h2 hH (!b) s t).1 h3]
  · rw [gluCut_values' X.hβ ha ha' hk hf hg t hy (by linarith) b]
    rcases le_or_gt s (glLength a / 2 - 3) with h4 | h4
    · rw [X.hβ.one_of_le _ (by linarith : s - glLength a / 2 - 2 ≤ -1), X.hβ.one_of_le _ (by linarith : s - glLength a / 2 ≤ -1), sub_self, zero_smul, add_zero, one_smul, one_smul]
    · rw [hrd b s t (by linarith), hrd (!b) _ _ (by linarith)]
      exact (pairSide_hat h1 h2 hH (!b) t hy.le (by linarith)).symm

/-! ## 3. Interface pairs -/

/-- **`π_v h = h` in the terms of a chart along the orbit**, for every chart in which `J̃` has the form of `OrbitChart.Extends`. -/
theorem crE_iface_iff (z : IfacePair X.B) {P : orbits H} {γ : EmbeddedLoop E Q} (c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E)))
    {A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))} (hA : ContDiff ℝ ∞ A)
    (hP : X.B.orbit z.1.1 = some P) (hγ' : X.L.γ z.1.1 = γ.1) (hΦ : ⇑(C.κ z.1.1) = c.Φ)
    (ρ : Fin X.B.top → ℝ) (a : FloorNode X.B → ℂ) (x : El C.Λ (toRN (finrank ℝ E)) (.inl z)) (p₀ : Par4) (v : ℝ × Par4) (hv : cenPar p₀ v = (ρ (ifaceIdx X.hB z), x.1))
    (hvD : v ∈ (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).D) (hv0 : 0 ≤ v.1) :
    crE C.Λ (toRN (finrank ℝ E)) X.hβ ρ a (.inl z) x ↔ swapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0
      ((c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).projOp (ℓ := 3) (by norm_num) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ v 0 (unswapSc (finrank ℝ E) _ _ _ 0 x.2)) = x.2 := by
  have hT : perOf X.B z.1.1 = P.1.T := by rw [perOf, hP]; rfl
  have hk : covOf X.B z.1.1 = P.1.k := by rw [covOf, hP]; rfl
  have hloop : kLoop C.Λ (toRN (finrank ℝ E)) z = hatLoop c := funext fun θ => by
    have h1 : C.κ z.1.1 = C.Λ.ch (.inl z) := C.Λ.ch_eq (.inl z, false)
    rw [kLoop, hatLoop, ← h1, hΦ, hγ']; rfl
  have hvel : ∀ u : ℝ, loopVel (orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) u = toRN (finrank ℝ E) (deriv c.hat u) := fun u => by
    rw [← deriv_hatLoop c γ.2 u, ← hloop]; rfl
  have hG : velG (orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) 0 = c.energy := by
    rw [velG, OrbitChart.energy, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [velAverage_zero, add_zero]
    rw [hvel, PiLp.inner_apply]
    rfl
  have hcore : IsCoreLoops (kB C.Λ (toRN (finrank ℝ E)) z) (c.loops γ.2 hA P.1.k) := by
    have hB : (kB C.Λ (toRN (finrank ℝ E)) z).ρ 0 = c.energy⁻¹ := by
      have h1 := (kB C.Λ (toRN (finrank ℝ E)) z).eq 0 (by rw [abs_zero]; exact (kB C.Λ (toRN (finrank ℝ E)) z).η_pos)
      rw [hG] at h1
      exact eq_inv_of_mul_eq_one_left h1
    refine ⟨fun i u => ?_, fun i u => ?_, fun i u => ?_, fun i u => ?_⟩
    · cases i <;> rfl
    · rw [hvel]; cases i <;> rfl
    · cases i <;> rfl
    · rw [hvel, hB]
      cases i with
      | none => exact (mul_zero _).symm
      | some i => rfl
  have hk0 : ((P.1.k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast k_ne_zero P.1
  have key := linProj_eq_orbitNeck X.hβ (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) hk0 P.1.T hcore p₀ hvD hv0 x.2
  rw [hv] at key
  refine Eq.congr_left (Eq.trans ?_ key)
  exact linProj_congr X.hβ _ _ _ _ (congrArg Nat.cast hk) hT _ _

/-- **The isomorphism of the frozen operator at an orbit**, with the weights of the orbit. -/
theorem isoAt_iface {β : ℝ → ℝ} (hβ : IsCutoff β) {o : Option (orbits H)} {P : orbits H} (ho : o = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) (c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E)))
    {A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (p₀ : Par4) (v : ℝ × Par4) :
    (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).IsoAt (ℓ := 2) le_rfl (δ.wt o) (δ.wt_pos o).le (δ.wt_mono o) hβ v := by
  subst ho
  exact SFT.Fredholm.isoAt_orbitNeck_weightSequence le_rfl hβ P.2 hγ c (by simp) hA hE δ P.1.T p₀ v

/-! ## 4. Nodes of a floor -/

/-- `J̃² = -1` in a chart. -/
lemma chartJ_sq {κ : OpenPartialHomeomorph Q (Fin (finrank ℝ E) → ℝ)} (hκ : IsDiffeoChart E κ) {q : Q} (hq : q ∈ κ.source) {A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))}
    (hA : IsChartJ J κ A q) (x : SFT.Orbit.Tgt (Fin (finrank ℝ E))) : A (κ q) (A (κ q) x) = -x := by
  obtain ⟨a, z⟩ := x
  obtain ⟨ξ, rfl⟩ : ∃ ξ : E, chartD (F := Fin (finrank ℝ E) → ℝ) E κ q ξ = z := ⟨_, (hκ.chartD_symm hq).1 z⟩
  rw [hA a ξ, hA _ _]
  have h1 := J.Jtilde_Jtilde q (a, ξ)
  refine Prod.ext (show (J.Jtilde q (J.Jtilde q (a, ξ))).1 = -a from congrArg Prod.fst h1) ?_
  exact (congrArg (fun y : ℝ × E => chartD (F := Fin (finrank ℝ E) → ℝ) E κ q y.2) h1).trans (map_neg _ _)

/-- **The isomorphism of the frozen operator at a node.** -/
theorem isoAt_nodeVar {β : ℝ → ℝ} (hβ : IsCutoff β) {A : ℂ × (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))} (hA : ContDiff ℝ ∞ A)
    {v : ℂ × (Fin (finrank ℝ E) → ℝ)} (hv : ∀ x, A (v.1, v.2) (A (v.1, v.2) x) = -x) : (nodeVarNeck hA 0).IsoAt (ℓ := 2) le_rfl (δ.wt none) (δ.wt_pos none).le (δ.wt_mono none) hβ v :=
  Node.isoAt _ _ _ _ _ le_rfl (δ.wt_pos none) (δ.wt_mono none) hβ (fun m => (δ.δ m).lt none) (p := v) fun x => by
    change A (v.1, 0 + v.2) (A (v.1, 0 + v.2) x) = -x
    rw [zero_add]; exact hv x

/-- The value at the node `e` in the chart. -/
def nodeW (C : SecCoord X 𝒜 h) (e : FloorNode X.B) (p : (KSrc X 𝒜 h) 0) : Fin (finrank ℝ E) → ℝ := (toRN (finrank ℝ E)).symm (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).1.2

lemma continuous_nodeW (e : FloorNode X.B) : Continuous (nodeW C e) := by
  have h1 : Continuous fun p : (KSrc X 𝒜 h) 0 => readK C (.inr e) p := by
    have h2 := ((C.T.smooth_rd (.inr e)) 0).continuousOn_base
    have h3 : Continuous (C.T.rd (.inr e)) := continuousOn_univ.1 h2
    exact h3.comp ((kerIncl X 𝒜 h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  exact (toRN (finrank ℝ E)).symm.continuous.comp (continuous_snd.comp (continuous_fst.comp h1))

/-- **At the centre it is the value of the map of the building.** -/
theorem nodeW_kcen (e : FloorNode X.B) : nodeW C e (kcen X 𝒜 h) = C.κ (nodeL e) (X.B.u (nodeL e)) := by
  set ξ := kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2 with hξ
  have e0 : ξ = SecSp.cen 𝒜 h X.v₀ := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kcen C)
  let x : El C.Λ (toRN (finrank ℝ E)) (.inr e) := C.T.rd (.inr e) ξ
  let y : ℝ → (NodedSurface.sigma X.Y).S := fun s => (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (.inr e, false))) (s, 0)
  have hy : Tendsto y atTop (𝓝 (nodeL e)) := fun U hU => by
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := X.𝓕.𝔅) (pairPt (.inr e, false))).exists_polar_nhds hU
    exact mem_map.2 (mem_atTop_sets.2 ⟨s, fun s' hs' => (hs (s', 0) hs').2⟩)
  have hu := (X.hB.continuousAt (nodeL_notMem e)).2
  have hc : Continuous (emC X.L) := (crdN X.N).continuous.comp X.L.smooth.continuous
  have hK : X.B.u (nodeL e) ∈ C.Λ.K (.inr e) := C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e))
  -- the limit of the values of the building
  have t1 : Tendsto (fun s => toRN (finrank ℝ E) (C.Λ.ext (.inr e) (emC X.L (X.B.u (y s))))) atTop (𝓝 (toRN (finrank ℝ E) (C.Λ.ext (.inr e) (emC X.L (X.B.u (nodeL e)))))) :=
    (((toRN (finrank ℝ E)).continuous.comp ((C.Λ.smooth_ext (.inr e)).continuous.comp hc)).tendsto _).comp (hu.tendsto.comp hy)
  -- the limit of the reading
  have t2 : Tendsto (fun s : ℝ => (hlf C.Λ (toRN (finrank ℝ E)) (.inr e) false x (s, 0)).2) atTop (𝓝 x.1.2) := by
    have h1 : Tendsto (fun s : ℝ => valP x.2 (upP (s, 0))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨S, hS⟩ := exists_small_valP (δ.wt_pos none) x.2 hε
      filter_upwards [eventually_ge_atTop (max S 0)] with s hs
      rw [dist_zero_right]
      refine hS.self_of_nhds _ ?_
      change S ≤ |max s 0|
      exact (le_max_left S 0).trans (hs.trans ((le_max_left s 0).trans (le_abs_self _)))
    have h2 : Tendsto (fun s : ℝ => x.1 + valP x.2 (upP (s, 0))) atTop (𝓝 (x.1 + 0)) := tendsto_const_nhds.add h1
    rw [add_zero] at h2
    exact (continuous_snd.tendsto _).comp h2
  have t3 : (fun s : ℝ => (hlf C.Λ (toRN (finrank ℝ E)) (.inr e) false x (s, 0)).2) =ᶠ[atTop] fun s => toRN (finrank ℝ E) (C.Λ.ext (.inr e) (emC X.L (X.B.u (y s)))) := by
    filter_upwards [eventually_ge_atTop C.T.s₁] with s hs
    have h1 := C.T.hlf_rd (.inr e) false ξ (s, 0) hs
    have h2 : SecSp.tot C.D ξ (y s) = 0 := by
      rw [SecSp.tot, fld_node e false _ (polar_mem_disc _ (zero_le_one.trans (C.T.one_le.trans hs))), zero_add, e0, SecSp.val_cen]
    refine (congrArg Prod.snd h1).trans ?_
    change toRN (finrank ℝ E) (_ + C.Λ.Θ (.inr e) _ (SecSp.tot C.D ξ (y s)).2) = _
    rw [h2]
    exact congrArg _ ((congrArg _ (map_zero _)).trans (add_zero _))
  have t4 := tendsto_nhds_unique (t2.congr' t3) t1
  change (toRN (finrank ℝ E)).symm x.1.2 = _
  rw [t4, ContinuousLinearEquiv.symm_apply_apply, C.Λ.ext_eq _ _ hK]
  exact congrArg (fun κ : OpenPartialHomeomorph Q (Fin (finrank ℝ E) → ℝ) => κ (X.B.u (nodeL e))) (C.Λ.ch_eq (.inr e, false)).symm

/-- **Near the centre `J̃² = -1` at the values at the nodes.** -/
theorem eventually_nodeJ_sq (e : FloorNode X.B) {A : ℂ × (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))}
    (hA : ∀ᶠ q in 𝓝 (X.B.u (nodeL e)), ∀ a, IsChartJ J (C.κ (nodeL e)) (fun z => A (a, z)) q) : ∀ᶠ p in 𝓝 (kcen X 𝒜 h), ∀ a x, A (a, nodeW C e p) (A (a, nodeW C e p) x) = -x := by
  have e1 : C.κ (nodeL e) = C.Λ.ch (.inr e) := C.Λ.ch_eq (.inr e, false)
  have hq : X.B.u (nodeL e) ∈ (C.κ (nodeL e)).source := by
    rw [e1]
    exact C.Λ.source _ (C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e)))
  have hκ : IsDiffeoChart E (C.κ (nodeL e)) := e1 ▸ C.Λ.diffeo (.inr e)
  have h1 : ∀ᶠ q in 𝓝 (X.B.u (nodeL e)), ∀ a x, A (a, C.κ (nodeL e) q) (A (a, C.κ (nodeL e) q) x) = -x := by
    filter_upwards [hA, (C.κ (nodeL e)).open_source.mem_nhds hq] with q h1 h2 a x
    exact chartJ_sq (A := fun z => A (a, z)) hκ h2 (h1 a) x
  have h2 : ∀ᶠ w in 𝓝 (C.κ (nodeL e) (X.B.u (nodeL e))), ∀ a x, A (a, w) (A (a, w) x) = -x := by
    rw [← (C.κ (nodeL e)).map_nhds_eq hq]; exact h1
  rw [← nodeW_kcen (𝒜 := 𝒜) (h := h)] at h2
  exact (continuous_nodeW e).tendsto _ |>.eventually h2

/-! ## 5. The filled section -/

variable {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The filled section has values in the fibre only on the model** (HWZ, Definition 3.1.7 (2)): on a neighbourhood of the centre in `{r ≥ 0}`, if `f(p)` satisfies `HatEq` at all necks with `a ≠ 0`, i.e. if it is in the
fibre at the parameter `p`, then `π_a h = h` at all pairs. -/
theorem IsFilledSection.exists_mem_kcore (hf : IsFilledSection Fc D f W s₂) : ∃ W' ⊆ W, IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ ∀ p ∈ W' ∩ kquad X 𝒜 h,
    (∀ i, hatPar (C.fwd (inclK p)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p)).1 i) (side C i true (f p)) (side C i false (f p))) → p ∈ C.kcore := by
  classical
  choose A hA n1 n2 n3 using hf.node
  obtain ⟨W₁, w1, w2, w3⟩ := exists_gaugeDom C s₂
  obtain ⟨W₂, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (eventually_all.2 fun e => eventually_nodeJ_sq (𝒜 := 𝒜) (h := h) (C := C) e (n1 e))
  refine ⟨W ∩ W₁ ∩ W₂, fun p hp => hp.1.1, (hf.isOpen.inter w1).inter v2, ⟨⟨hf.cen_mem, w2⟩, v3⟩, fun p hp hH => ?_⟩
  obtain ⟨hd, hS⟩ := w3 p ⟨hp.1.1.2, hp.2⟩
  have hpW : p ∈ W ∩ kquad X 𝒜 h := ⟨hp.1.1.1, hp.2⟩
  refine ⟨hp.2, fun j => ?_⟩
  obtain ⟨i, σ, h1, h2, h3⟩ := exists_sides C j
  have hfix : aK C j p ≠ 0 → ‖aK C j p‖ < 1 / 4 → ∀ {δ' : ℕ → ℝ} {h0 : 0 ≤ δ' 0} {hmono : StrictMono δ'} {x : (pairSc 2 δ' h0 hmono (Option (Fin (finrank ℝ E)))) 0}, ReadsPair C j s₂ (f p) x →
      SFT.gluCut 2 δ' h0 hmono X.hβ (Option (Fin (finrank ℝ E))) (aK C j p) 0 x = x := fun h0 h4 _ _ _ _ hr => by
    have h5 := hH i (by rw [h3 p]; exact h0)
    rw [h3 p] at h5
    exact gluCut_eq_self_of_hatEq h1 h2 h0 h4 h5 (hS j h0) hr
  rcases j with z | e
  · obtain ⟨P, γ, c, A, hA, i1, i2, i3, i4, i5, h6⟩ := hf.iface z
    have hT : perOf X.B z.1.1 = P.1.T := by rw [perOf, i1]; rfl
    set N := c.neck γ.2 hA (k_ne_zero P.1) P.1.T 0 with hN
    have hv : vIf C z p ∈ N.D ∩ N.C := by
      refine ⟨?_, hd.1 _⟩
      have h7 : vIf C z p ∈ corePar (perOf X.B z.1.1) := (hd.2 (.inl z)).1
      rw [hT] at h7
      change cenPar 0 (vIf C z p) ∈ corePar P.1.T
      rw [cenPar, zero_add]; exact h7
    have ha : N.a (vIf C z p) = aK C (.inl z) p := by
      change coreGl P.1.T (cenPar 0 (vIf C z p)) = coreGl (perOf X.B z.1.1) (vIf C z p)
      rw [cenPar, zero_add, hT]
    have hc : cenPar 0 (vIf C z p) = (p.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1) := by rw [cenPar, zero_add]; rfl
    refine (crE_iface_iff z c hA i1 i3 i4 p.1.1 p.1.2.1 (readK C (.inl z) p) 0 (vIf C z p) hc hv.1 hv.2).2 ?_
    have hF : N.fillOp (ℓ := 2) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vIf C z p) 0
        (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2) = 0 := by
      by_cases h0 : N.a (vIf C z p) = 0
      · exact N.fillOp_of_zero le_rfl X.hβ h0 0 _
      · refine fillOp_eq_zero_of_fixed (h0 := δ.wt_pos _) (Dx := c.dataAt γ.2 hA P.1.k (contDiff_phX 0)) (Dy := c.dataAt γ.2 hA P.1.k (contDiff_phY P.1.k 0)) hv _ ?_
        rw [ha]
        exact hfix (ha ▸ h0) (ha ▸ N.small _ hv.1) (h6 0 p hpW (vIf C z p) hc)
    have h7 := N.projOp_eq_self_of_fillOp (ℓ := 2) le_rfl X.hβ hv (fun _ => isoAt_iface X.hβ i1 i2 c hA i5 0 _) 0 _ hF
    exact (congrArg (swapSc (finrank ℝ E) _ _ _ 0) h7).trans rfl
  · have hv : vNd C e p ∈ (nodeVarNeck (hA e) 0).D ∩ (nodeVarNeck (hA e) 0).C := ⟨mem_ball_zero_iff.2 (hd.2 (.inr e)), mem_univ _⟩
    set N := nodeVarNeck (hA e) 0 with hN
    refine (C.crE_node_iff e (contDiff_nodeJ (hA e)) (contDiff_nodeVal 0) isOpen_nodeDom (g := Prod.fst) contDiff_fst.contDiffOn (fun p hp => mem_ball_zero_iff.1 (show p.1 ∈ ball (0 : ℂ) (1 / 4) from hp))
      (v := vNd C e p) hv.1 p.1.1 p.1.2.1 rfl (readK C (.inr e) p)).2 ?_
    have hF : N.fillOp (ℓ := 2) le_rfl (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vNd C e p) 0
        (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).2) = 0 := by
      by_cases h0 : N.a (vNd C e p) = 0
      · exact N.fillOp_of_zero le_rfl X.hβ h0 0 _
      · exact fillOp_eq_zero_of_fixed (h0 := δ.wt_pos _) (Dx := nodeVarData (hA e) 0) (Dy := nodeVarData (hA e) 0) hv _ (hfix h0 (N.small _ hv.1) (n3 e p hpW))
    have h7 := N.projOp_eq_self_of_fillOp (ℓ := 2) le_rfl X.hβ hv (fun _ => isoAt_nodeVar X.hβ (hA e) fun x => v1 hp.1.2 e _ x) 0 _ hF
    exact (congrArg (swapSc (finrank ℝ E) _ _ _ 0) h7).trans rfl

end SFT.Filler
