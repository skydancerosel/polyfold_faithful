import SFT.Filler.SectionCRHat
import SFT.Building.FilledCoreValue
import SFT.Building.BundleTransitionNecks

/-!
# The glued map of the filled section on the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `neckG`: the glued map of the readings on the half-cylinder `b` of the pair `j`.
* `LinkAt`: `Θ'_j` is the inverse of `Dκ_j` at a point.
* **`pairSide_sec`**: the reading of `A(w) s(w)` on a half-cylinder is `±½ (∂_s G + J ∂_t G)`, `G` the glued map in the chart.
* **`glW_pair`**: in the coordinates of a pair the glued map of `F(p)` is `κ_j⁻¹(neckG)`, up to the shift of the floor, for `s₁ ≤ s ≤ R/2 + 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

open Classical in
/-- **The glued map of the readings at the pair `j`**, in the coordinates of the half-cylinder `b`. -/
def neckG (j : Pr X.B) (b : Bool) (p : (KSrc X 𝒜 h) 0) (z : ℝ × ℝ) : Tgt (finrank ℝ E) :=
  if aK C j p = 0 then hlf C.Λ (toRN (finrank ℝ E)) j b (readK C j p) z
  else if b then nkE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 X.β j (readK C j p) (glLength (aK C j p) - z.1, glTwist (aK C j p) - z.2)
  else nkE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 X.β j (readK C j p) z

variable (X 𝒜 h) in
/-- The number `ρ₀` for which the map of a section is read by the chart. -/
def KvAt (ρ₀ : ℝ) (C : SecCoord X 𝒜 h) : Prop := ∀ ξ, SecSp.par ξ ∈ C.M.O → ∀ j b, ∀ p : ℝ × ℝ, C.T.s₁ ≤ p.1 → ‖(SecSp.tot C.D ξ (pairPol X j b p)).2‖ < ρ₀ →
    (toRN (finrank ℝ E)).symm (hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j ξ) p).2 ∈ (C.Λ.ch j).target ∧
      mapOf δ X.𝓕.𝔅 X.L X.hB (C.M.fwd ξ) (pairPol X j b p) = kv C.Λ (toRN (finrank ℝ E)) j (hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j ξ) p)

variable {C}

/-- **The glued map of `F(p)` on a half-cylinder of a pair.** -/
theorem glW_pair {p : (KSrc X 𝒜 h) 0} (hp : p ∈ kquad X 𝒜 h) {ρ₀ ρ₁ : ℝ} (hkv : KvAt X 𝒜 h ρ₀ C) (hs : C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK p).1) (hO : C.fwd (inclK p) ∈ X.O) (j : Pr X.B) (b : Bool) : ∃ c₀ : ℝ, ∀ z : ℝ × ℝ, C.T.s₁ ≤ z.1 → (aK C j p ≠ 0 → z.1 < glLength (aK C j p) / 2 + 1) →
    (toRN (finrank ℝ E)).symm (neckG C j b p z).2 ∈ (C.Λ.ch j).target ∧
    glW X (C.fwd (inclK p)) (pairPol X j b z) = ((neckG C j b p z).1 + c₀, emC X.L ((C.Λ.ch j).symm ((toRN (finrank ℝ E)).symm (neckG C j b p z).2))) := by
  classical
  set ξ := kerIncl X 𝒜 h 0 p.1.2.2 with hξ
  have hs1 := C.T.one_le
  have hd : ∀ j, C.T.rd j ξ ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j := hs.dom.1.1.1.2
  have hOp : SecSp.par (C.T.coS X.hβ p.1.1 p.1.2.1 ξ) ∈ C.M.O := hs.dom.1.1.2
  have hw := C.T.pre_mem X.hβ C.M hs.dom
  have hw' := mem_glueDom_of_tauDom hw
  have g : ∀ j, pairGl (C.T.pre X.hβ C.M (inclK p).1) j = aK C j p := C.T.pairGl_coS X.hβ C.M ξ
  have hk := X.𝓕.agrees_parO (C.fwd (inclK p))
  -- the glued map at a point of the pair
  have key : ∀ z : ℝ × ℝ, C.T.s₁ ≤ z.1 → (aK C j p ≠ 0 → z.1 < glLength (aK C j p) / 2 + 1) → gluedAt X.𝓕.𝔅 X.L X.hB X.β hk (C.fwd (inclK p)).1 (pairPol X j b z) = glueAt X.β X.𝓕.𝔅 X.L hk (C.T.pre X.hβ C.M (inclK p).1) (pairPol X j b z) := fun z h1 h2 => by
    have hy : pairPol X j b z ∉ (endSystem δ X.hB).pts := (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).polar_notMem (by linarith)
    refine glueAt_tau (hβ := X.hβ) hk hw ?_ fun e => hy ((mem_pts_iff X.hB).2 (Or.inl e))
    have h3 : pairPol X j b z ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (C.fwd (inclK p)).1) := by
      obtain ⟨i, b', e1, e2⟩ := exists_side (C := C) j b
      rw [← e1]
      exact polar_mem_mid hO (by linarith) (by rw [e2 p]; exact h2)
    have h4 := below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hO) ▸ Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hO)) h3
    rwa [show gluePar (C.fwd (inclK p)).1 = gluePar (C.T.pre X.hβ C.M (inclK p).1) from gluePar_tau X.hβ] at h4
  by_cases h0 : aK C j p = 0
  · refine ⟨gluedShift p.1.1 (flo X.hB (pairPt (j, b))), fun z h1 h2 => ?_⟩
    have hy : pairPol X j b z ∉ (endSystem δ X.hB).pts := (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).polar_notMem (by linarith)
    have hyp : pairPol X j b z ∉ X.B.punct := fun e => hy ((mem_pts_iff X.hB).2 (Or.inl e))
    have hz : pairPol X j b z ∈ X.𝓕.𝔅.disc (pairPt (j, b)) := polar_mem_disc _ (by linarith)
    have hoff : OffGlued X.𝓕.𝔅 (C.T.pre X.hβ C.M (inclK p).1) (pairPol X j b z) := fun j' hj' b' hd' => by
      rw [g] at hj'
      have hne : ((j, b) : Pr X.B × Bool) ≠ (j', b') := fun e => hj' (by obtain rfl : j = j' := congrArg Prod.fst e; exact h0)
      exact Set.disjoint_left.1 (disc_disjoint X.𝓕.𝔅 X.hB hne) hz hd'
    have e1 := hkv _ hOp j b z h1 (hs.small₀ _ hyp)
    rw [show hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j (C.T.coS X.hβ p.1.1 p.1.2.1 ξ)) z = hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j ξ) z from by
      rw [SecSplice.coS, C.T.hlf_md _ _ j b h1, coE_zero X.hβ hp (hd j) h0]] at e1
    have e2 : neckG C j b p z = hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j ξ) z := if_pos h0
    refine ⟨by rw [e2]; exact e1.1, ?_⟩
    rw [glW, key z h1 h2, glueAt_off X.hβ hk hw' hoff hyp, flo_disc hz, e2]
    exact (congrArg (fun w => (cvT X.N).symm (tShift (gluedShift p.1.1 (flo X.hB (pairPt (j, b)))) w)) e1.2)
  · refine ⟨flS X.hB p.1.1 j, fun z h1 h2 => ?_⟩
    have h2 := h2 h0
    have hz0 : 0 ≤ z.1 := by linarith
    have hl : C.T.s₁ ≤ glLength (aK C j p) / 2 - 1 := hs.long j h0
    have hyp : pairPol X j b z ∉ X.B.punct := (C.T.near (j, b) z h1).1
    have e1 := (hkv _ hOp j b z h1 (hs.small₀ _ hyp)).1
    rw [SecSplice.coS, C.T.hlf_md _ _ j b h1] at e1
    have e3 := hlf_coE X.hβ hp (hd j) h0 hz0 h2.le
    have e4 := glueAt_pair X.hβ (L := X.L) hk hw' (j := j) (by rw [g]; exact h0) hz0 (by rw [g]; linarith)
    have e5 : ∀ z : ℝ × ℝ, C.T.s₁ ≤ z.1 → z.1 ≤ glLength (aK C j p) - C.T.s₁ → tn X.𝓕.𝔅 X.L X.β (C.T.pre X.hβ C.M (inclK p).1) j z = kv C.Λ (toRN (finrank ℝ E)) j (nkE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 X.β j (C.T.rd j ξ) z) :=
      fun z a1 a2 => C.T.tn_coS X.hβ C.M hw.2 hkv hOp hs.small₀ (hd j) h0 a1 a2
    cases b
    · have e2 : neckG C j false p z = nkE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 X.β j (C.T.rd j ξ) z := (if_neg h0).trans (if_neg (by simp))
      refine ⟨by rw [e2, ← e3.1]; exact e1, ?_⟩
      rw [glW, key z h1 fun _ => h2, e2]
      exact congrArg (cvT X.N).symm (e4.1.trans (congrArg _ (e5 z h1 (by linarith))))
    · have e2 : neckG C j true p z = nkE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 X.β j (C.T.rd j ξ) (glLength (aK C j p) - z.1, glTwist (aK C j p) - z.2) := (if_neg h0).trans (if_pos rfl)
      refine ⟨by rw [e2, ← e3.2]; exact e1, ?_⟩
      rw [glW, key z h1 fun _ => h2, e2]
      have e6 := e4.2
      rw [g] at e6
      exact congrArg (cvT X.N).symm (e6.trans (congrArg _ (e5 _ (by simp only; linarith) (by simp only; linarith))))

/-! ## 2. The value of the Cauchy–Riemann section on a half-cylinder -/

/-- **`Θ'_j` is the inverse of `Dκ_j` at `q`.** `PairLink` contains this for `q ∈ K_j`. -/
def LinkAt (C : SecCoord X 𝒜 h) (j : Pr X.B) (q : Q) : Prop := q ∈ (C.Λ.ch j).source ∧ ∀ v : E, C.Λ.Θ' j (emC X.L q) (chartD (F := Fin (finrank ℝ E) → ℝ) E (C.Λ.ch j) q v) = tanMap E (emC X.L) q v

/-- The glued map is differentiable at the points with `s < R/2 + 1`. -/
lemma mdiff_glW (D : X.CRData) {w : X.Sp 0} (hw : w ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar w.1)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (glW X w) y := by
  have hx := mem_hatDom hw
  have hk := X.𝓕.agrees_parO w
  obtain ⟨h1, h2⟩ := proj_notMem (β := X.β) X.𝓕.𝔅 X.L X.hB hk hx (D.good w hw) (isBuilding hw) hy hym
  have hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar w.1) := below_eq_dom X.𝓕.𝔅 X.hB hx ▸ Necks.NeckGluing.mid_subset (hatPar_mem hx) hym
  have h3 := ((isBuilding hw).contMDiffAt_a le_rfl h1 h2).mdifferentiableAt one_ne_zero
  have h4 := ((isBuilding hw).contMDiffAt_u le_rfl h1 h2).mdifferentiableAt one_ne_zero
  have h5 := (d_emb X.L.smooth h3 h4).1
  have h7 : gluedAt X.𝓕.𝔅 X.L X.hB X.β hk w.1 =ᶠ[𝓝 y] (fun ζ => ((glueBuilding X.β X.𝓕.𝔅 X.L hk w.1).a ζ, X.L.emb ((glueBuilding X.β X.𝓕.𝔅 X.L hk w.1).u ζ))) ∘ MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar w.1) hk := by
    filter_upwards [(Necks.isOpen_below (Necks.NeckGluing.mid_pos (hatPar_mem hx))).mem_nhds hym, (endSystem δ X.hB).finite_pts.isClosed.isOpen_compl.mem_nhds hy] with y' h8 h9
    exact Prod.ext rfl (emb_glueQ hk (wAt_mem hw y' h9 (mid_subset_kept X.𝓕.𝔅 X.hB hx h8))).symm
  have h6 := (h5.comp y (MultiDisks.mdifferentiableAt_proj hk hd)).congr_of_eventuallyEq h7
  exact ((cvT X.N).symm.differentiable _).mdifferentiableAt.comp y h6

/-- **The value of `A(w) s(w)` on a half-cylinder of a pair**, if the glued map is `κ_j⁻¹(G)` there: it is `±½ (∂_s G + J ∂_t G)`. -/
theorem pairSide_sec (Fc : FibreChange C) (D : X.CRData) {w : X.Sp 0} (hw : w ∈ X.O ∩ Fc.𝒱) (j : Pr X.B) (b : Bool) {z : ℝ × ℝ} (hz : Fc.s₀ + 1 ≤ z.1) (hm : pairPol X j b z ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar w.1))
    {G : ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E))} {c₀ : ℝ} (hG : ∀ᶠ r in 𝓝 z, (G r).2 ∈ (C.Λ.ch j).target ∧ glW X w (pairPol X j b r) = ((G r).1 + c₀, emC X.L ((C.Λ.ch j).symm (G r).2)))
    (hd : DifferentiableAt ℝ G z) (hl : LinkAt C j ((C.Λ.ch j).symm (G z).2)) {A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))}
    (hA : IsChartJ J (C.Λ.ch j) A ((C.Λ.ch j).symm (G z).2)) : pairSide C j b (Fc.A w (D.s w)) z = sideSgn (!b) • SFT.Orbit.dbarAt A G z := by
  classical
  have hs0 := Fc.one_le
  have hz0 : 0 ≤ z.1 := by linarith
  have hx := pairPt_mem_pts X (j, b)
  have hdk := X.𝓕.𝔅.isDisk X.hB hx
  set y := pairPol X j b z with hyd
  set e := (NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart (pairPt (j, b))) y with he
  have hy : y ∉ (endSystem δ X.hB).pts := hdk.polar_notMem hz0
  -- `χ_v = Id` and `j_v = j` on the discs
  have c1 : ∀ v, chP X w y v = v := fun v => by
    obtain ⟨i, b', e1, -⟩ := exists_side (C := C) j b
    have h1 := shiftJ_neck hw.1 (i, b') (z := expPolar z) (by rw [GWMemoir.norm_expPolar]; exact Necks.exp_le_one hz0) v
    have h2 : (X.Nk.φ (i, b')).symm (expPolar z) = y := e1 z
    rw [h2, ← withK_str hw.1] at h1
    exact h1
  have c2 : ∀ v, jP X w y v = (NodedSurface.sigma X.Y).j.J y v := fun v => by
    have h1 := shiftJ_comp (j := (NodedSurface.sigma X.Y).j) (κ := (MultiDisks.withK (X.str w)).j) y v
    have h2 : chP X w y (jP X w y v) = (NodedSurface.sigma X.Y).j.J y (chP X w y v) := h1
    rwa [c1, c1] at h2
  have h1 := Fc.value_sec D hw hy hm e (Or.inr ⟨_, hx, z, by linarith, rfl, c1 e⟩)
  rw [c1, c2] at h1
  obtain ⟨d1, d2⟩ := fderiv_polar (f := glW X w) hdk.hol (hdk.expPolar_mem hz0) (mdiff_glW D hw.1 hy hm)
  -- the derivative of the glued map in the chart
  obtain ⟨ht, hv⟩ := hG.self_of_nhds
  set κ := C.Λ.ch j with hκ
  set q := κ.symm (G z).2 with hq
  have hq1 : q ∈ κ.source := κ.map_target ht
  have hq2 : κ q = (G z).2 := κ.right_inv ht
  obtain ⟨T, hT⟩ : ∃ T : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E, T = (mfderiv 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 𝓘(ℝ, E) κ.symm (G z).2 : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E) := ⟨_, rfl⟩
  have t1 : ∀ x, chartD (F := Fin (finrank ℝ E) → ℝ) E κ q (T x) = x := fun x => by
    have := ((C.Λ.diffeo j).chartD_symm hq1).1 x
    rw [hq2] at this; rw [hT]; exact this
  have hw2 : wC X w y = emC X.L q := congrArg Prod.snd hv
  have t2 : HasFDerivAt (fun x => emC X.L (κ.symm x)) ((tanMap E (emC X.L) q).comp T) (G z).2 := by
    have a1 := (((C.Λ.diffeo j).smooth_symm.contMDiffAt (κ.open_target.mem_nhds ht)).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← hT] at a1
    exact ((hasMFDerivAt_emb 𝒜.emb q).comp _ a1).hasFDerivAt
  have t3 : HasFDerivAt (fun r => ((G r).1 + c₀, emC X.L (κ.symm (G r).2))) (((ContinuousLinearMap.fst ℝ ℝ _).comp (fderiv ℝ G z)).prod (((tanMap E (emC X.L) q).comp T).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (fderiv ℝ G z)))) z :=
    (hd.hasFDerivAt.fst.add_const c₀).prodMk (HasFDerivAt.comp (g := fun x => emC X.L (κ.symm x)) (f := fun r => (G r).2) z t2 hd.hasFDerivAt.snd)
  have t4 : fderiv ℝ (fun r => glW X w (pairPol X j b r)) z = _ := (t3.congr_of_eventuallyEq (hG.mono fun r hr => hr.2)).fderiv
  have t5 : ∀ v, fderiv ℝ (fun r => glW X w (pairPol X j b r)) z v = Fredholm.Ambient.tv (emC X.L) q (fderiv ℝ G z v).1 (T (fderiv ℝ G z v).2) := fun v => by rw [t4]; rfl
  rw [← d1, ← d2, t5, t5, hw2, 𝒜.aK_of (𝒜.aP_tv _ _), 𝒜.A_tv] at h1
  -- the left side
  set u := emC X.L (X.B.u y) with hu
  set v := evM 𝒜 h y (Fc.A w (D.s w)) e with hvd
  have h3 : 𝒜.aP u v = v := (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) (Fc.A w (D.s w))).1.proj hy _
  have hj : ∀ j', Fc.χ y j' = if j' = j then 1 else 0 := fun j' => by
    have b1 : Fc.χ y = pairInd X (pairPt (j, b)) := by
      refine (Fc.cut.disc _ hx z hz0).trans ?_
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    rw [b1]
    by_cases hc : j' = j
    · subst hc; rw [if_pos rfl]; exact if_pos ⟨b, rfl⟩
    · rw [if_neg hc]
      refine if_neg ?_
      rintro ⟨b'', h2⟩
      exact hc (congrArg Prod.fst (pairPt_injective X.hB h2))
  have e1 : ∑ j', Fc.χ y j' = 1 := by simp [hj]
  have e2 : ∑ j', Fc.χ y j' • chM C j' (emC X.L q) u = chM C j (emC X.L q) u := by simp [hj]
  have e3 : fibG C (emC X.L q) u (Fc.χ y) v = 𝒜.aP (emC X.L q) (chM C j (emC X.L q) u v) := by
    rw [fibG, fibM]
    dsimp only
    rw [e1, e2, sub_self, zero_smul, zero_add]
    change 𝒜.aP _ (chM C _ _ _ (𝒜.aP _ v)) + (1 - 𝒜.aP _) (v - 𝒜.aP _ v) = _
    rw [h3, sub_self, map_zero, add_zero]
  have e4 : chM C j (emC X.L q) u v = Fredholm.Ambient.tv (emC X.L) q v.1 (T (C.Λ.Θ j u v.2)) := by
    rw [chM, idProd_apply]
    refine Prod.ext rfl ?_
    have := hl.2 (T (C.Λ.Θ j u v.2))
    rw [t1] at this; exact this
  rw [e3, e4, 𝒜.aP_tv] at h1
  -- comparison in the tangent space
  set gs := fderiv ℝ G z (1, 0) with hgs
  set gt := fderiv ℝ G z (0, 1) with hgt
  have f1 : v.1 = (1 / 2 : ℝ) * (gs.1 + (J.Jtilde q (gt.1, T gt.2)).1) := congrArg Prod.fst h1
  have f2 : T (C.Λ.Θ j u v.2) = (1 / 2 : ℝ) • (T gs.2 + (J.Jtilde q (gt.1, T gt.2)).2) := by
    refine 𝒜.emb.injective_mfderiv q ?_
    have := congrArg Prod.snd h1
    refine Eq.trans this ?_
    change (1 / 2 : ℝ) • (tanMap E (emC X.L) q _ + tanMap E (emC X.L) q _) = tanMap E (emC X.L) q _
    rw [map_smul, map_add]
  have f3 := congrArg (chartD (F := Fin (finrank ℝ E) → ℝ) E κ q) f2
  rw [t1, map_smul, map_add, t1] at f3
  have f4 := hA gt.1 (T gt.2)
  rw [t1, hq2] at f4
  refine congrArg (sideSgn (!b) • ·) ?_
  refine (idProd_apply _ _).trans ?_
  rw [SFT.Orbit.dbarAt, ← hgs, ← hgt]
  change (v.1, C.Λ.Θ j u v.2) = (1 / 2 : ℝ) • (gs + A (G z).2 (gt.1, gt.2))
  rw [f4, f3, f1]
  rfl

end SFT.Filler
