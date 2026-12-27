import SFT.Building.PiecesLink
import SFT.Building.FamConvPoints

/-!
# Convergence in the coordinates of a family, with other maps on the same domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 8 and 10; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 8.

Let `y_i` be buildings which converge in the coordinates of a family `𝓕`, and let `c_i` be buildings with the domains of the `y_i`, whose maps agree with those of `y_i` off the parts `{s ≥ 2}` of the discs at the punctures.
If the necks at the interfaces and the ends at the free punctures of the `c_i` have asymptotic constants and remainders which converge to those of the limit, then the `c_i` converge in the coordinates of `𝓕` to the same building.

* **`FamConv.replace`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {P₀ F₀ : Set (NodedSurface.sigma Y).S}

/-- Parameters with the same gluing parameters at the interfaces and the same other parameters have the same glued surface. -/
theorem BuildingFamily.par_congr {𝓕 : BuildingFamily B P₀ F₀} {r : Fin B.top → ℝ} {a : FloorNode B → ℂ} {P P' : NPar B} {v : 𝓕.DefPar}
    (h : ∀ z : IfacePair B, parGl (perOf B z.1.1) (r (ifaceIdx hB z), P.1 z) = parGl (perOf B z.1.1) (r (ifaceIdx hB z), P'.1 z)) :
    gluePar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P v).1 = gluePar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P' v).1 ∧
      𝓕.parO (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P v) = 𝓕.parO (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P' v) := by
  have e1 : ∀ e, glPar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P v).1 e = glPar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P' v).1 e := fun e => by
    unfold glPar
    split_ifs with h1 h2
    · exact h _
    · rfl
    · rfl
  refine ⟨funext fun c => Subtype.ext (funext fun e => by simp only [gluePar, e1]), funext fun c => ?_⟩
  have h7 : 𝓕.famPar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P v) c = 𝓕.famPar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P' v) c := Prod.ext (funext fun e => e1 _) rfl
  unfold BuildingFamily.parO; rw [h7]

/-- Phases which differ by integers define the same angles. -/
theorem angleOf_congr_int {𝔅 : BuildingDisks B} {v v' : (ZSp δ hB N) 0} (h : ∀ z : IfacePair B, ∃ j : ℤ, ((ZSp.par v).1 z).2.2.2 = ((ZSp.par v').1 z).2.2.2 + j) : angleOf δ 𝔅 hB v = angleOf δ 𝔅 hB v' :=
  funext fun z => funext fun z' => Set.ext fun w => by
    rw [mem_angleOf, mem_angleOf]
    refine exists_congr fun h1 => ?_
    obtain ⟨j, hj⟩ := h ⟨(z, z'), h1⟩
    have e : Complex.exp (-2 * Real.pi * ((ZSp.par v).1 ⟨(z, z'), h1⟩).2.2.2 * Complex.I) = Complex.exp (-2 * Real.pi * ((ZSp.par v').1 ⟨(z, z'), h1⟩).2.2.2 * Complex.I) := by
      rw [hj, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-j, by push_cast; ring⟩
    rw [e]

/-- The points of a nodal pair inside a floor are not punctures. -/
theorem pairPt_node_notMem (e : FloorNode B) : ∀ b, pairPt (B := B) (.inr e, b) ∉ B.punct
  | false => e.2.2 _ (nodeL_mem e)
  | true => e.2.2 _ (nodeR_mem e)

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- **Convergence with other maps on the same domains.** -/
theorem replace (C : FamConv 𝓕 L β v₀ l αs) {cs : ι → Building H 3 (δ.δ 0).δ} (a₂ : ∀ i, (C.srf i).S → ℝ) (u₂ : ∀ i, (C.srf i).S → Q)
    (hiso : ∀ᶠ i in l, ∃ hb : (𝓕.gluedData (C.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (cs i)))
    (hsame : ∀ᶠ i in l, ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1), (∀ z ∈ B.punct, y ∉ (𝓕.𝔅.chart z).symm '' closedBall 0 (Real.exp (-2 * Real.pi * 2))) →
      𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) y = 𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (C.a' i) (C.u' i) y)
    {P₂ : ι → NPar B} (hP : Tendsto P₂ l (𝓝 (ZSp.par v₀))) (hϑ : ∀ᶠ i in l, ∀ z, ∃ j : ℤ, ((P₂ i).1 z).2.2.2 = ((C.P i).1 z).2.2.2 + j)
    (hpar : ∀ᶠ i in l, ∀ z : IfacePair B, parGl (perOf B z.1.1) (C.rr z i, (P₂ i).1 z) = parGl (perOf B z.1.1) (C.rr z i, (C.P i).1 z))
    {hi : ι → ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0} (hi_lim : ∀ z, Tendsto (fun i => hi i z) l (𝓝 (ifaceH 𝓕.𝔅 L hB z v₀)))
    (hif : ∀ᶠ i in l, ∀ z : IfacePair B, IsIfaceVal β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (C.rr z i) ((P₂ i).1 z) (hi i z)
      (fun ζ => 𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.1).symm ζ)) (fun ζ => 𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.2).symm ζ)))
    {hf : ι → ∀ z : FreePunct B, (frSc N δ B z.1) 0} (hf_lim : ∀ z, Tendsto (fun i => hf i z) l (𝓝 (freeH 𝓕.𝔅 L hB z v₀)))
    (hfr : ∀ᶠ i in l, ∀ z : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1) p) = frStd L z.1 ((P₂ i).2 z) p + halfP (hf i z) (upP p)) :
    ∃ C₂ : FamConv 𝓕 L β v₀ l cs, ∀ᶠ i in l, gluePar (C₂.pp i).1 = gluePar (C.pp i).1 ∧ ∀ hb₀ : (𝓕.gluedData (C.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (C₂.pp i) (C₂.a' i) (C₂.u' i)).IsBuilding 3 (δ.δ 0).δ)
      (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕.prP (C₂.pp i) y) = 𝓕.prP (C.pp i) y := by
  classical
  let Ok : ι → Prop := fun i => (∀ z, ∃ j : ℤ, ((P₂ i).1 z).2.2.2 = ((C.P i).1 z).2.2.2 + j) ∧ ∀ z : IfacePair B, parGl (perOf B z.1.1) (C.rr z i, (P₂ i).1 z) = parGl (perOf B z.1.1) (C.rr z i, (C.P i).1 z)
  have hok : ∀ᶠ i in l, Ok i := hϑ.and hpar
  let P₃ : ι → NPar B := fun i => if Ok i then P₂ i else C.P i
  have h3 : ∀ i, Ok i → P₃ i = P₂ i := fun i h => if_pos h
  have h3' : ∀ i, (∀ z, ∃ j : ℤ, ((P₃ i).1 z).2.2.2 = ((C.P i).1 z).2.2.2 + j) ∧ ∀ z : IfacePair B, parGl (perOf B z.1.1) (C.r i (ifaceIdx hB z), (C.P i).1 z) = parGl (perOf B z.1.1) (C.r i (ifaceIdx hB z), (P₃ i).1 z) := fun i => by
    by_cases h : Ok i
    · rw [h3 i h]; exact ⟨h.1, fun z => (h.2 z).symm⟩
    · rw [show P₃ i = C.P i from if_neg h]; exact ⟨fun z => ⟨0, by simp⟩, fun z => rfl⟩
  have hP₃ : Tendsto P₃ l (𝓝 (ZSp.par v₀)) := hP.congr' (hok.mono fun i h => (h3 i h).symm)
  let p₃ : ι → (𝓕.PSp N hB) 0 := fun i => 𝓕.parPt (C.r i) (C.a i) (P₃ i) (C.v i)
  have e2 : ∀ i, gluePar (C.pp i).1 = gluePar (p₃ i).1 := fun i => (BuildingFamily.par_congr (h3' i).2).1
  have e3 : ∀ i, 𝓕.parO (C.pp i) = 𝓕.parO (p₃ i) := fun i => (BuildingFamily.par_congr (h3' i).2).2
  have e4 : ∀ i, angleOf δ 𝓕.𝔅 hB (C.pp i).1.2.2 = angleOf δ 𝓕.𝔅 hB (p₃ i).1.2.2 := fun i => (angleOf_congr_int (h3' i).1).symm
  have tr := fun i => MultiDisks.exists_transport 𝓕.𝔅.𝒟 (e2 i) (funext fun c => by rw [e3]) (𝓕.agrees_parO (C.pp i)) (𝓕.agrees_parO (p₃ i)) (a₂ i) (u₂ i)
  choose a₃ u₃ tr using tr
  have hr : ∀ i y, 𝓕.readMap (δ := δ) (hB := hB) L (p₃ i) (a₃ i) (u₃ i) y = 𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) y := fun i y =>
    Prod.ext (congrArg (· - _) (tr i y).1) (congrArg L.emb (tr i y).2)
  have hG := C.eventually_goodDom (T := ∅) (.of_forall fun _ _ _ h => h.elim)
  have hlen := C.eventually_pairGl 2
  -- the discs at the nodal points of the floors
  have hnode : ∀ (e : FloorNode B) (b : Bool) (p : ℝ × ℝ), 0 ≤ p.1 → ∀ z ∈ B.punct, (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inr e, b))) p ∉ (𝓕.𝔅.chart z).symm '' closedBall 0 (Real.exp (-2 * Real.pi * 2)) := fun e b p hp z hz h => by
    have hne : pairPt (B := B) (.inr e, b) ≠ z := fun h1 => pairPt_node_notMem e b (h1 ▸ hz)
    refine Set.disjoint_left.1 (𝓕.𝔅.disjoint_disc (pairPt_mem _) (.inl hz) hne) (polar_mem_disc _ hp) (image_mono (closedBall_subset_closedBall ?_) h)
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have giso : ∀ᶠ i in l, ∀ hb₀ : (𝓕.gluedData (C.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (p₃ i) (a₃ i) (u₃ i)).IsBuilding 3 (δ.δ 0).δ)
      (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕.prP (p₃ i) y) = 𝓕.prP (C.pp i) y := by
    filter_upwards [hG] with i G hb₀
    have ha : (withAngles δ B 𝓕.𝔅 hB (p₃ i).1.2.2).Admissible (gluePar (p₃ i).1) (p₃ i).1.1 := by
      have h : ({ B with angle := angleOf δ 𝓕.𝔅 hB (C.pp i).1.2.2 } : BuildingData H (NodedSurface.sigma Y)).Admissible (gluePar (C.pp i).1) (C.pp i).1.1 := admissible_withAngles (𝔅 := 𝓕.𝔅) G.dom
      rw [e4 i, e2 i] at h
      exact h
    exact BuildingData.exists_glueIso_proj (fun o => ((δ.δ 0).pos o).le) B (e4 i).symm (isShape_withAngles 𝓕.𝔅 (p₃ i).1.2.2) 𝓕.𝔅.𝒟 (e2 i).symm (rfl : (p₃ i).1.1 = (C.pp i).1.1)
      ha (𝓕.𝔅.free_subset_core _) (funext fun c => by rw [e3]) (𝓕.agrees_parO (p₃ i)) (𝓕.agrees_parO (C.pp i)) (a := a₃ i) (u := u₃ i) (a' := a₂ i) (u' := u₂ i)
      (fun q _ _ => tr i q) hb₀
  refine ⟨{ r := C.r, a := C.a, P := P₃, v := C.v, r_nonneg := C.r_nonneg, r_lim := C.r_lim, a_lim := C.a_lim, P_lim := hP₃, v_lim := C.v_lim
            a' := a₃, u' := u₃, iso := ?_, core := C.core, core₀ := C.core₀, core_lim := C.core_lim, core_eq := ?_, core₀_eq := C.core₀_eq
            hi := hi, hi_lim := hi_lim, iface := ?_, hn := C.hn, hn_lim := C.hn_lim, node := ?_, node_zero := ?_, hf := hf, hf_lim := hf_lim, free := ?_ }, giso.mono fun i h => ⟨(e2 i).symm, h⟩⟩
  · filter_upwards [hiso, giso] with i ⟨hb₀, ⟨Φ⟩⟩ h
    obtain ⟨hb, Ψ, -⟩ := h hb₀
    exact ⟨hb, ⟨Ψ.trans Φ⟩⟩
  · filter_upwards [C.core_eq, hsame, hG] with i h1 h2 G y hy
    refine (h1 y hy).trans (((h2 y ?_ fun z hz h => hy ?_)).symm.trans (hr i y).symm)
    · refine coreSet_subset_dom G.dom (T := ∅) zero_le_two (fun j hj => G.len j hj) ⟨notMem_empty _, fun x hx hx' => hy ?_⟩
      exact mem_iUnion₂.2 ⟨x, (endSystem δ hB).finite_pts.mem_toFinset.2 hx, image_mono ball_subset_closedBall hx'⟩
    · exact mem_iUnion₂.2 ⟨z, (endSystem δ hB).finite_pts.mem_toFinset.2 ((mem_pts_iff hB).2 (.inl hz)), h⟩
  · filter_upwards [hif, hok] with i h1 h2 z
    have h4 := h1 z
    rw [← h3 i h2] at h4
    exact ⟨fun h p hp => ⟨(hr i _).trans (h4.zero h p hp).1, (hr i _).trans (h4.zero h p hp).2⟩, fun h p hp hp' => (hr i _).trans (h4.neck h p hp hp'),
      fun h p hp hp' => (hr i _).trans ((h4.rev h p hp hp').trans (congrArg (tShift _) (hr i _).symm))⟩
  · filter_upwards [C.node, hsame, hG] with i h1 h2 G e p hp hp'
    have hd : ∀ b, (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (B := B) (.inr e, b))) p ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) := fun b => by
      by_cases h0 : C.a i e = 0
      · refine MultiDisks.core_subset_dom ((offGlued_iff G.dom).1 fun j hj b' h => ?_)
        by_cases e' : ((.inr e : IfacePair B ⊕ FloorNode B), b) = (j, b')
        · exact hj ((Prod.mk_inj.1 e').1 ▸ h0)
        · exact Set.disjoint_left.1 (disc_disjoint 𝓕.𝔅 hB e') (polar_mem_disc _ hp) h
      · exact polar_mem_dom G.dom (j := .inr e) h0 hp (hp' h0)
    obtain ⟨h5, h6⟩ := h1 e p hp hp'
    exact ⟨(hr i _).trans ((h2 _ (hd false) (hnode e false p hp)).trans h5), (hr i _).trans ((h2 _ (hd true) (hnode e true p hp)).trans h6)⟩
  · filter_upwards [C.node_zero, hsame, hG] with i h1 h2 G e h0
    obtain ⟨h5, h6⟩ := h1 e h0
    have hd : ∀ b, pairPt (B := B) (.inr e, b) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) := fun b => by
      refine MultiDisks.core_subset_dom ((offGlued_iff G.dom).1 fun j hj b' h => ?_)
      by_cases e' : ((.inr e : IfacePair B ⊕ FloorNode B), b) = (j, b')
      · exact hj ((Prod.mk_inj.1 e').1 ▸ h0)
      · exact Set.disjoint_left.1 (disc_disjoint 𝓕.𝔅 hB e') (𝓕.𝔅.mem_disc (pairPt_mem _)) h
    have hn : ∀ b, ∀ z ∈ B.punct, pairPt (B := B) (.inr e, b) ∉ (𝓕.𝔅.chart z).symm '' closedBall 0 (Real.exp (-2 * Real.pi * 2)) := fun b z hz h => by
      have hne : pairPt (B := B) (.inr e, b) ≠ z := fun h1 => pairPt_node_notMem e b (h1 ▸ hz)
      exact Set.disjoint_left.1 (𝓕.𝔅.disjoint_disc (pairPt_mem _) (.inl hz) hne) (𝓕.𝔅.mem_disc (pairPt_mem _)) (image_mono (closedBall_subset_closedBall (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))) h)
    have k1 := h2 (nodeL e) (hd false) (hn false)
    have k2 := h2 (nodeR e) (hd true) (hn true)
    have k3 := hr i (nodeL e)
    have k4 := hr i (nodeR e)
    have k5 := k3.trans (k1.trans h5)
    have k6 := k4.trans (k2.trans h6)
    exact ⟨k5, k6⟩
  · filter_upwards [hfr, hok] with i h1 h2 z p hp
    have k1 := h1 z p hp
    have k2 := hr i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1) p)
    have k3 : frStd L z.1 ((P₂ i).2 z) p = frStd L z.1 ((P₃ i).2 z) p := congrArg (fun P : NPar B => frStd L z.1 (P.2 z) p) (h3 i h2).symm
    rw [k3] at k1
    exact k2.trans k1

/-- **`FamConv.exists_params` with the isomorphisms**: they map `[y]` to `[y]`. -/
theorem exists_params_proj (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) : ∃ p : ι → (𝓕.PSp N hB) 0, Tendsto p l (𝓝 (𝓕.pZero N hB v₀)) ∧ ∀ᶠ i in l, (∀ m, 0 ≤ (p i).1.1 m) ∧
    ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).2 ∈ range L.emb) ∧
      gluePar (p i).1 = gluePar (C.pp i).1 ∧ ∀ hb₀ : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).IsBuilding 3 (δ.δ 0).δ, ∃ Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩, ∀ y, Θ.φ.φ (𝓕.prP (p i) y) = 𝓕.prP (C.pp i) y := by
  obtain ⟨V, hV, hA⟩ := exists_assembled_tendsto (𝔅 := 𝓕.𝔅) (L := L) (hB := hB) v₀ C.core_lim C.core_eq C.core₀_eq C.P_lim C.hi_lim C.hn_lim C.hf_lim
  let p : ι → (𝓕.PSp N hB) 0 := fun i => ((C.r i, C.a i, V i), C.v i)
  have hp : Tendsto p l (𝓝 (𝓕.pZero N hB v₀)) := (C.r_lim.prodMk_nhds (C.a_lim.prodMk_nhds hV)).prodMk_nhds C.v_lim
  have hg : ∀ᶠ i in l, (p i).1 ∈ glueOpen hB := hp.eventually (((isOpen_glueOpen hB).preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1)
  refine ⟨p, hp, ?_⟩
  filter_upwards [hg, hA, C.iface, C.node, C.node_zero, C.free, C.r_nonneg, C.iso] with i h1 h2 h3 h4 h5 h6 hr0 ⟨hbi, ⟨Ψ⟩⟩
  have hx : (p i).1 ∈ glueDom hB := ⟨h1, hr0⟩
  have hpar : ZSp.par (V i) = C.P i := h2.par
  obtain ⟨-, -, key⟩ := h2.glueAt_eq (x := (p i).1) hβ hx h3 h4 h5 h6
  have key := key _ (𝓕.agrees_parO (p i))
  -- the parameters are the same
  let p' : (𝓕.PSp N hB) 0 := 𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)
  have eP : ∀ z, ifPar hB z (p i).1.2.2 = ifPar hB z p'.1.2.2 := fun z => congrFun (congrArg Prod.fst hpar) z
  have e1 : ∀ e, glPar (p i).1 e = glPar p'.1 e := fun e => by
    unfold glPar
    split_ifs with h h'
    · rw [eP]; rfl
    · rfl
    · rfl
  have e2 : gluePar (p i).1 = gluePar p'.1 := funext fun c => Subtype.ext (funext fun e => by simp only [gluePar, e1])
  have e3 : 𝓕.parO (p i) = 𝓕.parO p' := funext fun c => by
    have h7 : 𝓕.famPar (p i) c = 𝓕.famPar p' c := Prod.ext (funext fun e => e1 _) rfl
    unfold BuildingFamily.parO; rw [h7]
  have e4 : angleOf δ 𝓕.𝔅 hB (p i).1.2.2 = angleOf δ 𝓕.𝔅 hB p'.1.2.2 := funext fun z => funext fun z' => Set.ext fun w => by
    rw [mem_angleOf, mem_angleOf]
    exact exists_congr fun h => by rw [show (ZSp.par (p i).1.2.2).1 ⟨(z, z'), h⟩ = (ZSp.par p'.1.2.2).1 ⟨(z, z'), h⟩ from eP _]
  -- the values
  have val : ∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p i).1), q ∉ B.punct →
      glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (p i).1) (𝓕.agrees_parO (p i)) q) =
        (C.a' i (𝓕.prP p' q), L.emb (C.u' i (𝓕.prP p' q))) := fun q hq hqp => by
    refine (key q hq hqp).trans (Prod.ext ?_ rfl)
    exact sub_add_cancel _ _
  have hiso := fun hb₀ : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).IsBuilding 3 (δ.δ 0).δ => BuildingData.exists_glueIso_proj (fun o => ((δ.δ 0).pos o).le) B e4 (isShape_withAngles 𝓕.𝔅 _) 𝓕.𝔅.𝒟 e2 (rfl : (p i).1.1 = p'.1.1) (admissible_withAngles hx)
    (𝓕.𝔅.free_subset_core _) (funext fun c => by rw [e3]) (𝓕.agrees_parO (p i)) (𝓕.agrees_parO p')
    (a := fun ζ => (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).1) (u := glueQ β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1) (a' := C.a' i) (u' := C.u' i)
    (fun q hq hqp => ⟨congrArg Prod.fst (val q hq hqp), glueQ_eq _ (congrArg Prod.snd (val q hq hqp))⟩) hb₀
  obtain ⟨hb, -⟩ := hiso hbi
  refine ⟨hr0, hb, fun ζ hζ => ?_, e2, fun hb₀ => (hiso hb₀).choose_spec⟩
  obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep (𝓕.agrees_parO (p i)) ζ
  rw [val q hq fun h => hζ ((glueBuilding_punct (𝓕.agrees_parO (p i)) hx).ge ⟨q, ⟨h, hq⟩, rfl⟩)]
  exact mem_range_self _

end FamConv

end SFT
