import SFT.Building.InterleaveRetarget

/-!
# Convergent buildings with other heights of the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 8 and 10.

The parameter `r_m` of an interface and the constants `c^x`, `c^y` at its pairs are not determined by the glued building: only `(φ(r_m) + c^y - c^x) / T` is the length of the neck. If the floors of the
limit are read with heights which differ from the given ones by `e_j → 0`, the parameters `r_m` may be replaced by parameters `ρ_m` with `φ(ρ_m) = φ(r_m) + e_m - e_{m+1}`.

* **`FamConv.reshift`**: if all interfaces are glued, a sequence which converges with the parameters `r` converges also with the parameters `ρ`; the domains are the same, and the maps, read on the floor `j`, change by `e_j`.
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

/-! ## 1. One interface -/

section Iface

variable {N : ℕ} {β : ℝ → ℝ} {o : WOrbitRN N} {γ₀ : S1 → RN N}

/-- The constants `c^x`, `c^y` changed by `a`, `b`. -/
def W4.lift (P : W4) (a b : ℝ) : W4 := (P.1 + a, P.2.1 + b, P.2.2)

lemma parGl_lift {T r ρ a b : ℝ} (hT : 0 < T) (P : W4) (hr : 0 < r) (hρ : 0 < ρ) (hd : (r, P.2.1 - P.1) ∈ rhoDomain T) (h : b - a = expProfile r - expProfile ρ) : parGl T (ρ, W4.lift P a b) = parGl T (r, P) := by
  have e : orbitRho T ρ (P.2.1 + b - (P.1 + a)) = orbitRho T r (P.2.1 - P.1) :=
    ((eq_orbitRho hT hρ (orbitRho_pos hr hd) ((orbitRho_spec hT hr hd).trans (by linarith))).2).symm
  simp only [parGl, orbitGluing, W4.lift]
  rw [e]

lemma ifX_lift (P : W4) (h : (WeightedOrbit.sc o) 0) (a b : ℝ) (p : ℝ × ℝ) : ifX o γ₀ (W4.lift P a b) h p = tShift a (ifX o γ₀ P h p) := by
  refine Prod.ext ?_ rfl
  simp only [ifX, stdEnd, W4.lift, tShift, Prod.fst_add]; ring

lemma ifY_lift (P : W4) (h : (WeightedOrbit.sc o) 0) (a b : ℝ) (p : ℝ × ℝ) : ifY o γ₀ (W4.lift P a b) h p = tShift b (ifY o γ₀ P h p) := by
  refine Prod.ext ?_ rfl
  simp only [ifY, stdEnd, W4.lift, tShift, Prod.fst_add]; ring

/-- **The coordinates of a glued neck for other heights.** -/
theorem IsIfaceVal.lift (hβ : IsCutoff β) {r ρ a b : ℝ} {P : W4} {h : (WeightedOrbit.sc o) 0} {vx vy : ℂ → Tgt N} (H : IsIfaceVal β o γ₀ r P h vx vy) (hr : 0 < r) (hρ : 0 < ρ) (hd : (r, P.2.1 - P.1) ∈ rhoDomain o.T) (he : b - a = expProfile r - expProfile ρ) :
    IsIfaceVal β o γ₀ ρ (W4.lift P a b) h (fun ζ => tShift a (vx ζ)) fun ζ => tShift b (vy ζ) := by
  have e1 := parGl_lift o.T_pos P hr hρ hd he
  refine ⟨fun h0 => absurd h0 hρ.ne', fun _ p hp hp' => ?_, fun _ p hp hp' => ?_⟩
  · rw [e1] at hp'
    rw [H.neck hr p hp hp', ifNeck, ifNeck, e1, ifX_lift, ifY_lift, tShift_tShift, show expProfile ρ + b = a + expProfile r by linarith, ← tShift_tShift]
    have s1 := hβ.symm (p.1 - glLength (parGl o.T (r, P)) / 2)
    refine Prod.ext ?_ (by simp only [tShift, Prod.snd_add, Prod.smul_snd])
    simp only [tShift, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-a) * s1
  · rw [e1] at hp' ⊢
    rw [H.rev hr p hp hp', tShift_tShift, tShift_tShift]
    congr 1; linarith

end Iface

/-! ## 2. The whole building -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {P₀ F₀ : Set (NodedSurface.sigma Y).S}

/-- **Constants on the floors, as elements of the space of maps**: there is a linear operator from the constants `e_j` to maps which are `(e_j, 0)` on the floor `j` off the discs `{s ≥ 2}`. -/
theorem exists_floorConst (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) : ∃ T : (Fin (B.top + 1) → ℝ) → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0, Continuous T ∧ T 0 = 0 ∧
    ∀ e, ∀ y ∉ deep 𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (T e) = (e (flo hB y), 0) := by
  let c : (NodedSurface.sigma Y).S → (Fin (B.top + 1) → ℝ) →L[ℝ] Tgt N := fun y => (1 - ptsCut 𝔅 hB 2 y) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (B.top + 1) => ℝ) (flo hB y)).prod 0
  have hc : ∀ e y, c y e = ((1 - ptsCut 𝔅 hB 2 y) * e (flo hB y), 0) := fun e y => Prod.ext (by simp [c]) (by simp [c])
  have hflo : IsLocallyConstant fun y => flo hB y := by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun y => ((IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const y).mono fun z hz => Fin.ext hz
  have hz : ∀ x ∈ (endSystem δ hB).pts, ∀ᶠ y in 𝓝 x, c y = 0 := fun x hx => by
    have h1 := 𝔅.isDisk hB hx
    have h2 : (𝔅.chart x).symm '' ball 0 (Real.exp (-2 * Real.pi * 3)) ∈ 𝓝 x := by
      have h3 : (0 : ℂ) ∈ (𝔅.chart x).target := h1.hol.2.1 ▸ (𝔅.chart x).map_source h1.hol.1
      have h4 := (𝔅.chart x).symm.image_mem_nhds h3 (ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * 3)))
      rwa [show (𝔅.chart x).symm 0 = x by rw [← h1.hol.2.1]; exact (𝔅.chart x).left_inv h1.hol.1] at h4
    filter_upwards [h2] with y hy
    have h3 : y ∈ deep 𝔅 hB (2 + 1) := by
      refine mem_iUnion₂.2 ⟨x, (endSystem δ hB).finite_pts.mem_toFinset.2 hx, ?_⟩
      rw [show (2 : ℝ) + 1 = 3 by norm_num]; exact image_mono ball_subset_closedBall hy
    refine ContinuousLinearMap.ext fun e => ?_
    rw [hc, ptsCut_deep 𝔅 hB (by norm_num) h3, sub_self, zero_mul]; rfl
  have k1 : ∀ e, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Tgt N) ∞ fun y => c y e := fun e => by
    have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => (1 - ptsCut 𝔅 hB 2 y) * e (flo hB y) := fun y => by
      have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => (1 - ptsCut 𝔅 hB 2 z) * e (flo hB y)) y := (contMDiffAt_const.sub (contMDiff_ptsCut 𝔅 hB (by norm_num) y)).mul contMDiffAt_const
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 hflo y] with z hz
      rw [hz]
    exact (h1.prodMk_space contMDiff_const).congr fun y => hc e y
  have k2 : ∀ x ∈ (endSystem δ hB).pts, ∀ᶠ y in 𝓝 x, c y = c x := fun x hx => by
    rw [(hz x hx).self_of_nhds]; exact hz x hx
  have k3 : ∀ x y, s(x, y) ∈ (endSystem δ hB).D → c x = c y := fun x y hxy => by
    rw [(hz x (.inr ⟨_, hxy, Sym2.mem_mk_left _ _⟩)).self_of_nhds, (hz y (.inr ⟨_, hxy, Sym2.mem_mk_right _ _⟩)).self_of_nhds]
  obtain ⟨T, hT⟩ := exists_constOp (endSystem δ hB) (F := Tgt N) (ℓ := 3) (by norm_num) c k1 k2 (fun x hx => (hz x (.inl hx)).self_of_nhds) k3
  refine ⟨fun e => T 0 e, (T 0).continuous, map_zero _, fun e y hy => ?_⟩
  rw [hT, hc, ptsCut_of_notMem 𝔅 hB hy, sub_zero, one_mul]

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- The heights of the floors of a building all of whose interfaces are glued. -/
lemma gluedShift_diff {m : ℕ} {r ρ : Fin m → ℝ} {e : Fin (m + 1) → ℝ} (hr : ∀ j, r j ≠ 0) (hρ : ∀ j, ρ j ≠ 0) (h : ∀ j : Fin m, e j.succ - e j.castSucc = expProfile (r j) - expProfile (ρ j)) (j : Fin (m + 1)) :
    gluedShift r j - gluedShift ρ j = e j - e 0 := by
  induction j using Fin.induction with
  | zero => rw [gluedShift_zero, gluedShift_zero]; ring
  | succ j ih =>
    rw [(gluedShift_succ (r := r) j).2 (hr j), (gluedShift_succ (r := ρ) j).2 (hρ j)]
    linarith [h j]

/-- **Convergence with other heights of the floors.** All interfaces of the buildings are glued. The parameters `ρ` belong to the heights which differ by `e` from those of `r`. -/
theorem reshift (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) (hr0 : ∀ᶠ i in l, ∀ m, C.r i m ≠ 0) {ρ : ι → Fin B.top → ℝ} (hρ : ∀ᶠ i in l, ∀ m, 0 < ρ i m) (hρ_lim : Tendsto ρ l (𝓝 0))
    {e : ι → Fin (B.top + 1) → ℝ} (he : Tendsto e l (𝓝 0)) (h : ∀ᶠ i in l, ∀ m : Fin B.top, e i m.succ - e i m.castSucc = expProfile (C.r i m) - expProfile (ρ i m)) :
    ∃ C₂ : FamConv 𝓕 L β v₀ l αs, (∀ᶠ i in l, C₂.r i = ρ i) ∧ (∀ i, C₂.a i = C.a i ∧ C₂.v i = C.v i) ∧ (∀ᶠ i in l, gluePar (C₂.pp i).1 = gluePar (C.pp i).1) ∧ (∀ᶠ i in l, ∀ y, C₂.rd i y = tShift (e i (flo hB y)) (C.rd i y)) ∧
      ∀ᶠ i in l, ∀ hb₀ : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (C₂.pp i) (C₂.a' i) (C₂.u' i)).IsBuilding 3 (δ.δ 0).δ) (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩),
        ∀ y, Θ.φ.φ (𝓕.prP (C₂.pp i) y) = 𝓕.prP (C.pp i) y := by
  classical
  let _ := hB.fintypeFree
  obtain ⟨T, T1, T2, T3⟩ := exists_floorConst 𝓕.𝔅 hB N
  have hej : ∀ j, Tendsto (fun i => e i j) l (𝓝 0) := fun j => tendsto_pi_nhds.1 he j
  have hrd : ∀ᶠ i in l, ∀ y, C.rdH i (ρ i) (fun ζ => C.a' i ζ + e i 0) (C.u' i) y = tShift (e i (flo hB y)) (C.rd i y) := by
    filter_upwards [hr0, hρ, h] with i h1 h2 h3 y
    refine Prod.ext ?_ rfl
    have h4 := gluedShift_diff h1 (fun m => (h2 m).ne') h3 (flo hB y)
    change C.a' i _ + e i 0 - gluedShift (ρ i) (flo hB y) = C.a' i _ - gluedShift (C.r i) (flo hB y) + e i (flo hB y)
    linarith
  let P₂ : ι → NPar B := fun i => (fun z => W4.lift ((C.P i).1 z) (e i (flo hB z.1.1)) (e i (flo hB z.1.2)), fun z => (((C.P i).2 z).1 + e i (flo hB z.1), ((C.P i).2 z).2))
  have hP₂ : Tendsto P₂ l (𝓝 (ZSp.par v₀)) := by
    have h1 := C.P_lim
    refine (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun z => ?_) (tendsto_pi_nhds.2 fun z => ?_) : Tendsto P₂ l (𝓝 ((ZSp.par v₀).1, (ZSp.par v₀).2)))
    · have h2 : Tendsto (fun i => (C.P i).1 z) l (𝓝 ((ZSp.par v₀).1 z)) := (((continuous_apply z).comp continuous_fst).tendsto _).comp h1
      have h3 := ((continuous_fst.tendsto _).comp h2).add (hej (flo hB z.1.1))
      have h4 := (((continuous_fst.comp continuous_snd).tendsto _).comp h2).add (hej (flo hB z.1.2))
      have h5 := ((continuous_snd.comp continuous_snd).tendsto _).comp h2
      rw [add_zero] at h3 h4
      exact h3.prodMk_nhds (h4.prodMk_nhds h5)
    · have h2 : Tendsto (fun i => (C.P i).2 z) l (𝓝 ((ZSp.par v₀).2 z)) := (((continuous_apply z).comp continuous_snd).tendsto _).comp h1
      have h3 := ((continuous_fst.tendsto _).comp h2).add (hej (flo hB z.1))
      rw [add_zero] at h3
      exact h3.prodMk_nhds ((continuous_snd.tendsto _).comp h2)
  have hfl : ∀ z : IfacePair B, flo hB z.1.1 = (ifaceIdx hB z).castSucc ∧ flo hB z.1.2 = (ifaceIdx hB z).succ := fun z => ⟨Fin.ext rfl, Fin.ext z.2.2⟩
  have hdom : ∀ᶠ i in l, ∀ z : IfacePair B, (C.r i (ifaceIdx hB z), ((C.P i).1 z).2.1 - ((C.P i).1 z).1) ∈ rhoDomain (perOf B z.1.1) := eventually_all.2 fun z =>
    (eventually_neck (ifaceOrb δ L hB z) (((continuous_apply (ifaceIdx hB z)).tendsto _).comp C.r_lim) ((((continuous_apply z).comp continuous_fst).tendsto _).comp C.P_lim) 0).mono fun i hi => hi.1
  have hrp : ∀ᶠ i in l, ∀ m, 0 < C.r i m := by
    filter_upwards [hr0, C.r_nonneg] with i h1 h2 m using (h2 m).lt_of_ne' (h1 m)
  have hdiff : ∀ᶠ i in l, ∀ z : IfacePair B, e i (flo hB z.1.2) - e i (flo hB z.1.1) = expProfile (C.r i (ifaceIdx hB z)) - expProfile (ρ i (ifaceIdx hB z)) := by
    filter_upwards [h] with i h1 z
    rw [(hfl z).1, (hfl z).2]; exact h1 _
  -- the nodal pairs
  have hnf : ∀ e' : FloorNode B, flo hB (nodeR e') = flo hB (nodeL e') := fun e' => Fin.ext (notMem_punct_of_node hB (node_mem e') (nodeL_notMem e')).2.symm
  have hpol : ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ p : ℝ × ℝ, 0 ≤ p.1 → flo hB ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) p) = flo hB x := fun x hx p hp => Fin.ext (hB.floor_const.apply_eq_of_isPreconnected ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
    ((𝓕.𝔅.chart x).continuousOn_symm.mono (𝓕.𝔅.isHolChart hx).2)) (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by
      rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))) (𝓕.𝔅.mem_disc hx))
  have hpL : ∀ (e' : FloorNode B) (p : ℝ × ℝ), 0 ≤ p.1 → flo hB ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (nodeL e')) p) = flo hB (nodeL e') := fun e' p hp => hpol _ (pairPt_mem (.inr e', false)) p hp
  have hpR : ∀ (e' : FloorNode B) (p : ℝ × ℝ), 0 ≤ p.1 → flo hB ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (nodeR e')) p) = flo hB (nodeL e') := fun e' p hp => (hpol _ (pairPt_mem (.inr e', true)) p hp).trans (hnf e')
  have low_add : ∀ (a : ℂ) (b : Tgt N) (h : (orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0) (p : ℝ × ℝ) (t : ℝ), nodeLow β a (tShift t b) h p = tShift t (nodeLow β a b h p) ∧ nodeUp β a (tShift t b) h p = tShift t (nodeUp β a b h p) := fun a b h p t => by
    have k : ∀ q, nodeZ β a (tShift t b) h q = tShift t (nodeZ β a b h q) := fun q => by rw [nodeZ_eq hβ, nodeZ_eq hβ, tShift_add_right]
    unfold nodeLow nodeUp
    split_ifs with h0
    · exact ⟨(tShift_add_right t b _).symm, (tShift_add_right t b _).symm⟩
    · exact ⟨k _, k _⟩
  refine Exists.elim (C.retargetPar (cs := αs) (r₂ := ρ) (fun i ζ => C.a' i ζ + e i 0) C.u' (hρ.mono fun i h m => (h m).le) hρ_lim
    (by filter_upwards [hr0, hρ] with i h1 h2 m using iff_of_false (h2 m).ne' (h1 m)) ?_ (core := fun i => C.core i + T (e i)) (core₀ := C.core₀) ?_ ?_ C.core₀_eq
    (hn := fun i e' => (tShift (e i (flo hB (nodeL e'))) (C.hn i e').1, (C.hn i e').2)) ?_ ?_ ?_ hP₂ (.of_forall fun i z => ⟨0, by simp [P₂, W4.lift]⟩) ?_ C.hi_lim ?_ C.hf_lim ?_) fun C₂ ⟨h1, h2, h3, h4⟩ => ?_
  · filter_upwards [C.iso] with i ⟨hb, ⟨Φ⟩⟩
    have hr : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).Rel (𝓕.gluedData (C.pp i) (fun ζ => C.a' i ζ + e i 0) (C.u' i)) := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => e i 0, fun _ _ => rfl⟩
    have hb' := hb.congr (fun o => ((δ.δ 0).pos o).le) hr rfl rfl
    have Ψ : Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb⟩ := Building.Iso.ofRel (NodedSurface.Iso.refl _) (by rw [BuildingData.pull_refl]; exact hr.symm)
    exact ⟨hb', ⟨Ψ.trans Φ⟩⟩
  · have h1 := (T1.tendsto 0).comp he
    rw [T2] at h1
    simpa using C.core_lim.add h1
  · filter_upwards [C.core_eq, hrd] with i h1 h2 y hy
    rw [map_add, h1 y hy, T3 _ y hy, h2 y]
    exact Prod.ext rfl (add_zero _)
  · intro e'
    have h1 := C.hn_lim e'
    have h2 := (((continuous_fst.comp continuous_fst).tendsto _).comp h1).add (hej (flo hB (nodeL e')))
    rw [add_zero] at h2
    exact (h2.prodMk_nhds (((continuous_snd.comp continuous_fst).tendsto _).comp h1)).prodMk_nhds ((continuous_snd.tendsto _).comp h1)
  · filter_upwards [C.node, hrd] with i h1 h2 e' p hp hp'
    obtain ⟨h3, h4⟩ := h1 e' p hp hp'
    rw [h2, h2, hpL e' p hp, hpR e' p hp, (low_add _ _ _ _ _).1, (low_add _ _ _ _ _).2]
    exact ⟨congrArg _ h3, congrArg _ h4⟩
  · filter_upwards [C.node_zero, hrd] with i h1 h2 e' h0
    obtain ⟨h3, h4⟩ := h1 e' h0
    rw [h2, h2, hnf]
    exact ⟨congrArg _ h3, congrArg _ h4⟩
  · filter_upwards [hrp, hρ, hdom, hdiff] with i h1 h2 h3 h4 z
    exact parGl_lift (perOf_pos (B := B) z.1.1) _ (h1 _) (h2 _) (h3 z) (h4 z)
  · filter_upwards [C.iface, hrp, hρ, hdom, hdiff, hrd] with i h0 h1 h2 h3 h4 h5 z
    have h6 := (h0 z).lift hβ (h1 _) (h2 _) (h3 z) (h4 z)
    have a1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → C.rdH i (ρ i) (fun ζ => C.a' i ζ + e i 0) (C.u' i) ((𝓕.𝔅.chart z.1.1).symm (expPolar p)) = tShift (e i (flo hB z.1.1)) (C.rd i ((𝓕.𝔅.chart z.1.1).symm (expPolar p))) := fun p hp => by
      rw [h5]; exact congrArg (fun j => tShift (e i j) _) (hpol _ (pairPt_mem (.inl z, false)) p hp)
    have a2 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → C.rdH i (ρ i) (fun ζ => C.a' i ζ + e i 0) (C.u' i) ((𝓕.𝔅.chart z.1.2).symm (expPolar p)) = tShift (e i (flo hB z.1.2)) (C.rd i ((𝓕.𝔅.chart z.1.2).symm (expPolar p))) := fun p hp => by
      rw [h5]; exact congrArg (fun j => tShift (e i j) _) (hpol _ (pairPt_mem (.inl z, true)) p hp)
    refine ⟨fun h => absurd h (h2 _).ne', fun h p hp hp' => (a1 p hp).trans (h6.neck h p hp hp'), fun h p hp hp' => ?_⟩
    refine (a1 p hp.le).trans ((h6.rev h p hp hp').trans (congrArg _ (a2 _ ?_).symm))
    exact (sub_pos.2 hp').le
  · filter_upwards [C.free, hrd] with i h1 h2 z p hp
    rw [h2, hpol _ (.inl (z.2.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h))) p hp]
    refine (congrArg _ (h1 z p hp)).trans (Prod.ext ?_ rfl)
    simp only [tShift, frStd, stdEnd, P₂, Prod.fst_add]; ring
  · refine ⟨C₂, h1, h2, h4.mono fun i h => h.1, ?_, ?_⟩
    · filter_upwards [h3, hrd] with i h5 h6 y using (h5.2 y).trans (h6 y)
    · filter_upwards [h4] with i h hb
      have hr : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).Rel (𝓕.gluedData (C.pp i) (fun ζ => C.a' i ζ + e i 0) (C.u' i)) := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => e i 0, fun _ _ => rfl⟩
      have hb' := hb.congr (fun o => ((δ.δ 0).pos o).le) hr rfl rfl
      obtain ⟨hb₂, Θ, hΘ⟩ := h.2 hb'
      let Ψ : Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb⟩ := Building.Iso.ofRel (NodedSurface.Iso.refl _) (by rw [BuildingData.pull_refl]; exact hr.symm)
      exact ⟨hb₂, Θ.trans Ψ, hΘ⟩

end FamConv

end SFT
