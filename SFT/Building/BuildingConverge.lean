import SFT.Building.BuildingTheorem
import SFT.Building.MapAssembly
import SFT.Building.TransitionMember

/-!
# Convergence of maps from convergence on the core, on the necks and at the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and Proposition 4.9.

* `AsmSc`: the space of the data from which a map over a building is assembled: the values on the core, the parameters at the punctures, the remainders at the interface pairs, the nodal pairs and the
  free punctures.
* **`exists_assembled_tendsto`**: if these data converge, then there are assembled maps which converge in the space of maps `ZSp`.
* `isAssembled_self`, **`IsAssembled.unique`**: a map over a building is assembled from its own data, and it is the only one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

local notation "S¹" => AddCircle (1 : ℝ)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-! ## 1. The data of an assembled map -/

section Data

local instance : Fintype (IfacePair B) := Fintype.ofFinite _
local instance : Fintype (FloorNode B) := Fintype.ofFinite _

/-- **The data of an assembled map**: the core, the parameters, the remainders at the interface pairs, at the nodal pairs and at the free punctures. -/
def AsmSc : ScBanach :=
  letI := hB.fintypeFree
  ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)).prod ((ScBanach.const (NPar B)).prod
    ((finPiSc fun z : IfacePair B => WeightedOrbit.sc (ifaceOrb δ L hB z)).prod
      ((finPiSc fun _ : FloorNode B => nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)).prod (finPiSc fun z : FreePunct B => frSc N δ B z.1))))

namespace AsmSc

/-- The core. -/
def opC : ScOperator (AsmSc L hB) ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) := letI := hB.fintypeFree; fstSc _ _

/-- The parameters. -/
def opP : letI := hB.fintypeFree; ScOperator (AsmSc L hB) (ScBanach.const (NPar B)) := haveI := hB.fintypeFree; (fstSc _ _).comp (sndSc _ _)

/-- The remainder at an interface pair. -/
def opI (z : IfacePair B) : ScOperator (AsmSc L hB) (WeightedOrbit.sc (ifaceOrb δ L hB z)) := letI := hB.fintypeFree
  (gwIsoFib_projOp (fun z : IfacePair B => WeightedOrbit.sc (ifaceOrb δ L hB z)) z).comp ((fstSc _ _).comp ((sndSc _ _).comp (sndSc _ _)))

/-- The value and the remainder at a nodal pair. -/
def opN (e : FloorNode B) : ScOperator (AsmSc L hB) (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) := letI := hB.fintypeFree
  (gwIsoFib_projOp (fun _ : FloorNode B => nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) e).comp ((fstSc _ _).comp ((sndSc _ _).comp ((sndSc _ _).comp (sndSc _ _))))

/-- The nodal pairs and the free punctures. -/
def opT : letI := hB.fintypeFree
    ScOperator (AsmSc L hB) ((finPiSc fun _ : FloorNode B => nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)).prod (finPiSc fun z : FreePunct B => frSc N δ B z.1)) :=
  letI := hB.fintypeFree
  (sndSc _ _).comp ((sndSc _ _).comp (sndSc _ _))

/-- The remainder at a free puncture. -/
def opF (z : FreePunct B) : ScOperator (AsmSc L hB) (frSc N δ B z.1) := letI := hB.fintypeFree
  (gwIsoFib_projOp (fun z : FreePunct B => frSc N δ B z.1) z).comp ((sndSc _ _).comp (opT L hB))

variable {L hB} in
/-- Data converge if all their parts converge. -/
theorem exists_tendsto {ι : Type*} {l : Filter ι} {c : ι → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0} {c₀ : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0} (hc : Tendsto c l (𝓝 c₀))
    {P : ι → NPar B} {P₀ : NPar B} (hP : Tendsto P l (𝓝 P₀)) {hi : ι → ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0} {hi₀ : ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0}
    (hhi : ∀ z, Tendsto (fun i => hi i z) l (𝓝 (hi₀ z)))
    {hn : ι → FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0} {hn₀ : FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0}
    (hhn : ∀ e, Tendsto (fun i => hn i e) l (𝓝 (hn₀ e)))
    {hf : ι → ∀ z : FreePunct B, (frSc N δ B z.1) 0} {hf₀ : ∀ z : FreePunct B, (frSc N δ B z.1) 0} (hhf : ∀ z, Tendsto (fun i => hf i z) l (𝓝 (hf₀ z))) :
    ∃ (x : ι → (AsmSc L hB) 0) (x₀ : (AsmSc L hB) 0), Tendsto x l (𝓝 x₀) ∧
      (∀ i, opC L hB 0 (x i) = c i ∧ opP L hB 0 (x i) = P i ∧ (∀ z, opI L hB z 0 (x i) = hi i z) ∧ (∀ e, opN L hB e 0 (x i) = hn i e) ∧ ∀ z, opF L hB z 0 (x i) = hf i z) ∧
      opC L hB 0 x₀ = c₀ ∧ opP L hB 0 x₀ = P₀ ∧ (∀ z, opI L hB z 0 x₀ = hi₀ z) ∧ (∀ e, opN L hB e 0 x₀ = hn₀ e) ∧ ∀ z, opF L hB z 0 x₀ = hf₀ z := by
  have := hB.fintypeFree
  exact ⟨fun i => (c i, P i, hi i, hn i, hf i), (c₀, P₀, hi₀, hn₀, hf₀),
    hc.prodMk_nhds (hP.prodMk_nhds ((tendsto_pi_nhds.2 hhi).prodMk_nhds ((tendsto_pi_nhds.2 hhn).prodMk_nhds (tendsto_pi_nhds.2 hhf)))),
    fun i => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end AsmSc

/-- **Assembled maps depend continuously on their data.** -/
theorem exists_assembled_data (x₀ : (AsmSc L hB) 0) : ∃ O : Set ((AsmSc L hB) 0), IsOpen O ∧ x₀ ∈ O ∧ ∃ V : (AsmSc L hB) 0 → (ZSp δ hB N) 0, ContinuousOn V O ∧
    ∀ x ∈ O, IsAssembled 𝔅 L hB (V x) (fun y => (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (AsmSc.opC L hB 0 x)) (AsmSc.opP L hB 0 x) (fun z => AsmSc.opI L hB z 0 x)
      (fun e => AsmSc.opN L hB e 0 x) (fun z => AsmSc.opF L hB z 0 x) := by
  have hu := isScDomain_univ (AsmSc L hB)
  obtain ⟨O, h1, h2, -, V, h3, h4⟩ := exists_assembled 𝔅 L hB isOpen_univ (mem_univ x₀) (w := fun k => k + 1) (w0 := by positivity) (wmono := fun a b h => by simpa using h)
    (v := fun x y => (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (AsmSc.opC L hB 0 x))
    (fun y hy _ => (endSystem δ hB).surfScAt_ev (by norm_num) isOpen_univ ((AsmSc.opC L hB).isScSmooth hu) (mem_univ x₀) hy) (P := AsmSc.opP L hB 0) ((AsmSc.opP L hB).isScSmooth hu)
    (hi := fun z => AsmSc.opI L hB z 0) (fun z => (AsmSc.opI L hB z).isScSmooth hu) (hn := fun e => AsmSc.opN L hB e 0) (fun e => (AsmSc.opN L hB e).isScSmooth hu)
    (hf := fun z => AsmSc.opF L hB z 0) fun z => (AsmSc.opF L hB z).isScSmooth hu
  exact ⟨O, h1, h2, V, continuousOn_of_isScSmooth h3, h4⟩

end Data

/-! ## 2. The values off the discs -/

section Deep

theorem deep_anti {s s' : ℝ} (h : s ≤ s') : deep 𝔅 hB s' ⊆ deep 𝔅 hB s := iUnion₂_mono fun x _ =>
  image_mono (closedBall_subset_closedBall (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])))

theorem polar_notMem_deep {a : (NodedSurface.sigma Y).S} (ha : a ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < s₀) :
    (NodedSurface.sigma Y).polar (𝔅.chart a) p ∉ deep 𝔅 hB s₀ := by
  intro h
  obtain ⟨b, hb, z, hz, hzy⟩ := mem_iUnion₂.1 h
  have hb := (mem_pts_iff hB).1 ((endSystem δ hB).finite_pts.mem_toFinset.1 hb)
  have h0 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (Necks.exp_le_one hs₀) hz
  obtain rfl : a = b := by
    by_contra hab
    exact Set.disjoint_left.1 (𝔅.disjoint_disc ha hb hab) (polar_mem_disc (𝔅.chart a) hp) ⟨z, h0, hzy⟩
  have h1 : expPolar p = z := by
    have h2 : expPolar p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
    have ht := (𝔅.isHolChart ha).2
    exact (𝔅.chart a).symm.injOn (ht h2) (ht h0) hzy.symm
  have h2 := mem_closedBall_zero_iff.1 hz
  rw [← h1, GWMemoir.norm_expPolar, Real.exp_le_exp] at h2
  nlinarith [Real.pi_pos]

variable {𝔅 L hB}

/-- The values of the core are used only for `s ≤ 1` on the discs. -/
theorem IsAssembled.congr {V : (ZSp δ hB N) 0} {u u' : (NodedSurface.sigma Y).S → Tgt N} {P : NPar B} {hi : ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0}
    {hn : FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0} {hf : ∀ z : FreePunct B, (frSc N δ B z.1) 0} (h : IsAssembled 𝔅 L hB V u P hi hn hf)
    (hu : ∀ y ∉ deep 𝔅 hB 2, u y = u' y) : IsAssembled 𝔅 L hB V u' P hi hn hf := by
  have key : ∀ a ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      (1 - β₀ p.1) • u ((NodedSurface.sigma Y).polar (𝔅.chart a) p) = (1 - β₀ p.1) • u' ((NodedSurface.sigma Y).polar (𝔅.chart a) p) := fun a ha p hp => by
    rcases le_or_gt 1 p.1 with h1 | h1
    · rw [Real.smoothTransition.one_of_one_le h1, sub_self, zero_smul, zero_smul]
    · rw [hu _ (polar_notMem_deep 𝔅 hB ha zero_le_two hp (by linarith))]
  exact
    { par := h.par
      off := fun y hy => (h.off y hy).trans (hu y fun h' => hy (deep_anti 𝔅 hB zero_le_two h'))
      low := fun z p hp => (h.low z p hp).trans (congrArg (_ + ·) (key _ (pairPt_mem (.inl z, false)) p hp))
      up := fun z p hp => (h.up z p hp).trans (congrArg (_ + ·) (key _ (pairPt_mem (.inl z, true)) p hp))
      ndL := fun e p hp => (h.ndL e p hp).trans (congrArg (_ + ·) (key _ (pairPt_mem (.inr e, false)) p hp))
      ndR := fun e p hp => (h.ndR e p hp).trans (congrArg (_ + ·) (key _ (pairPt_mem (.inr e, true)) p hp))
      node := h.node
      free := fun z p hp => (h.free z p hp).trans (congrArg (_ + ·) (key _ (Or.inl (PEnd.pt_mem (.inr (.inr z)))) p hp)) }

/-- **A map over a building is assembled from its own data.** -/
theorem isAssembled_self (V : (ZSp δ hB N) 0) : IsAssembled 𝔅 L hB V (mapOf δ 𝔅 L hB V) (ZSp.par V) (fun z => ifaceH 𝔅 L hB z V)
    (fun e => ndIn 𝔅 L hB e (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), V) : (GSp δ hB N) 0)) (fun z => freeH 𝔅 L hB z V) := by
  have key : ∀ (s : ℝ) (a b : Tgt N), a = b → a = β₀ s • b + (1 - β₀ s) • a := fun s a b h => by
    rw [h, ← add_smul, add_sub_cancel, one_smul]
  exact
    { par := rfl
      off := fun _ _ => rfl
      low := fun z p hp => key _ _ _ (mapOf_lower 𝔅 L z V hp)
      up := fun z p hp => key _ _ _ (mapOf_upper 𝔅 L z V hp)
      ndL := fun e p hp => key _ _ _ (mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) V hp)
      ndR := fun e p hp => key _ _ _ ((mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) V hp))
      node := fun _ => rfl
      free := fun z p hp => key _ _ _ (mapOf_free 𝔅 L hB z V hp) }

/-- **The assembled map is determined by the data.** -/
theorem IsAssembled.unique {V V' : (ZSp δ hB N) 0} {u : (NodedSurface.sigma Y).S → Tgt N} {P : NPar B} {hi : ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0}
    {hn : FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0} {hf : ∀ z : FreePunct B, (frSc N δ B z.1) 0} (h : IsAssembled 𝔅 L hB V u P hi hn hf)
    (h' : IsAssembled 𝔅 L hB V' u P hi hn hf) : V = V' := by
  have hp := h.par.trans h'.par.symm
  refine ZSp.ext hp (ev_injective fun y => ?_)
  by_cases hy : y ∈ B.punct
  · exact ((ev_mem (ZSp.rest V)).2.1 y hy).trans ((ev_mem (ZSp.rest V')).2.1 y hy).symm
  have key : mapOf δ 𝔅 L hB V y = mapOf δ 𝔅 L hB V' y := by
    by_cases h0 : y ∈ deep 𝔅 hB 0
    swap
    · exact (h.off y h0).trans (h'.off y h0).symm
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 h0
    rw [mul_zero, Real.exp_zero] at hya
    have ha := (mem_pts_iff hB).1 ((endSystem δ hB).finite_pts.mem_toFinset.1 ha)
    have pp : y ≠ a → ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ y = (NodedSurface.sigma Y).polar (𝔅.chart a) p := fun hne => (𝔅.isDisk hB ((mem_pts_iff hB).2 ha)).exists_polar hya hne
    by_cases hap : a ∈ B.punct
    · obtain ⟨p, hp, rfl⟩ := pp fun h => hy (h ▸ hap)
      obtain ⟨z | z | z, rfl⟩ := PEnd.exists_pt hap
      · exact (h.low z p hp).trans (h'.low z p hp).symm
      · exact (h.up z p hp).trans (h'.up z p hp).symm
      · exact (h.free z p hp).trans (h'.free z p hp).symm
    · obtain ⟨e, he, hae⟩ := ha.resolve_left hap
      obtain ⟨a', rfl⟩ := Sym2.mem_iff_exists.1 hae
      obtain ⟨z | e, b, rfl, -⟩ := exists_pair (hB := hB) he
      · cases b
        · exact absurd (iface_punct z).1 hap
        · exact absurd (iface_punct z).2 hap
      by_cases hye : y = pairPt (.inr e, b)
      · subst hye
        cases b
        · exact (h.node e).trans (h'.node e).symm
        · exact (mapOf_node 𝔅 L (node_mem e) (nodeL_notMem e) V).trans (((h.node e).trans (h'.node e).symm).trans (mapOf_node 𝔅 L (node_mem e) (nodeL_notMem e) V').symm)
      · obtain ⟨p, hp, rfl⟩ := pp hye
        cases b
        · exact (h.ndL e p hp).trans (h'.ndL e p hp).symm
        · exact (h.ndR e p hp).trans (h'.ndR e p hp).symm
  rw [mapOf_eq, mapOf_eq, hp] at key
  exact add_right_cancel key

end Deep

/-! ## 3. Convergence of the assembled maps -/

variable {𝔅 L hB}

/-- **Convergence on the core, on the necks and at the ends is convergence in the space of maps.** Let `V₀` be a map over the building. Suppose that maps `u_n` agree off the discs `{s ≥ 2}` with elements
`c_n → c₀` of the space of maps, where `c₀` is `V₀` there, and that the parameters `P_n` and the remainders at the interface pairs, at the nodal pairs and at the free punctures converge to those of `V₀`.
Then there are elements `V_n → V₀` which are assembled from these data. -/
theorem exists_assembled_tendsto {ι : Type*} {l : Filter ι} (V₀ : (ZSp δ hB N) 0) {u : ι → (NodedSurface.sigma Y).S → Tgt N} {c : ι → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0}
    {c₀ : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0} (hc : Tendsto c l (𝓝 c₀)) (hcu : ∀ᶠ i in l, ∀ y ∉ deep 𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (c i) = u i y)
    (hc₀ : ∀ y ∉ deep 𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y c₀ = mapOf δ 𝔅 L hB V₀ y)
    {P : ι → NPar B} (hP : Tendsto P l (𝓝 (ZSp.par V₀))) {hi : ι → ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0} (hhi : ∀ z, Tendsto (fun i => hi i z) l (𝓝 (ifaceH 𝔅 L hB z V₀)))
    {hn : ι → FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0}
    (hhn : ∀ e, Tendsto (fun i => hn i e) l (𝓝 (ndIn 𝔅 L hB e (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), V₀) : (GSp δ hB N) 0))))
    {hf : ι → ∀ z : FreePunct B, (frSc N δ B z.1) 0} (hhf : ∀ z, Tendsto (fun i => hf i z) l (𝓝 (freeH 𝔅 L hB z V₀))) :
    ∃ V : ι → (ZSp δ hB N) 0, Tendsto V l (𝓝 V₀) ∧ ∀ᶠ i in l, IsAssembled 𝔅 L hB (V i) (u i) (P i) (hi i) (hn i) (hf i) := by
  obtain ⟨x, x₀, hx, k1, k2, k3, k4, k5, k6⟩ := AsmSc.exists_tendsto hc hP hhi hhn hhf
  obtain ⟨O, h1, h2, V, h3, h4⟩ := exists_assembled_data 𝔅 L hB x₀
  have e : V x₀ = V₀ := by
    have h5 := h4 x₀ h2
    simp only [k2, k3, k4, k5, k6] at h5
    exact (h5.congr hc₀).unique (isAssembled_self V₀)
  refine ⟨fun i => V (x i), ?_, ?_⟩
  · have h5 := (h3.continuousAt (h1.mem_nhds h2)).tendsto.comp hx
    rwa [e] at h5
  · filter_upwards [hx.eventually (h1.mem_nhds h2), hcu] with i h5 h6
    have h7 := h4 _ h5
    obtain ⟨j1, j2, j3, j4, j5⟩ := k1 i
    simp only [j1, j2, j3, j4, j5] at h7
    exact h7.congr h6

end SFT
