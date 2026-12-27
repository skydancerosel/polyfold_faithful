import SFT.Building.InterleaveSetup
import SFT.Perturbation.PieceLimitsNear
import SFT.Perturbation.ProductPositionExt
import SFT.Building.PartTransitionNat

/-!
# Interleaving: the glued surfaces of the limit

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

* `ChainConst.scale`: the constant of a chain after a change of the constant at its first pair.
* `RemovalData.dropGluing_of`: the comparison of two glued surfaces from the constants of the chains.
* **`InterleaveData.exists_base`**: glued buildings in the family of `B`, with the parameters `r_i` at the interfaces, such that the part of the domain over `W_c` is the domain of `z_c`: the constants of the chains are those of the convergence of `z_c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev _root_.Polyfold.GroupoidalCategory
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler MarkedSurface

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The constants of a chain -/

/-- **Another constant at the first pair of a chain.** The constants at the pairs on the removed floors are the same. -/
theorem ChainConst.scale {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {W : Set (NodedSurface.sigma Y).S} {a a' : MultiPar Y} {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ} (hW : IsClopen W)
    (hfl : ∀ q p, B.IsCylPair q p → B.floor p = B.floor q) (h : ∀ p q, B.IsIface p q → p ∈ W → B.IsDropped W (B.floor p) → a'.at' p = a.at' p) {z q : (NodedSurface.sigma Y).S} {c : ℂ} (hc : ChainConst B W a Λ z q c) (h0 : a.at' z ≠ 0) :
    ChainConst B W a' Λ z q (a'.at' z / a.at' z * c) := by
  induction hc with
  | base hz hk hi hq => rw [div_mul_cancel₀ _ h0]; exact .base hz hk hi hq
  | @step q p q' c hc hk hp hi hq ih =>
    have h1 := ChainConst.step ih hk hp hi hq
    rw [h p q' hi (hW.connectedComponent_subset hc.mem.2 hp.2.2.1) (by rw [hfl q p hp]; exact hk)] at h1
    convert h1 using 1
    ring

/-- The parameters at the first pair of a chain: the difference of the constants and the angle change like those from `P'` to `P₂`. -/
def adjPar (P₀ P' P₂ : W4) : W4 := (P₀.1 - ((P₂.2.1 - P₂.1) - (P'.2.1 - P'.1)), P₀.2.1, P₀.2.2.1, P₀.2.2.2 + (P₂.2.2.2 - P'.2.2.2))

lemma tendsto_adjPar {ι : Type*} {l : Filter ι} {P₂ : ι → W4} {P₀ P' : W4} (h : Tendsto P₂ l (𝓝 P')) : Tendsto (fun i => adjPar P₀ P' (P₂ i)) l (𝓝 P₀) := by
  have h1 : Continuous fun q : W4 => adjPar P₀ P' q := by unfold adjPar; fun_prop
  have h2 := (h1.tendsto P').comp h
  rwa [show adjPar P₀ P' P' = P₀ by simp [adjPar]] at h2

namespace RemovalData

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC : C.IsBuilding 3 (δ.δ 0).δ}
  {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {N : ℕ} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {𝔅' : BuildingDisks C} {L' : BaseLoops C N} {κ : IfacePair C → ℤ} {v₀ : (ZSp δ hB N) 0}
  {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ} (X : RemovalData hB hC W l h ε 𝔅 L 𝔅' L' κ v₀ Λ) {π : NPar B → NPar C} (hπ : X.IsParChange π)

include hπ in
/-- **The constant of a chain for the parameters `adjPar` at its first pair** is the gluing constant for `P₂`. -/
theorem chain_eq {x₀ x : (GSp δ hB N) 0} (hx₀ : x₀ ∈ glueDom hB) (hx : x ∈ glueDom hB) (h0 : ∀ m, x₀.1 m ≠ 0) (hr : x.1 = x₀.1) (hp₀ : ZSp.par x₀.2.2 = ZSp.par v₀)
    (hdrop : ∀ w : IfacePair B, w.1.1 ∈ W → B.IsDropped W (B.floor w.1.1) → (ZSp.par x.2.2).1 w = (ZSp.par v₀).1 w) (z : IfacePair C) {P₂ : W4}
    (hfirst : ∀ w : IfacePair B, w.1.1 = ε z.1.1 → (ZSp.par x.2.2).1 w = adjPar ((ZSp.par v₀).1 w) ((X.isRestr.resPar κ (ZSp.par v₀)).1 z) P₂) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : expProfile ρ = profSum x.1 (B.floor (ε z.1.1)) (B.floor (ε z.1.2)))
    (hd : (ρ, ((X.isRestr.resPar κ (ZSp.par v₀)).1 z).2.1 - ((X.isRestr.resPar κ (ZSp.par v₀)).1 z).1) ∈ rhoDomain (perOf C z.1.1)) (hd₂ : (ρ, P₂.2.1 - P₂.1) ∈ rhoDomain (perOf C z.1.1)) {c : ℂ}
    (hc : ChainConst B W (gluePar x) Λ (ε z.1.1) (ε z.1.2) c) : c = gluingConst (parGl (perOf C z.1.1) (ρ, P₂)) := by
  have hT0 : 0 < perOf C z.1.1 := perOf_pos _
  have hT : perOf C z.1.1 = perOf B (ε z.1.1) := (perOf_congr (X.isRestr.orbit _)).1
  have hπ₀ : π (ZSp.par x₀.2.2) = X.isRestr.resPar κ (ZSp.par v₀) := by rw [hp₀]; exact hπ.center
  have h1 := hπ.chain x₀ hx₀ z (fun m _ _ => h0 m) ρ hρ (by rw [hρ', hr]) (by rw [hπ₀]; exact hd)
  rw [hπ₀] at h1
  obtain ⟨R, hR⟩ := hc.chain
  obtain ⟨z₁, hz₁⟩ := hR.exists_first
  let w : IfacePair B := ⟨(ε z.1.1, z₁), hz₁⟩
  have a1 : (gluePar x₀).at' (ε z.1.1) = _ := gluePar_iface_eq hx₀ w (h0 _)
  have a2 : (gluePar x).at' (ε z.1.1) = _ := gluePar_iface_eq hx w (by rw [hr]; exact h0 _)
  rw [hp₀] at a1
  rw [hr, hfirst w rfl] at a2
  have a3 : (gluePar x₀).at' (ε z.1.1) ≠ 0 := by rw [a1, expPolar]; exact Complex.exp_ne_zero _
  have h2 := h1.scale (a' := gluePar x) X.isRange.clopen (fun q p hp => hp.floor_eq hB) (fun p q hi hp hk => by
    rw [show (gluePar x).at' p = _ from gluePar_iface_eq hx ⟨(p, q), hi⟩ (by rw [hr]; exact h0 _), show (gluePar x₀).at' p = _ from gluePar_iface_eq hx₀ ⟨(p, q), hi⟩ (h0 _), hdrop ⟨(p, q), hi⟩ hp hk, hp₀, hr]) a3
  rw [ChainConst.unique hB hc h2]
  have b1 := gluingConst_orbitGluing hT0 hρ hd ((X.isRestr.resPar κ (ZSp.par v₀)).1 z).2.2.2
  have b2 := gluingConst_orbitGluing hT0 hρ hd₂ P₂.2.2.2
  change _ = gluingConst (orbitGluing (perOf C z.1.1) ρ (P₂.2.1 - P₂.1) P₂.2.2.2)
  change _ / _ * gluingConst (orbitGluing (perOf C z.1.1) ρ _ _) = _
  rw [b1, b2, div_mul_eq_mul_div, div_eq_iff a3, a1, a2, ← expPolar_add_eq, ← expPolar_add_eq]
  congr 1
  have hTB : perOf B (ε z.1.1) ≠ 0 := hT ▸ hT0.ne'
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, adjPar]
    rw [hT]; change _ / perOf B (ε z.1.1) + _ = _ + _ / perOf B (ε z.1.1)
    field_simp; ring
  · simp only [Prod.snd_add, adjPar]; ring

variable {X} {f : ℕ → ℕ} (F : KeptFloors (B.Kept W) l h C.top f) (hf : ∀ y, B.floor (ε y) = f (C.floor y))

include F hf hπ in
/-- **The glued surfaces can be compared**, if the constants of `C` at the interface pairs are those of the chains. -/
theorem dropGluing_of {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hh : h ≤ B.top) (G : GluedNextTo (B.Kept W) l h x.1) {x' x₁ : (GSp δ hC N) 0} (hx' : x' ∈ glueDom hC) (hx₁ : x₁ ∈ glueDom hC) (R : X.Rel f π x x₁)
    (ha : ∀ p, x'.2.1 p = x.2.1 (X.resNode p)) (hch : ∀ z : IfacePair C, ∀ c, ChainConst B W (gluePar x) Λ (ε z.1.1) (ε z.1.2) c → (gluePar x').at' z.1.1 = c)
    {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} (emb : NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := MultiDisks.withK k') ε)
    (cyl : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK k).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂)) :
    DropGluing B W l h 𝔅 (gluePar x) k C 𝔅' (gluePar x') k' ε Λ := by
  have D := dropGluing F hf hπ hx hh G hx₁ R emb cyl
  refine { D with node := fun y y' hy => ?_, iface := fun y y' hy c hc => hch ⟨(y, y'), hy⟩ c hc }
  rw [← D.node y y' hy]
  have hp : ∀ z ∈ s(y, y'), z ∉ C.punct := fun z hz => by
    have h1 := BuildingData.IsShape.notMem_punct_of_isNode hC.isShape hy
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact h1
    · exact (notMem_punct_of_node hC hy.1 h1).1
  rw [gluePar_at_nodes hx' hy.1, gluePar_at_nodes hx₁ hy.1]
  exact congrArg gluingConst ((glPar_node x' ⟨s(y, y'), hy.1, hp⟩).trans (((ha _).trans (R.a _).symm).trans (glPar_node x₁ ⟨s(y, y'), hy.1, hp⟩).symm))

end RemovalData

/-! ## 2. The glued surfaces of the limit -/

attribute [instance] InterleaveData.fI InterleaveData.fI'

namespace InterleaveData

variable {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {z : K → ℕ → Building H 3 (δ.δ 0).δ} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β} (D : InterleaveData 𝒰 z col hβ)

/-- The structure on the domain, for the parameters of a sequence in the family of `B`. -/
abbrev str {βs : ℕ → Building H 3 (δ.δ 0).δ} (C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs) (i : ℕ) : ∀ b, AlmostComplexStructure E2 (D.Y b).S := fun b => (D.𝓕.S.G b).𝔡.j (D.𝓕.parO (C₀.pp i) b).1.2

/-- The structure on the domain of `C_c`. -/
abbrev str' (c : K) (i : ℕ) : ∀ b, AlmostComplexStructure E2 (D.Y' c b).S := fun b => ((D.𝓕' c).S.G b).𝔡.j ((D.𝓕' c).parO ((D.conv c).pp i) b).1.2

/-- The hypotheses for the comparison of the glued surfaces. -/
theorem removal [CompactSpace Q] (c : K) : RemovalData D.hB (D.hC c) (D.W c) 0 D.B.top (D.ε c) D.𝓕.𝔅 D.L (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.κ c) D.v₀ D.Λ := by
  refine ⟨D.placed.range c, D.placed.drop c, D.disc c, D.L.loopRestr D.hL (D.hR c) (D.hC c), D.hL, D.center, (D.target' c).center, D.κ_zero c, fun q p hq hk hp => ⟨D.cyl.isOrbitCyl q p hp, ?_⟩⟩
  obtain ⟨φ, φ', d₁, d₂, h1, h2⟩ := D.factor 0 (fun c => (D.𝓕.S.G c).𝔡.zero_mem) q p hp
  have e1 : (fun c => (D.𝓕.S.G c).𝔡.j ((0 : ∀ c, (D.𝓕.S.G c).𝔡.E) c)) = fun c => (D.Y c).j := funext fun c => (D.𝓕.S.G c).𝔡.j_zero
  rw [e1] at h1
  exact ⟨φ, φ', d₁, d₂, h1, h2⟩

/-- **Glued buildings in the family of `B` whose domains contain the domains of the `z_c`.** -/
theorem exists_base [CompactSpace Q] : ∃ (βs : ℕ → Building H 3 (δ.δ 0).δ) (C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs), (∀ i, C₀.r i = D.r i) ∧
    ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), (∀ p, (D.conv c).a i p = C₀.a i ((D.removal c).resNode p)) ∧
      DropGluing D.B (D.W c) 0 D.B.top D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) (D.C c) (D.𝓕' c).𝔅 (gluePar ((D.conv c).pp i).1) (D.str' c i) (D.ε c) D.Λ := by
  classical
  have hinj : ∀ c, Injective (D.ε c) := fun c => (D.hR c).emb.injective
  have hW : ∀ c y, D.ε c y ∈ D.W c := fun c y => ((D.removal c).mem_W y).1
  have hdis : ∀ c c' y y', D.ε c y = D.ε c' y' → c = c' := fun c c' y y' h => by
    by_contra hc
    exact disjoint_left.1 (D.placed.disj c c' hc) (hW c y) (h ▸ hW c' y')
  -- the structures
  choose σ hσ using fun c => exists_defPar_ext D.defr hinj hdis c
  let _ := Fintype.ofFinite K
  let v : ℕ → D.𝓕.DefPar := fun i => ∑ c, σ c ((D.conv c).v i)
  have hv : Tendsto v (𝒰 : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto v (𝒰 : Filter ℕ) (𝓝 (∑ c : K, σ c 0)) := tendsto_finsetSum _ fun c _ => ((σ c).continuous.tendsto 0).comp (D.conv c).v_lim
    simpa using h1
  have hlam : ∀ c i, D.lam c (v i) = (D.conv c).v i := fun c i => by
    rw [map_sum, Finset.sum_eq_single c (fun c' _ hc' => ((hσ c' _).2 c hc'.symm)) fun h => absurd (Finset.mem_univ c) h]
    exact (hσ c _).1
  -- the parameters at the nodal pairs
  let a : ℕ → FloorNode D.B → ℂ := fun i q => if h : ∃ (c : K) (p : FloorNode (D.C c)), (D.removal c).resNode p = q then (D.conv h.choose).a i h.choose_spec.choose else 0
  have ha : ∀ c i p, a i ((D.removal c).resNode p) = (D.conv c).a i p := fun c i p => by
    have h : ∃ (c' : K) (p' : FloorNode (D.C c')), (D.removal c').resNode p' = (D.removal c).resNode p := ⟨c, p, rfl⟩
    have key : ∀ (c' : K) (p' : FloorNode (D.C c')), (D.removal c').resNode p' = (D.removal c).resNode p → (D.conv c').a i p' = (D.conv c).a i p := fun c' p' hp => by
      have h1 : p'.1.map (D.ε c') = p.1.map (D.ε c) := congrArg Subtype.val hp
      obtain rfl : c' = c := by
        obtain ⟨y, hy⟩ : ∃ y, y ∈ p'.1 := ⟨_, Sym2.out_fst_mem _⟩
        obtain ⟨y', -, h2⟩ := Sym2.mem_map.1 (h1 ▸ Sym2.mem_map.2 ⟨y, hy, rfl⟩ : D.ε c' y ∈ p.1.map (D.ε c))
        exact hdis _ _ _ _ h2.symm
      rw [Subtype.ext (Sym2.map.injective (hinj c') h1)]
    simp only [a, dif_pos h]
    exact key _ _ h.choose_spec.choose_spec
  have ha_lim : Tendsto a (𝒰 : Filter ℕ) (𝓝 0) := tendsto_pi_nhds.2 fun q => by
    by_cases h : ∃ (c : K) (p : FloorNode (D.C c)), (D.removal c).resNode p = q
    · obtain ⟨c, p, rfl⟩ := h
      simp only [ha]; exact tendsto_pi_nhds.1 (D.conv c).a_lim p
    · simp only [a, dif_neg h]; exact tendsto_const_nhds
  -- the parameters at the interface pairs
  let P₀ := ZSp.par D.v₀
  let P' : ∀ c, NPar (D.C c) := fun c => (D.hR c).resPar (D.κ c) P₀
  have hP' : ∀ c w, Tendsto (fun i => ((D.conv c).P i).1 w) (𝒰 : Filter ℕ) (𝓝 ((P' c).1 w)) := fun c w => by
    have h1 := (D.conv c).P_lim
    rw [show ZSp.par ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀) = P' c from ZSp.par_mk _ _] at h1
    exact (((continuous_apply w).comp continuous_fst).tendsto _).comp h1
  let P : ℕ → NPar D.B := fun i => (fun w => if h : ∃ (c : K) (w' : IfacePair (D.C c)), D.ε c w'.1.1 = w.1.1 then adjPar (P₀.1 w) ((P' h.choose).1 h.choose_spec.choose) (((D.conv h.choose).P i).1 h.choose_spec.choose) else P₀.1 w, P₀.2)
  have hP1 : ∀ c (w' : IfacePair (D.C c)) (w : IfacePair D.B), w.1.1 = D.ε c w'.1.1 → ∀ i, (P i).1 w = adjPar (P₀.1 w) ((P' c).1 w') (((D.conv c).P i).1 w') := fun c w' w hw i => by
    have h : ∃ (c : K) (w' : IfacePair (D.C c)), D.ε c w'.1.1 = w.1.1 := ⟨c, w', hw.symm⟩
    have key : ∀ (c₁ : K) (w₁ : IfacePair (D.C c₁)), D.ε c₁ w₁.1.1 = w.1.1 → adjPar (P₀.1 w) ((P' c₁).1 w₁) (((D.conv c₁).P i).1 w₁) = adjPar (P₀.1 w) ((P' c).1 w') (((D.conv c).P i).1 w') := fun c₁ w₁ h1 => by
      obtain rfl := hdis _ _ _ _ (h1.trans hw)
      have h2 := hinj c₁ (h1.trans hw)
      obtain ⟨⟨y, y₁⟩, hy⟩ := w₁
      obtain ⟨⟨y', y₁'⟩, hy'⟩ := w'
      obtain rfl : y = y' := h2
      obtain rfl := hy.eq_right hy'
      rfl
    simp only [P, dif_pos h]
    exact key _ _ h.choose_spec.choose_spec
  have hP2 : ∀ c (w : IfacePair D.B), w.1.1 ∈ D.W c → D.B.IsDropped (D.W c) (D.B.floor w.1.1) → ∀ i, (P i).1 w = P₀.1 w := fun c w hw hk i => by
    have h : ¬ ∃ (c : K) (w' : IfacePair (D.C c)), D.ε c w'.1.1 = w.1.1 := by
      rintro ⟨c', w', h1⟩
      obtain rfl : c' = c := by
        by_contra hc
        exact disjoint_left.1 (D.placed.disj c' c hc) (hW c' _) (h1 ▸ hw)
      exact hk (h1 ▸ ((D.removal c').mem_W w'.1.1).2)
    simp only [P, dif_neg h]
  have hP_lim : Tendsto P (𝒰 : Filter ℕ) (𝓝 P₀) := by
    refine (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun w => ?_) tendsto_const_nhds : Tendsto P (𝒰 : Filter ℕ) (𝓝 (P₀.1, P₀.2)))
    by_cases h : ∃ (c : K) (w' : IfacePair (D.C c)), D.ε c w'.1.1 = w.1.1
    · obtain ⟨c, w', h1⟩ := h
      exact (tendsto_adjPar (P₀ := P₀.1 w) (hP' c w')).congr fun i => (hP1 c w' w h1.symm i).symm
    · simp only [dif_neg h]; exact tendsto_const_nhds
  obtain ⟨βs, C₀, hC₀⟩ := FamConv.exists_of_par D.target (r := D.r) (a := a) (P := P) (v := v) (.of_forall fun i m => (D.r_nonneg i m).1) D.r_lim ha_lim hP_lim hv
  refine ⟨βs, C₀, fun i => (hC₀ i).1, fun c => ?_⟩
  -- the comparison
  have X := D.removal c
  obtain ⟨π, hπ⟩ := X.exists_isParChange
  obtain ⟨f, F, hf⟩ := exists_keptFloors (D.placed.range c) (D.placed.drop c)
  have hff : ∀ j ≤ (D.C c).top, f j = D.f c j := fun j hj => by
    obtain ⟨y, rfl, -⟩ := (D.hC c).nontrivial j hj
    exact (hf y).symm.trans (D.placed.floor c y)
  have hPc : Tendsto (fun i => π (P i)) (𝒰 : Filter ℕ) (𝓝 (π P₀)) := (hπ.cont.tendsto _).comp hP_lim
  let x₀ : ℕ → (GSp δ D.hB D.N) 0 := fun i => (D.r i, a i, D.v₀)
  let x : ℕ → (GSp δ D.hB D.N) 0 := fun i => (D.𝓕.parPt (hB := D.hB) (δ := δ) (N := D.N) (D.r i) (a i) (P i) (v i)).1
  let x₁ : ℕ → (GSp δ (D.hC c) D.N) 0 := fun i => ((D.conv c).r i, (D.conv c).a i, ZSp.mk (π (P i)) 0)
  have gB : ∀ (y : ℕ → (GSp δ D.hB D.N) 0) w, Tendsto y (𝒰 : Filter ℕ) (𝓝 (((0 : Fin D.B.top → ℝ), (0 : FloorNode D.B → ℂ), w) : (GSp δ D.hB D.N) 0)) → (∀ i, (y i).1 = D.r i) → ∀ᶠ i in (𝒰 : Filter ℕ), y i ∈ glueDom D.hB := fun y w hy hr => by
    filter_upwards [hy.eventually ((isOpen_glueOpen D.hB).mem_nhds (mem_glueDom_of_zero rfl rfl).1)] with i h1 using ⟨h1, fun m => by rw [hr]; exact (D.r_nonneg i m).1⟩
  have g0 := gB x₀ _ (D.r_lim.prodMk_nhds (ha_lim.prodMk_nhds tendsto_const_nhds)) fun _ => rfl
  have hmk : ∀ {B' : ℕ → NPar D.B} {b}, Tendsto B' (𝒰 : Filter ℕ) (𝓝 b) → Tendsto (fun i => (ZSp.mk (B' i) 0 : (ZSp δ D.hB D.N) 0)) (𝒰 : Filter ℕ) (𝓝 (ZSp.mk b 0)) := fun h => h.prodMk_nhds tendsto_const_nhds
  have g1 := gB x _ (D.r_lim.prodMk_nhds (ha_lim.prodMk_nhds (hmk hP_lim))) fun _ => rfl
  have g2 : ∀ᶠ i in (𝒰 : Filter ℕ), x₁ i ∈ glueDom (D.hC c) := by
    have h1 : Tendsto x₁ (𝒰 : Filter ℕ) (𝓝 (((0 : Fin (D.C c).top → ℝ), (0 : FloorNode (D.C c) → ℂ), ZSp.mk (π P₀) 0) : (GSp δ (D.hC c) D.N) 0)) := (D.conv c).r_lim.prodMk_nhds ((D.conv c).a_lim.prodMk_nhds (hPc.prodMk_nhds tendsto_const_nhds))
    filter_upwards [h1.eventually ((isOpen_glueOpen (D.hC c)).mem_nhds (mem_glueDom_of_zero rfl rfl).1), (D.conv c).r_nonneg] with i h2 h3 using ⟨h2, h3⟩
  have hdom : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ w : IfacePair (D.C c), ((D.conv c).r i (ifaceIdx (D.hC c) w), (((D.conv c).P i).1 w).2.1 - (((D.conv c).P i).1 w).1) ∈ rhoDomain (perOf (D.C c) w.1.1) ∧
      ((D.conv c).r i (ifaceIdx (D.hC c) w), ((P' c).1 w).2.1 - ((P' c).1 w).1) ∈ rhoDomain (perOf (D.C c) w.1.1) := eventually_all.2 fun w => by
    have h1 : Tendsto (fun i => (D.conv c).r i (ifaceIdx (D.hC c) w)) (𝒰 : Filter ℕ) (𝓝 0) := ((continuous_apply (ifaceIdx (D.hC c) w)).tendsto _).comp (D.conv c).r_lim
    exact ((eventually_neck (ifaceOrb δ (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) w) h1 (hP' c w) 0).mono fun i hi => hi.1).and ((eventually_neck (ifaceOrb δ (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) w) h1 (tendsto_const_nhds (x := (P' c).1 w)) 0).mono fun i hi => hi.1)
  have hO1 : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ b, D.𝓕.famPar (C₀.pp i) b ∈ (D.𝓕.T.F b).O := eventually_all.2 fun b => by
    have h1 : Tendsto (fun i => C₀.pp i) (𝒰 : Filter ℕ) (𝓝 (D.𝓕.pZero D.N D.hB (ZSp.mk P₀ 0))) := (C₀.r_lim.prodMk_nhds (C₀.a_lim.prodMk_nhds (hmk C₀.P_lim))).prodMk_nhds C₀.v_lim
    exact ((D.𝓕.tendsto_famPar (hB := D.hB) _ b).comp h1).eventually ((D.𝓕.T.F b).isOpen_O.mem_nhds (D.𝓕.T.F b).zero_mem)
  have hO2 : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ b, (D.𝓕' c).famPar ((D.conv c).pp i) b ∈ ((D.𝓕' c).T.F b).O := eventually_all.2 fun b => by
    have h1 : Tendsto (fun i => (D.conv c).pp i) (𝒰 : Filter ℕ) (𝓝 ((D.𝓕' c).pZero D.N (D.hC c) (ZSp.mk (ZSp.par ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀)) 0))) :=
      ((D.conv c).r_lim.prodMk_nhds ((D.conv c).a_lim.prodMk_nhds ((D.conv c).P_lim.prodMk_nhds tendsto_const_nhds))).prodMk_nhds (D.conv c).v_lim
    exact (((D.𝓕' c).tendsto_famPar (hB := D.hC c) _ b).comp h1).eventually (((D.𝓕' c).T.F b).isOpen_O.mem_nhds ((D.𝓕' c).T.F b).zero_mem)
  filter_upwards [g0, g1, g2, hdom, hO1, hO2, (D.conv c).eventually_dom, D.r_pos, D.conv_r c, hv.eventually (D.defr c).dom] with i a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  obtain ⟨hr₀, ha₀, hv₀, -, hgl⟩ := hC₀ i
  refine ⟨fun p => by rw [ha₀, ha], ?_⟩
  rw [hgl]
  have hr8 : ∀ j : Fin (D.C c).top, (D.conv c).r i j = chainPar (D.r i) (f j) (f (j + 1)) := fun j => by
    rw [a8, hff _ j.2.le, hff _ (Nat.succ_le_of_lt j.2)]
  have hnn := fun m => (D.r_nonneg i m).1
  have hlt := fun m => (D.r_nonneg i m).2
  have hne : ∀ j, (D.conv c).r i j ≠ 0 := fun j => by
    rw [hr8]; intro h
    obtain ⟨m, -, -, h1⟩ := (chainPar_eq_zero_iff hnn hlt _ _).1 h
    exact (a7 m).ne' h1
  have hstr : ∀ b, D.str C₀ i b = (D.𝓕.S.G b).𝔡.j (v i b) := fun b => by
    change (D.𝓕.S.G b).𝔡.j (D.𝓕.parO (C₀.pp i) b).1.2 = _
    rw [D.𝓕.parO_snd (a4 b)]; exact congrArg (fun w : D.𝓕.DefPar => (D.𝓕.S.G b).𝔡.j (w b)) hv₀
  have hstr' : ∀ b, D.str' c i b = ((D.𝓕' c).S.G b).𝔡.j (D.lam c (v i) b) := fun b => by
    change ((D.𝓕' c).S.G b).𝔡.j ((D.𝓕' c).parO ((D.conv c).pp i) b).1.2 = _
    rw [(D.𝓕' c).parO_snd (a5 b), hlam]; rfl
  have hpx : ZSp.par (x i).2.2 = P i := ZSp.par_mk _ _
  refine X.dropGluing_of hπ F hf a1 le_rfl ⟨fun m hm => ?_, fun m _ _ _ => (a7 m).ne'⟩ (x₁ := x₁ i) a6 a2 ⟨hr8, fun p => (ha c i p).symm, ?_⟩ (fun p => (ha c i p).symm) (fun w c' hc' => ?_) ((D.𝔭 c).isEmb_withK (D.hR c).emb fun b y w => ?_) fun q p _ _ hp => ?_
  · have := m.2; omega
  · rw [hpx]; exact ZSp.par_mk _ _
  · have h1 : expProfile ((D.conv c).r i (ifaceIdx (D.hC c) w)) = profSum (D.r i) (D.B.floor (D.ε c w.1.1)) (D.B.floor (D.ε c w.1.2)) := by
      have h2 : chainPar (D.r i) (f ((D.C c).floor w.1.1)) (f ((D.C c).floor w.1.1 + 1)) ≠ 0 := by
        have := hne (ifaceIdx (D.hC c) w); rw [hr8] at this; exact this
      rw [hr8, hf, hf, w.2.2]
      exact expProfile_chainPar hnn hlt h2
    rw [X.chain_eq hπ a0 a1 (fun m => (a7 m).ne') rfl rfl (fun w' h1 h2 => by rw [hpx]; exact hP2 c w' h1 h2 i) w (fun w' h1 => by rw [hpx]; exact hP1 c w w' h1 i) ((a6.2 _).lt_of_ne (hne _).symm) h1 (a3 w).2 (a3 w).1 hc',
      gluePar_at_nodes a6 w.2.1]
    refine congrArg gluingConst ((glPar_iface _ w).trans ?_)
    change parGl _ (_, (ZSp.par (ZSp.mk ((D.conv c).P i) 0 : (ZSp δ (D.hC c) D.N) 0)).1 w) = _
    rw [ZSp.par_mk]
  · rw [hstr', hstr]
    exact (D.defr c).hol (v i) a9.1 a9.2 b y w
  · obtain ⟨φ, φ', d₁, d₂, h1, h2⟩ := D.factor (v i) a9.1 q p hp
    refine ⟨φ, φ', d₁, d₂, ?_, h2⟩
    rw [funext hstr]; exact h1

end InterleaveData

end SFT
