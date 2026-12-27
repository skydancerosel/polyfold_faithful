import SFT.Building.BuildingConvergeFamily

/-!
# Convergence of buildings in the coordinates of a family of domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and Theorem 3.4; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1,
Proposition 4.9 and Remark 4.10; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, §§7, 9.

`SFT.Building.BuildingConvergeFamily` has the criterion for convergence in the coordinates of the data of a chart. Here is the same criterion for any uniformizing family `𝓕` of the domain of a building
`B` with a stabilizing finite set of additional points, base parametrizations `L` and the element `v₀` of the space of maps which is the map of `B`: neither anchors nor constraints are needed.

* **`FamConv 𝓕 L β v₀ l αs`**: the buildings `α_i` converge to `B` in the coordinates of `𝓕`.
* `FamConv.exists_params`: then the `α_i` are glued buildings for parameters which tend to the centre.
* **`FamConv.tendsto_orbitTop`**: the classes of the `α_i` converge in the topology of the space of buildings.
* `ChartConv.toFamConv`: the coordinates of a chart are an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-! ## 1. The definition -/

namespace BuildingFamily

variable (𝓕 : BuildingFamily B P₀ F₀)

/-- The parameters of the glued surfaces, from the parameters of the interfaces, of the nodal pairs, of the maps at the punctures and of the structures. -/
def parPt (r : Fin B.top → ℝ) (a : FloorNode B → ℂ) (P : NPar B) (v : 𝓕.DefPar) : (𝓕.PSp N hB) 0 := ((r, a, ZSp.mk P 0), v)

/-- The point of the glued surface which belongs to `y`. -/
def prP (p : (𝓕.PSp N hB) 0) (y : (NodedSurface.sigma Y).S) : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).S := MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) y

/-- The map `(a', u')` on the glued surface, read on `S`, without the shifts of the floors. -/
def readMap (L : BaseLoops B N) (p : (𝓕.PSp N hB) 0) (a' : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).S → ℝ) (u' : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).S → Q)
    (q : (NodedSurface.sigma Y).S) : Tgt N :=
  (a' (𝓕.prP p q) - gluedShift p.1.1 (flo hB q), L.emb (u' (𝓕.prP p q)))

/-- The glued data with the map `(a', u')`. -/
def gluedData (p : (𝓕.PSp N hB) 0) (a' : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).S → ℝ) (u' : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).S → Q) :
    BuildingData H (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)) :=
  (withAngles δ B 𝓕.𝔅 hB p.1.2.2).glue 𝓕.𝔅.𝒟 (gluePar p.1) p.1.1 (𝓕.agrees_parO p) a' u'

end BuildingFamily

/-- **The buildings `α_i` converge to the building `B`, in the coordinates of the family `𝓕`.** The domains are glued surfaces with parameters `r_i, a_i, v_i → 0`; the maps are `w_i` on `S`, up to a
shift of every floor. On the core the `w_i` converge in `H³`: off the discs `{s ≥ 2}` they agree with elements of the space of maps which converge. At every interface pair, every nodal pair and every free
puncture `w_i` has asymptotic constants and a remainder, on the whole neck or half-cylinder, which converge to those of the map `v₀` of `B` in the weighted spaces `H^{3,δ₀}`. -/
structure FamConv (𝓕 : BuildingFamily B P₀ F₀) (L : BaseLoops B N) (β : ℝ → ℝ) (v₀ : (ZSp δ hB N) 0) {ι : Type*} (l : Filter ι) (αs : ι → Building H 3 (δ.δ 0).δ) where
  /-- the parameters of the interfaces -/
  r : ι → Fin B.top → ℝ
  /-- the parameters of the nodal pairs inside the floors -/
  a : ι → FloorNode B → ℂ
  /-- the constants and phases at the punctures -/
  P : ι → NPar B
  /-- the parameters of the structures on the domains -/
  v : ι → 𝓕.DefPar
  r_nonneg : ∀ᶠ i in l, ∀ m, 0 ≤ r i m
  r_lim : Tendsto r l (𝓝 0)
  a_lim : Tendsto a l (𝓝 0)
  P_lim : Tendsto P l (𝓝 (ZSp.par v₀))
  v_lim : Tendsto v l (𝓝 0)
  /-- the maps on the glued surfaces -/
  a' : ∀ i, (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (𝓕.parPt (r i) (a i) (P i) (v i)).1) (𝓕.agrees_parO (𝓕.parPt (r i) (a i) (P i) (v i)))).S → ℝ
  u' : ∀ i, (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (𝓕.parPt (r i) (a i) (P i) (v i)).1) (𝓕.agrees_parO (𝓕.parPt (r i) (a i) (P i) (v i)))).S → Q
  iso : ∀ᶠ i in l, ∃ hb : (𝓕.gluedData _ (a' i) (u' i)).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i))
  /-- the maps on the core -/
  core : ι → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0
  core₀ : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0
  core_lim : Tendsto core l (𝓝 core₀)
  core_eq : ∀ᶠ i in l, ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (core i) = 𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (r i) (a i) (P i) (v i)) (a' i) (u' i) y
  core₀_eq : ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y core₀ = mapOf δ 𝓕.𝔅 L hB v₀ y
  /-- the remainders at the interface pairs -/
  hi : ι → ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0
  hi_lim : ∀ z, Tendsto (fun i => hi i z) l (𝓝 (ifaceH 𝓕.𝔅 L hB z v₀))
  iface : ∀ᶠ i in l, ∀ z : IfacePair B, IsIfaceVal β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (r i (ifaceIdx hB z)) ((P i).1 z) (hi i z)
    (fun ζ => 𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (r i) (a i) (P i) (v i)) (a' i) (u' i) ((𝓕.𝔅.chart z.1.1).symm ζ)) (fun ζ => 𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (r i) (a i) (P i) (v i)) (a' i) (u' i) ((𝓕.𝔅.chart z.1.2).symm ζ))
  /-- the values and the remainders at the nodal pairs -/
  hn : ι → FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0
  hn_lim : ∀ e, Tendsto (fun i => hn i e) l (𝓝 (ndIn 𝓕.𝔅 L hB e (𝓕.pZero N hB v₀).1))
  node : ∀ᶠ i in l, ∀ e : FloorNode B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (a i e ≠ 0 → p.1 < glLength (a i e)) →
    𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (r i) (a i) (P i) (v i)) (a' i) (u' i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (nodeL e)) p) = nodeLow β (a i e) (hn i e).1 (hn i e).2 p ∧
    𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (r i) (a i) (P i) (v i)) (a' i) (u' i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (nodeR e)) p) = nodeUp β (a i e) (hn i e).1 (hn i e).2 p
  node_zero : ∀ᶠ i in l, ∀ e : FloorNode B, a i e = 0 → 𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (r i) (a i) (P i) (v i)) (a' i) (u' i) (nodeL e) = (hn i e).1 ∧ 𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (r i) (a i) (P i) (v i)) (a' i) (u' i) (nodeR e) = (hn i e).1
  /-- the remainders at the free punctures -/
  hf : ι → ∀ z : FreePunct B, (frSc N δ B z.1) 0
  hf_lim : ∀ z, Tendsto (fun i => hf i z) l (𝓝 (freeH 𝓕.𝔅 L hB z v₀))
  free : ∀ᶠ i in l, ∀ z : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (r i) (a i) (P i) (v i)) (a' i) (u' i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1) p) = frStd L z.1 ((P i).2 z) p + halfP (hf i z) (upP p)

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-! ## 2. The points of the parameter space -/

/-- **The buildings are glued buildings for parameters which tend to the centre.** -/
theorem exists_params (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) : ∃ p : ι → (𝓕.PSp N hB) 0, Tendsto p l (𝓝 (𝓕.pZero N hB v₀)) ∧ ∀ᶠ i in l, (∀ m, 0 ≤ (p i).1.1 m) ∧
    ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).2 ∈ range L.emb) ∧
      Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i)) := by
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
  obtain ⟨hb, hiso⟩ := BuildingData.exists_glueIso (fun o => ((δ.δ 0).pos o).le) B e4 (isShape_withAngles 𝓕.𝔅 _) 𝓕.𝔅.𝒟 e2 (rfl : (p i).1.1 = p'.1.1) (admissible_withAngles hx)
    (𝓕.𝔅.free_subset_core _) (funext fun c => by rw [e3]) (𝓕.agrees_parO (p i)) (𝓕.agrees_parO p')
    (a := fun ζ => (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).1) (u := glueQ β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1) (a' := C.a' i) (u' := C.u' i)
    (fun q hq hqp => ⟨congrArg Prod.fst (val q hq hqp), glueQ_eq _ (congrArg Prod.snd (val q hq hqp))⟩) hbi
  obtain ⟨Φ⟩ := hiso
  refine ⟨hr0, hb, fun ζ hζ => ?_, ⟨Φ.trans Ψ⟩⟩
  obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep (𝓕.agrees_parO (p i)) ζ
  rw [val q hq fun h => hζ ((glueBuilding_punct (𝓕.agrees_parO (p i)) hx).ge ⟨q, ⟨h, hq⟩, rfl⟩)]
  exact mem_range_self _

/-! ## 3. Convergence in the space of buildings -/

/-- **The member at the centre** is a building, with values in `ℝ × Q`, and isomorphic to `B`. -/
theorem exists_center_member (hβ : IsCutoff β) (hv : IsCenter 𝓕.𝔅 L v₀) : (∀ c, 𝓕.famPar (𝓕.pZero N hB v₀) c ∈ (𝓕.T.F c).O) ∧
    ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (𝓕.pZero N hB v₀).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (𝓕.pZero N hB v₀).1).punct,
        (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (𝓕.pZero N hB v₀).1 ζ).2 ∈ range L.emb) ∧
      Nonempty (Building.Iso (bld hB) ⟨_, _, hb⟩) := by
  have h0 : ∀ c, 𝓕.famPar (𝓕.pZero N hB v₀) c ∈ (𝓕.T.F c).O := fun c => by rw [𝓕.famPar_zero v₀ c]; exact 𝓕.T.zero_mem c
  refine ⟨h0, ?_⟩
  have hj : (fun c => (𝓕.S.G c).𝔡.j (𝓕.parO (𝓕.pZero N hB v₀) c).1.2) = fun c => (Y c).j := funext fun c => by
    have h3 : (𝓕.parO (𝓕.pZero N hB v₀) c).1 = 0 := (optO_val _ (h0 c)).trans (𝓕.famPar_zero v₀ c)
    rw [h3]; exact (𝓕.S.G c).𝔡.j_zero
  have h1 : withAngles δ B 𝓕.𝔅 hB v₀ = B := by
    have h2 : angleOf δ 𝓕.𝔅 hB v₀ = B.angle := funext fun z => funext fun z' => hv.2 z z'
    unfold withAngles
    rw [h2]
  have key : ∀ k : ∀ c, AlmostComplexStructure E2 (Y c).S, k = (fun c => (Y c).j) → ∀ hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (k c),
      ∃ hb : (glueBuilding β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1).IsBuilding 3 (δ.δ 0).δ,
        (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1).punct, (glueMap β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1 ζ).2 ∈ range L.emb) ∧ Nonempty (Building.Iso (bld hB) ⟨_, _, hb⟩) := by
    rintro k rfl hk
    have hb := isBuilding_glueBuilding_center (β := β) hβ hB le_rfl (δ.δ 0).pos hk hv
    refine ⟨hb, fun ζ hζ => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
      have hq' : q ∉ B.punct := fun h => hζ ((glueBuilding_punct hk (mem_glueDom_of_zero rfl rfl)).ge ⟨q, ⟨h, hq⟩, rfl⟩)
      rw [show glueMap β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) hk q) = mapOf δ 𝓕.𝔅 L hB v₀ q from glueMap_zero hk hβ v₀ hq', hv.1 q hq']
      exact mem_range_self _
    · have key : ∀ D : BuildingData H (NodedSurface.sigma Y), ∀ e : D = B, ∀ r : Fin D.top → ℝ, r = 0 →
          ∀ hG : (D.glue 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) r hk (fun ζ => (glueMap β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1 ζ).1) (glueQ β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1)).IsBuilding 3 (δ.δ 0).δ,
          Nonempty (Building.Iso (bld hB) ⟨_, _, hG⟩) := by
        rintro D rfl r hr hG
        have h2 : ∀ p ∉ D.punct, (glueMap β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) hk p)) = (D.a p, L.emb (D.u p)) := fun p hp =>
          (glueMap_zero hk hβ v₀ hp).trans (hv.1 p hp)
        obtain ⟨Φ, -⟩ := exists_centerIso hB 𝓕.𝔅.𝒟 (gluePar_center v₀) hr rfl hk (fun p hp => congrArg Prod.fst (h2 p hp)) (fun p hp => glueQ_eq _ (congrArg Prod.snd (h2 p hp))) hG
        exact ⟨Φ⟩
      exact key _ h1 _ rfl hb
  exact key _ hj _

variable [CompactSpace Q]

/-- **The criterion for convergence in the space of buildings**, in the coordinates of a family of domains. -/
theorem tendsto_orbitTop (hβ : IsCutoff β) (hv : IsCenter 𝓕.𝔅 L v₀) (C : FamConv 𝓕 L β v₀ l αs) {𝒞 : ChartData δ → Prop} {CS : CSPred (buildingUniformizers δ 𝒞)} (D : PolyfoldData (buildingUniformizers δ 𝒞) CS) :
    Tendsto (fun i => buildingClass δ (αs i)) l (@nhds _ (orbitTop D.compatible D.cover) (buildingClass δ (bld hB))) := by
  let _inst := orbitTop D.compatible D.cover
  obtain ⟨p, hp, h1⟩ := C.exists_params hβ
  obtain ⟨hO, hbc, hrc, ⟨Φc⟩⟩ := exists_center_member (𝓕 := 𝓕) hβ hv
  -- a uniformizer at the class of the limit
  obtain ⟨Ψ, q₀, hq₀⟩ := exists_unif_eq D.cover (buildingClass δ (bld hB))
  obtain ⟨Ψ, b, hb, X', hX', h𝒞, rfl⟩ := Ψ
  obtain ⟨Φ₀⟩ : Nonempty (Building.Iso (bld hB) (X'.glued q₀.down.1 q₀.down.2)) := (buildingClass_eq_iff _).1 hq₀.symm
  obtain ⟨f, f0, hf, h2⟩ := X'.hasFamilyTransition 𝓕 L hβ (p₀ := 𝓕.pZero N hB v₀) (mem_glueDom_of_zero rfl rfl) hO hbc hrc q₀.down.2 (Φc.symm.trans Φ₀)
  have h3 : ∀ᶠ i in l, ∃ h : f (p i) ∈ X'.O, Nonempty (Building.Iso (αs i) (X'.glued (f (p i)) h)) := by
    filter_upwards [hp.eventually h2, h1] with i h4 h5
    obtain ⟨h6, hb, h7, ⟨Φ⟩⟩ := h5
    obtain ⟨h8, ⟨Θ⟩⟩ := h4 h6 hb h7
    exact ⟨h8, ⟨Φ.symm.trans Θ⟩⟩
  have h4 : Tendsto (fun i => f (p i)) l (𝓝 q₀.down.1) := by
    rw [← f0]
    exact hf.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, h1.mono fun i h => h.1⟩)
  classical
  let x : ι → X'.Space := fun i => if h : f (p i) ∈ X'.O then ULift.up ⟨f (p i), h⟩ else q₀
  have h5 : Tendsto x l (𝓝 q₀) := by
    have h6 : IsInducing (fun y : X'.Space => y.down.1) := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine h6.tendsto_nhds_iff.2 (h4.congr' (h3.mono fun i h => ?_))
    have e : x i = ULift.up ⟨f (p i), h.choose⟩ := dif_pos h.choose
    exact (congrArg (fun y : X'.Space => y.down.1) e).symm
  have h6 := ((continuous_orbitTop D.compatible D.cover ⟨X'.uniformizer hX', b, hb, X', hX', h𝒞, rfl⟩).tendsto q₀).comp h5
  rw [← hq₀]
  refine h6.congr' ?_
  filter_upwards [h3] with i ⟨h, ⟨Φ⟩⟩
  refine ((buildingClass_eq_iff _).2 ⟨?_⟩).symm
  have e : x i = ULift.up ⟨f (p i), h⟩ := dif_pos h
  exact e ▸ Φ

end FamConv

/-- **The coordinates of a chart are the coordinates of its family of domains.** -/
def ChartConv.toFamConv {X : ChartData δ} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} (C : ChartConv X l αs) : FamConv X.𝓕 X.L X.β X.v₀ l αs :=
  { C with }

end SFT
