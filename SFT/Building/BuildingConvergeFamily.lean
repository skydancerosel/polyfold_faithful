import SFT.Building.BuildingConverge

/-!
# Convergence of buildings in the topology of the space of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and Theorem 3.4; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1,
Proposition 4.9 and Remark 4.10; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, §§7, 9 (the convergence of holomorphic buildings).

* `buildingClass`: the class of a building in the orbit space.
* **`ChartConv X l αs`**: the buildings `α_i` converge along the filter `l` to the building at the centre of the chart data `X`, in the coordinates of `X`: the domains are the glued surfaces for
  parameters which tend to zero; the maps converge in `H³` on the core, and on the necks, at the interfaces and at the free punctures they are given by parameters and remainders which converge in the
  weighted spaces. No condition of the slices (levels at the anchors, constraints at the additional points) is asked.
* `ChartConv.exists_params`: then the `α_i` are glued buildings for parameters which tend to the centre.
* **`ChartConv.tendsto_orbitTop`**: the classes of the `α_i` converge in the topology of the space of buildings.
* Examples and the converse are in `SFT.Building.BuildingConvergeParams`.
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

/-! ## 1. Glued buildings with the same parameters and the same map -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0}

/-- **Two glued data with the same parameters, whose maps agree at the images of the points of `S`**, are isomorphic, and if one is a building, then so is the other. -/
theorem BuildingData.exists_glueIso {κ : ℕ} {δ' : OrbitsStar H → ℝ} (hδ : ∀ o, 0 ≤ δ' o) (D : BuildingData H (NodedSurface.sigma Y))
    {A A' : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2)} (eA : A = A') (hD : ({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).IsShape) (𝒟 : MultiDisks Y)
    {m m' : MultiPar Y} (em : m = m') {r r' : Fin D.top → ℝ} (er : r = r') (ha : ({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).Admissible m r)
    (hc : D.neg ∪ D.mark ∪ D.pos ⊆ 𝒟.core m)
    {k k' : ∀ c, AlmostComplexStructure E2 (Y c).S} (ek : k = k') (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝒟 c).AgreesOn (k' c))
    {a : (𝒟.glued m hk).S → ℝ} {u : (𝒟.glued m hk).S → Q} {a' : (𝒟.glued m' hk').S → ℝ} {u' : (𝒟.glued m' hk').S → Q}
    (h : ∀ q ∈ 𝒟.dom m, q ∉ D.punct → a (𝒟.proj m hk q) = a' (𝒟.proj m' hk' q) ∧ u (𝒟.proj m hk q) = u' (𝒟.proj m' hk' q))
    (hb : (({ D with angle := A' } : BuildingData H (NodedSurface.sigma Y)).glue 𝒟 m' r' hk' a' u').IsBuilding κ δ') :
    ∃ hb' : (({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).glue 𝒟 m r hk a u).IsBuilding κ δ', Nonempty (Building.Iso (⟨_, _, hb'⟩ : Building H κ δ') ⟨_, _, hb⟩) := by
  subst eA em er ek
  set D₁ : BuildingData H (NodedSurface.sigma Y) := { D with angle := A }
  have hr : (D₁.glue 𝒟 m r hk a' u').Rel (D₁.glue 𝒟 m r hk a u) := by
    have key : ∀ x ∉ (D₁.glue 𝒟 m r hk a' u').punct, a x = a' x ∧ u x = u' x := fun x hx => by
      obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk x
      refine h q hq fun hp => hx ?_
      rw [hD.glue_punct hk ha hc]
      exact ⟨q, ⟨hp, hq⟩, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => (key x hx).2, 0, fun x hx => (key x hx).1.trans (add_zero _).symm⟩
  have hb' := hb.congr hδ hr rfl rfl
  exact ⟨hb', ⟨Building.Iso.ofRel (NodedSurface.Iso.refl _) (by rw [BuildingData.pull_refl]; exact hr.symm)⟩⟩

end Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. Convergence in the coordinates of a chart -/

variable (δ) in
/-- The class of a building in the orbit space. -/
def buildingClass (α : Building H 3 (δ.δ 0).δ) : (buildings δ).OrbitSpace := (buildings δ).π (α, none)

theorem buildingClass_eq_iff {α α' : Building H 3 (δ.δ 0).δ} (m : BuildingName δ) : buildingClass δ α = (buildings δ).π (α', m) ↔ Nonempty (Building.Iso α α') :=
  namedBuildings_π_eq_iff _ _ _ _ _

section Params

variable (X : ChartData δ)

/-- The parameters of the glued surfaces, from the parameters of the interfaces, of the nodal pairs, of the maps at the punctures and of the structures. -/
def ChartData.parPt (r : Fin X.B.top → ℝ) (a : FloorNode X.B → ℂ) (P : NPar X.B) (v : X.𝓕.DefPar) : X.Sp 0 := ((r, a, ZSp.mk P 0), v)

/-- The map `(a', u')` on the glued surface, read on `S`, without the shifts of the floors. -/
def ChartData.readMap (p : X.Sp 0) (a' : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S → ℝ) (u' : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S → Q)
    (q : (NodedSurface.sigma X.Y).S) : Tgt X.N :=
  (a' (ChartData.pr p q) - gluedShift p.1.1 (flo X.hB q), X.L.emb (u' (ChartData.pr p q)))

/-- The glued data with the map `(a', u')`. -/
def ChartData.gluedData (p : X.Sp 0) (a' : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S → ℝ) (u' : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S → Q) :
    BuildingData H (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)) :=
  (withAngles δ X.B X.𝓕.𝔅 X.hB p.1.2.2).glue X.𝓕.𝔅.𝒟 (gluePar p.1) p.1.1 (X.𝓕.agrees_parO p) a' u'

/-- **The buildings `α_i` converge to the building at the centre of `X`, in the coordinates of `X`.** The domains are glued surfaces with parameters `r_i, a_i, v_i → 0`; the maps are `w_i` on `S`, up to a
shift of every floor. On the core the `w_i` converge in `H³`: off the discs `{s ≥ 2}` they agree with elements of the space of maps which converge. At every interface pair, every nodal pair and every free
puncture `w_i` has asymptotic constants and a remainder, on the whole neck or half-cylinder, which converge to those of the map `v₀` at the centre in the weighted spaces `H^{3,δ₀}`. -/
structure ChartConv {ι : Type*} (l : Filter ι) (αs : ι → Building H 3 (δ.δ 0).δ) where
  /-- the parameters of the interfaces -/
  r : ι → Fin X.B.top → ℝ
  /-- the parameters of the nodal pairs inside the floors -/
  a : ι → FloorNode X.B → ℂ
  /-- the constants and phases at the punctures -/
  P : ι → NPar X.B
  /-- the parameters of the structures on the domains -/
  v : ι → X.𝓕.DefPar
  r_nonneg : ∀ᶠ i in l, ∀ m, 0 ≤ r i m
  r_lim : Tendsto r l (𝓝 0)
  a_lim : Tendsto a l (𝓝 0)
  P_lim : Tendsto P l (𝓝 (ZSp.par X.v₀))
  v_lim : Tendsto v l (𝓝 0)
  /-- the maps on the glued surfaces -/
  a' : ∀ i, (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar (X.parPt (r i) (a i) (P i) (v i)).1) (X.𝓕.agrees_parO (X.parPt (r i) (a i) (P i) (v i)))).S → ℝ
  u' : ∀ i, (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar (X.parPt (r i) (a i) (P i) (v i)).1) (X.𝓕.agrees_parO (X.parPt (r i) (a i) (P i) (v i)))).S → Q
  iso : ∀ᶠ i in l, ∃ hb : (X.gluedData _ (a' i) (u' i)).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i))
  /-- the maps on the core -/
  core : ι → ((endSystem δ X.hB).sp (Tgt X.N) 3 (by norm_num)) 0
  core₀ : ((endSystem δ X.hB).sp (Tgt X.N) 3 (by norm_num)) 0
  core_lim : Tendsto core l (𝓝 core₀)
  core_eq : ∀ᶠ i in l, ∀ y ∉ deep X.𝓕.𝔅 X.hB 2, (endSystem δ X.hB).ev (Tgt X.N) (by norm_num) 0 y (core i) = X.readMap _ (a' i) (u' i) y
  core₀_eq : ∀ y ∉ deep X.𝓕.𝔅 X.hB 2, (endSystem δ X.hB).ev (Tgt X.N) (by norm_num) 0 y core₀ = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y
  /-- the remainders at the interface pairs -/
  hi : ι → ∀ z : IfacePair X.B, (WeightedOrbit.sc (ifaceOrb δ X.L X.hB z)) 0
  hi_lim : ∀ z, Tendsto (fun i => hi i z) l (𝓝 (ifaceH X.𝓕.𝔅 X.L X.hB z X.v₀))
  iface : ∀ᶠ i in l, ∀ z : IfacePair X.B, IsIfaceVal X.β (ifaceOrb δ X.L X.hB z) (X.L.emb ∘ X.L.γ z.1.1) (r i (ifaceIdx X.hB z)) ((P i).1 z) (hi i z)
    (fun ζ => X.readMap _ (a' i) (u' i) ((X.𝓕.𝔅.chart z.1.1).symm ζ)) (fun ζ => X.readMap _ (a' i) (u' i) ((X.𝓕.𝔅.chart z.1.2).symm ζ))
  /-- the values and the remainders at the nodal pairs -/
  hn : ι → FloorNode X.B → (nvSc X.N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0
  hn_lim : ∀ e, Tendsto (fun i => hn i e) l (𝓝 (ndIn X.𝓕.𝔅 X.L X.hB e X.center.1))
  node : ∀ᶠ i in l, ∀ e : FloorNode X.B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (a i e ≠ 0 → p.1 < glLength (a i e)) →
    X.readMap _ (a' i) (u' i) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (nodeL e)) p) = nodeLow X.β (a i e) (hn i e).1 (hn i e).2 p ∧
    X.readMap _ (a' i) (u' i) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (nodeR e)) p) = nodeUp X.β (a i e) (hn i e).1 (hn i e).2 p
  node_zero : ∀ᶠ i in l, ∀ e : FloorNode X.B, a i e = 0 → X.readMap _ (a' i) (u' i) (nodeL e) = (hn i e).1 ∧ X.readMap _ (a' i) (u' i) (nodeR e) = (hn i e).1
  /-- the remainders at the free punctures -/
  hf : ι → ∀ z : FreePunct X.B, (frSc X.N δ X.B z.1) 0
  hf_lim : ∀ z, Tendsto (fun i => hf i z) l (𝓝 (freeH X.𝓕.𝔅 X.L X.hB z X.v₀))
  free : ∀ᶠ i in l, ∀ z : FreePunct X.B, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    X.readMap _ (a' i) (u' i) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart z.1) p) = frStd X.L z.1 ((P i).2 z) p + halfP (hf i z) (upP p)

end Params

namespace ChartConv

variable {X : ChartData δ} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-! ## 3. The points of the parameter space -/

/-- **The buildings are glued buildings for parameters which tend to the centre.** -/
theorem exists_params (C : ChartConv X l αs) : ∃ p : ι → X.Sp 0, Tendsto p l (𝓝 X.center) ∧ ∀ᶠ i in l, (∀ m, 0 ≤ (p i).1.1 m) ∧
    ∃ hb : (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1).punct, (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1 ζ).2 ∈ range X.L.emb) ∧
      Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i)) := by
  obtain ⟨V, hV, hA⟩ := exists_assembled_tendsto (𝔅 := X.𝓕.𝔅) (L := X.L) (hB := X.hB) X.v₀ C.core_lim C.core_eq C.core₀_eq C.P_lim C.hi_lim C.hn_lim C.hf_lim
  let p : ι → X.Sp 0 := fun i => ((C.r i, C.a i, V i), C.v i)
  have hp : Tendsto p l (𝓝 X.center) := (C.r_lim.prodMk_nhds (C.a_lim.prodMk_nhds hV)).prodMk_nhds C.v_lim
  have hg : ∀ᶠ i in l, (p i).1 ∈ glueOpen X.hB := hp.eventually (((isOpen_glueOpen X.hB).preimage continuous_fst).mem_nhds (ChartData.mem_glueDom X.center_mem).1)
  refine ⟨p, hp, ?_⟩
  filter_upwards [hg, hA, C.iface, C.node, C.node_zero, C.free, C.r_nonneg, C.iso] with i h1 h2 h3 h4 h5 h6 hr0 ⟨hbi, ⟨Ψ⟩⟩
  have hx : (p i).1 ∈ glueDom X.hB := ⟨h1, hr0⟩
  have hpar : ZSp.par (V i) = C.P i := h2.par
  obtain ⟨-, -, key⟩ := h2.glueAt_eq (x := (p i).1) X.hβ hx h3 h4 h5 h6
  have key := key _ (X.𝓕.agrees_parO (p i))
  -- the parameters are the same
  let p' : X.Sp 0 := X.parPt (C.r i) (C.a i) (C.P i) (C.v i)
  have eP : ∀ z, ifPar X.hB z (p i).1.2.2 = ifPar X.hB z p'.1.2.2 := fun z => congrFun (congrArg Prod.fst hpar) z
  have e1 : ∀ e, glPar (p i).1 e = glPar p'.1 e := fun e => by
    unfold glPar
    split_ifs with h h'
    · rw [eP]; rfl
    · rfl
    · rfl
  have e2 : gluePar (p i).1 = gluePar p'.1 := funext fun c => Subtype.ext (funext fun e => by simp only [gluePar, e1])
  have e3 : X.𝓕.parO (p i) = X.𝓕.parO p' := funext fun c => by
    have h7 : X.𝓕.famPar (p i) c = X.𝓕.famPar p' c := Prod.ext (funext fun e => e1 _) rfl
    unfold BuildingFamily.parO; rw [h7]
  have e4 : angleOf δ X.𝓕.𝔅 X.hB (p i).1.2.2 = angleOf δ X.𝓕.𝔅 X.hB p'.1.2.2 := funext fun z => funext fun z' => Set.ext fun w => by
    rw [mem_angleOf, mem_angleOf]
    exact exists_congr fun h => by rw [show (ZSp.par (p i).1.2.2).1 ⟨(z, z'), h⟩ = (ZSp.par p'.1.2.2).1 ⟨(z, z'), h⟩ from eP _]
  -- the values
  have val : ∀ q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p i).1), q ∉ X.B.punct →
      glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1 (MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar (p i).1) (X.𝓕.agrees_parO (p i)) q) =
        (C.a' i (ChartData.pr p' q), X.L.emb (C.u' i (ChartData.pr p' q))) := fun q hq hqp => by
    refine (key q hq hqp).trans (Prod.ext ?_ rfl)
    exact sub_add_cancel _ _
  obtain ⟨hb, hiso⟩ := BuildingData.exists_glueIso (fun o => ((δ.δ 0).pos o).le) X.B e4 (isShape_withAngles X.𝓕.𝔅 _) X.𝓕.𝔅.𝒟 e2 (rfl : (p i).1.1 = p'.1.1) (admissible_withAngles hx)
    (X.𝓕.𝔅.free_subset_core _) (funext fun c => by rw [e3]) (X.𝓕.agrees_parO (p i)) (X.𝓕.agrees_parO p')
    (a := fun ζ => (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1 ζ).1) (u := glueQ X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1) (a' := C.a' i) (u' := C.u' i)
    (fun q hq hqp => ⟨congrArg Prod.fst (val q hq hqp), glueQ_eq _ (congrArg Prod.snd (val q hq hqp))⟩) hbi
  obtain ⟨Φ⟩ := hiso
  refine ⟨hr0, hb, fun ζ hζ => ?_, ⟨Φ.trans Ψ⟩⟩
  obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep (X.𝓕.agrees_parO (p i)) ζ
  rw [val q hq fun h => hζ ((glueBuilding_punct (X.𝓕.agrees_parO (p i)) hx).ge ⟨q, ⟨h, hq⟩, rfl⟩)]
  exact mem_range_self _

/-! ## 4. Convergence in the space of buildings -/

variable [CompactSpace Q]

/-- **The criterion for convergence in the space of buildings**: if the buildings `α_i` converge to the building at the centre of `X` in the coordinates of `X`, then their classes converge to its class in the
topology of the space of buildings. -/
theorem tendsto_orbitTop (C : ChartConv X l αs) {𝒞 : ChartData δ → Prop} {CS : CSPred (buildingUniformizers δ 𝒞)} (D : PolyfoldData (buildingUniformizers δ 𝒞) CS) :
    Tendsto (fun i => buildingClass δ (αs i)) l (@nhds _ (orbitTop D.compatible D.cover) (buildingClass δ (bld X.hB))) := by
  let _inst := orbitTop D.compatible D.cover
  obtain ⟨p, hp, h1⟩ := C.exists_params
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  -- a uniformizer at the class of the limit
  obtain ⟨Ψ, q₀, hq₀⟩ := exists_unif_eq D.cover (buildingClass δ (bld X.hB))
  obtain ⟨Ψ, b, hb, X', hX', h𝒞, rfl⟩ := Ψ
  obtain ⟨Φ₀⟩ : Nonempty (Building.Iso (bld X.hB) (X'.glued q₀.down.1 q₀.down.2)) := (buildingClass_eq_iff _).1 hq₀.symm
  obtain ⟨f, f0, hf, h2⟩ := X'.hasFamilyTransition X.𝓕 X.L X.hβ (ChartData.mem_glueDom X.center_mem) (ChartData.goodAt X.center_mem).param (ChartData.isBuilding X.center_mem)
    (ChartData.mem_range X.center_mem) q₀.down.2 (Φc.symm.trans Φ₀)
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

/-- The same for the topology of the theorem on the space of buildings. -/
theorem tendsto_buildings (C : ChartConv X l αs) :
    Tendsto (fun i => buildingClass δ (αs i)) l (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ (bld X.hB))) := C.tendsto_orbitTop (buildingsData δ)

end ChartConv

end SFT
