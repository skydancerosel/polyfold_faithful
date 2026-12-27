import SFT.Building.FamConvChange
import SFT.Building.PiecesNearWalkFix
import SFT.Building.CRSection

/-!
# Convergence in the coordinates of another family: the points of the domains

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10 and 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19 and Section 3.3.

The isomorphisms between the buildings of two families near a common centre are near the isomorphism of the centres, on compact sets off the nodal points.  Therefore the support of `∂̄ q_i` can be read in the coordinates of either family.

* `exists_center_iso`: the isomorphism from `B` to the member at the centre maps `y` to `[y]`;
* `FamConv.exists_of_params`: glued buildings converge in the coordinates of the family, with isomorphisms which map `[y]` to `[y]`;
* **`FamTarget.exists_transition_all`**: the transition near the centre, with isomorphisms which are chosen before the sets `K`, `U'`;
* **`FamTarget.exists_transition_near`**: the isomorphisms of the transition map the image of a compact set `K` off the nodal points into the image of any given neighbourhood of `Φ(K)`;
* `Building.HolAt`: holomorphic at a point;
* **`FamConv.change_holOff`**: if `∂̄ q_i` vanishes off the cores of the components which are not trivial cylinders, in the coordinates of one family, then also in the coordinates of the other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck SFT.Filler

noncomputable section

namespace SFT

/-- `BuildingData.exists_glueIso` with the isomorphism: it maps `[q]` to `[q]`. -/
theorem BuildingData.exists_glueIso_proj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0}
    {κ : ℕ} {δ' : OrbitsStar H → ℝ} (hδ : ∀ o, 0 ≤ δ' o) (D : BuildingData H (NodedSurface.sigma Y))
    {A A' : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2)} (eA : A = A') (hD : ({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).IsShape) (𝒟 : MultiDisks Y)
    {m m' : MultiPar Y} (em : m = m') {r r' : Fin D.top → ℝ} (er : r = r') (ha : ({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).Admissible m r)
    (hc : D.neg ∪ D.mark ∪ D.pos ⊆ 𝒟.core m)
    {k k' : ∀ c, AlmostComplexStructure E2 (Y c).S} (ek : k = k') (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝒟 c).AgreesOn (k' c))
    {a : (𝒟.glued m hk).S → ℝ} {u : (𝒟.glued m hk).S → Q} {a' : (𝒟.glued m' hk').S → ℝ} {u' : (𝒟.glued m' hk').S → Q}
    (h : ∀ q ∈ 𝒟.dom m, q ∉ D.punct → a (𝒟.proj m hk q) = a' (𝒟.proj m' hk' q) ∧ u (𝒟.proj m hk q) = u' (𝒟.proj m' hk' q))
    (hb : (({ D with angle := A' } : BuildingData H (NodedSurface.sigma Y)).glue 𝒟 m' r' hk' a' u').IsBuilding κ δ') :
    ∃ hb' : (({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).glue 𝒟 m r hk a u).IsBuilding κ δ', ∃ Θ : Building.Iso (⟨_, _, hb'⟩ : Building H κ δ') ⟨_, _, hb⟩, ∀ q, Θ.φ.φ (𝒟.proj m hk q) = 𝒟.proj m' hk' q := by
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
  exact ⟨hb', Building.Iso.ofRel (NodedSurface.Iso.refl _) (by rw [BuildingData.pull_refl]; exact hr.symm), fun _ => rfl⟩

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S} {P' F' : Set (NodedSurface.sigma Y').S}


section Center

variable {P₀ : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0}

/-- **The member at the centre** is a building, with values in `ℝ × Q`, and isomorphic to `B`; the isomorphism maps `y` to `[y]`. -/
theorem exists_center_iso (hβ : IsCutoff β) (hv : IsCenter 𝓕.𝔅 L v₀) : (∀ c, 𝓕.famPar (𝓕.pZero N hB v₀) c ∈ (𝓕.T.F c).O) ∧
    ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (𝓕.pZero N hB v₀).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (𝓕.pZero N hB v₀).1).punct,
        (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (𝓕.pZero N hB v₀).1 ζ).2 ∈ range L.emb) ∧
      ∃ Θ : Building.Iso (bld hB) ⟨_, _, hb⟩, ∀ y, Θ.φ.φ y = 𝓕.prP (𝓕.pZero N hB v₀) y := by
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
        (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1).punct, (glueMap β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1 ζ).2 ∈ range L.emb) ∧ ∃ Θ : Building.Iso (bld hB) ⟨_, _, hb⟩, ∀ y, Θ.φ.φ y = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) hk y := by
    rintro k rfl hk
    have hb := isBuilding_glueBuilding_center (β := β) hβ hB le_rfl (δ.δ 0).pos hk hv
    refine ⟨hb, fun ζ hζ => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
      have hq' : q ∉ B.punct := fun h => hζ ((glueBuilding_punct hk (mem_glueDom_of_zero rfl rfl)).ge ⟨q, ⟨h, hq⟩, rfl⟩)
      rw [show glueMap β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) hk q) = mapOf δ 𝓕.𝔅 L hB v₀ q from glueMap_zero hk hβ v₀ hq', hv.1 q hq']
      exact mem_range_self _
    · have key : ∀ D : BuildingData H (NodedSurface.sigma Y), ∀ e : D = B, ∀ r : Fin D.top → ℝ, r = 0 →
          ∀ hG : (D.glue 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) r hk (fun ζ => (glueMap β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1 ζ).1) (glueQ β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1)).IsBuilding 3 (δ.δ 0).δ,
          ∃ Θ : Building.Iso (bld hB) ⟨_, _, hG⟩, ∀ y, Θ.φ.φ y = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) hk y := by
        rintro D rfl r hr hG
        have h2 : ∀ p ∉ D.punct, (glueMap β 𝓕.𝔅 L hk (𝓕.pZero N hB v₀).1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) hk p)) = (D.a p, L.emb (D.u p)) := fun p hp =>
          (glueMap_zero hk hβ v₀ hp).trans (hv.1 p hp)
        exact exists_centerIso hB 𝓕.𝔅.𝒟 (gluePar_center v₀) hr rfl hk (fun p hp => congrArg Prod.fst (h2 p hp)) (fun p hp => glueQ_eq _ (congrArg Prod.snd (h2 p hp))) hG
      exact key _ h1 _ rfl hb
  exact key _ hj _

open FamConv in
/-- **Glued buildings for parameters which tend to the centre converge in the coordinates of the family**, and the isomorphisms to the glued buildings map `[y]` to `[y]`. -/
theorem FamConv.exists_of_params (hβ : IsCutoff β) {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} {p : ι → (𝓕.PSp N hB) 0} (hp : Tendsto p l (𝓝 (𝓕.pZero N hB v₀)))
    (h : ∀ᶠ i in l, (∀ m, 0 ≤ (p i).1.1 m) ∧ ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).2 ∈ range L.emb) ∧
      Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i))) : ∃ C : FamConv 𝓕 L β v₀ l αs, (∀ i, C.r i = (p i).1.1 ∧ gluePar (C.pp i).1 = gluePar (p i).1) ∧
      (∀ᶠ i in l, ∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p i).1), q ∉ B.punct → glueAt β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 q = (C.a' i (𝓕.prP (C.pp i) q), L.emb (C.u' i (𝓕.prP (C.pp i) q)))) ∧ ∀ᶠ i in l,
      ∀ hb₀ : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).IsBuilding 3 (δ.δ 0).δ)
        (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕.prP (C.pp i) y) = 𝓕.prP (p i) y := by
  let Ok : ι → Prop := fun i => (p i).1 ∈ glueDom hB ∧ (∀ m, 0 ≤ (p i).1.1 m) ∧ ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).2 ∈ range L.emb
  have hok : ∀ᶠ i in l, Ok i := by
    filter_upwards [h, hp.eventually (((isOpen_glueOpen hB).preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1)] with i h1 h2
    exact ⟨⟨h2, h1.1⟩, h1.1, h1.2.choose_spec.1⟩

  let _ := hB.fintypeFree
  have hv : Tendsto (fun i => (p i).1.2.2) l (𝓝 v₀) := ((continuous_snd.comp (continuous_snd.comp continuous_fst)).tendsto (𝓕.pZero N hB v₀)).comp hp
  have cont : ∀ {F : ScBanach} {f : (ZSp δ hB N) 0 → F 0}, IsScSmooth (E := ZSp δ hB N) (F := F) univ f → Tendsto (fun i => f (p i).1.2.2) l (𝓝 (f v₀)) :=
    fun hf => ((continuousOn_of_isScSmooth hf).continuousAt univ_mem).tendsto.comp hv
  obtain ⟨c, hc, hc'⟩ := exists_coreMapT 𝓕.𝔅 L hB
  let p' : ι → (𝓕.PSp N hB) 0 := fun i => 𝓕.parPt (p i).1.1 (p i).1.2.1 (ZSp.par (p i).1.2.2) (p i).2
  -- the parameters are the same
  have eP : ∀ i z, ifPar hB z (p i).1.2.2 = ifPar hB z (p' i).1.2.2 := fun _ _ => rfl
  have e1 : ∀ i e, glPar (p i).1 e = glPar (p' i).1 e := fun i e => by
    unfold glPar
    split_ifs with h h'
    · rw [eP]; rfl
    · rfl
    · rfl
  have e2 : ∀ i, gluePar (p i).1 = gluePar (p' i).1 := fun i => funext fun c => Subtype.ext (funext fun e => by simp only [gluePar, e1])
  have e3 : ∀ i, 𝓕.parO (p i) = 𝓕.parO (p' i) := fun i => funext fun c => by
    have h7 : 𝓕.famPar (p i) c = 𝓕.famPar (p' i) c := Prod.ext (funext fun e => e1 _ _) rfl
    unfold BuildingFamily.parO; rw [h7]
  have e4 : ∀ i, angleOf δ 𝓕.𝔅 hB (p i).1.2.2 = angleOf δ 𝓕.𝔅 hB (p' i).1.2.2 := fun i => funext fun z => funext fun z' => Set.ext fun w => by
    rw [mem_angleOf, mem_angleOf]
    exact exists_congr fun h => by rw [show (ZSp.par (p i).1.2.2).1 ⟨(z, z'), h⟩ = (ZSp.par (p' i).1.2.2).1 ⟨(z, z'), h⟩ from eP _ _]
  have tr := fun i => MultiDisks.exists_transport 𝓕.𝔅.𝒟 (e2 i) (funext fun c => by rw [e3]) (𝓕.agrees_parO (p i)) (𝓕.agrees_parO (p' i))
    (fun ζ => (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).1) (glueQ β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1)
  choose a' u' tr using tr
  have hw : ∀ i, Ok i → ∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p i).1), q ∉ B.punct →
      glueAt β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 q = tShift (gluedShift (p i).1.1 (flo hB q)) (𝓕.readMap (δ := δ) (hB := hB) L (p' i) (a' i) (u' i) q) := fun i ho q hq hqp => by
    have h1 : MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (p i).1) (𝓕.agrees_parO (p i)) q ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).punct := fun h =>
      hqp (((isShape_withAngles 𝓕.𝔅 _).proj_mem_glue_punct (𝓕.agrees_parO (p i)) (admissible_withAngles ho.1) (𝓕.𝔅.free_subset_core _) hq).1 h)
    obtain ⟨y, hy⟩ := ho.2.2 _ h1
    refine Prod.ext ?_ ?_
    · exact ((sub_add_cancel _ _).trans (tr i q).1).symm
    · exact hy.symm.trans (congrArg L.emb ((glueQ_eq _ hy.symm).symm.trans (tr i q).2.symm))
  have hlen := eventually_long hp
  have co := fun i (ho : Ok i) (h : ∀ j, pairGl (p i).1 j ≠ 0 → 6 < glLength (pairGl (p i).1 j)) => glueAt_coords hβ (𝓕.agrees_parO (p i)) ho.1 h (hw i ho)
  have giso : ∀ i, Ok i → ∀ hb₀ : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (p' i) (a' i) (u' i)).IsBuilding 3 (δ.δ 0).δ)
      (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕.prP (p' i) y) = 𝓕.prP (p i) y := fun i ho hb₀ =>
    BuildingData.exists_glueIso_proj (fun o => ((δ.δ 0).pos o).le) B (e4 i).symm (isShape_withAngles 𝓕.𝔅 (p' i).1.2.2) 𝓕.𝔅.𝒟 (e2 i).symm (rfl : (p' i).1.1 = (p i).1.1)
      (e2 i ▸ admissible_withAngles ho.1) (𝓕.𝔅.free_subset_core _) (funext fun c => by rw [e3]) (𝓕.agrees_parO (p' i)) (𝓕.agrees_parO (p i))
      (a := a' i) (u := u' i) (a' := fun ζ => (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).1) (u' := glueQ β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1)
      (fun q _ _ => tr i q) hb₀
  refine ⟨{ r := fun i => (p i).1.1
            a := fun i => (p i).1.2.1
            P := fun i => ZSp.par (p i).1.2.2
            v := fun i => (p i).2
            r_nonneg := hok.mono fun i ho => ho.1.2
            r_lim := ((continuous_fst.comp continuous_fst).tendsto (𝓕.pZero N hB v₀)).comp hp
            a_lim := ((continuous_fst.comp (continuous_snd.comp continuous_fst)).tendsto (𝓕.pZero N hB v₀)).comp hp
            P_lim := (continuous_fst.tendsto v₀).comp hv
            v_lim := (continuous_snd.tendsto (𝓕.pZero N hB v₀)).comp hp
            a' := a'
            u' := u'
            iso := ?_
            core := fun i => c (p i).1.2.2
            core₀ := c v₀
            core_lim := cont hc
            core_eq := ?_
            core₀_eq := fun y hy => (hc' _ y hy).symm
            hi := fun i z => ifaceH 𝓕.𝔅 L hB z (p i).1.2.2
            hi_lim := fun z => cont (isScSmooth_ifaceH 𝓕.𝔅 L hB z)
            iface := (hlen.and hok).mono fun i h => (co i h.2 h.1).2.1
            hn := fun i e => ndIn 𝓕.𝔅 L hB e (p i).1
            hn_lim := fun e => ((continuousOn_of_isScSmooth (isScSmooth_ndIn 𝓕.𝔅 L hB e)).continuousAt univ_mem).tendsto.comp ((continuous_fst.tendsto (𝓕.pZero N hB v₀)).comp hp)
            node := (hlen.and hok).mono fun i h => (co i h.2 h.1).2.2.1
            node_zero := (hlen.and hok).mono fun i h => (co i h.2 h.1).2.2.2.1
            hf := fun i z => freeH 𝓕.𝔅 L hB z (p i).1.2.2
            hf_lim := fun z => cont (isScSmooth_freeH 𝓕.𝔅 L hB z)
            free := (hlen.and hok).mono fun i h => (co i h.2 h.1).2.2.2.2 }, fun i => ⟨rfl, (e2 i).symm⟩, hok.mono fun i ho q hq hqp => ?_, hok.mono fun i ho => giso i ho⟩
  · filter_upwards [h, hok] with i ⟨_, hb₀, _, ⟨Φ⟩⟩ ho
    obtain ⟨hb, Ψ, -⟩ := giso i ho hb₀
    exact ⟨hb, ⟨Ψ.trans Φ⟩⟩
  · filter_upwards [hlen, hok] with i h ho y hy
    exact (hc' _ y hy).symm.trans ((co i ho h).1 y hy).2
  · exact (hw i ho q hq hqp).trans (Prod.ext (sub_add_cancel _ _) rfl)

end Center

/-- For the parameter `0` every point represents a point of the glued surface. -/
lemma dom_zero {𝒟 : MultiDisks Y} : MultiDisks.dom 𝒟 0 = univ := eq_univ_of_forall fun p => MultiDisks.core_subset_dom (𝒟 := 𝒟) (a := 0) fun _ hx => absurd rfl hx

namespace BuildingFamily.MovedPoints

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'} {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}
  {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks]

/-- **The isomorphisms `φ_p` on a compact set `K` off the nodal points**: if `φ_{p₀}` maps the points of `K` into `U'`, then for `p` near `p₀` every `φ_p[y]`, `y ∈ K`, has a representative in `U'`. -/
theorem eventually_near (M : MovedPoints D K' hP) {K : Set (NodedSurface.sigma Y).S} (hK : IsCompact K) (hKn : Disjoint K (NodedSurface.sigma Y).nodalPts) {U' : Set (NodedSurface.sigma Y').S} (hU' : IsOpen U')
    (hd : ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ K → y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c))
    (h : ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ K → ∀ q, q ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p₀, M.x p₀) c))) → S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) q → (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ U') :
    ∀ᶠ p in 𝓝 p₀, ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ K → ∃ q, (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ U' ∧
      (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y := by
  refine eventually_all.2 fun c => ?_
  have hKc : IsCompact {y : (Y c).S | (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ K} := (Topology.IsClosedEmbedding.sigmaMk (σ := fun c => (Y c).S)).isCompact_preimage hK
  refine hKc.eventually_forall_of_forall_eventually (x₀ := p₀) (P := fun p y => ∃ q, (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ U' ∧
      (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y) fun y hy => ?_
  have hn : y ∉ nodalPts (Y c) := fun h1 => disjoint_left.1 hKn hy (mem_nodalPts_sigma.2 h1)
  obtain ⟨Φ, h1, -, h3⟩ := (M.smoothIsoAt_theta M.mem_U c).lifts y (hd c y hy) hn
  have hi : ∀ p ∈ M.U, ∀ ζ, (D.g c).inv (D.tau K' (p, M.x p) c) ((D.g c).φ (D.tau K' (p, M.x p) c) ζ) = ζ := fun p hp => (PtGerm.inv_apply (D.g c) (M.germ p hp _ (M.mem_V p hp) c)).1
  have h4 := h3.self_of_nhds
  have h5 := h c y hy _ h4.1 (M.start_inv ((congrArg _ h4.2).trans (hi p₀ M.mem_U _)).symm)
  have hθ : Tendsto (fun z : (𝓕.PSp N hB) 0 × (Y c).S => (M.theta z.1 c, z.2)) (𝓝 (p₀, y)) (𝓝 (M.theta p₀ c, y)) :=
    ((M.continuousAt_theta M.mem_U c).tendsto.comp (continuous_fst.tendsto (p₀, y))).prodMk_nhds (continuous_snd.tendsto (p₀, y))
  have h7 : Tendsto (fun z : (𝓕.PSp N hB) 0 × (Y c).S => (⟨D.e c, Φ (M.theta z.1 c, z.2)⟩ : (NodedSurface.sigma Y').S)) (𝓝 (p₀, y)) (𝓝 ⟨D.e c, Φ (M.theta p₀ c, y)⟩) :=
    ((isOpenEmbedding_pieceMk (Y := Y') (D.e c)).continuous.tendsto _).comp (h1.self_of_nhds.continuousAt.tendsto.comp hθ)
  filter_upwards [h3, h7.eventually (hU'.mem_nhds h5), (continuous_fst.tendsto (p₀, y)).eventually (M.isOpen_U.mem_nhds M.mem_U)] with z a1 a2 a3
  exact ⟨_, a2, (congrArg _ a1.2).trans (hi z.1 a3 _)⟩

end BuildingFamily.MovedPoints

namespace FamTarget

variable {𝓕' : BuildingFamily B' P' F'} {L' : BaseLoops B' N'} {β' : ℝ → ℝ} {hβ' : IsCutoff β'} {v₀' : (ZSp δ hB' N') 0} (𝔗 : FamTarget 𝓕' L' hβ' v₀')

variable [CompactSpace Q]

include 𝔗 in
/-- **The transition near the centre**, with the positions of the points. The parameters `f p` and the isomorphisms, which are described by `G`, are chosen first. Then for every compact set `K` off the nodal points and every open set `U'` which contains `Φ(K)` these isomorphisms map `[y]`, `y ∈ K`, to `[y']` with `y' ∈ U'`, for `p` near the centre. -/
theorem exists_transition_all (𝓕 : BuildingFamily B P F₀) (L : BaseLoops B N) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (Φ : Building.Iso (bld hB) (bld hB')) :
    ∃ (O : Set ((𝓕.PSp N hB) 0)) (f : (𝓕.PSp N hB) 0 → (𝓕'.PSp N' hB') 0) (G : ∀ p : (𝓕.PSp N hB) 0, (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).Iso (MultiDisks.glued 𝓕'.𝔅.𝒟 (gluePar (f p).1) (𝓕'.agrees_parO (f p))) → Prop),
      IsOpen O ∧ 𝓕.pZero N hB v₀ ∈ O ∧ f (𝓕.pZero N hB v₀) = 𝓕'.pZero N' hB' v₀' ∧
      IsScSmooth (E := 𝓕.PSp N hB) (F := 𝓕'.PSp N' hB') (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧
      (∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
        (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) →
        (∀ m, 0 ≤ (f p).1.1 m) ∧ ∃ hb' : (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1).IsBuilding 3 (δ.δ 0).δ,
          (∀ ζ ∉ (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1).punct, (glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1 ζ).2 ∈ range L'.emb) ∧
          ∃ Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩, G p Ψ.φ) ∧
      ∀ {K : Set (NodedSurface.sigma Y).S}, IsCompact K → Disjoint K (NodedSurface.sigma Y).nodalPts → ∀ {U' : Set (NodedSurface.sigma Y').S}, IsOpen U' → (∀ y ∈ K, Φ.φ.φ y ∈ U') →
        ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ e, G p e → ∀ y ∈ K, ∃ y' ∈ U', e.φ (𝓕.prP p y) = 𝓕'.prP (f p) y' := by
  have hPs : Disjoint P' B'.special := 𝔗.pts_eq ▸ disjoint_left.2 fun z hz => (𝔗.con z (Finset.mem_coe.1 hz)).1
  have hPf : P'.Finite := 𝔗.pts_eq ▸ 𝔗.K.pts.finite_toSet
  have hfin : ∀ c, Finite (markedPieces B' P' c).marks := fun c => (admissible_markedPieces hB' hPf hPs c).finite
  let _ : ∀ c, Fintype (markedPieces B' P' c).marks := fun c => Fintype.ofFinite _
  have hA := 𝔗.anchor_off
  let g' : ∀ c, MovingGerm (𝓕'.T.F c) := 𝓕'.T.movingGerm
  -- the two centres
  obtain ⟨hO, hb₀, hv₀, Φ₁, hΦ₁⟩ := exists_center_iso (𝓕 := 𝓕) (L := L) (β := β) hβ h₀
  obtain ⟨hO', hb₀', hv₀', Φ₂, hΦ₂⟩ := exists_center_iso (𝓕 := 𝓕') (L := L') (β := β') hβ' 𝔗.center
  have hp : (𝓕.pZero N hB v₀).1 ∈ glueDom hB := mem_glueDom_of_zero rfl rfl
  have hp' : (𝓕'.pZero N' hB' v₀').1 ∈ glueDom hB' := mem_glueDom_of_zero rfl rfl
  have good : 𝓕'.GoodAt 𝔗.K β' g' (𝓕'.pZero N' hB' v₀') := (𝓕'.eventually_goodAt 𝔗.K g' hβ' hA 𝔗.split (fun z hz => (𝔗.con z hz).2) (fun i υ hυ => (𝔗.anchor_spec i υ hυ).1) 𝔗.center).self_of_nhds
  obtain ⟨htg, htc⟩ := tgt_center (hβ := hβ') (R := 𝔗.R) (𝓕'.center_mem_tgtSet 𝔗.center)
  have htp := (tgt_eq_iff (𝓕'.agrees_parO (𝓕'.pZero N' hB' v₀')) htg.1).1 htc
  let Φ₀ := Φ₁.symm.trans (Φ.trans Φ₂)
  -- the data of the transition
  obtain ⟨Θ, -, hΘ, -, hΘL, -⟩ := exists_contDiff_change (IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion : IsProperEmbedding E L.emb)
    (IsProperEmbedding.of_compactSpace L'.smooth L'.embedding.injective L'.immersion : IsProperEmbedding E L'.emb)
  obtain ⟨S, hS⟩ := BuildingFamily.exists_startIso hβ hβ' hΘL hp hp' hO hO' hb₀ hb₀' hv₀ hv₀' Φ₀
  obtain ⟨D⟩ := BuildingFamily.exists_moveData S
  obtain ⟨M, -⟩ := D.exists_movedPoints 𝔗.pts_subset hβ hβ' hΘ (.of_mem hp) hO (.of_mem hp') good hA 𝔗.sat (G := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨T⟩ := M.exists_heights 𝔗.lam hβ hβ' hΘ (.of_mem hp) hO (.of_mem hp') hp'.2 good Φ₀.top.symm hA rfl
  obtain ⟨O₁, o1, o2, o3, f, f0, fs, fa, key⟩ := T.exists_transition hβ hβ' hΘ hΘL hp hO htg.1.1 htp.1 good hA rfl
    (fun c x y hx hy h => by
      have h1 := (mem_dom_iff_member (.of_mem hp) hO).2 hx
      have h2 := (mem_dom_iff_member (.of_mem hp') good.param).2 hy
      have h3 := Φ₀.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) (𝓕.agrees_parO (𝓕.pZero N hB v₀)) ⟨c, x⟩)
      rw [(hS _ _ _ _).2 h] at h3
      exact (glueBuilding_orbit (p := ⟨D.e c, y⟩) h2).symm.trans (h3.trans (glueBuilding_orbit (p := ⟨c, x⟩) h1)))
    (fun c y hI x hJ h0 _ _ ϑ' hN => by
      obtain ⟨j, hj⟩ := M.exists_int_of_iso hp hO hp' good.param (M.par_start hO).symm Φ₀ (fun y q h => (hS _ _ _ _).2 (M.start_inv h.symm)) hI hJ h0 hN
      exact circle_eq_iff.2 ⟨-j, by rw [hj]; push_cast; ring⟩)
  -- the open conditions
  obtain ⟨V, hV, hV'⟩ := (isRelOpen_tgtDom hβ' 𝓕'.𝔅 𝔗.R hB').relOpen
  obtain ⟨V₂, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 𝔗.building
  have hWo : IsOpen {p' : (𝓕'.PSp N' hB') 0 | p' ∈ V₂ ∧ p'.1 ∈ V} := v2.inter (hV.preimage continuous_fst)
  obtain ⟨V₁, hV₁, hVe⟩ := (_root_.continuousOn_iff'.1 fs.isSc1.isSc0.continuousOn_base) _ hWo
  obtain ⟨O₂, h2, o4, o5⟩ := _root_.mem_nhds_iff.1 T.eventually_floor
  have o4' : IsOpen (O₂ ∩ {p : (𝓕.PSp N hB) 0 | p.1 ∈ glueOpen hB}) := o4.inter ((isOpen_glueOpen hB).preimage continuous_fst)
  have h00 : 𝓕.pZero N hB v₀ ∈ f ⁻¹' {p' : (𝓕'.PSp N' hB') 0 | p' ∈ V₂ ∧ p'.1 ∈ V} := by rw [mem_preimage, f0]; exact ⟨v3, (hV'.subset htg).1⟩
  have hp₀V : 𝓕.pZero N hB v₀ ∈ V₁ := by
    have h01 : 𝓕.pZero N hB v₀ ∈ V₁ ∩ (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := by rw [← hVe]; exact ⟨h00, o2, hp.2⟩
    exact h01.1
  have hsub : ((O₁ ∩ V₁) ∩ (O₂ ∩ {p : (𝓕.PSp N hB) 0 | p.1 ∈ glueOpen hB})) ∩ {p | ∀ m, 0 ≤ p.1.1 m} ⊆ O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m} := fun p hp => ⟨hp.1.1.1, hp.2⟩
  refine ⟨(O₁ ∩ V₁) ∩ (O₂ ∩ {p | p.1 ∈ glueOpen hB}), f, fun p e => ∀ c y q, (D.g c).inv (D.tau 𝔗.K (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y → e.φ (𝓕.prP p ⟨c, y⟩) = 𝓕'.prP (f p) ⟨D.e c, q⟩,
    (o1.inter hV₁).inter o4', ⟨⟨o2, hp₀V⟩, o5, hp.1⟩, f0,
    IsScSmooth.of_subset (𝓕.isScDomain_inter ((o1.inter hV₁).inter o4')) hsub fs, fun p hpO hr hb hv => ?_, fun {K} hK hKn {U'} hU' hKU => ?_⟩
  swap
  · have hnear := M.eventually_near hK hKn hU' (fun c y _ => (mem_dom_iff_member (.of_mem hp) hO).1 (by rw [show gluePar (𝓕.pZero N hB v₀).1 = 0 from gluePar_center v₀]; exact (Set.ext_iff.1 (dom_zero (𝒟 := 𝓕.𝔅.𝒟)) ⟨c, y⟩).2 (mem_univ _))) fun c y hy q hq h => by
      have h1 := (hS _ _ _ _).2 h
      have h2 : Φ₀.φ.φ (𝓕.prP (𝓕.pZero N hB v₀) ⟨c, y⟩) = 𝓕'.prP (𝓕'.pZero N' hB' v₀') (Φ.φ.φ ⟨c, y⟩) := by
        exact (congrArg Φ₀.φ.φ (hΦ₁ ⟨c, y⟩).symm).trans ((congrArg (fun z => Φ₂.φ.φ (Φ.φ.φ z)) (Φ₁.φ.symm_φ_apply _)).trans (hΦ₂ _))
      have h4 : Φ.φ.φ ⟨c, y⟩ = ⟨D.e c, q⟩ := Φ₂.φ.φ.injective ((hΦ₂ _).trans ((h2.symm.trans h1).trans (hΦ₂ _).symm))
      exact h4 ▸ hKU _ hy
    exact hnear.mono fun p hp e he ⟨c, y⟩ hy => by
      obtain ⟨q, hq, h⟩ := hp c y hy
      exact ⟨_, hq, he c y q h⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key p hpO.1.1 hr
  have hfam := MovedPoints.famPar_eq (M := M) k4 k5
  have hpar := MovedPoints.parO_eq hfam
  have hOf := MovedPoints.famPar_mem hfam
  have hpW := o3 hpO.1.1
  have hpU := T.sub hpW
  have hpg : p.1 ∈ glueDom hB := ⟨hpO.2.2, hr⟩
  have hfg : (f p).1 ∈ glueDom hB' := mem_glueDom_of_tauDom k1
  have hfl := h2 hpO.2.1 hpg
  have h02 : p ∈ V₁ ∩ (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := ⟨hpO.1.2, hpO.1.1, hr⟩
  rw [← hVe] at h02
  obtain ⟨hU, hVm⟩ := h02.1
  have htf : (f p).1 ∈ tgtDom hβ' 𝓕'.𝔅 𝔗.R hB' := hV'.symm.subset ⟨hVm, hfg.2⟩
  have hval := k6 _ (𝓕'.agrees_parO (f p))
  -- the values
  have hrng : ∀ q ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (f p).1), q ∉ B'.punct → (glueAt β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1 q).2 ∈ range L'.emb := fun q hq hqp => by
    rw [hval q hq hqp]
    obtain ⟨c', y⟩ := q
    obtain ⟨c, rfl⟩ := D.e.surjective c'
    obtain ⟨x, hx, e⟩ := 𝓕.T.exists_rep (𝓕.parO p) c ((D.g c).inv (D.tau 𝔗.K (p, M.x p) c) (M.tgtPr p c y))
    have hx' : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) := (mem_dom_iff_member (GlueReg.of_mem hpg) (M.param p hpU)).2 hx
    have h1 := fun h => hqp ((M.punct_iff hpU hpg hfg hOf k3 hpar hfl hx' hq e.symm).2 h)
    obtain ⟨u, hu⟩ := hv (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x⟩) fun h => h1 ((glueBuilding_mem_punct hpg hx').1 h)
    rw [glueMap_proj 𝓕.𝔅 L (𝓕.agrees_parO p) hβ p.1 hx'] at hu
    have h2 : (M.newMap 𝔗.lam p ⟨D.e c, y⟩).2 = L.emb u := by
      rw [MovedPoints.newMap_mk]
      exact (congrArg Prod.snd (M.oldVal_eq hβ hpU hx e.symm)).trans hu.symm
    exact ⟨u, ((congrArg Θ h2).trans (hΘL u)).symm⟩
  have htgt := tgt_eq_self (R := 𝔗.R) (𝓕'.agrees_parO (f p)) htf.1 k2 hrng
  have hb' := v1 hU hfg.2 htgt
  refine ⟨hfg.2, hb', glueMap_mem_of_tgt_eq (𝓕'.agrees_parO (f p)) htf htgt, ?_⟩
  -- the angles
  have hang : M.AnglesMatch p (f p) := fun c y hI h0 => by
    rw [k3] at h0
    have h1 : (𝓕'.pZero N' hB' v₀').1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0 := rfl
    obtain ⟨x, hJ, -, -, h5⟩ := fa c y hI h1
    exact ⟨x, hJ, h5 p hpO.1.1⟩
  obtain ⟨Ψ, hΨ⟩ := T.exists_buildingIso (β' := β') hβ hΘL hpW hpg hfl (p' := f p) hfg hOf k3 hpar (fun c q hq hqp => (hval _ hq hqp).trans (by rw [M.newMap_mk]; rfl)) hv hang hb hb'
  exact ⟨Ψ, fun c y q h => (hΨ c y q).2 h⟩

include 𝔗 in
/-- **The transition near the centre**, with the positions of the points: the isomorphisms map `[y]`, `y ∈ K`, to `[y']` with `y' ∈ U'`; here `K` is a compact set off the nodal points and `U'` an open set which contains `Φ(K)`. -/
theorem exists_transition_near (𝓕 : BuildingFamily B P F₀) (L : BaseLoops B N) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (Φ : Building.Iso (bld hB) (bld hB'))
    {K : Set (NodedSurface.sigma Y).S} (hK : IsCompact K) (hKn : Disjoint K (NodedSurface.sigma Y).nodalPts) {U' : Set (NodedSurface.sigma Y').S} (hU' : IsOpen U') (hKU : ∀ y ∈ K, Φ.φ.φ y ∈ U') :
    ∃ (O : Set ((𝓕.PSp N hB) 0)) (f : (𝓕.PSp N hB) 0 → (𝓕'.PSp N' hB') 0), IsOpen O ∧ 𝓕.pZero N hB v₀ ∈ O ∧ f (𝓕.pZero N hB v₀) = 𝓕'.pZero N' hB' v₀' ∧
      IsScSmooth (E := 𝓕.PSp N hB) (F := 𝓕'.PSp N' hB') (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧
      ∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
        (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) →
        (∀ m, 0 ≤ (f p).1.1 m) ∧ ∃ hb' : (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1).IsBuilding 3 (δ.δ 0).δ,
          (∀ ζ ∉ (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1).punct, (glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1 ζ).2 ∈ range L'.emb) ∧
          ∃ Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩, ∀ y ∈ K, ∃ y' ∈ U', Ψ.φ.φ (𝓕.prP p y) = 𝓕'.prP (f p) y' := by
  obtain ⟨O, f, G, o1, o2, f0, fs, key, near⟩ := 𝔗.exists_transition_all 𝓕 L hβ h₀ Φ
  obtain ⟨O₂, h2, o3, o4⟩ := _root_.mem_nhds_iff.1 (near hK hKn hU' hKU)
  refine ⟨O ∩ O₂, f, o1.inter o3, ⟨o2, o4⟩, f0, IsScSmooth.of_subset (𝓕.isScDomain_inter (o1.inter o3)) (inter_subset_inter_left _ inter_subset_left) fs, fun p hp hr hb hv => ?_⟩
  obtain ⟨k1, hb', k2, Ψ, k3⟩ := key p hp.1 hr hb hv
  exact ⟨k1, hb', k2, Ψ, h2 hp.2 Ψ.φ k3⟩

end FamTarget

/-! ## 3. The support of `∂̄ q_i` -/

/-- **`α` is holomorphic at `x`**: `T ũ (j v) = J̃ (T ũ v)`, if `x` is no puncture and no nodal point. -/
def Building.HolAt (α : Building H 3 (δ.δ 0).δ) (x : α.dom.S) : Prop :=
  x ∉ α.data.punct → x ∉ α.dom.nodalPts → ∀ v, α.dom.tmap α.data.a α.data.u x (α.dom.j.J x v) = J.Jtilde (α.data.u x) (α.dom.tmap α.data.a α.data.u x v)

namespace Building

variable {α α' : Building H 3 (δ.δ 0).δ}

theorem crSection_eq_zero_at {x : α.dom.S} : α.crSection δ x = 0 ↔ α.HolAt x := by
  have h0 : ∀ (q : Q) (a b : ℝ × E), (1 / 2 : ℝ) • (a + J.Jtilde q b) = 0 ↔ b = J.Jtilde q a := fun q a b => by
    rw [smul_eq_zero_iff_right (by norm_num)]
    have h1 : ∀ v, J.Jtilde q (J.Jtilde q v) = -v := J.toCylJ.sq q
    constructor
    · intro h
      rw [eq_neg_of_add_eq_zero_left h, map_neg, h1, neg_neg]
    · rintro rfl
      rw [h1, add_neg_cancel]
  constructor
  · intro h h1 h2 v
    have h3 := α.crSection_apply (d := δ) h1 h2 v
    rw [h] at h3
    exact (h0 _ _ _).1 h3.symm
  · intro h
    by_cases hx : x ∈ (α.ends δ).pts
    · exact crForm_of_mem hx
    · have h1 := not_or.1 fun h => hx (mem_pts_ends.2 h)
      refine ContinuousLinearMap.ext fun v => ?_
      exact (α.crSection_apply (d := δ) h1.1 h1.2 v).trans ((h0 _ _ _).2 (h h1.1 h1.2 v))

/-- Being holomorphic at a point is invariant under isomorphisms. -/
theorem Iso.holAt_iff [HasProperEmbedding E Q] (f : α.Iso α') (x : α.dom.S) : α'.HolAt (f.φ.φ x) ↔ α.HolAt x := by
  rw [← crSection_eq_zero_at, ← crSection_eq_zero_at]
  have h : ∀ v, α'.crSection δ (f.φ.φ x) (f.φ.D x v) = α.crSection δ x v := fun v =>
    (congrArg (fun e => e.1 (f.φ.φ x) (f.φ.D x v)) (act_crSection (d := δ) f)).symm.trans (f.act_apply_φ (d := δ) (m := 0) ⟨α.crSection δ, α.crSection_mem⟩ x v)
  constructor
  · intro h1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← h v, h1]; rfl
  · intro h1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← f.φ.D_apply_symm x v, h, h1]; rfl

end Building

section Support

variable [HasProperEmbedding E Q]

/-- **`α` is the building glued with the parameter `p`, and `∂̄ α` vanishes off the core at the depth `ℓ₀`** of the components of `B` which are not contained in `T`. -/
def GluedHolOff (𝓕 : BuildingFamily B P F₀) (L : BaseLoops B N) (β : ℝ → ℝ) (T : Set (NodedSurface.sigma Y).S) (ℓ₀ : ℝ) (p : (𝓕.PSp N hB) 0) (α : Building H 3 (δ.δ 0).δ) : Prop :=
  (∀ m, 0 ≤ p.1.1 m) ∧ ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
    (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) ∧
    ∃ Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) α, ∀ x, (∀ y ∈ coreSet hB 𝓕.𝔅 T ℓ₀, Ψ.φ.φ (𝓕.prP p y) ≠ x) → α.HolAt x

/-- A compact set which does not meet the punctures and the nodal points does not meet small discs. -/
theorem exists_depth (𝔅 : BuildingDisks B) {K : Set (NodedSurface.sigma Y).S} (hK : IsClosed K) (h : ∀ x ∈ (endSystem δ hB).pts, x ∉ K) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ x ∈ (endSystem δ hB).pts, ∀ y ∈ K, y ∉ (𝔅.chart x).symm '' closedBall 0 (Real.exp (-2 * Real.pi * ℓ)) := by
  have hf : (endSystem δ hB).pts.Finite := (hB.finite_punct.union (NodedSurface.sigma Y).finite_nodalPts).subset fun x hx => (mem_pts_iff hB).1 hx
  have h1 : ∀ x ∈ (endSystem δ hB).pts, ∀ᶠ ℓ : ℝ in atTop, ∀ y ∈ K, y ∉ (𝔅.chart x).symm '' closedBall 0 (Real.exp (-2 * Real.pi * ℓ)) := fun x hx => by
    have hc := 𝔅.isHolChart ((mem_pts_iff hB).1 hx)
    have h0 : (0 : ℂ) ∈ (𝔅.chart x).target := hc.2 (mem_closedBall_self zero_le_one)
    have h2 : (𝔅.chart x).symm 0 = x := by rw [← hc.1.2.1]; exact (𝔅.chart x).left_inv hc.1.1
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), (𝔅.chart x).symm z ∈ Kᶜ := ((𝔅.chart x).continuousAt_symm h0).eventually (hK.isOpen_compl.mem_nhds (by rw [h2]; exact h x hx))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    have h5 : Tendsto (fun ℓ : ℝ => Real.exp (-2 * Real.pi * ℓ)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
    filter_upwards [h5.eventually (gt_mem_nhds hε)] with ℓ hℓ y hy
    rintro ⟨z, hz, rfl⟩
    exact h4 (lt_of_le_of_lt (mem_closedBall.1 hz) hℓ) hy
  obtain ⟨ℓ, h2, h3⟩ := (((eventually_all_finite hf).2 h1).and (eventually_ge_atTop 0)).exists
  exact ⟨ℓ, h3, h2⟩

omit [HasProperEmbedding E Q] in
lemma isClosed_cylSet : IsClosed (cylSet B) := by
  have : LocallyConnectedSpace (NodedSurface.sigma Y).S := ChartedSpace.locallyConnectedSpace E2 _
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun z hz h => hy ?_)
  exact (BuildingData.isTrivialCyl_congr (connectedComponent_eq hz)).2 h

/-- **The image of the core** at the depth `ℓ₀` under an isomorphism lies in an open subset of the core at some depth `ℓ₁`. -/
theorem exists_core_image (𝔅 : BuildingDisks B) (𝔅' : BuildingDisks B') (Φ : Building.Iso (bld hB) (bld hB')) {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) :
    IsCompact (coreSet hB 𝔅 (cylSet B) ℓ₀) ∧ Disjoint (coreSet hB 𝔅 (cylSet B) ℓ₀) (NodedSurface.sigma Y).nodalPts ∧ ∃ (ℓ₁ : ℝ) (U' : Set (NodedSurface.sigma Y').S), 0 ≤ ℓ₁ ∧ IsOpen U' ∧
      U' ⊆ coreSet hB' 𝔅' (cylSet B') ℓ₁ ∧ ∀ y ∈ coreSet hB 𝔅 (cylSet B) ℓ₀, Φ.φ.φ y ∈ U' := by
  set K := coreSet hB 𝔅 (cylSet B) ℓ₀ with hKdef
  have hK : IsCompact K := (isClosed_coreSet isOpen_cylSet hℓ).isCompact
  have hKp : ∀ x ∈ (endSystem δ hB).pts, x ∉ K := fun x hx h => h.2 x hx (by
    have hc := 𝔅.isHolChart ((mem_pts_iff hB).1 hx)
    exact ⟨0, mem_ball_self (Real.exp_pos _), by rw [← hc.1.2.1]; exact (𝔅.chart x).left_inv hc.1.1⟩)
  have hKn : Disjoint K (NodedSurface.sigma Y).nodalPts := disjoint_right.2 fun x hx => hKp x ((mem_pts_iff hB).2 (.inr hx))
  -- the image of `K`
  have hΦp : ∀ x, Φ.φ.φ x ∈ (endSystem δ hB').pts → x ∈ (endSystem δ hB).pts := fun x hx => by
    refine (mem_pts_iff hB).2 (((mem_pts_iff hB').1 hx).imp (fun h => ?_) fun h => ?_)
    · rw [show B.punct = Φ.φ.φ ⁻¹' B'.punct from (Φ.rel.punct).symm.trans (BuildingData.punct_pull (B := B') Φ.φ)]; exact h
    · exact (Set.ext_iff.1 Φ.φ.preimage_nodalPts x).1 h
  obtain ⟨ℓ₁, hℓ₁, hd⟩ := exists_depth (hB := hB') 𝔅' (hK.image Φ.φ.φ.continuous).isClosed fun x hx ⟨y, hy, e⟩ => hKp y (hΦp y (e ▸ hx)) hy
  let U' : Set (NodedSurface.sigma Y').S := (cylSet B')ᶜ ∩ ⋂ x ∈ (endSystem δ hB').pts, ((𝔅'.chart x).symm '' closedBall 0 (Real.exp (-2 * Real.pi * ℓ₁)))ᶜ
  have hf : (endSystem δ hB').pts.Finite := (hB'.finite_punct.union (NodedSurface.sigma Y').finite_nodalPts).subset fun x hx => (mem_pts_iff hB').1 hx
  have hU' : IsOpen U' := isClosed_cylSet.isOpen_compl.inter (hf.isOpen_biInter fun x hx => by
    have hc := (𝔅'.isHolChart ((mem_pts_iff hB').1 hx)).2
    refine (((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn ((𝔅'.chart x).continuousOn_symm.mono ((closedBall_subset_closedBall ?_).trans hc))).isClosed).isOpen_compl
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
  have hUc : U' ⊆ coreSet hB' 𝔅' (cylSet B') ℓ₁ := fun y hy => ⟨hy.1, fun x hx h => (mem_iInter₂.1 hy.2 x hx) (image_mono ball_subset_closedBall h)⟩
  have hKU : ∀ y ∈ K, Φ.φ.φ y ∈ U' := fun y hy => ⟨fun h => hy.1 (((BuildingData.isTrivialCyl_pull (B := B') Φ.φ y).2 h |> (Φ.rel.isTrivialCyl (funext fun x => Φ.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x) y).1)), mem_iInter₂.2 fun x hx => hd x hx _ (mem_image_of_mem _ hy)⟩
  exact ⟨hK, hKn, ℓ₁, U', hℓ₁, hU', hUc, hKU⟩

/-- **The support of `∂̄ q_i` in the coordinates of another family.**  Let `q_i` be glued with the parameters `p_i → 0` of a family of `B`, with `∂̄ q_i = 0` off the cores of the components of `B` which are not trivial cylinders.
Then `q_i` converges in the coordinates of every family with data `FamTarget` of a building isomorphic to `B`, and `∂̄ q_i = 0` off the cores of that family, at some depth `ℓ₁`. -/
theorem FamConv.change_holOff [CompactSpace Q] {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) {𝓕' : BuildingFamily B' P' F'} {L' : BaseLoops B' N'} {β' : ℝ → ℝ}
    {hβ' : IsCutoff β'} {v₀' : (ZSp δ hB' N') 0} (𝔗 : FamTarget 𝓕' L' hβ' v₀') (Φ : Building.Iso (bld hB) (bld hB')) {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀)
    {p : ι → (𝓕.PSp N hB) 0} (hp : Tendsto p l (𝓝 (𝓕.pZero N hB v₀))) (h1 : ∀ᶠ i in l, GluedHolOff 𝓕 L β (cylSet B) ℓ₀ (p i) (αs i)) :
    ∃ (C : FamConv 𝓕' L' β' v₀' l αs) (ℓ₁ : ℝ), 0 ≤ ℓ₁ ∧ C.HolOff (cylSet B') ℓ₁ := by
  obtain ⟨hK, hKn, ℓ₁, U', hℓ₁, hU', hUc, hKU⟩ := exists_core_image 𝓕.𝔅 𝓕'.𝔅 Φ hℓ
  -- the transition
  obtain ⟨O, f, o1, o2, f0, fs, key⟩ := 𝔗.exists_transition_near 𝓕 L hβ h₀ Φ hK hKn hU' hKU
  have hO : ∀ᶠ i in l, p i ∈ O := hp.eventually (o1.mem_nhds o2)
  have hp' : Tendsto (fun i => f (p i)) l (𝓝 (𝓕'.pZero N' hB' v₀')) := by
    have h2 := continuousOn_of_isScSmooth fs _ ⟨o2, fun _ => le_rfl⟩
    rw [ContinuousWithinAt, f0] at h2
    exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨hp, by filter_upwards [hO, h1] with i a b using ⟨a, b.1⟩⟩)
  obtain ⟨C, -, -, hC⟩ := FamConv.exists_of_params (αs := αs) hβ' hp' (by
    filter_upwards [hO, h1] with i a ⟨b1, hb, b2, Ψ, _⟩
    obtain ⟨c1, hb', c2, Ψ', _⟩ := key _ a b1 hb b2
    exact ⟨c1, hb', c2, ⟨Ψ'.symm.trans Ψ⟩⟩)
  refine ⟨C, ℓ₁, hℓ₁, ?_⟩
  filter_upwards [hO, h1, hC] with i a ⟨b1, hb, b2, Ψ, b3⟩ h2 ζ k1 k2 k3
  obtain ⟨c1, hb', c2, Ψ', c3⟩ := key _ a b1 hb b2
  obtain ⟨hbC, Θ, hΘ⟩ := h2 hb'
  let Ξ := Θ.trans (Ψ'.symm.trans Ψ)
  refine (Ξ.holAt_iff ζ).1 (b3 _ fun y hy e => k3 ?_) k1 k2
  obtain ⟨y', hy', e'⟩ := c3 y hy
  refine ⟨y', hUc hy', Θ.φ.φ.injective ?_⟩
  have e1 : 𝓕.prP (p i) y = Ψ'.φ.symm.φ (Θ.φ.φ ζ) := Ψ.φ.φ.injective e
  exact (hΘ y').trans (e'.symm.trans ((congrArg Ψ'.φ.φ e1).trans (Ψ'.φ.φ.apply_symm_apply _)))

end Support

end SFT
