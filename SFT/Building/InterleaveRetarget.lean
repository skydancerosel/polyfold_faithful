import SFT.Building.PiecesReplace
import SFT.Building.FamConvPoints
import SFT.Building.FamConvChange

/-!
# Convergent buildings with given parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 8 and 10; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7 to 9.

* **`FamConv.exists_of_par`**: for parameters `(r_i, a_i, P_i, v_i)` which tend to those of the centre, `r_i ≥ 0`, there are buildings which converge to `B` and whose domains are the glued surfaces of these parameters. The maps are the glued maps of the centre, projected to `ℝ × Q`.
* **`FamConv.retarget`**: on the domains of a convergent sequence, other maps are given, whose parts on the core, at the nodal pairs, at the interfaces and at the free punctures converge to those of `B`. Then these buildings converge to `B`.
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

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- **Glued buildings with parameters which tend to the centre converge**, with these parameters in the coordinates: `FamConv.exists_of_params` with the fields of the result. -/
theorem exists_of_params_fields (hβ : IsCutoff β) {αs : ι → Building H 3 (δ.δ 0).δ} {p : ι → (𝓕.PSp N hB) 0} (hp : Tendsto p l (𝓝 (𝓕.pZero N hB v₀)))
    (h : ∀ᶠ i in l, (∀ m, 0 ≤ (p i).1.1 m) ∧ ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).2 ∈ range L.emb) ∧
      Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i))) : ∃ C : FamConv 𝓕 L β v₀ l αs, ∀ i, C.r i = (p i).1.1 ∧ C.a i = (p i).1.2.1 ∧ C.P i = ZSp.par (p i).1.2.2 ∧ C.v i = (p i).2 ∧ gluePar (C.pp i).1 = gluePar (p i).1 := by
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
            free := (hlen.and hok).mono fun i h => (co i h.2 h.1).2.2.2.2 }, fun i => ⟨rfl, rfl, rfl, rfl, (e2 i).symm⟩⟩
  · filter_upwards [h, hok] with i ⟨_, hb₀, _, ⟨Φ⟩⟩ ho
    obtain ⟨hb, Ψ, -⟩ := giso i ho hb₀
    exact ⟨hb, ⟨Ψ.trans Φ⟩⟩
  · filter_upwards [hlen, hok] with i h ho y hy
    exact (hc' _ y hy).symm.trans ((co i ho h).1 y hy).2

/-- **Buildings with given parameters which converge to `B`.** The constants and phases may be changed, but not the gluing constants. -/
theorem exists_of_par {hβ : IsCutoff β} (𝔗 : FamTarget 𝓕 L hβ v₀) {r : ι → Fin B.top → ℝ} {a : ι → FloorNode B → ℂ} {P : ι → NPar B} {v : ι → 𝓕.DefPar} (h0 : ∀ᶠ i in l, ∀ m, 0 ≤ r i m) (hr : Tendsto r l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hP : Tendsto P l (𝓝 (ZSp.par v₀))) (hv : Tendsto v l (𝓝 0)) :
    ∃ (βs : ι → Building H 3 (δ.δ 0).δ) (C : FamConv 𝓕 L β v₀ l βs), ∀ i, C.r i = r i ∧ C.a i = a i ∧ C.v i = v i ∧ (∀ z, ((C.P i).1 z).2.2.2 = ((P i).1 z).2.2.2) ∧
      gluePar (C.pp i).1 = gluePar (𝓕.parPt (hB := hB) (δ := δ) (N := N) (r i) (a i) (P i) (v i)).1 := by
  classical
  let _ := hB.fintypeFree
  let x : ι → (GSp δ hB N) 0 := fun i => (r i, a i, ZSp.mk (P i) (ZSp.rest v₀))
  have hx : Tendsto x l (𝓝 ((0, 0, v₀) : (GSp δ hB N) 0)) := hr.prodMk_nhds (ha.prodMk_nhds (hP.prodMk_nhds tendsto_const_nhds))
  have hc := 𝓕.center_mem_tgtSet 𝔗.center
  have hk := 𝓕.agrees_parO (𝓕.pZero N hB v₀)
  let p : ι → (𝓕.PSp N hB) 0 := fun i => (tgt hβ 𝓕.𝔅 𝔗.R hB (x i), v i)
  have hp : Tendsto p l (𝓝 (𝓕.pZero N hB v₀)) := by
    refine Tendsto.prodMk_nhds (tendsto_iff_forall_eventually_mem.2 fun 𝒰 hU => ?_) hv
    filter_upwards [hx.eventually (eventually_tgtDom (hβ := hβ) (𝔅 := 𝓕.𝔅) (R := 𝔗.R) (hB := hB) hc hU), h0] with i h1 h2 using (h1 h2).2
  have hd := hx.eventually (eventually_tgtDom (hβ := hβ) (𝔅 := 𝓕.𝔅) (R := 𝔗.R) (hB := hB) hc univ_mem)
  let βs : ι → Building H 3 (δ.δ 0).δ := fun i => if h : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ then ⟨_, _, h⟩ else bld hB
  obtain ⟨C, hC⟩ := exists_of_params_fields (αs := βs) hβ hp (by
    filter_upwards [hp.eventually 𝔗.building, hd, h0] with i h1 h2 h3
    have h4 := (h2 h3).1
    have h5 := tgt_tgt hk h4
    have hb := h1 h3 h5
    exact ⟨h3, hb, glueMap_mem_of_tgt_eq (𝓕.agrees_parO (p i)) (tgt_mem hk h4) h5, by
      rw [show βs i = ⟨_, _, hb⟩ from dif_pos hb]; exact ⟨Building.Iso.refl _⟩⟩)
  refine ⟨βs, C, fun i => ⟨(hC i).1, (hC i).2.1, (hC i).2.2.2.1, fun z => ?_, (hC i).2.2.2.2.trans (gluePar_tgt (x i))⟩⟩
  rw [(hC i).2.2.1]
  exact theta_tgt (x i) z

/-- The parameters of the domain depend only on the gluing constants, not on the heights. -/
theorem par_congr_r {r r' : Fin B.top → ℝ} {a : FloorNode B → ℂ} {P P' : NPar B} {v : 𝓕.DefPar}
    (h : ∀ z : IfacePair B, parGl (perOf B z.1.1) (r (ifaceIdx hB z), P.1 z) = parGl (perOf B z.1.1) (r' (ifaceIdx hB z), P'.1 z)) :
    gluePar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P v).1 = gluePar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r' a P' v).1 ∧
      𝓕.parO (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P v) = 𝓕.parO (𝓕.parPt (hB := hB) (δ := δ) (N := N) r' a P' v) := by
  have e1 : ∀ e, glPar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P v).1 e = glPar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r' a P' v).1 e := fun e => by
    unfold glPar
    split_ifs with h1 h2
    · exact h _
    · rfl
    · rfl
  refine ⟨funext fun c => Subtype.ext (funext fun e => by simp only [gluePar, e1]), funext fun c => ?_⟩
  have h7 : 𝓕.famPar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r a P v) c = 𝓕.famPar (𝓕.parPt (hB := hB) (δ := δ) (N := N) r' a P' v) c := Prod.ext (funext fun e => e1 _) rfl
  unfold BuildingFamily.parO; rw [h7]

/-- The glued data depend on `r` only through the interfaces with `r = 0`. -/
theorem glue_congr_r {D : BuildingData H (NodedSurface.sigma Y)} {𝒟 : MultiDisks Y} {m : MultiPar Y} {r r' : Fin D.top → ℝ} (h : ∀ m, r m = 0 ↔ r' m = 0) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))
    (a : (𝒟.glued m hk).S → ℝ) (u : (𝒟.glued m hk).S → Q) : D.glue 𝒟 m r hk a u = D.glue 𝒟 m r' hk a u := by
  have h1 : floorIndex r = floorIndex r' := funext fun i => by unfold floorIndex; simp only [h]
  unfold BuildingData.glue
  rw [h1]

/-- The map `(a, u)` on the glued surface, read on `S` with the heights `r`. -/
def rdH (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (r : Fin B.top → ℝ) (a : (C.srf i).S → ℝ) (u : (C.srf i).S → Q) (y : (NodedSurface.sigma Y).S) : Tgt N :=
  (a (𝓕.prP (C.pp i) y) - gluedShift r (flo hB y), L.emb (u (𝓕.prP (C.pp i) y)))

/-- **Convergence with other maps and other heights on the same domains.** The parameters `r₂`, `P₂` have the same gluing constants as those of `C`, and `r₂` vanishes where `r` does. Of `C` only the glued surfaces are used. -/
theorem retargetPar (C : FamConv 𝓕 L β v₀ l αs) {cs : ι → Building H 3 (δ.δ 0).δ} (a₂ : ∀ i, (C.srf i).S → ℝ) (u₂ : ∀ i, (C.srf i).S → Q)
    {r₂ : ι → Fin B.top → ℝ} (hr₂ : ∀ᶠ i in l, ∀ m, 0 ≤ r₂ i m) (hr₂_lim : Tendsto r₂ l (𝓝 0)) (hr₂0 : ∀ᶠ i in l, ∀ m, r₂ i m = 0 ↔ C.r i m = 0)
    (hiso : ∀ᶠ i in l, ∃ hb : (𝓕.gluedData (C.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (cs i)))
    {core : ι → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0} {core₀ : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0} (hcore : Tendsto core l (𝓝 core₀))
    (hcore_eq : ∀ᶠ i in l, ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (core i) = C.rdH i (r₂ i) (a₂ i) (u₂ i) y)
    (hcore₀_eq : ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y core₀ = mapOf δ 𝓕.𝔅 L hB v₀ y)
    {hn : ι → FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0} (hn_lim : ∀ e, Tendsto (fun i => hn i e) l (𝓝 (ndIn 𝓕.𝔅 L hB e (𝓕.pZero N hB v₀).1)))
    (hnd : ∀ᶠ i in l, ∀ e : FloorNode B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (C.a i e ≠ 0 → p.1 < glLength (C.a i e)) →
      C.rdH i (r₂ i) (a₂ i) (u₂ i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (nodeL e)) p) = nodeLow β (C.a i e) (hn i e).1 (hn i e).2 p ∧
      C.rdH i (r₂ i) (a₂ i) (u₂ i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (nodeR e)) p) = nodeUp β (C.a i e) (hn i e).1 (hn i e).2 p)
    (hnd0 : ∀ᶠ i in l, ∀ e : FloorNode B, C.a i e = 0 → C.rdH i (r₂ i) (a₂ i) (u₂ i) (nodeL e) = (hn i e).1 ∧
      C.rdH i (r₂ i) (a₂ i) (u₂ i) (nodeR e) = (hn i e).1)
    {P₂ : ι → NPar B} (hP : Tendsto P₂ l (𝓝 (ZSp.par v₀))) (hϑ : ∀ᶠ i in l, ∀ z, ∃ j : ℤ, ((P₂ i).1 z).2.2.2 = ((C.P i).1 z).2.2.2 + j)
    (hpar : ∀ᶠ i in l, ∀ z : IfacePair B, parGl (perOf B z.1.1) (r₂ i (ifaceIdx hB z), (P₂ i).1 z) = parGl (perOf B z.1.1) (C.rr z i, (C.P i).1 z))
    {hi : ι → ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0} (hi_lim : ∀ z, Tendsto (fun i => hi i z) l (𝓝 (ifaceH 𝓕.𝔅 L hB z v₀)))
    (hif : ∀ᶠ i in l, ∀ z : IfacePair B, IsIfaceVal β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (r₂ i (ifaceIdx hB z)) ((P₂ i).1 z) (hi i z)
      (fun ζ => C.rdH i (r₂ i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.1).symm ζ)) (fun ζ => C.rdH i (r₂ i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.2).symm ζ)))
    {hf : ι → ∀ z : FreePunct B, (frSc N δ B z.1) 0} (hf_lim : ∀ z, Tendsto (fun i => hf i z) l (𝓝 (freeH 𝓕.𝔅 L hB z v₀)))
    (hfr : ∀ᶠ i in l, ∀ z : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      C.rdH i (r₂ i) (a₂ i) (u₂ i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1) p) = frStd L z.1 ((P₂ i).2 z) p + halfP (hf i z) (upP p)) :
    ∃ C₂ : FamConv 𝓕 L β v₀ l cs, (∀ᶠ i in l, C₂.r i = r₂ i) ∧ (∀ i, C₂.a i = C.a i ∧ C₂.v i = C.v i) ∧ (∀ᶠ i in l, C₂.P i = P₂ i ∧ ∀ y, 𝓕.readMap (δ := δ) (hB := hB) L (C₂.pp i) (C₂.a' i) (C₂.u' i) y = C.rdH i (r₂ i) (a₂ i) (u₂ i) y) ∧ ∀ᶠ i in l, gluePar (C₂.pp i).1 = gluePar (C.pp i).1 ∧ ∀ hb₀ : (𝓕.gluedData (C.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (C₂.pp i) (C₂.a' i) (C₂.u' i)).IsBuilding 3 (δ.δ 0).δ)
      (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕.prP (C₂.pp i) y) = 𝓕.prP (C.pp i) y := by
  classical
  let Ok : ι → Prop := fun i => ((∀ z, ∃ j : ℤ, ((P₂ i).1 z).2.2.2 = ((C.P i).1 z).2.2.2 + j) ∧ ∀ z : IfacePair B, parGl (perOf B z.1.1) (r₂ i (ifaceIdx hB z), (P₂ i).1 z) = parGl (perOf B z.1.1) (C.rr z i, (C.P i).1 z)) ∧ ∀ m, r₂ i m = 0 ↔ C.r i m = 0
  have hok : ∀ᶠ i in l, Ok i := (hϑ.and hpar).and hr₂0
  let P₃ : ι → NPar B := fun i => if Ok i then P₂ i else C.P i
  let r₃ : ι → Fin B.top → ℝ := fun i => if Ok i then r₂ i else C.r i
  have h3 : ∀ i, Ok i → P₃ i = P₂ i := fun i h => if_pos h
  have h4 : ∀ i, Ok i → r₃ i = r₂ i := fun i h => if_pos h
  have h3' : ∀ i, ((∀ z, ∃ j : ℤ, ((P₃ i).1 z).2.2.2 = ((C.P i).1 z).2.2.2 + j) ∧ ∀ z : IfacePair B, parGl (perOf B z.1.1) (C.r i (ifaceIdx hB z), (C.P i).1 z) = parGl (perOf B z.1.1) (r₃ i (ifaceIdx hB z), (P₃ i).1 z)) ∧ ∀ m, r₃ i m = 0 ↔ C.r i m = 0 := fun i => by
    by_cases h : Ok i
    · rw [h3 i h, h4 i h]; exact ⟨⟨h.1.1, fun z => (h.1.2 z).symm⟩, h.2⟩
    · rw [show P₃ i = C.P i from if_neg h, show r₃ i = C.r i from if_neg h]; exact ⟨⟨fun z => ⟨0, by simp⟩, fun z => rfl⟩, fun _ => Iff.rfl⟩
  have hP₃ : Tendsto P₃ l (𝓝 (ZSp.par v₀)) := hP.congr' (hok.mono fun i h => (h3 i h).symm)
  have hr₃ : Tendsto r₃ l (𝓝 0) := hr₂_lim.congr' (hok.mono fun i h => (h4 i h).symm)
  let p₃ : ι → (𝓕.PSp N hB) 0 := fun i => 𝓕.parPt (r₃ i) (C.a i) (P₃ i) (C.v i)
  have e2 : ∀ i, gluePar (C.pp i).1 = gluePar (p₃ i).1 := fun i => (par_congr_r (h3' i).1.2).1
  have e3 : ∀ i, 𝓕.parO (C.pp i) = 𝓕.parO (p₃ i) := fun i => (par_congr_r (h3' i).1.2).2
  have e4 : ∀ i, angleOf δ 𝓕.𝔅 hB (C.pp i).1.2.2 = angleOf δ 𝓕.𝔅 hB (p₃ i).1.2.2 := fun i => (angleOf_congr_int (h3' i).1.1).symm
  have tr := fun i => MultiDisks.exists_transport 𝓕.𝔅.𝒟 (e2 i) (funext fun c => by rw [e3]) (𝓕.agrees_parO (C.pp i)) (𝓕.agrees_parO (p₃ i)) (a₂ i) (u₂ i)
  choose a₃ u₃ tr using tr
  have hr' : ∀ i, Ok i → ∀ y, 𝓕.readMap (δ := δ) (hB := hB) L (p₃ i) (a₃ i) (u₃ i) y = C.rdH i (r₂ i) (a₂ i) (u₂ i) y := fun i h y => by
    rw [← h4 i h]
    exact Prod.ext (congrArg (· - _) (tr i y).1) (congrArg L.emb (tr i y).2)
  have hG := C.eventually_goodDom (T := ∅) (.of_forall fun _ _ _ h => h.elim)
  have giso : ∀ᶠ i in l, ∀ hb₀ : (𝓕.gluedData (C.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (p₃ i) (a₃ i) (u₃ i)).IsBuilding 3 (δ.δ 0).δ)
      (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕.prP (p₃ i) y) = 𝓕.prP (C.pp i) y := by
    filter_upwards [hG] with i G hb₀
    have ha : (withAngles δ B 𝓕.𝔅 hB (p₃ i).1.2.2).Admissible (gluePar (p₃ i).1) (C.r i) := by
      have h : ({ B with angle := angleOf δ 𝓕.𝔅 hB (C.pp i).1.2.2 } : BuildingData H (NodedSurface.sigma Y)).Admissible (gluePar (C.pp i).1) (C.pp i).1.1 := admissible_withAngles (𝔅 := 𝓕.𝔅) G.dom
      rw [e4 i, e2 i] at h
      exact h
    have e5 : 𝓕.gluedData (p₃ i) (a₃ i) (u₃ i) = (withAngles δ B 𝓕.𝔅 hB (p₃ i).1.2.2).glue 𝓕.𝔅.𝒟 (gluePar (p₃ i).1) (C.r i) (𝓕.agrees_parO (p₃ i)) (a₃ i) (u₃ i) := glue_congr_r (D := withAngles δ B 𝓕.𝔅 hB (p₃ i).1.2.2) (h3' i).2 _ _ _
    rw [e5]
    exact BuildingData.exists_glueIso_proj (fun o => ((δ.δ 0).pos o).le) B (e4 i).symm (isShape_withAngles 𝓕.𝔅 (p₃ i).1.2.2) 𝓕.𝔅.𝒟 (e2 i).symm (rfl : C.r i = (C.pp i).1.1)
      ha (𝓕.𝔅.free_subset_core _) (funext fun c => by rw [e3]) (𝓕.agrees_parO (p₃ i)) (𝓕.agrees_parO (C.pp i)) (a := a₃ i) (u := u₃ i) (a' := a₂ i) (u' := u₂ i)
      (fun q _ _ => tr i q) hb₀
  refine ⟨{ r := r₃, a := C.a, P := P₃, v := C.v, r_nonneg := ?_, r_lim := hr₃, a_lim := C.a_lim, P_lim := hP₃, v_lim := C.v_lim
            a' := a₃, u' := u₃, iso := ?_, core := core, core₀ := core₀, core_lim := hcore, core_eq := ?_, core₀_eq := hcore₀_eq
            hi := hi, hi_lim := hi_lim, iface := ?_, hn := hn, hn_lim := hn_lim, node := ?_, node_zero := ?_, hf := hf, hf_lim := hf_lim, free := ?_ }, hok.mono h4, fun i => ⟨rfl, rfl⟩, hok.mono fun i h => ⟨h3 i h, hr' i h⟩, giso.mono fun i h => ⟨(e2 i).symm, h⟩⟩
  · filter_upwards [hr₂, hok] with i h1 h2
    rw [h4 i h2]; exact h1
  · filter_upwards [hiso, giso] with i ⟨hb₀, ⟨Φ⟩⟩ h
    obtain ⟨hb, Ψ, -⟩ := h hb₀
    exact ⟨hb, ⟨Ψ.trans Φ⟩⟩
  · filter_upwards [hcore_eq, hok] with i h ho y hy using (h y hy).trans (hr' i ho y).symm
  · filter_upwards [hif, hok] with i h1 h2 z
    have h5 := h1 z
    rw [← h3 i h2] at h5
    have h6 : r₃ i (ifaceIdx hB z) = r₂ i (ifaceIdx hB z) := by rw [h4 i h2]
    rw [h6]
    exact ⟨fun h p hp => ⟨(hr' i h2 _).trans (h5.zero h p hp).1, (hr' i h2 _).trans (h5.zero h p hp).2⟩, fun h p hp hp' => (hr' i h2 _).trans (h5.neck h p hp hp'),
      fun h p hp hp' => (hr' i h2 _).trans ((h5.rev h p hp hp').trans (congrArg (tShift _) (hr' i h2 _).symm))⟩
  · filter_upwards [hnd, hok] with i h ho e p hp hp' using ⟨(hr' i ho _).trans (h e p hp hp').1, (hr' i ho _).trans (h e p hp hp').2⟩
  · filter_upwards [hnd0, hok] with i h ho e h0 using ⟨(hr' i ho _).trans (h e h0).1, (hr' i ho _).trans (h e h0).2⟩
  · filter_upwards [hfr, hok] with i h1 h2 z p hp
    have k1 := h1 z p hp
    have k2 := hr' i h2 ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1) p)
    have k3 : frStd L z.1 ((P₂ i).2 z) p = frStd L z.1 ((P₃ i).2 z) p := congrArg (fun P : NPar B => frStd L z.1 (P.2 z) p) (h3 i h2).symm
    rw [k3] at k1
    exact k2.trans k1

/-- **Convergence with other maps on the same domains**: `FamConv.replace` with other maps also on the core and at the nodal pairs. Of `C` only the parameters and the glued surfaces are used. -/
theorem retarget (C : FamConv 𝓕 L β v₀ l αs) {cs : ι → Building H 3 (δ.δ 0).δ} (a₂ : ∀ i, (C.srf i).S → ℝ) (u₂ : ∀ i, (C.srf i).S → Q)
    (hiso : ∀ᶠ i in l, ∃ hb : (𝓕.gluedData (C.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (cs i)))
    {core : ι → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0} {core₀ : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0} (hcore : Tendsto core l (𝓝 core₀))
    (hcore_eq : ∀ᶠ i in l, ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (core i) = 𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) y)
    (hcore₀_eq : ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y core₀ = mapOf δ 𝓕.𝔅 L hB v₀ y)
    {hn : ι → FloorNode B → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0} (hn_lim : ∀ e, Tendsto (fun i => hn i e) l (𝓝 (ndIn 𝓕.𝔅 L hB e (𝓕.pZero N hB v₀).1)))
    (hnd : ∀ᶠ i in l, ∀ e : FloorNode B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (C.a i e ≠ 0 → p.1 < glLength (C.a i e)) →
      𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (nodeL e)) p) = nodeLow β (C.a i e) (hn i e).1 (hn i e).2 p ∧
      𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (nodeR e)) p) = nodeUp β (C.a i e) (hn i e).1 (hn i e).2 p)
    (hnd0 : ∀ᶠ i in l, ∀ e : FloorNode B, C.a i e = 0 → 𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) (nodeL e) = (hn i e).1 ∧
      𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) (nodeR e) = (hn i e).1)
    {P₂ : ι → NPar B} (hP : Tendsto P₂ l (𝓝 (ZSp.par v₀))) (hϑ : ∀ᶠ i in l, ∀ z, ∃ j : ℤ, ((P₂ i).1 z).2.2.2 = ((C.P i).1 z).2.2.2 + j)
    (hpar : ∀ᶠ i in l, ∀ z : IfacePair B, parGl (perOf B z.1.1) (C.rr z i, (P₂ i).1 z) = parGl (perOf B z.1.1) (C.rr z i, (C.P i).1 z))
    {hi : ι → ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0} (hi_lim : ∀ z, Tendsto (fun i => hi i z) l (𝓝 (ifaceH 𝓕.𝔅 L hB z v₀)))
    (hif : ∀ᶠ i in l, ∀ z : IfacePair B, IsIfaceVal β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (C.rr z i) ((P₂ i).1 z) (hi i z)
      (fun ζ => 𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.1).symm ζ)) (fun ζ => 𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) ((𝓕.𝔅.chart z.1.2).symm ζ)))
    {hf : ι → ∀ z : FreePunct B, (frSc N δ B z.1) 0} (hf_lim : ∀ z, Tendsto (fun i => hf i z) l (𝓝 (freeH 𝓕.𝔅 L hB z v₀)))
    (hfr : ∀ᶠ i in l, ∀ z : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      𝓕.readMap (δ := δ) (hB := hB) L (C.pp i) (a₂ i) (u₂ i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1) p) = frStd L z.1 ((P₂ i).2 z) p + halfP (hf i z) (upP p)) :
    ∃ C₂ : FamConv 𝓕 L β v₀ l cs, (∀ᶠ i in l, C₂.r i = C.r i) ∧ ∀ᶠ i in l, gluePar (C₂.pp i).1 = gluePar (C.pp i).1 ∧ ∀ hb₀ : (𝓕.gluedData (C.pp i) (a₂ i) (u₂ i)).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (C₂.pp i) (C₂.a' i) (C₂.u' i)).IsBuilding 3 (δ.δ 0).δ)
      (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕.prP (C₂.pp i) y) = 𝓕.prP (C.pp i) y := by
  obtain ⟨C₂, h1, -, -, h2⟩ := C.retargetPar a₂ u₂ C.r_nonneg C.r_lim (.of_forall fun _ _ => Iff.rfl) hiso hcore hcore_eq hcore₀_eq hn_lim hnd hnd0 hP hϑ hpar hi_lim hif hf_lim hfr
  exact ⟨C₂, h1, h2⟩

end FamConv

end SFT
