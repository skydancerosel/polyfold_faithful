import SFT.Building.FamilyConverge
import SFT.Building.BuildingConvergeParams

/-!
# Glued buildings converge in the coordinates of a family

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10 and 12; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Sections 3.3 and 3.4.

* **`FamConv.nonempty_of_params`**: if the parameters `p_i` of a family tend to its centre and `α_i` is isomorphic to the glued building `Ψ(p_i)`, then the `α_i` converge in the coordinates of the family.  This is the converse of
  `FamConv.exists_params`; for the family of a chart it is `ChartConv.nonempty_of_params`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0}

/-- **The necks get long.** -/
theorem eventually_long {ι : Type*} {l : Filter ι} {p : ι → (𝓕.PSp N hB) 0} (hp : Tendsto p l (𝓝 (𝓕.pZero N hB v₀))) : ∀ᶠ i in l, ∀ j, pairGl (p i).1 j ≠ 0 → 6 < glLength (pairGl (p i).1 j) := by
  have h1 : ∀ j, Tendsto (fun y : (𝓕.PSp N hB) 0 => pairGl y.1 j) (𝓝 (𝓕.pZero N hB v₀)) (𝓝 0) := fun j => by
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    have h2 : GlueTendsto 𝒰 (fun y : (𝓕.PSp N hB) 0 => y.1) (𝓕.pZero N hB v₀).1 := .of_tendsto ((continuous_fst.tendsto (𝓕.pZero N hB v₀)).comp h𝒰)
    have h3 := h2.glPar (mem_glueDom_of_zero (hB := hB) (x := (𝓕.pZero N hB v₀).1) rfl rfl) s(pairPt (j, false), pairPt (j, true))
    have h4 : glPar (𝓕.pZero N hB v₀).1 s(pairPt (j, false), pairPt (j, true)) = 0 := by
      rw [← pairGl_eq]
      rcases j with z | e
      · exact orbitGluing_zero _ _ _
      · rfl
    rw [h4] at h3
    exact h3.congr fun y => (pairGl_eq _ _).symm
  suffices h : ∀ᶠ y : (𝓕.PSp N hB) 0 in 𝓝 (𝓕.pZero N hB v₀), ∀ j, pairGl y.1 j ≠ 0 → 6 < glLength (pairGl y.1 j) from hp.eventually h
  refine eventually_all.2 fun j => ?_
  have h5 := (h1 j).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < glSmall 6 by rw [norm_zero]; exact glSmall_pos _))
  filter_upwards [h5] with y hy h0 using lt_glLength h0 hy


/-- **Glued buildings for parameters which tend to the centre converge in the coordinates of the family.** -/
theorem nonempty_of_params (hβ : IsCutoff β) {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} {p : ι → (𝓕.PSp N hB) 0} (hp : Tendsto p l (𝓝 (𝓕.pZero N hB v₀)))
    (h : ∀ᶠ i in l, (∀ m, 0 ≤ (p i).1.1 m) ∧ ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).2 ∈ range L.emb) ∧
      Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i))) : Nonempty (FamConv 𝓕 L β v₀ l αs) := by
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
            free := (hlen.and hok).mono fun i h => (co i h.2 h.1).2.2.2.2 }⟩
  · filter_upwards [h, hok] with i ⟨_, hb₀, _, ⟨Φ⟩⟩ ho
    obtain ⟨hb, ⟨Ψ⟩⟩ := BuildingData.exists_glueIso (fun o => ((δ.δ 0).pos o).le) B (e4 i).symm (isShape_withAngles 𝓕.𝔅 (p' i).1.2.2) 𝓕.𝔅.𝒟 (e2 i).symm (rfl : (p' i).1.1 = (p i).1.1)
      (e2 i ▸ admissible_withAngles ho.1) (𝓕.𝔅.free_subset_core _) (funext fun c => by rw [e3]) (𝓕.agrees_parO (p' i)) (𝓕.agrees_parO (p i))
      (a := a' i) (u := u' i) (a' := fun ζ => (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 ζ).1) (u' := glueQ β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1)
      (fun q _ _ => tr i q) hb₀
    exact ⟨hb, ⟨Ψ.trans Φ⟩⟩
  · filter_upwards [hlen, hok] with i h ho y hy
    exact (hc' _ y hy).symm.trans ((co i ho h).1 y hy).2

end FamConv

end SFT
