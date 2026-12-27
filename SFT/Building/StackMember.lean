/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.JoinFamily

/-!
# Stacked buildings near a stacked building, in the coordinates of a family

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 8.4 and 9.2.

* `JoinFam.join`: the parameters of `B` from those of `C₁`, `C₂`, where the phases at the free punctures of `C₂` may be changed by integers `κ`; `JoinFam.vInf`: the limit.
* **`JoinFam.exists_stack_iso`**: near the centres, a building which is stacked from a glued building of `C₁` and a glued building of `C₂` along the bijection given by `B` is isomorphic to the glued building of `B` with the joined parameters, for a choice of `κ` from a finite set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface BuildingData SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I₁ I₂ : Type} [Fintype I] [Fintype I₁] [Fintype I₂] {Y : I → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0} {Y₂ : I₂ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {C₂ : BuildingData H (NodedSurface.sigma Y₂)}
  {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} {e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S}
  {h : Halved B C₁ C₂ e₁ e₂} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ} {hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {hβ : IsCutoff β}

theorem BuildingFamily.parO_congr {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {N : ℕ} {p p' : (𝓕.PSp N hB) 0} (h1 : ∀ e, glPar p.1 e = glPar p'.1 e) (h2 : p.2 = p'.2) : 𝓕.parO p = 𝓕.parO p' :=
  funext fun c => congrArg (optO (𝓕.T.F c)) (Prod.ext (funext fun e => h1 _) (congrFun h2 c))

/-- The angle at an interface pair between the two parts. -/
theorem Halved.angle_ext (h : Halved B C₁ C₂ e₁ e₂) (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) {N : ℕ} (v₁ : (ZSp δ hC₁ N) 0) (v₂ : (ZSp δ hC₂ N) 0) (z₁ : FreePunct C₁) (z₂ : FreePunct C₂) (hi : B.IsIface (e₁ z₁.1) (e₂ z₂.1)) :
    ((ZSp.par (h.low.extZ hC₁ hB h.resL N 0 v₁ + h.upp.extZ hC₂ hB h.resU N 0 v₂)).1 ⟨(e₁ z₁.1, e₂ z₂.1), hi⟩).2.2.2 = (((ZSp.par v₂).2 z₂).2 - ((ZSp.par v₁).2 z₁).2) / covOf B (e₁ z₁.1) := by
  have a₁ := PEnd.valAt_pt hC₁ h.low.emb.injective (ZSp.par v₁) (.inr (.inr z₁))
  have a₂ := PEnd.valAt_pt hC₂ h.upp.emb.injective (ZSp.par v₂) (.inr (.inr z₂))
  have b₁ : PEnd.valAt e₂ (ZSp.par v₂) (e₁ z₁.1) = 0 := PEnd.valAt_off _ (disjoint_left.1 h.disj ⟨_, rfl⟩)
  have b₂ : PEnd.valAt e₁ (ZSp.par v₁) (e₂ z₂.1) = 0 := PEnd.valAt_off _ (disjoint_right.1 h.disj ⟨_, rfl⟩)
  rw [par_add, Agree.par_extZ, Agree.par_extZ]
  change ((PEnd.valAt e₁ (ZSp.par v₁) (e₂ z₂.1)).2 - (PEnd.valAt e₁ (ZSp.par v₁) (e₁ z₁.1)).2) / _ + ((PEnd.valAt e₂ (ZSp.par v₂) (e₂ z₂.1)).2 - (PEnd.valAt e₂ (ZSp.par v₂) (e₁ z₁.1)).2) / _ = _
  rw [b₁, b₂, show PEnd.valAt e₁ (ZSp.par v₁) (e₁ z₁.1) = _ from a₁, show PEnd.valAt e₂ (ZSp.par v₂) (e₂ z₂.1) = _ from a₂]
  simp only [Prod.snd_zero, PEnd.phase]
  ring

theorem free_sub {I : Type} {Y : I → NodalSurface 0} [Finite I] {B : BuildingData H (NodedSurface.sigma Y)} (z : FreePunct B) : z.1 ∈ B.neg ∪ B.mark ∪ B.pos :=
  z.2.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr h

namespace JoinFam

variable (D : JoinFam h hB hC₁ hC₂ hβ)

/-- **The joined parameters.** -/
def join (κ : FreePunct C₂ → ℤ) (q : (D.𝓕₁.PSp D.N hC₁) 0 × (D.𝓕₂.PSp D.N hC₂) 0) : (D.𝓕.PSp D.N hB) 0 :=
  (h.joinG hC₁ hC₂ hB q.1.1 (shiftG hC₂ κ q.2.1), D.σ (q.1.2, q.2.2))

/-- The limit of the parameters of the maps. -/
def vInf (κ : FreePunct C₂ → ℤ) : (ZSp δ hB D.N) 0 := h.low.extZ hC₁ hB h.resL D.N 0 D.v₁ + h.upp.extZ hC₂ hB h.resU D.N 0 (shiftZ hC₂ κ D.v₂)

theorem join_zero (κ : FreePunct C₂ → ℤ) : D.join κ (D.𝓕₁.pZero D.N hC₁ D.v₁, D.𝓕₂.pZero D.N hC₂ D.v₂) = D.𝓕.pZero D.N hB (D.vInf κ) :=
  Prod.ext (h.joinG_zero hC₁ hC₂ hB D.v₁ (shiftZ hC₂ κ D.v₂)) D.σ_zero

theorem continuous_join (κ : FreePunct C₂ → ℤ) : Continuous (D.join κ) := by
  have h2 : Continuous fun q : (D.𝓕₂.PSp D.N hC₂) 0 => shiftG hC₂ κ q.1 := by
    have h3 : Continuous fun q : (D.𝓕₂.PSp D.N hC₂) 0 => q.1 := continuous_fst
    exact (continuous_fst.comp h3).prodMk ((continuous_fst.comp (continuous_snd.comp h3)).prodMk ((continuous_shiftZ hC₂ κ).comp (continuous_snd.comp (continuous_snd.comp h3))))
  exact Continuous.prodMk ((h.continuous_joinG hC₁ hC₂ hB).comp ((continuous_fst.comp continuous_fst).prodMk (h2.comp continuous_snd)))
    (D.σ_cont.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

/-- **The map of the limit is the one of `B`.** -/
theorem mapOf_vInf (κ : FreePunct C₂ → ℤ) : ∀ y ∉ B.punct, mapOf δ D.𝓕.𝔅 D.L hB (D.vInf κ) y = (B.a y, D.L.emb (B.u y)) := fun y hy => by
  rcases h.cover y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have hy' : y ∉ C₁.punct := fun h1 => hy ((h.resL.punct y).2 h1)
    rw [← h.resL.mapOf_resZ hC₁ hB D.disc₁ D.loop₁ 0 (D.vInf κ) hy', vInf, h.low.resZ_ext_add h.upp hC₁ hC₂ hB h.resL h.resU h.disj, D.T₁.center.1 y hy', D.loop₁.emb, h.low.a, h.low.u]
  · have hy' : y ∉ C₂.punct := fun h1 => hy ((h.resU.punct y).2 h1)
    rw [← h.resU.mapOf_resZ hC₂ hB D.disc₂ D.loop₂ 0 (D.vInf κ) hy', vInf, add_comm, h.upp.resZ_ext_add h.low hC₂ hC₁ hB h.resU h.resL h.disj.symm, mapOf_shiftZ, D.T₂.center.1 y hy', D.loop₂.emb, h.upp.a, h.upp.u]

theorem _root_.SFT.BuildingFamily.eventually_famPar {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {N : ℕ} (hB : B.IsBuilding 3 (δ.δ 0).δ) (v₀ : (ZSp δ hB N) 0) : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O :=
  eventually_all.2 fun c => (𝓕.tendsto_famPar (hB := hB) v₀ c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)

/-- **The glued building with the joined parameters**, near the centres: it exists, and it consists of the glued buildings of the two parts, with the angles `ϑ`. -/
theorem eventually_member (κ : FreePunct C₂ → ℤ) : ∀ᶠ q : (D.𝓕₁.PSp D.N hC₁) 0 × (D.𝓕₂.PSp D.N hC₂) 0 in 𝓝 (D.𝓕₁.pZero D.N hC₁ D.v₁, D.𝓕₂.pZero D.N hC₂ D.v₂), (∀ m, 0 ≤ q.1.1.1 m) → (∀ m, 0 ≤ q.2.1.1 m) →
    (∀ ζ ∉ (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1).punct, (glueMap β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1 ζ).2 ∈ range D.L₁.emb) →
    (∀ ζ ∉ (glueBuilding β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) (shiftG hC₂ κ q.2.1)).punct, (glueMap β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) (shiftG hC₂ κ q.2.1) ζ).2 ∈ range D.L₂.emb) →
    (∀ m, 0 ≤ (D.join κ q).1.1 m) ∧ ∃ hb : (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1).punct, (glueMap β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1 ζ).2 ∈ range D.L.emb) ∧
      ∀ (hb₁ : (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1).IsBuilding 3 (δ.δ 0).δ) (hb₂ : (glueBuilding β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) (shiftG hC₂ κ q.2.1)).IsBuilding 3 (δ.δ 0).δ),
      ∃ a b, Nonempty (Building.HalvesUpTo (α := ⟨_, _, hb₁⟩) (β := ⟨_, _, hb₂⟩) (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) a b) ∧
        ∀ (z₁ : FreePunct C₁) (z₂ : FreePunct C₂) (_ : B.IsIface (e₁ z₁.1) (e₂ z₂.1)),
          (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1).IsIface (a (MultiDisks.proj D.𝓕₁.𝔅.𝒟 _ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z₁.1)) (b (MultiDisks.proj D.𝓕₂.𝔅.𝒟 _ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) z₂.1)) ∧
          Prod.map (tm _ _ a (MultiDisks.proj D.𝓕₁.𝔅.𝒟 _ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z₁.1)) (tm _ _ b (MultiDisks.proj D.𝓕₂.𝔅.𝒟 _ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) z₂.1)) ⁻¹'
              (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1).angle (a (MultiDisks.proj D.𝓕₁.𝔅.𝒟 _ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z₁.1)) (b (MultiDisks.proj D.𝓕₂.𝔅.𝒟 _ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) z₂.1)) =
            Prod.map (MultiDisks.D D.𝓕₁.𝔅.𝒟 (gluePar q.1.1) (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z₁.1) (MultiDisks.D D.𝓕₂.𝔅.𝒟 (gluePar (shiftG hC₂ κ q.2.1)) (D.𝓕₂.agrees_parO (hB := hC₂) q.2) z₂.1) ''
              crossRays (D.𝓕₁.𝔅.chart z₁.1) (D.𝓕₂.𝔅.chart z₂.1) z₁.1 z₂.1 ((((ZSp.par q.2.1.2.2).2 z₂).2 + κ z₂ - ((ZSp.par q.1.1.2.2).2 z₁).2) / covOf B (e₁ z₁.1)) := by
  have hj : Tendsto (D.join κ) (𝓝 (D.𝓕₁.pZero D.N hC₁ D.v₁, D.𝓕₂.pZero D.N hC₂ D.v₂)) (𝓝 (D.𝓕.pZero D.N hB (D.vInf κ))) := D.join_zero κ ▸ (D.continuous_join κ).tendsto _
  have hs : Tendsto (fun q => (D.join κ q).2) (𝓝 (D.𝓕₁.pZero D.N hC₁ D.v₁, D.𝓕₂.pZero D.N hC₂ D.v₂)) (𝓝 0) := (continuous_snd.tendsto (D.𝓕.pZero D.N hB (D.vInf κ))).comp hj
  have hg : ∀ᶠ p in 𝓝 (D.𝓕.pZero D.N hB (D.vInf κ)), p.1 ∈ glueOpen hB := ((isOpen_glueOpen hB).preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1
  filter_upwards [hj.eventually (D.values fun y hy => congrArg Prod.snd (D.mapOf_vInf κ y hy)), hj.eventually (D.𝓕.eventually_famPar hB (D.vInf κ)), hj.eventually hg, hs.eventually D.hol₁, hs.eventually D.hol₂,
    (continuous_fst.tendsto _).eventually (D.𝓕₁.eventually_famPar hC₁ D.v₁), (continuous_snd.tendsto _).eventually (D.𝓕₂.eventually_famPar hC₂ D.v₂)] with q a1 a2 a3 a4 a5 a6 a7 r₁ r₂ val₁ val₂
  have hr : ∀ m, 0 ≤ (D.join κ q).1.1 m := h.joinG_nonneg hC₁ hC₂ hB r₁ r₂
  have hx : (D.join κ q).1 ∈ glueDom hB := ⟨a3, hr⟩
  have key := h.member hC₁ hC₂ hβ D.disc₁ D.disc₂ D.loop₁ D.loop₂ (D.𝓕.agrees_parO (D.join κ q)) (D.𝓕₁.agrees_parO (hB := hC₁) q.1) (D.𝓕₂.agrees_parO (hB := hC₂) q.2) hx
    (h.resG_joinG₁ hC₁ hC₂ hB q.1.1 (shiftG hC₂ κ q.2.1)) (h.resG_joinG₂ hC₁ hC₂ hB q.1.1 (shiftG hC₂ κ q.2.1))
    (fun y v => by
      rw [D.𝓕₁.parO_snd (a6 y.1), D.𝓕.parO_snd (a2 (e₁ y).1), ← a4 y v]
      exact congrArg (fun w : D.𝓕₁.DefPar => tm (NodedSurface.sigma Y₁) (NodedSurface.sigma Y) e₁ y (((D.𝓕₁.S.G y.1).𝔡.j (w y.1)).J y.2 v)) (D.lam_σ₁ (q.1.2, q.2.2)).symm)
    (fun y v => by
      rw [D.𝓕₂.parO_snd (a7 y.1), D.𝓕.parO_snd (a2 (e₂ y).1), ← a5 y v]
      exact congrArg (fun w : D.𝓕₂.DefPar => tm (NodedSurface.sigma Y₂) (NodedSurface.sigma Y) e₂ y (((D.𝓕₂.S.G y.1).𝔡.j (w y.1)).J y.2 v)) (D.lam_σ₂ (q.1.2, q.2.2)).symm)
    (h.uncutL hC₁ hC₂ hB q.1.1 (shiftG hC₂ κ q.2.1)) (h.uncutU hC₁ hC₂ hB q.1.1 (shiftG hC₂ κ q.2.1)) val₁ val₂
  have hb := a1 hr key.1
  refine ⟨hr, hb, fun ζ hζ => ?_, fun hb₁ hb₂ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep (D.𝓕.agrees_parO (D.join κ q)) ζ
    exact key.1 p hp fun h1 => hζ ((glueBuilding_mem_punct hx hp).2 h1)
  · obtain ⟨a, b, i1, -, -, i4⟩ := key.2 hb hb₁ hb₂
    refine ⟨a, b, i1, fun z₁ z₂ hi => ?_⟩
    have hp₁ : z₁.1 ∈ C₁.punct := z₁.2.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
    have hp₂ : z₂.1 ∈ C₂.punct := z₂.2.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
    obtain ⟨j1, j2⟩ := i4 z₁.1 z₂.1 hp₁ hp₂ hi (MultiDisks.core_subset_dom (D.𝓕₁.𝔅.free_subset_core _ (free_sub z₁))) (MultiDisks.core_subset_dom (D.𝓕₂.𝔅.free_subset_core _ (free_sub z₂)))
    refine ⟨j1, j2.trans ?_⟩
    have h5 : ((ZSp.par (D.join κ q).1.2.2).1 ⟨(e₁ z₁.1, e₂ z₂.1), hi⟩).2.2.2 = _ := h.angle_ext hC₁ hC₂ q.1.1.2.2 (shiftZ hC₂ κ q.2.1.2.2) z₁ z₂ hi
    rw [h5]
    rfl

/-- The glued building of the lower part. -/
abbrev low (q : (D.𝓕₁.PSp D.N hC₁) 0) (hb₁ : (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q) q.1).IsBuilding 3 (δ.δ 0).δ) : Building H 3 (δ.δ 0).δ := ⟨_, _, hb₁⟩

/-- **The interface pairs and angles of a matching** are `([z₁], [z₂])`, for the interface pairs `(e₁(z₁), e₂(z₂))` of `B`, with the angles given by the phases, changed by `κ`. -/
def MatchesAt (κ : FreePunct C₂ → ℤ) (q : (D.𝓕₁.PSp D.N hC₁) 0 × (D.𝓕₂.PSp D.N hC₂) 0) (hb₁ : (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1).IsBuilding 3 (δ.δ 0).δ)
    (t : GlueTuple H Y₂ D.N) (hb₂ : t.2.1.IsBuilding 3 (δ.δ 0).δ) (M : Building.Matching (D.low q.1 hb₁) (⟨t.1, t.2.1, hb₂⟩ : Building H 3 (δ.δ 0).δ)) : Prop :=
  ∀ (z₁ : FreePunct C₁) (z₂ : FreePunct C₂) (_ : B.IsIface (e₁ z₁.1) (e₂ z₂.1)) (z : (D.low q.1 hb₁).data.pos), z.1 = MultiDisks.proj D.𝓕₁.𝔅.𝒟 _ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z₁.1 →
    (M.e z).1 = t.2.2.2.1 z₂.1 ∧ M.angle z = Prod.map (MultiDisks.D D.𝓕₁.𝔅.𝒟 (gluePar q.1.1) (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z₁.1) (t.2.2.2.2 z₂.1) ''
      crossRays (D.𝓕₁.𝔅.chart z₁.1) (D.𝓕₂.𝔅.chart z₂.1) z₁.1 z₂.1 ((((ZSp.par q.2.1.2.2).2 z₂).2 + κ z₂ - ((ZSp.par q.1.1.2.2).2 z₁).2) / covOf B (e₁ z₁.1))

/-- The glued building with the joined parameters is stacked along a matching with these angles. -/
theorem eventually_exists_matching (κ : FreePunct C₂ → ℤ) : ∀ᶠ q : (D.𝓕₁.PSp D.N hC₁) 0 × (D.𝓕₂.PSp D.N hC₂) 0 in 𝓝 (D.𝓕₁.pZero D.N hC₁ D.v₁, D.𝓕₂.pZero D.N hC₂ D.v₂), (∀ m, 0 ≤ q.1.1.1 m) → (∀ m, 0 ≤ q.2.1.1 m) →
    (∀ ζ ∉ (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1).punct, (glueMap β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1 ζ).2 ∈ range D.L₁.emb) →
    ∀ t : GlueTuple H Y₂ D.N, glueTuple hC₂ D.𝓕₂.𝔅 D.L₂ β (D.𝓕₂.agrees_parO (hB := hC₂) q.2) (shiftG hC₂ κ q.2.1) = t → (∀ ζ ∉ t.2.1.punct, (t.2.2.1 ζ).2 ∈ range D.L₂.emb) →
    (∀ m, 0 ≤ (D.join κ q).1.1 m) ∧ ∃ hb : (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1).punct, (glueMap β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1 ζ).2 ∈ range D.L.emb) ∧
      ∀ hb₁ hb₂, ∃ M, D.MatchesAt κ q hb₁ t hb₂ M ∧ Nonempty (Building.Iso (Building.stack le_rfl (δ.δ 0).pos M) (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ)) := by
  filter_upwards [D.eventually_member κ] with q key r₁ r₂ val₁ t ht val₂
  subst ht
  obtain ⟨hr, hb, hv, h1⟩ := key r₁ r₂ val₁ val₂
  refine ⟨hr, hb, hv, fun hb₁ hb₂ => ?_⟩
  obtain ⟨a, b, ⟨K⟩, h2⟩ := h1 hb₁ hb₂
  obtain ⟨M, m1, m2, m3⟩ := K.exists_matching le_rfl (δ.δ 0).pos (δ.δ 0).lt
  refine ⟨M, ?_, m3⟩
  rintro z₁ z₂ hi ⟨_, hz⟩ rfl
  obtain ⟨i1, i2⟩ := h2 z₁ z₂ hi
  have h3 : (M.e ⟨_, hz⟩).1 = MultiDisks.proj D.𝓕₂.𝔅.𝒟 _ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) z₂.1 := K.emb_b.injective (BuildingData.eq_of_nodes (m1 ⟨_, hz⟩).1 i1.1)
  refine ⟨h3, (m2 _).trans ?_⟩
  rw [h3]
  exact i2

/-- **Every matching has such angles**: a building stacked from glued buildings of the two parts, along the bijection given by `B`, is a glued building of `B` with joined parameters, for some `κ` of a finite set. -/
theorem exists_stack_iso {ε : C₁.pos ≃ C₂.neg} (hε : ∀ z, B.IsIface (e₁ z.1) (e₂ (ε z).1)) : ∃ 𝒦 : Set (FreePunct C₂ → ℤ), 𝒦.Finite ∧
    ∀ᶠ q : (D.𝓕₁.PSp D.N hC₁) 0 × (D.𝓕₂.PSp D.N hC₂) 0 in 𝓝 (D.𝓕₁.pZero D.N hC₁ D.v₁, D.𝓕₂.pZero D.N hC₂ D.v₂), (∀ m, 0 ≤ q.1.1.1 m) → (∀ m, 0 ≤ q.2.1.1 m) →
    (∀ ζ ∉ (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1).punct, (glueMap β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1 ζ).2 ∈ range D.L₁.emb) →
    (∀ ζ ∉ (glueBuilding β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) q.2.1).punct, (glueMap β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) q.2.1 ζ).2 ∈ range D.L₂.emb) →
    ∀ (hb₁ : (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) q.1.1).IsBuilding 3 (δ.δ 0).δ) (hb₂ : (glueBuilding β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) q.2.1).IsBuilding 3 (δ.δ 0).δ)
      (M : Building.Matching (D.low q.1 hb₁) (⟨_, _, hb₂⟩ : Building H 3 (δ.δ 0).δ)),
      (∀ (z₁ : C₁.pos) (z : (D.low q.1 hb₁).data.pos), z.1 = MultiDisks.proj D.𝓕₁.𝔅.𝒟 _ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z₁.1 → (M.e z).1 = MultiDisks.proj D.𝓕₂.𝔅.𝒟 _ (D.𝓕₂.agrees_parO (hB := hC₂) q.2) (ε z₁).1) →
    ∃ κ ∈ 𝒦, (∀ m, 0 ≤ (D.join κ q).1.1 m) ∧ ∃ hb : (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1).punct, (glueMap β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ q)) (D.join κ q).1 ζ).2 ∈ range D.L.emb) ∧
      Nonempty (Building.Iso (Building.stack le_rfl (δ.δ 0).pos M) (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ)) := by
  classical
  have fp : Finite C₁.pos := hC₁.finite_pos.to_subtype
  have ff : Finite (FreePunct C₂) := (hC₂.finite_neg.union hC₂.finite_pos).to_subtype
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ z : C₁.pos, covOf B (e₁ z.1) ≤ c := by
    obtain ⟨c, hc⟩ := (finite_range fun z : C₁.pos => covOf B (e₁ z.1)).bddAbove
    exact ⟨c, fun z => hc ⟨z, rfl⟩⟩
  have h𝒦 : {κ : FreePunct C₂ → ℤ | ∀ z, κ z ∈ Icc (0 : ℤ) c}.Finite := Set.Finite.pi' fun _ => finite_Icc _ _
  refine ⟨_, h𝒦, ?_⟩
  filter_upwards [(eventually_all_finite h𝒦).2 fun κ _ => D.eventually_exists_matching κ] with q key r₁ r₂ val₁ val₂ hb₁ hb₂ M hM
  have key' := fun κ hκ => key κ hκ r₁ r₂ val₁ _ (glueTuple_shiftG hC₂ D.𝓕₂.𝔅 D.L₂ κ β (D.𝓕₂.agrees_parO (hB := hC₂) q.2) q.2.1) val₂
  obtain ⟨_, _, _, h0⟩ := key' 0 fun _ => ⟨le_rfl, Int.natCast_nonneg _⟩
  obtain ⟨M₀, m₀, -⟩ := h0 hb₁ hb₂
  let fr₁ : C₁.pos → FreePunct C₁ := fun z => ⟨z.1, Or.inr z.2⟩
  let fr₂ : C₁.pos → FreePunct C₂ := fun z => ⟨(ε z).1, Or.inl (ε z).2⟩
  let pr : C₁.pos → (D.low q.1 hb₁).data.pos := fun z => ⟨MultiDisks.proj D.𝓕₁.𝔅.𝒟 _ (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z.1, ⟨z.1, z.2, rfl⟩⟩
  let θ : (FreePunct C₂ → ℤ) → C₁.pos → ℝ := fun κ z => (((ZSp.par q.2.1.2.2).2 (fr₂ z)).2 + κ (fr₂ z) - ((ZSp.par q.1.1.2.2).2 (fr₁ z)).2) / covOf B (e₁ z.1)
  let ray : C₁.pos → ℝ → Set (E2 × E2) := fun z t => Prod.map (MultiDisks.D D.𝓕₁.𝔅.𝒟 (gluePar q.1.1) (D.𝓕₁.agrees_parO (hB := hC₁) q.1) z.1) (MultiDisks.D D.𝓕₂.𝔅.𝒟 (gluePar q.2.1) (D.𝓕₂.agrees_parO (hB := hC₂) q.2) (ε z).1) ''
      crossRays (D.𝓕₁.𝔅.chart z.1) (D.𝓕₂.𝔅.chart (ε z).1) z.1 (ε z).1 t
  have hj : ∀ z : C₁.pos, ∃ j : ℕ, j < covOf B (e₁ z.1) ∧ M.angle (pr z) = ray z (θ 0 z + j / covOf B (e₁ z.1)) := fun z => by
    have c₁ := D.𝓕₁.𝔅.free_subset_core (gluePar q.1.1) (free_sub (fr₁ z))
    have c₂ := D.𝓕₂.𝔅.free_subset_core (gluePar q.2.1) (free_sub (fr₂ z))
    obtain ⟨φ₁, f1, -, f2⟩ := exists_coreChart (D.𝓕₁.agrees_parO (hB := hC₁) q.1) c₁ (D.𝓕₁.agrees_free _ (fr₁ z).2) (D.𝓕₁.𝔅.isHolChart (Or.inl (Or.inl (Or.inl z.2)))).1
    obtain ⟨φ₂, g1, -, g2⟩ := exists_coreChart (D.𝓕₂.agrees_parO (hB := hC₂) q.2) c₂ (D.𝓕₂.agrees_free _ (fr₂ z).2) (D.𝓕₂.𝔅.isHolChart (Or.inl (Or.inr (Or.inl (ε z).2)))).1
    have hr : ∀ t, ray z t = crossRays φ₁ φ₂ _ _ t := image_crossRays _ _ (MultiDisks.core_subset_dom c₁) (MultiDisks.core_subset_dom c₂) f2 g2
    obtain ⟨n1, n2⟩ := m₀ (fr₁ z) (fr₂ z) (hε z) (pr z) rfl
    obtain ⟨P, hP⟩ : ∃ P, C₁.orbit z.1 = some P := Option.ne_none_iff_exists'.1 fun h1 => (hC₁.orbit_none _).1 h1 (Or.inl (Or.inl z.2))
    have hk : covOf B (e₁ z.1) = P.1.k := by rw [covOf, ← h.low.orbit, hP]; rfl
    have hP' : (D.low q.1 hb₁).data.orbit (pr z).1 = some P := (glueBuilding_orbit (MultiDisks.core_subset_dom c₁)).trans hP
    have n3 : (M₀.e (pr z)).1 = MultiDisks.proj D.𝓕₂.𝔅.𝒟 (gluePar q.2.1) (D.𝓕₂.agrees_parO (hB := hC₂) q.2) (fr₂ z).1 := n1
    obtain ⟨j, j1, j2⟩ := Building.Matching.exists_angle le_rfl (δ.δ 0).pos (δ.δ 0).lt M₀ M (z := pr z) (Subtype.ext (n1.trans (hM z _ rfl).symm)) hP' f1 (n3 ▸ g1) (θ := θ 0 z) (by rw [n3]; exact n2.trans (hr _))
    refine ⟨j, hk ▸ j1, ?_⟩
    rw [hr, hk, j2, n3]
    rfl
  choose j j1 j2 using hj
  let κ : FreePunct C₂ → ℤ := fun z => if hz : z.1 ∈ C₂.neg then j (ε.symm ⟨z.1, hz⟩) else 0
  have hκ : ∀ z, κ (fr₂ z) = j z := fun z => by
    simp only [κ, fr₂, (ε z).2, dif_pos, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hκ𝒦 : κ ∈ {κ : FreePunct C₂ → ℤ | ∀ z, κ z ∈ Icc (0 : ℤ) c} := fun z => by
    by_cases hz : z.1 ∈ C₂.neg
    · simp only [κ, dif_pos hz]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast (j1 _).le.trans (hc _)⟩
    · simp only [κ, dif_neg hz]
      exact ⟨le_rfl, Int.natCast_nonneg _⟩
  obtain ⟨hr, hb, hv, h1⟩ := key' κ hκ𝒦
  obtain ⟨M₁, m₁, hM₁⟩ := h1 hb₁ hb₂
  have hpr : ∀ z, ∃ z₁, pr z₁ = z := by
    rintro ⟨_, z₁, h2, rfl⟩
    exact ⟨⟨z₁, h2⟩, rfl⟩
  have e : M = M₁ := by
    refine Building.Matching.ext' (Equiv.ext fun z => ?_) fun z => ?_
    · obtain ⟨z, rfl⟩ := hpr z
      exact Subtype.ext ((hM z _ rfl).trans (m₁ (fr₁ z) (fr₂ z) (hε z) (pr z) rfl).1.symm)
    · obtain ⟨z, rfl⟩ := hpr z
      refine (j2 z).trans (Eq.trans ?_ (m₁ (fr₁ z) (fr₂ z) (hε z) (pr z) rfl).2.symm)
      refine congrArg (ray z) (Eq.trans ?_ (show θ κ z = _ from rfl))
      simp only [θ, hκ, Pi.zero_apply, Int.cast_zero, Int.cast_natCast]
      ring
  exact ⟨κ, hκ𝒦, hr, hb, hv, e ▸ hM₁⟩

end JoinFam

end SFT
