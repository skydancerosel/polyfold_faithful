import SFT.Perturbation.PieceLimitsDepth
import SFT.Perturbation.VisibleLimits
import SFT.Building.RestrictTransition
import SFT.Building.FamConvPoints
import SFT.Building.Fullness
import SFT.Building.PreUniformizer

/-!
# Transitions near the centre, with points and depths

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

Let `𝓕` be a family at the building `B`, `X'` a chart at `B'`, and `Φ : B → B'` an isomorphism. The members of `𝓕` near the centre are isomorphic to members of `X'`. Here the isomorphisms are chosen near `Φ`:

* `IsMember`: the parameters of the members of a family; `IsMember.glueSeq`: members which tend to the centre are data for the limits of glued buildings.
* `IsTests`: finitely many pairs `(K, V)`, `K ⊆ S'` compact and off the nodal points, `V ⊆ S` open with `Φ⁻¹(K) ⊆ V`; `PassesTests`: the points `[y']`, `y' ∈ K`, are the images of points `[y]`, `y ∈ V`.
* **`exists_near_member`**: for every neighbourhood `U` of the centre of `X'`, every depth `ℓ'` and all tests there is a depth `ℓ`, such that every member of `𝓕` near the centre is isomorphic to a member of `X'` with parameter in `U`, by an isomorphism which passes the tests and maps the part of depth `> ℓ` into the part of depth `> ℓ'`.
* **`FamTarget.exists_near_member`**: the same for a family on the right side, without the depths.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Members of a family -/

section Member

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-- **The parameters of the members of a family**: the glued data are a building with values in `ℝ × Q`. -/
structure IsMember (𝓕 : BuildingFamily B P F) (L : BaseLoops B N) (β : ℝ → ℝ) (p : (𝓕.PSp N hB) 0) : Prop where
  dom : p.1 ∈ glueDom hB
  isBuilding : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ
  value : ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb

variable {𝓕 : BuildingFamily B P F} {L : BaseLoops B N} {β : ℝ → ℝ}

/-- The member. -/
def IsMember.bld {p : (𝓕.PSp N hB) 0} (hp : IsMember 𝓕 L β p) : Building H 3 (δ.δ 0).δ := ⟨_, _, hp.isBuilding⟩

/-- The centre is a member. -/
theorem isMember_center (hβ : Neck.IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) : IsMember 𝓕 L β (𝓕.pZero N hB v₀) := by
  obtain ⟨-, hb, hv, -⟩ := exists_center_iso (𝓕 := 𝓕) (L := L) (β := β) hβ h₀
  exact ⟨mem_glueDom_of_zero rfl rfl, hb, hv⟩

/-- **Members which tend to the centre.** -/
theorem IsMember.glueSeq {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → (𝓕.PSp N hB) 0} (hp : ∀ n, IsMember 𝓕 L β (p n)) (hβ : Neck.IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (hl : Tendsto p 𝒰 (𝓝 (𝓕.pZero N hB v₀))) :
    GlueSeq β L 𝒰 (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (fun n => 𝓕.agrees_parO (p n)) (fun n => (p n).1) (𝓕.pZero N hB v₀).1 where
  tendsto := .of_tendsto ((continuous_fst.tendsto (𝓕.pZero N hB v₀)).comp hl)
  mem₀ := (isMember_center hβ h₀).dom
  mem n := (hp n).dom
  charts c := chartsConverge_of_tendsto (by
    have h1 : Tendsto (fun n => 𝓕.parO (p n)) 𝒰 (𝓝 (𝓕.parO (𝓕.pZero N hB v₀))) := by
      have h2 := (BuildingFamily.tendsto_parO (𝓕 := 𝓕) v₀).comp hl
      have h3 : 𝓕.parO (𝓕.pZero N hB v₀) = 0 := funext fun c => Subtype.ext ((optO_val _ (by rw [𝓕.famPar_zero v₀ c]; exact 𝓕.T.zero_mem c)).trans (𝓕.famPar_zero v₀ c))
      rw [h3]; exact h2
    have h3 : Continuous fun o : 𝓕.T.Par => (o c).1.2 := continuous_snd.comp (continuous_subtype_val.comp (continuous_apply c))
    exact ((𝓕.S.G c).𝔡.smooth _ ((𝓕.T.F c).v_mem (𝓕.parO _ c))).continuousAt.tendsto.comp ((h3.tendsto _).comp h1))
  free n z hz q hq := 𝓕.free_agrees z hz q.1 q.2 (image_mono ball_subset_closedBall hq) _ ((𝓕.T.F q.1).v_mem (𝓕.parO (p n) q.1))
  val₀ := (isMember_center hβ h₀).value
  val := Eventually.of_forall fun n => (hp n).value

theorem ChartData.isMember {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) : IsMember X.𝓕 X.L X.β p := ⟨ChartData.mem_glueDom hp, ChartData.isBuilding hp, ChartData.mem_range hp⟩

end Member

/-! ## 2. Tests -/

section Tests

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {P' F' : Set (NodedSurface.sigma Y').S} {N N' : ℕ}
  {𝓕 : BuildingFamily B P F} {𝓕' : BuildingFamily B' P' F'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ}

/-- **Tests**: pairs `(K, V)`, `K ⊆ S'` compact and off the nodal points, `V ⊆ S` open with `Φ⁻¹(K) ⊆ V`. -/
structure IsTests (Φ : Building.Iso (bld hB) (bld hB')) {T : Type} (K : T → Set (NodedSurface.sigma Y').S) (V : T → Set (NodedSurface.sigma Y).S) : Prop where
  isCompact : ∀ j, IsCompact (K j)
  off : ∀ j, Disjoint (K j) (NodedSurface.sigma Y').nodalPts
  isOpen : ∀ j, IsOpen (V j)
  mem : ∀ j, ∀ y, Φ.φ.φ y ∈ K j → y ∈ V j

/-- **The isomorphism `e` passes the tests**: `[y']`, `y' ∈ K`, is the image of a point `[y]`, `y ∈ V`. -/
def PassesTests {p : (𝓕.PSp N hB) 0} {p' : (𝓕'.PSp N' hB') 0} (e : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).Iso (MultiDisks.glued 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p')))
    {T : Type} (K : T → Set (NodedSurface.sigma Y').S) (V : T → Set (NodedSurface.sigma Y).S) : Prop :=
  ∀ j, ∀ y' ∈ K j, ∃ y ∈ V j, y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) ∧ e.φ (𝓕.prP p y) = 𝓕'.prP p' y'

/-- **Isomorphisms near `Φ` pass the tests.** -/
theorem eventually_passesTests [CompactSpace Q] {ι : Type} {𝒰 : Ultrafilter ι} (hβ : Neck.IsCutoff β) (hβ' : Neck.IsCutoff β') {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) {v₀' : (ZSp δ hB' N') 0} (h₀' : IsCenter 𝓕'.𝔅 L' v₀')
    {p : ι → (𝓕.PSp N hB) 0} (hp : ∀ n, IsMember 𝓕 L β (p n)) (hl : Tendsto p 𝒰 (𝓝 (𝓕.pZero N hB v₀))) {p' : ι → (𝓕'.PSp N' hB') 0} (hp' : ∀ n, IsMember 𝓕' L' β' (p' n)) (hl' : Tendsto p' 𝒰 (𝓝 (𝓕'.pZero N' hB' v₀')))
    (e : ∀ n, Building.Iso (hp n).bld (hp' n).bld) (Φ : Building.Iso (bld hB) (bld hB'))
    (h : ∀ w ∉ (NodedSurface.sigma Y).nodalPts, ∃ ww : ι → (NodedSurface.sigma Y').S, Tendsto ww 𝒰 (𝓝 (Φ.φ.φ w)) ∧ ∀ᶠ n in 𝒰, (e n).φ.φ (𝓕.prP (p n) w) = 𝓕'.prP (p' n) (ww n))
    {T : Type} [Finite T] {K : T → Set (NodedSurface.sigma Y').S} {V : T → Set (NodedSurface.sigma Y).S} (hT : IsTests Φ K V) : ∀ᶠ n in 𝒰, PassesTests (e n).φ K V := by
  refine eventually_all.2 fun j => ?_
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  have hne : Nonempty (NodedSurface.sigma Y').S := by obtain ⟨y, -⟩ := hB'.nontrivial 0 (Nat.zero_le _); exact ⟨y⟩
  have h2 : ∀ n, ∃ z : (NodedSurface.sigma Y').S, (¬ ∀ y' ∈ K j, ∃ y ∈ V j, y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p n).1) ∧ (e n).φ.φ (𝓕.prP (p n) y) = 𝓕'.prP (p' n) y') →
      z ∈ K j ∧ ∀ y ∈ V j, y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p n).1) → (e n).φ.φ (𝓕.prP (p n) y) ≠ 𝓕'.prP (p' n) z := fun n => by
    by_cases h3 : ∀ y' ∈ K j, ∃ y ∈ V j, y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p n).1) ∧ (e n).φ.φ (𝓕.prP (p n) y) = 𝓕'.prP (p' n) y'
    · exact ⟨hne.some, fun h4 => absurd h3 h4⟩
    · push Not at h3
      obtain ⟨z, h4, h5⟩ := h3
      exact ⟨z, fun _ => ⟨h4, h5⟩⟩
  choose z hz using h2
  obtain ⟨y', hy', hlim⟩ := (hT.isCompact j).ultrafilter_le_nhds (𝒰.map z) (le_principal_iff.2 (h1.mono fun n h => (hz n h).1))
  have hlim : Tendsto z 𝒰 (𝓝 y') := hlim
  have hyn : y' ∉ (NodedSurface.sigma Y').nodalPts := disjoint_left.1 (hT.off j) hy'
  obtain ⟨w, rfl⟩ := Φ.φ.surjective y'
  have hwn : w ∉ (NodedSurface.sigma Y).nodalPts := fun h => hyn (by rw [← Φ.φ.preimage_nodalPts] at h; exact h)
  obtain ⟨ww, hw1, hw2⟩ := h w hwn
  obtain ⟨w', k1, k2⟩ := (IsMember.glueSeq hp hβ h₀ hl).exists_preimage hβ hβ' (IsMember.glueSeq hp' hβ' h₀' hl') (isMember_center hβ h₀).isBuilding (isMember_center hβ' h₀').isBuilding
    (Eventually.of_forall fun n => (hp n).isBuilding) (Eventually.of_forall fun n => (hp' n).isBuilding) (fun n => (e n).φ) (Eventually.of_forall fun n => (e n).rel) (gluePar_center v₀) (gluePar_center v₀') hwn hyn hw1 hw2 hlim
  obtain ⟨n, a1, a2, a3, a4⟩ := (h1.and ((k1.eventually ((hT.isOpen j).mem_nhds (hT.mem j w hy'))).and k2)).exists
  exact (hz n a1).2 _ a2 a3 a4

/-! ## 3. The transitions -/

/-- If the relation `R i y` holds for points `y` in every neighbourhood of `y₀`, for large `i`, then it holds for points `y_i → y₀`. -/
theorem exists_tendsto_of_forall_nhds {S : Type} [TopologicalSpace S] [FirstCountableTopology S] {l : Filter ℕ} (hl : l ≤ atTop) {R : ℕ → S → Prop} {y₀ : S} (h : ∀ W ∈ 𝓝 y₀, ∀ᶠ i in l, ∃ y ∈ W, R i y) :
    ∃ y : ℕ → S, Tendsto y l (𝓝 y₀) ∧ ∀ᶠ i in l, R i (y i) := by
  classical
  obtain ⟨W, hW⟩ := (𝓝 y₀).exists_antitone_basis
  have h1 : ∀ k, ∀ᶠ i in l, ∃ y ∈ W k, R i y := fun k => h _ (hW.1.mem_of_mem trivial)
  let m : ℕ → ℕ := fun i => Nat.findGreatest (fun k => ∃ y ∈ W k, R i y) i
  have h2 : ∀ i, ∃ y, (∃ y ∈ W 0, R i y) → y ∈ W (m i) ∧ R i y := fun i => by
    by_cases h3 : ∃ y ∈ W 0, R i y
    · obtain ⟨y, h4⟩ := Nat.findGreatest_spec (P := fun k => ∃ y ∈ W k, R i y) (Nat.zero_le i) h3
      exact ⟨y, fun _ => h4⟩
    · exact ⟨y₀, fun h4 => absurd h4 h3⟩
  choose y hy using h2
  refine ⟨y, hW.1.tendsto_right_iff.2 fun k _ => ?_, (h1 0).mono fun i hi => (hy i hi).2⟩
  filter_upwards [h1 0, h1 k, hl (eventually_ge_atTop k)] with i a b d
  exact hW.2 (Nat.le_findGreatest d b) (hy i a).1

/-- A sequence of points of a frequent set, and an ultrafilter. -/
theorem exists_seq_of_frequently {α : Type} {l : Filter α} [l.IsCountablyGenerated] {R : α → Prop} (h : ∃ᶠ a in l, R a) :
    ∃ (𝒰 : Ultrafilter ℕ) (x : ℕ → α), (𝒰 : Filter ℕ) ≤ atTop ∧ Tendsto x 𝒰 l ∧ ∀ i, R (x i) := by
  obtain ⟨x, h1, h2⟩ := exists_seq_forall_of_frequently h
  exact ⟨Ultrafilter.of atTop, x, Ultrafilter.of_le _, h1.mono_left (Ultrafilter.of_le _), h2⟩

/-- **The transition into a family, near the centre**, with isomorphisms which pass given tests. -/
theorem FamTarget.exists_near_member [CompactSpace Q] {hβ' : Neck.IsCutoff β'} {v₀' : (ZSp δ hB' N') 0} (𝔗 : FamTarget 𝓕' L' hβ' v₀') (hβ : Neck.IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (Φ : Building.Iso (bld hB) (bld hB'))
    {U : Set ((𝓕'.PSp N' hB') 0)} (hU : U ∈ 𝓝 (𝓕'.pZero N' hB' v₀')) {T : Type} [Finite T] {K : T → Set (NodedSurface.sigma Y').S} {V : T → Set (NodedSurface.sigma Y).S} (hT : IsTests Φ K V) :
    ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ hp : IsMember 𝓕 L β p, ∃ p' ∈ U, ∃ (hp' : IsMember 𝓕' L' β' p') (e : Building.Iso hp.bld hp'.bld), PassesTests e.φ K V := by
  obtain ⟨O, f, G, o1, o2, o3, o4, o5, o6⟩ := 𝔗.exists_transition_all 𝓕 L hβ h₀ Φ
  have hc : Tendsto f (𝓝[O ∩ {p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀)) (𝓝 (𝓕'.pZero N' hB' v₀')) := by
    have h1 := o4.isSc1.isSc0.continuousOn_base _ ⟨o2, fun _ => le_rfl⟩
    rw [ContinuousWithinAt, o3] at h1
    exact h1
  have hev : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) → p ∈ O ∧ f p ∈ U ∧ (f p).1 ∈ glueOpen hB' := by
    have h1 := hc.eventually (inter_mem hU (((isOpen_glueOpen hB').preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1))
    filter_upwards [eventually_nhdsWithin_iff.1 h1, o1.mem_nhds o2] with p a b hr using ⟨b, a ⟨b, hr⟩⟩
  have hmem : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ hp : IsMember 𝓕 L β p, p ∈ O ∧ f p ∈ U ∧ ∃ (hp' : IsMember 𝓕' L' β' (f p)) (e : Building.Iso hp.bld hp'.bld), G p e.φ := by
    filter_upwards [hev] with p a hp
    obtain ⟨a1, a2, a3⟩ := a hp.dom.2
    obtain ⟨b1, b2, b3, Ψ, b4⟩ := o5 p a1 hp.dom.2 hp.isBuilding hp.value
    exact ⟨a1, a2, ⟨⟨a3, b1⟩, b2, b3⟩, Ψ, b4⟩
  by_contra hcon
  obtain ⟨𝒰, p, h𝒰, hl, hR⟩ := exists_seq_of_frequently ((not_eventually.1 hcon).and_eventually hmem)
  have hp : ∀ i, ∃ hp : IsMember 𝓕 L β (p i), ¬ ∃ p' ∈ U, ∃ (hp' : IsMember 𝓕' L' β' p') (e : Building.Iso hp.bld hp'.bld), PassesTests e.φ K V := fun i => not_forall.1 (hR i).1
  choose hp hn using hp
  have k := fun i => (hR i).2 (hp i)
  choose k1 k2 hp' e he using k
  have hl' : Tendsto (fun i => f (p i)) 𝒰 (𝓝 (𝓕'.pZero N' hB' v₀')) := hc.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun i => ⟨k1 i, (hp i).dom.2⟩⟩)
  have hww : ∀ w ∉ (NodedSurface.sigma Y).nodalPts, ∃ ww : ℕ → (NodedSurface.sigma Y').S, Tendsto ww 𝒰 (𝓝 (Φ.φ.φ w)) ∧ ∀ᶠ i in 𝒰, (e i).φ.φ (𝓕.prP (p i) w) = 𝓕'.prP (f (p i)) (ww i) := fun w hw => by
    have : SecondCountableTopology (NodedSurface.sigma Y').S := ChartedSpace.secondCountable_of_sigmaCompact E2 _
    refine exists_tendsto_of_forall_nhds (S := (NodedSurface.sigma Y').S) (R := fun i y' => (e i).φ.φ (𝓕.prP (p i) w) = 𝓕'.prP (f (p i)) y') h𝒰 fun W hW => ?_
    obtain ⟨W', w1, w2, w3⟩ := _root_.mem_nhds_iff.1 hW
    filter_upwards [hl.eventually (o6 (K := {w}) isCompact_singleton (disjoint_singleton_left.2 hw) w2 fun y hy => by rw [mem_singleton_iff.1 hy]; exact w3)] with i hi
    obtain ⟨y', a1, a2⟩ := hi _ (he i) w rfl
    exact ⟨y', w1 a1, a2⟩
  obtain ⟨i, hi⟩ := (eventually_passesTests hβ hβ' h₀ 𝔗.center hp hl hp' hl' e Φ hww hT).exists
  exact hn i ⟨f (p i), k2 i, hp' i, e i, hi⟩

/-- **The member at `p` is isomorphic to a member of the chart `X'`** with parameter in `U`, by an isomorphism which passes the tests and maps the part of depth `> ℓ` into the part of depth `> ℓ'`. -/
def HasNearMember {p : (𝓕.PSp N hB) 0} (hp : IsMember 𝓕 L β p) (X' : ChartData δ) (U : Set (X'.Sp 0)) (ℓ ℓ' : ℝ) {T : Type} (K : T → Set (NodedSurface.sigma X'.Y).S) (V : T → Set (NodedSurface.sigma Y).S) : Prop :=
  ∃ p' ∈ U, ∃ (hp' : p' ∈ X'.O) (e : Building.Iso hp.bld (X'.glued p' hp')),
    (∀ ζ : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).S, ζ ∈ hiddenPart 𝓕.𝔅 (𝓕.agrees_parO p) p.1 ℓ → (e.φ.φ ζ : (MultiDisks.glued X'.𝓕.𝔅.𝒟 (gluePar p'.1) (X'.𝓕.agrees_parO p')).S) ∈ hiddenPart X'.𝓕.𝔅 (X'.𝓕.agrees_parO p') p'.1 ℓ') ∧
      PassesTests (𝓕' := X'.𝓕) (p' := p') e.φ K V

/-- **The transition into a chart, near the centre.** For every neighbourhood `U` of the centre of `X'`, every depth `ℓ'` and all tests there is a depth `ℓ` such that every member of `𝓕` near the centre is isomorphic to a member of `X'` with parameter in `U`,
by an isomorphism near `Φ` which maps the part of depth `> ℓ` into the part of depth `> ℓ'`. -/
theorem exists_near_member [CompactSpace Q] (hβ : Neck.IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (X' : ChartData δ) (Φ : Building.Iso (bld hB) (bld X'.hB)) {U : Set (X'.Sp 0)} (hU : U ∈ 𝓝 X'.center) (ℓ' : ℝ)
    {T : Type} [Finite T] {K : T → Set (NodedSurface.sigma X'.Y).S} {V : T → Set (NodedSurface.sigma Y).S} (hT : IsTests Φ K V) :
    ∃ ℓ : ℕ, ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ hp : IsMember 𝓕 L β p, HasNearMember hp X' U ℓ ℓ' K V := by
  obtain ⟨O, f, o1, o2, o3, o4, o5⟩ := 𝓕.exists_transition_center L hβ h₀ X' Φ
  have hc : Tendsto f (𝓝[O ∩ {p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀)) (𝓝 X'.center) := by
    have h1 := o4.isSc1.isSc0.continuousOn_base _ ⟨o2, fun _ => le_rfl⟩
    rw [ContinuousWithinAt, o3] at h1
    exact h1
  by_contra hcon
  have hcon' : ∀ k : ℕ, ∃ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ¬ ∀ hp : IsMember 𝓕 L β p, HasNearMember hp X' U k ℓ' K V := fun k h => hcon ⟨k, h.mono fun p h => not_not.1 h⟩
  have hfr : ∃ᶠ t in (atTop : Filter ℕ) ×ˢ 𝓝 (𝓕.pZero N hB v₀), (¬ ∀ hp : IsMember 𝓕 L β t.2, HasNearMember hp X' U t.1 ℓ' K V) ∧ t.2 ∈ O := by
    intro h
    obtain ⟨k, hk⟩ := h.curry.exists
    obtain ⟨p, h1, h2, h3⟩ := ((hcon' k).and_eventually (hk.and (o1.mem_nhds o2))).exists
    exact h2 ⟨h1, h3⟩
  obtain ⟨𝒰, x, h𝒰, hl, hR⟩ := exists_seq_of_frequently hfr
  have hO : ∀ i, (x i).2 ∈ O := fun i => (hR i).2
  have hp : ∀ i, IsMember 𝓕 L β (x i).2 := fun i => (Classical.not_forall.1 (hR i).1).choose
  have hn : ∀ i, ¬ HasNearMember (hp i) X' U (x i).1 ℓ' K V := fun i => (Classical.not_forall.1 (hR i).1).choose_spec
  have hℓ : Tendsto (fun i => ((x i).1 : ℝ)) 𝒰 atTop := tendsto_natCast_atTop_atTop.comp (tendsto_fst.comp hl)
  have hl2 : Tendsto (fun i => (x i).2) 𝒰 (𝓝 (𝓕.pZero N hB v₀)) := tendsto_snd.comp hl
  choose hq Ψ using fun i => o5 (x i).2 (hO i) (hp i).dom.2 (hp i).isBuilding (hp i).value
  have hql : Tendsto (fun i => f (x i).2) 𝒰 (𝓝 X'.center) := hc.comp (tendsto_nhdsWithin_iff.2 ⟨hl2, Eventually.of_forall fun i => ⟨hO i, (hp i).dom.2⟩⟩)
  let Ψ' : ∀ i, Building.Iso (hp i).bld (X'.glued (f (x i).2) (hq i)) := fun i => (Ψ i).some
  have S := IsMember.glueSeq hp hβ h₀ hl2
  -- the limit of the isomorphisms, and the automorphism which corrects them
  obtain ⟨F, r1, -, r3⟩ := S.exists_limit_iso hβ X'.hβ (IsMember.glueSeq (fun i => ChartData.isMember (hq i)) X'.hβ X'.h₀ hql) (isMember_center hβ h₀).isBuilding (ChartData.isBuilding X'.center_mem)
    (Eventually.of_forall fun i => (hp i).isBuilding) (Eventually.of_forall fun i => ChartData.isBuilding (hq i)) (fun i => (Ψ' i).φ) (Eventually.of_forall fun i => (Ψ' i).rel)
  obtain ⟨-, hb, hv, Θ, hΘ⟩ := exists_center_iso (𝓕 := 𝓕) (L := L) (β := β) hβ h₀
  obtain ⟨Θ', hΘ'⟩ := X'.exists_isoCenter
  let F₁ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued X'.center X'.center_mem) := Building.Iso.ofRel (α := ⟨_, _, hb⟩) (β := X'.glued X'.center X'.center_mem) F r1
  let F₂ : Building.Iso (bld hB) (bld X'.hB) := (Θ.trans F₁).trans Θ'.symm
  let g : X'.Aut := F₂.symm.trans Φ
  have hr : ∀ i, ChartData.act g (f (x i).2) ∈ X'.O := fun i => ChartData.act_mem g (hq i)
  have hrl : Tendsto (fun i => ChartData.act g (f (x i).2)) 𝒰 (𝓝 X'.center) := by
    have h1 := (continuous_of_isScSmooth (ChartData.isScSmooth_act g)).tendsto X'.center
    rw [ChartData.act_center] at h1
    exact h1.comp hql
  let e : ∀ i, Building.Iso (hp i).bld (X'.glued _ (hr i)) := fun i => (Ψ' i).trans (ChartData.famIso g (hq i) (hr i) rfl)
  have hH := S.hidden_map hβ X'.hβ (IsMember.glueSeq (fun i => ChartData.isMember (hr i)) X'.hβ X'.h₀ hrl) (isMember_center hβ h₀).isBuilding (ChartData.isBuilding X'.center_mem)
    (Eventually.of_forall fun i => (hp i).isBuilding) (Eventually.of_forall fun i => ChartData.isBuilding (hr i)) (fun i => (e i).φ) (Eventually.of_forall fun i => (e i).rel) hℓ ℓ'
  have hww : ∀ w ∉ (NodedSurface.sigma Y).nodalPts, ∃ ww : ℕ → (NodedSurface.sigma X'.Y).S, Tendsto ww 𝒰 (𝓝 (Φ.φ.φ w)) ∧ ∀ᶠ i in 𝒰, (e i).φ.φ (𝓕.prP (x i).2 w) = X'.𝓕.prP (ChartData.act g (f (x i).2)) (ww i) := fun w hw => by
    obtain ⟨c, w⟩ := w
    have hwn : w ∉ General.nodalPts (Y c) := fun h => hw (mem_nodalPts_sigma.2 h)
    have hd : w ∈ (𝓕.𝔅.𝒟 c).dom (gluePar (𝓕.pZero N hB v₀).1 c) := fun a ha => absurd (by rw [show gluePar (𝓕.pZero N hB v₀).1 = 0 from gluePar_center v₀]; rfl) ha
    obtain ⟨c', t', ξ', p', q', b1, b2, b3⟩ := r3 c _ _ _ _ (isLift_of_tendsto (S.tendsto.gluePar S.mem₀ S.mem c) hd hwn (q := fun _ => w) tendsto_const_nhds)
    have e1 : F₂.φ.φ ⟨c, w⟩ = ⟨c', p'⟩ := by
      refine Θ'.φ.φ.injective ((Θ'.φ.φ.apply_symm_apply _).trans ?_)
      refine Eq.trans (congrArg F.φ (hΘ ⟨c, w⟩)) (b2.trans (Eq.trans ?_ (hΘ' ⟨c', p'⟩).symm))
      exact congrArg (Sigma.mk c') b3.proj.symm
    have e2 : g.φ.φ ⟨c', p'⟩ = Φ.φ.φ ⟨c, w⟩ := by
      rw [← e1]; exact congrArg Φ.φ.φ (F₂.φ.φ.symm_apply_apply _)
    refine ⟨fun i => g.φ.φ ⟨c', q' i⟩, ?_, ?_⟩
    · rw [← e2]; exact (g.φ.φ.continuous.tendsto _).comp (tendsto_inc b3.lim)
    · filter_upwards [b1, b3.eq, b3.mem] with i d1 d2 d3
      have h1 : (Ψ' i).φ.φ (𝓕.prP (x i).2 ⟨c, w⟩) = ChartData.pr (f (x i).2) ⟨c', q' i⟩ := d1.trans (congrArg (Sigma.mk c') d2)
      exact (congrArg (ChartData.famIso g (hq i) (hr i) rfl).φ.φ h1).trans (ChartData.famIso_pr g (hq i) (hr i) rfl d3)
  have hP := eventually_passesTests hβ X'.hβ h₀ X'.h₀ hp hl2 (fun i => ChartData.isMember (hr i)) hrl e Φ hww hT
  obtain ⟨i, a1, a2, a3⟩ := (hH.and (hP.and (hrl.eventually hU))).exists
  exact hn i ⟨_, a3, hr i, e i, a1, a2⟩

end Tests

end SFT
