import SFT.Perturbation.VisibleLimits
import SFT.Perturbation.VisibleLimitsGlue

/-!
# Visible limits, 9: the theorem

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

* `ChartData.exists_iso_of_visible`: let `Ψ(p_n)`, `p_n → p`, be glued buildings of a chart `X`, and let `p'_n → q` be a bounded sequence of parameters of a chart `X'` with its weak limit `q`. If `Ψ(p_n)` and `Ψ'(p'_n)` agree to depths `ℓ_n → ∞` and `Ψ(p)`, `Ψ'(ρ(q))` have the same invariants, then
  `Ψ(p) ≅ Ψ'(ρ(q))`.
* `ScRetraction.exists_ball`, `ChartData.exists_ball_class`, `ChartData.exists_nhds_ball`: neighbourhoods of the building at the centre of a chart.
* **`visibleLimitsNear`**: visible limits with the invariants of `x` of buildings near `x` are near `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The invariants of a building determine the invariant of its surface and the number of its negative punctures. -/
theorem Building.partInv_eq_of_inv {α α' : Building H 3 (δ.δ 0).δ} (h : α'.inv = α.inv) : α'.data.partInv univ = α.data.partInv univ ∧ α'.data.neg.ncard = α.data.neg.ncard := by
  refine ⟨congrArg Prod.fst h, ?_⟩
  rw [← card_labels α'.isBuilding.finite_neg α'.data.orbit, ← card_labels α.isBuilding.finite_neg α.data.orbit]
  exact congrArg (fun t => Multiset.card t.2.1) h

namespace ChartData

variable {X X' : ChartData δ}

/-- **Limits of glued buildings which agree to depths `ℓ_n → ∞`.** -/
theorem exists_iso_of_visible [CompactSpace Q] {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q : X.Sp 0} (hq : q ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 q))
    {p' : ι → X'.Sp 0} (hp' : ∀ n, p' n ∈ X'.O) {q' : X'.Sp 0} (hq' : q' ∈ X'.retr.U) (h : GlueTendsto 𝒰 (fun n => (p' n).1) q'.1) (h' : Tendsto (fun n => (p' n).2) 𝒰 (𝓝 q'.2))
    {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop) (hi : ∀ᶠ n in 𝒰, ∃ e : (glued (p n) (hp n)).dom.Iso (glued (p' n) (hp' n)).dom, BuildingData.AgreesAlong e (glued (p n) (hp n)).data (glued (p' n) (hp' n)).data (hidden (p n) (ℓ n)))
    (hO : X'.retr q' ∈ X'.O) (hinv : (glued (X'.retr q') hO).inv = (glued q hq).inv) : Nonempty (Building.Iso (glued q hq) (glued (X'.retr q') hO)) := by
  obtain ⟨h1, h2, h3, h4⟩ := retr_eq_tau hp' hq' h
  have h5 : X'.𝓕.famPar (X'.retr q') = X'.𝓕.famPar q' := funext fun c => Prod.ext (funext fun e => by
    change glPar (X'.retr q').1 _ = glPar q'.1 _
    rw [h3]; exact glPar_tau X'.hβ _) (by rw [h3]; rfl)
  have S' := glueSeq_of_weak hp' h1 h5 (mem_glueDom_of_tauDom h2) h h' (h4 _)
  have hb : (glueBuilding X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (X'.retr q')) (tau X'.hβ X'.𝓕.𝔅 X'.L X'.hB q'.1)).IsBuilding 3 (δ.δ 0).δ := by
    have h6 := isBuilding h1
    have h7 : (X'.retr q').1 = tau X'.hβ X'.𝓕.𝔅 X'.L X'.hB q'.1 := congrArg Prod.fst h3
    rwa [h7] at h6
  obtain ⟨hb', ⟨Φ⟩⟩ := glueBuilding_tau h2 (X'.𝓕.agrees_parO (X'.retr q')) (h4 _) hb
  have key : ∀ y : (GSp δ X'.hB X'.N) 0, ∀ e : y = tau X'.hβ X'.𝓕.𝔅 X'.L X'.hB q'.1, ∀ hy : (glueBuilding X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (X'.retr q')) y).IsBuilding 3 (δ.δ 0).δ,
      Nonempty (Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) (⟨_, _, hy⟩ : Building H 3 (δ.δ 0).δ)) := by
    rintro _ rfl _
    exact ⟨Φ⟩
  obtain ⟨Φ'⟩ : Nonempty (Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) (glued (X'.retr q') hO)) := key _ (congrArg Prod.fst h3) (isBuilding h1)
  have h8 := Building.partInv_eq_of_inv ((Building.inv_iso Φ' le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm.trans hinv)
  obtain ⟨F, hF⟩ := (glueSeq_of_tendsto hp hq hl).exists_iso_of_visible X.hβ X'.hβ S' (isBuilding hq) hb' hℓ (hi.mono fun n ⟨e, he⟩ => ⟨isBuilding (hp n), isBuilding (hp' n), e, he⟩) h8.1 h8.2
  exact ⟨(Building.Iso.ofRel (α := glued q hq) (β := ⟨_, _, hb'⟩) F hF).trans Φ'⟩

/-- Near a point of the retract the retraction takes its values near the point. -/
theorem _root_.Polyfold.ScRetraction.exists_ball {E : ScBanach} {C : Set (E 0)} (R : ScRetraction E C) {o : E 0} (ho : o ∈ R.retract) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, (∀ q ∈ ball o r, q ∈ C → q ∈ R.U) ∧ ∀ q ∈ R.U, q ∈ ball o r → R q ∈ ball o ε := by
  obtain ⟨-, W, hW, h1⟩ := R.relOpen
  have h0 : o ∈ R.U := R.retract_subset ho
  have h2 : o ∈ W := (h1 ▸ h0 : o ∈ W ∩ _).1
  obtain ⟨r₁, hr₁, h3⟩ := Metric.isOpen_iff.1 hW _ h2
  have hc : ContinuousWithinAt R R.U o := R.isSc1.isSc0.continuousOn_base _ h0
  rw [ContinuousWithinAt, R.apply_eq_self_of_mem_retract ho] at hc
  obtain ⟨r₂, hr₂, h4⟩ := Metric.mem_nhdsWithin_iff.1 (hc (ball_mem_nhds o hε))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq hm => ?_, fun q hq hb => h4 ⟨ball_subset_ball (min_le_right _ _) hb, hq⟩⟩
  rw [h1]
  exact ⟨h3 (ball_subset_ball (min_le_left _ _) hq), hm⟩

/-- The glued buildings near the centre lie in a given neighbourhood of the building at the centre. -/
theorem exists_ball_class [CompactSpace Q] (hX : X.IsFull) {V : Set (buildings δ).OrbitSpace} (hV : IsOpen[orbitTop (buildingsData δ).compatible (buildingsData δ).cover] V)
    (h : buildingClass δ (glued X.center X.center_mem) ∈ V) : ∃ ε > 0, ∀ (p : X.Sp 0) (hp : p ∈ X.O), p ∈ ball X.center ε → buildingClass δ (glued p hp) ∈ V := by
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have hcl : ∀ q : X.Space, buildingClass δ (glued q.down.1 q.down.2) = (buildings δ).π (Ψ.1.obj q) := fun q => (buildingClass_eq_iff _).2 ⟨Building.Iso.refl _⟩
  have hc : Continuous fun q : X.Space => (buildings δ).π (Ψ.1.obj q) := continuous_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ
  have hc' : IsOpen {q : X.O | (buildings δ).π (Ψ.1.obj (ULift.up q)) ∈ V} := (hV.preimage hc).preimage continuous_uliftUp
  have h0 : (⟨X.center, X.center_mem⟩ : X.O) ∈ {q : X.O | (buildings δ).π (Ψ.1.obj (ULift.up q)) ∈ V} := by
    rw [mem_ofPred_eq, ← hcl]; exact h
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hc' _ h0
  refine ⟨ε, hε, fun p hp hb => ?_⟩
  have h2 : (⟨p, hp⟩ : X.O) ∈ {q : X.O | (buildings δ).π (Ψ.1.obj (ULift.up q)) ∈ V} := h1 hb
  rw [mem_ofPred_eq, ← hcl] at h2
  exact h2

/-- The glued buildings near the centre form a neighbourhood of the building at the centre. -/
theorem exists_nhds_ball [CompactSpace Q] (hX : X.IsFull) {r : ℝ} (hr : 0 < r) : ∃ M : Set (buildings δ).OrbitSpace, IsOpen[orbitTop (buildingsData δ).compatible (buildingsData δ).cover] M ∧
    buildingClass δ (glued X.center X.center_mem) ∈ M ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ M → ∃ (p : X.Sp 0) (hp : p ∈ X.O), p ∈ ball X.center r ∧ Nonempty (Building.Iso α (glued p hp)) := by
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have h4 : IsOpen {q : X.Space | q.down.1 ∈ ball X.center r} := isOpen_ball.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous)
  have h5 := isOpen_image_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ h4
  have hcl : ∀ q : X.Space, buildingClass δ (glued q.down.1 q.down.2) = (buildings δ).π (Ψ.1.obj q) := fun q => (buildingClass_eq_iff _).2 ⟨Building.Iso.refl _⟩
  have h6 : buildingClass δ (glued X.center X.center_mem) ∈ (fun q => (buildings δ).π (Ψ.1.obj q)) '' {q : X.Space | q.down.1 ∈ ball X.center r} := ⟨X.centerPt, mem_ball_self hr, (hcl X.centerPt).symm⟩
  refine ⟨_, h5, h6, fun α hα => ?_⟩
  obtain ⟨q, hq, h⟩ := hα
  have h7 : buildingClass δ α = buildingClass δ (glued q.down.1 q.down.2) := h.symm.trans (hcl q).symm
  exact ⟨q.down.1, q.down.2, hq, (buildingClass_eq_iff _).1 h7⟩

end ChartData

variable (δ) in
/-- **Visible limits near a building** (perturbations which do not see the ends, 18.1): for every stable building `x` and every neighbourhood `V` of `x` there is a neighbourhood `M` of `x`, whose buildings have the invariants of `x`, such that every visible limit with the invariants of `x` of a sequence in `M` lies in `V`. -/
theorem visibleLimitsNear [CompactSpace Q] : VisibleLimitsNear δ := by
  intro x V hV hxV
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  -- a neighbourhood in `V` with constant invariants
  obtain ⟨V', hV'1, hV', hxV'⟩ := mem_nhds_iff.1 (Filter.inter_mem (hV.mem_nhds hxV) (eventually_profile (δ := δ) (x, none)))
  have hinv : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V' → α.inv = x.inv := fun α h => ((hV'1 h).2 (α, none) rfl).2.1
  obtain ⟨X, hX, ⟨g⟩, -⟩ := x.exists_full_chartData_area δ
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  have hxc : buildingClass δ x = buildingClass δ (ChartData.glued X.center X.center_mem) := (buildingClass_eq_iff _).2 ⟨g.symm.trans Φc⟩
  -- a ball whose points in the chart have classes in `V'`
  obtain ⟨ε, hε, h1⟩ := ChartData.exists_ball_class hX hV' (hxc ▸ hxV')
  obtain ⟨r, hr, h2, h3⟩ := X.retr.exists_ball X.center_mem hε
  obtain ⟨M, hM, hxM, hM'⟩ := ChartData.exists_nhds_ball hX (half_pos hr)
  refine ⟨V' ∩ M, hV'.inter hM, ⟨hxV', hxc ▸ hxM⟩, fun α h => hinv α h.1, fun c y hc hy hyx => ?_⟩
  obtain ⟨X₁, p, hp, ℓ, ⟨g₁⟩, hl, hℓ, hag⟩ := hy
  choose q hqO hq hi using fun i => hM' (c i) (hc i).2
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨z, h7, h8, h9⟩ := exists_weak_limit 𝒰 q X.center fun i => (mem_ball_iff_norm.1 (hq i)).le
  have hzr : z ∈ ball X.center r := mem_ball_iff_norm.2 (h7.trans_lt (half_lt_self hr))
  have hzU : z ∈ X.retr.U := h2 z hzr fun m => ge_of_tendsto (((continuous_apply m).tendsto _).comp h8.r) (Eventually.of_forall fun n => ChartData.r_nonneg (hqO n) m)
  have hO : X.retr z ∈ X.O := (ChartData.retr_eq_tau hqO hzU h8).1
  have h10 : buildingClass δ (ChartData.glued (X.retr z) hO) ∈ V' := h1 _ hO (h3 z hzU hzr)
  obtain ⟨Φ₁, -⟩ := X₁.exists_isoCenter
  have g₂ : Building.Iso y (ChartData.glued X₁.center X₁.center_mem) := g₁.symm.trans Φ₁
  obtain ⟨F⟩ := ChartData.exists_iso_of_visible hp X₁.center_mem (hl.mono_left h𝒰) hqO hzU h8 h9 (hℓ.mono_left h𝒰) ((hag.filter_mono h𝒰).mono fun i ⟨e, he⟩ => by
    obtain ⟨f⟩ := hi i
    exact ⟨e.trans f.φ, (he.trans (f.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset Subset.rfl fun _ h => absurd h (notMem_empty _))⟩) hO
    ((hinv _ h10).trans (hyx.symm.trans (Building.inv_iso g₂ le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm))
  rw [(buildingClass_eq_iff (α := y) none).2 ⟨g₂.trans F⟩]
  exact (hV'1 h10).1

end SFT
