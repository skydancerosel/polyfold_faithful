import GWMemoir.General.TopologyComposition
import GWMemoir.General.TopologyTargetCoordinates
import GWMemoir.General.TopologyFunctionSpace
import GWMemoir.General.TopologyStrata
import GWMemoir.General.TopologySliceLabels
import GWMemoir.General.TopologyTransport
import GWMemoir.General.EveryStableMap

/-!
# The stable maps near a member of a good uniformizing family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4, Lemma 3.32 and Lemma 3.34.

Let `(S, j, M, D, exp_u(η₀))` be the member at the parameter `(0, 0, η₀)` of a good uniformizing family.  The stable
maps `(S, j(v), M, D, u')` with the same nodal surface `(S, M, D)`, with `v` near `0`, with `u'` near `exp_u(η₀)` and
with `u'(z)` in the submanifolds of the good data for `z ∈ Σ`, are members of the family.

* `GoodData.stratumIso`, `fam_u_stratumIso`: the members at `(0, v, η)`.
* `GoodData.mem_tangent_of_slice`: `exp_u(η)(z) ∈ M_{u(z)}` implies `η(z) ∈ H_{u(z)}`.
* **`GoodData.eventually_exists_sec`**: the maps near `exp_u(η₀)` are of the form `exp_u(η)`, `η ∈ E_u` near `η₀`.
* `GoodData.exists_iso_fam`: the stable maps `(S, j(v), M, D, exp_u(η))` are isomorphic to members of the family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-! ## 1. The members with `a = 0` -/

/-- The projection `S → S_0`, as an isomorphism of `(S, j(v), M, D)` onto the domain of the member at `(0, v, η)`. -/
def stratumIso (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ) (h : q.1.1 = 0) :
    (withJ α.dom (str q)).Iso (fam hT q).dom :=
  let i := D.family.isoStratum .exponential (base q) h
  ⟨i.1.φ, i.1.holo, fun _ => rfl, i.1.nodes⟩

/-- **The member at `(0, v, η)` is `(S, j(v), M, D, exp_u(η))`.** -/
theorem fam_u_stratumIso (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ) (h : q.1.1 = 0)
    (p : α.dom.S) : (fam hT q).u ((stratumIso hT q h).φ p) = expMap D.L α.u (D.secOf q.1) p := by
  have h1 : ∀ x, (gl q).toPlumbing.at' x = 0 := fun x =>
    ((gl q).toPlumbing_at_eq_zero).2 (congrFun h (nodeOf x))
  exact SmallDiskStructure.gluedMap_expMap_core (p := p) hβ (small_secOf q) fun x h => absurd (h1 x) h

/-- A stable map which is isomorphic to `(S, j(v), M, D, exp_u(η))` is isomorphic to the member at `(0, v, η)`. -/
theorem exists_iso_fam {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)
    {θ : D.family.𝔡.E} {w : D.Eu 0} (hq : ((0, (θ, w)) : D.ParSp 0) ∈ V.dom) (γ : StableMap om m 3 (δ 0))
    (g : γ.dom.Iso (withJ α.dom (D.family.𝔡.j θ)))
    (hg : ∀ p, expMap D.L α.u (D.sec w) (g.φ p) = γ.u p) :
    ∃ x : V.Space, Nonempty (StableMap.Iso γ (fam hT (UniformizingDomain.par x))) := by
  let q : D.params o hβ := ⟨_, hq.1⟩
  exact ⟨ULift.up ⟨_, hq⟩, ⟨⟨g.trans (stratumIso hT q rfl), fun p =>
    (fam_u_stratumIso hT q rfl (g.φ p)).trans (hg p)⟩⟩⟩

/-- **The parameters `(0, v, η)` near a point `(0, 0, η₀)` of `O` lie in `O`.** -/
theorem eventually_mem_dom {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)
    {w₀ : D.Eu 0} (hw₀ : D.incE w₀ ∈ D.U) (hV : ((0, (0, w₀)) : D.ParSp 0) ∈ V.W) :
    ∀ᶠ p : D.family.𝔡.E × D.Eu 0 in 𝓝 (0, w₀), ((0, p) : D.ParSp 0) ∈ V.dom := by
  have hc : Continuous fun p : D.family.𝔡.E × D.Eu 0 => ((0, p) : D.ParSp 0) := continuous_const.prodMk continuous_id
  have h1 : ((0, (0, w₀)) : D.ParSp 0) ∈ D.parOpen := ⟨D.family.zero_mem, hw₀⟩
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((D.isOpen_parOpen.inter V.isOpen).mem_nhds ⟨h1, hV⟩)] with p hp
  refine ⟨(D.mem_params_iff o hβ).2 ⟨hp.1.1, ?_, hp.1.2, ?_⟩, hp.2⟩
  · change ‖(0 : α.dom.nodes → ℂ)‖ < _
    rw [norm_zero]; exact HolAtlas.neckRadius_pos _
  · have hs : HolAtlas.SmallFor D.σ (0 : α.dom.nodes → ℂ) :=
      HolAtlas.smallFor_of_lt (by rw [norm_zero]; exact HolAtlas.neckRadius_pos _)
    exact (HolAtlas.projSec_eq_self_iff_antiGlue (hD := D.deep) (hs := hs) (hβ := hβ) α.continuous
      (D.isContSection_sec p.2)).2 fun x hx => absurd rfl hx

/-! ## 2. The sections near `η₀` -/

/-- **`η(z) ∈ H_{u(z)}` if `exp_u(η)(z) ∈ M_{u(z)}`**, `z ∈ Σ`. -/
theorem mem_tangent_of_slice (D : GoodData α) {η : Section E α.dom} {z : α.dom.S} (hz : z ∈ D.stabSet)
    (h : expMap D.L α.u η z ∈ D.T.slice (α.u z)) : (η z : E) ∈ D.T.tangent (α.u z) (α.u z) := by
  have hw := TargetCharts.value_mem (α := α) hz
  have h0 := D.T.center _ hw
  have h1 : expMap D.L α.u η z = chartAdd (D.T.chart (α.u z)) (vecAt α.u η z) :=
    D.ex_eq _ hw _ (D.T.mem_source _ hw) (by
      change ‖D.T.chart (α.u z) (α.u z)‖ < 4
      rw [h0, norm_zero]; norm_num)
  have ht : ∀ e : E, e ∈ (D.T.chart (α.u z)).target := fun e => by
    rw [D.T.target_univ _ hw]; trivial
  rw [h1] at h
  have h2 := h.2
  change D.T.chart (α.u z) ((D.T.chart (α.u z)).symm _) ∈ D.T.subspace (α.u z) at h2
  rw [(D.T.chart (α.u z)).right_inv (ht _)] at h2
  change D.T.chart (α.u z) (α.u z) + _ ∈ _ at h2
  rw [h0, zero_add] at h2
  exact h2

/-- **The maps near `exp_u(η₀)` are of the form `exp_u(η)`** with `η ∈ E_u` near `η₀`, if they are of class `(3, δ₀)`
and map the points `z ∈ Σ` into the submanifolds `M_{u(z)}`.  Here a map is given by its coordinates `f_v`. -/
theorem eventually_exists_sec [CompactSpace Q] [T2Space Q] (D : GoodData α) (T : TargetCoordinates E Q)
    (ρ : ExpRadius D.L D.g) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : V →ₗ[ℝ] (α.dom.S → T.I → E × ℝ)}
    (hf : Continuous fun p : V × α.dom.S => f p.1 p.2) (hfc : ∀ v y, PtClass (X := α.dom) 3 (δ 0) (f v) y)
    {w₀ : D.Eu 0} {u₀ : α.dom.S → Q} (hu₀c : MapClass (E := E) 3 (δ 0) u₀)
    (hw₀ : expMap D.L α.u (D.sec w₀) = u₀) (hw₀U : D.incE w₀ ∈ D.U)
    (hρ : ∀ z, (α.u z, u₀ z) ∈ ρ.pair.target) {v₀ : V} (hv₀ : ∀ y, T.coord (u₀ y) = f v₀ y)
    {N : Set (D.Eu 0)} (hN : N ∈ 𝓝 w₀) :
    ∀ᶠ v in 𝓝 v₀, ∀ u : α.dom.S → Q, (∀ y, T.coord (u y) = f v y) → MapClass (E := E) 3 (δ 0) u →
      (∀ x y, s(x, y) ∈ α.dom.nodes → u x = u y) → (∀ z ∈ D.stabSet, u z ∈ D.T.slice (α.u z)) →
        ∃ w ∈ N, expMap D.L α.u (D.sec w) = u := by
  classical
  have hαcl : MapClass (E := E) 3 (δ 0) α.u := D.centre.regular.cls 0
  let R : Set V := {v | ∃ u : α.dom.S → Q, ∀ y, T.coord (u y) = f v y}
  let U : V → α.dom.S → Q := fun v => if h : v ∈ R then h.choose else u₀
  have hU : ∀ v u, (∀ y, T.coord (u y) = f v y) → U v = u := fun v u hu => by
    have h : v ∈ R := ⟨u, hu⟩
    simp only [U, dif_pos h]
    exact funext fun y => T.injective_coord ((h.choose_spec y).trans (hu y).symm)
  let G : V → Section E α.dom := fun v => logSec ρ α.u (U v)
  have hG := T.hasSmoothReadings_logSec ρ α.continuous hf hu₀c.continuous hv₀ hρ (G := G)
    fun v u hu => congrArg (logSec ρ α.u) (hU v u hu)
  -- the section `η₀`
  have hG₀ : G v₀ = D.sec w₀ := by
    have h1 : G v₀ = logSec ρ α.u u₀ := congrArg (logSec ρ α.u) (hU v₀ u₀ hv₀)
    rw [h1]
    funext z
    have h2 : D.L.ex (vecAt α.u (logSec ρ α.u u₀) z) = D.L.ex (vecAt α.u (D.sec w₀) z) :=
      (congrFun (expMap_logSec hρ) z).trans (congrFun hw₀ z).symm
    let l₀ : Section E α.dom := logSec ρ α.u u₀
    let a₁ : {v : TangentSpace 𝓘(ℝ, E) (α.u z) // (⟨α.u z, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ D.L.O} :=
      Subtype.mk (l₀ z) (inDomain_logSec hρ z)
    let a₂ : {v : TangentSpace 𝓘(ℝ, E) (α.u z) // (⟨α.u z, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ D.L.O} :=
      Subtype.mk (D.sec w₀ z) (D.inDomain _ hw₀U z)
    have h3 : a₁ = a₂ := (D.L.embedding (α.u z)).injective h2
    exact congrArg Subtype.val h3
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have hlim := HolAtlas.tendsto_of_smoothReadings (h0 := D.centre.pos.le) (hmono := D.centre.mono) (R := R)
    D.centre.sep hαcl (fun y => hf.comp (continuous_id.prodMk continuous_const)) hfc hG ⟨u₀, hv₀⟩
    (t₀ := w₀.1) (by rw [hG₀]; exact D.isRep_sec w₀) hε
  -- the values of the maps are near those of `u₀`
  have hΩ : IsOpen {p : α.dom.S × Q | (α.u p.1, p.2) ∈ ρ.pair.target} :=
    ρ.pair.open_target.preimage ((α.continuous.comp continuous_fst).prodMk continuous_snd)
  have hnear := T.eventually_mem hf hv₀ hΩ isCompact_univ fun y _ => hρ y
  filter_upwards [eventually_nhdsWithin_iff.1 hlim, hnear] with v h1 h2 u hu hcl hm hs
  have hρu : ∀ z, (α.u z, u z) ∈ ρ.pair.target := fun z => h2 z (mem_univ z) (u z) (hu z)
  have he : expMap D.L α.u (logSec ρ α.u u) = u := expMap_logSec hρu
  obtain ⟨t, ht⟩ := D.centre.exists_sec_eq (isMatching_logSec α.matching hm)
    (secClass_logSec le_rfl hαcl hcl hρu)
  obtain ⟨w, rfl⟩ := D.exists_sec_eq (v := t) fun z hz => by
    rw [ht]
    exact D.mem_tangent_of_slice hz (by rw [he]; exact hs z hz)
  refine ⟨w, hεN ?_, (congrArg (expMap D.L α.u) ht).trans he⟩
  have h3 := h1 ⟨u, hu⟩ w.1 (by
    have h4 : G v = D.sec w := (congrArg (logSec ρ α.u) (hU v u hu)).trans ht.symm
    rw [h4]; exact D.isRep_sec w)
  rw [Metric.mem_ball, dist_eq_norm]
  exact h3

end GoodData

end GWMemoir.General
