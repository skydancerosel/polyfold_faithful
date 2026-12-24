import GWMemoir.General.GoodFamily
import GWMemoir.General.GluedMapLimits
import GWMemoir.General.StructureCharts
import GWMemoir.General.LimitIsomorphism
import GWMemoir.General.SymplecticPoints
import GWMemoir.General.FiniteAutStableMap

/-!
# Limits of isomorphisms between the members of good uniformizing families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Propositions 3.3, 3.5 and
Lemma 3.4.

Let `D`, `D'` be good data centred at the stable maps `α`, `α'`, with the families `q ↦ α_q` and
`q ↦ α'_q`.

* `GoodData.tendsto_expMap_secOf`: `exp_u(η_n)(p_n) → exp_u(η)(p)` if `q_n = (a_n, v_n, η_n) → q` and
  `p_n → p`; `GoodData.chartsConverge_str`: `j(v_n) → j(v)`; `GoodData.tendsto_gl`.
* `stableWith_stableMap`: the map of a stable map is not constant on a component which is not stable.
* **`GoodData.exists_limit_iso_fam`**: isomorphisms `Φ_n : α_{q_n} → α'_{q'_n}` with `q_n → q` and
  `q'_n → q'` have, along an ultrafilter, a limit `Φ₀ : α_q → α'_{q'}`: if points `t_n` converge to
  `ζ`, then `Φ_n(t_n)` converge to `Φ₀(ζ)`.
* **`GoodData.exists_limit_aut`**: for `q_n → 0` and `q'_n → 0` in the parameter set of `D` the limit
  is an element `g` of the automorphism group `G` of `α`: `Φ_n[p_n] → [g(p)]` for `p_n → p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q}

/-- **The stability condition by components**: the map of a stable map is not constant on a component
which is not stable. -/
theorem stableWith_stableMap {k : ℕ} {δ₀ : ℝ} (γ : StableMap om m k δ₀) : StableWith γ.dom γ.u := by
  intro p hp
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz, -, hs⟩ := exists_symplectic_point (γ.stable p hp) finite_empty
  have : LocallyConnectedSpace γ.dom.S := ChartedSpace.locallyConnectedSpace E2 γ.dom.S
  have h1 : γ.u =ᶠ[𝓝 z] fun _ => γ.u p := by
    filter_upwards [isOpen_connectedComponent.mem_nhds hz] with y hy using hcon y hy
  have h2 : (dAt γ.u z : E2 →L[ℝ] E) = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) γ.u z = 0
    rw [h1.mfderiv_eq, mfderiv_const]
    rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : E2)
  exact hv (hs.1 (by rw [h2]; rfl))

namespace GoodData

variable {ι : Type} {𝒰 : Ultrafilter ι} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-! ## 1. Convergence of the data -/

/-- The reading of a section in a chart is continuous in the section and in the point. -/
lemma tendsto_vecAt_sec {w : D.Eu 0} {ww : ι → D.Eu 0} (hw : Tendsto ww 𝒰 (𝓝 w)) {p : α.dom.S}
    {pp : ι → α.dom.S} (hp : Tendsto pp 𝒰 (𝓝 p)) :
    Tendsto (fun n => vecAt α.u (D.sec (ww n)) (pp n)) 𝒰 (𝓝 (vecAt α.u (D.sec w) p)) := by
  have hu := α.continuous
  -- it suffices to have a chart in which the readings converge uniformly
  have key : ∀ (ψ : OpenPartialHomeomorph Q E), ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
      ∀ K : Set α.dom.S, IsClosed K → (∀ y ∈ K, α.u y ∈ ψ.source) → (∀ᶠ n in 𝒰, pp n ∈ K) →
      (∃ C, ∀ v : D.Eu 0, ∀ y ∈ K, ‖HolAtlas.rd ψ (α.u y) (D.sec v y)‖ ≤ C * ‖v‖) →
      Tendsto (fun n => vecAt α.u (D.sec (ww n)) (pp n)) 𝒰 (𝓝 (vecAt α.u (D.sec w) p)) := by
    rintro ψ hψ K hK hKψ hpK ⟨C, hC⟩
    have hps : α.u p ∈ ψ.source := hKψ _ (hK.mem_of_tendsto hp hpK)
    have h1 : Tendsto (fun n => HolAtlas.rd ψ (α.u (pp n)) (D.sec w (pp n))) 𝒰
        (𝓝 (HolAtlas.rd ψ (α.u p) (D.sec w p))) :=
      ((D.isContSection_sec w).continuousAt_rd hu hψ hps).tendsto.comp hp
    have h2 : Tendsto (fun n => HolAtlas.rd ψ (α.u (pp n)) (D.sec (ww n - w) (pp n))) 𝒰 (𝓝 0) := by
      refine squeeze_zero_norm' (hpK.mono fun n hn => hC (ww n - w) _ hn) ?_
      have h3 : Tendsto (fun n => ww n - w) 𝒰 (𝓝 0) := by simpa using hw.sub_const w
      simpa using (tendsto_norm_zero.comp h3).const_mul C
    have h4 : Tendsto (fun n => HolAtlas.rd ψ (α.u (pp n)) (D.sec (ww n) (pp n))) 𝒰
        (𝓝 (HolAtlas.rd ψ (α.u p) (D.sec w p))) := by
      have h5 := h2.add h1
      rw [zero_add] at h5
      refine h5.congr fun n => ?_
      rw [← map_add]
      congr 1
      have e : D.sec (ww n - w) = D.sec (ww n) - D.sec w := by
        rw [sec, sec, sec, map_sub, map_sub]
      rw [e]
      exact sub_add_cancel _ _
    have h6 := (tangentChart ψ hψ).continuousAt_symm (x := (ψ (α.u p), HolAtlas.rd ψ (α.u p) (D.sec w p)))
      ⟨ψ.map_source hps, mem_univ _⟩
    have h7 : Tendsto (fun n => ψ (α.u (pp n))) 𝒰 (𝓝 (ψ (α.u p))) :=
      ((ψ.continuousAt hps).comp (f := α.u) hu.continuousAt).tendsto.comp hp
    have h8 := h6.tendsto.comp (h7.prodMk_nhds h4)
    have e0 : (tangentChart ψ hψ).symm (ψ (α.u p), HolAtlas.rd ψ (α.u p) (D.sec w p)) =
        vecAt α.u (D.sec w) p := (tangentChart ψ hψ).left_inv (x := vecAt α.u (D.sec w) p) hps
    rw [e0] at h8
    refine h8.congr' (hpK.mono fun n hn => ?_)
    exact (tangentChart ψ hψ).left_inv (x := vecAt α.u (D.sec (ww n)) (pp n)) (hKψ _ hn)
  obtain ⟨C, hC, hb⟩ := HolAtlas.exists_read_bound (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) hu
  have hfin := D.A.fin
  have hfin' := (finite_nodalPts α.dom).to_subtype
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => D.A.mem_core (pp n)) with h | h
  · obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h
    exact key _ (D.A.discQ_mem i) _ (HolAtlas.isCompact_discCore i).isClosed
      (fun y hy => D.A.disc_image i y (D.A.discCore_sub i hy)) hi
      ⟨C, fun v => (hb (D.isContSection_sec v) (D.isRep_sec v)).1 i⟩
  · obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.1 h
    exact key _ (D.A.neckQ_mem x) _ (HolAtlas.isCompact_neckCore x).isClosed
      (fun y hy => D.A.neck_image x y (D.A.neckCore_sub x hy)) hx
      ⟨C, fun v => (hb (D.isContSection_sec v) (D.isRep_sec v)).2 x⟩

section Param

variable {q : D.params o hβ} {qq : ι → D.params o hβ} (hq : Tendsto qq 𝒰 (𝓝 q))

include hq

/-- **`exp_u(η_n)(p_n) → exp_u(η)(p)`.** -/
theorem tendsto_expMap_secOf {p : α.dom.S} {pp : ι → α.dom.S} (hp : Tendsto pp 𝒰 (𝓝 p)) :
    Tendsto (fun n => expMap D.L α.u (D.secOf (qq n).1) (pp n)) 𝒰
      (𝓝 (expMap D.L α.u (D.secOf q.1) p)) := by
  have h1 : Tendsto (fun n => (qq n).1.2.2) 𝒰 (𝓝 q.1.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).tendsto q).comp hq
  have h2 : ContinuousAt D.L.ex (vecAt α.u (D.secOf q.1) p) :=
    (D.L.smooth.continuousOn).continuousAt (D.L.isOpen.mem_nhds (inDomain_secOf q p))
  exact h2.tendsto.comp (tendsto_vecAt_sec h1 hp)

/-- The gluing parameters converge. -/
theorem tendsto_gl : Tendsto (fun n => (gl (qq n)).toPlumbing) 𝒰 (𝓝 (gl q).toPlumbing) := by
  have h : Continuous fun q : D.params o hβ => gl q :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  exact ((GluingPar.continuous_toPlumbing.comp h).tendsto q).comp hq

/-- **`j(v_n) → j(v)`**, in holomorphic charts. -/
theorem chartsConverge_str : ChartsConverge 𝒰 α.dom (str q) fun n => str (qq n) := by
  refine chartsConverge_of_tendsto ?_
  have h1 : Tendsto (fun n => (qq n).1.2.1) 𝒰 (𝓝 q.1.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).tendsto q).comp hq
  exact (D.family.𝔡.smooth _ (D.family.v_mem (base q))).continuousAt.tendsto.comp h1

end Param

/-! ## 2. Limits of isomorphisms -/

section Limit

variable [T2Space Q] (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- The members `α_{q_n}` degenerate to `α_q`, with their maps. -/
theorem exists_degeneration {q : D.params o hβ} {qq : ι → D.params o hβ} (hq : Tendsto qq 𝒰 (𝓝 q)) :
    ∃ Φ : Degeneration 𝒰 (halfDiscs (c := (gl q).toPlumbing) (agreesOn_str q))
        (fun n => (fam hT (qq n)).dom),
      (∀ t ζ, Φ.Lim t ζ ↔ GluedLim D.𝒟 𝒰 (gl q).toPlumbing (fun n => (gl (qq n)).toPlumbing) t ζ) ∧
      MapsTend Φ (fun n => (fam hT (qq n)).u) (fam hT q).u := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_gluedDegeneration (agreesOn_str q) (fun n => agreesOn_str (qq n))
    (tendsto_gl hq) (chartsConverge_str hq)
  refine ⟨Φ, h1, ?_⟩
  exact mapsTend_gluedMap (tendsto_gl hq) (fun _ _ hp => tendsto_expMap_secOf hq hp) hβ
    (fun n => SmallDiskStructure.glueCharts_expMap (small_secOf (qq n)))
    (SmallDiskStructure.glueCharts_expMap (small_secOf q)) (longNecks_toPlumbing _)
    (continuous_expMap α.continuous (D.isContSection_sec _) (inDomain_secOf q))
    (fun x => (glueAdmissible q).map_matching _ _ (by rw [Sym2.eq_swap]; exact pair_mem x)) Φ h1 h2 h3

variable {δ' : ℕ → ℝ} {α' : StableMap om m 3 (δ' 0)} {D' : GoodData α'} {o' : NodeOrder α'.dom}
  {β' : ℝ → ℝ} {hβ' : IsCutoff β'} (hT' : SmallDiskStructure.TorusConstituents α'.dom)

/-- **Lemma 3.4 for good uniformizing families**: isomorphisms `Φ_n : α_{q_n} → α'_{q'_n}` with
`q_n → q`, `q'_n → q'` have a limit `Φ₀ : α_q → α'_{q'}` along the ultrafilter. -/
theorem exists_limit_iso_fam {q : D.params o hβ} {qq : ι → D.params o hβ} (hq : Tendsto qq 𝒰 (𝓝 q))
    {q' : D'.params o' hβ'} {qq' : ι → D'.params o' hβ'} (hq' : Tendsto qq' 𝒰 (𝓝 q'))
    (F : ∀ n, (fam hT (qq n)).dom.Iso (fam hT' (qq' n)).dom)
    (hF : ∀ n t, (fam hT' (qq' n)).u ((F n).φ t) = (fam hT (qq n)).u t) :
    ∃ F₀ : (fam hT q).dom.Iso (fam hT' q').dom,
      (∀ ζ, (fam hT' q').u (F₀.φ ζ) = (fam hT q).u ζ) ∧
      ∀ t ζ, GluedLim D.𝒟 𝒰 (gl q).toPlumbing (fun n => (gl (qq n)).toPlumbing) t ζ →
        GluedLim D'.𝒟 𝒰 (gl q').toPlumbing (fun n => (gl (qq' n)).toPlumbing)
          (fun n => (F n).φ (t n)) (F₀.φ ζ) := by
  obtain ⟨Φ, h1, h2⟩ := exists_degeneration hT hq
  obtain ⟨Φ', h1', h2'⟩ := exists_degeneration hT' hq'
  let I : IsoData Φ Φ' (fun n => (fam hT (qq n)).u) (fam hT q).u (fun n => (fam hT' (qq' n)).u)
      (fam hT' q').u :=
    { φ := F
      comm := Eventually.of_forall hF
      maps := h2
      maps' := h2'
      stable := stableWith_stableMap (fam hT q)
      stable' := stableWith_stableMap (fam hT' q') }
  obtain ⟨F₀, e1, e2, -⟩ := I.exists_limit_iso
  exact ⟨F₀, e1, fun t ζ h => (h1' _ _).1 (e2 t ζ ((h1 t ζ).2 h))⟩

/-- **At the centre the limit is an automorphism of `α`**: isomorphisms `Φ_n : α_{q_n} → α_{q'_n}` with
`q_n → 0`, `q'_n → 0` converge along the ultrafilter to an element `g ∈ G`: for `p_n → p`, a point which
is not nodal, `Φ_n[p_n]` is the class of points which converge to `g(p)`. -/
theorem exists_limit_aut {qq qq' : ι → D.params o hβ} (hq : Tendsto qq 𝒰 (𝓝 (zeroPar D o hβ)))
    (hq' : Tendsto qq' 𝒰 (𝓝 (zeroPar D o hβ)))
    (F : ∀ n, StableMap.Iso (fam hT (qq n)) (fam hT (qq' n))) :
    ∃ g : StableMap.Iso α α, ∀ p ∉ nodalPts α.dom, ∀ pp : ι → α.dom.S, Tendsto pp 𝒰 (𝓝 p) →
      ∃ pp' : ι → α.dom.S, Tendsto pp' 𝒰 (𝓝 (g.φ.φ p)) ∧
        ∀ᶠ n in 𝒰, (F n).φ.φ (pr hT (qq n) (pp n)) = pr hT (qq' n) (pp' n) := by
  obtain ⟨F₀, h1, h2⟩ := exists_limit_iso_fam hT hT hq hq' (fun n => (F n).φ) fun n => (F n).comm
  have h0 : ∀ x, (gl (zeroPar D o hβ)).toPlumbing.at' x = 0 := fun x =>
    ((gl (zeroPar D o hβ)).toPlumbing_at_eq_zero).2 rfl
  have hd : ∀ p, p ∈ D.𝒟.dom (gl (zeroPar D o hβ)).toPlumbing := fun p x hx => absurd (h0 x) hx
  let g : StableMap.Iso α α := ((isoZero hT).trans ⟨F₀, h1⟩).trans (isoZero hT).symm
  refine ⟨g, fun p hp pp hpp => ?_⟩
  have h3 := h2 (fun n => pr hT (qq n) (pp n)) (pr hT (zeroPar D o hβ) p)
    ⟨p, hd p, hp, rfl, pp, hpp, Eventually.of_forall fun _ => rfl⟩
  have h4 : F₀.φ (pr hT (zeroPar D o hβ) p) = D.𝒟.proj (gl (zeroPar D o hβ)).toPlumbing (g.φ.φ p) :=
    ((isoZero hT).φ.φ.apply_symm_apply _).symm
  rw [h4] at h3
  exact GluedLim.exists_lift (tendsto_gl hq') (hd _) h3

end Limit

end GoodData

end GWMemoir.General
