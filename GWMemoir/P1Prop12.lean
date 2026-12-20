import GWMemoir.P1GlGl13
import GWMemoir.P1GlGl8
import GWMemoir.P1Prop1
import GWMemoir.P1Off2Glob

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the field `nodal` of `P1G2Proper` at glued targets

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points), for the family `P1GData2` (`GWMemoir.P1Glob2T3`).

The field `nodal` of `P1G2Proper` asks, for two meeting nodal charts `Ψ_i`, `Ψ_{i'}` and a point
`o ∈ O_i \ V_i`, for an open `U ∋ o` with `T4gClosedOff Ψ_i Ψ_{i'} V_{i'} U`: a point
`q ∈ O_{i'} \ V_{i'}` whose object is isomorphic to no object of `Ψ_i` has a neighbourhood whose
objects are isomorphic to no object `Ψ_i(p)`, `p ∈ U`.  It is a closure statement for the
isomorphism relation, not a consequence of the local transitions.

A point is *glued* (`P1p12Gl`) if its gluing parameters are nonzero (its domain is a sphere).
The condition is split by the kind of the source point `o` and of the target `q`:

* `o` and `q` glued: **proved** here, from the local charts into the models at smooth centres
  (`P1g10CChartsOne`).  For `p_n ∈ U`, `Ψ_i(p_n) ≅ Ψ_{i'}(q_n)`, `q_n → q`, the objects are
  represented at points `z_n` of the model at the centre `C` of `o` with `‖z_n − z_o‖ < ρ` and at
  points `z'_n → z'` of the model at the centre `C'` of `q`.  With the margin
  `⟪u_C(y), u_{C'}(y) + ι η'_n(y)⟫ ≥ (1 + K_C R)⁻¹` (uniform in `n`), the change of centre
  `p1g10F C' C` carries `z'_n` to `z_n`; by continuity `z_n` converges, the limit represents
  `Ψ_{i'}(q)` and lies in the chart image of `o`, so `Ψ_{i'}(q)` is isomorphic to an object of
  `Ψ_i`.
* `o` glued, `q` nodal (`P1p12NodalGlZ`): proved in `GWMemoir.P1Prop14` (bubbling);
* `o` nodal (`P1p12NodalNod`): the part at the nodal points, an input.

## Main results

* `p1p12_closedOff_of_seq`, `p1p12_closedOff_inter`, `p1p12_closedOff_anti`: the closure
  condition through sequences, intersections and smaller sets `S`;
* `p1p12_margin`, **`p1p12_rep_lim`**: limits of points of the model at `C'` representing stable
  maps that are represented in a ball of the model at `C`;
* **`p1p12_closedOff_of_charts`**: if `Ψ` has a local chart at `o` into the model at a smooth
  centre and every `q ∉ S` of `Ψ'` has one, then `T4gClosedOff Ψ Ψ' S U` on a neighbourhood `U`
  of `o`;
* `P1p12Gl`, `p1p12_crep_of_gl`, **`p1p12_nodal_glGl`**: the field `nodal` at glued points for
  glued targets, from `P1g10CChartsOne`;
* `P1p12NodalNod`, `P1p12NodalGlZ`, **`p1p12_nodal_of`**: the field `nodal` from its parts at
  nodal points and at glued points with nodal targets.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The closure condition through sequences -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ Φ' : (t4gCat Ob haut).Uniformizer}

/-- **The closure condition off `S` through sequences**: it holds if no sequence `q_n → q`,
`q ∉ S` isomorphic to no object of `Ψ`, has `Ψ'(q_n) ≅ Ψ(p_n)` with `p_n ∈ U`. -/
theorem p1p12_closedOff_of_seq [FirstCountableTopology Φ'.O] {S : Set Φ'.O} {U : Set Φ.O}
    (h : ∀ q : Φ'.O, q ∉ S → (∀ p : Φ.O, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q).1)) →
      ∀ (p : ℕ → Φ.O) (q' : ℕ → Φ'.O), (∀ n, p n ∈ U) →
      (∀ n, Nonempty (StableMap.Iso (Φ.obj (p n)).1 (Φ'.obj (q' n)).1)) →
      Tendsto q' atTop (𝓝 q) → False) :
    T4gClosedOff Φ Φ' S U := by
  intro q hqS hE
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨qs, hqs, hP⟩ := Filter.exists_seq_forall_of_frequently hne
  have hex : ∀ n, ∃ p ∈ U, Nonempty (StableMap.Iso (Φ.obj p).1 (Φ'.obj (qs n)).1) := fun n => by
    have h' := hP n
    push Not at h'
    obtain ⟨p, hp, h''⟩ := h'
    exact ⟨p, hp, h''⟩
  choose ps hps hiso using hex
  exact h q hqS hE ps qs hps hiso hqs

/-- **The closure condition for an intersection of sets `S`**, on the intersection of the
neighbourhoods. -/
theorem p1p12_closedOff_inter {S₁ S₂ : Set Φ'.O} {U₁ U₂ : Set Φ.O}
    (h₁ : T4gClosedOff Φ Φ' S₁ U₁) (h₂ : T4gClosedOff Φ Φ' S₂ U₂) :
    T4gClosedOff Φ Φ' (S₁ ∩ S₂) (U₁ ∩ U₂) := fun q hq hE => by
  by_cases hq₁ : q ∈ S₁
  · have hq₂ : q ∉ S₂ := fun h => hq ⟨hq₁, h⟩
    exact (h₂ q hq₂ hE).mono fun _ h p hp => h p hp.2
  · exact (h₁ q hq₁ hE).mono fun _ h p hp => h p hp.1

/-- **The closure condition off a larger set `S'`.** -/
theorem p1p12_closedOff_anti {S S' : Set Φ'.O} {U : Set Φ.O} (h : T4gClosedOff Φ Φ' S U)
    (hS : S ⊆ S') : T4gClosedOff Φ Φ' S' U := fun q hq hE => h q (fun h' => hq (hS h')) hE

end Gen

/-! ## 2. Limits in the models at two smooth centres -/

section Model

variable {C C' : P1ggCentre} {d : ℝ}

/-- **The two readings of a stable map represented at two centres agree** on `S²`. -/
lemma p1p12_hex {R R' : ℝ} {α : StableMap omS2 3 3 d} {z : p1ggcO C.W R}
    {z' : p1ggcO C'.W R'} (hz : p1ggcRep C R α z) (hz' : p1ggcRep C' R' α z')
    {η η' : Section E2 sphere3} (hc : IsContSection C.u η) (hr : IsRep η (C.blk z))
    (hc' : IsContSection C'.u η') (hr' : IsRep η' (C'.blk z')) (y : sphere3.S) :
    ncM_localAddition.ex ⟨C.u y, η y⟩ = ncM_localAddition.ex ⟨C'.u y, η' y⟩ := by
  obtain ⟨-, φ, hφ⟩ := hz
  obtain ⟨-, φ', hφ'⟩ := hz'
  have hid := p1sm_sphere3_iso_apply (φ.symm.trans φ') y
  have h1 := hφ η hc hr (φ.symm.φ y)
  have h2 := hφ' η' hc' hr' (φ.symm.φ y)
  rw [NodalSurface.Iso.apply_symm_apply] at h1
  change φ'.φ (φ.symm.φ y) = y at hid
  rw [hid] at h2
  exact h1.trans h2.symm

/-- **The uniform margin**: if `α` is represented at `z` in the model of radius `R` at `C` and at
`z'` at `C'`, then `⟪u_C(y), u_{C'}(y) + ι η'(y)⟫ ≥ (1 + K_C R)⁻¹` for the continuous
representative `η'` of `z'`. -/
theorem p1p12_margin {R R' : ℝ} {α : StableMap omS2 3 3 d} {z : p1ggcO C.W R}
    {z' : p1ggcO C'.W R'} (hz : p1ggcRep C R α z) (hz' : p1ggcRep C' R' α z')
    {η' : Section E2 sphere3} (hc' : IsContSection C'.u η') (hr' : IsRep η' (C'.blk z'))
    (y : sphere3.S) :
    (1 + p1g10KC C * R)⁻¹ ≤
      inner ℝ ((C.u y : S2) : E3) (((C'.u y : S2) : E3) + incD (C'.u y) (η' y)) := by
  obtain ⟨η, hc, hr⟩ := hz.1
  have hex := p1p12_hex hz hz' hc hr hc' hr' y
  set q := C.u y
  set v := η y
  set q' := C'.u y
  set v' := η' y
  set w : E3 := (q : E3) + incD q v with hw
  set w' : E3 := (q' : E3) + incD q' v' with hw'
  have hw0 : w ≠ 0 := ncM_lift_ne_zero q v
  have hw1 : 1 ≤ ‖w‖ := p1prop_one_le_norm q v
  have hw1' : 1 ≤ ‖w'‖ := p1prop_one_le_norm q' v'
  have e1 : ((ncM_localAddition.ex ⟨q', v'⟩ : S2) : E3) = ‖w'‖⁻¹ • w' := p1g9_ex_coe q' v'
  have e2 : ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3) = ‖w‖⁻¹ • w := p1g9_ex_coe q v
  have hn' : ‖w'‖ ≠ 0 := by positivity
  have ew' : w' = ‖w'‖ • (‖w‖⁻¹ • w) := by
    rw [← e2, hex, e1, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have hqw : inner ℝ (q : E3) w = 1 := ncM_inner_lift q v
  have hin : inner ℝ (q : E3) w' = ‖w'‖ * ‖w‖⁻¹ := by
    have h := congrArg (inner ℝ (q : E3)) ew'
    rw [inner_smul_right, inner_smul_right, hqw, mul_one] at h
    exact h
  rw [hin]
  -- `‖w‖ ≤ 1 + K R`
  have hK := p1g10K_nonneg C.hu C.A C.hA
  have hb := p1g10_incD_le C.hu C.hA hc hr y
  have hzR : ‖C.blk z‖ < R := p1ggc_lt z
  have hwle : ‖w‖ ≤ 1 + p1g10KC C * R := by
    calc ‖w‖ ≤ ‖(q : E3)‖ + ‖incD q v‖ := norm_add_le _ _
      _ = 1 + ‖incD q v‖ := by rw [norm_eq_of_mem_sphere q]
      _ ≤ 1 + p1g10KC C * R := by
        have : p1g10KC C * ‖C.blk z‖ ≤ p1g10KC C * R := mul_le_mul_of_nonneg_left hzR.le hK
        change ‖incD (C.u y) (η y)‖ ≤ _ at hb
        linarith
  have hwpos : 0 < ‖w‖ := by linarith
  calc (1 + p1g10KC C * R)⁻¹ ≤ ‖w‖⁻¹ := inv_anti₀ hwpos hwle
    _ ≤ ‖w'‖ * ‖w‖⁻¹ := le_mul_of_one_le_left (inv_nonneg.2 hwpos.le) hw1'

/-- **Limits through two centres**: if `α_n` is represented at `z_n` in the model of radius `R`
at `C` and at `z'_n → z'` in the model at `C'`, and `α'` is represented at `z'`, then `z_n`
converges in `W_C`, and `α'` is represented at every point of the model at `C` over the limit. -/
theorem p1p12_rep_lim {R R' : ℝ} {α : ℕ → StableMap omS2 3 3 d} {α' : StableMap omS2 3 3 d}
    {z : ℕ → p1ggcO C.W R} {z' : ℕ → p1ggcO C'.W R'} {z₀' : p1ggcO C'.W R'}
    (hz : ∀ᶠ n in atTop, p1ggcRep C R (α n) (z n))
    (hz' : ∀ᶠ n in atTop, p1ggcRep C' R' (α n) (z' n))
    (hlim : Tendsto z' atTop (𝓝 z₀')) (h₀ : p1ggcRep C' R' α' z₀') :
    ∃ x : C.W 0, Tendsto (fun n => (z n).down.1) atTop (𝓝 x) ∧
      ∀ b : p1ggcO C.W R, b.down.1 = x → p1ggcRep C R α' b := by
  have hK := p1g10K_nonneg C.hu C.A C.hA
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (p1ggc_lt (z 0)).le
  set m := (1 + p1g10KC C * R)⁻¹ with hm
  have hmpos : 0 < m := inv_pos.2 (by nlinarith)
  have hm2 : 0 < m / 2 := half_pos hmpos
  set F := p1g10F C' C hm2 with hF
  obtain ⟨η₀, hc₀, hr₀⟩ := h₀.1
  -- the limit in `W_{C'}`
  have hlim' : Tendsto (fun n => (z' n).down.1) atTop (𝓝 z₀'.down.1) :=
    (p1g10_continuous_down.tendsto _).comp hlim
  have hK' := p1g10K_nonneg C'.hu C'.A C'.hA
  have hclose : ∀ᶠ n in atTop, p1g10KC C' * ‖z₀'.down.1 - (z' n).down.1‖ ≤ m / 2 := by
    have h1 : Tendsto (fun n => p1g10KC C' * ‖z₀'.down.1 - (z' n).down.1‖) atTop
        (𝓝 (p1g10KC C' * ‖z₀'.down.1 - z₀'.down.1‖)) :=
      ((tendsto_const_nhds.sub hlim').norm).const_mul _
    rw [sub_self, norm_zero, mul_zero] at h1
    exact (h1.eventually (ge_mem_nhds hm2))
  -- the margin at the limit
  have hin₀ : ∀ y, m / 2 ≤
      inner ℝ ((C.u y : S2) : E3) (((C'.u y : S2) : E3) + incD (C'.u y) (η₀ y)) := by
    obtain ⟨n, ⟨hzn, hzn'⟩, hcn⟩ := ((hz.and hz').and hclose).exists
    obtain ⟨ηn, hcn', hrn⟩ := hzn'.1
    have h2m : ∀ y, 2 * (m / 2) ≤
        inner ℝ ((C.u y : S2) : E3) (((C'.u y : S2) : E3) + incD (C'.u y) (ηn y)) := fun y => by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact p1p12_margin hzn hzn' hcn' hrn y
    exact p1g10_margin_ball C' C (x₀ := (z' n).down.1) (x := z₀'.down.1) hcn' hrn h2m hc₀ hr₀
      hcn
  -- the change of centre carries `z'_n` to `z_n`
  have heq : ∀ᶠ n in atTop, F (z' n).down.1 = (z n).down.1 := by
    filter_upwards [hz, hz'] with n hzn hzn'
    obtain ⟨η, hc, hr⟩ := hzn.1
    obtain ⟨η', hc', hr'⟩ := hzn'.1
    have hin : ∀ y, m / 2 ≤
        inner ℝ ((C.u y : S2) : E3) (((C'.u y : S2) : E3) + incD (C'.u y) (η' y)) := fun y =>
      (half_le_self hmpos.le).trans (p1p12_margin hzn hzn' hc' hr' y)
    obtain ⟨-, hrF⟩ := p1g10F_isRep C' C hm2 hc' hr' hin
    have hsec : p1g9Sec C'.u C.u η' = η := funext fun y => by
      change ncM_exInv (C.u y) (ncM_localAddition.ex ⟨C'.u y, η' y⟩) = η y
      rw [← p1p12_hex hzn hzn' hc hr hc' hr' y]
      exact ncM_exInv_ex _ _
    rw [hsec] at hrF
    exact Subtype.ext (secRep_unique hrF hr)
  refine ⟨F z₀'.down.1, (((p1g10_continuous_F hm2).tendsto _).comp hlim').congr' heq,
    fun b hb => ?_⟩
  -- the representation at the limit
  obtain ⟨hcF, hrF⟩ := p1g10F_isRep C' C hm2 hc₀ hr₀ hin₀
  have hb' : C.blk b = (F z₀'.down.1).1 := by
    change b.down.1.1 = _
    rw [hb]
  have hrF' : IsRep (A := C.A) (p1g9Sec C'.u C.u η₀) (C.blk b) := by rw [hb']; exact hrF
  obtain ⟨-, ψ, hψ⟩ := h₀
  refine ⟨⟨_, hcF, hrF'⟩, ψ, fun η hcη hrη x => ?_⟩
  have e : η = p1g9Sec C'.u C.u η₀ := p1g10_rep_eq C.hu C.hA hcη hrη hcF hrF'
  subst e
  have hh1 : ncM_localAddition.ex ⟨C'.u (ψ.φ x), η₀ (ψ.φ x)⟩ ∈ ncM_hemi (C.u (ψ.φ x)) :=
    p1g9_hemi_of_inner (lt_of_lt_of_le hm2 (hin₀ _))
  change ncM_localAddition.ex ⟨C.u (ψ.φ x), p1g9Chg (C'.u (ψ.φ x)) (C.u (ψ.φ x)) (η₀ (ψ.φ x))⟩ =
    α'.u x
  rw [p1g9_ex_chg hh1]
  exact hψ η₀ hc₀ hr₀ x

end Model

/-! ## 3. The closure condition from local charts into the models at smooth centres -/

section Chart

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ Φ' : (t4gCat Ob haut).Uniformizer}

/-- **The closure condition from local charts into the models at smooth centres**: if `Ψ` has a
local chart at `o` into the model at a smooth centre `C`, and every point `q ∉ S` of `Ψ'` has a
local chart into the model at some smooth centre, then `T4gClosedOff Ψ Ψ' S U` on an open
neighbourhood `U` of `o`.  `U` is the preimage of a ball around the chart point of `o` whose
closure lies in the chart image; along a sequence the representing points converge
(`p1p12_rep_lim`) to a point of the chart image. -/
theorem p1p12_closedOff_of_charts [FirstCountableTopology Φ'.O] {C : P1ggCentre} {o : Φ.O}
    (Ho : P1gcChartAt C Φ o) {S : Set Φ'.O}
    (HS : ∀ q, q ∉ S → ∃ C' : P1ggCentre, P1gcChartAt C' Φ' q) :
    ∃ U : Set Φ.O, IsOpen U ∧ o ∈ U ∧ T4gClosedOff Φ Φ' S U := by
  obtain ⟨R, hR, W, τ₀, g₀, hoW, hd, hr⟩ := Ho
  have hWo : IsOpen W := hd.isOpen_source
  have hτc : ContinuousOn τ₀ W := hd.isScSmoothOn.continuousOn
  have hOM : IsOpenMap fun b : p1ggcO C.W R => b.down.1 :=
    (isOpen_ball.isOpenMap_subtype_val).comp Homeomorph.ulift.isOpenMap
  set xo : C.W 0 := (τ₀ o).down.1 with hxo
  have hO₁ : IsOpen ((fun b : p1ggcO C.W R => b.down.1) '' (τ₀ '' W)) := hOM _ hd.isOpen_target
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO₁ xo ⟨τ₀ o, ⟨o, hoW, rfl⟩, rfl⟩
  set ρ := ε / 2 with hρ
  have hρε : ρ < ε := half_lt_self hε
  refine ⟨W ∩ τ₀ ⁻¹' {b | ‖b.down.1 - xo‖ < ρ}, hτc.isOpen_inter_preimage hWo
    (isOpen_lt (continuous_norm.comp (p1g10_continuous_down.sub continuous_const))
      continuous_const), ⟨hoW, by
        change ‖(τ₀ o).down.1 - xo‖ < ρ
        rw [hxo, sub_self, norm_zero]; exact half_pos hε⟩, ?_⟩
  refine p1p12_closedOff_of_seq fun q hqS hE p q' hpU hiso hq => ?_
  obtain ⟨C', R', hR', W', τ₀', g₀', hqW', hd', hr'⟩ := HS q hqS
  have hτq : Tendsto (fun n => τ₀' (q' n)) atTop (𝓝 (τ₀' q)) :=
    (hd'.isScSmoothOn.continuousOn.continuousAt (hd'.isOpen_source.mem_nhds hqW')).tendsto.comp
      hq
  have hz : ∀ᶠ n in atTop, p1ggcRep C R (Φ'.obj (q' n)).1 (τ₀ (p n)) :=
    Eventually.of_forall fun n => p1ggc_rep_of_iso (hiso n).some.symm (hr _ (hpU n).1)
  have hz' : ∀ᶠ n in atTop, p1ggcRep C' R' (Φ'.obj (q' n)).1 (τ₀' (q' n)) := by
    filter_upwards [hq.eventually (hd'.isOpen_source.mem_nhds hqW')] with n hn
    exact hr' _ hn
  obtain ⟨x, hx, hrep⟩ := p1p12_rep_lim hz hz' hτq (hr' q hqW')
  have hxle : ‖x - xo‖ ≤ ρ :=
    le_of_tendsto ((hx.sub tendsto_const_nhds).norm)
      (Eventually.of_forall fun n => (hpU n).2.le)
  have hxO : x ∈ (fun b : p1ggcO C.W R => b.down.1) '' (τ₀ '' W) :=
    hball (mem_ball_iff_norm.2 (hxle.trans_lt hρε))
  obtain ⟨b, ⟨p₀, hp₀, rfl⟩, hb⟩ := hxO
  obtain ⟨f⟩ := p1ggc_rep_iso R _ _ _ (hr p₀ hp₀) (hrep _ hb)
  exact (hE p₀).false f

end Chart

/-! ## 4. The family: glued points and the reduction of the field `nodal` -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The glued points of a chart**: the gluing parameter is nonzero (`N_{s,j}`, `T_j`), both
gluing parameters are nonzero (`C_{s,j}`); every point of `Ψ_sm`. -/
def P1p12Gl : (i : P1GIdx nN nT nC) → (p1g2Psi D i).O → Prop
  | .sm, _ => True
  | .N s j, q => p1g2NA D s j q ≠ 0
  | .T j, q => p1g2A D j q ≠ 0
  | .C s j, q => P1g10CGl D s j q

/-- **A glued point off `V_i` is represented at a smooth centre** (`p1g8_cRepOn_N`,
`p1g8_cRepOn_T`, `p1g8_cRepOn_C`). -/
theorem p1p12_crep_of_gl : ∀ (i : P1GIdx nN nT nC) (q : (p1g2Psi D i).O), P1p12Gl D i q →
    q ∉ p1g2V D i → P1g2CRep D i q
  | .sm, q, _, hV => absurd (p1g2_mem_V_sm D q) hV
  | .N s j, q, hg, hV => p1g8_cRepOn_N D s j q hg hV
  | .T j, q, hg, hV => p1g8_cRepOn_T D j q hg hV
  | .C s j, q, hg, hV => p1g8_cRepOn_C D s j q hg hV

/-- **A glued point off `V_i` has a local chart into the model at a smooth centre**, from
`P1g10CChartsOne`. -/
theorem p1p12_chartAt_of_gl {i : P1GIdx nN nT nC} (H : P1g10CChartsOne D i)
    {q : (p1g2Psi D i).O} (hg : P1p12Gl D i q) (hV : q ∉ p1g2V D i) :
    ∃ C : P1ggCentre, P1gcChartAt C (p1g2Psi D i) q :=
  H q hV (p1p12_crep_of_gl D i q hg hV)

/-- **The field `nodal` at a glued point for glued targets**: for any two charts `Ψ_i`, `Ψ_{i'}`
with local charts at their glued points off the overlaps with `Ψ_sm` (`P1g10CChartsOne`), every
glued point `o ∉ V_i` has an open neighbourhood `U` with
`T4gClosedOff Ψ_i Ψ_{i'} (V_{i'} ∪ {q not glued}) U`. -/
theorem p1p12_nodal_glGl {i i' : P1GIdx nN nT nC} (H : P1g10CChartsOne D i)
    (H' : P1g10CChartsOne D i') {o : (p1g2Psi D i).O} (hV : o ∉ p1g2V D i) (hg : P1p12Gl D i o) :
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i' ∪ {q | ¬ P1p12Gl D i' q}) U := by
  have : SecondCountableTopology (p1g2Psi D i').O := p1g2_hSC D i'
  obtain ⟨C, hC⟩ := p1p12_chartAt_of_gl D H hg hV
  refine p1p12_closedOff_of_charts hC fun q hq => ?_
  have hqV : q ∉ p1g2V D i' := fun h => hq (Or.inl h)
  have hqg : P1p12Gl D i' q := by
    by_contra h
    exact hq (Or.inr h)
  exact p1p12_chartAt_of_gl D H' hqg hqV

/-- **The field `nodal` at the points over the nodal strata** (`o ∉ V_i` not glued), for all
targets. -/
def P1p12NodalNod : Prop :=
  ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ¬ P1p12Gl D i o →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U

/-- **The field `nodal` at the glued points for the targets over the nodal strata**: every glued
point `o ∉ V_i` has an open neighbourhood `U` with
`T4gClosedOff Ψ_i Ψ_{i'} (V_{i'} ∪ {q glued}) U`. -/
def P1p12NodalGlZ : Prop :=
  ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → P1p12Gl D i o →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i' ∪ {q | P1p12Gl D i' q}) U

/-- **The field `nodal` of `P1G2Proper` from its part at the nodal points and its part at the
glued points for nodal targets**; the part at glued points for glued targets is
`p1p12_nodal_glGl` (local charts into the models at smooth centres). -/
theorem p1p12_nodal_of (H : ∀ i, P1g10CChartsOne D i) (hN : P1p12NodalNod D)
    (hG : P1p12NodalGlZ D) :
    ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
      ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
        T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U := by
  intro i i' hm o hV
  by_cases hg : P1p12Gl D i o
  · obtain ⟨U₁, hU₁, ho₁, h₁⟩ := p1p12_nodal_glGl D (H i) (H i') hV hg
    obtain ⟨U₂, hU₂, ho₂, h₂⟩ := hG i i' hm o hV hg
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨ho₁, ho₂⟩, ?_⟩
    refine fun q hq hE => p1p12_closedOff_inter h₁ h₂ q (fun h => hq ?_) hE
    rcases h.1 with h1 | h1
    · exact h1
    · rcases h.2 with h2 | h2
      · exact h2
      · exact absurd h2 h1
  · exact hN i i' hm o hV hg

/-- **The two parts follow from the field `nodal`** (so they ask no more than `P1G2Proper`). -/
theorem p1p12_parts_of_nodal
    (h : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
      ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
        T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U) :
    P1p12NodalNod D ∧ P1p12NodalGlZ D := by
  refine ⟨fun i i' hm o hV _ => h i i' hm o hV, fun i i' hm o hV _ => ?_⟩
  obtain ⟨U, hU, hoU, hc⟩ := h i i' hm o hV
  exact ⟨U, hU, hoU, p1p12_closedOff_anti hc subset_union_left⟩

end Fam

end GWMemoir
