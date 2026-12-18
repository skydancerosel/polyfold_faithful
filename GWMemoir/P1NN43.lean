import GWMemoir.P1NN42

/-!
# Two ghost-bubble charts of one stratum: the local form from sc-smooth lifts of objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (the transitions between charts of the same type), for the
ghost-bubble charts `N_s(c)` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For two charts `Ψ`, `Ψ₀` with trivial groups on one family, the transition `τ` sends `q` to the
only point of `O₀` whose object is isomorphic to `Ψ(q)` (`GWMemoir.p1nstTau_eq_of_iso`).  So
the three conditions of the local form at a point `q₀` (the overlap is a neighbourhood of `q₀`,
`τ` agrees near `q₀` with an sc-smooth map, and the inverse direction) all follow from one
statement in each direction:

  **an sc-smooth lift of objects near `q₀`** (`P1nlIsoLift Ψ Ψ₀ q₀`): an open `U ∋ q₀` and a map
  `F : O → O₀`, sc-smooth on `U`, with `Ψ(q) ≅ Ψ₀(F q)` for every `q ∈ U`.

Then `U` lies in the overlap and `F = τ` on `U` (`p1nl_isoLift_sub`, `p1nl_isoLift_eq`).

## Main results

* **`p1nl_scLocAt_of_isoLift`**: lifts at `q₀` (from `Ψ` to `Ψ₀`) and at `τ(q₀)` (from `Ψ₀` to
  `Ψ`) give the local form `P1nstScLocAt Ψ Ψ₀ q₀`;
* **`p1nl_isoLift_comp`**: lifts compose (for chains of charts);
* **`p1nl_near_of_isoLift`**: `P1NNScLocNear` for a pair of ghost-bubble charts from lifts at
  every point of the overlap outside `V₁` and at its image;
* **`p1nl_isoLift_of_rel`**: for ghost-bubble charts, a map `F` sc-smooth near `q₀` is a lift as
  soon as, at every point, the relation of `GWMemoir.p1nn_iso_zero_iff` (over `a = 0`) or of
  `GWMemoir.p1nn_iso_ne_iff` (over `a ≠ 0`) holds between `q` and `F q`;
* witnesses: `p1nl_isoLift_self` (`F = id`), `p1nl_near_of_isoLift_self`.

So the analytic input of `P1NNScLocNear` near `a = 0` is: near each point `(0, x₁)` of the
overlap, an sc-smooth map `F(a, x) = (a', x')` (on a full neighbourhood, including `a ≠ 0`)
satisfying the relations of the two iso criteria, and the same for the reversed pair.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Lifts of objects -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

variable (Φ Φ₀ : (t4gCat Ob haut).Uniformizer)

/-- **An sc-smooth lift of objects near `q₀`**: an open `U ∋ q₀` and `F : O → O₀`, sc-smooth on
`U`, with `Ψ(q) ≅ Ψ₀(F q)` for every `q ∈ U`. -/
def P1nlIsoLift (q₀ : Φ.O) : Prop :=
  ∃ U : Set Φ.O, IsOpen U ∧ q₀ ∈ U ∧ ∃ F : Φ.O → Φ₀.O, Φ.P.IsScSmoothOn Φ₀.P F U ∧
    ∀ q ∈ U, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj (F q)).1)

variable {Φ Φ₀}

/-- **The domain of a lift lies in the overlap.** -/
theorem p1nl_isoLift_sub {U : Set Φ.O} {F : Φ.O → Φ₀.O}
    (hF : ∀ q ∈ U, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj (F q)).1)) :
    U ⊆ p1nstV Φ Φ₀ := fun q hq => ⟨F q, hF q hq⟩

/-- **A lift is the transition on its domain.** -/
theorem p1nl_isoLift_eq [Nonempty Φ₀.O] [Subsingleton Φ₀.G] {U : Set Φ.O} {F : Φ.O → Φ₀.O}
    (hF : ∀ q ∈ U, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj (F q)).1)) :
    ∀ q ∈ U, F q = p1nstTau Φ Φ₀ q := fun q hq => by
  obtain ⟨f⟩ := hF q hq
  exact p1nstTau_eq_of_iso f

/-- **The overlap is a neighbourhood of a point with a lift.** -/
theorem p1nl_isoLift_mem_nhds {q₀ : Φ.O} (H : P1nlIsoLift Φ Φ₀ q₀) : p1nstV Φ Φ₀ ∈ 𝓝 q₀ := by
  obtain ⟨U, hUo, hq₀, F, -, hF⟩ := H
  exact Filter.mem_of_superset (hUo.mem_nhds hq₀) (p1nl_isoLift_sub hF)

/-- **A point with a lift lies in the overlap.** -/
theorem p1nl_isoLift_mem {q₀ : Φ.O} (H : P1nlIsoLift Φ Φ₀ q₀) : q₀ ∈ p1nstV Φ Φ₀ :=
  mem_of_mem_nhds (p1nl_isoLift_mem_nhds H)

/-- **The local form at `q₀` from lifts in both directions**: a lift from `Ψ` to `Ψ₀` near `q₀`
and one from `Ψ₀` to `Ψ` near `τ(q₀)`. -/
theorem p1nl_scLocAt_of_isoLift [Nonempty Φ₀.O] [Subsingleton Φ.G] [Subsingleton Φ₀.G]
    {q₀ : Φ.O} (H : P1nlIsoLift Φ Φ₀ q₀) (H' : P1nlIsoLift Φ₀ Φ (p1nstTau Φ Φ₀ q₀)) :
    P1nstScLocAt Φ Φ₀ q₀ := by
  have hq₀ : q₀ ∈ p1nstV Φ Φ₀ := p1nl_isoLift_mem H
  have hV : P1nnOpenOff Φ Φ₀ {q₀}ᶜ := fun q hq hq' => by
    have e : q = q₀ := not_not.1 hq'
    subst e
    exact p1nl_isoLift_mem_nhds H
  have hF : P1nnFwdOff Φ Φ₀ {q₀}ᶜ := fun q hq hq' => by
    have e : q = q₀ := not_not.1 hq'
    subst e
    obtain ⟨U, hUo, hqU, F, hFs, hFi⟩ := H
    exact ⟨U, hUo, hqU, F, hFs, fun q' hq' => p1nl_isoLift_eq hFi q' hq'.1⟩
  have hI : P1nnInvOff Φ Φ₀ {q₀}ᶜ := fun q hq hq' => by
    have e : q = q₀ := not_not.1 hq'
    subst e
    obtain ⟨Z, hZo, hτZ, G, hGs, hGi⟩ := H'
    refine ⟨Z, hZo, hτZ, G, hGs, fun z hz => ?_⟩
    obtain ⟨f⟩ := hGi z hz
    exact ⟨⟨z, ⟨f.symm⟩⟩, (p1nstTau_eq_of_iso f.symm).symm⟩
  exact p1g_scLocOff_of_fwd_inv hV hF hI q₀ hq₀ (not_not.2 rfl)

/-- **Lifts compose**: a lift from `Ψ₁` to `Ψ₂` near `q` and one from `Ψ₂` to `Ψ₃` near `τ₁₂(q)`
give a lift from `Ψ₁` to `Ψ₃` near `q`. -/
theorem p1nl_isoLift_comp {Φ₁ Φ₂ Φ₃ : (t4gCat Ob haut).Uniformizer} [Nonempty Φ₂.O]
    [Subsingleton Φ₂.G] {q : Φ₁.O} (H₁ : P1nlIsoLift Φ₁ Φ₂ q)
    (H₂ : P1nlIsoLift Φ₂ Φ₃ (p1nstTau Φ₁ Φ₂ q)) : P1nlIsoLift Φ₁ Φ₃ q := by
  obtain ⟨U₁, hU₁o, hqU₁, F₁, hF₁s, hF₁i⟩ := H₁
  obtain ⟨U₂, hU₂o, hqU₂, F₂, hF₂s, hF₂i⟩ := H₂
  set W : Set Φ₁.O := U₁ ∩ F₁ ⁻¹' U₂ with hW
  have hWo : IsOpen W := hF₁s.continuousOn.isOpen_inter_preimage hU₁o hU₂o
  have hqW : q ∈ W := ⟨hqU₁, by
    change F₁ q ∈ U₂
    rw [p1nl_isoLift_eq hF₁i q hqU₁]
    exact hqU₂⟩
  refine ⟨W, hWo, hqW, F₂ ∘ F₁, ?_, fun q' hq' => ?_⟩
  · exact MPolyfold.IsScSmoothOn.comp hF₂s (hF₁s.mono hWo inter_subset_left) fun q' hq' => hq'.2
  · obtain ⟨f₁⟩ := hF₁i q' hq'.1
    obtain ⟨f₂⟩ := hF₂i (F₁ q') hq'.2
    exact ⟨f₁.trans f₂⟩

/-- **Witness**: the identity is a lift from a chart to itself near every point. -/
theorem p1nl_isoLift_self (q : Φ.O) : P1nlIsoLift Φ Φ q :=
  ⟨univ, isOpen_univ, mem_univ q, id, MPolyfold.isScSmoothMap_id,
    fun _ _ => ⟨StableMap.Iso.refl _⟩⟩

end Gen

/-! ## 2. Two ghost-bubble charts -/

section Pair

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)

/-- **`P1NNScLocNear` from lifts**: if at every point `q` of the overlap outside `V₁` there are a
lift from `N_s(c)` to `N_s(c')` near `q` and a lift from `N_s(c')` to `N_s(c)` near `τ(q)`, then
`P1NNScLocNear` holds. -/
theorem p1nl_near_of_isoLift {V₁ : Set (Φ₁).O}
    (H : ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ →
      P1nlIsoLift Φ₁ Φ₂ q ∧ P1nlIsoLift Φ₂ Φ₁ (p1nstTau Φ₁ Φ₂ q)) :
    P1NNScLocNear s h hS h' hS' h1 hN hN' (haut := haut) V₁ := fun q hq hq₁ =>
  p1nl_scLocAt_of_isoLift (H q hq hq₁).1 (H q hq hq₁).2

/-- **A lift from the relations of the iso criteria**: a map `F : O → O'`, sc-smooth on an open
`U ∋ q₀`, such that at every `q ∈ U` either `a(q) = a(F q) = 0` and `u_{F q} = u_q ∘ D_{q'}` for
some `q' ≠ e₀, e₂` (`GWMemoir.p1nn_iso_zero_iff`), or `a(q), a(F q) ≠ 0` and there is
`p ≠ e₀, e₂` with `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a'))` and `u_{F q} ∘ μ_p = u_q`
(`GWMemoir.p1nn_iso_ne_iff`), is a lift near `q₀`. -/
theorem p1nl_isoLift_of_rel {q₀ : (Φ₁).O} {U : Set (Φ₁).O} (hUo : IsOpen U) (hq₀ : q₀ ∈ U)
    {F : (Φ₁).O → (Φ₂).O} (hFs : (Φ₁).P.IsScSmoothOn (Φ₂).P F U)
    (hF0 : ∀ q ∈ U, q.down.1.1 = 0 → (F q).down.1.1 = 0 ∧
      ∃ (q' : S2) (hq0 : q' ≠ pt 0) (hq2 : q' ≠ pt 2), ∀ y,
        p1nnU0 c' (F q).down.1.2 y = p1nnU0 c q.down.1.2 ((p1nnDom s q' hq0 hq2).φ y))
    (hF1 : ∀ q ∈ U, q.down.1.1 ≠ 0 → (F q).down.1.1 ≠ 0 ∧
      ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2),
        p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.down.1.1))) =
          nodeU_chart.symm (nodeSa_kappa (nodeSa_c (F q).down.1.1)) ∧
        ∀ y, p1nnUSa c' β (F q).down.1.1 (F q).down.1.2 (p1nnMu p hp0 hp2 y) =
          p1nnUSa c β q.down.1.1 q.down.1.2 y) :
    P1nlIsoLift Φ₁ Φ₂ q₀ := by
  refine ⟨U, hUo, hq₀, F, hFs, fun q hq => ?_⟩
  by_cases ha : q.down.1.1 = 0
  · obtain ⟨ha', hr⟩ := hF0 q hq ha
    exact (p1nn_iso_zero_iff s h h' q.down (F q).down ha ha').2 hr
  · obtain ⟨ha', hr⟩ := hF1 q hq ha
    exact (p1nn_iso_ne_iff s h h' q.down (F q).down ha ha').2 hr

end Pair

/-! ## 3. Witness -/

section Witness

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)

/-- **Witness for the hypothesis of `p1nl_near_of_isoLift`**: for a chart with itself every
point has the identity lift in both directions, so `p1nl_near_of_isoLift` applies, for every
`V₁`. -/
theorem p1nl_near_of_isoLift_self (V₁ : Set (p1nstN s h hS h1 hN (haut := haut)).O) :
    P1NNScLocNear s h hS h hS h1 hN hN (haut := haut) V₁ :=
  p1nl_near_of_isoLift s h hS h hS h1 hN hN fun q _ _ =>
    ⟨p1nl_isoLift_self q, p1nl_isoLift_self _⟩

/-- **Witness for the hypotheses of `p1nl_isoLift_of_rel`**: for a chart with itself, `F = id` on
`univ` satisfies both relations (`q' = e₁`, `p = e₁`, `μ_{e₁} = id`). -/
theorem p1nl_isoLift_of_rel_self (q₀ : (p1nstN s h hS h1 hN (haut := haut)).O) :
    P1nlIsoLift (p1nstN s h hS h1 hN (haut := haut)) (p1nstN s h hS h1 hN (haut := haut)) q₀ :=
  p1nl_isoLift_of_rel s h hS h hS h1 hN hN isOpen_univ (mem_univ q₀)
    (F := id) MPolyfold.isScSmoothMap_id
    (fun q _ ha => ⟨ha, pt 1, p1nn_pt01.symm, p1nn_pt12, fun y => by
      rw [p1nnDom_one]; rfl⟩)
    (fun q _ ha => ⟨ha, pt 1, p1nn_pt01.symm, p1nn_pt12, by rw [p1nnMu_one]; rfl,
      fun y => by rw [p1nnMu_one]; rfl⟩)

end Witness

end GWMemoir
