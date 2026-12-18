import GWMemoir.P1NN2

/-!
# Two ghost-bubble charts of one stratum: the overlap and the local transition property

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for Theorem 1.12 with genus `0`, three marked
points and `Q = ℙ¹ = S²`: the pair `(N_s(c), N_s(c'))` of ghost-bubble charts of one stratum at
two centres, on a family `t4gCat Ob haut` containing the objects of both (`t4gLiftU`).

## The overlap

With `p1nstV`, `p1nstTau` of `GWMemoir.P1NSmTo2` for the pair (`τ(q)` the point of `N_s(c')`
whose object is isomorphic to that of `q`):

* **`p1nn_tau_zero_iff`**: `τ` keeps the stratum: `a(τ q) = 0` iff `a(q) = 0`;
* **`p1nn_tau_zero_spec`** (Lemmas 3.14–3.15 over `a = 0`): for `q = (0, η)` in the overlap,
  `τ(q) = (0, η')` with a point `q₀ ≠ e₀, e₂` of the main sphere such that
  `u_{τ q} = u_q ∘ D_{q₀}` (`D_{q₀} = μ_{q₀} ⊔ id`), `M_c(exp(η)(q₀)) = c'₁` and
  `η'(y) = ex_{u₀(y)}⁻¹(M_{c'}⁻¹ u_q(D_{q₀} y))`;
* **`p1nn_tau_ne_spec`**: for `q = (a, η)`, `a ≠ 0`, in the overlap, `a(τ q) ≠ 0` and there is
  `p ≠ e₀, e₂` with `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a(τ q)))`, `u_{τ q} ∘ μ_p = u_q` and
  `u_q(μ_p⁻¹(-e₂)) = c'₁`.

## The local transition property

* `P1NNScLoc`: `P1nstScLoc` for the pair, the local form of Lemma 3.17 for two charts of one
  stratum; **`p1nn_localTrans`**, **`p1nn_localTrans_inv`**: the local transition property
  `T4gLocalTrans` of `(N_s(c), N_s(c'))` and of `(N_s(c'), N_s(c))` under it.
* **`p1nn_localTrans_of_sm`**: the local transition property of the pair from the chart maps
  `N_s(c) → Ψ_sm`, `N_s(c') → Ψ_sm` of `GWMemoir.P1NSmTo2` (`P1NSmScLoc` at `c` and at `c'`,
  which cover the overlap with the smooth chart, `a ≠ 0`, by `T4gChartTo.localTransOn_comp`) and
  the local form only at the points of the overlap outside the smooth chart (`P1NNScLocNear`,
  which contains all points over `a = 0`, `p1nn_near_of_zero`).

## Witnesses

* `p1nn_haut_pair`: the family of the two charts satisfies `haut` (`p1np_aut`);
* `p1nn_scLoc_self`, `p1nn_scLocNear_self`: the chart with itself (`c' = c`, same radius)
  satisfies `P1NNScLoc` and `P1NNScLocNear` (`τ = id`).

The sc-smoothness of `τ` near the points over `a = 0` is the remaining analytic input: target
composition by `g = M_{c'}⁻¹ M_c` (`GWMemoir.isScSmooth_mcPhi`), the domain map `D_{q₀}` with
`q₀` from the moved stabilization point (`GWMemoir.p1nn_sharp_isScSmooth`), and the change of
gluing parameter `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a'))` (`GWMemoir.P1ParMap`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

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

/-! ## 1. The overlap -/

/-- **`τ` keeps the stratum**: on the overlap, `a(τ q) = 0` iff `a(q) = 0`. -/
theorem p1nn_tau_zero_iff {q : (Φ₁).O} (hq : q ∈ p1nstV Φ₁ Φ₂) :
    q.down.1.1 = 0 ↔ (p1nstTau Φ₁ Φ₂ q).down.1.1 = 0 := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact p1nn_iso_zero_iff_zero s h h' q.down (p1nstTau Φ₁ Φ₂ q).down f

/-- **The transition over `a = 0`** (Lemmas 3.14–3.15): for `q = (0, η)` in the overlap,
`τ(q) = (0, η')` and there is `q₀ ≠ e₀, e₂` with `u_{τ q} = u_q ∘ D_{q₀}`,
`M_c(exp(η)(q₀)) = c'₁` and `η'(y) = ex_{u₀(y)}⁻¹(M_{c'}⁻¹ u_q(D_{q₀} y))`. -/
theorem p1nn_tau_zero_spec {q : (Φ₁).O} (hq : q ∈ p1nstV Φ₁ Φ₂) (ha : q.down.1.1 = 0) :
    (p1nstTau Φ₁ Φ₂ q).down.1.1 = 0 ∧
      ∃ (q₀ : S2) (hq0 : q₀ ≠ pt 0) (hq2 : q₀ ≠ pt 2),
        (∀ y, p1nnU0 c' (p1nstTau Φ₁ Φ₂ q).down.1.2 y =
          p1nnU0 c q.down.1.2 ((p1nnDom s q₀ hq0 hq2).φ y)) ∧
        p1nnU0 c q.down.1.2 (Sum.inl q₀) = p1Pt c' 1 ∧
        ∀ y, p1NEta hA δ h0 hmono hD (p1nstTau Φ₁ Φ₂ q).down.1.2 y =
          p1NLocInv (p1NFold y)
            (p1MobInv c' (p1nnU0 c q.down.1.2 ((p1nnDom s q₀ hq0 hq2).φ y))) := by
  have ha' := (p1nn_tau_zero_iff s h hS h' hS' h1 hN hN' hq).1 ha
  refine ⟨ha', ?_⟩
  obtain ⟨q₀, hq0, hq2, hrel⟩ :=
    (p1nn_iso_zero_iff s h h' q.down (p1nstTau Φ₁ Φ₂ q).down ha ha').1 (p1nstTau_iso hq)
  exact ⟨q₀, hq0, hq2, hrel, p1nn_iso_zero_sig s _ _ hrel, p1nn_iso_zero_eta s _ _ hrel⟩

/-- **The transition over `a ≠ 0`**: for `q = (a, η)`, `a ≠ 0`, in the overlap, `a(τ q) ≠ 0`
and there is `p ≠ e₀, e₂` with `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a(τ q))`, `u_{τ q} ∘ μ_p = u_q` and
`u_q(μ_p⁻¹(-e₂)) = c'₁`. -/
theorem p1nn_tau_ne_spec {q : (Φ₁).O} (hq : q ∈ p1nstV Φ₁ Φ₂) (ha : q.down.1.1 ≠ 0) :
    (p1nstTau Φ₁ Φ₂ q).down.1.1 ≠ 0 ∧
      ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2),
        p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.down.1.1))) =
          nodeU_chart.symm (nodeSa_kappa (nodeSa_c (p1nstTau Φ₁ Φ₂ q).down.1.1)) ∧
        (∀ y, p1nnUSa c' β (p1nstTau Φ₁ Φ₂ q).down.1.1 (p1nstTau Φ₁ Φ₂ q).down.1.2
          (p1nnMu p hp0 hp2 y) = p1nnUSa c β q.down.1.1 q.down.1.2 y) ∧
        p1nnUSa c β q.down.1.1 q.down.1.2 (p1MobInv (p1nnConf p hp0 hp2) (-pt 2)) = p1Pt c' 1 := by
  have ha' : (p1nstTau Φ₁ Φ₂ q).down.1.1 ≠ 0 := fun e =>
    ha ((p1nn_tau_zero_iff s h hS h' hS' h1 hN hN' hq).2 e)
  refine ⟨ha', ?_⟩
  obtain ⟨p, hp0, hp2, hk, hrel⟩ :=
    (p1nn_iso_ne_iff s h h' q.down (p1nstTau Φ₁ Φ₂ q).down ha ha').1 (p1nstTau_iso hq)
  exact ⟨p, hp0, hp2, hk, hrel, p1nn_iso_ne_sig _ _ ha' hrel⟩

/-! ## 2. The local transition property -/

/-- **The local form of Lemma 3.17 for two charts of one stratum**: near every point of the
overlap, `τ` is an sc-diffeomorphism of a neighbourhood onto its image. -/
def P1NNScLoc : Prop := P1nstScLoc Φ₁ Φ₂

/-- **The local transition property of `(N_s(c), N_s(c'))`** (Theorem 3.13 for the pair). -/
theorem p1nn_localTrans (H : P1NNScLoc s h hS h' hS' h1 hN hN' (haut := haut)) :
    T4gLocalTrans Ob haut Φ₁ Φ₂ :=
  p1nst_localTrans_of_loc H

/-- **The local transition property of `(N_s(c'), N_s(c))`.** -/
theorem p1nn_localTrans_inv (H : P1NNScLoc s h hS h' hS' h1 hN hN' (haut := haut)) :
    T4gLocalTrans Ob haut Φ₂ Φ₁ :=
  p1nst_localTrans_inv_of_loc H

/-- **The local form at the points of the overlap outside a set `V₁`** (for `V₁` the overlap
with the smooth chart: the points near the stratum `a = 0`). -/
def P1NNScLocNear (V₁ : Set (Φ₁).O) : Prop :=
  ∀ q ∈ p1nstV Φ₁ Φ₂, q ∉ V₁ → ∃ (W : Set (Φ₁).O) (g : (Φ₂).O → (Φ₁).O), q ∈ W ∧
    W ⊆ p1nstV Φ₁ Φ₂ ∧ (Φ₁).P.IsScDiffeoOn (Φ₂).P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W)

/-- `P1NNScLoc` gives `P1NNScLocNear` for every `V₁`. -/
theorem p1nn_near_of_scLoc (H : P1NNScLoc s h hS h' hS' h1 hN hN' (haut := haut))
    (V₁ : Set (Φ₁).O) : P1NNScLocNear s h hS h' hS' h1 hN hN' (haut := haut) V₁ :=
  fun q hq _ => H q hq

/-- **The local transition property of the pair from chart maps into a third chart** with a
trivial group (in the application, the smooth chart and the chart maps of
`GWMemoir.p1nst_chartTo`) and the local form at the points of the overlap outside the domain
`V₁` of the first chart map. -/
theorem p1nn_localTrans_of_chartTo {Φ₀ : (t4gCat Ob haut).Uniformizer} [Subsingleton Φ₀.G]
    {V₁ : Set (Φ₁).O} {τ₁ : (Φ₁).O → Φ₀.O} {g₁ : Φ₀.O → (Φ₁).O}
    {V₂ : Set (Φ₂).O} {τ₂ : (Φ₂).O → Φ₀.O} {g₂ : Φ₀.O → (Φ₂).O}
    (H₁ : T4gChartTo Φ₁ Φ₀ V₁ τ₁ g₁) (H₂ : T4gChartTo Φ₂ Φ₀ V₂ τ₂ g₂)
    (H : P1NNScLocNear s h hS h' hS' h1 hN hN' (haut := haut) V₁) :
    T4gLocalTrans Ob haut Φ₁ Φ₂ := by
  refine t4g_localTrans_of_on (S := V₁) (H₁.localTransOn_comp H₂) fun t ht => ?_
  obtain ⟨f⟩ := t4g_iso_of_trans t
  have hV : t.src ∈ p1nstV Φ₁ Φ₂ := ⟨t.tgt, ⟨f⟩⟩
  obtain ⟨W, g, hW, hWV, hd⟩ := H t.src hV ht
  refine ⟨W, p1nstTau Φ₁ Φ₂, g, hd.isOpen_source, hW, (p1nstTau_eq_of_iso f).symm,
    fun q hq => p1nstTau_iso (hWV hq), hd⟩

/-- **The points of the overlap over `a = 0` lie outside the overlap with the smooth chart**:
`P1NNScLocNear` for `V₁ = p1nstV N_s(c) Ψ_sm` asks the local form at all of them. -/
theorem p1nn_near_of_zero {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
    {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hrR₀ : r₀ ≤ p1SmRad hAs δs h0s hmonos)
    (h₀ : p1SmOb hAs δs h0s hmonos hrR₀ (δ 0) ⊆ ⋃ i, Ob i) {q : (Φ₁).O} (ha : q.down.1.1 = 0) :
    q ∉ p1nstV Φ₁ (p1ssLift (δ := δs) hr₀ hrR₀ h₀ (haut := haut)) :=
  fun hq => p1nst_V_ne_zero s h hS h1 hN hr₀ hrR₀ h₀ hq ha

/-- **The local transition property of `(N_s(c), N_s(c'))` from the chart maps into the smooth
chart and the local form near the stratum `a = 0`**: `P1NSmScLoc` at `c` and at `c'`
(`GWMemoir.P1NSmTo2`) carry the overlap with the smooth chart (`a ≠ 0`), and
`P1NNScLocNear` the rest of the overlap, which contains every point over `a = 0`. -/
theorem p1nn_localTrans_of_sm {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
    {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hrR₀ : r₀ ≤ p1SmRad hAs δs h0s hmonos)
    (h₀ : p1SmOb hAs δs h0s hmonos hrR₀ (δ 0) ⊆ ⋃ i, Ob i)
    (Hc : P1NSmScLoc s h hS h1 hN hr₀ hrR₀ h₀ (haut := haut))
    (Hc' : P1NSmScLoc s h' hS' h1 hN' hr₀ hrR₀ h₀ (haut := haut))
    (H : P1NNScLocNear s h hS h' hS' h1 hN hN' (haut := haut)
      (p1nstV Φ₁ (p1ssLift (δ := δs) hr₀ hrR₀ h₀ (haut := haut)))) :
    T4gLocalTrans Ob haut Φ₁ Φ₂ := by
  obtain ⟨g₁, H₁⟩ := p1nst_chartTo s h hS h1 hN hr₀ hrR₀ h₀ Hc
  obtain ⟨g₂, H₂⟩ := p1nst_chartTo s h' hS' h1 hN' hr₀ hrR₀ h₀ Hc'
  exact p1nn_localTrans_of_chartTo s h hS h' hS' h1 hN hN' H₁ H₂ H

end Pair

/-! ## 3. Witnesses -/

section Witness

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')

/-- **The family of the two charts** `N_s(c)` (`true`) and `N_s(c')` (`false`). -/
def p1nnOb (b : Bool) : Set (StableMap omS2 3 3 (δ 0)) :=
  cond b (p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h) (p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h')

include hS hS' in
/-- **The hypothesis `haut` holds for the family of the two charts.** -/
theorem p1nn_haut_pair :
    ∀ α ∈ ⋃ b, p1nnOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' b,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα g
  obtain ⟨b, hb⟩ := mem_iUnion.1 hα
  cases b
  · exact p1nst_haut s h' hS' α hb g
  · exact p1nst_haut s h hS α hb g

lemma p1nnOb_sub (b : Bool) :
    p1nnOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' b ⊆
      ⋃ b, p1nnOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h' b :=
  subset_iUnion (p1nnOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h') b

/-- **Witness for `P1NNScLoc`**: the chart `N_s(c)` with itself (`c' = c`, same radius) on the
family `p1nnOb`, `τ = id`. -/
theorem p1nn_scLoc_self (h1 : ∀ j, A.s0 j = 1) :
    P1NNScLoc s h hS h hS h1 (p1nnOb_sub (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h true)
      (p1nnOb_sub (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h true)
      (haut := p1nn_haut_pair (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS h hS) := by
  have := p1nstN_nonempty s h hS h1
    (p1nnOb_sub (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h true)
    (haut := p1nn_haut_pair (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS h hS)
  have := p1nstN_subsingleton s h hS h1
    (p1nnOb_sub (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h true)
    (haut := p1nn_haut_pair (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS h hS)
  exact p1nst_scLoc_self

/-- **Witness for `P1NNScLocNear`**: the same, for every `V₁`. -/
theorem p1nn_scLocNear_self (h1 : ∀ j, A.s0 j = 1) (V₁ : Set (ULift.{1}
    (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r))) :
    P1NNScLocNear s h hS h hS h1
      (p1nnOb_sub (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h true)
      (p1nnOb_sub (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h true)
      (haut := p1nn_haut_pair (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS h hS) V₁ :=
  p1nn_near_of_scLoc s h hS h hS h1 _ _ (p1nn_scLoc_self s h hS h1) V₁

/-- **Witness for `p1nn_localTrans`**: the local transition property of `N_s(c)` with itself on
the family `p1nnOb`. -/
theorem p1nn_localTrans_self (h1 : ∀ j, A.s0 j = 1) :
    let hu := p1nn_haut_pair (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS h hS
    T4gLocalTrans _ hu
      (p1nstN s h hS h1 (p1nnOb_sub (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h true)
        (haut := hu))
      (p1nstN s h hS h1 (p1nnOb_sub (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h h true)
        (haut := hu)) :=
  p1nn_localTrans s h hS h hS h1 _ _ (p1nn_scLoc_self s h hS h1)

end Witness

end GWMemoir
