import GWMemoir.P1BunT2

/-!
# The fibre charts `P1BtFib` from fibre charts of each nodal chart over its overlap with the
smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39, with Lemma 3.17 and Theorem 2.55 for the fibres) and Section 4 (Theorem 1.12,
p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`, with the bundle data `p1gbAllB N` of
`GWMemoir.P1BunG4` (the trivial bundle `O_sm × F₀` on `Ψ_sm`, the data `N : P1GBNodal` on the
nodal charts).

`GWMemoir.P1BunT2` reduces the bundle transitions `P1GBTrans` to the fibre charts `P1BtFib`, the
coordinates at the nodal objects `P1BtZero` and the fibre parts off the overlap `P1BtOffFib`.  On
`Ψ_sm` the fibre is `L(z) = ⊤ ⊂ F₀`, so its fibre chart is the inclusion `L(z) → F₀` with inverse
`F₀ → ⊤`; isomorphic objects of `Ψ_sm` are equal (trivial group).  What is asked of a nodal chart
`Ψ_i` is local to its overlap `V_i = p1g2V D i` with `Ψ_sm` (`P1Bt3Chart`):

* maps `Φ_i(x) : L_i(x) → F₀`, `Φ⁻¹_i(x) : F₀ → L_i(x)`, inverse to each other for `x ∈ V_i`;
* `Φ_i(x) g_i(x) = g_sm(τ x)` for `x ∈ V_i`, `τ = p1nstTau` the chart map into `Ψ_sm`;
* near every point of `V_i`, the fibre part (`P1BtFibPart`) of
  `k ↦ lift_{τ(p k)}(Φ_i(p k) k)` (`p1bt3Map`) along `τ`.

## Main results

* `P1Bt3Chart N i`, `p1bt3Map`;
* `p1bt3Φ`, `p1bt3Φi`: the fibre charts on all charts, the inclusion on `Ψ_sm`;
* **`p1bt3_fib`**: `P1BtFib` for `p1gbAllB N`, `p1gbAllG N` from `P1Bt3Chart N i` for every
  nodal chart `i`;
* **`p1bt3_trans`**: `P1GBTrans` from the fibre charts of the nodal charts, `P1BtZero` and
  `P1BtOffFib`;
* `p1bt3_chart_nil`, `p1bt3_trans_nil`: on the family with the smooth chart alone the hypothesis
  holds for every `N` (witness).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.GCT Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Chart

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)} (N : P1GBNodal D In h322)

local notation "ΨB" => p1gbΨ D In h322
local notation "BA" => p1gbAllB N
local notation "GA" => p1gbAllG N
local notation "ZB" => p1btZ D In h322

/-- The chart map `τ = p1nstTau` of a chart into `Ψ_sm`. -/
abbrev p1bt3Tau (i : P1GIdx nN nT nC) : (ΨB i).O → (ΨB .sm).O :=
  p1nstTau (p1g2Psi D i) (p1g2Psi D .sm)

/-- The vector of `F₀` as a vector of the fibre `L(z) = ⊤` of `Ψ_sm`. -/
def p1bt3Top (z : (ΨB .sm).O) : p1gbFsm D →L[ℝ] (BA .sm).rep.L z :=
  (ContinuousLinearMap.id ℝ (p1gbFsm D)).codRestrict ((p1gbBsm D In h322).rep.L z)
    fun _ => Submodule.mem_top

/-- **The bundle map of a fibre chart of `Ψ_i`**: `k ↦ lift_{τ(p k)}(Φ_i(p k) k)` into the
trivial bundle `O_sm × F₀`. -/
def p1bt3Map (i : P1GIdx nN nT nC) (Φ : ∀ x : (ΨB i).O, (BA i).rep.L x →L[ℝ] p1gbFsm D)
    (k : (BA i).K) : (BA .sm).K :=
  (BA .sm).lift (p1bt3Tau i ((BA i).p k))
    (p1bt3Top N _ (Φ _ ((BA i).fiber _ ⟨k, rfl⟩)))

/-- **The fibre chart of a nodal chart `Ψ_i` over its overlap with `Ψ_sm`** (memoir Lemma 3.17
with Theorem 2.55 for the fibres): maps `Φ_i(x) : L_i(x) → F₀` and `Φ⁻¹_i(x)` inverse to each
other on the overlap `V_i`, carrying the section `g_i(x)` to `g_sm(τ x)`, with the fibre part of
the bundle map `p1bt3Map` along `τ` near every point of `V_i`. -/
structure P1Bt3Chart (i : P1GIdx nN nT nC) where
  Φ : ∀ x : (ΨB i).O, (BA i).rep.L x →L[ℝ] p1gbFsm D
  Φi : ∀ x : (ΨB i).O, p1gbFsm D →L[ℝ] (BA i).rep.L x
  inv₁ : ∀ x ∈ p1g2V D i, ∀ v, Φi x (Φ x v) = v
  inv₂ : ∀ x ∈ p1g2V D i, ∀ w, Φ x (Φi x w) = w
  sec : ∀ x ∈ p1g2V D i, Φ x (GA i x) = ((GA .sm (p1bt3Tau i x)).1 : p1gbFsm D)
  fib : ∀ x ∈ p1g2V D i, ∃ U : Set (ΨB i).O, IsOpen U ∧ x ∈ U ∧ U ⊆ p1g2V D i ∧
    P1BtFibPart (BA i).B (BA .sm).B (p1bt3Map N i Φ) U (p1bt3Tau i '' U)

variable {N}

/-- **The fibre charts on all charts**: the inclusion `L(z) = ⊤ → F₀` on `Ψ_sm`, the given ones
on the nodal charts. -/
def p1bt3Φ (H : ∀ i, i ≠ .sm → P1Bt3Chart N i) :
    ∀ i (x : (ΨB i).O), (BA i).rep.L x →L[ℝ] p1gbFsm D
  | .sm, x => ((p1gbBsm D In h322).rep.L x).subtypeL
  | .N s j, x => (H (.N s j) (by simp)).Φ x
  | .T j, x => (H (.T j) (by simp)).Φ x
  | .C s j, x => (H (.C s j) (by simp)).Φ x

/-- **The inverse fibre charts on all charts.** -/
def p1bt3Φi (H : ∀ i, i ≠ .sm → P1Bt3Chart N i) :
    ∀ i (x : (ΨB i).O), p1gbFsm D →L[ℝ] (BA i).rep.L x
  | .sm, x => p1bt3Top N x
  | .N s j, x => (H (.N s j) (by simp)).Φi x
  | .T j, x => (H (.T j) (by simp)).Φi x
  | .C s j, x => (H (.C s j) (by simp)).Φi x

theorem p1bt3Φ_of (H : ∀ i, i ≠ .sm → P1Bt3Chart N i) {i : P1GIdx nN nT nC} (hi : i ≠ .sm) :
    p1bt3Φ H i = (H i hi).Φ := by
  rcases i with _ | ⟨s, j⟩ | j | ⟨s, j⟩
  · exact absurd rfl hi
  all_goals rfl

theorem p1bt3Φi_of (H : ∀ i, i ≠ .sm → P1Bt3Chart N i) {i : P1GIdx nN nT nC} (hi : i ≠ .sm) :
    p1bt3Φi H i = (H i hi).Φi := by
  rcases i with _ | ⟨s, j⟩ | j | ⟨s, j⟩
  · exact absurd rfl hi
  all_goals rfl

/-- A point not in `p1btZ` lies in the overlap with `Ψ_sm`. -/
theorem p1bt3_mem_V {i : P1GIdx nN nT nC} {x : (ΨB i).O} (hx : ¬ ZB i x) : x ∈ p1g2V D i := by
  by_contra h
  exact hx ((p1btZ_iff_not_mem x).2 h)

/-- **`P1BtFib` for the bundle data `p1gbAllB N` from the fibre charts of the nodal charts.** -/
theorem p1bt3_fib (H : ∀ i, i ≠ .sm → P1Bt3Chart N i) :
    P1BtFib D In h322 (BA) (GA) (p1bt3Φ H) (p1bt3Φi H) where
  inv₁ i x hx v := by
    by_cases hi : i = .sm
    · subst hi
      rfl
    · rw [p1bt3Φ_of H hi, p1bt3Φi_of H hi]
      exact (H i hi).inv₁ x (p1bt3_mem_V hx) v
  inv₂ i x hx w := by
    by_cases hi : i = .sm
    · subst hi
      rfl
    · rw [p1bt3Φ_of H hi, p1bt3Φi_of H hi]
      exact (H i hi).inv₂ x (p1bt3_mem_V hx) w
  sec i x z hxz := by
    by_cases hi : i = .sm
    · subst hi
      obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 .sm) hxz
      rfl
    · have hxV : x ∈ p1g2V D i := ⟨z, (p1bt_rel_iff x z).1 hxz⟩
      obtain ⟨f⟩ := (p1bt_rel_iff x z).1 hxz
      have hz : z = p1bt3Tau i x :=
        p1nstTau_eq_of_iso (Φ := p1g2Psi D i) (Φ₀ := p1g2Psi D .sm) f
      rw [p1bt3Φ_of H hi, (H i hi).sec x hxV, hz]
      rfl
  fib i hi x hx := by
    have e : p1btNMap (p1bt3Φ H) (p1bt3Φi H) i (p1nstTau (p1g2Psi D i) (p1g2Psi D .sm)) =
        p1bt3Map N i (H i hi).Φ := by
      funext k
      unfold p1btNMap p1bt3Map
      rw [p1bt3Φ_of H hi]
      rfl
    rw [e]
    exact (H i hi).fib x hx

variable [∀ i, CompleteSpace (p1gbAllF N i)]

/-- **The bundle transitions `P1GBTrans` for `p1gbAllB N`** from the fibre charts of the nodal
charts over their overlaps with `Ψ_sm` (`P1Bt3Chart`), the coordinates at the nodal objects
(`P1BtZero`) and the fibre parts off the overlap (`P1BtOffFib`). -/
theorem p1bt3_trans {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ∀ i (x : (ΨB i).O), (BA i).rep.L x →L[ℝ] X}
    {Ti : ∀ i (x : (ΨB i).O), X →L[ℝ] (BA i).rep.L x}
    (H : ∀ i, i ≠ .sm → P1Bt3Chart N i) (HZ : P1BtZero D In h322 (BA) (GA) T Ti)
    (HO : P1BtOffFib D In h322 (BA) (p1bt3Φ H) (p1bt3Φi H) T Ti) : P1GBTrans D In h322 (BA) (GA) :=
  p1bt_trans_fib (p1bt3_fib H) HZ HO

end Chart

/-! ## Witness -/

section Witness

variable (D : P1GData2 0 0 0) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The hypothesis of `p1bt3_fib` is satisfiable**: on the family with the smooth chart alone
there is no nodal chart, for every `N`. -/
def p1bt3_chart_nil (N : P1GBNodal D In h322) : ∀ i, i ≠ .sm → P1Bt3Chart N i
  | .sm, h => absurd rfl h
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- **`p1bt3_trans` on the family with the smooth chart alone**, for the data `p1gbNodal_nil`. -/
theorem p1bt3_trans_nil :
    P1GBTrans D In h322 (p1gbAllB (p1gbNodal_nil D In h322))
      (p1gbAllG (p1gbNodal_nil D In h322)) :=
  p1bt3_trans (X := p1gbFsm D) (T := 0) (Ti := 0) (p1bt3_chart_nil D In h322 _)
    (p1bt_zero_nil D In h322 0 0)
    { offNN := fun _ j _ _ => j.elim0
      offNC := fun _ j _ _ => j.elim0
      offTT := fun j _ _ => j.elim0
      offTC := fun j _ _ => j.elim0
      offCC := fun _ j _ _ _ => j.elim0 }

end Witness

end GWMemoir
