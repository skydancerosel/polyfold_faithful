import GWMemoir.P1NCRProps

/-!
# Regularity and compactness of a section patched from two charts of the domain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Proposition 4.23 (3) (p. 118), for a filled section whose domain is covered by two regions
on each of which the section is known: for the ghost-bubble charts of `Z_{0,3}(ℙ¹)`, the part of
the main sphere away from the node, where the section is the one of `S²` at `u = id`
(`GWMemoir.s2F`), and a neighbourhood of the node together with the ghost sphere, where the
section read in the chart of `S²` at `e₂` is the filled family `T_a` of the constant map
(`GWMemoir.fGlue`, by `GWMemoir.p1nc_dbar_main` and `GWMemoir.p1nc_dbar_ghost`).

## The data

Sc-Banach spaces `E`, `F` (sections and fibre at the nodal map), `E_i`, `F_i` (`i = 1, 2`, the
two models), and sc-operators

* `R_i : E → E_i` (cut off and restrict; for `i = 2` also change the frame),
* `S_i : E_i → E` with `S₁ R₁ + S₂ R₂ = 1` (a partition of unity),
* `Q_i : F → F_i` (cut off the forms), and sc⁺-operators `K_i : E → F_i` (the derivatives of
  the cut-off functions, of order zero),

such that the section `f` and the model sections `f₁`, `f₂` satisfy

  `f₁(R₁ η) = Q₁ f(a, η) + K₁ η + c₁`,   `f₂(a, e₂ + R₂ η) = Q₂ f(a, η) + K₂ η + c₂`

with `e₂`, `c₁`, `c₂` smooth points (`e₂` the reading of the centre near the node).

## Main results

* **`p1ncf_regularizing_patch`**: for sc-operators `T`, `T₁`, `T₂` with
  `T_i R_i = Q_i T + K_i`, if `T₁` and `T₂` are regularizing, so is `T`;
* **`p1ncf_regularizing_clause`**, **`p1ncf_prop_4_7_patch`**: the regularizing clause of
  Proposition 4.7 for `f` from Proposition 4.7 for `f₁` and `f₂`;
* `P1NCFSeqCompact m L`: the compactness property of Proposition 4.23 (3) for a sequence of
  operators `L_j : E_m → F_m` (and all its subsequences);
* **`p1ncf_seqCompact_patch`**: if `L¹_j R₁ = Q₁ L_j + K₁` and `L²_j R₂ = Q₂ L_j + K₂` on level
  `m` and the sequences `L¹`, `L²` have the compactness property, so has `L`;
* `p1ncf_seqCompact_of_tendsto`: a sequence which converges in the operator norm to the level
  operator of an sc-Fredholm operator has the compactness property;
  `p1ncf_seqCompact_of_linFam`: so has `T_{a_j}` for a family with `LinFamCompactAt` and
  `a_j → a₀`;
* `p1ncf_patch_witness`: the hypotheses can be met (`E₁ = E`, `R₁ = S₁ = Q₁ = 1`, `R₂ = 0`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Levels -/

section Levels

variable {E F : ScBanach}

lemma p1ncf_mem_add {m : ℕ} {x y : E 0} (hx : x ∈ range (E.toBase m))
    (hy : y ∈ range (E.toBase m)) : x + y ∈ range (E.toBase m) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, map_add _ _ _⟩

lemma p1ncf_mem_sub {m : ℕ} {x y : E 0} (hx : x ∈ range (E.toBase m))
    (hy : y ∈ range (E.toBase m)) : x - y ∈ range (E.toBase m) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, map_sub _ _ _⟩

lemma p1ncf_mem_op (T : ScOperator E F) {m : ℕ} {x : E 0} (hx : x ∈ range (E.toBase m)) :
    T 0 x ∈ range (F.toBase m) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨T m a, T.toBase_comm m a⟩

lemma p1ncf_mem_smooth {x : E 0} (hx : x ∈ E.smooth) (m : ℕ) : x ∈ range (E.toBase m) :=
  (ScScale.mem_smooth_iff _).1 hx m

end Levels

variable {E F E₁ F₁ E₂ F₂ : ScBanach}

/-! ## 2. Regularizing operators -/

/-- **Patching regularizing sc-operators**: if `S₁ R₁ + S₂ R₂ = 1`, `T₁ R₁ = Q₁ T + K₁` and
`T₂ R₂ = Q₂ T + K₂` with `K₁`, `K₂` sc⁺, and `T₁`, `T₂` are regularizing, then `T` is
regularizing. -/
theorem p1ncf_regularizing_patch {T : ScOperator E F} {T₁ : ScOperator E₁ F₁}
    {T₂ : ScOperator E₂ F₂} (h₁ : T₁.IsRegularizing) (h₂ : T₂.IsRegularizing)
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ E) (S₂ : ScOperator E₂ E)
    (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁) (K₂ : ScPlus E F₂)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = x)
    (hI₁ : ∀ x : E 0, T₁ 0 (R₁ 0 x) = Q₁ 0 (T 0 x) + K₁.toScOperator 0 x)
    (hI₂ : ∀ x : E 0, T₂ 0 (R₂ 0 x) = Q₂ 0 (T 0 x) + K₂.toScOperator 0 x) :
    T.IsRegularizing := by
  intro m
  induction m with
  | zero => intro e _; exact ⟨e, rfl⟩
  | succ m ih =>
    intro e he
    have hem : e ∈ range (E.toBase m) := ih e (F.range_toBase_succ_le m he)
    have a₁ : T₁ 0 (R₁ 0 e) ∈ range (F₁.toBase (m + 1)) := by
      rw [hI₁]
      exact p1ncf_mem_add (p1ncf_mem_op Q₁ he) (K₁.toScOperator_mem_range_toBase_succ hem)
    have a₂ : T₂ 0 (R₂ 0 e) ∈ range (F₂.toBase (m + 1)) := by
      rw [hI₂]
      exact p1ncf_mem_add (p1ncf_mem_op Q₂ he) (K₂.toScOperator_mem_range_toBase_succ hem)
    obtain ⟨y₁, hy₁⟩ := h₁ (m + 1) _ a₁
    obtain ⟨y₂, hy₂⟩ := h₂ (m + 1) _ a₂
    exact ⟨S₁ (m + 1) y₁ + S₂ (m + 1) y₂, by
      rw [map_add, S₁.toBase_comm, S₂.toBase_comm, hy₁, hy₂, hS]⟩

/-! ## 3. The regularizing clause of Proposition 4.7 -/

section Prop47

variable {U : Set ((linFamDom E) 0)} {f : (linFamDom E) 0 → F 0}
  {U₁ : Set (E₁ 0)} {f₁ : E₁ 0 → F₁ 0}
  {U₂ : Set ((linFamDom E₂) 0)} {f₂ : (linFamDom E₂) 0 → F₂ 0}

/-- **The regularizing clause of Proposition 4.7 for a patched section**: let
`f₁(R₁ η) = Q₁ f(a, η) + K₁ η + c₁` and `f₂(a, e₂ + R₂ η) = Q₂ f(a, η) + K₂ η + c₂` on `U`, with
`K₁`, `K₂` sc⁺, `e₂`, `c₁`, `c₂` smooth points and `S₁ R₁ + S₂ R₂ = 1`.  If `f₁` and `f₂` satisfy
Proposition 4.7, then a point `(a, η)` of `U` on level `m` with `f(a, η)` on level `m + 1` is on
level `m + 1`. -/
theorem p1ncf_regularizing_clause (h₁ : Prop_4_7 U₁ f₁) (h₂ : Prop_4_7 U₂ f₂)
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ E) (S₂ : ScOperator E₂ E)
    (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁) (K₂ : ScPlus E F₂)
    {e₂ : E₂ 0} (he₂ : e₂ ∈ E₂.smooth) {c₁ : F₁ 0} (hc₁ : c₁ ∈ F₁.smooth) {c₂ : F₂ 0}
    (hc₂ : c₂ ∈ F₂.smooth)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = x)
    (hU₁ : ∀ p ∈ U, R₁ 0 p.2 ∈ U₁)
    (hU₂ : ∀ p ∈ U, ((p.1, e₂ + R₂ 0 p.2) : (linFamDom E₂) 0) ∈ U₂)
    (hI₁ : ∀ p ∈ U, f₁ (R₁ 0 p.2) = Q₁ 0 (f p) + K₁.toScOperator 0 p.2 + c₁)
    (hI₂ : ∀ p ∈ U, f₂ ((p.1, e₂ + R₂ 0 p.2) : (linFamDom E₂) 0) =
      Q₂ 0 (f p) + K₂.toScOperator 0 p.2 + c₂)
    (m : ℕ) (x : (linFamDom E) m) (hx : x ∈ (linFamDom E).lvlSet U m)
    (hfx : f ((linFamDom E).toBase m x) ∈ range (F.toBase (m + 1))) :
    (linFamDom E).toBase m x ∈ range ((linFamDom E).toBase (m + 1)) := by
  have hp : (linFamDom E).toBase m x = ((x.1, E.toBase m x.2) : (linFamDom E) 0) :=
    linFamDom_toBase m x
  have hxU : ((x.1, E.toBase m x.2) : (linFamDom E) 0) ∈ U := by
    rw [← hp]; exact hx
  rw [hp] at hfx ⊢
  have hx2 : E.toBase m x.2 ∈ range (E.toBase m) := ⟨x.2, rfl⟩
  -- the first model
  have a₁ : f₁ (E₁.toBase m (R₁ m x.2)) ∈ range (F₁.toBase (m + 1)) := by
    rw [R₁.toBase_comm]
    have := hI₁ _ hxU
    rw [this]
    exact p1ncf_mem_add (p1ncf_mem_add (p1ncf_mem_op Q₁ hfx)
      (K₁.toScOperator_mem_range_toBase_succ hx2)) (p1ncf_mem_smooth hc₁ _)
  have b₁ : R₁ m x.2 ∈ E₁.lvlSet U₁ m := by
    rw [ScBanach.mem_lvlSet, R₁.toBase_comm]
    exact hU₁ _ hxU
  obtain ⟨y₁, hy₁⟩ := h₁.2 m (R₁ m x.2) b₁ a₁
  rw [R₁.toBase_comm] at hy₁
  -- the second model
  obtain ⟨em, hem⟩ := p1ncf_mem_smooth he₂ m
  set q : (linFamDom E₂) m := (x.1, em + R₂ m x.2) with hq
  have hqb : (linFamDom E₂).toBase m q =
      ((x.1, e₂ + R₂ 0 (E.toBase m x.2)) : (linFamDom E₂) 0) := by
    rw [linFamDom_toBase, hq]
    simp only [map_add, hem, R₂.toBase_comm]
  have a₂ : f₂ ((linFamDom E₂).toBase m q) ∈ range (F₂.toBase (m + 1)) := by
    rw [hqb]
    have := hI₂ _ hxU
    rw [this]
    exact p1ncf_mem_add (p1ncf_mem_add (p1ncf_mem_op Q₂ hfx)
      (K₂.toScOperator_mem_range_toBase_succ hx2)) (p1ncf_mem_smooth hc₂ _)
  have b₂ : q ∈ (linFamDom E₂).lvlSet U₂ m := by
    rw [ScBanach.mem_lvlSet, hqb]
    exact hU₂ _ hxU
  obtain ⟨q', hq'⟩ := h₂.2 m q b₂ a₂
  rw [hqb, linFamDom_toBase] at hq'
  have hq2 : E₂.toBase (m + 1) q'.2 = e₂ + R₂ 0 (E.toBase m x.2) := congrArg Prod.snd hq'
  obtain ⟨e', he'⟩ := p1ncf_mem_smooth he₂ (m + 1)
  have hy₂ : E₂.toBase (m + 1) (q'.2 - e') = R₂ 0 (E.toBase m x.2) := by
    rw [map_sub, hq2, he', add_sub_cancel_left]
  refine ⟨((x.1, S₁ (m + 1) y₁ + S₂ (m + 1) (q'.2 - e')) : (linFamDom E) (m + 1)), ?_⟩
  rw [linFamDom_toBase]
  refine Prod.ext rfl ?_
  change E.toBase (m + 1) (S₁ (m + 1) y₁ + S₂ (m + 1) (q'.2 - e')) = E.toBase m x.2
  rw [map_add, S₁.toBase_comm, S₂.toBase_comm, hy₁, hy₂, hS]

/-- **Proposition 4.7 for a patched section**: an sc-smooth `f` with the identities of
`p1ncf_regularizing_clause` satisfies Proposition 4.7. -/
theorem p1ncf_prop_4_7_patch (hf : IsScSmooth U f) (h₁ : Prop_4_7 U₁ f₁) (h₂ : Prop_4_7 U₂ f₂)
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ E) (S₂ : ScOperator E₂ E)
    (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁) (K₂ : ScPlus E F₂)
    {e₂ : E₂ 0} (he₂ : e₂ ∈ E₂.smooth) {c₁ : F₁ 0} (hc₁ : c₁ ∈ F₁.smooth) {c₂ : F₂ 0}
    (hc₂ : c₂ ∈ F₂.smooth)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = x)
    (hU₁ : ∀ p ∈ U, R₁ 0 p.2 ∈ U₁)
    (hU₂ : ∀ p ∈ U, ((p.1, e₂ + R₂ 0 p.2) : (linFamDom E₂) 0) ∈ U₂)
    (hI₁ : ∀ p ∈ U, f₁ (R₁ 0 p.2) = Q₁ 0 (f p) + K₁.toScOperator 0 p.2 + c₁)
    (hI₂ : ∀ p ∈ U, f₂ ((p.1, e₂ + R₂ 0 p.2) : (linFamDom E₂) 0) =
      Q₂ 0 (f p) + K₂.toScOperator 0 p.2 + c₂) : Prop_4_7 U f :=
  ⟨hf, p1ncf_regularizing_clause h₁ h₂ R₁ R₂ S₁ S₂ Q₁ Q₂ K₁ K₂ he₂ hc₁ hc₂ hS hU₁ hU₂ hI₁ hI₂⟩

end Prop47

/-! ## 4. The compactness property -/

/-- **The compactness property of Proposition 4.23 (3) for a sequence of operators**
`L_j : X_m → Y_m`, and all its subsequences: a bounded sequence `g_j` in `X_m` with
`L_{φ(j)} g_j = y_j + z_j`, `y_j → 0` in `Y_m`, `z_j` bounded in `Y_{m+1}`, has a convergent
subsequence. -/
def P1NCFSeqCompact {X Y : ScBanach} (m : ℕ) (L : ℕ → X m →L[ℝ] Y m) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (g : ℕ → X m) (y : ℕ → Y m) (z : ℕ → Y (m + 1)),
    (∃ M : ℝ, ∀ j, ‖g j‖ ≤ M) → (∀ j, L (φ j) (g j) = y j + Y.incl m (z j)) →
    Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
    ∃ (g₀ : X m) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (g ∘ ψ) atTop (𝓝 g₀)

/-- **Patching the compactness property**: if `S₁ R₁ + S₂ R₂ = 1`,
`L¹_j R₁ = Q₁ L_j + K₁` and `L²_j R₂ = Q₂ L_j + K₂` on level `m` with `K₁`, `K₂` sc⁺, and the
sequences `L¹`, `L²` have the compactness property, then so has `L`. -/
theorem p1ncf_seqCompact_patch {m : ℕ} {L : ℕ → E m →L[ℝ] F m} {L₁ : ℕ → E₁ m →L[ℝ] F₁ m}
    {L₂ : ℕ → E₂ m →L[ℝ] F₂ m} (h₁ : P1NCFSeqCompact m L₁) (h₂ : P1NCFSeqCompact m L₂)
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ E) (S₂ : ScOperator E₂ E)
    (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁) (K₂ : ScPlus E F₂)
    (hS : ∀ x : E m, S₁ m (R₁ m x) + S₂ m (R₂ m x) = x)
    (hI₁ : ∀ j (x : E m), L₁ j (R₁ m x) = Q₁ m (L j x) + F₁.incl m (K₁ m x))
    (hI₂ : ∀ j (x : E m), L₂ j (R₂ m x) = Q₂ m (L j x) + F₂.incl m (K₂ m x)) :
    P1NCFSeqCompact m L := by
  intro φ hφ g y z ⟨M, hM⟩ hL hy ⟨Mz, hMz⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hMz0 : 0 ≤ Mz := (norm_nonneg _).trans (hMz 0)
  -- the first model
  obtain ⟨g₁, ψ₁, hψ₁, hlim₁⟩ := h₁ φ hφ (fun j => R₁ m (g j)) (fun j => Q₁ m (y j))
    (fun j => Q₁ (m + 1) (z j) + K₁ m (g j))
    ⟨‖R₁ m‖ * M, fun j => ((R₁ m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _))⟩
    (fun j => by
      rw [hI₁, hL j, map_add, map_add, ← Q₁.incl_comm, add_assoc])
    (by have h := ((Q₁ m).continuous.tendsto 0).comp hy
        rw [map_zero] at h; exact h)
    ⟨‖Q₁ (m + 1)‖ * Mz + ‖K₁ m‖ * M, fun j => (norm_add_le _ _).trans (add_le_add
      (((Q₁ (m + 1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMz j) (norm_nonneg _)))
      (((K₁ m).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _))))⟩
  -- the second model, along the subsequence
  obtain ⟨g₂, ψ₂, hψ₂, hlim₂⟩ := h₂ (φ ∘ ψ₁) (hφ.comp hψ₁) (fun j => R₂ m (g (ψ₁ j)))
    (fun j => Q₂ m (y (ψ₁ j))) (fun j => Q₂ (m + 1) (z (ψ₁ j)) + K₂ m (g (ψ₁ j)))
    ⟨‖R₂ m‖ * M, fun j => ((R₂ m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))⟩
    (fun j => by
      rw [hI₂, comp_apply, hL (ψ₁ j), map_add, map_add, ← Q₂.incl_comm, add_assoc])
    (by have h := ((Q₂ m).continuous.tendsto 0).comp (hy.comp hψ₁.tendsto_atTop)
        rw [map_zero] at h; exact h)
    ⟨‖Q₂ (m + 1)‖ * Mz + ‖K₂ m‖ * M, fun j => (norm_add_le _ _).trans (add_le_add
      (((Q₂ (m + 1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMz _) (norm_nonneg _)))
      (((K₂ m).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))))⟩
  refine ⟨S₁ m g₁ + S₂ m g₂, ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  have e : g ∘ (ψ₁ ∘ ψ₂) = fun j => S₁ m (R₁ m (g (ψ₁ (ψ₂ j)))) + S₂ m (R₂ m (g (ψ₁ (ψ₂ j)))) :=
    funext fun j => (hS _).symm
  rw [e]
  exact (((S₁ m).continuous.tendsto g₁).comp (hlim₁.comp hψ₂.tendsto_atTop)).add
    (((S₂ m).continuous.tendsto g₂).comp hlim₂)

/-- **A sequence converging in the operator norm to the level operator of an sc-Fredholm
operator has the compactness property.** -/
theorem p1ncf_seqCompact_of_tendsto {X Y : ScBanach} {D : ScOperator X Y} (hD : IsScFredholm D)
    {m : ℕ} {L : ℕ → X m →L[ℝ] Y m} (hL : Tendsto L atTop (𝓝 (D m))) :
    P1NCFSeqCompact m L := by
  intro φ hφ g y z ⟨M, hM⟩ hLg hy hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h0 : Tendsto (fun j => (L (φ j) - D m) (g j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ‖L (φ j) - D m‖ * M) atTop (𝓝 (0 * M)) :=
      ((tendsto_iff_norm_sub_tendsto_zero.1 (hL.comp hφ.tendsto_atTop))).mul_const M
    rw [zero_mul] at h1
    exact squeeze_zero_norm (fun j => ((L (φ j) - D m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _))) h1
  refine exists_subseq_of_isScFredholm hD ⟨M, hM⟩ (y := fun j => y j - (L (φ j) - D m) (g j))
    (z := z) (fun j => ?_) (by simpa using hy.sub h0) hz
  have := hLg j
  rw [ContinuousLinearMap.sub_apply, this]
  abel

/-- A family with `LinFamCompactAt` at `a₀` has the compactness property along every sequence
of parameters `a_j → a₀` in the disc. -/
theorem p1ncf_seqCompact_of_linFam {X Y : ScBanach} {T : ℂ → ScOperator X Y} {r : ℝ} {a₀ : ℂ}
    (hT : LinFamCompactAt T r a₀) {a : ℕ → ℂ} (har : ∀ j, ‖a j‖ < r)
    (ha : Tendsto a atTop (𝓝 a₀)) (m : ℕ) : P1NCFSeqCompact m fun j => T (a j) m :=
  fun φ hφ g y z hg hL hy hz =>
    hT m (a ∘ φ) g y z (fun j => har _) (ha.comp hφ.tendsto_atTop) hg hL hy hz

/-! ## 5. The hypotheses can be met -/

/-- **The hypotheses of `p1ncf_regularizing_patch` can be met**: `E₁ = E₂ = E`,
`R₁ = S₁ = Q₁ = 1`, `R₂ = S₂ = Q₂ = 0`, `K₁ = K₂ = 0`, `T₁ = T₂ = T` the identity. -/
theorem p1ncf_patch_witness (E : ScBanach) :
    ∃ (T T₁ T₂ : ScOperator E E) (R₁ R₂ S₁ S₂ Q₁ Q₂ : ScOperator E E) (K₁ K₂ : ScPlus E E),
      T₁.IsRegularizing ∧ T₂.IsRegularizing ∧
      (∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = x) ∧
      (∀ x : E 0, T₁ 0 (R₁ 0 x) = Q₁ 0 (T 0 x) + K₁.toScOperator 0 x) ∧
      (∀ x : E 0, T₂ 0 (R₂ 0 x) = Q₂ 0 (T 0 x) + K₂.toScOperator 0 x) := by
  have hreg : (ScOperator.id E).IsRegularizing := fun m e he => he
  let Z : ScOperator E E := ⟨fun _ => 0, fun m x => by simp⟩
  let ZK : ScPlus E E := ⟨fun _ => 0, fun m x => by simp⟩
  refine ⟨ScOperator.id E, ScOperator.id E, ScOperator.id E, ScOperator.id E, Z,
    ScOperator.id E, Z, ScOperator.id E, Z, ZK, ZK, hreg, hreg, fun x => ?_, fun x => ?_,
    fun x => ?_⟩
  · change x + (0 : E 0) = x
    rw [add_zero]
  · change x = x + E.incl 0 0
    rw [map_zero, add_zero]
  · change (0 : E 0) = 0 + E.incl 0 0
    rw [map_zero, add_zero]

end GWMemoir
