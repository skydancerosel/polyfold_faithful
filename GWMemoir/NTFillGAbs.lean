import GWMemoir.NTPatchAbs

/-!
# Patching with constants depending on the parameter, and a parameter-only term

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for a section `f(p, x) = S_p x + N(x) + c(p)` on `V ⊕ E`
(`GWMemoir.ppMap`) patched from two models as in `GWMemoir.PPatchData`, where the constants of
the two identities may depend on the parameter `p`:

  `f₁(R₁ x) = Q₁ f(p, x) + K₁ x + c₁(p)`,   `T_p(e₂ + R₂ x) = Q₂ f(p, x) + K₂ x + c₂(p)`,

with `c₁(p)`, `c₂(p)` smooth points.  The proofs of `GWMemoir.PPatchData` use the two identities
at a fixed parameter only, so they go through unchanged (`PPatchDataG`).

The application: for patching data `D` and a map `g : V → F` with values in the smooth points,
the section `f − g = ppMap S N (c − g)` again has patching data, with the constants
`c₁ + Q₁ g(p)` and `c₂ + Q₂ g(p)` (`PPatchData.subG`).  So a term depending on the parameter
only, with smooth values, can be taken off the filled section without changing the linear
family `S`, the nonlinear part `N`, or the index.

## Main results

* `ppg_regularizing_clause`: the regularizing clause of Proposition 4.7 for the patched
  section, with parameter-dependent constants;
* `PPatchDataG`, **`PPatchDataG.prop_4_7`**, **`PPatchDataG.prop_4_23`**,
  **`PPatchDataG.prop_4_25`**, **`PPatchDataG.core`** (index `d + dim V`);
* `PPatchData.toG`: the data of `GWMemoir.PPatchData` are data with constant constants;
* `PPatchData.subG`, **`PPatchData.core_sub`**: `PFCore` for `ppMap S N (c − g)` with the same
  index, for `g` with smooth values and `ppMap S N (c − g)` sc-smooth on the domain.
-/

set_option maxSynthPendingDepth 3

open scoped Topology ContDiff
open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E F : ScBanach}

/-! ## 1. The regularizing clause -/

section Prop47

variable {Eb E₁ F₁ E₂ F₂ : ScBanach}
  {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0}
  {U₁ : Set (E₁ 0)} {f₁ : E₁ 0 → F₁ 0}
  {U₂ : Set ((parDom V E₂) 0)} {f₂ : (parDom V E₂) 0 → F₂ 0}

/-- **The regularizing clause of Proposition 4.7 for a patched section on `V ⊕ E`, with
constants depending on the parameter**: as `GWMemoir.pp_regularizing_clause`, with `c₁(p)`,
`c₂(p)` smooth points. -/
theorem ppg_regularizing_clause (h₁ : Prop_4_7 U₁ f₁) (h₂ : Prop_4_7 U₂ f₂)
    (ι : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ Eb)
    (S₂ : ScOperator E₂ Eb) (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁)
    (K₂ : ScPlus E F₂) {e₂ : E₂ 0} (he₂ : e₂ ∈ E₂.smooth) {c₁ : V → F₁ 0}
    (hc₁ : ∀ p, c₁ p ∈ F₁.smooth) {c₂ : V → F₂ 0} (hc₂ : ∀ p, c₂ p ∈ F₂.smooth)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x)
    (hU₁ : ∀ p ∈ U, R₁ 0 p.2 ∈ U₁)
    (hU₂ : ∀ p ∈ U, ((p.1, e₂ + R₂ 0 p.2) : (parDom V E₂) 0) ∈ U₂)
    (hI₁ : ∀ p ∈ U, f₁ (R₁ 0 p.2) = Q₁ 0 (f p) + K₁.toScOperator 0 p.2 + c₁ p.1)
    (hI₂ : ∀ p ∈ U, f₂ ((p.1, e₂ + R₂ 0 p.2) : (parDom V E₂) 0) =
      Q₂ 0 (f p) + K₂.toScOperator 0 p.2 + c₂ p.1)
    (m : ℕ) (x : (parDom V E) m) (hx : x ∈ (parDom V E).lvlSet U m)
    (hfx : f ((parDom V E).toBase m x) ∈ range (F.toBase (m + 1))) :
    (parDom V E).toBase m x ∈ range ((parDom V E).toBase (m + 1)) := by
  have hp : (parDom V E).toBase m x = ((x.1, E.toBase m x.2) : (parDom V E) 0) :=
    parDom_toBase m x
  have hxU : ((x.1, E.toBase m x.2) : (parDom V E) 0) ∈ U := by
    rw [← hp]; exact hx
  rw [hp] at hfx ⊢
  have hx2 : E.toBase m x.2 ∈ range (E.toBase m) := ⟨x.2, rfl⟩
  -- the first model
  have a₁ : f₁ (E₁.toBase m (R₁ m x.2)) ∈ range (F₁.toBase (m + 1)) := by
    rw [R₁.toBase_comm, hI₁ _ hxU]
    exact p1ncf_mem_add (p1ncf_mem_add (p1ncf_mem_op Q₁ hfx)
      (K₁.toScOperator_mem_range_toBase_succ hx2)) (p1ncf_mem_smooth (hc₁ x.1) _)
  have b₁ : R₁ m x.2 ∈ E₁.lvlSet U₁ m := by
    rw [ScBanach.mem_lvlSet, R₁.toBase_comm]
    exact hU₁ _ hxU
  obtain ⟨y₁, hy₁⟩ := h₁.2 m (R₁ m x.2) b₁ a₁
  rw [R₁.toBase_comm] at hy₁
  -- the second model
  obtain ⟨em, hem⟩ := p1ncf_mem_smooth he₂ m
  set q : (parDom V E₂) m := (x.1, em + R₂ m x.2) with hq
  have hqb : (parDom V E₂).toBase m q =
      ((x.1, e₂ + R₂ 0 (E.toBase m x.2)) : (parDom V E₂) 0) := by
    rw [parDom_toBase, hq]
    simp only [map_add, hem, R₂.toBase_comm]
  have a₂ : f₂ ((parDom V E₂).toBase m q) ∈ range (F₂.toBase (m + 1)) := by
    rw [hqb, hI₂ _ hxU]
    exact p1ncf_mem_add (p1ncf_mem_add (p1ncf_mem_op Q₂ hfx)
      (K₂.toScOperator_mem_range_toBase_succ hx2)) (p1ncf_mem_smooth (hc₂ x.1) _)
  have b₂ : q ∈ (parDom V E₂).lvlSet U₂ m := by
    rw [ScBanach.mem_lvlSet, hqb]
    exact hU₂ _ hxU
  obtain ⟨q', hq'⟩ := h₂.2 m q b₂ a₂
  rw [hqb, parDom_toBase] at hq'
  have hq2 : E₂.toBase (m + 1) q'.2 = e₂ + R₂ 0 (E.toBase m x.2) := congrArg Prod.snd hq'
  obtain ⟨e', he'⟩ := p1ncf_mem_smooth he₂ (m + 1)
  have hy₂ : E₂.toBase (m + 1) (q'.2 - e') = R₂ 0 (E.toBase m x.2) := by
    rw [map_sub, hq2, he', add_sub_cancel_left]
  obtain ⟨z, hz⟩ := hι (m + 1) (E.toBase m x.2)
    ⟨S₁ (m + 1) y₁ + S₂ (m + 1) (q'.2 - e'), by
      rw [map_add, S₁.toBase_comm, S₂.toBase_comm, hy₁, hy₂, hS]⟩
  refine ⟨((x.1, z) : (parDom V E) (m + 1)), ?_⟩
  rw [parDom_toBase, hz]

end Prop47

/-! ## 2. The data -/

/-- **Patching data with constants depending on the parameter**: the fields of
`GWMemoir.PPatchData`, with `c₁ : V → F₁`, `c₂ : V → F₂` (smooth points) in the two
identities. -/
structure PPatchDataG (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (E F Eb E₁ F₁ E₂ F₂ : ScBanach) where
  /-- the linear family -/
  S : V → ScOperator E F
  /-- the nonlinear part -/
  N : E 0 → F 0
  /-- the part of the parameter -/
  c : V → F 0
  /-- the radius of the parameter -/
  r : ℝ
  /-- the domain of the sections -/
  W : Set (E 0)
  /-- the first model -/
  M₁ : PModel E₁ F₁
  /-- the second model -/
  M₂ : PFam V E₂ F₂ r
  /-- the inclusion in the ambient space -/
  ι : ScOperator E Eb
  R₁ : ScOperator E E₁
  R₂ : ScOperator E E₂
  S₁ : ScOperator E₁ Eb
  S₂ : ScOperator E₂ Eb
  Q₁ : ScOperator F F₁
  Q₂ : ScOperator F F₂
  K₁ : ScPlus E F₁
  K₂ : ScPlus E F₂
  e₂ : E₂ 0
  /-- the constant of the first identity, depending on the parameter -/
  c₁ : V → F₁ 0
  /-- the constant of the second identity, depending on the parameter -/
  c₂ : V → F₂ 0
  hr : 0 < r
  hW : IsOpen W
  hW0 : (0 : E 0) ∈ W
  hN : LacLvl N
  hc : ∀ p, c p ∈ F.smooth
  hf : IsScSmooth (ppDom V E r W) (ppMap S N c)
  he₂ : e₂ ∈ E₂.smooth
  hc₁ : ∀ p, c₁ p ∈ F₁.smooth
  hc₂ : ∀ p, c₂ p ∈ F₂.smooth
  hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m)
  hιe : ∀ m, IsClosedEmbedding (ι m)
  hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x
  hW₁ : ∀ x ∈ W, R₁ 0 x ∈ M₁.U
  hI₁ : ∀ p ∈ ppDom V E r W,
    M₁.f (R₁ 0 p.2) = Q₁ 0 (ppMap S N c p) + K₁.toScOperator 0 p.2 + c₁ p.1
  hI₂ : ∀ p ∈ ppDom V E r W,
    M₂.T p.1 0 (e₂ + R₂ 0 p.2) = Q₂ 0 (ppMap S N c p) + K₂.toScOperator 0 p.2 + c₂ p.1

namespace PPatchDataG

variable {Eb E₁ F₁ E₂ F₂ : ScBanach} (D : PPatchDataG V E F Eb E₁ F₁ E₂ F₂)

/-- The section of the data. -/
abbrev f : (parDom V E) 0 → F 0 := ppMap D.S D.N D.c

/-- The domain of the data. -/
abbrev U : Set ((parDom V E) 0) := ppDom V E D.r D.W

lemma isOpen_U : IsOpen D.U := isOpen_ppDom D.hW

lemma zero_mem_U : (0 : (parDom V E) 0) ∈ D.U :=
  ⟨by simpa [parU] using D.hr, D.hW0⟩

/-- **Proposition 4.7 for the patched section.** -/
theorem prop_4_7 : Prop_4_7 D.U D.f :=
  ⟨D.hf, ppg_regularizing_clause (U₂ := parU V E₂ D.r) (f₂ := parMap D.M₂.T) D.M₁.h47
    (par_prop_4_7 D.M₂.hTs D.M₂.hT) D.ι D.hι D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂ D.he₂
    D.hc₁ D.hc₂ D.hS (fun _ hp => D.hW₁ _ hp.2) (fun _ hp => hp.1) D.hI₁ D.hI₂⟩

/-- **Proposition 4.25 for the patched section.** -/
theorem prop_4_25 : Prop_4_25 D.U D.f (parA V E) (parH V E) :=
  pp_prop_4_25 D.hN D.isOpen_U D.hf

/-- `S₁ R₁ + S₂ R₂ = ι` on every level. -/
lemma hS_lvl (m : ℕ) (x : E m) : D.S₁ m (D.R₁ m x) + D.S₂ m (D.R₂ m x) = D.ι m x := by
  apply Eb.toBase_injective m
  rw [map_add, D.S₁.toBase_comm, D.R₁.toBase_comm, D.S₂.toBase_comm, D.R₂.toBase_comm, D.hS,
    D.ι.toBase_comm]

/-- **The first identity for the level operators**:
`D f₁(R₁ y₀) R₁ = Q₁ (S_p + D N(y₀)) + K₁`. -/
theorem opI₁ (m : ℕ) {a : V} (ha : ‖a‖ < D.r) {y₀ : E m} (hy : E.toBase m y₀ ∈ D.W)
    (h : E m) :
    fderiv ℝ (levelMap D.M₁.f m) (D.R₁ m y₀) (D.R₁ m h) =
      D.Q₁ m (ppOp D.S D.N m a y₀ h) + F₁.incl m (D.K₁ m h) := by
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (D.hc a) m
  obtain ⟨c1, hc1⟩ := F₁.mem_smooth_iff.1 (D.hc₁ a) m
  set G₁ : E m → F₁ m := fun y => levelMap D.M₁.f m (D.R₁ m y) with hG₁
  set G₂ : E m → F₁ m := fun y =>
    D.Q₁ m (D.S a m y + levelMap D.N m y + cm) + F₁.incl m (D.K₁ m y) + c1 with hG₂
  have hev : G₁ =ᶠ[𝓝 y₀] G₂ := by
    filter_upwards [(E.isOpen_lvlSet D.hW m).mem_nhds hy] with y hyW
    apply F₁.toBase_injective m
    have hI := D.hI₁ ((a, E.toBase m y) : (parDom V E) 0) ⟨ha, hyW⟩
    have hK : F₁.toBase m (F₁.incl m (D.K₁ m y)) = D.K₁.toScOperator 0 (E.toBase m y) :=
      D.K₁.toScOperator.toBase_comm m y
    simp only [ppMap, map_add] at hI
    rw [hG₁, hG₂]
    simp only [map_add, D.M₁.hf.toBase, D.R₁.toBase_comm, D.Q₁.toBase_comm,
      (D.S a).toBase_comm, D.hN.toBase, hcm, hK, hc1]
    exact hI
  have hNd : HasFDerivAt (levelMap D.N m) (fderiv ℝ (levelMap D.N m) y₀) y₀ :=
    (((D.hN.cd m).differentiable (by simp)) y₀).hasFDerivAt
  have h1 : HasFDerivAt G₁ ((fderiv ℝ (levelMap D.M₁.f m) (D.R₁ m y₀)).comp (D.R₁ m)) y₀ :=
    (((D.M₁.hf.cd m).differentiable (by simp)) (D.R₁ m y₀)).hasFDerivAt.comp y₀
      (D.R₁ m).hasFDerivAt
  have h2 : HasFDerivAt G₂ ((D.Q₁ m).comp (D.S a m + fderiv ℝ (levelMap D.N m) y₀) +
      (F₁.incl m).comp (D.K₁ m)) y₀ :=
    (((D.Q₁ m).hasFDerivAt.comp y₀ (((D.S a m).hasFDerivAt.add hNd).add_const cm)).add
      ((F₁.incl m).hasFDerivAt.comp y₀ (D.K₁ m).hasFDerivAt)).add_const c1
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  exact congrArg (fun L : E m →L[ℝ] F₁ m => L h) this

/-- **The second identity for the level operators**: `T_p R₂ = Q₂ (S_p + D N(y₀)) + K₂`. -/
theorem opI₂ (m : ℕ) {a : V} (ha : ‖a‖ < D.r) {y₀ : E m} (hy : E.toBase m y₀ ∈ D.W)
    (h : E m) :
    D.M₂.T a m (D.R₂ m h) = D.Q₂ m (ppOp D.S D.N m a y₀ h) + F₂.incl m (D.K₂ m h) := by
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (D.hc a) m
  obtain ⟨c2, hc2⟩ := F₂.mem_smooth_iff.1 (D.hc₂ a) m
  obtain ⟨em, hem⟩ := E₂.mem_smooth_iff.1 D.he₂ m
  set G₁ : E m → F₂ m := fun y => D.M₂.T a m (em + D.R₂ m y) with hG₁
  set G₂ : E m → F₂ m := fun y =>
    D.Q₂ m (D.S a m y + levelMap D.N m y + cm) + F₂.incl m (D.K₂ m y) + c2 with hG₂
  have hev : G₁ =ᶠ[𝓝 y₀] G₂ := by
    filter_upwards [(E.isOpen_lvlSet D.hW m).mem_nhds hy] with y hyW
    apply F₂.toBase_injective m
    have hI := D.hI₂ ((a, E.toBase m y) : (parDom V E) 0) ⟨ha, hyW⟩
    have hK : F₂.toBase m (F₂.incl m (D.K₂ m y)) = D.K₂.toScOperator 0 (E.toBase m y) :=
      D.K₂.toScOperator.toBase_comm m y
    simp only [ppMap, map_add] at hI
    rw [hG₁, hG₂]
    simp only [map_add, (D.M₂.T a).toBase_comm, hem, D.R₂.toBase_comm, D.Q₂.toBase_comm,
      (D.S a).toBase_comm, D.hN.toBase, hcm, hK, hc2]
    exact hI
  have hNd : HasFDerivAt (levelMap D.N m) (fderiv ℝ (levelMap D.N m) y₀) y₀ :=
    (((D.hN.cd m).differentiable (by simp)) y₀).hasFDerivAt
  have h1 : HasFDerivAt G₁ ((D.M₂.T a m).comp (D.R₂ m)) y₀ :=
    (D.M₂.T a m).hasFDerivAt.comp y₀ ((D.R₂ m).hasFDerivAt.const_add em)
  have h2 : HasFDerivAt G₂ ((D.Q₂ m).comp (D.S a m + fderiv ℝ (levelMap D.N m) y₀) +
      (F₂.incl m).comp (D.K₂ m)) y₀ :=
    (((D.Q₂ m).hasFDerivAt.comp y₀ (((D.S a m).hasFDerivAt.add hNd).add_const cm)).add
      ((F₂.incl m).hasFDerivAt.comp y₀ (D.K₂ m).hasFDerivAt)).add_const c2
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  exact congrArg (fun L : E m →L[ℝ] F₂ m => L h) this

/-- The linearization of the first model at `R₁ y₀`, for a smooth point `y₀` of `W`. -/
lemma exists_model_op {y : E 0} (hy : y ∈ D.W) (hys : y ∈ E.smooth) :
    ∃ L : ScOperator E₁ F₁, IsScFredholm L ∧ ∀ (m : ℕ) (z : E₁ m), E₁.toBase m z = D.R₁ 0 y →
      fderiv ℝ (levelMap D.M₁.f m) z = L m := by
  have hsm : D.R₁ 0 y ∈ E₁.smooth := D.R₁.map_smooth hys
  set x₁ : E₁ 1 := lacLift hsm 1 with hx₁d
  have hb : E₁.toBase 1 x₁ = D.R₁ 0 y := toBase_lacLift hsm 1
  have hx₁ : x₁ ∈ E₁.lvlSet D.M₁.U 1 := by
    rw [ScBanach.mem_lvlSet, hb]; exact D.hW₁ y hy
  have hs₁ : x₁ ∈ E₁.smoothLvl 1 := by
    change E₁.toBase 1 x₁ ∈ E₁.smooth
    rw [hb]; exact hsm
  exact ⟨derivOpAt (D.M₁.hf.isScSmooth D.M₁.hU) hx₁ hs₁, D.M₁.h423 x₁ hx₁ hs₁, fun m z hz =>
    D.M₁.hf.fderiv_levelMap D.M₁.hU (D.M₁.hf.isScSmooth D.M₁.hU) hx₁ hs₁ m (hz.trans hb.symm)⟩

/-- **The compactness property of the sequences `S_{p_j} + D N(y₀)`**, `p_j → p₀`, `y₀` a
smooth point of `W`. -/
theorem seqCompact (m : ℕ) (a : ℕ → V) (a₀ : V) (y₀ : E m) (har : ∀ j, ‖a j‖ < D.r)
    (ha₀ : ‖a₀‖ < D.r) (hat : Tendsto a atTop (𝓝 a₀)) (hy : E.toBase m y₀ ∈ D.W)
    (hys : E.toBase m y₀ ∈ E.smooth) :
    P1NCFSeqCompact m fun j => ppOp D.S D.N m (a j) y₀ := by
  obtain ⟨L, hL, hLe⟩ := D.exists_model_op hy hys
  have h₁ : P1NCFSeqCompact m fun _ : ℕ => fderiv ℝ (levelMap D.M₁.f m) (D.R₁ m y₀) := by
    rw [hLe m (D.R₁ m y₀) (D.R₁.toBase_comm m y₀)]
    exact p1ncf_seqCompact_of_tendsto hL tendsto_const_nhds
  have h₂ : P1NCFSeqCompact m fun j => D.M₂.T (a j) m :=
    pp_seqCompact_of_parFam (D.M₂.hTc a₀ ha₀) har hat m
  exact p1nct_seqCompact_patch h₁ h₂ D.ι (D.hιe m) D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂
    (D.hS_lvl m) (fun j x => D.opI₁ m (har j) hy x) (fun j x => D.opI₂ m (har j) hy x)

/-- **The linearization at a smooth point is sc-Fredholm of index `d + dim V`**, when the
operators `S_p + D N(x)` on level `0` are Fredholm of index `d` at the smooth points. -/
theorem derivOpAt_fredholm {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d)
    {x : (parDom V E) 1} (hx : x ∈ (parDom V E).lvlSet D.U 1)
    (hs : x ∈ (parDom V E).smoothLvl 1) :
    IsScFredholm (derivOpAt D.hf hx hs) ∧
      scIndex (derivOpAt D.hf hx hs) = d + finrank ℝ V := by
  obtain ⟨hxr, hxW⟩ := mem_lvlSet_ppDom.1 hx
  have hxs : E.toBase 1 x.2 ∈ E.smooth := by
    have := par_snd_mem_smooth (E := E) hs
    rwa [parDom_toBase] at this
  set L := derivOpAt D.hf hx hs with hL
  set P := ppOp D.S D.N 0 x.1 (E.toBase 1 x.2) with hP
  set cc : V →L[ℝ] F 0 := (L 0).comp (ContinuousLinearMap.inl ℝ V (E 0)) with hcc
  have hsnd : ∀ h : E 0, L 0 ((0 : V), h) = P h := fun h => by
    rw [hL, derivOpAt_zero, pp_scDeriv_snd D.hN D.isOpen_U D.hf hx, hP, ppOp,
      funext (levelMap_zero D.N)]
    rfl
  have hL0 : L 0 = P.comp (ContinuousLinearMap.snd ℝ V (E 0)) +
      cc.comp (ContinuousLinearMap.fst ℝ V (E 0)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    have e : p = ((0 : V), p.2) + (p.1, 0) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, hsnd]
    simp [hcc]
  have hcomp : IsCompactOperator (cc.comp (ContinuousLinearMap.fst ℝ V (E 0))) :=
    (isCompactOperator_of_finiteDimensional_range cc).comp_clm _
  obtain ⟨hF, hFi⟩ := HF x.1 hxr _ hxW hxs
  have hF0 : (L 0).IsFredholm := by
    rw [hL0]; exact isFredholm_add_isCompactOperator (par_isFredholm_comp_snd _ hF) hcomp
  have hsm : ∀ b, cc b ∈ F.smooth := fun b => L.map_smooth (par_mem_smooth_fst b)
  -- the restriction to `0 ⊕ E` is regularizing
  set T := L.comp (ppInr V E) with hT
  have hT0 : ∀ h : E 0, T 0 h = P h := fun h => hsnd h
  obtain ⟨L₁, hL₁, hL₁e⟩ := D.exists_model_op hxW hxs
  have hreg : T.IsRegularizing :=
    p1nct_regularizing_patch hL₁.isRegularizing (D.M₂.hT x.1 hxr).isRegularizing D.ι D.hι
      D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂ D.hS
      (fun h => by
        rw [hT0, ← hL₁e 0 (D.R₁ 0 (E.toBase 1 x.2)) rfl]
        exact D.opI₁ 0 hxr (y₀ := E.toBase 1 x.2) hxW h)
      (fun h => by
        rw [hT0]
        exact D.opI₂ 0 hxr (y₀ := E.toBase 1 x.2) hxW h)
  refine ⟨isScFredholm_of_isRegularizing hF0 fun m e he => ?_, ?_⟩
  · have hc' : cc e.1 ∈ range (F.toBase m) := (ScScale.mem_smooth_iff _).1 (hsm e.1) m
    have hT' : T 0 e.2 ∈ range (F.toBase m) := by
      have h1 : L 0 e = P e.2 + cc e.1 := by rw [hL0]; rfl
      obtain ⟨y₁, hy₁⟩ := he
      obtain ⟨y₂, hy₂⟩ := hc'
      refine ⟨y₁ - y₂, ?_⟩
      rw [map_sub, hy₁, hy₂, h1, hT0]
      simp
    obtain ⟨y, hy⟩ := hreg m e.2 hT'
    exact ⟨((e.1, y) : (parDom V E) m), by rw [parDom_toBase, hy]⟩
  · rw [scIndex_eq_fredholmIndex, hL0,
      fredholmIndex_add_isCompactOperator (par_isFredholm_comp_snd _ hF) hcomp,
      par_fredholmIndex_comp_snd _ hF, hFi]
    ring

/-- **Proposition 4.23 for the patched section**, when the operators `S_p + D N(x)` on level `0`
are Fredholm of index `d` at the smooth points. -/
theorem prop_4_23 {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d) :
    Prop_4_23 D.U D.f (parA V E) (parH V E) D.hf :=
  ⟨⟨fun x hx hs => (D.derivOpAt_fredholm HF hx hs).1, fun x hx hs x' hx' hs' => by
      rw [(D.derivOpAt_fredholm HF hx hs).2, (D.derivOpAt_fredholm HF hx' hs').2]⟩,
    pp_prop_4_23_2 D.hN D.hc, pp_prop_4_23_3 D.hN D.hW D.hf D.seqCompact⟩

/-- **`PFCore` for the patched section**, with the index `d + dim V`. -/
theorem core {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d) :
    PFCore V D.U D.f (d + finrank ℝ V) := by
  have h01 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet D.U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact D.zero_mem_U
  exact ⟨D.hf, D.prop_4_7, D.prop_4_23 HF, D.prop_4_25, 0, h01,
    (parDom V E).zero_mem_smoothLvl_one,
    (D.derivOpAt_fredholm HF h01 (parDom V E).zero_mem_smoothLvl_one).2⟩

end PPatchDataG

/-! ## 3. Taking off a term depending on the parameter only -/

namespace PPatchData

variable {Eb E₁ F₁ E₂ F₂ : ScBanach} (D : PPatchData V E F Eb E₁ F₁ E₂ F₂)

/-- **The data of `GWMemoir.PPatchData` with constant constants.** -/
def toG : PPatchDataG V E F Eb E₁ F₁ E₂ F₂ :=
  { D with
    c₁ := fun _ => D.c₁
    c₂ := fun _ => D.c₂
    hc₁ := fun _ => D.hc₁
    hc₂ := fun _ => D.hc₂ }

lemma toG_f : D.toG.f = D.f := rfl

/-- `ppMap S N c = ppMap S N (c − g) + g`. -/
lemma ppMap_sub_add (g : V → F 0) (p : (parDom V E) 0) :
    ppMap D.S D.N D.c p = ppMap D.S D.N (fun q => D.c q - g q) p + g p.1 := by
  simp only [ppMap]
  abel

/-- **The patching data of `ppMap S N (c − g)`**, for `g : V → F` with values in the smooth
points and `ppMap S N (c − g)` sc-smooth on the domain: the same models and operators, with
the constants `c₁ + Q₁ g(p)` and `c₂ + Q₂ g(p)`. -/
def subG (g : V → F 0) (hg : ∀ p, g p ∈ F.smooth)
    (hf : IsScSmooth D.U (ppMap D.S D.N fun q => D.c q - g q)) :
    PPatchDataG V E F Eb E₁ F₁ E₂ F₂ :=
  { D with
    c := fun q => D.c q - g q
    c₁ := fun q => D.c₁ + D.Q₁ 0 (g q)
    c₂ := fun q => D.c₂ + D.Q₂ 0 (g q)
    hc := fun q => Submodule.sub_mem _ (D.hc q) (hg q)
    hf := hf
    hc₁ := fun q => Submodule.add_mem _ D.hc₁ (D.Q₁.map_smooth (hg q))
    hc₂ := fun q => Submodule.add_mem _ D.hc₂ (D.Q₂.map_smooth (hg q))
    hI₁ := fun p hp => by
      rw [D.hI₁ p hp, D.ppMap_sub_add g p, map_add]
      abel
    hI₂ := fun p hp => by
      rw [D.hI₂ p hp, D.ppMap_sub_add g p, map_add]
      abel }

lemma subG_f (g : V → F 0) (hg : ∀ p, g p ∈ F.smooth)
    (hf : IsScSmooth D.U (ppMap D.S D.N fun q => D.c q - g q)) :
    (D.subG g hg hf).f = ppMap D.S D.N fun q => D.c q - g q := rfl

lemma subG_U (g : V → F 0) (hg : ∀ p, g p ∈ F.smooth)
    (hf : IsScSmooth D.U (ppMap D.S D.N fun q => D.c q - g q)) :
    (D.subG g hg hf).U = D.U := rfl

/-- **`PFCore` for `ppMap S N (c − g)`**, with the index `d + dim V` of the data: for `g` with
values in the smooth points and `ppMap S N (c − g)` sc-smooth on the domain, when the operators
`S_p + D N(x)` on level `0` are Fredholm of index `d` at the smooth points. -/
theorem core_sub (g : V → F 0) (hg : ∀ p, g p ∈ F.smooth)
    (hf : IsScSmooth D.U (ppMap D.S D.N fun q => D.c q - g q)) {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d) :
    PFCore V D.U (ppMap D.S D.N fun q => D.c q - g q) (d + finrank ℝ V) :=
  (D.subG g hg hf).core HF

/-- **The data `D` itself are recovered with `g = 0`.** -/
lemma core_sub_zero {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d) :
    PFCore V D.U D.f (d + finrank ℝ V) := by
  have h := D.core_sub (fun _ => 0) (fun _ => Submodule.zero_mem _)
    (by simpa only [sub_zero] using D.hf) HF
  simpa only [sub_zero] using h

end PPatchData

end GWMemoir
