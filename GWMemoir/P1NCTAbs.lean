import GWMemoir.P1NCPFill
import GWMemoir.P1NCRgAbs

/-!
# A section patched from two models, with the transfers into an ambient space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for a filled section `f(a, x) = S_a x + N(x) + c(a)` on
`ℂ ⊕ E` (`GWMemoir.p1ncpMap`), patched from two models as in `GWMemoir.P1NCPAbs`, except that the
maps `S_i : E_i → Ē` take values in an sc-Banach space `Ē` containing `E`: an sc-operator
`ι : E → Ē` which reflects the levels (`ι x ∈ Ē_m ⇒ x ∈ E_m`) and is a closed embedding on every
level, with

  `S₁ R₁ + S₂ R₂ = ι`.

For the ghost-bubble charts of `Z_{0,3}(ℙ¹)`, `E = E_{u₀}` is the subspace `η(σ) = 0` of the
blocks and the transfers `S_i` back to the blocks do not respect the condition at `σ`
(`GWMemoir.p1ncr_partition`).

## Generic statements

* **`p1nct_regularizing_patch`**: `T_i R_i = Q_i T + K_i`, `K_i` sc⁺, `T_i` regularizing,
  `S₁ R₁ + S₂ R₂ = ι` ⇒ `T` regularizing;
* **`p1nct_regularizing_clause`**, **`p1nct_prop_4_7_patch`**: the regularizing clause of
  Proposition 4.7 for `f` from the value identities
  `f₁(R₁ x) = Q₁ f(a, x) + K₁ x + c₁`, `f₂(a, e₂ + R₂ x) = Q₂ f(a, x) + K₂ x + c₂`;
* **`p1nct_seqCompact_patch`**: the compactness property of Proposition 4.23 (3).

## The data

`P1NCTData E F Eb E₁ F₁ E₂ F₂`: the fields of `GWMemoir.P1NCPData` with `ι`, `S_i : E_i → Ē`.

* **`P1NCTData.prop_4_7`**, `P1NCTData.prop_4_25`, `P1NCTData.opI₁`, `P1NCTData.opI₂`,
  `P1NCTData.seqCompact`, `P1NCTData.prop_4_23_3`;
* **`P1NCTData.derivOpAt_fredholm`**, **`P1NCTData.prop_4_23`**, **`P1NCTData.core`**: if the
  operators `S_a + D N(x)` on level `0` are Fredholm of index `d` at the smooth points of the
  domain, Proposition 4.23 holds and `P1NCFCore … (d + 2)`;
* `P1NCPData.toT`: data of `GWMemoir.P1NCPAbs` are data here with `Ē = E`, `ι = 1`; in
  particular such data exist (`GWMemoir.p1ncpDataGlue`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

variable {E F Eb E₁ F₁ E₂ F₂ : ScBanach}

/-! ## 1. Regularizing operators -/

/-- **Patching regularizing sc-operators in an ambient space**: if `S₁ R₁ + S₂ R₂ = ι` with `ι`
reflecting the levels, `T_i R_i = Q_i T + K_i` with `K_i` sc⁺, and `T₁`, `T₂` are
regularizing, then `T` is regularizing. -/
theorem p1nct_regularizing_patch {T : ScOperator E F} {T₁ : ScOperator E₁ F₁}
    {T₂ : ScOperator E₂ F₂} (h₁ : T₁.IsRegularizing) (h₂ : T₂.IsRegularizing)
    (ι : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ Eb)
    (S₂ : ScOperator E₂ Eb) (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁)
    (K₂ : ScPlus E F₂) (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x)
    (hI₁ : ∀ x : E 0, T₁ 0 (R₁ 0 x) = Q₁ 0 (T 0 x) + K₁.toScOperator 0 x)
    (hI₂ : ∀ x : E 0, T₂ 0 (R₂ 0 x) = Q₂ 0 (T 0 x) + K₂.toScOperator 0 x) :
    T.IsRegularizing :=
  p1ncr_regularizing_amb_loc h₁ h₂ ι hι R₁ R₂ S₁ S₂ hS
    (fun m e hem he => by
      rw [ScOperator.comp_apply, hI₁]
      exact p1ncf_mem_add (p1ncf_mem_op Q₁ he) (K₁.toScOperator_mem_range_toBase_succ hem))
    (fun m e hem he => by
      rw [ScOperator.comp_apply, hI₂]
      exact p1ncf_mem_add (p1ncf_mem_op Q₂ he) (K₂.toScOperator_mem_range_toBase_succ hem))

/-! ## 2. The regularizing clause of Proposition 4.7 -/

section Prop47

variable {U : Set ((linFamDom E) 0)} {f : (linFamDom E) 0 → F 0}
  {U₁ : Set (E₁ 0)} {f₁ : E₁ 0 → F₁ 0}
  {U₂ : Set ((linFamDom E₂) 0)} {f₂ : (linFamDom E₂) 0 → F₂ 0}

/-- **The regularizing clause of Proposition 4.7 for a patched section, in an ambient space**:
as `GWMemoir.p1ncf_regularizing_clause`, with `S₁ R₁ + S₂ R₂ = ι` and `ι` reflecting the
levels. -/
theorem p1nct_regularizing_clause (h₁ : Prop_4_7 U₁ f₁) (h₂ : Prop_4_7 U₂ f₂)
    (ι : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ Eb)
    (S₂ : ScOperator E₂ Eb) (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁)
    (K₂ : ScPlus E F₂) {e₂ : E₂ 0} (he₂ : e₂ ∈ E₂.smooth) {c₁ : F₁ 0} (hc₁ : c₁ ∈ F₁.smooth)
    {c₂ : F₂ 0} (hc₂ : c₂ ∈ F₂.smooth)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x)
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
    rw [R₁.toBase_comm, hI₁ _ hxU]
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
    rw [hqb, hI₂ _ hxU]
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
  obtain ⟨z, hz⟩ := hι (m + 1) (E.toBase m x.2)
    ⟨S₁ (m + 1) y₁ + S₂ (m + 1) (q'.2 - e'), by
      rw [map_add, S₁.toBase_comm, S₂.toBase_comm, hy₁, hy₂, hS]⟩
  refine ⟨((x.1, z) : (linFamDom E) (m + 1)), ?_⟩
  rw [linFamDom_toBase, hz]

/-- **Proposition 4.7 for a patched section, in an ambient space.** -/
theorem p1nct_prop_4_7_patch (hf : IsScSmooth U f) (h₁ : Prop_4_7 U₁ f₁) (h₂ : Prop_4_7 U₂ f₂)
    (ι : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ Eb)
    (S₂ : ScOperator E₂ Eb) (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁)
    (K₂ : ScPlus E F₂) {e₂ : E₂ 0} (he₂ : e₂ ∈ E₂.smooth) {c₁ : F₁ 0} (hc₁ : c₁ ∈ F₁.smooth)
    {c₂ : F₂ 0} (hc₂ : c₂ ∈ F₂.smooth)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x)
    (hU₁ : ∀ p ∈ U, R₁ 0 p.2 ∈ U₁)
    (hU₂ : ∀ p ∈ U, ((p.1, e₂ + R₂ 0 p.2) : (linFamDom E₂) 0) ∈ U₂)
    (hI₁ : ∀ p ∈ U, f₁ (R₁ 0 p.2) = Q₁ 0 (f p) + K₁.toScOperator 0 p.2 + c₁)
    (hI₂ : ∀ p ∈ U, f₂ ((p.1, e₂ + R₂ 0 p.2) : (linFamDom E₂) 0) =
      Q₂ 0 (f p) + K₂.toScOperator 0 p.2 + c₂) : Prop_4_7 U f :=
  ⟨hf, p1nct_regularizing_clause h₁ h₂ ι hι R₁ R₂ S₁ S₂ Q₁ Q₂ K₁ K₂ he₂ hc₁ hc₂ hS hU₁ hU₂
    hI₁ hI₂⟩

end Prop47

/-! ## 3. The compactness property -/

/-- **Patching the compactness property in an ambient space**: as
`GWMemoir.p1ncf_seqCompact_patch`, with `S₁ R₁ + S₂ R₂ = ι` on level `m` and `ι` a closed
embedding on level `m`. -/
theorem p1nct_seqCompact_patch {m : ℕ} {L : ℕ → E m →L[ℝ] F m} {L₁ : ℕ → E₁ m →L[ℝ] F₁ m}
    {L₂ : ℕ → E₂ m →L[ℝ] F₂ m} (h₁ : P1NCFSeqCompact m L₁) (h₂ : P1NCFSeqCompact m L₂)
    (ι : ScOperator E Eb) (hιe : IsClosedEmbedding (ι m))
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ Eb)
    (S₂ : ScOperator E₂ Eb) (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁)
    (K₂ : ScPlus E F₂) (hS : ∀ x : E m, S₁ m (R₁ m x) + S₂ m (R₂ m x) = ι m x)
    (hI₁ : ∀ j (x : E m), L₁ j (R₁ m x) = Q₁ m (L j x) + F₁.incl m (K₁ m x))
    (hI₂ : ∀ j (x : E m), L₂ j (R₂ m x) = Q₂ m (L j x) + F₂.incl m (K₂ m x)) :
    P1NCFSeqCompact m L := by
  intro φ hφ g y z ⟨M, hM⟩ hL hy ⟨Mz, hMz⟩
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
  have hlim : Tendsto (fun j => ι m (g (ψ₁ (ψ₂ j)))) atTop (𝓝 (S₁ m g₁ + S₂ m g₂)) := by
    have e : (fun j => ι m (g (ψ₁ (ψ₂ j)))) =
        fun j => S₁ m (R₁ m (g (ψ₁ (ψ₂ j)))) + S₂ m (R₂ m (g (ψ₁ (ψ₂ j)))) :=
      funext fun j => (hS _).symm
    rw [e]
    exact (((S₁ m).continuous.tendsto g₁).comp (hlim₁.comp hψ₂.tendsto_atTop)).add
      (((S₂ m).continuous.tendsto g₂).comp hlim₂)
  obtain ⟨g₀, hg₀⟩ : S₁ m g₁ + S₂ m g₂ ∈ range (ι m) :=
    hιe.isClosed_range.mem_of_tendsto hlim (Eventually.of_forall fun j => ⟨_, rfl⟩)
  refine ⟨g₀, ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  rw [← hg₀] at hlim
  exact hιe.isInducing.tendsto_nhds_iff.2 hlim

/-! ## 4. The data -/

/-- **A section `f(a, x) = S_a x + N(x) + c(a)` on `{|a| < r} × W` patched from two models, with
the transfers `S_i` into an ambient space `Ē`**: the fields of `GWMemoir.P1NCPData`, with an
sc-operator `ι : E → Ē` which reflects the levels and is a closed embedding on every level, and
`S₁ R₁ + S₂ R₂ = ι`. -/
structure P1NCTData (E F Eb E₁ F₁ E₂ F₂ : ScBanach) where
  /-- the linear family -/
  S : ℂ → ScOperator E F
  /-- the nonlinear part -/
  N : E 0 → F 0
  /-- the part of the parameter -/
  c : ℂ → F 0
  /-- the radius of the parameter -/
  r : ℝ
  /-- the domain of the sections -/
  W : Set (E 0)
  /-- the first model -/
  f₁ : E₁ 0 → F₁ 0
  /-- its domain -/
  U₁ : Set (E₁ 0)
  /-- the second model -/
  T : ℂ → ScOperator E₂ F₂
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
  c₁ : F₁ 0
  c₂ : F₂ 0
  hr : 0 < r
  hW : IsOpen W
  hW0 : (0 : E 0) ∈ W
  hN : LacLvl N
  hc : ∀ a, c a ∈ F.smooth
  hf : IsScSmooth (p1ncpDom E r W) (p1ncpMap S N c)
  hf₁ : LacLvl f₁
  hU₁ : IsOpen U₁
  h47₁ : Prop_4_7 U₁ f₁
  h423₁ : ∀ (x : E₁ 1) (hx : x ∈ E₁.lvlSet U₁ 1) (hs : x ∈ E₁.smoothLvl 1),
    IsScFredholm (derivOpAt (hf₁.isScSmooth hU₁) hx hs)
  hT : ∀ a : ℂ, ‖a‖ < r → IsScFredholm (T a)
  hTs : IsScSmooth (linFamU E₂ r) (linFamMap T)
  hTc : LinFamCompact T r
  he₂ : e₂ ∈ E₂.smooth
  hc₁ : c₁ ∈ F₁.smooth
  hc₂ : c₂ ∈ F₂.smooth
  hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m)
  hιe : ∀ m, IsClosedEmbedding (ι m)
  hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x
  hW₁ : ∀ x ∈ W, R₁ 0 x ∈ U₁
  hI₁ : ∀ p ∈ p1ncpDom E r W,
    f₁ (R₁ 0 p.2) = Q₁ 0 (p1ncpMap S N c p) + K₁.toScOperator 0 p.2 + c₁
  hI₂ : ∀ p ∈ p1ncpDom E r W,
    T p.1 0 (e₂ + R₂ 0 p.2) = Q₂ 0 (p1ncpMap S N c p) + K₂.toScOperator 0 p.2 + c₂

namespace P1NCTData

variable (D : P1NCTData E F Eb E₁ F₁ E₂ F₂)

/-- The section of the data. -/
abbrev f : (linFamDom E) 0 → F 0 := p1ncpMap D.S D.N D.c

/-- The domain of the data. -/
abbrev U : Set ((linFamDom E) 0) := p1ncpDom E D.r D.W

lemma isOpen_U : IsOpen D.U := isOpen_p1ncpDom D.hW

lemma zero_mem_U : (0 : (linFamDom E) 0) ∈ D.U :=
  ⟨by simpa [linFamU] using D.hr, D.hW0⟩

/-- **Proposition 4.7 for the patched section.** -/
theorem prop_4_7 : Prop_4_7 D.U D.f :=
  p1nct_prop_4_7_patch (U₂ := linFamU E₂ D.r) (f₂ := linFamMap D.T) D.hf D.h47₁
    (prop_4_7_linFam D.hTs D.hT) D.ι D.hι D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂ D.he₂ D.hc₁
    D.hc₂ D.hS (fun _ hp => D.hW₁ _ hp.2) (fun _ hp => hp.1) D.hI₁ D.hI₂

/-- **Proposition 4.25 for the patched section.** -/
theorem prop_4_25 : Prop_4_25 D.U D.f (linFamA E) (linFamH E) :=
  p1ncp_prop_4_25 D.hN D.isOpen_U D.hf

/-- `S₁ R₁ + S₂ R₂ = ι` on every level. -/
lemma hS_lvl (m : ℕ) (x : E m) : D.S₁ m (D.R₁ m x) + D.S₂ m (D.R₂ m x) = D.ι m x := by
  apply Eb.toBase_injective m
  rw [map_add, D.S₁.toBase_comm, D.R₁.toBase_comm, D.S₂.toBase_comm, D.R₂.toBase_comm, D.hS,
    D.ι.toBase_comm]

/-- **The first identity for the level operators**:
`D f₁(R₁ y₀) R₁ = Q₁ (S_a + D N(y₀)) + K₁`. -/
theorem opI₁ (m : ℕ) {a : ℂ} (ha : ‖a‖ < D.r) {y₀ : E m} (hy : E.toBase m y₀ ∈ D.W)
    (h : E m) :
    fderiv ℝ (levelMap D.f₁ m) (D.R₁ m y₀) (D.R₁ m h) =
      D.Q₁ m (p1ncpOp D.S D.N m a y₀ h) + F₁.incl m (D.K₁ m h) := by
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (D.hc a) m
  obtain ⟨c1, hc1⟩ := F₁.mem_smooth_iff.1 D.hc₁ m
  set G₁ : E m → F₁ m := fun y => levelMap D.f₁ m (D.R₁ m y) with hG₁
  set G₂ : E m → F₁ m := fun y =>
    D.Q₁ m (D.S a m y + levelMap D.N m y + cm) + F₁.incl m (D.K₁ m y) + c1 with hG₂
  have hev : G₁ =ᶠ[𝓝 y₀] G₂ := by
    filter_upwards [(E.isOpen_lvlSet D.hW m).mem_nhds hy] with y hyW
    apply F₁.toBase_injective m
    have hI := D.hI₁ ((a, E.toBase m y) : (linFamDom E) 0) ⟨ha, hyW⟩
    have hK : F₁.toBase m (F₁.incl m (D.K₁ m y)) = D.K₁.toScOperator 0 (E.toBase m y) :=
      D.K₁.toScOperator.toBase_comm m y
    simp only [p1ncpMap, map_add] at hI
    rw [hG₁, hG₂]
    simp only [map_add, D.hf₁.toBase, D.R₁.toBase_comm, D.Q₁.toBase_comm, (D.S a).toBase_comm,
      D.hN.toBase, hcm, hK, hc1]
    exact hI
  have hNd : HasFDerivAt (levelMap D.N m) (fderiv ℝ (levelMap D.N m) y₀) y₀ :=
    (((D.hN.cd m).differentiable (by simp)) y₀).hasFDerivAt
  have h1 : HasFDerivAt G₁ ((fderiv ℝ (levelMap D.f₁ m) (D.R₁ m y₀)).comp (D.R₁ m)) y₀ :=
    (((D.hf₁.cd m).differentiable (by simp)) (D.R₁ m y₀)).hasFDerivAt.comp y₀
      (D.R₁ m).hasFDerivAt
  have h2 : HasFDerivAt G₂ ((D.Q₁ m).comp (D.S a m + fderiv ℝ (levelMap D.N m) y₀) +
      (F₁.incl m).comp (D.K₁ m)) y₀ :=
    (((D.Q₁ m).hasFDerivAt.comp y₀ (((D.S a m).hasFDerivAt.add hNd).add_const cm)).add
      ((F₁.incl m).hasFDerivAt.comp y₀ (D.K₁ m).hasFDerivAt)).add_const c1
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  exact congrArg (fun L : E m →L[ℝ] F₁ m => L h) this

/-- **The second identity for the level operators**: `T_a R₂ = Q₂ (S_a + D N(y₀)) + K₂`. -/
theorem opI₂ (m : ℕ) {a : ℂ} (ha : ‖a‖ < D.r) {y₀ : E m} (hy : E.toBase m y₀ ∈ D.W)
    (h : E m) :
    D.T a m (D.R₂ m h) = D.Q₂ m (p1ncpOp D.S D.N m a y₀ h) + F₂.incl m (D.K₂ m h) := by
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (D.hc a) m
  obtain ⟨c2, hc2⟩ := F₂.mem_smooth_iff.1 D.hc₂ m
  obtain ⟨em, hem⟩ := E₂.mem_smooth_iff.1 D.he₂ m
  set G₁ : E m → F₂ m := fun y => D.T a m (em + D.R₂ m y) with hG₁
  set G₂ : E m → F₂ m := fun y =>
    D.Q₂ m (D.S a m y + levelMap D.N m y + cm) + F₂.incl m (D.K₂ m y) + c2 with hG₂
  have hev : G₁ =ᶠ[𝓝 y₀] G₂ := by
    filter_upwards [(E.isOpen_lvlSet D.hW m).mem_nhds hy] with y hyW
    apply F₂.toBase_injective m
    have hI := D.hI₂ ((a, E.toBase m y) : (linFamDom E) 0) ⟨ha, hyW⟩
    have hK : F₂.toBase m (F₂.incl m (D.K₂ m y)) = D.K₂.toScOperator 0 (E.toBase m y) :=
      D.K₂.toScOperator.toBase_comm m y
    simp only [p1ncpMap, map_add] at hI
    rw [hG₁, hG₂]
    simp only [map_add, (D.T a).toBase_comm, hem, D.R₂.toBase_comm, D.Q₂.toBase_comm,
      (D.S a).toBase_comm, D.hN.toBase, hcm, hK, hc2]
    exact hI
  have hNd : HasFDerivAt (levelMap D.N m) (fderiv ℝ (levelMap D.N m) y₀) y₀ :=
    (((D.hN.cd m).differentiable (by simp)) y₀).hasFDerivAt
  have h1 : HasFDerivAt G₁ ((D.T a m).comp (D.R₂ m)) y₀ :=
    (D.T a m).hasFDerivAt.comp y₀ ((D.R₂ m).hasFDerivAt.const_add em)
  have h2 : HasFDerivAt G₂ ((D.Q₂ m).comp (D.S a m + fderiv ℝ (levelMap D.N m) y₀) +
      (F₂.incl m).comp (D.K₂ m)) y₀ :=
    (((D.Q₂ m).hasFDerivAt.comp y₀ (((D.S a m).hasFDerivAt.add hNd).add_const cm)).add
      ((F₂.incl m).hasFDerivAt.comp y₀ (D.K₂ m).hasFDerivAt)).add_const c2
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  exact congrArg (fun L : E m →L[ℝ] F₂ m => L h) this

/-- The linearization of the first model at `R₁ y₀`, for a smooth point `y₀` of `W`. -/
lemma exists_model_op {y : E 0} (hy : y ∈ D.W) (hys : y ∈ E.smooth) :
    ∃ L : ScOperator E₁ F₁, IsScFredholm L ∧ ∀ (m : ℕ) (z : E₁ m), E₁.toBase m z = D.R₁ 0 y →
      fderiv ℝ (levelMap D.f₁ m) z = L m := by
  have hsm : D.R₁ 0 y ∈ E₁.smooth := D.R₁.map_smooth hys
  set x₁ : E₁ 1 := lacLift hsm 1 with hx₁d
  have hb : E₁.toBase 1 x₁ = D.R₁ 0 y := toBase_lacLift hsm 1
  have hx₁ : x₁ ∈ E₁.lvlSet D.U₁ 1 := by
    rw [ScBanach.mem_lvlSet, hb]; exact D.hW₁ y hy
  have hs₁ : x₁ ∈ E₁.smoothLvl 1 := by
    change E₁.toBase 1 x₁ ∈ E₁.smooth
    rw [hb]; exact hsm
  exact ⟨derivOpAt (D.hf₁.isScSmooth D.hU₁) hx₁ hs₁, D.h423₁ x₁ hx₁ hs₁, fun m z hz =>
    D.hf₁.fderiv_levelMap D.hU₁ (D.hf₁.isScSmooth D.hU₁) hx₁ hs₁ m (hz.trans hb.symm)⟩

/-- **The compactness property of the sequences `S_{a_j} + D N(y₀)`**, `a_j → a₀`, `y₀` a smooth
point of `W`. -/
theorem seqCompact (m : ℕ) (a : ℕ → ℂ) (a₀ : ℂ) (y₀ : E m) (har : ∀ j, ‖a j‖ < D.r)
    (ha₀ : ‖a₀‖ < D.r) (hat : Tendsto a atTop (𝓝 a₀)) (hy : E.toBase m y₀ ∈ D.W)
    (hys : E.toBase m y₀ ∈ E.smooth) :
    P1NCFSeqCompact m fun j => p1ncpOp D.S D.N m (a j) y₀ := by
  obtain ⟨L, hL, hLe⟩ := D.exists_model_op hy hys
  have h₁ : P1NCFSeqCompact m fun _ : ℕ => fderiv ℝ (levelMap D.f₁ m) (D.R₁ m y₀) := by
    rw [hLe m (D.R₁ m y₀) (D.R₁.toBase_comm m y₀)]
    exact p1ncf_seqCompact_of_tendsto hL tendsto_const_nhds
  have h₂ : P1NCFSeqCompact m fun j => D.T (a j) m :=
    p1ncf_seqCompact_of_linFam (D.hTc a₀ ha₀) har hat m
  exact p1nct_seqCompact_patch h₁ h₂ D.ι (D.hιe m) D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂
    (D.hS_lvl m) (fun j x => D.opI₁ m (har j) hy x) (fun j x => D.opI₂ m (har j) hy x)

/-- **Bullet (3) of Proposition 4.23 for the patched section.** -/
theorem prop_4_23_3 :
    ∀ (K : Submodule ℝ ((linFamDom E) 0)), FiniteDimensional ℝ K → K ≤ linFamH E →
      K ≤ (linFamDom E).smooth →
      ∀ (m : ℕ) (p : ℕ → (linFamDom E) (m + 1)) (p₀ : (linFamDom E) m)
        (h : ℕ → (linFamDom E) m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
        (∀ j, (linFamDom E).toBase (m + 1) (p j) ∈ linFamA E ⊔ K ∧
          p j ∈ (linFamDom E).lvlSet D.U (m + 1)) →
        (linFamDom E).toBase m p₀ ∈ D.U →
        Tendsto (fun j => (linFamDom E).incl m (p j)) atTop (𝓝 p₀) →
        (∀ j, h j ∈ (linFamDom E).levelSub (linFamH E) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
        (∀ j, levelDeriv (scDeriv D.U D.f) m (p j) (h j) = y j + F.incl m (z j)) →
        Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
        ∃ (h₀ : (linFamDom E) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) :=
  p1ncp_prop_4_23_3 D.hN D.hW D.hf D.seqCompact

/-- **The linearization at a smooth point is sc-Fredholm of index `d + 2`**, when the operators
`S_a + D N(x)` on level `0` are Fredholm of index `d` at the smooth points. -/
theorem derivOpAt_fredholm {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (p1ncpOp D.S D.N 0 a x).IsFredholm ∧ fredholmIndex (p1ncpOp D.S D.N 0 a x) = d)
    {x : (linFamDom E) 1} (hx : x ∈ (linFamDom E).lvlSet D.U 1)
    (hs : x ∈ (linFamDom E).smoothLvl 1) :
    IsScFredholm (derivOpAt D.hf hx hs) ∧ scIndex (derivOpAt D.hf hx hs) = d + 2 := by
  obtain ⟨hxr, hxW⟩ := mem_lvlSet_p1ncpDom.1 hx
  have hxs : E.toBase 1 x.2 ∈ E.smooth := by
    have := p1ncf_snd_mem_smooth (E := E) hs
    rwa [linFamDom_toBase] at this
  set L := derivOpAt D.hf hx hs with hL
  set P := p1ncpOp D.S D.N 0 x.1 (E.toBase 1 x.2) with hP
  set cc : ℂ →L[ℝ] F 0 := (L 0).comp (ContinuousLinearMap.inl ℝ ℂ (E 0)) with hcc
  have hsnd : ∀ h : E 0, L 0 ((0 : ℂ), h) = P h := fun h => by
    rw [hL, derivOpAt_zero, p1ncp_scDeriv_snd D.hN D.isOpen_U D.hf hx, hP, p1ncpOp,
      funext (levelMap_zero D.N)]
    rfl
  have hL0 : L 0 = P.comp (ContinuousLinearMap.snd ℝ ℂ (E 0)) +
      cc.comp (ContinuousLinearMap.fst ℝ ℂ (E 0)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    have e : p = ((0 : ℂ), p.2) + (p.1, 0) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, hsnd]
    simp [hcc]
  have hcomp : IsCompactOperator (cc.comp (ContinuousLinearMap.fst ℝ ℂ (E 0))) :=
    (isCompactOperator_of_finiteDimensional_range cc).comp_clm _
  obtain ⟨hF, hFi⟩ := HF x.1 hxr _ hxW hxs
  have hF0 : (L 0).IsFredholm := by
    rw [hL0]; exact isFredholm_add_isCompactOperator (isFredholm_comp_snd _ hF) hcomp
  have hsm : ∀ b, cc b ∈ F.smooth := fun b => L.map_smooth (mem_smooth_fst b)
  -- the restriction to `0 ⊕ E` is regularizing
  set T := L.comp (p1ncpInr E) with hT
  have hT0 : ∀ h : E 0, T 0 h = P h := fun h => hsnd h
  obtain ⟨L₁, hL₁, hL₁e⟩ := D.exists_model_op hxW hxs
  have hreg : T.IsRegularizing :=
    p1nct_regularizing_patch hL₁.isRegularizing (D.hT x.1 hxr).isRegularizing D.ι D.hι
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
    exact ⟨((e.1, y) : (linFamDom E) m), by rw [linFamDom_toBase, hy]⟩
  · rw [scIndex_eq_fredholmIndex, hL0,
      fredholmIndex_add_isCompactOperator (isFredholm_comp_snd _ hF) hcomp,
      fredholmIndex_comp_snd _ hF, hFi]
    ring

/-- **Proposition 4.23 for the patched section**, when the operators `S_a + D N(x)` on level `0`
are Fredholm of index `d` at the smooth points. -/
theorem prop_4_23 {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (p1ncpOp D.S D.N 0 a x).IsFredholm ∧ fredholmIndex (p1ncpOp D.S D.N 0 a x) = d) :
    Prop_4_23 D.U D.f (linFamA E) (linFamH E) D.hf :=
  ⟨⟨fun x hx hs => (D.derivOpAt_fredholm HF hx hs).1, fun x hx hs x' hx' hs' => by
      rw [(D.derivOpAt_fredholm HF hx hs).2, (D.derivOpAt_fredholm HF hx' hs').2]⟩,
    p1ncp_prop_4_23_2 D.hN D.hc, D.prop_4_23_3⟩

/-- **`P1NCFCore` for the patched section**, with the index `d + 2`. -/
theorem core {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (p1ncpOp D.S D.N 0 a x).IsFredholm ∧ fredholmIndex (p1ncpOp D.S D.N 0 a x) = d) :
    P1NCFCore D.U D.f (d + 2) := by
  have h01 : (0 : (linFamDom E) 1) ∈ (linFamDom E).lvlSet D.U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact D.zero_mem_U
  exact ⟨D.hf, D.prop_4_7, D.prop_4_23 HF, D.prop_4_25, 0, h01,
    (linFamDom E).zero_mem_smoothLvl_one,
    (D.derivOpAt_fredholm HF h01 (linFamDom E).zero_mem_smoothLvl_one).2⟩

end P1NCTData

/-! ## 5. The data of `GWMemoir.P1NCPAbs` -/

/-- The identity of an sc-Banach space is a closed embedding on every level. -/
lemma p1nct_id_isClosedEmbedding (m : ℕ) : IsClosedEmbedding (ScOperator.id E m) :=
  IsClosedEmbedding.id

/-- **Data of `GWMemoir.P1NCPAbs` are data in the ambient space `Ē = E`, `ι = 1`.** -/
def P1NCPData.toT (D : P1NCPData E F E₁ F₁ E₂ F₂) : P1NCTData E F E E₁ F₁ E₂ F₂ where
  S := D.S
  N := D.N
  c := D.c
  r := D.r
  W := D.W
  f₁ := D.f₁
  U₁ := D.U₁
  T := D.T
  ι := ScOperator.id E
  R₁ := D.R₁
  R₂ := D.R₂
  S₁ := D.S₁
  S₂ := D.S₂
  Q₁ := D.Q₁
  Q₂ := D.Q₂
  K₁ := D.K₁
  K₂ := D.K₂
  e₂ := D.e₂
  c₁ := D.c₁
  c₂ := D.c₂
  hr := D.hr
  hW := D.hW
  hW0 := D.hW0
  hN := D.hN
  hc := D.hc
  hf := D.hf
  hf₁ := D.hf₁
  hU₁ := D.hU₁
  h47₁ := D.h47₁
  h423₁ := D.h423₁
  hT := D.hT
  hTs := D.hTs
  hTc := D.hTc
  he₂ := D.he₂
  hc₁ := D.hc₁
  hc₂ := D.hc₂
  hι _ _ h := h
  hιe := p1nct_id_isClosedEmbedding
  hS := D.hS
  hW₁ := D.hW₁
  hI₁ := D.hI₁
  hI₂ := D.hI₂

/-- **Data in an ambient space exist**: those of the family `T_a` near the node
(`GWMemoir.p1ncpDataGlue`), with `Ē = E`, `ι = 1`. -/
theorem p1nct_data_witness {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (G : GlueDataN A)
    (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) :
    Nonempty (P1NCTData (secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
      (fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
      (secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
      (secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
      (fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
      (secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
      (fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)) :=
  ⟨(p1ncpDataGlue hA δ h0 hmono G hG hδ hδ0).toT⟩

end GWMemoir
