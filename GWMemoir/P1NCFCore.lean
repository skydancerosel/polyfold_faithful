import GWMemoir.P1NCFTrans

/-!
# The propositions of the filled section of a ghost-bubble chart: what has to be shown

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23, 4.25
and 4.8 (pp. 102, 118, 121), for a filled section `f` on `ℂ ⊕ E` (`A = ℂ ⊕ 0` the gluing
parameter, `H = 0 ⊕ E` the sections).  `GWMemoir.P1NCProps U f A H n` collects the four
propositions together with the index `n` at every smooth point.  Two of its clauses follow from
the others:

* Proposition 4.8 follows from Propositions 4.7, 4.23 and 4.25 (the memoir's own argument,
  `GWMemoir.memoir_proposition_4_8_of_4_23`); the finite-dimensional space `B ⊇ A ⊕ ker D f(0)`
  of that argument is `ℂ ⊕ pr₂(ker D f(0))`, with an sc-complement `0 ⊕ X`;
* the index is constant on the smooth points by Proposition 4.23 (1), so it is enough to know
  it at one of them.

`P1NCFCore U f n` is what remains:

  `f` is sc-smooth, Propositions 4.7, 4.23 and 4.25 hold, and the linearization at one smooth
  point of `U` has index `n`.

## Main results

* **`P1NCFCore.props`**: for `U` open with `0 ∈ U`, `P1NCFCore U f n` implies
  `P1NCProps U f A H n`;
* **`p1ncf_transversal_of_core`**: the conclusions of `GWMemoir.p1ncf_transversal` from
  `P1NCFCore U f 6` and `P1NCKerHol` for `D f(0)`;
* `p1ncf_core_witness`: `P1NCFCore` holds for the linear model of `GWMemoir.p1ncf_model_props`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Module
open Polyfold

noncomputable section

namespace GWMemoir

variable {E F : ScBanach}

/-- **What has to be shown for the filled section of a chart with one gluing parameter**: `f`
on `ℂ ⊕ E` is sc-smooth, Propositions 4.7, 4.23 and 4.25 hold with `A = ℂ ⊕ 0`, `H = 0 ⊕ E`, and
the linearization at one smooth point has index `n`. -/
def P1NCFCore (U : Set ((linFamDom E) 0)) (f : (linFamDom E) 0 → F 0) (n : ℤ) : Prop :=
  ∃ hgs : IsScSmooth U f, Prop_4_7 U f ∧ Prop_4_23 U f (linFamA E) (linFamH E) hgs ∧
    Prop_4_25 U f (linFamA E) (linFamH E) ∧
    ∃ (x : (linFamDom E) 1) (hx : x ∈ (linFamDom E).lvlSet U 1)
      (hs : x ∈ (linFamDom E).smoothLvl 1), scIndex (derivOpAt hgs hx hs) = n

/-- The second component of a smooth point of `ℂ ⊕ E` is a smooth point of `E`. -/
lemma p1ncf_snd_mem_smooth {p : (linFamDom E) 0} (hp : p ∈ (linFamDom E).smooth) :
    p.2 ∈ E.smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun m => ?_
  obtain ⟨q, hq⟩ := (ScScale.mem_smooth_iff _).1 hp m
  rw [linFamDom_toBase] at hq
  exact ⟨q.2, congrArg Prod.snd hq⟩

/-- **`P1NCFCore` implies `P1NCProps`**: Proposition 4.8 follows from Propositions 4.7, 4.23
and 4.25, and the index is constant on the smooth points. -/
theorem P1NCFCore.props {U : Set ((linFamDom E) 0)} {f : (linFamDom E) 0 → F 0} {n : ℤ}
    (h : P1NCFCore U f n) (hUo : IsOpen U) (h0 : (0 : (linFamDom E) 0) ∈ U) :
    P1NCProps U f (linFamA E) (linFamH E) n := by
  obtain ⟨hgs, h47, h423, h425, x₀, hx₀, hs₀, hn⟩ := h
  have h01 : (0 : (linFamDom E) 1) ∈ (linFamDom E).lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  obtain ⟨s⟩ := h423.1.1 0 h01 (linFamDom E).zero_mem_smoothLvl_one
  have := s.finite_K
  have hKs : s.K ≤ (linFamDom E).smooth :=
    ((linFamDom E).proposition_1_1_7_iff s.K).1 s.splitE.1
  -- the second components of the kernel
  set K' : Submodule ℝ (E 0) := s.K.map (LinearMap.snd ℝ ℂ (E 0)) with hK'
  have hK'f : FiniteDimensional ℝ K' := by rw [hK']; infer_instance
  have hK's : K' ≤ E.smooth := by
    rintro v ⟨p, hp, rfl⟩
    exact p1ncf_snd_mem_smooth (hKs hp)
  obtain ⟨X', hX'⟩ := E.proposition_1_1_7 K' hK's
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ ℂ).prod K') := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : K')), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ ℂ).prod K' →ₗ[ℝ] ℂ × K')
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : E 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have hA : FiniteDimensional ℝ (linFamA E) := by
    refine Submodule.finiteDimensional_of_le (S₂ := (⊤ : Submodule ℝ ℂ).prod K') ?_
    exact Submodule.prod_mono le_rfl bot_le
  have h48 : Prop_4_8 U f :=
    memoir_proposition_4_8_of_4_23 hUo h0 h47 h423 h425 isScSplitting_linFam
      (B := (⊤ : Submodule ℝ ℂ).prod K') (X := (⊥ : Submodule ℝ ℂ).prod X')
      (IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm hX')
      (Submodule.prod_mono le_rfl bot_le) (Submodule.prod_mono le_rfl le_top) (by
        intro p hp
        have hp' : derivOpAt hgs h01 (linFamDom E).zero_mem_smoothLvl_one 0 p = 0 := by
          rw [derivOpAt_zero]; exact hp
        have hpK : p ∈ s.K := by rw [s.ker_eq]; exact hp'
        exact ⟨Submodule.mem_top, ⟨p, hpK, rfl⟩⟩)
  exact ⟨hgs, h47, h423, h425, h48, fun x hx hs =>
    ⟨h423.1.1 x hx hs, by rw [h423.1.2 x hx hs x₀ hx₀ hs₀, hn]⟩⟩

/-- `P1NCProps` implies `P1NCFCore` when `0 ∈ U`. -/
theorem P1NCProps.core {U : Set ((linFamDom E) 0)} {f : (linFamDom E) 0 → F 0} {n : ℤ}
    (h : P1NCProps U f (linFamA E) (linFamH E) n) (h0 : (0 : (linFamDom E) 0) ∈ U) :
    P1NCFCore U f n := by
  obtain ⟨hgs, h47, h423, h425, -, hidx⟩ := h
  have h01 : (0 : (linFamDom E) 1) ∈ (linFamDom E).lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  exact ⟨hgs, h47, h423, h425, 0, h01, (linFamDom E).zero_mem_smoothLvl_one,
    (hidx 0 h01 _).2⟩

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **Transversality of the section of the chart over `a = 0`, from `P1NCFCore`**: let `f` on an
open `U ∋ 0` of `ℂ ⊕ E_{u₀}` satisfy `P1NCFCore U f 6`, and let the elements `(0, v)` of the
kernel of `D f(0)` be holomorphic fields along `u₀`.  Then the conclusions of
`p1ncf_transversal` hold. -/
theorem p1ncf_transversal_of_core {F : ScBanach} {U : Set ((linFamDom EU) 0)}
    {f : (linFamDom EU) 0 → F 0} (h : P1NCFCore U f 6) (hUo : IsOpen U)
    (hU0 : (0 : (linFamDom EU) 0) ∈ U)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet U 1)
    (hker : ∀ hgs : IsScSmooth U f, P1NCKerHol hA δ h0 hmono hD
      (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one)) :
    ∃ hgs : IsScSmooth U f,
      (Surjective (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0) ∧
        finrank ℝ (LinearMap.ker
          (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 :
            (linFamDom EU) 0 →ₗ[ℝ] F 0)) = 6 ∧
        finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
        (∀ v ∈ p1ncK hA δ h0 hmono hD,
          derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 ((0 : ℂ), v) = 0) ∧
        ∀ a : ℂ, ∃ v : EU 0,
          derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 (a, v) = 0) ∧
      ∃ ρ > 0, ∀ z : (linFamDom EU) 0, z ∈ U → z ∈ linFamH EU → ‖z‖ < ρ → f z = 0 →
        ∃ (x : (linFamDom EU) 1) (hx : x ∈ (linFamDom EU).lvlSet U 1)
          (hs : x ∈ (linFamDom EU).smoothLvl 1), (linFamDom EU).toBase 1 x = z ∧
          Surjective (derivOpAt hgs hx hs 0) ∧
          finrank ℝ (LinearMap.ker
            (derivOpAt hgs hx hs 0 : (linFamDom EU) 0 →ₗ[ℝ] F 0)) = 6 :=
  p1ncf_transversal hA δ h0 hmono hD (h.props hUo hU0) hx0 hker

end Chart

/-- **`P1NCFCore` can be met**: the linear model `(a, v) ↦ P_G v` of an sc-splitting
`E = G ⊕ K` with `K` finite-dimensional, with `n = dim K + 2`. -/
theorem p1ncf_core_witness {G K : Submodule ℝ (E 0)} (h : E.IsScSplitting G K)
    [FiniteDimensional ℝ K] :
    P1NCFCore (linFamU E 1) (linFamMap fun _ : ℂ => p1ncfProj h) ((finrank ℝ K : ℤ) + 2) :=
  (p1ncf_model_props h).core (by simp [linFamU])

end GWMemoir
