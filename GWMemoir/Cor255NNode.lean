import GWMemoir.Glue257HFam
import GWMemoir.Glue257WNF

/-!
# The noded version of the corollary after Theorem 2.55, near the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, pp. 57–58.

After the corollary of Theorem 2.55 (sc-smoothness of `(v, ξ) ↦ ξ ∘ φ_v` for core-smooth families
of embeddings) the memoir says, p. 57, that a version of this result is needed for noded
surfaces, and states it as Theorem 2.57: for the data (1)–(3) of p. 57 (a smooth `b(a, v)` with
`b(0, v) = 0`, core-smooth holomorphic embeddings `φ_(a,v) : Z_a(-h) → Z'_{b(a,v)}` for all
sufficiently large `h`, and `H` with `Z'_b(-H) ⊂ φ_(a,v)(Z_a(-h))`), the transition map
`Φ(a, v, ξ) = η`, `⊕_a(η) = ⊕'_{b(a,v)}(ξ) ∘ φ_(a,v)`, `⊖_a(η) = 0`, of the change of gluing
coordinates `(a, ξ) ↦ (b(a, v), η)`, is sc-smooth.

Away from the nodes, that is on a compact window of the `+` coordinates where `φ_(a,v)` is an
embedding of the core into the core, this is
`GWMemoir.Neck.Trans257.memoir_corollary_2_55_noded_window`.  Near the nodes, the part of the
statement at `{0} × V`, the proof in Appendix 5.1 (pp. 135–137) uses the conclusions of
Theorem 1.46 of [28] (the normal form (5.4)–(5.5) near `(0, v₀)`, for every `Δ > 1`); we take
these, with the invertibility of `Dφ̃^±` at `a = 0`, as the named hypothesis
`glue257_DetGerm`.

## Main results

* **`memoir_corollary_2_55_noded_det`**: for a family `F` (data (1)–(3), the embeddings given on all
  of `Z_a` and restricted to `Z_a(-h)` for every `h ≥ h₀`) with `glue257_DetGerm`:
  1. `Φ` (for `h = 0`) is sc-smooth on `O ⊕ E'` for an open `O ⊇ {0} × V`;
  2. for every `h ≥ h₀`, the map `Φ` of the member on `Z_a(-h)` is sc-smooth on `O_h ⊕ E'` for
     an open `O_h ⊇ {0} × V`;
  3. `Φ(a, v, ξ)` is the solution of the equations of p. 58 whenever they have one.
* `cor255n_fam`: the family `glw257_data` of `GWMemoir.Neck.Trans257.Glue257WData`, `h₀ = 1`.
* `cor255n_b_ne`: its gluing parameter transformation is not the identity: `b(a) ≠ a` for
  `a ≠ 0` (`b(a) = a / (1 + ν(a))`, `ν(a) > 0`).
* `cor255n_not_translation`: for every parameter, `φ⁺_(a,v)` is not a translation of the strip
  of `Z_a`, so the family is not of the form of `tr257_IsTransRot` (`cor255n_not_transRot`).
* **`cor255n_witness`**: the conclusions of `memoir_corollary_2_55_noded_det` for this family.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The corollary near the nodes -/

section Cor

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **The noded version of the corollary after Theorem 2.55, near the nodes** (HWZ,
*Applications of Polyfold Theory I*, pp. 57–58, Theorem 2.57, with the conclusions of
[28, Thm 1.46] and the invertibility of `Dφ̃^±` at `a = 0` as the hypothesis `glue257_DetGerm`):
for the family `F` of embeddings `φ_(a,v)`, restricted to `Z_a(-h)` for every `h ≥ h₀`,

1. the transition map `Φ` of the change of gluing coordinates is sc-smooth on `O ⊕ E'` for an
   open `O ⊆ D_ε × V` containing `{0} × V`;
2. for every `h ≥ h₀` the transition map of the member on `Z_a(-h)` is sc-smooth on `O_h ⊕ E'`
   for an open `O_h` containing `{0} × V`;
3. `Φ(a, v, ξ)` is the solution `η` of `⊕_a(η) = ⊕'_{b(a,v)}(ξ) ∘ φ_(a,v)`, `⊖_a(η) = 0`
   (`η^± = ξ^± ∘ φ^±` at `a = 0`) whenever there is one. -/
theorem memoir_corollary_2_55_noded_det (hδ : 0 < δ 0) (F : glue257H_Fam W)
    (hG : glue257_DetGerm F.S) :
    (∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ F.S.dom ∧ (∀ v ∈ F.S.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' F.S)) ∧
    (∀ {h : ℝ} (hh : F.h₀ ≤ h), ∃ O' : Set (ℂ × W), IsOpen O' ∧ O' ⊆ (F.mem hh).dom ∧
      (∀ v ∈ (F.mem hh).V, ((0 : ℂ), v) ∈ O') ∧
      IsScSmooth (famDom Ep O') (h257_Φ δ h0 hmono hβ hβ' (F.mem hh))) ∧
    (∀ (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) (η : Ep 0),
      tr257_Solves δ h0 hmono hβ hβ' q.1.1 (F.S.b q.1) (tr257_cylMap (F.S.Fp q.1))
        (tr257_cylMap (F.S.Fm q.1)) q.2 η →
      tr257_Φ δ h0 hmono hβ hβ' F.S q = η) :=
  ⟨memoir_theorem_2_57_germ_det δ h0 hmono hβ hβ' hδ hG,
    fun hh => memoir_theorem_2_57_family_det δ h0 hmono hβ hβ' F hh hδ hG,
    fun _ _ hS => tr257_sol_eq hS⟩

end Cor

/-! ## 2. A family whose gluing parameter transformation is not a translation -/

section Witness

/-- The family `glw257_data` (`b(a) = a / (1 + ν(a))`, `φ⁺ = z + c(a) + κ e^{-4πz}`,
`φ⁻ = z' - c(a) + κ L(a) e^{-4πz'}`), with `h₀ = 1`. -/
def cor255n_fam : glue257H_Fam ℝ := ⟨glw257_data, 1, one_pos⟩

/-- **The gluing parameter transformation is not the identity**: `b(a) ≠ a` for `a ≠ 0`. -/
theorem cor255n_b_ne (p : ℂ × ℝ) (ha : p.1 ≠ 0) : glw257_data.b p ≠ p.1 := by
  intro h
  change em257_b 1 p.1 = p.1 at h
  have hν : 0 < em257_ν 1 p.1 := by
    unfold em257_ν
    have := em257_E_pos ha
    have : 0 < ‖p.1‖ := norm_pos_iff.2 ha
    positivity
  have h1 : ((1 + em257_ν 1 p.1)⁻¹ : ℝ) < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [em257_b] at h
  have h2 : (((1 + em257_ν 1 p.1)⁻¹ : ℝ) - 1) • p.1 = 0 := by rw [sub_smul, h, one_smul, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact ha h3

/-- **`φ⁺_(a,v)` is not a translation** of the strip `0 < s < R(a)` of `Z_a`, for every
parameter `(a, v)` with `|a| < 1/2`: `φ⁺(z) - z = c(a) + κ e^{-4πz}` takes different values at
`z = 1/100` and `z = 1/100 + i/4`. -/
theorem cor255n_not_translation (p : ℂ × ℝ) (hp : ‖p.1‖ < 1 / 2) :
    ¬ ∃ c : ℂ, ∀ z ∈ tr257_stripP p.1, glw257_data.Fp p z = z + c := by
  rintro ⟨c, hc⟩
  have hmem : ∀ t : ℝ, lift257_toC ((1 / 100 : ℝ), t) ∈ tr257_stripP p.1 := fun t => by
    refine ⟨by simp, ?_⟩
    by_cases ha : p.1 = 0
    · exact Or.inl ha
    · right
      have := four_lt_glLength ha hp
      simp only [lift257_toC_re]
      linarith
  have e1 := hc _ (hmem 0)
  have e2 := hc _ (hmem (1 / 4))
  change glw257_Fp p _ = _ at e1 e2
  simp only [glw257_Fp, glw257_e_fst, glw257_e_snd] at e1 e2
  have e3 : (glw257_κ : ℂ) * (Real.exp (-(Real.pi / 25)) : ℂ) = 0 := by
    linear_combination (e1 - e2) / 2
  have : (glw257_κ : ℂ) * (Real.exp (-(Real.pi / 25)) : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num [glw257_κ]) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  exact this e3

/-- The family is not of the translation-rotation form `tr257_IsTransRot`. -/
theorem cor255n_not_transRot (c θp θm : ℂ × ℝ → ℝ) :
    ¬ tr257_IsTransRot glw257_data c θp θm := by
  intro hT
  have hp : ((0 : ℂ), (0 : ℝ)) ∈ glw257_data.dom := ⟨by simp [glw257_data], mem_univ _⟩
  exact cor255n_not_translation ((0 : ℂ), (0 : ℝ)) (by simp)
    ⟨_, fun z _ => hT.Fp_eq _ hp z⟩

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **The corollary near the nodes for the family `cor255n_fam`**, whose gluing parameter
transformation `b(a) = a / (1 + ν(a))` is not the identity and whose embeddings are not
translations (`cor255n_b_ne`, `cor255n_not_translation`). -/
theorem cor255n_witness (hδ : 0 < δ 0) :
    (∃ O : Set (ℂ × ℝ), IsOpen O ∧ O ⊆ cor255n_fam.S.dom ∧
      (∀ v ∈ cor255n_fam.S.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' cor255n_fam.S)) ∧
    (∀ {h : ℝ} (hh : cor255n_fam.h₀ ≤ h), ∃ O' : Set (ℂ × ℝ), IsOpen O' ∧
      O' ⊆ (cor255n_fam.mem hh).dom ∧ (∀ v ∈ (cor255n_fam.mem hh).V, ((0 : ℂ), v) ∈ O') ∧
      IsScSmooth (famDom Ep O') (h257_Φ δ h0 hmono hβ hβ' (cor255n_fam.mem hh))) ∧
    (∀ (q : ((ScBanach.const (ℂ × ℝ)).prod Ep) 0) (η : Ep 0),
      tr257_Solves δ h0 hmono hβ hβ' q.1.1 (cor255n_fam.S.b q.1)
        (tr257_cylMap (cor255n_fam.S.Fp q.1)) (tr257_cylMap (cor255n_fam.S.Fm q.1)) q.2 η →
      tr257_Φ δ h0 hmono hβ hβ' cor255n_fam.S q = η) :=
  memoir_corollary_2_55_noded_det δ h0 hmono hβ hβ' hδ cor255n_fam glw257_detGerm

end Witness

end GWMemoir.Neck.Trans257
