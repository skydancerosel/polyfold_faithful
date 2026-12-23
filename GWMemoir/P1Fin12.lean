import GWMemoir.P1Jc9
import GWMemoir.P1WId26
import GWMemoir.P1Wt5
import GWMemoir.P1Zf14

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: all forms, all weights, all compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.7, 1.10, 1.11 and
1.12 (pp. 5–9).

The statement of `GWMemoir.P1Fin11` with the extensions of `GWMemoir.P1Frm7` (all smooth `2`-forms),
`GWMemoir.P1Wt5` (all sequences of weights), `GWMemoir.P1Jc9` (all compatible almost complex
structures), `GWMemoir.P1WId26` (the points and the linear fibres of `W` are those of the bundle of
the `(0,1)`-forms), `GWMemoir.P1Zf4` (genus and class of all objects) and `GWMemoir.P1Zf14`
(`Z` among all stable maps, for the topology defined by the charts), on one model.

* `P1fbModel.StdConcl`: the conclusion for the standard structure `jStd`;
* **`memoir_theorem_1_12_p1_general`**: for every sequence of weights there is a model `M` with all
  these properties, and with the conclusion for every compatible `J` (`P1fbModel.JConcl`);
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1wi_exists_model_of GWMemoir.p1bvg_small_hemi GWMemoir.p1zf_small_class
  GWMemoir.p1zf_family_open

namespace P1fbModel

variable (M : P1fbModel)

/-- **The conclusion of Theorem 1.12 for the standard structure**: `∂Z = ∅`; the solution set of
`∂̄_J` is compact and the index is `6`; control pairs exist; for every control pair admissible
perturbations exist, and for all of them and all smooth `2`-forms `α₁, α₂, α₃` on `S²` the integral
of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the perturbed solution set is `∫α₁ · ∫α₂ · ∫α₃`; `ev` takes
the class of a stable map `u` to `(u(z₁), u(z₂), u(z₃))`; every holomorphic stable map of arithmetic
genus `0` with three marked points and class `[ℙ¹]` is isomorphic to an object of `Z`. -/
def StdConcl (h : M.Oriented) : Prop :=
  (M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 (M.orient h) 6 ∧
    (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
    ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
      (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P →
        ∀ (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
          (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)),
          P.integral (ScMap.pullback M.ev 6 (p1fmTau α hα)) = ∏ i, p1fmInt (α i)) ∧
  M.ev.toFun = evOrbit (p1gbLabel M.F.D) ∧
  ∀ α : StableMap omS2 3 3 M.F.D.d, P1soSol α →
    ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The conclusion holds on every model with the natural orientation. -/
theorem std_concl (h : M.Oriented) : M.StdConcl h := by
  have h0 := (p1fb_model_value M h).2
  refine ⟨⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun n U hn => ⟨(h0.2.2.2.2 n U hn).1, ?_⟩⟩,
    M.ev_toFun, p1fc_model_solutions M⟩
  intro P hP α hα
  exact p1fm_model_value M h hn hP hα

end P1fbModel

/-- **`Z_F` is open among all stable maps, for the topology defined by the charts**: `[α] ↦ [α]` is an
open embedding `ι` of `|Z_F|` into the set of the isomorphism classes of all stable maps of class
`(3, δ₀)`, of arithmetic genus `0` and class `[ℙ¹]`, with three marked points, and its range
contains all solutions.  The topology of that set is defined by the charts of the four kinds of all
families on the three chosen centre charts with radii below a chosen system (`GWMemoir.P1Zf11`).
Classes on no such chart are isolated points of it; it is not the natural topology of the memoir
there. -/
def P1feOpen (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi) (F : P1FinFam) :
    Prop :=
  ∀ T : (p1g2UC F.D).TransitionData,
    ∃ ι : (p1g2Cat F.D).OrbitSpace → p1wtT.P1zfM δ hδ (p1wtT.p1zfRho δ hδ),
      @Topology.IsOpenEmbedding _ _ ((basicOf _ T).natTop (p1g2_hasClassUniformizers F.D))
        (p1wtT.p1zfTop δ hδ (p1wtT.p1zfRho δ hδ)) ι ∧
      (∀ α : (p1g2Cat F.D).Obj, ∃ a : p1wtT.P1zfMap δ hδ, HEq a.1 α.1 ∧
        ι ((p1g2Cat F.D).π α) = p1wtT.p1zfCl δ hδ (p1wtT.p1zfRho δ hδ) a) ∧
      p1wtT.p1zfSol δ hδ (p1wtT.p1zfRho δ hδ) ⊆ Set.range ι

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: `Ψ(α₁, α₂, α₃) = ∫α₁ · ∫α₂ · ∫α₃`** (p. 9), for
every strictly increasing sequence of weights `0 < δ₀ < δ₁ < … < 2π`.

There is a strong polyfold bundle `W → Z` over stable maps of class `(3, δ₀)`, all of whose nodal
charts have the weights `δ`, with a natural orientation `h` of `∂̄_J`, such that

1. every object of `Z` is a stable map of arithmetic genus `0`, with three marked points, of the
   class `[ℙ¹]`, and `|Z|` is open in the set of all of these for the topology of `P1feOpen`;
2. the points and the linear fibres of `W` are those of the bundle of the `(0,1)`-forms of class
   `(2, δ₀)`: its transitions are the pull-back of forms, its points are the classes `[α, ξ]`, and
   the section is `[α] ↦ [α, ∂̄_J α]`; the forms are continuous off the nodal points and have the
   value `0` there;
3. the conclusion of Theorem 1.12 holds for the standard structure `jStd` (`P1fbModel.StdConcl`);
4. it holds for every smooth almost complex structure `J` on `S²` compatible with `ω`, for the
   objects `ψ ∘ u`, with `ψ : (S², jStd) → (S², J)` any biholomorphic map (`P1fbModel.JConcl`), and
   such maps `ψ` exist.  Items 1 and 2 are stated for `jStd` only.

Readings.  `Z` consists of the stable maps in the images of finitely many charts, not of all stable
maps of the class.  The bundle of item 2 is compared as a set with real linear fibres, not in its
topology or sc-structure.  For `J` the space, the bundle and the orientation are those for `jStd`
read through `ψ` and `dψ`; `∂̄_J(ψ ∘ u) = dψ ∘ ∂̄u` is proved in `GWMemoir.P1Jc5`.  The value is a
product of integrals for each triple of forms (`GWMemoir.P1Frm7` for the dependence on the
cohomology classes, linearity and symmetry); the class `γ^*(PD τ)` of the memoir does not occur, since
`M̄_{0,3}` is a point.  `ω` is one fixed area form of `S²`. -/
theorem memoir_theorem_1_12_p1_general (δ : ℕ → ℝ)
    (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi) :
    ∃ (M : P1fbModel) (h : M.Oriented),
      (M.F.D.CT.δ = δ ∧ M.F.NF.C.δ = δ ∧ M.F.D.CC₀.δ = δ ∧ M.F.D.d = δ 0) ∧
      (∀ α : (p1g2Cat M.F.D).Obj, α.1.dom.arithGenus = 0 ∧ P1soClass α.1.dom α.1.u) ∧
      P1feOpen δ hδ M.F ∧
      (P1WiForms M ∧ P1WiMemoir M) ∧
      M.StdConcl h ∧
      ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
        Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J, M.JConcl U ((p1jc_tame_iff J).2 hJ) h := by
  obtain ⟨M, hM, h, h1, h2, h3, h4⟩ := p1wtT.p1wi_exists_model_of δ hδ
    (p1wtT.P1faSmall.and δ hδ (p1wtT.p1bvg_small_hemi δ hδ)
      (p1wtT.P1faSmall.and δ hδ (p1wtT.p1zf_small_class δ hδ) (p1wtT.p1zf_family_open δ hδ)))
    p1faOne
  refine ⟨M, h, ⟨hM.δ_eq, hM.CN_δ, hM.CC_δ, hM.d_eq⟩, fun α => ?_, h4, ⟨h1, p1wi_bundle h1 h2⟩,
    M.std_concl h, fun J hJ => ⟨p1jc_exists_unif J, fun U => M.jc_main U _ h⟩⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 α.2
  exact h3 i α.1 hi

end GWMemoir
