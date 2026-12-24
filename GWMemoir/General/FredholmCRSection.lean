import GWMemoir.General.FredholmCRSectionSmoothPoints
import GWMemoir.General.EvaluationMaps
import GWMemoir.G2D9

/-!
# The Cauchy–Riemann section is an sc-Fredholm section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8), Theorem 4.6 (p. 101) and
Propositions 4.7–4.25 (pp. 102–122); Hofer, Wysocki, Zehnder, *Polyfold and Fredholm Theory* (2021),
Definitions 3.1.16, 3.6.4, 16.6.1 and Theorem 16.6.6.

Let `W → Z` be the strong polyfold bundle over the space of stable maps given by lifted families which meet every
isomorphism class.  In the coordinates of a lifted family the Cauchy–Riemann section is `q ↦ (q, f̂(q))`, where
`Ξ(q, f̂(q)) = ∂̄_J(α_q)`.  The values in two families correspond to each other under the transitions, since
`∂̄_J(w' ∘ Φ) = ∂̄_J(w') ∘ TΦ`.  Hence they define a section of `W → Z`.  With Propositions 4.7, 4.23 and 4.25 for `f̂` it
is an sc-Fredholm section.

## Main results

* `pullbackForm_stableCR`: `∂̄_J` is natural under isomorphisms of stable maps.
* `LiftedChart.crVal_eq_zero_iff`: `f̂(q) = 0` if and only if `∂̄_J(α_q) = 0` off the nodal points.
* **`UniformizingDomain.mem_smoothSet_of_stableCR`** (Theorem 4.6, regularity): if `∂̄_J(α_q)` is of the class
  `(3 + n, δ_{n+1})` whenever `α_q` is of the class `(3 + n, δ_n)`, then `q` is smooth;
  **`UniformizingDomain.mem_smoothSet_of_stableCR_eq_zero`**: the solutions are smooth.
* **`liftedSec`**: the values `f̂(q)` form a section over the category of stable maps.
* **`lifted_crProps`**: Propositions 4.7, 4.23 and 4.25 for the section of `W → Z`.
* **`lifted_theorem_4_6`**: `∂̄_J` is an sc-Fredholm section of `W → Z`; its solution set consists of the classes of the
  stable maps with `∂̄_J w = 0` off the nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-! ## 1. Naturality -/

section Natural

variable {k : ℕ} {d : ℝ}

/-- `∂̄_J` off the nodal points, `0` at them. -/
lemma stableCR_eq_off (α : StableMap om m k d) : stableCR J α = g2dOff α.dom (α.dbar J) := by
  funext z
  by_cases h : z ∈ nodalPts α.dom
  · rw [stableCR_node α h, g2dOff_nd _ (show g2dNd α.dom z from h)]
  · rw [stableCR_eq_dbar α h, g2dOff_of _ (show ¬ g2dNd α.dom z from h)]

/-- **`∂̄_J` is natural** under the isomorphisms of stable maps: `∂̄_J(w') ∘ TΦ = ∂̄_J(w)` for `w = w' ∘ Φ`. -/
theorem pullbackForm_stableCR {α α' : StableMap om m k d} (Φ : StableMap.Iso α α') :
    Φ.φ.pullbackForm (stableCR J α') = stableCR J α := by
  rw [stableCR_eq_off, stableCR_eq_off, g2dOff_pull, Φ.pullbackForm_dbar J]

/-- The condition `∂̄_J w = 0` off the nodal points is invariant under isomorphisms. -/
theorem stableCR_eq_zero_iff_of_iso {α α' : StableMap om m k d} (Φ : StableMap.Iso α α') :
    stableCR J α' = 0 ↔ stableCR J α = 0 := by
  have h := pullbackForm_stableCR (J := J) Φ
  have h0 : Φ.φ.pullbackForm (0 : Form E α'.dom) = 0 :=
    funext fun z => ContinuousLinearMap.zero_comp _
  exact ⟨fun h1 => by rw [← h, h1, h0],
    fun h1 => Φ.φ.pullbackForm_injective (h.trans (h1.trans h0.symm))⟩

/-- `∂̄_J` vanishes if it is `0` off the nodal points and continuous. -/
theorem dbar_eq_zero_of_stableCR {α : StableMap om m k d} (h : stableCR J α = 0)
    (hc : IsContForm α.u (α.dbar J)) : α.dbar J = 0 :=
  g2d_eq_zero_of_off α.continuous hc (by rw [← stableCR_eq_off]; exact h)

end Natural

variable [T2Space Q]

/-! ## 2. Regularity -/

namespace GoodData.UniformizingDomain

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ}
  {hβ : IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom}
  {V : D.UniformizingDomain o hβ hT} {hU : D.IsShort J}

lemma mem_levelSet_iff_range (q : V.Space) (n : ℕ) :
    q ∈ V.polyfold.levelSet n ↔ q.down.1 ∈ range (D.ParSp.toBase n) :=
  MPolyfold.mem_levelSet_iff _
    ((saUPolyR V.isScRetract ⟨0, V.zero_mem_dom⟩).isChart_of_mem (mem_singleton _)) (mem_univ _)

lemma mem_smoothSet_iff_smooth (q : V.Space) :
    q ∈ V.polyfold.smoothSet ↔ q.down.1 ∈ D.ParSp.smooth :=
  MPolyfold.mem_smoothSet_iff
    ((saUPolyR V.isScRetract ⟨0, V.zero_mem_dom⟩).isChart_of_mem (mem_singleton _)) (mem_univ _)

variable (hE : V.CRSectionEstimates hU)

include hE in
/-- **Theorem 4.6, regularity, one step**: if `q ∈ O` is of level `n` and the form `∂̄_J(α_q)` is of the class
`(3 + n, δ_{n+1})`, then `q` is of level `n + 1`. -/
theorem mem_range_succ_of_stableCR (q : V.Space) {n : ℕ} (hq : q.down.1 ∈ range (D.ParSp.toBase n))
    (hc : SecClass (3 + n) (δ n) α.u (D.secOf (par q).1))
    (h : stableCR J (fam hT (par q)) ∈ famFibre hT J (par q) (le_refl (n + 1)) hc) :
    q.down.1 ∈ range (D.ParSp.toBase (n + 1)) := by
  obtain ⟨w, hw⟩ := (liftFibreEquiv hT hU (par q) (le_refl (n + 1)) hc).surjective ⟨_, h⟩
  have h1 : liftForm hT (par q) w.1 = stableCR J (fam hT (par q)) := congrArg Subtype.val hw
  have h2 : w.1 = fill hβ hU q.down.1 := eq_fill_of_liftForm hT hU (par q) (mem_hatFibre_iff.1 w.2).1 h1
  obtain ⟨x, hx⟩ := hq
  have hqU : q.down.1 ∈ D.fillOpen J o hβ ∩ V.W :=
    ⟨p1bg_mem_O_U (D.fillBase J o hβ) q.down.2.1, q.down.2.2⟩
  have h3 := hE.regularizing.2 n x (by rw [ScBanach.mem_lvlSet, hx]; exact hqU)
    (by rw [hx, ← h2]; exact (mem_hatFibre_iff.1 w.2).2)
  rwa [hx] at h3

include hE in
/-- **Theorem 4.6, regularity**: a point `q ∈ O` is smooth if on every level `n` of `q` the form `∂̄_J(α_q)` is of the
class `(3 + n, δ_{n+1})`. -/
theorem mem_smoothSet_of_stableCR (q : V.Space)
    (h : ∀ (n : ℕ) (hc : SecClass (3 + n) (δ n) α.u (D.secOf (par q).1)),
      stableCR J (fam hT (par q)) ∈ famFibre hT J (par q) (le_refl (n + 1)) hc) :
    q ∈ V.polyfold.smoothSet := by
  refine (mem_smoothSet_iff_smooth q).2 (D.ParSp.mem_smooth_iff.2 ?_)
  intro n
  induction n with
  | zero => exact ⟨q.down.1, rfl⟩
  | succ n ih =>
    have hc : SecClass (3 + n) (δ n) α.u (D.secOf (par q).1) := by
      obtain ⟨x, hx⟩ := ih
      have h1 := secClass_secOf_toBase x
      rw [hx] at h1; exact h1
    exact mem_range_succ_of_stableCR hE q ih hc (h n hc)

include hE in
/-- **The solutions are smooth**: if `∂̄_J(α_q) = 0` then `q` is a smooth point of `O`. -/
theorem mem_smoothSet_of_stableCR_eq_zero (q : V.Space) (h : stableCR J (fam hT (par q)) = 0) :
    q ∈ V.polyfold.smoothSet :=
  mem_smoothSet_of_stableCR hE q fun _ _ => by rw [h]; exact Submodule.zero_mem _

/-- The map of `α_q` is of the class `(3 + n, δ_n)` for every `n` if `q` is smooth. -/
theorem mapClass_fam_of_smooth (q : V.Space) (hq : q ∈ V.polyfold.smoothSet) (n : ℕ) :
    MapClass (E := E) (3 + n) (δ n) (fam hT (par q)).u := by
  obtain ⟨x, hx⟩ := D.ParSp.mem_smooth_iff.1 ((mem_smoothSet_iff_smooth q).1 hq) n
  refine mapClass_fam hT (par q) ?_
  have h1 := secClass_secOf_toBase x
  rw [hx] at h1; exact h1

end GoodData.UniformizingDomain

/-! ## 3. The section over the category of stable maps -/

open GoodData GoodData.UniformizingDomain LiftedChart

namespace LiftedChart

/-- **The Cauchy–Riemann section in the lifted family.** -/
abbrev crVal (A : LiftedChart om m δ J) (q : A.unif.O) : A.data.rep.L q := A.V.crVal A.short q

variable {A A' : LiftedChart om m δ J}

lemma liftForm_crVal (q : A.unif.O) :
    liftForm A.hT (par (show A.V.Space from q)) (A.crVal q).1.down =
      stableCR J (fam A.hT (par (show A.V.Space from q))) :=
  liftForm_fill A.hT A.short (par (show A.V.Space from q))

/-- `f̂(q) = 0` if and only if `∂̄_J(α_q) = 0` off the nodal points. -/
theorem crVal_eq_zero_iff (q : A.unif.O) :
    A.crVal q = 0 ↔ stableCR J (fam A.hT (par (show A.V.Space from q))) = 0 := by
  rw [← liftForm_crVal]
  constructor
  · intro h
    rw [h]
    exact congrArg Subtype.val (map_zero (liftFibre A.hT A.short (par (show A.V.Space from q))))
  · intro h
    have h1 : liftFibre A.hT A.short (par (show A.V.Space from q)) (A.fibreEquiv q (A.crVal q)) = 0 :=
      Subtype.ext h
    exact (A.fibreEquiv q).map_eq_zero_iff.1
      ((liftFibre A.hT A.short (par (show A.V.Space from q))).map_eq_zero_iff.1 h1)

/-- **The transitions carry the values to each other.** -/
theorem trans_crVal (h : A.unif.Trans A'.unif) : trans h (A.crVal h.src) = A'.crVal h.tgt := by
  refine Subtype.ext (ULift.ext _ _ ?_)
  refine (eq_fibreMap A.hT A'.hT A.short A'.short (transIso h)
    (w := A.fibreEquiv h.src (A.crVal h.src)) (A'.fibreEquiv h.tgt (A'.crVal h.tgt)).2 ?_).symm
  refine Eq.trans ?_ (liftForm_crVal h.src).symm
  exact (congrArg _ (liftForm_crVal h.tgt)).trans (pullbackForm_stableCR (transIso h))

end LiftedChart

/-- **The Cauchy–Riemann section over the category of stable maps**: the values `f̂(q)` in the lifted families are
carried to each other by the transitions, and vanish exactly where `∂̄_J` does. -/
theorem liftedSec {κ : Type*} (A : κ → LiftedChart om m δ J) :
    G2cSec (Φ := fun i => (A i).unif) (D := fun i => (A i).data) (stableMapsLabel om m δ) J
      (liftedCocycle A) fun i => (A i).crVal where
  equiv _ _ h := trans_crVal h
  zero0 i q h := (crVal_eq_zero_iff q).2 (by
    rw [stableCR_eq_off]
    exact (congrArg _ h).trans (g2dOff_zero _))
  zero1 i q h hc := dbar_eq_zero_of_stableCR ((crVal_eq_zero_iff q).1 h) hc

/-! ## 4. The section of `W → Z` -/

section Main

variable {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- The section over the local uniformizers. -/
theorem liftedSecLU : G2cSec (Φ := fun i => (liftedLU hm A i).toUniformizer) (D := liftedData hm A)
    (C := (liftedGCT hm).toGroupoidalCategory) (stableMapsLabel om m δ) J (liftedT hm A)
      fun i => (A i).crVal := liftedSec A

/-- **The value of the Cauchy–Riemann section** at a stable map, in the fibre of `W`. -/
abbrev liftedCR (a : (liftedGCT hm).Obj) : (liftedBundle hm A hcov hs).V a :=
  g2cF (lifted_cov hm A hcov) (D := liftedData hm A) (fun i => (A i).crVal) a

/-- **The section is natural** under the isomorphisms of stable maps. -/
theorem liftedCR_natural (φ : (liftedGCT hm).Mor) :
    (liftedBundle hm A hcov hs).map φ (liftedCR hm A hcov hs _) = liftedCR hm A hcov hs _ :=
  g2cF_natural (lifted_cov hm A hcov) (liftedT hm A) (liftedSecLU hm A) φ

/-- **The zeros of the section** are the stable maps with `∂̄_J w = 0` off the nodal points. -/
theorem liftedCR_eq_zero_iff (a : (liftedGCT hm).Obj) :
    liftedCR hm A hcov hs a = 0 ↔ stableCR J ((stableMapsLabel om m δ).obj a) = 0 := by
  let i := g2cH (lifted_cov hm A hcov) a
  let q := g2cQ (lifted_cov hm A hcov) a
  refine (crVal_eq_zero_iff (A := A i) q).trans ?_
  let Φ : StableMap.Iso (show (stableMaps om m δ).Obj from a).1
      (fam (A i).hT (par (show (A i).V.Space from q))) :=
    morIso (g2cPsi (lifted_cov hm A hcov) a) (g2cPsi_src (lifted_cov hm A hcov) a)
      (g2cPsi_tgt (lifted_cov hm A hcov) a)
  exact stableCR_eq_zero_iff_of_iso Φ

/-- The representation of the forms `∂̄_J w` in the fibres of `W`. -/
abbrev liftedRep : FibreRepresentation om m 3 (δ 0) (stableMapsLabel om m δ)
    (liftedBundle hm A hcov hs).toBanachFunctor J 2 (δ 0) :=
  g2cFibRep (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs) (liftedSecLU hm A) 2 (δ 0)

theorem liftedRep_dbarInDom : DbarInDom (liftedRep hm A hcov hs) :=
  g2cFibRep_dbarInDom (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm)
    (liftedLU_mem hm A) (lifted_trans hm A hs) (liftedSecLU hm A) 2 (δ 0)

/-- The section given by the representation is `f̂(q)` in the lifted families. -/
theorem liftedRep_dbar (a : (liftedGCT hm).Obj) :
    (liftedRep hm A hcov hs).dbar (liftedRep_dbarInDom hm A hcov hs) a = liftedCR hm A hcov hs a :=
  g2cFibRep_dbar (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs) (liftedSecLU hm A) 2 (δ 0) a

/-- The covering family of the strong bundle uniformizers of the lifted families. -/
abbrev liftedCover : (ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
    (lifted_proposition_3_39 hm A hcov hs)).BundleCoveringFamily :=
  g2cCover (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs)

variable (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

include hest in
/-- **Propositions 4.7, 4.23 and 4.25 for the Cauchy–Riemann section** of `W → Z`: it is sc-smooth and regularizing,
and has the chart data of Proposition 4.8 at every smooth point. -/
theorem lifted_crProps : G2cCRProps (liftedBundleUniformizers hm A hcov hs)
    (lifted_proposition_3_39 hm A hcov hs) (liftedRep hm A hcov hs)
    (liftedRep_dbarInDom hm A hcov hs) (liftedCover hm A hcov hs) :=
  g2c_crProps (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs) (liftedSecLU hm A) 2 (δ 0) (fun i => prop_4_7_section (hest i))
    fun i _ hx => GoodData.UniformizingDomain.chartProps (hest i) hx

variable (hZ : (liftedConstruction hm).IsZhou) (hE : (liftedConstruction hm).IsEffective)

/-- **The Cauchy–Riemann section `∂̄_J` of `W → Z`** as an sc-Fredholm section of the strong polyfold bundle. -/
abbrev liftedCRSection : FredholmSection (g2cBundle hZ hE (liftedBundleUniformizers hm A hcov hs)
    (lifted_proposition_3_39 hm A hcov hs) (liftedCover hm A hcov hs)) :=
  g2cSection hZ hE _ _ (liftedRep hm A hcov hs) (liftedRep_dbarInDom hm A hcov hs) _
    (lifted_crProps hm A hcov hs hest)

/-- **Theorem 4.6, the Fredholm property** (Theorem 1.11): with Propositions 4.7, 4.23 and 4.25 for the filled
sections of lifted families which meet every isomorphism class, `∂̄_J` is an sc-Fredholm section of `W → Z` with tame
germs, and its solution set consists of the classes of the stable maps with `∂̄_J w = 0` off the nodal points. -/
theorem lifted_theorem_4_6 :
    ((ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
        (lifted_proposition_3_39 hm A hcov hs)).modelSEP
          (liftedCover hm A hcov hs).Ψ).B.IsScFredholmSectionTame
        (g2cDbar (liftedBundleUniformizers hm A hcov hs) (lifted_proposition_3_39 hm A hcov hs)
          (liftedRep hm A hcov hs) (liftedRep_dbarInDom hm A hcov hs) (liftedCover hm A hcov hs)) ∧
      (liftedCRSection hm A hcov hs hest hZ hE).1.solutionSet =
        (fun x => (g2cStructure hZ hE (liftedBundleUniformizers hm A hcov hs)
          (lifted_proposition_3_39 hm A hcov hs) (liftedCover hm A hcov hs)).γ
            ((g2cStructure hZ hE (liftedBundleUniformizers hm A hcov hs)
              (lifted_proposition_3_39 hm A hcov hs) (liftedCover hm A hcov hs)).A.X.π x)) ''
          {x | stableCR J ((stableMapsLabel om m δ).obj (((liftedConstruction hm).modelFunctor
            ((ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
              (lifted_proposition_3_39 hm A hcov hs)).modelBase
                (liftedCover hm A hcov hs).Ψ)).obj x)) = 0} := by
  have h := lifted_crProps hm A hcov hs hest
  refine ⟨(g2cCR_theorem_1_11 hZ hE _ _ _ _ _ h).1, ?_⟩
  refine (solutionSet_fredholmSectionOfFunctor (g2cStructure hZ hE _ _ _) rfl _
    (g2cDbar_mem_fredholm h)).trans ?_
  congr 1
  ext x
  refine (modelSection_eq_fiberZero_iff _ _ _ x).trans ?_
  exact (iff_of_eq (congrArg (· = 0) (liftedRep_dbar hm A hcov hs _))).trans
    (liftedCR_eq_zero_iff hm A hcov hs _)

end Main

end GWMemoir.General
