import GWMemoir.General.GoodDataWithinRadius
import GWMemoir.General.GoodFamilyOpen

/-!
# Every stable map belongs to a good uniformizing family: Proposition 3.10

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Theorem 3.8 and
Proposition 3.10: every stable map of class `(3, δ₀)` is isomorphic to a member `α_q` of a good
uniformizing family centred at a smooth stable map.

Let `α = (S, j, M, D, u)`.  If `u` is smooth, `α` is the member with `q = 0`.  Otherwise
`GWMemoir.General.exists_goodData_near_isWithinExpRadius` gives good data centred at `(S, j, M, D, u')` with
`u = exp_{u'}(η)`, and `α ≅ α_q` for `q = (0, 0, η)`.  It remains to choose the parameter set such that all
isomorphisms between members are canonical (Definition 3.6 (9), (10)).  This holds near `(0, 0)` by
Proposition 3.12, and at `(q, q)` since `u` and `u'` have the same automorphisms; there is no isomorphism
between `α_0` and `α_q`, since `u'` is smooth and `u` is not.  As the condition is open
(`GoodData.isOpen_isoCanonical`), a union of neighbourhoods of `0` and `q` can be taken.

* `GoodData.sectionPar`: the parameter `(0, 0, η)`; `GoodData.sectionIso`: the member at `(0, 0, η)` is
  `(S, j, M, D, exp_u(η))`; `GoodData.isoCanonical_sectionPar`.
* **`inGoodFamily`**: every stable map of class `(3, δ₀)` belongs to a good uniformizing family.
* **`hasClassUniformizers_goodUniformizers`** (Proposition 3.10): every class has a uniformizer;
  `hasClassUniformizers_goodUniformizers_of_ne_zero`: the statement for `m ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

/-! ## 1. The members at the parameters `(0, 0, η)` -/

section Section

variable (D : GoodData α) (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The parameter `(0, 0, η)`, `η ∈ U`. -/
def sectionPar (w : D.Eu 0) (hw : D.incE w ∈ D.U) : D.params o hβ :=
  ⟨(0, (0, w)), (D.mem_params_iff o hβ).2 ⟨D.family.zero_mem, by
      change ‖(0 : α.dom.nodes → ℂ)‖ < _
      rw [norm_zero]; exact HolAtlas.neckRadius_pos _, hw, by
      have hs : HolAtlas.SmallFor D.σ (0 : α.dom.nodes → ℂ) :=
        HolAtlas.smallFor_of_lt (by rw [norm_zero]; exact HolAtlas.neckRadius_pos _)
      exact (HolAtlas.projSec_eq_self_iff_antiGlue (hD := D.deep) (hs := hs) (hβ := hβ) α.continuous
        (D.isContSection_sec w)).2 fun x hx => absurd rfl hx⟩⟩

variable {D o hβ} (hT : SmallDiskStructure.TorusConstituents α.dom) {w : D.Eu 0} (hw : D.incE w ∈ D.U)

/-- The projection `S → S_0`, as an isomorphism onto the domain of the member at `(0, 0, η)`. -/
def sectionIso : α.dom.Iso (fam hT (D.sectionPar o hβ w hw)).dom :=
  ⟨(D.family.isoZero .exponential).1.φ, (D.family.isoZero .exponential).1.holo,
    fun _ => rfl, (D.family.isoZero .exponential).1.nodes⟩

lemma sectionIso_apply (p : α.dom.S) :
    (sectionIso (o := o) (hβ := hβ) hT hw).φ p = pr hT (D.sectionPar o hβ w hw) p := rfl

/-- **The member at `(0, 0, η)` is `(S, j, M, D, exp_u(η))`.** -/
theorem fam_u_sectionIso (p : α.dom.S) :
    (fam hT (D.sectionPar o hβ w hw)).u ((sectionIso hT hw).φ p) = expMap D.L α.u (D.sec w) p := by
  have h1 : ∀ x, (gl (D.sectionPar o hβ w hw)).toPlumbing.at' x = 0 := fun x =>
    ((gl (D.sectionPar o hβ w hw)).toPlumbing_at_eq_zero).2 rfl
  exact SmallDiskStructure.gluedMap_expMap_core (p := p) hβ (small_secOf (D.sectionPar o hβ w hw))
    fun x h => absurd (h1 x) h

variable (o hβ) in
/-- A stable map with the noded surface of `α` and the map `exp_u(η)` is isomorphic to the member at
`(0, 0, η)`. -/
def sectionStableIso (γ : StableMap om m 3 (δ 0)) (hd : γ.dom = α.dom)
    (hu : ∀ p : α.dom.S, expMap D.L α.u (D.sec w) p = γ.u (hd ▸ p)) :
    StableMap.Iso γ (fam hT (D.sectionPar o hβ w hw)) := by
  obtain ⟨X, u, h1, h2, h3, h4, h5, h6⟩ := γ
  change X = α.dom at hd
  subst hd
  exact ⟨sectionIso hT hw, fun p => (fam_u_sectionIso hT hw p).trans (hu p)⟩

/-- If `η` is invariant, the parameter `(0, 0, η)` is fixed by `G`. -/
lemma smul_sectionPar (g : StableMap.Iso α α) (h : pushSec g.φ (D.sec w) = D.sec w) :
    g • D.sectionPar o hβ w hw = D.sectionPar o hβ w hw := by
  refine Subtype.ext (D.ext_par ?_ ?_)
  · rw [smul_val, surfPar_act]
    exact D.family.act_zero (D.incl g)
  · rw [smul_val, secOf_act]; exact h

/-- **The isomorphisms of the member at `(0, 0, η)` are canonical** if `η` is invariant and every
automorphism of `(S, j, M, D)` which preserves `exp_u(η)` preserves `u`. -/
theorem isoCanonical_sectionPar [T2Space Q]
    (hinv : ∀ g : StableMap.Iso α α, pushSec g.φ (D.sec w) = D.sec w)
    (haut : ∀ F : α.dom.Iso α.dom, (∀ p, expMap D.L α.u (D.sec w) (F.φ p) =
      expMap D.L α.u (D.sec w) p) → ∀ p, α.u (F.φ p) = α.u p) :
    IsoCanonical hT (D.sectionPar o hβ w hw) (D.sectionPar o hβ w hw) := by
  intro F
  let ζ := sectionIso (o := o) (hβ := hβ) hT hw
  let f : α.dom.Iso α.dom := (ζ.trans F.φ).trans ζ.symm
  have hf : ∀ p, ζ.φ (f.φ p) = F.φ.φ (ζ.φ p) := fun p => ζ.φ.apply_symm_apply _
  let g : StableMap.Iso α α := ⟨f, haut f fun p => by
    have h1 := F.comm (ζ.φ p)
    rw [← hf] at h1
    exact (fam_u_sectionIso hT hw _).symm.trans (h1.trans (fam_u_sectionIso hT hw p))⟩
  refine ⟨g, (smul_sectionPar hw g (hinv g)).symm, fun ζ' => ?_⟩
  exact iso_eq_famIso hT g _ F (fun p _ => (hf p).symm) ζ'

end Section

/-! ## 2. The parameter set -/

/-- **A parameter set which contains `(0, 0, η)`**: let `η ∈ U` be invariant, `exp_u(η)` and `u` with the same
automorphisms, and let `exp_u(η)` not be smooth. -/
theorem exists_uniformizingDomain_sectionPar [T2Space Q] (D : GoodData α) (o : NodeOrder α.dom)
    {β : ℝ → ℝ} (hβ : IsCutoff β) (hT : SmallDiskStructure.TorusConstituents α.dom) {w : D.Eu 0}
    (hw : D.incE w ∈ D.U) (hinv : ∀ g : StableMap.Iso α α, pushSec g.φ (D.sec w) = D.sec w)
    (haut : ∀ F : α.dom.Iso α.dom, (∀ p, expMap D.L α.u (D.sec w) (F.φ p) =
      expMap D.L α.u (D.sec w) p) → ∀ p, α.u (F.φ p) = α.u p)
    (hns : ¬ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap D.L α.u (D.sec w))) :
    ∃ V : D.UniformizingDomain o hβ hT, (D.sectionPar o hβ w hw).1 ∈ V.W := by
  -- there is no isomorphism between `α` and the member at `(0, 0, η)`
  have hno : ∀ f : α.dom.Iso α.dom, ¬ ∀ p, expMap D.L α.u (D.sec w) (f.φ p) = α.u p := by
    intro f hf
    refine hns ?_
    have h1 : expMap D.L α.u (D.sec w) = fun p => α.u (f.symm.φ p) := funext fun p => by
      rw [← hf]; exact congrArg _ (f.φ.apply_symm_apply p).symm
    rw [h1]
    exact D.centre.smooth.comp f.symm.φ.contMDiff
  let q := D.sectionPar o hβ w hw
  let ζ := sectionIso (o := o) (hβ := hβ) hT hw
  have h1 : IsoCanonical hT (zeroPar D o hβ) q := fun F => by
    refine absurd (fun p => ?_) (hno (((isoZero hT).φ.trans F.φ).trans ζ.symm))
    have h2 := F.comm ((isoZero hT).φ.φ p)
    rw [(isoZero hT).comm] at h2
    rw [← h2, ← fam_u_sectionIso (o := o) (hβ := hβ) hT hw]
    exact congrArg _ (ζ.φ.apply_symm_apply _)
  have h2 : IsoCanonical hT q (zeroPar D o hβ) := fun F => by
    refine absurd (fun p => ?_) (hno (((isoZero hT).φ.trans F.symm.φ).trans ζ.symm))
    have h2 := F.symm.comm ((isoZero hT).φ.φ p)
    rw [(isoZero hT).comm] at h2
    rw [← h2, ← fam_u_sectionIso (o := o) (hβ := hβ) hT hw]
    exact congrArg _ (ζ.φ.apply_symm_apply _)
  obtain ⟨V, hV⟩ := exists_uniformizingDomain_of_compact (D := D) (o := o) (hβ := hβ) hT
    (K := {zeroPar D o hβ, q}) (toFinite _).isCompact (mem_insert _ _)
    (fun g q' hq' => by
      rcases hq' with rfl | rfl
      · rw [smul_zeroPar]; exact mem_insert _ _
      · rw [smul_sectionPar hw g (hinv g)]; exact mem_insert_of_mem _ rfl)
    (fun a ha b hb => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact isoCanonical_zeroPar hT
      · exact h1
      · exact h2
      · exact isoCanonical_sectionPar hT hw hinv haut)
  exact ⟨V, hV _ (mem_insert_of_mem _ rfl)⟩

end GoodData

/-! ## 3. Every stable map -/

/-- A stable map which is isomorphic to a member over the parameter set belongs to the family. -/
lemma inGoodFamily_of_mem {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
    {hT : SmallDiskStructure.TorusConstituents α.dom} (hR : D.IsWithinExpRadius) (V : D.UniformizingDomain o hβ hT)
    {γ : StableMap om m 3 (δ 0)} {q : D.params o hβ} (F : StableMap.Iso γ (GoodData.fam hT q))
    (hq : q.1 ∈ V.W) : InGoodFamily γ :=
  ⟨α, D, hR, o, β, hβ, hT, V, ULift.up ⟨q.1, q.2, hq⟩, ⟨F⟩⟩

/-- **Every stable map of class `(3, δ₀)` belongs to a good uniformizing family** (Theorem 3.8 and
Proposition 3.10), for a closed symplectic manifold `Q` and `0 < δ₀ < δ₁ < ⋯ < 2π`.  The hypothesis
`h213` is the memoir's Theorem 2.13 for unordered marked points; `hT` concerns only the case `m = 0`
(`SmallDiskStructure.torusConstituents_of_ne_zero`). -/
theorem inGoodFamily [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (γ : StableMap om m 3 (δ 0)) (hT : SmallDiskStructure.TorusConstituents γ.dom) :
    InGoodFamily γ := by
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  by_cases hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u
  · obtain ⟨D₀, -⟩ := exists_goodData_of_stab (prop_2_7 Unit) h213 γ hs h0 hmono hlt hA
    obtain ⟨U', a1, a2, a3, a4, hR⟩ := D₀.exists_restrict_zero_isWithinExpRadius
    let D := D₀.restrict U' a1 a2 a3 a4
    obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := isCutoff_stdCutoff) (hT := hT)
    exact ⟨γ, D, hR, o, _, isCutoff_stdCutoff, hT, V, GoodData.centrePt V, ⟨GoodData.isoZero hT⟩⟩
  · obtain ⟨v, h, D, t, hR, -, htU, he, hinv, htan, haut⟩ :=
      exists_goodData_near_isWithinExpRadius h213 γ h0 hmono hlt hA
    obtain ⟨w, rfl⟩ := D.exists_sec_eq htan
    have he' : expMap D.L v (D.sec w) = γ.u := he
    have hinv' : ∀ g : StableMap.Iso (replaceMap γ v h) (replaceMap γ v h),
        pushSec g.φ (D.sec w) = D.sec w := fun g =>
      (D.centre.push_eq_iff D.centre g.φ g.comm _ _).1 (hinv g)
    obtain ⟨V, hV⟩ := D.exists_uniformizingDomain_sectionPar o isCutoff_stdCutoff hT htU hinv'
      (fun F hF => (haut F).2 fun p => by
        have h1 := hF p
        change expMap D.L v (D.sec w) (F.φ p) = expMap D.L v (D.sec w) p at h1
        rwa [he'] at h1)
      (by change ¬ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap D.L v (D.sec w)); rwa [he'])
    have e1 : ∀ p, expMap D.L (replaceMap γ v h).u (D.sec w) p = γ.u p := fun p => congrFun he' p
    have e2 : γ.dom = (replaceMap γ v h).dom := rfl
    have F := GoodData.sectionStableIso (D := D) (w := w) o isCutoff_stdCutoff hT htU γ e2 e1
    have r1 := inGoodFamily_of_mem hR V F
    exact r1 hV

/-- **Proposition 3.10**: every class of stable maps has a uniformizer, among the good uniformizing
families. -/
theorem hasClassUniformizers_goodUniformizers [CompactSpace Q] [T2Space Q]
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi)
    (hT : ∀ γ : StableMap om m 3 (δ 0), SmallDiskStructure.TorusConstituents γ.dom) :
    (goodUniformizers om m δ).HasClassUniformizers :=
  hasClassUniformizers_iff.2 fun γ => inGoodFamily h213 h0 hmono hlt γ (hT γ)

/-- **Proposition 3.10 for `m ≠ 0`.** -/
theorem hasClassUniformizers_goodUniformizers_of_ne_zero [CompactSpace Q] [T2Space Q]
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) (hm : m ≠ 0) :
    (goodUniformizers om m δ).HasClassUniformizers :=
  hasClassUniformizers_goodUniformizers h213 h0 hmono hlt fun γ =>
    SmallDiskStructure.torusConstituents_of_ne_zero _ hm

end GWMemoir.General
