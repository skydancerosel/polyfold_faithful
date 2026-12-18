import GWMemoir.P1Int4

/-!
# Gromov compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the reduction to a local cover over `(S²)³`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10: the named input `hcs : GromovCompactness …` of `memoir_theorem_1_12_p1_of_inputs`
and `memoir_theorem_1_12_p1_of_smooth`.  Unfolded, it is

  `IsCompact (dbarSection …).1.solutionSet`,

and the solution set is the image `γ(π(Z))` of the zeros `Z = p1Zeros` of the model functor
`F = ∂̄_J` in the model `X_Ψ` of the polyfold (`solutionSet_fredholmSectionOfFunctor`), with `π`
the orbit map of the model and `γ` the homeomorphism of its orbit space onto the orbit space of
`Z_{[ℙ¹],0,3}`.

## What is formalized

* `p1cm_isCompact_image_of_local`: a topological lemma.  If `B` is compact, `e : X → B` is any
  map, and every `b ∈ B` has a neighbourhood `V` and a compact `K ⊆ π(Z)` containing `π(x)` for
  every `x ∈ Z` with `e(x) ∈ V`, then `π(Z)` is compact.  No continuity of `e` is used.
* `p1cm_gromovCompactness_of_isCompact`: `GromovCompactness` from compactness of `π(Z)` in the
  orbit space of the model.
* `p1cmEv`: the three marked values of an object of the model as a point of `(S²)³`.
* **`p1cm_gromovCompactness_of_local`**: `GromovCompactness` from a local cover over `(S²)³`:
  every configuration `b` has a neighbourhood `V` and a compact set of classes of zeros
  containing the classes of all zeros whose marked values lie in `V`.  This is the form in
  which the explicit families of `GWMemoir.P1CptMain2` enter.

The torus analogue `t4zc_gromovCompactness` (`GWMemoir.Torus4ZC2`) writes the solution set as a
finite union of continuous images of compact parameter sets in fixed charts.  For `ℙ¹` the
parameter sets are local in `(S²)³` (the anchors of the charts at `D₁₂₃` and at the corners are
chosen away from the common value), which is why the cover is stated locally.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

/-! ## 1. A compactness lemma -/

/-- **Compactness from a local cover over a compact base**: if `B` is compact and every `b ∈ B`
has a neighbourhood `V` and a compact `K ⊆ π(Z)` with `π(x) ∈ K` for every `x ∈ Z` with
`e(x) ∈ V`, then `π(Z)` is compact (a finite union of the `K`). -/
theorem p1cm_isCompact_image_of_local {X Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    [CompactSpace B] (Z : Set X) (π : X → Y) (e : X → B)
    (h : ∀ b : B, ∃ V ∈ 𝓝 b, ∃ K : Set Y, IsCompact K ∧ K ⊆ π '' Z ∧
      ∀ x ∈ Z, e x ∈ V → π x ∈ K) :
    IsCompact (π '' Z) := by
  choose V hV K hK hKZ hcov using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V (fun b _ => hV b)
  have heq : π '' Z = ⋃ b ∈ t, K b := by
    refine subset_antisymm ?_ (iUnion₂_subset fun b _ => hKZ b)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (e x)))
    exact mem_biUnion hb (hcov b x hx hb')
  rw [heq]
  exact t.isCompact_biUnion fun b _ => hK b

/-! ## 2. Gromov compactness on the model -/

section GW

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ C}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

variable (hTF hLF Fb h339 L ιV hd c)

/-- **The marked values of an object of the model** as a point `(ev₁, ev₂, ev₃)` of `(S²)³`. -/
def p1cmEv (x : (gwStructure hTF hLF Fb h339 c).A.Obj) : S2 × S2 × S2 :=
  ((p1EvF hTF hLF Fb h339 L c x).down 0, (p1EvF hTF hLF Fb h339 L c x).down 1,
    (p1EvF hTF hLF Fb h339 L c x).down 2)

variable {hTF hLF Fb h339 L ιV hd c}

/-- **Gromov compactness from compactness of the classes of the zeros in the model**: the
solution set is `γ(π(Z))` (`solutionSet_fredholmSectionOfFunctor`) and `γ` is continuous. -/
theorem p1cm_gromovCompactness_of_isCompact (h : CRProps Fb h339 ιV hd c)
    (hK : IsCompact ((gwStructure hTF hLF Fb h339 c).A.X.π ''
      p1Zeros hTF hLF Fb h339 L ιV hd c)) :
    GromovCompactness hTF hLF Fb h339 ιV hd c h := by
  change IsCompact (dbarSection hTF hLF Fb h339 ιV hd c h).1.solutionSet
  have h' := solutionSet_fredholmSectionOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
    (dbarFunctor_mem_fredholm h)
  have he : (dbarSection hTF hLF Fb h339 ιV hd c h).1.solutionSet =
      (gwStructure hTF hLF Fb h339 c).γ ''
        ((gwStructure hTF hLF Fb h339 c).A.X.π '' p1Zeros hTF hLF Fb h339 L ιV hd c) := by
    rw [image_image]; exact h'
  rw [he]
  exact hK.image (gwStructure hTF hLF Fb h339 c).γ.continuous

/-- **Gromov compactness from a local cover over `(S²)³`** (`p1cm_gromovCompactness_of_local`):
if every configuration `b ∈ (S²)³` has a neighbourhood `V` and a compact set `K` of classes of
zeros of `∂̄_J` in the orbit space of the model such that every zero `x` with marked values in
`V` has its class in `K`, then the solution set of `∂̄_J` is compact. -/
theorem p1cm_gromovCompactness_of_local (h : CRProps Fb h339 ιV hd c)
    (hloc : ∀ b : S2 × S2 × S2, ∃ W ∈ 𝓝 b,
      ∃ K : Set (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace, IsCompact K ∧
        K ⊆ (gwStructure hTF hLF Fb h339 c).A.X.π '' p1Zeros hTF hLF Fb h339 L ιV hd c ∧
        ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c, p1cmEv hTF hLF Fb h339 L c x ∈ W →
          (gwStructure hTF hLF Fb h339 c).A.X.π x ∈ K) :
    GromovCompactness hTF hLF Fb h339 ιV hd c h :=
  p1cm_gromovCompactness_of_isCompact h
    (p1cm_isCompact_image_of_local _ _ (p1cmEv hTF hLF Fb h339 L c) hloc)

end GW

end GWMemoir
