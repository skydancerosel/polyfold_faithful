import GWMemoir.P1Zb10
import GWMemoir.P1Zf14

/-!
# The bundle charts over the polyfold of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 1.10 and
Proposition 3.39 (p. 98), for two families `X`, `Y` of charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1zbUΨ`, `p1zbUSZ`: the charts of `X` and of `Y` as local uniformizers of the polyfold `Z_{X,Y}`
  (`GWMemoir.P1Zf13`), and its polyfold construction; `p1zbU_hcov`, `p1zbU_hG`, `p1zbU_memS`;
* `p1zbNd X H`: the bundle data on the charts of `X`;
* `p1zbLiftB`: bundle data over a chart, on a larger category of stable maps;
* **`p1zbUD`**, **`p1zbUG`**: the bundle data and the section `∂̄_J` on the charts of `Z_{X,Y}`:
  on a chart of `X` they are those of `X`, on a chart of `Y` those of `Y`;
* **`p1zbUT`**: the bundle transitions, the pull-back of `(0,1)`-forms, for all pairs of charts of
  `X` and `Y`; **`p1zbUT_spec`**: they are strong bundle maps and local strong bundle isomorphisms,
  and carry `∂̄_J` to `∂̄_J`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The charts as local uniformizers -/

section Charts

variable {ρ : P1zfRho} {X Y : P1zfPack} (aX : P1zfAdm ρ X.E) (aY : P1zfAdm ρ Y.E)

/-- **Second countability of `Z_{X,Y}`** (memoir Theorem 1.6). -/
theorem p1zbU_sc : Theorem_1_6_sc _ (p1zfUTD aX aY) (p1zfU_hB X Y) :=
  t4g_theorem_1_6_sc (p1zfU_hsurj X Y) (p1zfU_hSC X Y) _

/-- The GCT of `Z_{X,Y}`. -/
abbrev p1zbUGCT : GCT.{1} :=
  gwGCT (p1zfU_hB X Y) (p1zfU_theorem_3_13 aX aY) t4g_csClosed t4g_pointFinite
    (p1zfU_theorem_3_22 aX aY _) (p1zbU_sc aX aY)

/-- The polyfold construction of `Z_{X,Y}`. -/
abbrev p1zbUSZ : (p1zbUGCT aX aY).PolyfoldConstruction :=
  gwPolyfoldConstruction (p1zfU_hB X Y) (p1zfU_theorem_3_13 aX aY) t4g_csClosed t4g_pointFinite
    (p1zfU_theorem_3_22 aX aY _) (p1zbU_sc aX aY)

variable (X Y) in
/-- A point of each chart. -/
def p1zbUPt : ∀ i, (p1zfUPsi X Y i).O
  | .inl i => p1gbPt X.E i
  | .inr i => p1gbPt Y.E i

theorem p1zbU_mem (i : P1zfUIdx X Y) :
    p1zfUPsi X Y i ∈ (p1zfUUC X Y).F ((p1zfUPsi X Y i).obj (p1zbUPt X Y i)) :=
  ⟨i, rfl, _, rfl⟩

local notation "HM" => gwMetrizable (p1zfU_hB X Y) (p1zfU_theorem_3_13 aX aY) t4g_csClosed
  t4g_pointFinite (p1zfU_theorem_3_22 aX aY _) (p1zbU_sc aX aY)

/-- **The chart `i` as a local uniformizer of `Z_{X,Y}`.** -/
abbrev p1zbUΨ (i : P1zfUIdx X Y) : (p1zbUGCT aX aY).LocalUniformizer :=
  BasicConstruction.toLocalUniformizer (HM) (p1zbU_mem i)

theorem p1zbU_hcov : ∀ α : (p1zbUGCT aX aY).Obj, ∃ i x, (p1zbUΨ aX aY i).obj x = α :=
  fun α => p1zfU_exists_pt α

theorem p1zbU_hG : ∀ i, Subsingleton (p1zbUΨ aX aY i).G := p1zfU_hG X Y

theorem p1zbU_memS : ∀ i, ∃ α, p1zbUΨ aX aY i ∈ (p1zbUSZ aX aY).F α :=
  fun i => ⟨_, BasicConstruction.toLocalUniformizer_mem (HM) (p1zbU_mem i)⟩

variable (X Y) in
/-- The stable map of a point of a chart. -/
abbrev p1zbUOb (i : P1zfUIdx X Y) (x : (p1zfUPsi X Y i).O) : StableMap omS2 3 3 p1zfd :=
  ((p1zfUPsi X Y i).obj x).1

/-- Two points of charts have isomorphic stable maps iff they give the same point of `Z_{X,Y}`. -/
theorem p1zbU_rel_iff (i : P1zfUIdx X Y) (x : (p1zbUΨ aX aY i).O) (j : P1zfUIdx X Y)
    (y : (p1zbUΨ aX aY j).O) : MBRel (p1zbUΨ aX aY) i x j y ↔
      Nonempty (StableMap.Iso (p1zbUOb X Y i x) (p1zbUOb X Y j y)) := by
  unfold MBRel
  rw [GroupoidStr.π_eq_π_iff]
  exact p1zfU_iso_iff (α := (p1zfUPsi X Y i).obj x) (β := (p1zfUPsi X Y j).obj y)

end Charts

/-! ## 2. The bundle data -/

section Repack

variable {d : ℝ} {Ob S S' : Set (StableMap omS2 3 3 d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {hf : ∀ α ∈ S, ∀ β ∈ S, Finite (StableMap.Iso α β)}
  {hf' : ∀ α ∈ S', ∀ β ∈ S', Finite (StableMap.Iso α β)} (h : Ob ⊆ S) (h' : Ob ⊆ S')
  {Ψ : (gwSub Ob hfin).Uniformizer} {F : Type 1} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Bundle data over a chart** as bundle data on another category of stable maps which contains
the image of the chart: the same strong bundle, fibres and actions. -/
def p1zbLiftB (B : GwIsoBunData (t4gLiftU (hfin' := hf) h Ψ) F) :
    GwIsoBunData (t4gLiftU (hfin' := hf') h' Ψ) F where
  rep :=
    { L := B.rep.L
      isClosed_L := B.rep.isClosed_L
      act := B.rep.act
      act_one := B.rep.act_one
      act_mul := B.rep.act_mul
      act_mem := B.rep.act_mem }
  K := B.K
  topK := B.topK
  t2K := B.t2K
  paraK := B.paraK
  p := B.p
  addK := B.addK
  modK := B.modK
  B := B.B
  actK := B.actK
  p_smul := B.p_smul
  isStrongBundleMap_smul := B.isStrongBundleMap_smul
  fiber := B.fiber
  fiber_smul := B.fiber_smul

end Repack

section Data

/-- **The bundle data and the section `∂̄_J`** on the charts of the family `X`. -/
abbrev p1zbNd (X : P1zbFam) (H : P1zbIn X) : P1GBNodal X.F H.choose H.choose_spec :=
  p1bw13Nodal X.CF H.choose H.choose_spec X.hrN X.hrT X.hrC

/-- The realisation of the fibres over the charts of `X` by `(0,1)`-forms. -/
abbrev p1zbRl (X : P1zbFam) (H : P1zbIn X) :
    P1Bz7Real X.F H.choose H.choose_spec (p1gbAllB (p1zbNd X H)) (p1gbAllG (p1zbNd X H)) :=
  p1byReal X.CF H.choose H.choose_spec X.hrN X.hrT X.hrC

theorem p1zbW_eq (X : P1zbFam) (H : P1zbIn X) (i) : p1zbW X H i = p1zbOf (p1zbRl X H) i := rfl

variable {ρ : P1zfRho} {X Y : P1zbFam} (aX : P1zfAdm ρ X.F) (aY : P1zfAdm ρ Y.F)
  (HX : P1zbIn X) (HY : P1zbIn Y)

/-- The fibre spaces on the charts of `Z_{X,Y}`. -/
def p1zbUF : P1zfUIdx X.toP1zfPack Y.toP1zfPack → Type 1
  | .inl i => p1gbAllF (p1zbNd X HX) i
  | .inr i => p1gbAllF (p1zbNd Y HY) i

instance p1zbUF_nag : ∀ i, NormedAddCommGroup (p1zbUF HX HY i)
  | .inl i => inferInstanceAs (NormedAddCommGroup (p1gbAllF (p1zbNd X HX) i))
  | .inr i => inferInstanceAs (NormedAddCommGroup (p1gbAllF (p1zbNd Y HY) i))

instance p1zbUF_ns : ∀ i, NormedSpace ℝ (p1zbUF HX HY i)
  | .inl i => inferInstanceAs (NormedSpace ℝ (p1gbAllF (p1zbNd X HX) i))
  | .inr i => inferInstanceAs (NormedSpace ℝ (p1gbAllF (p1zbNd Y HY) i))

instance p1zbUF_cs : ∀ i, CompleteSpace (p1zbUF HX HY i)
  | .inl i => inferInstanceAs (CompleteSpace (p1gbAllF (p1zbNd X HX) i))
  | .inr i => inferInstanceAs (CompleteSpace (p1gbAllF (p1zbNd Y HY) i))

/-- **The bundle data on the charts of `Z_{X,Y}`**: those of `X` and of `Y`. -/
def p1zbUD : ∀ i, GwIsoBunData (p1zbUΨ aX aY i).toUniformizer (p1zbUF HX HY i)
  | .inl i => p1zbLiftB (subset_iUnion (p1g2Ob X.F) i)
      (subset_iUnion (p1zfUOb X.toP1zfPack Y.toP1zfPack) (.inl i)) (p1gbAllB (p1zbNd X HX) i)
  | .inr i => p1zbLiftB (subset_iUnion (p1g2Ob Y.F) i)
      (subset_iUnion (p1zfUOb X.toP1zfPack Y.toP1zfPack) (.inr i)) (p1gbAllB (p1zbNd Y HY) i)

/-- **The section `∂̄_J` on the charts of `Z_{X,Y}`.** -/
def p1zbUG : ∀ i x, (p1zbUD aX aY HX HY i).rep.L x
  | .inl i, x => p1gbAllG (p1zbNd X HX) i x
  | .inr i, x => p1gbAllG (p1zbNd Y HY) i x

/-- **The vector `k` represents the form `ξ`.** -/
def p1zbURep : ∀ i (k : (p1zbUD aX aY HX HY i).K),
    Form E2 (p1zbUOb X.toP1zfPack Y.toP1zfPack i ((p1zbUD aX aY HX HY i).p k)).dom → Prop
  | .inl i, k => (p1zbW X HX i).Rep k
  | .inr i, k => (p1zbW Y HY i).Rep k

/-- The bundle charts with forms of `Z_{X,Y}`. -/
abbrev p1zbUU (i : P1zfUIdx X.toP1zfPack Y.toP1zfPack) : P1zbB p1zfd :=
  p1zbU (p1zbUΨ aX aY) (p1zbUD aX aY HX HY) (p1zbUOb X.toP1zfPack Y.toP1zfPack)
    (p1zbURep aX aY HX HY) i

/-- On a chart of `X` this is the bundle chart with forms of `X`. -/
theorem p1zbUU_inl (i) : p1zbUU aX aY HX HY (.inl i) = p1zbW X HX i := rfl

theorem p1zbUU_inr (i) : p1zbUU aX aY HX HY (.inr i) = p1zbW Y HY i := rfl

theorem p1zbUU_good : ∀ i, (p1zbUU aX aY HX HY i).Good
  | .inl i => p1zbW_good HX i
  | .inr i => p1zbW_good HY i

/-- **The section represents `∂̄_J`.** -/
theorem p1zbUG_rep : ∀ i x, p1zbURep aX aY HX HY i ((p1zbUD aX aY HX HY i).lift x
      (p1zbUG aX aY HX HY i x)) ((p1zbUOb X.toP1zfPack Y.toP1zfPack i ((p1zbUD aX aY HX HY i).p
        ((p1zbUD aX aY HX HY i).lift x (p1zbUG aX aY HX HY i x)))).dbar jStd)
  | .inl i, x => (p1zb_ofSec (R := p1zbRl X HX) i x).2
  | .inr i, x => (p1zb_ofSec (R := p1zbRl Y HY) i x).2

end Data

/-! ## 3. The transitions -/

section Trans

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

/-- **All pairs of bundle charts of `Z_{X,Y}` are comparable.** -/
theorem p1zbUU_loc : ∀ i j, P1zbLoc (p1zbUU (S.adm hX) (S.adm hY) HX HY i)
    (p1zbUU (S.adm hX) (S.adm hY) HX HY j)
  | .inl i, .inl j => S.loc hX.fit HX i j
  | .inl i, .inr j => p1zb_loc_two S hX hY HX HY i j
  | .inr i, .inl j => p1zb_loc_two S hY hX HY HX i j
  | .inr i, .inr j => S.loc hY.fit HY i j

/-- **The bundle transitions on `Z_{X,Y}`**: the pull-back of `(0,1)`-forms. -/
def p1zbUT : MBCocycle (p1zbUΨ (S.adm hX) (S.adm hY)) (p1zbUD (S.adm hX) (S.adm hY) HX HY) :=
  p1zbT (p1zbU_rel_iff (S.adm hX) (S.adm hY)) (p1zbUU_good (S.adm hX) (S.adm hY) HX HY)
    (p1zbUU_loc S hX hY HX HY)

/-- **Memoir Proposition 3.39 for the charts of `X` and `Y`**: the transitions are strong bundle
maps and local strong bundle isomorphisms, and carry `∂̄_J` to `∂̄_J`. -/
theorem p1zbUT_spec : MBTrans (p1zbUT S hX hY HX HY) (p1zbUSZ (S.adm hX) (S.adm hY))
      (p1zbU_memS (S.adm hX) (S.adm hY)) ∧
    ∀ i j x y, MBRel (p1zbUΨ (S.adm hX) (S.adm hY)) i x j y →
      (p1zbUT S hX hY HX HY).T i j x y (p1zbUG (S.adm hX) (S.adm hY) HX HY i x) =
        p1zbUG (S.adm hX) (S.adm hY) HX HY j y := by
  refine ⟨p1zbT_trans _ _ _ _ _, fun i j x y h => ?_⟩
  have h' := (p1zbU_rel_iff (S.adm hX) (S.adm hY) i x j y).1 h
  exact p1zbGeo_sec (p1zbUU_good (S.adm hX) (S.adm hY) HX HY j) h' (p1zbT_geo _ _ _ h')
    (p1zbUG_rep (S.adm hX) (S.adm hY) HX HY i x) (p1zbUG_rep (S.adm hX) (S.adm hY) HX HY j y)

end Trans

end GWMemoir
