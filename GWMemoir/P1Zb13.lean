import GWMemoir.P1Zb12

/-!
# The strong bundle `W_{X,Y} → Z_{X,Y}` of two families, with its section and evaluations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8, 1.10, 1.11
and Proposition 3.39 (p. 98), for two families `X`, `Y` of charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1zbTr X H`: transitions on the bundle of `X` which are the pull-back of `(0,1)`-forms;
  `P1zbTr.bundle`, `P1zbTr.dbar`, `P1zbTr.ev`: the strong bundle `W_X → Z_X`, its section `∂̄_J`
  and the evaluation maps;
* **`p1zbUBundle`**, **`p1zbUDbar`**, **`p1zbUEv`**: the strong bundle `W_{X,Y} → Z_{X,Y}`, the
  sc-Fredholm section `∂̄_J` and the evaluation maps;
* **`p1zbUT_inl`**, **`p1zbUT_inr`**: on the charts of `X` and of `Y` the transitions of `W_{X,Y}`
  are those of `W_X` and of `W_Y`;
* `p1zbJL`, `p1zbJR`: the inclusions `|W_X| → |W_{X,Y}|`, `|W_Y| → |W_{X,Y}|`;
  **`p1zbJL_isOpenEmbedding`**, `p1zbJL_proj`, **`p1zbJL_dbar`**: they are open embeddings over
  `|Z_X| → |Z_{X,Y}|`, `|Z_Y| → |Z_{X,Y}|`, and carry `∂̄_J` to `∂̄_J`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. One family -/

/-- **Transitions of the bundle of `(0,1)`-forms** on the charts of the family `X`: strong bundle
transitions for `∂̄_J` which are the pull-back of forms along the isomorphisms of stable maps. -/
structure P1zbTr (X : P1zbFam) (H : P1zbIn X) where
  T : MBCocycle (p1gbΨ X.F H.choose H.choose_spec) (p1gbAllB (p1zbNd X H))
  spec : P1ordTrans X.F H.choose H.choose_spec (p1gbAllB (p1zbNd X H)) (p1gbAllG (p1zbNd X H)) T
  geo : ∀ i j x y, (p1zbRl X H).Geo x y (T.T i j x y)

namespace P1zbTr

variable {X : P1zbFam} {H : P1zbIn X} (τ : P1zbTr X H)

/-- The strong bundle `W_X → Z_X`. -/
abbrev bundle := gwBundle (p1g2TF X.F) (p1g2LF X.F)
  (p1ordT.p1gbFb X.F H.choose H.choose_spec τ.T τ.spec)
  (p1ordT.p1gb_proposition_3_39 X.F H.choose H.choose_spec τ.T τ.spec)
  (p1ordT.p1gbCover X.F H.choose H.choose_spec τ.T τ.spec)

/-- The points of `Z_X`. -/
abbrev ZPt (_ : P1zbTr X H) : Type 1 :=
  (p1g2GCT X.F H.choose H.choose_spec).toGroupoidStr.OrbitSpace

/-- The points of `W_X`. -/
abbrev WPt : Type 1 := (mbMu (p1gb_hcov X.F H.choose H.choose_spec) τ.T).groupoid.OrbitSpace

/-- The topology of `|W_X|`. -/
@[reducible] def topW : TopologicalSpace τ.WPt :=
  mbTopE (p1gb_hcov X.F H.choose H.choose_spec) τ.T

/-- **The sc-Fredholm section `∂̄_J` of `W_X → Z_X`.** -/
abbrev dbar : FredholmSection τ.bundle :=
  dbarSection (p1g2TF X.F) (p1g2LF X.F) _ _ _ _ _
    (p1ordT.p1gb_crProps X.F H.choose H.choose_spec τ.T τ.spec (p1gbAll_chartCR (p1zbNd X H)) 2
      X.F.d)

/-- The map `|Z_X| → |W_X|` of the section `∂̄_J`. -/
abbrev sec := ScSection.toFun τ.dbar.1

/-- **The evaluation maps `Z_X → (S²)³`.** -/
abbrev ev : ScMap τ.bundle.polyfold (powClass E2 S2 3) :=
  gwEv (p1inp_evaluation X.F H.choose H.choose_spec) _

theorem dbar_toFun : ScSection.toFun τ.dbar.1 =
    p1zbSec (p1gb_hcov X.F H.choose H.choose_spec) τ.T (p1gbAllG (p1zbNd X H)) τ.spec.2 :=
  p1zb_dbar_toFun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem sec_eq (z : τ.ZPt) : (show τ.WPt from
    p1zbSec (p1gb_hcov X.F H.choose H.choose_spec) τ.T (p1gbAllG (p1zbNd X H)) τ.spec.2 z) =
      τ.sec z := (congrFun τ.dbar_toFun z).symm

end P1zbTr

/-! ## 2. The bundle over `Z_{X,Y}` -/

section Union

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

local notation "aX" => P1zbSys.adm S hX
local notation "aY" => P1zbSys.adm S hY
local notation "UD" => p1zbUD (aX) (aY) HX HY
local notation "UG" => p1zbUG (aX) (aY) HX HY
local notation "UΨ" => p1zbUΨ (aX) (aY)
local notation "UT" => p1zbUT S hX hY HX HY
local notation "HC" => p1zbU_hcov (aX) (aY)
local notation "HG" => p1zbU_hG (aX) (aY)
local notation "HS" => p1zbU_memS (aX) (aY)
local notation "SP" => p1zbUT_spec S hX hY HX HY

variable (X Y) in
/-- The label of the objects of `Z_{X,Y}` by stable maps. -/
abbrev p1zbULb : StableMapLabel omS2 3 3 p1zfd (p1zfUcat X.toP1zfPack Y.toP1zfPack) :=
  subLabel (⋃ i, p1zfUOb X.toP1zfPack Y.toP1zfPack i) (t4gOb_finite _ (p1zfU_haut _ _))

theorem p1zbU_h47 : ∀ i, Prop_4_7_section (UD i).B fun z => (UD i).lift z (UG i z)
  | .inl i => (p1gbAll_chartCR (p1zbNd X HX)).h47 i
  | .inr i => (p1gbAll_chartCR (p1zbNd Y HY)).h47 i

theorem p1zbU_hch : ∀ i, ∀ x ∈ (UΨ i).P.smoothSet,
    ChartProps (B := (UD i).B) (fun z => (UD i).lift z (UG i z)) x
  | .inl i => (p1gbAll_chartCR (p1zbNd X HX)).hch i
  | .inr i => (p1gbAll_chartCR (p1zbNd Y HY)).hch i

theorem p1zbU_hz0 : ∀ i x, (((p1zbULb X Y)).obj ((UΨ i).obj x)).dbar jStd = 0 → UG i x = 0
  | .inl i => (p1gbAll_chartCR (p1zbNd X HX)).hz0 i
  | .inr i => (p1gbAll_chartCR (p1zbNd Y HY)).hz0 i

theorem p1zbU_hz1 : ∀ i x, UG i x = 0 →
    IsContForm (((p1zbULb X Y)).obj ((UΨ i).obj x)).u
      (((p1zbULb X Y).obj ((UΨ i).obj x)).dbar jStd) →
    ((p1zbULb X Y).obj ((UΨ i).obj x)).dbar jStd = 0
  | .inl i => (p1gbAll_chartCR (p1zbNd X HX)).hz1 i
  | .inr i => (p1gbAll_chartCR (p1zbNd Y HY)).hz1 i

theorem p1zbU_TF (X Y : P1zfPack) : ∀ (α : (p1zfUcat X Y).Obj), ∀ Ψ ∈ (p1zfUUC X Y).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := t4g_tangentFaithful (p1zfU_hG X Y)

theorem p1zbU_LF (X Y : P1zfPack) : ∀ (α : (p1zfUcat X Y).Obj), ∀ Ψ ∈ (p1zfUUC X Y).F α,
    IsLocallyFaithful Ψ := t4g_locallyFaithful (p1zfU_hG X Y)

/-- The strong bundle uniformizer construction over the charts of `X` and `Y`. -/
abbrev p1zbUFb := mbFb (HC) (UT) (HG) (p1zbUSZ (aX) (aY)) (HS) (SP).1

/-- **Memoir Proposition 3.39 for all charts of `X` and `Y`.** -/
theorem p1zbU_3_39 : Proposition_3_39 (p1zbUFb S hX hY HX HY) :=
  mb_proposition_3_39 (HC) (UT) (HG) (p1zbUSZ (aX) (aY)) (HS) (SP).1

/-- The covering family of all charts of `X` and `Y`. -/
abbrev p1zbUCover := mbCover (HC) (UT) (HG) (p1zbUSZ (aX) (aY)) (HS) (SP).1

/-- **The strong bundle `W_{X,Y} → Z_{X,Y}`** (memoir Theorem 1.10). -/
abbrev p1zbUBundle := gwBundle (p1zbU_TF X.toP1zfPack Y.toP1zfPack)
  (p1zbU_LF X.toP1zfPack Y.toP1zfPack) (p1zbUFb S hX hY HX HY) (p1zbU_3_39 S hX hY HX HY)
  (p1zbUCover S hX hY HX HY)

/-- The fibre representation. -/
abbrev p1zbUFibRep := mbFibRep (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
  (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd

theorem p1zbU_crProps : CRProps (p1zbUFb S hX hY HX HY) (p1zbU_3_39 S hX hY HX HY)
    (p1zbUFibRep S hX hY HX HY) (mbFibRep_dbarInDom _ _ _ _ _ _ _ _ _ _ _ _)
    (p1zbUCover S hX hY HX HY) :=
  mb_crProps (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2 (p1zbU_hz0 S hX hY HX HY)
    (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_h47 S hX hY HX HY) (p1zbU_hch S hX hY HX HY)

/-- **The sc-Fredholm section `∂̄_J` of `W_{X,Y} → Z_{X,Y}`** (memoir Theorem 1.11). -/
abbrev p1zbUDbar : FredholmSection (p1zbUBundle S hX hY HX HY) :=
  dbarSection (p1zbU_TF X.toP1zfPack Y.toP1zfPack) (p1zbU_LF X.toP1zfPack Y.toP1zfPack) _ _ _ _ _
    (p1zbU_crProps S hX hY HX HY)

/-- **The evaluation maps `Z_{X,Y} → (S²)³`** (memoir Theorem 1.8). -/
abbrev p1zbUEv : ScMap (p1zbUBundle S hX hY HX HY).polyfold (powClass E2 S2 3) :=
  gwEv (p1zfU_evaluation (aX) (aY)) _

/-- The map `|Z_{X,Y}| → |W_{X,Y}|` of the section `∂̄_J`. -/
abbrev p1zbUSec := ScSection.toFun (p1zbUDbar S hX hY HX HY).1

theorem p1zbUDbar_toFun : ScSection.toFun (p1zbUDbar S hX hY HX HY).1 =
    p1zbSec (HC) (UT) (UG) (SP).2 :=
  p1zb_dbar_toFun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The points of `W_{X,Y}`. -/
abbrev p1zbUWPt : Type 1 := (mbMu (HC) (UT)).groupoid.OrbitSpace

/-- The topology of `|W_{X,Y}|`. -/
@[reducible] def p1zbUTopW : TopologicalSpace (p1zbUWPt S hX hY HX HY) := mbTopE (HC) (UT)

theorem p1zbUSec_eq (z) : (show p1zbUWPt S hX hY HX HY from p1zbSec (HC) (UT) (UG) (SP).2 z) =
    p1zbUSec S hX hY HX HY z := (congrFun (p1zbUDbar_toFun S hX hY HX HY) z).symm

/-! ## 3. The transitions of `W_X` and `W_Y` -/

theorem p1zb_geo_of {X : P1zbFam} {H : P1zbIn X} {i j}
    {x : (p1gbΨ X.F H.choose H.choose_spec i).O} {y : (p1gbΨ X.F H.choose H.choose_spec j).O}
    {t : (p1gbAllB (p1zbNd X H) i).rep.L x →L[ℝ] (p1gbAllB (p1zbNd X H) j).rep.L y}
    (h : (p1zbRl X H).Geo x y t) (k : (p1gbAllB (p1zbNd X H) i).K)
    (hk : (p1gbAllB (p1zbNd X H) i).p k = x) (k' : (p1gbAllB (p1zbNd X H) j).K)
    (hk' : (p1gbAllB (p1zbNd X H) j).p k' = y)
    (e : (p1gbAllB (p1zbNd X H) j).fiber y ⟨k', hk'⟩ =
      t ((p1gbAllB (p1zbNd X H) i).fiber x ⟨k, hk⟩))
    (f : ((p1zbW X H i).ob ((p1zbW X H i).p k)).Iso ((p1zbW X H j).ob ((p1zbW X H j).p k')))
    (ξ) (hξ : (p1zbW X H i).Rep k ξ) :
    (p1zbW X H j).Rep k' (f.symm.φ.pullbackForm ξ) := by
  subst hk hk'
  have h1 := h f _ ξ hξ
  rw [← e] at h1
  exact h1

variable {HX HY} (τX : P1zbTr X HX) (τY : P1zbTr Y HY)

/-- **On the charts of `X` the transitions of `W_{X,Y}` are those of `W_X`.** -/
theorem p1zbUT_inl (i j x y) (h : MBRel (p1gbΨ X.F HX.choose HX.choose_spec) i x j y) :
    (UT).T (.inl i) (.inl j) x y = τX.T.T i j x y := by
  have h' := (p1bt_rel_iff x y).1 h
  exact p1zbGeo_unique (p1zbUU_good (aX) (aY) HX HY (.inl i)) (p1zbUU_good (aX) (aY) HX HY (.inl j))
    h' (p1zbT_geo _ _ _ h') (p1zb_geo_of (τX.geo i j x y))

/-- **On the charts of `Y` the transitions of `W_{X,Y}` are those of `W_Y`.** -/
theorem p1zbUT_inr (i j x y) (h : MBRel (p1gbΨ Y.F HY.choose HY.choose_spec) i x j y) :
    (UT).T (.inr i) (.inr j) x y = τY.T.T i j x y := by
  have h' := (p1bt_rel_iff x y).1 h
  exact p1zbGeo_unique (p1zbUU_good (aX) (aY) HX HY (.inr i)) (p1zbUU_good (aX) (aY) HX HY (.inr j))
    h' (p1zbT_geo _ _ _ h') (p1zb_geo_of (τY.geo i j x y))

theorem p1zbGl_inl : P1zbGl (p1gb_hcov X.F HX.choose HX.choose_spec) (HC) τX.T (UT) (e := .inl)
    fun i => Homeomorph.refl (p1gbAllB (p1zbNd X HX) i).K := by
  refine p1zbGl_of fun i j k k' => ?_
  have hr := (p1bt_rel_iff (In := HX.choose) (h322 := HX.choose_spec)
    ((p1gbAllB (p1zbNd X HX) i).p k) ((p1gbAllB (p1zbNd X HX) j).p k')).trans
      (p1zbU_rel_iff (aX) (aY) (.inl i) ((p1gbAllB (p1zbNd X HX) i).p k) (.inl j)
        ((p1gbAllB (p1zbNd X HX) j).p k')).symm
  refine Iff.trans (and_congr_right fun h => ?_) (and_congr_left fun _ => hr)
  rw [← p1zbUT_inl S hX hY τX i j _ _ h]
  exact Iff.rfl

theorem p1zbGl_inr : P1zbGl (p1gb_hcov Y.F HY.choose HY.choose_spec) (HC) τY.T (UT) (e := .inr)
    fun i => Homeomorph.refl (p1gbAllB (p1zbNd Y HY) i).K := by
  refine p1zbGl_of fun i j k k' => ?_
  have hr := (p1bt_rel_iff (In := HY.choose) (h322 := HY.choose_spec)
    ((p1gbAllB (p1zbNd Y HY) i).p k) ((p1gbAllB (p1zbNd Y HY) j).p k')).trans
      (p1zbU_rel_iff (aX) (aY) (.inr i) ((p1gbAllB (p1zbNd Y HY) i).p k) (.inr j)
        ((p1gbAllB (p1zbNd Y HY) j).p k')).symm
  refine Iff.trans (and_congr_right fun h => ?_) (and_congr_left fun _ => hr)
  rw [← p1zbUT_inr S hX hY τY i j _ _ h]
  exact Iff.rfl

/-! ## 4. The inclusions -/

variable (HY) in
/-- **The inclusion `|W_X| → |W_{X,Y}|`.** -/
def p1zbJL : τX.WPt → p1zbUWPt S hX hY HX HY :=
  p1zbJ (p1gb_hcov X.F HX.choose HX.choose_spec) (HC) τX.T (UT) (e := .inl)
    fun i => Homeomorph.refl (p1gbAllB (p1zbNd X HX) i).K

variable (HX) in
/-- **The inclusion `|W_Y| → |W_{X,Y}|`.** -/
def p1zbJR : τY.WPt → p1zbUWPt S hX hY HX HY :=
  p1zbJ (p1gb_hcov Y.F HY.choose HY.choose_spec) (HC) τY.T (UT) (e := .inr)
    fun i => Homeomorph.refl (p1gbAllB (p1zbNd Y HY) i).K

/-- In the charts the inclusion is the identity: `|Ψ̄_i(k)| ↦ |Ψ̄_i(k)|`. -/
theorem p1zbJL_E (i) (k : (p1gbAllB (p1zbNd X HX) i).K) :
    p1zbJL S hX hY HY τX (mbE _ τX.T i k) = mbE (HC) (UT) (.inl i) k :=
  p1zbJ_E (p1zbGl_inl S hX hY τX) i k

theorem p1zbJR_E (i) (k : (p1gbAllB (p1zbNd Y HY) i).K) :
    p1zbJR S hX hY HX τY (mbE _ τY.T i k) = mbE (HC) (UT) (.inr i) k :=
  p1zbJ_E (p1zbGl_inr S hX hY τY) i k

/-- **`|W_X| → |W_{X,Y}|` is an open embedding.** -/
theorem p1zbJL_isOpenEmbedding : @Topology.IsOpenEmbedding _ _ τX.topW
    (p1zbUTopW S hX hY HX HY) (p1zbJL S hX hY HY τX) :=
  p1zbJ_isOpenEmbedding (p1zbGl_inl S hX hY τX) (HG) (p1zbUSZ (aX) (aY)) (HS) (SP).1

/-- **`|W_Y| → |W_{X,Y}|` is an open embedding.** -/
theorem p1zbJR_isOpenEmbedding : @Topology.IsOpenEmbedding _ _ τY.topW
    (p1zbUTopW S hX hY HX HY) (p1zbJR S hX hY HX τY) :=
  p1zbJ_isOpenEmbedding (p1zbGl_inr S hX hY τY) (HG) (p1zbUSZ (aX) (aY)) (HS) (SP).1

/-- **It covers `|Z_X| → |Z_{X,Y}|`.** -/
theorem p1zbJL_proj (z : τX.WPt) :
    (mbMu (HC) (UT)).proj.orbitMap (p1zbJL S hX hY HY τX z) =
      p1zfUL X.toP1zfPack Y.toP1zfPack ((mbMu _ τX.T).proj.orbitMap z) :=
  p1zbJ_proj (p1zbGl_inl S hX hY τX) (j := p1zfUL X.toP1zfPack Y.toP1zfPack) (fun _ _ => rfl) z

theorem p1zbJR_proj (z : τY.WPt) :
    (mbMu (HC) (UT)).proj.orbitMap (p1zbJR S hX hY HX τY z) =
      p1zfUR X.toP1zfPack Y.toP1zfPack ((mbMu _ τY.T).proj.orbitMap z) :=
  p1zbJ_proj (p1zbGl_inr S hX hY τY) (j := p1zfUR X.toP1zfPack Y.toP1zfPack) (fun _ _ => rfl) z

/-- **It carries `∂̄_J` to `∂̄_J`.** -/
theorem p1zbJL_dbar (z : τX.ZPt) :
    p1zbJL S hX hY HY τX (τX.sec z) =
      p1zbUSec S hX hY HX HY (p1zfUL X.toP1zfPack Y.toP1zfPack z) := by
  exact (congrArg (p1zbJL S hX hY HY τX) (τX.sec_eq z).symm).trans
    ((p1zbJ_sec (p1zbGl_inl S hX hY τX) (g := p1gbAllG (p1zbNd X HX)) (g' := UG)
      (hg := τX.spec.2) (hg' := (SP).2) (j := p1zfUL X.toP1zfPack Y.toP1zfPack)
      (fun _ x => x) (fun _ _ => rfl) (fun _ _ => rfl) z).trans
        (p1zbUSec_eq S hX hY HX HY _))

theorem p1zbJR_dbar (z : τY.ZPt) :
    p1zbJR S hX hY HX τY (τY.sec z) =
      p1zbUSec S hX hY HX HY (p1zfUR X.toP1zfPack Y.toP1zfPack z) := by
  exact (congrArg (p1zbJR S hX hY HX τY) (τY.sec_eq z).symm).trans
    ((p1zbJ_sec (p1zbGl_inr S hX hY τY) (g := p1gbAllG (p1zbNd Y HY)) (g' := UG)
      (hg := τY.spec.2) (hg' := (SP).2) (j := p1zfUR X.toP1zfPack Y.toP1zfPack)
      (fun _ x => x) (fun _ _ => rfl) (fun _ _ => rfl) z).trans
        (p1zbUSec_eq S hX hY HX HY _))

/-- **The evaluation maps correspond.** -/
theorem p1zbUEv_inl (z : τX.ZPt) :
    (p1zbUEv S hX hY HX HY).toFun (p1zfUL X.toP1zfPack Y.toP1zfPack z) = τX.ev.toFun z := by
  rw [toFun_gwEv, toFun_gwEv]
  obtain ⟨α, rfl⟩ := (p1g2Cat X.F).toGroupoidStr.surjective_π z
  rfl

theorem p1zbUEv_inr (z : τY.ZPt) :
    (p1zbUEv S hX hY HX HY).toFun (p1zfUR X.toP1zfPack Y.toP1zfPack z) = τY.ev.toFun z := by
  rw [toFun_gwEv, toFun_gwEv]
  obtain ⟨α, rfl⟩ := (p1g2Cat Y.F).toGroupoidStr.surjective_π z
  rfl

end Union

end GWMemoir
