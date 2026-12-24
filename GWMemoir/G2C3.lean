import GWMemoir.G2C2
import GWMemoir.Torus4ZB2

/-!
# The strong bundle over a GCT covered by uniformizers with finite groups

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39) and Theorem 1.10, read through the 2021 book, Definitions 17.7.1–17.7.4, for the
data of `GWMemoir.G2C2`: local uniformizers `Ψ_i` with finite groups which meet every isomorphism
class, bundle data `D_i`, a cocycle `T` indexed by the transitions, with `G2cTrans`.

* `g2cOE i : |G_i ⋉ K_i| → |E|`: an open embedding onto `|P|⁻¹` of the footprint of `Ψ_i`
  (`g2c_isOpenEmbedding_OE`, `g2c_range_E`); `g2c_metrizableE`: `|E|` is metrizable, since the
  orbit spaces `|G_i ⋉ K_i|` are.
* **`g2cV`**: the vector bundle GCT `E → C` (Definition 17.7.1).
* **`g2cUnif i`**: the strong bundle uniformizer `Ψ̄_i : G_i ⋉ K_i → E` (Definition 17.7.2).
* **`g2cFb`**: `F̄(α) = {Ψ̄_i : Ψ_i ∈ F(α)}` (Definition 17.7.3); `g2c_transT_eq`: on the transition
  sets `t̄ = g2cTau`; **`g2c_proposition_3_39`**; `g2c_onClasses`; **`g2cCover`**, the covering
  family `{Ψ̄_i}`.
* **`g2c_theorem_1_10`**: over an effective polyfold construction with (ZHOU), `|E| → |C|` carries a
  strong polyfold bundle structure over the polyfold structure of `|C|`, independent of the
  covering family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BanachFunctor

section Bundle

variable {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer}
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)
  (hB : G2cTrans T S hmemS)

local notation "MU" => g2cMu hcov T

/-! ## 1. The vector bundle GCT -/

theorem g2c_continuous_fiber (α : C.Obj) :
    @Continuous _ _ _ (g2cTopE hcov T) fun v : (MU).V α => (MU).groupoid.π ((MU).objMk α v) := by
  let _ := g2cTopE hcov T
  refine ((g2c_continuous_E hcov T (g2cH hcov α)).comp
    ((D _).continuous_lift (g2cQ hcov α))).congr fun v => ?_
  have h := g2c_act_eq hcov T (g2cPsi hcov α) ((MU).objMk α v) (g2cPsi_src hcov α).symm
    (g2cPsi_tgt hcov α)
  have hv : g2cVal hcov T (g2cPsi hcov α) ((MU).objMk α v) (g2cPsi_src hcov α)
    (g2cPsi_tgt hcov α) = v := g2cIn_psi hcov T α v
  rw [hv] at h
  exact (congrArg (MU).groupoid.π h).symm.trans (g2c_π_act hcov T _ _ _)

theorem g2c_continuous_orbitProj :
    @Continuous _ _ (g2cTopE hcov T) _ (MU).proj.orbitMap :=
  continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2
    ((Ψ i).continuous_π_obj.comp (D i).B.continuous)

/-- Every point of `|E|` is `|Ψ̄_i(k)|` with `p k = q` for every `Ψ_i(q) ≅ P(e)`. -/
theorem g2c_exists_E (e : (MU).EObj) {i : κ} {q : (Ψ i).O}
    (hq : C.toGroupoidStr.π e.1 = C.toGroupoidStr.π ((Ψ i).obj q)) :
    ∃ k, (D i).p k = q ∧ g2cE hcov T i k = (MU).groupoid.π e := by
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 hq
  refine ⟨(D i).lift q (g2cVal hcov T φ e hs ht), (D i).p_lift _ _, ?_⟩
  exact (congrArg (MU).groupoid.π (g2c_act_eq hcov T φ e hs.symm ht)).symm.trans
    (g2c_π_act hcov T φ e hs.symm)

theorem g2c_range_E (i : κ) :
    range (g2cE hcov T i) = (MU).proj.orbitMap ⁻¹' (Ψ i).footprint := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact (Ψ i).π_obj_mem_footprint _
  · intro hz
    induction z using Quotient.inductionOn with | h e => ?_
    obtain ⟨x, hx⟩ := (Ψ i).mem_footprint_iff.1 hz
    obtain ⟨k, -, hk⟩ := g2c_exists_E hcov T e (q := x) hx.symm
    exact ⟨k, hk⟩

theorem g2c_isOpenMap_orbitProj :
    @IsOpenMap _ _ (g2cTopE hcov T) _ (MU).proj.orbitMap := by
  intro U hU
  have he : (MU).proj.orbitMap '' U = ⋃ i,
      ((fun q : (Ψ i).O => C.toGroupoidStr.π ((Ψ i).obj q)) ∘ (D i).p) ''
        (g2cE hcov T i ⁻¹' U) := by
    ext z
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      induction w using Quotient.inductionOn with | h e => ?_
      obtain ⟨i, x, hx⟩ := hcov e.1
      have hx' := (GroupoidStr.π_eq_π_iff _).2 hx
      obtain ⟨k, hk, hke⟩ := g2c_exists_E hcov T e (i := i) (q := x) hx'
      refine ⟨i, k, by rw [hke]; exact hw, ?_⟩
      change C.toGroupoidStr.π ((Ψ i).obj ((D i).p k)) = C.toGroupoidStr.π e.1
      rw [hk]
      exact hx'.symm
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨_, hk, rfl⟩
  rw [he]
  exact isOpen_iUnion fun i => ((Ψ i).isOpenMap_π_obj.comp (D i).B.isOpenMap_proj) _
    ((g2c_isOpen_iff hcov T U).1 hU i)

/-- **The map `|G_i ⋉ K_i| → |E|`**, `|k| ↦ |Ψ̄_i(k)|`. -/
def g2cOE (i : κ) : (GroupoidStr.translation (Ψ i).G (D i).K).OrbitSpace →
    (MU).groupoid.OrbitSpace :=
  Quotient.lift (g2cE hcov T i) fun k k' h => by
    obtain ⟨⟨g, k₁⟩, h1, h2⟩ := h
    change k₁ = k at h1
    subst h1
    exact (g2c_π_eq_iff_self hcov T k₁ k').2 ⟨g, h2⟩

theorem g2cOE_π (i : κ) (k : (D i).K) :
    g2cOE hcov T i ((GroupoidStr.translation (Ψ i).G (D i).K).π k) = g2cE hcov T i k := rfl

theorem g2cOE_injective (i : κ) : Injective (g2cOE hcov T i) := by
  intro z z' h
  induction z using Quotient.inductionOn with | h k => ?_
  induction z' using Quotient.inductionOn with | h k' => ?_
  obtain ⟨g, hg⟩ := (g2c_π_eq_iff_self hcov T k k').1 h
  exact (GroupoidStr.π_eq_π_iff _).2 ⟨(g, k), rfl, hg⟩

theorem g2cOE_range (i : κ) : range (g2cOE hcov T i) = range (g2cE hcov T i) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    induction z using Quotient.inductionOn with | h k => ?_
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(GroupoidStr.translation (Ψ i).G (D i).K).π k, rfl⟩

include hB in
/-- **`|G_i ⋉ K_i| → |E|` is an open embedding.** -/
theorem g2c_isOpenEmbedding_OE (i : κ) :
    @IsOpenEmbedding _ _ _ (g2cTopE hcov T) (g2cOE hcov T i) := by
  let _ := g2cTopE hcov T
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_coinduced_dom.2 (g2c_continuous_E hcov T i)) (g2cOE_injective hcov T i)
    fun U hU => ?_
  have hU' : IsOpen ((GroupoidStr.translation (Ψ i).G (D i).K).π ⁻¹' U) := hU
  have : g2cOE hcov T i '' U =
      g2cE hcov T i '' ((GroupoidStr.translation (Ψ i).G (D i).K).π ⁻¹' U) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Quotient.inductionOn with | h k => ?_
      exact ⟨k, hz, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(GroupoidStr.translation (Ψ i).G (D i).K).π k, hk, rfl⟩
  rw [this]
  exact g2c_isOpenMap_E hcov T S hmemS (fun i j => (hB i j).choose.continuous) i _ hU'

include hB in
/-- **`|E|` is metrizable.** -/
theorem g2c_metrizableE : @MetrizableSpace (MU).groupoid.OrbitSpace (g2cTopE hcov T) := by
  let _ := g2cTopE hcov T
  refine metrizableSpace_of_pullback (MU).proj.orbitMap (g2c_continuous_orbitProj hcov T)
    fun z => ?_
  induction z using Quotient.inductionOn with | h α => ?_
  obtain ⟨i, x, hx⟩ := hcov α
  refine ⟨(Ψ i).footprint, (Ψ i).isOpen_footprint,
    (Ψ i).mem_footprint_iff.2 ⟨x, ((GroupoidStr.π_eq_π_iff _).2 hx).symm⟩, ?_⟩
  rw [← g2c_range_E hcov T i, ← g2cOE_range hcov T i]
  have : MetrizableSpace (GroupoidStr.translation (Ψ i).G (D i).K).OrbitSpace :=
    gwIsoBun_metrizable_orbitK (D i)
  exact (g2c_isOpenEmbedding_OE hcov T S hmemS hB
      i).isEmbedding.toHomeomorph.symm.isEmbedding.metrizableSpace

/-- **The vector bundle GCT `P : E → C`** (2021 Definition 17.7.1): the Banach functor `g2cMu`,
with the finest topology of `|E|` making every `K_i → |E|` continuous. -/
def g2cV : C.VectorBundle where
  toBanachFunctor := MU
  topE := g2cTopE hcov T
  metrizableE := g2c_metrizableE hcov T S hmemS hB
  continuous_fiber := g2c_continuous_fiber hcov T
  surjective_orbitProj z := by
    induction z using Quotient.inductionOn with | h α => ?_
    exact ⟨(MU).groupoid.π ((MU).objMk α 0), rfl⟩
  continuous_orbitProj := g2c_continuous_orbitProj hcov T
  isOpenMap_orbitProj := g2c_isOpenMap_orbitProj hcov T

local notation "VV" => g2cV hcov T S hmemS hB

/-! ## 2. The strong bundle uniformizers -/

/-- **The data of `Ψ̄_i : G_i ⋉ K_i → E`** (2021 Definition 17.7.2 (1), (2)). -/
def g2cUnifData (i : κ) : (VV).StrongBundleUniformizerData where
  base := Ψ i
  K := (D i).K
  p := (D i).p
  B := (D i).B
  p_smul := (D i).p_smul
  isStrongBundleMap_smul := (D i).isStrongBundleMap_smul
  fiber x := ((D i).fiber x).trans (g2cFib hcov T i x)
  obj_smul g k := g2cObj_smul hcov T i g k

theorem g2cUnifData_obj (i : κ) (k : (D i).K) : (g2cUnifData hcov T S hmemS hB i).obj k =
    g2cObj hcov T i k := rfl

/-- **The strong bundle uniformizer `Ψ̄_i`** (2021 Definition 17.7.2): `|Ψ̄_i|` is a homeomorphism
onto `|P|⁻¹(|Ψ_i|(|O_i|))`. -/
def g2cUnif (i : κ) : (VV).StrongBundleUniformizer where
  toStrongBundleUniformizerData := g2cUnifData hcov T S hmemS hB i
  isOpenEmbedding_orbitMap := by
    have he : (g2cUnifData hcov T S hmemS hB i).functor.orbitMap = g2cOE hcov T i := by
      funext z
      induction z using Quotient.inductionOn with | h k => ?_
      rfl
    rw [he]
    exact g2c_isOpenEmbedding_OE hcov T S hmemS hB i
  range_orbitMap := by
    have he : (g2cUnifData hcov T S hmemS hB i).functor.orbitMap = g2cOE hcov T i := by
      funext z
      induction z using Quotient.inductionOn with | h k => ?_
      rfl
    rw [he]
    exact (g2cOE_range hcov T i).trans (g2c_range_E hcov T i)

/-! ## 3. The construction `F̄` and Proposition 3.39 -/

/-- **`F̄(α) = {Ψ̄_i : Ψ_i ∈ F(α)}`** (2021 Definition 17.7.3). -/
def g2cFb : (VV).StrongBundleUniformizerConstruction S where
  F α := {Ψb | ∃ i, Ψb = g2cUnif hcov T S hmemS hB i ∧ Ψ i ∈ S.F α}
  base_mem α Ψb h := by
    obtain ⟨i, rfl, hi⟩ := h
    exact hi

local notation "FB" => g2cFb hcov T S hmemS hB

/-- `Ψ̄_i` as a member of `F̄`. -/
abbrev g2cΨb (i : κ) : (FB).Unif :=
  ⟨g2cUnif hcov T S hmemS hB i, (hmemS i).elim fun α h => ⟨α, i, rfl, h⟩⟩

/-- **On the transition sets, `t̄ = g2cTau`.** -/
theorem g2c_transT_eq (i j : κ) (hi : ∃ α, g2cUnif hcov T S hmemS hB i ∈ (FB).F α)
    (hj : ∃ α, g2cUnif hcov T S hmemS hB j ∈ (FB).F α) :
    (FB).transT ⟨_, hi⟩ ⟨_, hj⟩ = g2cTau T S hmemS i j := by
  funext x
  apply (g2cUnifData hcov T S hmemS hB j).obj_injective
  refine (StrongBundleUniformizerData.obj_transAct x.1.1 x.1.2 x.2).trans ?_
  have hx : (D i).p x.1.2 = x.1.1.src := x.2
  have hs : (MU).base (g2cObj hcov T i x.1.2) = C.toGroupoidStr.src x.1.1.mor :=
    (congrArg (Ψ i).obj hx).trans x.1.1.src_mor.symm
  refine (g2c_act_eq hcov T x.1.1.mor (g2cObj hcov T i x.1.2) hs x.1.1.tgt_mor).trans ?_
  exact congrArg (fun v => g2cObj hcov T j ((D j).lift x.1.1.tgt v))
    (g2cVal_obj hcov T hx _ hs.symm x.1.1.tgt_mor)

include hB in
/-- **Memoir Proposition 3.39 (1) for `F̄ = {Ψ̄_i}`**: on every transition set `M(Ψ̄_i, Ψ̄_j)`, `t̄`
is a strong bundle map covering `t` and a local strong bundle isomorphism. -/
theorem g2c_proposition_3_39 : Proposition_3_39 (FB) := by
  have key : ∀ Ψb : (FB).Unif, ∃ i h, Ψb = ⟨g2cUnif hcov T S hmemS hB i, h⟩ := by
    rintro ⟨_, α, i, rfl, hi⟩
    exact ⟨i, _, rfl⟩
  refine ⟨fun Ψb Ψb' => ?_, fun Ψb Ψb' a => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := key Ψb
    obtain ⟨j, hj, rfl⟩ := key Ψb'
    rw [g2c_transT_eq hcov T S hmemS hB i j hi hj]
    exact (hB i j).choose
  · obtain ⟨i, hi, rfl⟩ := key Ψb
    obtain ⟨j, hj, rfl⟩ := key Ψb'
    obtain ⟨W, W', ha, hiso⟩ := (hB i j).choose_spec a
    exact ⟨W, W', ha, mb_isoOn_congr (g2c_transT_eq hcov T S hmemS hB i j hi hj) hiso⟩

/-- **The covering family `{Ψ̄_i}`.** -/
def g2cCover : (ofProposition_3_39 (FB)
    (g2c_proposition_3_39 hcov T S hmemS hB)).BundleCoveringFamily where
  ι := ULift κ
  Ψ i := g2cΨb hcov T S hmemS hB i.down
  cover := eq_univ_of_forall fun z => mem_iUnion.2 (by
    induction z using Quotient.inductionOn with | h α => ?_
    obtain ⟨i, x, hx⟩ := hcov α
    exact ⟨ULift.up i, (Ψ i).mem_footprint_iff.2
      ⟨x, ((GroupoidStr.π_eq_π_iff _).2 hx).symm⟩⟩)

/-- Every class meets an object with a strong bundle uniformizer, if `Ψ_i ∈ F(Ψ_i(q))`. -/
theorem g2c_onClasses (hF : ∀ i q, Ψ i ∈ S.F ((Ψ i).obj q)) :
    HasBundleUniformizersOnClasses (FB) := fun z => by
  induction z using Quotient.inductionOn with | h α => ?_
  obtain ⟨i, q, h⟩ := hcov α
  exact ⟨_, ((GroupoidStr.π_eq_π_iff _).2 h).symm, _, i, rfl, hF i q⟩

/-- **Memoir Theorem 1.10 for the family** (§3.6, pp. 91–98): over an effective polyfold
construction with (ZHOU) the bundle `|E| → |C|` carries a strong polyfold bundle structure over the
polyfold structure of `|C|`, independent of the covering family. -/
theorem g2c_theorem_1_10 (hZ : S.IsZhou) (hE : S.IsEffective)
    (hF : ∀ i q, Ψ i ∈ S.F ((Ψ i).obj q)) :
    ∃ W : StrongPolyfoldBundle (VV).proj.orbitMap, W.polyfold = S.polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (FB)
          (g2c_proposition_3_39 hcov T S hmemS hB)).BundleCoveringFamily,
        W = bundleOf hZ hE (ofProposition_3_39 (FB) (g2c_proposition_3_39 hcov T S hmemS hB)) c :=
  strongPolyfoldBundle_of_3_39 hZ hE (FB) _ (g2c_onClasses hcov T S hmemS hB hF)

end Bundle

end GWMemoir
