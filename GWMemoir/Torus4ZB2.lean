import GWMemoir.Torus4ZB1

/-!
# The strong bundle over a GCT covered by charts with trivial groups

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39), read through the 2021 book, Definitions 17.7.1–17.7.4, for the data of
`GWMemoir.Torus4ZB1`: charts `Ψ_i` with trivial groups covering `C`, bundle data `D_i`, bundle
transitions `T` (`MBCocycle`) whose maps on the transition sets are strong bundle maps and local
strong bundle isomorphisms (`MBTrans`).

* `mbV`: **the vector bundle GCT** `W → C` (Definition 17.7.1).  `|E|` is metrizable: `|C|` is,
  and `|P|⁻¹` of the footprint of `Ψ_i` is the image of the open embedding `K_i → |E|`
  (`mb_range_E`, `metrizableSpace_of_pullback`).
* `mbUnif i`: **the strong bundle uniformizer `Ψ̄_i : G ⋉ K_i → E`** (Definition 17.7.2).
* `mbFb`: `F̄(α) = {Ψ̄_i : Ψ_i ∈ F(α)}` (Definition 17.7.3); `mb_transT_eq`: on the transition
  sets, `t̄ = mbTau`; **`mb_proposition_3_39`** (Proposition 3.39 (1)); `mbCover`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BanachFunctor

/-- A strong bundle isomorphism over `W` along `Φ'` is one along `Φ = Φ'`. -/
theorem mb_isoOn_congr {X Y X' Y' : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [TopologicalSpace Y] {_ : T2Space Y} {_ : ParacompactSpace Y} [TopologicalSpace X'] [T2Space X']
    [ParacompactSpace X'] [TopologicalSpace Y'] {_ : T2Space Y'} {_ : ParacompactSpace Y'} {PX :
        MPolyfold X} {PX' : MPolyfold X'} {P : Y → X} {P' : Y' → X'}
    [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
    [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
    {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {f : X → X'} {Φ Φ' : Y → Y'}
    (e : Φ = Φ') {h : B.IsStrongBundleMap B' f Φ} {h' : B.IsStrongBundleMap B' f Φ'}
    {W : Set X} {W' : Set X'} (hi : B.IsStrongBundleIsoOn B' h' W W') :
    B.IsStrongBundleIsoOn B' h W W' := by
  subst e; exact hi

section Bundle

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)
  (hG : ∀ i, Subsingleton (Ψ i).G)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)
  (hB : MBTrans T S hmemS)

local notation "MU" => mbMu hcov T

/-! ## 1. The vector bundle GCT -/

theorem mb_continuous_fiber (α : C.Obj) :
    @Continuous _ _ _ (mbTopE hcov T) fun v : (MU).V α => (MU).groupoid.π ((MU).objMk α v) := by
  let _ := mbTopE hcov T
  refine ((mb_continuous_E hcov T (mbH hcov α)).comp (((D _).continuous_lift (mbQ hcov α)).comp
    (T.T _ _ _ _).continuous)).congr fun v => ?_
  exact mb_π_mbObj_lift hcov T _ _ ((MU).objMk α v) (by rw [mbQ_spec])

theorem mb_continuous_orbitProj :
    @Continuous _ _ (mbTopE hcov T) _ (MU).proj.orbitMap :=
  continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2
    ((Ψ i).continuous_π_obj.comp (D i).B.continuous)

/-- Every point of `|E|` is `|Ψ̄_i(k)|` with `p k = x` for every `Ψ_i(x) ≅ P(e)`. -/
theorem mb_exists_E (e : (MU).EObj) {i : ι} {x : (Ψ i).O}
    (hx : C.toGroupoidStr.π e.1 = C.toGroupoidStr.π ((Ψ i).obj x)) :
    ∃ k, (D i).p k = x ∧ mbE hcov T i k = (MU).groupoid.π e :=
  ⟨_, (D i).p_lift _ _, mb_π_mbObj_lift hcov T i x e hx⟩

theorem mb_range_E (i : ι) :
    range (mbE hcov T i) = (MU).proj.orbitMap ⁻¹' (Ψ i).footprint := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact (Ψ i).π_obj_mem_footprint _
  · intro hz
    induction z using Quotient.inductionOn with | h e => ?_
    obtain ⟨x, hx⟩ := (Ψ i).mem_footprint_iff.1 hz
    obtain ⟨k, -, hk⟩ := mb_exists_E hcov T e (x := x) hx.symm
    exact ⟨k, hk⟩

theorem mb_isOpenMap_orbitProj :
    @IsOpenMap _ _ (mbTopE hcov T) _ (MU).proj.orbitMap := by
  intro U hU
  have he : (MU).proj.orbitMap '' U = ⋃ i,
      ((fun q : (Ψ i).O => C.toGroupoidStr.π ((Ψ i).obj q)) ∘ (D i).p) '' (mbE hcov T i ⁻¹' U) := by
    ext z
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      induction w using Quotient.inductionOn with | h e => ?_
      obtain ⟨i, x, hx⟩ := hcov e.1
      obtain ⟨k, hk, hke⟩ := mb_exists_E hcov T e (i := i) (x := x) (by rw [hx])
      refine ⟨i, k, by rw [hke]; exact hw, ?_⟩
      change C.toGroupoidStr.π ((Ψ i).obj ((D i).p k)) = C.toGroupoidStr.π e.1
      rw [hk, hx]
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨_, hk, rfl⟩
  rw [he]
  exact isOpen_iUnion fun i => ((Ψ i).isOpenMap_π_obj.comp (D i).B.isOpenMap_proj) _
    ((mb_isOpen_iff hcov T U).1 hU i)

include hG hB in
theorem mb_isOpenEmbedding_E (i : ι) :
    @IsOpenEmbedding _ _ _ (mbTopE hcov T) (mbE hcov T i) :=
  letI := mbTopE hcov T
  IsOpenEmbedding.of_continuous_injective_isOpenMap (mb_continuous_E hcov T i) (mb_injective_E hcov
      T hG i)
    (mb_isOpenMap_E hcov T S hmemS (fun i j => (hB i j).choose.continuous) i)

include hG hB in
theorem mb_metrizableE : @MetrizableSpace (MU).groupoid.OrbitSpace (mbTopE hcov T) := by
  let _ := mbTopE hcov T
  refine metrizableSpace_of_pullback (MU).proj.orbitMap (mb_continuous_orbitProj hcov T)
    fun z => ?_
  induction z using Quotient.inductionOn with | h α => ?_
  obtain ⟨i, x, hx⟩ := hcov α
  refine ⟨(Ψ i).footprint, (Ψ i).isOpen_footprint, (Ψ i).mem_footprint_iff.2 ⟨x, by rw [hx]; rfl⟩,
      ?_⟩
  rw [← mb_range_E hcov T i]
  have := (D i).B.toMPolyfold0.metrizableSpace
  exact (mb_isOpenEmbedding_E hcov T hG S hmemS hB
      i).isEmbedding.toHomeomorph.symm.isEmbedding.metrizableSpace

/-- **The vector bundle GCT `P : E → C`** (2021 Definition 17.7.1): `μ(α) = L_{i(α)}(x(α))`, the
topology of `|E|` the finest one making every `K_i → |E|` continuous. -/
def mbV : C.VectorBundle where
  toBanachFunctor := MU
  topE := mbTopE hcov T
  metrizableE := mb_metrizableE hcov T hG S hmemS hB
  continuous_fiber := mb_continuous_fiber hcov T
  surjective_orbitProj z := by
    induction z using Quotient.inductionOn with | h α => ?_
    exact ⟨(MU).groupoid.π ((MU).objMk α 0), rfl⟩
  continuous_orbitProj := mb_continuous_orbitProj hcov T
  isOpenMap_orbitProj := mb_isOpenMap_orbitProj hcov T

local notation "VV" => mbV hcov T hG S hmemS hB

/-! ## 2. The strong bundle uniformizers -/

/-- **The data of `Ψ̄_i : G ⋉ K_i → E`** (2021 Definition 17.7.2 (1), (2)). -/
def mbUnifData (i : ι) : (VV).StrongBundleUniformizerData where
  base := Ψ i
  K := (D i).K
  p := (D i).p
  B := (D i).B
  p_smul := (D i).p_smul
  isStrongBundleMap_smul := (D i).isStrongBundleMap_smul
  fiber x := ((D i).fiber x).trans (mbFib hcov T i x)
  obj_smul g k := by
    obtain rfl : g = 1 := (hG i).elim _ _
    have h1 : ∀ k' : (D i).K, k' = k → (VV).objMk ((Ψ i).obj ((D i).p k))
        ((((D i).fiber _).trans (mbFib hcov T i _)) ⟨k, rfl⟩) = (VV).objMk ((Ψ i).obj ((D i).p k'))
        ((((D i).fiber _).trans (mbFib hcov T i _)) ⟨k', rfl⟩) := by
      rintro _ rfl; rfl
    exact (act_congr ((Ψ i).functor.mor_unit _) rfl _ (C.toGroupoidStr.src_unit _).symm).trans
      ((act_unit' _ _).trans (h1 _ (one_smul _ k)))

theorem mbUnifData_obj (i : ι) (k : (D i).K) : (mbUnifData hcov T hG S hmemS hB i).obj k =
    mbObj hcov T i k := rfl

/-- **The strong bundle uniformizer `Ψ̄_i`** (2021 Definition 17.7.2): `|Ψ̄_i|` is a
homeomorphism onto `|P|⁻¹(|Ψ_i|(|O_i|))`. -/
def mbUnif (i : ι) : (VV).StrongBundleUniformizer where
  toStrongBundleUniformizerData := mbUnifData hcov T hG S hmemS hB i
  isOpenEmbedding_orbitMap := by
    let _ := mbTopE hcov T
    have hE := mb_isOpenEmbedding_E hcov T hG S hmemS hB i
    have hπ : ∀ k, (mbUnifData hcov T hG S hmemS hB i).functor.orbitMap
        ((GroupoidStr.translation (Ψ i).G (D i).K).π k) = mbE hcov T i k := fun _ => rfl
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_coinduced_dom.2 hE.continuous) (fun z z' h => ?_) (fun U hU => ?_)
    · induction z using Quotient.inductionOn with | h k => ?_
      induction z' using Quotient.inductionOn with | h k' => ?_
      exact congrArg _ (hE.injective ((hπ k).symm.trans (h.trans (hπ k'))))
    · have hU' : IsOpen ((GroupoidStr.translation (Ψ i).G (D i).K).π ⁻¹' U) := hU
      have : (mbUnifData hcov T hG S hmemS hB i).functor.orbitMap '' U =
          mbE hcov T i '' ((GroupoidStr.translation (Ψ i).G (D i).K).π ⁻¹' U) := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          induction z using Quotient.inductionOn with | h k => ?_
          exact ⟨k, hz, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨(GroupoidStr.translation (Ψ i).G (D i).K).π k, hk, rfl⟩
      rw [this]
      exact hE.isOpenMap _ hU'
  range_orbitMap := by
    let _ := mbTopE hcov T
    refine Eq.trans ?_ (mb_range_E hcov T i)
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      induction z using Quotient.inductionOn with | h k => ?_
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(GroupoidStr.translation (Ψ i).G (D i).K).π k, rfl⟩

/-! ## 3. The construction `F̄` and Proposition 3.39 -/

/-- **`F̄(α) = {Ψ̄_i : Ψ_i ∈ F(α)}`** (2021 Definition 17.7.3). -/
def mbFb : (VV).StrongBundleUniformizerConstruction S where
  F α := {Ψb | ∃ i, Ψb = mbUnif hcov T hG S hmemS hB i ∧ Ψ i ∈ S.F α}
  base_mem α Ψb h := by
    obtain ⟨i, rfl, hi⟩ := h
    exact hi

local notation "FB" => mbFb hcov T hG S hmemS hB

/-- `Ψ̄_i` as a member of `F̄`. -/
abbrev mbΨb (i : ι) : (FB).Unif :=
  ⟨mbUnif hcov T hG S hmemS hB i, (hmemS i).elim fun α h => ⟨α, i, rfl, h⟩⟩

/-- **On the transition sets, `t̄ = mbTau`.** -/
theorem mb_transT_eq (i j : ι) (hi : ∃ α, mbUnif hcov T hG S hmemS hB i ∈ (FB).F α)
    (hj : ∃ α, mbUnif hcov T hG S hmemS hB j ∈ (FB).F α) :
    (FB).transT ⟨_, hi⟩ ⟨_, hj⟩ = mbTau T S hmemS i j := by
  funext x
  apply (mbUnifData hcov T hG S hmemS hB j).obj_injective
  refine (StrongBundleUniformizerData.obj_transAct x.1.1 x.1.2 x.2).trans ?_
  set e := (VV).act x.1.1.mor ((mbUnifData hcov T hG S hmemS hB i).obj x.1.2)
    ((congrArg (Ψ i).obj x.2).trans x.1.1.src_mor.symm)
  have he : e.1 = (Ψ j).obj x.1.1.tgt := x.1.1.tgt_mor
  have hr0 : C.toGroupoidStr.π ((mbObj hcov T i x.1.2).1) =
      C.toGroupoidStr.π ((Ψ j).obj x.1.1.tgt) := by
    have := mb_π_src_tgt x.1.1.mor
    rw [x.1.1.src_mor, x.1.1.tgt_mor] at this
    have hx2 : (D i).p x.1.2 = x.1.1.src := x.2
    change C.toGroupoidStr.π ((Ψ i).obj ((D i).p x.1.2)) = _
    rw [hx2]; exact this
  have hv : mbVal hcov T j x.1.1.tgt e = T.T i j x.1.1.src x.1.1.tgt ((D i).fiber _ ⟨x.1.2, x.2⟩) :=
    (mbVal_act hcov T j _ _ _ _ hr0).trans
      (mbVal_mbObj' hcov T x.2 j _ (by
        have hx2 : (D i).p x.1.2 = x.1.1.src := x.2
        show C.toGroupoidStr.π ((Ψ i).obj x.1.1.src) = _
        rw [← hx2]; exact hr0))
  refine (mbObj_lift hcov T j x.1.1.tgt e he).symm.trans ?_
  change mbObj hcov T j ((D j).lift _ _) = mbObj hcov T j ((D j).lift _ _)
  rw [hv]

include hB in
/-- **Memoir Proposition 3.39 (1) for `F̄ = {Ψ̄_i}`**: on every transition set `M(Ψ̄_i, Ψ̄_j)`,
`t̄` is a strong bundle map covering `t` and a local strong bundle isomorphism. -/
theorem mb_proposition_3_39 : Proposition_3_39 (FB) := by
  have key : ∀ Ψb : (FB).Unif, ∃ i h, Ψb = ⟨mbUnif hcov T hG S hmemS hB i, h⟩ := by
    rintro ⟨_, α, i, rfl, hi⟩
    exact ⟨i, _, rfl⟩
  refine ⟨fun Ψb Ψb' => ?_, fun Ψb Ψb' a => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := key Ψb
    obtain ⟨j, hj, rfl⟩ := key Ψb'
    rw [mb_transT_eq hcov T hG S hmemS hB i j hi hj]
    exact (hB i j).choose
  · obtain ⟨i, hi, rfl⟩ := key Ψb
    obtain ⟨j, hj, rfl⟩ := key Ψb'
    obtain ⟨W, W', ha, hiso⟩ := (hB i j).choose_spec a
    exact ⟨W, W', ha, mb_isoOn_congr (mb_transT_eq hcov T hG S hmemS hB i j hi hj) hiso⟩

/-- **The covering family `{Ψ̄_i}`.** -/
def mbCover : (ofProposition_3_39 (FB)
    (mb_proposition_3_39 hcov T hG S hmemS hB)).BundleCoveringFamily where
  ι := ULift ι
  Ψ i := mbΨb hcov T hG S hmemS hB i.down
  cover := eq_univ_of_forall fun z => mem_iUnion.2 (by
    induction z using Quotient.inductionOn with | h α => ?_
    obtain ⟨i, x, hx⟩ := hcov α
    exact ⟨ULift.up i, (Ψ i).mem_footprint_iff.2 ⟨x, by rw [hx]; rfl⟩⟩)

end Bundle

end GWMemoir
