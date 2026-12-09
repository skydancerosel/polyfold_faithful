import GWMemoir.GwIsoBunGen

/-!
# Strong bundles over a GCT covered by finitely many charts with trivial groups

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98, the lifted
families and Proposition 3.39), read through the 2021 book, Definitions 17.7.1–17.7.4.

`GWMemoir.GwIsoBunGen` builds the strong bundle over a GCT with one uniformizer.  Here the GCT
`C` is covered by a family of local uniformizers `Ψ_i` with trivial groups (every object is
`Ψ_i(x)` for some `i`, `x`), each carrying bundle data `D_i` (`GwIsoBunData`: a strong bundle
`K_i → O_i` with fibres `L_i(x)`).  The bundle transitions between charts are given by
topological linear maps `T_{ij}(x, y) : L_i(x) → L_j(y)` for isomorphic objects
`Ψ_i(x) ≅ Ψ_j(y)`, with `T_{ii}(x, x) = 1` and `T_{jk} ∘ T_{ij} = T_{ik}` (`MBCocycle`).

* `mbMu`: the Banach functor `μ(α) = L_{i(α)}(x(α))` at a chosen chart of each object, with
  `μ(φ) = T`.
* `mbTopE`: the topology on `|E|`, the finest one for which every `K_i → |E|` is continuous.
* `mbTau i j`: the map `(a, k) ↦ T_{ij}(s a, t a)(k)` from the pull-back `s*K_i` over the
  transition M-polyfold `M(Ψ_i, Ψ_j)` to `K_j`.  `MBTrans`: every `mbTau i j` is a strong bundle
  map covering `t` and a local strong bundle isomorphism (the bundle form of the transitions).
* Under `MBTrans`, in `GWMemoir.Torus4ZB2`: `mbV` (the vector bundle GCT, Definition 17.7.1; `|E|` is metrizable since
  `|P|⁻¹` of every footprint is homeomorphic to `K_i`), `mbUnif i` (the strong bundle
  uniformizers, Definition 17.7.2), `mbFb` (Definition 17.7.3), **`mb_proposition_3_39`**
  (Proposition 3.39 (1)), `mbCover` (the covering family `{Ψ̄_i}`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BanachFunctor

/-! ## 0. Pull-backs of open maps -/

/-- **The projection `f*Y → Y` of a pull-back along an open map is open.** -/
theorem mb_isOpenMap_pullbackProj' {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {P : Y → X} {f : Z → X} (hP : Continuous P) (hf : IsOpenMap f) :
    IsOpenMap (pullbackProj' P f) := by
  intro A hA
  obtain ⟨A', hA'o, rfl⟩ := isOpen_induced_iff.1 hA
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨⟨z, y⟩, hzy⟩, hA', rfl⟩
  obtain ⟨U, V, hU, hV, hz, hy, hUV⟩ := isOpen_prod_iff.1 hA'o z y hA'
  refine ⟨V ∩ P ⁻¹' (f '' U), ?_, hV.inter ((hf U hU).preimage hP), hy, z, hz, hzy.symm⟩
  rintro y' ⟨hy', z', hz', hfz⟩
  exact ⟨⟨(z', y'), hfz.symm⟩, hUV ⟨hz', hy'⟩, rfl⟩

/-! ## 1. Charts with trivial groups and the cocycle -/

section Cocycle

variable {C : GCT.{1}} {ι : Type} (Ψ : ι → C.LocalUniformizer)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i))

/-- `Ψ_i(x) ≅ Ψ_j(y)`. -/
def MBRel (i : ι) (x : (Ψ i).O) (j : ι) (y : (Ψ j).O) : Prop :=
  C.toGroupoidStr.π ((Ψ i).obj x) = C.toGroupoidStr.π ((Ψ j).obj y)

/-- **The bundle transitions**: topological linear maps `T_{ij}(x, y) : L_i(x) → L_j(y)` with
`T_{ii}(x, x) = 1` and `T_{jk}(y, z) ∘ T_{ij}(x, y) = T_{ik}(x, z)` whenever
`Ψ_i(x) ≅ Ψ_j(y) ≅ Ψ_k(z)`. -/
structure MBCocycle where
  /-- `T_{ij}(x, y)`. -/
  T : ∀ i j (x : (Ψ i).O) (y : (Ψ j).O), (D i).rep.L x →L[ℝ] (D j).rep.L y
  T_self : ∀ i x v, T i i x x v = v
  T_comp : ∀ i j k (x : (Ψ i).O) (y : (Ψ j).O) (z : (Ψ k).O), MBRel Ψ i x j y →
    MBRel Ψ j y k z → ∀ v, T j k y z (T i j x y v) = T i k x z v

variable {Ψ}

/-- In a chart with trivial group, isomorphic objects are equal. -/
theorem mb_eq_of_rel {i : ι} (hG : Subsingleton (Ψ i).G) {x y : (Ψ i).O} (h : MBRel Ψ i x i y) :
    x = y := by
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  obtain ⟨g, hg, -⟩ := (Ψ i).toUniformizer.exists_smul_eq_mor hs ht
  rw [Subsingleton.elim g 1, one_smul] at hg
  exact hg

theorem mb_π_src_tgt (φ : C.Mor) :
    C.toGroupoidStr.π (C.toGroupoidStr.src φ) = C.toGroupoidStr.π (C.toGroupoidStr.tgt φ) :=
  (GroupoidStr.π_eq_π_iff _).2 ⟨φ, rfl, rfl⟩

end Cocycle

/-! ## 2. The Banach functor -/

section Mu

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)

/-- The chart of an object. -/
def mbH (α : C.Obj) : ι := (hcov α).choose

/-- The point of the chart of an object. -/
def mbQ (α : C.Obj) : (Ψ (mbH hcov α)).O := (hcov α).choose_spec.choose

theorem mbQ_spec (α : C.Obj) : (Ψ (mbH hcov α)).obj (mbQ hcov α) = α :=
  (hcov α).choose_spec.choose_spec

/-- The fibre `μ(α) = L_{i(α)}(x(α))`. -/
abbrev mbFibre (α : C.Obj) : Type 1 := (D (mbH hcov α)).rep.L (mbQ hcov α)

theorem mb_rel_H {α β : C.Obj} (h : C.toGroupoidStr.π α = C.toGroupoidStr.π β) :
    MBRel Ψ (mbH hcov α) (mbQ hcov α) (mbH hcov β) (mbQ hcov β) := by
  unfold MBRel; rw [mbQ_spec, mbQ_spec]; exact h

/-- `T` between the chosen charts of two objects. -/
def mbTH (α β : C.Obj) : mbFibre hcov (D := D) α →L[ℝ] mbFibre hcov (D := D) β :=
  T.T _ _ (mbQ hcov α) (mbQ hcov β)

theorem mbTH_self (α : C.Obj) (v : mbFibre hcov (D := D) α) : mbTH hcov T α α v = v :=
  T.T_self _ _ v

theorem mbTH_comp {α β γ : C.Obj} (h1 : C.toGroupoidStr.π α = C.toGroupoidStr.π β)
    (h2 : C.toGroupoidStr.π β = C.toGroupoidStr.π γ) (v : mbFibre hcov (D := D) α) :
    mbTH hcov T β γ (mbTH hcov T α β v) = mbTH hcov T α γ v :=
  T.T_comp _ _ _ _ _ _ (mb_rel_H hcov h1) (mb_rel_H hcov h2) v

/-- `μ(φ) = T`, a topological linear isomorphism. -/
def mbMap (φ : C.Mor) :
    mbFibre hcov (D := D) (C.toGroupoidStr.src φ) ≃L[ℝ] mbFibre hcov (D := D) (C.toGroupoidStr.tgt
        φ) :=
  ContinuousLinearEquiv.equivOfInverse (mbTH hcov T _ _) (mbTH hcov T _ _)
    (fun v => (mbTH_comp hcov T (mb_π_src_tgt φ) (mb_π_src_tgt φ).symm v).trans (mbTH_self _ _ _ _))
    (fun v => (mbTH_comp hcov T (mb_π_src_tgt φ).symm (mb_π_src_tgt φ) v).trans
      (mbTH_self _ _ _ _))

theorem mb_ext {a b : C.Obj} (h : a = b) {v : mbFibre hcov (D := D) a}
    {w : mbFibre hcov (D := D) b} (hv : mbTH hcov T a b v = w) :
    (⟨a, v⟩ : Σ α, mbFibre hcov (D := D) α) = ⟨b, w⟩ := by
  subst h; rw [mbTH_self] at hv; rw [hv]

theorem mb_sigmaAct (φ : C.Mor) (e : Σ α, mbFibre hcov (D := D) α)
    (h : e.1 = C.toGroupoidStr.src φ) :
    sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt (fun φ => (mbMap hcov T φ : _ → _)) φ e h =
      ⟨C.toGroupoidStr.tgt φ, mbTH hcov T e.1 _ e.2⟩ := by
  obtain ⟨a, v⟩ := e
  change a = _ at h
  subst h; rfl

/-- **The Banach functor `μ`**: `μ(α) = L_{i(α)}(x(α))`, `μ(φ) = T`. -/
def mbMu : BanachFunctor C.toGroupoidalCategory where
  V α := mbFibre hcov (D := D) α
  complete α := ((D (mbH hcov α)).rep.isClosed_L _).completeSpace_coe
  map φ := mbMap hcov T φ
  act_unit e h := by
    rw [mb_sigmaAct]
    have h1 : C.toGroupoidStr.π e.1 =
        C.toGroupoidStr.π (C.toGroupoidStr.tgt (C.toGroupoidStr.unit e.1)) := by
      rw [C.toGroupoidStr.tgt_unit]
    exact mb_ext hcov T (C.toGroupoidStr.tgt_unit _)
      ((mbTH_comp hcov T h1 h1.symm _).trans (mbTH_self _ _ _ _))
  act_comp φ ψ hφψ e h := by
    obtain ⟨a, v⟩ := e
    change a = _ at h
    subst h
    have h1 : C.toGroupoidStr.π (C.toGroupoidStr.tgt ψ) =
        C.toGroupoidStr.π (C.toGroupoidStr.tgt φ) := by
      rw [← hφψ]; exact mb_π_src_tgt φ
    have h2 : C.toGroupoidStr.π (C.toGroupoidStr.tgt (C.toGroupoidStr.comp φ ψ)) =
        C.toGroupoidStr.π (C.toGroupoidStr.tgt φ) := by
      rw [C.toGroupoidStr.tgt_comp φ ψ hφψ]
    refine (mb_sigmaAct hcov T _ _ _).trans ((mb_ext hcov T (C.toGroupoidStr.tgt_comp φ ψ hφψ)
        ?_).trans
      (mb_sigmaAct hcov T φ _ _).symm)
    change mbTH hcov T _ _ (mbTH hcov T _ _ v) =
      mbTH hcov T (C.toGroupoidStr.tgt ψ) _ (mbTH hcov T (C.toGroupoidStr.src ψ) _ v)
    rw [mbTH_comp hcov T ((mb_π_src_tgt ψ).trans (h1.trans h2.symm)) h2,
      mbTH_comp hcov T (mb_π_src_tgt ψ) h1]

local notation "MU" => mbMu hcov T

/-- The representative `T_{i(α), i}(x(α), x)(v) ∈ L_i(x)` of `(α, v)` in the chart `(i, x)`. -/
def mbVal (i : ι) (x : (Ψ i).O) (e : (MU).EObj) : (D i).rep.L x :=
  T.T (mbH hcov e.1) i (mbQ hcov e.1) x e.2

theorem mbVal_act (i : ι) (x : (Ψ i).O) (φ : C.Mor) (e : (MU).EObj)
    (h : (MU).base e = C.toGroupoidStr.src φ)
    (hr : C.toGroupoidStr.π e.1 = C.toGroupoidStr.π ((Ψ i).obj x)) :
    mbVal hcov T i x ((MU).act φ e h) = mbVal hcov T i x e := by
  have h0 : C.toGroupoidStr.π e.1 = C.toGroupoidStr.π (C.toGroupoidStr.tgt φ) := by
    rw [show e.1 = _ from h]; exact mb_π_src_tgt φ
  obtain ⟨a, v⟩ := e
  change a = _ at h
  subst h
  change T.T _ i _ x (mbTH hcov T _ _ v) = T.T _ i _ x v
  refine T.T_comp _ _ _ _ _ _ (mb_rel_H hcov h0) ?_ _
  unfold MBRel; rw [mbQ_spec, ← h0]; exact hr

/-- `π(e) = π(e')` gives the same representative in every chart. -/
theorem mbVal_eq_of_π_eq {e e' : (MU).EObj} (h : (MU).groupoid.π e = (MU).groupoid.π e')
    (i : ι) (x : (Ψ i).O) (hr : C.toGroupoidStr.π e.1 = C.toGroupoidStr.π ((Ψ i).obj x)) :
    mbVal hcov T i x e = mbVal hcov T i x e' := by
  obtain ⟨a, ha, hb⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  have ha' : a.e = e := ha
  have hb' : (MU).act a.φ a.e a.2 = e' := hb
  rw [← hb', ← ha']
  exact (mbVal_act hcov T i x a.φ a.e a.2 (ha' ▸ hr)).symm

/-! ### The objects of the charts -/

/-- `L_i(x) ≃L μ(Ψ_i(x))`, the transition to the chosen chart. -/
def mbFib (i : ι) (x : (Ψ i).O) : (D i).rep.L x ≃L[ℝ] (MU).V ((Ψ i).obj x) :=
  have hr : MBRel Ψ i x (mbH hcov ((Ψ i).obj x)) (mbQ hcov ((Ψ i).obj x)) := by
    unfold MBRel; rw [mbQ_spec]
  ContinuousLinearEquiv.equivOfInverse (T.T _ _ x _) (T.T _ _ _ x)
    (fun v => (T.T_comp _ _ _ _ _ _ hr hr.symm v).trans (T.T_self _ _ _))
    (fun v => (T.T_comp _ _ _ _ _ _ hr.symm hr v).trans (T.T_self _ _ _))

/-- `Ψ̄_i(k) = (Ψ_i(p k), T(ι k))`. -/
def mbObj (i : ι) (k : (D i).K) : (MU).EObj :=
  ⟨(Ψ i).obj ((D i).p k), mbFib hcov T i _ ((D i).fiber _ ⟨k, rfl⟩)⟩

theorem mbObj_of_eq {i : ι} {k : (D i).K} {x : (Ψ i).O} (hk : (D i).p k = x) :
    mbObj hcov T i k = ⟨(Ψ i).obj x, mbFib hcov T i x ((D i).fiber x ⟨k, hk⟩)⟩ := by
  subst hk; rfl

theorem mbVal_mbObj' {i : ι} {k : (D i).K} {x : (Ψ i).O} (hk : (D i).p k = x) (j : ι)
    (y : (Ψ j).O) (hr : MBRel Ψ i x j y) :
    mbVal hcov T j y (mbObj hcov T i k) = T.T i j x y ((D i).fiber x ⟨k, hk⟩) := by
  rw [mbObj_of_eq hcov T hk]
  have hr' : MBRel Ψ i x (mbH hcov ((Ψ i).obj x)) (mbQ hcov ((Ψ i).obj x)) := by
    unfold MBRel; rw [mbQ_spec]
  exact T.T_comp _ _ _ _ _ _ hr' (by unfold MBRel at hr ⊢; rw [mbQ_spec]; exact hr) _

theorem mbVal_mbObj (i : ι) (k : (D i).K) :
    (mbVal hcov T i ((D i).p k) (mbObj hcov T i k) : F i) = (D i).ι k := by
  rw [mbVal_mbObj' hcov T rfl i _ rfl, T.T_self]; rfl

/-- `Ψ̄_j(lift (y, v)) = e` for `v` the representative of `e` at `y`, `e` over `Ψ_j(y)`. -/
theorem mbObj_lift (j : ι) (y : (Ψ j).O) (e : (MU).EObj) (he : e.1 = (Ψ j).obj y) :
    mbObj hcov T j ((D j).lift y (mbVal hcov T j y e)) = e := by
  obtain ⟨α, v⟩ := e
  change α = _ at he
  subst he
  rw [mbObj_of_eq hcov T ((D j).p_lift y _)]
  have hf : (D j).fiber y ⟨(D j).lift y (mbVal hcov T j y ⟨(Ψ j).obj y, v⟩), (D j).p_lift y _⟩ =
      mbVal hcov T j y ⟨(Ψ j).obj y, v⟩ :=
    (D j).fiber y |>.apply_symm_apply _
  rw [hf]
  refine mb_ext hcov T rfl ((mbTH_self hcov T _ _).trans ?_)
  have hr1 : MBRel Ψ (mbH hcov ((Ψ j).obj y)) (mbQ hcov ((Ψ j).obj y)) j y := by
    unfold MBRel; rw [mbQ_spec]
  exact (T.T_comp _ _ _ _ _ _ hr1 hr1.symm v).trans (T.T_self _ _ v)

/-- Every object of `E` is isomorphic to `Ψ̄_j(k)` with `p k = y`, for `Ψ_j(y) ≅ P(e)`. -/
theorem mb_π_mbObj_lift (j : ι) (y : (Ψ j).O) (e : (MU).EObj)
    (he : C.toGroupoidStr.π e.1 = C.toGroupoidStr.π ((Ψ j).obj y)) :
    (MU).groupoid.π (mbObj hcov T j ((D j).lift y (mbVal hcov T j y e))) = (MU).groupoid.π e := by
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 he
  have hb : (MU).base e = C.toGroupoidStr.src φ := hs.symm
  have h1 : (MU).act φ e hb = mbObj hcov T j ((D j).lift y (mbVal hcov T j y ((MU).act φ e hb))) :=
    (mbObj_lift hcov T j y _ ht).symm
  rw [mbVal_act hcov T j y φ e hb he] at h1
  rw [← h1]
  exact ((GroupoidStr.π_eq_π_iff _).2 ⟨(⟨(φ, e), hb⟩ : (MU).EMor), rfl, rfl⟩).symm

/-- `π(Ψ̄_i(k)) = π(Ψ̄_j(k'))` iff `Ψ_i(p k) ≅ Ψ_j(p k')` and the representatives agree. -/
theorem mb_π_eq_iff {i j : ι} (k : (D i).K) (k' : (D j).K) :
    (MU).groupoid.π (mbObj hcov T i k) = (MU).groupoid.π (mbObj hcov T j k') ↔
      ∃ _ : MBRel Ψ i ((D i).p k) j ((D j).p k'),
        T.T i j _ _ ((D i).fiber ((D i).p k) ⟨k, rfl⟩) = (D j).fiber ((D j).p k') ⟨k', rfl⟩ := by
  constructor
  · intro h
    have hr : MBRel Ψ i ((D i).p k) j ((D j).p k') := by
      obtain ⟨a, ha, hb⟩ := (GroupoidStr.π_eq_π_iff _).1 h
      refine (GroupoidStr.π_eq_π_iff _).2 ⟨a.φ, ?_, ?_⟩
      · rw [← a.2]; exact congrArg Sigma.fst ha
      · exact congrArg Sigma.fst hb
    refine ⟨hr, ?_⟩
    have := mbVal_eq_of_π_eq hcov T h j ((D j).p k') hr
    rw [mbVal_mbObj' hcov T rfl j _ hr] at this
    rw [this, mbVal_mbObj' hcov T rfl j _ rfl, T.T_self]
  · rintro ⟨hr, hv⟩
    rw [← mb_π_mbObj_lift hcov T j ((D j).p k') (mbObj hcov T i k) hr,
      ← mb_π_mbObj_lift hcov T j ((D j).p k') (mbObj hcov T j k') rfl,
      mbVal_mbObj' hcov T rfl j _ hr, mbVal_mbObj' hcov T rfl j _ rfl, hv, T.T_self]

end Mu

/-! ## 3. The topology of `|E|` and the transitions -/

section Top

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)

local notation "MU" => mbMu hcov T

/-- The map `K_i → |E|`, `k ↦ |Ψ̄_i(k)|`. -/
abbrev mbE (i : ι) (k : (D i).K) : (MU).groupoid.OrbitSpace := (MU).groupoid.π (mbObj hcov T i k)

/-- **The topology `T̄` on `|E|`**: the finest one for which every `K_i → |E|` is continuous. -/
@[reducible] def mbTopE : TopologicalSpace (MU).groupoid.OrbitSpace :=
  ⨆ i, TopologicalSpace.coinduced (mbE hcov T i) inferInstance

theorem mb_continuous_E (i : ι) : @Continuous _ _ _ (mbTopE hcov T) (mbE hcov T i) :=
  continuous_iSup_rng (i := i) continuous_coinduced_rng

theorem mb_isOpen_iff (U : Set (MU).groupoid.OrbitSpace) :
    IsOpen[mbTopE hcov T] U ↔ ∀ i, IsOpen (mbE hcov T i ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

variable (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)

/-- `Ψ_i` as a member of `F`. -/
abbrev mbU (i : ι) : S.Unif := ⟨Ψ i, hmemS i⟩

/-- The pull-back `s*K_i` over `M(Ψ_i, Ψ_j)`. -/
abbrev MBPB (i j : ι) : Type 1 :=
  pullbackSpace (D i).p fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.src

instance mb_paraPB (i j : ι) : ParacompactSpace (MBPB S hmemS (D := D) i j) :=
  (D i).B.paracompactSpace_pullback (S.transPolyfold _ _) _

/-- **The bundle transition** `(a, k) ↦ T_{ij}(s a, t a)(k) ∈ K_j` on `s*K_i`. -/
def mbTau (i j : ι) (z : MBPB S hmemS (D := D) i j) : (D j).K :=
  (D j).lift z.1.1.tgt (T.T i j z.1.1.src z.1.1.tgt ((D i).fiber _ ⟨z.1.2, z.2⟩))

/-- **The bundle form of the transitions**: every `mbTau i j` is a strong bundle map covering
`t` and a local strong bundle isomorphism (Proposition 3.39 (1) on `M(Ψ_i, Ψ_j)`). -/
def MBTrans : Prop :=
  ∀ i j, ∃ h : ((D i).B.pullback
      (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isScSmoothMap).IsStrongBundleMap
      (D j).B (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.tgt) (mbTau T S hmemS i j),
    ∀ a : S.Tr (mbU S hmemS i) (mbU S hmemS j), ∃ (W : Set (S.Tr (mbU S hmemS i) (mbU S hmemS j)))
      (W' : Set (Ψ j).O), a ∈ W ∧ ((D i).B.pullback
        (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isScSmoothMap).IsStrongBundleIsoOn
        (D j).B h W W'

theorem mbTau_spec {i j : ι} (z : MBPB S hmemS (D := D) i j) :
    (MU).groupoid.π (mbObj hcov T j (mbTau T S hmemS i j z)) =
      (MU).groupoid.π (mbObj hcov T i z.1.2) := by
  have hr : MBRel Ψ j z.1.1.tgt i ((D i).p z.1.2) := by
    unfold MBRel; rw [z.2]
    have := mb_π_src_tgt z.1.1.mor
    rw [z.1.1.src_mor, z.1.1.tgt_mor] at this
    exact this.symm
  rw [← mb_π_mbObj_lift hcov T j z.1.1.tgt (mbObj hcov T i z.1.2)
    (by rw [show (mbObj hcov T i z.1.2).1 = (Ψ i).obj ((D i).p z.1.2) from rfl]; exact hr.symm)]
  congr 2
  exact congrArg ((D j).lift z.1.1.tgt)
    (mbVal_mbObj' hcov T z.2 j _ (by unfold MBRel at hr ⊢; rw [← z.2]; exact hr.symm)).symm

/-- **The image of an open set of `K_i` in `|E|` is open**, under the continuity of the
transitions. -/
theorem mb_isOpenMap_E (hc : ∀ i j, Continuous (mbTau T S hmemS (D := D) i j)) (i : ι) :
    @IsOpenMap _ _ _ (mbTopE hcov T) (mbE hcov T i) := by
  intro W hW
  rw [mb_isOpen_iff]
  intro j
  have he : mbE hcov T j ⁻¹' (mbE hcov T i '' W) =
      pullbackProj' (D j).p (fun a : S.Tr (mbU S hmemS j) (mbU S hmemS i) => a.src) ''
        (mbTau T S hmemS j i ⁻¹' W) := by
    ext k'
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨k, hk, hkk⟩
      obtain ⟨hr, hv⟩ := (mb_π_eq_iff hcov T k' k).1 hkk.symm
      obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 hr
      let a : S.Tr (mbU S hmemS j) (mbU S hmemS i) :=
        (⟨(D j).p k', φ, (D i).p k, hs, ht⟩ : (Ψ j).toUniformizer.Trans (Ψ i).toUniformizer)
      refine ⟨⟨(a, k'), rfl⟩, ?_, rfl⟩
      change mbTau T S hmemS j i ⟨(a, k'), rfl⟩ ∈ W
      convert hk using 1
      refine (D i).ext ((D i).p_lift _ _) ?_
      refine ((D i).ι_lift _ _).trans ?_
      exact congrArg Subtype.val hv
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, mbTau_spec hcov T S hmemS z⟩
  rw [he]
  exact mb_isOpenMap_pullbackProj' (D j).B.continuous
    (S.isLocalScDiffeo_trSrc _ _).isOpenMap _ ((hW.preimage (hc j i)))

theorem mb_injective_E (hG : ∀ i, Subsingleton (Ψ i).G) (i : ι) : Injective (mbE hcov T i) := by
  intro k k' h
  obtain ⟨hr, hv⟩ := (mb_π_eq_iff hcov T k k').1 h
  have hp := mb_eq_of_rel (hG i) hr
  refine (D i).ext hp ?_
  have hT : ∀ (x y : (Ψ i).O) (_ : x = y) (v : (D i).rep.L x), (T.T i i x y v : F i) = v := by
    rintro x _ rfl v; rw [T.T_self]
  exact (hT _ _ hp _).symm.trans (congrArg Subtype.val hv)

end Top

end GWMemoir
