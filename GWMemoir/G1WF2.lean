import GWMemoir.Torus4ZL1
import GWMemoir.TorusSheetKernel

/-!
# The branched integral over a constant-weight sheet parametrized by a torus

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.3.5 (p. 426), Theorem 9.5.4
(p. 438), Definition 9.5.6 (p. 439) and (9.20)–(9.21) (pp. 440–441), for a branched
ep⁺-subgroupoid `Θ` of an ep-groupoid `X` with an orientation `T`, in the following situation:
`supp Θ` is the saturation of a sheet `S = obj(E)`, `obj : E → X` periodic under a lattice `Λ` of
`E`, near `S` one has `Θ = q · 1_S`, and the isotropy groups along `S` have order `k`.

* `frWt t v = ∑_g t(g) · (±1)`: **the signed weight of the tuple `v`** for `t ∈ Ĝr(y)`, the sign
  of `g` being `+1` iff `v` is a positive frame of `g`.
* `M_eq_of_const`: every sheet of a local branching structure near a point of `S` is `S ∩ U`.
* `sheetSum_eq_frWt`: near a point the sheet sum (9.21) is the signed weight of the frame times
  the integral in a graph chart, and the signed weight is constant along the sheet.
* **`LatticeSheet.integral_eq`**: `∫_{(Θ, T)} ω = (1/k) · frWt(T(obj e₁), fr e₁) · ∫_D ω(fr e) de` for
  every `e₁ ∈ E`, with `D` the fundamental domain of `Λ` and `fr` a frame field of `S`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory

noncomputable section

namespace GWMemoir.G1WLat

open Polyfold Polyfold.EpGroupoid

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}
  {T : Obj → X.PObj.OrTangent →₀ ℚ}

/-! ### The signed weight of a tuple -/

open scoped Classical in
/-- **The signed weight of a tuple `v`** for a finite weighted family `t = ∑ t(g) · g` of oriented
tangent spaces: `∑_g t(g) ε(g)`, `ε(g) = 1` if `v` is a positive frame of `g` and `-1` if not. -/
def frWt {P : MPolyfold Obj} (t : P.OrTangent →₀ ℚ) (v : Fin n → P.TangentSpace) : ℝ :=
  t.sum fun g q => (q : ℝ) * if g.IsPos v then 1 else -1

open scoped Classical in
theorem frWt_single {P : MPolyfold Obj} (g : P.OrTangent) (q : ℚ) (v : Fin n → P.TangentSpace) :
    frWt (Finsupp.single g q) v = (q : ℝ) * if g.IsPos v then 1 else -1 :=
  Finsupp.sum_single_index (by simp)

open scoped Classical in
theorem frWt_sum {P : MPolyfold Obj} {ι : Type*} (s : Finset ι) (t : ι → P.OrTangent →₀ ℚ)
    (v : Fin n → P.TangentSpace) : frWt (∑ i ∈ s, t i) v = ∑ i ∈ s, frWt (t i) v :=
  (Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by push_cast; ring).symm

open scoped Classical in
/-- The signed weight at a point of an oriented structure. -/
theorem frWt_orientedSum {x : Obj} (C : X.OrientedTameStructure n Θ x) (y : Obj)
    (v : Fin n → X.PObj.TangentSpace) : frWt (C.toOriented.orientedSum y) v =
      ∑ i with y ∈ C.M i, (C.σ i : ℝ) * if ((C.orient i).tangent y).IsPos v then 1 else -1 := by
  change frWt (∑ i with y ∈ C.M i, Finsupp.single ((C.orient i).tangent y) (C.σ i)) v = _
  rw [frWt_sum]
  exact Finset.sum_congr rfl fun i _ => frWt_single _ _ _

/-! ### The sheets near a point -/

open scoped Classical in
/-- **The sheets where `Θ = q · 1_Z`**: every sheet of a local branching structure at `x ∈ Z` inside
an open set on which `Θ = q · 1_Z` is `Z ∩ U`. -/
theorem M_eq_of_const {Z W : Set Obj} {q : ℚ} {x : Obj} (C : X.LocalBranchingStructure Θ x)
    (hCW : C.U ⊆ W) (hΘ : ∀ y ∈ W, Θ y = Z.indicator (fun _ => q) y) (hx : x ∈ Z) (i : C.ι) :
    C.M i = Z ∩ C.U := by
  have hsum : ∑ i, C.σ i = q := by
    have h := C.eq_sum x C.mem_U
    rw [hΘ x (hCW C.mem_U), indicator_of_mem hx,
      Finset.filter_true_of_mem fun i _ => C.mem_M i] at h
    exact h.symm
  ext y
  constructor
  · intro hy
    refine ⟨?_, C.subset_U i hy⟩
    by_contra hZ
    have h := C.eq_sum y (C.subset_U i hy)
    rw [hΘ y (hCW (C.subset_U i hy)), indicator_of_notMem hZ] at h
    have hpos : 0 < ∑ j with y ∈ C.M j, C.σ j :=
      Finset.sum_pos (fun j _ => C.σ_pos j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    exact absurd h.symm (ne_of_gt hpos)
  · rintro ⟨hyZ, hyU⟩
    by_contra hy
    have h := C.eq_sum y hyU
    rw [hΘ y (hCW hyU), indicator_of_mem hyZ] at h
    have hle : ∑ j with y ∈ C.M j, C.σ j < ∑ j, C.σ j := by
      refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (i := i) (Finset.mem_univ _)
        (fun h' => hy (Finset.mem_filter.1 h').2) (C.σ_pos i) fun j _ _ => (C.σ_pos j).le
    rw [hsum] at hle
    exact absurd h.symm (ne_of_lt hle)

open scoped Classical in
/-- **The sheet sum near `x` in a graph chart of the common sheet** ((9.21), 2021 p. 441): if all
sheets are `N`, then near `x` the signed weight of the frame of the graph chart is constant along
`N`, and the sheet sum over `A` is this signed weight times `∫_{c(A)} ω(frame of c)`. -/
theorem sheetSum_eq_frWt (F : X.FormEval n Ω) (hn : 0 < n) {x : Obj}
    (C : X.OrientedTameStructure n Θ x) {N : Set Obj} (hM : ∀ i, C.M i = N)
    (hS : ∀ i, C.M i ∈ F.sheets) (c : X.PObj.GraphChart n N) (hx : x ∈ N) :
    ∃ W : Set Obj, IsOpen W ∧ x ∈ W ∧
      (∀ y ∈ N ∩ W, frWt (C.toOriented.orientedSum y) (c.tvec y) =
        frWt (C.toOriented.orientedSum x) (c.tvec x)) ∧
      ∀ (w : Ω), ∀ A ⊆ N ∩ W, MeasurableSet (c.coord '' A) →
        C.sheetSum (F.sheetIntegration hn) w A =
          frWt (C.toOriented.orientedSum x) (c.tvec x) *
            ∫ u in c.coord '' A, F.ev w (c.tvec (c.q u)) := by
  have hNs : ∀ i, X.PObj.IsSmoothSubmanifold N := fun i => hM i ▸ (C.isSubmanifoldOfDim i).1
  choose W hW hxW s _ hsW using fun i => t4zl_sign_local hn (hM i) (hNs i) c (C.orient i) hx
  have hwt : ∀ y ∈ N ∩ ⋂ i, W i, frWt (C.toOriented.orientedSum y) (c.tvec y) =
      ∑ i, (C.σ i : ℝ) * s i := fun y hy => by
    rw [frWt_orientedSum, Finset.filter_true_of_mem fun i _ => by rw [hM i]; exact hy.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsW i y ⟨hy.1, mem_iInter.1 hy.2 i⟩]
    rfl
  have hxI : x ∈ N ∩ ⋂ i, W i := ⟨hx, mem_iInter.2 hxW⟩
  refine ⟨⋂ i, W i, isOpen_iInter_of_finite hW, hxI.2,
    fun y hy => (hwt y hy).trans (hwt x hxI).symm, fun w A hA hAm => ?_⟩
  rw [hwt x hxI]
  unfold OrientedTameStructure.sheetSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FormEval.sheetIntegration_integ, t4zl_integ_eq F (hM i) (hS i) c (C.orient i) w
    (fun y hy => (hA hy).1) hAm (fun y hy => hsW i y ⟨(hA hy).1, mem_iInter.1 (hA hy).2 i⟩),
    mul_assoc]

/-! ### The integral -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : TorusLattice E)

/-- **The sheet `S = obj(E)`** and its data: `obj` is continuous, `obj e = obj e'` for
`e - e' ∈ Λ`, and `[obj e] = [obj e']` only then; every point of `supp Θ` is equivalent to a
point of `S`; the isotropy groups along `S` have order `k`; near `S`, `Θ = q · 1_S` with `q > 0`; and
near every `obj e₀` the sheet has graph charts whose coordinates are measure preserving on `E` and
whose frame is `fr`. -/
structure LatticeSheet (Θ : Obj → ℚ) (n : ℕ) (q : ℚ) (k : ℕ) (obj : E → Obj)
    (fr : E → Fin n → X.PObj.TangentSpace) : Prop where
  continuous_obj : Continuous obj
  obj_eq : ∀ e e', e - e' ∈ L.Λ → obj e = obj e'
  mem_of_π_eq : ∀ e e', X.π (obj e) = X.π (obj e') → e - e' ∈ L.Λ
  exists_π_eq : ∀ y ∈ supp Θ, ∃ e, X.π (obj e) = X.π y
  card_isotropy : ∀ e, Nat.card (X.Isotropy (obj e)) = k
  pos : 0 < q
  weight : ∀ e₀, ∃ W, IsOpen W ∧ obj e₀ ∈ W ∧
    ∀ y ∈ W, Θ y = (range obj).indicator (fun _ => q) y
  chart : ∀ e₀, ∃ r > 0, r ≤ 1 / 2 ∧ ∃ W, IsOpen W ∧ obj e₀ ∈ W ∧
    (∀ y ∈ range obj ∩ W, ∃ e ∈ Metric.ball e₀ r, obj e = y) ∧
    ∀ U, IsOpen U → obj e₀ ∈ U → U ⊆ W →
      ∃ (c : X.PObj.GraphChart n (range obj ∩ U)) (ψ : E ≃ₜ EuclideanSpace ℝ (Fin n)),
        MeasurePreserving ψ volume volume ∧
        (∀ e ∈ Metric.ball e₀ r, obj e ∈ U → c.coord (obj e) = ψ e) ∧
        ∀ e ∈ Metric.ball e₀ r, obj e ∈ U → c.tvec (obj e) = fr e

variable {L} {q : ℚ} {k : ℕ} {obj : E → Obj} {fr : E → Fin n → X.PObj.TangentSpace}

/-- The points of the sheet lie in the support. -/
theorem LatticeSheet.mem_supp (S : LatticeSheet (X := X) L Θ n q k obj fr) (e : E) :
    obj e ∈ supp Θ := by
  obtain ⟨W, -, heW, h⟩ := S.weight e
  change 0 < Θ (obj e)
  rw [h _ heW, indicator_of_mem (mem_range_self e)]
  exact S.pos

open scoped Classical in
/-- **The local measure near a point of the sheet** ((9.20)): near `obj e₀` the signed weight
of the frame is constant, and the local measure of the image of `A' ⊆ B(e₀, r)` is
`(1/k) · frWt · ∫_{A'} ω(fr e) de`. -/
theorem LatticeSheet.local (S : LatticeSheet (X := X) L Θ n q k obj fr) (F : X.FormEval n Ω)
    (hn : 0 < n) (hΘ : X.IsBranchedEpSubgroupoid Θ)
    (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) (e₀ : E) :
    ∃ r > 0, r ≤ 1 / 2 ∧ ∃ V : Set Obj, IsOpen V ∧ obj e₀ ∈ V ∧
      (∀ y ∈ V, y ∈ supp Θ → ∃ e ∈ Metric.ball e₀ r, obj e = y) ∧
      (∀ e ∈ Metric.ball e₀ r, obj e ∈ V → frWt (T (obj e)) (fr e) =
        frWt (T (obj e₀)) (fr e₀)) ∧
      ∃ C : X.OrientedTameStructure n Θ (obj e₀), (∀ i, C.M i ∈ F.sheets) ∧ C.Represents T ∧
        V ⊆ C.U ∧ ∀ (w : Ω), ∀ A' ⊆ Metric.ball e₀ r, MeasurableSet A' → obj '' A' ⊆ V →
          C.localMeasure (F.sheetIntegration hn) w (X.π '' (obj '' A')) =
            (k : ℝ)⁻¹ * frWt (T (obj e₀)) (fr e₀) * ∫ e in A', F.ev w (fr e) := by
  obtain ⟨W₀, hW₀, hxW₀, hwt⟩ := S.weight e₀
  obtain ⟨r, hr, hr2, W₁, hW₁, hxW₁, hNb, hchart⟩ := S.chart e₀
  have hxs := S.mem_supp e₀
  obtain ⟨C₀, hC₀⟩ := hloc _ hxs
  obtain ⟨C, hS, hCT, hCW, -, -⟩ := EpLocal.exists_restrict_mem_sheets_subset_sheet F
    (EpGroupoid.FormEval.tameOpen _) C₀ hC₀ (hW₀.inter hW₁) ⟨hxW₀, hxW₁⟩
  have hM := M_eq_of_const C.toLocalBranchingStructure (fun y hy => (hCW hy).1) hwt
    (mem_range_self e₀)
  obtain ⟨c, ψ, hψ, hcoord, hfr⟩ := hchart C.U C.isOpen_U C.mem_U fun y hy => (hCW hy).2
  have hx : obj e₀ ∈ range obj ∩ C.U := ⟨mem_range_self e₀, C.mem_U⟩
  have he₀ := Metric.mem_ball_self (x := e₀) hr
  obtain ⟨W, hW, hxW, hconst, hsum⟩ := sheetSum_eq_frWt F hn C hM hS c hx
  have hT : ∀ e, obj e ∈ C.U → C.toOriented.orientedSum (obj e) = T (obj e) := fun e he =>
    (hCT _ he (hΘ.support_subset (S.mem_supp e))).symm
  have hsZ : ∀ y ∈ C.U, y ∈ supp Θ → y ∈ range obj := fun y hy hys => by
    by_contra h
    have h1 := hwt y (hCW hy).1
    rw [indicator_of_notMem h] at h1
    exact absurd h1 (ne_of_gt hys)
  refine ⟨r, hr, hr2, W ∩ C.U, hW.inter C.isOpen_U, ⟨hxW, C.mem_U⟩, fun y hy hys =>
    hNb y ⟨hsZ y hy.2 hys, (hCW hy.2).2⟩, fun e he heV => ?_, C, hS, hCT, inter_subset_right,
    fun w A' hA' hA'm hAV => ?_⟩
  · have h := hconst (obj e) ⟨⟨mem_range_self e, heV.2⟩, heV.1⟩
    rwa [hT e heV.2, hT e₀ C.mem_U, hfr e he heV.2, hfr e₀ he₀ C.mem_U] at h
  · have hAN : obj '' A' ⊆ (range obj ∩ C.U) ∩ W := by
      rintro _ ⟨e, he, rfl⟩
      have := hAV (mem_image_of_mem obj he)
      exact ⟨⟨mem_range_self e, this.2⟩, this.1⟩
    have hpre : ∀ i, X.π ⁻¹' (X.π '' (obj '' A')) ∩ C.M i = obj '' A' ∩ C.M i := by
      intro i
      ext y
      refine ⟨?_, fun h => ⟨mem_image_of_mem _ h.1, h.2⟩⟩
      rintro ⟨⟨_, ⟨e, he, rfl⟩, hπ⟩, hyM⟩
      have hyM' := hyM
      rw [hM i] at hyM'
      obtain ⟨e', rfl⟩ := hyM'.1
      exact ⟨⟨e, he, S.obj_eq _ _ (S.mem_of_π_eq _ _ hπ)⟩, hyM⟩
    have him : c.coord '' (obj '' A') = ψ '' A' := by
      rw [image_image]
      exact image_congr fun e he =>
        hcoord e (hA' he) (hAN (mem_image_of_mem obj he)).1.2
    have hI : ∫ e in A', F.ev w (c.tvec (c.q (ψ e))) = ∫ e in A', F.ev w (fr e) := by
      refine setIntegral_congr_fun hA'm fun e he => ?_
      have heN := hAN (mem_image_of_mem obj he)
      change F.ev w (c.tvec (c.q (ψ e))) = F.ev w (fr e)
      rw [← hcoord e (hA' he) heN.1.2, c.q_coord' heN.1, hfr e (hA' he) heN.1.2]
    have h2 := hsum w (obj '' A') hAN
      (by rw [him]; exact ψ.measurableEmbedding.measurableSet_image' hA'm)
    rw [him, hψ.setIntegral_image_emb ψ.measurableEmbedding, hI, hT e₀ C.mem_U,
      hfr e₀ he₀ C.mem_U] at h2
    change ((Nat.card (X.Isotropy (obj e₀)) : ℝ))⁻¹ *
      C.sheetSum (F.sheetIntegration hn) w (X.π ⁻¹' (X.π '' (obj '' A'))) = _
    rw [S.card_isotropy, C.sheetSum_congr _ w hpre, h2, mul_assoc]

/-- **The signed weight of the frame is constant along the sheet** (`E` is connected). -/
theorem LatticeSheet.frWt_const (S : LatticeSheet (X := X) L Θ n q k obj fr) (F : X.FormEval n Ω)
    (hn : 0 < n) (hΘ : X.IsBranchedEpSubgroupoid Θ)
    (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) (e e' : E) :
    frWt (T (obj e)) (fr e) = frWt (T (obj e')) (fr e') := by
  have h : IsLocallyConstant fun e => frWt (T (obj e)) (fr e) := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun e₀ => ?_
    obtain ⟨r, hr, -, V, hV, hxV, -, hc, -⟩ := S.local F hn hΘ hloc e₀
    exact ⟨Metric.ball e₀ r ∩ obj ⁻¹' V,
      Metric.isOpen_ball.inter (hV.preimage S.continuous_obj), ⟨Metric.mem_ball_self hr, hxV⟩,
      fun e he => hc e he.1 he.2⟩
  exact h.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ e) (mem_univ e')

/-- **The integral over the sheet** (Theorem 9.5.4, Definition 9.5.6): for a form `ω` whose
values on the frame are a continuous function `g` on `E`, and every `e₁ ∈ E`,
`∫_{(Θ, T)} ω = (1/k) · frWt(T(obj e₁), fr e₁) · ∫_D g`. -/
theorem LatticeSheet.integral_eq (S : LatticeSheet (X := X) L Θ n q k obj fr) (hL : L.Cocompact)
    (F : X.FormEval n Ω) (hn : 0 < n) (hΘ : X.IsBranchedEpSubgroupoid Θ)
    (hcpt : X.IsCompactBranched Θ) (hT : X.IsOrientation Θ T)
    (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) (w : Ω)
    {g : E → ℝ} (hgc : Continuous g) (hgp : ∀ (γ : L.Λ) e, g (γ +ᵥ e) = g e)
    (hg : ∀ e, F.ev w (fr e) = g e) (e₁ : E) :
    F.tameBranchedIntegral hn hΘ hcpt hT hloc w =
      (k : ℝ)⁻¹ * frWt (T (obj e₁)) (fr e₁) * ∫ e in torusDomain L hL, g e := by
  have := torusLattice_countable L
  set D := torusDomain L hL
  set κ : ℝ := (k : ℝ)⁻¹ * frWt (T (obj e₁)) (fr e₁) with hκ
  have hDm : MeasurableSet D := measurableSet_torusDomain L hL
  have hgD : IntegrableOn g D := integrableOn_of_isBounded (isBounded_torusDomain L hL) fun e₀ =>
    ⟨1, one_pos, (hgc.continuousOn.integrableOn_compact (isCompact_closedBall e₀ 1)).mono_set
      Metric.ball_subset_closedBall⟩
  let Φ : E → X.orbitSupp Θ := fun e => ⟨X.π (obj e), mem_image_of_mem _ (S.mem_supp e)⟩
  have hΦ : Continuous Φ := (X.continuous_π.comp S.continuous_obj).subtype_mk _
  have hmeas : ∀ K, MeasurableSet[borel (X.orbitSupp Θ)] K → MeasurableSet (Φ ⁻¹' K) :=
    fun K hK => by
      have h := hΦ.borel_measurable hK
      rwa [← BorelSpace.measurable_eq] at h
  have hΦper : ∀ (γ : L.Λ) e, Φ (γ +ᵥ e) = Φ e := fun γ e => Subtype.ext (congrArg X.π
    (S.obj_eq _ _ (by
      change (γ : E) + e - e ∈ L.Λ
      rw [add_sub_cancel_right]; exact γ.2)))
  have key := EpLocal.tameBranchedIntegral_eq_of_local F hn hΘ hcpt hT hloc w
    (fun K => κ * ∫ e in D ∩ Φ ⁻¹' K, g e) (by simp) (fun K₁ K₂ _ hK₂ hdis => by
      rw [preimage_union, inter_union_distrib_left, ← mul_add]
      congr 1
      exact setIntegral_union (disjoint_left.2 fun e h1 h2 =>
          disjoint_left.1 hdis h1.2 h2.2) (hDm.inter (hmeas K₂ hK₂))
        (hgD.mono_set inter_subset_left) (hgD.mono_set inter_subset_left)) (fun s => ?_)
  · rw [key, preimage_univ, inter_univ]
  obtain ⟨_, ⟨y, hy, rfl⟩⟩ := s
  obtain ⟨e₀, he₀⟩ := S.exists_π_eq y hy
  obtain ⟨r, hr, hr2, V, hV, hxV, hcov, -, C, hS, hCT, hVU, hform⟩ := S.local F hn hΘ hloc e₀
  refine ⟨Subtype.val ⁻¹' (X.π '' V),
    (X.proposition_7_1_8 _ hV).preimage continuous_subtype_val,
    ⟨obj e₀, hxV, he₀⟩, obj e₀, C, hS, hCT, ?_, fun K hK hKO => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact image_mono hVU ht
  have hball : ∀ t ∈ K, ∃ e ∈ Metric.ball e₀ r, obj e ∈ V ∧ Φ e = t := fun t ht => by
    obtain ⟨y', hy'V, hy't⟩ := hKO ht
    obtain ⟨z, hz, hzt⟩ := t.2
    have hys : y' ∈ supp Θ := by
      obtain ⟨φ, hφs, hφt⟩ := (X.π_eq_π_iff).1 (hy't.trans hzt.symm)
      have hfun := hΘ.isFunctorial φ
      rw [hφs, hφt] at hfun
      change 0 < Θ y'
      rw [hfun]; exact hz
    obtain ⟨e, he, rfl⟩ := hcov y' hy'V hys
    exact ⟨e, he, hy'V, Subtype.ext hy't⟩
  set A' := (Metric.ball e₀ r ∩ obj ⁻¹' V) ∩ Φ ⁻¹' K with hA'def
  have hA'm : MeasurableSet A' :=
    (Metric.isOpen_ball.inter (hV.preimage S.continuous_obj)).measurableSet.inter (hmeas K hK)
  have himg : X.π '' (obj '' A') = Subtype.val '' K := by
    ext t
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨Φ e, he.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨e, he, heV, het⟩ := hball t ht
      exact ⟨obj e, ⟨e, ⟨⟨he, heV⟩, by rw [mem_preimage, het]; exact ht⟩, rfl⟩,
        congrArg Subtype.val het⟩
  have hsat : Φ ⁻¹' K = {e | ∃ γ : L.Λ, γ +ᵥ e ∈ A'} := by
    ext e
    constructor
    · intro he
      obtain ⟨a, ha, haV, hae⟩ := hball _ he
      have hd : a - e ∈ L.Λ := S.mem_of_π_eq _ _ (congrArg Subtype.val hae)
      refine ⟨⟨a - e, hd⟩, ?_⟩
      change a - e + e ∈ A'
      rw [sub_add_cancel]
      exact ⟨⟨ha, haV⟩, by rw [mem_preimage, hae]; exact he⟩
    · rintro ⟨γ, hγ⟩
      rw [mem_preimage, ← hΦper γ e]
      exact hγ.2
  have hdisj : ∀ (γ : L.Λ), ∀ a ∈ A', γ +ᵥ a ∈ A' → γ = 0 := fun γ a ha hγa => by
    by_contra hne
    have h1 := L.sep γ γ.2 fun h => hne (Subtype.ext h)
    have h2 : dist ((γ : E) + a) e₀ < r := hγa.1.1
    have h3 : dist a e₀ < r := ha.1.1
    have h4 := dist_triangle_right ((γ : E) + a) a e₀
    rw [dist_eq_norm, add_sub_cancel_right] at h4
    linarith
  rw [← himg, hform w A' (fun e he => he.1.1) hA'm (by
    rintro _ ⟨e, he, rfl⟩; exact he.1.2), S.frWt_const F hn hΘ hloc e₀ e₁, ← hκ, hsat,
    setIntegral_inter_saturation hDm (existsUnique_vadd_mem_torusDomain L hL) hA'm hdisj hgp]
  congr 1
  exact setIntegral_congr_fun hA'm fun e _ => hg e

end GWMemoir.G1WLat
