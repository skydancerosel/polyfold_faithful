import SFT.Perturbation.EndBlindCutoffFun
import Polyfold.Chapter16.FibreZero

/-!
# Invariant functions on a chart as functions on the objects

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1; HWZ, *Polyfold and Fredholm Theory*, §16.3.

Let `(P : W → X, Γ)` be a representative of the bundle `ℰ_J → 𝒮` and `i` a chart with the parameter set `O` and the group `G`.  A `G`-invariant function `f` on `O` gives a function on the set `U_i ⊆ X` of the
objects whose class is in the image of the chart.

* `ChartTriv.zcls_eq`: the class of `0_y` in a trivialization; `clsAt_eq`: two points of `O` with the same class differ by `G`.
* **`exists_triv_of_mem`**: near every object of `U_i` there is a trivialization of the bundle by the chart `i` itself.
* `chartDom`, `pullFn`; `isOpen_chartDom`, `isSaturated_chartDom`.
* **`fn_pullFn`**: for the functions `ChartFn` this is a function of the class `ebClass a` at every point of `U_i`.
* `HasCoreRep`: functions which are, near a point, smooth functions of finitely many functions with the local form `F((r, e^{-2πiϑ}, (ã, v)), ũ)` in charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor
open Polyfold.GCT.VectorBundle Polyfold.StrongBundle Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData

/-! ## 1. The classes, for a family of charts -/

section Family

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {S : C.PolyfoldConstruction} {κ : Type*} {Ψ : κ → S.Unif} (D : ∀ i, BundleChartOver μ (Ψ i).1)

/-- The class of `0_p` for a point `p` of a chart. -/
def zeroCls (i : κ) (p : (Ψ i).1.O) : μ.groupoid.OrbitSpace := mapE D i (fiberZero (D i).p p)

variable {D}

/-- **Two points of a chart with the same class differ by an element of the group.** -/
theorem zeroCls_eq {i : κ} {p q : (Ψ i).1.O} (h : zeroCls D i p = zeroCls D i q) : ∃ g : (Ψ i).1.G, g • p = q := by
  obtain ⟨g, hg⟩ := (BundleChartOver.π_eq_iff_self (D := D i) _ _).1 h
  refine ⟨g, ?_⟩
  have h1 := congrArg (D i).p hg
  rwa [(D i).p_smul, isSection_fiberZero (P := (D i).p) p, isSection_fiberZero (P := (D i).p) q] at h1

/-- The classes of the zeros are equal if the classes of the points are. -/
theorem zeroCls_eq_of_trans {i j : κ} (b : (Ψ i).1.Trans (Ψ j).1) : zeroCls D i b.src = zeroCls D j b.tgt := by
  refine (BundleChartOver.π_eq_iff (D := D i) (D' := D j) _ _).2 ⟨b, isSection_fiberZero (P := (D i).p) b.src, ?_⟩
  obtain ⟨L, hL⟩ := BundleChartOver.isLinearMap_trans (D := D i) (D' := D j) b
  exact (hL 0).symm.trans (congrArg Subtype.val (map_zero L))

variable (hB : IsBundleTrans D)

theorem apply_zero_eq {A : SEP.{1}} {i : κ} {f : A.Obj → (Ψ i).1.O} {g : (Ψ i).1.O → A.Obj} {Φ : A.W → (D i).K} {Φ' : (D i).K → A.W} {U : Set A.Obj} {U' : Set (Ψ i).1.O}
    (h : A.B.IsLocalIso₂ (D i).B f g Φ Φ' U U') {y : A.Obj} (hy : y ∈ U) : Φ (fiberZero A.P y) = fiberZero (D i).p (f y) := by
  obtain ⟨L, hL⟩ := h.fiber_linear y hy
  exact (hL 0).symm.trans (congrArg Subtype.val (map_zero L))

include hB in
/-- **Change of the chart**: if `[0_{f(x)}] = [0_p]` for a point `p` of a chart `j`, there is a local isomorphism near `x` into the bundle over the chart `j`. -/
theorem exists_isLocalIso₂_of_zeroCls {A : SEP.{1}} {Γ : A.W → μ.groupoid.OrbitSpace} {i j : κ} {f : A.Obj → (Ψ i).1.O} {g : (Ψ i).1.O → A.Obj} {Φ : A.W → (D i).K} {Φ' : (D i).K → A.W} {U : Set A.Obj} {U' : Set (Ψ i).1.O}
    (h : A.B.IsLocalIso₂ (D i).B f g Φ Φ' U U') (hΓ : ∀ w, A.P w ∈ U → Γ w = mapE D i (Φ w)) {x : A.Obj} (hx : x ∈ U) {p : (Ψ j).1.O} (hp : zeroCls D i (f x) = zeroCls D j p) :
    ∃ (f : A.Obj → (Ψ j).1.O) (g : (Ψ j).1.O → A.Obj) (Φ : A.W → (D j).K) (Φ' : (D j).K → A.W) (U : Set A.Obj) (U' : Set (Ψ j).1.O), A.B.IsLocalIso₂ (D j).B f g Φ Φ' U U' ∧ x ∈ U ∧ ∀ w, A.P w ∈ U → Γ w = mapE D j (Φ w) := by
  obtain ⟨b, hb, -⟩ := (BundleChartOver.π_eq_iff (D := D i) (D' := D j) _ _).1 hp
  rw [isSection_fiberZero (P := (D i).p) (f x)] at hb
  let b₀ : S.Tr (Ψ i) (Ψ j) := b
  have hsd := S.isLocalScDiffeo_trSrc (Ψ i) (Ψ j)
  obtain ⟨hm, h1⟩ := hB i j
  obtain ⟨W, W', hbW, h2⟩ := h1 b₀
  obtain ⟨g₂, Ψ₂, h2⟩ := h2.exists_isLocalIso₂
  obtain ⟨W₁, W₁', σ, hbW₁, hd⟩ := hsd b₀
  obtain ⟨g₁, Ψ₁, h3⟩ := ((D i).B.isStrongBundleIsoOn_pullbackProj' hsd.isScSmoothMap hd b₀).exists_isLocalIso₂
  have hWo := h2.base.isOpen_source.inter h3.base.isOpen_source
  have h3' := h3.restrict_image hWo inter_subset_right
  have h4 := (h2.restrict_image hWo inter_subset_left).comp h3'.symm
  have hVo := h.base.isOpen_target.inter h4.base.isOpen_source
  have h5 := (h4.restrict_image hVo inter_subset_right).comp (h.restrict_target hVo inter_subset_left)
  refine ⟨_, _, _, _, _, _, h5, ⟨hx, h.base.mapsTo hx, b₀, ⟨hbW, hbW₁⟩, hb.symm⟩, fun w hw => ?_⟩
  have k1 : (D i).p (Φ w) ∈ (fun a : S.Tr (Ψ i) (Ψ j) => a.src) '' (W ∩ W₁) := by rw [h.covers hw.1]; exact hw.2.2
  have k2 : (Ψ₁ (Φ w)).1.2 = Φ w := h3'.right_inv k1
  refine (hΓ w hw.1).trans ((congrArg (mapE D i) k2.symm).trans ?_)
  exact (BundleChartOver.π_eq_iff (D := D i) (D' := D j) _ _).2 ⟨(Ψ₁ (Φ w)).1.1, (Ψ₁ (Φ w)).2, rfl⟩

end Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-! ## 2. The classes of the objects -/

/-- The class of `0_y` in `|ℰ_J|`. -/
def zcls (y : a.S.A.Obj) : (formsFunctor δ).groupoid.OrbitSpace := a.S.Γ (a.S.A.E.toEpGroupoid.π (fiberZero a.S.A.P y))

variable (𝒬) in
/-- The class of `0_p` for a point `p` of a chart. -/
def clsAt (i : CRChart δ 𝒞) (p : i.X.Space) : (formsFunctor δ).groupoid.OrbitSpace := zeroCls (S := 𝒬.construction) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) i p

variable {a}

theorem zcls_eq_of_π_eq {y z : a.S.A.Obj} (h : a.S.A.X.π y = a.S.A.X.π z) : zcls a y = zcls a z := congrArg a.S.Γ (π_fiberZero_eq_of_π_eq h)

theorem π_eq_of_zcls_eq {y z : a.S.A.Obj} (h : zcls a y = zcls a z) : a.S.A.X.π y = a.S.A.X.π z := by
  have h1 := congrArg a.S.A.E.projFunctor.orbitMap (a.S.Γ.injective h)
  have h0 : ∀ y, a.S.A.E.projFunctor.orbitMap (a.S.A.E.toEpGroupoid.π (fiberZero a.S.A.P y)) = a.S.A.X.π y := fun y => congrArg a.S.A.X.π (isSection_fiberZero (P := a.S.A.P) y)
  exact (h0 y).symm.trans (h1.trans (h0 z))

theorem ChartTriv.zcls_eq {x y : a.S.A.Obj} (T : ChartTriv a x) (hy : y ∈ T.V) : zcls a y = clsAt 𝒬 T.i (T.ψ y) := by
  have h0 : a.S.A.P (fiberZero a.S.A.P y) = y := isSection_fiberZero (P := a.S.A.P) y
  refine (T.orbit _ (h0.symm ▸ hy)).trans ?_
  exact congrArg (mapE (S := 𝒬.construction) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) T.i) (apply_zero_eq (S := 𝒬.construction) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) T.iso hy)

/-- **Two points of a chart with the same class differ by an element of the group.** -/
theorem clsAt_eq {i : CRChart δ 𝒞} {p q : i.X.Space} (h : clsAt 𝒬 i p = clsAt 𝒬 i q) : ∃ g : i.X.Grp, g • p = q :=
  zeroCls_eq (S := 𝒬.construction) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) h

/-! ## 3. Trivializations by a given chart -/

/-- **Near every object whose class is in the image of the chart `i` there is a trivialization by this chart.** -/
theorem exists_triv_of_mem {i : CRChart δ 𝒞} {y : a.S.A.Obj} {p : i.X.Space} (h : zcls a y = clsAt 𝒬 i p) : ∃ T : ChartTriv a y, T.i = i := by
  obtain ⟨T⟩ := ChartTriv.nonempty a y
  obtain ⟨f, g, Φ, Φ', U, U', h1, h2, h3⟩ := exists_isLocalIso₂_of_zeroCls (S := 𝒬.construction) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (CRChart.hasBundleTransitions 𝒬 H₃).isBundleTrans
    (Γ := fun w => a.S.Γ (a.S.A.E.toEpGroupoid.π w)) T.iso T.orbit T.mem ((T.zcls_eq T.mem).symm.trans h)
  exact ⟨⟨i, f, g, Φ, Φ', U, U', h1, h2, h3⟩, rfl⟩

/-! ## 4. The functions -/

variable (a) in
/-- The objects whose class is in the image of the chart. -/
def chartDom (i : CRChart δ 𝒞) : Set a.S.A.Obj := {y | ∃ p : i.X.Space, zcls a y = clsAt 𝒬 i p}

variable (a) in
open Classical in
/-- **The function on the objects given by an invariant function on a chart** (`0` off `chartDom`). -/
def pullFn (i : CRChart δ 𝒞) (f : i.X.Space → ℝ) (y : a.S.A.Obj) : ℝ := if h : ∃ p : i.X.Space, zcls a y = clsAt 𝒬 i p then f h.choose else 0

theorem mem_chartDom {x y : a.S.A.Obj} (T : ChartTriv a x) (hy : y ∈ T.V) : y ∈ chartDom a T.i := ⟨_, T.zcls_eq hy⟩

theorem isOpen_chartDom (i : CRChart δ 𝒞) : IsOpen (chartDom a i) := isOpen_iff_mem_nhds.2 fun _ ⟨_, hp⟩ => by
  obtain ⟨T, rfl⟩ := exists_triv_of_mem hp
  exact Filter.mem_of_superset (T.iso.base.isOpen_source.mem_nhds T.mem) fun _ hz => mem_chartDom T hz

theorem isSaturated_chartDom (i : CRChart δ 𝒞) : a.S.A.X.IsSaturated (chartDom a i) := a.S.A.X.isSaturated_iff.2 fun φ ⟨p, hp⟩ =>
  ⟨p, (zcls_eq_of_π_eq (a.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩)).symm.trans hp⟩

theorem pullFn_eq {i : CRChart δ 𝒞} {f : i.X.Space → ℝ} (hf : ∀ (g : i.X.Grp) x, f (g • x) = f x) {y : a.S.A.Obj} {p : i.X.Space} (h : zcls a y = clsAt 𝒬 i p) : pullFn a i f y = f p := by
  have h1 : ∃ p : i.X.Space, zcls a y = clsAt 𝒬 i p := ⟨p, h⟩
  obtain ⟨g, hg⟩ := clsAt_eq (h1.choose_spec.symm.trans h)
  unfold pullFn
  rw [dif_pos h1, ← hf g, hg]

theorem pullFn_of_π_eq (i : CRChart δ 𝒞) (f : i.X.Space → ℝ) {y z : a.S.A.Obj} (h : a.S.A.X.π y = a.S.A.X.π z) : pullFn a i f y = pullFn a i f z := by
  have h1 := zcls_eq_of_π_eq h
  unfold pullFn
  rw [h1]

/-- **These functions belong to the class of the end-blind multisections.** -/
theorem fn_pullFn {i : CRChart δ 𝒞} {f : i.X.Space → ℝ} (h : ChartFn i.X f) (hf : ∀ (g : i.X.Grp) x, f (g • x) = f x) {y : a.S.A.Obj} (hy : y ∈ chartDom a i) : (ebClass a).fn (pullFn a i f) y := by
  obtain ⟨p, hp⟩ := hy
  obtain ⟨T, rfl⟩ := exists_triv_of_mem hp
  obtain ⟨L, hL⟩ := h.blind _ T.i.X.isDiscs_chart
  have he : ∀ z ∈ T.V, pullFn a T.i f z = f (T.ψ z) := fun z hz => pullFn_eq hf (T.zcls_eq hz)
  refine (ebClass_fn_iff T T.i.X.isDiscs_chart).2 ⟨L, T.V, T.iso.base.isOpen_source, T.mem, ?_, fun z hz z' hz' hzz => ?_⟩
  · exact (MPolyfold.IsScSmoothOn.comp h.smooth T.iso.base.isScSmoothOn (mapsTo_univ _ _)).congr fun z hz => (he z hz).symm
  · rw [he z hz, he z' hz']
    exact (hL _ _ hzz).symm

/-! ## 5. The local form -/

variable (a) in
/-- **`β` has the local form near `x`**: near `x` it is a smooth function of finitely many functions `f_j(ψ_j(y))`, where `ψ_j` belongs to a trivialization by a chart near `x`, and
`f_j(p) = F_j((r, e^{-2πiϑ}, (ã, v)), ũ)` near `ψ_j(x)`, with `F_j` smooth on every level (`LevelSmoothOn`) for a compact part of the core of the chart. -/
def HasCoreRep (β : a.S.A.Obj → ℝ) (x : a.S.A.Obj) : Prop := ∃ (m : ℕ) (T : Fin m → ChartTriv a x) (f : ∀ j, (T j).i.X.Space → ℝ) (g : (Fin m → ℝ) → ℝ),
  (∀ j, HasExtForm ((T j).ψ x).down.1 (f j)) ∧ ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 x, β y = g fun j => f j ((T j).ψ y)

theorem hasCoreRep_pullFn {i : CRChart δ 𝒞} {f : i.X.Space → ℝ} (h : ChartFn i.X f) (hf : ∀ (g : i.X.Grp) x, f (g • x) = f x) {y : a.S.A.Obj} (hy : y ∈ chartDom a i) : HasCoreRep a (pullFn a i f) y := by
  obtain ⟨p, hp⟩ := hy
  obtain ⟨T, rfl⟩ := exists_triv_of_mem hp
  refine ⟨1, fun _ => T, fun _ => f, fun v => v 0, fun _ => h.form _ (T.ψ y).down.2, contDiff_apply ℝ ℝ 0, ?_⟩
  filter_upwards [T.iso.base.isOpen_source.mem_nhds T.mem] with z hz using pullFn_eq hf (T.zcls_eq hz)

theorem hasCoreRep_const (c : ℝ) (x : a.S.A.Obj) : HasCoreRep a (fun _ => c) x :=
  ⟨0, fun j => j.elim0, fun j => j.elim0, fun _ => c, fun j => j.elim0, contDiff_const, Eventually.of_forall fun _ => rfl⟩

theorem HasCoreRep.comp {β : a.S.A.Obj → ℝ} {x : a.S.A.Obj} (h : HasCoreRep a β x) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) : HasCoreRep a (fun y => σ (β y)) x :=
  let ⟨m, T, f, g, h1, h2, h3⟩ := h; ⟨m, T, f, fun v => σ (g v), h1, hσ.comp h2, h3.mono fun _ hy => congrArg σ hy⟩

theorem HasCoreRep.congr {β β' : a.S.A.Obj → ℝ} {x : a.S.A.Obj} (h : HasCoreRep a β x) (he : ∀ᶠ y in 𝓝 x, β' y = β y) : HasCoreRep a β' x :=
  let ⟨m, T, f, g, h1, h2, h3⟩ := h; ⟨m, T, f, g, h1, h2, by filter_upwards [h3, he] with y a b using b.trans a⟩

theorem HasCoreRep.comp₂ {β β' : a.S.A.Obj → ℝ} {x : a.S.A.Obj} (h : HasCoreRep a β x) (h' : HasCoreRep a β' x) {σ : ℝ → ℝ → ℝ} (hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 q.2) : HasCoreRep a (fun y => σ (β y) (β' y)) x := by
  obtain ⟨m, T, f, g, h1, h2, h3⟩ := h
  obtain ⟨m', T', f', g', h1', h2', h3'⟩ := h'
  let F : ∀ j : Fin (m + m'), (Σ T : ChartTriv a x, T.i.X.Space → ℝ) := Fin.addCases (fun j => ⟨T j, f j⟩) fun j => ⟨T' j, f' j⟩
  have e1 : ∀ j, F (Fin.castAdd m' j) = ⟨T j, f j⟩ := fun j => Fin.addCases_left _
  have e2 : ∀ j, F (Fin.natAdd m j) = ⟨T' j, f' j⟩ := fun j => Fin.addCases_right _
  refine ⟨m + m', fun j => (F j).1, fun j => (F j).2, fun v => σ (g fun j => v (Fin.castAdd m' j)) (g' fun j => v (Fin.natAdd m j)), fun j => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · change HasExtForm ((F (Fin.castAdd m' j)).1.ψ x).down.1 (F (Fin.castAdd m' j)).2; rw [e1]; exact h1 j
    · change HasExtForm ((F (Fin.natAdd m j)).1.ψ x).down.1 (F (Fin.natAdd m j)).2; rw [e2]; exact h1' j
  · exact hσ.comp ((h2.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)).prodMk (h2'.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)))
  · filter_upwards [h3, h3'] with y a1 a2
    rw [a1, a2]
    have k1 : (fun j => f j ((T j).ψ y)) = fun j => (F (Fin.castAdd m' j)).2 ((F (Fin.castAdd m' j)).1.ψ y) := funext fun j => by rw [e1]
    have k2 : (fun j => f' j ((T' j).ψ y)) = fun j => (F (Fin.natAdd m j)).2 ((F (Fin.natAdd m j)).1.ψ y) := funext fun j => by rw [e2]
    rw [k1, k2]

/-- **Neighbourhoods which do not see the ends**: every object `x` is in the domain of a chart with functions `f_i ≥ 0` as in `exists_chartFns`; a common zero of the functions is in the orbit of `x`. -/
theorem exists_fns (x : a.S.A.Obj) : ∃ (i : CRChart δ 𝒞) (ι : Type) (f : ι → a.S.A.Obj → ℝ), x ∈ chartDom a i ∧ (∀ k y, 0 ≤ f k y) ∧ (∀ k, f k x = 0) ∧ (∀ k y z, a.S.A.X.π y = a.S.A.X.π z → f k y = f k z) ∧
    (∀ k, ∀ y ∈ chartDom a i, (ebClass a).fn (f k) y ∧ HasCoreRep a (f k) y) ∧ ∀ y ∈ chartDom a i, (∀ k, f k y = 0) → a.S.A.X.π y = a.S.A.X.π x := by
  obtain ⟨T⟩ := ChartTriv.nonempty a x
  obtain ⟨X, ⟨hX, h1, ⟨D⟩⟩, -, ⟨e⟩⟩ := (h𝒞.and holdsForSmall_crData).exists_chart (ChartData.obj (T.ψ x)).1
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  let i : CRChart δ 𝒞 := ⟨X, hX, h1, D⟩
  have hi : zcls a x = clsAt 𝒬 i i.X.centerPt := by
    have h2 : (buildings δ).π (ChartData.obj (T.ψ x)) = (buildings δ).π (ChartData.obj i.X.centerPt) := ((namedBuildings_π_eq_iff _ _ _ _ _).2 ⟨Φ.symm.trans e⟩).symm
    obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 h2
    let b : (T.i.X.uniformizer T.i.full).Trans (i.X.uniformizer i.full) := ⟨T.ψ x, φ, i.X.centerPt, hs, ht⟩
    exact (T.zcls_eq T.mem).trans (zeroCls_eq_of_trans (S := 𝒬.construction) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (i := T.i) (j := i) b)
  obtain ⟨ι, f, f1, f2, f3, f4, f5⟩ := exists_chartFns i.X
  refine ⟨i, ι, fun k => pullFn a i (f k), ⟨_, hi⟩, fun k y => ?_, fun k => (pullFn_eq (f4 k) hi).trans (f3 k), fun k y z h => pullFn_of_π_eq i _ h, fun k y hy => ⟨fn_pullFn (f1 k) (f4 k) hy, hasCoreRep_pullFn (f1 k) (f4 k) hy⟩, ?_⟩
  · change 0 ≤ pullFn a i (f k) y
    unfold pullFn
    split_ifs
    · exact f2 k _
    · exact le_rfl
  · rintro y ⟨p, hp⟩ h
    have h6 : p = i.X.centerPt := f5 p fun k => (pullFn_eq (f4 k) hp).symm.trans (h k)
    exact π_eq_of_zcls_eq (hp.trans (by rw [h6, hi]))

end SFT
