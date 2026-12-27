import SFT.Orientation.BuildingNecks
import SFT.Orientation.FillShift
import SFT.Orientation.PathGlue
import SFT.SectionIndex.GermIndex
import SFT.Filler.SectionFredholm

/-!
# The path to the linearization at a point near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3, §18.4.

* `neBot_rayPts`: there are points with positive gluing parameters at all necks arbitrarily near a building.
* `isNeckModel_choice`: the cylinders over the periodic orbits, with the operators of order zero of `NeckChoice`, are models of the necks.
* **`BuildingNecks.eventually_path`**: for `v` near `0` with positive gluing parameters `Df(v)` is a Fredholm operator, there is a path of Fredholm operators to it from the operator with the necks of the models, and the orientation carried along the path is the one given by a stabilization which is good at `0`.
* **`BuildingNecks.eventually_pathNear`**: the corresponding `PathNear` with the total gluing maps of a filler.
* `IsFilledSection.exists_isFredholm`: `Df(0)` is a Fredholm operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Orientation

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]

/-- **A path of Fredholm operators from `T₀` to `T₁` which carries the orientations of `T` as the stabilization `𝒮`**: `T₀` is `T` up to a compact operator, `𝒮` is good at `T₁`, and for all data `d` of a filler for `T₁` the orientation `o` of `T`, continued along the path, is `Stab.move o`, and it is read by the total gluing maps as
`o' ⊕ (1 ⊗ 1*)`. -/
def GoodPath (T : FredholmOp E F) (T₀ T₁ : E →L[ℝ] F) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T) : Prop :=
  ∃ (S : unitInterval → E →L[ℝ] F) (_ : Continuous S) (_ : S 0 = T₀) (_ : S 1 = T₁) (hF : ∀ t, (S t).IsFredholm), ∀ d : FillData (S 1), ∃ (κ : Cpt T ⟨S 0, hF 0⟩) (h' : 𝒮.Good ⟨S 1, hF 1⟩), ∀ o : Or T,
    ∃ w : ∀ t, Or (⟨S t, hF t⟩ : FredholmOp E F), IsOrn (fun t => (⟨S t, hF t⟩ : FredholmOp E F)) w ∧ w 0 = tr κ o ∧ w 1 = Stab.move h𝒮 h' o ∧
      conjOr d.totA d.totG (d.tot_intertwines (hF 1)) (Stab.move h𝒮 h' o) = sumRay (d.orn (hF 1) (w 1)) (unitOr d.isIso_isoOp)

/-- **The gluing map `M`**: along such a path, for data `d` of a filler for `T₁`, there is a `PathNear` with the total gluing maps `d.totA`, `d.totG`, from `T` to `L ⊕ Φ`, `L` the linearization on the model. Its path ends at `T₁`, and its map is `o ↦ o' ⊕ (1 ⊗ 1*)`, `o'` the orientation which the filler gives from `Stab.move o`. -/
theorem GoodPath.exists_pathNear {T : FredholmOp E F} {T₀ T₁ : E →L[ℝ] F} {𝒮 : Stab E F A₀ B₀} {h𝒮 : 𝒮.Good T} (h : GoodPath T T₀ T₁ 𝒮 h𝒮) (d : FillData T₁) :
    ∃ (hF : T₁.IsFredholm) (M : PathNear d.totA d.totG T (prodOp (d.resOp hF) d.isoOp)) (h' : 𝒮.Good ⟨T₁, hF⟩), (M.path 0).1 = T₀ ∧ (M.path 1).1 = T₁ ∧ ∀ o : Or T, M.map o = sumRay (d.orn hF (Stab.move h𝒮 h' o)) (unitOr d.isIso_isoOp) := by
  obtain ⟨S, hS, rfl, rfl, hF, h1⟩ := h
  obtain ⟨κ, h', h2⟩ := h1 d
  let P : C(unitInterval, FredholmOp E F) := ⟨fun t => ⟨S t, hF t⟩, hS.subtype_mk _⟩
  refine ⟨hF 1, PathNear.ofFill P κ d, h', rfl, rfl, fun o => ?_⟩
  obtain ⟨w, w1, w2, w3, -⟩ := h2 o
  refine (PathNear.map_ofFill P κ d w1 w2).trans ?_
  rw [w3]

theorem ends_fill_near' {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n} (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
    {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} {r' : ∀ n, F →L[ℝ] Y n} {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} {A : ι → 𝒩 → E →L[ℝ] F} {Q : ι → 𝒩 → F →L[ℝ] F}
    (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0)) {T : FredholmOp E F} (h : FillNecks T.1 D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (hE : SurfaceEnds T.1 D ψ e e' r)
    {S₁ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T.1 (A i) (Q i)‖) l (𝓝 0)) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ i in l, GoodPath T (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1 (S₁ i) 𝒮 h𝒮 := ends_fill_near hD hψ h hR hE hS 𝒮 h𝒮

end SFT.Orientation

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h}

/-! ## 1. Points with positive gluing parameters -/

variable (X 𝒜 h) in
/-- All gluing parameters equal to `1`. -/
def rayDir : (KSrc X 𝒜 h) 1 := ((fun _ => (1 : ℝ), (fun _ => (1 : ℂ), 0)), 0)

theorem toBase_rayDir : (KSrc X 𝒜 h).toBase 1 (rayDir X 𝒜 h) = ((fun _ => (1 : ℝ), (fun _ => (1 : ℂ), 0)), 0) := by
  refine (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase _ 1 _) ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase _ 1 _) ?_)))) (ScBanach.const_toBase _ 1 _))
  exact map_zero _

/-- **There are points with positive gluing parameters arbitrarily near the building.** -/
theorem neBot_rayPts {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (h0 : 0 ∈ U) : (𝓝[rayPts U] (0 : (KSrc X 𝒜 h) 1)).NeBot := by
  have t1 : Tendsto (fun t : ℝ => t • rayDir X 𝒜 h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • rayDir X 𝒜 h) (𝓝 0) (𝓝 ((0 : ℝ) • rayDir X 𝒜 h)) := (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨G, hG, e⟩ := hU.relOpen
  have h0' : (0 : (KSrc X 𝒜 h) 0) ∈ G := (e ▸ h0 : (0 : (KSrc X 𝒜 h) 0) ∈ G ∩ kquad X 𝒜 h).1
  have t2 : Tendsto (fun t : ℝ => (KSrc X 𝒜 h).toBase 1 (t • rayDir X 𝒜 h)) (𝓝[>] 0) (𝓝 0) := by
    have := (((KSrc X 𝒜 h).toBase 1).continuous.tendsto 0).comp t1
    rwa [map_zero] at this
  refine (tendsto_nhdsWithin_iff.2 ⟨t1, ?_⟩).neBot
  filter_upwards [t2.eventually (hG.mem_nhds h0'), self_mem_nhdsWithin] with t ht (hp : 0 < t)
  have e1 : (KSrc X 𝒜 h).toBase 1 (t • rayDir X 𝒜 h) = ((fun _ => t * 1, (fun _ => t • (1 : ℂ), t • 0)), t • 0) := by rw [map_smul, toBase_rayDir]; rfl
  have e2 : kerIncl X 𝒜 h 0 (t • (0 : (kerSp X 𝒜 h) 0)) = 0 := by rw [smul_zero, map_zero]
  refine ⟨?_, fun z => ?_, fun j => ?_⟩
  · rw [e]
    refine ⟨ht, fun m => ?_⟩
    rw [e1]
    change 0 ≤ t * 1
    rw [mul_one]; exact hp.le
  · rw [e1]
    change ((kerIncl X 𝒜 h 0 (t • 0)).1.1 z).2.2.2 = 0
    rw [e2]; rfl
  · change evN X (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (t • rayDir X 𝒜 h))) j ∈ rayP X j
    rw [e1]
    cases j with
    | inl z => change 0 < t * 1; rw [mul_one]; exact hp
    | inr e => change 0 < (t • (1 : ℂ)).re ∧ (t • (1 : ℂ)).im = 0; simpa using hp

/-! ## 2. The model of a neck -/

theorem isNeckModel_choice {g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (S : ∀ j, NeckChoice C g j) (j : Pr X.B) :
    IsNeckModel (mdD (fun j => (S j).T) j) (mdN S j) (mdC 1 (fun j => (S j).T) j) (mdC 0 (fun j => (S j).T) j) (eta₂ (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + 1) (wdN_nonneg (fun j => (S j).T) j)) :=
  isNeckModel_cut isEndCut_endCut (S j).T.S.2.2 (neckMatrix_cut X.hβ) ((framePairs_neck (fun j => (S j).T) 0).pos j) ((framePairs_neck (fun j => (S j).T) 0).gap j) (S j).T.S.2.1 ((S j).𝔏.isAverage _ _ _)

/-! ## 3. The path -/

namespace BuildingNecks

variable {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {U : Set ((KSrc X 𝒜 h) 0)} (B : BuildingNecks C f U)

/-- The extensions of the forms at the necks. -/
def extF (j : Pr X.B) : mdP (fun j => (B.S j).T) 0 j →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L (B.T₁ j).pairF (B.T₂ j)

/-- The restrictions of the sections to the necks. -/
def resE (j : Pr X.B) : (KSrc X 𝒜 h) 0 →L[ℝ] mdP (fun j => (B.S j).T) 1 j := (B.T₁ j).pairR (B.T₂ j) ∘L secRest X 𝒜 h

/-- The operator `Df(0)` with the necks of the models, for the lengths of the necks at the point `v`. -/
def mdlOp [DecidableEq (Pr X.B)] (T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)) (v : (KSrc X 𝒜 h) 1) : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) :=
  surfOp T (fun j => (isNeckModel_choice B.S j).isCompact) B.extF B.resE fun j => lenK B.S v j

set_option maxHeartbeats 2000000 in
/-- **The linearization at a point near the building.** Let `Df(0)` be a Fredholm operator and `𝒮` a stabilization which is good at `Df(0)`. For `v` near `0` with positive gluing parameters there is a path of Fredholm operators to `Df(v)` from the operator with the necks of the models; `𝒮` is good at `Df(v)`, and for all data `d` of a
filler for `Df(v)` the orientation `o` of `Df(0)`, continued along the path, is `Stab.move o`, and it is read by the total gluing maps as `o' ⊕ (1 ⊗ 1*)`. -/
theorem eventually_path [DecidableEq (Pr X.B)] {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = dF f U 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ v in 𝓝[rayPts U] 0, GoodPath T (B.mdlOp T v).1 (dF f U v) 𝒮 h𝒮 := by
  have h1 : FillNecks T.1 (mdD fun j => (B.S j).T) (mdN B.S) (mdC 1 fun j => (B.S j).T) (mdC 0 fun j => (B.S j).T) (fun j => secJ B.Φ ∘L (B.T₁ j).pairE (B.T₂ j)) B.extF B.resE
    (fun j => (B.Q₁ j).pairQ (B.Q₂ j) ∘L ((frI 𝒜 h).symm : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)) (𝓝[rayPts U] 0) (fun v j => lenK B.S v j) (fun v => ordK B.S B.M v) fun v => chgK B.S B.M v := hT ▸ B.necks
  have h2 : SurfaceEnds T.1 (mdD fun j => (B.S j).T) (mdC 1 fun j => (B.S j).T) (fun j => secJ B.Φ ∘L (B.T₁ j).pairE (B.T₂ j)) B.extF B.resE := hT ▸ B.ends
  have h3 : Tendsto (fun v => ‖dF f U v - fillLim T.1 (ordK B.S B.M v) (chgK B.S B.M v)‖) (𝓝[rayPts U] 0) (𝓝 0) := hT ▸ B.near
  have h4 : ∀ (j : Pr X.B) (g : mdP (fun j => (B.S j).T) 0 j →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L mdC 0 (fun j => (B.S j).T) j R‖) atTop (𝓝 0) := fun j g => tendsto_functional_cutE isEndCut_endCut g
  exact ends_fill_near' (isNeckModel_choice B.S) h4 h1 B.len h2 h3 𝒮 h𝒮

/-- **The gluing map `M` at a point near the building**, with the total gluing maps of the filler: `(d.totA v).1 = d.p v`, `(d.totA v).2 = v - d.p v`. -/
theorem eventually_pathNear [DecidableEq (Pr X.B)] {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = dF f U 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ v in 𝓝[rayPts U] 0, ∀ d : FillData (dF f U v), ∃ (hF : (dF f U v).IsFredholm) (M : PathNear d.totA d.totG T (SFT.Orientation.prodOp (d.resOp hF) d.isoOp)) (h' : 𝒮.Good ⟨dF f U v, hF⟩),
      (M.path 0).1 = (B.mdlOp T v).1 ∧ (M.path 1).1 = dF f U v ∧ ∀ o : Or T, M.map o = sumRay (d.orn hF (Stab.move h𝒮 h' o)) (unitOr d.isIso_isoOp) :=
  (B.eventually_path hT 𝒮 h𝒮).mono fun _ hv d => hv.exists_pathNear d

end BuildingNecks

/-! ## 4. The linearization at the building is a Fredholm operator -/

variable {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- **`Df(0)` is a Fredholm operator**, for a filled section `f` at a building of all classes; the building need not be a solution. -/
theorem IsFilledSection.exists_isFredholm (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsFilledSection Fc D f W s₂) :
    ∃ W₀ ⊆ W, IsOpen W₀ ∧ kcen X 𝒜 h ∈ W₀ ∧ ∀ U : Set ((KSrc X 𝒜 h) 0), IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U → 0 ∈ U → (∀ v ∈ U, kcen X 𝒜 h + v ∈ W₀) → (dF f U 0).IsFredholm := by
  obtain ⟨G⟩ := nonempty_gaugeOps Fc
  obtain ⟨W', w1, S, hS, hd, h1, -⟩ := exists_isReadSection hf G
  obtain ⟨W₀, a1, a2, a3, a4⟩ := exists_isConjugateToBasicGerm_kcen hB h1
  obtain ⟨q1, q2⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) a1
  have h0 : (0 : (KSrc X 𝒜 h) 0) ∈ {v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h := ⟨by change kcen X 𝒜 h + 0 ∈ W₀; rwa [add_zero], fun _ => le_rfl⟩
  have hd' : ∀ p ∈ W₀ ∩ kquad X 𝒜 h, GaugeDom C S p := fun p hp => hd p ⟨a3 hp.1, hp.2⟩
  have hsm : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := mem_smooth_kcen hf.smooth hf.cen_mem
  have e0 : G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h)) = f (kcen X 𝒜 h) := (G.tgt_kcen 0 _).2
  have c1 := G.isConjugateToBasicGerm a1 hS hd' q1 h0 (kcen_smooth X 𝒜 h) q2 (f := f) (s := fun _ => f (kcen X 𝒜 h)) (by simpa only [e0] using a4)
  obtain ⟨w, hw⟩ := ((mapBundle 𝒜 h).sp 2 le_rfl).mem_smooth_iff.1 hsm 1
  have hws : (w : ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).shift.smooth := by
    refine (ScScale.mem_smooth_iff _).2 fun m => ?_
    obtain ⟨z, hz⟩ := ((mapBundle 𝒜 h).sp 2 le_rfl).mem_smooth_iff.1 hsm (m + 1)
    refine ⟨z, ((mapBundle 𝒜 h).sp 2 le_rfl).toBase_injective 1 ?_⟩
    exact (((mapBundle 𝒜 h).sp 2 le_rfl).shift_toBase m z).symm.trans (hz.trans hw.symm)
  refine ⟨W₀, a3.trans w1, a1, a2, fun U hU h0U hUW => ?_⟩
  have hsub : U ⊆ {v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h := fun v hv => ⟨hUW v hv, by obtain ⟨O, -, e⟩ := hU.relOpen; exact (e ▸ hv : v ∈ O ∩ kquad X 𝒜 h).2⟩
  have hm : MapsTo (fun v => kcen X 𝒜 h + v) U (W₀ ∩ kquad X 𝒜 h) := fun v hv => q2 (hsub hv)
  have sp : IsScSmooth (E := KSrc X 𝒜 h) (F := ((mapBundle 𝒜 h).sp 2 le_rfl).shift) U fun v => G.tgt (kcen X 𝒜 h + v) 1 w :=
    G.isScSmooth_tgt_one a1 (fun p hp => (hd' p hp).1) hU (kcen_smooth X 𝒜 h) hm (isScSmooth_const_of_mem_smooth hU.isScDomain hws)
  have pl : IsScPlus (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => -G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h)) := by
    refine (IsScPlus.iff_exists hU.isScDomain).2 ⟨fun v => -G.tgt (kcen X 𝒜 h + v) 1 w, ?_, fun v _ => ?_⟩
    · exact sp.neg hU.isScDomain
    · rw [map_neg, ← hw]
      exact congrArg Neg.neg ((G.tgt (kcen X 𝒜 h + v)).toBase_comm 1 w)
  have sf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v) := hf.isScSmooth_tr hU fun v hv => w1 (a3 (hUW v hv))
  have k0 : (fun v => f (kcen X 𝒜 h + v) - G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h))) 0 = 0 := by
    change f (kcen X 𝒜 h + 0) - G.tgt (kcen X 𝒜 h + 0) 0 (f (kcen X 𝒜 h)) = 0
    rw [add_zero, (G.tgt_kcen 0 _).1, sub_self]
  have sk : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v) - G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h)) := by
    have := sf.add hU.isScDomain (pl.isScSmooth hU.isScDomain)
    simpa only [sub_eq_add_neg] using this
  -- the conjugation on the smaller set
  obtain ⟨d⟩ := isConjugateToBasicGerm_iff_nonempty.1 c1
  have c2 : HasConjIndex (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v) - G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h))) _ := HasConjIndex.of_subset ⟨d, rfl⟩ q1 h0 hU hsub h0U
  have c3 := (c2.fredholmIndex_eq hU h0U sk k0).1
  have z1 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have c4 := isFredholm_scDeriv_sub hU.isScDomain sk pl (z := 0) (by rw [z1]; exact h0U) (by rw [z1]; exact (ScScale.mem_smooth_iff _).2 fun m => ⟨0, map_zero _⟩) c3
  simpa only [sub_neg_eq_add, sub_add_cancel] using c4

end SFT.Filler
