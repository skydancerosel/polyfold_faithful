import SFT.Orientation.VariationsFaceDelta
import SFT.Orientation.RemovePoints

/-!
# The map which gives up constraints, and the glued elements as a linear map, near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `y` be a building near a face, in a chart `X'` centred at a point of the face, under the conditions `NearFaceCon`.

* `exists_linear_of_closed`: a linear choice from a relation which is closed under linear combinations.
* **`CentreSetup.NearFaceCon.exists_glueTheta`**: the isomorphism `Θ` which gives up the constraints at the points on trivial cylinders. It keeps the levels at the anchors of all floors of `X'` and is compatible with the orientations.
* **`CentreSetup.NearFaceCon.exists_linear_glued`**: the glued elements are a linear map of the direction at `y`, and satisfy all constraints of `X'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)



/-- **A linear choice.** If a relation `P` is closed under linear combinations and every `y` is related to some `w`, then there is a linear map `G` with `P y (G y)`. -/
theorem exists_linear_of_closed {Y W : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup W] [Module ℝ W] {P : Y → W → Prop} (h : ∀ (y y' : Y) (w w' : W) (c : ℝ), P y w → P y' w' → P (y + c • y') (w + c • w')) (hP : ∀ y, ∃ w, P y w) : ∃ G : Y →ₗ[ℝ] W, ∀ y, P y (G y) := by
  have h0 : P 0 0 := by
    obtain ⟨w, hw⟩ := hP 0
    have h1 := h 0 0 w w (-1) hw hw
    rwa [smul_zero, add_zero, neg_one_smul, add_neg_cancel] at h1
  let R : Submodule ℝ (Y × W) :=
    { carrier := {x | P x.1 x.2}
      zero_mem' := h0
      add_mem' := fun {x x'} h1 h2 => by
        have h3 := h _ _ _ _ 1 h1 h2
        rwa [one_smul, one_smul] at h3
      smul_mem' := fun c x h1 => by
        have h3 := h _ _ _ _ c h0 h1
        rwa [zero_add, zero_add] at h3 }
  let π : R →ₗ[ℝ] Y := LinearMap.fst ℝ Y W ∘ₗ R.subtype
  have hπ : Surjective π := fun y => by
    obtain ⟨w, hw⟩ := hP y
    exact ⟨⟨(y, w), hw⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  refine ⟨LinearMap.snd ℝ Y W ∘ₗ R.subtype ∘ₗ σ, fun y => ?_⟩
  have h1 : (σ y).1.1 = y := congrArg (fun L : Y →ₗ[ℝ] Y => L y) hσ
  have h2 : P (σ y).1.1 (σ y).1.2 := (σ y).2
  rwa [h1] at h2

variable {S C} {hc : S.T.i.X.floorLev.cyl = ∅} {j : Fin (X'.B.top + 1)} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]

/-! ## 1. The map which gives up the constraints on the trivial cylinders -/

/-- **The map `Θ` at a building near the face.** It gives up the constraints at the points of `X'` on trivial cylinders. It has the form `Θ (v, w) = (π v, w + K v)`, keeps the shift and the levels for the anchors of all floors of `X'`, and takes the orientation with these constraints to the one without them. The values of `K` at the points `z_q` are those of `½ j Y`, as `NearFaceCon.exists_glueDelta` asks. -/
theorem CentreSetup.NearFaceCon.exists_glueTheta (h : S.NearFaceCon C hc j) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V)
    (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) (hW' : (endSystem δ S.T.i.X.hB).pts ⊆ C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z})
    (c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h D₀' (le_refl 2) 0 V) X₁) (c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h D₀' (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂) :
    ∃ (K : NeckVars X'.𝓕 p₀' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)) (Θ : X₂ ≃L[ℝ] X₁)
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (c'.op (varCol S.𝒜 S.h S.𝒪.hasOrbitEnds D₀' (le_refl 2) 0 C.glVar hW') (floorMapOp S.𝒜 S.h S.𝒪.hasOrbitEnds D₀' (le_refl 2) 0)) (c.op (varCol S.𝒜 S.h S.𝒪.hasOrbitEnds D₀' (le_refl 2) 0 𝒱 hW) (floorMapOp S.𝒜 S.h S.𝒪.hasOrbitEnds D₀' (le_refl 2) 0))),
      (∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + K (c'.incl x).1)) ∧
      (∀ w, Θ (cutShift c' (floorShiftMap S.𝒜 S.h D₀' (le_refl 2) 0 (S.glLevels C hc j)) w) = cutShift c (floorShiftMap S.𝒜 S.h D₀' (le_refl 2) 0 (S.glLevels C hc j)) w) ∧
      (∀ (ju : Fin (X'.B.top + 1)) x, (S.glLevels C hc ju).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (c.incl (Θ x)).2 = (S.glLevels C hc ju).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (c'.incl x).2) ∧
      (∀ v (Y : S.T.i.X.Srf.S → E2), SmoothVectorField Y → (∀ x ∈ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt, Y x = 0) → IsDbar S.T.i.X.Srf.j Y (C.glVar.A v - 𝒱.A (DomainVar.proj 𝒱 C.glVar v)).val →
        ∀ p, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h D₀' (le_refl 2) 0 (K v) p = (S.glFree C X'.cylF X'.cylF_subset).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u p ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C X'.cylF X'.cylF_subset).pt p) (Y ((S.glFree C X'.cylF X'.cylF_subset).pt p)))) ∧
      ∀ o : Or (floorMapOp S.𝒜 S.h S.𝒪.hasOrbitEnds D₀' (le_refl 2) 0), glue hΘ (floorOrFree S.𝒜 S.h S.𝒪.hasOrbitEnds D₀' (le_refl 2) 0 C.glVar (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) hW' h.trans h.transFree c' o) = floorOr S.𝒜 S.h S.𝒪.hasOrbitEnds D₀' (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW h.trans c o := by
  classical
  let _ : Unique (Fin (S.T.i.X.B.top + 1)) := ⟨⟨0⟩, fun _ => S.subsingleton_floor.elim _ _⟩
  let T : Set S.T.i.X.Srf.S := ⋃ i : Fin (X'.B.top + 1), S.glPoint C '' (X'.A.Υ i : Set (NodedSurface.sigma X'.Y).S)
  have hT : T.Finite := finite_iUnion fun i => (X'.A.Υ i).finite_toSet.image _
  have hsub : ∀ (i : Fin (X'.B.top + 1)), (((X'.A.Υ i).image (S.glPoint C) : Finset S.T.i.X.Srf.S) : Set S.T.i.X.Srf.S) ⊆ T := fun i => by
    rw [Finset.coe_image]; exact subset_iUnion (fun i : Fin (X'.B.top + 1) => S.glPoint C '' (X'.A.Υ i : Set (NodedSurface.sigma X'.Y).S)) i
  have hPT : ∀ z, (S.glFree C X'.cylF X'.cylF_subset).pt z ∉ T := fun z hz => by
    obtain ⟨i, x, h1, h2⟩ := mem_iUnion.1 hz
    have hzK := X'.cylF_subset z.2
    exact (X'.con z hzK).2.1 i (S.glPoint_injOn C (off_anchor h1).1 (off_con hzK).1 h2 ▸ h1)
  obtain ⟨K, Θ, hΘ, h1, h2, -, h4, h5, h6⟩ := exists_removePoints S.𝒜 S.h S.𝒪.hasOrbitEnds D₀' (le_refl 2) 0 𝒱 C.glVar (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) hW hW' h.finite h.marked (fun p => Or.inr ⟨p, rfl⟩) h.notMem h.hol hT hPT (fun _ => hsub j) (fun z => hsub _) h.trans h.transFree c c'
  exact ⟨K, Θ, hΘ, h1, h2, fun ju x => h4 (S.glLevels C hc ju) (fun _ => hsub ju) x, fun v Y a1 a2 a3 p => (h5 v Y a1 a2 a3 p).2, h6⟩

/-! ## 2. The glued elements depend linearly on the direction -/

set_option maxHeartbeats 1600000 in
/-- **The glued elements as a linear map of the direction.** For a direction `q` at `y`, `t = Df(q)` the derivative of the transition to `X'`, the element `G q` of the glued family has the variation of the glued surface in the direction `t`, is related to the variables of `q` in the chart centred at `y`, satisfies the constraints which are kept and those which are given up, and has the level `0`. At all points off the discs its value is the derivative of the glued map in the direction `t`, up to the shift `ds_j(ṙ)` of the floor `j`; so for any two floors of `X'` the difference of the levels is `ds_{j_u}(ṙ) - ds_{j_v}(ṙ)`. -/
theorem CentreSetup.NearFaceCon.exists_linear_glued (h : S.NearFaceCon C hc j) (hr : ∀ l, p₀'.1.1 l ≠ 0) (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) :
    ∃ G : S.Src 0 →ₗ[ℝ] NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2), ∀ q, (G q).1 = X'.glPar p₀' (S.dtrG C (S.Dgc q)) ∧
      IsRelated S.𝒜 S.h D₀' S.D₀ (le_refl 2) 0 S.T.i.X.B.special C.glVar S.T.i.X.𝓕.domainVar (S.glLevels C hc j) (G q) (S.var N q) 1 ∧
      (S.glCon C hc X'.keptF_subset X'.lev_keptF j).con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (G q).2 = 0 ∧ (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h D₀' (le_refl 2) 0 (G q).2 = 0 ∧
      (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (G q).2 = 0 ∧
      (∀ p : S.Corr C, S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 (G q).2) = X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) + (-X'.shDer p₀'.1.1 j (S.dtrG C (S.Dgc q)).1.1, 0)) ∧
      ∀ (ju jv : Fin (X'.B.top + 1)) (i : Fin (S.T.i.X.B.top + 1)), levDiff S.𝒜 S.h D₀' (le_refl 2) 0 (S.glLevels C hc ju) (S.glLevels C hc jv) i (G q).2 = X'.shDer p₀'.1.1 ju (S.dtrG C (S.Dgc q)).1.1 - X'.shDer p₀'.1.1 jv (S.dtrG C (S.Dgc q)).1.1 := by
  let t : S.Src 0 →L[ℝ] X'.Sp 0 := S.dtrG C ∘L S.Dgc
  let P : S.Src 0 → NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2) → Prop := fun q w => w.1 = X'.glPar p₀' (t q) ∧
      IsRelated S.𝒜 S.h D₀' S.D₀ (le_refl 2) 0 S.T.i.X.B.special C.glVar S.T.i.X.𝓕.domainVar (S.glLevels C hc j) w (S.var N q) 1 ∧
      (S.glCon C hc X'.keptF_subset X'.lev_keptF j).con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w.2 = 0 ∧ (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w.2 = 0 ∧
      ∀ p : S.Corr C, S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 w.2) = X'.glDer p₀' p.1.1 (t q) + (-X'.shDer p₀'.1.1 j (t q).1.1, 0)
  have hsh : ∀ x y : X'.Sp 0, ∀ c : ℝ, X'.shDer p₀'.1.1 j (x + c • y).1.1 = X'.shDer p₀'.1.1 j x.1.1 + c * X'.shDer p₀'.1.1 j y.1.1 := fun x y c => (map_add (X'.shDer p₀'.1.1 j) x.1.1 (c • y.1.1)).trans (congrArg (_ + ·) (map_smul (X'.shDer p₀'.1.1 j) c y.1.1))
  have hex : ∀ q, ∃ w, P q w := fun q => by
    have hno := S.notMem_glLevels_cyl C hc j
    obtain ⟨w₁, b1, b2, b3, b4, -, r', b5, b6⟩ := S.exists_related_glued C (𝓁 := S.glLevels C hc j) (𝒦 := (S.glCon C hc X'.keptF_subset X'.lev_keptF j)) (𝓁u := S.glLevels C hc j) (𝓁v := S.glLevels C hc j) rfl D₀' hr
      (fun z => S.glPoint_notMem_special C (X'.keptF_subset z.2)) h.trans (fun p _ h => absurd h (hno _)) (S.conFrom_glCon C hc X'.keptF_subset X'.lev_keptF j) rfl rfl rfl rfl (S.anchorsFrom_glLevels C hc j 0) (S.anchorsFrom_glLevels C hc j 0) hN q
    exact ⟨w₁, b1, b2, b3, b4, fun p => by rw [b6 p (hno _), b5 _ j (S.anchorsFrom_glLevels C hc j _)]; rfl⟩
  have hcl : ∀ (q q' : S.Src 0) (w w' : NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)) (c : ℝ), P q w → P q' w' → P (q + c • q') (w + c • w') := by
    rintro q q' w w' c ⟨a1, ⟨r, a2⟩, a3, a4, a5⟩ ⟨b1, ⟨r', b2⟩, b3, b4, b5⟩
    refine ⟨?_, ⟨r + c • r', ?_⟩, ?_, ?_, fun p => ?_⟩
    · change w.1 + c • w'.1 = _
      rw [a1, b1, map_add, map_smul, map_add, map_smul]
    · rw [map_add, map_smul]; exact a2.add_smul c b2
    · change (S.glCon C hc X'.keptF_subset X'.lev_keptF j).con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (w.2 + c • w'.2) = 0
      rw [map_add, map_smul, a3, b3, smul_zero, add_zero]
    · change (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (w.2 + c • w'.2) = 0
      rw [map_add, map_smul, a4, b4, smul_zero, add_zero]
    · change S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 (w.2 + c • w'.2)) = _
      rw [map_add, map_smul, map_add, map_smul, a5, b5, map_add t, map_smul t, hsh, ← ChartData.glDerL_apply, ← ChartData.glDerL_apply, ← ChartData.glDerL_apply, map_add, map_smul, smul_add]
      have e : ((-(X'.shDer p₀'.1.1 j (t q).1.1 + c * X'.shDer p₀'.1.1 j (t q').1.1), 0) : ℝ × RN X'.N) = (-X'.shDer p₀'.1.1 j (t q).1.1, 0) + c • (-X'.shDer p₀'.1.1 j (t q').1.1, 0) := by
        refine Prod.ext ?_ (by simp)
        change _ = _ + c * _; ring
      rw [e]; abel
  obtain ⟨G, hG⟩ := exists_linear_of_closed hcl hex
  refine ⟨G, fun q => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hG q
  refine ⟨a1, a2, a3, S.glFree_con C X'.cylF_subset hr D₀' q a5, a4, a5, fun ju jv i => ?_⟩
  let ξ : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ) := fun y => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) y (G q).2
  have hξ : ∀ p : S.Corr C, X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) = S.cvG C p.1.2 (ξ p.1.2) + (X'.shDer p₀'.1.1 j (t q).1.1, 0) := fun p => by
    have e : ∀ (A : ℝ × RN X'.N) (x : ℝ), A = A + (-x, 0) + (x, 0) := fun A x => Prod.ext (neg_add_cancel_right A.1 x).symm (by change A.2 = A.2 + 0 + 0; rw [add_zero, add_zero])
    exact (e _ _).trans (congrArg (· + ((X'.shDer p₀'.1.1 j (t q).1.1, 0) : ℝ × RN X'.N)) (a5 p).symm)
  rw [levDiff_apply, FloorLevels.lev_apply, FloorLevels.lev_apply]
  refine (congrArg₂ (· - ·) ((S.anchorsFrom_glLevels C hc ju i).lvl_eq q (ξ := ξ) hξ) ((S.anchorsFrom_glLevels C hc jv i).lvl_eq q (ξ := ξ) hξ)).trans ?_
  exact sub_sub_sub_cancel_right _ _ _

end All

end SFT
