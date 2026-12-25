import SFT.Building.CRFibre
import SFT.Building.GluedCenter
import GWMemoir.General.CRSectionLocalCharts

/-!
# The Cauchy–Riemann section over a family of domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 11.1 to 11.3 and §18.3; blueprint for the stable buildings, 15.1 and 15.2.

* `smoothFamilyAt_sigma`: smooth families of structures on the pieces are one on the disjoint union.
* `IsDomFamily 𝔅 O k`: a family `k(v)`, `v ∈ O`, of complex structures on the pieces, smooth in `v`, equal to `j` on the discs, and such that the maps `χ_v = ½ (Id - j k(v))` are injective.
  **`BuildingFamily.exists_isDomFamily`**: the families of domains of `BuildingFamily.lean` are such families for `v` near `0`.
* **`isSmoothEnd_shiftInv`**: the maps `χ_v⁻¹` are smooth in `v` and in the point.
* **`exists_crSection_family`**: the section `ξ(v, x) = 𝑓̂(½ [T w_x + J̃ T w_x j(v)] ∘ χ_v⁻¹)` on `O × hatDom` with values in the fixed space of forms. It is sc-smooth, `ρ_a ξ = ξ`, and where
  the glued data are a building with values in `ℝ × Q`, `ξ(v, x)` is in the fibre of the model bundle and is mapped by `fibreEquiv` to the Cauchy–Riemann form of the glued building.
* **`BuildingFamily.exists_crSection`**: the same for the families of domains of `BuildingFamily.lean`, on the product `hatDom × O` of the `x = (r, a, ũ)` and the `v`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

/-! ## 1. Families of structures on a disjoint union -/

section Sigma

variable {I : Type} [Finite I] {M : I → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E2 (M i)] [∀ i, IsManifold 𝓘(ℝ, E2) ∞ (M i)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Smooth families of fields of endomorphisms on the pieces are one on the disjoint union.** -/
theorem smoothFamilyAt_sigma {A : ∀ i, V → M i → E2 →L[ℝ] E2} {v₀ : V} (h : ∀ i, SmoothFamilyAt (A i) v₀) :
    SmoothFamilyAt (fun v (y : Σ i, M i) => A y.1 v y.2) v₀ := by
  classical
  rintro ⟨i, x₀⟩
  -- a smooth left inverse of the inclusion
  let r : (Σ i, M i) → M i := fun y => if h : y.1 = i then h ▸ y.2 else x₀
  have hr : ∀ x : M i, r ⟨i, x⟩ = x := fun x => dif_pos rfl
  have hr1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ r (⟨i, x₀⟩ : Σ i, M i) := by
    rw [contMDiffAt_sigma_iff]
    exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall hr)
  have h1 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) ∞ (fun z : V × (Σ i, M i) => (z.1, r z.2)) (v₀, ⟨i, x₀⟩) :=
    contMDiffAt_fst.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := r) (f := Prod.snd) (v₀, (⟨i, x₀⟩ : Σ i, M i)) hr1 contMDiffAt_snd)
  have h0 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun z : V × M i => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A i z.1) x₀ z.2) (v₀, r ⟨i, x₀⟩) := by
    rw [hr]; exact h i x₀
  have h2 := ContMDiffAt.comp (v₀, (⟨i, x₀⟩ : Σ i, M i)) h0 h1
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ q in 𝓝 (⟨i, x₀⟩ : Σ i, M i), ∃ y, q = ⟨i, y⟩ ∧ y ∈ (chartAt E2 x₀).source := by
    rw [← (Topology.IsOpenEmbedding.sigmaMk (σ := M) (i := i)).map_nhds_eq x₀, eventually_map]
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with y hy using ⟨y, rfl, hy⟩
  filter_upwards [(continuousAt_snd (p := (v₀, (⟨i, x₀⟩ : Σ i, M i)))).eventually h3] with ⟨v, q⟩ hq
  obtain ⟨y, hy, hys⟩ := hq
  dsimp only at hy
  subst hy
  have hx' := mem_chart_source_sigma (M := M) hys
  simp only [Function.comp_apply, hr]
  rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx' hx', inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hys hys]
  have h (a b c : M i) : (tangentBundleCore 𝓘(ℝ, E2) (Σ i, M i)).coordChange (achart E2 ⟨i, a⟩) (achart E2 ⟨i, b⟩) ⟨i, c⟩ =
      (tangentBundleCore 𝓘(ℝ, E2) (M i)).coordChange (achart E2 a) (achart E2 b) c := tangentCoordChange_sigma i a b c
  simp only [id, h]

end Sigma

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set V} {k : V → ∀ c, AlmostComplexStructure E2 (Y c).S}

/-! ## 2. The families of structures -/

/-- The endomorphisms `χ_v⁻¹`, `χ_v = ½ (Id - j k(v))`. -/
def chiInv (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (y : (NodedSurface.sigma Y).S) : E2 →L[ℝ] E2 := shiftInv (NodedSurface.sigma Y).j (MultiDisks.withK k).j y

/-- **A family of complex structures of the domain**, with parameter `v ∈ O`: smooth in `v`, equal to `j` on the discs, and `χ_v` is injective. -/
structure IsDomFamily (𝔅 : BuildingDisks B) (O : Set V) (k : V → ∀ c, AlmostComplexStructure E2 (Y c).S) : Prop where
  agrees : ∀ v ∈ O, ∀ c, (𝔅.𝒟 c).AgreesOn (k v c)
  free : ∀ v ∈ O, ∀ z hz, ∀ y ∈ (𝔅.free z hz).symm '' closedBall 0 1, (k v y.1).J y.2 = (Y y.1).j.J y.2
  inj : ∀ v ∈ O, ∀ y : (NodedSurface.sigma Y).S, Injective (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK (k v)).j y)
  smooth : ∀ v ∈ O, ∀ c, SmoothJ (fun v => k v c) v

namespace IsDomFamily

variable {𝔅 : BuildingDisks B} (h : IsDomFamily 𝔅 O k) {v : V} (hv : v ∈ O)
include h hv

/-- The structures satisfy the hypotheses of `fibreEquiv`. -/
theorem isGoodStructure : IsGoodStructure B (k v) where
  free z hz := by
    obtain ⟨h1, h2, -⟩ := 𝔅.free_hol z hz
    have h3 := (𝔅.free z hz).continuousAt h1
    rw [ContinuousAt, h2] at h3
    filter_upwards [(𝔅.free z hz).open_source.mem_nhds h1, h3 (closedBall_mem_nhds 0 one_pos)] with y h4 h5
    exact h.free v hv z hz y ⟨_, h5, (𝔅.free z hz).left_inv h4⟩
  inj := h.inj v hv

/-- On all closed discs `k(v) = j`. -/
theorem disc {x y : (NodedSurface.sigma Y).S} (hx : x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hy : y ∈ (𝔅.chart x).symm '' closedBall 0 1) :
    (k v y.1).J y.2 = (Y y.1).j.J y.2 := by
  by_cases hf : x ∈ B.neg ∪ B.pos
  · rw [chart_free hf] at hy
    exact h.free v hv x hf y hy
  · obtain ⟨c, x⟩ := x
    have hx' : x ∈ nodalPts (Y c) := (BuildingDisks.free_or_nodal hx).resolve_left hf
    rw [chart_nodal' ⟨x, hx'⟩ hf, image_nodal] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact h.agrees v hv c ⟨x, hx'⟩ q hq

omit h in
lemma chiInv_shiftJ (h : IsDomFamily 𝔅 O k) (y : (NodedSurface.sigma Y).S) (e : E2) :
    chiInv (k v) y (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK (k v)).j y e) = e :=
  DFunLike.congr_fun (shiftInv_comp_shiftJ (j := (NodedSurface.sigma Y).j) (κ := (MultiDisks.withK (k v)).j) (h.inj v hv y)) e

/-- `χ_v⁻¹ = Id` on the closed discs. -/
theorem chiInv_disc {x y : (NodedSurface.sigma Y).S} (hx : x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hy : y ∈ (𝔅.chart x).symm '' closedBall 0 1) (e : E2) :
    chiInv (k v) y e = e := by
  have h1 : shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK (k v)).j y e = e := shiftJ_eq_id (j := (Y y.1).j) (κ := k v y.1) (h.disc hv hx hy) e
  exact (congrArg _ h1.symm).trans (chiInv_shiftJ hv h y e)

omit hv in
/-- **The maps `χ_v⁻¹` are smooth in `v` and in the point.** -/
theorem isSmoothEnd_shiftInv (W : EndSystem (NodedSurface.sigma Y)) : IsSmoothEnd W O fun v => chiInv (k v) := by
  intro a
  rintro ⟨v, z⟩ ⟨hv, hz⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hy : (W.cov.ch a).symm z ∈ (W.cov.ch a).source := (W.cov.ch a).map_target hz
  have : Nonempty (NodedSurface.sigma Y).S := ⟨(W.cov.ch a).symm z⟩
  have h1 : SmoothFamilyAt (M := (NodedSurface.sigma Y).S) (fun v (y : (NodedSurface.sigma Y).S) => (k v y.1).J y.2) v := smoothFamilyAt_sigma (A := fun c v => (k v c).J) fun c => h.smooth v hv c
  have h2 := contDiffAt_strRead (X := (NodedSurface.sigma Y).conn) (j := fun v => (MultiDisks.withK (k v)).j) h1 (W.cov.isHol a).holChart hy
    (isUnit_of_injective_E2 (h.inj v hv _))
  have e : W.cov.ch a ((W.cov.ch a).symm z) = z := (W.cov.ch a).right_inv hz
  exact (congrArg (fun z => ContDiffAt ℝ ∞ _ ((v, z) : V × ℂ)) e).mp h2

end IsDomFamily

namespace BuildingFamily

variable {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F)

/-- **The families of domains are such families**, for `v` in a neighbourhood of `0`. -/
theorem exists_isDomFamily [Fintype I] : ∃ O : Set (∀ c, (𝓕.S.G c).𝔡.E), IsOpen O ∧ 0 ∈ O ∧ (∀ v ∈ O, ∀ c, v c ∈ (𝓕.S.G c).𝔡.V ∧ PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (v c))) ∧
    IsDomFamily 𝓕.𝔅 O fun v c => (𝓕.S.G c).𝔡.j (v c) := by
  have h1 : ∀ c, ∀ᶠ v in 𝓝 (0 : ∀ c, (𝓕.S.G c).𝔡.E), PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (v c)) ∧ v c ∈ (𝓕.S.G c).𝔡.V := fun c => by
    have h2 := (eventually_preservesOrientation (X := Y c) ((𝓕.S.G c).𝔡.smooth 0 (𝓕.S.G c).𝔡.zero_mem) (𝓕.S.G c).𝔡.j_zero).and
      ((𝓕.S.G c).𝔡.isOpen_V.mem_nhds (𝓕.S.G c).𝔡.zero_mem)
    have h3 : Tendsto (fun v : ∀ c, (𝓕.S.G c).𝔡.E => v c) (𝓝 0) (𝓝 0) := (continuous_apply c).tendsto 0
    exact h3.eventually h2
  obtain ⟨O, hO, hOo, h0⟩ := _root_.eventually_nhds_iff.1 (eventually_all.2 h1)
  refine ⟨O, hOo, h0, fun v hv c => ⟨(hO v hv c).2, (hO v hv c).1⟩, fun v hv c => ?_, fun v hv z hz y hy => 𝓕.free_agrees z hz y.1 y.2 hy _ (hO v hv _).2,
    fun v hv y => shiftJ_injective_of_orient (X := Y y.1) (hO v hv y.1).1 y.2, fun v hv c => ?_⟩
  · rw [𝓕.discs c]
    exact (𝓕.S.G c).agrees _ (hO v hv c).2
  · have h3 := (𝓕.S.G c).𝔡.smooth (v c) (hO v hv c).2
    intro y
    have h4 : ContMDiffAt (𝓘(ℝ, ∀ c, (𝓕.S.G c).𝔡.E).prod 𝓘(ℝ, E2)) (𝓘(ℝ, (𝓕.S.G c).𝔡.E).prod 𝓘(ℝ, E2)) ∞ (fun z : (∀ c, (𝓕.S.G c).𝔡.E) × (Y c).S => (z.1 c, z.2)) (v, y) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (𝓕.S.G c).𝔡.E) c).contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    exact ContMDiffAt.comp (v, y) (h3 y) h4

end BuildingFamily

/-! ## 3. The section -/

section Main

variable [FiniteDimensional ℝ V] {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) {𝒥 : RN N → Tgt N →L[ℝ] Tgt N}

include hβ in
/-- **15.1 and 15.2 for a family of domains.** There is an sc-smooth section `ξ(v, x)` on `O × hatDom` with values in the fixed space of forms on the surface before gluing, for all necks at once,
with `r_m = 0` and `a_e = 0` included, such that `ρ_a ξ(v, x) = ξ(v, x)`, and for all `(v, x)` for which the glued data `Ψ(x, v)` are a building with a map into `ℝ × Q`:
* `ξ(v, x)(y) = (T, T ∘ j)`, `T = ½ [T w_x + 𝒥 T w_x j(v)] ∘ χ_v⁻¹`, at the points `y` with `s < R/2 + 1`;
* `ξ(v, x)` is in the fibre of the model bundle over `x`;
* the isomorphism `fibreEquiv` maps `ξ(v, x)` to the Cauchy–Riemann form `½ (T ũ + J̃ T ũ j)` of the building `Ψ(x, v)`. -/
theorem exists_crSection_family (hO : IsOpen O) (hk : IsDomFamily 𝔅 O k) (hJ : IsCRField L 𝒥) (hE : ExtendsJ J L 𝒥) :
    ∃ ξ : V × (GSp δ hB N) 0 → (formSc N δ hB) 0, IsScSmooth (E := (ScBanach.const V).prod (GSp δ hB N)) (F := formSc N δ hB) (O ×ˢ hatDom hB) ξ ∧
      ∀ v (hv : v ∈ O), ∀ x (hx : x ∈ hatDom hB), hatRho 𝔅 hB hβ (hatPar x) 0 (ξ (v, x)) = ξ (v, x) ∧
        ∀ (h : (glueBuilding β 𝔅 L (hk.agrees v hv) x).IsBuilding 3 (δ.δ 0).δ)
          (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB (hk.agrees v hv) x β y ∈ range L.emb),
          (∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).mid (hatPar x) → evF 0 y (ξ (v, x)) = cxPair (X := NodedSurface.sigma Y) y (gluedCR 𝔅 L hB 𝒥 β (hk.agrees v hv) (chiInv (k v)) x y)) ∧
          ∀ (Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)) (hP : IsCxProj J.Jtilde L.emb Pr), ∃ hξ : ξ (v, x) ∈ gluedFib hβ 𝔅 L hB (hk.agrees v hv) Pr x,
            ∀ (hΦ : IsProperEmbedding E L.emb) (m₀ : ℕ) (hl : (gluedB 𝔅 L hB (hk.agrees v hv) h).IsLevel δ m₀),
              (fibreEquiv hβ 𝔅 L hB (hk.agrees v hv) hx (hk.isGoodStructure hv) h hΦ hP hA hl (Nat.zero_le (m₀ + 1)) ⟨ξ (v, x), hξ⟩).1 =
                (gluedB 𝔅 L hB (hk.agrees v hv) h).crSection δ := by
  obtain ⟨ξ, h1, h2⟩ := exists_crSection 𝔅 L hB hβ hJ hO (hk.isSmoothEnd_shiftInv (endSystem δ hB))
  refine ⟨ξ, h1, fun v hv x hx => ⟨(h2 v hv x hx).1, fun h hA => ?_⟩⟩
  have hkg := hk.isGoodStructure hv
  have h3 : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).mid (hatPar x) → evF 0 y (ξ (v, x)) = cxPair (X := NodedSurface.sigma Y) y (gluedCR 𝔅 L hB 𝒥 β (hk.agrees v hv) (chiInv (k v)) x y) :=
    fun y hy hym => (h2 v hv x hx).2 (k v) (hk.agrees v hv) y hy hym fun x' hx' hd =>
      ⟨hk.chiInv_disc hv ((mem_pts_iff hB).1 hx') hd, sq_gluedAt 𝔅 L hB (hk.agrees v hv) hx hkg h hA hE hy hym⟩
  refine ⟨h3, fun Pr hP => ?_⟩
  have h4 := mem_gluedFib_of_ev hβ 𝔅 L hB (hk.agrees v hv) hx hkg h hA hE hP (h2 v hv x hx).1 (IsDomFamily.chiInv_shiftJ hv hk) h3
  exact ⟨h4, fun hΦ m₀ hl => fibreEquiv_eq_crSection hβ 𝔅 L hB (hk.agrees v hv) hx hkg h hA hE hP (h2 v hv x hx).1 (IsDomFamily.chiInv_shiftJ hv hk) h3 hΦ h4 hl⟩

include hβ in
/-- **The section for the family of domains of `BuildingFamily.lean`**, on the product `{(x, v)}` of the space of `x = (r, a, ũ)` and of the finite dimensional space of the `v`, for `v` in a
neighbourhood `O` of `0`. The properties of `ξ` are those of `exists_crSection_family`. -/
theorem BuildingFamily.exists_crSection [Fintype I] {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    (hJ : IsCRField L 𝒥) (hE : ExtendsJ J L 𝒥) :
    ∃ (O : Set (∀ c, (𝓕.S.G c).𝔡.E)) (hk : IsDomFamily 𝓕.𝔅 O fun v c => (𝓕.S.G c).𝔡.j (v c))
      (ξ : (GSp δ hB N) 0 × (∀ c, (𝓕.S.G c).𝔡.E) → (formSc N δ hB) 0), IsOpen O ∧ 0 ∈ O ∧
      (∀ v ∈ O, ∀ c, v c ∈ (𝓕.S.G c).𝔡.V ∧ PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (v c))) ∧
      IsScSmooth (E := (GSp δ hB N).prod (ScBanach.const (∀ c, (𝓕.S.G c).𝔡.E))) (F := formSc N δ hB) (hatDom hB ×ˢ O) ξ ∧
      ∀ v (hv : v ∈ O), ∀ x (hx : x ∈ hatDom hB), hatRho 𝓕.𝔅 hB hβ (hatPar x) 0 (ξ (x, v)) = ξ (x, v) ∧
        ∀ (h : (glueBuilding β 𝓕.𝔅 L (hk.agrees v hv) x).IsBuilding 3 (δ.δ 0).δ)
          (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝓕.𝔅.necks hB).kept (hatPar x) → wAt 𝓕.𝔅 L hB (hk.agrees v hv) x β y ∈ range L.emb),
          ∀ (Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)) (hP : IsCxProj J.Jtilde L.emb Pr), ∃ hξ : ξ (x, v) ∈ gluedFib hβ 𝓕.𝔅 L hB (hk.agrees v hv) Pr x,
            ∀ (hΦ : IsProperEmbedding E L.emb) (m₀ : ℕ) (hl : (gluedB 𝓕.𝔅 L hB (hk.agrees v hv) h).IsLevel δ m₀),
              (fibreEquiv hβ 𝓕.𝔅 L hB (hk.agrees v hv) hx (hk.isGoodStructure hv) h hΦ hP hA hl (Nat.zero_le (m₀ + 1)) ⟨ξ (x, v), hξ⟩).1 =
                (gluedB 𝓕.𝔅 L hB (hk.agrees v hv) h).crSection δ := by
  obtain ⟨O, hO, h0, hV, hk⟩ := 𝓕.exists_isDomFamily
  obtain ⟨ξ, h1, h2⟩ := exists_crSection_family hβ L hB hO hk hJ hE
  have hO' : IsRelOpenInQuadrant (ScBanach.const (∀ c, (𝓕.S.G c).𝔡.E)) univ O := ⟨isPartialQuadrant_univ _, O, hO, (inter_univ _).symm⟩
  have hd := (IsRelOpenInQuadrant.prod (isRelOpen_hatDom (N := N) hB) hO').isScDomain
  have hd' := (IsRelOpenInQuadrant.prod hO' (isRelOpen_hatDom (N := N) hB)).isScDomain
  have p1 : IsScSmooth (E := (GSp δ hB N).prod (ScBanach.const (∀ c, (𝓕.S.G c).𝔡.E))) (F := GSp δ hB N) (hatDom hB ×ˢ O) fun p => p.1 := (fstSc _ _).isScSmooth hd
  have p2 : IsScSmooth (E := (GSp δ hB N).prod (ScBanach.const (∀ c, (𝓕.S.G c).𝔡.E))) (F := ScBanach.const (∀ c, (𝓕.S.G c).𝔡.E)) (hatDom hB ×ˢ O) fun p => p.2 :=
    (sndSc _ _).isScSmooth hd
  refine ⟨O, hk, fun p => ξ (p.2, p.1), hO, h0, hV, IsScSmooth.comp hd hd' h1 (p2.scPair hd p1) fun p hp => ⟨hp.2, hp.1⟩, fun v hv x hx => ⟨(h2 v hv x hx).1, fun h hA Pr hP => ?_⟩⟩
  exact ((h2 v hv x hx).2 h hA).2 Pr hP

end Main

end SFT
