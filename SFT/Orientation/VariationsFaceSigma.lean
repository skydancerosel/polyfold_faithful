import SFT.Orientation.VariationsFaceTheta
import SFT.Orientation.VariationsThin
import SFT.Orientation.PointIso
import SFT.Orientation.FloorMove
import SFT.Orientation.FloorCoord
import SFT.Building.EndConstants
import SFT.Building.CylRegularConst
import SFT.Building.FilledNecksCentre
import SFT.Orientation.CentreDeriv
import SFT.Orientation.ChartFloors
import SFT.Orientation.FloorSurfForm

/-!
# The constants at the free ends of the glued elements

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2, §18.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `y` be a building with one floor and without nodes which is isomorphic to the member `Ψ'(p₀')` of a chart `X'` centred at a building with several floors.

* `deriv_loop_reeb`: the derivative of the loop at an end is `ε T` times the Reeb vector field.
* `tendsto_derMap_free`: the limit of the derivative of the map at a puncture.
* **`CentreSetup.freeGl`**: the free ends of `X'` and the ends of `y` correspond to each other. **`CentreSetup.ends_glPoint`**: this bijection keeps the orders of the ends in the decorations, for decorations which correspond to each other in the
  sense of `decoMap`, as in `decoOrx`.
* **`CentreSetup.glued_const_free`**: the constants of a glued element at the ends of `y` are those of the direction at the free ends of `X'`, up to the shift of the floor and a common shift. The constants are compared in the coordinate
  `ζ = b + i A λ`, `A` the slope of `a` at the end, as in `cstRead`.
* `CentreSetup.sigmaGl`: the resulting isomorphism of the spaces of constants, with `sigmaGl_rot`.
* `ChartData.slope_eq_period`: the slope of `a` at an end is `ε T`, for all choices at the punctures.
* **`CentreSetup.sigmaFloors`**: the isomorphism for the constants at the free ends of the upper floors and of the lowest floor, with `sigmaFloors_rot`.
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

/-! ## 1. The ends of a chart -/

namespace ChartData

variable (X : ChartData δ)

/-- The Reeb vector field in the coordinates of `ℝᴺ`. -/
def reebN (q : Q) : RN X.N := (crdN X.N).symm (tanMap E (emC X.L) q (H.reeb q))

theorem reebN_eq (q : Q) : X.reebN q = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q : E →L[ℝ] RN X.N) (H.reeb q) :=
  (congrArg _ (tanMap_emC X q (H.reeb q))).trans ((crdN X.N).symm_apply_apply _)

theorem reebN_ne_zero (q : Q) : X.reebN q ≠ 0 := fun h => by
  rw [reebN_eq] at h
  exact reeb_ne_zero (H := H) q (X.L.immersion q (h.trans (map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q : E →L[ℝ] RN X.N)).symm))

/-- **The derivative of the loop** `t ↦ γ(ε k t + m)` at an end is `ε T` times the Reeb vector field. -/
theorem deriv_loop_reeb (e : PEnd X.B) (m t : ℝ) : deriv (fun t : ℝ => X.L.emb (X.L.γ e.pt ((e.sgn * covOf X.B e.pt * t + m : ℝ) : AddCircle (1 : ℝ)))) t =
    (e.sgn * perOf X.B e.pt) • X.reebN (X.L.γ e.pt ((e.sgn * covOf X.B e.pt * t + m : ℝ) : AddCircle (1 : ℝ))) := by
  obtain ⟨P, γ, -, hγ, h1, h2, h3⟩ := X.L.exists_rep (z := e.pt) fun h => (X.hB.orbit_none _).1 h e.pt_mem
  rw [h1, h2, h3]
  let s : ℝ := e.sgn * P.1.k * t + m
  have a1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : AddCircle (1 : ℝ))) s ((ContinuousLinearMap.id ℝ ℝ).smulRight (P.1.minPeriod • H.reeb (γ.1 (s : AddCircle (1 : ℝ))))) := (P.2 γ hγ s (mem_univ _)).hasMFDerivAt univ_mem
  have a2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, RN X.N) (fun t : ℝ => X.L.emb (γ.1 (t : AddCircle (1 : ℝ)))) s
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb (γ.1 (s : AddCircle (1 : ℝ))) : E →L[ℝ] RN X.N).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (P.1.minPeriod • H.reeb (γ.1 (s : AddCircle (1 : ℝ)))))) :=
    ((X.L.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt.comp s a1
  have a3 : HasDerivAt (fun t : ℝ => X.L.emb (γ.1 (t : AddCircle (1 : ℝ)))) (P.1.minPeriod • X.reebN (γ.1 (s : AddCircle (1 : ℝ)))) s := by
    let T₀ : E →L[ℝ] RN X.N := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb (γ.1 (s : AddCircle (1 : ℝ)))
    let V₀ : E := H.reeb (γ.1 (s : AddCircle (1 : ℝ)))
    have a4 : HasFDerivAt (fun t : ℝ => X.L.emb (γ.1 (t : AddCircle (1 : ℝ)))) (T₀.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (P.1.minPeriod • V₀))) s := hasMFDerivAt_iff_hasFDerivAt.1 a2
    refine a4.hasDerivAt.congr_deriv ?_
    change T₀ ((1 : ℝ) • (P.1.minPeriod • V₀)) = _
    rw [one_smul, map_smul, reebN_eq]
    rfl
  have a5 : HasDerivAt (fun t : ℝ => e.sgn * P.1.k * t + m) (e.sgn * P.1.k) t := by simpa using ((hasDerivAt_id t).const_mul (e.sgn * P.1.k)).add_const m
  have a6 := (HasDerivAt.scomp t a3 a5).deriv
  refine a6.trans ?_
  rw [smul_smul, mul_assoc, P.1.k_mul_minPeriod]

/-- The points `(n, 0)` in the polar coordinates at an end. -/
def endPts (e : PEnd X.B) (k : ℕ) : X.Srf.S := X.Srf.polar (X.𝓕.𝔅.chart e.pt) ((k : ℝ), 0)

theorem tendsto_endPts (e : PEnd X.B) : Tendsto (X.endPts e) atTop (𝓝 e.pt) := fun U hU => by
  obtain ⟨s, hs⟩ := (X.𝓕.𝔅.isHolChart (Or.inl e.pt_mem)).1.exists_polar_nhds hU
  exact mem_map.2 ((tendsto_natCast_atTop_atTop.eventually_ge_atTop s).mono fun k hk => (hs ((k : ℝ), 0) hk).2)

theorem endPts_notMem (e : PEnd X.B) (k : ℕ) : X.endPts e k ∉ X.B.punct := polar_notMem_punct X.𝓕.𝔅 e (p := ((k : ℝ), 0)) (Nat.cast_nonneg k)

theorem flo_endPts (e : PEnd X.B) (k : ℕ) : flo X.hB (X.endPts e k) = flo X.hB e.pt := Fin.ext (floor_polar X.𝓕.𝔅 X.hB e (p := ((k : ℝ), 0)) (Nat.cast_nonneg k))

/-- The points in the disc of a free end are off the discs of the nodal points. -/
theorem offDiscs_disc {z : X.Srf.S} (hz : z ∈ X.B.neg ∪ X.B.pos) {y : X.Srf.S} (hy : y ∈ (X.𝓕.𝔅.chart z).symm '' closedBall 0 1) : Perturbation.Change.OffDiscs X y := fun h => by
  obtain ⟨x, hx⟩ := mem_union.1 h
  rw [← X.𝓕.discs y.1] at hx
  rw [chart_free hz] at hy
  exact Set.disjoint_left.1 (X.𝓕.𝔅.free_nodal _ hz y.1 x) hy ⟨y.2, hx, rfl⟩

theorem offDiscs_endPts (z : FreePunct X.B) (k : ℕ) : Perturbation.Change.OffDiscs X (X.endPts (.inr (.inr z)) k) :=
  X.offDiscs_disc z.2 (polar_disc X.𝓕.𝔅 (.inr (.inr z)) (p := ((k : ℝ), 0)) (Nat.cast_nonneg k)).1

theorem offDiscs_free (z : FreePunct X.B) : Perturbation.Change.OffDiscs X z.1 := X.offDiscs_disc z.2 (X.𝓕.𝔅.mem_disc (Or.inl (PEnd.pt_mem (.inr (.inr z)))))

/-- The loop point at the end `e` for the parameters `m`. -/
def loopPt (e : PEnd X.B) (m : NPar X.B) : Q := X.L.γ e.pt ((e.sgn * covOf X.B e.pt * 0 + e.phase m : ℝ) : AddCircle (1 : ℝ))

/-- **The limit of the derivative of the map at a puncture**: `(b, λ ε T R)`, where `(b, λ)` are the constants of the direction. -/
theorem tendsto_derMap_free (v₀ v : (ZSp δ X.hB X.N) 0) (e : PEnd X.B) : Tendsto (fun k => derMap X.𝓕.𝔅 X.L v₀ (X.endPts e k) v) atTop
    (𝓝 ((endConst (ZSp.par v) e).1, ((endConst (ZSp.par v) e).2 * (e.sgn * perOf X.B e.pt)) • X.reebN (X.loopPt e (ZSp.par v₀)))) := by
  have h1 : Tendsto (fun k => restAt v (X.endPts e k)) atTop (𝓝 0) := by
    have := ((continuous_restAt v).tendsto e.pt).comp (X.tendsto_endPts e)
    rwa [restAt_punct v e.pt_mem] at this
  have h2 : ∀ k : ℕ, 1 ≤ k → fderiv ℝ (fun m : NPar X.B => stdMap X.𝓕.𝔅 X.L m (X.endPts e k)) (ZSp.par v₀) (ZSp.par v) =
      ((endConst (ZSp.par v) e).1, ((endConst (ZSp.par v) e).2 * (e.sgn * perOf X.B e.pt)) • X.reebN (X.loopPt e (ZSp.par v₀))) := fun k hk => by
    have b1 : HasFDerivAt (fun m : NPar X.B => stdMap X.𝓕.𝔅 X.L m (X.endPts e k)) (fderiv ℝ (fun m : NPar X.B => stdMap X.𝓕.𝔅 X.L m (X.endPts e k)) (ZSp.par v₀)) (ZSp.par v₀) :=
      ((ParField.contDiff_stdMap (𝔅 := X.𝓕.𝔅) (L := X.L) (X.endPts_notMem e k) X.hB).differentiable (by simp) _).hasFDerivAt
    have b2 : HasDerivAt (fun τ : ℝ => ZSp.par v₀ + τ • ZSp.par v) (ZSp.par v) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ZSp.par v)).const_add (ZSp.par v₀)
    have b3 := b1.comp_hasDerivAt_of_eq (0 : ℝ) b2 (by rw [zero_smul, add_zero])
    have b4 := hasDerivAt_stdMap X.𝓕.𝔅 X.L X.hB (ZSp.par v₀) (ZSp.par v) e (p := ((k : ℝ), 0)) (Nat.cast_nonneg k)
    refine (b3.unique b4).trans ?_
    rw [Real.smoothTransition.one_of_one_le (Nat.one_le_cast.2 hk : (1 : ℝ) ≤ (k : ℝ)), one_smul, X.deriv_loop_reeb e, smul_smul]
    rfl
  have h3 := h1.add (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk => (h2 k hk).symm))
  rw [zero_add] at h3
  exact h3

/-- The limit of the map at a puncture. -/
theorem tendsto_mapOf_free (v₀ : (ZSp δ X.hB X.N) 0) (e : PEnd X.B) : Tendsto (fun k => (mapOf δ X.𝓕.𝔅 X.L X.hB v₀ (X.endPts e k)).2) atTop (𝓝 (X.L.emb (X.loopPt e (ZSp.par v₀)))) := by
  have h1 : Tendsto (fun k => restAt v₀ (X.endPts e k)) atTop (𝓝 0) := by
    have := ((continuous_restAt v₀).tendsto e.pt).comp (X.tendsto_endPts e)
    rwa [restAt_punct v₀ e.pt_mem] at this
  have h2 := ((continuous_snd.tendsto (0 : Tgt X.N)).comp h1).add (tendsto_const_nhds (x := X.L.emb (X.loopPt e (ZSp.par v₀))))
  rw [show (0 : Tgt X.N).2 = 0 from rfl, zero_add] at h2
  refine h2.congr' ((eventually_ge_atTop 1).mono fun k hk => ?_)
  change (restAt v₀ (X.endPts e k)).2 + _ = (mapOf δ X.𝓕.𝔅 X.L X.hB v₀ (X.endPts e k)).2
  rw [mapOf_eq, show stdMap X.𝓕.𝔅 X.L (ZSp.par v₀) (X.endPts e k) = _ from stdMap_polar X.hB (ZSp.par v₀) e (p := ((k : ℝ), 0)) (Nat.cast_nonneg k), Real.smoothTransition.one_of_one_le (Nat.one_le_cast.2 hk : (1 : ℝ) ≤ (k : ℝ)), one_smul]
  rfl

/-- **The slope of `a` at an end is `ε T`**, for all choices at the punctures. -/
theorem slope_eq_period (hl : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (D : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) (e : PEnd X.B) : (D ⟨e.pt, e.pt_mem⟩).A = e.sgn * perOf X.B e.pt := by
  obtain ⟨D', hD'⟩ := exists_punctData_chart (hB := X.hB) X.𝓕.𝔅 hl e.pt_mem
  rw [slope_eq (D ⟨e.pt, e.pt_mem⟩).end_ D'.end_]
  have h1 := tendsto_of_end le_rfl ((endSystem δ X.hB).w_pos 0 e.pt) (D'.end_.a_cls 2 0)
  rw [hD'] at h1
  have h2 : Tendsto (fun s : ℝ => (s, (0 : ℝ))) atTop (comap Prod.fst atTop) := tendsto_comap_iff.2 tendsto_id
  have h3 := (h1.comp h2).sub ((continuous_fst.tendsto _).comp (centre_lim e 0))
  have h4 : Tendsto (fun s : ℝ => (e.sgn * perOf X.B e.pt - D'.A) * s) atTop (𝓝 (0 - 0 - (e.cst (ZSp.par X.v₀) - D'.c))) := by
    refine (h3.sub_const (e.cst (ZSp.par X.v₀) - D'.c)).congr fun s => ?_
    simp only [comp_apply]; ring
  by_contra hne
  have h5 : e.sgn * perOf X.B e.pt - D'.A ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
  rcases lt_or_gt_of_ne h5 with h | h
  · exact not_tendsto_nhds_of_tendsto_atBot (tendsto_id.const_mul_atTop_of_neg h) _ h4
  · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_id.const_mul_atTop h) _ h4

/-- The projection to the glued surface is continuous off the discs. -/
theorem continuousAt_toGl (p : X.Sp 0) {x : X.Srf.S} (hx : Perturbation.Change.OffDiscs X x) : ContinuousAt (Perturbation.Change.toGl X p) x := by
  obtain ⟨c, q⟩ := x
  refine (congrArg (fun l => Tendsto (Perturbation.Change.toGl X p) l (𝓝 (Perturbation.Change.toGl X p ⟨c, q⟩))) (CentreSetup.nhds_pieceMk c q)).mpr (tendsto_map'_iff.2 ?_)
  have h1 : ContinuousAt ((X.𝓕.T.F c).𝒟.proj ((X.𝓕.T.F c).c .exponential (X.𝓕.parO p c))) q := GluingRel.continuousAt_proj (G := (X.𝓕.T.F c).𝒟.plumb _) (Perturbation.Change.mem_dom_of_offDiscs hx p)
  exact (continuous_sigmaMk (σ := fun c => (X.glPieces p c).S)).continuousAt.tendsto.comp h1

end ChartData

/-! ## 2. The ends of the glued building -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

namespace CentreSetup

/-- The point of `y` which corresponds to a free end of `X'` is an end. -/
theorem glPoint_mem_punct (z : FreePunct X'.B) : S.glPoint C z.1 ∈ S.T.i.X.B.punct := by
  have := S.top; have := S.node; have := S.iface
  exact (C.punct_of_glIso (X'.offDiscs_free z) (S.glIso_glPoint C z.1) S.T.i.X.nodalPts_eq_empty).1 (PEnd.pt_mem (.inr (.inr z)))

theorem glPoint_bijective : Bijective fun z : FreePunct X'.B => (⟨S.glPoint C z.1, S.glPoint_mem_punct C z⟩ : (endSystem δ S.T.i.X.hB).Γ) := by
  have := S.top; have := S.node; have := S.iface
  refine ⟨fun z z' h => Subtype.ext (S.glPoint_injOn C (X'.offDiscs_free z) (X'.offDiscs_free z') (congrArg Subtype.val h)), fun x => ?_⟩
  have h1 : x.1 ∈ S.T.i.X.B.special := BuildingData.punct_subset_special x.2
  obtain ⟨w, hw, h2⟩ := (C.special_iff S.T.i.X.nodalPts_eq_empty).1 h1
  have h3 : Perturbation.Change.OffDiscs X' w := offDiscs_of_mark (c' := w.1) (mem_marks_markedPieces.2 (Or.inl hw))
  have h4 : w ∈ X'.B.punct := (C.punct_of_glIso h3 h2 S.T.i.X.nodalPts_eq_empty).2 x.2
  have h5 : w ∈ X'.B.neg ∪ X'.B.pos := by
    rcases hw with (h | h) | h
    · exact Or.inl h
    · exact absurd h4 (Set.disjoint_left.1 X'.hB.disjoint_mark_punct h)
    · exact Or.inr h
  refine ⟨⟨w, h5⟩, Subtype.ext (C.glIso.φ.injective ?_)⟩
  exact (S.glIso_glPoint C w).trans h2.symm

/-- **The free ends of `X'` and the ends of `y`** correspond to each other. For non-zero parameters `r` the ends at the interfaces of `X'` are glued, and only the free ends stay. -/
def freeGl : FreePunct X'.B ≃ (endSystem δ S.T.i.X.hB).Γ := Equiv.ofBijective _ (S.glPoint_bijective C)

theorem freeGl_val (z : FreePunct X'.B) : (S.freeGl C z).1 = S.glPoint C z.1 := rfl

theorem glIso_freeGl (z : FreePunct X'.B) : C.glIso.φ (S.freeGl C z).1 = Perturbation.Change.toGl X' p₀' z.1 := S.glIso_glPoint C z.1

theorem eq_freeGl {x : (endSystem δ S.T.i.X.hB).Γ} {z : FreePunct X'.B} (hx : C.glIso.φ x.1 = Perturbation.Change.toGl X' p₀' z.1) : x = S.freeGl C z :=
  Subtype.ext (C.glIso.φ.injective (hx.trans (S.glIso_freeGl C z).symm))

/-- **The bijection of the free ends keeps the orders of the ends**: if the decorations `d` of `y` and `d'` of the centre of `X'` correspond to each other under `Φ₀`, both carried to the glued building by `decoMap`, then the ends of `y`
in the order of `d` are the images of the free ends of `X'` in the order of `d'`. The orientation `decoOrx` is defined with these orders. -/
theorem ends_glPoint {d : NumDeco bp (bld S.T.i.X.hB)} {d' : NumDeco bp (bld X'.hB)} (e : transport bp hp' d'.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀ (transport bp S.T.i.X.center_mem d.cls)) :
    d.toDeco.ends = d'.toDeco.ends.map (S.glPoint C) := by
  have := S.top; have := S.node; have := S.iface
  let F : DecoMap bp (bld S.T.i.X.hB) (X'.glued p₀' hp') := (decoMap bp S.T.i.X.center_mem).comp (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀)
  let G : DecoMap bp (bld X'.hB) (X'.glued p₀' hp') := decoMap bp hp'
  have hF : Injective F.f := fun y y' h => pr_injective S.T.i.X.nodalPts_eq_empty S.T.i.X.center_mem (Φ₀.φ.φ.injective h)
  have hG : ∀ w, F.f (S.glPoint C w) = G.f w := fun w => C.start_glIso S.T.i.X.nodalPts_eq_empty (S.glIso_glPoint C w)
  obtain ⟨d'', h1⟩ := F.exists_rel d
  have h2 : F.map d.cls = d''.cls := (DecoMap.map_mk_iff F).2 h1
  have h3 : G.Rel d' d'' := (DecoMap.map_mk_iff G).1 (e.trans ((DecoMap.map_comp (decoMap bp S.T.i.X.center_mem) (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀) d.cls).symm.trans h2))
  have key : ∀ {l : List S.T.i.X.Srf.S} {l' : List X'.Srf.S}, l.map F.f = l'.map G.f → l = l'.map (S.glPoint C) := fun {l l'} h => by
    refine List.map_injective_iff.2 hF (h.trans ?_)
    exact (List.map_congr_left fun w _ => (hG w).symm).trans (List.map_map (f := S.glPoint C) (g := F.f) (l := l')).symm
  change d.P ++ d.N = (d'.P ++ d'.N).map _
  exact (congrArg₂ (· ++ ·) (key (h1.2.1.symm.trans h3.2.1)) (key (h1.1.symm.trans h3.1))).trans List.map_append.symm

/-! ## 3. The constants -/

/-- **A section with constants near a puncture**: it approaches `(b, λ A R)`. -/
theorem tendsto_fullEv_punct (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (w : Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)) (x : (endSystem δ S.T.i.X.hB).Γ) :
    Tendsto (fun y => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) y w - constSec H (emC S.T.i.X.L) S.T.i.X.B.u ((w.1 x).1, (w.1 x).2 * (D₀' x).A) y) (𝓝[≠] x.1) (𝓝 0) := by
  let W := endSystem δ S.T.i.X.hB
  let D := D₀' x
  let G : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ) := fun y => constSec H (emC S.T.i.X.L) S.T.i.X.B.u ((w.1 x).1, (w.1 x).2 * D.A) y - D.field S.𝒜 (w.1 x) y
  have h1 : Tendsto (fun p => G (S.T.i.X.Srf.polar D.φ p)) (comap Prod.fst atTop) (𝓝 0) := tendsto_of_end le_rfl (W.w_pos 0 x) (D.end_sub_constSec (𝒜 := S.𝒜) S.h (w.1 x) 2 0)
  have h2 : Tendsto G (𝓝[≠] x.1) (𝓝 0) := fun U hU => by
    obtain ⟨V, hV, h3⟩ := mem_comap.1 (h1 hU)
    obtain ⟨s, hs⟩ := mem_atTop_sets.1 hV
    exact D.end_.hol.eventually_of_polar_ge (P := fun y => G y ∈ U) (s := s) fun p hp => h3 (hs p.1 hp)
  have hm := EndSystem.mem_maps.1 ((mem_secs _).1 (sev_mem (isMatched_mapBundle S.𝒜 S.h) (hℓ := (le_refl 2).trans (Nat.le_succ 2)) (m := 0) w.2)).1
  have h4 : Tendsto (fun y => sev (isMatched_mapBundle S.𝒜 S.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y w.2) (𝓝[≠] x.1) (𝓝 0) := by
    have := (hm.1.tendsto x.1).mono_left (nhdsWithin_le_nhds (s := {x.1}ᶜ))
    rwa [hm.2.1 x.1 x.2] at this
  have h5 := h4.sub h2
  rw [sub_zero] at h5
  refine h5.congr' ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (D₀'.fields_near S.𝒜 S.h w.1 x)).mono fun y hy => ?_)
  change _ = fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) y w - _
  rw [fullEv_apply, show (D₀'.fields S.𝒜 S.h).X w.1 y = D.field S.𝒜 (w.1 x) y from hy]
  change _ - (_ - _) = _
  abel

variable {S C} in
/-- **The constants at the free ends of a glued element.** Let the values of `w` off the discs be the derivatives of the glued map of `X'` in the direction `t`, up to a common shift `r`. At the end `x` of `y` which corresponds to the free
end `z` of `X'`, the constants of `w` are those of `t` at `z`: `b` changes by the shift of the floor of `z` and by `r`, and `A λ` is the same, where `A` is the slope of `a` at the end. For directions which move the lengths `r_l` the shift is
present; on the slices it is absent. In the coordinate `ζ = b + i A λ` of `cstRead` the comparison is therefore a permutation of the ends, the bijection `freeGl`, and a real shift. -/
theorem glued_const_free (hr : ∀ l, p₀'.1.1 l ≠ 0) (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (t : X'.Sp 0) (r : ℝ)
    {w : Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)}
    (hw : ∀ p : S.Corr C, S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 w) = X'.glDer p₀' p.1.1 t + (r, 0))
    (x : (endSystem δ S.T.i.X.hB).Γ) (z : FreePunct X'.B) (hx : C.glIso.φ x.1 = Perturbation.Change.toGl X' p₀' z.1) :
    (w.1 x).1 = (endConst (ZSp.par t.1.2.2) (.inr (.inr z))).1 + X'.shDer p₀'.1.1 (flo X'.hB z.1) t.1.1 + r ∧
    (w.1 x).2 * (D₀' x).A = (endConst (ZSp.par t.1.2.2) (.inr (.inr z))).2 * (PEnd.sgn (.inr (.inr z)) * perOf X'.B z.1) := by
  have := S.top; have := S.node; have := S.iface
  obtain rfl := S.eq_freeGl C hx
  let x := S.freeGl C z
  let e : PEnd X'.B := .inr (.inr z)
  let ys : ℕ → S.T.i.X.Srf.S := fun k => S.glPoint C (X'.endPts e k)
  let c : ℕ → S.Corr C := fun k => S.corrOf C (X'.offDiscs_endPts z k) (X'.endPts_notMem e k)
  let ev : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ) := fun y => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) y w
  have hys : ∀ k, ys k ∉ (endSystem δ S.T.i.X.hB).pts := fun k => Corr.notMem_pts S C (c k)
  have hys' : ∀ k, ys k ∉ S.T.i.X.B.punct := fun k h => hys k ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  -- the points of `y` approach the end
  have a1 : Tendsto ys atTop (𝓝[≠] x.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k h => hys' k (h ▸ x.2)⟩
    have h1 : ContinuousAt (S.glPoint C) z.1 := C.glIso.symm.φ.continuous.continuousAt.comp (X'.continuousAt_toGl p₀' (X'.offDiscs_free z))
    exact h1.tendsto.comp (X'.tendsto_endPts e)
  -- the points of `Q` converge to the point of the loop
  let q : Q := X'.loopPt e (ZSp.par p₀'.1.2.2)
  have a2 : Tendsto (fun k => S.T.i.X.B.u (ys k)) atTop (𝓝 q) := by
    refine X'.L.embedding.tendsto_nhds_iff.2 ((X'.tendsto_mapOf_free p₀'.1.2.2 e).congr fun k => ?_)
    exact S.uOf_corr C hr (c k)
  have a3 := (S.tendsto_fullEv_punct D₀' w x).comp a1
  have a4 : ∀ k, S.cvG C (ys k) (ev (ys k)) = derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 (X'.endPts e k) t.1.2.2 + (X'.shDer p₀'.1.1 (flo X'.hB z.1) t.1.1 + r, 0) := fun k => by
    refine (hw (c k)).trans ?_
    change derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 (X'.endPts e k) t.1.2.2 + (X'.shDer p₀'.1.1 (flo X'.hB (X'.endPts e k)) t.1.1, 0) + (r, 0) = _
    rw [X'.flo_endPts e k, add_assoc]
    exact congrArg (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 (X'.endPts e k) t.1.2.2 + ·) (Prod.ext rfl (add_zero _))
  have a5 := (X'.tendsto_derMap_free p₀'.1.2.2 t.1.2.2 e).add_const ((X'.shDer p₀'.1.1 (flo X'.hB z.1) t.1.1 + r, (0 : RN X'.N)))
  have a6 := a5.congr fun k => (a4 k).symm
  constructor
  · have b1 : Tendsto (fun k => (ev (ys k)).1) atTop (𝓝 (w.1 x).1) := by
      have := ((continuous_fst.tendsto _).comp a3).add_const (w.1 x).1
      rw [Prod.fst_zero, zero_add] at this
      exact this.congr fun k => sub_add_cancel _ _
    have b2 := (continuous_fst.tendsto _).comp a6
    exact (tendsto_nhds_unique b1 b2).trans (add_assoc _ _ _).symm
  · let R : Q → Fin S.T.i.X.N → ℝ := fun q => tanMap E (emC S.T.i.X.L) q (H.reeb q)
    have hR : Continuous R := by
      have h1 : Continuous fun q => (S.𝒜.A (emC S.T.i.X.L q) (1, 0)).2 := continuous_snd.comp ((S.𝒜.smooth_A.continuous.comp S.𝒜.emb.contMDiff.continuous).clm_apply continuous_const)
      exact h1.congr fun q => congrArg Prod.snd (S.𝒜.A_one q)
    have b1 : Tendsto (fun k => (ev (ys k)).2) atTop (𝓝 (((w.1 x).2 * (D₀' x).A) • R q)) := by
      have h1 := ((continuous_snd.tendsto _).comp a3).add (((hR.tendsto q).comp a2).const_smul ((w.1 x).2 * (D₀' x).A))
      rw [Prod.snd_zero, zero_add] at h1
      exact h1.congr fun k => sub_add_cancel _ _
    have b2 : Tendsto (fun k => fderiv ℝ C.Θ (mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB S.T.i.X.v₀ (ys k)).2) atTop (𝓝 (fderiv ℝ C.Θ (S.T.i.X.L.emb q))) := by
      refine (((C.smooth_Θ.continuous_fderiv (by simp)).comp S.T.i.X.L.smooth.continuous).tendsto q).comp a2 |>.congr fun k => ?_
      exact congrArg (fderiv ℝ C.Θ) (congrArg Prod.snd (S.T.i.X.h₀.1 _ (hys' k))).symm
    have b3 := (isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ C.Θ (S.T.i.X.L.emb q), (crdN S.T.i.X.N).symm (((w.1 x).2 * (D₀' x).A) • R q))).comp (b2.prodMk_nhds (((crdN S.T.i.X.N).symm.continuous.tendsto _).comp b1))
    have b4 := (continuous_snd.tendsto _).comp a6
    have b5 := tendsto_nhds_unique b3 b4
    have b6 : fderiv ℝ C.Θ (S.T.i.X.L.emb q) ((crdN S.T.i.X.N).symm (((w.1 x).2 * (D₀' x).A) • R q)) = ((w.1 x).2 * (D₀' x).A) • X'.reebN q := by
      rw [map_smul, map_smul]
      exact congrArg _ (fderiv_tanMap C.smooth_Θ C.Θ_emb q (H.reeb q))
    have b7 : ((w.1 x).2 * (D₀' x).A) • X'.reebN q = ((endConst (ZSp.par t.1.2.2) e).2 * (e.sgn * perOf X'.B e.pt)) • X'.reebN q := (b6.symm.trans b5).trans (add_zero _)
    exact smul_left_injective ℝ (X'.reebN_ne_zero q) b7

/-! ## 4. The isomorphism of the constants -/

/-- **The constants at the free ends of `X'` and at the ends of `y`**: the permutation `freeGl` of the ends, and `λ ↦ λ s / A` for the slopes `s` at the ends of `X'` and `A` at those of `y`. In the coordinates `ζ = b + i A λ` it is a permutation. -/
def sigmaGl (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (s : FreePunct X'.B → ℝ) (hs : ∀ z, s z ≠ 0) : (FreePunct X'.B → ℝ × ℝ) ≃L[ℝ] ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun c x => ((c ((S.freeGl C).symm x)).1, (c ((S.freeGl C).symm x)).2 * s ((S.freeGl C).symm x) * (D₀' x).A⁻¹)
      map_add' := fun c c' => funext fun x => Prod.ext rfl (by simp only [Pi.add_apply, Prod.snd_add]; ring)
      map_smul' := fun r c => funext fun x => Prod.ext rfl (by simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
      invFun := fun c z => ((c (S.freeGl C z)).1, (c (S.freeGl C z)).2 * (D₀' (S.freeGl C z)).A * (s z)⁻¹)
      left_inv := fun c => funext fun z => by
        have hA := slope_ne_zero_of_orbit S.𝒪.hasOrbitEnds D₀' (S.freeGl C z)
        have h1 := hs z
        simp only [Equiv.symm_apply_apply]
        refine Prod.ext rfl ?_
        change (c z).2 * s z * _⁻¹ * _ * (s z)⁻¹ = (c z).2
        rw [inv_mul_cancel_right₀ hA, mul_inv_cancel_right₀ h1]
      right_inv := fun c => funext fun x => by
        have hA := slope_ne_zero_of_orbit S.𝒪.hasOrbitEnds D₀' x
        have h1 := hs ((S.freeGl C).symm x)
        simp only [Equiv.apply_symm_apply]
        refine Prod.ext rfl ?_
        change (c x).2 * _ * (s _)⁻¹ * s _ * _⁻¹ = (c x).2
        rw [inv_mul_cancel_right₀ h1, show (D₀' (S.freeGl C ((S.freeGl C).symm x))).A = (D₀' x).A from congrArg (fun x => (D₀' x).A) ((S.freeGl C).apply_symm_apply x), mul_inv_cancel_right₀ hA] }

theorem sigmaGl_apply (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (s : FreePunct X'.B → ℝ) (hs : ∀ z, s z ≠ 0) (c : FreePunct X'.B → ℝ × ℝ) (z : FreePunct X'.B) :
    S.sigmaGl C D₀' s hs c (S.freeGl C z) = ((c z).1, (c z).2 * s z * (D₀' (S.freeGl C z)).A⁻¹) := by
  change ((c ((S.freeGl C).symm (S.freeGl C z))).1, (c ((S.freeGl C).symm (S.freeGl C z))).2 * s ((S.freeGl C).symm (S.freeGl C z)) * _) = _
  rw [Equiv.symm_apply_apply]

/-- **The isomorphism is complex linear** for the complex structures `(b, λ) ↦ (-A λ, b / A)` on both sides, as in `constRot`. -/
theorem sigmaGl_rot (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (s : FreePunct X'.B → ℝ) (hs : ∀ z, s z ≠ 0) (c : FreePunct X'.B → ℝ × ℝ) :
    S.sigmaGl C D₀' s hs (fun z => (-s z * (c z).2, (s z)⁻¹ * (c z).1)) = constRot D₀' (S.sigmaGl C D₀' s hs c) := funext fun x => by
  obtain ⟨z, rfl⟩ := (S.freeGl C).surjective x
  have hA := slope_ne_zero_of_orbit S.𝒪.hasOrbitEnds D₀' (S.freeGl C z)
  have h1 := hs z
  rw [constRot_apply, sigmaGl_apply, sigmaGl_apply]
  refine Prod.ext ?_ ?_
  · simp only; field_simp
  · simp only; field_simp

variable {S C} in
/-- **The constants of a glued element** are the image under `sigmaGl` of the constants of the direction at the free ends, shifted with the floors. -/
theorem glued_const_eq (hr : ∀ l, p₀'.1.1 l ≠ 0) (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (t : X'.Sp 0) (r : ℝ)
    {w : Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)}
    (hw : ∀ p : S.Corr C, S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 w) = X'.glDer p₀' p.1.1 t + (r, 0))
    (s : FreePunct X'.B → ℝ) (hs : ∀ z, s z ≠ 0) (hs' : ∀ z, s z = PEnd.sgn (.inr (.inr z)) * perOf X'.B z.1) :
    w.1 = S.sigmaGl C D₀' s hs fun z => ((endConst (ZSp.par t.1.2.2) (.inr (.inr z))).1 + (X'.shDer p₀'.1.1 (flo X'.hB z.1) t.1.1 + r), (endConst (ZSp.par t.1.2.2) (.inr (.inr z))).2) := funext fun x => by
  obtain ⟨z, rfl⟩ := (S.freeGl C).surjective x
  obtain ⟨h1, h2⟩ := glued_const_free hr D₀' t r hw (S.freeGl C z) z (S.glIso_freeGl C z)
  have hA := slope_ne_zero_of_orbit S.𝒪.hasOrbitEnds D₀' (S.freeGl C z)
  rw [sigmaGl_apply]
  refine Prod.ext (h1.trans (add_assoc _ _ _)) ?_
  change _ = _ * s z * _
  rw [hs' z, ← h2, mul_inv_cancel_right₀ hA]

/-! ## 5. The free ends of the two parts -/

section Parts

variable [∀ i, Fintype (X'.floorPart.sys i).Γ] {p : ∀ i, (X'.floorPart.sys i).Γ → Prop} (hp : ∀ i (y : (X'.floorPart.sys i).Γ), p i y ↔ X'.floorPart.val i y.1 ∉ X'.B.neg ∪ X'.B.pos)

/-- **The free ends of the two parts of `X'`** are the free ends of `X'`; `p i` says that an end of the part `i` is at an interface. -/
def _root_.SFT.ChartData.freeParts : (Σ i, {y : (X'.floorPart.sys i).Γ // ¬ p i y}) ≃ FreePunct X'.B :=
  Equiv.ofBijective (fun q => ⟨X'.floorPart.val q.1 q.2.1.1, by_contra fun h => q.2.2 ((hp _ _).2 h)⟩) (by
    refine ⟨fun q q' h => ?_, fun z => ?_⟩
    · obtain ⟨i, y⟩ := q
      obtain ⟨i', y'⟩ := q'
      have h1 := (X'.floorPart.bijective_sigma (· ∈ (endSystem δ X'.hB).Γ)).1 (a₁ := ⟨i, y.1⟩) (a₂ := ⟨i', y'.1⟩) (Subtype.ext (congrArg Subtype.val h : X'.floorPart.val i y.1.1 = X'.floorPart.val i' y'.1.1))
      obtain rfl : i = i' := congrArg Sigma.fst h1
      have h2 : y.1 = y'.1 := eq_of_heq (Sigma.mk.inj h1).2
      rw [Subtype.ext h2]
    · obtain ⟨i, y, hy⟩ := X'.floorPart.exists_val z.1
      have h1 : X'.floorPart.val i y ∈ X'.B.punct := hy ▸ PEnd.pt_mem (.inr (.inr z))
      exact ⟨⟨i, ⟨⟨y, h1⟩, fun h => (hp i ⟨y, h1⟩).1 h (hy ▸ z.2)⟩⟩, Subtype.ext hy⟩)

theorem _root_.SFT.ChartData.freeParts_val (q : Σ i, {y : (X'.floorPart.sys i).Γ // ¬ p i y}) : (ChartData.freeParts hp q).1 = X'.floorPart.val q.1 q.2.1.1 := rfl

/-- **The constants at the free ends of the upper and of the lowest floor together.** -/
def _root_.SFT.ChartData.sigmaParts : (({y : (X'.floorPart.sys true).Γ // ¬ p true y} → ℝ × ℝ) × ({y : (X'.floorPart.sys false).Γ // ¬ p false y} → ℝ × ℝ)) ≃L[ℝ] (FreePunct X'.B → ℝ × ℝ) :=
  let F : (({y : (X'.floorPart.sys true).Γ // ¬ p true y} → ℝ × ℝ) × ({y : (X'.floorPart.sys false).Γ // ¬ p false y} → ℝ × ℝ)) → (Σ i, {y : (X'.floorPart.sys i).Γ // ¬ p i y}) → ℝ × ℝ := fun c q => match q with
    | ⟨true, y⟩ => c.1 y
    | ⟨false, y⟩ => c.2 y
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun c z => F c ((ChartData.freeParts hp).symm z)
      map_add' := fun c c' => funext fun z => by
        change F (c + c') _ = F c _ + F c' _
        rcases (ChartData.freeParts hp).symm z with ⟨_ | _, y⟩ <;> rfl
      map_smul' := fun r c => funext fun z => by
        change F (r • c) _ = r • F c _
        rcases (ChartData.freeParts hp).symm z with ⟨_ | _, y⟩ <;> rfl
      invFun := fun c => (fun y => c (ChartData.freeParts hp ⟨true, y⟩), fun y => c (ChartData.freeParts hp ⟨false, y⟩))
      left_inv := fun c => Prod.ext (funext fun y => congrArg (F c) ((ChartData.freeParts hp).symm_apply_apply ⟨true, y⟩)) (funext fun y => congrArg (F c) ((ChartData.freeParts hp).symm_apply_apply ⟨false, y⟩))
      right_inv := fun c => funext fun z => by
        obtain ⟨⟨_ | _, y⟩, rfl⟩ := (ChartData.freeParts hp).surjective z
        · exact congrArg (F _) ((ChartData.freeParts hp).symm_apply_apply ⟨false, y⟩)
        · exact congrArg (F _) ((ChartData.freeParts hp).symm_apply_apply ⟨true, y⟩) }

theorem _root_.SFT.ChartData.sigmaParts_symm_apply (c : FreePunct X'.B → ℝ × ℝ) : (ChartData.sigmaParts hp).symm c = (fun y => c (ChartData.freeParts hp ⟨true, y⟩), fun y => c (ChartData.freeParts hp ⟨false, y⟩)) := rfl

variable (D : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u) (hD : ∀ z : FreePunct X'.B, (D ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0)

/-- **The constants at the free ends of the two parts, the upper floors first, and at the ends of `y`**: the bijection `freeGl` of the ends. The constants of the parts refer to the choice `D` at the punctures of `X'`, those of `y` to `D₀'`. -/
def sigmaFloors (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) :
    (({y : (X'.floorPart.sys true).Γ // ¬ p true y} → ℝ × ℝ) × ({y : (X'.floorPart.sys false).Γ // ¬ p false y} → ℝ × ℝ)) ≃L[ℝ] ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) :=
  (ChartData.sigmaParts hp).trans (S.sigmaGl C D₀' (fun z => (D ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A) hD)

/-- **The isomorphism `sigmaFloors` is complex linear** for `partRot` on the parts and `constRot` at `y`. -/
theorem sigmaFloors_rot (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (c : ({y : (X'.floorPart.sys true).Γ // ¬ p true y} → ℝ × ℝ) × ({y : (X'.floorPart.sys false).Γ // ¬ p false y} → ℝ × ℝ)) :
    S.sigmaFloors C hp D hD D₀' (partRot (X'.floorPart.choice D true) (fun y => ¬ p true y) c.1, partRot (X'.floorPart.choice D false) (fun y => ¬ p false y) c.2) = constRot D₀' (S.sigmaFloors C hp D hD D₀' c) := by
  obtain ⟨c, rfl⟩ := (ChartData.sigmaParts hp).symm.surjective c
  refine Eq.trans (congrArg (S.sigmaGl C D₀' _ hD) ?_) ((S.sigmaGl_rot C D₀' _ hD c).trans (congrArg (fun c => constRot D₀' (S.sigmaGl C D₀' _ hD c)) ((ChartData.sigmaParts hp).apply_symm_apply c).symm))
  exact (ChartData.sigmaParts hp).symm.injective (((ChartData.sigmaParts hp).symm_apply_apply _).trans rfl)

end Parts

end CentreSetup

end All

end SFT
