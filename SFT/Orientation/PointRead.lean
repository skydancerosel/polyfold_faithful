import SFT.Orientation.PointCross

/-!
# The orientation at a point near the centre of a chart, read in the chart without a retraction

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4 and Lecture 11.1.

`S` are the choices in a chart centred at a smooth object `x`, `𝓣` is the chart without a retraction near `x` in which the principal part of `∂̄_J̃` is the filled section, `y` is a smooth object near `x`, and `S₁` are choices in a chart centred at `y`, with the decoration which is
transported from `x` to `y` in the chart of `S`.

* `CentreSetup.isVar_of_isDerPt`, `CentreSetup.related_pt`: the variables; `CentreSetup.formRel_unit`: the forms; `CentreSetup.ends_unit`: the decorations.
* **`CentreSetup.isReadBy_or`**: the orientation given by `S₁` is read in `𝓣` as the orientation `θ`, if the gluing map at `y` takes `θ` to the orientation of the operator of the floor at `y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

universe u

/-- **Gluing maps and factorizations**: if `(Λ A₁, Γ Γ₁)` takes `o` to the value of `(Λ, Γ)` at `θ`, then `(A₁, Γ₁)` takes `o` to `θ`. -/
theorem exists_glue_of_glue {F₁ F₂ F₃ G₁ G₂ G₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [CompleteSpace G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] [CompleteSpace G₃]
    {D₁ : FredholmOp F₁ G₁} {D₂ : FredholmOp F₂ G₂} {D₃ : FredholmOp F₃ G₃} {A : F₁ ≃L[ℝ] F₃} {T : G₁ ≃L[ℝ] G₃} {Λ : F₂ ≃L[ℝ] F₃} {Γ : G₂ ≃L[ℝ] G₃} (hN : Orientation.Near A T D₁ D₃) (hn : Orientation.Near Λ Γ D₂ D₃)
    {A₁ : F₁ ≃L[ℝ] F₂} {Γ₁ : G₁ ≃L[ℝ] G₂} (hA : ∀ v, A v = Λ (A₁ v)) (hT : ∀ ζ, T ζ = Γ (Γ₁ ζ)) {o : Or D₁} {θ : Or D₂} (h : glue hN o = glue hn θ) : ∃ h7 : Orientation.Near A₁ Γ₁ D₁ D₂, glue h7 o = θ := by
  have h7 : Orientation.Near A₁ Γ₁ D₁ D₂ := near_congr₂ (hN.trans hn.symm) (fun v => (congrArg Λ.symm (hA v)).trans (Λ.symm_apply_apply (A₁ v))) fun ζ => (congrArg Γ.symm (hT ζ)).trans (Γ.symm_apply_apply (Γ₁ ζ))
  refine ⟨h7, glue_injective hn ?_⟩
  rw [glue_glue h7 hn (h7.trans hn), ← h]
  exact Orientation.glue_congr _ _ (fun v => (hA v).symm) (fun ζ => (hT ζ).symm) _

/-- A relation `Moves` whose values are those of an isomorphism `T`. -/
theorem exists_glue_of_moves {F₁ F₃ G₁ G₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] [CompleteSpace G₃]
    {D₁ : FredholmOp F₁ G₁} {D₃ : FredholmOp F₃ G₃} {A : F₁ ≃L[ℝ] F₃} {T : G₁ ≃L[ℝ] G₃} {o : Or D₁} {o' : Or D₃} {R : G₁ → G₃ → Prop} (h : Moves A o o' R) (hR : ∀ ζ ζ', R ζ ζ' → ζ' = T ζ) : ∃ hN : Orientation.Near A T D₁ D₃, glue hN o = o' := by
  obtain ⟨T₀, hN, hT, hG⟩ := h
  obtain rfl : T₀ = T := ContinuousLinearEquiv.ext (funext fun ζ => hR ζ _ (hT ζ))
  exact ⟨hN, hG⟩

private theorem hasDerivAt_snd_pt {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {f' : F × G} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => (f t).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivAt t h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

/-! ## 1. The variables -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hys : y ∈ a.S.A.X.PObj.smoothSet}

namespace CentreSetup

variable (S : CentreSetup a 𝔉 bp hx) (S₁ : CentreSetup a 𝔉 bp hys) (hy : y ∈ S.T.V) {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O}
  {Φ₀ : Building.Iso (S₁.T.i.X.glued S₁.T.i.X.center S₁.T.i.X.center_mem) (S.T.i.X.glued (S.pt p) hp)}

/-- The map `A(p₀)` of the chart. -/
private theorem A_cen_pt : S.M.A ((KSrc S.T.i.X S.𝒜 S.h).toBase 1 S.M.cen) = S.Fc.A S.T.i.X.center :=
  (congrFun S.M_A _).trans (congrArg S.Fc.A ((congrArg (fun p => S.C.fwd (inclK p)) S.M_cen).trans ((congrArg S.C.fwd (inclK_kcen S.C)).trans S.C.fwd_cen)))

theorem isOpen_MW : IsOpen S.M.W := by
  obtain ⟨-, O, hO, e⟩ := S.M.relOpen
  rw [e, show O ∩ kquad S.T.i.X S.𝒜 S.h = O from inter_eq_left.2 fun p _ m => isEmptyElim m]; exact hO

theorem g_eq (u : S.Src 0) : S.M.g u = S.pt u := congrFun S.M_g u

/-- The derivative of `u ↦ F(u)`, the parametrization of the space of maps, at a point of the level `1`. -/
abbrev dpt (z : S.Src 1) : S.Src 0 →L[ℝ] S.T.i.X.Sp 0 := scDeriv (E := S.Src) (F := S.T.i.X.Sp) S.M.W S.M.g z

/-- The derivative of a transition from the centre of the chart at `y` to the point `p` of the chart at `x`. -/
abbrev dtrP (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀) : S₁.T.i.X.Sp 0 →L[ℝ] S.T.i.X.Sp 0 := scDeriv (E := S₁.T.i.X.Sp) (F := S.T.i.X.Sp) (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f S₁.zc

/-- The derivative along a line of the level `1`. -/
theorem hasDerivAt_line {z : S.Src 1} (hz : S.Src.toBase 1 z ∈ S.M.W) (q : S.Src 1) : HasDerivAt (fun t : ℝ => S.pt (S.Src.toBase 1 z + t • S.Src.toBase 1 q)) (S.dpt z (S.Src.toBase 1 q)) 0 := by
  have k1 := (S.M.smooth_g.isSc1.isSc1With_scDeriv.hasFDerivWithinAt z hz).hasFDerivAt ((S.isOpen_MW.preimage (S.Src.toBase 1).continuous).mem_nhds hz)
  have h1 : HasDerivAt (fun t : ℝ => z + t • q) q 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add z
  have k2 := k1.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  refine k2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change S.pt _ = S.M.g (S.Src.toBase 1 (z + t • q))
  rw [map_add, map_smul, S.g_eq]

/-- **The variables of the derivative of the parametrization at `p`** are given by `Λ_p`. -/
theorem isVar_of_isDerPt {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hzW : p ∈ S.M.W) (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} (hΛ : IsDerPt d Λ) (q : S.Src 0) : d.IsVar (S.dpt z q) (d.c.incl (Λ q : d.X₁)) := by
  have hzW' : S.Src.toBase 1 z ∈ S.M.W := by rw [hz]; exact hzW
  have hd : Dense (range (S.Src.toBase 1)) := (S.Src.dense_smooth 0).mono fun q hq => by
    obtain ⟨q₁, h1⟩ := (S.Src.toScScale.mem_smooth_iff.1 hq) 1
    exact ⟨q₁, h1⟩
  have k1 : (fun q => (S.dpt z q).2) = fun q : S.Src 0 => q.2 := Continuous.ext_on hd (continuous_snd.comp (S.dpt z).continuous) continuous_snd fun q hq => by
    obtain ⟨q₁, rfl⟩ := hq
    have h1 : HasDerivAt (fun t : ℝ => (S.pt (S.Src.toBase 1 z + t • S.Src.toBase 1 q₁)).2) (S.dpt z (S.Src.toBase 1 q₁)).2 0 := hasDerivAt_snd_pt (S.hasDerivAt_line hzW' q₁)
    have h2 : HasDerivAt (fun t : ℝ => (S.Src.toBase 1 z).2 + t • (S.Src.toBase 1 q₁).2) (S.Src.toBase 1 q₁).2 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (S.Src.toBase 1 q₁).2).const_add (S.Src.toBase 1 z).2
    exact h1.unique h2
  refine ⟨(congrFun k1 q).trans (hΛ q).1.symm, fun y hy => ?_⟩
  have hy' : y ∉ S.T.i.X.B.punct := fun h1 => hy ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h1))
  let φ : S.Src 0 → ℝ × RN S.T.i.X.N := fun p' => mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y
  have hφ : HasFDerivAt φ (fderiv ℝ φ p) p := ((hΛ 0).2 y hy).1
  let R : S.T.i.X.Sp 0 →L[ℝ] (ZSp δ S.T.i.X.hB S.T.i.X.N) 0 := (ContinuousLinearMap.snd ℝ (FloorNode S.T.i.X.B → ℂ) ((ZSp δ S.T.i.X.hB S.T.i.X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin S.T.i.X.B.top → ℝ) ((FloorNode S.T.i.X.B → ℂ) × (ZSp δ S.T.i.X.hB S.T.i.X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ S.T.i.X.𝓕.DefPar)
  have k2 : (fun q => derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L (S.pt p).1.2.2 y (S.dpt z q).1.2.2) = fun q => fderiv ℝ φ p q :=
    Continuous.ext_on hd ((derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L (S.pt p).1.2.2 y).continuous.comp (R.continuous.comp (S.dpt z).continuous)) (fderiv ℝ φ p).continuous fun q hq => by
      obtain ⟨q₁, rfl⟩ := hq
      have h1 := Perturbation.Change.hasDerivAt_uOf_pt (p := fun t : ℝ => S.pt (S.Src.toBase 1 z + t • S.Src.toBase 1 q₁)) (p₀ := S.pt p) (by simp only [zero_smul, add_zero]; rw [hz]) (S.hasDerivAt_line hzW' q₁) hy'
      have h2 : HasDerivAt (fun t : ℝ => S.Src.toBase 1 z + t • S.Src.toBase 1 q₁) (S.Src.toBase 1 q₁) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (S.Src.toBase 1 q₁)).const_add (S.Src.toBase 1 z)
      have h3 := hφ.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [zero_smul, add_zero, hz])
      exact h1.unique h3
  exact (congrFun k2 q).trans ((hΛ q).2 y hy).2

variable {S S₁}

/-- **The relation in smooth directions**, from the centre of the chart at `y` to the point `p` of the chart at `x`. -/
theorem related_smooth_pt (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀) {q : S₁.Src 0} (hq : q ∈ S₁.Src.smooth) {w₁ : DomX S₁.T.i.X S₁.𝒜 S₁.h}
    {w₂ : S.T.i.X.𝓕.DefPar × Dom ((S.T.i.X.ptEnds (S.pt p).2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 d.h) (le_refl 2)} (h1 : IsVarOf S₁.D₀ (S₁.Dgc q) w₁) (h2 : d.IsVar (dtrP S S₁ C (S₁.Dgc q)) w₂) :
    IsRelatedAlong S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h S₁.D₀ d.D₀ (le_refl 2) 0 S₁.T.i.X.B.special S₁.T.i.X.𝓕.domainVar d.𝒱 S₁.T.i.X.floorLev w₁ w₂ 0 := by
  have hs : S₁.Src.toBase 1 S₁.M.cen ∈ S₁.Src.smooth := by rw [S₁.M_cen]; exact kcen_mem_smooth
  obtain ⟨γ, γ', g1, g2, g3, g4⟩ := exists_curve (F := S₁.T.i.X.Sp) S₁.isOpen_MW S₁.M.smooth_g S₁.M.cen_mem hs hq
  have h0 : S₁.T.i.X.Sp.toBase 1 (γ 0) = S₁.T.i.X.center := g2.trans (S₁.M.g_cen.trans S₁.centred)
  have hz : γ 0 = S₁.zc := S₁.T.i.X.Sp.toBase_injective 1 (h0.trans S₁.toBase_zc.symm)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), S₁.T.i.X.Sp.toBase 1 (γ t) ∈ S₁.T.i.X.O := g1.mono fun t ht => by rw [ht.2]; exact (S₁.T.mem_chart_O.1 (S₁.M.maps_g ht.1)).choose
  have hO : C.O ∩ {p : S₁.T.i.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} = C.O := inter_eq_left.2 fun p _ m => isEmptyElim m
  have hzO : S₁.T.i.X.Sp.toBase 1 S₁.zc ∈ C.O := by rw [S₁.toBase_zc]; exact C.tr.mem
  have hf : HasDerivAt (fun t => C.f (S₁.T.i.X.Sp.toBase 1 (γ t))) (dtrP S S₁ C (S₁.Dgc q)) 0 := by
    have k1 := (C.tr.smooth.isSc1.isSc1With_scDeriv.hasFDerivWithinAt S₁.zc (by rw [ScBanach.mem_lvlSet, hO]; exact hzO)).hasFDerivAt (by
      change S₁.T.i.X.Sp.toBase 1 ⁻¹' _ ∈ _
      rw [hO]
      exact (C.tr.isOpen.preimage (S₁.T.i.X.Sp.toBase 1).continuous).mem_nhds hzO)
    have k2 := k1.comp_hasDerivAt_of_eq (0 : ℝ) g3 hz.symm
    refine (congrArg (fun z => HasDerivAt (fun t => C.f (S₁.T.i.X.Sp.toBase 1 (γ t))) (dtrP S S₁ C z) 0) g4).mp k2
  have h1' : IsVarOf S₁.D₀ (S₁.T.i.X.Sp.toBase 1 γ') w₁ := by rw [g4]; exact h1
  exact Perturbation.Change.related_of_curve_pt d C S₁.top_eq S.top_eq S₁.T.i.D.toFormData h0 g3 hm hf h1' h2

/-- **The relation in all directions.** `A` is the derivative of the change of the charts, read in the parametrizations. -/
theorem related_pt {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hzW : p ∈ S.M.W) (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} (hΛ : IsDerPt d Λ) (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀) {A : S₁.Src 0 →L[ℝ] S.Src 0}
    (hA : ∀ q, S.dpt z (A q) = dtrP S S₁ C (S₁.Dgc q)) {N : S₁.Src 0 →L[ℝ] S₁.Src 0} (h1 : ∀ q, IsVarOf S₁.D₀ (S₁.Dgc q) (S₁.var N q)) (q : S₁.Src 0) :
    IsRelatedAlong S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h S₁.D₀ d.D₀ (le_refl 2) 0 S₁.T.i.X.B.special S₁.T.i.X.𝓕.domainVar d.𝒱 S₁.T.i.X.floorLev (S₁.var N q) (d.c.incl (Λ (A q) : d.X₁)) 0 :=
by
  have : Nonempty S₁.T.i.X.Srf.S := ⟨(S₁.T.i.X.A.nonempty 0).choose⟩
  have : Nonempty (S.T.i.X.Srf.withJ (S.T.i.X.strJ (S.pt p).2)).S := ⟨(S.T.i.X.A.nonempty 0).choose⟩
  have h2 : ∀ q, d.IsVar (dtrP S S₁ C (S₁.Dgc q)) (d.c.incl (Λ (A q) : d.X₁)) := fun q => by
    exact (congrArg (fun w => d.IsVar w (d.c.incl (Λ (A q) : d.X₁))) (hA q)).mp (S.isVar_of_isDerPt hz hzW d hΛ (A q))
  exact isRelatedAlong_of_dense S₁.T.i.X.finite_marked S₁.T.i.X.holFields_marked (S₁.var N) (d.c.incl ∘L (Submodule.subtypeL _) ∘L (Λ : S.Src 0 →L[ℝ] d.Dm) ∘L A) (S₁.Src.dense_smooth 0) (fun q hq => related_smooth_pt d C hq (h1 q) (h2 q)) q

/-! ## 2. The isomorphism of the buildings over `y` -/

variable (S S₁) in
/-- **`Φ₀` is the identity of `y`**, read in the chart centred at `y` and in the chart centred at `x`. -/
def IsUnitIso (Φ₀ : Building.Iso (S₁.T.i.X.glued S₁.T.i.X.center S₁.T.i.X.center_mem) (S.T.i.X.glued (S.pt p) hp)) : Prop :=
  transOf S₁.T.i.full S.T.i.full (S₁.T.ψ y) (S.T.ψ y) (ChartTriv.morIso (T := S₁.T) (T' := S.T) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) S₁.T.mem hy) = transOf S₁.T.i.full S.T.i.full ⟨⟨S₁.T.i.X.center, S₁.T.i.X.center_mem⟩⟩ ⟨⟨S.pt p, hp⟩⟩ Φ₀

theorem exists_isUnitIso (hpy : (S.T.pt y).1 = S.pt p) : ∃ Φ₀, IsUnitIso S S₁ hy (p := p) (hp := hp) Φ₀ :=
  exists_eq_transOf (b := transOf S₁.T.i.full S.T.i.full (S₁.T.ψ y) (S.T.ψ y) (ChartTriv.morIso (T := S₁.T) (T' := S.T) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) S₁.T.mem hy)) (p := ⟨⟨S₁.T.i.X.center, S₁.T.i.X.center_mem⟩⟩) (p' := ⟨⟨S.pt p, hp⟩⟩)
    (ULift.down_injective (Subtype.ext S₁.centred)) (ULift.down_injective (Subtype.ext hpy))

variable {hy}

/-- **The change of the charts at `y`** is the derivative of the transition. -/
theorem transferT_eq (h : IsUnitIso S S₁ hy Φ₀) (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀) (v : ↥(S₁.T.centrePt S₁.T.mem hys).T) :
    (show S.T.i.X.Sp 0 from ((S₁.T.centrePt S₁.T.mem hys).transferT (S.T.centrePt hy hys) v).1) = dtrP S S₁ C (show S₁.T.i.X.Sp 0 from v.1) :=
  (crossT_unit a.S.A.E (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hys (S₁.T.centrePt S₁.T.mem hys) (S.T.centrePt hy hys) v).symm.trans
    (ChartTriv.crossT_eq_change' (T := S₁.T) (T' := S.T) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hy hys hys C h v)

/-- **The values of the forms** of a vector over `y` in the two charts. -/
theorem formRel_unit (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΓ : IsFibrePt d Γ) (h : IsUnitIso S S₁ hy Φ₀) (k : ↥(S₁.T.centrePt S₁.T.mem hys).K) :
    FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0 (S₁.M.fibre k) (Γ (S.Fc.A (S.pt p) (show S.T.i.X.Fm 0 from ((S₁.T.centrePt S₁.T.mem hys).transferK (S.T.centrePt hy hys) k).1))) := by
  let p₁ := S₁.T.centrePt S₁.T.mem hys
  let p₂ := S.T.centrePt hy hys
  let ξ : S₁.T.i.X.Fm 0 := (k.1 : p₁.c.F 0)
  let ξ' : S.T.i.X.Fm 0 := ((p₁.transferK p₂ k).1 : p₂.c.F 0)
  have m1 : ξ ∈ S₁.T.i.X.Fm.levelSub (S₁.T.i.D.model.fib (S₁.T.ψ y).down) 0 := S₁.T.mem_fib_pt S₁.T.mem hys k
  have m2 : ξ' ∈ S.T.i.X.Fm.levelSub (S.T.i.D.model.fib (S.T.ψ y).down) 0 := S.T.mem_fib_pt hy hys (p₁.transferK p₂ k)
  have e2 : ((crossK a.S.A.E (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hys hys p₁ p₂ k).1 : p₂.c.F 0) = ξ' := crossK_unit a.S.A.E (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hys p₁ p₂ k
  have h1 := ChartTriv.crossK_eq_morIso' (T := S₁.T) (T' := S.T) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hy hys hys k ξ m1 rfl ξ' m2 e2
  have h0 : transOf S₁.T.i.full S.T.i.full (S₁.T.ψ y) (S.T.ψ y) (ChartTriv.morIso (T := S₁.T) (T' := S.T) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) S₁.T.mem hy) = transOf S₁.T.i.full S.T.i.full ⟨⟨S₁.T.i.X.center, S₁.T.i.X.center_mem⟩⟩ ⟨⟨S.pt p, hp⟩⟩ Φ₀ := h
  have h4 := act_point (hX := S₁.T.i.full) (hX' := S.T.i.full) (p := S₁.T.ψ y) (p' := S.T.ψ y) (p₀' := S.pt p) (hp' := hp) (Φ₀ := Φ₀) S₁.T.i.D S.T.i.D h0 (ξ := ξ) m1 (ξ' := ξ') m2 h1
  obtain ⟨n1, n2, h2⟩ := h4
  have e3 : S₁.M.fibre k = S₁.Fc.A S₁.T.i.X.center ξ := (S₁.M.fibre_apply k).trans (DFunLike.congr_fun (A_cen_pt S₁) _)
  have h3 := formRel_point d S₁.Fc S₁.T.i.D S.T.i.D ⟨ξ, n1⟩ ⟨ξ', n2⟩ h2 (hΓ ⟨ξ', n2⟩)
  exact (congrArg (fun w => FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0 w (Γ (S.Fc.A (S.pt p) ξ'))) e3).mpr h3

/-- **The decorations**: the choices at `y` have the decoration which is transported from `x` in the chart of `S`. -/
theorem ends_unit (h : IsUnitIso S S₁ hy Φ₀) (e : S₁.deco = ModelDeco.loc S.T S.T.mem S.deco hy) : S.d.toDeco.ends = S₁.d.toDeco.ends.map (isoPt S.T.i.X.nodalPts_eq_empty Φ₀).φ ∧
    ∀ y, (bld S₁.T.i.X.hB).IsFree y → ∃ s : ℝ, 0 < s ∧ S.T.i.X.Srf.rotL ((isoPt S.T.i.X.nodalPts_eq_empty Φ₀).φ y) (S.T.i.X.turn (S.pt p) ((isoPt S.T.i.X.nodalPts_eq_empty Φ₀).φ y)) (S.d.ray ((isoPt S.T.i.X.nodalPts_eq_empty Φ₀).φ y)) = s • (isoPt S.T.i.X.nodalPts_eq_empty Φ₀).D y (S₁.d.ray y) := by
  have h1 : ModelDeco.inTriv S.T hy S₁.deco = transport bp (S.T.pt y).2 S.d.cls := by
    rw [e, ModelDeco.loc, Equiv.apply_symm_apply]
    have h2 : ModelDeco.inTriv S.T S.T.mem S.deco = transport bp (S.T.pt x).2 S.d.cls := Equiv.apply_symm_apply _ _
    rw [h2]
    exact congrArg (transport bp (S.T.pt y).2) ((transport bp (S.T.pt x).2).symm_apply_apply _)
  have h3 := ModelDeco.inTriv_act (bp := bp) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) S₁.T S.T S₁.T.mem hy S₁.deco
  have h4 : ModelDeco.inTriv S₁.T S₁.T.mem S₁.deco = transport bp (S₁.T.pt y).2 S₁.d.cls := Equiv.apply_symm_apply _ _
  rw [ModelDeco.act_unit, h1, h4] at h3
  exact ends_point S.T.i.X.nodalPts_eq_empty (deco_point h h3)

/-! ## 3. The chart without a retraction -/

variable (𝓣 : TrivIso a.S.A.B (KSrc S.T.i.X S.𝒜 S.h) ((mapBundle S.𝒜 S.h).sp 2 le_rfl) (kquad S.T.i.X S.𝒜 S.h)) (hyV : y ∈ 𝓣.chart.φ.source)

/-- The object `y` as a point of the chart `𝓣`. -/
abbrev fullPt : ChartPoint a.S.A.B y := chartPtOf 𝓣.chart 𝓣.isChart_chart hyV hys

/-- **The change from `𝓣` to the chart of `S`** is the derivative of the parametrization `u ↦ F(u)`. -/
theorem full_baseDeriv (hy : y ∈ S.T.V) (h5 : ∀ u, (S.T.pt (𝓣.pt u)).1 = S.pt u.1) {z : S.Src 1} (hz : S.Src.toBase 1 z = 𝓣.par y) (hzW : 𝓣.par y ∈ S.M.W) (v : S.Src 0) :
    (show S.T.i.X.Sp 0 from (fullPt (hys := hys) 𝓣 hyV).baseDeriv (S.T.centrePt hy hys) v) = S.dpt z v := by
  set q := fullPt (hys := hys) 𝓣 hyV with hq
  have hqz : (show S.Src 1 from q.z) = z := S.Src.toBase_injective 1 (q.toBase_z.trans hz.symm)
  let R := q.baseRet (S.T.centrePt hy hys)
  obtain ⟨c1, O, hO, eO⟩ := R.relOpen
  have hU : IsRelOpenInQuadrant (KSrc S.T.i.X S.𝒜 S.h) (kquad S.T.i.X S.𝒜 S.h) ((O ∩ S.M.W) ∩ kquad S.T.i.X S.𝒜 S.h) := ⟨c1, _, hO.inter S.isOpen_MW, rfl⟩
  have hsub : (O ∩ S.M.W) ∩ kquad S.T.i.X S.𝒜 S.h ⊆ R.U := fun u hu => by rw [eO]; exact ⟨hu.1.1, hu.2⟩
  have heq : ∀ u ∈ (O ∩ S.M.W) ∩ kquad S.T.i.X S.𝒜 S.h, (show S.T.i.X.Sp 0 from (q.c.φ.transition (S.T.centrePt hy hys).c.φ ∘ R) u) = S.M.g u := fun u hu => by
    obtain ⟨y', a1, a2, a3⟩ := q.exists_eq_of_mem_baseRet (S.T.centrePt hy hys) (hsub hu)
    have a4 : r q.c.R u = u := p1ol_full_r 𝓣.full_chart ((q.baseRet_U_subset _) (hsub hu))
    have a5 : 𝓣.par y' = u := (a4.symm.trans a3).symm
    have a6 : y' ∈ 𝓣.V := 𝓣.chart_source ▸ a1
    have a7 : (q.c.φ.transition (S.T.centrePt hy hys).c.φ ∘ R) u = (S.T.centrePt hy hys).c.φ y' := by
      change q.c.φ.transition (S.T.centrePt hy hys).c.φ (r q.c.R u) = _
      rw [a3]; exact q.c.φ.transition_apply (S.T.centrePt hy hys).c.φ a1
    refine a7.trans ?_
    change (S.T.pt y').1 = _
    have b1 := h5 ⟨𝓣.par y', 𝓣.par_mem y'⟩
    rw [𝓣.pt_par a6] at b1
    exact b1.trans ((congrArg (fun w : S.Src 0 => S.pt w) a5).trans (S.g_eq u).symm)
  have hzU : z ∈ (KSrc S.T.i.X S.𝒜 S.h).lvlSet ((O ∩ S.M.W) ∩ kquad S.T.i.X S.𝒜 S.h) 1 := by
    have a1 : (show S.Src 0 from S.Src.toBase 1 q.z) ∈ R.U := q.z_mem_baseRet (S.T.centrePt hy hys)
    have a2 : S.Src.toBase 1 z ∈ O ∩ kquad S.T.i.X S.𝒜 S.h := by
      have b1 : (show S.Src 0 from S.Src.toBase 1 q.z) ∈ O ∩ kquad S.T.i.X S.𝒜 S.h := (Set.ext_iff.1 eO _).1 a1
      rw [← hqz]; exact b1
    exact ⟨⟨a2.1, by rw [hz]; exact hzW⟩, a2.2⟩
  have key := scDeriv_eq_of_eqOn_relOpen (E := KSrc S.T.i.X S.𝒜 S.h) (F := S.T.i.X.Sp) hU (q.isSc1_transition (S.T.centrePt hy hys)) S.M.smooth_g.isSc1 hsub (fun u hu => hu.1.2) heq hzU
  refine Eq.trans ?_ (congrArg (fun L : S.Src 0 →L[ℝ] S.T.i.X.Sp 0 => L v) key)
  rw [← hqz]; rfl

/-- **The fibre coordinates in `𝓣`** are `A(F(p))` of the coordinates in the chart of `S`. -/
theorem full_transferK (hy : y ∈ S.T.V) (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) (hpy : (S.T.pt y).1 = S.pt p) (p₁ : ChartPoint a.S.A.B y) (k : ↥p₁.K) :
    (show ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 from (p₁.transferK (fullPt (hys := hys) 𝓣 hyV) k).1) = S.Fc.A (S.pt p) (show S.T.i.X.Fm 0 from (p₁.transferK (S.T.centrePt hy hys) k).1) := by
  let q := fullPt (hys := hys) 𝓣 hyV
  let p₂ := S.T.centrePt hy hys
  have h1 : ∀ w, a.S.A.P w = y → (q.c w).2 = S.Fc.A (S.pt p) (show S.T.i.X.Fm 0 from (p₂.c w).2) := fun w hw => by
    have hV : a.S.A.P w ∈ 𝓣.V := by rw [hw]; exact 𝓣.chart_source ▸ hyV
    exact (h6 w hV).trans (congrArg (fun z => S.Fc.A z (S.T.Φ w).down.1.2) ((congrArg (fun y => (S.T.pt y).1) hw).trans hpy))
  exact transferK_of_vec (X := a.S.A.X) p₁ q p₂ (fun ξ => S.Fc.A (S.pt p) (show S.T.i.X.Fm 0 from ξ)) h1 k

/-! ## 4. The orientation -/

variable (S₁) in
/-- The variables of the chart at `y`, read in `𝓣`. -/
def tanTo : S₁.Src 0 ≃L[ℝ] S.Src 0 :=
  S₁.M.tan.symm.trans (((S₁.T.centrePt S₁.T.mem hys).transferT (fullPt (hys := hys) 𝓣 hyV)).trans (fullT (fullPt (hys := hys) 𝓣 hyV) 𝓣.full_chart))

variable (S₁) in
/-- The fibre of the chart at `y`, read in `𝓣`. -/
def fibTo : ((mapBundle S₁.𝒜 S₁.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 :=
  S₁.M.fibre.symm.trans (((S₁.T.centrePt S₁.T.mem hys).transferK (fullPt (hys := hys) 𝓣 hyV)).trans (fullK (fullPt (hys := hys) 𝓣 hyV) 𝓣.full_chart))

theorem tanTo_tan (v : ↥(S₁.T.centrePt S₁.T.mem hys).T) : ((S₁.T.centrePt S₁.T.mem hys).transferT (fullPt (hys := hys) 𝓣 hyV) v).1 = tanTo S₁ 𝓣 hyV (S₁.M.tan v) :=
  congrArg (fun t => ((S₁.T.centrePt S₁.T.mem hys).transferT (fullPt (hys := hys) 𝓣 hyV) t).1) (S₁.M.tan.symm_apply_apply v).symm

theorem fibTo_fibre (k : ↥(S₁.T.centrePt S₁.T.mem hys).K) : ((S₁.T.centrePt S₁.T.mem hys).transferK (fullPt (hys := hys) 𝓣 hyV) k).1 = fibTo S₁ 𝓣 hyV (S₁.M.fibre k) :=
  congrArg (fun t => ((S₁.T.centrePt S₁.T.mem hys).transferK (fullPt (hys := hys) 𝓣 hyV) t).1) (S₁.M.fibre.symm_apply_apply k).symm

/-- **The change of the variables is the derivative of the transition.** -/
theorem dpt_tanTo (hy : y ∈ S.T.V) (h5 : ∀ u, (S.T.pt (𝓣.pt u)).1 = S.pt u.1) {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hpar : p = 𝓣.par y) (hzW : p ∈ S.M.W) (hu : IsUnitIso S S₁ hy Φ₀) (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀) (v : S₁.Src 0) :
    S.dpt z (tanTo S₁ 𝓣 hyV v) = dtrP S S₁ C (S₁.Dgc v) := by
  let p₁ := S₁.T.centrePt S₁.T.mem hys
  let q := fullPt (hys := hys) 𝓣 hyV
  have k1 := full_baseDeriv (hys := hys) 𝓣 hyV hy h5 (hz.trans hpar) (hpar ▸ hzW) (tanTo S₁ 𝓣 hyV v)
  have k2 : q.transferT (S.T.centrePt hy hys) (p₁.transferT q (S₁.M.tan.symm v)) = p₁.transferT (S.T.centrePt hy hys) (S₁.M.tan.symm v) := p₁.transferT_trans_apply q (S.T.centrePt hy hys) (S₁.M.tan.symm v)
  exact k1.symm.trans ((congrArg Subtype.val k2).trans (transferT_eq hu C (S₁.M.tan.symm v)))

/-- **The forms correspond under the change of the fibres.** -/
theorem formRel_fibTo (hy : y ∈ S.T.V) (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) (hpy : (S.T.pt y).1 = S.pt p) (hu : IsUnitIso S S₁ hy Φ₀) (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l)
    {Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΓ : IsFibrePt d Γ) (ζ : ((mapBundle S₁.𝒜 S₁.h).sp 2 le_rfl) 0) :
    FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0 ζ (Γ (fibTo S₁ 𝓣 hyV ζ)) := by
  let k := S₁.M.fibre.symm ζ
  have k0 : S₁.M.fibre k = ζ := S₁.M.fibre.apply_symm_apply ζ
  have k1 := formRel_unit d hΓ hu k
  have k2 : fibTo S₁ 𝓣 hyV ζ = S.Fc.A (S.pt p) (show S.T.i.X.Fm 0 from ((S₁.T.centrePt S₁.T.mem hys).transferK (S.T.centrePt hy hys) k).1) := full_transferK (hys := hys) 𝓣 hyV hy h6 hpy (S₁.T.centrePt S₁.T.mem hys) k
  have k3 := (congrArg (fun w => FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0 w (Γ (S.Fc.A (S.pt p) (show S.T.i.X.Fm 0 from ((S₁.T.centrePt S₁.T.mem hys).transferK (S.T.centrePt hy hys) k).1)))) k0).mp k1
  exact (congrArg (fun w => FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0 ζ (Γ w)) k2).mpr k3

/-- `exists_glue_pt` for a given isomorphism of the buildings over `y`. -/
theorem moves_pt (hy : y ∈ S.T.V) (h5 : ∀ u, (S.T.pt (𝓣.pt u)).1 = S.pt u.1) {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hpar : p = 𝓣.par y) (hzW : p ∈ S.M.W)
    (hs : SameAreas (S.T.i.X.𝓕.agrees_parO (S.pt p)) H S.T.i.X.B.u (S.T.i.X.glued (S.pt p) hp).data.u) (e : S₁.deco = ModelDeco.loc S.T S.T.mem S.deco hy)
    (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} (hΛ : IsDerPt d Λ) (hu : IsUnitIso S S₁ hy Φ₀) (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀)
    {N : S₁.Src 0 →L[ℝ] S₁.Src 0} (n1 : ∀ q, N (N q) = 0) (n2 : IsCompactOperator N) (n3 : ∀ q, IsVarOf S₁.D₀ (S₁.Dgc q) (S₁.var N q)) :
    Moves ((tanTo S₁ 𝓣 hyV).trans Λ) S₁.opOr (d.or S.nodup S.all) (FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0) := by
  have hr := (exists_shiftPt S.T.i.X.nodalPts_eq_empty Φ₀ S₁.top_eq).choose_spec
  have b := ends_unit hu e
  have c1 : S.l = S₁.l.map (ptPt S₁.𝒜 S₁.h d hr) := order_point d hr (S.order.trans (b.1.trans (congrArg (List.map _) S₁.order.symm)))
  have c2 := angle_point (𝒜 := S₁.𝒜) (h := S₁.h) d hr S₁.marked fun y hy => b.2 y ((mem_punct_iff_of_top S₁.top_eq).1 hy)
  have h1 : ∀ v, IsRelatedAlong S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h S₁.D₀ d.D₀ (le_refl 2) 0 S₁.T.i.X.B.special S₁.T.i.X.𝓕.domainVar d.𝒱 S₁.T.i.X.floorLev (S₁.var N v) (d.c.incl (((tanTo S₁ 𝓣 hyV).trans Λ) v : d.X₁)) 0 :=
    fun v => related_pt hz hzW d hΛ C (A := (tanTo S₁ 𝓣 hyV : S₁.Src 0 →L[ℝ] S.Src 0)) (dpt_tanTo 𝓣 hyV hy h5 hz hpar hzW hu C) n3 v
  have h2 := chartOr_point d hr S₁.c S₁.uses S₁.nodup S₁.all S.nodup S.all S₁.cut S₁.top_eq S.top_eq hs c1 c2 ((tanTo S₁ 𝓣 hyV).trans Λ) n1 n2 h1
  exact h2

/-- **The orientations of the operators at `y` and at the point `p`** correspond under the changes to `𝓣`, followed by `Λ_p` and `Γ_p`. -/
theorem exists_glue_pt (hy : y ∈ S.T.V) (h5 : ∀ u, (S.T.pt (𝓣.pt u)).1 = S.pt u.1)
    (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hpar : p = 𝓣.par y) (hzW : p ∈ S.M.W)
    (hs : SameAreas (S.T.i.X.𝓕.agrees_parO (S.pt p)) H S.T.i.X.B.u (S.T.i.X.glued (S.pt p) hp).data.u) (e : S₁.deco = ModelDeco.loc S.T S.T.mem S.deco hy)
    (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} {Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΛ : IsDerPt d Λ) (hΓ : IsFibrePt d Γ) :
    ∃ hN : Orientation.Near ((tanTo S₁ 𝓣 hyV).trans Λ) ((fibTo S₁ 𝓣 hyV).trans Γ) S₁.op d.op, glue hN S₁.opOr = d.or S.nodup S.all := by
  have hpy : (S.T.pt y).1 = S.pt p := by rw [hpar, ← h5 ⟨𝓣.par y, 𝓣.par_mem y⟩, 𝓣.pt_par (𝓣.chart_source ▸ hyV)]
  have h := exists_isUnitIso (S := S) (S₁ := S₁) (p := p) (hp := hp) hy hpy
  have hu := h.choose_spec
  have C := (Perturbation.Change.nonempty (X := S₁.T.i.X) (X' := S.T.i.X) hp h.choose).some
  have n := S₁.exists_isVarOf.choose_spec
  exact exists_glue_of_moves (moves_pt 𝓣 hyV hy h5 hz hpar hzW hs e d hΛ hu C n.choose n.choose_spec.1 n.choose_spec.2) fun ζ _ h1 => formRel_unique_point d h1 (formRel_fibTo 𝓣 hyV hy h6 hpy hu d hΓ ζ)

/-- **The orientation given by the choices at `y`, read in the chart `𝓣` near `x`.** `D` is an operator in the chart `𝓣` and `θ` an orientation of it, which the maps `Λ_p`, `Γ_p` carry to the orientation of the operator of the floor at the point `p` with the parameter of `y`. -/
theorem isReadBy_or (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hy : y ∈ S.T.V) (h5 : ∀ u, (S.T.pt (𝓣.pt u)).1 = S.pt u.1)
    (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hpar : p = 𝓣.par y) (hzW : p ∈ S.M.W)
    (hs : SameAreas (S.T.i.X.𝓕.agrees_parO (S.pt p)) H S.T.i.X.B.u (S.T.i.X.glued (S.pt p) hp).data.u) (e : S₁.deco = ModelDeco.loc S.T S.T.mem S.deco hy)
    (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} {Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΛ : IsDerPt d Λ) (hΓ : IsFibrePt d Γ)
    {D : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) (((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0)} (hn : Orientation.Near Λ Γ D d.op) {θ : Or D} (hθ : glue hn θ = d.or S.nodup S.all) :
    IsReadBy 𝓣.full_chart 𝓣.isChart_chart hF.2 hyV hys (S₁.or hd hF hsec) (M := D.1) θ := by
  obtain ⟨hN, hG⟩ := exists_glue_pt (S := S) (S₁ := S₁) 𝓣 hyV hy h5 h6 hz hpar hzW hs e d hΛ hΓ
  obtain ⟨h7, h8⟩ := exists_glue_of_glue hN hn (A₁ := tanTo S₁ 𝓣 hyV) (Γ₁ := fibTo S₁ 𝓣 hyV) (fun _ => rfl) (fun _ => rfl) (hG.trans hθ.symm)
  exact h8 ▸ S₁.M.isReadBy_toOrx (T := S₁.op) 𝓣.full_chart 𝓣.isChart_chart hF.2 hsec hyV hys (S₁.isCompactOperator_op hd hF) (A := tanTo S₁ 𝓣 hyV) (Γ := fibTo S₁ 𝓣 hyV) (tanTo_tan 𝓣 hyV) (fibTo_fibre 𝓣 hyV) h7 S₁.opOr

end CentreSetup

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["A_cen_pt", "isOpen_MW", "g_eq", "hasDerivAt_line", "isVar_of_isDerPt", "related_smooth_pt", "related_pt", "exists_isUnitIso", "transferT_eq", "formRel_unit", "ends_unit", "full_baseDeriv", "full_transferK", "tanTo_tan", "fibTo_fibre", "dpt_tanTo", "formRel_fibTo", "moves_pt", "exists_glue_pt", "isReadBy_or"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
