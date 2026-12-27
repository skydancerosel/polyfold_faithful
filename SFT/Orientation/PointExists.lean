import SFT.Orientation.PointTransfer
import SFT.Orientation.PointConst

/-!
# The derivative at the points near the centre of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4, §18.3 and §18.4.

`S` are the choices in a chart centred at a smooth object `x`, `y` is a smooth object near `x` with the parameter `p`, and `S₁` are choices in a chart centred at `y`. The choices at `y` are carried to the point `p` of the chart at `x`.

* `CentreSetup.exists_rel_iso`, `CentreSetup.isVar_rel_iso`: the isomorphism of the variables, which describes the derivative of the transition in all directions.
* `CentreSetup.isDerPt_of_isVar`: an isomorphism which gives the variables of the derivative of the parametrization is the derivative `Λ_p` of the values.
* `CentreSetup.isFibrePt_of_formRel`: the isomorphism of the forms.
* **`CentreSetup.exists_ptChoice`**: near the centre every smooth point has choices with isomorphisms `Λ_p` and `Γ_p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

section Point

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

/-! ## 1. The values of the forms, in the other direction -/

namespace ChartData

variable {X X' : ChartData δ} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)]
  {𝒜 : Ambient J (emC X.L)} {𝒜' : Ambient J (emC X'.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {ray' : X'.Srf.S → E2}
  {l' : List (endSystem δ X'.hB).Γ} (d : PtChoice hp' 𝒜' 𝔉 ray' l') {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}

/-- **The converse of `formRel_point`**: the form which corresponds to `A(p) k` has the values of the form of `k'` at `p₀'`. -/
theorem ev_of_formRel [CompactSpace Q] {C : SecCoord X 𝒜 h} (Fc : FibreChange C) (D : X.CRData) (D' : X'.CRData) (k : X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) (k' : X'.Fm.levelSub (D'.model.fib ⟨p₀', hp'⟩) 0)
    (hk : D'.fibreEquiv₀ ⟨p₀', hp'⟩ (m := 0) (Nat.zero_le 1) k' = Φ₀.act 0 (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k)) {ζ' : ((mapBundle 𝒜' d.h).sp 2 le_rfl) 0}
    (hr : FormRel 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h (le_refl 2) 0 (Fc.A X.center k.1) ζ') :
    ∀ y ∉ (endSystem δ X'.hB).pts, ∀ v : E2, (mapBundle 𝒜' d.h).ev le_rfl 0 y ζ' v = (((D'.fibreEquiv₀ ⟨p₀', hp'⟩ (m := 0) (Nat.zero_le 1) k').1 (ChartData.pr p₀' y) (MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) (X'.𝓕.agrees_parO p₀') y v)).1,
      tanMap E (emC X'.L) (uAt hp' y) ((D'.fibreEquiv₀ ⟨p₀', hp'⟩ (m := 0) (Nat.zero_le 1) k').1 (ChartData.pr p₀' y) (MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) (X'.𝓕.agrees_parO p₀') y v)).2) := by
  intro y' hy' v'
  obtain ⟨y, rfl⟩ : ∃ y, (isoPt X'.nodalPts_eq_empty Φ₀).φ y = y' := (isoPt X'.nodalPts_eq_empty Φ₀).φ.surjective y'
  obtain ⟨v, rfl⟩ : ∃ v, (isoPt X'.nodalPts_eq_empty Φ₀).D y v = v' := (LinearMap.injective_iff_surjective (f := ((isoPt X'.nodalPts_eq_empty Φ₀).D y : E2 →ₗ[ℝ] E2))).1 ((isoPt X'.nodalPts_eq_empty Φ₀).D_injective y) v'
  have hy : y ∉ (endSystem δ X.hB).pts := fun h3 => hy' (((compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀).pts y).1 h3)
  have hu : X.B.u y = uAt hp' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y) := u_isoPt' y hy
  have h1 := Building.Iso.act_apply_φ (d := δ) (m := 0) Φ₀ (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k) (ChartData.pr X.center y) (prD X.center y v)
  have h3 := value_centre Fc D k hy v
  let om : ℝ × E := (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k).1 (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y v)
  have h4 := tanG_apply' (e := isoPt X'.nodalPts_eq_empty Φ₀) (u' := uAt hp') 𝒜 𝒜' y om.1 om.2
  have h5 := h4.symm.trans (congrArg (fun q : Q => tanG (isoPt X'.nodalPts_eq_empty Φ₀) 𝒜 𝒜' (uAt hp') y (om.1, tanMap E (emC X.L) q om.2)) hu.symm)
  have h6 := h5.trans (congrArg (tanG (isoPt X'.nodalPts_eq_empty Φ₀) 𝒜 𝒜' (uAt hp') y) h3.symm)
  have h7 := (congrArg (fun w : ℝ × E => ((w.1, tanMap E (emC X'.L) (uAt hp' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y)) w.2) : ℝ × (Fin X'.N → ℝ))) h1).trans h6
  have h8 := (hr y hy v).trans h7.symm
  rw [hk, D_isoPt, D_toPt, pr_isoPt, toPt_apply]
  exact h8

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hys : y ∈ a.S.A.X.PObj.smoothSet}

namespace CentreSetup

variable {S : CentreSetup a 𝔉 bp hx} {S₁ : CentreSetup a 𝔉 bp hys} {hy : y ∈ S.T.V} {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O}
  {Φ₀ : Building.Iso (S₁.T.i.X.glued S₁.T.i.X.center S₁.T.i.X.center_mem) (S.T.i.X.glued (S.pt p) hp)}

/-! ## 2. The variables -/

private theorem hasDerivAt_snd_dir {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {f' : F × G} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => (f t).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivAt t h

/-- The map `A(p₀)` of the chart. -/
private theorem A_cen_pt (S : CentreSetup a 𝔉 bp hx) : S.M.A ((KSrc S.T.i.X S.𝒜 S.h).toBase 1 S.M.cen) = S.Fc.A S.T.i.X.center :=
  (congrFun S.M_A _).trans (congrArg S.Fc.A ((congrArg (fun p => S.C.fwd (inclK p)) S.M_cen).trans ((congrArg S.C.fwd (inclK_kcen S.C)).trans S.C.fwd_cen)))

/-- The variables along two continuous linear maps, from a dense set of directions. -/
theorem isVar_of_dense (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set F} (hs : Dense s) (A : F →L[ℝ] S.T.i.X.Sp 0) (B : F →L[ℝ] d.Dm) (h : ∀ q ∈ s, d.IsVar (A q) (d.c.incl (B q : d.X₁))) (q : F) : d.IsVar (A q) (d.c.incl (B q : d.X₁)) := by
  let W : F →L[ℝ] S.T.i.X.𝓕.DefPar × Dom ((S.T.i.X.ptEnds (S.pt p).2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 d.h) (le_refl 2) := d.c.incl ∘L (Submodule.subtypeL _) ∘L B
  let R : S.T.i.X.Sp 0 →L[ℝ] (ZSp δ S.T.i.X.hB S.T.i.X.N) 0 := (ContinuousLinearMap.snd ℝ (FloorNode S.T.i.X.B → ℂ) ((ZSp δ S.T.i.X.hB S.T.i.X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin S.T.i.X.B.top → ℝ) ((FloorNode S.T.i.X.B → ℂ) × (ZSp δ S.T.i.X.hB S.T.i.X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ S.T.i.X.𝓕.DefPar)
  have k1 : (fun q => (A q).2) = fun q => (W q).1 := Continuous.ext_on hs (continuous_snd.comp A.continuous) (continuous_fst.comp W.continuous) fun q hq => (h q hq).1
  refine ⟨congrFun k1 q, fun y hy => ?_⟩
  have k2 : (fun q => derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L (S.pt p).1.2.2 y (A q).1.2.2) = fun q => cvT S.T.i.X.N (fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) y (W q).2) :=
    Continuous.ext_on hs ((derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L (S.pt p).1.2.2 y).continuous.comp (R.continuous.comp A.continuous)) ((cvT S.T.i.X.N).continuous.comp ((fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) y).continuous.comp (continuous_snd.comp W.continuous))) fun q hq => (h q hq).2 y hy
  exact congrFun k2 q

/-- **An isomorphism which gives the variables of the derivative of the parametrization is `Λ_p`.** -/
theorem isDerPt_of_isVar {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hzW : p ∈ S.M.W) (hpS : p ∈ S.parSet) (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} (hΛ : ∀ q, d.IsVar (S.dpt z q) (d.c.incl (Λ q : d.X₁))) : IsDerPt d Λ := by
  intro q
  have hzW' : S.Src.toBase 1 z ∈ S.M.W := by rw [hz]; exact hzW
  have hd : Dense (range (S.Src.toBase 1)) := (S.Src.dense_smooth 0).mono fun q hq => by
    obtain ⟨q₁, h1⟩ := (S.Src.toScScale.mem_smooth_iff.1 hq) 1
    exact ⟨q₁, h1⟩
  have k1 : (fun q => (S.dpt z q).2) = fun q : S.Src 0 => q.2 := Continuous.ext_on hd (continuous_snd.comp (S.dpt z).continuous) continuous_snd fun q hq => by
    obtain ⟨q₁, rfl⟩ := hq
    have h1 : HasDerivAt (fun t : ℝ => (S.pt (S.Src.toBase 1 z + t • S.Src.toBase 1 q₁)).2) (S.dpt z (S.Src.toBase 1 q₁)).2 0 := hasDerivAt_snd_dir (S.hasDerivAt_line hzW' q₁)
    have h2 : HasDerivAt (fun t : ℝ => (S.Src.toBase 1 z).2 + t • (S.Src.toBase 1 q₁).2) (S.Src.toBase 1 q₁).2 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (S.Src.toBase 1 q₁).2).const_add (S.Src.toBase 1 z).2
    exact h1.unique h2
  refine ⟨(hΛ q).1.symm.trans (congrFun k1 q), fun y hy => ?_⟩
  have hy' : y ∉ S.T.i.X.B.punct := fun h1 => hy ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h1))
  let φ : S.Src 0 → ℝ × RN S.T.i.X.N := fun p' => mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.pt p').1.2.2 y
  have hφ : HasFDerivAt φ (fderiv ℝ φ p) p := (S.differentiableAt_value hpS hy').hasFDerivAt
  let R : S.T.i.X.Sp 0 →L[ℝ] (ZSp δ S.T.i.X.hB S.T.i.X.N) 0 := (ContinuousLinearMap.snd ℝ (FloorNode S.T.i.X.B → ℂ) ((ZSp δ S.T.i.X.hB S.T.i.X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin S.T.i.X.B.top → ℝ) ((FloorNode S.T.i.X.B → ℂ) × (ZSp δ S.T.i.X.hB S.T.i.X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ S.T.i.X.𝓕.DefPar)
  have k2 : (fun q => derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L (S.pt p).1.2.2 y (S.dpt z q).1.2.2) = fun q => fderiv ℝ φ p q :=
    Continuous.ext_on hd ((derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L (S.pt p).1.2.2 y).continuous.comp (R.continuous.comp (S.dpt z).continuous)) (fderiv ℝ φ p).continuous fun q hq => by
      obtain ⟨q₁, rfl⟩ := hq
      have h1 := Perturbation.Change.hasDerivAt_uOf_pt (p := fun t : ℝ => S.pt (S.Src.toBase 1 z + t • S.Src.toBase 1 q₁)) (p₀ := S.pt p) (by simp only [zero_smul, add_zero]; rw [hz]) (S.hasDerivAt_line hzW' q₁) hy'
      have h2 : HasDerivAt (fun t : ℝ => S.Src.toBase 1 z + t • S.Src.toBase 1 q₁) (S.Src.toBase 1 q₁) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (S.Src.toBase 1 q₁)).const_add (S.Src.toBase 1 z)
      have h3 := hφ.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [zero_smul, add_zero, hz])
      exact h1.unique h3
  exact ⟨hφ, (congrFun k2 q).symm.trans ((hΛ q).2 y hy)⟩

/-- A curve in the chart centred at `y` in a smooth direction `q`, and the derivative of its image in the chart centred at `x`. -/
theorem exists_curve_pt (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀) {q : S₁.Src 0} (hq : q ∈ S₁.Src.smooth) : ∃ (γ : ℝ → S₁.T.i.X.Sp 1) (γ' : S₁.T.i.X.Sp 1), S₁.T.i.X.Sp.toBase 1 (γ 0) = S₁.T.i.X.center ∧ HasDerivAt γ γ' 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), S₁.T.i.X.Sp.toBase 1 (γ t) ∈ S₁.T.i.X.O) ∧ HasDerivAt (fun t => C.f (S₁.T.i.X.Sp.toBase 1 (γ t))) (dtrP S S₁ C (S₁.Dgc q)) 0 ∧ S₁.T.i.X.Sp.toBase 1 γ' = S₁.Dgc q := by
  have hsm : S₁.Src.toBase 1 S₁.M.cen ∈ S₁.Src.smooth := by rw [S₁.M_cen]; exact kcen_mem_smooth
  obtain ⟨γ, γ', g1, g2, g3, g4⟩ := exists_curve (F := S₁.T.i.X.Sp) S₁.isOpen_MW S₁.M.smooth_g S₁.M.cen_mem hsm hq
  have h0 : S₁.T.i.X.Sp.toBase 1 (γ 0) = S₁.T.i.X.center := g2.trans (S₁.M.g_cen.trans S₁.centred)
  have hz : γ 0 = S₁.zc := S₁.T.i.X.Sp.toBase_injective 1 (h0.trans S₁.toBase_zc.symm)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), S₁.T.i.X.Sp.toBase 1 (γ t) ∈ S₁.T.i.X.O := g1.mono fun t ht => by rw [ht.2]; exact (S₁.T.mem_chart_O.1 (S₁.M.maps_g ht.1)).choose
  have hO : C.O ∩ {p : S₁.T.i.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} = C.O := inter_eq_left.2 fun p _ m => isEmptyElim m
  have hzO : S₁.T.i.X.Sp.toBase 1 S₁.zc ∈ C.O := by rw [S₁.toBase_zc]; exact C.tr.mem
  refine ⟨γ, γ', h0, g3, hm, ?_, g4⟩
  have k1 := (C.tr.smooth.isSc1.isSc1With_scDeriv.hasFDerivWithinAt S₁.zc (by rw [ScBanach.mem_lvlSet, hO]; exact hzO)).hasFDerivAt (by
    change S₁.T.i.X.Sp.toBase 1 ⁻¹' _ ∈ _
    rw [hO]
    exact (C.tr.isOpen.preimage (S₁.T.i.X.Sp.toBase 1).continuous).mem_nhds hzO)
  have k2 := k1.comp_hasDerivAt_of_eq (0 : ℝ) g3 hz.symm
  exact (congrArg (fun z => HasDerivAt (fun t => C.f (S₁.T.i.X.Sp.toBase 1 (γ t))) (dtrP S S₁ C z) 0) g4).mp k2

/-- The variables of the derivative of the transition in a smooth direction. -/
theorem isVar_smooth_pt (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀) {q : S₁.Src 0} (hq : q ∈ S₁.Src.smooth) {w₁ : DomX S₁.T.i.X S₁.𝒜 S₁.h} (h1 : IsVarOf S₁.D₀ (S₁.Dgc q) w₁) (v : d.Dm)
    (hv : IsRelatedAlong S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h S₁.D₀ d.D₀ (le_refl 2) 0 S₁.T.i.X.B.special S₁.T.i.X.𝓕.domainVar d.𝒱 S₁.T.i.X.floorLev w₁ (d.c.incl (v : d.X₁)) 0) : d.IsVar (dtrP S S₁ C (S₁.Dgc q)) (d.c.incl (v : d.X₁)) := by
  have h := exists_curve_pt (S := S) (S₁ := S₁) (p := p) (hp := hp) (Φ₀ := Φ₀) C hq
  have h' := h.choose_spec
  have g := h'.choose_spec
  have h1' : IsVarOf S₁.D₀ (S₁.T.i.X.Sp.toBase 1 h'.choose) w₁ := by rw [g.2.2.2.2]; exact h1
  exact isVar_of_related d C S₁.top_eq S.top_eq S₁.T.i.D.toFormData g.1 g.2.1 g.2.2.1 g.2.2.2.1 h1' hv (d.c.e_incl (v : d.X₁)) v.2

/-- **The isomorphism of the variables**, from the chart centred at `y` to the point `p` of the chart centred at `x`. It is related to the variables at `y`, and it carries the orientation at `y` to the orientation at `p`. -/
theorem exists_rel_iso (hs : SameAreas (S.T.i.X.𝓕.agrees_parO (S.pt p)) H S.T.i.X.B.u (S.T.i.X.glued (S.pt p) hp).data.u) (e : S₁.deco = ModelDeco.loc S.T S.T.mem S.deco hy)
    (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (hu : IsUnitIso S S₁ hy Φ₀) {N : S₁.Src 0 →L[ℝ] S₁.Src 0} (n1 : ∀ q, N (N q) = 0) (n2 : IsCompactOperator N) :
    ∃ R : S₁.Src 0 ≃L[ℝ] d.Dm, (∀ q, IsRelatedAlong S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h S₁.D₀ d.D₀ (le_refl 2) 0 S₁.T.i.X.B.special S₁.T.i.X.𝓕.domainVar d.𝒱 S₁.T.i.X.floorLev (S₁.var N q) (d.c.incl (R q : d.X₁)) 0) ∧
      Moves R S₁.opOr (d.or S.nodup S.all) (FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0) := by
  have hr := (exists_shiftPt S.T.i.X.nodalPts_eq_empty Φ₀ S₁.top_eq).choose_spec
  have b := ends_unit hu e
  have c1 : S.l = S₁.l.map (ptPt S₁.𝒜 S₁.h d hr) := order_point d hr (S.order.trans (b.1.trans (congrArg (List.map _) S₁.order.symm)))
  have c2 := angle_point (𝒜 := S₁.𝒜) (h := S₁.h) d hr S₁.marked fun y hy => b.2 y ((mem_punct_iff_of_top S₁.top_eq).1 hy)
  have hE := exists_iso_point d hr S₁.c (𝒪 := S₁.𝒪) S₁.nodup S₁.all S.nodup S.all S₁.top_eq S.top_eq hs c1
  have hM := hE.choose_spec
  let R : S₁.Src 0 ≃L[ℝ] d.Dm := ((unip N n1).trans (floorIso S₁.c S₁.cut)).trans hE.choose
  have h1 : ∀ q, IsRelatedAlong S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h S₁.D₀ d.D₀ (le_refl 2) 0 S₁.T.i.X.B.special S₁.T.i.X.𝓕.domainVar d.𝒱 S₁.T.i.X.floorLev (S₁.var N q) (d.c.incl (R q : d.X₁)) 0 := fun q =>
    related_congr S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h S₁.D₀ d.D₀ (le_refl 2) 0 S₁.T.i.X.𝓕.domainVar d.𝒱 (hM (floorIso S₁.c S₁.cut (unip N n1 q))) (incl_split S₁.c S₁.𝒪.hasOrbitEnds S₁.cut (unip N n1 q)).symm (d.incl_split (R q)).symm
  have h2 := chartOr_point d hr S₁.c S₁.uses S₁.nodup S₁.all S.nodup S.all S₁.cut S₁.top_eq S.top_eq hs c1 c2 R n1 n2 h1
  exact ⟨R, h1, h2⟩

/-- **The isomorphism of the variables describes the derivative of the transition** in all directions. -/
theorem isVar_rel_iso (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (C : Perturbation.Change S₁.T.i.X S.T.i.X hp Φ₀) {N : S₁.Src 0 →L[ℝ] S₁.Src 0} (n3 : ∀ q, IsVarOf S₁.D₀ (S₁.Dgc q) (S₁.var N q)) (R : S₁.Src 0 ≃L[ℝ] d.Dm)
    (h1 : ∀ q, IsRelatedAlong S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h S₁.D₀ d.D₀ (le_refl 2) 0 S₁.T.i.X.B.special S₁.T.i.X.𝓕.domainVar d.𝒱 S₁.T.i.X.floorLev (S₁.var N q) (d.c.incl (R q : d.X₁)) 0) (q : S₁.Src 0) :
    d.IsVar (dtrP S S₁ C (S₁.Dgc q)) (d.c.incl (R q : d.X₁)) := by
  have h2 : ∀ q ∈ S₁.Src.smooth, d.IsVar (((dtrP S S₁ C) ∘L S₁.Dgc) q) (d.c.incl ((R : S₁.Src 0 →L[ℝ] d.Dm) q : d.X₁)) := fun q hq => isVar_smooth_pt d C hq (n3 q) (R q) (h1 q)
  exact isVar_of_dense d (S₁.Src.dense_smooth 0) ((dtrP S S₁ C) ∘L S₁.Dgc) (R : S₁.Src 0 →L[ℝ] d.Dm) h2 q

/-! ## 3. The forms -/

/-- The elements of the fibre of the model over `y` are in the fibre `K` of the chart point. -/
theorem mem_K_of_mem_fib (hy : y ∈ S.T.V) {ξ : S.T.i.X.Fm 0} (h : ξ ∈ S.T.i.D.model.fib (S.T.ψ y).down) : (show (S.T.centrePt hy hys).c.F 0 from ξ) ∈ (S.T.centrePt hy hys).K := by
  refine ⟨ξ, ?_⟩
  have h1 := (RetractBundle.mem_fib _).1 h
  have hz : (S.T.centrePt hy hys).c.φ.model.E.toBase 1 (S.T.centrePt hy hys).z = (S.T.pt y).1 := (S.T.centrePt hy hys).toBase_z
  have h3 : ∀ {z z' : S.T.i.X.Sp 0} {ξ : S.T.i.X.Fm 0}, z = z' → (S.T.i.D.model.R (z', ξ)).2 = ξ → (S.T.i.D.model.R (z, ξ)).2 = ξ := by rintro _ _ _ rfl h; exact h
  exact h3 hz h1

variable (𝓣 : TrivIso a.S.A.B (KSrc S.T.i.X S.𝒜 S.h) ((mapBundle S.𝒜 S.h).sp 2 le_rfl) (kquad S.T.i.X S.𝒜 S.h)) (hyV : y ∈ 𝓣.chart.φ.source)

/-- Every element of the fibre of the model over `p` comes from the fibre of the chart centred at `y`, and the forms correspond under the identity of `y`. -/
theorem exists_fibre_pt (hpy : (S.T.pt y).1 = S.pt p) (h : IsUnitIso S S₁ hy Φ₀) (k' : S.T.i.X.Fm.levelSub (S.T.i.D.model.fib ⟨S.pt p, hp⟩) 0) :
    ∃ k : ↥(S₁.T.centrePt S₁.T.mem hys).K, (show S.T.i.X.Fm 0 from ((S₁.T.centrePt S₁.T.mem hys).transferK (S.T.centrePt hy hys) k).1) = k'.1 ∧
      ∃ n1 : (show S₁.T.i.X.Fm 0 from k.1) ∈ S₁.T.i.X.Fm.levelSub (S₁.T.i.D.model.fib ⟨S₁.T.i.X.center, S₁.T.i.X.center_mem⟩) 0,
        S.T.i.D.fibreEquiv₀ ⟨S.pt p, hp⟩ (m := 0) (Nat.zero_le 1) k' = Φ₀.act 0 (S₁.T.i.D.fibreEquiv₀ ⟨S₁.T.i.X.center, S₁.T.i.X.center_mem⟩ (m := 0) (Nat.zero_le 1) ⟨k.1, n1⟩) := by
  let p₁ := S₁.T.centrePt S₁.T.mem hys
  let p₂ := S.T.centrePt hy hys
  have e0 : (S.T.ψ y).down = ⟨S.pt p, hp⟩ := Subtype.ext hpy
  have m0 : (k'.1 : S.T.i.X.Fm 0) ∈ S.T.i.D.model.fib (S.T.ψ y).down := by rw [e0]; exact k'.2
  let k₂ : ↥p₂.K := ⟨k'.1, mem_K_of_mem_fib hy m0⟩
  let k : ↥p₁.K := (p₁.transferK p₂).symm k₂
  have hk : p₁.transferK p₂ k = k₂ := (p₁.transferK p₂).apply_symm_apply k₂
  have m1 : (show S₁.T.i.X.Fm 0 from k.1) ∈ S₁.T.i.X.Fm.levelSub (S₁.T.i.D.model.fib (S₁.T.ψ y).down) 0 := S₁.T.mem_fib_pt S₁.T.mem hys k
  have m2 : (k'.1 : S.T.i.X.Fm 0) ∈ S.T.i.X.Fm.levelSub (S.T.i.D.model.fib (S.T.ψ y).down) 0 := m0
  have e2 : ((crossK a.S.A.E (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hys hys p₁ p₂ k).1 : p₂.c.F 0) = k'.1 := (crossK_unit a.S.A.E (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hys p₁ p₂ k).trans (congrArg Subtype.val hk)
  have h1 := ChartTriv.crossK_eq_morIso' (T := S₁.T) (T' := S.T) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hy hys hys k (show S₁.T.i.X.Fm 0 from k.1) m1 rfl k'.1 m2 e2
  have h0 : transOf S₁.T.i.full S.T.i.full (S₁.T.ψ y) (S.T.ψ y) (ChartTriv.morIso (T := S₁.T) (T' := S.T) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) S₁.T.mem hy) = transOf S₁.T.i.full S.T.i.full ⟨⟨S₁.T.i.X.center, S₁.T.i.X.center_mem⟩⟩ ⟨⟨S.pt p, hp⟩⟩ Φ₀ := h
  have h2 := act_point (hX := S₁.T.i.full) (hX' := S.T.i.full) (p := S₁.T.ψ y) (p' := S.T.ψ y) (p₀' := S.pt p) (hp' := hp) (Φ₀ := Φ₀) S₁.T.i.D S.T.i.D h0 (ξ := (show S₁.T.i.X.Fm 0 from k.1)) m1 (ξ' := k'.1) m2 h1
  exact ⟨k, congrArg Subtype.val hk, h2.choose, h2.choose_spec.choose_spec⟩

/-- The form `A(p) k'` in the chart `𝓣` corresponds to the form of `k` at `y`. -/
theorem fibTo_symm_eq (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) (hy : y ∈ S.T.V) (hpy : (S.T.pt y).1 = S.pt p) (k : ↥(S₁.T.centrePt S₁.T.mem hys).K) {ξ' : S.T.i.X.Fm 0}
    (hk : (show S.T.i.X.Fm 0 from ((S₁.T.centrePt S₁.T.mem hys).transferK (S.T.centrePt hy hys) k).1) = ξ') : (fibTo S₁ 𝓣 hyV).symm (S.Fc.A (S.pt p) ξ') = S₁.Fc.A S₁.T.i.X.center (show S₁.T.i.X.Fm 0 from k.1) := by
  have e3 : S₁.M.fibre k = S₁.Fc.A S₁.T.i.X.center (show S₁.T.i.X.Fm 0 from k.1) := (S₁.M.fibre_apply k).trans (DFunLike.congr_fun (A_cen_pt S₁) _)
  have k2 : fibTo S₁ 𝓣 hyV (S₁.M.fibre k) = S.Fc.A (S.pt p) ξ' :=
    (fibTo_fibre 𝓣 hyV k).symm.trans ((full_transferK (hys := hys) 𝓣 hyV hy h6 hpy (S₁.T.centrePt S₁.T.mem hys) k).trans (congrArg (S.Fc.A (S.pt p)) hk))
  exact ((fibTo S₁ 𝓣 hyV).symm_apply_eq.2 k2.symm).trans e3

/-- **The isomorphism of the forms**: the fibre coordinates in `𝓣`, followed by an isomorphism which relates the forms at `y` to the forms at `p`. -/
theorem isFibrePt_of_formRel (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) (hpy : (S.T.pt y).1 = S.pt p) (h : IsUnitIso S S₁ hy Φ₀) (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l)
    {T : ((mapBundle S₁.𝒜 S₁.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hT : ∀ ζ, FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0 ζ (T ζ)) :
    IsFibrePt d ((fibTo S₁ 𝓣 hyV).symm.trans T) := by
  intro k'
  have hE := exists_fibre_pt hpy h k'
  have hE' := hE.choose_spec
  have k3 : ((fibTo S₁ 𝓣 hyV).symm.trans T) (S.Fc.A (S.pt p) k'.1) = T (S₁.Fc.A S₁.T.i.X.center (show S₁.T.i.X.Fm 0 from hE.choose.1)) := congrArg T (fibTo_symm_eq 𝓣 hyV h6 hy hpy hE.choose hE'.1)
  have k4 := (congrArg (fun w => FormRel S₁.𝒜 S.𝒜 (isoPt S.T.i.X.nodalPts_eq_empty Φ₀) S₁.h d.h (le_refl 2) 0 (S₁.Fc.A S₁.T.i.X.center (show S₁.T.i.X.Fm 0 from hE.choose.1)) w) k3).mpr (hT _)
  exact ev_of_formRel d S₁.Fc S₁.T.i.D S.T.i.D ⟨hE.choose.1, hE'.2.choose⟩ k' hE'.2.choose_spec k4

/-! ## 4. The choices at the smooth points near the centre -/

include hyV in
/-- **The choices at the point `p`**, from the choices at a smooth object `y` with the parameter `p`. -/
theorem exists_ptChoice_of_setup (S₁ : CentreSetup a 𝔉 bp hys) (hy : y ∈ S.T.V) (h5 : ∀ u, (S.T.pt (𝓣.pt u)).1 = S.pt u.1)
    (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hpar : p = 𝓣.par y) (hzW : p ∈ S.M.W) (hpS : p ∈ S.parSet)
    (hs : SameAreas (S.T.i.X.𝓕.agrees_parO (S.pt p)) H S.T.i.X.B.u (S.T.i.X.glued (S.pt p) hp).data.u) (e : S₁.deco = ModelDeco.loc S.T S.T.mem S.deco hy)
    (ht : PointCon.IsTransversal (W := S.T.i.X.ptEnds (S.pt p).2) (𝓁 := S.T.i.X.floorLevAt (S.pt p).2) (emC S.T.i.X.L) (aAt hp) (uAt hp) (pointConAt hp S.𝒜)) :
    ∃ (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsDerPt d Λ ∧ IsFibrePt d Γ := by
  have hpy : (S.T.pt y).1 = S.pt p := by rw [hpar, ← h5 ⟨𝓣.par y, 𝓣.par_mem y⟩, 𝓣.pt_par (𝓣.chart_source ▸ hyV)]
  have hU := exists_isUnitIso (S := S) (S₁ := S₁) (p := p) (hp := hp) hy hpy
  have hu := hU.choose_spec
  have C := (Perturbation.Change.nonempty (X := S₁.T.i.X) (X' := S.T.i.X) hp hU.choose).some
  have hN := S₁.exists_isVarOf
  have n := hN.choose_spec
  have b := ends_unit hu e
  have hd : Nonempty (PtChoice hp S.𝒜 𝔉 S.d.ray S.l) := nonempty_ptChoice hU.choose S₁.h S₁.top_eq S₁.uses S₁.marked (fun y hy => b.2 y ((mem_punct_iff_of_top S₁.top_eq).1 hy)) S₁.T.i.X.nodalPts_eq_empty ht
  have hR := exists_rel_iso hs e hd.some hu n.1 n.2.1
  have r := hR.choose_spec
  have hT := r.2
  have r1 := isVar_rel_iso hd.some C n.2.2 hR.choose r.1
  refine ⟨hd.some, (tanTo S₁ 𝓣 hyV).symm.trans hR.choose, (fibTo S₁ 𝓣 hyV).symm.trans hT.choose, isDerPt_of_isVar hz hzW hpS hd.some fun q => ?_, isFibrePt_of_formRel 𝓣 hyV h6 hpy hu hd.some hT.choose_spec.2.1⟩
  have h1 := r1 ((tanTo S₁ 𝓣 hyV).symm q)
  have h2 : S.dpt z q = dtrP S S₁ C (S₁.Dgc ((tanTo S₁ 𝓣 hyV).symm q)) :=
    (congrArg (S.dpt z) ((tanTo S₁ 𝓣 hyV).apply_symm_apply q)).symm.trans (dpt_tanTo 𝓣 hyV hy h5 hz hpar hzW hu C ((tanTo S₁ 𝓣 hyV).symm q))
  exact (congrArg (fun v => hd.some.IsVar v (hd.some.c.incl (hR.choose ((tanTo S₁ 𝓣 hyV).symm q) : hd.some.X₁))) h2).mpr h1

/-- **The choices at a smooth point of the chart `𝓣`**, with the constants and the slopes at the punctures. -/
theorem exists_ptChoice_at (h3 : 𝓣.V ⊆ S.T.V) (h5 : ∀ u, (S.T.pt (𝓣.pt u)).1 = S.pt u.1) (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hpW : p ∈ 𝓣.W) (hps : p ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) (hzW : p ∈ S.M.W) (hpS : p ∈ S.parSet)
    (hs : SameAreas (S.T.i.X.𝓕.agrees_parO (S.pt p)) H S.T.i.X.B.u (S.T.i.X.glued (S.pt p) hp).data.u)
    (ht : PointCon.IsTransversal (W := S.T.i.X.ptEnds (S.pt p).2) (𝓁 := S.T.i.X.floorLevAt (S.pt p).2) (emC S.T.i.X.L) (aAt hp) (uAt hp) (pointConAt hp S.𝒜)) :
    ∃ (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsDerPt d Λ ∧ IsFibrePt d Γ ∧
      (∀ q, (d.c.incl (Λ q : d.X₁)).2.1 = S.T.i.X.constEquiv (SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 q.1.2.2))) ∧ ∀ x, (d.D₀ x).A = (S.D₀ x).A := by
  let u : 𝓣.W := ⟨p, hpW⟩
  have hy : 𝓣.pt u ∈ S.T.V := h3 (𝓣.pt_mem u)
  have hys : 𝓣.pt u ∈ a.S.A.X.PObj.smoothSet := 𝓣.pt_mem_smoothSet u hps
  have h := exists_setup_area hys hn hb (S.mem_floorSet hy) (ModelDeco.loc S.T S.T.mem S.deco hy)
  have hE := exists_ptChoice_of_setup 𝓣 (𝓣.chart_source ▸ 𝓣.pt_mem u) h.choose hy h5 h6 hz (𝓣.par_pt u).symm hzW hpS hs h.choose_spec.1 ht
  have k := hE.choose_spec.choose_spec.choose_spec
  exact ⟨hE.choose, hE.choose_spec.choose, hE.choose_spec.choose_spec.choose, k.1, k.2, S.const_of_isDerPt hz hzW hE.choose k.1, hE.choose.slope_eq S.D₀⟩

variable (S)

/-- **Near the centre every smooth point has choices with isomorphisms `Λ_p` and `Γ_p`.** `Λ_p` keeps the constants at the punctures, and the slopes at the punctures are those of the centre. -/
theorem exists_ptChoice (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hA : S.T.i.X.AreaNear) :
    ∃ W₀ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0), IsOpen W₀ ∧ kcen S.T.i.X S.𝒜 S.h ∈ W₀ ∧ ∃ hO : ∀ p ∈ W₀, S.pt p ∈ S.T.i.X.O,
      ∀ z : S.SmPts W₀, ∃ (d : PtChoice (hO _ z.2.1) S.𝒜 𝔉 S.d.ray S.l) (Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm) (Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0), IsDerPt d Λ ∧ IsFibrePt d Γ ∧
        (∀ q, (d.c.incl (Λ q : d.X₁)).2.1 = S.T.i.X.constEquiv (SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 q.1.2.2))) ∧ ∀ x, (d.D₀ x).A = (S.D₀ x).A := by
  have h := S.T.exists_fullChart S.T.mem S.centred S.C S.Fc S.filled S.level S.top_eq hd hF.2.isScSmooth
  have s := h.choose_spec.1
  have o := h.choose_spec.2.choose_spec
  have v := (S.exists_isOpen_area hA).choose_spec
  have t := (_root_.eventually_nhds_iff.1 S.eventually_transversal).choose_spec
  exact ⟨(h.choose_spec.2.choose ∩ (S.exists_isOpen_area hA).choose) ∩ (S.parSet ∩ (_root_.eventually_nhds_iff.1 S.eventually_transversal).choose), (o.1.inter v.1).inter (S.isOpen_parSet.inter t.2.1), ⟨⟨o.2.1, v.2.1⟩, S.kcen_mem_parSet, t.2.2⟩,
    fun p hp => (t.1 p hp.2.2).choose, fun z => exists_ptChoice_at h.choose s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 hn hb rfl (o.2.2.1 z.2.1.1.1) z.2.2 (v.2.2.1 z.2.1.1.2) z.2.1.2.1 (v.2.2.2 _ z.2.1.1.2 _) (t.1 _ z.2.1.2.2).choose_spec⟩

end CentreSetup

end Point

end SFT
