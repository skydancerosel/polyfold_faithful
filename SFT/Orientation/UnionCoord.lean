import SFT.Invariance.UnionSetup
import SFT.Orientation.FloorCoordGerm
import SFT.Orientation.FloorCoordUniqueT

/-!
# The variations of a building and of its parts, read in the variables of the floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3.

Let `F` be a system of compatible charts at a building with one floor and at parts of it, which can overlap (`UnionSetup`), and `𝔤` the germ of the variations.

* **`PreChart.Part.exists_dvarb`**: the derivative of the restriction of the variations to one part. The building can have nodes, the part has none.
* `UnionSetup.dg_eq`, `UnionSetup.dgb_eq`: `Dg(0)w` and `Dg_k(0)w`, read in the charts of `F`.
* `UnionSetup.IsRestrVar`: the variables `w'` over the part are the restriction of the variables `w₁`: the variations of the domain are equal, and the values differ by one constant in the direction `∂_a`.
* **`UnionSetup.isRestrVar_of_isVarOf`**: this holds for the variables of `Dg_k(0)w` and `Dg(0)w`, if there are no nodes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)
open SFT.Perturbation (uOf)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. One part -/

/-- A shift in the direction `∂_a`, read in the coordinates `cvT`. -/
theorem eq_add_of_cvT {N : ℕ} {A A' : ℝ × (Fin N → ℝ)} {D D' : ℝ × RN N} {c : ℝ} (e1 : D = cvT N A) (e2 : D' = cvT N A') (h : D' = D + (c, 0)) : A' = A + (c, 0) := by
  have e3 : cvT N (c, 0) = (c, 0) := Prod.ext rfl (map_zero (crdN N).symm)
  exact (cvT N).injective (by rw [map_add, e3, ← e1, ← e2, h])

namespace PreChart.Part

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)
  [IsEmpty (FloorNode C)]

/-- **The map of the part of a variation** is the restriction of the map of the variation, up to a shift. -/
theorem exists_uOf_varb {u : (D.chart S).Var 0} (hu : u ∈ (D.chart S).varDom) (hu' : u ∈ 𝔮.varbDom S S') : ∃ c : ℝ, ∀ y ∉ C.punct, uOf (X := 𝔮.D'.chart S') (𝔮.varb S S' u) y = uOf (X := D.chart S) ((D.chart S).var u) (e y) + (c, 0) :=
  ⟨_, fun _ hy => (𝔮.uOf_retr_res S S' ((D.chart S).var_mem hu) ((D.chart S).var_r u) hu'.2 hy).trans (Prod.ext rfl (add_zero _).symm)⟩

/-- **The derivative of the restriction of the variations to a part**: `(Dg' w)~ (y) = (Dg w)~ (e y) + (c, 0)` with one number `c` for all points `y`, and the variation of the domain is the restriction `λ` of the one of `Dg w`. -/
theorem exists_dvarb {U : Set ((D.chart S).Var 0)} (hUo : IsOpen U) (h0 : (0 : (D.chart S).Var 0) ∈ U) (hU : U ⊆ (D.chart S).varDom) (hU' : U ⊆ 𝔮.varbDom S S') (hg : IsScSmooth (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var)
    (hg' : IsScSmooth (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S')) (w : (D.chart S).Var 0) :
    (∃ c : ℝ, ∀ y ∉ C.punct, derMap (𝔮.D'.chart S').𝓕.𝔅 (𝔮.D'.chart S').L (𝔮.D'.chart S').v₀ y (scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0 w).1.2.2 = derMap (D.chart S).𝓕.𝔅 (D.chart S).L (D.chart S).v₀ (e y) (scDeriv (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var 0 w).1.2.2 + (c, 0)) ∧
      (scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0 w).2 = 𝔮.lam (scDeriv (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var 0 w).2 := by
  let A : (D.chart S).Var 0 →L[ℝ] (D.chart S).Sp 0 := scDeriv (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var 0
  let Ab : (D.chart S).Var 0 →L[ℝ] (𝔮.D'.chart S').Sp 0 := scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0
  let p : (NodedSurface.sigma Y').S → (D.chart S).Var 0 → ℝ × RN N := fun y w => FaceSetup.velM (𝔮.D'.chart S') y (Ab w)
  let q : (NodedSurface.sigma Y').S → (D.chart S).Var 0 → ℝ × RN N := fun y w => FaceSetup.velM (D.chart S) (e y) (A w)
  have hp : ∀ y, Continuous (p y) := fun y => (FaceSetup.velM (𝔮.D'.chart S') y).continuous.comp Ab.continuous
  have hq : ∀ y, Continuous (q y) := fun y => (FaceSetup.velM (D.chart S) (e y)).continuous.comp A.continuous
  have hds : Dense ((D.chart S).Var.smooth : Set ((D.chart S).Var 0)) := (D.chart S).Var.dense_smooth 0
  -- the directions of level `∞`
  have hl : ∀ w ∈ (D.chart S).Var.smooth, HasDerivAt (fun t : ℝ => (D.chart S).var (t • w)) (A w) 0 := fun w hw => hasDerivAt_sc_line hUo h0 hg hw
  have hlb : ∀ w ∈ (D.chart S).Var.smooth, HasDerivAt (fun t : ℝ => 𝔮.varb S S' (t • w)) (Ab w) 0 := fun w hw => hasDerivAt_sc_line hUo h0 hg' hw
  have hUt : ∀ w : (D.chart S).Var 0, ∀ᶠ t in 𝓝 (0 : ℝ), t • w ∈ U := fun w => by
    have h1 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
      simpa using h2.tendsto 0
    exact h1.eventually (hUo.mem_nhds h0)
  have hb0 : 𝔮.varb S S' 0 = (𝔮.D'.chart S').center := 𝔮.varb_zero S S'
  -- the difference of the maps along a line
  let gB : (D.chart S).Var 0 → (NodedSurface.sigma Y').S → ℝ → ℝ × RN N := fun w y t => uOf (X := 𝔮.D'.chart S') (𝔮.varb S S' (t • w)) y
  let gX : (D.chart S).Var 0 → (NodedSurface.sigma Y').S → ℝ → ℝ × RN N := fun w y t => uOf (X := D.chart S) ((D.chart S).var (t • w)) (e y)
  let g : (D.chart S).Var 0 → (NodedSurface.sigma Y').S → ℝ → ℝ × RN N := fun w y t => gB w y t - gX w y t
  have hgd : ∀ w ∈ (D.chart S).Var.smooth, ∀ y ∉ C.punct, HasDerivAt (g w y) (p y w - q y w) 0 := fun w hw y hy => by
    have h1 : HasDerivAt (gB w y) (p y w) 0 := Perturbation.Change.hasDerivAt_uOf (X := 𝔮.D'.chart S') (by rw [zero_smul]; exact hb0) (hlb w hw) hy
    have h2 : HasDerivAt (gX w y) (q y w) 0 := Perturbation.Change.hasDerivAt_uOf (X := D.chart S) (by rw [zero_smul]; exact (D.chart S).var_zero) (hl w hw) (y := e y) fun h => hy ((𝔮.hR.punct y).1 h)
    exact h1.sub h2
  have hgc : ∀ w y y', y ∉ C.punct → y' ∉ C.punct → ∀ᶠ t in 𝓝 (0 : ℝ), g w y t = g w y' t ∧ (g w y t).2 = 0 := fun w y y' hy hy' => by
    filter_upwards [hUt w] with t ht
    obtain ⟨c, hc⟩ := 𝔮.exists_uOf_varb S S' (hU ht) (hU' ht)
    have h1 : ∀ y ∉ C.punct, g w y t = (c, 0) := fun y hy => sub_eq_iff_eq_add'.2 (hc y hy)
    rw [h1 y hy, h1 y' hy']; exact ⟨rfl, rfl⟩
  have key : ∀ y y', y ∉ C.punct → y' ∉ C.punct → ∀ w, p y w - q y w = p y' w - q y' w ∧ (p y w - q y w).2 = 0 := fun y y' hy hy' w => by
    refine hds.induction (P := fun w => p y w - q y w = p y' w - q y' w ∧ (p y w - q y w).2 = 0) (fun w hw => ⟨?_, ?_⟩) ((isClosed_eq ((hp y).sub (hq y)) ((hp y').sub (hq y'))).inter (isClosed_eq (continuous_snd.comp ((hp y).sub (hq y))) continuous_const)) w
    · exact (hgd w hw y hy).unique ((hgd w hw y' hy').congr_of_eventuallyEq ((hgc w y y' hy hy').mono fun _ h => h.1))
    · have h1 := (ContinuousLinearMap.snd ℝ ℝ (RN N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hgd w hw y hy)
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : RN N)).congr_of_eventuallyEq ((hgc w y y' hy hy').mono fun _ h => h.2))
  refine ⟨?_, ?_⟩
  · by_cases hn : ∃ y₀, y₀ ∉ C.punct
    · obtain ⟨y₀, hy₀⟩ := hn
      refine ⟨(p y₀ w - q y₀ w).1, fun y hy => ?_⟩
      obtain ⟨h1, h2⟩ := key y₀ y hy₀ hy w
      have h3 : p y w - q y w = ((p y₀ w - q y₀ w).1, 0) := h1.symm.trans (Prod.ext rfl h2)
      exact (sub_eq_iff_eq_add'.1 h3)
    · exact ⟨0, fun y hy => (hn ⟨y, hy⟩).elim⟩
  · have hc1 : Continuous fun w => (Ab w).2 := continuous_snd.comp Ab.continuous
    have hc2 : Continuous fun w => 𝔮.lam (A w).2 := 𝔮.lam.continuous.comp (continuous_snd.comp A.continuous)
    refine hds.induction (P := fun w => (Ab w).2 = 𝔮.lam (A w).2) (fun w hw => ?_) (isClosed_eq hc1 hc2) w
    have h1 := (ContinuousLinearMap.snd ℝ _ (𝔮.D'.chart S').𝓕.DefPar).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hlb w hw)
    have h2 := ((𝔮.lam.restrictScalars ℝ) ∘L (ContinuousLinearMap.snd ℝ _ (D.chart S).𝓕.DefPar)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl w hw)
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl))

end PreChart.Part

/-! ## 2. The variables of the tangent vectors -/

namespace UnionSetup

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q}
  {x : a.S.A.X.PObj.Level 1} {𝒦 : Type} {F : UnionSetup a x 𝒦} {U : Set (F.X.Var 0)} {G : F.GermDom U} {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : IsSection a.S.A.P a.F}
  {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet}

theorem _root_.Polyfold.SBLocalization.VarGerm.val_transferT_dg {𝒦 : Type} {xb : 𝒦 → a.S.A.X.PObj.Level 1} {Z : Type} {W : Z → ScBanach} (𝔤 : VarGerm a.S.A x xb W) (w : 𝔤.V 0) : ((𝔤.point hys).transferT (𝔤.point hys) (𝔤.dg hys w)).1 = scDeriv 𝔤.U 𝔤.g 0 w :=
  congrArg Subtype.val ((𝔤.point hys).transferT_self_apply (𝔤.dg hys w))

theorem _root_.Polyfold.SBLocalization.VarGerm.val_transferT_dgb {𝒦 : Type} {xb : 𝒦 → a.S.A.X.PObj.Level 1} {Z : Type} {W : Z → ScBanach} (𝔤 : VarGerm a.S.A x xb W) (hxb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb k) ∈ a.S.A.X.PObj.smoothSet) (k : 𝒦) (w : 𝔤.V 0) : ((𝔤.pointb hxb k).transferT (𝔤.pointb hxb k) (𝔤.dgb hxb k w)).1 = scDeriv 𝔤.U (𝔤.gb k) 0 w :=
  congrArg Subtype.val ((𝔤.pointb hxb k).transferT_self_apply (𝔤.dgb hxb k w))

set_option maxHeartbeats 3200000 in
-- the coordinates of the germ are those of the chart
/-- **The derivative of the germ at the centre**, read in the charts of `F`. -/
theorem dg_eq (w : F.X.Var 0) : (show F.X.Sp 0 from (((partGerm G ha hF).point hys).transferT (F.T.centrePt F.T.mem hys) ((partGerm G ha hF).dg hys w)).1) = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w :=
  (partGerm G ha hF).toVarGerm.val_transferT_dg (hys := hys) w

set_option maxHeartbeats 3200000 in
-- the coordinates of the germ are those of the chart
/-- The same for the parts. -/
theorem dgb_eq (k : 𝒦) (w : F.X.Var 0) : (show (F.Xb k).Sp 0 from (((partGerm G ha hF).pointb hyb k).transferT ((F.Tb k).centrePt (F.Tb k).mem (hyb k)) ((partGerm G ha hF).dgb hyb k w)).1) = scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 w :=
  (partGerm G ha hF).toVarGerm.val_transferT_dgb hyb k w

/-- **The variables `w'` of a tangent vector at the part `k` are the restriction of the variables `w₁`**: the values differ by one constant in the direction `∂_a`, and the variation of the domain is the same. -/
structure IsRestrVar (F : UnionSetup a x 𝒦) (k : 𝒦) {𝒜 : Ambient J (emC F.X.L)} {h : (endSystem δ F.X.hB).IsSmoothCylMap J.Jtilde F.X.B.a F.X.B.u} (D₀ : PunctChoice (endSystem δ F.X.hB) J F.X.B.a F.X.B.u)
    {𝒜' : Ambient J (emC (F.Xb k).L)} {h' : (endSystem δ (F.Xb k).hB).IsSmoothCylMap J.Jtilde (F.Xb k).B.a (F.Xb k).B.u} (D₁ : PunctChoice (endSystem δ (F.Xb k).hB) J (F.Xb k).B.a (F.Xb k).B.u) (w₁ : DomX F.X 𝒜 h) (w' : DomX (F.Xb k) 𝒜' h') : Prop where
  values : ∃ r : ℝ, ∀ y ∉ (endSystem δ (F.Xb k).hB).pts, fullEv 0 (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') (le_refl 2) y w'.2 = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (F.e k y) w₁.2 + (r, 0)
  var : ∀ y v, tm (F.Xb k).Srf F.X.Srf (F.e k) y (((F.Xb k).𝓕.domainVar.A w'.1).val y v) = (F.X.𝓕.domainVar.A w₁.1).val (F.e k y) (tm (F.Xb k).Srf F.X.Srf (F.e k) y v)

variable (F) in
/-- Points of the part outside its marked and nodal points are mapped to such points of the building without nodes. -/
theorem notMem_pts [IsEmpty (FloorNode F.B)] (k : 𝒦) {y : (F.Xb k).Srf.S} (hy : y ∉ (endSystem δ (F.Xb k).hB).pts) : F.e k y ∉ (endSystem δ F.X.hB).pts := fun h1 => by
  have i1 : IsEmpty (IfacePair F.X.B) := isEmpty_ifacePair F.hB F.top
  have i2 : IsEmpty (FloorNode F.X.B) := ‹IsEmpty (FloorNode F.B)›
  rcases (mem_pts_iff F.X.hB).1 h1 with h2 | h2
  · exact hy ((mem_pts_iff (F.Xb k).hB).2 (Or.inl (((F.𝔮 k).hR.punct y).1 h2)))
  · exact (Set.ext_iff.1 F.X.nodalPts_eq_empty _).1 h2

set_option maxHeartbeats 1600000 in
/-- **The variables of `Dg_k(0)w` are the restriction of those of `Dg(0)w`**, for all choices of the fields at the punctures. -/
theorem isRestrVar_of_isVarOf (G : F.GermDom U) (k : 𝒦) [IsEmpty (FloorNode F.B)] [IsEmpty (FloorNode (F.C k))] {𝒜 : Ambient J (emC F.X.L)} {h : (endSystem δ F.X.hB).IsSmoothCylMap J.Jtilde F.X.B.a F.X.B.u} {D₀ : PunctChoice (endSystem δ F.X.hB) J F.X.B.a F.X.B.u}
    {𝒜' : Ambient J (emC (F.Xb k).L)} {h' : (endSystem δ (F.Xb k).hB).IsSmoothCylMap J.Jtilde (F.Xb k).B.a (F.Xb k).B.u} {D₁ : PunctChoice (endSystem δ (F.Xb k).hB) J (F.Xb k).B.a (F.Xb k).B.u} (w : F.X.Var 0) {w₁ : DomX F.X 𝒜 h} {w' : DomX (F.Xb k) 𝒜' h'}
    (h1 : IsVarOf D₀ (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w) w₁) (h2 : IsVarOf D₁ (scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 w) w') : IsRestrVar F k D₀ D₁ w₁ w' := by
  obtain ⟨⟨c, hc⟩, hl⟩ := (F.𝔮 k).exists_dvarb F.S (F.S' k) G.isOpen G.zero_mem G.var (G.varb k) G.smooth_g (G.smooth_gb k) w
  refine ⟨⟨c, fun y hy => ?_⟩, fun y v => ?_⟩
  · have hy' : y ∉ (F.C k).punct := fun h3 => hy ((mem_pts_iff (F.Xb k).hB).2 (Or.inl h3))
    exact eq_add_of_cvT (N := F.N) (h1.2 (F.e k y) (F.notMem_pts k hy)) (h2.2 y hy) (hc y hy')
  · rw [← h1.1, ← h2.1]
    exact (congrArg (fun q => tm (F.Xb k).Srf F.X.Srf (F.e k) y (((F.Xb k).𝓕.domainVar.A q).val y v)) hl).trans ((F.𝔮 k).domainVar_lam _ y v)

end UnionSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["exists_dvarb", "val_transferT_dg", "val_transferT_dgb", "dg_eq", "dgb_eq", "IsRestrVar", "values", "var", "isRestrVar_of_isVarOf", "notMem_pts"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
