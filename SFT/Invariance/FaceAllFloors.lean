import SFT.Invariance.FaceStart
import SFT.Invariance.FacePathStart
import SFT.Invariance.FacePathDeco
import SFT.Orientation.JoinDeco

/-!
# The relation of two floors at a germ, from floors without nodes

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.1; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

Let `x` lie over a building with two floors, which may have nodes. A path `γ` inside the face opens the nodes of the two floors. For `q > 0` the floors of the building over `γ(q)` have no nodes, and the relation `IsGluedFloors` for such floors gives the equation there. The readings of the orientations in stabilizations are the same at `x` and at `γ(q)`, `q` small.

* `IsParallel`: the transport along a path in a chart takes the orientation at the start to the one at the end.
* **`FaceSetup.exists_transport`**: at one small `q > 0`, the isomorphisms of the floors and the decoration given by the relation at `γ(q)` are pulled back to `x`.
* `FaceSetup.exists_faceStab_image`: a split stabilization at the germ of the compatible charts gives one at a given germ, with equal readings.
* **`FaceSetup.exists_gluing_of_start`**: the relation at a given germ over `x`. The number `q` and the isomorphisms depend on the germ only, so they are fixed before the functional `ρ`, the coordinates and the operators, as in `IsGluedFloors`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Two small facts -/

/-- The image of a decoration under a composite of isomorphisms. -/
theorem Building.Deco.map_trans [CompactSpace Q] {bp : orbits H → Q} {α β γ : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (g : Building.Iso β γ) (d : Deco bp α) : d.map (f.trans g) = (d.map f).map g := by
  have h1 : (d.map (f.trans g)).N = ((d.map f).map g).N := (List.map_map (f := f.φ.φ) (g := g.φ.φ) (l := d.N)).symm
  have h2 : (d.map (f.trans g)).P = ((d.map f).map g).P := (List.map_map (f := f.φ.φ) (g := g.φ.φ) (l := d.P)).symm
  have h3 : (d.map (f.trans g)).ray = ((d.map f).map g).ray := funext fun z => by
    obtain ⟨y, rfl⟩ := g.φ.φ.surjective z
    obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
    exact (Deco.map_ray (f.trans g) d x).trans ((DFunLike.congr_fun (NodedSurface.Iso.D_trans f.φ g.φ x) (d.ray x)).trans
      ((congrArg (g.φ.D (f.φ.φ x)) (Deco.map_ray f d x)).symm.trans (Deco.map_ray g (d.map f) (f.φ.φ x)).symm))
  have key : ∀ a b : Deco bp γ, a.N = b.N → a.P = b.P → a.ray = b.ray → a = b := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3
    cases h1; cases h2; cases h3; rfl
  exact key _ _ h1 h2 h3

/-- Numbers of the same parity can be exchanged. -/
theorem even_shift {j m a b : ℕ} (h : Even (b + a)) (h' : Even (j + (1 + a + m))) : Even (j + (1 + b + m)) := by
  rw [Nat.even_iff] at *
  omega

/-- What holds near `0` in `[0, 1]` holds at some `q > 0`. -/
theorem exists_pos_of_eventually {P : Icc (0 : Fin 1 → ℝ) 1 → Prop} (h : ∀ᶠ q in 𝓝 (par0 : Icc (0 : Fin 1 → ℝ) 1), P q) : ∃ q : Icc (0 : Fin 1 → ℝ) 1, 0 < (q : Fin 1 → ℝ) 0 ∧ P q := by
  have hm : ∀ t : ℝ, pt1 (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := fun t => pt1_mem_Icc (projIcc (0 : ℝ) 1 zero_le_one t).2
  let c : ℝ → Icc (0 : Fin 1 → ℝ) 1 := fun t => ⟨pt1 (projIcc (0 : ℝ) 1 zero_le_one t : ℝ), hm t⟩
  have hc : Continuous c := (continuous_pi fun _ => continuous_subtype_val.comp continuous_projIcc).subtype_mk _
  have h0 : c 0 = par0 := Subtype.ext (congrArg pt1 (congrArg Subtype.val (projIcc_left (a := (0 : ℝ)) (b := 1) (h := zero_le_one))))
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), P (c t) := ((hc.tendsto 0).eventually (h0.symm ▸ h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨c t, ?_, h2⟩
  change (0 : ℝ) < (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  rw [coe_projIcc]
  exact lt_max_of_lt_right (lt_min one_pos h3)

/-! ## 2. Parallel orientations -/

section Parallel

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

/-- **The orientations are parallel**: the transport along a path in a chart takes the orientation at the start to the one at the end, for decorations which belong together. -/
def IsParallel (hX : R.S.A.X.PObj.IsTame) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (o : DecoOrientation hF bp) : Prop :=
  ∀ {x₀ : R.S.A.Obj} (T : ChartTriv R x₀) {y y' : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ T.V) (hy' : R.S.A.X.PObj.levelVal 1 y' ∈ T.V)
    (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hs' : R.S.A.X.PObj.levelVal 1 y' ∈ R.S.A.X.PObj.smoothSet)
    {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 y))} {d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 y'))} (_ : T.Par d d') {γ : (Fin 1 → ℝ) → R.S.A.Obj}
    (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj γ) (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ T.V) (h₀ : γ (pt1 0) = R.S.A.X.PObj.levelVal 1 y) (h₁ : γ (pt1 1) = R.S.A.X.PObj.levelVal 1 y'),
    (orLocalTransport hX hbump hft hsec).transport γ hγ h₀ h₁ hs hs' (o y (T.move hy) d hs) = o y' (T.move hy') d' hs'

end Parallel

/-! ## 3. The two ends of the path -/

namespace FaceSetup

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]
  [∀ β : Building H 3 (δ.δ 0).δ, β.Partition]
  {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} {G : F.GermDom U} {γ : F.X.OpenPath U} {ι : Type} [Fintype ι] {Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)}

section Frame

attribute [local irreducible] ChartTriv.chart

/-- **The two floors at `x` and near the start of the path.** Isomorphisms and a decoration at `x`, found from those at `γ(q)`. -/
theorem exists_transport (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (hC : F.CylHol) (h1 : F.B.top = 1) {bu bv : 𝒥} (iv : (F.𝔓.i bv).1 = 0) (iu : (F.𝔓.i bu).1 = 1) (hall : ∀ b, b = bu ∨ b = bv)
    (hX : R.S.A.X.PObj.IsTame) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {o : DecoOrientation hF bp} (hpar : IsParallel hX hbump hft hsec o) (hsm : IsGluedFloors par Building.IsSmoothFloor o)
    {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d')
    (f : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) {q : Icc (0 : Fin 1 → ℝ) 1} (hq : 0 < (q : Fin 1 → ℝ) 0)
    (hgq : ∀ M₁ : PMatching ((F.Tb bv).bld (pathPtb G γ Λ bv q)) ((F.Tb bu).bld (pathPtb G γ Λ bu q)), Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (top_bldb bv _) (top_bldb bu _) M₁) (F.T.bld (pathPt G γ Λ q))) →
      IsFloorGerm (top_bldb bv _) (top_bldb bu _) M₁ (F.T.move (show R.S.A.X.PObj.levelVal 1 (ptL G γ Λ q) ∈ F.T.V from pathPt_mem G γ Λ q)) (fun b => (F.Tb b).move (show R.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q b) ∈ (F.Tb b).V from pathPtb_mem G γ Λ b q)) (germQ G γ hP ha hft.toIsScFredholmSection hΛ q).toVarGerm bv bu)
    {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [CompleteSpace Lu] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv] [CompleteSpace Lv]
    {S : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).T →L[ℝ] ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).K}
    {Su : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).T →L[ℝ] ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).K} {Sv : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).T →L[ℝ] ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).K}
    {𝒮 : Stab ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).T ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).K (Cu × Cv) ((Lu × Lv) × ℝ)}
    {𝒮u : Stab ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).T ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).K Cu Lu} {𝒮v : Stab ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).T ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).K Cv Lv}
    (h : IsFaceStab (germQ G γ hP ha hft.toIsScFredholmSection hΛ q) (hysQ G γ Λ q) (hybQ G γ Λ q) (outQ G γ Λ q) bu bv S Su Sv 𝒮 𝒮u 𝒮v)
    {hS : S ∈ ((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).linSet R.F} {hSu : Su ∈ ((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).linSet R.F} {hSv : Sv ∈ ((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).linSet R.F}
    (g : 𝒮.Good (ptOpr hft.toIsScFredholmSection _ hS)) (gu : 𝒮u.Good (ptOpr hft.toIsScFredholmSection _ hSu)) (gv : 𝒮v.Good (ptOpr hft.toIsScFredholmSection _ hSv)) (hne : bu ≠ bv)
    (hin : ∀ (α : R.S.A.X.PObj.tangentFiber (ptL G γ Λ q)) (t : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).T), t.1 = chartVec (germQ G γ hP ha hft.toIsScFredholmSection hΛ q).c.isChart α.1 → 0 < outQ G γ Λ q t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 (ptL G γ Λ q)) α.1) :
    ∃ (fv : Building.Iso v ((F.Tb bv).bld (R.S.A.X.PObj.levelVal 1 (F.xb bv)))) (fu : Building.Iso u ((F.Tb bu).bld (R.S.A.X.PObj.levelVal 1 (F.xb bu)))) (e : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))),
      e.N.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
      ∃ (honto : (germQ G γ hP ha hft.toIsScFredholmSection hΛ q).Onto) (t : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).T) (hρ : ∀ t, outQ G γ Λ q t = 0 ↔ ∃ v, (germQ G γ hP ha hft.toIsScFredholmSection hΛ q).dg (hysQ G γ Λ q) v = t)
        (h0 : ∀ v, (germQ G γ hP ha hft.toIsScFredholmSection hΛ q).dg (hysQ G γ Λ q) v = 0 → ∀ b, (germQ G γ hP ha hft.toIsScFredholmSection hΛ q).dgb (hybQ G γ Λ q) b v = 0)
        (𝔉 : FaceBlock ((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).blockData (hysQ G γ Λ q) (hybQ G γ Λ q) honto (outQ G γ Λ q) hρ h0) t) (hc : ((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).blockData (hysQ G γ Λ q) (hybQ G γ Λ q) honto (outQ G γ Λ q) hρ h0).constVec = ⊥)
        (w : Orx R.F hft.toIsScFredholmSection _ (hysQ G γ Λ q)) (wu : Orx R.F hft.toIsScFredholmSection _ (hybQ G γ Λ q bu)) (wv : Orx R.F hft.toIsScFredholmSection _ (hybQ G γ Λ q bv)) (j m : ℕ),
        (-1 : ℚ) ^ m = faceSign M d d' par ∧ Even (j + (1 + Orientation.par (ptOpr hft.toIsScFredholmSection _ hSu) + m)) ∧
        IsFaceEquation (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (𝔉.isIso_opC hc) (readOr hft.toIsScFredholmSection (hysQ G γ Λ q) w hS) (readOr hft.toIsScFredholmSection (hybQ G γ Λ q bu) wu hSu) (readOr hft.toIsScFredholmSection (hybQ G γ Λ q bv) wv hSv) j ∧
        (∃ (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun t => pathPt G γ Λ (t 0 • (q : Fin 1 → ℝ))) (h₀ : pathPt G γ Λ (pt1 0 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 x) (h₁ : pathPt G γ Λ (pt1 1 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (ptL G γ Λ q)),
          (orLocalTransport hX hbump hft hsec).transport (fun t => pathPt G γ Λ (t 0 • (q : Fin 1 → ℝ))) hγ h₀ h₁ hys (hysQ G γ Λ q) (o x F.T e hys) = w) ∧
        (∃ (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun t => pathPtb G γ Λ bu (t 0 • (q : Fin 1 → ℝ))) (h₀ : pathPtb G γ Λ bu (pt1 0 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (F.xb bu)) (h₁ : pathPtb G γ Λ bu (pt1 1 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q bu)),
          (orLocalTransport hX hbump hft hsec).transport (fun t => pathPtb G γ Λ bu (t 0 • (q : Fin 1 → ℝ))) hγ h₀ h₁ (hyb bu) (hybQ G γ Λ q bu) (o (F.xb bu) (F.Tb bu) (d'.map fu) (hyb bu)) = wu) ∧
        ∃ (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun t => pathPtb G γ Λ bv (t 0 • (q : Fin 1 → ℝ))) (h₀ : pathPtb G γ Λ bv (pt1 0 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (F.xb bv)) (h₁ : pathPtb G γ Λ bv (pt1 1 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q bv)),
          (orLocalTransport hX hbump hft hsec).transport (fun t => pathPtb G γ Λ bv (t 0 • (q : Fin 1 → ℝ))) hγ h₀ h₁ (hyb bv) (hybQ G γ Λ q bv) (o (F.xb bv) (F.Tb bv) (d.map fv) (hyb bv)) = wv := by
  have hw := γ.u_mem ((q : Fin 1 → ℝ) 0)
  have hm := exists_matching_germ G Λ hall iv iu h1 hv hu nv nu M f d d' hd
  refine hm.elim fun fv0 hm => hm.elim fun fu0 hm => ?_
  have hp := ChartTriv.exists_par (T := F.Tb bv) (y' := pathPtb G γ Λ bv q) (d.map fv0)
  have hp' := ChartTriv.exists_par (T := F.Tb bu) (y' := pathPtb G γ Λ bu q) (d'.map fu0)
  refine hp.elim fun d₁ hp => hp'.elim fun d₁' hp' => ?_
  have hM := hm (γ.u ((q : Fin 1 → ℝ) 0)) hw (cylHolomorphic_pathPt G γ Λ hC q) d₁ d₁' hp hp'
  refine hM.elim fun M₁ hM => ?_
  have hsg := hM.2.2.1 par
  have hq1 := hsm.exists_equation (T := F.T.move (show R.S.A.X.PObj.levelVal 1 (ptL G γ Λ q) ∈ F.T.V from pathPt_mem G γ Λ q)) (Tb := fun b => (F.Tb b).move (show R.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q b) ∈ (F.Tb b).V from pathPtb_mem G γ Λ b q))
    (isSmoothFloor_pathPtb G γ Λ bv hq) (isSmoothFloor_pathPtb G γ Λ bu hq) hM.2.1 (hgq M₁ hM.1) (outQ_eq_zero_iff G γ hP ha hft.toIsScFredholmSection hΛ h1 q)
    (fun v hv b => F.dgb_eq_zero G Λ (F.toVarGerm_pathGerm G Λ γ hP ha hft.toIsScFredholmSection.isScSmooth.1 hΛ q (x' := ptL G γ Λ q) (xb' := ptbL G γ Λ q) rfl fun _ => rfl) (hysQ G γ Λ q) (hybQ G γ Λ q) v hv b)
    hin (exists_extQ G γ hP ha hft.toIsScFredholmSection hΛ hV q) h g gu gv
  refine hq1.elim fun fvq hq1 => hq1.elim fun fuq hq1 => hq1.elim fun eq hq1 => ?_
  have av := ChartTriv.exists_aut_par (T := F.Tb bv) (y := R.S.A.X.PObj.levelVal 1 (F.xb bv)) (y' := pathPtb G γ Λ bv q) (bp := bp) (congrArg Subtype.val (F.ptb_center bv)) fvq
  have au := ChartTriv.exists_aut_par (T := F.Tb bu) (y := R.S.A.X.PObj.levelVal 1 (F.xb bu)) (y' := pathPtb G γ Λ bu q) (bp := bp) (congrArg Subtype.val (F.ptb_center bu)) fuq
  have ae := ChartTriv.exists_par (T := F.T) (y' := R.S.A.X.PObj.levelVal 1 x) (y := pathPt G γ Λ q) eq
  refine av.elim fun gv0 av => au.elim fun gu0 au => ae.elim fun e ae => ?_
  refine ⟨fv0.trans gv0, fu0.trans gu0, e, ?_, ?_, ?_⟩
  · exact ae.orbits.1.trans (hq1.1.trans (congrArg₂ (· ++ ·) hM.2.2.2.1 hM.2.2.2.2.1))
  · exact ae.orbits.2.trans (hq1.2.1.trans (congrArg₂ (· ++ ·) hM.2.2.2.2.2.1 hM.2.2.2.2.2.2))
  have pv : (F.Tb bv).Par (d.map (fv0.trans gv0)) (d₁.map fvq) := by rw [Deco.map_trans]; exact av _ _ hp
  have pu : (F.Tb bu).Par (d'.map (fu0.trans gu0)) (d₁'.map fuq) := by rw [Deco.map_trans]; exact au _ _ hp'
  have z0 : (pt1 0 0 • (q : Fin 1 → ℝ)) 0 ≤ 0 := le_of_eq (zero_mul _)
  have z1 : pt1 1 0 • (q : Fin 1 → ℝ) = q := one_smul ℝ _
  refine hq1.2.2.elim fun honto k => k.elim fun t k => k.elim fun 𝔉 k => k.elim fun hc k => k.elim fun j k => k.elim fun m k => ?_
  refine ⟨honto, t, _, _, 𝔉, hc, _, _, _, j, m, k.1.trans hsg, k.2.1, k.2.2, ⟨isScSmoothMap_smul (isScSmoothMap_pathPt G γ Λ) q, pathPt_zero G γ Λ z0, congrArg (pathPt G γ Λ) z1, ?_⟩, ⟨isScSmoothMap_smul (isScSmoothMap_pathPtb G γ Λ bu) q, pathPtb_zero G γ Λ bu z0, congrArg (pathPtb G γ Λ bu) z1, ?_⟩,
    ⟨isScSmoothMap_smul (isScSmoothMap_pathPtb G γ Λ bv) q, pathPtb_zero G γ Λ bv z0, congrArg (pathPtb G γ Λ bv) z1, ?_⟩⟩
  · exact hpar F.T (y := x) (y' := ptL G γ Λ q) F.T.mem (pathPt_mem G γ Λ q) hys (hysQ G γ Λ q) ae.symm (isScSmoothMap_smul (isScSmoothMap_pathPt G γ Λ) q) (fun t _ => pathPt_mem G γ Λ _) (pathPt_zero G γ Λ z0) (congrArg (pathPt G γ Λ) z1)
  · exact hpar (F.Tb bu) (y := F.xb bu) (y' := ptbL G γ Λ q bu) (F.Tb bu).mem (pathPtb_mem G γ Λ bu q) (hyb bu) (hybQ G γ Λ q bu) pu (isScSmoothMap_smul (isScSmoothMap_pathPtb G γ Λ bu) q) (fun t _ => pathPtb_mem G γ Λ bu _) (pathPtb_zero G γ Λ bu z0) (congrArg (pathPtb G γ Λ bu) z1)
  · exact hpar (F.Tb bv) (y := F.xb bv) (y' := ptbL G γ Λ q bv) (F.Tb bv).mem (pathPtb_mem G γ Λ bv q) (hyb bv) (hybQ G γ Λ q bv) pv (isScSmoothMap_smul (isScSmoothMap_pathPtb G γ Λ bv) q) (fun t _ => pathPtb_mem G γ Λ bv _) (pathPtb_zero G γ Λ bv z0) (congrArg (pathPtb G γ Λ bv) z1)

end Frame

section Out

attribute [local irreducible] ChartTriv.chart

/-- The linear form `-r` is not positive on the inward vectors at `γ(q)`. -/
theorem outQ_not_inward (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hΛ : F.CylInj Λ) (q : Fin 1 → ℝ) (α : R.S.A.X.PObj.tangentFiber (ptL G γ Λ q)) (t : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).T)
    (ht : t.1 = chartVec (germQ G γ hP ha hft.toIsScFredholmSection hΛ q).c.isChart α.1) (h : 0 < outQ G γ Λ q t) : ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 (ptL G γ Λ q)) α.1 :=
  F.outAt_not_inward G Λ (F.toVarGerm_pathGerm G Λ γ hP ha hft.toIsScFredholmSection.isScSmooth.1 hΛ q (x' := ptL G γ Λ q) (xb' := ptbL G γ Λ q) rfl fun _ => rfl) (hysQ G γ Λ q) (γ.center_add_mem (q 0)) α t ht (lt_of_lt_of_eq h (DFunLike.congr_fun (outAt_germQ Λ hft hP ha hΛ q) t).symm)

end Out

section Image

variable {𝒦 : Type} [Fintype 𝒦] {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {xb : 𝒦 → R.S.A.X.PObj.Level 1} {xb' : 𝒥 → R.S.A.X.PObj.Level 1} {hx : R.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}
  {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Tb' : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb' b))} {Y : Type} {G₁ : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G₁}
  {𝔤' : PartGerm R.S.A R.F x xb' fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤'.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) {bv bu : 𝒦} {bv' bu' : 𝒥}
  {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}

/-- **From the germ of the compatible charts to a given germ**, `FaceSetup.exists_image` in terms of `IsFaceStab`. -/
theorem exists_faceStab_image (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet) {hf : R.S.A.B.IsScFredholmSection R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough} {o : DecoOrientation hF bp} (ho : IsLawful hsec par o)
    (γ : F.X.OpenPath U) (hΛ : F.CylInj Λ) (h0 : u₀ = 0) (h1 : F.B.top = 1) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hg' : IsFloorGerm hv hu M T' Tb' 𝔤'.toVarGerm bv' bu')
    {S₀ : R.S.A.Obj → R.S.A.W} (hS₀ : R.S.A.B.IsScPlusSection S₀) (hP₀ : ∀ z, R.S.A.P (S₀ z) = z) (hz₀ : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F S₀) (R.S.A.X.PObj.levelVal 1 x))
    (hv₀ : ∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ a : R.S.A.P ⁻¹' {(F.germ G Λ).pt w}, a.1 = S₀ ((F.germ G Λ).pt w) → VanishesOnCyl (Forms.up _ (F.T.form _ a)))
    {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [CompleteSpace Lu] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv] [CompleteSpace Lv]
    {Su' : ↥(𝔤'.pointb hyb' bu').T →L[ℝ] ↥(𝔤'.pointb hyb' bu').K} {hSu' : Su' ∈ (𝔤'.pointb hyb' bu').linSet R.F} {Sv' : ↥(𝔤'.pointb hyb' bv').T →L[ℝ] ↥(𝔤'.pointb hyb' bv').K} {hSv' : Sv' ∈ (𝔤'.pointb hyb' bv').linSet R.F}
    {𝒮 : Stab ↥(𝔤'.point hys).T ↥(𝔤'.point hys).K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u : Stab ↥(𝔤'.pointb hyb' bu').T ↥(𝔤'.pointb hyb' bu').K Cu Lu} {𝒮v : Stab ↥(𝔤'.pointb hyb' bv').T ↥(𝔤'.pointb hyb' bv').K Cv Lv}
    (h : IsFaceStab 𝔤' hys hyb' (F.outAt G Λ e hys) bu' bv' ((𝔤'.point hys).stabT hf hS₀ hz₀) Su' Sv' 𝒮 𝒮u 𝒮v) (gu' : 𝒮u.Good (ptOpr hf (𝔤'.pointb hyb' bu') hSu')) (gv' : 𝒮v.Good (ptOpr hf (𝔤'.pointb hyb' bv') hSv'))
    (fu' : Building.Iso u ((Tb' bu').bld (R.S.A.X.PObj.levelVal 1 (xb' bu')))) (fv' : Building.Iso v ((Tb' bv').bld (R.S.A.X.PObj.levelVal 1 (xb' bv')))) (e' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (e₁ : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
      (e₁.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e'.N.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit ∧ e₁.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e'.P.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit) ∧
      ∀ {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} (_ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hys w = t)
        (_ : ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1)
        (_ : 𝔤.Onto) (_ : ∀ w, (∀ b, 𝔤.dgb hyb b w = 0) → (∀ y, 𝔤.dY R.F y w = 0) → 𝔤.dg hys w = 0),
        ∃ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hS : S ∈ (𝔤.point hys).linSet R.F) (Su : ↥(𝔤.pointb hyb bu).T →L[ℝ] ↥(𝔤.pointb hyb bu).K) (hSu : Su ∈ (𝔤.pointb hyb bu).linSet R.F) (Sv : ↥(𝔤.pointb hyb bv).T →L[ℝ] ↥(𝔤.pointb hyb bv).K) (hSv : Sv ∈ (𝔤.pointb hyb bv).linSet R.F)
          (𝒮₁ : Stab ↥(𝔤.point hys).T ↥(𝔤.point hys).K (Cu × Cv) ((Lu × Lv) × ℝ)) (𝒮u₁ : Stab ↥(𝔤.pointb hyb bu).T ↥(𝔤.pointb hyb bu).K Cu Lu) (𝒮v₁ : Stab ↥(𝔤.pointb hyb bv).T ↥(𝔤.pointb hyb bv).K Cv Lv) (_ : IsFaceStab 𝔤 hys hyb ρ bu bv S Su Sv 𝒮₁ 𝒮u₁ 𝒮v₁)
          (g : 𝒮₁.Good (ptOpr hf (𝔤.point hys) hS)) (gu : 𝒮u₁.Good (ptOpr hf (𝔤.pointb hyb bu) hSu)) (gv : 𝒮v₁.Good (ptOpr hf (𝔤.pointb hyb bv) hSv)) (g' : 𝒮.Good (ptOpr hf (𝔤'.point hys) ((𝔤'.point hys).stabT_mem_linSet hf hS₀ hz₀ hys))),
          Stab.read g (readOr hf hys (o x T e₁ hys) hS) = Stab.read g' (readOr hf hys (o x T' e' hys) ((𝔤'.point hys).stabT_mem_linSet hf hS₀ hz₀ hys)) ∧
          (∀ d' : Deco bp u, Stab.read gu (readOr hf (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) hSu) = Stab.read gu' (readOr hf (hyb' bu') (o (xb' bu') (Tb' bu') (d'.map fu') (hyb' bu')) hSu')) ∧
          ∀ d : Deco bp v, Stab.read gv (readOr hf (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) hSv) = Stab.read gv' (readOr hf (hyb' bv') (o (xb' bv') (Tb' bv') (d.map fv') (hyb' bv')) hSv') := by
  refine (FaceSetup.exists_image (Cu := Cu) (Cv := Cv) (Lu := Lu) (Lv := Lv) G Λ e hys hyb hyb' hF hsec ho γ hΛ h0 h1 hg hg' fu' fv' e').elim fun fu i => i.elim fun fv i => i.elim fun e₁ i => ⟨fu, fv, e₁, i.1, ?_⟩
  intro ρ hρ hin honto hc
  refine (i.2 hρ hin honto hc hS₀ hP₀ hz₀ hv₀ hSu' hSv' h.rel_u h.rel_v h.split gu' gv').elim fun 𝒮₂ i => i.elim fun 𝒮u₂ i => i.elim fun 𝒮v₂ i => i.elim fun Su₂ i => i.elim fun hSu₂ i => i.elim fun Sv₂ i => i.elim fun hSv₂ i => i.elim fun g₂ i => i.elim fun gu₂ i => i.elim fun gv₂ i => i.elim fun g' i => ?_
  exact ⟨_, _, Su₂, hSu₂, Sv₂, hSv₂, 𝒮₂, 𝒮u₂, 𝒮v₂, ⟨i.1, i.2.1, i.2.2.1, i.2.2.2.1⟩, g₂, gu₂, gv₂, g', i.2.2.2.2⟩

end Image

section Last

set_option maxHeartbeats 1000000 in
/-- **The relation at one germ**, from the relation for floors without nodes and a stabilization which goes along the path. The isomorphisms `f_v`, `f_u` and the decoration `e` depend on the germ only: they are found at a fixed small `q > 0`, which is chosen first. -/
theorem exists_gluing_of_start (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (hC : F.CylHol) (h1 : F.B.top = 1) {bu' bv' : 𝒥} (iv : (F.𝔓.i bv').1 = 0) (iu : (F.𝔓.i bu').1 = 1) (hne : bu' ≠ bv') (hall : ∀ b, b = bu' ∨ b = bv')
    (hX : R.S.A.X.PObj.IsTame) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {o : DecoOrientation hF bp} (ho : IsLawful hsec par o) (hpar : IsParallel hX hbump hft hsec o) (hsm : IsGluedFloors par Building.IsSmoothFloor o)
    {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d') (f : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x)))
    (hstart : ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet), HasStart G γ hP ha hΛ hX hbump hft hsec bu' bv' hys hyb)
    (hg0 : IsFloorGerm hv hu M F.T F.Tb (germ0 G γ hP ha hft.toIsScFredholmSection hΛ).toVarGerm bv' bu')
    (hgq : ∀ (q : Fin 1 → ℝ) (M₁ : PMatching ((F.Tb bv').bld (pathPtb G γ Λ bv' q)) ((F.Tb bu').bld (pathPtb G γ Λ bu' q))), Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (top_bldb bv' _) (top_bldb bu' _) M₁) (F.T.bld (pathPt G γ Λ q))) →
      IsFloorGerm (top_bldb bv' _) (top_bldb bu' _) M₁ (F.T.move (show R.S.A.X.PObj.levelVal 1 (ptL G γ Λ q) ∈ F.T.V from pathPt_mem G γ Λ q)) (fun b => (F.Tb b).move (show R.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q b) ∈ (F.Tb b).V from pathPtb_mem G γ Λ b q)) (germQ G γ hP ha hft.toIsScFredholmSection hΛ q).toVarGerm bv' bu')
    {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒦 : Type} [Fintype 𝒦] {xb : 𝒦 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G₁ : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G₁} {bv bu : 𝒦} (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) :
    ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
      e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
        ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
          (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T) (𝔉 : FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h) (hc : (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥),
          (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) →
          ∀ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hS : S ∈ (𝔤.point hys).linSet R.F) (Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F), (𝔤.blockData hys hyb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) →
            ∃ j m : ℕ, (-1 : ℚ) ^ m = faceSign M d d' par ∧ Even (j + (1 + Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) + m)) ∧
              Orientation.IsFaceEquation (𝔉.a₂ hg.ne hg.all) (𝔉.g₂ hg.ne hg.all) (𝔉.isIso_opC hc) (readOr hF.2 hys (o x T e hys) hS) (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)) j := by
  by_cases hex : ∃ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ), (∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) ∧
      (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧ 𝔤.Onto ∧ ∀ w, (∀ b, 𝔤.dgb hyb b w = 0) → (∀ y, 𝔤.dY R.F y w = 0) → 𝔤.dg hys w = 0
  · refine hex.elim fun hys hex => hex.elim fun hyb hex => hex.elim fun ρ₀ hex => ?_
    have hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => pathPtb_zero G γ Λ b (q := 0) (le_refl (0 : ℝ)) ▸ pathPtb_mem_smooth G Λ γ b 0
    have e0 := toVarGerm_germ0 G γ hP ha hft.toIsScFredholmSection hΛ
    have hu0 : γ.u ((0 : Fin 1 → ℝ) 0) = 0 := γ.u_zero (le_refl (0 : ℝ))
    -- the first image: the stabilization at `x` is good
    refine (hstart hys hyb').elim fun mu k => k.elim fun mv k => k.elim fun ku k => k.elim fun kv k => k.elim fun S₀ k => k.elim fun hS₀ k => k.elim fun hP₀ k => k.elim fun hz₀ k => k.elim fun hv₀ k => k.elim fun Su' k => k.elim fun hSu' k => k.elim fun Sv' k => k.elim fun hSv' k => k.elim fun 𝒮 k => k.elim fun 𝒮u k => k.elim fun 𝒮v k => k.elim fun hs k => k.elim fun gu' k => k.elim fun gv' k => ?_
    have e₀ := (exists_isJoinDeco f hd).choose
    have i1 := exists_faceStab_image (T := T) (Tb := Tb) (T' := F.T) (Tb' := F.Tb) (𝔤 := 𝔤) e0 hys hyb hyb' ho γ hΛ hu0 h1 hg hg0 hS₀ hP₀ hz₀ hv₀ hs gu' gv'
    have i3 : 𝒮.Good (ptOpr hft.toIsScFredholmSection _ (((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).point hys).stabT_mem_linSet hft.toIsScFredholmSection hS₀ hz₀ hys)) :=
      (i1 hg0.isou.some hg0.isov.some e₀).elim fun _ i => i.elim fun _ i => i.elim fun _ i => (i.2 hex.1 hex.2.1 hex.2.2.1 hex.2.2.2).elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun _ i => i.elim fun g' _ => g'
    -- one point of the path
    refine (exists_pos_of_eventually (k i3)).elim fun q hq => ?_
    refine hq.2.elim fun S₁ k => k.elim fun hS₁ k => k.elim fun Su₁ k => k.elim fun hSu₁ k => k.elim fun Sv₁ k => k.elim fun hSv₁ k => k.elim fun 𝒮₁ k => k.elim fun 𝒮u₁ k => k.elim fun 𝒮v₁ k => k.elim fun hq₁ k => k.elim fun g₁ k => k.elim fun gu₁ k => k.elim fun gv₁ hrd => ?_
    have t1 := exists_transport (F := F) (G := G) (γ := γ) (Λ := Λ) hP ha hΛ hV hC h1 iv iu hall hX hbump hft hsec hpar hsm hg.nv hg.nu hd f hys hyb' hq.1 (hgq q) hq₁ g₁ gu₁ gv₁ hne (outQ_not_inward hP ha hft hΛ q)
    refine t1.elim fun fv' t => t.elim fun fu' t => t.elim fun e' t => ?_
    refine t.2.2.elim fun honto₁ k => k.elim fun t₁ k => k.elim fun hρ₁ k => k.elim fun h0₁ k => k.elim fun 𝔉₁ k => k.elim fun hc₁ k => k.elim fun w k => k.elim fun wu k => k.elim fun wv k => k.elim fun j k => k.elim fun m k => ?_
    -- the second image
    refine (i1 fu' fv' e').elim fun fu i => i.elim fun fv i => i.elim fun e i => ?_
    refine ⟨fv, fu, e, i.1.1.trans t.1, i.1.2.trans t.2.1, ?_⟩
    intro hys₂ hyb₂ honto ρ hρ h0 h 𝔉 hc hin S hS Sb hSb _
    have hcc := dg_eq_zero_of_constVec 𝔤 _ _ honto hρ h0 hc
    refine (i.2 hρ hin honto hcc).elim fun S₂ i => i.elim fun hS₂ i => i.elim fun Su₂ i => i.elim fun hSu₂ i => i.elim fun Sv₂ i => i.elim fun hSv₂ i => i.elim fun 𝒮₂ i => i.elim fun 𝒮u₂ i => i.elim fun 𝒮v₂ i => i.elim fun hs₂ i => i.elim fun g₂ i => i.elim fun gu₂ i => i.elim fun gv₂ i => i.elim fun g' r => ?_
    have w1 := k.2.2.2.1.elim fun hγ w1 => w1.elim fun h₀ w1 => w1.elim fun h₁ w1 => (congrArg (fun o => Stab.read g₁ (readOr hft.toIsScFredholmSection (hysQ G γ Λ q) o hS₁)) w1).symm.trans (hrd.1 hγ h₀ h₁ _)
    have w2 := k.2.2.2.2.1.elim fun hγ w1 => w1.elim fun h₀ w1 => w1.elim fun h₁ w1 => (congrArg (fun o => Stab.read gu₁ (readOr hft.toIsScFredholmSection (hybQ G γ Λ q bu') o hSu₁)) w1).symm.trans (hrd.2.1 hγ h₀ h₁ _)
    have w3 := k.2.2.2.2.2.elim fun hγ w1 => w1.elim fun h₀ w1 => w1.elim fun h₁ w1 => (congrArg (fun o => Stab.read gv₁ (readOr hft.toIsScFredholmSection (hybQ G γ Λ q bv') o hSv₁)) w1).symm.trans (hrd.2.2 hγ h₀ h₁ _)
    refine ⟨j, m, k.1, ?_, hq₁.equation_transfer hne hall g₁ gu₁ gv₁ 𝔉₁ hc₁ k.2.2.1 hs₂ hg.ne hg.all g₂ gu₂ gv₂ (r.1.trans w1.symm) ((r.2.1 d').trans w2.symm) ((r.2.2 d).trans w3.symm) 𝔉 hc hS hSb⟩
    exact even_shift (even_par_of_mem_linSet hF.2 hSu₁ hSu₂ gu₁ gu₂ (hSb bu)) k.2.1
  · refine (exists_isJoinDeco hg.iso.some hd).elim fun e he => ⟨hg.isov.some, hg.isou.some, e, he.map_orbit_N, he.map_orbit_P, ?_⟩
    intro hys hyb honto ρ hρ h0 h 𝔉 hc hin
    exact absurd ⟨hys, hyb, ρ, hρ, hin, honto, dg_eq_zero_of_constVec 𝔤 _ _ honto hρ h0 hc⟩ hex

end Last

end FaceSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_transport", "exists_gluing_of_start", "exists_faceStab_image", "outQ_not_inward", "IsParallel"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
