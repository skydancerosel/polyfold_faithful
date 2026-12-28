import SFT.Invariance.FacePathEquation
import SFT.Invariance.FacePathRead
import SFT.Invariance.FloorGermAssembly

/-!
# The equation at a germ with stabilizations, and stabilizations which go along the path

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.1; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* **`IsGluedFloors.exists_equation`**: the relation of two floors at a germ whose operators have stabilizations with Good for all three. The conditions on the variations and the coordinates at the face are found from the stabilizations.
* `FaceSetup.isScSmoothMap_smul`: a part of a path is a path.
* `FaceSetup.germ0`: the germ of the compatible charts at the start of the path.
* `FaceSetup.HasStart`: a split stabilization at the start of the path, with data near the start which have the same readings.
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
  [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-! ## 1. The equation at one point of the path -/

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]
  [∀ β : Building H 3 (δ.δ 0).δ, β.Partition]

omit [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]
  [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] in
/-- **The equation at a germ with stabilizations**: the relation of two floors, applied to operators which have stabilizations with Good for all three. The conditions on the variations and the coordinates, which are premises of `IsGluedFloors`, are found from the stabilizations. -/
theorem IsGluedFloors.exists_equation {Cls : Building H 3 (δ.δ 0).δ → Prop} {o : DecoOrientation hF bp} (hsm : IsGluedFloors par Cls o) {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} (cv : Cls v) (cu : Cls u) {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d')
    {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G} {bv bu : 𝒥} (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu)
    {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0)
    (hin : ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1)
    (hext : ∀ κ : ∀ b, ↥(𝔤.pointb hyb b).K, ∃ k, (ContinuousLinearMap.pi fun b => 𝔤.res hys hyb b) k = κ ∧ (ContinuousLinearMap.pi fun y => 𝔤.val hys y) k = 0)
    {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [CompleteSpace Lu] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv] [CompleteSpace Lv]
    {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} {Su : ↥(𝔤.pointb hyb bu).T →L[ℝ] ↥(𝔤.pointb hyb bu).K} {Sv : ↥(𝔤.pointb hyb bv).T →L[ℝ] ↥(𝔤.pointb hyb bv).K}
    {𝒮 : Stab ↥(𝔤.point hys).T ↥(𝔤.point hys).K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u : Stab ↥(𝔤.pointb hyb bu).T ↥(𝔤.pointb hyb bu).K Cu Lu} {𝒮v : Stab ↥(𝔤.pointb hyb bv).T ↥(𝔤.pointb hyb bv).K Cv Lv}
    (h : IsFaceStab 𝔤 hys hyb ρ bu bv S Su Sv 𝒮 𝒮u 𝒮v) {hS : S ∈ (𝔤.point hys).linSet R.F} {hSu : Su ∈ (𝔤.pointb hyb bu).linSet R.F} {hSv : Sv ∈ (𝔤.pointb hyb bv).linSet R.F}
    (g : 𝒮.Good (ptOpr hF.2 _ hS)) (gu : 𝒮u.Good (ptOpr hF.2 _ hSu)) (gv : 𝒮v.Good (ptOpr hF.2 _ hSv)) :
    ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
      e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
      ∃ (honto : 𝔤.Onto) (t : ↥(𝔤.point hys).T) (𝔉 : FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) t) (hc : (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥) (j m : ℕ), (-1 : ℚ) ^ m = faceSign M d d' par ∧ Even (j + (1 + Orientation.par (ptOpr hF.2 _ hSu) + m)) ∧
        IsFaceEquation (𝔉.a₂ hg.ne hg.all) (𝔉.g₂ hg.ne hg.all) (𝔉.isIso_opC hc) (readOr hF.2 hys (o x T e hys) hS) (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) hSu) (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) hSv) j := by
  have h3 := hsm hv hu cv cu M d d' hd T Tb 𝔤 hg
  have ho := h.onto_and_const hg.ne hg.all hρ g gu gv hext
  have ht := h.exists_eq_one g
  have h𝔉 := h.nonempty_faceBlock hF.2 hS hSu hSv hg.ne hg.all hext ho.1 hρ h0 ht.choose_spec
  have hc : (𝔤.blockData hys hyb ho.1 ρ hρ h0).constVec = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨w, ⟨w1, w2⟩, rfl⟩
    exact ho.2 w (fun b => congrFun w1 b) fun y => congrFun w2 y
  have hb := exists_family_of_two hg.ne hg.all (α := fun b => ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (fun b L => L ∈ (𝔤.pointb hyb b).linSet R.F) hSu hSv
  refine hb.elim fun Sb hb => ?_
  have e1 := hb.1
  have e2 := hb.2.1
  have hSb := hb.2.2
  subst e1 e2
  refine h3.elim fun fv h3 => h3.elim fun fu h3 => h3.elim fun e h3 => ?_
  have k := h3.2.2 hys hyb ho.1 ρ hρ h0 ht.choose h𝔉.some hc hin S hS Sb hSb (h.related rfl rfl hg.all ho.1 hρ h0)
  exact k.elim fun j k => k.elim fun m k => ⟨fv, fu, e, h3.1, h3.2.1, ho.1, ht.choose, h𝔉.some, hc, j, m, k.1, k.2.1, k.2.2⟩

namespace FaceSetup

variable {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} {G : F.GermDom U} {γ : F.X.OpenPath U} {ι : Type} [Fintype ι] {Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)}
  (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.B.IsScFredholmSection R.F) (hΛ : F.CylInj Λ)

omit [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]
  [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] in
/-- A part of a path, run through with constant speed, is a path. -/
theorem isScSmoothMap_smul {P : (Fin 1 → ℝ) → R.S.A.Obj} (h : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj P) (q : Fin 1 → ℝ) : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun t => P (t 0 • q) :=
  MPolyfold.IsScSmoothMap.comp h (isScSmoothMap_rn_rn_of_contDiff (σ := fun t : Fin 1 → ℝ => t 0 • q) ((contDiff_apply ℝ ℝ (0 : Fin 1)).smul contDiff_const))

section Start

attribute [local irreducible] ChartTriv.chart

variable (hX : R.S.A.X.PObj.IsTame) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)

variable (G γ) in
/-- The germ of the compatible charts at `x` itself, the start of the path. -/
def germ0 (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.B.IsScFredholmSection R.F) (hΛ : F.CylInj Λ) : PartGerm R.S.A R.F x F.xb fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι :=
  pathGerm G Λ γ hP ha hf.isScSmooth.1 hΛ 0 (pathPt_zero G γ Λ (le_refl (0 : ℝ))).symm fun b => (pathPtb_zero G γ Λ b (le_refl (0 : ℝ))).symm

variable (G γ) in
theorem toVarGerm_germ0 : (germ0 G γ hP ha hf hΛ).toVarGerm = F.germShift G Λ (γ.u_mem ((0 : Fin 1 → ℝ) 0)) (γ.u_smooth F.smooth_v₀ _) (pathPt_zero G γ Λ (le_refl (0 : ℝ))).symm fun b => (pathPtb_zero G γ Λ b (le_refl (0 : ℝ))).symm :=
  F.toVarGerm_pathGerm G Λ γ hP ha hf.isScSmooth.1 hΛ 0 _ _

variable (G γ) in
/-- **A stabilization at `x` which goes along the path**: at `x`, for the germ of the compatible charts, a split stabilization with related operators, for a section `S₀` whose forms are `0` on the trivial cylinders, with Good for the two parts; and if it is also Good for the building, then for `q` near `0` there are such data at `γ(q)`, with Good for all three, and the transport of each orientation has the same reading at `γ(q)` as at the start. -/
def HasStart (bu bv : 𝒥) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) : Prop :=
  ∃ (mu mv ku kv : ℕ) (S₀ : R.S.A.Obj → R.S.A.W) (hS₀ : R.S.A.B.IsScPlusSection S₀) (_ : ∀ z, R.S.A.P (S₀ z) = z) (hz₀ : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F S₀) (R.S.A.X.PObj.levelVal 1 x))
    (_ : ∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ a : R.S.A.P ⁻¹' {(F.germ G Λ).pt w}, a.1 = S₀ ((F.germ G Λ).pt w) → VanishesOnCyl (Forms.up _ (F.T.form _ a)))
    (Su : ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bu).T →L[ℝ] ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bu).K) (hSu : Su ∈ ((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bu).linSet R.F)
    (Sv : ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bv).T →L[ℝ] ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bv).K) (hSv : Sv ∈ ((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bv).linSet R.F)
    (𝒮 : Stab ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).point hys).T ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).point hys).K ((Fin mu → ℝ) × (Fin mv → ℝ)) (((Fin ku → ℝ) × (Fin kv → ℝ)) × ℝ))
    (𝒮u : Stab ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bu).T ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bu).K (Fin mu → ℝ) (Fin ku → ℝ))
    (𝒮v : Stab ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bv).T ↥((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).pointb hyb bv).K (Fin mv → ℝ) (Fin kv → ℝ))
    (_ : IsFaceStab (germ0 G γ hP ha hft.toIsScFredholmSection hΛ) hys hyb (F.outAt G Λ (toVarGerm_germ0 G γ hP ha hft.toIsScFredholmSection hΛ) hys) bu bv (((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).point hys).stabT hft.toIsScFredholmSection hS₀ hz₀) Su Sv 𝒮 𝒮u 𝒮v)
    (gu : 𝒮u.Good (ptOpr hft.toIsScFredholmSection _ hSu)) (gv : 𝒮v.Good (ptOpr hft.toIsScFredholmSection _ hSv)),
    ∀ g : 𝒮.Good (ptOpr hft.toIsScFredholmSection _ (((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).point hys).stabT_mem_linSet hft.toIsScFredholmSection hS₀ hz₀ hys)), ∀ᶠ q : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0,
      ∃ (S' : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).T →L[ℝ] ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).K) (hS' : S' ∈ ((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).linSet R.F)
        (Su' : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).T →L[ℝ] ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).K) (hSu' : Su' ∈ ((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).linSet R.F)
        (Sv' : ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).T →L[ℝ] ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).K) (hSv' : Sv' ∈ ((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).linSet R.F)
        (𝒮' : Stab ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).T ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).point (hysQ G γ Λ q)).K ((Fin mu → ℝ) × (Fin mv → ℝ)) (((Fin ku → ℝ) × (Fin kv → ℝ)) × ℝ))
        (𝒮u' : Stab ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).T ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bu).K (Fin mu → ℝ) (Fin ku → ℝ))
        (𝒮v' : Stab ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).T ↥((germQ G γ hP ha hft.toIsScFredholmSection hΛ q).pointb (hybQ G γ Λ q) bv).K (Fin mv → ℝ) (Fin kv → ℝ))
        (_ : IsFaceStab (germQ G γ hP ha hft.toIsScFredholmSection hΛ q) (hysQ G γ Λ q) (hybQ G γ Λ q) (outQ G γ Λ q) bu bv S' Su' Sv' 𝒮' 𝒮u' 𝒮v')
        (g' : 𝒮'.Good (ptOpr hft.toIsScFredholmSection _ hS')) (gu' : 𝒮u'.Good (ptOpr hft.toIsScFredholmSection _ hSu')) (gv' : 𝒮v'.Good (ptOpr hft.toIsScFredholmSection _ hSv')),
        (∀ (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun t => pathPt G γ Λ (t 0 • (q : Fin 1 → ℝ))) (h₀ : pathPt G γ Λ (pt1 0 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 x) (h₁ : pathPt G γ Λ (pt1 1 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (ptL G γ Λ q))
          (o : Orx R.F hft.toIsScFredholmSection (R.S.A.X.PObj.levelVal 1 x) hys),
          Stab.read g' (readOr hft.toIsScFredholmSection (hysQ G γ Λ q) ((orLocalTransport hX hbump hft hsec).transport (fun t => pathPt G γ Λ (t 0 • (q : Fin 1 → ℝ))) hγ h₀ h₁ hys (hysQ G γ Λ q) o) hS') =
            Stab.read g (readOr hft.toIsScFredholmSection hys o (((germ0 G γ hP ha hft.toIsScFredholmSection hΛ).point hys).stabT_mem_linSet hft.toIsScFredholmSection hS₀ hz₀ hys))) ∧
        (∀ (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun t => pathPtb G γ Λ bu (t 0 • (q : Fin 1 → ℝ))) (h₀ : pathPtb G γ Λ bu (pt1 0 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (F.xb bu)) (h₁ : pathPtb G γ Λ bu (pt1 1 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q bu))
          (o : Orx R.F hft.toIsScFredholmSection (R.S.A.X.PObj.levelVal 1 (F.xb bu)) (hyb bu)),
          Stab.read gu' (readOr hft.toIsScFredholmSection (hybQ G γ Λ q bu) ((orLocalTransport hX hbump hft hsec).transport (fun t => pathPtb G γ Λ bu (t 0 • (q : Fin 1 → ℝ))) hγ h₀ h₁ (hyb bu) (hybQ G γ Λ q bu) o) hSu') = Stab.read gu (readOr hft.toIsScFredholmSection (hyb bu) o hSu)) ∧
        ∀ (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj fun t => pathPtb G γ Λ bv (t 0 • (q : Fin 1 → ℝ))) (h₀ : pathPtb G γ Λ bv (pt1 0 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (F.xb bv)) (h₁ : pathPtb G γ Λ bv (pt1 1 0 • (q : Fin 1 → ℝ)) = R.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q bv))
          (o : Orx R.F hft.toIsScFredholmSection (R.S.A.X.PObj.levelVal 1 (F.xb bv)) (hyb bv)),
          Stab.read gv' (readOr hft.toIsScFredholmSection (hybQ G γ Λ q bv) ((orLocalTransport hX hbump hft hsec).transport (fun t => pathPtb G γ Λ bv (t 0 • (q : Fin 1 → ℝ))) hγ h₀ h₁ (hyb bv) (hybQ G γ Λ q bv) o) hSv') = Stab.read gv (readOr hft.toIsScFredholmSection (hyb bv) o hSv)

end Start

end FaceSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasStart", "germ0", "toVarGerm_germ0", "exists_equation"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
