import SFT.Invariance.FacePathColumns
import SFT.Invariance.FacePathRead
import SFT.Invariance.FacePathVanish
import SFT.Invariance.PathReadsFrom
import SFT.Invariance.ReadOrChart

/-!
# The split stabilization at a building of height two, and the readings near it

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* `FaceSetup.PathColumns`: the columns and the conditions along the path; `PathSections.nonempty_pathColumns`: they exist.
* **`FaceSetup.PathColumns.exists_start`**: at the start `x'` of the path, with the germ of the compatible charts, there are a split stabilization, related operators and Good for the two parts; if also the stabilization of the building is good, then for `q` near `0` the three stabilizations at `γ(q)` are good, and the
transports of all orientations have the same readings at `γ(q)` as at `x'`.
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
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]

variable [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {G γ Λ}

/-- Conditions for the part `b`. -/
theorem exists_good_part {hf : a.S.A.B.IsScFredholmSection a.F} {b : 𝒥} (Db : PathDb G γ Λ hf b) {m : ℕ} (j : Fin m → Fin Db.k) (hi : Injective (Db.phiSub (fun q => hybQ G γ Λ q b) j par0)) (ho : Surjective ((Db.op (fun q => hybQ G γ Λ q b) par0).1.coprod (Db.phiSub (fun q => hybQ G γ Λ q b) j par0))) :
    ∃ (k : ℕ) (π : (F.Xb b).Sp 0 →L[ℝ] (Fin k → ℝ)), (stabbQ hf par0 Db j π).Good (Db.op (fun q => hybQ G γ Λ q b) par0) :=
  Db.exists_good_sub (fun q => hybQ G γ Λ q b) j par0 hi ho

variable (s : PathSections G γ Λ) (hX : a.S.A.X.PObj.IsTame) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (h0 : F.CylHol) {bu bv : 𝒥} (hne : bu ≠ bv)
  (D : PathD G γ Λ hft.toIsScFredholmSection) (hD : D.S = s.S) {mu mv : ℕ} {Ku Kv : Type} [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [FiniteDimensional ℝ Ku] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv] [FiniteDimensional ℝ Kv]
  {Db : ∀ b, PathDb G γ Λ hft.toIsScFredholmSection b} (hDb : ∀ b, (Db b).S = s.Sb b) {j : Fin (mu + mv) → Fin D.k} {ju : Fin mu → Fin (Db bu).k} {jv : Fin mv → Fin (Db bv).k} {πu : (F.Xb bu).Sp 0 →L[ℝ] Ku} {πv : (F.Xb bv).Sp 0 →L[ℝ] Kv}

/-! ## 1. The section at the start -/

/-- The operator `T_q` is `(∂̄_J̃ + S_q)'`. -/
theorem op_mem (q : Icc (0 : Fin 1 → ℝ) 1) : (D.op (hysQ G γ Λ) q).1 ∈ (cpt G γ Λ q).linSet a.F := (cpt G γ Λ q).stabT_mem_linSet hft.toIsScFredholmSection (D.isStab.isScPlusSection q) (D.isStab.zero q) (hysQ G γ Λ q)

theorem opb_mem (q : Icc (0 : Fin 1 → ℝ) 1) (b : 𝒥) : ((Db b).op (fun q => hybQ G γ Λ q b) q).1 ∈ (cptb G γ Λ q b).linSet a.F := (cptb G γ Λ q b).stabT_mem_linSet hft.toIsScFredholmSection ((Db b).isStab.isScPlusSection q) ((Db b).isStab.zero q) (hybQ G γ Λ q b)

include ha h0 hD in
/-- The section `S_0` vanishes on the trivial cylinders near the start. -/
theorem vanishes_start : ∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ z : a.S.A.P ⁻¹' {(F.germ G Λ).pt w}, z.1 = Polyfold.pullbackSlice D.S (par0 : Icc (0 : Fin 1 → ℝ) 1) ((F.germ G Λ).pt w) → VanishesOnCyl (Forms.up _ (F.T.form _ z)) := by
  have h := s.eventually_vanishes_at ha hft.toIsScFredholmSection.isScSmooth.1 h0 (q := ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ)) (u₀ := 0) (par0 : Icc (0 : Fin 1 → ℝ) 1).2 (γ.u_zero (le_refl (0 : ℝ)))
  exact h.mono fun w hw z hz => hw z (hz.trans (congrArg (fun S' => Polyfold.pullbackSlice S' ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ) ((F.germ G Λ).pt w)) hD))

/-- A functional with the values of `-r` is `outAt`. -/
theorem outAt_eq_of {u₀ : F.X.Var 0} {hu : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} {hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀} {hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}
    {𝔥 : VarGerm a.S.A x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) (l : ↥(𝔥.point hys).T →L[ℝ] ℝ)
    (h : ∀ (t : ↥(𝔥.point hys).T) (p : F.X.Sp 0), HEq t.1 p → l t = F.outL p) : F.outAt G Λ e hys = l := by
  refine ContinuousLinearMap.ext fun t => ?_
  have e1 : (𝔥.point hys).c.φ.model.E 0 = F.X.Sp 0 := congrArg (fun c : StrongBundleChart a.S.A.X.PObj a.S.A.P => c.φ.model.E 0) (F.chart_eq_of_germ G Λ e)
  exact (F.outAt_apply G Λ e hys t (cast_heq e1 t.1).symm).trans (h t _ (cast_heq e1 t.1).symm).symm

theorem outQ_heq (q : Fin 1 → ℝ) (t : ↥(cpt G γ Λ q).T) (p : F.X.Sp 0) (hp : HEq t.1 p) : outQ G γ Λ q t = F.outL p := (outQ_apply q t).trans (congrArg F.outL (eq_of_heq hp))

section Out

attribute [local irreducible] ChartTriv.chart

variable (Λ) in
/-- **The form `-r` of the germ at `γ(q)`** is `outQ`. -/
theorem outAt_germQ (q : Fin 1 → ℝ) : F.outAt G Λ (F.toVarGerm_pathGerm G Λ γ hP ha hft.toIsScFredholmSection.isScSmooth.1 hΛ q (x' := ptL G γ Λ q) (xb' := ptbL G γ Λ q) rfl fun _ => rfl) (hysQ G γ Λ q) = outQ G γ Λ q :=
  outAt_eq_of (G := G) (Λ := Λ) (𝔥 := (pathGerm G Λ γ hP ha hft.toIsScFredholmSection.isScSmooth.1 hΛ q (x' := ptL G γ Λ q) (xb' := ptbL G γ Λ q) rfl fun _ => rfl).toVarGerm) (F.toVarGerm_pathGerm G Λ γ hP ha hft.toIsScFredholmSection.isScSmooth.1 hΛ q (x' := ptL G γ Λ q) (xb' := ptbL G γ Λ q) rfl fun _ => rfl) (hysQ G γ Λ q)
    (outQ G γ Λ q) (outQ_heq q)

end Out

section ReadOr

attribute [local irreducible] ChartTriv.chart

theorem ptOrient_eq_orAt (q : Icc (0 : Fin 1 → ℝ) 1) (o : (cpt G γ Λ q).Or a.F hft.toIsScFredholmSection) : ptOrient hft.toIsScFredholmSection (cpt G γ Λ q) o (op_mem hft D q) = D.orAt (hysQ G γ Λ) q o :=
  (D.orAt_apply hft (hysQ G γ Λ) q o (op_mem hft D q)).symm

theorem ptOrient_eq_orAtb (q : Icc (0 : Fin 1 → ℝ) 1) (b : 𝒥) (o : (cptb G γ Λ q b).Or a.F hft.toIsScFredholmSection) : ptOrient hft.toIsScFredholmSection (cptb G γ Λ q b) o (opb_mem hft (Db := Db) q b) = (Db b).orAt (fun q => hybQ G γ Λ q b) q o :=
  ((Db b).orAt_apply hft (fun q => hybQ G γ Λ q b) q o (opb_mem hft (Db := Db) q b)).symm

/-- The orientation at `T_q` is the one of `readOr`. -/
theorem readOr_eq_orAt (q : Icc (0 : Fin 1 → ℝ) 1) (o : Orx a.F hft.toIsScFredholmSection (a.S.A.X.PObj.levelVal 1 (ptL G γ Λ q)) (hysQ G γ Λ q)) :
    readOr hft.toIsScFredholmSection (hysQ G γ Λ q) o (op_mem hft D q) = D.orAt (hysQ G γ Λ) q (toChartOr hft.toIsScFredholmSection (hysQ G γ Λ q) F.T.chart F.T.isChart_chart (F.T.chart_source.symm.subset (pathPt_mem G γ Λ q)) o) :=
  (readOr_eq_toChartOr hft.toIsScFredholmSection (y := ptL G γ Λ q) (hysQ G γ Λ q) F.T.chart F.T.isChart_chart (F.T.chart_source.symm.subset (pathPt_mem G γ Λ q)) o (op_mem hft D q)).trans (ptOrient_eq_orAt hft D q _)

theorem readOr_eq_orAtb (q : Icc (0 : Fin 1 → ℝ) 1) (b : 𝒥) (o : Orx a.F hft.toIsScFredholmSection (a.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q b)) (hybQ G γ Λ q b)) :
    readOr hft.toIsScFredholmSection (hybQ G γ Λ q b) o (opb_mem hft (Db := Db) q b) = (Db b).orAt (fun q => hybQ G γ Λ q b) q (toChartOr hft.toIsScFredholmSection (hybQ G γ Λ q b) (F.Tb b).chart (F.Tb b).isChart_chart ((F.Tb b).chart_source.symm.subset (pathPtb_mem G γ Λ b q)) o) :=
  (readOr_eq_toChartOr hft.toIsScFredholmSection (y := ptbL G γ Λ q b) (hybQ G γ Λ q b) (F.Tb b).chart (F.Tb b).isChart_chart ((F.Tb b).chart_source.symm.subset (pathPtb_mem G γ Λ b q)) o (opb_mem hft (Db := Db) q b)).trans (ptOrient_eq_orAtb hft q b _)

end ReadOr

end FaceSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_good_part", "op_mem", "opb_mem", "vanishes_start", "outAt_eq_of", "outQ_heq", "outAt_germQ", "ptOrient_eq_orAt", "ptOrient_eq_orAtb", "readOr_eq_orAt", "readOr_eq_orAtb"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
