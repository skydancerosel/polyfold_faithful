import SFT.Invariance.FaceStart
import SFT.Invariance.FacePathPackage

/-!
# Stabilizations which go along the path exist

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* `FaceSetup.isFaceStab_path`: the split stabilization at `γ(q)`, with the related operators.
* `FaceSetup.hasStart_of_columns`: `HasStart` from sections, columns and conditions along the path.
* **`FaceSetup.hasStart`**: `HasStart` holds for every system of compatible charts whose two parts are the floors, for all maps `Λ` which are injective on the values over the trivial cylinders and `0` on the forms which vanish there.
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

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]
  [∀ β : Building H 3 (δ.δ 0).δ, β.Partition]

namespace FaceSetup

variable {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} {G : F.GermDom U} {γ : F.X.OpenPath U} {ι : Type} [Fintype ι] {Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)}
  (hX : R.S.A.X.PObj.IsTame) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
  (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (h0 : F.CylHol) {bu bv : 𝒥} (hne : bu ≠ bv)
  (s : PathSections G γ Λ) (D : PathD G γ Λ hft.toIsScFredholmSection) (hD : D.S = s.S) {mu mv ku kv : ℕ}
  {Db : ∀ b, PathDb G γ Λ hft.toIsScFredholmSection b} (hDb : ∀ b, (Db b).S = s.Sb b) {j : Fin (mu + mv) → Fin D.k} {ju : Fin mu → Fin (Db bu).k} {jv : Fin mv → Fin (Db bv).k} {πu : (F.Xb bu).Sp 0 →L[ℝ] (Fin ku → ℝ)} {πv : (F.Xb bv).Sp 0 →L[ℝ] (Fin kv → ℝ)}
  {eu : Fin mu → (F.Xb bu).Fm 0} {ev : Fin mv → (F.Xb bv).Fm 0}
  (hu : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.castAdd mv) eu q ∧ ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.natAdd mu) ev q)
  (hu' : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ColsAt hft.toIsScFredholmSection (Db bu) ju eu q) (hv' : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ColsAt hft.toIsScFredholmSection (Db bv) jv ev q)

section Start

attribute [local irreducible] ChartTriv.chart

include s hV h0 hne hD hDb hu hu' hv' in
/-- **The split stabilization at `γ(q)`, with the related operators.** -/
theorem isFaceStab_path (q : Icc (0 : Fin 1 → ℝ) 1) : IsFaceStab (germQ G γ hP ha hft.toIsScFredholmSection hΛ q) (hysQ G γ Λ q) (hybQ G γ Λ q) (outQ G γ Λ q) bu bv (D.op (hysQ G γ Λ) q).1 ((Db bu).op (fun q => hybQ G γ Λ q bu) q).1 ((Db bv).op (fun q => hybQ G γ Λ q bv) q).1
    (stabQ hft.toIsScFredholmSection q D j πu πv) (stabbQ hft.toIsScFredholmSection q (Db bu) ju πu) (stabbQ hft.toIsScFredholmSection q (Db bv) jv πv) where
  split := isSplitStab_path G γ hP ha hft.toIsScFredholmSection hΛ q D hV hne j πu πv (hu q q.2).1 (hu q q.2).2 (hu' q q.2) (hv' q q.2)
  rel_u w := res_opQ G γ s hP ha hft.toIsScFredholmSection hΛ D hD hDb q w bu
  rel_v w := res_opQ G γ s hP ha hft.toIsScFredholmSection hΛ D hD hDb q w bv
  value := val_opQ G γ s hP ha hft.toIsScFredholmSection hΛ D hV h0 hD q

set_option maxHeartbeats 1000000 in
include s hV h0 hne hD hDb hu hu' hv' in
/-- `HasStart` from the columns and the conditions along the path. -/
theorem hasStart_of_columns (iu : Injective ((Db bu).phiSub (fun q => hybQ G γ Λ q bu) ju par0)) (su : Surjective (((Db bu).op (fun q => hybQ G γ Λ q bu) par0).1.coprod ((Db bu).phiSub (fun q => hybQ G γ Λ q bu) ju par0)))
    (iv : Injective ((Db bv).phiSub (fun q => hybQ G γ Λ q bv) jv par0)) (sv : Surjective (((Db bv).op (fun q => hybQ G γ Λ q bv) par0).1.coprod ((Db bv).phiSub (fun q => hybQ G γ Λ q bv) jv par0)))
    (gu : (stabbQ hft.toIsScFredholmSection par0 (Db bu) ju πu).Good ((Db bu).op (fun q => hybQ G γ Λ q bu) par0)) (gv : (stabbQ hft.toIsScFredholmSection par0 (Db bv) jv πv).Good ((Db bv).op (fun q => hybQ G γ Λ q bv) par0))
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) : HasStart G γ hP ha hΛ hX hbump hft hsec bu bv hys hyb := by
  have h := exists_start s hX hbump hft hsec hP ha hΛ hV h0 hne D hD hDb (hu _ (par0 : Icc (0 : Fin 1 → ℝ) 1).2).1 (hu _ (par0 : Icc (0 : Fin 1 → ℝ) 1).2).2 (hu' _ (par0 : Icc (0 : Fin 1 → ℝ) 1).2) (hv' _ (par0 : Icc (0 : Fin 1 → ℝ) 1).2) iu su iv sv gu gv
    (x' := x) (xb' := F.xb) (pathPt_zero G γ Λ (le_refl (0 : ℝ))).symm (fun b => (pathPtb_zero G γ Λ b (le_refl (0 : ℝ))).symm) hys hyb (𝔤' := germ0 G γ hP ha hft.toIsScFredholmSection hΛ) rfl (toVarGerm_germ0 G γ hP ha hft.toIsScFredholmSection hΛ)
  refine h.elim fun S₀ h => h.elim fun hS₀ h => h.elim fun hP₀ h => h.elim fun hz₀ h => h.elim fun hv₀ h => h.elim fun Su h => h.elim fun hSu h => h.elim fun Sv h => h.elim fun hSv h => h.elim fun 𝒮 h => h.elim fun 𝒮u h => h.elim fun 𝒮v h => h.elim fun gu' h => h.elim fun gv' h => ?_
  refine ⟨mu, mv, ku, kv, S₀, hS₀, hP₀, hz₀, hv₀, Su, hSu, Sv, hSv, 𝒮, 𝒮u, 𝒮v, h.1, gu', gv', fun g => (h.2 g).mono fun q hq => ?_⟩
  refine hq.elim fun g₁ hq => hq.elim fun gu₁ hq => hq.elim fun gv₁ hq => ?_
  refine ⟨(D.op (hysQ G γ Λ) q).1, op_mem hft D q, ((Db bu).op (fun q => hybQ G γ Λ q bu) q).1, opb_mem hft q bu, ((Db bv).op (fun q => hybQ G γ Λ q bv) q).1, opb_mem hft q bv, stabQ hft.toIsScFredholmSection q D j πu πv, stabbQ hft.toIsScFredholmSection q (Db bu) ju πu, stabbQ hft.toIsScFredholmSection q (Db bv) jv πv,
    isFaceStab_path hft hP ha hΛ hV h0 hne s D hD hDb hu hu' hv' q, g₁, gu₁, gv₁, ?_, ?_, ?_⟩
  · exact fun hγ h₀ h₁ o => (congrArg (Stab.read g₁) (readOr_eq_orAt hft D q _)).trans (hq.1 hγ h₀ h₁ o)
  · exact fun hγ h₀ h₁ o => (congrArg (Stab.read gu₁) (readOr_eq_orAtb hft q bu _)).trans (hq.2.1 hγ h₀ h₁ o)
  · exact fun hγ h₀ h₁ o => (congrArg (Stab.read gv₁) (readOr_eq_orAtb hft q bv _)).trans (hq.2.2 hγ h₀ h₁ o)

end Start

set_option maxHeartbeats 1000000 in
include hV h0 hne in
/-- **Stabilizations which go along the path exist**, for each path `γ` and each two parts `u ≠ v`. -/
theorem hasStart (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) : HasStart G γ hP ha hΛ hX hbump hft hsec bu bv hys hyb := by
  refine (nonempty_pathSections G γ Λ hbump hft.toIsScFredholmSection.isScSmooth).elim fun s => ?_
  choose Db hDb m j e he hc hi ho using fun b => s.exists_part_columns hX hbump hft hsec ha b
  refine (s.exists_big_columns hX hbump hft hsec ha bu bv (e bu) (e bv) (he bu) (he bv)).elim fun D h => h.2.elim fun jD hj => ?_
  refine (exists_good_part (Db bu) (j bu) (hi bu) (ho bu)).elim fun ku h1 => h1.elim fun πu gu => ?_
  refine (exists_good_part (Db bv) (j bv) (hi bv) (ho bv)).elim fun kv h2 => h2.elim fun πv gv => ?_
  exact hasStart_of_columns hX hbump hft hsec hP ha hΛ hV h0 hne s D h.1 hDb hj (hc bu) (hc bv) (hi bu) (ho bu) (hi bv) (ho bv) gu gv hys hyb

end FaceSetup

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["hasStart_of_columns", "isFaceStab_path"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
