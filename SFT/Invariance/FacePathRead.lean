import SFT.Invariance.FacePathStab
import SFT.Invariance.PathSameRead

/-!
# Equal readings of a building and of its floors along a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* **`FaceSetup.eventually_sameRead_path`**: if the stabilizations of the building and of the two parts are good at `γ(0)`, then also at `γ(q)` for `q` near `0`, and the transports of the orientations along the paths have the same readings as at `γ(0)`.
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

/-- The columns of a split stabilization are independent, if those of the two parts are. -/
theorem IsSplitStab.injective_c {V T K Z Cu Cv Ku Kv : Type*} {B : Type} [Fintype B] {X W : B → Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)] [AddCommGroup Z]
    [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [FiniteDimensional ℝ Ku] [CompleteSpace Ku]
    [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv] [FiniteDimensional ℝ Kv] [CompleteSpace Kv]
    {D : V → T} {Dp : V → ∀ b, X b} {np : K →L[ℝ] ∀ b, W b} {nz : K → Z} {ρ : T → ℝ} {u v : B} {𝒮 : Stab T K (Cu × Cv) ((Ku × Kv) × ℝ)} {𝒮u : Stab (X u) (W u) Cu Ku} {𝒮v : Stab (X v) (W v) Cv Kv}
    (h : IsSplitStab D Dp np nz ρ u v 𝒮 𝒮u 𝒮v) (iu : Injective 𝒮u.c) (iv : Injective 𝒮v.c) : Injective 𝒮.c := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have e : ∀ b, np (𝒮.c y) b = 0 := fun b => by rw [hy, map_zero]; rfl
  exact Prod.ext (iu (((h.col_u y).symm.trans (e u)).trans (map_zero _).symm)) (iv (((h.col_v y).symm.trans (e v)).trans (map_zero _).symm))

/-- The change of the coordinates of the columns does not change their independence. -/
theorem injective_of_mapC {T K C C' L : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [NormedAddCommGroup L] [NormedSpace ℝ L] {𝒮 : Stab T K C L} (U : C' ≃L[ℝ] C)
    (h : Injective (𝒮.mapC U).c) : Injective 𝒮.c := fun x y e => U.symm.injective (h ((congrArg 𝒮.c (U.apply_symm_apply x)).trans (e.trans (congrArg 𝒮.c (U.apply_symm_apply y)).symm)))

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]

variable [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {G γ Λ}

variable (hX : a.S.A.X.PObj.IsTame) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ)
  (D : PathD G γ Λ hft.toIsScFredholmSection) {bu bv : 𝒥} (hne : bu ≠ bv) {mu mv : ℕ} {Ku Kv : Type} [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [FiniteDimensional ℝ Ku] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv] [FiniteDimensional ℝ Kv]
  {Db : ∀ b, PathDb G γ Λ hft.toIsScFredholmSection b} {j : Fin (mu + mv) → Fin D.k} {ju : Fin mu → Fin (Db bu).k} {jv : Fin mv → Fin (Db bv).k} {πu : (F.Xb bu).Sp 0 →L[ℝ] Ku} {πv : (F.Xb bv).Sp 0 →L[ℝ] Kv}
  {eu : Fin mu → (F.Xb bu).Fm 0} {ev : Fin mv → (F.Xb bv).Fm 0}

set_option maxHeartbeats 1000000 in
include hP ha hΛ hV hne in
/-- The columns of the building are independent, if those of the parts are. -/
theorem injective_stabQ (q : Icc (0 : Fin 1 → ℝ) 1) (πu : (F.Xb bu).Sp 0 →L[ℝ] Ku) (πv : (F.Xb bv).Sp 0 →L[ℝ] Kv) (hu : ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.castAdd mv) eu q) (hv : ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.natAdd mu) ev q) (hu' : ColsAt hft.toIsScFredholmSection (Db bu) ju eu q) (hv' : ColsAt hft.toIsScFredholmSection (Db bv) jv ev q)
    (iu : Injective ((Db bu).phiSub (fun q => hybQ G γ Λ q bu) ju q)) (iv : Injective ((Db bv).phiSub (fun q => hybQ G γ Λ q bv) jv q)) : Injective (D.phiSub (hysQ G γ Λ) j q) :=
  injective_of_mapC (appendE mu mv) ((isSplitStab_path G γ hP ha hft.toIsScFredholmSection hΛ q D hV hne j πu πv hu hv hu' hv').injective_c iu iv)

set_option maxHeartbeats 1000000 in
include hP ha hΛ hV hne in
/-- **Equal readings for the building and for its two parts, near `q = 0`.** -/
theorem eventually_sameRead_path (hu : ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.castAdd mv) eu (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hv : ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.natAdd mu) ev (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hu' : ColsAt hft.toIsScFredholmSection (Db bu) ju eu (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hv' : ColsAt hft.toIsScFredholmSection (Db bv) jv ev (par0 : Icc (0 : Fin 1 → ℝ) 1))
    (iu : Injective ((Db bu).phiSub (fun q => hybQ G γ Λ q bu) ju par0)) (su : Surjective (((Db bu).op (fun q => hybQ G γ Λ q bu) par0).1.coprod ((Db bu).phiSub (fun q => hybQ G γ Λ q bu) ju par0)))
    (iv : Injective ((Db bv).phiSub (fun q => hybQ G γ Λ q bv) jv par0)) (sv : Surjective (((Db bv).op (fun q => hybQ G γ Λ q bv) par0).1.coprod ((Db bv).phiSub (fun q => hybQ G γ Λ q bv) jv par0)))
    (g : (stabQ hft.toIsScFredholmSection par0 D j πu πv).Good (D.op (hysQ G γ Λ) par0)) (gu : (stabbQ hft.toIsScFredholmSection par0 (Db bu) ju πu).Good ((Db bu).op (fun q => hybQ G γ Λ q bu) par0)) (gv : (stabbQ hft.toIsScFredholmSection par0 (Db bv) jv πv).Good ((Db bv).op (fun q => hybQ G γ Λ q bv) par0)) :
    ∀ᶠ q : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0, ∃ (g' : (stabQ hft.toIsScFredholmSection q D j πu πv).Good (D.op (hysQ G γ Λ) q)) (gu' : (stabbQ hft.toIsScFredholmSection q (Db bu) ju πu).Good ((Db bu).op (fun q => hybQ G γ Λ q bu) q)) (gv' : (stabbQ hft.toIsScFredholmSection q (Db bv) jv πv).Good ((Db bv).op (fun q => hybQ G γ Λ q bv) q)),
      D.SameRead hX hbump hft hsec (hysQ G γ Λ) q g g' ∧ (Db bu).SameRead hX hbump hft hsec (fun q => hybQ G γ Λ q bu) q gu gu' ∧ (Db bv).SameRead hX hbump hft hsec (fun q => hybQ G γ Λ q bv) q gv gv' := by
  have cb := fun b => continuousOn_univ.1 (isScSmoothMap_pathPtb G γ Λ b).continuousOn
  have eu1 := (Db bu).eventually_sameRead hX hbump hft hsec (fun q => hybQ G γ Λ q bu) (cb bu) ju iu su gu
  have ev1 := (Db bv).eventually_sameRead hX hbump hft hsec (fun q => hybQ G γ Λ q bv) (cb bv) jv iv sv gv
  have g0 := (Stab.good_mapC (appendE mu mv)).1 g
  have hs : Surjective ((D.op (hysQ G γ Λ) par0).1.coprod (D.phiSub (hysQ G γ Λ) j par0)) := g0.surj
  have e1 := D.eventually_sameRead_strong hX hbump hft hsec (hysQ G γ Λ) (continuousOn_univ.1 (isScSmoothMap_pathPt G γ Λ).continuousOn) j (injective_stabQ hft hP ha hΛ hV D hne par0 πu πv hu hv hu' hv' iu iv) hs (π := condAt G γ bu bv πu πv) (continuous_condAt G γ bu bv πu πv) g0
  filter_upwards [eu1, ev1, e1] with q ⟨gu', ru⟩ ⟨gv', rv⟩ ⟨g', r⟩
  exact ⟨(Stab.good_mapC (appendE mu mv)).2 g', gu', gv', r.mapC (appendE mu mv) g _, ru, rv⟩

end FaceSetup

end SFT
