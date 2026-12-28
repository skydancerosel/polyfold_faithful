import SFT.Invariance.FacePathStart
import SFT.Invariance.FacePathEquation

/-!
# The split stabilization at the start of the path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* **`FaceSetup.exists_start`**: at the start `x'` of the path, with the germ of the compatible charts, there are a section `S₀`, a split stabilization, operators of the parts which are related to `(∂̄_J̃ + S₀)'(x')`, and Good for the two parts. If the stabilization of the building is also good, then for `q` near `0` the three stabilizations
at `γ(q)` are good, and the transports of all orientations have the same readings at `γ(q)` as at `x'`.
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

variable (s : PathSections G γ Λ) (hX : a.S.A.X.PObj.IsTame) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (h0 : F.CylHol) {bu bv : 𝒥} (hne : bu ≠ bv)
  (D : PathD G γ Λ hft.toIsScFredholmSection) (hD : D.S = s.S) {mu mv : ℕ} {Ku Kv : Type} [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [FiniteDimensional ℝ Ku] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv] [FiniteDimensional ℝ Kv]
  {Db : ∀ b, PathDb G γ Λ hft.toIsScFredholmSection b} (hDb : ∀ b, (Db b).S = s.Sb b) {j : Fin (mu + mv) → Fin D.k} {ju : Fin mu → Fin (Db bu).k} {jv : Fin mv → Fin (Db bv).k} {πu : (F.Xb bu).Sp 0 →L[ℝ] Ku} {πv : (F.Xb bv).Sp 0 →L[ℝ] Kv}
  {eu : Fin mu → (F.Xb bu).Fm 0} {ev : Fin mv → (F.Xb bv).Fm 0}

/-- The functional `-r` depends only on the germ, and not on the point of the variations. -/
theorem outAt_congr {u₀ u₁ : F.X.Var 0} {hu₀ : u₀ ∈ U} {hu₁ : u₁ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {h₁ : u₁ ∈ F.X.Var.smooth} {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} {hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀} {hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}
    {hx₁ : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₁} {hxb₁ : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₁} {𝔥 : VarGerm a.S.A x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu₀ h₀ hx hxb) (e₁ : 𝔥 = F.germShift G Λ hu₁ h₁ hx₁ hxb₁)
    (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) : F.outAt G Λ e hys = F.outAt G Λ e₁ hys :=
  outAt_eq_of e hys _ fun t _ hp => F.outAt_apply G Λ e₁ hys t hp

section Start

attribute [local irreducible] ChartTriv.chart

set_option maxHeartbeats 400000 in
include s hne hV h0 hD hDb in
/-- **The split stabilization at the start `x'` of the path, and the readings near it.** -/
theorem exists_start (hu : ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.castAdd mv) eu (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hv : ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.natAdd mu) ev (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hu' : ColsAt hft.toIsScFredholmSection (Db bu) ju eu (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hv' : ColsAt hft.toIsScFredholmSection (Db bv) jv ev (par0 : Icc (0 : Fin 1 → ℝ) 1))
    (iu : Injective ((Db bu).phiSub (fun q => hybQ G γ Λ q bu) ju par0)) (su : Surjective (((Db bu).op (fun q => hybQ G γ Λ q bu) par0).1.coprod ((Db bu).phiSub (fun q => hybQ G γ Λ q bu) ju par0)))
    (iv : Injective ((Db bv).phiSub (fun q => hybQ G γ Λ q bv) jv par0)) (sv : Surjective (((Db bv).op (fun q => hybQ G γ Λ q bv) par0).1.coprod ((Db bv).phiSub (fun q => hybQ G γ Λ q bv) jv par0)))
    (gu : (stabbQ hft.toIsScFredholmSection par0 (Db bu) ju πu).Good ((Db bu).op (fun q => hybQ G γ Λ q bu) par0)) (gv : (stabbQ hft.toIsScFredholmSection par0 (Db bv) jv πv).Good ((Db bv).op (fun q => hybQ G γ Λ q bv) par0))
    {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = pathPt G γ Λ ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ)) (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = pathPtb G γ Λ b ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ))
    (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) ∈ a.S.A.X.PObj.smoothSet)
    {𝔤' : PartGerm a.S.A a.F x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (h𝔤 : 𝔤' = pathGerm G Λ γ hP ha hft.toIsScFredholmSection.isScSmooth.1 hΛ ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ) hx hxb)
    {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {hx₀ : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀} {hxb₀ : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀} (e : 𝔤'.toVarGerm = F.germShift G Λ hu₀ h₀ hx₀ hxb₀) :
    ∃ (S₀ : a.S.A.Obj → a.S.A.W) (hS₀ : a.S.A.B.IsScPlusSection S₀) (_ : ∀ z, a.S.A.P (S₀ z) = z) (hz₀ : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F S₀) (a.S.A.X.PObj.levelVal 1 x')) (_ : ∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ z : a.S.A.P ⁻¹' {(F.germ G Λ).pt w}, z.1 = S₀ ((F.germ G Λ).pt w) → VanishesOnCyl (Forms.up _ (F.T.form _ z)))
      (Su' : ↥(𝔤'.pointb hyb bu).T →L[ℝ] ↥(𝔤'.pointb hyb bu).K) (hSu' : Su' ∈ (𝔤'.pointb hyb bu).linSet a.F) (Sv' : ↥(𝔤'.pointb hyb bv).T →L[ℝ] ↥(𝔤'.pointb hyb bv).K) (hSv' : Sv' ∈ (𝔤'.pointb hyb bv).linSet a.F)
      (𝒮 : Stab ↥(𝔤'.point hys).T ↥(𝔤'.point hys).K ((Fin mu → ℝ) × (Fin mv → ℝ)) ((Ku × Kv) × ℝ)) (𝒮u : Stab ↥(𝔤'.pointb hyb bu).T ↥(𝔤'.pointb hyb bu).K (Fin mu → ℝ) Ku) (𝒮v : Stab ↥(𝔤'.pointb hyb bv).T ↥(𝔤'.pointb hyb bv).K (Fin mv → ℝ) Kv)
      (gu' : 𝒮u.Good (ptOpr hft.toIsScFredholmSection (𝔤'.pointb hyb bu) hSu')) (gv' : 𝒮v.Good (ptOpr hft.toIsScFredholmSection (𝔤'.pointb hyb bv) hSv')),
      IsFaceStab 𝔤' hys hyb (F.outAt G Λ e hys) bu bv ((𝔤'.point hys).stabT hft.toIsScFredholmSection hS₀ hz₀) Su' Sv' 𝒮 𝒮u 𝒮v ∧
      ∀ g' : 𝒮.Good (ptOpr hft.toIsScFredholmSection (𝔤'.point hys) ((𝔤'.point hys).stabT_mem_linSet hft.toIsScFredholmSection hS₀ hz₀ hys)), ∀ᶠ q : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0,
        ∃ (g₁ : (stabQ hft.toIsScFredholmSection q D j πu πv).Good (D.op (hysQ G γ Λ) q)) (gu₁ : (stabbQ hft.toIsScFredholmSection q (Db bu) ju πu).Good ((Db bu).op (fun q => hybQ G γ Λ q bu) q)) (gv₁ : (stabbQ hft.toIsScFredholmSection q (Db bv) jv πv).Good ((Db bv).op (fun q => hybQ G γ Λ q bv) q)),
          D.ReadsFrom hX hbump hft hsec (hysQ G γ Λ) q hys (fun o => Stab.read g' (readOr hft.toIsScFredholmSection hys o ((𝔤'.point hys).stabT_mem_linSet hft.toIsScFredholmSection hS₀ hz₀ hys))) g₁ ∧
          (Db bu).ReadsFrom hX hbump hft hsec (fun q => hybQ G γ Λ q bu) q (hyb bu) (fun o => Stab.read gu' (readOr hft.toIsScFredholmSection (hyb bu) o hSu')) gu₁ ∧
          (Db bv).ReadsFrom hX hbump hft hsec (fun q => hybQ G γ Λ q bv) q (hyb bv) (fun o => Stab.read gv' (readOr hft.toIsScFredholmSection (hyb bv) o hSv')) gv₁ := by
  subst h𝔤
  have ex : x' = ptL G γ Λ (par0 : Icc (0 : Fin 1 → ℝ) 1) := a.S.A.X.PObj.levelVal_injective 1 (show a.S.A.X.PObj.levelVal 1 x' = a.S.A.X.PObj.levelVal 1 (ptL G γ Λ (par0 : Icc (0 : Fin 1 → ℝ) 1)) from hx)
  have exb : xb' = ptbL G γ Λ (par0 : Icc (0 : Fin 1 → ℝ) 1) := funext fun b => a.S.A.X.PObj.levelVal_injective 1 (show a.S.A.X.PObj.levelVal 1 (xb' b) = a.S.A.X.PObj.levelVal 1 (ptbL G γ Λ (par0 : Icc (0 : Fin 1 → ℝ) 1) b) from hxb b)
  subst ex
  subst exb
  have r1 := res_opQ G γ s hP ha hft.toIsScFredholmSection hΛ D hD hDb (par0 : Icc (0 : Fin 1 → ℝ) 1)
  have r2 := isSplitStab_path G γ hP ha hft.toIsScFredholmSection hΛ (par0 : Icc (0 : Fin 1 → ℝ) 1) D hV hne j πu πv hu hv hu' hv'
  have r3 := outAt_germQ (G := G) (γ := γ) Λ hft hP ha hΛ ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ)
  have r4 := vanishes_start s hft ha h0 D hD
  refine ⟨Polyfold.pullbackSlice D.S (par0 : Icc (0 : Fin 1 → ℝ) 1), D.isStab.isScPlusSection par0, (D.isStab.isScPlusSection par0).1, D.isStab.zero par0, r4, ?_⟩
  refine ⟨((Db bu).op (fun q => hybQ G γ Λ q bu) par0).1, opb_mem hft par0 bu, ?_⟩
  refine ⟨((Db bv).op (fun q => hybQ G γ Λ q bv) par0).1, opb_mem hft par0 bv, ?_⟩
  refine ⟨stabQ hft.toIsScFredholmSection par0 D j πu πv, stabbQ hft.toIsScFredholmSection par0 (Db bu) ju πu, stabbQ hft.toIsScFredholmSection par0 (Db bv) jv πv, ?_⟩
  refine ⟨gu, gv, ⟨?_, fun w => r1 w bu, fun w => r1 w bv, val_opQ G γ s hP ha hft.toIsScFredholmSection hΛ D hV h0 hD (par0 : Icc (0 : Fin 1 → ℝ) 1)⟩, ?_⟩
  · have r5 : F.outAt G Λ e hys = outQ G γ Λ ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ) := (outAt_congr e (F.toVarGerm_pathGerm G Λ γ hP ha hft.toIsScFredholmSection.isScSmooth.1 hΛ _ _ _) hys).trans r3
    exact ⟨r2.col_u, r2.col_v, r2.col_z, r2.cond, fun t => (r2.out t).trans (DFunLike.congr_fun r5 t).symm⟩
  · intro g'
    have r6 := eventually_sameRead_path hX hbump hft hsec hP ha hΛ hV D hne hu hv hu' hv' iu su iv sv g' gu gv
    refine r6.mono fun q h => h.elim fun g₁ h => h.elim fun gu₁ h => h.elim fun gv₁ h => ⟨g₁, gu₁, gv₁, ?_, ?_, ?_⟩
    · exact h.1.readsFrom fun o => congrArg (Stab.read g') (readOr_eq_orAt hft D par0 o)
    · exact h.2.1.readsFrom fun o => congrArg (Stab.read gu) (readOr_eq_orAtb hft par0 bu o)
    · exact h.2.2.readsFrom fun o => congrArg (Stab.read gv) (readOr_eq_orAtb hft par0 bv o)

end Start

end FaceSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_start", "outAt_congr"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
