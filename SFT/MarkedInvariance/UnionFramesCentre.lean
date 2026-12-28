import SFT.Invariance.UnionCentreSign
import SFT.MarkedInvariance.NoCylNear
import SFT.MarkedInvariance.UnionFrameStep
import SFT.MarkedInvariance.UnionFramesOps

/-!
# The sign rule in frames at a union with nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15.2 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Sections 1.8 and 1.9.

* `UnionSetup.HasFrameSignCentre`: the sign rule in frames at the centre of a system of compatible charts, for given decorations of the parts.
* **`UnionSetup.exists_frame_sign_centre`**: the rule at the buildings without nodes gives the rule at buildings with nodes. A path in the germ of the variations opens the nodes; the four signs do not change for small `t`, and the automorphisms and the decorations are chosen before the operators and the frames.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

section Limit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {par : orbits H → ZMod 2}

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
variable (par) in
/-- **The sign rule in frames at the centre of a system of compatible charts**, for given decorations `D_k` of the parts: there are automorphisms `θ_k` of the parts and a decoration `e` of the building with the ends in the order `P₂ P₁`, `N₂ N₁` such that the rule holds for all linearizations which restrict to each other and are onto, and for all frames of their kernels which are restrictions of each other. -/
def UnionSetup.HasFrameSignCentre {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (o : DecoOrientation hF bp) {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (D : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) : Prop :=
    ∃ (θ : ∀ k, Building.Iso ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k))) ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) (e : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))),
      e.N.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (D 1).N.map ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (F.xb 1))).data.orbit ++ (D 0).N.map ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (F.xb 0))).data.orbit ∧
      e.P.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (D 1).P.map ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (F.xb 1))).data.orbit ++ (D 0).P.map ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (F.xb 0))).data.orbit ∧
      ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ k, Op R (F.xb k)), (F.germ G).Related L Lb →
        (∃ S ∈ ((F.germ G).point hys).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).point hys) L S) → (∀ k, ∃ S ∈ ((F.germ G).pointb hyb k).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).pointb hyb k) (Lb k) S) →
        Surjective L → (∀ k, Surjective (Lb k)) →
        ∀ {m q p : ℕ} {a : Fin m → R.S.A.X.PObj.tangentFiber x} {b : Fin q → R.S.A.X.PObj.tangentFiber x} {c : Fin p → R.S.A.X.PObj.tangentFiber x} {a' : ∀ k, Fin m → R.S.A.X.PObj.tangentFiber (F.xb k)} {b₁ : Fin q → R.S.A.X.PObj.tangentFiber (F.xb 1)} {c₀ : Fin p → R.S.A.X.PObj.tangentFiber (F.xb 0)},
          UnionFrames (F.germ G) L Lb a b c a' b₁ c₀ →
          decoFrameSign o x (F.T.move F.T.mem) e L (Fin.append (Fin.append a b) c) = faceSign (emptyMatching _ _) (D 0) (D 1) par * decoFrameSign o (F.xb 0) ((F.Tb 0).move (F.Tb 0).mem) ((D 0).map (θ 0)) (Lb 0) (Fin.append (a' 0) c₀) *
            decoFrameSign o (F.xb 1) ((F.Tb 1).move (F.Tb 1).mem) ((D 1).map (θ 1)) (Lb 1) (Fin.append (a' 1) b₁) * decoFrameSign o (F.xb 2) ((F.Tb 2).move (F.Tb 2).mem) ((D 2).map (θ 2)) (Lb 2) (a' 2)

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- **The sign rule in frames at the centre of a system of compatible charts, for a building with nodes.** The rule at the buildings without nodes gives the rule at the objects `g(u(t))`, `t > 0`; the automorphisms and the decorations are the same for infinitely many `t` which tend to `0`, and the signs do not change for small `t`. -/
theorem UnionSetup.exists_frame_sign_centre (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    (h : IsFrameUnionSetup par (fun β => β.IsSmoothFloor) (limDeco ha hX hF hft hsec hn hb))
    {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (hcov : range (F.e 0) ∪ range (F.e 1) = univ)
    (hcyl : ∀ z, ¬ (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z) (hN : ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (F.xb 2))).data.neg = ∅) (hP : ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (F.xb 2))).data.pos = ∅) (D : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) :
    UnionSetup.HasFrameSignCentre par (limDeco ha hX hF hft hsec hn hb) G D := by
  have hlaw := isLawful_limDeco (centreContinuous_all ha hX hF hft hsec hn hb)
  obtain ⟨γ⟩ := UnionSetup.nonempty_openPath G
  -- the buildings near the centre have no trivial cylinders
  let Good : ℝ → Prop := fun t => 0 < t ∧ ∀ z, ¬ (F.T.bld (UnionSetup.pathPt G γ (ptL t))).data.IsTrivialCyl z
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), Good t := by
    filter_upwards [self_mem_nhdsWithin, ((UnionSetup.tendsto_pathPt G γ).eventually (F.T.eventually_not_isTrivialCyl (F.bld_top _) hcyl)).filter_mono nhdsWithin_le_nhds] with t h3 h4
    exact ⟨h3, h4⟩
  choose D' hD using fun (t : {t // Good t}) k => (F.Tb k).exists_par (R.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ k (ptL t.1))) (D k)
  have H := fun t : {t // Good t} => h.exists_at ha hlaw F G hi hcov (γ.u_mem t.1) (γ.u_smooth F.smooth_center t.1) (γ.var_u t.1) (x' := UnionSetup.pathLvl G γ (ptL t.1)) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL t.1)) (fun _ => rfl)
    (UnionSetup.pathPt_mem G γ _) (fun k => UnionSetup.pathPtb_mem G γ k _) (UnionSetup.pathPt_mem_smooth G γ _) (fun k => UnionSetup.pathPtb_mem_smooth G γ k _) (UnionSetup.isSmoothFloor_pathPt G γ t.2.1) t.2.2
    (ChartTriv.par_ends_empty (hD t 2) hN hP).1 (ChartTriv.par_ends_empty (hD t 2) hN hP).2 (D' t)
  choose θ e hoN hoP hsgn using H
  let l : Filter {t // Good t} := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hl : l.NeBot := NeBot.comap_of_range_mem inferInstance (by filter_upwards [hgood] with t ht using ⟨⟨t, ht⟩, rfl⟩)
  obtain ⟨e₀, θ₀, ⟨s, hs⟩, hfq⟩ := ChartTriv.exists_frequent (l := l) F.T (R.S.A.X.PObj.levelVal 1 x) F.Tb (yb := fun k => R.S.A.X.PObj.levelVal 1 (F.xb k)) F.centredb e θ D D' hD
  have ob := fun k => (hD s k).orbits
  refine ⟨θ₀, e₀, hs.orbits.1.symm.trans ((hoN s).trans (congrArg₂ _ (ob 1).1 (ob 0).1)), hs.orbits.2.symm.trans ((hoP s).trans (congrArg₂ _ (ob 1).2 (ob 0).2)), fun hys hyb L Lb hrel hL hLb l1 a1 m q p a b c a' b₁ c₀ hfr => ?_⟩
  have ev := UnionSetup.eventually_framesAt ha hX hF hft hsec hn hb G hi γ hys hyb hrel hL hLb l1 a1 e₀ (fun k => (D k).map (θ₀ k)) hfr
  obtain ⟨t, ⟨t1, t2⟩, L', Lb', r1, r2, r3, r4, r5, A, B, C, A', B₁, C₀, r6, r7, s0, s1, s2⟩ := (hfq.and_eventually (ev.comap Subtype.val)).exists
  have main := hsgn t L' Lb' r1 r2 r3 r4 r5 r6
  have o0 := (hD t 0).orbits
  have o1 := (hD t 1).orbits
  have sf := faceSign_empty_congr (par := par) (d := D 0) (d' := D 1) (e := D' t 0) (e' := D' t 1) o0.2 o1.1
  have sk0 : decoFrameSign (limDeco ha hX hF hft hsec hn hb) (UnionSetup.pathLvlb G γ 0 (ptL t.1)) ((F.Tb 0).move (UnionSetup.pathPtb_mem G γ 0 (ptL t.1))) ((D' t 0).map (θ t 0)) (Lb' 0) (Fin.append (A' 0) C₀) = decoFrameSign (limDeco ha hX hF hft hsec hn hb) (F.xb 0) ((F.Tb 0).move (F.Tb 0).mem) ((D 0).map (θ₀ 0)) (Lb 0) (Fin.append (a' 0) c₀) := by
    obtain ⟨d', hd'⟩ := (F.Tb 0).exists_par (R.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ 0 (ptL t.1))) ((D 0).map (θ₀ 0))
    exact (hlaw.decoFrameSign_eqv (x := UnionSetup.pathLvlb G γ 0 (ptL t.1)) (UnionSetup.pathPtb_mem_smooth G γ 0 (ptL t.1)) (T := (F.Tb 0).move (UnionSetup.pathPtb_mem G γ 0 (ptL t.1))) (t2 0 d' hd') (Lb' 0) _).trans (s0 d' hd')
  have sk1 : decoFrameSign (limDeco ha hX hF hft hsec hn hb) (UnionSetup.pathLvlb G γ 1 (ptL t.1)) ((F.Tb 1).move (UnionSetup.pathPtb_mem G γ 1 (ptL t.1))) ((D' t 1).map (θ t 1)) (Lb' 1) (Fin.append (A' 1) B₁) = decoFrameSign (limDeco ha hX hF hft hsec hn hb) (F.xb 1) ((F.Tb 1).move (F.Tb 1).mem) ((D 1).map (θ₀ 1)) (Lb 1) (Fin.append (a' 1) b₁) := by
    obtain ⟨d', hd'⟩ := (F.Tb 1).exists_par (R.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ 1 (ptL t.1))) ((D 1).map (θ₀ 1))
    exact (hlaw.decoFrameSign_eqv (x := UnionSetup.pathLvlb G γ 1 (ptL t.1)) (UnionSetup.pathPtb_mem_smooth G γ 1 (ptL t.1)) (T := (F.Tb 1).move (UnionSetup.pathPtb_mem G γ 1 (ptL t.1))) (t2 1 d' hd') (Lb' 1) _).trans (s1 d' hd')
  have sk2 : decoFrameSign (limDeco ha hX hF hft hsec hn hb) (UnionSetup.pathLvlb G γ 2 (ptL t.1)) ((F.Tb 2).move (UnionSetup.pathPtb_mem G γ 2 (ptL t.1))) ((D' t 2).map (θ t 2)) (Lb' 2) (A' 2) = decoFrameSign (limDeco ha hX hF hft hsec hn hb) (F.xb 2) ((F.Tb 2).move (F.Tb 2).mem) ((D 2).map (θ₀ 2)) (Lb 2) (a' 2) := by
    obtain ⟨d', hd'⟩ := (F.Tb 2).exists_par (R.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ 2 (ptL t.1))) ((D 2).map (θ₀ 2))
    exact (hlaw.decoFrameSign_eqv (x := UnionSetup.pathLvlb G γ 2 (ptL t.1)) (UnionSetup.pathPtb_mem_smooth G γ 2 (ptL t.1)) (T := (F.Tb 2).move (UnionSetup.pathPtb_mem G γ 2 (ptL t.1))) (t2 2 d' hd') (Lb' 2) _).trans (s2 d' hd')
  obtain ⟨e', he'⟩ := F.T.exists_par (R.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvl G γ (ptL t.1))) e₀
  have s3 := (hlaw.decoFrameSign_eqv (x := UnionSetup.pathLvl G γ (ptL t.1)) (UnionSetup.pathPt_mem_smooth G γ (ptL t.1)) (T := F.T.move (UnionSetup.pathPt_mem G γ (ptL t.1))) (t1 e' he') L' _).trans (r7 e' he')
  refine s3.symm.trans (main.trans ?_)
  rw [sf, sk0, sk1, sk2]

end Limit

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasFrameSignCentre", "exists_frame_sign_centre"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
