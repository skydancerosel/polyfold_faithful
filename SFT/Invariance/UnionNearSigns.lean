import SFT.Invariance.UnionPathOps

/-!
# The signs of operators near an object with nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Sections 1.8 and 1.9.

* **`UnionSetup.eventually_opsAt`**: `L` and `L_k` are linearizations over `x` and over the parts, which restrict to each other, are onto, and whose kernels are mapped isomorphically onto `ℝᵐ`. For all small `t > 0` there are such linearizations over `g(u(t))` and its parts with the same signs.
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

universe u

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

section Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {m : ℕ}
variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- **Such operators exist for all small `t > 0`.** Compatible sections along the path, which have the given first order at the centre, give them as linearizations. -/
theorem UnionSetup.eventually_opsAt (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ)
    {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (γ : F.X.OpenPath U) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet)
    {L : Op R x} {Lb : ∀ k, Op R (F.xb k)} (hrel : (F.germ G).Related L Lb) (hL : ∃ S ∈ ((F.germ G).point hys).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).point hys) L S) (hLb : ∀ k, ∃ S ∈ ((F.germ G).pointb hyb k).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).pointb hyb k) (Lb k) S)
    (l1 : Surjective L) (l2 : Module.finrank ℝ (LinearMap.ker L) = m) (l3 : dMark R hΦ '' kerCarrier L = univ) (a1 : ∀ k, Surjective (Lb k)) (a2 : ∀ k, Module.finrank ℝ (LinearMap.ker (Lb k)) = m) (a3 : ∀ k, dMark R hΦ '' kerCarrier (Lb k) = univ)
    (e₀ : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (d₀ : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), UnionSetup.OpsAt (limDeco ha hX hF hft hsec hn hb) hΦ ha G γ L Lb e₀ d₀ t := by
  have hf := hft.toIsScFredholmSection
  have hs : IsSection R.S.A.P R.F := hf.isScSmooth.1
  obtain ⟨D⟩ := UnionSetup.nonempty_pathOps (admitsBumpFunctions_obj R) ha hf G γ hi hys hyb hrel hL hLb
  have hm : (0 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z0 : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice D.S 0)) (R.S.A.X.PObj.levelVal 1 x) := (congrArg (fun y => IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice D.S 0)) (R.S.A.X.PObj.levelVal 1 y)) D.zero).mp (D.z 0 hm)
  have z0b : ∀ k, IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice (D.Sb k) 0)) (R.S.A.X.PObj.levelVal 1 (F.xb k)) := fun k => (congrArg (fun y => IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice (D.Sb k) 0)) (R.S.A.X.PObj.levelVal 1 y)) (D.zerob k)).mp (D.zb k 0 hm)
  obtain ⟨p₀, r₀⟩ := D.start
  choose pb rb using D.startb
  have E := blockSignOf_limDeco_near ha hX hF hft hsec hn hb hΦ F.T (fun q => UnionSetup.pathLvl G γ (ptL (D.β (q 0)))) D.smooth (fun q => UnionSetup.pathPt_mem G γ _) (fun q => UnionSetup.pathPt_mem_smooth G γ _) D.S D.hS D.hq D.z (fun q => UnionSetup.ptAt ha hs G γ (D.β (q 0))) D.op D.reads D.zero F.T.mem (r₀ z0) (fun _ => rfl) e₀ l1 l2 l3
  have Eb := fun k => blockSignOf_limDeco_near ha hX hF hft hsec hn hb hΦ (F.Tb k) (fun q => UnionSetup.pathLvlb G γ k (ptL (D.β (q 0)))) (D.smoothb k) (fun q => UnionSetup.pathPtb_mem G γ k _) (fun q => UnionSetup.pathPtb_mem_smooth G γ k _) (D.Sb k) (D.hSb k) (D.hqb k) (D.zb k) (fun q => UnionSetup.ptbAt ha hs G γ (D.β (q 0)) k) (D.opb k) (D.readsb k) (D.zerob k) (F.Tb k).mem (rb k (z0b k)) (fun _ => rfl) (d₀ k) (a1 k) (a2 k) (a3 k)
  filter_upwards [tendsto_ptL.eventually E, tendsto_ptL.eventually (eventually_all.2 Eb), tendsto_ptL.eventually self_mem_nhdsWithin, D.near.filter_mono nhdsWithin_le_nhds] with t c1 c2 c3 c4
  have main : UnionSetup.OpsAt (limDeco ha hX hF hft hsec hn hb) hΦ ha G γ L Lb e₀ d₀ (D.β t) :=
by
    refine ⟨D.op (ptL t), fun k => D.opb k (ptL t), ?_, ?_, ?_, fun k => (c2 k).1, fun k => (c2 k).2.1, fun k => (c2 k).2.2.1, c1.2.2.2, fun k => (c2 k).2.2.2⟩
    · exact D.related (ptL t) c3
    · exact ⟨_, (UnionSetup.ptAt ha hs G γ (D.β t)).stabT_mem_linSet hf (D.hq (ptL t)) (D.z (ptL t) c3) (UnionSetup.pathPt_mem_smooth G γ _), D.reads (ptL t) c3⟩
    · exact fun k => ⟨_, (UnionSetup.ptbAt ha hs G γ (D.β t) k).stabT_mem_linSet hf (D.hqb k (ptL t)) (D.zb k (ptL t) c3) (UnionSetup.pathPtb_mem_smooth G γ k _), D.readsb k (ptL t) c3⟩
  exact (congrArg (UnionSetup.OpsAt (limDeco ha hX hF hft hsec hn hb) hΦ ha G γ L Lb e₀ d₀) c4).mp main

end Near

end SFT
