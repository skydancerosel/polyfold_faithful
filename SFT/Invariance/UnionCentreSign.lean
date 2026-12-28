import SFT.Invariance.UnionNearSigns
import SFT.Invariance.SphereFamilies

/-!
# The sign of a union with nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15.2 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Sections 1.8 and 1.9.

* `UnionSetup.HasSignCentre`: the sign formula at the centre of a system of compatible charts, for given decorations of the parts.
* **`UnionSetup.exists_sign_centre`**: the sign rule at the buildings without nodes gives the formula at buildings with nodes. A path in the germ of the variations opens the nodes; the four signs do not change for small `t`, and the automorphisms and the decorations are chosen before the operators.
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

section Path

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

theorem UnionSetup.smooth_v₀ {x : a.S.A.X.PObj.Level 1} (F : UnionSetup a x (Fin 3)) : F.X.v₀ ∈ (ZSp δ F.X.hB F.X.N).smooth := F.smooth_center

/-- There is a path of variations which opens the nodes. -/
theorem UnionSetup.nonempty_openPath {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) : Nonempty (F.X.OpenPath U) := ChartData.nonempty_openPath F.smooth_v₀ G.isOpen G.zero_mem

/-- The objects of the path tend to the centre. -/
theorem UnionSetup.tendsto_pathPt {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) : Tendsto (fun t : ℝ => UnionSetup.pathPt G γ (ptL t)) (𝓝 0) (𝓝 (a.S.A.X.PObj.levelVal 1 x)) := by
  have h1 : Continuous fun t : ℝ => UnionSetup.pathPt G γ (ptL t) := (continuousOn_univ.1 (UnionSetup.isScSmoothMap_pathPt G γ).continuousOn).comp (continuous_pi fun _ : Fin 1 => continuous_id)
  have h2 := h1.tendsto 0
  rwa [UnionSetup.pathPt_zero G γ (q := ptL 0) le_rfl] at h2

end Path

section Limit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {m : ℕ} {par : orbits H → ZMod 2}

/-- If a building has no punctures, then neither have the buildings over the other objects of the chart, for objects with decorations which belong together. -/
theorem ChartTriv.par_ends_empty {x₀ y y' : R.S.A.Obj} {T : ChartTriv R x₀} {d : Deco bp (T.bld y)} {d' : Deco bp (T.bld y')} (h : ChartTriv.Par (bp := bp) T d d') (hN : (T.bld y).data.neg = ∅) (hP : (T.bld y).data.pos = ∅) : (T.bld y').data.neg = ∅ ∧ (T.bld y').data.pos = ∅ := by
  have h1 : d.N = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => notMem_empty z (hN.subset ((d.memN z).1 hz))
  have h2 : d.P = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => notMem_empty z (hP.subset ((d.memP z).1 hz))
  have h3 : d'.N = [] := List.map_eq_nil_iff.1 ((ChartTriv.Par.orbits h).1.trans (by rw [h1]; rfl))
  have h4 : d'.P = [] := List.map_eq_nil_iff.1 ((ChartTriv.Par.orbits h).2.trans (by rw [h2]; rfl))
  exact ⟨eq_empty_of_forall_notMem fun z hz => List.not_mem_nil (h3 ▸ (d'.memN z).2 hz), eq_empty_of_forall_notMem fun z hz => List.not_mem_nil (h4 ▸ (d'.memP z).2 hz)⟩

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
variable (par) in
/-- **The sign formula at the centre of a system of compatible charts**, for given decorations `D_k` of the parts: there are automorphisms `θ_k` of the parts and a decoration `e` of the building with the ends in the order `P₂ P₁`, `N₂ N₁` such that the formula holds for all linearizations which restrict to each other. -/
def UnionSetup.HasSignCentre {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (o : DecoOrientation hF bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (D : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) : Prop :=
    ∃ (θ : ∀ k, Building.Iso ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k))) ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) (e : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))),
      e.N.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (D 1).N.map ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (F.xb 1))).data.orbit ++ (D 0).N.map ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (F.xb 0))).data.orbit ∧
      e.P.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (D 1).P.map ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (F.xb 1))).data.orbit ++ (D 0).P.map ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (F.xb 0))).data.orbit ∧
      ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ k, Op R (F.xb k)), (F.germ G).Related L Lb →
        (∃ S ∈ ((F.germ G).point hys).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).point hys) L S) → (∀ k, ∃ S ∈ ((F.germ G).pointb hyb k).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).pointb hyb k) (Lb k) S) →
        (Surjective L ∧ Module.finrank ℝ (LinearMap.ker L) = m ∧ dMark R hΦ '' kerCarrier L = univ) → (∀ k, Surjective (Lb k)) → (∀ k, Module.finrank ℝ (LinearMap.ker (Lb k)) = m) → (∀ k, dMark R hΦ '' kerCarrier (Lb k) = univ) →
          blockSignOf hΦ o x (F.T.move F.T.mem) e L = faceSign (emptyMatching _ _) (D 0) (D 1) par * blockSignOf hΦ o (F.xb 0) ((F.Tb 0).move (F.Tb 0).mem) ((D 0).map (θ 0)) (Lb 0) *
            blockSignOf hΦ o (F.xb 1) ((F.Tb 1).move (F.Tb 1).mem) ((D 1).map (θ 1)) (Lb 1) * blockSignOf hΦ o (F.xb 2) ((F.Tb 2).move (F.Tb 2).mem) ((D 2).map (θ 2)) (Lb 2)

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- **The sign of a union at the centre of a system of compatible charts, for a building with nodes.** The rule at the buildings without nodes gives the rule at the objects `g(u(t))`, `t > 0`; the automorphisms and the decorations are the same for infinitely many `t` which tend to `0`, and the signs do not change for small `t`. -/
theorem UnionSetup.exists_sign_centre (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ)
    (h : IsBlockUnionSetup par hΦ (fun β => β.IsSmoothFloor ∧ β.IsMarked) (limDeco ha hX hF hft hsec hn hb))
    {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (hcov : range (F.e 0) ∪ range (F.e 1) = univ)
    (hmk : (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).IsMarked) (hN : ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (F.xb 2))).data.neg = ∅) (hP : ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (F.xb 2))).data.pos = ∅) (D : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) :
    UnionSetup.HasSignCentre par (limDeco ha hX hF hft hsec hn hb) hΦ G D := by
  have hlaw := isLawful_limDeco (centreContinuous_all ha hX hF hft hsec hn hb)
  obtain ⟨γ⟩ := UnionSetup.nonempty_openPath G
  -- the buildings near the centre have a marked sphere
  let Good : ℝ → Prop := fun t => 0 < t ∧ (F.T.bld (UnionSetup.pathPt G γ (ptL t))).IsMarked
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), Good t := by
    filter_upwards [self_mem_nhdsWithin, ((UnionSetup.tendsto_pathPt G γ).eventually (eventually_isMarked_bld F.T)).filter_mono nhdsWithin_le_nhds] with t h3 h4
    exact ⟨h3, h4.2 hmk⟩
  choose D' hD using fun (t : {t // Good t}) k => (F.Tb k).exists_par (R.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ k (ptL t.1))) (D k)
  have H := fun t : {t // Good t} => h.exists_at ha hlaw F G hi hcov (γ.u_mem t.1) (γ.u_smooth F.smooth_center t.1) (γ.var_u t.1) (x' := UnionSetup.pathLvl G γ (ptL t.1)) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL t.1)) (fun _ => rfl)
    (UnionSetup.pathPt_mem G γ _) (fun k => UnionSetup.pathPtb_mem G γ k _) (UnionSetup.pathPt_mem_smooth G γ _) (fun k => UnionSetup.pathPtb_mem_smooth G γ k _) ⟨UnionSetup.isSmoothFloor_pathPt G γ t.2.1, t.2.2⟩ (t.2.2.not_isTrivialCyl le_rfl (δ.δ 0).pos (F.bld_top _))
    (ChartTriv.par_ends_empty (hD t 2) hN hP).1 (ChartTriv.par_ends_empty (hD t 2) hN hP).2 (D' t)
  choose θ e hoN hoP hsgn using H
  let l : Filter {t // Good t} := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hl : l.NeBot := NeBot.comap_of_range_mem inferInstance (by filter_upwards [hgood] with t ht using ⟨⟨t, ht⟩, rfl⟩)
  obtain ⟨e₀, θ₀, ⟨s, hs⟩, hfr⟩ := ChartTriv.exists_frequent (l := l) F.T (R.S.A.X.PObj.levelVal 1 x) F.Tb (yb := fun k => R.S.A.X.PObj.levelVal 1 (F.xb k)) F.centredb e θ D D' hD
  have ob := fun k => (hD s k).orbits
  refine ⟨θ₀, e₀, hs.orbits.1.symm.trans ((hoN s).trans (congrArg₂ _ (ob 1).1 (ob 0).1)), hs.orbits.2.symm.trans ((hoP s).trans (congrArg₂ _ (ob 1).2 (ob 0).2)), fun hys hyb L Lb hrel hL hLb hker a1 a2 a3 => ?_⟩
  have ev := UnionSetup.eventually_opsAt ha hX hF hft hsec hn hb hΦ G hi γ hys hyb hrel hL hLb hker.1 hker.2.1 hker.2.2 a1 a2 a3 e₀ fun k => (D k).map (θ₀ k)
  obtain ⟨t, ⟨t1, t2⟩, L', Lb', r1, r2, r3, r4, r5, r6, r7, r8⟩ := (hfr.and_eventually (ev.comap Subtype.val)).exists
  have main := hsgn t L' Lb' r1 r2 r3 r4 r5 r6
  have o0 := (hD t 0).orbits
  have o1 := (hD t 1).orbits
  have sf := faceSign_empty_congr (par := par) (d := D 0) (d' := D 1) (e := D' t 0) (e' := D' t 1) o0.2 o1.1
  have sk : ∀ k, blockSignOf hΦ (limDeco ha hX hF hft hsec hn hb) (UnionSetup.pathLvlb G γ k (ptL t.1)) ((F.Tb k).move (UnionSetup.pathPtb_mem G γ k (ptL t.1))) ((D' t k).map (θ t k)) (Lb' k) = blockSignOf hΦ (limDeco ha hX hF hft hsec hn hb) (F.xb k) ((F.Tb k).move (F.Tb k).mem) ((D k).map (θ₀ k)) (Lb k) := fun k => by
    obtain ⟨d', hd'⟩ := (F.Tb k).exists_par (R.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ k (ptL t.1))) ((D k).map (θ₀ k))
    exact (hlaw.blockSignOf_eqv hΦ (x := UnionSetup.pathLvlb G γ k (ptL t.1)) (UnionSetup.pathPtb_mem_smooth G γ k (ptL t.1)) (T := (F.Tb k).move (UnionSetup.pathPtb_mem G γ k (ptL t.1))) (t2 k d' hd') (Lb' k)).trans (r8 k d' hd')
  obtain ⟨e', he'⟩ := F.T.exists_par (R.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvl G γ (ptL t.1))) e₀
  have s0 := (hlaw.blockSignOf_eqv hΦ (x := UnionSetup.pathLvl G γ (ptL t.1)) (UnionSetup.pathPt_mem_smooth G γ (ptL t.1)) (T := F.T.move (UnionSetup.pathPt_mem G γ (ptL t.1))) (t1 e' he') L').trans (r7 e' he')
  refine s0.symm.trans (main.trans ?_)
  rw [sf, sk 0, sk 1, sk 2]

end Limit

end SFT
