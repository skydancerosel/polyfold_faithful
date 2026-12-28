import SFT.Invariance.UnionPathOps
import SFT.MarkedInvariance.UnionFramesConds
import SFT.MarkedInvariance.UnionFramesNear

/-!
# Frames of the kernels near an object with nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Sections 1.8 and 1.9.

* `UnionSetup.FramesAt`: operators and frames of their kernels at the object `g(u(t))` and at its parts, which are restrictions of each other and have the signs of given frames at the centre.
* **`UnionSetup.eventually_framesAt`**: `L` and `L_k` are linearizations over `x` and over the parts, which restrict to each other and are onto, with frames of the kernels which restrict to each other. For all small `t > 0` there are such linearizations and frames over `g(u(t))` and its parts with the same signs.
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

section Ker

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1}

/-- The kernel of a linearization has finite dimension. -/
theorem finiteDimensional_ker_op {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} (h : ∃ S ∈ p.linSet f, Polyfold.SBLocalization.Reads p L S) : FiniteDimensional ℝ (LinearMap.ker L) := by
  obtain ⟨S, hS, hr⟩ := h
  obtain ⟨κ, -⟩ := hr.exists_kerEquiv
  have hfin : FiniteDimensional ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) := (ptOpr hf p hS).2.finite_ker
  exact κ.symm.finiteDimensional

/-- Independent tangent vectors have independent coordinates. -/
theorem linearIndependent_fiberCoord {φ : MChart A.Obj} (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) {k : ℕ} {v : Fin k → A.X.PObj.tangentFiber x} (hv : LinearIndependent ℝ v) : LinearIndependent ℝ fun i => fiberCoord hφ hx (v i) :=
  hv.map' (fiberCoord hφ hx) (LinearMap.ker_eq_bot.2 (MPolyfold.fiberCoord_injective hφ hx))

end Ker

section Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q}

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **Operators and frames at the object `g(u(t))` and at its parts near given operators `L`, `L_k` and frames**: they are related, the operators are onto, the frames are restrictions of each other, and their signs are those of the given frames, for decorations which belong to `e₀` and `d_k`. -/
def UnionSetup.FramesAt {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (o : DecoOrientation hF bp) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U)
    (L : Op R x) (Lb : ∀ k, Op R (F.xb k)) (e₀ : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (d₀ : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) {m q p : ℕ}
    (a : Fin m → R.S.A.X.PObj.tangentFiber x) (b : Fin q → R.S.A.X.PObj.tangentFiber x) (c : Fin p → R.S.A.X.PObj.tangentFiber x) (a' : ∀ k, Fin m → R.S.A.X.PObj.tangentFiber (F.xb k)) (b₁ : Fin q → R.S.A.X.PObj.tangentFiber (F.xb 1)) (c₀ : Fin p → R.S.A.X.PObj.tangentFiber (F.xb 0)) (t : ℝ) : Prop :=
  ∃ (L' : Op R (UnionSetup.pathLvl G γ (ptL t))) (Lb' : ∀ k, Op R (UnionSetup.pathLvlb G γ k (ptL t))), (UnionSetup.germAt ha hF.2.isScSmooth.1 G γ t).toVarGerm.Related L' Lb' ∧
    (∃ S ∈ ((UnionSetup.germAt ha hF.2.isScSmooth.1 G γ t).point (UnionSetup.pathPt_mem_smooth G γ (ptL t))).linSet R.F, Polyfold.SBLocalization.Reads ((UnionSetup.germAt ha hF.2.isScSmooth.1 G γ t).point (UnionSetup.pathPt_mem_smooth G γ (ptL t))) L' S) ∧
    (∀ k, ∃ S ∈ ((UnionSetup.germAt ha hF.2.isScSmooth.1 G γ t).pointb (fun k => UnionSetup.pathPtb_mem_smooth G γ k (ptL t)) k).linSet R.F, Polyfold.SBLocalization.Reads ((UnionSetup.germAt ha hF.2.isScSmooth.1 G γ t).pointb (fun k => UnionSetup.pathPtb_mem_smooth G γ k (ptL t)) k) (Lb' k) S) ∧
    Surjective L' ∧ (∀ k, Surjective (Lb' k)) ∧
    ∃ (A : Fin m → R.S.A.X.PObj.tangentFiber (UnionSetup.pathLvl G γ (ptL t))) (B : Fin q → R.S.A.X.PObj.tangentFiber (UnionSetup.pathLvl G γ (ptL t))) (C : Fin p → R.S.A.X.PObj.tangentFiber (UnionSetup.pathLvl G γ (ptL t))) (A' : ∀ k, Fin m → R.S.A.X.PObj.tangentFiber (UnionSetup.pathLvlb G γ k (ptL t))) (B₁ : Fin q → R.S.A.X.PObj.tangentFiber (UnionSetup.pathLvlb G γ 1 (ptL t))) (C₀ : Fin p → R.S.A.X.PObj.tangentFiber (UnionSetup.pathLvlb G γ 0 (ptL t))),
      UnionFrames (UnionSetup.germAt ha hF.2.isScSmooth.1 G γ t).toVarGerm L' Lb' A B C A' B₁ C₀ ∧
      (∀ e', F.T.Par e₀ e' → decoFrameSign o (UnionSetup.pathLvl G γ (ptL t)) (F.T.move (UnionSetup.pathPt_mem G γ (ptL t))) e' L' (Fin.append (Fin.append A B) C) = decoFrameSign o x (F.T.move F.T.mem) e₀ L (Fin.append (Fin.append a b) c)) ∧
      (∀ d', (F.Tb 0).Par (d₀ 0) d' → decoFrameSign o (UnionSetup.pathLvlb G γ 0 (ptL t)) ((F.Tb 0).move (UnionSetup.pathPtb_mem G γ 0 (ptL t))) d' (Lb' 0) (Fin.append (A' 0) C₀) = decoFrameSign o (F.xb 0) ((F.Tb 0).move (F.Tb 0).mem) (d₀ 0) (Lb 0) (Fin.append (a' 0) c₀)) ∧
      (∀ d', (F.Tb 1).Par (d₀ 1) d' → decoFrameSign o (UnionSetup.pathLvlb G γ 1 (ptL t)) ((F.Tb 1).move (UnionSetup.pathPtb_mem G γ 1 (ptL t))) d' (Lb' 1) (Fin.append (A' 1) B₁) = decoFrameSign o (F.xb 1) ((F.Tb 1).move (F.Tb 1).mem) (d₀ 1) (Lb 1) (Fin.append (a' 1) b₁)) ∧
      ∀ d', (F.Tb 2).Par (d₀ 2) d' → decoFrameSign o (UnionSetup.pathLvlb G γ 2 (ptL t)) ((F.Tb 2).move (UnionSetup.pathPtb_mem G γ 2 (ptL t))) d' (Lb' 2) (A' 2) = decoFrameSign o (F.xb 2) ((F.Tb 2).move (F.Tb 2).mem) (d₀ 2) (Lb 2) (a' 2)

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

set_option maxHeartbeats 6400000 in
-- the types of the operators in the charts are large
/-- **Such operators and frames exist for all small `t > 0`.** Linear conditions on the restrictions to the parts determine the frames near the given ones. -/
theorem UnionSetup.eventually_framesAt (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (γ : F.X.OpenPath U) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet)
    {L : Op R x} {Lb : ∀ k, Op R (F.xb k)} (hrel : (F.germ G).Related L Lb) (hL : ∃ S ∈ ((F.germ G).point hys).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).point hys) L S) (hLb : ∀ k, ∃ S ∈ ((F.germ G).pointb hyb k).linSet R.F, Polyfold.SBLocalization.Reads ((F.germ G).pointb hyb k) (Lb k) S)
    (l1 : Surjective L) (a1 : ∀ k, Surjective (Lb k)) (e₀ : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (d₀ : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) {m q p : ℕ}
    {a : Fin m → R.S.A.X.PObj.tangentFiber x} {b : Fin q → R.S.A.X.PObj.tangentFiber x} {c : Fin p → R.S.A.X.PObj.tangentFiber x} {a' : ∀ k, Fin m → R.S.A.X.PObj.tangentFiber (F.xb k)} {b₁ : Fin q → R.S.A.X.PObj.tangentFiber (F.xb 1)} {c₀ : Fin p → R.S.A.X.PObj.tangentFiber (F.xb 0)}
    (hfr : UnionFrames (F.germ G) L Lb a b c a' b₁ c₀) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), UnionSetup.FramesAt (limDeco ha hX hF hft hsec hn hb) ha G γ L Lb e₀ d₀ a b c a' b₁ c₀ t := by
  have hf := hft.toIsScFredholmSection
  have hs : IsSection R.S.A.P R.F := hf.isScSmooth.1
  obtain ⟨D⟩ := UnionSetup.nonempty_pathOps (admitsBumpFunctions_obj R) ha hf G γ hi hys hyb hrel hL hLb
  have hm : (0 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z0 : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice D.S 0)) (R.S.A.X.PObj.levelVal 1 x) := (congrArg (fun y => IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice D.S 0)) (R.S.A.X.PObj.levelVal 1 y)) D.zero).mp (D.z 0 hm)
  have z0b : ∀ k, IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice (D.Sb k) 0)) (R.S.A.X.PObj.levelVal 1 (F.xb k)) := fun k => (congrArg (fun y => IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F (Polyfold.pullbackSlice (D.Sb k) 0)) (R.S.A.X.PObj.levelVal 1 y)) (D.zerob k)).mp (D.zb k 0 hm)
  obtain ⟨p₀, r₀⟩ := D.start
  choose pb rb using D.startb
  -- the linear conditions at the centre
  choose σ hσ using fun k => F.exists_sig k
  obtain ⟨l, hl⟩ := SFT.exists_coords (linearIndependent_fiberCoord ((F.germ G).cb 2).isChart ((F.germ G).memb 2) hfr.indep₂)
  obtain ⟨μ₁, m1a, m1b⟩ := SFT.exists_coords_right (append_map (fun v => fiberCoord ((F.germ G).cb 1).isChart ((F.germ G).memb 1) v) (a' 1) b₁ ▸ linearIndependent_fiberCoord ((F.germ G).cb 1).isChart ((F.germ G).memb 1) hfr.indep₁)
  obtain ⟨μ₀, m0a, m0c⟩ := SFT.exists_coords_right (append_map (fun v => fiberCoord ((F.germ G).cb 0).isChart ((F.germ G).memb 0) v) (a' 0) c₀ ▸ linearIndependent_fiberCoord ((F.germ G).cb 0).isChart ((F.germ G).memb 0) hfr.indep₀)
  -- the path of variations on the level 1, stopped near the centre
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := γ.exists_stop F.smooth_center (UnionSetup.isOpen_restDom G (σ := σ)) (UnionSetup.zero_mem_restDom G)
  let γ' : F.X.OpenPath (UnionSetup.restDom σ G) := γ.reparam b1 b2 b3 b4
  have hsm := (γ'.isScSmooth_u F.smooth_center).isSc1.isSc0
  let y : (Fin 1 → ℝ) → F.X.Var 1 := fun s => levelMap (E := rnSc 1) (F := F.X.Var) (fun s : Fin 1 → ℝ => γ'.u (s 0)) 1 s
  have hy : Continuous y := continuousOn_univ.1 ((hsm.continuousOn 1).mono fun _ _ => mem_univ _)
  have yb : ∀ s, F.X.Var.toBase 1 (y s) = γ'.u (s 0) := fun s => hsm.toBase_levelMap (m := 1) (x := s) (mem_univ _)
  have y0 : y 0 = 0 := F.X.Var.toBase_injective 1 ((yb 0).trans ((γ'.u_zero le_rfl).trans (map_zero _).symm))
  have ym : ∀ s, F.X.Var.toBase 1 (y s) ∈ UnionSetup.restDom σ G := fun s => (yb s).symm ▸ γ'.u_mem _
  -- the values of the frames at the centre
  have V := hfr.values (UnionSetup.condsFit_centre G hσ hi.symm l μ₁ μ₀) hl m1a m1b m0a m0c
  have fin := finiteDimensional_ker_op hf hL
  have finb := fun k => finiteDimensional_ker_op hf (hLb k)
  have za : ∀ i, L (Fin.append (Fin.append a b) c i) = 0 := forall_triple (fun i => by rw [Fin.append_left, Fin.append_left]; exact hfr.ker_a i) (fun i => by rw [Fin.append_left, Fin.append_right]; exact hfr.ker_b i) fun i => by rw [Fin.append_right]; exact hfr.ker_c i
  have kr : ∀ {α β}, (F.germ G).IsRestr α β → L α = 0 → ∀ k, Lb k (β k) = 0 := fun {α β} ⟨w, e, eb⟩ h k => by
    have h1 := hrel w α e k (β k) (eb k)
    rw [h, map_zero, map_zero] at h1
    exact ((F.germ G).cb k).fiberLin_injective ((F.germ G).memb k) (h1.symm.trans (map_zero _).symm)
  have za' : ∀ k i, Lb k (a' k i) = 0 := fun k i => kr (hfr.restr_a i) (hfr.ker_a i) k
  have zb1 : ∀ i, Lb 1 (Fin.append (a' 1) b₁ i) = 0 := fun i => Fin.addCases (fun i => by rw [Fin.append_left]; exact za' 1 i) (fun i => by rw [Fin.append_right]; obtain ⟨β, r, -, r1, -⟩ := hfr.restr_b i; exact r1 ▸ kr r (hfr.ker_b i) 1) i
  have zc0 : ∀ i, Lb 0 (Fin.append (a' 0) c₀ i) = 0 := fun i => Fin.addCases (fun i => by rw [Fin.append_left]; exact za' 0 i) (fun i => by rw [Fin.append_right]; obtain ⟨β, r, r0, -, -⟩ := hfr.restr_c i; exact r0 ▸ kr r (hfr.ker_c i) 0) i
  have I := isoOnKer_of_frame za hfr.card (finrank_three m q p).symm V.1 (linearIndependent_stdThree m q p)
  have I0 := isoOnKer_of_frame zc0 hfr.card₀ (finrank_two m p).symm V.2.1 (linearIndependent_stdTwo m p)
  have I1 := isoOnKer_of_frame zb1 hfr.card₁ (finrank_two m q).symm V.2.2 (linearIndependent_stdTwo m q)
  have I2 := isoOnKer_of_frame (f := (ContinuousLinearMap.toLinearMap l) ∘ₗ fiberCoord ((F.germ G).cb 2).isChart ((F.germ G).memb 2)) (za' 2) hfr.card₂ (finrank_fin_fun ℝ).symm hl (linearIndependent_single m)
  have ia := LinearIndependent.of_comp _ (((funext V.1 : _ ∘ Fin.append (Fin.append a b) c = _)).symm ▸ linearIndependent_stdThree m q p)
  -- the conditions along the path
  have c0 := fun v => UnionSetup.continuous_frameCond G hy (fun s => (ym s).1) l μ₁ μ₀ v
  have cb0 := fun v => UnionSetup.continuous_frameCondb G hy ym l 0 μ₀ v
  have cb1 := fun v => UnionSetup.continuous_frameCondb G hy ym l 1 μ₁ v
  have EE := decoFrameSign_limDeco_near ha hX hF hft hsec hn hb F.T (fun q => UnionSetup.pathLvl G γ (ptL (D.β (q 0)))) D.smooth (fun q => UnionSetup.pathPt_mem G γ _) (fun q => UnionSetup.pathPt_mem_smooth G γ _) D.S D.hS D.hq D.z (fun q => UnionSetup.ptAt ha hs G γ (D.β (q 0))) D.op D.reads D.zero F.T.mem (r₀ z0) (fun _ => rfl) e₀
    (π := fun s => UnionSetup.frameCond G l μ₁ μ₀ (y s)) c0 l1 I.1 (by rw [y0]; exact I.2)
  have E0 := decoFrameSign_limDeco_near ha hX hF hft hsec hn hb (F.Tb 0) (fun q => UnionSetup.pathLvlb G γ 0 (ptL (D.β (q 0)))) (D.smoothb 0) (fun q => UnionSetup.pathPtb_mem G γ 0 _) (fun q => UnionSetup.pathPtb_mem_smooth G γ 0 _) (D.Sb 0) (D.hSb 0) (D.hqb 0) (D.zb 0) (fun q => UnionSetup.ptbAt ha hs G γ (D.β (q 0)) 0) (D.opb 0) (D.readsb 0) (D.zerob 0) (F.Tb 0).mem (rb 0 (z0b 0)) (fun _ => rfl) (d₀ 0)
    (π := fun s => UnionSetup.frameCondb σ G l 0 μ₀ (y s)) cb0 (a1 0) I0.1 (by rw [y0]; exact I0.2)
  have E1 := decoFrameSign_limDeco_near ha hX hF hft hsec hn hb (F.Tb 1) (fun q => UnionSetup.pathLvlb G γ 1 (ptL (D.β (q 0)))) (D.smoothb 1) (fun q => UnionSetup.pathPtb_mem G γ 1 _) (fun q => UnionSetup.pathPtb_mem_smooth G γ 1 _) (D.Sb 1) (D.hSb 1) (D.hqb 1) (D.zb 1) (fun q => UnionSetup.ptbAt ha hs G γ (D.β (q 0)) 1) (D.opb 1) (D.readsb 1) (D.zerob 1) (F.Tb 1).mem (rb 1 (z0b 1)) (fun _ => rfl) (d₀ 1)
    (π := fun s => UnionSetup.frameCondb σ G l 1 μ₁ (y s)) cb1 (a1 1) I1.1 (by rw [y0]; exact I1.2)
  have E2 := decoFrameSign_limDeco_near ha hX hF hft hsec hn hb (F.Tb 2) (fun q => UnionSetup.pathLvlb G γ 2 (ptL (D.β (q 0)))) (D.smoothb 2) (fun q => UnionSetup.pathPtb_mem G γ 2 _) (fun q => UnionSetup.pathPtb_mem_smooth G γ 2 _) (D.Sb 2) (D.hSb 2) (D.hqb 2) (D.zb 2) (fun q => UnionSetup.ptbAt ha hs G γ (D.β (q 0)) 2) (D.opb 2) (D.readsb 2) (D.zerob 2) (F.Tb 2).mem (rb 2 (z0b 2)) (fun _ => rfl) (d₀ 2)
    (π := fun _ => l) (fun _ => continuous_const) (a1 2) I2.1 I2.2
  filter_upwards [tendsto_ptL.eventually EE, tendsto_ptL.eventually E0, tendsto_ptL.eventually E1, tendsto_ptL.eventually E2, tendsto_ptL.eventually self_mem_nhdsWithin, D.near.filter_mono nhdsWithin_le_nhds, b5.filter_mono nhdsWithin_le_nhds] with t c1 k0 k1 k2 c3 c4 c5
  have ht : F.X.Var.toBase 1 (y (ptL t)) = γ.u (D.β t) := (yb (ptL t)).trans (congrArg γ.u (c5.trans c4.symm))
  have hres : γ.u (D.β t) ∈ UnionSetup.restDom σ G := ht ▸ ym (ptL t)
  have hrel' := D.related (ptL t) c3
  have rd : ∃ S ∈ (UnionSetup.ptAt ha hs G γ (D.β t)).linSet R.F, Polyfold.SBLocalization.Reads (UnionSetup.ptAt ha hs G γ (D.β t)) (D.op (ptL t)) S := ⟨_, (UnionSetup.ptAt ha hs G γ (D.β t)).stabT_mem_linSet hf (D.hq (ptL t)) (D.z (ptL t) c3) (UnionSetup.pathPt_mem_smooth G γ _), D.reads (ptL t) c3⟩
  have fin' := finiteDimensional_ker_op hf rd
  obtain ⟨A, B, C, A', B₁, C₀, hfr', v, v0, v1, v2, n0, n1, n2⟩ := exists_unionFrames
    (UnionSetup.condsFit_shift G hσ hi.symm l μ₁ μ₀ ha hs (γ.u_mem (D.β t)) (γ.u_smooth F.smooth_center (D.β t)) (x' := UnionSetup.pathLvl G γ (ptL (D.β t))) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL (D.β t))) (fun _ => rfl) ht hres)
    (exists_restr_ker (UnionSetup.germAt ha hs G γ (D.β t)) (UnionSetup.exists_variation_shift G ha hs (γ.u_mem _) (γ.u_smooth F.smooth_center _) (γ.var_u _) rfl fun _ => rfl) hrel') ⟨c1.2.1, c1.2.2.1⟩ ⟨k0.2.1, k0.2.2.1⟩ ⟨k1.2.1, k1.2.2.1⟩ ⟨k2.2.1, k2.2.2.1⟩
  have za2 : ∀ i, D.op (ptL t) (Fin.append (Fin.append A B) C i) = 0 := forall_triple (fun i => by rw [Fin.append_left, Fin.append_left]; exact hfr'.ker_a i) (fun i => by rw [Fin.append_left, Fin.append_right]; exact hfr'.ker_b i) fun i => by rw [Fin.append_right]; exact hfr'.ker_c i
  have main : UnionSetup.FramesAt (limDeco ha hX hF hft hsec hn hb) ha G γ L Lb e₀ d₀ a b c a' b₁ c₀ (D.β t) := by
    refine ⟨D.op (ptL t), fun k => D.opb k (ptL t), hrel', rd, fun k => ⟨_, (UnionSetup.ptbAt ha hs G γ (D.β t) k).stabT_mem_linSet hf (D.hqb k (ptL t)) (D.zb k (ptL t) c3) (UnionSetup.pathPtb_mem_smooth G γ k _), D.readsb k (ptL t) c3⟩, c1.1, fun k => ?_, A, B, C, A', B₁, C₀, hfr', ?_, ?_, ?_, ?_⟩
    · fin_cases k
      exacts [k0.1, k1.1, k2.1]
    · exact fun e' he' => c1.2.2.2 e' he' _ _ (finrank_three m q p).symm za za2 ia fun i => (v i).trans ((V.1 i).symm.trans (by rw [y0]; rfl))
    · exact fun e' he' => k0.2.2.2 e' he' _ _ (finrank_two m p).symm zc0 n0 hfr.indep₀ fun i => (v0 i).trans ((V.2.1 i).symm.trans (by rw [y0]; rfl))
    · exact fun e' he' => k1.2.2.2 e' he' _ _ (finrank_two m q).symm zb1 n1 hfr.indep₁ fun i => (v1 i).trans ((V.2.2 i).symm.trans (by rw [y0]; rfl))
    · exact fun e' he' => k2.2.2.2 e' he' _ _ (finrank_fin_fun ℝ).symm (za' 2) n2 hfr.indep₂ fun i => (v2 i).trans (hl i).symm
  exact (congrArg (UnionSetup.FramesAt (limDeco ha hX hF hft hsec hn hb) ha G γ L Lb e₀ d₀ a b c a' b₁ c₀) c4).mp main

end Near

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["FramesAt", "eventually_framesAt"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
