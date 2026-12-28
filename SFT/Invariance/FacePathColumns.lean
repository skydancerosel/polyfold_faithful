import SFT.Invariance.FacePathStab
import SFT.Invariance.FibreColumnsAppend

/-!
# The choice of the columns along a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* `FaceSetup.PathSections.exists_part_columns`: for each part, data along the path with independent columns at the parameter `0`.
* **`FaceSetup.PathSections.exists_big_columns`**: data for the building whose first columns are those of the two parts, extended by `0`.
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

variable (s : PathSections G γ Λ) (hX : a.S.A.X.PObj.IsTame) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃)
include s hX hbump hsec ha

namespace PathSections

omit s hX hbump hsec ha in
/-- The columns of the part, in the notation of `ColsAt`. -/
theorem part_columns_of (b : 𝒥) (Db : PathDb G γ Λ hft.toIsScFredholmSection b) {m : ℕ} (j : Fin m → Fin Db.k) (e : Fin m → (F.Xb b).Fm 0) (he : ∀ i, e i ∈ (F.Xb b).Fm.smooth)
    (hc : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ i, (F.Tb b).chart.principal (Polyfold.pullbackSlice (Db.s (j i)) q) ((F.Tb b).chart.φ (pathPtb G γ Λ b q)) = (F.Tb b).proj (F.isCxProj_b b) ((F.Tb b).pt (pathPtb G γ Λ b q)).1 (e i))
    (h : Injective (Db.phiSub (pathPtb_mem_smooth G Λ γ b) j par0) ∧ Surjective ((Db.op (pathPtb_mem_smooth G Λ γ b) par0).1.coprod (Db.phiSub (pathPtb_mem_smooth G Λ γ b) j par0))) :
    ∃ (m : ℕ) (j : Fin m → Fin Db.k) (e : Fin m → (F.Xb b).Fm 0), (∀ i, e i ∈ (F.Xb b).Fm.smooth) ∧ (∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ColsAt hft.toIsScFredholmSection Db j e q) ∧
      Injective (Db.phiSub (fun q => hybQ G γ Λ q b) j par0) ∧ Surjective ((Db.op (fun q => hybQ G γ Λ q b) par0).1.coprod (Db.phiSub (fun q => hybQ G γ Λ q b) j par0)) :=
  ⟨m, j, e, he, fun q hq i => (hc q hq i).trans (congrArg (fun w => (F.Tb b).proj (F.isCxProj_b b) w (e i)) (ptb_ptb G Λ b (γ.u_mem _))), h.1, h.2⟩

set_option maxHeartbeats 1000000 in
/-- **Independent columns for the part `b`**, from smooth forms. -/
theorem exists_part_columns (b : 𝒥) : ∃ Db : PathDb G γ Λ hft.toIsScFredholmSection b, Db.S = s.Sb b ∧ ∃ (m : ℕ) (j : Fin m → Fin Db.k) (e : Fin m → (F.Xb b).Fm 0), (∀ i, e i ∈ (F.Xb b).Fm.smooth) ∧ (∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ColsAt hft.toIsScFredholmSection Db j e q) ∧
    Injective (Db.phiSub (fun q => hybQ G γ Λ q b) j par0) ∧ Surjective ((Db.op (fun q => hybQ G γ Λ q b) par0).1.coprod (Db.phiSub (fun q => hybQ G γ Λ q b) j par0)) := by
  have t0 := s.isZeroAt_b ha hft.toIsScFredholmSection.isScSmooth.1 b
  have h := ChartTriv.exists_indep_columns (T := F.Tb b) (F.isCxProj_b b) (γ := pathPtb G γ Λ b) (pathPtb_mem G γ Λ b) (pathPtb_mem_smooth G Λ γ b) (S := s.Sb b) (s.hSb b) hbump (isScSmoothMap_pathPtb G γ Λ b) hX hft t0 hsec
  refine h.elim fun Db h1 => ⟨Db, h1.1, h1.2.elim fun m h2 => h2.elim fun j h3 => h3.elim fun e h4 => ?_⟩
  have b1 : ∀ i, (show (F.Xb b).Fm 0 from e i) ∈ (F.Xb b).Fm.smooth := h4.1
  have b3 : Injective (Db.phiSub (pathPtb_mem_smooth G Λ γ b) j par0) ∧ Surjective ((Db.op (pathPtb_mem_smooth G Λ γ b) par0).1.coprod (Db.phiSub (pathPtb_mem_smooth G Λ γ b) j par0)) := h4.2.2
  have b2 : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ i, (F.Tb b).chart.principal (Polyfold.pullbackSlice (Db.s (j i)) q) ((F.Tb b).chart.φ (pathPtb G γ Λ b q)) = (F.Tb b).proj (F.isCxProj_b b) ((F.Tb b).pt (pathPtb G γ Λ b q)).1 (e i) := h4.2.1
  have r1 := part_columns_of (G := G) (γ := γ) (Λ := Λ) hft b Db (m := m) j
  have r2 := r1 e
  have r3 := r2 b1
  have r4 := r3 b2
  exact r4 b3

/-- **The columns of the parts are the first columns of the building**: data for the building whose first columns are the given forms, extended by `0`. -/
theorem exists_big_columns (bu bv : 𝒥) {mu mv : ℕ} (eu : Fin mu → (F.Xb bu).Fm 0) (ev : Fin mv → (F.Xb bv).Fm 0) (hu : ∀ i, eu i ∈ (F.Xb bu).Fm.smooth) (hv : ∀ i, ev i ∈ (F.Xb bv).Fm.smooth) :
    ∃ D : PathD G γ Λ hft.toIsScFredholmSection, D.S = s.S ∧ ∃ j : Fin (mu + mv) → Fin D.k, ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.castAdd mv) eu q ∧ ExtColsAt hft.toIsScFredholmSection D (j ∘ Fin.natAdd mu) ev q := by
  let f : Fin (mu + mv) → F.X.Fm 0 := Fin.append (fun i => F.extb bu 0 (eu i)) fun i => F.extb bv 0 (ev i)
  have hf : ∀ i, f i ∈ F.X.Fm.smooth := Fin.addCases (fun i => (congrArg (· ∈ F.X.Fm.smooth) (Fin.append_left _ _ i)).mpr ((F.extb bu).map_smooth (hu i))) fun i => (congrArg (· ∈ F.X.Fm.smooth) (Fin.append_right _ _ i)).mpr ((F.extb bv).map_smooth (hv i))
  have t0 := s.isZeroAt ha hft.toIsScFredholmSection.isScSmooth.1
  have h := ChartTriv.exists_columns_append (T := F.T) F.isCxProj (γ := pathPt G γ Λ) (pathPt_mem G γ Λ) (pathPt_mem_smooth G Λ γ) (S := s.S) s.hS hbump (isScSmoothMap_pathPt G γ Λ) hX hft t0 (e₁ := f) hf
  have hc' : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ i, F.T.chart.principal (Polyfold.pullbackSlice (h.choose.s (h.choose_spec.2.choose i)) q) (F.T.chart.φ (pathPt G γ Λ q)) = F.T.proj F.isCxProj (F.X.var (γ.u (q 0))) (f i) := fun q hq i =>
    (h.choose_spec.2.choose_spec q hq i).trans (congrArg (fun w => F.T.proj F.isCxProj w (f i)) (pt_pt G Λ (γ.u_mem _)))
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose, fun q hq => ⟨fun i => (hc' q hq _).trans (congrArg _ (Fin.append_left _ _ i)), fun i => (hc' q hq _).trans (congrArg _ (Fin.append_right _ _ i))⟩⟩

end PathSections

end FaceSetup

end SFT
