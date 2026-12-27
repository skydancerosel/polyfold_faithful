import SFT.Hamiltonian.SignsOfOrientations
import SFT.Hamiltonian.FaceBlockOrientation
import SFT.Invariance.BlockGluing
import SFT.Invariance.FloorGluing

/-!
# The product rule at two rigid curves from the gluing relation of two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.4.

* `exists_sign_of_gluedFloors`: if the relation `IsGluedFloors` holds for the orientations `o`, and a germ of variations over `join M` is given whose parts are the floors, then the sign at the boundary point is `- K` times the product of the signs of the two rigid curves, for all related branches;
* **`branchSum_of_gluedFloors`**: the signed count at the boundary point is `- K` times the product of the signed counts at the two curves. One germ is sufficient for this.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open SFT.Fredholm (Ambient)
open ConsistentPerturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q}
  {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {Cls : Building H 3 (δ.δ 0).δ → Prop}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι}

section Reference

variable {Y : Type} {G : Y → ScBanach}

/-- **The data at one reference operator**, as in `IsReferenceOrientation`: `T₀ ∈ Lin(∂̄_J̃, x)` is up to a compact operator a column next to `T₀_u ⊕ T₀_v ⊕ T_C`, and `w = -r h ∧ (w_u ⊕ w_v ⊕ o_C)`, `o_C` transported to `1 ⊗ 1*` over `L_C`. -/
def HasReference (𝔤 : PartGerm R.S.A R.F x xb G) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {bv bu : 𝒥} (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
    (w : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) (wu : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bu)) (hyb bu)) (wv : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bv)) (hyb bv)) (r : ℚ) : Prop :=
  ∃ (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T)
    (𝔉 : FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h) (hc : (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥)
    (T₀ : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hT₀ : T₀ ∈ (𝔤.point hys).linSet R.F) (Tb₀ : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hTb₀ : ∀ b, Tb₀ b ∈ (𝔤.pointb hyb b).linSet R.F)
    (Tc : FredholmOp (𝔤.blockData hys hyb honto ρ hρ h0).TC (𝔤.blockData hys hyb honto ρ hρ h0).KC) (cc : Orientation.Cpt Tc (𝔉.opC hc)) (oc : Orientation.Or Tc)
    (C₀ : ℝ →L[ℝ] (↥(𝔤.pointb hyb bu).K × ↥(𝔤.pointb hyb bv).K) × (𝔤.blockData hys hyb honto ρ hρ h0).KC)
    (nr : Orientation.Near (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (ptOpr hF.2 (𝔤.point hys) hT₀) (Orientation.colsOp C₀ (Orientation.prodOp (Orientation.prodOp (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hTb₀ bv))) Tc))) (m : ℕ),
    (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧ Orientation.tr cc oc = Orientation.unitOr (𝔉.isIso_opC hc) ∧ (-1 : ℚ) ^ m = r ∧
      Orientation.glue nr (readOr hF.2 hys w hT₀) =
        Orientation.sgn (1 + m) (Orientation.colsOr C₀ Orientation.lineK (Orientation.sumRay (Orientation.sumRay (readOr hF.2 (hyb bu) wu (hTb₀ bu)) (readOr hF.2 (hyb bv) wv (hTb₀ bv))) oc))

/-- **The equation gives the data**, if the index of `T₀_u` is even. -/
theorem hasReference_of_equation {𝔤 : PartGerm R.S.A R.F x xb G} {bv bu : 𝒥} {hne : bu ≠ bv} {hall : ∀ b, b = bu ∨ b = bv} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet}
    {w : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys} {wu : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bu)) (hyb bu)} {wv : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bv)) (hyb bv)} {r : ℚ} (hib : R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 (xb bu)) ((0 : ℕ) : ℤ))
    (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T)
    (𝔉 : FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h) (hc : (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥)
    (hout : ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1)
    {T₀ : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hT₀ : T₀ ∈ (𝔤.point hys).linSet R.F) {Tb₀ : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hTb₀ : ∀ b, Tb₀ b ∈ (𝔤.pointb hyb b).linSet R.F) {j m : ℕ} (hm : (-1 : ℚ) ^ m = r)
    (hj : Even (j + (1 + Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu)) + m)))
    (heq : Orientation.IsFaceEquation (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (𝔉.isIso_opC hc) (readOr hF.2 hys w hT₀) (readOr hF.2 (hyb bu) wu (hTb₀ bu)) (readOr hF.2 (hyb bv) wv (hTb₀ bv)) j) : HasReference 𝔤 hF hne hall hys hyb w wu wv r := by
  have h8 : Even (Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu))) := by
    have h7 := (neg_one_pow_par hF.2 (𝔤.pointb hyb bu) (hTb₀ bu) hib).trans (pow_zero _)
    generalize Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu)) = a at h7 ⊢
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h7
  have h9 : Even (j + (1 + m)) := by
    generalize Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu)) = a at hj h8
    rw [Nat.even_iff] at hj h8 ⊢
    omega
  have h10 := heq.congr h9
  refine ⟨honto, ρ, hρ, h0, h, 𝔉, hc, T₀, hT₀, Tb₀, hTb₀, 𝔉.opC hc, Orientation.Cpt.refl _, Orientation.unitOr (𝔉.isIso_opC hc), ?_⟩
  exact h10.imp fun C₀ h6 => h6.imp fun nr h6 => ⟨m, hout, Orientation.tr_self _ _, hm, h6⟩

end Reference

/-- **The sign at a boundary point is `- K` times the product of the signs of the two rigid curves**, if the relation `IsGluedFloors` holds. -/
theorem exists_sign_of_gluedFloors (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hadd : IndexAdditive R) (o : DecoOrientation hF bp) (ho : IsGluedFloors par Cls o)
    {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : Cls v) (cu : Cls u) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u) (hM : M.dom.Nonempty) (hfit : Fits M d d')
    (hface : IsFaceGerm T xb Tb 𝔤) (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) {bv bu : 𝒥} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) :
    ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
      e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
        ∀ L ∈ branchOps R Λ x, ∀ Lb : ∀ b, Op R (xb b), (∀ b, Lb b ∈ branchOps R Λ (xb b)) → 𝔤.Related L Lb →
          signOf o x T e L = -1 * faceSign M d d' par * signOf o (xb bu) (Tb bu) (d'.map fu) (Lb bu) * signOf o (xb bv) (Tb bv) (d.map fv) (Lb bv) := by
  have hsec := hasScPlusSectionsThrough_rep R
  refine (ho hv hu cv cu M d d' hfit T Tb (𝔓.toPartGerm hR hF.1.1.1) hg).imp fun fv r => r.imp fun fu r => r.imp fun e r => ⟨r.1, r.2.1, fun L hL Lb hLb hrel => ?_⟩
  have key := r.2.2
  obtain ⟨fw⟩ := hg.iso
  have hT : IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := ((OrientationSigns.isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩).iso fw
  have hTb : ∀ b, IsRigid R 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))) := forall_of_two hg.all (ru.iso fu) (rv.iso fv)
  have hys := smooth_of_solution h hR hF hT.1.1 (class_bld T)
  have hyb := fun b => smooth_of_solution h hR hF (hTb b).1.1 (class_bld (Tb b))
  have hib : R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 (xb bu)) ((0 : ℕ) : ℤ) := by
    have := h.isIndexAt_of_hasInd hR hF (hTb bu).1.1 (hTb bu).1.2 (class_bld (Tb bu))
    rwa [sub_self] at this
  have hso := h.supports_onto hR hF 𝔓 hface hT.1.1 fun b => (hTb b).1.1
  have hpos := pos_of_solution hR hF hT.1.1 (class_bld T)
  have dl := (h.nonempty_localLinData (x := x) (by rw [class_bld T]; exact hT.1.1.1)).some
  have hq : HasReference (𝔓.toPartGerm hR hF.1.1.1) hF hg.ne hg.all hys hyb (o x T e hys) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (faceSign M d d' par) := by
    refine Exists.elim (h.exists_faceBlock hR hF hft 𝔓 hface hT hTb hys hyb) fun honto c => Exists.elim c fun ρ c => Exists.elim c fun hρ c => Exists.elim c fun h0 c => ?_
    refine Exists.elim c.1 fun h' hh => Nonempty.elim (c.2.2.2 h' hh) fun 𝔉 => ?_
    have h2 := (𝔓.toPartGerm hR hF.1.1.1).exists_related hys hyb hF hsec hso.1 dl (fun b => h.nonempty_localLinData (by rw [class_bld (Tb b)]; exact (hTb b).1.1.1)) (h.nonempty_kernelBranching hF hft (mem_classPart_of_solution (R := R) hT.1.1 (class_bld T)) hpos)
      (fun b => h.nonempty_kernelBranching hF hft (mem_classPart_of_solution (R := R) (hTb b).1.1 (class_bld (Tb b))) (pos_of_solution hR hF (hTb b).1.1 (class_bld (Tb b)))) (support_nonempty hF dl hpos) honto ρ hρ h0
    refine Exists.elim h2 fun S₀ h3 => Exists.elim h3 fun Sb h3 => ?_
    have h4 := key hys hyb honto ρ hρ h0 h' 𝔉 c.2.2.1 (fun α t ht => (c.2.1 α t ht).2) S₀ h3.1 Sb h3.2.1 h3.2.2
    exact Exists.elim h4 fun j h5 => Exists.elim h5 fun m h5 => hasReference_of_equation hib honto ρ hρ h0 h' 𝔉 c.2.2.1 (fun α t ht => (c.2.1 α t ht).2) h3.1 h3.2.1 h5.1 h5.2.1 h5.2.2
  have h1 := h.orientation_of_exists hR hft 𝔓 hface hT hTb hys hyb hg.ne hg.all (o x T e hys) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hF := hF) (r := faceSign M d d' par) hq hL hLb hrel
  obtain ⟨p, S, hS, pb, Sb, hSb, ib, h1, h0, α, k, hk, m, hr, hrb, hα, hkα, hm, hor⟩ := h1
  obtain ⟨s1, s2⟩ := signOf_face h hR hft hsec o (d := e) hT hys hL
  rw [s1, (signOf_rigid h hR hft hsec o (d := d'.map fu) (hTb bu) (hyb bu) (hLb bu)).1, (signOf_rigid h hR hft hsec o (d := d.map fv) (hTb bv) (hyb bv) (hLb bv)).1, ← hm]
  have hsub : Subsingleton (Orientation.Coker (ptOpr hF.2 p hS)) := Module.finrank_zero_iff.1 h0.symm
  have hs : Surjective S := LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hsub)
  have hadm : R.S.A.X.PObj.IsBoundaryAdmissible (R.S.A.X.PObj.levelVal 1 x) (linOr hF.2 hys (o x T e hys) L) := by
    by_contra hn
    have h3 : outSign hF.2 hys (o x T e hys) L = 0 := if_neg fun h4 => hn h4.2
    rcases s2 with s2 | s2 <;> rw [h3] at s2 <;> norm_num at s2
  exact outSign_eq_prod hF.2 hys _ hS hsec hr hs h1 h0 hadm hα hk hkα (hyb bu) (hyb bv) _ _ (hSb bu) (hSb bv) (hrb bu) (hrb bv) (ib bu) (ib bv) hor

/-- **The signed count at the boundary point `join M` is `- K` times the product of the signed counts at the two rigid curves**: it follows from the relation `IsGluedFloors` and **one** germ of variations over `join M` whose parts are the floors, along which `Λ` is a product. -/
theorem branchSum_of_gluedFloors (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hadd : IndexAdditive R) (o : DecoOrientation hF bp) (ho : IsGluedFloors par Cls o)
    {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : Cls v) (cu : Cls u) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u) (hM : M.dom.Nonempty) (hfit : Fits M d d')
    (hface : IsFaceGerm T xb Tb 𝔤) (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) {bv bu : 𝒥} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) :
    ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
      e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
        branchSum R Λ (signOf o x T e) = -1 * faceSign M d d' par * branchSum R Λ (signOf o (xb bu) (Tb bu) (d'.map fu)) * branchSum R Λ (signOf o (xb bv) (Tb bv) (d.map fv)) := by
  classical
  refine (exists_sign_of_gluedFloors h hR hft hadd o ho hv hu cv cu M d d' rv ru hM hfit hface 𝔓 hg).imp fun fv r => r.imp fun fu r => r.imp fun e r => ⟨r.1, r.2.1, ?_⟩
  obtain ⟨fw⟩ := hg.iso
  have hT : IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := ((OrientationSigns.isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩).iso fw
  let Sb : ∀ b, Op R (xb b) → ℚ := update (update (fun _ _ => 0) bv (signOf o (xb bv) (Tb bv) (d.map fv))) bu (signOf o (xb bu) (Tb bu) (d'.map fu))
  have hbu : Sb bu = signOf o (xb bu) (Tb bu) (d'.map fu) := update_self _ _ _
  have hbv : Sb bv = signOf o (xb bv) (Tb bv) (d.map fv) := (update_of_ne hg.ne.symm _ _).trans (update_self _ _ _)
  have h3 := h.branchSum_mul hR hF 𝔓 hface hT.1.1 (class_bld T) hg.ne.symm (fun b => (hg.all b).symm) (-1 * faceSign M d d' par) (signOf o x T e) Sb fun L hL Lb hLb hr => by rw [hbu, hbv]; exact r.2.2 L hL Lb hLb hr
  rw [h3, hbu, hbv]

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "exists_sign_of_gluedFloors"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "hasReference_of_equation"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "branchSum_of_gluedFloors"
