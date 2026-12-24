import GWMemoir.General.FilledCRSectionValues
import GWMemoir.P1NN34
import GWMemoir.SaQFredJVBBlk

/-!
# The filled section is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.20 and 4.21.  `u` is a
smooth map from a nodal surface `S`, `A` a holomorphic atlas along `u`, `δ_n` weights in `(0, 2π)`,
`j(v)` a smooth finite-dimensional family of almost complex structures on `S`.

* `HolAtlas.FillFamily`: a family `y ↦ (a(y), v(y), η(y))`, sc-smooth in `y ∈ U ⊆ Y₀`, which locally
  satisfies the conditions `FillAdmissible`;
* `HolAtlas.isScSmooth_of_blocks`: forms with sc-smooth representatives in the blocks of the atlas are a
  sc-smooth map into `F = H^{2,δ₀}(S, Λ^{0,1} ⊗ u^*TQ)`;
* **`HolAtlas.exists_fillForm`**: `y ↦ f̂(a(y), v(y), η(y))` is a sc-smooth map from `U` to `F`, from the
  levels of `Y` to the levels `H^{2+n,δ_n}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {δ : ℕ → ℝ} (h : IsCentre A δ) {σ : ℝ} {β : ℝ → ℝ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {j : W → AlmostComplexStructure E2 X.S} {V : Set W} {Y : ScBanach} {U : Set (Y 0)}

/-- The forms with representatives in all blocks of level `0` which depend sc-smoothly on `y`. -/
theorem isScSmooth_of_blocks (hUo : IsOpen U) (hU : IsScDomain Y U) {JJ : ComplexAlong (E := E) u}
    {f : Y 0 → Form E X} (hf : ∀ y ∈ U, IsForm JJ (f y))
    (hdisc : ∀ i, IsScCyl δ h.pos.le h.mono 2 U fun y p => discCut p •
      paramRead u (A.disc i) (A.discQ i) stripDisc dStrip (f y) p)
    (hneck : ∀ x, IsScCyl δ h.pos.le h.mono 2 U fun y p => Real.smoothTransition p.1 •
      A.formVal (f y) x p) :
    ∃ F : Y 0 → h.forms JJ 0, IsScSmooth U F ∧ ∀ y ∈ U, h.form JJ (F y) = f y := by
  letI := Classical.decEq A.ι
  choose r hr hrv using fun (l : A.ι × Fin (finrank ℝ E)) => hdisc l.1 (p1wiCo E l.2)
  choose s hs hsv using fun (l : nodalPts X × Fin (finrank ℝ E)) => hneck l.1 (p1wiCo E l.2)
  let B : Y 0 → (A.formBlocks δ h.pos.le h.mono) 0 := fun y => (fun l => r l y, fun l => s l y)
  have hB : IsScSmooth U B := IsScSmooth.scPair hU (saQJVB_isScSmooth_pi hU hr)
    (saQJVB_isScSmooth_pi hU hs)
  have hrep : ∀ y ∈ U, IsFormRep (A := A) (n := 0) (f y) (B y) := fun y hy =>
    ⟨fun i k => (hrv (i, k) y hy).trans (Eventually.of_forall fun p => by
        simp only [discForm, map_smul, smul_eq_mul]),
      fun x k => (hsv (x, k) y hy).trans (Eventually.of_forall fun p => by
        simp only [neckForm, map_smul, smul_eq_mul]; rfl)⟩
  have hex : ∀ y ∈ U, ∃ v : h.forms JJ 0, h.form JJ v = f y := fun y hy =>
    h.exists_form_eq (hf y hy) (formClass_of_rep h.smooth h.sep (hf y hy) (hrep y hy))
  classical
  let F : Y 0 → h.forms JJ 0 := fun y => if hy : y ∈ U then (hex y hy).choose else 0
  have hF : ∀ y ∈ U, h.form JJ (F y) = f y := fun y hy => by
    have e : F y = (hex y hy).choose := dif_pos hy
    rw [e]; exact (hex y hy).choose_spec
  refine ⟨F, fun k => isSck_scCod k (formsDense h.smooth h.sep JJ) hUo (hB k) fun y hy => ?_, hF⟩
  have h1 := h.isFormRep_form (JJ := JJ) (F y)
  rw [hF y hy] at h1
  exact h1.unique (hrep y hy)

variable (A J L σ β j V U) in
/-- **A sc-smooth family of parameters** `(a, v, η)`, which locally satisfies the conditions
`FillAdmissible` with values `(u, η)` on the necks in fixed convex compact sets. -/
structure FillFamily (a : Y 0 → X.nodes → ℂ) (v : Y 0 → W) (q : Y 0 → h.sections 0) : Prop where
  smooth_a : ∀ n, IsScSmooth (F := ScBanach.const ℂ) U fun y => a y n
  smooth_v : IsScSmooth (F := ScBanach.const W) U v
  cont_v : ContinuousOn v U
  smooth_q : IsScSmooth U q
  cont_q : ContinuousOn q U
  mem : ∀ y ∈ U, v y ∈ V
  adm : ∀ y₀ ∈ U, ∃ O : Set (Y 0), IsOpen O ∧ y₀ ∈ O ∧ ∃ K, A.NeckRange J L K ∧
    ∀ y ∈ U ∩ O, A.FillAdmissible J L K σ (a y) (j (v y)) (h.sec (q y))

variable {h} {a : Y 0 → X.nodes → ℂ} {v : Y 0 → W} {q : Y 0 → h.sections 0}

lemma FillFamily.cr (H : A.FillFamily J L h σ j V U a v q) (hβ : IsCutoff β) {y : Y 0}
    (hy : y ∈ U) : SmallFor σ (a y) ∧ A.CRAdmissible J L β (a y) (j (v y)) (h.sec (q y)) := by
  obtain ⟨O, -, hyO, K, hK, hadm⟩ := H.adm y hy
  exact ⟨(hadm y ⟨hy, hyO⟩).small, (hadm y ⟨hy, hyO⟩).cr hK hβ⟩

variable (hA : A.DisjointNecks) (hβ : IsCutoff β) {T : Set X.S} (hD : A.DeepNecks σ T)

include hA hβ hD in
/-- The filled section of a family of parameters. -/
theorem exists_fillForm (hUo : IsOpen U) (hU : IsScDomain Y U) (hV : IsOpen V)
    (hj : ∀ v ∈ V, SmoothJ j v)
    (hunit : ∀ v ∈ V, ∀ z, IsUnit (deltaMap X (j v) z))
    (H : A.FillFamily J L h σ j V U a v q) :
    ∃ F : Y 0 → h.forms (ComplexAlong.of J h.smooth) 0, IsScSmooth U F ∧
      ∀ y ∈ U, h.form (ComplexAlong.of J h.smooth) (F y) =
        A.filledCR J L β (a y) (ComplexAlong.of J h.smooth) (j (v y)) (h.sec (q y)) := by
  have h0 := h.nonneg 0
  have h1 := h.lt 0
  have hcl : ∀ y, SecClass 3 (δ 0) u (h.sec (q y)) := fun y => h.secClass_sec _
  refine isScSmooth_of_blocks h hUo hU (fun y hy => ?_) (fun i => ?_) fun x => ?_
  · exact isForm_filledCR h.smooth h.matching h0 h1 (hcl y) h.sep hA hβ
      (fun n => ((H.cr hβ hy).1 n).1) (H.cr hβ hy).2
  · refine (isScCyl_crSection_disc (J := J) (L := L) h hUo hU hV hj hunit H.smooth_v H.cont_v
      H.smooth_q H.cont_q H.mem (fun y hy => (H.cr hβ hy).2.transport) i).congr
      fun y hy => funext fun p => ?_
    by_cases hp : discCut p = 0
    · rw [hp, zero_smul, zero_smul]
    · have e := filledCR_disc h.smooth h.matching h0 h1 (hcl y) h.sep hA hβ hD (H.cr hβ hy).1
        (H.cr hβ hy).2 i hp
      refine congrArg _ ?_
      unfold discPt at e
      rw [paramRead, paramRead, e]
  · refine IsScCyl.of_locally hU fun y₀ hy₀ => ?_
    obtain ⟨O, hO, hyO, K, hK, hadm⟩ := H.adm y₀ hy₀
    have hUO : IsScDomain Y (U ∩ O) := hU.inter_isOpen hO
    exact ⟨O, hO, hyO, isScCyl_filledCR_neck h hUO hβ hA hK _
      (fun n => IsScSmooth.of_subset hUO inter_subset_left (H.smooth_a n))
      (IsScSmooth.of_subset hUO inter_subset_left H.smooth_q) hadm x⟩

end HolAtlas

end GWMemoir.General
