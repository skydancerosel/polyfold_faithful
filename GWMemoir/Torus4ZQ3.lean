import GWMemoir.Torus4ZQ2
import GWMemoir.Torus4GlobN1

/-!
# The pull-back of `(0,1)`-forms through a smooth family of holomorphic diffeomorphisms: the
family on the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56),
for the fibre `H^{2,δ₀}` of `W` over a constant map (Memoir p. 51): when every `N_κ` is
holomorphic, `dN_κ ∘ j = j ∘ dN_κ`, the pull-back `ξ ↦ (ξ ∘ N_κ) · dN_κ` preserves the anti-linear
forms (`zqPull_isAntiOff`), so the family of `zq_exists_formFam` maps the fibre into itself
(`zq_formFam_mem`) and restricts to it:

* **`zq_exists_fibreFam`**: near every `κ₀ ∈ Λ`, a family of sc-operators of the fibre in the
  class `IsScFam n` for every `n`, mapping the representatives of `ξ` to those of `N_κ^* ξ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam famCodRestrict famCodRestrict_apply)

noncomputable section

namespace GWMemoir

section Fibre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q)
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)

include hX hu in
/-- **The pull-back by a holomorphic diffeomorphism preserves the anti-linear forms** (constant
map, no nodes). -/
lemma zqPull_isAntiOff {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (hhol : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x).comp (X.j.J x) =
      (X.j.J (N x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x))
    {ξ : Form E X} (h : IsAntiOff J X u ξ) : IsAntiOff J X u (zqPull N ξ) := by
  intro x _
  have hNx := h (N x) (by rw [hX]; simp)
  rw [NodalSurface.mem_antiLinearForms] at hNx ⊢
  intro v
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x (X.j.J x v) =
      X.j.J (N x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x v) :=
    congrArg (fun L : E2 →L[ℝ] E2 => L v) (hhol x)
  change J.J (u x) (ξ (N x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x v)) =
    -(ξ (N x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x (X.j.J x v)))
  rw [e, hu x, ← hu (N x)]
  exact hNx _

variable {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hX hu in
/-- An sc-operator of the fibre blocks mapping the representatives of `ξ` to those of `N^*ξ`,
for a holomorphic `N`, maps `fibreSpace` into itself. -/
lemma zq_formFam_mem {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (hhol : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x).comp (X.j.J x) =
      (X.j.J (N x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x))
    {T : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono)}
    (hT' : ∀ (ξ : Form E X) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ v →
      IsFormRep (A := A) (zqPull N ξ) (T 0 v)) :
    ∀ v ∈ fibreSpace J A δ h0 hmono, T 0 v ∈ fibreSpace J A δ h0 hmono := by
  have h0' : ∀ v ∈ formsSub J A δ h0 hmono, T 0 v ∈ formsSub J A δ h0 hmono := by
    rintro v ⟨ξ, ha, hr⟩
    exact ⟨zqPull N ξ, zqPull_isAntiOff J hX hu hhol ha, hT' ξ v hr⟩
  intro v hv
  have hv' : v ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal (s := T 0 '' (formsSub J A δ h0 hmono : Set _))
    (t := (fibreSpace J A δ h0 hmono : Set _))
    (by rintro _ ⟨w, hw, rfl⟩; exact formsSub_le J A δ h0 hmono (h0' w hw))
    (isClosed_fibreSpace J A δ h0 hmono)
    (image_closure_subset_closure_image (T 0).continuous ⟨v, hv', rfl⟩)

variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hX hT hu hΛ hNf hN in
/-- **The family form of Theorem 2.55 on the fibre `H^{2,δ₀}`** for a smooth family of
holomorphic diffeomorphisms: near every `κ₀ ∈ Λ`, a family of sc-operators of the fibre in the
class `IsScFam n` for every `n`, mapping the representatives of `ξ` to those of
`N_κ^* ξ = (ξ ∘ N_κ) · dN_κ`. -/
theorem zq_exists_fibreFam (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (hd : FormsDense J A δ h0 hmono)
    (hhol : ∀ κ ∈ Λ, ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N κ) x).comp (X.j.J x) =
      (X.j.J (N κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N κ) x))
    {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : ℂ → ScOperator (fibreSc J A δ h0 hmono hd) (fibreSc J A δ h0 hmono hd),
        (∀ n, IsScFam n ℂ (fibreSc J A δ h0 hmono hd) (fibreSc J A δ h0 hmono hd) B F) ∧
        ∀ κ ∈ B, ∀ (ξ : Form E X) (x : (fibreSc J A δ h0 hmono hd) 0), IsFormRep ξ x.1 →
          IsFormRep (A := A) (zqPull (N κ) ξ) (F κ 0 x).1 := by
  obtain ⟨B, hBo, hκB, hBΛ, F, hF, hrep⟩ :=
    zq_exists_formFam hX hT hu hΛ hNf hN A δ h0 hmono hκ₀
  set T : ℂ → ScOperator (fibreSc J A δ h0 hmono hd) (fibreBlocks A δ h0 hmono) :=
    fun κ => (F κ).comp hd.inclOp with hTdef
  have hmem : ∀ κ ∈ B, ∀ x, T κ 0 x ∈ fibreSpace J A δ h0 hmono := fun κ hκ x =>
    zq_formFam_mem J hX hu (hhol κ (hBΛ hκ)) (hrep κ hκ) x.1 x.2
  have hTf : ∀ n, IsScFam n ℂ (fibreSc J A δ h0 hmono hd) (fibreBlocks A δ h0 hmono) B T :=
    fun n => by
      have h := (hF n).sandwich (ScOperator.id _) hd.inclOp
      exact h
  refine ⟨B, hBo, hκB, hBΛ, famCodRestrict hd T,
    fun n => Neck.IsScFam.codRestrict hd hBo hmem (hTf n), fun κ hκ ξ x hx => ?_⟩
  have e : ((famCodRestrict hd T κ 0 x).1 : (fibreBlocks A δ h0 hmono) 0) = F κ 0 x.1 :=
    famCodRestrict_apply hd (hmem κ hκ) 0 x
  change IsFormRep (A := A) (zqPull (N κ) ξ)
    ((famCodRestrict hd T κ 0 x).1 : (fibreBlocks A δ h0 hmono) 0)
  rw [e]
  exact hrep κ hκ ξ x.1 hx

end Fibre

end GWMemoir
