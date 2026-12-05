import GWMemoir.TorusThm112

/-!
# Bump functions on `Z_{0,3}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), whose
proof uses sc-smooth bump functions on `Z` (2021 Definition 16.1.5 (1), Theorem 16.6.6).

The level `0` of `H^{3,δ₀}_c(S², u*TQ)` is a closed subspace of a finite product of the Hilbert
spaces `H^{3,δ₀}(ℝ × S¹)` and `ℝ`, normed by the maximum of the block norms (`finPiSc`, `prod`).
That norm is not a Hilbert norm, but it is dominated by the Hilbert norm `∑ ‖block‖²`:
`‖v‖² ≤ b(v, v)` for a continuous bilinear `b`. This is what the proof of Proposition 5.5.8
(2021 p. 196) uses (`LocalModel.hasBumpProperty_of_quadratic`).

* `QuadDominated V`: `‖v‖² ≤ b(v, v)` for some continuous bilinear `b`; closed under `ℝ`,
  `H^{m,δ}`, binary and finite products and closed subspaces;
* `quadDominated_secSc`: it holds for `H^{3,δ₀}_c(S², u*TQ)`;
* `MPolyfold.admitsBumpFunctions_of_quadDominated`: Proposition 5.5.8 in the dominated form and
  Theorem 5.5.7 (2021 pp. 195–196);
* `torus_admitsBumpFunctions`: the polyfold `Z_{0,3}(T^{2n})` admits sc-smooth bump functions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev

/-! ### 1. Norms dominated by a Hilbert norm -/

section Quad

/-- **`‖v‖² ≤ b(v, v)`** for a continuous bilinear form `b`: the norm is dominated by a Hilbert
norm (the hypothesis used in the proof of Proposition 5.5.8, 2021 p. 196). -/
def QuadDominated (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∃ b : V →L[ℝ] V →L[ℝ] ℝ, ∀ v, ‖v‖ ^ 2 ≤ b v v

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A norm read through a linear isometry into an inner product space is dominated. -/
theorem quadDominated_of_norm_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : V →ₗ[ℝ] H) (hΦ : ∀ v, ‖v‖ = ‖Φ v‖) : QuadDominated V := by
  let Φc : V →L[ℝ] H := LinearMap.mkContinuous Φ 1 fun v => by rw [one_mul, hΦ]
  refine ⟨(innerSL ℝ (E := H)).bilinearComp Φc Φc, fun v => ?_⟩
  change ‖v‖ ^ 2 ≤ inner ℝ (Φ v) (Φ v)
  rw [real_inner_self_eq_norm_sq, hΦ]

theorem quadDominated_real : QuadDominated ℝ :=
  quadDominated_of_norm_eq (LinearMap.id : ℝ →ₗ[ℝ] ℝ) fun _ => rfl

theorem quadDominated_H (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : QuadDominated (H m hδ) :=
  quadDominated_of_norm_eq (ΦH m hδ) norm_H

lemma QuadDominated.nonneg {b : V →L[ℝ] V →L[ℝ] ℝ} (hb : ∀ v, ‖v‖ ^ 2 ≤ b v v) (v : V) :
    0 ≤ b v v :=
  (sq_nonneg _).trans (hb v)

theorem QuadDominated.prod (hV : QuadDominated V) (hW : QuadDominated W) :
    QuadDominated (V × W) := by
  obtain ⟨b, hb⟩ := hV
  obtain ⟨c, hc⟩ := hW
  refine ⟨b.bilinearComp (ContinuousLinearMap.fst ℝ V W) (ContinuousLinearMap.fst ℝ V W) +
    c.bilinearComp (ContinuousLinearMap.snd ℝ V W) (ContinuousLinearMap.snd ℝ V W),
    fun v => ?_⟩
  change ‖v‖ ^ 2 ≤ b v.1 v.1 + c v.2 v.2
  rw [Prod.norm_def]
  rcases le_total ‖v.1‖ ‖v.2‖ with h | h
  · rw [max_eq_right h]; linarith [hc v.2, QuadDominated.nonneg hb v.1]
  · rw [max_eq_left h]; linarith [hb v.1, QuadDominated.nonneg hc v.2]

theorem QuadDominated.pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (h : ∀ i, QuadDominated (F i)) : QuadDominated (∀ i, F i) := by
  choose b hb using h
  refine ⟨∑ i, (b i).bilinearComp (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj i),
    fun v => ?_⟩
  have hs : (∑ i, (b i).bilinearComp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)
      (ContinuousLinearMap.proj i)) v v = ∑ i, b i (v i) (v i) := by
    simp
  rw [hs]
  have hS : 0 ≤ ∑ i, b i (v i) (v i) :=
    Finset.sum_nonneg fun i _ => QuadDominated.nonneg (hb i) (v i)
  have hle : ‖v‖ ≤ Real.sqrt (∑ i, b i (v i) (v i)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    refine (hb i (v i)).trans ?_
    exact Finset.single_le_sum (f := fun i => b i (v i) (v i))
      (fun j _ => QuadDominated.nonneg (hb j) (v j)) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ i, b i (v i) (v i)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := Real.sq_sqrt hS

theorem QuadDominated.submodule (h : QuadDominated V) (S : Submodule ℝ V) : QuadDominated S := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b.bilinearComp S.subtypeL S.subtypeL, fun v => hb (v : V)⟩

end Quad

/-! ### 2. `H^{3,δ₀}_c(S², u*TQ)` -/

section Sec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The norm of `H^{3,δ₀}_c(S², u*TQ)` is dominated by a Hilbert norm**: the sum of the
squares of the block norms (Memoir p. 66). -/
theorem quadDominated_secSc : QuadDominated ((secSc A δ h0 hmono) 0) := by
  have hb : QuadDominated ((blocks A δ h0 hmono) 0) :=
    QuadDominated.prod (QuadDominated.pi fun _ => quadDominated_H _ _)
      (QuadDominated.pi fun _ => QuadDominated.prod quadDominated_real (quadDominated_H _ _))
  exact hb.submodule _

end Sec

/-! ### 3. Bump functions -/

section Bump

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}

/-- **Proposition 5.5.8 with Theorem 5.5.7** (2021 pp. 195–196), in the form the proof uses: an
M-polyfold with charts around every point whose `0`-levels have norms dominated by a Hilbert norm
admits sc-smooth bump functions. -/
theorem MPolyfold.admitsBumpFunctions_of_quadDominated
    (h : ∀ x, ∃ φ : MChart X, PX.IsChart φ ∧ x ∈ φ.source ∧ QuadDominated (φ.model.E 0)) :
    PX.AdmitsBumpFunctions := by
  refine theorem_5_5_7.2 ⟨{φ | PX.IsChart φ ∧ QuadDominated (φ.model.E 0)}, fun φ hφ => hφ.1,
    fun x => ?_, fun φ hφ => ?_⟩
  · obtain ⟨φ, hφ, hx, hb⟩ := h x
    exact ⟨φ, ⟨hφ, hb⟩, hx⟩
  · obtain ⟨b, hb⟩ := hφ.2
    exact φ.model.hasBumpProperty_of_quadratic b one_pos fun v => by rw [one_mul]; exact hb v

end Bump

/-! ### 4. `Z_{0,3}(T^{2n})` -/

section Torus

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)

/-- **`Z_{0,3}(T^{2n})` admits sc-smooth bump functions** (2021 Definition 16.1.5 (1), p. 708):
the model `X_Ψ` of the covering family is `⊔ E₀ / Λ'`, whose descended charts are modelled on
`E₀ = H^{3,δ₀}_c(S², u*TQ)`, whose norm is dominated by a Hilbert norm (`quadDominated_secSc`,
Proposition 5.5.8 and Theorem 5.5.7, 2021 pp. 195–196). -/
theorem torus_admitsBumpFunctions :
    (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold.AdmitsBumpFunctions := by
  rw [polyfold_bundleOf]
  refine ⟨_, GCT.PolyfoldConstruction.polyfoldClass_eq _ (gwZhou (hTFT)) (cT).base, ?_⟩
  refine MPolyfold.admitsBumpFunctions_of_quadDominated fun x => ?_
  obtain ⟨i, z⟩ := x
  change ULift.{1} (TorusX L A δ h0 hmono) at z
  obtain ⟨a, rfl⟩ := (torusP_isDescentMap L A δ h0 hmono).surjective z
  have hz := zero_mem_secSc_smooth A δ h0 hmono
  exact ⟨MPolyfold.sigmaChart i (tChart L A δ h0 hmono a 0 hz),
    MPolyfold.isChart_sigmaChart_iff.2 (tChart_isChart L a 0 hz),
    ⟨_, mem_tChart_source L a 0 hz, rfl⟩, quadDominated_secSc A δ h0 hmono⟩

end Torus

end GWMemoir
