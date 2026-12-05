import GWMemoir.TorusInputsBump

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` with the bump functions, Gromov compactness and an
evaluation map discharged

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
flat torus `T^{2n} = E/Λ`, the constant `J₀`, genus `0`, three marked points and `A = 0`
(`GWMemoir.TorusThm112`), when `Λ` is cocompact.

* `TorusLattice.Cocompact`: a compact `K ⊆ E` with `K + Λ = E`; `stdLattice_cocompact`: the
  integer lattice of `ℝ^{2n}` (`K = [0,1]^{2n}`);
* `torus_dbar_zero_iff`: the zeros of the model functor `F = ∂̄_J` are the classes of the
  constant sections;
* **`torus_gromovCompactness`**: the solution set of `∂̄_J` is compact, for cocompact `Λ`: it is
  the image of `K` under `e ↦ |Γ_Ψ|[ξ_e]` (no Gromov compactness theorem is needed, all solutions
  are constant maps);
* **`memoir_theorem_1_12_torus'`**: Theorem 1.12 for `Z_{0,3}(T^{2n})` with `CRProps`, `∂Z = ∅`,
  `Index_4_6`, the bump functions (`torus_admitsBumpFunctions`) and Gromov compactness proved,
  `ev` the identity `1_Z` (2021 Definition 16.1.11), and the orientation as an argument;
  `stdLattice_cocompact` supplies the cocompactness for `ℝ^{2n}/ℤ^{2n}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ### 1. Cocompact lattices -/

section Lattice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Λ` is cocompact**: some compact `K ⊆ E` meets every coset, `K + Λ = E` (`E/Λ` compact). -/
def TorusLattice.Cocompact (L : TorusLattice E) : Prop :=
  ∃ K : Set E, IsCompact K ∧ ∀ v : E, ∃ w ∈ K, v - w ∈ L.Λ

/-- **The integer lattice of `ℝ^{2n}` is cocompact**, with `K = [0,1]^{2n}`. -/
theorem stdLattice_cocompact (n : ℕ) : (stdLattice n).Cocompact := by
  refine ⟨(WithLp.equiv 2 _).symm '' Set.pi univ fun _ => Icc (0 : ℝ) 1,
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _), fun v => ?_⟩
  refine ⟨(WithLp.equiv 2 _).symm fun p => Int.fract (v p), ⟨_, fun p _ =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, fun p => ⟨⌊v p⌋, ?_⟩⟩
  change v p - Int.fract (v p) = _
  rw [Int.fract, sub_sub_cancel]

end Lattice

/-! ### 2. The solution set -/

section Solutions

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ

/-- The object `[ξ_e]` of the model `X_Ψ = E₀ / Λ'` of the constant section `ξ_e ≡ e`. -/
def torusCstObj (e : E) : ((ofProposition_3_39 (FbT) (h339T)).modelSEP (cT).Ψ).Obj :=
  ⟨PUnit.unit, ULift.up (QuotientAddGroup.mk (cstSc0 (A := A) δ h0 hmono e))⟩

/-- **The zeros of `F = ∂̄_J` on the model** (memoir p. 101, `A = 0`): `F(x) = 0_x` exactly when
`x` is the class of a constant section (`crSc_ker`, Liouville). -/
theorem torus_dbar_zero_iff (x : ((ofProposition_3_39 (FbT) (h339T)).modelSEP (cT).Ψ).Obj) :
    dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT) x =
        fiberZero ((ofProposition_3_39 (FbT) (h339T)).modelSEP (cT).Ψ).P x ↔
      ∃ e : E, x = torusCstObj L hsq hskew A δ h0 hmono d e := by
  refine (modelSection_eq_fiberZero_iff _ _ _ x).trans ?_
  have key : ∀ w : ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))),
      w = 0 ↔ (w : cpFF (fibSc J' A δ h0 hmono)).down = 0 :=
    fun w => ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext (ULift.ext _ _ h)⟩
  obtain ⟨i, ⟨z⟩⟩ := x
  induction z using QuotientAddGroup.induction_on with | H ξ => ?_
  have h1 := torusFibRep_dbar (L := L) (hsq := hsq) (hskew := hskew) (A := A) (δ := δ) (h0 := h0)
    (hmono := hmono) (d := d) G k' δ' ξ
  refine (key _).trans ?_
  erw [h1]
  rw [torusLift_solution_iff]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, rfl⟩
  · rintro ⟨e, he⟩
    have h2 : (QuotientAddGroup.mk ξ : TorusX L A δ h0 hmono) =
        QuotientAddGroup.mk (cstSc0 (A := A) δ h0 hmono e) :=
      congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
    obtain ⟨l, hl, hle⟩ := QuotientAddGroup.eq.1 h2
    refine ⟨e - l, ?_⟩
    have : cstSc0 (A := A) δ h0 hmono l = -ξ + cstSc0 (A := A) δ h0 hmono e := hle
    rw [map_sub, this]
    abel

/-- The map `e ↦ [ξ_e]` is continuous. -/
theorem continuous_torusCstObj : Continuous (torusCstObj L hsq hskew A δ h0 hmono d) :=
  continuous_sigmaMk.comp (continuous_uliftUp.comp (continuous_quot_mk.comp
    (LinearMap.continuous_of_finiteDimensional (cstSc0 (A := A) δ h0 hmono))))

/-- `[ξ_e]` depends only on `e` modulo `Λ`. -/
theorem torusCstObj_eq {e e' : E} (h : e - e' ∈ L.Λ) :
    torusCstObj L hsq hskew A δ h0 hmono d e = torusCstObj L hsq hskew A δ h0 hmono d e' := by
  unfold torusCstObj
  congr 2
  refine QuotientAddGroup.eq.2 ⟨e' - e, by rw [← neg_sub]; exact L.Λ.neg_mem h, ?_⟩
  change cstSc0 (A := A) δ h0 hmono (e' - e) = _
  rw [map_sub]
  abel

include hδ in
/-- **Gromov compactness on `Z_{0,3}(T^{2n})`** (memoir p. 9, Remark 4.10) for cocompact `Λ`:
the solution set of `∂̄_J` is the image of a compact `K ⊆ E` with `K + Λ = E` under
`e ↦ |Γ_Ψ|[ξ_e]`, the classes of the constant maps (`T^{2n}` itself). -/
theorem torus_gromovCompactness (hL : L.Cocompact) :
    GromovCompactness (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR) := by
  obtain ⟨K, hK, hKΛ⟩ := hL
  have h' : (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.solutionSet = _ :=
    solutionSet_fredholmSectionOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
      (dbarFunctor_mem_fredholm (hCR))
  change IsCompact (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.solutionSet
  rw [h']
  have hset : {x | dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT) x =
      fiberZero ((ofProposition_3_39 (FbT) (h339T)).modelSEP (cT).Ψ).P x} =
      torusCstObj L hsq hskew A δ h0 hmono d '' K := by
    ext x
    refine (torus_dbar_zero_iff L hsq hskew A G δ h0 hmono d k' δ' x).trans ?_
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨w, hw, hew⟩ := hKΛ e
      exact ⟨w, hw, (torusCstObj_eq L hsq hskew A δ h0 hmono d hew).symm⟩
    · rintro ⟨w, -, rfl⟩
      exact ⟨w, rfl⟩
  have hc : IsCompact ((fun x => (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)).γ
      ((gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)).A.X.π x)) ''
        (torusCstObj L hsq hskew A δ h0 hmono d '' K)) := by
    convert hK.image ((gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)).γ.continuous.comp
      ((gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)).A.X.continuous_π.comp
        (continuous_torusCstObj L hsq hskew A δ h0 hmono d))) using 1
    exact image_image _ _ _
  convert hc using 2
  exact hset

/-! ### 3. Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` -/

include hδ in
/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`** (p. 9; 2021 Theorem 16.6.6), for cocompact `Λ`,
`0 < δ₀` and `m' + 1 = dim E = 2n`, with `ev = 1_Z` (2021 Definition 16.1.11): `CRProps`, the
faithfulness of the actions, `∂Z = ∅`, `Index_4_6`, the sc-smooth bump functions
(`torus_admitsBumpFunctions`) and Gromov compactness (`torus_gromovCompactness`) are proved here;
the orientation `o` of `∂̄_J` on the model functor is an argument. Admissible perturbations
exist, and for closed `τ ∈ Ω^{2n}_sc(Z)`, `∫_{S(∂̄_J, λ)} τ` is the same for any two of them and
depends only on the class of `τ` (`1^* = 1`, 2021 Theorem 16.2.6). -/
theorem memoir_theorem_1_12_torus' (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    (o : OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
      (dbarFunctor_mem_fredholm (hCR)).1) :
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness n U' ∧
      (∃ P : OrientedPerturbation
          (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
        P.IsAdmissible n U' ∧
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) ∧
      ∀ P₀ P₁ : OrientedPerturbation
          (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
        P₀.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₀ →
        P₁.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₁ →
        ∀ τ : ScForm (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold (m' + 1),
          ScForm.d τ = 0 →
          ∀ η : ScForm (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold m',
            P₀.integral (τ + ScForm.d η) = P₁.integral τ := by
  obtain ⟨n, U', hc, hex, hinv⟩ := memoir_theorem_1_12_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
    (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
    (torus_gromovCompactness L hsq hskew A G δ h0 hmono d k' δ' hδ hL) hm o ho
    (ScMap.id (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold)
  refine ⟨n, U', hc, hex, fun P₀ P₁ h₀ i₀ h₁ i₁ τ hτ η => ?_⟩
  have h := hinv P₀ P₁ h₀ i₀ h₁ i₁ τ hτ η
  rwa [ScMap.pullback_id, LinearMap.id_apply, LinearMap.id_apply] at h

end Solutions

end GWMemoir
