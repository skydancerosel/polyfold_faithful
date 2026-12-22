import GWMemoir.P1BunT36
import GWMemoir.P1BunT39
import GWMemoir.P1TSmInv1

/-!
# The families of the chart at three marked points on the ghost

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.55 and Lemma 3.17 (pp. 72–74): over the chart `T` (three marked points on the
ghost sphere) the normalization is `Θ_T(a, κ) = S_a ∘ M_{V(κ)}` (`p1tsTh`).  It depends on the
gluing parameter `a` and on the position `κ = κ₀ + λ` of the third point.

* `p1bvThT l a κ`: `Θ_T(a, κ)` as a diffeomorphism; `p1bvThT_holo`: it is holomorphic;
* `p1bv_formFamA`, `p1bv_formFamK`: pull-back families in `a` and in `κ`, read on the parameter
  space `(λ, a) ∈ ℂ × ℂ^k` of the chart;
* **`p1bvT_exists_ops`**: the operator families `P1BvtOps` for `Θ_T`, near every `(λ₀, a₀)` with
  `0 < |a₀| < 1/2` and `P1TripLam l (κ₀ + λ₀)`: with `Hat₀`, `Spl₀` those of `Θ_a`,
  `Hat = V(κ)^* S_a^* (Θ_a⁻¹)^* Hat₀`, `Spl = Spl₀ Θ_a^* (S_a⁻¹)^* (V(κ)⁻¹)^*`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The normalization -/

/-- `M_{V(κ)}` as a diffeomorphism. -/
def p1bvVK (l κ : ℂ) : S2D := p1MAutDiffeo (p1MobAut (p1tsV1 l κ))

/-- **`Θ_T(a, κ) = S_a ∘ M_{V(κ)}`** as a diffeomorphism. -/
def p1bvThT (l a κ : ℂ) : S2D := (p1bvVK l κ).trans (p1tsS a)

lemma p1bvThT_apply (l a κ : ℂ) (y : S2) : p1bvThT l a κ y = p1tsTh l a κ y := rfl

/-- Holomorphic maps compose. -/
lemma p1bv_holo_trans {N₁ N₂ : S2D}
    (h₁ : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y).comp (jStdMap y) =
      (jStdMap (N₁ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y))
    (h₂ : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ y).comp (jStdMap y) =
      (jStdMap (N₂ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ y)) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) y).comp (jStdMap y) =
      (jStdMap ((N₁.trans N₂) y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) y) := by
  have hd : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ (N₁ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y) :=
    mfderiv_comp (I' := 𝓘(ℝ, E2)) y (N₂.contMDiff.mdifferentiableAt (by simp))
      (N₁.contMDiff.mdifferentiableAt (by simp))
  rw [hd]
  refine ContinuousLinearMap.ext fun v => ?_
  have e₁ := congrArg (fun L : E2 →L[ℝ] E2 => L v) (h₁ y)
  have e₂ := congrArg (fun L : E2 →L[ℝ] E2 => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y v)) (h₂ (N₁ y))
  exact (congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ (N₁ y)) e₁).trans e₂

lemma p1bv_holo_aut (Φ : HolAutS2) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MAutDiffeo Φ) y).comp (jStdMap y) =
      (jStdMap (p1MAutDiffeo Φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MAutDiffeo Φ) y) :=
  ContinuousLinearMap.ext fun v => (Φ.holo y v).symm

lemma p1bv_holo_S {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1tsS a) y).comp (jStdMap y) =
      (jStdMap (p1tsS a y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1tsS a) y) := by
  have e : p1tsS a = p1MAutDiffeo (p1tsSAut ha) := Diffeomorph.ext fun y => (p1tsSAut_φ ha y).symm
  rw [e]
  exact p1bv_holo_aut _ y

/-- **`Θ_T(a, κ)` is holomorphic** for `0 < |a| < 1/2`. -/
theorem p1bvThT_holo (l : ℂ) {a : ℂ} (ha : a ∈ t4kΛ) (κ : ℂ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvThT l a κ) y).comp (jStdMap y) =
      (jStdMap (p1bvThT l a κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvThT l a κ) y) :=
  p1bv_holo_trans (p1bv_holo_aut _) (p1bv_holo_S ha) y

/-! ## 2. Pull-back families on the parameter space of the chart -/

section Fam

variable {k : ℕ} (o : Fin k)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : E} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

local notation "VV" => ℂ × (Fin k → ℂ)

/-- `(λ, a) ↦ a_o`. -/
def p1bvAo : VV →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) o).comp
    (ContinuousLinearMap.snd ℝ ℂ (Fin k → ℂ))

lemma p1bvAo_apply (v : VV) : p1bvAo o v = v.2 o := rfl

/-- **The pull-back along a family of diffeomorphisms depending on `a_o`.** -/
theorem p1bv_formFamA {Nf : ℂ × S2 → S2} {N : ℂ → S2D}
    (hNf : ∀ a ∈ t4kΛ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (a, y))
    (hN : ∀ a ∈ t4kΛ, ∀ y, N a y = Nf (a, y)) {v₀ : VV} (h₀ : v₀.2 o ∈ t4kΛ) :
    ∃ B : Set VV, IsOpen B ∧ v₀ ∈ B ∧
      ∃ F : VV → ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono),
        (∀ n, IsScFam n VV _ _ B F) ∧
        ∀ v ∈ B, ∀ (ξ : Form E sphere3) (x : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ x →
          IsFormRep (A := A) (zwPull (N (v.2 o)) ξ) (F v 0 x) := by
  obtain ⟨B, hBo, hB, -, F, hF, hr⟩ := zq_exists_formFam (X := sphere3) rfl sphere3_chartsOnto
    (fun _ => rfl) isOpen_t4kΛ hNf hN A δ h0 hmono h₀
  exact ⟨p1bvAo o ⁻¹' B, hBo.preimage (p1bvAo o).continuous, hB, fun v => F (p1bvAo o v),
    fun n => (hF n).comp_clm (p1bvAo o) fun _ h => h, fun v hv ξ x hx => hr _ hv ξ x hx⟩

/-- **The pull-back along a family of diffeomorphisms depending on `κ₀ + λ`.** -/
theorem p1bv_formFamK (l κ₀ : ℂ) {Nf : ℂ × S2 → S2} {N : ℂ → S2D}
    (hNf : ∀ κ, P1TripLam l κ → ∀ y,
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    (hN : ∀ κ y, N κ y = Nf (κ, y)) {v₀ : VV} (h₀ : P1TripLam l (κ₀ + v₀.1)) :
    ∃ B : Set VV, IsOpen B ∧ v₀ ∈ B ∧
      ∃ F : VV → ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono),
        (∀ n, IsScFam n VV _ _ B F) ∧
        ∀ v ∈ B, ∀ (ξ : Form E sphere3) (x : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ x →
          IsFormRep (A := A) (zwPull (N (κ₀ + v.1)) ξ) (F v 0 x) := by
  obtain ⟨B, hBo, hB, -, F, hF, hr⟩ := zq_exists_formFam (X := sphere3) rfl sphere3_chartsOnto
    (fun _ => rfl) (p1cet_isOpen_lam l) (N := N) hNf (fun κ _ y => hN κ y) A δ h0 hmono h₀
  have e : ∀ v : VV, ContinuousLinearMap.fst ℝ ℂ (Fin k → ℂ) v + κ₀ = κ₀ + v.1 :=
    fun v => add_comm _ _
  refine ⟨{v | κ₀ + v.1 ∈ B}, hBo.preimage (continuous_const.add continuous_fst), hB,
    fun v => F (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℂ) v + κ₀),
    fun n => p1ts_isScFam_affine (hF n) (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℂ)) κ₀
      fun v hv => by
        change ContinuousLinearMap.fst ℝ ℂ (Fin k → ℂ) v + κ₀ ∈ B
        rw [e]; exact hv, fun v hv ξ x hx => ?_⟩
  have h := hr _ hv ξ x hx
  rw [← e v] at h ⊢
  exact h

end Fam

/-! ## 3. The operator families of the chart -/

section Ops

variable (C : NTChart sphTree2 ntCentre2) (As : SectionAtlas (E := E2) sphere3 ncMU)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (l κ₀ : ℂ)

/-- `(κ, y) ↦ M_{V(κ)}⁻¹(y)` is jointly smooth. -/
lemma p1bv_VKi_smooth {l κ : ℂ} (h : P1TripLam l κ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => p1MobInv (p1tsV1 l q.1) q.2) (κ, y) :=
  p1bv_cmdAt_mobInv (ContMDiffAt.comp (g := p1tsV1 l) (f := fun q : ℂ × S2 => q.1) (κ, y)
    (contMDiffAt_p1tsV1 h) contMDiffAt_fst) contMDiffAt_snd

/-- **The families of the hat gluing, the splitting and the pull-backs for `Θ_T`.** -/
theorem p1bvT_exists_ops (h1 : ∀ o, C.A.s0 o = 1) {v₀ : ℂ × (Fin sphTree2.k → ℂ)}
    (ha₀ : v₀.2 p1nbJ ∈ t4kΛ) (hκ : P1TripLam l (κ₀ + v₀.1)) :
    Nonempty (P1BvtOps C (As := As) δs h0s hmonos (fun v => v.2 p1nbJ)
      (fun v => p1bvThT l (v.2 p1nbJ) (κ₀ + v.1)) v₀) := by
  -- the four pull-backs, for forms with values in `E`
  have hS := fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] => p1bv_formFamA (p1nbJ) (p1nsCst E As) δs h0s hmonos
      (N := p1tsS) (fun _ h y => contMDiffAt_p1tsSf h y) (fun _ h y => p1tsS_eq_f h y) ha₀
  have hSi := fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] => p1bv_formFamA (p1nbJ) (p1nsCst E As) δs h0s hmonos
      (N := fun a => (p1tsS a).symm) (fun _ h y => contMDiffAt_p1tsSif h y)
      (fun _ h y => p1tsS_symm_eq_f h y) ha₀
  have hV := fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] => p1bv_formFamK (k := sphTree2.k) (p1nsCst E As) δs h0s hmonos l κ₀
      (N := p1bvVK l) (fun _ h y => contMDiffAt_p1tsMobV1 h y) (fun _ _ => rfl) hκ
  have hVi := fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] => p1bv_formFamK (k := sphTree2.k) (p1nsCst E As) δs h0s hmonos l κ₀
      (N := fun κ => (p1bvVK l κ).symm) (fun _ h y => p1bv_VKi_smooth h y) (fun _ _ => rfl) hκ
  obtain ⟨b₁, o₁, m₁, S₂, fS₂, rS₂⟩ := hS E2
  obtain ⟨b₂, o₂, m₂, S₃, fS₃, rS₃⟩ := hS E3
  obtain ⟨b₃, o₃, m₃, Si₂, fSi₂, rSi₂⟩ := hSi E2
  obtain ⟨b₄, o₄, m₄, Si₃, fSi₃, rSi₃⟩ := hSi E3
  obtain ⟨b₅, o₅, m₅, V₂, fV₂, rV₂⟩ := hV E2
  obtain ⟨b₆, o₆, m₆, V₃, fV₃, rV₃⟩ := hV E3
  obtain ⟨b₇, o₇, m₇, Vi₂, fVi₂, rVi₂⟩ := hVi E2
  obtain ⟨b₈, o₈, m₈, Vi₃, fVi₃, rVi₃⟩ := hVi E3
  obtain ⟨b₉, o₉, m₉, T, fT, rT⟩ := p1bv_formFamA (p1nbJ) (p1nsCst E2 As) δs h0s hmonos
    (N := p1nsTh 0) (fun _ h y => contMDiffAt_p1nsThf 0 h y) (fun _ h y => p1nsTh_eq_f 0 h y) ha₀
  obtain ⟨b₀, o₀, m₀, Ti, fTi, rTi⟩ := p1bv_formFamA (p1nbJ) (p1nsCst E2 As) δs h0s hmonos
    (N := p1nseThi 0) (fun _ h y => contMDiffAt_p1nseThif 0 h y)
    (fun _ h y => p1nseThi_eq_f 0 h y) ha₀
  obtain ⟨Bf, hBfo, hBf, hBfΛ, Fa, Ra, hFa, hRa, hFR⟩ := p1bu1_exists_fibFam
    (J₀ := p1ncJ0) (c0 := (0 : E2)) (c0' := (0 : E2)) (ContinuousLinearMap.ext fun v => p1ncJ0_sq v)
    (p1nsCst E2 As) δs h0s hmonos (p1bvA0 C) C.δ C.h0 C.hmono 0 (p1bvA0_std C)
    (fun j => h1 j) (p1bvA0_glue C) ha₀
  have of := hBfo.preimage (p1bvAo (p1nbJ)).continuous
  set B : Set (ℂ × (Fin sphTree2.k → ℂ)) := ((((b₁ ∩ b₂) ∩ (b₃ ∩ b₄)) ∩ ((b₅ ∩ b₆) ∩ (b₇ ∩ b₈))) ∩
    (b₉ ∩ b₀)) ∩ (p1bvAo (p1nbJ)) ⁻¹' Bf with hB
  have hBo : IsOpen B := ((((o₁.inter o₂).inter (o₃.inter o₄)).inter
    ((o₅.inter o₆).inter (o₇.inter o₈))).inter (o₉.inter o₀)).inter of
  have s₁ : B ⊆ b₁ := fun _ h => h.1.1.1.1.1
  have s₂ : B ⊆ b₂ := fun _ h => h.1.1.1.1.2
  have s₃ : B ⊆ b₃ := fun _ h => h.1.1.1.2.1
  have s₄ : B ⊆ b₄ := fun _ h => h.1.1.1.2.2
  have s₅ : B ⊆ b₅ := fun _ h => h.1.1.2.1.1
  have s₆ : B ⊆ b₆ := fun _ h => h.1.1.2.1.2
  have s₇ : B ⊆ b₇ := fun _ h => h.1.1.2.2.1
  have s₈ : B ⊆ b₈ := fun _ h => h.1.1.2.2.2
  have s₉ : B ⊆ b₉ := fun _ h => h.1.2.1
  have s₀ : B ⊆ b₀ := fun _ h => h.1.2.2
  have sf : B ⊆ (p1bvAo (p1nbJ)) ⁻¹' Bf := fun _ h => h.2
  have fF : ∀ n, IsScFam n _ _ _ B fun v => Fa (p1bvAo p1nbJ v) :=
    fun n => (hFa n).comp_clm (p1bvAo p1nbJ) sf
  have fR : ∀ n, IsScFam n _ _ _ B fun v => Ra (p1bvAo p1nbJ v) :=
    fun n => (hRa n).comp_clm (p1bvAo p1nbJ) sf
  have eΘ : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (v : ℂ × (Fin sphTree2.k → ℂ)) (ξ : Form E sphere3),
      zwPull (p1bvThT l (v.2 p1nbJ) (κ₀ + v.1)) ξ =
        zwPull (p1bvVK l (κ₀ + v.1)) (zwPull (p1tsS (v.2 p1nbJ)) ξ) :=
    fun E _ _ _ v ξ => zwPull_trans _ _ ξ
  have eΘi : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (v : ℂ × (Fin sphTree2.k → ℂ)) (ξ : Form E sphere3),
      zwPull (p1bvThT l (v.2 p1nbJ) (κ₀ + v.1)).symm ξ =
        zwPull (p1tsS (v.2 p1nbJ)).symm (zwPull (p1bvVK l (κ₀ + v.1)).symm ξ) :=
    fun E _ _ _ v ξ => zwPull_trans (p1tsS (v.2 p1nbJ)).symm (p1bvVK l (κ₀ + v.1)).symm ξ
  have hRr : ∀ v ∈ B, ∀ (φ : Form E2 sphere3) (x : (fibreBlocks (p1nsCst E2 As) δs h0s hmonos) 0),
      IsFormRep (A := p1nsCst E2 As) φ x →
        IsFormRep (A := p1bvA0 C) (p1bvtSpl (v.2 p1nbJ) (p1bvThT l (v.2 p1nbJ) (κ₀ + v.1)) φ)
          (Ra (v.2 p1nbJ) 0 (T v 0 (Si₂ v 0 (Vi₂ v 0 x)))) := by
    intro v hv φ x hx
    have h := (hFR _ (sf hv)).2.1 _ _ (rT v (s₉ hv) _ _ (rSi₂ v (s₃ hv) _ _
      (rVi₂ v (s₇ hv) φ x hx)))
    have e : zwPull (p1nseThi 0 (v.2 p1nbJ)) (zwPull (p1nsTh 0 (v.2 p1nbJ))
        (zwPull (p1tsS (v.2 p1nbJ)).symm (zwPull (p1bvVK l (κ₀ + v.1)).symm φ))) =
        zwPull (p1bvThT l (v.2 p1nbJ) (κ₀ + v.1)).symm φ := by
      rw [eΘi]
      exact p1bu1_pull_symm_pull (p1nsTh 0 (v.2 p1nbJ)) _
    rw [p1bu1Spl_eq_cut] at h
    exact Eq.mp (congrArg (fun ψ : Form E2 twoSpheres => IsFormRep (A := p1bvA0 C) ψ
      (Ra (v.2 p1nbJ) 0 (T v 0 (Si₂ v 0 (Vi₂ v 0 x)))))
      (congrArg (p1bu1Cut (v.2 p1nbJ)) e)) h
  refine ⟨{
    B := B
    open_B := hBo
    mem := ⟨⟨⟨⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩⟩, ⟨⟨m₅, m₆⟩, ⟨m₇, m₈⟩⟩⟩, ⟨m₉, m₀⟩⟩, hBf⟩
    Fa := fun v => (V₂ v).comp ((S₂ v).comp ((Ti v).comp (Fa (p1bvAo p1nbJ v))))
    Ra := fun v => (Ra (p1bvAo p1nbJ v)).comp ((T v).comp ((Si₂ v).comp (Vi₂ v)))
    Th := fun v => (V₃ v).comp (S₃ v)
    Ti := fun v => (Si₃ v).comp (Vi₃ v)
    hFa := fun n => IsScFam.comp hBo ((fV₂ n).mono s₅) (IsScFam.comp hBo ((fS₂ n).mono s₁)
      (IsScFam.comp hBo ((fTi n).mono s₀) (fF n)))
    hRa := fun n => IsScFam.comp hBo (fR n) (IsScFam.comp hBo ((fT n).mono s₉)
      (IsScFam.comp hBo ((fSi₂ n).mono s₃) ((fVi₂ n).mono s₇)))
    hTh := fun n => IsScFam.comp hBo ((fV₃ n).mono s₆) ((fS₃ n).mono s₂)
    hTi := fun n => IsScFam.comp hBo ((fSi₃ n).mono s₄) ((fVi₃ n).mono s₈)
    rFa := fun v hv ν x hν hx => ?_
    rRa := hRr
    mRa := fun v hv x hx => ?_
    rTh := fun v hv ξ x hx => ?_
    rTi := fun v hv ξ x hx => ?_ }⟩
  · have h := rV₂ v (s₅ hv) _ _ (rS₂ v (s₁ hv) _ _ (rTi v (s₀ hv) _ _
      ((hFR _ (sf hv)).1 ν x hν hx)))
    have e : zwPull (p1nseThi 0 (v.2 p1nbJ)) (p1bu1Hat 0 (v.2 p1nbJ) ν) =
        p1bu1Glu (v.2 p1nbJ) ν := by
      rw [p1bu1Hat_eq_glu]
      exact p1bu1_pull_symm_pull (p1nsTh 0 (v.2 p1nbJ)) _
    have h' : IsFormRep (A := p1nsCst E2 As) (zwPull (p1bvVK l (κ₀ + v.1))
        (zwPull (p1tsS (v.2 p1nbJ)) (p1bu1Glu (v.2 p1nbJ) ν))) _ := e ▸ h
    rw [← eΘ] at h'
    exact h'
  · have ha : v.2 p1nbJ ∈ t4kΛ := hBfΛ (sf hv)
    rw [fibreSpace_eq_formsSub] at hx ⊢
    obtain ⟨φ, hφ, hr⟩ := hx
    exact ⟨_, p1bvtSpl_anti (p1bvThT_holo l ha _) hφ, hRr v hv φ x hr⟩
  · have h := rV₃ v (s₆ hv) _ _ (rS₃ v (s₂ hv) ξ x hx)
    rw [← eΘ] at h
    exact h
  · have h := rSi₃ v (s₄ hv) _ _ (rVi₃ v (s₈ hv) ξ x hx)
    rw [← eΘi] at h
    exact h

end Ops

end GWMemoir
