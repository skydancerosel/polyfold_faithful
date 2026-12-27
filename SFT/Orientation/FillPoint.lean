import SFT.Orientation.FillTgt
import SFT.Orientation.BuildingFrames
import SFT.Building.FilledFredholmAll

/-!
# The linearization of the filled section at points near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3, §18.4.

Let `f` be the filled section near a building `α` with interfaces and nodes, and let `p_i → α` be points with positive gluing parameters at all necks. The linearization `Df(p_i)` is compared with `(1 + ∑_n Q_n)(Df(α) + ∑_n A_n)`, where `A_n`, `Q_n` are the operators in the necks of
`NeckAlgebra`.

* `exists_read_deriv`: after the change of the target `Df(p_i)`, on the sections, is near the patched operator with the gluing parameters of `p_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- The restriction and extension maps at all necks. -/
abbrev AllMaps (𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))) : Type _ :=
  ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)

/-- The families of operators at all necks. -/
abbrev AllFam (X : ChartData δ) : Type :=
  ∀ j, VP X j → ScOperator (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E))))

/-- **The patched operator** on the decaying sections, on the level `0`: `D₀ + ∑_j η'_j (L_j(b) - L_j(0)) ρ_j + Z₀`. -/
def patOp {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))} (M : AllMaps (h := h) 𝒯) (L : AllFam X)
    (D₀ : ScOperator (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)) (Z₀ : ScPlus (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)) (b : PV X) : secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 :=
  HAdd.hAdd (α := secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (((pairSystem (h := h) 𝒯).necks M L).op D₀ 0 (evN X b) 0) (Z₀.toScOperator 0)

set_option maxHeartbeats 1000000 in
/-- **The linearization near a building, on the sections, is near the patched operator**, for a section which satisfies `IsReadSection`. `D₀` is the linearized operator of the building on the decaying sections, `Z₀` an sc⁺-operator. -/
theorem exists_read_deriv (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsReadSection Fc D f W s₂)
    {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))} {L : AllFam X} (hG : ∀ j, GluingFamily (𝒯 j) (cP X j) (L j)) (hMt : ∀ j, Matched C j (𝒯 j))
    {k₀ : ∀ j m, (pS X j) m} (hk₀ : ∀ j, ∃ h₀, ∀ m, (pS X j).toBase m (k₀ j m) = h₀) (hest : ∀ j, NeckData₁ C f j (𝒯 j) (L j) (k₀ j)) (M : AllMaps (h := h) 𝒯) :
    ∃ (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (_ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (_ : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
      (D₀ : ScOperator (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)) (_ : ∀ m v y, (mapBundle 𝒜 h.free).ev le_rfl m y (D₀ m v) = (mapBundle 𝒜 h.free).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (mapBundle 𝒜 h).isMatched_free (le_rfl.trans (Nat.le_succ 2)) m z v) y)
      (Z₀ : ScPlus (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)),
      ∀ {U : Set ((KSrc X 𝒜 h) 0)}, IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U → (∀ v ∈ U, kcen X 𝒜 h + v ∈ W) → ∀ {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 1}, Tendsto (fun i => (KSrc X 𝒜 h).toBase 1 (v i)) l (𝓝 0) →
        (∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 (v i) ∈ U) → (∀ᶠ i in l, ∀ z, twL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)) z = 0) →
        Tendsto (fun i => ‖scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) (v i) ∘L secJ Φ -
          (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L patOp M L D₀ Z₀ (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)))‖) l (𝓝 0) := by
  obtain ⟨Φ, hΦ, hp, hv⟩ := exists_neckProj (𝒜 := 𝒜) (h := h) 𝒯
  choose h₀ hh₀ using hk₀
  let χ : Pr X.B → ℝ → ℝ := fun j s => X.β (s - -((𝒯 j).s₀ + 3))
  have hχ : ∀ i, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 i).s₀ (χ i) := fun i => (isNeckProfile_cutoff X.hβ (𝒯 i).s₀).1
  obtain ⟨x₀, hx, hxn⟩ := exists_endSec M hh₀
  have hx₀ : ∀ m, (secFS 𝒜 h).incl m (x₀ (m + 1)) = x₀ m := fun m => (secFS 𝒜 h).toBase_injective m (by rw [← ScScale.toBase_succ]; exact (hx (m + 1)).trans (hx m).symm)
  choose σ₃ hσ₃ using fun j => hest j 𝒯 L rfl rfl hMt M χ hχ ⟨_, (isNeckProfile_cutoff X.hβ (𝒯 j).s₀).2⟩ x₀ ⟨_, fun m => (hxn j m).toBase' (by norm_num) (by linarith [(𝒯 j).one_le])⟩ Φ hΦ hp hv
  obtain ⟨σ₁, hσ₁⟩ := Finite.exists_le σ₃
  obtain ⟨σ₂, hσ₂⟩ := coreEstimates_of_matched hB hf 𝒯 hMt M χ hχ x₀ hx₀ Φ hΦ hp hv
  obtain ⟨D₀, hD⟩ := exists_crOp (B := mapBundle 𝒜 h.free) (mapBundle 𝒜 h).isMatched_free (isZeroOrder_mapTerm 𝒜 h.free) le_rfl
  obtain ⟨Z₀, hZ₀⟩ := exists_hasDerivAt_filN M hx₀ hχ hf hΦ hp (rest_smooth hB) ((hf.smooth 0).mem_smooth ⟨hf.cen_mem, fun _ => le_refl (0 : ℝ)⟩ (kcen_smooth X 𝒜 h)) hD
  obtain ⟨σ₀, hσ₀⟩ := (pairSystem (h := h) 𝒯).exists_constFamilyOver (C := CV X 𝒜 h) M (evN_mem X) hG (isPartialQuadrant_pvQ X) D₀ Z₀ (pv₀ X) rfl
  obtain ⟨k, -, hk⟩ := hσ₀ (max σ₀ (max σ₁ σ₂)) (le_max_left _ _) (fun m => filN M χ x₀ Φ f m) (filN_level M hx₀ hχ hf hΦ) hZ₀ (hσ₂ _ ((le_max_right _ _).trans (le_max_right _ _)))
    fun m j => hσ₃ j _ ((hσ₁ j).trans ((le_max_left _ _).trans (le_max_right _ _))) m
  refine ⟨Φ, hΦ, hp, D₀, hD, Z₀, fun {U} hU hUW {I} {l} {v} hv0 hvU htw => ?_⟩
  have h0 : Contracts (filN M χ x₀ Φ f 0) (fun b => (k 0).coprod (patOp M L D₀ Z₀ b.1)) (pv₀ X) :=
    (funext fun b : ↥(pvQ X) => constZ_eq (((pairSystem (h := h) 𝒯).necks M L).op D₀ 0 (evN X b.1)) Z₀ k 0) ▸ hk 0
  exact tendsto_scDeriv_secJ M hx₀ hχ hΦ hf hU hUW (S := patOp M L D₀ Z₀) h0 hv0 hvU htw

end SFT.Filler
