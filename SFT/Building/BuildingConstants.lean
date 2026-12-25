import SFT.Building.BuildingNecks
import SFT.Building.NodalSplit
import SFT.Fredholm.ConstantSummand

/-!
# The necks of a building together with the asymptotic constants and the values at the nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, §11 (Theorem 11.3, stated there without proof), Definition 18.21;
HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 and §4.5 (Propositions 4.23, 4.25).

In `BuildingNecks` all sections vanish at the punctures and the nodal points. Here the finite-dimensional spaces are added: a space `C` of asymptotic constants at the punctures (`EndFields`), and
the values at the nodes, one vector of `T(ℝ × Q)` for each nodal pair (`EndBundle.nodVal`).

* `EndFields.constOp`, `EndFields.crFull_eq`: the operator with constants is `(c, x) ↦ D x + K c`. `EndFields.constPert`: it is of the form `ConstPert`, with any family with `T_{p₀} = D`.
* **`BuildingData.IsBuilding.exists_const_inverses`**: for a building of all classes, over any weight sequence, with all its necks: for every family
  `S_p(c, x) = (D + ∑ η'_e (L_e(p_e) - L_e(0)) ρ_e) x + Z x + K_p c + R_p(c, x)` as in `ConstPert`, the operator `S_{p₀}` is sc-Fredholm, and for `p` near `p₀` the operators `S_p` have uniform inverses
  modulo a finite-dimensional space on every level, and the index of the linearized operator on the sections with values at the nodes and with the constants `C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler

noncomputable section

namespace SFT

/-! ## 1. The operator with constants as a sum -/

namespace EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {ℓ : ℕ}

/-- The operator on the constants, `c ↦ cr X_c`. -/
def EndFields.constOp (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) : ScOperator (ScBanach.const C) (B.sp ℓ hℓ) :=
  (Z.crFull hB hA hℓ).comp ⟨fun m => ContinuousLinearMap.inl ℝ C ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m), fun m _ => Prod.ext rfl (map_zero ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))).incl m))⟩

theorem EndFields.crFull_eq (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m : ℕ) (c : C) (x : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) :
    Z.crFull hB hA hℓ m (c, x) = D m x + Z.constOp hB hA hℓ m c := by
  have h1 : Z.crFull hB hA hℓ m (0, x) = D m x := B.ev_inj fun y => by
    rw [crFull_ev, hD]
    refine congrArg (B.cr A · y) (funext fun z => ?_)
    rw [map_zero]; exact add_zero _
  have h2 : Z.crFull hB hA hℓ m (c, x) = Z.crFull hB hA hℓ m (0, x) + Z.crFull hB hA hℓ m (c, 0) := by
    refine Eq.trans ?_ (map_add (Z.crFull hB hA hℓ m) (0, x) (c, 0))
    exact congrArg (Z.crFull hB hA hℓ m) (Prod.ext (zero_add c).symm (add_zero x).symm)
  exact h2.trans (congrArg (· + _) h1)

/-- **The operator with constants and any family `T_p` with `T_{p₀} = D`** have the form `ConstPert`, with `Z = 0` and `R = 0`. -/
theorem EndFields.constPert (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) {P : Type*} [TopologicalSpace P] (p₀ : P)
    (T : P → ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)) (hD : ∀ m v y, B.ev hℓ m y (T p₀ m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    ∃ S : P → ScOperator ((ScBanach.const C).prod (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) (B.sp ℓ hℓ), (∀ m, S p₀ m = Z.crFull hB hA hℓ m) ∧ (∀ p m c x, S p m (c, x) = T p m x + Z.constOp hB hA hℓ m c) ∧
      ConstPert T ⟨fun _ => 0, fun _ _ => map_zero _⟩ (fun _ => Z.constOp hB hA hℓ) S p₀ := by
  let S : P → ScOperator ((ScBanach.const C).prod (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) (B.sp ℓ hℓ) := fun p => ((T p).comp (sndSc C _)).add ((Z.constOp hB hA hℓ).comp (fstSc C _))
  have hS : ∀ p m c x, S p m (c, x) = T p m x + Z.constOp hB hA hℓ m c := fun _ _ _ _ => rfl
  have h0 : ∀ m (x : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m), ScPlus.toScOperator (F := B.sp ℓ hℓ) ⟨fun _ => 0, fun _ _ => map_zero _⟩ m x = 0 := fun m x => map_zero ((B.sp ℓ hℓ).incl m)
  refine ⟨S, ?_, hS, fun m c => tendsto_const_nhds, fun m c x => by rw [hS, h0, add_zero], fun m => ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun p c x => by
    rw [hS, h0, add_zero, sub_self, norm_zero, zero_mul]⟩⟩
  exact fun m => ContinuousLinearMap.ext fun ⟨c, x⟩ => (hS p₀ m c x).trans (Z.crFull_eq hB hA hℓ hD m c x).symm

end EndSystem.EndBundle

/-! ## 2. A surface with necks -/

section System

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {ℓ : ℕ}

open EndSystem.EndBundle in
/-- **The operators on a noded surface with necks, with the constants and the values at the nodes.** `Q` are the data `Necks.Patch` for the operator `D` on the sections which vanish at the ends. -/
theorem EndSystem.EndBundle.EndFields.const_inverses (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) {P : Type*} [TopologicalSpace P] {p₀ : P} {𝒩 : Type}
    [Fintype 𝒩] {H : Necks P (sec B.isMatched_free (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.free.sp ℓ hℓ) 𝒩} {D : ScOperator (sec B.isMatched_free (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.free.sp ℓ hℓ)}
    (hD : ∀ m v y, B.free.ev hℓ m y (D m v) = B.free.cr A (fun z => sev B.isMatched_free (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (hF : IsScFredholm D)
    (hZ : ∀ m, (Z.crFull hB hA hℓ m).IsFredholm) (hQ : ∀ m, Nonempty (H.Patch D p₀ m)) (hL : ∀ m n, StronglyContAt (fun p => H.L n p m) p₀) :
    (∃ Z' K' S', (∀ m, S' p₀ m = (Z.withNodes hB hA).crFull B.isMatched_free hA.free hℓ m) ∧ ConstPert (H.op D p₀) Z' K' S' p₀) ∧
    ∀ (Z' : ScPlus _ _) (K' : P → ScOperator (ScBanach.const (C × B.nodVal)) (B.free.sp ℓ hℓ)) S', ConstPert (H.op D p₀) Z' K' S' p₀ →
      IsScFredholm (S' p₀) ∧ ∀ m,
        (∀ s : ScFredholmSplitting (S' p₀), ∃ c, 0 < c ∧ ∀ᶠ p in 𝓝 p₀, ∃ e : (((ScBanach.const (C × B.nodVal)).prod (sec B.isMatched_free (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))).levelSub s.X m ×
            (B.free.sp ℓ hℓ).levelSub s.C m) ≃L[ℝ] (B.free.sp ℓ hℓ) m,
          (∀ q, e q = S' p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ c ∧ ‖e.symm.toContinuousLinearMap‖ ≤ c) ∧
        ∀ᶠ p in 𝓝 p₀, (S' p m).IsFredholm ∧ fredholmIndex (S' p m) = fredholmIndex (Z.crFull hB hA hℓ m) := by
  have hop : H.op D p₀ p₀ = D := Necks.op_self _ _ _
  obtain ⟨S₀, g1, -, g2⟩ := (Z.withNodes hB hA).constPert B.isMatched_free hA.free hℓ p₀ (H.op D p₀) (by rw [hop]; exact hD)
  have hi : ∀ m, fredholmIndex (Z.crFull hB hA hℓ m) = fredholmIndex (D m) + finrank ℝ (C × B.nodVal) := fun m => by
    rw [Z.fredholmIndex_split hB hA hℓ m (hZ m), ← g1 m]
    exact ((Necks.constPert_isScFredholm g2 hF).2 m).2
  refine ⟨⟨_, _, S₀, g1, g2⟩, fun Z' K' S' hS => ?_⟩
  have k1 := Necks.constPert_isScFredholm hS hF
  refine ⟨k1.1, fun m => ?_⟩
  obtain ⟨R⟩ := hQ m
  have k2 := fun s => Necks.constPert_exists_uniform_inverse hS hF R (hL m) s
  refine ⟨fun s => (k2 s).1, ?_⟩
  obtain ⟨s⟩ := k1.1
  rw [hi]
  exact (k2 s).2

end System

/-! ## 3. The theorem for a building -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

theorem mapBundle_free {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q}
    (h : W.IsSmoothCylMap J.Jtilde a u) : mapBundle 𝒜 h.free = (mapBundle 𝒜 h).free := rfl

namespace BuildingData

variable {K : Type} [Finite K] {Y : K → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {d : WeightSequence J}
  {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ} (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 400000 in
open Classical EndSystem.EndBundle in
/-- **Uniform inverses for a building with all its necks, the constants and the values at the nodes.** Let the building be of class `(3 + m, δ_m)` for all `m`, `(δ_m)` any weight sequence, and let
`C` be any space of asymptotic constants. There are the necks as in `IsBuilding.exists_patching`, with the operator `D` on the sections which vanish at the ends, such that the following holds for every
family `S_p(c, x) = (D + ∑ η'_e (L_e(p_e) - L_e(0)) ρ_e) x + Z' x + K_p c + R_p(c, x)`, `c ∈ C ⊕ nodVal`, as in `ConstPert`: `S_{p₀}` is sc-Fredholm; for every splitting of `S_{p₀}` and on every level the
operators `S_p` on `X ⊕ C'` are isomorphisms for `p` near `p₀`, bounded together with their inverses; and the index of `S_p` is the index of the linearized operator with the constants `C` on the
sections with values at the nodes. Such families exist, with `S_{p₀}` the linearized operator itself. -/
theorem IsBuilding.exists_const_inverses [T2Space Q] (hn : 2 ≤ n) (hι : Fintype.card ι = finrank ℝ E) (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (𝔅 : BuildingDisks B) (h : B.punct.Finite)
    [Fintype (NodedSurface.sigma Y).nodes] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (Z : (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).EndFields (mapTerm 𝒜 B.a B.u) C) :
    ∃ (𝒮 : NeckSystem (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free (mapTerm 𝒜 B.a B.u) (NodedSurface.sigma Y).nodes ι) (h0 : ∀ e, 0 < 𝒮.δ e 0)
      (P : (NodedSurface.sigma Y).nodes → Type) (_ : ∀ e, TopologicalSpace (P e)) (p₀ : ∀ e, P e)
      (L : ∀ e, P e → ScOperator (pairSc (ℓ + 1) (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι)) (pairSc ℓ (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι)))
      (D : ScOperator (sec (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.sp ℓ hℓ)),
      (∀ e, s((𝒮.𝓔 e).x true, (𝒮.𝓔 e).x false) = e.1 ∧ ∀ b, (𝒮.𝓔 e).φ b = 𝔅.chart ((𝒮.𝓔 e).x b)) ∧ (∀ e, IsFilledNeck J (h0 e) (𝒮.hmono e) hℓ hβ (P e) (p₀ e) (L e)) ∧
        (∀ m v y, (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.ev hℓ m y (D m v) = (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.cr (mapTerm 𝒜 B.a B.u)
          (fun z => sev (isMatched_free _) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) ∧
        (∀ e, Nonempty (NeckMaps (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (𝒮.𝒯 e) hℓ (𝒮.h0 e) (𝒮.hmono e))) ∧
        ∀ M : ∀ e, NeckMaps (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (𝒮.𝒯 e) hℓ (𝒮.h0 e) (𝒮.hmono e),
        (∃ Z' K' S', (∀ m, S' p₀ m = (Z.withNodes (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _)).crFull (isMatched_free _) (isZeroOrder_mapTerm 𝒜 _).free hℓ m) ∧
          ConstPert ((𝒮.necks M L).op D p₀) Z' K' S' p₀) ∧
        ∀ (Z' : ScPlus _ _) (K' : (∀ e, P e) → ScOperator (ScBanach.const (C × (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).nodVal)) _) S', ConstPert ((𝒮.necks M L).op D p₀) Z' K' S' p₀ →
          IsScFredholm (S' p₀) ∧ ∀ m,
            (∀ s : ScFredholmSplitting (S' p₀), ∃ c, 0 < c ∧ ∀ᶠ p in 𝓝 p₀, ∃ e : (((ScBanach.const (C × (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).nodVal)).prod
                (sec (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h))) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))).levelSub s.X m ×
                  ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.sp ℓ hℓ).levelSub s.C m) ≃L[ℝ] ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)).free.sp ℓ hℓ) m,
              (∀ q, e q = S' p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ c ∧ ‖e.symm.toContinuousLinearMap‖ ≤ c) ∧
            ∀ᶠ p in 𝓝 p₀, (S' p m).IsFredholm ∧ fredholmIndex (S' p m) = fredholmIndex (Z.crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) := by
  have hp := IsBuilding.exists_patching 𝒜 hn hι hB 𝔅 h hℓ hβ
  rw [mapBundle_free 𝒜 (IsBuilding.isSmoothCylMap hB h)] at hp
  obtain ⟨𝒮, h0, P, tP, p₀, L, h1, h2, h3, h4⟩ := hp
  obtain ⟨h5, D, hD, hF, h6⟩ := h4 (isMatched_free (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h)))
  refine ⟨𝒮, h0, P, tP, p₀, L, D, h1, h2, hD, h5, fun M => ?_⟩
  exact EndSystem.EndBundle.EndFields.const_inverses Z (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ hD hF
    (fun m => ((EndSystem.EndBundle.EndFields.isScFredholm_of_ends Z (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ
      (isAsymptotic_mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h) (IsBuilding.hasOrbitEnds hB h))).2 m).1)
    (h6 M) fun m e => StronglyContAt.comap_eval p₀ e ((h3 e).strongly m)

end BuildingData

end SFT
