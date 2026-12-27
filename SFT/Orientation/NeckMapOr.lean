import SFT.Orientation.NeckLawStack
import SFT.Orientation.NeckGluedHyp
import SFT.Orientation.NeckGlueFree
import SFT.Orientation.NeckGluedChart
import SFT.Orientation.NeckCstFields
import SFT.Orientation.ChartIndep
import SFT.Orientation.OrbitLoc
import SFT.Orientation.MapUnion
import SFT.Orientation.StackRead

/-!
# The orientation of a glued map

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §2 and §3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

The surface `X'` with the map `(a', u')` is obtained from `X` and `(a, u)` by long necks between pairs of punctures `(x⁻_i, x⁺_i)` over the same periodic orbits `P_i`, `x⁺_i` positive and `x⁻_i` negative. The orientations of the periodic orbits are chosen once, by `𝔉 : OrbitFrames`.

* `NeckSurf.GlueS.shear`: the gluing map of the sections after `(k, ξ) ↦ (k, ξ + σ k)`, with `σ k` zero in the necks, belongs to the constants `β + σ`.
* `NeckSurf.allEnds`: the punctures of `X'` as punctures of `X`.
* `OrbitFrames.endCast_endO_pos`, `OrbitFrames.endCast_endO_neg`: the orientations of the two ends of a pair are `o_P` and the opposite one.
* `cstsOr`: the complex orientation of the constants at the pairs.
* **`NeckSurf.mapOr_glued`**: the gluing takes `mapOr` of `(a, u)`, for the order which ends with the pairs, to `mapOr` of `(a', u')`; the coordinates at the punctures of `X'` may be any with the same markers. **`NeckSurf.mapOr_glued_perm`**: for any order of the punctures of `X`, with the Koszul sign for the parities of the orbits. **`NeckSurf.mapOr_glued_floors`**: for two floors, the upper one first. **`NeckSurf.read_glued_floors`**: the same, read by stabilizations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-- Short names for the completeness of the spaces of constants. -/
theorem completeSpace_kerLoops {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)} [FiniteDimensional ℝ (kerLoops J S)] : CompleteSpace (kerLoops J S) := FiniteDimensional.complete ℝ _

/-! ## 1. The gluing map after a shear -/

namespace NeckSurf

section Shear

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {M : ℕ} {V : Fin M → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : Fin M → ℝ} {N : NeckSurf a Φ J R} {ℓ m : ℕ} {δ : Fin M → ℝ} {hδ : ∀ i, 0 ≤ δ i}
  {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)]
  {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1} {μ : Fin M → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i))
  {β σ : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m}

include hl in
/-- **The gluing map after the shear** `(k, ξ) ↦ (k, ξ + σ k)`, for sections `σ k` which vanish in the necks. -/
theorem GlueS.shear {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ} (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T)
    (hσ : ∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0) : N.GlueS hδ hB hB' hℓ eδ hM lam (β + σ) ((cstShear σ).trans T) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have key : ∀ (x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) c i q, R i - 6 < (pos c (R i) q).1 →
      Mdl.val hk (cmp c (SFT.Orientation.B _ _ (hδ i) (R i) (N.nx hδ hB hℓ eδ i (cstShear σ x)).1)) q = Mdl.val hk (cmp c (SFT.Orientation.B _ _ (hδ i) (R i) (N.nx hδ hB hℓ eδ i x).1)) q := fun x c i q hq => by
    refine (N.val_ny hδ hB hℓ eδ c i (x.2 + σ x.1) hq).trans (Eq.trans ?_ (N.val_ny hδ hB hℓ eδ c i x.2 hq).symm)
    rw [map_add, hσ _ c i _ ((ed_mem_cap hq).2 hq), add_zero]
  have key1 : ∀ x i (p : ℝ × ℝ), -3 < p.1 → _ := fun x i p hp => key x true i p ((pos_bd'.1 rfl).2 (by linarith))
  have key2 : ∀ x i (p : ℝ × ℝ), p.1 < 3 → _ := fun x i p hp => key x false i p ((pos_bd'.2 rfl).2 (by linarith))
  have core : ∀ x, ∀ y ∈ a.τ.source, sev hB' (hℓ.trans (Nat.le_succ ℓ)) m y (T (cstShear σ x)).1 = sev hB (hℓ.trans (Nat.le_succ ℓ)) m (a.τ y) (x.2 + (β + σ) x.1) := fun x y hy => by
    rw [hT.core _ y hy, cstShear_apply]
    exact congrArg _ (by rw [_root_.add_apply, add_assoc, add_comm (σ x.1)])
  refine ⟨core, fun x i q hq => ?_, fun x i => ?_⟩
  · by_cases hq1 : |q.1| < 3
    · refine (hT.neck (cstShear σ x) i q hq).trans (congrArg _ ?_)
      exact totL_fst_congr hk hM (hl i) (R := R i) (x := N.nx hδ hB hℓ eδ i (cstShear σ x)) (x' := N.nx hδ hB hℓ eδ i x) rfl (key1 x i) (key2 x i) hq1
    · have h1 : ∃ c, (pos c (R i) q).1 < R i - 1 := by
        rcases le_abs.1 (not_lt.1 hq1) with h | h
        · exact ⟨false, (pos_bd.2 rfl).2 (by linarith)⟩
        · exact ⟨true, (pos_bd.1 rfl).2 (by linarith)⟩
      obtain ⟨c, hc⟩ := h1
      have h2 := lt_pos (R := R) (i := i) hq c
      obtain ⟨c0, c1, -⟩ := N.core c i q h2 hc
      refine Eq.trans ?_ (hT.neck x i q hq)
      have h3 : ∀ y, y = N.ed c i q → sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (x.2 + (β + σ) x.1) = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (x.2 + β x.1) := by
        rintro _ rfl
        rw [map_add, map_add, _root_.add_apply, map_add, hσ _ c i _ ((ed_mem_cap h2).2 h2), add_zero]
      exact (core x _ c0).trans ((h3 _ c1).trans (hT.core x _ c0).symm)
  · refine (hT.anti (cstShear σ x) i).trans ?_
    exact totL_snd_congr hk hM (hl i) (R := R i) (x := N.nx hδ hB hℓ eδ i (cstShear σ x)) (x' := N.nx hδ hB hℓ eδ i x) (key1 x i) (key2 x i)

/-- The sections `β + σ` have the same values in the necks. -/
theorem IsCst.add (hβ : N.IsCst hB hℓ β) (hσ : ∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0) : N.IsCst hB hℓ (β + σ) := fun k b i q h1 h2 => by
  rw [_root_.add_apply, map_add, hσ k b i _ ((ed_mem_cap h1).2 h1), add_zero, hβ k b i q h1 h2]

variable (N) in
/-- **The punctures of `X'`**, as punctures of `X`. -/
def allEnds : FreeEnds a where
  f := ⟨fun i => ⟨a.τ i.1, (N.Γ_iff _ (source_of_Γ (N := N) i.2)).1 i.2⟩, fun i j e => Subtype.ext (a.τ.injOn (source_of_Γ (N := N) i.2) (source_of_Γ (N := N) j.2) (congrArg Subtype.val e))⟩
  mem i := source_of_Γ (N := N) i.2
  eq _ := rfl

theorem allEnds_ne (i : W'.Γ) (b : Bool) (j : Fin M) : (N.allEnds.f i).1 ≠ (Φ b j).x := fun h =>
  (N.target _).2 ⟨b, j, x_mem_ccap b j _⟩ (by rw [← h]; exact a.τ.map_source (source_of_Γ (N := N) i.2))

/-- **Every puncture of `X` belongs to a pair or is a puncture of `X'`.** -/
theorem allEnds_or (y : W.Γ) : (∃ i, N.allEnds.f i = y) ∨ ∃ b j, (Φ b j).x = y.1 := by
  by_cases h : y.1 ∈ a.τ.target
  · exact Or.inl ⟨⟨a.τ.symm y.1, (N.Γ_iff _ (a.τ.map_target h)).2 (by rw [a.τ.right_inv h]; exact y.2)⟩, Subtype.ext (a.τ.right_inv h)⟩
  · obtain ⟨b, j, hj⟩ := (N.target _).1 h
    exact Or.inr ⟨b, j, (cap_pt (N := N) (ccap_sub_cap (by linarith) hj) (Or.inl y.2)).symm⟩

include N in
theorem eq_of_x_eq {b : Bool} {i : Fin M} {b' : Bool} {i' : Fin M} (h : (Φ b i).x = (Φ b' i').x) : b = b' ∧ i = i' := by
  by_contra hc
  have h1 : ∀ b i, (Φ b i).x ∈ cap (Φ b i) (R i - 6) := fun b i => ⟨(Φ b i).hφ.1, by rw [(Φ b i).hφ.2.1, norm_zero]; exact Real.exp_pos _⟩
  exact disjoint_left.1 (N.sep b i b' i' fun e => hc ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩) (h1 b i) (h ▸ h1 b' i')

end Shear

end NeckSurf

/-! ## 2. The ends of a pair -/

namespace OrbitFrames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) {s : Prop} [Decidable s] {P P' : orbits H} {δ' : ℝ}

/-- **The orientation at the positive end of a pair** is `o_P`, with the name `δ'` for the weight. -/
theorem endCast_endO_pos (hs : s) (hk : 2 ≤ k) (hδ : d.δ (some P) = δ') (a₀ : CapGap (stdCS (n - 1)) (𝔉.loop P) δ') (ca : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝔉.loop P)) δ') (hS : 𝔉.endLoop s P = sumSmLoop (𝔉.loop P)) :
    endCast (𝔉.gapE s P) ca rfl hS hδ (𝔉.endO s P hk) = sumOr hk a₀ ca (endCast (𝔉.gap P) a₀ rfl rfl hδ (𝔉.o P)) := by
  subst hδ
  rw [endO, dif_pos hs]
  exact endCast_endCast _ _ _ _ _ _ _ _ _ _

/-- **The orientation at the negative end of a pair** is the opposite of `o_P`. -/
theorem endCast_endO_neg (hs : ¬ s) (hk : 2 ≤ k) (hP : P' = P) (hδ : d.δ (some P) = δ') (hδ' : d.δ (some P') = δ') (a₀ : CapGap (stdCS (n - 1)) (𝔉.loop P) δ') (b₀ : CapGap (stdCS (n - 1)) (𝔉.loop P).neg δ') (z₀ : CapGap (stdCS (n - 1)) (Mdl.zeroLoop (GWMemoir.StdE (n - 1))) δ')
    (hg : ∀ μ ∈ specSet (Fredholm.asymOp (stdCS (n - 1)) (𝔉.loop P).1), δ' < |μ|) (cn : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝔉.loop P).neg) δ') (cb : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝔉.loop P)).neg δ') (hS : 𝔉.endLoop s P' = (sumSmLoop (𝔉.loop P)).neg) :
    endCast (𝔉.gapE s P') cb rfl hS hδ' (𝔉.endO s P' hk) = loopOr cn cb rfl (sumSmLoop_neg (𝔉.loop P)) (sumOr hk b₀ cn (negOr hk a₀ b₀ z₀ hg (endCast (𝔉.gap P) a₀ rfl rfl hδ (𝔉.o P)))) := by
  subst hP hδ
  rw [endO, dif_neg hs]
  exact endCast_endCast _ _ _ _ _ _ _ _ _ _

end OrbitFrames

/-- **The complex orientation of the constants at the pairs**, for loops which are `0 ⊕ S_i`. -/
def cstsOr {M : ℕ} {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀] {J₀ : ComplexStr V₀} {S : Fin M → SmLoop (SumV V₀)} [∀ i, FiniteDimensional ℝ (kerLoops (sumCS J₀) (S i).1)] {S₀ : Fin M → SmLoop V₀}
    (hS : S = fun i => sumSmLoop (S₀ i)) (h0 : ∀ i, (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ (S₀ i).1)) : Or (zK (NeckSurf.Csts (fun _ : Fin M => sumCS J₀) S)) := by
  subst hS
  haveI : ∀ i, CompleteSpace (kerLoops (sumCS J₀) (sumSmLoop (S₀ i)).1) := fun i => FiniteDimensional.complete ℝ _
  exact piK fun i => cstOr (h0 i)

/-! ## 3. The orientation of the glued map -/

namespace NeckSurf

attribute [local instance 2000] completeSpace_kerLoops

section Maps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : Q → ι → ℝ} {𝒜 : Ambient J Ψ}
  {a : X.S → ℝ} {u : X.S → Q} {a' : X'.S → ℝ} {u' : X'.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} {h' : W'.IsSmoothCylMap J.Jtilde a' u'} {ℓ m : ℕ}
  [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ]
  {s : SurfLoc (mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (mapTerm 𝒜 a' u')} {c : X.S → ℝ} (hc : IsLocallyConstant c) (ha : ∀ y ∈ s.τ.source, y ∉ W'.pts → a' y = a (s.τ y) + c (s.τ y)) (hu : ∀ y ∈ s.τ.source, y ∉ W'.pts → u' y = u (s.τ y))
  {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) {M : ℕ} {R : Fin M → ℝ} {δ : Fin M → ℝ}
  {Φ : Bool → Fin M → (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)} {N : NeckSurf s Φ (fun _ => sumCS (stdCS (n - 1))) R} {x : Bool → Fin M → W.Γ} (L : EndFrames 𝒜 h 𝒪) (hL : ∀ b i, L.Θ (x b i) = Φ b i)
  (h1 : ∀ i, 𝒪.ε (x true i) = 1) (h2 : ∀ i, 𝒪.ε (x false i) = -1) (hP : ∀ i, 𝒪.at_ (x false i) = 𝒪.at_ (x true i))
  {S : Fin M → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S i).1)] (hS : S = fun i => sumSmLoop (𝔉.loop (𝒪.at_ (x true i)))) (h0 : ∀ i, (0 : ℝ) ∉ specSet (Fredholm.asymOp (stdCS (n - 1)) (𝔉.loop (𝒪.at_ (x true i))).1))
  {hδ : ∀ i, 0 ≤ δ i} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {hp : ∀ i, 0 < δ i} {gap : ∀ i, ∀ ν ∈ specSet (Fredholm.asymOp (sumCS (stdCS (n - 1))) (S i).1), |ν| ≤ δ i → ν = 0}

set_option maxHeartbeats 1600000 in
include hc ha hu hL h1 h2 hP in
/-- **The orientation of a glued map.** `l` is the order of the punctures of `X'` and `w` the order of the punctures of `X` which has the pairs `x⁻_i x⁺_i`, `i` increasing, in front of the punctures of `X'` in the order of `l`. The orientations of both operators are `mapOr`, with the same orientations of the orbits.
The coordinates `𝒪'` at the punctures of `X'` have the same markers as those of `𝒪`. The sections `β k` of the constants vanish on a neighbourhood `Z` of the punctures of `X'`. -/
theorem mapOr_glued (w₀ : N.Wide) (hR : ∀ i, 7 ≤ R i) {𝒪' : OrbitData W' J a' u'} (hU' : 𝒪'.Uses 𝔉 m) (hϑ : ∀ i, Angle (s.τ.trans (𝒪.φ (N.allEnds.f i))) (𝒪'.φ i) 0)
    {β : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst (isMatched_mapBundle 𝒜 h) hℓ β) {Z : Set X.S} (hZ : IsOpen Z) (hZ1 : ∀ i, (N.allEnds.f i).1 ∈ Z) (hZ0 : ∀ y ∈ Z, ∀ k, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y (β k) = 0)
    {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (S i).1} (hlam : lam = fun i => avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) (hδ i) (S i).2.2)
    {T : (Csts (fun _ => sumCS (stdCS (n - 1))) S × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) S (ℓ + m + 1) hδ}
    (hT : N.GlueS hδ (isMatched_mapBundle 𝒜 h) (isMatched_mapBundle 𝒜 h') hℓ eδ hM lam β T)
    {T' : (((mapBundle 𝒜 h).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 h').sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) hδ} (hT' : N.GlueF hδ hℓ eδ hM T')
    {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 h).sp ℓ hℓ) m)} (t : Near T T' (colsOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)) (prodOp (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m) (antiAll (J := fun _ => sumCS (stdCS (n - 1))) (hδ := hδ) (S := S) hp gap (ℓ + m))))
    {l : List W'.Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) {w : List W.Γ} (hw : w.Nodup) (hw' : ∀ i, i ∈ w) (e : w.reverse = l.reverse.map N.allEnds.f ++ pairList x) :
    mapOr 𝒜 h' hℓ hU' hl hl' = totGlueOr t isIso_antiAll (colsOr c₀ (cstsOr hS h0) (mapOr 𝒜 h hℓ hU hw hw')) := by
  obtain rfl : Φ = fun b i => L.Θ (x b i) := funext fun b => funext fun i => (hL b i).symm
  subst hS hlam
  have hk : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right ℓ m)
  have dδ : ∀ b i, d.δ (some (𝒪.at_ (x b i))) = δ i := fun b i => (hU.w_eq (x b i)).trans ((congrArg (W.w m) (L.at_x (x b i)).symm).trans (eδ b i))
  -- the weights at the pairs
  have a₀ : ∀ i, CapGap (stdCS (n - 1)) (𝔉.loop (𝒪.at_ (x true i))) (δ i) := fun i => dδ true i ▸ 𝔉.gap _
  have b₀ : ∀ i, CapGap (stdCS (n - 1)) (𝔉.loop (𝒪.at_ (x true i))).neg (δ i) := fun i => dδ true i ▸ 𝔉.gap_neg _
  have d2 : ∀ i, δ i < 2 * Real.pi := fun i => (a₀ i).lt
  have hg : ∀ i, ∀ μ ∈ specSet (Fredholm.asymOp (stdCS (n - 1)) (𝔉.loop (𝒪.at_ (x true i))).1), δ i < |μ| := fun i => dδ true i ▸ 𝔉.spec _
  have hg' : ∀ i, ∀ μ ∈ specSet (Fredholm.asymOp (stdCS (n - 1)) (𝔉.loop (𝒪.at_ (x true i))).neg.1), δ i < |μ| := fun i => dδ true i ▸ 𝔉.spec_neg _
  have z₀ : ∀ i, CapGap (stdCS (n - 1)) (Mdl.zeroLoop (GWMemoir.StdE (n - 1))) (δ i) := fun i => capGap_zero (hp i) (d2 i)
  have ca : ∀ i, CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝔉.loop (𝒪.at_ (x true i)))) (δ i) := fun i => CapGap.sum (hp i) (d2 i) (hg i)
  have cn : ∀ i, CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝔉.loop (𝒪.at_ (x true i))).neg) (δ i) := fun i => CapGap.sum (hp i) (d2 i) (hg' i)
  have cb : ∀ i, CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝔉.loop (𝒪.at_ (x true i)))).neg (δ i) := fun i => dδ true i ▸ 𝔉.gapS_neg _
  have zS : ∀ i, CapGap (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))) (δ i) := fun i => capGap_zero (hp i) (d2 i)
  -- the loops at the pairs
  have n2 : ∀ i, ¬ 𝒪.ε (x false i) = 1 := fun i => by rw [h2]; norm_num
  classical
  have l1 : ∀ i, 𝔉.endLoop (𝒪.ε (x true i) = 1) (𝒪.at_ (x true i)) = sumSmLoop (𝔉.loop (𝒪.at_ (x true i))) := fun i => if_pos (h1 i)
  have l2 : ∀ i, 𝔉.endLoop (𝒪.ε (x false i) = 1) (𝒪.at_ (x false i)) = (sumSmLoop (𝔉.loop (𝒪.at_ (x true i)))).neg := fun i => (if_neg (n2 i)).trans (by rw [hP i])
  have hloop : ∀ b i, (L.Θ (x b i)).loop = lp (fun i => sumSmLoop (𝔉.loop (𝒪.at_ (x true i)))) b i := fun b i => by
    refine (L.loop_eq hU (x b i)).symm.trans ?_
    cases b
    · exact l2 i
    · exact l1 i
  -- the punctures which are not in the pairs
  let O : Set X.S := Z ∩ N.away
  have hO : IsOpen O := hZ.inter N.isOpen_away
  have hO1 : ∀ b i, Disjoint (cap (L.Θ (x b i)) (R i - 6)) O := fun b i => (N.disjoint_away b i).mono_right inter_subset_right
  have hOf : ∀ i, (N.allEnds.f i).1 ∈ O := fun i => ⟨hZ1 i, w₀.away_of_Γ (N.allEnds.f i).2 (s.τ.map_source (N.allEnds.mem i))⟩
  obtain ⟨bv, b1, b2⟩ := hβ.exists_cstFields
  have hO2 : ∀ y ∈ O, ∀ k, bv y k = 0 := fun y hy k => by rw [b2 y (fun b i hb => disjoint_left.1 (hO1 b i) hb hy) k, hZ0 y hy.1 k]
  let e' : FreeEnds (s.shr hO) := ⟨N.allEnds.f, fun i => ⟨N.allEnds.mem i, hOf i⟩, fun _ => rfl⟩
  obtain ⟨𝒞, hC⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) L.pf (N := fun y => if y.1 ∈ (s.shr hO).τ.target then (s.shr hO).τ.target else univ) fun y => by
    split_ifs with hy
    · exact (s.shr hO).τ.open_target.mem_nhds hy
    · exact univ_mem
  have ht : ∀ i, (e'.f i).1 ∈ (s.shr hO).τ.target := fun i => (s.shr hO).τ.map_source (e'.mem i)
  have hinj : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i' := fun b i b' i' hx => N.eq_of_x_eq (by rw [hx])
  -- the orbit data at the punctures of `X'`
  let L' := L.loc (s := s.shr hO) hc (fun y hy => ha y hy.1) (fun y hy => hu y hy.1) e'
  have hU₁ := hU.loc (s.shr hO) hc (fun y hy => ha y hy.1) (fun y hy => hu y hy.1) e'
  obtain ⟨𝒞', -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h') (hℓ := hℓ) (m := m) (𝓕 := L'.pf) (N := fun _ => univ) fun _ => univ_mem
  have hr := L.mapOr_spec hℓ hU hw hw' 𝒞
  rw [e] at hr
  have g := N.isSurfOr_glue_sum (J₀ := fun _ => stdCS (n - 1)) (S₀ := fun i => 𝔉.loop (𝒪.at_ (x true i))) (hx := L.at_x) (hU := L.mem) (isCxMatched_mapBundle 𝒜 h) (isCxMatched_mapBundle 𝒜 h') (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (isZeroOrder_mapTerm 𝒜 h') (exists_mapFrame 𝒜 h' 𝒪'.hasOrbitEnds) 𝒞 (L.ends hU hk) a₀ b₀ z₀ hg ca cn cb eδ hloop h0 zS hinj hR hk gap
    (fun i => endCast (𝔉.gap (𝒪.at_ (x true i))) (a₀ i) rfl rfl (dδ true i) (𝔉.o (𝒪.at_ (x true i))))
    (fun i => (endCast_endCast _ _ _ _ _ _ _ _ _ _).trans (𝔉.endCast_endO_pos (h1 i) hk (dδ true i) (a₀ i) (ca i) (l1 i)))
    (fun i => (endCast_endCast _ _ _ _ _ _ _ _ _ _).trans (𝔉.endCast_endO_neg (n2 i) hk (hP i) (dδ true i) (dδ false i) (a₀ i) (b₀ i) (z₀ i) (hg i) (cn i) (cb i) (l2 i)))
    b1 hT hT' hO hO1 hO2 e' (fun i => (hC _).1.trans (if_pos (ht i)).subset) (fun i => (hC _).2.trans (if_pos (ht i)).subset) (fun i b j hx => allEnds_ne (N := N) i b j ((congrArg Subtype.val hx).trans (L.at_x _).symm))
    (fun y => (allEnds_or (N := N) y).imp id fun ⟨b, j, hj⟩ => ⟨b, j, Subtype.ext ((L.at_x _).symm.trans hj)⟩) c₀ t (fun i => List.mem_reverse.2 (hl' i)) hr 𝒞'
  have he : e'.ends hℓ (L.ends hU hk) = L'.ends hU₁ hk := L.ends_loc (s := s.shr hO) hc (fun y hy => ha y hy.1) (fun y hy => hu y hy.1) e' hℓ hU hk
  replace g := he ▸ g
  refine (mapOr_marker (𝒜 := 𝒜) (h := h') hl hl' hU₁ hU' hϑ).trans ?_
  exact (L'.eq_mapOr hℓ hU₁ hl hl' 𝒞' g).symm

set_option maxHeartbeats 1600000 in
include hc ha hu hL h1 h2 hP in
/-- **The orientation of a glued map, for any order of the punctures and any sections of the constants.** `σ k` vanishes in the necks and `β k + σ k` near the punctures of `X'`; the sign is the Koszul sign from the order `w` to the order `l` with the pairs in front. The gluing map belongs to `β`. -/
theorem mapOr_glued_perm (w₀ : N.Wide) (hR : ∀ i, 7 ≤ R i) {𝒪' : OrbitData W' J a' u'} (hU' : 𝒪'.Uses 𝔉 m) (hϑ : ∀ i, Angle (s.τ.trans (𝒪.φ (N.allEnds.f i))) (𝒪'.φ i) 0)
    {β σ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst (isMatched_mapBundle 𝒜 h) hℓ β) (hσ : ∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0)
    {Z : Set X.S} (hZ : IsOpen Z) (hZ1 : ∀ i, (N.allEnds.f i).1 ∈ Z) (hZ0 : ∀ y ∈ Z, ∀ k, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y ((β + σ) k) = 0)
    {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (S i).1} (hlam : lam = fun i => avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) (hδ i) (S i).2.2)
    {T : (Csts (fun _ => sumCS (stdCS (n - 1))) S × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) S (ℓ + m + 1) hδ}
    (hT : N.GlueS hδ (isMatched_mapBundle 𝒜 h) (isMatched_mapBundle 𝒜 h') hℓ eδ hM lam β T)
    {T' : (((mapBundle 𝒜 h).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 h').sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) hδ} (hT' : N.GlueF hδ hℓ eδ hM T')
    {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 h).sp ℓ hℓ) m)} (t : Near T T' (colsOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)) (prodOp (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m) (antiAll (J := fun _ => sumCS (stdCS (n - 1))) (hδ := hδ) (S := S) hp gap (ℓ + m))))
    {l : List W'.Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) {w : List W.Γ} (hw : w.Nodup) (hw' : ∀ i, i ∈ w) (e : w.reverse.Perm (l.reverse.map N.allEnds.f ++ pairList x)) :
    mapOr 𝒜 h' hℓ hU' hl hl' = totGlueOr t isIso_antiAll (colsOr c₀ (cstsOr hS h0) (sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) w.reverse (l.reverse.map N.allEnds.f ++ pairList x)) (mapOr 𝒜 h hℓ hU hw hw'))) := by
  have p : w.Perm (l.reverse.map N.allEnds.f ++ pairList x).reverse := (List.reverse_perm w).symm.trans (e.trans (List.reverse_perm _).symm)
  have q := mapOr_perm 𝒜 h hℓ hU hw hw' p
  rw [List.reverse_reverse] at q
  rw [← q]
  have av := fun i => isAverage_avgL (J := sumCS (stdCS (n - 1))) (b := Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (m := ℓ + m + 1) (hδ := hδ i) (S i).2.2
  have hT₁ := hT.shear (μ := fun _ => muA) (fun i => by rw [hlam]; exact av i) hσ
  obtain ⟨t', ht⟩ := exists_totGlueOr_cstShear σ isIso_antiAll t
  rw [← ht]
  exact mapOr_glued hc ha hu hℓ hU L hL h1 h2 hP hS h0 w₀ hR hU' hϑ (hβ.add hσ) hZ hZ1 hZ0 hlam hT₁ hT' t' hl hl' _ _ (List.reverse_reverse _)

set_option maxHeartbeats 1600000 in
include hc ha hu hL h1 h2 hP in
/-- **The orientation of a glued map with two floors.** `X` is the disjoint union of the part `true`, the upper floor, and the part `false`, the lower floor, with the orders `lw true` and `lw false` of their punctures. The orientation of the glued map is the glued orientation of the upper and the lower floor, in this order; the sign is the Koszul sign from the two words of the floors to the word of the glued surface with the pairs. -/
theorem mapOr_glued_floors (w₀ : N.Wide) (hR : ∀ i, 7 ≤ R i) {𝒪' : OrbitData W' J a' u'} (hU' : 𝒪'.Uses 𝔉 m) (hϑ : ∀ i, Angle (s.τ.trans (𝒪.φ (N.allEnds.f i))) (𝒪'.φ i) 0)
    {β σ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst (isMatched_mapBundle 𝒜 h) hℓ β) (hσ : ∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0)
    {Z : Set X.S} (hZ : IsOpen Z) (hZ1 : ∀ i, (N.allEnds.f i).1 ∈ Z) (hZ0 : ∀ y ∈ Z, ∀ k, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y ((β + σ) k) = 0)
    {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (S i).1} (hlam : lam = fun i => avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) (hδ i) (S i).2.2)
    {T : (Csts (fun _ => sumCS (stdCS (n - 1))) S × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) S (ℓ + m + 1) hδ}
    (hT : N.GlueS hδ (isMatched_mapBundle 𝒜 h) (isMatched_mapBundle 𝒜 h') hℓ eδ hM lam β T)
    {T' : (((mapBundle 𝒜 h).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 h').sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) hδ} (hT' : N.GlueF hδ hℓ eδ hM T')
    {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 h).sp ℓ hℓ) m)} (t : Near T T' (colsOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)) (prodOp (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m) (antiAll (J := fun _ => sumCS (stdCS (n - 1))) (hδ := hδ) (S := S) hp gap (ℓ + m))))
    {l : List W'.Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) (𝒰 : W.Partition Bool) [∀ i, DecidableEq (𝒰.sys i).Γ] [∀ i, Fintype (𝒰.sys i).Γ] {lw : ∀ i, List (𝒰.sys i).Γ} (hn : ∀ i, (lw i).Nodup) (hn' : ∀ i y, y ∈ lw i)
    (e : ((lw true).map (Partition.IsSplit.pt 𝒰 true) ++ (lw false).map (Partition.IsSplit.pt 𝒰 false)).reverse.Perm (l.reverse.map N.allEnds.f ++ pairList x)) :
    mapOr 𝒜 h' hℓ hU' hl hl' = totGlueOr t isIso_antiAll (colsOr c₀ (cstsOr hS h0) (sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) ((lw true).map (Partition.IsSplit.pt 𝒰 true) ++ (lw false).map (Partition.IsSplit.pt 𝒰 false)).reverse (l.reverse.map N.allEnds.f ++ pairList x))
      (glue (near_union 𝒜 h m 𝒰 𝒪 hℓ) (sumRay (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true)) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false)))))) := by
  have nd : ((lw true).map (Partition.IsSplit.pt 𝒰 true) ++ (lw false).map (Partition.IsSplit.pt 𝒰 false)).Nodup := by
    refine List.nodup_append.2 ⟨(hn true).map (Partition.IsSplit.pt_injective (𝒰 := 𝒰) true), (hn false).map (Partition.IsSplit.pt_injective (𝒰 := 𝒰) false), fun y hy z hz hyz => ?_⟩
    obtain ⟨y', -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z', -, hz⟩ := List.mem_map.1 hz
    exact Partition.IsSplit.pt_ne (𝒰 := 𝒰) (by simp) _ _ (hz.trans hyz.symm)
  have al : ∀ y, y ∈ (lw true).map (Partition.IsSplit.pt 𝒰 true) ++ (lw false).map (Partition.IsSplit.pt 𝒰 false) := fun y => List.mem_reverse.1 (e.mem_iff.2 (by
    refine List.mem_append.2 ((allEnds_or (N := N) y).imp (fun ⟨i, hi⟩ => List.mem_map.2 ⟨i, List.mem_reverse.2 (hl' i), hi⟩) fun ⟨b, j, hj⟩ => mem_pairList.2 ⟨b, j, Subtype.ext ?_⟩)
    exact (L.at_x _).symm.trans ((congrArg (fun Θ => Θ.x) (hL b j)).trans hj)))
  rw [mapOr_union 𝒰 hℓ hU hn hn' rfl nd al]
  exact mapOr_glued_perm hc ha hu hℓ hU L hL h1 h2 hP hS h0 w₀ hR hU' hϑ hβ hσ hZ hZ1 hZ0 hlam hT hT' t hl hl' nd al e

variable (𝒜 h 𝒪 m) in
/-- The linearized operator of a disjoint union, in the coordinates of the two parts. -/
theorem floorSec_split (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] (y₂ y₁) :
    (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m).1 ((isSplit_map 𝒜 h 𝒰).secU (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) (hℓ.trans (Nat.le_succ ℓ)) m (y₂, y₁)) =
      (isSplit_map 𝒜 h 𝒰).formU hℓ m ((floorSec 𝒜 (h.restr (𝒰.sat true) (hU := 𝒰.closed true)) (𝒰.orbits 𝒪 true).hasOrbitEnds hℓ m).1 y₂, (floorSec 𝒜 (h.restr (𝒰.sat false) (hU := 𝒰.closed false)) (𝒰.orbits 𝒪 false).hasOrbitEnds hℓ m).1 y₁) :=
  ((isSplit_map 𝒜 h 𝒰).crF_split (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) hℓ (isZeroOrder_mapTerm 𝒜 h) (fun _ => isZeroOrder_mapTerm 𝒜 _) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (fun i => exists_mapFrame 𝒜 _ (𝒰.orbits 𝒪 i).hasOrbitEnds) (boolE (fun i => (sec (isMatched_mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (y₂, y₁))).trans
    (congrArg ((isSplit_map 𝒜 h 𝒰).formS hℓ m) (funext fun i => by cases i <;> rfl))

set_option maxHeartbeats 3200000 in
include hc ha hu hL h1 h2 hP in
/-- **The orientation of a glued map with two floors, read by a stabilization.** `𝒮` is a stabilization of the operator on `X` with the constants `c₀ = (c₂, c₁)`, and `𝒮'` one of the operator of the glued map, or of an operator `Q'` which differs from it by a compact operator; `𝒮'` reads each glued orientation as `𝒮` reads the orientation before the gluing. Then `𝒮'` reads the orientation of the glued map as `𝒮`, in the coordinates of the two floors, reads the orientation of the matched operator, up to the Koszul sign from the two words of the floors to the word of the glued surface with the pairs. -/
theorem read_glued_floors (w₀ : N.Wide) (hR : ∀ i, 7 ≤ R i) {𝒪' : OrbitData W' J a' u'} (hU' : 𝒪'.Uses 𝔉 m) (hϑ : ∀ i, Angle (s.τ.trans (𝒪.φ (N.allEnds.f i))) (𝒪'.φ i) 0)
    {β σ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst (isMatched_mapBundle 𝒜 h) hℓ β) (hσ : ∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0)
    {Z : Set X.S} (hZ : IsOpen Z) (hZ1 : ∀ i, (N.allEnds.f i).1 ∈ Z) (hZ0 : ∀ y ∈ Z, ∀ k, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y ((β + σ) k) = 0)
    {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (S i).1} (hlam : lam = fun i => avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) (hδ i) (S i).2.2)
    {T : (Csts (fun _ => sumCS (stdCS (n - 1))) S × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) S (ℓ + m + 1) hδ}
    (hT : N.GlueS hδ (isMatched_mapBundle 𝒜 h) (isMatched_mapBundle 𝒜 h') hℓ eδ hM lam β T)
    {T' : (((mapBundle 𝒜 h).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 h').sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) hδ} (hT' : N.GlueF hδ hℓ eδ hM T')
    {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 h).sp ℓ hℓ) m)} (t : Near T T' (colsOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)) (prodOp (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m) (antiAll (J := fun _ => sumCS (stdCS (n - 1))) (hδ := hδ) (S := S) hp gap (ℓ + m))))
    {l : List W'.Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) (𝒰 : W.Partition Bool) [∀ i, DecidableEq (𝒰.sys i).Γ] [∀ i, Fintype (𝒰.sys i).Γ] {lw : ∀ i, List (𝒰.sys i).Γ} (hn : ∀ i, (lw i).Nodup) (hn' : ∀ i y, y ∈ lw i)
    (e : ((lw true).map (Partition.IsSplit.pt 𝒰 true) ++ (lw false).map (Partition.IsSplit.pt 𝒰 false)).reverse.Perm (l.reverse.map N.allEnds.f ++ pairList x))
    {c₂ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 (h.restr (𝒰.sat true) (hU := 𝒰.closed true))).sp ℓ hℓ) m)} {c₁ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 (h.restr (𝒰.sat false) (hU := 𝒰.closed false))).sp ℓ hℓ) m)} (hc₀ : ∀ k, c₀ k = (isSplit_map 𝒜 h 𝒰).formU hℓ m (c₂ k, c₁ k))
    {C₀ N₀ : Type*} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]
    {𝒮 : Stab (Csts (fun _ => sumCS (stdCS (n - 1))) S × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 h).sp ℓ hℓ) m) C₀ N₀} (h𝒮 : 𝒮.Good (colsOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)))
    (h𝒮' : (𝒮.pull (stackExtE (Csts (fun _ => sumCS (stdCS (n - 1))) S) ((isSplit_map 𝒜 h 𝒰).secU (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) (hℓ.trans (Nat.le_succ ℓ)) m)) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((isSplit_map 𝒜 h 𝒰).formU hℓ m))).Good
      (matchOp (rowOp c₁ (floorSec 𝒜 (h.restr (𝒰.sat false) (hU := 𝒰.closed false)) (𝒰.orbits 𝒪 false).hasOrbitEnds hℓ m)) (rowOp c₂ (floorSec 𝒜 (h.restr (𝒰.sat true) (hU := 𝒰.closed true)) (𝒰.orbits 𝒪 true).hasOrbitEnds hℓ m))))
    {Q' : FredholmOp ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 h').sp ℓ hℓ) m)} (q : Cpt (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m) Q') {𝒯 : Stab ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 h').sp ℓ hℓ) m) C₀ N₀} (g : 𝒯.Good Q')
    (hr : ∀ o, Stab.read g (tr q (totGlueOr t isIso_antiAll o)) = Stab.read h𝒮 o) {j : ℕ} (hj : (j : ZMod 2) = Weyl.koszulExp (ptPr 𝒪 𝔉) ((lw true).map (Partition.IsSplit.pt 𝒰 true) ++ (lw false).map (Partition.IsSplit.pt 𝒰 false)).reverse (l.reverse.map N.allEnds.f ++ pairList x)) :
    Stab.read g (sgn j (tr q (mapOr 𝒜 h' hℓ hU' hl hl'))) = Stab.read h𝒮' (stackMatchOr (cstsOr hS h0) (extOr (isExt_rowOp c₂ _) (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true)) (cstsOr hS h0)) (extOr (isExt_rowOp c₁ _) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false)) (cstsOr hS h0))) := by
  have hK : Even (finrank ℝ (Csts (fun _ => sumCS (stdCS (n - 1))) S)) := by
    subst hS; exact even_csts h0
  exact read_glued_stack (floorSec_split 𝒜 h m 𝒪 hℓ 𝒰) hc₀ hK h𝒮 h𝒮' (cstsOr hS h0) _ _ q g hr hj
    (mapOr_glued_floors hc ha hu hℓ hU L hL h1 h2 hP hS h0 w₀ hR hU' hϑ hβ hσ hZ hZ1 hZ0 hlam hT hT' t hl hl' 𝒰 hn hn' e)

end Maps

end NeckSurf

end SFT.Orientation
