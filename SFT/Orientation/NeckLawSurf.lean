import SFT.Orientation.NeckLawForm
import SFT.Orientation.NeckGlueNear
import SFT.Orientation.FreeBase

/-!
# The neck law on surfaces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §2 and §3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

`X'` is obtained from `X` by gluing at `n` pairs of punctures, `n ≥ 0` (`NeckSurf`). `D₀` has the loop `0` at all punctures of `X`, and `D₁` has the loops `S_i` and `S_i⁻` at the pairs. The orientation `r₁` of `D₁` is obtained from the complex orientation of `D₀` and the orientations `u` of the ends, in the order `x⁺_{n-1}, x⁻_{n-1}, …, x⁺_0, x⁻_0`. The total gluing map takes
`κ ∧ r₁`, where `κ` are orientations of the common constants, to an orientation of the operator `D'₀` on `X'`.

* `NeckSurf.exists_exs`: the exchanges at the ends of all pairs, with their action on orientations.
* **`NeckSurf.neck_law`**: if at every pair the gluing of the two caps with the common constant gives the complex orientation (this is `glue_caps`), then the glued orientation is the complex one of `D'₀`. There is no sign, for all parities and for any number of pairs.
* **`NeckSurf.isSurfOr_glue`**: the orientation of `D` for the order (free ends, pairs) is taken to the orientation of the operator on `X'` for the free ends in the same order. **`NeckSurf.isSurfOr_glue_sum`**: the same for frames with values in `ℂ ⊕ ξ`, with the orientations `o_i` at the positive ends, the opposite ones at the negative ends and the complex orientation of the common constants.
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

/-- The sum of two complex orientations of `C_0`. -/
theorem sumRay_zeroOr {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (z : CapGap J (Mdl.zeroLoop V) d) :
    ∃ c, sumRay (zeroOr hk z) (zeroOr hk z) = cplxOr (T := prodOp (capF z k) (capF z k)) (prodJ_sq' (jN_sq (J₀ := J) (show 2 ≤ k + 1 by omega)) (jN_sq (J₀ := J) (show 2 ≤ k + 1 by omega))) (prodJ_sq' (jN_sq (J₀ := J) hk) (jN_sq (J₀ := J) hk)) c :=
  ⟨isCompact_of_comm (prodOp_J (capOp_zero_jN hk) (capOp_zero_jN hk)), by
    rw [cplxOr_of_complex _ _ _ (prodOp_J (capOp_zero_jN hk) (capOp_zero_jN hk))]
    exact sumRay_cxOr (T := capF z k) (S := capF z k) _ _ (capOp_zero_jN hk) _ _ (capOp_zero_jN hk)⟩

/-- The index of the two caps is even if the space of constants has a complex structure. -/
theorem even_par_caps {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J S.1)] [CompleteSpace (kerLoops J S.1)] {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (a : CapGap J S d) (b : CapGap J S.neg d) (z : CapGap J (Mdl.zeroLoop V) d)
    {lam : Mdl.Sp V (k + 1) a.pos.le →L[ℝ] kerLoops J S.1} {μ : (ℝ → ℝ) → ℝ} (hl : IsAverage (b := Mdl.bas V) S.2.2 lam μ) (h0 : ∀ ν ∈ specSet (SFT.Fredholm.asymOp J S.1), |ν| ≤ d → ν = 0) (hK : Even (finrank ℝ (kerLoops J S.1))) : Even (par (prodOp (capF b k) (capF a k))) := by
  have h1 := (near_caps hM hl hk a b z h0 0 (by norm_num : (4 : ℝ) ≤ 6) le_rfl).even_par
  have h2 := (near_cols (0 : kerLoops J S.1 →L[ℝ] _) (prodOp (capF b k) (capF a k))).even_par
  have h3 := even_par_zero hk z
  rw [par_sum, (isIso_antiOp (b := Mdl.bas V) (k := k) (hδ := a.pos.le) S.2.2 a.pos h0 S.2.1).par] at h1
  rw [par_sum, par_zK] at h2
  generalize par (prodOp (capF b k) (capF a k)) = p at h2 ⊢
  generalize par (colsOp (0 : kerLoops J S.1 →L[ℝ] _) (prodOp (capF b k) (capF a k))) = r at h1 h2
  simp only [Nat.even_add, add_zero] at h1 h2
  tauto

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The loops at the two punctures of a pair. -/
def lp (S : Fin n → SmLoop V) : Bool → Fin n → SmLoop V
  | true, i => S i
  | false, i => (S i).neg

variable {J : Fin n → ComplexStr V} {S : Fin n → SmLoop V} {δ : Fin n → ℝ}

/-- The weights at the two punctures of a pair. -/
theorem lpGap (ca : ∀ i, CapGap (J i) (S i) (δ i)) (cb : ∀ i, CapGap (J i) (S i).neg (δ i)) : ∀ b i, CapGap (J i) (lp S b i) (δ i)
  | true, i => ca i
  | false, i => cb i

variable [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ] {Θ : ∀ _ : W.Γ, B.Frame V A} {hx : ∀ x, (Θ x).x = x.1} {hU : ∀ x, (Θ x).x ∈ (Θ x).U} {𝓕' : B'.PunctureFrames A'} {x : Bool → Fin n → W.Γ} {R : Fin n → ℝ}
  (N : NeckSurf a (fun b i => Θ (x b i)) J R) {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}
  (𝒞 : Cuts (⟨fun _ => V, Θ, hx, hU⟩ : B.PunctureFrames A) hB hℓ m) (𝒞' : Cuts 𝓕' hB' hℓ m) (h : IsCxMatched B) (h' : IsCxMatched B') (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (hA' : B'.IsZeroOrder A') (hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U)
  (v : EndOrs (⟨fun _ => V, Θ, hx, hU⟩ : B.PunctureFrames A) m ℓ) (v' : EndOrs 𝓕' m ℓ)
  (ca : ∀ i, CapGap (J i) (S i) (δ i)) (cb : ∀ i, CapGap (J i) (S i).neg (δ i)) (cz : ∀ i, CapGap (J i) (Mdl.zeroLoop V) (δ i)) (eδ : ∀ b i, W.w m (Θ (x b i)).x = δ i) (hS : ∀ b i, (Θ (x b i)).loop = lp S b i)
  [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [∀ i, CompleteSpace (kerLoops (J i) (S i).1)]

/-- The orientations of the ends, in the coordinates of the pairs. -/
def endO (b : Bool) (i : Fin n) : Or (capF (lpGap ca cb b i) (ℓ + m)) := 
  endCast (J₀ := (Θ (x b i)).J₀) (S := (Θ (x b i)).loop) (d := W.w m (Θ (x b i)).x) (J₁ := J i) (S' := lp S b i) (d' := δ i) (capGap_frame (S := (Θ (x b i)).loop) m (Θ (x b i)).gap) (lpGap ca cb b i) (N.J_eq b i) (hS b i) (eδ b i) (v (x b i))

set_option maxHeartbeats 1000000 in
/-- **The exchanges at all pairs**, with their action on orientations. -/
theorem exists_exs (Q : NeckCuts (fun b i => Θ (x b i)) R) (hinj : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i') (hk : 2 ≤ ℓ + m) {s₀ : Finset W.Γ} {r₀ : Or ((surfEx 𝒞 hA hE).T s₀)} (hr₀ : EndExchange.Glued (surfStart 𝒞 h hA hE v) (pairList x) s₀ r₀) :
    ∃ (𝓔 : NeckExs B (fun _ => V) ℓ m hB hℓ Q fun i => (ca i).pos.le) (nE : Near 𝓔.allS 𝓔.allF (prodOp ((surfEx 𝒞 hA hE).T ∅) (piF fun i => prodOp (capF (cb i) (ℓ + m)) (capF (ca i) (ℓ + m)))) (prodOp ((surfEx 𝒞 hA hE).T s₀) (piF fun i => prodOp (capF (cz i) (ℓ + m)) (capF (cz i) (ℓ + m))))),
      glue nE (sumRay (surfStart 𝒞 h hA hE v).c (piOr fun i => sumRay (N.endO v ca cb eδ hS false i) (N.endO v ca cb eδ hS true i))) = sumRay r₀ (piOr fun i => sumRay (zeroOr hk (cz i)) (zeroOr hk (cz i))) := by
  have ex : ∀ (b : Bool) (i : Fin n), ∃ (e : ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp V (ℓ + m + 1) (ca i).pos.le) ≃L[ℝ] ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp V (ℓ + m + 1) (ca i).pos.le))
      (e' : ((B.sp ℓ hℓ) m × Mdl.Sp V (ℓ + m) (ca i).pos.le) ≃L[ℝ] ((B.sp ℓ hℓ) m × Mdl.Sp V (ℓ + m) (ca i).pos.le)) (cc : Mdl.Sp V (ℓ + m + 1) (ca i).pos.le →L[ℝ] Mdl.Sp V (ℓ + m + 1) (ca i).pos.le),
      IsEndEx m hB hℓ (Θ (x b i)) (Q.C b i) e e' cc ∧
      ∀ (s s' : Finset W.Γ) (hx : x b i ∉ s) (hs : insert (x b i) s = s'), ∃ n : Near e e' (prodOp ((surfEx 𝒞 hA hE).T s) (capF (lpGap ca cb b i) (ℓ + m))) (prodOp ((surfEx 𝒞 hA hE).T s') (capF (cz i) (ℓ + m))),
        ∀ r r', spliceOr ((surfEx 𝒞 hA hE).cpt s s' (x b i) hx hs) r (v (x b i)) = sumRay r' ((surfStart 𝒞 h hA hE v).z (x b i)) → glue n (sumRay r (N.endO v ca cb eδ hS b i)) = sumRay r' (zeroOr hk (cz i)) := fun b i =>
    exists_endEx 𝒞 h hA hE v (Q.angle b i) (eδ b i) (N.J_eq b i) (hS b i) (lpGap ca cb b i) (cz i)
  choose e e' cc is ns using ex
  obtain ⟨nE, gE⟩ := EndExchange.Glued.pairs (D := surfEx 𝒞 hA hE) (𝔬 := surfStart 𝒞 h hA hE v) hinj (Q := fun i => Mdl.Sp V (ℓ + m + 1) (ca i).pos.le) (Q' := fun i => Mdl.Sp V (ℓ + m) (ca i).pos.le) (U := fun b i => capF (lpGap ca cb b i) (ℓ + m)) (Z := fun _ i => capF (cz i) (ℓ + m)) (e := e) (e' := e') (u := N.endO v ca cb eδ hS) (z := fun _ i => zeroOr hk (cz i)) (fun _ i => even_par_zero hk (cz i)) ns hr₀
  exact ⟨⟨e, e', cc, is⟩, nE, gE⟩

variable {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp V (ℓ + m + 1) (ca i).pos.le →L[ℝ] kerLoops (J i) (S i).1} {μ : Fin n → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas V) (S i).2.2 (lam i) (μ i))
  {JK : ∀ i, kerLoops (J i) (S i).1 →L[ℝ] kerLoops (J i) (S i).1} (hJK : ∀ i k t, (JK i k).1 t = (J i).J (k.1 t)) (hlam : ∀ i u, lam i (Orientation.jN (J i) _ (ca i).pos.le u) = JK i (lam i u)) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0)

set_option maxHeartbeats 2000000 in
-- the hypotheses of `totGlueOr_of_local` are checked one after the other
include hJK hlam in
/-- **The neck law on surfaces.** `B₀`, `c` are any extensions of the operators to the constants. -/
theorem neck_law (hinj : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i') (hR : ∀ i, 7 ≤ R i) (hR4 : ∀ i, 4 ≤ R i) (hR6 : ∀ i, 6 ≤ R i) (hk : 2 ≤ ℓ + m)
    {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst hB hℓ β)
    {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) fun i => (ca i).pos.le} (hT : N.GlueS (fun i => (ca i).pos.le) hB hB' hℓ eδ hM lam β T)
    {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF (fun _ => V) (ℓ + m) fun i => (ca i).pos.le} (hT' : N.GlueF (fun i => (ca i).pos.le) hℓ eδ hM T')
    (κ : ∀ i, Or (zK (kerLoops (J i) (S i).1))) (B₀ : ∀ i, kerLoops (J i) (S i).1 →L[ℝ] Mdl.Sp V (ℓ + m) (ca i).pos.le × Mdl.Sp V (ℓ + m) (ca i).pos.le)
    (caps : ∀ i, glue (near_caps hM (hl i) hk (ca i) (cb i) (cz i) (gap i) (B₀ i) (hR4 i) (hR6 i)) (colsOr (B₀ i) (κ i) (sumRay (N.endO v ca cb eδ hS false i) (N.endO v ca cb eδ hS true i))) = sumRay (zeroOr hk (cz i)) (unitOr (isIso_antiOp (b := Mdl.bas V) (k := ℓ + m) (hδ := (ca i).pos.le) (S i).2.2 (ca i).pos (gap i) (S i).2.1)))
    {s₀ : Finset W.Γ} {r₀ : Or ((surfEx 𝒞 hA hE).T s₀)} (hr₀ : EndExchange.Glued (surfStart 𝒞 h hA hE v) (pairList x) s₀ r₀) (c : Csts J S →L[ℝ] (B.sp ℓ hℓ) m)
    (base : Near T T' (colsOp c ((surfEx 𝒞 hA hE).T s₀)) (prodOp ((surfEx 𝒞' hA' hE').T ∅) (piF fun i => antiOp (Mdl.bas V) (ℓ + m) (ca i).pos.le (S i).2.2 (ca i).pos (gap i) (S i).2.1))) :
    totGlueOr base (isIso_piF fun i => isIso_antiOp (b := Mdl.bas V) (k := ℓ + m) (hδ := (ca i).pos.le) (S i).2.2 (ca i).pos (gap i) (S i).2.1) (colsOr c (piK κ) r₀) = (surfStart 𝒞' h' hA' hE' v').c := by
  obtain ⟨Q⟩ := N.nonempty_neckCuts hR
  obtain ⟨𝓔, nE, gE⟩ := N.exists_exs 𝒞 h hA hE v ca cb cz eδ hS Q hinj hk hr₀
  obtain ⟨L, hL⟩ := NeckExs.exists_cstL N 𝓔 hM (β := β) (S := S)
  have sqK : ∀ i k, JK i (JK i k) = -k := fun i k => Subtype.ext (ContinuousMap.ext fun t => by rw [hJK, hJK]; exact (J i).sq _)
  have hKp : ∀ i, Even (par (zK (kerLoops (J i) (S i).1))) := fun i => even_par_cplx (sqK i) (fun _ => rfl) (isCompact_of_comm (zK_complex (JK i)))
  have hK : ∀ i, Even (finrank ℝ (kerLoops (J i) (S i).1)) := fun i => by have h1 := hKp i; rwa [par_zK] at h1
  have h₀ := fun i => isIso_antiOp (b := Mdl.bas V) (k := ℓ + m) (hδ := (ca i).pos.le) (S i).2.2 (ca i).pos (gap i) (S i).2.1
  have hU2 : ∀ i, Even (par (prodOp (capF (cb i) (ℓ + m)) (capF (ca i) (ℓ + m)))) := fun i => even_par_caps hM hk (ca i) (cb i) (cz i) (hl i) (gap i) (hK i)
  choose cZ gZ using fun i => sumRay_zeroOr hk (cz i)
  have e₁ : glue nE (sumRay (surfStart 𝒞 h hA hE v).c (piOr fun i => sumRay (N.endO v ca cb eδ hS false i) (N.endO v ca cb eδ hS true i))) = sumRay r₀ (piOr fun i => cplxOr (T := prodOp (capF (cz i) (ℓ + m)) (capF (cz i) (ℓ + m))) (prodJ_sq' (jN_sq (J₀ := J i) (show 2 ≤ ℓ + m + 1 by omega)) (jN_sq (J₀ := J i) (show 2 ≤ ℓ + m + 1 by omega))) (prodJ_sq' (jN_sq (J₀ := J i) hk) (jN_sq (J₀ := J i) hk)) (cZ i)) := by
    rw [gE]; exact congrArg (fun o => sumRay r₀ (piOr o)) (funext gZ)
  have cW : ∀ i, IsCompactOperator ((capF (cz i) (ℓ + m)).1 ∘L Orientation.jN (J i) (ℓ + m + 1) (ca i).pos.le - Orientation.jN (J i) (ℓ + m) (ca i).pos.le ∘L (capF (cz i) (ℓ + m)).1) := fun i => isCompact_of_comm (capOp_zero_jN hk)
  have e₂ : ∀ i, glue (near_caps hM (hl i) hk (ca i) (cb i) (cz i) (gap i) (B₀ i) (hR4 i) (hR6 i)) (colsOr (B₀ i) (κ i) (sumRay (N.endO v ca cb eδ hS false i) (N.endO v ca cb eδ hS true i))) = sumRay (cplxOr (T := capF (cz i) (ℓ + m)) (jN_sq (J₀ := J i) (show 2 ≤ ℓ + m + 1 by omega)) (jN_sq (J₀ := J i) hk) (cW i)) (unitOr (h₀ i)) := fun i => by
    rw [caps i, cplxOr_of_complex _ _ _ (capOp_zero_jN hk)]; rfl
  have g₁ := fun k p => hL.glued_S N 𝓔 hM hl hR hR4 eδ hT hβ k p
  have g₂ := fun q => NeckExs.glued_F N 𝓔 hM eδ hT' q
  have g₃ := fun k x p => hL.complex_S N 𝓔 hM hl hR hR4 eδ hT hβ hJK hlam h h' k x p
  have g₄ := fun y q => NeckExs.complex_F N 𝓔 hM eδ hT' h h' y q
  have g₅ := fun x k p i => (hT.anti (k, (𝓔.allS (x, p) + L k).1) i).trans (hL.anti_S N 𝓔 hM hl hR4 eδ k x p i)
  have g₆ := fun y q i => (hT'.anti (𝓔.allF (y, q)).1 i).trans (NeckExs.anti_F N 𝓔 hM eδ y q i)
  have g₇ := capTot_pairJ (V := fun _ => V) (J := J) (S := S) (hδ := fun i => (ca i).pos.le) (ℓ := ℓ) (m := m) (lam := lam) (hℓ := hℓ) hM hl hR4 hJK hlam
  have g₈ := capHat_pairJ (V := fun _ => V) (J := J) (R := R) (hδ := fun i => (ca i).pos.le) hM hk
  refine totGlueOr_of_local (JK := JK) (JP := pairJ J (ℓ + m + 1) fun i => (ca i).pos.le) (JR := pairJ J (ℓ + m) fun i => (ca i).pos.le) nE hK hU2 B₀ c L base (fun i => near_caps hM (hl i) hk (ca i) (cb i) (cz i) (gap i) (B₀ i) (hR4 i) (hR6 i)) h₀
    ?_ ?_ ?_ ?_ (secJ_sq h _) (formJ_sq h hℓ) (secJ_sq h' _) (formJ_sq h' hℓ) (fun i => prodJ_sq' (jN_sq (J₀ := J i) (show 2 ≤ ℓ + m + 1 by omega)) (jN_sq (J₀ := J i) (show 2 ≤ ℓ + m + 1 by omega))) (fun i => prodJ_sq' (jN_sq (J₀ := J i) hk) (jN_sq (J₀ := J i) hk)) (fun i => jN_sq (J₀ := J i) (show 2 ≤ ℓ + m + 1 by omega)) (fun i => jN_sq (J₀ := J i) hk)
    (isCompactOperator_crF_J h (𝒞.isZeroOrder hA ∅) (𝒞.hasFrame hE ∅) 𝒞.zeroEnds) (isCompactOperator_crF_J h' (𝒞'.isZeroOrder hA' ∅) (𝒞'.hasFrame hE' ∅) 𝒞'.zeroEnds) cZ cW ?_ ?_ ?_ ?_ ?_ ?_ e₁ e₂
  · exact fun x k p i => g₅ x k p i
  · exact fun k p hp => g₁ k p hp
  · exact fun y q i => g₆ y q i
  · exact fun q hq => g₂ q hq
  · exact fun i k p => g₇ i k p
  · exact fun i q => g₈ i q
  · exact fun x k p => (g₃ k x p).1
  · exact fun x k p => (g₃ k x p).2
  · exact fun y q => (g₄ y q).1
  · exact fun y q => (g₄ y q).2

include hJK hlam in
/-- **The orientation of a glued surface.** `r` is the orientation of the operator `D` on `X` for the ends `v`, the free ends `l` first and then the pairs. The total gluing map at the pairs takes `κ ∧ r` to the orientation of the operator on `X'` for the same free ends, in the same order. -/
theorem isSurfOr_glue (hinj : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i') (hR : ∀ i, 7 ≤ R i) (hk : 2 ≤ ℓ + m)
    {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {bv : X.S → Csts J S →ₗ[ℝ] F} (hb : N.CstFields hB hℓ S β bv)
    {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) fun i => (ca i).pos.le} (hT : N.GlueS (fun i => (ca i).pos.le) hB hB' hℓ eδ hM lam β T)
    {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF (fun _ => V) (ℓ + m) fun i => (ca i).pos.le} (hT' : N.GlueF (fun i => (ca i).pos.le) hℓ eδ hM T')
    (κ : ∀ i, Or (zK (kerLoops (J i) (S i).1))) (B₀ : ∀ i, kerLoops (J i) (S i).1 →L[ℝ] Mdl.Sp V (ℓ + m) (ca i).pos.le × Mdl.Sp V (ℓ + m) (ca i).pos.le)
    (caps : ∀ i, glue (near_caps hM (hl i) hk (ca i) (cb i) (cz i) (gap i) (B₀ i) (by linarith [hR i] : (4 : ℝ) ≤ R i) (by linarith [hR i] : (6 : ℝ) ≤ R i)) (colsOr (B₀ i) (κ i) (sumRay (N.endO v ca cb eδ hS false i) (N.endO v ca cb eδ hS true i))) = sumRay (zeroOr hk (cz i)) (unitOr (isIso_antiOp (b := Mdl.bas V) (k := ℓ + m) (hδ := (ca i).pos.le) (S i).2.2 (ca i).pos (gap i) (S i).2.1)))
    {O : Set X.S} (hO : IsOpen O) (hO1 : ∀ b i, Disjoint (cap (Θ (x b i)) (R i - 6)) O) (hO2 : ∀ y ∈ O, ∀ k, bv y k = 0) (e : FreeEnds (a.shr hO)) (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ (a.shr hO).τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ (a.shr hO).τ.target)
    (hx1 : ∀ i b j, e.f i ≠ x b j) (hx2 : ∀ y, (∃ i, e.f i = y) ∨ ∃ b j, x b j = y) (c : Csts J S →L[ℝ] (B.sp ℓ hℓ) m)
    (n : Near T T' (colsOp c (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') (piF fun i => antiOp (Mdl.bas V) (ℓ + m) (ca i).pos.le (S i).2.2 (ca i).pos (gap i) (S i).2.1)))
    {l : List W'.Γ} (hl' : ∀ i, i ∈ l) {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE v (l.map e.f ++ pairList x) r) (𝒞' : Cuts (e.frames (⟨fun _ => V, Θ, hx, hU⟩ : B.PunctureFrames A)) hB' hℓ m) :
    IsSurfOr 𝒞' h' hA' hE' (e.ends hℓ v) l (totGlueOr n (isIso_piF fun i => isIso_antiOp (b := Mdl.bas V) (k := ℓ + m) (hδ := (ca i).pos.le) (S i).2.2 (ca i).pos (gap i) (S i).2.1) (colsOr c (piK κ) r)) := by
  obtain ⟨r₀, hr₀, -⟩ := EndExchange.exists_unique_glued (surfStart 𝒞 h hA hE v) (nodup_pairList hinj) (s := (pairList x).toFinset) rfl
  have hs : ∀ i, e.f i ∉ (pairList x).toFinset := fun i hi => by
    obtain ⟨b, j, hj⟩ := mem_pairList.1 (List.mem_toFinset.1 hi)
    exact hx1 i b j hj.symm
  have hs' : (pairList x).toFinset ∪ Finset.univ.map e.f = Finset.univ := Finset.eq_univ_iff_forall.2 fun y => Finset.mem_union.2 ((hx2 y).elim (fun ⟨i, hi⟩ => Or.inr (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩)) fun ⟨b, j, hj⟩ => Or.inl (List.mem_toFinset.2 (mem_pairList.2 ⟨b, j, hj⟩)))
  have lS := hT.localS hR hl hO hO1 hb hO2
  have lF := hT'.localF hR hO hO1
  exact IsSurfOr.free_of_full e h1 h2 lS lF hs hs' n _ (piK κ) hr₀ (N.neck_law 𝒞 (e.cuts 𝒞 h1 h2 hB') h h' hA hE hA' hE' v (e.ends hℓ v) ca cb cz eδ hS hl hJK hlam gap hinj hR (fun i => by linarith [hR i]) (fun i => by linarith [hR i]) hk hb.isCst hT hT' κ B₀ caps hr₀ c _) hl' hr 𝒞'

/-! ## The splitting `ℂ ⊕ ξ` -/

section Split

variable {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀] {J₀ : Fin n → ComplexStr V₀} {S₀ : Fin n → SmLoop V₀} {Θ : ∀ _ : W.Γ, B.Frame (SumV V₀) A} {hx : ∀ x, (Θ x).x = x.1} {hU : ∀ x, (Θ x).x ∈ (Θ x).U}
  (N : NeckSurf a (fun b i => Θ (x b i)) (fun i => sumCS (J₀ i)) R) (𝒞 : Cuts (⟨fun _ => SumV V₀, Θ, hx, hU⟩ : B.PunctureFrames A) hB hℓ m) (v : EndOrs (⟨fun _ => SumV V₀, Θ, hx, hU⟩ : B.PunctureFrames A) m ℓ)
  (a₀ : ∀ i, CapGap (J₀ i) (S₀ i) (δ i)) (b₀ : ∀ i, CapGap (J₀ i) (S₀ i).neg (δ i)) (z₀ : ∀ i, CapGap (J₀ i) (Mdl.zeroLoop V₀) (δ i)) (hg : ∀ i, ∀ μ ∈ specSet (Fredholm.asymOp (J₀ i) (S₀ i).1), δ i < |μ|)
  (ca : ∀ i, CapGap (sumCS (J₀ i)) (sumSmLoop (S₀ i)) (δ i)) (cn : ∀ i, CapGap (sumCS (J₀ i)) (sumSmLoop (S₀ i).neg) (δ i)) (cb : ∀ i, CapGap (sumCS (J₀ i)) (sumSmLoop (S₀ i)).neg (δ i))
  (eδ : ∀ b i, W.w m (Θ (x b i)).x = δ i) (hS : ∀ b i, (Θ (x b i)).loop = lp (fun i => sumSmLoop (S₀ i)) b i)
  [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (J₀ i)) (sumSmLoop (S₀ i)).1)] [∀ i, CompleteSpace (kerLoops (sumCS (J₀ i)) (sumSmLoop (S₀ i)).1)] (h0 : ∀ i, (0 : ℝ) ∉ specSet (Fredholm.asymOp (J₀ i) (S₀ i).1))

/-- **The orientation of a glued surface, for the splitting `ℂ ⊕ ξ` of the frames.** At every pair the positive end has an orientation `o_i` and the negative end the opposite one. With the complex orientation of the common constants there is no sign. -/
theorem isSurfOr_glue_sum (zS : ∀ i, CapGap (sumCS (J₀ i)) (Mdl.zeroLoop (SumV V₀)) (δ i)) (hinj : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i') (hR : ∀ i, 7 ≤ R i) (hk : 2 ≤ ℓ + m)
    (gap : ∀ i, ∀ ν ∈ specSet (Fredholm.asymOp (sumCS (J₀ i)) (sumSmLoop (S₀ i)).1), |ν| ≤ δ i → ν = 0) (o : ∀ i, Or (capF (a₀ i) (ℓ + m))) (ht : ∀ i, N.endO v ca cb eδ hS true i = sumOr hk (a₀ i) (ca i) (o i))
    (hf : ∀ i, N.endO v ca cb eδ hS false i = loopOr (cn i) (cb i) rfl (sumSmLoop_neg (S₀ i)) (sumOr hk (b₀ i) (cn i) (negOr hk (a₀ i) (b₀ i) (z₀ i) (hg i) (o i))))
    {β : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {bv : X.S → Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) →ₗ[ℝ] F} (hb : N.CstFields hB hℓ (fun i => sumSmLoop (S₀ i)) β bv)
    {T : (Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) (ℓ + m + 1) fun i => (ca i).pos.le}
    (hT : N.GlueS (fun i => (ca i).pos.le) hB hB' hℓ eδ hM (fun i => avgL (J := sumCS (J₀ i)) (Mdl.bas (SumV V₀)) (ℓ + m + 1) (ca i).pos.le (sumSmLoop (S₀ i)).2.2) β T)
    {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF (fun _ => SumV V₀) (ℓ + m) fun i => (ca i).pos.le} (hT' : N.GlueF (fun i => (ca i).pos.le) hℓ eδ hM T')
    {O : Set X.S} (hO : IsOpen O) (hO1 : ∀ b i, Disjoint (cap (Θ (x b i)) (R i - 6)) O) (hO2 : ∀ y ∈ O, ∀ k, bv y k = 0) (e : FreeEnds (a.shr hO)) (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ (a.shr hO).τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ (a.shr hO).τ.target)
    (hx1 : ∀ i b j, e.f i ≠ x b j) (hx2 : ∀ y, (∃ i, e.f i = y) ∨ ∃ b j, x b j = y) (c : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S₀ i)) →L[ℝ] (B.sp ℓ hℓ) m)
    (n : Near T T' (colsOp c (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') (piF fun i => antiOp (Mdl.bas (SumV V₀)) (ℓ + m) (ca i).pos.le (sumSmLoop (S₀ i)).2.2 (ca i).pos (gap i) (sumSmLoop (S₀ i)).2.1)))
    {l : List W'.Γ} (hl' : ∀ i, i ∈ l) {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE v (l.map e.f ++ pairList x) r) (𝒞' : Cuts (e.frames (⟨fun _ => SumV V₀, Θ, hx, hU⟩ : B.PunctureFrames A)) hB' hℓ m) :
    IsSurfOr 𝒞' h' hA' hE' (e.ends hℓ v) l (totGlueOr n (isIso_piF fun i => isIso_antiOp (b := Mdl.bas (SumV V₀)) (k := ℓ + m) (hδ := (ca i).pos.le) (sumSmLoop (S₀ i)).2.2 (ca i).pos (gap i) (sumSmLoop (S₀ i)).2.1) (colsOr c (piK fun i => cstOr (h0 i)) r)) := by
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  refine N.isSurfOr_glue 𝒞 h h' hA hE hA' hE' v ca cb zS eδ hS (fun i => isAverage_avgL (J := sumCS (J₀ i)) (b := Mdl.bas (SumV V₀)) (m := ℓ + m + 1) (hδ := (ca i).pos.le) (sumSmLoop (S₀ i)).2.2) (JK := fun i => cstJ (h0 i)) (fun i k t => cstJ_apply (h0 i) k t)
    (fun i u => avgL_rel (h0 i) (hk := hk1) fun p => ?_) gap hinj hR hk hb hT hT' (fun i => cstOr (h0 i)) (fun _ => 0) (fun i => ?_) hO hO1 hO2 e h1 h2 hx1 hx2 c n hl' hr 𝒞'
  · rw [val_jN hk1, fstS_J]
  · rw [ht i, hf i]
    exact glue_caps hk (a₀ i) (b₀ i) (z₀ i) (hg i) (ca i) (cn i) (cb i) (zS i) (gap i) (h0 i) hM (isAverage_avgL (J := sumCS (J₀ i)) (b := Mdl.bas (SumV V₀)) (m := ℓ + m + 1) (hδ := (ca i).pos.le) (sumSmLoop (S₀ i)).2.2) 0 (by linarith [hR i]) (by linarith [hR i]) (o i)

end Split

end NeckSurf

end SFT.Orientation
