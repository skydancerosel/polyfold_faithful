import SFT.Orientation.NeckGlueLocal
import SFT.Orientation.ComplexPart
import SFT.Orientation.CapFrames

/-!
# The gluing maps of a surface with necks and the complex structures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §2 and §3.

`X'` is a surface with necks, obtained from `X` (`NeckSurf`). If the constants of the necks and their values on `X` and the mean values commute with the complex structures, then the gluing maps of the sections and of the forms are complex linear.

* `NeckSurf.jP`, `NeckSurf.totL_J`: the total gluing map on the cylinder is complex linear.
* **`NeckSurf.GlueS.cplx`**, **`NeckSurf.GlueF.cplx`**: the gluing maps are complex linear.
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

/-! ## 1. The cylinder -/

section Cylinder

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ComplexStr V) {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} {hδ : 0 ≤ δ} {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ)

/-- The multiplication by `J` on pairs. -/
def jP (y : P (finrank ℝ V) k hδ) : P (finrank ℝ V) k hδ := (jN J k hδ y.1, jN J k hδ y.2)

include hk in
theorem B_jP (R : ℝ) (y : P (finrank ℝ V) k hδ) : SFT.Orientation.B _ k hδ R (jP J y) = jP J (SFT.Orientation.B _ k hδ R y) :=
  Prod.ext (Mdl.val_injective hk fun p => by rw [(val_B hk R _ p).1]; exact (val_jN hk _ _).trans (((val_jN hk _ p).trans (congrArg J.J (val_B hk R y p).1)).symm))
    (Mdl.val_injective hk fun p => by rw [(val_B hk R _ p).2]; exact (val_jN hk _ _).trans (((val_jN hk _ p).trans (congrArg J.J (val_B hk R y p).2)).symm))

include hk in
theorem mulM_jP (y : P (finrank ℝ V) k hδ) : mulM _ k hδ h (jP J y) = jP J (mulM _ k hδ h y) :=
  Prod.ext (Mdl.val_injective hk fun p => by
    refine ((val_mulM hk h _ p).1.trans ?_).trans ((val_jN hk _ p).trans (congrArg J.J (val_mulM hk h y p).1)).symm
    rw [map_add, map_smul, map_smul]; exact congrArg₂ (· + ·) (congrArg _ (val_jN hk _ p)) (congrArg _ (val_jN hk _ p)))
    (Mdl.val_injective hk fun p => by
    refine ((val_mulM hk h _ p).2.trans ?_).trans ((val_jN hk _ p).trans (congrArg J.J (val_mulM hk h y p).2)).symm
    rw [map_sub, map_smul, map_smul]; exact congrArg₂ (· - ·) (congrArg _ (val_jN hk _ p)) (congrArg _ (val_jN hk _ p)))

variable {J} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J S.1)] {lam : Mdl.Sp V k hδ →L[ℝ] kerLoops J S.1} {jK : kerLoops J S.1 →L[ℝ] kerLoops J S.1}

theorem avP_jP (hl : ∀ u, lam (jN J k hδ u) = jK (lam u)) (y : P (finrank ℝ V) k hδ) : avP lam (jP J y) = jK (avP lam y) := by
  rw [avP, avP, map_smul, ← hl, map_add (jN J k hδ)]; rfl

include hk in
/-- **The total gluing map on the cylinder is complex linear.** -/
theorem totL_J (hl : ∀ u, lam (jN J k hδ u) = jK (lam u)) (hK : ∀ a t, (jK a).1 t = J.J (a.1 t)) (R : ℝ) (x : P (finrank ℝ V) k hδ × (kerLoops J S.1 × PUnit.{1})) :
    totL lam S.2.2 (Mdl.bas V) PUnit.{1} h R (jP J x.1, (jK x.2.1, x.2.2)) = ((jN J k hδ (totL lam S.2.2 (Mdl.bas V) PUnit.{1} h R x).1.1, x.2.2), (jN J k hδ (totL lam S.2.2 (Mdl.bas V) PUnit.{1} h R x).2.1, jK (totL lam S.2.2 (Mdl.bas V) PUnit.{1} h R x).2.2)) := by
  refine Prod.ext (Prod.ext (Mdl.val_injective hk fun p => ?_) rfl) (Prod.ext (Mdl.val_injective hk fun p => ?_) ?_)
  · refine (val_totL_fst hk h lam R _ p).trans (Eq.trans ?_ ((val_jN hk _ p).trans (congrArg J.J (val_totL_fst hk h lam R x p))).symm)
    change Mdl.val hk (mulM _ k hδ h (SFT.Orientation.B _ k hδ R (jP J x.1))).1 p + (w₀ ρ θ p.1 • (avP lam (SFT.Orientation.B _ k hδ R (jP J x.1))).1 (p.2 : S¹) + kR ρ θ R p.1 • (jK x.2.1).1 (p.2 : S¹)) = _
    rw [B_jP J hk, mulM_jP J hk, avP_jP hl, hK, hK, map_add, map_add, map_smul, map_smul]
    exact congrArg (· + _) (val_jN hk _ p)
  · refine (val_totL_snd hk h lam R _ p).trans (Eq.trans ?_ ((val_jN hk _ p).trans (congrArg J.J (val_totL_snd hk h lam R x p))).symm)
    change Mdl.val hk (mulM _ k hδ h (SFT.Orientation.B _ k hδ R (jP J x.1))).2 p - w₁ ρ θ p.1 • (avP lam (SFT.Orientation.B _ k hδ R (jP J x.1))).1 (p.2 : S¹) = _
    rw [B_jP J hk, mulM_jP J hk, avP_jP hl, hK, map_sub, map_smul]
    exact congrArg (· - _) (val_jN hk _ p)
  · refine (totL_snd_snd h lam R _).trans (Eq.trans ?_ (congrArg jK (totL_snd_snd h lam R x)).symm)
    change avP lam (SFT.Orientation.B _ k hδ R (jP J x.1)) = _
    rw [B_jP J hk, avP_jP hl]

end Cylinder

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {i : 𝒩} {ℓ m : ℕ} {δ : 𝒩 → ℝ} {hδ : ∀ i, 0 ≤ δ i}
  {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩]
  {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1}

/-! ## 2. The readings -/

/-- `Λ' K v = J₀ Λ' v`. -/
theorem frame_K {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) {y : X.S} (hy : y ∈ Φ.U) (hW : y ∉ W.pts) {v : F} (hv : B.P y v = v) : Φ.Λ' y (B.K y v) = Φ.J₀.J (Φ.Λ' y v) := by
  have h : Φ.Λ y (Φ.Λ' y v) = v := by rw [Φ.proj y hy hW, hv]
  conv_lhs => rw [← h]
  rw [Φ.cplx y hy hW, Φ.inv y hy hW]

lemma sev_secJ (h : IsCxMatched B) {k : ℕ} (hk : 2 ≤ k) (v : (sec hB k hk) m) (y : X.S) : sev hB hk m y (secJ m hB h hk v) = B.K y (sev hB hk m y v) := BunMap.secMap_apply _ v y

lemma ev_formJ (h : IsCxMatched B) (hℓ : 2 ≤ ℓ) (v : (B.sp ℓ hℓ) m) (y : X.S) : B.ev hℓ m y (formJ m h hℓ v) = B.K y ∘L B.ev hℓ m y v := BunMap.formMap_apply _ v y

/-- Reading commutes with a linear map of the values. -/
theorem rd_J {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (χ : W.Cut Φ.U) {g g' : X.S → V} (L : V →L[ℝ] V) (hg : ∀ y ∉ tsupport χ.χ, g y = 0) (hg' : ∀ y ∉ tsupport χ.χ, g' y = 0)
    (e : ∀ y ∈ Φ.U, y ∉ W.pts → g' y = L (g y)) (p : ℝ × ℝ) : rd Φ.φ g' p = L (rd Φ.φ g p) := by
  by_cases hp : p ∈ EndBundle.cyl X Φ.φ Φ.U
  · rw [Φ.rd_mem hp, Φ.rd_mem hp, e _ hp.2 (Φ.polar_notMem hp)]
  · have hp2 : p ∉ EndBundle.cyl X Φ.φ (tsupport χ.χ) := fun h' => hp ⟨h'.1, χ.supp h'.2⟩
    rw [Φ.rd_notMem hg hp2, Φ.rd_notMem hg' hp2, map_zero]

variable (h : IsCxMatched B) (h' : IsCxMatched B')

theorem rdS_J (b : Bool) (i : 𝒩) (v : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) : N.rdS hδ hB hℓ eδ b i (secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) v) = jN (J i) _ (hδ i) (N.rdS hδ hB hℓ eδ b i v) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have e := (exists_readEnd' (Φ b i) hB (N.x_mem b i) (N.χ b i) hℓ m (eδ b i) (hδ i)).choose_spec
  refine Mdl.val_injective hk fun p => ?_
  rw [val_jN hk, rdS, e, e]
  have z : ∀ y ∉ tsupport (N.χ b i).χ, (N.χ b i).χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  refine rd_J (Φ b i) (N.χ b i) (J i).J (fun y hy => by rw [z y hy, zero_smul]) (fun y hy => by rw [z y hy, zero_smul]) (fun y hy hW => ?_) p
  rw [sev_secJ, map_smul, ← N.J_eq b i, ← frame_K (Φ b i) hy hW (sev_proj hB v y)]

theorem rdF_J (b : Bool) (i : 𝒩) (v : (B.sp ℓ hℓ) m) : N.rdF hδ hℓ eδ b i (formJ m h hℓ v) = jN (J i) _ (hδ i) (N.rdF hδ hℓ eδ b i v) := by
  have hk : 2 ≤ ℓ + m := by omega
  have e := (exists_readForm' (Φ b i) (N.χ b i) hℓ m (eδ b i) (hδ i)).choose_spec
  refine Mdl.val_injective hk fun p => ?_
  rw [val_jN hk, rdF, e, e]
  have z : ∀ y ∉ tsupport (N.χ b i).χ, (N.χ b i).χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  refine rd_J (Φ b i) (N.χ b i) (J i).J (fun y hy => by rw [z y hy, mul_zero, zero_smul]) (fun y hy => by rw [z y hy, mul_zero, zero_smul]) (fun y hy hW => ?_) p
  rw [ev_formJ, map_smul, ← N.J_eq b i, ← frame_K (Φ b i) hy hW ((B.ev_mem_forms v).1.proj hW _)]; rfl

lemma refl_jN {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ComplexStr V) {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : Mdl.Sp V k hd) : reflN _ k hd (jN J k hd u) = jN J k hd (reflN _ k hd u) := Mdl.val_injective hk fun p => by
  rw [val_jN hk]
  exact (val_reflN hk _ p).trans ((val_jN hk _ _).trans (congrArg J.J (val_reflN hk u p)).symm)

theorem ny_J (i : 𝒩) (v : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) : N.ny hδ hB hℓ eδ i (secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) v) = jP (J i) (N.ny hδ hB hℓ eδ i v) :=
  Prod.ext (N.rdS_J h true i v) ((congrArg _ (N.rdS_J h false i v)).trans (refl_jN (J i) (by omega) _))

theorem nz_J (i : 𝒩) (v : (B.sp ℓ hℓ) m) : N.nz hδ hℓ eδ i (formJ m h hℓ v) = jP (J i) (N.nz hδ hℓ eδ i v) :=
  Prod.ext (N.rdF_J h true i v) (((congrArg (fun u => -(reflN _ _ (hδ i) u)) (N.rdF_J h false i v)).trans (congrArg Neg.neg (refl_jN (J i) (by omega) _))).trans (map_neg (jN (J i) (ℓ + m) (hδ i)) _).symm)

/-! ## 3. The gluing maps -/

variable {N}

lemma K_frame {y : X'.S} (hy : y ∈ (N.θ i).τ.source) (v : V i) : N.Λ i y ((J i).J v) = B'.K y (N.Λ i y v) := (N.cplx i y hy v).symm

/-- **The gluing map of the sections is complex linear**, if the constants and the mean values commute with the complex structures. -/
theorem GlueS.cplx {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ}
    (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T) {jK : ∀ i, kerLoops (J i) (S i).1 →L[ℝ] kerLoops (J i) (S i).1} (hK : ∀ i a t, (jK i a).1 t = (J i).J (a.1 t)) (hl : ∀ i u, lam i (jN (J i) _ (hδ i) u) = jK i (lam i u))
    (hβ : ∀ k : Csts J S, β (fun i => jK i (k i)) = secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) (β k)) (x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) :
    T (fun i => jK i (x.1 i), secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) x.2) = (secJ m hB' h' (hℓ.trans (Nat.le_succ ℓ)) (T x).1, fun i => (jN (J i) _ (hδ i) ((T x).2 i).1, jK i ((T x).2 i).2)) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have e : ∀ i, N.nt hδ hB hℓ eδ hM lam i (fun i => jK i (x.1 i), secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) x.2) = _ := fun i => (congrArg (totL (lam i) (S i).2.2 (Mdl.bas (V i)) PUnit.{1} hM (R i))
    (Prod.ext (N.ny_J h i x.2) rfl : N.nx hδ hB hℓ eδ i (fun i => jK i (x.1 i), secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) x.2) = (jP (J i) (N.nx hδ hB hℓ eδ i x).1, (jK i (N.nx hδ hB hℓ eδ i x).2.1, (N.nx hδ hB hℓ eδ i x).2.2)))).trans
    (totL_J hk hM (hl i) (hK i) (R i) (N.nx hδ hB hℓ eδ i x))
  refine Prod.ext (BunMap.sev_ext fun y hW => ?_) (funext fun i => ?_)
  · change _ = sev hB' _ m y (secJ m hB' h' _ (T x).1)
    rw [sev_secJ]
    by_cases hy : y ∈ a.τ.source
    · rw [hT.core _ y hy, hT.core _ y hy]
      change sev hB _ m (a.τ y) (secJ m hB h _ x.2 + β fun i => jK i (x.1 i)) = B'.K y _
      rw [hβ, ← map_add, sev_secJ, a.K y hy hW]
    · obtain ⟨i, hi⟩ := N.cover y hy
      obtain ⟨q, hq, rfl⟩ := exists_pt hi
      rw [hT.neck _ i q hq, hT.neck _ i q hq]
      rw [← K_frame hi, ← val_jN hk]
      exact congrArg (fun z => N.Λ i (N.pt i q) (Mdl.val hk z.1.1 q)) (e i)
  · rw [hT.anti]
    refine (congrArg Prod.snd (e i)).trans ?_
    change _ = (jN (J i) _ (hδ i) ((T x).2 i).1, jK i ((T x).2 i).2)
    rw [hT.anti]; rfl

/-- **The gluing map of the forms is complex linear.** -/
theorem GlueF.cplx {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ} (hT' : N.GlueF hδ hℓ eδ hM T') (v : (B.sp ℓ hℓ) m) :
    T' (formJ m h hℓ v) = (formJ m h' hℓ (T' v).1, fun i => jN (J i) _ (hδ i) ((T' v).2 i)) := by
  have hk : 2 ≤ ℓ + m := by omega
  have e : ∀ i, N.ntF hδ hℓ eδ hM i (formJ m h hℓ v) = jP (J i) (N.ntF hδ hℓ eδ hM i v) := fun i => by
    change mulM _ _ _ hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (formJ m h hℓ v))) = _
    rw [N.nz_J h i v, B_jP (J i) hk, mulM_jP (J i) hk]; rfl
  refine Prod.ext (BunMap.ev_ext fun y hW w => ?_) (funext fun i => ?_)
  · refine congrArg (fun L : E2 →L[ℝ] F => L w) ?_
    change _ = B'.ev hℓ m y (formJ m h' hℓ (T' v).1)
    by_cases hy : y ∈ a.τ.source
    · rw [hT'.core _ y hy, ev_formJ, ev_formJ, hT'.core _ y hy]
      rw [a.K y hy hW]; rfl
    · obtain ⟨i, hi⟩ := N.cover y hy
      refine ext_vs hi ((B'.ev_mem_forms _).1.anti y hW) ((B'.ev_mem_forms _).1.anti y hW) ?_
      obtain ⟨q, hq, rfl⟩ := exists_pt hi
      refine smul_right_injective F (two_ne_zero (α := ℝ)) ((hT'.neck _ i q hq).trans ?_)
      change _ = (2 : ℝ) • B'.ev hℓ m _ (formJ m h' hℓ (T' v).1) _
      rw [ev_formJ]
      change _ = (2 : ℝ) • B'.K _ (B'.ev hℓ m _ (T' v).1 _)
      rw [← map_smul, hT'.neck _ i q hq, ← K_frame hi, ← val_jN hk, e i]; rfl
  · rw [hT'.anti, e i]
    change jN (J i) _ (hδ i) (N.ntF hδ hℓ eδ hM i v).2 = jN (J i) _ (hδ i) ((T' v).2 i)
    rw [hT'.anti]

end NeckSurf

end SFT.Orientation
