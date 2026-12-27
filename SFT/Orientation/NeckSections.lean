import SFT.Orientation.NeckSurf
import SFT.Building.IndexSplice

/-!
# The gluing map of the sections on a surface with necks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4.

`X'` is a surface with necks, obtained from `X` (`NeckSurf`). The parameters of the gluing are the constants `k = (k_i)` of the necks and the sections `h` on `X`. The glued section is `(h + β k) ∘ τ` where `τ` is defined, and the first part of the total gluing map on the necks; the rest are the second parts, the
anti-glued sections with their mean values, one for every neck.

* `NeckSurf.nx`: the pair of functions on the half-cylinders of a neck and the constant, from `(k, h)`.
* **`NeckSurf.exists_S`**: the linear isomorphism `(k, h) ↦ (glued section, anti-glued sections)`, with its values.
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

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type*} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {i : 𝒩} {ℓ m : ℕ} {δ : 𝒩 → ℝ} (hδ : ∀ i, 0 ≤ δ i)

/-! ## 1. Reading a section at the punctures -/

/-- `exists_readEnd` with the weight as a parameter. -/
theorem exists_readEnd' {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (hB : B.IsMatched) (hΓ : Φ.x ∈ W.Γ) (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (m : ℕ) {δ : ℝ} (eδ : W.w m Φ.x = δ) (hδ : 0 ≤ δ) :
    ∃ r : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp V (ℓ + m + 1) hδ,
      ∀ h p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (r h) p = rd Φ.φ (fun y => χ.χ y • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h)) p := by
  subst eδ; exact Φ.exists_readEnd hB hΓ χ hℓ m

variable (hB : B.IsMatched) (hB' : B'.IsMatched) (hℓ : 2 ≤ ℓ) (eδ : ∀ b i, W.w m (Φ b i).x = δ i)

/-- The section, read at a puncture of a pair. -/
def rdS (b : Bool) (i : 𝒩) : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp (V i) (ℓ + m + 1) (hδ i) := (exists_readEnd' (Φ b i) hB (N.x_mem b i) (N.χ b i) hℓ m (eδ b i) (hδ i)).choose

theorem val_rdS (b : Bool) (i : 𝒩) (h) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (N.rdS hδ hB hℓ eδ b i h) (pos b (R i) q) = (Φ b i).Λ' (N.ed b i q) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) h) := by
  refine ((exists_readEnd' (Φ b i) hB (N.x_mem b i) (N.χ b i) hℓ m (eδ b i) (hδ i)).choose_spec h _).trans ?_
  rw [Frame.rd, if_pos (N.mem b i _ hq)]
  exact (congrArg (fun c : ℝ => c • _) (N.χ_one b i _ ((ed_mem_cap (N := N) hq).2 hq))).trans (one_smul ℝ _)

/-- `ξ = (ξ₁, ξ₂)`, the section on the two half-cylinders of the neck. -/
def ny (i : 𝒩) : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] P (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) := (N.rdS hδ hB hℓ eδ true i).prod (reflN (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) ∘L N.rdS hδ hB hℓ eδ false i)

/-- The component of a pair at one of the two punctures. -/
def cmp {T : Type*} (b : Bool) (y : T × T) : T := bif b then y.1 else y.2

/-- The component of a pair, as a linear map. -/
def cmpL {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (b : Bool) : T × T →L[ℝ] T := bif b then ContinuousLinearMap.fst ℝ T T else ContinuousLinearMap.snd ℝ T T

lemma cmpL_apply {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (b : Bool) (y : T × T) : cmpL b y = cmp b y := by cases b <;> rfl

/-- The values in the coordinate of the neck. -/
theorem val_ny (b : Bool) (i : 𝒩) (h) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.ny hδ hB hℓ eδ i h))) q = (Φ b i).Λ' (N.ed b i q) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) h) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  rw [← N.val_rdS hδ hB hℓ eδ b i h hq]
  cases b
  · refine (val_B hk (R i) _ q).2.trans ((val_reflN hk _ _).trans (congrArg _ (Prod.ext ?_ rfl)))
    change -(q.1 - R i) = R i - q.1; ring
  · exact (val_B hk (R i) _ q).1

/-! ## 2. The gluing map -/

variable {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩]

/-- The constants of the necks. -/
abbrev Csts (J : ∀ i, ComplexStr (V i)) (S : ∀ i, SmLoop (V i)) : Type _ := ∀ i, kerLoops (J i) (S i).1

/-- The anti-glued sections, with the mean values. -/
abbrev Anti (J : ∀ i, ComplexStr (V i)) (S : ∀ i, SmLoop (V i)) (k : ℕ) (hδ : ∀ i, 0 ≤ δ i) : Type _ := ∀ i, Mdl.Sp (V i) k (hδ i) × kerLoops (J i) (S i).1

/-- `(ξ_i, k_i)` from `(k, h)`. -/
def nx (i : 𝒩) : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] P (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) × (kerLoops (J i) (S i).1 × PUnit.{1}) :=
  (N.ny hδ hB hℓ eδ i ∘L ContinuousLinearMap.snd ℝ _ _).prod ((ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ _ _).prod 0)

variable {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1} {μ : 𝒩 → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i))

variable (lam) in
/-- The total gluing map of the neck `i`, at `(k, h)`. -/
def nt (i : 𝒩) : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] (Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × PUnit.{1}) × (Mdl.Sp (V i) (ℓ + m + 1) (hδ i) × kerLoops (J i) (S i).1) :=
  totL (lam i) (S i).2.2 (Mdl.bas (V i)) PUnit.{1} hM (R i) ∘L N.nx hδ hB hℓ eδ i

/-- The constants as sections on `X`: `β k` is `Λ k_i` on the part of the necks which lies in `X`. -/
def IsCst (β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) : Prop := ∀ k b i q, R i - 6 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 →
  sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) (β k) = (Φ b i).Λ (N.ed b i q) ((k i).1 (q.2 : S¹))

variable {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst hB hℓ β) (hR : ∀ i, 7 ≤ R i)

lemma pos_bd {b : Bool} {r : ℝ} {q : ℝ × ℝ} : (b = true → ((pos b r q).1 < r - 1 ↔ q.1 < -1)) ∧ (b = false → ((pos b r q).1 < r - 1 ↔ 1 < q.1)) := by
  constructor
  · rintro rfl; change q.1 + r < r - 1 ↔ _; constructor <;> intro <;> linarith
  · rintro rfl; change r - q.1 < r - 1 ↔ _; constructor <;> intro <;> linarith

lemma pos_bd' {b : Bool} {r c : ℝ} {q : ℝ × ℝ} : (b = true → (r - c < (pos b r q).1 ↔ -c < q.1)) ∧ (b = false → (r - c < (pos b r q).1 ↔ q.1 < c)) := by
  constructor
  · rintro rfl; change _ < q.1 + r ↔ _; constructor <;> intro <;> linarith
  · rintro rfl; change _ < r - q.1 ↔ _; constructor <;> intro <;> linarith

include hR in
/-- The first part of the total gluing map, where the neck lies in `X`. -/
theorem val_side {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (lam : Mdl.Sp (V i) k hd →L[ℝ] kerLoops (J i) (S i).1) (x : P (finrank ℝ (V i)) k hd × (kerLoops (J i) (S i).1 × PUnit.{1})) {b : Bool} {q : ℝ × ℝ} (h1 : R i - 6 < (pos b (R i) q).1) (h2 : (pos b (R i) q).1 < R i - 1) :
    Mdl.val hk (totL lam (S i).2.2 (Mdl.bas (V i)) PUnit.{1} hM (R i) x).1.1 q = Mdl.val hk (cmp b (SFT.Orientation.B _ _ hd (R i) x.1)) q + x.2.1.1 (q.2 : S¹) := by
  cases b
  · exact val_totL_right hk hM (hR i) x ((pos_bd.2 rfl).1 h2) ((pos_bd'.2 rfl).1 h1)
  · exact val_totL_left hk hM (hR i) x ((pos_bd'.1 rfl).1 h1) ((pos_bd.1 rfl).1 h2)

lemma frame_sev (b : Bool) (i : 𝒩) (h : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : (Φ b i).Λ (N.ed b i q) ((Φ b i).Λ' (N.ed b i q) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) h)) = sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) h := by
  rw [(Φ b i).proj _ (ed_mem_U hq) (ed_notMem hq)]; exact sev_proj hB h _

include N hβ hR in
/-- **The gluing map of the sections**, its first part. -/
theorem exists_G : ∃ G : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m,
    (∀ x, ∀ y ∈ a.τ.source, sev hB' (hℓ.trans (Nat.le_succ ℓ)) m y (G x) = sev hB (hℓ.trans (Nat.le_succ ℓ)) m (a.τ y) (x.2 + β x.1)) ∧
    ∀ x i q, |q.1| < 6 → sev hB' (hℓ.trans (Nat.le_succ ℓ)) m (N.pt i q) (G x) = N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (N.nt hδ hB hℓ eδ hM lam i x).1.1 q) :=
  N.exists_glue hδ hB hB' (hℓ.trans (Nat.le_succ ℓ)) (by omega) (by omega) eδ (ContinuousLinearMap.snd ℝ _ _ + β ∘L ContinuousLinearMap.fst ℝ _ _) (fun i => (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _) ∘L N.nt hδ hB hℓ eδ hM lam i) fun x b i q h1 h2 => by
    change (Φ b i).Λ _ (Mdl.val _ (totL _ _ _ _ _ _ (N.nx hδ hB hℓ eδ i x)).1.1 q) = sev hB _ m _ (x.2 + β x.1)
    rw [val_side hM hR _ _ _ h1 h2, map_add, map_add, hβ x.1 b i q h1 h2]
    refine congrArg₂ (· + ·) ?_ rfl
    refine (congrArg _ (N.val_ny hδ hB hℓ eδ b i x.2 h1)).trans (N.frame_sev hB hℓ b i x.2 h1)

include N in
/-- A section on `X` is determined by its values where `τ⁻¹` is defined and near the punctures of the pairs. -/
theorem sec_ext {h h' : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (h1 : ∀ y ∈ a.τ.target, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h')
    (h2 : ∀ b i q, R i - 3 < (pos b (R i) q).1 → sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) h = sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) h') : h = h' := sev_inj hB fun y => by
  by_cases hy : y ∈ a.τ.target
  · exact h1 y hy
  · obtain ⟨b, i, hi⟩ := (N.target y).1 hy
    rcases cases_polar hi.1 with rfl | ⟨p, hp, rfl⟩
    · exact ((mem_maps.1 (sev_mem hB h).1).2.1 _ (N.x_mem b i)).trans ((mem_maps.1 (sev_mem hB h').1).2.1 _ (N.x_mem b i)).symm
    · obtain ⟨q, rfl⟩ := pos_surj b (R i) p
      exact h2 b i q (by linarith [(polar_mem_ccap hp).1 hi])

lemma frame_inv {b : Bool} {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) (v : V i) : (Φ b i).Λ' (N.ed b i q) ((Φ b i).Λ (N.ed b i q) v) = v := (Φ b i).inv _ (ed_mem_U hq) (ed_notMem hq) v

set_option maxHeartbeats 1000000 in
-- the two directions are proved together
include hl hβ hR in
/-- **The gluing map of the sections is a linear isomorphism**: `(k, h) ↦ (G, (the second parts of the total gluing maps)_i)`. -/
theorem exists_S : ∃ T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ,
    (∀ x, ∀ y ∈ a.τ.source, sev hB' (hℓ.trans (Nat.le_succ ℓ)) m y (T x).1 = sev hB (hℓ.trans (Nat.le_succ ℓ)) m (a.τ y) (x.2 + β x.1)) ∧
    (∀ x i q, |q.1| < 6 → sev hB' (hℓ.trans (Nat.le_succ ℓ)) m (N.pt i q) (T x).1 = N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (N.nt hδ hB hℓ eδ hM lam i x).1.1 q)) ∧
    ∀ x i, (T x).2 i = (N.nt hδ hB hℓ eδ hM lam i x).2 := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have hℓ1 : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  have hR4 : ∀ i, 4 ≤ R i := fun i => by linarith [hR i]
  obtain ⟨G, hG1, hG2⟩ := N.exists_G hδ hB hB' hℓ eδ hM (lam := lam) hβ hR
  let T : (Csts J S × (sec hB (ℓ + 1) hℓ1) m) →L[ℝ] ((sec hB' (ℓ + 1) hℓ1) m) × Anti J S (ℓ + m + 1) hδ := G.prod (ContinuousLinearMap.pi fun i => ContinuousLinearMap.snd ℝ _ _ ∘L N.nt hδ hB hℓ eδ hM lam i)
  have hT : ∀ x i, (T x).2 i = (N.nt hδ hB hℓ eδ hM lam i x).2 := fun x i => rfl
  have inj : Injective T := (injective_iff_map_eq_zero T).2 fun x hx => by
    have g0 : G x = 0 := congrArg Prod.fst hx
    have key := fun i => totL_loc hk hM (hl i) (hR4 i) (x := N.nx hδ hB hℓ eδ i x) (by have := congrFun (congrArg Prod.snd hx) i; exact this) fun p hp => by
      have hp6 : |p.1| < 6 := by linarith
      have h1 := hG2 x i p hp6
      rw [g0, map_zero] at h1
      have h2 := congrArg (N.Λ' i (N.pt i p)) h1
      rw [N.inv i _ (pt_mem hp6), map_zero] at h2
      exact h2.symm
    have k0 : x.1 = 0 := funext fun i => (key i).1
    refine Prod.ext k0 (N.sec_ext hB hℓ (fun y hy => ?_) fun b i q hq => ?_)
    · have h1 := hG1 x _ (a.τ.map_target hy)
      rw [g0, a.τ.right_inv hy, k0, map_zero, map_zero, add_zero] at h1
      exact h1.symm.trans (map_zero _).symm
    · have hq6 : R i - 6 < (pos b (R i) q).1 := by linarith
      have h1 : Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.ny hδ hB hℓ eδ i x.2))) q = 0 := by
        cases b
        · exact (key i).2.2 q ((pos_bd'.2 rfl).1 hq)
        · exact (key i).2.1 q ((pos_bd'.1 rfl).1 hq)
      rw [N.val_ny hδ hB hℓ eδ b i x.2 hq6] at h1
      rw [← N.frame_sev hB hℓ b i x.2 hq6, h1, map_zero]; exact (map_zero _).symm
  have surj : Surjective T := by
    choose r hr using fun i => N.exists_readNeck (ℓ := ℓ + 1) (m := m) (k := ℓ + m + 1) hδ hB' hℓ1 (by omega) hk i
    let Y := ((sec hB' (ℓ + 1) hℓ1) m) × Anti J S (ℓ + m + 1) hδ
    let x : ∀ i, Y →L[ℝ] P (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) × (kerLoops (J i) (S i).1 × PUnit.{1}) := fun i =>
      ((totE (S i).2.2 hM (hl i) PUnit.{1} (hR4 i)).symm : _ →L[ℝ] _) ∘L (((r i ∘L ContinuousLinearMap.fst ℝ _ _).prod (0 : Y →L[ℝ] PUnit.{1})).prod (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _))
    have hx : ∀ i z, totL (lam i) (S i).2.2 (Mdl.bas (V i)) PUnit.{1} hM (R i) (x i z) = ((r i z.1, 0), z.2 i) := fun i z => (totE (S i).2.2 hM (hl i) PUnit.{1} (hR4 i)).apply_symm_apply _
    let κ : Y →L[ℝ] Csts J S := ContinuousLinearMap.pi fun i => ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L x i
    let u : ∀ i, Y →L[ℝ] Mdl.Sp (V i) (ℓ + m + 1) (hδ i) := fun i => LinearMap.toContinuousLinearMap (cutL (Mdl.bas (V i)) (J i) (ℓ + m + 1) (hδ i) (S i).2.2 (test_kR hM (R i))) ∘L ContinuousLinearMap.proj i ∘L κ
    have hu : ∀ z i (q : ℝ × ℝ), |q.1| < 6 → Mdl.val hk (u i z) q = (κ z i).1 (q.2 : S¹) := fun z i q hq => by
      refine (SFT.Filler.val_cutL' hk (test_kR hM (R i)) (κ z i) q).trans ?_
      rw [kR_one hM (by linarith [hR i, (abs_lt.1 hq).1]) (by linarith [hR i, (abs_lt.1 hq).2]), one_smul]
    have h6 : ∀ {b i} {q : ℝ × ℝ}, R i - 6 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → |q.1| < 6 := fun {b i q} h1 h2 => by
      cases b
      · exact abs_lt.2 ⟨by linarith [(pos_bd.2 rfl).1 h2], (pos_bd'.2 rfl).1 h1⟩
      · exact abs_lt.2 ⟨(pos_bd'.1 rfl).1 h1, by linarith [(pos_bd.1 rfl).1 h2]⟩
    obtain ⟨β', b1, b2⟩ := N.exists_glue hδ hB hB' hℓ1 (by omega) hk eδ (β ∘L κ) u fun z b i q h1 h2 => by
      rw [hu z i q (h6 h1 h2)]; exact (hβ (κ z) b i q h1 h2).symm
    have near : ∀ b i (q : ℝ × ℝ), R i - 3 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → |q.1| ≤ 3 := fun b i q h1 h2 => by
      cases b
      · exact abs_le.2 ⟨by linarith [(pos_bd.2 rfl).1 h2], ((pos_bd'.2 rfl).1 h1).le⟩
      · exact abs_le.2 ⟨((pos_bd'.1 rfl).1 h1).le, by linarith [(pos_bd.1 rfl).1 h2]⟩
    have hval : ∀ (z : Y) i (q : ℝ × ℝ), |q.1| ≤ 3 → N.Λ i (N.pt i q) (Mdl.val hk (r i z.1) q) = sev hB' hℓ1 m (N.pt i q) z.1 := fun (z : Y) i q hq => by
      have h1 : |q.1| < 6 := by linarith
      rw [hr i z.1 q h1, Psi_one hq, one_smul, N.proj i _ (pt_mem h1)]
      exact sev_proj hB' z.1 _
    obtain ⟨H, c1, c2⟩ := N.exists_unglue hδ hB hB' hℓ1 (by omega) hk eδ (ContinuousLinearMap.fst ℝ _ _ - β') (fun b i => cmpL b ∘L (SFT.Orientation.B (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) (R i)).toContinuousLinearMap ∘L ContinuousLinearMap.fst ℝ _ _ ∘L x i) fun z b i q h1 h2 => by
      have h1' : R i - 6 < (pos b (R i) q).1 := by linarith
      have e1 := val_side hM hR hk (lam i) (x i z) h1' h2
      rw [hx] at e1
      have e2 := hval z i q (near b i q h1 h2)
      rw [show Mdl.val hk (r i z.1) q = _ from e1, map_add] at e2
      have e3 := b2 z i q (h6 h1' h2)
      rw [hu z i q (h6 h1' h2)] at e3
      change _ = sev hB' hℓ1 m _ (z.1 - β' z)
      rw [map_sub, e3, ← e2]
      refine Eq.trans ?_ (add_sub_cancel_right _ _).symm
      exact congrArg (fun w => N.Λ i (N.pt i q) (Mdl.val hk w q)) (cmpL_apply b _)
    intro z
    refine ⟨(κ z, H z), ?_⟩
    have hy : ∀ b i q, R i - 3 < (pos b (R i) q).1 → Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nx hδ hB hℓ eδ i ((κ z, H z) : Csts J S × _)).1)) q = Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (x i z).1)) q := fun b i q hq => by
      have hq6 : R i - 6 < (pos b (R i) q).1 := by linarith
      refine (N.val_ny hδ hB hℓ eδ b i (H z) hq6).trans ?_
      rw [c2 z b i q hq, N.frame_inv hq6]
      exact congrArg (fun w => Mdl.val hk w q) (cmpL_apply b _)
    have y1 : ∀ i (q : ℝ × ℝ), -3 < q.1 → _ := fun i q hq => hy true i q ((pos_bd'.1 rfl).2 hq)
    have y2 : ∀ i (q : ℝ × ℝ), q.1 < 3 → _ := fun i q hq => hy false i q ((pos_bd'.2 rfl).2 hq)
    have core : ∀ y ∈ a.τ.source, sev hB' hℓ1 m y (G (κ z, H z)) = sev hB' hℓ1 m y z.1 := fun y h1 => by
      rw [hG1 _ y h1]
      change sev hB hℓ1 m _ (H z + β (κ z)) = _
      have h2 := b1 z y h1
      rw [map_add, c1 z _ (a.τ.map_source h1), a.τ.left_inv h1, show sev hB hℓ1 m (a.τ y) (β (κ z)) = _ from h2.symm]
      change sev hB' hℓ1 m y (z.1 - β' z) + _ = _
      rw [map_sub, sub_add_cancel]
    refine Prod.ext (sev_inj hB' fun y => ?_) (funext fun i => ?_)
    · by_cases h1 : y ∈ a.τ.source
      · exact core y h1
      · obtain ⟨i, hi⟩ := N.cover y h1
        obtain ⟨q, hq, rfl⟩ := exists_pt hi
        have hq1 : |q.1| < 3 := by
          by_contra hc
          rcases le_abs.1 (not_lt.1 hc) with h | h
          · exact h1 (N.core false i q (lt_pos hq false) ((pos_bd.2 rfl).2 (by linarith))).1
          · exact h1 (N.core true i q (lt_pos hq true) ((pos_bd.1 rfl).2 (by linarith))).1
        refine (hG2 _ i q hq).trans ?_
        rw [nt, ContinuousLinearMap.comp_apply, totL_fst_congr hk hM (hl i) (R := R i) (x := N.nx hδ hB hℓ eδ i ((κ z, H z) : Csts J S × _)) (x' := x i z) rfl (y1 i) (y2 i) hq1, hx]
        exact hval z i q hq1.le
    · rw [hT, nt, ContinuousLinearMap.comp_apply, totL_snd_congr hk hM (hl i) (R := R i) (x := N.nx hδ hB hℓ eδ i ((κ z, H z) : Csts J S × _)) (x' := x i z) (y1 i) (y2 i), hx]
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 inj) (LinearMap.range_eq_top.2 surj), hG1, hG2, hT⟩

end NeckSurf

end SFT.Orientation
