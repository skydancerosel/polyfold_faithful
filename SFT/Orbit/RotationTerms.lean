import SFT.Orbit.CutoffTerms

/-!
# Rotations and shifts of the half-cylinders

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, §3.1: the group of the
automorphisms of the disk pair acts on the spaces `H^{ℓ,δ}(ℝ^± × S¹)` by rotations.  The action is
sc-smooth (it is not smooth level by level: a derivative in the angle costs one level).

* `movP e h (s,t) = h(s + e₁, t + e₂)` on `ℝ⁺ × S¹` and `movN e h (s',t') = h(s' - e₁, t' + e₂)` on
  `ℝ⁻ × S¹`, for `e₁ ≥ 0`; `rotP θ = movP (0,θ)`, `rotN θ = movN (0,θ)`.  The values are `movP_mk`, `movN_mk`.
* **`isScFam_movP`, `isScFam_movN`**: for a smooth function `e = d(p)` of a parameter `p ∈ B` with
  `d₁ ≥ 0` these families are in the class `IsScFam n` for every `n`.
* **`isScSmooth_rotP`, `isScSmooth_rotN`**: `(θ, h) ↦ h(·, · + θ)` is sc-smooth on `ℝ ⊕ H^{ℓ,δ}`, for values
  in `ℝ^ι`; `rotP_add`, `rotP_int`: the rotations form an action of `ℝ/ℤ`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "Hp" => scHalfPosOff ℓ δ h0 hmono
local notation "Hn" => scHalfNegOff ℓ δ h0 hmono

/-- `h ↦ h(s + e₁, t + e₂)` on `ℝ⁺ × S¹`, for `e₁ ≥ 0`. -/
def movP (e : ℝ × ℝ) : ScOperator (Hp) (Hp) :=
  resOp (Trans257.tr257_shSc δ h0 hmono ℓ (-e.1, -e.2)) (Ioi 0) (Ioi 0)
    measurableSet_Ioi measurableSet_Ioi

/-- `h ↦ h(s' - e₁, t' + e₂)` on `ℝ⁻ × S¹`, for `e₁ ≥ 0`. -/
def movN (e : ℝ × ℝ) : ScOperator (Hn) (Hn) :=
  resOp (Trans257.tr257_shSc δ h0 hmono ℓ (e.1, -e.2)) (Iio 0) (Iio 0)
    measurableSet_Iio measurableSet_Iio

/-- **The rotation** `h ↦ h(s, t + θ)` on `ℝ⁺ × S¹`. -/
def rotP (θ : ℝ) : ScOperator (Hp) (Hp) := movP ℓ δ h0 hmono (0, θ)

/-- **The rotation** `h ↦ h(s', t' + θ)` on `ℝ⁻ × S¹`. -/
def rotN (θ : ℝ) : ScOperator (Hn) (Hn) := movN ℓ δ h0 hmono (0, θ)

variable {ℓ δ h0 hmono}

lemma keeps_shSc (e : ℝ × ℝ) {I : Set ℝ} (h : ∀ s ∈ I, s - e.1 ∈ I) :
    Keeps (Trans257.tr257_shSc δ h0 hmono ℓ e) I I :=
  fun _ _ hu => van_shH hu e.1 e.2 h

/-- The value: `[u] ↦ [u(s + e₁, t + e₂)]`. -/
theorem movP_mk {e : ℝ × ℝ} (he : 0 ≤ e.1) (m : ℕ) (u : H (ℓ + m) (hdm m)) :
    movP ℓ δ h0 hmono e m (qPo ℓ δ h0 hmono m u) = qPo ℓ δ h0 hmono m (shH (-e.1) (-e.2) u) :=
  resOp_mk (keeps_shSc _ fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith) _ _ m u

/-- The value: `[u] ↦ [u(s' - e₁, t' + e₂)]`. -/
theorem movN_mk {e : ℝ × ℝ} (he : 0 ≤ e.1) (m : ℕ) (u : H (ℓ + m) (hdm m)) :
    movN ℓ δ h0 hmono e m (qNo ℓ δ h0 hmono m u) = qNo ℓ δ h0 hmono m (shH e.1 (-e.2) u) :=
  resOp_mk (keeps_shSc _ fun s hs => by simp only [mem_Iio] at hs ⊢; linarith) _ _ m u

theorem rotP_mk (θ : ℝ) (m : ℕ) (u : H (ℓ + m) (hdm m)) :
    rotP ℓ δ h0 hmono θ m (qPo ℓ δ h0 hmono m u) = qPo ℓ δ h0 hmono m (shH 0 (-θ) u) :=
  (movP_mk le_rfl m u).trans (by rw [neg_zero])

theorem rotN_mk (θ : ℝ) (m : ℕ) (u : H (ℓ + m) (hdm m)) :
    rotN ℓ δ h0 hmono θ m (qNo ℓ δ h0 hmono m u) = qNo ℓ δ h0 hmono m (shH 0 (-θ) u) :=
  movN_mk le_rfl m u

/-! ### The action of `ℝ/ℤ` -/

theorem rotP_add (θ θ' : ℝ) (m : ℕ) (x : (Hp) m) :
    rotP ℓ δ h0 hmono (θ + θ') m x = rotP ℓ δ h0 hmono θ m (rotP ℓ δ h0 hmono θ' m x) := by
  obtain ⟨u, rfl⟩ : ∃ u, qPo ℓ δ h0 hmono m u = x := Submodule.mkQ_surjective _ x
  rw [rotP_mk, rotP_mk, rotP_mk, shH_comp_shH, add_zero, ← neg_add_rev, add_comm θ θ']

theorem rotN_add (θ θ' : ℝ) (m : ℕ) (x : (Hn) m) :
    rotN ℓ δ h0 hmono (θ + θ') m x = rotN ℓ δ h0 hmono θ m (rotN ℓ δ h0 hmono θ' m x) := by
  obtain ⟨u, rfl⟩ : ∃ u, qNo ℓ δ h0 hmono m u = x := Submodule.mkQ_surjective _ x
  rw [rotN_mk, rotN_mk, rotN_mk, shH_comp_shH, add_zero, ← neg_add_rev, add_comm θ θ']

lemma shH_zero_int {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (j : ℤ) (u : H n hd) : shH 0 (-(j : ℝ)) u = u := by
  rw [← Int.cast_neg, ← zero_add ((-j : ℤ) : ℝ), shH_int, shH_zero_zero]

theorem rotP_int (j : ℤ) (m : ℕ) (x : (Hp) m) : rotP ℓ δ h0 hmono j m x = x := by
  obtain ⟨u, rfl⟩ : ∃ u, qPo ℓ δ h0 hmono m u = x := Submodule.mkQ_surjective _ x
  rw [rotP_mk, shH_zero_int]

theorem rotN_int (j : ℤ) (m : ℕ) (x : (Hn) m) : rotN ℓ δ h0 hmono j m x = x := by
  obtain ⟨u, rfl⟩ : ∃ u, qNo ℓ δ h0 hmono m u = x := Submodule.mkQ_surjective _ x
  rw [rotN_mk, shH_zero_int]

/-! ### The class, and sc-smoothness -/

/-- A smooth family of shift-rotations preserving the vanishing on `I × S¹` is in the class. -/
theorem isScFam_resOp_sh {I : Set ℝ} (hI : MeasurableSet I) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {B : Set P} (hB : IsOpen B) {e : P → ℝ × ℝ} (he : ContDiffOn ℝ ∞ e B)
    (hIe : ∀ p ∈ B, ∀ s ∈ I, s - (e p).1 ∈ I) (n : ℕ) :
    IsScFam n P (scRestrOff ℓ δ h0 hmono I hI) (scRestrOff ℓ δ h0 hmono I hI) B
      (fun p => resOp (Trans257.tr257_shSc δ h0 hmono ℓ (e p)) I I hI hI) := by
  have h1 := Trans257.tr257_isScFam_term (δ := δ) (h0 := h0) (hmono := hmono) n ℓ
    (resQ ℓ δ h0 hmono I hI) hB (g := fun _ => (1 : ℝ)) contDiffOn_const he (ScOperator.id _)
  refine IsScFam.descend hB (resQ ℓ δ h0 hmono I hI) (resQ_surjective ℓ δ h0 hmono I hI)
    (fun p hp m x => ?_) h1
  exact (resOp_mk (keeps_shSc _ (hIe p hp)) hI hI m x).trans (one_smul ℝ _).symm

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {B : Set P} {e : P → ℝ × ℝ}

/-- **Shift-rotations on `ℝ⁺`** with a smooth parameter are in the class for every `n`. -/
theorem isScFam_movP (hB : IsOpen B) (he : ContDiffOn ℝ ∞ e B) (hpos : ∀ p ∈ B, 0 ≤ (e p).1)
    (n : ℕ) : IsScFam n P (Hp) (Hp) B (fun p => movP ℓ δ h0 hmono (e p)) :=
  isScFam_resOp_sh measurableSet_Ioi hB (e := fun p => (-(e p).1, -(e p).2))
    ((contDiff_fst.comp_contDiffOn he).neg.prodMk (contDiff_snd.comp_contDiffOn he).neg)
    (fun p hp s hs => by
      have := hpos p hp
      simp only [mem_Ioi] at hs ⊢; linarith) n

/-- **Shift-rotations on `ℝ⁻`** with a smooth parameter are in the class for every `n`. -/
theorem isScFam_movN (hB : IsOpen B) (he : ContDiffOn ℝ ∞ e B) (hpos : ∀ p ∈ B, 0 ≤ (e p).1)
    (n : ℕ) : IsScFam n P (Hn) (Hn) B (fun p => movN ℓ δ h0 hmono (e p)) :=
  isScFam_resOp_sh measurableSet_Iio hB (e := fun p => ((e p).1, -(e p).2))
    ((contDiff_fst.comp_contDiffOn he).prodMk (contDiff_snd.comp_contDiffOn he).neg)
    (fun p hp s hs => by
      have := hpos p hp
      simp only [mem_Iio] at hs ⊢; linarith) n

theorem isScFam_rotP (n : ℕ) : IsScFam n ℝ (Hp) (Hp) univ (rotP ℓ δ h0 hmono) :=
  isScFam_movP isOpen_univ (e := fun θ : ℝ => (0, θ))
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => le_rfl) n

theorem isScFam_rotN (n : ℕ) : IsScFam n ℝ (Hn) (Hn) univ (rotN ℓ δ h0 hmono) :=
  isScFam_movN isOpen_univ (e := fun θ : ℝ => (0, θ))
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => le_rfl) n

variable (ι : Type) [Fintype ι]

/-- **The rotation action is sc-smooth**: `(θ, h) ↦ h(·, · + θ)` on `ℝ ⊕ H^{ℓ,δ}(ℝ⁺ × S¹, ℝ^ι)`. -/
theorem isScSmooth_rotP : IsScSmooth (famDom (vecSc ι (Hp)) (univ : Set ℝ))
    (famMap fun θ => vecOp (ι := ι) (rotP ℓ δ h0 hmono θ)) :=
  isScSmooth_famMap isOpen_univ fun n => isScFam_vec (isScFam_rotP n)

/-- **The rotation action is sc-smooth**: `(θ, h) ↦ h(·, · + θ)` on `ℝ ⊕ H^{ℓ,δ}(ℝ⁻ × S¹, ℝ^ι)`. -/
theorem isScSmooth_rotN : IsScSmooth (famDom (vecSc ι (Hn)) (univ : Set ℝ))
    (famMap fun θ => vecOp (ι := ι) (rotN ℓ δ h0 hmono θ)) :=
  isScSmooth_famMap isOpen_univ fun n => isScFam_vec (isScFam_rotN n)

/-- **Shift-rotations with a smooth parameter are sc-smooth** on `ℝ⁺ × S¹`. -/
theorem isScSmooth_movP [FiniteDimensional ℝ P] (hB : IsOpen B) (he : ContDiffOn ℝ ∞ e B)
    (hpos : ∀ p ∈ B, 0 ≤ (e p).1) : IsScSmooth (famDom (vecSc ι (Hp)) B)
      (famMap fun p => vecOp (ι := ι) (movP ℓ δ h0 hmono (e p))) :=
  isScSmooth_famMap hB fun n => isScFam_vec (isScFam_movP hB he hpos n)

/-- **Shift-rotations with a smooth parameter are sc-smooth** on `ℝ⁻ × S¹`. -/
theorem isScSmooth_movN [FiniteDimensional ℝ P] (hB : IsOpen B) (he : ContDiffOn ℝ ∞ e B)
    (hpos : ∀ p ∈ B, 0 ≤ (e p).1) : IsScSmooth (famDom (vecSc ι (Hn)) B)
      (famMap fun p => vecOp (ι := ι) (movN ℓ δ h0 hmono (e p))) :=
  isScSmooth_famMap hB fun n => isScFam_vec (isScFam_movN hB he hpos n)

end SFT
