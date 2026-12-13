import GWMemoir.NTGlueSmEq
import GWMemoir.GlueKGlued

/-!
# The centre bound and compactness at `a = 0` at a node pair on any nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 5.5
(pp. 152–160) with `J` constant, and Proposition 4.23 (p. 118), bullet (3), at a constant map
`u ≡ q` from a nodal surface `Xs`, on the data `P : NTSmNode J A δ h0 hmono` at a node pair.  The
argument is that of `GWMemoir.GlueKEstimateAbs`, `GWMemoir.GlueKEstimate`,
`GWMemoir.GlueKGluedBlk`, `GWMemoir.GlueKGluedEq` and `GWMemoir.GlueKGlued` with the sections and
the fibre of `Xs`; it is local to the two necks.

* `NTSmGlueKCentre`, `NTSmGlueKGlued`: the centre bound with an exponentially small remainder,
  and its glued part; `ntSmGlueKGlued` proves the latter.
* **`ntSmGlueKEstimate_std`**: `NTSmGlueKEstimate` holds.
* **`ntSmGlueCompactZero_std`**, **`ntSmGlueCompact_std`**: with `NTSmGlobal` (the inputs on `D`
  of the whole surface), the family `ntSmGlueFam` has the compactness property at `a₀ = 0`, and
  at every `|a₀| < a₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir

open Neck (βa IsCutoff shH reflH mulHL trH kq dβa glCutZ mult_glCutZ glCutZ_one
  mult_deriv_glCutZ glKG_T glLength glTwist isCutoff_stdCutoff)
section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "SF" => fibreSc J A δ h0 hmono P.hdF
local notation "DD" => ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF

/-- **The centre bound with an exponentially small remainder**: on every level `m`,
`‖K_a h‖ ≤ C ‖D h + K_a h‖ + C' e^{-κ R} ‖h‖` for `0 < |a| < a₀` with `R = φ(|a|) ≥ ρ`. -/
def NTSmGlueKCentre : Prop :=
  ∀ m : ℕ, ∃ C C' κ ρ : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 < κ ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P),
    ρ ≤ glLength a → ∀ x : SE m,
      ‖(ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x‖ ≤
        C * ‖(DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x‖ +
          C' * Real.exp (-(κ * glLength a)) * ‖x‖


/-- **`NTSmGlueKCentre` gives `NTSmGlueKEstimate`.** -/
theorem ntSmGlueKEstimate_of_centre (hg : NTSmGlobal J δ h0 hmono P) (hC : NTSmGlueKCentre J δ h0 hmono P) :
    NTSmGlueKEstimate J δ h0 hmono P := by
  intro m
  obtain ⟨C, C', κ, ρ, hC0, hC'0, hκ, hb⟩ := hC m
  obtain ⟨CD, hCD, hD⟩ := ntSmGlueD_estimate J δ h0 hmono P hg m
  obtain ⟨ρ', hρ'⟩ := exists_exp_le hκ (show 0 < 1 / (2 * (C' * CD + 1)) by positivity)
  refine ⟨2 * C + 1, glSmall (max ρ ρ'), glSmall_pos _, fun a ha ha0 har x => ?_⟩
  have hR : max ρ ρ' < glLength a := lt_glLength ha har
  set K := (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator
  set c := ntSmGlueCstL J δ h0 hmono P m (ntSmGlueEllL J δ h0 hmono P m x)
  set x' := x - c
  have hKc : K m c = 0 := by
    have h := ntSmGlueKPlus_glueCst J δ h0 hmono P a m
      (ntSmGlueEllL J δ h0 hmono P m x)
    rwa [ntSmGlueKPlus_of J δ h0 hmono P ⟨ha, ha0⟩] at h
  have hDc : DD m c = 0 := ntSmCrScN_glueCst J δ h0 hmono P m _
  have hKx : K m x' = K m x := by simp only [x', map_sub, hKc, sub_zero]
  have hPx : (DD + K) m x' = (DD + K) m x := by
    simp only [x', ScOperator.add_apply, map_sub, hKc, hDc, add_zero, sub_zero]
  have hDx : DD m x' = DD m x := by simp only [x', map_sub, hDc, sub_zero]
  have hell : ntSmGlueEllL J δ h0 hmono P m x' = 0 := by
    simp only [x', c, map_sub, ntSmGlueEllL_cst, sub_self]
  have hx' : ‖x'‖ ≤ CD * ‖DD m x‖ := by
    have := hD x'
    rwa [hell, norm_zero, add_zero, hDx] at this
  have hb' := hb a ha ha0 (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hR)) x'
  rw [hKx, hPx] at hb'
  have he : Real.exp (-(κ * glLength a)) ≤ 1 / (2 * (C' * CD + 1)) :=
    hρ' _ (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hR))
  set Pq := ‖(DD + K) m x‖
  set k := ‖K m x‖
  have hDle : ‖DD m x‖ ≤ Pq + k := by
    have e : DD m x = (DD + K) m x - K m x := by
      simp only [ScOperator.add_apply, add_sub_cancel_right]
    rw [e]; exact norm_sub_le _ _
  have h1 : C' * Real.exp (-(κ * glLength a)) * ‖x'‖ ≤ (Pq + k) / 2 := by
    have hpos : 0 ≤ Real.exp (-(κ * glLength a)) := (Real.exp_pos _).le
    calc C' * Real.exp (-(κ * glLength a)) * ‖x'‖
        ≤ C' * Real.exp (-(κ * glLength a)) * (CD * (Pq + k)) := by
          gcongr; exact hx'.trans (mul_le_mul_of_nonneg_left hDle hCD)
      _ = (C' * CD) * Real.exp (-(κ * glLength a)) * (Pq + k) := by ring
      _ ≤ (C' * CD + 1) * (1 / (2 * (C' * CD + 1))) * (Pq + k) := by
          gcongr
          linarith
      _ = (Pq + k) / 2 := by field_simp
  have : k ≤ C * Pq + (Pq + k) / 2 := hb'.trans (by linarith)
  have hP : 0 ≤ Pq := norm_nonneg _
  change k ≤ (2 * C + 1) * Pq
  nlinarith

end Glue

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "DD" => ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF

/-- **The glued part of the centre bound** (proof of Memoir Proposition 5.5, pp. 152–160): on
every level `m`, `‖K_a h‖ ≤ C (‖(D + K_a) h‖ + e^{δ_m R/2} ‖(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')‖) +
C' e^{-κR} ‖h‖` for `0 < |a| < a₀` with `R = φ(|a|) ≥ ρ`. -/
def NTSmGlueKGlued : Prop :=
  ∀ m : ℕ, ∃ C C' κ ρ : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 < κ ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P),
    ρ ≤ glLength a → ∀ x : SE m,
      ‖(ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x‖ ≤
        C * (‖(DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x‖ +
          Real.exp (δ m * glLength a / 2) *
            ‖ntSmGlKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx)
              (P.jy) m x.1‖) +
          C' * Real.exp (-(κ * glLength a)) * ‖x‖

/-- **`NTSmGlueKGlued` gives `NTSmGlueKCentre`**: the anti-glued term is absorbed by
`ntSmGlKE_anti_bound`. -/
theorem ntSmGlueKCentre_of_glued (hK : NTSmGlueKGlued J δ h0 hmono P) :
    NTSmGlueKCentre J δ h0 hmono P := by
  intro m
  obtain ⟨C, C', κ, ρ, hC, hC', hκ, hb⟩ := hK m
  obtain ⟨CA, hCA, hA'⟩ := ntSmGlKE_anti_bound J δ h0 hmono P m
  refine ⟨C * (1 + CA), C', κ, max ρ 4, by positivity, hC', hκ, fun a ha ha0 hR x => ?_⟩
  set Pq := ‖(DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x‖
  have h1 := hb a ha ha0 ((le_max_left _ _).trans hR) x
  have h2 := hA' a ha ha0 ((le_max_right _ _).trans hR) x
  have hE : Real.exp (δ m * glLength a / 2) * Real.exp (-(δ m * glLength a / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hEp := (Real.exp_pos (δ m * glLength a / 2)).le
  have h3 : Real.exp (δ m * glLength a / 2) *
      ‖ntSmGlKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx)
        (P.jy) m x.1‖ ≤ CA * Pq := by
    calc _ ≤ Real.exp (δ m * glLength a / 2) *
          (CA * Real.exp (-(δ m * glLength a / 2)) * Pq) := by gcongr
      _ = CA * Pq * (Real.exp (δ m * glLength a / 2) * Real.exp (-(δ m * glLength a / 2))) := by
          ring
      _ = CA * Pq := by rw [hE, mul_one]
  calc _ ≤ _ := h1
    _ ≤ C * (Pq + CA * Pq) + C' * Real.exp (-(κ * glLength a)) * ‖x‖ := by gcongr
    _ = C * (1 + CA) * Pq + C' * Real.exp (-(κ * glLength a)) * ‖x‖ := by ring

/-- **`NTSmGlueKEstimate` from the glued part.** -/
theorem ntSmGlueKEstimate_of_glued (hg : NTSmGlobal J δ h0 hmono P) (hK : NTSmGlueKGlued J δ h0 hmono P) :
    NTSmGlueKEstimate J δ h0 hmono P :=
  ntSmGlueKEstimate_of_centre J δ h0 hmono P hg
    (ntSmGlueKCentre_of_glued J δ h0 hmono P hK)

end Glue

section Blk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (n : ℕ) (J₀ : E →L[ℝ] E)

/-- `v_k = ψ_d ι((χ ⊕_a(v₀)_k)(· + R/2))`, `d = δ_{n+1}`. -/
abbrev ntSmGlKG_V (R ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) :
    Fin (Module.finrank ℝ E) → H (2 + n + 1) zle :=
  fun l => glKG_v δ h0 hmono hβ R n (glKG_hd δ h0 hmono n)
    (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n l v0)

lemma ntSmGlKG_incl32_reflH (R ϑ : ℝ) (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    incl32L δ h0 hmono n (reflH R ϑ u) = shH R ϑ (reflH 0 0 (incl32L δ h0 hmono n u)) := by
  rw [Neck.shH_comp_reflH, zero_add, zero_add]
  exact valCLM_injective rfl

/-- **`L v` in four pieces.** -/
theorem ntSmGlKG_Lop_split (R ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n)
    (Y : (fibreBlocks A δ h0 hmono) n)
    (heq : ∀ k, mulHL (glCutZ R) (mult_glCutZ R (2 + n))
        (ntSmGlDbar δ h0 hmono n J₀ (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n) k v0) =
      (2 : ℝ) • mulHL (glCutZ R) (mult_glCutZ R (2 + n)) (ntHat δ h0 hmono hβ R ϑ jx jy n k Y))
    (k : Fin (Module.finrank ℝ E)) :
    Lop (2 + n) (Jm J₀) hβ (glKG_hd δ h0 hmono n).le (ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0) k =
      glKG_T hβ (glKG_hd δ h0 hmono n).le R (mult_deriv_glCutZ R (2 + n)) (Neck.m1 hβ R (2 + n))
          (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v0)) +
        glKG_T hβ (glKG_hd δ h0 hmono n).le R (mult_deriv_glCutZ R (2 + n)) (Neck.m2 hβ R (2 + n))
          (incl32L δ h0 hmono n (ntWN δ h0 hmono R ϑ jy n k v0)) +
        (2 : ℝ) • glKG_T hβ (glKG_hd δ h0 hmono n).le R (mult_glCutZ R (2 + n))
          (Neck.m1 hβ R (2 + n)) (ntGP δ h0 hmono jx n k Y) +
        (2 : ℝ) • glKG_T hβ (glKG_hd δ h0 hmono n).le R (mult_glCutZ R (2 + n))
          (Neck.m2 hβ R (2 + n)) (ntGN δ h0 hmono R ϑ jy n k Y) := by
  rw [glKG_Lop_v]
  have hdb : glKG_dbar δ h0 hmono n (Jm J₀) (fun l => ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n l v0) k =
      ntSmGlDbar δ h0 hmono n J₀ (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n) k v0 := by
    rw [ntSmGlDbar_apply]; rfl
  rw [hdb, heq k]
  have hi : incl32L δ h0 hmono n (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n k v0) =
      mulHL _ (Neck.m1 hβ R (2 + n)) (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v0)) +
        mulHL _ (Neck.m2 hβ R (2 + n)) (incl32L δ h0 hmono n (ntWN δ h0 hmono R ϑ jy n k v0)) := by
    simp only [ntSmGlGlueW, add_apply, ContinuousLinearMap.comp_apply, map_add]
    rw [Neck.inclH_mulHL (by omega) le_rfl (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n)),
      Neck.inclH_mulHL (by omega) le_rfl (Neck.m2 hβ R (3 + n)) (Neck.m2 hβ R (2 + n))]
  rw [hi]
  simp only [ntHat, add_apply, ContinuousLinearMap.comp_apply, glKG_T,
    map_add, map_smul, smul_add, add_assoc]

/-- **The bound on `L v`** (`R ≥ 8`): `‖L v‖ ≤ K (e^{-δ_n R/2} ‖Y‖ + e^{-d(R/2 - 4)} ‖v₀‖)`. -/
theorem ntSmGlKG_Lop_bound : ∃ K, 0 ≤ K ∧ ∀ R, 8 ≤ R → ∀ (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n)
    (Y : (fibreBlocks A δ h0 hmono) n),
    (∀ k, mulHL (glCutZ R) (mult_glCutZ R (2 + n))
        (ntSmGlDbar δ h0 hmono n J₀ (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n) k v0) =
      (2 : ℝ) • mulHL (glCutZ R) (mult_glCutZ R (2 + n)) (ntHat δ h0 hmono hβ R ϑ jx jy n k Y)) →
    ‖Lop (2 + n) (Jm J₀) hβ (glKG_hd δ h0 hmono n).le (ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0)‖ ≤
      K * (Real.exp (-(δ n * R / 2)) * ‖Y‖ +
        Real.exp (-(δ (n + 1) * (R / 2 - 4))) * ‖v0‖) := by
  have hn : 0 ≤ δ n := Neck.δ_nonneg δ h0 hmono n
  have hdl := (glKG_hd δ h0 hmono n).le
  have hnd : δ n ≤ δ (n + 1) := hmono.monotone (Nat.le_succ n)
  obtain ⟨K1, hK1, b1⟩ := Neck.glKG_rem hβ hdl hn (F := id) contDiff_id (2 + n)
  obtain ⟨K2, hK2, b2⟩ := Neck.glKG_rem hβ hdl hn (F := fun b => 1 - b)
    (contDiff_const.sub contDiff_id) (2 + n)
  obtain ⟨K3, hK3, b3⟩ := Neck.glKG_main hβ hdl hn hnd (F := id) contDiff_id (2 + n)
  obtain ⟨K4, hK4, b4⟩ := Neck.glKG_main hβ hdl hn hnd (F := fun b => 1 - b)
    (contDiff_const.sub contDiff_id) (2 + n)
  set NP := fun k : Fin (Module.finrank ℝ E) =>
    (incl32L δ h0 hmono n).comp (neckWL δ h0 hmono n (jx, k))
  set NN := fun k : Fin (Module.finrank ℝ E) =>
    (reflH 0 0).comp ((incl32L δ h0 hmono n).comp (neckWL δ h0 hmono n (jy, k)))
  set FP := fun k : Fin (Module.finrank ℝ E) => ntGP δ h0 hmono jx n k
  set FN := fun k : Fin (Module.finrank ℝ E) =>
    -((reflH (A.s0 jy) 0).comp (ntFibNeck δ h0 hmono n (jy, k)))
  set M := ∑ k, (‖NP k‖ + ‖NN k‖ + ‖FP k‖ + ‖FN k‖)
  have hM : ∀ k, ‖NP k‖ + ‖NN k‖ + ‖FP k‖ + ‖FN k‖ ≤ M := fun k =>
    Finset.single_le_sum (f := fun k => ‖NP k‖ + ‖NN k‖ + ‖FP k‖ + ‖FN k‖)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨(K1 + K2 + 2 * (K3 + K4)) * M, by positivity, fun R hR ϑ v0 Y heq => ?_⟩
  have e1 := (Real.exp_pos (-(δ n * R / 2))).le
  have e2 := (Real.exp_pos (-(δ (n + 1) * (R / 2 - 4)))).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [ntSmGlKG_Lop_split δ h0 hmono hβ jx jy n J₀ R ϑ v0 Y heq k]
  have hk := hM k
  -- the four pieces
  have t1 := (b1 R hR (mult_deriv_glCutZ R (2 + n)) (Neck.m1 hβ R (2 + n))).1 (NP k v0)
  have t2 := (b2 R hR (mult_deriv_glCutZ R (2 + n)) (Neck.m2 hβ R (2 + n))).2 ϑ (NN k v0)
  have t3 := (b3 R hR (mult_glCutZ R (2 + n)) (Neck.m1 hβ R (2 + n))).1 (FP k Y)
  have t4 := (b4 R hR (mult_glCutZ R (2 + n)) (Neck.m2 hβ R (2 + n))).2 ϑ (FN k Y)
  have q1 : incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v0) = NP k v0 := rfl
  have q2 : incl32L δ h0 hmono n (ntWN δ h0 hmono R ϑ jy n k v0) = shH R ϑ (NN k v0) :=
    ntSmGlKG_incl32_reflH δ h0 hmono n R ϑ _
  have q3 : ntGP δ h0 hmono jx n k Y = FP k Y := rfl
  have q4 : ntGN δ h0 hmono R ϑ jy n k Y = shH R ϑ (FN k Y) := ntSmGlN_eq_shH δ h0 hmono jy n R ϑ k Y
  rw [q1, q2, q3, q4]
  have n1 := (NP k).le_opNorm v0
  have n2 := (NN k).le_opNorm v0
  have n3 := (FP k).le_opNorm Y
  have n4 := (FN k).le_opNorm Y
  have hv := norm_nonneg v0
  have hY := norm_nonneg Y
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (norm_add_le _ _) le_rfl)) le_rfl) |>.trans ?_
  rw [norm_smul, norm_smul, Real.norm_two]
  have p1 := norm_nonneg (NP k)
  have p2 := norm_nonneg (NN k)
  have p3 := norm_nonneg (FP k)
  have p4 := norm_nonneg (FN k)
  have a1 : ‖NP k v0‖ ≤ M * ‖v0‖ := n1.trans (mul_le_mul_of_nonneg_right (by linarith) hv)
  have a2 : ‖NN k v0‖ ≤ M * ‖v0‖ := n2.trans (mul_le_mul_of_nonneg_right (by linarith) hv)
  have a3 : ‖FP k Y‖ ≤ M * ‖Y‖ := n3.trans (mul_le_mul_of_nonneg_right (by linarith) hY)
  have a4 : ‖FN k Y‖ ≤ M * ‖Y‖ := n4.trans (mul_le_mul_of_nonneg_right (by linarith) hY)
  have s1 := t1.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
  have s2 := t2.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
  have s3 := t3.trans (mul_le_mul_of_nonneg_left a3 (by positivity))
  have s4 := t4.trans (mul_le_mul_of_nonneg_left a4 (by positivity))
  have hEY : 0 ≤ Real.exp (-(δ n * R / 2)) * ‖Y‖ := by positivity
  have hEv : 0 ≤ Real.exp (-(δ (n + 1) * (R / 2 - 4))) * ‖v0‖ := by positivity
  nlinarith [mul_nonneg hM0 hEY, mul_nonneg hM0 hEv, mul_nonneg hK1 (mul_nonneg hM0 hEY),
    mul_nonneg hK2 (mul_nonneg hM0 hEY), mul_nonneg hK3 (mul_nonneg hM0 hEv),
    mul_nonneg hK4 (mul_nonneg hM0 hEv)]

/-- **`[v]_0 = c'`** (`R ≥ 8`). -/
theorem ntSmGlKG_trT {R : ℝ} (hR : 8 ≤ R) (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) :
    trT (2 + n) (ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0) =
      fun k => ntWC δ h0 hmono R ϑ jx jy n k v0 := by
  funext k
  rw [trT_apply, glKG_trH_v δ h0 hmono hβ R n _ hR]
  exact (glKG_trH_glue δ h0 hmono hβ R n _ _).trans (by
    simp only [ntWC, smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]; rfl)

/-- **A neck block of `K_a` centred at `R/2`** (`R ≥ 12`): for
`X = A(β_a) β_a' r⁺ + B(β_a) β_a' τr⁻ + c' C(β_a) β_a'` with `A + B + C = 0`,
`‖X(· + R/2)‖ ≤ C (‖v - ψ_d [v]_0‖ + ‖(c', ⊖_a(v₀)(· + R/2) - (1 - 2β)c')‖)`. -/
theorem ntSmGlKG_blk {FA FB FC : ℝ → ℝ} (hFA : ContDiff ℝ ∞ FA) (hFB : ContDiff ℝ ∞ FB)
    (hFC : ContDiff ℝ ∞ FC) (hABC : ∀ b, FA b + FB b + FC b = 0) :
    ∃ C, 0 ≤ C ∧ ∀ R, 12 ≤ R → ∀ (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) k,
      ‖shH (-(R / 2)) 0 (glKG_iota δ h0 hmono n
          (ntMulW δ h0 hmono hβ R n FA hFA (ntWP δ h0 hmono jx n k v0) +
            ntMulW δ h0 hmono hβ R n FB hFB (ntWN δ h0 hmono R ϑ jy n k v0) +
            ntWC δ h0 hmono R ϑ jx jy n k v0 • ntTestW δ h0 hmono hβ R n FC hFC))‖ ≤
        C * (‖ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0 - psiL (2 + n) hβ (glKG_hd δ h0 hmono n)
            (trT (2 + n) (ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0))‖ +
          ‖ntSmGlKEAntiX δ h0 hmono hβ R ϑ jx jy n v0‖) := by
  have hn : 0 ≤ δ n := Neck.δ_nonneg δ h0 hmono n
  have hd := glKG_hd δ h0 hmono n
  set Mμ : H (2 + n) zle →L[ℝ] H (2 + n) hn := mulHW (hδ := zle) (hδ' := hn)
    (glKG_mu β (δ (n + 1)) FA FB) (mult_glKG_mu hβ hFA hFB (δ (n + 1)) (2 + n))
    (hasCompactSupport_glKG_mu hβ hFA hFB (δ (n + 1)))
  set L0 : H (2 + n + 1) zle →L[ℝ] H (2 + n) zle := lowH (2 + n) zle
  set M2 : H (2 + n) hn →L[ℝ] H (2 + n) hn :=
    mulHL (glKG_c2 β FA FB) (mult_glKG_c2 hβ hFA hFB (2 + n))
  set L1 : H (2 + n + 1) hn →L[ℝ] H (2 + n) hn := lowH (2 + n) hn
  set t3 : H (2 + n) hn := toH (2 + n) hn (isTest_glKG_c3 hβ hFA hFB)
  refine ⟨‖Mμ‖ * ‖L0‖ + ‖M2‖ * ‖L1‖ + ‖t3‖, by positivity, fun R hR ϑ v0 k => ?_⟩
  rw [glKG_decomp δ h0 hmono hβ R n hd hFA hFB hFC hABC hR]
  set V := ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0
  set W := V - psiL (2 + n) hβ hd (trT (2 + n) V)
  set X := ntSmGlKEAntiX δ h0 hmono hβ R ϑ jx jy n v0
  have hZ : glKG_v δ h0 hmono hβ R n hd
        (mulHL _ (Neck.m1 hβ R (3 + n)) (ntWP δ h0 hmono jx n k v0) +
          mulHL _ (Neck.m2 hβ R (3 + n)) (ntWN δ h0 hmono R ϑ jy n k v0)) -
      ntWC δ h0 hmono R ϑ jx jy n k v0 • negPsiH (2 + n + 1) hβ hd = W k := by
    simp only [W, Pi.sub_apply, psiL_apply]
    rw [ntSmGlKG_trT δ h0 hmono hβ jx jy n (by linarith) ϑ v0]
    rfl
  have hW : ntSmGlKECast δ h0 hmono n (shH (-(R / 2)) 0
      (mulHL _ (Neck.m5 hβ R (3 + n)) (ntWP δ h0 hmono jx n k v0) +
        mulHL _ (Neck.m1 hβ R (3 + n)) (ntWN δ h0 hmono R ϑ jy n k v0))) = X.2 k := rfl
  have hc : ntWC δ h0 hmono R ϑ jx jy n k v0 = X.1 k := rfl
  rw [hZ, hW, hc]
  have w1 : ‖W k‖ ≤ ‖W‖ := norm_le_pi_norm W k
  have w2 : ‖X.2 k‖ ≤ ‖X‖ := (norm_le_pi_norm X.2 k).trans (norm_snd_le X)
  have w3 : ‖X.1 k‖ ≤ ‖X‖ := (norm_le_pi_norm X.1 k).trans (norm_fst_le X)
  have o1 : ‖Mμ (L0 (W k))‖ ≤ ‖Mμ‖ * ‖L0‖ * ‖W‖ :=
    (Mμ.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((L0.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left w1 (norm_nonneg _))) (norm_nonneg _))
  have o2 : ‖M2 (L1 (X.2 k))‖ ≤ ‖M2‖ * ‖L1‖ * ‖X‖ :=
    (M2.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((L1.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left w2 (norm_nonneg _))) (norm_nonneg _))
  have o3 : ‖X.1 k • t3‖ ≤ ‖t3‖ * ‖X‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left w3 (norm_nonneg _)
  have h1 : ‖Mμ (L0 (W k)) + (M2 (L1 (X.2 k)) + X.1 k • t3)‖ ≤
      ‖Mμ‖ * ‖L0‖ * ‖W‖ + (‖M2‖ * ‖L1‖ * ‖X‖ + ‖t3‖ * ‖X‖) :=
    (norm_add_le _ _).trans (add_le_add o1 ((norm_add_le _ _).trans (add_le_add o2 o3)))
  refine h1.trans ?_
  have := norm_nonneg W
  have := norm_nonneg X
  have : 0 ≤ ‖Mμ‖ * ‖L0‖ := by positivity
  have : 0 ≤ ‖M2‖ * ‖L1‖ := by positivity
  nlinarith [norm_nonneg t3]

/-- **The `+` block `½ ξ⁺` of `K_a`, centred at `R/2`.** -/
theorem ntSmGlKG_blkP : ∃ C, 0 ≤ C ∧ ∀ R, 12 ≤ R → ∀ (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) k,
      ‖shH (-(R / 2)) 0 (glKG_iota δ h0 hmono n (ntKP δ h0 hmono hβ R ϑ jx jy n k v0))‖ ≤
        C * (‖ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0 - psiL (2 + n) hβ (glKG_hd δ h0 hmono n)
            (trT (2 + n) (ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0))‖ +
          ‖ntSmGlKEAntiX δ h0 hmono hβ R ϑ jx jy n v0‖) := by
  obtain ⟨C, hC, hb⟩ := ntSmGlKG_blk δ h0 hmono hβ jx jy n Neck.contDiff_kG1 Neck.contDiff_kG2
    Neck.contDiff_F4 (fun b => by simp only [Neck.kG1, Neck.kG2]; ring)
  exact ⟨C, hC, fun R hR ϑ v0 k => hb R hR ϑ v0 k⟩

/-- **The `τ(·)⁻` block `½ τξ⁻` of `K_a`, centred at `R/2`.** -/
theorem ntSmGlKG_blkN : ∃ C, 0 ≤ C ∧ ∀ R, 12 ≤ R → ∀ (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) k,
      ‖shH (-(R / 2)) 0 (glKG_iota δ h0 hmono n (ntKN δ h0 hmono hβ R ϑ jx jy n k v0))‖ ≤
        C * (‖ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0 - psiL (2 + n) hβ (glKG_hd δ h0 hmono n)
            (trT (2 + n) (ntSmGlKG_V δ h0 hmono hβ jx jy n R ϑ v0))‖ +
          ‖ntSmGlKEAntiX δ h0 hmono hβ R ϑ jx jy n v0‖) := by
  obtain ⟨C, hC, hb⟩ := ntSmGlKG_blk δ h0 hmono hβ jx jy n Neck.contDiff_kG4 Neck.contDiff_kG1
    Neck.contDiff_kG6 (fun b => by simp only [Neck.kG4, Neck.kG1, Neck.kG6]; ring)
  exact ⟨C, hC, fun R hR ϑ v0 k => hb R hR ϑ v0 k⟩

end Blk

section Transfer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {R ϑ : ℝ} {jx jy : Fin A.nn} {n : ℕ} {J₀ : E →L[ℝ] E}

lemma ntSmGlKG_valEqF_glHat (k : Fin (Module.finrank ℝ E)) :
    ValEqF n (ntHat δ h0 hmono hβ R ϑ jx jy n k) (ntHat δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compF ((valEq_shH _ _).compF (ntSmValEqF_glFibNeck _))).add
    ((valEq_mulHL _ _).compF (ntSmValEqF_neg ((valEq_reflH _ _).compF (ntSmValEqF_glFibNeck _))))

lemma ntSmGlKG_valEqB_glGlueW (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n k) (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compB (ntSmValEqB_glWP k)).add ((valEq_mulHL _ _).compB (ntSmValEqB_glWN k))

lemma ntSmGlKG_valEqB_glDbar (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntSmGlDbar δ h0 hmono n J₀ (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n) k)
      (ntSmGlDbar δ h0 hmono 0 J₀ (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy 0) k) :=
  ((ntSmValEq_dHL0 0).compB (ntSmGlKG_valEqB_glGlueW k)).add
    (ValEqB.sum _ fun l => ((ntSmValEq_dHL0 1).compB (ntSmGlKG_valEqB_glGlueW l)).smul _)

end Transfer

section Level

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "DD" => ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF

/-- **Memoir (4.18), first equation, on every level, cut off** (p. 116): for `x` on level `m`,
`χ ∂̄₀ ⊕_a(x) = 2 χ ⊕̂_a((D + K_a) x)` with `χ = glCutZ R`, `R = φ(|a|)`. -/
theorem ntSmGlKG_glue_eq {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P) (m : ℕ) (x : SE m)
    (k : Fin (Module.finrank ℝ E)) :
    mulHL (glCutZ (glLength a)) (mult_glCutZ (glLength a) (2 + m))
        (ntSmGlDbar δ h0 hmono m (J.J q) (ntSmGlGlueW δ h0 hmono isCutoff_stdCutoff (glLength a)
          (glTwist a) (P.jx) (P.jy) m) k x.1) =
      (2 : ℝ) • mulHL (glCutZ (glLength a)) (mult_glCutZ (glLength a) (2 + m))
        (ntHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) m k
          ((DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x).1) := by
  set Pq := DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator
  set x0 := (SE).toBase m x
  set R := glLength a
  have hx0 : x0.1 = (blocks A δ h0 hmono).toBase m x.1 :=
    ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_sectionSpace A δ h0 hmono) _ _
  have hP0 : (fibreBlocks A δ h0 hmono).toBase m (Pq m x).1 = (Pq 0 x0).1 := by
    rw [← ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_fibreSpace J A δ h0 hmono) m (Pq m x)]
    exact congrArg Subtype.val (ScOperator.toBase_comm Pq m x)
  have hF : (ntSmFilledOp J δ h0 hmono P ha ha0 0 x0).1 =
      (Pq 0 x0).1 + (1 : ℝ) • ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (P.jx) (P.jy) 0 (Pq 0 x0).1 := ntSmFilledOp_val J δ h0 hmono P ha ha0 x0
  have hV := ntSmMemoir_equation_4_18_glue J δ h0 hmono P ha ha0 x0 k
  rw [hF, one_smul, ntSmGlHat_add_theta (P.hxy)] at hV
  -- the level-`0` identity, cut off
  have h00 : mulHL (glCutZ R) (mult_glCutZ R (2 + 0))
        (ntSmGlDbar δ h0 hmono 0 (J.J q) (ntSmGlGlueW δ h0 hmono isCutoff_stdCutoff R
          (glTwist a) (P.jx) (P.jy) 0) k x0.1) =
      (2 : ℝ) • mulHL (glCutZ R) (mult_glCutZ R (2 + 0))
        (ntHat δ h0 hmono isCutoff_stdCutoff R (glTwist a) (P.jx) (P.jy) 0 k
          (Pq 0 x0).1) := by
    have hZ := Neck.eq_zero_of_van_univ (Neck.van_mulHL hV (mult_glCutZ R (2 + 0))
      (J := univ) fun s _ hs => by
        simp only [mem_Ioo, not_and_or, not_lt] at hs
        rcases hs with hs | hs
        · exact Neck.glCutZ_lo (by linarith)
        · exact Neck.glCutZ_hi (by linarith))
    rw [map_sub, map_smul, sub_eq_zero] at hZ
    rw [hZ, smul_smul]
    norm_num
    rfl
  apply valCLM_injective
  have e1 := (valEq_mulHL (hd := Neck.δ_nonneg δ h0 hmono m) (he := Neck.δ_nonneg δ h0 hmono 0)
    (mult_glCutZ R (2 + m)) (mult_glCutZ R (2 + 0))) _ _
    (ntSmGlKG_valEqB_glDbar (n := m) (J₀ := J.J q) (hβ := isCutoff_stdCutoff) (R := R)
      (ϑ := glTwist a) (jx := P.jx) (jy := P.jy) k x.1)
  have e2 := (valEq_mulHL (hd := Neck.δ_nonneg δ h0 hmono m) (he := Neck.δ_nonneg δ h0 hmono 0)
    (mult_glCutZ R (2 + m)) (mult_glCutZ R (2 + 0))) _ _
    (ntSmGlKG_valEqF_glHat (n := m) (hβ := isCutoff_stdCutoff) (R := R)
      (ϑ := glTwist a) (jx := P.jx) (jy := P.jy) k (Pq m x).1)
  rw [map_smul, e1, e2, hP0, ← hx0, h00, map_smul]

end Level

section Incl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A level-`(n+1)` fibre element without disc part, with all neck blocks bounded on level
`n`, is bounded on level `n`. -/
lemma ntSmGlKG_norm_incl_le {n : ℕ} (y : (fibreBlocks A δ h0 hmono) (n + 1)) (hy : y.1 = 0) {T : ℝ}
    (hT : 0 ≤ T)
    (h : ∀ jk, ‖inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono (n + 1))
      (by omega : 2 + n ≤ 2 + (n + 1)) (hmono (Nat.lt_succ_self n)).le (y.2 jk)‖ ≤ T) :
    ‖(fibreBlocks A δ h0 hmono).incl n y‖ ≤ T := by
  obtain ⟨y1, y2⟩ := y
  simp only at hy
  subst hy
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg hT).2 fun jk => h jk⟩
  have : ((fibreBlocks A δ h0 hmono).incl n (0, y2)).1 = 0 :=
    map_zero ((finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono).incl n)
  rw [this, norm_zero]
  exact hT

end Incl

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "DD" => ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF

/-- **The glued part of the centre bound** (proof of Memoir Proposition 5.5, pp. 152–160):
`NTSmGlueKGlued` holds, with `κ = (δ_{m+1} - δ_m)/2` and `ρ = 12`. -/
theorem ntSmGlueKGlued : NTSmGlueKGlued J δ h0 hmono P := by
  intro m
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  have hm : 0 ≤ δ m := Neck.δ_nonneg δ h0 hmono m
  have hd := glKG_hd δ h0 hmono m
  have hmd : δ m < δ (m + 1) := hmono (Nat.lt_succ_self m)
  obtain ⟨-, -, C16, hC16, h16⟩ := memoir_proposition_4_16_full (n := Module.finrank ℝ E) hJ
    isCutoff_stdCutoff hd (P.hδ (m + 1)) (2 + m)
  obtain ⟨K, hK, hL⟩ := ntSmGlKG_Lop_bound δ h0 hmono isCutoff_stdCutoff (P.jx) (P.jy) m
    (J.J q)
  obtain ⟨CP, hCP, hP⟩ := ntSmGlKG_blkP δ h0 hmono isCutoff_stdCutoff (P.jx) (P.jy) m
  obtain ⟨CN, hCN, hN⟩ := ntSmGlKG_blkN δ h0 hmono isCutoff_stdCutoff (P.jx) (P.jy) m
  set N0 : ℝ := ((Fintype.card (CylinderSobolev.idx (2 + m)) : ℕ) : ℝ)
  set ρ0 : ℝ := ‖(reflH 0 0 : H (2 + m) hm →L[ℝ] H (2 + m) hm)‖
  set cx := N0 * Real.exp (δ m * |A.s0 (P.jx)|)
  set cy := N0 * Real.exp (δ m * |A.s0 (P.jy)|)
  set Cb := cx * CP + cy * ρ0 * CN
  set κ := (δ (m + 1) - δ m) / 2
  have hcx : 0 ≤ cx := by positivity
  have hcy : 0 ≤ cy := by positivity
  have hρ0 : 0 ≤ ρ0 := norm_nonneg _
  refine ⟨Cb * (C16 * K + 1), Cb * C16 * K * Real.exp (4 * δ (m + 1)), κ, 12, by positivity,
    by positivity, by simp only [κ]; linarith, fun a ha ha0 hR x => ?_⟩
  set R := glLength a
  set ϑ := glTwist a
  set Pq := DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator
  set X := ntSmGlKEAntiX δ h0 hmono isCutoff_stdCutoff R ϑ (P.jx) (P.jy) m x.1
  set V := ntSmGlKG_V δ h0 hmono isCutoff_stdCutoff (P.jx) (P.jy) m R ϑ x.1
  set W := V - psiL (2 + m) isCutoff_stdCutoff hd (trT (2 + m) V)
  set eh := Real.exp (δ m * R / 2)
  set e1 := Real.exp (-(δ m * R / 2))
  set e2 := Real.exp (-(δ (m + 1) * (R / 2 - 4)))
  have hR0 : 0 ≤ R := by linarith
  have h1 : eh * e1 = 1 := by rw [← Real.exp_add]; simp
  have h2 : eh * e2 = Real.exp (4 * δ (m + 1)) * Real.exp (-(κ * R)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [κ]; ring
  -- step 1–3: the bound on `v - ψ_d [v]_0`
  have heq := fun k => ntSmGlKG_glue_eq J δ h0 hmono P ha ha0 m x k
  have hLv := hL R (by linarith) ϑ x.1 (Pq m x).1 heq
  have hW : ‖W‖ ≤ C16 * (K * (e1 * ‖(Pq m x).1‖ + e2 * ‖x.1‖)) := by
    obtain ⟨-, hlow, -⟩ := h16 V
    have hLW : Lop (2 + m) (Jm (J.J q)) isCutoff_stdCutoff hd.le W =
        Lop (2 + m) (Jm (J.J q)) isCutoff_stdCutoff hd.le V := by
      simp only [W, map_sub, Lop_psiL, sub_zero]
    rw [hLW] at hlow
    have h3 := hlow.trans hLv
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC16] at h3
    linarith
  -- step 4: the blocks
  have hX := norm_nonneg X
  have hY := norm_nonneg (Pq m x).1
  have hv := norm_nonneg x.1
  have hE4 := (Real.exp_pos (4 * δ (m + 1))).le
  have heκ := (Real.exp_pos (-(κ * R))).le
  have heh := (Real.exp_pos (δ m * R / 2)).le
  have hC16' := hC16.le
  have hCb : 0 ≤ Cb := by positivity
  have hCK : 0 ≤ C16 * K + 1 := by positivity
  have hT : 0 ≤ Cb * (C16 * K + 1) * (‖(Pq m x).1‖ + eh * ‖X‖) +
      Cb * C16 * K * Real.exp (4 * δ (m + 1)) * Real.exp (-(κ * R)) * ‖x.1‖ :=
    add_nonneg (mul_nonneg (mul_nonneg hCb hCK) (add_nonneg hY (mul_nonneg heh hX)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCb hC16') hK) hE4) heκ) hv)
  have hbound : ∀ jk, ‖inclH (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (by omega : 2 + m ≤ 2 + (m + 1)) (hmono (Nat.lt_succ_self m)).le
      ((ntKL δ h0 hmono isCutoff_stdCutoff R ϑ (P.jx) (P.jy) m x.1).2 jk)‖ ≤
        Cb * (C16 * K + 1) * (‖(Pq m x).1‖ + eh * ‖X‖) +
          Cb * C16 * K * Real.exp (4 * δ (m + 1)) * Real.exp (-(κ * R)) * ‖x.1‖ := by
    rintro ⟨j, k⟩
    by_cases hx : j = P.jx
    · rw [hx, ntSmGlKL_x]
      set Zp := shH (-(R / 2)) 0 (glKG_iota δ h0 hmono m
        (ntKP δ h0 hmono isCutoff_stdCutoff R ϑ (P.jx) (P.jy) m k x.1))
      have e : inclH (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ h0 hmono (m + 1))
          (by omega : 2 + m ≤ 2 + (m + 1)) (hmono (Nat.lt_succ_self m)).le
          (shH (A.s0 (P.jx)) 0 (ntCast δ h0 hmono m
            (ntKP δ h0 hmono isCutoff_stdCutoff R ϑ (P.jx) (P.jy) m k x.1))) =
          shH (A.s0 (P.jx) + R / 2) 0 Zp := by
        rw [Neck.shH_comp_shH, show A.s0 (P.jx) + R / 2 + -(R / 2) = A.s0 (P.jx) by ring,
          add_zero]
        exact valCLM_injective rfl
      rw [e]
      have b0 := Neck.norm_shH_le (A.s0 (P.jx) + R / 2) 0 Zp
      have bx := glKG_exp_shift hm hR0 (A.s0 (P.jx))
      have bZ := hP R hR ϑ x.1 k
      refine glKG_arith (c := cx) (CB := CP) (b := ‖shH (A.s0 (P.jx) + R / 2) 0 Zp‖)
        ?_ hW h1 h2 (le_add_of_nonneg_right (by positivity)) hcx heh hCP hC16' hK hX hY hv
        hE4 heκ
      calc _ ≤ N0 * Real.exp (δ m * |A.s0 (P.jx) + R / 2|) * ‖Zp‖ := b0
        _ ≤ N0 * (Real.exp (δ m * |A.s0 (P.jx)|) * eh) * ‖Zp‖ := by gcongr
        _ = cx * eh * ‖Zp‖ := by simp only [cx]; ring
        _ ≤ cx * eh * (CP * (‖W‖ + ‖X‖)) := by gcongr
    by_cases hy : j = P.jy
    · rw [hy, ntSmGlKL_y (P.hxy), map_neg, norm_neg]
      set Zn := shH (-(R / 2)) 0 (glKG_iota δ h0 hmono m
        (ntKN δ h0 hmono isCutoff_stdCutoff R ϑ (P.jx) (P.jy) m k x.1))
      have e : inclH (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ h0 hmono (m + 1))
          (by omega : 2 + m ≤ 2 + (m + 1)) (hmono (Nat.lt_succ_self m)).le
          (reflH (R + A.s0 (P.jy)) ϑ (ntCast δ h0 hmono m
            (ntKN δ h0 hmono isCutoff_stdCutoff R ϑ (P.jx) (P.jy) m k x.1))) =
          shH (A.s0 (P.jy) + R / 2) ϑ (reflH 0 0 Zn) := by
        rw [Neck.shH_comp_reflH, Neck.reflH_comp_shH,
          show 0 + (A.s0 (P.jy) + R / 2) - -(R / 2) = R + A.s0 (P.jy) by ring,
          show (0 : ℝ) + ϑ - 0 = ϑ by ring]
        exact valCLM_injective rfl
      rw [e]
      have b0 := Neck.norm_shH_le (A.s0 (P.jy) + R / 2) ϑ (reflH 0 0 Zn)
      have bx := glKG_exp_shift hm hR0 (A.s0 (P.jy))
      have bZ := hN R hR ϑ x.1 k
      have br : ‖reflH 0 0 Zn‖ ≤ ρ0 * ‖Zn‖ :=
        (reflH 0 0 : H (2 + m) hm →L[ℝ] H (2 + m) hm).le_opNorm Zn
      refine glKG_arith (c := cy * ρ0) (CB := CN)
        (b := ‖shH (A.s0 (P.jy) + R / 2) ϑ (reflH 0 0 Zn)‖)
        ?_ hW h1 h2 (le_add_of_nonneg_left (by positivity)) (by positivity) heh hCN hC16' hK
        hX hY hv hE4 heκ
      calc _ ≤ N0 * Real.exp (δ m * |A.s0 (P.jy) + R / 2|) * ‖reflH 0 0 Zn‖ := b0
        _ ≤ N0 * (Real.exp (δ m * |A.s0 (P.jy)|) * eh) * (ρ0 * ‖Zn‖) := by gcongr
        _ = cy * ρ0 * eh * ‖Zn‖ := by simp only [cy]; ring
        _ ≤ cy * ρ0 * eh * (CN * (‖W‖ + ‖X‖)) := by gcongr
    · rw [ntSmGlKL_other hx hy]
      refine (norm_le_zero_iff.2 (map_zero (inclH (Neck.δ_nonneg δ h0 hmono m)
        (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega : 2 + m ≤ 2 + (m + 1))
        (hmono (Nat.lt_succ_self m)).le))).trans hT
  have hK1 : ‖(ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x‖ =
      ‖(fibreBlocks A δ h0 hmono).incl m
        (ntKL δ h0 hmono isCutoff_stdCutoff R ϑ (P.jx) (P.jy) m x.1)‖ := rfl
  rw [hK1]
  exact ntSmGlKG_norm_incl_le (ntKL δ h0 hmono isCutoff_stdCutoff R ϑ (P.jx) (P.jy) m x.1)
    (ntSmGlKL_fst x.1) hT hbound

end Glue

section Std

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

/-- **`NTSmGlueKEstimate` holds** (Memoir Proposition 5.5, pp. 152–160), given the inputs on `D`
of the whole surface. -/
theorem ntSmGlueKEstimate_std (hg : NTSmGlobal J δ h0 hmono P) :
    NTSmGlueKEstimate J δ h0 hmono P :=
  ntSmGlueKEstimate_of_glued J δ h0 hmono P hg (ntSmGlueKGlued J δ h0 hmono P)

/-- **Compactness at `a = 0`** (Memoir Proposition 4.23, bullet (3), and Proposition 5.5), given
the inputs on `D` of the whole surface. -/
theorem ntSmGlueCompactZero_std (hg : NTSmGlobal J δ h0 hmono P) :
    NTSmGlueCompactZero J δ h0 hmono P :=
  ntSmGlueCompactZero_of_kEstimate J δ h0 hmono P hg (ntSmGlueThetaScSmooth_std J δ h0 hmono P)
    (ntSmGlueKEstimate_std J δ h0 hmono P hg)

/-- **Compactness at every `|a₀| < a₀`**, given the inputs on `D` of the whole surface. -/
theorem ntSmGlueCompact_std (hg : NTSmGlobal J δ h0 hmono P) :
    LinFamCompact (ntSmGlueFam J δ h0 hmono P) (ntSmA0 P) :=
  ntSmGlueCompact_of_kEstimate J δ h0 hmono P hg (ntSmGlueKScSmooth_std J δ h0 hmono P)
    (ntSmGlueThetaScSmooth_std J δ h0 hmono P) (ntSmGlueKEstimate_std J δ h0 hmono P hg)

end Std

end GWMemoir
