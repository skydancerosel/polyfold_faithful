import GWMemoir.P1BunY1
import GWMemoir.P1BunW11

/-!
# The projection `ρ_a` of the corner charts on pointwise forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and §4.3 (the equations (4.17)–(4.18), pp. 83–84), for the tree charts on the chain
`A ∼ B ∼ C` of three spheres.

A form on the chain is read at each of its two nodes as a form on two spheres: `(F_A, F_B)` at the
node `A ∼ B` (`p1byPull 0`) and `(r^* F_B, F_C)` at the node `B ∼ C` (`p1byPull 1`), `r` the
half-turn exchanging `e₂` and `-e₂`; `p1byPush` is the extension by zero in the other direction.

* `p1by_theta_gen`: on any tree chart, the blocks `(1 - π̂_a) v` at the node `j` represent a form
  whose readings at the two necks of `j` are those of `(1 - π̂_a) ν` (`zyTheta`);
* **`p1by_theta_rep`**: on a corner chart, for `v` representing `ν` along the constant map, the
  blocks `(1 - π̂_a) v` at the node `j` represent `push_j ((1 - π̂_a) (pull_j ν))`;
* **`p1by_tauJ_rep`**: the summand of `τ_a` at the node `j` represents
  `χ₃ Γ push_j ((1 - π̂_a) (pull_j (χ₄ Γ⁻¹ F)))` when `w` represents `F`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff hatG1 hatG2 hatG3 hatG4 shH reflH mulHL shT rfT rot)

local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "st" => Real.smoothTransition
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The blocks of `(1 - π̂_a) ν` at a node of a tree -/

section Gen

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) {a : ℂ}

/-- **The blocks `(1 - π̂_a) v` at the node `j`** represent `θ` along the constant map when `v`
represents `ν`, the readings of `ν` at the two necks of `j` are those of `ν'` on two spheres, the
readings of `θ` there are those of `(1 - π̂_a) ν'`, and `θ` vanishes on the closed discs and has
representatives `0` at the other necks. -/
theorem p1by_theta_gen (j : Fin T.k) (ha : a ∈ t4kΛ) (h1 : ∀ o, C.A.s0 o = 1)
    (hR : 4 ≤ glLength a / 2) {ν θ : Form E2 T.X} {ν' : Form E2 twoSpheres}
    {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0} (hr : IsFormRep (A := C.A) ν v)
    (hνX : ∀ (k : NN) q, formNeckRep C.A (ntNodeX C.A j) k ν q = st (q.1 - 1) * zyR Sum.inl k ν' q)
    (hνY : ∀ (k : NN) q, formNeckRep C.A (ntNodeY C.A j) k ν q = st (q.1 - 1) * zyR Sum.inr k ν' q)
    (hθX : ∀ (k : NN) q, formNeckRep C.A (ntNodeX C.A j) k θ q =
      st (q.1 - 1) * zyR Sum.inl k (zyTheta a ν') q)
    (hθY : ∀ (k : NN) q, formNeckRep C.A (ntNodeY C.A j) k θ q =
      st (q.1 - 1) * zyR Sum.inr k (zyTheta a ν') q)
    (hd : ∀ i, ∀ p ∈ closedDisc, θ (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0)
    (ho : ∀ o, o ≠ ntNodeX C.A j → o ≠ ntNodeY C.A j → ∀ (k : NN) q,
      formNeckRep C.A o k θ q = 0) :
    IsFormRep (A := C.A) θ (ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 v) := by
  have hst : ∀ x : ℝ, 1 ≤ x → st x = 1 := fun x hx => Real.smoothTransition.one_of_one_le hx
  have hxy := ntNodeX_ne_ntNodeY C.A j
  set TH := ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (ntNodeX C.A j) (ntNodeY C.A j) 0
  refine ⟨fun i d k => ?_, fun o k => ?_⟩
  · filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)] with p hp
    rw [show fDiscBlock (TH v) i d k = 0 from rfl, hp]
    simp only [formDiscRep, Pi.zero_apply]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul]
    · have : formAt (fun _ => (pt 2 : S2)) (C.A.center i) θ
          (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0 := by
        unfold formAt; rw [hd i p (tsupport_discCut (subset_tsupport _ hc))]; simp
      rw [this]; simp
  set R := glLength a with hRdef
  set ϑ := glTwist a with hϑdef
  set jx := ntNodeX C.A j
  set jy := ntNodeY C.A j
  set fX : ℝ × ℝ → ℝ := fun p => st (p.1 - 1) * zyR Sum.inl k ν' p with hfX
  set fY : ℝ × ℝ → ℝ := fun p => st (p.1 - 1) * zyR Sum.inr k ν' p with hfY
  have hpX : ∀ s t (n : ℤ), fX (s, t + n) = fX (s, t) := fun s t n => by
    simp only [hfX]; rw [zyR_add_int]
  have hpY : ∀ s t (n : ℤ), fY (s, t + n) = fY (s, t) := fun s t n => by
    simp only [hfY]; rw [zyR_add_int]
  have hFx : (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (v.2 (jx, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fX := (hr.2 jx k).trans (EventuallyEq.of_eq (funext fun p => hνX k p))
  have hFy : (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (v.2 (jy, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fY := (hr.2 jy k).trans (EventuallyEq.of_eq (funext fun p => hνY k p))
  have hP : (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntGP C.δ C.h0 C.hmono jx 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => fX (y.1 + 1, y.2) := by
    have e := zy_val_shH hFx hpX (-C.A.s0 jx) 0
    refine e.trans (Eventually.of_forall fun y => ?_)
    simp only [h1, sub_neg_eq_add, sub_zero]
  have hN : (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntGN C.δ C.h0 C.hmono R ϑ jy 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => -fY (R + 1 - y.1, ϑ - y.2) := by
    have e := zy_val_neg (zy_val_reflH hFy hpY (R + C.A.s0 jy) ϑ)
    refine e.trans (Eventually.of_forall fun y => ?_)
    simp only [h1]
  by_cases hox : o = jx
  · -- the first neck
    subst hox
    have hTP : (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (ntTP C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) : ℝ × ℝ → ℝ)
          =ᵐ[cyl] fun y => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
            hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2) := by
      filter_upwards [Neck.val_mulHL_add (multβ isCutoff_stdCutoff R Neck.contDiff_hatG1 (2 + 0))
        (multβ isCutoff_stdCutoff R Neck.contDiff_hatG2 (2 + 0)) (ntGP C.δ C.h0 C.hmono jx 0 k v)
        (ntGN C.δ C.h0 C.hmono R ϑ jy 0 k v), hP, hN] with y e1 e2 e3
      exact e1.trans (by rw [e2, e3])
    have hper : ∀ s t (n : ℤ), (fun y : ℝ × ℝ => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t + n) =
        (fun y : ℝ × ℝ => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t) := fun s t n => by
      have e : ϑ - (t + n) = (ϑ - t) + ((-n : ℤ) : ℝ) := by push_cast; ring
      simp only [e, hpX, hpY]
    have hX := zy_val_shH hTP hper 1 0
    have hb : (TH v).2 (jx, k) = shH (C.A.s0 jx) 0
        (ntTP C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) := by
      change ntThBlk C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 (jx, k) v = _
      rw [ntThBlk, if_pos rfl]; rfl
    change (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) ((TH v).2 (jx, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [hb, h1]
    filter_upwards [hX] with p hp
    rw [hθX, hp]
    obtain ⟨s, t⟩ := p
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by ring⟩
    simp only [hfX, hfY, zyR, add_sub_cancel_right, sub_zero]
    rw [zyTheta_read_inl ha, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e1 : R + 1 - u - 1 = R - u := by ring
    rw [e1]
    by_cases hh : hatG2 (βa stdCutoff R u) = 0
    · rw [hh]; ring
    · obtain ⟨hb0, hb1⟩ := zy_hatG2_ne hh
      obtain ⟨hl, hu⟩ := zy_βa_mid hb0 hb1
      rw [hst u (by linarith), hst (R - u) (by linarith)]
      ring
  by_cases hoy : o = jy
  · -- the second neck
    subst hoy
    have hTN : (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (ntTN C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) : ℝ × ℝ → ℝ)
          =ᵐ[cyl] fun y => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
            hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2) := by
      filter_upwards [Neck.val_mulHL_add (multβ isCutoff_stdCutoff R Neck.contDiff_hatG3 (2 + 0))
        (multβ isCutoff_stdCutoff R Neck.contDiff_hatG4 (2 + 0)) (ntGP C.δ C.h0 C.hmono jx 0 k v)
        (ntGN C.δ C.h0 C.hmono R ϑ jy 0 k v), hP, hN] with y e1 e2 e3
      exact e1.trans (by rw [e2, e3])
    have hper : ∀ s t (n : ℤ), (fun y : ℝ × ℝ => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t + n) =
        (fun y : ℝ × ℝ => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t) := fun s t n => by
      have e : ϑ - (t + n) = (ϑ - t) + ((-n : ℤ) : ℝ) := by push_cast; ring
      simp only [e, hpX, hpY]
    have hY := zy_val_neg (zy_val_reflH hTN hper (R + 1) ϑ)
    have hb : (TH v).2 (jy, k) = -reflH (R + C.A.s0 jy) ϑ
        (ntTN C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) := by
      change ntThBlk C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 (jy, k) v = _
      rw [ntThBlk, if_neg (Ne.symm hxy), if_pos rfl]; rfl
    change (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) ((TH v).2 (jy, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [hb, h1]
    filter_upwards [hY] with p hp
    rw [hθY, hp]
    obtain ⟨s, t⟩ := p
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by ring⟩
    simp only [hfX, hfY, zyR, add_sub_cancel_right]
    rw [zyTheta_read_inr ha, map_add, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hRdef, ← hϑdef]
    have e1 : R + 1 - (u + 1) = R - u := by ring
    have e2 : R + 1 - (R - u) = u + 1 := by ring
    have e3 : ϑ - (ϑ - t) = t := by ring
    have e4 : R - u + 1 = R + 1 - u := by ring
    rw [e1, e2, e3, e4, add_sub_cancel_right]
    by_cases hh : hatG3 (βa stdCutoff R (R - u)) = 0
    · rw [hh]; ring
    · obtain ⟨hb0, hb1⟩ := zy_hatG3_ne hh
      obtain ⟨hl, hu⟩ := zy_βa_mid hb0 hb1
      rw [hst u (by linarith), hst (R - u) (by linarith)]
      ring
  · -- the other necks
    have hb : (TH v).2 (o, k) = 0 := by
      change ntThBlk C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 (o, k) v = _
      rw [ntThBlk, if_neg hox, if_neg hoy]; rfl
    change (valCLM 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) ((TH v).2 (o, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [hb]
    filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)] with p hp
    exact hp.trans (ho o hox hoy k p).symm

end Gen

/-! ## 2. The readings of the forms of the chain at its nodes -/

section Edge

/-- `r^* ξ` for a form on `S²`, `r` the half-turn with `r(e₂) = -e₂`. -/
abbrev p1byRot (ξ : Form E2 sphere3) : Form E2 sphere3 := zwPull gwIso_R ξ

lemma p1byRot_apply (ξ : Form E2 sphere3) (z : S2) :
    p1byRot ξ z = (ξ (gwIso_R z)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z) := rfl

/-- `dr ∘ dr = 1`. -/
lemma p1by_dR_dR (z : S2) (v : E2) : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIso_R z)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z v) = v := by
  have hd : ∀ y : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y := fun y =>
    gwIso_R.contMDiff.mdifferentiableAt (by simp)
  have h := mfderiv_comp z (hd (gwIso_R z)) (hd z)
  have e : (gwIso_R : S2 → S2) ∘ gwIso_R = id := funext gwIso_R_R
  rw [e, mfderiv_id] at h
  exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h).symm

/-- `r^* r^* = 1`. -/
lemma p1byRot_rot (ξ : Form E2 sphere3) : p1byRot (p1byRot ξ) = ξ := by
  refine funext fun z : S2 => ContinuousLinearMap.ext fun v => ?_
  change ξ (gwIso_R (gwIso_R z)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIso_R z)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z v)) = _
  rw [p1by_dR_dR, gwIso_R_R]

/-- A form on the chain from its three components. -/
def p1byMk (α β γ : Form E2 sphere3) : Form E2 chain3.X := fun y =>
  match (y : S2 ⊕ (S2 ⊕ S2)) with
  | Sum.inl z => α z
  | Sum.inr (Sum.inl z) => β z
  | Sum.inr (Sum.inr z) => γ z

/-- The component `v` of a form on the chain. -/
def p1byCmp (v : Fin (chain3.k + 1)) (F : Form E2 chain3.X) : Form E2 sphere3 := fun z =>
  F (NTSph.comp chain3.k v z)

lemma p1by_ext {F G : Form E2 chain3.X} (h : ∀ v, p1byCmp v F = p1byCmp v G) : F = G := by
  funext y
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  exact congrFun (h v) z

lemma p1by_ext3 {F G : Form E2 chain3.X} (h0 : p1byCmp 0 F = p1byCmp 0 G)
    (h1 : p1byCmp 1 F = p1byCmp 1 G) (h2 : p1byCmp 2 F = p1byCmp 2 G) : F = G :=
  p1by_ext fun v => by rcases p1bw9_fin3 v with rfl | rfl | rfl <;> assumption

@[simp] lemma p1byMk_0 (α β γ : Form E2 sphere3) : p1byCmp 0 (p1byMk α β γ) = α := rfl
@[simp] lemma p1byMk_1 (α β γ : Form E2 sphere3) : p1byCmp 1 (p1byMk α β γ) = β := rfl
@[simp] lemma p1byMk_2 (α β γ : Form E2 sphere3) : p1byCmp 2 (p1byMk α β γ) = γ := rfl

/-- A form on two spheres from its two components. -/
def p1byTwo (α β : Form E2 sphere3) : Form E2 twoSpheres := fun x => match x with
  | Sum.inl z => α z
  | Sum.inr z => β z

/-- **The reading of a form on the chain at the node `A ∼ B`**: `(F_A, F_B)`. -/
def p1byPull0 (F : Form E2 chain3.X) : Form E2 twoSpheres := p1byTwo (p1byCmp 0 F) (p1byCmp 1 F)

/-- **The reading of a form on the chain at the node `B ∼ C`**: `(r^* F_B, F_C)`. -/
def p1byPull1 (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1byTwo (p1byRot (p1byCmp 1 F)) (p1byCmp 2 F)

/-- The components of a form on two spheres. -/
abbrev p1byL (ν : Form E2 twoSpheres) : Form E2 sphere3 := fun z => ν (Sum.inl z)

abbrev p1byR (ν : Form E2 twoSpheres) : Form E2 sphere3 := fun z => ν (Sum.inr z)

/-- The form on the chain with reading `ν` at the node `A ∼ B`, zero on `C`. -/
def p1byPush0 (ν : Form E2 twoSpheres) : Form E2 chain3.X := p1byMk (p1byL ν) (p1byR ν) 0

/-- The form on the chain with reading `ν` at the node `B ∼ C`, zero on `A`. -/
def p1byPush1 (ν : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk 0 (p1byRot (p1byL ν)) (p1byR ν)

variable (C : NTChart chain3 ntCentre3)

lemma p1by_mdiff_comp (v : Fin (chain3.k + 1)) (z : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph.comp chain3.k v) z := by
  have h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : NTSph chain3.k → NTSph chain3.k)
      (NTSph.comp chain3.k v z) := mdifferentiableAt_id
  exact (NTSph.contMDiff_comp chain3.k v).mdifferentiableAt (by simp)

/-- `∂_s` of the polar coordinates `comp v ∘ g ∘ σ` for a diffeomorphism `g` of `S²`. -/
lemma p1by_dpolar {P : ℝ × ℝ → chain3.X.S} (v : Fin (chain3.k + 1)) {g : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    (hP : ∀ q, P q = NTSph.comp chain3.k v (g (zyPS q))) (q : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) P q (1, 0) : E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (zyPS q) (zyDS q) := by
  have e : P = NTSph.comp chain3.k v ∘ (g ∘ zyPS) := funext hP
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (zyPS q) := hg.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp q (p1by_mdiff_comp v (g (zyPS q))) (hd.comp q (zy_mdiff_PS q))
  have h2 := mfderiv_comp q hd (zy_mdiff_PS q)
  have h1' : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) P q (1, 0) : E2) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph.comp chain3.k v) (g (zyPS q)) : E2 →L[ℝ] E2)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (g ∘ zyPS) q : ℝ × ℝ →L[ℝ] E2) (1, 0)) := by
    rw [e]
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L (1, 0)) h1
  rw [h1', p1cls_mfderiv_comp]
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L (1, 0)) h2

lemma p1by_polarX1 (q : ℝ × ℝ) : chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrGG)) q =
    NTSph.comp chain3.k 1 (gwIso_R (zyPS q)) := by
  rw [p1ci_polarX1, p1cg_R_eq_flip]; rfl

/-- The form read in the polar coordinates at the four necks: `ξ(∂_s)`. -/
lemma p1by_readX0 (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    ξ (chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrMG)) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrMG))) q (1, 0)) =
      p1byPull0 ξ (Sum.inl (zyPS q)) (zyDS q) := by
  have h := p1by_dpolar 0 (g := id) contMDiff_id (p1ci_polarX0 (C := C)) q
  rw [mfderiv_id] at h
  rw [h, p1ci_polarX0]; rfl

lemma p1by_readY0 (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    ξ (chain3.X.polar (C.A.hol (ntNodeY C.A p1ccrMG)) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (chain3.X.polar (C.A.hol (ntNodeY C.A p1ccrMG))) q (1, 0)) =
      p1byPull0 ξ (Sum.inr (zyPS q)) (zyDS q) := by
  have h := p1by_dpolar 1 (g := id) contMDiff_id (p1ci_polarY0 (C := C)) q
  rw [mfderiv_id] at h
  rw [h, p1ci_polarY0]; rfl

lemma p1by_readX1 (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    ξ (chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrGG)) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrGG))) q (1, 0)) =
      p1byPull1 ξ (Sum.inl (zyPS q)) (zyDS q) := by
  have h := p1by_dpolar 1 (g := gwIso_R) gwIso_R.contMDiff (p1by_polarX1 C) q
  rw [h, p1by_polarX1]; rfl

lemma p1by_readY1 (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    ξ (chain3.X.polar (C.A.hol (ntNodeY C.A p1ccrGG)) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (chain3.X.polar (C.A.hol (ntNodeY C.A p1ccrGG))) q (1, 0)) =
      p1byPull1 ξ (Sum.inr (zyPS q)) (zyDS q) := by
  have h := p1by_dpolar 2 (g := id) contMDiff_id (p1ci_polarY1 (C := C)) q
  rw [mfderiv_id] at h
  rw [h, p1ci_polarY1]; rfl

/-- The representatives along the constant map at a neck. -/
lemma p1by_neckRep_const (o : Fin C.A.nn) (k : NN) (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    formNeckRep C.A o k ξ q = st (q.1 - C.A.s0 o) * crd k (ξ (chain3.X.polar (C.A.hol o) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (chain3.X.polar (C.A.hol o)) q (1, 0))) :=
  congrArg (fun r => st (q.1 - C.A.s0 o) * crd k r)
    (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _))

/-! ## 3. `(1 - π̂_a)` at the two nodes of the chain -/

variable {a : ℂ}

/-- `‖χ z‖ ≥ e^{-πR}` from `‖φ z‖ > 2 e^{-πR}`. -/
lemma p1by_far_chi {z : S2} (h : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp z‖) :
    z = -pt 2 ∨ z ≠ -pt 2 ∧ Real.exp (-Real.pi * glLength a) ≤ ‖nodeU_chart z‖ := by
  by_cases h2 : z = -pt 2
  · exact Or.inl h2
  · refine Or.inr ⟨h2, ?_⟩
    have h' := h.resolve_left h2
    rw [p1ng_norm_phi h2] at h'
    linarith

lemma p1by_exp_lt (ha : a ∈ t4kΛ) : 2 * Real.exp (-Real.pi * glLength a) < 2 := by
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have : Real.exp (-Real.pi * glLength a) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  linarith

/-- `push₀ ((1 - π̂_a) ν)` vanishes off the glued region of the node `A ∼ B`. -/
lemma p1by_push0_far (ha : a ∈ t4kΛ) (ν : Form E2 twoSpheres) {ρ₂ : ℝ} {y : chain3.X.S}
    (hy : P1bw9Far (2 * Real.exp (-Real.pi * glLength a)) ρ₂ y) :
    p1byPush0 (zyTheta a ν) y = 0 := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rcases p1bw9_fin3 v with rfl | rfl | rfl
  · exact p1bz11_theta_inl_zero ν (p1bz11_far ha (p1by_far_chi ((p1bw9_far0 z).1 hy))).1
  · exact p1bz11_theta_inr_zero ν
      (p1bz11_far ha (p1by_far_chi (Or.inr ((p1bw9_far1 z).1 hy).1))).2
  · rfl

/-- `push₁ ((1 - π̂_a) ν)` vanishes off the glued region of the node `B ∼ C`. -/
lemma p1by_push1_far (ha : a ∈ t4kΛ) (ν : Form E2 twoSpheres) {ρ₁ : ℝ} {y : chain3.X.S}
    (hy : P1bw9Far ρ₁ (2 * Real.exp (-Real.pi * glLength a)) y) :
    p1byPush1 (zyTheta a ν) y = 0 := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rcases p1bw9_fin3 v with rfl | rfl | rfl
  · rfl
  · have h := ((p1bw9_far1 z).1 hy).2
    rw [← p1cg_R_eq_flip] at h
    have h0 := p1bz11_theta_inl_zero ν (p1bz11_far ha (p1by_far_chi (Or.inr h))).1
    change (zyTheta a ν (Sum.inl (gwIso_R z))).comp _ = 0
    rw [h0]
    exact ContinuousLinearMap.zero_comp _
  · exact p1bz11_theta_inr_zero ν (p1bz11_far ha (p1by_far_chi ((p1bw9_far2 z).1 hy))).2

lemma p1by_neckRep_zero {o : Fin C.A.nn} {ξ : Form E2 chain3.X}
    (h : ∀ q : ℝ × ℝ, C.A.s0 o ≤ q.1 → ξ (chain3.X.polar (C.A.hol o) q) = 0) (k : NN)
    (q : ℝ × ℝ) : formNeckRep C.A o k ξ q = 0 := by
  rw [p1by_neckRep_const]
  by_cases hq : C.A.s0 o ≤ q.1
  · rw [h q hq]
    exact (congrArg (fun r => st (q.1 - C.A.s0 o) * r) (map_zero (crd k))).trans (mul_zero _)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- **The blocks `(1 - π̂_a) v` at the node `A ∼ B`** represent `push₀ ((1 - π̂_a) (pull₀ ν))`. -/
theorem p1by_theta_rep0 (ha : a ∈ t4kΛ) (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    {ν : Form E2 chain3.X} {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsFormRep (A := C.A) ν v) :
    IsFormRep (A := C.A) (p1byPush0 (zyTheta a (p1byPull0 ν)))
      (ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (ntNodeX C.A p1ccrMG) (ntNodeY C.A p1ccrMG) 0 v) := by
  have hR := p1bw9_len C ha.1 hs
  obtain ⟨hb1, hb2, hb3⟩ := p1bw9_len_bounds C hR
  obtain ⟨hρ0, hρ1, hρ2⟩ := p1bw9_rho C hR
  refine p1by_theta_gen C p1ccrMG ha h1 (by linarith) hr (ν' := p1byPull0 ν) (fun k q => ?_)
    (fun k q => ?_) (fun k q => ?_) (fun k q => ?_) (fun i p hp => ?_) fun o hx hy k q => ?_
  · rw [p1by_neckRep_const, h1, p1by_readX0]; rfl
  · rw [p1by_neckRep_const, h1, p1by_readY0]; rfl
  · rw [p1by_neckRep_const, h1, p1by_readX0]; rfl
  · rw [p1by_neckRep_const, h1, p1by_readY0]; rfl
  · exact p1by_push0_far ha _ (p1bw9_disc_far C (ρ₂ := 0) hρ1 (by positivity) i hp)
  · refine p1by_neckRep_zero C (fun q hq => p1by_push0_far ha _ (ρ₂ := 0) ?_) k q
    obtain ⟨j, hj⟩ := ntg1_neck_node C o
    rcases p1bw9_fin2 j with rfl | rfl
    · rcases hj with h | h
      exacts [absurd h hx, absurd h hy]
    · exact p1bw9_neck_far1 C (p1by_exp_lt ha) hj hq (by positivity)

/-- **The blocks `(1 - π̂_a) v` at the node `B ∼ C`** represent `push₁ ((1 - π̂_a) (pull₁ ν))`. -/
theorem p1by_theta_rep1 (ha : a ∈ t4kΛ) (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    {ν : Form E2 chain3.X} {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsFormRep (A := C.A) ν v) :
    IsFormRep (A := C.A) (p1byPush1 (zyTheta a (p1byPull1 ν)))
      (ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (ntNodeX C.A p1ccrGG) (ntNodeY C.A p1ccrGG) 0 v) := by
  have hR := p1bw9_len C ha.1 hs
  obtain ⟨hb1, hb2, hb3⟩ := p1bw9_len_bounds C hR
  obtain ⟨hρ0, hρ1, hρ2⟩ := p1bw9_rho C hR
  have hrr : ∀ (μ : Form E2 twoSpheres) q, p1byPull1 (p1byPush1 μ) (Sum.inl (zyPS q)) =
      μ (Sum.inl (zyPS q)) := fun μ q => congrFun (p1byRot_rot (p1byL μ)) (zyPS q)
  refine p1by_theta_gen C p1ccrGG ha h1 (by linarith) hr (ν' := p1byPull1 ν) (fun k q => ?_)
    (fun k q => ?_) (fun k q => ?_) (fun k q => ?_) (fun i p hp => ?_) fun o hx hy k q => ?_
  · rw [p1by_neckRep_const, h1, p1by_readX1]; rfl
  · rw [p1by_neckRep_const, h1, p1by_readY1]; rfl
  · rw [p1by_neckRep_const, h1, p1by_readX1, hrr]; rfl
  · rw [p1by_neckRep_const, h1, p1by_readY1]; rfl
  · exact p1by_push1_far ha _ (p1bw9_disc_far C (ρ₁ := 0) (by positivity) hρ1 i hp)
  · refine p1by_neckRep_zero C (fun q hq => p1by_push1_far ha _ (ρ₁ := 0) ?_) k q
    obtain ⟨j, hj⟩ := ntg1_neck_node C o
    rcases p1bw9_fin2 j with rfl | rfl
    · exact p1bw9_neck_far0 C (p1by_exp_lt ha) hj hq (by positivity)
    · rcases hj with h | h
      exacts [absurd h hx, absurd h hy]

end Edge

/-! ## 4. The summands of `τ_a` -/

section Tau

variable (C : NTChart chain3 ntCentre3) {a : ℂ}

/-- `Uⱼ (1 - π̂_a) Q₂ⱼ F` at the node `A ∼ B`, on forms. -/
def p1byTau0 (a : ℂ) (F : Form E2 chain3.X) : Form E2 chain3.X :=
  ntUpF ntCentre3 (ntNChi3 chain3 p1ccrMG) (p1byPush0 (zyTheta a (p1byPull0
    (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrMG) F))))

/-- `Uⱼ (1 - π̂_a) Q₂ⱼ F` at the node `B ∼ C`, on forms. -/
def p1byTau1 (a : ℂ) (F : Form E2 chain3.X) : Form E2 chain3.X :=
  ntUpF ntCentre3 (ntNChi3 chain3 p1ccrGG) (p1byPush1 (zyTheta a (p1byPull1
    (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrGG) F))))

/-- **The summand of `τ_a w` at the node `A ∼ B`** represents `p1byTau0 a F`. -/
theorem p1by_tau0_rep (ha : a ∈ t4kΛ) (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    {F : Form E2 chain3.X} {w : (ntFib C) 0}
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1byTau0 a F)
      (ntFiUp C p1ccrMG (ntFiMod C p1ccrMG).hdF 0
        (ntIdxTh C p1ccrMG a (ntRegQ₂ C p1ccrMG 0 w))).1 := by
  have hsm : ntSmSmall (chain3.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ p1ccrMG)
      a := ⟨ha.1, hs.trans_le (p1gb9_ntSpA1_le_r C p1ccrMG)⟩
  have h4 : IsFormRep (A := C.A) (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrMG) F)
      (ntRegQ₂ C p1ccrMG 0 w).1 := by
    rw [ntRegQ₂_coe, ntQ₂B, ntDnFB_zero]
    exact ntDownF_isFormRep C (ntNChi4_for C p1ccrMG) hr
  have h5 := p1by_theta_rep0 C ha h1 hs h4
  rw [← ntIdxTh_val C p1ccrMG hsm] at h5
  rw [ntFiUp_coe, ntUB, ntUpFB_zero]
  exact ntUpF_isFormRep C (ntNChi3_for C p1ccrMG) h5

/-- **The summand of `τ_a w` at the node `B ∼ C`** represents `p1byTau1 a F`. -/
theorem p1by_tau1_rep (ha : a ∈ t4kΛ) (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    {F : Form E2 chain3.X} {w : (ntFib C) 0}
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1byTau1 a F)
      (ntFiUp C p1ccrGG (ntFiMod C p1ccrGG).hdF 0
        (ntIdxTh C p1ccrGG a (ntRegQ₂ C p1ccrGG 0 w))).1 := by
  have hsm : ntSmSmall (chain3.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ p1ccrGG)
      a := ⟨ha.1, hs.trans_le (p1gb9_ntSpA1_le_r C p1ccrGG)⟩
  have h4 : IsFormRep (A := C.A) (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrGG) F)
      (ntRegQ₂ C p1ccrGG 0 w).1 := by
    rw [ntRegQ₂_coe, ntQ₂B, ntDnFB_zero]
    exact ntDownF_isFormRep C (ntNChi4_for C p1ccrGG) hr
  have h5 := p1by_theta_rep1 C ha h1 hs h4
  rw [← ntIdxTh_val C p1ccrGG hsm] at h5
  rw [ntFiUp_coe, ntUB, ntUpFB_zero]
  exact ntUpF_isFormRep C (ntNChi3_for C p1ccrGG) h5

open scoped Classical in
/-- `τ_a F` on the forms of the chain: the sum over the nodes with `aⱼ ≠ 0`. -/
def p1byTau (a : Fin chain3.k → ℂ) (F : Form E2 chain3.X) : Form E2 chain3.X :=
  (if a p1ccrMG = 0 then 0 else p1byTau0 (a p1ccrMG) F) +
    if a p1ccrGG = 0 then 0 else p1byTau1 (a p1ccrGG) F

/-- **`ρ_a w` represents `F - τ_a F`** when `w` represents `F`. -/
theorem p1by_rho_rep (h1 : ∀ o, C.A.s0 o = 1) {a : Fin chain3.k → ℂ} (hs : ‖a‖ < ntSpA1 C)
    (hh : ∀ j, ‖a j‖ < 1 / 2) {F : Form E2 chain3.X} {w : (ntFib C) 0}
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (F - p1byTau a F)
      (p1b3Rho C a 0 w).1 := by
  have hsj : ∀ j, ‖a j‖ < ntSpA1 C := fun j => (norm_le_pi_norm a j).trans_lt hs
  set S : Fin chain3.k → (ntFib C) 0 := fun j => ntFiUp C j (ntFiMod C j).hdF 0
    (ntIdxTh C j (a j) (ntRegQ₂ C j 0 w)) with hS
  have hz : ∀ j, a j = 0 → S j = 0 := fun j hj => by
    simp only [hS]; rw [hj, ntIdxTh_zero, map_zero]
  have hsum : p1b3Tau C a w = S p1ccrMG + S p1ccrGG := by
    rw [p1b3Tau_apply]
    exact Fin.sum_univ_two (f := (S : Fin 2 → (ntFib C) 0))
  have hrep0 : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (0 : Form E2 chain3.X) ((0 : (ntFib C) 0).1) := by
    have h := hr.sub hr
    rw [sub_self, sub_self] at h
    exact h
  have ht : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1byTau a F)
      (p1b3Tau C a w).1 := by
    have e : (p1b3Tau C a w).1 = (S p1ccrMG).1 + (S p1ccrGG).1 := congrArg Subtype.val hsum
    rw [e]
    refine IsFormRep.add ?_ ?_
    · split_ifs with h
      · rw [hz _ h]; exact hrep0
      · exact p1by_tau0_rep C ⟨h, hh _⟩ h1 (hsj _) hr
    · split_ifs with h
      · rw [hz _ h]; exact hrep0
      · exact p1by_tau1_rep C ⟨h, hh _⟩ h1 (hsj _) hr
  have h : (p1b3Rho C a 0 w).1 = w.1 - (p1b3Tau C a w).1 :=
    congrArg Subtype.val (p1b3Rho_apply C a w)
  rw [h]
  exact hr.sub ht

end Tau

end GWMemoir
