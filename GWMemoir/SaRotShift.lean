import GWMemoir.SaSecShift

/-!
# Rotating the polar coordinates at the node: the gluing of `E` is rotation-invariant

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the total glued map
`Φ_a = (⊕_a, ⊖_a)` and the splicing `π_a` on `E = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)`,
pp. 46–51) and Lemma 3.14 (p. 69).

Rotating the polar coordinates of the small disk structure at the two nodal points,
`σ'_x(s, t) = σ_x(s, t + θ_x)` and `σ'_y(s', t') = σ_y(s', t' + θ_y)`, replaces the pair
`(c, r⁺, r⁻)` by `(c, r⁺(·, · + θ_x), r⁻(·, · + θ_y))`, keeps the gluing length `R`, and moves
the twist to `ϑ' = ϑ + θ_y - θ_x` modulo `1`.  On the levels of `E`:

* `saRtP`, `saRtN`, `saRtZ`: `[u] ↦ [u(·, · + θ)]` on `H(ℝ⁺ × S¹)`, `H(ℝ⁻ × S¹)` and `H(Z_a)`;
  `saRt = id × saRtP θ_x × saRtN θ_y` on `E_m`.
* `sa_shH_add_int`: `u(s - R, t - ϑ)` only depends on `ϑ` modulo `1`.
* **`saRt_phi_snd`**: the anti-gluing part is rotation-invariant,
  `⊖_{R,ϑ'}(saRt x) = (id × u ↦ u(·, · + θ_x)) (⊖_{R,ϑ} x)`; **`saRt_phi_fst`**: the gluing
  part is rotated, `⊕_{R,ϑ'}(saRt x) = saRtZ (⊕_{R,ϑ} x)` (`glued' = glued ∘ θ`).
* **`piLvl_saRt_iff`**: `π_{R,ϑ'}(saRt x) = saRt x ↔ π_{R,ϑ} x = x`: the splicing cores
  correspond.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Neck

section SaPeriod

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- An integer translate of the angle is the same point of `S¹ = ℝ/ℤ`. -/
lemma sa_coe_add_int (ϑ : ℝ) (k : ℤ) :
    ((ϑ + k : ℝ) : UnitAddCircle) = (ϑ : UnitAddCircle) := by
  rw [AddCircle.coe_add]
  have : ((k : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩
  rw [this, add_zero]

lemma sa_rot_add_int (ϑ t : ℝ) (k : ℤ) : rot (ϑ + k) t = rot ϑ t := by
  simp only [rot, sa_coe_add_int]

/-- **`u(s - R, t - ϑ)` only depends on `ϑ` modulo `1`.** -/
lemma sa_shH_add_int (R ϑ : ℝ) (k : ℤ) (u : H m hd) : shH R (ϑ + k) u = shH R ϑ u := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [val_shH R (ϑ + k) u, val_shH R ϑ u] with x h1 h2
  rw [h1, h2]
  simp only [shT, sa_rot_add_int]

lemma sa_shH_congr_int {R R' ϑ ϑ' : ℝ} (hR : R = R') (hϑ : ∃ k : ℤ, ϑ = ϑ' + k)
    (u : H m hd) : shH R ϑ u = shH R' ϑ' u := by
  obtain ⟨k, rfl⟩ := hϑ
  rw [hR, sa_shH_add_int]

/-- A rotation leaves the cut-off `χ_Z(s)` unchanged. -/
lemma sa_shH_chiZ (R θ : ℝ) :
    shH 0 θ (toH m hd (isTest_chiZ R)) = toH m hd (isTest_chiZ R) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT 0 θ).quasiMeasurePreserving
  filter_upwards [val_shH 0 θ (toH m hd (isTest_chiZ R)),
    hq.ae_eq_comp (val_toH (m := m) (hδ := hd) (isTest_chiZ R)),
    val_toH (m := m) (hδ := hd) (isTest_chiZ R)] with x h1 h2 h3
  simp only [Function.comp] at h2
  rw [h1, h2, h3]
  simp only [shT, sub_zero]

end SaPeriod

section SaRot

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)

/-- `[u] ↦ [u(·, · + θ)]` on `H^{3+m,δ_m}(ℝ⁺ × S¹)`. -/
def saRtP (θ : ℝ) : (scHalfPos δ h0 hmono) m →L[ℝ] (scHalfPos δ h0 hmono) m :=
  (LP δ h0 hmono m).liftQL ((LP δ h0 hmono m).mkQL.comp (shH 0 (-θ))) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_shH (memL.1 hu) 0 (-θ) fun s hs => by
      simp only [mem_Ioi] at hs ⊢; linarith))

/-- `[u] ↦ [u(·, · + θ)]` on `H^{3+m,δ_m}(ℝ⁻ × S¹)`. -/
def saRtN (θ : ℝ) : (scHalfNeg δ h0 hmono) m →L[ℝ] (scHalfNeg δ h0 hmono) m :=
  (LN δ h0 hmono m).liftQL ((LN δ h0 hmono m).mkQL.comp (shH 0 (-θ))) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_shH (memL.1 hu) 0 (-θ) fun s hs => by
      simp only [mem_Iio] at hs ⊢; linarith))

/-- `[u] ↦ [u(·, · + θ)]` on `H^{3+m}(Z_a)`. -/
def saRtZ (R θ : ℝ) : (scFin δ h0 hmono R) m →L[ℝ] (scFin δ h0 hmono R) m :=
  (LZ δ h0 hmono R m).liftQL ((LZ δ h0 hmono R m).mkQL.comp (shH 0 (-θ))) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_shH (memL.1 hu) 0 (-θ) fun s hs => by
      simp only [mem_Ioo] at hs ⊢; constructor <;> linarith [hs.1, hs.2]))

/-- **The pair of the rotated polar coordinates**,
`(c, r⁺, r⁻) ↦ (c, r⁺(·, · + θ_x), r⁻(·, · + θ_y))`. -/
def saRt (θx θy : ℝ) : (scPair δ h0 hmono) m →L[ℝ] (scPair δ h0 hmono) m :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((saRtP δ h0 hmono m θx).prodMap (saRtN δ h0 hmono m θy))

variable {δ h0 hmono m}

lemma saRtP_mk (θ : ℝ) (u : (scCyl δ h0 hmono) m) :
    saRtP δ h0 hmono m θ ((LP δ h0 hmono m).mkQ u) = (LP δ h0 hmono m).mkQ (shH 0 (-θ) u) :=
  rfl

lemma saRtN_mk (θ : ℝ) (u : (scCyl δ h0 hmono) m) :
    saRtN δ h0 hmono m θ ((LN δ h0 hmono m).mkQ u) = (LN δ h0 hmono m).mkQ (shH 0 (-θ) u) :=
  rfl

lemma saRtZ_mk (R θ : ℝ) (u : (scCyl δ h0 hmono) m) :
    saRtZ δ h0 hmono m R θ ((LZ δ h0 hmono R m).mkQ u) =
      (LZ δ h0 hmono R m).mkQ (shH 0 (-θ) u) := rfl

lemma saRt_apply (θx θy c : ℝ) (p : (scHalfPos δ h0 hmono) m) (q : (scHalfNeg δ h0 hmono) m) :
    saRt δ h0 hmono m θx θy (c, p, q) =
      (c, saRtP δ h0 hmono m θx p, saRtN δ h0 hmono m θy q) := rfl

/-- The rotations compose: `saRtP θ ∘ saRtP (-θ) = id`. -/
lemma saRtP_neg (θ : ℝ) (p : (scHalfPos δ h0 hmono) m) :
    saRtP δ h0 hmono m θ (saRtP δ h0 hmono m (-θ) p) = p := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LP δ h0 hmono m).mkQ u = p :=
    (LP δ h0 hmono m).mkQ_surjective p
  change (LP δ h0 hmono m).mkQ (shH 0 (-θ) (shH 0 (-(-θ)) u)) = (LP δ h0 hmono m).mkQ u
  rw [neg_neg]
  congr 1
  have := shH_shH (m := 3 + m) (hδ := δ_nonneg δ h0 hmono m) 0 θ u
  rwa [neg_zero] at this

lemma saRtN_neg (θ : ℝ) (q : (scHalfNeg δ h0 hmono) m) :
    saRtN δ h0 hmono m θ (saRtN δ h0 hmono m (-θ) q) = q := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LN δ h0 hmono m).mkQ u = q :=
    (LN δ h0 hmono m).mkQ_surjective q
  change (LN δ h0 hmono m).mkQ (shH 0 (-θ) (shH 0 (-(-θ)) u)) = (LN δ h0 hmono m).mkQ u
  rw [neg_neg]
  congr 1
  have := shH_shH (m := 3 + m) (hδ := δ_nonneg δ h0 hmono m) 0 θ u
  rwa [neg_zero] at this

lemma saRt_neg (θx θy : ℝ) (x : (scPair δ h0 hmono) m) :
    saRt δ h0 hmono m θx θy (saRt δ h0 hmono m (-θx) (-θy) x) = x := by
  obtain ⟨c, p, q⟩ := x
  rw [saRt_apply, saRt_apply, saRtP_neg, saRtN_neg]

lemma saRt_injective (θx θy : ℝ) : Function.Injective (saRt δ h0 hmono m θx θy) :=
  fun x y e => by
    have := congrArg (saRt δ h0 hmono m (-θx) (-θy)) e
    have h1 := saRt_neg (δ := δ) (h0 := h0) (hmono := hmono) (m := m) (-θx) (-θy) x
    have h2 := saRt_neg (δ := δ) (h0 := h0) (hmono := hmono) (m := m) (-θx) (-θy) y
    rw [neg_neg, neg_neg] at h1 h2
    rw [h1, h2] at this
    exact this

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) {ϑ ϑ' θx θy : ℝ}
  (hϑ : ∃ k : ℤ, ϑ' = ϑ + (θy - θx) + k)

lemma sa_rt_TP (θ : ℝ) (p : (scHalfPos δ h0 hmono) m) :
    TP δ h0 hmono hR2 m (saRtP δ h0 hmono m θ p) = TP δ h0 hmono hR2 m p := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LP δ h0 hmono m).mkQ u = p :=
    (LP δ h0 hmono m).mkQ_surjective p
  change (1 / 2 : ℝ) • trH (hm3 m) (R / 2) (shH 0 (-θ) u) =
    (1 / 2 : ℝ) • trH (hm3 m) (R / 2) u
  rw [trH_shH, sub_zero]

lemma sa_rt_TN (θ : ℝ) (q : (scHalfNeg δ h0 hmono) m) :
    TN δ h0 hmono hR2 m (saRtN δ h0 hmono m θ q) = TN δ h0 hmono hR2 m q := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LN δ h0 hmono m).mkQ u = q :=
    (LN δ h0 hmono m).mkQ_surjective q
  change (1 / 2 : ℝ) • trH (hm3 m) (-(R / 2)) (shH 0 (-θ) u) =
    (1 / 2 : ℝ) • trH (hm3 m) (-(R / 2)) u
  rw [trH_shH, sub_zero]

lemma sa_rt_BP (θ : ℝ) (p : (scHalfPos δ h0 hmono) m) :
    BP δ h0 hmono hβ hR2 m (saRtP δ h0 hmono m θ p) =
      shH 0 (-θ) (BP δ h0 hmono hβ hR2 m p) := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LP δ h0 hmono m).mkQ u = p :=
    (LP δ h0 hmono m).mkQ_surjective p
  change mulHL _ (m5 hβ R (3 + m)) (shH 0 (-θ) u) = shH 0 (-θ) (mulHL _ (m5 hβ R (3 + m)) u)
  rw [sa_shH_mulHL (m5 hβ R (3 + m)) (m5 hβ R (3 + m)) 0 (-θ) (fun s => by rw [sub_zero])]

include hϑ in
lemma sa_rt_BN (q : (scHalfNeg δ h0 hmono) m) :
    BN δ h0 hmono hβ hR2 ϑ' m (saRtN δ h0 hmono m θy q) =
      shH 0 (-θx) (BN δ h0 hmono hβ hR2 ϑ m q) := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LN δ h0 hmono m).mkQ u = q :=
    (LN δ h0 hmono m).mkQ_surjective q
  change mulHL _ (m1 hβ R (3 + m)) (shH R ϑ' (shH 0 (-θy) u)) =
    shH 0 (-θx) (mulHL _ (m1 hβ R (3 + m)) (shH R ϑ u))
  rw [sa_shH_mulHL (m1 hβ R (3 + m)) (m1 hβ R (3 + m)) 0 (-θx) (fun s => by rw [sub_zero]),
    shH_comp_shH, shH_comp_shH]
  congr 1
  obtain ⟨k, hk⟩ := hϑ
  exact sa_shH_congr_int (by ring) ⟨k, by rw [hk]; ring⟩ u

include hϑ in
/-- **The anti-gluing part is rotation-invariant**: `⊖_{R,ϑ'}(saRt x)` is `⊖_{R,ϑ} x` with the
cylinder part read at `t + θ_x`. -/
theorem saRt_phi_snd (x : (scPair δ h0 hmono) m) :
    (Phi δ h0 hmono hβ hR2 ϑ' m (saRt δ h0 hmono m θx θy x)).2 =
      ((Phi δ h0 hmono hβ hR2 ϑ m x).2.1, shH 0 (-θx) (Phi δ h0 hmono hβ hR2 ϑ m x).2.2) := by
  obtain ⟨c, p, q⟩ := x
  rw [saRt_apply, phi_apply, phi_apply]
  refine Prod.ext ?_ ?_
  · change TP δ h0 hmono hR2 m (saRtP δ h0 hmono m θx p) +
      TN δ h0 hmono hR2 m (saRtN δ h0 hmono m θy q) = TP δ h0 hmono hR2 m p +
        TN δ h0 hmono hR2 m q
    rw [sa_rt_TP hR2, sa_rt_TN hR2]
  · change BP δ h0 hmono hβ hR2 m (saRtP δ h0 hmono m θx p) +
      BN δ h0 hmono hβ hR2 ϑ' m (saRtN δ h0 hmono m θy q) =
        shH 0 (-θx) (BP δ h0 hmono hβ hR2 m p + BN δ h0 hmono hβ hR2 ϑ m q)
    rw [sa_rt_BP hβ hR2, sa_rt_BN hβ hR2 hϑ]
    exact (map_add (shH 0 (-θx) : H (3 + m) (δ_nonneg δ h0 hmono m) →L[ℝ] _) _ _).symm

include hϑ in
/-- **The splicing cores correspond**: `π_{R,ϑ'}(saRt x) = saRt x` exactly when
`π_{R,ϑ} x = x`. -/
theorem piLvl_saRt_iff (x : (scPair δ h0 hmono) m) :
    piLvl δ h0 hmono hβ hR2 ϑ' m (saRt δ h0 hmono m θx θy x) = saRt δ h0 hmono m θx θy x ↔
      piLvl δ h0 hmono hβ hR2 ϑ m x = x := by
  rw [piLvl_eq_self_iff, piLvl_eq_self_iff, saRt_phi_snd hβ hR2 hϑ]
  constructor
  · intro e
    have e1 := congrArg Prod.fst e
    have e2' := congrArg Prod.snd e
    have e2 : shH 0 (-θx) (Phi δ h0 hmono hβ hR2 ϑ m x).2.2 =
        (0 : H (3 + m) (δ_nonneg δ h0 hmono m)) := e2'
    exact Prod.ext e1 (sa_shH_injective 0 (-θx) (e2.trans (map_zero _).symm))
  · intro e
    have e2' := congrArg Prod.snd e
    have e2 : (Phi δ h0 hmono hβ hR2 ϑ m x).2.2 = (0 : H (3 + m) (δ_nonneg δ h0 hmono m)) := e2'
    have e1 := congrArg Prod.fst e
    refine Prod.ext e1 ?_
    exact (congrArg (shH 0 (-θx) : H (3 + m) (δ_nonneg δ h0 hmono m) →L[ℝ] _) e2).trans
      (map_zero _)

lemma saRtZ_gZ (θ : ℝ) :
    saRtZ δ h0 hmono m R θ (gZ δ h0 hmono (R := R) m) = gZ δ h0 hmono (R := R) m := by
  change (LZ δ h0 hmono R m).mkQ (shH 0 (-θ) (toH (3 + m) (δ_nonneg δ h0 hmono m)
      (isTest_chiZ R))) = (LZ δ h0 hmono R m).mkQ (toH (3 + m) (δ_nonneg δ h0 hmono m)
        (isTest_chiZ R))
  rw [sa_shH_chiZ]

lemma saRtZ_AP (θ : ℝ) (p : (scHalfPos δ h0 hmono) m) :
    saRtZ δ h0 hmono m R θ (AP δ h0 hmono hβ (R := R) m p) =
      AP δ h0 hmono hβ (R := R) m (saRtP δ h0 hmono m θ p) := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LP δ h0 hmono m).mkQ u = p :=
    (LP δ h0 hmono m).mkQ_surjective p
  change (LZ δ h0 hmono R m).mkQ (shH 0 (-θ) (mulHL _ (m1 hβ R (3 + m)) u)) =
    (LZ δ h0 hmono R m).mkQ (mulHL _ (m1 hβ R (3 + m)) (shH 0 (-θ) u))
  rw [sa_shH_mulHL (m1 hβ R (3 + m)) (m1 hβ R (3 + m)) 0 (-θ) (fun s => by rw [sub_zero])]

include hϑ in
lemma saRtZ_AN (q : (scHalfNeg δ h0 hmono) m) :
    saRtZ δ h0 hmono m R θx (AN δ h0 hmono hβ (R := R) ϑ m q) =
      AN δ h0 hmono hβ (R := R) ϑ' m (saRtN δ h0 hmono m θy q) := by
  obtain ⟨w, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LN δ h0 hmono m).mkQ u = q :=
    (LN δ h0 hmono m).mkQ_surjective q
  change (LZ δ h0 hmono R m).mkQ (shH 0 (-θx) (mulHL _ (m2 hβ R (3 + m)) (shH R ϑ w))) =
    (LZ δ h0 hmono R m).mkQ (mulHL _ (m2 hβ R (3 + m)) (shH R ϑ' (shH 0 (-θy) w)))
  rw [sa_shH_mulHL (m2 hβ R (3 + m)) (m2 hβ R (3 + m)) 0 (-θx) (fun s => by rw [sub_zero]),
    shH_comp_shH, shH_comp_shH]
  congr 2
  obtain ⟨k, hk⟩ := hϑ
  exact (sa_shH_congr_int (by ring) ⟨k, by rw [hk]; ring⟩ w).symm

include hϑ in
/-- **The glued part is rotated** (`glued' = glued ∘ θ` on the neck). -/
theorem saRt_phi_fst (x : (scPair δ h0 hmono) m) :
    (Phi δ h0 hmono hβ hR2 ϑ' m (saRt δ h0 hmono m θx θy x)).1 =
      saRtZ δ h0 hmono m R θx (Phi δ h0 hmono hβ hR2 ϑ m x).1 := by
  obtain ⟨c, p, q⟩ := x
  rw [saRt_apply, phi_apply, phi_apply]
  change c • gZ δ h0 hmono (R := R) m + AP δ h0 hmono hβ (R := R) m (saRtP δ h0 hmono m θx p) +
      AN δ h0 hmono hβ (R := R) ϑ' m (saRtN δ h0 hmono m θy q) =
    saRtZ δ h0 hmono m R θx (c • gZ δ h0 hmono (R := R) m + AP δ h0 hmono hβ (R := R) m p +
      AN δ h0 hmono hβ (R := R) ϑ m q)
  rw [map_add, map_add, map_smul, saRtZ_gZ, saRtZ_AP hβ, saRtZ_AN hβ hϑ]

end SaRot

end GWMemoir.Neck
