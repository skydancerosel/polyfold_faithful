import GWMemoir.SaSecFar
import GWMemoir.ScSmoothHatTwoDeriv
import GWMemoir.ScSmoothGlue249

/-!
# Shrinking the disks at the node: the gluing of `E` is shift-invariant

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the total glued map
`Φ_a = (⊕_a, ⊖_a)` and the splicing `π_a` on `E = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)`,
pp. 46–51) and Lemma 3.14 (p. 69).

Shrinking the disks at the node by `h ≥ 0` replaces the pair `(c, r⁺, r⁻)` by
`(c, r⁺(· + h), r⁻(· - h))` and the gluing length `R` by `R' = R - 2h` (Lemma 3.14; for the
exponential gluing profile `R' = φ(|α_h(a)|)`, `GWMemoir.Lem314Iso`).  On the levels of `E`:

* `saShP`, `saShN`, `saShZ`: `[u] ↦ [u(· + h, ·)]` on `H(ℝ⁺ × S¹)` and `H(Z_a) → H(Z_{a'})`,
  `[u] ↦ [u(· - h, ·)]` on `H(ℝ⁻ × S¹)`; `saSh = id × saShP × saShN` on `E_m`.
* `sa_shH_mulHL`: a shift moves a multiplier `χ(s)` to `χ(s - c)`.
* **`saSh_phi_snd`**: the anti-gluing part is shift-invariant,
  `⊖_{R'}(saSh x) = (id × u ↦ u(· + h, ·)) (⊖_R x)`; **`saSh_phi_fst`**: the gluing part moves to
  `Z_{a'}` by the shift, `⊕_{R'}(saSh x) = saShZ (⊕_R x)` (`glued' = glued ∘ θ`).
* **`piLvl_saSh_iff`**: `π_{R'}(saSh x) = saSh x ↔ π_R x = x`: the splicing cores correspond.
* `piLvl_eq_of_glue`: two points of the splicing core with the same glued part are equal.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Neck

section SaMul

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- **A shift moves a multiplier**: `u ↦ (χ u)(s - c, t - ϑ) = χ(s - c) u(s - c, t - ϑ)`. -/
lemma sa_shH_mulHL {χ χ' : ℝ → ℝ} (hχ : Mult m χ) (hχ' : Mult m χ') (c ϑ : ℝ)
    (e : ∀ s, χ' s = χ (s - c)) (u : H m hd) :
    shH c ϑ (mulHL χ hχ u) = mulHL χ' hχ' (shH c ϑ u) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT c ϑ).quasiMeasurePreserving
  filter_upwards [val_shH c ϑ (mulHL χ hχ u), hq.ae_eq_comp (val_mulHL χ hχ u),
    val_mulHL χ' hχ' (shH c ϑ u), val_shH c ϑ u] with x h1 h2 h3 h4
  simp only [Function.comp] at h2
  rw [h1, h2, h3, h4, e]
  rfl

lemma sa_mulHL_congr {χ χ' : ℝ → ℝ} (hχ : Mult m χ) (hχ' : Mult m χ') (e : χ = χ')
    (u : H m hd) : mulHL χ hχ u = mulHL χ' hχ' u := by
  subst e; rfl

lemma sa_shH_injective (c ϑ : ℝ) : Function.Injective (shH c ϑ : H m hd →L[ℝ] H m hd) :=
  fun a b hab => by
    have := congrArg (shH (-c) (-ϑ)) hab
    rwa [shH_shH, shH_shH] at this

end SaMul

section SaShift

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ)

/-- `[u] ↦ [u(· + h, ·)]` on `H^{3+m,δ_m}(ℝ⁺ × S¹)`. -/
def saShP : (scHalfPos δ h0 hmono) m →L[ℝ] (scHalfPos δ h0 hmono) m :=
  (LP δ h0 hmono m).liftQL ((LP δ h0 hmono m).mkQL.comp (shH (-h) 0)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_shH (memL.1 hu) (-h) 0 fun s hs => by
      simp only [mem_Ioi] at hs ⊢; linarith))

/-- `[u] ↦ [u(· - h, ·)]` on `H^{3+m,δ_m}(ℝ⁻ × S¹)`. -/
def saShN : (scHalfNeg δ h0 hmono) m →L[ℝ] (scHalfNeg δ h0 hmono) m :=
  (LN δ h0 hmono m).liftQL ((LN δ h0 hmono m).mkQL.comp (shH h 0)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_shH (memL.1 hu) h 0 fun s hs => by
      simp only [mem_Iio] at hs ⊢; linarith))

/-- `[u] ↦ [u(· + h, ·)]` from `H^{3+m}(Z_a)` to `H^{3+m}(Z_{a'})`, `R' + h ≤ R`. -/
def saShZ {R R' : ℝ} (hR : R' + h ≤ R) : (scFin δ h0 hmono R) m →L[ℝ] (scFin δ h0 hmono R') m :=
  (LZ δ h0 hmono R m).liftQL ((LZ δ h0 hmono R' m).mkQL.comp (shH (-h) 0)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_shH (memL.1 hu) (-h) 0 fun s hs => by
      simp only [mem_Ioo] at hs ⊢; constructor <;> linarith [hs.1, hs.2]))

/-- **The pair of the shrunken disks**, `(c, r⁺, r⁻) ↦ (c, r⁺(· + h), r⁻(· - h))`. -/
def saSh : (scPair δ h0 hmono) m →L[ℝ] (scPair δ h0 hmono) m :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((saShP δ h0 hmono hh m).prodMap (saShN δ h0 hmono hh m))

variable {δ h0 hmono hh m}

lemma saShP_mk (u : (scCyl δ h0 hmono) m) :
    saShP δ h0 hmono hh m ((LP δ h0 hmono m).mkQ u) = (LP δ h0 hmono m).mkQ (shH (-h) 0 u) := rfl

lemma saShN_mk (u : (scCyl δ h0 hmono) m) :
    saShN δ h0 hmono hh m ((LN δ h0 hmono m).mkQ u) = (LN δ h0 hmono m).mkQ (shH h 0 u) := rfl

lemma saSh_apply (c : ℝ) (p : (scHalfPos δ h0 hmono) m) (q : (scHalfNeg δ h0 hmono) m) :
    saSh δ h0 hmono hh m (c, p, q) = (c, saShP δ h0 hmono hh m p, saShN δ h0 hmono hh m q) := rfl

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R R' : ℝ} (hRR : R = R' + 2 * h) (hR2 : 2 ≤ R)
  (hR2' : 2 ≤ R') (ϑ : ℝ)

include hRR in
lemma sa_TP (p : (scHalfPos δ h0 hmono) m) :
    TP δ h0 hmono hR2' m (saShP δ h0 hmono hh m p) = TP δ h0 hmono hR2 m p := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LP δ h0 hmono m).mkQ u = p :=
    (LP δ h0 hmono m).mkQ_surjective p
  change (1 / 2 : ℝ) • trH (hm3 m) (R' / 2) (shH (-h) 0 u) =
    (1 / 2 : ℝ) • trH (hm3 m) (R / 2) u
  rw [trH_shH]
  congr 2
  rw [hRR]; ring_nf

include hRR in
lemma sa_TN (q : (scHalfNeg δ h0 hmono) m) :
    TN δ h0 hmono hR2' m (saShN δ h0 hmono hh m q) = TN δ h0 hmono hR2 m q := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LN δ h0 hmono m).mkQ u = q :=
    (LN δ h0 hmono m).mkQ_surjective q
  change (1 / 2 : ℝ) • trH (hm3 m) (-(R' / 2)) (shH h 0 u) =
    (1 / 2 : ℝ) • trH (hm3 m) (-(R / 2)) u
  rw [trH_shH]
  congr 2
  rw [hRR]; ring_nf

include hRR in
lemma sa_BP (p : (scHalfPos δ h0 hmono) m) :
    BP δ h0 hmono hβ hR2' m (saShP δ h0 hmono hh m p) =
      shH (-h) 0 (BP δ h0 hmono hβ hR2 m p) := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LP δ h0 hmono m).mkQ u = p :=
    (LP δ h0 hmono m).mkQ_surjective p
  change mulHL _ (m5 hβ R' (3 + m)) (shH (-h) 0 u) = shH (-h) 0 (mulHL _ (m5 hβ R (3 + m)) u)
  rw [sa_shH_mulHL (m5 hβ R (3 + m)) (m5 hβ R' (3 + m)) (-h) 0 (fun s => by
    simp only [βa]; rw [hRR]; ring_nf)]

include hRR in
lemma sa_BN (q : (scHalfNeg δ h0 hmono) m) :
    BN δ h0 hmono hβ hR2' ϑ m (saShN δ h0 hmono hh m q) =
      shH (-h) 0 (BN δ h0 hmono hβ hR2 ϑ m q) := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LN δ h0 hmono m).mkQ u = q :=
    (LN δ h0 hmono m).mkQ_surjective q
  change mulHL _ (m1 hβ R' (3 + m)) (shH R' ϑ (shH h 0 u)) =
    shH (-h) 0 (mulHL _ (m1 hβ R (3 + m)) (shH R ϑ u))
  rw [sa_shH_mulHL (m1 hβ R (3 + m)) (m1 hβ R' (3 + m)) (-h) 0 (fun s => by
    simp only [βa]; rw [hRR]; ring_nf), shH_comp_shH, shH_comp_shH]
  congr 1
  exact shH_congr (by rw [hRR]; ring) (by ring) u

include hRR in
/-- **The anti-gluing part is shift-invariant**: `⊖_{R'}(saSh x)` is `⊖_R x` with the cylinder
part read at `s + h`. -/
theorem saSh_phi_snd (x : (scPair δ h0 hmono) m) :
    (Phi δ h0 hmono hβ hR2' ϑ m (saSh δ h0 hmono hh m x)).2 =
      ((Phi δ h0 hmono hβ hR2 ϑ m x).2.1, shH (-h) 0 (Phi δ h0 hmono hβ hR2 ϑ m x).2.2) := by
  obtain ⟨c, p, q⟩ := x
  rw [saSh_apply, phi_apply, phi_apply]
  refine Prod.ext ?_ ?_
  · change TP δ h0 hmono hR2' m (saShP δ h0 hmono hh m p) +
      TN δ h0 hmono hR2' m (saShN δ h0 hmono hh m q) = TP δ h0 hmono hR2 m p +
        TN δ h0 hmono hR2 m q
    rw [sa_TP hRR hR2 hR2', sa_TN hRR hR2 hR2']
  · change BP δ h0 hmono hβ hR2' m (saShP δ h0 hmono hh m p) +
      BN δ h0 hmono hβ hR2' ϑ m (saShN δ h0 hmono hh m q) =
        shH (-h) 0 (BP δ h0 hmono hβ hR2 m p + BN δ h0 hmono hβ hR2 ϑ m q)
    rw [sa_BP hβ hRR hR2 hR2', sa_BN hβ hRR hR2 hR2']
    exact (map_add (shH (-h) 0 : H (3 + m) (δ_nonneg δ h0 hmono m) →L[ℝ] _) _ _).symm

include hRR in
/-- **The splicing cores correspond**: `π_{R'}(saSh x) = saSh x` exactly when `π_R x = x`. -/
theorem piLvl_saSh_iff (x : (scPair δ h0 hmono) m) :
    piLvl δ h0 hmono hβ hR2' ϑ m (saSh δ h0 hmono hh m x) = saSh δ h0 hmono hh m x ↔
      piLvl δ h0 hmono hβ hR2 ϑ m x = x := by
  rw [piLvl_eq_self_iff, piLvl_eq_self_iff, saSh_phi_snd hβ hRR hR2 hR2']
  constructor
  · intro e
    have e1 := congrArg Prod.fst e
    have e2' := congrArg Prod.snd e
    have e2 : shH (-h) 0 (Phi δ h0 hmono hβ hR2 ϑ m x).2.2 =
        (0 : H (3 + m) (δ_nonneg δ h0 hmono m)) := e2'
    exact Prod.ext e1 (sa_shH_injective (-h) 0 (e2.trans (map_zero _).symm))
  · intro e
    have e2' := congrArg Prod.snd e
    have e2 : (Phi δ h0 hmono hβ hR2 ϑ m x).2.2 = (0 : H (3 + m) (δ_nonneg δ h0 hmono m)) := e2'
    have e1 := congrArg Prod.fst e
    refine Prod.ext e1 ?_
    exact (congrArg (shH (-h) 0 : H (3 + m) (δ_nonneg δ h0 hmono m) →L[ℝ] _) e2).trans
      (map_zero _)

lemma saShZ_mk {R R' : ℝ} (hR : R' + h ≤ R) (u : (scCyl δ h0 hmono) m) :
    saShZ δ h0 hmono hh m hR ((LZ δ h0 hmono R m).mkQ u) =
      (LZ δ h0 hmono R' m).mkQ (shH (-h) 0 u) := rfl

include hRR in
lemma saShZ_gZ (hR : R' + h ≤ R) :
    saShZ δ h0 hmono hh m hR (gZ δ h0 hmono (R := R) m) = gZ δ h0 hmono (R := R') m := by
  change (LZ δ h0 hmono R' m).mkQ (shH (-h) 0 (toH (3 + m) (δ_nonneg δ h0 hmono m)
      (isTest_chiZ R))) = (LZ δ h0 hmono R' m).mkQ (toH (3 + m) (δ_nonneg δ h0 hmono m)
        (isTest_chiZ R'))
  refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
  have hq := (measurePreserving_shT (-h) 0).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (shH (-h) 0 (toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R))))
      (valCLM (3 + m) (δ_nonneg δ h0 hmono m)
        (toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R'))),
    val_toH (m := 3 + m) (hδ := δ_nonneg δ h0 hmono m) (isTest_chiZ R'),
    val_shH (-h) 0 (toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R)),
    hq.ae_eq_comp (val_toH (m := 3 + m) (hδ := δ_nonneg δ h0 hmono m) (isTest_chiZ R))]
    with x h1 h2 h3 h4 hx
  have e := map_sub (valCLM (3 + m) (δ_nonneg δ h0 hmono m))
    (shH (-h) 0 (toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R)))
    (toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R'))
  erw [e, h1, Pi.sub_apply, h2, h3]
  simp only [Function.comp] at h4
  rw [h4]
  simp only [mem_Ioo] at hx
  simp only [shT, sub_neg_eq_add]
  rw [chiZ_one ⟨hx.1.le, hx.2.le⟩, chiZ_one ⟨by linarith [hx.1], by rw [hRR]; linarith [hx.2]⟩,
    sub_self]

include hRR in
lemma saShZ_AP (hR : R' + h ≤ R) (p : (scHalfPos δ h0 hmono) m) :
    saShZ δ h0 hmono hh m hR (AP δ h0 hmono hβ (R := R) m p) =
      AP δ h0 hmono hβ (R := R') m (saShP δ h0 hmono hh m p) := by
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LP δ h0 hmono m).mkQ u = p :=
    (LP δ h0 hmono m).mkQ_surjective p
  change (LZ δ h0 hmono R' m).mkQ (shH (-h) 0 (mulHL _ (m1 hβ R (3 + m)) u)) =
    (LZ δ h0 hmono R' m).mkQ (mulHL _ (m1 hβ R' (3 + m)) (shH (-h) 0 u))
  rw [sa_shH_mulHL (m1 hβ R (3 + m)) (m1 hβ R' (3 + m)) (-h) 0 (fun s => by
    simp only [βa]; rw [hRR]; ring_nf)]

include hRR in
lemma saShZ_AN (hR : R' + h ≤ R) (q : (scHalfNeg δ h0 hmono) m) :
    saShZ δ h0 hmono hh m hR (AN δ h0 hmono hβ (R := R) ϑ m q) =
      AN δ h0 hmono hβ (R := R') ϑ m (saShN δ h0 hmono hh m q) := by
  obtain ⟨w, rfl⟩ : ∃ u : H (3 + m) (δ_nonneg δ h0 hmono m), (LN δ h0 hmono m).mkQ u = q :=
    (LN δ h0 hmono m).mkQ_surjective q
  change (LZ δ h0 hmono R' m).mkQ (shH (-h) 0 (mulHL _ (m2 hβ R (3 + m)) (shH R ϑ w))) =
    (LZ δ h0 hmono R' m).mkQ (mulHL _ (m2 hβ R' (3 + m)) (shH R' ϑ (shH h 0 w)))
  rw [sa_shH_mulHL (m2 hβ R (3 + m)) (m2 hβ R' (3 + m)) (-h) 0 (fun s => by
    simp only [βa]; rw [hRR]; ring_nf), shH_comp_shH, shH_comp_shH]
  congr 2
  exact shH_congr (by rw [hRR]; ring) (by ring) w

include hRR in
/-- **The glued part moves to `Z_{a'}` by the shift** (`glued' = glued ∘ θ` on the neck). -/
theorem saSh_phi_fst (hR : R' + h ≤ R) (x : (scPair δ h0 hmono) m) :
    (Phi δ h0 hmono hβ hR2' ϑ m (saSh δ h0 hmono hh m x)).1 =
      saShZ δ h0 hmono hh m hR (Phi δ h0 hmono hβ hR2 ϑ m x).1 := by
  obtain ⟨c, p, q⟩ := x
  rw [saSh_apply, phi_apply, phi_apply]
  change c • gZ δ h0 hmono (R := R') m + AP δ h0 hmono hβ (R := R') m (saShP δ h0 hmono hh m p) +
      AN δ h0 hmono hβ (R := R') ϑ m (saShN δ h0 hmono hh m q) =
    saShZ δ h0 hmono hh m hR (c • gZ δ h0 hmono (R := R) m + AP δ h0 hmono hβ (R := R) m p +
      AN δ h0 hmono hβ (R := R) ϑ m q)
  rw [map_add, map_add, map_smul, saShZ_gZ hRR, saShZ_AP hβ hRR, saShZ_AN hβ hRR]

/-- **Two points of the splicing core with the same glued part are equal** (`Φ_a` is an
isomorphism and `π_a = Φ_a⁻¹ ∘ (⊕_a, 0) ∘ Φ_a`). -/
theorem piLvl_eq_of_glue {x y : (scPair δ h0 hmono) m}
    (hx : piLvl δ h0 hmono hβ hR2 ϑ m x = x) (hy : piLvl δ h0 hmono hβ hR2 ϑ m y = y)
    (e : (Phi δ h0 hmono hβ hR2 ϑ m x).1 = (Phi δ h0 hmono hβ hR2 ϑ m y).1) : x = y := by
  apply (gluingScIso δ h0 hmono hβ hR2 ϑ m).injective
  change Phi δ h0 hmono hβ hR2 ϑ m x = Phi δ h0 hmono hβ hR2 ϑ m y
  have e1 := phi_piLvl δ h0 hmono hβ hR2 ϑ m x
  have e2 := phi_piLvl δ h0 hmono hβ hR2 ϑ m y
  rw [hx] at e1
  rw [hy] at e2
  rw [e1, e2, e]

end SaShift

end GWMemoir.Neck
